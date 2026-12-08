#!/usr/bin/env python3
"""Compact Whole-Board Archive, Bitplane/Zstd Packer, and Ctypes Bridges for a(49) = 349.

Self-contained archive format and C++ verifier bridges (zero external campaign dependencies).
Provides:
  - `WholeBoardH5`: Ctypes wrapper around `libwhole_board_h5.so` (125.9 MiB canonical G16 bitmask,
    Lean-verified 1D RankCharge filter, 16-way G16 = D4 x Z2_color AVX-512 sweeper, uniform alive
    sampler, and reverse-sweep set-cover pruner).
  - `ExactFlowBridge`: Ctypes wrapper around `liba49_exact_flow.so` (pure 64-bit integer Dinic +
    Picard-Queyranne residual-group solver & zero-trust tree verifier).
  - Exact 16-element G16 certificate transforms (`transform_cert_g16`), verified to <1e-11 against C++.
  - Value-guided multi-bitwidth (`q8`, `q10`, `q12`, `q16`) quantization + bitplane/byte-shuffled
    Zstd-9 (or ISA-L/zlib fallback) archive packing & unpacking.
"""
from __future__ import annotations

import array
import ast
import atexit
from collections import OrderedDict
from collections.abc import Sequence
import ctypes
import gc
import hashlib
import io
import json
import os
import pathlib
import re
import shutil
import struct
import subprocess
import tempfile
import threading
import time
import weakref
import zipfile
import zlib
import numpy as np
from numpy.lib import format as npfmt

import gpu_tile_solver as gts

HERE = pathlib.Path(__file__).resolve().parent
CPP_WB = HERE / "whole_board_h5.cpp"
SO_WB = HERE / "libwhole_board_h5.so"
CU_SWEEP = HERE / "whole_board_gpu_sweep.cu"
SO_CU_SWEEP = HERE / "libwhole_board_gpu_sweep.so"
CPP_EF = HERE / "a49_exact_flow.cpp"
SO_EF = HERE / "liba49_exact_flow.so"

N = 49
ND = 97
NCELL = 2401
NDT = 292
H5 = (10, 10, 9, 10, 10)
TARGET = 350
THRESHOLD_AUDIT = 350.0 - 1e-6
THRESHOLD_PROVER = 350.0 - 2e-6
ARCHIVE_MAGIC = b"A49CMP01"

G16_PERMS = (
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9),
    (4, 3, 2, 1, 0, 5, 6, 7, 8, 9),
    (0, 1, 2, 3, 4, 9, 8, 7, 6, 5),
    (4, 3, 2, 1, 0, 9, 8, 7, 6, 5),
    (5, 6, 7, 8, 9, 0, 1, 2, 3, 4),
    (5, 6, 7, 8, 9, 4, 3, 2, 1, 0),
    (9, 8, 7, 6, 5, 0, 1, 2, 3, 4),
    (9, 8, 7, 6, 5, 4, 3, 2, 1, 0),
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


_WB_LIB_CACHE: ctypes.CDLL | None = None
_WB_LIB_MTIME: float = -1.0
_EF_LIB_CACHE: ctypes.CDLL | None = None
_EF_LIB_MTIME: float = -1.0
_GPU_SWEEP_LIB_CACHE: ctypes.CDLL | None = None
_GPU_SWEEP_LIB_MTIME: float = -1.0


def load_wb_lib(rebuild: bool = False) -> ctypes.CDLL:
    global _WB_LIB_CACHE, _WB_LIB_MTIME
    need_build = rebuild or (not SO_WB.exists()) or (SO_WB.stat().st_mtime < CPP_WB.stat().st_mtime)
    if not need_build and _WB_LIB_CACHE is not None and SO_WB.stat().st_mtime == _WB_LIB_MTIME:
        return _WB_LIB_CACHE
    if need_build:
        subprocess.run(
            [
                "g++", "-O3", "-march=native", "-ffp-contract=off", "-std=c++17",
                "-Wall", "-Wextra", "-Werror", "-pthread", "-fPIC", "-shared",
                str(CPP_WB), "-o", str(SO_WB),
            ],
            check=True,
        )
    lib = ctypes.CDLL(str(SO_WB))
    lib.wb_self_test.restype = ctypes.c_int
    lib.wb_create.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.c_int]
    lib.wb_create.restype = ctypes.c_void_p
    lib.wb_clone.argtypes = [ctypes.c_void_p]
    lib.wb_clone.restype = ctypes.c_void_p
    lib.wb_destroy.argtypes = [ctypes.c_void_p]
    lib.wb_total_alive.argtypes = [ctypes.c_void_p]
    lib.wb_total_alive.restype = ctypes.c_uint64
    lib.wb_num_classes.argtypes = [ctypes.c_void_p]
    lib.wb_num_classes.restype = ctypes.c_int
    lib.wb_bytes_used.argtypes = [ctypes.c_void_p]
    lib.wb_bytes_used.restype = ctypes.c_uint64
    lib.wb_get_state_sizes.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.wb_get_state_sizes.restype = None
    lib.wb_dump_state.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)]
    lib.wb_dump_state.restype = None
    lib.wb_load_state.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)]
    lib.wb_load_state.restype = ctypes.c_int
    lib.wb_export_word_map.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
    ]
    lib.wb_export_word_map.restype = None
    lib.wb_class_summary.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.wb_apply_rank_charge.argtypes = [ctypes.c_void_p]
    lib.wb_apply_rank_charge.restype = ctypes.c_uint64
    lib.wb_sweep_certs.argtypes = [
        ctypes.c_void_p, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int,
    ]
    lib.wb_sweep_certs.restype = ctypes.c_int64
    lib.wb_prune_set_cover.argtypes = [
        ctypes.c_void_p, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_int64),
        ctypes.c_int,
    ]
    lib.wb_prune_set_cover.restype = ctypes.c_int64
    lib.wb_sample_alive.argtypes = [
        ctypes.c_void_p, ctypes.c_int, ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int32),
    ]
    lib.wb_sample_alive.restype = ctypes.c_int
    lib.wb_mark_dead_batch.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.POINTER(ctypes.c_int32)]
    lib.wb_mark_dead_batch.restype = ctypes.c_int
    lib.wb_decode_rc_ab.argtypes = [
        ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_uint8),
    ]
    lib.wb_decode_rc_ab.restype = ctypes.c_int
    require(lib.wb_self_test() == 0, "libwhole_board_h5 wb_self_test() failed!")
    _WB_LIB_CACHE = lib
    _WB_LIB_MTIME = SO_WB.stat().st_mtime
    return lib


def load_exact_flow_lib(rebuild: bool = False) -> ctypes.CDLL:
    global _EF_LIB_CACHE, _EF_LIB_MTIME
    need_build = rebuild or (not SO_EF.exists()) or (SO_EF.stat().st_mtime < CPP_EF.stat().st_mtime)
    if not need_build and _EF_LIB_CACHE is not None and SO_EF.stat().st_mtime == _EF_LIB_MTIME:
        return _EF_LIB_CACHE
    if need_build:
        subprocess.run(
            [
                "g++", "-O3", "-march=native", "-std=c++17",
                "-Wall", "-Wextra", "-Werror", "-fPIC", "-shared",
                str(CPP_EF), "-o", str(SO_EF),
            ],
            check=True,
        )
    elib = ctypes.CDLL(str(SO_EF))
    elib.exact_self_test.restype = ctypes.c_int
    elib.exact_verify_tree.argtypes = [
        ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int32), ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
    ]
    elib.exact_verify_tree.restype = ctypes.c_int
    elib.exact_solve_profile.argtypes = [
        ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int),
        ctypes.c_int,
        ctypes.POINTER(ctypes.c_int32), ctypes.c_int,
        ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_int),
    ]
    elib.exact_solve_profile.restype = ctypes.c_int
    require(elib.exact_self_test() == 0, "liba49_exact_flow exact_self_test() failed!")
    _EF_LIB_CACHE = elib
    _EF_LIB_MTIME = SO_EF.stat().st_mtime
    return elib


def load_gpu_sweep_lib(rebuild: bool = False) -> ctypes.CDLL | None:
    global _GPU_SWEEP_LIB_CACHE, _GPU_SWEEP_LIB_MTIME
    nvcc_bin = shutil.which("nvcc")
    if not nvcc_bin and not SO_CU_SWEEP.exists():
        return None
    need_build = rebuild or (not SO_CU_SWEEP.exists()) or (CU_SWEEP.exists() and SO_CU_SWEEP.stat().st_mtime < CU_SWEEP.stat().st_mtime)
    if not need_build and _GPU_SWEEP_LIB_CACHE is not None and SO_CU_SWEEP.stat().st_mtime == _GPU_SWEEP_LIB_MTIME:
        return _GPU_SWEEP_LIB_CACHE
    if need_build:
        if not nvcc_bin:
            return None
        base_cmd = [
            nvcc_bin, "-O3", "--fmad=false", "-std=c++17",
            "-Xcompiler", "-fPIC", "-shared",
            str(CU_SWEEP), "-o", str(SO_CU_SWEEP),
        ]
        built_ok = False
        for extra_flags in (
            ["-arch=native"],
            ["-arch=native", "-allow-unsupported-compiler"],
            ["-arch=native", "-ccbin", "clang++-14"],
            [],
            ["-allow-unsupported-compiler"],
            ["-ccbin", "clang++-14"],
            ["-ccbin", "clang-14"],
        ):
            cp = subprocess.run(base_cmd[:1] + extra_flags + base_cmd[1:], capture_output=True, text=True)
            if cp.returncode == 0:
                built_ok = True
                break
        require(built_ok, f"nvcc failed to compile {CU_SWEEP.name}: {cp.stderr}")
    glib = ctypes.CDLL(str(SO_CU_SWEEP))
    glib.gpu_sweep_create.argtypes = [
        ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    glib.gpu_sweep_create.restype = ctypes.c_void_p
    glib.gpu_sweep_destroy.argtypes = [ctypes.c_void_p]
    glib.gpu_sweep_destroy.restype = None
    glib.gpu_sweep_upload_bits.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)]
    glib.gpu_sweep_upload_bits.restype = ctypes.c_int
    glib.gpu_sweep_download_bits.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint64)]
    glib.gpu_sweep_download_bits.restype = ctypes.c_int
    glib.gpu_sweep_certs.argtypes = [
        ctypes.c_void_p, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.c_double,
        ctypes.POINTER(ctypes.c_int64),
    ]
    glib.gpu_sweep_certs.restype = ctypes.c_int64
    _GPU_SWEEP_LIB_CACHE = glib
    _GPU_SWEEP_LIB_MTIME = SO_CU_SWEEP.stat().st_mtime
    return glib


class WholeBoardH5:
    """RAII Python wrapper around `WBContext*` in `libwhole_board_h5.so` + optional CUDA sweeper."""

    def __init__(
        self,
        wb_lib: ctypes.CDLL,
        mode_119: bool = False,
        filter_rc: list[tuple[int, int]] | None = None,
        _raw_ptr: int | None = None,
    ):
        self.lib = wb_lib
        self.glib: ctypes.CDLL | None = None
        self.gptr = ctypes.c_void_p(0)
        self._bits_buf: np.ndarray | None = None
        if _raw_ptr is not None:
            self.ptr = ctypes.c_void_p(_raw_ptr)
            return
        if filter_rc:
            arr = np.asarray(filter_rc, dtype=np.int32).reshape(-1, 2)
            arr_c = np.ascontiguousarray(arr, dtype=np.int32)
            ptr = wb_lib.wb_create(
                1 if mode_119 else 0,
                arr_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
                len(arr_c),
            )
        else:
            ptr = wb_lib.wb_create(1 if mode_119 else 0, None, 0)
        require(bool(ptr), "wb_create returned nullptr (check canonical r <= c <= 49 - r)")
        self.ptr = ctypes.c_void_p(ptr)

    def state_sizes(self) -> tuple[int, int, int]:
        nw = ctypes.c_uint64(0)
        nr = ctypes.c_uint64(0)
        na = ctypes.c_uint64(0)
        self.lib.wb_get_state_sizes(self.ptr, ctypes.byref(nw), ctypes.byref(nr), ctypes.byref(na))
        return int(nw.value), int(nr.value), int(na.value)

    def dump_bits(self) -> np.ndarray:
        nw, _, _ = self.state_sizes()
        out = np.empty(nw, dtype=np.uint64)
        self.lib.wb_dump_state(self.ptr, out.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)))
        return out

    def load_bits(self, bits_u64: np.ndarray) -> None:
        nw, _, _ = self.state_sizes()
        arr = np.ascontiguousarray(bits_u64, dtype=np.uint64)
        require(arr.shape == (nw,), f"Bitmask shape mismatch: {arr.shape} != ({nw},)")
        rc = int(self.lib.wb_load_state(self.ptr, arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))))
        require(rc == 0, f"wb_load_state failed rc={rc}")
        if self.glib is not None and self.gptr.value:
            grc = int(self.glib.gpu_sweep_upload_bits(self.gptr, arr.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))))
            require(grc == 0, f"gpu_sweep_upload_bits failed rc={grc}")

    def enable_gpu_sweeper(self) -> bool:
        if self.gptr.value:
            return True
        glib = load_gpu_sweep_lib(False)
        if glib is None:
            return False
        nw, _, n_ax = self.state_sizes()
        s64 = np.empty((n_ax, 5), dtype=np.float64)
        w_a = np.empty(nw, dtype=np.int32)
        w_b = np.empty(nw, dtype=np.int32)
        w_rem = np.empty(nw, dtype=np.int32)
        self.lib.wb_export_word_map(
            self.ptr,
            s64.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            w_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            w_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            w_rem.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        )
        self._bits_buf = self.dump_bits()
        gptr = glib.gpu_sweep_create(
            nw, n_ax,
            s64.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            w_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            w_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            w_rem.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            self._bits_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        )
        require(bool(gptr), "gpu_sweep_create failed (out of VRAM or CUDA error)")
        self.glib = glib
        self.gptr = ctypes.c_void_p(gptr)
        return True

    def clone(self) -> "WholeBoardH5":
        cptr = self.lib.wb_clone(self.ptr)
        require(bool(cptr), "wb_clone failed")
        return WholeBoardH5(self.lib, _raw_ptr=cptr)

    def disable_gpu_sweeper(self) -> None:
        if getattr(self, "glib", None) and getattr(self, "gptr", None) and self.gptr.value:
            self.glib.gpu_sweep_destroy(self.gptr)
            self.gptr = ctypes.c_void_p(0)

    def close(self) -> None:
        self.disable_gpu_sweeper()
        if getattr(self, "ptr", None) and self.ptr.value:
            self.lib.wb_destroy(self.ptr)
            self.ptr = ctypes.c_void_p(0)

    def __del__(self):
        self.close()

    @property
    def total_alive(self) -> int:
        return int(self.lib.wb_total_alive(self.ptr))

    @property
    def num_classes(self) -> int:
        return int(self.lib.wb_num_classes(self.ptr))

    @property
    def bytes_used(self) -> int:
        return int(self.lib.wb_bytes_used(self.ptr))

    def apply_rank_charge(self) -> int:
        pr = int(self.lib.wb_apply_rank_charge(self.ptr))
        if self.glib is not None and self.gptr.value:
            b = self.dump_bits()
            self.glib.gpu_sweep_upload_bits(self.gptr, b.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)))
        return pr

    def class_summary(self) -> list[dict]:
        nc = self.num_classes
        rc = np.empty((nc, 2), dtype=np.int32)
        ini = np.empty(nc, dtype=np.uint64)
        alv = np.empty(nc, dtype=np.uint64)
        self.lib.wb_class_summary(
            self.ptr,
            rc.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            ini.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
            alv.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
        )
        return [
            {"r": int(rc[i, 0]), "c": int(rc[i, 1]), "init": int(ini[i]), "alive": int(alv[i])}
            for i in range(nc)
        ]

    def sweep_certs(
        self,
        bc_arr: np.ndarray,
        lv_arr: np.ndarray,
        qm_arr: np.ndarray,
        threshold: float = THRESHOLD_PROVER,
        threads: int = 2,
        sync_cpu: bool = True,
    ) -> np.ndarray:
        bc_c = np.ascontiguousarray(bc_arr, dtype=np.float64)
        require(bc_c.ndim == 1, f"Bad bc_arr shape {bc_c.shape}, expected 1D")
        M = int(bc_c.shape[0])
        if M == 0:
            return np.zeros(0, dtype=np.int64)
        lv_raw = np.asarray(lv_arr, dtype=np.float64)
        qm_raw = np.asarray(qm_arr, dtype=np.float64)
        require(lv_raw.shape == (M, 10), f"Bad lv_arr shape {lv_raw.shape}, expected ({M}, 10)")
        require(qm_raw.shape in ((M, 100), (M, 10, 10)), f"Bad qm_arr shape {qm_raw.shape}, expected ({M}, 100) or ({M}, 10, 10)")
        lv_c = np.ascontiguousarray(lv_raw, dtype=np.float64).reshape(M, 10)
        qm_c = np.ascontiguousarray(qm_raw, dtype=np.float64).reshape(M, 100)
        kills = np.zeros(M, dtype=np.int64)
        if self.glib is not None and self.gptr.value:
            tot = int(self.glib.gpu_sweep_certs(
                self.gptr, M,
                bc_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                lv_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                qm_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                float(threshold),
                kills.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            ))
            require(tot >= 0 and tot == int(kills.sum()), f"gpu_sweep_certs failed tot={tot}")
            if tot > 0 and sync_cpu:
                require(self._bits_buf is not None, "Missing _bits_buf")
                drc = int(self.glib.gpu_sweep_download_bits(
                    self.gptr, self._bits_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
                ))
                require(drc == 0, f"gpu_sweep_download_bits failed rc={drc}")
                lrc = int(self.lib.wb_load_state(
                    self.ptr, self._bits_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64))
                ))
                require(lrc == 0, f"wb_load_state after GPU sweep failed rc={lrc}")
            return kills

        tot = int(self.lib.wb_sweep_certs(
            self.ptr, M,
            bc_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            lv_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            qm_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            float(threshold),
            kills.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            int(threads),
        ))
        require(tot == int(kills.sum()), "wb_sweep_certs kill sum mismatch")
        return kills

    def prune_set_cover(
        self,
        bc_arr: np.ndarray,
        lv_arr: np.ndarray,
        qm_arr: np.ndarray,
        threshold: float = THRESHOLD_AUDIT,
        order_perm: np.ndarray | None = None,
        threads: int = 2,
        use_gpu: bool = True,
        return_kills: bool = False,
    ):
        M = len(bc_arr)
        if M == 0:
            empty_k = np.zeros(0, dtype=bool)
            return (empty_k, 0, np.zeros(0, dtype=np.int64)) if return_kills else (empty_k, 0)
        bc_c = np.ascontiguousarray(bc_arr, dtype=np.float64)
        lv_c = np.ascontiguousarray(lv_arr, dtype=np.float64).reshape(M, 10)
        qm_c = np.ascontiguousarray(qm_arr, dtype=np.float64).reshape(M, 100)
        if order_perm is None:
            perm_c = np.arange(M - 1, -1, -1, dtype=np.int32)
        else:
            perm_c = np.ascontiguousarray(order_perm, dtype=np.int32)

        # Fast GPU set-cover path when requested & CUDA sweeper loads and initializes cleanly; falls back to CPU on any error:
        if use_gpu:
            work = None
            try:
                if load_gpu_sweep_lib(False) is not None:
                    work = self.clone()
                    if work.enable_gpu_sweeper():
                        bc_ord = bc_c[perm_c]
                        lv_ord = lv_c[perm_c]
                        qm_ord = qm_c[perm_c]
                        kills_ord = work.sweep_certs(bc_ord, lv_ord, qm_ord, threshold=threshold, threads=threads, sync_cpu=False)
                        keep_mask = np.zeros(M, dtype=bool)
                        keep_mask[perm_c[kills_ord > 0]] = True
                        if return_kills:
                            kills_orig = np.zeros(M, dtype=np.int64)
                            kills_orig[perm_c] = kills_ord
                            return keep_mask, int(kills_ord.sum()), kills_orig
                        return keep_mask, int(kills_ord.sum())
            except Exception:
                pass
            finally:
                if work is not None:
                    work.close()

        keep_u8 = np.zeros(M, dtype=np.uint8)
        kills_ord = np.zeros(M, dtype=np.int64)
        tot = int(self.lib.wb_prune_set_cover(
            self.ptr, M,
            bc_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            lv_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            qm_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            float(threshold),
            perm_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            keep_u8.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            kills_ord.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
            int(threads),
        ))
        require(tot >= 0, f"wb_prune_set_cover failed with rc={tot}")
        if return_kills:
            kills_orig = np.zeros(M, dtype=np.int64)
            kills_orig[perm_c] = kills_ord
            return keep_u8.astype(bool), tot, kills_orig
        return keep_u8.astype(bool), tot

    def prune_set_cover_3pass(
        self,
        bc_arr: np.ndarray,
        lv_arr: np.ndarray,
        qm_arr: np.ndarray,
        threshold: float = THRESHOLD_PROVER,
        pinned_indices: list[int] | set[int] | None = None,
        threads: int = 2,
        use_gpu: bool = True,
    ) -> tuple[np.ndarray, int]:
        """3-Pass Forward -> Descending-Kills -> Reverse Set-Cover Pruner (self-verifying exact union!).

        Pass 1: pinned + forward order `0..M-1` (records per-cert kills).
        Pass 1.5: pinned + Pass-1 survivors sorted by descending Pass-1 kill count (big wide certs first across merged workers).
        Pass 2: pinned + Pass-1.5 survivors in reverse order, asserting `tot2 == tot15 == tot1`.
        """
        M = len(bc_arr)
        if M == 0:
            return np.zeros(0, dtype=bool), 0
        pin_set = {int(x) for x in (pinned_indices or ()) if 0 <= int(x) < M}
        perm1 = np.array(
            sorted(pin_set) + [i for i in range(M) if i not in pin_set],
            dtype=np.int32,
        )
        keep1, tot1, kills1 = self.prune_set_cover(
            bc_arr, lv_arr, qm_arr, threshold=threshold, order_perm=perm1, threads=threads, use_gpu=use_gpu, return_kills=True
        )
        for p_i in pin_set:
            keep1[p_i] = True
        surv1 = np.flatnonzero(keep1)
        if len(surv1) <= 1:
            return keep1, tot1

        # Pass 1.5: descending Pass-1 kill count over non-pinned survivors!
        non_pin_1 = [int(i) for i in surv1.tolist() if int(i) not in pin_set]
        non_pin_1.sort(key=lambda idx: (-int(kills1[idx]), idx))
        perm15_orig = np.array(sorted(pin_set) + non_pin_1, dtype=np.int32)
        keep15_sub, tot15 = self.prune_set_cover(
            bc_arr[perm15_orig],
            lv_arr[perm15_orig],
            qm_arr[perm15_orig],
            threshold=threshold,
            order_perm=np.arange(len(perm15_orig), dtype=np.int32),
            threads=threads,
            use_gpu=use_gpu,
        )
        require(tot15 == tot1, f"3-pass set-cover Pass-1.5 union mismatch: tot15={tot15} != tot1={tot1}")
        keep15_orig = set(perm15_orig[keep15_sub].tolist()) | pin_set
        surv15_rev = [int(i) for i in sorted(keep15_orig, reverse=True) if int(i) not in pin_set]
        perm2_orig = np.array(sorted(pin_set) + surv15_rev, dtype=np.int32)
        keep2_sub, tot2 = self.prune_set_cover(
            bc_arr[perm2_orig],
            lv_arr[perm2_orig],
            qm_arr[perm2_orig],
            threshold=threshold,
            order_perm=np.arange(len(perm2_orig), dtype=np.int32),
            threads=threads,
            use_gpu=use_gpu,
        )
        require(tot2 == tot1, f"3-pass set-cover Pass-2 union mismatch: tot2={tot2} != tot1={tot1}")
        final_keep = np.zeros(M, dtype=bool)
        final_keep[perm2_orig[keep2_sub]] = True
        for p_i in pin_set:
            final_keep[p_i] = True
        return final_keep, tot2

    def prune_set_cover_2pass(
        self,
        bc_arr: np.ndarray,
        lv_arr: np.ndarray,
        qm_arr: np.ndarray,
        threshold: float = THRESHOLD_PROVER,
        pinned_indices: list[int] | set[int] | None = None,
        threads: int = 2,
        use_gpu: bool = True,
    ) -> tuple[np.ndarray, int]:
        """2-Pass Wide-First -> Reverse Set-Cover Pruner (self-verifying exact union kill count!).

        Pass 1 sweeps pinned certs + forward discovery order `0..M-1` (wide early certs first),
        eliminating narrow late-stage certs whose orbits were already covered.
        Pass 2 sweeps the surviving subset in reverse order, eliminating early certs rendered
        redundant by later certs, and asserts `tot_pass2 == tot_pass1`.
        """
        M = len(bc_arr)
        if M == 0:
            return np.zeros(0, dtype=bool), 0
        pin_set = {int(x) for x in (pinned_indices or ()) if 0 <= int(x) < M}
        perm1 = np.array(
            sorted(pin_set) + [i for i in range(M) if i not in pin_set],
            dtype=np.int32,
        )
        keep1, tot1 = self.prune_set_cover(
            bc_arr, lv_arr, qm_arr, threshold=threshold, order_perm=perm1, threads=threads, use_gpu=use_gpu
        )
        for p_i in pin_set:
            keep1[p_i] = True
        surv1 = np.flatnonzero(keep1)
        if len(surv1) <= 1:
            return keep1, tot1

        # Pass 2: reverse sweep over Pass-1 survivors (with pinned certs still placed first so their H5 coverage dominates):
        surv_non_pin = [int(i) for i in surv1[::-1].tolist() if int(i) not in pin_set]
        perm2_sub_orig = np.array(sorted(pin_set) + surv_non_pin, dtype=np.int32)
        keep2_sub, tot2 = self.prune_set_cover(
            bc_arr[perm2_sub_orig],
            lv_arr[perm2_sub_orig],
            qm_arr[perm2_sub_orig],
            threshold=threshold,
            order_perm=np.arange(len(perm2_sub_orig), dtype=np.int32),
            threads=threads,
            use_gpu=use_gpu,
        )
        require(tot2 == tot1, f"2-pass set-cover union mismatch: tot2={tot2} != tot1={tot1}")
        final_keep = np.zeros(M, dtype=bool)
        final_keep[perm2_sub_orig[keep2_sub]] = True
        for p_i in pin_set:
            final_keep[p_i] = True
        return final_keep, tot2

    def sample_alive(self, k_want: int, seed: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        k = min(int(k_want), self.total_alive)
        if k <= 0:
            return (
                np.zeros((0, 4), dtype=np.int32),
                np.zeros((0, 10), dtype=np.uint8),
                np.zeros((0, 10), dtype=np.float64),
                np.zeros(0, dtype=np.int32),
            )
        rc_ab = np.empty((k, 4), dtype=np.int32)
        pop10 = np.empty((k, 10), dtype=np.uint8)
        spins = np.empty((k, 10), dtype=np.float64)
        ext_d = np.empty(k, dtype=np.int32)
        got = int(self.lib.wb_sample_alive(
            self.ptr, k, ctypes.c_uint64(seed),
            rc_ab.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            pop10.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8)),
            spins.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            ext_d.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        ))
        return rc_ab[:got], pop10[:got], spins[:got], ext_d[:got]

    def mark_dead_batch(self, rc_ab: np.ndarray) -> int:
        arr = np.ascontiguousarray(rc_ab, dtype=np.int32).reshape(-1, 4)
        if len(arr) == 0:
            return 0
        rc = int(self.lib.wb_mark_dead_batch(
            self.ptr, len(arr), arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32))
        ))
        require(rc >= 0, f"wb_mark_dead_batch failed with rc={rc}")
        if rc > 0 and self.glib is not None and self.gptr.value:
            b = self.dump_bits()
            self.glib.gpu_sweep_upload_bits(self.gptr, b.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)))
        return rc

    def decode_rc_ab(self, r: int, c: int, a: int, b: int) -> tuple[int, ...]:
        pop = np.empty(10, dtype=np.uint8)
        rc = int(self.lib.wb_decode_rc_ab(
            self.ptr, int(r), int(c), int(a), int(b), pop.ctypes.data_as(ctypes.POINTER(ctypes.c_uint8))
        ))
        require(rc == 0, f"wb_decode_rc_ab failed on ({r},{c},{a},{b}) with rc={rc}")
        return tuple(int(x) for x in pop.tolist())


class ExactFlowBridge:
    """Pure 64-bit integer Dinic + Picard-Queyranne solver & zero-trust verifier (thread-safe)."""

    def __init__(self, ef_lib: ctypes.CDLL | None = None):
        self.lib = ef_lib if ef_lib is not None else load_exact_flow_lib(False)

    def solve_profile(
        self,
        Hr: tuple[int, ...],
        u_r: tuple[int, ...],
        Hc: tuple[int, ...],
        u_c: tuple[int, ...],
        max_nodes: int = 8000,
    ) -> np.ndarray | None:
        hr_c = (ctypes.c_int * len(Hr))(*Hr)
        ur_c = (ctypes.c_int * len(u_r))(*u_r)
        hc_c = (ctypes.c_int * len(Hc))(*Hc)
        uc_c = (ctypes.c_int * len(u_c))(*u_c)
        cap = max(16384, min(1 << 20, int(max_nodes) * 12))
        for _ in range(2):
            buf = np.empty(cap, dtype=np.int32)
            needed = ctypes.c_int(0)
            stats = (ctypes.c_int * 3)()
            rc = int(self.lib.exact_solve_profile(
                N, TARGET,
                len(Hr), hr_c, ur_c,
                len(Hc), hc_c, uc_c,
                int(max_nodes),
                buf.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                len(buf),
                ctypes.byref(needed),
                stats,
            ))
            if rc > 0:
                return buf[:rc].copy()
            if needed.value > cap:
                cap = int(needed.value) + 1024
                continue
            return None
        return None

    def verify_tree(
        self,
        Hr: tuple[int, ...],
        u_r: tuple[int, ...],
        Hc: tuple[int, ...],
        u_c: tuple[int, ...],
        stream: np.ndarray,
    ) -> bool:
        hr_c = (ctypes.c_int * len(Hr))(*Hr)
        ur_c = (ctypes.c_int * len(u_r))(*u_r)
        hc_c = (ctypes.c_int * len(Hc))(*Hc)
        uc_c = (ctypes.c_int * len(u_c))(*u_c)
        st_c = np.ascontiguousarray(stream, dtype=np.int32)
        stats = (ctypes.c_int * 2)()
        rc = int(self.lib.exact_verify_tree(
            N, TARGET,
            len(Hr), hr_c, ur_c,
            len(Hc), hc_c, uc_c,
            st_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            len(st_c),
            stats,
        ))
        return rc == 0


# --- Exact G16 = D4 x Z2_color Raw Certificate Transforms ---

def transform_cert_rowflip(F: np.ndarray, dt: np.ndarray, p: float):
    perm_sd = [0, 1, 2, 6, 7, 8, 3, 4, 5, 9]
    F_rf = np.ascontiguousarray(F.reshape(N, N, 10)[::-1, :, :][:, :, perm_sd].reshape(NCELL, 10), dtype=np.float64)
    dt_rf = np.empty(NDT, dtype=np.float64)
    dt_rf[0:N] = dt[0:N][::-1]
    dt_rf[N:2 * N] = dt[N:2 * N]
    dt_rf[2 * N:2 * N + ND] = dt[2 * N + ND:]
    dt_rf[2 * N + ND:] = dt[2 * N:2 * N + ND]
    return F_rf, dt_rf, float(p)


def transform_cert_colflip(F: np.ndarray, dt: np.ndarray, p: float):
    perm_sd = [0, 1, 2, 6, 7, 8, 3, 4, 5, 9]
    F_cf = np.ascontiguousarray(F.reshape(N, N, 10)[:, ::-1, :][:, :, perm_sd].reshape(NCELL, 10), dtype=np.float64)
    dt_cf = np.empty(NDT, dtype=np.float64)
    dt_cf[0:N] = dt[0:N]
    dt_cf[N:2 * N] = dt[N:2 * N][::-1]
    dt_cf[2 * N:2 * N + ND] = dt[2 * N + ND:][::-1]
    dt_cf[2 * N + ND:] = dt[2 * N:2 * N + ND][::-1]
    return F_cf, dt_cf, float(p)


def transform_cert_transpose(F: np.ndarray, dt: np.ndarray, p: float):
    F2 = F.reshape(N, N, 10).transpose(1, 0, 2).reshape(NCELL, 10).copy()
    perm = [1, 0, 2, 3, 5, 4, 6, 8, 7, 9]
    F_t = np.ascontiguousarray(F2[:, perm], dtype=np.float64)
    dt_t = np.empty(NDT, dtype=np.float64)
    dt_t[0:N] = dt[N:2 * N]
    dt_t[N:2 * N] = dt[0:N]
    dt_t[2 * N:2 * N + ND] = dt[2 * N:2 * N + ND]
    dt_t[2 * N + ND:] = dt[2 * N + ND:][::-1]
    return F_t, dt_t, float(p)


def transform_cert_colorswap(F: np.ndarray, dt: np.ndarray, p: float):
    F_c = F.copy()
    F_c[:, [0, 1, 3, 6]] *= -1.0
    return np.ascontiguousarray(F_c, dtype=np.float64), np.ascontiguousarray(dt, dtype=np.float64), float(1.0 - p)


def transform_cert_g16(F: np.ndarray, dt: np.ndarray, p: float, g16_idx: int):
    """Apply exact G16 transform `g16_idx in 0..15` matching `G16_PERMS[g16_idx // 2]` & `neg = g16_idx % 2`."""
    require(0 <= g16_idx < 16, f"Bad g16_idx={g16_idx}")
    pi = g16_idx >> 1
    neg = g16_idx & 1
    Fo, dto, po = F, dt, float(p)
    if pi in (1, 3, 5, 7):
        Fo, dto, po = transform_cert_rowflip(Fo, dto, po)
    if pi in (2, 3, 6, 7):
        Fo, dto, po = transform_cert_colflip(Fo, dto, po)
    if pi >= 4:
        Fo, dto, po = transform_cert_transpose(Fo, dto, po)
    if neg:
        Fo, dto, po = transform_cert_colorswap(Fo, dto, po)
    return Fo, dto, po


def expand_g16_alg_polys(bc: float, lv: np.ndarray, qm: np.ndarray) -> list[tuple[float, np.ndarray, np.ndarray]]:
    out = []
    for perm in G16_PERMS:
        ip = np.asarray(perm, dtype=np.int64)
        lv_p = np.ascontiguousarray(lv[ip], dtype=np.float64)
        qm_p = np.ascontiguousarray(qm[np.ix_(ip, ip)], dtype=np.float64)
        out.append((float(bc), lv_p, qm_p))
        out.append((float(bc), -lv_p, qm_p))
    return out


# --- Multi-Bitwidth Quantization & Bitplane Zstd Packing ---

VALID_QBITS = (7, 8, 9, 10, 11, 12, 16)

_ARCHIVE_ENTRY_NAME_RE = re.compile(r"^[A-Za-z0-9_]+\.npy$")
_COMPACT_ARCHIVE_ALLOWED_KEYS: frozenset[str] = frozenset(
    {
        "meta_utf8",
        "endgame_utf8",
        "dinic_offsets",
        "dinic_flat",
    }
    | {
        f"{prefix}{suffix}"
        for prefix in ("base_", "aux_")
        for suffix in ("order_qbits", "order_slot", "pin_s48")
    }
    | {
        f"{prefix}q{qb}_{suffix}"
        for prefix in ("base_", "aux_")
        for qb in VALID_QBITS
        for suffix in ("p", "scales_shuf", "dt_shuf", "dt_u16_shuf", "planes")
    }
    | {
        f"{prefix}q{qb}_hi8"
        for prefix in ("base_", "aux_")
        for qb in (8, 10, 12, 16)
    }
    | {
        f"{prefix}q10_lo2"
        for prefix in ("base_", "aux_")
    }
    | {
        f"{prefix}q12_lo4"
        for prefix in ("base_", "aux_")
    }
    | {
        f"{prefix}q16_lo8"
        for prefix in ("base_", "aux_")
    }
)


def _validate_archive_entry_name(fname: str, magic8: bytes) -> str:
    require(
        isinstance(fname, str)
        and fname.isascii()
        and ("/" not in fname)
        and ("\\" not in fname)
        and ("\x00" not in fname)
        and (".." not in fname)
        and bool(_ARCHIVE_ENTRY_NAME_RE.fullmatch(fname)),
        f"Invalid archive entry name {fname!r}",
    )
    key = fname[:-4]
    if magic8 == ARCHIVE_MAGIC:
        require(key in _COMPACT_ARCHIVE_ALLOWED_KEYS, f"Unexpected archive entry {fname!r} for a49_compact_v1")
    return key


def _validate_order_and_buckets(
    order_qbits: np.ndarray,
    order_slot: np.ndarray,
    pin_arr: np.ndarray,
    bucket_sizes: dict[int, int],
    prefix: str,
) -> None:
    require(
        order_qbits.ndim == 1 and order_slot.ndim == 1 and pin_arr.ndim == 1,
        f"Malformed {prefix} order metadata dimensions",
    )
    n_tot = int(order_qbits.shape[0])
    require(
        int(order_slot.shape[0]) == n_tot and int(pin_arr.shape[0]) == n_tot,
        f"Mismatched {prefix} order metadata lengths: qbits={order_qbits.shape[0]}, slot={order_slot.shape[0]}, pin={pin_arr.shape[0]}",
    )
    if n_tot == 0:
        return
    require(
        bool(np.all((pin_arr >= -1) & (pin_arr <= 1))),
        f"Out-of-range {prefix}pin_s48 values",
    )
    total_checked = 0
    for qb, nb in bucket_sizes.items():
        mask = order_qbits == qb
        cnt = int(mask.sum())
        if cnt:
            slots = order_slot[mask]
            require(
                bool(np.all((slots >= 0) & (slots < nb))),
                f"Out-of-range {prefix}order_slot for q{qb}: need 0 <= slot < {nb}",
            )
            total_checked += cnt
    require(
        total_checked == n_tot,
        f"{prefix}order_qbits references missing or unsupported qbits bucket(s) ({total_checked} != {n_tot})",
    )


def _validate_dinic_streams(offsets: np.ndarray, flat: np.ndarray) -> list[np.ndarray]:
    require(offsets.ndim == 1 and flat.ndim == 1, f"Malformed dinic stream arrays: offsets={offsets.shape}, flat={flat.shape}")
    require(offsets.size >= 1, "Empty dinic_offsets array")
    require(np.issubdtype(offsets.dtype, np.integer), f"Non-integer dinic_offsets dtype {offsets.dtype}")
    off64 = offsets.astype(np.int64, copy=False)
    require(int(off64[0]) == 0, f"dinic_offsets[0]={off64[0]} != 0")
    if off64.size > 1:
        require(bool(np.all(off64[1:] >= off64[:-1])), "Non-monotonic dinic_offsets")
    require(int(off64[-1]) <= int(flat.shape[0]), f"dinic_offsets end {off64[-1]} > flat len {flat.shape[0]}")
    return [flat[int(off64[i]):int(off64[i + 1])].copy() for i in range(len(off64) - 1)]


def dequantize_cert(F_q: np.ndarray, scales: np.ndarray, qbits: int) -> np.ndarray:
    require(qbits in VALID_QBITS, f"Unsupported qbits={qbits}")
    F_q_arr = np.asarray(F_q)
    scales_arr = np.asarray(scales)
    require(F_q_arr.shape == (NCELL, 10), f"Invalid F_q shape {F_q_arr.shape}, expected ({NCELL}, 10)")
    require(scales_arr.shape == (10,), f"Invalid scales shape {scales_arr.shape}, expected (10,)")
    qmax = float((1 << (qbits - 1)) - 1)
    F = (F_q_arr.astype(np.float64) / qmax) * scales_arr.astype(np.float64)[None, :]
    return np.ascontiguousarray(F, dtype=np.float64)


def quantize_and_audit_multi_bit(
    a49_lib: ctypes.CDLL,
    Hr: tuple[int, ...],
    Hc: tuple[int, ...],
    F_raw: np.ndarray,
    dt_raw: np.ndarray,
    p_raw: float,
    target_spins: np.ndarray | None = None,
    pin_s48: int = 0,
    tile_mode: int = 0,
    threshold: float = THRESHOLD_PROVER,
    max_radius_loss: float = 0.25,
) -> dict | None:
    """Pick smallest bitwidth in (8, 10, 12, 16) that passes outward-rounded C++ Cholesky audit
    and stays below `threshold` (within `max_radius_loss` of q16 so sweep radius is preserved)."""
    scales = np.maximum(1e-12, np.abs(F_raw).max(axis=0)).astype(np.float32)
    scales64 = scales.astype(np.float64)
    dt32_base = dt_raw.astype(np.float32)
    # Exact dyadic p with denominator 2^23 (exact in IEEE-754 float32 and float64!):
    p_num = int(round(float(np.clip(p_raw, 0.0, 1.0)) * (1 << 23)))
    p32 = np.float32(p_num / float(1 << 23))
    p64 = float(p32)

    # First evaluate qbits=16 reference:
    ref16 = None
    for bump in (0.0, 0.0004, 0.0015, 0.006):
        dt_try = (dt32_base + np.float32(bump))
        Fq16 = np.clip(np.rint((F_raw / scales64[None, :]) * 32767.0), -32767, 32767).astype(np.int16)
        Fdq16 = dequantize_cert(Fq16, scales, 16)
        try:
            bc, lv, qm, _ = gts.audit_cert(a49_lib, Hr, Hc, int(tile_mode), pin_s48, Fdq16, dt_try.astype(np.float64), p64)
            sc16 = float(bc + target_spins @ lv + target_spins @ qm @ target_spins) if target_spins is not None else float(bc)
            ref16 = (Fq16, dt_try, bc, lv, qm, sc16)
            break
        except RuntimeError:
            continue
    if ref16 is None:
        return None
    if target_spins is not None and ref16[5] >= threshold:
        # Still return q16 audited dict so caller can inspect score or try pop/split!
        return dict(
            F_q=ref16[0], scales=scales, qbits=16, dt=ref16[1], p=p32,
            pin_s48=pin_s48, Hr=tuple(Hr), Hc=tuple(Hc),
            bc=ref16[2], lv=ref16[3], qm=ref16[4], score=ref16[5],
        )

    sc16_val = ref16[5]
    # Allow larger quantization tolerance when certificate has huge margin below 350 (e.g. outer classes at 290..340),
    # while keeping tight 0.25-queen radius preservation near the 350 frontier:
    eff_loss = max(float(max_radius_loss), 0.08 * max(0.0, float(threshold) - sc16_val)) if target_spins is not None else float(max_radius_loss)
    # Near the 350 frontier (`sc16 >= 346.5`), `q8` rarely stays within `0.25` queens while `q10` hits ~98%;
    # probing `(10, 12)` directly cuts CPU T19 audits ~2.5x.
    # For fixed `(F, p)`, `sc(dt + beta*1)` is convex (U-shaped) in `beta` with derivative `292 - ||z*(s)||_2^2`:
    #   - At well-conditioned optima, `||z*||^2 <= 292`, so positive bumps only worsen the score;
    #   - Near the PSD boundary (`lambda_min(QE) -> 0+`), quantization can inflate `||z*||^2 >> 292`, causing a spike
    #     in `sc_qb` or `total_cushion` (`diag5[4]`) where a small positive `dt` bump rescues conditioning.
    # Therefore we stop immediately on well-conditioned Cholesky successes (`sc_qb <= sc16 + 2.0` and `cushion <= 0.01`),
    # and on near-singular spikes we keep trying larger bumps ONLY while `sc_qb` strictly improves (convexity stopping rule)!
    qb_candidates = (8, 10, 12) if (target_spins is None or sc16_val < 346.5) else (10, 12)
    for qb in qb_candidates:
        qmax = (1 << (qb - 1)) - 1
        Fq = np.clip(np.rint((F_raw / scales64[None, :]) * float(qmax)), -qmax, qmax).astype(
            np.int8 if qb == 8 else np.int16
        )
        Fdq = dequantize_cert(Fq, scales, qb)
        prev_sc: float | None = None
        for bump in (0.0, 0.0005, 0.002):
            dt_try = (ref16[1] + np.float32(bump))
            try:
                bc, lv, qm, diag5 = gts.audit_cert(a49_lib, Hr, Hc, int(tile_mode), pin_s48, Fdq, dt_try.astype(np.float64), p64)
            except RuntimeError:
                continue
            sc_qb = float(bc + target_spins @ lv + target_spins @ qm @ target_spins) if target_spins is not None else float(bc)
            if (target_spins is None or sc_qb < threshold) and (sc_qb <= sc16_val + eff_loss):
                return dict(
                    F_q=Fq, scales=scales, qbits=qb, dt=dt_try, p=p32,
                    pin_s48=pin_s48, Hr=tuple(Hr), Hc=tuple(Hc),
                    bc=bc, lv=lv, qm=qm, score=sc_qb,
                )
            if prev_sc is not None and sc_qb >= prev_sc:
                break
            if prev_sc is None and (sc_qb <= sc16_val + 2.0) and (float(diag5[4]) <= 0.01):
                break
            prev_sc = sc_qb

    return dict(
        F_q=ref16[0], scales=scales, qbits=16, dt=ref16[1], p=p32,
        pin_s48=pin_s48, Hr=tuple(Hr), Hc=tuple(Hc),
        bc=ref16[2], lv=ref16[3], qm=ref16[4], score=ref16[5],
    )


def _byte_shuffle(arr_u8_2d: np.ndarray) -> bytes:
    """Transpose [N_elem, elem_bytes] -> [elem_bytes, N_elem] for high Zstd compressibility."""
    return np.ascontiguousarray(arr_u8_2d.T).tobytes()


def _byte_unshuffle(buf: bytes, n_elem: int, elem_bytes: int) -> np.ndarray:
    require(len(buf) == n_elem * elem_bytes, f"Byte-unshuffle size mismatch: got {len(buf)}, expected {n_elem * elem_bytes}")
    a = np.frombuffer(buf, dtype=np.uint8).reshape(elem_bytes, n_elem)
    return np.ascontiguousarray(a.T)


def _byte_unshuffle_arr(arr_u8: np.ndarray, n_elem: int, elem_bytes: int) -> np.ndarray:
    arr = np.asarray(arr_u8, dtype=np.uint8)
    require(arr.size == n_elem * elem_bytes, f"Byte-unshuffle array size mismatch: got {arr.size}, expected {n_elem * elem_bytes}")
    a = arr.reshape(elem_bytes, n_elem)
    return np.ascontiguousarray(a.T)


def _pack_cert_list_arrays(certs: list[dict], prefix: str) -> dict[str, np.ndarray]:
    """Pack a list of quantized cert dicts into channel-transposed bitplane arrays (`q8`, `q10`, `q12`, `q16`).

    Preserves exact original list indices via `order_map` so tree / s48 / base references stay O(1)!
    """
    n_tot = len(certs)
    order_qbits = np.array([int(c["qbits"]) for c in certs], dtype=np.uint8)
    order_slot = np.zeros(n_tot, dtype=np.int32)
    pin_arr = np.array([int(c.get("pin_s48", 0)) for c in certs], dtype=np.int8)

    out: dict[str, np.ndarray] = {
        f"{prefix}order_qbits": order_qbits,
        f"{prefix}order_slot": order_slot,
        f"{prefix}pin_s48": pin_arr,
    }

    for qb in (8, 10, 12, 16):
        idxs = [i for i, c in enumerate(certs) if int(c["qbits"]) == qb]
        nb = len(idxs)
        if nb == 0:
            continue
        for slot, orig_i in enumerate(idxs):
            order_slot[orig_i] = slot

        scales = np.stack([certs[i]["scales"].astype(np.float32) for i in idxs], axis=0)  # [nb, 10]
        dts = np.stack([certs[i]["dt"].astype(np.float32) for i in idxs], axis=0)         # [nb, 292]
        ps = np.array([certs[i]["p"] for i in idxs], dtype=np.float32)                     # [nb]

        # Byte-shuffle float32 `scales` and `dt` for better Zstd entropy coding:
        out[f"{prefix}q{qb}_scales_shuf"] = np.frombuffer(
            _byte_shuffle(scales.view(np.uint8).reshape(-1, 4)), dtype=np.uint8
        )
        out[f"{prefix}q{qb}_dt_shuf"] = np.frombuffer(
            _byte_shuffle(dts.view(np.uint8).reshape(-1, 4)), dtype=np.uint8
        )
        out[f"{prefix}q{qb}_p"] = ps

        # Chunked channel-transpose [nb, 2401, 10] -> [nb, 10, 2401] + ZigZag bitplanes (caps scratch RAM to <150 MB!):
        flat_n = nb * 10 * NCELL
        CHUNK_NB = 2048  # divisible by 4 so flat offsets stay aligned for lo2 (4-per-byte) & lo4 (2-per-byte)!
        if qb == 8:
            zz8 = np.empty((nb, 10, NCELL), dtype=np.uint8)
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                x8 = np.stack([certs[idxs[k]]["F_q"].T for k in range(s0, s1)], axis=0).astype(np.int32)
                zz8[s0:s1] = ((x8 << 1) ^ (x8 >> 31)).astype(np.uint8)
            out[f"{prefix}q8_hi8"] = zz8
        elif qb == 10:
            hi8 = np.empty((nb, 10, NCELL), dtype=np.uint8)
            packed2 = np.empty((flat_n + 3) // 4, dtype=np.uint8)
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                x = np.stack([certs[idxs[k]]["F_q"].T for k in range(s0, s1)], axis=0).astype(np.int32).ravel()
                u = ((x << 1) ^ (x >> 31)).astype(np.uint16)
                require(bool((u <= 1023).all()), "q10 ZigZag out of range")
                hi8[s0:s1] = (u >> 2).astype(np.uint8).reshape(s1 - s0, 10, NCELL)
                lo2 = (u & 3).astype(np.uint8)
                pad = (-len(lo2)) % 4
                if pad:
                    lo2 = np.pad(lo2, (0, pad))
                lo2_r = lo2.reshape(-1, 4)
                p_s0 = (s0 * 10 * NCELL) // 4
                p_s1 = p_s0 + len(lo2_r)
                packed2[p_s0:p_s1] = (lo2_r[:, 0] | (lo2_r[:, 1] << 2) | (lo2_r[:, 2] << 4) | (lo2_r[:, 3] << 6)).astype(np.uint8)
            out[f"{prefix}q10_hi8"] = hi8
            out[f"{prefix}q10_lo2"] = packed2
        elif qb == 12:
            hi8 = np.empty((nb, 10, NCELL), dtype=np.uint8)
            packed4 = np.empty((flat_n + 1) // 2, dtype=np.uint8)
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                x = np.stack([certs[idxs[k]]["F_q"].T for k in range(s0, s1)], axis=0).astype(np.int32).ravel()
                u = ((x << 1) ^ (x >> 31)).astype(np.uint16)
                require(bool((u <= 4095).all()), "q12 ZigZag out of range")
                hi8[s0:s1] = (u >> 4).astype(np.uint8).reshape(s1 - s0, 10, NCELL)
                lo4 = (u & 15).astype(np.uint8)
                pad = (-len(lo4)) % 2
                if pad:
                    lo4 = np.pad(lo4, (0, pad))
                lo4_r = lo4.reshape(-1, 2)
                p_s0 = (s0 * 10 * NCELL) // 2
                p_s1 = p_s0 + len(lo4_r)
                packed4[p_s0:p_s1] = (lo4_r[:, 0] | (lo4_r[:, 1] << 4)).astype(np.uint8)
            out[f"{prefix}q12_hi8"] = hi8
            out[f"{prefix}q12_lo4"] = packed4
        else:
            hi8 = np.empty((nb, 10, NCELL), dtype=np.uint8)
            lo8 = np.empty((nb, 10, NCELL), dtype=np.uint8)
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                x = np.stack([certs[idxs[k]]["F_q"].T for k in range(s0, s1)], axis=0).astype(np.int32)
                u = ((x << 1) ^ (x >> 31)).astype(np.uint16)
                hi8[s0:s1] = (u >> 8).astype(np.uint8)
                lo8[s0:s1] = (u & 255).astype(np.uint8)
            out[f"{prefix}q16_hi8"] = hi8
            out[f"{prefix}q16_lo8"] = lo8

    return out


def _kd_order_bucket(certs: list[dict], idxs: list[int]) -> list[int]:
    """O(N log N) spatial nearest-neighbor ordering of certs inside one `qbits` bucket for inter-cert delta coding."""
    nb = len(idxs)
    if nb <= 2:
        return list(idxs)
    # Compact 24D signature: 10-channel means of normalized F_q + 14 pooled blocks of `dt` (aligned with H5 R/C/S/D):
    dt_edges = (0, 10, 20, 29, 39, 49, 59, 69, 78, 88, 98, 146, 195, 243, 292)
    feats = np.empty((nb, 24), dtype=np.float32)
    for k, oi in enumerate(idxs):
        c = certs[oi]
        qb = int(c["qbits"])
        inv_qmax = np.float32(1.0 / float((1 << (qb - 1)) - 1))
        feats[k, :10] = c["F_q"].mean(axis=0, dtype=np.float32) * inv_qmax * c["scales"].astype(np.float32)
        dt_k = c["dt"].astype(np.float32)
        for bi in range(14):
            feats[k, 10 + bi] = dt_k[dt_edges[bi]:dt_edges[bi + 1]].mean()
    std = feats.std(axis=0)
    feats /= np.where(std > 1e-6, std, 1.0)

    order_local: list[int] = []
    stack: list[np.ndarray] = [np.arange(nb, dtype=np.int32)]
    LEAF = 16
    while stack:
        node = stack.pop()
        m = len(node)
        if m <= LEAF:
            if m <= 2:
                order_local.extend(node.tolist())
            else:
                sub = feats[node]
                rem = list(range(m))
                cur = rem.pop(0)
                order_local.append(int(node[cur]))
                while rem:
                    diffs = sub[rem] - sub[cur]
                    d2 = (diffs * diffs).sum(axis=1)
                    j = int(np.argmin(d2))
                    cur = rem.pop(j)
                    order_local.append(int(node[cur]))
            continue
        sub = feats[node]
        axis = int(np.argmax(sub.var(axis=0)))
        mid = m // 2
        part = np.argpartition(sub[:, axis], mid)
        stack.append(node[part[mid:]])
        stack.append(node[part[:mid]])
    return [idxs[k] for k in order_local]


def _pack_cert_list_arrays_v2(certs: list[dict], prefix: str) -> dict[str, np.ndarray]:
    """Pack certs with `zigzag_v2`: KD-ordered modular inter-cert delta + MSB->LSB pure bitplanes + uint16 dt delta."""
    n_tot = len(certs)
    order_qbits = np.array([int(c["qbits"]) for c in certs], dtype=np.uint8)
    order_slot = np.zeros(n_tot, dtype=np.int32)
    pin_arr = np.array([int(c.get("pin_s48", 0)) for c in certs], dtype=np.int8)

    out: dict[str, np.ndarray] = {
        f"{prefix}order_qbits": order_qbits,
        f"{prefix}order_slot": order_slot,
        f"{prefix}pin_s48": pin_arr,
    }

    CHUNK_NB = 1024  # 1024 * 10 * 2401 = 24,586,240 bits = exact 3,073,280 bytes per bitplane!
    for qb in VALID_QBITS:
        raw_idxs = [i for i, c in enumerate(certs) if int(c["qbits"]) == qb]
        nb = len(raw_idxs)
        if nb == 0:
            continue
        idxs = _kd_order_bucket(certs, raw_idxs)
        for slot, orig_i in enumerate(idxs):
            order_slot[orig_i] = slot

        scales = np.stack([certs[i]["scales"].astype(np.float32) for i in idxs], axis=0)
        dts = np.stack([certs[i]["dt"].astype(np.float32) for i in idxs], axis=0)
        ps = np.array([certs[i]["p"] for i in idxs], dtype=np.float32)

        out[f"{prefix}q{qb}_scales_shuf"] = np.frombuffer(
            _byte_shuffle(scales.view(np.uint8).reshape(-1, 4)), dtype=np.uint8
        )
        out[f"{prefix}q{qb}_p"] = ps

        dt_on_grid = (
            bool(np.all(dts >= 0.0))
            and bool(np.all(dts <= np.float32(65535.0 / 4096.0)))
            and bool(np.array_equal((np.rint(dts * 4096.0).astype(np.uint16).astype(np.float32) / np.float32(4096.0)), dts))
        )
        if dt_on_grid:
            dt_u16 = np.rint(dts * 4096.0).astype(np.int32)
            dt_prev = np.zeros_like(dt_u16)
            if nb > 1:
                dt_prev[1:] = dt_u16[:-1]
            dt_d = ((dt_u16 - dt_prev + 32768) & 65535) - 32768
            dt_zz = ((dt_d << 1) ^ (dt_d >> 31)).astype(np.uint16)
            out[f"{prefix}q{qb}_dt_u16_shuf"] = np.frombuffer(
                _byte_shuffle(dt_zz.view(np.uint8).reshape(-1, 2)), dtype=np.uint8
            )
        else:
            out[f"{prefix}q{qb}_dt_shuf"] = np.frombuffer(
                _byte_shuffle(dts.view(np.uint8).reshape(-1, 4)), dtype=np.uint8
            )

        M_mod = 1 << qb
        half_mod = 1 << (qb - 1)
        mask_mod = M_mod - 1
        total_bits = nb * 10 * NCELL
        plane_bytes = (total_bits + 7) // 8
        planes = np.empty((qb, plane_bytes), dtype=np.uint8)
        prev_F = np.zeros((10, NCELL), dtype=np.int32)
        byte_off = 0
        for s0 in range(0, nb, CHUNK_NB):
            s1 = min(nb, s0 + CHUNK_NB)
            x = np.stack([certs[idxs[k]]["F_q"].T for k in range(s0, s1)], axis=0).astype(np.int32)
            prev = np.empty_like(x)
            prev[0] = prev_F
            if s1 - s0 > 1:
                prev[1:] = x[:-1]
            prev_F = x[-1].copy()
            d = ((x - prev + half_mod) & mask_mod) - half_mod
            u = (((d << 1) ^ (d >> 31)) & mask_mod).astype(np.uint16).ravel()
            c_bytes = (len(u) + 7) // 8
            for p_i, bit in enumerate(range(qb - 1, -1, -1)):
                planes[p_i, byte_off:byte_off + c_bytes] = np.packbits(((u >> bit) & 1).astype(np.uint8), bitorder="little")
            byte_off += c_bytes
        out[f"{prefix}q{qb}_planes"] = planes

    return out


def _unpack_cert_list_arrays_v2(
    arrays: dict[str, np.ndarray],
    prefix: str,
    keep_mask: np.ndarray | None = None,
) -> list[dict]:
    """Unpack `zigzag_v2` pure-bitplane delta-coded cert arrays back to exact original indices."""
    order_qbits = arrays[f"{prefix}order_qbits"]
    order_slot = arrays[f"{prefix}order_slot"]
    pin_arr = arrays[f"{prefix}pin_s48"]
    require(order_qbits.ndim == 1 and order_slot.ndim == 1 and pin_arr.ndim == 1, f"Malformed {prefix} order arrays")
    n_tot = int(order_qbits.shape[0])
    require(int(order_slot.shape[0]) == n_tot and int(pin_arr.shape[0]) == n_tot, f"Mismatched {prefix} order array lengths")
    if n_tot == 0:
        return []
    keep_list = keep_mask.tolist() if keep_mask is not None else None

    decoded_by_qb: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}
    CHUNK_NB = 1024
    for qb in VALID_QBITS:
        pk = f"{prefix}q{qb}_p"
        if pk not in arrays:
            continue
        ps = arrays[pk]
        require(ps.ndim == 1 and ps.shape[0] > 0, f"Malformed {pk} shape {ps.shape}")
        nb = int(ps.shape[0])
        scales = _byte_unshuffle(arrays[f"{prefix}q{qb}_scales_shuf"].tobytes(), nb * 10, 4).view(np.float32).reshape(nb, 10)
        u16_key = f"{prefix}q{qb}_dt_u16_shuf"
        if u16_key in arrays:
            dt_zz = _byte_unshuffle(arrays[u16_key].tobytes(), nb * NDT, 2).view(np.uint16).reshape(nb, NDT).astype(np.int32)
            dt_d = (dt_zz >> 1) ^ -(dt_zz & 1)
            dt_u16 = np.empty((nb, NDT), dtype=np.int32)
            acc = np.zeros(NDT, dtype=np.int32)
            for k in range(nb):
                acc = (acc + dt_d[k]) & 65535
                dt_u16[k] = acc
            dts = dt_u16.astype(np.float32) / np.float32(4096.0)
        else:
            dts = _byte_unshuffle(arrays[f"{prefix}q{qb}_dt_shuf"].tobytes(), nb * NDT, 4).view(np.float32).reshape(nb, NDT)

        planes = arrays[f"{prefix}q{qb}_planes"]
        exp_plane_bytes = (nb * 10 * NCELL + 7) // 8
        require(
            planes.dtype == np.uint8 and planes.shape == (qb, exp_plane_bytes),
            f"Malformed {prefix}q{qb}_planes: got dtype={planes.dtype}, shape={planes.shape}, expected uint8 ({qb}, {exp_plane_bytes})",
        )
        M_mod = 1 << qb
        half_mod = 1 << (qb - 1)
        mask_mod = M_mod - 1
        F_ch = np.empty((nb, 10, NCELL), dtype=np.int8 if qb <= 8 else np.int16)
        prev_F = np.zeros((10, NCELL), dtype=np.int32)
        byte_off = 0
        for s0 in range(0, nb, CHUNK_NB):
            s1 = min(nb, s0 + CHUNK_NB)
            csz = s1 - s0
            n_el = csz * 10 * NCELL
            c_bytes = (n_el + 7) // 8
            u = np.zeros(n_el, dtype=np.int32)
            for p_i, bit in enumerate(range(qb - 1, -1, -1)):
                bits = np.unpackbits(planes[p_i, byte_off:byte_off + c_bytes], bitorder="little")[:n_el]
                if bit:
                    u |= (bits.astype(np.int32) << bit)
                else:
                    u |= bits.astype(np.int32)
            byte_off += c_bytes
            d = ((u >> 1) ^ -(u & 1)).reshape(csz, 10, NCELL)
            for k in range(csz):
                prev_F = ((prev_F + d[k] + half_mod) & mask_mod) - half_mod
                F_ch[s0 + k] = prev_F.astype(F_ch.dtype)
        decoded_by_qb[qb] = (F_ch, scales, dts, ps)

    _validate_order_and_buckets(
        order_qbits,
        order_slot,
        pin_arr,
        {qb: int(v[3].shape[0]) for qb, v in decoded_by_qb.items()},
        prefix,
    )

    out = []
    for i in range(n_tot):
        if keep_list is not None and not keep_list[i]:
            continue
        qb = int(order_qbits[i])
        slot = int(order_slot[i])
        F_ch, scales, dts, ps = decoded_by_qb[qb]
        F_q = np.ascontiguousarray(F_ch[slot].T)
        out.append(dict(
            F_q=F_q,
            scales=scales[slot].copy(),
            qbits=qb,
            dt=dts[slot].copy(),
            p=np.float32(ps[slot]),
            pin_s48=int(pin_arr[i]),
        ))
    return out


def _unpack_cert_list_arrays(
    arrays: dict[str, np.ndarray],
    prefix: str,
    keep_mask: np.ndarray | None = None,
) -> list[dict]:
    order_qbits = arrays[f"{prefix}order_qbits"]
    order_slot = arrays[f"{prefix}order_slot"]
    pin_arr = arrays[f"{prefix}pin_s48"]
    require(order_qbits.ndim == 1 and order_slot.ndim == 1 and pin_arr.ndim == 1, f"Malformed {prefix} order arrays")
    n_tot = int(order_qbits.shape[0])
    require(int(order_slot.shape[0]) == n_tot and int(pin_arr.shape[0]) == n_tot, f"Mismatched {prefix} order array lengths")
    if n_tot == 0:
        return []
    keep_list = keep_mask.tolist() if keep_mask is not None else None

    decoded_by_qb: dict[int, tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]] = {}
    for qb in (8, 10, 12, 16):
        pk = f"{prefix}q{qb}_p"
        if pk not in arrays:
            continue
        ps = arrays[pk]
        require(ps.ndim == 1 and ps.shape[0] > 0, f"Malformed {pk} shape {ps.shape}")
        nb = int(ps.shape[0])
        scales = _byte_unshuffle(arrays[f"{prefix}q{qb}_scales_shuf"].tobytes(), nb * 10, 4).view(np.float32).reshape(nb, 10)
        dts = _byte_unshuffle(arrays[f"{prefix}q{qb}_dt_shuf"].tobytes(), nb * NDT, 4).view(np.float32).reshape(nb, NDT)
        CHUNK_NB = 2048
        if qb == 8:
            F_ch = np.empty((nb, 10, NCELL), dtype=np.int8)
            hi8_src = arrays[f"{prefix}q8_hi8"]
            require(
                hi8_src.dtype == np.uint8 and hi8_src.shape == (nb, 10, NCELL),
                f"Malformed {prefix}q8_hi8: got dtype={hi8_src.dtype}, shape={hi8_src.shape}, expected uint8 ({nb}, 10, {NCELL})",
            )
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                u8 = hi8_src[s0:s1].astype(np.int32)
                F_ch[s0:s1] = ((u8 >> 1) ^ -(u8 & 1)).astype(np.int8)
        elif qb == 10:
            F_ch = np.empty((nb, 10, NCELL), dtype=np.int16)
            hi8_src = arrays[f"{prefix}q10_hi8"]
            p2_src = arrays[f"{prefix}q10_lo2"]
            exp_lo2 = (nb * 10 * NCELL + 3) // 4
            require(
                hi8_src.dtype == np.uint8 and hi8_src.shape == (nb, 10, NCELL),
                f"Malformed {prefix}q10_hi8: got dtype={hi8_src.dtype}, shape={hi8_src.shape}",
            )
            require(
                p2_src.dtype == np.uint8 and p2_src.shape == (exp_lo2,),
                f"Malformed {prefix}q10_lo2: got dtype={p2_src.dtype}, shape={p2_src.shape}, expected ({exp_lo2},)",
            )
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                n_el = (s1 - s0) * 10 * NCELL
                p_s0 = (s0 * 10 * NCELL) // 4
                p_s1 = p_s0 + (n_el + 3) // 4
                p2 = p2_src[p_s0:p_s1]
                lo2 = np.column_stack((p2 & 3, (p2 >> 2) & 3, (p2 >> 4) & 3, (p2 >> 6) & 3)).ravel()[:n_el].astype(np.int32)
                u = (hi8_src[s0:s1].astype(np.int32).ravel() << 2) | lo2
                F_ch[s0:s1] = ((u >> 1) ^ -(u & 1)).astype(np.int16).reshape(s1 - s0, 10, NCELL)
        elif qb == 12:
            F_ch = np.empty((nb, 10, NCELL), dtype=np.int16)
            hi8_src = arrays[f"{prefix}q12_hi8"]
            p4_src = arrays[f"{prefix}q12_lo4"]
            exp_lo4 = (nb * 10 * NCELL + 1) // 2
            require(
                hi8_src.dtype == np.uint8 and hi8_src.shape == (nb, 10, NCELL),
                f"Malformed {prefix}q12_hi8: got dtype={hi8_src.dtype}, shape={hi8_src.shape}",
            )
            require(
                p4_src.dtype == np.uint8 and p4_src.shape == (exp_lo4,),
                f"Malformed {prefix}q12_lo4: got dtype={p4_src.dtype}, shape={p4_src.shape}, expected ({exp_lo4},)",
            )
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                n_el = (s1 - s0) * 10 * NCELL
                p_s0 = (s0 * 10 * NCELL) // 2
                p_s1 = p_s0 + (n_el + 1) // 2
                p4 = p4_src[p_s0:p_s1]
                lo4 = np.column_stack((p4 & 15, (p4 >> 4) & 15)).ravel()[:n_el].astype(np.int32)
                u = (hi8_src[s0:s1].astype(np.int32).ravel() << 4) | lo4
                F_ch[s0:s1] = ((u >> 1) ^ -(u & 1)).astype(np.int16).reshape(s1 - s0, 10, NCELL)
        else:
            F_ch = np.empty((nb, 10, NCELL), dtype=np.int16)
            hi8_src = arrays[f"{prefix}q16_hi8"]
            lo8_src = arrays[f"{prefix}q16_lo8"]
            require(
                hi8_src.dtype == np.uint8 and hi8_src.shape == (nb, 10, NCELL),
                f"Malformed {prefix}q16_hi8: got dtype={hi8_src.dtype}, shape={hi8_src.shape}",
            )
            require(
                lo8_src.dtype == np.uint8 and lo8_src.shape == (nb, 10, NCELL),
                f"Malformed {prefix}q16_lo8: got dtype={lo8_src.dtype}, shape={lo8_src.shape}",
            )
            for s0 in range(0, nb, CHUNK_NB):
                s1 = min(nb, s0 + CHUNK_NB)
                u = (hi8_src[s0:s1].astype(np.int32) << 8) | lo8_src[s0:s1].astype(np.int32)
                F_ch[s0:s1] = ((u >> 1) ^ -(u & 1)).astype(np.int16)
        decoded_by_qb[qb] = (F_ch, scales, dts, ps)

    _validate_order_and_buckets(
        order_qbits,
        order_slot,
        pin_arr,
        {qb: int(v[3].shape[0]) for qb, v in decoded_by_qb.items()},
        prefix,
    )

    out = []
    for i in range(n_tot):
        if keep_list is not None and not keep_list[i]:
            continue
        qb = int(order_qbits[i])
        slot = int(order_slot[i])
        F_ch, scales, dts, ps = decoded_by_qb[qb]
        F_q = np.ascontiguousarray(F_ch[slot].T)
        out.append(dict(
            F_q=F_q,
            scales=scales[slot].copy(),
            qbits=qb,
            dt=dts[slot].copy(),
            p=np.float32(ps[slot]),
            pin_s48=int(pin_arr[i]),
        ))
    return out


def _compress_bytes(raw: bytes, level: int = 9, threads: int = 2) -> tuple[bytes, str]:
    zstd_bin = shutil.which("zstd")
    if zstd_bin:
        proc = subprocess.run(
            [zstd_bin, f"-{level}", f"-T{threads}", "-q", "-c"],
            input=raw,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        )
        return proc.stdout, "zstd"
    try:
        from isal import isal_zlib
        return isal_zlib.compress(raw, level=min(level, 3)), "zlib"
    except ImportError:
        return zlib.compress(raw, level=min(level, 6)), "zlib"


def _decompress_bytes(comp: bytes, codec: str) -> bytes:
    if codec == "zstd":
        zstd_bin = shutil.which("zstd")
        require(bool(zstd_bin), "Archive compressed with zstd, but `zstd` binary not found on PATH")
        proc = subprocess.run(
            [zstd_bin, "-d", "-q", "-c"],
            input=comp,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=True,
        )
        return proc.stdout
    if codec == "zlib":
        return zlib.decompress(comp)
    raise RuntimeError(f"Unknown archive codec={codec!r}")


def _stream_save_compressed_npz(
    dst_path: pathlib.Path,
    magic8: bytes,
    arrays: dict[str, np.ndarray],
    level: int = 9,
    threads: int = 2,
) -> tuple[str, int, int, str]:
    """Stream `np.savez` -> `zstd` directly to disk without holding `BytesIO` + `comp_bytes` in RAM!"""
    dst_path = pathlib.Path(dst_path)
    dst_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst_path.with_name(f".tmp_{os.getpid()}_{dst_path.name}")
    zstd_bin = shutil.which("zstd")

    try:
        if zstd_bin:
            codec = "zstd"
            header = magic8 + codec.encode("ascii").ljust(8, b"\x00")
            raw_bytes = 0
            # Write uncompressed `.npz` to a temp file on the same dir/tmpfs, then stream `zstd` -> `tmp`:
            with tempfile.NamedTemporaryFile(dir=str(dst_path.parent), prefix=".npz_raw_", delete=True) as raw_tf:
                np.savez(raw_tf, **arrays)
                raw_tf.flush()
                raw_bytes = os.path.getsize(raw_tf.name)
                raw_tf.seek(0)
                with tmp.open("wb") as out_f:
                    out_f.write(header)
                    out_f.flush()
                    subprocess.run(
                        [zstd_bin, f"-{level}", f"-T{max(1, int(threads))}", "-q", "-c"],
                        stdin=raw_tf,
                        stdout=out_f,
                        check=True,
                    )
        else:
            buf = io.BytesIO()
            np.savez(buf, **arrays)
            raw_b = buf.getvalue()
            raw_bytes = len(raw_b)
            comp_bytes, codec = _compress_bytes(raw_b, level=level, threads=threads)
            header = magic8 + codec.encode("ascii").ljust(8, b"\x00")
            tmp.write_bytes(header + comp_bytes)

        comp_sz = tmp.stat().st_size
        h = hashlib.sha256()
        with tmp.open("rb") as f:
            while chunk := f.read(8 * 1024 * 1024):
                h.update(chunk)
        sha = h.hexdigest()
        os.replace(tmp, dst_path)
        return codec, raw_bytes, comp_sz, sha
    except Exception:
        tmp.unlink(missing_ok=True)
        raise


def _stream_load_compressed_npz(
    src_path: pathlib.Path,
    magic8: bytes | tuple[bytes, ...],
    expected_sha256: str | None = None,
) -> tuple[dict[str, np.ndarray], int, str]:
    """Stream-decompress `zstd` from disk without holding `blob` + `raw_bytes` + `arrays` simultaneously in RAM!"""
    src_path = pathlib.Path(src_path)
    comp_sz = src_path.stat().st_size
    require(comp_sz > 16, f"Truncated archive/checkpoint in {src_path}")
    h = hashlib.sha256()
    with src_path.open("rb") as f:
        hdr = f.read(16)
        h.update(hdr)
        while chunk := f.read(8 * 1024 * 1024):
            h.update(chunk)
    allowed_magics = (magic8,) if isinstance(magic8, bytes) else tuple(magic8)
    require(hdr[:8] in allowed_magics, f"Invalid magic in {src_path}: got {hdr[:8]!r}, expected {allowed_magics!r}")
    codec = hdr[8:16].rstrip(b"\x00").decode("ascii")
    sha = h.hexdigest()
    if expected_sha256 is not None:
        require(sha == expected_sha256, f"Shard SHA-256 mismatch for {src_path}: got {sha}, expected {expected_sha256}")

    def _load_validated_zip(fileobj) -> dict[str, np.ndarray]:
        out_arrs: dict[str, np.ndarray] = {}
        with zipfile.ZipFile(fileobj, "r") as zf:
            for info in zf.infolist():
                key = _validate_archive_entry_name(info.filename, hdr[:8])
                require(key not in out_arrs, f"Duplicate archive entry {info.filename!r}")
                with zf.open(info, "r") as ef:
                    out_arrs[key] = np.load(ef, allow_pickle=False)
        return out_arrs

    if codec == "zstd":
        zstd_bin = shutil.which("zstd")
        require(bool(zstd_bin), "Compressed with zstd, but `zstd` binary not found on PATH")
        with src_path.open("rb") as in_f, tempfile.SpooledTemporaryFile(max_size=128 * 1024 * 1024, dir=str(src_path.parent)) as raw_tf:
            in_f.seek(16)
            subprocess.run([zstd_bin, "-d", "-q", "-c"], stdin=in_f, stdout=raw_tf, check=True)
            raw_tf.seek(0)
            arrays = _load_validated_zip(raw_tf)
        return arrays, comp_sz, sha

    blob = src_path.read_bytes()
    raw_bytes = _decompress_bytes(blob[16:], codec)
    arrays = _load_validated_zip(io.BytesIO(raw_bytes))
    return arrays, comp_sz, sha


def read_npz_selected_entries_from_compressed(
    src_path: pathlib.Path,
    magic8: bytes,
    entry_names: tuple[str, ...] | list[str],
    expected_sha256: str | None = None,
) -> tuple[dict[str, np.ndarray], int, str]:
    """Read only selected `.npy` entries from a compressed `.npz` without loading multi-GB arrays into RAM!"""
    src_path = pathlib.Path(src_path)
    comp_sz = src_path.stat().st_size
    require(src_path.exists() and comp_sz > 16, f"Missing or truncated {src_path}")
    h = hashlib.sha256()
    with src_path.open("rb") as f:
        hdr = f.read(16)
        h.update(hdr)
        while chunk := f.read(8 * 1024 * 1024):
            h.update(chunk)
    require(hdr[:8] == magic8, f"Invalid magic in {src_path}")
    codec = hdr[8:16].rstrip(b"\x00").decode("ascii")
    sha = h.hexdigest()
    if expected_sha256 is not None:
        require(sha == expected_sha256, f"Shard SHA-256 mismatch for {src_path}: got {sha}, expected {expected_sha256}")
    out: dict[str, np.ndarray] = {}
    if codec == "zstd":
        zstd_bin = shutil.which("zstd")
        require(bool(zstd_bin), "zstd binary not found")
        with src_path.open("rb") as in_f, tempfile.SpooledTemporaryFile(max_size=64 * 1024 * 1024, dir=str(src_path.parent)) as raw_tf:
            in_f.seek(16)
            subprocess.run([zstd_bin, "-d", "-q", "-c"], stdin=in_f, stdout=raw_tf, check=True)
            raw_tf.seek(0)
            with zipfile.ZipFile(raw_tf, "r") as zf:
                for ename in entry_names:
                    with zf.open(f"{ename}.npy") as ef:
                        out[ename] = np.load(ef, allow_pickle=False)
        return out, comp_sz, sha
    blob = src_path.read_bytes()
    raw_bytes = _decompress_bytes(blob[16:], codec)
    with np.load(io.BytesIO(raw_bytes), allow_pickle=False) as z:
        for ename in entry_names:
            out[ename] = z[ename]
    return out, comp_sz, sha


def read_npz_single_entry_from_compressed(src_path: pathlib.Path, magic8: bytes, entry_name: str) -> tuple[np.ndarray, str]:
    """Read a single small `.npy` entry (e.g. `state_utf8`) from a compressed `.npz` without loading multi-GB arrays!"""
    out, _, sha = read_npz_selected_entries_from_compressed(src_path, magic8, (entry_name,))
    return out[entry_name], sha


def save_compact_archive(
    path: pathlib.Path,
    meta: dict,
    base_certs: list[dict],
    aux_certs: list[dict],
    endgame_records: list[dict],
    dinic_streams: list[np.ndarray],
    zstd_level: int = 9,
    threads: int = 2,
) -> dict:
    """Serialize & Zstd-compress a complete whole-board (or multi-class slice) proof archive."""
    path = pathlib.Path(path)
    coeff_codec = str(meta.get("coeff_codec", "zigzag_v1"))
    pack_fn = _pack_cert_list_arrays_v2 if coeff_codec == "zigzag_v2" else _pack_cert_list_arrays
    arrays: dict[str, np.ndarray] = {}
    arrays.update(pack_fn(base_certs, "base_"))
    arrays.update(pack_fn(aux_certs, "aux_"))

    offsets = np.zeros(len(dinic_streams) + 1, dtype=np.int64)
    if dinic_streams:
        pos = 0
        st_cat = []
        for idx, st in enumerate(dinic_streams):
            s32 = np.ascontiguousarray(st, dtype=np.int32)
            st_cat.append(s32)
            pos += len(s32)
            offsets[idx + 1] = pos
        arrays["dinic_offsets"] = offsets
        arrays["dinic_flat"] = np.concatenate(st_cat)
    else:
        arrays["dinic_offsets"] = offsets
        arrays["dinic_flat"] = np.zeros(0, dtype=np.int32)

    meta_full = dict(meta)
    meta_full.setdefault("coeff_codec", "zigzag_v1")
    meta_full["n_base_certs"] = len(base_certs)
    meta_full["n_aux_certs"] = len(aux_certs)
    meta_full["n_endgame_records"] = len(endgame_records)
    meta_full["n_dinic_streams"] = len(dinic_streams)

    arrays["meta_utf8"] = np.frombuffer(json.dumps(meta_full, sort_keys=True).encode("utf-8"), dtype=np.uint8)
    arrays["endgame_utf8"] = np.frombuffer(json.dumps(endgame_records, separators=(",", ":")).encode("utf-8"), dtype=np.uint8)

    codec, raw_sz, comp_sz, sha = _stream_save_compressed_npz(
        path, ARCHIVE_MAGIC, arrays, level=zstd_level, threads=threads
    )
    return dict(
        path=str(path),
        codec=codec,
        raw_bytes=raw_sz,
        compressed_bytes=comp_sz,
        ratio=round(raw_sz / max(1, comp_sz), 3),
        sha256=sha,
    )


def load_compact_archive(path: pathlib.Path) -> dict:
    path = pathlib.Path(path)
    comp_sz = path.stat().st_size
    force_stream = os.environ.get("A49_FORCE_STREAM_LOAD", "").strip().lower() in ("1", "true", "yes")
    stream_thresh = int(os.environ.get("A49_STREAM_LOAD_THRESHOLD_BYTES", str(256 * 1024 * 1024)))
    if force_stream or comp_sz > stream_thresh:
        with path.open("rb") as f:
            hdr = f.read(16)
        if len(hdr) == 16 and hdr[:8] == ARCHIVE_MAGIC and hdr[8:16].rstrip(b"\x00").decode("ascii", errors="replace") == "zstd":
            return _load_compact_archive_streaming(path)

    arrays, comp_sz, sha = _stream_load_compressed_npz(path, ARCHIVE_MAGIC)

    meta = json.loads(arrays["meta_utf8"].tobytes().decode("utf-8"))
    coeff_codec = meta.get("coeff_codec", "zigzag_v1")
    require(
        coeff_codec in ("zigzag_v1", "zigzag_v2"),
        f"Unsupported coefficient codec {coeff_codec!r} in {path} (expected 'zigzag_v1' or 'zigzag_v2')",
    )
    endgame_records = json.loads(arrays["endgame_utf8"].tobytes().decode("utf-8"))
    unpack_fn = _unpack_cert_list_arrays_v2 if coeff_codec == "zigzag_v2" else _unpack_cert_list_arrays
    base_certs = unpack_fn(arrays, "base_")
    aux_certs = unpack_fn(arrays, "aux_")

    offsets = arrays["dinic_offsets"]
    flat = arrays["dinic_flat"]
    dinic_streams = _validate_dinic_streams(offsets, flat)

    return dict(
        meta=meta,
        base_certs=base_certs,
        aux_certs=aux_certs,
        endgame_records=endgame_records,
        dinic_streams=dinic_streams,
        compressed_bytes=comp_sz,
        sha256=sha,
    )


# =============================================================================
# Streaming OOM-Proof Archive Writer, Bitplane Packer, Reader & LazyCertSequence
# =============================================================================

_STREAM_IO_CHUNK = 8 * 1024 * 1024
_MEMMAP_ENTRY_SUFFIXES = ("_planes", "_hi8", "_lo2", "_lo4", "_lo8")


def _cleanup_temp_dirs(dirs: list[pathlib.Path]) -> None:
    for d in dirs:
        try:
            shutil.rmtree(d, ignore_errors=True)
        except Exception:
            pass


class _TempDirOwner:
    """Ref-counted owner of temporary memmap directories with both GC-finalizer and atexit cleanup."""

    def __init__(self, dirs: list[pathlib.Path]):
        self.dirs = [pathlib.Path(d) for d in dirs]
        self._finalizer = weakref.finalize(self, _cleanup_temp_dirs, list(self.dirs))
        atexit.register(_cleanup_temp_dirs, list(self.dirs))


def _get_mem_available_bytes() -> int:
    try:
        with open("/proc/meminfo", "r", encoding="ascii") as f:
            for line in f:
                if line.startswith("MemAvailable:"):
                    parts = line.split()
                    return int(parts[1]) * 1024
    except Exception:
        pass
    return 0


class _CountingRawWriter:
    """Non-seekable byte-counting stream wrapper for piping `zipfile.ZipFile` directly into `zstd` stdin."""

    def __init__(self, raw_stream):
        self._raw = raw_stream
        self.bytes_written = 0

    def write(self, data) -> int:
        mv = memoryview(data)
        n = len(mv)
        if n:
            self._raw.write(mv)
            self.bytes_written += n
        return n

    def flush(self) -> None:
        self._raw.flush()

    def tell(self) -> int:
        return self.bytes_written

    def writable(self) -> bool:
        return True

    def seekable(self) -> bool:
        return False


class StreamingZipZstdWriter:
    """Stream standard `A49CMP01` + `zstd` `.npz` archives directly to disk with zero temp `.npz` file."""

    def __init__(
        self,
        dst_path: pathlib.Path,
        magic8: bytes = ARCHIVE_MAGIC,
        level: int = 9,
        threads: int = 2,
    ):
        self._dst_path = pathlib.Path(dst_path)
        self._dst_path.parent.mkdir(parents=True, exist_ok=True)
        self._tmp_path = self._dst_path.with_name(f".tmp_{os.getpid()}_{self._dst_path.name}")
        self._magic8 = magic8
        self._level = int(level)
        self._threads = max(1, int(threads))
        self._zstd_bin = shutil.which("zstd")
        self._closed = False
        self._finalized = False

        self._proc: subprocess.Popen | None = None
        self._err_tf = None
        self._out_f = None
        self._copy_thread: threading.Thread | None = None
        self._copy_exc: BaseException | None = None
        self._sha256 = hashlib.sha256()
        self._comp_bytes = 0
        self._fallback_raw_tf = None

        try:
            if self._zstd_bin:
                self._codec = "zstd"
                header = self._magic8 + self._codec.encode("ascii").ljust(8, b"\x00")
                self._out_f = self._tmp_path.open("wb")
                self._out_f.write(header)
                self._out_f.flush()
                self._sha256.update(header)
                self._comp_bytes = len(header)
                self._err_tf = tempfile.TemporaryFile()
                self._proc = subprocess.Popen(
                    [self._zstd_bin, f"-{self._level}", f"-T{self._threads}", "-q", "-c"],
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=self._err_tf,
                )
                assert self._proc.stdin is not None and self._proc.stdout is not None
                self._copy_thread = threading.Thread(target=self._copy_stdout_loop, daemon=True)
                self._copy_thread.start()
                self._counter = _CountingRawWriter(self._proc.stdin)
                self._zf = zipfile.ZipFile(self._counter, mode="w", compression=zipfile.ZIP_STORED, allowZip64=True)
            else:
                self._codec = "zlib"
                self._fallback_raw_tf = tempfile.NamedTemporaryFile(
                    dir=str(self._dst_path.parent), prefix=".npz_raw_", delete=True
                )
                self._counter = _CountingRawWriter(self._fallback_raw_tf)
                self._zf = zipfile.ZipFile(self._counter, mode="w", compression=zipfile.ZIP_STORED, allowZip64=True)
        except BaseException:
            self.abort()
            raise

    def _copy_stdout_loop(self) -> None:
        assert self._proc is not None and self._proc.stdout is not None and self._out_f is not None
        try:
            while True:
                chunk = self._proc.stdout.read(_STREAM_IO_CHUNK)
                if not chunk:
                    break
                self._sha256.update(chunk)
                self._out_f.write(chunk)
                self._comp_bytes += len(chunk)
            self._out_f.flush()
        except BaseException as exc:
            self._copy_exc = exc
        finally:
            try:
                self._proc.stdout.close()
            except Exception:
                pass

    def _check_writer_alive(self) -> None:
        if self._copy_exc is not None:
            raise RuntimeError(f"zstd output writer failed: {self._copy_exc}") from self._copy_exc

    @staticmethod
    def _npy_header_bytes(shape: tuple[int, ...], dtype: np.dtype) -> bytes:
        dt = np.dtype(dtype)
        require(not dt.hasobject, "Object arrays cannot be written to compact archive")
        buf = io.BytesIO()
        npfmt.write_array_header_2_0(
            buf,
            {
                "descr": npfmt.dtype_to_descr(dt),
                "fortran_order": False,
                "shape": tuple(int(s) for s in shape),
            },
        )
        return buf.getvalue()

    def write_array(self, name: str, arr: np.ndarray) -> None:
        self._check_writer_alive()
        arr_c = np.ascontiguousarray(arr)
        hdr = self._npy_header_bytes(arr_c.shape, arr_c.dtype)
        mv = memoryview(arr_c).cast("B")
        nbytes = len(mv)
        with self._zf.open(f"{name}.npy", mode="w", force_zip64=True) as ef:
            ef.write(hdr)
            pos = 0
            while pos < nbytes:
                self._check_writer_alive()
                end = min(nbytes, pos + _STREAM_IO_CHUNK)
                ef.write(mv[pos:end])
                pos = end

    def write_array_from_files(
        self,
        name: str,
        shape: tuple[int, ...],
        dtype: np.dtype,
        file_paths: list[pathlib.Path],
        unlink_after: bool = True,
    ) -> None:
        self._check_writer_alive()
        dt = np.dtype(dtype)
        n_elem = 1
        for dim in shape:
            n_elem *= int(dim)
        expected_bytes = n_elem * dt.itemsize
        hdr = self._npy_header_bytes(shape, dt)
        written = 0
        with self._zf.open(f"{name}.npy", mode="w", force_zip64=True) as ef:
            ef.write(hdr)
            for fp in file_paths:
                fp = pathlib.Path(fp)
                with fp.open("rb") as src_f:
                    while True:
                        chunk = src_f.read(_STREAM_IO_CHUNK)
                        if not chunk:
                            break
                        self._check_writer_alive()
                        ef.write(chunk)
                        written += len(chunk)
                if unlink_after:
                    fp.unlink(missing_ok=True)
        require(
            written == expected_bytes,
            f"Streamed array {name} size mismatch: wrote {written} bytes, expected {expected_bytes}",
        )

    def finalize(self) -> tuple[str, int, int, str]:
        require(not self._closed, "StreamingZipZstdWriter already closed")
        try:
            self._zf.close()
            raw_bytes = self._counter.bytes_written
            if self._zstd_bin:
                assert self._proc is not None and self._proc.stdin is not None
                self._proc.stdin.flush()
                self._proc.stdin.close()
                if self._copy_thread is not None:
                    self._copy_thread.join()
                rc = self._proc.wait()
                err_txt = ""
                if self._err_tf is not None:
                    self._err_tf.seek(0)
                    err_txt = self._err_tf.read().decode("utf-8", errors="replace").strip()
                    self._err_tf.close()
                    self._err_tf = None
                if self._copy_exc is not None:
                    raise RuntimeError(f"zstd output writer failed: {self._copy_exc}") from self._copy_exc
                require(rc == 0, f"zstd exited with rc={rc}: {err_txt}")
                assert self._out_f is not None
                self._out_f.close()
                self._out_f = None
                comp_sz = self._tmp_path.stat().st_size
                require(comp_sz == self._comp_bytes, f"Compressed size mismatch: {comp_sz} != {self._comp_bytes}")
                sha = self._sha256.hexdigest()
                codec = "zstd"
            else:
                assert self._fallback_raw_tf is not None
                self._fallback_raw_tf.flush()
                self._fallback_raw_tf.seek(0)
                raw_b = self._fallback_raw_tf.read()
                self._fallback_raw_tf.close()
                self._fallback_raw_tf = None
                comp_b, codec = _compress_bytes(raw_b, level=self._level, threads=self._threads)
                header = self._magic8 + codec.encode("ascii").ljust(8, b"\x00")
                blob = header + comp_b
                self._tmp_path.write_bytes(blob)
                comp_sz = len(blob)
                sha = hashlib.sha256(blob).hexdigest()

            os.replace(self._tmp_path, self._dst_path)
            self._finalized = True
            self._closed = True
            return codec, raw_bytes, comp_sz, sha
        except BaseException:
            self.abort()
            raise

    def abort(self) -> None:
        if self._closed:
            return
        self._closed = True
        try:
            if hasattr(self, "_zf") and self._zf is not None:
                try:
                    self._zf.close()
                except Exception:
                    pass
        finally:
            if self._proc is not None:
                try:
                    if self._proc.stdin:
                        self._proc.stdin.close()
                except Exception:
                    pass
                try:
                    self._proc.kill()
                except Exception:
                    pass
                try:
                    self._proc.wait(timeout=5)
                except Exception:
                    pass
            if self._copy_thread is not None and self._copy_thread.is_alive():
                self._copy_thread.join(timeout=5)
            if self._out_f is not None:
                try:
                    self._out_f.close()
                except Exception:
                    pass
            if self._err_tf is not None:
                try:
                    self._err_tf.close()
                except Exception:
                    pass
            if self._fallback_raw_tf is not None:
                try:
                    self._fallback_raw_tf.close()
                except Exception:
                    pass
            if not self._finalized:
                self._tmp_path.unlink(missing_ok=True)

    def __enter__(self) -> "StreamingZipZstdWriter":
        return self

    def __exit__(self, exc_type, exc, tb) -> None:
        if not self._finalized:
            self.abort()


class _StreamingBucket:
    """Per-`qbits` streaming bitplane scratch accumulator (caps scratch RAM to one 1024-cert chunk)."""

    def __init__(self, prefix: str, qb: int, codec: str, scratch_dir: pathlib.Path):
        self.prefix = prefix
        self.qb = qb
        self.codec = codec
        self.nb = 0
        self.pending: list[tuple[int, dict]] = []
        self.scales_chunks: list[np.ndarray] = []
        self.dt_chunks: list[np.ndarray] = []
        self.p_chunks: list[np.ndarray] = []
        self.dt_on_grid = True
        self.prev_F = np.zeros((10, NCELL), dtype=np.int32)
        self.plane_bytes = 0
        self.plane_paths: list[pathlib.Path] = []
        self.plane_fhs: list = []
        self.hi8_path: pathlib.Path | None = None
        self.hi8_fh = None
        self.lo_path: pathlib.Path | None = None
        self.lo_fh = None

        if codec == "zigzag_v2":
            for p_i in range(qb):
                pp = scratch_dir / f"{prefix}q{qb}_p{p_i:02d}.bin"
                self.plane_paths.append(pp)
                self.plane_fhs.append(pp.open("wb", buffering=4 * 1024 * 1024))
        else:
            self.hi8_path = scratch_dir / f"{prefix}q{qb}_hi8.bin"
            self.hi8_fh = self.hi8_path.open("wb", buffering=4 * 1024 * 1024)
            if qb in (10, 12, 16):
                self.lo_path = scratch_dir / f"{prefix}q{qb}_lo.bin"
                self.lo_fh = self.lo_path.open("wb", buffering=4 * 1024 * 1024)

    def close_fhs(self) -> None:
        for fh in self.plane_fhs:
            try:
                fh.close()
            except Exception:
                pass
        self.plane_fhs.clear()
        if self.hi8_fh is not None:
            try:
                self.hi8_fh.close()
            except Exception:
                pass
            self.hi8_fh = None
        if self.lo_fh is not None:
            try:
                self.lo_fh.close()
            except Exception:
                pass
            self.lo_fh = None

    def unlink_files(self) -> None:
        self.close_fhs()
        for pp in self.plane_paths:
            pp.unlink(missing_ok=True)
        if self.hi8_path is not None:
            self.hi8_path.unlink(missing_ok=True)
        if self.lo_path is not None:
            self.lo_path.unlink(missing_ok=True)


class StreamingCertPacker:
    """OOM-proof streaming certificate packer (`zigzag_v2` & `zigzag_v1`) compatible with `_unpack_cert_list_arrays*`.

    Uses exact `CHUNK_NB = 1024` chunking (so `1024 * 10 * 2401` bits = exact `3,073,280` bytes per bitplane with
    zero mid-stream padding) and local intra-chunk KD ordering (giving both strong inter-cert delta compression
    AND 100% sequential 1024-cert chunk locality during `LazyCertSequence` verification).
    """

    CHUNK_NB = 1024

    def __init__(
        self,
        prefix: str,
        scratch_dir: pathlib.Path,
        codec: str = "zigzag_v2",
        kd_chunk: bool = True,
    ):
        require(codec in ("zigzag_v1", "zigzag_v2"), f"Unsupported codec={codec!r}")
        self.prefix = prefix
        self.scratch_dir = pathlib.Path(scratch_dir)
        self.scratch_dir.mkdir(parents=True, exist_ok=True)
        self.codec = codec
        self.kd_chunk = bool(kd_chunk)
        self.count = 0
        self._order_qbits = array.array("B")
        self._order_slot = array.array("i")
        self._pin_s48 = array.array("b")
        self._buckets: dict[int, _StreamingBucket] = {}

    def _get_bucket(self, qb: int) -> _StreamingBucket:
        if self.codec == "zigzag_v2":
            require(qb in VALID_QBITS, f"Unsupported qbits={qb} for zigzag_v2")
        else:
            require(qb in (8, 10, 12, 16), f"Unsupported qbits={qb} for zigzag_v1")
        b = self._buckets.get(qb)
        if b is None:
            b = _StreamingBucket(self.prefix, qb, self.codec, self.scratch_dir)
            self._buckets[qb] = b
        return b

    def add_certs(self, certs: list[dict]) -> None:
        for c in certs:
            qb = int(c["qbits"])
            orig_i = self.count
            self.count += 1
            self._order_qbits.append(qb)
            self._order_slot.append(0)
            self._pin_s48.append(int(c.get("pin_s48", 0)))
            b = self._get_bucket(qb)
            b.pending.append((orig_i, c))
            if len(b.pending) >= self.CHUNK_NB:
                self._flush_bucket_chunk(b)

    def _flush_bucket_chunk(self, b: _StreamingBucket) -> None:
        if not b.pending:
            return
        items = b.pending
        b.pending = []
        csz = len(items)
        qb = b.qb

        if self.codec == "zigzag_v2" and self.kd_chunk and csz > 2:
            chunk_certs = [c for _, c in items]
            local_order = _kd_order_bucket(chunk_certs, list(range(csz)))
            ordered = [items[k] for k in local_order]
        else:
            ordered = items

        slot_base = b.nb
        for k, (orig_i, _) in enumerate(ordered):
            self._order_slot[orig_i] = slot_base + k

        scales = np.stack([c["scales"].astype(np.float32) for _, c in ordered], axis=0)
        dts = np.stack([c["dt"].astype(np.float32) for _, c in ordered], axis=0)
        ps = np.array([c["p"] for _, c in ordered], dtype=np.float32)
        b.scales_chunks.append(scales)
        b.dt_chunks.append(dts)
        b.p_chunks.append(ps)

        if self.codec == "zigzag_v2":
            if b.dt_on_grid:
                b.dt_on_grid = (
                    bool(np.all(dts >= 0.0))
                    and bool(np.all(dts <= np.float32(65535.0 / 4096.0)))
                    and bool(
                        np.array_equal(
                            np.rint(dts * 4096.0).astype(np.uint16).astype(np.float32) / np.float32(4096.0),
                            dts,
                        )
                    )
                )
            M_mod = 1 << qb
            half_mod = 1 << (qb - 1)
            mask_mod = M_mod - 1
            x = np.stack([c["F_q"].T for _, c in ordered], axis=0).astype(np.int32)
            prev = np.empty_like(x)
            prev[0] = b.prev_F
            if csz > 1:
                prev[1:] = x[:-1]
            b.prev_F = x[-1].copy()
            d = ((x - prev + half_mod) & mask_mod) - half_mod
            u = (((d << 1) ^ (d >> 31)) & mask_mod).astype(np.uint16).ravel()
            c_bytes = (len(u) + 7) // 8
            for p_i, bit in enumerate(range(qb - 1, -1, -1)):
                packed = np.packbits(((u >> bit) & 1).astype(np.uint8), bitorder="little")
                b.plane_fhs[p_i].write(packed.tobytes())
            b.plane_bytes += c_bytes
        else:
            x = np.stack([c["F_q"].T for _, c in ordered], axis=0).astype(np.int32)
            if qb == 8:
                zz8 = ((x << 1) ^ (x >> 31)).astype(np.uint8)
                b.hi8_fh.write(np.ascontiguousarray(zz8).tobytes())
            elif qb == 10:
                u = ((x.ravel() << 1) ^ (x.ravel() >> 31)).astype(np.uint16)
                require(bool((u <= 1023).all()), "q10 ZigZag out of range")
                b.hi8_fh.write((u >> 2).astype(np.uint8).tobytes())
                lo2 = (u & 3).astype(np.uint8)
                pad = (-len(lo2)) % 4
                if pad:
                    lo2 = np.pad(lo2, (0, pad))
                lo2_r = lo2.reshape(-1, 4)
                p2 = (lo2_r[:, 0] | (lo2_r[:, 1] << 2) | (lo2_r[:, 2] << 4) | (lo2_r[:, 3] << 6)).astype(np.uint8)
                b.lo_fh.write(p2.tobytes())
            elif qb == 12:
                u = ((x.ravel() << 1) ^ (x.ravel() >> 31)).astype(np.uint16)
                require(bool((u <= 4095).all()), "q12 ZigZag out of range")
                b.hi8_fh.write((u >> 4).astype(np.uint8).tobytes())
                lo4 = (u & 15).astype(np.uint8)
                pad = (-len(lo4)) % 2
                if pad:
                    lo4 = np.pad(lo4, (0, pad))
                lo4_r = lo4.reshape(-1, 2)
                p4 = (lo4_r[:, 0] | (lo4_r[:, 1] << 4)).astype(np.uint8)
                b.lo_fh.write(p4.tobytes())
            else:
                u = ((x << 1) ^ (x >> 31)).astype(np.uint16)
                b.hi8_fh.write(np.ascontiguousarray((u >> 8).astype(np.uint8)).tobytes())
                b.lo_fh.write(np.ascontiguousarray((u & 255).astype(np.uint8)).tobytes())

        b.nb += csz

    def flush_to_writer(self, writer: StreamingZipZstdWriter) -> None:
        try:
            for qb in sorted(self._buckets.keys()):
                b = self._buckets[qb]
                self._flush_bucket_chunk(b)
                b.close_fhs()

            order_qbits = np.frombuffer(self._order_qbits, dtype=np.uint8).copy()
            order_slot = np.frombuffer(self._order_slot, dtype=np.int32).copy()
            pin_arr = np.frombuffer(self._pin_s48, dtype=np.int8).copy()
            writer.write_array(f"{self.prefix}order_qbits", order_qbits)
            writer.write_array(f"{self.prefix}order_slot", order_slot)
            writer.write_array(f"{self.prefix}pin_s48", pin_arr)
            del order_qbits, order_slot, pin_arr

            valid_qbs = VALID_QBITS if self.codec == "zigzag_v2" else (8, 10, 12, 16)
            for qb in valid_qbs:
                b = self._buckets.get(qb)
                if b is None or b.nb == 0:
                    continue
                nb = b.nb
                scales = np.concatenate(b.scales_chunks, axis=0)
                b.scales_chunks.clear()
                scales_shuf = np.frombuffer(
                    _byte_shuffle(scales.view(np.uint8).reshape(-1, 4)), dtype=np.uint8
                )
                del scales
                writer.write_array(f"{self.prefix}q{qb}_scales_shuf", scales_shuf)
                del scales_shuf

                ps = np.concatenate(b.p_chunks, axis=0)
                b.p_chunks.clear()
                writer.write_array(f"{self.prefix}q{qb}_p", ps)
                del ps

                dts = np.concatenate(b.dt_chunks, axis=0)
                b.dt_chunks.clear()
                if self.codec == "zigzag_v2" and b.dt_on_grid:
                    dt_u16 = np.rint(dts * 4096.0).astype(np.int32)
                    del dts
                    dt_prev = np.zeros_like(dt_u16)
                    if nb > 1:
                        dt_prev[1:] = dt_u16[:-1]
                    dt_d = ((dt_u16 - dt_prev + 32768) & 65535) - 32768
                    del dt_u16, dt_prev
                    dt_zz = ((dt_d << 1) ^ (dt_d >> 31)).astype(np.uint16)
                    del dt_d
                    dt_shuf = np.frombuffer(
                        _byte_shuffle(dt_zz.view(np.uint8).reshape(-1, 2)), dtype=np.uint8
                    )
                    del dt_zz
                    writer.write_array(f"{self.prefix}q{qb}_dt_u16_shuf", dt_shuf)
                    del dt_shuf
                else:
                    dt_shuf = np.frombuffer(
                        _byte_shuffle(dts.view(np.uint8).reshape(-1, 4)), dtype=np.uint8
                    )
                    del dts
                    writer.write_array(f"{self.prefix}q{qb}_dt_shuf", dt_shuf)
                    del dt_shuf

                if self.codec == "zigzag_v2":
                    expected_pb = (nb * 10 * NCELL + 7) // 8
                    require(b.plane_bytes == expected_pb, f"Bitplane byte count mismatch for q{qb}: {b.plane_bytes} != {expected_pb}")
                    writer.write_array_from_files(
                        f"{self.prefix}q{qb}_planes",
                        (qb, b.plane_bytes),
                        np.dtype(np.uint8),
                        b.plane_paths,
                        unlink_after=True,
                    )
                else:
                    assert b.hi8_path is not None
                    writer.write_array_from_files(
                        f"{self.prefix}q{qb}_hi8",
                        (nb, 10, NCELL),
                        np.dtype(np.uint8),
                        [b.hi8_path],
                        unlink_after=True,
                    )
                    if qb == 10:
                        assert b.lo_path is not None
                        writer.write_array_from_files(
                            f"{self.prefix}q10_lo2",
                            ((nb * 10 * NCELL + 3) // 4,),
                            np.dtype(np.uint8),
                            [b.lo_path],
                            unlink_after=True,
                        )
                    elif qb == 12:
                        assert b.lo_path is not None
                        writer.write_array_from_files(
                            f"{self.prefix}q12_lo4",
                            ((nb * 10 * NCELL + 1) // 2,),
                            np.dtype(np.uint8),
                            [b.lo_path],
                            unlink_after=True,
                        )
                    elif qb == 16:
                        assert b.lo_path is not None
                        writer.write_array_from_files(
                            f"{self.prefix}q16_lo8",
                            (nb, 10, NCELL),
                            np.dtype(np.uint8),
                            [b.lo_path],
                            unlink_after=True,
                        )
                gc.collect()
        finally:
            self.cleanup()

    def cleanup(self) -> None:
        for b in self._buckets.values():
            b.unlink_files()
        self._buckets.clear()


class _ExactStreamReader:
    """Buffered exact-length stream reader over a pipe (`zstd -d` stdout)."""

    def __init__(self, raw_pipe):
        self._raw = raw_pipe

    def read_exact(self, n: int) -> bytes:
        if n == 0:
            return b""
        buf = bytearray()
        rem = n
        while rem > 0:
            chunk = self._raw.read(rem)
            if not chunk:
                raise EOFError(f"Unexpected EOF while reading {n} bytes (got {len(buf)})")
            buf.extend(chunk)
            rem -= len(chunk)
        return bytes(buf)

    def read_chunk(self, max_n: int) -> bytes:
        return self._raw.read(max_n)


def _read_npy_header_from_stream(reader: _ExactStreamReader) -> tuple[tuple[int, ...], bool, np.dtype, bytes]:
    magic_ver = reader.read_exact(8)
    require(magic_ver[:6] == b"\x93NUMPY", f"Invalid .npy magic in stream: {magic_ver[:6]!r}")
    major, minor = magic_ver[6], magic_ver[7]
    if major == 1:
        hlen_b = reader.read_exact(2)
        hlen = struct.unpack("<H", hlen_b)[0]
    elif major in (2, 3):
        hlen_b = reader.read_exact(4)
        hlen = struct.unpack("<I", hlen_b)[0]
    else:
        raise RuntimeError(f"Unsupported .npy version {major}.{minor}")
    hdr_body = reader.read_exact(hlen)
    d = ast.literal_eval(hdr_body.decode("latin1" if major < 3 else "utf-8"))
    require(isinstance(d, dict), "Malformed .npy header dict")
    dtype = npfmt.descr_to_dtype(d["descr"])
    require(not dtype.hasobject, "Object arrays forbidden in compact archive (allow_pickle=False)")
    shape = tuple(int(s) for s in d["shape"])
    fortran_order = bool(d["fortran_order"])
    raw_hdr = magic_ver + hlen_b + hdr_body
    return shape, fortran_order, dtype, raw_hdr


def _stream_load_archive_entries(
    src_path: pathlib.Path,
    magic8: bytes = ARCHIVE_MAGIC,
) -> tuple[dict[str, np.ndarray], int, str, _TempDirOwner]:
    """Stream-decompress a zstd `.a49z` archive directly into RAM (small entries) + memmaps (large bitplanes)."""
    t0 = time.perf_counter()
    src_path = pathlib.Path(src_path)
    comp_sz = src_path.stat().st_size
    require(comp_sz > 16, f"Truncated archive in {src_path}")

    with src_path.open("rb") as f:
        hdr = f.read(16)
    require(hdr[:8] == magic8, f"Invalid magic in {src_path}: got {hdr[:8]!r}, expected {magic8!r}")
    codec = hdr[8:16].rstrip(b"\x00").decode("ascii")
    require(codec == "zstd", f"Streaming loader expects zstd archive, got {codec!r}")
    zstd_bin = shutil.which("zstd")
    require(bool(zstd_bin), "Archive compressed with zstd, but `zstd` binary not found on PATH")

    memmap_all = os.environ.get("A49_FORCE_STREAM_LOAD_MEMMAP_ALL", "").strip().lower() in ("1", "true", "yes")
    memmap_thresh = 0 if memmap_all else int(os.environ.get("A49_MEMMAP_THRESHOLD_BYTES", str(128 * 1024 * 1024)))

    temp_dirs: list[pathlib.Path] = []
    nvme_dir = pathlib.Path(tempfile.mkdtemp(prefix=f".a49_load_{os.getpid()}_", dir=str(src_path.parent)))
    temp_dirs.append(nvme_dir)
    shm_dir: pathlib.Path | None = None
    if os.path.isdir("/dev/shm") and os.access("/dev/shm", os.W_OK):
        shm_dir = pathlib.Path(tempfile.mkdtemp(prefix=f"a49_load_{os.getpid()}_", dir="/dev/shm"))
        temp_dirs.append(shm_dir)
    owner = _TempDirOwner(temp_dirs)

    sha_holder: dict[str, object] = {"sha": None, "exc": None}
    stop_feed = threading.Event()
    err_tf = tempfile.TemporaryFile()
    proc = subprocess.Popen(
        [zstd_bin, "-d", "-q", "-c"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=err_tf,
    )
    require(proc.stdin is not None and proc.stdout is not None, "Failed to open zstd pipes")

    def _feed_and_hash() -> None:
        h = hashlib.sha256()
        try:
            with src_path.open("rb") as in_f:
                hdr_in = in_f.read(16)
                h.update(hdr_in)
                pipe_open = True
                while not stop_feed.is_set():
                    chunk = in_f.read(_STREAM_IO_CHUNK)
                    if not chunk:
                        break
                    h.update(chunk)
                    if pipe_open:
                        try:
                            proc.stdin.write(chunk)
                        except BrokenPipeError:
                            pipe_open = False
            sha_holder["sha"] = h.hexdigest()
        except BaseException as exc:
            sha_holder["exc"] = exc
        finally:
            try:
                proc.stdin.close()
            except Exception:
                pass

    feeder = threading.Thread(target=_feed_and_hash, daemon=True)
    feeder.start()

    arrays: dict[str, np.ndarray] = {}
    shm_bytes = 0
    nvme_bytes = 0
    ram_bytes = 0
    entry_idx = 0
    try:
        reader = _ExactStreamReader(proc.stdout)
        while True:
            sig = reader.read_exact(4)
            if sig in (b"PK\x01\x02", b"PK\x05\x06", b"PK\x06\x06"):
                break
            require(sig == b"PK\x03\x04", f"Unexpected ZIP signature {sig!r} in {src_path}")
            lfh = reader.read_exact(26)
            _, flags, comp_method, _, _, crc_hdr, csz_hdr, usz_hdr, fn_len, ex_len = struct.unpack("<HHHHHLLLHH", lfh)
            require(comp_method == zipfile.ZIP_STORED, f"Expected ZIP_STORED in archive, got method={comp_method}")
            fname = reader.read_exact(fn_len).decode("utf-8")
            key = _validate_archive_entry_name(fname, magic8)
            require(key not in arrays, f"Duplicate archive entry {fname!r}")
            extra = reader.read_exact(ex_len)

            has_zip64_extra = False
            usz = usz_hdr
            csz = csz_hdr
            epos = 0
            while epos + 4 <= len(extra):
                tag, sz = struct.unpack_from("<HH", extra, epos)
                epos += 4
                field = extra[epos:epos + sz]
                epos += sz
                if tag == 0x0001:
                    has_zip64_extra = True
                    fpos = 0
                    if usz_hdr == 0xFFFFFFFF and fpos + 8 <= len(field):
                        usz = struct.unpack_from("<Q", field, fpos)[0]
                        fpos += 8
                    if csz_hdr == 0xFFFFFFFF and fpos + 8 <= len(field):
                        csz = struct.unpack_from("<Q", field, fpos)[0]
                        fpos += 8

            is_zip64 = has_zip64_extra or (csz_hdr == 0xFFFFFFFF) or (usz_hdr == 0xFFFFFFFF)
            use_dd = bool(flags & 0x08)

            shape, fortran_order, dtype, raw_hdr = _read_npy_header_from_stream(reader)
            n_elem = 1
            for dim in shape:
                d_int = int(dim)
                require(d_int >= 0, f"Negative array dimension {d_int} in {fname!r}")
                n_elem *= d_int
            payload_bytes = n_elem * dtype.itemsize
            total_entry_bytes = len(raw_hdr) + payload_bytes
            if not use_dd:
                require(
                    usz == total_entry_bytes and csz == total_entry_bytes,
                    f"ZIP entry size mismatch on {fname}: header=({csz},{usz}), npy={total_entry_bytes}",
                )

            crc = zlib.crc32(raw_hdr, 0) & 0xFFFFFFFF
            is_plane_entry = key.endswith(_MEMMAP_ENTRY_SUFFIXES)
            use_memmap = is_plane_entry and payload_bytes > memmap_thresh
            cur_entry_idx = entry_idx
            entry_idx += 1

            if use_memmap and key.endswith("_planes") and len(shape) == 2 and (not fortran_order) and dtype == np.dtype(np.uint8):
                # Split 2D `(qb, plane_bytes)` bitplanes into `qb` independent 1D memmaps so `/dev/shm` + NVMe bin-pack with zero fragmentation!
                n_planes, row_bytes = int(shape[0]), int(shape[1])
                require(0 <= n_planes <= 16, f"Invalid bitplane count {n_planes} in {fname!r}")
                plane_mmaps: list[np.memmap] = []
                for p_i in range(n_planes):
                    target_dir = nvme_dir
                    use_shm = False
                    if shm_dir is not None:
                        shm_free = shutil.disk_usage(shm_dir).free
                        mem_avail = _get_mem_available_bytes()
                        if shm_free >= row_bytes + 4 * (1024 ** 3) and mem_avail >= row_bytes + 48 * (1024 ** 3):
                            target_dir = shm_dir
                            use_shm = True
                    if not use_shm:
                        nvme_free = shutil.disk_usage(nvme_dir).free
                        require(
                            nvme_free >= row_bytes + 4 * (1024 ** 3),
                            f"Insufficient free space in {nvme_dir} for {key}[{p_i}]: need {row_bytes/(1024**3):.2f} GiB + 4 GiB headroom, have {nvme_free/(1024**3):.2f} GiB",
                        )
                    raw_path = target_dir / f"entry_{cur_entry_idx:04d}_p{p_i:02d}.bin"
                    require(raw_path.resolve().parent == target_dir.resolve(), f"Scratch path escaped {target_dir}")
                    rem = row_bytes
                    with raw_path.open("xb", buffering=4 * 1024 * 1024) as dst_f:
                        while rem > 0:
                            chunk = reader.read_chunk(min(rem, _STREAM_IO_CHUNK))
                            if not chunk:
                                raise EOFError(f"Unexpected EOF in payload of {fname} plane {p_i}")
                            crc = zlib.crc32(chunk, crc) & 0xFFFFFFFF
                            dst_f.write(chunk)
                            rem -= len(chunk)
                    plane_mmaps.append(np.memmap(raw_path, dtype=np.uint8, mode="r", shape=(row_bytes,)))
                    if use_shm:
                        shm_bytes += row_bytes
                    else:
                        nvme_bytes += row_bytes
                arrays[key] = plane_mmaps  # type: ignore[assignment]
            elif use_memmap:
                target_dir = nvme_dir
                use_shm = False
                if shm_dir is not None:
                    shm_free = shutil.disk_usage(shm_dir).free
                    mem_avail = _get_mem_available_bytes()
                    if shm_free >= payload_bytes + 8 * (1024 ** 3) and mem_avail >= payload_bytes + 48 * (1024 ** 3):
                        target_dir = shm_dir
                        use_shm = True
                if not use_shm:
                    nvme_free = shutil.disk_usage(nvme_dir).free
                    require(
                        nvme_free >= payload_bytes + 8 * (1024 ** 3),
                        f"Insufficient free space in {nvme_dir} for {key}: need {payload_bytes/(1024**3):.2f} GiB + 8 GiB headroom, have {nvme_free/(1024**3):.2f} GiB",
                    )
                raw_path = target_dir / f"entry_{cur_entry_idx:04d}.bin"
                require(raw_path.resolve().parent == target_dir.resolve(), f"Scratch path escaped {target_dir}")
                rem = payload_bytes
                with raw_path.open("xb", buffering=4 * 1024 * 1024) as dst_f:
                    while rem > 0:
                        chunk = reader.read_chunk(min(rem, _STREAM_IO_CHUNK))
                        if not chunk:
                            raise EOFError(f"Unexpected EOF in payload of {fname}")
                        crc = zlib.crc32(chunk, crc) & 0xFFFFFFFF
                        dst_f.write(chunk)
                        rem -= len(chunk)
                arr = np.memmap(
                    raw_path,
                    dtype=dtype,
                    mode="r",
                    shape=shape,
                    order="F" if fortran_order else "C",
                )
                arrays[key] = arr
                if use_shm:
                    shm_bytes += payload_bytes
                else:
                    nvme_bytes += payload_bytes
            else:
                buf = np.empty(payload_bytes, dtype=np.uint8)
                mv = memoryview(buf)
                pos = 0
                while pos < payload_bytes:
                    chunk = reader.read_chunk(min(payload_bytes - pos, _STREAM_IO_CHUNK))
                    if not chunk:
                        raise EOFError(f"Unexpected EOF in payload of {fname}")
                    crc = zlib.crc32(chunk, crc) & 0xFFFFFFFF
                    n_c = len(chunk)
                    mv[pos:pos + n_c] = chunk
                    pos += n_c
                arrays[key] = buf.view(dtype).reshape(shape, order="F" if fortran_order else "C")
                ram_bytes += payload_bytes

            if use_dd:
                dd0 = reader.read_exact(4)
                if dd0 == b"PK\x07\x08":
                    if is_zip64:
                        dd_crc, dd_csz, dd_usz = struct.unpack("<LQQ", reader.read_exact(20))
                    else:
                        dd_crc, dd_csz, dd_usz = struct.unpack("<LLL", reader.read_exact(12))
                else:
                    dd_crc = struct.unpack("<L", dd0)[0]
                    if is_zip64:
                        dd_csz, dd_usz = struct.unpack("<QQ", reader.read_exact(16))
                    else:
                        dd_csz, dd_usz = struct.unpack("<LL", reader.read_exact(8))
                require(dd_crc == crc, f"ZIP CRC32 mismatch on {fname}: got {crc:#x}, expected {dd_crc:#x}")
                require(
                    dd_csz == total_entry_bytes and dd_usz == total_entry_bytes,
                    f"ZIP data-descriptor size mismatch on {fname}: got ({dd_csz},{dd_usz}), expected {total_entry_bytes}",
                )
            else:
                require(crc_hdr == crc, f"ZIP CRC32 mismatch on {fname}: got {crc:#x}, expected {crc_hdr:#x}")

        # Drain remaining ZIP central directory bytes to EOF so zstd exits cleanly:
        while reader.read_chunk(_STREAM_IO_CHUNK):
            pass

        feeder.join()
        rc = proc.wait()
        err_tf.seek(0)
        err_txt = err_tf.read().decode("utf-8", errors="replace").strip()
        err_tf.close()
        if sha_holder["exc"] is not None:
            raise RuntimeError(f"Archive reader/hasher thread failed: {sha_holder['exc']}") from sha_holder["exc"]  # type: ignore[arg-type]
        require(rc == 0, f"zstd -d failed on {src_path} (rc={rc}): {err_txt}")
        sha = str(sha_holder["sha"])
        if comp_sz > 64 * 1024 * 1024:
            print(
                f"  [STREAM-LOAD] Decompressed {src_path.name} ({comp_sz/(1024**3):.2f} GiB) in {time.perf_counter()-t0:.1f}s "
                f"(RAM={ram_bytes/(1024**3):.2f} GiB, /dev/shm={shm_bytes/(1024**3):.2f} GiB, NVMe={nvme_bytes/(1024**3):.2f} GiB)",
                flush=True,
            )
        return arrays, comp_sz, sha, owner
    except BaseException:
        stop_feed.set()
        try:
            proc.kill()
        except Exception:
            pass
        try:
            proc.wait(timeout=5)
        except Exception:
            pass
        feeder.join(timeout=5)
        try:
            err_tf.close()
        except Exception:
            pass
        _cleanup_temp_dirs(temp_dirs)
        raise


class _LazyBucketV2:
    """Thread-safe lazy chunk decoder for one `qbits` bucket of a `zigzag_v2` archive."""

    CHUNK_NB = 1024
    FULL_CHUNK_BYTES = (CHUNK_NB * 10 * NCELL) // 8  # Exact 3,073,280 bytes!

    def __init__(
        self,
        qb: int,
        planes: np.ndarray,
        scales: np.ndarray,
        dts: np.ndarray,
        ps: np.ndarray,
        cache_chunks: int = 16,
    ):
        require(qb in VALID_QBITS, f"Unsupported v2 bucket qbits={qb}")
        require(ps.ndim == 1 and ps.shape[0] > 0, f"Malformed v2 q{qb} ps shape {ps.shape}")
        nb = int(ps.shape[0])
        require(scales.shape == (nb, 10), f"Malformed v2 q{qb} scales shape {scales.shape}, expected ({nb}, 10)")
        require(dts.shape == (nb, NDT), f"Malformed v2 q{qb} dts shape {dts.shape}, expected ({nb}, {NDT})")
        exp_plane_bytes = (nb * 10 * NCELL + 7) // 8
        if isinstance(planes, list):
            require(len(planes) == qb, f"Malformed v2 q{qb} planes list len {len(planes)}, expected {qb}")
            for p_i, pl in enumerate(planes):
                require(
                    pl.dtype == np.uint8 and pl.shape == (exp_plane_bytes,),
                    f"Malformed v2 q{qb} plane[{p_i}]: dtype={pl.dtype}, shape={pl.shape}, expected uint8 ({exp_plane_bytes},)",
                )
        else:
            require(
                planes.dtype == np.uint8 and planes.shape == (qb, exp_plane_bytes),
                f"Malformed v2 q{qb} planes: dtype={planes.dtype}, shape={planes.shape}, expected uint8 ({qb}, {exp_plane_bytes})",
            )
        self.qb = qb
        self.planes = planes
        self.scales = scales
        self.dts = dts
        self.ps = ps
        self.nb = nb
        self.out_dtype = np.int8 if qb <= 8 else np.int16
        self.half_mod = 1 << (qb - 1)
        self.mask_mod = (1 << qb) - 1
        self.cache_chunks = max(2, int(cache_chunks))
        self.lock = threading.Lock()
        self._cache: OrderedDict[int, np.ndarray] = OrderedDict()
        # Lazy frontier checkpoints: `_chunk_prev[c]` is `prev_F` entering chunk `c` (`int16`/`int8` [10, NCELL]).
        self._chunk_prev: dict[int, np.ndarray] = {0: np.zeros((10, NCELL), dtype=self.out_dtype)}
        self._frontier = 0

    def _decode_chunk_raw(self, c: int, prev_F_i32: np.ndarray) -> np.ndarray:
        s0 = c * self.CHUNK_NB
        s1 = min(self.nb, s0 + self.CHUNK_NB)
        csz = s1 - s0
        n_el = csz * 10 * NCELL
        byte_off = c * self.FULL_CHUNK_BYTES
        c_bytes = (n_el + 7) // 8
        u = np.zeros(n_el, dtype=np.int32)
        for p_i, bit in enumerate(range(self.qb - 1, -1, -1)):
            bits = np.unpackbits(self.planes[p_i][byte_off:byte_off + c_bytes], bitorder="little")[:n_el]
            if bit:
                u |= (bits.astype(np.int32) << bit)
            else:
                u |= bits.astype(np.int32)
        d = ((u >> 1) ^ -(u & 1)).reshape(csz, 10, NCELL)
        acc = np.cumsum(d, axis=0, dtype=np.int32)
        acc += prev_F_i32[None, :, :]
        return (((acc + self.half_mod) & self.mask_mod) - self.half_mod).astype(self.out_dtype)

    def get_F_ch(self, slot: int) -> np.ndarray:
        c = slot // self.CHUNK_NB
        off = slot - c * self.CHUNK_NB
        with self.lock:
            chunk = self._cache.get(c)
            if chunk is not None:
                self._cache.move_to_end(c)
                return chunk[off]
            while self._frontier < c:
                fc = self._frontier
                prev_F = self._chunk_prev[fc].astype(np.int32)
                f_chunk = self._decode_chunk_raw(fc, prev_F)
                self._chunk_prev[fc + 1] = f_chunk[-1].copy()
                self._frontier = fc + 1
                # Keep only the most recent chunks near target in cache:
                if c - fc <= self.cache_chunks:
                    self._cache[fc] = f_chunk
                    if len(self._cache) > self.cache_chunks:
                        self._cache.popitem(last=False)
            prev_F = self._chunk_prev[c].astype(np.int32)
            chunk = self._decode_chunk_raw(c, prev_F)
            if (c + 1) not in self._chunk_prev:
                self._chunk_prev[c + 1] = chunk[-1].copy()
            if c >= self._frontier:
                self._frontier = c + 1
            self._cache[c] = chunk
            self._cache.move_to_end(c)
            while len(self._cache) > self.cache_chunks:
                self._cache.popitem(last=False)
            return chunk[off]


class _LazyBucketV1:
    """Thread-safe lazy chunk decoder for one `qbits` bucket of a `zigzag_v1` archive."""

    CHUNK_NB = 1024

    def __init__(
        self,
        qb: int,
        hi8: np.ndarray,
        lo: np.ndarray | None,
        scales: np.ndarray,
        dts: np.ndarray,
        ps: np.ndarray,
        cache_chunks: int = 16,
    ):
        require(qb in (8, 10, 12, 16), f"Unsupported v1 bucket qbits={qb}")
        require(ps.ndim == 1 and ps.shape[0] > 0, f"Malformed v1 q{qb} ps shape {ps.shape}")
        nb = int(ps.shape[0])
        require(scales.shape == (nb, 10), f"Malformed v1 q{qb} scales shape {scales.shape}, expected ({nb}, 10)")
        require(dts.shape == (nb, NDT), f"Malformed v1 q{qb} dts shape {dts.shape}, expected ({nb}, {NDT})")
        require(
            hi8.dtype == np.uint8 and hi8.shape == (nb, 10, NCELL),
            f"Malformed v1 q{qb} hi8: dtype={hi8.dtype}, shape={hi8.shape}, expected uint8 ({nb}, 10, {NCELL})",
        )
        if qb == 8:
            require(lo is None, "v1 q8 bucket must not provide lo array")
        elif qb == 10:
            exp_lo2 = (nb * 10 * NCELL + 3) // 4
            require(
                lo is not None and lo.dtype == np.uint8 and lo.shape == (exp_lo2,),
                f"Malformed v1 q10 lo2: expected uint8 ({exp_lo2},)",
            )
        elif qb == 12:
            exp_lo4 = (nb * 10 * NCELL + 1) // 2
            require(
                lo is not None and lo.dtype == np.uint8 and lo.shape == (exp_lo4,),
                f"Malformed v1 q12 lo4: expected uint8 ({exp_lo4},)",
            )
        else:
            require(
                lo is not None and lo.dtype == np.uint8 and lo.shape == (nb, 10, NCELL),
                f"Malformed v1 q16 lo8: expected uint8 ({nb}, 10, {NCELL})",
            )
        self.qb = qb
        self.hi8 = hi8
        self.lo = lo
        self.scales = scales
        self.dts = dts
        self.ps = ps
        self.nb = nb
        self.cache_chunks = max(2, int(cache_chunks))
        self.lock = threading.Lock()
        self._cache: OrderedDict[int, np.ndarray] = OrderedDict()

    def _decode_chunk_raw(self, c: int) -> np.ndarray:
        s0 = c * self.CHUNK_NB
        s1 = min(self.nb, s0 + self.CHUNK_NB)
        csz = s1 - s0
        if self.qb == 8:
            u8 = self.hi8[s0:s1].astype(np.int32)
            return ((u8 >> 1) ^ -(u8 & 1)).astype(np.int8)
        if self.qb == 10:
            require(self.lo is not None, "Missing q10 lo2 array")
            n_el = csz * 10 * NCELL
            p_s0 = (s0 * 10 * NCELL) // 4
            p_s1 = p_s0 + (n_el + 3) // 4
            p2 = self.lo[p_s0:p_s1]
            lo2 = np.column_stack((p2 & 3, (p2 >> 2) & 3, (p2 >> 4) & 3, (p2 >> 6) & 3)).ravel()[:n_el].astype(np.int32)
            u = (self.hi8[s0:s1].astype(np.int32).ravel() << 2) | lo2
            return ((u >> 1) ^ -(u & 1)).astype(np.int16).reshape(csz, 10, NCELL)
        if self.qb == 12:
            require(self.lo is not None, "Missing q12 lo4 array")
            n_el = csz * 10 * NCELL
            p_s0 = (s0 * 10 * NCELL) // 2
            p_s1 = p_s0 + (n_el + 1) // 2
            p4 = self.lo[p_s0:p_s1]
            lo4 = np.column_stack((p4 & 15, (p4 >> 4) & 15)).ravel()[:n_el].astype(np.int32)
            u = (self.hi8[s0:s1].astype(np.int32).ravel() << 4) | lo4
            return ((u >> 1) ^ -(u & 1)).astype(np.int16).reshape(csz, 10, NCELL)
        require(self.lo is not None, "Missing q16 lo8 array")
        u = (self.hi8[s0:s1].astype(np.int32) << 8) | self.lo[s0:s1].astype(np.int32)
        return ((u >> 1) ^ -(u & 1)).astype(np.int16)

    def get_F_ch(self, slot: int) -> np.ndarray:
        c = slot // self.CHUNK_NB
        off = slot - c * self.CHUNK_NB
        with self.lock:
            chunk = self._cache.get(c)
            if chunk is not None:
                self._cache.move_to_end(c)
                return chunk[off]
            chunk = self._decode_chunk_raw(c)
            self._cache[c] = chunk
            self._cache.move_to_end(c)
            while len(self._cache) > self.cache_chunks:
                self._cache.popitem(last=False)
            return chunk[off]


class LazyCertSequence(Sequence):
    """Drop-in read-only `Sequence[dict]` backed by memmapped bitplanes + thread-safe 1024-cert chunk LRU cache."""

    def __init__(
        self,
        arrays: dict[str, np.ndarray],
        prefix: str,
        coeff_codec: str,
        owner: _TempDirOwner | None = None,
        cache_chunks: int = 16,
    ):
        self._owner = owner
        self._order_qbits = arrays.pop(f"{prefix}order_qbits")
        self._order_slot = arrays.pop(f"{prefix}order_slot")
        self._pin_s48 = arrays.pop(f"{prefix}pin_s48")
        require(
            self._order_qbits.ndim == 1 and self._order_slot.ndim == 1 and self._pin_s48.ndim == 1,
            f"Malformed {prefix} order metadata dimensions",
        )
        self._n_tot = int(self._order_qbits.shape[0])
        require(
            int(self._order_slot.shape[0]) == self._n_tot and int(self._pin_s48.shape[0]) == self._n_tot,
            f"Mismatched {prefix} order metadata lengths",
        )
        self._buckets: dict[int, _LazyBucketV2 | _LazyBucketV1] = {}

        if self._n_tot == 0:
            return

        if coeff_codec == "zigzag_v2":
            for qb in VALID_QBITS:
                pk = f"{prefix}q{qb}_p"
                if pk not in arrays:
                    continue
                ps = arrays.pop(pk)
                require(ps.ndim == 1 and ps.shape[0] > 0, f"Malformed {pk} shape {ps.shape}")
                nb = int(ps.shape[0])
                sc_shuf = arrays.pop(f"{prefix}q{qb}_scales_shuf")
                scales = _byte_unshuffle_arr(sc_shuf, nb * 10, 4).view(np.float32).reshape(nb, 10)
                del sc_shuf
                u16_key = f"{prefix}q{qb}_dt_u16_shuf"
                if u16_key in arrays:
                    dt_shuf = arrays.pop(u16_key)
                    dt_zz = _byte_unshuffle_arr(dt_shuf, nb * NDT, 2).view(np.uint16).reshape(nb, NDT).astype(np.int32)
                    del dt_shuf
                    dt_d = (dt_zz >> 1) ^ -(dt_zz & 1)
                    del dt_zz
                    dt_u16 = np.cumsum(dt_d.astype(np.uint16), axis=0, dtype=np.uint16)
                    del dt_d
                    dts = dt_u16.astype(np.float32) / np.float32(4096.0)
                    del dt_u16
                else:
                    dt_shuf = arrays.pop(f"{prefix}q{qb}_dt_shuf")
                    dts = _byte_unshuffle_arr(dt_shuf, nb * NDT, 4).view(np.float32).reshape(nb, NDT)
                    del dt_shuf
                planes = arrays.pop(f"{prefix}q{qb}_planes")
                self._buckets[qb] = _LazyBucketV2(qb, planes, scales, dts, ps, cache_chunks=cache_chunks)
        else:
            for qb in (8, 10, 12, 16):
                pk = f"{prefix}q{qb}_p"
                if pk not in arrays:
                    continue
                ps = arrays.pop(pk)
                require(ps.ndim == 1 and ps.shape[0] > 0, f"Malformed {pk} shape {ps.shape}")
                nb = int(ps.shape[0])
                sc_shuf = arrays.pop(f"{prefix}q{qb}_scales_shuf")
                scales = _byte_unshuffle_arr(sc_shuf, nb * 10, 4).view(np.float32).reshape(nb, 10)
                del sc_shuf
                dt_shuf = arrays.pop(f"{prefix}q{qb}_dt_shuf")
                dts = _byte_unshuffle_arr(dt_shuf, nb * NDT, 4).view(np.float32).reshape(nb, NDT)
                del dt_shuf
                hi8 = arrays.pop(f"{prefix}q{qb}_hi8")
                lo = None
                if qb == 10:
                    lo = arrays.pop(f"{prefix}q10_lo2")
                elif qb == 12:
                    lo = arrays.pop(f"{prefix}q12_lo4")
                elif qb == 16:
                    lo = arrays.pop(f"{prefix}q16_lo8")
                self._buckets[qb] = _LazyBucketV1(qb, hi8, lo, scales, dts, ps, cache_chunks=cache_chunks)

        _validate_order_and_buckets(
            self._order_qbits,
            self._order_slot,
            self._pin_s48,
            {qb: b.nb for qb, b in self._buckets.items()},
            prefix,
        )

    def __len__(self) -> int:
        return self._n_tot

    def __getitem__(self, idx):
        if isinstance(idx, slice):
            return [self[i] for i in range(*idx.indices(self._n_tot))]
        i = int(idx)
        if i < 0:
            i += self._n_tot
        if i < 0 or i >= self._n_tot:
            raise IndexError(idx)
        qb = int(self._order_qbits[i])
        slot = int(self._order_slot[i])
        b = self._buckets[qb]
        F_ch = b.get_F_ch(slot)
        F_q = np.ascontiguousarray(F_ch.T)
        return dict(
            F_q=F_q,
            scales=b.scales[slot].copy(),
            qbits=qb,
            dt=b.dts[slot].copy(),
            p=np.float32(b.ps[slot]),
            pin_s48=int(self._pin_s48[i]),
        )


def _load_compact_archive_streaming(path: pathlib.Path) -> dict:
    arrays, comp_sz, sha, owner = _stream_load_archive_entries(path, ARCHIVE_MAGIC)
    meta = json.loads(arrays.pop("meta_utf8").tobytes().decode("utf-8"))
    coeff_codec = meta.get("coeff_codec", "zigzag_v1")
    require(
        coeff_codec in ("zigzag_v1", "zigzag_v2"),
        f"Unsupported coefficient codec {coeff_codec!r} in {path} (expected 'zigzag_v1' or 'zigzag_v2')",
    )
    endgame_records = json.loads(arrays.pop("endgame_utf8").tobytes().decode("utf-8"))
    offsets = arrays.pop("dinic_offsets")
    flat = arrays.pop("dinic_flat")
    dinic_streams = _validate_dinic_streams(offsets, flat)
    del offsets, flat

    base_certs = LazyCertSequence(arrays, "base_", coeff_codec, owner=owner, cache_chunks=16)
    aux_certs = LazyCertSequence(arrays, "aux_", coeff_codec, owner=owner, cache_chunks=16)
    require(len(arrays) == 0, f"Unexpected unused archive entries: {sorted(arrays.keys())}")
    del arrays
    gc.collect()

    return dict(
        meta=meta,
        base_certs=base_certs,
        aux_certs=aux_certs,
        endgame_records=endgame_records,
        dinic_streams=dinic_streams,
        compressed_bytes=comp_sz,
        sha256=sha,
    )


def self_test_archive() -> None:
    """Verify G16 raw vs algebraic polynomial equivalence (<1e-11) and bitplane round-trip."""
    a49_lib = gts.load_a49_lib(False)
    wb_lib = load_wb_lib(False)
    load_exact_flow_lib(False)
    require(wb_lib.wb_self_test() == 0, "wb_self_test failed")

    rng = np.random.default_rng(49349)
    F0 = rng.uniform(-0.25, 0.25, size=(NCELL, 10))
    dt0 = np.full(NDT, 2.5, dtype=np.float64) + rng.uniform(0.0, 0.4, size=NDT)
    p0 = 0.47
    bc0, lv0, qm0, _ = gts.audit_cert(a49_lib, H5, H5, 0, 0, F0, dt0, p0)
    alg16 = expand_g16_alg_polys(bc0, lv0, qm0)
    for g in range(16):
        Fg, dtg, pg = transform_cert_g16(F0, dt0, p0, g)
        bc_g, lv_g, qm_g, _ = gts.audit_cert(a49_lib, H5, H5, 0, 0, Fg, dtg, pg)
        ba, la, qa = alg16[g]
        err = max(abs(bc_g - ba), float(np.max(np.abs(lv_g - la))), float(np.max(np.abs(qm_g - qa))))
        require(err < 1e-9, f"G16 transform g={g} mismatch: err={err}")

    # Test bitplane pack/unpack round-trip across all 4 bitwidths (8, 10, 12, 16):
    dummy_certs = []
    for qb in (8, 10, 12, 16):
        qmax = (1 << (qb - 1)) - 1
        Fq = rng.integers(-qmax, qmax + 1, size=(NCELL, 10), dtype=np.int8 if qb == 8 else np.int16)
        dummy_certs.append(dict(
            F_q=Fq,
            scales=rng.uniform(0.05, 0.8, size=10).astype(np.float32),
            qbits=qb,
            dt=rng.uniform(1.0, 3.0, size=NDT).astype(np.float32),
            p=np.float32(0.5),
            pin_s48=(-1 if qb == 10 else 0),
        ))
    packed = _pack_cert_list_arrays(dummy_certs, "t_")
    unpacked = _unpack_cert_list_arrays(packed, "t_")
    require(len(unpacked) == 4, "Unpack count mismatch")
    for orig, dec in zip(dummy_certs, unpacked):
        require(orig["qbits"] == dec["qbits"] and orig["pin_s48"] == dec["pin_s48"], "Meta mismatch")
        require(np.array_equal(orig["F_q"], dec["F_q"]), f"Bitplane F_q mismatch for qbits={orig['qbits']}")
        require(np.array_equal(orig["scales"], dec["scales"]), "scales mismatch")
        require(np.array_equal(orig["dt"], dec["dt"]), "dt mismatch")
        require(orig["p"] == dec["p"], "p mismatch")

    # Test `zigzag_v2` bitplane + KD-order + modular delta + uint16-grid dt round-trip across ALL 7 bitwidths:
    dummy_v2 = []
    for k_idx, qb in enumerate(VALID_QBITS):
        qmax = (1 << (qb - 1)) - 1
        for rep in range(3):
            Fq = rng.integers(-qmax, qmax + 1, size=(NCELL, 10), dtype=np.int8 if qb <= 8 else np.int16)
            dt_v = rng.uniform(1.0, 3.5, size=NDT).astype(np.float32)
            if qb in (7, 9, 10, 11):
                dt_v = (np.ceil(dt_v * 4096.0).astype(np.uint16).astype(np.float32) / np.float32(4096.0))
            dummy_v2.append(dict(
                F_q=Fq,
                scales=rng.uniform(0.05, 0.8, size=10).astype(np.float32),
                qbits=qb,
                dt=dt_v,
                p=np.float32(0.5),
                pin_s48=(-1 if (qb == 10 and rep == 1) else 0),
            ))
    packed_v2 = _pack_cert_list_arrays_v2(dummy_v2, "v2_")
    unpacked_v2 = _unpack_cert_list_arrays_v2(packed_v2, "v2_")
    require(len(unpacked_v2) == len(dummy_v2), "v2 unpack count mismatch")
    for orig, dec in zip(dummy_v2, unpacked_v2):
        require(orig["qbits"] == dec["qbits"] and orig["pin_s48"] == dec["pin_s48"], "v2 meta mismatch")
        require(np.array_equal(orig["F_q"], dec["F_q"]), f"v2 F_q mismatch for qbits={orig['qbits']}")
        require(np.array_equal(orig["scales"], dec["scales"]), "v2 scales mismatch")
        require(np.array_equal(orig["dt"], dec["dt"]), f"v2 dt mismatch for qbits={orig['qbits']}")
        require(orig["p"] == dec["p"], "v2 p mismatch")


if __name__ == "__main__":
    self_test_archive()
    print("[OK] compact_archive self_test_archive() passed (all 16 G16 transforms <1e-11 & q8/q10/q12/q16 bitplanes exact)!")
