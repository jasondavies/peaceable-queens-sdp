/-
  DiffMain.lean
  Executable CLI oracle (`lake build diff_check`) backed directly by the machine-checked
  definitions in `PeaceableQueens.*`. Reads whitespace-delimited test commands from `stdin`
  and writes exact Lean-computed outputs to `stdout` for automated differential locking
  against `campaign49_engine.cpp` (`certificate_pilot/lean_diff_lock.py`).

  Supported commands (one per line):
    1. `AREA <r> <c> <n> <target>`
       -> `0` or `1` (`areaExcludes r c n target`)
    2. `AXIS_CHARGE <own> <other> <n> <target> <k> <h_0> <u_0> ... <h_{k-1}> <u_{k-1}>`
       -> `0` or `1` (`axisChargeExcludes axis own other n target`)
    3. `FAST_CHARGE8 <own> <other> <n> <target> <h_0..h_7> <u_0..u_7>`
       -> `0` or `1` (`fastCharge8Excludes h8 u8 own other n target`)
    4. `CERT_INT <kr> <kc> <nd> <cap_r> <cap_c> <c0> <cR...> <cC...> <cRC...> <s0...> <sR...> <sC...> <d0...> <dR...> <dC...> <Vr...> <Vc...> <rm...> <cm...> <flr...> <flc...>`
       -> `<exact_int_val>` (`evalCappedInt`)
    5. `EXACT_MINCUT <n> <rb> <rw> <cb> <cw> <p> <q>`
       -> `<exact_max_weighted_armies>` computed directly from `cellCutCost` / `boardCutCost`
          by minimizing over all sum-diagonal assignments `sSideW` (splitting by parity) and
          choosing the optimal `dSideW` per diff-diagonal!
    6. `RETAIN_QUOTA <n> <target> <r_tot> <c_tot> <num> <den> <kr> <rh_0> <ru_0> ... <kc> <ch_0> <cu_0> ...`
       -> `<rb_mask> <rw_mask> <cb_mask> <cw_mask> <req_b> <req_w>`
-/
import PeaceableQueens

open PeaceableQueens

private def parseNat! (s : String) : Nat :=
  match s.toNat? with
  | some v => v
  | none => panic! s!"Invalid Nat: {s}"

private def parseInt! (s : String) : Int :=
  match s.toInt? with
  | some v => v
  | none => panic! s!"Invalid Int: {s}"

private def takeN {α : Type} (n : Nat) (xs : List α) : List α × List α :=
  (xs.take n, xs.drop n)

private def parseBlocks : Nat → List String → Axis × List String
  | 0, rest => ([], rest)
  | k + 1, hStr :: uStr :: rest =>
    let (bs, rem) := parseBlocks k rest
    (⟨parseNat! hStr, parseNat! uStr⟩ :: bs, rem)
  | _, _ => panic! "Malformed block list"

private def maskBit (m : Nat) (i : Nat) : Bool :=
  ((m >>> i) &&& 1) == 1

/-- Exact minimization of `boardCutCost` on `n × n` (for `n ≤ 12`) by exploiting bipartite
    independence of `dSideW` given `sSideW`, plus parity decoupling of `(x + y) mod 2`!
    Every candidate value returned is the `boardCutCost` of an explicit `(sSideW, dSideW)` cut! -/
private def exactMinBoardCut (n rb rw cb cw p q : Nat) : Nat :=
  let rEligB := maskBit rb
  let rEligW := maskBit rw
  let cEligB := maskBit cb
  let cEligW := maskBit cw
  let nw := eligArea n rEligW cEligW
  let nb := eligArea n rEligB cEligB
  -- Parity `par ∈ {0, 1}`: sum diagonals `s < 2*n - 1` with `s % 2 == par`:
  let solveParity (par : Nat) : Nat :=
    let sIndices := (List.range (2 * n - 1)).filter (fun s => s % 2 == par)
    let dPar := (par + (n - 1)) % 2
    let dIndices := (List.range (2 * n - 1)).filter (fun d => d % 2 == dPar)
    let numMasks := 1 <<< sIndices.length
    -- Map each `s` to its position in `sIndices`:
    let rec findIdx (x : Nat) : List Nat → Nat → Nat
      | [], _ => 0
      | y :: ys, idx => if x == y then idx else findIdx x ys (idx + 1)
    let evalMask (m : Nat) : Nat :=
      let sSideW (s : Nat) : Bool := maskBit m (findIdx s sIndices 0)
      -- For each `d ∈ dIndices`, compute cost of `dSideW d = false` vs `dSideW d = true`
      -- over cells `(x, y)` on diff-diagonal `y + (n - 1) - x = d`:
      dIndices.foldl (fun acc d =>
        let costD (dVal : Bool) : Nat :=
          sumRangeNat n (fun y =>
            sumRangeNat n (fun x =>
              if y + (n - 1) - x == d then
                cellCutCost (rEligW y && cEligW x) (rEligB y && cEligB x)
                  (sSideW (x + y)) dVal p q
              else 0))
        acc + min (costD false) (costD true)
      ) 0
    let rec minOverMasks : Nat → Nat → Nat
      | 0, best => best
      | k + 1, best =>
        let c := evalMask k
        minOverMasks k (if c < best then c else best)
    if numMasks == 0 then 0
    else minOverMasks (numMasks - 1) (evalMask (numMasks - 1))
  let minCut := solveParity 0 + solveParity 1
  (2 * (p * nw + q * nb) - minCut) / 2

private def retainAxisExec (ax : Axis) (num den : Nat) : Nat × Nat × Nat × Nat :=
  let rec go : Axis → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
    | [], _, mb, mw, cb, cw => (mb, mw, cb, cw)
    | ⟨h, u⟩ :: rest, start, mb, mw, cb, cw =>
      let interval := ((1 <<< h) - 1) <<< start
      let popB := u
      let popW := h - u
      let (mb', cb') := if popB > 0 && den * popB ≥ num * h then (mb ||| interval, cb + popB) else (mb, cb)
      let (mw', cw') := if popW > 0 && den * popW ≥ num * h then (mw ||| interval, cw + popW) else (mw, cw)
      go rest (start + h) mb' mw' cb' cw'
  go ax 0 0 0 0 0

private def processLine (line : String) : Option String :=
  let toks := line.splitOn " " |>.filter (fun s => !s.isEmpty)
  match toks with
  | [] => none
  | cmd :: args =>
    match cmd with
    | "AREA" =>
      match args with
      | [rS, cS, nS, tS] =>
        let ans := areaExcludes (parseNat! nS) (parseNat! rS) (parseNat! cS) (parseNat! tS)
        some (if ans then "1" else "0")
      | _ => panic! "Bad AREA args"
    | "AXIS_CHARGE" =>
      match args with
      | ownS :: otherS :: nS :: tS :: kS :: rest =>
        let (ax, _) := parseBlocks (parseNat! kS) rest
        let ans := axisChargeExcludes ax (parseNat! ownS) (parseNat! otherS) (parseNat! nS) (parseNat! tS)
        some (if ans then "1" else "0")
      | _ => panic! "Bad AXIS_CHARGE args"
    | "FAST_CHARGE8" =>
      match args with
      | ownS :: otherS :: nS :: tS :: rest =>
        let (h8S, rest1) := takeN 8 rest
        let (u8S, _) := takeN 8 rest1
        let ans := fastCharge8Excludes (h8S.map parseNat!) (u8S.map parseNat!)
          (parseNat! ownS) (parseNat! otherS) (parseNat! nS) (parseNat! tS)
        some (if ans then "1" else "0")
      | _ => panic! "Bad FAST_CHARGE8 args"
    | "CERT_INT" =>
      match args with
      | krS :: kcS :: ndS :: capRS :: capCS :: c0S :: rest =>
        let kr := parseNat! krS
        let kc := parseNat! kcS
        let nd := parseNat! ndS
        let capR := parseInt! capRS
        let capC := parseInt! capCS
        let c0 := parseInt! c0S
        let nums := rest.map parseInt!
        let (cR, r1) := takeN kr nums
        let (cC, r2) := takeN kc r1
        let (cRC, r3) := takeN (kr * kc) r2
        let (s0, r4) := takeN nd r3
        let (sR, r5) := takeN (nd * kr) r4
        let (sC, r6) := takeN (nd * kc) r5
        let (d0, r7) := takeN nd r6
        let (dR, r8) := takeN (nd * kr) r7
        let (dC, r9) := takeN (nd * kc) r8
        let (Vr, r10) := takeN kr r9
        let (Vc, r11) := takeN kc r10
        let (rm, r12) := takeN kr r11
        let (cm, r13) := takeN kc r12
        let (flr, r14) := takeN kr r13
        let (flc, _) := takeN kc r14
        let val := evalCappedInt kr kc nd c0 cR cC cRC s0 sR sC d0 dR dC Vr Vc rm cm flr flc capR capC
        some s!"{val}"
      | _ => panic! "Bad CERT_INT args"
    | "EXACT_MINCUT" =>
      match args with
      | [nS, rbS, rwS, cbS, cwS, pS, qS] =>
        let val := exactMinBoardCut (parseNat! nS) (parseNat! rbS) (parseNat! rwS)
          (parseNat! cbS) (parseNat! cwS) (parseNat! pS) (parseNat! qS)
        some s!"{val}"
      | _ => panic! "Bad EXACT_MINCUT args"
    | "RETAIN_QUOTA" =>
      match args with
      | nS :: tS :: rTotS :: cTotS :: numS :: denS :: krS :: rest =>
        let n := parseNat! nS
        let target := parseInt! tS
        let rTot := parseInt! rTotS
        let cTot := parseInt! cTotS
        let num := parseNat! numS
        let den := parseNat! denS
        let (rAx, rest1) := parseBlocks (parseNat! krS) rest
        match rest1 with
        | kcS :: rest2 =>
          let (cAx, _) := parseBlocks (parseNat! kcS) rest2
          let (rb, rw, cbCnt, rwCnt) := retainAxisExec rAx num den
          let (cb, cw, ccCnt, cwCnt) := retainAxisExec cAx num den
          let needB : Int := target - (rTot * cTot - (cbCnt : Int) * (ccCnt : Int))
          let needW : Int := target - (((n : Int) - rTot) * ((n : Int) - cTot) - (rwCnt : Int) * (cwCnt : Int))
          let reqB := max 0 needB
          let reqW := max 0 needW
          some s!"{rb} {rw} {cb} {cw} {reqB} {reqW}"
        | _ => panic! "Bad RETAIN_QUOTA col args"
      | _ => panic! "Bad RETAIN_QUOTA args"
    | "VERIFY_156" =>
      let bCnt := armyCount 49 B156
      let wCnt := armyCount 49 W156
      let fc1 := fastCharge8Excludes [6,6,6,6,6,6,6,7] [0,0,0,0,0,0,0,4] 4 42 49 156
      let fc2 := fastCharge8Excludes [6,6,6,6,6,6,6,7] [6,6,6,3,2,6,6,7] 42 4 49 156
      some s!"{bCnt} {wCnt} {if fc1 then 1 else 0} {if fc2 then 1 else 0}"
    | other => panic! s!"Unknown command: {other}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if !trimmed.isEmpty then
    match processLine trimmed with
    | some resp =>
      stdout.putStrLn resp
    | none => pure ()
  loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
  stdout.flush
