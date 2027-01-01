# Independent Verification Record

## 1. Pure-`Init` Lean 4.37.1 Formal Verification & 6-Kernel Palomar Comparator (`logs/lean_verify.log`)

- **Toolchain:** `leanprover/lean4:v4.37.1` (`Lake 5.0.0`, pure `Init`, **zero Mathlib dependency**)
- **Standalone compilation (`lean TwofoldCovering10.lean`):**
  - **Exit code 0**, 0 errors, 0 warnings (`5.04s` wall clock, `6.08s` user CPU)
- **Clean-room Lake build (`lake build`):**
  - `Build completed successfully (13 jobs).` (**exit code 0**, `7.18s`)
  - Targets built: `Challenge` (4 intentional specification `sorry`s), `TwofoldCovering10` (0 warnings, `6.5s`), `Solution` (0 warnings, `482ms`).
- **Module & import audit (`lean --deps-json`):**
  - All 3 `.lean` files (`TwofoldCovering10.lean`, `Challenge.lean`, `Solution.lean`) report `"isModule": true` and `"errors": []`.
  - `TwofoldCovering10.lean` and `Challenge.lean` import **only** `Init`; `Solution.lean` imports only `Init` and `TwofoldCovering10`.
- **Independent kernel replay (`lake env leanchecker Solution`):**
  - **Exit code 0** (`1.28s`)
- **Forbidden-token scan:** `0 matches` for `sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by` across `lean/TwofoldCovering10.lean` and `lean/Solution.lean` (comment-stripped audit in `scripts/verify_twofold_212.py`).
- **Axiom check (`#print axioms` via `import Solution`):**
  - `TwofoldCovering10.K2_10_1_2_le_212`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.K2_10_1_2_le_212_fn`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.gamma2_Q9_le_106`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.twofold_covering_from_two_dominating_Q9`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.witnessCode_twofold_cover`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.witnessCodeZ6_twofold_cover`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.witnessCodeW2_twofold_cover`: `[propext, Classical.choice, Quot.sound]`
  - `TwofoldCovering10.witnessQ9_two_dominating`: `[propext, Classical.choice, Quot.sound]`
- **Sandboxed 6-kernel Palomar Comparator (`lake comparator --config comparator.json --paranoid --json`):**
  - `"sandboxed": true`, total wall clock `19.11s`
  - `resolve_dependencies`: `success`
  - `build_challenge` / `export_challenge`: `success`
  - `build_solution` / `export_solution`: `success`
  - `compare_statements`: `success` (exact type parity on all 4 headline theorems)
  - `check_axioms`: `success` (`[propext, Quot.sound, Classical.choice]` only)
  - `kernel_reports`:
    - `Lean default`: `success`
    - `Lean paranoid`: `success`
    - `nanoda`: `success`
    - `lean4lean`: `success` (`checked 2584 declarations`)
    - `con-ron`: `success` (`con-ron: accepted 2587 declarations (--verified)`)
    - `con-leche`: `success` (`con-leche: accepted 2587 declarations (--verified)`)
  - **Overall judgement:** `accepted` (**exit code 0**)

### Definition Fidelity Audit
- `hammingWeight10` / `hammingDist10` (`BitVec 10`) and `hammingWeight9` / `hammingDist9` (`BitVec 9`) sum `if (x ^^^ y).getLsbD i then 1 else 0` over all coordinates `0..9` (resp. `0..8`), matching standard Hamming distance verbatim.
- `hammingDistFn10` (`Fin 10 → Bool`) sums `if x i != y i then 1 else 0` over `i : Fin 10`, and `K2_10_1_2_le_212_fn` proves the exact theorem over `Fin 10 → Bool`.
- Simple codes (no repeated codewords) are modeled by `C.Nodup`, so `(C.filter (fun c => decide (hammingDist10 x c ≤ 1))).length` is the exact cardinality $|B_1(x) \cap C|$.
- The bit-parallel `Nat` bitmask checker (`twofoldAcc10`, `twoDomAcc9`) is proved sound inside Lean via elementary `Nat.testBit` algebra (`mem_of_testBit_maskOfList`, `testBit_flipMask_imp`, `accStep_inv`) with zero `native_decide` and zero trusted external code.

## 2. Independent Zero-Dependency Python Verification (`logs/python_verify.log`)

Executed with Python 3 standard library only (`python3 scripts/verify_twofold_212.py`, total runtime `1.610s`, exit code 0):
- **Suite 1 (Brute-force check over all $2^{10} = 1,024$ binary 10-tuples via `itertools.product((0, 1), repeat=10)` cross-checked against ball incidence):**
  - `witnesses/witness_212.json` (`Z8_flip8`): `size=212`, `distinct=212`, `min_cov=2`, `max_cov=9`, `deficit=0`, histogram `{2: 868, 3: 96, 4: 40, 7: 16, 9: 4}`, translations `[(1, '0x100'), (9, '0x2ff'), (10, '0x3ff')]`, `(d1=170, d10=106)`.
  - `witnesses/witness_sym_212_Z6_flip6789.json` (`Z6_flip6789`): `size=212`, `distinct=212`, `min_cov=2`, `max_cov=9`, `deficit=0`, histogram `{2: 868, 3: 108, 4: 4, 5: 24, 6: 12, 7: 4, 9: 4}`, translations `[(4, '0x3c0'), (7, '0x7f'), (9, '0x3bf')]`, `(d1=172, d10=84)`.
  - `witnesses/witness_sym_212_Z8_flip89.json` (`Z8_flip89`): `size=212`, `distinct=212`, `min_cov=2`, `max_cov=9`, `deficit=0`, histogram `{2: 868, 3: 96, 4: 40, 7: 16, 9: 4}`, translations `[(2, '0x300'), (9, '0x1ff'), (9, '0x2ff')]`, `(d1=192, d10=32)`.
  - Certified pairwise $\operatorname{Aut}(Q_{10})$-inequivalence of all three size-212 codes via distinct pairwise Hamming distance distributions.
- **Suite 2 (Brute-force check over all $2^9 = 512$ binary 9-tuples for `witnesses/witness_q9_2dom_106.json`):**
  - `size=106`, `distinct=106`, `self_complementary=True`, `min_outer_neighbors=2`, outer-vertex neighbor histogram `{2: 384, 4: 12, 7: 8, 9: 2}`.
  - Verified exact 8-orbit $(\mathbb{Z}_8 \times \mathbb{Z}_2)$ generation from `[0, 15, 19, 21, 25, 45, 119, 127]` (orbit sizes `[2, 16, 16, 16, 16, 16, 8, 16]`) and exact $S \times \{0, 1\}$ reconstruction of `witness_212.json`.
- **Suite 3 (Exact 1-to-1 Lean 4 witness parity & forbidden-token audit):**
  - Confirmed exact verbatim equality between `witnessCode`, `witnessQ9`, `witnessCodeZ6`, `witnessCodeW2` in `lean/TwofoldCovering10.lean` and all four JSON files in `witnesses/`.
  - Confirmed `0` forbidden tokens outside comments in `lean/TwofoldCovering10.lean` and `lean/Solution.lean`.

## 3. Peer Review Status
No external human mathematician peer review has been performed on this archive; verification rests on the six independent Lean kernels (`Lean default`, `Lean paranoid`, `nanoda`, `lean4lean`, `con-ron`, `con-leche`), sandboxed Lake Comparator, and the independent zero-dependency Python 3 verifier.
