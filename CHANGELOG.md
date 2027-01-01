# Changelog

## [1.0.0] - 2027-01-01
- Initial independently audited and formally verified release improving the 31-year-old standing upper bound $K_2(10, 1, 2) \le 216$ (Östergård 1995; cited as `[193, 216]` in Table 1 of Abiad–Krotov–Reijnders, `arXiv:2612.49172v1`, Dec 30, 2026) by 4 codewords to $K_2(10, 1, 2) \le 212$, narrowing the open interval to $[193, 212]$.
- Archived and verified three pairwise $\operatorname{Aut}(Q_{10})$-inequivalent simple size-212 witnesses in `witnesses/`:
  - `witness_212.json` (`Z8_flip8`, canonical $\mathbb{Z}_8 \times \mathbb{Z}_2$-invariant self-complementary code with free bit 8, $d_1 = 170$, $d_{10} = 106$),
  - `witness_sym_212_Z6_flip6789.json` (`Z6_flip6789`, $\mathbb{Z}_6 \times \mathbb{Z}_2$-invariant code, $d_1 = 172$, $d_{10} = 84$),
  - `witness_sym_212_Z8_flip89.json` (`Z8_flip89`, weight-2 translation `0x300` code, $d_1 = 192$, $d_{10} = 32$).
- Extracted and verified the projected 106-vertex self-complementary 2-dominating set of $Q_9$ (`witnesses/witness_q9_2dom_106.json`, 8 $(\mathbb{Z}_8 \times \mathbb{Z}_2)$-orbits), proving $\gamma_2(Q_9) = F(9, 1, 2) \le 106$ (and $97 \le \gamma_2(Q_9) \le 106$ together with $K_2(10, 1, 2) \ge 193$).
- Added fast pure-`Init` Lean 4.37.1 formalization (`lean/TwofoldCovering10.lean`) using bit-parallel 1024-bit and 512-bit `Nat` bitmask kernel proofs (compiles in ~4.4s, zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), proving `K2_10_1_2_le_212`, `K2_10_1_2_le_212_fn` (`Fin 10 → Bool`), `gamma2_Q9_le_106`, and `twofold_covering_from_two_dominating_Q9`, alongside all three inequivalent concrete size-212 witnesses.
- Added Palomar-ready specification and metadata (`lean/Challenge.lean`, `lean/Solution.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`, `lean/comparator.json`, `lean/formalization.yaml`, `.github/workflows/palomar-preflight.yml`).
- Added independent zero-dependency Python 3 verifier (`scripts/verify_twofold_212.py`, output in `logs/python_verify.log`) and clean-room Lean 4.37.1 verification log (`logs/lean_verify.log`).
- Added standardized VyMath documentation suite (`README.md`, `RESULTS.md`, `PRIOR_ART.md`, `VERIFICATION.md`, `REPRODUCIBILITY.md`, `CITATION.cff`, `AUTHORS.md`, `LICENSE`, `.gitignore`, `SHA256SUMS`, `.github/workflows/verify.yml`).
