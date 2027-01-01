# Reproducibility Guide

All Lean 4 proofs use pure `Init` (`leanprover/lean4:v4.37.1`, zero Mathlib download required) and compile in under 6 seconds on a standard workstation. The independent Python verifier uses only the Python 3 standard library.

## 1. Pure-`Init` Lean 4.37.1 Verification (~5s)

```bash
git clone https://github.com/VyMath/twofold-covering-k2-10-1-2.git
cd twofold-covering-k2-10-1-2/lean

# Verify toolchain (leanprover/lean4:v4.37.1)
lean --version

# Compile standalone proof directly (~4.4s, 0 errors, 0 warnings)
lean TwofoldCovering10.lean

# Clean-room Lake build (TwofoldCovering10, Challenge, Solution)
lake build

# Independent kernel replay via leanchecker (~1s)
lake env leanchecker Solution

# Print exact theorem types and axiom dependencies
lake env lean --stdin << 'LEAN'
import Solution
#check @TwofoldCovering10.K2_10_1_2_le_212
#print axioms TwofoldCovering10.K2_10_1_2_le_212
#check @TwofoldCovering10.K2_10_1_2_le_212_fn
#print axioms TwofoldCovering10.K2_10_1_2_le_212_fn
#check @TwofoldCovering10.gamma2_Q9_le_106
#print axioms TwofoldCovering10.gamma2_Q9_le_106
#check @TwofoldCovering10.twofold_covering_from_two_dominating_Q9
#print axioms TwofoldCovering10.twofold_covering_from_two_dominating_Q9
LEAN

# Optional (Linux with bubblewrap + Lean 4.37.1 Comparator):
# Sandboxed multi-kernel Palomar Comparator check (Lean default, nanoda_bin, con-ron)
lake comparator --config comparator.json --paranoid --json
```

## 2. Independent Brute-Force Python Verification (~1.6s, stdlib only)

```bash
cd ..
python3 scripts/verify_twofold_212.py
```

This independently verifies:
1. All three pairwise $\operatorname{Aut}(Q_{10})$-inequivalent size-212 witnesses (`witnesses/witness_212.json`, `witnesses/witness_sym_212_Z6_flip6789.json`, `witnesses/witness_sym_212_Z8_flip89.json`) over all $2^{10} = 1,024$ binary 10-tuples (`itertools.product((0, 1), repeat=10)` cross-checked against bitwise ball incidence);
2. The 106-vertex self-complementary 2-dominating set in $Q_9$ (`witnesses/witness_q9_2dom_106.json`), its 8-orbit $(\mathbb{Z}_8 \times \mathbb{Z}_2)$ generation, and its exact $S \times \{0, 1\}$ reconstruction of `witness_212.json`;
3. Exact 1-to-1 equality between all four JSON witnesses and the hardcoded `BitVec` lists in `lean/TwofoldCovering10.lean`, plus a comment-stripped scan confirming 0 forbidden tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `implemented_by`).

## 3. File Integrity Verification

```bash
sha256sum -c SHA256SUMS
```
