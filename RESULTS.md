# Mathematical Results: $K_2(10, 1, 2) \le 212$ and $\gamma_2(Q_9) \le 106$

## 1. Definitions and Notation

Let $Q_n$ denote the $n$-dimensional binary hypercube with vertex set $\{0, 1\}^n$ and Hamming distance $d_H(x, y) = |\{i \in \{0, \dots, n-1\} : x_i \ne y_i\}|$. For each $x \in \{0, 1\}^n$, the closed Hamming ball of radius $R$ is
$$B_R(x) = \{y \in \{0, 1\}^n : d_H(x, y) \le R\}, \qquad |B_1(x)| = n + 1.$$

- **Simple binary $\mu$-fold covering code ($K_2(n, R, \mu)$):** A subset $C \subseteq \{0, 1\}^n$ (with **no repeated codewords**) such that every $x \in \{0, 1\}^n$ satisfies $|B_R(x) \cap C| \ge \mu$. The minimum cardinality of such a code is denoted $K_2(n, R, \mu)$ (or $K(n, R, \mu)$ in binary coding-theory tables). For $R = 1, \mu = 2$, $K_2(n, 1, 2)$ coincides with the **double domination** (or **2-tuple domination**) number $\gamma_{\times 2}(Q_n)$ of the hypercube $Q_n$.
- **2-dominating set / Multiple Covering of Farthest-Off Points ($\gamma_2(Q_n) = F(n, 1, 2)$):** A subset $S \subseteq \{0, 1\}^n$ such that every vertex $y \in \{0, 1\}^n \setminus S$ has at least two neighbors in $S$ (i.e., $|\{s \in S : d_H(y, s) = 1\}| \ge 2$). Its minimum cardinality is the **2-domination number** $\gamma_2(Q_n)$, denoted $F(n, 1, 2)$ in coding theory (Hämäläinen–Honkala–Litsyn–Östergård 1995).

## 2. Historical Bound Progression for $K_2(10, 1, 2)$

| Date | Reference | Interval for $K_2(10, 1, 2)$ | Change |
|---|---|---|---|
| 1993 | Hämäläinen, Honkala, Kaikkonen, Litsyn (*Des. Codes Cryptogr.* **3**, 251–275) | $[187, 220]$ | Baseline table |
| 1995 | Östergård (*Australas. J. Combin.* **12**, 145–155, Tables I–II) | $[187, 216]$ | Upper bound $220 \to 216$ (tabu search, $k=9, M=\text{0x100}$) |
| 2007 | Seuranen (*Des. Codes Cryptogr.* **45**, 91–94) | $[188, 216]$ | Lower bound $187 \to 188$ |
| 2021 | Krotov & Potapov (*IEEE Trans. Inf. Theory* **67**(6), 3585–3598, Sec. IV-B) | $[188, 216]$ | Confirmed standing interval |
| 2026-09-03 | Yang (`doi:10.5281/zenodo.22266744`) | $[192, 216]$ | Lower bound $188 \to 192$ (even-$n$ parity theorem) |
| 2026-12-30 | Abiad, Krotov, Reijnders (`arXiv:2612.49172v1`, Table 1) | $[193, 216]$ | Lower bound $192 \to 193$ (parity + spectral bound) |
| **2027-01-01** | **This work (formally verified in Lean 4.37.1)** | **$[193, 212]$** | **Upper bound $216 \to 212$ ($-4$ codewords, 3 inequivalent families)** |

## 3. Main Theorems (All Machine-Checked in Pure-`Init` Lean 4.37.1)

### Theorem 1 (`TwofoldCovering10.K2_10_1_2_le_212` & `K2_10_1_2_le_212_fn`)
There exists a simple binary 2-fold radius-1 covering code $C \subseteq \{0, 1\}^{10}$ of cardinality $|C| = 212$. Consequently,
$$193 \le K_2(10, 1, 2) \le 212.$$
Both the `BitVec 10` representation (`K2_10_1_2_le_212`) and the coordinate-function representation `Fin 10 → Bool` (`K2_10_1_2_le_212_fn`) are formally proved in [TwofoldCovering10.lean](lean/TwofoldCovering10.lean).

### Theorem 2 (`TwofoldCovering10.gamma2_Q9_le_106`)
There exists a self-complementary 2-dominating set $S \subseteq \{0, 1\}^9$ of cardinality $|S| = 106$ (every $y \notin S$ has at least $2$ neighbors in $S$). Consequently,
$$\gamma_2(Q_9) = F(9, 1, 2) \le 106.$$

### Proposition 3 (`TwofoldCovering10.twofold_covering_from_two_dominating_Q9`)
For every 2-dominating set $S \subseteq \{0, 1\}^9$, the lifted set $C = S \times \{0, 1\} \subseteq \{0, 1\}^{10}$ is a simple binary 2-fold radius-1 covering code of cardinality $2|S|$:
- Every $(y, b)$ with $y \in S$ is covered by both $(y, b) \in C$ (distance $0$) and $(y, 1-b) \in C$ (distance $1$).
- Every $(y, b)$ with $y \notin S$ is covered by $(s_1, b), (s_2, b) \in C$ (distance $1$) for at least two distinct neighbors $s_1, s_2 \in S$ of $y$.

Hence $K_2(10, 1, 2) \le 2\,\gamma_2(Q_9)$. Combining this with Abiad–Krotov–Reijnders's lower bound $K_2(10, 1, 2) \ge 193$ gives
$$97 \le \gamma_2(Q_9) = F(9, 1, 2) \le 106.$$

## 4. Closed-Form 8-Orbit Presentation of the Canonical Witness

Let $H = \langle \rho_8, \operatorname{comp}_9 \rangle \cong \mathbb{Z}_8 \times \mathbb{Z}_2$ act on $\{0, 1\}^9$ (identifying a 9-bit integer $w = \sum_{i=0}^{8} b_i 2^i$ with $(b_8, b_7, \dots, b_0)$), where:
- $\rho_8$ cyclically shifts bits $0, \dots, 7$ (`(b_7, b_6, ..., b_0) ↦ (b_6, ..., b_0, b_7)`) while fixing bit $8$;
- $\operatorname{comp}_9(w) = w \oplus \text{0x1ff}$ complements all 9 bits.

The canonical 106-vertex 2-dominating set $S \subseteq Q_9$ (`witnesses/witness_q9_2dom_106.json`) is the disjoint union of **exactly 8 orbits** of $H$:

| Orbit # | Representative (Decimal) | 9-Bit Binary (`b8 b7..b0`) | Weight | Orbit Size |
|---:|---:|---|---:|---:|
| 1 | `0` | `0 00000000` | 0 | 2 |
| 2 | `15` | `0 00001111` | 4 | 16 |
| 3 | `19` | `0 00010011` | 3 | 16 |
| 4 | `21` | `0 00010101` | 3 | 16 |
| 5 | `25` | `0 00011001` | 3 | 16 |
| 6 | `45` | `0 00101101` | 4 | 16 |
| 7 | `119` | `0 01110111` | 6 | 8 |
| 8 | `127` | `0 01111111` | 7 | 16 |
| **Total** | | | | **106** |

Outer-vertex neighbor count distribution over all $512 - 106 = 406$ vertices $y \in Q_9 \setminus S$:
$$\{2: 384,\; 4: 12,\; 7: 8,\; 9: 2\} \qquad (\min = 2).$$

Inserting a free bit at coordinate 8 (mapping each $y \in S$ to the two 10-bit words $(y \bmod 256) + 256 b + 512 \lfloor y / 256 \rfloor$ for $b \in \{0, 1\}$) yields the canonical 212-word twofold covering code `witnesses/witness_212.json` (`witnessCode` in Lean 4).

## 5. Three Pairwise $\operatorname{Aut}(Q_{10})$-Inequivalent Size-212 Families

Independent analysis of the pairwise Hamming distance distributions and translation symmetry groups (both strict invariants under $\operatorname{Aut}(Q_{10}) = \mathbb{Z}_2^{10} \rtimes S_{10}$) certifies that our search discovered **three pairwise inequivalent** simple binary 2-fold radius-1 covering codes of size 212 (all three formally verified in [TwofoldCovering10.lean](lean/TwofoldCovering10.lean)):

| Family / File | Symmetry Group Used | Nonzero Translations $t$ ($C \oplus t = C$) | Coverage Histogram over $\{0, 1\}^{10}$ | Pairwise Distance Distribution $(d_1, \dots, d_{10})$ |
|---|---|---|---|---|
| **Family 1** `witness_212.json` (`Z8_flip8`) | $\langle (0..7),\, \oplus e_8 \rangle \cong \mathbb{Z}_8 \times \mathbb{Z}_2$ (72 orbits) | `0x100` (wt 1), `0x2ff` (wt 9), `0x3ff` (wt 10) | `{2: 868, 3: 96, 4: 40, 7: 16, 9: 4}` | `(170, 768, 2832, 4744, 5232, 4744, 2832, 768, 170, 106)` |
| **Family 2** `witness_sym_212_Z6_flip6789.json` (`Z6_flip6789`) | $\langle (0..5),\, \oplus (e_6\oplus e_7\oplus e_8\oplus e_9) \rangle \cong \mathbb{Z}_6 \times \mathbb{Z}_2$ (112 orbits) | `0x3c0` (wt 4), `0x7f` (wt 7), `0x3bf` (wt 9) | `{2: 868, 3: 108, 4: 4, 5: 24, 6: 12, 7: 4, 9: 4}` | `(172, 760, 2804, 4790, 5292, 4660, 2782, 836, 186, 84)` |
| **Family 3** `witness_sym_212_Z8_flip89.json` (`Z8_flip89`) | $\langle (0..7),\, \oplus (e_8 \oplus e_9) \rangle \cong \mathbb{Z}_8 \times \mathbb{Z}_2$ | `0x300` (wt 2), `0x1ff` (wt 9), `0x2ff` (wt 9) | `{2: 868, 3: 96, 4: 40, 7: 16, 9: 4}` | `(192, 746, 2688, 4888, 5520, 4456, 2592, 1008, 244, 32)` |
| *Prior record:* Östergård (1995), size 216 | Matrix $k=9, M=\text{0x100}$ | `0x300` (wt 2) | `{2: 804, 3: 156, 4: 36, 5: 24, 9: 4}` | `(156, 780, 2944, 5036, 5512, 4676, 2848, 1040, 204, 24)` |

Notice that Families 1 and 3 share the identical coverage histogram `{2: 868, 3: 96, 4: 40, 7: 16, 9: 4}` yet are strictly non-equivalent under $\operatorname{Aut}(Q_{10})$ because their distance-1 pair counts ($170$ vs $192$), antipodal pair counts ($106$ vs $32$), and translation-group weights ($\{1, 9, 10\}$ vs $\{2, 9, 9\}$) differ. In particular, Family 3 uses the same weight-2 translation (`0x300`) as Östergård's 1995 matrix code while saving 4 codewords, whereas Family 1 uses a weight-1 free coordinate (`0x100`, corresponding to the all-zero column $M = \text{0x000}$ in Östergård's matrix formalism) and projects to the 106-vertex 2-dominating set in $Q_9$.

## 6. Open Problem & Lower-Size Search Summary

The exact value of $K_2(10, 1, 2)$ remains open in $[193, 212]$ (and $\gamma_2(Q_9)$ remains open in $[97, 106]$). Within our ~20-minute follow-up compute horizon targeting cardinality $\le 211$, exact ILP/CP-SAT searches over ~160 automorphism subgroups (including 132 $k = 6$ 64-coset linear-code matrices, all proved infeasible for $|C| \le 208$, and >90 medium-orbit subgroups proved infeasible for $|C| \le 211$), unlocked large-neighborhood CP-SAT rebuilds freeing up to $D = 50$ codewords around both `Z8_flip8` and `Z6_flip6789`, and high-speed C++ focused tabu / GLS / simulated annealing runs did not locate a valid covering of size $\le 211$.
