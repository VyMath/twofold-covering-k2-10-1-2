module

@[expose] public section

/-!
# Challenge Specification: Binary Twofold Radius-1 Covering Code `K_2(10, 1, 2) ≤ 212` and `γ_2(Q_9) ≤ 106`

Pure-`Init` (zero Mathlib) Palomar specification stating four headline theorems:
1. `TwofoldCovering10.K2_10_1_2_le_212`: Existence of a simple (duplicate-free) binary
   2-fold radius-1 covering code `C ⊆ {0, 1}^10` (`BitVec 10`) of cardinality `212`,
   improving Östergård's 1995 upper bound `216` (still cited as `[193, 216]` in Table 1
   of Abiad–Krotov–Reijnders, `arXiv:2612.49172v1`, Dec 30, 2026).
2. `TwofoldCovering10.K2_10_1_2_le_212_fn`: Equivalent formulation over `Fin 10 → Bool`.
3. `TwofoldCovering10.gamma2_Q9_le_106`: Existence of a simple 106-vertex 2-dominating set
   (multiple covering of farthest-off points, `F(9, 1, 2)`) in the 9-cube `Q_9` (`BitVec 9`),
   where every vertex outside `S` has at least 2 neighbors in `S`.
4. `TwofoldCovering10.twofold_covering_from_two_dominating_Q9`: General lifting theorem
   proving that any 2-dominating set `S ⊆ {0, 1}^9` lifts via `S × {0, 1}` to a simple
   binary 2-fold radius-1 covering code in `{0, 1}^10` of cardinality `2 * S.length`.
-/

namespace TwofoldCovering10

/-- Hamming weight of a 10-bit binary vector. -/
def hammingWeight10 (x : BitVec 10) : Nat :=
  (if x.getLsbD 0 then 1 else 0) +
  (if x.getLsbD 1 then 1 else 0) +
  (if x.getLsbD 2 then 1 else 0) +
  (if x.getLsbD 3 then 1 else 0) +
  (if x.getLsbD 4 then 1 else 0) +
  (if x.getLsbD 5 then 1 else 0) +
  (if x.getLsbD 6 then 1 else 0) +
  (if x.getLsbD 7 then 1 else 0) +
  (if x.getLsbD 8 then 1 else 0) +
  (if x.getLsbD 9 then 1 else 0)

/-- Hamming distance between two 10-bit binary vectors. -/
def hammingDist10 (x y : BitVec 10) : Nat :=
  hammingWeight10 (x ^^^ y)

/-- Hamming weight of a 9-bit binary vector. -/
def hammingWeight9 (x : BitVec 9) : Nat :=
  (if x.getLsbD 0 then 1 else 0) +
  (if x.getLsbD 1 then 1 else 0) +
  (if x.getLsbD 2 then 1 else 0) +
  (if x.getLsbD 3 then 1 else 0) +
  (if x.getLsbD 4 then 1 else 0) +
  (if x.getLsbD 5 then 1 else 0) +
  (if x.getLsbD 6 then 1 else 0) +
  (if x.getLsbD 7 then 1 else 0) +
  (if x.getLsbD 8 then 1 else 0)

/-- Hamming distance between two 9-bit binary vectors. -/
def hammingDist9 (x y : BitVec 9) : Nat :=
  hammingWeight9 (x ^^^ y)

/-- Hamming distance between two binary 10-tuples represented as `Fin 10 → Bool`. -/
def hammingDistFn10 (x y : Fin 10 → Bool) : Nat :=
  (if x ⟨0, by decide⟩ != y ⟨0, by decide⟩ then 1 else 0) +
  (if x ⟨1, by decide⟩ != y ⟨1, by decide⟩ then 1 else 0) +
  (if x ⟨2, by decide⟩ != y ⟨2, by decide⟩ then 1 else 0) +
  (if x ⟨3, by decide⟩ != y ⟨3, by decide⟩ then 1 else 0) +
  (if x ⟨4, by decide⟩ != y ⟨4, by decide⟩ then 1 else 0) +
  (if x ⟨5, by decide⟩ != y ⟨5, by decide⟩ then 1 else 0) +
  (if x ⟨6, by decide⟩ != y ⟨6, by decide⟩ then 1 else 0) +
  (if x ⟨7, by decide⟩ != y ⟨7, by decide⟩ then 1 else 0) +
  (if x ⟨8, by decide⟩ != y ⟨8, by decide⟩ then 1 else 0) +
  (if x ⟨9, by decide⟩ != y ⟨9, by decide⟩ then 1 else 0)

/-- Upper bound `K_2(10, 1, 2) ≤ 212` over `BitVec 10`. -/
theorem K2_10_1_2_le_212 :
    ∃ C : List (BitVec 10),
      C.length = 212 ∧
      C.Nodup ∧
      (∀ x : BitVec 10,
        (C.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2) := by
  sorry

/-- Upper bound `K_2(10, 1, 2) ≤ 212` over `Fin 10 → Bool`. -/
theorem K2_10_1_2_le_212_fn :
    ∃ C : List (Fin 10 → Bool),
      C.length = 212 ∧
      C.Nodup ∧
      (∀ x : Fin 10 → Bool,
        (C.filter (fun c => decide (hammingDistFn10 x c ≤ 1))).length ≥ 2) := by
  sorry

/-- Upper bound `γ_2(Q_9) = F(9, 1, 2) ≤ 106` over `BitVec 9`. -/
theorem gamma2_Q9_le_106 :
    ∃ S : List (BitVec 9),
      S.length = 106 ∧
      S.Nodup ∧
      (∀ y : BitVec 9, y ∉ S →
        (S.filter (fun s => decide (hammingDist9 y s = 1))).length ≥ 2) := by
  sorry

/-- General lifting theorem: every 2-dominating set `S ⊆ Q_9` yields a simple
    2-fold radius-1 covering code `C = S × {0, 1} ⊆ Q_10` of cardinality `2 * |S|`. -/
theorem twofold_covering_from_two_dominating_Q9
    (S : List (BitVec 9))
    (hnd : S.Nodup)
    (hdom : ∀ y : BitVec 9, y ∉ S →
      (S.filter (fun s => decide (hammingDist9 y s = 1))).length ≥ 2) :
    ∃ C : List (BitVec 10),
      C.length = 2 * S.length ∧
      C.Nodup ∧
      (∀ x : BitVec 10,
        (C.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2) := by
  sorry

end TwofoldCovering10

end
