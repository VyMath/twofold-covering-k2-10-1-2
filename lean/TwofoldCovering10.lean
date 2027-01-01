module

@[expose] public section

/-!
# Formal Verification of `K_2(10, 1, 2) ≤ 212` and `γ_2(Q_9) ≤ 106`

Self-contained pure-`Init` Lean 4.37.1 proof (zero Mathlib, zero `sorry`, zero `admit`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

We establish:
1. `K2_10_1_2_le_212` (and `K2_10_1_2_le_212_fn` over `Fin 10 → Bool`):
   There exists a simple (duplicate-free) binary 2-fold radius-1 covering code
   `C ⊆ {0, 1}^10` of cardinality `212`, improving Östergård's 1995 upper bound `216`
   (standing as `[193, 216]` in Table 1 of Abiad–Krotov–Reijnders, `arXiv:2612.49172v1`,
   Dec 30, 2026) by 4 codewords.
2. Three pairwise `Aut(Q_10)`-inequivalent explicit size-212 witnesses verified directly
   in the Lean kernel via bit-parallel 1024-bit `Nat` bitmask arithmetic:
   - `witnessCode` (`Z8_flip8`, canonical `ℤ_8 × ℤ_2`-invariant, self-complementary,
     bit-8 free, distance-1 pairs = 170)
   - `witnessCodeZ6` (`Z6_flip6789`, `ℤ_6 × ℤ_2`-invariant, distance-1 pairs = 172)
   - `witnessCodeW2` (`Z8_flip89`, weight-2 translation `0x300`, distance-1 pairs = 192)
3. `gamma2_Q9_le_106`: Explicit 106-vertex self-complementary 2-dominating set
   `witnessQ9 ⊆ {0, 1}^9` (equivalently a multiple covering of farthest-off points,
   `F(9, 1, 2) ≤ 106`), obtained by projecting out free bit 8 of `witnessCode`.
4. `twofold_covering_from_two_dominating_Q9`: General lifting theorem proving that
   any 2-dominating set `S ⊆ Q_9` lifts via `S × {0, 1}` to a simple binary 2-fold
   radius-1 covering code of `Q_10` of cardinality `2 * |S|`.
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

/-! ## Explicit Witness Codes -/

/-- Canonical size-212 witness (`witness_212.json`, `Z8_flip8` family). -/
def witnessCode : List (BitVec 10) :=
[
  0#10, 15#10, 19#10, 21#10, 25#10, 30#10, 35#10, 38#10, 42#10, 45#10, 49#10, 50#10,
  60#10, 69#10, 70#10, 75#10, 76#10, 81#10, 84#10, 90#10, 98#10, 100#10, 105#10, 119#10,
  120#10, 127#10, 135#10, 137#10, 138#10, 140#10, 145#10, 150#10, 152#10, 162#10, 165#10, 168#10,
  180#10, 187#10, 191#10, 195#10, 196#10, 200#10, 210#10, 221#10, 223#10, 225#10, 238#10, 239#10,
  240#10, 247#10, 251#10, 253#10, 254#10, 256#10, 271#10, 275#10, 277#10, 281#10, 286#10, 291#10,
  294#10, 298#10, 301#10, 305#10, 306#10, 316#10, 325#10, 326#10, 331#10, 332#10, 337#10, 340#10,
  346#10, 354#10, 356#10, 361#10, 375#10, 376#10, 383#10, 391#10, 393#10, 394#10, 396#10, 401#10,
  406#10, 408#10, 418#10, 421#10, 424#10, 436#10, 443#10, 447#10, 451#10, 452#10, 456#10, 466#10,
  477#10, 479#10, 481#10, 494#10, 495#10, 496#10, 503#10, 507#10, 509#10, 510#10, 513#10, 514#10,
  516#10, 520#10, 527#10, 528#10, 529#10, 542#10, 544#10, 546#10, 557#10, 567#10, 571#10, 572#10,
  576#10, 580#10, 587#10, 599#10, 602#10, 605#10, 615#10, 617#10, 622#10, 627#10, 629#10, 630#10,
  632#10, 640#10, 647#10, 648#10, 662#10, 667#10, 669#10, 677#10, 683#10, 686#10, 691#10, 692#10,
  697#10, 698#10, 707#10, 717#10, 718#10, 722#10, 725#10, 729#10, 732#10, 737#10, 742#10, 746#10,
  748#10, 752#10, 767#10, 769#10, 770#10, 772#10, 776#10, 783#10, 784#10, 785#10, 798#10, 800#10,
  802#10, 813#10, 823#10, 827#10, 828#10, 832#10, 836#10, 843#10, 855#10, 858#10, 861#10, 871#10,
  873#10, 878#10, 883#10, 885#10, 886#10, 888#10, 896#10, 903#10, 904#10, 918#10, 923#10, 925#10,
  933#10, 939#10, 942#10, 947#10, 948#10, 953#10, 954#10, 963#10, 973#10, 974#10, 978#10, 981#10,
  985#10, 988#10, 993#10, 998#10, 1002#10, 1004#10, 1008#10, 1023#10
]

/-- Projected 106-vertex self-complementary 2-dominating set in `Q_9` (`witness_q9_2dom_106.json`). -/
def witnessQ9 : List (BitVec 9) :=
[
  0#9, 15#9, 19#9, 21#9, 25#9, 30#9, 35#9, 38#9, 42#9, 45#9, 49#9, 50#9,
  60#9, 69#9, 70#9, 75#9, 76#9, 81#9, 84#9, 90#9, 98#9, 100#9, 105#9, 119#9,
  120#9, 127#9, 135#9, 137#9, 138#9, 140#9, 145#9, 150#9, 152#9, 162#9, 165#9, 168#9,
  180#9, 187#9, 191#9, 195#9, 196#9, 200#9, 210#9, 221#9, 223#9, 225#9, 238#9, 239#9,
  240#9, 247#9, 251#9, 253#9, 254#9, 257#9, 258#9, 260#9, 264#9, 271#9, 272#9, 273#9,
  286#9, 288#9, 290#9, 301#9, 311#9, 315#9, 316#9, 320#9, 324#9, 331#9, 343#9, 346#9,
  349#9, 359#9, 361#9, 366#9, 371#9, 373#9, 374#9, 376#9, 384#9, 391#9, 392#9, 406#9,
  411#9, 413#9, 421#9, 427#9, 430#9, 435#9, 436#9, 441#9, 442#9, 451#9, 461#9, 462#9,
  466#9, 469#9, 473#9, 476#9, 481#9, 486#9, 490#9, 492#9, 496#9, 511#9
]

/-- Second structurally distinct size-212 witness (`witness_sym_212_Z6_flip6789.json`). -/
def witnessCodeZ6 : List (BitVec 10) :=
[
  1#10, 2#10, 4#10, 8#10, 9#10, 16#10, 18#10, 31#10, 32#10, 36#10, 47#10, 55#10,
  59#10, 61#10, 62#10, 65#10, 66#10, 68#10, 72#10, 80#10, 91#10, 95#10, 96#10, 109#10,
  111#10, 118#10, 119#10, 123#10, 125#10, 126#10, 128#10, 139#10, 141#10, 147#10, 150#10, 153#10,
  154#10, 165#10, 166#10, 169#10, 172#10, 178#10, 180#10, 191#10, 192#10, 203#10, 205#10, 211#10,
  214#10, 217#10, 218#10, 229#10, 230#10, 233#10, 236#10, 242#10, 244#10, 255#10, 263#10, 265#10,
  270#10, 274#10, 277#10, 284#10, 291#10, 292#10, 298#10, 305#10, 312#10, 319#10, 320#10, 327#10,
  334#10, 341#10, 347#10, 348#10, 355#10, 362#10, 365#10, 369#10, 374#10, 376#10, 384#10, 391#10,
  398#10, 405#10, 411#10, 412#10, 419#10, 426#10, 429#10, 433#10, 438#10, 440#10, 455#10, 457#10,
  462#10, 466#10, 469#10, 476#10, 483#10, 484#10, 490#10, 497#10, 504#10, 511#10, 519#10, 521#10,
  526#10, 530#10, 533#10, 540#10, 547#10, 548#10, 554#10, 561#10, 568#10, 575#10, 576#10, 583#10,
  590#10, 597#10, 603#10, 604#10, 611#10, 618#10, 621#10, 625#10, 630#10, 632#10, 640#10, 647#10,
  654#10, 661#10, 667#10, 668#10, 675#10, 682#10, 685#10, 689#10, 694#10, 696#10, 711#10, 713#10,
  718#10, 722#10, 725#10, 732#10, 739#10, 740#10, 746#10, 753#10, 760#10, 767#10, 768#10, 779#10,
  781#10, 787#10, 790#10, 793#10, 794#10, 805#10, 806#10, 809#10, 812#10, 818#10, 820#10, 831#10,
  832#10, 843#10, 845#10, 851#10, 854#10, 857#10, 858#10, 869#10, 870#10, 873#10, 876#10, 882#10,
  884#10, 895#10, 897#10, 898#10, 900#10, 904#10, 912#10, 923#10, 927#10, 928#10, 941#10, 943#10,
  950#10, 951#10, 955#10, 957#10, 958#10, 961#10, 962#10, 964#10, 968#10, 969#10, 976#10, 978#10,
  991#10, 992#10, 996#10, 1007#10, 1015#10, 1019#10, 1021#10, 1022#10
]

/-- Third structurally distinct size-212 witness (`witness_sym_212_Z8_flip89.json`). -/
def witnessCodeW2 : List (BitVec 10) :=
[
  15#10, 17#10, 19#10, 21#10, 25#10, 30#10, 34#10, 35#10, 38#10, 42#10, 45#10, 49#10,
  50#10, 60#10, 68#10, 69#10, 70#10, 75#10, 76#10, 81#10, 84#10, 90#10, 98#10, 100#10,
  105#10, 120#10, 127#10, 135#10, 136#10, 137#10, 138#10, 140#10, 145#10, 150#10, 152#10, 162#10,
  165#10, 168#10, 180#10, 191#10, 195#10, 196#10, 200#10, 210#10, 223#10, 225#10, 239#10, 240#10,
  247#10, 251#10, 253#10, 254#10, 255#10, 256#10, 257#10, 258#10, 260#10, 264#10, 271#10, 272#10,
  286#10, 288#10, 301#10, 311#10, 315#10, 316#10, 320#10, 331#10, 343#10, 346#10, 349#10, 359#10,
  361#10, 366#10, 371#10, 373#10, 374#10, 375#10, 376#10, 384#10, 391#10, 406#10, 411#10, 413#10,
  421#10, 427#10, 430#10, 435#10, 436#10, 441#10, 442#10, 443#10, 451#10, 461#10, 462#10, 466#10,
  469#10, 473#10, 476#10, 477#10, 481#10, 486#10, 490#10, 492#10, 494#10, 496#10, 512#10, 513#10,
  514#10, 516#10, 520#10, 527#10, 528#10, 542#10, 544#10, 557#10, 567#10, 571#10, 572#10, 576#10,
  587#10, 599#10, 602#10, 605#10, 615#10, 617#10, 622#10, 627#10, 629#10, 630#10, 631#10, 632#10,
  640#10, 647#10, 662#10, 667#10, 669#10, 677#10, 683#10, 686#10, 691#10, 692#10, 697#10, 698#10,
  699#10, 707#10, 717#10, 718#10, 722#10, 725#10, 729#10, 732#10, 733#10, 737#10, 742#10, 746#10,
  748#10, 750#10, 752#10, 783#10, 785#10, 787#10, 789#10, 793#10, 798#10, 802#10, 803#10, 806#10,
  810#10, 813#10, 817#10, 818#10, 828#10, 836#10, 837#10, 838#10, 843#10, 844#10, 849#10, 852#10,
  858#10, 866#10, 868#10, 873#10, 888#10, 895#10, 903#10, 904#10, 905#10, 906#10, 908#10, 913#10,
  918#10, 920#10, 930#10, 933#10, 936#10, 948#10, 959#10, 963#10, 964#10, 968#10, 978#10, 991#10,
  993#10, 1007#10, 1008#10, 1015#10, 1019#10, 1021#10, 1022#10, 1023#10
]

/-! ## Strict Sorting and Duplicate-Freedom Infrastructure -/

private def isStrictlySorted {n : Nat} : List (BitVec n) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a.toNat < b.toNat) && isStrictlySorted (b :: rest)

private theorem lt_of_strictlySorted {n : Nat} :
    ∀ (a : BitVec n) (l : List (BitVec n)),
      isStrictlySorted (a :: l) = true → ∀ y ∈ l, a.toNat < y.toNat := by
  intro a l
  induction l generalizing a with
  | nil => intro _ y hy; cases hy
  | cons b rest ih =>
      intro h y hy
      simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      cases hy with
      | head => exact h.1
      | tail _ hy' => exact Nat.lt_trans h.1 (ih b h.2 y hy')

private theorem nodup_of_strictlySorted {n : Nat} :
    ∀ (l : List (BitVec n)), isStrictlySorted l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
      intro h
      have hrest : isStrictlySorted rest = true := by
        cases rest with
        | nil => rfl
        | cons b tl =>
            simp only [isStrictlySorted, Bool.and_eq_true] at h
            exact h.2
      rw [List.nodup_cons]
      refine ⟨?_, ih hrest⟩
      intro hmem
      exact Nat.lt_irrefl a.toNat (lt_of_strictlySorted a rest h a hmem)

private theorem length_ge_two_of_two_mem {α : Type} (l : List α) (a b : α)
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : l.length ≥ 2 := by
  cases l with
  | nil => cases ha
  | cons x rest =>
      cases rest with
      | nil =>
          simp at ha hb
          exact absurd (ha.trans hb.symm) hne
      | cons y tl => simp

private theorem exists_two_of_nodup_len_ge_two {α : Type} (l : List α)
    (hnd : l.Nodup) (hlen : l.length ≥ 2) :
    ∃ a b : α, a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b tl =>
          rw [List.nodup_cons] at hnd
          refine ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..), ?_⟩
          intro hab
          subst hab
          exact hnd.1 (List.mem_cons_self ..)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
      intro h
      rw [List.nodup_cons] at h
      simp only [List.filter]
      cases hp : p a with
      | false => exact ih h.2
      | true =>
          rw [List.nodup_cons]
          refine ⟨?_, ih h.2⟩
          intro hmem
          rw [List.mem_filter] at hmem
          exact h.1 hmem.1

private theorem nodup_map_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a rest ih =>
      intro h
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨b, hb, hfab⟩
      exact h.1 (hinj b a hfab ▸ hb)

private theorem xor_left_inj {n : Nat} (x a b : BitVec n) (h : x ^^^ a = x ^^^ b) : a = b := by
  have h2 : x ^^^ (x ^^^ a) = x ^^^ (x ^^^ b) := congrArg (fun z => x ^^^ z) h
  simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h2

/-! ## Bit-Parallel `Nat` Bitmask Soundness Infrastructure -/

private def maskOfList {n : Nat} (l : List (BitVec n)) : Nat :=
  l.foldl (fun acc c => acc ||| (1 <<< c.toNat)) 0

private def bitZeroMask (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
      let half := bitZeroMask b k
      if k == b then half else half ||| (half <<< (1 <<< k))

private def bitOneMask (b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      let half := bitOneMask b k
      if k == b then ((1 <<< (1 <<< k)) - 1) <<< (1 <<< k)
      else half ||| (half <<< (1 <<< k))

private def flipMask (n : Nat) (m : Nat) (b : Nat) : Nat :=
  let s := 1 <<< b
  ((m >>> s) &&& bitZeroMask b n) ||| ((m <<< s) &&& bitOneMask b n)

private theorem one_shiftLeft_eq_pow (k : Nat) : (1 <<< k) = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem testBit_foldl_or {n : Nat} (l : List (BitVec n)) (init : Nat) (y : BitVec n) :
    (l.foldl (fun acc c => acc ||| (1 <<< c.toNat)) init).testBit y.toNat = true →
    init.testBit y.toNat = true ∨ y ∈ l := by
  induction l generalizing init with
  | nil => intro h; exact Or.inl h
  | cons c rest ih =>
      intro h
      rcases ih (init ||| (1 <<< c.toNat)) h with hbit | hmem
      · rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hinit | hc
        · exact Or.inl hinit
        · rw [one_shiftLeft_eq_pow, Nat.testBit_two_pow, decide_eq_true_eq] at hc
          have hyc : y = c := BitVec.eq_of_toNat_eq hc.symm
          subst hyc
          exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem c hmem)

private theorem mem_of_testBit_maskOfList {n : Nat} (l : List (BitVec n)) (y : BitVec n)
    (h : (maskOfList l).testBit y.toNat = true) : y ∈ l := by
  rcases testBit_foldl_or l 0 y h with h0 | hmem
  · rw [Nat.zero_testBit] at h0
    cases h0
  · exact hmem

private theorem add_two_pow_eq_xor (x b : Nat) (hb : x.testBit b = false) :
    x + 2 ^ b = x ^^^ 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hlt : i < b
  · have hne : b ≠ i := by omega
    rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hlt]
    simp [hne]
  · by_cases heq : i = b
    · subst heq
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]
      simp
    · have hgt : b < i := by omega
      have hne : b ≠ i := by omega
      simp only [hne, decide_false, Bool.bne_false]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : (x + 2 ^ b) / 2 ^ i = x / 2 ^ i := by
        have hpos_i : 0 < 2 ^ i := Nat.pow_pos (by omega)
        have hpos_b1 : 0 < 2 ^ (b + 1) := Nat.pow_pos (by omega)
        have hpow_split : 2 ^ i = 2 ^ (i - (b + 1)) * 2 ^ (b + 1) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        let r := x % 2 ^ i
        have hr_lt : r < 2 ^ i := Nat.mod_lt x hpos_i
        have hrx : x = 2 ^ i * (x / 2 ^ i) + r := (Nat.div_add_mod x (2 ^ i)).symm
        have hr_bit : r.testBit b = false := by
          change (x % 2 ^ i).testBit b = false
          rw [Nat.testBit_mod_two_pow]
          simp [hgt, hb]
        let q := r / 2 ^ (b + 1)
        let t := r % 2 ^ (b + 1)
        have hrt : r = 2 ^ (b + 1) * q + t := (Nat.div_add_mod r (2 ^ (b + 1))).symm
        have ht_lt : t < 2 ^ (b + 1) := Nat.mod_lt r hpos_b1
        have hq_lt : q < 2 ^ (i - (b + 1)) := by
          have : q * 2 ^ (b + 1) < 2 ^ (i - (b + 1)) * 2 ^ (b + 1) := by
            rw [← hpow_split, Nat.mul_comm]
            omega
          exact Nat.lt_of_mul_lt_mul_right this
        have ht_bit : t.testBit b = false := by
          change (r % 2 ^ (b + 1)).testBit b = false
          rw [Nat.testBit_mod_two_pow]
          simp [hr_bit]
        have ht_lt_b : t < 2 ^ b := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at ht_bit
          have ht_mod : t / 2 ^ b % 2 ≠ 1 := ht_bit
          have hpow_b1 : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
          have hdiv_lt : t / 2 ^ b < 2 := by
            apply Nat.div_lt_of_lt_mul
            omega
          have hdiv_zero : t / 2 ^ b = 0 := by
            generalize t / 2 ^ b = u at hdiv_lt ht_mod
            omega
          have hpos_b : 0 < 2 ^ b := Nat.pow_pos (by omega)
          have hmod_eq : t = 2 ^ b * (t / 2 ^ b) + t % 2 ^ b := (Nat.div_add_mod t (2 ^ b)).symm
          have hmod_lt : t % 2 ^ b < 2 ^ b := Nat.mod_lt t hpos_b
          rw [hdiv_zero, Nat.mul_zero, Nat.zero_add] at hmod_eq
          omega
        have hr_add_lt : r + 2 ^ b < 2 ^ i := by
          have h1 : t + 2 ^ b < 2 ^ (b + 1) := by
            have : 2 ^ (b + 1) = 2 ^ b * 2 := Nat.pow_succ 2 b
            omega
          have h2 : (q + 1) * 2 ^ (b + 1) ≤ 2 ^ (i - (b + 1)) * 2 ^ (b + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h2
          rw [hpow_split, hrt, Nat.mul_comm (2 ^ (b + 1)) q]
          omega
        have hx_add : x + 2 ^ b = 2 ^ i * (x / 2 ^ i) + (r + 2 ^ b) := by omega
        rw [hx_add, Nat.mul_add_div hpos_i, Nat.div_eq_of_lt hr_add_lt, Nat.add_zero]
      rw [hdiv]

private theorem sub_two_pow_eq_xor (x b : Nat) (hb : x.testBit b = true) :
    2 ^ b ≤ x ∧ x - 2 ^ b = x ^^^ 2 ^ b := by
  have hge : 2 ^ b ≤ x := by
    by_cases h : 2 ^ b ≤ x
    · exact h
    · exfalso
      have hlt' : x < 2 ^ b := by omega
      have hf := Nat.testBit_lt_two_pow hlt'
      rw [hf] at hb
      cases hb
  refine ⟨hge, ?_⟩
  let y := x - 2 ^ b
  have hxy : 2 ^ b + y = x := by omega
  have hyb : y.testBit b = false := by
    have h1 := Nat.testBit_two_pow_add_eq y b
    rw [hxy, hb] at h1
    cases hyt : y.testBit b
    · rfl
    · rw [hyt] at h1; cases h1
  have hyxor : y + 2 ^ b = y ^^^ 2 ^ b := add_two_pow_eq_xor y b hyb
  have hxe : x = y ^^^ 2 ^ b := by omega
  change y = x ^^^ 2 ^ b
  rw [hxe]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_xor]

private theorem testBit_bitZeroMask_imp (b : Nat) :
    ∀ (k x : Nat), (bitZeroMask b k).testBit x = true → x < 2 ^ k ∧ x.testBit b = false := by
  intro k
  induction k with
  | zero =>
      intro x h
      simp only [bitZeroMask] at h
      have h1 : (2 ^ 0).testBit x = true := h
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at h1
      subst h1
      exact ⟨by omega, Nat.zero_testBit b⟩
  | succ k ih =>
      intro x h
      simp only [bitZeroMask] at h
      by_cases hkb : k = b
      · subst hkb
        simp only [beq_self_eq_true, ite_true] at h
        rcases ih x h with ⟨hx, hxb⟩
        have hlt : x < 2 ^ (k + 1) := by
          have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          omega
        exact ⟨hlt, hxb⟩
      · have hbeq : (k == b) = false := beq_false_of_ne hkb
        simp only [hbeq, Bool.false_eq_true, ite_false, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hlo | hhi
        · rcases ih x hlo with ⟨hx, hxb⟩
          have hlt : x < 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
            omega
          exact ⟨hlt, hxb⟩
        · rw [one_shiftLeft_eq_pow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hhi
          rcases ih (x - 2 ^ k) hhi.2 with ⟨hr, hrb⟩
          have hlt : x < 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
            omega
          refine ⟨hlt, ?_⟩
          by_cases hbk : b < k
          · have hx : x = 2 ^ k + (x - 2 ^ k) := by omega
            rw [hx, Nat.testBit_two_pow_add_gt hbk]
            exact hrb
          · have hltb : x < 2 ^ b :=
              Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
            exact Nat.testBit_lt_two_pow hltb

private theorem testBit_bitOneMask_imp (b : Nat) :
    ∀ (k x : Nat), (bitOneMask b k).testBit x = true → x < 2 ^ k ∧ x.testBit b = true := by
  intro k
  induction k with
  | zero =>
      intro x h
      simp [bitOneMask] at h
  | succ k ih =>
      intro x h
      simp only [bitOneMask] at h
      by_cases hkb : k = b
      · subst hkb
        simp only [beq_self_eq_true, ite_true, one_shiftLeft_eq_pow,
                   Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
                   Bool.and_eq_true, decide_eq_true_eq] at h
        have hlt : x < 2 ^ (k + 1) := by
          have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          omega
        refine ⟨hlt, ?_⟩
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
        have hx : x = 2 ^ k * 1 + (x - 2 ^ k) := by omega
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        rw [hx, Nat.mul_add_div hpos, Nat.div_eq_of_lt h.2]
      · have hbeq : (k == b) = false := beq_false_of_ne hkb
        simp only [hbeq, Bool.false_eq_true, ite_false, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with hlo | hhi
        · rcases ih x hlo with ⟨hx, hxb⟩
          have hlt : x < 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
            omega
          exact ⟨hlt, hxb⟩
        · rw [one_shiftLeft_eq_pow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hhi
          rcases ih (x - 2 ^ k) hhi.2 with ⟨hr, hrb⟩
          have hlt : x < 2 ^ (k + 1) := by
            have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
            omega
          refine ⟨hlt, ?_⟩
          by_cases hbk : b < k
          · have hx : x = 2 ^ k + (x - 2 ^ k) := by omega
            rw [hx, Nat.testBit_two_pow_add_gt hbk]
            exact hrb
          · have hltb : x - 2 ^ k < 2 ^ b :=
              Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
            have hf := Nat.testBit_lt_two_pow hltb
            rw [hf] at hrb
            cases hrb

private theorem testBit_flipMask_imp {n : Nat} (m : Nat) (b : Nat) (hb : b < n) (x : BitVec n)
    (h : (flipMask n m b).testBit x.toNat = true) :
    m.testBit (x ^^^ BitVec.ofNat n (1 <<< b)).toNat = true := by
  have hpow_lt : 2 ^ b < 2 ^ n := Nat.pow_lt_pow_right (by omega) hb
  have he_toNat : (BitVec.ofNat n (1 <<< b)).toNat = 2 ^ b := by
    rw [BitVec.toNat_ofNat, one_shiftLeft_eq_pow, Nat.mod_eq_of_lt hpow_lt]
  rw [BitVec.toNat_xor, he_toNat]
  simp only [flipMask, one_shiftLeft_eq_pow, Nat.testBit_or, Nat.testBit_and,
             Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.or_eq_true,
             Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hm, hzero⟩ | ⟨⟨_, hm⟩, hone⟩
  · have hxb : x.toNat.testBit b = false := (testBit_bitZeroMask_imp b n x.toNat hzero).2
    have hadd : x.toNat + 2 ^ b = x.toNat ^^^ 2 ^ b := add_two_pow_eq_xor x.toNat b hxb
    rw [Nat.add_comm] at hm
    rwa [← hadd]
  · have hxb : x.toNat.testBit b = true := (testBit_bitOneMask_imp b n x.toNat hone).2
    have hsub : x.toNat - 2 ^ b = x.toNat ^^^ 2 ^ b := (sub_two_pow_eq_xor x.toNat b hxb).2
    rwa [← hsub]

/-! ## Bit-Parallel Twofold Covering Certificate for `Q_10` -/

private def accStep (n : Nat) (m : Nat) (acc : Nat × Nat) (b : Nat) : Nat × Nat :=
  let nb := flipMask n m b
  (acc.1 ||| nb, acc.2 ||| (acc.1 &&& nb))

private def twofoldAcc10 (m : Nat) : Nat :=
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9].foldl (accStep 10 m) (m, 0)).2

private def offset10 (b : Nat) : BitVec 10 :=
  BitVec.ofNat 10 (1 <<< b)

private theorem pow2_inj {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · exfalso; have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt; omega
  · by_cases hgt : b < a
    · exfalso; have := Nat.pow_lt_pow_right (by omega : 1 < 2) hgt; omega
    · omega

private theorem accStep_inv {n : Nat} (C : List (BitVec n)) (x : BitVec n)
    (bits : List Nat) (hbits : ∀ b ∈ bits, b < n) (hnd : bits.Nodup)
    (done : List (BitVec n)) (hdisj : ∀ b ∈ bits, BitVec.ofNat n (1 <<< b) ∉ done)
    (g1 g2 : Nat)
    (hg1 : g1.testBit x.toNat = true → ∃ e ∈ done, (x ^^^ e) ∈ C)
    (hg2 : g2.testBit x.toNat = true →
      ∃ e₁ e₂ : BitVec n, e₁ ∈ done ∧ e₂ ∈ done ∧ e₁ ≠ e₂ ∧ (x ^^^ e₁) ∈ C ∧ (x ^^^ e₂) ∈ C) :
    let res := bits.foldl (accStep n (maskOfList C)) (g1, g2)
    (res.1.testBit x.toNat = true →
      ∃ e, (e ∈ done ∨ ∃ b ∈ bits, e = BitVec.ofNat n (1 <<< b)) ∧ (x ^^^ e) ∈ C) ∧
    (res.2.testBit x.toNat = true →
      ∃ e₁ e₂ : BitVec n,
        (e₁ ∈ done ∨ ∃ b ∈ bits, e₁ = BitVec.ofNat n (1 <<< b)) ∧
        (e₂ ∈ done ∨ ∃ b ∈ bits, e₂ = BitVec.ofNat n (1 <<< b)) ∧
        e₁ ≠ e₂ ∧ (x ^^^ e₁) ∈ C ∧ (x ^^^ e₂) ∈ C) := by
  induction bits generalizing done g1 g2 with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro h; rcases hg1 h with ⟨e, he, hm⟩; exact ⟨e, Or.inl he, hm⟩
      · intro h; rcases hg2 h with ⟨e₁, e₂, h1, h2, hne, hm1, hm2⟩
        exact ⟨e₁, e₂, Or.inl h1, Or.inl h2, hne, hm1, hm2⟩
  | cons b rest ih =>
      rw [List.nodup_cons] at hnd
      have hb_lt : b < n := hbits b (List.mem_cons_self ..)
      have hrest_lt : ∀ b' ∈ rest, b' < n := fun b' hb' => hbits b' (List.mem_cons_of_mem b hb')
      let eb : BitVec n := BitVec.ofNat n (1 <<< b)
      have heb_not_done : eb ∉ done := hdisj b (List.mem_cons_self ..)
      have hdisj' : ∀ b' ∈ rest, BitVec.ofNat n (1 <<< b') ∉ (eb :: done) := by
        intro b' hb' hmem
        rw [List.mem_cons] at hmem
        rcases hmem with heq | hdone
        · have hb'_lt : b' < n := hrest_lt b' hb'
          have hto := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, one_shiftLeft_eq_pow, one_shiftLeft_eq_pow,
              Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hb'_lt),
              Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hb_lt)] at hto
          have hbb' : b' = b := pow2_inj hto
          exact hnd.1 (hbb' ▸ hb')
        · exact hdisj b' (List.mem_cons_of_mem b hb') hdone
      have hg1' : ((accStep n (maskOfList C) (g1, g2) b).1).testBit x.toNat = true →
          ∃ e ∈ (eb :: done), (x ^^^ e) ∈ C := by
        intro h
        simp only [accStep, Nat.testBit_or, Bool.or_eq_true] at h
        rcases h with h1 | hnb
        · rcases hg1 h1 with ⟨e, he, hm⟩
          exact ⟨e, List.mem_cons_of_mem eb he, hm⟩
        · have hm := mem_of_testBit_maskOfList C (x ^^^ eb)
            (testBit_flipMask_imp (maskOfList C) b hb_lt x hnb)
          exact ⟨eb, List.mem_cons_self .., hm⟩
      have hg2' : ((accStep n (maskOfList C) (g1, g2) b).2).testBit x.toNat = true →
          ∃ e₁ e₂ : BitVec n, e₁ ∈ (eb :: done) ∧ e₂ ∈ (eb :: done) ∧
            e₁ ≠ e₂ ∧ (x ^^^ e₁) ∈ C ∧ (x ^^^ e₂) ∈ C := by
        intro h
        simp only [accStep, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h2 | ⟨h1, hnb⟩
        · rcases hg2 h2 with ⟨e₁, e₂, h1, h2, hne, hm1, hm2⟩
          exact ⟨e₁, e₂, List.mem_cons_of_mem eb h1, List.mem_cons_of_mem eb h2, hne, hm1, hm2⟩
        · rcases hg1 h1 with ⟨e₁, he₁, hm₁⟩
          have hm₂ := mem_of_testBit_maskOfList C (x ^^^ eb)
            (testBit_flipMask_imp (maskOfList C) b hb_lt x hnb)
          have hne : e₁ ≠ eb := fun heq => heb_not_done (heq ▸ he₁)
          exact ⟨e₁, eb, List.mem_cons_of_mem eb he₁, List.mem_cons_self .., hne, hm₁, hm₂⟩
      have hres := ih hrest_lt hnd.2 (eb :: done) hdisj'
        (accStep n (maskOfList C) (g1, g2) b).1 (accStep n (maskOfList C) (g1, g2) b).2 hg1' hg2'
      refine ⟨?_, ?_⟩
      · intro h
        rcases hres.1 h with ⟨e, he, hm⟩
        rcases he with he' | ⟨b', hb', rfl⟩
        · rw [List.mem_cons] at he'
          rcases he' with rfl | hdone
          · exact ⟨eb, Or.inr ⟨b, List.mem_cons_self .., rfl⟩, hm⟩
          · exact ⟨e, Or.inl hdone, hm⟩
        · exact ⟨_, Or.inr ⟨b', List.mem_cons_of_mem b hb', rfl⟩, hm⟩
      · intro h
        rcases hres.2 h with ⟨e₁, e₂, he₁, he₂, hne, hm₁, hm₂⟩
        have liftMem : ∀ e, (e ∈ (eb :: done) ∨ ∃ b' ∈ rest, e = BitVec.ofNat n (1 <<< b')) →
            (e ∈ done ∨ ∃ b' ∈ (b :: rest), e = BitVec.ofNat n (1 <<< b')) := by
          intro e he
          rcases he with he' | ⟨b', hb', rfl⟩
          · rw [List.mem_cons] at he'
            rcases he' with rfl | hdone
            · exact Or.inr ⟨b, List.mem_cons_self .., rfl⟩
            · exact Or.inl hdone
          · exact Or.inr ⟨b', List.mem_cons_of_mem b hb', rfl⟩
        exact ⟨e₁, e₂, liftMem e₁ he₁, liftMem e₂ he₂, hne, hm₁, hm₂⟩

private theorem hammingWeight10_zero : hammingWeight10 0#10 = 0 := by decide

private theorem hammingWeight10_unit (b : Nat) (hb : b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) :
    hammingWeight10 (BitVec.ofNat 10 (1 <<< b)) = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem testBit_one_shiftLeft_sub_one (N i : Nat) :
    ((1 <<< N) - 1).testBit i = decide (i < N) := by
  rw [one_shiftLeft_eq_pow, Nat.testBit_two_pow_sub_one]

private theorem twofold_cover_of_bitmask (C : List (BitVec 10))
    (hok : twofoldAcc10 (maskOfList C) = (1 <<< 1024) - 1) :
    ∀ x : BitVec 10,
      (C.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2 := by
  intro x
  have hbits_lt : ∀ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat), b < 10 := by decide
  have hbits_nd : ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat).Nodup := by decide
  have hdisj : ∀ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat),
      BitVec.ofNat 10 (1 <<< b) ∉ [0#10] := by decide
  have hg1 : (maskOfList C).testBit x.toNat = true → ∃ e ∈ [0#10], (x ^^^ e) ∈ C := by
    intro h
    have hm := mem_of_testBit_maskOfList C x h
    exact ⟨0#10, List.mem_cons_self .., by simpa using hm⟩
  have hg2 : (0 : Nat).testBit x.toNat = true →
      ∃ e₁ e₂ : BitVec 10, e₁ ∈ [0#10] ∧ e₂ ∈ [0#10] ∧ e₁ ≠ e₂ ∧ (x ^^^ e₁) ∈ C ∧ (x ^^^ e₂) ∈ C := by
    intro h; rw [Nat.zero_testBit] at h; cases h
  have hinv := (accStep_inv C x [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] hbits_lt hbits_nd [0#10] hdisj
    (maskOfList C) 0 hg1 hg2).2
  have hbit : (twofoldAcc10 (maskOfList C)).testBit x.toNat = true := by
    rw [hok, testBit_one_shiftLeft_sub_one, decide_eq_true_eq]
    exact x.isLt
  rcases hinv hbit with ⟨e₁, e₂, he₁, he₂, hne, hm₁, hm₂⟩
  have hdist : ∀ e : BitVec 10,
      (e ∈ [0#10] ∨ ∃ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat),
        e = BitVec.ofNat 10 (1 <<< b)) →
      hammingDist10 x (x ^^^ e) ≤ 1 := by
    intro e he
    have hxe : hammingDist10 x (x ^^^ e) = hammingWeight10 e := by
      simp only [hammingDist10, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [hxe]
    rcases he with h0 | ⟨b, hb, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h0
      subst h0; rw [hammingWeight10_zero]; omega
    · rw [hammingWeight10_unit b hb]; omega
  have hc_ne : x ^^^ e₁ ≠ x ^^^ e₂ := fun heq => hne (xor_left_inj x e₁ e₂ heq)
  have hf1 : (x ^^^ e₁) ∈ C.filter (fun c => decide (hammingDist10 x c ≤ 1)) := by
    rw [List.mem_filter]; exact ⟨hm₁, decide_eq_true (hdist e₁ he₁)⟩
  have hf2 : (x ^^^ e₂) ∈ C.filter (fun c => decide (hammingDist10 x c ≤ 1)) := by
    rw [List.mem_filter]; exact ⟨hm₂, decide_eq_true (hdist e₂ he₂)⟩
  exact length_ge_two_of_two_mem _ (x ^^^ e₁) (x ^^^ e₂) hf1 hf2 hc_ne

/-! ## Bit-Parallel 2-Domination Certificate for `Q_9` -/

private def twoDomAcc9 (m : Nat) : Nat :=
  m ||| ([0, 1, 2, 3, 4, 5, 6, 7, 8].foldl (accStep 9 m) (0, 0)).2

private theorem hammingWeight9_unit (b : Nat) (hb : b ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8]) :
    hammingWeight9 (BitVec.ofNat 9 (1 <<< b)) = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem two_dominating_of_bitmask (S : List (BitVec 9))
    (hok : twoDomAcc9 (maskOfList S) = (1 <<< 512) - 1) :
    ∀ y : BitVec 9, y ∉ S →
      (S.filter (fun s => decide (hammingDist9 y s = 1))).length ≥ 2 := by
  intro y hy_not_in
  have hbits_lt : ∀ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat), b < 9 := by decide
  have hbits_nd : ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).Nodup := by decide
  have hdisj : ∀ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat),
      BitVec.ofNat 9 (1 <<< b) ∉ ([] : List (BitVec 9)) := fun _ _ h => by cases h
  have hg0 : (0 : Nat).testBit y.toNat = true → ∃ e ∈ ([] : List (BitVec 9)), (y ^^^ e) ∈ S := by
    intro h; rw [Nat.zero_testBit] at h; cases h
  have hg02 : (0 : Nat).testBit y.toNat = true →
      ∃ e₁ e₂ : BitVec 9, e₁ ∈ ([] : List (BitVec 9)) ∧ e₂ ∈ ([] : List (BitVec 9)) ∧
        e₁ ≠ e₂ ∧ (y ^^^ e₁) ∈ S ∧ (y ^^^ e₂) ∈ S := by
    intro h; rw [Nat.zero_testBit] at h; cases h
  have hinv := (accStep_inv S y [0, 1, 2, 3, 4, 5, 6, 7, 8] hbits_lt hbits_nd [] hdisj
    0 0 hg0 hg02).2
  have hbit : (twoDomAcc9 (maskOfList S)).testBit y.toNat = true := by
    rw [hok, testBit_one_shiftLeft_sub_one, decide_eq_true_eq]
    exact y.isLt
  simp only [twoDomAcc9, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with hself | hge2
  · exact absurd (mem_of_testBit_maskOfList S y hself) hy_not_in
  · rcases hinv hge2 with ⟨e₁, e₂, he₁, he₂, hne, hm₁, hm₂⟩
    have hdist : ∀ e : BitVec 9,
        (e ∈ ([] : List (BitVec 9)) ∨
          ∃ b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat), e = BitVec.ofNat 9 (1 <<< b)) →
        hammingDist9 y (y ^^^ e) = 1 := by
      intro e he
      rcases he with hnil | ⟨b, hb, rfl⟩
      · cases hnil
      · simp only [hammingDist9, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        exact hammingWeight9_unit b hb
    have hs_ne : y ^^^ e₁ ≠ y ^^^ e₂ := fun heq => hne (xor_left_inj y e₁ e₂ heq)
    have hf1 : (y ^^^ e₁) ∈ S.filter (fun s => decide (hammingDist9 y s = 1)) := by
      rw [List.mem_filter]; exact ⟨hm₁, decide_eq_true (hdist e₁ he₁)⟩
    have hf2 : (y ^^^ e₂) ∈ S.filter (fun s => decide (hammingDist9 y s = 1)) := by
      rw [List.mem_filter]; exact ⟨hm₂, decide_eq_true (hdist e₂ he₂)⟩
    exact length_ge_two_of_two_mem _ (y ^^^ e₁) (y ^^^ e₂) hf1 hf2 hs_ne

/-! ## Kernel-Verified Concrete Witness Theorems -/

set_option maxRecDepth 2048 in
private theorem witnessCode_mask_ok :
    twofoldAcc10 (maskOfList witnessCode) = (1 <<< 1024) - 1 := by
  rfl

set_option maxRecDepth 2048 in
private theorem witnessCodeZ6_mask_ok :
    twofoldAcc10 (maskOfList witnessCodeZ6) = (1 <<< 1024) - 1 := by
  rfl

set_option maxRecDepth 2048 in
private theorem witnessCodeW2_mask_ok :
    twofoldAcc10 (maskOfList witnessCodeW2) = (1 <<< 1024) - 1 := by
  rfl

set_option maxRecDepth 2048 in
private theorem witnessQ9_mask_ok :
    twoDomAcc9 (maskOfList witnessQ9) = (1 <<< 512) - 1 := by
  rfl

set_option maxRecDepth 2048 in
theorem witnessCode_length : witnessCode.length = 212 := by decide
set_option maxRecDepth 2048 in
theorem witnessCode_nodup : witnessCode.Nodup :=
  nodup_of_strictlySorted witnessCode (by decide)
theorem witnessCode_twofold_cover :
    ∀ x : BitVec 10, (witnessCode.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2 :=
  twofold_cover_of_bitmask witnessCode witnessCode_mask_ok

set_option maxRecDepth 2048 in
theorem witnessCodeZ6_length : witnessCodeZ6.length = 212 := by decide
set_option maxRecDepth 2048 in
theorem witnessCodeZ6_nodup : witnessCodeZ6.Nodup :=
  nodup_of_strictlySorted witnessCodeZ6 (by decide)
theorem witnessCodeZ6_twofold_cover :
    ∀ x : BitVec 10, (witnessCodeZ6.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2 :=
  twofold_cover_of_bitmask witnessCodeZ6 witnessCodeZ6_mask_ok

set_option maxRecDepth 2048 in
theorem witnessCodeW2_length : witnessCodeW2.length = 212 := by decide
set_option maxRecDepth 2048 in
theorem witnessCodeW2_nodup : witnessCodeW2.Nodup :=
  nodup_of_strictlySorted witnessCodeW2 (by decide)
theorem witnessCodeW2_twofold_cover :
    ∀ x : BitVec 10, (witnessCodeW2.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2 :=
  twofold_cover_of_bitmask witnessCodeW2 witnessCodeW2_mask_ok

set_option maxRecDepth 2048 in
theorem witnessQ9_length : witnessQ9.length = 106 := by decide
set_option maxRecDepth 2048 in
theorem witnessQ9_nodup : witnessQ9.Nodup :=
  nodup_of_strictlySorted witnessQ9 (by decide)
theorem witnessQ9_two_dominating :
    ∀ y : BitVec 9, y ∉ witnessQ9 →
      (witnessQ9.filter (fun s => decide (hammingDist9 y s = 1))).length ≥ 2 :=
  two_dominating_of_bitmask witnessQ9 witnessQ9_mask_ok

/-! ## Headline Theorems (Matching `Challenge.lean`) -/

/-- Upper bound `K_2(10, 1, 2) ≤ 212` over `BitVec 10`. -/
theorem K2_10_1_2_le_212 :
    ∃ C : List (BitVec 10),
      C.length = 212 ∧
      C.Nodup ∧
      (∀ x : BitVec 10,
        (C.filter (fun c => decide (hammingDist10 x c ≤ 1))).length ≥ 2) :=
  ⟨witnessCode, witnessCode_length, witnessCode_nodup, witnessCode_twofold_cover⟩

private def toFn10 (x : BitVec 10) : Fin 10 → Bool :=
  fun i => x.getLsbD i.val

private def ofFnNat (f : Fin 10 → Bool) : (k : Nat) → k ≤ 10 → Nat
  | 0, _ => 0
  | k + 1, hk =>
      ofFnNat f k (by omega) ||| (if f ⟨k, hk⟩ then 1 <<< k else 0)

private theorem testBit_ofFnNat (f : Fin 10 → Bool) :
    ∀ (k : Nat) (hk : k ≤ 10) (i : Nat),
      (ofFnNat f k hk).testBit i = if h : i < k then f ⟨i, Nat.lt_of_lt_of_le h hk⟩ else false := by
  intro k
  induction k with
  | zero =>
      intro hk i
      simp [ofFnNat, Nat.zero_testBit]
  | succ k ih =>
      intro hk i
      simp only [ofFnNat, Nat.testBit_or]
      rw [ih (by omega) i]
      by_cases hik : i < k
      · have hne : k ≠ i := by omega
        have hlt' : i < k + 1 := by omega
        cases hf : f ⟨k, hk⟩
        · simp [hik, hlt', Nat.zero_testBit]
        · simp [hik, hlt', one_shiftLeft_eq_pow, hne]
      · by_cases heq : i = k
        · subst heq
          have hlt' : i < i + 1 := by omega
          cases hf : f ⟨i, hk⟩
          · simp [hik, hlt', Nat.zero_testBit, hf]
          · simp [hik, hlt', one_shiftLeft_eq_pow, hf]
        · have hne : k ≠ i := by omega
          have hnot : ¬ i < k + 1 := by omega
          cases hf : f ⟨k, hk⟩
          · simp [hik, hnot, Nat.zero_testBit]
          · simp [hik, hnot, one_shiftLeft_eq_pow, hne]

private def ofFn10 (f : Fin 10 → Bool) : BitVec 10 :=
  BitVec.ofNat 10 (ofFnNat f 10 (Nat.le_refl 10))

private theorem bit_ofFn10_eq (f : Fin 10 → Bool) (i : Fin 10) :
    (ofFn10 f).getLsbD i.val = f i := by
  change (BitVec.ofNat 10 (ofFnNat f 10 (Nat.le_refl 10))).toNat.testBit i.val = f i
  rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, testBit_ofFnNat]
  simp [i.isLt]

private theorem toFn10_ofFn10 (f : Fin 10 → Bool) : toFn10 (ofFn10 f) = f := by
  funext i
  exact bit_ofFn10_eq f i

private theorem toFn10_inj (a b : BitVec 10) (h : toFn10 a = toFn10 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 10
  · have hfn := congrFun h ⟨i, hi⟩
    exact hfn
  · have ha : a.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]

private theorem hammingDistFn10_toFn10 (x y : BitVec 10) :
    hammingDistFn10 (toFn10 x) (toFn10 y) = hammingDist10 x y := by
  simp only [hammingDistFn10, hammingDist10, hammingWeight10, toFn10, BitVec.getLsbD_xor]
  rfl

/-- Upper bound `K_2(10, 1, 2) ≤ 212` over `Fin 10 → Bool`. -/
theorem K2_10_1_2_le_212_fn :
    ∃ C : List (Fin 10 → Bool),
      C.length = 212 ∧
      C.Nodup ∧
      (∀ x : Fin 10 → Bool,
        (C.filter (fun c => decide (hammingDistFn10 x c ≤ 1))).length ≥ 2) := by
  refine ⟨witnessCode.map toFn10, ?_, ?_, ?_⟩
  · rw [List.length_map]; exact witnessCode_length
  · exact nodup_map_inj toFn10 toFn10_inj witnessCode witnessCode_nodup
  · intro f
    let x := ofFn10 f
    have hfx : toFn10 x = f := toFn10_ofFn10 f
    have hcov := witnessCode_twofold_cover x
    have hnd := nodup_filter (fun c => decide (hammingDist10 x c ≤ 1)) witnessCode witnessCode_nodup
    rcases exists_two_of_nodup_len_ge_two _ hnd hcov with ⟨c₁, c₂, hm₁, hm₂, hne⟩
    rw [List.mem_filter, decide_eq_true_eq] at hm₁ hm₂
    have h1 : toFn10 c₁ ∈ (witnessCode.map toFn10).filter (fun c => decide (hammingDistFn10 f c ≤ 1)) := by
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨List.mem_map_of_mem hm₁.1, ?_⟩
      rw [← hfx, hammingDistFn10_toFn10]
      exact hm₁.2
    have h2 : toFn10 c₂ ∈ (witnessCode.map toFn10).filter (fun c => decide (hammingDistFn10 f c ≤ 1)) := by
      rw [List.mem_filter, decide_eq_true_eq]
      refine ⟨List.mem_map_of_mem hm₂.1, ?_⟩
      rw [← hfx, hammingDistFn10_toFn10]
      exact hm₂.2
    have hne' : toFn10 c₁ ≠ toFn10 c₂ := fun heq => hne (toFn10_inj c₁ c₂ heq)
    exact length_ge_two_of_two_mem _ (toFn10 c₁) (toFn10 c₂) h1 h2 hne'

/-- Upper bound `γ_2(Q_9) = F(9, 1, 2) ≤ 106` over `BitVec 9`. -/
theorem gamma2_Q9_le_106 :
    ∃ S : List (BitVec 9),
      S.length = 106 ∧
      S.Nodup ∧
      (∀ y : BitVec 9, y ∉ S →
        (S.filter (fun s => decide (hammingDist9 y s = 1))).length ≥ 2) :=
  ⟨witnessQ9, witnessQ9_length, witnessQ9_nodup, witnessQ9_two_dominating⟩

/-! ## General Lifting Theorem: `K_2(10, 1, 2) ≤ 2 · γ_2(Q_9)` -/

private def embed0 (y : BitVec 9) : BitVec 10 := BitVec.ofNat 10 y.toNat
private def embed1 (y : BitVec 9) : BitVec 10 := BitVec.ofNat 10 (y.toNat + 512)

private theorem embed0_toNat (y : BitVec 9) : (embed0 y).toNat = y.toNat := by
  simp only [embed0, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := y.isLt; omega)

private theorem embed1_toNat (y : BitVec 9) : (embed1 y).toNat = y.toNat + 512 := by
  simp only [embed1, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := y.isLt; omega)

private theorem embed0_inj (a b : BitVec 9) (h : embed0 a = embed0 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rw [embed0_toNat, embed0_toNat] at this
  exact this

private theorem embed1_inj (a b : BitVec 9) (h : embed1 a = embed1 b) : a = b := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  rw [embed1_toNat, embed1_toNat] at this
  omega

private theorem embed0_ne_embed1 (a b : BitVec 9) : embed0 a ≠ embed1 b := by
  intro h
  have := congrArg BitVec.toNat h
  rw [embed0_toNat, embed1_toNat] at this
  have ha := a.isLt
  omega

private theorem embed0_getLsbD_lt9 (y : BitVec 9) (i : Nat) (_hi : i < 9) :
    (embed0 y).getLsbD i = y.getLsbD i := by
  change (embed0 y).toNat.testBit i = y.toNat.testBit i
  rw [embed0_toNat]

private theorem embed0_getLsbD_9 (y : BitVec 9) : (embed0 y).getLsbD 9 = false := by
  change (embed0 y).toNat.testBit 9 = false
  rw [embed0_toNat]
  exact Nat.testBit_lt_two_pow y.isLt

private theorem embed1_getLsbD_lt9 (y : BitVec 9) (i : Nat) (hi : i < 9) :
    (embed1 y).getLsbD i = y.getLsbD i := by
  change (embed1 y).toNat.testBit i = y.toNat.testBit i
  rw [embed1_toNat, Nat.add_comm]
  exact Nat.testBit_two_pow_add_gt hi y.toNat

private theorem embed1_getLsbD_9 (y : BitVec 9) : (embed1 y).getLsbD 9 = true := by
  change (embed1 y).toNat.testBit 9 = true
  rw [embed1_toNat, Nat.add_comm]
  have h0 : y.toNat.testBit 9 = false := Nat.testBit_lt_two_pow y.isLt
  have h1 := Nat.testBit_two_pow_add_eq y.toNat 9
  rw [h0] at h1
  exact h1

private theorem hammingDist10_embed0_embed0 (a b : BitVec 9) :
    hammingDist10 (embed0 a) (embed0 b) = hammingDist9 a b := by
  simp only [hammingDist10, hammingDist9, hammingWeight10, hammingWeight9, BitVec.getLsbD_xor,
    embed0_getLsbD_lt9 a 0 (by omega), embed0_getLsbD_lt9 b 0 (by omega),
    embed0_getLsbD_lt9 a 1 (by omega), embed0_getLsbD_lt9 b 1 (by omega),
    embed0_getLsbD_lt9 a 2 (by omega), embed0_getLsbD_lt9 b 2 (by omega),
    embed0_getLsbD_lt9 a 3 (by omega), embed0_getLsbD_lt9 b 3 (by omega),
    embed0_getLsbD_lt9 a 4 (by omega), embed0_getLsbD_lt9 b 4 (by omega),
    embed0_getLsbD_lt9 a 5 (by omega), embed0_getLsbD_lt9 b 5 (by omega),
    embed0_getLsbD_lt9 a 6 (by omega), embed0_getLsbD_lt9 b 6 (by omega),
    embed0_getLsbD_lt9 a 7 (by omega), embed0_getLsbD_lt9 b 7 (by omega),
    embed0_getLsbD_lt9 a 8 (by omega), embed0_getLsbD_lt9 b 8 (by omega),
    embed0_getLsbD_9 a, embed0_getLsbD_9 b]
  simp

private theorem hammingDist10_embed1_embed1 (a b : BitVec 9) :
    hammingDist10 (embed1 a) (embed1 b) = hammingDist9 a b := by
  simp only [hammingDist10, hammingDist9, hammingWeight10, hammingWeight9, BitVec.getLsbD_xor,
    embed1_getLsbD_lt9 a 0 (by omega), embed1_getLsbD_lt9 b 0 (by omega),
    embed1_getLsbD_lt9 a 1 (by omega), embed1_getLsbD_lt9 b 1 (by omega),
    embed1_getLsbD_lt9 a 2 (by omega), embed1_getLsbD_lt9 b 2 (by omega),
    embed1_getLsbD_lt9 a 3 (by omega), embed1_getLsbD_lt9 b 3 (by omega),
    embed1_getLsbD_lt9 a 4 (by omega), embed1_getLsbD_lt9 b 4 (by omega),
    embed1_getLsbD_lt9 a 5 (by omega), embed1_getLsbD_lt9 b 5 (by omega),
    embed1_getLsbD_lt9 a 6 (by omega), embed1_getLsbD_lt9 b 6 (by omega),
    embed1_getLsbD_lt9 a 7 (by omega), embed1_getLsbD_lt9 b 7 (by omega),
    embed1_getLsbD_lt9 a 8 (by omega), embed1_getLsbD_lt9 b 8 (by omega),
    embed1_getLsbD_9 a, embed1_getLsbD_9 b]
  simp

private theorem hammingDist10_embed0_embed1_same (y : BitVec 9) :
    hammingDist10 (embed0 y) (embed1 y) = 1 := by
  simp only [hammingDist10, hammingWeight10, BitVec.getLsbD_xor,
    embed0_getLsbD_lt9 y 0 (by omega), embed1_getLsbD_lt9 y 0 (by omega),
    embed0_getLsbD_lt9 y 1 (by omega), embed1_getLsbD_lt9 y 1 (by omega),
    embed0_getLsbD_lt9 y 2 (by omega), embed1_getLsbD_lt9 y 2 (by omega),
    embed0_getLsbD_lt9 y 3 (by omega), embed1_getLsbD_lt9 y 3 (by omega),
    embed0_getLsbD_lt9 y 4 (by omega), embed1_getLsbD_lt9 y 4 (by omega),
    embed0_getLsbD_lt9 y 5 (by omega), embed1_getLsbD_lt9 y 5 (by omega),
    embed0_getLsbD_lt9 y 6 (by omega), embed1_getLsbD_lt9 y 6 (by omega),
    embed0_getLsbD_lt9 y 7 (by omega), embed1_getLsbD_lt9 y 7 (by omega),
    embed0_getLsbD_lt9 y 8 (by omega), embed1_getLsbD_lt9 y 8 (by omega),
    embed0_getLsbD_9 y, embed1_getLsbD_9 y]
  simp

private theorem hammingDist10_self (x : BitVec 10) : hammingDist10 x x = 0 := by
  simp only [hammingDist10, BitVec.xor_self]
  exact hammingWeight10_zero

private theorem hammingDist10_comm (x y : BitVec 10) : hammingDist10 x y = hammingDist10 y x := by
  simp only [hammingDist10, BitVec.xor_comm]

private theorem bitvec10_decomp (x : BitVec 10) :
    ∃ y : BitVec 9, x = embed0 y ∨ x = embed1 y := by
  by_cases hlt : x.toNat < 512
  · refine ⟨BitVec.ofNat 9 x.toNat, Or.inl ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [embed0_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · refine ⟨BitVec.ofNat 9 (x.toNat - 512), Or.inr ?_⟩
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    rw [embed1_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem nodup_append {α : Type} (l₁ l₂ : List α)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hdisj : ∀ a ∈ l₁, a ∉ l₂) : (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h2
  | cons a rest ih =>
      rw [List.nodup_cons] at h1
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih h1.2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      rw [List.mem_append] at hmem
      rcases hmem with hrest | hl2
      · exact h1.1 hrest
      · exact hdisj a (List.mem_cons_self ..) hl2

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
  let C := S.map embed0 ++ S.map embed1
  refine ⟨C, ?_, ?_, ?_⟩
  · simp only [C, List.length_append, List.length_map]
    omega
  · refine nodup_append (S.map embed0) (S.map embed1)
      (nodup_map_inj embed0 embed0_inj S hnd)
      (nodup_map_inj embed1 embed1_inj S hnd) ?_
    intro a ha hb
    rw [List.mem_map] at ha hb
    rcases ha with ⟨s₁, _, rfl⟩
    rcases hb with ⟨s₂, _, heq⟩
    exact embed0_ne_embed1 s₁ s₂ heq.symm
  · intro x
    rcases bitvec10_decomp x with ⟨y, rfl | rfl⟩
    · by_cases hy : y ∈ S
      · have h1 : embed0 y ∈ C.filter (fun c => decide (hammingDist10 (embed0 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_left _ (List.mem_map_of_mem hy), ?_⟩
          rw [hammingDist10_self]; omega
        have h2 : embed1 y ∈ C.filter (fun c => decide (hammingDist10 (embed0 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_right _ (List.mem_map_of_mem hy), ?_⟩
          rw [hammingDist10_embed0_embed1_same]; exact Nat.le_refl 1
        exact length_ge_two_of_two_mem _ (embed0 y) (embed1 y) h1 h2 (embed0_ne_embed1 y y)
      · have hlen := hdom y hy
        have hfnd := nodup_filter (fun s => decide (hammingDist9 y s = 1)) S hnd
        rcases exists_two_of_nodup_len_ge_two _ hfnd hlen with ⟨s₁, s₂, hm₁, hm₂, hne⟩
        rw [List.mem_filter, decide_eq_true_eq] at hm₁ hm₂
        have h1 : embed0 s₁ ∈ C.filter (fun c => decide (hammingDist10 (embed0 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_left _ (List.mem_map_of_mem hm₁.1), ?_⟩
          rw [hammingDist10_embed0_embed0, hm₁.2]; exact Nat.le_refl 1
        have h2 : embed0 s₂ ∈ C.filter (fun c => decide (hammingDist10 (embed0 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_left _ (List.mem_map_of_mem hm₂.1), ?_⟩
          rw [hammingDist10_embed0_embed0, hm₂.2]; exact Nat.le_refl 1
        have hne' : embed0 s₁ ≠ embed0 s₂ := fun heq => hne (embed0_inj s₁ s₂ heq)
        exact length_ge_two_of_two_mem _ (embed0 s₁) (embed0 s₂) h1 h2 hne'
    · by_cases hy : y ∈ S
      · have h1 : embed0 y ∈ C.filter (fun c => decide (hammingDist10 (embed1 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_left _ (List.mem_map_of_mem hy), ?_⟩
          rw [hammingDist10_comm, hammingDist10_embed0_embed1_same]; exact Nat.le_refl 1
        have h2 : embed1 y ∈ C.filter (fun c => decide (hammingDist10 (embed1 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_right _ (List.mem_map_of_mem hy), ?_⟩
          rw [hammingDist10_self]; omega
        exact length_ge_two_of_two_mem _ (embed0 y) (embed1 y) h1 h2 (embed0_ne_embed1 y y)
      · have hlen := hdom y hy
        have hfnd := nodup_filter (fun s => decide (hammingDist9 y s = 1)) S hnd
        rcases exists_two_of_nodup_len_ge_two _ hfnd hlen with ⟨s₁, s₂, hm₁, hm₂, hne⟩
        rw [List.mem_filter, decide_eq_true_eq] at hm₁ hm₂
        have h1 : embed1 s₁ ∈ C.filter (fun c => decide (hammingDist10 (embed1 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_right _ (List.mem_map_of_mem hm₁.1), ?_⟩
          rw [hammingDist10_embed1_embed1, hm₁.2]; exact Nat.le_refl 1
        have h2 : embed1 s₂ ∈ C.filter (fun c => decide (hammingDist10 (embed1 y) c ≤ 1)) := by
          rw [List.mem_filter, decide_eq_true_eq]
          refine ⟨List.mem_append_right _ (List.mem_map_of_mem hm₂.1), ?_⟩
          rw [hammingDist10_embed1_embed1, hm₂.2]; exact Nat.le_refl 1
        have hne' : embed1 s₁ ≠ embed1 s₂ := fun heq => hne (embed1_inj s₁ s₂ heq)
        exact length_ge_two_of_two_mem _ (embed1 s₁) (embed1 s₂) h1 h2 hne'

end TwofoldCovering10

end
