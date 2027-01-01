/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step7.Bridge
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.ParkingComplex.Step2.CoxGeom

@[expose] public section

/-!
# The longest element of a finite parabolic subgroup

HAND PROOF. Let `W_K` be finite. It has an element `x` of greatest length, and each `s ∈ K` is a right descent of `x`; an element with this property
is unique, so `x` is the longest element `w_0`. (1) `ℓ(x v) + ℓ(v) = ℓ(x)` for `v ∈ W_K`, by induction on `ℓ(v)`: write `v = v' s` with `ℓ(v') = ℓ(v)
- 1`; each reflection of `W_K` is a right inversion of `x`, and with the rule for the inversions of a product this gives `ℓ(x v) = ℓ(x v') - 1`. (2)
For `v = x` this gives `x² = 1`. (3) The right inversions of `x` are exactly the reflections `w s_i w⁻¹` of `W_K`: each entry of the inversion
sequence of a word in `K` has this form. Their number is the length of `x`. (4) Conjugation with `x` sends `s_i`, `i ∈ K`, to an element of `W_K`
whose length is `1` by (1), so to a simple reflection `s_(i*)` with `i* ∈ K`. The map `*` is an involution, and it keeps the labels, because it keeps
the orders of the products `s_i s_j`. The case where `K` is the set of all nodes gives the statements for the full group.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F7.W0

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Internal: a finite `W_K` has an element of maximal length (no `[Finite W]`). -/
theorem exists_maxLength_of_finite (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    ∃ x ∈ parabolic cs K, ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x := by
  have : Nonempty (parabolic cs K) := ⟨1⟩
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y : parabolic cs K => cs.length (y : W))
  exact ⟨x, x.2, fun y hy => hx ⟨y, hy⟩⟩

/-- Internal: an element of maximal length in `W_K` has every `s ∈ K` as a right descent. -/
theorem length_mul_simple_lt_of_maxLength (cs : CoxeterSystem M W) {K : Set B} {x : W}
    (hx : x ∈ parabolic cs K) (hmax : ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x) :
    ∀ s ∈ K, cs.length (x * cs.simple s) < cs.length x := fun s hs =>
  (F2.CoxParabolic.isRightInversion_of_maxLength cs hx hmax (cs.isReflection_simple s)
    (F2.CoxParabolic.simple_mem_parabolic cs hs)).2

/-- Internal: `longest cs K` is any element of maximal length of `W_K`. -/
theorem longest_eq_of_maxLength (cs : CoxeterSystem M W) {K : Set B} {x : W}
    (hx : x ∈ parabolic cs K) (hmax : ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x) :
    longest cs K = x := by
  obtain ⟨h1, h2⟩ := F7.Bridge.longest_spec_of_exists cs K
    ⟨x, hx, length_mul_simple_lt_of_maxLength cs hx hmax⟩
  exact F2.CoxParabolic.eq_of_maxLength_of_forall_isRightDescent cs hx hmax h1 h2

/-- Internal: length additivity `ℓ (x v) + ℓ v = ℓ x` for `x` of maximal length in `W_K` and `v ∈ W_K`, by
induction on `n = ℓ v` along a right descent `i ∈ K` of `v`. -/
theorem length_mul_add_of_maxLength (cs : CoxeterSystem M W) {K : Set B} {x : W}
    (hx : x ∈ parabolic cs K) (hmax : ∀ y ∈ parabolic cs K, cs.length y ≤ cs.length x) (n : ℕ) :
    ∀ v ∈ parabolic cs K, cs.length v = n → cs.length (x * v) + cs.length v = cs.length x := by
  induction n with
  | zero =>
    intro v _ hn
    rw [cs.length_eq_zero_iff] at hn
    subst hn
    simp
  | succ n ih =>
    intro v hv hn
    have hv1 : v ≠ 1 := by
      rintro rfl
      simp at hn
    obtain ⟨i, hiK, hdesc⟩ :=
      F2.CoxParabolic.exists_rightDescent_mem_of_mem_parabolic_of_ne_one cs hv hv1
    have hsi : cs.simple i ∈ parabolic cs K := F2.CoxParabolic.simple_mem_parabolic cs hiK
    have hdesc' : cs.length (v * cs.simple i) + 1 = cs.length v := (cs.isRightDescent_iff).mp hdesc
    have hv'K : v * cs.simple i ∈ parabolic cs K := mul_mem hv hsi
    have hlen' : cs.length (v * cs.simple i) = n := by omega
    have ih' := ih (v * cs.simple i) hv'K hlen'
    have hback : v * cs.simple i * cs.simple i = v := by
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    have hconj : cs.IsRightInversion x
        (v * cs.simple i * cs.simple i * (v * cs.simple i)⁻¹) :=
      F2.CoxParabolic.isRightInversion_of_maxLength cs hx hmax
        ((cs.isReflection_simple i).conj (v * cs.simple i))
        (mul_mem (mul_mem hv'K hsi) (inv_mem hv'K))
    have hnot : ¬ cs.IsRightInversion (v * cs.simple i) (cs.simple i) := by
      rw [cs.isRightInversion_simple_iff_isRightDescent, cs.isRightDescent_iff, hback]
      omega
    have hinv : cs.IsRightInversion (x * (v * cs.simple i)) (cs.simple i) :=
      (F2.CoxParabolic.isRightInversion_mul_iff_not cs x (v * cs.simple i) (cs.simple i) hconj).mpr hnot
    have h2 : cs.length (x * (v * cs.simple i) * cs.simple i) + 1 = cs.length (x * (v * cs.simple i)) :=
      (cs.isRightDescent_iff).mp ((cs.isRightInversion_simple_iff_isRightDescent _ _).mp hinv)
    have hxv : x * (v * cs.simple i) * cs.simple i = x * v := by
      rw [mul_assoc, hback]
    rw [hxv] at h2
    omega

/-- Internal: every entry of the right inversion sequence of a `K`-word is a `W_K`-conjugate of some `s_i`,
`i ∈ K` (the entry for the letter `i` is `(π ω')⁻¹ s_i (π ω')` with `ω'` the remaining suffix). -/
theorem exists_conj_of_mem_rightInvSeq (cs : CoxeterSystem M W) {K : Set B} (ω : List B)
    (hω : ∀ i ∈ ω, i ∈ K) {t : W} (ht : t ∈ cs.rightInvSeq ω) :
    ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹ := by
  induction ω with
  | nil => simp at ht
  | cons i ω ih =>
    have hω' : ∀ j ∈ ω, j ∈ K := fun j hj => hω j (List.mem_cons_of_mem i hj)
    have hi : i ∈ K := hω i (by simp)
    simp only [CoxeterSystem.rightInvSeq, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨(cs.wordProd ω)⁻¹, inv_mem (F2.CoxParabolic.wordProd_mem_parabolic cs hω'), i, hi,
        by rw [inv_inv]⟩
    · exact ih hω' ht

/-- Internal: the right inversions of `w₀(K)` are exactly the `W_K`-conjugates of the `s_i`, `i ∈ K`. -/
theorem isRightInversion_longest_iff (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) (t : W) :
    cs.IsRightInversion (longest cs K) t ↔ ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹ := by
  obtain ⟨x, hx, hmax⟩ := exists_maxLength_of_finite cs K hK
  rw [longest_eq_of_maxLength cs hx hmax]
  constructor
  · intro ht
    obtain ⟨ω, hred, hωK, hω⟩ := F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hx
    rw [← hω, ← F2.CoxParabolic.mem_rightInvSeq_iff_isRightInversion cs hred] at ht
    exact exists_conj_of_mem_rightInvSeq cs ω hωK ht
  · rintro ⟨w, hw, i, hi, rfl⟩
    exact F2.CoxParabolic.isRightInversion_of_maxLength cs hx hmax ((cs.isReflection_simple i).conj w)
      (mul_mem (mul_mem hw (F2.CoxParabolic.simple_mem_parabolic cs hi)) (inv_mem hw))

theorem longest_spec' (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K)) :
    LongestFacts cs K := by
  obtain ⟨x, hx, hmax⟩ := exists_maxLength_of_finite cs K hK
  have hlx : longest cs K = x := longest_eq_of_maxLength cs hx hmax
  have hadd : ∀ v ∈ parabolic cs K, cs.length (x * v) + cs.length v = cs.length x :=
    fun v hv => length_mul_add_of_maxLength cs hx hmax _ v hv rfl
  have hsq : x * x = 1 := by
    have h := hadd x hx
    have h0 : cs.length (x * x) = 0 := by omega
    exact cs.length_eq_zero_iff.mp h0
  have hcount : cs.length x =
      Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} := by
    classical
    obtain ⟨ω, hred, hωK, hω⟩ := F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hx
    have hmem : ∀ t : W, t ∈ (cs.rightInvSeq ω).toFinset ↔
        ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹ := by
      intro t
      rw [List.mem_toFinset, F2.CoxParabolic.mem_rightInvSeq_iff_isRightInversion cs hred, hω,
        ← isRightInversion_longest_iff cs K hK t, hlx]
    have hcard : Nat.card {t : W // ∃ w ∈ parabolic cs K, ∃ i ∈ K, t = w * cs.simple i * w⁻¹} =
        (cs.rightInvSeq ω).toFinset.card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun t => (hmem t).symm)
    rw [hcard, List.toFinset_card_of_nodup (CoxeterSystem.IsReduced.nodup_rightInvSeq cs hred),
      cs.length_rightInvSeq, ← hω]
    exact hred.eq
  unfold LongestFacts
  rw [hlx]
  refine ⟨hx, length_mul_simple_lt_of_maxLength cs hx hmax, hadd, hcount, hsq, hmax, ?_⟩
  intro v hv hlv
  have h := hadd v hv
  have h0 : cs.length (x * v) = 0 := by omega
  have hxv : x * v = 1 := cs.length_eq_zero_iff.mp h0
  calc v = x⁻¹ := eq_inv_of_mul_eq_one_right hxv
    _ = x := inv_eq_of_mul_eq_one_right hsq

theorem opp_spec' (cs : CoxeterSystem M W) (K : Set B) (hK : Finite (parabolic cs K))
    (hL : LongestFacts cs K) : OppFacts cs K := by
  obtain ⟨hmem, -, hadd, -, hsq, -, -⟩ := hL
  have hinv : (longest cs K)⁻¹ = longest cs K := inv_eq_of_mul_eq_one_right hsq
  have hconj : ∀ i ∈ K, ∃ j, longest cs K * cs.simple i * longest cs K = cs.simple j := by
    intro i hi
    have hsi : cs.simple i ∈ parabolic cs K := F2.CoxParabolic.simple_mem_parabolic cs hi
    have h1 := hadd (cs.simple i) hsi
    rw [cs.length_simple] at h1
    have h2 := hadd _ (mul_mem hsi hmem)
    have h3 : cs.length (cs.simple i * longest cs K) = cs.length (longest cs K * cs.simple i) := by
      rw [← cs.length_inv, mul_inv_rev, hinv, cs.inv_simple]
    rw [h3, ← mul_assoc] at h2
    have h4 : cs.length (longest cs K * cs.simple i * longest cs K) = 1 := by omega
    exact cs.length_eq_one_iff.mp h4
  have hopp : ∀ i ∈ K, longest cs K * cs.simple i * longest cs K = cs.simple (opp cs K i) :=
    fun i hi => F7.Bridge.opp_spec_of_exists cs K i (hconj i hi)
  have hoppK : ∀ i ∈ K, opp cs K i ∈ K := by
    intro i hi
    have h : cs.simple (opp cs K i) ∈ parabolic cs K := by
      rw [← hopp i hi]
      exact mul_mem (mul_mem hmem (F2.CoxParabolic.simple_mem_parabolic cs hi)) hmem
    exact (F2.CoxParabolic.simple_mem_parabolic_iff cs (F2.CoxGeom.simple_injective cs)).mp h
  refine ⟨fun i hi => ⟨hoppK i hi, hopp i hi⟩, ?_, ?_⟩
  · intro i hi
    apply F2.CoxGeom.simple_injective cs
    rw [← hopp _ (hoppK i hi), ← hopp i hi]
    calc longest cs K * (longest cs K * cs.simple i * longest cs K) * longest cs K
        = (longest cs K * longest cs K) * cs.simple i * (longest cs K * longest cs K) := by
          simp only [mul_assoc]
      _ = cs.simple i := by rw [hsq, one_mul, mul_one]
  · intro i hi j hj
    rw [← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs (opp cs K i) (opp cs K j),
      ← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j, ← hopp i hi, ← hopp j hj]
    have hc : longest cs K * cs.simple i * longest cs K * (longest cs K * cs.simple j * longest cs K) =
        MulAut.conj (longest cs K) (cs.simple i * cs.simple j) := by
      rw [MulAut.conj_apply, hinv]
      calc longest cs K * cs.simple i * longest cs K * (longest cs K * cs.simple j * longest cs K)
          = longest cs K * cs.simple i * (longest cs K * longest cs K) * cs.simple j * longest cs K := by
            simp only [mul_assoc]
        _ = longest cs K * (cs.simple i * cs.simple j) * longest cs K := by
            rw [hsq, mul_one]; simp only [mul_assoc]
    rw [hc, MulEquiv.orderOf_eq]

theorem longest_univ_spec' [Finite W] (cs : CoxeterSystem M W) (hL : LongestFacts cs Set.univ) :
    LongestUnivFacts cs := by
  obtain ⟨-, -, hadd, hcount, hsq, hmax, huniq⟩ := hL
  have htop : ∀ v : W, v ∈ parabolic cs Set.univ := fun v => by
    rw [F7.Bridge.parabolic_eq_port, F2.CoxParabolic.parabolic_univ]
    exact Subgroup.mem_top v
  refine ⟨fun v => hadd v (htop v), ?_, hsq, fun v => hmax v (htop v), fun v => huniq v (htop v)⟩
  rw [hcount]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
  constructor
  · rintro ⟨w, -, i, -, rfl⟩
    exact ⟨w, i, rfl⟩
  · rintro ⟨w, i, rfl⟩
    exact ⟨w, htop w, i, Set.mem_univ i, rfl⟩

theorem opp_univ_spec' [Finite W] (cs : CoxeterSystem M W) (hL : LongestFacts cs Set.univ) :
    OppUnivFacts cs := by
  obtain ⟨h1, h2, h3⟩ := opp_spec' cs Set.univ inferInstance hL
  exact ⟨fun i => h2 i (Set.mem_univ i), fun i => (h1 i (Set.mem_univ i)).2,
    fun i j => h3 i (Set.mem_univ i) j (Set.mem_univ j)⟩

end F7.W0
