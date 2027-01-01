/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The proof of `exists_regular_list` is a changed copy of the proof of `exists_isRegular_of_exists_subsingleton_ext` in Mathlib:
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: Nailin Guan.
Source: github.com/leanprover-community/mathlib4, file Mathlib/RingTheory/Depth/Rees.lean, commit 957aaac3eedba59f06dde6e25469a7a0c556097c.
Changed: the members of the sequence are taken from a linear space that generates the ideal.
-/
module

public import Mathlib
public import Library.MilnorBase.Koszul.Duality
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength
public import Library.MilnorTools.OsignInsertDelete
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.RankMapField

@[expose] public section

/-!
# n forms of one degree with 0 as the only common zero are a regular sequence

HAND PROOF. (1) `exists_regular_mem`: let `V` be a linear space of ring elements and `M` a finite module over a noetherian ring. If no element of `V` is regular
on `M`, then `V` is covered by the finitely many associated primes of `M`. Over an infinite field `V` lies in one of them, and so does the ideal of `V`.

(2) `exists_regular_list`: if the Ext groups in degrees `< n` vanish, there is a regular sequence of length `n` with all elements in `V`. This is Rees's
theorem, by induction on the length: take an element from (1) and divide by it.

(3) `isReg_of_zero`: let `θ_1, …, θ_n` have the only common zero 0. By the Nullstellensatz the ideals of the `θ_i` and of the variables have the same radical.
The variables are a regular sequence of length `n`, so the Ext groups of (2) vanish. So there is a regular sequence `f` of length `n` in the span of the `θ_i`.
The `f_i` are linearly independent, else one `f_i` is in the ideal of the earlier ones and regularity would put 1 in the ideal. So the `f_i` have the same span,
and give the same ideal, as the `θ_i`. For forms of positive degree regularity depends on the ideal only (`reg_change`). `isReg_iff` compares the two
definitions of a regular sequence.

(4) `order_eq`: two Coxeter elements have the same order `h`, because `2 ∑ d_j = n (h + 2)` for each of them.

FIDELITY. Support file: it states no printed result of a paper.
-/

section

open CategoryTheory Abelian RingTheory.Sequence MvPolynomial FCKOSZ

open scoped Pointwise

namespace VI97

section Gen

variable {k R : Type} [Field k] [Infinite k] [CommRing R] [Algebra k R] [IsNoetherianRing R]

/-- if the ideal of a linear space `V` holds a non zero divisor on `M`, then `V` holds one -/
theorem exists_regular_mem (V : Submodule k R) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] {r : R}
    (hr : r ∈ Ideal.span (V : Set R)) (h : IsSMulRegular M r) : ∃ v ∈ V, IsSMulRegular M v := by
  by_contra hcon
  push Not at hcon
  have hfin : (associatedPrimes R M).Finite := associatedPrimes.finite R M
  have hF : Finite (associatedPrimes R M) := hfin
  let p : associatedPrimes R M → Subspace k V := fun P => (P.1.restrictScalars k).comap V.subtype
  have hc : ⋃ P, (p P : Set V) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro v
    have h1 : (v : R) ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]; exact hcon v v.2
    simp only [Set.mem_iUnion] at h1 ⊢
    obtain ⟨P, hP, hv⟩ := h1
    exact ⟨⟨P, hP⟩, hv⟩
  obtain ⟨P, hP⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hc
  have h2 : Ideal.span (V : Set R) ≤ P.1 := by
    rw [Ideal.span_le]
    intro v hv
    have h3 : (⟨v, hv⟩ : V) ∈ p P := by rw [hP]; trivial
    exact h3
  have h4 : r ∈ ⋃ P ∈ associatedPrimes R M, (P : Set R) := by
    simp only [Set.mem_iUnion]; exact ⟨P.1, P.2, h2 hr⟩
  rw [biUnion_associatedPrimes_eq_compl_regular] at h4
  exact h4 h

theorem quot_ne_top {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {I : Ideal R} {x : R} (hx : x ∈ I) (h : I • (⊤ : Submodule R M) ≠ ⊤) :
    I • (⊤ : Submodule R (QuotSMulTop x M)) ≠ ⊤ := by
  intro h1
  apply h
  rw [eq_top_iff]
  intro y _
  have h2 : Submodule.mkQ (x • (⊤ : Submodule R M)) y ∈ I • (⊤ : Submodule R (QuotSMulTop x M)) := by rw [h1]; trivial
  have h3 : (I • (⊤ : Submodule R M)).map (Submodule.mkQ (x • (⊤ : Submodule R M))) = I • (⊤ : Submodule R (QuotSMulTop x M)) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [← h3] at h2
  obtain ⟨z, hz, h4⟩ := h2
  have h5 : z - y ∈ x • (⊤ : Submodule R M) := (Submodule.Quotient.eq _).mp h4
  have h6 : x • (⊤ : Submodule R M) ≤ I • (⊤ : Submodule R M) := by
    rintro _ ⟨t, -, rfl⟩; exact Submodule.smul_mem_smul hx trivial
  have h7 := Submodule.sub_mem _ hz (h6 h5)
  rwa [sub_sub_cancel] at h7

/-- the theorem of Rees with the members of the sequence in a linear space `V` that generates the ideal -/
theorem exists_regular_list (V : Submodule k R) (I : Ideal R) (hI : I = Ideal.span (V : Set R)) (n : ℕ) (M : ModuleCat.{0} R) [Module.Finite R M]
    (smul_lt : I • (⊤ : Submodule R M) < ⊤) (N : ModuleCat.{0} R) [Module.Finite R N]
    (h_supp : Module.support R N = PrimeSpectrum.zeroLocus I) (h_ext : ∀ i < n, Subsingleton (Ext N M i)) :
    ∃ rs : List R, rs.length = n ∧ (∀ r ∈ rs, r ∈ V) ∧ IsRegular M rs := by
  induction n generalizing M with
  | zero =>
    have : Nontrivial M := (Submodule.nontrivial_iff R).mp (nontrivial_of_lt _ _ smul_lt)
    use []
    simp [isRegular_iff]
  | succ n ih =>
    have h_supp' := h_supp
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_eq_iff] at h_supp'
    have : Subsingleton (N ⟶ M) := Ext.addEquiv₀.subsingleton_congr.mp (h_ext 0 n.zero_lt_succ)
    have : Subsingleton (N →ₗ[R] M) := ModuleCat.homAddEquiv.symm.subsingleton
    obtain ⟨y, mem_ann, hy⟩ := IsSMulRegular.subsingleton_linearMap_iff.mp this
    obtain ⟨m, hm⟩ := le_of_le_of_eq Ideal.le_radical h_supp' mem_ann
    obtain ⟨x, hxV, hx⟩ := exists_regular_mem V M (hI ▸ hm) (hy.pow m)
    have hxI : x ∈ I := hI ▸ Ideal.subset_span hxV
    have h_ext' : ∀ i < n, Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) := by
      intro i hi
      have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext i (by omega))
      have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h_ext (i + 1) (by omega))
      exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
        ((Ext.covariant_sequence_exact₃' N hx.smulShortComplex_shortExact) i (i + 1) rfl)
        (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
    obtain ⟨rs, len, mem, reg⟩ := ih (ModuleCat.of R (QuotSMulTop x M))
      (quot_ne_top hxI smul_lt.ne).lt_top h_ext'
    refine ⟨x :: rs, by simp [len], ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hxV
      · exact mem r hr
    · exact (isRegular_cons_iff M x rs).mpr ⟨hx, reg⟩

end Gen

theorem ex_ofFn {α : Type} (rs : List α) {n : ℕ} (h : rs.length = n) : ∃ f : Fin n → α, List.ofFn f = rs := by
  subst h; exact ⟨rs.get, List.ofFn_get rs⟩

section Conv

variable {n : ℕ} {V k : Type} [Field k]

theorem ofList_take (f : Fin n → MvPolynomial V k) (i : ℕ) : Ideal.ofList ((List.ofFn f).take i) = Jc f i := by
  unfold Ideal.ofList Jc
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, List.mem_take_iff_getElem, List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, by omega⟩, by simp only; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.1, by have := j.2; omega, rfl⟩

theorem smulReg_iff {R : Type} [CommRing R] (J : Ideal R) (r : R) : IsSMulRegular (R ⧸ (J • ⊤ : Submodule R R)) r ↔ ∀ x, r * x ∈ J → x ∈ J := by
  have e : (J • ⊤ : Submodule R R) = J := by rw [smul_eq_mul, Ideal.mul_top]
  rw [e]
  constructor
  · intro h x hx
    have h1 : r • (Submodule.Quotient.mk x : R ⧸ J) = r • (Submodule.Quotient.mk 0 : R ⧸ J) := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_zero, Submodule.Quotient.mk_zero, Submodule.Quotient.mk_eq_zero]; exact hx
    have h2 := h h1
    rwa [Submodule.Quotient.mk_zero, Submodule.Quotient.mk_eq_zero] at h2
  · intro h a b hab
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    change r • _ = r • _ at hab
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hab
    rw [Submodule.Quotient.eq]
    apply h
    rw [mul_sub]; exact hab

/-- the regular sequences of the library `FCKOSZ` are the weakly regular sequences of Mathlib -/
theorem isReg_iff (f : Fin n → MvPolynomial V k) : IsReg f ↔ IsWeaklyRegular (MvPolynomial V k) (List.ofFn f) := by
  have key : ∀ (i : ℕ) (hi : i < (List.ofFn f).length), IsSMulRegular (MvPolynomial V k ⧸ (Ideal.ofList ((List.ofFn f).take i) • ⊤ : Submodule (MvPolynomial V k) (MvPolynomial V k))) (List.ofFn f)[i] ↔
      ∀ x, f ⟨i, by simpa using hi⟩ * x ∈ Jc f i → x ∈ Jc f i := by
    intro i hi
    rw [smulReg_iff, ofList_take, List.getElem_ofFn]
  rw [isWeaklyRegular_iff]
  exact ⟨fun h i hi => (key i hi).mpr (h ⟨i, by simpa using hi⟩), fun h i => (key i.1 (by simp)).mp (h i.1 (by simp))⟩

end Conv

variable {n D : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ}

theorem eval_zero_of_hom (hD : 1 ≤ D) {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous D) : eval 0 f = 0 := by
  rw [MvPolynomial.eval_zero, constantCoeff_eq]
  exact hf.coeff_eq_zero (d := 0) (by simp; omega)

/-- **THEOREM (bridge 1).** `n` forms of degree `D ≥ 1` in `n` variables over `ℂ` whose only common zero is `0` are a regular sequence. -/
theorem isReg_of_zero (hD : 1 ≤ D) (hθ : ∀ i, (θ i).IsHomogeneous D) (h0 : ∀ x : Fin n → ℂ, (∀ i, eval x (θ i) = 0) → x = 0) : IsReg θ := by
  set I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range θ) with hI
  set m : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range X) with hm
  have zI : zeroLocus ℂ I = {0} := by
    ext x
    rw [hI, zeroLocus_span, Set.mem_singleton_iff]
    constructor
    · intro h; exact h0 x fun i => by simpa [aeval_eq_eval] using h _ ⟨i, rfl⟩
    · rintro rfl _ ⟨i, rfl⟩; simpa [aeval_eq_eval] using eval_zero_of_hom hD (hθ i)
  have zm : zeroLocus ℂ m = {0} := by
    ext x
    rw [hm, zeroLocus_span, Set.mem_singleton_iff]
    constructor
    · intro h; funext i; simpa using h _ ⟨i, rfl⟩
    · rintro rfl _ ⟨i, rfl⟩; simp
  have hrad : I.radical = m.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) m, zI, zm]
  have hmtop : m ≠ ⊤ := by
    intro h
    have h1 : zeroLocus ℂ m = ∅ := by rw [h]; ext x; simp
    rw [zm] at h1; exact Set.singleton_ne_empty _ h1
  have hItop : I ≠ ⊤ := by
    intro h; rw [h, Ideal.radical_top, eq_comm, Ideal.radical_eq_top] at hrad; exact hmtop hrad
  have hs : PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin n) ℂ)) = PrimeSpectrum.zeroLocus (m : Set (MvPolynomial (Fin n) ℂ)) :=
    PrimeSpectrum.zeroLocus_eq_iff.mpr hrad
  let N : ModuleCat.{0} (MvPolynomial (Fin n) ℂ) := ModuleCat.of _ (MvPolynomial (Fin n) ℂ ⧸ I)
  let M : ModuleCat.{0} (MvPolynomial (Fin n) ℂ) := ModuleCat.of _ (MvPolynomial (Fin n) ℂ)
  have hN : Module.support (MvPolynomial (Fin n) ℂ) N = PrimeSpectrum.zeroLocus I := by
    rw [Module.support_eq_zeroLocus]
    change PrimeSpectrum.zeroLocus ((Module.annihilator (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) : Ideal (MvPolynomial (Fin n) ℂ)) : Set (MvPolynomial (Fin n) ℂ)) = _
    rw [Ideal.annihilator_quotient]
  have lt : ∀ J : Ideal (MvPolynomial (Fin n) ℂ), J ≠ ⊤ → J • (⊤ : Submodule (MvPolynomial (Fin n) ℂ) M) < ⊤ := by
    intro J hJ
    have : J • (⊤ : Submodule (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ)) = J := by rw [smul_eq_mul, Ideal.mul_top]
    exact lt_top_iff_ne_top.mpr (this.trans_ne hJ)
  have regX : IsRegular M (List.ofFn (X : Fin n → MvPolynomial (Fin n) ℂ)) := by
    refine ⟨(isReg_iff _).mp reg_X, fun h => ?_⟩
    have h1 : Ideal.ofList (List.ofFn (X : Fin n → MvPolynomial (Fin n) ℂ)) = m := by
      unfold Ideal.ofList; rw [hm]; congr 1; ext g; simp [List.mem_ofFn]
    rw [h1] at h
    exact (lt m hmtop).ne h.symm
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular m N (hN.trans hs).le M (lt m hmtop) (List.ofFn X)
    (fun r hr => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact Ideal.subset_span ⟨i, rfl⟩) regX
  rw [List.length_ofFn] at hext
  let V : Submodule ℂ (MvPolynomial (Fin n) ℂ) := Submodule.span ℂ (Set.range θ)
  have hVI : I = Ideal.span (V : Set (MvPolynomial (Fin n) ℂ)) := by
    refine le_antisymm (Ideal.span_mono Submodule.subset_span) (Ideal.span_le.mpr ?_)
    have : V ≤ I.restrictScalars ℂ := Submodule.span_le.mpr Ideal.subset_span
    exact this
  obtain ⟨rs, hlen, hmem, hreg⟩ := exists_regular_list V I hVI n M (lt I hItop) N hN hext
  obtain ⟨f, hf⟩ := ex_ofFn rs hlen
  have fV : ∀ i, f i ∈ V := fun i => hmem _ (hf ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  have freg : IsReg f := (isReg_iff f).mpr (hf ▸ hreg.toIsWeaklyRegular)
  have fhom : ∀ i, (f i).IsHomogeneous D := fun i => by
    have : V ≤ homogeneousSubmodule (Fin n) ℂ D := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hθ j)
    exact this (fV i)
  have JI : ∀ i, Jc f i ≤ I := fun i => Ideal.span_le.mpr (by rintro _ ⟨j, -, rfl⟩; rw [hVI]; exact Ideal.subset_span (fV j))
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hcon
    push Not at hcon
    obtain ⟨i0, hi0⟩ := hcon
    let S := Finset.univ.filter fun i => c i ≠ 0
    have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
    set i := S.max' hS with hi
    have hci : c i ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    have h1 : f i ∈ Jc f i.val := by
      have h2 : c i • f i = -∑ j ∈ Finset.univ.erase i, c j • f j := by
        rw [eq_neg_iff_add_eq_zero]; exact (Finset.add_sum_erase Finset.univ (fun j => c j • f j) (Finset.mem_univ i)).trans hc
      have h3 : c i • f i ∈ Jc f i.val := by
        rw [h2]
        refine (Jc f i.val).neg_mem (Ideal.sum_mem _ fun j hj => ?_)
        by_cases hcj : c j = 0
        · rw [hcj, zero_smul]; exact Ideal.zero_mem _
        · have h4 : j ≤ i := S.le_max' j (by simp [S, hcj])
          have h5 : j < i := lt_of_le_of_ne h4 (Finset.ne_of_mem_erase hj)
          rw [smul_eq_C_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, h5, rfl⟩)
      have h6 : f i = C (c i)⁻¹ * (c i • f i) := by rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hci, C_1, one_mul]
      rw [h6]; exact Ideal.mul_mem_left _ _ h3
    have h7 := freg i 1 (by rw [mul_one]; exact h1)
    exact hItop ((Ideal.eq_top_iff_one _).mpr (JI _ h7))
  have hfd : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range θ)
  have hspan : Submodule.span ℂ (Set.range f) = V := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact fV i)) ?_
    rw [finrank_span_eq_card hli]
    exact finrank_range_le_card θ
  have hJ : Jc f n = Jc θ n := by
    rw [Jc_range, Jc_range]
    refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
    · rw [← Jc_range]; exact JI _
    · rintro _ ⟨i, rfl⟩
      have h1 : θ i ∈ Submodule.span ℂ (Set.range f) := by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩
      have h2 : Submodule.span ℂ (Set.range f) ≤ (Ideal.span (Set.range f)).restrictScalars ℂ := Submodule.span_le.mpr Ideal.subset_span
      exact h2 h1
  exact reg_change hD fhom hθ hJ freg

end VI97

end

section

namespace VI97

open MvPolynomial Matrix FCKOSZ F16 F18 NCCount

open scoped RealInnerProductSpace

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- all Coxeter elements of `W` have one order `h`: `2 ∑ d_j = n (h + 2)` for the degrees `d_j` of `W` -/
theorem order_eq {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (hW : IsFinIrrRefl W) {c c' : W} (hc : IsCoxeterElt W c) (hc' : IsCoxeterElt W c') :
    orderOf c = orderOf c' := by
  obtain ⟨p, d, hp⟩ := NCL.chevalleyThm n W hW
  have h1 := (NCL.coxeterThm n W c p d hW hc hp).2.1
  have h2 := (NCL.coxeterThm n W c' p d hW hc' hp).2.1
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd hW.nontriv (not_nontrivial_iff_subsingleton.mpr inferInstance)
    · exact h
  have h3 := Nat.eq_of_mul_eq_mul_left hn (h1.symm.trans h2)
  omega

end VI97

end
