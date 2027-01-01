/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FlatHomeo
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.FlipBEx
public import Library.MilnorTools.StcEq
public import Library.MilnorTools.FixIff

@[expose] public section

/-!
# The flat charts at a point that is not on a mirror

HAND PROOF. A point `z` of `V × V` has a pair of facets `(A, A')`, linked with each other, such that the two halves of `z` have coordinates `≥ 0` in `A` and in `A'`. The sets of the points with a given `A` (or a given `A'`) are the stars that the statement names.
(1) `flat4`. If `z₀` is not on a mirror, no coordinate of `z₀` vanishes in both halves: a vertex where both vanish gives a mirror through `z₀`. For such a point, each `A` whose star contains `z₀` is linked with each such `A'` (`PM.all_lk`). Fix one `As`, with a facet `Bs` linked to it, and put `T_A = G(As, Bs) H(Bs, A)`, a product of transition matrices. The product
of the matrices `T` in the two orders is the identity (`PM.T_inv`). The coordinates of `A`, multiplied by `T_A`, are the coordinates of `As` at each point near `z₀` in the star of `A` (`PM.glue`). So the coordinates of `As` extend to one map `e` near `z₀`, and `e` is a homeomorphism onto an open set (`PM.flat_homeo`); it is unique near `z₀` (`PM.flat_uniq`).
(2) `off_int`. If the first half of `z` has only positive coordinates on a facet and `z` is on the mirror of a reflection `w`, then `w` fixes each vertex of the facet; but no reflection does this (`rf_nf`).
(3) `off_ex`. The sum of the vectors of a facet has all its coordinates equal to `1`, so by (2) it is on no mirror.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.ambiguousOpen false

namespace K1

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flat4 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Prf4

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem flat4 {z₀ : V × V} (hz : ¬ OnMir cs z₀) : FLAT4 cs χ st m z₀ := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  have h3 := flat3 hM χ hm2 hst
  have hO : (MP hM χ hm2 hst).Off z₀ := fun A A' h => ⟨fun a ha h0 hi => hz ((h3.2.2.2.2.1 z₀).2 ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩, a, ha, h0, by rw [QU_im hM χ hm2 hst]; exact hi⟩),
    fun b hb h0 hi => hz ((h3.2.2.2.2.2 z₀).2 ⟨A', by rw [Std_eq hM χ hm2 hst]; exact ⟨A, (PM.At_dual _).2 h⟩, b, hb, h0, by rw [QL_re hM χ hm2 hst]; exact hi⟩)⟩
  have all : ∀ A A', z₀ ∈ Stc χ st m A → z₀ ∈ Std χ st m A' → (MP hM χ hm2 hst).At z₀ A A' := fun A A' h h' => by
    rw [Stc_eq hM χ hm2 hst] at h; rw [Std_eq hM χ hm2 hst] at h'
    obtain ⟨A1, h⟩ := h
    obtain ⟨A2, h'⟩ := h'
    exact PM.all_lk hO h ((PM.At_dual _).1 h')
  refine ⟨fun A A' h h' => ⟨(all A A' h h').1, (tau_iff hM χ hm2 hst (all A A' h h').1 z₀).2 (all A A' h h')⟩, fun As hAs => ?_⟩
  obtain ⟨Bs, hs⟩ : ∃ Bs, (MP hM χ hm2 hst).At z₀ As Bs := by rw [Stc_eq hM χ hm2 hst] at hAs; exact hAs
  have hBs : z₀ ∈ Std χ st m Bs := by rw [Std_eq hM χ hm2 hst]; exact ⟨As, (PM.At_dual _).2 hs⟩
  obtain ⟨e, e1, e2, e3⟩ := PM.flat_homeo hO k1 k2 hs
  have hz0 : ∀ z ∈ e.source, ∀ A, z ∈ Stc χ st m A → z₀ ∈ Stc χ st m A := fun z hz A h => by
    rw [Stc_eq hM χ hm2 hst] at h ⊢
    obtain ⟨A', h⟩ := h
    exact ⟨A', e3 z hz A A' h⟩
  have qa : ∀ (A : Finset Cl) (z : V × V), ∀ a : A, QU χ st m A z a = (MP hM χ hm2 hst).QA A z a := fun A z a => QU_eq hM χ hm2 hst A z a
  have tq : ∀ (A : Finset Cl) (z : V × V), ∀ T : Cl → Cl → ℝ, ∀ a' : As, ∑ a ∈ A, (T a' a : ℂ) * QU χ st m A z a = (MP hM χ hm2 hst).TQ As A (fun a' a => T a' a) z a' := fun A z T a' => by
    unfold PM.TQ
    rw [← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun a _ => by rw [qa]
  refine ⟨fun A a' a => ∑ b' ∈ Bs, gV χ st m (As : Set Cl) a' b' * hV χ st m (Bs : Set Cl) b' a, fun A hA => ⟨fun A' hA' a' ha' b hb => ?_, fun a a' => ∑ b' ∈ Bs, gV χ st m (A : Set Cl) a b' * hV χ st m (Bs : Set Cl) b' a', ?_⟩,
    e, e1, fun z hz => ⟨?_, hz0 z hz⟩, fun z hz h a' => ?_, fun A hA z hz h a' => ?_, fun z z' h a' => ?_, fun z z' h a' => ?_, fun Q' h1 h2 => ?_⟩
  · exact PM.T_eq hO hs (all A A' hA hA') b hb a' ha'
  · have hA' := all A Bs hA hBs
    have u1 := PM.T_inv hO hs hA'
    have u2 := PM.T_inv hO hA' hs
    exact ⟨fun a' h => (u1 a' h a' h).trans (if_pos rfl), fun a' h a'' h' hne => (u1 a' h a'' h').trans (if_neg hne), fun a' h => (u2 a' h a' h).trans (if_pos rfl), fun a' h a'' h' hne => (u2 a' h a'' h').trans (if_neg hne)⟩
  · obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
    exact ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨A', h⟩⟩
  · rw [Stc_eq hM χ hm2 hst] at h
    obtain ⟨A', h⟩ := h
    rw [e2, QU_eq hM χ hm2 hst, PM.QF, PM.QA, ← PM.psi_re' hs.1 h.2.1 a'.2]
  · rw [Stc_eq hM χ hm2 hst] at h
    obtain ⟨A', h⟩ := h
    rw [e2, tq A z (fun a' a => ∑ b' ∈ Bs, gV χ st m (As : Set Cl) a' b' * hV χ st m (Bs : Set Cl) b' a) a']
    exact PM.glue hO hs (e3 z hz A A' h) h a'
  · have h' : (MP hM χ hm2 hst).psi z = (MP hM χ hm2 hst).psi z' := h
    rw [e2, e2]; simp [PM.QF, PM.re, h']
  · have h' : (MP hM χ hm2 hst).phi z = (MP hM χ hm2 hst).phi z' := h
    rw [e2, e2]; simp [PM.QF, PM.im, h']
  · have := PM.flat_uniq hO k1 k2 hs Q' (h1.mono fun z hz h a => (hz (by rw [Stc_eq hM χ hm2 hst]; exact h) a).trans (qa As z a)) fun A hA => by
      obtain ⟨T', hT⟩ := h2 A (by rw [Stc_eq hM χ hm2 hst]; exact hA)
      exact ⟨fun a' a => T' a' a, hT.mono fun z hz h => funext fun a' => (hz (by rw [Stc_eq hM χ hm2 hst]; exact h) a').trans (tq A z T' a')⟩
    exact this.mono fun z hz => hz.trans (e2 z).symm

include hM hst hm2 in
/-- if the support of `ψ(z)` is a facet, `z` is on no mirror -/
theorem off_int {z : V × V} {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (h : ∀ a ∈ A, 0 < psiV χ st m z a) : ¬ OnMir cs z := by
  rintro ⟨w, hw, h1⟩
  have h2 := (fix_iff' hM χ hm2 hst w z).1 ((mir_wL w z).2 h1)
  obtain ⟨x, hx, hx'⟩ := rf_nf hM χ hm2 hst hw hA
  exact hx' (h2 x (Or.inl (h x hx).ne'))

include hM hst hm2 in
theorem off_ex : ∃ z : V × V, ¬ OnMir cs z := by
  classical
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex 0
  have hA : LK χ st m A A := (MP hM χ hm2 hst).self ((MP hM χ hm2 hst).lkF h.1).1
  obtain ⟨u1, -⟩ := (MP hM χ hm2 hst).uni hA (fun b => if b ∈ A then 1 else 0) (fun _ => 0) (fun b => by split_ifs <;> norm_num) (fun _ => le_rfl) (fun _ hb => if_neg hb) (fun _ _ => rfl) (∑ b ∈ A, rv χ m false b) (by
    simp only [zero_smul, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr rfl fun b hb => by rw [if_pos hb, one_smul]; rfl)
  refine ⟨∑ b ∈ A, rv χ m false b, off_int hM χ hm2 hst (A := A) hA.1 fun a ha => ?_⟩
  rw [show psiV χ st m (∑ b ∈ A, rv χ m false b) a = _ from congrFun u1 a, if_pos ha]
  exact one_pos

end Prf4

end FLATCHARTS

end K1
