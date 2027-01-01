/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ReDual
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.FlipBEx

@[expose] public section

/-!
# The charts of the double fan, from the linked cones

HAND PROOF. The linked pairs of facets `(A, A')` with their cones make an abstract system `P` (`MP`), for which the uniqueness of the coordinates and the charts are known. The file shows that the objects of the paper are the objects of `P`.
(1) `tau_iff`: `z` is in the cone of `(A, A')` if and only if `P` has `z` at `(A, A')`. The cone is the set of the sums `∑ p_a ρ_1(a) + ∑ q_b ρ_2(b)` with `p, q ≥ 0`. By the uniqueness clause of `P` the coefficients are the coordinates `ψ(z)`, `φ(z)`. The other direction is the expansion of `z` in its coordinates.
(2) `Stc_eq`, `Std_eq`: the union of the cones over the facets linked with `A` is the star of `A` in `P`, on each of the two sides.
(3) `QU_eq`, `QL_eq`: the complex coordinates `ψ_a + i ∑_b G_ab φ_b` and `∑_a H_ba ψ_a + i φ_b` are those of `P`. The sums over all vertices are finite, because `φ(z)` and `ψ(z)` are 0 off the facets of a cone that contains `z` (`fsum_V`).
(4) `flat2` puts this together: the coordinates exist, are unique and are continuous (`crd_all`); on a cone they have the stated form; and by the chart lemma `PM.chart` for `P` and for its dual, each star is homeomorphic to a closed half-space `Re ≥ 0`, respectively `Im ≥ 0`, by these coordinates. The second chart uses the exchange of the real and the imaginary part.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.ambiguousOpen false

namespace K1

namespace FLATCHARTS

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QU_eq Stc_eq Std_eq crd_all fac_Psi fan_Psi flat2 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF mem_Psi mono_eq rot12 tau_iff

open F1 F16 FUSSPL

open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h

open K1.VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Lem2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

attribute [local instance] FUSSRED.Cop.linearOrder in
include hM hst hm2 in
theorem tau_iff {A A' : Finset Cl} (h : LK χ st m A A') (z : V × V) : z ∈ tau χ m (A : Set Cl) A' ↔ (MP hM χ hm2 hst).At z A A' := by
  classical
  have e : (tau χ m (A : Set Cl) A' : Set (V × V)) = F75.coneOf (rj (rv χ m false) (rv χ m true)) (pr A A') := by
    rw [VIII11J.coneOf_cone]
    unfold tau VIII11J.cone
    congr 2
    ext x; constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨⟨false, v⟩, Finset.mem_coe.2 (mem_pr.2 (Or.inl ⟨rfl, hv⟩)), rfl⟩
      · exact ⟨⟨true, v⟩, Finset.mem_coe.2 (mem_pr.2 (Or.inr ⟨rfl, hv⟩)), rfl⟩
    · rintro ⟨⟨b, v⟩, hj, rfl⟩
      rcases mem_pr.1 (Finset.mem_coe.1 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl : b = false := h1
        exact Or.inl ⟨v, h2, rfl⟩
      · obtain rfl : b = true := h1
        exact Or.inr ⟨v, h2, rfl⟩
  rw [← SetLike.mem_coe, e]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [sum_pr] at hz
    have hp1 : ∀ a ∈ A, 0 ≤ p ⟨false, a⟩ := fun a ha => hp _ (mem_pr.2 (Or.inl ⟨rfl, ha⟩))
    have hp2 : ∀ a ∈ A', 0 ≤ p ⟨true, a⟩ := fun a ha => hp _ (mem_pr.2 (Or.inr ⟨rfl, ha⟩))
    have hu := (MP hM χ hm2 hst).uni h (fun a => if a ∈ A then p ⟨false, a⟩ else 0) (fun a => if a ∈ A' then p ⟨true, a⟩ else 0)
      (fun a => by split_ifs with h1; exacts [hp1 a h1, le_rfl]) (fun a => by split_ifs with h1; exacts [hp2 a h1, le_rfl])
      (fun a h1 => if_neg h1) (fun a h1 => if_neg h1) z (by
        refine hz.trans ?_
        congr 1
        · exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]; rfl
        · exact Finset.sum_congr rfl fun a ha => by rw [if_pos ha]; rfl)
    refine ⟨h, fun i hi => ?_, fun i hi => ?_⟩
    · rw [hu.1]; exact if_neg hi
    · rw [hu.2]; exact if_neg hi
  · intro hz
    refine ⟨fun j => if j.cp then phiV χ st m z j.vx else psiV χ st m z j.vx, fun j _ => ?_, ?_⟩
    · beta_reduce
      split_ifs
      · exact (MP hM χ hm2 hst).phi0 z _
      · exact (MP hM χ hm2 hst).psi0 z _
    · rw [sum_pr]; exact hz.eq

include hM hst hm2 in
theorem Stc_eq (A : Finset Cl) : Stc χ st m A = (MP hM χ hm2 hst).St A := by
  ext z
  exact ⟨fun ⟨A', h, h1⟩ => ⟨A', (tau_iff hM χ hm2 hst h z).1 h1⟩, fun ⟨A', h⟩ => ⟨A', h.1, (tau_iff hM χ hm2 hst h.1 z).2 h⟩⟩

include hM hst hm2 in
theorem Std_eq (A : Finset Cl) : Std χ st m A = (MP hM χ hm2 hst).dual.St A := by
  ext z
  exact ⟨fun ⟨A', h, h1⟩ => ⟨A', (PM.At_dual _).2 ((tau_iff hM χ hm2 hst h z).1 h1)⟩, fun ⟨A', h⟩ => ⟨A', ((PM.At_dual _).1 h).1, (tau_iff hM χ hm2 hst ((PM.At_dual _).1 h).1 z).2 ((PM.At_dual _).1 h)⟩⟩

include hM hst hm2 in
theorem fsum_V {f : Cl → ℝ} {S : Finset Cl} (hS : S ∈ (MP hM χ hm2 hst).F) (hf : ∀ i, i ∉ S → f i = 0) : ∑ᶠ b, f b = ∑ b ∈ (MP hM χ hm2 hst).V, f b :=
  finsum_eq_sum_of_support_subset _ fun i hi => Finset.mem_coe.2 (PM.sub_V hS (by by_contra h; exact hi (hf i h)))

include hM hst hm2 in
theorem QU_eq (A : Finset Cl) (z : V × V) (a : Cl) : QU χ st m A z a = (MP hM χ hm2 hst).QA A z a := by
  obtain ⟨A0, B0, h⟩ := (MP hM χ hm2 hst).at_ex z
  unfold QU PM.QA PM.im
  rw [fsum_V hM χ hm2 hst ((MP hM χ hm2 hst).lkF h.1).2 fun i hi => by rw [show phiV χ st m z i = 0 from h.2.2 i hi, mul_zero]]
  rfl

include hM hst hm2 in
theorem QL_eq (A : Finset Cl) (z : V × V) (b : Cl) : QL χ st m A z b = ((MP hM χ hm2 hst).re A z b : ℝ) + Complex.I * ((MP hM χ hm2 hst).phi z b : ℝ) := by
  obtain ⟨A0, B0, h⟩ := (MP hM χ hm2 hst).at_ex z
  unfold QL PM.re
  rw [fsum_V hM χ hm2 hst ((MP hM χ hm2 hst).lkF h.1).1 fun i hi => by rw [show psiV χ st m z i = 0 from h.2.1 i hi, mul_zero]]
  rfl

end Lem2

section Prf2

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
theorem flat2 : FLAT2 cs χ st m := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, k3, k4, -⟩ := crd_all hM χ hm2 hst
  refine ⟨fun z => ⟨?_, fun p q ⟨A, A', h, g1, g2, g3, g4, g5⟩ => ?_⟩, fun v => ⟨k1 v, k2 v⟩, fun A A' h z hz => ?_, fun A hA => ?_, fun A' hA => ?_⟩
  · obtain ⟨A, A', h⟩ := k3 z
    exact ⟨A, A', h⟩
  · have := k4 h p q g1 g2 g3 g4 z g5
    exact ⟨this.1.symm, this.2.symm⟩
  · have ha := (tau_iff hM χ hm2 hst h z).1 hz
    refine ⟨ha.2.1, ha.2.2, ha.eq, fun a _ => ?_, fun b _ => ?_, fun a h1 => ?_⟩
    · rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq ha, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]; rfl
    · rw [QL_eq hM χ hm2 hst, PM.re_eq ha, Complex.ofReal_sum]
      simp only [Complex.ofReal_mul]; rfl
    · rw [QU_eq hM χ hm2 hst, PM.QA, PM.im_eq ha, PM.psi_re ha h1]
      simp only [QL_eq hM χ hm2 hst, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun b _ => by rw [mul_left_comm]; rfl
  · obtain ⟨e, he⟩ := PM.chart (P := MP hM χ hm2 hst) k1 k2 ((mem_Fs hM χ hm hst).2 hA)
    refine ⟨(Homeomorph.setCongr (Stc_eq hM χ hm2 hst A)).trans e, fun z a => ?_⟩
    rw [QU_eq hM χ hm2 hst]; exact he _ _
  · obtain ⟨e, he⟩ := PM.chart (P := (MP hM χ hm2 hst).dual) k2 k1 ((mem_Fs hM χ hm hst).2 hA)
    refine ⟨((Homeomorph.setCongr (Std_eq hM χ hm2 hst A')).trans e).trans (swp _), fun z a => ?_⟩
    have h1 := he ⟨z.1, (Std_eq hM χ hm2 hst A') ▸ z.2⟩ a
    rw [QL_eq hM χ hm2 hst]
    show (⟨((e ⟨z.1, _⟩).1 a).im, ((e ⟨z.1, _⟩).1 a).re⟩ : ℂ) = _
    rw [h1, PM.re_dual]
    apply Complex.ext
    · simp
    · simp; rfl

end Prf2

end FLATCHARTS

end K1
