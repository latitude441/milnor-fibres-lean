/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OffOfHalf
public import Library.MilnorTools.CopiesBridge
public import Library.MilnorTools.FlipBEx
public import Library.MilnorTools.StcEq
public import Library.MilnorTools.FixIff
public import Library.MilnorTools.OffInt

@[expose] public section

/-!
# The action of `W` on the fan of the linked pairs of facets

HAND PROOF. Each vector `z ∈ V × V` is in the cone of a linked pair `(A, A')`: `z = ∑_a ψ_a(z) r_a + ∑_b φ_b(z) r'_b` with coefficients `≥ 0` that are `0` outside `A` and `A'`, and these coefficients do not depend on the pair (`at_ex`, `uni`).
(1) `psi_W`. Apply `w` to this sum. The vector of the vertex `w a` is `w` applied to the vector of `a`, and `(w A, w A')` is a linked pair (`lk_WF`). So `w z` has the coefficient `ψ_a(z)` at `w a`, and by the uniqueness `ψ_i(w z) = ψ_(w⁻¹ i)(z)`; the same holds for `φ`. So `w` carries the cell of `z` for `(A, B')` to the cell of
`w z` for `(w A, w B')` (`at_W`).
(2) `symW` checks the properties of an action on the fan. The action is continuous. It carries the stars of the facets to each other by (1). The complex coordinate of a vertex `a` of `A` is made from `ψ_a` and from the sum of `G_ab φ_b`; the matrix entries are the same for `(w A, w B')` and `(A, B')`, so the coordinate of `w a` at `w z`
is that of `a` at `z`. The place of a vertex does not change under `w`. Two vertices of one facet with the same place are equal, because a facet has one vector over each element of its cluster. Two facets with the same places are over the same cluster `C`; so they are given by two elements of `W`, and the product
`f'(0) f(0)⁻¹` carries the first to the second.

FIDELITY. This is a support file. It states no printed result. It holds for each finite irreducible Coxeter group and each `m ≥ 1`.
-/

set_option linter.ambiguousOpen false

namespace K1

set_option linter.deprecated false

set_option linter.style.longLine false

set_option linter.unusedFintypeInType false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace HOMEON

open _root_.HOMEON hiding at_W psi_W symW

open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 chg22 crd_all fac_Psi fan_Psi fixA fixB fix_iff' flat2 flat3 flat4 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span

open K1.FLATCHARTS

open _root_.FLATCHARTS.PM hiding im rg

open F1 F16 FMSH

open _root_.FUSSPL hiding TT

open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl orb p114 sign_law tb_basis transp two_h

open K1.VIII11M

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hm2 hst in
/-- the coordinates of `w z` -/
theorem psi_W (w : W) (z : V × V) : psiV χ st m (FUSSRAY.wL cs w z) = (fun i => psiV χ st m z (Wa cs w⁻¹ i)) ∧ phiV χ st m (FUSSRAY.wL cs w z) = fun i => phiV χ st m z (Wa cs w⁻¹ i) := by
  obtain ⟨A, A', h⟩ := (MP hM χ hm2 hst).at_ex z
  have hl : LK χ st m A A' := h.1
  have he : z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ A', phiV χ st m z b • rv χ m true b := h.eq
  have hp : ∀ i, i ∉ A → psiV χ st m z i = 0 := h.2.1
  have hq : ∀ i, i ∉ A' → phiV χ st m z i = 0 := h.2.2
  have hw : FUSSRAY.wL cs w z = ∑ a ∈ A, psiV χ st m z a • rv χ m false (Wa cs w a) + ∑ b ∈ A', phiV χ st m z b • rv χ m true (Wa cs w b) := by
    conv_lhs => rw [he]
    rw [map_add, map_sum, map_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w false (fcs_vtx χ hl.1 ha)]
    · exact Finset.sum_congr rfl fun a ha => by rw [map_smul, W_rv χ w true (fcs_vtx χ hl.2.1 ha)]
  have ex : ∀ (S : Finset Cl) (p : Cl → ℝ) (b : Bool), ∑ a ∈ WF cs w S, p (Wa cs w⁻¹ a) • rv χ m b a = ∑ a ∈ S, p a • rv χ m b (Wa cs w a) := fun S p b => by
    unfold WF
    rw [Finset.sum_image fun a _ a' _ e => Wa_inj w e]
    exact Finset.sum_congr rfl fun a _ => by rw [Wa_inv']
  have ez : ∀ (S : Finset Cl) (p : Cl → ℝ), (∀ i, i ∉ S → p i = 0) → ∀ i, i ∉ WF cs w S → p (Wa cs w⁻¹ i) = 0 := fun S p hS i hi =>
    hS _ fun h2 => hi (by have := Finset.mem_image_of_mem (Wa cs w) h2; rwa [Wa_inv] at this)
  exact (MP hM χ hm2 hst).uni (lk_WF hM χ hm2 hst w hl) (fun i => psiV χ st m z (Wa cs w⁻¹ i)) (fun i => phiV χ st m z (Wa cs w⁻¹ i)) (fun i => (MP hM χ hm2 hst).psi0 z _) (fun i => (MP hM χ hm2 hst).phi0 z _) (ez _ _ hp) (ez _ _ hq) _
    (by
      show FUSSRAY.wL cs w z = ∑ a ∈ WF cs w A, psiV χ st m z (Wa cs w⁻¹ a) • rv χ m false a + ∑ b ∈ WF cs w A', phiV χ st m z (Wa cs w⁻¹ b) • rv χ m true b
      rw [ex, ex]; exact hw)

include hM hm2 hst in
theorem at_W (w : W) {z : V × V} {A B' : Finset Cl} (h : (MP hM χ hm2 hst).At z A B') : (MP hM χ hm2 hst).At (FUSSRAY.wL cs w z) (WF cs w A) (WF cs w B') := by
  have hz : ∀ (S : Finset Cl) (i : Cl), i ∉ WF cs w S → Wa cs w⁻¹ i ∉ S := fun S i hi h2 => hi (by have := Finset.mem_image_of_mem (Wa cs w) h2; rwa [Wa_inv] at this)
  refine ⟨lk_WF hM χ hm2 hst w h.1, fun i hi => ?_, fun i hi => ?_⟩
  · show psiV χ st m _ i = 0
    rw [(psi_W hM χ hm2 hst w z).1]
    exact h.2.1 _ (hz _ i hi)
  · show phiV χ st m _ i = 0
    rw [(psi_W hM χ hm2 hst w z).2]
    exact h.2.2 _ (hz _ i hi)

/-- **the group `W` on the fan of `K(W,m)`** -/
theorem symW : letI := actW cs; Sym (MP hM χ hm2 hst) W (Wa cs) (plc χ st m) := by
  letI := actW cs
  have hm : 1 ≤ m := by omega
  have mF : ∀ {A : Finset Cl}, A ∈ (MP hM χ hm2 hst).F → ∃ C y f, Fct χ st m C y f (A : Set Cl) := fun h => fct_of hM χ hm hst h
  refine ⟨fun w => wL_cont w, fun w z A ⟨B', h⟩ => ⟨WF cs w B', at_W hM χ hm2 hst w h⟩, fun w z A ⟨B', h⟩ a ha => ?_, fun w A hA a ha => ?_, fun A hA v hv v' hv' e => ?_, fun A hA A' hA' e => ?_⟩
  · have h' := at_W hM χ hm2 hst w h
    show (MP hM χ hm2 hst).QA (WF cs w A) (FUSSRAY.wL cs w z) (Wa cs w a) = _
    unfold PM.QA
    rw [im_eq h', im_eq h]
    congr 1
    · show ((psiV χ st m (FUSSRAY.wL cs w z) (Wa cs w a) : ℝ) : ℂ) = (psiV χ st m z a : ℝ)
      rw [(psi_W hM χ hm2 hst w z).1]; dsimp only; rw [Wa_inv']
    · congr 2
      show ∑ b ∈ WF cs w B', gV χ st m ((WF cs w A : Finset Cl) : Set Cl) (Wa cs w a) b * phiV χ st m (FUSSRAY.wL cs w z) b = ∑ b ∈ B', gV χ st m (A : Set Cl) a b * phiV χ st m z b
      rw [(psi_W hM χ hm2 hst w z).2, WF_coe]
      conv_lhs => unfold WF
      rw [Finset.sum_image fun a _ a' _ e => Wa_inj w e]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [Wa_inv']
      unfold gV
      rw [cf_W]
  · obtain ⟨C, y, f, hF⟩ := mF hA
    obtain ⟨x, hx, rfl⟩ := (hF.vec a).1 (Finset.mem_coe.2 ha)
    rw [Wa_cl, plc_cl hM χ hst, plc_cl hM χ hst]
  · obtain ⟨C, y, f, hF⟩ := mF hA
    obtain ⟨x, hx, rfl⟩ := (hF.vec v).1 hv
    obtain ⟨x', hx', rfl⟩ := (hF.vec v').1 hv'
    rw [plc_cl hM χ hst, plc_cl hM χ hst] at e
    have h1 : x' ∈ {z | SL χ st m x z} := e ▸ ⟨0, (sh_zero' χ x').symm⟩
    obtain ⟨k, rfl⟩ := h1
    exact (FIVEFLIPS.vtx_lift hM χ hst hF hx k).symm
  · obtain ⟨C, y, f, hF⟩ := mF hA
    obtain ⟨C', y', f', hF'⟩ := mF hA'
    have key : ∀ {C : Set (ℤ × B)} {y f} {A : Set Cl}, Fct χ st m C y f A → ∀ x, x ∈ C ↔ ∃ s ∈ plc χ st m '' A, x ∈ s := fun {C y f A} hF x => by
      constructor
      · intro hx
        exact ⟨_, ⟨_, (hF.vec _).2 ⟨x, hx, rfl⟩, rfl⟩, y x, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, u, rfl⟩
        exact (CONFN.vtx_at hM χ hst hF hv).1
    have eC : C = C' := by ext x; rw [key hF, key hF', e]
    subst eC
    refine ⟨f' 0 * (f 0)⁻¹, Finset.coe_injective ?_⟩
    rw [Finset.coe_image, fct_fac hM χ hm hst hF 0, fac_W, inv_mul_cancel_right]
    exact fct_fac hM χ hm hst hF' 0

end Fan

end HOMEON

end

end K1
