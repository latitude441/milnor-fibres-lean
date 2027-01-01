/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.TwoFive
public import Library.MilnorSteps.OddLevelOfTarget

@[expose] public section

/-!
# Odd `m ≥ 3`: the planes need no condition on the degree

HAND PROOF. (1) `cm_W`: a commutator in `N(H)/H` acts on `E^H` by an element of `W`, because the second factor of `W × μ_D` is commutative. (2) `o1_all`: `H` has a fixed plane, so the rank is at least 2 and `h ≥ 3`. The proof goes by the number `D = mh + 2`. If `D` is not one of `2, 4, 6, 8, 12, 20, 30`, `o1_core` applies; its hypothesis on eigenvalues of `W` is the theorem on the orders of the eigenvalues (`springerEigen`). With `m ≥ 3`, `h ≥ 3` the numbers `2, …, 8` do not occur, and `D = 12`
would need `mh = 10`, which is excluded by cases. (3) `o1_icosa` treats `D = 20` and `D = 30`: if the condition fails, there are two different special lines in the plane. The form `f` is not 0 on special lines, and from the group of the plane one obtains an element of `W`, a commutator or a product of two, with an eigenvalue `r` of an order that the theorem on eigenvalues excludes for `m ≥ 3`. (4) `planes_all`, `odd_level_all`: so the condition of the stages holds at each fixed plane, and the
equivariant equivalence follows from two free summands at the fixed spaces of dimension at least 3 (`equivalence_of_target`).

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex Fr1G3

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section core

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

/-- the element of `W` below a commutator in `N_G(H)/H` -/
theorem cm_W {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) (H : Subgroup (GD χ m)) (u v : Nq H) : ∃ w : W, ∀ x : EH E H, ((cm u v • x : EH E H) : E) = L (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) (L.symm x.1)) := by
  induction u using QuotientGroup.induction_on with
  | _ u =>
  induction v using QuotientGroup.induction_on with
  | _ v =>
  refine ⟨u.1.1 * v.1.1 * u.1.1⁻¹ * v.1.1⁻¹, fun x => ?_⟩
  have h6 : u.1 * v.1 * u.1⁻¹ * v.1⁻¹ = ((u.1.1 * v.1.1 * u.1.1⁻¹ * v.1.1⁻¹, 1) : GD χ m) := Prod.ext rfl (by
    change u.1.2 * v.1.2 * u.1.2⁻¹ * v.1.2⁻¹ = 1
    rw [mul_comm u.1.2, mul_inv_cancel_right, mul_inv_cancel])
  have h7 := hL.w (u.1.1 * v.1.1 * u.1.1⁻¹ * v.1.1⁻¹) (L.symm x.1)
  rw [← h6, L.apply_symm_apply] at h7
  exact h7

/-- (O1) at each fixed plane if `D = 20` or `D = 30` and `m ≥ 3` -/
theorem o1_icosa (hI : IsIrreducible M) (hm : 3 ≤ m) (hD : m * χ.order + 2 = 20 ∨ m * χ.order + 2 = 30) {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f]
    (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hd : ds H = 2) : O1 f H := by
  by_contra hO
  unfold O1 at hO
  rw [not_or] at hO
  obtain ⟨h1, h3⟩ := hO
  push Not at h3
  obtain ⟨x, y, hx, hy, hxy⟩ := h3
  have h2 : Module.finrank ℂ (EH E H) = 2 := (dm_eq hL H).trans hd
  have hF := hf.isF
  have sca : ∀ (g : GD χ m) (hg : g ∈ Subgroup.normalizer (H : Set (GD χ m))), Sca (EH E H) (QuotientGroup.mk ⟨g, hg⟩ : Nq H) → ScalarOn (E := E) H g := fun g hg ⟨c, h⟩ =>
    ⟨c, fun y hy => congrArg Subtype.val (h ⟨y, hy⟩)⟩
  have keep : ∀ (g : GD χ m) (hg : g ∈ Subgroup.normalizer (H : Set (GD χ m))) (v : EH E H), KeepL g v.1 → ∃ c : ℂ, (QuotientGroup.mk ⟨g, hg⟩ : Nq H) • v = c • v := fun g hg v ⟨c, h⟩ => ⟨c, Subtype.ext h⟩
  have nz : ∀ x : E, Special H x → f x ≠ 0 := fun x hx h0 => by
    obtain ⟨hx1, hx2, ⟨J, hJ⟩, -⟩ := hx
    have hxJ : x ∈ EH E J := hJ ▸ Submodule.mem_span_singleton_self x
    refine rs_nd J hF nd ⟨x, hxJ⟩ (fun h => hx2 (congrArg Subtype.val h)) ?_
    have : rs J f = fun _ => 0 := funext fun v => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hJ.le v.2)
      change f v.1 = 0
      rw [← hc, hF.hom, h0, mul_zero]
    rw [this]; simp
  have nzx := nz x hx; have nzy := nz y hy
  obtain ⟨hx1, hx2, -, gx, hgx, kx, nx⟩ := hx
  obtain ⟨hy1, hy2, -, gy, hgy, ky, ny⟩ := hy
  have key := comm_or' (E := EH E H) (N := Nq H) h2 (D := m * χ.order + 2) hD (f := rs H f) (rs_pol H hf) (rs_nd H hF nd)
    (fun z hz hz0 => by
      by_contra h
      push Not at h
      refine h1 ⟨z.1, z.2, fun h => hz (Subtype.ext h), hz0, fun g hg hk => sca g hg ?_⟩
      exact h _ (keep g hg z hk))
    (x := ⟨x, hx1⟩) (y := ⟨y, hy1⟩) (fun h => hx2 (congrArg Subtype.val h)) (fun h => hy2 (congrArg Subtype.val h)) nzx nzy
    ⟨_, keep gx hgx ⟨x, hx1⟩ kx, fun h => nx (sca gx hgx h)⟩ ⟨_, keep gy hgy ⟨y, hy1⟩ ky, fun h => ny (sca gy hgy h)⟩
    (fun ⟨g, c, hc, h⟩ => by
      induction g using QuotientGroup.induction_on with
      | _ n => exact hxy n.1 n.2 c hc (congrArg Subtype.val h))
  have spr : ∀ (g : W) (w : EH E H) (r : ℂ) (d : ℕ), 1 ≤ d → w ≠ 0 → IsPrimitiveRoot r d → L (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs g) (L.symm w.1)) = r • w.1 → d ≤ χ.order :=
    fun g w r d hd hw hr h => by
      refine E8SphFree.springerEigen B W M cs hI χ g (L.symm w.1) r d hd (fun h => hw (Subtype.ext (by simpa using h))) hr ?_
      apply L.injective
      rw [h, map_smul, L.apply_symm_apply]
  rcases key with ⟨u, v, w, hw, r, hr, h⟩ | ⟨u, v, u', v', w, hw, r, hr, h⟩
  · obtain ⟨g, hg⟩ := cm_W hL H u v
    have := spr g w r _ (by omega) hw hr (by rw [← hg w, h]; rfl)
    nlinarith
  · obtain ⟨g, hg⟩ := cm_W hL H u v
    obtain ⟨g', hg'⟩ := cm_W hL H u' v'
    have := spr (g * g') w r _ (by omega) hw hr (by
      have h5 : ((cm u v * cm u' v') • w : EH E H).1 = r • w.1 := by rw [h]; rfl
      rw [mul_smul, hg, hg', L.symm_apply_apply] at h5
      rw [← h5, map_mul]
      congr 1
      rw [Module.End.mul_eq_comp, LinearMap.baseChange_comp]; rfl)
    have h9 : 3 * χ.order ≤ m * χ.order := Nat.mul_le_mul_right _ hm
    omega

/-- **Lemma 9 (planes), for every finite irreducible `W` and every `m ≥ 3`: no condition on `D`.** -/
theorem o1_all (hI : IsIrreducible M) (hm : 3 ≤ m) {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f]
    (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hd : ds H = 2) : O1 f H := by
  have hcard : 2 ≤ Fintype.card B := by
    have h1 : Module.finrank ℂ (EH E H) = 2 := (dm_eq hL H).trans hd
    have h3 := Submodule.finrank_le (EH E H)
    rw [h1, ← L.finrank_eq, Module.finrank_baseChange, Module.finrank_finsupp_self] at h3
    exact h3
  have h3 : 3 ≤ χ.order := CLSLICE.three_le cs χ hI hcard
  by_cases h : m * χ.order + 2 ∈ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ)
  · have h9 : 3 * 3 ≤ m * χ.order := Nat.mul_le_mul hm h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have h10 : m * χ.order ≠ 10 := fun h10 => by
      have h11 : m ≤ 3 := by by_contra h'; have := Nat.mul_le_mul (show 4 ≤ m by omega) h3; omega
      obtain rfl : m = 3 := by omega
      omega
    exact o1_icosa hI hm (by omega) hL hf nd H hd
  · refine o1_core (fun w x r hx hr h => ?_) (by omega) h hL hf nd H hd
    have h9 := E8SphFree.springerEigen B W M cs hI χ w x r (m * χ.order + 2) (by omega) hx hr h
    nlinarith [Nat.zero_le χ.order]

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- the condition of lem:stages at each fixed plane, `m ≥ 3` odd, no condition on `D` -/
theorem planes_all (hA : IsFull A) (hI : IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hc : Cl H) (hd : ds H = 2) : StOK (Xc A) (Lv f) H :=
  Fr1Pr.oddplanes B W M cs hI χ m (by omega) ho A hA E L hL f hf nd H hc hd (o1_all hI hm hL hf nd H hd)

/-- the odd level from the summands at the fixed spaces of dimension at least 3 only -/
theorem odd_level_all (hA : IsFull A) (hI : IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m)
    (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (O : ∀ H : Subgroup (GD χ m), Cl H → 3 ≤ ds H → PLZ4.TwoFree (MonoidAlgebra ℤ (Nq H)) (PLUNI.KY f H)) :
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) :=
  PLUNI.equivalence_of_target A hA hI (by omega) hL hf nd (fun H hc hd => planes_all A hA hI hm ho hL hf nd H hc hd) O

end core

end PLUF

end
