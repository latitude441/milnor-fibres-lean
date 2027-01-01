/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FwSucc
public import Library.MilnorTools.SingleMemCn

@[expose] public section

/-!
# The elements of `W(E₈)` with square `-1` and the fixed spaces of dimension 4 and 3

HAND PROOF. Hypothesis (`SpringerMax`): if `V(w', z)` has the largest dimension of all `V(u, z)`, each `V(w, z)` lies in a conjugate of it. For `w² = -1` the space `V(w, i)` has dimension 4, and no `V(u, i)` has a larger dimension (`dim_eq`, `dim_le`).
(1) `conj4`: let `u² = w² = -1`. Then `V(u, i) ⊆ V(g w g⁻¹, i)` for some `g`. The vector `y - i u y` is in the first space. So it is `y' - i g w g⁻¹ y'` for a real `y'`. The real and the imaginary parts give `y' = y` and `u y = g w g⁻¹ y`.
(2) `orbit4`: a fixed space of dimension 4 that is not real lies in some `V(g w g⁻¹, i) = g V(w, i)` (`in_E4`), and the dimensions are equal.
(3) `orbit3`: let the fixed space have dimension 3, not real, `m ≥ 3` odd. It lies in `V(g w g⁻¹, i)`, and by `e3_root` it is the part of this space orthogonal to a root `a`. The standard space `E3` is of the same form with a root `a₀` and `w`. The lemma `trans8` gives an element `z` that commutes with `g w g⁻¹` and carries `g a₀` to `a`. So `z g` maps `E3` into the fixed space, and both have dimension 3.
(4) `faces3`: the point of a face is in the fixed space if and only if the maps of the subgroup keep the face (`Inv_iff`). By (3) the element `g⁻¹` carries the fixed space to `E3`, so it carries the invariant faces to the invariant faces of `E3`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

set_option autoImplicit false


noncomputable section

namespace E8Sph

open Fr1Eich Fr1Eich.Sp

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL HXR3EVENAux Fr1G3

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "β" => F16.CoxeterMatrix.geometricForm

section e8

variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem CoxeterMatrix.E₈ W} {χ : Bicolouring cs} {m : ℕ}

theorem bc_zp (g w w' : W) (h : ∀ y, ρ cs g (ρ cs w y) = ρ cs w' (ρ cs g y)) (y : Fin 8 →₀ ℝ) : LinearMap.baseChange ℂ (ρ cs g) (zp cs w y) = zp cs w' (ρ cs g y) := by
  unfold zp; rw [map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h]

/-- **all elements `w` of `W(E₈)` with `w² = -1` are conjugate** (from the citation) -/
theorem conj4 (hS : SpringerMax) (χ : Bicolouring cs) {u w : W} (hu : ∀ y, ρ cs u (ρ cs u y) = -y) (hw : ∀ y, ρ cs w (ρ cs w y) = -y) : ∃ g : W, ∀ y, ρ cs u y = ρ cs (g * w * g⁻¹) y := by
  obtain ⟨g, hg⟩ := hS _ W _ cs L85Row.TE8.irr Complex.I u w fun v => by rw [dim_eq cs χ hw]; exact dim_le cs χ v
  refine ⟨g, fun y => ?_⟩
  have h1 := zp_of (hg (zp_mem cs hu y))
  have h2 : (1 : ℂ) ⊗ₜ[ℝ] y + Complex.I ⊗ₜ[ℝ] (-ρ cs u y) = (1 : ℂ) ⊗ₜ[ℝ] (prt Complex.reLm (zp cs u y)) + Complex.I ⊗ₜ[ℝ] (-ρ cs (g * w * g⁻¹) (prt Complex.reLm (zp cs u y))) := by
    rw [TensorProduct.tmul_neg, TensorProduct.tmul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]; exact h1
  obtain ⟨h3, h4⟩ := parts h2
  rw [← h3] at h4
  exact neg_injective h4

/-- **the spaces of dimension 4 are one orbit**: each is `g V(w, i)`, for each `w` with `w² = -1` -/
theorem orbit4 (hS : SpringerMax) {H : Subgroup (GD χ m)} (hr : ¬ L101EIG.IsRealSp (FS H)) (hk : ds H = 4) {w : W} (hw : ∀ y, ρ cs w (ρ cs w y) = -y) :
    ∃ g : W, FS H = (Vz cs w Complex.I).map (LinearMap.baseChange ℂ (ρ cs g)) := by
  obtain ⟨g, h⟩ := in_E4 hS hr (by omega) hw
  have e := Submodule.eq_of_le_of_finrank_eq h (hk.trans (dim_eq cs χ (conj_sq hw g)).symm)
  refine ⟨g, e.trans (le_antisymm (fun x hx => ?_) ?_)⟩
  · refine ⟨LinearMap.baseChange ℂ (ρ cs g⁻¹) x, ?_, by rw [← bc_mul, mul_inv_cancel, bc_one]⟩
    rw [SetLike.mem_coe, mem_Vz, ← bc_mul, show w * g⁻¹ = g⁻¹ * (g * w * g⁻¹) by group, bc_mul, (mem_Vz cs).1 hx, map_smul]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_Vz, ← bc_mul, show g * w * g⁻¹ * g = g * w by group, bc_mul, (mem_Vz cs).1 hx, map_smul]

theorem orbit3 (hS : SpringerMax) (ho : Odd m) (hm : 3 ≤ m) {H : Subgroup (GD χ m)} (hc : Cl H) (hr : ¬ L101EIG.IsRealSp (FS H)) (hk : ds H = 3) :
    ∃ g : W, FS H = Fr1X.E8.E3.map (LinearMap.baseChange ℂ (ρ cs g)) := by
  obtain ⟨op, w1, vt, hM⟩ := Sp.model cs L85Row.TE8.irr χ m (by omega)
  obtain ⟨s1, ⟨g0, i, s2⟩, s3, s4⟩ := L101G1.unitProof_L101G1.1 W cs
  let w := Fr1X.E8.w0 cs
  have hw : ∀ y, ρ cs w (ρ cs w y) = -y := fun y => by
    have h1 := s1 ((1 : ℂ) ⊗ₜ[ℝ] y)
    unfold Fr1X.E8.bc at h1
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h1
    refine (parts (b := 0) (b' := 0) ?_).1
    rw [TensorProduct.tmul_zero, add_zero, TensorProduct.tmul_neg, add_zero]; exact h1
  obtain ⟨g, h1⟩ := in_E4 hS hr (by omega) hw
  have q2 := conj_sq hw g
  obtain ⟨a, ha, h2⟩ := e3_root ho hc hk q2 h1
  have r0 : Rt cs (ρ cs g0 (simpleRoot i)) := ⟨g0, i, rfl⟩
  obtain ⟨z, z1, z2⟩ := trans8 hM.form q2 (r0.act g) ha
  have hzg : ∀ y, ρ cs (z * g) (ρ cs w y) = ρ cs (g * w * g⁻¹) (ρ cs (z * g) y) := fun y => by rw [mul' z g, ← conj_act g w, z1, ← mul' z g]
  have hf : ∀ y, ρ cs (Fr1X.E8.sa cs) y = y → β CoxeterMatrix.E₈ (ρ cs g0 (simpleRoot i)) y = 0 := fun y hy => by
    rw [s2, mul', mul', F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, inv'] at hy
    have h3 : (2 * β CoxeterMatrix.E₈ (simpleRoot i) (ρ cs g0⁻¹ y)) • ρ cs g0 (simpleRoot i) = 0 := by
      have := sub_eq_self.1 hy; exact this
    have h4 := congrArg (fun v => β CoxeterMatrix.E₈ (ρ cs g0 (simpleRoot i)) v) h3
    simp only [map_smul, smul_eq_mul, map_zero] at h4
    rw [r0.nm] at h4
    rw [← fm (cs := cs) g0⁻¹, inv'']; linarith
  refine ⟨z * g, (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h3, h4⟩ := (s3 x).1 hx
    have h5 := zp_of (cs := cs) (w := w) ((mem_Vz cs).2 h3)
    generalize prt Complex.reLm x = y at h5
    subst h5
    have h6 : LinearMap.baseChange ℂ (ρ cs (Fr1X.E8.sa cs)) (zp cs w y) = zp cs w y := h4
    have h7 : ρ cs (Fr1X.E8.sa cs) y = y ∧ -ρ cs (Fr1X.E8.sa cs) (ρ cs w y) = -ρ cs w y := parts (by
      unfold zp at h6
      rw [map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h6
      rw [TensorProduct.tmul_neg, TensorProduct.tmul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]; exact h6)
    have h8 : ∀ y, β CoxeterMatrix.E₈ a (ρ cs (z * g) y) = β CoxeterMatrix.E₈ (ρ cs g0 (simpleRoot i)) y := fun y => by rw [← z2, ← mul', fm]
    rw [bc_zp _ _ _ hzg]
    refine h2 _ ?_ ?_
    · rw [h8, hf y h7.1]
    · rw [← hzg, h8, hf _ (neg_injective h7.2)]
  · have h3 : Function.Injective (LinearMap.baseChange ℂ (ρ cs (z * g))) := fun x y h => by
      have := congrArg (LinearMap.baseChange ℂ (ρ cs (z * g)⁻¹)) h
      rwa [← bc_mul, ← bc_mul, inv_mul_cancel, bc_one, bc_one] at this
    rw [← (Submodule.equivMapOfInjective _ h3 Fr1X.E8.E3).finrank_eq, s4]; exact hk.le

theorem faces3 (hS : SpringerMax) (ho : Odd m) (hm : 3 ≤ m) {H : Subgroup (GD χ m)} (hc : Cl H) (hr : ¬ L101EIG.IsRealSp (FS H)) (hk : ds H = 3) :
    ∃ g : W, ∀ τ ∈ cpfL cs χ m, τ.image (rotT χ m (0, g⁻¹)) ∈ cpfL cs χ m ∧ (Inv (rotT χ m '' Hp H) τ ↔ Inv (rotT χ m '' Fr1X.E8.HE cs m) (τ.image (rotT χ m (0, g⁻¹)))) := by
  obtain ⟨g, hg⟩ := orbit3 hS ho hm hc hr hk
  refine ⟨g, fun τ hτ => ?_⟩
  have hm2 : 2 ≤ m := by omega
  have h1 := Fr1X.rot_mem (Fr1X.E8.QE cs χ) hm2 (0, g⁻¹) hτ
  refine ⟨h1, ?_⟩
  have h2 := Fr1X.Inv_iff (Fr1X.E8.QE cs χ) rfl hm2 (Hp H) hτ
  have h3 := Fr1X.Inv_iff (Fr1X.E8.QE cs χ) rfl hm2 (Fr1X.E8.HE cs m) h1
  have h4 := Fr1X.zc_rot (Fr1X.E8.QE cs χ) rfl hm2 (0, g⁻¹) hτ
  have h5 : Fr1X.mu (Fr1X.E8.QE cs χ) χ m 0 = 1 := by unfold Fr1X.mu; simp
  rw [h5, one_smul] at h4
  have h6 : Fr1X.E8.E3 = ROTLEV.EM cs χ m ∅ (Fr1X.E8.HE cs m) := Fr1X.E8.range_E3 cs χ m (by obtain ⟨r, rfl⟩ := ho; omega)
  refine h2.trans (Iff.trans ?_ h3.symm)
  change _ ∈ FS H ↔ _ ∈ ROTLEV.EM cs χ m ∅ (Fr1X.E8.HE cs m)
  rw [← h6, ← h4, hg]
  constructor
  · rintro ⟨x, hx, e⟩
    change LinearMap.baseChange ℂ (ρ cs g⁻¹) _ ∈ Fr1X.E8.E3
    rw [← e, ← bc_mul, inv_mul_cancel, bc_one]; exact hx
  · intro h
    exact ⟨_, h, by change LinearMap.baseChange ℂ (ρ cs g) (LinearMap.baseChange ℂ (ρ cs g⁻¹) _) = _; rw [← bc_mul, mul_inv_cancel, bc_one]⟩

end e8

end E8Sph

end

end
