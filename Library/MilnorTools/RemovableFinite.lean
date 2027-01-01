/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegOfRay

@[expose] public section

/-!
# The complex action, the regular points, and the connection form

WHAT THE FILE HAS. `RegC` is the set of the points of `V_ℂ` with `(u, z) ≠ 0` for all positive roots `u`. `gC g` is the action of `g ∈ W` on `V_ℂ` in the coordinates of the simple roots. `Om = ∑_u d log(u, ·) ⊗ π_u` is the connection form of the periods, `π_u` the orthogonal projection to the line of the root `u`.

HAND PROOF.
1. (`root_one`, `root_sign`) A root has the square length 1, because the form is invariant, and it is a positive root up to its sign.
2. (`gC_vc`, `gC_mul`, `gC_inv`) A point of `V_ℂ` is a pair of real vectors, and `gC g` acts on both parts. So `gC` is an action.
3. (`pr_gC`) `(gu, gz) = (u, z)`.
4. (`refl_ex`, `refl_gC`) For the root `v = g α_i` the element `g s_i g⁻¹` acts as `z ↦ z - 2(v, z) v`.
5. (`regC_root`, `regC_iff`) No root form is `0` on `RegC`, by step 1. If a reflection fixes `z`, then `(v, z) = 0` for its root by step 4, and conversely. So `RegC` is the set of the points that no reflection fixes.
6. (`Om_apply`) `Om(z)(ξ) x = ∑_u (u, ξ)(u, x)/(u, z) · u`, by the definitions.

FIDELITY. This is a support file. It states no printed result. The definition `gC` is the action of `W` that statements of the folder `MilnorFibres/` use.
-/

set_option linter.unusedSectionVars false

open Topology Filter

namespace LINEZ

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `V_ℂ^reg` in coordinates: no positive root `u` has `(u, z) = 0`. -/
def RegC (cs : CoxeterSystem M W) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0}

/-- `End(V_ℂ)`. -/
abbrev EndV (B : Type) [Fintype B] : Type := (B → ℂ) →L[ℂ] (B → ℂ)

/-- `π_u`, the orthogonal projection `x ↦ (u, x) u` on the line of the root `u` (roots have length 1). -/
noncomputable def pi1 (M : CoxeterMatrix B) (u : B →₀ ℝ) : EndV B := (pr M u).smulRight (cv u)

/-- The form `d log (u, ·) ⊗ P` at `z`: `ξ ↦ ((u, ξ) / (u, z)) P`. -/
noncomputable def dl (M : CoxeterMatrix B) (u : B →₀ ℝ) (z : B → ℂ) (P : EndV B) : (B → ℂ) →L[ℂ] EndV B :=
  (pr M u z)⁻¹ • (pr M u).smulRight P

/-- The connection form of the periods, `Om = ∑_u d log (u, ·) ⊗ π_u`, the sum over the positive roots. -/
noncomputable def Om (cs : CoxeterSystem M W) (z : B → ℂ) : (B → ℂ) →L[ℂ] EndV B :=
  ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then dl M u.1 z (pi1 M u.1) else 0

/-- The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns). -/
noncomputable def gC (cs : CoxeterSystem M W) (g : W) : EndV B :=
  ∑ i, (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).smulRight (cv (F16.CoxeterSystem.geometricRepresentation cs g (simpleRoot i)))

end Defs

end LINEZ

namespace LINEZ

section Cox

set_option linter.unusedSectionVars false

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem sum_simple (v : B →₀ ℝ) : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
  ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]

theorem pos_root {u : Lbl cs} (h : IsNonneg u.1) : u.1 ∈ roots cs := by
  rcases (F16.mem_aPos cs u.1).1 u.2 with h1 | ⟨i, hi⟩
  · exact h1.1
  · exfalso
    have h2 := h i
    rw [hi] at h2
    simp [simpleRoot] at h2
    linarith

theorem lbl_of {v : B →₀ ℝ} (hv : v ∈ roots cs) (h : IsNonneg v) : v ∈ aPos cs := (F16.mem_aPos cs v).2 (Or.inl ⟨hv, h⟩)

theorem root_one {v : B →₀ ℝ} (hv : v ∈ roots cs) : bf v v = 1 := by
  obtain ⟨g, i, rfl⟩ := hv
  rw [F16.Glue.geometricForm_geometricRepresentation]
  simp [F16.CoxeterMatrix.geometricForm, simpleRoot]

theorem root_ne {v : B →₀ ℝ} (hv : v ∈ roots cs) : v ≠ 0 := fun h => by
  have := root_one cs hv
  rw [h] at this; simp at this

/-- each root is a positive root up to sign -/
theorem root_sign {v : B →₀ ℝ} (hv : v ∈ roots cs) : ∃ u : Lbl cs, IsNonneg u.1 ∧ (v = u.1 ∨ v = -u.1) := by
  rcases (F8.root_nonneg_or_nonpos cs v hv).1 with h | h
  · exact ⟨⟨v, lbl_of cs hv h⟩, h, Or.inl rfl⟩
  · have h1 : IsNonneg (-v) := fun i => by have := h i; simpa using this
    exact ⟨⟨-v, lbl_of cs ((F16.Glue.neg_mem_roots_iff cs v).2 hv) h1⟩, h1, Or.inr (neg_neg v).symm⟩

theorem pr_neg (u : B →₀ ℝ) (z : B → ℂ) : pr M (-u) z = -pr M u z := by
  rw [pr_apply, pr_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [map_neg, LinearMap.neg_apply]; push_cast; ring

theorem pr_cv (u v : B →₀ ℝ) : pr M u (cv v) = ((bf u v : ℝ) : ℂ) := by
  rw [pr_apply, form_sum u v]; push_cast; rfl

/-- the points of `V_ℂ` as pairs of real vectors -/
theorem vc_surj (z : B → ℂ) : ∃ v : (B →₀ ℝ) × (B →₀ ℝ), vc cs (toVC cs v) = z := by
  obtain ⟨e, he⟩ := (vcH cs).surjective z
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  exact ⟨v, he⟩

theorem gC_vc' (g : W) (v : (B →₀ ℝ) × (B →₀ ℝ)) : gC cs g (vc cs (toVC cs v)) = vc cs (toVC cs (CLSTAB.act cs g v)) := by
  have h : ∀ (w : B →₀ ℝ) (j : B), (σ g w) j = ∑ i, w i * (σ g (simpleRoot i)) j := fun w j => by
    conv_lhs => rw [sum_simple w]
    rw [map_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  funext j
  have h1 : gC cs g (vc cs (toVC cs v)) j = ∑ i, vc cs (toVC cs v) i * ((σ g (simpleRoot i) j : ℝ) : ℂ) := by
    simp [gC, Finset.sum_apply, cv]
  rw [h1]
  show ∑ i, ((v.1 i : ℂ) + (v.2 i : ℂ) * Complex.I) * _ = (((σ g v.1) j : ℝ) : ℂ) + (((σ g v.2) j : ℝ) : ℂ) * Complex.I
  rw [h, h]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gC_vc (g : W) (e : VC cs) : gC cs g (vc cs e) = vc cs (g • e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [gC_vc', smul_toVC]

theorem gC_mul (g g' : W) (z : B → ℂ) : gC cs (g * g') z = gC cs g (gC cs g' z) := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, gC_vc, gC_vc, gC_vc, mul_smul]

theorem gC_one (z : B → ℂ) : gC cs 1 z = z := by
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  rw [vcH_apply, gC_vc, one_smul]

theorem gC_inv (g : W) (z : B → ℂ) : gC cs g⁻¹ (gC cs g z) = z := by rw [← gC_mul, inv_mul_cancel, gC_one]

theorem gC_inv' (g : W) (z : B → ℂ) : gC cs g (gC cs g⁻¹ z) = z := by rw [← gC_mul, mul_inv_cancel, gC_one]

theorem gC_cv (g : W) (v : B →₀ ℝ) : gC cs g (cv v) = cv (σ g v) := by
  have h : ∀ w : B →₀ ℝ, cv w = vc cs (toVC cs (w, 0)) := fun w => by
    funext i
    show (w i : ℂ) = (w i : ℂ) + (((0 : B →₀ ℝ) i : ℝ) : ℂ) * Complex.I
    simp
  rw [h, gC_vc', h]
  congr 2
  show ((σ g v, σ g 0) : (B →₀ ℝ) × (B →₀ ℝ)) = _
  rw [map_zero]

theorem pr_gC (g : W) (u : B →₀ ℝ) (z : B → ℂ) : pr M (σ g u) (gC cs g z) = pr M u z := by
  obtain ⟨v, rfl⟩ := vc_surj cs z
  rw [gC_vc', pr_vc, pr_vc]
  show ((bf (σ g u) (σ g v.1) : ℝ) : ℂ) + ((bf (σ g u) (σ g v.2) : ℝ) : ℂ) * _ = _
  rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation]

/-- a root form is zero on no regular point -/
theorem regC_root {z : B → ℂ} (hz : z ∈ RegC cs) {v : B →₀ ℝ} (hv : v ∈ roots cs) : pr M v z ≠ 0 := by
  obtain ⟨u, hu, h | h⟩ := root_sign cs hv
  · rw [h]; exact hz u hu
  · rw [h, pr_neg]; exact neg_ne_zero.2 (hz u hu)

/-- for each root there is a group element that acts as its reflection -/
theorem refl_ex {v : B →₀ ℝ} (hv : v ∈ roots cs) : ∃ t : W, cs.IsReflection t ∧ ∀ y : B →₀ ℝ, σ t y = y - (2 * bf v y) • v := by
  obtain ⟨g, i, rfl⟩ := hv
  refine ⟨g * cs.simple i * g⁻¹, (cs.isReflection_simple i).conj g, fun y => ?_⟩
  have h1 : σ g (σ g⁻¹ y) = y := by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, map_sub, h1, map_smul]
  congr 3
  conv_rhs => rw [← h1]
  rw [F16.Glue.geometricForm_geometricRepresentation]

theorem refl_gC {v : B →₀ ℝ} (hv : v ∈ roots cs) : ∃ t : W, cs.IsReflection t ∧ ∀ z : B → ℂ, gC cs t z = z - (2 * pr M v z) • cv v := by
  obtain ⟨t, ht, h⟩ := refl_ex cs hv
  refine ⟨t, ht, fun z => ?_⟩
  obtain ⟨y, rfl⟩ := vc_surj cs z
  rw [gC_vc', pr_vc]
  funext j
  show (((σ t y.1) j : ℝ) : ℂ) + (((σ t y.2) j : ℝ) : ℂ) * Complex.I = ((y.1 j : ℂ) + (y.2 j : ℂ) * Complex.I) - (2 * (_ + _ * Complex.I)) * (v j : ℂ)
  rw [h, h]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `RegC` is the set of the regular points of CLCHART -/
theorem regC_iff (e : VC cs) : vc cs e ∈ RegC cs ↔ e ∈ Reg cs := by
  refine ⟨fun h t ht he => ?_, fun h u hu => pr_ne cs (pos_root cs hu) h⟩
  obtain ⟨g, i, rfl⟩ := ht
  have hv : σ g (simpleRoot i) ∈ roots cs := ⟨g, i, rfl⟩
  have h1 : gC cs (g * cs.simple i * g⁻¹) (vc cs e) = vc cs e := by rw [gC_vc, he]
  have h2 : gC cs (g * cs.simple i * g⁻¹) (vc cs e) = vc cs e - (2 * pr M (σ g (simpleRoot i)) (vc cs e)) • cv (σ g (simpleRoot i)) := by
    obtain ⟨z, hz⟩ : ∃ z, gC cs g z = vc cs e := ⟨_, gC_inv' cs g _⟩
    have h3 : ∀ z, gC cs (cs.simple i) z = z - (2 * pr M (simpleRoot i) z) • cv (simpleRoot i) := fun z => by
      obtain ⟨y, rfl⟩ := vc_surj cs z
      rw [gC_vc', pr_vc]
      funext j
      show (((σ (cs.simple i) y.1) j : ℝ) : ℂ) + (((σ (cs.simple i) y.2) j : ℝ) : ℂ) * Complex.I = ((y.1 j : ℂ) + (y.2 j : ℂ) * Complex.I) - (2 * (_ + _ * Complex.I)) * (simpleRoot i j : ℂ)
      rw [F16.Glue.geometricRepresentation_simple, F16.Glue.geometricReflection_apply, F16.Glue.geometricReflection_apply]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [← hz, gC_mul, gC_mul, gC_inv, h3, map_sub, map_smul, gC_cv, pr_gC]
  rw [h1] at h2
  have h4 : (2 * pr M (σ g (simpleRoot i)) (vc cs e)) • cv (σ g (simpleRoot i)) = 0 := by
    have := sub_eq_self.1 h2.symm
    exact this
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact regC_root cs h hv (by simpa using h5)
  · have h6 := pr_cv (M := M) (σ g (simpleRoot i)) (σ g (simpleRoot i))
    rw [h5, map_zero, root_one cs hv] at h6
    simp at h6

end Cox

end LINEZ

namespace LINEZ

section Cox2

set_option linter.unusedSectionVars false

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "bf" => F16.CoxeterMatrix.geometricForm M

theorem pi1_apply (u : B →₀ ℝ) (x : B → ℂ) : pi1 M u x = pr M u x • cv u := rfl

theorem dl_apply (u : B →₀ ℝ) (z : B → ℂ) (P : EndV B) (ξ x : B → ℂ) : dl M u z P ξ x = ((pr M u z)⁻¹ * pr M u ξ) • P x := by
  simp [dl, smul_smul]

theorem Om_apply (z ξ x : B → ℂ) : Om cs z ξ x = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then ((pr M u.1 z)⁻¹ * pr M u.1 ξ * pr M u.1 x) • cv u.1 else 0 := by
  classical
  simp only [Om, sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [dl_apply, pi1_apply, smul_smul]
  · rfl

theorem sg_inv (g : W) (v : B →₀ ℝ) : σ g⁻¹ (σ g v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, map_one]; rfl

end Cox2

end LINEZ
