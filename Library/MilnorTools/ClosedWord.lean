/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LabNonneg

@[expose] public section

/-!
# A covering of the orbit space in which all half turns close is trivial

HAND PROOF. Let p : E → V^reg/W be a covering with E connected. For each simple reflection let the lift of the half turn from the base point s₀ be closed. Then p is injective (`half_inj`).
(1) The tube CT over the open chamber is open, convex and regular. For each i there is an open star-shaped regular set Ω_i that contains CT, s_i CT and the half turn i (`Om_star`, `hturn_Om`).
(2) The orbit map has a lift to E on each open star-shaped regular set (`Lft.ex`), and lifts on a connected set are unique when they agree at one point (`Lft.uniq`). Let σ₀ be the lift on CT through s₀.
(3) The half turn i closes in E. By homotopy lifting, the lift on Ω_i is σ₀ on CT and σ₀ ∘ s_i on s_i CT (`half_lift`).
(4) Let U be a small convex regular set, z a point of U in the closed chamber on the wall i, and τ a lift on U that is σ₀ on CT. Then τ is σ₀ ∘ s_i on s_i CT (`adj`): move z along the wall to a point where only the root i is 0, and compare τ with the lift of (3) there. By induction on a word in the walls through z, τ is σ₀ ∘ w on each chamber w⁻¹CT that belongs to such a word (`chain`).
(5) Two chambers that meet U near z differ by such a word (`closed_word`). So each regular point has a neighbourhood with a lift that is σ₀ ∘ w on each chamber (`ch_ex`), and two such lifts agree (`ch_uniq`). They glue to a continuous W-invariant map, which is a section of p through s₀ (`section_ex`).
(6) A section of a covering with E connected is onto, by the uniqueness of lifts. So p is injective.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLSHEET

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The real vector `x` is in the open fundamental chamber: `(a_i, x) > 0` for each simple root `a_i`. -/
def IsCh (M : CoxeterMatrix B) (x : B →₀ ℝ) : Prop := ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) x

/-- The half turn number `i` at the real point `x`: the curve `t ↦ x + (e^(iπt) - 1) (a_i, x) a_i`, `0 ≤ t ≤ 1`, in `V_ℂ`. The form `(a_i, ·)` has the value `e^(iπt) (a_i, x)` on it; it goes from `x` to `s_i x`. -/
noncomputable def hturn (cs : CoxeterSystem M W) (x : B →₀ ℝ) (i : B) (t : ℝ) : VC cs :=
  toVC cs (x + ((Real.cos (Real.pi * t) - 1) * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x) • simpleRoot i, (Real.sin (Real.pi * t) * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x) • simpleRoot i)

/-- The map `p : E → V_ℂ^reg / W` carries, for each simple reflection `s_i`, some closed loop `γ` of `E` at `s₀` to the half turn number `i` at `x`: the curve `p ∘ γ` and the image of the half turn in the orbit space
are homotopic with fixed ends. -/
def HalfClosed (cs : CoxeterSystem M W) {E : Type} [TopologicalSpace E] (p : C(E, Orb cs)) (x : B →₀ ℝ) (s₀ : E) : Prop :=
  ∀ i, ∃ (h : C(unitInterval, Reg cs)) (γ : C(unitInterval, E)), (∀ t : unitInterval, (h t).1 = hturn cs x i t) ∧ γ 0 = s₀ ∧ γ 1 = s₀ ∧
    (p.comp γ).HomotopicRel ((⟨oc cs, oc_cont cs⟩ : C(Reg cs, Orb cs)).comp h) {0, 1}

end Def

end CLSHEET

namespace CLSHEET

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

section Geo

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

/-- the real part of the root form `u` -/
noncomputable def ro (u : B →₀ ℝ) : VC cs →ₗ[ℝ] ℝ := (β u) ∘ₗ (LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ)) ∘ₗ (toVC cs).symm.toLinearMap

/-- the imaginary part of the root form `u` -/
noncomputable def io (u : B →₀ ℝ) : VC cs →ₗ[ℝ] ℝ := (β u) ∘ₗ (LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ)) ∘ₗ (toVC cs).symm.toLinearMap

theorem ro_to (u : B →₀ ℝ) (v : (B →₀ ℝ) × (B →₀ ℝ)) : ro cs u (toVC cs v) = β u v.1 := by simp [ro]

theorem io_to (u : B →₀ ℝ) (v : (B →₀ ℝ) × (B →₀ ℝ)) : io cs u (toVC cs v) = β u v.2 := by simp [io]

theorem ro_cont (u : B →₀ ℝ) : Continuous (ro cs u) := (ro cs u).continuous_of_finiteDimensional

theorem io_cont (u : B →₀ ℝ) : Continuous (io cs u) := (io cs u).continuous_of_finiteDimensional

theorem inv_form (g : W) (u y : B →₀ ℝ) : β u (σ g y) = β (σ g⁻¹ u) y := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g (σ g⁻¹ u) y, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl

theorem ro_smul (g : W) (u : B →₀ ℝ) (e : VC cs) : ro cs u (g • e) = ro cs (σ g⁻¹ u) e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [smul_toVC, ro_to, ro_to]; exact inv_form cs g u v.1

theorem io_smul (g : W) (u : B →₀ ℝ) (e : VC cs) : io cs u (g • e) = io cs (σ g⁻¹ u) e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [smul_toVC, io_to, io_to]; exact inv_form cs g u v.2

theorem root_sum (u : B →₀ ℝ) : u = ∑ i, u i • (simpleRoot i : B →₀ ℝ) := by
  ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]

theorem ro_expand (u : B →₀ ℝ) (e : VC cs) : ro cs u e = ∑ i, u i * ro cs (simpleRoot i) e := by
  have h : ro cs u e = β (∑ i, u i • (simpleRoot i : B →₀ ℝ)) ((toVC cs).symm e).1 := by rw [← root_sum]; rfl
  rw [h, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

/-- the tube over the open fundamental chamber -/
def CT : Set (VC cs) := {e | ∀ i, 0 < ro cs (simpleRoot i) e}

theorem simple_inv (i : B) (u : B →₀ ℝ) : σ (cs.simple i)⁻¹ u = σ (cs.simple i) u := by rw [cs.inv_simple]

theorem simple_neg (i : B) : σ (cs.simple i) (simpleRoot i) = -(simpleRoot i : B →₀ ℝ) := F9.Glue.geometricRepresentation_simple_simpleRoot cs i

theorem simple_app (i : B) (v : B →₀ ℝ) : σ (cs.simple i) v = v - (2 * β (simpleRoot i) v) • simpleRoot i := F9.Glue.geometricRepresentation_simple_apply cs i v

theorem form_comm (u v : B →₀ ℝ) : β u v = β v u := F9.Glue.geometricForm_comm u v

theorem form_self (i : B) : β (simpleRoot i) (simpleRoot i) = 1 := F9.Glue.geometricForm_simpleRoot_self i

/-- a positive root form is positive at a point of the closed chamber where some simple root of its support is positive -/
theorem pos_of {u : B →₀ ℝ} (hu : u ∈ positiveRoots cs) {e : VC cs} (he : ∀ i, 0 ≤ ro cs (simpleRoot i) e) {j : B} (hj : u j ≠ 0) (h : 0 < ro cs (simpleRoot j) e) : 0 < ro cs u e := by
  have h1 : ∀ i, 0 ≤ u i := hu.2
  rw [ro_expand]
  exact Finset.sum_pos' (fun i _ => mul_nonneg (h1 i) (he i)) ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (h1 j) (Ne.symm hj)) h⟩

theorem root_nz {u : B →₀ ℝ} (hu : u ∈ roots cs) : ∃ j, u j ≠ 0 := by
  by_contra h
  push Not at h
  exact F9.Glue.root_ne_zero cs (show u ∈ F9.roots cs from hu) (Finsupp.ext h)

theorem CT_pos {u : B →₀ ℝ} (hu : u ∈ positiveRoots cs) {e : VC cs} (he : e ∈ CT cs) : 0 < ro cs u e := by
  obtain ⟨j, hj⟩ := root_nz cs hu.1
  exact pos_of cs hu (fun i => (he i).le) hj (he j)

theorem CT_open : IsOpen (CT cs) := by
  have : CT cs = ⋂ i, {e | 0 < ro cs (simpleRoot i) e} := by ext e; simp [CT]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (ro_cont cs _)

theorem CT_convex : Convex ℝ (CT cs) := by
  have : CT cs = ⋂ i, {e | 0 < ro cs (simpleRoot i) e} := by ext e; simp [CT]
  rw [this]
  exact convex_iInter fun i => convex_halfSpace_gt (LinearMap.isLinear _) 0

/-- a point is regular if no positive root form is 0 at it -/
theorem isreg {e : VC cs} (h : ∀ u ∈ positiveRoots cs, ro cs u e ≠ 0 ∨ io cs u e ≠ 0) : e ∈ Reg cs := by
  rintro t ⟨w, i, rfl⟩ ht
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  set u := σ w (simpleRoot i) with hu
  have hur : u ∈ roots cs := ⟨w, i, rfl⟩
  have hu0 : u ≠ 0 := F9.Glue.root_ne_zero cs (show u ∈ F9.roots cs from hur)
  have h1 : ∀ y : B →₀ ℝ, σ (w * cs.simple i * w⁻¹) y = y → β u y = 0 := fun y hy => by
    have h2 : σ (w * cs.simple i * w⁻¹) y = y - (2 * β u y) • u := F9.Glue.geometricRepresentation_conj_apply cs w i y
    rw [h2, sub_eq_self, smul_eq_zero] at hy
    have := hy.resolve_right hu0
    linarith
  rw [smul_toVC] at ht
  have h2 := (toVC cs).injective ht
  have h3 := h1 v.1 (congrArg Prod.fst h2)
  have h4 := h1 v.2 (congrArg Prod.snd h2)
  rcases (F9.Glue.root_nonneg_or_nonpos cs u hur).1 with h5 | h5
  · rcases h u ⟨hur, h5⟩ with h6 | h6
    · rw [ro_to] at h6; exact h6 h3
    · rw [io_to] at h6; exact h6 h4
  · have h7 : -u ∈ positiveRoots cs := ⟨(F9.Glue.neg_mem_roots_iff cs u).2 hur, fun j => by have := h5 j; simp only [Finsupp.neg_apply]; linarith⟩
    rcases h _ h7 with h6 | h6
    · rw [ro_to, map_neg, LinearMap.neg_apply, h3, neg_zero] at h6; exact h6 rfl
    · rw [io_to, map_neg, LinearMap.neg_apply, h4, neg_zero] at h6; exact h6 rfl

theorem CT_reg : CT cs ⊆ Reg cs := fun e he => isreg cs fun u hu => Or.inl (CT_pos cs hu he).ne'

/-- at a regular point of the mirror `i` the imaginary part of the form `a_i` is not 0 -/
theorem io_ne {e : VC cs} (he : e ∈ Reg cs) {i : B} (h : ro cs (simpleRoot i) e = 0) : io cs (simpleRoot i) e ≠ 0 := fun h1 => by
  have h2 := pr_ne cs (u := simpleRoot i) ⟨1, i, by rw [map_one]; rfl⟩ he
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [pr_vc] at h2
  rw [ro_to] at h; rw [io_to] at h1
  apply h2; rw [h, h1]; simp

/-- the region `Ω_i`: the forms of the positive roots `u ≠ a_i` have a positive real part, and `(a_i, e)` is not in `-i ℝ_{≥0}` -/
def Om (i : B) : Set (VC cs) := {e | (∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u e) ∧ (ro cs (simpleRoot i) e ≠ 0 ∨ 0 < io cs (simpleRoot i) e)}

theorem roots_fin : (positiveRoots cs).Finite := by
  have : Finite (W × B) := inferInstance
  refine (Set.finite_range fun p : W × B => σ p.1 (simpleRoot p.2)).subset ?_
  rintro u ⟨⟨w, i, rfl⟩, -⟩
  exact ⟨(w, i), rfl⟩

theorem Om_open (i : B) : IsOpen (Om cs i) := by
  have : Om cs i = (⋂ u ∈ positiveRoots cs, {e | u ≠ simpleRoot i → 0 < ro cs u e}) ∩ ({e | ro cs (simpleRoot i) e ≠ 0} ∪ {e | 0 < io cs (simpleRoot i) e}) := by
    ext e; simp [Om]
  rw [this]
  refine ((roots_fin cs).isOpen_biInter fun u _ => ?_).inter ((isOpen_ne_fun (ro_cont cs _) continuous_const).union (isOpen_lt continuous_const (io_cont cs _)))
  by_cases h : u = simpleRoot i
  · simp [h]
  · simpa [h] using isOpen_lt continuous_const (ro_cont cs u)

theorem Om_reg (i : B) : Om cs i ⊆ Reg cs := fun e he => isreg cs fun u hu => by
  by_cases h : u = simpleRoot i
  · rw [h]; exact he.2.imp id ne_of_gt
  · exact Or.inl (he.1 u hu h).ne'

theorem CT_Om (i : B) : CT cs ⊆ Om cs i := fun e he => ⟨fun u hu _ => CT_pos cs hu he, Or.inl (he i).ne'⟩

theorem simple_pos (i : B) : (simpleRoot i : B →₀ ℝ) ∈ positiveRoots cs := ⟨⟨1, i, by rw [map_one]; rfl⟩, fun j => by
  show 0 ≤ (simpleRoot i : B →₀ ℝ) j
  simp only [simpleRoot, Finsupp.single_apply]; split_ifs <;> norm_num⟩

theorem perm_pos {i : B} {u : B →₀ ℝ} (hu : u ∈ positiveRoots cs) (h : u ≠ simpleRoot i) : σ (cs.simple i) u ∈ positiveRoots cs := F73.RootApi.simple_apply_mem_positiveRoots cs hu i h

theorem simple_ne {i j : B} (h : i ≠ j) : (simpleRoot i : B →₀ ℝ) ≠ simpleRoot j := fun e => by
  have := DFunLike.congr_fun e i
  simp [simpleRoot, h.symm] at this

theorem side_Om {i : B} {e : VC cs} (h : cs.simple i • e ∈ CT cs) : e ∈ Om cs i ∧ ro cs (simpleRoot i) e < 0 := by
  have h1 : ro cs (simpleRoot i) e < 0 := by
    have := h i
    rw [ro_smul, simple_inv, simple_neg] at this
    have h2 : ro cs (-(simpleRoot i : B →₀ ℝ)) e = -ro cs (simpleRoot i) e := by unfold ro; simp
    rw [h2] at this; linarith
  refine ⟨⟨fun u hu hne => ?_, Or.inl h1.ne⟩, h1⟩
  have h2 := CT_pos cs (perm_pos cs hu hne) h
  rwa [ro_smul, simple_inv, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, map_one] at h2

/-- the wall point of a point of the chamber -/
theorem wallpt {x : B →₀ ℝ} (hx : IsCh M x) {i : B} {u : B →₀ ℝ} (hu : u ∈ positiveRoots cs) (h : u ≠ simpleRoot i) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 2) : 0 < β u (x - (c * β (simpleRoot i) x) • simpleRoot i) := by
  have hc : ∀ {v}, v ∈ positiveRoots cs → 0 < β v x := fun {v} hv => by
    have := CT_pos cs hv (e := toVC cs (x, 0)) fun j => by rw [ro_to]; exact hx j
    rwa [ro_to] at this
  have h2 := hc hu
  have h3 := hc (perm_pos cs hu h)
  have h4 : β (σ (cs.simple i) u) x = β u x - 2 * β (simpleRoot i) u * β (simpleRoot i) x := by
    rw [simple_app, map_sub, map_smul]; rfl
  rw [h4, form_comm (simpleRoot i) u] at h3
  rw [map_sub, map_smul, smul_eq_mul]
  have h5 := mul_nonneg h0 h3.le
  rcases h1.eq_or_lt with h6 | h6
  · rw [h6]; linarith
  · have h7 := mul_pos (sub_pos.2 h6) h2
    nlinarith

theorem Om_star {x : B →₀ ℝ} (hx : IsCh M x) (i : B) : ∃ c ∈ Om cs i, StarConvex ℝ c (Om cs i) := by
  let c : VC cs := toVC cs (x - (1 * β (simpleRoot i) x) • simpleRoot i, simpleRoot i)
  have c1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u c := fun u hu h => by rw [ro_to]; exact wallpt cs hx hu h zero_le_one one_le_two
  have c2 : ro cs (simpleRoot i) c = 0 := by rw [ro_to, map_sub, map_smul, form_self]; simp
  have c3 : io cs (simpleRoot i) c = 1 := by rw [io_to]; exact form_self i
  refine ⟨c, ⟨c1, Or.inr (by rw [c3]; exact one_pos)⟩, fun y hy a b ha hb hab => ⟨fun u hu h => ?_, ?_⟩⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := c1 u hu h
    have h2 := hy.1 u hu h
    rcases ha.eq_or_lt with h3 | h3
    · have : b = 1 := by linarith
      rw [← h3, this]; linarith
    · have := mul_pos h3 h1
      have := mul_nonneg hb h2.le
      linarith
  · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, c2, c3]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    rcases hb.eq_or_lt with h3 | h3
    · right; rw [← h3]; linarith
    · rcases hy.2 with h4 | h4
      · left; exact mul_ne_zero h3.ne' h4
      · right; have := mul_pos h3 h4; linarith

theorem hturn_Om {x : B →₀ ℝ} (hx : IsCh M x) (i : B) (t : unitInterval) : hturn cs x i t ∈ Om cs i := by
  have h1 := Real.cos_le_one (Real.pi * t)
  have h2 := Real.neg_one_le_cos (Real.pi * t)
  constructor
  · intro u hu h
    unfold hturn; rw [ro_to]
    have := wallpt cs hx hu h (c := 1 - Real.cos (Real.pi * t)) (by linarith) (by linarith)
    have e : x + ((Real.cos (Real.pi * t) - 1) * β (simpleRoot i) x) • (simpleRoot i : B →₀ ℝ) = x - ((1 - Real.cos (Real.pi * t)) * β (simpleRoot i) x) • simpleRoot i := by
      module
    simp only [e]; exact this
  · unfold hturn; rw [ro_to, io_to]
    simp only [map_add, map_smul, form_self, smul_eq_mul, mul_one]
    have hp := hx i
    by_cases hc : Real.cos (Real.pi * t) = 0
    · right
      have h3 : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1) (by nlinarith [Real.pi_pos, t.2.2])
      have h4 := Real.sin_sq_add_cos_sq (Real.pi * t)
      rw [hc] at h4
      have h5 : Real.sin (Real.pi * t) ≠ 0 := fun h => by rw [h] at h4; norm_num at h4
      exact mul_pos (lt_of_le_of_ne h3 h5.symm) hp
    · left
      have : β (simpleRoot i) x + (Real.cos (Real.pi * t) - 1) * β (simpleRoot i) x = Real.cos (Real.pi * t) * β (simpleRoot i) x := by ring
      rw [this]; exact mul_ne_zero hc hp.ne'

theorem hturn_0 (x : B →₀ ℝ) (i : B) : hturn cs x i 0 = toVC cs (x, 0) := by simp [hturn]

theorem hturn_1 (x : B →₀ ℝ) (i : B) : hturn cs x i 1 = cs.simple i • toVC cs (x, 0) := by
  rw [smul_toVC]
  have h : CLSTAB.act cs (cs.simple i) (x, 0) = (σ (cs.simple i) x, σ (cs.simple i) 0) := rfl
  rw [h, map_zero, simple_app]
  simp only [hturn, mul_one, Real.cos_pi, Real.sin_pi, zero_mul, zero_smul]
  congr 2
  module

/-- each point has a translate over the closed chamber -/
theorem ex_closed (e : VC cs) : ∃ w : W, ∀ i, 0 ≤ ro cs (simpleRoot i) (w • e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  obtain ⟨w, hw⟩ := F9.Glue.exists_mem_closedChamber cs v.1
  exact ⟨w, fun i => by rw [smul_toVC, ro_to]; exact hw i⟩

/-- two translates over the closed chamber have the same real part, and they differ by a product of reflections in the walls of this real part -/
theorem closed_word {e : VC cs} {w : W} (h : ∀ i, 0 ≤ ro cs (simpleRoot i) e) (h' : ∀ i, 0 ≤ ro cs (simpleRoot i) (w • e)) :
    ∃ l : List B, (∀ i ∈ l, ro cs (simpleRoot i) e = 0) ∧ cs.wordProd l = w := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  have h1 : v.1 ∈ F9.closedChamber M := fun i => by have := h i; rwa [ro_to] at this
  have h2 : F9.CoxeterSystem.geometricRepresentation cs w v.1 ∈ F9.closedChamber M := fun i => by have := h' i; rw [smul_toVC, ro_to] at this; exact this
  have h3 := (F9.Glue.fix_iff_mem_parabolic cs h1 w).1 (F9.Glue.eq_of_mem_closedChamber cs h1 h2)
  obtain ⟨l, h4, h5⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq cs).1 h3
  exact ⟨l, fun i hi => by rw [ro_to]; exact h4 i hi, h5⟩

/-- a reflection in a wall of `e` keeps the real parts of the forms -/
theorem wall_fix {e : VC cs} {i : B} (h : ro cs (simpleRoot i) e = 0) (u : B →₀ ℝ) : ro cs u (cs.simple i • e) = ro cs u e := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [ro_to] at h
  rw [smul_toVC, ro_to, ro_to]
  show β u (σ (cs.simple i) v.1) = _
  rw [simple_app, h]; simp

end Geo

end CLSHEET

namespace CLSHEET

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

section Lift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

open Classical in
/-- the orbit map on the whole of `V_ℂ`, with a dummy value at the points that are not regular -/
noncomputable def ocx (d : Orb cs) (y : VC cs) : Orb cs := if h : y ∈ Reg cs then oc cs ⟨y, h⟩ else d

variable {cs} {d : Orb cs}

theorem ocx_eq {y : VC cs} (h : y ∈ Reg cs) : ocx cs d y = oc cs ⟨y, h⟩ := dite_eq_left h

theorem ocx_cont : ContinuousOn (ocx cs d) (Reg cs) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (oc_cont cs).congr fun y => (ocx_eq y.2).symm

theorem ocx_smul (w : W) (y : VC cs) : ocx cs d (w • y) = ocx cs d y := by
  by_cases h : y ∈ Reg cs
  · rw [ocx_eq h, ocx_eq (reg_smul cs w h)]
    exact (oc_eq cs).2 ⟨w, rfl⟩
  · unfold ocx
    rw [dite_eq_right h, dite_eq_right fun h1 => h ((reg_smul_iff cs w y).1 h1)]

variable {E : Type} [TopologicalSpace E] {p : E → Orb cs}

/-- `τ` is a lift of the orbit map on `U` -/
def Lft (d : Orb cs) (p : E → Orb cs) (U : Set (VC cs)) (τ : VC cs → E) : Prop := ContinuousOn τ U ∧ ∀ y ∈ U, p (τ y) = ocx cs d y

theorem Lft.mono {U V : Set (VC cs)} {τ : VC cs → E} (h : Lft d p U τ) (hV : V ⊆ U) : Lft d p V τ := ⟨h.1.mono hV, fun y hy => h.2 y (hV hy)⟩

/-- the translate of a lift is a lift -/
theorem Lft.tr {U : Set (VC cs)} {τ : VC cs → E} (h : Lft d p U τ) (w : W) : Lft d p {y | w • y ∈ U} fun y => τ (w • y) :=
  ⟨h.1.comp (cont_smul cs w).continuousOn fun y hy => hy, fun y hy => by rw [h.2 _ hy, ocx_smul]⟩

/-- two lifts on a connected set that agree at a point agree -/
theorem Lft.uniq (hp : IsCoveringMap p) {U : Set (VC cs)} (hU : IsPreconnected U) {τ τ' : VC cs → E} (h : Lft d p U τ) (h' : Lft d p U τ') {y : VC cs} (hy : y ∈ U) (e : τ y = τ' y) : ∀ y ∈ U, τ y = τ' y :=
  fun y' hy' => hp.eqOn_of_comp_eqOn hU h.1 h'.1 (fun z hz => (h.2 z hz).trans (h'.2 z hz).symm) hy e hy'

instance : LocallyPathConnectedSpace (VC cs) := inferInstanceAs (LocallyPathConnectedSpace ((B → ℝ) × (B → ℝ)))

/-- lifts exist on open star-shaped sets of regular points -/
theorem Lft.ex (hp : IsCoveringMap p) {U : Set (VC cs)} (hUo : IsOpen U) {c : VC cs} (hs : StarConvex ℝ c U) (hUR : U ⊆ Reg cs) {y : VC cs} (hy : y ∈ U) {s : E} (h : p s = ocx cs d y) :
    ∃ τ, Lft d p U τ ∧ τ y = s := by
  classical
  have : ContractibleSpace U := hs.contractibleSpace ⟨y, hy⟩
  have : LocallyPathConnectedSpace U := hUo.locallyPathConnectedSpace
  let f : C(U, Orb cs) := ⟨fun z => ocx cs d z.1, continuousOn_iff_continuous_domRestrict.1 (ocx_cont.mono hUR)⟩
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hp.existsUnique_continuousMap_lifts f ⟨y, hy⟩ s h
  let g : VC cs → E := fun z => if hz : z ∈ U then F ⟨z, hz⟩ else s
  have hg : ∀ z (hz : z ∈ U), g z = F ⟨z, hz⟩ := fun z hz => dite_eq_left hz
  refine ⟨g, ⟨?_, fun z hz => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun z => (hg z.1 z.2).symm
  · rw [hg z hz]; exact congrFun h2 ⟨z, hz⟩
  · rw [hg y hy]; exact h1

/-- small convex neighbourhoods -/
theorem cnv {z : VC cs} {P : VC cs → Prop} (h : ∀ᶠ y in 𝓝 z, P y) : ∃ U : Set (VC cs), IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧ ∀ y ∈ U, P y := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ y : (B → ℝ) × (B → ℝ) in 𝓝 z, P y from h)
  exact ⟨(Metric.ball (α := (B → ℝ) × (B → ℝ)) z ε : Set ((B → ℝ) × (B → ℝ))), (Metric.isOpen_ball : IsOpen (Metric.ball (α := (B → ℝ) × (B → ℝ)) z ε)), (convex_ball (E := (B → ℝ) × (B → ℝ)) z ε), Metric.mem_ball_self (α := (B → ℝ) × (B → ℝ)) hε, h1⟩

theorem CT_tr_convex (w : W) : Convex ℝ {y : VC cs | w • y ∈ CT cs} := (CT_convex cs).linear_preimage (rho cs w)

/-- `z + ε v` is in a neighbourhood of `z` for small `ε > 0` -/
theorem push {z v : VC cs} {U : Set (VC cs)} (hU : U ∈ 𝓝 z) : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • v ∈ U := by
  have h : Continuous fun t : ℝ => z + t • v := by fun_prop
  have h1 := h.tendsto 0
  simp only [zero_smul, add_zero] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually hU

/-- the points of the closed chamber are limits of points of the open chamber -/
theorem push_CT {z e : VC cs} (hz : ∀ i, 0 ≤ ro cs (simpleRoot i) z) (he : e ∈ CT cs) {t : ℝ} (ht : 0 < t) : z + t • e ∈ CT cs := fun i => by
  rw [map_add, map_smul, smul_eq_mul]; have := mul_pos ht (he i); linarith [hz i]

variable (hp : IsCoveringMap p) {x : B →₀ ℝ} (hx : IsCh M x) {s₀ : E} (hs₀ : p s₀ = ocx cs d (toVC cs (x, 0)))

include hx in
theorem base_CT : toVC cs (x, 0) ∈ CT cs := fun i => by rw [ro_to]; exact hx i

/-- **the lift on the region of a half turn**: `σ₀` on the chamber and `σ₀ ∘ s_i` on the other side of the wall -/
theorem half_lift (hp : IsCoveringMap p) (hpc : Continuous p) (hx : IsCh M x) (hs₀ : p s₀ = ocx cs d (toVC cs (x, 0))) (hH : HalfClosed cs ⟨p, hpc⟩ x s₀) {σ₀ : VC cs → E} (h0 : Lft d p (CT cs) σ₀) (h0' : σ₀ (toVC cs (x, 0)) = s₀) (i : B) :
    ∃ θ, Lft d p (Om cs i) θ ∧ (∀ y ∈ CT cs, θ y = σ₀ y) ∧ ∀ y, cs.simple i • y ∈ CT cs → θ y = σ₀ (cs.simple i • y) := by
  obtain ⟨c, hc, hstar⟩ := Om_star cs hx i
  have hxC := base_CT (cs := cs) hx
  have hxO := CT_Om cs i hxC
  obtain ⟨θ, h1, h2⟩ := Lft.ex hp (Om_open cs i) hstar (Om_reg cs i) hxO hs₀
  refine ⟨θ, h1, (h1.mono (CT_Om cs i)).uniq hp (CT_convex cs).isPreconnected h0 hxC (h2.trans h0'.symm), ?_⟩
  obtain ⟨h, γ, a1, a2, a3, a4⟩ := hH i
  have hmem : ∀ t : unitInterval, (h t).1 ∈ Om cs i := fun t => by rw [a1]; exact hturn_Om cs hx i t
  let Γ : C(unitInterval, E) := ⟨fun t => θ (h t).1, h1.1.comp_continuous (continuous_subtype_val.comp h.continuous) hmem⟩
  have b0 : (h 0).1 = toVC cs (x, 0) := by rw [a1]; exact hturn_0 cs x i
  have b1 : (h 1).1 = cs.simple i • toVC cs (x, 0) := by rw [a1]; exact hturn_1 cs x i
  have b2 : Γ 0 = s₀ := by show θ (h 0).1 = s₀; rw [b0, h2]
  have b3 : p ∘ Γ = ((⟨oc cs, oc_cont cs⟩ : C(Reg cs, Orb cs)).comp h) := funext fun t => by
    show p (θ (h t).1) = oc cs (h t)
    rw [h1.2 _ (hmem t), ocx_eq (h t).2]
  have e1 : ((⟨p, hpc⟩ : C(E, Orb cs)).comp γ) 0 = p s₀ := by show p (γ 0) = _; rw [a2]
  have e2 : ((⟨oc cs, oc_cont cs⟩ : C(Reg cs, Orb cs)).comp h) 0 = p s₀ := by rw [← b3]; show p (Γ 0) = _; rw [b2]
  have b4 := hp.liftPath_apply_one_eq_of_homotopicRel a4 s₀ e1 e2
  rw [← (hp.eq_liftPath_iff' (Γ := γ) (γ_0 := e1)).2 ⟨rfl, a2⟩, ← (hp.eq_liftPath_iff' (Γ := Γ) (γ_0 := e2)).2 ⟨b3, b2⟩, a3] at b4
  have b5 : θ (cs.simple i • toVC cs (x, 0)) = s₀ := by rw [← b1]; exact b4.symm
  have c1 : Lft d p {y : VC cs | cs.simple i • y ∈ CT cs} θ := h1.mono fun y hy => (side_Om cs hy).1
  have c2 : cs.simple i • cs.simple i • toVC cs (x, 0) = toVC cs (x, 0) := by rw [← mul_smul, cs.simple_mul_simple_self, one_smul]
  exact c1.uniq hp (CT_tr_convex _).isPreconnected (h0.tr (cs.simple i)) (y := cs.simple i • toVC cs (x, 0)) (by show cs.simple i • cs.simple i • toVC cs (x, 0) ∈ CT cs; rw [c2]; exact hxC) (by rw [c2, b5, h0'])

/-- **one wall**: a lift on a convex set that is `σ₀` on the chamber is `σ₀ ∘ s_i` on the other side of a wall `i` of the point `z` -/
theorem adj (hp : IsCoveringMap p) (hx : IsCh M x) {σ₀ : VC cs → E} {i : B} {θ : VC cs → E} (t1 : Lft d p (Om cs i) θ) (t2 : ∀ y ∈ CT cs, θ y = σ₀ y) (t3 : ∀ y, cs.simple i • y ∈ CT cs → θ y = σ₀ (cs.simple i • y))
    (h0 : Lft d p (CT cs) σ₀) {U : Set (VC cs)} (hUo : IsOpen U) (hU : Convex ℝ U) (hUR : U ⊆ Reg cs) {z : VC cs} (hz : z ∈ U) (hz0 : ∀ j, 0 ≤ ro cs (simpleRoot j) z) (hzi : ro cs (simpleRoot i) z = 0)
    {τ : VC cs → E} (hτ : Lft d p U τ) (h : ∀ y ∈ U, y ∈ CT cs → τ y = σ₀ y) : ∀ y ∈ U, cs.simple i • y ∈ CT cs → τ y = σ₀ (cs.simple i • y) := by
  have hs : ∀ y : VC cs, cs.simple i • cs.simple i • y = y := fun y => by rw [← mul_smul, cs.simple_mul_simple_self, one_smul]
  let v : VC cs := toVC cs (x - (1 * β (simpleRoot i) x) • simpleRoot i, 0)
  have v1 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u v := fun u hu hne => by rw [ro_to]; exact wallpt cs hx hu hne zero_le_one one_le_two
  have v2 : ro cs (simpleRoot i) v = 0 := by rw [ro_to, map_sub, map_smul, form_self]; simp
  have v3 : io cs (simpleRoot i) v = 0 := by rw [io_to]; simp
  obtain ⟨t, h1, ht⟩ := ((push (v := v) (hUo.mem_nhds hz)).and self_mem_nhdsWithin).exists
  have ht' : (0 : ℝ) < t := ht
  set z1 := z + t • v
  have w1 : ro cs (simpleRoot i) z1 = 0 := by rw [map_add, map_smul, v2, hzi]; simp
  have w2 : io cs (simpleRoot i) z1 ≠ 0 := by rw [map_add, map_smul, v3]; simpa using io_ne cs (hUR hz) hzi
  have hz0' : ∀ u ∈ positiveRoots cs, 0 ≤ ro cs u z := fun u hu => by
    rw [ro_expand]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hu.2 j) (hz0 j)
  have w3 : ∀ u ∈ positiveRoots cs, u ≠ simpleRoot i → 0 < ro cs u z1 := fun u hu hne => by
    rw [map_add, map_smul, smul_eq_mul]; have := mul_pos ht' (v1 u hu hne); linarith [hz0' u hu]
  obtain ⟨V, Θ, hVo, hz1V, k1, k2, k3⟩ : ∃ (V : Set (VC cs)) (Θ : VC cs → E), IsOpen V ∧ z1 ∈ V ∧ Lft d p V Θ ∧ (∀ y ∈ CT cs, Θ y = σ₀ y) ∧ ∀ y, cs.simple i • y ∈ CT cs → Θ y = σ₀ (cs.simple i • y) := by
    rcases lt_or_gt_of_ne w2 with h2 | h2
    · refine ⟨{y | cs.simple i • y ∈ Om cs i}, fun y => θ (cs.simple i • y), (Om_open cs i).preimage (cont_smul cs _), ⟨fun u hu hne => ?_, Or.inr ?_⟩, t1.tr _, fun y hy => ?_, fun y hy => t2 _ hy⟩
      · rw [wall_fix cs w1]; exact w3 u hu hne
      · rw [io_smul, simple_inv, simple_neg]
        have : io cs (-(simpleRoot i : B →₀ ℝ)) z1 = -io cs (simpleRoot i) z1 := by unfold io; simp
        rw [this]; linarith
      · have := t3 (cs.simple i • y) (by rw [hs]; exact hy)
        rwa [hs] at this
    · exact ⟨Om cs i, θ, Om_open cs i, ⟨w3, Or.inr h2⟩, t1, t2, t3⟩
  obtain ⟨N, hNo, hNc, hzN, hN⟩ := cnv (Filter.Eventually.and (hUo.mem_nhds h1) (hVo.mem_nhds hz1V))
  have hN1 : N ⊆ U := fun y hy => (hN y hy).1
  have hN2 : N ⊆ V := fun y hy => (hN y hy).2
  have w4 : ∀ j, 0 ≤ ro cs (simpleRoot j) z1 := fun j => by
    by_cases hj : j = i
    · rw [hj, w1]
    · exact (w3 _ (simple_pos cs j) (simple_ne hj)).le
  obtain ⟨r, r1, hr⟩ := ((push (v := toVC cs (x, 0)) (hNo.mem_nhds hzN)).and self_mem_nhdsWithin).exists
  have r2 := push_CT w4 (base_CT (cs := cs) hx) hr
  have m1 := (hτ.mono hN1).uniq hp hNc.isPreconnected (k1.mono hN2) r1 (by rw [h _ (hN1 r1) r2, k2 _ r2])
  have r3 : cs.simple i • z1 ∈ {y : VC cs | cs.simple i • y ∈ N} := by show cs.simple i • cs.simple i • z1 ∈ N; rw [hs]; exact hzN
  obtain ⟨q, q1, hq⟩ := ((push (v := toVC cs (x, 0)) ((hNo.preimage (cont_smul cs (cs.simple i))).mem_nhds r3)).and self_mem_nhdsWithin).exists
  have q2 : cs.simple i • z1 + q • toVC cs (x, 0) ∈ CT cs := push_CT (fun j => by rw [wall_fix cs w1]; exact w4 j) (base_CT (cs := cs) hx) hq
  set y2 := cs.simple i • (cs.simple i • z1 + q • toVC cs (x, 0))
  have q3 : cs.simple i • y2 ∈ CT cs := by show cs.simple i • cs.simple i • (cs.simple i • z1 + q • toVC cs (x, 0)) ∈ CT cs; rw [hs]; exact q2
  have q4 : y2 ∈ N := q1
  have m2 := ((hτ.mono Set.inter_subset_left).uniq hp (hU.inter (CT_tr_convex (cs.simple i))).isPreconnected ((h0.tr (cs.simple i)).mono Set.inter_subset_right) (y := y2) ⟨hN1 q4, q3⟩ (by rw [m1 _ q4, k3 _ q3]))
  exact fun y hy hy' => m2 y ⟨hy, hy'⟩

end Lift

end CLSHEET

namespace CLSHEET

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLMAXI

section Sect

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {d : Orb cs}

variable {E : Type} [TopologicalSpace E] {p : E → Orb cs} {x : B →₀ ℝ} {σ₀ : VC cs → E}

/-- the lifts on the regions of the half turns -/
def HL (cs : CoxeterSystem M W) (d : Orb cs) (p : E → Orb cs) (σ₀ : VC cs → E) : Prop :=
  ∀ i, ∃ θ, Lft d p (Om cs i) θ ∧ (∀ y ∈ CT cs, θ y = σ₀ y) ∧ ∀ y, cs.simple i • y ∈ CT cs → θ y = σ₀ (cs.simple i • y)

theorem word_fix {z : VC cs} : ∀ (l : List B), (∀ i ∈ l, ro cs (simpleRoot i) z = 0) → ∀ u, ro cs u (cs.wordProd l • z) = ro cs u z
  | [], _, u => by rw [cs.wordProd_nil, one_smul]
  | i :: l, h, u => by
    have ih := word_fix l fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [cs.wordProd_cons, mul_smul, wall_fix cs (by rw [ih]; exact h i List.mem_cons_self), ih]

/-- **the walls of one point**: products of reflections in the walls of `z` -/
theorem chain (hp : IsCoveringMap p) (hx : IsCh M x) (h0 : Lft d p (CT cs) σ₀) (hL : HL cs d p σ₀) {U : Set (VC cs)} (hUo : IsOpen U) (hU : Convex ℝ U) (hUR : U ⊆ Reg cs) {z : VC cs} (hz : z ∈ U)
    (hz0 : ∀ j, 0 ≤ ro cs (simpleRoot j) z) {τ : VC cs → E} (hτ : Lft d p U τ) (h : ∀ y ∈ U, y ∈ CT cs → τ y = σ₀ y) :
    ∀ (l : List B), (∀ i ∈ l, ro cs (simpleRoot i) z = 0) → ∀ y ∈ U, cs.wordProd l • y ∈ CT cs → τ y = σ₀ (cs.wordProd l • y)
  | [], _, y, hy, hy' => by rw [cs.wordProd_nil, one_smul] at hy' ⊢; exact h y hy hy'
  | i :: l, hl, y, hy, hy' => by
    have hl' : ∀ j ∈ l, ro cs (simpleRoot j) z = 0 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have ih := chain hp hx h0 hL hUo hU hUR hz hz0 hτ h l hl'
    set v := cs.wordProd l with hv
    have hf := word_fix l hl'
    obtain ⟨θ, t1, t2, t3⟩ := hL i
    have hvv : ∀ y : VC cs, v⁻¹ • v • y = y := fun y => inv_smul_smul v y
    have key := adj (cs := cs) hp hx t1 t2 t3 h0 (U := {y | v⁻¹ • y ∈ U}) (hUo.preimage (cont_smul cs _)) (hU.linear_preimage (rho cs v⁻¹)) (fun y hy => (reg_smul_iff cs v⁻¹ y).1 (hUR hy)) (z := v • z)
      (by show v⁻¹ • v • z ∈ U; rw [hvv]; exact hz) (fun j => by rw [hf]; exact hz0 j) (by rw [hf]; exact hl i List.mem_cons_self) (hτ.tr v⁻¹) (fun y hy hy' => by
        have := ih (v⁻¹ • y) hy (by rw [smul_inv_smul]; exact hy')
        rwa [smul_inv_smul] at this) (v • y) (by show v⁻¹ • v • y ∈ U; rw [hvv]; exact hy) (by rw [← mul_smul, ← cs.wordProd_cons]; exact hy')
    rw [hvv, ← mul_smul, ← cs.wordProd_cons] at key
    exact key

/-- `(U, τ)` is a chart of the section near `z`: `U` is a convex open set of regular points, `τ` a lift on `U`, and `τ` is the translate of `σ₀` on each chamber that meets `U` -/
def Ch (d : Orb cs) (p : E → Orb cs) (σ₀ : VC cs → E) (z : VC cs) (U : Set (VC cs)) (τ : VC cs → E) : Prop :=
  IsOpen U ∧ Convex ℝ U ∧ z ∈ U ∧ U ⊆ Reg cs ∧ Lft d p U τ ∧ ∀ (w : W), ∀ y ∈ U, w • y ∈ CT cs → τ y = σ₀ (w • y)

/-- near each point there are points of a translate of the chamber -/
theorem near_ch (hx : IsCh M x) (z : VC cs) {U : Set (VC cs)} (hU : U ∈ 𝓝 z) : ∃ w : W, (∀ i, 0 ≤ ro cs (simpleRoot i) (w • z)) ∧ ∃ y ∈ U, w • y ∈ CT cs := by
  obtain ⟨w, hw⟩ := ex_closed cs z
  have h1 : {y : VC cs | w⁻¹ • y ∈ U} ∈ 𝓝 (w • z) := (cont_smul cs w⁻¹).tendsto (w • z) (by rw [inv_smul_smul]; exact hU)
  obtain ⟨t, h2, ht⟩ := ((push (v := toVC cs (x, 0)) h1).and self_mem_nhdsWithin).exists
  exact ⟨w, hw, w⁻¹ • (w • z + t • toVC cs (x, 0)), h2, by rw [smul_inv_smul]; exact push_CT hw (base_CT (cs := cs) hx) ht⟩

theorem ch_ex (hp : IsCoveringMap p) (hx : IsCh M x) (h0 : Lft d p (CT cs) σ₀) (hL : HL cs d p σ₀) {z : VC cs} (hz : z ∈ Reg cs) : ∃ U τ, Ch d p σ₀ z U τ := by
  have h1 : ∀ᶠ y in 𝓝 z, y ∈ Reg cs ∧ ∀ w : W, w • y ∈ CT cs → ∀ i, 0 ≤ ro cs (simpleRoot i) (w • z) := by
    refine Filter.Eventually.and ((isOpen_reg cs).mem_nhds hz) (eventually_all.2 fun w => ?_)
    by_cases h : ∀ i, 0 ≤ ro cs (simpleRoot i) (w • z)
    · exact Filter.Eventually.of_forall fun y _ => h
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hc : Continuous fun y : VC cs => ro cs (simpleRoot i) (w • y) := (ro_cont cs _).comp (cont_smul cs w)
      filter_upwards [(hc.tendsto z).eventually (gt_mem_nhds hi)] with y hy h
      exact absurd (h i) (not_lt.2 hy.le)
  obtain ⟨U, hUo, hU, hzU, h2⟩ := cnv h1
  have hUR : U ⊆ Reg cs := fun y hy => (h2 y hy).1
  obtain ⟨w₁, hw₁, y₁, hy₁, hy₁'⟩ := near_ch hx z (hUo.mem_nhds hzU)
  obtain ⟨τ, hτ, e1⟩ := Lft.ex hp hUo (hU.starConvex hzU) hUR hy₁ (s := σ₀ (w₁ • y₁)) (by rw [h0.2 _ hy₁', ocx_smul])
  refine ⟨U, τ, hUo, hU, hzU, hUR, hτ, fun w y hy hwy => ?_⟩
  have b1 : Lft d p {y : VC cs | w₁⁻¹ • y ∈ U} fun y => τ (w₁⁻¹ • y) := hτ.tr w₁⁻¹
  have b2 : Convex ℝ {y : VC cs | w₁⁻¹ • y ∈ U} := hU.linear_preimage (rho cs w₁⁻¹)
  have b3 : ∀ y ∈ {y : VC cs | w₁⁻¹ • y ∈ U}, y ∈ CT cs → τ (w₁⁻¹ • y) = σ₀ y := fun y hy hy' =>
    (b1.mono Set.inter_subset_left).uniq hp (b2.inter (CT_convex cs)).isPreconnected (h0.mono Set.inter_subset_right) (y := w₁ • y₁) ⟨by show w₁⁻¹ • w₁ • y₁ ∈ U; rw [inv_smul_smul]; exact hy₁, hy₁'⟩
      (by rw [inv_smul_smul, e1]) y ⟨hy, hy'⟩
  have b4 : (w * w₁⁻¹) • w₁ • z = w • z := by rw [mul_smul, inv_smul_smul]
  obtain ⟨l, l1, l2⟩ := closed_word cs (e := w₁ • z) (w := w * w₁⁻¹) hw₁ (by rw [b4]; exact (h2 y hy).2 w hwy)
  have b5 : (w * w₁⁻¹) • w₁ • y = w • y := by rw [mul_smul, inv_smul_smul]
  have key := chain hp hx h0 hL (hUo.preimage (cont_smul cs w₁⁻¹)) b2 (fun y hy => (reg_smul_iff cs w₁⁻¹ y).1 (hUR hy)) (z := w₁ • z) (by show w₁⁻¹ • w₁ • z ∈ U; rw [inv_smul_smul]; exact hzU) hw₁ b1 b3 l l1 (w₁ • y)
    (by show w₁⁻¹ • w₁ • y ∈ U; rw [inv_smul_smul]; exact hy) (by rw [l2, b5]; exact hwy)
  rw [l2, b5, inv_smul_smul] at key
  exact key

/-- two charts agree -/
theorem ch_uniq (hp : IsCoveringMap p) (hx : IsCh M x) {z z' : VC cs} {U U' : Set (VC cs)} {τ τ' : VC cs → E} (h : Ch d p σ₀ z U τ) (h' : Ch d p σ₀ z' U' τ') {y : VC cs} (hy : y ∈ U) (hy' : y ∈ U') : τ y = τ' y := by
  obtain ⟨a1, a2, -, -, a5, a6⟩ := h
  obtain ⟨b1, b2, -, -, b5, b6⟩ := h'
  obtain ⟨w, -, y1, hy1, hw⟩ := near_ch hx y ((a1.inter b1).mem_nhds ⟨hy, hy'⟩)
  exact (a5.mono Set.inter_subset_left).uniq hp (a2.inter b2).isPreconnected (b5.mono Set.inter_subset_right) hy1 (by rw [a6 w y1 hy1.1 hw, b6 w y1 hy1.2 hw]) y ⟨hy, hy'⟩

/-- **the section**: if all half turns are closed in `E`, the covering has a section through `s₀` -/
theorem section_ex (hp : IsCoveringMap p) (hx : IsCh M x) {s₀ : E} (h0 : Lft d p (CT cs) σ₀) (h0' : σ₀ (toVC cs (x, 0)) = s₀) (hL : HL cs d p σ₀) :
    ∃ S : Orb cs → E, Continuous S ∧ (∀ u, p (S u) = u) ∧ ∀ e : Reg cs, e.1 = toVC cs (x, 0) → S (oc cs e) = s₀ := by
  choose U τ hC using fun z : Reg cs => ch_ex hp hx h0 hL z.2
  let f : Reg cs → E := fun z => τ z z.1
  have hf : ∀ z z' : Reg cs, z'.1 ∈ U z → f z' = τ z z'.1 := fun z z' h => ch_uniq hp hx (hC z') (hC z) (hC z').2.2.1 h
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => by
    have h1 : ContinuousAt (fun z' : Reg cs => τ z z'.1) z := ((hC z).2.2.2.2.1.1.continuousAt ((hC z).1.mem_nhds (hC z).2.2.1)).comp continuous_subtype_val.continuousAt
    refine h1.congr ?_
    filter_upwards [(continuous_subtype_val.tendsto z).eventually ((hC z).1.mem_nhds (hC z).2.2.1)] with z' h2
    exact (hf z z' h2).symm
  have hfw : ∀ (w : W) (z : Reg cs), f (w • z) = f z := fun w z => by
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC z
    have h1 : Ch d p σ₀ (w • z.1) {y | w⁻¹ • y ∈ U z} fun y => τ z (w⁻¹ • y) :=
      ⟨c1.preimage (cont_smul cs _), c2.linear_preimage (rho cs w⁻¹), by show w⁻¹ • w • z.1 ∈ U z; rw [inv_smul_smul]; exact c3, fun y hy => (reg_smul_iff cs w⁻¹ y).1 (c4 hy), c5.tr w⁻¹, fun w' y hy hw' => by
        have := c6 (w' * w) (w⁻¹ • y) hy (by rw [mul_smul, smul_inv_smul]; exact hw')
        rwa [mul_smul, smul_inv_smul] at this⟩
    have h2 := ch_uniq hp hx (hC (w • z)) h1 (hC (w • z)).2.2.1 h1.2.2.1
    show τ (w • z) (w • z).1 = _
    refine h2.trans ?_
    show τ z (w⁻¹ • w • z.1) = _
    rw [inv_smul_smul]
  let S : Orb cs → E := Quotient.lift f fun a b h => by
    obtain ⟨w, hw⟩ := (MulAction.orbitRel_apply.1 h)
    rw [← hw]; exact hfw w b
  have hS : ∀ e, S (oc cs e) = f e := fun e => rfl
  refine ⟨S, (oc_quot cs).isQuotientMap.continuous_iff.2 hfc, fun u => ?_, fun e he => ?_⟩
  · obtain ⟨e, rfl⟩ := oc_surj cs u
    rw [hS]; show p (τ e e.1) = _
    rw [(hC e).2.2.2.2.1.2 _ (hC e).2.2.1, ocx_eq e.2]
  · rw [hS]
    have h1 := (hC e).2.2.2.2.2 1 e.1 (hC e).2.2.1 (by rw [one_smul, he]; exact base_CT (cs := cs) hx)
    show τ e e.1 = s₀
    rw [h1, one_smul, he, h0']

/-- **the half turns generate, in the language of coverings** -/
theorem half_inj [PreconnectedSpace E] (hp : IsCoveringMap p) (hpc : Continuous p) (hx : IsCh M x) {s₀ : E} (hs₀ : ∀ e : Reg cs, e.1 = toVC cs (x, 0) → p s₀ = oc cs e) (hH : HalfClosed cs ⟨p, hpc⟩ x s₀) : Function.Injective p := by
  have hxC := base_CT (cs := cs) hx
  let e0 : Reg cs := ⟨toVC cs (x, 0), CT_reg cs hxC⟩
  let d := oc cs e0
  have h1 : p s₀ = ocx cs d (toVC cs (x, 0)) := by rw [ocx_eq (CT_reg cs hxC)]; exact hs₀ e0 rfl
  obtain ⟨σ₀, h0, h0'⟩ := Lft.ex hp (CT_open cs) ((CT_convex cs).starConvex hxC) (CT_reg cs) hxC h1
  obtain ⟨S, s1, s2, s3⟩ := section_ex hp hx h0 h0' fun i => half_lift hp hpc hx h1 hH h0 h0' i
  have h2 : S ∘ p = id := hp.eq_of_comp_eq (s1.comp hpc) continuous_id (funext fun s => s2 (p s)) s₀ (by
    show S (p s₀) = s₀; rw [hs₀ e0 rfl]; exact s3 e0 rfl)
  exact Function.LeftInverse.injective (g := S) fun s => congrFun h2 s

end Sect

end CLSHEET
