/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step70.Ncp
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step13.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step59.BaseApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The stabiliser of a point acts simply transitively on its positive systems

HAND PROOF. Let `x` be a vector, and let `y`, `y'` be vectors that are not orthogonal to any root `β` with `B(β, x) = 0`. The theorem says that
exactly one element `g` fixes `x` and has, for each root `β` orthogonal to `x`, `B(g β, y') > 0` exactly when `B(β, y) > 0`. There are finitely many
roots, so for a small `ε > 0` the vectors `p = x + ε y` and `p' = x + ε y'` are not orthogonal to any root, and for a root that is not orthogonal to
`x` the sign on `p` and `p'` is the sign on `x`. Move `p` and `p'` into the open chamber with elements `w`, `w'`. For small `ε` they also move `x`
into the closed chamber, so `w x = w' x`, because the closed chamber meets each orbit in one point. Then `g = w'⁻¹ w` fixes `x` and carries the
positive roots of `p` to those of `p'`. If `g'` is another such element, then `w' g' w⁻¹` sends positive roots to positive roots, so it is the
identity.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F70.Para

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_positiveRoots_iff_form_pos [Fintype B] (cs : CoxeterSystem M W) {z : B →₀ ℝ}
    (hz : ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z) {β : B →₀ ℝ}
    (hβ : β ∈ F16.roots cs) :
    β ∈ F16.positiveRoots cs ↔ 0 < F16.CoxeterMatrix.geometricForm M β z := by
  classical
  have hexp : F16.CoxeterMatrix.geometricForm M β z =
      ∑ i, β i * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z := by
    conv_lhs => rw [← Finsupp.univ_sum_single β]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [F59.BaseApi.bh_single_eq_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hne : β ≠ 0 := F16.Glue.root_ne_zero cs hβ
  have hdich := F8.root_nonneg_or_nonpos cs β hβ
  constructor
  · rintro ⟨-, hnn⟩
    rw [hexp]
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finsupp.ext h)
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hnn j) (hz j).le) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_pos (lt_of_le_of_ne (hnn i) (Ne.symm hi)) (hz i)
  · intro hpos
    refine ⟨hβ, ?_⟩
    rcases hdich.1 with hnn | hnp
    · exact hnn
    · exfalso
      rw [hexp] at hpos
      have hle : ∑ i, β i * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) z ≤ 0 :=
        Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hnp j) (hz j).le)
      linarith

private theorem pert_sign {a b ε : ℝ} (hε : 0 < ε) (ha : a ≠ 0) (h : ε * |b| < |a|) :
    (0 < a + ε * b ↔ 0 < a) ∧ a + ε * b ≠ 0 := by
  have hb : |ε * b| < |a| := by rw [abs_mul, abs_of_pos hε]; exact h
  obtain ⟨h1, h2⟩ := abs_lt.mp hb
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ne_of_lt (by linarith)⟩
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨⟨fun _ => hpos, fun _ => by linarith⟩, ne_of_gt (by linarith)⟩

private theorem open_of_closed_regular (cs : CoxeterSystem M W) {p : B →₀ ℝ}
    (hp : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β p ≠ 0) (w : W)
    (hw : ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w p)) :
    ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w p) := by
  intro i
  refine lt_of_le_of_ne (hw i) (Ne.symm ?_)
  rw [F59.BaseApi.bh_form_sigma_right]
  exact hp _ (F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs i))

private theorem exists_small_eps [Fintype B] [Finite W] (cs : CoxeterSystem M W) (x y y' : B →₀ ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β y| < |F16.CoxeterMatrix.geometricForm M β x| ∧
      ε * |F16.CoxeterMatrix.geometricForm M β y'| < |F16.CoxeterMatrix.geometricForm M β x| := by
  classical
  have hR := F70.Ncp.roots_finite cs
  have htend : ∀ c : ℝ, Filter.Tendsto (fun ε : ℝ => ε * c) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    intro c
    have hc : Continuous (fun ε : ℝ => ε * c) := by fun_prop
    have h := hc.tendsto' 0 0 (zero_mul c)
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ β ∈ hR.toFinset,
      F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β y| < |F16.CoxeterMatrix.geometricForm M β x| ∧
      ε * |F16.CoxeterMatrix.geometricForm M β y'| < |F16.CoxeterMatrix.geometricForm M β x| := by
    rw [Filter.eventually_all_finset]
    intro β _
    by_cases hx : F16.CoxeterMatrix.geometricForm M β x = 0
    · exact Filter.Eventually.of_forall (fun _ h => absurd hx h)
    · have hpos : 0 < |F16.CoxeterMatrix.geometricForm M β x| := abs_pos.mpr hx
      filter_upwards [(htend |F16.CoxeterMatrix.geometricForm M β y|).eventually (gt_mem_nhds hpos),
        (htend |F16.CoxeterMatrix.geometricForm M β y'|).eventually (gt_mem_nhds hpos)]
        with ε h1 h2
      exact fun _ => ⟨h1, h2⟩
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨ε, hε1, hε2⟩ := (hev.and hpos).exists
  exact ⟨ε, hε2, fun β hβ hx => hε1 β (hR.mem_toFinset.mpr hβ) hx⟩

theorem stab_posSys_simply_transitive [Fintype B] [Finite W] (cs : CoxeterSystem M W) (x y y' : B →₀ ℝ)
    (hy : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
      F16.CoxeterMatrix.geometricForm M β y ≠ 0)
    (hy' : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
      F16.CoxeterMatrix.geometricForm M β y' ≠ 0) :
    ∃! g : W, F16.CoxeterSystem.geometricRepresentation cs g x = x ∧
      ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
        (0 < F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs g β) y' ↔
          0 < F16.CoxeterMatrix.geometricForm M β y) := by
  classical
  obtain ⟨ε, hε, hεS⟩ := exists_small_eps cs x y y'
  have hexpand : ∀ β v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M β (x + ε • v) =
      F16.CoxeterMatrix.geometricForm M β x + ε * F16.CoxeterMatrix.geometricForm M β v := by
    intro β v
    rw [map_add, map_smul, smul_eq_mul]
  have hmulpos : ∀ a : ℝ, 0 < ε * a ↔ 0 < a :=
    fun a => ⟨fun h => (pos_iff_pos_of_mul_pos h).mp hε, fun h => mul_pos hε h⟩
  have hoff : ∀ v : B →₀ ℝ, (∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β v| < |F16.CoxeterMatrix.geometricForm M β x|) →
      ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      (0 < F16.CoxeterMatrix.geometricForm M β (x + ε • v) ↔ 0 < F16.CoxeterMatrix.geometricForm M β x) ∧
        F16.CoxeterMatrix.geometricForm M β (x + ε • v) ≠ 0 := by
    intro v hv β hβ hx
    rw [hexpand]
    exact pert_sign hε hx (hv β hβ hx)
  have hon : ∀ v β : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M β x = 0 →
      F16.CoxeterMatrix.geometricForm M β (x + ε • v) = ε * F16.CoxeterMatrix.geometricForm M β v := by
    intro v β h
    rw [hexpand, h, zero_add]
  have hreg : ∀ v : B →₀ ℝ, (∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β v| < |F16.CoxeterMatrix.geometricForm M β x|) →
      (∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
        F16.CoxeterMatrix.geometricForm M β v ≠ 0) →
      ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β (x + ε • v) ≠ 0 := by
    intro v hv hv0 β hβ
    by_cases hx : F16.CoxeterMatrix.geometricForm M β x = 0
    · rw [hon v β hx]
      exact mul_ne_zero hε.ne' (hv0 β hβ hx)
    · exact (hoff v hv β hβ hx).2
  have hvy : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β y| < |F16.CoxeterMatrix.geometricForm M β x| :=
    fun β hβ hx => (hεS β hβ hx).1
  have hvy' : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β y'| < |F16.CoxeterMatrix.geometricForm M β x| :=
    fun β hβ hx => (hεS β hβ hx).2
  have hxc : ∀ v : B →₀ ℝ, (∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x ≠ 0 →
      ε * |F16.CoxeterMatrix.geometricForm M β v| < |F16.CoxeterMatrix.geometricForm M β x|) → ∀ u : W,
      (∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs u (x + ε • v))) →
      ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs u x) := by
    intro v hv u hu i
    have hu' := hu i
    rw [F59.BaseApi.bh_form_sigma_right] at hu' ⊢
    by_cases hx : F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs u⁻¹ (F16.simpleRoot i)) x = 0
    · exact hx.ge
    · exact ((hoff v hv _ (F16.Glue.geometricRepresentation_mem_roots cs _
        (F16.Glue.simpleRoot_mem_roots cs i)) hx).1.mp hu').le
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber cs (x + ε • y)
  obtain ⟨w', hw'⟩ := F8.exists_mem_closedChamber cs (x + ε • y')
  have hwo : ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w (x + ε • y)) :=
    open_of_closed_regular cs (hreg y hvy hy) w (fun i => hw i)
  have hwo' : ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
      (F16.CoxeterSystem.geometricRepresentation cs w' (x + ε • y')) :=
    open_of_closed_regular cs (hreg y' hvy' hy') w' (fun i => hw' i)
  have hxw := hxc y hvy w hwo
  have hxw' := hxc y' hvy' w' hwo'
  have hsame : F16.CoxeterSystem.geometricRepresentation cs w x =
      F16.CoxeterSystem.geometricRepresentation cs w' x := by
    have h := F8.eq_of_mem_closedChamber cs (x := F16.CoxeterSystem.geometricRepresentation cs w' x)
      (w := w * w'⁻¹) (fun i => hxw' i) (by
        show ∀ i, 0 ≤ F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
          (F16.CoxeterSystem.geometricRepresentation cs (w * w'⁻¹)
            (F16.CoxeterSystem.geometricRepresentation cs w' x))
        rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
        exact hxw)
    have h' : F16.CoxeterSystem.geometricRepresentation cs (w * w'⁻¹)
        (F16.CoxeterSystem.geometricRepresentation cs w' x) =
          F16.CoxeterSystem.geometricRepresentation cs w' x := h
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h'
    exact h'
  have hposw : ∀ β ∈ F16.roots cs, F16.CoxeterMatrix.geometricForm M β x = 0 →
      (0 < F16.CoxeterMatrix.geometricForm M β y ↔
        F16.CoxeterSystem.geometricRepresentation cs w β ∈ F16.positiveRoots cs) := by
    intro β hβ hx
    rw [F70.Para.mem_positiveRoots_iff_form_pos cs hwo (F16.Glue.geometricRepresentation_mem_roots cs w hβ),
      F16.Glue.geometricForm_geometricRepresentation, hon y β hx, hmulpos]
  have hfix : F16.CoxeterSystem.geometricRepresentation cs (w'⁻¹ * w) x = x := by
    rw [F16.Glue.geometricRepresentation_mul_apply, hsame, F16.Glue.geometricRepresentation_inv_apply_apply]
  refine ⟨w'⁻¹ * w, ⟨hfix, ?_⟩, ?_⟩
  · intro β hβ hx
    have hgβ : F16.CoxeterSystem.geometricRepresentation cs w'
        (F16.CoxeterSystem.geometricRepresentation cs (w'⁻¹ * w) β) =
          F16.CoxeterSystem.geometricRepresentation cs w β := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
    have hgx : F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs (w'⁻¹ * w) β) x = 0 := by
      conv_lhs => rw [← hfix]
      rw [F16.Glue.geometricForm_geometricRepresentation]
      exact hx
    rw [hposw β hβ hx, F70.Para.mem_positiveRoots_iff_form_pos cs hwo'
        (F16.Glue.geometricRepresentation_mem_roots cs w hβ), ← hgβ,
      F16.Glue.geometricForm_geometricRepresentation, hon y' _ hgx, hmulpos]
  · rintro g' ⟨hg'x, hg'⟩
    have hopen : ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
        (F16.CoxeterSystem.geometricRepresentation cs (w' * g') (x + ε • y)) := by
      intro i
      have hγ := F16.Glue.geometricRepresentation_mem_roots cs (w' * g')⁻¹ (F16.Glue.simpleRoot_mem_roots cs i)
      have hγx : F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs (w' * g')⁻¹ (F16.simpleRoot i)) x =
            F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
              (F16.CoxeterSystem.geometricRepresentation cs w' x) := by
        rw [← F59.BaseApi.bh_form_sigma_right, F16.Glue.geometricRepresentation_mul_apply, hg'x]
      rw [F59.BaseApi.bh_form_sigma_right]
      by_cases hx : F16.CoxeterMatrix.geometricForm M
          (F16.CoxeterSystem.geometricRepresentation cs (w' * g')⁻¹ (F16.simpleRoot i)) x = 0
      · rw [hon y _ hx, hmulpos, ← hg' _ hγ hx]
        have hδ : F16.CoxeterSystem.geometricRepresentation cs g'
            (F16.CoxeterSystem.geometricRepresentation cs (w' * g')⁻¹ (F16.simpleRoot i)) =
              F16.CoxeterSystem.geometricRepresentation cs w'⁻¹ (F16.simpleRoot i) := by
          rw [← F16.Glue.geometricRepresentation_mul_apply, show g' * (w' * g')⁻¹ = w'⁻¹ by group]
        rw [hδ, ← hmulpos]
        have hδx : F16.CoxeterMatrix.geometricForm M
            (F16.CoxeterSystem.geometricRepresentation cs w'⁻¹ (F16.simpleRoot i)) x = 0 := by
          rw [← F59.BaseApi.bh_form_sigma_right, ← hγx]
          exact hx
        rw [← hon y' _ hδx, ← F59.BaseApi.bh_form_sigma_right]
        exact hwo' i
      · rw [(hoff y hvy _ hγ hx).1, hγx]
        rw [hγx] at hx
        exact lt_of_le_of_ne (hxw' i) (Ne.symm hx)
    have h1 := F8.eq_one_of_mem_openChamber cs
      (x := F16.CoxeterSystem.geometricRepresentation cs w (x + ε • y)) (w := w' * g' * w⁻¹)
      (fun i => hwo i) (by
        show ∀ i, 0 < F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i)
          (F16.CoxeterSystem.geometricRepresentation cs (w' * g' * w⁻¹)
            (F16.CoxeterSystem.geometricRepresentation cs w (x + ε • y)))
        rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
        exact hopen)
    have h2 : w' * g' = w := mul_inv_eq_one.mp h1
    rw [← h2, inv_mul_cancel_left]

end F70.Para
