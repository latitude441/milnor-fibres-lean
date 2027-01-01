/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetOneSubSmul

@[expose] public section

/-!
# The product of the reflections of one time as an element of the group

HAND PROOF. The lift number `m` of the root `v` is `(-γ)^m v`, at the time `level(v) + m (h + 2)`. `CR` subtracts from `v` the components along the lifts of a cluster at one time `p`, and `walk` is a product of `k` such maps. The file shows that `CR` is a map of the general theory of
sequences of root frames, and that such maps come from `W`. (1) `SW_mul`, `SW_one`: the maps of the elements of `W` contain the identity and are closed under composition. (2) `SW_refl`: a root `β` of the frame at the time `s` is `g α_i` with `g ∈ W`. The map `v ↦ v - ⟨β, v⟩ β` is
the map of `g s_i g⁻¹`, because the form is invariant. (3) `SW_rf`: for a set `T` of roots of one frame, use induction on `T`: the map of `T ∪ {a}` is the map of `T` after the reflection in `a`, because the roots of a frame are orthogonal. (4) `X_lft`: the map `v ↦ x_v` commutes with
the lifts, because `x_v` is defined by an equation with `γ` only, and `γ` commutes with its powers. (5) `mem_Fr`: a positive root is in the frame of its level, and the lift moves it to the frame of the lifted time. (6) `CR_eq`: the label `a_i` has a lift at the time `p` if and only if
`h + 2` divides `p - level(a_i)`. As `0 ≤ level(a_i) ≤ h + 1`, this says that the level is the remainder of `p`, and then the number of the lift is the quotient. So the two sums have the same terms.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANTRUNC

open F1 F16 F74 FANCHAR

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The form with `⟨α, α⟩ = 2` for the roots. -/
noncomputable def ip (M : CoxeterMatrix B) (u v : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M u v

/-- `C_p`: the product of the reflections in the roots of the lifts of the cluster listed by `a` at the time `p` (these roots are pairwise orthogonal). A label
`a i` has a lift at the time `p` if and only if `h + 2` divides `p` minus its level, and the quotient is the number of the lift. -/
noncomputable def CR (χ : Bicolouring cs) (a : B → B →₀ ℝ) (p : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v - ∑ i, if ((χ.order : ℤ) + 2) ∣ p - levIdx χ (a i) then
    ip M (lft χ ((p - levIdx χ (a i)) / ((χ.order : ℤ) + 2)) (a i)) v • lft χ ((p - levIdx χ (a i)) / ((χ.order : ℤ) + 2)) (a i) else 0

/-- `C_{s-k} ⋯ C_{s-2} C_{s-1} v`, a product of `k` factors. -/
noncomputable def walk (χ : Bicolouring cs) (a : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : ℕ → (B →₀ ℝ)
  | 0 => v
  | k + 1 => CR χ a (s - (k + 1)) (walk χ a s v k)

end Defs

end FANTRUNC

namespace FANTRUNC

open F1 F16 F74 FANCHAR SGAL SGAL.Gal

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the maps of the elements of `W` -/
noncomputable def SW (cs : CoxeterSystem M W) : Set ((B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) := Set.range (F16.CoxeterSystem.geometricRepresentation cs)

theorem SW_mul : ∀ f ∈ SW cs, ∀ g ∈ SW cs, f ∘ₗ g ∈ SW cs := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩

theorem SW_one : LinearMap.id ∈ SW cs := ⟨1, map_one _⟩

theorem SW_refl (s : ℤ) (β : B →₀ ℝ) (hβ : β ∈ (SGINST.gal cs χ hM).Fr s) : (SGINST.gal cs χ hM).rf ({β} : Finset (B →₀ ℝ)) ∈ SW cs := by
  obtain ⟨i, -, rfl⟩ := (SGINST.mem_Frm cs χ).mp hβ
  refine ⟨HXT190.gT χ s * cs.simple i * (HXT190.gT χ s)⁻¹, LinearMap.ext fun v => ?_⟩
  rw [rf_apply, Finset.sum_singleton, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  congr 2
  change _ = 2 * F16.CoxeterMatrix.geometricForm M (SGINST.rt cs χ s i) v
  unfold SGINST.rt
  conv_rhs => rw [← F16.Glue.geometricRepresentation_one_apply cs v, ← mul_inv_cancel (HXT190.gT χ s), F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricForm_geometricRepresentation]

theorem SW_rf (s : ℤ) (T : Finset (B →₀ ℝ)) (hT : T ⊆ (SGINST.gal cs χ hM).Fr s) : (SGINST.gal cs χ hM).rf T ∈ SW cs := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : (SGINST.gal cs χ hM).rf ∅ = LinearMap.id := LinearMap.ext fun v => by rw [rf_apply]; simp
    rw [this]; exact SW_one cs
  | insert a T haT ih =>
    have h1 := hT (Finset.mem_insert_self _ _)
    have h2 : T ⊆ (SGINST.gal cs χ hM).Fr s := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have : (SGINST.gal cs χ hM).rf (insert a T) = (SGINST.gal cs χ hM).rf T ∘ₗ (SGINST.gal cs χ hM).rf ({a} : Finset (B →₀ ℝ)) := LinearMap.ext fun v => by
      have e : (SGINST.gal cs χ hM).rf ({a} : Finset (B →₀ ℝ)) v = v - (SGINST.gal cs χ hM).B a v • a := by rw [rf_apply, Finset.sum_singleton]
      rw [LinearMap.comp_apply, e, rf_refl_of_notMem h2 h1 haT]
    rw [this]; exact SW_mul cs _ (ih h2) _ (SW_refl cs χ hM s a h1)

theorem X_lft (m : ℤ) (v : B →₀ ℝ) : xv χ (lft χ m v) = lft χ m (xv χ v) := by
  rw [F47.OptApi.xv_eq_iff']
  conv_rhs => rw [← F47.OptApi.xv_sub' cs χ v]
  unfold lft
  rw [map_smul, map_sub, smul_sub, ← F16.Glue.geometricRepresentation_mul_apply, ← F16.Glue.geometricRepresentation_mul_apply, ← zpow_one_add, ← zpow_add_one, add_comm]

include hM in
theorem mem_Fr {v : B →₀ ℝ} (hv : v ∈ aPos cs) (m : ℤ) : lft χ m v ∈ (SGINST.gal cs χ hM).Fr (time χ v m) := by
  obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ hv
  have h0 : v ∈ (SGINST.gal cs χ hM).Fr (levIdx χ v) := by
    change v ∈ SGINST.Frm cs χ (levIdx χ v)
    rw [SGINST.mem_Frm_iff, ← HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ h1]
    exact h2
  exact (SGINST.deck cs χ hM).mem_Fr h0 m

theorem CR_eq {a : B → B →₀ ℝ} (ha : Lists χ a) (p : ℤ) (v : B →₀ ℝ) :
    CR χ a p v = (SGINST.gal cs χ hM).rf (CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)) p) v := by
  classical
  rw [rf_apply]
  have e1 : ∀ F : (B →₀ ℝ) → (B →₀ ℝ), ∑ x ∈ CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)) p, F x =
      ∑ i, if (levIdx χ (a i) : ℤ) = p % ((χ.order : ℤ) + 2) then F (lft χ (p / ((χ.order : ℤ) + 2)) (a i)) else 0 := by
    intro F
    unfold CL
    refine (@Finset.sum_image _ _ _ _ (_) (_) _ _ (fun x _ y _ h => (SGINST.deck cs χ hM).inj _ h)).trans ?_
    rw [Finset.sum_filter]
    exact @Finset.sum_image _ _ _ _ (_) (_) _ _ ha.1.injOn
  rw [e1]
  unfold CR
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hb := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1
  have e0 := Int.mul_ediv_add_emod p ((χ.order : ℤ) + 2)
  by_cases hc : (levIdx χ (a i) : ℤ) = p % ((χ.order : ℤ) + 2)
  · have hd : p - levIdx χ (a i) = (p / ((χ.order : ℤ) + 2)) * ((χ.order : ℤ) + 2) := by rw [hc]; linarith [mul_comm ((χ.order : ℤ) + 2) (p / ((χ.order : ℤ) + 2))]
    rw [ite_eq_left (by rw [hd]; exact Dvd.intro_left _ rfl), hd, Int.mul_ediv_cancel _ hLp.ne']
    exact (ite_eq_left hc).symm
  · rw [ite_eq_right]
    · exact (ite_eq_right hc).symm
    · rintro ⟨k, hk⟩
      exact hc ((Int.ediv_emod_unique hLp).mpr ⟨by linarith, by positivity, by omega⟩ : p / ((χ.order : ℤ) + 2) = k ∧ p % ((χ.order : ℤ) + 2) = levIdx χ (a i)).2.symm

end

end FANTRUNC
