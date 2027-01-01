/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MonicDegreeOfUniqueTop

@[expose] public section

/-!
# The group acts on the flats and keeps the Moebius function

HAND PROOF. `g F` is the image of a subspace `F` under `g ∈ W`, and a flat is an intersection of fixed spaces of reflections. (1) `tr_mul`, `tr_one`, `tr_inv_tr`, `tr_tr_inv`: this is an action, so each `g` is a bijection on the subspaces, and it keeps the inclusions in both
directions (`tr_le_iff`) and the dimension (`finrank_tr`). (2) `conj_fix_mem`: `z` is fixed by `g t g⁻¹` if and only if `g⁻¹ z` is fixed by `t`. So `g F` is the intersection of the fixed spaces of the reflections `g t g⁻¹`, and it is a flat (`tr_flat`). (3) `sum_tr`: a sum over the
flats with a property can be indexed by `F ↦ g F`, because this is a bijection of the two index sets. (4) `mobius_tr`: by (3) the function `(X, Y) ↦ μ(gX, gY)` satisfies the two conditions that define the Moebius function (value 1 at `X = Y`; the sums over the intervals are 0). These
conditions fix the function, so `μ(gX, gY) = μ(X, Y)` for flats `Y ⊆ X` (`mu_tr`). (5) `sum_below_tr`: by (3), (4) and `finrank_tr`, a sum over the flats in `gX` of a function of `μ` and of the dimension is the same sum over the flats in `X`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P2L6C

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- `Y_U`: the intersection of the fixed hyperplanes of the simple reflections `s_i`, `i ∉ U` (`W_(S - U) = W_(Y_U)`). -/
noncomputable def YU (cs : CoxeterSystem M W) (U : Finset B) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ (i : B) (_ : i ∉ U), PRINTBR.fixSp cs (cs.simple i)

end Defs

end P2L6C

namespace HXP2L6AAux

open P2L1F

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

local notation "S" => Submodule ℝ (B →₀ ℝ)

local notation "σ" => HXPRINTBR.sg cs

/-- `u X`: the image of a subspace under `σ(u)`. -/
noncomputable abbrev tr (g : W) (F : S) : S := F.map (σ g)

theorem tr_mul (a b : W) (F : S) : tr cs (a * b) F = tr cs a (tr cs b F) := by
  unfold tr
  rw [← Submodule.map_comp, HXPRINTBR.sg]
  rw [map_mul]
  rfl

theorem tr_one (F : S) : tr cs 1 F = F := by
  unfold tr HXPRINTBR.sg
  rw [map_one]
  exact Submodule.map_id _

theorem tr_inv_tr (g : W) (F : S) : tr cs g⁻¹ (tr cs g F) = F := by
  rw [← tr_mul, inv_mul_cancel, tr_one]

theorem tr_tr_inv (g : W) (F : S) : tr cs g (tr cs g⁻¹ F) = F := by
  rw [← tr_mul, mul_inv_cancel, tr_one]

theorem tr_injective (g : W) : Function.Injective (tr cs g) := fun A B h => by
  rw [← tr_inv_tr cs g A, h, tr_inv_tr]

theorem tr_le_iff (g : W) (A B : S) : tr cs g A ≤ tr cs g B ↔ A ≤ B := by
  constructor
  · intro h
    have h2 : tr cs g⁻¹ (tr cs g A) ≤ tr cs g⁻¹ (tr cs g B) := Submodule.map_mono h
    rwa [tr_inv_tr, tr_inv_tr] at h2
  · intro h
    exact Submodule.map_mono h

theorem mem_tr_iff (g : W) (z : B →₀ ℝ) (F : S) : z ∈ tr cs g F ↔ σ g⁻¹ z ∈ F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change σ g⁻¹ (σ g v) ∈ F
    rw [HXPRINTBR.sg_inv_sg]
    exact hv
  · intro h
    exact ⟨_, h, HXPRINTBR.sg_sg_inv cs g z⟩

theorem conj_fix_mem (g t : W) (z : B →₀ ℝ) :
    z ∈ PRINTBR.fixSp cs (g * t * g⁻¹) ↔ σ g⁻¹ z ∈ PRINTBR.fixSp cs t := by
  simp only [HXPRINTBR.mem_fix, HXPRINTBR.sg_mul]
  constructor
  · intro h
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) h
  · intro h
    rw [h, HXPRINTBR.sg_sg_inv]

theorem tr_flat (g : W) {F : S} (hF : P2T1.IsFlat cs F) : P2T1.IsFlat cs (tr cs g F) := by
  classical
  obtain ⟨A, hA, hF⟩ := hF
  refine ⟨A.image (fun t => g * t * g⁻¹), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact HXPRINTBR.isRefl_conj cs g (hA t ht)
  · ext z
    rw [mem_tr_iff, hF]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (conj_fix_mem cs g t z).2 (h t ht)
    · intro h t ht
      exact (conj_fix_mem cs g t z).1 (h _ (Finset.mem_image_of_mem _ ht))

/-- `σ(g)` as a linear equivalence. -/
noncomputable def sgE (g : W) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  LinearEquiv.ofLinear (σ g) (σ g⁻¹)
    (LinearMap.ext fun v => HXPRINTBR.sg_sg_inv cs g v) (LinearMap.ext fun v => HXPRINTBR.sg_inv_sg cs g v)

theorem finrank_tr (g : W) (F : S) : Module.finrank ℝ (tr cs g F) = Module.finrank ℝ F :=
  LinearEquiv.finrank_map_eq (sgE cs g) F

/-- Reindexing a sum over flats by `F ↦ g F`. -/
theorem sum_tr {R : Type*} [AddCommMonoid R] (g : W) (p q : S → Prop)
    (hpq : ∀ Z, q (tr cs g Z) ↔ p Z) (f : S → R) :
    (∑ᶠ (Z : S) (_ : P2T1.IsFlat cs Z ∧ q Z), f Z) = ∑ᶠ (Z : S) (_ : P2T1.IsFlat cs Z ∧ p Z), f (tr cs g Z) := by
  symm
  refine finsum_mem_eq_of_bijOn (s := {Z : S | P2T1.IsFlat cs Z ∧ p Z}) (t := {Z : S | P2T1.IsFlat cs Z ∧ q Z})
    (tr cs g) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro Z hZ
    exact ⟨tr_flat cs g hZ.1, (hpq Z).2 hZ.2⟩
  · intro A _ B _ h
    exact tr_injective cs g h
  · intro Z hZ
    refine ⟨tr cs g⁻¹ Z, ⟨tr_flat cs g⁻¹ hZ.1, ?_⟩, tr_tr_inv cs g Z⟩
    have := (hpq (tr cs g⁻¹ Z)).1
    rw [tr_tr_inv] at this
    exact this hZ.2

theorem mobius_tr {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) (g : W) :
    P2T1.IsMobius cs (fun X Y => μ (tr cs g X) (tr cs g Y)) := by
  refine ⟨fun X hX => hμ.1 _ (tr_flat cs g hX), ?_⟩
  intro X Y hX hY hYX hne
  have h0 := hμ.2 (tr cs g X) (tr cs g Y) (tr_flat cs g hX) (tr_flat cs g hY) ((tr_le_iff cs g Y X).2 hYX)
    (fun h => hne (tr_injective cs g h))
  exact (sum_tr cs g (fun Z => Y ≤ Z ∧ Z ≤ X) (fun Z => tr cs g Y ≤ Z ∧ Z ≤ tr cs g X)
    (fun Z => by simp only [tr_le_iff]) (fun Z => μ (tr cs g X) Z)).symm.trans h0

theorem mu_tr {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) (g : W) {X Y : S}
    (hX : P2T1.IsFlat cs X) (hY : P2T1.IsFlat cs Y) (hYX : Y ≤ X) :
    μ (tr cs g X) (tr cs g Y) = μ X Y :=
  (HXP2L1FAux.mobius_agrees cs hμ (mobius_tr cs hμ g) hY hX hYX).symm

theorem sum_below_tr {R : Type*} [AddCommMonoid R] {μ : S → S → ℤ} (hμ : P2T1.IsMobius cs μ) (g : W)
    {X : S} (hX : P2T1.IsFlat cs X) (f : ℤ → ℕ → R) :
    (∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ Y ≤ tr cs g X), f (μ (tr cs g X) Y) (Module.finrank ℝ Y)) =
      ∑ᶠ (Y : S) (_ : P2T1.IsFlat cs Y ∧ Y ≤ X), f (μ X Y) (Module.finrank ℝ Y) := by
  refine (sum_tr cs g (fun Z => Z ≤ X) (fun Z => Z ≤ tr cs g X) (fun Z => tr_le_iff cs g Z X)
    (fun Y => f (μ (tr cs g X) Y) (Module.finrank ℝ Y))).trans ?_
  apply finsum_mem_congr (s := {Y : S | P2T1.IsFlat cs Y ∧ Y ≤ X}) rfl
  intro Y hY
  show f (μ (tr cs g X) (tr cs g Y)) (Module.finrank ℝ (tr cs g Y)) = f (μ X Y) (Module.finrank ℝ Y)
  rw [mu_tr cs hμ g hX hY.1 hY.2, finrank_tr]

end HXP2L6AAux
