/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.OptColind
public import Mathlib.Geometry.Convex.Cone.Pointed

@[expose] public section

/-!
# Compatibility of almost positive roots is determined by three rules

HAND PROOF. Let `W` be a finite irreducible Coxeter group with two colour classes, and let `τ_+` and
`τ_-` be the two involutions of the almost positive roots. A relation `C` satisfies the rules if it
is symmetric, invariant under `τ_+` and `τ_-`, and `C(-α_i, b)` holds exactly when `b_i = 0`.

(1) A relation satisfies the rules exactly when it agrees with compatibility on the almost positive
roots. Let `C` satisfy the rules. It is invariant under `R = τ_+ τ_-`. A power `R^k` sends `a` to
some `-α_i`. So `C(a, b)` holds exactly when the coordinate `i` of `R^k b` is `0`, and this is the
definition of compatibility. Conversely compatibility satisfies the rules: its invariance follows
from the invariance of the compatibility degree.

(2) If the two colours change their names, the Coxeter element becomes its inverse, because the
class products are involutions, and compatibility does not change (an earlier theorem).

(3) So the cones spanned by the sets of pairwise `C`-compatible roots are the cones of the faces of
the cluster complex.

FIDELITY. `Compatibility46` states the compatibility statement that is used in the proof of a
theorem with the number 4.6 in the literature on the cluster fan: the two classes of the text are
the two colours, and the maps `F` and `F'` of the text are `τ_+` and `τ_-`. The Lean statement
writes the three rules out as a property of a relation and proves that they have one solution on the
almost positive roots. It is not a numbered statement of the folder `MilnorFibres/`.
-/

namespace PaperV

open F16 F49

/-- The compatibility statement in the proof of Theorem 4.6. The `false` and
`true` classes are `J` and `J'`. Thus `tauC χ true` is `F`, and `tauC χ false`
is `F'`. The relation characterized on the labels also determines the cluster
cones. -/
def Compatibility46 : Prop :=
  ∀ (I W : Type) [Fintype I] [Group W] [Finite W]
      (M : CoxeterMatrix I) (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs),
      let c := χ.prod false * χ.prod true
      let characterizes := fun C : (I →₀ ℝ) → (I →₀ ℝ) → Prop =>
        (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, C a b ↔ C b a) ∧
        (∀ e : Bool, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
          C (tauC χ e a) (tauC χ e b) ↔ C a b) ∧
        (∀ i, ∀ b ∈ aPos cs, C (-simpleRoot i) b ↔ b i = 0)
      let cone := fun T : Finset (I →₀ ℝ) => PointedCone.hull ℝ (T : Set (I →₀ ℝ))
      (∀ C, characterizes C ↔ ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, C a b ↔ Compat χ a b) ∧
      (∀ χ' : Bicolouring cs, (∀ i, χ'.colour i = !χ.colour i) →
        χ'.prod false * χ'.prod true = c⁻¹ ∧
        (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ' a b ↔ Compat χ a b)) ∧
      (∀ C, characterizes C →
        {K : PointedCone ℝ (I →₀ ℝ) | ∃ T : Finset (I →₀ ℝ), T ⊆ aPos cs ∧
          (∀ a ∈ T, ∀ b ∈ T, a ≠ b → C a b) ∧ K = cone T} =
        {K : PointedCone ℝ (I →₀ ℝ) | ∃ T ∈ gammaC χ, K = cone T})

theorem compatibility46 : Compatibility46 := by
  intro I W _ _ _ M cs _ χ
  dsimp only
  have rotation := BaseApi.tau_eq16 cs χ
  have maps_labels := (BaseApi.tau_aPos16 cs χ).1
  have library_rules := C1Api.compat_c1 cs χ
  have identify (C : (I →₀ ℝ) → (I →₀ ℝ) → Prop)
      (invariant : ∀ e : Bool, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
        C (tauC χ e a) (tauC χ e b) ↔ C a b)
      (negative_simple : ∀ i, ∀ b ∈ aPos cs, C (-simpleRoot i) b ↔ b i = 0) :
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, C a b ↔ Compat χ a b := by
    have rotation_invariant (a : I →₀ ℝ) (ha : a ∈ aPos cs)
        (b : I →₀ ℝ) (hb : b ∈ aPos cs) : C (Rphi χ a) (Rphi χ b) ↔ C a b := by
      rw [rotation.2.1 a, rotation.2.1 b]
      exact (invariant true _ (maps_labels false a ha) _ (maps_labels false b hb)).trans
        (invariant false a ha b hb)
    intro a ha b hb
    have iterate_invariant (k : ℕ) : C ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ C a b := by
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact (rotation_invariant _ (C1Api.iterate_mem cs χ ha k)
          _ (C1Api.iterate_mem cs χ hb k)).trans ih
    obtain ⟨k, i, hi⟩ := C1Api.iterate_neg cs χ a ha
    have reduced := iterate_invariant k
    rw [hi, negative_simple i _ (C1Api.iterate_mem cs χ hb k)] at reduced
    exact reduced.symm.trans (library_rules.2 a ha b hb k i hi).symm
  have library_invariant (e : Bool) (a : I →₀ ℝ) (ha : a ∈ aPos cs)
      (b : I →₀ ℝ) (hb : b ∈ aPos cs) :
      Compat χ (tauC χ e a) (tauC χ e b) ↔ Compat χ a b := by
    let χdegree : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
    have degree_invariant : F26.fzDC χdegree (tauC χ e a) (tauC χ e b) =
        F26.fzDC χdegree a b := (F26.hfz_fzDC cs χdegree).2.2 e a ha b hb
    have distinct : tauC χ e a ≠ tauC χ e b ↔ a ≠ b := by
      constructor
      · intro h hab
        exact h (congrArg (tauC χ e) hab)
      · intro h hab
        apply h
        exact (rotation.2.2.2 e a ha).symm.trans
          ((congrArg (tauC χ e) hab).trans (rotation.2.2.2 e b hb))
    have bridge := C1Api.compat_iff_fzDC cs χ χdegree rfl
    rw [bridge _ (maps_labels e a ha) _ (maps_labels e b hb), bridge a ha b hb,
      degree_invariant, distinct]
  refine ⟨?_, ?_, ?_⟩
  · intro C
    constructor
    · rintro ⟨_, invariant, negative_simple⟩
      exact identify C invariant negative_simple
    · intro agrees
      refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb
        exact (agrees a ha b hb).trans ((library_rules.1 a ha b hb).trans (agrees b hb a ha).symm)
      · intro e a ha b hb
        exact (agrees _ (maps_labels e a ha) _ (maps_labels e b hb)).trans
          ((library_invariant e a ha b hb).trans (agrees a ha b hb).symm)
      · intro i b hb
        have hi : (-simpleRoot i : I →₀ ℝ) ∈ aPos cs :=
          (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)
        exact (agrees _ hi b hb).trans (C1Api.compat_neg_simple cs χ i b hb)
  · intro χ' opposite
    have product_swap (e : Bool) : χ'.prod e = χ.prod (!e) := by
      unfold Bicolouring.prod
      refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, opposite]
      cases e <;> cases χ.colour i <;> simp
    have product_inv (e : Bool) : (χ.prod e)⁻¹ = χ.prod e :=
      inv_eq_of_mul_eq_one_right (BaseApi.prod_mul_self16 cs χ e)
    refine ⟨?_, OptColind.compat_swap cs χ χ' opposite⟩
    simp only [product_swap, Bool.not_false, Bool.not_true, mul_inv_rev, product_inv]
  · intro C properties
    have agrees := identify C properties.2.1 properties.2.2
    have face_iff (T : Finset (I →₀ ℝ)) :
        (T ⊆ aPos cs ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → C a b) ↔ T ∈ gammaC χ := by
      rw [F16.CpfApi.mem_gammaC_iff]
      constructor
      · rintro ⟨hT, hPair⟩
        exact ⟨hT, fun a ha b hb hab => (agrees a (hT ha) b (hT hb)).mp (hPair a ha b hb hab)⟩
      · rintro ⟨hT, hPair⟩
        exact ⟨hT, fun a ha b hb hab => (agrees a (hT ha) b (hT hb)).mpr (hPair a ha b hb hab)⟩
    apply Set.ext
    intro K
    constructor
    · rintro ⟨T, hT, hPair, rfl⟩
      exact ⟨T, (face_iff T).mp ⟨hT, hPair⟩, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨hLabels, hPair⟩ := (face_iff T).mpr hT
      exact ⟨T, hLabels, hPair, rfl⟩

end PaperV
