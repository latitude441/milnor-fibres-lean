/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.Bw39
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Window coordinates of a cluster and the formula for the labels

HAND PROOF. Notation: `k_a` is the level of `a`, `x_a - c x_a = a`, and `V_C(θ) = U_C(θ)⁻¹ c` for
the product `U_C(θ)` of the reflections of the roots of `C` of level at most `θ`. The window lift is
`a^ = a` with `ε(a) = 1` if `k_a ≤ θ`, and `a^ = -c⁻¹ a` with `ε(a) = -1` if `k_a > θ`. The facts on
levels, the two rules for the chain, and the statements that the `x_a`, `a ∈ C`, span and that `|C|
= dim V`, are named hypotheses.

(1) `chainV_xv_winLift`: `V_C(θ) x_(a^) = ε(a) x_a`. The map `a ↦ x_a` is linear and commutes with
`c`, so `x_(a^)` is `x_a` or `-c⁻¹ x_a`. In the first case `V_C(θ)` fixes `x_a`. In the second case
`V_C(θ) c⁻¹ = U_C(θ)⁻¹`, which fixes `x_a`.

(2) The `x_a`, `a ∈ C`, are a basis, as they span and their number is the dimension. By (1) a linear
relation between the lifts `a^` gives a relation between the `x_a`, so the `a^` are independent, and
by their number they span. So each vector has window coordinates `v = ∑ g_a a^`
(`window_coeffs_exist`).

(3) `window_label`: apply `V_C(θ)` to `x_v = ∑ g_a x_(a^)`: the result is `∑ ε(a) g_a x_a`. With `θ
= p + 1` this is the label of a root of level `p` (`labelY_window`).

(4) `window_sine`: with the elapsed time `E(a) = θ - k_a`, or `θ - k_a + h + 2` for a lifted root,
`ε(a) sin(π (θ - k_a) / (h + 2)) = sin(π E(a) / (h + 2))`, because the sine changes its sign at a
half turn. `window_form` combines (3) and (4): if the label is `∑ Y_a x_a`, then `Y_a = ε(a) g_a`,
and `sin(π (p + 1 - k_a) / (h + 2)) Y_a = sin(π E(a) / (h + 2)) g_a`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT77

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- NAMED HYPOTHESIS, CLASSICAL (the cluster complex is pure: Fomin-Zelevinsky, Fomin-Reading): every
cluster has `|B|` elements. -/
def ClusterPure [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → C.card = Fintype.card B

end Inputs2

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

noncomputable def winSign [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℝ :=
  if levIdx χ a ≤ θ then 1 else -1

noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end Window

section TheoremW

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma ite_true_of {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : P) :
    @ite α P _inst x y = x := by
  cases _inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private lemma ite_false_of_not {α : Type*} {P : Prop} {_inst : Decidable P} {x y : α} (h : ¬ P) :
    @ite α P _inst x y = y := by
  cases _inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private lemma cluster_subset_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    ∀ a ∈ C, a ∈ aPos cs := by
  classical
  intro a ha
  have h1 := hC.1
  unfold gammaC at h1
  rw [Finset.mem_filter, Finset.mem_powerset] at h1
  exact h1.1 ha

private lemma xv_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    xv χ 0 = 0 := by
  refine (F48.XApi.xv_eq_iff cs χ 0 0).mpr ?_
  rw [map_zero, sub_zero]

private lemma xv_sum [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {α : Type*} (s : Finset α) (f : α → B →₀ ℝ) :
    xv χ (∑ x ∈ s, f x) = ∑ x ∈ s, xv χ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, xv_zero cs χ]
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.sum_insert hxs, F48.XApi.xv_add cs χ, ih]

private lemma winSign_mul_self [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    winSign χ θ a * winSign χ θ a = 1 := by
  unfold winSign
  split_ifs <;> ring

/-- (1.1) FOR A LIFT: `x` of a window lift is `x_a` in the window and `-c⁻¹ x_a` for a lifted root. -/
theorem xv_winLift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : ℕ)
    (a : B →₀ ℝ) :
    xv χ (winLift χ θ a) = if levIdx χ a ≤ θ then xv χ a
      else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (xv χ a) := by
  unfold winLift
  by_cases hle : levIdx χ a ≤ θ
  · rw [ite_true_of hle, ite_true_of hle]
  · rw [ite_false_of_not hle, ite_false_of_not hle, F48.XApi.xv_neg cs χ]
    congr 1
    refine (F48.XApi.xv_eq_iff cs χ _ _).mpr ?_
    calc
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (xv χ a) -
          CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
            (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (xv χ a))
          = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (xv χ a) - xv χ a := by
            rw [F16.Glue.geometricRepresentation_apply_inv_apply]
      _ = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ (xv χ a) -
            CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹
              (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) := by
            rw [F16.Glue.geometricRepresentation_inv_apply_apply]
      _ = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹
            (xv χ a - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a)) := by
            rw [← map_sub]
      _ = CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ a := by
            rw [F48.XApi.xv_spec cs χ a]

/-- THE CHAIN ON A LIFT (proof): `σ(v_C(θ)) x_(a^) = ε(a) x_a` for every `a ∈ C`. -/
theorem chainV_xv_winLift [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) (a : B →₀ ℝ) (ha : a ∈ C) :
    CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ (winLift χ θ a)) =
      winSign χ θ a • xv χ a := by
  have ha_apos : a ∈ aPos cs := cluster_subset_aPos hC a ha
  obtain ⟨hp_le, ha_lev⟩ := hSPEC ha_apos
  rw [xv_winLift cs χ θ a]
  unfold winSign
  by_cases hle : levIdx χ a ≤ θ
  · rw [ite_true_of hle, ite_true_of hle, one_smul]
    exact hCFL C hC a ha (levIdx χ a) θ hp_le hle ha_lev
  · rw [ite_false_of_not hle, ite_false_of_not hle, map_neg, neg_one_smul]
    congr 1
    unfold chainV
    rw [← F16.Glue.geometricRepresentation_mul_apply]
    have hcan : (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false) *
        (χ.prod true * χ.prod false)⁻¹ = (chainU χ C θ)⁻¹ := by group
    rw [hcan]
    have hfix : CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a :=
      hCFH C hC a ha (levIdx χ a) θ hp_le (by omega) ha_lev
    calc
      CoxeterSystem.geometricRepresentation cs (chainU χ C θ)⁻¹ (xv χ a)
          = CoxeterSystem.geometricRepresentation cs (chainU χ C θ)⁻¹
              (CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a)) :=
            congrArg (CoxeterSystem.geometricRepresentation cs (chainU χ C θ)⁻¹) hfix.symm
      _ = xv χ a := F16.Glue.geometricRepresentation_inv_apply_apply cs _ _

private lemma xv_cluster_linearIndependent [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (hPURE : ClusterPure χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    LinearIndependent ℝ (fun a : C => xv χ (a : B →₀ ℝ)) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · have hrange : Set.range (fun a : C => xv χ (a : B →₀ ℝ)) = xv χ '' (C : Set (B →₀ ℝ)) := by
      ext y
      constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
    rw [hrange, hCS C hC]
  · rw [Fintype.card_coe, hPURE C hC, Module.finrank_finsupp_self]

private lemma coeffs_unique_of_linearIndependent {C : Finset (B →₀ ℝ)} {f : (B →₀ ℝ) → B →₀ ℝ}
    (hlind : LinearIndependent ℝ (fun a : C => f (a : B →₀ ℝ)))
    {g g' : (B →₀ ℝ) → ℝ} (hgg : ∑ a ∈ C, g a • f a = ∑ a ∈ C, g' a • f a) :
    ∀ a ∈ C, g a = g' a := by
  have hsub : ∑ i : C, (g (i : B →₀ ℝ) - g' (i : B →₀ ℝ)) • f (i : B →₀ ℝ) = 0 := by
    rw [C.sum_coe_sort (fun a => (g a - g' a) • f a)]
    simp only [sub_smul, Finset.sum_sub_distrib, hgg, sub_self]
  intro a ha
  have h0 := (linearIndependent_iff'.mp hlind) Finset.univ
    (fun i : C => g (i : B →₀ ℝ) - g' (i : B →₀ ℝ)) hsub ⟨a, ha⟩ (Finset.mem_univ _)
  exact sub_eq_zero.mp h0

/-- (W0) THE WINDOW BASIS, independence: the window lifts `a^`, `a ∈ C`, are linearly independent. -/
theorem winLift_linearIndependent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (hCS : ClusterSpans χ) (hPURE : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) :
    LinearIndependent ℝ (fun a : C => winLift χ θ (a : B →₀ ℝ)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h0 : ∑ j ∈ s, (c j * winSign χ θ (j : B →₀ ℝ)) • xv χ (j : B →₀ ℝ) = 0 := by
    calc
      ∑ j ∈ s, (c j * winSign χ θ (j : B →₀ ℝ)) • xv χ (j : B →₀ ℝ)
          = ∑ j ∈ s, c j • (winSign χ θ (j : B →₀ ℝ) • xv χ (j : B →₀ ℝ)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [mul_smul]
      _ = ∑ j ∈ s, c j • CoxeterSystem.geometricRepresentation cs (chainV χ C θ)
            (xv χ (winLift χ θ (j : B →₀ ℝ))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [chainV_xv_winLift cs χ hSPEC hCFL hCFH C hC θ j.1 j.2]
      _ = ∑ j ∈ s, CoxeterSystem.geometricRepresentation cs (chainV χ C θ)
            (xv χ (c j • winLift χ θ (j : B →₀ ℝ))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [F48.XApi.xv_smul cs χ, map_smul]
      _ = CoxeterSystem.geometricRepresentation cs (chainV χ C θ)
            (xv χ (∑ j ∈ s, c j • winLift χ θ (j : B →₀ ℝ))) := by
              rw [← map_sum, ← xv_sum cs χ]
      _ = 0 := by
              rw [hc, xv_zero cs χ, map_zero]
  have hci0 : c i * winSign χ θ (i : B →₀ ℝ) = 0 :=
    (linearIndependent_iff'.mp (xv_cluster_linearIndependent cs χ hCS hPURE C hC))
      s (fun j => c j * winSign χ θ (j : B →₀ ℝ)) h0 i hi
  calc
    c i = c i * 1 := (mul_one _).symm
    _ = c i * (winSign χ θ (i : B →₀ ℝ) * winSign χ θ (i : B →₀ ℝ)) := by
          rw [winSign_mul_self χ θ (i : B →₀ ℝ)]
    _ = (c i * winSign χ θ (i : B →₀ ℝ)) * winSign χ θ (i : B →₀ ℝ) := (mul_assoc _ _ _).symm
    _ = 0 * winSign χ θ (i : B →₀ ℝ) := by rw [hci0]
    _ = 0 := zero_mul _

/-- (W0) THE WINDOW BASIS, spanning: the window lifts `a^`, `a ∈ C`, span `V`. -/
theorem winLift_span [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (hCS : ClusterSpans χ) (hPURE : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) :
    Submodule.span ℝ (Set.range (fun a : C => winLift χ θ (a : B →₀ ℝ))) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (winLift_linearIndependent cs χ hSPEC hCFL hCFH hCS hPURE C hC θ),
    Fintype.card_coe, hPURE C hC, Module.finrank_finsupp_self]

/-- (W0) WINDOW COORDINATES EXIST: every vector is `∑_(a ∈ C) g a • a^` for some `g`. -/
theorem window_coeffs_exist [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (hCS : ClusterSpans χ) (hPURE : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ)
    (v : B →₀ ℝ) :
    ∃ g : (B →₀ ℝ) → ℝ, v = ∑ a ∈ C, g a • winLift χ θ a := by
  have hspan := winLift_span cs χ hSPEC hCFL hCFH hCS hPURE C hC θ
  have himg : winLift χ θ '' (C : Set (B →₀ ℝ)) =
      Set.range (fun a : C => winLift χ θ (a : B →₀ ℝ)) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
  have hv_mem : v ∈ Submodule.span ℝ (winLift χ θ '' (C : Set (B →₀ ℝ))) := by
    rw [himg, hspan]
    trivial
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hv_mem
  obtain ⟨g, hg⟩ := hv_mem
  exact ⟨g, hg.symm⟩

/-- (W1) THE WINDOW LABEL FORMULA: if `v = ∑ g a • a^` then `σ(v_C(θ)) x_v = ∑ (ε(a) g a) • x_a`. -/
theorem window_label [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) (v : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ)
    (hv : v = ∑ a ∈ C, g a • winLift χ θ a) :
    CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ v) =
      ∑ a ∈ C, (winSign χ θ a * g a) • xv χ a := by
  rw [hv, xv_sum cs χ, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [F48.XApi.xv_smul cs χ, map_smul, chainV_xv_winLift cs χ hSPEC hCFL hCFH C hC θ a ha,
    smul_smul, mul_comm]

/-- (W1) FOR THE LABEL: `b = ∑ g a • a^` (window ending at `p + 1`) gives `y(C, b) = ∑ (ε(a) g a) • x_a`. -/
theorem labelY_window [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ) (p : ℕ) (g : (B →₀ ℝ) → ℝ)
    (hb : b = ∑ a ∈ C, g a • winLift χ (p + 1) a) :
    labelY cs χ C p b = ∑ a ∈ C, (winSign χ (p + 1) a * g a) • xv χ a := by
  exact window_label cs χ hSPEC hCFL hCFH C hC (p + 1) b g hb

/-- (W2) THE SINE OF THE PHASE STEP: `sin(π (θ - k_a)/(h+2)) ε(a) = sin(π E(a)/(h+2))`. -/
theorem window_sine [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    Real.sin (Real.pi * ((θ : ℝ) - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2)) * winSign χ θ a =
      Real.sin (Real.pi * (elapsed χ θ a : ℝ) / ((χ.order : ℝ) + 2)) := by
  unfold winSign elapsed
  by_cases hle : levIdx χ a ≤ θ
  · rw [ite_true_of hle, ite_true_of hle, mul_one]
    push_cast
    rfl
  · rw [ite_false_of_not hle, ite_false_of_not hle]
    have hden : ((χ.order : ℝ) + 2) ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_two)
    have harg : Real.pi * ((((θ : ℤ) - ((levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))) : ℤ) : ℝ) /
          ((χ.order : ℝ) + 2) =
        Real.pi * ((θ : ℝ) - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2) + Real.pi := by
      push_cast
      calc
        Real.pi * ((θ : ℝ) - ((levIdx χ a : ℝ) - ((χ.order : ℝ) + 2))) / ((χ.order : ℝ) + 2)
            = (Real.pi * ((θ : ℝ) - (levIdx χ a : ℝ)) + Real.pi * ((χ.order : ℝ) + 2)) /
                ((χ.order : ℝ) + 2) := by ring
        _ = Real.pi * ((θ : ℝ) - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2) +
              Real.pi * ((χ.order : ℝ) + 2) / ((χ.order : ℝ) + 2) := add_div _ _ _
        _ = Real.pi * ((θ : ℝ) - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2) + Real.pi := by
              rw [mul_div_cancel_right₀ Real.pi hden]
    rw [harg, Real.sin_add_pi]
    ring

theorem window_form [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hCFL : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a)
    (hCFH : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a)
    (hCS : ClusterSpans χ) (hPURE : ClusterPure χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (b : B →₀ ℝ) (p : ℕ) (g : (B →₀ ℝ) → ℝ) (hb : b = ∑ a ∈ C, g a • winLift χ (p + 1) a)
    (Y : (B →₀ ℝ) → ℝ) (hY : labelY cs χ C p b = ∑ a ∈ C, Y a • xv χ a) :
    ∀ a ∈ C, Real.sin (Real.pi * ((p : ℝ) + 1 - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2)) * Y a =
      Real.sin (Real.pi * (elapsed χ (p + 1) a : ℝ) / ((χ.order : ℝ) + 2)) * g a := by
  have hlbl := labelY_window cs χ hSPEC hCFL hCFH C hC b p g hb
  have hY_eq := coeffs_unique_of_linearIndependent
    (xv_cluster_linearIndependent cs χ hCS hPURE C hC) (hY.symm.trans hlbl)
  intro a ha
  rw [hY_eq a ha]
  have hsin := window_sine χ (p + 1) a
  rw [Nat.cast_add, Nat.cast_one] at hsin
  calc
    Real.sin (Real.pi * ((p : ℝ) + 1 - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2)) *
        (winSign χ (p + 1) a * g a)
        = (Real.sin (Real.pi * ((p : ℝ) + 1 - (levIdx χ a : ℝ)) / ((χ.order : ℝ) + 2)) *
            winSign χ (p + 1) a) * g a := by ring
    _ = Real.sin (Real.pi * (elapsed χ (p + 1) a : ℝ) / ((χ.order : ℝ) + 2)) * g a := by
          rw [hsin]

end TheoremW

end HXT77
