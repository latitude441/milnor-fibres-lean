/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step60.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The coordinates of a cluster at one root have one sign

HAND PROOF. Let `C`, `C'` be clusters and `a ∈ C`. Write each `b ∈ C'` in the window vectors of `C` for the threshold (level of `b`) + 1, and let
`g_b` be the coefficient of `a`. `scg_of_gram`: the numbers `g_b`, `b ∈ C'`, are all `≥ 0` or all `≤ 0`.
(1) The wall root `σ_a` of `C` is a root with `(σ_a, x_e) = 0` for the other roots `e` of `C`, and `2 (σ_a, x_a) = 1` (`wallRoot_orth`). If `a₂` is
the exchange partner of `a`, the two clusters have the same reflection in the wall root (`wallRoot_partner`), because the vectors `x_e` of the common
roots span a hyperplane. (2) The label `y_b` of `b` is a transform of `x_b` that depends on the cluster. Call `b` crossing if exactly one of `a`, `a₂`
has a level above (level of `b`) + 1. At the exchange of `a` and `a₂` the label of a non-crossing root does not change (`mirror_noncross`), and the
label of a crossing root is reflected in `σ_a` (`mirror_cross`).
(3) Let `b` be crossing, `b'` not crossing, and let them be compatible. By the hypothesis `GramLabel`, `(y_b, y_b') = (x_b, x_b')` for both clusters.
So `(r y_b, y_b') = (y_b, y_b')` for the reflection `r` in `σ_a`, and `(σ_a, y_b)(σ_a, y_b') = 0`. By the hypothesis `LabelWindow`, `2 (σ_a, y_b) = ±
g_b`, so `g_b g_b' = 0` (`cross_zero`). (4) By the hypothesis `OrdSign` the crossing roots have coefficients of one sign and the non-crossing roots
have coefficients of the other sign, or `0`. If two roots of `C'` had coefficients of opposite strict signs, one would be crossing and the other not,
and (3) gives a contradiction.

FIDELITY. This is a support file. It states no printed result of the paper. `GramLabel`, `LabelWindow`, `OrdSign`, `PartnerGap`, `ClusterSpans` and
the facts on windows and levels are explicit hypotheses. The effect of an exchange on the level products is found by cases on the levels.
-/

namespace HXT194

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

section DualRoot

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def levRange [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ j))).map (F48.levProd χ C)).prod

/-- (`ρ_a^(θ) = s_(w_n) ⋯ s_(w_(p+1)) w_p`, level form of 2.2).  THE DUAL ROOT of `a ∈ C` in the window
`θ`: for `k_a ≤ θ` (`a` in the window, time `k_a`) the later lifts are the roots of `C` of levels `k_a < l ≤ θ`:
`ρ = U_> a`; for `k_a > θ` (`a` lifted to `-c⁻¹ a`, time `k_a - (h+2)`) the later lifts are `-c⁻¹ e`, `k_e > k_a`, then
all of `U(θ)`: `ρ = U(θ) c⁻¹ Λ_> c (-c⁻¹ a) = -U(θ) c⁻¹ Λ_> a`. -/
noncomputable def dualRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if levIdx χ a ≤ θ then CoxeterSystem.geometricRepresentation cs (levRange χ C (levIdx χ a) θ) a
  else -CoxeterSystem.geometricRepresentation cs
    (chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ * levRange χ C (levIdx χ a) (χ.order + 1)) a

def LevOrth [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ l : ℕ, l ≤ χ.order + 1 → ∀ e ∈ lev χ l, ∀ f ∈ lev χ l, e ≠ f → F16.CoxeterMatrix.geometricForm M e f = 0

def LevPart [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ {a : B →₀ ℝ} (_ha : a ∈ aPos cs), levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a)) ∧
    ∀ {a : B →₀ ℝ} {p : ℕ} (_hp : p ≤ χ.order + 1) (_ha : a ∈ lev χ p), levIdx χ a = p

def ClusterFactor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → F48.jvProd χ C = χ.prod true * χ.prod false

end DualRoot

section Inputs5

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def WFFacts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 →
    F48.levProd χ C l * F48.levProd χ C l = 1) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ l →
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) a = -a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ) (v : B →₀ ℝ),
    (∀ e ∈ C, e ∈ lev χ l → F16.CoxeterMatrix.geometricForm M e v = 0) →
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v = v) ∧
  (∀ (C : Finset (B →₀ ℝ)) (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), levIdx χ a ≠ θ + 1 →
    dualRoot cs χ C (θ + 1) a =
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1)) (dualRoot cs χ C θ a)) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C →
    levIdx χ a = θ + 1 → dualRoot cs χ C (θ + 1) a = a ∧ dualRoot cs χ C θ a = a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → levIdx χ a ≠ 0 →
    dualRoot cs χ C (χ.order + 1) a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a))) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ 0 →
    dualRoot cs χ C (χ.order + 1) a = -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a ∧
      dualRoot cs χ C 0 a = a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ ≤ χ.order + 1 →
    chainU χ C θ * ((χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
      (χ.prod true * χ.prod false)) = χ.prod true * χ.prod false) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ),
    b = ∑ e ∈ C, g e • winLift χ θ e → ∀ (a : B →₀ ℝ), a ∈ C →
    g a = -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (e a : B →₀ ℝ), e ∈ C → a ∈ C →
    2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) = if e = a then 1 else 0) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (a : B →₀ ℝ), a ∈ C →
    dualRoot cs χ C θ a ∈ roots cs)

def PartnerGap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → ∀ (a2 : B →₀ ℝ), a2 ∉ C →
    IsCluster χ (insert a2 (C.erase a)) →
    levIdx χ a + 2 ≤ levIdx χ a2 + χ.order + 2 ∧ levIdx χ a2 + 2 ≤ levIdx χ a + χ.order + 2 ∧
      (levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a)

def OrdSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ b ∈ aPos cs, ∀ g : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → 0 ≤ g a) ∧
      (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → g a ≤ 0)

end Inputs5

section Gram

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def GramLabel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end Gram

section Wall

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def wallRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (a : B →₀ ℝ) : B →₀ ℝ :=
  -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) (dualRoot cs χ C (χ.order + 1) a)

/-- (CLASSES).  `b` is CROSSING for the exchange pair `(a, a2)`: exactly one of `a`, `a2` is
lifted in `b`'s window `levIdx b + 1` (`winLift` lifts the roots of level `> θ`). -/
def Crossing [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a a2 b : B →₀ ℝ) : Prop :=
  Xor' (levIdx χ b + 1 < levIdx χ a) (levIdx χ b + 1 < levIdx χ a2)

def LabelWindow [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ) (g : (B →₀ ℝ) → ℝ),
    b = ∑ a ∈ C, g a • winLift χ (p + 1) a →
    labelY cs χ C p b = ∑ a ∈ C, (winSign χ (p + 1) a * g a) • xv χ a

/-- (THEOREM SCG).  ROW SIGN COHERENCE: for clusters `C`, `C'` and `a ∈ C`, the window
coordinates at `a` of the roots `b ∈ C'` (each in its own window `levIdx b + 1`) are all `≥ 0` or all `≤ 0`. -/
def SCG [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ C' : Finset (B →₀ ℝ), IsCluster χ C' → ∀ a ∈ C,
    ∀ g : (B →₀ ℝ) → (B →₀ ℝ) → ℝ, (∀ b ∈ C', b = ∑ e ∈ C, g b e • winLift χ (levIdx χ b + 1) e) →
      (∀ b ∈ C', 0 ≤ g b a) ∨ (∀ b ∈ C', g b a ≤ 0)

end Wall

section CarbonHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma wf_levProd_apply_mem [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ l →
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) a = -a :=
  hWF.2.1

private lemma wf_levProd_apply_orth [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ) (v : B →₀ ℝ),
      (∀ e ∈ C, e ∈ lev χ l → F16.CoxeterMatrix.geometricForm M e v = 0) →
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v = v :=
  hWF.2.2.1

private lemma wf_cf0_window [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ ≤ χ.order + 1 →
      chainU χ C θ * ((χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
        (χ.prod true * χ.prod false)) = χ.prod true * χ.prod false :=
  hWF.2.2.2.2.2.2.2.1

private lemma wf_orth_dualRoot [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (e a : B →₀ ℝ), e ∈ C → a ∈ C →
      2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) =
        if e = a then 1 else 0 :=
  hWF.2.2.2.2.2.2.2.2.2.1

private lemma wf_dualRoot_mem_roots [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (a : B →₀ ℝ), a ∈ C →
      dualRoot cs χ C θ a ∈ roots cs :=
  hWF.2.2.2.2.2.2.2.2.2.2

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

private lemma winSign_mul_self [Fintype B] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    winSign χ θ a * winSign χ θ a = 1 := by
  unfold winSign
  split_ifs <;> ring

private lemma cluster_subset_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) : ∀ e ∈ C, e ∈ aPos cs := by
  classical
  intro e he
  have h1 := hC.1
  unfold gammaC at h1
  rw [Finset.mem_filter, Finset.mem_powerset] at h1
  exact h1.1 he

private lemma cluster_compat [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ C) (hf : f ∈ C) (hne : e ≠ f) :
    Compat χ e f := by
  classical
  have h1 := hC.1
  unfold gammaC at h1
  rw [Finset.mem_filter] at h1
  exact h1.2 e he f hf hne

private lemma cluster_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) : C.card = Fintype.card B := by
  obtain ⟨_, g, hg_mem, hCg, hg_card⟩ := F60.gamma_pure cs χ C hC.1
  rw [hC.2 g hg_mem hCg]
  exact hg_card

private lemma isCluster_of_mem_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {C : Finset (B →₀ ℝ)} (hmem : C ∈ gammaC χ) (hcard : C.card = Fintype.card B) : IsCluster χ C := by
  refine ⟨hmem, fun D hD hCD => ?_⟩
  have hD_le : D.card ≤ C.card := by
    rw [hcard]
    exact (F60.gamma_pure cs χ D hD).1
  exact Finset.eq_of_subset_of_card_le hCD hD_le

/-- The statements' `insert v (C.erase x)` is built without `[DecidableEq B]` (Mathlib's
`FunLike.toDecidableEq`); a proof under `classical` builds `Finsupp.instDecidableEq`.  The two `DecidableEq`
instances are equal (Subsingleton), so `IsCluster` of the flipped set does not depend on the instance. -/
private lemma isCluster_insert_erase_inst [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (i1 i2 : DecidableEq (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) (x v : B →₀ ℝ)
    (h : IsCluster χ (@Insert.insert _ _ (@Finset.instInsert _ i1) v (@Finset.erase _ i1 C x))) :
    IsCluster χ (@Insert.insert _ _ (@Finset.instInsert _ i2) v (@Finset.erase _ i2 C x)) := by
  obtain rfl : i1 = i2 := by
    funext p q
    exact Subsingleton.elim _ _
  exact h

/-- Membership in the flipped set, stated (like the statements) without `[DecidableEq B]`. -/
private lemma mem_insert_erase_iff [Fintype B] (C : Finset (B →₀ ℝ)) (a a2 x : B →₀ ℝ) :
    x ∈ insert a2 (C.erase a) ↔ x = a2 ∨ (x ≠ a ∧ x ∈ C) := by
  rw [Finset.mem_insert, Finset.mem_erase]

private lemma exists_exchange_partner [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) :
    ∃ a2 : B →₀ ℝ, a2 ∉ C ∧ IsCluster χ (insert a2 (C.erase a)) := by
  classical
  have hC_card : C.card = Fintype.card B := cluster_card cs χ hC
  have hR_mem : C.erase a ∈ gammaC χ := by
    have h1 := hC.1
    unfold gammaC at h1 ⊢
    rw [Finset.mem_filter, Finset.mem_powerset] at h1 ⊢
    refine ⟨fun x hx => h1.1 (Finset.mem_of_mem_erase hx), fun x hx y hy hxy => ?_⟩
    exact h1.2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
  have hR_card : (C.erase a).card + 1 = Fintype.card B := by
    rw [Finset.card_erase_add_one ha, hC_card]
  let F : Finset (Finset (B →₀ ℝ)) :=
    (gammaC χ).filter (fun f => C.erase a ⊆ f ∧ f.card = Fintype.card B)
  have hridge : F.card = 2 := F60.gamma_ridge2 cs χ (C.erase a) hR_mem hR_card
  have hCF_mem : C ∈ F := Finset.mem_filter.mpr ⟨hC.1, Finset.erase_subset a C, hC_card⟩
  have hF_erase_card : (F.erase C).card = F.card - 1 := Finset.card_erase_of_mem hCF_mem
  have hF_nonempty : (F.erase C).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C2, hC2_er⟩ := hF_nonempty
  have hC2_ne_C : C2 ≠ C := (Finset.mem_erase.mp hC2_er).1
  have hC2_F : C2 ∈ F := (Finset.mem_erase.mp hC2_er).2
  have hC2_gamma : C2 ∈ gammaC χ := (Finset.mem_filter.mp hC2_F).1
  have hR_sub_C2 : C.erase a ⊆ C2 := (Finset.mem_filter.mp hC2_F).2.1
  have hC2_card : C2.card = Fintype.card B := (Finset.mem_filter.mp hC2_F).2.2
  have hnot_sub : ¬ (C2 ⊆ C.erase a) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨a2, ha2_C2, ha2_not_R⟩ := Finset.not_subset.mp hnot_sub
  have hins_sub : insert a2 (C.erase a) ⊆ C2 :=
    Finset.insert_subset_iff.mpr ⟨ha2_C2, hR_sub_C2⟩
  have hins_card : (insert a2 (C.erase a)).card = C2.card := by
    rw [Finset.card_insert_of_notMem ha2_not_R, hR_card, hC2_card]
  have hins_eq : insert a2 (C.erase a) = C2 :=
    Finset.eq_of_subset_of_card_le hins_sub (le_of_eq hins_card.symm)
  have ha2_not_C : a2 ∉ C := by
    intro ha2_C
    have ha2_eq_a : a2 = a := by
      by_contra hne
      exact ha2_not_R (Finset.mem_erase.mpr ⟨hne, ha2_C⟩)
    apply hC2_ne_C
    rw [← hins_eq, ha2_eq_a, Finset.insert_erase ha]
  refine ⟨a2, ha2_not_C, ?_⟩
  have hC2cl : IsCluster χ C2 := isCluster_of_mem_card cs χ hC2_gamma hC2_card
  rw [← hins_eq] at hC2cl
  exact isCluster_insert_erase_inst χ _ _ C a a2 hC2cl

private lemma xv_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    xv χ 0 = 0 := by
  refine (F48.XApi.xv_eq_iff cs χ 0 0).mpr ?_
  rw [map_zero, sub_zero]

private lemma form_eq_zero_of_forall [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {u : B →₀ ℝ} (hu : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M u v = 0) : u = 0 := by
  let H : Subgroup W :=
    { carrier := {w : W | CoxeterSystem.geometricRepresentation cs w u = u}
      mul_mem' := by
        intro w1 w2 hw1 hw2
        have hw1' : CoxeterSystem.geometricRepresentation cs w1 u = u := hw1
        have hw2' : CoxeterSystem.geometricRepresentation cs w2 u = u := hw2
        change CoxeterSystem.geometricRepresentation cs (w1 * w2) u = u
        rw [F16.Glue.geometricRepresentation_mul_apply, hw2', hw1']
      one_mem' := F16.Glue.geometricRepresentation_one_apply cs u
      inv_mem' := by
        intro w hw
        have hw' : CoxeterSystem.geometricRepresentation cs w u = u := hw
        change CoxeterSystem.geometricRepresentation cs w⁻¹ u = u
        calc
          CoxeterSystem.geometricRepresentation cs w⁻¹ u
              = CoxeterSystem.geometricRepresentation cs w⁻¹
                  (CoxeterSystem.geometricRepresentation cs w u) := by rw [hw']
          _ = u := F16.Glue.geometricRepresentation_inv_apply_apply cs w u }
  have hpara : parabolic cs (Set.univ : Set B) ≤ H := by
    rw [F16.Glue.parabolic_le_iff cs]
    intro i _
    change CoxeterSystem.geometricRepresentation cs (cs.simple i) u = u
    rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_comm (M := M) (simpleRoot i) u,
      hu (simpleRoot i), mul_zero, zero_smul, sub_zero]
  have htop : (⊤ : Subgroup W) ≤ H := by
    rw [← F16.Glue.parabolic_univ cs]
    exact hpara
  have hc_mem : χ.prod true * χ.prod false ∈ (⊤ : Subgroup W) := trivial
  have hc_fix : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) u = u :=
    htop hc_mem
  have hxv : xv χ 0 = u := by
    refine (F48.XApi.xv_eq_iff cs χ 0 u).mpr ?_
    rw [hc_fix, sub_self]
  rw [← hxv, xv_zero cs χ]

private lemma wallRoot_form_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (a e : B →₀ ℝ) (ha : a ∈ C) (he : e ∈ C) :
    2 * F16.CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (xv χ e) = if e = a then 1 else 0 := by
  have he_le : levIdx χ e ≤ χ.order + 1 := (hLP.1 (cluster_subset_aPos hC e he)).1
  have hlift : winLift χ (χ.order + 1) e = e := by
    unfold winLift
    exact ite_true_of he_le
  have horth := wf_orth_dualRoot hWF C hC (χ.order + 1) e a he ha
  rw [hlift] at horth
  let c : W := χ.prod true * χ.prod false
  let ρ : B →₀ ℝ := dualRoot cs χ C (χ.order + 1) a
  have hform : F16.CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (xv χ e) =
      F16.CoxeterMatrix.geometricForm M e (xv χ ρ) := by
    change F16.CoxeterMatrix.geometricForm M (-CoxeterSystem.geometricRepresentation cs c⁻¹ ρ) (xv χ e) =
      F16.CoxeterMatrix.geometricForm M e (xv χ ρ)
    rw [map_neg, LinearMap.neg_apply]
    have hinv : F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs c⁻¹ ρ) (xv χ e) =
        F16.CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs c (xv χ e)) := by
      calc
        F16.CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs c⁻¹ ρ) (xv χ e)
            = F16.CoxeterMatrix.geometricForm M
                (CoxeterSystem.geometricRepresentation cs c (CoxeterSystem.geometricRepresentation cs c⁻¹ ρ))
                (CoxeterSystem.geometricRepresentation cs c (xv χ e)) :=
              (F16.Glue.geometricForm_geometricRepresentation cs c _ _).symm
        _ = F16.CoxeterMatrix.geometricForm M ρ (CoxeterSystem.geometricRepresentation cs c (xv χ e)) := by
              rw [F16.Glue.geometricRepresentation_apply_inv_apply]
    rw [hinv, F48.XApi.geometricForm_cox_xv cs χ ρ e, neg_neg,
      F16.Glue.geometricForm_comm (M := M) (xv χ ρ) e]
  rw [hform]
  exact horth

private lemma reverse_range_succ (n : ℕ) :
    (List.range (n + 1)).reverse = n :: (List.range n).reverse := by
  rw [List.range_succ, List.reverse_append]
  rfl

private lemma filter_cons_true {α : Type*} (p : α → Bool) (x : α) (xs : List α) (h : p x = true) :
    (x :: xs).filter p = x :: xs.filter p := by
  simp [List.filter, h]

private lemma filter_cons_false {α : Type*} (p : α → Bool) (x : α) (xs : List α) (h : p x = false) :
    (x :: xs).filter p = xs.filter p := by
  simp [List.filter, h]

private lemma list_map_eq_of_mem {α β : Type*} {l : List α} {f g : α → β}
    (h : ∀ x ∈ l, f x = g x) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map]
    rw [h x (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))]

private lemma list_filter_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter]
    rw [h x (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))]

private lemma filter_range_le_all (θ m : ℕ) (hm : m ≤ θ + 1) :
    ((List.range m).reverse).filter (fun i => decide (i ≤ θ)) = (List.range m).reverse := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [reverse_range_succ, filter_cons_true (fun i => decide (i ≤ θ)) k _ (decide_eq_true (by omega)),
      ih (by omega)]

private lemma filter_range_nil_of (p : ℕ → Bool) (m : ℕ) (hp : ∀ l, l < m → p l = false) :
    ((List.range m).reverse).filter p = [] := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [reverse_range_succ, filter_cons_false p k _ (hp k (by omega)),
      ih (fun l hl => hp l (by omega))]

private lemma filter_range_gt_nil (θ j m : ℕ) (hj : j ≤ θ) :
    ((List.range m).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) = [] :=
  filter_range_nil_of (fun l => decide (θ < l ∧ l ≤ j)) m (fun l _ => decide_eq_false (by omega))

private lemma filter_range_split (θ l₀ j m : ℕ) (hθ : θ < l₀) (hl₀j : l₀ ≤ j) (hl₀m : l₀ < m) :
    ((List.range m).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) =
      ((List.range m).reverse).filter (fun l => decide (l₀ < l ∧ l ≤ j)) ++
        [l₀] ++
        ((List.range m).reverse).filter (fun l => decide (θ < l ∧ l < l₀)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hkl : k = l₀
    · subst hkl
      have hhi : ((List.range (k + 1)).reverse).filter (fun l => decide (k < l ∧ l ≤ j)) = [] :=
        filter_range_nil_of (fun l => decide (k < l ∧ l ≤ j)) (k + 1)
          (fun l hl => decide_eq_false (by omega))
      have hlo : ((List.range (k + 1)).reverse).filter (fun l => decide (θ < l ∧ l < k)) =
          ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l < k)) := by
        rw [reverse_range_succ, filter_cons_false (fun l => decide (θ < l ∧ l < k)) k _
          (decide_eq_false (by omega))]
      have hall : ((List.range (k + 1)).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) =
          k :: ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) := by
        rw [reverse_range_succ, filter_cons_true (fun l => decide (θ < l ∧ l ≤ j)) k _
          (decide_eq_true (show θ < k ∧ k ≤ j from ⟨hθ, hl₀j⟩))]
      have hcongr : ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) =
          ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l < k)) := by
        refine list_filter_congr fun x hx => ?_
        have hx_lt : x < k := List.mem_range.mp (List.mem_reverse.mp hx)
        by_cases h1 : θ < x
        · rw [decide_eq_true ⟨h1, by omega⟩, decide_eq_true ⟨h1, hx_lt⟩]
        · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rw [hall, hcongr, hhi, hlo]
      rfl
    · have hl₀k : l₀ < k := by omega
      have hlo : ((List.range (k + 1)).reverse).filter (fun l => decide (θ < l ∧ l < l₀)) =
          ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l < l₀)) := by
        rw [reverse_range_succ, filter_cons_false (fun l => decide (θ < l ∧ l < l₀)) k _
          (decide_eq_false (by omega))]
      by_cases hkj : k ≤ j
      · have hall : ((List.range (k + 1)).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) =
            k :: ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) := by
          rw [reverse_range_succ, filter_cons_true (fun l => decide (θ < l ∧ l ≤ j)) k _
            (decide_eq_true (show θ < k ∧ k ≤ j from ⟨by omega, hkj⟩))]
        have hhi : ((List.range (k + 1)).reverse).filter (fun l => decide (l₀ < l ∧ l ≤ j)) =
            k :: ((List.range k).reverse).filter (fun l => decide (l₀ < l ∧ l ≤ j)) := by
          rw [reverse_range_succ, filter_cons_true (fun l => decide (l₀ < l ∧ l ≤ j)) k _
            (decide_eq_true (show l₀ < k ∧ k ≤ j from ⟨hl₀k, hkj⟩))]
        rw [hall, hhi, hlo, ih hl₀k]
        simp only [List.cons_append]
      · have hall : ((List.range (k + 1)).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) =
            ((List.range k).reverse).filter (fun l => decide (θ < l ∧ l ≤ j)) := by
          rw [reverse_range_succ, filter_cons_false (fun l => decide (θ < l ∧ l ≤ j)) k _
            (decide_eq_false (by omega))]
        have hhi : ((List.range (k + 1)).reverse).filter (fun l => decide (l₀ < l ∧ l ≤ j)) =
            ((List.range k).reverse).filter (fun l => decide (l₀ < l ∧ l ≤ j)) := by
          rw [reverse_range_succ, filter_cons_false (fun l => decide (l₀ < l ∧ l ≤ j)) k _
            (decide_eq_false (by omega))]
        rw [hall, hhi, hlo, ih hl₀k]

private lemma chainV_eq_conj_levRange [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) :
    chainV χ C θ =
      (χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) * (χ.prod true * χ.prod false) := by
  by_cases hθ : θ ≤ χ.order + 1
  · have hcf0 := wf_cf0_window hWF C hC θ hθ
    unfold chainV
    calc
      (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)
          = (chainU χ C θ)⁻¹ * (chainU χ C θ *
              ((χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
                (χ.prod true * χ.prod false))) := by
              conv_lhs => rw [← hcf0]
      _ = (χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
            (χ.prod true * χ.prod false) := by group
  · have hU : chainU χ C θ = χ.prod true * χ.prod false := by
      calc
        chainU χ C θ = F48.jvProd χ C := by
          unfold chainU F48.jvProd
          rw [filter_range_le_all θ (χ.order + 2) (by omega)]
        _ = χ.prod true * χ.prod false := hCF C hC
    have hL : levRange χ C θ (χ.order + 1) = 1 := by
      unfold levRange
      rw [filter_range_gt_nil θ (χ.order + 1) (χ.order + 2) (by omega)]
      rfl
    unfold chainV
    rw [hU, hL]
    group

private lemma levProd_eq_of_same [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLO : LevOrth cs χ)
    {D1 D2 : Finset (B →₀ ℝ)} (hD1 : IsCluster χ D1) (hD2 : IsCluster χ D2)
    {l : ℕ} (hl : l ≤ χ.order + 1)
    (hsame : ∀ x : B →₀ ℝ, (x ∈ D1 ∧ x ∈ lev χ l) ↔ (x ∈ D2 ∧ x ∈ lev χ l)) :
    F48.levProd χ D1 l = F48.levProd χ D2 l := by
  classical
  apply F16.Glue.geometricRepresentation_injective cs
  refine LinearMap.ext fun v => ?_
  let S : Finset (B →₀ ℝ) := D1.filter (fun x => x ∈ lev χ l)
  let v_perp : B →₀ ℝ := v - ∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e
  have horth_S : ∀ f ∈ D1, f ∈ lev χ l → F16.CoxeterMatrix.geometricForm M f v_perp = 0 := by
    intro f hf_D1 hf_lev
    have hf_S : f ∈ S := Finset.mem_filter.mpr ⟨hf_D1, hf_lev⟩
    have hf_root : f ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hD1 f hf_D1)
    have hff : F16.CoxeterMatrix.geometricForm M f f = 1 := F48.RootApi.geometricForm_root_self cs hf_root
    have hsum : F16.CoxeterMatrix.geometricForm M f (∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e) =
        F16.CoxeterMatrix.geometricForm M f v := by
      rw [map_sum]
      have hsingle : ∑ e ∈ S, (F16.CoxeterMatrix.geometricForm M f)
            (F16.CoxeterMatrix.geometricForm M e v • e) =
          (F16.CoxeterMatrix.geometricForm M f) (F16.CoxeterMatrix.geometricForm M f v • f) := by
        refine Finset.sum_eq_single f (fun e he_S he_ne => ?_) (fun hf_not => absurd hf_S hf_not)
        have he_lev : e ∈ lev χ l := (Finset.mem_filter.mp he_S).2
        rw [map_smul, smul_eq_mul, hLO l hl f hf_lev e he_lev (Ne.symm he_ne), mul_zero]
      rw [hsingle, map_smul, smul_eq_mul, hff, mul_one]
    show F16.CoxeterMatrix.geometricForm M f (v - ∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e) = 0
    rw [map_sub, hsum, sub_self]
  have hv_decomp : v = v_perp + ∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e :=
    (sub_add_cancel v _).symm
  have h1_perp : CoxeterSystem.geometricRepresentation cs (F48.levProd χ D1 l) v_perp = v_perp :=
    wf_levProd_apply_orth hWF D1 hD1 l v_perp horth_S
  have h2_perp : CoxeterSystem.geometricRepresentation cs (F48.levProd χ D2 l) v_perp = v_perp :=
    wf_levProd_apply_orth hWF D2 hD2 l v_perp (fun f hf_D2 hf_lev =>
      horth_S f ((hsame f).mpr ⟨hf_D2, hf_lev⟩).1 hf_lev)
  rw [hv_decomp, map_add, map_add, h1_perp, h2_perp, map_sum, map_sum]
  refine congrArg (v_perp + ·) ?_
  refine Finset.sum_congr rfl fun e he_S => ?_
  have he_D1 : e ∈ D1 := (Finset.mem_filter.mp he_S).1
  have he_lev : e ∈ lev χ l := (Finset.mem_filter.mp he_S).2
  have he_D2 : e ∈ D2 := ((hsame e).mp ⟨he_D1, he_lev⟩).1
  rw [map_smul, map_smul, wf_levProd_apply_mem hWF D1 hD1 l hl e he_D1 he_lev,
    wf_levProd_apply_mem hWF D2 hD2 l hl e he_D2 he_lev]

private lemma levProd_flip_at_level [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLO : LevOrth cs χ)
    {C C2 : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha : a ∈ C)
    (hC2 : IsCluster χ C2) (hmem2 : ∀ x, x ∈ C2 ↔ x = a2 ∨ (x ≠ a ∧ x ∈ C)) {l₀ : ℕ} (hl₀ : l₀ ≤ χ.order + 1)
    (ha_lev : a ∈ lev χ l₀) (ha2_nlev : a2 ∉ lev χ l₀) :
    F48.levProd χ C l₀ = rootRefl cs a * F48.levProd χ C2 l₀ := by
  classical
  have ha_root : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hC a ha)
  have haa : F16.CoxeterMatrix.geometricForm M a a = 1 := F48.RootApi.geometricForm_root_self cs ha_root
  apply F16.Glue.geometricRepresentation_injective cs
  refine LinearMap.ext fun v => ?_
  let S : Finset (B →₀ ℝ) := C.filter (fun x => x ∈ lev χ l₀)
  let v_perp : B →₀ ℝ := v - ∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e
  have horth_S : ∀ f ∈ C, f ∈ lev χ l₀ → F16.CoxeterMatrix.geometricForm M f v_perp = 0 := by
    intro f hf_C hf_lev
    have hf_S : f ∈ S := Finset.mem_filter.mpr ⟨hf_C, hf_lev⟩
    have hf_root : f ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hC f hf_C)
    have hff : F16.CoxeterMatrix.geometricForm M f f = 1 := F48.RootApi.geometricForm_root_self cs hf_root
    have hsum : F16.CoxeterMatrix.geometricForm M f (∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e) =
        F16.CoxeterMatrix.geometricForm M f v := by
      rw [map_sum]
      have hsingle : ∑ e ∈ S, (F16.CoxeterMatrix.geometricForm M f)
            (F16.CoxeterMatrix.geometricForm M e v • e) =
          (F16.CoxeterMatrix.geometricForm M f) (F16.CoxeterMatrix.geometricForm M f v • f) := by
        refine Finset.sum_eq_single f (fun e he_S he_ne => ?_) (fun hf_not => absurd hf_S hf_not)
        have he_lev : e ∈ lev χ l₀ := (Finset.mem_filter.mp he_S).2
        rw [map_smul, smul_eq_mul, hLO l₀ hl₀ f hf_lev e he_lev (Ne.symm he_ne), mul_zero]
      rw [hsingle, map_smul, smul_eq_mul, hff, mul_one]
    show F16.CoxeterMatrix.geometricForm M f (v - ∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e) = 0
    rw [map_sub, hsum, sub_self]
  have hv_decomp : v = v_perp + ∑ e ∈ S, F16.CoxeterMatrix.geometricForm M e v • e :=
    (sub_add_cancel v _).symm
  have h1_perp : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l₀) v_perp = v_perp :=
    wf_levProd_apply_orth hWF C hC l₀ v_perp horth_S
  have h2_perp : CoxeterSystem.geometricRepresentation cs
      (rootRefl cs a * F48.levProd χ C2 l₀) v_perp = v_perp := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    have hC2_perp : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C2 l₀) v_perp = v_perp := by
      refine wf_levProd_apply_orth hWF C2 hC2 l₀ v_perp (fun f hf_C2 hf_lev => ?_)
      rcases (hmem2 f).mp hf_C2 with rfl | ⟨_, hf_C⟩
      · exact absurd hf_lev ha2_nlev
      · exact horth_S f hf_C hf_lev
    rw [hC2_perp, F48.RootApi.rootRefl_apply cs ha_root v_perp, horth_S a ha ha_lev, mul_zero,
      zero_smul, sub_zero]
  rw [hv_decomp, map_add, map_add, h1_perp, h2_perp, map_sum, map_sum]
  refine congrArg (v_perp + ·) ?_
  refine Finset.sum_congr rfl fun e he_S => ?_
  have he_C : e ∈ C := (Finset.mem_filter.mp he_S).1
  have he_lev : e ∈ lev χ l₀ := (Finset.mem_filter.mp he_S).2
  rw [map_smul, map_smul, wf_levProd_apply_mem hWF C hC l₀ hl₀ e he_C he_lev]
  refine congrArg (F16.CoxeterMatrix.geometricForm M e v • ·) ?_
  rw [F16.Glue.geometricRepresentation_mul_apply]
  by_cases hea : e = a
  · rw [hea]
    have hC2_a : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C2 l₀) a = a := by
      refine wf_levProd_apply_orth hWF C2 hC2 l₀ a (fun f hf_C2 hf_lev => ?_)
      rcases (hmem2 f).mp hf_C2 with rfl | ⟨hf_ne, _⟩
      · exact absurd hf_lev ha2_nlev
      · exact hLO l₀ hl₀ f hf_lev a ha_lev hf_ne
    rw [hC2_a, F48.RootApi.rootRefl_apply cs ha_root a, haa, mul_one]
    calc
      -a = (-1 : ℝ) • a := (neg_one_smul ℝ a).symm
      _ = ((1 : ℝ) - (2 : ℝ)) • a := by norm_num
      _ = (1 : ℝ) • a - (2 : ℝ) • a := sub_smul 1 2 a
      _ = a - (2 : ℝ) • a := by rw [one_smul]
  · have he_C2 : e ∈ C2 := (hmem2 e).mpr (Or.inr ⟨hea, he_C⟩)
    rw [wf_levProd_apply_mem hWF C2 hC2 l₀ hl₀ e he_C2 he_lev, map_neg,
      F48.RootApi.rootRefl_apply cs ha_root e, hLO l₀ hl₀ a ha_lev e he_lev (Ne.symm hea),
      mul_zero, zero_smul, sub_zero]

private lemma mirror_cross_hi [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (b : B →₀ ℝ)
    (h1 : levIdx χ b + 1 < levIdx χ a) (h2 : ¬ (levIdx χ b + 1 < levIdx χ a2)) :
    labelY cs χ (insert a2 (C.erase a)) (levIdx χ b) b =
      CoxeterSystem.geometricRepresentation cs (rootRefl cs (wallRoot cs χ C a)) (labelY cs χ C (levIdx χ b) b) := by
  let C2 : Finset (B →₀ ℝ) := insert a2 (C.erase a)
  let θ : ℕ := levIdx χ b + 1
  let l₀ : ℕ := levIdx χ a
  have ha_apos : a ∈ aPos cs := cluster_subset_aPos hC a ha
  have hl₀_le : l₀ ≤ χ.order + 1 := (hLP.1 ha_apos).1
  have ha_lev : a ∈ lev χ l₀ := (hLP.1 ha_apos).2
  have ha_root : a ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs ha_apos
  have ha2_le : levIdx χ a2 ≤ θ := Nat.le_of_not_lt h2
  have ha2_nlev : a2 ∉ lev χ l₀ := by
    intro ha2_l
    have hidx := hLP.2 hl₀_le ha2_l
    omega
  have hsplit := filter_range_split θ l₀ (χ.order + 1) (χ.order + 2) h1 hl₀_le (by omega)
  have hLR_C : levRange χ C θ (χ.order + 1) =
      levRange χ C l₀ (χ.order + 1) * F48.levProd χ C l₀ *
        ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (θ < l ∧ l < l₀))).map
          (F48.levProd χ C)).prod := by
    unfold levRange
    rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
  have hLR_C2 : levRange χ C2 θ (χ.order + 1) =
      levRange χ C2 l₀ (χ.order + 1) * F48.levProd χ C2 l₀ *
        ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (θ < l ∧ l < l₀))).map
          (F48.levProd χ C2)).prod := by
    unfold levRange
    rw [hsplit, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
  have hA_eq : levRange χ C2 l₀ (χ.order + 1) = levRange χ C l₀ (χ.order + 1) := by
    unfold levRange
    refine congrArg List.prod ?_
    refine list_map_eq_of_mem fun l hl_mem => ?_
    have hl_cond : l₀ < l ∧ l ≤ χ.order + 1 := of_decide_eq_true (List.mem_filter.mp hl_mem).2
    refine levProd_eq_of_same cs χ hWF hLO hC2 hC hl_cond.2 (fun x => ?_)
    have hx_ne_a : x ∈ lev χ l → x ≠ a := by
      intro hxl hxa
      rw [hxa] at hxl
      have := hLP.2 hl_cond.2 hxl
      omega
    have hx_ne_a2 : x ∈ lev χ l → x ≠ a2 := by
      intro hxl hxa2
      rw [hxa2] at hxl
      have := hLP.2 hl_cond.2 hxl
      omega
    constructor
    · rintro ⟨hx_C2, hxl⟩
      rcases Finset.mem_insert.mp hx_C2 with rfl | hx_er
      · exact absurd rfl (hx_ne_a2 hxl)
      · exact ⟨Finset.mem_of_mem_erase hx_er, hxl⟩
    · rintro ⟨hx_C, hxl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne_a hxl, hx_C⟩), hxl⟩
  have hQ_eq :
      ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (θ < l ∧ l < l₀))).map
        (F48.levProd χ C2)).prod =
      ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (θ < l ∧ l < l₀))).map
        (F48.levProd χ C)).prod := by
    refine congrArg List.prod ?_
    refine list_map_eq_of_mem fun l hl_mem => ?_
    have hl_cond : θ < l ∧ l < l₀ := of_decide_eq_true (List.mem_filter.mp hl_mem).2
    have hl_le : l ≤ χ.order + 1 := by omega
    refine levProd_eq_of_same cs χ hWF hLO hC2 hC hl_le (fun x => ?_)
    have hx_ne_a : x ∈ lev χ l → x ≠ a := by
      intro hxl hxa
      rw [hxa] at hxl
      have := hLP.2 hl_le hxl
      omega
    have hx_ne_a2 : x ∈ lev χ l → x ≠ a2 := by
      intro hxl hxa2
      rw [hxa2] at hxl
      have := hLP.2 hl_le hxl
      omega
    constructor
    · rintro ⟨hx_C2, hxl⟩
      rcases Finset.mem_insert.mp hx_C2 with rfl | hx_er
      · exact absurd rfl (hx_ne_a2 hxl)
      · exact ⟨Finset.mem_of_mem_erase hx_er, hxl⟩
    · rintro ⟨hx_C, hxl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne_a hxl, hx_C⟩), hxl⟩
  have hmid : F48.levProd χ C l₀ = rootRefl cs a * F48.levProd χ C2 l₀ :=
    levProd_flip_at_level cs χ hWF hLO hC ha hC2 (fun x => mem_insert_erase_iff C a a2 x) hl₀_le ha_lev
      ha2_nlev
  have hdual : dualRoot cs χ C (χ.order + 1) a =
      CoxeterSystem.geometricRepresentation cs (levRange χ C l₀ (χ.order + 1)) a := by
    unfold dualRoot
    exact ite_true_of hl₀_le
  have hLR_rel : levRange χ C θ (χ.order + 1) =
      rootRefl cs (dualRoot cs χ C (χ.order + 1) a) * levRange χ C2 θ (χ.order + 1) := by
    rw [hdual, F48.RootApi.rootRefl_conj cs ha_root (levRange χ C l₀ (χ.order + 1)),
      hLR_C, hLR_C2, hA_eq, hQ_eq, hmid]
    group
  have hρ_root : dualRoot cs χ C (χ.order + 1) a ∈ roots cs :=
    wf_dualRoot_mem_roots hWF C hC (χ.order + 1) a ha
  have hcρ_root :
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹
        (dualRoot cs χ C (χ.order + 1) a) ∈ roots cs :=
    F16.Glue.geometricRepresentation_mem_roots cs (χ.prod true * χ.prod false)⁻¹ hρ_root
  have hwall_root : wallRoot cs χ C a ∈ roots cs :=
    (F16.Glue.neg_mem_roots_iff cs _).mpr hcρ_root
  have hrefl_wall : rootRefl cs (wallRoot cs χ C a) =
      (χ.prod true * χ.prod false)⁻¹ * rootRefl cs (dualRoot cs χ C (χ.order + 1) a) *
        (χ.prod true * χ.prod false) := by
    unfold wallRoot
    rw [F48.RootApi.rootRefl_neg cs hcρ_root,
      F48.RootApi.rootRefl_conj cs hρ_root (χ.prod true * χ.prod false)⁻¹]
    group
  have hCV_rel : chainV χ C θ = rootRefl cs (wallRoot cs χ C a) * chainV χ C2 θ := by
    rw [chainV_eq_conj_levRange cs χ hWF hCF C hC θ,
      chainV_eq_conj_levRange cs χ hWF hCF C2 hC2 θ, hLR_rel, hrefl_wall]
    group
  have hCV_C2 : chainV χ C2 θ = rootRefl cs (wallRoot cs χ C a) * chainV χ C θ := by
    rw [hCV_rel, ← mul_assoc, F48.RootApi.rootRefl_mul_self cs hwall_root, one_mul]
  unfold labelY
  change CoxeterSystem.geometricRepresentation cs (chainV χ C2 θ) (xv χ b) =
    CoxeterSystem.geometricRepresentation cs (rootRefl cs (wallRoot cs χ C a))
      (CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ b))
  rw [hCV_C2, F16.Glue.geometricRepresentation_mul_apply]

end CarbonHelpers

section Mirror

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- THE WALL ROOT is a root, `B`-orthogonal to `x_e` for `e ∈ C - a`, and `2 B(σ_a, x_a) = 1`. -/
theorem wallRoot_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) :
    wallRoot cs χ C a ∈ roots cs ∧
      (∀ e ∈ C, e ≠ a → F16.CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (xv χ e) = 0) ∧
      2 * F16.CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (xv χ a) = 1 := by
  have hρ : dualRoot cs χ C (χ.order + 1) a ∈ roots cs :=
    wf_dualRoot_mem_roots hWF C hC (χ.order + 1) a ha
  have hroot : wallRoot cs χ C a ∈ roots cs := by
    unfold wallRoot
    exact (F16.Glue.neg_mem_roots_iff cs _).mpr
      (F16.Glue.geometricRepresentation_mem_roots cs _ hρ)
  refine ⟨hroot, ?_, ?_⟩
  · intro e he hne
    have h2 := wallRoot_form_xv cs χ hWF hLP C hC a e ha he
    rw [if_neg hne] at h2
    linarith
  · have h2 := wallRoot_form_xv cs χ hWF hLP C hC a a ha ha
    rw [if_pos rfl] at h2
    exact h2

/-- At a flip the two wall roots give the same reflection (`σ_(a2)(C2) = ±σ_a(C)`). -/
theorem wallRoot_partner [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (hSP : ClusterSpans χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) :
    rootRefl cs (wallRoot cs χ (insert a2 (C.erase a)) a2) = rootRefl cs (wallRoot cs χ C a) := by
  let C2 : Finset (B →₀ ℝ) := insert a2 (C.erase a)
  let σ : B →₀ ℝ := wallRoot cs χ C a
  let σ2 : B →₀ ℝ := wallRoot cs χ C2 a2
  obtain ⟨hσ_root, hσ_orth, hσ_self⟩ := wallRoot_orth cs χ hWF hCF hLO hLP C hC a ha
  have ha2_mem : a2 ∈ C2 := Finset.mem_insert_self a2 (C.erase a)
  obtain ⟨hσ2_root, hσ2_orth, _⟩ := wallRoot_orth cs χ hWF hCF hLO hLP C2 hC2 a2 ha2_mem
  let t : ℝ := 2 * F16.CoxeterMatrix.geometricForm M σ2 (xv χ a)
  let u : B →₀ ℝ := σ2 - t • σ
  have hu_C : ∀ e ∈ C, F16.CoxeterMatrix.geometricForm M u (xv χ e) = 0 := by
    intro e he
    change F16.CoxeterMatrix.geometricForm M (σ2 - t • σ) (xv χ e) = 0
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hea : e = a
    · rw [hea]
      change F16.CoxeterMatrix.geometricForm M σ2 (xv χ a) -
        (2 * F16.CoxeterMatrix.geometricForm M σ2 (xv χ a)) *
          F16.CoxeterMatrix.geometricForm M σ (xv χ a) = 0
      have hs : 2 * F16.CoxeterMatrix.geometricForm M σ (xv χ a) = 1 := hσ_self
      linear_combination (-(F16.CoxeterMatrix.geometricForm M σ2 (xv χ a))) * hs
    · have he_C2 : e ∈ C2 := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hea, he⟩)
      have he_ne_a2 : e ≠ a2 := by
        intro h_eq
        apply ha2
        rw [← h_eq]
        exact he
      rw [hσ2_orth e he_C2 he_ne_a2, hσ_orth e he hea]
      ring
  have hspan_le : Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) ≤
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M u) := by
    rw [Submodule.span_le]
    rintro y ⟨e, he, rfl⟩
    exact hu_C e he
  rw [hSP C hC] at hspan_le
  have hu_all : ∀ v : B →₀ ℝ, F16.CoxeterMatrix.geometricForm M u v = 0 := by
    intro v
    exact hspan_le Submodule.mem_top
  have hu_zero : u = 0 := form_eq_zero_of_forall cs χ hu_all
  have hσ2_eq : σ2 = t • σ := sub_eq_zero.mp hu_zero
  have ht_sq : t * t = 1 := by
    have h1 : F16.CoxeterMatrix.geometricForm M σ2 σ2 = 1 := F48.RootApi.geometricForm_root_self cs hσ2_root
    have h2 : F16.CoxeterMatrix.geometricForm M σ σ = 1 := F48.RootApi.geometricForm_root_self cs hσ_root
    rw [hσ2_eq] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [h2, mul_one] at h1
    exact h1
  change rootRefl cs σ2 = rootRefl cs σ
  rcases mul_self_eq_one_iff.mp ht_sq with ht1 | ht1
  · rw [hσ2_eq, ht1, one_smul]
  · rw [hσ2_eq, ht1, neg_one_smul, F48.RootApi.rootRefl_neg cs hσ_root]

/-- THE MIRROR LEMMA, NON-CROSSING `b`: the label does not change at the flip. -/
theorem mirror_noncross [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (b : B →₀ ℝ) (hb : b ∈ aPos cs) (hcr : ¬ Crossing χ a a2 b) :
    labelY cs χ (insert a2 (C.erase a)) (levIdx χ b) b = labelY cs χ C (levIdx χ b) b := by
  let C2 : Finset (B →₀ ℝ) := insert a2 (C.erase a)
  let θ : ℕ := levIdx χ b + 1
  unfold labelY
  refine congrArg (fun w => CoxeterSystem.geometricRepresentation cs w (xv χ b)) ?_
  change chainV χ C2 θ = chainV χ C θ
  by_cases h1 : θ < levIdx χ a <;> by_cases h2 : θ < levIdx χ a2
  · unfold chainV
    refine congrArg (fun u => u⁻¹ * (χ.prod true * χ.prod false)) ?_
    unfold chainU
    refine congrArg List.prod ?_
    refine list_map_eq_of_mem fun l hl_mem => ?_
    have hl_lt : l < χ.order + 2 := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_filter hl_mem))
    have hl_le_θ : l ≤ θ := of_decide_eq_true (List.mem_filter.mp hl_mem).2
    have hl_le_top : l ≤ χ.order + 1 := by omega
    refine levProd_eq_of_same cs χ hWF hLO hC2 hC hl_le_top (fun x => ?_)
    have hx_ne_a : x ∈ lev χ l → x ≠ a := by
      intro hxl hxa
      rw [hxa] at hxl
      have := hLP.2 hl_le_top hxl
      omega
    have hx_ne_a2 : x ∈ lev χ l → x ≠ a2 := by
      intro hxl hxa2
      rw [hxa2] at hxl
      have := hLP.2 hl_le_top hxl
      omega
    constructor
    · rintro ⟨hx_C2, hxl⟩
      rcases Finset.mem_insert.mp hx_C2 with rfl | hx_er
      · exact absurd rfl (hx_ne_a2 hxl)
      · exact ⟨Finset.mem_of_mem_erase hx_er, hxl⟩
    · rintro ⟨hx_C, hxl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne_a hxl, hx_C⟩), hxl⟩
  · exact absurd (Or.inl ⟨h1, h2⟩) hcr
  · exact absurd (Or.inr ⟨h2, h1⟩) hcr
  · rw [chainV_eq_conj_levRange cs χ hWF hCF C2 hC2 θ,
      chainV_eq_conj_levRange cs χ hWF hCF C hC θ]
    refine congrArg
      (fun r => (χ.prod true * χ.prod false)⁻¹ * r * (χ.prod true * χ.prod false)) ?_
    unfold levRange
    refine congrArg List.prod ?_
    refine list_map_eq_of_mem fun l hl_mem => ?_
    have hl_cond : θ < l ∧ l ≤ χ.order + 1 := of_decide_eq_true (List.mem_filter.mp hl_mem).2
    refine levProd_eq_of_same cs χ hWF hLO hC2 hC hl_cond.2 (fun x => ?_)
    have hx_ne_a : x ∈ lev χ l → x ≠ a := by
      intro hxl hxa
      rw [hxa] at hxl
      have := hLP.2 hl_cond.2 hxl
      omega
    have hx_ne_a2 : x ∈ lev χ l → x ≠ a2 := by
      intro hxl hxa2
      rw [hxa2] at hxl
      have := hLP.2 hl_cond.2 hxl
      omega
    constructor
    · rintro ⟨hx_C2, hxl⟩
      rcases Finset.mem_insert.mp hx_C2 with rfl | hx_er
      · exact absurd rfl (hx_ne_a2 hxl)
      · exact ⟨Finset.mem_of_mem_erase hx_er, hxl⟩
    · rintro ⟨hx_C, hxl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx_ne_a hxl, hx_C⟩), hxl⟩

/-- THE MIRROR LEMMA, CROSSING `b`: the label is reflected in the wall root. -/
theorem mirror_cross [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (hSP : ClusterSpans χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (b : B →₀ ℝ) (hb : b ∈ aPos cs) (hcr : Crossing χ a a2 b) :
    labelY cs χ (insert a2 (C.erase a)) (levIdx χ b) b =
      CoxeterSystem.geometricRepresentation cs (rootRefl cs (wallRoot cs χ C a)) (labelY cs χ C (levIdx χ b) b) := by
  rcases hcr with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact mirror_cross_hi cs χ hWF hCF hLO hLP C hC a ha a2 hC2 b h1 h2
  · let C2 : Finset (B →₀ ℝ) := insert a2 (C.erase a)
    have ha2_mem : a2 ∈ C2 := Finset.mem_insert_self a2 (C.erase a)
    have ha2_not_er : a2 ∉ C.erase a := fun h => ha2 (Finset.mem_of_mem_erase h)
    have hflip_back : insert a (C2.erase a2) = C := by
      change insert a ((insert a2 (C.erase a)).erase a2) = C
      rw [Finset.erase_insert ha2_not_er, Finset.insert_erase ha]
    have hC_back : IsCluster χ (insert a (C2.erase a2)) := by
      rw [hflip_back]
      exact hC
    have hsym := mirror_cross_hi cs χ hWF hCF hLO hLP C2 hC2 a2 ha2_mem a hC_back b h2 h1
    rw [hflip_back, wallRoot_partner cs χ hWF hCF hLO hLP hSP C hC a ha a2 ha2 hC2] at hsym
    have hσ_root : wallRoot cs χ C a ∈ roots cs :=
      (wallRoot_orth cs χ hWF hCF hLO hLP C hC a ha).1
    change labelY cs χ C2 (levIdx χ b) b =
      CoxeterSystem.geometricRepresentation cs (rootRefl cs (wallRoot cs χ C a)) (labelY cs χ C (levIdx χ b) b)
    rw [hsym, ← F16.Glue.geometricRepresentation_mul_apply,
      F48.RootApi.rootRefl_mul_self cs hσ_root, F16.Glue.geometricRepresentation_one_apply]

/-- CROSS-ZERO (relative to (G2)): a crossing and a non-crossing compatible pair have no sign clash at `a`. -/
theorem cross_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (hSP : ClusterSpans χ)
    (hLW : LabelWindow cs χ) (hG2 : GramLabel cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (b b' : B →₀ ℝ) (hb : b ∈ aPos cs) (hb' : b' ∈ aPos cs)
    (hbb : Compat χ b b') (hcr : Crossing χ a a2 b) (hncr : ¬ Crossing χ a a2 b') (g g' : (B →₀ ℝ) → ℝ)
    (hg : b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e)
    (hg' : b' = ∑ e ∈ C, g' e • winLift χ (levIdx χ b' + 1) e) :
    g a * g' a = 0 := by
  obtain ⟨hp_le, hb_lev⟩ := hLP.1 hb
  obtain ⟨hp'_le, hb'_lev⟩ := hLP.1 hb'
  obtain ⟨hσ_root, hσ_orth, hσ_self⟩ := wallRoot_orth cs χ hWF hCF hLO hLP C hC a ha
  have hg2_C := hG2 C hC b hb b' hb' hbb (levIdx χ b) (levIdx χ b') hp_le hp'_le hb_lev hb'_lev
  have hg2_C2 := hG2 (insert a2 (C.erase a)) hC2 b hb b' hb' hbb
    (levIdx χ b) (levIdx χ b') hp_le hp'_le hb_lev hb'_lev
  have heq_gram :
      CoxeterMatrix.geometricForm M (labelY cs χ (insert a2 (C.erase a)) (levIdx χ b) b)
        (labelY cs χ (insert a2 (C.erase a)) (levIdx χ b') b') =
      CoxeterMatrix.geometricForm M (labelY cs χ C (levIdx χ b) b) (labelY cs χ C (levIdx χ b') b') :=
    hg2_C2.trans hg2_C.symm
  rw [mirror_cross cs χ hWF hCF hLO hLP hSP C hC a ha a2 ha2 hC2 b hb hcr,
    mirror_noncross cs χ hWF hCF hLO hLP C hC a ha a2 ha2 hC2 b' hb' hncr,
    F48.RootApi.rootRefl_apply cs hσ_root,
    map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at heq_gram
  have hprod_form :
      (2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b) b)) *
        (2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b') b')) = 0 := by
    have h0 :
        (2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b) b)) *
          CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b') b') = 0 := by
      linarith
    calc
      (2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b) b)) *
          (2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b') b'))
          = 2 * ((2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b) b)) *
              CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C (levIdx χ b') b')) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hcoord : ∀ (d : B →₀ ℝ) (q : ℕ) (f : (B →₀ ℝ) → ℝ),
      d = ∑ e ∈ C, f e • winLift χ (q + 1) e →
      2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (labelY cs χ C q d) =
        winSign χ (q + 1) a * f a := by
    intro d q f hdf
    rw [hLW C hC d q f hdf, map_sum, Finset.mul_sum]
    have hsingle :
        ∑ e ∈ C, 2 * (CoxeterMatrix.geometricForm M (wallRoot cs χ C a))
          ((winSign χ (q + 1) e * f e) • xv χ e) =
        2 * (CoxeterMatrix.geometricForm M (wallRoot cs χ C a))
          ((winSign χ (q + 1) a * f a) • xv χ a) := by
      refine Finset.sum_eq_single a (fun e he_C he_ne => ?_) (fun ha_not => absurd ha ha_not)
      rw [map_smul, smul_eq_mul, hσ_orth e he_C he_ne, mul_zero, mul_zero]
    rw [hsingle, map_smul, smul_eq_mul]
    calc
      2 * (winSign χ (q + 1) a * f a * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (xv χ a))
          = (winSign χ (q + 1) a * f a) *
              (2 * CoxeterMatrix.geometricForm M (wallRoot cs χ C a) (xv χ a)) := by ring
      _ = (winSign χ (q + 1) a * f a) * 1 := by rw [hσ_self]
      _ = winSign χ (q + 1) a * f a := mul_one _
  rw [hcoord b (levIdx χ b) g hg, hcoord b' (levIdx χ b') g' hg'] at hprod_form
  calc
    g a * g' a
        = (winSign χ (levIdx χ b + 1) a * winSign χ (levIdx χ b + 1) a) *
            (winSign χ (levIdx χ b' + 1) a * winSign χ (levIdx χ b' + 1) a) * (g a * g' a) := by
              rw [winSign_mul_self χ (levIdx χ b + 1) a, winSign_mul_self χ (levIdx χ b' + 1) a,
                one_mul, one_mul]
    _ = ((winSign χ (levIdx χ b + 1) a * g a) * (winSign χ (levIdx χ b' + 1) a * g' a)) *
          (winSign χ (levIdx χ b + 1) a * winSign χ (levIdx χ b' + 1) a) := by ring
    _ = 0 := by rw [hprod_form, zero_mul]

/-- THEOREM SCG (a): (G2) ⟹ (SCG). -/
theorem scg_of_gram [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (hSP : ClusterSpans χ)
    (hLW : LabelWindow cs χ) (hOS : OrdSign cs χ) (hPG : PartnerGap cs χ) (hG2 : GramLabel cs χ) : SCG cs χ := by
  classical
  intro C hC C' hC' a ha g hg
  obtain ⟨a2, ha2, hC2⟩ := exists_exchange_partner cs χ C hC a ha
  obtain ⟨hgap1, hgap2, hgap3⟩ := hPG C hC a ha a2 ha2 hC2
  have hphase_lt : levIdx χ a + 2 ≤ levIdx χ a2 →
      ∀ b ∈ C', (Crossing χ a a2 b → 0 ≤ g b a) ∧ (¬ Crossing χ a a2 b → g b a ≤ 0) := by
    intro hlt b hb'
    have hb_apos : b ∈ aPos cs := cluster_subset_aPos hC' b hb'
    have hos := hOS C hC a ha a2 ha2 hC2 b hb_apos (g b) (hg b hb')
    constructor
    · intro hcr
      apply hos.1
      unfold elapsed
      rcases hcr with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · omega
      · rw [ite_true_of (Nat.le_of_not_lt h1), ite_false_of_not (Nat.not_le.mpr h2)]
        omega
    · intro hncr
      apply hos.2
      unfold elapsed
      by_cases h1 : levIdx χ b + 1 < levIdx χ a <;> by_cases h2 : levIdx χ b + 1 < levIdx χ a2
      · rw [ite_false_of_not (Nat.not_le.mpr h1), ite_false_of_not (Nat.not_le.mpr h2)]
        omega
      · exact absurd (Or.inl ⟨h1, h2⟩) hncr
      · exact absurd (Or.inr ⟨h2, h1⟩) hncr
      · rw [ite_true_of (Nat.le_of_not_lt h1), ite_true_of (Nat.le_of_not_lt h2)]
        omega
  have hphase_gt : levIdx χ a2 + 2 ≤ levIdx χ a →
      ∀ b ∈ C', (Crossing χ a a2 b → g b a ≤ 0) ∧ (¬ Crossing χ a a2 b → 0 ≤ g b a) := by
    intro hgt b hb'
    have hb_apos : b ∈ aPos cs := cluster_subset_aPos hC' b hb'
    have hos := hOS C hC a ha a2 ha2 hC2 b hb_apos (g b) (hg b hb')
    constructor
    · intro hcr
      apply hos.2
      unfold elapsed
      rcases hcr with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [ite_false_of_not (Nat.not_le.mpr h1), ite_true_of (Nat.le_of_not_lt h2)]
        omega
      · omega
    · intro hncr
      apply hos.1
      unfold elapsed
      by_cases h1 : levIdx χ b + 1 < levIdx χ a <;> by_cases h2 : levIdx χ b + 1 < levIdx χ a2
      · rw [ite_false_of_not (Nat.not_le.mpr h1), ite_false_of_not (Nat.not_le.mpr h2)]
        omega
      · exact absurd (Or.inl ⟨h1, h2⟩) hncr
      · exact absurd (Or.inr ⟨h2, h1⟩) hncr
      · rw [ite_true_of (Nat.le_of_not_lt h1), ite_true_of (Nat.le_of_not_lt h2)]
        omega
  by_cases hex_pos : ∃ b₀ ∈ C', 0 < g b₀ a
  · left
    obtain ⟨b₀, hb₀_C', hb₀_pos⟩ := hex_pos
    intro b hb_C'
    by_contra hnot_nonneg
    have hb_neg : g b a < 0 := lt_of_not_ge hnot_nonneg
    have hne : b₀ ≠ b := by
      intro heq
      rw [heq] at hb₀_pos
      linarith
    have hb₀_apos : b₀ ∈ aPos cs := cluster_subset_aPos hC' b₀ hb₀_C'
    have hb_apos : b ∈ aPos cs := cluster_subset_aPos hC' b hb_C'
    rcases hgap3 with hlt | hgt
    · have hb₀_cr : Crossing χ a a2 b₀ := by
        by_contra hncr
        have := (hphase_lt hlt b₀ hb₀_C').2 hncr
        linarith
      have hb_ncr : ¬ Crossing χ a a2 b := by
        intro hcr
        have := (hphase_lt hlt b hb_C').1 hcr
        linarith
      have hcompat : Compat χ b₀ b := cluster_compat hC' hb₀_C' hb_C' hne
      have hz := cross_zero cs χ hWF hCF hLO hLP hSP hLW hG2 C hC a ha a2 ha2 hC2
        b₀ b hb₀_apos hb_apos hcompat hb₀_cr hb_ncr (g b₀) (g b) (hg b₀ hb₀_C') (hg b hb_C')
      have hprod_neg : g b₀ a * g b a < 0 := mul_neg_of_pos_of_neg hb₀_pos hb_neg
      linarith
    · have hb₀_ncr : ¬ Crossing χ a a2 b₀ := by
        intro hcr
        have := (hphase_gt hgt b₀ hb₀_C').1 hcr
        linarith
      have hb_cr : Crossing χ a a2 b := by
        by_contra hncr
        have := (hphase_gt hgt b hb_C').2 hncr
        linarith
      have hcompat : Compat χ b b₀ := cluster_compat hC' hb_C' hb₀_C' (Ne.symm hne)
      have hz := cross_zero cs χ hWF hCF hLO hLP hSP hLW hG2 C hC a ha a2 ha2 hC2
        b b₀ hb_apos hb₀_apos hcompat hb_cr hb₀_ncr (g b) (g b₀) (hg b hb_C') (hg b₀ hb₀_C')
      have hprod_neg : g b a * g b₀ a < 0 := mul_neg_of_neg_of_pos hb_neg hb₀_pos
      linarith
  · right
    intro b hb_C'
    by_contra hnot_le
    exact hex_pos ⟨b, hb_C', lt_of_not_ge hnot_le⟩

end Mirror

end HXT194
