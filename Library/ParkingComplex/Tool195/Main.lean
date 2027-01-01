/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step48.RootApi

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The change of coordinates at an exchange of one root

HAND PROOF. Let `C` be a cluster, `a ∈ C`, and let `a₂` be its exchange partner, `C₂ = (C ∖ {a}) ∪ {a₂}`.
(1) There are fixed coefficients `μ_e` such that `w_a + w_(a₂) = ∑_(e ∈ C ∖ {a}) μ_e w_e` for the window vectors of each threshold at which `a₂` was
met more recently than `a` (`hurwitz_above`). The dual root of `a` at the level of `a₂` is `-a₂` (hypothesis `ClockSign`). Follow the dual root from
the level of `a`: at each level the reflections add multiples of the roots of `C` of that level (`dualRoot_step_range`). This writes `-a₂` as `a` plus
a combination of the roots between. If the level of `a₂` is lower than that of `a`, the path goes once through the window `h + 1` to `0`, with the map
`-c`; the proof does the two cases apart.
(2) The coefficients of `a₂` in the window vectors of `C` are unique, so they are `-1` at `a` and `μ_e` at the other roots (`partner_rel`). (3) Let
`b` have the coefficients `g` for `C` and `g₂` for `C₂`, in the window with threshold (level of `b`) + 1. Put `w_a = -w_(a₂) + ∑ μ_e w_e` into the
expansion for `C`: `g₂(a₂) = -g(a)` and `g₂(e) = g(e) + μ_e g(a)` (`mut_step_of_rel`). If `a` was met more recently, use the same relation with the
roles of `a` and `a₂` changed; its coefficients are those of `a` for `C₂`. This is `mut_rule`.

FIDELITY. This is a support file. It states no printed result of the paper. `ClockSign`, `PartnerGap`, `WindowExpand` and the facts on windows and
levels are explicit hypotheses. The proof of (1) is by cases on the levels.
-/

namespace HXT195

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

section Inputs6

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

/-- ((3.2), THE SIGN): in the window ending at the level of the partner `a2` (`a2` on top of `W(C2)`), the dual
root of `a` is `-a2`. -/
def ClockSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    dualRoot cs χ C (levIdx χ a2) a = -a2

def PartnerGap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → ∀ (a2 : B →₀ ℝ), a2 ∉ C →
    IsCluster χ (insert a2 (C.erase a)) →
    levIdx χ a + 2 ≤ levIdx χ a2 + χ.order + 2 ∧ levIdx χ a2 + 2 ≤ levIdx χ a + χ.order + 2 ∧
      (levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a)

def WindowExpand [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ),
    b = ∑ a ∈ C, -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) • winLift χ θ a

/-- (`μ^<` and `μ^>`).  THE MUTATION RULE: for a flip `C → C2`, `m` the coordinates
of `a2` over `C` in `a2`'s window and `m'` those of `a` over `C2` in `a`'s window, the coordinates `g`, `g2` of any
almost positive `b` over `C` and over `C2` (in `b`'s window) satisfy `g2 a2 = -g a` and `g2 e = g e + μ e * g a` on
`C - a`, `μ = m` if `a2` is above `a` in `b`'s window, `μ = m'` if below. -/
def MutRule [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ m m' : (B →₀ ℝ) → ℝ, a2 = ∑ e ∈ C, m e • winLift χ (levIdx χ a2 + 1) e →
      a = ∑ e ∈ insert a2 (C.erase a), m' e • winLift χ (levIdx χ a + 1) e →
    ∀ b ∈ aPos cs, ∀ g g2 : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      b = ∑ e ∈ insert a2 (C.erase a), g2 e • winLift χ (levIdx χ b + 1) e →
      g2 a2 = -g a ∧
        (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → ∀ e ∈ C.erase a, g2 e = g e + m e * g a) ∧
        (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → ∀ e ∈ C.erase a, g2 e = g e + m' e * g a)

end Inputs6

section CarbonHelpers

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma wf_levProd_mul_self [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 →
      F48.levProd χ C l * F48.levProd χ C l = 1 :=
  hWF.1

private lemma wf_levProd_apply_mem [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C →
      a ∈ lev χ l → CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) a = -a :=
  hWF.2.1

private lemma wf_levProd_apply_orth [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ) (v : B →₀ ℝ),
      (∀ e ∈ C, e ∈ lev χ l → F16.CoxeterMatrix.geometricForm M e v = 0) →
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v = v :=
  hWF.2.2.1

private lemma wf_dualRoot_step [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)) (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), levIdx χ a ≠ θ + 1 →
      dualRoot cs χ C (θ + 1) a =
        CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1)) (dualRoot cs χ C θ a) :=
  hWF.2.2.2.1

private lemma wf_dualRoot_step_top [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C →
      levIdx χ a = θ + 1 → dualRoot cs χ C (θ + 1) a = a ∧ dualRoot cs χ C θ a = a :=
  hWF.2.2.2.2.1

private lemma wf_dualRoot_wrap [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → levIdx χ a ≠ 0 →
      dualRoot cs χ C (χ.order + 1) a =
        -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
          (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a)) :=
  hWF.2.2.2.2.2.1

private lemma wf_dualRoot_wrap_top [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ 0 →
      dualRoot cs χ C (χ.order + 1) a = -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a ∧
        dualRoot cs χ C 0 a = a :=
  hWF.2.2.2.2.2.2.1

private lemma wf_window_coeff_dualRoot [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) :
    ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ),
      b = ∑ e ∈ C, g e • winLift χ θ e → ∀ (a : B →₀ ℝ), a ∈ C →
      g a = -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) :=
  hWF.2.2.2.2.2.2.2.2.1

private noncomputable def smulHom (r : ℝ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun v := r • v
  map_add' u v := smul_add r u v
  map_smul' s v := by
    rw [RingHom.id_apply, smul_smul, smul_smul, mul_comm]

private lemma finset_smul_sum {α : Type} (s : Finset α) (r : ℝ) (f : α → (B →₀ ℝ)) :
    r • ∑ x ∈ s, f x = ∑ x ∈ s, r • f x :=
  map_sum (smulHom (B := B) r) f s

private lemma finset_zero_smul_sum {α : Type} (s : Finset α) (f : α → (B →₀ ℝ)) :
    ∑ x ∈ s, (0 : ℝ) • f x = 0 :=
  (finset_smul_sum s 0 f).symm.trans (zero_smul ℝ (∑ x ∈ s, f x))

private lemma eq_neg_add_of_add_eq_aux {G : Type} [AddCommGroup G] {x y z : G} (h : x + y = z) :
    x = -y + z := by
  calc
    x = x + (y + -y) := by rw [add_neg_cancel, add_zero]
    _ = (x + y) + -y := (add_assoc x y (-y)).symm
    _ = z + -y := by rw [h]
    _ = -y + z := add_comm z (-y)

private lemma add_eq_neg_of_neg_eq_add {G : Type} [AddCommGroup G] {x y s : G} (h : -y = x + s) :
    x + y = -s := by
  calc
    x + y = x + (s + (-s + y)) := by
      rw [← add_assoc s (-s) y, add_neg_cancel, zero_add]
    _ = (x + s) + (-s + y) := (add_assoc x s (-s + y)).symm
    _ = -y + (-s + y) := by rw [← h]
    _ = -y + (y + -s) := by rw [add_comm (-s) y]
    _ = (-y + y) + -s := (add_assoc (-y) y (-s)).symm
    _ = -s := by rw [neg_add_cancel, zero_add]

private lemma window_coord_unique [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {θ : ℕ} {b : B →₀ ℝ}
    {g1 g2 : (B →₀ ℝ) → ℝ} (hg1 : b = ∑ e ∈ C, g1 e • winLift χ θ e)
    (hg2 : b = ∑ e ∈ C, g2 e • winLift χ θ e) {e : B →₀ ℝ} (he : e ∈ C) :
    g1 e = g2 e := by
  rw [wf_window_coeff_dualRoot hWF C hC θ b g1 hg1 e he,
    wf_window_coeff_dualRoot hWF C hC θ b g2 hg2 e he]

private lemma cluster_subset_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) : ∀ e ∈ C, e ∈ aPos cs := by
  intro e he
  have h1 := hC.1
  unfold gammaC at h1
  simp only [Finset.mem_filter, Finset.mem_powerset] at h1
  exact h1.1 he

private lemma dualRoot_self_level [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLP : LevPart cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C)
    {a : B →₀ ℝ} (ha : a ∈ C) :
    dualRoot cs χ C (levIdx χ a) a = a := by
  obtain ⟨hka_le, ha_lev⟩ := hLP.1 (cluster_subset_aPos hC a ha)
  by_cases hka0 : levIdx χ a = 0
  · rw [hka0] at ha_lev ⊢
    exact (wf_dualRoot_wrap_top hWF C hC a ha ha_lev).2
  · have hm_eq : levIdx χ a = (levIdx χ a - 1) + 1 := by omega
    have hm_le : (levIdx χ a - 1) + 1 ≤ χ.order + 1 := by omega
    have htop := (wf_dualRoot_step_top hWF C hC (levIdx χ a - 1) hm_le a ha hm_eq).1
    rw [← hm_eq] at htop
    exact htop

private lemma levProd_invol [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {l : ℕ} (hl : l ≤ χ.order + 1)
    (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l)
      (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v) = v := by
  rw [← F16.Glue.geometricRepresentation_mul_apply, wf_levProd_mul_self hWF C hC l hl,
    F16.Glue.geometricRepresentation_one_apply]

private lemma levProd_partner_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (levIdx χ a2)) (-a2) = -a2 := by
  have ha2_mem : a2 ∈ insert a2 (C.erase a) := Finset.mem_insert_self a2 (C.erase a)
  obtain ⟨hk2_le, ha2_lev⟩ := hLP.1 (cluster_subset_aPos hC2 a2 ha2_mem)
  refine wf_levProd_apply_orth hWF C hC (levIdx χ a2) (-a2) (fun e he_C he_lev => ?_)
  have he_ne_a2 : e ≠ a2 := by
    intro h
    rw [h] at he_C
    exact ha2 he_C
  rw [map_neg, hLO (levIdx χ a2) hk2_le e he_lev a2 ha2_lev he_ne_a2, neg_zero]

private lemma dualRoot_pred_partner [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) {m : ℕ} (hm_eq : levIdx χ a2 = m + 1)
    (hka_ne : levIdx χ a ≠ m + 1) :
    dualRoot cs χ C m a = -a2 := by
  have ha2_mem : a2 ∈ insert a2 (C.erase a) := Finset.mem_insert_self a2 (C.erase a)
  have hk2_le : levIdx χ a2 ≤ χ.order + 1 := (hLP.1 (cluster_subset_aPos hC2 a2 ha2_mem)).1
  have hm_le : m + 1 ≤ χ.order + 1 := by omega
  have hstep := wf_dualRoot_step hWF C m hm_le a hka_ne
  have hsg := hSG C hC a ha a2 ha2 hC2
  rw [hm_eq] at hsg
  have hfix := levProd_partner_neg cs χ hWF hLO hLP hC ha2 hC2
  rw [hm_eq] at hfix
  calc
    dualRoot cs χ C m a
        = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (m + 1))
            (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (m + 1)) (dualRoot cs χ C m a)) :=
          (levProd_invol cs χ hWF hC hm_le (dualRoot cs χ C m a)).symm
    _ = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (m + 1)) (dualRoot cs χ C (m + 1) a) := by
          rw [← hstep]
    _ = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (m + 1)) (-a2) := by
          rw [hsg]
    _ = -a2 := hfix

private lemma levProd_apply_formula [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {l : ℕ} (hl : l ≤ χ.order + 1) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v =
      v + ∑ e ∈ C, (-(if levIdx χ e = l then 2 * F16.CoxeterMatrix.geometricForm M e v else 0)) • e := by
  let s1 : B →₀ ℝ := ∑ e ∈ C, (if levIdx χ e = l then F16.CoxeterMatrix.geometricForm M e v else 0) • e
  let v_perp : B →₀ ℝ := v - s1
  have horth : ∀ f ∈ C, f ∈ lev χ l → F16.CoxeterMatrix.geometricForm M f v_perp = 0 := by
    intro f hf_C hf_lev
    have hf_idx : levIdx χ f = l := hLP.2 hl hf_lev
    have hf_root : f ∈ roots cs := F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hC f hf_C)
    have hff : F16.CoxeterMatrix.geometricForm M f f = 1 := F48.RootApi.geometricForm_root_self cs hf_root
    have hsum : F16.CoxeterMatrix.geometricForm M f s1 = F16.CoxeterMatrix.geometricForm M f v := by
      dsimp only [s1]
      rw [map_sum]
      have hsingle :
          ∑ e ∈ C, (F16.CoxeterMatrix.geometricForm M f)
            ((if levIdx χ e = l then F16.CoxeterMatrix.geometricForm M e v else 0) • e) =
          (F16.CoxeterMatrix.geometricForm M f)
            ((if levIdx χ f = l then F16.CoxeterMatrix.geometricForm M f v else 0) • f) := by
        refine Finset.sum_eq_single f (fun e he_C he_ne => ?_) (fun hf_not => absurd hf_C hf_not)
        by_cases hel : levIdx χ e = l
        · have he_lev : e ∈ lev χ l := by
            rw [← hel]
            exact (hLP.1 (cluster_subset_aPos hC e he_C)).2
          rw [if_pos hel, map_smul, smul_eq_mul, hLO l hl f hf_lev e he_lev (Ne.symm he_ne), mul_zero]
        · rw [if_neg hel, zero_smul, map_zero]
      rw [hsingle, if_pos hf_idx, map_smul, smul_eq_mul, hff, mul_one]
    change F16.CoxeterMatrix.geometricForm M f (v - s1) = 0
    rw [map_sub, hsum, sub_self]
  have hperp : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v_perp = v_perp :=
    wf_levProd_apply_orth hWF C hC l v_perp horth
  have hs1 : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) s1 = -s1 := by
    dsimp only [s1]
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e he_C => ?_)
    by_cases hel : levIdx χ e = l
    · have he_lev : e ∈ lev χ l := by
        rw [← hel]
        exact (hLP.1 (cluster_subset_aPos hC e he_C)).2
      rw [if_pos hel, map_smul, wf_levProd_apply_mem hWF C hC l hl e he_C he_lev, smul_neg]
    · rw [if_neg hel, zero_smul, map_zero, neg_zero]
  have hv : v = v_perp + s1 := (sub_add_cancel v s1).symm
  calc
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v
        = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) (v_perp + s1) :=
          congrArg (fun x => CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) x) hv
    _ = v_perp + -s1 := by rw [map_add, hperp, hs1]
    _ = (v - s1) + -s1 := rfl
    _ = v + (-s1 + -s1) := by rw [sub_eq_add_neg, add_assoc]
    _ = v + ∑ e ∈ C, (-(if levIdx χ e = l then 2 * F16.CoxeterMatrix.geometricForm M e v else 0)) • e := by
          refine congrArg (v + ·) ?_
          dsimp only [s1]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun e _ => ?_)
          rw [← neg_smul, ← add_smul]
          refine congrArg (· • e) ?_
          by_cases hel : levIdx χ e = l
          · rw [if_pos hel, if_pos hel]
            ring
          · rw [if_neg hel, if_neg hel]
            ring

private lemma dualRoot_step_range [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) (a : B →₀ ℝ) (i d : ℕ)
    (hid : i + d ≤ χ.order + 1) (ha_not : ∀ l : ℕ, i < l → l ≤ i + d → levIdx χ a ≠ l) :
    ∃ μ : (B →₀ ℝ) → ℝ,
      (∀ e : B →₀ ℝ, ¬ (i < levIdx χ e ∧ levIdx χ e ≤ i + d) → μ e = 0) ∧
      dualRoot cs χ C (i + d) a = dualRoot cs χ C i a + ∑ e ∈ C, μ e • e := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    rw [Nat.add_zero, finset_zero_smul_sum C (fun e => e), add_zero]
  | succ k ih =>
    have hk_le : i + k ≤ χ.order + 1 := by omega
    have hstep_le : (i + k) + 1 ≤ χ.order + 1 := by omega
    obtain ⟨μ0, hμ0_supp, hμ0_eq⟩ := ih hk_le (fun l hl1 hl2 => ha_not l hl1 (by omega))
    let v : B →₀ ℝ := dualRoot cs χ C (i + k) a
    let δ : (B →₀ ℝ) → ℝ := fun e =>
      -(if levIdx χ e = (i + k) + 1 then 2 * F16.CoxeterMatrix.geometricForm M e v else 0)
    refine ⟨fun e => μ0 e + δ e, ?_, ?_⟩
    · intro e hnot
      have h0 : μ0 e = 0 := hμ0_supp e (by omega)
      have hne : levIdx χ e ≠ (i + k) + 1 := by omega
      dsimp only [δ]
      rw [h0, if_neg hne, neg_zero, add_zero]
    · have ha_ne : levIdx χ a ≠ (i + k) + 1 := ha_not ((i + k) + 1) (by omega) (by omega)
      have hstep := wf_dualRoot_step hWF C (i + k) hstep_le a ha_ne
      have hassoc : i + (k + 1) = (i + k) + 1 := (Nat.add_assoc i k 1).symm
      have hv_eq : v = dualRoot cs χ C i a + ∑ e ∈ C, μ0 e • e := hμ0_eq
      calc
        dualRoot cs χ C (i + (k + 1)) a
            = dualRoot cs χ C ((i + k) + 1) a := by rw [hassoc]
        _ = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C ((i + k) + 1)) v := hstep
        _ = v + ∑ e ∈ C, δ e • e :=
              levProd_apply_formula cs χ hWF hLO hLP hC hstep_le v
        _ = (dualRoot cs χ C i a + ∑ e ∈ C, μ0 e • e) + ∑ e ∈ C, δ e • e :=
              congrArg (· + ∑ e ∈ C, δ e • e) hv_eq
        _ = dualRoot cs χ C i a + ∑ e ∈ C, (μ0 e + δ e) • e := by
              rw [add_assoc, ← Finset.sum_add_distrib]
              refine congrArg (dualRoot cs χ C i a + ·) ?_
              exact Finset.sum_congr rfl (fun e _ => (add_smul (μ0 e) (δ e) e).symm)

private lemma hurwitz_above_case_lt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (hgap : levIdx χ a + 2 ≤ levIdx χ a2) :
    ∃ μ : (B →₀ ℝ) → ℝ, ∀ θ : ℕ, elapsed χ θ a2 < elapsed χ θ a →
      winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, μ e • winLift χ θ e := by
  have ha2_mem : a2 ∈ insert a2 (C.erase a) := Finset.mem_insert_self a2 (C.erase a)
  have hk2_le : levIdx χ a2 ≤ χ.order + 1 := (hLP.1 (cluster_subset_aPos hC2 a2 ha2_mem)).1
  let d : ℕ := (levIdx χ a2 - 1) - levIdx χ a
  have hkd_eq : levIdx χ a + d = levIdx χ a2 - 1 := by
    dsimp only [d]
    omega
  have hm_eq : levIdx χ a2 = (levIdx χ a2 - 1) + 1 := by omega
  have hd_le : levIdx χ a + d ≤ χ.order + 1 := by
    dsimp only [d]
    omega
  obtain ⟨μ1, hμ1_supp, hμ1_eq⟩ := dualRoot_step_range cs χ hWF hLO hLP hC a (levIdx χ a) d hd_le
    (fun l hl1 _ => by omega)
  have hpred : dualRoot cs χ C (levIdx χ a2 - 1) a = -a2 :=
    dualRoot_pred_partner cs χ hSG hWF hLO hLP hC ha ha2 hC2 hm_eq (by omega)
  have hμ1_a : μ1 a = 0 := hμ1_supp a (by omega)
  have hsum_er : ∑ e ∈ C, μ1 e • e = ∑ e ∈ C.erase a, μ1 e • e := by
    rw [← Finset.add_sum_erase C (fun e => μ1 e • e) ha, hμ1_a, zero_smul, zero_add]
  have hneg_eq : -a2 = a + ∑ e ∈ C.erase a, μ1 e • e := by
    calc
      -a2 = dualRoot cs χ C (levIdx χ a2 - 1) a := hpred.symm
      _ = dualRoot cs χ C (levIdx χ a + d) a := by rw [hkd_eq]
      _ = dualRoot cs χ C (levIdx χ a) a + ∑ e ∈ C, μ1 e • e := hμ1_eq
      _ = a + ∑ e ∈ C.erase a, μ1 e • e := by
            rw [dualRoot_self_level cs χ hWF hLP hC ha, hsum_er]
  have hvec : a + a2 = ∑ e ∈ C.erase a, (-μ1 e) • e := by
    rw [add_eq_neg_of_neg_eq_add hneg_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun e _ => (neg_smul (μ1 e) e).symm)
  refine ⟨fun e => -μ1 e, fun θ hel => ?_⟩
  by_cases hθ2 : levIdx χ a2 ≤ θ
  · have hθa : levIdx χ a ≤ θ := by omega
    have hwa : winLift χ θ a = a := by
      unfold winLift
      exact if_pos hθa
    have hwa2 : winLift χ θ a2 = a2 := by
      unfold winLift
      exact if_pos hθ2
    rw [hwa, hwa2, hvec]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hbet : levIdx χ a < levIdx χ e ∧ levIdx χ e ≤ levIdx χ a + d
    · have he_le : levIdx χ e ≤ θ := by
        dsimp only [d] at hbet
        omega
      have hwe : winLift χ θ e = e := by
        unfold winLift
        exact if_pos he_le
      rw [hwe]
    · dsimp only
      rw [hμ1_supp e hbet, neg_zero, zero_smul, zero_smul]
  · have hθa : ¬ (levIdx χ a ≤ θ) := by
      intro hle
      unfold elapsed at hel
      rw [if_neg hθ2, if_pos hle] at hel
      omega
    let c_inv : W := (χ.prod true * χ.prod false)⁻¹
    have hwa : winLift χ θ a = -CoxeterSystem.geometricRepresentation cs c_inv a := by
      unfold winLift
      exact if_neg hθa
    have hwa2 : winLift χ θ a2 = -CoxeterSystem.geometricRepresentation cs c_inv a2 := by
      unfold winLift
      exact if_neg hθ2
    rw [hwa, hwa2]
    calc
      (-CoxeterSystem.geometricRepresentation cs c_inv a) +
          (-CoxeterSystem.geometricRepresentation cs c_inv a2)
          = -CoxeterSystem.geometricRepresentation cs c_inv (a + a2) := by
              rw [map_add, neg_add]
      _ = -CoxeterSystem.geometricRepresentation cs c_inv (∑ e ∈ C.erase a, (-μ1 e) • e) := by
              rw [hvec]
      _ = ∑ e ∈ C.erase a, -(CoxeterSystem.geometricRepresentation cs c_inv ((-μ1 e) • e)) := by
              rw [map_sum, ← Finset.sum_neg_distrib]
      _ = ∑ e ∈ C.erase a, (-μ1 e) • winLift χ θ e := by
              refine Finset.sum_congr rfl (fun e _ => ?_)
              by_cases hbet : levIdx χ a < levIdx χ e ∧ levIdx χ e ≤ levIdx χ a + d
              · have he_nle : ¬ (levIdx χ e ≤ θ) := by
                  dsimp only [d] at hbet
                  omega
                have hwe : winLift χ θ e = -CoxeterSystem.geometricRepresentation cs c_inv e := by
                  unfold winLift
                  exact if_neg he_nle
                rw [hwe, map_smul, smul_neg]
              · rw [hμ1_supp e hbet, neg_zero, zero_smul, zero_smul, map_zero, neg_zero]

private lemma hurwitz_above_case_gt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (hgap : levIdx χ a2 + 2 ≤ levIdx χ a) :
    ∃ μ : (B →₀ ℝ) → ℝ, ∀ θ : ℕ, elapsed χ θ a2 < elapsed χ θ a →
      winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, μ e • winLift χ θ e := by
  have hka_le : levIdx χ a ≤ χ.order + 1 := (hLP.1 (cluster_subset_aPos hC a ha)).1
  let d_hi : ℕ := (χ.order + 1) - levIdx χ a
  have hhi_eq : levIdx χ a + d_hi = χ.order + 1 := by
    dsimp only [d_hi]
    omega
  have hd_hi_le : levIdx χ a + d_hi ≤ χ.order + 1 := by
    dsimp only [d_hi]
    omega
  obtain ⟨μ_hi, hμ_hi_supp, hμ_hi_eq⟩ := dualRoot_step_range cs χ hWF hLO hLP hC a (levIdx χ a) d_hi hd_hi_le
    (fun l hl1 _ => by omega)
  have hμ_hi_a : μ_hi a = 0 := hμ_hi_supp a (by omega)
  have hsum_hi_er : ∑ e ∈ C, μ_hi e • e = ∑ e ∈ C.erase a, μ_hi e • e := by
    rw [← Finset.add_sum_erase C (fun e => μ_hi e • e) ha, hμ_hi_a, zero_smul, zero_add]
  have hdr_top : dualRoot cs χ C (χ.order + 1) a = a + ∑ e ∈ C.erase a, μ_hi e • e := by
    calc
      dualRoot cs χ C (χ.order + 1) a
          = dualRoot cs χ C (levIdx χ a + d_hi) a := by rw [← hhi_eq]
      _ = dualRoot cs χ C (levIdx χ a) a + ∑ e ∈ C, μ_hi e • e := hμ_hi_eq
      _ = a + ∑ e ∈ C.erase a, μ_hi e • e := by
            rw [dualRoot_self_level cs χ hWF hLP hC ha, hsum_hi_er]
  have hka_ne0 : levIdx χ a ≠ 0 := by omega
  have hwrap := wf_dualRoot_wrap hWF C hC a ha hka_ne0
  have hwrap_lhs :
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹
          (dualRoot cs χ C (χ.order + 1) a) =
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a) := by
    rw [hwrap, map_neg, neg_neg,
      F16.Glue.geometricRepresentation_inv_apply_apply cs (χ.prod true * χ.prod false)]
  have hwa_k2 :
      winLift χ (levIdx χ a2) a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ a := by
    unfold winLift
    exact if_neg (by omega)
  have hwrap_rhs :
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹
          (dualRoot cs χ C (χ.order + 1) a) =
      winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_hi e • winLift χ (levIdx χ a2) e := by
    rw [hdr_top, map_add, neg_add, ← hwa_k2]
    refine congrArg (winLift χ (levIdx χ a2) a + ·) ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hgt : levIdx χ a < levIdx χ e ∧ levIdx χ e ≤ χ.order + 1
    · have he_nle : ¬ (levIdx χ e ≤ levIdx χ a2) := by omega
      have hwe :
          winLift χ (levIdx χ a2) e =
          -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)⁻¹ e := by
        unfold winLift
        exact if_neg he_nle
      rw [hwe, map_smul, smul_neg]
    · have hz : μ_hi e = 0 := hμ_hi_supp e (by dsimp only [d_hi]; omega)
      rw [hz, zero_smul, zero_smul, map_zero, neg_zero]
  have hwrap_eq :
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a) =
      winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_hi e • winLift χ (levIdx χ a2) e :=
    hwrap_lhs.symm.trans hwrap_rhs
  have hwa2_k2 : winLift χ (levIdx χ a2) a2 = a2 := by
    unfold winLift
    exact if_pos (le_refl (levIdx χ a2))
  have hbase : ∃ μ0 : (B →₀ ℝ) → ℝ,
      (∀ e ∈ C, ¬ (levIdx χ e < levIdx χ a2 ∨ levIdx χ a < levIdx χ e) → μ0 e = 0) ∧
      winLift χ (levIdx χ a2) a + winLift χ (levIdx χ a2) a2 =
        ∑ e ∈ C.erase a, μ0 e • winLift χ (levIdx χ a2) e := by
    by_cases hk2_zero : levIdx χ a2 = 0
    · have hsg0 : dualRoot cs χ C 0 a = -a2 := by
        have h1 := hSG C hC a ha a2 ha2 hC2
        rw [hk2_zero] at h1
        exact h1
      have hfix0 : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (-a2) = -a2 := by
        have h1 := levProd_partner_neg cs χ hWF hLO hLP hC ha2 hC2
        rw [hk2_zero] at h1
        exact h1
      have hneg_eq :
          -winLift χ (levIdx χ a2) a2 =
          winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_hi e • winLift χ (levIdx χ a2) e := by
        rw [hwa2_k2, ← hfix0, ← hsg0]
        exact hwrap_eq
      refine ⟨fun e => -μ_hi e, ?_, ?_⟩
      · intro e _ hnot
        have hz : μ_hi e = 0 := hμ_hi_supp e (fun h => hnot (Or.inr h.1))
        dsimp only
        rw [hz, neg_zero]
      · rw [add_eq_neg_of_neg_eq_add hneg_eq, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun e _ => (neg_smul (μ_hi e) (winLift χ (levIdx χ a2) e)).symm)
    · let m : ℕ := levIdx χ a2 - 1
      have hm_eq : levIdx χ a2 = m + 1 := by
        dsimp only [m]
        omega
      let v0 : B →₀ ℝ :=
        winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_hi e • winLift χ (levIdx χ a2) e
      have h0_le : (0 : ℕ) ≤ χ.order + 1 := Nat.zero_le _
      have hdr0 : dualRoot cs χ C 0 a =
          CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) v0 := by
        calc
          dualRoot cs χ C 0 a
              = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0)
                  (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a)) :=
                (levProd_invol cs χ hWF hC h0_le (dualRoot cs χ C 0 a)).symm
          _ = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) v0 := by
                rw [hwrap_eq]
      let δ0 : (B →₀ ℝ) → ℝ := fun e =>
        -(if levIdx χ e = 0 then 2 * F16.CoxeterMatrix.geometricForm M e v0 else 0)
      have hδ0_a : δ0 a = 0 := by
        dsimp only [δ0]
        rw [if_neg hka_ne0, neg_zero]
      have hδ0_er : ∑ e ∈ C, δ0 e • e = ∑ e ∈ C.erase a, δ0 e • winLift χ (levIdx χ a2) e := by
        rw [← Finset.add_sum_erase C (fun e => δ0 e • e) ha, hδ0_a, zero_smul, zero_add]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases he0 : levIdx χ e = 0
        · have hwe : winLift χ (levIdx χ a2) e = e := by
            unfold winLift
            exact if_pos (by omega)
          rw [hwe]
        · dsimp only [δ0]
          rw [if_neg he0, neg_zero, zero_smul, zero_smul]
      have hdr0_sum : dualRoot cs χ C 0 a =
          winLift χ (levIdx χ a2) a +
            ∑ e ∈ C.erase a, (μ_hi e + δ0 e) • winLift χ (levIdx χ a2) e := by
        calc
          dualRoot cs χ C 0 a
              = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) v0 := hdr0
          _ = v0 + ∑ e ∈ C, δ0 e • e :=
                levProd_apply_formula cs χ hWF hLO hLP hC h0_le v0
          _ = (winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_hi e • winLift χ (levIdx χ a2) e) +
                ∑ e ∈ C.erase a, δ0 e • winLift χ (levIdx χ a2) e := by
                rw [hδ0_er]
          _ = winLift χ (levIdx χ a2) a +
                ∑ e ∈ C.erase a, (μ_hi e + δ0 e) • winLift χ (levIdx χ a2) e := by
                rw [add_assoc, ← Finset.sum_add_distrib]
                refine congrArg (winLift χ (levIdx χ a2) a + ·) ?_
                exact Finset.sum_congr rfl (fun e _ =>
                  (add_smul (μ_hi e) (δ0 e) (winLift χ (levIdx χ a2) e)).symm)
      have hm_le_top : 0 + m ≤ χ.order + 1 := by
        dsimp only [m]
        omega
      obtain ⟨μ_lo, hμ_lo_supp, hμ_lo_eq⟩ := dualRoot_step_range cs χ hWF hLO hLP hC a 0 m hm_le_top
        (fun l _ hl2 => by dsimp only [m] at hl2; omega)
      have hμ_lo_a : μ_lo a = 0 := hμ_lo_supp a (by dsimp only [m]; omega)
      have hlo_er : ∑ e ∈ C, μ_lo e • e = ∑ e ∈ C.erase a, μ_lo e • winLift χ (levIdx χ a2) e := by
        rw [← Finset.add_sum_erase C (fun e => μ_lo e • e) ha, hμ_lo_a, zero_smul, zero_add]
        refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases hlo : 0 < levIdx χ e ∧ levIdx χ e ≤ 0 + m
        · have hwe : winLift χ (levIdx χ a2) e = e := by
            unfold winLift
            exact if_pos (by dsimp only [m] at hlo; omega)
          rw [hwe]
        · rw [hμ_lo_supp e hlo, zero_smul, zero_smul]
      have hpred : dualRoot cs χ C m a = -a2 :=
        dualRoot_pred_partner cs χ hSG hWF hLO hLP hC ha ha2 hC2 hm_eq (by dsimp only [m]; omega)
      let μ_tot : (B →₀ ℝ) → ℝ := fun e => (μ_hi e + δ0 e) + μ_lo e
      have hneg_eq :
          -winLift χ (levIdx χ a2) a2 =
          winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_tot e • winLift χ (levIdx χ a2) e := by
        calc
          -winLift χ (levIdx χ a2) a2 = -a2 := by rw [hwa2_k2]
          _ = dualRoot cs χ C m a := hpred.symm
          _ = dualRoot cs χ C (0 + m) a := by rw [Nat.zero_add]
          _ = dualRoot cs χ C 0 a + ∑ e ∈ C, μ_lo e • e := hμ_lo_eq
          _ = (winLift χ (levIdx χ a2) a +
                ∑ e ∈ C.erase a, (μ_hi e + δ0 e) • winLift χ (levIdx χ a2) e) +
                ∑ e ∈ C.erase a, μ_lo e • winLift χ (levIdx χ a2) e := by
                rw [hdr0_sum, hlo_er]
          _ = winLift χ (levIdx χ a2) a + ∑ e ∈ C.erase a, μ_tot e • winLift χ (levIdx χ a2) e := by
                rw [add_assoc, ← Finset.sum_add_distrib]
                refine congrArg (winLift χ (levIdx χ a2) a + ·) ?_
                exact Finset.sum_congr rfl (fun e _ =>
                  (add_smul (μ_hi e + δ0 e) (μ_lo e) (winLift χ (levIdx χ a2) e)).symm)
      refine ⟨fun e => -μ_tot e, ?_, ?_⟩
      · intro e _ hnot
        have hz_hi : μ_hi e = 0 := hμ_hi_supp e (fun h => hnot (Or.inr h.1))
        have hne0 : levIdx χ e ≠ 0 := by omega
        have hz_δ0 : δ0 e = 0 := by
          dsimp only [δ0]
          rw [if_neg hne0, neg_zero]
        have hz_lo : μ_lo e = 0 := hμ_lo_supp e (by
          dsimp only [m]
          omega)
        dsimp only [μ_tot]
        rw [hz_hi, hz_δ0, hz_lo, add_zero, add_zero, neg_zero]
      · rw [add_eq_neg_of_neg_eq_add hneg_eq, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun e _ => (neg_smul (μ_tot e) (winLift χ (levIdx χ a2) e)).symm)
  obtain ⟨μ0, hμ0_supp, hμ0_eq⟩ := hbase
  refine ⟨μ0, fun θ hel => ?_⟩
  have hθ_lo : levIdx χ a2 ≤ θ := by
    by_contra hnot_lo
    have hnot_hi : ¬ (levIdx χ a ≤ θ) := by omega
    unfold elapsed at hel
    rw [if_neg hnot_lo, if_neg hnot_hi] at hel
    omega
  have hθ_hi : ¬ (levIdx χ a ≤ θ) := by
    intro hhi
    unfold elapsed at hel
    rw [if_pos hθ_lo, if_pos hhi] at hel
    omega
  have hwa_θ : winLift χ θ a = winLift χ (levIdx χ a2) a := by
    unfold winLift
    rw [if_neg hθ_hi, if_neg (by omega)]
  have hwa2_θ : winLift χ θ a2 = winLift χ (levIdx χ a2) a2 := by
    unfold winLift
    rw [if_pos hθ_lo, if_pos (le_refl (levIdx χ a2))]
  rw [hwa_θ, hwa2_θ, hμ0_eq]
  refine Finset.sum_congr rfl (fun e he_er => ?_)
  have he_C : e ∈ C := Finset.mem_of_mem_erase he_er
  by_cases hbet : levIdx χ e < levIdx χ a2 ∨ levIdx χ a < levIdx χ e
  · rcases hbet with hlt | hgt
    · have hwe : winLift χ θ e = winLift χ (levIdx χ a2) e := by
        unfold winLift
        rw [if_pos (by omega), if_pos (by omega)]
      rw [hwe]
    · have hwe : winLift χ θ e = winLift χ (levIdx χ a2) e := by
        unfold winLift
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hwe]
  · rw [hμ0_supp e he_C hbet, zero_smul, zero_smul]

private lemma hurwitz_above [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hPG : PartnerGap cs χ) (hWF : WFFacts cs χ)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) :
    ∃ μ : (B →₀ ℝ) → ℝ, ∀ θ : ℕ, elapsed χ θ a2 < elapsed χ θ a →
      winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, μ e • winLift χ θ e := by
  rcases (hPG C hC a ha a2 ha2 hC2).2.2 with hlt | hgt
  · exact hurwitz_above_case_lt cs χ hSG hWF hLO hLP hC ha ha2 hC2 hlt
  · exact hurwitz_above_case_gt cs χ hSG hWF hLO hLP hC ha ha2 hC2 hgt

private lemma partner_own_window_above [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hPG : PartnerGap cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C)
    {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C) (hC2 : IsCluster χ (insert a2 (C.erase a))) :
    elapsed χ (levIdx χ a2 + 1) a2 < elapsed χ (levIdx χ a2 + 1) a := by
  obtain ⟨hgap1, _, hgap3⟩ := hPG C hC a ha a2 ha2 hC2
  unfold elapsed
  rw [if_pos (Nat.le_succ (levIdx χ a2))]
  by_cases hle : levIdx χ a ≤ levIdx χ a2 + 1
  · rw [if_pos hle]
    rcases hgap3 with hlt | hgt <;> omega
  · rw [if_neg hle]
    omega

private lemma partner_rel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hPG : PartnerGap cs χ) (hWF : WFFacts cs χ)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (m : (B →₀ ℝ) → ℝ)
    (hm : a2 = ∑ e ∈ C, m e • winLift χ (levIdx χ a2 + 1) e) :
    m a = -1 ∧ ∀ θ : ℕ, elapsed χ θ a2 < elapsed χ θ a →
      winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, m e • winLift χ θ e := by
  obtain ⟨μ, hμ⟩ := hurwitz_above cs χ hSG hPG hWF hLO hLP hC ha ha2 hC2
  let θ2 : ℕ := levIdx χ a2 + 1
  have habove : elapsed χ θ2 a2 < elapsed χ θ2 a :=
    partner_own_window_above cs χ hPG hC ha ha2 hC2
  have hrel2 := hμ θ2 habove
  have hwa2 : winLift χ θ2 a2 = a2 := by
    unfold winLift
    exact if_pos (Nat.le_succ (levIdx χ a2))
  rw [hwa2, add_comm] at hrel2
  have ha2_eq : a2 = -winLift χ θ2 a + ∑ e ∈ C.erase a, μ e • winLift χ θ2 e :=
    eq_neg_add_of_add_eq_aux hrel2
  let m0 : (B →₀ ℝ) → ℝ := fun e => if e = a then -1 else μ e
  have hm0_sum : a2 = ∑ e ∈ C, m0 e • winLift χ θ2 e := by
    rw [← Finset.add_sum_erase C (fun e => m0 e • winLift χ θ2 e) ha]
    have hhead : m0 a • winLift χ θ2 a = -winLift χ θ2 a := by
      dsimp only [m0]
      rw [if_pos rfl, neg_one_smul ℝ]
    have htail : ∑ e ∈ C.erase a, m0 e • winLift χ θ2 e = ∑ e ∈ C.erase a, μ e • winLift χ θ2 e := by
      refine Finset.sum_congr rfl (fun e he_er => ?_)
      have he_ne : e ≠ a := (Finset.mem_erase.mp he_er).1
      dsimp only [m0]
      rw [if_neg he_ne]
    rw [hhead, htail]
    exact ha2_eq
  have hma : m a = -1 := by
    have h := window_coord_unique hWF hC hm hm0_sum ha
    dsimp only [m0] at h
    rw [if_pos rfl] at h
    exact h
  refine ⟨hma, fun θ hθ => ?_⟩
  rw [hμ θ hθ]
  refine Finset.sum_congr rfl (fun e he_er => ?_)
  have he_ne : e ≠ a := (Finset.mem_erase.mp he_er).1
  have he_C : e ∈ C := Finset.mem_of_mem_erase he_er
  have hm_eq_μ : m e = μ e := by
    have h := window_coord_unique hWF hC hm hm0_sum he_C
    dsimp only [m0] at h
    rw [if_neg he_ne] at h
    exact h
  rw [hm_eq_μ]

private lemma elapsed_ne_of_flip [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hPG : PartnerGap cs χ) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C)
    {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C) (hC2 : IsCluster χ (insert a2 (C.erase a))) (θ : ℕ) :
    elapsed χ θ a2 ≠ elapsed χ θ a := by
  obtain ⟨hgap1, hgap2, hgap3⟩ := hPG C hC a ha a2 ha2 hC2
  unfold elapsed
  by_cases h1 : levIdx χ a2 ≤ θ <;> by_cases h2 : levIdx χ a ≤ θ
  · rw [if_pos h1, if_pos h2]
    rcases hgap3 with hlt | hgt <;> omega
  · rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1, if_pos h2]
    omega
  · rw [if_neg h1, if_neg h2]
    rcases hgap3 with hlt | hgt <;> omega

private lemma mut_step_of_rel [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hWF : WFFacts cs χ) {C : Finset (B →₀ ℝ)} {a a2 : B →₀ ℝ} (ha : a ∈ C) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) {θ : ℕ} {b : B →₀ ℝ}
    {μ_ord g g2 : (B →₀ ℝ) → ℝ}
    (hrel : winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, μ_ord e • winLift χ θ e)
    (hg : b = ∑ e ∈ C, g e • winLift χ θ e)
    (hg2 : b = ∑ e ∈ insert a2 (C.erase a), g2 e • winLift χ θ e) :
    g2 a2 = -g a ∧ ∀ e ∈ C.erase a, g2 e = g e + μ_ord e * g a := by
  have ha_eq : winLift χ θ a = -winLift χ θ a2 + ∑ e ∈ C.erase a, μ_ord e • winLift χ θ e :=
    eq_neg_add_of_add_eq_aux hrel
  have hb_expand :
      b = (-g a) • winLift χ θ a2 + ∑ e ∈ C.erase a, (g e + μ_ord e * g a) • winLift χ θ e := by
    have hg_split : b = g a • winLift χ θ a + ∑ e ∈ C.erase a, g e • winLift χ θ e := by
      rw [Finset.add_sum_erase C (fun e => g e • winLift χ θ e) ha]
      exact hg
    rw [hg_split, ha_eq, smul_add, smul_neg, ← neg_smul, add_assoc, finset_smul_sum]
    refine congrArg ((-g a) • winLift χ θ a2 + ·) ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [smul_smul, ← add_smul]
    exact congrArg (· • winLift χ θ e) (by ring)
  let g2_cand : (B →₀ ℝ) → ℝ := fun e => if e = a2 then -g a else g e + μ_ord e * g a
  have ha2_ner : a2 ∉ C.erase a := fun h => ha2 (Finset.mem_of_mem_erase h)
  have hcand_sum : b = ∑ e ∈ insert a2 (C.erase a), g2_cand e • winLift χ θ e := by
    rw [Finset.sum_insert ha2_ner]
    have hhead : g2_cand a2 • winLift χ θ a2 = (-g a) • winLift χ θ a2 := by
      dsimp only [g2_cand]
      rw [if_pos rfl]
    have htail :
        ∑ e ∈ C.erase a, g2_cand e • winLift χ θ e =
        ∑ e ∈ C.erase a, (g e + μ_ord e * g a) • winLift χ θ e := by
      refine Finset.sum_congr rfl (fun e he_er => ?_)
      have he_ne_a2 : e ≠ a2 := by
        intro h
        apply ha2
        rw [← h]
        exact Finset.mem_of_mem_erase he_er
      dsimp only [g2_cand]
      rw [if_neg he_ne_a2]
    rw [hhead, htail]
    exact hb_expand
  have hg2_a2 : g2 a2 = -g a := by
    have h := window_coord_unique hWF hC2 hg2 hcand_sum (Finset.mem_insert_self a2 (C.erase a))
    dsimp only [g2_cand] at h
    rw [if_pos rfl] at h
    exact h
  refine ⟨hg2_a2, fun e he_er => ?_⟩
  have he_C2 : e ∈ insert a2 (C.erase a) := Finset.mem_insert_of_mem he_er
  have he_ne_a2 : e ≠ a2 := by
    intro h
    apply ha2
    rw [← h]
    exact Finset.mem_of_mem_erase he_er
  have h := window_coord_unique hWF hC2 hg2 hcand_sum he_C2
  dsimp only [g2_cand] at h
  rw [if_neg he_ne_a2] at h
  exact h

end CarbonHelpers

section Mut

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (C3) (MUT). -/
theorem mut_rule [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hPG : PartnerGap cs χ) (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (hWE : WindowExpand cs χ) (hSP : ClusterSpans χ) :
    MutRule cs χ := by
  intro C hC a ha a2 ha2 hC2 m m' hm hm' b _ g g2 hg hg2
  let C2 : Finset (B →₀ ℝ) := insert a2 (C.erase a)
  have ha2_ner : a2 ∉ C.erase a := fun h => ha2 (Finset.mem_of_mem_erase h)
  have ha2_C2 : a2 ∈ C2 := Finset.mem_insert_self a2 (C.erase a)
  have ha_not_C2 : a ∉ C2 := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | her
    · exact ha2 ha
    · exact (Finset.mem_erase.mp her).1 rfl
  have her_C2 : C2.erase a2 = C.erase a := Finset.erase_insert ha2_ner
  have hflip_back : insert a (C2.erase a2) = C := by
    rw [her_C2, Finset.insert_erase ha]
  have hC_back : IsCluster χ (insert a (C2.erase a2)) := by
    rw [hflip_back]
    exact hC
  have hrel_lt : ∀ θ : ℕ, elapsed χ θ a2 < elapsed χ θ a →
      winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, m e • winLift χ θ e :=
    (partner_rel cs χ hSG hPG hWF hLO hLP hC ha ha2 hC2 m hm).2
  have hrel_gt : ∀ θ : ℕ, elapsed χ θ a < elapsed χ θ a2 →
      winLift χ θ a + winLift χ θ a2 = ∑ e ∈ C.erase a, m' e • winLift χ θ e := by
    intro θ hgt
    have hrev := (partner_rel cs χ hSG hPG hWF hLO hLP hC2 ha2_C2 ha_not_C2 hC_back m' hm').2 θ hgt
    rw [add_comm (winLift χ θ a2) (winLift χ θ a), her_C2] at hrev
    exact hrev
  let θb : ℕ := levIdx χ b + 1
  have hne : elapsed χ θb a2 ≠ elapsed χ θb a :=
    elapsed_ne_of_flip cs χ hPG hC ha ha2 hC2 θb
  have hg2_a2 : g2 a2 = -g a := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mut_step_of_rel hWF ha ha2 hC2 (hrel_lt θb hlt) hg hg2).1
    · exact (mut_step_of_rel hWF ha ha2 hC2 (hrel_gt θb hgt) hg hg2).1
  refine ⟨hg2_a2, ?_, ?_⟩
  · intro hlt
    exact (mut_step_of_rel hWF ha ha2 hC2 (hrel_lt θb hlt) hg hg2).2
  · intro hgt
    exact (mut_step_of_rel hWF ha ha2 hC2 (hrel_gt θb hgt) hg hg2).2

end Mut

end HXT195
