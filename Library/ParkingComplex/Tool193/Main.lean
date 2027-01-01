/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step60.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# The exchange determinant and the sign of a coordinate

HAND PROOF. Let `C` be a cluster, `a ∈ C` and `b` its exchange partner.
(1) `hurwitz`: if the level of `b` is higher than that of `a`, then `b = -(product of the reflections in the roots of C of the levels strictly
between) a`. The dual root of `a` at the level of `b` is `-b` (hypothesis `ClockSign`), and one step before it is that image of `a`. The two differ by
the reflections in the roots of `C` of the level of `b`; these roots are orthogonal to `b`, so `b` is fixed.
(2) `flipDet`: if `b` replaces `a` in the ordered cluster, the determinant changes its sign exactly. In (1) each reflection changes the vector at the
place of `a` by a multiple of another root of the cluster, which does not change the determinant (`det_range_update`). If the level of `b` is lower,
change the roles of the two clusters. `flipSign`: the determinant of a cluster is not zero (`cluster_det_ne_zero`), so the product of the two
determinants is negative.
(3) `ordSign`: let `s` be the level of `β`, and let `g` be the coefficient of `a` in the expansion of `β` in the window vectors of `C` for the
threshold `s + 1`. Then `g ≥ 0` if `a` is met more recently than `b`, and `g ≤ 0` in the other case. The coefficient is `-(ρ_a, g_(s+2) ω_j)` with `β
= g_s α_j`. A fundamental weight has a product `≥ 0` with each positive root, so `g_(s+2) ω_j` has a product `≥ 0` with each root of `Φ(s+2)`, and the
clock lemma says which one of `ρ_a`, `-ρ_a` is in `Φ(s+2)`. The top level `s = h + 1` uses the last window and the fact that `g_(s+2) ω_j` is also
orthogonal to the roots of the frame that leave.

FIDELITY. This is a support file. It states no printed result of the paper. `ClockSign`, `ClockLemma`, `PartnerGap` and the facts on frames, windows
and levels are explicit hypotheses; other files of the library prove them.
-/

namespace HXT193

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

section Gallery

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`g_t`, `t ∈ ℤ`): `g_(2m+1) = c^m`, `g_(2m+2) = c^m t-` (`c = t- t+ = χ.prod true * χ.prod false`,
`t- = c_b = χ.prod true`, `t+ = c_w = χ.prod false`): `g_1 = 1`, `g_2 = t-`, `g_0 = t+`, `g_(t+1) = g_t τ_t`
(`gT_succ`), `g_(t+2) = c g_t` (`gT_add_two`), and on `ℕ` it is `gLev` (`gT_natCast`).  `/`, `%` on `ℤ` are
Lean's Euclidean ones (`(-1) / 2 = -1`, `(-1) % 2 = 1`). -/
noncomputable def gT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : W :=
  (χ.prod true * χ.prod false) ^ ((t - 1) / 2) * (if t % 2 = 0 then χ.prod true else 1)

/-- (`B~_t = g_t {α_v : v ∈ I(t)}`; `I(t) = I-` (black, `true`) for odd `t`, `I+` (white, `false`) for even
`t`).  THE FRAME OF TIME `t`: the vectors of the lifted roots of time `t` (for `0 ≤ t ≤ h + 1` the level `t`:
`lev_eq_frameB`; the deck shift `(t, v) ↦ (t + h + 2, -c v)`: `frameB_deck`). -/
noncomputable def frameB [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  {v | ∃ i, χ.colour i = decide (t % 2 = 1) ∧
    v = CoxeterSystem.geometricRepresentation cs (gT χ t) (simpleRoot i)}

/-- (`Φ(t) = g_t Φ⁺`; `Ψ_s = Φ(s + 1)`, the roots of the `h` times after `s`).  THE POSITIVE SYSTEM OF
TIME `t`. -/
noncomputable def posSys [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  CoxeterSystem.geometricRepresentation cs (gT χ t) '' positiveRoots cs

noncomputable def reflProd (cs : CoxeterSystem M W) (S : Finset (B →₀ ℝ)) : W :=
  (S.toList.map (rootRefl cs)).prod

end Gallery

section Inputs3

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def FRFacts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (t : ℤ) (v : B →₀ ℝ),
    v ∈ posSys cs χ (t + 1) ↔ (v ∈ posSys cs χ t ∧ v ∉ frameB cs χ t) ∨ -v ∈ frameB cs χ t) ∧
  (∀ (t : ℤ) (S : Finset (B →₀ ℝ)), (↑S : Set (B →₀ ℝ)) ⊆ frameB cs χ t →
    (∀ v ∈ posSys cs χ t, v ∉ S →
        CoxeterSystem.geometricRepresentation cs (reflProd cs S) v ∈ posSys cs χ t) ∧
      ∀ β ∈ S, CoxeterSystem.geometricRepresentation cs (reflProd cs S) β = -β) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ posSys cs χ t ↔ ∃ j : ℕ, j < χ.order ∧ v ∈ frameB cs χ (t + j)) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ frameB cs χ (t + χ.order) ↔ -v ∈ frameB cs χ t) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ frameB cs χ (t + ((χ.order : ℤ) + 2)) ↔
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) v ∈ frameB cs χ t) ∧
  (∀ {t t' : ℤ} {v : B →₀ ℝ}, v ∈ frameB cs χ t → v ∈ frameB cs χ t' →
    (t - t') % (2 * (χ.order : ℤ)) = 0) ∧
  (∀ (t : ℕ), t ≤ χ.order + 1 → lev χ t = frameB cs χ (t : ℤ)) ∧
  (∀ (t : ℤ) {u v : B →₀ ℝ}, u ∈ frameB cs χ t → v ∈ frameB cs χ t → u ≠ v →
    F16.CoxeterMatrix.geometricForm M u v = 0)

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

/-- (THE CLOCK LEMMA, on the windows `θ ≤ h + 1`): `a2` above `a` in `W_θ(C)` (smaller elapsed time) gives
`ρ_a^(θ) ∈ Ψ_θ = Φ(θ + 1)`; below gives `ρ_a^(θ) ∈ -Φ(θ + 1)`. -/
def ClockLemma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ θ : ℕ, θ ≤ χ.order + 1 →
      (elapsed χ θ a2 < elapsed χ θ a → dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1)) ∧
      (elapsed χ θ a < elapsed χ θ a2 → -dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1))

end Inputs3

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def FlipSign {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ), Function.Injective a → v ∉ Set.range a →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image (Function.update a i v)) →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a *
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) < 0

/-- (the exact form of the flip sign: `det R_C2 = -det R_C`).  THE FLIP DETERMINANT. -/
def FlipDet {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ), Function.Injective a → v ∉ Set.range a →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image (Function.update a i v)) →
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) =
        -(Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a

end Orient

section Inputs4

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def PartnerGap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → ∀ (a2 : B →₀ ℝ), a2 ∉ C →
    IsCluster χ (insert a2 (C.erase a)) →
    levIdx χ a + 2 ≤ levIdx χ a2 + χ.order + 2 ∧ levIdx χ a2 + 2 ≤ levIdx χ a + χ.order + 2 ∧
      (levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a)

def FRMore [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (t : ℤ), gT χ (t + 1) = gT χ t * χ.prod (decide (t % 2 = 1))) ∧
  (∀ (ω : B → B →₀ ℝ),
    (∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0) →
    ∀ (s : ℤ) (v : B), χ.colour v = decide (s % 2 = 1) →
    CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (xv χ (CoxeterSystem.geometricRepresentation cs (gT χ s) (simpleRoot v))) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gT χ (s + 2)) (ω v))

def OrdSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ b ∈ aPos cs, ∀ g : (B →₀ ℝ) → ℝ, b = ∑ e ∈ C, g e • winLift χ (levIdx χ b + 1) e →
      (elapsed χ (levIdx χ b + 1) a < elapsed χ (levIdx χ b + 1) a2 → 0 ≤ g a) ∧
      (elapsed χ (levIdx χ b + 1) a2 < elapsed χ (levIdx χ b + 1) a → g a ≤ 0)

end Inputs4

section Corollaries

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma gamma_data [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) :
    C ∈ gammaC χ ↔ C ⊆ aPos cs ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Compat χ x y := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

/-- The partner `a2` of a flip is almost positive.  Stated without `[DecidableEq B]`, so `insert a2 (C.erase a)`
carries the same `DecidableEq (B →₀ ℝ)` instance as in `ClockSign`, `ClockLemma`, `PartnerGap`, `OrdSign`. -/
lemma partner_mem_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {C : Finset (B →₀ ℝ)} {a a2 : B →₀ ℝ} (hC2 : IsCluster χ (insert a2 (C.erase a))) :
    a2 ∈ aPos cs :=
  ((gamma_data χ _).mp hC2.1).1 (Finset.mem_insert_self _ _)

/-- `IsCluster χ (insert v (C.erase x))` does not depend on the `DecidableEq (B →₀ ℝ)` instance (the named Props
carry `FunLike.toDecidableEq` there, a context with `[DecidableEq B]` picks `Finsupp.instDecidableEq`). -/
lemma isCluster_insert_erase_inst [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (i1 i2 : DecidableEq (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) (x v : B →₀ ℝ)
    (h : IsCluster χ (@Insert.insert _ _ (@Finset.instInsert _ i1) v (@Finset.erase _ i1 C x))) :
    IsCluster χ (@Insert.insert _ _ (@Finset.instInsert _ i2) v (@Finset.erase _ i2 C x)) := by
  obtain rfl : i1 = i2 := by
    funext p q
    exact Subsingleton.elim _ _
  exact h

lemma dualRoot_prev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (hθ : θ + 1 ≤ χ.order + 1) (a : B →₀ ℝ) (hne : levIdx χ a ≠ θ + 1) :
    dualRoot cs χ C θ a = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1))
      (dualRoot cs χ C (θ + 1) a) := by
  have hh := hWF.2.2.2.1 C θ hθ a hne
  have he := congrArg (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1))) hh
  rw [← F16.Glue.geometricRepresentation_mul_apply, hWF.1 C hC (θ + 1) hθ,
    F16.Glue.geometricRepresentation_one_apply] at he
  exact he.symm

/-- (C1) HURWITZ, level form (window `h + 1`): if the partner `a2` has the higher level, then `a2 = -σ(L) a`, `L` the
product of the reflections of the roots of `C` of the levels strictly between (for the lower level apply it to the
cluster `(C - a) ∪ {a2}` and its partner `a`). -/
theorem hurwitz [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hSG : ClockSign cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) (hk : levIdx χ a < levIdx χ a2) :
    a2 = -CoxeterSystem.geometricRepresentation cs (levRange χ C (levIdx χ a) (levIdx χ a2 - 1)) a := by
  classical
  have hp := partner_mem_aPos χ hC2
  have hkb := hLP.1 hp
  have hs : levIdx χ a2 - 1 + 1 = levIdx χ a2 := by omega
  have hfix : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (levIdx χ a2)) a2 = a2 := by
    apply hWF.2.2.1 C hC (levIdx χ a2) a2
    intro e he hel
    exact hLO _ hkb.1 e hel a2 hkb.2 (fun hh => ha2 (hh ▸ he))
  have hr := dualRoot_prev cs χ hWF C hC (levIdx χ a2 - 1) (by omega) a (by omega)
  rw [hs, hSG C hC a ha a2 ha2 hC2, map_neg, hfix] at hr
  rw [dualRoot, if_pos (show levIdx χ a ≤ levIdx χ a2 - 1 by omega)] at hr
  simpa only [neg_neg] using (congrArg Neg.neg hr).symm

lemma det_refl_update [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (a : B → B →₀ ℝ) (i j : B) (hji : j ≠ i) (hr : a j ∈ roots cs) (v : B →₀ ℝ) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det
        (Function.update a i (CoxeterSystem.geometricRepresentation cs (rootRefl cs (a j)) v)) =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) := by
  rw [F48.RootApi.rootRefl_apply cs hr, AlternatingMap.map_update_sub,
    AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ a hji.symm,
    smul_zero, sub_zero]

lemma det_root_word_update [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (a : B → B →₀ ℝ) (i : B) (L : List (B →₀ ℝ))
    (hL : ∀ e ∈ L, ∃ j : B, j ≠ i ∧ a j = e ∧ e ∈ roots cs) (v : B →₀ ℝ) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det
        (Function.update a i (CoxeterSystem.geometricRepresentation cs ((L.map (rootRefl cs)).prod) v)) =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, F16.Glue.geometricRepresentation_one_apply]
  | cons e L ih =>
      obtain ⟨j, hji, he, hr⟩ := hL e (by simp)
      rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply, ← he,
        det_refl_update cs a i j hji (he.symm ▸ hr)]
      exact ih (fun x hx => hL x (by simp [hx]))

lemma det_level_update [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hLP : LevPart cs χ) (a : B → B →₀ ℝ) (i : B)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hCa : C = Finset.univ.image a)
    (k : ℕ) (hk : k ≤ χ.order + 1) (hki : levIdx χ (a i) ≠ k) (v : B →₀ ℝ) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det
        (Function.update a i (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C k) v)) =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) := by
  classical
  apply det_root_word_update
  intro e he
  have hem := Finset.mem_filter.mp (Finset.mem_toList.mp he)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hCa ▸ hem.1)
  refine ⟨j, ?_, hj, F48.RootApi.mem_roots_of_mem_aPos cs (((gamma_data χ C).mp hC.1).1 hem.1)⟩
  intro hji
  subst j
  exact hki (hj.symm ▸ hLP.2 hk hem.2)

lemma det_range_update [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hLP : LevPart cs χ) (a : B → B →₀ ℝ) (i : B)
    (hC : IsCluster χ (Finset.univ.image a)) (q : ℕ) (v : B →₀ ℝ) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det
        (Function.update a i (CoxeterSystem.geometricRepresentation cs
          (levRange χ (Finset.univ.image a) (levIdx χ (a i)) q) v)) =
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) := by
  classical
  have hw (L : List ℕ) (hL : ∀ k ∈ L, k ≤ χ.order + 1 ∧ levIdx χ (a i) < k) :
      ∀ v : B →₀ ℝ,
      (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det
          (Function.update a i (CoxeterSystem.geometricRepresentation cs
            ((L.map (F48.levProd χ (Finset.univ.image a))).prod) v)) =
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) := by
    induction L with
    | nil => intro v; simp only [List.map_nil, List.prod_nil, F16.Glue.geometricRepresentation_one_apply]
    | cons k L ih =>
        intro v
        have hk := hL k (by simp)
        rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply,
          det_level_update cs χ hLP a i _ hC rfl k hk.1 (by omega)]
        exact ih (fun t ht => hL t (by simp [ht])) v
  apply hw
  intro k hk
  have hh := List.mem_filter.mp hk
  have hkr := List.mem_range.mp (List.mem_reverse.mp hh.1)
  have htest : levIdx χ (a i) < k ∧ k ≤ q := of_decide_eq_true hh.2
  exact ⟨by omega, htest.1⟩

lemma image_update_cluster [Fintype B] [DecidableEq B] (a : B → B →₀ ℝ)
    (i : B) (v : B →₀ ℝ) (ha : Function.Injective a) :
    Finset.univ.image (Function.update a i v) = insert v ((Finset.univ.image a).erase (a i)) := by
  classical
  ext e
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j; simp
    · right
      refine ⟨?_, j, ?_⟩
      · simpa only [Function.update_of_ne hj] using (fun he => hj (ha he))
      · simp only [Function.update_of_ne hj]
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · exact ⟨i, Function.update_self i _ a⟩
    · exact ⟨j, Function.update_of_ne (fun hj => hne (congrArg a hj)) v a⟩

lemma update_injective [Fintype B] [DecidableEq B] (a : B → B →₀ ℝ)
    (i : B) (v : B →₀ ℝ) (ha : Function.Injective a) (hv : v ∉ Set.range a) :
    Function.Injective (Function.update a i v) := by
  intro j k h
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · exact hk.symm
    · rw [Function.update_self, Function.update_of_ne hk] at h
      exact (hv ⟨k, h.symm⟩).elim
  · by_cases hk : k = i
    · subst k
      rw [Function.update_of_ne hj, Function.update_self] at h
      exact (hv ⟨j, h⟩).elim
    · rw [Function.update_of_ne hj, Function.update_of_ne hk] at h
      exact ha h

lemma old_not_update_range [Fintype B] [DecidableEq B] (a : B → B →₀ ℝ)
    (i : B) (v : B →₀ ℝ) (ha : Function.Injective a) (hv : v ∉ Set.range a) :
    a i ∉ Set.range (Function.update a i v) := by
  rintro ⟨j, hj⟩
  by_cases he : j = i
  · subst j
    rw [Function.update_self] at hj
    exact hv ⟨i, hj.symm⟩
  · rw [Function.update_of_ne he] at hj
    exact he (ha hj)

lemma flipDet_forward [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hSG : ClockSign cs χ) (hWF : WFFacts cs χ)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (a : B → B →₀ ℝ) (i : B) (v : B →₀ ℝ) (ha : Function.Injective a) (hv : v ∉ Set.range a)
    (hC : IsCluster χ (Finset.univ.image a)) (hD : IsCluster χ (Finset.univ.image (Function.update a i v)))
    (hlt : levIdx χ (a i) < levIdx χ v) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det (Function.update a i v) =
      -(Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a := by
  classical
  have hd : IsCluster χ (insert v ((Finset.univ.image a).erase (a i))) := by
    simpa only [image_update_cluster a i v ha] using hD
  have hh := hurwitz cs χ hSG hWF hLO hLP (Finset.univ.image a) hC (a i)
    (by simp) v (by simpa using hv) (isCluster_insert_erase_inst χ _ _ _ _ _ hd) hlt
  rw [hh, AlternatingMap.map_update_neg, det_range_update cs χ hLP a i hC,
    Function.update_eq_self]

/-- (C1) THE FLIP DETERMINANT: `det R_C2 = -det R_C` exactly. -/
theorem flipDet [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hSG : ClockSign cs χ) (hPG : PartnerGap cs χ) (hWF : WFFacts cs χ)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ) : FlipDet χ := by
  classical
  intro a i v ha hv hC hD
  have hd : IsCluster χ (insert v ((Finset.univ.image a).erase (a i))) := by
    simpa only [image_update_cluster a i v ha] using hD
  have hg := hPG (Finset.univ.image a) hC (a i) (by simp) v (by simpa using hv)
    (isCluster_insert_erase_inst χ _ _ _ _ _ hd)
  rcases hg.2.2 with hlt | hlt
  · exact flipDet_forward cs χ hSG hWF hLO hLP a i v ha hv hC hD (by omega)
  · have hu := flipDet_forward cs χ hSG hWF hLO hLP (Function.update a i v) i (a i)
      (update_injective a i v ha hv) (old_not_update_range a i v ha hv) hD
      (by simpa only [Function.update_idem, Function.update_eq_self] using hC)
      (by simpa only [Function.update_self] using (show levIdx χ v < levIdx χ (a i) by omega))
    simpa only [Function.update_idem, Function.update_eq_self, neg_neg] using (congrArg Neg.neg hu).symm

lemma cluster_family_independent [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hWF : WFFacts cs χ) (hLP : LevPart cs χ)
    (a : B → B →₀ ℝ) (ha : Function.Injective a) (hC : IsCluster χ (Finset.univ.image a)) :
    LinearIndependent ℝ a := by
  classical
  have hpair (j i : B) :
      2 * F16.CoxeterMatrix.geometricForm M (a j)
        (xv χ (dualRoot cs χ (Finset.univ.image a) (χ.order + 1) (a i))) =
          if j = i then 1 else 0 := by
    have hj : a j ∈ Finset.univ.image a := by simp
    have hi : a i ∈ Finset.univ.image a := by simp
    have hp := ((gamma_data χ (Finset.univ.image a)).mp hC.1).1 hj
    have hh := hWF.2.2.2.2.2.2.2.2.2.1 (Finset.univ.image a) hC (χ.order + 1) (a j) (a i) hj hi
    rw [winLift, if_pos (hLP.1 hp).1] at hh
    simpa only [ha.eq_iff] using hh
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hh := congrArg (fun x => 2 * F16.CoxeterMatrix.geometricForm M x
    (xv χ (dualRoot cs χ (Finset.univ.image a) (χ.order + 1) (a i)))) hg
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply, mul_zero, Finset.mul_sum] at hh
  have he (j : B) : 2 * (g j * F16.CoxeterMatrix.geometricForm M (a j)
      (xv χ (dualRoot cs χ (Finset.univ.image a) (χ.order + 1) (a i)))) =
        g j * (if j = i then 1 else 0) := by
    rw [← hpair j i]
    ring
  simp_rw [he] at hh
  simpa using hh

lemma cluster_det_ne_zero [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hWF : WFFacts cs χ) (hLP : LevPart cs χ)
    (a : B → B →₀ ℝ) (ha : Function.Injective a) (hC : IsCluster χ (Finset.univ.image a)) :
    (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a ≠ 0 := by
  have hi := cluster_family_independent cs χ hWF hLP a ha hC
  have hs := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_finsupp_self (R := ℝ)).symm
  exact ((Module.Basis.is_basis_iff_det (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ))).mp
    ⟨hi, hs⟩).ne_zero

theorem flipSign [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hSG : ClockSign cs χ) (hPG : PartnerGap cs χ) (hWF : WFFacts cs χ)
    (hLO : LevOrth cs χ) (hLP : LevPart cs χ) (hSP : ClusterSpans χ) : FlipSign χ := by
  intro a i v ha hv hC hD
  rw [flipDet cs hM χ hSG hPG hWF hLO hLP a i v ha hv hC hD]
  have hn := cluster_det_ne_zero cs χ hWF hLP a ha hC
  have hp := sq_pos_of_ne_zero hn
  nlinarith

lemma form_weight [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (x : B →₀ ℝ) (i : B) : F16.CoxeterMatrix.geometricForm M x (ω i) = x i := by
  have hx : x = x.sum (fun j r => r • simpleRoot j) := by
    simp only [simpleRoot, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.sum_single x).symm
  conv_lhs => rw [hx]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hω i, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hi).symm

lemma pair_positive_nonneg [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (t : ℤ) (i : B) {v : B →₀ ℝ} (hv : v ∈ posSys cs χ t) :
    0 ≤ F16.CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs (gT χ t) (ω i)) := by
  obtain ⟨x, hx, rfl⟩ := hv
  rw [F16.Glue.geometricForm_geometricRepresentation, form_weight hω]
  exact hx.2 i

lemma colourProd_simpleRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool}
    {i : B} (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot i) = -simpleRoot i := by
  rw [F44.Bridge.prod_apply, Finset.sum_eq_single i]
  · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one, two_smul]
    abel
  · intro j hj hji
    rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hji
      ((Finset.mem_filter.mp hj).2.trans hi.symm), mul_zero, zero_smul]
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h

lemma pair_frame_next_zero [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hXV : FRMore cs χ)
    (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (t : ℤ) (i : B) (hi : χ.colour i ≠ decide (t % 2 = 1)) {v : B →₀ ℝ} (hv : v ∈ frameB cs χ t) :
    F16.CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs (gT χ (t + 1)) (ω i)) = 0 := by
  obtain ⟨j, hj, rfl⟩ := hv
  have hji : j ≠ i := by intro h; subst j; exact hi hj
  have hn : CoxeterSystem.geometricRepresentation cs (gT χ (t + 1)) (simpleRoot j) =
      -CoxeterSystem.geometricRepresentation cs (gT χ t) (simpleRoot j) := by
    rw [hXV.1 t, F16.Glue.geometricRepresentation_mul_apply, colourProd_simpleRoot cs χ hj, map_neg]
  have hh := F16.Glue.geometricForm_geometricRepresentation cs (gT χ (t + 1)) (simpleRoot j) (ω i)
  rw [hn, hω i j, if_neg hji] at hh
  simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using hh

lemma pair_next_nonneg [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hFR : FRFacts cs χ) (hXV : FRMore cs χ)
    (ω : B → B →₀ ℝ)
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    (t : ℤ) (i : B) (hi : χ.colour i ≠ decide (t % 2 = 1)) {v : B →₀ ℝ} (hv : v ∈ posSys cs χ t) :
    0 ≤ F16.CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs (gT χ (t + 1)) (ω i)) := by
  by_cases hf : v ∈ frameB cs χ t
  · rw [pair_frame_next_zero cs χ hXV ω hω t i hi hf] <;> exact le_rfl
  · exact pair_positive_nonneg cs χ ω hω (t + 1) i ((hFR.1 t v).mpr (Or.inl ⟨hv, hf⟩))

lemma parity_next_ne (t : ℤ) : decide (t % 2 = 1) ≠ decide ((t + 1) % 2 = 1) := by
  by_cases h : t % 2 = 1 <;> by_cases h' : (t + 1) % 2 = 1 <;> simp_all <;> omega

lemma levRange_saturated [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (p q : ℕ) (hq : χ.order + 1 ≤ q) :
    levRange χ C p q = levRange χ C p (χ.order + 1) := by
  classical
  have hf : ((List.range (χ.order + 2)).reverse).filter (fun l => decide (p < l ∧ l ≤ q)) =
      ((List.range (χ.order + 2)).reverse).filter (fun l => decide (p < l ∧ l ≤ χ.order + 1)) := by
    apply List.filter_congr
    intro l hl
    have hh := List.mem_range.mp (List.mem_reverse.mp hl)
    simp only [show l ≤ q by omega, show l ≤ χ.order + 1 by omega, and_true]
  unfold levRange
  rw [hf]

lemma dualRoot_saturated [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) (ha : a ∈ aPos cs)
    (q : ℕ) (hq : χ.order + 1 ≤ q) :
    dualRoot cs χ C q a = dualRoot cs χ C (χ.order + 1) a := by
  have hk := (hLP.1 ha).1
  simp only [dualRoot, if_pos hk, if_pos (hk.trans hq), levRange_saturated χ C _ q hq]

/-- (C2) THE THRESHOLD RULE = (ORDSIGN). -/
theorem ordSign [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCL : ClockLemma cs χ) (hFR : FRFacts cs χ) (hXV : FRMore cs χ) (hWF : WFFacts cs χ)
    (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) : OrdSign cs χ := by
  classical
  intro C hC a ha a2 ha2 hC2 b hb g hg
  let s := levIdx χ b
  let rho := dualRoot cs χ C (s + 1) a
  have hs : s ≤ χ.order + 1 := (hLP.1 hb).1
  have hbl : b ∈ lev χ s := (hLP.1 hb).2
  have hbf : b ∈ frameB cs χ (s : ℤ) := by
    rw [← hFR.2.2.2.2.2.2.1 s hs]
    exact hbl
  obtain ⟨j, hj, hbj⟩ := hbf
  obtain ⟨ω, hω0⟩ := F8.exists_isFundamentalWeights cs
  have hω : ∀ i k, F16.CoxeterMatrix.geometricForm M (simpleRoot k) (ω i) = if k = i then 1 else 0 := hω0
  let z := CoxeterSystem.geometricRepresentation cs (gT χ ((s : ℤ) + 2)) (ω j)
  have hc : g a = -F16.CoxeterMatrix.geometricForm M rho z := by
    have hh := hWF.2.2.2.2.2.2.2.2.1 C hC (s + 1) b g hg a ha
    change g a = -(2 * F16.CoxeterMatrix.geometricForm M rho
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) at hh
    rw [hbj, hXV.2 ω hω (s : ℤ) j hj, map_smul, smul_eq_mul] at hh
    change g a = -(2 * ((1 / 2 : ℝ) * F16.CoxeterMatrix.geometricForm M rho z)) at hh
    linarith
  have hsign :
      (elapsed χ (s + 1) a2 < elapsed χ (s + 1) a → 0 ≤ F16.CoxeterMatrix.geometricForm M rho z) ∧
      (elapsed χ (s + 1) a < elapsed χ (s + 1) a2 → 0 ≤ F16.CoxeterMatrix.geometricForm M (-rho) z) := by
    by_cases hlow : s ≤ χ.order
    · have hcl := hCL C hC a ha a2 ha2 hC2 (s + 1) (by omega)
      have ht : ((s + 1 : ℕ) : ℤ) + 1 = (s : ℤ) + 2 := by omega
      constructor
      · intro hh
        apply pair_positive_nonneg cs χ ω hω ((s : ℤ) + 2) j
        simpa only [ht] using hcl.1 hh
      · intro hh
        apply pair_positive_nonneg cs χ ω hω ((s : ℤ) + 2) j
        simpa only [ht] using hcl.2 hh
    · have htop : s = χ.order + 1 := by omega
      have hap := ((gamma_data χ C).mp hC.1).1 ha
      have ha2p := partner_mem_aPos χ hC2
      have hka := (hLP.1 hap).1
      have hka2 := (hLP.1 ha2p).1
      have hr : rho = dualRoot cs χ C (χ.order + 1) a :=
        dualRoot_saturated cs χ hLP C a hap (s + 1) (by omega)
      have hea : elapsed χ (s + 1) a = elapsed χ (χ.order + 1) a + 1 := by
        unfold elapsed
        split_ifs <;> omega
      have heb : elapsed χ (s + 1) a2 = elapsed χ (χ.order + 1) a2 + 1 := by
        unfold elapsed
        split_ifs <;> omega
      have hcl := hCL C hC a ha a2 ha2 hC2 (χ.order + 1) le_rfl
      have hj' : χ.colour j ≠ decide (((s : ℤ) + 1) % 2 = 1) := by
        rw [hj]
        exact parity_next_ne (s : ℤ)
      have hpair (v : B →₀ ℝ) (hv : v ∈ posSys cs χ ((s : ℤ) + 1)) :
          0 ≤ F16.CoxeterMatrix.geometricForm M v z := by
        have hh := pair_next_nonneg cs χ hFR hXV ω hω ((s : ℤ) + 1) j hj' hv
        have ht : (s : ℤ) + 1 + 1 = (s : ℤ) + 2 := by ring
        simpa only [ht] using hh
      constructor
      · intro hh
        apply hpair
        simpa only [hr, htop] using hcl.1 (by omega)
      · intro hh
        apply hpair
        simpa only [hr, htop] using hcl.2 (by omega)
  constructor
  · intro hh
    have hp := hsign.2 hh
    simp only [map_neg, LinearMap.neg_apply] at hp
    linarith
  · intro hh
    have hp := hsign.1 hh
    linarith

end Corollaries

end HXT193
