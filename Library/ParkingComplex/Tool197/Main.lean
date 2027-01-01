/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Assembly of the sign theorem for the coordinate matrices

HAND PROOF. The file puts the steps of the companion files together; each step enters as a hypothesis for all finite Coxeter groups.
`goSign_of_tasks`: from the compatibility criterion, the equality of the Gram matrices of the labels, and the facts on levels, frames and windows, one
gets in this order: the gap between the levels of exchange partners, the sign of the dual root, the clock lemma, the exchange determinant, the sign of
the coordinates, the one-sign theorem, the exchange rule, the determinant formula and, last, the sign of the determinant of the coordinate matrix
(`GoSign`). `flipSignAll_of_tasks` does the first steps only, up to the theorem that two adjacent clusters have determinants of opposite signs.
`orG_of_goSign_nondeg`: let `E` be the matrix of the times since the roots of the first cluster were met, and suppose that `det(cos(t (E - (h+2)/2))
G)`, with the product taken entry by entry, is not `0` for `0 ≤ t ≤ π/(h+2)`. Then the matrix with the entries `sin(π E_ij/(h+2)) G_ij` has the same
determinant sign as `G`, which `GoSign` gives as the product of the signs of the two cluster determinants. The proof numbers the index set by `Fin n`;
the determinant does not change.

FIDELITY. This is a support file. It states no printed result of the paper. The theorems are conditional: the steps, and the condition that the
determinant does not vanish along the cosine path, are explicit hypotheses.
-/

namespace HXT197

open F1 F16

open scoped Polynomial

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

/-- NAMED HYPOTHESIS, EULER COMPATIBILITY (it follows from FZ's axioms):
for almost positive roots `a`, `b` with `k_a > k_b`, `a ∥ b ⟺ ω(b, a) = B(b, x_a) = 0`.  (Its `⟸` is used here.) -/
def EulerCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, levIdx χ b < levIdx χ a →
    (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0)

def LevBelt [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ {a b : B →₀ ℝ} {p q : ℕ} (_hp : p ≤ χ.order + 1) (_hqp : q ≤ p) (_hpq : p ≤ q + 1)
    (_ha : a ∈ lev χ p) (_hb : b ∈ lev χ q) (_hab : a ≠ b), Compat χ a b

/-- NAMED HYPOTHESIS AT THE WRAP (levels differing by `1` modulo `h + 2`): a root of level `h + 1` and a
root of level `0` are compatible (`R` maps them to levels `1` and `2`). -/
def LevBeltWrap [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a b : B →₀ ℝ, a ∈ lev χ (χ.order + 1) → b ∈ lev χ 0 → Compat χ a b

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

def LabelWindow [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (b : B →₀ ℝ) (p : ℕ) (g : (B →₀ ℝ) → ℝ),
    b = ∑ a ∈ C, g a • winLift χ (p + 1) a →
    labelY cs χ C p b = ∑ a ∈ C, (winSign χ (p + 1) a * g a) • xv χ a

def WindowExpand [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ),
    b = ∑ a ∈ C, -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))) • winLift χ θ a

/-- (THEOREM SCG).  ROW SIGN COHERENCE: for clusters `C`, `C'` and `a ∈ C`, the window
coordinates at `a` of the roots `b ∈ C'` (each in its own window `levIdx b + 1`) are all `≥ 0` or all `≤ 0`. -/
def SCG [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ C' : Finset (B →₀ ℝ), IsCluster χ C' → ∀ a ∈ C,
    ∀ g : (B →₀ ℝ) → (B →₀ ℝ) → ℝ, (∀ b ∈ C', b = ∑ e ∈ C, g b e • winLift χ (levIdx χ b + 1) e) →
      (∀ b ∈ C', 0 ≤ g b a) ∨ (∀ b ∈ C', g b a ≤ 0)

end Wall

section Inputs8

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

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

end Inputs8

section Orient

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def OrG (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det (Matrix.of fun i j =>
          Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j)) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def GoSign (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      SignType.sign (Matrix.det G) =
        SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a) *
          SignType.sign ((Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a')

def GoDet (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ (a a' : B → B →₀ ℝ), Function.Injective a → Function.Injective a' →
    IsCluster χ (Finset.univ.image a) → IsCluster χ (Finset.univ.image a') →
    ∀ G : Matrix B B ℝ, (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) →
      Matrix.det G * (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a =
        (Finsupp.basisSingleOne : Module.Basis B ℝ (B →₀ ℝ)).det a'

end Orient

def FlipSignAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, FlipSign χ

section CQ

/-- (weight convention `φ : ℤ → ℝ`).  THE WEIGHTED MATRIX `φ(E) ∘ G`: entry `(i, j)` is
`φ(E i j) * G i j` (`E` the elapsed times, `G` Theorem W's window coordinates; rows `C`, columns `C'`). -/
noncomputable def wt {ι : Type*} (φ : ℤ → ℝ) (E : ι → ι → ℤ) (G : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => φ (E i j) * G i j

noncomputable def sineClock (h : ℕ) (e : ℤ) : ℝ :=
  Real.sin (Real.pi * (e : ℝ) / ((h : ℝ) + 2))

/-- NONDEG(cos on `[0, π/(h+2)]`): along the cosine clock `t ↦ cos(t (E - (h+2)/2)) ∘ G`,
`0 ≤ t ≤ π/(h+2)`, the determinant never vanishes. -/
def NondegCos (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / ((h : ℝ) + 2)),
    (wt (fun e => Real.cos (t * ((e : ℝ) - ((h : ℝ) + 2) / 2))) E G).det ≠ 0

def GO {n : ℕ} (G R : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  SignType.sign G.det = SignType.sign R.det

end CQ

section PairDef

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

def U3PairAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (h n : ℕ) (E : Fin n → Fin n → ℤ)
    (G' : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  χ.order = h ∧ ∃ (e : B ≃ Fin n) (a a' : B → B →₀ ℝ) (G : Matrix B B ℝ),
    Function.Injective a ∧ Function.Injective a' ∧
      IsCluster χ (Finset.univ.image a) ∧ IsCluster χ (Finset.univ.image a') ∧
      (∀ j, a' j = ∑ i, G i j • winLift χ (levIdx χ (a' j) + 1) (a i)) ∧
      (∀ i j, E i j = elapsed χ (levIdx χ (a' (e.symm j)) + 1) (a (e.symm i))) ∧
      ∀ i j, G' i j = G (e.symm i) (e.symm j)

end PairDef

section Named

def EulerCompatAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, EulerCompat cs χ

def ProjAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      LevPart cs χ ∧ LevBelt cs χ ∧ LevBeltWrap cs χ ∧ ClusterSpans χ ∧ LabelWindow cs χ

def FRWFAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      FRFacts cs χ ∧ FRMore cs χ ∧ LevOrth cs χ ∧ ClusterFactor cs χ ∧ WFFacts cs χ ∧ WindowExpand cs χ

def T192Gap : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs), LevBelt cs χ → LevBeltWrap cs χ → LevPart cs χ → PartnerGap cs χ

def T192Sign : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      EulerCompat cs χ → LevBelt cs χ → LevBeltWrap cs χ → FRFacts cs χ → WFFacts cs χ → ClusterFactor cs χ →
        LevOrth cs χ → LevPart cs χ → ClockSign cs χ

def T192Clock : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      EulerCompat cs χ → LevBelt cs χ → LevBeltWrap cs χ → FRFacts cs χ → WFFacts cs χ → ClusterFactor cs χ →
        LevOrth cs χ → LevPart cs χ → ClockLemma cs χ

def T193Det : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockSign cs χ → PartnerGap cs χ → WFFacts cs χ → LevOrth cs χ → LevPart cs χ → FlipDet χ

def T193Flip : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockSign cs χ → PartnerGap cs χ → WFFacts cs χ → LevOrth cs χ → LevPart cs χ → ClusterSpans χ → FlipSign χ

def T193Ord : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockLemma cs χ → FRFacts cs χ → FRMore cs χ → WFFacts cs χ → ClusterFactor cs χ → LevOrth cs χ →
        LevPart cs χ → OrdSign cs χ

def T194SCG : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      WFFacts cs χ → ClusterFactor cs χ → LevOrth cs χ → LevPart cs χ → ClusterSpans χ → LabelWindow cs χ →
        OrdSign cs χ → PartnerGap cs χ → GramLabel cs χ → SCG cs χ

def T195Mut : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      ClockSign cs χ → PartnerGap cs χ → WFFacts cs χ → ClusterFactor cs χ → LevOrth cs χ → LevPart cs χ →
        WindowExpand cs χ → ClusterSpans χ → MutRule cs χ

def T196Det : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
      SCG cs χ → OrdSign cs χ → MutRule cs χ → FlipDet χ → PartnerGap cs χ → WindowExpand cs χ → ClusterSpans χ →
        GoDet cs χ

def T196Sign : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, GoDet cs χ → ClusterSpans χ → GoSign cs χ

def T115OrG : Prop :=
  ∀ (h : ℕ) {n : ℕ} (E : Fin n → Fin n → ℤ) (G R : Matrix (Fin n) (Fin n) ℝ),
    GO G R → NondegCos h E G → SignType.sign (wt (sineClock h) E G).det = SignType.sign R.det

end Named

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem orG_of_goSign_nondeg (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hT115 : T115OrG)
    (hND : ∀ (h n : ℕ) (E : Fin n → Fin n → ℤ) (G : Matrix (Fin n) (Fin n) ℝ),
      U3PairAt cs χ h n E G → NondegCos h E G)
    (hGO : GoSign cs χ) : OrG cs χ := by
  classical
  intro a a' ha ha' hC hC' G hG
  let n := Fintype.card B
  let e : B ≃ Fin n := Fintype.equivFin B
  let E : Fin n → Fin n → ℤ := fun i j =>
    elapsed χ (levIdx χ (a' (e.symm j)) + 1) (a (e.symm i))
  let G' : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex e e G
  let A : Matrix B B ℝ := Matrix.of fun i j =>
    Real.sin (Real.pi * (elapsed χ (levIdx χ (a' j) + 1) (a i) : ℝ) / ((χ.order : ℝ) + 2)) * G i j
  have hp : U3PairAt cs χ χ.order n E G' := by
    refine ⟨rfl, e, a, a', G, ha, ha', hC, hC', hG, ?_, ?_⟩
    · intro i j; rfl
    · intro i j; rfl
  have hn := hND χ.order n E G' hp
  have hh := hT115 χ.order E G' G' (show GO G' G' from rfl) hn
  have hw : wt (sineClock χ.order) E G' = Matrix.reindex e e A := by
    ext i j
    rfl
  rw [hw] at hh
  change SignType.sign (Matrix.det (Matrix.reindex e e A)) =
    SignType.sign (Matrix.det (Matrix.reindex e e G)) at hh
  rw [Matrix.det_reindex_self, Matrix.det_reindex_self] at hh
  exact hh.trans (hGO a a' ha ha' hC hC' G hG)

theorem goSign_of_tasks (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hG2 : GramLabel cs χ)
    (hP : LevPart cs χ ∧ LevBelt cs χ ∧ LevBeltWrap cs χ ∧ ClusterSpans χ ∧ LabelWindow cs χ)
    (hT : FRFacts cs χ ∧ FRMore cs χ ∧ LevOrth cs χ ∧ ClusterFactor cs χ ∧ WFFacts cs χ ∧ WindowExpand cs χ)
    (t192g : T192Gap) (t192s : T192Sign) (t192c : T192Clock) (t193d : T193Det) (t193o : T193Ord) (t194 : T194SCG)
    (t195 : T195Mut) (t196d : T196Det) (t196s : T196Sign) : GoSign cs χ := by
  rcases hP with ⟨hLP, hBELT, hWRAP, hSP, hLW⟩
  rcases hT with ⟨hFR, hXV, hLO, hCF, hWF, hWE⟩
  have hPG := t192g B W M cs χ hBELT hWRAP hLP
  have hSG := t192s B W M cs hM χ hEC hBELT hWRAP hFR hWF hCF hLO hLP
  have hCL := t192c B W M cs hM χ hEC hBELT hWRAP hFR hWF hCF hLO hLP
  have hOS := t193o B W M cs hM χ hCL hFR hXV hWF hCF hLO hLP
  have hFD := t193d B W M cs hM χ hSG hPG hWF hLO hLP
  have hSCG := t194 B W M cs hM χ hWF hCF hLO hLP hSP hLW hOS hPG hG2
  have hMUT := t195 B W M cs hM χ hSG hPG hWF hCF hLO hLP hWE hSP
  have hGD := t196d B W M cs hM χ hSCG hOS hMUT hFD hPG hWE hSP
  exact t196s B W M cs hM χ hGD hSP

end Glue

theorem flipSignAll_of_tasks (hEC : EulerCompatAll) (hP : ProjAll) (hT : FRWFAll) (t192g : T192Gap)
    (t192s : T192Sign) (t193f : T193Flip) : FlipSignAll := by
  intro B W _ _ M _ _ cs hM χ
  rcases hP B W M cs hM χ with ⟨hLP, hBELT, hWRAP, hSP, hLW⟩
  rcases hT B W M cs hM χ with ⟨hFR, hXV, hLO, hCF, hWF, hWE⟩
  have hPG := t192g B W M cs χ hBELT hWRAP hLP
  have hSG := t192s B W M cs hM χ (hEC B W M cs hM χ) hBELT hWRAP hFR hWF hCF hLO hLP
  exact t193f B W M cs hM χ hSG hPG hWF hLO hLP hSP

end HXT197
