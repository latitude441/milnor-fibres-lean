/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.IsSolCongr
public import Library.MilnorTools.RhoSimple
public import Library.MilnorTools.NonnegOfRay

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace HOLM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def FlatCo (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x : B → ℤ × B) (z : VC cs) (w : B → ℂ) : Prop :=
  ∃ (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x' : B → ℤ × B) (G : ℤ × B → ℤ × B → ℝ) (lam mu : B → ℝ),
    VIII11M.Fct χ st m D y' f' A' ∧ VIII11M.Linked χ st m A A' ∧ VIII11M.Enu χ st m D x' ∧ VIII11M.IsG χ m C D G ∧ (∀ i, 0 ≤ lam i) ∧ (∀ j, 0 ≤ mu j) ∧
    (toVC cs).symm z = ∑ i, lam i • VIII11M.rf χ st m x x' y y' (Sum.inl i) + ∑ j, mu j • VIII11M.rf χ st m x x' y y' (Sum.inr j) ∧
    w = cx lam ((VIII11M.Gm χ st m G x x').mulVec mu)

/-- The homeomorphism `Φ : V_ℂ → V_ℂ` (from the complex space with the system to the space with the fan `Fan_m`) is a PERIOD MAP of level `m`: near each regular point `e`, for each facet `A` with `Φ(e) ∈ St(A)`, there is a map `G` of `z`, holomorphic with an invertible derivative at `e`,
that gives the flat coordinates of `Φ(e')` at `A` for all `e'` near `e` with `Φ(e') ∈ St(A)`, and the elements of `Sol_m(W)` near `e` are exactly the linear combinations of the coordinates of `G`. -/
def IsPerm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ : VC cs ≃ₜ VC cs) : Prop :=
  ∀ (e : VC cs), e ∈ Reg cs → ∀ C y f A x, VIII11M.Fct χ st m C y f A → VIII11M.Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x (Φ e) w) →
    ∃ G : (B → ℂ) → B → ℂ, (∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x (Φ e') w → w = G (vc cs e')) ∧ (∀ i, IsSolm cs χ m (fun z => G z i) (vc cs e)) ∧ (fderiv ℂ G (vc cs e)).IsInvertible ∧
      ∀ f, IsSolm cs χ m f (vc cs e) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e), f z = ∑ i, c i * G z i

/-- **The period theorem at the level `m`** for `W` with the colouring `χ`: a period map `Φ` with `Φ(0) = 0` that commutes with `W`, with the complex conjugation and with the multiplication by `ζ = e^(πi/(mh+2))`, and carries the open chamber to itself. -/
def HolFormm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∃ Φ : VC cs ≃ₜ VC cs, Φ (toVC cs 0) = toVC cs 0 ∧ (∀ (g : W) e, Φ (g • e) = g • Φ e) ∧ (∀ e, Φ (cj cs e) = cj cs (Φ e)) ∧
    (∀ e, Φ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Φ e)) ∧
    (∀ e : VC cs, (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ ((Φ e).2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs (Φ e))).re)) ∧
    IsPerm cs χ st m Φ

end Def

end HOLM
