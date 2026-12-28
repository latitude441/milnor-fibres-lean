/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.Integrable

/-!
# Section 3.1: the flat vectors give the solutions

PRINTED TEXT (Section 3.1): "For a flat vector $w$ let $f(x)=\ip x{w(x)}/\kappa$. Then $df=\ip w{dx}$, $f(e^tx)=e^{\kappa t}f(x)$ [...] Indeed $d\ip xw=\ip w{dx}+m\sum_b db\,\ip bw/2=(1+mh/2)\ip w{dx}$. We call $f$ a \emph{flat function of level $m$}."

HAND PROOF. Let `dw = Ω w` on the open set `U`, which has no mirror point, and `f = ⟨x, w⟩/κ`. By the displayed formula `df = ⟨w, dx⟩`. So the second derivative of `f` is `⟨Ω(ξ) w, η⟩ = m ∑_b b(ξ) b(η)/b ⟨b, w⟩/2 = m ∑_b (b(ξ) b(η)/b) ∂_b f/2`. This is the system of second order, and `df(x) = ⟨w, x⟩ = κ f(x)` is the equation of Euler. Conversely, let `f` solve the system of second order with the equation of Euler on `U`. As the form is not degenerate, there is one `w` with `df = ⟨w, dx⟩`; the system says `dw = Ω w`, and the equation of Euler says `f = ⟨x, w⟩/κ`.

FIDELITY. `IsFlatm cs m w U` says `dw = Ω w` on `U`; `IsSolm cs χ m f z` says that `f` solves near `z` the system of second order with the equation of Euler, which is the form of "flat function of level `m`" in the other Lean theorems (`Integrable.homogeneous`, `PLZ5.sol_one`). The roots have length `1` in Lean, so `bil` is half of `⟨ , ⟩`, on both sides of each equation, and `2/(mh+2) = 1/κ`.
`flat_iff`: on an open set `U` without mirror points a function `f` is such a solution at each point of `U` if and only if `f = ⟨x, w⟩/κ` on `U` for a flat vector `w` on `U`. `flat_solution`: for each flat vector `w` on `U`, `f = ⟨x, w⟩/κ` is a solution at each point of `U`, and `df = ⟨w, dx⟩`. With `Integrable.homogeneous` this gives the second equation of the text for each flat vector. Both follow from `BOUNDM.of_flat`, `BOUNDM.grad_ex` and `BOUNDM.to_flat` of the library. `W` is finite and irreducible, each `m`. No cited theorem.

Reader verdicts:
- `MilnorFibres.FlatVectors.flat_iff`: SAME, Section 3.1: definition of a flat function, f(x)=<x,w(x)>/kappa for a flat vector w: Right side is the printed definition for one-valued w on an open set without mirrors, up to replacing w by 2w; left side is the second-order system, which the paper does not print; all m>=0.
- `MilnorFibres.FlatVectors.flat_solution`: WEAKER, Section 3.1, equation (3.2): df=<w,dx> and f(e^t x)=e^{kappa t}f(x): df=<w,dx> matches; missing: the scaling law along the path e^{ut}x (only its derivative form Df(z)z=kappa f(z) is stated).
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FlatVectors
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open LOC6Z (bil)
open SOLM (IsSolm)
open BOUNDM (IsFlatm)
open CLSOL (NoMirror)
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **a flat vector gives a flat function** -/
theorem flat_solution (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : IsFlatm cs m w U) :
    ∀ z ∈ U, IsSolm cs χ m (fun x => 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M x (w x)) z ∧
      HasFDerivAt (fun x => 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M x (w x)) (bil M (w z)) z :=
  BOUNDM.of_flat cs χ m hM hU hN H fun _ _ => rfl

/-- **the flat functions are the solutions** -/
theorem flat_iff (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) (f : (B → ℂ) → ℂ) :
    (∀ z ∈ U, IsSolm cs χ m f z) ↔ ∃ w : (B → ℂ) → B → ℂ, IsFlatm cs m w U ∧ ∀ z ∈ U, f z = 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M z (w z) := by
  constructor
  · intro h
    obtain ⟨w, h5, h6⟩ := BOUNDM.grad_ex cs χ m hU h
    exact ⟨w, BOUNDM.to_flat cs χ m hU fun z hz => ⟨h z hz, h6 z hz⟩⟩
  · rintro ⟨w, h1, h2⟩ z hz
    exact (BOUNDM.of_flat cs χ m hM hU hN h1 h2 z hz).1
end MilnorFibres.FlatVectors
end
#print axioms MilnorFibres.FlatVectors.flat_solution
#print axioms MilnorFibres.FlatVectors.flat_iff
