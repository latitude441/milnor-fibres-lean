/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Koszul.Deformation

@[expose] public section

/-!
# An invariant whose Hessian is given by the reflections has singular partial derivatives

HAND PROOF. Let `p` be an invariant polynomial with `Hess p · u = c ∑_s a_s(u)/a_s(x) · a_s(∇p) a_s` at the points off the mirrors, for all `u`. The gradient of an invariant is equivariant: at `s x` it is the reflection of its value at `x` (`grad_apply`, `refl_c`). So the difference quotient `(∂_v p(x) - ∂_v p(s x))/a_s(x)` in the Dunkl operator is `a_s(v) a_s(∇p)/a_s(x)`,
up to the normalisation of the roots. The sum over `s`, multiplied by `c`, is therefore the derivative of `∂_v p` in the direction `u`, and the Dunkl operator with the parameter `c` is `0` on each partial derivative of `p` (`singular_of_dunkl`). This is the converse of the statement `dunkl` of the library.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace N3LAST

namespace FEX

open MvPolynomial FCKOSZ

section

variable {G : Type} [Group G] [Fintype G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ}

/-- `u ⋆ v` at the point `x`: `∑_s (a_s·u)(a_s·v)/(a_s·x) a_s`. -/
noncomputable def sprod (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (x u v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => ∑ s ∈ refs ρ, cdot (rt ρ s) u * cdot (rt ρ s) v / cdot (rt ρ s) x * (rt ρ s i : ℂ)

/-- The converse of `N3LAST.dunkl`. -/
theorem singular_of_dunkl (h : Orth ρ) {p : Po n} (hp : InvPoly ρ p) {c : ℂ}
    (hd : ∀ x u : Fin n → ℂ, (∀ s ∈ refs ρ, cdot (rt ρ s) x ≠ 0) → ∀ i : Fin n,
      ∑ j, u j * eval x (pderiv j (grad p i)) =
        c * ∑ s ∈ refs ρ, cdot (rt ρ s) u / cdot (rt ρ s) x * (cdot (rt ρ s) (fun k => eval x (grad p k)) * (rt ρ s i : ℂ))) :
    ∀ i, Singular ρ c (pderiv i p) := by
  intro i x u hx
  have h1 := hd x u hx i
  rw [show grad p i = pderiv i p from rfl] at h1
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun s hs' => ?_
  congr 1
  rw [show pderiv i p = grad p i from rfl, grad_apply h hp, refl_c hs', sub_sub_cancel]

end

end FEX

end N3LAST
