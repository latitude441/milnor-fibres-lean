/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Final
public import Library.MilnorTools.SphereNotContr
public import Library.MilnorTools.MilnorOrlikProved
import all Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# The bouquet theorem of Milnor in at least three variables

`bouquet_ge`: let `g` be weighted homogeneous, with positive weights, in `n ≥ 3` complex variables, and let 0 be its only critical point. Then `{g = 1}` is homotopy equivalent to the wedge of `milnorNumber g`
spheres of dimension `n - 1`. This is the statement `CRGFIB.MilnorBouquet` for `n ≥ 3`. `PlaneBouquet` is its case `n = 2`, which the modules in `Library/PlaneBouquet/` prove, and `milnorBouquet_of_plane` puts the two together.

HAND PROOF of `bouquet_ge` (`d = n - 1`).
1. Put `F(z) = Re g(z) + max(R(z) - 1, 0)^2`, where `R` is a sum of even powers of the `|z_i|` and has a positive weighted degree. `F` is of class C^1, its sublevels are compact, and for a small `ε > 0` its only
   critical point in `{|F| ≤ 2ε}` is 0. By the weighted scaling, `{F ≤ ε}` is contractible and `{F ≤ -ε}` is homotopy equivalent to `{g = 1}` (modules Descent, Level).
2. By Sard's theorem there is a small `u` such that the Hessian of `g` is nondegenerate at each solution of `∇g = u`. All these solutions are near 0. Subtract `χ Re ∑ u_i z_i` from `F`, with a cutoff `χ`, and change
   the function near each solution to `constant + |x|^2 - |y|^2`, `x, y ∈ ℝ^n`, with different constants. The new function `f` has the same sublevels for `±ε`, and its critical points in the band are the solutions
   (modules Local, Taylor, Multi, Exist).
3. The number of the solutions is `dim ℂ[z]/(∂_i g - u_i)`, because the Hessians are nondegenerate (module Points). This is `dim ℂ[z]/(∂_i g) = milnorNumber g`, because the `∂_i g` are a weighted homogeneous regular
   sequence (module Count).
4. Go down through the critical values. At a critical point `p` with the value `c`, a change of `f` near `p` shows that `{f < c + 2e}` is homotopy equivalent to `{f < c - e} ∪ V`, with `V` contractible and
   `{f < c - e} ∩ V` homotopy equivalent to the sphere of dimension `n - 1 ≥ 2`. By van Kampen `{f < c - e}` is simply connected; by excision its homology has one class more in degree `n - 1`, and it stays free and 0 in
   the other positive degrees (modules Step, Model, Handle).
5. So `P = {F ≤ -ε}` is simply connected with the homology of `milnorNumber g` spheres. `P` is compact, and a neighbourhood of `P` is deformed into `P`; so `P` is a homotopy retract of a finite simplicial complex (modules
   Nerve, Assemble). A map from the wedge to `P` that is an isomorphism on homology is then a homotopy equivalence (module Recog).
6. `MILROT.wdg4` compares the two models of the wedge.

FIDELITY. `Fib g` is the subspace `{x // eval x g = 1}` of `Fin n → ℂ` with the product topology, `SphereWedge k μ` the wedge of `μ` spheres of dimension `k`, and `grad g x` the vector of the partial derivatives of `g` at
`x`; the hypothesis says that 0 is a critical point and the only one. This excludes a weight equal to the degree of `g`: then `g` has a linear term and no critical point.
-/

noncomputable section
open MvPolynomial Module Matrix Topology CRGFIB
open PaperIV (SphereWedge HomotopyEquivalent)
open NCL.Dat (grad hom_eval)

namespace WLevel

/-- the statement of `MilnorBouquet` for polynomials in two variables -/
def PlaneBouquet : Prop :=
  ∀ (N : ℕ) (w : Fin 2 → ℕ) (g : MvPolynomial (Fin 2) ℂ), (∀ i, 0 < w i) → IsWeightedHomogeneous w g N →
    (∀ x, grad g x = 0 ↔ x = 0) → HomotopyEquivalent (Fib g) (SphereWedge 1 (milnorNumber g))

/-- the statement of `MilnorBouquet` in at least three variables -/
theorem bouquet_ge {m N : ℕ} {w : Fin m → ℕ} {g : MvPolynomial (Fin m) ℂ} (hm : 3 ≤ m) (hw : ∀ i, 0 < w i) (hg : IsWeightedHomogeneous w g N)
    (hc : ∀ x, grad g x = 0 ↔ x = 0) : HomotopyEquivalent (Fib g) (SphereWedge (m - 1) (milnorNumber g)) := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hc' : ∀ x : Fin (d + 1) → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0 := fun x => ⟨fun h => (hc x).1 (funext h), fun h i => congrFun ((hc x).2 h) i⟩
  have hl := MilnorOrlikCount.weight_lt hw hg hc'
  obtain ⟨a⟩ := level_dt (⟨w, N, g, hw, hl, by have := hl 0; have := hw 0; omega, hg, hc'⟩ : Dt (d + 1)) (by omega)
  obtain ⟨b⟩ := MILROT.wdg4 (d + 1 - 1) (milnorNumber g)
  exact he_iff.2 ⟨a.trans b.symm⟩

theorem bouquet_of {m N : ℕ} {w : Fin m → ℕ} {g : MvPolynomial (Fin m) ℂ} (hP : m = 2 → PlaneBouquet) (hm : 2 ≤ m) (hw : ∀ i, 0 < w i) (hg : IsWeightedHomogeneous w g N)
    (hc : ∀ x, grad g x = 0 ↔ x = 0) : HomotopyEquivalent (Fib g) (SphereWedge (m - 1) (milnorNumber g)) := by
  rcases Nat.eq_or_lt_of_le hm with h | h
  · obtain rfl := h
    exact hP rfl N w g hw hg hc
  · exact bouquet_ge h hw hg hc

theorem milnorBouquet_of_plane (hP : PlaneBouquet) : MilnorBouquet := fun _ _ _ _ hm hw hg hc => bouquet_of (fun _ => hP) hm hw hg hc

end WLevel
end
end
