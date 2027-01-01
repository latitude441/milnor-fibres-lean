/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all MilnorFibres.ShortProofs.ConeSeparation
import all MilnorFibres.ShortProofs.TwoTerm
public import MilnorFibres.ShortProofs.RotationAllLevels
public import MilnorFibres.ShortProofs.TwoTerm

@[expose] public section

/-!
# Section 4.1: the cone `C_1` is stable under `μ_D`, and the two-term formula, for every level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Section 4.1, the text after (4.2): "Let $z\ne0$ be in the cone of a facet $A$ in $C_1$. For $0<\beta\le\pi/D$ we have $e^{\ii\beta}z=\frac{\sin(\pi/D-\beta)}{\sin(\pi/D)}\,z+\frac{\sin\beta}{\sin(\pi/D)}\,\zeta z$ with coefficients $\ge0$ and $>0$. So this point is in the cone for the pair $(A,A)$ and its second part is not $0$, and it is not in $C_1$. As $C_1$ is stable under $\mu_D$, (4.2) follows as before." In that section `m ≥ 1`.

HAND PROOF. Put `α = π/D`, `ζ = e^{iα}`; `0 < α ≤ π/2`.
1. The two terms. Both sides of `sin α e^{iβ} = sin(α - β) + sin β e^{iα}` have the real part `sin α cos β` and the imaginary part `sin α sin β`. For `0 ≤ β ≤ α` both coefficients are at least `0`, and the second is positive for `β > 0`. As `ζρ_1(v) = ρ_2(v)` and the pair `(A,A)` is linked, the first part of `e^{iβ}z` is `(sin(α - β)/sin α) z`. A point of `C_1` is equal to its first part; if `e^{iβ}z` were in `C_1`, then `(sin β/sin α) ζz = 0`, so `β = 0` or `z = 0`.
2. `C_1` is stable under `ζ²`. Let `rt` be the map that takes a point of the fan to its first part. As `ζ²ρ_1(v) = ζρ_2(v) = ρ_1(R v)` with the rotation `R` of the complex, for `z` in `C_1` the point `ζ²z` is in the cone of the facet `R A`, and `rt(ζ²z) = ζ²z`. So `ζ²z` is in `C_1`.
3. `μ_D` is the group of the powers of `ζ² = e^{2πi/D}`, so `C_1` is stable under each `u` with `u^D = 1`.
Steps 2 and 3 use the complete fan and its coordinates, which exist for each `m ≥ 1` (`K1.FLATCHARTS`). The command `port_level` takes the proof of `CONESEP.two_term` (`m ≥ 2`), puts the facts for `m ≥ 1` in the place of those for `m ≥ 2`, and the kernel checks the new proof.

FIDELITY. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m ≥ 1`, `D = m · χ.order + 2`. `st` is the map `i ↦ i*`, given by its defining property. `CONESEP.C1 cs χ st m` is `C_1` in the coordinates of `ℂ^B`, with its point `0`; `CONESEP.al χ m = π/D`; `CONESEP.fp χ st m x` is the first part of `x`.
`stable_all`: if `u^D = 1`, then `u x ∈ C_1` exactly if `x ∈ C_1`. This is the printed "`C_1` is stable under `μ_D`". The print means it as `u C_1 = C_1`; the two directions give this.
`two_term_all`: the conclusion of `CONESEP.two_term`, word for word, with `1 ≤ m` in the place of `2 ≤ m`.
What the file does not say: the relation (4.2) for `C_1` itself, which is `RotationAllLevels.separation_all`, and that the point is in the cone of the pair `(A,A)`, which is `RotationArcs.arc`. No cited theorem.
-/
set_option autoImplicit false
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level CONESEP.two_term

noncomputable section
namespace MilnorFibres.TwoTermAllLevels
open F1 F16 FUSSPL CLCHART VIII11M CONESEP
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **The two-term formula on `C_1`, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem two_term_all (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {x : B → ℂ} (hx : x ∈ C1 cs χ st m) :
    (∀ β : ℝ, 0 ≤ β → β ≤ al χ m → ∃ a b : ℝ, a = Real.sin (al χ m - β) / Real.sin (al χ m) ∧ b = Real.sin β / Real.sin (al χ m) ∧ 0 ≤ a ∧ 0 ≤ b ∧ (0 < β → 0 < b) ∧
      Complex.exp ((β : ℂ) * Complex.I) • x = (a : ℂ) • x + (b : ℂ) • Complex.exp ((al χ m : ℂ) * Complex.I) • x ∧
      fp χ st m (Complex.exp ((β : ℂ) * Complex.I) • x) = (a : ℂ) • x ∧
      (0 < β → x ≠ 0 → (b : ℂ) • Complex.exp ((al χ m : ℂ) * Complex.I) • x ≠ 0 ∧ Complex.exp ((β : ℂ) * Complex.I) • x ∉ C1 cs χ st m)) ∧
    ∀ u : ℂ, u ^ (m * χ.order + 2) = 1 → u • x ∈ C1 cs χ st m :=
  LV1.CONESEP.two_term hM χ hm hst hx

/-- **`C_1` is stable under `μ_D`, every `m ≥ 1`.** -/
theorem stable_all (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {u : ℂ} (hu : u ^ (m * χ.order + 2) = 1) (x : B → ℂ) : u • x ∈ C1 cs χ st m ↔ x ∈ C1 cs χ st m := by
  have h0 : u ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hu; exact zero_ne_one hu
  refine ⟨fun h => ?_, fun h => (two_term_all hM χ hm hst h).2 u hu⟩
  have h1 := (two_term_all hM χ hm hst h).2 u⁻¹ (by rw [inv_pow, hu, inv_one])
  rwa [smul_smul, inv_mul_cancel₀ h0, one_smul] at h1
end MilnorFibres.TwoTermAllLevels
end
