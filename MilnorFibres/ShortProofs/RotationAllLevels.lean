/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.ConeClosed
import all Library.MilnorTools.HopfGeTwo
import all MilnorFibres.ShortProofs.ConeSeparation
public import Library.MilnorTools.HopfGeTwo
public import MilnorFibres.ShortProofs.ConeSeparation
public import MilnorFibres.ShortProofs.NearPosAllLevels

@[expose] public section

/-!
# The relations (4.1) and (4.2), and the same relation for `C_1`, for every level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Section 4.1: `Ψ(cos t z + sin t ζz) = e^(it/κ) Ψ(z)` for `z ∈ C_1`, `0 ≤ t ≤ π/2` (4.1); if `x` and `ux` are in `K` and `|u| = 1`, then `u^D = 1` (4.2); and (4.2) for the cone `C_1` without `0` in the place of `K`.

HAND PROOF. (4.1): let `z = Σ λ_a ρ_1(a)`, `a ∈ A`, and `y = Ψ(z)`. For each facet `A` the pair `(A,A)` is linked, so `cos t z + sin t ζz` stays in the cone `τ(A,A)`, where the flat coordinates are linear, with the values `e^(it) λ_a`. The flat functions are homogeneous of degree `κ`, so along `e^(it/κ) y` they have the same values. The set of the `t` where
the two paths agree is closed, and it is open to the right by the local coordinates; so it is the whole interval. This is for regular `y`; the regular points are dense in `K`, and both sides are continuous.
(4.2): let `u = e^(iβ)`. `K` is stable under `μ_D`, so we may take `0 ≤ β ≤ π/D`. By (4.1) with `t = κβ ≤ π/2` the point `Ψ⁻¹(ux)` is `cos t z + sin t ζz` with `z = Ψ⁻¹(x) ≠ 0`. If it is in `C_1`, its second part `sin t ζz` is `0`, so `β = 0`.
`C_1`: for `0 ≤ β ≤ π/D` the first part of `e^(iβ) x` is `(sin(π/D - β)/sin(π/D)) x`. If `e^(iβ) x` is in `C_1`, it is equal to its first part, so it is a real multiple of `x`, and `β = 0`. As `C_1` is stable under `μ_D`, the relation follows for each `u`.
The complete fan and its coordinates exist for each `m ≥ 1` (`K1.FLATCHARTS`, `K1.EXTENDM`). The command `port_level` puts them in the place of those for `m ≥ 2` in the proofs of `MILROT.arc`, `MILROT.circ`, `CONESEP.separation` and `CONESEP.fp_rot`, and the kernel checks each new proof.

FIDELITY. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m ≥ 1`, `D = m · χ.order + 2`, `κ = EXTENDM.ka χ m = D/2`. `Φ'` is any homeomorphism with the properties `IsHolForm` of `Ψ⁻¹`; `SETCMP.KC` is the period cone `K` (without `0`), `CONESEP.C1` is `C_1` in the coordinates of `ℂ^B` (with `0`), `ze χ m` is the multiplication by `ζ`.
`arc_all` is (4.1) with `Ψ⁻¹` on the left: `Ψ⁻¹(e^(it/κ) x) = cos t Ψ⁻¹(x) + sin t ζ Ψ⁻¹(x)` for `x ∈ K`; for the point `0` the printed relation is `Ψ(0) = 0`. `circ_all` is (4.2). `separation_all` is the relation for `C_1` with `x ≠ 0`; it has no map `Ψ`. `first_part_all` is the formula for the first part.
What the file does not say: that a map `Φ'` exists (the period theorem). The two-term formula with the signs of its coefficients, for every `m ≥ 1`, is `RotationArcs.arc`.
The import of `NearPosAllLevels` is for the names only: the command `port_level` uses the `LV1.*` theorems that the imported files have, so no name is made twice.
-/
set_option autoImplicit false
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MILROT.arc MILROT.circ CONESEP.separation CONESEP.fp_rot

noncomputable section
namespace MilnorFibres.RotationAllLevels
open F1 F16 FUSSPL CLCHART VIII11M
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **(4.1), every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem arc_all (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
    {x : B → ℂ} (hx : x ∈ SETCMP.KC cs χ st m Φ') {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
    (MILROT.kap cs).symm (MILROT.Ps Φ' (Complex.exp (((t / EXTENDM.ka χ m : ℝ) : ℂ) * Complex.I) • x)) =
      Real.cos t • (MILROT.kap cs).symm (MILROT.Ps Φ' x) + Real.sin t • ze χ m ((MILROT.kap cs).symm (MILROT.Ps Φ' x)) :=
  LV1.MILROT.arc hM χ hm hst hH hx ht

/-- **(4.2), every `m ≥ 1`.** -/
theorem circ_all (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
    {x : B → ℂ} (hx : x ∈ SETCMP.KC cs χ st m Φ') {u : ℂ} (hu : ‖u‖ = 1) (h : u • x ∈ SETCMP.KC cs χ st m Φ') : u ^ (m * χ.order + 2) = 1 :=
  LV1.MILROT.circ hM χ hm hst hH hx hu h

/-- **(4.2) for the cone `C_1` without `0`, every `m ≥ 1`.** -/
theorem separation_all (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) (hx0 : x ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) (h : u • x ∈ CONESEP.C1 cs χ st m) : u ^ (m * χ.order + 2) = 1 :=
  LV1.CONESEP.separation hM χ hm hst hx hx0 hu h

/-- **the first part of `e^(iβ) x` for `x ∈ C_1`, every `m ≥ 1`.** -/
theorem first_part_all (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ CONESEP.al χ m) :
    CONESEP.fp χ st m (Complex.exp ((β : ℂ) * Complex.I) • x) = ((Real.sin (CONESEP.al χ m - β) / Real.sin (CONESEP.al χ m) : ℝ) : ℂ) • x :=
  LV1.CONESEP.fp_rot hM χ hm hst hx h0 h1
end MilnorFibres.RotationAllLevels
end
