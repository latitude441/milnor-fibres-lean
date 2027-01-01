/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.HopfGeTwo
import all MilnorFibres.ShortProofs.GoodForms
public import MilnorFibres.ShortProofs.LinkedFanAllLevels
public import MilnorFibres.ShortProofs.GoodForms

@[expose] public section

/-!
# Lemma 4.4, second sentence, for every level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Lemma 4.4: "If `Re P_0 > 0` on `K`, then `Re(P_0 + tQ) > 0` on `K` for all sufficiently small `t`." In that section `m ≥ 1`.

HAND PROOF. The cone `K` is stable under multiplication by positive real numbers: the map `Φ' = Ψ⁻¹` carries `r x` to a positive multiple of `Φ'(x)`, and `C_1` is a union of cones. The set `K ∪ {0}` is closed: it is the inverse image under a
continuous map of `C_1`, and `C_1` is the set where the second coordinates of the complete fan are `0`; these coordinates are continuous. So the points of `K` of norm `1` form a compact set. There `Re P_0` has a minimum `c > 0` and `|Q|` has a bound `b`.
For `|t| b < c` we get `Re(P_0 + tQ) > 0` at the points of norm `1`. Both forms are homogeneous of degree `D`, so this holds on all of `K`. The complete fan and the law of positive multiples hold for each `m ≥ 1` (`K1.FLATCHARTS`, `K1.EXTENDM`).
The command `port_level` takes the proof of `MilnorFibres.GoodForms.near_pos` (`m ≥ 2`), puts these facts for `m ≥ 1` in the place of those for `m ≥ 2`, and the kernel checks the new proof.

FIDELITY. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m ≥ 1`, `D = m · χ.order + 2`. `st` is the permutation of the simple roots given by `-w₀`. `Φ'` is any homeomorphism with the properties `IsHolForm` of the inverse of the period map,
and `SETCMP.KC cs χ st m Φ'` is the period cone `K`. `P` is any homogeneous polynomial of degree `D`; its `W`-invariance is not needed. `Q` is any good form of degree `D`. The conclusion: there is one `ε > 0` for all points of `K`, and `t` is complex.
What it does not say: that a map `Φ'` exists (this is the period theorem, `K1.Z3Per.per_ex` for `m ≥ 1`), and the first sentence of the lemma, which is `near_all`.
The import of `LinkedFanAllLevels` is for the names only: the command `port_level` uses the `LV1.*` theorems that the imported files have, so no name is made twice.
-/
set_option autoImplicit false
-- No time limit in this file: `port_level` rewrites long proof terms, and the kernel checks each result.
set_option maxHeartbeats 0
set_option maxRecDepth 100000
port_level MilnorFibres.GoodForms.near_pos

noncomputable section
namespace MilnorFibres.NearPosAllLevels
open F1 F16 FUSSPL CLCHART
open MvPolynomial (eval)

/-- **Lemma 4.4, second sentence, every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem near_pos_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
    {P Q : MvPolynomial B ℂ} (hP : P.IsHomogeneous (m * χ.order + 2)) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    ∃ ε > 0, ∀ t : ℂ, ‖t‖ < ε → ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z (P + MvPolynomial.C t * Q)).re :=
  LV1.MilnorFibres.GoodForms.near_pos hM χ hm hst hH hP hQ hpos
end MilnorFibres.NearPosAllLevels
end
