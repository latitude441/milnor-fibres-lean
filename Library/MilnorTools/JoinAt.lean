/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GCSimple
public import Library.MilnorTools.GramLink
public import Library.MilnorTools.FoldingB

@[expose] public section


set_option autoImplicit false

noncomputable section

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MvPolynomial (eval pderiv)

/-- the conclusion of the join for one Coxeter system, one two-colouring and one level: a good form exists; for each good form and both signs of the rotation the complex `CPF^(m)(W)` is `G`-equivalent to the level `Q = 1`; the explicit map -/
def MILJOIN.JoinAt {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  (∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
  (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
    ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev) ∧
  ∀ (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) (st : B → B) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)),
    ∃ (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ'), (SETCMP.KC cs χ st m Φ').Nonempty ∧
      ∃ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
        ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph

end
