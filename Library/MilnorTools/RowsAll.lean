/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FermatFibBouquet
public import Library.MilnorTools.ThreadedCycles

@[expose] public section

/-!
# The parking complex and the Milnor fibre at the odd levels `m ≥ 3`, by the types

HAND PROOF. `OddAt cs χ m` says: there is a good form of degree `D = mh + 2`, and for each good form `Q` and each of the two signs there is an action of the group on `CPF^(m)(W)` in which `e^(2πi/D)` is the rotation or its inverse, such that the complex and `{Q = 1}` are equivariantly homotopy equivalent.
(1) `rows_all`: this holds for each named type and each odd `m ≥ 3`. For the types `A`, `B`, `D`, `I₂` and `H₃` it is `nocited_rows`. For `E₆`, `E₇`, `E₈`, `F₄` and `H₄` it is `bridge`, applied to the theorem of the type (`NoJac.full_E6` and so on), with the Coxeter matrix written in the numbering of that theorem (`to_mat`).
(2) `unitProof_JOINODD_all`: by the classification (`CLASSNC.unitProof_CLASSNC`) each finite irreducible Coxeter system is one of the named types after a new numbering of the nodes, and `odd_re` carries the statement along the numbering.

FIDELITY. This is a support file for the proof of Theorem 1.1 of the paper on parking complexes and Milnor fibres that goes by the types. It has the odd levels `m ≥ 3` only, so it is not the printed theorem. The library has another proof that does not use the classification.
-/

set_option autoImplicit false

noncomputable section

namespace OddJoin


set_option autoImplicit false

open F1 F16 N3REC HXP3T95HT

open MvPolynomial (eval pderiv rename)

open scoped TensorProduct

section Join2

open UCore F16

/-- Every finite irreducible type, every odd level at least three, with no cited theorem. -/
theorem rows_all (T : TypeName) (hT : T.Valid) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) : TypeOdd T m := by
  cases T with
  | A n => exact nocited_rows (.A n) hT (by simp) (by simp) (by simp) (by simp) (by simp) m hm ho
  | B n => exact nocited_rows (.B n) hT (by simp) (by simp) (by simp) (by simp) (by simp) m hm ho
  | D n => exact nocited_rows (.D n) hT (by simp) (by simp) (by simp) (by simp) (by simp) m hm ho
  | I2 k => exact nocited_rows (.I2 k) hT (by simp) (by simp) (by simp) (by simp) (by simp) m hm ho
  | H3 => exact nocited_rows (.H3) hT (by simp) (by simp) (by simp) (by simp) (by simp) m hm ho
  | E6 => exact to_mat (T := .E6) CoxeterMatrix.E₆ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TE6.irr NoJac.full_e6 hm ho
  | E7 => exact to_mat (T := .E7) CoxeterMatrix.E₇ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TE7.irr NoJac.full_e7 hm ho
  | E8 => exact to_mat (T := .E8) CoxeterMatrix.E₈ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TE8.irr NoJac.full_e8 hm ho
  | F4 => exact to_mat (T := .F4) CoxeterMatrix.F₄ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TF4.irr NoJac.full_f4 hm ho
  | H4 => exact to_mat (T := .H4) CoxeterMatrix.H₄ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TH4.irr NoJac.full_h4 hm ho

def UNIT_JOINODD_all : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), Odd m → 3 ≤ m → OddAt cs χ m

theorem unitProof_JOINODD_all : UNIT_JOINODD_all := by
  intro B W _ _ M _ _ cs hM χ m ho hm
  obtain ⟨T, e, hv, hE⟩ := CLASSNC.unitProof_CLASSNC B W M cs hM
  exact odd_re χ e m (rows_all T hv m hm ho _ hE W (cs.reindex e) (reindexCol χ e))

end Join2

end OddJoin

end
