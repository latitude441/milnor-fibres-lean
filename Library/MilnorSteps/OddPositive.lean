/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HasHeightOfA
public import Library.MilnorTools.FoldingB
public import Library.MilnorTools.TypeDThree

@[expose] public section

/-!
# Positive forms for odd `m`: all the types in one statement

HAND PROOF. The statement `UNIT_ODDPOS` collects, for each odd `m`, the property `POSODDS` for the Gram matrices of the types `A_n`, `B_n`, `D_n`, `H₃` and `I₂`. The proof goes by the types and only puts the parts together: `ANPOS.unitProof_ANPOS` gives `A_n` and the dihedral types; `L101LB.levelone_B` gives `B_n` for `n ≥ 3`;
the matrices of `B_2` and of the dihedral type with parameter 2 are equal entry by entry (`B2_I2`), so `B_2` is a dihedral case; `DNPOS.dnpos` gives `D_n` for `n ≥ 4`, and `DNPOS.posoddS_H3` gives `H₃`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1M

open THMRED

theorem B2_I2 : CoxeterMatrix.B 2 = CoxeterMatrix.I 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CoxeterMatrix.B, CoxeterMatrix.I]

def UNIT_ODDPOS.{v} : Prop := ∀ m : ℕ, Odd m →
  (∀ n : ℕ, 1 ≤ n → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.A n)) m) ∧
  (∀ n : ℕ, 2 ≤ n → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.B n)) m) ∧
  (∀ n : ℕ, 4 ≤ n → REDS.POSODDS.{v} (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) m) ∧
  REDS.POSODDS.{v} (gramOf CoxeterMatrix.H₃) m ∧
  ∀ s : ℕ, 1 ≤ s → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.I s)) m

theorem oddpos.{v} : UNIT_ODDPOS.{v} := by
  intro m hm
  refine ⟨fun n hn => ANPOS.unitProof_ANPOS.1 n hn m hm, fun n hn => ?_, fun n hn => ?_, DNPOS.posoddS_H3 m hm, fun s hs => ANPOS.unitProof_ANPOS.2 s hs m hm⟩
  · rcases Nat.lt_or_ge n 3 with h | h
    · obtain rfl : n = 2 := by omega
      rw [B2_I2]; exact ANPOS.unitProof_ANPOS.2 2 (by norm_num) m hm
    · exact L101LB.levelone_B n h m hm
  · haveI : Fact (4 ≤ n) := ⟨hn⟩
    exact DNPOS.dnpos n m hm

end PLZ1M
