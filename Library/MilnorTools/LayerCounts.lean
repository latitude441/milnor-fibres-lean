/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.RootFixedOfCommute

@[expose] public section

namespace P2PS

open Classical in
def UNIT_P2PS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      ProperParabolicSum

end P2PS

namespace P2T1A

def UNIT_P2T1A : Prop := P2PS.UNIT_P2PS → P2T1.THM1

end P2T1A
