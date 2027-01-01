/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShWinInj

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

namespace PLZ5

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC LINKM

open TUBE (Vx Over WallF WallC)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Stmt

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B)
  {r : ℕ} (P : Fin r → Set B) (s' : ∀ c, P c → P c) (κ : ∀ c, ℤ × P c → ℤ × B)

/-- (st1): a place `x` of the window, of another label than `a = (0, i)`, is compatible with `a` if and only if `c_0 d_x` is orthogonal to `ω_i` -/
def ST1 : Prop := ∀ x, IsPl χ x → 0 ≤ x.1 → x.1 ≤ Lp χ m - 1 → ¬ SL χ st m (0, i) x →
  (Cp χ st m (0, i) x ↔ ip M (TWM.fundW M i) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x)) = 0)

/-- (st2): `d'_{x'} = s_i d_x` -/
def DV : Prop := ∀ c x, IsPl (pchi χ (P c)) x → 0 ≤ x.1 → x.1 ≤ Lp (pchi χ (P c)) m - 1 →
  em (P c) (dv (pchi χ (P c)) x) = F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (dv χ (κ c x))

/-- (st2): the first and the last block, and `(0, i') ↦ (0, i')` -/
def BLK : Prop := ∀ c x, IsPl (pchi χ (P c)) x → (x.1 = 0 → κ c x = (0, x.2.1)) ∧ (x.1 = Lp (pchi χ (P c)) m - 1 → (κ c x).1 = Lp χ m - 1)

/-- (st3): the brackets of labels of different components are 0 -/
def BKX : Prop := ∀ c d x z, c ≠ d → IsPl (pchi χ (P c)) x → IsPl (pchi χ (P d)) z → 0 ≤ x.1 → x.1 ≤ Lp (pchi χ (P c)) m - 1 → 0 ≤ z.1 → z.1 ≤ Lp (pchi χ (P d)) m - 1 → bk χ (κ c x) (κ d z) = 0

/-- (st4) for clusters: next complement to next complement, the same coefficients, and 0 at the other components -/
def NEXT : Prop := ∀ C' : ∀ c, Set (ℤ × P c), (∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) → ∀ c D b₁ b₂ c₀, WallC (pchi χ (P c)) (s' c) m (C' c) D b₁ b₂ c₀ →
  ∃ c₂, WallC χ st m (CStar χ st m i κ C') (CStar χ st m i κ (Function.update C' c D)) (κ c b₁) (κ c b₂) c₂ ∧
    (∀ x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, c₂ (κ c x) = c₀ x) ∧ ∀ d, d ≠ c → ∀ x ∈ C' d, c₂ (κ d x) = 0

end Stmt

end PLZ5
