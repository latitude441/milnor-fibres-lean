/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# The subword property of the Bruhat order

HAND PROOF. `chainToSubword`: if `x ≤ y` by a chain of steps (`x = y t` with a reflection `t` and `ℓ(x) < ℓ(y)`), then each reduced word of `y` has a
subword with product `x`. Induction on the chain: the last step `z = y t` makes `t` a right inversion of `y`, so by the strong exchange condition `z`
is the product of the reduced word of `y` with one letter deleted; that word has a reduced subword with product `z`, and the induction applies to it.
`subwordProperty`: if some reduced word of `y` has a subword with product `x`, then each reduced word of `y` has one. The hypothesis `SubwordToChain`
turns the given subword into a chain, and `chainToSubword` applies to the other word. `bruhatTrans`: the order by subwords is transitive, because the
subword of a word of `z` with product `y` has a reduced subword with product `y`, and by the subword property that one has a subword with product `x`.

FIDELITY. This is a support file. It states no printed result of the paper. The fact is Theorem 2.2.2 of Björner and Brenti, *Combinatorics of Coxeter
Groups*. `subwordProperty` has the half `SubwordToChain`, and `bruhatTrans` has `SubwordProperty`, as an explicit hypothesis.
-/

namespace HXT106

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

end Bruhat

section BruhatLib

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (Bjorner-Brenti Def 2.1.1, one step of the Bruhat order): `x = y t` for a reflection `t` with
`ℓ(x) < ℓ(y)`. -/
def bruhatStep (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ t : W, cs.IsReflection t ∧ x = y * t ∧ cs.length x < cs.length y

/-- the Bruhat order as the reflexive-transitive closure of `bruhatStep` (Bjorner-Brenti's `u ≤ w`). -/
def bruhatT (cs : CoxeterSystem M W) : W → W → Prop :=
  Relation.ReflTransGen (bruhatStep cs)

def SubwordToChain (cs : CoxeterSystem M W) : Prop :=
  ∀ ws ws' : List B, cs.IsReduced ws → ws'.Sublist ws → bruhatT cs (cs.wordProd ws') (cs.wordProd ws)

def ChainToSubword (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatT cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

def SubwordProperty (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

def BruhatTrans (cs : CoxeterSystem M W) : Prop :=
  ∀ x y z : W, bruhatLE cs x y → bruhatLE cs y z → bruhatLE cs x z

end BruhatLib

section Lib2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem chainToSubword (cs : CoxeterSystem M W) : ChainToSubword cs := by
  intro x y h
  induction h with
  | refl =>
    intro ws hred he
    exact ⟨ws, List.Sublist.refl _, he⟩
  | @tail z y hxz hzy ih =>
    intro ws hred hws
    obtain ⟨t, ht, hzt, hlen⟩ := hzy
    have hinv : cs.IsRightInversion (cs.wordProd ws) t := by
      refine ⟨ht, ?_⟩
      rw [hws, ← hzt]
      exact hlen
    obtain ⟨j, hj, hdelete⟩ := F2.CoxParabolic.strongExchange_right cs hinv
    obtain ⟨u, hu, hured, hup⟩ := F2.CoxParabolic.exists_isReduced_sublist cs (ws.eraseIdx j)
    have huz : cs.wordProd u = z := by rw [hup, ← hdelete, hws, ← hzt]
    obtain ⟨v, hv, hvp⟩ := ih u hured huz
    exact ⟨v, hv.trans (hu.trans (List.eraseIdx_sublist ws j)), hvp⟩

/-- THE SUBWORD PROPERTY (BB Thm 2.2.2), from LIB-1.  Hand proof: `x ≤ y` gives a reduced word `ws₀` of `y` and
`ws₀' <+ ws₀` with `π ws₀' = x`; `hL1` gives `x ≤_T y`; `chainToSubword` then gives a sublist with product `x` in
every reduced word of `y`. -/
theorem subwordProperty (cs : CoxeterSystem M W) (hL1 : SubwordToChain cs) : SubwordProperty cs := by
  intro x y hxy ws hred hws
  obtain ⟨u, v, hured, hup, hv, hvp⟩ := hxy
  have hchain := hL1 u v hured hv
  rw [hup, hvp] at hchain
  exact chainToSubword cs x y hchain ws hred hws

theorem bruhatTrans (cs : CoxeterSystem M W) (hSP : SubwordProperty cs) : BruhatTrans cs := by
  intro x y z hxy hyz
  obtain ⟨ws, u, hred, hws, hu, hup⟩ := hyz
  obtain ⟨v, hv, hvred, hvp⟩ := F2.CoxParabolic.exists_isReduced_sublist cs u
  obtain ⟨a, ha, hap⟩ := hSP x y hxy v hvred (hvp.trans hup)
  exact ⟨ws, a, hred, hws, ha.trans (hv.trans hu), hap⟩

end Lib2

end HXT106
