/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step41.Basic
public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue
public import Library.ParkingComplex.Step20.TauApi
public import Library.ParkingComplex.Step20.VecApi
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step20.L0Api
public import Library.ParkingComplex.Step20.PathApi
public import Library.ParkingComplex.Step20.OrbApi

@[expose] public section

/-!
# Class products, fundamental weights and `x_a`: the statements that this folder uses

HAND PROOF. The file repeats earlier statements for the definitions of this folder: `x_a = y`
exactly when `y - c y = a`; `c_e ω_i = ω_i - 2 α_i` for `i` of colour `e` and `c_e ω_i = ω_i` for
the other colour; `c_e α_t = -α_t` for `t` of colour `e`; `x_(c_b v) = -c_w x_v`; `x_(-α_i) = (1/2)
c_w ω_i` for `i` white and `x_(-α_k) = -(1/2) ω_k` for `k` black. The definition of `S` gives `S a =
c_b a` when `a` is not the negative of a white simple root.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F41

namespace Bridge

section Bic

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

def toF20 {cs : CoxeterSystem M W} (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

end Bic

section GlueLemmas

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) :=
  F20.Glue.geometricRepresentation_mul_apply cs w w' v

theorem simpleRoot_apply_self (i : B) : simpleRoot i i = 1 := F20.Glue.simpleRoot_apply_self i

end GlueLemmas

section CPFLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `x_a = y` iff `y - c y = a` (`1 - σ(c)` is injective). -/
theorem xv_eq_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a :=
  F20.Glue.xv_eq_iff cs (toF20 χ) a y

end CPFLemmas

section VecLemmas

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem prod_omega_same [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i - (2 : ℝ) • simpleRoot i :=
  F20.VecApi.prod_omega_same cs (toF20 χ) ω hω i e hi

/-- The class formula on a fundamental weight of the other colour: `σ(c_e) ω_i = ω_i`. -/
theorem prod_omega_other [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) (hi : χ.colour i ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) = ω i :=
  F20.VecApi.prod_omega_other cs (toF20 χ) ω hω i e hi

/-- `σ(c_e) α_t = -α_t` for `t` of colour `e`. -/
theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t :=
  F20.TauApi.TauInt.prod_simpleRoot_self cs (toF20 χ) ht

theorem simpleRoot_apply_of_ne {i j : B} (h : j ≠ i) : simpleRoot i j = 0 :=
  F20.TauApi.TauInt.simpleRoot_apply_of_ne h

theorem neg_simpleRoot_apply_self (i : B) : (-simpleRoot i) i = -1 :=
  F20.TauApi.TauInt.neg_simpleRoot_apply_self i

theorem neg_simpleRoot_inj {i j : B} (h : -simpleRoot i = -simpleRoot j) : i = j :=
  F20.TauApi.TauInt.neg_simpleRoot_inj h

theorem xv_cb [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : B →₀ ℝ) :
    xv χ (CoxeterSystem.geometricRepresentation cs (χ.prod true) v) =
      -CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ v) :=
  F20.VecApi.xv_cb cs (toF20 χ) v

theorem xv_negSimple_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B)
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) :=
  F20.VecApi.xv_negSimple_white cs (toF20 χ) ω hω i hi

/-- BASE-VEC, black node: `x_{-α_k} = -(1/2) ω_k`. -/
theorem xv_negSimple_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : B)
    (hk : χ.colour k = true) :
    xv χ (-simpleRoot k) = -((1 / 2 : ℝ) • ω k) :=
  F20.VecApi.xv_negSimple_black cs (toF20 χ) ω hω k hk

end VecLemmas

section F20Record

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem Sphi_of_not_negWhite [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (a : B →₀ ℝ) (h : ¬ ∃ i, χ.colour i = false ∧ a = -simpleRoot i) :
    Sphi χ a = CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
  have h' : ¬ ∃ i, (toF20 χ).colour i ≠ true ∧ a = -F20.simpleRoot i := by
    rintro ⟨i, hi, hai⟩
    exact h ⟨i, F20.TauApi.TauInt.b_eq_false hi, hai⟩
  exact ((F20.tau_eq cs (toF20 χ)).1 a).trans (F20.TauApi.TauInt.tauC_of_not (toF20 χ) h')

end F20Record

end Bridge

end F41
