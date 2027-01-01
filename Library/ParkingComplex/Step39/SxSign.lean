/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt

@[expose] public section

/-!
# The coordinates of `x_a` and of `c_w x_a`

HAND PROOF. A product of simple reflections of a set `S` of nodes changes only the coordinates in
`S`, because `s_i v - v` is a multiple of `α_i`. So `c_w` does not change the black coordinates and
`c_b` does not change the white coordinates.

From `x_a - c_b c_w x_a = a` it follows that `c_b(c_w x_a) = x_a - a` (`cb_cw_xv`). So a black
coordinate of `c_w x_a` is the coordinate of `x_a` (`cw_xv_black`), and a white coordinate `k` of
`c_w x_a` is `(x_a)_k - a_k` (`cw_xv_white`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F39

namespace SxSign

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

/-- (X3) A product of simple reflections over a finite set `S` of indices (any commutation proof) leaves
every coordinate outside `S` unchanged. -/
theorem coord_noncommProd (cs : CoxeterSystem M W) (S : Finset B)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) (k : B) (hk : k ∉ S) :
    ∀ v : B →₀ ℝ, (σ cs (S.noncommProd cs.simple comm) v) k = v k := by
  classical
  refine Finset.noncommProd_induction S cs.simple comm
    (fun g => ∀ v : B →₀ ℝ, (σ cs g v) k = v k) ?_ ?_ ?_
  · intro g h hg hh v
    have hg' : ∀ v : B →₀ ℝ, (σ cs g v) k = v k := hg
    have hh' : ∀ v : B →₀ ℝ, (σ cs h v) k = v k := hh
    show (σ cs (g * h) v) k = v k
    rw [F16.Glue.geometricRepresentation_mul_apply, hg', hh']
  · intro v
    show (σ cs 1 v) k = v k
    rw [F16.Glue.geometricRepresentation_one_apply]
  · intro j hj v
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    show (σ cs (cs.simple j) v) k = v k
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply]
    simp only [simpleRoot, Finsupp.single_apply, ite_eq_right hjk, smul_zero, sub_zero]

/-- (X3) for a colour class: `σ(χ.prod b)` leaves every coordinate of the other colour unchanged. -/
theorem coord_prod [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (k : B)
    (hk : χ.colour k ≠ b) (v : B →₀ ℝ) :
    (σ cs (χ.prod b) v) k = v k := by
  unfold Bicolouring.prod
  refine coord_noncommProd cs _ _ k ?_ v
  intro h
  exact hk (Finset.mem_filter.mp h).2

/-- (X2) A product of pairwise commuting simple reflections is an involution. -/
theorem noncommProd_mul_self (cs : CoxeterSystem M W) (S : Finset B)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    S.noncommProd cs.simple comm * S.noncommProd cs.simple comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib cs.simple cs.simple comm comm comm]
  refine Finset.noncommProd_induction S _ _ (fun g => g = 1) ?_ rfl ?_
  · intro g h hg hh
    have hg' : g = 1 := hg
    have hh' : h = 1 := hh
    show g * h = 1
    rw [hg', hh', one_mul]
  · intro j _
    show cs.simple j * cs.simple j = 1
    exact cs.simple_mul_simple_self j

/-- (X2) `c_b` and `c_w` are involutions: `χ.prod b * χ.prod b = 1`. -/
theorem prod_mul_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self cs _ _

theorem xv_spec [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    xv χ a - σ cs (χ.prod true * χ.prod false) (xv χ a) = a := by
  exact (F16.Opt.one_sub_cox_bijective cs χ).2 a

/-- (X1) uniqueness: every solution `x` of `x - σ(c) x = a` is `x_a` (`1 - σ(c)` is injective). -/
theorem xv_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a x : B →₀ ℝ}
    (hx : x - σ cs (χ.prod true * χ.prod false) x = a) : x = xv χ a := by
  apply (F16.Opt.one_sub_cox_bijective cs χ).1.injective
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  rw [hx, xv_spec]

/-- `σ(c_b) (σ(c_w) x_a) = x_a - a` (`c = c_b c_w`, (X1)). -/
theorem cb_cw_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ) :
    σ cs (χ.prod true) (σ cs (χ.prod false) (xv χ a)) = xv χ a - a := by
  rw [← F16.Glue.geometricRepresentation_mul_apply]
  calc σ cs (χ.prod true * χ.prod false) (xv χ a)
      = xv χ a - (xv χ a - σ cs (χ.prod true * χ.prod false) (xv χ a)) := by abel
    _ = xv χ a - a := by rw [xv_spec]

/-- On a black coordinate `σ(c_w)` does not move `x_a` ((X3), `b = false`). -/
theorem cw_xv_black [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (k : B) (hk : χ.colour k = true) : (σ cs (χ.prod false) (xv χ a)) k = xv χ a k := by
  exact coord_prod cs χ false k (by simp [hk]) (xv χ a)

/-- On a white coordinate `(σ(c_w) x_a)_k = (x_a)_k - a_k` ((X3) for `c_b` and `cb_cw_xv`). -/
theorem cw_xv_white [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a : B →₀ ℝ)
    (k : B) (hk : χ.colour k = false) : (σ cs (χ.prod false) (xv χ a)) k = xv χ a k - a k := by
  have h1 := coord_prod cs χ true k (by simp [hk]) (σ cs (χ.prod false) (xv χ a))
  rw [cb_cw_xv, Finsupp.sub_apply] at h1
  exact h1.symm

end Internal

end SxSign

end F39
