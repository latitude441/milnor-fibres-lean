/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.DualExtCobOnFace
import all Library.MilnorTools.IncidenceInOrder
public import Mathlib
public import Library.MilnorTools.ActVertexInjective
public import Library.MilnorTools.ExtendPartnerOfFolds
public import Library.MilnorTools.DualExtCobOnFace
public import Library.MilnorBase.RootSystem.FormB
public import Library.MilnorTools.EqZeroOfNegEq
public import Library.MilnorTools.ProdOtherColourFundW
public import Library.MilnorTools.IncidenceInOrder

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The link cycles of the cluster parking complex: the pairing of top chains, and the basis of cycles in rank two

HAND PROOF. A facet of `X` is a pair `(C, w)`, `C` a cluster and `w ∈ W`. The link cycle `LK(D, z)` is the signed sum of the facets `(C, w)` that are joined to `(D, z)`; there is one over each cluster, `w = z ρ⁻¹` with the partner element `ρ` of `C` and `D`. The map `Phi` sends a top cochain `φ` to `∑ ± φ(D, z) LK(D, z)`.
(1) Dihedral part, on the data `Data`: the clusters are the columns `x` in `ℤ/(m+2)`, and a cycle is a function `f(x, w)` with the vertex condition `Cyc`. By the sign rule `type_lk`, an edge of `LK(y, z)` in the column `x` has one type for `x = y + 1` and the other type for `x ≠ y + 1`. `const_of_support`: a cycle that is zero on the edges of type `+1` is constant on the edges of type `-1`; go from column to column, and once around by the rotation. `eliminate`: so, after subtraction of link cycles of one type, a cycle is `κ` times the sum of all edges of type `-1`. `type_sum_eq` writes this sum with link cycles of the same type and `LK(0, 1)`.
(2) `basis_exists`, `basis_unique`: the link cycles of `InB` are a basis. Uniqueness: read the coefficients on the edges of type `+1`, and compare the two values `-a` and `-a (m+1)` of their sum.
(3) `section_eq_link`: a path with one edge over each column is a link cycle. By (1) the number of its edges of type `+1` is `1 - κ m`, so it is `1` or `m + 1`; thus one edge has a type different from all the others, and this gives `y`. The path and the link cycle agree there, have the same types, and so agree step by step.
(4) `invSign_comp`, `invSign_erase`: the inversion sign of a map on a finite ordered set is multiplicative and fits the boundary signs; it is the sign of a permutation.
(5) `cob_at_ridge`, `phi_cob`: `Phi` is zero on coboundaries. A ridge lies in two clusters `D, D'` and in the sheets `z, z t`, `t` its reflection; the four link cycles cancel, since `LK(D, z) + LK(D, zt) = LK(D', z) + LK(D', zt)` (`lk_ridge_pair`) and the orientation numbers of `D` and `D'` at the ridge are opposite.
(6) `phi_act`, `phi_reflect`, `phi_act_reflect`: `Phi` commutes with `W`, and it takes the reflection `SR` to `S` up to the sign `(-1)^n`. The relation "joined" has this symmetry (`joined_reflect_iff`), and an oriented cluster has a constant determinant sign (`orientation_connected`), so the reflections change the orientation by a constant.
(7) `P6DIHLINK.thmA_of_span`: if the link cycles span the top cycles, then `Phi` maps onto the cycles, and its kernel is exactly the coboundaries, by (5), the exactness of the chain complex below the top (shellability) and the duality lemma `dual_link_kernel`.
(8) For `W = I₂(m)`, `exists_frame`, `partner_nat`, `wall`, `sgn` and `data` give the data of (1); the partner elements and signs are found by cases on the columns. `joined_iff`, `cyc_of_bd` translate facets and boundary. `basis_expr`, `card_basis`, `rank_cycles`: the basis has `(m+1)²` elements, and this is the rank of the cycles.

FIDELITY. This is a support file. It states no printed result; `DIHGEN` is the statement of the rank two case that other files use.
-/

namespace HXP6THAWAux
end HXP6THAWAux

namespace P6DIHGEN
end P6DIHGEN

namespace P6L43B
end P6L43B

namespace P6V
end P6V

namespace P6DIHGEN

open F1 F16 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder

section Defs

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A section of `p : X → G`, given by the group element `q C` of its facet over each cluster `C`: the facets `(C, q C)` over
clusters with a common label `a` have the same vertex over `a`.  In rank two this is a closed edge path of `X` with one edge
over each cluster. -/
def IsSection (χ : Bicolouring cs) (q : Finset (B →₀ ℝ) → W) : Prop :=
  ∀ C ∈ clusters χ, ∀ C' ∈ clusters χ, ∀ a ∈ C, a ∈ C' → vtx χ (q C) a = vtx χ (q C') a

/-- The chain of a section, traversed in the direction of the orientation `o` of the clusters: `∑_C o(C) o[C, q C]`. -/
noncomputable def pathChain (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (q : Finset (B →₀ ℝ) → W)
    (s : Finset (CPFVtx B)) : ℤ :=
  ∑ C ∈ clusters χ, if cfacet χ C (q C) = s then o C * osign χ C (q C) else 0

/-- The cluster of the negative simple roots (`B = {L_{m+1}, L_0}` in the text). -/
noncomputable def negCluster (B : Type) [Fintype B] : Finset (B →₀ ℝ) := Finset.univ.image fun i => -simpleRoot i

/-- The cluster of the labels of columns `0` and `1` (`C_0 = {L_0, L_1}` in the text). -/
noncomputable def firstCluster (χ : Bicolouring cs) : Finset (B →₀ ℝ) :=
  Finset.univ.image fun i => if χ.colour i = true then simpleRoot i else -simpleRoot i

/-- The index set of the basis: `(B, z)` with `z` a rotation (even length), `(C_i, z)` with `z` a reflection (odd length),
and `(C_0, 1)`. -/
def InBasis (χ : Bicolouring cs) (p : Finset (B →₀ ℝ) × W) : Prop :=
  p.1 ∈ clusters χ ∧
    ((p.1 = negCluster B ∧ Even (cs.length p.2)) ∨ (p.1 ≠ negCluster B ∧ Odd (cs.length p.2)) ∨
      (p.1 = firstCluster χ ∧ p.2 = 1))

end Defs

/-- Generation in rank two, the partner elements, and the basis of link cycles, for `W = I_2(m)`, `m ≥ 3`, both colourings. -/
def DIHGEN : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs),
    letI : Fintype W := Fintype.ofFinite W
    (Nat.card W = 2 * m ∧ (clusters χ).card = m + 2 ∧ (faces (cpf cs χ) 1).card = 2 * m * (m + 2)) ∧
    (∀ C ∈ clusters χ, ∀ D ∈ clusters χ, ∃ ρ : W, Partner χ C D ρ ∧
      (ρ = 1 ∨ ρ = χ.prod false * χ.prod true ∨ (∃ i, ρ = cs.simple i) ∨
        (cs.IsReflection ρ ∧ ∃ a ∈ aPos cs, CoxeterSystem.geometricRepresentation cs ρ (lpt χ a) = lpt χ a))) ∧
    (∀ D ∈ clusters χ, ∀ z : W, ∃ q, IsSection χ q ∧ ∀ C ∈ clusters χ, joinedAt χ C (q C) D z) ∧
    (∀ q, IsSection χ q → ∃! p : Finset (Fin 2 →₀ ℝ) × W, p.1 ∈ clusters χ ∧
      ∀ C ∈ clusters χ, joinedAt χ C (q C) p.1 p.2) ∧
    (∃ o : Finset (Fin 2 →₀ ℝ) → ℤ, IsTopCycle χ o ∧ ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) ∧
    {p | InBasis χ p}.ncard = (m + 1) ^ 2 ∧
    ∀ o : Finset (Fin 2 →₀ ℝ) → ℤ, IsTopCycle χ o → (∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) →
      (∀ D ∈ clusters χ, ∀ (z : W) q, (∀ C ∈ clusters χ, joinedAt χ C (q C) D z) → ∀ s, LKc χ o D z s = pathChain χ o q s) ∧
      (∀ D ∈ clusters χ, ∀ z : W, bd (cpf cs χ) 1 0 (fun s => LKc χ o D z s.1) = 0) ∧
      (∀ c : Finset (CPFVtx (Fin 2)) → ℤ, bd (cpf cs χ) 1 0 (fun s => c s.1) = 0 →
        ∃ k : Finset (Fin 2 →₀ ℝ) → W → ℤ, ∀ s ∈ faces (cpf cs χ) 1,
          c s = ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z s) ∧
      (∀ c : Finset (CPFVtx (Fin 2)) → ℤ, bd (cpf cs χ) 1 0 (fun s => c s.1) = 0 →
        ∃! k : Finset (Fin 2 →₀ ℝ) × W → ℤ, (∀ p, ¬ InBasis χ p → k p = 0) ∧
          ∀ s ∈ faces (cpf cs χ) 1, c s = ∑ D ∈ clusters χ, ∑ z : W, k (D, z) * LKc χ o D z s) ∧
      Module.finrank ℤ (LinearMap.ker (bd (cpf cs χ) 1 0)) = (m + 1) ^ 2 ∧
      (∀ φ : Finset (CPFVtx (Fin 2)) → ℤ, bd (cpf cs χ) 1 0 (fun s => P6THAW.Phi χ o φ s.1) = 0) ∧
      (∀ φ : Finset (CPFVtx (Fin 2)) → ℤ, (∀ s ∈ faces (cpf cs χ) 1, P6THAW.Phi χ o φ s = 0) ↔
        ∃ ψ : Finset (CPFVtx (Fin 2)) → ℤ, ∀ s ∈ faces (cpf cs χ) 1, φ s = P6THAW.cob ψ s) ∧
      (∀ c : Finset (CPFVtx (Fin 2)) → ℤ, bd (cpf cs χ) 1 0 (fun s => c s.1) = 0 →
        ∃ φ : Finset (CPFVtx (Fin 2)) → ℤ, ∀ s ∈ faces (cpf cs χ) 1, c s = P6THAW.Phi χ o φ s) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx (Fin 2)) → ℤ),
        (∀ s ∈ faces (cpf cs χ) 1,
          φ' (s.image (act cs u ∘ Fx χ Refl.SR)) = P6THAW.vsign (act cs u ∘ Fx χ Refl.SR) s * φ s) →
        ∀ s ∈ faces (cpf cs χ) 1,
          P6THAW.Phi χ o φ' (s.image (act cs u ∘ Fx χ Refl.S)) =
            (-1) ^ 2 * (P6THAW.vsign (act cs u ∘ Fx χ Refl.S) s * P6THAW.Phi χ o φ s))

def UNIT_P6DIHGEN : Prop := DIHGEN

end P6DIHGEN

namespace P6DIHCORE

set_option linter.unusedSectionVars false

open Finset

variable {m : ℕ} {W : Type} [Group W] [Fintype W] [DecidableEq W]

local notation "Z" => ZMod (m + 2)

/-- The data: a sign `ε`, the wall reflections `t`, the partner elements `R x y`, and the signs `s`, `σ`. -/
structure Data (m : ℕ) (W : Type) [Group W] [Fintype W] where
  ε : W →* ℤˣ
  t : ZMod (m + 2) → W
  R : ZMod (m + 2) → ZMod (m + 2) → W
  σ : ZMod (m + 2) → ℤˣ
  s : ZMod (m + 2) → ℤˣ
  tt : ∀ x, t x * t x = 1
  et : ∀ x, ε (t x) = -1
  wall : ∀ x y, (R x y)⁻¹ = (R (x - 1) y)⁻¹ ∨ (R x y)⁻¹ = (R (x - 1) y)⁻¹ * t x
  sgn : ∀ x y, s x * ε (R x y) = σ y * (if x = y + 1 then -1 else 1)
  s_def : ∀ x, s x = if x = -1 then -1 else 1
  σ_zero : σ 0 = 1
  trans : ∀ z z', ε z = ε z' → ∃ k : ℕ, z' = z * (t (-1) * t 0) ^ k
  card_odd : (univ.filter fun w => ε w = -1).card = m
  hm : 3 ≤ m

variable (D : Data m W)

/-- The cycle condition at every vertex. -/
def Cyc (f : Z → W → ℤ) : Prop :=
  ∀ x z, f (x - 1) z + f (x - 1) (z * D.t x) = f x z + f x (z * D.t x)

/-- The link cycle of `(y, z)`: one edge over every `x`. -/
def lk (y : Z) (z : W) (x : Z) (w : W) : ℤ := if w = z * (D.R x y)⁻¹ then 1 else 0

theorem u2 (a : ℤˣ) : a = 1 ∨ a = -1 := Int.units_eq_one_or a

theorem ne_neg (a : ℤˣ) : a ≠ -a := by rcases u2 a with h | h <;> rw [h] <;> decide

theorem inv_u (a : ℤˣ) : a⁻¹ = a := by rcases u2 a with h | h <;> rw [h] <;> decide

theorem indicator_cyc (q : Z → W) (hq : ∀ x, q x = q (x - 1) ∨ q x = q (x - 1) * D.t x) :
    Cyc D (fun x w => if w = q x then 1 else 0) := by
  intro x z
  have e : ∀ a : W, z * D.t x = a ↔ z = a * D.t x := fun a =>
    ⟨fun h => by rw [← h, mul_assoc, D.tt, mul_one], fun h => by rw [h, mul_assoc, D.tt, mul_one]⟩
  simp only [e]
  rcases hq x with h | h
  · rw [h]
  · rw [h, mul_assoc, D.tt, mul_one, add_comm]

theorem lk_cyc (y : Z) (z : W) : Cyc D (lk D y z) := by
  apply indicator_cyc D (fun x => z * (D.R x y)⁻¹)
  intro x
  rcases D.wall x y with h | h
  · left; simp only [h]
  · right; simp only [h, mul_assoc]

/-- The type of the edge of the link cycle over `x`. -/
theorem type_lk (x y : Z) (z : W) :
    D.s x * D.ε (z * (D.R x y)⁻¹) = D.ε z * D.σ y * (if x = y + 1 then -1 else 1) := by
  rw [map_mul, map_inv, inv_u, mul_left_comm, D.sgn, mul_assoc]

/-- A cycle that vanishes on the edges of type `+1` is constant on the edges of type `-1`. -/
theorem const_of_support {g : Z → W → ℤ} (hg : Cyc D g) (hV : ∀ x w, D.s x * D.ε w = 1 → g x w = 0) :
    ∃ κ : ℤ, ∀ x w, D.s x * D.ε w = -1 → g x w = κ := by
  have hm := D.hm
  have s1 : D.s (-1) = -1 := by rw [D.s_def, ite_eq_left rfl]
  have sj : ∀ j : ℕ, j ≤ m → D.s (j : Z) = 1 := by
    intro j hj
    rw [D.s_def, ite_eq_right]
    intro h
    have h2 : ((j + 1 : ℕ) : Z) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hcast : ((m + 1 : ℕ) : Z) = -1 := by
    have : ((m + 2 : ℕ) : Z) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination this
  have up : ∀ j : ℕ, j ≤ m → ∀ z, D.ε z = -1 → g (j : Z) z = g 0 z := by
    intro j
    induction j with
    | zero => intro _ z _; simp
    | succ j ih =>
      intro hj z hz
      have h := hg ((j + 1 : ℕ) : Z) z
      rw [show (((j + 1 : ℕ) : Z) - 1) = (j : Z) by push_cast; ring] at h
      have e2 : D.ε (z * D.t ((j + 1 : ℕ) : Z)) = 1 := by rw [map_mul, D.et, hz]; decide
      rw [hV (j : Z) (z * D.t ((j + 1 : ℕ) : Z)) (by rw [sj j (by omega), e2]; decide),
        hV ((j + 1 : ℕ) : Z) (z * D.t ((j + 1 : ℕ) : Z)) (by rw [sj (j + 1) hj, e2]; decide)] at h
      rw [← ih (by omega) z hz]
      linarith
  have last : ∀ z, D.ε z = -1 → g (-1) (z * D.t (-1)) = g 0 z := by
    intro z hz
    have h := hg (-1) z
    rw [show ((-1 : Z) - 1) = (m : Z) by
      have : ((m + 2 : ℕ) : Z) = 0 := ZMod.natCast_self _
      push_cast at this; linear_combination -this] at h
    have e2 : D.ε (z * D.t (-1)) = 1 := by rw [map_mul, D.et, hz]; decide
    rw [hV (m : Z) (z * D.t (-1)) (by rw [sj m le_rfl, e2]; decide), hV (-1) z (by rw [s1, hz]; decide), up m le_rfl z hz] at h
    linarith
  have wrap : ∀ w, D.ε w = 1 → g (-1) w = g 0 (w * D.t 0) := by
    intro w hw
    have h := hg 0 w
    rw [zero_sub] at h
    have e2 : D.ε (w * D.t 0) = -1 := by rw [map_mul, D.et, hw]; decide
    have s0 : D.s 0 = 1 := by have := sj 0 (by omega); simpa using this
    rw [hV (-1) (w * D.t 0) (by rw [s1, e2]; decide), hV 0 w (by rw [s0, hw]; decide)] at h
    linarith
  have step : ∀ k : ℕ, ∀ z, D.ε z = -1 → g 0 (z * (D.t (-1) * D.t 0) ^ k) = g 0 z := by
    intro k
    induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have e2 : D.ε (z * D.t (-1)) = 1 := by rw [map_mul, D.et, hz]; decide
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ih _ (by rw [map_mul, D.et, e2]; decide), ← wrap _ e2, last z hz]
  have base : ∀ z, D.ε z = -1 → g 0 z = g 0 (D.t 0) := by
    intro z hz
    obtain ⟨k, hk⟩ := D.trans (D.t 0) z (by rw [D.et, hz])
    rw [hk, step k _ (D.et 0)]
  refine ⟨g 0 (D.t 0), fun x w h => ?_⟩
  by_cases hx : x = -1
  · subst hx
    have hw : D.ε w = 1 := by
      rw [s1] at h
      rcases u2 (D.ε w) with h1 | h1
      · exact h1
      · rw [h1] at h; exact absurd h (by decide)
    rw [wrap w hw]
    exact base _ (by rw [map_mul, D.et, hw]; decide)
  · obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ m ∧ x = (j : Z) := by
      refine ⟨x.val, ?_, (ZMod.natCast_zmod_val x).symm⟩
      have h1 := x.val_lt
      by_contra h2
      apply hx
      rw [← ZMod.natCast_zmod_val x, show x.val = m + 1 by omega, hcast]
    have hw : D.ε w = -1 := by rw [sj j hj, one_mul] at h; exact h
    rw [up j hj w hw]
    exact base _ hw

/-- The coefficients of a cycle on the link cycles of one type. -/
def coe (f : Z → W → ℤ) (y : Z) (z : W) : ℤ :=
  if D.ε z = -D.σ y then f (y + 1) (z * (D.R (y + 1) y)⁻¹) else 0

theorem sum_on_V (k : Z → W → ℤ) (hk : ∀ y z, D.ε z ≠ -D.σ y → k y z = 0) (x : Z) (w : W)
    (hw : D.s x * D.ε w = 1) :
    ∑ y, ∑ z, k y z * lk D y z x w = k (x - 1) (w * D.R x (x - 1)) := by
  rw [Finset.sum_eq_single (x - 1), Finset.sum_eq_single (w * D.R x (x - 1))]
  · simp [lk]
  · intro z _ hz
    rw [lk, ite_eq_right, mul_zero]
    intro h; apply hz; rw [h]; group
  · simp
  · intro y _ hy
    apply Finset.sum_eq_zero
    intro z _
    by_cases h : D.ε z = -D.σ y
    · rw [lk, ite_eq_right, mul_zero]
      intro h1
      have h2 := type_lk D x y z
      rw [← h1, hw, h, ite_eq_right (fun h3 => hy (by rw [h3]; ring))] at h2
      rcases u2 (D.σ y) with h4 | h4 <;> rw [h4] at h2 <;> exact absurd h2 (by decide)
    · rw [hk y z h, zero_mul]
  · simp

theorem coe_supp (f : Z → W → ℤ) (y : Z) (z : W) (h : D.ε z ≠ -D.σ y) : coe D f y z = 0 := ite_eq_right h

/-- **Elimination.** Up to the link cycles of one type, a cycle is a multiple of the sum of the edges of type `-1`. -/
theorem eliminate {f : Z → W → ℤ} (hf : Cyc D f) :
    ∃ κ : ℤ, ∀ x w, f x w = ∑ y, ∑ z, coe D f y z * lk D y z x w + κ * (if D.s x * D.ε w = -1 then 1 else 0) := by
  let g : Z → W → ℤ := fun x w => f x w - ∑ y, ∑ z, coe D f y z * lk D y z x w
  have hg : Cyc D g := by
    intro x z
    have h1 : ∑ y, ∑ z', coe D f y z' * lk D y z' (x - 1) z + ∑ y, ∑ z', coe D f y z' * lk D y z' (x - 1) (z * D.t x) =
        ∑ y, ∑ z', coe D f y z' * lk D y z' x z + ∑ y, ∑ z', coe D f y z' * lk D y z' x (z * D.t x) := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z' _ => by rw [lk_cyc D y z' x z]
    have h2 := hf x z
    simp only [g]
    linarith
  have hV : ∀ x w, D.s x * D.ε w = 1 → g x w = 0 := by
    intro x w hw
    simp only [g]
    rw [sum_on_V D _ (coe_supp D f) x w hw, coe, ite_eq_left, sub_add_cancel, mul_inv_cancel_right, sub_self]
    have h2 := type_lk D x (x - 1) (w * D.R x (x - 1))
    rw [mul_inv_cancel_right, hw, ite_eq_left (by ring)] at h2
    rcases u2 (D.σ (x - 1)) with h4 | h4 <;> rcases u2 (D.ε (w * D.R x (x - 1))) with h5 | h5 <;>
      rw [h4, h5] at h2 ⊢ <;> first | rfl | exact absurd h2 (by decide)
  obtain ⟨κ, hκ⟩ := const_of_support D hg hV
  refine ⟨κ, fun x w => ?_⟩
  have h : f x w = ∑ y, ∑ z, coe D f y z * lk D y z x w + g x w := by simp only [g]; ring
  rw [h]
  congr 1
  rcases u2 (D.s x * D.ε w) with h1 | h1
  · rw [hV x w h1, h1, ite_eq_right (by decide), mul_zero]
  · rw [hκ x w h1, ite_eq_left h1, mul_one]

theorem aug_lk (y : Z) (z : W) (x : Z) : ∑ w, lk D y z x w = 1 := by simp [lk]

theorem aug_type (x : Z) : ∑ w, (if D.s x * D.ε w = -1 then (1 : ℤ) else 0) = m := by
  rcases u2 (D.s x) with h | h
  · simp only [h, one_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, D.card_odd]; simp
  · have hc : (m : ℤ) = ∑ w, (if D.ε w = -1 then (1 : ℤ) else 0) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, D.card_odd]; simp
    rw [hc]
    refine Fintype.sum_equiv (Equiv.mulRight (D.t 0)) _ _ fun w => ?_
    simp only [h, Equiv.coe_mulRight, map_mul, D.et]
    rcases u2 (D.ε w) with h1 | h1 <;> rw [h1] <;> decide

theorem aug_sum (k : Z → W → ℤ) (x : Z) : ∑ w, ∑ y, ∑ z, k y z * lk D y z x w = ∑ y, ∑ z, k y z := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, aug_lk, mul_one]

/-- The number of edges of type `+1` of a path with one edge over every `x`. -/
theorem sum_coe_path (q : Z → W) :
    ∑ y, ∑ z, coe D (fun x w => if w = q x then 1 else 0) y z =
      ((univ.filter fun x => D.s x * D.ε (q x) = 1).card : ℤ) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun y => ?_
  simp only [Equiv.coe_addRight]
  rw [Finset.sum_eq_single (q (y + 1) * D.R (y + 1) y)]
  · have h2 := type_lk D (y + 1) y (q (y + 1) * D.R (y + 1) y)
    rw [mul_inv_cancel_right, ite_eq_left rfl] at h2
    simp only [coe, mul_inv_cancel_right, ite_true]
    refine if_congr ?_ rfl rfl
    change _ ↔ D.s (y + 1) * D.ε (q (y + 1)) = 1
    rw [h2]
    rcases u2 (D.σ y) with h4 | h4 <;> rcases u2 (D.ε (q (y + 1) * D.R (y + 1) y)) with h5 | h5 <;>
      rw [h4, h5] <;> decide
  · intro z _ hz
    have : z * (D.R (y + 1) y)⁻¹ ≠ q (y + 1) := fun h => hz (by rw [← h]; group)
    simp [coe, this]
  · simp

theorem type_count_lk (y : Z) (z : W) (h : D.ε z = D.σ y) :
    (univ.filter fun x => D.s x * D.ε (z * (D.R x y)⁻¹) = 1).card = m + 1 := by
  have : (univ.filter fun x => D.s x * D.ε (z * (D.R x y)⁻¹) = 1) = univ.erase (y + 1) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, type_lk, h]
    by_cases hx : x = y + 1
    · simp only [hx, ite_true, ne_eq, not_true, iff_false]
      rcases u2 (D.σ y) with h4 | h4 <;> rw [h4] <;> decide
    · simp only [hx, ite_false, ne_eq, not_false_iff, iff_true]
      rcases u2 (D.σ y) with h4 | h4 <;> rw [h4] <;> decide
  rw [this, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

/-- The sum of the edges of type `-1` from the link cycle of `(0, 1)`. -/
theorem type_sum_eq (x : Z) (w : W) :
    (if D.s x * D.ε w = -1 then (1 : ℤ) else 0) =
      ∑ y, ∑ z, coe D (lk D 0 1) y z * lk D y z x w - lk D 0 1 x w := by
  obtain ⟨κ, hκ⟩ := eliminate D (lk_cyc D 0 1)
  have h1 : ∑ w, lk D 0 1 (0 : Z) w = ∑ y, ∑ z, coe D (lk D 0 1) y z + κ * m := by
    rw [← aug_type D 0, Finset.mul_sum, ← aug_sum D (coe D (lk D 0 1)) 0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => hκ 0 w
  have h2 := sum_coe_path D (fun x => (1 : W) * (D.R x 0)⁻¹)
  rw [type_count_lk D 0 1 (by rw [map_one, D.σ_zero])] at h2
  change ∑ y, ∑ z, coe D (lk D 0 1) y z = _ at h2
  rw [aug_lk, h2] at h1
  push_cast at h1
  have hm : (m : ℤ) ≠ 0 := by have := D.hm; omega
  have : κ = -1 := by
    apply mul_right_cancel₀ hm; linarith
  have h3 := hκ x w
  rw [this] at h3
  linarith

/-- The index set of the basis. -/
def InB (y : Z) (z : W) : Prop := D.ε z = -D.σ y ∨ (y = 0 ∧ z = 1)

theorem basis_exists {f : Z → W → ℤ} (hf : Cyc D f) :
    ∃ k : Z → W → ℤ, (∀ y z, ¬ InB D y z → k y z = 0) ∧ ∀ x w, f x w = ∑ y, ∑ z, k y z * lk D y z x w := by
  obtain ⟨κ, hκ⟩ := eliminate D hf
  refine ⟨fun y z => coe D f y z + κ * coe D (lk D 0 1) y z - κ * (if y = 0 ∧ z = 1 then 1 else 0), ?_, ?_⟩
  · intro y z h
    unfold InB at h
    push Not at h
    have h3 : (if y = 0 ∧ z = 1 then (1 : ℤ) else 0) = 0 := ite_eq_right (fun h' => h.2 h'.1 h'.2)
    simp only [coe_supp D _ _ _ h.1, h3]
    ring
  · intro x w
    rw [hκ x w, type_sum_eq D x w]
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, mul_assoc]
    have : ∑ y, ∑ z, κ * ((if y = 0 ∧ z = 1 then (1 : ℤ) else 0) * lk D y z x w) = κ * lk D 0 1 x w := by
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 1]
      · simp
      · intro z _ hz; simp [hz]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [this]
    ring

theorem basis_unique {k : Z → W → ℤ} (hk : ∀ y z, ¬ InB D y z → k y z = 0)
    (h0 : ∀ x w, ∑ y, ∑ z, k y z * lk D y z x w = 0) : ∀ y z, k y z = 0 := by
  set a := k 0 1 with ha
  let k' : Z → W → ℤ := fun y z => k y z - a * (if y = 0 ∧ z = 1 then 1 else 0)
  have hs : ∀ y z, D.ε z ≠ -D.σ y → k' y z = 0 := by
    intro y z h
    by_cases h2 : y = 0 ∧ z = 1
    · obtain ⟨rfl, rfl⟩ := h2
      simp [k', ha]
    · simp only [k', ite_eq_right h2, mul_zero, sub_zero]
      exact hk y z (fun h3 => h3.elim h h2)
  have split : ∀ x w, ∑ y, ∑ z, k' y z * lk D y z x w = - a * lk D 0 1 x w := by
    intro x w
    simp only [k', sub_mul, Finset.sum_sub_distrib, h0 x w]
    have : ∑ y, ∑ z, a * (if y = 0 ∧ z = 1 then (1 : ℤ) else 0) * lk D y z x w = a * lk D 0 1 x w := by
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 1]
      · simp
      · intro z _ hz; simp [hz]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [this]; ring
  have val : ∀ y z, k' y z = - a * coe D (lk D 0 1) y z := by
    intro y z
    by_cases h : D.ε z = -D.σ y
    · have h1 := split (y + 1) (z * (D.R (y + 1) y)⁻¹)
      have hV : D.s (y + 1) * D.ε (z * (D.R (y + 1) y)⁻¹) = 1 := by
        rw [type_lk, ite_eq_left rfl, h]
        rcases u2 (D.σ y) with h4 | h4 <;> rw [h4] <;> decide
      rw [sum_on_V D k' hs _ _ hV, add_sub_cancel_right, inv_mul_cancel_right] at h1
      rw [h1, coe, ite_eq_left h]
    · rw [hs y z h, coe_supp D _ _ _ h, mul_zero]
  have h1 : ∑ y, ∑ z, k' y z = - a := by
    rw [← aug_sum D k' 0, Finset.sum_congr rfl fun w _ => split 0 w, ← Finset.mul_sum, aug_lk, mul_one]
  have h2 := sum_coe_path D (fun x => (1 : W) * (D.R x 0)⁻¹)
  rw [type_count_lk D 0 1 (by rw [map_one, D.σ_zero])] at h2
  change ∑ y, ∑ z, coe D (lk D 0 1) y z = _ at h2
  have h3 : ∑ y, ∑ z, k' y z = - a * (m + 1) := by
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => val y z]
    simp only [← Finset.mul_sum, h2]; push_cast; ring
  have hm : (m : ℤ) ≠ 0 := by have := D.hm; omega
  have ha0 : a = 0 := by
    apply mul_right_cancel₀ hm; linarith
  intro y z
  have h4 := val y z
  simp only [k', ha0] at h4
  linarith

/-- **The sections are the link cycles.** -/
theorem section_eq_link (q : Z → W) (hq : ∀ x, q x = q (x - 1) ∨ q x = q (x - 1) * D.t x) :
    ∃ y z, ∀ x, q x = z * (D.R x y)⁻¹ := by
  have hm := D.hm
  obtain ⟨κ, hκ⟩ := eliminate D (indicator_cyc D q hq)
  set V := univ.filter fun x => D.s x * D.ε (q x) = 1 with hVdef
  have h1 : (1 : ℤ) = (V.card : ℤ) + κ * m := by
    have h : ∑ w, (if w = q 0 then (1 : ℤ) else 0) = 1 := by simp
    rw [← h, ← sum_coe_path D q, ← aug_type D 0, Finset.mul_sum, ← aug_sum D _ 0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => hκ 0 w
  have hle : V.card ≤ m + 2 := by
    have := Finset.card_filter_le (univ : Finset Z) (fun x => D.s x * D.ε (q x) = 1)
    rwa [card_univ, ZMod.card] at this
  have hcases : V.card = 1 ∨ V.card = m + 1 := by
    have hκ0 : κ ≤ 0 := by
      by_contra hc
      have : (m : ℤ) ≤ κ * m := by nlinarith
      omega
    have hκ1 : -1 ≤ κ := by
      by_contra hc
      have : κ * m ≤ -2 * m := by nlinarith
      omega
    rcases (show κ = 0 ∨ κ = -1 by omega) with h | h <;> subst h
    · left; omega
    · right; omega
  obtain ⟨x0, hx0⟩ : ∃ x0, ∀ x, x ≠ x0 → D.s x * D.ε (q x) = -(D.s x0 * D.ε (q x0)) := by
    rcases hcases with h | h
    · obtain ⟨x0, hx⟩ := card_eq_one.mp h
      refine ⟨x0, fun x hne => ?_⟩
      have h3 : D.s x0 * D.ε (q x0) = 1 := by
        have : x0 ∈ V := by rw [hx]; exact mem_singleton_self _
        exact (mem_filter.mp this).2
      have h4 : ¬ D.s x * D.ε (q x) = 1 := fun h5 => hne (mem_singleton.mp (hx ▸ mem_filter.mpr ⟨mem_univ x, h5⟩))
      rw [h3]
      exact (u2 _).resolve_left h4
    · have hc : (Vᶜ).card = 1 := by rw [card_compl, ZMod.card, h]; omega
      obtain ⟨x0, hx⟩ := card_eq_one.mp hc
      refine ⟨x0, fun x hne => ?_⟩
      have h3 : ¬ D.s x0 * D.ε (q x0) = 1 := by
        have : x0 ∈ Vᶜ := by rw [hx]; exact mem_singleton_self _
        intro h5
        exact (mem_compl.mp this) (mem_filter.mpr ⟨mem_univ _, h5⟩)
      have h4 : D.s x * D.ε (q x) = 1 := by
        by_contra h5
        have : x ∈ Vᶜ := mem_compl.mpr fun h6 => h5 (mem_filter.mp h6).2
        rw [hx] at this
        exact hne (mem_singleton.mp this)
      rw [(u2 _).resolve_left h3, h4]; decide
  refine ⟨x0 - 1, q x0 * D.R x0 (x0 - 1), ?_⟩
  set y := x0 - 1
  set z := q x0 * D.R x0 y
  have hy : x0 = y + 1 := by simp [y]
  have hty : ∀ x, D.s x * D.ε (q x) = D.s x * D.ε (z * (D.R x y)⁻¹) := by
    intro x
    have e0 : D.s x0 * D.ε (q x0) = D.ε z * D.σ y * -1 := by
      have := type_lk D x0 y z
      rwa [ite_eq_left hy, show z * (D.R x0 y)⁻¹ = q x0 by simp [z]] at this
    by_cases hx : x = x0
    · subst hx; simp [z]
    · rw [hx0 x hx, e0, type_lk, ite_eq_right (fun h => hx (h.trans hy.symm))]; simp
  have walk : ∀ j : ℕ, q (x0 + j) = z * (D.R (x0 + j) y)⁻¹ := by
    intro j
    induction j with
    | zero => simp [z]
    | succ j ih =>
      have e : x0 + ((j + 1 : ℕ) : Z) - 1 = x0 + j := by push_cast; ring
      have hε := mul_left_cancel (hty (x0 + ((j + 1 : ℕ) : Z)))
      have h2 := hq (x0 + ((j + 1 : ℕ) : Z))
      have h3 := D.wall (x0 + ((j + 1 : ℕ) : Z)) y
      rw [e] at h2 h3
      have hn : ∀ w : W, ∀ x, D.ε (w * D.t x) ≠ D.ε w := by
        intro w x h
        rw [map_mul, D.et] at h
        rcases u2 (D.ε w) with h1 | h1 <;> rw [h1] at h <;> exact absurd h (by decide)
      rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
      · rw [h2, h3, ih]
      · rw [h2, h3, ih, ← mul_assoc] at hε; exact absurd hε.symm (hn _ _)
      · rw [h2, h3, ih] at hε; exact absurd hε (hn _ _)
      · rw [h2, h3, ih, mul_assoc]
  intro x
  have := walk (x - x0).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

theorem link_injective {y y' : Z} {z z' : W} (h : ∀ x, z * (D.R x y)⁻¹ = z' * (D.R x y')⁻¹) : y = y' ∧ z = z' := by
  have hm := D.hm
  have hy : y = y' := by
    by_contra hne
    have ht : ∀ x, D.ε z * D.σ y * (if x = y + 1 then -1 else 1) = D.ε z' * D.σ y' * (if x = y' + 1 then -1 else 1) := by
      intro x; rw [← type_lk, ← type_lk, h x]
    obtain ⟨x, hx⟩ : ∃ x : Z, x ∉ ({y + 1, y' + 1} : Finset Z) := by
      by_contra hc
      push Not at hc
      have := card_le_card (fun x _ => hc x : (univ : Finset Z) ⊆ _)
      rw [card_univ, ZMod.card] at this
      have := this.trans card_le_two
      omega
    simp only [mem_insert, mem_singleton, not_or] at hx
    have h1 := ht x
    have h2 := ht (y + 1)
    rw [ite_eq_right hx.1, ite_eq_right hx.2] at h1
    rw [ite_eq_left rfl, ite_eq_right (fun h => hne (add_right_cancel h)), ← h1, mul_one] at h2
    exact ne_neg (D.ε z * D.σ y) (by simpa using h2.symm)
  subst hy
  exact ⟨rfl, mul_right_cancel (h 0)⟩

end P6DIHCORE

namespace P6DIHLINK

open F1 F16 P6V P6L43B Classical

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

set_option maxHeartbeats 1000000

noncomputable section

section Signs

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

private def imageEquiv (s : Finset α) (f : α → β) (hf : Set.InjOn f s) : s ≃ s.image f :=
  Equiv.ofBijective (fun a => ⟨f a, Finset.mem_image_of_mem f a.2⟩) ⟨
    fun a b hab => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val hab)),
    fun ⟨_, hb⟩ => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨⟨a, ha⟩, rfl⟩⟩

private def invSign (f : α → β) (s : Finset α) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1).card

theorem invSign_sq (f : α → β) (s : Finset α) : invSign f s * invSign f s = 1 := by
  unfold invSign
  rw [← mul_pow]
  norm_num

theorem invSign_congr {s : Finset α} {f g : α → β} (h : Set.EqOn f g s) :
    invSign f s = invSign g s := by
  unfold invSign
  congr 2
  exact Finset.filter_congr fun p hp => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hp
    rw [h h₁, h h₂]

theorem invSign_target (e : β ↪o γ) (f : α → β) (s : Finset α) :
    invSign (e ∘ f) s = invSign f s := by
  simp [invSign]

theorem invSign_source (e : α ↪o β) (f : β → γ) (s : Finset α) :
    invSign (f ∘ e) s = invSign f (s.image e) := by
  unfold invSign
  congr 1
  apply Finset.card_nbij (Prod.map e e)
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Function.comp_apply] at hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem e hab.1.1, Finset.mem_image_of_mem e hab.1.2⟩,
      e.strictMono hab.2.1, hab.2.2⟩
  · intro p _ q _ hpq
    exact Prod.ext (e.injective (congrArg Prod.fst hpq)) (e.injective (congrArg Prod.snd hpq))
  · rintro ⟨c, d⟩ hcd
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hcd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hcd.1.1
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hcd.1.2
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      e.lt_iff_lt.mp hcd.2.1, hcd.2.2⟩, rfl⟩

theorem sign_orderEmb (e : α ↪o β) (s : Finset α) (a : α) :
    F1.sign (s.image e) (e a) = F1.sign s a := by
  unfold F1.sign
  congr 1
  symm
  apply Finset.card_nbij e
  · intro x hx
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e hs, e.strictMono hl⟩
  · exact e.injective.injOn
  · intro y hy
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, e.lt_iff_lt.mp hl⟩, rfl⟩

theorem image_erase_of_injOn {A B' : Type*} [DecidableEq A] [DecidableEq B']
    {s : Finset A} {f : A → B'} (hf : Set.InjOn f s)
    {a : A} (ha : a ∈ s) : (s.erase a).image f = (s.image f).erase (f a) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hne, hx⟩, rfl⟩
    exact ⟨fun h => hne (hf hx ha h), x, hx, rfl⟩
  · rintro ⟨hne, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hne (congrArg f h), hx⟩, rfl⟩

theorem invSign_erase {s : Finset α} {f : α → β} (hf : Set.InjOn f s)
    {a : α} (ha : a ∈ s) :
    invSign f s * F1.sign (s.image f) (f a) = F1.sign s a * invSign f (s.erase a) := by
  letI : DecidableEq s := (inferInstance : LinearOrder s).toDecidableEq
  let e := imageEquiv s f hf
  let p : s ↪o α := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  let q : (s.image f) ↪o β := ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
  let a₀ : s := ⟨a, ha⟩
  have hp : (Finset.univ : Finset s).image p = s := by ext x; simp [p]
  have hq : ((Finset.univ : Finset s).map e.toEmbedding).image q = s.image f := by
    ext x
    rw [Finset.mem_image]
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, e.surjective _, rfl⟩⟩
  have hp' : ((Finset.univ : Finset s).erase a₀).image p = s.erase a := by
    rw [Finset.image_erase p.injective, hp]
    rfl
  have hs (t : Finset s) : F4.RelChain.relSign e t = invSign f (t.image p) := by
    change invSign e t = _
    rw [← invSign_target q, ← invSign_source p]
    rfl
  have h := F4.RelChain.relSign_sign e Finset.univ a₀ (Finset.mem_univ _)
  have h₁ := sign_orderEmb p Finset.univ a₀
  have h₂ := sign_orderEmb q (Finset.univ.map e.toEmbedding) (e a₀)
  rw [hp] at h₁
  rw [hq] at h₂
  rw [hs, hs, hp, hp', ← h₁, ← h₂] at h
  exact h

private def sortPerm (s : Finset α) (f : α → β) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) : Equiv.Perm (Fin n) :=
  ((s.orderIsoOfFin hn).toEquiv.trans (imageEquiv s f hf)).trans
    ((s.image f).orderIsoOfFin ((Finset.card_image_of_injOn hf).trans hn)).symm.toEquiv

theorem sortPerm_apply (s : Finset α) (f : α → β) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) (i : Fin n) :
    (s.image f).orderEmbOfFin ((Finset.card_image_of_injOn hf).trans hn) (sortPerm s f hf hn i) =
      f (s.orderEmbOfFin hn i) := by
  let h : (s.image f).card = n := (Finset.card_image_of_injOn hf).trans hn
  change (↑((s.image f).orderIsoOfFin h (((s.image f).orderIsoOfFin h).symm
    (imageEquiv s f hf (s.orderIsoOfFin hn i)))) : β) = _
  rw [OrderIso.apply_symm_apply]
  rfl

theorem permSign_fin {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign p = Equiv.Perm.signAux p := by
  change Equiv.Perm.signAux3 p Finset.mem_univ = _
  have h (t : Multiset (Fin n)) : ∀ (ht : ∀ x, x ∈ t),
      Equiv.Perm.signAux3 p ht = Equiv.Perm.signAux p := by
    induction t using Quotient.inductionOn with
    | _ l =>
      intro ht
      change Equiv.Perm.signAux2 l p = _
      simpa using (Equiv.Perm.signAux_eq_signAux2 l p (Equiv.refl _) (fun i _ => ht i)).symm
  exact h _ _

theorem invSign_eq_perm (s : Finset α) (f : α → β) (hf : Set.InjOn f s) {n : ℕ}
    (hn : s.card = n) : invSign f s = (Equiv.Perm.sign (sortPerm s f hf hn) : ℤ) := by
  let p := sortPerm s f hf hn
  let e := s.orderEmbOfFin hn
  have hmem (i : Fin n) : e i ∈ s := Finset.orderEmbOfFin_mem s hn i
  have hlt (i j : Fin n) : p i ≤ p j ↔ f (e i) ≤ f (e j) := by
    rw [← sortPerm_apply s f hf hn i, ← sortPerm_apply s f hf hn j]
    exact ((s.image f).orderEmbOfFin _).le_iff_le.symm
  let a := (Equiv.Perm.finPairsLT n).filter (fun x => p x.1 ≤ p x.2)
  have hc : a.card = ((s ×ˢ s).filter fun x => x.1 < x.2 ∧ f x.2 < f x.1).card := by
    apply Finset.card_nbij (fun (x : Σ _ : Fin n, Fin n) => (e x.2, e x.1))
    · rintro ⟨i, j⟩ hx
      have hx' : j < i ∧ p i ≤ p j := by simpa [a, Equiv.Perm.mem_finPairsLT] using hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem _, hmem _⟩,
        e.strictMono hx'.1, lt_of_le_of_ne ((hlt i j).mp hx'.2)
          (fun h => hx'.1.ne (e.injective (hf (hmem i) (hmem j) h)).symm)⟩
    · rintro ⟨i, j⟩ _ ⟨i', j'⟩ _ h
      have hi := e.injective (congrArg Prod.snd h)
      have hj := e.injective (congrArg Prod.fst h)
      change i = i' at hi
      change j = j' at hj
      subst i'
      subst j'
      rfl
    · rintro ⟨x, y⟩ hx
      obtain ⟨hh, hxy, hyx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hh
      obtain ⟨i, hi⟩ := (s.orderIsoOfFin hn).surjective ⟨x, hx⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin hn).surjective ⟨y, hy⟩
      have hi' : e i = x := congrArg Subtype.val hi
      have hj' : e j = y := congrArg Subtype.val hj
      refine ⟨⟨j, i⟩, ?_, Prod.ext hi' hj'⟩
      simp only [a, Finset.mem_coe, Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      rw [hlt, hi', hj']
      exact ⟨e.lt_iff_lt.mp (hi'.symm ▸ hj'.symm ▸ hxy), hyx.le⟩
  change invSign f s = (Equiv.Perm.sign p : ℤ)
  rw [permSign_fin, Equiv.Perm.signAux, ← Finset.prod_filter, Finset.prod_const]
  change invSign f s = ((-1 : ℤˣ) ^ a.card : ℤ)
  simp [invSign, hc]

theorem invSign_comp_order {s : Finset α} {f : α → β} {g : β → γ}
    (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    invSign (g ∘ f) s = invSign f s * invSign g (s.image f) := by
  have hgf : Set.InjOn (g ∘ f) s :=
    fun _ ha _ hb h => hf ha hb (hg (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) h)
  let n := s.card
  have ht : (s.image f).card = n := Finset.card_image_of_injOn hf
  rw [invSign_eq_perm _ _ hgf (rfl : s.card = n), invSign_eq_perm _ _ hf (rfl : s.card = n),
    invSign_eq_perm _ _ hg ht]
  have he : sortPerm s (g ∘ f) hgf (rfl : s.card = n) =
      (sortPerm s f hf (rfl : s.card = n)).trans (sortPerm (s.image f) g hg ht) := by
    apply Equiv.ext
    intro i
    apply ((s.image (g ∘ f)).orderEmbOfFin ((Finset.card_image_of_injOn hgf).trans rfl)).injective
    rw [sortPerm_apply, Equiv.trans_apply]
    have hh : (s.image (g ∘ f)).orderEmbOfFin ((Finset.card_image_of_injOn hgf).trans rfl) =
        ((s.image f).image g).orderEmbOfFin ((Finset.card_image_of_injOn hg).trans ht) := by
      congr 1
      exact Finset.image_image.symm
    rw [hh, sortPerm_apply, sortPerm_apply]
    rfl
  rw [he, Equiv.Perm.sign_trans, Units.val_mul, mul_comm]

theorem invSign_comp [DecidableEq β] {s : Finset α} {f : α → β} {g : β → γ}
    (hf : Set.InjOn f s) (hg : Set.InjOn g (s.image f)) :
    invSign (g ∘ f) s = invSign f s * invSign g (s.image f) := by
  have h : @Finset.image _ _ (inferInstance : LinearOrder β).toDecidableEq f s = s.image f := by
    ext b
    simp only [Finset.mem_image]
  have hh := invSign_comp_order hf (h.symm ▸ hg)
  rwa [h] at hh

theorem image_order_list [DecidableEq α] (s : Finset α) {n : ℕ} (hn : s.card = n) :
    Finset.univ.image (s.orderEmbOfFin hn) = s := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.orderEmbOfFin_mem s hn i
  · rw [Finset.card_image_of_injective _ (s.orderEmbOfFin hn).injective, Finset.card_univ, Fintype.card_fin, hn]

end Signs

section Facets

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem bridge (C D : Finset (B →₀ ℝ)) (w z : W) :
    P6S1.joined χ (cfacet χ C w) (cfacet χ D z) ↔ joinedAt χ C w D z := by
  constructor
  · intro h b hb a ha
    exact h (vtx χ w b) (Finset.mem_image_of_mem _ hb) (vtx χ z a) (Finset.mem_image_of_mem _ ha)
  · intro h vb hvb va hva
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hva
    exact h b hb a ha

theorem vtx_inj (z : W) : Function.Injective (vtx χ z) :=
  fun _ _ h => congrArg CPFVtx.root h

theorem cfacet_root (C : Finset (B →₀ ℝ)) (z : W) :
    (cfacet χ C z).image CPFVtx.root = C := by
  simp [cfacet, Finset.image_image, Function.comp_def, vtx]

theorem cfacet_card (C : Finset (B →₀ ℝ)) (z : W) :
    (cfacet χ C z).card = C.card := Finset.card_image_of_injective _ (vtx_inj z)

theorem cluster_iff {C : Finset (B →₀ ℝ)} :
    C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
  change (C ∈ F1.facets (gammaC χ)) ↔ _
  constructor
  · intro hC
    exact ⟨(F1.Glue.mem_facets_iff.mp hC).1, HXP6S3Aux.card_of_mem_clusters hC⟩
  · rintro ⟨hC, hc⟩
    apply F1.Glue.mem_facets_iff.mpr
    refine ⟨hC, fun D hD hsub => ?_⟩
    exact Finset.eq_of_subset_of_card_le hsub (hc ▸ (F60.gamma_pure cs χ D hD).1)

theorem cpf_iff {s : Finset (CPFVtx B)} :
    s ∈ cpf cs χ ↔ ∃ C ∈ gammaC χ, ∃ z : W, cfacet χ C z = s := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨C, hC, w, hw⟩
    refine ⟨C, hC, w * (χ.prod false)⁻¹, ?_⟩
    ext v
    simpa [cfacet, Finset.mem_image, vtx, lpt, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply] using (hw v).symm
  · rintro ⟨C, hC, z, rfl⟩
    refine ⟨C, hC, z * χ.prod false, fun v => ?_⟩
    simp [cfacet, Finset.mem_image, vtx, lpt, F16.Glue.geometricRepresentation_mul_apply]

theorem cfacet_mem_top {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (z : W) :
    cfacet χ C z ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  rw [F1.Glue.mem_faces_iff, cfacet_card, (cluster_iff.mp hC).2]
  exact ⟨cpf_iff.mpr ⟨C, (cluster_iff.mp hC).1, z, rfl⟩, by omega⟩

theorem top_cfacet {s : Finset (CPFVtx B)}
    (hs : s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    ∃ C ∈ clusters χ, ∃ z : W, cfacet χ C z = s := by
  obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp hs
  obtain ⟨C, hC, z, rfl⟩ := cpf_iff.mp hs
  rw [cfacet_card] at hc
  exact ⟨C, cluster_iff.mpr ⟨hC, by omega⟩, z, rfl⟩

theorem cfacet_mem_facets {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (z : W) :
    cfacet χ C z ∈ facets (cpf cs χ) := by
  refine F1.Glue.mem_facets_iff.mpr ⟨(F1.Glue.mem_faces_iff.mp (cfacet_mem_top hC z)).1, ?_⟩
  intro s hs hsub
  obtain ⟨D, hD, w, rfl⟩ := cpf_iff.mp hs
  apply Finset.eq_of_subset_of_card_le hsub
  rw [cfacet_card, cfacet_card, (cluster_iff.mp hC).2]
  exact (F60.gamma_pure cs χ D hD).1

theorem cfacet_inj (hirr : IsIrreducible M) {C D : Finset (B →₀ ℝ)} {w z : W}
    (hC : C ∈ clusters χ) (h : cfacet χ C w = cfacet χ D z) : C = D ∧ w = z := by
  have hCD : C = D := by simpa only [cfacet_root] using congrArg (fun s => s.image CPFVtx.root) h
  subst D
  refine ⟨rfl, HXP6JUAux.eq_of_action_on_cluster hirr hC fun a ha => ?_⟩
  have hmem : vtx χ w a ∈ cfacet χ C z := h ▸ Finset.mem_image_of_mem _ ha
  obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
  have hba : b = a := congrArg CPFVtx.root hb
  subst b
  exact (congrArg CPFVtx.pt hb).symm

theorem act_vtx (u w : W) (a : B →₀ ℝ) : act cs u (vtx χ w a) = vtx χ (u * w) a := by
  simp [act, vtx, F16.Glue.geometricRepresentation_mul_apply]

theorem act_cfacet (u : W) (C : Finset (B →₀ ℝ)) (w : W) :
    (cfacet χ C w).image (act cs u) = cfacet χ C (u * w) := by
  simp [cfacet, Finset.image_image, Function.comp_def, act_vtx]

theorem act_vertex_injective (u : W) : Function.Injective (act cs u) :=
  (show Function.LeftInverse (act cs u⁻¹) (act cs u) from F18.OptApi.act_inv_act cs u).injective

theorem osign_act (u : W) (C : Finset (B →₀ ℝ)) (w : W) :
    osign χ C (u * w) = osign χ C w * vsign (act cs u) (cfacet χ C w) := by
  change invSign (vtx χ (u * w)) C = invSign (vtx χ w) C * invSign (act cs u) (C.image (vtx χ w))
  rw [← invSign_comp (vtx_inj w).injOn (act_vertex_injective u).injOn]
  exact invSign_congr (fun _ _ => (act_vtx u w _).symm)

theorem partner_exists (hirr : IsIrreducible M)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) :
    ∃ ρ : W, Partner χ C D ρ :=
  HXP6S3Aux.partner_exists hirr hC hD

theorem lk_sheet (hirr : IsIrreducible M) (o : Finset (B →₀ ℝ) → ℤ)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ : W}
    (hρ : Partner χ C D ρ) (z : W) (s : Finset (CPFVtx B)) :
    letI : Fintype W := Fintype.ofFinite W
    (∑ q ∈ (Finset.univ : Finset W).filter (fun q => Partner χ C D q),
      if cfacet χ C (z * q⁻¹) = s then o C * osign χ C (z * q⁻¹) else 0) =
      if cfacet χ C (z * ρ⁻¹) = s then o C * osign χ C (z * ρ⁻¹) else 0 := by
  letI : Fintype W := Fintype.ofFinite W
  have hsing : (Finset.univ : Finset W).filter (fun q => Partner χ C D q) = {ρ} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hq => HXP6JUAux.partner_unique hirr hC hD hq hρ, fun h => h.symm ▸ hρ⟩
  rw [hsing, Finset.sum_singleton]

theorem lk_at (hirr : IsIrreducible M)  (o : Finset (B →₀ ℝ) → ℤ)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (w z : W) :
    LKc χ o D z (cfacet χ C w) =
      if joinedAt χ C w D z then o C * osign χ C w else 0 := by
  classical
  unfold LKc
  rw [Finset.sum_eq_single_of_mem C hC]
  · obtain ⟨ρ, hρ⟩ := partner_exists hirr hC hD
    rw [lk_sheet hirr o hC hD hρ]
    have h : joinedAt χ C w D z ↔ z * ρ⁻¹ = w := by
      rw [HXP6JUAux.joinedAt_iff_partner]
      constructor
      · intro hw
        have he := HXP6JUAux.partner_unique hirr hC hD hw hρ
        rw [← he, mul_inv_rev]
        group
      · intro hw
        rw [← hw, mul_inv_rev]
        simpa [mul_assoc] using hρ
    rw [h]
    by_cases he : z * ρ⁻¹ = w
    · simp [he]
    · have hn : cfacet χ C (z * ρ⁻¹) ≠ cfacet χ C w := fun hh => he (cfacet_inj hirr hC hh).2
      simp [he, hn]
  · intro E hE hne
    apply Finset.sum_eq_zero
    intro ρ _
    have hn : cfacet χ E (z * ρ⁻¹) ≠ cfacet χ C w := fun h => hne (cfacet_inj hirr hE h).1
    simp [hn]

theorem lk_act (hirr : IsIrreducible M)  (o : Finset (B →₀ ℝ) → ℤ)
    (u : W) {D : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (z : W) {s : Finset (CPFVtx B)}
    (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    LKc χ o D (u * z) (s.image (act cs u)) = vsign (act cs u) s * LKc χ o D z s := by
  obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
  rw [act_cfacet, lk_at hirr o hC hD, lk_at hirr o hC hD]
  have hj : joinedAt χ C (u * w) D (u * z) ↔ joinedAt χ C w D z := by
    simp only [HXP6JUAux.joinedAt_iff_partner, mul_inv_rev]
    congr 1
    group
  rw [hj]
  split_ifs
  · rw [osign_act]; ring
  · simp

theorem phi_act (hirr : IsIrreducible M)  (o : Finset (B →₀ ℝ) → ℤ)
    (u : W) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (act cs u)) = vsign (act cs u) s * φ s)
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    Phi χ o φ' (s.image (act cs u)) = vsign (act cs u) s * Phi χ o φ s := by
  classical
  unfold Phi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro D hD
  rw [← (Equiv.mulLeft u).sum_comp, Finset.mul_sum] <;> try simp only [Finset.coe_univ, Set.subset_univ]
  apply Finset.sum_congr rfl
  intro z _
  change (o D * osign χ D (u * z) * φ' (cfacet χ D (u * z))) *
      LKc χ o D (u * z) (s.image (act cs u)) = _
  rw [lk_act hirr o u hD z hs, ← act_cfacet u D z, hφ _ (cfacet_mem_top hD z), osign_act]
  have hsq : vsign (act cs u) (cfacet χ D z) * vsign (act cs u) (cfacet χ D z) = 1 := invSign_sq _ _
  calc
    _ = (vsign (act cs u) (cfacet χ D z) * vsign (act cs u) (cfacet χ D z)) *
        (vsign (act cs u) s * ((o D * osign χ D z * φ (cfacet χ D z)) * LKc χ o D z s)) := by ring
    _ = _ := by rw [hsq, one_mul]

section Ridges

theorem exists_erase {α : Type*} [DecidableEq α] {s r : Finset α}
    (hr : r ⊆ s) (hc : r.card + 1 = s.card) : ∃ a ∈ s, s.erase a = r := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (s \ r).card = 1 by
    rw [Finset.card_sdiff_of_subset hr]; omega)
  have has : a ∈ s \ r := by rw [ha]; exact Finset.mem_singleton_self a
  refine ⟨a, (Finset.mem_sdiff.mp has).1, ?_⟩
  apply Finset.eq_of_subset_of_card_le (s := r) (t := s.erase a) ?_ ?_ |>.symm
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => (Finset.mem_sdiff.mp has).2 (he ▸ hx), hr hx⟩
  · have he := Finset.card_erase_add_one (Finset.mem_sdiff.mp has).1
    omega

theorem sum_erase_coeff {α : Type*} [LinearOrder α] [DecidableEq α] {s r : Finset α} {a : α}
    (ha : a ∈ s) (he : s.erase a = r) :
    (∑ b ∈ s, if s.erase b = r then F1.sign s b else 0) = F1.sign s a := by
  rw [Finset.sum_eq_single_of_mem a ha]
  · simp [he]
  · intro b _ hba
    have hn : s.erase b ≠ r := by
      intro hh
      have hm : a ∈ s.erase b := Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
      rw [hh, ← he] at hm
      exact Finset.notMem_erase a s hm
    simp [hn]

theorem ridge_labels_card {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ)
    (hcard : E.card + 1 = Fintype.card B) :
    ((clusters χ).filter fun C => E ⊆ C).card = 2 := by
  have he : (clusters χ).filter (fun C => E ⊆ C) =
      (gammaC χ).filter (fun C => E ⊆ C ∧ C.card = Fintype.card B) := by
    ext C
    simp only [Finset.mem_filter, cluster_iff]
    tauto
  rw [he]
  have h := F60.gamma_ridge2 cs χ E hE hcard
  convert h using 2 <;> ext C <;> simp only [Finset.mem_filter]

theorem ridge_labels {E D D' : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ)
    (hcard : E.card + 1 = Fintype.card B) (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ)
    (hne : D ≠ D') (hED : E ⊆ D) (hED' : E ⊆ D') :
    (clusters χ).filter (fun C => E ⊆ C) = {D, D'} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact Finset.mem_filter.mpr ⟨hD, hED⟩
    · rw [Finset.mem_singleton] at hC
      subst C
      exact Finset.mem_filter.mpr ⟨hD', hED'⟩
  · rw [ridge_labels_card hE hcard, Finset.card_pair hne]

theorem ridge_clusters {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ)
    (hcard : E.card + 1 = Fintype.card B) :
    ∃ D ∈ clusters χ, ∃ D' ∈ clusters χ, D ≠ D' ∧ D ∩ D' = E := by
  obtain ⟨D, D', hne, hpair⟩ := Finset.card_eq_two.mp (ridge_labels_card hE hcard)
  have hD : D ∈ (clusters χ).filter (fun C => E ⊆ C) := by rw [hpair]; simp
  have hD' : D' ∈ (clusters χ).filter (fun C => E ⊆ C) := by rw [hpair]; simp
  obtain ⟨hD, hED⟩ := Finset.mem_filter.mp hD
  obtain ⟨hD', hED'⟩ := Finset.mem_filter.mp hD'
  refine ⟨D, hD, D', hD', hne, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_inter hED hED')
  have hlt : (D ∩ D').card < Fintype.card B := by
    rw [← (cluster_iff.mp hD).2]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, ?_⟩
    intro h
    apply hne
    apply Finset.eq_of_subset_of_card_le (h ▸ Finset.inter_subset_right)
    rw [(cluster_iff.mp hD).2, (cluster_iff.mp hD').2]
  omega

theorem cluster_faces : faces (gammaC χ) ((Fintype.card B : ℤ) - 1) = clusters χ := by
  ext C
  rw [F1.Glue.mem_faces_iff, cluster_iff]
  exact and_congr_right fun _ => ⟨fun h => by omega, fun h => by omega⟩

theorem ridge_opposite {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    {E D D' : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ) (hcard : E.card + 1 = Fintype.card B)
    (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ) (hne : D ≠ D')
    {a a' : B →₀ ℝ} (ha : a ∈ D) (ha' : a' ∈ D') (he : D.erase a = E) (he' : D'.erase a' = E) :
    o D * F1.sign D a + o D' * F1.sign D' a' = 0 := by
  have hmem : E ∈ faces (gammaC χ) ((Fintype.card B : ℤ) - 2) :=
    F1.Glue.mem_faces_iff.mpr ⟨hE, by omega⟩
  have ht := congrFun ho (⟨E, hmem⟩ : faces (gammaC χ) ((Fintype.card B : ℤ) - 2))
  rw [F1.Bridge.bd_apply'] at ht
  simp only [F1.bdMatrix, Pi.zero_apply] at ht
  let term (d : DecidableEq (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) : ℤ :=
    letI := d
    (∑ b ∈ C, if C.erase b = E then F1.sign C b else 0) * o C
  let f := term inferInstance
  have hsum : ∑ C ∈ clusters χ, f C = 0 := by
    rw [← cluster_faces, Finset.sum_subtype _ (fun _ => Iff.rfl) f]
    have hh : ∑ x : faces (gammaC χ) ((Fintype.card B : ℤ) - 1),
        term (P6V.rootOrder B).toDecidableEq x.1 = 0 := ht
    rw [show (P6V.rootOrder B).toDecidableEq = (inferInstance : DecidableEq (B →₀ ℝ)) from Subsingleton.elim _ _] at hh
    exact hh
  have hfilter : (∑ C ∈ (clusters χ).filter (fun C => E ⊆ C), f C) = ∑ C ∈ clusters χ, f C := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hn : ¬ E ⊆ C := fun h => hnot (Finset.mem_filter.mpr ⟨hC, h⟩)
    have hz : (∑ b ∈ C, if C.erase b = E then F1.sign C b else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      exact ite_eq_right (fun (h : C.erase b = E) => hn (h ▸ Finset.erase_subset b C))
    simp [f, term, hz]
  rw [← hfilter, ridge_labels hE hcard hD hD' hne
    (he ▸ Finset.erase_subset a D) (he' ▸ Finset.erase_subset a' D'), Finset.sum_pair hne] at hsum
  simpa only [f, term, sum_erase_coeff ha he, sum_erase_coeff ha' he', mul_comm (F1.sign D a),
    mul_comm (F1.sign D' a')] using hsum

theorem ridge_reflection {D E : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ)
    {a : B →₀ ℝ} (ha : a ∈ D) (he : D.erase a = E) :
    ∃ t : W, cs.IsReflection t ∧ ∀ u : W,
      (∀ b ∈ E, CoxeterSystem.geometricRepresentation cs u (lpt χ b) = lpt χ b) ↔ u = 1 ∨ u = t := by
  obtain ⟨t₀, htr, hfix⟩ := (F60.cluster_stab cs χ D (cluster_iff.mp hD).1 (cluster_iff.mp hD).2).2 a ha
  let k := χ.prod false
  let t := k * t₀ * k⁻¹
  have ht : cs.IsReflection t := by
    obtain ⟨w, i, h⟩ := htr
    refine ⟨k * w, i, ?_⟩
    change k * t₀ * k⁻¹ = _
    rw [h]
    group
  refine ⟨t, ht, fun u => ?_⟩
  have hErase (d : DecidableEq (B →₀ ℝ)) : @Finset.erase _ d D a = E := by
    convert he using 2
  have hfix' := hfix (k⁻¹ * u * k)
  rw [hErase] at hfix'
  have htransport : (∀ b ∈ E, CoxeterSystem.geometricRepresentation cs u (lpt χ b) = lpt χ b) ↔
      ∀ b ∈ E, CoxeterSystem.geometricRepresentation cs (k⁻¹ * u * k) (xv χ b) = xv χ b := by
    apply forall_congr'
    intro b
    apply forall_congr'
    intro _
    unfold lpt
    change CoxeterSystem.geometricRepresentation cs u (CoxeterSystem.geometricRepresentation cs k (xv χ b)) =
      CoxeterSystem.geometricRepresentation cs k (xv χ b) ↔ _
    simp only [F16.Glue.geometricRepresentation_mul_apply]
    constructor
    · intro hb
      rw [hb, F16.Glue.geometricRepresentation_inv_apply_apply]
    · intro hb
      have hh := congrArg (CoxeterSystem.geometricRepresentation cs k) hb
      rwa [F16.Glue.geometricRepresentation_apply_inv_apply] at hh
  rw [htransport, hfix']
  constructor
  · rintro (h | h)
    · left
      calc
        u = k * (k⁻¹ * u * k) * k⁻¹ := by group
        _ = 1 := by rw [h]; group
    · right
      calc
        u = k * (k⁻¹ * u * k) * k⁻¹ := by group
        _ = t := by rw [h]
  · rintro (rfl | rfl)
    · left; group
    · right; dsimp [t]; group

theorem cfacet_subset {E D : Finset (B →₀ ℝ)} {z w : W} :
    cfacet χ E z ⊆ cfacet χ D w ↔ E ⊆ D ∧ Set.EqOn (vtx χ z) (vtx χ w) E := by
  constructor
  · intro h
    have h' (a : B →₀ ℝ) (ha : a ∈ E) : a ∈ D ∧ vtx χ z a = vtx χ w a := by
      obtain ⟨b, hb, hv⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem (vtx χ z) ha))
      have hba : b = a := congrArg CPFVtx.root hv
      subst b
      exact ⟨hb, hv.symm⟩
    exact ⟨fun {_} ha => (h' _ ha).1, fun _ ha => (h' _ ha).2⟩
  · rintro ⟨hsub, heq⟩ v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [heq ha]
    exact Finset.mem_image_of_mem _ (hsub ha)

theorem ridge_sheets {E : Finset (B →₀ ℝ)} {t : W}
    (hf : ∀ u : W, (∀ b ∈ E, CoxeterSystem.geometricRepresentation cs u (lpt χ b) = lpt χ b) ↔
      u = 1 ∨ u = t) (z w : W) : Set.EqOn (vtx χ z) (vtx χ w) E ↔ w = z ∨ w = z * t := by
  have hsub : Set.EqOn (vtx χ z) (vtx χ w) E ↔
      ∀ b ∈ E, CoxeterSystem.geometricRepresentation cs (z⁻¹ * w) (lpt χ b) = lpt χ b := by
    constructor
    · intro h b hb
      have he := congrArg CPFVtx.pt (h hb)
      change CoxeterSystem.geometricRepresentation cs z (lpt χ b) =
        CoxeterSystem.geometricRepresentation cs w (lpt χ b) at he
      rw [F16.Glue.geometricRepresentation_mul_apply, ← he, F16.Glue.geometricRepresentation_inv_apply_apply]
    · intro h b hb
      have he := congrArg (CoxeterSystem.geometricRepresentation cs z) (h b hb)
      rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_apply_inv_apply] at he
      change CPFVtx.mk b _ = CPFVtx.mk b _
      rw [he]
  rw [hsub, hf]
  constructor
  · rintro (h | h)
    · left; rw [← mul_inv_cancel_left z w, h, mul_one]
    · right; rw [← mul_inv_cancel_left z w, h]
  · rintro (rfl | rfl) <;> simp

theorem lk_ridge_pair (hirr : IsIrreducible M)  (o : Finset (B →₀ ℝ) → ℤ)
    {D D' : Finset (B →₀ ℝ)} (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ)
    {r : B →₀ ℝ} (hw : IsWall χ D D' r) {t : W} (ht : IsRootReflection cs r t)
    (z : W) (s : Finset (CPFVtx B)) :
    LKc χ o D z s + LKc χ o D (z * t) s = LKc χ o D' z s + LKc χ o D' (z * t) s := by
  have hti : t⁻¹ = t := (show cs.IsReflection t from by obtain ⟨w, i, _, h⟩ := ht; exact ⟨w, i, h⟩).inv
  have htt : t * t = 1 := by
    calc
      t * t = t * t⁻¹ := congrArg (t * ·) hti.symm
      _ = 1 := mul_inv_cancel t
  unfold LKc
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨ρ, hρ⟩ := partner_exists hirr hC hD
  obtain ⟨ρ', hρ'⟩ := partner_exists hirr hC hD'
  have agree (a : B →₀ ℝ) (ha : a ∈ D) (ha' : a ∈ D') :
      F16.CoxeterSystem.geometricRepresentation cs ρ (P6V.lpt χ a) =
        F16.CoxeterSystem.geometricRepresentation cs ρ' (P6V.lpt χ a) := by
    apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
    intro b hb
    exact (F16.Glue.geometricForm_comm _ _).trans
      (((hρ b hb a ha).trans (hρ' b hb a ha').symm).trans (F16.Glue.geometricForm_comm _ _))
  have hc : ρ⁻¹ * ρ' = 1 ∨ IsRootReflection cs r (ρ⁻¹ * ρ') := by
    apply HXP6S3Aux.wall_stabilizer hD hw
    intro a ha
    obtain ⟨haD, haD'⟩ : a ∈ D ∧ a ∈ D' := by simpa only [Finset.mem_inter] using ha
    rw [F16.Glue.geometricRepresentation_mul_apply, ← agree a haD haD',
      F16.Glue.geometricRepresentation_inv_apply_apply]
  have hh : ρ' = ρ ∨ ρ' = ρ * t := by
    rcases hc with h | h
    · exact Or.inl (inv_mul_eq_one.mp h).symm
    · have hu := ((F16.Glue.rootReflection_bijective cs).1 r hw.2.2.1).unique h ht
      exact Or.inr (by rw [← hu, mul_inv_cancel_left])
  rw [lk_sheet hirr o hC hD hρ, lk_sheet hirr o hC hD hρ,
    lk_sheet hirr o hC hD' hρ', lk_sheet hirr o hC hD' hρ']
  rcases hh with h | h
  · simp only [h]
  · rw [h, mul_inv_rev, hti, ← mul_assoc z t ρ⁻¹, ← mul_assoc (z * t) t ρ⁻¹, mul_assoc z t t, htt, mul_one, add_comm]

theorem cob_at_ridge (hirr : IsIrreducible M)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    {E : Finset (B →₀ ℝ)} (hE : E ∈ gammaC χ) (hcard : E.card + 1 = Fintype.card B)
    (z : W) (s : Finset (CPFVtx B)) :
    Phi χ o (cob (fun r => if r = cfacet χ E z then 1 else 0)) s = 0 := by
  letI : Fintype W := Fintype.ofFinite W
  obtain ⟨D, hD, D', hD', hne, hDD⟩ := ridge_clusters hE hcard
  have hED : E ⊆ D := hDD ▸ Finset.inter_subset_left
  have hED' : E ⊆ D' := hDD ▸ Finset.inter_subset_right
  obtain ⟨a, ha, he⟩ := exists_erase hED (hcard.trans (cluster_iff.mp hD).2.symm)
  obtain ⟨a', ha', he'⟩ := exists_erase hED' (hcard.trans (cluster_iff.mp hD').2.symm)
  obtain ⟨t, ht, hfix⟩ := ridge_reflection hD ha he
  obtain ⟨r, ⟨hr, hrt⟩, _⟩ := (F16.Glue.rootReflection_bijective cs).2 t ht
  have hmember (b : B →₀ ℝ) : b ∈ E ↔ b ∈ D ∧ b ∈ D' := by
    rw [← hDD, Finset.mem_inter]
  have hInter (d : DecidableEq (B →₀ ℝ)) : (letI := d; D ∩ D') = E := by
    ext b
    exact (@Finset.mem_inter _ d b D D').trans (hmember b).symm
  have hw : IsWall χ D D' r := by
    refine ⟨hne, by rw [hInter, hcard, (cluster_iff.mp hD).2], hr, ?_⟩
    rw [hInter]
    intro b hb
    have hh := (hfix t).mpr (Or.inr rfl) b hb
    rw [F73.RootApi.rootRefl_eq_of_isRootReflection cs hrt] at hh
    rw [F16.Glue.geometricForm_comm]
    exact (F73.RootApi.rootRefl_fix_iff cs (F73.RootApi.mem_positiveRoots_iff cs _ |>.mp hr).1 _).mp hh
  have hzt : z ≠ z * t := fun h => (F60.StabFacAux.isReflection_ne_one cs ht)
    (mul_left_cancel (show z * t = z * 1 by simpa using h.symm))
  have hzEq (w : W) (hz : w = z ∨ w = z * t) : Set.EqOn (vtx χ z) (vtx χ w) E :=
    (ridge_sheets hfix z w).mpr hz
  let δ (r : Finset (CPFVtx B)) : ℤ := if r = cfacet χ E z then 1 else 0
  let term (C : Finset (B →₀ ℝ)) (w : W) :=
    o C * osign χ C w * cob δ (cfacet χ C w) * LKc χ o C w s
  have term_eq (C : Finset (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ C) (heC : C.erase b = E)
      (w : W) (hw : w = z ∨ w = z * t) :
      term C w = (o C * F1.sign C b) * invSign (vtx χ z) E * LKc χ o C w s := by
    have hface : cfacet χ E w = cfacet χ E z := by
      unfold cfacet
      exact Finset.image_congr (hzEq w hw).symm
    have herase : (cfacet χ C w).erase (vtx χ w b) = cfacet χ E z := by
      calc
        _ = (C.erase b).image (vtx χ w) := (image_erase_of_injOn (vtx_inj w).injOn hb).symm
        _ = cfacet χ E w := congrArg (fun t => t.image (vtx χ w)) heC
        _ = _ := hface
    have hδ : cob δ (cfacet χ C w) = F1.sign (cfacet χ C w) (vtx χ w b) := by
      simp only [cob, δ, mul_ite, mul_one, mul_zero]
      have hm : vtx χ w b ∈ cfacet χ C w := Finset.mem_image_of_mem _ hb
      have heq (d : DecidableEq (CPFVtx B)) : @Finset.erase _ d (cfacet χ C w) (vtx χ w b) = cfacet χ E z := by
        convert herase using 2
      rw [Finset.sum_eq_single_of_mem (vtx χ w b) hm]
      · rw [ite_eq_left (heq _)]
      · intro v _ hn
        apply ite_eq_right
        intro h
        have hx : vtx χ w b ∈ (cfacet χ C w).erase v := Finset.mem_erase.mpr ⟨Ne.symm hn, hm⟩
        have h' : (cfacet χ C w).erase v = cfacet χ E z := by convert h using 2
        rw [h', ← herase] at hx
        exact Finset.notMem_erase _ _ hx
    have hsign := invSign_erase (vtx_inj (χ := χ) w).injOn hb
    change osign χ C w * F1.sign (cfacet χ C w) (vtx χ w b) = _ at hsign
    have heC' : @Finset.erase _ (P6V.rootOrder B).toDecidableEq C b = E := by
      rw [show (P6V.rootOrder B).toDecidableEq = (inferInstance : DecidableEq (B →₀ ℝ)) from
        Subsingleton.elim _ _]
      exact heC
    rw [heC', invSign_congr (hzEq w hw).symm] at hsign
    unfold term
    rw [hδ, mul_assoc (o C), hsign, ← mul_assoc]
  have hoff (p : Finset (B →₀ ℝ) × W) (hp : p ∈ clusters χ ×ˢ (Finset.univ : Finset W))
      (hn : p ∉ ({D, D'} : Finset (Finset (B →₀ ℝ))) ×ˢ ({z, z * t} : Finset W)) :
      term p.1 p.2 = 0 := by
    have hsub : ¬ cfacet χ E z ⊆ cfacet χ p.1 p.2 := by
      intro hh
      obtain ⟨h, heq⟩ := cfacet_subset.mp hh
      apply hn
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · rw [← ridge_labels hE hcard hD hD' hne hED hED']
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, h⟩
      · simpa using (ridge_sheets hfix z p.2).mp heq
    have hz : cob δ (cfacet χ p.1 p.2) = 0 := by
      unfold cob
      apply Finset.sum_eq_zero
      intro v _
      have hn' : (cfacet χ p.1 p.2).erase v ≠ cfacet χ E z := fun h =>
        hsub (h ▸ Finset.erase_subset _ _)
      simp [δ, hn']
    simp [term, hz]
  change (∑ C ∈ clusters χ, ∑ w : W, term C w) = 0
  rw [← Finset.sum_product' _ _ term]
  have hsub : ({D, D'} : Finset (Finset (B →₀ ℝ))) ×ˢ ({z, z * t} : Finset W) ⊆
      clusters χ ×ˢ (Finset.univ : Finset W) := by
    intro p hp
    apply Finset.mem_product.mpr
    have hh := (Finset.mem_product.mp hp).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    exact ⟨hh.elim (fun h => h.symm ▸ hD) (fun h => h.symm ▸ hD'), Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub hoff, Finset.sum_product', Finset.sum_pair hne]
  simp only [Finset.sum_pair hzt, term_eq D a ha he z (Or.inl rfl), term_eq D a ha he (z * t) (Or.inr rfl),
    term_eq D' a' ha' he' z (Or.inl rfl), term_eq D' a' ha' he' (z * t) (Or.inr rfl)]
  rw [← mul_add, ← mul_add, lk_ridge_pair hirr o hD hD' hw hrt]
  rw [← add_mul, ← add_mul, ridge_opposite ho hE hcard hD hD' hne ha ha' he he', zero_mul, zero_mul]

theorem phi_cob (hirr : IsIrreducible M)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)) :
    Phi χ o (cob ψ) s = 0 := by
  let T := faces (cpf cs χ) ((Fintype.card B : ℤ) - 2)
  letI : Fintype W := Fintype.ofFinite W
  have hexpand (D : Finset (B →₀ ℝ)) (hD : D ∈ clusters χ) (z : W) :
      cob ψ (cfacet χ D z) = ∑ r ∈ T, ψ r * cob (fun v => if v = r then 1 else 0) (cfacet χ D z) := by
    have hh (v : CPFVtx B) (hv : v ∈ cfacet χ D z) : (cfacet χ D z).erase v ∈ T := by
      apply F1.Glue.mem_faces_iff.mpr
      have hs := (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hD z)).1
      refine ⟨(F16.cpf_isComplex cs χ).2 _ hs _ (Finset.erase_subset _ _), ?_⟩
      have hc := Finset.card_erase_add_one hv
      rw [cfacet_card, (cluster_iff.mp hD).2] at hc
      omega
    unfold cob
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.sum_eq_single_of_mem ((cfacet χ D z).erase v) (hh v hv)]
    · simp
      ring
    · intro r _ hr
      simp [Ne.symm hr]
  unfold Phi
  calc
    _ = ∑ D ∈ clusters χ, ∑ z : W, ∑ r ∈ T, ψ r *
        ((o D * osign χ D z * cob (fun v => if v = r then 1 else 0) (cfacet χ D z)) * LKc χ o D z s) := by
      refine Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun z _ => ?_
      rw [hexpand D hD z, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ r ∈ T, ψ r * Phi χ o (cob (fun v => if v = r then 1 else 0)) s := by
      simp only [Phi, Finset.mul_sum]
      rw [Finset.sum_comm (s := T)]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      obtain ⟨hr, hcard⟩ := F1.Glue.mem_faces_iff.mp hr
      obtain ⟨E, hE, z, rfl⟩ := cpf_iff.mp hr
      rw [cfacet_card] at hcard
      rw [cob_at_ridge hirr ho hE (by omega), mul_zero]

end Ridges

section Reflections

private def reflColour : F16.Refl → Bool
  | .S => true
  | .SR => false

theorem fx_aut (hirr : IsIrreducible M) (F : F16.Refl) :
    F18.IsSimpAut (cpf cs χ) (Fx χ F) ∧
      ∀ v ∈ F16.verts (cpf cs χ), Fx χ F (Fx χ F v) = v := by
  cases F
  · have h := F44.JvS.jvS_amb cs hirr χ
    exact ⟨h.1, h.2.2⟩
  · have h := F44.JvSR.jvSR_amb cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ)
    exact ⟨h.1, h.2.2⟩

theorem fx_injOn (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) : Set.InjOn (Fx χ F) s :=
  (fx_aut hirr F (χ := χ)).1.1.injOn.mono (F16.cpf_face_subset_verts cs χ s hs)

theorem fx_top (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)}
    (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    s.image (Fx χ F) ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  obtain ⟨hs, hc⟩ := F1.Glue.mem_faces_iff.mp hs
  refine F1.Glue.mem_faces_iff.mpr ⟨((fx_aut hirr F (χ := χ)).1.2 s
    (F16.cpf_face_subset_verts cs χ s hs)).mp hs, ?_⟩
  rwa [Finset.card_image_of_injOn (fx_injOn hirr F hs)]

theorem fx_invol_face (hirr : IsIrreducible M) (F : F16.Refl) {s : Finset (CPFVtx B)}
    (hs : s ∈ cpf cs χ) : (s.image (Fx χ F)).image (Fx χ F) = s := by
  rw [Finset.image_image]
  calc
    _ = s.image id := Finset.image_congr fun v hv =>
      (fx_aut hirr F (χ := χ)).2 v (F16.cpf_face_subset_verts cs χ s hs hv)
    _ = _ := Finset.image_id

theorem fx_root (F : F16.Refl) (v : CPFVtx B) (hv : v.root ∈ aPos cs) :
    (Fx χ F v).root = F49.tauC χ (reflColour F) v.root := by
  cases F
  · exact (F49.BaseApi.tau_eq16 cs χ).1 v.root
  · exact (F49.BaseApi.tau_eq16 cs χ).2.2.1 v.root hv

theorem fx_labels (F : F16.Refl) {C C' : Finset (B →₀ ℝ)} {w w' : W}
    (hC : C ∈ clusters χ) (h : (cfacet χ C w).image (Fx χ F) = cfacet χ C' w') :
    C.image (F49.tauC χ (reflColour F)) = C' := by
  calc
    _ = ((cfacet χ C w).image (Fx χ F)).image CPFVtx.root := by
      symm
      simp only [cfacet, Finset.image_image]
      exact Finset.image_congr fun a ha => fx_root F (vtx χ w a)
        (((F16.CpfApi.mem_gammaC_iff χ C).mp (cluster_iff.mp hC).1).1 ha)
    _ = _ := by rw [h, cfacet_root]

theorem fx_osign (hirr : IsIrreducible M) (F : F16.Refl) {C C' : Finset (B →₀ ℝ)} {w w' : W}
    (hC : C ∈ clusters χ) (h : (cfacet χ C w).image (Fx χ F) = cfacet χ C' w') :
    osign χ C w * vsign (Fx χ F) (cfacet χ C w) =
      invSign (F49.tauC χ (reflColour F)) C * osign χ C' w' := by
  let f := F49.tauC χ (reflColour F)
  have hlabel : C.image f = C' := fx_labels F hC h
  have hcf := (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hC w)).1
  have heq : Set.EqOn (Fx χ F ∘ vtx χ w) (vtx χ w' ∘ f) C := by
    intro a ha
    have hm := Finset.mem_image_of_mem (Fx χ F) (Finset.mem_image_of_mem (vtx χ w) ha)
    change Fx χ F (vtx χ w a) ∈ (cfacet χ C w).image (Fx χ F) at hm
    rw [h] at hm
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm
    have hh : b = f a := (congrArg CPFVtx.root hb).trans (fx_root F (vtx χ w a)
      (((F16.CpfApi.mem_gammaC_iff χ C).mp (cluster_iff.mp hC).1).1 ha))
    exact (hh ▸ hb).symm
  have hf : Set.InjOn f C := by
    intro a ha b hb hab
    apply vtx_inj w
    apply fx_injOn hirr F hcf (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    exact (heq ha).trans ((congrArg (vtx χ w') hab).trans (heq hb).symm)
  change invSign (vtx χ w) C * invSign (Fx χ F) (C.image (vtx χ w)) = invSign f C * invSign (vtx χ w') C'
  rw [← invSign_comp (vtx_inj w).injOn (fx_injOn hirr F hcf), ← hlabel,
    ← invSign_comp hf (vtx_inj w').injOn, invSign_congr heq]

theorem sign_cases {a : ℤ} (h : a * a = 1) : a = 1 ∨ a = -1 := by
  have hz : (a - 1) * (a + 1) = 0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hz with h | h <;> omega

private def dsign (x : ℝ) : ℤ := if 0 < x then 1 else -1

theorem dsign_sq (x : ℝ) : dsign x * dsign x = 1 := by
  unfold dsign
  split <;> norm_num

theorem dsign_neg {x : ℝ} (hx : x ≠ 0) : dsign (-x) = -dsign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [dsign, h.not_gt, neg_pos.mpr h]
  · simp [dsign, h, (neg_lt_zero.mpr h).not_gt]

theorem dsign_mul {k : ℤ} (hk : k * k = 1) {x : ℝ} (hx : x ≠ 0) :
    dsign ((k : ℝ) * x) = k * dsign x := by
  rcases sign_cases hk with rfl | rfl
  · simp
  · simpa using dsign_neg hx

local notation "I" => Fin (Fintype.card B)

private def listedMatrix (χ : Bicolouring cs) (f : I → (B →₀ ℝ)) : Matrix B B ℝ :=
  Matrix.of fun i j => TWU.lamV χ (f (Fintype.equivFin B j)) i

private def listEquiv {C : Finset (B →₀ ℝ)} {f : I → (B →₀ ℝ)}
    (hf : Function.Injective f) (hC : Finset.univ.image f = C) : I ≃ C :=
  Equiv.ofBijective (fun i => ⟨f i, hC ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hC.symm ▸ ha)
      exact ⟨i, Subtype.ext hi⟩⟩

theorem listed_det_ne {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {f : I → (B →₀ ℝ)} (hf : Function.Injective f) (hr : Finset.univ.image f = C) :
    (listedMatrix χ f).det ≠ 0 := by
  let e := (Fintype.equivFin B).trans (listEquiv hf hr)
  have hli := (HXP1L34Aux.face_independent χ (cluster_iff.mp hC).1).comp e e.injective
  have hcols : LinearIndependent ℝ (listedMatrix χ f).col := by
    have h := hli.map' (Finsupp.lcoeFun : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ))
      (LinearMap.ker_eq_bot.mpr fun _ _ h => Finsupp.ext fun a => congrFun h a)
    exact h
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_col_iff_isUnit.mp hcols)).ne_zero

theorem sign_perm_univ {n : ℕ} (p : Equiv.Perm (Fin n)) :
    invSign p Finset.univ = (Equiv.Perm.sign p : ℤ) := by
  let U : Finset (Fin n) := Finset.univ
  have hU : U.card = n := by simp [U]
  have hI : U.image p = U := Finset.image_univ_of_surjective p.surjective
  have hId : (U.orderEmbOfFin hU : Fin n → Fin n) = id :=
    (Finset.orderEmbOfFin_unique hU (fun _ => Finset.mem_univ _) strictMono_id).symm
  have hId' : ((U.image p).orderEmbOfFin ((Finset.card_image_of_injOn p.injective.injOn).trans hU) :
      Fin n → Fin n) = id := by
    simpa only [hI] using hId
  rw [invSign_eq_perm U p p.injective.injOn hU]
  have he : sortPerm U p p.injective.injOn hU = p := by
    apply Equiv.ext
    intro i
    have h := sortPerm_apply U p p.injective.injOn hU i
    change (((U.image p).orderEmbOfFin _ : Fin n → Fin n) _) = p ((U.orderEmbOfFin hU : Fin n → Fin n) i) at h
    rw [hId, hId'] at h
    exact h
  rw [he]

theorem listed_det_perm (p : Equiv.Perm I) (f : I → (B →₀ ℝ)) :
    (listedMatrix χ (f ∘ p)).det = ((invSign p Finset.univ : ℤ) : ℝ) * (listedMatrix χ f).det := by
  let q := (Fintype.equivFin B).symm.permCongr p
  have h : (listedMatrix χ f).submatrix id q = listedMatrix χ (f ∘ p) := by
    ext i j
    simp [q, listedMatrix, Matrix.submatrix_apply]
  rw [← h, Matrix.det_permute', sign_perm_univ, Equiv.Perm.sign_permCongr]

private def clusterOrientation (χ : Bicolouring cs) (o : Finset (B →₀ ℝ) → ℤ) (C : Finset (B →₀ ℝ)) : ℤ :=
  if h : C.card = Fintype.card B then
    o C * invSign (C.orderEmbOfFin h) Finset.univ * dsign (listedMatrix χ (C.orderEmbOfFin h)).det
  else 0

theorem orientation_listing (o : Finset (B →₀ ℝ) → ℤ) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) {f : I → (B →₀ ℝ)} (hf : Function.Injective f) (himage : Finset.univ.image f = C) :
    clusterOrientation χ o C = o C * invSign f Finset.univ * dsign (listedMatrix χ f).det := by
  have hc := (cluster_iff.mp hC).2
  let g := C.orderEmbOfFin hc
  have hg : Finset.univ.image g = C := image_order_list C hc
  let p := (listEquiv hf himage).trans (listEquiv g.injective hg).symm
  have hp : g ∘ p = f := by
    funext i
    exact congrArg Subtype.val ((listEquiv g.injective hg).apply_symm_apply (listEquiv hf himage i))
  have hpar := invSign_comp (s := Finset.univ) (f := p) (g := g) p.injective.injOn g.injective.injOn
  rw [Finset.image_univ_of_surjective p.surjective, hp] at hpar
  unfold clusterOrientation
  rw [dite_eq_left hc]
  change _ * invSign g Finset.univ * dsign (listedMatrix χ g).det = _
  rw [← hp, listed_det_perm, dsign_mul (invSign_sq _ _) (listed_det_ne hC g.injective hg), hp, hpar]
  calc
    _ = (invSign p Finset.univ * invSign p Finset.univ) *
          (o C * invSign g Finset.univ * dsign (listedMatrix χ g).det) := by rw [invSign_sq, one_mul]
    _ = _ := by ring

theorem orientation_across (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {D D' : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ) (hc : (D ∩ D').card + 1 = Fintype.card B) :
    clusterOrientation χ o D = clusterOrientation χ o D' := by
  let E := D ∩ D'
  have hne : D ≠ D' := by
    intro h
    subst D'
    rw [Finset.inter_self, (cluster_iff.mp hD).2] at hc
    omega
  have hE := (F16.gammaC_isComplex cs χ).2 D (cluster_iff.mp hD).1 E Finset.inter_subset_left
  obtain ⟨a, ha, he⟩ := exists_erase (show E ⊆ D from Finset.inter_subset_left) (hc.trans (cluster_iff.mp hD).2.symm)
  obtain ⟨a', ha', he'⟩ := exists_erase (show E ⊆ D' from Finset.inter_subset_right) (hc.trans (cluster_iff.mp hD').2.symm)
  have haE : a ∉ E := he ▸ Finset.notMem_erase a D
  have ha'E : a' ∉ E := he' ▸ Finset.notMem_erase a' D'
  let f := D.orderEmbOfFin (cluster_iff.mp hD).2
  have hf : Finset.univ.image f = D := image_order_list D _
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hf.symm ▸ ha)
  let g := Function.update (⇑f) i a'
  let U : Finset I := Finset.univ
  have hiU : i ∈ U := Finset.mem_univ _
  have hgi : g i = a' := Function.update_self _ _ _
  have hfg : Set.EqOn g f (U.erase i) := fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have huf : (U.erase i).image f = E := by
    rw [image_erase_of_injOn f.injective.injOn hiU, hf, hi, he]
  have hug : (U.erase i).image g = E := (Finset.image_congr hfg).trans huf
  have hg : U.image g = D' := by
    calc
      _ = (insert i (U.erase i)).image g := congrArg (fun t => t.image g) (Finset.insert_erase hiU).symm
      _ = insert a' E := by rw [Finset.image_insert, hgi, hug]
      _ = _ := by rw [← he', Finset.insert_erase ha']
  have hginj : Function.Injective g := by
    have h : Set.InjOn g U := Finset.injOn_of_card_image_eq (by rw [hg, (cluster_iff.mp hD').2]; simp [U])
    exact fun _ _ hfg => h (Finset.mem_univ _) (Finset.mem_univ _) hfg
  let e := Fintype.equivFin B
  have hdet : (listedMatrix χ f).det * (listedMatrix χ g).det < 0 := by
    have hai : f (e (e.symm i)) ∈ D \ D' := by
      rw [Equiv.apply_symm_apply, hi]
      exact Finset.mem_sdiff.mpr ⟨ha, fun h => haE (Finset.mem_inter.mpr ⟨ha, h⟩)⟩
    have hother (j : B) (hj : j ≠ e.symm i) : f (e j) ∈ E := by
      rw [← huf]
      exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => hj (by simpa using congrArg e.symm h), Finset.mem_univ _⟩)
    have ha'' : a' ∈ D' \ D := Finset.mem_sdiff.mpr ⟨ha', fun h => ha'E (Finset.mem_inter.mpr ⟨h, ha'⟩)⟩
    have hh := (P6RDG.unitProof_P6RDG B W M cs hirr hn χ D D'
      (cluster_iff.mp hD).1 (cluster_iff.mp hD).2 (cluster_iff.mp hD').1 (cluster_iff.mp hD').2 hc).2
      (e.symm i) (f ∘ e) (f.injective.comp e.injective) hai hother a' ha''
    have heq : Function.update (⇑f ∘ ⇑e) (e.symm i) a' = g ∘ e := by
      funext j
      by_cases hj : j = e.symm i
      · subst j; simp [g]
      · have hj' : e j ≠ i := fun h => hj (by simpa using congrArg e.symm h)
        simp [g, Function.update_of_ne hj, Function.update_of_ne hj']
    rwa [heq] at hh
  have hds : dsign (listedMatrix χ g).det = -dsign (listedMatrix χ f).det := by
    rcases mul_neg_iff.mp hdet with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [dsign, h, h'.not_gt]
    · simp [dsign, h.not_gt, h']
  have hpar (l : I → (B →₀ ℝ)) (hl : Function.Injective l) {C : Finset (B →₀ ℝ)}
      (hC : U.image l = C) (b : B →₀ ℝ) (hb : l i = b) :
      o C * invSign l U = o C * F1.sign C b * (F1.sign U i * invSign l (U.erase i)) := by
    have hh := invSign_erase hl.injOn hiU
    have hC' : @Finset.image _ _ (P6V.rootOrder B).toDecidableEq l U = C := by convert hC using 2
    rw [hC', hb] at hh
    calc
      _ = (o C * invSign l U) * (F1.sign C b * F1.sign C b) := by rw [F1.Chain.sign_mul_self, mul_one]
      _ = _ := by rw [← hh]; ring
  rw [orientation_listing o hD f.injective hf, orientation_listing o hD' hginj hg,
    hpar f f.injective hf a hi, hpar g hginj hg a' hgi, invSign_congr hfg, hds]
  have ho' := ridge_opposite ho hE hc hD hD' hne ha ha' he he'
  have hneg : o D * F1.sign D a = -(o D' * F1.sign D' a') := by omega
  rw [hneg]
  ring

theorem orientation_connected (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {C D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) : clusterOrientation χ o C = clusterOrientation χ o D := by
  have hh := F60.gamma_strongConn cs χ C (cluster_iff.mp hC).1 D (cluster_iff.mp hD).1
    (cluster_iff.mp hC).2 (cluster_iff.mp hD).2
  clear hC hD
  induction hh with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hA, hA', hAc, hAc', h⟩ := h
    apply ih.trans
    apply orientation_across hirr hn ho (cluster_iff.mpr ⟨hA, hAc⟩) (cluster_iff.mpr ⟨hA', hAc'⟩)
    convert h using 4
    exact congrArg (fun d : DecidableEq (B →₀ ℝ) => @Finset.instInter _ d) (Subsingleton.elim _ _)

theorem deg_sq (F : F16.Refl) : degF χ F * degF χ F = 1 := by
  unfold degF
  rw [← mul_pow]
  norm_num

theorem deg_mul (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) :
    degF χ Refl.S * degF χ Refl.SR = (-1) ^ Fintype.card B := by
  exact_mod_cast (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).2

theorem fx_orientation (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (F : F16.Refl)
    {C C' : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) (w w' : W)
    (h : (cfacet χ C w).image (Fx χ F) = cfacet χ C' w') :
    o C * osign χ C w * vsign (Fx χ F) (cfacet χ C w) = degF χ F * (o C' * osign χ C' w') := by
  let f := C.orderEmbOfFin (cluster_iff.mp hC).2
  let t := F49.tauC χ (reflColour F)
  have hf : Finset.univ.image f = C := image_order_list C _
  have hCt : C.image t = C' := fx_labels F hC h
  have hdeg := (P6DEG.unitProof_P6DEG B W M cs hirr hn χ).1 (reflColour F)
  have ht : Set.InjOn t C := hdeg.2.1.mono ((F16.CpfApi.mem_gammaC_iff χ C).mp (cluster_iff.mp hC).1).1
  have htf : Function.Injective (t ∘ f) := fun i j h => f.injective (ht
    (Finset.orderEmbOfFin_mem C _ i) (Finset.orderEmbOfFin_mem C _ j) h)
  have him : Finset.univ.image (t ∘ f) = C' := by rw [← Finset.image_image, hf, hCt]
  have hr := orientation_connected hirr hn ho hC hC'
  rw [orientation_listing o hC f.injective hf, orientation_listing o hC' htf him] at hr
  have hsign := invSign_comp (s := Finset.univ) (f := f) (g := t) f.injective.injOn (hf.symm ▸ ht)
  rw [hf] at hsign
  let σ : B ≃ C := (Fintype.equivFin B).trans (listEquiv f.injective hf)
  have hσ (j : B) : (σ j : B →₀ ℝ) = f (Fintype.equivFin B j) := rfl
  have hdet := hdeg.2.2.2 C (cluster_iff.mp hC).1 (cluster_iff.mp hC).2 σ
  have hdet' : (listedMatrix χ (t ∘ f)).det = (degF χ F : ℝ) * (listedMatrix χ f).det := by
    have hm : (Matrix.of fun (i j : B) => TWU.lamV χ (t (σ j : B →₀ ℝ)) i) = listedMatrix χ (t ∘ f) := by
      ext i j
      simp [hσ, listedMatrix]
    have hm' : (Matrix.of fun (i j : B) => TWU.lamV χ (σ j : B →₀ ℝ) i) = listedMatrix χ f := by
      ext i j
      simp [hσ, listedMatrix]
    have hcast : (degF χ F : ℝ) = (-1 : ℝ) ^ (Finset.univ.filter fun j => χ.colour j = reflColour F).card := by
      cases F <;> simp only [degF, reflColour, Int.cast_pow, Int.cast_neg, Int.cast_one] <;>
        apply congrArg (fun n : ℕ => (-1 : ℝ) ^ n) <;>
        apply congrArg Finset.card <;>
        exact @Finset.filter_congr_decidable B Finset.univ _ _ _
    change (Matrix.of fun (i j : B) => TWU.lamV χ (t (σ j : B →₀ ℝ)) i).det = _ at hdet
    rw [hm, hm'] at hdet
    rwa [hcast]
  rw [hsign, hdet', dsign_mul (deg_sq F) (listed_det_ne hC f.injective hf)] at hr
  have hr' : o C = o C' * invSign t C * degF χ F := by
    let a := invSign f Finset.univ
    let b := dsign (listedMatrix χ f).det
    have h₁ : a * a = 1 := invSign_sq _ _
    have h₂ : b * b = 1 := dsign_sq _
    change o C * a * b = o C' * (a * invSign t C) * (degF χ F * b) at hr
    calc
      o C = (o C * a * b) * (a * b) := by
        calc
          _ = o C * (a * a) * (b * b) := by rw [h₁, h₂, mul_one, mul_one]
          _ = _ := by ring
      _ = (o C' * (a * invSign t C) * (degF χ F * b)) * (a * b) := by rw [hr]
      _ = _ := by
        calc
          _ = (a * a) * (b * b) * (o C' * invSign t C * degF χ F) := by ring
          _ = _ := by rw [h₁, h₂, one_mul, one_mul]
  have hrel : o C * invSign t C = degF χ F * o C' := by
    rw [hr']
    calc
      _ = (invSign t C * invSign t C) * (degF χ F * o C') := by ring
      _ = _ := by rw [invSign_sq, one_mul]
  rw [mul_assoc, fx_osign hirr F hC h, ← mul_assoc, hrel, mul_assoc]

theorem joined_reflect_iff (hirr : IsIrreducible M)
    {C C' D D' : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ)
    (hD : D ∈ clusters χ) (hD' : D' ∈ clusters χ) {w w' z z' : W}
    (hS : (cfacet χ C w).image (Fx χ Refl.S) = cfacet χ C' w')
    (hSR : (cfacet χ D z).image (Fx χ Refl.SR) = cfacet χ D' z') :
    joinedAt χ C w D z ↔ joinedAt χ C' w' D' z' := by
  rw [← bridge C D w z, ← bridge C' D' w' z']
  have hJ := P6S1.unitProof_P6S1 B W M cs hirr χ
  constructor
  · intro h
    simpa only [hS, hSR] using (hJ _ (cfacet_mem_facets hC w) _ (cfacet_mem_facets hD z) h).1
  · intro h
    have hh := (hJ _ (cfacet_mem_facets hC' w') _ (cfacet_mem_facets hD' z') h).1
    rw [← hS, ← hSR, fx_invol_face hirr Refl.S (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hC w)).1,
      fx_invol_face hirr Refl.SR (F1.Glue.mem_faces_iff.mp (cfacet_mem_top hD z)).1] at hh
    exact hh

theorem lk_reflect (hirr : IsIrreducible M)  (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) {D D' : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (z : W) (hD' : D' ∈ clusters χ) (z' : W)
    (hSR : (cfacet χ D z).image (Fx χ Refl.SR) = cfacet χ D' z')
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    vsign (Fx χ Refl.S) s * LKc χ o D z s = degF χ Refl.S * LKc χ o D' z' (s.image (Fx χ Refl.S)) := by
  obtain ⟨C, hC, w, rfl⟩ := top_cfacet hs
  obtain ⟨C', hC', w', hS⟩ := top_cfacet (fx_top hirr Refl.S hs)
  have hj := joined_reflect_iff hirr hC hC' hD hD' hS.symm hSR
  rw [← hS, lk_at hirr o hC hD, lk_at hirr o hC' hD', hj]
  split_ifs
  · rw [mul_comm (vsign (Fx χ Refl.S) (cfacet χ C w))]
    exact fx_orientation hirr hn ho Refl.S hC hC' w w' hS.symm
  · simp

theorem phi_reflect (hirr : IsIrreducible M)  (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (Fx χ Refl.SR)) = vsign (Fx χ Refl.SR) s * φ s)
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    Phi χ o φ' (s.image (Fx χ Refl.S)) = (-1) ^ Fintype.card B * (vsign (Fx χ Refl.S) s * Phi χ o φ s) := by
  letI : Fintype W := Fintype.ofFinite W
  let P := clusters χ ×ˢ (Finset.univ : Finset W)
  let top (p : Finset (B →₀ ℝ) × W) := cfacet χ p.1 p.2
  let term (ψ : Finset (CPFVtx B) → ℤ) (u : Finset (CPFVtx B)) (p : Finset (B →₀ ℝ) × W) :=
    (o p.1 * osign χ p.1 p.2 * ψ (top p)) * LKc χ o p.1 p.2 u
  have reached (p : Finset (B →₀ ℝ) × W) (hp : p ∈ P) :
      ∃ q ∈ P, (top p).image (Fx χ Refl.SR) = top q := by
    obtain ⟨C, hC, w, hw⟩ := top_cfacet (fx_top hirr Refl.SR
      (cfacet_mem_top (Finset.mem_product.mp hp).1 p.2))
    exact ⟨(C, w), Finset.mem_product.mpr ⟨hC, Finset.mem_univ _⟩, hw.symm⟩
  let f (p) (hp : p ∈ P) := (reached p hp).choose
  have fm (p) (hp : p ∈ P) : f p hp ∈ P := (reached p hp).choose_spec.1
  have fe (p) (hp : p ∈ P) : (top p).image (Fx χ Refl.SR) = top (f p hp) := (reached p hp).choose_spec.2
  have ff (p) (hp : p ∈ P) : f (f p hp) (fm p hp) = p := by
    have h := fe (f p hp) (fm p hp)
    rw [← fe p hp, fx_invol_face hirr Refl.SR
      (F1.Glue.mem_faces_iff.mp (cfacet_mem_top (Finset.mem_product.mp hp).1 p.2)).1] at h
    exact Prod.ext (cfacet_inj hirr (Finset.mem_product.mp hp).1 h).1
      (cfacet_inj hirr (Finset.mem_product.mp hp).1 h).2 |>.symm
  have hsum : Phi χ o φ s = ∑ p ∈ P, term φ s p := (Finset.sum_product' _ _ _).symm
  have hsum' : Phi χ o φ' (s.image (Fx χ Refl.S)) = ∑ p ∈ P, term φ' (s.image (Fx χ Refl.S)) p :=
    (Finset.sum_product' _ _ _).symm
  rw [hsum, hsum', Finset.mul_sum, Finset.mul_sum]
  symm
  refine Finset.sum_bij f fm ?_ ?_ ?_
  · intro p hp q hq h
    have e := congrArg (fun x : P => f x.1 x.2)
      (show (⟨f p hp, fm p hp⟩ : P) = ⟨f q hq, fm q hq⟩ from Subtype.ext h)
    exact (ff p hp).symm.trans (e.trans (ff q hq))
  · intro p hp
    exact ⟨f p hp, fm p hp, ff p hp⟩
  · intro p hp
    let q := f p hp
    have hp' := (Finset.mem_product.mp hp).1
    have hq' := (Finset.mem_product.mp (fm p hp)).1
    let a := o p.1 * osign χ p.1 p.2
    let b := o q.1 * osign χ q.1 q.2
    let c := vsign (Fx χ Refl.SR) (top p)
    let d := degF χ Refl.SR
    have hsig : a * c = d * b := fx_orientation hirr hn ho Refl.SR hp' hq' p.2 q.2 (fe p hp)
    have hc : c * c = 1 := invSign_sq _ _
    have hd : d * d = 1 := deg_sq Refl.SR
    have hh : b * c = d * a := by
      calc
        _ = d * (d * b) * c := by rw [← mul_assoc, hd, one_mul]
        _ = d * a * (c * c) := by rw [← hsig]; ring
        _ = _ := by rw [hc, mul_one]
    let l := LKc χ o p.1 p.2 s
    let l' := LKc χ o q.1 q.2 (s.image (Fx χ Refl.S))
    let v := vsign (Fx χ Refl.S) s
    let k := degF χ Refl.S
    have hL : v * l = k * l' := lk_reflect hirr hn ho hp' p.2 hq' q.2 (fe p hp) s hs
    have hk : k * k = 1 := deg_sq Refl.S
    have hl : l' = k * (v * l) := by rw [hL, ← mul_assoc, hk, one_mul]
    have hkd : k * d = (-1 : ℤ) ^ Fintype.card B := deg_mul hirr hn
    symm
    change (b * φ' (top q)) * l' = (-1) ^ Fintype.card B * (v * ((a * φ (top p)) * l))
    rw [← fe p hp, hφ _ (cfacet_mem_top hp' p.2), hl, ← hkd]
    change b * (c * φ (top p)) * (k * (v * l)) = _
    rw [← mul_assoc b c, hh]
    ring

theorem phi_act_reflect (hirr : IsIrreducible M)  (hn : 2 ≤ Fintype.card B)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (u : W) (φ φ' : Finset (CPFVtx B) → ℤ)
    (hφ : ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
      φ' (s.image (act cs u ∘ Fx χ Refl.SR)) = vsign (act cs u ∘ Fx χ Refl.SR) s * φ s)
    (s : Finset (CPFVtx B)) (hs : s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
    Phi χ o φ' (s.image (act cs u ∘ Fx χ Refl.S)) =
      (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ Refl.S) s * Phi χ o φ s) := by
  let ψ (t : Finset (CPFVtx B)) := vsign (act cs u) t * φ' (t.image (act cs u))
  have hsign (F : F16.Refl) {t : Finset (CPFVtx B)} (ht : t ∈ cpf cs χ) :
      vsign (act cs u ∘ Fx χ F) t = vsign (Fx χ F) t * vsign (act cs u) (t.image (Fx χ F)) :=
    invSign_comp (fx_injOn hirr F ht) (act_vertex_injective u).injOn
  have hψ (t : Finset (CPFVtx B)) (ht : t ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
      ψ (t.image (Fx χ Refl.SR)) = vsign (Fx χ Refl.SR) t * φ t := by
    have hk : vsign (act cs u) (t.image (Fx χ Refl.SR)) * vsign (act cs u) (t.image (Fx χ Refl.SR)) = 1 :=
      invSign_sq _ _
    unfold ψ
    rw [Finset.image_image, hφ t ht, hsign Refl.SR (F1.Glue.mem_faces_iff.mp ht).1]
    calc
      _ = (vsign (act cs u) (t.image (Fx χ Refl.SR)) * vsign (act cs u) (t.image (Fx χ Refl.SR))) *
        (vsign (Fx χ Refl.SR) t * φ t) := by ring
      _ = _ := by rw [hk, one_mul]
  have hact (t : Finset (CPFVtx B)) (_ : t ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1)) :
      φ' (t.image (act cs u)) = vsign (act cs u) t * ψ t := by
    unfold ψ
    rw [← mul_assoc, show vsign (act cs u) t * vsign (act cs u) t = 1 from invSign_sq _ _, one_mul]
  rw [← Finset.image_image, phi_act hirr o u ψ φ' hact _ (fx_top hirr Refl.S hs),
    phi_reflect hirr hn ho φ ψ hψ s hs, hsign Refl.S (F1.Glue.mem_faces_iff.mp hs).1]
  ring

end Reflections

end Facets

end

end P6DIHLINK

open HXP6THAWAux F1 F16 P6THAW in
open private boundary_squared shellable_boundary_exact dualExt_cob_on_face dual_link_kernel phi_congr phi_cycle phi_onto from Library.MilnorTools.DualExtCobOnFace in
attribute [local instance] F16.CPFVtx.linearOrder in
theorem P6DIHLINK.thmA_of_span {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (hn : 2 ≤ Fintype.card B) (χ : Bicolouring cs)
    (o : Finset (B →₀ ℝ) → ℤ) (hor : P6V.IsTopCycle χ o) (hosign : ∀ C ∈ P6V.clusters χ, o C = 1 ∨ o C = -1)
    (hspan : ∀ c : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
        ∃ k : Finset (B →₀ ℝ) → W → ℤ,
          letI : Fintype W := Fintype.ofFinite W
          ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
            c s = ∑ D ∈ P6V.clusters χ, ∑ z : W, k D z * P6V.LKc χ o D z s) :
    (∀ φ : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => Phi χ o φ s.1) = 0) ∧
      (∀ φ : Finset (CPFVtx B) → ℤ,
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), Phi χ o φ s = 0) ↔
          ∃ ψ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), φ s = cob ψ s) ∧
      (∀ c : Finset (CPFVtx B) → ℤ,
        F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2) (fun s => c s.1) = 0 →
        ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1), c s = Phi χ o φ s) ∧
      (∀ (u : W) (φ φ' : Finset (CPFVtx B) → ℤ),
        (∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          φ' (s.image (act cs u ∘ Fx χ F16.Refl.SR)) = vsign (act cs u ∘ Fx χ F16.Refl.SR) s * φ s) →
        ∀ s ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
          Phi χ o φ' (s.image (act cs u ∘ Fx χ F16.Refl.S)) =
            (-1) ^ Fintype.card B * (vsign (act cs u ∘ Fx χ F16.Refl.S) s * Phi χ o φ s)) := by
  classical
  have hkill : ∀ (ψ : Finset (CPFVtx B) → ℤ) (s : Finset (CPFVtx B)), Phi χ o (cob ψ) s = 0 := by
    simpa only [P6THAW.Phi, P6THAW.cob, P6L43B.Phi, P6L43B.cob] using P6DIHLINK.phi_cob hirr hor
  have hequiv := P6DIHLINK.phi_act_reflect hirr hn hor
  simp only [P6L43B.Phi, P6L43B.vsign] at hequiv
  have hcycles := phi_cycle (χ := χ) o (fun D hD z => HXP6S4CAux.cycle_of_partner_exists hirr hD
    (fun C hC => HXP6S3Aux.partner_exists hirr hC hD) hor z)
  have honto (c : Finset (CPFVtx B) → ℤ)
      (hc : bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
        (fun s => c s.1) = 0) :
      ∃ φ : Finset (CPFVtx B) → ℤ, ∀ s ∈ faces (cpf cs χ) ((Fintype.card B : ℤ) - 1),
        c s = Phi χ o φ s := by
    obtain ⟨k, hk⟩ := hspan c hc
    exact phi_onto hirr o hosign k hk
  refine ⟨hcycles, ?_, honto, by simpa only [P6THAW.Phi, P6THAW.vsign] using hequiv⟩
  let X := cpf cs χ
  let m : ℤ := (Fintype.card B : ℤ) - 1
  let n : ℤ := (Fintype.card B : ℤ) - 2
  let d := bd X m n
  have hmn : m = n + 1 := by dsimp [m, n]; omega
  obtain ⟨hsh, hdim⟩ := CPFS.unitProof_CPFS.1 B W M cs hirr χ
  have hX : IsComplex X := F16.cpf_isComplex cs χ
  have hbelow : n < dim X := by
    change dim X + 1 = (Fintype.card B : ℤ) at hdim
    dsimp [n]
    omega
  have hex : LinearMap.range d = LinearMap.ker (bd X n (n - 1)) :=
    (F4.TopUct.range_bd_congr X m (n + 1) n hmn).trans (shellable_boundary_exact X hsh n hbelow)
  let F₀ : Cochains X m →ₗ[ℤ] Chains X m :=
    { toFun := fun p s => Phi χ o (F1.Bridge.dualExt X m p) s.1
      map_add' := fun a b => by
        funext s
        rw [map_add]
        simp only [Phi, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext s
        rw [map_smul]
        simp only [Phi, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        apply Finset.sum_congr rfl
        intro z _
        ring }
  let F : Cochains X m →ₗ[ℤ] LinearMap.ker d := F₀.codRestrict _ (fun p =>
    LinearMap.mem_ker.mpr (hcycles (F1.Bridge.dualExt X m p)))
  have F_eval (p : Cochains X m) (s : faces X m) :
      (F p).1 s = Phi χ o (F1.Bridge.dualExt X m p) s.1 := rfl
  have hcoords (φ : Finset (CPFVtx B) → ℤ) :
      Phi χ o (F1.Bridge.dualExt X m (F1.Bridge.ofCoord X m (fun s => φ s.1))) = Phi χ o φ := by
    apply phi_congr
    intro s hs
    rw [F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ hs, F1.Bridge.dcoord_ofCoord]
  have hsurj : Function.Surjective F := by
    intro c
    obtain ⟨φ, hφ⟩ := honto (F1.Bridge.extZ X m c.1) (by
      have hrestrict : (fun s : faces X m => F1.Bridge.extZ X m c.1 s.1) = c.1 := by
        funext s
        exact F1.Bridge.extZ_of_mem _ s.2
      rw [hrestrict]
      exact LinearMap.mem_ker.mp c.2)
    refine ⟨F1.Bridge.ofCoord X m (fun s => φ s.1), Subtype.ext (funext fun s => ?_)⟩
    rw [F_eval, hcoords, ← hφ s.1 s.2, F1.Bridge.extZ_of_mem _ s.2]
  have hdual (p : Cochains X n) (s : faces X m) :
      F1.Bridge.dualExt X m (d.dualMap p) s.1 = cob (F1.Bridge.dualExt X n p) s.1 :=
    dualExt_cob_on_face X hX m n hmn p s
  have hkillF (p : Cochains X n) : F (d.dualMap p) = 0 := by
    apply Subtype.ext
    funext s
    rw [F_eval, phi_congr (fun t ht => hdual p ⟨t, ht⟩)]
    exact hkill (F1.Bridge.dualExt X n p) s.1
  intro φ
  constructor
  · intro hφ
    let p := F1.Bridge.ofCoord X m (fun s => φ s.1)
    have hp : F p = 0 := by
      apply Subtype.ext
      funext s
      rw [F_eval, hcoords]
      exact hφ s.1 s.2
    obtain ⟨q, hq⟩ := (dual_link_kernel d (bd X n (n - 1)) hex F hsurj hkillF p).mp hp
    refine ⟨F1.Bridge.dualExt X n q, fun s hs => ?_⟩
    rw [← hdual q ⟨s, hs⟩, hq, F1.Bridge.dualExt_apply, F1.Bridge.extZ_of_mem _ hs]
    change φ s = F1.Bridge.dcoord X m (F1.Bridge.ofCoord X m (fun t => φ t.1)) ⟨s, hs⟩
    rw [F1.Bridge.dcoord_ofCoord]
  · rintro ⟨ψ, hψ⟩ s hs
    rw [phi_congr hψ]
    exact hkill ψ s

namespace P6DIHBR

open F16 P6V Classical

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

set_option linter.unusedSectionVars false

local notation "V2" => Fin 2 →₀ ℝ

variable {m : ℕ} {W : Type} [Group W] [Finite W]

/-- The labels of `I_2(m)` in cyclic order (column order). -/
structure Frame (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) where
  hm : 3 ≤ m
  w : Fin 2
  b : Fin 2
  hw : χ.colour w = false
  hb : χ.colour b = true
  L : ZMod (m + 2) → V2
  inj : Function.Injective L
  mem : ∀ x, L x ∈ aPos cs
  surj : ∀ a ∈ aPos cs, ∃ x, L x = a
  rot : ∀ x, Rphi χ (L x) = L (x + 2)
  zero : L 0 = -simpleRoot w
  one : L 1 = simpleRoot b
  neg : L (-1) = -simpleRoot b
  neg2 : L (-2) = simpleRoot w
  adj : ∀ x y, Compat χ (L x) (L y) ↔ y = x + 1 ∨ y = x - 1

variable {cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W} {χ : Bicolouring cs}

theorem exists_frame (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) :
    Nonempty (Frame cs χ) := by
  obtain ⟨w, hw⟩ := HXP5P91Aux.exists_colour hm cs χ false
  obtain ⟨b, hb⟩ := HXP5P91Aux.exists_colour hm cs χ true
  have hwb : w ≠ b := by rintro rfl; simp [hw] at hb
  obtain ⟨L, hinj, hmem, hsurj, hrot, hzero, hone, hneg⟩ := HXP5P91Aux.cycle_coordinates cs χ hm hw hb
  have hwhite : L (-2) = simpleRoot w := by
    apply (F44.Bridge.rphi_bijOn cs χ).injOn (hmem _) (F44.Vert.simpleRoot_mem_aPos cs w)
    rw [hrot, neg_add_cancel, hzero, F44.Vert.rphi_white χ hw]
  let P (x : ZMod (m + 2)) := ∀ y, Compat χ (L x) (L y) ↔ y = x + 1 ∨ y = x - 1
  have white : P 0 := by
    intro y
    rw [hzero, HXP5P91Aux.neighbours_negative cs χ hm hwb (hmem y), ← hneg, ← hone, hinj.eq_iff, hinj.eq_iff]
    simp
  have black : P (-1) := by
    intro y
    rw [hneg, HXP5P91Aux.neighbours_negative cs χ hm hwb.symm (hmem y), ← hzero, ← hwhite,
      hinj.eq_iff, hinj.eq_iff, show (-1 : ZMod (m + 2)) + 1 = 0 by ring,
      show (-1 : ZMod (m + 2)) - 1 = -2 by ring]
    exact or_comm
  have shift (x y : ZMod (m + 2)) :
      Compat χ (L (x + 2)) (L (y + 2)) ↔ Compat χ (L x) (L y) := by
    by_cases h : x = y
    · subst y
      simp [F44.Bridge.not_compat_self cs (HXP5P91Aux.irred hm)]
    · rw [← hrot x, ← hrot y]
      exact F44.Bridge.compat_rphi cs (HXP5P91Aux.irred hm) χ (hmem x) (hmem y) (hinj.ne h)
  have step (x : ZMod (m + 2)) (hx : P x) : P (x + 2) := by
    intro y
    have h := (shift x (y - 2)).trans (hx (y - 2))
    simpa only [sub_add_cancel, sub_eq_iff_eq_add,
      show x + 1 + 2 = x + 2 + 1 by ring,
      show x - 1 + 2 = x + 2 - 1 by ring] using h
  have rows (k : ℕ) : P (k : ZMod (m + 2)) ∧ P ((k : ZMod (m + 2)) - 1) := by
    induction k with
    | zero => simpa only [Nat.cast_zero, zero_sub] using And.intro white black
    | succ k ih =>
      have next := step _ ih.2
      rw [show (k : ZMod (m + 2)) - 1 + 2 = (k : ZMod (m + 2)) + 1 by ring] at next
      simpa only [Nat.cast_succ, add_sub_cancel_right] using And.intro next ih.1
  refine ⟨⟨hm, w, b, hw, hb, L, hinj, hmem, hsurj, hrot, hzero, hone, hneg, hwhite, fun x => ?_⟩⟩
  simpa only [ZMod.natCast_zmod_val] using (rows x.val).1

variable (F : Frame cs χ)

local notation "A" => F16.CoxeterSystem.geometricRepresentation cs

local notation "fb" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2))

/-- The vector `l_a` of the label in column `n`. -/
noncomputable def v (x : ZMod (m + 2)) : V2 := lpt χ (F.L x)

theorem lpt_eq (a : V2) : lpt χ a = E1.lamP χ true a := P6I3.unitProof_P6I3 (Fin 2) W _ cs χ a

theorem lam_neg (a : V2) : E1.lamP χ true (-a) = -E1.lamP χ true a := by
  rw [HXP6I3Aux.lamP_eq_linearCombination, HXP6I3Aux.lamP_eq_linearCombination, map_neg]

theorem v_zero : v F 0 = TWM.fundW (CoxeterMatrix.I (m - 2)) F.w := by
  rw [v, F.zero, lpt_eq, lam_neg, HXP6I3Aux.lamP_simpleRoot, F.hw]; simp

theorem v_one : v F 1 = TWM.fundW (CoxeterMatrix.I (m - 2)) F.b := by
  rw [v, F.one, lpt_eq, HXP6I3Aux.lamP_simpleRoot, F.hb]; simp

theorem v_neg_one : v F (-1) = -v F 1 := by
  rw [v, v, F.neg, F.one, lpt_eq, lpt_eq, lam_neg]

theorem v_neg_two : v F (-2) = -v F 0 := by
  rw [v, v, F.neg2, F.zero, lpt_eq, lpt_eq, lam_neg, neg_neg]

theorem sb_zero : A (χ.prod true) (v F 0) = v F 0 := by
  have h := HXP6I3Aux.prod_other_colour_fundW χ F.w
  rw [F.hw] at h
  rw [v_zero]; exact h

theorem sw_one : A (χ.prod false) (v F 1) = v F 1 := by
  have h := HXP6I3Aux.prod_other_colour_fundW χ F.b
  rw [F.hb] at h
  rw [v_one]; exact h

include F in
theorem irr : IsIrreducible (CoxeterMatrix.I (m - 2)) := HXP5P91Aux.irred F.hm

theorem cast_last : ((m + 1 : ℕ) : ZMod (m + 2)) = -1 := by
  have : ((m + 2 : ℕ) : ZMod (m + 2)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

theorem cast_m : ((m : ℕ) : ZMod (m + 2)) = -2 := by
  have : ((m + 2 : ℕ) : ZMod (m + 2)) = 0 := ZMod.natCast_self _
  push_cast at this ⊢
  linear_combination this

theorem sb_m : A (χ.prod true) (v F (m : ZMod (m + 2))) = v F (m : ZMod (m + 2)) := by
  rw [cast_m, v_neg_two, map_neg, sb_zero]

theorem sw_last : A (χ.prod false) (v F ((m + 1 : ℕ) : ZMod (m + 2))) = v F ((m + 1 : ℕ) : ZMod (m + 2)) := by
  rw [cast_last, v_neg_one, map_neg, sw_one]

theorem L_even (k : ℕ) : F.L ((2 * k : ℕ) : ZMod (m + 2)) = (Rphi χ)^[k] (-simpleRoot F.w) := by
  induction k with
  | zero => simp [F.zero]
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, F.rot]; push_cast; ring_nf

theorem L_odd (k : ℕ) : F.L ((2 * k + 1 : ℕ) : ZMod (m + 2)) = (Rphi χ)^[k] (simpleRoot F.b) := by
  induction k with
  | zero => simp [F.one]
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, F.rot]; push_cast; ring_nf

theorem L_lev (n : ℕ) : F.L (n : ZMod (m + 2)) ∈ lev χ n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [L_even, lev, ite_eq_left (by omega), show 2 * k / 2 = k by omega]
    exact Set.mem_image_of_mem _ ⟨F.w, F.hw, rfl⟩
  · rw [L_odd, lev, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
    exact Set.mem_image_of_mem _ ⟨F.b, F.hb, rfl⟩

include F in
theorem order_eq' : χ.order = m := HXP5P91Aux.order_eq F.hm cs χ

theorem col_eq {n : ℕ} (hn : n ≤ m + 1) : col χ (F.L (n : ZMod (m + 2))) = n :=
  HXP6S3Aux.col_eq_at_level (irr F) (by rw [order_eq' F]; exact hn) (L_lev F n)

theorem v_shift {n : ℕ} (hn : n + 2 ≤ m + 1) :
    v F ((n + 2 : ℕ) : ZMod (m + 2)) = A (χ.prod false * χ.prod true) (v F (n : ZMod (m + 2))) := by
  have h := F48.Levels.Rphi_eq_of_mem_lev cs χ (F44.OptApi.levelsL1_at cs (irr F) χ)
    (by rw [order_eq' F]; exact hn) (L_lev F n)
  rw [F.rot] at h
  rw [show ((n + 2 : ℕ) : ZMod (m + 2)) = (n : ZMod (m + 2)) + 2 by push_cast; ring, v, h, v, lpt, lpt, F48.XApi.xv_cox]
  simp only [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc]

theorem beta_eq {p q : ℕ} (hp : p ≤ m + 1) (hq : q ≤ m + 1) :
    beta χ (F.L (p : ZMod (m + 2))) (F.L (q : ZMod (m + 2))) =
      if p + 2 ≤ q then fb (v F ((p + 2 : ℕ) : ZMod (m + 2))) (v F (q : ZMod (m + 2)))
      else fb (v F (p : ZMod (m + 2))) (v F (q : ZMod (m + 2))) := by
  rw [beta, col_eq F hp, col_eq F hq, F.rot, show (p : ZMod (m + 2)) + 2 = ((p + 2 : ℕ) : ZMod (m + 2)) by push_cast; ring]
  rfl

/-- The reflection that fixes `v_n`. -/
noncomputable def T (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod true
  | 1 => χ.prod false
  | n + 2 => (χ.prod false * χ.prod true) * T χ n * (χ.prod false * χ.prod true)⁻¹

theorem T_fix : ∀ n : ℕ, n ≤ m + 1 → A (T χ n) (v F (n : ZMod (m + 2))) = v F (n : ZMod (m + 2))
  | 0, _ => by simpa [T] using sb_zero F
  | 1, _ => by simpa [T] using sw_one F
  | n + 2, h => by
    rw [v_shift F h, T, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply, T_fix n (by omega)]

theorem T_next : ∀ n : ℕ, n + 2 ≤ m + 1 →
    A (T χ (n + 1)) (v F (n : ZMod (m + 2))) = v F ((n + 2 : ℕ) : ZMod (m + 2))
  | 0, h => by
    rw [v_shift F h, F16.Glue.geometricRepresentation_mul_apply, show v F ((0 : ℕ) : ZMod (m + 2)) = v F 0 by simp, sb_zero]
    rfl
  | 1, h => by
    have h1 : v F ((1 : ℕ) : ZMod (m + 2)) = v F 1 := by simp
    rw [v_shift F h, h1]
    have e : T χ (1 + 1) = (χ.prod false * χ.prod true) * χ.prod false := by
      change (χ.prod false * χ.prod true) * χ.prod true * (χ.prod false * χ.prod true)⁻¹ = _
      have hb := F44.Bridge.prod_mul_self cs χ true
      have hw := F44.Bridge.prod_mul_self cs χ false
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right hw]
      simp only [mul_assoc]
      rw [← mul_assoc (χ.prod true) (χ.prod true), hb, one_mul]
    rw [e, F16.Glue.geometricRepresentation_mul_apply, sw_one]
  | n + 2, h => by
    rw [v_shift F (n := n + 2) h]
    conv_lhs => rw [v_shift F (n := n) (by omega)]
    change A ((χ.prod false * χ.prod true) * T χ (n + 1) * (χ.prod false * χ.prod true)⁻¹) _ = _
    rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply, T_next n (by omega)]

/-- The cluster in column `x`. -/
noncomputable def cl (x : ZMod (m + 2)) : Finset V2 := {F.L x, F.L (x + 1)}

theorem mem_cl {x : ZMod (m + 2)} {a : V2} : a ∈ cl F x ↔ a = F.L x ∨ a = F.L (x + 1) := by
  unfold cl; rw [Finset.mem_insert, Finset.mem_singleton]

include F in
theorem one_ne : (1 : ZMod (m + 2)) ≠ 0 := by
  have h := F.hm
  intro e
  have := (ZMod.natCast_eq_zero_iff 1 (m + 2)).1 (by simpa using e)
  have := Nat.le_of_dvd (by omega) this
  omega

include F in
theorem two_ne : (2 : ZMod (m + 2)) ≠ 0 := by
  have h := F.hm
  intro e
  have := (ZMod.natCast_eq_zero_iff 2 (m + 2)).1 (by exact_mod_cast e)
  have := Nat.le_of_dvd (by omega) this
  omega

theorem L_ne (x : ZMod (m + 2)) : F.L x ≠ F.L (x + 1) := fun h => one_ne F (by
  have := F.inj h; exact (left_eq_add.mp this))

theorem card_cl (x : ZMod (m + 2)) : (cl F x).card = 2 := by
  unfold cl; exact Finset.card_pair (L_ne F x)

theorem mem_clusters {C : Finset V2} : C ∈ clusters χ ↔ ∃ x, C = cl F x := by
  rw [HXP6S4CAux.cluster_iff_top_face, F16.CpfApi.mem_gammaC_iff]
  constructor
  · rintro ⟨⟨hsub, hc⟩, hcard⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard.trans (by simp))
    obtain ⟨x, rfl⟩ := F.surj a (hsub (by simp))
    obtain ⟨y, rfl⟩ := F.surj b (hsub (by simp))
    rcases (F.adj x y).1 (hc _ (by simp) _ (by simp) hab) with rfl | rfl
    · exact ⟨x, by ext c; rw [mem_cl]; simp⟩
    · refine ⟨x - 1, ?_⟩
      ext c; rw [mem_cl, sub_add_cancel]; simp [or_comm]
  · rintro ⟨x, rfl⟩
    refine ⟨⟨?_, ?_⟩, by rw [card_cl]; simp⟩
    · intro a ha
      rcases (mem_cl F).1 ha with rfl | rfl <;> exact F.mem _
    · intro a ha b hb hab
      rcases (mem_cl F).1 ha with rfl | rfl <;> rcases (mem_cl F).1 hb with rfl | rfl
      · exact absurd rfl hab
      · exact (F.adj _ _).2 (Or.inl rfl)
      · exact (F.adj _ _).2 (Or.inr (by ring))
      · exact absurd rfl hab

theorem cl_mem (x : ZMod (m + 2)) : cl F x ∈ clusters χ := (mem_clusters F).2 ⟨x, rfl⟩

theorem cl_inj : Function.Injective (cl F) := by
  intro x y h
  have h1 := (mem_cl F).1 (h ▸ (mem_cl F).2 (Or.inl rfl) : F.L x ∈ cl F y)
  have h2 := (mem_cl F).1 (h ▸ (mem_cl F).2 (Or.inr rfl) : F.L (x + 1) ∈ cl F y)
  rcases h1 with h1 | h1
  · exact F.inj h1
  · rcases h2 with h2 | h2
    · exfalso
      have e1 := F.inj h1
      have e2 := F.inj h2
      exact two_ne F (by linear_combination e2 - e1)
    · exact add_right_cancel (F.inj h2)

/-- The partner elements in columns. -/
noncomputable def Rn (χ : Bicolouring cs) (j i : ℕ) : W :=
  if i = m + 1 then (if j = 0 ∨ j = m + 1 then 1 else χ.prod false)
  else if i = m then 1
  else if j = m + 1 then χ.prod true
  else if j ≤ i then 1
  else if j = i + 1 then T χ (i + 1)
  else χ.prod false * χ.prod true

theorem mem_cl_nat {j : ℕ} (hj : j ≤ m + 1) {a : V2} (ha : a ∈ cl F (j : ZMod (m + 2))) :
    ∃ p : ℕ, p ≤ m + 1 ∧ (p = j ∨ (p = j + 1 ∧ j ≤ m) ∨ (p = 0 ∧ j = m + 1)) ∧ a = F.L (p : ZMod (m + 2)) := by
  rcases (mem_cl F).1 ha with rfl | rfl
  · exact ⟨j, hj, Or.inl rfl, rfl⟩
  · by_cases h : j ≤ m
    · exact ⟨j + 1, by omega, Or.inr (Or.inl ⟨rfl, h⟩), by push_cast; rfl⟩
    · have hj' : j = m + 1 := by omega
      subst hj'
      exact ⟨0, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩), by rw [cast_last]; simp⟩

theorem fb_inv (g : W) (x y : V2) : fb (A g x) (A g y) = fb x y :=
  F16.Glue.geometricForm_geometricRepresentation cs g x y

theorem partner_nat {j i : ℕ} (hj : j ≤ m + 1) (hi : i ≤ m + 1) :
    Partner χ (cl F (j : ZMod (m + 2))) (cl F (i : ZMod (m + 2))) (Rn χ j i) := by
  have hm := F.hm
  intro b' hb' a' ha'
  obtain ⟨q, hq, hqj, rfl⟩ := mem_cl_nat F hj hb'
  obtain ⟨p, hp, hpi, rfl⟩ := mem_cl_nat F hi ha'
  rw [beta_eq F hp hq]
  change fb (v F (q : ZMod (m + 2))) (A (Rn χ j i) (v F (p : ZMod (m + 2)))) = _
  have comm := fun x y : V2 => F16.Glue.geometricForm_comm (M := CoxeterMatrix.I (m - 2)) x y
  have v0 : v F ((0 : ℕ) : ZMod (m + 2)) = v F 0 := by simp
  have sw0 : A (χ.prod false) (v F ((0 : ℕ) : ZMod (m + 2))) = v F ((0 + 2 : ℕ) : ZMod (m + 2)) :=
    T_next F 0 (by omega)
  unfold Rn
  by_cases i1 : i = m + 1
  · rw [ite_eq_left i1]
    by_cases j1 : j = 0 ∨ j = m + 1
    · rw [ite_eq_left j1, F16.Glue.geometricRepresentation_one_apply]
      by_cases h : p + 2 ≤ q
      · have hp0 : p = 0 := by omega
        have hq0 : q = m + 1 := by omega
        subst hp0; subst hq0
        rw [ite_eq_left h, ← sw0, comm, ← fb_inv (cs := cs) (χ.prod false) (v F ((0 : ℕ) : ZMod (m + 2))), sw_last]
      · rw [ite_eq_right h, comm]
    · rw [ite_eq_right j1]
      by_cases h : p + 2 ≤ q
      · have hp0 : p = 0 := by omega
        subst hp0
        rw [ite_eq_left h, sw0, comm]
      · rw [ite_eq_right h]
        rcases (show p = m + 1 ∨ (p = 0 ∧ q = 1) by omega) with hp1 | ⟨hp1, hq1⟩
        · subst hp1; rw [sw_last, comm]
        · subst hp1; subst hq1
          have h1 : A (χ.prod false) (v F ((1 : ℕ) : ZMod (m + 2))) = v F ((1 : ℕ) : ZMod (m + 2)) := by
            simpa using sw_one F
          conv_lhs => rw [← h1]
          rw [fb_inv, comm]
  rw [ite_eq_right i1]
  by_cases i2 : i = m
  · rw [ite_eq_left i2, F16.Glue.geometricRepresentation_one_apply, ite_eq_right (by omega), comm]
  rw [ite_eq_right i2]
  have hpi' : p = i ∨ p = i + 1 := by omega
  by_cases j1 : j = m + 1
  · rw [ite_eq_left j1]
    by_cases h : p + 2 ≤ q
    · have hq1 : q = m + 1 := by omega
      subst hq1
      rw [ite_eq_left h, v_shift F h, comm, F16.Glue.geometricRepresentation_mul_apply]
      conv_rhs => rw [← sw_last F]
      rw [fb_inv]
    · rw [ite_eq_right h]
      rcases (show q = 0 ∨ (q = m + 1 ∧ p = m) by omega) with hq1 | ⟨hq1, hp1⟩
      · subst hq1
        have h1 : A (χ.prod true) (v F ((0 : ℕ) : ZMod (m + 2))) = v F ((0 : ℕ) : ZMod (m + 2)) := by
          simpa using sb_zero F
        conv_lhs => rw [← h1]
        rw [fb_inv, comm]
      · subst hp1; rw [sb_m, comm]
  rw [ite_eq_right j1]
  have hqj' : q = j ∨ q = j + 1 := by omega
  by_cases j2 : j ≤ i
  · rw [ite_eq_left j2, F16.Glue.geometricRepresentation_one_apply, ite_eq_right (by omega), comm]
  rw [ite_eq_right j2]
  by_cases j3 : j = i + 1
  · rw [ite_eq_left j3]
    rcases hpi' with hp1 | hp1
    · subst hp1
      by_cases h : p + 2 ≤ q
      · rw [ite_eq_left h, T_next F p (by omega), comm]
      · have hq1 : q = p + 1 := by omega
        subst hq1
        rw [ite_eq_right h]
        conv_lhs => rw [← T_fix F (p + 1) (by omega)]
        rw [fb_inv, comm]
    · subst hp1
      rw [ite_eq_right (by omega), T_fix F (i + 1) (by omega), comm]
  · rw [ite_eq_right j3]
    by_cases h : p + 2 ≤ q
    · rw [ite_eq_left h, ← v_shift F (by omega), comm]
    · have hq1 : q = p + 1 := by omega
      subst hq1
      rw [ite_eq_right h, ← v_shift F (by omega), ← T_next F p (by omega)]
      conv_lhs => rw [← T_fix F (p + 1) (by omega)]
      rw [fb_inv, comm]

/-- The partner element of the clusters in columns `x`, `y`. -/
noncomputable def R (χ : Bicolouring cs) (x y : ZMod (m + 2)) : W := Rn χ x.val y.val

theorem partner (x y : ZMod (m + 2)) : Partner χ (cl F x) (cl F y) (R χ x y) := by
  have h := partner_nat F (j := x.val) (i := y.val) (by have := x.val_lt; omega) (by have := y.val_lt; omega)
  rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h

/-- The sign character of `W`. -/
noncomputable def eps (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) : W →* ℤˣ :=
  cs.lift ⟨fun _ => -1, fun i j => by simp⟩

theorem eps_simple (i : Fin 2) : eps cs (cs.simple i) = -1 := cs.lift_apply_simple _ i

theorem eps_length (w : W) : eps cs w = (-1) ^ cs.length w := by
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, eps_simple, ih]
    rcases cs.length_simple_mul w i with h | h
    · rw [h, pow_succ']
    · rw [← h, pow_succ', ← mul_assoc]; simp

theorem eps_even {w : W} : eps cs w = 1 ↔ Even (cs.length w) := by
  rw [eps_length]
  constructor
  · intro h
    by_contra h2
    rw [(Nat.not_even_iff_odd.mp h2).neg_one_pow] at h
    exact absurd h (by decide)
  · exact fun h => h.neg_one_pow

theorem eps_odd {w : W} : eps cs w = -1 ↔ Odd (cs.length w) := by
  rw [← Nat.not_even_iff_odd, ← eps_even]
  constructor
  · intro h; rw [h]; decide
  · exact fun h => (Int.units_eq_one_or _).resolve_left h

theorem eps_refl {t : W} (ht : cs.IsReflection t) : eps cs t = -1 := by
  obtain ⟨w, i, rfl⟩ := ht
  rw [map_mul, map_mul, map_inv, eps_simple, mul_right_comm, mul_inv_cancel, one_mul]

include F in
theorem sw_eq : χ.prod false = cs.simple F.w := HXP5P91Aux.prod_eq F.hm cs χ F.hw

include F in
theorem sb_eq : χ.prod true = cs.simple F.b := HXP5P91Aux.prod_eq F.hm cs χ F.hb

include F in
theorem eps_sw : eps cs (χ.prod false) = -1 := by rw [sw_eq F, eps_simple]

include F in
theorem eps_sb : eps cs (χ.prod true) = -1 := by rw [sb_eq F, eps_simple]

include F in
theorem eps_T : ∀ n, eps cs (T χ n) = -1
  | 0 => eps_sb F
  | 1 => eps_sw F
  | n + 2 => by
    rw [T, map_mul, map_mul, map_inv, eps_T n, mul_right_comm, mul_inv_cancel, one_mul]

theorem exists_t (x : ZMod (m + 2)) : ∃ t : W, cs.IsReflection t ∧ ∀ u : W, A u (v F x) = v F x ↔ u = 1 ∨ u = t := by
  obtain ⟨t, ht, h⟩ := P6DIHLINK.ridge_reflection (E := {F.L x}) (cl_mem F x) ((mem_cl F).2 (Or.inr rfl)) (by
    ext c
    simp only [Finset.mem_erase, Finset.mem_singleton, mem_cl]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · exact absurd h2 h1
    · rintro rfl; exact ⟨L_ne F x, Or.inl rfl⟩)
  refine ⟨t, ht, fun u => ?_⟩
  rw [← h u]
  simp only [Finset.mem_singleton, forall_eq]
  rfl

/-- The reflection that fixes the vector of the label `x`. -/
noncomputable def tr (x : ZMod (m + 2)) : W := (exists_t F x).choose

theorem tr_refl (x : ZMod (m + 2)) : cs.IsReflection (tr F x) := (exists_t F x).choose_spec.1

theorem tr_fix (x : ZMod (m + 2)) (u : W) : A u (v F x) = v F x ↔ u = 1 ∨ u = tr F x := (exists_t F x).choose_spec.2 u

theorem ne_one_of_eps {u : W} (h : eps cs u = -1) : u ≠ 1 := by
  rintro rfl; rw [map_one] at h; exact absurd h (by decide)

theorem tr_zero : tr F 0 = χ.prod true :=
  (((tr_fix F 0 _).1 (sb_zero F)).resolve_left (ne_one_of_eps (eps_sb F))).symm

theorem tr_neg_one : tr F (-1) = χ.prod false := by
  have h : A (χ.prod false) (v F (-1)) = v F (-1) := by rw [v_neg_one, map_neg, sw_one]
  exact (((tr_fix F (-1) _).1 h).resolve_left (ne_one_of_eps (eps_sw F))).symm

theorem wall (x y : ZMod (m + 2)) :
    (R χ x y)⁻¹ = (R χ (x - 1) y)⁻¹ ∨ (R χ x y)⁻¹ = (R χ (x - 1) y)⁻¹ * tr F x := by
  have h := HXP6S4CAux.inverse_partners_agree (irr F) (cl_mem F y) (partner F x y) (partner F (x - 1) y)
    (b := F.L x) ((mem_cl F).2 (Or.inl rfl)) ((mem_cl F).2 (Or.inr (by rw [sub_add_cancel])))
  have h2 : A (R χ (x - 1) y * (R χ x y)⁻¹) (v F x) = v F x := by
    rw [F16.Glue.geometricRepresentation_mul_apply]
    change A (R χ (x - 1) y) (A (R χ x y)⁻¹ (lpt χ (F.L x))) = _
    rw [h, F16.Glue.geometricRepresentation_apply_inv_apply]; rfl
  rcases (tr_fix F x _).1 h2 with h3 | h3
  · left; rw [← mul_right_inj (R χ (x - 1) y), h3, mul_inv_cancel]
  · right; rw [← h3, inv_mul_cancel_left]

include F in
theorem c_form (g : W) : ∃ k : ℤ, g = (χ.prod false * χ.prod true) ^ k ∨
    g = (χ.prod false * χ.prod true) ^ k * χ.prod false := by
  have hb := F44.Bridge.prod_mul_self cs χ true
  have hw := F44.Bridge.prod_mul_self cs χ false
  set c := χ.prod false * χ.prod true with hc
  have hconj : ∀ k : ℤ, χ.prod false * c ^ k = c ^ (-k) * χ.prod false := by
    intro k
    have h1 : χ.prod false * c * (χ.prod false)⁻¹ = c⁻¹ := by
      rw [hc, mul_inv_rev, inv_eq_of_mul_eq_one_right hw, inv_eq_of_mul_eq_one_right hb, ← mul_assoc, hw, one_mul]
    have h2 := conj_zpow (i := k) (a := χ.prod false) (b := c)
    rw [h1, inv_zpow, ← zpow_neg] at h2
    rw [h2]; group
  have stepw : ∀ g : W, (∃ k : ℤ, g = c ^ k ∨ g = c ^ k * χ.prod false) →
      ∃ k : ℤ, χ.prod false * g = c ^ k ∨ χ.prod false * g = c ^ k * χ.prod false := by
    rintro g ⟨k, rfl | rfl⟩
    · exact ⟨-k, Or.inr (hconj k)⟩
    · exact ⟨-k, Or.inl (by rw [← mul_assoc, hconj, mul_assoc, hw, mul_one])⟩
  have stepc : ∀ g : W, (∃ k : ℤ, g = c ^ k ∨ g = c ^ k * χ.prod false) →
      ∃ k : ℤ, c * g = c ^ k ∨ c * g = c ^ k * χ.prod false := by
    rintro g ⟨k, rfl | rfl⟩
    · exact ⟨1 + k, Or.inl (by rw [zpow_one_add])⟩
    · exact ⟨1 + k, Or.inr (by rw [zpow_one_add, mul_assoc c])⟩
  have hsb : ∀ g : W, χ.prod true * g = χ.prod false * (c * g) := by
    intro g; rw [hc, mul_assoc, ← mul_assoc (χ.prod false) (χ.prod false), hw, one_mul]
  have hwb : F.w ≠ F.b := by
    intro h; have h1 := F.hw; rw [h, F.hb] at h1; exact Bool.noConfusion h1
  induction g using cs.simple_induction_left with
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul_simple_left g i ih =>
    rcases HXP5P91Aux.fin2_cases hwb i with rfl | rfl
    · rw [← sw_eq F]; exact stepw g ih
    · rw [← sb_eq F, hsb]; exact stepw _ (stepc g ih)

include F in
theorem eps_c : eps cs (χ.prod false * χ.prod true) = 1 := by rw [map_mul, eps_sw F, eps_sb F]; decide

include F in
theorem even_form {g : W} (h : eps cs g = 1) : ∃ k : ℕ, g = (χ.prod false * χ.prod true) ^ k := by
  obtain ⟨k, hk | hk⟩ := c_form F g
  · have : g ∈ Subgroup.zpowers (χ.prod false * χ.prod true) := ⟨k, hk.symm⟩
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr this
    exact ⟨n, hn.symm⟩
  · rw [hk, map_mul, map_zpow, eps_c F, one_zpow, eps_sw F] at h
    exact absurd h (by decide)

include F in
theorem order_c : orderOf (χ.prod false * χ.prod true) = m := by
  have hwb : F.w ≠ F.b := by
    intro h; have h1 := F.hw; rw [h, F.hb] at h1; exact Bool.noConfusion h1
  rw [sw_eq F, sb_eq F, F16.Glue.orderOf_simple_mul_simple]
  have := HXP5P91Aux.I_apply_ne (m - 2) hwb
  have hm := F.hm
  change (CoxeterMatrix.I (m - 2)) F.w F.b = m
  omega

noncomputable local instance (priority := low) instFW : Fintype W := Fintype.ofFinite W

include F in
theorem card_filter (e : ℤˣ) : (Finset.univ.filter fun g : W => eps cs g = e).card = m := by
  have key : (Finset.univ.filter fun g : W => eps cs g = 1).card = m := by
    have : (Finset.univ.filter fun g : W => eps cs g = 1) =
        (Finset.range m).image fun k => (χ.prod false * χ.prod true) ^ k := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      constructor
      · intro h
        obtain ⟨k, rfl⟩ := even_form F h
        refine ⟨k % m, Nat.mod_lt _ (by have := F.hm; omega), ?_⟩
        have h1 := pow_mod_orderOf (χ.prod false * χ.prod true) k
        rw [order_c F] at h1
        exact h1
      · rintro ⟨k, _, rfl⟩
        rw [map_pow, eps_c F, one_pow]
    rw [this, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb h
    have h1 := pow_injOn_Iio_orderOf (x := χ.prod false * χ.prod true)
    rw [order_c F] at h1
    exact h1 (by simpa using ha) (by simpa using hb) h
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact key
  · refine Eq.trans ?_ key
    refine Finset.card_bij (fun g _ => g * χ.prod false) ?_ ?_ ?_
    · intro g hg
      have := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, this, eps_sw F]; decide
    · intro a _ b _ h; exact mul_right_cancel h
    · intro g hg
      have := (Finset.mem_filter.mp hg).2
      refine ⟨g * χ.prod false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, this, eps_sw F]; decide⟩, ?_⟩
      rw [mul_assoc, F44.Bridge.prod_mul_self, mul_one]

include F in
theorem card_W : Nat.card W = 2 * m := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (fun g => eps cs g = 1)]
  have : (Finset.univ.filter fun g : W => ¬ eps cs g = 1) = Finset.univ.filter fun g : W => eps cs g = -1 := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (Int.units_eq_one_or _).resolve_left h, fun h => by rw [h]; decide⟩
  rw [this, card_filter F, card_filter F]; omega

/-- The signs `s = σ`: `-1` on the last cluster only. -/
noncomputable def sg (m : ℕ) (x : ZMod (m + 2)) : ℤˣ := if x = -1 then -1 else 1

theorem val_last {x : ZMod (m + 2)} : x = -1 ↔ x.val = m + 1 := by
  constructor
  · rintro rfl; rw [← cast_last, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · intro h; rw [← ZMod.natCast_zmod_val x, h, cast_last]

theorem val_succ {x y : ZMod (m + 2)} : x = y + 1 ↔ (y.val ≤ m ∧ x.val = y.val + 1) ∨ (y.val = m + 1 ∧ x.val = 0) := by
  have hx := x.val_lt
  have hy := y.val_lt
  constructor
  · rintro rfl
    by_cases h : y.val ≤ m
    · left; refine ⟨h, ?_⟩
      have : y + 1 = ((y.val + 1 : ℕ) : ZMod (m + 2)) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · right
      have h1 : y.val = m + 1 := by omega
      rw [val_last.mpr h1]; exact ⟨val_last.mp rfl, by simp⟩
  · rintro (⟨_, h⟩ | ⟨h1, h2⟩)
    · rw [← ZMod.natCast_zmod_val x, h]; push_cast; rw [ZMod.natCast_zmod_val]
    · rw [val_last.mpr h1, (ZMod.val_eq_zero x).mp h2]; simp

include F in
theorem sgn (x y : ZMod (m + 2)) : sg m x * eps cs (R χ x y) = sg m y * (if x = y + 1 then -1 else 1) := by
  have hm := F.hm
  have hx := x.val_lt
  have hy := y.val_lt
  simp only [sg, val_last, val_succ, R, Rn]
  generalize x.val = j at hx ⊢
  generalize y.val = i at hy ⊢
  split_ifs <;> first
    | omega
    | (simp only [map_one, eps_sw F, eps_sb F, eps_T F, eps_c F] <;> first | decide | omega)

/-- The combinatorial data of `I_2(m)`. -/
noncomputable def data : P6DIHCORE.Data m W where
  ε := eps cs
  t := tr F
  R := R χ
  σ := sg m
  s := sg m
  tt := fun x => (tr_refl F x).mul_self
  et := fun x => eps_refl (tr_refl F x)
  wall := wall F
  sgn := sgn F
  s_def := fun _ => rfl
  σ_zero := by
    rw [sg, ite_eq_right]
    intro h; exact one_ne F (by linear_combination h)
  trans := by
    intro z z' h
    rw [tr_neg_one, tr_zero]
    obtain ⟨k, hk⟩ := even_form F (g := z⁻¹ * z') (by rw [map_mul, map_inv, h, inv_mul_cancel])
    exact ⟨k, by rw [← hk, mul_inv_cancel_left]⟩
  card_odd := card_filter F (-1)
  hm := F.hm

theorem joined_iff (x y : ZMod (m + 2)) (u z : W) :
    joinedAt χ (cl F x) u (cl F y) z ↔ u = z * (R χ x y)⁻¹ := by
  rw [HXP6JUAux.joinedAt_iff_partner]
  constructor
  · intro h
    rw [← HXP6S4CAux.partner_unique (irr F) (cl_mem F x) (cl_mem F y) h (partner F x y)]; group
  · rintro rfl
    have := partner F x y
    simpa [mul_assoc] using this

theorem LKc_cfacet (o : Finset V2 → ℤ) (x y : ZMod (m + 2)) (u z : W) :
    LKc χ o (cl F y) z (cfacet χ (cl F x) u) = o (cl F x) * osign χ (cl F x) u * P6DIHCORE.lk (data F) y z x u := by
  rw [P6DIHLINK.lk_at (irr F) o (cl_mem F x) (cl_mem F y) u z, P6DIHCORE.lk]
  change _ = _ * (if u = z * (R χ x y)⁻¹ then (1 : ℤ) else 0)
  simp only [joined_iff, mul_ite, mul_one, mul_zero]

theorem osign_sq (C : Finset V2) (u : W) : osign χ C u * osign χ C u = 1 := by
  unfold osign; rw [← mul_pow]; norm_num

theorem osign_card_one {S : Finset V2} (hS : S.card = 1) (u : W) : osign χ S u = 1 := by
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hS
  have : ((({c} : Finset V2) ×ˢ ({c} : Finset V2)).filter
      (fun p => @LT.lt V2 (rootOrder (Fin 2)).toLT p.1 p.2 ∧ vtx χ u p.2 < vtx χ u p.1)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    rintro ⟨a, b⟩ hab ⟨h, _⟩
    simp only [Finset.mem_product, Finset.mem_singleton] at hab
    rw [hab.1, hab.2] at h
    exact @lt_irrefl V2 (rootOrder (Fin 2)).toPartialOrder.toPreorder _ h
  unfold osign
  rw [this]; simp

theorem sign_pair {α : Type*} [LinearOrder α] {s : Finset α} {a b : α} (hab : a ≠ b)
    (hs : ∀ c, c ∈ s ↔ c = a ∨ c = b) : F1.sign s b = -F1.sign s a := by
  have : s = {a, b} := by ext c; rw [hs]; simp
  subst this
  rcases lt_or_gt_of_ne hab with h | h <;>
    simp [F1.sign, Finset.filter_insert, Finset.filter_singleton, h, not_lt_of_gt h]

theorem sign_sq {α : Type*} [LinearOrder α] (s : Finset α) (a : α) : F1.sign s a * F1.sign s a = 1 := by
  unfold F1.sign; rw [← mul_pow]; norm_num

theorem sign_vtx {C : Finset V2} (hC : C.card = 2) {a : V2} (ha : a ∈ C) (u : W) :
    F1.sign (cfacet χ C u) (vtx χ u a) = osign χ C u * F1.sign C a := by
  have h : osign χ C u * F1.sign (cfacet χ C u) (vtx χ u a) = F1.sign C a * 1 := by
    rw [HXP6S4CAux.osign_erase (χ := χ) ha u]
    congr 1
    apply osign_card_one
    have gen : ∀ d : DecidableEq V2, (@Finset.erase _ d C a).card = 1 := fun d => by
      rw [Finset.card_erase_of_mem ha, hC]
    exact gen _
  have h2 := osign_sq (χ := χ) C u
  linear_combination osign χ C u * h - F1.sign (cfacet χ C u) (vtx χ u a) * h2

/-- The normalised coefficients of a chain. -/
noncomputable def co (o : Finset V2 → ℤ) (c : Finset (CPFVtx (Fin 2)) → ℤ) (x : ZMod (m + 2)) (u : W) : ℤ :=
  o (cl F x) * osign χ (cl F x) u * c (cfacet χ (cl F x) u)

theorem co_inv {o : Finset V2 → ℤ} (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1)
    (c : Finset (CPFVtx (Fin 2)) → ℤ) (x : ZMod (m + 2)) (u : W) :
    c (cfacet χ (cl F x) u) = o (cl F x) * osign χ (cl F x) u * co F o c x u := by
  have h1 : o (cl F x) * o (cl F x) = 1 := by rcases ho _ (cl_mem F x) with h | h <;> rw [h] <;> rfl
  have h2 := osign_sq (χ := χ) (cl F x) u
  unfold co
  linear_combination (-(osign χ (cl F x) u * osign χ (cl F x) u) * c (cfacet χ (cl F x) u)) * h1 - c (cfacet χ (cl F x) u) * h2

theorem facet_bij : Function.Bijective (fun p : ZMod (m + 2) × W =>
    (⟨cfacet χ (cl F p.1) p.2, HXP6S4CAux.cfacet_mem_faces (cl_mem F p.1) p.2⟩ :
      F1.faces (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1))) := by
  constructor
  · rintro ⟨x, u⟩ ⟨y, u'⟩ h
    obtain ⟨h1, h2⟩ := P6DIHLINK.cfacet_inj (irr F) (cl_mem F x) (congrArg Subtype.val h)
    exact Prod.ext (cl_inj F h1) h2
  · rintro ⟨s, hs⟩
    obtain ⟨C, hC, z, rfl⟩ := P6DIHLINK.top_cfacet hs
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hC
    exact ⟨(x, z), rfl⟩

theorem vtx_eq_iff (x y : ZMod (m + 2)) (u z : W) :
    vtx χ u (F.L y) = vtx χ z (F.L x) ↔ y = x ∧ (u = z ∨ u = z * tr F x) := by
  constructor
  · intro h
    have h1 : y = x := F.inj (congrArg CPFVtx.root h)
    subst h1
    refine ⟨rfl, ?_⟩
    have h2 : A u (v F y) = A z (v F y) := congrArg CPFVtx.pt h
    have h3 : A (z⁻¹ * u) (v F y) = v F y := by
      rw [F16.Glue.geometricRepresentation_mul_apply, h2, F16.Glue.geometricRepresentation_inv_apply_apply]
    rcases (tr_fix F y _).1 h3 with h4 | h4
    · left; exact (inv_mul_eq_one.mp h4).symm
    · right; rw [← h4, mul_inv_cancel_left]
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · have h := (tr_fix F y (tr F y)).2 (Or.inr rfl)
      unfold vtx
      rw [F16.Glue.geometricRepresentation_mul_apply]
      change CPFVtx.mk _ (A z (A (tr F y) (v F y))) = _
      rw [h]; rfl

/-- The orientation number of the first label of a cluster. -/
noncomputable def e (o : Finset V2 → ℤ) (x : ZMod (m + 2)) : ℤ := o (cl F x) * F1.sign (cl F x) (F.L x)

theorem sign_second (x : ZMod (m + 2)) : F1.sign (cl F x) (F.L (x + 1)) = -F1.sign (cl F x) (F.L x) :=
  sign_pair (L_ne F x) (fun _ => mem_cl F)

theorem e_sq {o : Finset V2 → ℤ} (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) (x : ZMod (m + 2)) : e F o x * e F o x = 1 := by
  have h1 : o (cl F x) * o (cl F x) = 1 := by rcases ho _ (cl_mem F x) with h | h <;> rw [h] <;> rfl
  have h2 := sign_sq (cl F x) (F.L x)
  unfold e
  linear_combination F1.sign (cl F x) (F.L x) * F1.sign (cl F x) (F.L x) * h1 + h2

theorem erase_first (x : ZMod (m + 2)) : (cl F x).erase (F.L x) = {F.L (x + 1)} := by
  ext c
  simp only [Finset.mem_erase, Finset.mem_singleton, mem_cl]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h2 h1
    · exact h2
  · rintro rfl; exact ⟨(L_ne F x).symm, Or.inr rfl⟩

theorem erase_second (x : ZMod (m + 2)) : (cl F x).erase (F.L (x + 1)) = {F.L x} := by
  ext c
  simp only [Finset.mem_erase, Finset.mem_singleton, mem_cl]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact h2
    · exact absurd h2 h1
  · rintro rfl; exact ⟨L_ne F x, Or.inl rfl⟩

theorem e_step {o : Finset V2 → ℤ} (ho : IsTopCycle χ o) (x : ZMod (m + 2)) : e F o (x - 1) = e F o x := by
  have hE : ({F.L x} : Finset V2) ∈ gammaC χ := by
    rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨by intro c hc; rw [Finset.mem_singleton.mp hc]; exact F.mem x, ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    exact absurd rfl hab
  have hne : cl F (x - 1) ≠ cl F x := fun h => one_ne F (by have := cl_inj F h; linear_combination -this)
  have h1 := erase_first F (x - 1)
  rw [sub_add_cancel] at h1
  have h := P6DIHLINK.ridge_opposite ho (E := {F.L x}) hE (by simp) (cl_mem F (x - 1)) (cl_mem F x) hne
    ((mem_cl F).2 (Or.inl rfl)) ((mem_cl F).2 (Or.inr rfl)) h1 (erase_second F x)
  rw [sign_second] at h
  unfold e; linarith

/-- The incidence of an edge with a vertex. -/
theorem entry (x y : ZMod (m + 2)) (u z : W) :
    (∑ p ∈ cfacet χ (cl F y) u, if (cfacet χ (cl F y) u).erase p = {vtx χ z (F.L x)} then F1.sign (cfacet χ (cl F y) u) p else 0) =
      (if y + 1 = x ∧ (u = z ∨ u = z * tr F x) then osign χ (cl F y) u * F1.sign (cl F y) (F.L y) else 0) -
      (if y = x ∧ (u = z ∨ u = z * tr F x) then osign χ (cl F y) u * F1.sign (cl F y) (F.L y) else 0) := by
  have hinj := HXP6S4CAux.vtx_injective (χ := χ) u
  have her : ∀ a ∈ cl F y, (cfacet χ (cl F y) u).erase (vtx χ u a) = ((cl F y).erase a).image (vtx χ u) := by
    intro a _; unfold cfacet; exact (Finset.image_erase hinj _ _).symm
  have hsum : (∑ p ∈ cfacet χ (cl F y) u, if (cfacet χ (cl F y) u).erase p = {vtx χ z (F.L x)} then F1.sign (cfacet χ (cl F y) u) p else 0) =
      ∑ a ∈ cl F y, if (cfacet χ (cl F y) u).erase (vtx χ u a) = {vtx χ z (F.L x)} then F1.sign (cfacet χ (cl F y) u) (vtx χ u a) else 0 := by
    conv_lhs => rw [show cfacet χ (cl F y) u = (cl F y).image (vtx χ u) from rfl]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    rfl
  rw [hsum]
  have h2 : ∀ g : V2 → ℤ, ∑ a ∈ cl F y, g a = g (F.L y) + g (F.L (y + 1)) := by
    intro g; unfold cl; exact Finset.sum_pair (L_ne F y)
  rw [h2, her _ ((mem_cl F).2 (Or.inl rfl)), her _ ((mem_cl F).2 (Or.inr rfl)), erase_first, erase_second,
    Finset.image_singleton, Finset.image_singleton]
  simp only [Finset.singleton_inj, vtx_eq_iff]
  rw [sign_vtx (card_cl F y) ((mem_cl F).2 (Or.inl rfl)), sign_vtx (card_cl F y) ((mem_cl F).2 (Or.inr rfl)), sign_second]
  split_ifs <;> ring

set_option maxHeartbeats 1600000 in
theorem cyc_of_bd {o : Finset V2 → ℤ} (hor : IsTopCycle χ o) (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1)
    {c : Finset (CPFVtx (Fin 2)) → ℤ}
    (hc : F1.bd (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2) (fun s => c s.1) = 0) :
    P6DIHCORE.Cyc (data F) (co F o c) := by
  intro x z
  change co F o c (x - 1) z + co F o c (x - 1) (z * tr F x) = co F o c x z + co F o c x (z * tr F x)
  have hT : ({vtx χ z (F.L x)} : Finset (CPFVtx (Fin 2))) ∈ F1.faces (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 2) := by
    rw [F1.Glue.mem_faces_iff]
    refine ⟨(F16.cpf_isComplex cs χ).2 _ (F1.Glue.mem_faces_iff.mp (HXP6S4CAux.cfacet_mem_faces (cl_mem F x) z)).1 _ ?_, by simp⟩
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact Finset.mem_image_of_mem _ ((mem_cl F).2 (Or.inl rfl))
  have h := congrFun hc ⟨_, hT⟩
  rw [F1.Bridge.bd_apply', ← (facet_bij F).sum_comp, Fintype.sum_prod_type] at h
  have hz : z ≠ z * tr F x := fun h1 => ne_one_of_eps (eps_refl (tr_refl F x)) (by simpa using h1.symm)
  have hterm : ∀ (y : ZMod (m + 2)) (u : W),
      F1.bdMatrix (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2) ⟨_, hT⟩
        ⟨cfacet χ (cl F y) u, HXP6S4CAux.cfacet_mem_faces (cl_mem F y) u⟩ * c (cfacet χ (cl F y) u) =
      (if y = x - 1 then (if u = z ∨ u = z * tr F x then e F o y * co F o c y u else 0) else 0) -
      (if y = x then (if u = z ∨ u = z * tr F x then e F o y * co F o c y u else 0) else 0) := by
    intro y u
    have hent := entry F x y u z
    have hb : F1.bdMatrix (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2) ⟨_, hT⟩
        ⟨cfacet χ (cl F y) u, HXP6S4CAux.cfacet_mem_faces (cl_mem F y) u⟩ = _ := hent
    rw [hb, co_inv F ho c y u]
    have hs := osign_sq (χ := χ) (cl F y) u
    simp only [show (y + 1 = x) = (y = x - 1) from propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩]
    unfold e
    generalize F1.sign (cl F y) (F.L y) = s1
    split_ifs <;> first
      | ring1
      | linear_combination (o (cl F y) * s1 * co F o c y u) * hs
      | linear_combination (-(o (cl F y) * s1 * co F o c y u)) * hs
      | (exfalso; tauto)
  have hpair : ∀ g : W → ℤ, ∑ u, (if u = z ∨ u = z * tr F x then g u else 0) = g z + g (z * tr F x) := by
    intro g
    rw [← Finset.sum_filter, show (Finset.univ.filter fun u : W => u = z ∨ u = z * tr F x) = {z, z * tr F x} by ext; simp,
      Finset.sum_pair hz]
  have h4 : ∑ y, ∑ u, ((if y = x - 1 then (if u = z ∨ u = z * tr F x then e F o y * co F o c y u else 0) else 0) -
      (if y = x then (if u = z ∨ u = z * tr F x then e F o y * co F o c y u else 0) else 0)) = 0 := by
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => (hterm y u).symm
  simp only [Finset.sum_sub_distrib] at h4
  have h5 : ∀ x' : ZMod (m + 2), ∑ y, ∑ u, (if y = x' then (if u = z ∨ u = z * tr F x then e F o y * co F o c y u else 0) else 0) =
      e F o x' * co F o c x' z + e F o x' * co F o c x' (z * tr F x) := by
    intro x'
    rw [Finset.sum_eq_single x']
    · simp only [ite_true]; rw [hpair]
    · intro y _ hy; simp [hy]
    · simp
  rw [h5, h5, e_step F hor x] at h4
  have h6 := e_sq F ho x
  linear_combination e F o x * h4 + (co F o c x z + co F o c x (z * tr F x) - co F o c (x - 1) z - co F o c (x - 1) (z * tr F x)) * h6

end P6DIHBR

namespace P6DIHFIN

open F1 F16 P6V P6DIHGEN P6DIHBR Classical

attribute [local instance] F16.CPFVtx.linearOrder P6V.rootOrder

set_option linter.unusedSectionVars false

local notation "V2" => Fin 2 →₀ ℝ

variable {m : ℕ} {W : Type} [Group W] [Finite W]

variable {cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W} {χ : Bicolouring cs} (F : Frame cs χ)

include F

noncomputable local instance (priority := low) instFW : Fintype W := Fintype.ofFinite W

theorem clusters_eq : clusters χ = Finset.univ.image (cl F) := by
  ext C; rw [mem_clusters F]; simp [eq_comm]

theorem sum_clusters (f : Finset V2 → ℤ) : ∑ C ∈ clusters χ, f C = ∑ x, f (cl F x) := by
  rw [clusters_eq F, Finset.sum_image (fun a _ b _ h => cl_inj F h)]

theorem card_clusters : (clusters χ).card = m + 2 := by
  rw [clusters_eq F, Finset.card_image_of_injective _ (cl_inj F), Finset.card_univ, ZMod.card]

theorem card_facets : (faces (cpf cs χ) 1).card = 2 * m * (m + 2) := by
  have h := Fintype.card_of_bijective (facet_bij F)
  rw [Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card (α := W), card_W F, Fintype.card_coe] at h
  have h2 : (faces (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1)).card = 2 * m * (m + 2) := by rw [← h]; ring
  exact h2

theorem partner_list (x y : ZMod (m + 2)) : R χ x y = 1 ∨ R χ x y = χ.prod false * χ.prod true ∨
    (∃ i, R χ x y = cs.simple i) ∨
    (cs.IsReflection (R χ x y) ∧ ∃ a ∈ aPos cs, F16.CoxeterSystem.geometricRepresentation cs (R χ x y) (lpt χ a) = lpt χ a) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have hT : ∀ n, cs.IsReflection (T χ n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => change cs.IsReflection (χ.prod true); rw [sb_eq F]; exact cs.isReflection_simple _
      | 1 => change cs.IsReflection (χ.prod false); rw [sw_eq F]; exact cs.isReflection_simple _
      | n + 2 => exact (ih n (by omega)).conj _
  unfold R Rn
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨F.w, sw_eq F⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨F.b, sb_eq F⟩))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr ⟨hT _, _, F.mem _, T_fix F (y.val + 1) (by omega)⟩))
  · exact Or.inr (Or.inl rfl)

/-- The column of a cluster. -/
noncomputable def ix (C : Finset V2) : ZMod (m + 2) := Function.invFun (cl F) C

theorem ix_cl (x : ZMod (m + 2)) : ix F (cl F x) = x := Function.leftInverse_invFun (cl_inj F) x

theorem section_of (y : ZMod (m + 2)) (z : W) :
    IsSection χ (fun C => z * (R χ (ix F C) y)⁻¹) ∧
      ∀ C ∈ clusters χ, joinedAt χ C (z * (R χ (ix F C) y)⁻¹) (cl F y) z := by
  constructor
  · intro C hC C' hC' a ha ha'
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hC
    obtain ⟨x', rfl⟩ := (mem_clusters F).1 hC'
    simp only [ix_cl]
    exact HXP6S4CAux.partner_vertices_agree (irr F) (cl_mem F y) (partner F x y) (partner F x' y) z ha ha'
  · intro C hC
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hC
    rw [ix_cl]
    exact (joined_iff F x y _ z).2 rfl

theorem link_of_section {q : Finset V2 → W} (hq : IsSection χ q) :
    ∃! p : Finset V2 × W, p.1 ∈ clusters χ ∧ ∀ C ∈ clusters χ, joinedAt χ C (q C) p.1 p.2 := by
  have hstep : ∀ x, q (cl F x) = q (cl F (x - 1)) ∨ q (cl F x) = q (cl F (x - 1)) * (data F).t x := by
    intro x
    have h := hq _ (cl_mem F x) _ (cl_mem F (x - 1)) (F.L x) ((mem_cl F).2 (Or.inl rfl))
      ((mem_cl F).2 (Or.inr (by rw [sub_add_cancel])))
    exact ((vtx_eq_iff F x x _ _).1 h).2
  obtain ⟨y, z, h⟩ := P6DIHCORE.section_eq_link (data F) (fun x => q (cl F x)) hstep
  refine ⟨(cl F y, z), ⟨cl_mem F y, ?_⟩, ?_⟩
  · intro C hC
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hC
    exact (joined_iff F x y _ z).2 (h x)
  · rintro ⟨D, z'⟩ ⟨hD, h'⟩
    obtain ⟨y', rfl⟩ := (mem_clusters F).1 hD
    have h2 : ∀ x, z' * ((data F).R x y')⁻¹ = z * ((data F).R x y)⁻¹ := by
      intro x
      rw [← h x]
      exact ((joined_iff F x y' _ z').1 (h' _ (cl_mem F x))).symm
    obtain ⟨h3, h4⟩ := P6DIHCORE.link_injective (data F) h2
    rw [h3, h4]

theorem neg_eq : negCluster (Fin 2) = cl F (-1) := by
  have hwb : F.w ≠ F.b := by
    intro h; have h1 := F.hw; rw [h, F.hb] at h1; exact Bool.noConfusion h1
  ext a
  simp only [negCluster, Finset.mem_image, Finset.mem_univ, true_and, mem_cl, F.neg, neg_add_cancel, F.zero]
  constructor
  · rintro ⟨i, rfl⟩
    rcases HXP5P91Aux.fin2_cases hwb i with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨F.b, rfl⟩
    · exact ⟨F.w, rfl⟩

theorem first_eq : firstCluster χ = cl F 0 := by
  have hwb : F.w ≠ F.b := by
    intro h; have h1 := F.hw; rw [h, F.hb] at h1; exact Bool.noConfusion h1
  ext a
  simp only [firstCluster, Finset.mem_image, Finset.mem_univ, true_and, mem_cl, zero_add, F.zero, F.one]
  constructor
  · rintro ⟨i, rfl⟩
    rcases HXP5P91Aux.fin2_cases hwb i with rfl | rfl
    · left; simp [F.hw]
    · right; simp [F.hb]
  · rintro (rfl | rfl)
    · exact ⟨F.w, by simp [F.hw]⟩
    · exact ⟨F.b, by simp [F.hb]⟩

theorem inBasis_iff (y : ZMod (m + 2)) (z : W) : InBasis χ (cl F y, z) ↔ P6DIHCORE.InB (data F) y z := by
  unfold InBasis P6DIHCORE.InB
  change _ ↔ (eps cs z = -sg m y ∨ _)
  simp only [cl_mem F y, true_and, neg_eq F, first_eq F, (cl_inj F).eq_iff, ne_eq, ← eps_even, ← eps_odd, sg]
  by_cases h : y = -1
  · have h0 : (-1 : ZMod (m + 2)) ≠ 0 := fun h1 => one_ne F (by linear_combination -h1)
    simp [h, h0]
  · simp [h]

theorem inBasis_mem {p : Finset V2 × W} (h : InBasis χ p) : ∃ y, p.1 = cl F y := (mem_clusters F).1 h.1

/-- The index set of the basis in columns. -/
theorem card_basis : {p | InBasis χ p}.ncard = (m + 1) ^ 2 := by
  have h1 : {p | InBasis χ p} = (fun p : ZMod (m + 2) × W => (cl F p.1, p.2)) ''
      ((Finset.univ.filter fun p : ZMod (m + 2) × W => P6DIHCORE.InB (data F) p.1 p.2 : Finset _) : Set _) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := inBasis_mem F h
      refine ⟨(y, p.2), ?_, by rw [← hy]⟩
      rw [← inBasis_iff, ← hy]; exact h
    · rintro ⟨q, hq, rfl⟩
      exact (inBasis_iff F _ _).2 hq
  have hinj : Function.Injective (fun p : ZMod (m + 2) × W => (cl F p.1, p.2)) := by
    intro a b h
    have h' : (cl F a.1, a.2) = (cl F b.1, b.2) := h
    exact Prod.ext (cl_inj F (Prod.ext_iff.1 h').1) (Prod.ext_iff.1 h').2
  rw [h1, Set.ncard_image_of_injective _ hinj,
    Set.ncard_coe_finset]
  have h2 : (Finset.univ.filter fun p : ZMod (m + 2) × W => P6DIHCORE.InB (data F) p.1 p.2) =
      insert (0, 1) (Finset.univ.filter fun p : ZMod (m + 2) × W => eps cs p.2 = -sg m p.1) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Prod.ext_iff]
    simp only [Finset.mem_univ, true_and]
    change (eps cs p.2 = -sg m p.1 ∨ (p.1 = 0 ∧ p.2 = 1)) ↔ ((p.1 = 0 ∧ p.2 = 1) ∨ eps cs p.2 = -sg m p.1)
    exact or_comm
  have hs0 : sg m 0 = 1 := (data F).σ_zero
  rw [h2, Finset.card_insert_of_notMem (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_one, hs0]; decide)]
  have h3 : (Finset.univ.filter fun p : ZMod (m + 2) × W => eps cs p.2 = -sg m p.1).card = (m + 2) * m := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have : ∀ x : ZMod (m + 2), ∑ g : W, (if eps cs g = -sg m x then 1 else 0) = m := by
      intro x; rw [← Finset.card_filter]; exact card_filter F _
    simp only [this, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [h3]; ring

variable {o : Finset V2 → ℤ}

/-- Combinations of link cycles, in columns. -/
theorem sum_LKc (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) (k : Finset V2 → W → ℤ) (x : ZMod (m + 2)) (u : W) :
    ∑ D ∈ clusters χ, ∑ z : W, k D z * LKc χ o D z (cfacet χ (cl F x) u) =
      o (cl F x) * osign χ (cl F x) u * ∑ y, ∑ z, k (cl F y) z * P6DIHCORE.lk (data F) y z x u := by
  rw [sum_clusters F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [LKc_cfacet]; ring

theorem unit_sq (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) (x : ZMod (m + 2)) (u : W) :
    (o (cl F x) * osign χ (cl F x) u) * (o (cl F x) * osign χ (cl F x) u) = 1 := by
  have h1 : o (cl F x) * o (cl F x) = 1 := by rcases ho _ (cl_mem F x) with h | h <;> rw [h] <;> rfl
  have h2 := osign_sq (χ := χ) (cl F x) u
  linear_combination (osign χ (cl F x) u * osign χ (cl F x) u) * h1 + h2

/-- Each cycle has exactly one expression in the link cycles of the index set. -/
theorem basis_expr (hor : IsTopCycle χ o) (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1)
    {c : Finset (CPFVtx (Fin 2)) → ℤ}
    (hc : bd (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2) (fun s => c s.1) = 0) :
    ∃! k : Finset V2 × W → ℤ, (∀ p, ¬ InBasis χ p → k p = 0) ∧
      ∀ s ∈ faces (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1), c s = ∑ D ∈ clusters χ, ∑ z : W, k (D, z) * LKc χ o D z s := by
  obtain ⟨k, hk, hk2⟩ := P6DIHCORE.basis_exists (data F) (cyc_of_bd F hor ho hc)
  refine ⟨fun p => if InBasis χ p then k (ix F p.1) p.2 else 0, ⟨fun p hp => ite_eq_right hp, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨C, hC, u, rfl⟩ := P6DIHLINK.top_cfacet hs
    obtain ⟨x, rfl⟩ := (mem_clusters F).1 hC
    rw [sum_LKc F ho (fun D z => if InBasis χ (D, z) then k (ix F D) z else 0), co_inv F ho c x u, hk2 x u]
    congr 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [ix_cl]
    by_cases h : InBasis χ (cl F y, z)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact hk y z (fun h2 => h ((inBasis_iff F y z).2 h2))
  · rintro k' ⟨hk1, hk3⟩
    funext p
    by_cases hp : InBasis χ p
    · rw [ite_eq_left hp]
      obtain ⟨y, hy⟩ := inBasis_mem F hp
      have h0 := P6DIHCORE.basis_unique (data F) (k := fun y z => k' (cl F y, z) - k y z) ?_ ?_ y p.2
      · rw [hy, ix_cl]
        have : p = (cl F y, p.2) := Prod.ext hy rfl
        rw [this]; linarith
      · intro y z h
        have h1 := hk1 (cl F y, z) (fun h2 => h ((inBasis_iff F y z).1 h2))
        have h2 := hk y z h
        simp only [h1, h2, sub_zero]
      · intro x u
        have h1 := hk3 _ (HXP6S4CAux.cfacet_mem_faces (cl_mem F x) u)
        rw [sum_LKc F ho (fun D z => k' (D, z)), co_inv F ho c x u, hk2 x u] at h1
        have h2 := unit_sq F ho x u
        have h3 : ∑ y, ∑ z, k y z * P6DIHCORE.lk (data F) y z x u = ∑ y, ∑ z, k' (cl F y, z) * P6DIHCORE.lk (data F) y z x u := by
          have h4 := congrArg (fun t => (o (cl F x) * osign χ (cl F x) u) * t) h1
          simp only [← mul_assoc] at h4
          simp only [mul_assoc (o (cl F x) * osign χ (cl F x) u * o (cl F x))] at h4
          have h5 : o (cl F x) * osign χ (cl F x) u * o (cl F x) * osign χ (cl F x) u = 1 := by linear_combination h2
          linear_combination h4 + (∑ y, ∑ z, k' (cl F y, z) * P6DIHCORE.lk (data F) y z x u - ∑ y, ∑ z, k y z * P6DIHCORE.lk (data F) y z x u) * h5
        simp only [sub_mul, Finset.sum_sub_distrib, h3, sub_self]
    · rw [ite_eq_right hp]; exact hk1 p hp

/-- The rank of the group of cycles. -/
theorem rank_cycles (hor : IsTopCycle χ o) (ho : ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1) :
    Module.finrank ℤ (LinearMap.ker (bd (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2))) = (m + 1) ^ 2 := by
  let X := faces (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1)
  let S : Finset (Finset V2 × W) := (clusters χ ×ˢ (Finset.univ : Finset W)).filter (InBasis χ)
  have hS : ∀ p, p ∈ S ↔ InBasis χ p := fun p => by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, and_iff_right_iff_imp]
    exact fun h => h.1
  have hcard : S.card = (m + 1) ^ 2 := by
    rw [← card_basis F, ← Set.ncard_coe_finset]
    congr 1
    ext p; exact hS p
  let ext0 (k : S → ℤ) (p : Finset V2 × W) : ℤ := if h : p ∈ S then k ⟨p, h⟩ else 0
  have ext_sum : ∀ (k : S → ℤ) (s : Finset (CPFVtx (Fin 2))),
      ∑ D ∈ clusters χ, ∑ z : W, ext0 k (D, z) * LKc χ o D z s = ∑ p : S, k p * LKc χ o p.1.1 p.1.2 s := by
    intro k s
    have h1 : ∑ D ∈ clusters χ, ∑ z : W, ext0 k (D, z) * LKc χ o D z s =
        ∑ p ∈ clusters χ ×ˢ (Finset.univ : Finset W), ext0 k p * LKc χ o p.1 p.2 s :=
      (Finset.sum_product' _ _ (fun D z => ext0 k (D, z) * LKc χ o D z s)).symm
    have h2 : ∑ p ∈ S, ext0 k p * LKc χ o p.1 p.2 s =
        ∑ p ∈ clusters χ ×ˢ (Finset.univ : Finset W), ext0 k p * LKc χ o p.1 p.2 s :=
      Finset.sum_subset (Finset.filter_subset _ _) (fun p _ hp => by simp only [ext0, dite_eq_right hp, zero_mul])
    rw [h1, ← h2, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ext0, dite_eq_left p.2]
  let f : (S → ℤ) →ₗ[ℤ] (X → ℤ) :=
    { toFun := fun k s => ∑ p : S, k p * LKc χ o p.1.1 p.1.2 s.1
      map_add' := fun a b => by
        funext s; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hcyc : ∀ k, f k ∈ LinearMap.ker (bd (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2)) := by
    intro k
    rw [LinearMap.mem_ker]
    have : f k = ∑ p : S, k p • (fun s : X => LKc χ o p.1.1 p.1.2 s.1) := by
      funext s; simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [this, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hD := ((hS p.1).1 p.2).1
    rw [map_smul, HXP6S4CAux.cycle_of_partner_exists (irr F) hD
      (fun C hC => HXP6S4CAux.partner_exists (irr F) hC hD) hor p.1.2, smul_zero]
  let g := f.codRestrict _ hcyc
  have hg : Function.Bijective g := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro k hk
      have h0 : bd (cpf cs χ) ((Fintype.card (Fin 2) : ℤ) - 1) ((Fintype.card (Fin 2) : ℤ) - 2)
          (fun s => (fun _ : Finset (CPFVtx (Fin 2)) => (0 : ℤ)) s.1) = 0 := map_zero _
      obtain ⟨_, _, huniq⟩ := basis_expr F hor ho (c := fun _ => 0) h0
      have e1 := huniq (ext0 k) ⟨fun p hp => dite_eq_right (fun h => hp ((hS p).1 h)), fun s hs => by
        rw [ext_sum]
        exact (congrFun (congrArg Subtype.val hk) ⟨s, hs⟩).symm⟩
      have e2 := huniq (fun _ => 0) ⟨fun _ _ => rfl, fun s hs => by simp⟩
      funext p
      have e3 := congrFun (e1.trans e2.symm) p.1
      change k p = 0
      simpa only [ext0, dite_eq_left p.2] using e3
    · rintro ⟨c, hc⟩
      let c' : Finset (CPFVtx (Fin 2)) → ℤ := fun s => if h : s ∈ X then c ⟨s, h⟩ else 0
      have hc' : (fun s : X => c' s.1) = c := by funext s; simp only [c', dite_eq_left s.2]
      obtain ⟨k, ⟨hk1, hk2⟩, _⟩ := basis_expr F hor ho (c := c') (by
        change bd _ _ _ (fun s : X => c' s.1) = 0
        rw [hc']; exact LinearMap.mem_ker.mp hc)
      refine ⟨fun p => k p.1, Subtype.ext ?_⟩
      funext s
      change ∑ p : S, k p.1 * LKc χ o p.1.1 p.1.2 s.1 = c s
      rw [← congrFun hc' s, hk2 s.1 s.2, ← ext_sum (fun p => k p.1)]
      refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun z _ => ?_
      congr 1
      by_cases h : (D, z) ∈ S
      · simp only [ext0, dite_eq_left h]
      · simp only [ext0, dite_eq_right h]; exact (hk1 _ (fun h2 => h ((hS _).2 h2))).symm
  rw [← (LinearEquiv.ofBijective g hg).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]

theorem link_path (D : Finset V2) (hD : D ∈ clusters χ) (z : W) (q : Finset V2 → W)
    (hq : ∀ C ∈ clusters χ, joinedAt χ C (q C) D z) (s : Finset (CPFVtx (Fin 2))) :
    LKc χ o D z s = pathChain χ o q s := by
  have hp : ∀ C ∈ clusters χ, Partner χ C D ((q C)⁻¹ * z) := fun C hC => HXP6JUAux.joinedAt_iff_partner.1 (hq C hC)
  rw [HXP6S4CAux.LKc_of_partners (irr F) hD (fun C => (q C)⁻¹ * z) hp, pathChain]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [show z * ((q C)⁻¹ * z)⁻¹ = q C by group]

open private coefficient coefficient_cycle coefficient_unit from Library.MilnorTools.IncidenceInOrder

include F in
theorem orientation : ∃ o : Finset V2 → ℤ, IsTopCycle χ o ∧ ∀ C ∈ clusters χ, o C = 1 ∨ o C = -1 := by
  have h2 : 1 + 1 = Fintype.card (Fin 2) := by simp
  let e := Fintype.equivFinOfCardEq h2.symm
  refine ⟨coefficient χ e, coefficient_cycle χ e h2 (irr F) (by simp), ?_⟩
  intro C hC
  obtain ⟨h3, h4⟩ := HXP6S4CAux.cluster_iff_top_face.1 hC
  exact coefficient_unit χ e h3 (by rw [h4, ← h2])

end P6DIHFIN
