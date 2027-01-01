/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.EGamGam

@[expose] public section

/-!
# The products of the reflections of one colour on the geometric representation

HAND PROOF.
1. The first group of statements gives, in one notation, the known formulas of the geometric representation: the Gram matrix `B(α_i, α_j) = -cos(π/M_ij)`, the reflection `s_i v = v - 2 B(α_i, v) α_i`, and the action law.
2. If two different nodes have the same colour, their reflections commute, so `(s_i s_j)² = 1` and `M_ij` divides `2`. It is not `1`, so it is `2`, and the two simple roots are orthogonal.
3. `prod_mul_self`: the product `c` of the reflections of one colour is a product of commuting involutions, so `c² = 1`.
4. `noncommProd_apply`: by induction on the set of nodes, `c v = v - ∑_i 2 B(α_i, v) α_i`. In the step the new root is orthogonal to the roots of the sum, so the sum does not change its product with `v`.
5. `prod_simpleRoot_self`: for `v = α_t` of the same colour only the term `i = t` is not `0`, so `c α_t = -α_t`.

FIDELITY. This is a support file and states no printed result. The simple roots have length `1`.
-/

namespace P1L41

open F1 F16 FUSS P1OF

/-- The colouring `(K, J)`: the colours exchanged. -/
def swapC {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

end P1L41

namespace HXP1L41Aux

open F16 FUSS P1OF P1L41

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

namespace Bridge

open Real

/-- The Gram matrix: `B(a α_i, b α_j) = a b (-cos (π / M i j))`. -/
theorem geometricForm_single_single (i j : B) (a b : ℝ) :
    CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * -cos (π / M i j) :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_single M i j a b

/-- `B(α_i, α_j) = -cos (π / M i j)`. -/
theorem geometricForm_simpleRoot_simpleRoot (i j : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -cos (π / M i j) := by
  rw [simpleRoot, simpleRoot, geometricForm_single_single, one_mul, one_mul]

/-- `B(α_i, α_i) = 1`. -/
theorem geometricForm_simpleRoot_self (i : B) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot i) = 1 :=
  F2.CoxGeom.CoxeterMatrix.geometricForm_single_self M i

/-- The reflection formula `s_i v = v - 2 B(α_i, v) α_i`. -/
theorem geometricReflection_apply (i : B) (v : B →₀ ℝ) :
    CoxeterMatrix.geometricReflection M i v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i :=
  F2.CoxGeom.CoxeterMatrix.geometricReflection_apply M i v

/-- `σ (s i)` is the `i`-th geometric reflection. -/
theorem geometricRepresentation_simple (cs : CoxeterSystem M W) (i : B) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) = CoxeterMatrix.geometricReflection M i :=
  F2.CoxGeom.CoxeterSystem.geometricRepresentation_simple cs i

/-- `σ (s i) v = v - 2 B(α_i, v) α_i`. -/
theorem geometricRepresentation_simple_apply (cs : CoxeterSystem M W) (i : B) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (cs.simple i) v =
      v - (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  rw [geometricRepresentation_simple, geometricReflection_apply]

/-- `σ` is a left action: `σ (w w') v = σ w (σ w' v)`. -/
theorem geometricRepresentation_mul_apply (cs : CoxeterSystem M W) (w w' : W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (w * w') v =
      CoxeterSystem.geometricRepresentation cs w (CoxeterSystem.geometricRepresentation cs w' v) := by
  rw [map_mul, Module.End.mul_apply]

theorem geometricRepresentation_one_apply (cs : CoxeterSystem M W) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs 1 v = v := by
  rw [map_one, Module.End.one_apply]

end Bridge

open Real

theorem coxeterMatrix_eq_two_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i j : B}
    (hij : i ≠ j) (h : χ.colour i = χ.colour j) : M i j = 2 := by
  have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [(χ.comm i j h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
  have hd : M i j ∣ 2 := by
    rw [← F2.CoxGeom.CoxeterSystem.orderOf_simple_mul_simple cs i j]
    exact orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
  · exact absurd h1 (M.off_diagonal i j hij)
  · exact h1

/-- Distinct simple roots of one colour are orthogonal: `B(α_i, α_j) = 0`. -/
theorem geometricForm_simpleRoot_eq_zero_of_colour_eq {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) (h : χ.colour i = χ.colour j) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [Bridge.geometricForm_simpleRoot_simpleRoot, coxeterMatrix_eq_two_of_colour_eq χ hij h]
  simp [Real.cos_pi_div_two]

theorem noncommProd_mul_self_of_forall {α β : Type*} [Monoid β] (s : Finset α) (f : α → β)
    (comm : (s : Set α).Pairwise (Function.onFun Commute f)) (hf : ∀ i ∈ s, f i * f i = 1) :
    s.noncommProd f comm * s.noncommProd f comm = 1 := by
  rw [← Finset.noncommProd_mul_distrib f f comm comm comm,
    Finset.noncommProd_eq_pow_card _ _ _ 1 (fun x hx => by simpa using hf x hx), one_pow]

/-- Internal: a colour-class product is an involution. -/
theorem prod_mul_self [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  unfold Bicolouring.prod
  exact noncommProd_mul_self_of_forall _ _ _ (fun i _ => cs.simple_mul_simple_self i)

theorem noncommProd_apply (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ)
    (S : Finset B) (hS : ∀ i ∈ S, χ.colour i = b)
    (comm : (S : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    CoxeterSystem.geometricRepresentation cs (S.noncommProd cs.simple comm) v =
      v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Bridge.geometricRepresentation_one_apply, Finset.sum_empty, sub_zero]
  | insert a S ha ih =>
    have hS' : ∀ i ∈ S, χ.colour i = b := fun i hi => hS i (Finset.mem_insert_of_mem hi)
    have h0 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hcol : χ.colour a = χ.colour i :=
        (hS a (Finset.mem_insert_self a S)).trans (hS i (Finset.mem_insert_of_mem hi)).symm
      rw [map_smul, geometricForm_simpleRoot_eq_zero_of_colour_eq χ hai hcol, smul_zero]
    have h1 : CoxeterMatrix.geometricForm M (simpleRoot a)
        (v - ∑ i ∈ S, (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i) =
          CoxeterMatrix.geometricForm M (simpleRoot a) v := by
      rw [map_sub, h0, sub_zero]
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha, Bridge.geometricRepresentation_mul_apply,
      ih hS', Bridge.geometricRepresentation_simple_apply, h1, Finset.sum_insert ha]
    abel

theorem prod_apply' [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  unfold Bicolouring.prod
  exact noncommProd_apply cs χ b v _ (fun i hi => (Finset.mem_filter.mp hi).2) _

theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t := by
  subst ht
  rw [prod_apply', Finset.sum_eq_single t]
  · rw [Bridge.geometricForm_simpleRoot_self]
    module
  · intro i hi hit
    rw [geometricForm_simpleRoot_eq_zero_of_colour_eq χ hit (Finset.mem_filter.mp hi).2, mul_zero,
      zero_smul]
  · intro ht
    exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)).elim

section Positions

variable [Fintype B] (χ : Bicolouring cs)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

local notation "T" => fun e : Bool => σ (χ.prod e)

def phase (b : Bool) (k : ℕ) : Bool := if Even k then b else !b

@[simp] theorem phase_zero (b : Bool) : phase b 0 = b := by simp [phase]

@[simp] theorem phase_succ (b : Bool) (k : ℕ) : phase b (k+1) = !(phase b k) := by
  by_cases hk : Even k <;> simp [phase, Nat.even_add_one, hk]

noncomputable def block (e : Bool) (k : ℕ) : W := altProd (χ.prod e) (χ.prod (!e)) k

@[simp] theorem block_zero (e : Bool) : block χ e 0 = 1 := rfl

noncomputable def walkRoot (i : B) (n : ℕ) :=
  σ (block χ (phase (χ.colour i) n) n) (simpleRoot i)

@[simp] theorem walk_zero (i : B) : walkRoot χ i 0 = simpleRoot i := by
  simp [walkRoot, Bridge.geometricRepresentation_one_apply]

end Positions

section Compatibility

variable [Fintype B] (χ : Bicolouring cs)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

local notation "T" => fun e : Bool => σ (χ.prod e)

@[simp] theorem swap_swap : swapC (swapC χ) = χ := by
  cases χ with
  | mk col h => simp [swapC]

end Compatibility

end HXP1L41Aux
