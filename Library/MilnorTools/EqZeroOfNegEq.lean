/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step44.RLift
public import Library.ParkingComplex.Step44.OptApi

@[expose] public section

/-!
# The dihedral case: the almost positive roots of I₂(m) form a cycle

HAND PROOF. Let the diagram have two nodes with label `m ≥ 3`. The two nodes have different colours: nodes of one colour commute, and then the product of the
two reflections would have order at most 2. So the colour products are the two simple reflections (`prod_eq`), and the Coxeter number is `m` (`order_eq`).

Each of the levels `0, …, m + 1` has exactly one element (`level_singleton`), the levels are a partition of the almost positive roots, and the rotation raises
the level by 2. So the map from `ℤ/(m+2)` that takes `z` to the root of level `z` is a bijection `L`, with `R L(z) = L(z+2)` (`cycle_coordinates`). `L(0)` and
`L(-1)` are the two negative simple roots, and `L(1)` is a positive simple root; the value at `-1` follows because the rotation is injective.

`neighbours_negative`: a positive root that is compatible with `-α_i` has coefficient 0 at `α_i`. It has norm 1, so it is the other simple root. The negative
roots are done by cases.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace HXP5P91Aux

open F1 F16

local notation:max "rotation(" cs ")" => (CoxeterSystem.simple cs 0 * CoxeterSystem.simple cs 1)

local notation:max "rowDet(" x ", " y ")" => Matrix.det !![x 0, x 1; y 0, y 1]

local notation:max "fixedOrbit(" cs ", " x ", " v ")" =>
  Set.Finite.toFinset (Set.Finite.inter_of_left
    (Set.finite_range (fun g => F16.CoxeterSystem.geometricRepresentation cs g x))
    (Function.fixedPoints (F16.CoxeterSystem.geometricRepresentation cs v)))

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem I_apply_01 (k : ℕ) : (CoxeterMatrix.I k) 0 1 = k + 2 := by
  first
  | rfl
  | simp [CoxeterMatrix.I]

section Dih

variable {m : ℕ} {W : Type} [Group W]

/-- The two nodes of `I_2(m)`, `m ≥ 3`, have different colours (the simple reflections do not commute). -/
theorem colour_ne (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) :
    χ.colour 0 ≠ χ.colour 1 := by
  intro h
  have hc := χ.comm 0 1 h
  have h2 : (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
    calc (cs.simple 0 * cs.simple 1) ^ 2 = cs.simple 0 * (cs.simple 1 * cs.simple 0) * cs.simple 1 := by
          rw [pow_two]; simp only [mul_assoc]
      _ = cs.simple 0 * (cs.simple 0 * cs.simple 1) * cs.simple 1 := by rw [← hc.eq]
      _ = 1 := by simp [mul_assoc]
  have hd := orderOf_dvd_of_pow_eq_one h2
  rw [F16.Glue.orderOf_simple_mul_simple cs 0 1, I_apply_01] at hd
  have := Nat.le_of_dvd (by norm_num) hd
  omega

theorem colour_inj (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    {i j : Fin 2} (h : χ.colour i = χ.colour j) : i = j := by
  have h01 := colour_ne hm cs χ
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h h01
  · exact absurd h.symm h01
  · rfl

theorem fin2_cases {i j : Fin 2} (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases k with ⟨k, hk⟩
  simp only [ne_eq, Fin.mk.injEq] at hij ⊢
  omega

theorem exists_colour (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    (e : Bool) : ∃ j, χ.colour j = e := by
  have h01 := colour_ne hm cs χ
  by_cases h : χ.colour 0 = e
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    revert h01 h
    generalize χ.colour 0 = x
    generalize χ.colour 1 = y
    intro h01 h
    cases x <;> cases y <;> cases e <;> simp_all

/-- `I_2(m)`, `m ≥ 3`, is irreducible. -/
theorem irred (hm : 3 ≤ m) : IsIrreducible (CoxeterMatrix.I (m - 2)) := by
  refine ⟨⟨0⟩, ?_⟩
  have hadj : (coxeterGraph (CoxeterMatrix.I (m - 2))).Adj 0 1 := by
    unfold coxeterGraph
    rw [SimpleGraph.fromRel_adj]
    refine ⟨by decide, Or.inl ?_⟩
    rw [I_apply_01]
    omega
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  fin_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable

end Dih

section Plane

variable {k : ℕ}

local notation "Bf" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I k)

theorem coords {i j : Fin 2} (hij : i ≠ j) (v : Fin 2 →₀ ℝ) :
    v = v j • simpleRoot j + v i • simpleRoot i := by
  ext l
  rcases fin2_cases hij l with rfl | rfl
  · simp [simpleRoot, Finsupp.single_apply, hij]
  · simp [simpleRoot, Finsupp.single_apply, hij.symm]

theorem form_self {i j : Fin 2} (hij : i ≠ j) (v : Fin 2 →₀ ℝ) :
    Bf v v = v j ^ 2 + v i ^ 2 + 2 * (v j * v i) * Bf (simpleRoot j) (simpleRoot i) := by
  conv_lhs => rw [coords hij v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    F16.Glue.geometricForm_simpleRoot_self]
  rw [F16.Glue.geometricForm_comm (simpleRoot i) (simpleRoot j)]
  ring

end Plane

section Fixed

variable {m : ℕ} {W : Type} [Group W]

/-- A root has `B(a, a) = 1`. -/
theorem form_root_self {B : Type} {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ roots cs) : F16.CoxeterMatrix.geometricForm M a a = 1 := by
  obtain ⟨w, k, rfl⟩ := ha
  exact F16.Glue.geometricForm_root_self cs w k

end Fixed

section Orbits

variable {m : ℕ} {W : Type} [Group W]

theorem I_apply_ne (k : ℕ) {i j : Fin 2} (h : i ≠ j) : (CoxeterMatrix.I k) i j = k + 2 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · first | rfl | simp [CoxeterMatrix.I]
  · first | rfl | simp [CoxeterMatrix.I]
  · exact absurd rfl h

/-- In `I_2(m)` the class product of colour `e` is the simple reflection of the node of colour `e`. -/
theorem prod_eq (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)
    {e : Bool} {j : Fin 2} (hj : χ.colour j = e) : χ.prod e = cs.simple j := by
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro v
  rw [F44.Bridge.prod_apply, F16.Glue.geometricRepresentation_simple_apply]
  have hf : (Finset.univ.filter fun i => χ.colour i = e) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      exact colour_inj hm cs χ (hi.trans hj.symm)
    · rintro rfl
      exact hj
  rw [hf, Finset.sum_singleton]

/-- The Coxeter number of `I_2(m)`: `h = m`. -/
theorem order_eq (hm : 3 ≤ m) (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs) :
    χ.order = m := by
  obtain ⟨b, hb⟩ := exists_colour hm cs χ true
  obtain ⟨w, hw⟩ := exists_colour hm cs χ false
  have hbw : b ≠ w := by
    rintro rfl
    rw [hb] at hw
    exact Bool.noConfusion hw
  unfold Bicolouring.order
  rw [prod_eq hm cs χ hb, prod_eq hm cs χ hw, F16.Glue.orderOf_simple_mul_simple, I_apply_ne _ hbw]
  omega

variable [Finite W]

end Orbits

section Plane2

variable {m : ℕ} {W : Type} [Group W]

@[simp] theorem sr00 : (simpleRoot (0 : Fin 2) : Fin 2 →₀ ℝ) 0 = 1 := by simp [simpleRoot]

@[simp] theorem sr01 : (simpleRoot (0 : Fin 2) : Fin 2 →₀ ℝ) 1 = 0 := by simp [simpleRoot]

@[simp] theorem sr10 : (simpleRoot (1 : Fin 2) : Fin 2 →₀ ℝ) 0 = 0 := by simp [simpleRoot]

@[simp] theorem sr11 : (simpleRoot (1 : Fin 2) : Fin 2 →₀ ℝ) 1 = 1 := by simp [simpleRoot]

variable [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)

local notation "form" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2))

end Plane2

section Points

variable {m : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W)
  (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm (CoxeterMatrix.I (m - 2))

theorem sr_apply (i k : Fin 2) : (simpleRoot i : Fin 2 →₀ ℝ) k = if i = k then 1 else 0 :=
  Finsupp.single_apply

end Points

section Cycle

variable {m : ℕ} {W : Type} [Group W] [Finite W]

variable (cs : CoxeterSystem (CoxeterMatrix.I (m - 2)) W) (χ : Bicolouring cs)

local notation "Z" => ZMod (m + 2)

local notation "V" => Fin 2 →₀ ℝ

theorem level_singleton (hm : 3 ≤ m) (k : ℕ) : ∃! a, a ∈ lev χ k := by
  let e : Bool := if k % 2 = 0 then false else true
  obtain ⟨j, hj⟩ := exists_colour hm cs χ e
  have he (i : Fin 2) : (if k % 2 = 0 then χ.colour i else !χ.colour i) = false ↔ χ.colour i = e := by
    dsimp [e]
    split <;> cases χ.colour i <;> decide
  refine ⟨F20.qWalk (F44.Bridge.to20 χ) j k, (F44.OptApi.l1_mem_lev_iff cs χ k _).2
    ⟨j, (he j).2 hj, rfl⟩, ?_⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := (F44.OptApi.l1_mem_lev_iff cs χ k _).1 ha
  rw [colour_inj hm cs χ ((he i).1 hi |>.trans hj.symm)]

theorem cycle_coordinates (hm : 3 ≤ m) {w b : Fin 2}
    (hw : χ.colour w = false) (hb : χ.colour b = true) :
    ∃ L : Z → V, Function.Injective L ∧ (∀ z, L z ∈ aPos cs) ∧
      (∀ a ∈ aPos cs, ∃ z, L z = a) ∧ (∀ z, Rphi χ (L z) = L (z+2)) ∧
      L 0 = -simpleRoot w ∧ L 1 = simpleRoot b ∧ L (-1) = -simpleRoot b := by
  classical
  let L (z : Z) := (level_singleton cs χ hm z.val).choose
  have hL (z : Z) := (level_singleton cs χ hm z.val).choose_spec
  have hv (z : Z) : z.val ≤ χ.order + 1 := by
    rw [order_eq hm cs χ]
    have := ZMod.val_lt z
    omega
  have hA (z : Z) : L z ∈ aPos cs :=
    F44.OptApi.levels_sub cs χ _ (hv z) (hL z).1
  have hR (z : Z) : Rphi χ (L z) = L (z+2) := by
    apply (hL (z+2)).2
    have h := F44.OptApi.levels_shift cs (irred hm) χ _ (hv z)
    rw [order_eq hm cs χ] at h
    rw [ZMod.val_add, ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega : 2 < m+2), ← h]
    exact ⟨_, (hL z).1, rfl⟩
  refine ⟨L, ?_, hA, ?_, hR, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i, -, hi⟩ := F44.OptApi.levels_part cs (irred hm) χ _ (hA x)
    apply ZMod.val_injective
    exact (hi _ ⟨hv x, (hL x).1⟩).trans (hi _ ⟨hv y, hxy ▸ (hL y).1⟩).symm
  · intro a ha
    obtain ⟨k, ⟨hk, hka⟩, -⟩ := F44.OptApi.levels_part cs (irred hm) χ a ha
    have hk' : k < m+2 := by rw [order_eq hm cs χ] at hk; omega
    refine ⟨(k : Z), Eq.symm ((hL (k : Z)).2 a ?_)⟩
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk']
  · exact ((hL 0).2 _ ((F44.Bridge.mem_lev_zero χ _).2 ⟨w, hw, rfl⟩)).symm
  · have hone : L 1 = simpleRoot b := by
      symm
      apply (hL 1).2
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < m+2)]
      exact (F44.Bridge.mem_lev_one χ _).2 ⟨b, hb, rfl⟩
    refine ⟨hone, (F44.Bridge.rphi_bijOn cs χ).injOn (hA _) (F44.Vert.neg_simpleRoot_mem_aPos cs b) ?_⟩
    rw [hR, show (-1 : Z) + 2 = 1 by ring, hone, F44.Vert.rphi_black χ hb]

theorem neighbours_negative (hm : 3 ≤ m) {w b : Fin 2} (hwb : w ≠ b)
    {a : V} (ha : a ∈ aPos cs) :
    Compat χ (-simpleRoot w) a ↔ a = simpleRoot b ∨ a = -simpleRoot b := by
  constructor
  · intro hc
    rcases (F44.Bridge.mem_aPos cs _).1 ha with hp | ⟨i, rfl⟩
    · left
      have h0 := (F44.Bridge.compat_neg_simpleRoot cs (irred hm) χ w hp).1 hc
      have hn := form_root_self cs hp.1
      rw [form_self hwb, h0] at hn
      have hs : a b ^ 2 = 1 := by simpa using hn
      have hb : a b = 1 := by nlinarith [hp.2 b, sq_nonneg (a b - 1)]
      rw [coords hwb a, hb, h0, zero_smul, one_smul, add_zero]
    · rcases fin2_cases hwb i with rfl | rfl
      · exact False.elim (F44.Bridge.not_compat_self cs (irred hm) χ _ hc)
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · apply (F44.Bridge.compat_neg_simpleRoot cs (irred hm) χ w
        ⟨F16.Glue.simpleRoot_mem_roots cs b, ?_⟩).2
      · simp [sr_apply, hwb.symm]
      · intro i
        simp only [sr_apply]
        split <;> norm_num
    · exact F44.Bridge.compat_neg_neg cs (irred hm) χ hwb

end Cycle

end HXP5P91Aux
