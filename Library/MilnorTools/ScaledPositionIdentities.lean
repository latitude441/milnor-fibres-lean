/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step66.Colour
public import Library.ParkingComplex.Step41.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step72.Rot
public import Library.MilnorTools.PosAddTwo
public import Library.MilnorTools.ConjugateOfSignChange
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The Euler form on the two parts of a cut expansion has one sign

HAND PROOF. `c` is the Coxeter element of a two-colouring, `h` its order, and `B` the form. The Euler form is `E(u, v) = B(u, x)` with `(1 - c) x = v`, and `E(u, v) + E(v, u) = B(u, v)` (`euler_symmetrize`). A slot is a time with a node of the colour of this time, and its position vector is the image of a simple root under the frame of the time.
(1) Lifts and slots. Each almost positive root has a level from `0` to `h + 1`, and its lifts are at the times `level + k(h + 2)`. Each lift is at exactly one slot of its time (`lift_node`). The slots of the times `0` and `1` are the lifts of simple roots up to sign, and the rotation moves the time by `2`, so each slot is a lift (`covered`, `liftSlot_bijective`).
(2) Chronology. For lifts `u, v` of different labels with `0 ≤ t_v - t_u ≤ h + 1` one has `E(u, v) ≤ 0`, with `E(u, v) = 0` if the labels are compatible, and `E(v, u) ≥ 0` if `1 ≤ t_v - t_u ≤ h - 1` (`chronologicalEuler_holds`). The Euler form of two slots is, up to the sign and the factor `1/2`, a coordinate of a position vector at the time `t_v - t_u`
(`forward_coordinate`, `backward_coordinate`), and the position vectors of the times `1` to `h` are positive roots. For the compatible case rotate the first label to a negative simple root (`negative_simple_pair`, `chronological`).
(3) The cut. Expand the vector of a lift at the time `T` in the lifts of a cluster `C` in the window `[T - h, T + 1]`, and cut the window at a time between. Read the slots of each part from the cut outwards; all prefix roots of this word are nonnegative (`past_root_nonneg`, `future_root_nonneg`). The lifts of `C` in the window are orthogonal for `E` in the order of the times
(`window_orthogonal`), so each coefficient of the expansion is a reflection multiplier, and `reflection_scan` gives the part as the difference of two vectors: a fundamental weight moved by the word without the letters of `C`, minus the same weight moved by the full word (`cut_identity`). The lift at the time `T + 1` has the coefficient `0` (`support_from_chronology`).
(4) By the lemma on subwords (`verified_subword_input`) this difference has nonnegative coordinates in the frame of the cut. So the Euler form of a lift `z` at the cut time with each of the two parts is `≤ 0`. Their sum is `E(z, v)`, where `v` is the vector that is expanded. If the labels of `z` and `v` are compatible it is `0`, and so both parts are `0`
(`po_at_every_gap`, `label_po_at_every_gap`). `po_every_gap` is the statement without inputs. `exists_label_expansion`: the expansion exists, because the lifts of `C` in the window are linearly independent, by (2) and a triangular argument.

FIDELITY. This is a support file. It states no printed result of the paper. The final theorems are for each finite irreducible system. The statements before them take their inputs as explicit hypotheses, and the second half of the file proves these inputs.
-/

noncomputable section

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

namespace CutOrthogonality

open scoped BigOperators

open F16

open F16.Glue

variable {I W : Type} [Group W] {M : CoxeterMatrix I}

variable [Fintype I] [DecidableEq I] [Finite W]

variable {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

abbrev Vector (I : Type) := I →₀ ℝ

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "B" => F16.CoxeterMatrix.geometricForm M

local notation "c" => (χ.prod true * χ.prod false)

def xvLinear : Vector I →ₗ[ℝ] Vector I where
  toFun := xv χ
  map_add' := F48.XApi.xv_add cs χ
  map_smul' := fun r x => by simpa only [RingHom.id_apply] using F48.XApi.xv_smul cs χ r x

/-- The Euler form, using the library inverse of `1 - c` in its second argument. -/
def Euler : LinearMap.BilinForm ℝ (Vector I) := LinearMap.compl₂ B (xvLinear χ)

theorem euler_apply (u v : Vector I) : Euler χ u v = B u (xv χ v) := rfl

theorem euler_symmetrize (u v : Vector I) : Euler χ u v + Euler χ v u = B u v := by
  rw [euler_apply, euler_apply, geometricForm_comm v (xv χ u)]
  conv_rhs => rw [← F48.XApi.xv_spec cs χ v, map_sub, F48.XApi.geometricForm_cox_xv cs χ u v]
  ring

def timeColour (t : ℤ) : Bool := decide (t % 2 = 1)

theorem timeColour_succ (t : ℤ) : timeColour (t + 1) = !timeColour t := by
  unfold timeColour
  by_cases h : t % 2 = 1
  · simp [h, show (t + 1) % 2 ≠ 1 by omega]
  · simp [h, show (t + 1) % 2 = 1 by omega]

/-- The group element acting as the frame F_t. White is false and black is true. -/
def frame (t : ℤ) : W :=
  c ^ (t / 2) * if timeColour t then 1 else χ.prod false

theorem frame_succ (t : ℤ) :
    frame χ (t + 1) = frame χ t * χ.prod (timeColour t) := by
  rw [frame, frame, timeColour_succ]
  cases h : timeColour t
  · have he : t % 2 ≠ 1 := by simpa [timeColour] using h
    have hd : (t + 1) / 2 = t / 2 := by omega
    simp [hd, mul_assoc, F49.BaseApi.prod_mul_self16 cs χ false]
  · have ho : t % 2 = 1 := by simpa [timeColour] using h
    have hd : (t + 1) / 2 = t / 2 + 1 := by omega
    rw [hd, zpow_add, zpow_one]
    simp [mul_assoc, F49.BaseApi.prod_mul_self16 cs χ false]

theorem frame_add_two (t : ℤ) : frame χ (t + 2) = c * frame χ t := by
  have hc : timeColour (t + 2) = timeColour t := by
    rw [show t + 2 = (t + 1) + 1 by omega, timeColour_succ, timeColour_succ, Bool.not_not]
  rw [frame, frame, hc, show (t + 2) / 2 = 1 + t / 2 by omega, zpow_add, zpow_one, mul_assoc]

theorem frame_zero : frame χ 0 = χ.prod false := by simp [frame, timeColour]

/-- A position carries an integer time and a node of that time's colour. -/
structure Slot where
  time : ℤ
  node : I
  colour : χ.colour node = timeColour time

/-- The position vector of 1.10, in the canonical root coordinates. -/
def position (x : Slot χ) : Vector I :=
  σ (c ^ (x.time / 2)) (if timeColour x.time then simpleRoot x.node else -simpleRoot x.node)

private def baseWeight (i : I) : Vector I :=
  (Classical.choose (F59.BaseApi.exists_isFundWt cs)) i

private theorem baseWeight_spec : F59.IsFundWt M (baseWeight (cs := cs)) :=
  Classical.choose_spec (F59.BaseApi.exists_isFundWt cs)

/-- The fundamental weights paired with roots of square length one. -/
def weight (i : I) : Vector I := (1 / 2 : ℝ) • baseWeight (cs := cs) i

theorem weight_pair (i : I) (v : Vector I) : B (weight (cs := cs) i) v = v i / 2 := by
  change B ((1 / 2 : ℝ) • baseWeight (cs := cs) i) v = _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
    F66.Colour.form_fundWt_apply (baseWeight_spec (cs := cs))]
  ring

theorem weight_pair_simple (i j : I) :
    B (weight (cs := cs) i) (simpleRoot j) = if i = j then 1 / 2 else 0 := by
  rw [weight_pair]
  by_cases h : i = j
  · subst j
    simp [simpleRoot]
  · simp [simpleRoot, Finsupp.single_eq_of_ne h, h]

theorem weight_fixed (i : I) (e : Bool) (he : χ.colour i ≠ e) :
    σ (χ.prod e) (weight (cs := cs) i) = weight (cs := cs) i := by
  unfold weight
  rw [map_smul, F66.Colour.prod_fundWt_of_colour_ne cs χ (baseWeight_spec (cs := cs)) e i he]

theorem weight_reflected (x : Slot χ) :
    σ (χ.prod (timeColour x.time)) (weight (cs := cs) x.node) =
      weight (cs := cs) x.node - simpleRoot x.node := by
  have h := F41.Bridge.prod_omega_same cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs)
    (baseWeight (cs := cs)) (baseWeight_spec (cs := cs)) x.node (timeColour x.time) x.colour
  change σ (χ.prod (timeColour x.time)) (baseWeight (cs := cs) x.node) = _ at h
  unfold weight
  rw [map_smul, h, smul_sub, smul_smul]
  norm_num
  rfl

theorem position_frame (x : Slot χ) : position χ x = σ (frame χ x.time) (simpleRoot x.node) := by
  unfold position frame
  cases h : timeColour x.time
  · simp only [h, Bool.false_eq_true, if_false, geometricRepresentation_mul_apply]
    rw [F66.Colour.prod_simpleRoot_of_colour cs χ false x.node (x.colour.trans h)]
  · simp [h]

theorem xv_commuting (g : W) (hg : Commute c g) (v : Vector I) :
    xv χ (σ g v) = σ g (xv χ v) := by
  apply (F48.XApi.xv_eq_iff cs χ _ _).2
  rw [← geometricRepresentation_mul_apply cs c g, hg.eq,
    geometricRepresentation_mul_apply, ← map_sub, F48.XApi.xv_spec]

theorem xv_position (x : Slot χ) :
    xv χ (position χ x) = σ (frame χ x.time) (weight (cs := cs) x.node) := by
  have h := F41.xv_simpleRoot cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs)
    (baseWeight (cs := cs)) (baseWeight_spec (cs := cs))
  unfold position frame
  rw [xv_commuting χ _ ((Commute.refl c).zpow_right _) _]
  cases ht : timeColour x.time
  · have hx := (h.2 x.node (x.colour.trans ht)).2.2
    change xv χ (-simpleRoot x.node) = σ (χ.prod false) (weight (cs := cs) x.node) at hx
    simp [ht, hx, geometricRepresentation_mul_apply]
  · have hx := (h.1 x.node (x.colour.trans ht)).1
    change xv χ (simpleRoot x.node) = weight (cs := cs) x.node at hx
    simp [ht, hx]

theorem euler_position_right (x : Slot χ) (v : Vector I) :
    Euler χ v (position χ x) = B (σ (frame χ x.time) (weight (cs := cs) x.node)) v := by
  rw [euler_apply]
  rw [xv_position χ, geometricForm_comm]

theorem euler_position_left (x : Slot χ) (v : Vector I) :
    Euler χ (position χ x) v = -B (σ (frame χ (x.time + 1)) (weight (cs := cs) x.node)) v := by
  rw [frame_succ, geometricRepresentation_mul_apply, weight_reflected χ, map_sub, map_sub,
    LinearMap.sub_apply, ← position_frame χ]
  have h := euler_symmetrize χ (position χ x) v
  rw [euler_position_right χ] at h
  linarith

/-- The identities in 2.1, for the Euler pairing in use. -/
theorem euler_coxeter (u v : Vector I) :
    Euler χ u (σ c v) = -Euler χ v u ∧ Euler χ (σ c u) (σ c v) = Euler χ u v := by
  constructor
  · rw [euler_apply, euler_apply, F48.XApi.xv_cox cs χ,
      F48.XApi.geometricForm_cox_xv cs χ, geometricForm_comm (xv χ u) v]
  · rw [euler_apply, euler_apply, F48.XApi.xv_cox cs χ, geometricForm_geometricRepresentation]

theorem euler_simple_right (v : Vector I) (j : I) :
    Euler χ v (simpleRoot j) =
      if χ.colour j then v j / 2 else B v (simpleRoot j) - v j / 2 := by
  have h := F41.xv_simpleRoot cs (⟨χ.colour, χ.comm⟩ : F41.Bicolouring cs)
    (baseWeight (cs := cs)) (baseWeight_spec (cs := cs))
  cases hj : χ.colour j
  · have h₁ : xv χ (simpleRoot j) = -σ (χ.prod false) (weight (cs := cs) j) :=
      (h.2 j hj).2.1
    have h₂ : σ (χ.prod false) (weight (cs := cs) j) = weight (cs := cs) j - simpleRoot j :=
      weight_reflected χ ⟨0, j, by simpa [timeColour] using hj⟩
    simp only [Bool.false_eq_true, ite_false]
    rw [euler_apply, h₁, h₂, map_neg, map_sub, geometricForm_comm v (weight (cs := cs) j),
      weight_pair]
    ring
  · have h₁ : xv χ (simpleRoot j) = weight (cs := cs) j := (h.1 j hj).1
    simpa only [ite_true, euler_apply, h₁, geometricForm_comm v (weight (cs := cs) j), weight_pair]

/-- An almost-positive label with an arbitrary integer lift index. -/
structure Lift (χ : F16.Bicolouring cs) where
  label : Vector I
  valid : label ∈ aPos cs
  index : ℤ

def level (a : Vector I) : ℕ := Classical.epsilon (fun i => i ≤ χ.order + 1 ∧ a ∈ lev χ i)

theorem level_spec (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs) :
    level χ a ≤ χ.order + 1 ∧ a ∈ lev χ (level χ a) := by
  obtain ⟨i, hi, _⟩ := (F44.OptApi.levelsL1_at cs hirr χ).2.1 a ha
  exact Classical.epsilon_spec (p := fun j : ℕ => j ≤ χ.order + 1 ∧ a ∈ lev χ j) ⟨i, hi⟩

def period : ℤ := (χ.order : ℤ) + 2

def Lift.time {χ : F16.Bicolouring cs} (u : Lift χ) : ℤ :=
  (level χ u.label : ℤ) + u.index * period χ

def Lift.vec {χ : F16.Bicolouring cs} (u : Lift χ) : Vector I :=
  (-1 : ℝ) ^ u.index • σ ((χ.prod true * χ.prod false) ^ u.index) u.label

/-- Input 2.2, lift equivariance, the two initial levels, and rotation invariance. -/
def LiftEquivariance : Prop :=
  (∀ u : Lift χ, ∃ v : Lift χ, v.label = Rphi χ u.label ∧
    v.time = u.time + 2 ∧ v.vec = σ c u.vec) ∧
  (∀ a ∈ aPos cs, level χ a = 0 ↔
    ∃ i, χ.colour i = false ∧ a = -simpleRoot i) ∧
  (∀ a ∈ aPos cs, level χ a = 1 ↔
    ∃ i, χ.colour i = true ∧ a = simpleRoot i) ∧
  (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b)

/-- Input 2.3, in its full chronological range. -/
def ChronologicalEuler : Prop :=
  ∀ u v : Lift χ, u.label ≠ v.label →
    0 ≤ v.time - u.time → v.time - u.time < period χ →
    Euler χ u.vec v.vec ≤ 0 ∧
    (Compat χ u.label v.label → Euler χ u.vec v.vec = 0) ∧
    (1 ≤ v.time - u.time → v.time - u.time ≤ (χ.order : ℤ) - 1 →
      0 ≤ Euler χ v.vec u.vec)

/-- Input 2.12. The lift at a position is unique and its vector is the position vector. -/
structure LiftPositions where
  equiv : Lift χ ≃ Slot χ
  time_eq : ∀ u, (equiv u).time = u.time
  vec_eq : ∀ u, position χ (equiv u) = u.vec

def NodesOfLifts : Prop := Nonempty (LiftPositions χ)

private theorem distinct_labels (u v : Lift χ) (h : 0 < v.time - u.time)
    (hlt : v.time - u.time < period χ) : u.label ≠ v.label := by
  intro he
  have hd : period χ ∣ v.time - u.time := by
    refine ⟨v.index - u.index, ?_⟩
    unfold Lift.time
    rw [he]
    ring
  exact (not_le.mpr hlt) (Int.le_of_dvd h hd)

theorem position_chrono (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    (x y : Slot χ) (h : 0 < y.time - x.time)
    (hlt : y.time - x.time < period χ) : Euler χ (position χ x) (position χ y) ≤ 0 := by
  let u := nodes.equiv.symm x
  let v := nodes.equiv.symm y
  have hu : nodes.equiv u = x := nodes.equiv.apply_symm_apply x
  have hv : nodes.equiv v = y := nodes.equiv.apply_symm_apply y
  have ht : 0 < v.time - u.time := by
    rw [← nodes.time_eq u, ← nodes.time_eq v, hu, hv]
    exact h
  have hlt' : v.time - u.time < period χ := by
    rw [← nodes.time_eq u, ← nodes.time_eq v, hu, hv]
    exact hlt
  have hE := (chron u v (distinct_labels χ u v ht hlt') ht.le hlt').1
  rw [← nodes.vec_eq u, ← nodes.vec_eq v, hu, hv] at hE
  exact hE

theorem prev_rot_lift (equivariance : LiftEquivariance χ) (u : Lift χ) :
    ∃ v : Lift χ, v.label = Rphi χ u.label ∧
      v.time = u.time - (χ.order : ℤ) ∧ v.vec = -u.vec := by
  obtain ⟨v, hl, ht, hv⟩ := equivariance.1 u
  refine ⟨⟨v.label, v.valid, v.index - 1⟩, hl, ?_, ?_⟩
  · change (level χ v.label : ℤ) + (v.index - 1) * period χ = _
    rw [sub_mul, one_mul, ← add_sub_assoc]
    change v.time - period χ = _
    simp only [period]
    omega
  · have he : (Lift.vec (⟨v.label, v.valid, v.index - 1⟩ : Lift χ)) = -σ c⁻¹ v.vec := by
      unfold Lift.vec
      rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, zpow_sub, zpow_one, map_smul]
      simp only [div_neg, div_one, neg_smul, map_neg, neg_inj]
      have hcomm : Commute (c ^ v.index) c⁻¹ :=
        ((Commute.refl c).zpow_left v.index).inv_right
      rw [← geometricRepresentation_mul_apply, hcomm.eq, geometricRepresentation_mul_apply]
    rw [he, hv, geometricRepresentation_inv_apply_apply]

variable (cs) in
/-- The certified Step A interface used below. Positive roots in the prefix are nonzero
because they are root images under group elements. -/
def SubwordInput : Prop :=
  ∀ (U V : List I) (ν : Vector I),
    (∀ P i Q, U = P ++ i :: Q → ∀ l, 0 ≤ (σ (cs.wordProd P) (simpleRoot i)) l) →
    V.Sublist U → (∀ i, 0 ≤ B ν (simpleRoot i)) →
    ∀ l, 0 ≤ (σ (cs.wordProd V) ν - σ (cs.wordProd U) ν) l

/-- The word read from a list of positions. -/
def word (L : List (Slot χ)) : List I := L.map Slot.node

local notation "π" => cs.wordProd

local notation "P[" L "]" => cs.wordProd (word χ L)

def slice (t : ℤ) : List (Slot χ) :=
  (Finset.univ : Finset {i : I // χ.colour i = timeColour t}).toList.map
    (fun i => ⟨t, i.1, i.2⟩)

theorem mem_slice (x : Slot χ) (t : ℤ) : x ∈ slice χ t ↔ x.time = t := by
  rcases x with ⟨u, i, hi⟩
  constructor
  · simp only [slice, List.mem_map]
    rintro ⟨j, -, hj⟩
    exact (congrArg Slot.time hj).symm
  · rintro rfl
    apply List.mem_map.mpr
    exact ⟨⟨i, hi⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

theorem slice_nodup (t : ℤ) : (slice χ t).Nodup := by
  apply (Finset.nodup_toList _).map
  intro x y h
  exact Subtype.ext (congrArg Slot.node h)

theorem slice_word (t : ℤ) : P[slice χ t] = χ.prod (timeColour t) := by
  classical
  have hn : (word χ (slice χ t)).Nodup := by
    unfold word slice
    rw [List.map_map]
    exact (Finset.nodup_toList _).map Subtype.val_injective
  have he : (word χ (slice χ t)).toFinset =
      Finset.univ.filter (fun i => χ.colour i = timeColour t) := by
    ext i
    simp only [word, slice, List.map_map, List.mem_toFinset, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨⟨j, hj⟩, rfl⟩; exact hj, fun h => ⟨⟨i, h⟩, rfl⟩⟩
  unfold F16.Bicolouring.prod
  rw [CoxeterSystem.wordProd]
  have hc : (↑(word χ (slice χ t)).toFinset : Set I).Pairwise (Function.onFun Commute cs.simple) := by
    intro i hi j hj _
    have hi' : i ∈ (word χ (slice χ t)).toFinset := hi
    have hj' : j ∈ (word χ (slice χ t)).toFinset := hj
    rw [he] at hi' hj'
    exact χ.comm i j ((Finset.mem_filter.mp hi').2.trans (Finset.mem_filter.mp hj').2.symm)
  exact (Finset.noncommProd_toFinset _ _ hc hn).symm.trans
      (Finset.noncommProd_congr he (fun _ _ => rfl) hc)

theorem word_append (P Q : List (Slot χ)) : P[P ++ Q] = P[P] * P[Q] := by
  simp [word, cs.wordProd_append]

theorem word_cons (x : Slot χ) (Q : List (Slot χ)) : P[x :: Q] = cs.simple x.node * P[Q] :=
  cs.wordProd_cons _ _

def nextTime (back : Bool) (t : ℤ) : ℤ := if back then t - 1 else t + 1

/-- Read complete colour classes from the cut outwards, in either direction. -/
def walk (back : Bool) : ℤ → ℕ → List (Slot χ)
  | _, 0 => []
  | t, n + 1 => slice χ t ++ walk back (nextTime back t) n

def walkFrame (back : Bool) (t : ℤ) : W := frame χ (if back then t + 1 else t)

def endTime (back : Bool) (t : ℤ) (n : ℕ) : ℤ := if back then t - n else t + n

theorem walkFrame_succ (back : Bool) (t : ℤ) :
    walkFrame χ back t * χ.prod (timeColour t) = walkFrame χ back (nextTime back t) := by
  cases back
  · exact (frame_succ χ t).symm
  · simpa [walkFrame, nextTime, frame_succ χ t, mul_assoc, F49.BaseApi.prod_mul_self16 cs χ]

theorem walk_word (back : Bool) (t : ℤ) (n : ℕ) :
    walkFrame χ back t * P[walk χ back t n] = walkFrame χ back (endTime back t n) := by
  induction n generalizing t with
  | zero =>
      cases back <;> simp [walk, endTime, word, cs.wordProd_nil]
  | succ n ih =>
      rw [walk, word_append, slice_word, ← mul_assoc, walkFrame_succ, ih]
      congr 1
      cases back <;> simp [nextTime, endTime, Nat.cast_succ] <;> omega

theorem mem_walk (back : Bool) (x : Slot χ) (t : ℤ) (n : ℕ) :
    x ∈ walk χ back t n ↔
      if back then t - n < x.time ∧ x.time ≤ t else t ≤ x.time ∧ x.time < t + n := by
  induction n generalizing t with
  | zero => cases back <;> simp [walk] <;> omega
  | succ n ih =>
      rw [walk, List.mem_append, mem_slice, ih]
      cases back <;> simp only [nextTime, Bool.false_eq_true, if_false, if_true, Nat.cast_succ] <;> omega

theorem walk_nodup (back : Bool) (t : ℤ) (n : ℕ) : (walk χ back t n).Nodup := by
  induction n generalizing t with
  | zero => simp [walk]
  | succ n ih =>
      rw [walk, List.nodup_append]
      refine ⟨slice_nodup χ t, ih _, ?_⟩
      rintro x hx y hy rfl
      have h := (mem_slice χ x t).mp hx
      have h' := (mem_walk χ back x _ n).mp hy
      cases back <;> simp [nextTime] at h' <;> omega

theorem walk_pairwise (back : Bool) (t : ℤ) (n : ℕ) :
    (walk χ back t n).Pairwise (fun x y => if back then y.time ≤ x.time else x.time ≤ y.time) := by
  induction n generalizing t with
  | zero => simp [walk]
  | succ n ih =>
      rw [walk, List.pairwise_append]
      refine ⟨List.pairwise_iff_forall_sublist.mpr ?_, ih _, ?_⟩
      · intro x y hxy
        have hx := (mem_slice χ x t).mp (hxy.subset (by simp))
        have hy := (mem_slice χ y t).mp (hxy.subset (by simp))
        simp [hx, hy]
      · intro x hx y hy
        have h := (mem_slice χ x t).mp hx
        have h' := (mem_walk χ back y _ n).mp hy
        cases back <;> simp [nextTime] at h' ⊢ <;> omega

/-- Render the roots seen by the prefixes of a word, in an arbitrary initial frame. -/
def prefixRoots (p : W) : List (Slot χ) → List (Vector I)
  | [] => []
  | x :: L => σ p (simpleRoot x.node) :: prefixRoots (p * cs.simple x.node) L

theorem prefixRoots_length (p : W) (L : List (Slot χ)) :
    (prefixRoots χ p L).length = L.length := by
  induction L generalizing p with
  | nil => rfl
  | cons x L ih => simp [prefixRoots, ih]

theorem prefixRoots_append (p : W) (L Q : List (Slot χ)) :
    prefixRoots χ p (L ++ Q) = prefixRoots χ p L ++ prefixRoots χ (p * P[L]) Q := by
  induction L generalizing p with
  | nil => simp [prefixRoots, word, cs.wordProd_nil]
  | cons x L ih => simp [prefixRoots, ih, word_cons, mul_assoc]

theorem prefixRoots_slice_aux (L : List (Slot χ)) (p : W) {t : ℤ}
    (hn : L.Nodup) (ht : ∀ x ∈ L, x.time = t) :
    prefixRoots χ p L = L.map (fun x => σ p (simpleRoot x.node)) := by
  induction L generalizing p with
  | nil => rfl
  | cons x L ih =>
      rw [prefixRoots, List.map_cons, ih _ (List.nodup_cons.mp hn).2 (fun y hy => ht y (by simp [hy]))]
      congr 1
      apply List.map_congr_left
      intro y hy
      have hcol : χ.colour x.node = χ.colour y.node := by
        rw [x.colour, y.colour, ht x (by simp), ht y (by simp [hy])]
      have hdiff : x.node ≠ y.node := by
        intro hxy
        have hxyt : x.time = y.time := (ht x (by simp)).trans (ht y (by simp [hy])).symm
        have hxy' : x = y := by
          cases x
          cases y
          cases hxyt
          cases hxy
          rfl
        exact (List.nodup_cons.mp hn).1 (hxy' ▸ hy)
      simp only [geometricRepresentation_mul_apply, geometricRepresentation_simple_apply,
        geometricForm_simpleRoot_eq_zero_of_colour_eq χ hdiff hcol, mul_zero, zero_smul, sub_zero]

def directedRoot (back : Bool) (x : Slot χ) : Vector I :=
  if back then -position χ x else position χ x

theorem prefixRoots_walk (back : Bool) (t : ℤ) (n : ℕ) :
    prefixRoots χ (walkFrame χ back t) (walk χ back t n) =
      (walk χ back t n).map (directedRoot χ back) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
      rw [walk, prefixRoots_append, slice_word, walkFrame_succ, ih, List.map_append,
        prefixRoots_slice_aux χ _ _ (slice_nodup χ t) (fun x hx => (mem_slice χ x t).mp hx)]
      congr 1
      apply List.map_congr_left
      intro x hx
      have ht := (mem_slice χ x t).mp hx
      rw [directedRoot, position_frame χ, ht]
      cases back
      · rfl
      · simp only [walkFrame, if_true, frame_succ, geometricRepresentation_mul_apply]
        rw [F66.Colour.prod_simpleRoot_of_colour cs χ (timeColour t) x.node (x.colour.trans (congrArg timeColour ht)),
          map_neg]

theorem prefixRoot_eq (back : Bool) (t : ℤ) (n : ℕ) (P : List (Slot χ))
    (x : Slot χ) (Q : List (Slot χ)) (he : walk χ back t n = P ++ x :: Q) :
    σ (walkFrame χ back t * P[P]) (simpleRoot x.node) = directedRoot χ back x := by
  have h := prefixRoots_walk χ back t n
  rw [he, prefixRoots_append, prefixRoots, List.map_append, List.map_cons] at h
  have dropHead (A : List (Vector I)) (a : Vector I) (R : List (Vector I)) :
      ((A ++ a :: R).drop A.length).head? = some a := by
    induction A with
    | nil => rfl
    | cons z A ih => simpa using ih
  have hl := dropHead (prefixRoots χ (walkFrame χ back t) P)
    (σ (walkFrame χ back t * P[P]) (simpleRoot x.node))
    (prefixRoots χ (walkFrame χ back t * P[P] * cs.simple x.node) Q)
  have hr := dropHead (P.map (directedRoot χ back)) (directedRoot χ back x) (Q.map (directedRoot χ back))
  rw [prefixRoots_length] at hl
  rw [List.length_map] at hr
  exact Option.some.inj (hl.symm.trans ((congrArg (fun l => (l.drop P.length).head?) h).trans hr))

/-- The coefficient at every retained letter is zero. At a deleted letter,
the coefficient is the ordinary reflection multiplier on the residual
obtained by subtracting the suffix's terms. -/
theorem reflection_scan
    (keep : Slot χ → Bool) (term : Slot χ → Vector I)
    (L : List (Slot χ)) (p : W) (ν : Vector I)
    (hkeep : ∀ x ∈ L, keep x = true → term x = 0)
    (hdelete : ∀ P x Q, L = P ++ x :: Q → keep x = false →
      let r := σ (p * P[P]) (simpleRoot x.node)
      term x = (2 * B r (-σ (p * P[L]) ν - (Q.map term).sum)) • r) :
    (L.map term).sum = σ (p * P[L.filter keep]) ν - σ (p * P[L]) ν := by
  induction L generalizing p with
  | nil => simp [word, cs.wordProd_nil]
  | cons x L ih =>
      have hs := ih (p * cs.simple x.node)
        (fun y hy => hkeep y (by simp [hy]))
        (fun P y Q he hk => by
          have hh := hdelete (x :: P) y Q (congrArg (x :: ·) he) hk
          simpa only [word_cons, mul_assoc] using hh)
      cases hk : keep x
      · let u := σ ((p * cs.simple x.node) * P[L.filter keep]) ν
        let v := σ ((p * cs.simple x.node) * P[L]) ν
        let q := σ (p * P[L.filter keep]) ν
        have hrest : -v - (L.map term).sum = -u := by
          rw [hs]
          change -v - (u - v) = _
          abel
        have hfirst := hdelete [] x L rfl hk
        simp only [word, List.map_nil, cs.wordProd_nil, mul_one] at hfirst
        have hfirst' :
            term x = (2 * B (σ p (simpleRoot x.node)) (-u)) • σ p (simpleRoot x.node) := by
          have hv : σ (p * P[x :: L]) ν = v := by rw [word_cons, ← mul_assoc]
          change term x = (2 * B (σ p (simpleRoot x.node))
            (-σ (p * P[x :: L]) ν - (L.map term).sum)) • σ p (simpleRoot x.node) at hfirst
          rwa [hv, hrest] at hfirst
        have hrefl : σ (p * cs.simple x.node * p⁻¹) (-u) = -q := by
          have hg : (p * cs.simple x.node * p⁻¹) *
              ((p * cs.simple x.node) * P[L.filter keep]) = p * P[L.filter keep] := by
            simp only [mul_assoc, inv_mul_cancel_left, cs.simple_mul_simple_cancel_left]
          simp only [u, q, map_neg, ← geometricRepresentation_mul_apply, hg]
        rw [geometricRepresentation_conj_apply, ← hfirst'] at hrefl
        have hx : term x = q - u := calc
          _ = -u - (-u - term x) := by abel
          _ = -u - (-q) := by rw [hrefl]
          _ = q - u := by abel
        simp only [List.filter_cons, hk, if_false, List.map_cons, List.sum_cons, word_cons, ← mul_assoc]
        change term x + (L.map term).sum = q - v
        rw [hx, hs]
        change q - u + (u - v) = q - v
        abel
      · have hx := hkeep x (by simp) hk
        simpa only [List.filter_cons, hk, if_true, List.map_cons, List.sum_cons, hx,
          zero_add, word_cons, mul_assoc] using hs

structure Cut where
  column : Lift χ
  time : ℤ
  gap_pos : 1 ≤ column.time - time
  gap_le : column.time - time ≤ (χ.order : ℤ)

def Cut.start {χ : F16.Bicolouring cs} (K : Cut χ) : ℤ := K.column.time - (χ.order : ℤ)

def Cut.first {χ : F16.Bicolouring cs} (K : Cut χ) (back : Bool) : ℤ := if back then K.time else K.time + 1

def Cut.count {χ : F16.Bicolouring cs} (K : Cut χ) (back : Bool) : ℕ :=
  (if back then K.time - K.start + 1 else K.column.time - K.time).toNat

def Cut.slots {χ : F16.Bicolouring cs} (K : Cut χ) (back : Bool) : List (Slot χ) :=
  walk χ back (K.first back) (K.count back)

def Cut.base {χ : F16.Bicolouring cs} (K : Cut χ) : W := frame χ (K.time + 1)

theorem cut_first (K : Cut χ) (back : Bool) :
    walkFrame χ back (K.first back) = K.base := by cases back <;> rfl

theorem cut_count_int (K : Cut χ) (back : Bool) :
    (K.count back : ℤ) = if back then K.time - K.start + 1 else K.column.time - K.time := by
  apply Int.toNat_of_nonneg
  have h₀ := K.gap_pos
  have h₁ := K.gap_le
  cases back <;> simp [Cut.start] <;> omega

theorem cut_mem (K : Cut χ) (back : Bool) (x : Slot χ) :
    x ∈ K.slots back ↔
      if back then K.start ≤ x.time ∧ x.time ≤ K.time
      else K.time + 1 ≤ x.time ∧ x.time ≤ K.column.time := by
  rw [Cut.slots, mem_walk, cut_count_int]
  cases back <;> simp [Cut.first] <;> omega

theorem cut_word (K : Cut χ) (back : Bool) :
    K.base * P[K.slots back] = frame χ (if back then K.start else K.column.time + 1) := by
  rw [← cut_first χ K back, Cut.slots, walk_word, walkFrame, endTime, cut_count_int]
  congr 1
  cases back <;> simp [Cut.first] <;> omega

theorem cut_prefix_root (K : Cut χ) (back : Bool) (P : List (Slot χ)) (x : Slot χ)
    (Q : List (Slot χ)) (he : K.slots back = P ++ x :: Q) :
    σ (K.base * P[P]) (simpleRoot x.node) = directedRoot χ back x := by
  rw [← cut_first χ K back]
  exact prefixRoot_eq χ back _ _ P x Q he

private theorem colour_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- The earlier word has nonnegative prefix roots in simple-root coordinates. -/
theorem past_root_nonneg (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    (K : Cut χ) (x : Slot χ) (hx : x ∈ K.slots true) (i : I) :
    0 ≤ (σ K.base⁻¹ (directedRoot χ true x)) i := by
  have ht := (cut_mem χ K true x).mp hx
  simp only [ite_true] at ht
  let u : ℤ := if χ.colour i = timeColour (K.time + 1) then K.time + 1 else K.time + 2
  have hu : χ.colour i = timeColour u := by
    unfold u
    split_ifs with h
    · exact h
    · rw [show K.time + 2 = (K.time + 1) + 1 by omega, timeColour_succ]
      exact colour_of_ne h
  have hU : K.time + 1 ≤ u ∧ u ≤ K.time + 2 := by unfold u; split_ifs <;> omega
  let r : Slot χ := ⟨u, i, hu⟩
  have hframe : σ (frame χ r.time) (weight (cs := cs) i) = σ K.base (weight (cs := cs) i) := by
    change σ (frame χ u) (weight (cs := cs) i) = _
    unfold u Cut.base
    split_ifs with h
    · rfl
    · rw [show K.time + 2 = (K.time + 1) + 1 by omega, frame_succ,
        geometricRepresentation_mul_apply, weight_fixed χ _ _ h]
  have hclose : r.time - x.time < period χ := by
    have h₀ := K.gap_pos
    change u - x.time < period χ
    unfold period Cut.start at *
    omega
  have hE := position_chrono χ nodes chron x r (by change 0 < u - x.time; omega) hclose
  rw [euler_position_right χ, hframe] at hE
  have hpair := F59.BaseApi.bh_form_sigma_right cs K.base⁻¹
    (weight (cs := cs) i) (position χ x)
  rw [inv_inv, weight_pair] at hpair
  simp only [directedRoot, ite_true, map_neg, Finsupp.neg_apply]
  linarith

/-- The later word has nonnegative prefix roots in simple-root coordinates. -/
theorem future_root_nonneg (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    (K : Cut χ) (x : Slot χ) (hx : x ∈ K.slots false) (i : I) :
    0 ≤ (σ K.base⁻¹ (directedRoot χ false x)) i := by
  have ht := (cut_mem χ K false x).mp hx
  simp only [Bool.false_eq_true, ite_false] at ht
  let u : ℤ := if χ.colour i = timeColour K.time then K.time else K.time - 1
  have hu : χ.colour i = timeColour u := by
    unfold u
    split_ifs with h
    · exact h
    · have h₁ := timeColour_succ (K.time - 1)
      rw [sub_add_cancel] at h₁
      simpa only [h₁, Bool.not_not] using colour_of_ne h
  have hU : K.time - 1 ≤ u ∧ u ≤ K.time := by unfold u; split_ifs <;> omega
  let r : Slot χ := ⟨u, i, hu⟩
  have hframe : σ (frame χ (r.time + 1)) (weight (cs := cs) i) = σ K.base (weight (cs := cs) i) := by
    change σ (frame χ (u + 1)) (weight (cs := cs) i) = _
    unfold u Cut.base
    split_ifs with h
    · rfl
    · rw [sub_add_cancel, frame_succ, geometricRepresentation_mul_apply, weight_fixed χ _ _ h]
  have hclose : x.time - r.time < period χ := by
    have h₁ := K.gap_le
    change x.time - u < period χ
    unfold period
    omega
  have hE := position_chrono χ nodes chron r x (by change 0 < x.time - u; omega) hclose
  rw [euler_position_left χ, hframe] at hE
  have hpair := F59.BaseApi.bh_form_sigma_right cs K.base⁻¹
    (weight (cs := cs) i) (position χ x)
  rw [inv_inv, weight_pair] at hpair
  simp only [directedRoot, Bool.false_eq_true, ite_false]
  linarith

theorem cut_pref (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    (K : Cut χ) (back : Bool) :
    ∀ P i Q, word χ (K.slots back) = P ++ i :: Q →
      ∀ j, 0 ≤ (σ (π P) (simpleRoot i)) j := by
  intro P i Q he j
  have split_slots (L : List (Slot χ)) (A : List I) (i : I) (R : List I)
      (h : word χ L = A ++ i :: R) :
      ∃ A' x R', L = A' ++ x :: R' ∧ word χ A' = A ∧ x.node = i ∧ word χ R' = R := by
    induction A generalizing L with
    | nil =>
        cases L with
        | nil => simp [word] at h
        | cons x L =>
            have hh : x.node = i ∧ word χ L = R := by simpa [word] using h
            exact ⟨[], x, L, rfl, rfl, hh.1, hh.2⟩
    | cons k A ih =>
        cases L with
        | nil => simp [word] at h
        | cons x L =>
            have hh : x.node = k ∧ word χ L = A ++ i :: R := by simpa [word] using h
            obtain ⟨A', y, R', heq, hA', hyn, hR'⟩ := ih L hh.2
            refine ⟨x :: A', y, R', ?_, ?_, hyn, hR'⟩
            · simp [heq]
            · simp [word, hh.1, ← hA']
  obtain ⟨P', x, Q', he', hp, hxi, _⟩ := split_slots _ P i Q he
  have hx : x ∈ K.slots back := by simp [he']
  have hh := cut_prefix_root χ K back P' x Q' he'
  have hcoord : σ (π P) (simpleRoot i) = σ K.base⁻¹ (directedRoot χ back x) := by
    rw [← hh, geometricRepresentation_mul_apply, geometricRepresentation_inv_apply_apply, hp, hxi]
  rw [hcoord]
  cases back
  · exact future_root_nonneg χ nodes chron K x hx j
  · exact past_root_nonneg χ nodes chron K x hx j

def labelAt (nodes : LiftPositions χ) (x : Slot χ) : Vector I := (nodes.equiv.symm x).label

def retained (nodes : LiftPositions χ) (C : Finset (Vector I)) (x : Slot χ) : Bool :=
  decide (labelAt χ nodes x ∉ C)

def columnTerm (nodes : LiftPositions χ) (C : Finset (Vector I))
    (G : Vector I → ℝ) (x : Slot χ) : Vector I :=
  if labelAt χ nodes x ∈ C then G (labelAt χ nodes x) • position χ x else 0

def cutPart (nodes : LiftPositions χ) (C : Finset (Vector I)) (G : Vector I → ℝ)
    (K : Cut χ) (back : Bool) : Vector I :=
  ((K.slots back).map (columnTerm χ nodes C G)).sum

def topPart (nodes : LiftPositions χ) (C : Finset (Vector I)) (G : Vector I → ℝ)
    (K : Cut χ) : Vector I :=
  ((slice χ (K.column.time + 1)).map (columnTerm χ nodes C G)).sum

def IsCluster (C : Finset (Vector I)) : Prop := C ∈ gammaC χ ∧ C.card = Fintype.card I

def Expands (nodes : LiftPositions χ) (C : Finset (Vector I))
    (G : Vector I → ℝ) (K : Cut χ) : Prop :=
  K.column.vec = cutPart χ nodes C G K true + cutPart χ nodes C G K false + topPart χ nodes C G K

def InWindow (K : Cut χ) (x : Slot χ) : Prop :=
  K.start ≤ x.time ∧ x.time ≤ K.column.time + 1

/-- Input 2.4 for the window expansion, in position coordinates. -/
def SupportLemma : Prop :=
  ∀ (nodes : LiftPositions χ) (C : Finset (Vector I)) (G : Vector I → ℝ) (K : Cut χ),
    IsCluster χ C → Expands χ nodes C G K →
    ∀ x : Slot χ, InWindow χ K x → labelAt χ nodes x ∈ C → G (labelAt χ nodes x) ≠ 0 →
      1 ≤ K.column.time + 1 - x.time ∧ K.column.time + 1 - x.time ≤ (χ.order : ℤ) + 1

theorem cut_slots_in_window (K : Cut χ) (back : Bool) (x : Slot χ) (hx : x ∈ K.slots back) :
    InWindow χ K x := by
  have h := (cut_mem χ K back x).mp hx
  have h₀ := K.gap_pos
  have h₁ := K.gap_le
  cases back <;> simp [InWindow, Cut.start] at h ⊢ <;> omega

private theorem linear_list_sum {A : Type} (f : Vector I →ₗ[ℝ] ℝ)
    (L : List A) (term : A → Vector I) : f ((L.map term).sum) = (L.map (f ∘ term)).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]

private theorem list_sum_zero_on {A : Type} {D : Type} [AddMonoid D] (L : List A) (f : A → D)
    (h : ∀ x ∈ L, f x = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [h x (by simp), ih (fun a ha => h a (by simp [ha]))]

theorem cut_support (support : SupportLemma χ) (nodes : LiftPositions χ)
    (C : Finset (Vector I)) (G : Vector I → ℝ) (K : Cut χ)
    (hC : IsCluster χ C) (hex : Expands χ nodes C G K) :
    K.column.vec = cutPart χ nodes C G K true + cutPart χ nodes C G K false := by
  have htop : topPart χ nodes C G K = 0 := by
    apply list_sum_zero_on
    intro x hx
    have ht := (mem_slice χ x _).mp hx
    unfold columnTerm
    split_ifs with h
    · have hw : InWindow χ K x := by
        simp [InWindow, Cut.start, ht] <;> omega
      by_cases hg : G (labelAt χ nodes x) = 0
      · rw [hg, zero_smul]
      · have hh := (support nodes C G K hC hex x hw h hg).1
        omega
    · rfl
  unfold Expands at hex
  simpa only [htop, add_zero] using hex

private theorem lifts_eq_of_time {u v : Lift χ} (hl : u.label = v.label) (ht : u.time = v.time) :
    u = v := by
  unfold Lift.time at ht
  rw [hl, add_right_inj] at ht
  have hp : period χ ≠ 0 := by unfold period; omega
  have hi := mul_right_cancel₀ hp ht
  cases u
  cases v
  simp_all

theorem window_orthogonal (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    {C : Finset (Vector I)} (hC : IsCluster χ C) (K : Cut χ)
    (x y : Slot χ) (hwx : InWindow χ K x) (hwy : InWindow χ K y)
    (hx : labelAt χ nodes x ∈ C) (hy : labelAt χ nodes y ∈ C)
    (hne : x ≠ y) (hxy : x.time ≤ y.time) :
    Euler χ (position χ x) (position χ y) = 0 := by
  classical
  let u := nodes.equiv.symm x
  let v := nodes.equiv.symm y
  have hu : nodes.equiv u = x := nodes.equiv.apply_symm_apply _
  have hv : nodes.equiv v = y := nodes.equiv.apply_symm_apply _
  have hut : u.time = x.time := (nodes.time_eq u).symm.trans (congrArg Slot.time hu)
  have hvt : v.time = y.time := (nodes.time_eq v).symm.trans (congrArg Slot.time hv)
  have h₀ : 0 ≤ v.time - u.time := by omega
  have h₁ : v.time - u.time < period χ := by
    unfold InWindow Cut.start at hwx hwy
    unfold period
    omega
  have hab : u.label ≠ v.label := by
    by_cases ht : u.time = v.time
    · intro he
      exact hne (hu.symm.trans ((congrArg nodes.equiv (lifts_eq_of_time χ he ht)).trans hv))
    · exact distinct_labels χ u v (by omega) h₁
  have hc := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).2 u.label hx v.label hy hab
  rw [← hu, ← hv, nodes.vec_eq, nodes.vec_eq]
  exact (chron u v hab h₀ h₁).2.1 hc

/-- 2.13(i) on a position paired with itself. -/
theorem position_diagonal (x : Slot χ) : Euler χ (position χ x) (position χ x) = 1 / 2 := by
  have h := euler_symmetrize χ (position χ x) (position χ x)
  have hnorm : B (position χ x) (position χ x) = 1 := by
    rw [position_frame χ, geometricForm_geometricRepresentation, geometricForm_simpleRoot_self]
  rw [hnorm] at h
  linarith

private theorem sum_list_single {A : Type} {D : Type} [AddMonoid D] [DecidableEq A]
    (L : List A) (f : A → D) (x : A) (hn : L.Nodup) (hx : x ∈ L)
    (hf : ∀ a ∈ L, a ≠ x → f a = 0) : (L.map f).sum = f x := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
      have hnd := List.nodup_cons.mp hn
      by_cases h : a = x
      · subst a
        have hz := list_sum_zero_on L f fun b hb => hf b (by simp [hb]) (fun hb' => hnd.1 (hb' ▸ hb))
        simp [hz]
      · have hx' : x ∈ L := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
        rw [List.map_cons, List.sum_cons, hf a (by simp) h, zero_add]
        exact ih hnd.2 hx' (fun b hb hbx => hf b (by simp [hb]) hbx)

/-- The top slot vanishes by chronology and identity (1), including at arbitrary
integer lift times. This discharges the support input used in the cut. -/
theorem support_from_chronology (chron : ChronologicalEuler χ) : SupportLemma χ := by
  classical
  intro nodes C G K hC hex x hw hx hg
  refine ⟨?_, ?_⟩
  · by_contra! h
    have ht : x.time = K.column.time + 1 := by unfold InWindow at hw; omega
    let f := (Euler χ).flip (position χ x)
    let y := nodes.equiv K.column
    have hyt : y.time = K.column.time := nodes.time_eq _
    have hnodes : y.node ≠ x.node := by
      intro h'
      have hc := y.colour
      rw [h', x.colour, ht, ← hyt, timeColour_succ] at hc
      cases timeColour y.time <;> simp at hc
    have hy : f K.column.vec = 0 := by
      change Euler χ K.column.vec (position χ x) = 0
      rw [← nodes.vec_eq K.column, euler_position_left χ, hyt, ← ht, position_frame χ,
        geometricForm_geometricRepresentation, weight_pair_simple, if_neg hnodes, neg_zero]
    have h_orth (a : Slot χ) (ha : InWindow χ K a) (hat : a.time ≤ x.time) (hne : a ≠ x) :
        f (columnTerm χ nodes C G a) = 0 := by
      unfold columnTerm
      split_ifs with hs
      · change (Euler χ).flip (position χ x) (G (labelAt χ nodes a) • position χ a) = 0
        rw [map_smul, smul_eq_mul]
        change G (labelAt χ nodes a) * Euler χ (position χ a) (position χ x) = 0
        rw [window_orthogonal χ nodes chron hC K a x ha hw hs hx hne hat, mul_zero]
      · exact map_zero _
    have hcut (back : Bool) : f (cutPart χ nodes C G K back) = 0 := by
      unfold cutPart
      rw [linear_list_sum]
      apply list_sum_zero_on
      intro a ha
      have htime := (cut_mem χ K back a).mp ha
      have hgap := K.gap_pos
      have hat : a.time < x.time := by cases back <;> simp at htime <;> omega
      exact h_orth a (cut_slots_in_window χ K back a ha) hat.le (fun h' => by subst a; omega)
    have hs : f (topPart χ nodes C G K) = G (labelAt χ nodes x) / 2 := by
      unfold topPart
      rw [linear_list_sum, sum_list_single _ _ x (slice_nodup χ _) ((mem_slice χ x _).mpr ht)]
      · change f (columnTerm χ nodes C G x) = _
        rw [columnTerm, if_pos hx, map_smul, smul_eq_mul]
        change G (labelAt χ nodes x) * Euler χ (position χ x) (position χ x) = _
        rw [position_diagonal χ]
        ring
      · intro a ha hne
        have hta := (mem_slice χ a _).mp ha
        exact h_orth a (by simpa only [InWindow, hta, ← ht] using hw) (by omega) hne
    unfold Expands at hex
    rw [hex, map_add, map_add, hcut true, hcut false, hs, zero_add, zero_add] at hy
    exact hg (by linarith)
  · unfold InWindow Cut.start at hw
    omega

def directedEuler (back : Bool) : LinearMap.BilinForm ℝ (Vector I) :=
  if back then Euler χ else (Euler χ).flip

theorem directed_euler_symm (back : Bool) (u v : Vector I) :
    directedEuler χ back u v + directedEuler χ back v u = B u v := by
  cases back
  · simpa [directedEuler, LinearMap.flip_apply, add_comm] using euler_symmetrize χ u v
  · exact euler_symmetrize χ u v

theorem directed_euler_diag (back : Bool) (x : Slot χ) :
    directedEuler χ back (position χ x) (position χ x) = 1 / 2 := by
  cases back <;> simpa [directedEuler, LinearMap.flip_apply] using position_diagonal χ x

/-- Orthogonality for two slots when the first precedes the second in the scan. -/
theorem scan_orth (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    {C : Finset (Vector I)} (hC : IsCluster χ C) (K : Cut χ) (back : Bool)
    {x a : Slot χ} (hx : InWindow χ K x) (ha : InWindow χ K a)
    (hsel : labelAt χ nodes x ∈ C) (hne : a ≠ x)
    (ht : if back then x.time ≤ a.time else a.time ≤ x.time) (G : Vector I → ℝ) :
    directedEuler χ back (position χ x) (columnTerm χ nodes C G a) = 0 := by
  unfold columnTerm
  split_ifs with h
  · rw [map_smul, smul_eq_mul]
    have hh : directedEuler χ back (position χ x) (position χ a) = 0 := by
      cases back
      · exact window_orthogonal χ nodes chron hC K a x ha hx h hsel hne ht
      · exact window_orthogonal χ nodes chron hC K x a hx ha hsel h hne.symm ht
    rw [hh, mul_zero]
  · exact map_zero _

theorem scan_orth_suffix (nodes : LiftPositions χ) (chron : ChronologicalEuler χ)
    {C : Finset (Vector I)} (hC : IsCluster χ C) (K : Cut χ) (back : Bool)
    {x a : Slot χ} (hx : InWindow χ K x) (ha : InWindow χ K a)
    (hsel : labelAt χ nodes x ∈ C) (hne : x ≠ a)
    (ht : if back then a.time ≤ x.time else x.time ≤ a.time) (G : Vector I → ℝ) :
    directedEuler χ back (columnTerm χ nodes C G a) (position χ x) = 0 := by
  unfold columnTerm
  split_ifs with h
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hh : directedEuler χ back (position χ a) (position χ x) = 0 := by
      cases back
      · exact window_orthogonal χ nodes chron hC K x a hx ha hsel h hne ht
      · exact window_orthogonal χ nodes chron hC K a x ha hx h hsel hne.symm ht
    rw [hh, mul_zero]
  · rw [map_zero, LinearMap.zero_apply]

/-- The node of the lift at time T-h opposite to the column lift. -/
def previous (equivariance : LiftEquivariance χ) (K : Cut χ) : Lift χ :=
  (prev_rot_lift χ equivariance K.column).choose

theorem previous_spec (equivariance : LiftEquivariance χ) (K : Cut χ) :
    (previous χ equivariance K).label = Rphi χ K.column.label ∧
    (previous χ equivariance K).time = K.start ∧
    (previous χ equivariance K).vec = -K.column.vec :=
  (prev_rot_lift χ equivariance K.column).choose_spec

def cutNode (nodes : LiftPositions χ) (equivariance : LiftEquivariance χ)
    (K : Cut χ) (back : Bool) : I :=
  (nodes.equiv (if back then previous χ equivariance K else K.column)).node

theorem euler_cut_source (nodes : LiftPositions χ) (equivariance : LiftEquivariance χ)
    (K : Cut χ) (back : Bool) (x : Slot χ) :
    directedEuler χ back (position χ x) K.column.vec =
      B (position χ x) (-σ (K.base * P[K.slots back]) (weight (cs := cs) (cutNode χ nodes equivariance K back))) := by
  rw [cut_word χ]
  let y := nodes.equiv K.column
  have hy := nodes.vec_eq K.column
  have hyt := nodes.time_eq K.column
  cases back
  · change Euler χ K.column.vec (position χ x) =
      B (position χ x) (-σ (frame χ (K.column.time + 1)) (weight (cs := cs) y.node))
    rw [← hy, euler_position_left χ, hyt, map_neg, geometricForm_comm]
  · let v := previous χ equivariance K
    let k := nodes.equiv v
    have hkt : k.time = K.start := (nodes.time_eq v).trans (previous_spec χ equivariance K).2.1
    have hkv : position χ k = -K.column.vec :=
      (nodes.vec_eq v).trans (previous_spec χ equivariance K).2.2
    have hweights : σ (frame χ K.start) (weight (cs := cs) k.node) =
        -σ (frame χ K.column.time) (weight (cs := cs) y.node) := by
      rw [← hkt, ← xv_position χ, hkv, F48.XApi.xv_neg cs χ, ← hy, xv_position χ, hyt]
    change Euler χ (position χ x) K.column.vec =
      B (position χ x) (-σ (frame χ K.start) (weight (cs := cs) k.node))
    rw [hweights, neg_neg, ← hyt, ← xv_position χ, hy, euler_apply]

/-- Identity (3) in both directions of the cut. -/
theorem cut_identity (nodes : LiftPositions χ) (equivariance : LiftEquivariance χ)
    (chron : ChronologicalEuler χ) (K : Cut χ) (back : Bool)
    (C : Finset (Vector I)) (G : Vector I → ℝ) (hC : IsCluster χ C)
    (hexp : K.column.vec = cutPart χ nodes C G K true + cutPart χ nodes C G K false) :
    let ν := weight (cs := cs) (cutNode χ nodes equivariance K back)
    cutPart χ nodes C G K back =
      σ K.base (σ P[(K.slots back).filter (retained χ nodes C)] ν - σ P[K.slots back] ν) := by
  dsimp only
  let ν := weight (cs := cs) (cutNode χ nodes equivariance K back)
  let L := K.slots back
  let f := columnTerm χ nodes C G
  let E := directedEuler χ back
  let source := -σ (K.base * P[L]) ν
  have hw (x : Slot χ) (hx : x ∈ L) := cut_slots_in_window χ K back x hx
  have hsum : K.column.vec = (L.map f).sum + cutPart χ nodes C G K (!back) := by
    cases back
    · change K.column.vec = cutPart χ nodes C G K false + cutPart χ nodes C G K true
      simpa only [add_comm] using hexp
    · exact hexp
  rw [map_sub, ← geometricRepresentation_mul_apply, ← geometricRepresentation_mul_apply]
  apply reflection_scan χ (retained χ nodes C) f L K.base ν
  · intro x _ hx
    have h : labelAt χ nodes x ∉ C := of_decide_eq_true hx
    exact if_neg h
  · intro P x Q he hx
    have hsel : labelAt χ nodes x ∈ C := by
      by_contra h
      simp [retained, h] at hx
    have hxm : x ∈ L := by simp [he]
    have hxw := hw x hxm
    have hN := walk_nodup χ back (K.first back) (K.count back)
    have hOrd := walk_pairwise χ back (K.first back) (K.count back)
    change L.Nodup at hN
    change L.Pairwise _ at hOrd
    rw [he, List.nodup_append, List.nodup_cons] at hN
    rw [he, List.pairwise_append, List.pairwise_cons] at hOrd
    have hpre : E (position χ x) ((P.map f).sum) = 0 := by
      rw [linear_list_sum]
      apply list_sum_zero_on
      intro a ha
      exact scan_orth χ nodes chron hC K back hxw (hw a (by simp [he, ha])) hsel
        (fun hn => hN.2.2 a ha x (by simp) hn)
        (hOrd.2.2 a ha x (by simp)) G
    have hpost : E ((Q.map f).sum) (position χ x) = 0 := by
      change (E.flip (position χ x)) ((Q.map f).sum) = 0
      rw [linear_list_sum]
      apply list_sum_zero_on
      intro a ha
      exact scan_orth_suffix χ nodes chron hC K back hxw (hw a (by simp [he, ha])) hsel
        (fun hn => hN.2.1.1 (hn ▸ ha)) (hOrd.2.1.1 a ha) G
    have hother : E (position χ x) (cutPart χ nodes C G K (!back)) = 0 := by
      unfold cutPart
      rw [linear_list_sum]
      apply list_sum_zero_on
      intro a ha
      have ht := (cut_mem χ K back x).mp hxm
      have hta := (cut_mem χ K (!back) a).mp ha
      apply scan_orth χ nodes chron hC K back hxw (cut_slots_in_window χ K _ a ha) hsel _ _ G
      · intro heq
        have h' := congrArg Slot.time heq
        cases back <;> simp at ht hta <;> omega
      · cases back <;> simp at ht hta ⊢ <;> omega
    have hsingle : E (position χ x) (f x) = G (labelAt χ nodes x) / 2 := by
      change E (position χ x) (columnTerm χ nodes C G x) = _
      rw [columnTerm, if_pos hsel, map_smul, smul_eq_mul, directed_euler_diag χ]
      ring
    have hy : E (position χ x) K.column.vec =
        G (labelAt χ nodes x) / 2 + E (position χ x) ((Q.map f).sum) := by
      rw [hsum, he, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        map_add, map_add, map_add, hpre, hsingle, hother, zero_add, add_zero]
    have hf : B (position χ x) (source - (Q.map f).sum) = G (labelAt χ nodes x) / 2 := by
      rw [map_sub, ← euler_cut_source χ nodes equivariance K back x]
      exact sub_eq_of_eq_add (by
        have h := directed_euler_symm χ back (position χ x) ((Q.map f).sum)
        linarith)
    have hr := cut_prefix_root χ K back P x Q he
    change f x =
      (2 * B (σ (K.base * P[P]) (simpleRoot x.node)) (source - (Q.map f).sum)) •
        σ (K.base * P[P]) (simpleRoot x.node)
    rw [hr]
    change columnTerm χ nodes C G x = _
    rw [columnTerm, if_pos hsel]
    cases back <;> simp [directedRoot, LinearMap.neg_apply, hf] <;> module

/-- The two identities (3), parameterized by the stated known inputs. -/
def CutIdentities : Prop :=
  ∀ (nodes : LiftPositions χ) (equivariance : LiftEquivariance χ) (K : Cut χ)
    (C : Finset (Vector I)) (G : Vector I → ℝ),
    IsCluster χ C → Expands χ nodes C G K →
    ∀ back : Bool,
      let ν := weight (cs := cs) (cutNode χ nodes equivariance K back)
      cutPart χ nodes C G K back =
        σ K.base (σ P[(K.slots back).filter (retained χ nodes C)] ν - σ P[K.slots back] ν)

theorem cut_identities (chron : ChronologicalEuler χ) (support : SupportLemma χ) :
    CutIdentities χ := by
  intro nodes equivariance K C G hC hex back
  exact cut_identity χ nodes equivariance chron K back C G hC (cut_support χ support nodes C G K hC hex)

/-- Claim 1, with both weak inequalities for all label pairs, and both equalities
when the two labels are compatible. -/
def POAtEveryGap : Prop :=
  ∀ (nodes : LiftPositions χ) (K : Cut χ) (z : Lift χ)
    (C : Finset (Vector I)) (G : Vector I → ℝ),
    IsCluster χ C → Expands χ nodes C G K → z.time = K.time →
      Euler χ z.vec (cutPart χ nodes C G K true) ≤ 0 ∧
      Euler χ z.vec (cutPart χ nodes C G K false) ≤ 0 ∧
      (Compat χ z.label K.column.label →
        Euler χ z.vec (cutPart χ nodes C G K true) = 0 ∧
        Euler χ z.vec (cutPart χ nodes C G K false) = 0)

theorem po_at_every_gap (stepA : SubwordInput cs) (equivariance : LiftEquivariance χ)
    (chron : ChronologicalEuler χ) (support : SupportLemma χ) : POAtEveryGap χ := by
  intro nodes K z C G hC hex hz
  have hboth (back : Bool) : Euler χ z.vec (cutPart χ nodes C G K back) ≤ 0 := by
    rw [← nodes.vec_eq z, euler_position_left χ, nodes.time_eq z, hz,
      cut_identities χ chron support nodes equivariance K C G hC hex back]
    let ν := weight (cs := cs) (cutNode χ nodes equivariance K back)
    let V := word χ ((K.slots back).filter (retained χ nodes C))
    let U := word χ (K.slots back)
    change -B (σ K.base (weight (cs := cs) (nodes.equiv z).node))
      (σ K.base (σ (π V) ν - σ (π U) ν)) ≤ 0
    rw [geometricForm_geometricRepresentation, weight_pair]
    apply neg_nonpos.mpr
    apply div_nonneg _ (by norm_num)
    exact stepA U V ν (cut_pref χ nodes chron K back)
      (List.filter_sublist.map _) (fun i => by rw [weight_pair_simple]; split_ifs <;> norm_num) _
  refine ⟨hboth true, hboth false, fun hcomp => ?_⟩
  have hg := K.gap_pos
  have hg' := K.gap_le
  have hd : 0 < K.column.time - z.time := by omega
  have hL : K.column.time - z.time < period χ := by unfold period; omega
  have he := (chron z K.column (distinct_labels χ z K.column hd hL) hd.le hL).2.1 hcomp
  rw [cut_support χ support nodes C G K hC hex, map_add] at he
  exact ⟨by linarith [hboth true, hboth false], by linarith [hboth true, hboth false]⟩

/-- The selected lift of a row label in the backward window. -/
def rowLift (C : Finset (Vector I)) (hC : IsCluster χ C) (K : Cut χ) (a : ↥C) : Lift χ := by
  classical
  have hs : C ⊆ aPos cs := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).1
  exact ⟨a, hs a.property, (K.column.time + 1 - (level χ (a : Vector I) : ℤ)) / period χ⟩

theorem rowLift_in_window (C : Finset (Vector I)) (hC : IsCluster χ C)
    (K : Cut χ) (a : ↥C) :
    K.start ≤ (rowLift χ C hC K a).time ∧ (rowLift χ C hC K a).time ≤ K.column.time + 1 := by
  let d := K.column.time + 1 - (level χ (a : Vector I) : ℤ)
  have hp : 0 < period χ := by unfold period; omega
  have hr₀ := Int.emod_nonneg d hp.ne'
  have hr₁ := Int.emod_lt_of_pos d hp
  have he := Int.emod_add_ediv_mul d (period χ)
  have hdiv : (d / period χ) * period χ = d - d % period χ := by
    linear_combination he
  have ht : (rowLift χ C hC K a).time = K.column.time + 1 - d % period χ := by
    change (level χ (a : Vector I) : ℤ) + (d / period χ) * period χ = _
    rw [hdiv]
    dsimp only [d]
    ring
  rw [ht]
  have hperiod : period χ = (χ.order : ℤ) + 2 := rfl
  unfold Cut.start
  omega

theorem rowLift_unique (C : Finset (Vector I)) (hC : IsCluster χ C)
    (K : Cut χ) (a : ↥C) (u : Lift χ) (hl : u.label = (a : Vector I))
    (ht : K.start ≤ u.time ∧ u.time ≤ K.column.time + 1) :
    rowLift χ C hC K a = u := by
  let v := rowLift χ C hC K a
  have hv : K.start ≤ v.time ∧ v.time ≤ K.column.time + 1 := rowLift_in_window χ C hC K a
  have he : v.label = u.label := hl.symm
  apply lifts_eq_of_time χ he
  rcases lt_trichotomy v.time u.time with hp | hp | hp
  · have hL : u.time - v.time < period χ := by unfold period Cut.start at *; omega
    exact (distinct_labels χ v u (by omega) hL he).elim
  · exact hp
  · have hL : v.time - u.time < period χ := by unfold period Cut.start at *; omega
    exact (distinct_labels χ u v (by omega) hL he.symm).elim

def Cut.windowSlots {χ : F16.Bicolouring cs} (K : Cut χ) : List (Slot χ) :=
  (K.slots true ++ K.slots false) ++ slice χ (K.column.time + 1)

theorem window_slots_mem (K : Cut χ) (x : Slot χ) : x ∈ K.windowSlots ↔ InWindow χ K x := by
  rw [Cut.windowSlots, List.mem_append, List.mem_append, cut_mem, cut_mem, mem_slice]
  simp only [ite_true, Bool.false_eq_true, ite_false, InWindow]
  have h₀ := K.gap_pos
  have h₁ := K.gap_le
  unfold Cut.start at *
  omega

theorem window_slots_nodup (K : Cut χ) : K.windowSlots.Nodup := by
  rw [Cut.windowSlots, List.nodup_append, List.nodup_append]
  refine ⟨⟨walk_nodup χ _ _ _, walk_nodup χ _ _ _, ?_⟩, slice_nodup χ _, ?_⟩
  · rintro x hx a ha rfl
    have h₁ := (cut_mem χ K true x).mp hx
    have h₂ := (cut_mem χ K false x).mp ha
    simp at h₁ h₂
    omega
  · rintro x hx a ha rfl
    have h₁ := (mem_slice χ x _).mp ha
    have h₀ := K.gap_pos
    rcases List.mem_append.mp hx with h | h
    · have h₂ := (cut_mem χ K true x).mp h
      simp at h₂
      omega
    · have h₂ := (cut_mem χ K false x).mp h
      simp at h₂
      omega

private theorem sum_list_as_finset {A : Type} [DecidableEq A] (L : List A) (f : A → Vector I)
    (hn : L.Nodup) : (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons x L ih =>
      have hd := List.nodup_cons.mp hn
      rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert
        (by simpa only [List.mem_toFinset] using hd.1), ih hd.2]

/-- Reindex a portion of the window sum by the labels of C. -/
theorem window_reindex (nodes : LiftPositions χ) (C : Finset (Vector I))
    (G : Vector I → ℝ) (K : Cut χ) (hC : IsCluster χ C)
    (L : List (Slot χ)) (hn : L.Nodup) (test : ℤ → Prop) [DecidablePred test]
    (hm : ∀ x, x ∈ L ↔ InWindow χ K x ∧ test x.time) :
    (L.map (columnTerm χ nodes C G)).sum =
      ∑ a ∈ C.attach.filter (fun a => test (rowLift χ C hC K a).time),
        G (a : Vector I) • (rowLift χ C hC K a).vec := by
  classical
  rw [sum_list_as_finset L _ hn]
  change (∑ x ∈ L.toFinset, if labelAt χ nodes x ∈ C then
    G (labelAt χ nodes x) • position χ x else 0) = _
  rw [← Finset.sum_filter]
  symm
  let e (a : ↥C) := nodes.equiv (rowLift χ C hC K a)
  have he (a : ↥C) : labelAt χ nodes (e a) = (a : Vector I) := by
    unfold labelAt e
    rw [Equiv.symm_apply_apply]
    rfl
  refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro a ha
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hm _).mpr ⟨?_, ?_⟩), ?_⟩
    · simpa only [InWindow, e, nodes.time_eq] using rowLift_in_window χ C hC K a
    · simpa only [e, nodes.time_eq] using (Finset.mem_filter.mp ha).2
    · rw [he]
      exact a.property
  · intro a _ b _ hab
    exact Subtype.ext ((he a).symm.trans ((congrArg (labelAt χ nodes) hab).trans (he b)))
  · intro x hx
    obtain ⟨hxL, hxC⟩ := Finset.mem_filter.mp hx
    obtain ⟨hw, htest⟩ := (hm x).mp (List.mem_toFinset.mp hxL)
    let a : ↥C := ⟨labelAt χ nodes x, hxC⟩
    let u := nodes.equiv.symm x
    have hu : nodes.equiv u = x := nodes.equiv.apply_symm_apply _
    have hut : u.time = x.time := (nodes.time_eq u).symm.trans (congrArg Slot.time hu)
    have hru : rowLift χ C hC K a = u := by
      exact rowLift_unique χ C hC K a u rfl (by simpa only [hut, InWindow] using hw)
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, ?_⟩
    · rwa [hru, hut]
    · change nodes.equiv (rowLift χ C hC K a) = x
      rwa [hru]
  · intro a _
    rw [he, show position χ (e a) = (rowLift χ C hC K a).vec from nodes.vec_eq _]

/-- The backward expansion from 1.6, written over the rows of C. -/
def LabelExpansion (C : Finset (Vector I)) (hC : IsCluster χ C)
    (G : Vector I → ℝ) (K : Cut χ) : Prop :=
  K.column.vec = ∑ a ∈ C.attach, G (a : Vector I) • (rowLift χ C hC K a).vec

/-- The cut vector from 1.6, written over the rows of C. -/
def labelCut (C : Finset (Vector I)) (hC : IsCluster χ C)
    (G : Vector I → ℝ) (K : Cut χ) : Vector I :=
  ∑ a ∈ C.attach.filter (fun a => (rowLift χ C hC K a).time ≤ K.time),
    G (a : Vector I) • (rowLift χ C hC K a).vec

theorem expands_iff_label_expansion (nodes : LiftPositions χ) (C : Finset (Vector I))
    (G : Vector I → ℝ) (K : Cut χ) (hC : IsCluster χ C) :
    Expands χ nodes C G K ↔ LabelExpansion χ C hC G K := by
  have h := window_reindex χ nodes C G K hC K.windowSlots
    (window_slots_nodup χ K) (fun _ => True) (fun x => by simp [window_slots_mem χ])
  simpa [Expands, LabelExpansion, Cut.windowSlots, List.map_append, List.sum_append,
    cutPart, topPart, add_assoc] using Iff.of_eq (congrArg (fun v => K.column.vec = v) h)

theorem cut_part_eq_label_cut (nodes : LiftPositions χ) (C : Finset (Vector I))
    (G : Vector I → ℝ) (K : Cut χ) (hC : IsCluster χ C) :
    cutPart χ nodes C G K true = labelCut χ C hC G K := by
  refine window_reindex χ nodes C G K hC (K.slots true) (walk_nodup χ _ _ _)
    (fun t => t ≤ K.time) ?_
  intro x
  rw [cut_mem, InWindow]
  simp only [ite_true]
  have h := K.gap_pos
  omega

/-- The exact label-indexed form of Claim 1, including its incompatible range. -/
def LabelPOAtEveryGap : Prop :=
  ∀ (_nodes : LiftPositions χ) (K : Cut χ) (z : Lift χ)
    (C : Finset (Vector I)) (hC : IsCluster χ C) (G : Vector I → ℝ),
    LabelExpansion χ C hC G K → z.time = K.time →
      Euler χ z.vec (labelCut χ C hC G K) ≤ 0 ∧
      Euler χ z.vec (K.column.vec - labelCut χ C hC G K) ≤ 0 ∧
      (Compat χ z.label K.column.label →
        Euler χ z.vec (labelCut χ C hC G K) = 0 ∧
        Euler χ z.vec (K.column.vec - labelCut χ C hC G K) = 0)

theorem label_po_at_every_gap (stepA : SubwordInput cs) (equivariance : LiftEquivariance χ)
    (chron : ChronologicalEuler χ) : LabelPOAtEveryGap χ := by
  intro nodes K z C hC G h hz
  have hex := (expands_iff_label_expansion χ nodes C G K hC).mpr h
  have hcut := cut_part_eq_label_cut χ nodes C G K hC
  have hpost : cutPart χ nodes C G K false = K.column.vec - labelCut χ C hC G K := by
    rw [← hcut, cut_support χ (support_from_chronology χ chron) nodes C G K hC hex]
    abel
  simpa only [hcut, hpost] using
    po_at_every_gap χ stepA equivariance chron (support_from_chronology χ chron) nodes K z C G hC hex hz

end CutOrthogonality

noncomputable section

set_option linter.unusedSectionVars false

namespace CutOrthogonality

namespace L87Inputs

open F16 F16.Glue

variable {I W : Type} [Group W] {M : CoxeterMatrix I}

variable [Fintype I] [DecidableEq I] [Finite W]

variable {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "B" => F16.CoxeterMatrix.geometricForm M

local notation "c" => (χ.prod true * χ.prod false)

/-- The two definitions of the level of a label agree. -/
theorem level_eq_levl (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs) :
    level χ a = LFNBT.levl χ a := by
  obtain ⟨h1, h2⟩ := level_spec χ hirr ha
  exact (LFNBTAux.kspec χ (F44.OptApi.levelsL1_at cs hirr χ) a ha).2.2 _ h1 h2

theorem lift_time_eq (hirr : IsIrreducible M) (u : Lift χ) :
    u.time = LFNBT.time χ u.label u.index := by
  unfold Lift.time LFNBT.time period
  rw [level_eq_levl χ hirr u.valid]

theorem lift_vec_eq (u : Lift χ) : u.vec = LFNBT.lift χ u.label u.index := rfl

theorem isPosition_iff (i : I) (t : ℤ) : LFT.IsPosition χ i t ↔ χ.colour i = timeColour t := by
  unfold LFT.IsPosition timeColour
  rw [Int.even_iff, Int.odd_iff]
  rcases Int.emod_two_eq_zero_or_one t with h | h <;> cases χ.colour i <;> simp [h]

theorem position_eq_beta (x : Slot χ) : position χ x = LFT.beta χ x.node x.time := by
  unfold position LFT.beta
  have hc := x.colour
  cases h : timeColour x.time
  · rw [h] at hc
    simp [hc, LFNBT.cox]
  · rw [h] at hc
    have ho : x.time % 2 = 1 := by simpa [timeColour] using h
    have hd : (x.time - 1) / 2 = x.time / 2 := by omega
    simp [hc, hd, LFNBT.cox]

theorem level_eq_zero_iff (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs) :
    level χ a = 0 ↔ ∃ i, χ.colour i = false ∧ a = -simpleRoot i := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  rw [level_eq_levl χ hirr ha]
  constructor
  · exact LFNBTAux.lev0 χ hL ha
  · rintro ⟨i, hi, rfl⟩
    exact LFNBTAux.lev_neg_white χ i hi

theorem level_eq_one_iff (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs) :
    level χ a = 1 ↔ ∃ i, χ.colour i = true ∧ a = simpleRoot i := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  rw [level_eq_levl χ hirr ha]
  constructor
  · exact LFNBTAux.lev1 χ hL ha
  · rintro ⟨i, hi, rfl⟩
    exact LFNBTAux.lev_black χ i hi

theorem level_top (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs)
    (h : level χ a = χ.order + 1) : ∃ i, χ.colour i = true ∧ a = -simpleRoot i := by
  rw [level_eq_levl χ hirr ha] at h
  exact LFNBTAux.levh1 χ (F44.OptApi.levelsL1_at cs hirr χ) ha h

/-- Labels of levels 1 to h are positive roots. -/
theorem mem_positiveRoots_of_level (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs)
    (h1 : 1 ≤ level χ a) (h2 : level χ a ≤ χ.order) : a ∈ positiveRoots cs := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  rcases (F44.Bridge.mem_aPos cs a).1 ha with h | ⟨k, rfl⟩
  · exact h
  · exfalso
    rw [level_eq_levl χ hirr ha] at h1 h2
    cases hk : χ.colour k
    · rw [LFNBTAux.lev_neg_white χ k hk] at h1
      omega
    · rw [LFNBTAux.lev_neg_black χ hL k hk] at h2
      omega

theorem lift_rotate (hirr : IsIrreducible M) (u : Lift χ) :
    ∃ v : Lift χ, v.label = Rphi χ u.label ∧ v.time = u.time + 2 ∧ v.vec = σ c u.vec := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨z', ht, hv⟩ := HXLFTAux.s1 χ hL u.valid u.index
  refine ⟨⟨Rphi χ u.label, LFNBTAux.rphi_mem cs χ u.valid, z'⟩, rfl, ?_, hv⟩
  rw [lift_time_eq χ hirr, lift_time_eq χ hirr u]
  exact ht

/-- Input 2.2 of Step B. -/
theorem liftEquivariance_holds (hirr : IsIrreducible M) : LiftEquivariance χ :=
  ⟨lift_rotate χ hirr, fun _ ha => level_eq_zero_iff χ hirr ha,
    fun _ ha => level_eq_one_iff χ hirr ha,
    fun a ha b hb => ((F72.Rot.compat_rot cs hirr χ a ha).2 b hb).1.symm⟩

/-- Every lift is the rotation of a lift two time steps earlier. -/
theorem lift_unrotate (hirr : IsIrreducible M) (u : Lift χ) :
    ∃ v : Lift χ, u.time = v.time + 2 ∧ u.vec = σ c v.vec := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨b, hb, z⟩ := u
  obtain ⟨a, ha, rfl⟩ := (F44.Bridge.rphi_bijOn cs χ).surjOn (Finset.mem_coe.2 hb)
  obtain ⟨z0, ht, hv⟩ := HXLFTAux.s1' χ hL (Finset.mem_coe.1 ha) z
  refine ⟨⟨a, Finset.mem_coe.1 ha, z0⟩, ?_, hv⟩
  rw [lift_time_eq χ hirr, lift_time_eq χ hirr ⟨a, Finset.mem_coe.1 ha, z0⟩]
  exact ht.symm

theorem lift_eq_of_time_vec (hirr : IsIrreducible M) {u v : Lift χ}
    (ht : u.time = v.time) (hv : u.vec = v.vec) : u = v := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  rw [lift_time_eq χ hirr u, lift_time_eq χ hirr v] at ht
  obtain ⟨a, ha, z⟩ := u
  obtain ⟨a', ha', z'⟩ := v
  have h1 : (LFNBT.levl χ a : ℤ) ≤ (χ.order : ℤ) + 1 := by
    exact_mod_cast (LFNBTAux.kspec χ hL a ha).1
  have h2 : (LFNBT.levl χ a' : ℤ) ≤ (χ.order : ℤ) + 1 := by
    exact_mod_cast (LFNBTAux.kspec χ hL a' ha').1
  have h3 : (0 : ℤ) ≤ (LFNBT.levl χ a : ℤ) := by positivity
  have h4 : (0 : ℤ) ≤ (LFNBT.levl χ a' : ℤ) := by positivity
  have hp : (0 : ℤ) ≤ (χ.order : ℤ) + 2 := by positivity
  have hz : z = z' := by
    change (LFNBT.levl χ a : ℤ) + z * ((χ.order : ℤ) + 2) =
      (LFNBT.levl χ a' : ℤ) + z' * ((χ.order : ℤ) + 2) at ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := mul_le_mul_of_nonneg_right (show z + 1 ≤ z' by omega) hp
      linarith
    · have := mul_le_mul_of_nonneg_right (show z' + 1 ≤ z by omega) hp
      linarith
  subst hz
  have hs : ((-1 : ℝ) ^ z) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hv' : (-1 : ℝ) ^ z • σ (c ^ z) a = (-1 : ℝ) ^ z • σ (c ^ z) a' := hv
  have ha2 : a = a' := HXLFTAux.sig_inj cs _ (smul_right_injective _ hs hv')
  subst ha2
  rfl

/-- Every lift is at exactly one slot of its time. -/
theorem lift_node (hirr : IsIrreducible M) (u : Lift χ) :
    ∃! i : I, ∃ hc : χ.colour i = timeColour u.time, position χ ⟨u.time, i, hc⟩ = u.vec := by
  obtain ⟨i, ⟨hi, he⟩, hu⟩ := LFT.unitProof_LFT I W M cs χ hirr u.label u.valid u.index
  rw [← lift_time_eq χ hirr u] at hi he
  refine ⟨i, ⟨(isPosition_iff χ i _).1 hi, (position_eq_beta χ _).trans he.symm⟩, ?_⟩
  rintro j ⟨hj, hp⟩
  refine hu j ⟨?_, ?_⟩
  · rw [← lift_time_eq χ hirr u]
    exact (isPosition_iff χ j _).2 hj
  · rw [← lift_time_eq χ hirr u, ← lift_vec_eq χ u, ← hp]
    exact position_eq_beta χ _

theorem timeColour_add_two (t : ℤ) : timeColour (t + 2) = timeColour t := by
  rw [show t + 2 = (t + 1) + 1 by ring, timeColour_succ, timeColour_succ, Bool.not_not]

theorem position_add_two (t : ℤ) (i : I) (h : χ.colour i = timeColour t)
    (h' : χ.colour i = timeColour (t + 2)) :
    position χ ⟨t + 2, i, h'⟩ = σ c (position χ ⟨t, i, h⟩) := by
  rw [position_frame χ, position_frame χ]
  change σ (frame χ (t + 2)) (simpleRoot i) = σ c (σ (frame χ t) (simpleRoot i))
  rw [frame_add_two, geometricRepresentation_mul_apply]

theorem position_zero (i : I) (h : χ.colour i = timeColour 0) :
    position χ ⟨0, i, h⟩ = -simpleRoot i := by
  simp [position, timeColour, geometricRepresentation_one_apply]

theorem position_one (i : I) (h : χ.colour i = timeColour 1) :
    position χ ⟨1, i, h⟩ = simpleRoot i := by
  simp [position, timeColour, geometricRepresentation_one_apply]

/-- All slots of one time are slots of lifts. -/
def Covered (t : ℤ) : Prop :=
  ∀ (i : I) (h : χ.colour i = timeColour t),
    ∃ u : Lift χ, u.time = t ∧ u.vec = position χ ⟨t, i, h⟩

theorem covered_zero (hirr : IsIrreducible M) : Covered χ 0 := by
  intro i h
  have hi : χ.colour i = false := by simpa [timeColour] using h
  have ha := F44.Vert.neg_simpleRoot_mem_aPos cs i
  refine ⟨⟨-simpleRoot i, ha, 0⟩, ?_, ?_⟩
  · unfold Lift.time
    simp [(level_eq_zero_iff χ hirr ha).2 ⟨i, hi, rfl⟩]
  · rw [position_zero, lift_vec_eq, LFNBTAux.lift_zero]

theorem covered_one (hirr : IsIrreducible M) : Covered χ 1 := by
  intro i h
  have hi : χ.colour i = true := by simpa [timeColour] using h
  have ha := F44.Vert.simpleRoot_mem_aPos cs i
  refine ⟨⟨simpleRoot i, ha, 0⟩, ?_, ?_⟩
  · unfold Lift.time
    simp [(level_eq_one_iff χ hirr ha).2 ⟨i, hi, rfl⟩]
  · rw [position_one, lift_vec_eq, LFNBTAux.lift_zero]

theorem covered_up (hirr : IsIrreducible M) (t : ℤ) (H : Covered χ t) : Covered χ (t + 2) := by
  intro i h
  have h0 : χ.colour i = timeColour t := h.trans (timeColour_add_two t)
  obtain ⟨u, ht, hv⟩ := H i h0
  obtain ⟨v, -, ht', hv'⟩ := lift_rotate χ hirr u
  exact ⟨v, by rw [ht', ht], by rw [hv', hv, position_add_two χ t i h0 h]⟩

theorem covered_down (hirr : IsIrreducible M) (t : ℤ) (H : Covered χ (t + 2)) : Covered χ t := by
  intro i h
  have h2 : χ.colour i = timeColour (t + 2) := h.trans (timeColour_add_two t).symm
  obtain ⟨u, ht, hv⟩ := H i h2
  obtain ⟨v, ht', hv'⟩ := lift_unrotate χ hirr u
  refine ⟨v, by omega, ?_⟩
  apply HXLFTAux.sig_inj cs c
  rw [← hv', hv, position_add_two χ t i h h2]

theorem covered (hirr : IsIrreducible M) (t : ℤ) : Covered χ t := by
  have hQ : ∀ n : ℤ, Covered χ n ∧ Covered χ (n + 1) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨covered_zero χ hirr, by rw [zero_add]; exact covered_one χ hirr⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
      exact covered_up χ hirr _ ih.1
    | pred k ih =>
      refine ⟨covered_down χ hirr _ ?_, ?_⟩
      · rw [show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by ring]
        exact ih.2
      · rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]
        exact ih.1
  exact (hQ t).1

/-- Every slot is the slot of a lift. -/
theorem slot_lift (hirr : IsIrreducible M) (x : Slot χ) :
    ∃ u : Lift χ, u.time = x.time ∧ u.vec = position χ x :=
  covered χ hirr x.time x.node x.colour

/-- The slot of a lift. -/
def liftSlot (hirr : IsIrreducible M) (u : Lift χ) : Slot χ :=
  ⟨u.time, (lift_node χ hirr u).exists.choose, (lift_node χ hirr u).exists.choose_spec.choose⟩

theorem liftSlot_time (hirr : IsIrreducible M) (u : Lift χ) :
    (liftSlot χ hirr u).time = u.time := rfl

theorem liftSlot_vec (hirr : IsIrreducible M) (u : Lift χ) :
    position χ (liftSlot χ hirr u) = u.vec :=
  (lift_node χ hirr u).exists.choose_spec.choose_spec

theorem liftSlot_injective (hirr : IsIrreducible M) : Function.Injective (liftSlot χ hirr) := by
  intro u v h
  exact lift_eq_of_time_vec χ hirr (congrArg Slot.time h)
    ((liftSlot_vec χ hirr u).symm.trans ((congrArg (position χ) h).trans (liftSlot_vec χ hirr v)))

theorem slot_ext {x y : Slot χ} (ht : x.time = y.time) (hn : x.node = y.node) : x = y := by
  obtain ⟨t, i, h⟩ := x
  obtain ⟨t', i', h'⟩ := y
  change t = t' at ht
  change i = i' at hn
  subst ht
  subst hn
  rfl

theorem liftSlot_bijective (hirr : IsIrreducible M) : Function.Bijective (liftSlot χ hirr) := by
  refine ⟨liftSlot_injective χ hirr, fun x => ?_⟩
  obtain ⟨u, ht, hv⟩ := slot_lift χ hirr x
  refine ⟨u, slot_ext χ ht ?_⟩
  obtain ⟨t, i, h⟩ := x
  change u.time = t at ht
  subst ht
  exact (lift_node χ hirr u).unique ⟨(liftSlot χ hirr u).colour, liftSlot_vec χ hirr u⟩
    ⟨h, hv.symm⟩

/-- The bijection of input 2.12. -/
def liftPositions (hirr : IsIrreducible M) : LiftPositions χ where
  equiv := Equiv.ofBijective (liftSlot χ hirr) (liftSlot_bijective χ hirr)
  time_eq := fun _ => rfl
  vec_eq := fun u => liftSlot_vec χ hirr u

/-- Input 2.12 of Step B. -/
theorem nodesOfLifts_holds (hirr : IsIrreducible M) : NodesOfLifts χ :=
  ⟨liftPositions χ hirr⟩

/-- The bicolouring with the two colours exchanged. -/
def flipColouring : F16.Bicolouring cs where
  colour := fun i => !χ.colour i
  comm := fun i j h => χ.comm i j (by simpa using congrArg Bool.not h)

variable (χ' : F16.Bicolouring cs)

theorem prod_flip (hχ : ∀ i, χ'.colour i = !χ.colour i) (e : Bool) : χ'.prod e = χ.prod (!e) := by
  unfold F16.Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hχ]
  cases e <;> cases χ.colour i <;> simp

theorem order_flip (hχ : ∀ i, χ'.colour i = !χ.colour i) : χ'.order = χ.order := by
  change orderOf (χ'.prod true * χ'.prod false) = orderOf (χ.prod true * χ.prod false)
  rw [prod_flip χ χ' hχ true, prod_flip χ χ' hχ false]
  change orderOf (χ.prod false * χ.prod true) = _
  rw [← orderOf_inv (χ.prod true * χ.prod false), mul_inv_rev, F66.Colour.prod_inv cs χ,
    F66.Colour.prod_inv cs χ]

theorem timeColour_sub (u t : ℤ) :
    timeColour (u - t) = if timeColour t then !timeColour u else timeColour u := by
  unfold timeColour
  have key : (u - t) % 2 = 1 ↔ ¬((u % 2 = 1) ↔ (t % 2 = 1)) := by omega
  by_cases h : u % 2 = 1 <;> by_cases h' : t % 2 = 1 <;> simp [key, h, h']

theorem frame_one : frame χ 1 = 1 := by simp [frame, timeColour]

/-- Left multiplication by the white product changes the frame to that of the other colouring. -/
theorem white_mul_frame (hχ : ∀ i, χ'.colour i = !χ.colour i) (s : ℤ) :
    χ.prod false * frame χ s = frame χ' (s + 1) := by
  have hw := F49.BaseApi.prod_mul_self16 cs χ false
  have hb := F49.BaseApi.prod_mul_self16 cs χ true
  have hconj (p : ℤ) :
      (χ.prod false * χ.prod true) ^ p = χ.prod false * c ^ p * χ.prod false := by
    have h1 : χ.prod false * χ.prod true = χ.prod false * c * (χ.prod false)⁻¹ := by group
    rw [h1, conj_zpow, F66.Colour.prod_inv cs χ false]
  have ht : χ'.prod true = χ.prod false := prod_flip χ χ' hχ true
  have hf : χ'.prod false = χ.prod true := prod_flip χ χ' hχ false
  unfold frame
  rw [ht, hf, timeColour_succ]
  cases h : timeColour s
  · have hs : s % 2 ≠ 1 := by simpa [timeColour] using h
    have he : (s + 1) / 2 = s / 2 := by omega
    simp only [he, hconj, Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_one, mul_assoc]
  · have hs : s % 2 = 1 := by simpa [timeColour] using h
    have he : (s + 1) / 2 = s / 2 + 1 := by omega
    rw [he, zpow_add_one, hconj]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one]
    calc χ.prod false * c ^ (s / 2)
        = χ.prod false * c ^ (s / 2) * (χ.prod false * χ.prod false) *
            (χ.prod true * χ.prod true) := by rw [hw, hb, mul_one, mul_one]
      _ = _ := by simp only [mul_assoc]

theorem frame_shift (s m : ℤ) : frame χ (s + 2 * m) = c ^ m * frame χ s := by
  have hc : timeColour (s + 2 * m) = timeColour s := by
    unfold timeColour
    rw [show (s + 2 * m) % 2 = s % 2 by omega]
  unfold frame
  rw [hc, show (s + 2 * m) / 2 = m + s / 2 by omega, zpow_add, mul_assoc]

theorem frame_shift_quot (s u m : ℤ) :
    (frame χ (s + 2 * m))⁻¹ * frame χ u = (frame χ s)⁻¹ * frame χ (u - 2 * m) := by
  have h := frame_shift χ (u - 2 * m) m
  rw [sub_add_cancel] at h
  rw [h, frame_shift χ s m, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem frame_quot_forward (hχ : ∀ i, χ'.colour i = !χ.colour i) (t u : ℤ) :
    (frame χ (t + 1))⁻¹ * frame χ u =
      if timeColour t then frame χ' (u - t) else frame χ (u - t) := by
  cases h : timeColour t
  · have hs : t % 2 ≠ 1 := by simpa [timeColour] using h
    have e := frame_shift_quot χ 1 u (t / 2)
    rw [show 1 + 2 * (t / 2) = t + 1 by omega, show u - 2 * (t / 2) = u - t by omega,
      frame_one, inv_one, one_mul] at e
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact e
  · have hs : t % 2 = 1 := by simpa [timeColour] using h
    have e := frame_shift_quot χ 0 u (t / 2 + 1)
    rw [show 0 + 2 * (t / 2 + 1) = t + 1 by omega,
      show u - 2 * (t / 2 + 1) = u - t - 1 by omega, frame_zero, F66.Colour.prod_inv cs χ false,
      white_mul_frame χ χ' hχ, sub_add_cancel] at e
    simp only [↓reduceIte]
    exact e

theorem frame_quot_backward (hχ : ∀ i, χ'.colour i = !χ.colour i) (t u : ℤ) :
    (frame χ t)⁻¹ * frame χ u =
      if timeColour t then frame χ (u - t + 1) else frame χ' (u - t + 1) := by
  cases h : timeColour t
  · have hs : t % 2 ≠ 1 := by simpa [timeColour] using h
    have e := frame_shift_quot χ 0 u (t / 2)
    rw [show 0 + 2 * (t / 2) = t by omega, show u - 2 * (t / 2) = u - t by omega,
      frame_zero, F66.Colour.prod_inv cs χ false, white_mul_frame χ χ' hχ] at e
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact e
  · have hs : t % 2 = 1 := by simpa [timeColour] using h
    have e := frame_shift_quot χ 1 u (t / 2)
    rw [show 1 + 2 * (t / 2) = t by omega, show u - 2 * (t / 2) = u - t + 1 by omega,
      frame_one, inv_one, one_mul] at e
    simp only [↓reduceIte]
    exact e

theorem form_quot (g k : W) (x y : Vector I) : B (σ g x) (σ k y) = B x (σ (g⁻¹ * k) y) := by
  rw [← geometricForm_geometricRepresentation cs g x (σ (g⁻¹ * k) y),
    ← geometricRepresentation_mul_apply cs g, mul_inv_cancel_left]

theorem euler_closed_forward (hχ : ∀ i, χ'.colour i = !χ.colour i) (x y : Slot χ) :
    Euler χ (position χ x) (position χ y) =
      -((σ (if timeColour x.time then frame χ' (y.time - x.time) else frame χ (y.time - x.time))
          (simpleRoot y.node)) x.node) / 2 := by
  rw [euler_position_left, position_frame χ y, form_quot, frame_quot_forward χ χ' hχ,
    weight_pair, neg_div]

theorem euler_closed_backward (hχ : ∀ i, χ'.colour i = !χ.colour i) (x y : Slot χ) :
    Euler χ (position χ y) (position χ x) =
      ((σ (if timeColour x.time then frame χ (y.time - x.time + 1)
          else frame χ' (y.time - x.time + 1)) (simpleRoot y.node)) x.node) / 2 := by
  rw [euler_position_right, position_frame χ y, form_quot, frame_quot_backward χ χ' hχ,
    weight_pair]

/-- Forward form with one colouring, in which the first node is white. -/
theorem forward_coordinate (x y : Slot χ) :
    ∃ ψ : F16.Bicolouring cs, ψ.order = χ.order ∧ ψ.colour x.node = false ∧
      ψ.colour y.node = timeColour (y.time - x.time) ∧
      Euler χ (position χ x) (position χ y) =
        -((σ (frame ψ (y.time - x.time)) (simpleRoot y.node)) x.node) / 2 := by
  have hf : ∀ i, (flipColouring χ).colour i = !χ.colour i := fun _ => rfl
  have e := euler_closed_forward χ (flipColouring χ) hf x y
  have hx := x.colour
  have hy := y.colour
  have hd := timeColour_sub y.time x.time
  cases h : timeColour x.time
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at e hd
    exact ⟨χ, rfl, hx.trans h, hy.trans hd.symm, e⟩
  · simp only [h, ↓reduceIte] at e hd
    exact ⟨flipColouring χ, order_flip χ _ hf, by rw [hf, hx, h]; rfl, by rw [hf, hy, hd], e⟩

/-- Backward form with one colouring. -/
theorem backward_coordinate (x y : Slot χ) :
    ∃ ψ : F16.Bicolouring cs, ψ.order = χ.order ∧
      ψ.colour y.node = timeColour (y.time - x.time + 1) ∧
      Euler χ (position χ y) (position χ x) =
        ((σ (frame ψ (y.time - x.time + 1)) (simpleRoot y.node)) x.node) / 2 := by
  have hf : ∀ i, (flipColouring χ).colour i = !χ.colour i := fun _ => rfl
  have e := euler_closed_backward χ (flipColouring χ) hf x y
  have hy := y.colour
  have hd := timeColour_sub y.time x.time
  cases h : timeColour x.time
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at e hd
    exact ⟨flipColouring χ, order_flip χ _ hf, by rw [hf, hy, timeColour_succ, hd], e⟩
  · simp only [h, ↓reduceIte] at e hd
    exact ⟨χ, rfl, by rw [hy, timeColour_succ, hd, Bool.not_not], e⟩

/-- A label whose lift has its time in one period has index zero. -/
theorem index_zero (hirr : IsIrreducible M) {a : Vector I} (ha : a ∈ aPos cs) (n : ℤ)
    (h0 : 0 ≤ LFNBT.time χ a n) (h1 : LFNBT.time χ a n ≤ (χ.order : ℤ) + 1) : n = 0 := by
  have hh : (LFNBT.levl χ a : ℤ) ≤ (χ.order : ℤ) + 1 := by
    exact_mod_cast (LFNBTAux.kspec χ (F44.OptApi.levelsL1_at cs hirr χ) a ha).1
  have hl : (0 : ℤ) ≤ (LFNBT.levl χ a : ℤ) := by positivity
  have hp : (0 : ℤ) ≤ (χ.order : ℤ) + 2 := by positivity
  unfold LFNBT.time at h0 h1
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · have := mul_le_mul_of_nonneg_right (show n ≤ -1 by omega) hp
    linarith
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega) hp
    linarith

/-- In times 0 to h + 1 a slot vector is a label, and its level is the time. -/
theorem frame_vector_label (hirr : IsIrreducible M) (i : I) (t : ℤ)
    (hc : χ.colour i = timeColour t) (h0 : 0 ≤ t) (h1 : t ≤ (χ.order : ℤ) + 1) :
    σ (frame χ t) (simpleRoot i) ∈ aPos cs ∧
      (level χ (σ (frame χ t) (simpleRoot i)) : ℤ) = t := by
  obtain ⟨u, ht, hv⟩ := slot_lift χ hirr ⟨t, i, hc⟩
  change u.time = t at ht
  have hz : u.index = 0 := by
    apply index_zero χ hirr u.valid <;> rw [← lift_time_eq χ hirr u, ht] <;> assumption
  have hl : u.vec = u.label := by rw [lift_vec_eq, hz, LFNBTAux.lift_zero]
  have hr : u.time = (level χ u.label : ℤ) := by
    unfold Lift.time
    rw [hz, zero_mul, add_zero]
  rw [position_frame χ, hl] at hv
  have hv' : u.label = σ (frame χ t) (simpleRoot i) := hv
  rw [← hv']
  exact ⟨u.valid, by rw [← hr, ht]⟩

theorem frame_simpleRoot_nonneg (hirr : IsIrreducible M) (i : I) (t : ℤ)
    (hc : χ.colour i = timeColour t) (h1 : 1 ≤ t) (h2 : t ≤ χ.order) (k : I) :
    0 ≤ (σ (frame χ t) (simpleRoot i)) k := by
  obtain ⟨hm, hl⟩ := frame_vector_label χ hirr i t hc (by omega) (by omega)
  exact (mem_positiveRoots_of_level χ hirr hm (by omega) (by omega)).2 k

theorem frame_simpleRoot_top (hirr : IsIrreducible M) (i : I)
    (hc : χ.colour i = timeColour ((χ.order : ℤ) + 1)) :
    ∃ m, χ.colour m = true ∧ σ (frame χ ((χ.order : ℤ) + 1)) (simpleRoot i) = -simpleRoot m := by
  obtain ⟨hm, hl⟩ := frame_vector_label χ hirr i _ hc (by positivity) le_rfl
  exact level_top χ hirr hm (by exact_mod_cast hl)

/-- The white coordinates of the slot vectors are nonnegative through one period. -/
theorem white_coordinate_nonneg (hirr : IsIrreducible M) (i k : I) (hi : χ.colour i = false)
    (d : ℤ) (hk : χ.colour k = timeColour d) (h0 : 0 ≤ d) (h1 : d ≤ (χ.order : ℤ) + 1)
    (hne : d = 0 → i ≠ k) : 0 ≤ (σ (frame χ d) (simpleRoot k)) i := by
  rcases (show d = 0 ∨ (1 ≤ d ∧ d ≤ (χ.order : ℤ)) ∨ d = (χ.order : ℤ) + 1 by omega) with
    h | h | h
  · subst h
    have hkw : χ.colour k = false := by simpa [timeColour] using hk
    rw [frame_zero, F66.Colour.prod_simpleRoot_of_colour cs χ false k hkw, Finsupp.neg_apply,
      LFNBTAux.sr_apply_ne (hne rfl), neg_zero]
  · exact frame_simpleRoot_nonneg χ hirr k d hk h.1 h.2 i
  · subst h
    obtain ⟨m, hm, he⟩ := frame_simpleRoot_top χ hirr k hk
    have him : i ≠ m := by
      rintro rfl
      rw [hi] at hm
      exact Bool.false_ne_true hm
    rw [he, Finsupp.neg_apply, LFNBTAux.sr_apply_ne him, neg_zero]

/-- Clause 1 of input 2.3. -/
theorem chron_nonpos (hirr : IsIrreducible M) (u v : Lift χ) (hne : u.label ≠ v.label)
    (h0 : 0 ≤ v.time - u.time) (h1 : v.time - u.time < period χ) :
    Euler χ u.vec v.vec ≤ 0 := by
  unfold period at h1
  obtain ⟨ψ, ho, hx, hy, he⟩ := forward_coordinate χ (liftSlot χ hirr u) (liftSlot χ hirr v)
  rw [liftSlot_vec, liftSlot_vec] at he
  rw [he]
  have hd : v.time - u.time = 0 → (liftSlot χ hirr u).node ≠ (liftSlot χ hirr v).node := by
    intro hd hn
    apply hne
    have ht : (liftSlot χ hirr u).time = (liftSlot χ hirr v).time := by
      rw [liftSlot_time, liftSlot_time]
      omega
    exact congrArg Lift.label (liftSlot_injective χ hirr (slot_ext χ ht hn))
  have hp := white_coordinate_nonneg ψ hirr _ _ hx (v.time - u.time) hy h0
    (by rw [ho]; omega) hd
  rw [liftSlot_time, liftSlot_time]
  linarith

/-- Clause 3 of input 2.3. -/
theorem chron_backward (hirr : IsIrreducible M) (u v : Lift χ)
    (h1 : 1 ≤ v.time - u.time) (h2 : v.time - u.time ≤ (χ.order : ℤ) - 1) :
    0 ≤ Euler χ v.vec u.vec := by
  obtain ⟨ψ, ho, hy, he⟩ := backward_coordinate χ (liftSlot χ hirr u) (liftSlot χ hirr v)
  rw [liftSlot_vec, liftSlot_vec] at he
  rw [he]
  have hp := frame_simpleRoot_nonneg ψ hirr _ (v.time - u.time + 1) hy (by omega)
    (by rw [ho]; omega) (liftSlot χ hirr u).node
  rw [liftSlot_time, liftSlot_time]
  linarith

theorem euler_white_left (i : I) (hi : χ.colour i = false) (y : Vector I) :
    Euler χ (simpleRoot i) y = y i / 2 := by
  have h := euler_symmetrize χ (simpleRoot i) y
  have h2 := euler_simple_right χ y i
  rw [hi] at h2
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  rw [geometricForm_comm y (simpleRoot i)] at h2
  linarith

theorem euler_black_right (i : I) (hi : χ.colour i = true) (y : Vector I) :
    Euler χ y (simpleRoot i) = y i / 2 := by
  have h2 := euler_simple_right χ y i
  rw [hi] at h2
  simpa only [↓reduceIte] using h2

theorem euler_cox_right (x y : Vector I) :
    Euler χ x (σ (LFNBT.cox χ) y) = -Euler χ y x := (euler_coxeter χ x y).1

theorem euler_cox_both (x y : Vector I) :
    Euler χ (σ (LFNBT.cox χ) x) (σ (LFNBT.cox χ) y) = Euler χ x y := (euler_coxeter χ x y).2

theorem lift_succ (x : Vector I) (n : ℤ) :
    LFNBT.lift χ x (n + 1) = -σ (LFNBT.cox χ) (LFNBT.lift χ x n) := by
  have h := LFNBTAux.lift_neg_succ χ (-x) n
  simpa only [neg_neg, LFNBT.lift, map_neg, smul_neg] using h

theorem lift_comp (x : Vector I) (m n : ℤ) :
    LFNBT.lift χ (LFNBT.lift χ x m) n = LFNBT.lift χ x (n + m) := by
  unfold LFNBT.lift
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add, geometricRepresentation_mul_apply,
    map_smul, smul_smul]

theorem lift_invariant (x y : Vector I) (n : ℤ) :
    Euler χ (LFNBT.lift χ x n) (LFNBT.lift χ y n) = Euler χ x y := by
  have hs (k : ℤ) : Euler χ (LFNBT.lift χ x (k + 1)) (LFNBT.lift χ y (k + 1)) =
      Euler χ (LFNBT.lift χ x k) (LFNBT.lift χ y k) := by
    simp only [lift_succ, map_neg, LinearMap.neg_apply, neg_neg, euler_cox_both]
  induction n using Int.induction_on with
  | zero => rw [LFNBTAux.lift_zero, LFNBTAux.lift_zero]
  | succ k ih => exact (hs _).trans ih
  | pred k ih =>
    rw [← hs, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]
    exact ih

/-- The case in which the first label is a negative simple root. -/
theorem negative_simple_pair (hirr : IsIrreducible M) (i : I) {b : Vector I} (hb : b ∈ aPos cs)
    (hc : b i = 0) (n m : ℤ)
    (lo : 0 ≤ LFNBT.time χ b m - LFNBT.time χ (-simpleRoot i) n)
    (hi : LFNBT.time χ b m - LFNBT.time χ (-simpleRoot i) n ≤ (χ.order : ℤ) + 1) :
    Euler χ (LFNBT.lift χ (-simpleRoot i) n) (LFNBT.lift χ b m) = 0 := by
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  obtain ⟨d, hdef⟩ : ∃ d : ℤ, d = m - n := ⟨_, rfl⟩
  have he := lift_invariant χ (-simpleRoot i) (LFNBT.lift χ b d) n
  rw [lift_comp, show n + d = m by omega] at he
  rw [he]
  have ht : LFNBT.time χ b d = LFNBT.time χ b m - LFNBT.time χ (-simpleRoot i) n +
      (LFNBT.levl χ (-simpleRoot i) : ℤ) := by
    unfold LFNBT.time
    rw [hdef]
    ring
  cases hcol : χ.colour i with
  | false =>
    rw [LFNBTAux.lev_neg_white χ i hcol] at ht
    have hd := index_zero χ hirr hb d (by omega) (by omega)
    rw [hd, LFNBTAux.lift_zero, map_neg, LinearMap.neg_apply, euler_white_left χ i hcol, hc]
    norm_num
  | true =>
    rw [LFNBTAux.lev_neg_black χ hL i hcol, Nat.cast_add, Nat.cast_one] at ht
    by_cases hboundary : LFNBT.time χ b d = (χ.order : ℤ) + 1
    · have hd := index_zero χ hirr hb d (by omega) (by omega)
      rw [hd, LFNBT.time, zero_mul, add_zero] at hboundary
      obtain ⟨j, hj, rfl⟩ := LFNBTAux.levh1 χ hL hb (by exact_mod_cast hboundary)
      have hij : j ≠ i := by
        rintro rfl
        simp [LFNBTAux.sr_self] at hc
      simp only [hd, LFNBTAux.lift_zero, map_neg, LinearMap.neg_apply, neg_neg,
        euler_black_right χ j hj, LFNBTAux.sr_apply_ne hij, zero_div]
    · have hs : LFNBT.time χ b (d - 1) = LFNBT.time χ b d - ((χ.order : ℤ) + 2) := by
        unfold LFNBT.time
        ring
      have hd0 := index_zero χ hirr hb (d - 1) (by omega) (by omega)
      have hd : d = 0 + 1 := by omega
      simp only [hd, lift_succ, LFNBTAux.lift_zero, map_neg, LinearMap.neg_apply,
        euler_cox_right, euler_black_right χ i hcol, hc, zero_div, neg_zero]

/-- For a compatible ordered pair the Euler form is zero through one period. -/
theorem chronological (hirr : IsIrreducible M) {a b : Vector I}
    (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hc : Compat χ a b) (n m : ℤ)
    (lo : 0 ≤ LFNBT.time χ b m - LFNBT.time χ a n)
    (hi : LFNBT.time χ b m - LFNBT.time χ a n ≤ (χ.order : ℤ) + 1) :
    Euler χ (LFNBT.lift χ a n) (LFNBT.lift χ b m) = 0 := by
  obtain ⟨k, i, hai, hbi⟩ := hc
  have hL := F44.OptApi.levelsL1_at cs hirr χ
  induction k generalizing a b n m with
  | zero =>
    change a = -simpleRoot i at hai
    subst a
    exact negative_simple_pair χ hirr i hb hbi n m lo hi
  | succ k ih =>
    obtain ⟨na, hta, hva⟩ := HXLFTAux.s1 χ hL ha n
    obtain ⟨mb, htb, hvb⟩ := HXLFTAux.s1 χ hL hb m
    rw [Function.iterate_succ_apply] at hai hbi
    have hz := ih (LFNBTAux.rphi_mem cs χ ha) (LFNBTAux.rphi_mem cs χ hb) na mb
      (by omega) (by omega) hai hbi
    rw [hva, hvb, euler_cox_both] at hz
    exact hz

/-- Clause 2 of input 2.3. -/
theorem chron_compat (hirr : IsIrreducible M) (u v : Lift χ) (hc : Compat χ u.label v.label)
    (h0 : 0 ≤ v.time - u.time) (h1 : v.time - u.time < period χ) :
    Euler χ u.vec v.vec = 0 := by
  unfold period at h1
  rw [lift_time_eq χ hirr u, lift_time_eq χ hirr v] at h0 h1
  exact chronological χ hirr u.valid v.valid hc _ _ h0 (by omega)

/-- Input 2.3 of Step B. -/
theorem chronologicalEuler_holds (hirr : IsIrreducible M) : ChronologicalEuler χ :=
  fun u v hne h0 h1 => ⟨chron_nonpos χ hirr u v hne h0 h1,
    fun hc => chron_compat χ hirr u v hc h0 h1, fun h1' h2' => chron_backward χ hirr u v h1' h2'⟩

end L87Inputs

end CutOrthogonality

noncomputable section

namespace CutOrthogonality

variable {I W : Type} [Group W] {M : CoxeterMatrix I} [Fintype I] [DecidableEq I] [Finite W]

/-- Step A in the form that Step B uses. -/
theorem verified_subword_input (cs : CoxeterSystem M W) : SubwordInput cs := by
  intro U V ν hP hV hν
  simp only [F16.Glue.geometricRepresentation_eq_F9 cs, F9.Glue.geometricRepresentation_eq_F8 cs,
    F16.Glue.geometricForm_eq_F9 M, F9.Glue.geometricForm_eq_F8 M,
    F16.Glue.simpleRoot_eq_F9, F9.Glue.simpleRoot_eq_F8] at hP hν ⊢
  exact SubwordCut.subword_normalized cs U V ν
    (fun P i Q he k => by simpa only [one_mul] using hP P i Q he k) hV hν

theorem rowLift_euler_zero {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (hirr : F16.IsIrreducible M) (C : Finset (Vector I)) (hC : IsCluster χ C) (K : Cut χ)
    {a b : ↥C} (hab : a ≠ b) (ht : (rowLift χ C hC K a).time ≤ (rowLift χ C hC K b).time) :
    Euler χ (rowLift χ C hC K a).vec (rowLift χ C hC K b).vec = 0 := by
  have ha := rowLift_in_window χ C hC K a
  have hb := rowLift_in_window χ C hC K b
  have hne : (a : Vector I) ≠ (b : Vector I) := fun h => hab (Subtype.ext h)
  have hc := ((F16.CpfApi.mem_gammaC_iff χ C).mp hC.1).2 _ a.2 _ b.2 hne
  refine L87Inputs.chron_compat χ hirr _ _ hc (by omega) ?_
  unfold period
  unfold Cut.start at ha hb
  omega

theorem lift_euler_self {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (hirr : F16.IsIrreducible M) (u : Lift χ) : Euler χ u.vec u.vec = 1 / 2 := by
  rw [← L87Inputs.liftSlot_vec χ hirr u]
  exact position_diagonal χ _

theorem rowLift_linearIndependent {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (hirr : F16.IsIrreducible M) (C : Finset (Vector I)) (hC : IsCluster χ C) (K : Cut χ) :
    LinearIndependent ℝ (fun a : ↥C => (rowLift χ C hC K a).vec) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra! h
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, haS, hmin⟩ := (Finset.univ.filter (fun a : ↥C => g a ≠ 0)).exists_min_image
    (fun a => (rowLift χ C hC K a).time) ⟨i, by simpa using hi⟩
  have hga : g a ≠ 0 := by simpa using haS
  have h0 : Euler χ (rowLift χ C hC K a).vec (∑ b, g b • (rowLift χ C hC K b).vec) = 0 := by
    rw [hg, map_zero]
  rw [map_sum, Finset.sum_eq_single a] at h0
  · rw [map_smul, lift_euler_self χ hirr, smul_eq_mul] at h0
    exact hga (by linarith)
  · intro b _ hba
    by_cases hgb : g b = 0
    · rw [hgb, zero_smul, map_zero]
    · rw [map_smul, rowLift_euler_zero χ hirr C hC K (Ne.symm hba) (hmin b (by simpa using hgb)),
        smul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- Every column vector has an expansion in the lifts of a cluster in its backward window. -/
theorem exists_label_expansion {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (hirr : F16.IsIrreducible M) (C : Finset (Vector I)) (hC : IsCluster χ C) (K : Cut χ) :
    ∃ G : Vector I → ℝ, LabelExpansion χ C hC G K := by
  classical
  have hspan := (rowLift_linearIndependent χ hirr C hC K).span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_coe, hC.2, Module.finrank_finsupp_self])
  have hm : K.column.vec ∈ Submodule.span ℝ
      (Set.range (fun a : ↥C => (rowLift χ C hC K a).vec)) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hm
  refine ⟨fun v => if h : v ∈ C then g ⟨v, h⟩ else 0, ?_⟩
  unfold LabelExpansion
  rw [← hg, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [dif_pos a.2]

/-- The lifts are the slots, and the pairing is nonpositive on both parts of the cut at every gap. -/
theorem labelPOAtEveryGap_holds {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (hirr : F16.IsIrreducible M) : NodesOfLifts χ ∧ LabelPOAtEveryGap χ :=
  ⟨L87Inputs.nodesOfLifts_holds χ hirr,
    label_po_at_every_gap χ (verified_subword_input cs) (L87Inputs.liftEquivariance_holds χ hirr)
      (L87Inputs.chronologicalEuler_holds χ hirr)⟩

/-- PO at every gap, with no input: for a lift `K.column` of a label, a cut time `K.time` at a gap
from 1 to h, a lift `z` at the cut time, a cluster `C` and an expansion of the column vector in the
lifts of `C` in the backward window, the Euler form of `z` with each of the two parts of the
expansion is at most 0, and it is 0 on both parts when the two labels are compatible. -/
theorem po_every_gap {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (hirr : F16.IsIrreducible M) (K : Cut χ) (z : Lift χ) (C : Finset (Vector I))
    (hC : IsCluster χ C) (G : Vector I → ℝ) (hex : LabelExpansion χ C hC G K)
    (hz : z.time = K.time) :
    Euler χ z.vec (labelCut χ C hC G K) ≤ 0 ∧
      Euler χ z.vec (K.column.vec - labelCut χ C hC G K) ≤ 0 ∧
      (F16.Compat χ z.label K.column.label →
        Euler χ z.vec (labelCut χ C hC G K) = 0 ∧
        Euler χ z.vec (K.column.vec - labelCut χ C hC G K) = 0) :=
  (labelPOAtEveryGap_holds χ hirr).2 (L87Inputs.liftPositions χ hirr) K z C hC G hex hz

end CutOrthogonality
