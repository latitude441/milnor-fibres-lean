/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step79.Main
public import Library.ParkingComplex.Step80.Opt77
public import Library.MilnorTools.EarDiagonalAvoids

@[expose] public section

/-!
# The Coxeter element of type A acts on a polygon

HAND PROOF. Let `W` have type `A_n`, `n > 0`, with the simple roots `α_i = e_i - e_(i+1)`, `i = 0,
…, n - 1`. A vector `v` has the coordinates `v_z - v_(z-1)` at `z = 0, …, n` (`coords_apply`), and
`s_i` exchanges the coordinates `i` and `i + 1` (`coords_reflection`). The Coxeter graph is a path,
so it is connected, and the two colours are the two parities of `i` (`path_irreducible`,
`colour_iff_parity`).

So a class product exchanges the coordinates `z` and `z + 1` for all `z` of one parity
(`colour_product_coordinates`). Number the coordinates on a circle: first the even numbers in
increasing order, then the odd numbers in decreasing order. In this numbering, modulo `n + 1`, each
class product is a reflection `x ↦ const - x`: a check of the cases of the parity and of the ends
(`halfStep_modEq`). So the product of both is a rotation by one step (`turn_modEq`), and `c^k`
rotates by `k` steps (`coxeter_power_coordinates`, `turn_iterate_modEq`).

So `c^(n+1) = 1`, since the representation is faithful, and no smaller positive power is `1`. This
gives `h = n + 1` (`typeA_order`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace DICTA

open F16

def vertex (u z : ℕ) : ℝ := if z = u then 1 else 0

/-- The oriented edge with endpoints numbered from zero. -/
def edge (u v : ℕ) : ℕ → ℝ := vertex u - vertex v

noncomputable def edgeCoordinates (n : ℕ) : (Fin n →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  Finsupp.linearCombination ℝ (fun i : Fin n => edge i (i.val + 1))

theorem coords_simple {n : ℕ} (i : Fin n) :
    edgeCoordinates n (simpleRoot i) = edge i (i.val + 1) := by
  simp [edgeCoordinates, simpleRoot]

theorem edge_swap (a u v z : ℕ) :
    edge u v (Equiv.swap a (a + 1) z) =
      edge (Equiv.swap a (a + 1) u) (Equiv.swap a (a + 1) v) z := by
  have hs (p : ℕ) : Equiv.swap a (a + 1) z = p ↔ z = Equiv.swap a (a + 1) p :=
    (Equiv.swap a (a + 1)).eq_symm_apply.symm
  simp only [edge, Pi.sub_apply, vertex, hs]

theorem coords_simple_reflection {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (i j : Fin n) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot j)) z =
      edge j (j.val + 1) (Equiv.swap i.val (i.val + 1) z) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_simpleRoot,
    map_sub, map_smul, coords_simple, coords_simple, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    edge_swap]
  by_cases he : i = j
  · subst j
    simp [CoxeterMatrix.A, edge]
    <;> ring
  · have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    by_cases hl : j.val + 1 = i.val
    · have hs₁ : Equiv.swap i.val (i.val + 1) j.val = j.val :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have hs₂ : Equiv.swap i.val (i.val + 1) (j.val + 1) = i.val + 1 := by
        rw [hl, Equiv.swap_apply_left]
      rw [hs₁, hs₂]
      simp [CoxeterMatrix.A, he, hl, edge, Real.cos_pi_div_three]
    · by_cases hr : i.val + 1 = j.val
      · have hs₁ : Equiv.swap i.val (i.val + 1) j.val = i.val := by
          rw [← hr, Equiv.swap_apply_right]
        have hs₂ : Equiv.swap i.val (i.val + 1) (j.val + 1) = j.val + 1 :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        rw [hs₂, hs₁]
        simp [CoxeterMatrix.A, he, hr, edge, Real.cos_pi_div_three]
      · have hs₁ : Equiv.swap i.val (i.val + 1) j.val = j.val :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        have hs₂ : Equiv.swap i.val (i.val + 1) (j.val + 1) = j.val + 1 :=
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
        simp [CoxeterMatrix.A, he, hl, hr, hs₁, hs₂, Real.cos_pi_div_two]

theorem coords_reflection {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (i : Fin n) (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v) z =
      edgeCoordinates n v (Equiv.swap i.val (i.val + 1) z) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    simp only [H, map_smul, Pi.smul_apply, coords_simple_reflection, coords_simple]

theorem adjacent_nodes {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) :
    (coxeterGraph (CoxeterMatrix.A n)).Adj i j := by
  have hij : i ≠ j := fun e => by have := congrArg Fin.val e; omega
  exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hij, Or.inl (by simp [CoxeterMatrix.A, hij, h])⟩

theorem path_irreducible {n : ℕ} (hn : 0 < n) : IsIrreducible (CoxeterMatrix.A n) := by
  let o : Fin n := ⟨0, hn⟩
  have reach : ∀ z : Fin n, (coxeterGraph (CoxeterMatrix.A n)).Reachable o z := by
    rintro ⟨z, hz⟩
    induction z with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ z ih =>
      have hz' : z < n := by omega
      exact (ih hz').trans (adjacent_nodes (i := ⟨z, hz'⟩) (j := ⟨z + 1, hz⟩) rfl).reachable
  letI : Nonempty (Fin n) := ⟨o⟩
  exact ⟨inferInstance, { preconnected := fun u v => (reach u).symm.trans (reach v) }⟩

def colourParity {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (b : Bool) : ℕ :=
  if χ.colour ⟨0, hn⟩ = b then 0 else 1

theorem colour_iff_parity {n : ℕ} {W : Type} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
    (b : Bool) (i : Fin n) : χ.colour i = b ↔ i.val % 2 = colourParity χ hn b := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => simp only [colourParity]; split <;> simp_all
  | succ m ih =>
    have hm' : m < n := by omega
    have hpre := ih hm'
    change χ.colour ⟨m, hm'⟩ = b ↔ m % 2 = _ at hpre
    have hdiff := Glue.colour_ne_of_adj χ
      (adjacent_nodes (i := ⟨m, hm'⟩) (j := ⟨m + 1, hm⟩) rfl)
    have hflip : χ.colour ⟨m + 1, hm⟩ = b ↔ χ.colour ⟨m, hm'⟩ ≠ b := by
      cases b <;> cases h₁ : χ.colour ⟨m, hm'⟩ <;> cases h₂ : χ.colour ⟨m + 1, hm⟩ <;> simp_all
    change χ.colour ⟨m + 1, hm⟩ = b ↔ (m + 1) % 2 = _
    rw [hflip, ne_eq, hpre]
    unfold colourParity
    split <;> omega

/-- The half-step on the coordinate vertices for the simple edges of parity p. -/
def halfStep (n p z : ℕ) : ℕ :=
  if z < n ∧ z % 2 = p then z + 1
  else if 0 < z ∧ z ≤ n ∧ (z - 1) % 2 = p then z - 1 else z

theorem noncommProd_fix_vertex {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (s : Finset (Fin n)) (comm) (z : ℕ)
    (fixes : ∀ i ∈ s, z ≠ i.val ∧ z ≠ i.val + 1) :
    ∀ v, edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs
      (s.noncommProd cs.simple comm) v) z = edgeCoordinates n v z := by
  apply s.noncommProd_induction cs.simple comm (fun w => ∀ v,
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs w v) z = edgeCoordinates n v z)
  · intro w u hw hu v
    rw [map_mul, Module.End.mul_apply, hw, hu]
  · simp
  · intro i hi v
    rw [coords_reflection, Equiv.swap_apply_of_ne_of_ne (fixes i hi).1 (fixes i hi).2]

theorem noncommProd_at_vertex {n : ℕ} {W : Type} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A n) W) (s : Finset (Fin n)) (comm)
    (i : Fin n) (hi : i ∈ s) (z : ℕ)
    (fixes : ∀ j ∈ s, j ≠ i → z ≠ j.val ∧ z ≠ j.val + 1) (v : Fin n →₀ ℝ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (s.noncommProd cs.simple comm) v) z =
      edgeCoordinates n v (Equiv.swap i.val (i.val + 1) z) := by
  rw [← Finset.noncommProd_erase_mul s hi cs.simple comm, map_mul, Module.End.mul_apply]
  exact (noncommProd_fix_vertex cs (s.erase i) _ z (fun j hj => fixes j
      (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) v)).trans (coords_reflection cs i v z)

theorem colour_product_coordinates {n : ℕ} {W : Type} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
    (b : Bool) (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v) z =
      edgeCoordinates n v (halfStep n (colourParity χ hn b) z) := by
  let s := Finset.univ.filter fun i => χ.colour i = b
  have mem (i : Fin n) : i ∈ s ↔ i.val % 2 = colourParity χ hn b := by
    simp [s, colour_iff_parity χ hn]
  unfold Bicolouring.prod halfStep
  split
  · rename_i h
    let i : Fin n := ⟨z, h.1⟩
    have hi := (mem i).2 h.2
    have hf (j : Fin n) (hj : j ∈ s) (hne : j ≠ i) : z ≠ j.val ∧ z ≠ j.val + 1 := by
      have hj' := (mem j).1 hj
      have hji : j.val ≠ z := fun e => hne (Fin.ext e)
      omega
    exact (noncommProd_at_vertex cs s _ i hi z hf v).trans (by simp [i])
  · rename_i h
    split
    · rename_i h'
      let i : Fin n := ⟨z - 1, by omega⟩
      have hi := (mem i).2 h'.2.2
      have hstep : i.val + 1 = z := by dsimp [i]; omega
      have hf (j : Fin n) (hj : j ∈ s) (hne : j ≠ i) : z ≠ j.val ∧ z ≠ j.val + 1 := by
        have hj' := (mem j).1 hj
        have hji : j.val ≠ z - 1 := fun e => hne (Fin.ext e)
        omega
      exact (noncommProd_at_vertex cs s _ i hi z hf v).trans (by
        conv_lhs => rw [← hstep, Equiv.swap_apply_right])
    · rename_i h'
      apply noncommProd_fix_vertex cs s _ z _ v
      intro j hj
      have := (mem j).1 hj
      have := j.isLt
      omega

/-- The cyclic numbering of the coordinate vertices, increasing along the even
    vertices and returning along the odd vertices. -/
def polygonIndex (n z : ℕ) : ℕ := if z % 2 = 0 then z / 2 else n - z / 2

theorem polygonIndex_le {n z : ℕ} (hz : z ≤ n) : polygonIndex n z ≤ n := by
  unfold polygonIndex
  split <;> omega

theorem polygonIndex_injective {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h : polygonIndex n a = polygonIndex n b) : a = b := by
  unfold polygonIndex at h
  split at h <;> split at h <;> omega

theorem halfStep_le {n p z : ℕ} (hz : z ≤ n) : halfStep n p z ≤ n := by
  unfold halfStep
  split_ifs <;> omega

theorem halfStep_modEq {n p z : ℕ} (hp : p ≤ 1) (hz : z ≤ n) :
    (↑(polygonIndex n (halfStep n p z)) : ℤ) + polygonIndex n z ≡
      (p : ℤ) - 1 [ZMOD (n : ℤ) + 1] := by
  have h : polygonIndex n (halfStep n p z) + polygonIndex n z + 1 = p ∨
      polygonIndex n (halfStep n p z) + polygonIndex n z + 1 = p + (n + 1) ∨
      polygonIndex n (halfStep n p z) + polygonIndex n z + 1 = p + 2 * (n + 1) := by
    unfold halfStep polygonIndex
    split_ifs <;> omega
  apply Int.modEq_iff_dvd.mpr
  rcases h with h | h | h
  · exact ⟨0, by push_cast at *; omega⟩
  · exact ⟨-1, by push_cast at *; omega⟩
  · exact ⟨-2, by push_cast at *; omega⟩

def coordTurn {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (z : ℕ) : ℕ :=
  halfStep n (colourParity χ hn false) (halfStep n (colourParity χ hn true) z)

def direction {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) : ℤ :=
  (colourParity χ hn true : ℤ) - colourParity χ hn false

theorem direction_sign {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) : direction χ hn = 1 ∨ direction χ hn = -1 := by
  cases h : χ.colour ⟨0, hn⟩ <;> simp [direction, colourParity, h]

theorem turn_modEq {n z : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (hz : z ≤ n) :
    (polygonIndex n (coordTurn χ hn z) : ℤ) ≡
      (polygonIndex n z : ℤ) - direction χ hn [ZMOD (n : ℤ) + 1] := by
  have hp (b : Bool) : colourParity χ hn b ≤ 1 := by unfold colourParity; split <;> decide
  have H := (halfStep_modEq (hp false) (halfStep_le (p := colourParity χ hn true) hz)).sub
    (halfStep_modEq (hp true) hz)
  apply Int.modEq_iff_dvd.mpr
  convert H.dvd using 1 <;> unfold coordTurn direction <;> ring

theorem turn_iterate_le {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (k : ℕ) {z : ℕ} (hz : z ≤ n) :
    (coordTurn χ hn)^[k] z ≤ n := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact halfStep_le (halfStep_le ih)

theorem turn_iterate_modEq {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) (k : ℕ) {z : ℕ} (hz : z ≤ n) :
    (polygonIndex n ((coordTurn χ hn)^[k] z) : ℤ) ≡
      (polygonIndex n z : ℤ) - k * direction χ hn [ZMOD (n : ℤ) + 1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (turn_modEq χ hn (turn_iterate_le χ hn k hz)).trans ?_
    convert ih.sub (Int.ModEq.refl (direction χ hn)) using 1 <;> push_cast <;> ring

theorem coxeter_power_coordinates {n : ℕ} {W : Type} [Group W]
    {cs : CoxeterSystem (CoxeterMatrix.A n) W} (χ : Bicolouring cs) (hn : 0 < n)
    (k : ℕ) (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)^k) v) z =
      edgeCoordinates n v ((coordTurn χ hn)^[k] z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply,
      colour_product_coordinates χ hn, colour_product_coordinates χ hn, Function.iterate_succ_apply]
    apply ih

theorem edgeCoordinates_prefix {n : ℕ} (v : Fin n →₀ ℝ) (i : Fin n) :
    ∑ z ∈ Finset.range (i.val + 1), edgeCoordinates n v z = v i := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [Finset.sum_add_distrib, hf, hg]
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    rw [H, map_smul, coords_simple]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, edge, Pi.sub_apply,
      Finset.sum_sub_distrib, vertex]
    simp only [Finset.sum_ite_eq', Finset.mem_range, Finsupp.smul_apply, smul_eq_mul,
      simpleRoot, Finsupp.single_apply]
    split_ifs <;> simp_all <;> omega

theorem edgeCoordinates_injective (n : ℕ) : Function.Injective (edgeCoordinates n) := by
  intro v w h
  ext i
  rw [← edgeCoordinates_prefix v i, ← edgeCoordinates_prefix w i, h]

theorem edge_pos_vertex {a b z : ℕ} (h : edge a b z = 1) : z = a := by
  simp only [edge, Pi.sub_apply, vertex] at h
  split_ifs at h <;> simp_all <;> norm_num at h

theorem typeA_order {n : ℕ} {W : Type} [Group W] {cs : CoxeterSystem (CoxeterMatrix.A n) W}
    (χ : Bicolouring cs) (hn : 0 < n) : χ.order = n + 1 := by
  let c := χ.prod true * χ.prod false
  have ht (z : ℕ) : (coordTurn χ hn)^[n + 1] z = z := by
    by_cases hz : z ≤ n
    · have H := turn_iterate_modEq χ hn (n + 1) hz
      have H' : (polygonIndex n ((coordTurn χ hn)^[n+1] z) : ℤ) ≡ polygonIndex n z
          [ZMOD (n : ℤ) + 1] := H.trans (Int.modEq_iff_dvd.2 ⟨direction χ hn, by push_cast; ring⟩)
      have l := polygonIndex_le (turn_iterate_le χ hn (n + 1) hz)
      have r := polygonIndex_le hz
      unfold Int.ModEq at H'
      rw [Int.emod_eq_of_lt (by positivity) (by omega),
        Int.emod_eq_of_lt (by positivity) (by omega)] at H'
      apply polygonIndex_injective (turn_iterate_le χ hn _ hz) hz
      exact_mod_cast H'
    · have H : coordTurn χ hn z = z := by
        have hz' : ¬ z < n := by omega
        simp [coordTurn, halfStep, hz, hz']
      exact Function.iterate_fixed H _
  have hpow : c ^ (n + 1) = 1 := by
    apply Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    apply edgeCoordinates_injective n
    ext z
    simpa [c, ht] using coxeter_power_coordinates χ hn (n + 1) v z
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow)
  let o : Fin n := ⟨0, hn⟩
  have h0 := coxeter_power_coordinates χ hn χ.order (simpleRoot o) 0
  change edgeCoordinates n (F16.CoxeterSystem.geometricRepresentation cs (c ^ orderOf c) (simpleRoot o)) 0 =
      edgeCoordinates n (simpleRoot o) ((coordTurn χ hn)^[χ.order] 0) at h0
  rw [pow_orderOf_eq_one, map_one, Module.End.one_apply, coords_simple] at h0
  have hz : (coordTurn χ hn)^[χ.order] 0 = 0 := by
    apply edge_pos_vertex (a := 0) (b := 1)
    exact h0.symm.trans (by norm_num [edge, vertex, o])
  have H := (turn_iterate_modEq χ hn χ.order (z := 0) (by omega)).dvd
  rw [hz] at H
  have hd : (↑(n + 1) : ℤ) ∣ (χ.order : ℤ) := by
    rcases direction_sign χ hn with hs | hs <;> simpa [hs] using H
  exact_mod_cast hd

end DICTA

namespace DICTA

open F16

theorem coords_apply {n : ℕ} (v : Fin n →₀ ℝ) (z : ℕ) :
    edgeCoordinates n v z =
      (if h : z < n then v ⟨z, h⟩ else 0) - (if h : 0 < z ∧ z ≤ n then v ⟨z - 1, by omega⟩ else 0) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, hf, hg, Finsupp.add_apply]
    split_ifs <;> ring
  | single j t =>
    have H : Finsupp.single j t = t • simpleRoot j := by simp [simpleRoot, Finsupp.smul_single]
    rw [H, map_smul, coords_simple]
    have hj := j.isLt
    simp only [Pi.smul_apply, smul_eq_mul, edge, Pi.sub_apply, vertex, Finsupp.smul_apply, simpleRoot,
      Finsupp.single_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp

end DICTA
