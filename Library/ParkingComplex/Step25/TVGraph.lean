/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step25.Glue
public import Library.ParkingComplex.Step25.Defs
public import Library.ParkingComplex.Step25.TV

@[expose] public section

/-!
# The labels of a crystallographic Coxeter graph

HAND PROOF. Let `W` be finite and irreducible with all labels in `{2, 3, 4, 6}`. An edge is heavy if
its label is not `3`; then the label is at least `4` and `B ≤ -√2/2` on it. The proof excludes each
configuration by a vector `v ≠ 0` with `B(v, v) ≤ 0`, which is impossible as `B` is positive
definite.

(1) A node with three neighbours and a heavy edge `x - y`, with `x` nearer to the node `j`: `v =
α_(n_1) + α_(n_2) + 2 ∑ α + √2 α_y`, with the sum over the shortest path from `j` to `x` and two
neighbours `n_1, n_2` off the path. So all edges have the label `3` if a node has three neighbours
(`branchHeavy_false`).

(2) Two different heavy edges `s - a` and `t - e`, with `s, t` a nearest pair of ends: `v = α_a + √2
∑ α + α_e` with the sum over the path from `s` to `t`. So there is at most one heavy edge
(`twoHeavy_false`).

(3) A heavy edge `u - v` with one more node at each end and a fifth node: `v` has the coefficients
`(1, 2, 3, 2√2, √2)` on a chain `z - x - u - v - y`, or the case of a branch, `α_(p_1) + α_(p_2) + 2
α_c + √2 α_h`. So the graph has four nodes.

(4) An edge `u - v` with the label `6` and a third node `z` next to `u`: `α_z + 2 α_u + √3 α_v`. As
the graph is connected, it has two nodes.

In (1) and (2) the shortest path has no other edges between its nodes, and the estimates use that
the graph is a forest.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F25

namespace TVGraph

section Numbers

/-- Internal: `cos (π / m) ≥ √2 / 2` for `m ≥ 4`. -/
theorem sqrt_two_div_two_le_cos {m : ℕ} (hm : 4 ≤ m) : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have h1 : Real.pi / (m : ℝ) ≤ Real.pi / 4 := div_le_div_of_nonneg_left hpi.le (by norm_num) hm'
  have h0 : 0 ≤ Real.pi / (m : ℝ) := div_nonneg hpi.le (by linarith)
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
  rwa [Real.cos_pi_div_four] at hc

end Numbers

section GramFacts

variable {B : Type*} {M : CoxeterMatrix B}

/-- Internal: under the crystallographic hypothesis an edge whose label is not `3` has label at least `4`. -/
theorem four_le_of_heavy (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6) {i j : B}
    (hij : (coxeterGraph M).Adj i j) (hnt : M i j ≠ 3) : 4 ≤ M i j := by
  obtain ⟨hne, hn2⟩ := Glue.coxeterGraph_adj_iff.mp hij
  rcases hcr i j hne with h | h | h | h <;> omega

/-- Internal: a label at least `4` gives `√2 · B(α_i, α_j) ≤ -1` (as `B(α_i, α_j) = -cos (π / M i j) ≤ -√2 / 2`). -/
theorem sqrt_two_mul_gram_le {i j : B} (hq : 4 ≤ M i j) :
    Real.sqrt 2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot]
  have hc := sqrt_two_div_two_le_cos hq
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg 2)
  linarith

/-- Internal: the label `6` gives `√3 · B(α_i, α_j) = -3/2` (as `cos (π / 6) = √3 / 2`). -/
theorem sqrt_three_mul_gram {i j : B} (hsix : M i j = 6) :
    Real.sqrt 3 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -3 / 2 := by
  rw [Glue.geometricForm_simpleRoot_simpleRoot, hsix]
  push_cast
  rw [Real.cos_pi_div_six]
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  linarith

/-- Internal: `B(X₁ + X₂ + X₃, X₁ + X₂ + X₃)` through the six pairings. -/
theorem form_add3 (X1 X2 X3 : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (X1 + X2 + X3) (X1 + X2 + X3) =
      CoxeterMatrix.geometricForm M X1 X1 + CoxeterMatrix.geometricForm M X2 X2 +
        CoxeterMatrix.geometricForm M X3 X3 +
        2 * (CoxeterMatrix.geometricForm M X1 X2 + CoxeterMatrix.geometricForm M X1 X3 +
          CoxeterMatrix.geometricForm M X2 X3) := by
  simp only [map_add, LinearMap.add_apply]
  rw [Glue.geometricForm_comm X2 X1, Glue.geometricForm_comm X3 X1, Glue.geometricForm_comm X3 X2]
  ring

/-- Internal: `B(X₁ + .. + X₄, X₁ + .. + X₄)` through the ten pairings. -/
theorem form_add4 (X1 X2 X3 X4 : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (X1 + X2 + X3 + X4) (X1 + X2 + X3 + X4) =
      CoxeterMatrix.geometricForm M X1 X1 + CoxeterMatrix.geometricForm M X2 X2 +
        CoxeterMatrix.geometricForm M X3 X3 + CoxeterMatrix.geometricForm M X4 X4 +
        2 * (CoxeterMatrix.geometricForm M X1 X2 + CoxeterMatrix.geometricForm M X1 X3 +
          CoxeterMatrix.geometricForm M X1 X4 + CoxeterMatrix.geometricForm M X2 X3 +
          CoxeterMatrix.geometricForm M X2 X4 + CoxeterMatrix.geometricForm M X3 X4) := by
  simp only [map_add, LinearMap.add_apply]
  rw [Glue.geometricForm_comm X2 X1, Glue.geometricForm_comm X3 X1, Glue.geometricForm_comm X4 X1,
    Glue.geometricForm_comm X3 X2, Glue.geometricForm_comm X4 X2, Glue.geometricForm_comm X4 X3]
  ring

/-- Internal: `B(X₁ + .. + X₅, X₁ + .. + X₅)` through the fifteen pairings. -/
theorem form_add5 (X1 X2 X3 X4 X5 : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (X1 + X2 + X3 + X4 + X5) (X1 + X2 + X3 + X4 + X5) =
      CoxeterMatrix.geometricForm M X1 X1 + CoxeterMatrix.geometricForm M X2 X2 +
        CoxeterMatrix.geometricForm M X3 X3 + CoxeterMatrix.geometricForm M X4 X4 +
        CoxeterMatrix.geometricForm M X5 X5 +
        2 * (CoxeterMatrix.geometricForm M X1 X2 + CoxeterMatrix.geometricForm M X1 X3 +
          CoxeterMatrix.geometricForm M X1 X4 + CoxeterMatrix.geometricForm M X1 X5 +
          CoxeterMatrix.geometricForm M X2 X3 + CoxeterMatrix.geometricForm M X2 X4 +
          CoxeterMatrix.geometricForm M X2 X5 + CoxeterMatrix.geometricForm M X3 X4 +
          CoxeterMatrix.geometricForm M X3 X5 + CoxeterMatrix.geometricForm M X4 X5) := by
  simp only [map_add, LinearMap.add_apply]
  rw [Glue.geometricForm_comm X2 X1, Glue.geometricForm_comm X3 X1, Glue.geometricForm_comm X4 X1,
    Glue.geometricForm_comm X5 X1, Glue.geometricForm_comm X3 X2, Glue.geometricForm_comm X4 X2,
    Glue.geometricForm_comm X5 X2, Glue.geometricForm_comm X4 X3, Glue.geometricForm_comm X5 X3,
    Glue.geometricForm_comm X5 X4]
  ring

/-- Internal: for `a ∉ S`, `z ∈ S` and `κ ≥ 0`: `B(α_a, Σ_(x ∈ S) κ α_x) ≤ κ B(α_a, α_z)` (the other terms are
`≤ 0`). -/
theorem path_off_le (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset B) {a z : B} (ha : a ∉ S) (hz : z ∈ S) :
    CoxeterMatrix.geometricForm M (simpleRoot a) (∑ x ∈ S, κ • simpleRoot x) ≤
      κ * CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot z) := by
  rw [TV.form_sum_right (M := M) (simpleRoot a) S (fun _ => κ)]
  calc ∑ x ∈ S, κ * CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot x)
      ≤ ∑ x ∈ ({z} : Finset B), κ * CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot x) :=
        Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr hz) fun x hx _ =>
          mul_nonpos_of_nonneg_of_nonpos hκ
            (Glue.geometricForm_simpleRoot_nonpos fun h => ha (by rw [h]; exact hx))
    _ = κ * CoxeterMatrix.geometricForm M (simpleRoot a) (simpleRoot z) := Finset.sum_singleton _ _

/-- Internal: the coordinate of `Σ_(x ∈ S) κ α_x` at `a ∉ S` is `0`. -/
theorem sum_apply_of_notMem (κ : ℝ) (S : Finset B) {a : B} (ha : a ∉ S) :
    (∑ x ∈ S, κ • simpleRoot x) a = 0 := by
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finsupp.smul_apply, Glue.simpleRoot_apply_of_ne (fun h => ha (by rw [h]; exact hx)), smul_zero]

/-- Internal (the path vector): for a path `p` of the Coxeter graph and `κ ≥ 0`, the vector
`U = Σ_(x on p) κ α_x` has `B(U, U) ≤ κ²` (each vertex gives `κ²`, each edge at most `-κ²`).  Induction on `p`. -/
theorem path_self_le [DecidableEq B] (κ : ℝ) (hκ : 0 ≤ κ) {s t : B} (p : (coxeterGraph M).Walk s t)
    (hp : p.IsPath) :
    CoxeterMatrix.geometricForm M (∑ x ∈ p.support.toFinset, κ • simpleRoot x)
      (∑ x ∈ p.support.toFinset, κ • simpleRoot x) ≤ κ ^ 2 := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil]
    rw [Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero, TV.form_smul_smul,
      Glue.geometricForm_simpleRoot_self]
    exact le_of_eq (by ring)
  | @cons a w b h q ih =>
    have hp' := (SimpleGraph.Walk.cons_isPath_iff h q).mp hp
    have hnot : a ∉ q.support.toFinset := fun ha => hp'.2 (List.mem_toFinset.mp ha)
    have hw : w ∈ q.support.toFinset := List.mem_toFinset.mpr q.start_mem_support
    have hUU := ih hp'.1
    have hoff := path_off_le (M := M) κ hκ q.support.toFinset hnot hw
    have hedge := TV.edge_le h
    have hmul : κ * CoxeterMatrix.geometricForm M (simpleRoot a) (∑ x ∈ q.support.toFinset, κ • simpleRoot x) ≤
        κ * (κ * (-1 / 2)) :=
      mul_le_mul_of_nonneg_left (le_trans hoff (mul_le_mul_of_nonneg_left hedge hκ)) hκ
    rw [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.sum_insert hnot]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Glue.geometricForm_comm (∑ x ∈ q.support.toFinset, κ • simpleRoot x) (simpleRoot a),
      Glue.geometricForm_simpleRoot_self]
    linarith

end GramFacts

section Dist

variable {V : Type*} {G : SimpleGraph V}

/-- Internal: splitting a walk at a vertex of its support adds the lengths. -/
theorem len_split [DecidableEq V] {s t z : V} (p : G.Walk s t) (hz : z ∈ p.support) :
    (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
  have h := congrArg SimpleGraph.Walk.length (p.take_spec hz)
  rwa [SimpleGraph.Walk.length_append] at h

/-- Internal: on a geodesic from `s` to `t`, every vertex `z` has `d(s, z) ≤ d(s, t)`. -/
theorem dist_start_le [DecidableEq V] {s t z : V} (p : G.Walk s t) (hp : p.length = G.dist s t)
    (hz : z ∈ p.support) : G.dist s z ≤ G.dist s t := by
  have h1 := len_split p hz
  have h2 : G.dist s z ≤ (p.takeUntil z hz).length := SimpleGraph.dist_le _
  omega

/-- Internal: on a geodesic from `s` to `t`, a vertex `z ≠ t` has `d(s, z) < d(s, t)`. -/
theorem dist_start_lt [DecidableEq V] {s t z : V} (p : G.Walk s t) (hp : p.length = G.dist s t)
    (hz : z ∈ p.support) (hzt : z ≠ t) : G.dist s z < G.dist s t := by
  have h1 := len_split p hz
  have h2 : G.dist s z ≤ (p.takeUntil z hz).length := SimpleGraph.dist_le _
  have hd0 : (p.dropUntil z hz).length ≠ 0 := fun h0 => hzt (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  omega

/-- Internal: on a geodesic from `s` to `t`, a vertex `z ≠ s` has `d(z, t) < d(s, t)`. -/
theorem dist_end_lt [DecidableEq V] {s t z : V} (p : G.Walk s t) (hp : p.length = G.dist s t)
    (hz : z ∈ p.support) (hzs : z ≠ s) : G.dist z t < G.dist s t := by
  have h1 := len_split p hz
  have h2 : G.dist z t ≤ (p.dropUntil z hz).length := SimpleGraph.dist_le _
  have hd0 : (p.takeUntil z hz).length ≠ 0 := fun h0 =>
    hzs (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
  omega

/-- Internal: in a connected graph, a finite set `S` that contains `a` and misses `w` has an edge leaving it. -/
theorem exists_edge_out (hconn : G.Connected) (S : Finset V) {a w : V} (ha : a ∈ S) (hw : w ∉ S) :
    ∃ c z, c ∈ S ∧ z ∉ S ∧ G.Adj c z := by
  obtain ⟨p⟩ := hconn.preconnected a w
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) (Finset.mem_coe.mpr ha)
    (fun h => hw (Finset.mem_coe.mp h))
  exact ⟨d.toProd.1, d.toProd.2, Finset.mem_coe.mp hd1, fun h => hd2 (Finset.mem_coe.mpr h), d.adj⟩

end Dist

section TestVectors

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem false_of_form_nonpos [Finite W] (cs : CoxeterSystem M W) {X : B →₀ ℝ} {b : B} (hb : X b ≠ 0)
    (hv : CoxeterMatrix.geometricForm M X X ≤ 0) : False := by
  have h0 : X ≠ 0 := fun h => hb (by rw [h, Finsupp.zero_apply])
  exact absurd (Glue.geometricForm_pos cs X h0) (not_lt.mpr hv)

/-- Internal: the Coxeter graph of a finite `W` has no triangle (test vector `α_x + α_u + α_v`). -/
theorem triangle_false [Finite W] (cs : CoxeterSystem M W) {x u v : B} (hxu : (coxeterGraph M).Adj x u)
    (huv : (coxeterGraph M).Adj u v) (hxv : (coxeterGraph M).Adj x v) : False := by
  have hsum := form_add3 (M := M) ((1 : ℝ) • simpleRoot x) ((1 : ℝ) • simpleRoot u) ((1 : ℝ) • simpleRoot v)
  simp only [TV.form_smul_smul, Glue.geometricForm_simpleRoot_self] at hsum
  have f12 := TV.edge_le hxu
  have f13 := TV.edge_le hxv
  have f23 := TV.edge_le huv
  apply false_of_form_nonpos cs (b := x)
    (X := (1 : ℝ) • simpleRoot x + (1 : ℝ) • simpleRoot u + (1 : ℝ) • simpleRoot v)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hxu.ne, Glue.simpleRoot_apply_of_ne hxv.ne]
    norm_num
  · rw [hsum]
    linarith

/-- Internal: the label `6` on the edge `u - v` and a neighbour `z ≠ v` of `u` contradict finiteness (test vector
`α_z + 2 α_u + √3 α_v`: `B ≤ 8 + 2 (2 · (-1/2) + 0 - 3) = 0`). -/
theorem six_false [Finite W] (cs : CoxeterSystem M W) {z u v : B} (hzu : (coxeterGraph M).Adj z u)
    (hzv : z ≠ v) (hsix : M u v = 6) : False := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsum := form_add3 (M := M) ((1 : ℝ) • simpleRoot z) ((2 : ℝ) • simpleRoot u)
    (Real.sqrt 3 • simpleRoot v)
  simp only [TV.form_smul_smul, Glue.geometricForm_simpleRoot_self] at hsum
  have f12 := TV.edge_le hzu
  have f13 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) hzv)
  have f23 := sqrt_three_mul_gram (M := M) hsix
  apply false_of_form_nonpos cs (b := z)
    (X := (1 : ℝ) • simpleRoot z + (2 : ℝ) • simpleRoot u + Real.sqrt 3 • simpleRoot v)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hzu.ne, Glue.simpleRoot_apply_of_ne hzv]
    norm_num
  · rw [hsum]
    linarith

/-- Internal: a node `c` with two neighbours `p₁ ≠ p₂` and a third neighbour `h` along an edge with label at least
`4` contradicts finiteness (test vector `α_p₁ + α_p₂ + 2 α_c + √2 α_h`: `B ≤ 8 + 2 (-1 - 1 - 2) = 0`). -/
theorem heavyBranch_false [Finite W] (cs : CoxeterSystem M W) {p1 p2 c h : B}
    (h1 : (coxeterGraph M).Adj p1 c) (h2 : (coxeterGraph M).Adj p2 c) (hq : 4 ≤ M c h)
    (h12 : p1 ≠ p2) (h1h : p1 ≠ h) (h2h : p2 ≠ h) : False := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum := form_add4 (M := M) ((1 : ℝ) • simpleRoot p1) ((1 : ℝ) • simpleRoot p2)
    ((2 : ℝ) • simpleRoot c) (Real.sqrt 2 • simpleRoot h)
  simp only [TV.form_smul_smul, Glue.geometricForm_simpleRoot_self] at hsum
  have f12 := Glue.geometricForm_simpleRoot_nonpos (M := M) h12
  have f13 := TV.edge_le h1
  have f14 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) h1h)
  have f23 := TV.edge_le h2
  have f24 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) h2h)
  have f34 := sqrt_two_mul_gram_le (M := M) hq
  apply false_of_form_nonpos cs (b := p1)
    (X := (1 : ℝ) • simpleRoot p1 + (1 : ℝ) • simpleRoot p2 + (2 : ℝ) • simpleRoot c +
      Real.sqrt 2 • simpleRoot h)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne h12, Glue.simpleRoot_apply_of_ne h1.ne, Glue.simpleRoot_apply_of_ne h1h]
    norm_num
  · rw [hsum]
    linarith

/-- Internal: a chain `z - x - u - v - y` of five distinct nodes whose middle edge `u - v` has label at least `4`
contradicts finiteness (test vector with coefficients `(1, 2, 3, 2√2, √2)`: `B ≤ 24 - 24 = 0`). -/
theorem heavyChain_false [Finite W] (cs : CoxeterSystem M W) {z x u v y : B}
    (hzx : (coxeterGraph M).Adj z x) (hxu : (coxeterGraph M).Adj x u) (hq : 4 ≤ M u v)
    (hvy : (coxeterGraph M).Adj v y)
    (hzu : z ≠ u) (hzv : z ≠ v) (hzy : z ≠ y) (hxv : x ≠ v) (hxy : x ≠ y) (huy : u ≠ y) : False := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsum := form_add5 (M := M) ((1 : ℝ) • simpleRoot z) ((2 : ℝ) • simpleRoot x)
    ((3 : ℝ) • simpleRoot u) ((2 * Real.sqrt 2) • simpleRoot v) (Real.sqrt 2 • simpleRoot y)
  simp only [TV.form_smul_smul, Glue.geometricForm_simpleRoot_self] at hsum
  have f12 := TV.edge_le hzx
  have f13 := Glue.geometricForm_simpleRoot_nonpos (M := M) hzu
  have f14 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) hzv)
  have f15 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) hzy)
  have f23 := TV.edge_le hxu
  have f24 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) hxv)
  have f25 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) hxy)
  have f34 := sqrt_two_mul_gram_le (M := M) hq
  have f35 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) huy)
  have f45 := TV.edge_le hvy
  have f45' : Real.sqrt 2 * Real.sqrt 2 * CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot y) =
      2 * CoxeterMatrix.geometricForm M (simpleRoot v) (simpleRoot y) := by rw [hs]
  apply false_of_form_nonpos cs (b := z)
    (X := (1 : ℝ) • simpleRoot z + (2 : ℝ) • simpleRoot x + (3 : ℝ) • simpleRoot u +
      (2 * Real.sqrt 2) • simpleRoot v + Real.sqrt 2 • simpleRoot y)
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hzx.ne, Glue.simpleRoot_apply_of_ne hzu, Glue.simpleRoot_apply_of_ne hzv,
      Glue.simpleRoot_apply_of_ne hzy]
    norm_num
  · rw [hsum]
    linarith

theorem dist_ne_of_adj [Finite W] (cs : CoxeterSystem M W) (hconn : (coxeterGraph M).Connected)
    (hF : Defs.ForestFacts (coxeterGraph M)) {j u v : B} (huv : (coxeterGraph M).Adj u v) :
    (coxeterGraph M).dist j u ≠ (coxeterGraph M).dist j v := by
  obtain ⟨c, hc⟩ := Glue.exists_bipartition cs
  have hproper : ∀ a b : B, (coxeterGraph M).Adj a b → c a ≠ c b := fun a b hab hcab =>
    (Glue.coxeterGraph_adj_iff.mp hab).2 (hc a b hab.ne hcab)
  obtain ⟨_, hF2, _, _⟩ := hF
  have hu := hF2 c hproper j u (hconn.preconnected j u)
  have hv := hF2 c hproper j v (hconn.preconnected j v)
  intro heq
  rw [heq] at hu
  have key : (c u = c j) ↔ (c v = c j) := hu.trans hv.symm
  have hne := hproper u v huv
  revert key hne
  generalize c u = a1
  generalize c v = a2
  generalize c j = a3
  cases a1 <;> cases a2 <;> cases a3 <;> decide

/-- Internal (clause (a)): a node `j` of degree `3` and an edge `x - y` whose label is not `3`, with `x` nearer to
`j`, contradict finiteness: the test vector `α_n₁ + α_n₂ + 2 Σ_(geodesic j .. x) α + √2 α_y` (two neighbours
`n₁, n₂` of `j` off the geodesic and different from `y`) has `B ≤ 1 + 1 + 4 + 2 + 2 (0 - 1 - 1 - 2) = 0`. -/
theorem branchHeavy_false [Finite W] (cs : CoxeterSystem M W)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6)
    (hconn : (coxeterGraph M).Connected) (hF : Defs.ForestFacts (coxeterGraph M))
    {j x y : B} {N : Finset B} (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) (hcard : N.card = 3)
    (hxy : (coxeterGraph M).Adj x y) (hnt : M x y ≠ 3)
    (hlt : (coxeterGraph M).dist j x < (coxeterGraph M).dist j y) : False := by
  classical
  obtain ⟨_, _, hF3, _⟩ := hF
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist j x
  have hpath := p.isPath_of_length_eq_dist hp
  have hjS : j ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hxS : x ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hyS : y ∉ p.support.toFinset := by
    intro hyS
    have := dist_start_lt p hp (List.mem_toFinset.mp hyS) hxy.ne.symm
    omega
  have huniq : ∀ n ∈ N, ∀ n' ∈ N, (n ∈ p.support.toFinset ∨ n = y) →
      (n' ∈ p.support.toFinset ∨ n' = y) → n = n' := by
    by_cases hxj : x = j
    · have hS : ∀ n ∈ N, n ∉ p.support.toFinset := by
        intro n hn hnS
        have hle := dist_start_le p hp (List.mem_toFinset.mp hnS)
        rw [hxj, SimpleGraph.dist_self] at hle
        exact ((hN n).mp hn).ne (((hconn.preconnected j n).dist_eq_zero_iff).mp (by omega))
      intro n hn n' hn' hb hb'
      rcases hb with hb | hb
      · exact absurd hb (hS n hn)
      rcases hb' with hb' | hb'
      · exact absurd hb' (hS n' hn')
      rw [hb, hb']
    · have hyN : ∀ n ∈ N, n ≠ y := by
        intro n hn hny
        have hadj : (coxeterGraph M).Adj j y := by
          rw [← hny]
          exact (hN n).mp hn
        have h1 : (coxeterGraph M).dist j y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        exact hxj (((hconn.preconnected j x).dist_eq_zero_iff).mp (by omega)).symm
      have hclose : ∀ n ∈ N, n ∈ p.support.toFinset →
          (coxeterGraph M).dist x n + 1 = (coxeterGraph M).dist x j := by
        intro n hn hnS
        have hadj : (coxeterGraph M).Adj j n := (hN n).mp hn
        have hlt' := dist_end_lt p hp (List.mem_toFinset.mp hnS) hadj.ne.symm
        have htri : (coxeterGraph M).dist j x ≤ (coxeterGraph M).dist j n + (coxeterGraph M).dist n x :=
          hconn.dist_triangle
        have h1 : (coxeterGraph M).dist j n = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
        have e1 : (coxeterGraph M).dist x n = (coxeterGraph M).dist n x := SimpleGraph.dist_comm
        have e2 : (coxeterGraph M).dist x j = (coxeterGraph M).dist j x := SimpleGraph.dist_comm
        omega
      intro n hn n' hn' hb hb'
      rcases hb with hb | hb
      · rcases hb' with hb' | hb'
        · exact hF3 x j n n' (hconn.preconnected x j) ((hN n).mp hn).symm ((hN n').mp hn').symm
            (hclose n hn hb) (hclose n' hn' hb')
        · exact absurd hb' (hyN n' hn')
      · exact absurd hb (hyN n hn)
  obtain ⟨a1, a2, a3, h12, h13, h23, hN3⟩ := Finset.card_eq_three.mp hcard
  have m1 : a1 ∈ N := by rw [hN3]; simp
  have m2 : a2 ∈ N := by rw [hN3]; simp
  have m3 : a3 ∈ N := by rw [hN3]; simp
  obtain ⟨n1, n2, hn1, hn2, hn12, ga, gb⟩ : ∃ n1 n2, n1 ∈ N ∧ n2 ∈ N ∧ n1 ≠ n2 ∧
      ¬(n1 ∈ p.support.toFinset ∨ n1 = y) ∧ ¬(n2 ∈ p.support.toFinset ∨ n2 = y) := by
    by_cases b1 : a1 ∈ p.support.toFinset ∨ a1 = y
    · exact ⟨a2, a3, m2, m3, h23, fun b2 => h12 (huniq a1 m1 a2 m2 b1 b2),
        fun b3 => h13 (huniq a1 m1 a3 m3 b1 b3)⟩
    · by_cases b2 : a2 ∈ p.support.toFinset ∨ a2 = y
      · exact ⟨a1, a3, m1, m3, h13, b1, fun b3 => h23 (huniq a2 m2 a3 m3 b2 b3)⟩
      · exact ⟨a1, a2, m1, m2, h12, b1, b2⟩
  rw [not_or] at ga gb
  have gaS : n1 ∉ p.support.toFinset := ga.1
  have gbS : n2 ∉ p.support.toFinset := gb.1
  have gay : n1 ≠ y := ga.2
  have gby : n2 ≠ y := gb.2
  have hn1j : (coxeterGraph M).Adj n1 j := ((hN n1).mp hn1).symm
  have hn2j : (coxeterGraph M).Adj n2 j := ((hN n2).mp hn2).symm
  have hqyx : 4 ≤ M y x := by
    have := four_le_of_heavy hcr hxy hnt
    rwa [M.symmetric] at this
  obtain ⟨U, hU⟩ : ∃ U : B →₀ ℝ, U = ∑ z ∈ p.support.toFinset, (2 : ℝ) • simpleRoot z := ⟨_, rfl⟩
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hUU : CoxeterMatrix.geometricForm M U U ≤ 4 := by
    have h := path_self_le (M := M) 2 (by norm_num) p hpath
    rw [← hU] at h
    linarith
  have h1U : CoxeterMatrix.geometricForm M (simpleRoot n1) U ≤ -1 := by
    have h := path_off_le (M := M) 2 (by norm_num) p.support.toFinset gaS hjS
    rw [← hU] at h
    linarith [TV.edge_le hn1j]
  have h2U : CoxeterMatrix.geometricForm M (simpleRoot n2) U ≤ -1 := by
    have h := path_off_le (M := M) 2 (by norm_num) p.support.toFinset gbS hjS
    rw [← hU] at h
    linarith [TV.edge_le hn2j]
  have hyU : Real.sqrt 2 * CoxeterMatrix.geometricForm M (simpleRoot y) U ≤ -2 := by
    have h := path_off_le (M := M) 2 (by norm_num) p.support.toFinset hyS hxS
    rw [← hU] at h
    have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
    linarith [sqrt_two_mul_gram_le (M := M) hqyx]
  have f12 := Glue.geometricForm_simpleRoot_nonpos (M := M) hn12
  have f14 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) gay)
  have f24 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2)
    (Glue.geometricForm_simpleRoot_nonpos (M := M) gby)
  have hsum := form_add4 (M := M) ((1 : ℝ) • simpleRoot n1) ((1 : ℝ) • simpleRoot n2) U
    (Real.sqrt 2 • simpleRoot y)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at hsum
  rw [Glue.geometricForm_comm U (simpleRoot y)] at hsum
  apply false_of_form_nonpos cs (b := n1)
    (X := (1 : ℝ) • simpleRoot n1 + (1 : ℝ) • simpleRoot n2 + U + Real.sqrt 2 • simpleRoot y)
  · rw [hU]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hn12, Glue.simpleRoot_apply_of_ne gay,
      sum_apply_of_notMem (2 : ℝ) p.support.toFinset gaS]
    norm_num
  · rw [hsum]
    linarith

/-- Internal (clause (b)): two edges `s - a`, `t - e` whose labels are not `3`, where `(s, t)` is a nearest pair of
their ends and the edges differ: the test vector `α_a + √2 Σ_(geodesic s .. t) α + α_e` has
`B ≤ 1 + 2 + 1 + 2 (-1 + 0 - 1) = 0`. -/
theorem twoHeavy_false [Finite W] (cs : CoxeterSystem M W)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6)
    (hconn : (coxeterGraph M).Connected) {s a t e : B}
    (hsa : (coxeterGraph M).Adj s a) (hte : (coxeterGraph M).Adj t e) (hntsa : M s a ≠ 3)
    (hntte : M t e ≠ 3)
    (m1 : (coxeterGraph M).dist s t ≤ (coxeterGraph M).dist a t)
    (m2 : (coxeterGraph M).dist s t ≤ (coxeterGraph M).dist s e)
    (m3 : (coxeterGraph M).dist s t ≤ (coxeterGraph M).dist a e)
    (hne : ¬ (s = t ∧ a = e)) : False := by
  classical
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s t
  have hpath := p.isPath_of_length_eq_dist hp
  have hsS : s ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have htS : t ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have haS : a ∉ p.support.toFinset := by
    intro haS
    have := dist_end_lt p hp (List.mem_toFinset.mp haS) hsa.ne.symm
    omega
  have heS : e ∉ p.support.toFinset := by
    intro heS
    have := dist_start_lt p hp (List.mem_toFinset.mp heS) hte.ne.symm
    omega
  have hae : a ≠ e := by
    intro hae
    rw [hae, SimpleGraph.dist_self] at m3
    exact hne ⟨((hconn.preconnected s t).dist_eq_zero_iff).mp (by omega), hae⟩
  have hqas : 4 ≤ M a s := by
    have := four_le_of_heavy hcr hsa hntsa
    rwa [M.symmetric] at this
  have hqet : 4 ≤ M e t := by
    have := four_le_of_heavy hcr hte hntte
    rwa [M.symmetric] at this
  obtain ⟨U, hU⟩ : ∃ U : B →₀ ℝ, U = ∑ x ∈ p.support.toFinset, Real.sqrt 2 • simpleRoot x := ⟨_, rfl⟩
  have hUU : CoxeterMatrix.geometricForm M U U ≤ 2 := by
    have h := path_self_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p hpath
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← hU] at h
    exact h
  have haU : CoxeterMatrix.geometricForm M (simpleRoot a) U ≤ -1 := by
    have h := path_off_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p.support.toFinset haS hsS
    rw [← hU] at h
    linarith [sqrt_two_mul_gram_le (M := M) hqas]
  have heU : CoxeterMatrix.geometricForm M (simpleRoot e) U ≤ -1 := by
    have h := path_off_le (M := M) (Real.sqrt 2) (Real.sqrt_nonneg 2) p.support.toFinset heS htS
    rw [← hU] at h
    linarith [sqrt_two_mul_gram_le (M := M) hqet]
  have hae' := Glue.geometricForm_simpleRoot_nonpos (M := M) hae
  have hsum := form_add3 (M := M) ((1 : ℝ) • simpleRoot a) U ((1 : ℝ) • simpleRoot e)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_simpleRoot_self] at hsum
  rw [Glue.geometricForm_comm U (simpleRoot e)] at hsum
  apply false_of_form_nonpos cs (b := a) (X := (1 : ℝ) • simpleRoot a + U + (1 : ℝ) • simpleRoot e)
  · rw [hU]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Glue.simpleRoot_apply_self,
      Glue.simpleRoot_apply_of_ne hae, sum_apply_of_notMem (Real.sqrt 2) p.support.toFinset haS]
    norm_num
  · rw [hsum]
    linarith

end TestVectors

section Exports

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

theorem tvGraph [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (hcr : ∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3 ∨ M i j = 4 ∨ M i j = 6)
    (hF : Defs.ForestFacts (coxeterGraph M)) :
    (∀ (j : B) (N : Finset B), (∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) → N.card = 3 →
        ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) ∧
      (∀ u v u' v', (coxeterGraph M).Adj u v → (coxeterGraph M).Adj u' v' → M u v ≠ 3 → M u' v' ≠ 3 →
        (u = u' ∧ v = v') ∨ (u = v' ∧ v = u')) ∧
      (∀ u v x y, (coxeterGraph M).Adj u v → M u v ≠ 3 → (coxeterGraph M).Adj u x → x ≠ v →
        (coxeterGraph M).Adj v y → y ≠ u → Fintype.card B = 4) ∧
      (∀ u v, u ≠ v → M u v = 6 → Fintype.card B = 2) := by
  classical
  obtain ⟨_, hconn⟩ := hirr
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro j N hN hcard u v huv
    by_contra hnt
    have hne := dist_ne_of_adj cs hconn hF (j := j) huv
    by_cases hlt : (coxeterGraph M).dist j u < (coxeterGraph M).dist j v
    · exact branchHeavy_false cs hcr hconn hF hN hcard huv hnt hlt
    · exact branchHeavy_false cs hcr hconn hF hN hcard huv.symm (by rwa [M.symmetric]) (by omega)
  ·
    intro u v u' v' huv hu'v' hnt hnt'
    by_contra hne
    have hntvu : M v u ≠ 3 := by rwa [M.symmetric]
    have hntv'u' : M v' u' ≠ 3 := by rwa [M.symmetric]
    by_cases c1 : (coxeterGraph M).dist u u' ≤ (coxeterGraph M).dist v u' ∧
        (coxeterGraph M).dist u u' ≤ (coxeterGraph M).dist u v' ∧
        (coxeterGraph M).dist u u' ≤ (coxeterGraph M).dist v v'
    · exact twoHeavy_false cs hcr hconn huv hu'v' hnt hnt' c1.1 c1.2.1 c1.2.2 fun h => hne (Or.inl h)
    by_cases c2 : (coxeterGraph M).dist v u' ≤ (coxeterGraph M).dist u u' ∧
        (coxeterGraph M).dist v u' ≤ (coxeterGraph M).dist v v' ∧
        (coxeterGraph M).dist v u' ≤ (coxeterGraph M).dist u v'
    · exact twoHeavy_false cs hcr hconn huv.symm hu'v' hntvu hnt' c2.1 c2.2.1 c2.2.2
        fun h => hne (Or.inr ⟨h.2, h.1⟩)
    by_cases c3 : (coxeterGraph M).dist u v' ≤ (coxeterGraph M).dist v v' ∧
        (coxeterGraph M).dist u v' ≤ (coxeterGraph M).dist u u' ∧
        (coxeterGraph M).dist u v' ≤ (coxeterGraph M).dist v u'
    · exact twoHeavy_false cs hcr hconn huv hu'v'.symm hnt hntv'u' c3.1 c3.2.1 c3.2.2
        fun h => hne (Or.inr h)
    have c4 : (coxeterGraph M).dist v v' ≤ (coxeterGraph M).dist u v' ∧
        (coxeterGraph M).dist v v' ≤ (coxeterGraph M).dist v u' ∧
        (coxeterGraph M).dist v v' ≤ (coxeterGraph M).dist u u' := by
      simp only [not_and_or, not_le] at c1 c2 c3
      refine ⟨?_, ?_, ?_⟩ <;> omega
    exact twoHeavy_false cs hcr hconn huv.symm hu'v'.symm hntvu hntv'u' c4.1 c4.2.1 c4.2.2
      fun h => hne (Or.inl ⟨h.2, h.1⟩)
  ·
    intro u v x y huv hnt hux hxv hvy hyu
    have hq : 4 ≤ M u v := four_le_of_heavy hcr huv hnt
    have hq' : 4 ≤ M v u := by rwa [M.symmetric]
    have hxy : x ≠ y := by
      rintro rfl
      exact triangle_false cs hux.symm huv hvy.symm
    have hall : ∀ w, w ∈ ({x, u, v, y} : Finset B) := by
      intro w
      by_contra hw
      obtain ⟨c, z, hc, hz, hcz⟩ := exists_edge_out hconn ({x, u, v, y} : Finset B) (a := x) (by simp) hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hz
      obtain ⟨hzx, hzu, hzv, hzy⟩ := hz
      rcases hc with rfl | rfl | rfl | rfl
      · exact heavyChain_false cs hcz.symm hux.symm hq hvy hzu hzv hzy hxv hxy hyu.symm
      · exact heavyBranch_false cs hux.symm hcz.symm hq (Ne.symm hzx) hxv hzv
      · exact heavyBranch_false cs hvy.symm hcz.symm hq' (Ne.symm hzy) hyu hzu
      · exact heavyChain_false cs hcz.symm hvy.symm hq' hux hzv hzu hzx hyu hxy.symm hxv.symm
    have hcard4 : ({x, u, v, y} : Finset B).card = 4 := by
      have m1 : x ∉ ({u, v, y} : Finset B) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hux.ne.symm, hxv, hxy⟩
      have m2 : u ∉ ({v, y} : Finset B) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huv.ne, hyu.symm⟩
      have e1 := Finset.card_insert_of_notMem m1
      have e2 := Finset.card_insert_of_notMem m2
      have e3 := Finset.card_pair hvy.ne
      omega
    rw [← Finset.card_univ, ← Finset.eq_univ_of_forall hall, hcard4]
  ·
    intro u v huv hsix
    have hsix' : M v u = 6 := by rwa [M.symmetric]
    have hall : ∀ w, w ∈ ({u, v} : Finset B) := by
      intro w
      by_contra hw
      obtain ⟨c, z, hc, hz, hcz⟩ := exists_edge_out hconn ({u, v} : Finset B) (a := u) (by simp) hw
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hz
      obtain ⟨hzu, hzv⟩ := hz
      rcases hc with rfl | rfl
      · exact six_false cs hcz.symm hzv hsix
      · exact six_false cs hcz.symm hzu hsix'
    rw [← Finset.card_univ, ← Finset.eq_univ_of_forall hall, Finset.card_pair huv]

end Exports

end TVGraph

end F25
