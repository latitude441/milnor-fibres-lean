/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step25.Main
public import Library.ParkingComplex.Step25.TVGraph
public import Library.ParkingComplex.Step25.Glue
public import Library.ParkingComplex.Step7.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Library.ParkingComplex.Step69.TwoBranch

@[expose] public section

/-!
# A Coxeter graph with a branch node has only labels 3

HAND PROOF. Let the group be finite and the Coxeter graph connected; the graph is a tree. (1) `tvA`: if a node `j` has degree `3`, then each edge has
the label `3`. Suppose that an edge `x – y` has label at least `4`, with `x` nearer to `j`. Take two neighbours `n_1`, `n_2` of `j` that are not on
the path from `j` to `x` and are not `y`, and the vector `v = α_(n_1) + α_(n_2) + 2 ∑ α + √2 α_y`, with the sum over the path from `j` to `x`. The
norms are `1`, `1`, at most `4` for the path part, and `2`; the products of the path part with `n_1`, `n_2`, `y` are at most `-1`, `-1`, `-2`, and the
other products are `≤ 0`. So `B(v, v) ≤ 0`, but `v ≠ 0` and the form is positive definite. (2) Each node has degree at most `3`, by the star theorem
of an earlier file. (3) So if some node has degree at least `3`, all labels in the diagram are `2` or `3` (`branch_all_three`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F69.TVAux

open F25 F25.TVGraph

section Uniform

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Uniform bound: an edge of the Coxeter graph of a finite `W` whose label is not `3` has label at least `4`. -/
theorem four_le [Finite W] (cs : CoxeterSystem M W) {i j : B} (hij : (coxeterGraph M).Adj i j)
    (hnt : M i j ≠ 3) : 4 ≤ M i j := by
  obtain ⟨hne, hn2⟩ := Glue.coxeterGraph_adj_iff.mp hij
  have h0 := Glue.coxeterMatrix_ne_zero cs i j
  have h1 := M.off_diagonal i j hne
  omega

/-- Internal (clause (a)): a node `j` of degree `3` and an edge `x - y` whose label is not `3`, with `x` nearer to
`j`, contradict finiteness: the test vector `α_n₁ + α_n₂ + 2 Σ_(geodesic j .. x) α + √2 α_y` (two neighbours
`n₁, n₂` of `j` off the geodesic and different from `y`) has `B ≤ 1 + 1 + 4 + 2 + 2 (0 - 1 - 1 - 2) = 0`. -/
theorem branchHeavy_false' [Finite W] (cs : CoxeterSystem M W)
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
    have := four_le cs hxy hnt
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

theorem tvA [Finite W] (cs : CoxeterSystem M W) (hconn : (coxeterGraph M).Connected)
    (hF : Defs.ForestFacts (coxeterGraph M)) {j : B} {N : Finset B}
    (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj j b) (hcard : N.card = 3) {u v : B}
    (huv : (coxeterGraph M).Adj u v) : M u v = 3 := by
  by_contra hnt
  have hne := dist_ne_of_adj cs hconn hF (j := j) huv
  by_cases hlt : (coxeterGraph M).dist j u < (coxeterGraph M).dist j v
  · exact branchHeavy_false' cs hconn hF hN hcard huv hnt hlt
  · exact branchHeavy_false' cs hconn hF hN hcard huv.symm (by rwa [M.symmetric]) (by omega)

end Uniform

end F69.TVAux

namespace F69

namespace TV

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem deg_le_three (Q : CoxFactor) (c : Q.B) :
    (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card ≤ 3 := by
  refine (F25.tvStar Q.cs c (N := Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2) ?_).2.1
  intro b
  rw [Finset.mem_filter, F25.Glue.coxeterGraph_adj_iff]
  exact ⟨fun h => ⟨fun e => h.2.1 e.symm, h.2.2⟩, fun h => ⟨Finset.mem_univ _, fun e => h.1 e.symm, h.2⟩⟩

theorem branch_all_three (Q : CoxFactor) {c : Q.B}
    (hc : 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card) :
    ∀ i j : Q.B, i ≠ j → Q.M i j = 2 ∨ Q.M i j = 3 := by
  intro i j hij
  have hN : ∀ b, b ∈ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2) ↔ (F25.coxeterGraph Q.M).Adj c b := by
    intro b
    rw [Finset.mem_filter, F25.Glue.coxeterGraph_adj_iff]
    exact ⟨fun h => ⟨fun e => h.2.1 e.symm, h.2.2⟩, fun h => ⟨Finset.mem_univ _, fun e => h.1 e.symm, h.2⟩⟩
  have hcard : (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card = 3 :=
    le_antisymm (deg_le_three Q c) hc
  by_cases h2 : Q.M i j = 2
  · exact Or.inl h2
  · have hadj : (F25.coxeterGraph Q.M).Adj i j := F25.Glue.coxeterGraph_adj_iff.mpr ⟨hij, h2⟩
    have hconn : (F25.coxeterGraph Q.M).Connected := Q.irr.2
    exact Or.inr (F69.TVAux.tvA Q.cs hconn
      (F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic Q.cs)) hN hcard hadj)

end TV

end F69
