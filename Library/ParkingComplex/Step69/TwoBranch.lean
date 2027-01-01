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

@[expose] public section

/-!
# A Coxeter graph of a finite irreducible group has at most one branch node

HAND PROOF. Suppose that two different nodes `c`, `c'` have degree at least `3`. The graph is a connected tree. (1) `away_two`: in a tree two
neighbours have different distances from `c'`, and only one neighbour of `c` is nearer to `c'`; so `c` has two neighbours `n_1`, `n_2` that are
farther from `c'`. In the same way `c'` has two neighbours `n'_1`, `n'_2` that are farther from `c`. (2) Take the vector `α_(n_1) + α_(n_2) + α_(n'_1)
+ α_(n'_2) + 2 ∑ α`, with the sum over the path from `c` to `c'`. The four end roots have norm `1`, the path part has norm at most `4`, the product of
the path part with each end root is at most `-1`, and the end roots have products `≤ 0` with each other. So the norm of the vector is at most `4 + 4 -
8 = 0`. The vector is not `0`, and the form is positive definite: a contradiction.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F69

namespace TwoBranch

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem away_two {B : Type*} [Fintype B] [DecidableEq B] {W : Type*} [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (hconn : (F25.coxeterGraph M).Connected)
    (hF : F25.Defs.ForestFacts (F25.coxeterGraph M)) (c c' : B)
    (hc : 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ M c t ≠ 2).card) :
    ∃ n1 n2 : B, n1 ≠ n2 ∧ (F25.coxeterGraph M).Adj c n1 ∧ (F25.coxeterGraph M).Adj c n2 ∧
      (F25.coxeterGraph M).dist c' n1 = (F25.coxeterGraph M).dist c' c + 1 ∧
      (F25.coxeterGraph M).dist c' n2 = (F25.coxeterGraph M).dist c' c + 1 := by
  classical
  have hadj : ∀ t ∈ (Finset.univ.filter fun t => t ≠ c ∧ M c t ≠ 2), (F25.coxeterGraph M).Adj c t := by
    intro t ht
    rw [Finset.mem_filter] at ht
    exact F25.Glue.coxeterGraph_adj_iff.mpr ⟨fun e => ht.2.1 e.symm, ht.2.2⟩
  have hnear : ∀ t ∈ (Finset.univ.filter fun t => t ≠ c ∧ M c t ≠ 2),
      ¬ ((F25.coxeterGraph M).dist c' t = (F25.coxeterGraph M).dist c' c + 1) →
      (F25.coxeterGraph M).dist c' t + 1 = (F25.coxeterGraph M).dist c' c := by
    intro t ht hne
    have hct := hadj t ht
    have h1 := (hF.1 c' c t hct (hconn.preconnected c' c)).2
    have h2 : (F25.coxeterGraph M).dist c' c ≤
        (F25.coxeterGraph M).dist c' t + (F25.coxeterGraph M).dist t c := hconn.dist_triangle
    have h3 : (F25.coxeterGraph M).dist t c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hct.symm
    have h4 := F25.TVGraph.dist_ne_of_adj cs hconn hF (j := c') hct
    omega
  have hle1 : ((Finset.univ.filter fun t => t ≠ c ∧ M c t ≠ 2).filter fun t =>
      ¬ ((F25.coxeterGraph M).dist c' t = (F25.coxeterGraph M).dist c' c + 1)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    exact hF.2.2.1 c' c x y (hconn.preconnected c' c) (hadj x hx.1).symm (hadj y hy.1).symm
      (hnear x hx.1 hx.2) (hnear y hy.1 hy.2)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun t => t ≠ c ∧ M c t ≠ 2)
    (fun t => (F25.coxeterGraph M).dist c' t = (F25.coxeterGraph M).dist c' c + 1)
  have h2 : 1 < ((Finset.univ.filter fun t => t ≠ c ∧ M c t ≠ 2).filter fun t =>
      (F25.coxeterGraph M).dist c' t = (F25.coxeterGraph M).dist c' c + 1).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h2
  rw [Finset.mem_filter] at hx hy
  exact ⟨x, y, hxy, hadj x hx.1, hadj y hy.1, hx.2, hy.2⟩

theorem two_branch_false (Q : CoxFactor) {c c' : Q.B} (hcc : c ≠ c')
    (hc : 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card)
    (hc' : 3 ≤ (Finset.univ.filter fun t => t ≠ c' ∧ Q.M c' t ≠ 2).card) : False := by
  classical
  have hconn : (F25.coxeterGraph Q.M).Connected := Q.irr.2
  have hF := F25.Forest.forestFacts _ (F25.Glue.coxeterGraph_isAcyclic Q.cs)
  obtain ⟨n1, n2, h12, hc1, hc2, d1, d2⟩ := away_two Q.cs hconn hF c c' hc
  obtain ⟨m1, m2, hm12, hc'1, hc'2, e1, e2⟩ := away_two Q.cs hconn hF c' c hc'
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist c c'
  have hpath := p.isPath_of_length_eq_dist hp
  have hcS : c ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  have hc'S : c' ∈ p.support.toFinset := List.mem_toFinset.mpr p.end_mem_support
  have hcomm : (F25.coxeterGraph Q.M).dist c' c = (F25.coxeterGraph Q.M).dist c c' := SimpleGraph.dist_comm
  have hpos : (F25.coxeterGraph Q.M).dist c' c ≠ 0 := fun h0 =>
    hcc ((hconn.preconnected c' c).dist_eq_zero_iff.mp h0).symm
  have offn : ∀ n, (F25.coxeterGraph Q.M).Adj c n →
      (F25.coxeterGraph Q.M).dist c' n = (F25.coxeterGraph Q.M).dist c' c + 1 → n ∉ p.support.toFinset := by
    intro n hn hd hnS
    have h := F25.TVGraph.dist_end_lt p hp (List.mem_toFinset.mp hnS) hn.ne.symm
    have e : (F25.coxeterGraph Q.M).dist n c' = (F25.coxeterGraph Q.M).dist c' n := SimpleGraph.dist_comm
    omega
  have offm : ∀ m, (F25.coxeterGraph Q.M).dist c m = (F25.coxeterGraph Q.M).dist c c' + 1 →
      m ∉ p.support.toFinset := by
    intro m hd hmS
    have h := F25.TVGraph.dist_start_le p hp (List.mem_toFinset.mp hmS)
    omega
  have nm : ∀ n m, (F25.coxeterGraph Q.M).dist c' n = (F25.coxeterGraph Q.M).dist c' c + 1 →
      (F25.coxeterGraph Q.M).Adj c' m → n ≠ m := by
    intro n m hd hm e
    subst e
    have h1 : (F25.coxeterGraph Q.M).dist c' n = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hm
    omega
  have hn1S := offn n1 hc1 d1
  have hn2S := offn n2 hc2 d2
  have hm1S := offm m1 e1
  have hm2S := offm m2 e2
  have h11 := nm n1 m1 d1 hc'1
  have h1' := nm n1 m2 d1 hc'2
  have h21 := nm n2 m1 d2 hc'1
  have h22 := nm n2 m2 d2 hc'2
  obtain ⟨U, hU⟩ : ∃ U : Q.B →₀ ℝ, U = ∑ x ∈ p.support.toFinset, (2 : ℝ) • F25.simpleRoot x := ⟨_, rfl⟩
  have hUU : F25.CoxeterMatrix.geometricForm Q.M U U ≤ 4 := by
    have h := F25.TVGraph.path_self_le (M := Q.M) 2 (by norm_num) p hpath
    rw [← hU] at h
    linarith
  have bU : ∀ {x z : Q.B}, x ∉ p.support.toFinset → z ∈ p.support.toFinset → (F25.coxeterGraph Q.M).Adj x z →
      F25.CoxeterMatrix.geometricForm Q.M (F25.simpleRoot x) U ≤ -1 := by
    intro x z hx hz hxz
    have h := F25.TVGraph.path_off_le (M := Q.M) 2 (by norm_num) p.support.toFinset hx hz
    rw [← hU] at h
    linarith [F25.TV.edge_le hxz]
  have b1 := bU hn1S hcS hc1.symm
  have b2 := bU hn2S hcS hc2.symm
  have b3 := bU hm1S hc'S hc'1.symm
  have b4 := bU hm2S hc'S hc'2.symm
  have c3 := F25.Glue.geometricForm_comm (M := Q.M) U (F25.simpleRoot m1)
  have c4 := F25.Glue.geometricForm_comm (M := Q.M) U (F25.simpleRoot m2)
  have f1 := F25.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) h12
  have f2 := F25.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) h11
  have f3 := F25.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) h1'
  have f4 := F25.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) h21
  have f5 := F25.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) h22
  have f6 := F25.Glue.geometricForm_simpleRoot_nonpos (M := Q.M) hm12
  have s1 := F25.Glue.geometricForm_simpleRoot_self (M := Q.M) n1
  have s2 := F25.Glue.geometricForm_simpleRoot_self (M := Q.M) n2
  have s3 := F25.Glue.geometricForm_simpleRoot_self (M := Q.M) m1
  have s4 := F25.Glue.geometricForm_simpleRoot_self (M := Q.M) m2
  have hsum := F25.TVGraph.form_add5 (M := Q.M) (F25.simpleRoot n1) (F25.simpleRoot n2) U
    (F25.simpleRoot m1) (F25.simpleRoot m2)
  apply F25.TVGraph.false_of_form_nonpos Q.cs (b := n1)
    (X := F25.simpleRoot n1 + F25.simpleRoot n2 + U + F25.simpleRoot m1 + F25.simpleRoot m2)
  · rw [hU]
    simp only [Finsupp.add_apply, F25.Glue.simpleRoot_apply_self, F25.Glue.simpleRoot_apply_of_ne h12,
      F25.Glue.simpleRoot_apply_of_ne h11, F25.Glue.simpleRoot_apply_of_ne h1',
      F25.TVGraph.sum_apply_of_notMem (2 : ℝ) p.support.toFinset hn1S]
    norm_num
  · rw [hsum]
    linarith

end TwoBranch

end F69
