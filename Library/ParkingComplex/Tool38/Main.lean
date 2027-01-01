/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Fixed vertices of tree automorphisms, a trace formula and a parity fact

HAND PROOF. `fixed_path`: an automorphism of an acyclic graph that fixes the two ends of a path fixes each vertex of the path, because the path
between two vertices is unique.
`fixed_adj_le_two`: in a tree in which all degrees are at most 2, except one vertex of degree at most 3, let an automorphism be nontrivial. Then a
fixed vertex has at most two fixed neighbours. Otherwise all neighbours of the branch vertex are fixed, and the identity propagates along the arms.
`fixed_classes_trace`: assume also that the fixed vertices are the union of two disjoint independent sets s and t. Then their sizes differ by at most
1. By `fixed_path` the fixed vertices induce a connected subgraph, so it is a tree with all degrees at most 2. The proof counts the edges by the
degrees in s and in t.
`trace_perm_on`: a linear map that sends a finite linearly independent spanning set into itself has as its trace the number of the members that it
fixes.
`nonreal_even`: let g be an isometry of a positive definite form and U a space that g keeps. Then dim U minus the dimension of the kernel of g^2 - 1
on U is even. On U put A = g - g^{-1}. It is skew for the form, and its kernel is the kernel of g^2 - 1 on U. The matrix of the form B(x, A y) on a
basis of the image of A is antisymmetric and invertible. The determinant of an antisymmetric matrix P of size r satisfies det P = (-1)^r det P, so r,
which is the difference in the statement, is even.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT38

section Core

private lemma list_map_eq_self {α : Type*} (f : α → α) :
    ∀ l : List α, l.map f = l → ∀ a ∈ l, f a = a
  | [], _, _, ha => nomatch ha
  | b :: bs, hl, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at hl
    rcases List.mem_cons.mp ha with rfl | habs
    · exact hl.1
    · exact list_map_eq_self f bs hl.2 a habs

/-- FIXED PATHS: an automorphism of an acyclic graph fixes every vertex of a path between two fixed vertices. -/
theorem fixed_path {V : Type*} (G : SimpleGraph V) (hG : G.IsAcyclic) (φ : G ≃g G) {x y : V}
    (hx : φ x = x) (hy : φ y = y) (p : G.Walk x y) (hp : p.IsPath) :
    ∀ v ∈ p.support, φ v = v := by
  have hinj : Function.Injective (φ.toHom : V → V) := φ.injective
  have hmap_path : (p.map φ.toHom).IsPath := hp.map hinj
  let q : G.Walk x y := (p.map φ.toHom).copy hx hy
  have hq_nodup : q.support.Nodup := by
    rw [SimpleGraph.Walk.support_copy]
    exact hmap_path.support_nodup
  have hq : q.IsPath := SimpleGraph.Walk.IsPath.mk' hq_nodup
  have hpq : (⟨q, hq⟩ : G.Path x y) = ⟨p, hp⟩ :=
    (hG.subsingleton_path x y).elim _ _
  have hsupp : q.support = p.support :=
    congrArg (fun r : G.Path x y => r.1.support) hpq
  rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hsupp
  have hcoe : (φ.toHom : V → V) = ⇑φ := rfl
  rw [hcoe] at hsupp
  exact list_map_eq_self φ p.support hsupp

private lemma walk_end_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (φ : G ≃g G) :
    ∀ {u w x : V} (hadj : G.Adj u w) (q : G.Walk w x),
      φ u = u → φ w = w → (SimpleGraph.Walk.cons hadj q).IsPath → c ∉ q.support → φ x = x := by
  intro u w x hadj q hu hw hpath hc_not
  induction q generalizing u with
  | nil => exact hw
  | @cons w t x h_wt q' ih =>
    have hnodup : (u :: w :: q'.support).Nodup := by
      simpa only [SimpleGraph.Walk.support_cons] using hpath.support_nodup
    have hc_cons : c ∉ w :: q'.support := by
      simpa only [SimpleGraph.Walk.support_cons] using hc_not
    have hwc : w ≠ c := fun h => hc_cons (List.mem_cons.mpr (Or.inl h.symm))
    have hc_q' : c ∉ q'.support := fun h => hc_cons (List.mem_cons.mpr (Or.inr h))
    have ht_mem : t ∈ q'.support := q'.start_mem_support
    have hu_not : u ∉ w :: q'.support := (List.nodup_cons.mp hnodup).1
    have hut : u ≠ t := fun h => hu_not (List.mem_cons.mpr (Or.inr (h ▸ ht_mem)))
    have hpath' : (SimpleGraph.Walk.cons h_wt q').IsPath :=
      SimpleGraph.Walk.IsPath.mk'
        (by simpa only [SimpleGraph.Walk.support_cons] using (List.nodup_cons.mp hnodup).2)
    have hdeg_w : (G.neighborFinset w).card ≤ 2 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hdeg w hwc
    have hsub : ({u, t} : Finset V) ⊆ G.neighborFinset w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzu | hzt
      · rw [hzu]
        exact (G.mem_neighborFinset w u).mpr hadj.symm
      · rw [Finset.mem_singleton.mp hzt]
        exact (G.mem_neighborFinset w t).mpr h_wt
    have hcard_ut : ({u, t} : Finset V).card = 2 := Finset.card_pair hut
    have hNw : G.neighborFinset w = {u, t} :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hadj_phi : G.Adj w (φ t) := by
      have h1 : G.Adj (φ w) (φ t) := φ.map_adj_iff.mpr h_wt
      rwa [hw] at h1
    have hmem_phi : φ t ∈ ({u, t} : Finset V) := by
      rw [← hNw]
      exact (G.mem_neighborFinset w (φ t)).mpr hadj_phi
    have ht_fix : φ t = t := by
      rcases Finset.mem_insert.mp hmem_phi with hphi_u | hphi_t
      · exfalso
        have htu : t = u := φ.injective (hphi_u.trans hu.symm)
        exact hut htu.symm
      · exact Finset.mem_singleton.mp hphi_t
    exact ih h_wt hw ht_fix hpath' hc_q'

/-- FIXED NEIGHBOURS: for a nontrivial automorphism of a tree whose vertices other than `c` have degree at most 2
(and `c` at most 3), every fixed vertex has at most two fixed neighbours. -/
theorem fixed_adj_le_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : G.degree c ≤ 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (φ : G ≃g G) (hφ : ∃ v, φ v ≠ v) (v : V) (hv : φ v = v) :
    ((G.neighborFinset v).filter (fun w => φ w = w)).card ≤ 2 := by
  have hsub_v : (G.neighborFinset v).filter (fun w => φ w = w) ⊆ G.neighborFinset v :=
    Finset.filter_subset _ _
  by_cases hvc : v = c
  · subst hvc
    by_contra hgt
    have hc_le : (G.neighborFinset v).card ≤ 3 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hc
    have heq_N : (G.neighborFinset v).filter (fun w => φ w = w) = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hsub_v (by omega)
    have hall_v : ∀ w, G.Adj v w → φ w = w := by
      intro w hadj
      have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hadj
      rw [← heq_N] at hw_mem
      exact (Finset.mem_filter.mp hw_mem).2
    obtain ⟨x0, hx0⟩ := hφ
    obtain ⟨p, hp, -⟩ := hT.existsUnique_path v x0
    have hx0_fix : φ x0 = x0 := by
      cases p with
      | nil => exact hv
      | @cons _ w _ hadj q =>
        have hnodup : (v :: q.support).Nodup := by
          simpa only [SimpleGraph.Walk.support_cons] using hp.support_nodup
        have hv_not : v ∉ q.support := (List.nodup_cons.mp hnodup).1
        exact walk_end_fixed G v hdeg φ hadj q hv (hall_v w hadj) hp hv_not
    exact hx0 hx0_fix
  · have hv_le : (G.neighborFinset v).card ≤ 2 := by
      rw [G.card_neighborFinset_eq_degree]
      exact hdeg v hvc
    have hcard_le := Finset.card_le_card hsub_v
    omega

private lemma degree_pos_of_tree_ge_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (h2 : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hT.connected.preconnected.degree_pos_of_nontrivial v

private lemma sum_degree_decomp {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (hpos : ∀ v ∈ A, 0 < G.degree v) :
    ((∑ v ∈ A, G.degree v : ℕ) : ℤ) + ((A.filter (fun v => G.degree v = 1)).card : ℤ) =
      2 * (A.card : ℤ) + ∑ v ∈ A, max ((G.degree v : ℤ) - 2) 0 := by
  have hpt : ∀ v ∈ A,
      (G.degree v : ℤ) + (if G.degree v = 1 then (1 : ℤ) else 0) =
        2 + max ((G.degree v : ℤ) - 2) 0 := by
    intro v hv
    by_cases hd : G.degree v = 1
    · simp only [hd, ↓reduceIte]
      norm_num
    · have hd2 : 2 ≤ G.degree v := by
        have := hpos v hv
        omega
      have hmax : max ((G.degree v : ℤ) - 2) 0 = (G.degree v : ℤ) - 2 :=
        max_eq_left (by omega)
      simp only [hd, ↓reduceIte, hmax]
      omega
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [Nat.cast_sum]
  linarith

private lemma trace_leaf_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
    (h2 : 2 ≤ Fintype.card V) :
    (t.card : ℤ) - s.card =
      ((t.filter (fun v => G.degree v = 1)).card : ℤ) - 1 - ∑ v ∈ t, max ((G.degree v : ℤ) - 2) 0 := by
  have hdisj : Disjoint s t := Finset.disjoint_coe.mp h.disjoint
  have hcard : s.card + t.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hst, Finset.card_univ]
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hsum_t : ∑ v ∈ t, G.degree v = G.edgeFinset.card :=
    SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' h
  have hdecomp := sum_degree_decomp G t (fun v _ => degree_pos_of_tree_ge_two G hT h2 v)
  have heq : ((∑ v ∈ t, G.degree v : ℕ) : ℤ) = (s.card : ℤ) + (t.card : ℤ) - 1 := by
    rw [hsum_t]
    omega
  linarith

private lemma leaf_count_aux {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (h2 : 2 ≤ Fintype.card V) :
    ((Finset.univ.filter (fun v => G.degree v = 1)).card : ℤ) = 2 + ∑ v, max ((G.degree v : ℤ) - 2) 0 := by
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hsum : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hdecomp := sum_degree_decomp G Finset.univ (fun v _ => degree_pos_of_tree_ge_two G hT h2 v)
  rw [Finset.card_univ] at hdecomp
  have heq : ((∑ v ∈ Finset.univ, G.degree v : ℕ) : ℤ) = 2 * (Fintype.card V : ℤ) - 2 := by
    rw [hsum]
    omega
  linarith

private lemma path_trace_aux {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (s t : Finset V) (h : G.IsBipartiteWith ↑s ↑t) (hst : s ∪ t = Finset.univ)
    (hdeg : ∀ v, G.degree v ≤ 2) :
    |(t.card : ℤ) - s.card| ≤ 1 := by
  have hdisj : Disjoint s t := Finset.disjoint_coe.mp h.disjoint
  have hcard : s.card + t.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hst, Finset.card_univ]
  have hpos_card : 0 < Fintype.card V := by
    have : Nonempty V := hT.connected.nonempty
    exact Fintype.card_pos
  by_cases h2 : 2 ≤ Fintype.card V
  · have hex0 : ∀ v : V, max ((G.degree v : ℤ) - 2) 0 = 0 :=
      fun v => max_eq_right (by have := hdeg v; omega)
    have htl := trace_leaf_aux G hT s t h hst h2
    rw [Finset.sum_eq_zero (fun v _ => hex0 v), sub_zero] at htl
    have hlc := leaf_count_aux G hT h2
    rw [Finset.sum_eq_zero (fun v _ => hex0 v), add_zero] at hlc
    have hsub : t.filter (fun v => G.degree v = 1) ⊆ Finset.univ.filter (fun v => G.degree v = 1) :=
      Finset.filter_subset_filter _ (Finset.subset_univ t)
    have hle : (t.filter (fun v => G.degree v = 1)).card ≤
        (Finset.univ.filter (fun v => G.degree v = 1)).card :=
      Finset.card_le_card hsub
    exact abs_le.mpr ⟨by omega, by omega⟩
  · exact abs_le.mpr ⟨by omega, by omega⟩

private lemma reachable_induce_of_support {V : Type*} (G : SimpleGraph V) (X : Set V) :
    ∀ {u w : V} (p : G.Walk u w),
      (∀ z ∈ p.support, z ∈ X) → ∀ (hu : u ∈ X) (hw : w ∈ X),
        (G.induce X).Reachable ⟨u, hu⟩ ⟨w, hw⟩
  | u, _, .nil, _, hu, _ => SimpleGraph.Reachable.refl (⟨u, hu⟩ : X)
  | u, w, .cons (v := z) hadj q, hsupp, hu, hw => by
    have hz : z ∈ X := hsupp z (by simp [SimpleGraph.Walk.support_cons, q.start_mem_support])
    have hq_supp : ∀ y ∈ q.support, y ∈ X :=
      fun y hy => hsupp y (by simp [SimpleGraph.Walk.support_cons, hy])
    have hadj_X : (G.induce X).Adj ⟨u, hu⟩ ⟨z, hz⟩ := hadj
    exact hadj_X.reachable.trans (reachable_induce_of_support G X q hq_supp hz hw)

/-- FIXED CLASSES (N40 with `d ≠ 1`, N42): if two independent classes `s`, `t` make up the fixed set of a nontrivial
automorphism of such a tree, their sizes differ by at most one. -/
theorem fixed_classes_trace {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hT : G.IsTree) (c : V) (hc : G.degree c ≤ 3) (hdeg : ∀ v, v ≠ c → G.degree v ≤ 2)
    (φ : G ≃g G) (hφ : ∃ v, φ v ≠ v) (s t : Finset V) (hst : ∀ v, φ v = v ↔ v ∈ s ∨ v ∈ t)
    (hdisj : Disjoint s t) (hs : ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) (ht : ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y) :
    |(t.card : ℤ) - s.card| ≤ 1 := by
  classical
  let X : Finset V := s ∪ t
  have hmem_X : ∀ v, v ∈ X ↔ φ v = v := fun v => by
    rw [Finset.mem_union, ← hst v]
  by_cases hX : X.Nonempty
  · obtain ⟨v0, hv0⟩ := hX
    have : Nonempty ↥(X : Set V) := ⟨⟨v0, Finset.mem_coe.mpr hv0⟩⟩
    let H : SimpleGraph ↥(X : Set V) := G.induce (X : Set V)
    have hH_pre : H.Preconnected := by
      intro a b
      have ha_fix : φ a.1 = a.1 := (hmem_X a.1).mp (Finset.mem_coe.mp a.2)
      have hb_fix : φ b.1 = b.1 := (hmem_X b.1).mp (Finset.mem_coe.mp b.2)
      obtain ⟨p, hp, -⟩ := hT.existsUnique_path a.1 b.1
      have hp_fix := fixed_path G hT.isAcyclic φ ha_fix hb_fix p hp
      have hp_X : ∀ z ∈ p.support, z ∈ (X : Set V) :=
        fun z hz => Finset.mem_coe.mpr ((hmem_X z).mpr (hp_fix z hz))
      exact reachable_induce_of_support G (X : Set V) p hp_X a.2 b.2
    have hHT : H.IsTree := ⟨SimpleGraph.Connected.mk hH_pre, hT.isAcyclic.induce (X : Set V)⟩
    let s' : Finset ↥(X : Set V) := Finset.univ.filter (fun x => x.1 ∈ s)
    let t' : Finset ↥(X : Set V) := Finset.univ.filter (fun x => x.1 ∈ t)
    have hs_img : s'.image Subtype.val = s := by
      ext v
      simp only [s', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hxs, hxv⟩ => hxv ▸ hxs, fun hvs => ?_⟩
      have hvX : v ∈ (X : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left t hvs)
      exact ⟨⟨v, hvX⟩, hvs, rfl⟩
    have ht_img : t'.image Subtype.val = t := by
      ext v
      simp only [t', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨x, hxt, hxv⟩ => hxv ▸ hxt, fun hvt => ?_⟩
      have hvX : v ∈ (X : Set V) := Finset.mem_coe.mpr (Finset.mem_union_right s hvt)
      exact ⟨⟨v, hvX⟩, hvt, rfl⟩
    have hs_card : s'.card = s.card := by
      rw [← hs_img, Finset.card_image_of_injective s' Subtype.val_injective]
    have ht_card : t'.card = t.card := by
      rw [← ht_img, Finset.card_image_of_injective t' Subtype.val_injective]
    have hst' : s' ∪ t' = Finset.univ := by
      ext x
      simp only [s', t', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Finset.mem_union.mp (Finset.mem_coe.mp x.2)
    have hdisj' : Disjoint (s' : Set ↥(X : Set V)) (t' : Set ↥(X : Set V)) := by
      rw [Set.disjoint_left]
      intro x hxs hxt
      have hxs1 : x.1 ∈ s := (Finset.mem_filter.mp (Finset.mem_coe.mp hxs)).2
      have hxt1 : x.1 ∈ t := (Finset.mem_filter.mp (Finset.mem_coe.mp hxt)).2
      exact Finset.disjoint_left.mp hdisj hxs1 hxt1
    have hbip : H.IsBipartiteWith ↑s' ↑t' := by
      refine ⟨hdisj', fun x y hadj => ?_⟩
      have hadjG : G.Adj x.1 y.1 := hadj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxs | hxt <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp y.2) with hys | hyt
      · exact False.elim (hs x.1 hxs y.1 hys hadjG)
      · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxs⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyt⟩)⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxt⟩),
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hys⟩)⟩
      · exact False.elim (ht x.1 hxt y.1 hyt hadjG)
    have hdegH : ∀ x : ↥(X : Set V), H.degree x ≤ 2 := by
      intro x
      have hx_fix : φ x.1 = x.1 := (hmem_X x.1).mp (Finset.mem_coe.mp x.2)
      have hsub_img : (H.neighborFinset x).image Subtype.val ⊆
          (G.neighborFinset x.1).filter (fun w => φ w = w) := by
        intro w hw
        obtain ⟨y, hyN, rfl⟩ := Finset.mem_image.mp hw
        have hadjG : G.Adj x.1 y.1 := (H.mem_neighborFinset x y).mp hyN
        have hy_fix : φ y.1 = y.1 := (hmem_X y.1).mp (Finset.mem_coe.mp y.2)
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x.1 y.1).mpr hadjG, hy_fix⟩
      have hcard_img : ((H.neighborFinset x).image Subtype.val).card = H.degree x := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, H.card_neighborFinset_eq_degree]
      have hle1 := Finset.card_le_card hsub_img
      have hle2 := fixed_adj_le_two G hT c hc hdeg φ hφ x.1 hx_fix
      omega
    have hres := path_trace_aux H hHT s' t' hbip hst' hdegH
    rwa [ht_card, hs_card] at hres
  · have hX_emp : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    obtain ⟨hs0, ht0⟩ := Finset.union_eq_empty.mp hX_emp
    simp [hs0, ht0]

/-- PERMUTATION TRACE: a linear map sending a finite independent set `S` with span `U` into itself has trace on `U`
equal to the number of members of `S` it fixes. -/
theorem trace_perm_on {V : Type*} [AddCommGroup V] [Module ℝ V] (U : Submodule ℝ V) (S : Set V)
    (hS : S.Finite) (hli : LinearIndependent ℝ ((↑) : S → V)) (hspan : Submodule.span ℝ S = U)
    (f : Module.End ℝ V) (hfS : Set.MapsTo f S S) (hU : ∀ x ∈ U, f x ∈ U) :
    LinearMap.trace ℝ U (f.restrict hU) = ((S ∩ {x | f x = x}).ncard : ℝ) := by
  classical
  have : Fintype S := hS.fintype
  have hrange : Submodule.span ℝ (Set.range ((↑) : S → V)) = U := by
    rwa [Subtype.range_coe]
  let e : Submodule.span ℝ (Set.range ((↑) : S → V)) ≃ₗ[ℝ] U := LinearEquiv.ofEq _ _ hrange
  let b : Module.Basis S ℝ U := (Module.Basis.span hli).map e
  have hb_val : ∀ x : S, ((b x : U) : V) = x.1 := by
    intro x
    simp [b, e]
  have hfb : ∀ x : S, (f.restrict hU) (b x) = b ⟨f x.1, hfS x.2⟩ := by
    intro x
    apply Subtype.ext
    change f ((b x : U) : V) = ((b ⟨f x.1, hfS x.2⟩ : U) : V)
    rw [hb_val, hb_val]
  rw [LinearMap.trace_eq_matrix_trace ℝ b (f.restrict hU)]
  unfold Matrix.trace
  have hdiag : ∀ x : S,
      Matrix.diag (LinearMap.toMatrix b b (f.restrict hU)) x =
        if f x.1 = x.1 then (1 : ℝ) else 0 := by
    intro x
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hfb x, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hfx : f x.1 = x.1
    · have hsub_eq : (⟨f x.1, hfS x.2⟩ : S) = x := Subtype.ext hfx
      rw [ite_eq_left hsub_eq, ite_eq_left hfx]
    · have hsub_ne : ¬ ((⟨f x.1, hfS x.2⟩ : S) = x) := fun h => hfx (congrArg Subtype.val h)
      rw [ite_eq_right hsub_ne, ite_eq_right hfx]
  have hsum : (∑ x : S, Matrix.diag (LinearMap.toMatrix b b (f.restrict hU)) x) =
      ((Finset.univ.filter (fun x : S => f x.1 = x.1)).card : ℝ) := by
    rw [Finset.sum_congr rfl fun x _ => hdiag x, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  let F : Finset V := (Finset.univ.filter (fun x : S => f x.1 = x.1)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hF_set : (F : Set V) = S ∩ {x | f x = x} := by
    ext v
    constructor
    · intro hvF
      obtain ⟨x, hx_filt, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hvF)
      have hfx : f x.1 = x.1 := (Finset.mem_filter.mp hx_filt).2
      exact ⟨x.2, hfx⟩
    · rintro ⟨hvS, hfv⟩
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩, rfl⟩)
  have hF_card : F.card = (Finset.univ.filter (fun x : S => f x.1 = x.1)).card := Finset.card_map _
  rw [← hF_set, Set.ncard_coe_finset, hF_card]

/-- NONREAL PARITY: for an isometry `g` of a positive-definite symmetric form and a `g`-invariant subspace `U`,
`dim U - dim (ker (g * g - 1) ⊓ U)` (the map's `nonrealOn g U`) is even. -/
theorem nonreal_even {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Bf : LinearMap.BilinForm ℝ V) (hcomm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ x, x ≠ 0 → 0 < Bf x x)
    (g : Module.End ℝ V) (hg : ∀ x y, Bf (g x) (g y) = Bf x y) (U : Submodule ℝ V)
    (hU : ∀ x ∈ U, g x ∈ U) :
    Even (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V)) := by
  let gU : U →ₗ[ℝ] U := g.restrict hU
  have hgU_val : ∀ u : U, ((gU u : U) : V) = g (u : V) := fun _ => rfl
  have hinj_gU : Function.Injective gU := by
    intro x y hxy
    let d : U := x - y
    have hd0 : gU d = 0 := by
      rw [show d = x - y from rfl, map_sub, hxy, sub_self]
    have hgd0 : g (d : V) = 0 := by
      rw [← hgU_val d, hd0, Submodule.coe_zero]
    have hBf0 : Bf (d : V) (d : V) = 0 := by
      rw [← hg (d : V) (d : V), hgd0, map_zero]
    have hd_val0 : (d : V) = 0 := by
      by_contra hne
      have hp := hpos (d : V) hne
      linarith
    have hd_eq0 : d = 0 := Subtype.ext hd_val0
    exact sub_eq_zero.mp hd_eq0
  let eU : U ≃ₗ[ℝ] U := gU.linearEquivOfInjective hinj_gU rfl
  let ginv : U →ₗ[ℝ] U := eU.symm.toLinearMap
  have h_gginv : ∀ u : U, gU (ginv u) = u := fun u => eU.apply_symm_apply u
  have h_ginvg : ∀ u : U, ginv (gU u) = u := fun u => eU.symm_apply_apply u
  let A : U →ₗ[ℝ] U := gU - ginv
  have hA_val : ∀ u : U, ((A u : U) : V) = ((gU u : U) : V) - ((ginv u : U) : V) := by
    intro u
    simp only [A, LinearMap.sub_apply, Submodule.coe_sub]
  have hskew : ∀ x y : U, Bf ((A x : U) : V) (y : V) = - Bf (x : V) ((A y : U) : V) := by
    intro x y
    have h1 : Bf ((gU x : U) : V) (y : V) = Bf (x : V) ((ginv y : U) : V) := by
      have hy : (y : V) = g ((ginv y : U) : V) := by
        rw [← hgU_val (ginv y), h_gginv y]
      rw [hgU_val x, hy, hg]
    have h2 : Bf ((ginv x : U) : V) (y : V) = Bf (x : V) ((gU y : U) : V) := by
      have hx : (x : V) = g ((ginv x : U) : V) := by
        rw [← hgU_val (ginv x), h_gginv x]
      rw [hx, hgU_val y, hg]
    have hL : Bf ((A x : U) : V) (y : V) = Bf ((gU x : U) : V) (y : V) - Bf ((ginv x : U) : V) (y : V) := by
      rw [hA_val x, hcomm, map_sub, hcomm (y : V), hcomm (y : V)]
    have hR : Bf (x : V) ((A y : U) : V) = Bf (x : V) ((gU y : U) : V) - Bf (x : V) ((ginv y : U) : V) := by
      rw [hA_val y, map_sub]
    linarith
  have hker_iff : ∀ u : U, u ∈ LinearMap.ker A ↔
      (u : V) ∈ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V) := by
    intro u
    rw [LinearMap.mem_ker, Submodule.mem_inf]
    constructor
    · intro hAu
      have h_eq : gU u = ginv u := sub_eq_zero.mp hAu
      have h_sq : gU (gU u) = u := by
        rw [h_eq, h_gginv u]
      have h_sqV : g (g (u : V)) = (u : V) := by
        have h := congrArg (Subtype.val : U → V) h_sq
        rwa [hgU_val, hgU_val] at h
      refine ⟨?_, u.2⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, h_sqV, sub_self]
    · rintro ⟨hkerV, -⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at hkerV
      have h_sqV : g (g (u : V)) = (u : V) := sub_eq_zero.mp hkerV
      have h_sq : gU (gU u) = u := by
        apply Subtype.ext
        rwa [hgU_val, hgU_val]
      have h_eq : gU u = ginv u := by
        have h := congrArg ginv h_sq
        rwa [h_ginvg (gU u)] at h
      exact sub_eq_zero.mpr h_eq
  let kerEquiv : LinearMap.ker A ≃ₗ[ℝ] (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V) :=
    { toFun := fun x => ⟨(x.1 : V), (hker_iff x.1).mp x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, (hker_iff ⟨y.1, y.2.2⟩).mpr y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by ext; rfl
      right_inv := fun y => by ext; rfl }
  have hker_dim : Module.finrank ℝ (LinearMap.ker A) =
      Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V) :=
    kerEquiv.finrank_eq
  let W0 : Submodule ℝ U := LinearMap.range A
  let r : ℕ := Module.finrank ℝ W0
  let b : Module.Basis (Fin r) ℝ W0 := Module.finBasis ℝ W0
  let P : Matrix (Fin r) (Fin r) ℝ := fun i j => Bf (((b i : W0) : U) : V) (((A (b j : W0)) : U) : V)
  have hPT : P.transpose = -P := by
    ext i j
    change Bf (((b j : W0) : U) : V) (((A (b i : W0)) : U) : V) =
      - Bf (((b i : W0) : U) : V) (((A (b j : W0)) : U) : V)
    rw [hcomm, hskew]
  have hinj : Function.Injective P.mulVec := by
    intro c1 c2 hc
    let c : Fin r → ℝ := c1 - c2
    have hc0 : P.mulVec c = 0 := by
      rw [show c = c1 - c2 from rfl, Matrix.mulVec_sub, hc, sub_self]
    let u0 : W0 := b.equivFun.symm c
    have hu0_sum : (u0 : U) = ∑ j : Fin r, c j • (b j : U) := by
      change W0.subtype u0 = _
      rw [show u0 = b.equivFun.symm c from rfl, Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      rfl
    have hAu0_V : ((A (u0 : U) : U) : V) = ∑ j : Fin r, c j • (((A (b j : W0)) : U) : V) := by
      rw [hu0_sum, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Submodule.coe_smul]
    have hbi_Au : ∀ i : Fin r, Bf (((b i : W0) : U) : V) (((A (u0 : U)) : U) : V) = 0 := by
      intro i
      have hmul : (P.mulVec c) i = 0 := congrFun hc0 i
      rw [Matrix.mulVec_apply_eq_sum] at hmul
      rw [hAu0_V, map_sum]
      have hsum_eq : (∑ j : Fin r, (Bf (((b i : W0) : U) : V)) (c j • (((A (b j : W0)) : U) : V))) =
          ∑ j : Fin r, P i j * c j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        exact mul_comm (c j) (P i j)
      rw [hsum_eq]
      exact hmul
    let v0 : W0 := ⟨A (u0 : U), LinearMap.mem_range_self A (u0 : U)⟩
    have hv0_V : (((v0 : W0) : U) : V) = ∑ i : Fin r, (b.repr v0 i) • (((b i : W0) : U) : V) := by
      have h := congrArg W0.subtype (Module.Basis.sum_repr b v0).symm
      rw [map_sum] at h
      have h' := congrArg U.subtype h
      rw [map_sum] at h'
      exact h'.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul]; rfl)
    have hvv : Bf (((v0 : W0) : U) : V) (((v0 : W0) : U) : V) = 0 := by
      calc
        Bf (((v0 : W0) : U) : V) (((v0 : W0) : U) : V)
            = Bf (∑ i : Fin r, (b.repr v0 i) • (((b i : W0) : U) : V)) (((A (u0 : U)) : U) : V) :=
              congrArg (fun z : V => Bf z (((A (u0 : U)) : U) : V)) hv0_V
        _ = Bf (((A (u0 : U)) : U) : V) (∑ i : Fin r, (b.repr v0 i) • (((b i : W0) : U) : V)) :=
              hcomm _ _
        _ = ∑ i : Fin r, (Bf (((A (u0 : U)) : U) : V)) ((b.repr v0 i) • (((b i : W0) : U) : V)) :=
              map_sum _ _ _
        _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [map_smul, smul_eq_mul, hcomm, hbi_Au i, mul_zero]
    have hv0_zero : (((v0 : W0) : U) : V) = 0 := by
      by_contra hne
      have hp := hpos _ hne
      linarith
    have hAu0 : A (u0 : U) = 0 := Subtype.ext hv0_zero
    obtain ⟨w, hw⟩ := u0.2
    have huu : Bf (((u0 : W0) : U) : V) (((u0 : W0) : U) : V) = 0 := by
      have hwV : (((u0 : W0) : U) : V) = ((A w : U) : V) := congrArg Subtype.val hw.symm
      calc
        Bf (((u0 : W0) : U) : V) (((u0 : W0) : U) : V)
            = Bf ((A w : U) : V) (((u0 : W0) : U) : V) :=
              congrArg (fun z : V => Bf z (((u0 : W0) : U) : V)) hwV
        _ = - Bf (w : V) (((A (u0 : U)) : U) : V) := hskew w (u0 : U)
        _ = 0 := by rw [hAu0, Submodule.coe_zero, map_zero, neg_zero]
    have hu0_val_zero : (((u0 : W0) : U) : V) = 0 := by
      by_contra hne
      have hp := hpos _ hne
      linarith
    have hu0_U_zero : (u0 : U) = 0 := Subtype.ext hu0_val_zero
    have hu0_zero : u0 = 0 := Subtype.ext hu0_U_zero
    have hc_eq : c = 0 :=
      b.equivFun.symm.injective (hu0_zero.trans (map_zero b.equivFun.symm).symm)
    ext j
    have hcj : c1 j - c2 j = 0 := congrFun hc_eq j
    linarith
  have hdet : P.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp hinj))
  have hdet_eq : P.det = (-1 : ℝ) ^ r * P.det := by
    have h := congrArg Matrix.det hPT
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h
    exact h
  have hr_even : r % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · exact hr
    · exfalso
      have hr_split : r = 2 * (r / 2) + 1 := by omega
      have hpow : (-1 : ℝ) ^ r = -1 := by
        rw [hr_split, pow_add, pow_mul]
        norm_num
      rw [hpow] at hdet_eq
      apply hdet
      linarith
  have hrn := LinearMap.finrank_range_add_finrank_ker A
  rw [hker_dim] at hrn
  change r + _ = _ at hrn
  have hdiff : Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V) = r := by
    omega
  rw [hdiff]
  exact Nat.even_iff.mpr hr_even

end Core

end HXT38
