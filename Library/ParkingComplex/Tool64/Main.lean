/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Bw39
public import Library.ParkingComplex.Step72.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The vectors of a cluster span the space

HAND PROOF. Let `C` be a cluster and let `x_a` be the vector with `x_a - c x_a = a`, where `c` is
the product of the two colour classes. The hypotheses are that each cluster has as many roots as
there are simple generators (`ClusterPure`), and that `x_a` is orthogonal to `b` when `a ≠ b` are in
`C` and the level of `b` is at most the level of `a` (`ClusterPairwise`). List the roots of `C` by
decreasing level. Each root has exactly one level, so each root of `C` occurs once, and each `x_a`
is orthogonal to all later roots of the list. For such a list the vectors `x_a` are linearly
independent (`linearIndependent_xv`). Their number is `|C| = |B| = dim V`, so they span
(`clusterSpans_of_pure`).

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT64

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterPairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
    p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ a) b = 0

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

/-- NAMED HYPOTHESIS, CLASSICAL (the cluster complex is pure: Fomin-Zelevinsky, Fomin-Reading): every
cluster has `|B|` elements. -/
def ClusterPure [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → C.card = Fintype.card B

end Inputs2

section Spans

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma cluster_subset_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    C ⊆ aPos cs := by
  have h1 := hC.1
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at h1
  exact h1.1

private lemma pairwise_reverse_range : ∀ n : ℕ, ((List.range n).reverse).Pairwise (fun i j => j < i)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact List.pairwise_cons.mpr
      ⟨fun j hj => List.mem_range.mp (List.mem_reverse.mp hj), pairwise_reverse_range n⟩

private lemma pairwise_of_nodup {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b) → l.Pairwise R
  | [], _, _ => List.Pairwise.nil
  | a :: l, hn, h => by
    rw [List.nodup_cons] at hn
    refine List.pairwise_cons.mpr ⟨fun b hb => h a (by simp) b (List.mem_cons_of_mem _ hb) ?_,
      pairwise_of_nodup hn.2 (fun x hx y hy hxy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    rintro rfl
    exact hn.1 hb

private lemma exists_fin_getElem {α : Type*} :
    ∀ (l : List α) {a : α}, a ∈ l → ∃ i : Fin l.length, l[i] = a
  | [], _, h => by simp at h
  | x :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | ha
    · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    · obtain ⟨i, hi⟩ := exists_fin_getElem l ha
      exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hi⟩

open Classical in
private noncomputable def levBlock [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) : List (B →₀ ℝ) :=
  (C.filter (fun a => a ∈ lev χ i)).toList

private lemma mem_levBlock_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) (a : B →₀ ℝ) :
    a ∈ levBlock χ C i ↔ a ∈ C ∧ a ∈ lev χ i := by
  classical
  unfold levBlock
  simp only [Finset.mem_toList, Finset.mem_filter]

private lemma nodup_levBlock [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) :
    (levBlock χ C i).Nodup := by
  unfold levBlock
  exact Finset.nodup_toList _

private noncomputable def chainListAux [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) : List ℕ → List (B →₀ ℝ)
  | [] => []
  | i :: is => levBlock χ C i ++ chainListAux χ C is

private lemma mem_chainListAux_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (is : List ℕ) (a : B →₀ ℝ) :
    a ∈ chainListAux χ C is ↔ ∃ i ∈ is, a ∈ C ∧ a ∈ lev χ i := by
  induction is with
  | nil => simp [chainListAux]
  | cons i is ih =>
    simp only [chainListAux, List.mem_append, mem_levBlock_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨j, hj, h'⟩)
      · exact ⟨i, Or.inl rfl, h⟩
      · exact ⟨j, Or.inr hj, h'⟩
    · rintro ⟨j, rfl | hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩

private lemma nodup_chainListAux [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) :
    ∀ {is : List ℕ}, (∀ i ∈ is, i ≤ χ.order + 1) → is.Pairwise (fun i j => j < i) →
      (chainListAux χ C is).Nodup
  | [], _, _ => by simp [chainListAux]
  | i :: is, hbound, hdec => by
    rw [List.pairwise_cons] at hdec
    have hi : i ≤ χ.order + 1 := hbound i (by simp)
    have hbound' : ∀ j ∈ is, j ≤ χ.order + 1 := fun j hj => hbound j (List.mem_cons_of_mem _ hj)
    simp only [chainListAux]
    refine List.pairwise_append.mpr ⟨nodup_levBlock χ C i, nodup_chainListAux cs hM χ C hbound' hdec.2, ?_⟩
    intro a ha b hb
    rw [mem_levBlock_iff] at ha
    rw [mem_chainListAux_iff] at hb
    obtain ⟨j, hj, -, hbj⟩ := hb
    have hji : j < i := hdec.1 j hj
    rintro rfl
    have hEq := F72.Lev.lev_unique cs hM χ ha.2 hbj hi (hbound' j hj)
    omega

private lemma pairwise_chainListAux [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (hPW : ClusterPairwise cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    ∀ {is : List ℕ}, (∀ i ∈ is, i ≤ χ.order + 1) → is.Pairwise (fun i j => j < i) →
      (chainListAux χ C is).Pairwise (fun a b => CoxeterMatrix.geometricForm M (xv χ a) b = 0)
  | [], _, _ => List.Pairwise.nil
  | i :: is, hbound, hdec => by
    rw [List.pairwise_cons] at hdec
    have hi : i ≤ χ.order + 1 := hbound i (by simp)
    have hbound' : ∀ j ∈ is, j ≤ χ.order + 1 := fun j hj => hbound j (List.mem_cons_of_mem _ hj)
    simp only [chainListAux]
    refine List.pairwise_append.mpr ⟨?_, pairwise_chainListAux cs hM χ hPW C hC hbound' hdec.2, ?_⟩
    · refine pairwise_of_nodup (nodup_levBlock χ C i) fun a ha b hb hab => ?_
      rw [mem_levBlock_iff] at ha hb
      exact hPW C hC a b ha.1 hb.1 hab i i hi le_rfl ha.2 hb.2
    · intro a ha b hb
      rw [mem_levBlock_iff] at ha
      rw [mem_chainListAux_iff] at hb
      obtain ⟨j, hj, hbC, hbj⟩ := hb
      have hji : j < i := hdec.1 j hj
      have hab : a ≠ b := by
        rintro rfl
        have hEq := F72.Lev.lev_unique cs hM χ ha.2 hbj hi (hbound' j hj)
        omega
      exact hPW C hC a b ha.1 hbC hab i j hi (le_of_lt hji) ha.2 hbj

theorem clusterSpans_of_pure [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hPW : ClusterPairwise cs χ) (hP : ClusterPure χ) : ClusterSpans χ := by
  intro C hC
  set is := (List.range (χ.order + 2)).reverse
  set L := chainListAux χ C is
  have his_bound : ∀ i ∈ is, i ≤ χ.order + 1 := by
    intro i hi
    simp only [is, List.mem_reverse, List.mem_range] at hi
    omega
  have his_dec : is.Pairwise (fun i j => j < i) := pairwise_reverse_range (χ.order + 2)
  have hmemL : ∀ a, a ∈ L ↔ a ∈ C := by
    intro a
    constructor
    · intro ha
      obtain ⟨_, _, haC, -⟩ := (mem_chainListAux_iff χ C is a).mp ha
      exact haC
    · intro haC
      have ha_apos : a ∈ aPos cs := cluster_subset_aPos hC haC
      obtain ⟨p, ⟨hp, hap⟩, -⟩ := (F72.Rot.levelsL1_of cs hM χ).2.1 a ha_apos
      have hpis : p ∈ is := by
        simp only [is, List.mem_reverse, List.mem_range]
        omega
      exact (mem_chainListAux_iff χ C is a).mpr ⟨p, hpis, haC, hap⟩
  have hnodup : L.Nodup := nodup_chainListAux cs hM χ C his_bound his_dec
  have hlen : L.length = C.card := by
    classical
    have hfin : L.toFinset = C := by
      ext a
      rw [List.mem_toFinset]
      exact hmemL a
    rw [← hfin, List.toFinset_card_of_nodup hnodup]
  have hroot : ∀ a ∈ L, a ∈ roots cs := fun a ha =>
    F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hC ((hmemL a).mp ha))
  have hpair : L.Pairwise (fun a b => CoxeterMatrix.geometricForm M (xv χ a) b = 0) :=
    pairwise_chainListAux cs hM χ hPW C hC his_bound his_dec
  have hlind := F48.Bw39.linearIndependent_xv cs χ L hroot hpair
  have htop : Submodule.span ℝ (Set.range fun i : Fin L.length => xv χ L[i]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hlind, Fintype.card_fin, hlen, hP C hC, Module.finrank_finsupp_self]
  have hrange : Set.range (fun i : Fin L.length => xv χ L[i]) = xv χ '' (C : Set (B →₀ ℝ)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨L[i], (hmemL L[i]).mp (List.getElem_mem i.2), rfl⟩
    · rintro ⟨a, haC, rfl⟩
      obtain ⟨i, hi⟩ := exists_fin_getElem L ((hmemL a).mpr haC)
      exact ⟨i, congrArg (xv χ) hi⟩
  rwa [hrange] at htop

end Spans

end HXT64
