/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step72.Rot

@[expose] public section

/-!
# Compatible roots and the orthogonality of their vectors

HAND PROOF. (1) `compat_of_lev_adj`: two different roots of the same level or of adjacent levels are
compatible. The roots of level `2m` are the images of the `-α_i`, `i` of the first colour, under `m`
rotations, and those of level `2m + 1` are the images of the `α_i`, `i` of the second colour. The
rotation keeps compatibility, so it is sufficient to look at the pairs before the rotation. Two
different negative simple roots are compatible, and so are `α_i` and `-α_j` for `i ≠ j`. For the
levels `2m + 1` and `2m + 2` use that one rotation sends `-α_j` to `α_j` for `j` of the second
colour. The proof is by the parity of the lower level.

(2) `exists_cluster_of_compat`: for compatible roots `e`, `f` the set `{e, f}` is a face, and a face
with the largest number of elements among those that contain it is a cluster.

(3) `form_xv_eq_zero_of_compat`: the hypothesis `ClusterPairwise` says that `Q(x_e, f) = 0` for two
different roots of one cluster with the level of `f` at most that of `e`. By (2) it is true for each
compatible pair, and by (1) for each pair of different roots of the same level or of adjacent levels
(`form_xv_eq_zero_of_lev_adj`).

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT90

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterPairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
    p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ a) b = 0

end Inputs

section Euler

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma mem_even_level [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (a : B →₀ ℝ) : a ∈ lev χ (2 * m) ↔
      ∃ i, χ.colour i = false ∧ (Rphi χ)^[m] (-simpleRoot i) = a := by
  classical
  have hm : (2 * m) % 2 = 0 := by omega
  have hd : (2 * m) / 2 = m := by omega
  simp only [lev, hm, ite_eq_left, hd, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h⟩

lemma mem_odd_level [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (m : ℕ) (a : B →₀ ℝ) : a ∈ lev χ (2 * m + 1) ↔
      ∃ i, χ.colour i = true ∧ (Rphi χ)^[m] (simpleRoot i) = a := by
  classical
  have hm : (2 * m + 1) % 2 ≠ 0 := by omega
  have hd : (2 * m + 1) / 2 = m := by omega
  simp only [lev, ite_eq_right hm, hd, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, h⟩

lemma rotate_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (n : ℕ)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hc : Compat χ a b) :
    Compat χ ((Rphi χ)^[n] a) ((Rphi χ)^[n] b) := by
  induction n generalizing a b with
  | zero => exact hc
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih ((F72.Rot.compat_rot cs hM χ) a ha).1
      ((F72.Rot.compat_rot cs hM χ) b hb).1
      ((((F72.Rot.compat_rot cs hM χ) a ha).2 b hb).1.mp hc)

lemma negative_pair [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {i j : B} (hij : i ≠ j) : Compat χ (-simpleRoot i) (-simpleRoot j) := by
  classical
  exact ⟨0, i, rfl, by simp [simpleRoot, hij]⟩

lemma positive_negative_pair [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {i j : B} (hij : i ≠ j) :
    Compat χ (simpleRoot i) (-simpleRoot j) := by
  classical
  apply ((F49.compat_c1 cs χ).1 _ (F44.Vert.simpleRoot_mem_aPos cs i)
    _ (F44.Vert.neg_simpleRoot_mem_aPos cs j)).mpr
  exact ⟨0, j, rfl, by simp [simpleRoot, hij.symm]⟩

lemma rotate_negative_pair [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (n : ℕ)
    {i j : B} (hij : i ≠ j) :
    Compat χ ((Rphi χ)^[n] (-simpleRoot i)) ((Rphi χ)^[n] (-simpleRoot j)) :=
  rotate_compat cs hM χ n (F44.Vert.neg_simpleRoot_mem_aPos cs i)
    (F44.Vert.neg_simpleRoot_mem_aPos cs j) (negative_pair cs χ hij)

theorem compat_of_lev_adj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) {a b : B →₀ ℝ} {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q ≤ p) (hpq : p ≤ q + 1)
    (ha : a ∈ lev χ p) (hb : b ∈ lev χ q) (hab : a ≠ b) :
    Compat χ a b := by
  classical
  by_cases hq : q % 2 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := ⟨q / 2, by omega⟩
    obtain ⟨j, hj, rfl⟩ := (mem_even_level cs χ m b).mp hb
    have hp' : p = 2 * m ∨ p = 2 * m + 1 := by omega
    rcases hp' with rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := (mem_even_level cs χ m a).mp ha
      exact rotate_negative_pair cs hM χ m (fun h => hab (by rw [h]))
    · obtain ⟨i, hi, rfl⟩ := (mem_odd_level cs χ m a).mp ha
      have hij : i ≠ j := by intro h; rw [h, hj] at hi; contradiction
      exact rotate_compat cs hM χ m (F44.Vert.simpleRoot_mem_aPos cs i)
        (F44.Vert.neg_simpleRoot_mem_aPos cs j) (positive_negative_pair cs χ hij)
  · obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
    obtain ⟨j, hj, rfl⟩ := (mem_odd_level cs χ m b).mp hb
    have hp' : p = 2 * m + 1 ∨ p = 2 * (m + 1) := by omega
    rcases hp' with rfl | rfl
    · obtain ⟨i, hi, rfl⟩ := (mem_odd_level cs χ m a).mp ha
      have hij : i ≠ j := fun h => hab (by rw [h])
      simpa only [Function.iterate_succ_apply, F44.Vert.rphi_black χ hi,
        F44.Vert.rphi_black χ hj] using rotate_negative_pair cs hM χ (m + 1) hij
    · obtain ⟨i, hi, rfl⟩ := (mem_even_level cs χ (m + 1) a).mp ha
      have hij : i ≠ j := by intro h; rw [h, hj] at hi; contradiction
      have hr := rotate_negative_pair cs hM χ (m + 1) hij
      rw [Function.iterate_succ_apply (Rphi χ) m (-simpleRoot j),
        F44.Vert.rphi_black χ hj] at hr
      exact hr

lemma extend_cluster [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (B →₀ ℝ)) (hs : s ∈ gammaC χ) : ∃ D, IsCluster χ D ∧ s ⊆ D := by
  classical
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image
    ((gammaC χ).filter (s ⊆ ·)) Finset.card ⟨s, Finset.mem_filter.mpr ⟨hs, Finset.Subset.refl _⟩⟩
  obtain ⟨hD, hsub⟩ := Finset.mem_filter.mp hD
  refine ⟨D, ⟨hD, ?_⟩, hsub⟩
  intro E hE hDE
  exact Finset.eq_of_subset_of_card_le hDE (hmax E (Finset.mem_filter.mpr ⟨hE, hsub.trans hDE⟩))

theorem exists_cluster_of_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) :
    ∃ C : Finset (B →₀ ℝ), IsCluster χ C ∧ e ∈ C ∧ f ∈ C := by
  classical
  have hfe := (F49.compat_c1 cs χ).1 e he f hf |>.mp hef
  have hs : ({e, f} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
    constructor
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hef
      · exact hfe
      · exact (hab rfl).elim
  obtain ⟨D, hD, hsub⟩ := extend_cluster cs χ _ hs
  exact ⟨D, hD, hsub (by simp), hsub (by simp)⟩

theorem form_xv_eq_zero_of_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hCP : ClusterPairwise cs χ) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f)
    {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q ≤ p) (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (xv χ e) f = 0 := by
  obtain ⟨C, hC, heC, hfC⟩ := exists_cluster_of_compat cs χ he hf hef
  have hne : e ≠ f := by
    rintro rfl
    obtain ⟨k, i, hi, hz⟩ := hef
    rw [hi] at hz
    norm_num [simpleRoot] at hz
  exact hCP C hC e f heC hfC hne p q hp hqp hep hfq

theorem form_xv_eq_zero_of_lev_adj [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) {a b : B →₀ ℝ} {p q : ℕ} (hp : p ≤ χ.order + 1)
    (hqp : q ≤ p) (hpq : p ≤ q + 1) (ha : a ∈ lev χ p) (hb : b ∈ lev χ q) (hab : a ≠ b) :
    CoxeterMatrix.geometricForm M (xv χ a) b = 0 := by
  have hL := F72.Rot.levelsL1_of cs hM χ
  exact form_xv_eq_zero_of_compat cs χ hCP (hL.1 p hp ha)
    (hL.1 q (hqp.trans hp) hb) (compat_of_lev_adj cs hM χ hp hqp hpq ha hb hab)
    hp hqp ha hb

end Euler

end HXT90
