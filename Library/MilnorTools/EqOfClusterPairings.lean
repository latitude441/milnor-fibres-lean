/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step84.Opt
public import Library.MilnorTools.LptLinearIndependentOfFace

@[expose] public section

/-!
# Partners of two clusters: uniqueness and the change across a wall

HAND PROOF. The clusters are the maximal compatible sets of almost positive roots. The library gives three facts: each cluster has as many elements as the rank,
two clusters are joined by a chain of flips, and the vectors `xv` of a cluster span the space.

(1) `eq_of_cluster_pairings`: if `u` and `v` have the same pairings with the points `lpt a`, `a` in a cluster `D`, move by the white colour product, which is an
isometry. Then `u - v` is orthogonal to a spanning set, so `u = v`.

(2) `label_pairing_eq_beta`: the product of the reflections of the cluster up to a level fixes the vector of an element `b` whose level is far enough from it.
It is an isometry, so it can be taken out of the pairing. What is left is one of the two branches of the definition of `beta`.

(3) `partner_exists`: the labels of a cluster `C` have the same Gram matrix as the vectors `xv`. So one group element takes the labels for `D` to those for `C`;
its conjugate by the white product is a partner of `C` and `D`.

(4) `partner_quotient_fixes_ridge`: let `ρ`, `ρ'` be partners of `C`, `C'` with the same `D`, and `b ∈ C ∩ C'`. The vectors `ρ⁻¹ (lpt b)` and `ρ'⁻¹ (lpt b)`
have the same pairings with `D`, so they are equal by (1). So `ρ' ρ⁻¹` fixes `lpt b`.

(5) `wall_stabilizer`: the pointwise stabilizer of the points of a cluster without one element has at most two elements. The reflection in the root of the wall
is in it and is not 1. So for two clusters with a common wall, `ρ' = ρ` or `ρ' ρ⁻¹` is that reflection (`partners_across_wall`).

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace HXP6S3Aux

open F16 P6V

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "G" => F16.CoxeterMatrix.geometricForm M

theorem mem_clusters_iff {C : Finset (B →₀ ℝ)} :
    C ∈ clusters χ ↔ HXT61.IsCluster χ C := by
  unfold clusters F1.facets HXT61.IsCluster
  simp only [Finset.mem_filter]

theorem card_of_mem_clusters {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) :
    C.card = Fintype.card B := by
  exact F78.ClusterGlue.clusterPure_core cs χ C (mem_clusters_iff.mp hC)

theorem cluster_flip_path {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) :
    Relation.ReflTransGen (HXT61.IsFlip χ) C D := by
  exact F78.ClusterGlue.flipConnected_core cs χ C D (mem_clusters_iff.mp hC) (mem_clusters_iff.mp hD)

theorem cluster_xv_span {C : Finset (B →₀ ℝ)} (hirr : IsIrreducible M) (hC : C ∈ clusters χ) :
    Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤ := by
  classical
  exact F79.Base.clusterSpans cs hirr χ C (mem_clusters_iff.mp hC)

theorem eq_of_cluster_pairings {D : Finset (B →₀ ℝ)} (hirr : IsIrreducible M)
    (hD : D ∈ clusters χ) {u v : B →₀ ℝ} (h : ∀ a ∈ D, G u (lpt χ a) = G v (lpt χ a)) :
    u = v := by
  apply F16.Glue.geometricRepresentation_apply_injective cs (χ.prod false)⁻¹
  apply sub_eq_zero.mp
  apply HXT61.zero_of_pairings cs χ (fun _ hT =>
    cluster_xv_span hirr (mem_clusters_iff.mpr hT)) D (mem_clusters_iff.mp hD)
  intro a ha
  have move (z : B →₀ ℝ) : G (σ (χ.prod false)⁻¹ z) (xv χ a) = G z (lpt χ a) := by
    simpa only [lpt, F16.Glue.geometricRepresentation_apply_inv_apply] using
      (F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false) (σ (χ.prod false)⁻¹ z) (xv χ a)).symm
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, move, move]
  exact h a ha

theorem col_eq_at_level (hirr : IsIrreducible M) {a : B →₀ ℝ} {p : ℕ}
    (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p) : col χ a = p := by
  have hmin : col χ a ≤ p := Nat.sInf_le (s := {j : ℕ | a ∈ lev χ j}) ha
  have hmem : a ∈ lev χ (col χ a) := Nat.sInf_mem (s := {j : ℕ | a ∈ lev χ j}) ⟨p, ha⟩
  exact F72.Lev.lev_unique cs hirr χ hmem ha (hmin.trans hp) hp

/-- The chain label has the prescribed pairing in both ranges of the column inequality. -/
theorem label_pairing_eq_beta (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) {a b : B →₀ ℝ} (hb : b ∈ C) {p q : ℕ}
    (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (ha : a ∈ lev χ p) (hbq : b ∈ lev χ q) :
    G (xv χ b) (HXT61.labelY cs χ C p a) = beta χ a b := by
  rw [beta, col_eq_at_level hirr hp ha, col_eq_at_level hirr hq hbq]
  simp only [lpt, F16.Glue.geometricForm_geometricRepresentation]
  have hpair := HXT62.cluster_pairwise cs hirr χ
  have hc := mem_clusters_iff.mp hC
  by_cases h : p + 2 ≤ q
  · rw [ite_eq_left h, HXT42.rphi_eq_cox cs hirr χ (h.trans hq) ha, F44.Orth.xv_cox]
    have fix := HXT63.chain_fix_high cs hirr χ hpair C hc b hb q (p+1) hq (by omega) hbq
    change G (xv χ b) (σ ((HXT63.chainU χ C (p+1))⁻¹ * (χ.prod true * χ.prod false)) (xv χ a)) = _
    rw [F16.Glue.geometricRepresentation_mul_apply]
    have heq := F16.Glue.geometricForm_geometricRepresentation cs (HXT63.chainU χ C (p+1))
      (xv χ b) (σ (HXT63.chainU χ C (p+1))⁻¹ (σ (χ.prod true * χ.prod false) (xv χ a)))
    rw [fix, F16.Glue.geometricRepresentation_apply_inv_apply] at heq
    exact heq.symm.trans (F16.Glue.geometricForm_comm _ _)
  · rw [ite_eq_right h]
    have fix := HXT63.chain_fix_low cs hirr χ hpair C hc b hb q (p+1) hq (by omega) hbq
    change G (xv χ b) (σ (HXT63.chainV χ C (p+1)) (xv χ a)) = _
    calc
      _ = G (σ (HXT63.chainV χ C (p+1)) (xv χ b)) (σ (HXT63.chainV χ C (p+1)) (xv χ a)) := by rw [fix]
      _ = G (xv χ a) (xv χ b) := (F16.Glue.geometricForm_geometricRepresentation cs _ _ _).trans
        (F16.Glue.geometricForm_comm _ _)

/-- A sheet in the coordinates of `xv` gives a partner after conjugation by the white product. -/
theorem partner_exists (hirr : IsIrreducible M)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) :
    ∃ ρ : W, Partner χ C D ρ := by
  have hc := mem_clusters_iff.mp hC
  have hd := mem_clusters_iff.mp hD
  classical
  have hg : HXT61.GramLabel cs χ :=
    F82.gramLabelAll_of_middle F84.Opt.g2MiddleAll B W M cs hirr χ
  obtain ⟨w, hw⟩ := HXT61.labelSheet_of_gram cs hirr χ
    (HXT62.labelsOfCluster cs hirr χ) (HXT62.ridgeReflection cs hirr χ)
    (fun _ _ h k => cluster_flip_path (mem_clusters_iff.mpr h) (mem_clusters_iff.mpr k))
    (fun _ h => cluster_xv_span hirr (mem_clusters_iff.mpr h)) hg C D hc hd
  refine ⟨χ.prod false * w * (χ.prod false)⁻¹, ?_⟩
  intro b hb a ha
  obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hirr χ (HXT80.mem_aPos_of_isCluster hd ha)
  obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hirr χ (HXT80.mem_aPos_of_isCluster hc hb)
  simp only [lpt, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
    F16.Glue.geometricForm_geometricRepresentation, hw a ha _ hp hap]
  exact label_pairing_eq_beta hirr hC hb hp hq hap hbq

/-- Agreement of the pairings on a ridge forces the left quotient to fix its points. -/
theorem partner_quotient_fixes_ridge (hirr : IsIrreducible M) {C C' D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) {ρ ρ' : W} (h : Partner χ C D ρ) (h' : Partner χ C' D ρ') :
    ∀ b ∈ C ∩ C', σ (ρ' * ρ⁻¹) (lpt χ b) = lpt χ b := by
  intro b hb
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb
  have he : σ ρ⁻¹ (lpt χ b) = σ ρ'⁻¹ (lpt χ b) := by
    apply eq_of_cluster_pairings hirr hD
    intro a ha
    have move (w : W) : G (σ w⁻¹ (lpt χ b)) (lpt χ a) = G (lpt χ b) (σ w (lpt χ a)) := by
      simpa only [F16.Glue.geometricRepresentation_apply_inv_apply] using
        (F16.Glue.geometricForm_geometricRepresentation cs w (σ w⁻¹ (lpt χ b)) (lpt χ a)).symm
    rw [move, move]
    exact (h b hb₁ a ha).trans (h' b hb₂ a ha).symm
  rw [F16.Glue.geometricRepresentation_mul_apply, he, F16.Glue.geometricRepresentation_apply_inv_apply]

/-- Conjugating the cluster ridge stabilizer identifies its nonidentity element with the given wall reflection. -/
theorem wall_stabilizer {C C' : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) {r : B →₀ ℝ}
    (hwall : IsWall χ C C' r) {g : W} (hf : ∀ b ∈ C ∩ C', σ g (lpt χ b) = lpt χ b) :
    g = 1 ∨ IsRootReflection cs r g := by
  classical
  obtain ⟨_, hcard, hr, ho⟩ := hwall
  have hd := Finset.card_sdiff_add_card_inter C C'
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (C \ C').card = 1 by omega)
  have haC : a ∈ C := (Finset.mem_sdiff.mp (show a ∈ C \ C' by simp [ha])).1
  have common {b} (hb : b ∈ C.erase a) : b ∈ C ∩ C' := by
    obtain ⟨hne, hbC⟩ := Finset.mem_erase.mp hb
    refine Finset.mem_inter.mpr ⟨hbC, ?_⟩
    by_contra hn
    have hb' := Finset.mem_sdiff.mpr ⟨hbC, hn⟩
    exact hne (Finset.mem_singleton.mp (ha ▸ hb'))
  obtain ⟨t, _, ht⟩ := (F60.cluster_stab cs χ C (mem_clusters_iff.mp hC).1
    (card_of_mem_clusters hC)).2 a haC
  let w := χ.prod false
  have transport (z : W) (hz : ∀ b ∈ C ∩ C', σ z (lpt χ b) = lpt χ b) :
      w⁻¹ * z * w = 1 ∨ w⁻¹ * z * w = t := by
    apply (ht _).mp
    intro b hb
    have hfix : σ z (σ w (xv χ b)) = σ w (xv χ b) := hz b (common hb)
    simp only [F16.Glue.geometricRepresentation_mul_apply, hfix, F16.Glue.geometricRepresentation_inv_apply_apply]
  have inj (y z : W) : w⁻¹ * y * w = w⁻¹ * z * w → y = z :=
    fun eq => mul_left_cancel (mul_right_cancel eq)
  obtain ⟨u, i, hi⟩ := hr.1
  let s := u * cs.simple i * u⁻¹
  have hs : IsRootReflection cs r s := ⟨u, i, hi, rfl⟩
  have hsne : s ≠ 1 := F60.StabFacAux.isReflection_ne_one cs ⟨u, i, rfl⟩
  have hsfix : ∀ b ∈ C ∩ C', σ s (lpt χ b) = lpt χ b := by
    intro b hb
    rw [show s = u * cs.simple i * u⁻¹ from rfl, F16.Glue.geometricRepresentation_conj_apply, hi,
      F16.Glue.geometricForm_comm r, ho b hb]
    simp
  have hst : w⁻¹ * s * w = t := (transport s hsfix).resolve_left
    (fun h => hsne (inj s 1 (by simpa using h)))
  rcases transport g (fun b hb => hf b (by simp only [Finset.mem_inter] at hb ⊢; exact hb)) with h | h
  · exact Or.inl (inj g 1 (by simpa using h))
  · exact Or.inr ((inj g s (h.trans hst.symm)) ▸ hs)

theorem partners_across_wall (hirr : IsIrreducible M) {C C' D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {r : B →₀ ℝ} (hw : IsWall χ C C' r)
    {ρ ρ' : W} (h : Partner χ C D ρ) (h' : Partner χ C' D ρ') :
    ρ' = ρ ∨ IsRootReflection cs r (ρ' * ρ⁻¹) := by
  exact (wall_stabilizer hC hw (partner_quotient_fixes_ridge hirr hD h h')).imp_left
    (fun he => mul_inv_eq_one.mp he)

end HXP6S3Aux
