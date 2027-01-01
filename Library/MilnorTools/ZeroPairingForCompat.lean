/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.BasisFromLinkCycles
public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.EqOfClusterPairings
public import Library.MilnorTools.NonnegOfReducedAppend
public import Library.MilnorTools.NegSimpleCoord
public import Library.MilnorTools.AppendSimpleRootNonneg
public import Library.MilnorTools.TauImageLabels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The order of the clusters, in the crystallographic case

HAND PROOF. Let `W` be finite, irreducible and crystallographic. For an almost positive root `a` let
`l_a` be its vector, and let `β_a(l_b)` be the pairing that decides which facets are joined. For a
cluster `C` let `g^C_a` be the vector with `(l_b, g^C_a) = β_a(l_b)` for `b ∈ C`. For a cluster `C₀`
let `K(C₀)` be the set of the `k ∈ C₀` whose opposite wall, with the positive root `r` as normal
vector, has `(r, l_k) > 0`. The claim `ORD51`: if `g^C_k = l_k` for all `k ∈ K(C₀)`, then `C = C₀`,
or `C₀` is reached from `C` by a chain of exchanges, each with a wall whose positive root `r` has a
positive pairing with the vector that leaves.

(1) There is `w ∈ W` with `(l_b, w l_a) = β_a(l_b)` for `b ∈ C`, `a ∈ C₀` (an earlier theorem), so
`w l_k = l_k` for `k ∈ K(C₀)`. Let `θ` be the vector with `(v, θ) = ∑ v_i`, and write `θ = ∑ c_b
l_b` over `C₀`. For `b ∉ K(C₀)` the pairing with the root of the wall shows `c_b < 0`. By a bound of
an earlier file each coordinate of `w l_b` is at most that of `l_b`. So `wθ - θ` has all coordinates
`≥ 0`. As `w` is an isometry, this is possible only for `wθ = θ`, and `θ` is in the open chamber, so
`w = 1` (`partner_eq_one_of_fixed_K`).

(2) The cluster fan has a strictly convex support function: there are points `p_C` with `(p_C, l_b)
= s_b` for `b ∈ C` and `< s_b` for `b ∉ C` (`support_at_clusters`). For two neighbours `C, D` that
differ by `a ∈ C`, `p_C - p_D = t r` with `t (r, l_a) > 0` (`supports_diff`).

(3) Let `C ≠ C₀` with `w = 1`. Take `b ∈ C₀ ∖ C` and write `l_b` in the vectors of `C`. By (2) some
coefficient, at `a ∈ C`, is negative. Let `D` be the neighbour of `C` opposite to `a`, with the root
`r`. The case `(r, l_a) < 0` is excluded, because then `(r, l_e) ≤ 0` for all `e ∈ C₀`
(`negative_wall_on_fixed`). So `(r, l_a) > 0` and `(r, l_b) < 0`. So the element `w` for `D` is also
`1`: across a wall it stays the same or is multiplied by the reflection of `r`, and the second case
contradicts the bound of the coordinates (`stays_on_wrong_side`). Also the sum of the coordinates of
`p_D` is smaller than that of `p_C` (`upward_to_fixed`).

(4) So among the clusters with `w = 1` that are reached from `C`, one with the smallest sum must be
`C₀` (`order`).

The file also proves inequalities for the pairings: compatible roots `a, b` in this order of the
levels satisfy `(c_w a, l_b) = 0` (`zero_pairing_for_compat`), `(l_a, l_b) ≤ (g^C_a, g^C_b)` for `a
≠ b` (`gram_lower`), and `(g^C_a, l_b) ≤ β_a(l_b)` (`support_pairing`).

FIDELITY. This is a support file for the crystallographic case; `ORD51` is a premise of later
theorems and is proved here. It states no printed result of the paper.
-/

namespace P6DOM

open F1 F16 Classical

attribute [local instance] F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `K(C₀)`: the labels `k` of `C₀` whose opposite wall has `C₀` on its positive side. -/
noncomputable def Kset (χ : Bicolouring cs) (C0 : Finset (B →₀ ℝ)) : Finset (B →₀ ℝ) :=
  C0.filter (fun k => ∃ C ∈ P6V.clusters χ, ∃ r : B →₀ ℝ,
    P6V.IsWall χ C0 C r ∧ k ∉ C ∧ 0 < F16.CoxeterMatrix.geometricForm M r (P6V.lpt χ k))

/-- `g` is the vector `g^C_a`: `(l_b, g) = β_a(l_b)` for every `b ∈ C`. -/
def IsG (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (a g : B →₀ ℝ) : Prop :=
  ∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (P6V.lpt χ b) g = P6V.beta χ a b

/-- Premise (the shadow of (5.1)). -/
def ORD51 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs), ∀ C0 ∈ P6V.clusters χ, ∀ C ∈ P6V.clusters χ,
      (∀ k ∈ Kset χ C0, ∀ g : B →₀ ℝ, IsG χ C k g → P6V.lpt χ k - g = 0) →
      C = C0 ∨ Relation.TransGen
        (fun X Y => X ∈ P6V.clusters χ ∧ Y ∈ P6V.clusters χ ∧ P6LF.flipLT χ X Y) C C0

end P6DOM

namespace HXP6DOMAux

open F16 P6V P6DOM

set_option maxHeartbeats 1800000

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "V" => (B →₀ ℝ)

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "L" => lpt χ

private theorem cluster_of_full_face {C : Finset V} (hC : C ∈ gammaC χ)
    (hcard : C.card = Fintype.card B) : C ∈ clusters χ := by
  apply HXP6S3Aux.mem_clusters_iff.mpr
  exact ⟨hC, fun E hE hCE => Finset.eq_of_subset_of_card_le hCE
    (hcard ▸ (F60.gamma_pure cs χ E hE).1)⟩

private theorem extend_face {S : Finset V} (hS : S ∈ gammaC χ) :
    ∃ D ∈ clusters χ, S ⊆ D := by
  obtain ⟨D, hD, hSD, hcard⟩ := (F60.gamma_pure cs χ S hS).2
  exact ⟨D, cluster_of_full_face hD hcard, hSD⟩

private theorem cluster_labels {C : Finset V} (hC : C ∈ clusters χ) :
    C ⊆ aPos cs :=
  ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).1

private theorem column_data (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) :
    col χ a ≤ χ.order + 1 ∧ a ∈ lev χ (col χ a) := by
  obtain ⟨hp, hal⟩ := HXT41.levIdx_spec cs hirr χ ha
  rw [HXP6S3Aux.col_eq_at_level hirr hp hal]
  exact ⟨hp, hal⟩

private theorem terminal_iff (hirr : IsIrreducible M) {a : V} (ha : a ∈ aPos cs) :
    SUP1.Terminal χ a ↔ χ.order ≤ col χ a := by
  obtain ⟨hp, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨htop, hlast⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  constructor
  · rintro (hw | hb)
    · have h : a ∈ lev χ χ.order := by rwa [htop]
      rw [HXP6S3Aux.col_eq_at_level hirr (Nat.le_succ _) h]
    · have h : a ∈ lev χ (χ.order + 1) := by rwa [hlast]
      rw [HXP6S3Aux.col_eq_at_level hirr le_rfl h]
      omega
  · intro h
    rcases (show col χ a = χ.order ∨ col χ a = χ.order + 1 by omega) with he | he
    · exact Or.inl (by rwa [he, htop] at hal)
    · exact Or.inr (by rwa [he, hlast] at hal)

private theorem exists_g (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a : V} (ha : a ∈ aPos cs) :
    ∃ g : V, IsG χ C a g := by
  obtain ⟨D, hD, haD⟩ := extend_face (F44.Vert.singleton_mem_gammaC cs χ ha)
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
  exact ⟨σ w (L a), fun b hb => hw b hb a (haD (Finset.mem_singleton_self a))⟩

private theorem g_unique (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) {a u v : V} (hu : IsG χ C a u) (hv : IsG χ C a v) : u = v :=
  HXP6JUAux.eq_of_cluster_pairings hirr hC fun b hb => (hu b hb).trans (hv b hb).symm

private theorem sub_pairing (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) {b : V} (hb : b ∈ C) :
    G (L a - g) (L b) =
      if SUP1.Terminal χ a then 0 else min 0 (G (σ (χ.prod false) a) (L b)) := by
  classical
  have h := SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b (cluster_labels hC hb)
  rw [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm g, hg b hb, h]
  by_cases ht : SUP1.Terminal χ a
  · simp [ht]
  · simp only [ite_eq_right ht]
    by_cases hp : 0 ≤ G (σ (χ.prod false) a) (L b)
    · rw [max_eq_left (neg_nonpos.mpr hp), min_eq_left hp]
      ring
    · have hn := le_of_not_ge hp
      rw [max_eq_right (neg_nonneg.mpr hn), min_eq_right hn]
      ring

private theorem g_le_label (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ aPos cs)
    (hg : IsG χ C a g) (i : B) : g i ≤ L a i := by
  by_cases ht : SUP1.Terminal χ a
  · have he : L a - g = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro b hb
      rw [sub_pairing hirr hcr hC ha hg hb, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    rw [sub_eq_zero.mp he]
  · have h := P6BND.unitProof_P6BND B W M cs hirr hcr χ C hC a ha
      (fun hw => ht (Or.inl hw)) (fun hb => ht (Or.inr hb)) g hg i
    exact sub_nonneg.mp h.1

private theorem zero_pairing_for_compat (hirr : IsIrreducible M)
    {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hcol : col χ a ≤ col χ b)
    (h : Compat χ a b) : G (σ (χ.prod false) a) (L b) = 0 := by
  obtain ⟨hq, hbl⟩ := column_data hirr hb
  obtain ⟨_, hal⟩ := column_data hirr ha
  rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
  exact (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hcol hq hal hbl).mp h

private theorem g_eq_label_of_mem (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a g : V} (ha : a ∈ C) (hg : IsG χ C a g) :
    g = L a := by
  have hapos := cluster_labels hC ha
  symm
  apply sub_eq_zero.mp
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [sub_pairing hirr hcr hC hapos hg hb, map_zero, LinearMap.zero_apply]
  by_cases ht : SUP1.Terminal χ a
  · simp [ht]
  rw [ite_eq_right ht, min_eq_left_iff]
  obtain ⟨hq, hbl⟩ := column_data hirr (cluster_labels hC hb)
  obtain ⟨_, hal⟩ := column_data hirr hapos
  by_cases hnear : col χ b ≤ col χ a + 1
  · rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
    exact (HXSUP1Aux.pairing_sign hirr hal hbl (Nat.lt_of_not_ge ((terminal_iff hirr hapos).not.mp ht)) hq).1 hnear
  · exact (zero_pairing_for_compat hirr hapos (cluster_labels hC hb) (by omega)
      (((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2
        a ha b hb (by intro he; subst b; omega))).ge

private theorem wall_at_label {C : Finset V} (hC : C ∈ clusters χ) {a : V} (ha : a ∈ C) :
    ∃ D ∈ clusters χ, ∃ r : V, IsWall χ C D r ∧ C \ D = {a} := by
  classical
  have hface := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have hcard := HXP6S3Aux.card_of_mem_clusters hC
  let S := C.erase a
  have hS : S ∈ gammaC χ :=
    (F16.CpfApi.gammaC_isComplex cs χ).2 C hface S (Finset.erase_subset a C)
  have hScard : S.card + 1 = Fintype.card B := by
    dsimp [S]
    have he := Finset.card_erase_of_mem ha
    have hp := Finset.card_pos.mpr (show C.Nonempty from ⟨a, ha⟩)
    omega
  let U := (gammaC χ).filter (fun E => S ⊆ E ∧ E.card = Fintype.card B)
  have hU : U.card = 2 := by
    dsimp only [U]
    convert F60.gamma_ridge2 cs χ S hS hScard using 2
  have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hface, Finset.erase_subset a C, hcard⟩
  have hE : (U.erase C).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hCU, hU]
    decide
  obtain ⟨D, hD⟩ := hE
  obtain ⟨hDC, hDU⟩ := Finset.mem_erase.mp hD
  obtain ⟨hDF, hSD, hDc⟩ := Finset.mem_filter.mp hDU
  have haD : a ∉ D := by
    intro haD
    apply hDC
    symm
    apply Finset.eq_of_subset_of_card_le _ (hDc.trans hcard.symm).le
    rw [← Finset.insert_erase ha]
    exact Finset.insert_subset haD hSD
  have hcap : C ∩ D = S := by
    ext b
    rw [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hbC, hbD⟩ => ⟨fun he => haD (he ▸ hbD), hbC⟩,
      fun ⟨hne, hbC⟩ => ⟨hbC, hSD (Finset.mem_erase.mpr ⟨hne, hbC⟩)⟩⟩
  have hoff : C \ D = {a} := by
    ext b
    rw [Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hbC, hbD⟩
      exact by_contra fun hne => hbD (hSD (Finset.mem_erase.mpr ⟨hne, hbC⟩))
    · rintro rfl
      exact ⟨ha, haD⟩
  obtain ⟨t, ht, hfix⟩ := (F60.cluster_stab cs χ C hface hcard).2 a ha
  let u := χ.prod false
  obtain ⟨r, ⟨hr, hrt⟩, _⟩ :=
    (F16.Glue.rootReflection_bijective cs).2 (u * t * u⁻¹) (ht.conj u)
  refine ⟨D, cluster_of_full_face hDF hDc, r, ⟨hDC.symm, ?_, hr, ?_⟩, hoff⟩
  · calc
      (C ∩ D).card + 1 = S.card + 1 := congrArg (fun E : Finset V => E.card + 1) hcap
      _ = C.card := hScard.trans hcard.symm
  · intro b hb
    have hbe : b ∈ C.erase a := by
      change b ∈ S
      rw [← hcap]
      exact hb
    have hx := (hfix t).2 (Or.inr rfl) b hbe
    have hfb : σ (u * t * u⁻¹) (L b) = L b := by
      change σ (u * t * u⁻¹) (σ u (xv χ b)) = _
      simp only [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply, hx]
      rfl
    obtain ⟨w, i, hir, he⟩ := hrt
    rw [he, Glue.geometricRepresentation_conj_apply, hir, sub_eq_self] at hfb
    have hre := Glue.root_ne_zero cs hr.1
    exact (Glue.geometricForm_comm _ _).trans
      ((mul_eq_zero.mp ((smul_eq_zero.mp hfb).resolve_right hre)).resolve_left (by norm_num))

private theorem root_exchange {r : V} {w : W} (h : IsRootReflection cs r w) (v : V) :
    σ w v = v - (2 * G r v) • r := by
  obtain ⟨z, i, hi, rfl⟩ := h
  rw [Glue.geometricRepresentation_conj_apply, hi]

private theorem wall_root_ne {r : V} (hr : r ∈ positiveRoots cs) :
    ∃ i : B, 0 < r i := by
  by_contra! h
  exact Glue.root_ne_zero cs hr.1 (Finsupp.ext fun i => le_antisymm (h i) (hr.2 i))

private theorem sum_pairing (x : V) (S : Finset V) (c : V → ℝ) :
    G x (∑ b ∈ S, c b • L b) = ∑ b ∈ S, c b * G x (L b) := by
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem cluster_expansion (hirr : IsIrreducible M) {C : Finset V}
    (hC : C ∈ clusters χ) (v : V) :
    ∃ c : V → ℝ, v = ∑ b ∈ C, c b • L b := by
  have hm : v ∈ Submodule.span ℝ (Set.range (fun b : C => L b)) := by
    rw [HXP6JUAux.span_lpt_of_cluster hirr hC]
    exact Submodule.mem_top
  have hm' : v ∈ Submodule.span ℝ (L '' (C : Set V)) := by
    rwa [Set.image_eq_range]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hm'
  exact ⟨c, hc.symm⟩

private theorem single_wall_pair (hirr : IsIrreducible M) {C D : Finset V}
    (hC : C ∈ clusters χ) {p r : V} (hr : IsWall χ C D r) (hp : C \ D = {p}) :
    G r (L p) ≠ 0 := by
  intro hz
  apply Glue.root_ne_zero cs hr.2.2.1.1
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  rw [map_zero, LinearMap.zero_apply]
  by_cases hbD : b ∈ D
  · exact (Glue.geometricForm_comm _ _).trans (hr.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbD⟩))
  · have he : b = p := Finset.mem_singleton.mp (hp ▸ Finset.mem_sdiff.mpr ⟨hb, hbD⟩)
    rwa [he]

private theorem coeff_wall_pair {C D : Finset V} {p r : V}
    (hr : IsWall χ C D r) (hp : C \ D = {p}) (c : V → ℝ) (v : V)
    (hv : v = ∑ b ∈ C, c b • L b) : G r v = c p * G r (L p) := by
  have hpC : p ∈ C := (Finset.mem_sdiff.mp (hp.symm ▸ Finset.mem_singleton_self p)).1
  rw [hv, sum_pairing, Finset.sum_eq_single_of_mem p hpC]
  intro b hb hbp
  have hbD : b ∈ D := by
    by_contra hn
    exact hbp (Finset.mem_singleton.mp (hp ▸ Finset.mem_sdiff.mpr ⟨hb, hn⟩))
  rw [Glue.geometricForm_comm r, hr.2.2.2 b (Finset.mem_inter.mpr ⟨hb, hbD⟩), mul_zero]

private theorem partner_eq_one_of_fixed_K (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {w : W}
    (hw : Partner χ C D w)
    (hfix : ∀ k ∈ Kset χ D, ∀ g : V, IsG χ C k g → L k - g = 0) :
    w = 1 := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  let θ : V := ∑ i, ω i
  have hθ (v : V) : G v θ = ∑ i, v i := by
    simp only [θ, map_sum, F44.Orth.form_weight hω]
  obtain ⟨c, hc⟩ := cluster_expansion hirr hD θ
  have hneg {b : V} (hb : b ∈ D) (hbK : b ∉ Kset χ D) : c b < 0 := by
    obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hD hb
    have hbE := (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self b)).2
    have hnr : G r (L b) < 0 := by
      apply lt_of_le_of_ne _ (single_wall_pair hirr hD hr hoff)
      exact le_of_not_gt fun h => hbK (Finset.mem_filter.mpr ⟨hb, E, hE, r, hr, hbE, h⟩)
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    have hpos : 0 < G r θ := by
      rw [hθ]
      exact Finset.sum_pos' (fun j _ => hr.2.2.1.2 j) ⟨i, Finset.mem_univ _, hi⟩
    rw [coeff_wall_pair hr hoff c θ hc] at hpos
    exact neg_of_mul_pos_left hpos hnr.le
  have hfixed {b : V} (hb : b ∈ D) (hbK : b ∈ Kset χ D) : σ w (L b) = L b :=
    (sub_eq_zero.mp (hfix b hbK _ (fun a ha => hw a ha b hb))).symm
  have hd (i : B) : (σ w θ - θ) i =
      ∑ b ∈ D, c b * (σ w (L b) i - L b i) := by
    have he := congrArg (σ w) hc
    simp only [map_sum, map_smul] at he
    rw [Finsupp.sub_apply, he, hc, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
      ← Finset.sum_sub_distrib]
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_sub]
  have hterm {b : V} (hb : b ∈ D) (i : B) : 0 ≤ c b * (σ w (L b) i - L b i) := by
    by_cases hbK : b ∈ Kset χ D
    · rw [hfixed hb hbK, sub_self, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos (hneg hb hbK).le
        (sub_nonpos.mpr (g_le_label hirr hcr hC (cluster_labels hD hb) (fun a ha => hw a ha b hb) i))
  have hd0 : σ w θ - θ = 0 := by
    by_contra hn
    have hnonneg (i : B) : 0 ≤ (σ w θ - θ) i := by
      rw [hd]
      exact Finset.sum_nonneg fun b hb => hterm hb i
    have hn' : ∃ i, 0 < (σ w θ - θ) i := by
      by_contra! h
      exact hn (Finsupp.ext fun i => le_antisymm (h i) (hnonneg i))
    have hp : 0 < G (σ w θ - θ) θ := by
      rw [hθ]
      obtain ⟨i, hi⟩ := hn'
      exact Finset.sum_pos' (fun j _ => hnonneg j) ⟨i, Finset.mem_univ _, hi⟩
    have hsq := Glue.geometricForm_pos cs _ hn
    have hnorm := Glue.geometricForm_geometricRepresentation cs w θ θ
    rw [map_sub, LinearMap.sub_apply] at hp
    simp only [map_sub, LinearMap.sub_apply, Glue.geometricForm_comm θ (σ w θ)] at hsq
    linarith
  apply HXP6JUAux.eq_of_action_on_cluster hirr hD
  intro b hb
  rw [Glue.geometricRepresentation_one_apply]
  by_cases hbK : b ∈ Kset χ D
  · exact hfixed hb hbK
  · ext i
    have hs := hd i
    rw [hd0, Finsupp.zero_apply] at hs
    have ht := Finset.single_le_sum (f := fun v => c v * (σ w (L v) i - L v i))
      (fun v hv => hterm hv i) hb
    rw [← hs] at ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm ht (hterm hb i))).resolve_left (hneg hb hbK).ne)

private theorem terminal_weight {b : V} (hb : SUP1.Terminal χ b) :
    ∃ i : B, ∀ v : V, G v (L b) = -(v i / 2) := by
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  suffices hl : ∃ i : B, L b = -( (1 / 2 : ℝ) • ω i) by
    obtain ⟨i, hi⟩ := hl
    refine ⟨i, fun v => ?_⟩
    rw [hi, map_neg, map_smul, smul_eq_mul, F44.Orth.form_weight hω]
    ring
  rcases hb with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have hp : HXT84.posRoot cs χ 0 i = -simpleRoot i := by
      change σ (χ.prod false) (simpleRoot i) = _
      rw [F72.Prim.prod_eq_prodOn_univ]
      exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ i) hi
    have hx := HXT84.xv_posRoot cs χ ω hω 0 (t := i) (by simpa using hi)
    rw [hp, F44.Orth.xv_neg] at hx
    refine ⟨i, ?_⟩
    rw [lpt, neg_eq_iff_eq_neg.mp hx, map_neg, map_smul, ← Glue.geometricRepresentation_mul_apply]
    change -((1 / 2 : ℝ) • σ (χ.prod false * χ.prod false) (ω i)) = _
    rw [F44.Bridge.prod_mul_self, Glue.geometricRepresentation_one_apply]
  · have hg : HXT84.gLev χ 1 = 1 := F44.Bridge.prod_mul_self cs χ false
    have hp : HXT84.posRoot cs χ 1 i = simpleRoot i := by
      change σ (HXT84.gLev χ 1) (simpleRoot i) = _
      rw [hg, Glue.geometricRepresentation_one_apply]
    have hx := HXT84.xv_posRoot cs χ ω hω 1 (t := i) (by simpa using hi)
    rw [hp, hg, Glue.geometricRepresentation_one_apply] at hx
    refine ⟨i, ?_⟩
    rw [lpt, F44.Orth.xv_neg, hx, map_neg, map_smul, F44.Orth.prod_weight_ne cs χ hω (by simp [hi])]

private theorem compat_of_near (hirr : IsIrreducible M)
    {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ a ≤ col χ b) (hclose : col χ b ≤ col χ a + 1) : Compat χ a b := by
  obtain ⟨hp, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
  apply (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hle hq hal hbl).mpr
  by_cases hs : col χ a = col χ b
  · obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
    obtain ⟨i, _, hia⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp a).mp hal
    obtain ⟨j, hj, hjb⟩ := (HXT84.lev_iff_posRoot cs hirr χ hq b).mp hbl
    have hij : i ≠ j := by
      rintro rfl
      exact hne (hia.trans ((congrArg (fun p => HXT84.posRoot cs χ p i) hs).trans hjb.symm))
    rw [hia, hjb, HXT84.form_xv_posRoot_root cs χ ω hω hle i hj, hs]
    have he (n : ℕ) : HXT84.rhoProd cs χ n n = 1 := by
      simp [HXT84.rhoProd, HXT84.blockWord, cs.wordProd_nil]
    rw [he, Glue.geometricRepresentation_one_apply, hω j i]
    simp [hij]
  · by_cases ht : SUP1.Terminal χ a
    · have hacol := (terminal_iff hirr ha).mp ht
      have hap : col χ a = χ.order := by omega
      have hbp : col χ b = χ.order + 1 := by omega
      obtain ⟨htop, hlast⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
      rw [hap, htop] at hal
      rw [hbp, hlast] at hbl
      obtain ⟨i, hi, rfl⟩ := hal
      obtain ⟨j, hj, rfl⟩ := hbl
      have hij : i ≠ j := fun he => by simp [← he, hi] at hj
      have hpw : σ (χ.prod false) (simpleRoot i) = -simpleRoot i := by
        rw [F72.Prim.prod_eq_prodOn_univ]
        exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ i) hi
      obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
      have hg : HXT84.gLev χ 1 = 1 := F44.Bridge.prod_mul_self cs χ false
      have hpj : HXT84.posRoot cs χ 1 j = simpleRoot j := by
        change σ (HXT84.gLev χ 1) (simpleRoot j) = _
        rw [hg, Glue.geometricRepresentation_one_apply]
      have hx := HXT84.xv_posRoot cs χ ω hω 1 (t := j) (by simpa using hj)
      rw [hpj, hg, Glue.geometricRepresentation_one_apply] at hx
      have hl : L (-simpleRoot j) = -((1 / 2 : ℝ) • ω j) := by
        rw [lpt, F44.Orth.xv_neg, hx, map_neg, map_smul, F44.Orth.prod_weight_ne cs χ hω (by simp [hj])]
      calc
        G (xv χ (-simpleRoot j)) (simpleRoot i) =
            G (L (-simpleRoot j)) (σ (χ.prod false) (simpleRoot i)) :=
          (Glue.geometricForm_geometricRepresentation cs _ _ _).symm
        _ = 0 := by
          rw [hl, hpw]
          simp only [map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [Glue.geometricForm_comm (ω j), hω j i, ite_eq_right hij, mul_zero, neg_zero, neg_zero]
    · have ht' := Nat.lt_of_not_ge (fun h => ht ((terminal_iff hirr ha).mpr h))
      obtain ⟨hn, hp⟩ := HXSUP1Aux.pairing_sign hirr hal hbl ht' hq
      exact le_antisymm (hp (by omega)) (hn hclose)

private theorem compat_of_equal_beta (hirr : IsIrreducible M)
    (hcr : IsCryst M) {a b : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (hne : a ≠ b)
    (hle : col χ a ≤ col χ b) (he : beta χ a b = G (L a) (L b)) : Compat χ a b := by
  by_cases hclose : col χ b ≤ col χ a + 1
  · exact compat_of_near hirr ha hb hne hle hclose
  obtain ⟨_, hal⟩ := column_data (χ := χ) hirr ha
  obtain ⟨hq, hbl⟩ := column_data (χ := χ) hirr hb
  have hlt : col χ a < χ.order := by omega
  have ht : ¬ SUP1.Terminal χ a := fun h => (not_le_of_gt hlt) ((terminal_iff hirr ha).mp h)
  have hc := SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b hb
  rw [he, ite_eq_right ht] at hc
  have hh : G (xv χ b) a = G (σ (χ.prod false) a) (L b) := by
    rw [lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm a]
  have hn := (HXSUP1Aux.pairing_sign hirr hal hbl hlt hq).2 (by omega)
  apply (F48.EdgeAux.compat_iff_form cs χ (F72.Rot.levelsL1_of cs hirr χ)
    (F49.compat_c1 cs χ) hle hq hal hbl).mpr
  rw [← hh, max_eq_right (neg_nonneg.mpr hn)] at hc
  linarith

private theorem gram_lower_of_order (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b g h : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hle : col χ a ≤ col χ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
    G (L a) (L b) ≤ G g h := by
  by_cases ht : SUP1.Terminal χ b
  · have he : L b - h = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro d hd
      rw [sub_pairing hirr hcr hC hb hh hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    obtain ⟨i, hi⟩ := terminal_weight ht
    rw [← sub_eq_zero.mp he, hi, hi]
    have hle' := g_le_label hirr hcr hC ha hg i
    linarith
  by_cases hnear : col χ b ≤ col χ a + 1
  · have hac := compat_of_near hirr ha hb hne hle hnear
    have hface : ({a, b} : Finset V) ∈ gammaC χ := by
      apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
      constructor
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · simpa [hx, hy] using hac
        · simpa [hx, hy] using ((F49.compat_c1 cs χ).1 a ha b hb).mp hac
        · exact (hxy (hx.trans hy.symm)).elim
    obtain ⟨D, hD, hsub⟩ := extend_face hface
    obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hD
    rw [g_unique hirr hC hg (fun d hd => hw d hd a (hsub (by simp))),
      g_unique hirr hC hh (fun d hd => hw d hd b (hsub (by simp))),
      Glue.geometricForm_geometricRepresentation]
  · have hlt : col χ b < χ.order := Nat.lt_of_not_ge
      (fun hb' => ht ((terminal_iff hirr hb).mpr hb'))
    exact (P6GRAM.unitProof_P6GRAM B W M cs hirr hcr χ C hC a ha b hb (by omega) (by omega) g h hg hh).1

private theorem gram_lower (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b g h : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hne : a ≠ b) (hg : IsG χ C a g) (hh : IsG χ C b h) :
    G (L a) (L b) ≤ G g h := by
  rcases le_total (col χ a) (col χ b) with hle | hle
  · exact gram_lower_of_order hirr hcr hC ha hb hne hle hg hh
  · rw [Glue.geometricForm_comm (L a), Glue.geometricForm_comm g]
    exact gram_lower_of_order hirr hcr hC hb ha hne.symm hle hh hg

private theorem support_at_clusters (hirr : IsIrreducible M) (χ : Bicolouring cs) :
    ∃ (p : Finset V → V) (s : V → ℝ), ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (lpt χ b) = s b) ∧ (b ∉ C → G (p C) (lpt χ b) < s b) := by
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  obtain ⟨p, s, hs⟩ := HXORDFAux.support_points Q
  let point (C : Finset V) : V := if h : C ∈ gammaC χ then p ⟨C, h⟩ else 0
  refine ⟨point, s, fun C hC b hb => ?_⟩
  have hf := (HXP6S3Aux.mem_clusters_iff.mp hC).1
  have h := hs ⟨C, hf⟩ b hb
  change (b ∈ C → G (p ⟨C, hf⟩) (lpt χ b) = s b) ∧
    (b ∉ C → G (p ⟨C, hf⟩) (lpt χ b) < s b) at h
  simpa only [point, dite_eq_left hf] using h

private theorem exchange_labels {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : V} (hr : IsWall χ C D r) (ha : C \ D = {a}) :
    ∃ b : V, D \ C = {b} ∧ ¬ Compat χ a b := by
  have h₁ := Finset.card_sdiff_add_card_inter D C
  have h₂ := HXP6S3Aux.card_of_mem_clusters hC
  have h₃ := HXP6S3Aux.card_of_mem_clusters hD
  rw [Finset.inter_comm D C] at h₁
  have hcap : (C ∩ D).card + 1 = C.card := hr.2.1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show (D \ C).card = 1 by omega)
  have ha' := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  have hne : a ≠ b := fun he => ha'.2 (he ▸ hb'.1)
  refine ⟨b, hb, fun hc => ?_⟩
  have hface : insert b C ∈ gammaC χ := by
    apply (F16.CpfApi.mem_gammaC_iff χ _).mpr
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact cluster_labels hD hb'.1
      · exact cluster_labels hC ht
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxb | hx <;> rcases Finset.mem_insert.mp hy with hyb | hy
      · exact (hxy (hxb.trans hyb.symm)).elim
      · subst x
        by_cases hyD : y ∈ D
        · exact ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2 _ hb'.1 _ hyD hxy
        · have he : y = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hy, hyD⟩)
          subst y
          exact ((F49.compat_c1 cs χ).1 a (cluster_labels hC ha'.1) b (cluster_labels hD hb'.1)).mp hc
      · subst y
        by_cases hxD : x ∈ D
        · exact ((F16.CpfApi.mem_gammaC_iff χ D).mp (HXP6S3Aux.mem_clusters_iff.mp hD).1).2 _ hxD _ hb'.1 hxy
        · have he : x = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hx, hxD⟩)
          rwa [he]
      · exact ((F16.CpfApi.mem_gammaC_iff χ C).mp (HXP6S3Aux.mem_clusters_iff.mp hC).1).2 _ hx _ hy hxy
  exact hb'.2 (((HXP6S3Aux.mem_clusters_iff.mp hC).2 _ hface (Finset.subset_insert b C)) ▸ Finset.mem_insert_self b C)

private theorem wall_symm {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {r : V} (hr : IsWall χ C D r) : IsWall χ D C r := by
  refine ⟨hr.1.symm, ?_, hr.2.2.1, fun b hb => hr.2.2.2 b ?_⟩
  · simpa only [Finset.inter_comm C D, HXP6S3Aux.card_of_mem_clusters hC,
      HXP6S3Aux.card_of_mem_clusters hD] using hr.2.1
  · obtain ⟨hbD, hbC⟩ := Finset.mem_inter.mp hb
    exact Finset.mem_inter.mpr ⟨hbC, hbD⟩

private theorem supports_diff (hirr : IsIrreducible M) {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : V} (hw : IsWall χ C D r) (ha : C \ D = {a}) :
    ∃ t : ℝ, p C - p D = t • r ∧ 0 < t * G r (L a) := by
  obtain ⟨haC, haD⟩ := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have haP := cluster_labels hC haC
  have hp : 0 < G (p C - p D) (L a) := by
    rw [map_sub, LinearMap.sub_apply, (hs C hC a haP).1 haC]
    exact sub_pos.mpr ((hs D hD a haP).2 haD)
  have hn := single_wall_pair hirr hC hw ha
  let t := G (p C - p D) (L a) / G r (L a)
  have ht : t * G r (L a) = G (p C - p D) (L a) := div_mul_cancel₀ _ hn
  refine ⟨t, HXP6S3Aux.eq_of_cluster_pairings hirr hC ?_, ht ▸ hp⟩
  intro b hb
  by_cases hbD : b ∈ D
  · have hbP := cluster_labels hC hb
    rw [map_sub, LinearMap.sub_apply, (hs C hC b hbP).1 hb, (hs D hD b hbP).1 hbD,
      map_smul, LinearMap.smul_apply, Glue.geometricForm_comm r, hw.2.2.2 b
        (Finset.mem_inter.mpr ⟨hb, hbD⟩), smul_zero, sub_self]
  · have he := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hb, hbD⟩)
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, ht]

private theorem across_for_face (hirr : IsIrreducible M) {C D E : Finset V}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {r : V} (hw : IsWall χ C D r) :
    ∃ u v : W, Partner χ C E u ∧ Partner χ D E v ∧
      (v = u ∨ ∀ b : V, σ v b = σ u b - (2 * G r (σ u b)) • r) := by
  obtain ⟨u, hu⟩ := HXP6S3Aux.partner_exists hirr hC hE
  obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hD hE
  refine ⟨u, v, hu, hv, (HXP6S3Aux.partners_across_wall hirr hC hE hw hu hv).imp_right ?_⟩
  intro h b
  have he : σ (v * u⁻¹) (σ u b) = σ v b := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply]
  rw [← he, root_exchange h]

private theorem stays_on_wrong_side (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D E : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {r : V} (hw : IsWall χ C D r) (hu : Partner χ C E 1) {b : V} (hb : b ∈ E)
    (hneg : G r (L b) < 0) : Partner χ D E 1 := by
  obtain ⟨v, hv⟩ := HXP6S3Aux.partner_exists hirr hD hE
  rcases HXP6S3Aux.partners_across_wall hirr hC hE hw hu hv with he | hr
  · exact he ▸ hv
  · have hr' : IsRootReflection cs r v := by simpa using hr
    obtain ⟨i, hi⟩ := wall_root_ne hw.2.2.1
    have hle := g_le_label hirr hcr hD (cluster_labels hE hb) (fun a ha => hv a ha b hb) i
    rw [root_exchange hr', Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hle
    nlinarith [mul_neg_of_neg_of_pos hneg hi]

private theorem identity_partner_self (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) : Partner χ C C 1 := by
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hC
  intro b hb a ha
  have he := g_eq_label_of_mem hirr hcr hC ha (fun d hd => hw d hd a ha)
  rw [Glue.geometricRepresentation_one_apply, ← he]
  exact hw b hb a ha

private theorem crossing_changes_outgoing (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C D : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ)
    {a r : V} (hr : IsWall χ C D r) (ha : C \ D = {a})
    (hbN : ∀ b ∈ D \ C, G r (L b) < 0) :
    IsG χ D a (L a - (2 * G r (L a)) • r) := by
  obtain ⟨b, hb, hnc⟩ := exchange_labels hC hD hr ha
  have ha' := Finset.mem_sdiff.mp (ha.symm ▸ Finset.mem_singleton_self a)
  have hb' := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  have hne : a ≠ b := fun he => ha'.2 (he ▸ hb'.1)
  have hstay := stays_on_wrong_side hirr hcr hD hC hD (wall_symm hC hD hr)
    (identity_partner_self hirr hcr hD) hb'.1 (hbN b (hb.symm ▸ Finset.mem_singleton_self b))
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hD hC
  rcases HXP6S3Aux.partners_across_wall hirr hC hC hr (identity_partner_self hirr hcr hC) hw with h | h
  · exfalso
    apply hnc
    rcases le_total (col χ a) (col χ b) with hc | hc
    · apply compat_of_equal_beta hirr hcr (cluster_labels hC ha'.1) (cluster_labels hD hb'.1) hne hc
      have hh := hw b hb'.1 a ha'.1
      rw [h, Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
      exact hh.symm
    · apply ((F49.compat_c1 cs χ).1 b (cluster_labels hD hb'.1) a (cluster_labels hC ha'.1)).mp
      apply compat_of_equal_beta hirr hcr (cluster_labels hD hb'.1) (cluster_labels hC ha'.1) hne.symm hc
      have hh := hstay a ha'.1 b hb'.1
      rw [Glue.geometricRepresentation_one_apply, Glue.geometricForm_comm] at hh
      exact hh.symm
  · have h' : IsRootReflection cs r w := by simpa using h
    intro d hd
    rw [← root_exchange h']
    exact hw d hd a ha'.1

private theorem negative_wall_on_fixed (hirr : IsIrreducible M) (hcr : IsCryst M)
    {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C D E : Finset V} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) (hE : E ∈ clusters χ)
    {a r : V} (hr : IsWall χ C D r) (ha : C \ D = {a}) (hn : G r (L a) < 0)
    (hfix : Partner χ C E 1) :
    ∀ b ∈ E, G r (L b) ≤ 0 := by
  obtain ⟨b, hb, _⟩ := exchange_labels hC hD hr ha
  obtain ⟨hbD, hbC⟩ := Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)
  obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr ha
  have htN : t < 0 := neg_of_mul_pos_left hta hn.le
  have htb : t * G r (L b) < 0 := by
    have hp : G (p C - p D) (L b) < 0 := by
      rw [map_sub, LinearMap.sub_apply, (hs D hD b (cluster_labels hD hbD)).1 hbD]
      exact sub_neg.mpr ((hs C hC b (cluster_labels hD hbD)).2 hbC)
    simpa only [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] using hp
  have hbP : 0 < G r (L b) := pos_of_mul_neg_right htb htN.le
  have hg := crossing_changes_outgoing hirr hcr hD hC (wall_symm hC hD hr) hb
    (fun d hd => (Finset.mem_singleton.mp (ha ▸ hd)).symm ▸ hn)
  intro d hd
  have hdG : IsG χ C d (L d) := fun x hx => by
    simpa only [Glue.geometricRepresentation_one_apply] using hfix x hx d hd
  have hdb : d ≠ b := by
    rintro rfl
    have he := g_unique hirr hC hdG hg
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    have hei := congrArg (fun v : V => v i) he
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hei
    nlinarith [mul_pos hbP hi]
  have hgL := gram_lower hirr hcr hC (cluster_labels hE hd) (cluster_labels hD hbD) hdb hdG hg
  rw [map_sub, map_smul, smul_eq_mul, Glue.geometricForm_comm (L d) r] at hgL
  exact nonpos_of_mul_nonpos_right
    (show (2 * G r (L b)) * G r (L d) ≤ 0 by linarith only [hgL]) (by positivity)

private theorem upward_to_fixed (hirr : IsIrreducible M) (hcr : IsCryst M)
    {p : Finset V → V} {s : V → ℝ}
    (hs : ∀ C ∈ clusters χ, ∀ b ∈ aPos cs,
      (b ∈ C → G (p C) (L b) = s b) ∧ (b ∉ C → G (p C) (L b) < s b))
    {C E : Finset V} (hC : C ∈ clusters χ) (hE : E ∈ clusters χ)
    (hne : C ≠ E) (hfix : Partner χ C E 1) :
    ∃ D ∈ clusters χ, P6LF.flipLT χ C D ∧ Partner χ D E 1 ∧
      ∑ i, p D i < ∑ i, p C i := by
  have hnot : ¬ E ⊆ C := fun h => hne (Finset.eq_of_subset_of_card_le h
    (by rw [HXP6S3Aux.card_of_mem_clusters hC, HXP6S3Aux.card_of_mem_clusters hE])).symm
  obtain ⟨b, hbE, hbC⟩ := Finset.not_subset.mp hnot
  obtain ⟨c, hc⟩ := cluster_expansion hirr hC (L b)
  have hnegs : ∃ a ∈ C, c a < 0 := by
    by_contra! hn
    have hl : G (p E - p C) (L b) ≤ 0 := by
      rw [hc, sum_pairing]
      apply Finset.sum_nonpos
      intro d hd
      apply mul_nonpos_of_nonneg_of_nonpos (hn d hd)
      rw [map_sub, LinearMap.sub_apply, (hs C hC d (cluster_labels hC hd)).1 hd]
      by_cases hdE : d ∈ E
      · rw [(hs E hE d (cluster_labels hC hd)).1 hdE, sub_self]
      · exact (sub_neg.mpr ((hs E hE d (cluster_labels hC hd)).2 hdE)).le
    rw [map_sub, LinearMap.sub_apply, (hs E hE b (cluster_labels hE hbE)).1 hbE] at hl
    exact (not_lt_of_ge (sub_nonpos.mp hl) ((hs C hC b (cluster_labels hE hbE)).2 hbC))
  obtain ⟨a, ha, hca⟩ := hnegs
  obtain ⟨D, hD, r, hr, hoff⟩ := wall_at_label hC ha
  have hpair := coeff_wall_pair hr hoff c (L b) hc
  have haP : 0 < G r (L a) := by
    rcases lt_or_gt_of_ne (single_wall_pair hirr hC hr hoff) with hn | hp
    · have h := negative_wall_on_fixed hirr hcr hs hC hD hE hr hoff hn hfix b hbE
      rw [hpair] at h
      exact (not_lt_of_ge h (mul_pos_of_neg_of_neg hca hn)).elim
    · exact hp
  have hbN : G r (L b) < 0 := hpair ▸ mul_neg_of_neg_of_pos hca haP
  obtain ⟨t, ht, hta⟩ := supports_diff hirr hs hC hD hr hoff
  have htP := pos_of_mul_pos_left hta haP.le
  refine ⟨D, hD, ⟨r, hr, fun d hd => (Finset.mem_singleton.mp (hoff ▸ hd)).symm ▸ haP⟩,
    stays_on_wrong_side hirr hcr hC hD hE hr hfix hbE hbN, ?_⟩
  have hs' : ∑ i, (p C - p D) i = ∑ i, t * r i := by
    rw [ht]
    simp only [Finsupp.smul_apply, smul_eq_mul]
  simp only [Finsupp.sub_apply, Finset.sum_sub_distrib] at hs'
  have hpos : 0 < ∑ i, t * r i := by
    obtain ⟨i, hi⟩ := wall_root_ne hr.2.2.1
    exact Finset.sum_pos' (fun i _ => mul_nonneg htP.le (hr.2.2.1.2 i))
      ⟨i, Finset.mem_univ _, mul_pos htP hi⟩
  linarith

theorem order : ORD51 := by
  classical
  intro B W _ _ M _ _ cs hirr hcr χ E hE C hC hK
  obtain ⟨w, hw⟩ := HXP6S3Aux.partner_exists hirr hC hE
  have he := partner_eq_one_of_fixed_K hirr hcr hC hE hw hK
  rw [he] at hw
  let R := fun X Y : Finset (B →₀ ℝ) => X ∈ clusters χ ∧ Y ∈ clusters χ ∧ P6LF.flipLT χ X Y
  obtain ⟨p, s, hs⟩ := support_at_clusters hirr χ
  let U := (clusters χ).filter (fun D => Relation.ReflTransGen R C D ∧ Partner χ D E 1)
  have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hC, Relation.ReflTransGen.refl, hw⟩
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image U (fun X => ∑ i, p X i) ⟨C, hCU⟩
  obtain ⟨hXC, hpath, hfix⟩ := Finset.mem_filter.mp hX
  have hXE : X = E := by
    by_contra hne
    obtain ⟨D, hD, hflip, hDfix, hlt⟩ := upward_to_fixed hirr hcr hs hXC hE hne hfix
    have hDU : D ∈ U := Finset.mem_filter.mpr ⟨hD, hpath.tail ⟨hXC, hD, hflip⟩, hDfix⟩
    exact (not_lt_of_ge (hmin D hDU)) hlt
  subst X
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpath with heq | htrans
  · exact Or.inl heq.symm
  · exact Or.inr htrans

private theorem support_pairing (hirr : IsIrreducible M) (hcr : IsCryst M)
    {C : Finset V} (hC : C ∈ clusters χ) {a b g : V} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hg : IsG χ C a g) : G g (L b) ≤ beta χ a b := by
  by_cases ht : SUP1.Terminal χ a
  · have he : L a - g = 0 := by
      apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
      intro d hd
      rw [sub_pairing hirr hcr hC ha hg hd, ite_eq_left ht, map_zero, LinearMap.zero_apply]
    rw [← sub_eq_zero.mp he, SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b hb, ite_eq_left ht, add_zero]
  let Q : F18.CoxFactor :=
    @F18.CoxFactor.mk B inferInstance inferInstance M W inferInstance inferInstance cs χ hirr
  let r := σ (χ.prod false) a
  have hr : r ∈ roots cs := Glue.geometricRepresentation_mem_roots cs _
    (F44.Vert.mem_roots_of_mem_aPos cs ha)
  have hcl : HXRF.IsCluster Q C := (HXP6S3Aux.mem_clusters_iff.mp hC)
  have hcharts : HXRF.U09pAux.ClusterInterpolation Q := by
    intro E hE f
    have hEc : E ∈ clusters χ := HXP6S3Aux.mem_clusters_iff.mpr hE
    have hbase := HXP6JUAux.lpt_linearIndependent_of_face hirr hE.1
    let bas : Module.Basis E ℝ V :=
      Module.Basis.mk hbase (HXP6JUAux.span_lpt_of_cluster hirr hEc).ge
    refine ⟨bas.constr ℝ (fun d => f d), fun d hd => ?_⟩
    change bas.constr ℝ (fun d : E => f d) (L d) = f d
    rw [← show bas ⟨d, hd⟩ = L d from Module.Basis.mk_apply _ _ _, Module.Basis.constr_basis]
  obtain ⟨l, hl, hle⟩ := HXRF.U09pAux.supporting_forms Q (HXRF.unitProof_ConvAll Q)
    (R := {r}) (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hr) hcharts
    (HXRF.U09pAux.directedGalleries Q) C hcl
  have hform (d : V) : HXRF.U09pAux.rayCost Q {r} d = |G r (L d)| := by
    simp only [HXRF.U09pAux.rayCost, Finset.sum_singleton]
    exact congrArg abs (Glue.geometricForm_comm _ _)
  have habs (v : ℝ) : 2 * max 0 (-v) + v = |v| := by
    rcases le_total 0 v with hp | hn
    · rw [max_eq_left (neg_nonpos.mpr hp), abs_of_nonneg hp]
      ring
    · rw [max_eq_right (neg_nonneg.mpr hn), abs_of_nonpos hn]
      ring
  let m := (2 : ℝ) • (G g - G (L a)) + G r
  have hm : m = l := by
    apply LinearMap.ext_on_range (HXP6JUAux.span_lpt_of_cluster hirr hC)
    intro d
    have he := hg d.val d.property
    rw [SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha d.val (cluster_labels hC d.property),
      ite_eq_right ht] at he
    have hh := hl d.val d.property
    change l (L d.val) = _ at hh
    rw [hform] at hh
    simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Glue.geometricForm_comm g, he, hh]
    change 2 * (G (L a) (L d.val) + max 0 (-G r (L d.val)) - G (L a) (L d.val)) +
      G r (L d.val) = |G r (L d.val)|
    linarith [habs (G r (L d.val))]
  have he := hle b hb
  change l (L b) ≤ _ at he
  rw [hform, ← hm] at he
  simp only [m, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at he
  rw [SUP1.unitProof_SUP1 B W M cs hirr hcr χ a ha b hb, ite_eq_right ht]
  linarith [habs (G r (L b))]

private theorem K_wall (χ : Bicolouring cs) {C : Finset V} {k : V} (hk : k ∈ Kset χ C) :
    ∃ D ∈ clusters χ, ∃ r : V, IsWall χ C D r ∧ C \ D = {k} ∧ 0 < G r (lpt χ k) := by
  obtain ⟨hkC, D, hD, r, hr, hkD, hpos⟩ := Finset.mem_filter.mp hk
  have hcard := Finset.card_sdiff_add_card_inter C D
  have hcard' := hr.2.1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (C \ D).card = 1 by omega)
  have he : k = a := Finset.mem_singleton.mp (ha ▸ Finset.mem_sdiff.mpr ⟨hkC, hkD⟩)
  exact ⟨D, hD, r, hr, he ▸ ha, hpos⟩

private theorem incoming_at_nonK (hirr : IsIrreducible M)
    {X : Finset V} (hX : X ∈ clusters χ) {b : V} (hb : b ∈ X) (hbK : b ∉ Kset χ X) :
    ∃ E ∈ clusters χ, ∃ r : V, IsWall χ E X r ∧ X \ E = {b} ∧
      G r (L b) < 0 ∧ ∀ c ∈ E \ X, 0 < G r (L c) := by
  obtain ⟨E, hE, r, hr, hoff⟩ := wall_at_label hX hb
  have hbE := (Finset.mem_sdiff.mp (hoff.symm ▸ Finset.mem_singleton_self b)).2
  have hn : G r (L b) < 0 := by
    apply lt_of_le_of_ne _ (single_wall_pair hirr hX hr hoff)
    exact le_of_not_gt fun h => hbK (Finset.mem_filter.mpr ⟨hb, E, hE, r, hr, hbE, h⟩)
  obtain ⟨p, s, hp⟩ := support_at_clusters hirr χ
  obtain ⟨t, ht, htp⟩ := supports_diff hirr hp hX hE hr hoff
  refine ⟨E, hE, r, wall_symm hX hE hr, hoff, hn, ?_⟩
  intro c hc
  obtain ⟨hcE, hcX⟩ := Finset.mem_sdiff.mp hc
  have hP := cluster_labels hE hcE
  have hlt : G (p X - p E) (L c) < 0 := by
    rw [map_sub, LinearMap.sub_apply, (hp E hE c hP).1 hcE]
    exact sub_neg.mpr ((hp X hX c hP).2 hcX)
  rw [ht, map_smul, LinearMap.smul_apply, smul_eq_mul] at hlt
  exact pos_of_mul_neg_right hlt (neg_of_mul_pos_left htp hn.le).le

end HXP6DOMAux
