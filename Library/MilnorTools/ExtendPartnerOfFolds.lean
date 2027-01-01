/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LptLinearIndependentOfFace

@[expose] public section

/-!
# Partners of clusters from the word of a cluster, and a cycle from an orientation

HAND PROOF. A partner of two clusters `C`, `D` is a group element whose pairings between the points of `C` and `D` are the numbers `beta`.

(1) `cluster_word_coordinates`: the roots of level `p` are the images of simple roots under the alternating products `g_p` of the colour products, and their
vectors `xv` are the images of half the fundamental weights. The labels of a cluster are the images of the weights under the kept products, and the kept product
of a whole cluster is the longest element `w₀`.

(2) `window_subwords`: on a window of at least 2 and at most `h` levels the kept product is a subword of a reduced word, so it is below the full product in
Bruhat order. The complementary subword gives a bound from the other side.

(3) `weight_pairing_bruhat_step`: the pairing of `ω_i` with `w ω_j` does not increase along a Bruhat step, because the difference is a product of two numbers `≥
0`. So the pairing for the kept product is between two explicit values (`window_pairing_bounds`). If the root pairing at the end of the window is 0, the two
values are equal (`window_pairing_of_perp`).

(4) `cluster_gram_pairing`: for compatible `e`, `f` the labels have the same pairing as the vectors `xv e`, `xv f`. Windows of length at least 2 are done by
(3), the shorter ones by cases.

(5) `partner_exists`: the clusters are joined by flips, a cluster spans the space, and its flips are reflections. So by the library theorem on labels, (4) gives
one element that takes the labels of `D` for the one cluster to those for the other. Its conjugate by the white product is a partner. It is unique, because the
points of a cluster span (`partner_unique`).

(6) `cycle_of_partner_exists`: let `o` be a top cycle of the cluster complex. The chain with the facet of `C` turned by its partner, with the coefficient `o(C)`
and the sign of the orientation, is a cycle of the parking complex. The boundary at a face is a sum over the clusters `C` and `a ∈ C` for which `C` without `a`
is one ridge; the vertices of the facets agree on the ridge, so the signs agree. The sum is a multiple of the boundary of `o` at the ridge, which is 0.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace HXP6S4CAux

open P6V F1 F16 Classical

attribute [local instance] P6V.rootOrder F16.CPFVtx.linearOrder

variable {B W : Type} [Fintype B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem cluster_iff_top_face {C : Finset (B →₀ ℝ)} :
    C ∈ clusters χ ↔ C ∈ gammaC χ ∧ C.card = Fintype.card B := by
  classical
  simp only [clusters, F1.facets, Finset.mem_filter]
  constructor
  · rintro ⟨hC, hmax⟩
    obtain ⟨_, T, hT, hCT, hc⟩ := F60.gamma_pure cs χ C hC
    exact ⟨hC, hmax T hT hCT ▸ hc⟩
  · rintro ⟨hC, hc⟩
    exact ⟨hC, fun T hT hCT => Finset.eq_of_subset_of_card_le hCT
      (hc ▸ (F60.gamma_pure cs χ T hT).1)⟩

theorem cluster_spans_lpt (hirr : IsIrreducible M) {D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (x : B →₀ ℝ) :
    ∃ s : (B →₀ ℝ) → ℝ, x = ∑ a ∈ D, s a • lpt χ a := by
  let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  obtain ⟨h, hc⟩ := cluster_iff_top_face.1 hD
  exact HXCPFSAux.span_lam Q h hc x

theorem lpt_pairings_separate (hirr : IsIrreducible M) {D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) {x y : B →₀ ℝ}
    (h : ∀ a ∈ D, F16.CoxeterMatrix.geometricForm M x (lpt χ a) =
      F16.CoxeterMatrix.geometricForm M y (lpt χ a)) : x = y := by
  classical
  obtain ⟨s, hs⟩ := cluster_spans_lpt hirr hD (x - y)
  have hz : F16.CoxeterMatrix.geometricForm M (x - y) (x - y) = 0 := by
    conv_lhs => arg 2; rw [hs]
    rw [map_sum]
    refine Finset.sum_eq_zero fun a ha => ?_
    simp [map_sub, LinearMap.sub_apply, h a ha]
  by_contra hne
  exact (ne_of_gt (F16.Glue.geometricForm_pos cs _ (sub_ne_zero.mpr hne))) hz

omit [Finite W] in
theorem partner_inverse_pairing {C D : Finset (B →₀ ℝ)} {ρ : W}
    (hp : Partner χ C D ρ) {b a : B →₀ ℝ} (hb : b ∈ C) (ha : a ∈ D) :
    F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs ρ⁻¹ (lpt χ b))
      (lpt χ a) = beta χ a b := by
  have h := F16.Glue.geometricForm_geometricRepresentation cs ρ⁻¹ (lpt χ b)
    (F16.CoxeterSystem.geometricRepresentation cs ρ (lpt χ a))
  rw [F16.Glue.geometricRepresentation_inv_apply_apply] at h
  exact h.trans (hp b hb a ha)

theorem inverse_partners_agree (hirr : IsIrreducible M) {C C' D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) {ρ σ : W} (hp : Partner χ C D ρ) (hq : Partner χ C' D σ)
    {b : B →₀ ℝ} (hb : b ∈ C) (hb' : b ∈ C') :
    F16.CoxeterSystem.geometricRepresentation cs ρ⁻¹ (lpt χ b) =
      F16.CoxeterSystem.geometricRepresentation cs σ⁻¹ (lpt χ b) := by
  apply lpt_pairings_separate hirr hD
  exact fun a ha => (partner_inverse_pairing hp hb ha).trans (partner_inverse_pairing hq hb' ha).symm

theorem partner_unique (hirr : IsIrreducible M) {C D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {ρ σ : W}
    (hp : Partner χ C D ρ) (hq : Partner χ C D σ) : ρ = σ := by
  classical
  apply inv_injective
  apply F16.Glue.geometricRepresentation_injective cs
  apply LinearMap.ext
  intro x
  obtain ⟨s, hs⟩ := cluster_spans_lpt hirr hC x
  rw [hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, map_smul, inverse_partners_agree hirr hD hp hq hb hb]

theorem partner_vertices_agree (hirr : IsIrreducible M) {C C' D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) {ρ σ : W} (hp : Partner χ C D ρ) (hq : Partner χ C' D σ)
    (z : W) {b : B →₀ ℝ} (hb : b ∈ C) (hb' : b ∈ C') :
    vtx χ (z * ρ⁻¹) b = vtx χ (z * σ⁻¹) b := by
  unfold vtx
  rw [F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
    inverse_partners_agree hirr hD hp hq hb hb']

theorem mem_clusters_iff_label_cluster {C : Finset (B →₀ ℝ)} :
    C ∈ clusters χ ↔ HXT61.IsCluster χ C := by
  classical
  simp only [clusters, F1.facets, Finset.mem_filter, HXT61.IsCluster]

theorem col_level (hirr : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    col χ a ≤ χ.order + 1 ∧ a ∈ lev χ (col χ a) := by
  obtain ⟨i, ⟨hi, hmem⟩, _⟩ := (F44.OptApi.levelsL1_at cs hirr χ).2.1 a ha
  let L := {j : ℕ | a ∈ lev χ j}
  have hiL : i ∈ L := hmem
  exact ⟨(csInf_le' hiL).trans hi, csInf_mem (s := L) ⟨i, hiL⟩⟩

theorem labelY_pairing (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ C) :
    F16.CoxeterMatrix.geometricForm M (lpt χ b) (F16.CoxeterSystem.geometricRepresentation cs
      (χ.prod false) (HXT61.labelY cs χ C (col χ a) a)) = beta χ a b := by
  have hCl := mem_clusters_iff_label_cluster.mp hC
  obtain ⟨ha_le, ham⟩ := col_level (χ := χ) hirr ha
  obtain ⟨hb_le, hbm⟩ := col_level (χ := χ) hirr (((F16.CpfApi.mem_gammaC_iff χ C).mp hCl.1).1 hb)
  let U := HXT61.chainU χ C (col χ a + 1)
  let V := HXT61.chainV χ C (col χ a + 1)
  let c := χ.prod true * χ.prod false
  let A := F16.CoxeterSystem.geometricRepresentation cs
  let g := F16.CoxeterMatrix.geometricForm M
  have hPW := HXT62.cluster_pairwise cs hirr χ
  unfold beta lpt
  simp only [F16.Glue.geometricForm_geometricRepresentation]
  change g (xv χ b) (A V (xv χ a)) = if col χ a + 2 ≤ col χ b then
    g (xv χ (Rphi χ a)) (xv χ b) else g (xv χ a) (xv χ b)
  split_ifs with h
  · have hfix : A U (xv χ b) = xv χ b :=
      HXT63.chain_fix_high cs hirr χ hPW C hCl b hb _ _ hb_le (by omega) hbm
    have hR := F48.Levels.Rphi_eq_of_mem_lev cs χ (F44.OptApi.levelsL1_at cs hirr χ)
      (by omega : col χ a + 2 ≤ χ.order + 1) ham
    rw [hR, F48.XApi.xv_cox]
    have hInv := F16.Glue.geometricForm_geometricRepresentation cs U (xv χ b) (A V (xv χ a))
    have hmul : A U (A V (xv χ a)) = A c (xv χ a) := by
      change A U (A (U⁻¹ * c) (xv χ a)) = A c (xv χ a)
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel_left]
    change g (A U (xv χ b)) (A U (A V (xv χ a))) = _ at hInv
    rw [hfix, hmul] at hInv
    exact hInv.symm.trans (F16.Glue.geometricForm_comm _ _)
  · have hfix : A V (xv χ b) = xv χ b :=
      HXT63.chain_fix_low cs hirr χ hPW C hCl b hb _ _ hb_le (by omega) hbm
    have hInv := F16.Glue.geometricForm_geometricRepresentation cs V (xv χ b) (xv χ a)
    change g (A V (xv χ b)) (A V (xv χ a)) = _ at hInv
    rw [hfix] at hInv
    exact hInv.trans (F16.Glue.geometricForm_comm _ _)

theorem partner_of_gram (hirr : IsIrreducible M) (hG : HXT61.GramLabel cs χ)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) :
    ∃ ρ : W, Partner χ C D ρ := by
  classical
  have hpure : HXT64.ClusterPure χ := fun E hE =>
    (cluster_iff_top_face.mp (mem_clusters_iff_label_cluster.mpr hE)).2
  have hspan := HXT64.clusterSpans_of_pure cs hirr χ (HXT62.cluster_pairwise cs hirr χ) hpure
  have hconn : HXT61.FlipConnected χ := by
    intro E F hE hF
    have hpath := F60.gamma_strongConn cs χ E hE.1 F hF.1 (hpure E hE) (hpure F hF)
    refine Relation.ReflTransGen.mono ?_ E F hpath
    rintro E' F' ⟨he, hf, hce, hcf, hinge⟩
    refine ⟨mem_clusters_iff_label_cluster.mp (cluster_iff_top_face.mpr ⟨he, hce⟩),
      mem_clusters_iff_label_cluster.mp (cluster_iff_top_face.mpr ⟨hf, hcf⟩), ?_, ?_⟩
    · have := Finset.card_sdiff_add_card_inter E' F'
      omega
    · have := Finset.card_sdiff_add_card_inter F' E'
      rw [Finset.inter_comm] at this
      omega
  have hDl := mem_clusters_iff_label_cluster.mp hD
  obtain ⟨r, hr⟩ := HXT61.labelSheet_of_gram cs hirr χ (HXT62.labelsOfCluster cs hirr χ)
    (HXT62.ridgeReflection cs hirr χ) hconn hspan hG C D (mem_clusters_iff_label_cluster.mp hC) hDl
  refine ⟨χ.prod false * r * (χ.prod false)⁻¹, ?_⟩
  intro b hb a ha
  have ha' := ((F16.CpfApi.mem_gammaC_iff χ D).mp hDl.1).1 ha
  obtain ⟨hp, hm⟩ := col_level (χ := χ) hirr ha'
  have hl : F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * r * (χ.prod false)⁻¹) (lpt χ a) =
      F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (HXT61.labelY cs χ C (col χ a) a) := by
    simp only [lpt, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
      hr a ha _ hp hm]
  rw [hl]
  exact labelY_pairing hirr hC ha' hb

section ClusterWord

open F81

theorem cluster_word_coordinates [DecidableEq B] (hM : IsIrreducible M)
    (ω : B → B →₀ ℝ) (hω : F81.IsFundamentalWeights M ω) :
    F81.TypeLev cs χ ∧ F81.TypeLabelForm cs χ ω ∧ F81.TypeXForm cs χ ω ∧
    F81.TypeEuler cs χ ω ∧ F81.SteinbergWord cs χ ∧
    ∀ C ∈ clusters χ, F81.keptProd cs χ C 0 (χ.order + 2) = F16.longest cs Set.univ := by
  classical
  have colour_succ (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
    have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
    simp only [he, decide_not]
  have colour_two (k : ℕ) : decide ((k + 2) % 2 = 1) = decide (k % 2 = 1) := by
    rw [show (k + 2) % 2 = k % 2 by omega]
  have gLev_one : gLev χ 1 = 1 := by
    simp [gLev, F44.Bridge.prod_mul_self]
  have gLev_two (k : ℕ) :
      gLev χ (k + 2) = (χ.prod true * χ.prod false) * gLev χ k := by
    induction k with
    | zero => simp [gLev, mul_assoc, F44.Bridge.prod_mul_self]
    | succ k ih =>
      change gLev χ (k + 2) * χ.prod (decide ((k + 2) % 2 = 1)) =
        (χ.prod true * χ.prod false) * (gLev χ k * χ.prod (decide (k % 2 = 1)))
      rw [ih, colour_two, mul_assoc]
  have cox_gLev (k : ℕ) :
      (χ.prod true * χ.prod false) * gLev χ k =
        gLev χ k * (χ.prod (decide (k % 2 = 1)) * χ.prod (decide ((k + 1) % 2 = 1))) := by
    rw [← gLev_two k]
    change (gLev χ k * _) * _ = _
    exact mul_assoc _ _ _
  have posRoot_two (k : ℕ) (t : B) :
      posRoot cs χ (k + 2) t = CoxeterSystem.geometricRepresentation cs
        (χ.prod true * χ.prod false) (posRoot cs χ k t) := by
    rw [posRoot, gLev_two, Glue.geometricRepresentation_mul_apply]
    rfl
  have lev_iff_posRoot {p : ℕ} (hp : p ≤ χ.order + 1) (b : B →₀ ℝ) :
      b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t := by
    classical
    induction p using Nat.strong_induction_on generalizing b with
    | h p ih =>
      by_cases hp0 : p = 0
      · subst p
        have he : ∀ t, χ.colour t = false → posRoot cs χ 0 t = -simpleRoot t := by
          intro t ht
          exact F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ t) ht
        rw [F44.Bridge.mem_lev_zero]
        change (∃ t, χ.colour t = false ∧ b = -simpleRoot t) ↔
          ∃ t, χ.colour t = false ∧ b = posRoot cs χ 0 t
        constructor
        · rintro ⟨t, ht, hb⟩; exact ⟨t, ht, hb.trans (he t ht).symm⟩
        · rintro ⟨t, ht, hb⟩; exact ⟨t, ht, hb.trans (he t ht)⟩
      by_cases hp1 : p = 1
      · subst p
        rw [F44.Bridge.mem_lev_one]
        simp [posRoot, gLev_one]
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
      rw [← F44.OptApi.l1_image_lev cs χ k]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨t, ht, he⟩ := (ih k (by omega) (by omega) a).mp ha
        refine ⟨t, by simpa only [colour_two] using ht, ?_⟩
        rw [F48.Levels.Rphi_eq_of_mem_lev cs χ (F44.OptApi.levelsL1_at cs hM χ) hp ha, he, posRoot_two]
      · rintro ⟨t, ht, rfl⟩
        have ha : posRoot cs χ k t ∈ lev χ k :=
          (ih k (by omega) (by omega) _).mpr ⟨t, by simpa only [colour_two] using ht, rfl⟩
        exact ⟨posRoot cs χ k t, ha, by rw [F48.Levels.Rphi_eq_of_mem_lev cs χ (F44.OptApi.levelsL1_at cs hM χ) hp ha, posRoot_two]⟩
  have xv_posRoot (p : ℕ) {t : B} (ht : χ.colour t = decide (p % 2 = 1)) :
      xv χ (posRoot cs χ p t) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gLev χ p) (ω t) := by
    have hn : χ.colour t ≠ decide ((p + 1) % 2 = 1) := by rw [colour_succ, ht]; cases decide (p % 2 = 1) <;> decide
    have hf : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (gLev χ p) (ω t)) =
        CoxeterSystem.geometricRepresentation cs (gLev χ p) (ω t - (2 : ℝ) • simpleRoot t) := by
      rw [← Glue.geometricRepresentation_mul_apply, cox_gLev,
        Glue.geometricRepresentation_mul_apply cs (gLev χ p),
        Glue.geometricRepresentation_mul_apply cs (χ.prod (decide (p % 2 = 1))),
        F44.Orth.prod_weight_ne cs χ hω hn, F44.Orth.prod_weight_eq cs χ hω ht]
    apply (F48.XApi.xv_eq_iff cs χ _ _).2
    rw [map_smul, hf, ← smul_sub, ← map_sub,
      show ω t - (ω t - (2 : ℝ) • simpleRoot t) = (2 : ℝ) • simpleRoot t by abel,
      map_smul, smul_smul]
    norm_num [posRoot]
  have word_partition (l : List B) (P : B → Bool)
      (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) :
      cs.wordProd (l.filter P) * cs.wordProd (l.filter (fun a => !P a)) = cs.wordProd l := by
    have hp : (l.map cs.simple).Pairwise Commute :=
      List.pairwise_map.mpr (List.pairwise_of_forall_mem_list hc)
    simpa only [CoxeterSystem.wordProd, List.map_append, List.prod_append] using
      (((List.filter_append_perm P l).symm.map cs.simple).prod_eq' hp).symm
  have word_invol (l : List B) (hn : l.Nodup)
      (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) :
      cs.wordProd l * cs.wordProd l = 1 := by
    classical
    have hcomm : (l.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
      intro a ha b hb _
      exact hc a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
    have h := F70.Ncp.noncommProd_mul_self cs l.toFinset hcomm
    rw [Finset.noncommProd_toFinset l cs.simple hcomm hn] at h
    exact h
  have mem_blockLetters (k : ℕ) (t : B) :
      t ∈ blockLetters χ k ↔ χ.colour t = decide (k % 2 = 1) := by
    simp [blockLetters]
  have block_comm (k : ℕ) :
      ∀ a ∈ blockLetters χ k, ∀ b ∈ blockLetters χ k, Commute (cs.simple a) (cs.simple b) := by
    intro a ha b hb
    exact χ.comm a b (((mem_blockLetters k a).mp ha).trans ((mem_blockLetters k b).mp hb).symm)
  have word_block (k : ℕ) :
      cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
    classical
    let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
    have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
      intro a ha b hb _
      have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
      have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
      exact χ.comm a b (ha'.trans hb'.symm)
    have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
    simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm
  have words_succ (f : ℕ → List B) (i n : ℕ) :
      cs.wordProd (((List.range' i (n + 1)).map f).flatten) =
        cs.wordProd (((List.range' i n).map f).flatten) * cs.wordProd (f (i + n)) := by
    rw [← List.range'_append (s := i) (m := n) (n := 1)]
    simp [List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]
  have words_split (f : ℕ → List B) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
      cs.wordProd (((List.range' i (k - i)).map f).flatten) =
        cs.wordProd (((List.range' i (j - i)).map f).flatten) *
          cs.wordProd (((List.range' j (k - j)).map f).flatten) := by
    rw [show k - i = (j - i) + (k - j) by omega, ← List.range'_append]
    simp only [Nat.one_mul, show i + (j - i) = j by omega,
      List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]
  have keptProd_succ (C : Finset (B →₀ ℝ))
      (i j : ℕ) (hij : i ≤ j) :
      keptProd cs χ C i (j + 1) = keptProd cs χ C i j * cs.wordProd (keptLetters cs χ C j) := by
    unfold keptProd keptWord
    rw [show j + 1 - i = (j - i) + 1 by omega, words_succ, show i + (j - i) = j by omega]
  have keptProd_split (C : Finset (B →₀ ℝ))
      (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
      keptProd cs χ C i k = keptProd cs χ C i j * keptProd cs χ C j k :=
    words_split (keptLetters cs χ C) i j k hij hjk
  have gLev_blocks (i n : ℕ) :
      gLev χ (i + n) = gLev χ i * cs.wordProd (blockWord χ i n) := by
    induction n with
    | zero => simp [blockWord, CoxeterSystem.wordProd]
    | succ n ih =>
      change gLev χ (i + n) * χ.prod (decide ((i + n) % 2 = 1)) = _
      rw [ih]
      unfold blockWord
      rw [words_succ, word_block, mul_assoc]
  have gLev_rho {p q : ℕ} (hqp : q ≤ p) :
      gLev χ p = gLev χ q * rhoProd cs χ q p := by
    have h := gLev_blocks q (p - q)
    simpa only [Nat.add_sub_of_le hqp, rhoProd] using h
  have root_pos (k : ℕ) (t : B) :
      rootRefl cs (posRoot cs χ k t) = gLev χ k * cs.simple t * (gLev χ k)⁻¹ := by
    rw [posRoot, F48.RootApi.rootRefl_conj cs (Glue.simpleRoot_mem_roots cs t), F48.RootApi.rootRefl_simpleRoot]
  have posRoot_injective (k : ℕ) :
      Function.Injective (posRoot cs χ k) :=
    (Glue.geometricRepresentation_apply_injective cs _).comp F44.Vert.simpleRoot_injective
  have conj_word (g : W) (l : List B) :
      (l.map (fun t => g * cs.simple t * g⁻¹)).prod = g * cs.wordProd l * g⁻¹ := by
    induction l with
    | nil => simp [CoxeterSystem.wordProd]
    | cons t l ih =>
      simp only [List.map_cons, List.prod_cons, CoxeterSystem.wordProd_cons, ih]
      group
  have levProd_deleted (C : Finset (B →₀ ℝ)) (k : ℕ) (hk : k ≤ χ.order + 1) :
      F48.levProd χ C k = gLev χ k *
        cs.wordProd ((blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∈ C))) * (gLev χ k)⁻¹ := by
    classical
    let l := (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∈ C))
    let s := (C.filter (fun a => a ∈ lev χ k)).toList
    have hn : l.Nodup := (Finset.nodup_toList _).filter _
    have hp : s.Perm (l.map (posRoot cs χ k)) := by
      apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (hn.map (posRoot_injective k))).mpr
      intro a
      simp only [l, Finset.mem_toList, Finset.mem_filter, List.mem_map, List.mem_filter,
        decide_eq_true_eq, mem_blockLetters]
      constructor
      · rintro ⟨haC, ha⟩
        obtain ⟨t, ht, rfl⟩ := (lev_iff_posRoot hk a).mp ha
        exact ⟨t, ⟨ht, haC⟩, rfl⟩
      · rintro ⟨t, ⟨ht, haC⟩, rfl⟩
        exact ⟨haC, (lev_iff_posRoot hk _).mpr ⟨t, ht, rfl⟩⟩
    have hc : (s.map (rootRefl cs)).Pairwise Commute := by
      apply List.pairwise_map.mpr
      apply List.pairwise_of_forall_mem_list
      intro a ha b hb
      exact (F48.levc cs χ (F72.Rot.levelsL1_of cs hM χ) k hk a b
        (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
        (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2).2
    change (s.map (rootRefl cs)).prod = _
    rw [(hp.map (rootRefl cs)).prod_eq' hc, List.map_map]
    simp only [Function.comp_def, root_pos]
    rw [conj_word]
  have levProd_cancel (C : Finset (B →₀ ℝ)) (k : ℕ) (hk : k ≤ χ.order + 1) :
      (F48.levProd χ C k)⁻¹ * gLev χ (k + 1) = gLev χ k * cs.wordProd (keptLetters cs χ C k) := by
    classical
    let l := (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∈ C))
    have hpart : cs.wordProd l * cs.wordProd (keptLetters cs χ C k) = χ.prod (decide (k % 2 = 1)) := by
      have h := word_partition (blockLetters χ k) (fun t => decide (posRoot cs χ k t ∈ C)) (block_comm k)
      simpa only [l, keptLetters, decide_not, word_block] using h
    have hdel : F48.levProd χ C k = gLev χ k * cs.wordProd l * (gLev χ k)⁻¹ :=
      levProd_deleted C k hk
    rw [hdel, gLev]
    rw [← hpart]
    group
  have filter_range_le (N θ : ℕ) :
      (List.range N).filter (fun i => decide (i ≤ θ)) = List.range (min N (θ + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hn : N ≤ θ
      · have h0 : min N (θ + 1) = N := Nat.min_eq_left (by omega)
        simp [hn, h0, List.range_succ]
      · have h0 : min N (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
        have h1 : min (N + 1) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
        simp [hn, h0, h1]
  have chainU_range (C : Finset (B →₀ ℝ)) (θ : ℕ) :
      chainU χ C θ = ((List.range (min (χ.order + 2) (θ + 1))).reverse.map (F48.levProd χ C)).prod := by
    unfold chainU
    rw [List.filter_reverse, filter_range_le]
  have chainU_succ (C : Finset (B →₀ ℝ)) (θ : ℕ)
      (hθ : θ + 1 ≤ χ.order + 1) :
      chainU χ C (θ + 1) = F48.levProd χ C (θ + 1) * chainU χ C θ := by
    rw [chainU_range, chainU_range]
    have h0 : min (χ.order + 2) (θ + 1) = θ + 1 := Nat.min_eq_right (by omega)
    have h1 : min (χ.order + 2) (θ + 1 + 1) = θ + 1 + 1 := Nat.min_eq_right (by omega)
    simp [h0, h1, List.range_succ, List.reverse_append]
  have chainU_top (C : Finset (B →₀ ℝ)) (θ : ℕ)
      (hθ : χ.order + 1 ≤ θ) :
      chainU χ C θ = chainU χ C (χ.order + 1) := by
    rw [chainU_range, chainU_range]
    have h0 : min (χ.order + 2) (θ + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
    have h1 : min (χ.order + 2) (χ.order + 1 + 1) = χ.order + 2 := Nat.min_eq_left (by omega)
    rw [h0, h1]
  have chainU_zero (C : Finset (B →₀ ℝ)) : chainU χ C 0 = F48.levProd χ C 0 := by
    rw [chainU_range]
    simp
  have keptProd_single (C : Finset (B →₀ ℝ)) (k : ℕ) :
      keptProd cs χ C k (k + 1) = cs.wordProd (keptLetters cs χ C k) := by
    simp [keptProd, keptWord]
  have chainU_inv_mul_gLev (C : Finset (B →₀ ℝ)) {m : ℕ} (hm : m ≤ χ.order + 1) :
      (chainU χ C m)⁻¹ * gLev χ (m + 1) = gLev χ 0 * keptProd cs χ C 0 (m + 1) := by
    induction m with
    | zero =>
      rw [chainU_zero, keptProd_single]
      exact levProd_cancel C 0 hm
    | succ m ih =>
      rw [chainU_succ C m hm, mul_inv_rev, mul_assoc,
        levProd_cancel C (m + 1) hm, ← mul_assoc, ih (by omega),
        keptProd_succ C 0 (m + 1) (by omega), mul_assoc]
  have labelY_posRoot (C : Finset (B →₀ ℝ)) {p : ℕ}
      (hp : p ≤ χ.order + 1) {t : B} (ht : χ.colour t = decide (p % 2 = 1)) :
      labelY cs χ C p (posRoot cs χ p t) = (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
        (gLev χ 0 * keptProd cs χ C 0 (min (p + 2) (χ.order + 2))) (ω t) := by
    have he : labelY cs χ C p (posRoot cs χ p t) =
        (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs
          ((chainU χ C (p + 1))⁻¹ * gLev χ (p + 2)) (ω t) := by
      unfold labelY chainV
      rw [xv_posRoot p ht, map_smul, ← Glue.geometricRepresentation_mul_apply,
        mul_assoc, ← gLev_two]
    rw [he]
    by_cases hp1 : p + 1 ≤ χ.order + 1
    · rw [chainU_inv_mul_gLev C hp1, Nat.min_eq_left (by omega)]
    · have hp' : p = χ.order + 1 := by omega
      subst p
      have hn : χ.colour t ≠ decide ((χ.order + 1 + 1) % 2 = 1) := by
        rw [colour_succ, ht]
        cases decide ((χ.order + 1) % 2 = 1) <;> decide
      rw [chainU_top C (χ.order + 1 + 1) (by omega),
        show χ.order + 1 + 2 = (χ.order + 1 + 1) + 1 by omega,
        show gLev χ ((χ.order + 1 + 1) + 1) = gLev χ (χ.order + 1 + 1) *
          χ.prod (decide ((χ.order + 1 + 1) % 2 = 1)) from rfl, ← mul_assoc,
        chainU_inv_mul_gLev C le_rfl, Glue.geometricRepresentation_mul_apply,
        F44.Orth.prod_weight_ne cs χ hω hn, Nat.min_eq_right (by omega)]
  have form_transport (g h : W) (u v : B →₀ ℝ) :
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs (g * h) u)
        (CoxeterSystem.geometricRepresentation cs g v) =
        CoxeterMatrix.geometricForm M v (CoxeterSystem.geometricRepresentation cs h u) := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricForm_geometricRepresentation,
      Glue.geometricForm_comm]
  have keptProd_empty (C : Finset (B →₀ ℝ))
      (i j : ℕ) (hji : j ≤ i) : keptProd cs χ C i j = 1 := by
    simp [keptProd, keptWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]
  have form_labelY_posRoot (C : Finset (B →₀ ℝ)) {p q : ℕ} (hqp : q ≤ p) (hp : p ≤ χ.order + 1) {te tf : B}
      (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1)) :
      CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C (q + 2) (min (p + 2) (χ.order + 2))) (ω te)) := by
    let P := min (p + 2) (χ.order + 2)
    let Q := min (q + 2) (χ.order + 2)
    have hQP : Q ≤ P := by dsimp [P, Q]; omega
    have hs : gLev χ 0 * keptProd cs χ C 0 P =
        (gLev χ 0 * keptProd cs χ C 0 Q) * keptProd cs χ C Q P := by
      rw [keptProd_split C 0 Q P (by omega) hQP, mul_assoc]
    have hw : keptProd cs χ C Q P = keptProd cs χ C (q + 2) P := by
      by_cases hq : q + 2 ≤ χ.order + 2
      · simp only [Q, Nat.min_eq_left hq]
      · have hq' : q = χ.order + 1 := by omega
        have hp' : p = q := by omega
        have he : P = Q := by simp only [P, Q, hp']
        rw [he, keptProd_empty C Q Q le_rfl,
          keptProd_empty C (q + 2) Q (by dsimp [Q]; omega)]
    rw [labelY_posRoot C hp hte,
      labelY_posRoot C (by omega) htf]
    change CoxeterMatrix.geometricForm M
      ((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gLev χ 0 * keptProd cs χ C 0 P) (ω te))
      ((1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (gLev χ 0 * keptProd cs χ C 0 Q) (ω tf)) = _
    rw [hs]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [form_transport, hw]
    ring
  have form_xv_posRoot {p q : ℕ} (hqp : q ≤ p) {te tf : B}
      (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1)) :
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te)) := by
    rw [xv_posRoot p hte, xv_posRoot q htf, gLev_rho hqp]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [form_transport]
    ring
  have form_xv_posRoot_root {p q : ℕ} (hqp : q ≤ p) {te : B}
      (tf : B) (hte : χ.colour te = decide (p % 2 = 1)) :
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
        (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te)) := by
    rw [xv_posRoot p hte, posRoot, gLev_rho hqp]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [form_transport]
  have blockWord_succ (i m : ℕ) :
      blockWord χ i (m + 1) = blockLetters χ i ++ blockWord χ (i + 1) m := by
    unfold blockWord
    rw [List.range'_succ, List.map_cons, List.flatten_cons]
  have steinbergWord : SteinbergWord cs χ := by
    let χ' : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
    have hord : χ'.order = χ.order := by
      rw [F26.Glue.order_eq_F16 χ']
      rfl
    have hletters (k : ℕ) : blockLetters χ k = F26.classList χ' (decide (k % 2 = 1)) := rfl
    have hflip (j : ℕ) : decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) := by
      have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj with h | h
      · have h1 : (j + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : (j + 1) % 2 = 0 := by omega
        simp [h, h0]
    have hword (m j : ℕ) : blockWord χ j m = F26.awList χ' (decide (j % 2 = 1)) m := by
      induction m generalizing j with
      | zero => simp [blockWord, F26.Glue.awList_zero]
      | succ m ih =>
        rw [blockWord_succ, F26.Glue.awList_succ, hletters j, ih (j + 1), hflip j]
    have hirr' : F26.IsIrreducible M := (F26.Glue.isIrreducible_iff_F16 M).2 hM
    intro i
    by_cases hpar : i % 2 = 1
    · have he : decide (i % 2 = 1) = true := by simp [hpar]
      have hbw : blockWord χ i χ.order = F26.awList χ' true χ'.order := by
        rw [hword χ.order i, he, hord]
      constructor
      · rw [hbw]
        exact F26.hred cs hirr' χ' true
      · rw [hbw, F26.Glue.wordProd_awList, Bool.not_true,
          (F26.Glue.altProd_order_eq_longest cs hirr' χ').1, F26.Glue.longest_eq_F16]
    · have he : decide (i % 2 = 1) = false := by simp [hpar]
      have hbw : blockWord χ i χ.order = F26.awList χ' false χ'.order := by
        rw [hword χ.order i, he, hord]
      constructor
      · rw [hbw]
        exact F26.hred cs hirr' χ' false
      · rw [hbw, F26.Glue.wordProd_awList, Bool.not_false,
          (F26.Glue.altProd_order_eq_longest cs hirr' χ').2, F26.Glue.longest_eq_F16]
  refine ⟨fun _ p hp b => lev_iff_posRoot hp b, ?_, ?_, ?_, steinbergWord, ?_⟩
  · exact fun _ _ C p q hqp hp te tf hte htf => form_labelY_posRoot C hqp hp hte htf
  · exact fun _ p q hqp te tf hte htf => form_xv_posRoot hqp hte htf
  · exact fun _ p q hqp te tf hte => form_xv_posRoot_root hqp tf hte
  · intro C hC
    let Q : F18.CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hM }
    obtain ⟨hg, hc⟩ := cluster_iff_top_face.mp hC
    have hU : F81.chainU χ C (χ.order + 1) = χ.prod true * χ.prod false := by
      rw [chainU_range C, Nat.min_eq_left (by omega)]
      exact F60.StabFacAux.jvProd_facet Q C hg hc
    have h := chainU_inv_mul_gLev C (m := χ.order + 1) le_rfl
    rw [hU, gLev_two χ.order, inv_mul_cancel_left] at h
    have hg0 := gLev_blocks 0 χ.order
    rw [Nat.zero_add, (steinbergWord 0).2] at hg0
    exact mul_left_cancel (hg0.symm.trans h) |>.symm

theorem window_subwords (hN3 : F81.SteinbergWord cs χ) (C : Finset (B →₀ ℝ))
    (hword : F81.keptProd cs χ C 0 (χ.order + 2) = F16.longest cs Set.univ)
    {j k : ℕ} (h2 : j + 2 ≤ k) (hk : k ≤ j + χ.order) (htop : k ≤ χ.order + 2) :
    F81.bruhatLE cs (F81.keptProd cs χ C j k) (F81.rhoProd cs χ j k) ∧
    F81.bruhatLE cs ((F81.keptProd cs χ C j k)⁻¹ * F16.longest cs Set.univ)
      ((F81.rhoProd cs χ (j + 2) k)⁻¹ * F16.longest cs Set.univ) := by
  classical
  have range'_add (i m n : ℕ) :
      List.range' i (m + n) = List.range' i m ++ List.range' (i + m) n := by
    induction m generalizing i with
    | zero =>
      rw [Nat.zero_add, Nat.add_zero]
      rfl
    | succ m ih =>
      have h0 : (m + 1) + n = (m + n) + 1 := by omega
      have h1 : i + (m + 1) = (i + 1) + m := by omega
      calc
        List.range' i ((m + 1) + n)
            = List.range' i ((m + n) + 1) := by rw [h0]
        _ = i :: List.range' (i + 1) (m + n) := rfl
        _ = i :: (List.range' (i + 1) m ++ List.range' ((i + 1) + m) n) := by rw [ih (i + 1)]
        _ = (i :: List.range' (i + 1) m) ++ List.range' (i + (m + 1)) n := by
              rw [← h1, List.cons_append]
        _ = List.range' i (m + 1) ++ List.range' (i + (m + 1)) n := rfl
  have blockWord_add (i m n : ℕ) :
      blockWord χ i (m + n) = blockWord χ i m ++ blockWord χ (i + m) n := by
    simp only [blockWord, range'_add, List.map_append, List.flatten_append]
  have keptWord_split
      {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
      keptWord cs χ C i k = keptWord cs χ C i j ++ keptWord cs χ C j k := by
    have hsub : k - i = (j - i) + (k - j) := by omega
    have hadd : i + (j - i) = j := by omega
    unfold keptWord
    rw [hsub, range'_add, hadd, List.map_append, List.flatten_append]
  have flatten_keptLetters_sublist (ns : List ℕ) :
      ((ns.map (keptLetters cs χ C)).flatten).Sublist ((ns.map (blockLetters χ)).flatten) := by
    induction ns with
    | nil => exact List.Sublist.refl []
    | cons _ _ ih => exact List.Sublist.append List.filter_sublist ih
  have isReduced_append_iff_left_right {u v : List B} (h : cs.IsReduced (u ++ v)) :
      cs.IsReduced u ∧ cs.IsReduced v := by
    unfold CoxeterSystem.IsReduced at h ⊢
    rw [cs.wordProd_append, List.length_append] at h
    have hmul := cs.length_mul_le (cs.wordProd u) (cs.wordProd v)
    have hu := cs.length_wordProd_le u
    have hv := cs.length_wordProd_le v
    omega
  have wordProd_map_opp (l : List B) :
      cs.wordProd (l.map (F16.opp cs Set.univ)) =
        F16.longest cs Set.univ * cs.wordProd l * F16.longest cs Set.univ := by
    have hw0 : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 :=
      F9.Glue.longest_mul_self cs
    have hopp : ∀ i : B, F16.longest cs Set.univ * cs.simple i * F16.longest cs Set.univ =
        cs.simple (F16.opp cs Set.univ i) :=
      (F9.Glue.opp_univ_spec cs).2.1
    induction l with
    | nil =>
      simp only [List.map_nil, cs.wordProd_nil, mul_one, hw0]
    | cons i ls ih =>
      simp only [List.map_cons, cs.wordProd_cons, ih, ← hopp i]
      calc
        (F16.longest cs Set.univ * cs.simple i * F16.longest cs Set.univ) *
            (F16.longest cs Set.univ * cs.wordProd ls * F16.longest cs Set.univ)
            = F16.longest cs Set.univ * cs.simple i *
                (F16.longest cs Set.univ * F16.longest cs Set.univ) *
                cs.wordProd ls * F16.longest cs Set.univ := by group
        _ = F16.longest cs Set.univ * (cs.simple i * cs.wordProd ls) *
                F16.longest cs Set.univ := by rw [hw0]; group
  have blockLetters_add_two (m : ℕ) :
      blockLetters χ (m + 2) = blockLetters χ m := by
    unfold blockLetters
    have hmod : (m + 2) % 2 = m % 2 := Nat.add_mod_right m 2
    rw [hmod]
  have map_range'_blockLetters_add_two (i n : ℕ) :
      (List.range' (i + 2) n).map (blockLetters χ) = (List.range' i n).map (blockLetters χ) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have h0 : List.range' (i + 2) (n + 1) = (i + 2) :: List.range' ((i + 2) + 1) n := rfl
      have h1 : List.range' i (n + 1) = i :: List.range' (i + 1) n := rfl
      have h2 : (i + 2) + 1 = (i + 1) + 2 := by omega
      rw [h0, h1, List.map_cons, List.map_cons, blockLetters_add_two, h2, ih (i + 1)]
  have blockWord_add_two (i n : ℕ) :
      blockWord χ (i + 2) n = blockWord χ i n := by
    unfold blockWord
    rw [map_range'_blockLetters_add_two]
  have conj_blockWord_zero (j : ℕ) :
      F16.longest cs Set.univ * cs.wordProd (blockWord χ 0 j) * F16.longest cs Set.univ =
          cs.wordProd (blockWord χ (χ.order + 2) j) ∧
        (blockWord χ 0 j).length = (blockWord χ (χ.order + 2) j).length := by
    let w0 := F16.longest cs Set.univ
    have hw0 : w0 * w0 = 1 := F9.Glue.longest_mul_self cs
    have hsplit1 : blockWord χ 0 (j + χ.order) = blockWord χ 0 j ++ blockWord χ j χ.order := by
      simpa only [Nat.zero_add] using blockWord_add 0 j χ.order
    have hsplit2 : blockWord χ 0 (j + χ.order) = blockWord χ 0 χ.order ++ blockWord χ χ.order j := by
      have hcomm : j + χ.order = χ.order + j := Nat.add_comm j χ.order
      rw [hcomm]
      simpa only [Nat.zero_add] using blockWord_add 0 χ.order j
    constructor
    · have hp1 : cs.wordProd (blockWord χ 0 (j + χ.order)) =
          cs.wordProd (blockWord χ 0 j) * w0 := by
        rw [hsplit1, cs.wordProd_append, (hN3 j).2]
      have hp2 : cs.wordProd (blockWord χ 0 (j + χ.order)) =
          w0 * cs.wordProd (blockWord χ χ.order j) := by
        rw [hsplit2, cs.wordProd_append, (hN3 0).2]
      have heq : cs.wordProd (blockWord χ 0 j) * w0 = w0 * cs.wordProd (blockWord χ χ.order j) :=
        hp1.symm.trans hp2
      rw [blockWord_add_two χ.order j]
      calc
        w0 * cs.wordProd (blockWord χ 0 j) * w0
            = w0 * (cs.wordProd (blockWord χ 0 j) * w0) := by group
        _ = (w0 * w0) * cs.wordProd (blockWord χ χ.order j) := by rw [heq]; group
        _ = cs.wordProd (blockWord χ χ.order j) := by rw [hw0, one_mul]
    · have hl_j : (blockWord χ j χ.order).length = cs.length w0 := by
        have hr := (hN3 j).1
        unfold CoxeterSystem.IsReduced at hr
        rw [← hr, (hN3 j).2]
      have hl_0 : (blockWord χ 0 χ.order).length = cs.length w0 := by
        have hr := (hN3 0).1
        unfold CoxeterSystem.IsReduced at hr
        rw [← hr, (hN3 0).2]
      have hlen1 : (blockWord χ 0 (j + χ.order)).length =
          (blockWord χ 0 j).length + cs.length w0 := by
        rw [hsplit1, List.length_append, hl_j]
      have hlen2 : (blockWord χ 0 (j + χ.order)).length =
          cs.length w0 + (blockWord χ χ.order j).length := by
        rw [hsplit2, List.length_append, hl_0]
      rw [blockWord_add_two χ.order j]
      omega
  have kept_le_rho {j k : ℕ} (hk : k ≤ j + χ.order) :
      bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k) := by
    have hord : χ.order = (k - j) + (χ.order - (k - j)) := by omega
    have hfull := (hN3 j).1
    rw [hord, blockWord_add] at hfull
    have hred : cs.IsReduced (blockWord χ j (k - j)) :=
      (isReduced_append_iff_left_right hfull).1
    exact ⟨blockWord χ j (k - j), keptWord cs χ C j k, hred, rfl,
      flatten_keptLetters_sublist (List.range' j (k - j)), rfl⟩
  have complementary_arc {j k : ℕ} (h2 : j + 2 ≤ k) (htop : k ≤ χ.order + 2) :
      bruhatLE cs ((keptProd cs χ C j k)⁻¹ * F16.longest cs Set.univ)
        ((rhoProd cs χ (j + 2) k)⁻¹ * F16.longest cs Set.univ) := by
    let w0 : W := F16.longest cs Set.univ
    let psi : B → B := F16.opp cs Set.univ
    let h : ℕ := χ.order
    have hw0_sq : w0 * w0 = 1 := F9.Glue.longest_mul_self cs
    have hw0_inv : w0⁻¹ = w0 := F9.Glue.longest_inv cs
    let L : W := rhoProd cs χ (j + 2) k
    let a : W := keptProd cs χ C 0 j
    let u : W := keptProd cs χ C j k
    let b : W := keptProd cs χ C k (h + 2)
    let ws : List B := blockWord χ k (h + 2 - k) ++ (blockWord χ 0 j).map psi
    let ws' : List B := keptWord cs χ C k (h + 2) ++ (keptWord cs χ C 0 j).map psi
    have hsub : ws'.Sublist ws := by
      refine List.Sublist.append
        (flatten_keptLetters_sublist (List.range' k (h + 2 - k))) ?_
      exact List.Sublist.map psi (flatten_keptLetters_sublist (List.range' 0 j))
    have haub : a * u * b = w0 := by
      have hkw1 := keptWord_split (Nat.zero_le j) (by omega : j ≤ h + 2)
      have hkw2 := keptWord_split (by omega : j ≤ k) htop
      have hprod := hword
      change cs.wordProd (keptWord cs χ C 0 (h + 2)) = w0 at hprod
      rw [hkw1, hkw2, cs.wordProd_append, cs.wordProd_append] at hprod
      simpa only [a, u, b, keptProd, mul_assoc] using hprod
    have hws'_prod : cs.wordProd ws' = u⁻¹ * w0 := by
      dsimp only [ws']
      rw [cs.wordProd_append, wordProd_map_opp]
      change b * (w0 * a * w0) = u⁻¹ * w0
      calc
        b * (w0 * a * w0)
            = u⁻¹ * a⁻¹ * (a * u * b) * w0 * a * w0 := by group
        _ = u⁻¹ * a⁻¹ * (w0 * w0) * a * w0 := by rw [haub]; group
        _ = u⁻¹ * w0 := by rw [hw0_sq]; group
    obtain ⟨hconj_prod, hconj_len⟩ := conj_blockWord_zero j
    have htail_eq : blockWord χ k ((h + 2 - k) + j) =
        blockWord χ k (h + 2 - k) ++ blockWord χ (h + 2) j := by
      have hkadd : k + (h + 2 - k) = h + 2 := by omega
      rw [blockWord_add, hkadd]
    have hws_eq_tail : cs.wordProd ws = cs.wordProd (blockWord χ k ((h + 2 - k) + j)) := by
      dsimp only [ws, psi]
      rw [cs.wordProd_append, wordProd_map_opp, hconj_prod, htail_eq, cs.wordProd_append]
    have hws_len_tail : ws.length = (blockWord χ k ((h + 2 - k) + j)).length := by
      dsimp only [ws]
      rw [List.length_append, List.length_map, hconj_len, htail_eq, List.length_append]
    have hsplit_j2 : blockWord χ (j + 2) h =
        blockWord χ (j + 2) (k - (j + 2)) ++ blockWord χ k ((h + 2 - k) + j) := by
      have harith1 : h = (k - (j + 2)) + ((h + 2 - k) + j) := by omega
      have harith2 : (j + 2) + (k - (j + 2)) = k := by omega
      conv_lhs => rw [harith1]
      rw [blockWord_add, harith2]
    have hL_ws : L * cs.wordProd ws = w0 := by
      have hp := (hN3 (j + 2)).2
      change cs.wordProd (blockWord χ (j + 2) h) = w0 at hp
      rw [hsplit_j2, cs.wordProd_append, ← hws_eq_tail] at hp
      exact hp
    have hws_prod : cs.wordProd ws = L⁻¹ * w0 := by
      calc
        cs.wordProd ws = L⁻¹ * (L * cs.wordProd ws) := by group
        _ = L⁻¹ * w0 := by rw [hL_ws]
    have hws_red : cs.IsReduced ws := by
      unfold CoxeterSystem.IsReduced
      have hr_j2 := (hN3 (j + 2)).1
      change cs.IsReduced (blockWord χ (j + 2) h) at hr_j2
      have hL_red : cs.IsReduced (blockWord χ (j + 2) (k - (j + 2))) := by
        rw [hsplit_j2] at hr_j2
        exact (isReduced_append_iff_left_right hr_j2).1
      unfold CoxeterSystem.IsReduced at hL_red
      have hL_len : cs.length L = (blockWord χ (j + 2) (k - (j + 2))).length := hL_red
      have hw0_len : cs.length w0 = cs.length L + ws.length := by
        have hr_eq : cs.length (cs.wordProd (blockWord χ (j + 2) h)) =
            (blockWord χ (j + 2) h).length := (hN3 (j + 2)).1
        rw [(hN3 (j + 2)).2] at hr_eq
        change cs.length w0 = (blockWord χ (j + 2) h).length at hr_eq
        rw [hr_eq, hsplit_j2, List.length_append, ← hL_len, ← hws_len_tail]
      have hinv_eq : (L⁻¹ * w0)⁻¹ = w0 * L := by
        rw [mul_inv_rev, inv_inv, hw0_inv]
      have hlen_L : cs.length (w0 * L) + cs.length L = cs.length w0 :=
        (F9.Glue.longest_univ_spec cs).1 L
      have hlen_inv : cs.length (L⁻¹ * w0) = cs.length (w0 * L) := by
        rw [← cs.length_inv (L⁻¹ * w0), hinv_eq]
      rw [hws_prod, hlen_inv]
      omega
    exact ⟨ws, ws', hws_red, hws_prod, hsub, hws'_prod⟩
  exact ⟨kept_le_rho hk, complementary_arc h2 htop⟩

omit [Fintype B] [Finite W] in
theorem weight_pairing_bruhat_step [DecidableEq B] (ω : B → B →₀ ℝ)
    (hω : F81.IsFundamentalWeights M ω) {x y : W} (hxy : F81.bruhatStep cs x y) (i j : B) :
    F16.CoxeterMatrix.geometricForm M (ω i) (F16.CoxeterSystem.geometricRepresentation cs y (ω j)) ≤
    F16.CoxeterMatrix.geometricForm M (ω i) (F16.CoxeterSystem.geometricRepresentation cs x (ω j)) := by
  obtain ⟨t, ht, hxt, hlt⟩ := hxy
  obtain ⟨l, hr, hy⟩ := cs.exists_isReduced y
  have hinv : cs.IsRightInversion (cs.wordProd l) t := by
    refine ⟨ht, ?_⟩
    rw [← hy, ← hxt]
    exact hlt
  obtain ⟨n, hn, he⟩ := F2.CoxParabolic.strongExchange_right cs hinv
  obtain ⟨u, s, v, hl, hd⟩ : ∃ (u : List B) (s : B) (v : List B),
      l = u ++ s :: v ∧ l.eraseIdx n = u ++ v := by
    refine ⟨l.take n, l[n], l.drop (n + 1), ?_, List.eraseIdx_eq_take_drop_succ l n⟩
    rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
  have h1 : y = cs.wordProd (u ++ s :: v) := hy.trans (congrArg cs.wordProd hl)
  have h0 : x = cs.wordProd (u ++ v) :=
    hxt.trans ((congrArg (· * t) hy).trans (he.trans (congrArg cs.wordProd hd)))
  have hr' : cs.IsReduced (u ++ s :: v) := hl ▸ hr
  have hr'' : cs.IsReduced ((u ++ [s]) ++ v) := by simpa only [List.append_assoc, List.singleton_append] using hr'
  have hu : cs.IsReduced (u ++ [s]) := by simpa only [List.take_left] using hr''.take (u ++ [s]).length
  have hv : cs.IsReduced (s :: v) := by simpa only [List.drop_left] using hr'.drop u.length
  have pos (z : List B) (hz : cs.IsReduced (z ++ [s])) :
      F16.IsNonneg (F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd z) (simpleRoot s)) := by
    apply F16.Glue.nonneg_of_length_lt
    have hh := hz.eq
    simp only [cs.wordProd_append, cs.wordProd_singleton, List.length_append, List.length_singleton] at hh
    have := cs.length_wordProd_le z
    omega
  have hA : 0 ≤ F16.CoxeterMatrix.geometricForm M (ω i)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd u) (simpleRoot s)) := by
    rw [F16.Glue.geometricForm_comm, F44.Orth.form_weight hω]
    exact pos u hu i
  have hB : 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot s)
      (F16.CoxeterSystem.geometricRepresentation cs (cs.wordProd v) (ω j)) := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (cs.wordProd v)⁻¹,
      F16.Glue.geometricRepresentation_inv_apply_apply, F44.Orth.form_weight hω, ← cs.wordProd_reverse]
    exact pos v.reverse (by simpa only [List.reverse_cons] using hv.reverse) j
  rw [h0, h1]
  simp only [cs.wordProd_append, cs.wordProd_cons, F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul, smul_eq_mul]
  nlinarith [mul_nonneg hA hB]

theorem window_pairing_bounds [DecidableEq B] (ω : B → B →₀ ℝ) (hω : F81.IsFundamentalWeights M ω)
    (hN3 : F81.SteinbergWord cs χ) (C : Finset (B →₀ ℝ))
    (hword : F81.keptProd cs χ C 0 (χ.order + 2) = F16.longest cs Set.univ)
    {j k : ℕ} (h2 : j + 2 ≤ k) (hk : k ≤ j + χ.order) (htop : k ≤ χ.order + 2) (i s : B) :
    let f (w : W) := F16.CoxeterMatrix.geometricForm M (ω i) (F16.CoxeterSystem.geometricRepresentation cs w (ω s))
    f (F81.rhoProd cs χ j k) ≤ f (F81.keptProd cs χ C j k) ∧
      f (F81.keptProd cs χ C j k) ≤ f (F81.rhoProd cs χ (j + 2) k) := by
  classical
  have bruhatStep_mul_simple {w : W} (i : B)
      (h : cs.length (w * cs.simple i) < cs.length w) : bruhatStep cs (w * cs.simple i) w := by
    exact ⟨cs.simple i, cs.isReflection_simple i, rfl, h⟩
  have lift_step {x y : W} (h : bruhatStep cs x y) (s : B) :
      bruhatT cs (x * cs.simple s) y ∨ bruhatT cs (x * cs.simple s) (y * cs.simple s) := by
    classical
    by_cases heq : x * cs.simple s = y
    · exact Or.inl (heq ▸ Relation.ReflTransGen.refl)
    by_cases hdown : cs.length (x * cs.simple s) < cs.length x
    · exact Or.inl ((Relation.ReflTransGen.single (bruhatStep_mul_simple s hdown)).tail h)
    obtain ⟨t, ht, hxy, hlen⟩ := h
    let t' := cs.simple s * t * cs.simple s
    have ht' : cs.IsReflection t' := by
      simpa only [cs.inv_simple] using ht.conj (cs.simple s)
    have he : x * cs.simple s = (y * cs.simple s) * t' := by
      rw [hxy]
      simp only [t', mul_assoc, cs.simple_mul_simple_cancel_left]
    by_cases hlt : cs.length (x * cs.simple s) < cs.length (y * cs.simple s)
    · exact Or.inr (Relation.ReflTransGen.single ⟨t', ht', he, hlt⟩)
    exfalso
    have hne : cs.length (x * cs.simple s) ≠ cs.length (y * cs.simple s) := by
      rw [he]
      exact ht'.length_mul_left_ne _
    have hxlen := cs.length_mul_simple x s
    have hylen := cs.length_mul_simple y s
    have hxeq : cs.length (x * cs.simple s) = cs.length y := by omega
    have hydec : cs.length (y * cs.simple s) + 1 = cs.length y := by omega
    obtain ⟨z, hz, hyz⟩ := cs.exists_isReduced (y * cs.simple s)
    have hw : cs.wordProd (z ++ [s]) = y := by
      rw [cs.wordProd_append, cs.wordProd_singleton, ← hyz, cs.simple_mul_simple_cancel_right]
    have hinv : cs.IsRightInversion (cs.wordProd (z ++ [s])) t := by
      refine ⟨ht, ?_⟩
      rw [hw, ← hxy]
      exact hlen
    obtain ⟨j, hj, hdelete⟩ := F2.CoxParabolic.strongExchange_right cs hinv
    rw [hw, ← hxy] at hdelete
    have hjle : j ≤ z.length := by
      simp only [List.length_append, List.length_singleton] at hj
      omega
    by_cases hjend : j = z.length
    · apply heq
      rw [hdelete, hjend, List.eraseIdx_append_of_length_le le_rfl]
      simp only [Nat.sub_self, List.eraseIdx_zero, List.tail_cons, List.append_nil, ← hyz,
        cs.simple_mul_simple_cancel_right]
    · have hjlt : j < z.length := by omega
      have hprod : x * cs.simple s = cs.wordProd (z.eraseIdx j) := by
        rw [hdelete, List.eraseIdx_append_of_lt_length hjlt, cs.wordProd_append,
          cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
      have hb := cs.length_wordProd_le (z.eraseIdx j)
      rw [← hprod, List.length_eraseIdx_of_lt hjlt] at hb
      have hzlen := hz.eq
      rw [← hyz] at hzlen
      omega
  have lift_chain {x y : W} (h : bruhatT cs x y) (s : B) :
      bruhatT cs (x * cs.simple s) y ∨ bruhatT cs (x * cs.simple s) (y * cs.simple s) := by
    induction h with
    | refl => exact Or.inr Relation.ReflTransGen.refl
    | @tail y z hxy hyz ih =>
      rcases ih with ih | ih
      · exact Or.inl (ih.tail hyz)
      · rcases lift_step hyz s with hy | hy
        · exact Or.inl (ih.trans hy)
        · exact Or.inr (ih.trans hy)
  have subwordToChain : SubwordToChain cs := by
    intro ws
    induction ws using List.reverseRecOn with
    | nil =>
      intro ws' hred hsub
      have he : ws' = [] := List.sublist_nil.mp hsub
      subst ws'
      exact Relation.ReflTransGen.refl
    | append_singleton ws s ih =>
      intro ws' hred hsub
      have hred0 : cs.IsReduced ws := by
        simpa only [List.take_left] using hred.take ws.length
      have hlen0 := hred0.eq
      have hlen := hred.eq
      simp only [List.length_append, List.length_singleton] at hlen
      have hstep : bruhatStep cs (cs.wordProd ws) (cs.wordProd (ws ++ [s])) := by
        have he : cs.wordProd (ws ++ [s]) * cs.simple s = cs.wordProd ws := by
          rw [cs.wordProd_append, cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]
        have hlt : cs.length (cs.wordProd (ws ++ [s]) * cs.simple s) <
            cs.length (cs.wordProd (ws ++ [s])) := by rw [he]; omega
        simpa only [he] using bruhatStep_mul_simple s hlt
      obtain ⟨r1, r2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
      rcases List.sublist_singleton.mp h2 with rfl | rfl
      · rw [List.append_nil]
        exact (ih r1 hred0 h1).tail hstep
      · rw [cs.wordProd_append, cs.wordProd_singleton]
        rcases lift_chain (ih r1 hred0 h1) s with h | h
        · exact h.tail hstep
        · simpa only [cs.wordProd_append, cs.wordProd_singleton] using h
  have length_longest_mul (v : W) :
      cs.length (F16.longest cs Set.univ * v) + cs.length v = cs.length (F16.longest cs Set.univ) := by
    simpa [F16.Glue.longest_eq_F9] using (F9.Glue.longest_univ_spec cs).1 v
  have bruhatStep_longest {x y : W} (h : bruhatStep cs x y) :
      bruhatStep cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x) := by
    obtain ⟨t, ht, hxy, hlen⟩ := h
    refine ⟨t, ht, ?_, ?_⟩
    · have htinv : t⁻¹ = t := CoxeterSystem.IsReflection.inv ht
      have hy : y = x * t⁻¹ := by
        rw [hxy, mul_assoc, mul_inv_cancel, mul_one]
      rw [hy, mul_assoc, htinv]
    · have hx := length_longest_mul x
      have hy := length_longest_mul y
      omega
  have bruhatT_longest {x y : W} (h : bruhatT cs x y) :
      bruhatT cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x) := by
    unfold bruhatT at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (bruhatStep_longest hstep) ih
  have bruhatInv : BruhatInv cs := by
    rintro x y ⟨ws, ws', hr, hy, hs, hx⟩
    refine ⟨ws.reverse, ws'.reverse, (cs.isReduced_reverse_iff ws).mpr hr, ?_, hs.reverse, ?_⟩
    · rw [cs.wordProd_reverse, hy]
    · rw [cs.wordProd_reverse, hx]
  have chain {a b : W} (h : bruhatLE cs a b) : bruhatT cs a b := by
    obtain ⟨l, l', hl, rfl, hs, rfl⟩ := h
    exact subwordToChain l l' hl hs
  have decreasing {a b : W} (h : bruhatT cs a b) :
      F16.CoxeterMatrix.geometricForm M (ω i) (F16.CoxeterSystem.geometricRepresentation cs b (ω s)) ≤
      F16.CoxeterMatrix.geometricForm M (ω i) (F16.CoxeterSystem.geometricRepresentation cs a (ω s)) := by
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact (weight_pairing_bruhat_step ω hω hstep i s).trans ih
  obtain ⟨hu, hl⟩ := window_subwords hN3 C hword h2 hk htop
  have hlo := bruhatT_longest (chain (bruhatInv _ _ hl))
  have hw0inv : (F16.longest cs Set.univ)⁻¹ = F16.longest cs Set.univ := F9.Glue.longest_inv cs
  have hw0sq : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 := F9.Glue.longest_mul_self cs
  simp only [mul_inv_rev, inv_inv, hw0inv, ← mul_assoc, hw0sq, one_mul] at hlo
  exact ⟨decreasing (chain hu), decreasing hlo⟩

theorem window_pairing_of_perp [DecidableEq B] (ω : B → B →₀ ℝ) (hω : F81.IsFundamentalWeights M ω)
    (hN3 : F81.SteinbergWord cs χ) (C : Finset (B →₀ ℝ))
    (hword : F81.keptProd cs χ C 0 (χ.order + 2) = F16.longest cs Set.univ)
    {j k : ℕ} (h2 : j + 2 ≤ k) (hk : k ≤ j + χ.order) (htop : k ≤ χ.order + 2)
    {tp : B} (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B)
    (hz : F16.CoxeterMatrix.geometricForm M (simpleRoot tp)
      (F16.CoxeterSystem.geometricRepresentation cs (F81.rhoProd cs χ j k) (ω tq)) = 0) :
    F16.CoxeterMatrix.geometricForm M (ω tp)
      (F16.CoxeterSystem.geometricRepresentation cs (F81.keptProd cs χ C j k) (ω tq)) =
    F16.CoxeterMatrix.geometricForm M (ω tp)
      (F16.CoxeterSystem.geometricRepresentation cs (F81.rhoProd cs χ j k) (ω tq)) := by
  have colour_succ' (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
    have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
    simp only [he, decide_not]
  have word_block' (k : ℕ) :
      cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
    classical
    let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
    have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
      intro a ha b hb _
      have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
      have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
      exact χ.comm a b (ha'.trans hb'.symm)
    have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
    simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm
  have blockWord_two (j n : ℕ) :
      blockWord χ j (n + 1 + 1) = blockLetters χ j ++ (blockLetters χ (j + 1) ++ blockWord χ (j + 2) n) := by
    rfl
  have rho_split {j k : ℕ} (h2 : j + 2 ≤ k) :
      rhoProd cs χ j k =
        χ.prod (decide (j % 2 = 1)) * χ.prod (decide ((j + 1) % 2 = 1)) * rhoProd cs χ (j + 2) k := by
    unfold rhoProd
    rw [show k - j = (k - (j + 2)) + 1 + 1 by omega, blockWord_two, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_append, word_block', word_block', mul_assoc]
  have colour_ne_succ {j : ℕ} {tp : B}
      (htp : χ.colour tp = decide (j % 2 = 1)) : χ.colour tp ≠ decide ((j + 1) % 2 = 1) := by
    rw [colour_succ', ← htp]
    cases χ.colour tp <;> decide
  have endpoint_identity {j k : ℕ} (h2 : j + 2 ≤ k) {tp : B}
      (htp : χ.colour tp = decide (j % 2 = 1)) (tq : B) :
      CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
        CoxeterMatrix.geometricForm M (ω tp)
            (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
          2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
            (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) := by
    have hg : χ.prod (decide (j % 2 = 1)) * χ.prod (decide (j % 2 = 1)) = 1 := F44.Bridge.prod_mul_self cs χ _
    have hgω := F44.Orth.prod_weight_eq cs χ hω htp
    have hgα : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (j % 2 = 1))) (simpleRoot tp) =
        -simpleRoot tp :=
      F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ _ (Finset.mem_univ tp) htp
    have h1fix := F44.Orth.prod_weight_ne cs χ hω (colour_ne_succ htp)
    have hL : CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) =
        CoxeterMatrix.geometricForm M (ω tp)
          (CoxeterSystem.geometricRepresentation cs (χ.prod (decide ((j + 1) % 2 = 1)))
            (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq))) := by
      conv_rhs => rw [← h1fix]
      rw [Glue.geometricForm_geometricRepresentation]
    rw [rho_split h2, mul_assoc, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_mul_apply, ← F44.Orth.form_selfAdj cs hg, ← F44.Orth.form_selfAdj cs hg, hgω, hgα, hL]
    simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      smul_eq_mul]
    ring
  obtain ⟨lo, hi⟩ := window_pairing_bounds ω hω hN3 C hword h2 hk htop tp tq
  have he := endpoint_identity h2 htp tq
  rw [hz, mul_zero, add_zero] at he
  exact le_antisymm (hi.trans_eq he.symm) lo

theorem cluster_gram_pairing (hM : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {p q : ℕ}
    (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) :
    F16.CoxeterMatrix.geometricForm M (HXT61.labelY cs χ C p e) (HXT61.labelY cs χ C q f) =
      F16.CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  obtain ⟨hLev, hLab, hX, hEu, hN3, hfull⟩ := cluster_word_coordinates (χ := χ) hM ω hω
  have hWE : F81.WindowEuler cs χ ω := by
    intro C hC j k i s h2 hk htop hcol hz
    exact window_pairing_of_perp ω hω hN3 C (hfull C (mem_clusters_iff_label_cluster.mpr hC))
      h2 hk htop hcol s hz
  have hFX : F81.FormXvCompat cs χ := fun _ _ he hf hc _ _ hp hqp hep hfq =>
    HXT90.form_xv_eq_zero_of_compat cs χ (HXT62.cluster_pairwise cs hM χ) he hf hc hp hqp hep hfq
  have colour_succ (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
    have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
    simp only [he, decide_not]
  have colour_two (k : ℕ) : decide ((k + 2) % 2 = 1) = decide (k % 2 = 1) := by
    rw [show (k + 2) % 2 = k % 2 by omega]
  have mem_blockLetters (k : ℕ) (t : B) :
      t ∈ blockLetters χ k ↔ χ.colour t = decide (k % 2 = 1) := by
    simp [blockLetters]
  have block_comm (k : ℕ) :
      ∀ a ∈ blockLetters χ k, ∀ b ∈ blockLetters χ k, Commute (cs.simple a) (cs.simple b) := by
    intro a ha b hb
    exact χ.comm a b (((mem_blockLetters k a).mp ha).trans ((mem_blockLetters k b).mp hb).symm)
  have word_block (k : ℕ) :
      cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
    classical
    let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
    have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
      intro a ha b hb _
      have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
      have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
      exact χ.comm a b (ha'.trans hb'.symm)
    have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
    simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm
  have words_succ (f : ℕ → List B) (i n : ℕ) :
      cs.wordProd (((List.range' i (n + 1)).map f).flatten) =
        cs.wordProd (((List.range' i n).map f).flatten) * cs.wordProd (f (i + n)) := by
    rw [← List.range'_append (s := i) (m := n) (n := 1)]
    simp [List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]
  have keptProd_empty (C : Finset (B →₀ ℝ))
      (i j : ℕ) (hji : j ≤ i) : keptProd cs χ C i j = 1 := by
    simp [keptProd, keptWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]
  have rhoProd_empty (i j : ℕ) (hji : j ≤ i) : rhoProd cs χ i j = 1 := by
    simp [rhoProd, blockWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]
  have rhoProd_succ (i j : ℕ) (hij : i ≤ j) :
      rhoProd cs χ i (j + 1) = rhoProd cs χ i j * χ.prod (decide (j % 2 = 1)) := by
    unfold rhoProd blockWord
    rw [show j + 1 - i = (j - i) + 1 by omega, words_succ,
      show i + (j - i) = j by omega, word_block]
  have rhoProd_single (i : ℕ) :
      rhoProd cs χ i (i + 1) = χ.prod (decide (i % 2 = 1)) := by
    rw [rhoProd_succ i i le_rfl, rhoProd_empty i i le_rfl, one_mul]
  have keptProd_single (C : Finset (B →₀ ℝ)) (k : ℕ) :
      keptProd cs χ C k (k + 1) = cs.wordProd (keptLetters cs χ C k) := by
    simp [keptProd, keptWord]
  have blockLetters_two (i : ℕ) :
      blockLetters χ (i + 2) = blockLetters χ i := by
    simp only [blockLetters, colour_two]
  have blockWord_two (i n : ℕ) :
      blockWord χ (i + 2) n = blockWord χ i n := by
    unfold blockWord
    simp only [List.range'_eq_map_range, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro k _
    rw [show i + 2 + k = (i + k) + 2 by omega, blockLetters_two]
  have rhoProd_two (i j : ℕ) :
      rhoProd cs χ (i + 2) (j + 2) = rhoProd cs χ i j := by
    simp only [rhoProd, show j + 2 - (i + 2) = j - i by omega, blockWord_two]
  have window_action (p q : ℕ)
      (hqp : q ≤ p) (hp : p ≤ χ.order + 1) (t : B) (ht : χ.colour t = decide (p % 2 = 1)) :
      CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (min (p + 2) (χ.order + 2))) (ω t) =
        CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω t) := by
    by_cases hph : p ≤ χ.order
    · rw [Nat.min_eq_left (by omega), rhoProd_two]
    · have he : p = χ.order + 1 := by omega
      have hne : χ.colour t ≠ decide ((p + 1) % 2 = 1) := by
        rw [ht, colour_succ]
        cases decide (p % 2 = 1) <;> decide
      have hfix := F44.Orth.prod_weight_ne cs χ hω hne
      by_cases hq : q < p
      · calc
          _ = CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (p + 1)) (ω t) := by
            rw [Nat.min_eq_right (by omega), show χ.order + 2 = p + 1 by omega]
          _ = CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (p + 2)) (ω t) := by
            rw [show p + 2 = (p + 1) + 1 by omega, rhoProd_succ (q + 2) (p + 1) (by omega),
              Glue.geometricRepresentation_mul_apply, hfix]
          _ = _ := by rw [rhoProd_two]
      · have hqe : q = p := by omega
        subst q
        rw [rhoProd_empty (p + 2) _ (by omega), rhoProd_empty p p le_rfl]
  have form_pair_of_long_window (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (p q : ℕ) (hqp : q ≤ p) (hp : p ≤ χ.order + 1)
      (te tf : B) (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1))
      (he : posRoot cs χ p te ∈ aPos cs) (hf : posRoot cs χ q tf ∈ aPos cs)
      (hef : Compat χ (posRoot cs χ p te) (posRoot cs χ q tf))
      (hwin : q + 2 + 2 ≤ min (p + 2) (χ.order + 2)) :
      CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
        CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) := by
    have helev := (hLev hM p hp _).mpr ⟨te, hte, rfl⟩
    have hflev := (hLev hM q (by omega) _).mpr ⟨tf, htf, rfl⟩
    have hE := hFX _ _ he hf hef p q hp hqp
      helev hflev
    rw [hEu hω p q hqp te tf hte] at hE
    have hEw : CoxeterMatrix.geometricForm M (simpleRoot tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (min (p + 2) (χ.order + 2))) (ω te)) = 0 := by
      rw [window_action p q hqp hp te hte]
      linarith
    have hw := hWE C hC (q + 2) (min (p + 2) (χ.order + 2)) tf te hwin (by omega)
      (Nat.min_le_right _ _) (by rw [colour_two]; exact htf) hEw
    rw [hLab hM hω C p q hqp hp te tf hte htf, hX hω p q hqp te tf hte htf,
      hw, window_action p q hqp hp te hte]
  have word_apply (l : List B) (hn : l.Nodup)
      (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) (v : B →₀ ℝ) :
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v =
        v - ∑ t ∈ l.toFinset, (2 * CoxeterMatrix.geometricForm M (simpleRoot t) v) • simpleRoot t := by
    have hcomm : (l.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
      intro a ha b hb _
      exact hc a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
    have h := F70.Ncp.noncommProd_apply cs l.toFinset hcomm v
    rw [Finset.noncommProd_toFinset l cs.simple hcomm hn] at h
    exact h
  have word_weight_fix (l : List B) (hn : l.Nodup)
      (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) (t : B) (ht : t ∉ l) :
      CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (ω t) = ω t := by
    rw [word_apply l hn hc]
    have hz : ∑ a ∈ l.toFinset, (2 * CoxeterMatrix.geometricForm M (simpleRoot a) (ω t)) • simpleRoot a = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      have hat : a ≠ t := by rintro rfl; exact ht (List.mem_toFinset.mp ha)
      rw [hω t a]
      simp [hat]
    rw [hz, sub_zero]
  have word_form_ne (l : List B) (hn : l.Nodup)
      (hc : ∀ a ∈ l, ∀ b ∈ l, Commute (cs.simple a) (cs.simple b)) (te tf : B) (hne : te ≠ tf) :
      CoxeterMatrix.geometricForm M (ω tf) (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (ω te)) =
        CoxeterMatrix.geometricForm M (ω tf) (ω te) := by
    rw [word_apply l hn hc, map_sub, map_sum]
    have hz : ∑ a ∈ l.toFinset, CoxeterMatrix.geometricForm M (ω tf)
        ((2 * CoxeterMatrix.geometricForm M (simpleRoot a) (ω te)) • simpleRoot a) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      rw [map_smul, smul_eq_mul, Glue.geometricForm_comm (M := M) (ω tf) (simpleRoot a), hω tf a, hω te a]
      split_ifs <;> simp_all
    rw [hz, sub_zero]
  have kept_mem_block (C : Finset (B →₀ ℝ)) (j : ℕ) {t : B} (ht : t ∈ keptLetters cs χ C j) : t ∈ blockLetters χ j :=
    (List.mem_filter.mp ht).1
  have kept_comm (C : Finset (B →₀ ℝ)) (j : ℕ) :
      ∀ a ∈ keptLetters cs χ C j, ∀ b ∈ keptLetters cs χ C j, Commute (cs.simple a) (cs.simple b) := by
    intro a ha b hb
    exact block_comm j a (kept_mem_block C j ha) b (kept_mem_block C j hb)
  have kept_nodup (C : Finset (B →₀ ℝ)) (j : ℕ) :
      (keptLetters cs χ C j).Nodup := (Finset.nodup_toList _).filter _
  have kept_small_fix (C : Finset (B →₀ ℝ)) (j k : ℕ)
      (hk : k ≤ j + 1) (t : B) (ht : χ.colour t ≠ decide (j % 2 = 1)) :
      CoxeterSystem.geometricRepresentation cs (keptProd cs χ C j k) (ω t) = ω t := by
    by_cases hkj : k ≤ j
    · rw [keptProd_empty C j k hkj, Glue.geometricRepresentation_one_apply]
    · have hk' : k = j + 1 := by omega
      subst k
      rw [keptProd_single]
      apply word_weight_fix _ (kept_nodup C j) (kept_comm C j)
      intro hmem
      exact ht ((mem_blockLetters j t).mp (kept_mem_block C j hmem))
  have gram_ordered (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (p q : ℕ) (hqp : q ≤ p) (hp : p ≤ χ.order + 1)
      (te tf : B) (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1))
      (he : posRoot cs χ p te ∈ aPos cs) (hf : posRoot cs χ q tf ∈ aPos cs)
      (hef : Compat χ (posRoot cs χ p te) (posRoot cs χ q tf)) :
      CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
        CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) := by
    by_cases hwin : q + 2 + 2 ≤ min (p + 2) (χ.order + 2)
    · exact form_pair_of_long_window
        C hC p q hqp hp te tf hte htf he hf hef hwin
    rw [hLab hM hω C p q hqp hp te tf hte htf, hX hω p q hqp te tf hte htf]
    congr 1
    by_cases heq : p = q
    · subst p
      rw [keptProd_empty C (q + 2) _ (Nat.min_le_left _ _), rhoProd_empty q q le_rfl]
    by_cases hone : p = q + 1
    · have hne : χ.colour te ≠ decide ((q + 2) % 2 = 1) := by
        rw [hte, hone, colour_succ, colour_two]
        cases decide (q % 2 = 1) <;> decide
      rw [kept_small_fix C (q + 2) _ (by omega) te hne, hone, rhoProd_single,
        F44.Orth.prod_weight_ne cs χ hω (by simpa only [colour_two] using hne)]
    have hpq : p = q + 2 := by omega
    have hcut : min (p + 2) (χ.order + 2) = (q + 2) + 1 := by omega
    have hcol : χ.colour te = decide ((q + 2) % 2 = 1) := by rw [hte, hpq]
    have hE := hFX _ _ he hf hef p q hp hqp
      ((hLev hM p hp _).mpr ⟨te, hte, rfl⟩) ((hLev hM q (by omega) _).mpr ⟨tf, htf, rfl⟩)
    rw [hEu hω p q hqp te tf hte, ← window_action p q hqp hp te hte,
      hcut, rhoProd_single, F44.Orth.prod_weight_eq cs χ hω hcol] at hE
    have hne : te ≠ tf := by
      intro heq
      subst tf
      rw [map_sub, map_smul, smul_eq_mul, hω te te, Glue.geometricForm_simpleRoot_self] at hE
      norm_num at hE
    rw [← window_action p q hqp hp te hte, hcut, keptProd_single, rhoProd_single]
    rw [word_form_ne _ (kept_nodup C (q + 2)) (kept_comm C (q + 2)) te tf hne,
      F44.Orth.prod_weight_eq cs χ hω hcol, map_sub, map_smul, smul_eq_mul,
      Glue.geometricForm_comm (M := M) (ω tf) (simpleRoot te), hω tf te]
    simp [hne]
  have hCl : F81.IsCluster χ C := mem_clusters_iff_label_cluster.mp hC
  change F16.CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) = _
  obtain ⟨te, hte, rfl⟩ := (hLev hM p hp e).mp hep
  obtain ⟨tf, htf, rfl⟩ := (hLev hM q hq f).mp hfq
  by_cases hqp : q ≤ p
  · exact gram_ordered C hCl p q hqp hp te tf hte htf he hf hef
  · rw [Glue.geometricForm_comm (M := M) (labelY cs χ C p _),
      Glue.geometricForm_comm (M := M) (xv χ (posRoot cs χ p te))]
    exact gram_ordered C hCl q p (by omega) hq tf te htf hte hf he (((F49.compat_c1 cs χ).1 _ he _ hf).mp hef)

theorem partner_exists (hM : IsIrreducible M) {C D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) : ∃ ρ : W, Partner χ C D ρ := by
  apply partner_of_gram hM _ hC hD
  intro E hE e he f hf hef p q hp hq hep hfq
  exact cluster_gram_pairing hM (mem_clusters_iff_label_cluster.mpr hE) he hf hef hp hq hep hfq

end ClusterWord

omit [Finite W] in
theorem vtx_injective (u : W) : Function.Injective (vtx χ u) :=
  fun _ _ h => congrArg CPFVtx.root h

attribute [local instance high] LinearOrder.toDecidableEq

omit [Finite W] in
theorem osign_erase {C : Finset (B →₀ ℝ)} {a : B →₀ ℝ} (ha : a ∈ C) (u : W) :
    osign χ C u * F1.sign (cfacet χ C u) (vtx χ u a) =
      F1.sign C a * osign χ (C.erase a) u := by
  classical
  let e := Equiv.ofInjective (vtx χ u) (vtx_injective u)
  have h := F4.RelChain.relSign_sign e C a ha
  have hs : F1.sign (C.map e.toEmbedding) (e a) = F1.sign (cfacet χ C u) (vtx χ u a) := by
    simp only [F1.sign, cfacet, Finset.card_filter, Finset.sum_map, Equiv.coe_toEmbedding,
      Finset.sum_image (vtx_injective u).injOn]
    rfl
  rw [hs] at h
  have he (S : Finset (B →₀ ℝ)) : F4.RelChain.relSign e S = osign χ S u := by
    unfold F4.RelChain.relSign osign
    apply congrArg ((-1 : ℤ) ^ ·)
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter]
    rfl
  simpa only [he] using h

omit [Finite W] in
theorem roots_cfacet (C : Finset (B →₀ ℝ)) (u : W) :
    (cfacet χ C u).image CPFVtx.root = C := by
  classical
  simp [cfacet, Finset.image_image, vtx, Function.comp_def]

theorem cfacet_mem_faces {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (u : W) :
    cfacet χ C u ∈ F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := by
  classical
  obtain ⟨hg, hc⟩ := cluster_iff_top_face.1 hC
  apply Finset.mem_filter.mpr
  constructor
  · apply (F16.CpfApi.mem_cpf_iff cs χ _).2
    refine ⟨C, hg, u * χ.prod false, fun v => ?_⟩
    simp [cfacet, vtx, lpt]
  · rw [cfacet, Finset.card_image_of_injective _ (vtx_injective u), hc]
    omega

omit [Finite W] in
theorem osign_eq_on {C : Finset (B →₀ ℝ)} {u v : W}
    (h : ∀ a ∈ C, vtx χ u a = vtx χ v a) : osign χ C u = osign χ C v := by
  classical
  unfold osign
  apply congrArg ((-1 : ℤ) ^ ·)
  apply congrArg Finset.card
  ext ⟨a,b⟩
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;> simp [ha, hb, h]

theorem LKc_of_partners (hirr : IsIrreducible M) {D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (r : Finset (B →₀ ℝ) → W) (hr : ∀ C ∈ clusters χ, Partner χ C D (r C))
    (o : Finset (B →₀ ℝ) → ℤ) (z : W) (s : Finset (CPFVtx B)) :
    LKc χ o D z s = ∑ C ∈ clusters χ,
      if cfacet χ C (z * (r C)⁻¹) = s then o C * osign χ C (z * (r C)⁻¹) else 0 := by
  classical
  let : Fintype W := Fintype.ofFinite W
  unfold LKc
  apply Finset.sum_congr rfl
  intro C hC
  have hs : (Finset.univ.filter (fun u : W => Partner χ C D u)) = {r C} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => partner_unique hirr hC hD h (hr C hC), fun h => h ▸ hr C hC⟩
  rw [hs, Finset.sum_singleton]

theorem top_cycle_incidence_sum {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o)
    {R : Finset (B →₀ ℝ)} (hR : R ∈ F1.faces (gammaC χ) ((Fintype.card B : ℤ) - 2)) :
    (∑ C ∈ clusters χ, ∑ a ∈ C, if C.erase a = R then o C * F1.sign C a else 0) = 0 := by
  classical
  have he : clusters χ = F1.faces (gammaC χ) ((Fintype.card B : ℤ) - 1) := by
    ext C
    rw [cluster_iff_top_face, F1.faces, Finset.mem_filter]
    constructor <;> rintro ⟨hm, hc⟩ <;> exact ⟨hm, by omega⟩
  have hh := congrFun ho ⟨R, hR⟩
  rw [F1.Bridge.bd_apply'] at hh
  simp only [F1.bdMatrix, Finset.sum_mul, ite_mul, zero_mul, Pi.zero_apply] at hh
  rw [he]
  rw [← Finset.sum_coe_sort]
  simpa only [mul_comm] using hh

theorem boundary_LKc_apply (hirr : IsIrreducible M) {D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (r : Finset (B →₀ ℝ) → W) (hr : ∀ C ∈ clusters χ, Partner χ C D (r C))
    (o : Finset (B →₀ ℝ) → ℤ) (z : W)
    (T : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 2)) :
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
      (fun s => LKc χ o D z s.1) T =
      ∑ C ∈ clusters χ, ∑ a ∈ C, if cfacet χ (C.erase a) (z * (r C)⁻¹) = T.val
        then o C * F1.sign C a * osign χ (C.erase a) (z * (r C)⁻¹) else 0 := by
  classical
  rw [F1.Bridge.bd_apply']
  simp_rw [LKc_of_partners hirr hD r hr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C hC => ?_
  let u := z * (r C)⁻¹
  let s : F1.faces (cpf cs χ) ((Fintype.card B : ℤ) - 1) := ⟨cfacet χ C u, cfacet_mem_faces hC u⟩
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) (fun t _ hts => by
    have hne : cfacet χ C u ≠ t.val := fun h => hts (Subtype.ext h.symm)
    simp [u] at hne
    simp only [ite_eq_right hne, mul_zero])]
  change F1.bdMatrix _ _ _ T s * (if cfacet χ C u = cfacet χ C u then _ else _) = _
  rw [ite_eq_left rfl]
  change (∑ v ∈ (C.image (vtx χ u)), if (cfacet χ C u).erase v = T.val
    then F1.sign (cfacet χ C u) v else 0) * (o C * osign χ C u) = _
  rw [Finset.sum_image (vtx_injective u).injOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : (cfacet χ C u).erase (vtx χ u a) = cfacet χ (C.erase a) u :=
    (Finset.image_erase (vtx_injective u) C a).symm
  rw [he]
  by_cases ht : cfacet χ (C.erase a) u = T.val
  · simp only [u] at ht ⊢
    simp only [ht, ite_true]
    have h := osign_erase (χ := χ) ha u
    dsimp [u] at h
    linear_combination o C * h
  · simp only [u] at ht ⊢
    simp only [ite_eq_right ht, zero_mul]

theorem cycle_of_partner_exists (hirr : IsIrreducible M) {D : Finset (B →₀ ℝ)}
    (hD : D ∈ clusters χ) (hex : ∀ C ∈ clusters χ, ∃ ρ : W, Partner χ C D ρ)
    {o : Finset (B →₀ ℝ) → ℤ} (ho : IsTopCycle χ o) (z : W) :
    F1.bd (cpf cs χ) ((Fintype.card B : ℤ) - 1) ((Fintype.card B : ℤ) - 2)
      (fun s => LKc χ o D z s.1) = 0 := by
  classical
  let r (C : Finset (B →₀ ℝ)) : W :=
    if h : C ∈ clusters χ then (hex C h).choose else 1
  have hr (C) (hC : C ∈ clusters χ) : Partner χ C D (r C) := by
    simpa only [r, dite_eq_left hC] using (hex C hC).choose_spec
  let u (C : Finset (B →₀ ℝ)) := z * (r C)⁻¹
  funext T
  rw [boundary_LKc_apply hirr hD r hr]
  change (∑ C ∈ clusters χ, ∑ a ∈ C, if cfacet χ (C.erase a) (u C) = T.val
    then o C * F1.sign C a * osign χ (C.erase a) (u C) else 0) = 0
  by_cases hit : ∃ C ∈ clusters χ, ∃ a ∈ C, cfacet χ (C.erase a) (u C) = T.val
  · obtain ⟨C₀, h₀, a₀, ha₀, hT⟩ := hit
    let R := C₀.erase a₀
    have hsub : R ⊆ C₀ := Finset.erase_subset _ _
    have hR : R ∈ F1.faces (gammaC χ) ((Fintype.card B : ℤ) - 2) := by
      obtain ⟨hg, hc⟩ := cluster_iff_top_face.1 h₀
      refine Finset.mem_filter.mpr ⟨(F16.CpfApi.gammaC_isComplex cs χ).2 C₀ hg R hsub, ?_⟩
      have hp := Finset.card_pos.mpr ⟨a₀, ha₀⟩
      dsimp [R]
      rw [Finset.card_erase_of_mem ha₀]
      omega
    have hagree {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hRC : R ⊆ C) :
        ∀ b ∈ R, vtx χ (u C) b = vtx χ (u C₀) b :=
      fun _ hb => partner_vertices_agree hirr hD (hr C hC) (hr C₀ h₀) z (hRC hb) (hsub hb)
    have htest {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (a : B →₀ ℝ) :
        cfacet χ (C.erase a) (u C) = T.val ↔ C.erase a = R := by
      constructor
      · intro h
        simpa only [roots_cfacet] using congrArg (Finset.image CPFVtx.root) (h.trans hT.symm)
      · intro h
        have hRC : R ⊆ C := h ▸ Finset.erase_subset a C
        rw [h, ← hT]
        exact Finset.image_congr (hagree hC hRC)
    have hzero := top_cycle_incidence_sum ho hR
    calc
      _ = (∑ C ∈ clusters χ, ∑ a ∈ C, if C.erase a = R then o C * F1.sign C a else 0) *
          osign χ R (u C₀) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun C hC => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases he : C.erase a = R
        · have hRC : R ⊆ C := he ▸ Finset.erase_subset a C
          rw [ite_eq_left ((htest hC a).2 he), ite_eq_left he, he, osign_eq_on (hagree hC hRC)]
        · rw [ite_eq_right (fun h => he ((htest hC a).1 h)), ite_eq_right he, zero_mul]
      _ = 0 := by rw [hzero, zero_mul]
  · refine Finset.sum_eq_zero fun C hC => Finset.sum_eq_zero fun a ha => ?_
    exact ite_eq_right fun h => hit ⟨C, hC, a, ha, h⟩

end HXP6S4CAux
