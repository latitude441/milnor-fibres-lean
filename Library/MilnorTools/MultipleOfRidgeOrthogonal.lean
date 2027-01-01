/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LptLinearIndependentOfFace

@[expose] public section

/-!
# Pairings with a cluster across a wall, and the inner products of the labels

HAND PROOF. `C` is a cluster of the bipartite cluster complex, `lpt b` the point of a label `b`, and `beta a b` the pairing of labels. In the irreducible case a vector is determined by its products with the points `lpt b`, `b ∈ C` (`eq_of_lpt_pairings`).
(1) `multiple_of_ridge_orthogonal`: let `C`, `C'` be neighbours with the wall root `r`. They differ in one label `k`. If `x` is orthogonal to `lpt b` for all common labels `b`, then `x` and the multiple `((lpt k, x)/(lpt k, r)) r` have the same products with all the points of `C`, so they are equal. The denominator is not `0`, because `r ≠ 0`. So the solutions of `(lpt b, x) = beta a b` for `C` and for `C'` differ by a multiple of `r` (`solution_difference`).
(2) Longest element. The labels of the complex lie in `h + 2` consecutive blocks of commuting reflections. The word of any `h` consecutive blocks is a reduced word of the longest element `w₀` (`longest_interval`). If the letters of the labels in `C` are deleted from the `h + 2` blocks, the product of the letters that stay is also `w₀` (`kept_longest`).
(3) Products with fundamental weights. If `K` is a subword of a reduced word `L`, then `(η, L μ) ≤ (η, K μ)` for dominant `η`, `μ` (`pairing_le_subword`): deletion of a letter adds a non-negative multiple of a positive root. With (2), rotation of the words around `w₀` gives the opposite bound for the complementary part (`complementary_pairing_le`). So the kept word of a window has its product between the products of the full word of this window and of the window without its first two blocks (`reduced_window_lower`, `shifted_window_upper`).
(4) `kept_pairing_eq_full`: if the labels at the two ends of the window are compatible, the two bounds are equal, because their difference is a multiple of the pairing of the two labels, which is `0`. So the kept word and the full word give the same product.
(5) The label vector `labelY` is one half of a fundamental weight moved by the kept prefix (`label_at_kept_prefix`). So (4) gives, for compatible labels `a`, `b`, the equality of the product of the label vectors with `(xv a, xv b)` (`transported_gram_of_ordered`, `gramLabel_of_compatible`).
(6) `fold_of_gram`: let two families `v`, `v'` have the same inner products, with `v' a = v a + m_a r` and `(r, r) = 1`. Then `m_a (v b, r) + m_b (v a, r) + m_a m_b = 0` for all `a`, `b` (`normal_correction_pairing`). With `a = b` this gives `m_a = 0` or `m_a = -2 (v a, r)`; and the mixed relations give that all `v' a = v a`, or all `v' a` are the reflections of `v a` in `r`. With (1) and (5) this holds for the solutions at two neighbours (`fold_solutions_of_gramLabel`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXP6S2Aux

open F16 P6V

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem cluster_maximal {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) :
    C ∈ gammaC χ ∧ ∀ E ∈ gammaC χ, C ⊆ E → C = E := by
  simpa only [clusters, F1.facets, Finset.mem_filter] using hC

theorem col_spec (hirr : IsIrreducible M) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    col χ a ≤ χ.order + 1 ∧ a ∈ lev χ (col χ a) := by
  obtain ⟨i, hi, hai⟩ := F48.Levels.exists_mem_lev cs χ (F44.OptApi.levelsL1_at cs hirr χ) ha
  exact ⟨le_trans (Nat.sInf_le (s := {k : ℕ | a ∈ lev χ k}) hai) hi,
    Nat.sInf_mem (s := {k : ℕ | a ∈ lev χ k}) ⟨i, hai⟩⟩

theorem eq_of_lpt_pairings (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) {u v : B →₀ ℝ}
    (h : ∀ b ∈ C, G (lpt χ b) u = G (lpt χ b) v) : u = v := by
  have hpure : HXT64.ClusterPure χ := by
    intro E hE
    obtain ⟨_, F, hF, hsub, hcard⟩ := F60.gamma_pure cs χ E hE.1
    rw [hE.2 F hF hsub]
    exact hcard
  have hspan := HXT64.clusterSpans_of_pure cs hirr χ (HXT62.cluster_pairwise cs hirr χ) hpure
  apply F16.Glue.geometricRepresentation_apply_injective cs (χ.prod false)⁻¹
  let u₀ := σ (χ.prod false)⁻¹ u
  let v₀ := σ (χ.prod false)⁻¹ v
  have he : G u₀ = G v₀ := by
    apply LinearMap.ext_on (hspan C (cluster_maximal hC))
    rintro _ ⟨b, hb, rfl⟩
    rw [F16.Glue.geometricForm_comm (M := M) u₀ (xv χ b),
      F16.Glue.geometricForm_comm (M := M) v₀ (xv χ b)]
    simpa only [lpt, F16.Glue.geometricRepresentation_inv_apply_apply] using
      (F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false)⁻¹ (lpt χ b) u).trans
        ((h b hb).trans
          (F16.Glue.geometricForm_geometricRepresentation cs (χ.prod false)⁻¹ (lpt χ b) v).symm)
  change u₀ = v₀
  apply sub_eq_zero.mp
  by_contra hn
  have hz : G (u₀ - v₀) = 0 := by rw [map_sub, he, sub_self]
  exact (F16.Glue.geometricForm_pos cs _ hn).ne' (by rw [hz, LinearMap.zero_apply])

theorem labelY_pairing (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ C) :
    G (lpt χ b) (σ (χ.prod false) (HXT61.labelY cs χ C (col χ a) a)) = beta χ a b := by
  have hc := cluster_maximal hC
  obtain ⟨hp, hap⟩ := col_spec (χ := χ) hirr ha
  obtain ⟨hq, hbq⟩ := col_spec (χ := χ) hirr ((F16.CpfApi.mem_gammaC_iff χ C).1 hc.1 |>.1 hb)
  have hpair := HXT62.cluster_pairwise cs hirr χ
  unfold beta lpt
  simp only [F16.Glue.geometricForm_geometricRepresentation]
  split_ifs with hcut
  · rw [F48.Levels.Rphi_eq_of_mem_lev cs χ (F44.OptApi.levelsL1_at cs hirr χ)
        (le_trans hcut hq) hap, F48.XApi.xv_cox, F16.Glue.geometricForm_comm (M := M)
        (σ (χ.prod true * χ.prod false) (xv χ a))]
    let U := HXT63.chainU χ C (col χ a + 1)
    have hfix : σ U (xv χ b) = xv χ b :=
      HXT63.chain_fix_high cs hirr χ hpair C hc b hb _ _ hq (by omega) hbq
    change G (xv χ b) (σ (U⁻¹ * (χ.prod true * χ.prod false)) (xv χ a)) = _
    rw [F16.Glue.geometricRepresentation_mul_apply,
      ← F16.Glue.geometricForm_geometricRepresentation cs U (xv χ b)
        (σ U⁻¹ (σ (χ.prod true * χ.prod false) (xv χ a))),
      hfix, F16.Glue.geometricRepresentation_apply_inv_apply]
  · let V := HXT63.chainV χ C (col χ a + 1)
    have hfix : σ V (xv χ b) = xv χ b :=
      HXT63.chain_fix_low cs hirr χ hpair C hc b hb _ _ hq (by omega) hbq
    change G (xv χ b) (σ V (xv χ a)) = G (xv χ a) (xv χ b)
    calc
      _ = G (σ V (xv χ b)) (σ V (xv χ a)) := by rw [hfix]
      _ = G (xv χ b) (xv χ a) := F16.Glue.geometricForm_geometricRepresentation cs V _ _
      _ = _ := F16.Glue.geometricForm_comm _ _

theorem eq_labelY_of_pairings (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {a x : B →₀ ℝ} (ha : a ∈ aPos cs) (hx : ∀ b ∈ C, G (lpt χ b) x = beta χ a b) :
    x = σ (χ.prod false) (HXT61.labelY cs χ C (col χ a) a) :=
  eq_of_lpt_pairings hirr hC fun b hb => (hx b hb).trans (labelY_pairing hirr hC ha hb).symm

theorem solution_gram (hirr : IsIrreducible M) (hG : HXT61.GramLabel cs χ) {C D : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) (hD : D ∈ clusters χ) {v : (B →₀ ℝ) → (B →₀ ℝ)}
    (h : ∀ a ∈ D, ∀ b ∈ C, G (lpt χ b) (v a) = beta χ a b)
    {a e : B →₀ ℝ} (ha : a ∈ D) (he : e ∈ D) :
    G (v a) (v e) = G (lpt χ a) (lpt χ e) := by
  have hface := (F16.CpfApi.mem_gammaC_iff χ D).1 (cluster_maximal hD).1
  have hlabel (b) (hb : b ∈ D) := eq_labelY_of_pairings hirr hC (hface.1 hb) (h b hb)
  rw [hlabel a ha, hlabel e he]
  simp only [lpt, F16.Glue.geometricForm_geometricRepresentation]
  by_cases hae : a = e
  · subst e
    exact F16.Glue.geometricForm_geometricRepresentation cs _ _ _
  obtain ⟨hp, hap⟩ := col_spec (χ := χ) hirr (hface.1 ha)
  obtain ⟨hq, heq⟩ := col_spec (χ := χ) hirr (hface.1 he)
  exact hG C (cluster_maximal hC) a (hface.1 ha) e (hface.1 he) (hface.2 a ha e he hae)
    _ _ hp hq hap heq

theorem multiple_of_ridge_orthogonal (hirr : IsIrreducible M) {C C' : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) {r x : B →₀ ℝ} (hw : IsWall χ C C' r)
    (hx : ∀ b ∈ C, b ∈ C' → G (lpt χ b) x = 0) : ∃ m : ℝ, x = m • r := by
  classical
  obtain ⟨_, hcard, hr, hwall⟩ := hw
  have hsd : (C \ C').card = 1 := by
    have := Finset.card_sdiff_add_card_inter C C'
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hsd
  have hcover (b) (hb : b ∈ C) : b ∈ C ∩ C' ∨ b = k := by
    by_cases hb' : b ∈ C'
    · exact Or.inl (Finset.mem_inter.mpr ⟨hb, hb'⟩)
    · have hbk : b ∈ C \ C' := Finset.mem_sdiff.mpr ⟨hb, hb'⟩
      exact Or.inr (Finset.mem_singleton.mp (hk ▸ hbk))
  have hkr : G (lpt χ k) r ≠ 0 := by
    intro hk0
    apply F16.Glue.root_ne_zero cs hr.1
    apply eq_of_lpt_pairings hirr hC
    intro b hb
    rw [map_zero]
    rcases hcover b hb with hb' | rfl
    · exact hwall b hb'
    · exact hk0
  refine ⟨G (lpt χ k) x / G (lpt χ k) r, eq_of_lpt_pairings hirr hC ?_⟩
  intro b hb
  rw [map_smul, smul_eq_mul]
  rcases hcover b hb with hb' | rfl
  · rw [hx b hb (Finset.mem_inter.mp hb').2, hwall b hb', mul_zero]
  · exact (div_mul_cancel₀ _ hkr).symm

theorem solution_difference (hirr : IsIrreducible M) {C C' : Finset (B →₀ ℝ)}
    (hC : C ∈ clusters χ) {r a x y : B →₀ ℝ} (hw : IsWall χ C C' r)
    (hx : ∀ b ∈ C, G (lpt χ b) x = beta χ a b)
    (hy : ∀ b ∈ C', G (lpt χ b) y = beta χ a b) : ∃ m : ℝ, y = x + m • r := by
  obtain ⟨m, hm⟩ := multiple_of_ridge_orthogonal hirr hC hw (x := y - x) (by
    intro b hbC hbC'
    rw [map_sub, hy b hbC', hx b hbC, sub_self])
  exact ⟨m, by rw [← hm]; abel⟩

omit [Fintype B] in
theorem normal_correction_pairing {r x y : B →₀ ℝ} {s t : ℝ} (hr : G r r = 1)
    (heq : G (x + s • r) (y + t • r) = G x y) :
    s * G y r + t * G x r + s * t = 0 := by
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hr, mul_one, F16.Glue.geometricForm_comm (M := M) r y] at heq
  linarith

omit [Fintype B] in
theorem fold_of_gram {D : Finset (B →₀ ℝ)} {r : B →₀ ℝ}
    {v v' : (B →₀ ℝ) → (B →₀ ℝ)} (hr : G r r = 1)
    (hline : ∀ a ∈ D, ∃ m : ℝ, v' a = v a + m • r)
    (hgram : ∀ a ∈ D, ∀ b ∈ D, G (v' a) (v' b) = G (v a) (v b)) :
    (∀ a ∈ D, v' a = v a) ∨ (∀ a ∈ D, v' a = reflectIn M r (v a)) := by
  classical
  by_cases hall : ∀ a ∈ D, v' a = v a
  · exact Or.inl hall
  push Not at hall
  obtain ⟨a, ha, hne⟩ := hall
  obtain ⟨s, hs⟩ := hline a ha
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hs)
  have haa := normal_correction_pairing (x := v a) (y := v a) (s := s) (t := s) hr
    (by simpa only [hs] using hgram a ha a ha)
  have hsa : s * (2 * G (v a) r + s) = 0 := by linear_combination haa
  have hsval := (mul_eq_zero.mp hsa).resolve_left hs0
  right
  intro b hb
  obtain ⟨t, ht⟩ := hline b hb
  have hab := normal_correction_pairing (x := v a) (y := v b) (s := s) (t := t) hr
    (by simpa only [hs, ht] using hgram a ha b hb)
  have hsb : s * (2 * G (v b) r + t) = 0 := by
    linear_combination 2 * hab - t * hsval
  have htval : t = -(2 * G (v b) r) := by
    linarith only [(mul_eq_zero.mp hsb).resolve_left hs0]
  rw [ht, htval, reflectIn, hr, div_one, neg_smul, sub_eq_add_neg]

theorem fold_solutions_of_gramLabel (hirr : IsIrreducible M) (hG : HXT61.GramLabel cs χ)
    {C C' D : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) (hC' : C' ∈ clusters χ) (hD : D ∈ clusters χ)
    {r : B →₀ ℝ} (hw : IsWall χ C C' r) {v v' : (B →₀ ℝ) → (B →₀ ℝ)}
    (hv : ∀ a ∈ D, ∀ b ∈ C, G (lpt χ b) (v a) = beta χ a b)
    (hv' : ∀ a ∈ D, ∀ b ∈ C', G (lpt χ b) (v' a) = beta χ a b) :
    (∀ a ∈ D, v' a = v a) ∨ (∀ a ∈ D, v' a = reflectIn M r (v a)) := by
  obtain ⟨w, i, hi⟩ := hw.2.2.1.1
  have hr : G r r = 1 := hi ▸ F16.Glue.geometricForm_root_self cs w i
  apply fold_of_gram hr
  · intro a ha
    exact solution_difference hirr hC hw (hv a ha) (hv' a ha)
  · intro a ha b hb
    exact (solution_gram hirr hG hC' hD hv' ha hb).trans
      (solution_gram hirr hG hC hD hv ha hb).symm

omit [Fintype B] [Finite W] in
theorem reflect_subword_of_pairing_neg (μ : B →₀ ℝ)
    (hμ : ∀ a ∈ positiveRoots cs, 0 ≤ G a μ) (L : List B) {a : B →₀ ℝ}
    (ha : a ∈ positiveRoots cs) (hn : G a (σ (cs.wordProd L) μ) < 0) :
    ∃ K : List B, K.Sublist L ∧ cs.wordProd K = rootRefl cs a * cs.wordProd L := by
  induction L generalizing a with
  | nil =>
    rw [CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply] at hn
    exact False.elim ((hμ a ha).not_gt hn)
  | cons i L ih =>
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply] at hn
    by_cases he : a = simpleRoot i
    · subst a
      exact ⟨L, (List.Sublist.refl L).cons i, by
        simp [F48.RootApi.rootRefl_simpleRoot, CoxeterSystem.wordProd_cons]⟩
    · have hr := F73.RootApi.simple_apply_mem_positiveRoots cs ha i he
      have hi : G (σ (cs.simple i) a) (σ (cs.wordProd L) μ) < 0 := by
        have h := Glue.geometricForm_geometricRepresentation cs (cs.simple i) a
          (σ (cs.simple i) (σ (cs.wordProd L) μ))
        rw [← Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self,
          Glue.geometricRepresentation_one_apply] at h
        rwa [h]
      obtain ⟨K, hk, hprod⟩ := ih hr hi
      refine ⟨i :: K, hk.cons_cons i, ?_⟩
      rw [CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons, hprod,
        F48.RootApi.rootRefl_conj cs ha.1]
      simp [mul_assoc]

omit [Fintype B] [Finite W] in
theorem pairing_le_subword_of_prefix (η μ : B →₀ ℝ)
    (hμ : ∀ a ∈ positiveRoots cs, 0 ≤ G a μ)
    (L : List B) (g : W)
    (hη : ∀ (A : List B) (i : B) (R : List B), L = A ++ i :: R →
      0 ≤ G η (σ (g * cs.wordProd A) (simpleRoot i))) :
    ∀ K : List B, K.Sublist L →
      G η (σ (g * cs.wordProd L) μ) ≤ G η (σ (g * cs.wordProd K) μ) := by
  induction L generalizing g with
  | nil =>
    rintro _ ⟨⟩
    exact le_rfl
  | cons i L ih =>
    have hstep : 0 ≤ G η (σ g (simpleRoot i)) := by
      simpa only [CoxeterSystem.wordProd_nil, mul_one] using hη [] i L rfl
    have htail (A : List B) (j : B) (R : List B) (hL : L = A ++ j :: R) :
        0 ≤ G η (σ ((g * cs.simple i) * cs.wordProd A) (simpleRoot j)) := by
      simpa only [CoxeterSystem.wordProd_cons, mul_assoc] using
        hη (i :: A) j R (congrArg (List.cons i) hL)
    intro K hK
    rw [CoxeterSystem.wordProd_cons, ← mul_assoc]
    cases hK with
    | cons_cons _ sub =>
      simpa [CoxeterSystem.wordProd_cons, mul_assoc] using ih (g * cs.simple i) htail _ sub
    | cons _ sub =>
      by_cases hp : 0 ≤ G (simpleRoot i) (σ (cs.wordProd K) μ)
      · apply (ih (g * cs.simple i) htail K sub).trans
        rw [mul_assoc, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
          Glue.geometricRepresentation_simple_apply, map_sub, map_smul, map_sub, map_smul, smul_eq_mul,
          Glue.geometricRepresentation_mul_apply]
        exact sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hp) hstep)
      · have hs : simpleRoot i ∈ positiveRoots cs := F26.Glue.simpleRoot_mem_positiveRoots cs i
        obtain ⟨J, hJ, hj⟩ := reflect_subword_of_pairing_neg μ hμ K hs (lt_of_not_ge hp)
        have h := ih (g * cs.simple i) htail J (hJ.trans sub)
        simpa only [hj, F48.RootApi.rootRefl_simpleRoot, mul_assoc,
          CoxeterSystem.simple_mul_simple_cancel_left] using h

omit [Fintype B] [Finite W] in
theorem pairing_le_subword (η μ : B →₀ ℝ)
    (hη : ∀ a ∈ positiveRoots cs, 0 ≤ G η a)
    (hμ : ∀ a ∈ positiveRoots cs, 0 ≤ G a μ)
    {L K : List B} (hred : cs.IsReduced L) (hK : K.Sublist L) :
    G η (σ (cs.wordProd L) μ) ≤ G η (σ (cs.wordProd K) μ) := by
  have hp (A : List B) (i : B) (R : List B) (hL : L = A ++ i :: R) :
      0 ≤ G η (σ ((1 : W) * cs.wordProd A) (simpleRoot i)) := by
    rw [one_mul]
    apply hη
    refine ⟨⟨cs.wordProd A, i, rfl⟩, F26.Glue.nonneg_of_length_lt cs _ i ?_⟩
    have hlen := hred.eq
    rw [hL, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons, ← mul_assoc,
      List.length_append, List.length_cons] at hlen
    have hu := cs.length_mul_le (cs.wordProd A * cs.simple i) (cs.wordProd R)
    have hA := cs.length_wordProd_le A
    have hR := cs.length_wordProd_le R
    omega
  simpa only [one_mul] using pairing_le_subword_of_prefix η μ hμ L 1 hp K hK

open F81 (gLev posRoot blockLetters blockWord keptLetters keptWord keptProd)

omit [Finite W] in
theorem level_frame_shift (p : ℕ) :
    gLev χ (p + 2) = (χ.prod true * χ.prod false) * gLev χ p := by
  induction p with
  | zero => simp [gLev, mul_assoc, F44.Bridge.prod_mul_self]
  | succ p ih =>
    change gLev χ (p + 2) * χ.prod (decide ((p + 2) % 2 = 1)) =
      (χ.prod true * χ.prod false) * (gLev χ p * χ.prod (decide (p % 2 = 1)))
    simp [ih, mul_assoc]

theorem level_frame_roots (hirr : IsIrreducible M) (p : ℕ) (hp : p ≤ χ.order + 1) (b : B →₀ ℝ) :
    b ∈ lev χ p ↔ ∃ t ∈ blockLetters χ p, b = posRoot cs χ p t := by
  have hm (p : ℕ) (t : B) : t ∈ blockLetters χ p ↔ χ.colour t = decide (p % 2 = 1) := by
    simp [blockLetters]
  simp only [hm]
  induction p using Nat.strong_induction_on generalizing b with
  | h p ih =>
    rcases p with _ | _ | p
    · rw [F44.Bridge.mem_lev_zero]
      have hw (i : B) (hi : χ.colour i = false) :
          posRoot cs χ 0 i = -simpleRoot i :=
        F72.Prim.prodOn_apply_simpleRoot_self cs χ Finset.univ false (Finset.mem_univ i) hi
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, (hw i hi).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, hw i hi⟩
    · rw [F44.Bridge.mem_lev_one]
      simp [posRoot, gLev, F44.Bridge.prod_mul_self]
    · have hrot (a : B →₀ ℝ) (ha : a ∈ lev χ p) :=
        F48.Levels.Rphi_eq_of_mem_lev cs χ (F44.OptApi.levelsL1_at cs hirr χ) hp ha
      have hframe (t : B) : posRoot cs χ (p + 2) t =
          σ (χ.prod true * χ.prod false) (posRoot cs χ p t) := by
        rw [posRoot, level_frame_shift, Glue.geometricRepresentation_mul_apply]
        rfl
      have hp' : decide ((p + 2) % 2 = 1) = decide (p % 2 = 1) := by simp
      rw [← F44.OptApi.l1_image_lev cs χ p, hp']
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨t, ht, ht'⟩ := (ih p (by omega) (by omega) a).1 ha
        exact ⟨t, ht, by rw [hrot a ha, ht', hframe]⟩
      · rintro ⟨t, ht, rfl⟩
        have ha := (ih p (by omega) (by omega) _).2 ⟨t, ht, rfl⟩
        exact ⟨_, ha, by rw [hrot _ ha, hframe]⟩

theorem weight_at_level [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    (p : ℕ) {i : B} (hi : i ∈ blockLetters χ p) :
    σ (gLev χ p) (ω i) = (2 : ℝ) • xv χ (posRoot cs χ p i) ∧
    σ (gLev χ (p + 1)) (ω i) =
      (2 : ℝ) • σ (χ.prod true * χ.prod false) (xv χ (posRoot cs χ p i)) := by
  have hc : χ.colour i = decide (p % 2 = 1) := by simpa [blockLetters] using hi
  have hn : χ.colour i ≠ decide ((p + 1) % 2 = 1) := by
    rw [hc]
    by_cases h : p % 2 = 1
    · simp [h, show (p + 1) % 2 ≠ 1 by omega]
    · simp [h, show (p + 1) % 2 = 1 by omega]
  have hk : σ (gLev χ (p + 2)) (ω i) = σ (gLev χ (p + 1)) (ω i) := by
    change σ (gLev χ (p + 1) * _) (ω i) = _
    rw [Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω hn]
  have hw : σ (gLev χ (p + 1)) (ω i) =
      σ (gLev χ p) (ω i) - (2 : ℝ) • posRoot cs χ p i := by
    change σ (gLev χ p * _) (ω i) = _
    rw [Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_eq cs χ hω hc,
      map_sub, map_smul, posRoot]
  have hx : xv χ (posRoot cs χ p i) = (1/2 : ℝ) • σ (gLev χ p) (ω i) := by
    apply (F48.XApi.xv_eq_iff cs χ _ _).2
    rw [map_smul, ← Glue.geometricRepresentation_mul_apply, ← level_frame_shift, hk, hw,
      ← smul_sub, sub_sub_cancel, smul_smul]
    norm_num
  have ht : σ (gLev χ p) (ω i) = (2 : ℝ) • xv χ (posRoot cs χ p i) := by
    rw [hx, smul_smul]
    norm_num
  exact ⟨ht, by rw [← hk, level_frame_shift, Glue.geometricRepresentation_mul_apply, ht, map_smul]⟩

omit [Finite W] in
theorem word_level_product (k : ℕ) :
    cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) :=
  (F26.Glue.prod_eq_wordProd_classList (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) _).symm

theorem frame_kept_step (hirr : IsIrreducible M) (C : Finset (B →₀ ℝ))
    (k : ℕ) (hk : k ≤ χ.order + 1) :
    F48.levProd χ C k * gLev χ k * cs.wordProd (keptLetters cs χ C k) = gLev χ (k + 1) := by
  classical
  let L := blockLetters χ k
  let P := fun i => decide (posRoot cs χ k i ∈ C)
  let A := (C.filter (fun a => a ∈ lev χ k)).toList
  have hdis (i) (hi : i ∈ L) (j) (hj : j ∈ L) : Commute (cs.simple i) (cs.simple j) := by
    have hi' : χ.colour i = decide (k % 2 = 1) := by simpa [L, blockLetters] using hi
    have hj' : χ.colour j = decide (k % 2 = 1) := by simpa [L, blockLetters] using hj
    exact χ.comm i j (hi'.trans hj'.symm)
  have hsplit : cs.wordProd (L.filter P) * cs.wordProd (keptLetters cs χ C k) = cs.wordProd L := by
    have hperm := ((List.filter_append_perm P L).symm.map cs.simple).prod_eq'
      (List.pairwise_map.mpr (List.pairwise_of_forall_mem_list hdis))
    simpa only [P, L, keptLetters, decide_not, CoxeterSystem.wordProd,
      List.map_append, List.prod_append] using hperm.symm
  have hinj : Function.Injective (posRoot cs χ k) :=
    (Glue.geometricRepresentation_apply_injective cs _).comp F44.Vert.simpleRoot_injective
  have hperm : A.Perm ((L.filter P).map (posRoot cs χ k)) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (((Finset.nodup_toList _).filter P).map hinj)).2
    intro a
    simp only [P, Finset.mem_toList, Finset.mem_filter, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hC, ha⟩
      obtain ⟨t, ht, rfl⟩ := (level_frame_roots hirr k hk a).1 ha
      exact ⟨t, ⟨by simpa [blockLetters] using ht, hC⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hC⟩, rfl⟩
      exact ⟨hC, (level_frame_roots hirr k hk _).2 ⟨t, by simpa [blockLetters] using ht, rfl⟩⟩
  have hcomm : (A.map (rootRefl cs)).Pairwise Commute := by
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    exact (F48.levc cs χ (F44.OptApi.levelsL1_at cs hirr χ) k hk a b
      (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
      (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2).2
  have hc (K : List B) : (K.map (fun i => rootRefl cs (posRoot cs χ k i))).prod =
      gLev χ k * cs.wordProd K * (gLev χ k)⁻¹ := by
    induction K with
    | nil => simp
    | cons i K ih =>
      rw [List.map_cons, List.prod_cons, ih, CoxeterSystem.wordProd_cons]
      simp only [posRoot,
        F48.RootApi.rootRefl_conj cs (Glue.simpleRoot_mem_roots cs i), F48.RootApi.rootRefl_simpleRoot]
      group
  have hroot : F48.levProd χ C k = gLev χ k * cs.wordProd (L.filter P) * (gLev χ k)⁻¹ := by
    change (A.map (rootRefl cs)).prod = _
    rw [(hperm.map (rootRefl cs)).prod_eq' hcomm, List.map_map]
    exact hc _
  change _ = gLev χ k * χ.prod (decide (k % 2 = 1))
  rw [hroot]
  simp only [mul_assoc, inv_mul_cancel_left, hsplit]
  exact congrArg (fun w => gLev χ k * w) (word_level_product (χ := χ) k)

omit [Fintype B] [Finite W] in
theorem split_blocks (f : ℕ → List B) (j m n : ℕ) :
    ((List.range' j (m + n)).map f).flatten =
      ((List.range' j m).map f).flatten ++ ((List.range' (j + m) n).map f).flatten := by
  rw [← List.range'_append (s := j) (m := m) (n := n), List.map_append, List.flatten_append]
  simp

theorem kept_prefix_frame (hirr : IsIrreducible M) (C : Finset (B →₀ ℝ))
    (m : ℕ) (hm : m ≤ χ.order + 2) :
    ((List.range m).reverse.map (F48.levProd χ C)).prod *
      (χ.prod false * keptProd cs χ C 0 m) = gLev χ m := by
  induction m with
  | zero => simp [keptProd, keptWord, gLev]
  | succ m ih =>
    have hstep : keptProd cs χ C 0 (m + 1) =
        keptProd cs χ C 0 m * cs.wordProd (keptLetters cs χ C m) := by
      simp only [keptProd, keptWord, Nat.sub_zero, split_blocks _ 0 m 1, CoxeterSystem.wordProd_append]
      simp
    rw [List.range_succ, List.reverse_append, List.map_append, List.prod_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [hstep, ← mul_assoc (χ.prod false), ← mul_assoc, mul_assoc (F48.levProd χ C m),
      ih (by omega), frame_kept_step hirr C m (by omega)]

omit [Finite W] in
theorem full_interval_frame (j n : ℕ) :
    gLev χ j * cs.wordProd (blockWord χ j n) = gLev χ (j + n) := by
  induction n with
  | zero => simp [blockWord]
  | succ n ih =>
    have h : blockWord χ j (n + 1) = blockWord χ j n ++ blockLetters χ (j + n) := by
      simpa [blockWord] using split_blocks (blockLetters χ) j n 1
    rw [h, CoxeterSystem.wordProd_append, ← mul_assoc, ih, word_level_product]
    rfl

omit [Finite W] in
theorem alternating_blocks (j n : ℕ) : blockWord χ j n =
    F26.awList (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) (decide (j % 2 = 1)) n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have hc : decide ((j + 1) % 2 = 1) = !decide (j % 2 = 1) := by
      by_cases h : j % 2 = 1
      · simp [h, show (j + 1) % 2 ≠ 1 by omega]
      · simp [h, show (j + 1) % 2 = 1 by omega]
    have hstep : blockWord χ j (n + 1) = blockLetters χ j ++ blockWord χ (j + 1) n := by
      unfold blockWord
      rw [List.range'_succ, List.map_cons, List.flatten_cons]
    rw [hstep, ih, hc, F26.Glue.awList_succ]
    rfl

theorem longest_interval (hirr : IsIrreducible M) (j : ℕ) :
    cs.IsReduced (blockWord χ j χ.order) ∧
      cs.wordProd (blockWord χ j χ.order) = longest cs Set.univ := by
  let ξ : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  rw [alternating_blocks]
  have hi : F26.IsIrreducible M := (F26.Glue.isIrreducible_iff_F16 M).2 hirr
  refine ⟨F26.hred cs hi ξ _, ?_⟩
  rw [F26.Glue.wordProd_awList]
  have hlong := F26.Glue.altProd_order_eq_longest cs hi ξ
  cases decide (j % 2 = 1)
  · exact hlong.2
  · exact hlong.1

theorem kept_longest (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) :
    keptProd cs χ C 0 (χ.order + 2) = longest cs Set.univ := by
  have hc := cluster_maximal hC
  obtain ⟨_, D, hD, hCD, hn⟩ := F60.gamma_pure cs χ C hc.1
  have hcard : C.card = Fintype.card B := (hc.2 D hD hCD) ▸ hn
  have he := F48.gammaJV_eq cs hirr χ (F44.OptApi.levelsL1_at cs hirr χ) (F49.compat_c1 cs χ)
  have hprod := (F48.Facet.facet cs χ C (he ▸ hc.1)).2.1 hcard
  have hprefix := kept_prefix_frame hirr C (χ.order + 2) le_rfl
  change F48.jvProd χ C * _ = _ at hprefix
  have hfull := full_interval_frame (χ := χ) 0 χ.order
  rw [Nat.zero_add, (longest_interval hirr 0).2] at hfull
  rw [hprod, level_frame_shift, ← hfull] at hprefix
  exact mul_left_cancel (mul_left_cancel hprefix)

omit [Fintype B] [Finite W] in
theorem word_fixes_weight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    (L : List B) {i : B} (hi : i ∉ L) : σ (cs.wordProd L) (ω i) = ω i := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hji : j ≠ i := fun e => hi (e ▸ List.mem_cons_self)
    have htail : i ∉ L := fun h => hi (List.mem_cons_of_mem j h)
    rw [CoxeterSystem.wordProd_cons, Glue.geometricRepresentation_mul_apply, ih htail,
      Glue.geometricRepresentation_simple_apply, hω]
    simp [hji]

omit [Finite W] in
theorem kept_fixes_weight [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    (C : Finset (B →₀ ℝ)) (p : ℕ) {i : B} (hi : i ∈ blockLetters χ p) :
    σ (cs.wordProd (keptLetters cs χ C (p + 1))) (ω i) = ω i := by
  apply word_fixes_weight hω
  intro h
  have hs := (List.filter_sublist.subset h : i ∈ blockLetters χ (p + 1))
  have h1 : χ.colour i = decide (p % 2 = 1) := by simpa [blockLetters] using hi
  have h2 : χ.colour i = decide ((p + 1) % 2 = 1) := by simpa [blockLetters] using hs
  by_cases h : p % 2 = 1
  · simp [h, show (p + 1) % 2 ≠ 1 by omega] at h1 h2
    simp_all
  · simp [h, show (p + 1) % 2 = 1 by omega] at h1 h2
    simp_all

theorem label_at_kept_prefix [DecidableEq B] (hirr : IsIrreducible M)
    {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω) (C : Finset (B →₀ ℝ))
    (p : ℕ) (hp : p ≤ χ.order + 1) {i : B} (hi : i ∈ blockLetters χ p) :
    (2 : ℝ) • HXT61.labelY cs χ C p (posRoot cs χ p i) =
      σ (χ.prod false * keptProd cs χ C 0 (p + 1)) (ω i) := by
  let N := min (χ.order + 2) (p + 2)
  have hfilt (m : ℕ) :
      (List.range m).filter (fun j => decide (j ≤ p + 1)) = List.range (min m (p + 2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases hm : m ≤ p + 1
      · simp [hm, Nat.min_eq_left (show m ≤ p + 2 by omega), List.range_succ]
      · simp [hm, Nat.min_eq_right (show p + 2 ≤ m by omega),
          Nat.min_eq_right (show p + 2 ≤ m + 1 by omega)]
  have hU : HXT61.chainU χ C (p + 1) = ((List.range N).reverse.map (F48.levProd χ C)).prod := by
    rw [HXT61.chainU, List.filter_reverse, hfilt]
  have hN := kept_prefix_frame hirr C N (Nat.min_le_left _ _)
  rw [← hU] at hN
  obtain ⟨hx, hx'⟩ := weight_at_level (χ := χ) hω p hi
  have hact : σ (gLev χ N) (ω i) = (2 : ℝ) • σ (χ.prod true * χ.prod false) (xv χ (posRoot cs χ p i)) := by
    rcases le_or_gt (p + 2) (χ.order + 2) with h | h
    · dsimp only [N]
      rw [min_eq_right h, level_frame_shift, Glue.geometricRepresentation_mul_apply, hx, map_smul]
    · have hn : N = p + 1 := by dsimp [N]; omega
      simpa only [hn] using hx'
  have hkept : σ (keptProd cs χ C 0 N) (ω i) = σ (keptProd cs χ C 0 (p + 1)) (ω i) := by
    by_cases he : N = p + 1
    · rw [he]
    · have hn : N = (p + 1) + 1 := by dsimp [N] at *; omega
      have hs : keptProd cs χ C 0 ((p + 1) + 1) = keptProd cs χ C 0 (p + 1) *
          cs.wordProd (keptLetters cs χ C (p + 1)) := by
        simp only [keptProd, keptWord, Nat.sub_zero, split_blocks _ 0 (p + 1) 1, CoxeterSystem.wordProd_append]
        simp
      rw [hn, hs, Glue.geometricRepresentation_mul_apply, kept_fixes_weight hω C p hi]
  unfold HXT61.labelY HXT61.chainV
  rw [Glue.geometricRepresentation_mul_apply, ← map_smul, ← hact, ← hN,
    Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply,
    Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hkept]

omit [Fintype B] in
theorem complementary_pairing_le [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : F81.IsFundamentalWeights M ω) (i j : B) {A D E A' E' : List B} {z : W}
    (ha : A'.Sublist A) (he : E'.Sublist E) (hred : cs.IsReduced (A ++ D ++ E))
    (hfull : cs.wordProd (A ++ D ++ E) = longest cs Set.univ)
    (hkept : cs.wordProd A' * z * cs.wordProd E' = longest cs Set.univ) :
    G (ω i) (σ z (ω j)) ≤ G (ω i) (σ (cs.wordProd D) (ω j)) := by
  let w := longest cs Set.univ
  let ψ := opp cs Set.univ
  have hw : w * w = 1 := F9.Glue.longest_mul_self cs
  have hs (t : B) : w * cs.simple t * w = cs.simple (ψ t) := (F9.Glue.opp_univ_spec cs).2.1 t
  have hop (L : List B) : cs.wordProd (L.map ψ) = w * cs.wordProd L * w := by
    induction L with
    | nil => simpa only [List.map_nil, CoxeterSystem.wordProd_nil, mul_one] using hw.symm
    | cons t L ih =>
      rw [List.map_cons, CoxeterSystem.wordProd_cons, ← hs, ih, CoxeterSystem.wordProd_cons]
      calc
        _ = w * cs.simple t * (w * w) * cs.wordProd L * w := by group
        _ = _ := by rw [hw]; group
  have cycle (a k b : W) (h : a * k * b = w) : b * (w * a * w) = k⁻¹ * w := by
    calc
      _ = k⁻¹ * a⁻¹ * (a * k * b) * w * a * w := by group
      _ = k⁻¹ * a⁻¹ * (w * w) * a * w := by rw [h]; group
      _ = _ := by rw [hw]; group
  have rot (A₁ E₁ : List B) (k : W) (h : cs.wordProd A₁ * k * cs.wordProd E₁ = w) :
      cs.wordProd (E₁ ++ A₁.map ψ) = k⁻¹ * w := by
    rw [CoxeterSystem.wordProd_append, hop, cycle _ _ _ h]
  have h0 : cs.wordProd A * cs.wordProd D * cs.wordProd E = w := by
    simpa only [CoxeterSystem.wordProd_append, mul_assoc] using hfull
  have hd := rot A E _ h0
  have hred' : cs.IsReduced (D ++ (E ++ A.map ψ)) := by
    change cs.length _ = _
    rw [CoxeterSystem.wordProd_append, hd, mul_inv_cancel_left]
    have hl := hred.eq
    rw [hfull] at hl
    simp only [List.length_append, List.length_map] at hl ⊢
    dsimp [w]
    omega
  have htail : cs.IsReduced (E ++ A.map ψ) := by simpa using hred'.drop D.length
  let ν := -(σ w (ω i))
  have hx (r : B →₀ ℝ) (hr : r ∈ positiveRoots cs) : 0 ≤ G (ω j) r := by
    rw [Glue.geometricForm_comm, F44.Orth.form_weight hω]
    exact hr.2 j
  have hy (r : B →₀ ℝ) (hr : r ∈ positiveRoots cs) : 0 ≤ G r ν := by
    have hneg : ∀ k, (σ w r) k ≤ 0 := by
      have hmem : σ w r ∈ {x | x ∈ F26.roots cs ∧ ∀ k, x k ≤ 0} := by
        rw [← (F26.Glue.longest_roots_univ cs).1]
        exact ⟨r, hr, rfl⟩
      exact hmem.2
    dsimp only [ν]
    rw [map_neg, ← F44.Orth.form_selfAdj cs hw, F44.Orth.form_weight hω]
    exact neg_nonneg.mpr (hneg i)
  have hh := pairing_le_subword (ω j) ν hx hy htail (he.append (ha.map ψ))
  have hpair (u : W) : G (ω j) (σ (u⁻¹ * w) ν) = -G (ω i) (σ u (ω j)) := by
    have hwv : σ w (σ w (ω i)) = ω i := by
      rw [← Glue.geometricRepresentation_mul_apply, hw, Glue.geometricRepresentation_one_apply]
    simp only [ν, Glue.geometricRepresentation_mul_apply, map_neg, hwv]
    rw [← Glue.geometricForm_geometricRepresentation cs u (ω j) (σ u⁻¹ (ω i)),
      Glue.geometricRepresentation_apply_inv_apply, Glue.geometricForm_comm (M := M) (σ u (ω j))]
  rw [hd, rot A' E' z hkept, hpair, hpair] at hh
  linarith

omit [Finite W] in
theorem window_cuts (C : Finset (B →₀ ℝ)) {s j k : ℕ} (hs : s ≤ j) (hj : j ≤ k) :
    blockWord χ s (k-s) = blockWord χ s (j-s) ++ blockWord χ j (k-j) ∧
    keptWord cs χ C s k = keptWord cs χ C s j ++ keptWord cs χ C j k := by
  have cut (f : ℕ → List B) :
      ((List.range' s (k-s)).map f).flatten =
        ((List.range' s (j-s)).map f).flatten ++ ((List.range' j (k-j)).map f).flatten := by
    simpa only [show (j-s) + (k-j) = k-s by omega, Nat.add_sub_of_le hs] using
      split_blocks f s (j-s) (k-j)
  exact ⟨cut _, cut _⟩

omit [Finite W] in
theorem kept_sublist_window (C : Finset (B →₀ ℝ)) (s k : ℕ) :
    (keptWord cs χ C s k).Sublist (blockWord χ s (k-s)) := by
  unfold keptWord blockWord
  generalize List.range' s (k-s) = ns
  induction ns with
  | nil => exact List.Sublist.refl _
  | cons t ns ih => exact List.Sublist.append List.filter_sublist ih

theorem reduced_window_lower [DecidableEq B] (hirr : IsIrreducible M)
    {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω) (C : Finset (B →₀ ℝ))
    (s k : ℕ) (hn : k-s ≤ χ.order) (i j : B) :
    G (ω i) (σ (cs.wordProd (blockWord χ s (k-s))) (ω j)) ≤
      G (ω i) (σ (keptProd cs χ C s k) (ω j)) := by
  have hlen : (k-s) + (χ.order - (k-s)) = χ.order := by omega
  have hsplit := split_blocks (blockLetters χ) s (k-s) (χ.order - (k-s))
  rw [hlen] at hsplit
  have hred := (longest_interval (χ := χ) hirr s).1
  change cs.IsReduced (((List.range' s χ.order).map (blockLetters χ)).flatten) at hred
  rw [hsplit] at hred
  have hshort : cs.IsReduced (blockWord χ s (k-s)) := by
    simpa only [blockWord, List.take_left] using hred.take (blockWord χ s (k-s)).length
  apply pairing_le_subword (ω i) (ω j) _ _ hshort (kept_sublist_window C s k)
  · intro r hr
    rw [Glue.geometricForm_comm, F44.Orth.form_weight hω]
    exact hr.2 i
  · intro r hr
    rw [F44.Orth.form_weight hω]
    exact hr.2 j

omit [Finite W] in
theorem drop_first_block [DecidableEq B] {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    (C : Finset (B →₀ ℝ)) {q k : ℕ} (hk : q + 2 ≤ k) {i : B}
    (hi : i ∈ blockLetters χ q) (j : B) :
    G (ω i) (σ (cs.wordProd (blockWord χ (q+1) (k-(q+1)))) (ω j)) =
        G (ω i) (σ (cs.wordProd (blockWord χ (q+2) (k-(q+2)))) (ω j)) ∧
    G (ω i) (σ (keptProd cs χ C (q+1) k) (ω j)) =
        G (ω i) (σ (keptProd cs χ C (q+2) k) (ω j)) := by
  have drop (a b : W) (h : σ a (ω i) = ω i) :
      G (ω i) (σ (a * b) (ω j)) = G (ω i) (σ b (ω j)) := by
    rw [Glue.geometricRepresentation_mul_apply]
    simpa only [h] using Glue.geometricForm_geometricRepresentation cs a (ω i) (σ b (ω j))
  obtain ⟨hfull, hkept⟩ := window_cuts (χ := χ) C (Nat.le_succ (q+1)) hk
  have hdiff : q + 2 - (q + 1) = 1 := by omega
  have hf : blockWord χ (q+1) (q+2-(q+1)) = blockLetters χ (q+1) := by simp [blockWord, hdiff]
  have he : keptWord cs χ C (q+1) (q+2) = keptLetters cs χ C (q+1) := by simp [keptWord, hdiff]
  constructor
  · rw [hfull, hf, CoxeterSystem.wordProd_append]
    apply drop
    rw [word_level_product]
    apply F44.Orth.prod_weight_ne cs χ hω
    have hc : χ.colour i = decide (q % 2 = 1) := by simpa [blockLetters] using hi
    rw [hc]
    by_cases h : q % 2 = 1
    · simp [h, show (q+1) % 2 ≠ 1 by omega]
    · simp [h, show (q+1) % 2 = 1 by omega]
  · unfold keptProd
    rw [hkept, he, CoxeterSystem.wordProd_append]
    exact drop _ _ (kept_fixes_weight hω C q hi)

theorem shifted_window_upper [DecidableEq B] (hirr : IsIrreducible M)
    {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) {s k : ℕ} (hsk : s+2 ≤ k) (hk : k ≤ χ.order+2)
    (i j : B) :
    G (ω i) (σ (keptProd cs χ C s k) (ω j)) ≤
      G (ω i) (σ (cs.wordProd (blockWord χ (s+2) (k-(s+2)))) (ω j)) := by
  let T := χ.order + 2
  have h₂ := (window_cuts (χ := χ) C (s := 2) (j := s+2) (k := T) (by omega) (by dsimp [T]; omega)).1
  have h₃ := (window_cuts (χ := χ) C hsk hk).1
  have hperiod : blockWord χ 0 s = blockWord χ 2 s := by rw [alternating_blocks, alternating_blocks]
  have hword : blockWord χ 0 s ++ blockWord χ (s+2) (k-(s+2)) ++ blockWord χ k (T-k) =
      blockWord χ 2 χ.order := by
    rw [hperiod, show χ.order = T-2 by dsimp [T]; omega, h₂, h₃]
    simp [T]
  obtain ⟨hred, hl⟩ := longest_interval (χ := χ) hirr 2
  rw [← hword] at hred hl
  have hA := (window_cuts (χ := χ) C (s := 0) (j := s) (k := T) (by omega) (by dsimp [T]; omega)).2
  have hE := (window_cuts (χ := χ) C (s := s) (j := k) (k := T) (by omega) hk).2
  have hwhole := kept_longest hirr hC
  change cs.wordProd (keptWord cs χ C 0 T) = _ at hwhole
  rw [hA, hE, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_append,
    ← mul_assoc] at hwhole
  exact complementary_pairing_le hω i j (by simpa only [Nat.sub_zero] using kept_sublist_window C 0 s)
    (kept_sublist_window C k T) hred hl hwhole

omit [Finite W] in
theorem interval_pairing {s k : ℕ} (hsk : s ≤ k) (x y : B →₀ ℝ) :
    G x (σ (cs.wordProd (blockWord χ s (k-s))) y) = G (σ (gLev χ s) x) (σ (gLev χ k) y) := by
  have h := full_interval_frame (χ := χ) s (k-s)
  rw [Nat.add_sub_of_le hsk] at h
  rw [← h, Glue.geometricRepresentation_mul_apply, Glue.geometricForm_geometricRepresentation]

theorem kept_pairing_eq_full [DecidableEq B] (hirr : IsIrreducible M)
    {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ)
    {q p : ℕ} (hqp : q ≤ p) (hp : p ≤ χ.order+1) {i j : B}
    (hi : i ∈ blockLetters χ q) (hj : j ∈ blockLetters χ p)
    (hz : G (xv χ (posRoot cs χ p j)) (posRoot cs χ q i) = 0) :
    G (ω i) (σ (keptProd cs χ C (q+1) (p+1)) (ω j)) =
      G (ω i) (σ (cs.wordProd (blockWord χ (q+1) ((p+1)-(q+1)))) (ω j)) := by
  rcases eq_or_lt_of_le hqp with rfl | hlt
  · simp [keptProd, keptWord, blockWord]
  obtain ⟨hd₁, hd₂⟩ := drop_first_block (χ := χ) hω C (k := p+1) (by omega) hi j
  by_cases hgap : (q+1)+2 ≤ p+1
  · apply le_antisymm
    · apply (shifted_window_upper hirr hω hC hgap (by omega) i j).trans_eq
      rw [interval_pairing hgap, interval_pairing (by omega : q+1 ≤ p+1),
        level_frame_shift (χ := χ) (q+1), Glue.geometricRepresentation_mul_apply,
        (weight_at_level (χ := χ) hω q hi).2, (weight_at_level (χ := χ) hω p hj).2]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_geometricRepresentation]
      rw [F48.Ec.cox_xv, map_sub, LinearMap.sub_apply, Glue.geometricForm_comm (M := M) (posRoot cs χ q i),
        hz, sub_zero]
    · rw [hd₁, hd₂]
      exact reduced_window_lower hirr hω C (q+2) (p+1) (by omega) i j
  · have h : p+1 = q+2 := by omega
    rw [hd₁, hd₂, h]
    simp [keptProd, keptWord, blockWord]

theorem transported_gram_of_ordered [DecidableEq B] (hirr : IsIrreducible M)
    {ω : B → B →₀ ℝ} (hω : F81.IsFundamentalWeights M ω)
    {C : Finset (B →₀ ℝ)} (hC : C ∈ clusters χ) {q p : ℕ}
    (hqp : q ≤ p) (hp : p ≤ χ.order+1) {a b : B →₀ ℝ}
    (ha : a ∈ lev χ q) (hb : b ∈ lev χ p) (hz : G (xv χ b) a = 0) :
    G (HXT61.labelY cs χ C q a) (HXT61.labelY cs χ C p b) = G (xv χ a) (xv χ b) := by
  obtain ⟨i, hi, rfl⟩ := (level_frame_roots hirr q (by omega) a).1 ha
  obtain ⟨j, hj, rfl⟩ := (level_frame_roots hirr p hp b).1 hb
  have hwin := kept_pairing_eq_full hirr hω hC hqp hp hi hj hz
  have hcut : keptProd cs χ C 0 (p+1) =
      keptProd cs χ C 0 (q+1) * keptProd cs χ C (q+1) (p+1) := by
    unfold keptProd
    rw [(window_cuts (χ := χ) C (Nat.zero_le (q+1)) (by omega : q+1 ≤ p+1)).2,
      CoxeterSystem.wordProd_append]
  have h : G ((2:ℝ) • HXT61.labelY cs χ C q (posRoot cs χ q i))
             ((2:ℝ) • HXT61.labelY cs χ C p (posRoot cs χ p j)) =
      G ((2:ℝ) • xv χ (posRoot cs χ q i)) ((2:ℝ) • xv χ (posRoot cs χ p j)) := by
    rw [label_at_kept_prefix hirr hω C q (by omega) hi, label_at_kept_prefix hirr hω C p hp hj, hcut,
      ← mul_assoc, Glue.geometricRepresentation_mul_apply cs (χ.prod false * keptProd cs χ C 0 (q+1)),
      Glue.geometricForm_geometricRepresentation, hwin, interval_pairing (by omega : q+1 ≤ p+1),
      (weight_at_level (χ := χ) hω q hi).2, (weight_at_level (χ := χ) hω p hj).2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Glue.geometricForm_geometricRepresentation]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linarith

theorem gramLabel_of_compatible (hirr : IsIrreducible M) : HXT61.GramLabel cs χ := by
  classical
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  intro C hC a ha b hb hab p q hp hq hap hbq
  have hc : C ∈ clusters χ := by
    simpa only [clusters, F1.facets, Finset.mem_filter, HXT61.IsCluster] using hC
  have hpairs := HXT62.cluster_pairwise cs hirr χ
  rcases le_total p q with hpq | hqp
  · have hba := ((F49.compat_c1 cs χ).1 a ha b hb).mp hab
    exact transported_gram_of_ordered hirr hω hc hpq hq hap hbq
      (HXT90.form_xv_eq_zero_of_compat cs χ hpairs hb ha hba hq hpq hbq hap)
  · rw [Glue.geometricForm_comm (M := M) (HXT61.labelY cs χ C p a),
      Glue.geometricForm_comm (M := M) (xv χ a)]
    exact transported_gram_of_ordered hirr hω hc hqp hp hbq hap
      (HXT90.form_xv_eq_zero_of_compat cs χ hpairs ha hb hab hp hqp hap hbq)

end HXP6S2Aux
