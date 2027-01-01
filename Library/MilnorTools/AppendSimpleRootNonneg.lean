/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LptLinearIndependentOfFace
public import Library.MilnorTools.EqOfClusterPairings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Bounds for the inner products of the vectors with given cluster pairings

HAND PROOF. For a cluster `C` and two positive roots `a`, `b` whose columns differ by 2 to `h`, let `g` and `g'` be the vectors with `(l_c, g) = β(a, c)` and `(l_c, g') = β(b, c)` for all `c ∈ C`. The claim is `(l_a, l_b) ≤ (g, g') ≤ (l_(Ra), l_b)`. (1)
`right_inversion_root`: if `r` is a reflection with `ℓ(y r) < ℓ(y)`, then `r = v s_i v⁻¹` where the root `v α_i` is positive and `y v α_i` is negative. This follows from a reduced word of `y`: `r` is found by the deletion of one letter, and in a reduced word the last letter
of each beginning gives a positive root (`append_simple_root_nonneg`). (2) `weight_pairing_antitone`: if `u ≤ v` in the Bruhat order, then `(ω_i, v ω_j) ≤ (ω_i, u ω_j)`. For one step `u = v r` with the root `β` of (1), the difference of the two sides is `2 (β, ω_j)(ω_i, v β)`. The
first factor is `≥ 0` and the second is `≤ 0`, since these pairings are coordinates of `β` and `v β`. A chain of steps gives the general case. (3) `test_vector_as_label`: the vector `g` is the image of the label vector of `a` for `C`, because both have the same pairings with the
vectors `l_c`, and these pairings fix a vector. (4) `gram_bounds`: let `s`, `t` be the levels of `a`, `b`, and `i`, `j` their nodes. Then the three inner products are `(1/4)(ω_i, u ω_j)`, where `u` is a product of blocks of the bipartite word: the full product from the level `s + 2`
for `(l_a, l_b)`, the product with the letters of `C` left out for `(g, g')`, and the full product from the level `s + 4` for `(l_(Ra), l_b)`. The product with the letters left out is a subword of the first one, so it is below it in the Bruhat order. It is above the third one by the facet
property of clusters (`hx85`, `clusterIsFacet_all`); if the third product is empty, it is 1 and is below each element. Now (2) gives the two inequalities.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P6GRAM

open F1 F16 Classical

/-- The review's (5) and the upper Gram bound: `(l_a, l_b) ≤ (g_a, g_b) ≤ (l_{R a}, l_b)` for column gaps `2, …, h`. -/
def UNIT_P6GRAM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs),
      ∀ C ∈ P6V.clusters χ, ∀ a ∈ aPos cs, ∀ b ∈ aPos cs,
        P6V.col χ a + 2 ≤ P6V.col χ b → P6V.col χ b ≤ P6V.col χ a + χ.order →
        ∀ g g' : B →₀ ℝ, (∀ c ∈ C, F16.CoxeterMatrix.geometricForm M (P6V.lpt χ c) g = P6V.beta χ a c) →
          (∀ c ∈ C, F16.CoxeterMatrix.geometricForm M (P6V.lpt χ c) g' = P6V.beta χ b c) →
          F16.CoxeterMatrix.geometricForm M (P6V.lpt χ a) (P6V.lpt χ b) ≤ F16.CoxeterMatrix.geometricForm M g g' ∧
          F16.CoxeterMatrix.geometricForm M g g' ≤ F16.CoxeterMatrix.geometricForm M (P6V.lpt χ (Rphi χ a)) (P6V.lpt χ b)

end P6GRAM

namespace HXP6GRAMAux

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "G" => F16.CoxeterMatrix.geometricForm M

private theorem append_simple_root_nonneg (word : List B) (i : B)
    (hred : cs.IsReduced (word ++ [i])) :
    ∀ j, 0 ≤ σ (cs.wordProd word) (simpleRoot i) j := by
  have h := (F26.reduced_iff cs (word ++ [i])).mp hred word.length (by simp)
  have hi : (word ++ [i])[word.length]'(by simp) = i := by
    rw [List.getElem_append_right (by rfl)]
    simp
  rw [List.take_left, hi] at h
  exact h.2

/-- The root of a right inversion is positive before applying the element and negative afterwards. -/
private theorem right_inversion_root {y r : W} (hr : cs.IsRightInversion y r) :
    ∃ v : W, ∃ i : B, r = v * cs.simple i * v⁻¹ ∧
      (∀ j, 0 ≤ σ v (simpleRoot i) j) ∧ (∀ j, σ y (σ v (simpleRoot i)) j ≤ 0) := by
  obtain ⟨word, hred, rfl⟩ := cs.exists_isReduced y
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp
    (F2.CoxParabolic.mem_rightInvSeq_of_isRightInversion cs word hr)
  have hk' : k < word.length := by simpa only [cs.length_rightInvSeq] using hk
  let i : B := word[k]
  let pre := word.take k
  let post := word.drop (k + 1)
  have htake : word.take (k + 1) = pre ++ [i] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk']
    rfl
  have hdrop : word.drop k = i :: post := List.drop_eq_getElem_cons hk'
  have hpre : cs.IsReduced (pre ++ [i]) := htake ▸ hred.take (k + 1)
  have hpost : cs.IsReduced (post.reverse ++ [i]) := by
    have h := (hred.drop k).reverse
    rwa [hdrop, List.reverse_cons] at h
  have hprod : cs.wordProd word = cs.wordProd pre * cs.simple i * cs.wordProd post := by
    have h := congrArg cs.wordProd (List.take_append_drop (k + 1) word).symm
    simpa only [htake, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, post] using h
  refine ⟨(cs.wordProd post)⁻¹, i, ?_, ?_, ?_⟩
  · rw [← hkr, cs.getElem_rightInvSeq word k hk', List.getElem?_eq_getElem hk']
    simp [i, post]
  · simpa only [cs.wordProd_reverse] using append_simple_root_nonneg cs post.reverse i hpost
  · rw [← Glue.geometricRepresentation_mul_apply, hprod]
    simp only [mul_assoc, mul_inv_cancel, mul_one,
      Glue.geometricRepresentation_mul_simple_simpleRoot, Finsupp.neg_apply]
    intro j
    exact neg_nonpos.mpr (append_simple_root_nonneg cs pre i hpre j)

/-- Pairing two fundamental weights after acting on one reverses the Bruhat order. -/
private theorem weight_pairing_antitone [DecidableEq B] {ω : B → B →₀ ℝ}
    (hω : F81.IsFundamentalWeights M ω) (i j : B) {x y : W} (hxy : F81.bruhatLE cs x y) :
    G (ω i) (σ y (ω j)) ≤ G (ω i) (σ x (ω j)) := by
  have step {u v : W} (h : HXT105.bruhatStep cs u v) :
      G (ω i) (σ v (ω j)) ≤ G (ω i) (σ u (ω j)) := by
    obtain ⟨r, href, rfl, hlen⟩ := h
    obtain ⟨w, a, rfl, hpos, hneg⟩ := right_inversion_root cs ⟨href, hlen⟩
    have h₁ : 0 ≤ G (σ w (simpleRoot a)) (ω j) := by
      rw [F44.Orth.form_weight hω]
      exact hpos j
    have h₂ : G (ω i) (σ v (σ w (simpleRoot a))) ≤ 0 := by
      rw [Glue.geometricForm_comm, F44.Orth.form_weight hω]
      exact hneg i
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_conj_apply, map_sub,
      map_smul, map_sub, map_smul, smul_eq_mul]
    have hprod := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h₁) h₂
    linarith only [hprod]
  have chain {u v : W} (h : HXT105.bruhatT cs u v) :
      G (ω i) (σ v (ω j)) ≤ G (ω i) (σ u (ω j)) := by
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact (step hstep).trans ih
  obtain ⟨word, subword, hred, rfl, hsub, rfl⟩ := hxy
  exact chain (HXT105.subwordToChain cs word subword hred hsub)

variable [Fintype B] [DecidableEq B] [Finite W] (χ : Bicolouring cs)

private theorem test_vector_as_label (hirr : IsIrreducible M)
    {C : Finset (B →₀ ℝ)} (hC : C ∈ P6V.clusters χ) {a g : B →₀ ℝ} {s : ℕ}
    (hs : s ≤ χ.order + 1) (ha : a ∈ lev χ s)
    (hg : ∀ c ∈ C, G (P6V.lpt χ c) g = P6V.beta χ a c) :
    g = σ (χ.prod false) (F81.labelY cs χ C s a) := by
  apply HXP6JUAux.eq_of_cluster_pairings hirr hC
  intro c hc
  have hca := HXT80.mem_aPos_of_isCluster (HXP6S3Aux.mem_clusters_iff.mp hC) hc
  obtain ⟨p, ⟨hp, hcp⟩, _⟩ := (F72.Rot.levelsL1_of cs hirr χ).2.1 c hca
  rw [hg c hc, P6V.lpt, Glue.geometricForm_geometricRepresentation]
  exact (HXP6S3Aux.label_pairing_eq_beta hirr hC hc hs hp ha hcp).symm

theorem gram_bounds (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)}
    (hC : C ∈ P6V.clusters χ) {a b g g' : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hgap : P6V.col χ a + 2 ≤ P6V.col χ b) (hh : P6V.col χ b ≤ P6V.col χ a + χ.order)
    (hg : ∀ c ∈ C, G (P6V.lpt χ c) g = P6V.beta χ a c)
    (hg' : ∀ c ∈ C, G (P6V.lpt χ c) g' = P6V.beta χ b c) :
    G (P6V.lpt χ a) (P6V.lpt χ b) ≤ G g g' ∧
      G g g' ≤ G (P6V.lpt χ (Rphi χ a)) (P6V.lpt χ b) := by
  classical
  have hlevels := F72.Rot.levelsL1_of cs hirr χ
  obtain ⟨s, ⟨hs, hla⟩, _⟩ := hlevels.2.1 a ha
  obtain ⟨t, ⟨ht, hlb⟩, _⟩ := hlevels.2.1 b hb
  rw [HXP6S3Aux.col_eq_at_level hirr hs hla, HXP6S3Aux.col_eq_at_level hirr ht hlb] at hgap hh
  obtain ⟨i, hi, hai⟩ := (F81.hx84.1 cs hirr χ hs a).mp hla
  obtain ⟨j, hj, hbj⟩ := (F81.hx84.1 cs hirr χ ht b).mp hlb
  have hiR : χ.colour i = decide ((s + 2) % 2 = 1) := by
    simpa only [HXT84.colour_two] using hi
  have haR : Rphi χ a = F81.posRoot cs χ (s + 2) i := by
    rw [HXT84.R_cox_low cs hirr χ (hgap.trans ht) hla, hai, ← F81.PlugBru.posRoot_eq84 cs χ,
      HXT84.posRoot_two]
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  let k := min (t + 2) (χ.order + 2)
  have hk : k ≤ s + 2 + χ.order := by dsimp [k]; omega
  have hktop : k ≤ χ.order + 2 := Nat.min_le_right _ _
  have hwindow (q : ℕ) (hq : q ≤ t) :
      σ (F81.rhoProd cs χ (q + 2) k) (ω j) = σ (F81.rhoProd cs χ q t) (ω j) :=
    HXT88.window_action cs χ ω hω t q hq ht j hj
  have hbase (q : ℕ) (hq : q ≤ t) {a₀ : B →₀ ℝ} (ha₀ : a₀ = F81.posRoot cs χ q i)
      (hi₀ : χ.colour i = decide (q % 2 = 1)) :
      G (P6V.lpt χ a₀) (P6V.lpt χ b) =
        (1 / 4 : ℝ) * G (ω i) (σ (F81.rhoProd cs χ (q + 2) k) (ω j)) := by
    rw [P6V.lpt, P6V.lpt, Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm,
      hwindow q hq, ha₀, hbj]
    exact F81.hx84.2.2.1 cs χ ω hω hq hj hi₀
  have hpair : G g g' =
      (1 / 4 : ℝ) * G (ω i) (σ (F81.keptProd cs χ C (s + 2) k) (ω j)) := by
    rw [test_vector_as_label cs χ hirr hC hs hla hg, test_vector_as_label cs χ hirr hC ht hlb hg',
      Glue.geometricForm_geometricRepresentation, Glue.geometricForm_comm, hai, hbj]
    exact F81.hx84.2.1 cs hirr χ ω hω C (by omega : s ≤ t) ht hj hi
  rw [hbase s (by omega) hai hi, hbase (s + 2) hgap haR hiR, hpair]
  have hsteinberg := F81.hx103 cs hirr χ
  have hlow := F81.hx85.1 cs χ hsteinberg C hk
  have hupp : F81.bruhatLE cs (F81.rhoProd cs χ (s + 2 + 2) k)
      (F81.keptProd cs χ C (s + 2) k) := by
    by_cases hlen : s + 2 + 2 ≤ k
    · have hfacet := F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89
        F81.hx103 F81.hx104 F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122
        F81.hx123 F81.hx124 B W M cs hirr χ
      exact F81.hx85.2 cs χ hfacet hsteinberg (F81.hx89.1 cs)
        (F81.hx107 cs (F81.hx105 cs) (F81.hx106.1 cs)) C
        (HXP6S3Aux.mem_clusters_iff.mp hC) hlen hk hktop
    · have hempty : F81.rhoProd cs χ (s + 2 + 2) k = 1 :=
        HXT88.rhoProd_empty cs χ (s + 2 + 2) k (by omega)
      rw [hempty]
      obtain ⟨word, hred, hw⟩ := cs.exists_isReduced (F81.keptProd cs χ C (s + 2) k)
      exact ⟨word, [], hred, hw.symm, List.nil_sublist _, cs.wordProd_nil⟩
  exact ⟨mul_le_mul_of_nonneg_left (weight_pairing_antitone cs hω i j hlow) (by norm_num),
    mul_le_mul_of_nonneg_left (weight_pairing_antitone cs hω i j hupp) (by norm_num)⟩

end HXP6GRAMAux

theorem P6GRAM.unitProof_P6GRAM : P6GRAM.UNIT_P6GRAM := by
  intro B W _ _ M _ _ cs hirr _ χ C hC a ha b hb hgap hh g g' hg hg'
  exact HXP6GRAMAux.gram_bounds cs χ hirr hC ha hb hgap hh hg hg'
