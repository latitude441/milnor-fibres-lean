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
# Bounds for the coordinates of `l_a - g^C_a`

HAND PROOF. The claim: if `a` is a label that is not terminal, `C` is a cluster and `g = g^C_a` (so `(l_b, g) = β_a(l_b)` for `b ∈ C`), then each coordinate of `l_a - g` in the simple roots is between `0` and that coordinate of `l_a - l_{Ra}`. So it is enough to show `l_{Ra} ≤ g ≤ l_a` in each coordinate.
(1) `weight_coord_of_bruhat`: if `x ≤ y` in the Bruhat order, then `y ω_i ≤ x ω_i` in each coordinate. It is enough to prove this for one step `x = y t`, with `x` shorter than `y`. Take a reduced word `y = L s_k R`, where `t` is the reflection in the positive root `β = R⁻¹ α_k`. Then `t ω_i = ω_i - 2 β_i β` and `y β = -L α_k`, so `x ω_i = y ω_i + 2 β_i (L α_k)`. The root `L α_k` is positive because `L s_k` is reduced.
(2) Let `a` be in the level `p < h`. Then `l_a`, `g` and `l_{Ra}` are one half of the images of one fundamental weight `ω_t` under three elements of `W`. For `g` the element is the product of the letters that `C` keeps in the first `p + 1` blocks of the word of the Coxeter elements (`labelY_posRoot`, with the uniqueness of `g`: the vectors `l_b`, `b ∈ C`, separate the points). For `l_{Ra}` it is the product of all the letters of these blocks.
For `l_a` it is the product of the letters without the first two blocks, or `1` if `p = 0`.
(3) The product of the letters that are kept is below the full product in the Bruhat order, and it is above the product without the first two blocks; these two facts are `F81.hx85`, from the subword property. By (1), `l_{Ra} ≤ g ≤ l_a`.

FIDELITY. This is a support file. It states no printed result of the paper.  The statement has the hypothesis that `W` is crystallographic; the proof does not use it.
-/

namespace P6BND

open F1 F16 Classical

/-- The review's (7) at nonterminal labels: `0 ≤_α l_a - g_a^C ≤_α l_a - l_{R a}`. -/
def UNIT_P6BND : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → P6V.IsCryst M → ∀ (χ : Bicolouring cs),
      ∀ C ∈ P6V.clusters χ, ∀ a ∈ aPos cs,
        (¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i) → (¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) →
        ∀ g : B →₀ ℝ, (∀ b ∈ C, F16.CoxeterMatrix.geometricForm M (P6V.lpt χ b) g = P6V.beta χ a b) →
          ∀ i : B, 0 ≤ (P6V.lpt χ a - g) i ∧ (P6V.lpt χ a - g) i ≤ (P6V.lpt χ a - P6V.lpt χ (Rphi χ a)) i

end P6BND

namespace HXP6BNDAux

open F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

local notation "G" => F16.CoxeterMatrix.geometricForm M

private theorem inversion_split (cs : CoxeterSystem M W) {word : List B} {r : W}
    (hr : r ∈ cs.rightInvSeq word) :
    ∃ (L : List B) (i : B) (R : List B),
      word = L ++ i :: R ∧ r = (cs.wordProd R)⁻¹ * cs.simple i * cs.wordProd R := by
  induction word with
  | nil => simp at hr
  | cons i R ih =>
    rw [CoxeterSystem.rightInvSeq, List.mem_cons] at hr
    rcases hr with hr | hr
    · exact ⟨[], i, R, rfl, hr⟩
    · obtain ⟨L, j, T, hR, hr⟩ := ih hr
      exact ⟨i :: L, j, T, congrArg (List.cons i) hR, hr⟩

private theorem nonneg_of_reduced_append (cs : CoxeterSystem M W) {L : List B} {i : B}
    (h : cs.IsReduced (L ++ [i])) : IsNonneg (σ cs (cs.wordProd L) (simpleRoot i)) := by
  apply Glue.nonneg_of_length_lt
  have hL : cs.IsReduced L := by
    simpa only [List.take_left] using h.take L.length
  have hlen := h.eq
  simp only [cs.wordProd_append, cs.wordProd_singleton, List.length_append,
    List.length_singleton] at hlen
  rw [hL.eq, hlen]
  exact Nat.lt_succ_self _

/-- A downward Bruhat step increases the simple-root coordinates of a fundamental weight. -/
private theorem weight_coord_of_step [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : HXT42.IsFundamentalWeights M ω) {x y : W}
    (h : F81.bruhatStep cs x y) (i j : B) : σ cs y (ω i) j ≤ σ cs x (ω i) j := by
  obtain ⟨r, hreflection, hx, hlength⟩ := h
  obtain ⟨word, hred, hy⟩ := cs.exists_isReduced y
  have hinv : cs.IsRightInversion y r := ⟨hreflection, hx ▸ hlength⟩
  rw [hy] at hinv
  obtain ⟨L, k, R, rfl, hr⟩ := inversion_split cs
    (F2.CoxParabolic.mem_rightInvSeq_of_isRightInversion cs word hinv)
  have hleft : cs.IsReduced (L ++ [k]) := by
    have h' : cs.IsReduced ((L ++ [k]) ++ R) := by
      simpa only [List.append_assoc, List.singleton_append] using hred
    simpa only [List.take_left] using h'.take (L ++ [k]).length
  have hright : cs.IsReduced (k :: R) := by
    simpa only [List.drop_left] using hred.drop L.length
  have hright' : cs.IsReduced (R.reverse ++ [k]) := by
    simpa only [List.reverse_cons] using hright.reverse
  have hpositive := nonneg_of_reduced_append cs hright'
  rw [cs.wordProd_reverse] at hpositive
  let β := σ cs (cs.wordProd R)⁻¹ (simpleRoot k)
  have hβ : σ cs y β = -σ cs (cs.wordProd L) (simpleRoot k) := by
    rw [hy, cs.wordProd_append, cs.wordProd_cons]
    simp only [β, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_apply_inv_apply,
      Glue.geometricRepresentation_simple_simpleRoot, map_neg]
  have hreflect : σ cs r (ω i) = ω i - (2 * G β (ω i)) • β := by
    have hr' : r = (cs.wordProd R)⁻¹ * cs.simple k * ((cs.wordProd R)⁻¹)⁻¹ := by
      simpa only [inv_inv] using hr
    rw [hr', Glue.geometricRepresentation_conj_apply]
  have hpair : G β (ω i) = β i := F44.Orth.form_weight hω β i
  have hm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hpositive i))
    (nonneg_of_reduced_append cs hleft j)
  rw [hx, Glue.geometricRepresentation_mul_apply, hreflect, map_sub, map_smul, hβ, hpair]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul]
  change 0 ≤ 2 * β i * σ cs (cs.wordProd L) (simpleRoot k) j at hm
  linarith

private theorem weight_coord_of_bruhat [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : HXT42.IsFundamentalWeights M ω) {x y : W}
    (h : F81.bruhatLE cs x y) (i j : B) : σ cs y (ω i) j ≤ σ cs x (ω i) j := by
  have hchain : F81.bruhatT cs x y := by
    obtain ⟨word, subword, hred, rfl, hsub, rfl⟩ := h
    exact F81.hx105 cs word subword hred hsub
  clear h
  induction hchain with
  | refl => exact le_rfl
  | tail _ hstep ih => exact (weight_coord_of_step cs hω hstep i j).trans ih

private theorem one_bruhat (cs : CoxeterSystem M W) (w : W) : F81.bruhatLE cs 1 w := by
  obtain ⟨word, hred, hw⟩ := cs.exists_isReduced w
  exact ⟨word, [], hred, hw.symm, List.nil_sublist _, cs.wordProd_nil⟩

private theorem weight_fixed_by_word [DecidableEq B] (cs : CoxeterSystem M W)
    {ω : B → B →₀ ℝ} (hω : HXT42.IsFundamentalWeights M ω) (i : B)
    (word : List B) (hi : i ∉ word) : σ cs (cs.wordProd word) (ω i) = ω i := by
  induction word with
  | nil => rw [cs.wordProd_nil, Glue.geometricRepresentation_one_apply]
  | cons k word ih =>
    have hk : k ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    have he := ih (fun h => hi (List.mem_cons_of_mem _ h))
    rw [cs.wordProd_cons, Glue.geometricRepresentation_mul_apply, he,
      Glue.geometricRepresentation_simple_apply, hω i k, ite_eq_right hk]
    simp

variable [Fintype B] [Finite W]

private theorem partner_eq_label {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ P6V.clusters χ)
    {a g : B →₀ ℝ} {p : ℕ} (hp : p ≤ χ.order + 1) (ha : a ∈ lev χ p)
    (hg : ∀ b ∈ C, G (P6V.lpt χ b) g = P6V.beta χ a b) :
    g = σ cs (χ.prod false) (HXT61.labelY cs χ C p a) := by
  apply HXP6S3Aux.eq_of_cluster_pairings hirr hC
  intro b hb
  have hb' := HXT80.mem_aPos_of_isCluster (HXP6S3Aux.mem_clusters_iff.mp hC) hb
  obtain ⟨hq, hbl⟩ := HXT41.levIdx_spec cs hirr χ hb'
  calc
    G g (P6V.lpt χ b) = P6V.beta χ a b :=
      (Glue.geometricForm_comm _ _).trans (hg b hb)
    _ = G (xv χ b) (HXT61.labelY cs χ C p a) :=
      (HXP6S3Aux.label_pairing_eq_beta hirr hC hb hp hq ha hbl).symm
    _ = G (σ cs (χ.prod false) (HXT61.labelY cs χ C p a)) (P6V.lpt χ b) :=
      (Glue.geometricForm_comm _ _).trans
        (Glue.geometricForm_geometricRepresentation cs _ _ _).symm

private theorem col_lt_order {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hirr : IsIrreducible M) {p : ℕ} {a : B →₀ ℝ} (hp : p ≤ χ.order + 1)
    (ha : a ∈ lev χ p)
    (hwhite : ¬ ∃ i, χ.colour i = false ∧ a = simpleRoot i)
    (hblack : ¬ ∃ i, χ.colour i = true ∧ a = -simpleRoot i) : p < χ.order := by
  by_contra! h
  obtain ⟨htop, hlast⟩ := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  rcases (show p = χ.order ∨ p = χ.order + 1 by omega) with rfl | rfl
  · rw [htop] at ha
    exact hwhite ha
  · rw [hlast] at ha
    exact hblack ha

variable [DecidableEq B]

theorem coordinate_bounds {cs : CoxeterSystem M W} {χ : Bicolouring cs}
    (hirr : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : C ∈ P6V.clusters χ)
    {p : ℕ} {a g : B →₀ ℝ} (ha : a ∈ lev χ p) (hp : p < χ.order)
    (hg : ∀ b ∈ C, G (P6V.lpt χ b) g = P6V.beta χ a b) (j : B) :
    0 ≤ (P6V.lpt χ a - g) j ∧
      (P6V.lpt χ a - g) j ≤ (P6V.lpt χ a - P6V.lpt χ (Rphi χ a)) j := by
  classical
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have hp' : p ≤ χ.order + 1 := by omega
  obtain ⟨t, ht, hroot⟩ := (HXT84.lev_iff_posRoot cs hirr χ hp' a).mp ha
  have hcolour : χ.colour t ≠ decide ((p + 1) % 2 = 1) := by
    rw [HXT84.colour_succ, ht]
    cases decide (p % 2 = 1) <;> decide
  have hnext : σ cs (HXT84.gLev χ (p + 2)) (ω t) =
      σ cs (HXT84.gLev χ (p + 1)) (ω t) := by
    change σ cs (HXT84.gLev χ (p + 1) * χ.prod _) (ω t) = _
    rw [Glue.geometricRepresentation_mul_apply, F44.Orth.prod_weight_ne cs χ hω hcolour]
  have hretained : σ cs (cs.wordProd (HXT84.keptLetters cs χ C (p + 1))) (ω t) = ω t := by
    apply weight_fixed_by_word cs hω
    intro hm
    exact hcolour ((HXT84.mem_blockLetters cs χ (p + 1) t).mp (List.mem_filter.mp hm).1)
  have hlabel : g = (1 / 2 : ℝ) • σ cs (HXT84.keptProd cs χ C 0 (p + 1)) (ω t) := by
    rw [partner_eq_label hirr hC hp' ha hg, hroot]
    change σ cs (χ.prod false) (HXT84.labelY cs χ C p (HXT84.posRoot cs χ p t)) = _
    rw [HXT84.labelY_posRoot cs hirr χ ω hω C hp' ht, min_eq_left (by omega),
      map_smul, ← Glue.geometricRepresentation_mul_apply]
    change (1 / 2 : ℝ) • σ cs (χ.prod false * (χ.prod false *
      HXT84.keptProd cs χ C 0 (p + 2))) (ω t) = _
    rw [← mul_assoc, F44.Bridge.prod_mul_self, one_mul,
      HXT84.keptProd_succ cs χ C 0 (p + 1) (Nat.zero_le _),
      Glue.geometricRepresentation_mul_apply, hretained]
  have hxv : xv χ a = (1 / 2 : ℝ) • σ cs (HXT84.gLev χ p) (ω t) := by
    rw [hroot]
    exact HXT84.xv_posRoot cs χ ω hω p ht
  have hlpt : P6V.lpt χ a = (1 / 2 : ℝ) • σ cs (χ.prod false * HXT84.gLev χ p) (ω t) := by
    rw [P6V.lpt, hxv, map_smul, Glue.geometricRepresentation_mul_apply]
  have hco : σ cs (χ.prod false) (σ cs (HXT84.gLev χ (p + 2)) (ω t)) =
      σ cs (HXT84.rhoProd cs χ 0 (p + 1)) (ω t) := by
    rw [hnext, HXT84.gLev_rho cs χ (Nat.zero_le (p + 1)),
      ← Glue.geometricRepresentation_mul_apply, ← mul_assoc]
    change σ cs (χ.prod false * χ.prod false * HXT84.rhoProd cs χ 0 (p + 1)) (ω t) = _
    rw [F44.Bridge.prod_mul_self, one_mul]
  have hrot : P6V.lpt χ (Rphi χ a) =
      (1 / 2 : ℝ) • σ cs (HXT84.rhoProd cs χ 0 (p + 1)) (ω t) := by
    rw [P6V.lpt, HXT42.rphi_eq_cox cs hirr χ (by omega) ha, F44.Orth.xv_cox, hxv,
      map_smul, map_smul, ← Glue.geometricRepresentation_mul_apply cs (χ.prod true * χ.prod false),
      ← HXT84.gLev_two cs χ p, hco]
  have hstein : F81.SteinbergWord cs χ := F81.hx103 cs hirr χ
  have hfull : F81.bruhatLE cs (F81.keptProd cs χ C 0 (p + 1))
      (F81.rhoProd cs χ 0 (p + 1)) := F81.hx85.1 cs χ hstein C (by omega)
  have hlower : (P6V.lpt χ (Rphi χ a)) j ≤ g j := by
    have h := weight_coord_of_bruhat cs hω hfull t j
    rw [← F81.PlugBru.keptProd_eq84] at h
    rw [hrot, hlabel, Finsupp.smul_apply, Finsupp.smul_apply]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hupper : g j ≤ (P6V.lpt χ a) j := by
    rw [hlabel, hlpt, Finsupp.smul_apply, Finsupp.smul_apply]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    by_cases hp0 : p = 0
    · have h := weight_coord_of_bruhat cs hω (one_bruhat cs (HXT84.keptProd cs χ C 0 (p + 1))) t j
      rw [Glue.geometricRepresentation_one_apply] at h
      have hbase : χ.prod false * HXT84.gLev χ p = 1 := by
        rw [hp0]
        exact F44.Bridge.prod_mul_self cs χ false
      rwa [hbase, Glue.geometricRepresentation_one_apply]
    · have hfacet : F81.ClusterIsFacet cs χ :=
        F81.clusterIsFacet_all F81.hx84 F81.hx85 F81.hx86 F81.hx87 F81.hx89 F81.hx103 F81.hx104
          F81.hx105 F81.hx106 F81.hx107 F81.hx108 F81.hx120 F81.hx121 F81.hx122 F81.hx123
          F81.hx124 B W M cs hirr χ
      have hbr : F81.bruhatLE cs (F81.rhoProd cs χ 2 (p + 1))
          (F81.keptProd cs χ C 0 (p + 1)) :=
        F81.hx85.2 cs χ hfacet hstein (F81.hx89.1 cs)
          (F81.hx107 cs (F81.hx105 cs) (F81.hx106.1 cs)) C
          (HXP6S3Aux.mem_clusters_iff.mp hC) (j := 0) (k := p + 1) (by omega) (by omega) (by omega)
      have htwo : HXT84.gLev χ 2 = χ.prod true := by
        change (χ.prod false * χ.prod false) * χ.prod true = _
        rw [F44.Bridge.prod_mul_self, one_mul]
      have hbefore : σ cs (χ.prod false * HXT84.gLev χ p) (ω t) =
          σ cs (HXT84.rhoProd cs χ 2 (p + 1)) (ω t) := by
        calc
          _ = σ cs (χ.prod true) (σ cs (HXT84.gLev χ (p + 2)) (ω t)) := by
            simp only [HXT84.gLev_two cs χ p, ← Glue.geometricRepresentation_mul_apply,
              ← mul_assoc, F44.Bridge.prod_mul_self, one_mul]
          _ = _ := by
            rw [hnext, HXT84.gLev_rho cs χ (show 2 ≤ p + 1 by omega), htwo,
              ← Glue.geometricRepresentation_mul_apply, ← mul_assoc, F44.Bridge.prod_mul_self, one_mul]
      have h := weight_coord_of_bruhat cs hω hbr t j
      rw [← F81.PlugBru.keptProd_eq84] at h
      rw [hbefore]
      exact h
  simp only [Finsupp.sub_apply]
  exact ⟨sub_nonneg.mpr hupper, sub_le_sub_left hlower _⟩

end HXP6BNDAux

theorem P6BND.unitProof_P6BND : P6BND.UNIT_P6BND := by
  intro B W _ _ M _ _ cs hirr _ χ C hC a ha hwhite hblack g hg j
  obtain ⟨hp, hal⟩ := HXT41.levIdx_spec cs hirr χ ha
  exact HXP6BNDAux.coordinate_bounds hirr hC hal
    (HXP6BNDAux.col_lt_order hirr hp hal hwhite hblack) hg j
