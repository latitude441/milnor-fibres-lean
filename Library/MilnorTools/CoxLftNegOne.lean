/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetOneSubSmul
public import Library.MilnorTools.BasisUnique
public import Library.MilnorTools.StAApply
public import Library.MilnorTools.NotTCol
public import Library.MilnorTools.MulColMatTransposeApply

@[expose] public section

/-!
# Transition elements of two clusters and the jump at a flip

HAND PROOF. (1) `dual_exists`: each vector of the basis dual to a cluster is a root, moved by an element of the group. (2) `trans_row`, `trans_exists`: write
the lifts of a cluster `b` in the lifts of a cluster `a` inside a time window. The lift numbers that occur are `0` and `-1`, and the Coxeter element turns the
lift with number `-1` into minus the vector (`cox_lft_neg_one`). So the coefficients, with signs, define one linear map, and this map is an element `r` of `W`.
It is unique, because a cluster is a basis. (3) `flip_exists`: a face with `n - 1` labels lies in a second cluster, by purity. (4) `pivot`: at a flip row `k` of
the window matrix changes its sign, and the sign of an entry of this row is the direction of time. This is the pivot inequality, used in both orders of the two
clusters. (5) `normal`: the dual vector `R_k` changes its sign at the flip; it is a root and has one sign after the first half of the Coxeter element. (6)
`fold`: compare the maps of (2) for the two clusters of the flip. They agree on the common labels, so either `r = r'`, or `r` is `r'` followed by the reflection
in `R_k`. The sign of row `k` tells which case holds.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace CLJUMP

open F1 F16 F74

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

def IsTrans (χ : Bicolouring cs) (a b : B → B →₀ ℝ) (r : W) : Prop :=
  ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ), 0 ≤ time χ (b j) m' → time χ (b j) m' ≤ χ.order + 1 →
    (∀ i, time χ (b j) m' - χ.order ≤ time χ (a i) (m i) ∧ time χ (a i) (m i) ≤ time χ (b j) m' + 1) →
    lft χ m' (b j) = ∑ i, g i • lft χ (m i) (a i) →
    F16.CoxeterSystem.geometricRepresentation cs r (lft χ m' (xv χ (b j))) =
      ∑ i, g i • (if 0 ≤ time χ (a i) (m i) then lft χ (m i) (xv χ (a i))
        else F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lft χ (m i) (xv χ (a i))))

/-- `R` is the dual basis of the weights of the cluster with the list `a`: `2 (R_i, x_{a j})` is 1 for `i = j` and 0 for `i ≠ j`. (The roots of the library have the norm 1 and `x` is one half of the
weight in this normalization.) -/
def IsDual (χ : Bicolouring cs) (a R : B → B →₀ ℝ) : Prop :=
  ∀ i j, 2 * F16.CoxeterMatrix.geometricForm M (R i) (xv χ (a j)) = if i = j then 1 else 0

/-- `u_x(y)`: `+1` if the time of the label `x` in `[0, h+1]` is at most the time of `y`, and `-1` if it is later. -/
noncomputable def uu (χ : Bicolouring cs) (x y : B →₀ ℝ) : ℝ := if levIdx χ x ≤ levIdx χ y then 1 else -1

/-- The sign of (time of `x'`) - (time of `x`) for two labels with different times in `[0, h+1]`. -/
noncomputable def ep (χ : Bicolouring cs) (x x' : B →₀ ℝ) : ℝ := if levIdx χ x < levIdx χ x' then 1 else -1

/-- `b` is obtained from `a` by a flip at the index `k`: two lists of clusters that differ exactly at `k`. -/
def IsFlipAt (χ : Bicolouring cs) (a a' : B → B →₀ ℝ) (k : B) : Prop :=
  Lists χ a ∧ Lists χ a' ∧ (∀ i, i ≠ k → a' i = a i) ∧ a' k ≠ a k

end Defs

def UNIT_CLJUMP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ a : B → B →₀ ℝ, Lists χ a → (∃! R, IsDual χ a R) ∧ ∀ k, ∃ a', IsFlipAt χ a a' k) ∧
    (∀ a b : B → B →₀ ℝ, Lists χ a → Lists χ b → (∃! G : Matrix B B ℝ, IsWindow χ a b G) ∧ (∃! r : W, IsTrans χ a b r) ∧
      ∀ (G : Matrix B B ℝ) (r : W), IsWindow χ a b G → IsTrans χ a b r →
        ∀ j, F16.CoxeterSystem.geometricRepresentation cs r (xv χ (b j)) = ∑ i, (uu χ (a i) (b j) * G i j) • xv χ (a i)) ∧
    ∀ (a a' : B → B →₀ ℝ) (k : B), IsFlipAt χ a a' k → ∀ R R' : B → B →₀ ℝ, IsDual χ a R → IsDual χ a' R' →
      (levIdx χ (a k) ≠ levIdx χ (a' k) ∧ R' k = -R k ∧ (∃ (w : W) (i : B), R k = F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) ∧
        ∀ i, 0 ≤ ep χ (a k) (a' k) * F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (R k) i) ∧
      ∀ b : B → B →₀ ℝ, Lists χ b → ∀ G G' : Matrix B B ℝ, IsWindow χ a b G → IsWindow χ a' b G' → ∀ r r' : W, IsTrans χ a b r → IsTrans χ a' b r' →
        (∀ j, G' k j = -G k j ∧ (G k j ≠ 0 →
          (0 < G k j ↔ time χ (a' k) (num χ (a' k) (b j)) < time χ (a k) (num χ (a k) (b j))) ∧ 0 < -(ep χ (a k) (a' k) * uu χ (a k) (b j) * uu χ (a' k) (b j)) * G k j)) ∧
        (∃ j, G k j ≠ 0) ∧
        (((∀ j, 0 ≤ ep χ (a k) (a' k) * G k j) ∧ ∀ v, F16.CoxeterSystem.geometricRepresentation cs r v = F16.CoxeterSystem.geometricRepresentation cs r' v -
              (2 * F16.CoxeterMatrix.geometricForm M (R k) (F16.CoxeterSystem.geometricRepresentation cs r' v)) • R k) ∨
          ((∀ j, ep χ (a k) (a' k) * G k j ≤ 0) ∧ r = r')) ∧
        ∀ j, G k j ≠ 0 → (r = r' ↔ uu χ (a k) (b j) = uu χ (a' k) (b j))

end CLJUMP

namespace CLJUMP

open F1 F16 F74

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

set_option linter.unusedSectionVars false

/-- the dual root of a member of a frame is a lifted root (the first half of the proof of `L73EF.pivot_nonpos`) -/
theorem dual_root {V I : Type} [AddCommGroup V] [Module ℝ V] [Fintype I] [DecidableEq I] {F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {c : V →ₗ[ℝ] V} {h : ℤ} {S : ℤ → Set V} {z : I → V} {τ : I → ℤ}
    (H : L73EF.EulerFrame F c h S) (hz : L73EF.Frame F h S z τ) (k : I) : ∃ (w : ℤ) (X : V), X ∈ S w ∧ F X (z k) = 1 ∧ ∀ j, j ≠ k → F X (z j) = 0 := by
  classical
  have h1 : ∀ i, F (z i) (z i) = 1 := fun i => H.self _ _ (hz.mem i)
  have ht := hz.tri
  have hdual : ∀ s : Finset I, (∀ j ∈ s, j ≠ k ∧ τ j ≤ τ k) →
      ∃ (w : ℤ) (b : I → ℝ), z k - ∑ i ∈ s, b i • z i ∈ S w ∧
        F (z k - ∑ i ∈ s, b i • z i) (z k) = 1 ∧
        ∀ j, j ≠ k → (j ∈ s ∨ τ k < τ j) → F (z k - ∑ i ∈ s, b i • z i) (z j) = 0 := by
    intro s
    refine Finset.induction_on_min_value τ s ?_ ?_
    · intro _
      refine ⟨τ k, 0, by simpa using hz.mem k, by simp [h1], ?_⟩
      intro j hj hjs
      rcases hjs with hjs | hjs
      · simp at hjs
      · simpa using ht k j hj.symm hjs.le
    · intro i s his hmin ih hs
      obtain ⟨w, b, hw, hwk, hw0⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
      obtain ⟨hik, hile⟩ := hs i (Finset.mem_insert_self _ _)
      set W := z k - ∑ i ∈ s, b i • z i with hW
      have e1 : F (z i) W = 0 := by
        rw [hW, map_sub, ht i k hik hile, map_sum, Finset.sum_eq_zero, sub_zero]
        intro j hj
        rw [map_smul, ht i j (by rintro rfl; exact his hj) (hmin j hj), smul_zero]
      obtain ⟨w', hw'⟩ := H.refl _ _ _ _ hw (hz.mem i)
      rw [e1, add_zero] at hw'
      have hWn : z k - ∑ j ∈ insert i s, (Function.update b i (F W (z i))) j • z j =
          W - F W (z i) • z i := by
        have hsum : ∑ j ∈ s, (Function.update b i (F W (z i))) j • z j = ∑ j ∈ s, b j • z j :=
          Finset.sum_congr rfl fun j hj => by
            rw [Function.update_of_ne (by rintro rfl; exact his hj)]
        rw [Finset.sum_insert his, Function.update_self, hsum, hW]
        abel
      refine ⟨w', Function.update b i (F W (z i)), ?_, ?_, ?_⟩
      · rw [hWn]; exact hw'
      · rw [hWn, map_sub, LinearMap.sub_apply, hwk, map_smul, LinearMap.smul_apply,
          ht i k hik hile, smul_zero, sub_zero]
      · intro j hj hjs
        rw [hWn, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
        by_cases hji : j = i
        · rw [hji, h1, smul_eq_mul, mul_one, sub_self]
        · have hjs' : j ∈ s ∨ τ k < τ j := by
            rcases hjs with hjs | hjs
            · exact Or.inl ((Finset.mem_insert.mp hjs).resolve_left hji)
            · exact Or.inr hjs
          rw [hw0 j hj hjs', ht i j (Ne.symm hji) (by
            rcases hjs' with hjs | hjs
            · exact hmin j hjs
            · omega), smul_zero, sub_zero]
  obtain ⟨w₀, d, hX, hXk, hX0⟩ := hdual (Finset.univ.filter fun j => j ≠ k ∧ τ j ≤ τ k) (by simp)
  refine ⟨w₀, _, hX, hXk, fun j hj => hX0 j hj ?_⟩
  by_cases hjk : τ j ≤ τ k
  · left; simp [hj, hjk]
  · right; omega

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

theorem mul_ap (g g' : W) (v : B →₀ ℝ) : σ (g * g') v = σ g (σ g' v) := by rw [map_mul]; rfl

theorem inv_ap (g : W) (v : B →₀ ℝ) : σ g⁻¹ (σ g v) = v := by rw [← mul_ap, inv_mul_cancel, map_one]; rfl

theorem ap_inv (g : W) (v : B →₀ ℝ) : σ g (σ g⁻¹ v) = v := by rw [← mul_ap, mul_inv_cancel, map_one]; rfl

theorem form_inv (g : W) (u v : B →₀ ℝ) : β (σ g u) (σ g v) = β u v := F16.Glue.geometricForm_geometricRepresentation cs g u v

theorem form_comm (u v : B →₀ ℝ) : β u v = β v u := F16.Glue.geometricForm_comm u v

include cs in
theorem form_ext {u v : B →₀ ℝ} (h : ∀ x, β u x = β v x) : u = v := by
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs (u - v) (sub_ne_zero.2 hne)
  have h0 : ∀ w, β (u - v) w = 0 := fun w => by rw [LinearMap.map_sub, LinearMap.sub_apply, h, sub_self]
  rw [h0] at h1
  exact lt_irrefl _ h1

/-- the map `x` is linear -/
noncomputable def X : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := L73W.resolv cs χ

theorem X_apply (v : B →₀ ℝ) : X cs χ v = xv χ v := rfl

theorem lev_le (hM : IsIrreducible M) {a : B → B →₀ ℝ} (ha : Lists χ a) (i : B) : levIdx χ (a i) ≤ χ.order + 1 := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1

theorem span_top {a : B → B →₀ ℝ} (ha : Lists χ a) : Submodule.span ℝ (Set.range fun i => xv χ (a i)) = ⊤ := by
  have hg := (F76.OneSheet.isCluster_iff cs χ _).mp ha.2
  rw [eq_top_iff, ← F76.OneSheet.span_xv_eq_top cs χ _ hg.1 hg.2]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 x.2
  exact ⟨j, by simp only [hj]⟩

theorem ext_w {a : B → B →₀ ℝ} (ha : Lists χ a) {u v : B →₀ ℝ} (h : ∀ i, β u (xv χ (a i)) = β v (xv χ (a i))) : u = v := by
  refine form_ext cs fun x => ?_
  have : (β u) = (β v) := LinearMap.ext_on_range (span_top cs χ ha) h
  rw [this]

theorem isEnum {a : B → B →₀ ℝ} (ha : Lists χ a) : L73W.IsEnum χ a := ⟨ha.1, ha.2⟩

include hM in
theorem win {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) (j : B) :
    b j = ∑ i, G i j • F79.winLift χ (levIdx χ (b j) + 1) (a i) := by
  obtain ⟨G0, hP, -, -, hu⟩ := FANCHAR.pr cs χ hM ha hb
  obtain rfl := hu G hG
  obtain ⟨Q, hQ⟩ := L73W.isPair_exists cs χ hM (isEnum cs χ ha) b
  have h1 : FANCHAR.IsWindow χ a b Q := by
    have hP' := FANDET.pair cs χ hM ha hb (Gm := Q) hQ
    exact fun j => hP'.exp' j
  rw [← hu Q h1]; exact hQ j

include hM in
theorem far {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) {i j : B} (hne : G i j ≠ 0) :
    (levIdx χ (b j) : ℤ) - χ.order ≤ levIdx χ (a i) := by
  obtain ⟨G0, hP, -, -, hu⟩ := FANCHAR.pr cs χ hM ha hb
  obtain rfl := hu G hG
  by_contra h
  exact hne (hP.G_far (not_le.1 h))

include hM in
theorem top {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) {i j : B} (hne : G i j ≠ 0) :
    levIdx χ (a i) ≠ levIdx χ (b j) + 1 := by
  intro h
  have hsp := F79.Base.spec cs hM χ (mem_ap cs χ hb j)
  have hw := win cs χ hM ha hb hG j
  have : Nonempty B := ⟨j⟩
  have hinv : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha.1
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := (F84.Plugs.t65_inputs).2.2 B W M cs hM χ
  have h0 := HXT65.window_zero_low cs χ h2 h3 h4 h5 h6 (Finset.univ.image a) ha.2 (b j) (levIdx χ (b j)) hsp.1 hsp.2 (fun x => G (Function.invFun a x) j)
    (by rw [Finset.sum_image ha.1.injOn]; simp only [hinv]; exact hw) (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i)) h
  rw [hinv] at h0
  exact hne h0

theorem lft_zero (v : B →₀ ℝ) : lft χ 0 v = v := by simp [lft]

theorem cox_lft_neg_one (v : B →₀ ℝ) : σ (χ.prod true * χ.prod false) (lft χ (-1) v) = -v := by
  unfold lft
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, zpow_neg_one, zpow_neg_one, mul_inv_cancel, map_one, Module.End.one_apply]; norm_num

include hM in
/-- (S), the signed column -/
theorem trans_row {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) {r : W} (hr : IsTrans χ a b r) (j : B) :
    σ r (xv χ (b j)) = ∑ i, (uu χ (a i) (b j) * G i j) • xv χ (a i) := by
  have hbj := lev_le cs χ hM hb j
  have h := hr j 0 (fun i => num χ (a i) (b j)) (fun i => G i j) (by unfold time; omega) (by unfold time; omega)
    (fun i => by have := lev_le cs χ hM ha i; unfold time num; split_ifs <;> constructor <;> omega) (by rw [lft_zero]; exact hG j)
  rw [lft_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hg : G i j = 0
  · rw [hg]; simp
  have hlev := lev_le cs χ hM ha i
  have h1 := far cs χ hM ha hb hG hg
  have h2 := top cs χ hM ha hb hG hg
  unfold uu
  by_cases h3 : levIdx χ (a i) ≤ levIdx χ (b j)
  · have hn : num χ (a i) (b j) = 0 := by unfold num; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hn, ite_eq_left (by unfold time; omega), ite_eq_left h3, lft_zero, one_mul]
  · have hn : num χ (a i) (b j) = -1 := by unfold num; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hn, ite_eq_right (by unfold time; omega), ite_eq_right h3, cox_lft_neg_one, neg_one_mul, neg_smul, smul_neg]

include hM in
theorem trans_exists {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) : ∃! r : W, IsTrans χ a b r := by
  have h := (FANTRANS.unitProof_FANTRANS B W M cs hM χ a b ha hb 0).2.2.2
  simp only [zero_add] at h
  exact h

include hM in
/-- the partner element is the transition element, up to the fixed element `c_0` -/
theorem trans_partner {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') {r : W} (hr : IsTrans χ a a' r) :
    P6V.Partner χ (Finset.univ.image a) (Finset.univ.image a') (χ.prod false * r * (χ.prod false)⁻¹) := by
  classical
  obtain ⟨G, hG⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a a' ha ha').1).exists
  have hc := ha.2
  have hd := ha'.2
  have hg : HXT61.GramLabel cs χ := F82.gramLabelAll_of_middle F84.Opt.g2MiddleAll B W M cs hM χ
  obtain ⟨w, hw⟩ := HXT61.labelSheet_of_gram cs hM χ
    (HXT62.labelsOfCluster cs hM χ) (HXT62.ridgeReflection cs hM χ)
    (fun _ _ h k => HXP6S3Aux.cluster_flip_path (HXP6S3Aux.mem_clusters_iff.mpr h) (HXP6S3Aux.mem_clusters_iff.mpr k))
    (fun _ h => HXP6S3Aux.cluster_xv_span hM (HXP6S3Aux.mem_clusters_iff.mpr h)) hg _ _ hc hd
  have hrw : r = w := by
    refine FANTRANS.basis_unique cs χ hM ha' fun j => ?_
    have hmem : a' j ∈ Finset.univ.image a' := Finset.mem_image_of_mem a' (Finset.mem_univ j)
    have hsp := F79.Base.spec cs hM χ (mem_ap cs χ ha' j)
    rw [trans_row cs χ hM ha ha' hG hr j, hw _ hmem _ hsp.1 hsp.2]
    have : Nonempty B := ⟨j⟩
    have hinv : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha.1
    have h := HXT77.labelY_window cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (Finset.univ.image a) ha.2 (a' j) (levIdx χ (a' j)) (fun x => G (Function.invFun a x) j)
      (by rw [Finset.sum_image ha.1.injOn]; simp only [hinv]; exact win cs χ hM ha ha' hG j)
    refine (h.trans ?_).symm
    rw [Finset.sum_image ha.1.injOn]
    simp only [hinv]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : G i j = 0
    · rw [h0]; simp
    have h2 := top cs χ hM ha ha' hG h0
    congr 2
    unfold uu
    show F79.winSign χ (levIdx χ (a' j) + 1) (a i) = _
    unfold F79.winSign
    split_ifs <;> first | rfl | omega
  subst hrw
  intro b hb x hx
  obtain ⟨hp, hap⟩ := HXT41.levIdx_spec cs hM χ (HXT80.mem_aPos_of_isCluster hd hx)
  obtain ⟨hq, hbq⟩ := HXT41.levIdx_spec cs hM χ (HXT80.mem_aPos_of_isCluster hc hb)
  simp only [P6V.lpt, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply,
    F16.Glue.geometricForm_geometricRepresentation, hw x hx _ hp hap]
  exact HXP6S3Aux.label_pairing_eq_beta hM (HXP6S3Aux.mem_clusters_iff.mpr hc) hb hp hq hap hbq

/-- the dual vectors are determined by the weights -/
theorem dual_unique {a R R' : B → B →₀ ℝ} (ha : Lists χ a) (h : IsDual χ a R) (h' : IsDual χ a R') : R = R' :=
  funext fun i => ext_w cs χ ha fun j => by linarith [h i j, h' i j]

include hM in
/-- each dual vector is a lifted root -/
theorem dual_exists {a : B → B →₀ ℝ} (ha : Lists χ a) : ∃ R : B → B →₀ ℝ, IsDual χ a R ∧ ∀ k, ∃ (w : W) (i : B), R k = σ w (simpleRoot i) := by
  have hE := L73W.eulerFrame cs χ hM
  have hf := L73W.frame_of_cluster cs χ hM (χ.order + 1) (isEnum cs χ ha)
  have h : ∀ k, ∃ (w : ℤ) (X : B →₀ ℝ), X ∈ L73W.liftedAt cs χ w ∧ L73W.eul cs χ X (F79.winLift χ (χ.order + 1) (a k)) = 1 ∧
      ∀ j, j ≠ k → L73W.eul cs χ X (F79.winLift χ (χ.order + 1) (a j)) = 0 := fun k => dual_root hE hf k
  simp only [L73W.winLift_top cs χ hM (mem_ap cs χ ha _), L73W.eul_apply] at h
  choose w R h1 h2 h3 using h
  refine ⟨R, fun i j => ?_, fun k => ?_⟩
  · split_ifs with hij
    · rw [← hij]; exact h2 i
    · exact h3 i j (Ne.symm hij)
  · obtain ⟨m, i, ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ := h1 k
    · refine ⟨(χ.prod true * χ.prod false) ^ m * cs.simple i, i, ?_⟩
      rw [mul_ap, F16.Glue.geometricRepresentation_simple_simpleRoot]; exact h
    · exact ⟨_, i, h⟩

/-- the reflection formula: a linear map that fixes ... two dual vectors at `k` of clusters that differ at `k` are parallel -/
theorem pair_dual {a R : B → B →₀ ℝ} (hR : IsDual χ a R) (g : B → ℝ) (k : B) : 2 * β (R k) (∑ i, g i • xv χ (a i)) = g k := by
  rw [map_sum, Finset.mul_sum, Finset.sum_eq_single k]
  · rw [map_smul, smul_eq_mul]; have := hR k k; rw [ite_eq_left rfl] at this; linear_combination g k * this
  · intro i _ hi; rw [map_smul, smul_eq_mul]; have := hR k i; rw [ite_eq_right (Ne.symm hi)] at this; linear_combination g i * this
  · intro h; exact absurd (Finset.mem_univ k) h

/-- the last cluster: the labels of the times `h` and `h + 1` -/
noncomputable def tl (χ : Bicolouring cs) (i : B) : B →₀ ℝ := if χ.colour i = true then -simpleRoot i else simpleRoot i

theorem lists_of {a : B → B →₀ ℝ} (hinj : Function.Injective a) (hmem : ∀ i, a i ∈ aPos cs) (hc : ∀ i j, i ≠ j → Compat χ (a i) (a j)) : Lists χ a := by
  refine ⟨hinj, (F76.OneSheet.isCluster_iff cs χ _).mpr ⟨?_, by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]⟩⟩
  rw [F44.Bridge.mem_gammaC_iff]
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx; exact hmem j
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
    exact hc i j fun h => hxy (by rw [h])

theorem simple_inj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := by
  unfold simpleRoot at h
  exact Finsupp.single_left_injective one_ne_zero h

theorem simple_ne_neg (i j : B) : (simpleRoot i : B →₀ ℝ) ≠ -simpleRoot j := by
  intro h
  have := congrArg (fun v : B →₀ ℝ => v i) h
  simp only [simpleRoot, Finsupp.single_apply, Finsupp.neg_apply, ite_true] at this
  split_ifs at this <;> norm_num at this

include hM in
theorem lev_tl (i : B) : χ.order ≤ levIdx χ (tl cs χ i) := by
  have ht := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hM χ)
  unfold tl
  split_ifs with h
  · have hm : -(simpleRoot i : B →₀ ℝ) ∈ lev χ (χ.order + 1) := by rw [ht.2]; exact ⟨i, h, rfl⟩
    rw [HXT41.levIdx_eq cs hM χ le_rfl hm]; omega
  · have hm : (simpleRoot i : B →₀ ℝ) ∈ lev χ χ.order := by rw [ht.1]; exact ⟨i, by simpa using h, rfl⟩
    rw [HXT41.levIdx_eq cs hM χ (by omega) hm]

include hM in
theorem lists_tl : Lists χ (tl cs χ) := by
  have hm : ∀ i, tl cs χ i ∈ aPos cs := fun i => by
    unfold tl; split_ifs
    · exact F44.Vert.neg_simpleRoot_mem_aPos cs i
    · exact F44.Vert.simpleRoot_mem_aPos cs i
  have hinj : Function.Injective (tl cs χ) := by
    intro i j h
    unfold tl at h
    split_ifs at h
    · exact simple_inj (neg_injective h)
    · exact absurd h.symm (simple_ne_neg _ _)
    · exact absurd h (simple_ne_neg _ _)
    · exact simple_inj h
  have hc : ∀ i j, i ≠ j → levIdx χ (tl cs χ j) ≤ levIdx χ (tl cs χ i) → Compat χ (tl cs χ i) (tl cs χ j) := fun i j hij hle => by
    have h1 := HXT41.levIdx_spec cs hM χ (hm i)
    have h2 := HXT41.levIdx_spec cs hM χ (hm j)
    exact HXT90.compat_of_lev_adj cs hM χ h1.1 hle (h1.1.trans (by have := lev_tl cs χ hM j; omega)) h1.2 h2.2 fun h => hij (hinj h)
  refine lists_of cs χ hinj hm fun i j hij => ?_
  rcases le_total (levIdx χ (tl cs χ j)) (levIdx χ (tl cs χ i)) with h | h
  · exact hc i j hij h
  · exact (F44.Bridge.compat_symm cs hM χ (hm i) (hm j) fun h => hij (hinj h)).2 (hc j i hij.symm h)

include hM in
/-- the row of the last cluster is read by the dual vector -/
theorem row_tl {a R : B → B →₀ ℝ} (ha : Lists χ a) (hR : IsDual χ a R) {G : Matrix B B ℝ} (hG : IsWindow χ a (tl cs χ) G) (k j : B) :
    G k j = 2 * β (R k) (xv χ (tl cs χ j)) := by
  have hw := win cs χ hM ha (lists_tl cs χ hM) hG j
  have h1 : tl cs χ j = ∑ i, G i j • a i := by
    refine hw.trans (Finset.sum_congr rfl fun i _ => ?_)
    have h2 := lev_le cs χ hM ha i
    have h3 := lev_tl cs χ hM j
    unfold F79.winLift
    rw [ite_eq_left (by omega)]
  have h2 : xv χ (tl cs χ j) = ∑ i, G i j • xv χ (a i) := by
    rw [← X_apply cs χ, h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  rw [h2, pair_dual cs χ hR]

theorem form_omega {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) (j : B) : β v (ω j) = v j := by
  have h : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
    ext l
    rw [Finset.sum_apply']
    simp [simpleRoot, Finsupp.single_apply]
  conv_lhs => rw [h]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [map_smul, LinearMap.smul_apply, hω j j, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro i _ hi; rw [map_smul, LinearMap.smul_apply, hω j i, ite_eq_right hi, smul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem xv_neg (v : B →₀ ℝ) : xv χ (-v) = -xv χ v := (X cs χ).map_neg v

/-- the colouring in the older structure of the same shape -/
def t20 (χ : Bicolouring cs) : F20.Bicolouring cs := ⟨χ.colour, χ.comm⟩

theorem c0_c0 (v : B →₀ ℝ) : σ (χ.prod false) (σ (χ.prod false) v) = v := F20.VecApi.prod_prod_apply cs (t20 cs χ) false v

theorem form_tl {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (v : B →₀ ℝ) (j : B) :
    2 * β v (xv χ (tl cs χ j)) = -(σ (χ.prod false) v j) := by
  have h : xv χ (tl cs χ j) = -((1 / 2 : ℝ) • σ (χ.prod false) (ω j)) := by
    unfold tl
    split_ifs with h
    · have h1 : σ (χ.prod false) (ω j) = ω j := F20.VecApi.prod_omega_other cs (t20 cs χ) ω hω j false (by show χ.colour j ≠ false; rw [h]; decide)
      rw [h1]; exact F20.VecApi.xv_negSimple_black' cs (t20 cs χ) ω hω j h
    · have : xv χ (-simpleRoot j) = (1 / 2 : ℝ) • σ (χ.prod false) (ω j) := F20.VecApi.xv_negSimple_white' cs (t20 cs χ) ω hω j (by show χ.colour j = false; simpa using h)
      rw [xv_neg] at this
      rw [← this, neg_neg]
  rw [h, ← form_omega hω, ← form_inv cs (χ.prod false) (σ (χ.prod false) v), c0_c0, map_neg, map_smul, smul_eq_mul]
  ring

include hM in
theorem flip_exists {a : B → B →₀ ℝ} (ha : Lists χ a) (k : B) : ∃ a', IsFlipAt χ a a' k := by
  have hg := (F76.OneSheet.isCluster_iff cs χ _).mp ha.2
  have hsub : (Finset.univ.erase k).image a ⊆ Finset.univ.image a := Finset.image_subset_image (Finset.erase_subset _ _)
  have hE : (Finset.univ.erase k).image a ∈ gammaC χ := by
    have h1 := hg.1
    rw [F44.Bridge.mem_gammaC_iff] at h1 ⊢
    exact ⟨fun x hx => h1.1 (hsub hx), fun x hx y hy hxy => h1.2 x (hsub hx) y (hsub hy) hxy⟩
  have hcE : ((Finset.univ.erase k).image a).card + 1 = Fintype.card B := by
    rw [Finset.card_image_of_injective _ ha.1, Finset.card_erase_add_one (Finset.mem_univ k), Finset.card_univ]
  have h2 : ((gammaC χ).filter (fun f => (Finset.univ.erase k).image a ⊆ f ∧ f.card = Fintype.card B)).card = 2 := by
    convert F60.gamma_ridge2 cs χ _ hE hcE
  obtain ⟨f, hf, hfne⟩ := Finset.exists_mem_ne (by rw [h2]; norm_num) (Finset.univ.image a)
  obtain ⟨hf1, hf2, hf3⟩ := Finset.mem_filter.1 hf
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (f \ (Finset.univ.erase k).image a).card = 1 by
    have := Finset.card_sdiff_add_card_eq_card hf2; omega)
  have hyf : y ∈ f ∧ y ∉ (Finset.univ.erase k).image a := Finset.mem_sdiff.1 (by rw [hy]; exact Finset.mem_singleton_self y)
  have hya : ∀ i, i ≠ k → a i ≠ y := fun i hi h => hyf.2 (Finset.mem_image.2 ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩, h⟩)
  have him : Finset.univ.image (Function.update a k y) = f := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      by_cases hi : i = k
      · rw [hi, Function.update_self]; exact hyf.1
      · rw [Function.update_of_ne hi]; exact hf2 (Finset.mem_image_of_mem a (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩))
    · intro hv
      by_cases h : v ∈ (Finset.univ.erase k).image a
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, Function.update_of_ne (Finset.mem_erase.1 hi).1 _ _⟩
      · have : v ∈ f \ (Finset.univ.erase k).image a := Finset.mem_sdiff.2 ⟨hv, h⟩
        rw [hy, Finset.mem_singleton] at this
        exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, by rw [this, Function.update_self]⟩
  have hak : a k ≠ y := by
    intro h
    refine hfne (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      by_cases hi : i = k
      · rw [hi, h]; exact hyf.1
      · exact hf2 (Finset.mem_image_of_mem a (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩))
    · rw [hf3, hg.2]
  refine ⟨Function.update a k y, ha, ⟨?_, ?_⟩, fun i hi => Function.update_of_ne hi _ _, by rw [Function.update_self]; exact hak.symm⟩
  · intro i j hij
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij; exact absurd hij.symm (hya j hj)
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij; exact absurd hij (hya i hi)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij; exact ha.1 hij
  · rw [him]; exact (F76.OneSheet.isCluster_iff cs χ _).mpr ⟨hf1, hf3⟩

theorem uu_cases (x y : B →₀ ℝ) : uu χ x y = 1 ∨ uu χ x y = -1 := by unfold uu; split_ifs <;> simp

theorem ep_cases (x y : B →₀ ℝ) : ep χ x y = 1 ∨ ep χ x y = -1 := by unfold ep; split_ifs <;> simp

include hM in
theorem lev_ne {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) : levIdx χ (a k) ≠ levIdx χ (a' k) := by
  intro h
  have := (FANFLIP.unitProof_FANFLIP B W M cs hM χ a a' k hf.1 hf.2.1 (fun e he => (hf.2.2.1 e he).symm) hf.2.2.2.symm 0 0 (by unfold time; omega) (by unfold time; omega)).1.1
  unfold time at this
  omega

theorem flip_symm {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) : IsFlipAt χ a' a k := ⟨hf.2.1, hf.1, fun i hi => (hf.2.2.1 i hi).symm, hf.2.2.2.symm⟩

include hM in
/-- the pivot inequality for one label, in the order `a`, `a'` -/
theorem pivot_le {a a' b : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) (j : B)
    (h : L73W.winTime χ (levIdx χ (b j) + 1) (a k) < L73W.winTime χ (levIdx χ (b j) + 1) (a' k)) : G k j ≤ 0 := by
  have hE := L73W.eulerFrame cs χ hM
  have hz := L73W.frame_of_cluster cs χ hM (levIdx χ (b j) + 1) (isEnum cs χ hf.1)
  have hz' := L73W.frame_of_cluster cs χ hM (levIdx χ (b j) + 1) (isEnum cs χ hf.2.1)
  have hbj := lev_le cs χ hM hb j
  have h1 := L73W.winTime_bounds cs χ hM (levIdx χ (b j) + 1) (mem_ap cs χ hf.1 k)
  have h2 := L73W.winTime_bounds cs χ hM (levIdx χ (b j) + 1) (mem_ap cs χ hf.2.1 k)
  have hsp := HXT41.levIdx_spec cs hM χ (mem_ap cs χ hb j)
  refine L73EF.pivot_nonpos (k := k) hE hz hz' (fun i hi => by simp only [hf.2.2.1 i hi, and_self]) h (by omega) (L73W.lev_lifted cs χ hM _ (b j) hsp.2 hsp.1) (by omega) (by omega) (fun i => G i j)
    (win cs χ hM hf.1 hb hG j)

include hM in
theorem neg_row {a a' b : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hb : Lists χ b) {G G' : Matrix B B ℝ} (hG : IsWindow χ a b G) (hG' : IsWindow χ a' b G') (j : B) :
    G' k j = -G k j := by
  obtain ⟨s, -, -, h, -⟩ := (L73W.cluster_flip cs χ hM (isEnum cs χ hf.1) (isEnum cs χ hf.2.1) k hf.2.2.1 hf.2.2.2).2 (b j) (mem_ap cs χ hb j) (fun i => G i j) (fun i => G' i j)
    (win cs χ hM hf.1 hb hG j) (win cs χ hM hf.2.1 hb hG' j)
  exact h

include hM in
theorem time_win {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {G : Matrix B B ℝ} (hG : IsWindow χ a b G) {i j : B} (hne : G i j ≠ 0) :
    time χ (a i) (num χ (a i) (b j)) = L73W.winTime χ (levIdx χ (b j) + 1) (a i) := by
  have h1 := far cs χ hM ha hb hG hne
  unfold time num L73W.winTime
  split_ifs <;> omega

include hM in
/-- (P), the direction of the pivot -/
theorem pivot {a a' b : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hb : Lists χ b) {G G' : Matrix B B ℝ} (hG : IsWindow χ a b G) (hG' : IsWindow χ a' b G') (j : B) (hne : G k j ≠ 0) :
    (0 < G k j ↔ time χ (a' k) (num χ (a' k) (b j)) < time χ (a k) (num χ (a k) (b j))) ∧ 0 < -(ep χ (a k) (a' k) * uu χ (a k) (b j) * uu χ (a' k) (b j)) * G k j := by
  have hn := neg_row cs χ hM hf hb hG hG' j
  have hne' : G' k j ≠ 0 := by rw [hn]; exact neg_ne_zero.2 hne
  rw [time_win cs χ hM hf.1 hb hG hne, time_win cs χ hM hf.2.1 hb hG' hne']
  have h1 := pivot_le cs χ hM hf hb hG j
  have h2 := pivot_le cs χ hM (flip_symm cs χ hf) hb hG' j
  have hp := lev_ne cs χ hM hf
  have t1 := top cs χ hM hf.1 hb hG hne
  have t2 := top cs χ hM hf.2.1 hb hG' hne'
  have l1 := lev_le cs χ hM hf.1 k
  have l2 := lev_le cs χ hM hf.2.1 k
  have e : L73W.winTime χ (levIdx χ (b j) + 1) (a k) ≠ L73W.winTime χ (levIdx χ (b j) + 1) (a' k) := by
    unfold L73W.winTime; split_ifs <;> omega
  have key : 0 < G k j ↔ L73W.winTime χ (levIdx χ (b j) + 1) (a' k) < L73W.winTime χ (levIdx χ (b j) + 1) (a k) := by
    constructor
    · intro h; by_contra h'; exact absurd (h1 (lt_of_le_of_ne (not_lt.1 h') e)) (not_le.2 h)
    · intro h; have := h2 h; rw [hn] at this; exact lt_of_le_of_ne (by linarith) hne.symm
  refine ⟨key, ?_⟩
  rcases lt_or_gt_of_ne hne with hg | hg
  · have h3 := mt key.2 (not_lt.2 hg.le)
    have : ep χ (a k) (a' k) * uu χ (a k) (b j) * uu χ (a' k) (b j) = 1 := by
      unfold L73W.winTime at h3
      unfold ep uu
      split_ifs at h3 ⊢ <;> first | (norm_num; done) | (exfalso; omega)
    rw [this]; linarith
  · have h3 := key.1 hg
    have : ep χ (a k) (a' k) * uu χ (a k) (b j) * uu χ (a' k) (b j) = -1 := by
      unfold L73W.winTime at h3
      unfold ep uu
      split_ifs at h3 ⊢ <;> first | (norm_num; done) | (exfalso; omega)
    rw [this]; linarith

include hM in
/-- (N), the normal -/
theorem normal {a a' R R' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hR : IsDual χ a R) (hR' : IsDual χ a' R') :
    R' k = -R k ∧ (∃ (w : W) (i : B), R k = σ w (simpleRoot i)) ∧ ∀ i, 0 ≤ ep χ (a k) (a' k) * σ (χ.prod false) (R k) i := by
  have hT := lists_tl cs χ hM
  obtain ⟨G, hG⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a _ hf.1 hT).1).exists
  obtain ⟨G', hG'⟩ := (((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a' _ hf.2.1 hT).1).exists
  refine ⟨ext_w cs χ hT fun j => ?_, ?_, fun j => ?_⟩
  · have h1 := row_tl cs χ hM hf.1 hR hG k j
    have h2 := row_tl cs χ hM hf.2.1 hR' hG' k j
    have h3 := neg_row cs χ hM hf hT hG hG' j
    rw [LinearMap.map_neg, LinearMap.neg_apply]; linarith
  · obtain ⟨R0, h0, h1⟩ := dual_exists cs χ hM hf.1
    rw [dual_unique cs χ hf.1 hR h0]; exact h1 k
  · obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
    have h1 := row_tl cs χ hM hf.1 hR hG k j
    rw [form_tl cs χ hω] at h1
    by_cases hne : G k j = 0
    · rw [show σ (χ.prod false) (R k) j = 0 by linarith, mul_zero]
    have h3 := (pivot cs χ hM hf hT hG hG' j hne).2
    have hne' : G' k j ≠ 0 := by rw [neg_row cs χ hM hf hT hG hG' j]; exact neg_ne_zero.2 hne
    have t1 := top cs χ hM hf.1 hT hG hne
    have t2 := top cs χ hM hf.2.1 hT hG' hne'
    have l1 := lev_le cs χ hM hf.1 k
    have l2 := lev_le cs χ hM hf.2.1 k
    have l3 := lev_tl cs χ hM j
    have u1 : uu χ (a k) (tl cs χ j) = 1 := by unfold uu; rw [ite_eq_left (by omega)]
    have u2 : uu χ (a' k) (tl cs χ j) = 1 := by unfold uu; rw [ite_eq_left (by omega)]
    rw [u1, u2, h1] at h3
    linarith

include hM in
/-- the two transition elements of a flip agree or differ by the reflection in the normal -/
theorem fold {a a' b R : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) (hb : Lists χ b) (hR : IsDual χ a R) {r r' : W} (hr : IsTrans χ a b r) (hr' : IsTrans χ a' b r') :
    r = r' ∨ ∀ v, σ r v = σ r' v - (2 * β (R k) (σ r' v)) • R k := by
  obtain ⟨R0, h0, h1⟩ := dual_exists cs χ hM hf.1
  obtain ⟨w, i, hw⟩ := h1 k
  rw [← dual_unique cs χ hf.1 hR h0] at hw
  have hroot : σ (χ.prod false) (R k) ∈ F24.roots cs := ⟨χ.prod false * w, i, by show σ (χ.prod false * w) (simpleRoot i) = _; rw [mul_ap, hw]⟩
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, s * s = 1 ∧ s • σ (χ.prod false) (R k) ∈ F16.positiveRoots cs := by
    rcases (F24.Glue.root_nonneg_or_nonpos cs _ hroot).1 with h | h
    · exact ⟨1, by norm_num, by rw [one_smul]; exact ⟨hroot, h⟩⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_smul]; exact ⟨(F24.Glue.neg_mem_roots_iff cs _).2 hroot, fun i => by simpa using h i⟩⟩
  have hn1 : β (R k) (R k) = 1 := by
    rw [hw, form_inv]; exact F16.Glue.geometricForm_simpleRoot_self i
  have hC := HXP6S3Aux.mem_clusters_iff.mpr hf.1.2
  have hC' := HXP6S3Aux.mem_clusters_iff.mpr hf.2.1.2
  have hD := HXP6S3Aux.mem_clusters_iff.mpr hb.2
  have hak : a k ∉ Finset.univ.image a' := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    by_cases hik : i = k
    · rw [hik] at hi; exact hf.2.2.2 hi
    · rw [hf.2.2.1 i hik] at hi; exact hik (hf.1.1 hi)
  have hcap : Finset.univ.image a' ∩ Finset.univ.image a = (Finset.univ.erase k).image a := by
    ext v
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h2
      refine Finset.mem_image_of_mem a (Finset.mem_erase.2 ⟨?_, Finset.mem_univ i⟩)
      rintro rfl; exact hak h1
    · intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      have hik := (Finset.mem_erase.1 hi).1
      exact ⟨by rw [← hf.2.2.1 i hik]; exact Finset.mem_image_of_mem a' (Finset.mem_univ i), Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  have hwall : P6V.IsWall χ (Finset.univ.image a') (Finset.univ.image a) (s • σ (χ.prod false) (R k)) := by
    refine ⟨fun h => hak (by rw [h]; exact Finset.mem_image_of_mem a (Finset.mem_univ k)), ?_, hpos, fun e he => ?_⟩
    · have h1 : ((Finset.univ.erase k).image a).card + 1 = (Finset.univ.image a').card := by
        rw [Finset.card_image_of_injective _ hf.1.1, Finset.card_erase_add_one (Finset.mem_univ k), Finset.card_image_of_injective _ hf.2.1.1]
      rw [← h1, ← hcap]; congr!
    · have he' : e ∈ (Finset.univ.erase k).image a := by rw [← hcap]; convert he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he'
      have h2 := hR k i
      rw [ite_eq_right (Finset.mem_erase.1 hi).1.symm] at h2
      unfold P6V.lpt
      rw [map_smul, form_inv, form_comm, show β (R k) (xv χ (a i)) = 0 by linarith, smul_zero]
  have hP := trans_partner cs χ hM hf.1 hb hr
  have hP' := trans_partner cs χ hM hf.2.1 hb hr'
  have hv : ∀ (g : W) (e : B →₀ ℝ), σ (χ.prod false * g * (χ.prod false)⁻¹) (P6V.lpt χ e) = σ (χ.prod false) (σ g (xv χ e)) := fun g e => by
    unfold P6V.lpt; rw [mul_ap, mul_ap, inv_ap]
  rcases (HXP6SEC3Aux.partners_folds (χ := χ) hM).2.2 _ hC' _ hC _ hD _ hwall (fun e => σ (χ.prod false * r' * (χ.prod false)⁻¹) (P6V.lpt χ e))
    (fun e => σ (χ.prod false * r * (χ.prod false)⁻¹) (P6V.lpt χ e)) (fun e he x hx => hP' x hx e he) (fun e he x hx => hP x hx e he) with h | h
  · left
    refine FANTRANS.basis_unique cs χ hM hb fun j => ?_
    have := h (b j) (Finset.mem_image_of_mem b (Finset.mem_univ j))
    simp only [hv] at this
    rw [← c0_c0 cs χ (σ r (xv χ (b j))), this, c0_c0]
  · right
    let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := σ r' - ((2 : ℝ) • (β (R k)).comp (σ r')).smulRight (R k)
    have hf' : ∀ v, f v = σ r' v - (2 * β (R k) (σ r' v)) • R k := fun v => rfl
    have : σ r = f := LinearMap.ext_on_range (span_top cs χ hb) fun j => by
      have := h (b j) (Finset.mem_image_of_mem b (Finset.mem_univ j))
      simp only [hv] at this
      rw [hf', ← c0_c0 cs χ (σ r (xv χ (b j))), this]
      unfold P6V.reflectIn
      simp only [map_smul, LinearMap.smul_apply, form_inv, smul_eq_mul, hn1, mul_one, hs, div_one, smul_smul]
      rw [LinearMap.map_sub, map_smul, c0_c0, c0_c0, form_comm (σ r' _) (R k)]
      congr 2
      linear_combination (2 * β (R k) (σ r' (xv χ (b j)))) * hs
    intro v
    rw [this, hf']

end

theorem unitProof_CLJUMP : UNIT_CLJUMP := by
  intro B W _ _ M _ _ cs hM χ
  refine ⟨fun a ha => ⟨?_, flip_exists cs χ hM ha⟩, fun a b ha hb => ⟨((FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a b ha hb).1, trans_exists cs χ hM ha hb,
    fun G r hG hr j => trans_row cs χ hM ha hb hG hr j⟩, fun a a' k hf R R' hR hR' => ⟨⟨lev_ne cs χ hM hf, normal cs χ hM hf hR hR'⟩, fun b hb G G' hG hG' r r' hr hr' => ?_⟩⟩
  · obtain ⟨R, h, -⟩ := dual_exists cs χ hM ha
    exact ⟨R, h, fun R' h' => dual_unique cs χ ha h' h⟩
  have hR'k := (normal cs χ hM hf hR hR').1
  have hrow : ∀ j, 2 * F16.CoxeterMatrix.geometricForm M (R k) (F16.CoxeterSystem.geometricRepresentation cs r (xv χ (b j))) = uu χ (a k) (b j) * G k j := fun j => by
    rw [trans_row cs χ hM hf.1 hb hG hr j]; exact pair_dual cs χ hR (fun i => uu χ (a i) (b j) * G i j) k
  have hrow' : ∀ j, 2 * F16.CoxeterMatrix.geometricForm M (R k) (F16.CoxeterSystem.geometricRepresentation cs r' (xv χ (b j))) = uu χ (a' k) (b j) * G k j := fun j => by
    have h1 := pair_dual cs χ hR' (fun i => uu χ (a' i) (b j) * G' i j) k
    rw [← trans_row cs χ hM hf.2.1 hb hG' hr' j, hR'k, LinearMap.map_neg, LinearMap.neg_apply, neg_row cs χ hM hf hb hG hG' j] at h1
    linarith
  have hP := fun j => pivot cs χ hM hf hb hG hG' j
  have hne : ∃ j, G k j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : R k = 0 := by
      have h1 : ∀ v, F16.CoxeterMatrix.geometricForm M (R k) (F16.CoxeterSystem.geometricRepresentation cs r v) = 0 := by
        intro v
        have : (F16.CoxeterMatrix.geometricForm M (R k)).comp (F16.CoxeterSystem.geometricRepresentation cs r) = 0 :=
          LinearMap.ext_on_range (span_top cs χ hb) fun j => by
            have := hrow j; rw [hcon j, mul_zero] at this
            rw [LinearMap.comp_apply, LinearMap.zero_apply]; linarith
        exact LinearMap.congr_fun this v
      refine form_ext cs fun x => ?_
      have := h1 (F16.CoxeterSystem.geometricRepresentation cs r⁻¹ x)
      rw [ap_inv] at this
      rw [this]; simp
    have := hR k k
    rw [h0, ite_eq_left rfl] at this
    simp at this
  have hns : ∀ j, G k j ≠ 0 → (r = r' ↔ uu χ (a k) (b j) = uu χ (a' k) (b j)) ∧ (r = r' → ep χ (a k) (a' k) * G k j < 0) ∧
      ((∀ v, F16.CoxeterSystem.geometricRepresentation cs r v = F16.CoxeterSystem.geometricRepresentation cs r' v -
              (2 * F16.CoxeterMatrix.geometricForm M (R k) (F16.CoxeterSystem.geometricRepresentation cs r' v)) • R k) → 0 < ep χ (a k) (a' k) * G k j) := by
    intro j hj
    have h1 := (hP j hj).2
    have hn1 : F16.CoxeterMatrix.geometricForm M (R k) (R k) = 1 := by
      obtain ⟨w, i, hw⟩ := (normal cs χ hM hf hR hR').2.1
      rw [hw, form_inv]; exact F16.Glue.geometricForm_simpleRoot_self i
    have e1 : r = r' → uu χ (a k) (b j) = uu χ (a' k) (b j) := fun h => by
      have h2 := hrow j; rw [h, hrow' j] at h2
      exact (mul_right_cancel₀ hj h2).symm
    have e2 : (∀ v, F16.CoxeterSystem.geometricRepresentation cs r v = F16.CoxeterSystem.geometricRepresentation cs r' v -
              (2 * F16.CoxeterMatrix.geometricForm M (R k) (F16.CoxeterSystem.geometricRepresentation cs r' v)) • R k) → uu χ (a k) (b j) = -uu χ (a' k) (b j) := fun h => by
      have h2 := hrow j
      rw [h, LinearMap.map_sub, map_smul, smul_eq_mul, hn1] at h2
      have h3 := hrow' j
      refine mul_right_cancel₀ hj ?_
      linear_combination -h2 - h3
    have h1' : ∀ s : ℝ, -(ep χ (a k) (a' k) * s) * G k j = -s * (ep χ (a k) (a' k) * G k j) := fun s => by ring
    refine ⟨⟨e1, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
    · rcases fold cs χ hM hf hb hR hr hr' with h2 | h2
      · exact h2
      · exfalso
        have := e2 h2
        rcases uu_cases cs χ (a' k) (b j) with h3 | h3 <;> rw [h, h3] at this <;> norm_num at this
    · have := e1 h
      rw [mul_assoc (ep χ (a k) (a' k)), h1', this] at h1
      rcases uu_cases cs χ (a' k) (b j) with h3 | h3 <;> rw [h3] at h1 <;> linarith
    · have := e2 h
      rw [mul_assoc (ep χ (a k) (a' k)), h1', this] at h1
      rcases uu_cases cs χ (a' k) (b j) with h3 | h3 <;> rw [h3] at h1 <;> linarith
  refine ⟨fun j => ⟨neg_row cs χ hM hf hb hG hG' j, hP j⟩, hne, ?_, fun j hj => (hns j hj).1⟩
  rcases fold cs χ hM hf hb hR hr hr' with h | h
  · refine Or.inr ⟨fun j => ?_, h⟩
    by_cases hj : G k j = 0
    · rw [hj, mul_zero]
    · exact ((hns j hj).2.1 h).le
  · refine Or.inl ⟨fun j => ?_, h⟩
    by_cases hj : G k j = 0
    · rw [hj, mul_zero]
    · exact ((hns j hj).2.2 h).le

end CLJUMP
