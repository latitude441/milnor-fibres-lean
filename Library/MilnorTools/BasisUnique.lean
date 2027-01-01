/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.ForkAltProdZero

@[expose] public section

/-!
# The transition element between two clusters

HAND PROOF. `a` and `a'` list two clusters. The lift number `m` of a label `v` is `(-γ)^m v`, at the time `level(v) + m (h + 2)`, where `γ` is the Coxeter element. (1) `lift_unique`: an interval of `L` integers contains exactly one number of the form `k + m L`. So each label has exactly one
lift in each window of `h + 2` times. This gives the first two clauses of `UNIT_FANTRANS`. (2) The third clause: each lift of a label of `a'` is a combination of the lifts of the labels of `a` in the window from `h` times before it to one time after it. The coefficients exist by
`unitProof_FANDET`. They are unique, because the lifts of a cluster in a window are independent (`coef_zero`). (3) `U_fix`: let `U_s` be the product of the reflections of the cluster at the levels below `s`. It fixes the weight vector `x_a` when the level of `a` is at least `s`, and it
acts on `x_a` as `γ` when not. `U_inv` is the same for the inverse. (4) `trans_zero`: for the window at the time 0 there is `r₀ ∈ W` that maps each `x_(a'_j)` to the combination of the `x_(a_i)` with the coefficients of (2) and the window signs (`u1e`, `sheet_label`, `labelY_window`).
(5) Any window: write `s = s₀ + q (h + 2)` with `0 ≤ s₀ ≤ h + 1`, and put `r = γ^q U_(s₀)(a) r₀ U_(s₀)(a')⁻¹ γ^(-q)`. By (3) and (4) it has the property for the window at `s`. The check of the signs goes by cases: the levels of `a_i` and `a'_j` below `s₀` or not, and the level of `a_i` at most
`level(a'_j) + 1` or not. (6) Uniqueness: the vectors `x_(a'_j)` of a cluster are a spanning set, and `W` acts faithfully, so an element of `W` is fixed by its values on them (`basis_unique`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANTRANS

open F1 F16 F74

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `a` lists a cluster (each label once), with the nodes as index set. -/
def Lists (χ : Bicolouring cs) (a : B → B →₀ ℝ) : Prop := Function.Injective a ∧ IsCluster χ (Finset.univ.image a)

/-- The Coxeter element `γ` of the bipartite sequence. -/
noncomputable def cox (χ : Bicolouring cs) : W := χ.prod true * χ.prod false

/-- The time of the lift number `m` of the label `a`: the level of `a` plus `m (h + 2)`. -/
noncomputable def time (χ : Bicolouring cs) (m : ℤ) (a : B →₀ ℝ) : ℤ := (levIdx χ a : ℤ) + m * ((χ.order : ℤ) + 2)

/-- The map `(-γ)^m`. The lift number `m` of a label `a` has the root `(-γ)^m a` and the weight vector `(-γ)^m x_a`. -/
noncomputable def shift (χ : Bicolouring cs) (m : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs (cox χ ^ m)

end Defs

def UNIT_FANTRANS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (a a' : B → B →₀ ℝ), Lists χ a → Lists χ a' → ∀ s : ℤ,
      (∀ j, ∃! m' : ℤ, s ≤ time χ m' (a' j) ∧ time χ m' (a' j) ≤ s + χ.order + 1) ∧
      (∀ (j : B) (m' : ℤ), ∃! m : B → ℤ, ∀ i, time χ m' (a' j) - χ.order ≤ time χ (m i) (a i) ∧ time χ (m i) (a i) ≤ time χ m' (a' j) + 1) ∧
      (∀ (j : B) (m' : ℤ) (m : B → ℤ), (∀ i, time χ m' (a' j) - χ.order ≤ time χ (m i) (a i) ∧ time χ (m i) (a i) ≤ time χ m' (a' j) + 1) →
        ∃! g : B → ℝ, shift χ m' (a' j) = ∑ i, g i • shift χ (m i) (a i)) ∧
      ∃! r : W, ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ), s ≤ time χ m' (a' j) → time χ m' (a' j) ≤ s + χ.order + 1 →
        (∀ i, time χ m' (a' j) - χ.order ≤ time χ (m i) (a i) ∧ time χ (m i) (a i) ≤ time χ m' (a' j) + 1) →
        shift χ m' (a' j) = ∑ i, g i • shift χ (m i) (a i) →
        F16.CoxeterSystem.geometricRepresentation cs r (shift χ m' (xv χ (a' j))) =
          ∑ i, g i • (if s ≤ time χ (m i) (a i) then shift χ (m i) (xv χ (a i))
            else F16.CoxeterSystem.geometricRepresentation cs (cox χ) (shift χ (m i) (xv χ (a i))))

end FANTRANS

namespace FANTRANS

open F1 F16 F74

open HXT41 (levIdx)

open HXT61 (chainU chainV labelY)

set_option linter.unusedSectionVars false

theorem lift_unique (L k x : ℤ) (hL : 0 < L) : ∃! m : ℤ, x ≤ k + m * L ∧ k + m * L ≤ x + (L - 1) := by
  have h1 := Int.emod_nonneg (k - x) hL.ne'
  have h2 := Int.emod_lt_of_pos (k - x) hL
  have h3 := Int.mul_ediv_add_emod (k - x) L
  refine ⟨-((k - x) / L), ⟨by linarith, by linarith⟩, fun m hm => ?_⟩
  have h4 : (m + (k - x) / L) * L < 1 * L := by rw [add_mul]; linarith [hm.2]
  have h5 : (-1) * L < (m + (k - x) / L) * L := by rw [add_mul]; linarith [hm.1]
  have h6 := lt_of_mul_lt_mul_right h4 hL.le
  have h7 := lt_of_mul_lt_mul_right h5 hL.le
  omega

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

theorem shift_apply (m : ℤ) (v : B →₀ ℝ) : shift χ m v = ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs (cox χ ^ m) v := rfl

theorem shift_zero (v : B →₀ ℝ) : shift χ 0 v = v := by simp [shift_apply]

theorem shift_add (m n : ℤ) (v : B →₀ ℝ) : shift χ (m + n) v = shift χ m (shift χ n v) := by
  rw [shift_apply, shift_apply, shift_apply, map_smul, smul_smul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add, map_mul, Module.End.mul_apply]

/-- the product of the reflections of the cluster at the levels `0, ..., s - 1` -/
noncomputable def U (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (s : ℕ) : W := if s = 0 then 1 else chainU χ C (s - 1)

theorem U_fix (hM : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) (s : ℕ) :
    F16.CoxeterSystem.geometricRepresentation cs (U cs χ C s) (xv χ a) =
      if s ≤ levIdx χ a then xv χ a else F16.CoxeterSystem.geometricRepresentation cs (cox χ) (xv χ a) := by
  have haP : a ∈ aPos cs := HXT80.mem_aPos_of_isCluster hC ha
  obtain ⟨h1, h2⟩ := F79.Base.spec cs hM χ haP
  unfold U
  by_cases h0 : s = 0
  · rw [ite_eq_left h0, ite_eq_left (by omega), map_one]; rfl
  rw [ite_eq_right h0]
  by_cases h : s ≤ levIdx χ a
  · rw [ite_eq_left h]
    exact F79.Base.chainFixHigh cs hM χ C hC a ha _ _ h1 (by omega) h2
  · rw [ite_eq_right h]
    have hv := F79.Base.chainFixLow cs hM χ C hC a ha _ (s - 1) h1 (by omega) h2
    conv_lhs => rw [← hv]
    rw [← Module.End.mul_apply, ← map_mul]
    unfold chainV cox
    rw [mul_inv_cancel_left]

theorem U_inv (hM : IsIrreducible M) {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) {a : B →₀ ℝ} (ha : a ∈ C) (s : ℕ) :
    F16.CoxeterSystem.geometricRepresentation cs (U cs χ C s)⁻¹ (shift χ (if s ≤ levIdx χ a then 0 else 1) (xv χ a)) =
      ((-1 : ℝ) ^ (if s ≤ levIdx χ a then (0 : ℤ) else 1)) • xv χ a := by
  have h := U_fix cs χ hM hC ha s
  have key : ∀ x y, F16.CoxeterSystem.geometricRepresentation cs (U cs χ C s) x = y → F16.CoxeterSystem.geometricRepresentation cs (U cs χ C s)⁻¹ y = x := fun x y e => by
    rw [← e, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  by_cases hs : s ≤ levIdx χ a
  · rw [ite_eq_left hs] at h
    simp only [ite_eq_left hs]
    rw [shift_zero, key _ _ h]; simp
  · rw [ite_eq_right hs] at h
    simp only [ite_eq_right hs]
    rw [shift_apply, map_smul, zpow_one, zpow_one, key _ _ h]

variable (hM : IsIrreducible M)

include hM in
/-- the transition element for the window that starts at the time 0 -/
theorem trans_zero {a a' : B → B →₀ ℝ} (ha : Lists χ a) (ha' : Lists χ a') : ∃ r : W, ∀ j (g : B → ℝ),
    a' j = ∑ i, g i • F79.winLift χ (levIdx χ (a' j) + 1) (a i) →
    F16.CoxeterSystem.geometricRepresentation cs r (xv χ (a' j)) = ∑ i, (F79.winSign χ (levIdx χ (a' j) + 1) (a i) * g i) • xv χ (a i) := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨r, hr⟩ := ROTCM.u1e B W M cs hM χ ω hω k hk _ _ ha.2 ha'.2
  refine ⟨r, fun j g hg => ?_⟩
  have hmem : a' j ∈ Finset.univ.image a' := Finset.mem_image_of_mem a' (Finset.mem_univ j)
  have hsp := F79.Base.spec cs hM χ (HXT80.mem_aPos_of_isCluster ha'.2 hmem)
  rw [HXT80.sheet_label cs χ ω k (F79.Base.spec cs hM χ) (F79.Base.levEq cs hM χ)
      (F79.Base.mixIff cs hM χ ω hω k hk) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
      (F79.Base.clusterSpans cs hM χ) _ _ ha.2 ha'.2 r hr (a' j) hmem (levIdx χ (a' j)) hsp.1 hsp.2]
  have : Nonempty B := ⟨j⟩
  have hinv : ∀ i, Function.invFun a (a i) = i := Function.leftInverse_invFun ha.1
  have h := HXT77.labelY_window cs χ (F79.Base.spec cs hM χ) (F79.Base.chainFixLow cs hM χ) (F79.Base.chainFixHigh cs hM χ)
    (Finset.univ.image a) ha.2 (a' j) (levIdx χ (a' j)) (fun x => g (Function.invFun a x))
    (by rw [Finset.sum_image ha.1.injOn]; simp only [hinv]; exact hg)
  refine h.trans ?_
  rw [Finset.sum_image ha.1.injOn]
  simp only [hinv]
  rfl

theorem basis_unique (_hM : IsIrreducible M) {a : B → B →₀ ℝ} (ha : Lists χ a) {r r' : W}
    (h : ∀ j, F16.CoxeterSystem.geometricRepresentation cs r (xv χ (a j)) = F16.CoxeterSystem.geometricRepresentation cs r' (xv χ (a j))) : r = r' := by
  have hg := (F76.OneSheet.isCluster_iff cs χ _).mp ha.2
  have hs := F76.OneSheet.span_xv_eq_top cs χ _ hg.1 hg.2
  refine F16.Glue.geometricRepresentation_injective cs (LinearMap.ext_on_range hs fun x => ?_)
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 x.2
  rw [← hj]; exact h j

end

theorem unitProof_FANTRANS : UNIT_FANTRANS := by
  intro B W _ _ M _ _ cs hM χ a a' ha ha' s
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hU1 : ∀ (x : ℤ) (v : B →₀ ℝ), ∃! m : ℤ, x ≤ time χ m v ∧ time χ m v ≤ x + χ.order + 1 := fun x v => by
    have := lift_unique ((χ.order : ℤ) + 2) (levIdx χ v) x hLp
    simpa only [time, show (χ.order : ℤ) + 2 - 1 = χ.order + 1 by ring, ← add_assoc] using this
  have hlevC : ∀ i, levIdx χ (a i) ≤ χ.order + 1 := fun i =>
    (F79.Base.spec cs hM χ (HXT80.mem_aPos_of_isCluster ha.2 (Finset.mem_image_of_mem a (Finset.mem_univ i)))).1
  have hlevD : ∀ i, levIdx χ (a' i) ≤ χ.order + 1 := fun i =>
    (F79.Base.spec cs hM χ (HXT80.mem_aPos_of_isCluster ha'.2 (Finset.mem_image_of_mem a' (Finset.mem_univ i)))).1
  have hD := (FANDET.unitProof_FANDET B W M cs hM χ)
  obtain ⟨G, hG, hGu⟩ := hD.2.1 a a' ha ha'
  have hP := FANDET.pair cs χ hM ha ha' hG
  set K : B → B → ℤ := fun i j => SGAL.Gal.kap (SGINST.gal cs χ hM) (FANDET.lv cs χ) (a i) (a' j) with hK
  have hKv : ∀ i j, K i j = if (levIdx χ (a i) : ℤ) < levIdx χ (a' j) - χ.order then 1 else if (levIdx χ (a i) : ℤ) ≤ levIdx χ (a' j) + 1 then 0 else -1 :=
    fun i j => rfl
  have hKt : ∀ (j : B) (m' : ℤ) i, time χ m' (a' j) - χ.order ≤ time χ (m' + K i j) (a i) ∧ time χ (m' + K i j) (a i) ≤ time χ m' (a' j) + 1 := by
    intro j m' i
    have h : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + K i j * ((χ.order : ℤ) + 2) ∧
        (levIdx χ (a i) : ℤ) + K i j * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
    unfold time
    rw [add_mul]
    constructor <;> linarith [h.1, h.2]
  have hrow : ∀ (j : B) (m' : ℤ) (m : B → ℤ), (∀ i, time χ m' (a' j) - χ.order ≤ time χ (m i) (a i) ∧ time χ (m i) (a i) ≤ time χ m' (a' j) + 1) →
      ∀ i, m i = m' + K i j := by
    intro j m' m hm i
    exact (hU1 (time χ m' (a' j) - χ.order) (a i)).unique ⟨(hm i).1, by linarith [(hm i).2]⟩ ⟨(hKt j m' i).1, by linarith [(hKt j m' i).2]⟩
  have hexp : ∀ (j : B) (m' : ℤ), shift χ m' (a' j) = ∑ i, G i j • shift χ (m' + K i j) (a i) := fun j m' => hP.lift_exp j m'
  have hC0 := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA
  have hcol : ∀ (j : B) (m' : ℤ) (g : B → ℝ), shift χ m' (a' j) = ∑ i, g i • shift χ (m' + K i j) (a i) → g = fun i => G i j := by
    intro j m' g hg
    funext i
    have hs : (0 : B →₀ ℝ) = ∑ i, (g i - G i j) • shift χ (m' + K i j) (a i) := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hg, ← hexp j m', sub_self]
    have := SGAL.Gal.coef_zero hC0 _ (hP.lift_inj j m') (fun i => time χ (m' + K i j) (a i))
      (fun i' => hP.memA.mpr ⟨i', _, rfl, rfl⟩) (time χ m' (a' j) - χ.order) (fun i' => (hKt j m' i').1)
      (fun i' => by have := (hKt j m' i').2; rw [SGINST.gal_h]; linarith) _ hs (time χ m' (a' j) - χ.order) (fun _ _ => map_zero _) i (hKt j m' i).1
    linarith [this]
  refine ⟨fun j => hU1 s (a' j), fun j m' => ⟨fun i => m' + K i j, hKt j m', fun m hm => funext (hrow j m' m hm)⟩, fun j m' m hm => ?_, ?_⟩
  · have hm' : m = fun i => m' + K i j := funext (hrow j m' m hm)
    subst hm'
    exact ⟨fun i => G i j, hexp j m', fun g hg => hcol j m' g hg⟩
  obtain ⟨r0, hr0⟩ := trans_zero cs χ hM ha ha'
  obtain ⟨q, s0, hs0, hsq⟩ : ∃ (q : ℤ) (s0 : ℕ), s0 ≤ χ.order + 1 ∧ s = s0 + q * ((χ.order : ℤ) + 2) := by
    have h1 := Int.emod_nonneg s hLp.ne'
    have h2 := Int.emod_lt_of_pos s hLp
    have h3 := Int.mul_ediv_add_emod s ((χ.order : ℤ) + 2)
    refine ⟨s / ((χ.order : ℤ) + 2), (s % ((χ.order : ℤ) + 2)).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg h1]; linarith
  have hcolm : ∀ (j : B) (m' : ℤ), s ≤ time χ m' (a' j) → time χ m' (a' j) ≤ s + χ.order + 1 → m' = q + (if s0 ≤ levIdx χ (a' j) then 0 else 1) := by
    intro j m' h1 h2
    refine (hU1 s (a' j)).unique ⟨h1, h2⟩ ?_
    have h3 := hlevD j
    unfold time
    rw [hsq]
    split_ifs with h
    · rw [add_zero]; constructor <;> linarith [show (s0 : ℤ) ≤ levIdx χ (a' j) by exact_mod_cast h, show (levIdx χ (a' j) : ℤ) ≤ χ.order + 1 by exact_mod_cast h3, show (0 : ℤ) ≤ (s0 : ℤ) by positivity]
    · rw [add_mul]
      constructor <;> linarith [show (levIdx χ (a' j) : ℤ) + 1 ≤ s0 by omega, show (s0 : ℤ) ≤ χ.order + 1 by exact_mod_cast hs0, show (0 : ℤ) ≤ levIdx χ (a' j) by positivity]
  set C := Finset.univ.image a with hCdef
  set D := Finset.univ.image a' with hDdef
  set R : W := cox χ ^ q * U cs χ C s0 * r0 * (U cs χ D s0)⁻¹ * (cox χ ^ q)⁻¹ with hR
  have hRs : ∀ v, F16.CoxeterSystem.geometricRepresentation cs R (shift χ q v) =
      shift χ q (F16.CoxeterSystem.geometricRepresentation cs (U cs χ C s0) (F16.CoxeterSystem.geometricRepresentation cs r0
        (F16.CoxeterSystem.geometricRepresentation cs (U cs χ D s0)⁻¹ v))) := by
    intro v
    rw [shift_apply, shift_apply, map_smul, hR]
    simp only [map_mul, Module.End.mul_apply]
    congr 5
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have main : ∀ (j : B) (m' : ℤ) (m : B → ℤ) (g : B → ℝ), s ≤ time χ m' (a' j) → time χ m' (a' j) ≤ s + χ.order + 1 →
        (∀ i, time χ m' (a' j) - χ.order ≤ time χ (m i) (a i) ∧ time χ (m i) (a i) ≤ time χ m' (a' j) + 1) →
        shift χ m' (a' j) = ∑ i, g i • shift χ (m i) (a i) →
        F16.CoxeterSystem.geometricRepresentation cs R (shift χ m' (xv χ (a' j))) =
          ∑ i, g i • (if s ≤ time χ (m i) (a i) then shift χ (m i) (xv χ (a i))
            else F16.CoxeterSystem.geometricRepresentation cs (cox χ) (shift χ (m i) (xv χ (a i)))) := by
    intro j m' m g h1 h2 hm hg
    have hm1 := hrow j m' m hm
    obtain rfl : m = fun i => m' + K i j := funext hm1
    have hgG := hcol j m' g hg
    have hg1 : a' j = ∑ i, g i • F79.winLift χ (levIdx χ (a' j) + 1) (a i) := by rw [hgG]; exact hG j
    have hm2 := hcolm j m' h1 h2
    have hDj : a' j ∈ D := Finset.mem_image_of_mem a' (Finset.mem_univ j)
    rw [hm2, shift_add, hRs, U_inv cs χ hM ha'.2 hDj s0, map_smul, hr0 j g hg1, map_smul, map_smul, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_smul, U_fix cs χ hM ha.2 (Finset.mem_image_of_mem a (Finset.mem_univ i)) s0]
    by_cases hg0 : g i = 0
    · rw [hg0]; simp
    have hE := (hD.2.2.1 a a' ha ha' G hG).2.1 i j (by rw [hgG] at hg0; exact hg0)
    have hk : levIdx χ (a i) ≠ levIdx χ (a' j) + 1 := by
      intro h
      have := hE.1
      unfold FANDET.E F79.elapsed at this
      rw [ite_eq_left (by omega), h] at this
      push_cast at this; omega
    have hc : ∀ (e : ℤ) (v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (cox χ) (shift χ e v) = -shift χ (e + 1) v := by
      intro e v
      rw [shift_apply, shift_apply, map_smul, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), ← Module.End.mul_apply, ← map_mul, ← zpow_one_add, add_comm 1 e]
      simp
    have hc0 : ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (cox χ) v = -shift χ 1 v := by
      intro v; have := hc 0 v; rwa [shift_zero, zero_add] at this
    have h3 := hlevC i
    have h4 := hlevD j
    have hK2 : K i j = if levIdx χ (a i) ≤ levIdx χ (a' j) + 1 then 0 else -1 := by
      rw [hKv, ite_eq_right]
      · exact if_congr (by omega) rfl rfl
      · intro hlt
        refine hg0 ?_
        rw [hgG]
        exact hP.G_far (by rw [SGINST.gal_h]; exact hlt)
    simp only [hc, hK2]
    rw [hsq]
    unfold time
    unfold F79.winSign
    by_cases hA : s0 ≤ levIdx χ (a' j) <;> by_cases hB : levIdx χ (a i) ≤ levIdx χ (a' j) + 1 <;> simp only [hA, hB, ite_true, ite_false]
    · by_cases hs : s0 ≤ levIdx χ (a i)
      · rw [ite_eq_left hs, ite_eq_left (by linarith [show (s0 : ℤ) ≤ levIdx χ (a i) by exact_mod_cast hs])]; simp
      · rw [ite_eq_right hs, ite_eq_right (by rw [not_le]; linarith [show (levIdx χ (a i) : ℤ) < s0 by omega]), hc0, map_neg, ← shift_add]; simp
    · rw [ite_eq_left (by omega), ite_eq_right (by rw [not_le, add_mul]; linarith [show (levIdx χ (a i) : ℤ) ≤ χ.order + 1 by omega])]; simp
    · by_cases hs : s0 ≤ levIdx χ (a i)
      · exact absurd hs (by omega)
      · rw [ite_eq_right hs, ite_eq_left (by rw [add_mul, add_mul]; linarith [show (s0 : ℤ) ≤ χ.order + 1 by omega, show (0 : ℤ) ≤ levIdx χ (a i) by positivity]), hc0, map_neg, ← shift_add]; simp
    · by_cases hs : s0 ≤ levIdx χ (a i)
      · rw [ite_eq_left hs, ite_eq_left (by rw [add_mul, add_mul]; linarith [show (s0 : ℤ) ≤ levIdx χ (a i) by exact_mod_cast hs])]; simp
      · rw [ite_eq_right hs, ite_eq_right (by rw [not_le, add_mul, add_mul]; linarith [show (levIdx χ (a i) : ℤ) < s0 by omega]), hc0, map_neg, ← shift_add]; simp
  refine ⟨R, main, fun r' hr' => ?_⟩
  suffices h : r' * (cox χ ^ q * U cs χ D s0) = R * (cox χ ^ q * U cs χ D s0) from mul_right_cancel h
  refine basis_unique cs χ hM ha' fun j => ?_
  obtain ⟨m', ⟨h1, h2⟩, -⟩ := hU1 s (a' j)
  have e := (hr' j m' _ _ h1 h2 (hKt j m') (hexp j m')).trans (main j m' _ _ h1 h2 (hKt j m') (hexp j m')).symm
  have hi := U_inv cs χ hM ha'.2 (Finset.mem_image_of_mem a' (Finset.mem_univ j)) s0
  have hi' := congrArg (F16.CoxeterSystem.geometricRepresentation cs (U cs χ D s0)) hi
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at hi'
  rw [hcolm j m' h1 h2, shift_add, hi', map_smul, map_smul, map_smul, map_smul] at e
  have e2 := smul_right_injective _ (zpow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) e
  simp only [shift_apply, map_smul] at e2
  have e3 := smul_right_injective _ (zpow_ne_zero q (by norm_num : (-1 : ℝ) ≠ 0)) e2
  simpa only [map_mul, Module.End.mul_apply] using e3

end FANTRANS
