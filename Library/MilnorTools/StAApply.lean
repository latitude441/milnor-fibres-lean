/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetOneSubSmul
public import Library.MilnorTools.BasisUnique

@[expose] public section

/-!
# The change of the lifted vectors when one label of a cluster is exchanged

HAND PROOF. Let `b` and `b'` be ordered clusters that differ only at the place `i₀`, and let `a` be a third cluster. Each label `v` has lifts `(v, k)`, `k ∈ ℤ`, with the period `h + 2` in time. The window matrix `G` of `a` and `b` gives the vector `eB` of a lift of `b` in the free space on the lifts of `a`. By the two window matrices these vectors are again a basis, with bounds on the times that occur (`dat`).
(1) `expand`: take the window matrix of `b` and `b'`. Its columns at the common labels are unit columns, so its determinant is the entry at `(i₀, i₀)`, and the sign of this entry is the product of the orientations of `b` and `b'` (`sgn`, `det_col`). The bounds on the times give the expansion of the lift of `b'(i₀)` as `m` times the lift of `b(i₀)`, with `m < 0`, plus lifts of common labels at times between the two. They also give that the difference of the two times is between 2 and `h`. The same proof with `b` and `b'` exchanged gives the second expansion.
(2) `alt`: write the vector of the new lift in the basis of `b`. By the bounds on the times its coordinates at `i₀` are at two consecutive lifts only (`two`). Do the same with the roles exchanged, and compare the coordinates. One of the two coordinates is 0. So the new vector is a multiple of the old one plus vectors of common labels, or the next lift of the old one is a multiple of the new one plus such vectors.
(3) `rigid`: in the first case the coefficients are those of (1). The determinant gives that the factor `c₀` has the sign of `m`. A linear map `Y` to the root space sends the vectors of the clusters in one window of times to the lifted vectors, moved by an element `r` for `b` and `r'` for `b'`. Then `g = r⁻¹ r'` fixes the vectors of the common labels, and it multiplies the remaining vector by `c₀/m > 0` modulo these. `g` has finite order, so `c₀ = m` and `g` fixes this vector too. So the difference `w` of the two sides has `Y w = 0`; the map `X` that forgets the window also has `X w = 0`. These two equations and the bounds on the times give `w = 0`, because the lifts of a cluster in one window are independent (`indep`).
(4) `unitProof_FANFLIP` puts (1), (2) and (3) together.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FANFLIP

open F1 F16 F74 FANCHAR

open HXT41 (levIdx)

def UNIT_FANFLIP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ (b b' : B → B →₀ ℝ) (i0 : B), FANCHAR.Lists χ b → FANCHAR.Lists χ b' → (∀ e, e ≠ i0 → b e = b' e) → b i0 ≠ b' i0 →
      ∀ p q : ℤ, FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b' i0) q → FANCHAR.time χ (b' i0) q < FANCHAR.time χ (b i0) p + (χ.order + 2) →
        (2 ≤ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ∧ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ≤ χ.order) ∧
        ∃ (m m' : ℝ) (c c' : B → ℝ) (n n' : B → ℤ), m < 0 ∧ m' < 0 ∧ c i0 = 0 ∧ c' i0 = 0 ∧
          (∀ e, c e ≠ 0 → FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b e) (n e) ∧ FANCHAR.time χ (b e) (n e) ≤ FANCHAR.time χ (b' i0) q) ∧
          (∀ e, c' e ≠ 0 → FANCHAR.time χ (b' i0) q ≤ FANCHAR.time χ (b e) (n' e) ∧ FANCHAR.time χ (b e) (n' e) ≤ FANCHAR.time χ (b i0) (p + 1)) ∧
          lft χ q (b' i0) = m • lft χ p (b i0) + ∑ e, c e • lft χ (n e) (b e) ∧
          lft χ (p + 1) (b i0) = m' • lft χ q (b' i0) + ∑ e, c' e • lft χ (n' e) (b e) ∧
          ∀ (a : B → B →₀ ℝ) (G G' : Matrix B B ℝ), FANCHAR.Lists χ a → FANCHAR.IsWindow χ a b G → FANCHAR.IsWindow χ a b' G' →
            (eB χ a b' G' (i0, q) = m • eB χ a b G (i0, p) + ∑ e, c e • eB χ a b G (e, n e)) ∨
            (eB χ a b G (i0, p + 1) = m' • eB χ a b' G' (i0, q) + ∑ e, c' e • eB χ a b G (e, n' e))

end FANFLIP

namespace FANFLIP

open F1 F16 F74 FANCHAR Module

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the basis of all lifts -/
noncomputable def stA (B : Type) : Basis (B × ℤ) ℝ (HH B) := (Finsupp.basisSingleOne : Basis (B × ℤ) ℝ ((B × ℤ) →₀ ℝ))

theorem stA_apply (p : B × ℤ) : stA B p = eA p := congrFun (Finsupp.coe_basisSingleOne (R := ℝ) (ι := B × ℤ)) p

include hM in
theorem dat {a a' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (ha' : FANCHAR.Lists χ a') {G : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ a a' G) :
    ∃ bB : Basis (B × ℤ) ℝ (HH B), (∀ p, bB p = eB χ a a' G p) ∧
      Dat (stA B) bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
  obtain ⟨G0, hP, hw, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl := hu G hG
  obtain ⟨K, σ, hKt, hKx, hKG⟩ := fwd cs χ hM ha ha' hP hG
  have hGK := laurent_swap G K (fun i j => num χ (a i) (a' j)) σ hKG
  let κ : B → B → ℤ := fun i j => num χ (a i) (a' j)
  let e : HH B ≃ₗ[ℝ] HH B := (LinearEquiv.ofLinearMap (sub G κ) (sub (fun b i => K i b) (fun b i => σ i b))
    (sub_sub (fun b i => K i b) (fun j i => G i j) (fun b i => σ i b) (fun j i => κ i j) (fun i' i n => by
      rw [← hGK i' i n]))
    (sub_sub G K κ σ hKG) : ((B × ℤ) →₀ ℝ) ≃ₗ[ℝ] ((B × ℤ) →₀ ℝ))
  let bA : Basis (B × ℤ) ℝ (HH B) := stA B
  let bB : Basis (B × ℤ) ℝ (HH B) := bA.map e
  have hA : ∀ p, bA p = eA p := stA_apply
  have hB : ∀ p, bB p = eB χ a a' G p := fun p => by
    rw [Basis.map_apply, hA]; exact sub_single G κ p.1 p.2
  have hAB : ∀ i m, eA (i, m) = ∑ j, K i j • eB χ a a' G (j, m + σ i j) := fun i m => by
    have h1 : e.symm (eA (i, m)) = ∑ j, K i j • eA (j, m + σ i j) := sub_single (fun b i => K i b) (fun b i => σ i b) i m
    rw [← e.apply_symm_apply (eA (i, m)), h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hA, ← hB]; rfl
  have hd : Dat bA bB (fun i => (levIdx χ (a i) : ℤ)) (fun j => (levIdx χ (a' j) : ℤ)) χ.order (shft B) := by
    refine ⟨fun i m => ?_, fun j m => ?_, fun i => by positivity, fun i => ?_, fun q p hp => ?_, fun q p hp => ?_⟩
    · rw [hA, hA, shft_eA]
    · rw [hB, hB]; unfold eB; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, shft_eA]
      simp only [add_right_comm]
    · have := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; omega
    · obtain ⟨j, m⟩ := q
      rw [hB, eB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hA, Basis.repr_self, Finsupp.single_apply] at hi
      split_ifs at hi with h1
      · subst h1
        have hg : G i j ≠ 0 := fun h => hi (by rw [h]; simp)
        have t1 : (levIdx χ (a' j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ∧ (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) + 1 := hP.time i j
        have t2 : ¬ (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) = 0 := fun h =>
          hg (hP.G_late (by change (levIdx χ (a' j) : ℤ) + 1 - (levIdx χ (a i) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2)) ≤ 1; omega) (Or.inl h))
        have t3 : (levIdx χ (a i) : ℤ) + num χ (a i) (a' j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (a' j) := by omega
        simp only [tm]
        constructor <;> linarith [t1.1]
      · simp at hi
    · obtain ⟨i, m⟩ := q
      rw [hA, hAB, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      rw [map_smul, Finsupp.smul_apply, ← hB, Basis.repr_self, Finsupp.single_apply] at hj
      split_ifs at hj with h1
      · subst h1
        have hk : K i j ≠ 0 := fun h => hj (by rw [h]; simp)
        have := hKt i j hk
        simp only [time] at this
        simp only [tm]
        constructor <;> linarith [this.1, this.2]
      · simp at hj
  exact ⟨bB, hB, hd⟩

theorem mul_ap (g g' : W) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs (g * g') v =
    F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs g' v) := by rw [map_mul]; rfl

/-- the lift map as a linear map -/
noncomputable def lf (χ : Bicolouring cs) (m : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  ((-1 : ℝ) ^ m) • F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false) ^ m)

theorem lft_succ (m : ℤ) (v : B →₀ ℝ) : lft χ (m + 1) v = -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lft χ m v) := by
  unfold lft
  rw [map_smul, ← mul_ap, ← zpow_one_add, add_comm 1 m, zpow_add₀ (by norm_num), zpow_one, mul_neg_one, neg_smul]

theorem lft_sub (m : ℤ) (v : B →₀ ℝ) : lft χ m (xv χ v) - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (lft χ m (xv χ v)) = lft χ m v := by
  conv_rhs => rw [← F47.OptApi.xv_sub' cs χ v]
  unfold lft
  rw [map_smul, map_sub, smul_sub, ← mul_ap, ← mul_ap, ← zpow_one_add, ← zpow_add_one, add_comm]

include hM in
theorem ap {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (i : B) : (0 : ℤ) ≤ levIdx χ (a i) ∧ (levIdx χ (a i) : ℤ) ≤ χ.order + 1 := by
  have := (F79.Base.spec cs hM χ (mem_ap cs χ ha i)).1; omega

theorem num_self (v : B →₀ ℝ) : num χ v v = 0 := by
  unfold num; rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem lft_zero (v : B →₀ ℝ) : lft χ 0 v = v := by
  unfold lft; rw [zpow_zero, zpow_zero, map_one, one_smul]; rfl

include hM in
/-- the lifts of a cluster in one window are independent -/
theorem indep {a : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (N : B → ℤ) (s : ℤ) (h0 : ∀ i, s ≤ FANCHAR.time χ (a i) (N i))
    (h1 : ∀ i, FANCHAR.time χ (a i) (N i) ≤ s + χ.order + 1) (g : B → ℝ) (hg : ∑ i, g i • lft χ (N i) (a i) = 0) : ∀ i, g i = 0 := by
  obtain ⟨G, hP, -⟩ := pr cs χ hM ha ha
  have hC := SGAL.Gal.clu_CL (SGINST.deck cs χ hM) hP.hA
  have hinj : Function.Injective fun i => (SGINST.deck cs χ hM).f (N i) (a i) := by
    intro i i' h
    by_contra hne
    have m1 : (SGINST.deck cs χ hM).f (N i) (a i) ∈ SGAL.CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)) (FANCHAR.time χ (a i) (N i)) := hP.memA.mpr ⟨i, N i, rfl, rfl⟩
    have m2 : (SGINST.deck cs χ hM).f (N i') (a i') ∈ SGAL.CL (SGINST.deck cs χ hM) (Finset.univ.image a) (fun v => (levIdx χ v : ℤ)) (FANCHAR.time χ (a i') (N i')) := hP.memA.mpr ⟨i', N i', rfl, rfl⟩
    simp only at h
    rw [← h] at m2
    have hL := (SGINST.gal cs χ hM).wt_self (hC.sub _ m1)
    have k1 := h0 i; have k2 := h1 i; have k3 := h0 i'; have k4 := h1 i'
    rcases lt_trichotomy (FANCHAR.time χ (a i) (N i)) (FANCHAR.time χ (a i') (N i')) with hlt | heq | hlt
    · have := hC.van _ _ _ _ m1 m2 hlt (by rw [SGINST.gal_h]; linarith)
      rw [hL] at this; exact one_ne_zero this
    · have hNN : N i = N i' := by
        have b1 := ap cs χ hM ha i; have b2 := ap cs χ hM ha i'
        unfold FANCHAR.time at heq
        have hLp : (0 : ℤ) < χ.order + 2 := by positivity
        by_contra hn
        rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith
      rw [hNN] at h
      exact hne (ha.1 ((SGINST.deck cs χ hM).inj _ h))
    · have := hC.van _ _ _ _ m2 m1 hlt (by rw [SGINST.gal_h]; linarith)
      rw [hL] at this; exact one_ne_zero this
  intro i
  exact SGAL.Gal.coef_zero hC _ hinj (fun i => FANCHAR.time χ (a i) (N i)) (fun i' => hP.memA.mpr ⟨i', N i', rfl, rfl⟩) s h0
    (fun i' => by have := h1 i'; rw [SGINST.gal_h]; linarith) g hg.symm s (fun _ _ => map_zero _) i (h0 i)

include hM in
theorem sgn {a a' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (ha' : FANCHAR.Lists χ a') {G : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ a a' G) :
    G.det ≠ 0 ∧ SignType.sign G.det = FANDET.ori a * FANDET.ori a' := by
  obtain ⟨G1, hG1, -⟩ := (FANDET.unitProof_FANDET B W M cs hM χ).2.1 a a' ha ha'
  have hP := FANDET.pair cs χ hM ha ha' hG1
  have hw : FANCHAR.IsWindow χ a a' G1 := fun j => hP.exp' j
  obtain ⟨G0, -, -, -, hu⟩ := pr cs χ hM ha ha'
  obtain rfl : G = G1 := (hu G hG).trans (hu G1 hw).symm
  have := (FANDET.unitProof_FANDET B W M cs hM χ).2.2.1 a a' ha ha' G hG1
  exact ⟨this.1, this.2.2.2.1⟩

theorem det_col (N : Matrix B B ℝ) (i0 : B) (h : ∀ e, e ≠ i0 → ∀ i, N i e = if i = e then 1 else 0) : N.det = N i0 i0 := by
  have : N = (1 : Matrix B B ℝ).updateCol i0 (fun i => N i i0) := by
    ext i j
    by_cases hj : j = i0
    · subst hj; rw [Matrix.updateCol_self]
    · rw [Matrix.updateCol_ne hj, h j hj, Matrix.one_apply]
  conv_lhs => rw [this]
  rw [← Matrix.cramer_apply, Matrix.cramer_one]; rfl

theorem per_eq {l l' m m' L : ℤ} (h0 : l = l') (h1 : (m - m') * L < L) (h2 : -L < (m - m') * L) (hL : 0 < L) : m = m' := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h' | h' <;> nlinarith

include hM in
/-- the expansion of the new label in the lifts of the old cluster -/
theorem expand {b b' : B → B →₀ ℝ} (hb : FANCHAR.Lists χ b) (hb' : FANCHAR.Lists χ b') {i0 : B} (hE : ∀ e, e ≠ i0 → b e = b' e) (hx : b i0 ≠ b' i0)
    {p q : ℤ} (h1 : FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b' i0) q) (h2 : FANCHAR.time χ (b' i0) q < FANCHAR.time χ (b i0) p + (χ.order + 2)) :
    (2 ≤ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ∧ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ≤ χ.order) ∧
    ∃ (m : ℝ) (c : B → ℝ) (n : B → ℤ), m < 0 ∧ SignType.sign m = FANDET.ori b * FANDET.ori b' ∧ c i0 = 0 ∧
      (∀ e, c e ≠ 0 → FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b e) (n e) ∧ FANCHAR.time χ (b e) (n e) ≤ FANCHAR.time χ (b' i0) q) ∧
      lft χ q (b' i0) = m • lft χ p (b i0) + ∑ e, c e • lft χ (n e) (b e) := by
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  obtain ⟨Γ, hP, hΓ, -, -⟩ := pr cs χ hM hb hb'
  have hcol : ∀ e, e ≠ i0 → ∀ i, Γ i e = if i = e then 1 else 0 := fun e he i => hP.G_unit (hE e he).symm i
  have hdet := det_col Γ i0 hcol
  obtain ⟨hs1, hs2⟩ := sgn cs χ hM hb hb' hΓ
  rw [hdet] at hs1 hs2
  obtain ⟨bB, hbB, hd⟩ := dat cs χ hM hb hb' hΓ
  let n : B → ℤ := fun e => q + num χ (b e) (b' i0)
  have hbe : ∀ e, e ≠ i0 → ∀ k, eA (e, k) = bB (e, k) := by
    intro e he k
    rw [hbB]; unfold eB
    rw [Finset.sum_eq_single e]
    · dsimp only; rw [hcol e he, ite_eq_left rfl, one_smul, ← hE e he, num_self, add_zero]
    · intro i _ hi; dsimp only; rw [hcol e he, ite_eq_right hi, zero_smul]
    · intro h; exact absurd (Finset.mem_univ e) h
  have hx0 : bB (i0, q) = Γ i0 i0 • eA (i0, n i0) + ∑ e ∈ Finset.univ.erase i0, Γ e i0 • bB (e, n e) := by
    rw [Finset.sum_congr rfl fun e he => by rw [← hbe e (Finset.ne_of_mem_erase he)], hbB]
    unfold eB
    exact (Finset.add_sum_erase _ (fun i => Γ i i0 • eA (i, q + num χ (b i) (b' i0))) (Finset.mem_univ i0)).symm
  have hreA : ∀ e, (stA B).repr (bB (i0, q)) (e, n e) = Γ e i0 := by
    intro e
    rw [hbB]; unfold eB
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single e]
    · rw [map_smul, Finsupp.smul_apply, ← stA_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro i _ hi
      rw [map_smul, Finsupp.smul_apply, ← stA_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hi (Prod.mk.inj h).1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ e) h
  have hup : ∀ e, Γ e i0 ≠ 0 → FANCHAR.time χ (b e) (n e) ≤ FANCHAR.time χ (b' i0) q ∧ FANCHAR.time χ (b' i0) q - χ.order ≤ FANCHAR.time χ (b e) (n e) :=
    fun e he => hd.BA (i0, q) (e, n e) (by rw [hreA]; exact he)
  have hre0 : ∀ j k, Γ i0 i0 * bB.repr (eA (i0, n i0)) (j, k) = (if (i0, q) = (j, k) then 1 else 0) - ∑ e ∈ Finset.univ.erase i0, Γ e i0 * (if (e, n e) = (j, k) then 1 else 0) := by
    intro j k
    have := congrArg (fun w => bB.repr w (j, k)) hx0
    simp only [map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at this
    linarith
  have hlow0 : FANCHAR.time χ (b i0) (n i0) ≤ FANCHAR.time χ (b' i0) q := by
    have h := hre0 i0 q
    rw [ite_eq_left rfl, Finset.sum_eq_zero, sub_zero] at h
    · have := hd.AB (i0, n i0) (i0, q) (by rw [stA_apply]; intro h'; rw [h', mul_zero] at h; exact zero_ne_one h)
      exact this.1
    · intro e he
      rw [ite_eq_right (fun h' => (Finset.ne_of_mem_erase he) (Prod.mk.inj h').1), mul_zero]
  have hlow : ∀ e, e ≠ i0 → Γ e i0 ≠ 0 → FANCHAR.time χ (b i0) (n i0) ≤ FANCHAR.time χ (b e) (n e) := by
    intro e he hne
    have h := hre0 e (n e)
    rw [ite_eq_right (fun h' => he (Prod.mk.inj h').1.symm), Finset.sum_eq_single e, ite_eq_left rfl, mul_one, zero_sub] at h
    · have := (hd.AB (i0, n i0) (e, n e) (by rw [stA_apply]; intro h'; rw [h', mul_zero] at h; exact hne (by linarith))).1
      simp only [tm] at this
      rw [← hE e he] at this
      exact this
    · intro e' he' hne'
      rw [ite_eq_right (fun h' => hne' (Prod.mk.inj h').1), mul_zero]
    · intro h'; exact absurd (Finset.mem_erase.2 ⟨he, Finset.mem_univ e⟩) h'
  have hn0 : n i0 = p := by
    have k1 := hup i0 hs1
    refine per_eq (l := 0) (L := (χ.order : ℤ) + 2) rfl ?_ ?_ hLp
    · unfold FANCHAR.time at *; rw [sub_mul]; linarith [k1.1]
    · unfold FANCHAR.time at *; rw [sub_mul]; linarith [k1.2]
  rw [hn0] at hlow hlow0
  have hup0 := hup i0 hs1
  rw [hn0] at hup0
  have hexp : lft χ q (b' i0) = Γ i0 i0 • lft χ p (b i0) + ∑ e ∈ Finset.univ.erase i0, Γ e i0 • lft χ (n e) (b e) := by
    have := hP.lift_exp i0 q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at this
    rw [← hn0]; exact this
  let T := SGINST.deck cs χ hM
  let Gl := SGINST.gal cs χ hM
  have hC := SGAL.Gal.clu_CL T hP.hA
  have hD := SGAL.Gal.clu_CL T hP.hB
  have mx : lft χ p (b i0) ∈ SGAL.CL T (Finset.univ.image b) (fun v => (levIdx χ v : ℤ)) (FANCHAR.time χ (b i0) p) := hP.memA.mpr ⟨i0, p, rfl, rfl⟩
  have mx' : lft χ q (b' i0) ∈ SGAL.CL T (Finset.univ.image b') (fun v => (levIdx χ v : ℤ)) (FANCHAR.time χ (b' i0) q) := hP.memB.mpr ⟨i0, q, rfl, rfl⟩
  have me : ∀ e, lft χ (n e) (b e) ∈ SGAL.CL T (Finset.univ.image b) (fun v => (levIdx χ v : ℤ)) (FANCHAR.time χ (b e) (n e)) := fun e => hP.memA.mpr ⟨e, n e, rfl, rfl⟩
  have hψ : Gl.B (Gl.c (Gl.X (lft χ p (b i0)))) (lft χ q (b' i0)) = -Γ i0 i0 := by
    rw [hexp, map_add, map_smul, map_sum, Finset.sum_eq_zero, add_zero, Gl.euler', Gl.wt_self (hC.sub _ mx), smul_eq_mul]; · ring
    intro e he
    have hei := Finset.ne_of_mem_erase he
    by_cases h0 : Γ e i0 = 0
    · rw [h0, zero_smul, map_zero]
    · rw [map_smul]
      have l1 := hlow e hei h0
      have l2 := (hup e h0).1
      rcases eq_or_lt_of_le l1 with heq | hlt
      · have hne : lft χ (n e) (b e) ≠ lft χ p (b i0) := by
          intro h
          have hNN : n e = p := by
            have b1 := ap cs χ hM hb e; have b2 := ap cs χ hM hb i0
            refine per_eq (l := 0) (L := (χ.order : ℤ) + 2) rfl ?_ ?_ hLp <;> (unfold FANCHAR.time at heq; rw [sub_mul]; linarith)
          rw [hNN] at h
          exact hei (hb.1 (T.inj _ h))
        rw [Gl.euler', Gl.wt_orth (heq ▸ hC.sub _ (me e)) (hC.sub _ mx) hne, neg_zero, smul_zero]
      · have hv := hC.van _ _ _ _ (me e) (hC.deck _ _ mx) (by rw [SGINST.gal_h]; linarith) (by rw [SGINST.gal_h]; linarith)
        rw [Gl.X_deck, neg_eq_zero] at hv
        rw [hv, smul_zero]
  have hcx : Gl.c (lft χ p (b i0)) ∈ Gl.Fr (FANCHAR.time χ (b i0) p + 2) := Gl.c_mem.mpr ⟨_, hC.sub _ mx, rfl⟩
  have hge2 : 2 ≤ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p := by
    by_contra hlt
    apply hs1
    obtain h | h : FANCHAR.time χ (b' i0) q = FANCHAR.time χ (b i0) p ∨ FANCHAR.time χ (b' i0) q + 1 = FANCHAR.time χ (b i0) p + 2 := by omega
    · have hne : lft χ q (b' i0) ≠ lft χ p (b i0) := by
        intro h'
        have hNN : q = p := by
          have b1 := ap cs χ hM hb' i0; have b2 := ap cs χ hM hb i0
          refine per_eq (l := 0) (L := (χ.order : ℤ) + 2) rfl ?_ ?_ hLp <;> (unfold FANCHAR.time at h; rw [sub_mul]; linarith)
        rw [hNN] at h'
        exact hx (T.inj _ h').symm
      rw [Gl.euler', Gl.wt_orth (hD.sub _ mx') (h ▸ hC.sub _ mx) hne, neg_zero] at hψ
      linarith
    · rw [← Gl.cX, Gl.wt_adj (h ▸ hcx) (hD.sub _ mx')] at hψ
      linarith
  have hneg : Γ i0 i0 < 0 := by
    have := Gl.wt_pos hcx (by linarith) (by rw [SGINST.gal_h]; linarith [hup0.2, SGINST.two_le_order cs χ hM]) (hD.sub _ mx')
    rw [Gl.cX, hψ] at this
    exact lt_of_le_of_ne (by linarith) hs1
  refine ⟨⟨hge2, by linarith [hup0.2]⟩, Γ i0 i0, fun e => if e = i0 then 0 else Γ e i0, n, hneg, hs2, ite_eq_left rfl, fun e he => ?_, ?_⟩
  · by_cases hei : e = i0
    · exact absurd (ite_eq_left hei) he
    · beta_reduce at he; rw [ite_eq_right hei] at he
      exact ⟨hlow e hei he, (hup e he).1⟩
  · rw [hexp, ← Finset.add_sum_erase Finset.univ (fun e => (if e = i0 then (0 : ℝ) else Γ e i0) • lft χ (n e) (b e)) (Finset.mem_univ i0)]
    beta_reduce
    rw [ite_eq_left rfl, zero_smul, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun e he => by rw [ite_eq_right (Finset.ne_of_mem_erase he)]

theorem eB_congr {a b b' : B → B →₀ ℝ} {G G' : Matrix B B ℝ} {e : B} (h : b e = b' e) (hG : ∀ i, G i e = G' i e) (k : ℤ) : eB χ a b G (e, k) = eB χ a b' G' (e, k) := by
  unfold eB
  exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [hG, h]

include hM in
theorem col_eq {a b b' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb' : FANCHAR.Lists χ b') {G G' : Matrix B B ℝ} (hG : FANCHAR.IsWindow χ a b G) (hG' : FANCHAR.IsWindow χ a b' G')
    {i0 : B} (hE : ∀ e, e ≠ i0 → b e = b' e) : G' = G.updateCol i0 fun i => G' i i0 := by
  obtain ⟨G0, -, -, -, hu⟩ := pr cs χ hM ha hb'
  refine (hu G' hG').trans (hu _ fun j => ?_).symm
  by_cases hj : j = i0
  · subst hj
    simp only [Matrix.updateCol_self]; exact hG' j
  · simp only [Matrix.updateCol_ne hj]; rw [← hE j hj]; exact hG j

/-- the span of the vectors of the lifts of the common labels -/
noncomputable def ES (χ : Bicolouring cs) (a b : B → B →₀ ℝ) (G : Matrix B B ℝ) (i0 : B) : Submodule ℝ (HH B) :=
  Submodule.span ℝ {w | ∃ (e : B) (k : ℤ), e ≠ i0 ∧ w = eB χ a b G (e, k)}

theorem gsmul (g : W) (r : ℝ) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs g (r • v) = r • F16.CoxeterSystem.geometricRepresentation cs g v := map_smul _ _ _

include hM in
/-- if the vector of the new lift is a multiple of the vector of the old lift plus vectors of the common labels, then the expansion of the roots lifts -/
theorem rigid {a b b' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) (hb' : FANCHAR.Lists χ b') {G G' : Matrix B B ℝ}
    (hG : FANCHAR.IsWindow χ a b G) (hG' : FANCHAR.IsWindow χ a b' G') {i0 : B} (hE : ∀ e, e ≠ i0 → b e = b' e) {p q : ℤ}
    (h1 : FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b' i0) q) (h2 : FANCHAR.time χ (b' i0) q ≤ FANCHAR.time χ (b i0) p + χ.order)
    {m : ℝ} {c : B → ℝ} {n : B → ℤ} (hm : SignType.sign m = FANDET.ori b * FANDET.ori b') (hm0 : m ≠ 0) (hc0 : c i0 = 0)
    (hct : ∀ e, c e ≠ 0 → FANCHAR.time χ (b i0) p ≤ FANCHAR.time χ (b e) (n e) ∧ FANCHAR.time χ (b e) (n e) ≤ FANCHAR.time χ (b' i0) q)
    (hexp : lft χ q (b' i0) = m • lft χ p (b i0) + ∑ e, c e • lft χ (n e) (b e))
    {c0 : ℝ} {z : HH B} (hz : z ∈ ES cs χ a b G i0) (hc : c0 ≠ 0) (heq : eB χ a b' G' (i0, q) = c0 • eB χ a b G (i0, p) + z) :
    eB χ a b' G' (i0, q) = m • eB χ a b G (i0, p) + ∑ e, c e • eB χ a b G (e, n e) := by
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hcolG := col_eq cs χ hM ha hb' hG hG' hE
  have hcolE : ∀ e, e ≠ i0 → ∀ i, G i e = G' i e := fun e he i => by rw [hcolG, Matrix.updateCol_ne he]
  obtain ⟨bB, hbB, hd⟩ := dat cs χ hM ha hb hG
  obtain ⟨bB', hbB', hd'⟩ := dat cs χ hM ha hb' hG'
  have hsc : SignType.sign c0 = SignType.sign m := by
    let S : HH B →ₗ[ℝ] (B → ℝ) := (stA B).constr ℝ fun p => Pi.single p.1 1
    have hSA : ∀ p, S (eA p) = Pi.single p.1 1 := fun p => by rw [← stA_apply]; exact (stA B).constr_basis ℝ _ p
    have hSB : ∀ (d : B → B →₀ ℝ) (N : Matrix B B ℝ) j k, S (eB χ a d N (j, k)) = fun i => N i j := by
      intro d N j k
      unfold eB; rw [map_sum]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [map_smul, hSA, Pi.smul_apply]; simp
      · intro i' _ hi; rw [map_smul, hSA, Pi.smul_apply]; simp [Pi.single_apply, Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ i) h
    let φ : HH B →ₗ[ℝ] ℝ := LinearMap.proj i0 ∘ₗ Matrix.cramer G ∘ₗ S
    have hφ : ∀ w, φ w = (G.updateCol i0 (S w)).det := fun w => Matrix.cramer_apply _ _ _
    have hφz : φ z = 0 := by
      have : ES cs χ a b G i0 ≤ LinearMap.ker φ := by
        refine Submodule.span_le.2 ?_
        rintro w ⟨e, k, he, rfl⟩
        change φ _ = 0
        rw [hφ, hSB]
        exact Matrix.det_zero_of_column_eq he.symm fun i => by rw [Matrix.updateCol_self, Matrix.updateCol_ne he]
      exact this hz
    have h3 := congrArg φ heq
    rw [map_add, map_smul, hφz, add_zero, hφ, hφ, hSB, hSB, ← hcolG, Matrix.updateCol_eq_self, smul_eq_mul] at h3
    have s1 := sgn cs χ hM ha hb hG
    have s2 := sgn cs χ hM ha hb' hG'
    have o1 : FANDET.ori a * FANDET.ori a = 1 := by
      have : FANDET.ori a ≠ 0 := fun h => by have := s1.2; rw [h, zero_mul, sign_eq_zero_iff] at this; exact s1.1 this
      revert this; generalize FANDET.ori a = x; revert x; decide
    have o2 : FANDET.ori b * FANDET.ori b = 1 := by
      have : FANDET.ori b ≠ 0 := fun h => by have := s1.2; rw [h, mul_zero, sign_eq_zero_iff] at this; exact s1.1 this
      revert this; generalize FANDET.ori b = x; revert x; decide
    have h4 := s2.2
    rw [h3, sign_mul, s1.2] at h4
    rw [hm]
    have h5 := congrArg (fun x => x * (FANDET.ori a * FANDET.ori b)) h4
    beta_reduce at h5
    rw [show SignType.sign c0 * (FANDET.ori a * FANDET.ori b) * (FANDET.ori a * FANDET.ori b) = SignType.sign c0 * ((FANDET.ori a * FANDET.ori a) * (FANDET.ori b * FANDET.ori b)) by
        simp only [mul_assoc, mul_left_comm, mul_comm], o1, o2, mul_one, mul_one,
      show FANDET.ori a * FANDET.ori b' * (FANDET.ori a * FANDET.ori b) = (FANDET.ori a * FANDET.ori a) * (FANDET.ori b * FANDET.ori b') by
        simp only [mul_assoc, mul_left_comm, mul_comm], o1, one_mul] at h5
    exact h5
  set s : ℤ := FANCHAR.time χ (b i0) p with hs
  have hU1 : ∀ v : B →₀ ℝ, ∃! m : ℤ, s ≤ FANCHAR.time χ v m ∧ FANCHAR.time χ v m ≤ s + χ.order + 1 := fun v => by
    have := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ v) s hLp
    simpa only [FANCHAR.time, show (χ.order : ℤ) + 2 - 1 = χ.order + 1 by ring, ← add_assoc] using this
  choose N hN hNu using fun v => (hU1 v)
  have hNu' : ∀ v k, s ≤ FANCHAR.time χ v k → FANCHAR.time χ v k ≤ s + χ.order + 1 → k = N v := fun v k h1 h2 => hNu v k ⟨h1, h2⟩
  let Y : HH B →ₗ[ℝ] (B →₀ ℝ) := (stA B).constr ℝ fun x => ((-1 : ℝ) ^ (x.2 - N (a x.1))) • lft χ (N (a x.1)) (xv χ (a x.1))
  let X : HH B →ₗ[ℝ] (B →₀ ℝ) := (stA B).constr ℝ fun x => lft χ x.2 (xv χ (a x.1))
  have hYA : ∀ i k, Y (eA (i, k)) = ((-1 : ℝ) ^ (k - N (a i))) • lft χ (N (a i)) (xv χ (a i)) := fun i k => by rw [← stA_apply]; exact (stA B).constr_basis ℝ _ (i, k)
  have hXA : ∀ i k, X (eA (i, k)) = lft χ k (xv χ (a i)) := fun i k => by rw [← stA_apply]; exact (stA B).constr_basis ℝ _ (i, k)
  have hYr : ∀ (d : B → B →₀ ℝ) (Q : Matrix B B ℝ), FANCHAR.Lists χ d → FANCHAR.IsWindow χ a d Q → ∃ r : W, ∀ j,
      Y (eB χ a d Q (j, N (d j))) = F16.CoxeterSystem.geometricRepresentation cs r (lft χ (N (d j)) (xv χ (d j))) := by
    intro d Q hdl hQ
    obtain ⟨-, -, -, r, hr, -⟩ := FANTRANS.unitProof_FANTRANS B W M cs hM χ a d ha hdl s
    obtain ⟨bQ, hbQ, hdQ⟩ := dat cs χ hM ha hdl hQ
    obtain ⟨Q0, hPQ, -, -, huQ⟩ := pr cs χ hM ha hdl
    obtain rfl := huQ Q hQ
    refine ⟨r, fun j => ?_⟩
    have ht : ∀ i, FANTRANS.time χ (N (d j)) (d j) - χ.order ≤ FANTRANS.time χ (N (d j) + num χ (a i) (d j)) (a i) ∧
        FANTRANS.time χ (N (d j) + num χ (a i) (d j)) (a i) ≤ FANTRANS.time χ (N (d j)) (d j) + 1 := by
      intro i
      have h : (levIdx χ (d j) : ℤ) - χ.order ≤ levIdx χ (a i) + num χ (a i) (d j) * ((χ.order : ℤ) + 2) ∧
        (levIdx χ (a i) : ℤ) + num χ (a i) (d j) * ((χ.order : ℤ) + 2) ≤ levIdx χ (d j) + 1 := hPQ.time i j
      unfold FANTRANS.time
      rw [add_mul]
      constructor <;> linarith [h.1, h.2]
    have := hr j (N (d j)) (fun i => N (d j) + num χ (a i) (d j)) (fun i => Q i j) (hN (d j)).1 (hN (d j)).2 ht (hPQ.lift_exp j (N (d j)))
    refine Eq.trans ?_ this.symm
    unfold eB; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hYA]
    by_cases h0 : Q i j = 0
    · rw [h0, zero_smul, zero_smul]
    have hsup := hdQ.BA (j, N (d j)) (i, N (d j) + num χ (a i) (d j)) (by
      rw [hbQ]; unfold eB
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · rw [map_smul, Finsupp.smul_apply, ← stA_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one]; exact h0
      · intro i' _ hi
        rw [map_smul, Finsupp.smul_apply, ← stA_apply, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => hi (Prod.mk.inj h).1), smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h)
    obtain ⟨hw1, hw2⟩ := hN (d j)
    congr 1
    set k := N (d j) + num χ (a i) (d j)
    have k1 : FANCHAR.time χ (a i) k ≤ FANCHAR.time χ (d j) (N (d j)) := hsup.1
    have k2 : FANCHAR.time χ (d j) (N (d j)) - χ.order ≤ FANCHAR.time χ (a i) k := hsup.2
    by_cases hsk : s ≤ FANTRANS.time χ k (a i)
    · rw [ite_eq_left hsk, ← hNu' (a i) k hsk (by linarith), sub_self, zpow_zero, one_smul]; rfl
    · rw [ite_eq_right hsk]
      have hsk' : FANCHAR.time χ (a i) k < s := not_le.1 hsk
      have ht1 : FANCHAR.time χ (a i) (k + 1) = FANCHAR.time χ (a i) k + (χ.order + 2) := by unfold FANCHAR.time; ring
      have hk1 := hNu' (a i) (k + 1) (by rw [ht1]; linarith) (by rw [ht1]; linarith)
      rw [← hk1, show k - (k + 1) = -1 by ring, lft_succ cs χ, zpow_neg_one, inv_neg, inv_one, smul_neg, neg_one_smul, neg_neg]; rfl
  obtain ⟨r, hr⟩ := hYr b G hb hG
  obtain ⟨r', hr'⟩ := hYr b' G' hb' hG'
  have hYk : ∀ (d : B → B →₀ ℝ) (Q : Matrix B B ℝ) j k k', Y (eB χ a d Q (j, k)) = ((-1 : ℝ) ^ (k - k')) • Y (eB χ a d Q (j, k')) := by
    intro d Q j k k'
    unfold eB; rw [map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    have e : (-1 : ℝ) ^ (k + num χ (a i) (d j) - N (a i)) = (-1 : ℝ) ^ (k - k') * (-1 : ℝ) ^ (k' + num χ (a i) (d j) - N (a i)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [map_smul, map_smul, hYA, hYA, e]
    simp only [smul_smul]
    congr 1; ring
  have hγ : Function.Injective fun v : B →₀ ℝ => v - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v :=
    (F16.one_sub_cox_bijective cs χ).1.1
  have hsubsum : ∀ (f : B → ℝ) (u : B → B →₀ ℝ), (∑ e, f e • u e) - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (∑ e, f e • u e) =
      ∑ e, f e • (u e - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (u e)) := by
    intro f u
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_sub]
  have hexpw : lft χ q (xv χ (b' i0)) = m • lft χ p (xv χ (b i0)) + ∑ e, c e • lft χ (n e) (xv χ (b e)) := by
    apply hγ
    beta_reduce
    rw [lft_sub, map_add, add_sub_add_comm, hsubsum, gsmul, ← smul_sub, lft_sub, hexp]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [lft_sub]
  have hnN : ∀ e, c e ≠ 0 → n e = N (b e) := fun e he => hNu' _ _ (hct e he).1 (by linarith [(hct e he).2])
  have hpN : p = N (b i0) := hNu' _ _ (by rw [hs]) (by rw [hs]; have : (0 : ℤ) ≤ χ.order := by positivity
                                                       linarith)
  have hqN : q = N (b' i0) := hNu' _ _ h1 (by linarith)
  let L : B → B →₀ ℝ := fun e => lft χ (N (b e)) (xv χ (b e))
  let E : Submodule ℝ (B →₀ ℝ) := Submodule.span ℝ {v | ∃ e, e ≠ i0 ∧ v = L e}
  have hLind : ∀ g : B → ℝ, ∑ e, g e • L e = 0 → ∀ e, g e = 0 := by
    intro g hg
    refine indep cs χ hM hb (fun e => N (b e)) s (fun e => (hN (b e)).1) (fun e => (hN (b e)).2) g ?_
    have := hsubsum g L
    rw [hg, map_zero, sub_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun e _ => by simp only [L]; rw [lft_sub]
  have hEsum : ∀ v ∈ E, ∃ g : B → ℝ, g i0 = 0 ∧ v = ∑ e, g e • L e := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, he, rfl⟩ := hx
      exact ⟨Pi.single e 1, Pi.single_eq_of_ne he.symm _, by
        rw [Finset.sum_eq_single e (fun e' _ h => by rw [Pi.single_eq_of_ne h, zero_smul]) (fun h => absurd (Finset.mem_univ e) h), Pi.single_eq_same, one_smul]⟩
    | zero => exact ⟨0, rfl, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨g, h0, rfl⟩ := hx
      obtain ⟨g', h0', rfl⟩ := hy
      exact ⟨g + g', by rw [Pi.add_apply, h0, h0', add_zero], by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
    | smul t x _ hx =>
      obtain ⟨g, h0, rfl⟩ := hx
      exact ⟨t • g, by rw [Pi.smul_apply, h0, smul_zero], by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]⟩
  let g : W := r⁻¹ * r'
  have hgE : ∀ v ∈ E, F16.CoxeterSystem.geometricRepresentation cs g v = v := by
    intro v hv
    have : E ≤ LinearMap.eqLocus (F16.CoxeterSystem.geometricRepresentation cs g) LinearMap.id := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨e, he, rfl⟩
      change F16.CoxeterSystem.geometricRepresentation cs g (L e) = L e
      have e1 := hr e
      have e2 := hr' e
      rw [← hE e he, ← eB_congr cs χ (hE e he) (hcolE e he), e1] at e2
      simp only [L, g]
      rw [mul_ap, ← e2, ← mul_ap, inv_mul_cancel, map_one]; rfl
    exact this hv
  have hYz : ∃ z' ∈ E, Y z = F16.CoxeterSystem.geometricRepresentation cs r z' := by
    have : ES cs χ a b G i0 ≤ (E.map (F16.CoxeterSystem.geometricRepresentation cs r)).comap Y := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨e, k, he, rfl⟩
      refine ⟨((-1 : ℝ) ^ (k - N (b e))) • L e, E.smul_mem _ (Submodule.subset_span ⟨e, he, rfl⟩), ?_⟩
      rw [hYk b G e k (N (b e)), hr e, map_smul]
    obtain ⟨z', h, h'⟩ := this hz
    exact ⟨z', h, h'.symm⟩
  obtain ⟨z', hz'E, hz'⟩ := hYz
  let z2 : B →₀ ℝ := ∑ e, c e • lft χ (n e) (xv χ (b e))
  have hz2 : z2 ∈ E := by
    refine Submodule.sum_mem _ fun e _ => ?_
    by_cases h : c e = 0
    · rw [h, zero_smul]; exact E.zero_mem
    · rw [hnN e h]; exact E.smul_mem _ (Submodule.subset_span ⟨e, fun h' => h (h' ▸ hc0), rfl⟩)
  have hgx' : F16.CoxeterSystem.geometricRepresentation cs g (lft χ q (xv χ (b' i0))) = c0 • L i0 + z' := by
    have e1 := hr' i0
    rw [← hqN, heq, map_add, map_smul, hz', hpN, hr i0] at e1
    simp only [g]
    rw [mul_ap, ← e1, ← gsmul, ← map_add, ← mul_ap, inv_mul_cancel, map_one]; rfl
  have hgx : ∃ z3 ∈ E, F16.CoxeterSystem.geometricRepresentation cs g (L i0) = (c0 / m) • L i0 + z3 := by
    refine ⟨m⁻¹ • (z' - z2), E.smul_mem _ (E.sub_mem hz'E hz2), ?_⟩
    have e1 := hgx'
    rw [hexpw, map_add, hgE _ hz2, map_smul] at e1
    have e2 : m • F16.CoxeterSystem.geometricRepresentation cs g (L i0) = c0 • L i0 + (z' - z2) := by
      rw [show L i0 = lft χ p (xv χ (b i0)) by simp only [L]; rw [← hpN]] at e1 ⊢
      rw [← add_sub_assoc, ← e1, add_sub_cancel_right]
    calc _ = m⁻¹ • (m • F16.CoxeterSystem.geometricRepresentation cs g (L i0)) := by rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
      _ = _ := by rw [e2, smul_add, smul_smul, inv_mul_eq_div]
  obtain ⟨z3, hz3, hgx⟩ := hgx
  have hκ : 0 < c0 / m := by
    rcases lt_or_gt_of_ne hm0 with h | h
    · rw [sign_neg h, sign_eq_neg_one_iff] at hsc; exact div_pos_of_neg_of_neg hsc h
    · rw [sign_pos h, sign_eq_one_iff] at hsc; exact div_pos hsc h
  have hpow : ∀ k : ℕ, F16.CoxeterSystem.geometricRepresentation cs (g ^ k) (L i0) = (c0 / m) ^ k • L i0 + (∑ j ∈ Finset.range k, (c0 / m) ^ j) • z3 := by
    intro k
    induction k with
    | zero => rw [pow_zero, map_one]; simp
    | succ k ih =>
      rw [pow_succ', mul_ap, ih, map_add, gsmul, gsmul, hgE _ hz3, hgx, Finset.sum_range_succ, pow_succ]
      module
  have hord : 0 < orderOf g := orderOf_pos g
  have hfin := hpow (orderOf g)
  rw [pow_orderOf_eq_one, map_one, Module.End.one_apply] at hfin
  obtain ⟨g3, hg30, hg3⟩ := hEsum z3 hz3
  have hcoe := hLind (fun e => (if e = i0 then (c0 / m) ^ orderOf g - 1 else 0) + (∑ j ∈ Finset.range (orderOf g), (c0 / m) ^ j) * g3 e) (by
    simp only [add_smul, Finset.sum_add_distrib, mul_smul]
    rw [← Finset.smul_sum, ← hg3, Finset.sum_eq_single i0 (fun e _ h => by rw [ite_eq_right h, zero_smul]) (fun h => absurd (Finset.mem_univ i0) h), ite_eq_left rfl, sub_smul, one_smul]
    rw [sub_add_eq_add_sub, ← hfin, sub_self])
  have hκ1 : c0 / m = 1 := by
    have := hcoe i0
    rw [ite_eq_left rfl, hg30, mul_zero, add_zero, sub_eq_zero] at this
    exact (pow_eq_one_iff_of_nonneg hκ.le hord.ne').1 this
  have hz30 : z3 = 0 := by
    rw [hg3]
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases he : e = i0
    · rw [he, hg30, zero_smul]
    · have := hcoe e
      rw [ite_eq_right he, zero_add, hκ1] at this
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      rw [(mul_eq_zero.1 this).resolve_left (by exact_mod_cast hord.ne'), zero_smul]
  rw [hκ1, hz30, add_zero, one_smul] at hgx
  have hfix : F16.CoxeterSystem.geometricRepresentation cs g (lft χ q (xv χ (b' i0))) = lft χ q (xv χ (b' i0)) := by
    rw [hexpw, map_add, hgE _ hz2, gsmul, show lft χ p (xv χ (b i0)) = L i0 by simp only [L]; rw [← hpN], hgx]
  let w : HH B := eB χ a b' G' (i0, q) - (m • eB χ a b G (i0, p) + ∑ e, c e • eB χ a b G (e, n e))
  have hYw : Y w = 0 := by
    have e1 : Y (eB χ a b' G' (i0, q)) = F16.CoxeterSystem.geometricRepresentation cs r (lft χ q (xv χ (b' i0))) := by
      have := hr' i0
      rw [← hqN] at this
      rw [this]
      conv_rhs => rw [← hfix]
      simp only [g]; rw [← mul_ap, mul_inv_cancel_left]
    have e2 : Y (eB χ a b G (i0, p)) = F16.CoxeterSystem.geometricRepresentation cs r (lft χ p (xv χ (b i0))) := by
      have := hr i0; rwa [← hpN] at this
    simp only [w]
    rw [map_sub, map_add, map_smul, map_sum, e1, e2, hexpw, map_add, gsmul, map_sum, sub_eq_zero]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : c e = 0
    · rw [h, zero_smul, zero_smul, map_zero, map_zero]
    · rw [hnN e h, map_smul, map_smul, hr e]
  have hXB : ∀ (d : B → B →₀ ℝ) (Q : Matrix B B ℝ), FANCHAR.Lists χ d → FANCHAR.IsWindow χ a d Q → ∀ j k, X (eB χ a d Q (j, k)) = lft χ k (xv χ (d j)) := by
    intro d Q hdl hQ j k
    obtain ⟨Q0, hPQ, -, -, huQ⟩ := pr cs χ hM ha hdl
    obtain rfl := huQ Q hQ
    apply hγ
    beta_reduce
    unfold eB
    rw [lft_sub, map_sum]
    simp only [map_smul X, hXA]
    rw [hsubsum]
    refine Eq.trans ?_ (hPQ.lift_exp j k).symm
    exact Finset.sum_congr rfl fun i _ => by rw [lft_sub]; rfl
  have hXw : X w = 0 := by
    simp only [w]
    rw [map_sub, map_add, map_smul, map_sum, hXB b' G' hb' hG', hXB b G hb hG, hexpw, sub_eq_zero]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, hXB b G hb hG]
  have hSw : Sup (stA B) (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => s - χ.order ≤ t ∧ t ≤ s + χ.order) w := by
    have g1 : ∀ e k, s ≤ FANCHAR.time χ (b e) k → FANCHAR.time χ (b e) k ≤ s + χ.order →
        Sup (stA B) (tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2)) (fun t => s - χ.order ≤ t ∧ t ≤ s + χ.order) (eB χ a b G (e, k)) := by
      intro e k h1 h2
      rw [← hbB]
      refine (hd.BA (e, k)).mono fun t ht => ?_
      have k1 : t ≤ FANCHAR.time χ (b e) k := ht.1
      have k2 : FANCHAR.time χ (b e) k - χ.order ≤ t := ht.2
      constructor <;> linarith
    refine Sup.sub ?_ (Sup.add (Sup.smul _ (g1 i0 p (by rw [hs]) (by rw [hs]; have : (0 : ℤ) ≤ χ.order := by positivity
                                                                     linarith))) ?_)
    · rw [← hbB']
      refine (hd'.BA (i0, q)).mono fun t ht => ?_
      have k1 : t ≤ FANCHAR.time χ (b' i0) q := ht.1
      have k2 : FANCHAR.time χ (b' i0) q - χ.order ≤ t := ht.2
      constructor <;> linarith
    · refine Finset.sum_induction _ _ (fun _ _ => Sup.add) Sup.zero fun e _ => ?_
      by_cases h : c e = 0
      · rw [h, zero_smul]; exact Sup.zero
      · exact Sup.smul _ (g1 e (n e) (hct e h).1 (by linarith [(hct e h).2]))
  have hw0 : w = 0 := by
    let f0 : B → ℝ := fun i => (stA B).repr w (i, N (a i))
    let f1 : B → ℝ := fun i => (stA B).repr w (i, N (a i) - 1)
    have hts : ∀ i k, FANCHAR.time χ (a i) (N (a i)) - FANCHAR.time χ (a i) k = (N (a i) - k) * ((χ.order : ℤ) + 2) := fun i k => by unfold FANCHAR.time; ring
    have hw2 : w = ∑ i, (f0 i • eA (i, N (a i)) + f1 i • eA (i, N (a i) - 1)) := by
      apply (stA B).repr.injective
      ext ⟨j, k⟩
      rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
      · rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, ← stA_apply, ← stA_apply, Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
        by_cases hk0 : N (a j) = k
        · subst hk0
          rw [ite_eq_left rfl, ite_eq_right (fun h => by have := (Prod.mk.inj h).2; omega)]
          simp [f0]
        · by_cases hk1 : N (a j) - 1 = k
          · subst hk1
            rw [ite_eq_left rfl, ite_eq_right (fun h => by have := (Prod.mk.inj h).2; omega)]
            simp [f1]
          · rw [ite_eq_right (fun h => hk0 (Prod.mk.inj h).2), ite_eq_right (fun h => hk1 (Prod.mk.inj h).2), smul_zero, smul_zero, add_zero]
            by_contra hne
            have k1 : s - χ.order ≤ FANCHAR.time χ (a j) k ∧ FANCHAR.time χ (a j) k ≤ s + χ.order := hSw (j, k) hne
            have k2 := hN (a j)
            have k3 := hts j k
            have k4 : -1 < N (a j) - k := by by_contra h; nlinarith [k1.2, k2.1]
            have k5 : N (a j) - k < 2 := by by_contra h; nlinarith [k1.1, k2.2]
            omega
      · intro i _ hi
        rw [map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, ← stA_apply, ← stA_apply, Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply,
          ite_eq_right (fun h => hi (Prod.mk.inj h).1), ite_eq_right (fun h => hi (Prod.mk.inj h).1), smul_zero, smul_zero, add_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have haind : ∀ g : B → ℝ, ∑ i, g i • lft χ (N (a i)) (xv χ (a i)) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine indep cs χ hM ha (fun i => N (a i)) s (fun i => (hN (a i)).1) (fun i => (hN (a i)).2) g ?_
      have := hsubsum g fun i => lft χ (N (a i)) (xv χ (a i))
      rw [hg, map_zero, sub_zero] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [lft_sub]
    have h01 : ∀ i, f0 i = f1 i := by
      intro i
      have := haind (fun i => f0 i - f1 i) (by
        rw [← hYw, hw2, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, map_smul, map_smul, hYA, hYA, sub_self, zpow_zero, one_smul, show N (a i) - 1 - N (a i) = -1 by ring, zpow_neg_one, inv_neg, inv_one, neg_one_smul, smul_neg, sub_smul, sub_eq_add_neg]) i
      linarith
    have h1z : ∀ i, f1 i = 0 := by
      refine indep cs χ hM ha (fun i => N (a i)) s (fun i => (hN (a i)).1) (fun i => (hN (a i)).2) f1 ?_
      have e1 := congrArg (fun v => -F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) hXw
      beta_reduce at e1
      rw [map_zero, neg_zero, hw2, map_sum, map_sum, ← Finset.sum_neg_distrib] at e1
      rw [← e1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 := lft_succ cs χ (N (a i) - 1) (xv χ (a i))
      rw [sub_add_cancel] at e2
      rw [map_add, map_smul, map_smul, hXA, hXA, map_add, gsmul, gsmul, h01, neg_add, ← smul_neg, ← smul_neg, ← e2, ← smul_add, add_comm, ← sub_eq_add_neg, lft_sub]
    rw [hw2]
    exact Finset.sum_eq_zero fun i _ => by rw [h01, h1z, zero_smul, zero_smul, add_zero]
  exact sub_eq_zero.1 hw0

theorem ES_eq {a b b' : B → B →₀ ℝ} {G G' : Matrix B B ℝ} {i0 : B} (hE : ∀ e, e ≠ i0 → b e = b' e) (hG : ∀ e, e ≠ i0 → ∀ i, G i e = G' i e) :
    ES cs χ a b G i0 = ES cs χ a b' G' i0 := by
  unfold ES
  congr 1
  ext w
  constructor
  · rintro ⟨e, k, he, rfl⟩; exact ⟨e, k, he, eB_congr cs χ (hE e he) (hG e he) k⟩
  · rintro ⟨e, k, he, rfl⟩; exact ⟨e, k, he, (eB_congr cs χ (hE e he) (hG e he) k).symm⟩

/-- a vector whose coordinates at the label `i0` are only at two lifts -/
theorem two {a b : B → B →₀ ℝ} {G : Matrix B B ℝ} {i0 : B} {bB : Basis (B × ℤ) ℝ (HH B)} (hbB : ∀ p, bB p = eB χ a b G p) (w : HH B) (k k' : ℤ) (hk : k ≠ k')
    (h : ∀ l, bB.repr w (i0, l) ≠ 0 → l = k ∨ l = k') :
    ∃ z ∈ ES cs χ a b G i0, w = bB.repr w (i0, k) • bB (i0, k) + bB.repr w (i0, k') • bB (i0, k') + z := by
  refine ⟨w - (bB.repr w (i0, k) • bB (i0, k) + bB.repr w (i0, k') • bB (i0, k')), ?_, by abel⟩
  have e1 : ES cs χ a b G i0 = Submodule.span ℝ (bB '' {x | x.1 ≠ i0}) := by
    unfold ES
    congr 1
    ext w
    constructor
    · rintro ⟨e, k, he, rfl⟩; exact ⟨(e, k), he, hbB _⟩
    · rintro ⟨⟨e, k⟩, he, rfl⟩; exact ⟨e, k, he, hbB _⟩
  rw [e1, Basis.mem_span_image]
  rintro ⟨e, l⟩ hx
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hx
  rintro (he : e = i0)
  subst he
  apply hx
  rw [map_sub, map_add, map_smul, map_smul, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Basis.repr_self, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : k = l
  · subst h1; rw [ite_eq_left rfl, ite_eq_right (fun h => hk (Prod.mk.inj h).2.symm)]; simp
  · by_cases h2 : k' = l
    · subst h2; rw [ite_eq_left rfl, ite_eq_right (fun h => h1 (Prod.mk.inj h).2)]; simp
    · rw [ite_eq_right (fun h => h1 (Prod.mk.inj h).2), ite_eq_right (fun h => h2 (Prod.mk.inj h).2)]
      have : bB.repr w (e, l) = 0 := by
        by_contra hne; rcases h l hne with h | h
        · exact h1 h.symm
        · exact h2 h.symm
      rw [this]; simp

theorem ES_repr {a b : B → B →₀ ℝ} {G : Matrix B B ℝ} {i0 : B} {bB : Basis (B × ℤ) ℝ (HH B)} (hbB : ∀ p, bB p = eB χ a b G p) {z : HH B} (hz : z ∈ ES cs χ a b G i0) (k : ℤ) :
    bB.repr z (i0, k) = 0 := by
  have : ES cs χ a b G i0 ≤ LinearMap.ker (Finsupp.lapply (i0, k) ∘ₗ bB.repr.toLinearMap : HH B →ₗ[ℝ] ℝ) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨e, l, he, rfl⟩
    change bB.repr (eB χ a b G (e, l)) (i0, k) = 0
    rw [← hbB, Basis.repr_self, Finsupp.single_apply, ite_eq_right (fun h => he (Prod.mk.inj h).1)]
  exact this hz

include hM in
/-- one of the two forms -/
theorem alt {a b b' : B → B →₀ ℝ} (ha : FANCHAR.Lists χ a) (hb : FANCHAR.Lists χ b) (hb' : FANCHAR.Lists χ b') {G G' : Matrix B B ℝ}
    (hG : FANCHAR.IsWindow χ a b G) (hG' : FANCHAR.IsWindow χ a b' G') {i0 : B} (hE : ∀ e, e ≠ i0 → b e = b' e) {p q : ℤ}
    (h1 : 2 ≤ FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p) (h2 : FANCHAR.time χ (b' i0) q - FANCHAR.time χ (b i0) p ≤ χ.order) :
    (∃ (c0 : ℝ) (z : HH B), c0 ≠ 0 ∧ z ∈ ES cs χ a b G i0 ∧ eB χ a b' G' (i0, q) = c0 • eB χ a b G (i0, p) + z) ∨
      ∃ (c0 : ℝ) (z : HH B), c0 ≠ 0 ∧ z ∈ ES cs χ a b' G' i0 ∧ eB χ a b G (i0, p + 1) = c0 • eB χ a b' G' (i0, q) + z := by
  have hLp : (0 : ℤ) < (χ.order : ℤ) + 2 := by positivity
  have hcolG := col_eq cs χ hM ha hb' hG hG' hE
  have hcolE : ∀ e, e ≠ i0 → ∀ i, G i e = G' i e := fun e he i => by rw [hcolG, Matrix.updateCol_ne he]
  have hES := ES_eq cs χ (a := a) hE hcolE
  obtain ⟨bB, hbB, hd⟩ := dat cs χ hM ha hb hG
  obtain ⟨bB', hbB', hd'⟩ := dat cs χ hM ha hb' hG'
  have hts : ∀ (v : B →₀ ℝ) (k l : ℤ), FANCHAR.time χ v k - FANCHAR.time χ v l = (k - l) * ((χ.order : ℤ) + 2) := fun v k l => by unfold FANCHAR.time; ring
  have s1 : ∀ l, bB.repr (bB' (i0, q)) (i0, l) ≠ 0 → l = p ∨ l = p + 1 := by
    intro l hl
    have := (hd'.BA (i0, q)).trans (S' := fun t => FANCHAR.time χ (b' i0) q - χ.order ≤ t ∧ t ≤ FANCHAR.time χ (b' i0) q + χ.order) (fun x hx => (hd.AB x).mono fun t ht => by
      have k1 : tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2) x ≤ FANCHAR.time χ (b' i0) q := hx.1
      have k2 : FANCHAR.time χ (b' i0) q - χ.order ≤ tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2) x := hx.2
      constructor <;> linarith [ht.1, ht.2]) (i0, l) hl
    have k1 : FANCHAR.time χ (b' i0) q - χ.order ≤ FANCHAR.time χ (b i0) l := this.1
    have k2 : FANCHAR.time χ (b i0) l ≤ FANCHAR.time χ (b' i0) q + χ.order := this.2
    have k3 := hts (b i0) l p
    have k4 : -1 < l - p := by by_contra h; nlinarith
    have k5 : l - p < 2 := by by_contra h; nlinarith
    omega
  have s2 : ∀ l, bB'.repr (bB (i0, p)) (i0, l) ≠ 0 → l = q ∨ l = q - 1 := by
    intro l hl
    have := (hd.BA (i0, p)).trans (S' := fun t => FANCHAR.time χ (b i0) p - χ.order ≤ t ∧ t ≤ FANCHAR.time χ (b i0) p + χ.order) (fun x hx => (hd'.AB x).mono fun t ht => by
      have k1 : tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2) x ≤ FANCHAR.time χ (b i0) p := hx.1
      have k2 : FANCHAR.time χ (b i0) p - χ.order ≤ tm (fun i => (levIdx χ (a i) : ℤ)) (χ.order + 2) x := hx.2
      constructor <;> linarith [ht.1, ht.2]) (i0, l) hl
    have k1 : FANCHAR.time χ (b i0) p - χ.order ≤ FANCHAR.time χ (b' i0) l := this.1
    have k2 : FANCHAR.time χ (b' i0) l ≤ FANCHAR.time χ (b i0) p + χ.order := this.2
    have k3 := hts (b' i0) l q
    have k4 : -2 < l - q := by by_contra h; nlinarith
    have k5 : l - q < 1 := by by_contra h; nlinarith
    omega
  obtain ⟨z, hz, e1⟩ := two cs χ hbB (bB' (i0, q)) p (p + 1) (by omega) s1
  obtain ⟨z', hz', e2⟩ := two cs χ hbB' (bB (i0, p)) q (q - 1) (by omega) s2
  set u0 := bB.repr (bB' (i0, q)) (i0, p)
  set u1 := bB.repr (bB' (i0, q)) (i0, p + 1)
  have hv0 : bB'.repr (bB (i0, p)) (i0, q + 1) = 0 := by by_contra h; rcases s2 _ h with h | h <;> omega
  have hv2 : bB'.repr (bB (i0, p)) (i0, q - 1 - 1) = 0 := by by_contra h; rcases s2 _ h with h | h <;> omega
  have hsh : ∀ l, bB'.repr (bB (i0, p + 1)) (i0, l + 1) = bB'.repr (bB (i0, p)) (i0, l) := fun l => by rw [← hd.shB]; exact repr_sh hd'.shB _ _ _
  have hrel : ∀ l, (if (i0, q) = (i0, l) then (1 : ℝ) else 0) = u0 * bB'.repr (bB (i0, p)) (i0, l) + u1 * bB'.repr (bB (i0, p + 1)) (i0, l) := by
    intro l
    have := congrArg (fun w => bB'.repr w (i0, l)) e1
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self, Finsupp.single_apply] at this
    rw [ES_repr cs χ hbB' (z := z) (hES ▸ hz) l, add_zero] at this
    exact this
  have r1 := hrel q
  have r2 := hrel (q + 1)
  rw [ite_eq_left rfl, show q = q - 1 + 1 by ring, hsh, sub_add_cancel] at r1
  rw [ite_eq_right (fun h => by have := (Prod.mk.inj h).2; omega), hv0, hsh, mul_zero, zero_add] at r2
  have r3 := hrel (q - 1)
  rw [ite_eq_right (fun h => by have := (Prod.mk.inj h).2; omega)] at r3
  have h3' := hsh (q - 1 - 1)
  rw [sub_add_cancel] at h3'
  rw [h3', hv2, mul_zero, add_zero] at r3
  by_cases hu1 : u1 = 0
  · left
    refine ⟨u0, z, fun h => ?_, hz, ?_⟩
    · rw [h, hu1] at r1; simp at r1
    · rw [← hbB, ← hbB', e1, hu1, zero_smul, add_zero]
  · right
    have hv00 : bB'.repr (bB (i0, p)) (i0, q) = 0 := (mul_eq_zero.1 r2.symm).resolve_left hu1
    rw [hv00, mul_zero, zero_add] at r1
    refine ⟨bB'.repr (bB (i0, p)) (i0, q - 1), shft B z', fun h => ?_, ?_, ?_⟩
    · rw [h, mul_zero] at r1; exact one_ne_zero r1
    · have : ES cs χ a b' G' i0 ≤ (ES cs χ a b' G' i0).comap (shft B) := by
        refine Submodule.span_le.2 ?_
        rintro w ⟨e, k, he, rfl⟩
        change shft B (eB χ a b' G' (e, k)) ∈ ES cs χ a b' G' i0
        rw [← hbB', hd'.shB, hbB']
        exact Submodule.subset_span ⟨e, k + 1, he, rfl⟩
      exact this hz'
    · have := congrArg (shft B) e2
      rw [hv00, zero_smul, zero_add, map_add, map_smul, hd.shB, hd'.shB, sub_add_cancel] at this
      rw [← hbB, ← hbB']; exact this

end

theorem unitProof_FANFLIP : UNIT_FANFLIP := by
  intro B W _ _ M _ _ cs hM χ b b' i0 hb hb' hE hx p q h1 h2
  have ht1 : FANCHAR.time χ (b i0) (p + 1) = FANCHAR.time χ (b i0) p + (χ.order + 2) := by unfold FANCHAR.time; ring
  have hE' : ∀ e, e ≠ i0 → b' e = b e := fun e he => (hE e he).symm
  obtain ⟨⟨k1, k2⟩, m, c, n, hm, hms, hc0, hct, hexp⟩ := expand cs χ hM hb hb' hE hx h1 h2
  obtain ⟨⟨k3, k4⟩, m', c', n', hm', hms', hc0', hct', hexp'⟩ := expand cs χ hM hb' hb hE' hx.symm (p := q) (q := p + 1) (by rw [ht1]; linarith) (by rw [ht1]; linarith)
  have hcc : ∀ (f : B → ℝ) (k : B → ℤ), f i0 = 0 → ∑ e, f e • lft χ (k e) (b' e) = ∑ e, f e • lft χ (k e) (b e) := fun f k h0 =>
    Finset.sum_congr rfl fun e _ => by
      by_cases he : e = i0
      · rw [he, h0, zero_smul, zero_smul]
      · rw [hE e he]
  refine ⟨⟨k1, k2⟩, m, m', c, c', n, n', hm, hm', hc0, hc0', hct, fun e he => ?_, hexp, by rw [hexp', hcc c' n' hc0'], fun a G G' ha hG hG' => ?_⟩
  · rw [hE e (fun h => he (h ▸ hc0'))]; exact hct' e he
  · have hcolG := col_eq cs χ hM ha hb' hG hG' hE
    have hcolE : ∀ e, e ≠ i0 → ∀ i, G i e = G' i e := fun e he i => by rw [hcolG, Matrix.updateCol_ne he]
    rcases alt cs χ hM ha hb hb' hG hG' hE k1 k2 with ⟨c0, z, h0, hz, heq⟩ | ⟨c0, z, h0, hz, heq⟩
    · exact Or.inl (rigid cs χ hM ha hb hb' hG hG' hE h1 (by linarith) hms hm.ne hc0 hct hexp hz h0 heq)
    · refine Or.inr ((rigid cs χ hM ha hb' hb hG' hG hE' (by rw [ht1]; linarith) (by linarith) hms' hm'.ne hc0' hct' hexp' hz h0 heq).trans ?_)
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e = i0
      · rw [he, hc0', zero_smul, zero_smul]
      · rw [eB_congr cs χ (hE e he) (hcolE e he)]

end FANFLIP
