/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LnkOfLkd

@[expose] public section

/-!
# The determinant of two linked clusters changes sign at a flip

HAND PROOF. (1) `det_flip` (linear algebra). Let `G` and `G'` be square matrices that agree except in column `j₀`, with left inverses `H` and `H'`. Then `H G'`
is the identity except in column `j₀`, so `det H · det G' = c` with `c = (H G')_(j₀ j₀)`, and row `j₀` of `H` is `c` times row `j₀` of `H'`. If these rows have
opposite signs, then `c < 0`. As `det G · det H = 1`, `det G · det G' = c (det G)² < 0`. (2) `Hm_pos`, `Hm_neg`: the sign rule for the entries in a row of the
inverse window matrix. (3) `unitProof_FUSSFLIP`: by sign coherence row `j₀` has one sign for each of the two clusters. If the two signs were equal, the two
labels that the flip exchanges would be equal, by uniqueness of the label with given sign (`uniq_pos`, `uniq_neg`). So the signs are opposite. The other columns
agree, because the vectors of a cluster are linearly independent. So (1) applies. The determinant of the sine-weighted matrix has the same sign as `det G`, so
it also changes sign.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace FUSSP1

open F1 F16 F74

def UNIT_FUSSFLIP : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ m : ℕ, 2 ≤ m → ∀ x y y' : B → ℤ × (B →₀ ℝ), Lst cs χ m x → Lst cs χ m y → Lst cs χ m y' → ∀ u u' : W,
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y j, cs.geometricRepresentation u (lw χ (y j)))) →
    (∀ i j, Lkd cs χ m (x i, lw χ (x i)) (y' j, cs.geometricRepresentation u' (lw χ (y' j)))) →
    ∀ j0 : B, (∀ i, i ≠ j0 → y' i = y i) → y' j0 ≠ y j0 → ∀ P P' : Matrix B B ℝ,
      (∀ j, cs.geometricRepresentation u (lw χ (y j)) = ∑ i, P i j • lw χ (x i)) →
      (∀ j, cs.geometricRepresentation u' (lw χ (y' j)) = ∑ i, P' i j • lw χ (x i)) →
      (fsM χ m x y P).det * (fsM χ m x y' P').det < 0

end FUSSP1

namespace MGAL

open SGAL SGAL.Gal Finset

variable {V : Type} [AddCommGroup V] [Module ℝ V] {G : Gal V} {L : ℤ} {ε : ℝ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Tw G L ε} {a b : ι → V} {ta tb : ι → ℤ} {Gm : Matrix ι ι ℝ}

variable (hP : LPair T a b ta tb Gm)

include hP

theorem LPair.Hm_pos (hL0 : 0 < L) (j : ι) (h : Pos G L (lft T a ta) (lft T b tb) (tb j) (b j)) (i : ι) : 0 ≤ Hm T a b ta tb j i := by
  classical
  have ht : tb j - L ≤ ta i + kp (ta i) (tb j) * L := by have := (hP.time i j 0).1; rw [zero_add] at this; linarith
  have hmC : T.S (kp (ta i) (tb j)) (a i) ∈ lft T a ta (ta i + kp (ta i) (tb j) * L) := (mem_lft hL0 hP.hA).mpr ⟨i, _, rfl, rfl⟩
  rw [Hm, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact zero_le_one
  · exact le_rfl
  · exact h _ _ ht (by omega) _ hmC h1
  · exact le_rfl

theorem LPair.Hm_neg (hL0 : 0 < L) (j : ι) (h : Neg G L (lft T a ta) (lft T b tb) (tb j) (b j)) (i : ι) : Hm T a b ta tb j i ≤ 0 := by
  classical
  have ht : tb j - L ≤ ta i + kp (ta i) (tb j) * L := by have := (hP.time i j 0).1; rw [zero_add] at this; linarith
  have hmC : T.S (kp (ta i) (tb j)) (a i) ∈ lft T a ta (ta i + kp (ta i) (tb j) * L) := (mem_lft hL0 hP.hA).mpr ⟨i, _, rfl, rfl⟩
  rw [Hm, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact absurd (h2.1 ▸ h2.2 ▸ hmC) h.1
  · exact le_rfl
  · exact h.2 _ _ ht (by omega) _ hmC h1
  · exact le_rfl

end MGAL

namespace FUSSP1

open Finset

/-- Two matrices with the same columns but one, left inverses with rows of opposite signs at this place: the determinants have opposite signs. -/
theorem det_flip {ι : Type*} [Fintype ι] [DecidableEq ι] {G G' H H' : Matrix ι ι ℝ} {j0 : ι} (h1 : H * G = 1) (h2 : H' * G' = 1) (h3 : ∀ i e, e ≠ j0 → G' i e = G i e)
    (h4 : (∀ i, 0 ≤ H j0 i) ∧ (∀ i, H' j0 i ≤ 0) ∨ (∀ i, H j0 i ≤ 0) ∧ (∀ i, 0 ≤ H' j0 i)) : G.det * G'.det < 0 := by
  have e1 : H.det * G.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  set c := (H * G') j0 j0 with hc
  have e2 : ∀ i e, e ≠ j0 → (H * G') i e = (1 : Matrix ι ι ℝ) i e := by
    intro i e he
    rw [← h1, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [h3 k e he]
  have e3 : H * G' = (1 : Matrix ι ι ℝ).updateCol j0 (fun i => (H * G') i j0) := by
    ext i e
    by_cases he : e = j0
    · subst he; rw [Matrix.updateCol_self]
    · rw [Matrix.updateCol_ne he, e2 i e he]
  have e4 : H.det * G'.det = c := by
    rw [← Matrix.det_mul, e3, ← Matrix.cramer_apply, Matrix.cramer_one]; rfl
  have h2' : G' * H' = 1 := mul_eq_one_comm.mp h2
  have e5 : ∀ i, H j0 i = c * H' j0 i := by
    intro i
    have : H = (H * G') * H' := by rw [Matrix.mul_assoc, h2', Matrix.mul_one]
    conv_lhs => rw [this]
    rw [Matrix.mul_apply, Finset.sum_eq_single j0]
    · intro e _ he; rw [e2 j0 e he, Matrix.one_apply_ne (Ne.symm he), zero_mul]
    · intro h; exact absurd (mem_univ j0) h
  have hne : ∃ i, H j0 i ≠ 0 := by
    by_contra! hcon
    have := congrFun (congrFun h1 j0) j0
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ => by rw [hcon i, zero_mul], Matrix.one_apply_eq] at this
    exact zero_ne_one this
  obtain ⟨i, hi⟩ := hne
  have hc0 : c < 0 := by
    by_contra hcon
    have hcon := not_lt.mp hcon
    rcases h4 with ⟨p, q⟩ | ⟨p, q⟩
    · exact hi (le_antisymm (by rw [e5 i]; exact mul_nonpos_of_nonneg_of_nonpos hcon (q i)) (p i))
    · exact hi (le_antisymm (p i) (by rw [e5 i]; exact mul_nonneg hcon (q i)))
  have e6 : G.det * G'.det = c * (G.det * G.det) := by rw [← e4]; linear_combination (-(G.det * G'.det)) * e1
  have hG : G.det ≠ 0 := fun h => by rw [h, mul_zero] at e1; exact zero_ne_one e1
  rw [e6]; exact mul_neg_of_neg_of_pos hc0 (mul_self_pos.mpr hG)

end FUSSP1

theorem FUSSP1.unitProof_FUSSFLIP : FUSSP1.UNIT_FUSSFLIP := by
  open FUSSP1 MGAL Finset in
  classical
  intro B W _ _ M _ _ cs hM χ m hm x y y' hx hy hy' u u' hl hl' j0 hyi hne P P' hP hP'
  have hL0 := per_pos cs χ m
  have hcov := SGINST.cov cs χ hM
  have hL : 2 * ((SGINST.gal cs χ hM).h : ℤ) + 2 ≤ per χ m := ord_lt cs χ hm
  have hε := eps_ne m
  have hC : MClu (SGINST.gal cs χ hM) (per χ m) ((-1 : ℝ) ^ m) (lf cs χ hM m x) := clu_lft hL0 hε (hx.bs cs χ hM m)
  have hLP := lpair cs χ hM hm hx hy hl hP
  have hLP' := lpair cs χ hM hm hx hy' hl' hP'
  have hN := cop_of cs χ hM hy j0
  have hN' := cop_of cs χ hM hy' j0
  have d1 := dn_eq cs χ hM hy j0
  have d2 := dn_eq cs χ hM hy' j0
  rw [nf_congr cs χ hM hy hy' hyi] at hN' d2
  have hlk := lnk_of_lkd cs χ hM hm hx hy hl
  have hlk' := lnk_of_lkd cs χ hM hm hx hy' hl'
  have same : (∃ k : ℤ, (y' j0).1 = (y j0).1 + k * per χ m ∧ (y' j0).2 = (tw cs χ hM m).S k (y j0).2) → False := by
    rintro ⟨k, h3, h4⟩
    have a1 := (dm hL0 (hy.lbl j0).2.1 (hy.lbl j0).2.2 h3).1
    have a2 := (dm hL0 (hy'.lbl j0).2.1 (hy'.lbl j0).2.2 (t := (y' j0).1) (k := 0) (by ring)).1
    have hk : k = 0 := a1.symm.trans a2
    subst hk
    rw [(tw cs χ hM m).zero] at h4
    exact hne (Prod.ext (by linarith) h4)
  have mem : ∀ {z : B → ℤ × (B →₀ ℝ)}, Lst cs χ m z → (z j0).2 ∈ lf cs χ hM m z (z j0).1 := fun hz => (mem_lf cs χ hM hz).mpr ⟨j0, 0, by ring, ((tw cs χ hM m).zero _).symm⟩
  have s1 : Pos (SGINST.gal cs χ hM) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y) (y j0).1 (y j0).2 ∨ Neg (SGINST.gal cs χ hM) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y) (y j0).1 (y j0).2 :=
    coh hcov hε hL hC (clu_lft hL0 hε (hy.bs cs χ hM m)) hlk (mem hy)
  have s2 : Pos (SGINST.gal cs χ hM) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y') (y' j0).1 (y' j0).2 ∨ Neg (SGINST.gal cs χ hM) (per χ m) (lf cs χ hM m x) (lf cs χ hM m y') (y' j0).1 (y' j0).2 :=
    coh hcov hε hL hC (clu_lft hL0 hε (hy'.bs cs χ hM m)) hlk' (mem hy')
  have hli : LinearIndependent ℝ fun i => lw χ (x i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun v _ => ?_) (by rw [Module.finrank_finsupp_self])
    obtain ⟨c, hc⟩ := hx.coords cs χ hM v
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, hc.symm⟩
  have col : ∀ i e, e ≠ j0 → P' i e = P i e := by
    intro i e he
    have h5 := vec_eq cs χ hM hm hx hy hy' hl hl' (hyi e he)
    rw [hP', hP, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h5
    have h6 := (Fintype.linearIndependent_iff.mp hli) (fun i => P' i e - P i e) (by rw [← h5]; exact Finset.sum_congr rfl fun i _ => sub_smul _ _ _) i
    linarith
  have key : (lcM m x y P).det * (lcM m x y' P').det < 0 := by
    refine det_flip (j0 := j0) (hLP.Hm_mul hcov hε hL) (hLP'.Hm_mul hcov hε hL) (fun i e he => ?_) ?_
    · unfold lcM; rw [Matrix.of_apply, Matrix.of_apply, hyi e he, col i e he]
    · rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
      · exact (same (uniq_pos hcov hε hL hC hN hN' (by rw [d1]; exact hlk) (by rw [d2]; exact hlk') (by rw [d1]; exact s1) (by rw [d2]; exact s2))).elim
      · exact Or.inl ⟨hLP.Hm_pos hL0 j0 s1, hLP'.Hm_neg hL0 j0 s2⟩
      · exact Or.inr ⟨hLP.Hm_neg hL0 j0 s1, hLP'.Hm_pos hL0 j0 s2⟩
      · exact (same (uniq_neg hcov hε hL hC hN hN' (by rw [d1]; exact hlk) (by rw [d2]; exact hlk') (by rw [d1]; exact s1) (by rw [d2]; exact s2))).elim
  have g1 := (unitProof_FUSSP1 B W M cs hM χ m hm x y hx hy u hl P hP).2.2
  have g2 := (unitProof_FUSSP1 B W M cs hM χ m hm x y' hx hy' u' hl' P' hP').2.2
  rw [← sign_eq_neg_one_iff, sign_mul] at key ⊢
  rw [g1, g2]; exact key
