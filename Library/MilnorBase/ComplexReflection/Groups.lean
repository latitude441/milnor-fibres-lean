/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.ComplexReflection.GroupsParts.Part1
public import Mathlib
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.MilnorBase.CoxeterGroups.ParabolicMembership
public import Library.ParkingComplex.Step2.CoxGeom
public import Library.MilnorBase.CoxeterGroups.ParabolicCosets
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step20.Glue

@[expose] public section
section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

/-- `z` has `n` distinct roots -/
def Good (D : CDat σ W) (z : σ → ℂ) : Prop := ∃ S : Finset ℂ, S.card = Fintype.card σ ∧ ∀ s ∈ S, D.ql z s ∉ D.Q

theorem eig_basis (z : σ → ℂ) : ∃ (b : Basis (Fin (Fintype.card σ)) ℂ (σ → ℂ)) (μ : Fin (Fintype.card σ) → ℂ), ∀ i, b i ∈ D.K z (μ i) := by
  have h1 : Submodule.span ℂ (⋃ s, (D.K z s : Set (σ → ℂ))) = ⊤ := by rw [← Submodule.iSup_eq_span, D.diagonalizable z]
  obtain ⟨B, hB1, hB2, hB3⟩ := exists_linearIndependent ℂ (⋃ s, (D.K z s : Set (σ → ℂ)))
  let b0 : Basis B ℂ (σ → ℂ) := Basis.mk hB3 (by rw [Subtype.range_coe, hB2, h1])
  haveI : Fintype B := FiniteDimensional.fintypeBasisIndex b0
  have hcard : Fintype.card B = Fintype.card σ := by rw [← Module.finrank_eq_card_basis b0]; simp
  let e : B ≃ Fin (Fintype.card σ) := Fintype.equivFinOfCardEq hcard
  have h2 : ∀ i, ∃ s, (b0.reindex e) i ∈ D.K z s := fun i => by
    have h3 : (b0.reindex e) i = ((e.symm i : B) : σ → ℂ) := by simp [b0]
    rw [h3]; exact Set.mem_iUnion.mp (hB1 (e.symm i).2)
  choose μ hμ using h2
  exact ⟨_, μ, hμ⟩

theorem trace_pow_U {z : σ → ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ (σ → ℂ)) {μ : ι → ℂ} (h : ∀ i, b i ∈ D.K z (μ i)) (k : ℕ) :
    (D.U z ^ k).trace = ∑ i, μ i ^ k := by
  have h1 : (D.U z ^ k).trace = LinearMap.trace ℂ (σ → ℂ) (Matrix.toLin' (D.U z ^ k)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ σ), LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [h1, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.toLin'_apply, D.K_pow (h i) k, map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]

variable (D)

noncomputable def gd (z : σ → ℂ) : ℂ := (Matrix.of fun i j : Fin (Fintype.card σ) => (D.U z ^ ((i : ℕ) + (j : ℕ))).trace).det

variable {D}

theorem gd_iff (z : σ → ℂ) : D.gd z ≠ 0 ↔ D.Good z := by
  obtain ⟨b, μ, hb⟩ := eig_basis (D := D) z
  have h1 : D.gd z = (Matrix.vandermonde μ).det * (Matrix.vandermonde μ).det := by
    have e : (Matrix.vandermonde μ).det * (Matrix.vandermonde μ).det = ((Matrix.vandermonde μ)ᵀ * Matrix.vandermonde μ).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    rw [gd, e]
    congr 1
    ext i j
    rw [Matrix.of_apply, trace_pow_U b hb, Matrix.vandermonde_transpose_mul_vandermonde]
  have h2 : D.gd z ≠ 0 ↔ Function.Injective μ := by
    rw [h1, mul_self_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  rw [h2]
  constructor
  · intro hinj
    refine ⟨Finset.univ.image μ, by rw [Finset.card_image_of_injective _ hinj]; simp, fun s hs => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    intro hQ
    have := (D.mem_Q_iff_K z (μ i)).mp hQ
    have h3 := hb i
    rw [this, Submodule.mem_bot] at h3
    exact b.ne_zero i h3
  · rintro ⟨S, hS, hr⟩
    have hsub : S ⊆ Finset.univ.image μ := by
      intro s hs
      have h3 : D.K z s ≠ ⊥ := fun h => hr s hs ((D.mem_Q_iff_K z s).mpr h)
      obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
      obtain ⟨i, hi⟩ : ∃ i, b.repr a i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact ha0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext hcon))
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      have h4 : (D.U z).mulVecLin a = ∑ j, (b.repr a j * μ j) • b j := by
        conv_lhs => rw [← b.sum_repr a]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, Matrix.mulVecLin_apply, D.mem_K.mp (hb j), smul_smul]
      have h5 := congrArg (fun v => b.repr v i) h4
      beta_reduce at h5
      rw [Matrix.mulVecLin_apply, D.mem_K.mp ha, map_smul, Finsupp.smul_apply, b.repr_sum_self, smul_eq_mul, mul_comm] at h5
      exact (mul_left_cancel₀ hi h5).symm
    have hc : (Finset.univ.image μ).card = (Finset.univ : Finset (Fin (Fintype.card σ))).card :=
      le_antisymm Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin]; exact hS.symm.le.trans (Finset.card_le_card hsub))
    have := Finset.card_image_iff.mp hc
    exact fun i j h => this (by simp) (by simp) h

/-- on a complex line through a good point all but finitely many points are good -/
theorem bad_finite {z v : σ → ℂ} (h : D.Good z) : {t : ℂ | ¬ D.Good (z + t • v)}.Finite := by
  let Gp : MvPolynomial σ ℂ := (Matrix.of fun i j : Fin (Fintype.card σ) => (D.Up ^ ((i : ℕ) + (j : ℕ))).trace).det
  have hG : ∀ x, eval x Gp = D.gd x := by
    intro x
    simp only [Gp, gd]
    rw [RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← D.ev_Up x]
    have : ev x D.Up = (eval x : MvPolynomial σ ℂ →+* ℂ).mapMatrix D.Up := rfl
    rw [this, ← map_pow, Matrix.trace, Matrix.trace, map_sum]; rfl
  let q : Polynomial ℂ := aeval (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) Gp
  have hq : ∀ t, q.eval t = eval (z + t • v) Gp := by
    intro t
    have : ∀ F : MvPolynomial σ ℂ, (aeval (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (v i)) F : Polynomial ℂ).eval t = eval (z + t • v) F := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
      | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp, map_mul, aeval_X, eval_X]; simp; exact Or.inl (mul_comm _ _)
    exact this Gp
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hq 0
    rw [h0, Polynomial.eval_zero, zero_smul, add_zero, hG] at h1
    exact (gd_iff z).mpr h h1.symm
  refine (Polynomial.finite_setOf_isRoot hq0).subset fun t ht => ?_
  rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, hq, hG]
  by_contra hc
  exact ht ((gd_iff _).mp hc)

variable (D)

/-- `l` lies in the Hurwitz class of the base point `z` -/
def Cl (z : σ → ℂ) (l : List W) : Prop := ∃ θ L, 0 < θ ∧ θ < Real.pi ∧ D.Srt z θ L ∧ HE l (L.map (D.rho z θ))

variable {D}

theorem Srt_ex' (z : σ → ℂ) {a b : ℝ} (hab : a < b) (hb : b ≤ a + Real.pi) : ∃ θ L, a < θ ∧ θ < b ∧ D.Srt z θ L := by
  obtain ⟨θ, h1, h2, h3⟩ := gen_ex _ (roots_fin (D := D) z) hab hb
  obtain ⟨L, hL⟩ := Srt_ex (D := D) h3
  exact ⟨θ, L, h1, h2, hL⟩

theorem Good.len {z : σ → ℂ} (h : D.Good z) {θ : ℝ} {L : List ℂ} (hL : D.Srt z θ L) : L.length = Fintype.card σ := by
  obtain ⟨S, h1, h2⟩ := h
  refine le_antisymm ?_ ?_
  · rw [← List.toFinset_card_of_nodup hL.nodup]
    exact roots_card _ fun s hs => (hL.2 s).mp (by simpa using hs)
  · rw [← h1, ← List.toFinset_card_of_nodup hL.nodup]
    exact Finset.card_le_card fun s hs => by simpa using (hL.2 s).mpr (h2 s hs)

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

noncomputable def NN (D : CDat σ W) (M n : ℕ) (a : ℤ → W) (f : ℂ → σ → ℂ) : ℕ → ℂ → σ → ℂ
  | 0 => f
  | m + 1 => fun w => if w.im < st M (n - m) then f w else D.act (a (n - m)) (NN D M n a f m w)

def AA (n : ℕ) (a : ℤ → W) : ℕ → W
  | 0 => 1
  | m + 1 => a (n - m) * AA n a m

theorem NN_low {M n : ℕ} {a : ℤ → W} {f : ℂ → σ → ℂ} (m : ℕ) {w : ℂ} (h : w.im < st M (n - m + 1)) : D.NN M n a f m w = f w := by
  cases m with
  | zero => rfl
  | succ m => simp only [NN]; rw [if_pos]; convert h using 2; push_cast; ring

theorem NN_high {M n : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {f : ℂ → σ → ℂ} (m : ℕ) {w : ℂ} (h : st M n < w.im) : D.NN M n a f m w = D.act (AA n a m) (f w) := by
  induction m with
  | zero => rw [NN, AA, act_one]
  | succ m ih =>
    have h1 : st M (n - m) ≤ st M n := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; simp
      · exact (st_lt hM (by omega)).le
    simp only [NN, AA]; rw [if_neg (by linarith), ih, act_mul]

theorem fcont {M n : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (ha : ∀ j : ℤ, (n : ℤ) < j → st M j < Real.pi → a j = 1) {w : ℂ}
    (hw : 0 < w.re ∨ (∀ j, w.im ≠ st M j) ∨ (st M n < w.im ∧ w.im < Real.pi ∧ w.re < 0)) : ContinuousAt f w := by
  rcases hw with h1 | h1 | ⟨h1, h2, h3⟩
  · exact (h.an2 w h1).continuousAt
  · exact (h.an1 w h1).continuousAt
  · by_cases hs : ∀ j, w.im ≠ st M j
    · exact (h.an1 w hs).continuousAt
    · push Not at hs
      obtain ⟨j, hj⟩ := hs
      have hj1 : (n : ℤ) < j := by
        by_contra hc
        rcases eq_or_lt_of_le (not_lt.mp hc) with h4 | h4
        · rw [hj, h4] at h1; exact lt_irrefl _ h1
        · have := st_lt hM h4; linarith
      have h5 := (h.an3 j w hj h3).continuousAt
      rw [ha j hj1 (by rw [← hj]; exact h2)] at h5
      simpa only [act_one, ite_self] using h5

/-- continuity of the continuation -/
theorem NN_cont {M n : ℕ} (hM : 1 ≤ M) {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (ha : ∀ j : ℤ, (n : ℤ) < j → st M j < Real.pi → a j = 1) :
    ∀ (m : ℕ) (w : ℂ), w.im < Real.pi → (w.im < st M (n - m + 1) → 0 < w.re ∨ ∀ j, w.im ≠ st M j) → (st M (n - m + 1) ≤ w.im → w.im ≤ st M n → w.re < 0 ∨ ∀ j, w.im ≠ st M j) →
      (st M n < w.im → w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → ContinuousAt (D.NN M n a f m) w := by
  have hi : ∀ w : ℂ, st M n < w.im → w.im < Real.pi → (w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) → ContinuousAt f w := fun w h1 h2 h3 => by
    rcases h3 with h3 | h3
    · rcases lt_or_gt_of_ne h3 with h4 | h4
      · exact fcont hM h ha (Or.inr (Or.inr ⟨h1, h2, h4⟩))
      · exact fcont hM h ha (Or.inl h4)
    · exact fcont hM h ha (Or.inr (Or.inl h3))
  intro m
  induction m with
  | zero =>
    intro w h1 h2 h3 h4
    change ContinuousAt f w
    by_cases h5 : w.im < st M (n - (0 : ℕ) + 1)
    · rcases h2 h5 with h6 | h6
      · exact fcont hM h ha (Or.inl h6)
      · exact fcont hM h ha (Or.inr (Or.inl h6))
    · have h6 : st M n < w.im := (st_lt hM (by push_cast; omega)).trans_le (not_lt.mp h5)
      exact hi w h6 h1 (h4 h6)
  | succ m ih =>
    intro w h1 h2 h3 h4
    have e : ((n : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) = (n : ℤ) - m := by push_cast; ring
    rw [e] at h2 h3
    rcases lt_trichotomy w.im (st M (n - m)) with h5 | h5 | h5
    · have h6 : ContinuousAt f w := by
        rcases h2 h5 with h6 | h6
        · exact fcont hM h ha (Or.inl h6)
        · exact fcont hM h ha (Or.inr (Or.inl h6))
      refine h6.congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h5] with u hu
      simp only [NN]; rw [if_pos hu]
    · have h7 : w.re < 0 := by
        rcases h3 h5.ge (by
          rw [h5]
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · rw [h0]; simp
          · exact (st_lt hM (by omega)).le) with h6 | h6
        · exact h6
        · exact absurd h5 (h6 _)
      refine (h.an3 _ w h5 h7).continuousAt.congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds (show w.im < st M (n - m + 1) by rw [h5]; exact st_lt hM (by omega))] with u hu
      simp only [NN]
      rw [NN_low m hu]
    · have h6 := ih w h1 (fun h7 => Or.inr fun j hj => by
        rw [hj] at h5 h7
        rcases lt_trichotomy j (n - m) with h8 | h8 | h8
        · exact absurd (st_lt hM h8) (not_lt.mpr h5.le)
        · rw [h8] at h5; exact lt_irrefl _ h5
        · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr h8) with h9 | h9
          · rw [← h9] at h7; exact lt_irrefl _ h7
          · exact absurd (st_lt hM h9) (not_lt.mpr h7.le)) (fun h7 h8 => h3 h5.le h8) h4
      have h7 : ContinuousAt (fun u => D.act (a (n - m)) (D.NN M n a f m u)) w :=
        ((D.act (a (n - m))).continuous_of_finiteDimensional).continuousAt.comp h6
      refine h7.congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h5] with u hu
      have hu : st M (n - m) < u.im := hu
      simp only [NN]; rw [if_neg (by linarith)]

theorem NN_P {M n : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL M a p f) (m : ℕ) {w : ℂ} (hw : w.re ≠ 0 ∨ ∀ j, w.im ≠ st M j) :
    D.P (D.NN M n a f m w) = D.qe p w := by
  induction m with
  | zero => exact h.lift w hw
  | succ m ih =>
    simp only [NN]
    split_ifs
    · exact h.lift w hw
    · rw [P_act]; exact ih

/-- the angles of the heights -/
noncomputable def al (M : ℕ) (k : ℕ) : ℝ := (2 * k + 1) * Real.pi / M

theorem al_pos {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : 0 < al M k := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  unfold al; have := Real.pi_pos; positivity

theorem al_lt {n k : ℕ} (hk : k ≤ n) : al (4 * n + 4) k < Real.pi / 2 := by
  have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have := Real.pi_pos
  unfold al; push_cast
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith

theorem st_al {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : st M k < al M k ∧ al M k < st M (k + 1) := by
  have : (0 : ℝ) < M := by exact_mod_cast hM
  have := Real.pi_pos
  unfold al st; push_cast
  exact ⟨div_lt_div_of_pos_right (by nlinarith) (by assumption), div_lt_div_of_pos_right (by nlinarith) (by assumption)⟩

theorem st_half (n : ℕ) : st (4 * n + 4) n < Real.pi / 2 := (st_al (by omega) n).1.trans (al_lt le_rfl)

theorem not_slot {n k : ℕ} {φ : ℝ} (h : Real.sin φ = Real.sin (al (4 * n + 4) k)) (j : ℤ) : φ ≠ st (4 * n + 4) j := by
  rintro rfl
  have hM : ((4 * n + 4 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpi := Real.pi_pos.ne'
  obtain ⟨m, hm⟩ := Real.sin_eq_sin_iff.mp h
  unfold al st at hm
  have key : ∀ x y : ℝ, x * Real.pi / ((4 * n + 4 : ℕ) : ℝ) = y * Real.pi / ((4 * n + 4 : ℕ) : ℝ) → x = y := fun x y e => by
    have := mul_right_cancel₀ (inv_ne_zero hM) (by simpa only [div_eq_mul_inv] using e)
    exact mul_right_cancel₀ hpi this
  rcases hm with hm | hm
  · have e1 : (2 * (k : ℝ) + 1) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) = (2 * m * ((4 * n + 4 : ℕ) : ℝ) + 2 * j) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) := by
      rw [hm]; field_simp
    have e2 := key _ _ e1
    have e3 : (2 * (k : ℤ) + 1) = 2 * m * ((4 * n + 4 : ℕ) : ℤ) + 2 * j := by exact_mod_cast e2
    have e4 : (2 * (k : ℤ) + 1) = 2 * (m * ((4 * n + 4 : ℕ) : ℤ) + j) := by rw [e3]; ring
    omega
  · have e1 : (2 * (k : ℝ) + 1) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) = ((2 * m + 1) * ((4 * n + 4 : ℕ) : ℝ) - 2 * j) * Real.pi / ((4 * n + 4 : ℕ) : ℝ) := by
      rw [hm]; field_simp
    have e2 := key _ _ e1
    have e3 : (2 * (k : ℤ) + 1) = (2 * m + 1) * ((4 * n + 4 : ℕ) : ℤ) - 2 * j := by exact_mod_cast e2
    have e4 : (2 * (k : ℤ) + 1) = 2 * ((2 * m + 1) * (2 * n + 2) - j) := by rw [e3]; push_cast; ring
    omega

/-- the element of the line at the height `sin (al (n-m))` -/
theorem web_Om {n : ℕ} {a : ℤ → W} {p : σ → ℂ} {f : ℂ → σ → ℂ} (h : D.WL (4 * n + 4) a p f) (hp : D.Rts (4 * n + 4) p)
    (ha : ∀ j : ℤ, (n : ℤ) < j → st (4 * n + 4) j < Real.pi → a j = 1) {m : ℕ} (hm : m ≤ n) :
    D.Free p 0 (Real.sin (al (4 * n + 4) (n - m))) ∧ D.Om p 0 (Real.sin (al (4 * n + 4) (n - m))) (AA n a m) := by
  have hM : 1 ≤ 4 * n + 4 := by omega
  have hpi := Real.pi_pos
  set k := n - m with hk
  have hkn : ((n : ℤ) - m) = (k : ℤ) := by omega
  set M := 4 * n + 4 with hMdef
  set α := al M k with hα
  have a0 : 0 < α := al_pos hM k
  have a1 : α < Real.pi / 2 := al_lt (by omega)
  have a2 := st_al hM k
  set y := Real.sin α with hy
  have hy0 : 0 < y := Real.sin_pos_of_pos_of_lt_pi a0 (by linarith)
  have pt1 : ∀ s ∈ Ln 0 y, s.im = y := fun s hs => by have hs : Yc 0 s = y := hs; simpa [Yc] using hs
  have ptX : ∀ s : ℂ, Xc 0 s = s.re := fun s => by simp [Xc]
  have ne0 : ∀ s : ℂ, s.im = y → s ≠ 0 := fun s hs h0 => by rw [h0] at hs; simp at hs; linarith
  have arg1 : ∀ s : ℂ, s.im = y → 0 < s.arg ∧ s.arg < Real.pi := fun s hs => by
    have h1 : 0 ≤ s.arg := Complex.arg_nonneg_iff.mpr (by linarith)
    have h2 := Complex.arg_le_pi s
    refine ⟨lt_of_le_of_ne h1 fun h3 => ?_, lt_of_le_of_ne h2 fun h3 => ?_⟩
    · have := Complex.arg_eq_zero_iff.mp h3.symm; linarith [this.2]
    · have := Complex.arg_eq_pi_iff.mp h3; linarith [this.2]
  have sin1 : ∀ s : ℂ, s.im = y → ‖s‖ * Real.sin s.arg = y := fun s hs => by rw [Complex.norm_mul_sin_arg, hs]
  have re1 : ∀ s : ℂ, (Complex.log s).re = Real.log ‖s‖ := Complex.log_re
  have im1 : ∀ s : ℂ, (Complex.log s).im = s.arg := Complex.log_im
  have big : ∀ s : ℂ, s.im = y → Real.sin s.arg < y → 0 < (Complex.log s).re := fun s hs h1 => by
    rw [re1]; apply Real.log_pos
    by_contra hc
    push Not at hc
    have h2 := sin1 s hs
    have h3 := Real.sin_pos_of_pos_of_lt_pi (arg1 s hs).1 (arg1 s hs).2
    nlinarith
  have small : ∀ s : ℂ, s.im = y → y < Real.sin s.arg → (Complex.log s).re < 0 := fun s hs h1 => by
    rw [re1]
    refine Real.log_neg (norm_pos_iff.mpr (ne0 s hs)) ?_
    by_contra hc
    push Not at hc
    have h2 := sin1 s hs
    have h3 := Real.sin_pos_of_pos_of_lt_pi (arg1 s hs).1 (arg1 s hs).2
    nlinarith
  have c1 : ∀ s : ℂ, s.im = y → s.arg < st M (k + 1) → 0 < (Complex.log s).re ∨ ∀ j, s.arg ≠ st M j := fun s hs h1 => by
    by_contra hc
    push Not at hc
    obtain ⟨h2, j, hj⟩ := hc
    have h3 : j ≤ k := by
      by_contra h4
      rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr (not_le.mp h4)) with h5 | h5
      · rw [hj, ← h5] at h1; exact lt_irrefl _ h1
      · have := st_lt hM h5; linarith
    have h4 : st M j ≤ st M k := by
      rcases eq_or_lt_of_le h3 with h5 | h5
      · rw [h5]
      · exact (st_lt hM h5).le
    have h5 : s.arg < α := by rw [hj]; linarith [a2.1]
    exact absurd (big s hs (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [(arg1 s hs).1]) a1.le h5)) (not_lt.mpr h2)
  have c2 : ∀ s : ℂ, s.im = y → st M (k + 1) ≤ s.arg → s.arg ≤ st M n → (Complex.log s).re < 0 := fun s hs h1 h2 =>
    small s hs (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (h2.trans (st_half n).le) (a2.2.trans_le h1))
  have c3 : ∀ s : ℂ, s.im = y → (Complex.log s).re ≠ 0 ∨ ∀ j, s.arg ≠ st M j := fun s hs => by
    by_cases h1 : (Complex.log s).re = 0
    · right
      have h2 : ‖s‖ = 1 := by
        rw [re1] at h1
        exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.mpr (ne0 s hs)) h1
      have h3 := sin1 s hs
      rw [h2, one_mul] at h3
      exact not_slot h3
    · exact Or.inl h1
  have hL : D.LiftOn (Ln 0 y) (D.ql p) (fun s => D.NN M n a f m (Complex.log s)) := by
    constructor
    · intro s hs
      have hs' := pt1 s hs
      have h1 : ContinuousAt (D.NN M n a f m) (Complex.log s) := by
        refine NN_cont hM h ha m _ ?_ ?_ ?_ ?_
        · rw [im1]; exact (arg1 s hs').2
        · rw [im1, hkn]; exact c1 s hs'
        · rw [im1, hkn]; exact fun h1 h2 => Or.inl (c2 s hs' h1 h2)
        · rw [im1]; exact fun _ => c3 s hs'
      have h2 : ContinuousAt Complex.log s := continuousAt_clog (Or.inr (by rw [hs']; exact hy0.ne'))
      exact (ContinuousAt.comp (g := D.NN M n a f m) h1 h2).continuousWithinAt
    · intro s hs
      have hs' := pt1 s hs
      rw [NN_P h m (by rw [im1]; exact c3 s hs'), qe, Complex.exp_log (ne0 s hs')]; rfl
  refine ⟨fun s hs => ?_, 0, f, Real.exp 0, _, h.ch hM hp, le_rfl, hL, fun s hs hX => ?_, fun s hs hX => ?_⟩
  · have hs' := pt1 s hs
    have := qe_Q hM hp (w := Complex.log s) (by rw [im1]; exact c3 s hs')
    rwa [qe, Complex.exp_log (ne0 s hs')] at this
  · have hs' := pt1 s hs
    rw [ptX, Real.exp_zero] at hX
    have h1 : lm 0 s = Complex.log s := by simp [lm]
    rw [h1]
    refine NN_low m ?_
    rw [im1, hkn]
    have h2 : s.arg < Real.pi / 2 := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith)))).2
    have h3 : 1 < ‖s‖ := hX.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm s))
    have h4 := sin1 s hs'
    have h5 : Real.sin s.arg < y := by
      have h6 := Real.sin_pos_of_pos_of_lt_pi (arg1 s hs').1 (arg1 s hs').2
      nlinarith
    refine lt_trans ?_ a2.2
    by_contra hc
    exact absurd h5 (not_lt.mpr (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2.le (not_lt.mp hc)))
  · have hs' := pt1 s hs
    rw [ptX, Real.exp_zero] at hX
    have h2 : Real.pi / 2 < s.arg := by
      by_contra hc
      have h3 : 0 ≤ Real.cos s.arg := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [(arg1 s hs').1]) (not_lt.mp hc)
      have h4 := Complex.norm_mul_cos_arg s
      have := mul_nonneg (norm_nonneg s) h3
      linarith
    beta_reduce
    rw [NN_high hM m (by rw [im1]; exact (st_half n).trans h2)]
    congr 2
    have h3 : 0 < Xc (0 + Real.pi) s := by rw [Xc_pi, ptX]; linarith
    refine log_eq (by rw [lm_exp _ (ne0 s hs'), Complex.exp_log (ne0 s hs')]) ?_
    have h4 := abs_lt.mp (lm_im h3)
    have h5 := arg1 s hs'
    rw [im1, abs_lt]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- a factorization with additive ranks is realized by a base point: the elements of `n+1` parallel lines -/
theorem web_lines (hBG : BGSplit) {n : ℕ} (r : Fin n → W) (hr : ∑ i, D.cod (r i) = Fintype.card σ) (hc : (List.ofFn r).prod = D.c) :
    ∃ (p : σ → ℂ) (t : Fin (n + 1) → ℝ) (w : Fin (n + 1) → W), StrictAnti t ∧ (∀ i, D.Free p 0 (t i) ∧ D.Om p 0 (t i) (w i)) ∧ w 0 = 1 ∧ ∀ i : Fin n, w i.succ = (r i)⁻¹ * w i.castSucc := by
  have hM : 1 ≤ n + (3 * n + 4) := by omega
  let Y : Fin (n + (3 * n + 4)) → W := Fin.append (fun j => r (Fin.rev j)) (fun _ => 1)
  have hY1 : ∀ j : Fin n, Y (Fin.castAdd _ j) = r (Fin.rev j) := fun j => by simp [Y]
  have hY2 : ∀ j, Y (Fin.natAdd n j) = 1 := fun j => by simp [Y]
  have hrp : rp Y = D.c := by
    rw [rp]
    have e1 : List.ofFn Y = List.ofFn (fun j => r (Fin.rev j)) ++ List.ofFn (fun _ : Fin (3 * n + 4) => (1 : W)) := List.ofFn_fin_append _ _
    have e2 : (List.ofFn (fun j => r (Fin.rev j))) = (List.ofFn r).reverse := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [Fin.rev]; congr 1; ext; simp; omega
    rw [e1, e2, List.reverse_append, List.reverse_reverse, List.prod_append, hc]
    simp
  have hlen : D.cod (pr (D.lab hM Y) (n + (3 * n + 4)) * D.c) + ∑ i ∈ Finset.range (n + (3 * n + 4)), D.cod (D.lab hM Y (i + 1)) = Fintype.card σ := by
    rw [pr_lab, sum_lab, hrp, inv_mul_cancel, cod_one, Fin.sum_univ_add]
    simp only [hY1, hY2, cod_one]
    have e3 : ∑ j : Fin n, D.cod (r (Fin.rev j)) = Fintype.card σ := by rw [← hr]; exact Equiv.sum_comp Fin.revPerm (fun j => D.cod (r j))
    rw [e3]; simp
  obtain ⟨p, f, hf, hp⟩ := sur hBG hM (D.lab_per hM Y) hlen
  set a := D.lab hM Y with ha
  have ha1 : ∀ j : Fin n, a ((j : ℕ) + 1) = (r (Fin.rev j))⁻¹ := fun j => by
    have := D.lab_succ hM Y (Fin.castAdd _ j)
    rw [hY1] at this; simpa using this
  have hMM : n + (3 * n + 4) = 4 * n + 4 := by ring
  have ha2 : ∀ j : ℤ, (n : ℤ) < j → st (n + (3 * n + 4)) j < Real.pi → a j = 1 := by
    intro j h1 h2
    have h3 : j < n + (3 * n + 4) := by
      by_contra hc
      push Not at hc
      have h4 : (0 : ℝ) < ((n + (3 * n + 4) : ℕ) : ℝ) := by positivity
      have h5 : ((n + (3 * n + 4) : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hc
      rw [st, div_lt_iff₀ h4] at h2
      nlinarith [Real.pi_pos]
    have := D.lab_succ hM Y (Fin.natAdd n ⟨(j - 1 - n).toNat, by omega⟩)
    rw [hY2] at this
    rw [inv_one] at this
    rw [ha, ← this]; congr 1; simp; omega
  clear_value a
  clear hlen hrp ha hY1 hY2 hM
  rw [hMM] at hf hp ha2
  have key := fun i : Fin (n + 1) => web_Om hf hp ha2 (m := i) (by omega)
  have ht : StrictAnti fun i : Fin (n + 1) => Real.sin (al (4 * n + 4) (n - (i : ℕ))) := by
    intro i j hij
    refine Real.sin_lt_sin_of_lt_of_le_pi_div_two ?_ (al_lt (by omega)).le ?_
    · linarith [al_pos (show 1 ≤ 4 * n + 4 by omega) (n - (j : ℕ)), Real.pi_pos]
    · have h1 : ((n - (j : ℕ) : ℕ) : ℝ) < ((n - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by have := Fin.lt_def.mp hij; omega : n - (j : ℕ) < n - (i : ℕ))
      have := Real.pi_pos
      unfold al; gcongr
  have hAA : ∀ i : Fin n, AA n a ((i : ℕ) + 1) = (r i)⁻¹ * AA n a i := fun i => by
    rw [AA]
    have h1 := ha1 (Fin.rev i)
    rw [Fin.rev_rev] at h1
    rw [← h1]; congr 2; rw [Fin.val_rev]; omega
  exact ⟨p, _, fun i => AA n a (i : ℕ), ht, key, rfl, fun i => by beta_reduce; rw [Fin.val_castSucc, Fin.val_succ, hAA]⟩

/-- each factorization in `n` elements of rank 1 is the tuple of a good base point -/
theorem web_tup (hBG : BGSplit) {n : ℕ} (hn : n = Fintype.card σ) (r : Fin n → W) (hr : ∀ i, D.cod (r i) = 1) (hc : (List.ofFn r).prod = D.c) :
    ∃ p, D.Good p ∧ D.Cl p (List.ofFn r) := by
  obtain ⟨p, t, w, ht, key, -, hw⟩ := web_lines hBG r (by simp [hr, hn]) hc
  have hne : ∀ i : Fin n, w i.castSucc ≠ w i.succ := fun i he => by
    rw [hw] at he
    have h1 : (r i)⁻¹ = 1 := right_eq_mul.mp he
    have h2 := hr i
    rw [inv_eq_one.mp h1, cod_one] at h2; exact absurd h2 (by norm_num)
  obtain ⟨L, h1, h2, h3⟩ := recog hn ht (fun i => (key i).1) (fun i => (key i).2) hne
  have h4 : L.map (D.rho p 0) = List.ofFn r := by
    rw [h3]; congr 1; funext i
    rw [hw]; group
  refine ⟨p, ⟨L.toFinset, by rw [List.toFinset_card_of_nodup h1.nodup, h2, hn], fun s hs => (h1.2 s).mp (by simpa using hs)⟩, ?_⟩
  obtain ⟨θ, L', b1, b2, b3⟩ := Srt_ex' (D := D) p Real.pi_pos (by linarith)
  exact ⟨θ, L', b1, b2, b3, by rw [← h4]; exact cmp b1 (by linarith) h1 b3⟩

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder Classical

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

theorem cod_rest (L : List ℂ) (Q : ℂ → Prop) (g : ℂ → W) (h : ∀ x ∈ L, D.cod (g x) ≤ 1) :
    D.cod (((L.filter fun x => decide (Q x)).map g).prod⁻¹ * (L.map g).prod) + (L.filter fun x => decide (Q x)).length ≤ L.length := by
  induction L with
  | nil => simp [cod_one]
  | cons x L ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x (by simp)
    by_cases hQ : Q x
    · rw [List.filter_cons_of_pos (by simpa using hQ), List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, List.length_cons]
      have e : (g x * ((L.filter fun x => decide (Q x)).map g).prod)⁻¹ * (g x * (L.map g).prod) = ((L.filter fun x => decide (Q x)).map g).prod⁻¹ * (L.map g).prod := by group
      rw [e]; omega
    · rw [List.filter_cons_of_neg (by simpa using hQ), List.map_cons, List.prod_cons, List.length_cons]
      set S := ((L.filter fun x => decide (Q x)).map g).prod
      have e : S⁻¹ * (g x * (L.map g).prod) = (S⁻¹ * g x * (S⁻¹)⁻¹) * (S⁻¹ * (L.map g).prod) := by group
      have := D.cod_mul (S⁻¹ * g x * (S⁻¹)⁻¹) (S⁻¹ * (L.map g).prod)
      rw [← e, cod_conj] at this
      omega

/-- `c` is a product of `n` elements of rank 1 -/
theorem c_fact (hBG : BGSplit) : ∃ r : Fin (Fintype.card σ) → W, (∀ i, D.cod (r i) = 1) ∧ (List.ofFn r).prod = D.c := by
  by_contra hcon
  push Not at hcon
  have h1 := red_count (D := D) hBG
  have h2 : cT (fun g => D.cod g = 1) (Fintype.card σ) (Fintype.card σ) D.c = 0 := by
    refine Finset.sum_eq_zero fun y _ => if_neg ?_
    rintro ⟨h3, h4, h5⟩
    have h6 : ∀ i, D.cod (y i) = 1 := by
      intro i
      refine (h3 i).resolve_left fun h7 => ?_
      have h8 : sz y < Fintype.card σ := by
        rw [sz]
        calc ∑ i, (if y i = 1 then 0 else 1) < ∑ _i : Fin (Fintype.card σ), 1 := Finset.sum_lt_sum (fun i _ => by split_ifs <;> omega) ⟨i, Finset.mem_univ _, by rw [if_pos h7]; omega⟩
          _ = Fintype.card σ := by simp
      omega
    refine hcon (fun i => y (Fin.rev i)) (fun i => h6 _) ?_
    rw [← h5, rp]; congr 1
    refine List.ext_getElem (by simp) fun i a1 a2 => ?_
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
    congr 1; apply Fin.ext
    simp only [List.length_ofFn, Fin.val_rev]; omega
  rw [h2, zero_mul] at h1
  exact (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ D.h_pos.ne')) h1.symm

theorem good_ex (hBG : BGSplit) : ∃ z, D.Good z := by
  obtain ⟨r, h1, h2⟩ := c_fact (D := D) hBG
  obtain ⟨p, hp, -⟩ := web_tup hBG rfl r h1 h2
  exact ⟨p, hp⟩

/-- the good points are dense -/
theorem good_dense (hBG : BGSplit) (p : σ → ℂ) {N : Set (σ → ℂ)} (hN : N ∈ 𝓝 p) : ∃ z ∈ N, D.Good z := by
  obtain ⟨z1, h1⟩ := good_ex (D := D) hBG
  have hf := bad_finite (v := p - z1) h1
  have hc : Continuous fun t : ℂ => z1 + t • (p - z1) := by fun_prop
  have e1 : z1 + (1 : ℂ) • (p - z1) = p := by rw [one_smul]; abel
  have h2 : ∀ᶠ t in 𝓝[≠] (1 : ℂ), z1 + t • (p - z1) ∈ N := (hc.tendsto 1).eventually (by rw [e1]; exact hN) |>.filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ t in 𝓝[≠] (1 : ℂ), D.Good (z1 + t • (p - z1)) := by
    have h4 : {t : ℂ | ¬ D.Good (z1 + t • (p - z1))}ᶜ ∈ 𝓝[≠] (1 : ℂ) := by
      have h5 : ({t : ℂ | ¬ D.Good (z1 + t • (p - z1))} \ {1})ᶜ ∈ 𝓝 (1 : ℂ) := (hf.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h5, self_mem_nhdsWithin] with t a1 a2
      exact fun a3 => a1 ⟨a3, a2⟩
    filter_upwards [h4] with t ht
    by_contra h5; exact ht h5
  obtain ⟨t, a1, a2⟩ := (h2.and h3).exists
  exact ⟨_, a1, a2⟩

/-- a factor with additive ranks is a product of as many elements of rank 1 as its rank -/
theorem rank_len (hBG : BGSplit) {w : W} (h : D.cod w + D.cod (w⁻¹ * D.c) = Fintype.card σ) : ∃ l : List W, (∀ x ∈ l, D.cod x = 1) ∧ l.length = D.cod w ∧ l.prod = w := by
  obtain ⟨p, t, u, -, key, h0, hu⟩ := web_lines (D := D) hBG (n := 2) ![w, w⁻¹ * D.c] (by rw [Fin.sum_univ_two]; exact h) (by simp [List.ofFn_succ])
  have hu1 : u 1 = w⁻¹ := by
    have := hu 0
    rw [show (Fin.succ (0 : Fin 2)) = 1 from rfl, show (Fin.castSucc (0 : Fin 2)) = 0 from rfl, h0] at this
    simpa using this
  obtain ⟨hF, hO⟩ := key 1
  rw [hu1] at hO
  obtain ⟨w', hw'⟩ := Om_near hF
  have e1 : w' = w⁻¹ := (hw'.self_of_nhds.2).uniq hO hF
  rw [e1] at hw'
  obtain ⟨z, hz, hg⟩ := good_dense (D := D) hBG p hw'
  obtain ⟨θ, L, a1, a2, a3⟩ := Srt_ex' (D := D) z Real.pi_pos (by linarith)
  have h1 := prodY a1 (by linarith) hz.2 hz.1 a3
  rw [inv_inv] at h1
  have hc1 := rho_refl a3 (hg.len a3)
  have h2 := cod_rest (D := D) L (fun r => t 1 < Yc 0 r) (D.rho z θ) (fun x hx => (hc1 x hx).le)
  rw [← h1, rho_prod a3, hg.len a3] at h2
  set l := (L.filter fun r => decide (t 1 < Yc 0 r)).map (D.rho z θ) with hl
  have h3 : ∀ x ∈ l, D.cod x = 1 := fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hc1 s (List.mem_of_mem_filter hs)
  have h4 := cod_list (D := D) l
  have h5 : (l.map D.cod).sum = l.length := by
    rw [List.map_congr_left (g := fun _ => 1) h3]; simp
  rw [h5, ← h1] at h4
  have h6 : l.length = (L.filter fun r => decide (t 1 < Yc 0 r)).length := by rw [hl, List.length_map]
  exact ⟨l, h3, by omega, h1.symm⟩

end CDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace CDat

open Rp

variable {W : Type} [Group W] [Fintype W] {D : CDat σ W}

/-- each factor of a rank-additive factorization of `c` is a product of as many elements of rank 1 as its rank -/
theorem factor_len (hBG : BGSplit) {L : List W} (hL : L.prod = D.c) (h : (L.map D.cod).sum = Fintype.card σ) :
    ∀ v ∈ L, ∃ l : List W, (∀ x ∈ l, D.cod x = 1) ∧ l.length = D.cod v ∧ l.prod = v := by
  intro v hv
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hv
  rw [List.prod_append, List.prod_cons] at hL
  rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h
  have h1 := cod_list (D := D) A
  have h2 := cod_list (D := D) B
  have e1 : (A.prod * v * A.prod⁻¹)⁻¹ * D.c = A.prod * B.prod := by rw [← hL]; group
  have h3 := D.cod_mul A.prod B.prod
  have h4 := D.cod_mul (A.prod * v * A.prod⁻¹) (A.prod * B.prod)
  have e2 : A.prod * v * A.prod⁻¹ * (A.prod * B.prod) = D.c := by rw [← hL]; group
  rw [e2, D.cod_c, cod_conj] at h4
  obtain ⟨l, a1, a2, a3⟩ := rank_len (D := D) hBG (w := A.prod * v * A.prod⁻¹) (by rw [e1, cod_conj]; omega)
  have hp : ∀ l : List W, (l.map fun x => A.prod⁻¹ * x * A.prod).prod = A.prod⁻¹ * l.prod * A.prod := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; group
  refine ⟨l.map fun x => A.prod⁻¹ * x * A.prod, fun x hx => ?_, by rw [List.length_map, a2, cod_conj], ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := D.cod_conj A.prod⁻¹ y
    rw [inv_inv] at this; rw [this]; exact a1 y hy
  · rw [hp, a3]; group

end CDat

end NCL.CRG

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a braid (Hurwitz) move: `(…, a, b, …) ↦ (…, a b a⁻¹, a, …)` -/
def BraidMove {G : Type} [Group G] (l l' : List G) : Prop :=
  ∃ (l1 : List G) (a b : G) (l2 : List G), l = l1 ++ a :: b :: l2 ∧ l' = l1 ++ (a * b * a⁻¹) :: a :: l2

/-- the orbits of the braid group: the equivalence relation generated by the moves -/
def BraidEq {G : Type} [Group G] : List G → List G → Prop := Relation.EqvGen BraidMove

/-- the reflection length (`⊤` for an element that is not a product of reflections) -/
noncomputable def rlen (w : W) : ℕ∞ := ⨅ l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = w}, (l.1.length : ℕ∞)

theorem rlen_le {w : W} {l : List W} (h1 : ∀ x ∈ l, IsRefl x) (h2 : l.prod = w) : rlen w ≤ l.length := iInf_le (fun l : {l : List W // (∀ x ∈ l, IsRefl x) ∧ l.prod = w} => (l.1.length : ℕ∞)) ⟨l, h1, h2⟩

theorem rank_inv [Finite W] (w : W) : (1 - mat w⁻¹).rank = (1 - mat w).rank := by
  have h1 : mat w⁻¹ * mat w = 1 := by
    change (((w⁻¹ * w : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [inv_mul_cancel]; rfl
  have h2 : mat w * mat w⁻¹ = 1 := by
    change (((w * w⁻¹ : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
    rw [mul_inv_cancel]; rfl
  have h3 : IsUnit (-mat w⁻¹).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact ⟨⟨-mat w⁻¹, -mat w, by simp [h1], by simp [h2]⟩, rfl⟩
  have h4 : 1 - mat w⁻¹ = (-mat w⁻¹) * (1 - mat w) := by rw [mul_sub, mul_one, neg_mul, h1]; abel
  rw [h4, Matrix.rank_mul_eq_right_of_isUnit_det _ _ h3]

theorem rlen_inv_le [Finite W] (w : W) : rlen w⁻¹ ≤ rlen w := by
  refine le_iInf fun l => ?_
  have := rlen_le (w := w⁻¹) (l := (l.1.map fun x => x⁻¹).reverse) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    rw [IsRefl, rank_inv]; exact l.2.1 y hy) (by rw [← List.prod_inv_reverse, l.2.2])
  simpa using this

theorem rlen_inv [Finite W] (w : W) : rlen w⁻¹ = rlen w := le_antisymm (rlen_inv_le w) (by have := rlen_inv_le w⁻¹; rwa [inv_inv] at this)

/-- additive lengths are the same as additive ranks for the factorizations of `c` -/
theorem rlen_add (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))) {k : ℕ} {v : Fin k → W}
    (hv : (List.ofFn v).prod = c) : ∑ i, rlen (v i) = n ↔ ∑ i, (1 - mat (v i)).rank = n := by
  classical
  haveI := hW.finite
  haveI := Fintype.ofFinite W
  obtain ⟨D, hDh, hDc, hR⟩ := exists_datum hW hD hc
  have low : ∀ w : W, ((1 - mat w).rank : ℕ∞) ≤ rlen w := fun w => le_iInf fun l => by
    have h3 := CDat.cod_list (D := D) l.1
    rw [l.2.2, cod_rank hR, List.map_congr_left (g := fun _ => 1) (fun x hx => (cod_rank hR x).trans (l.2.1 x hx))] at h3
    exact_mod_cast (by simpa using h3)
  have sum1 : ((List.ofFn v).map D.cod).sum = ∑ i, (1 - mat (v i)).rank := by
    rw [List.map_ofFn, List.sum_ofFn]; exact Finset.sum_congr rfl fun i _ => cod_rank hR _
  have h1 : n ≤ ∑ i, (1 - mat (v i)).rank := by
    have h3 := CDat.cod_list (D := D) (List.ofFn v)
    rwa [hv, ← hDc, D.cod_c, Fintype.card_fin, sum1] at h3
  constructor
  · intro h2
    refine le_antisymm ?_ h1
    have h3 : ((∑ i, (1 - mat (v i)).rank : ℕ) : ℕ∞) ≤ n := by
      rw [← h2, Nat.cast_sum]; exact Finset.sum_le_sum fun i _ => low _
    exact_mod_cast h3
  · intro h2
    have h3 := CDat.factor_len (D := D) bgSplit (L := List.ofFn v) (hv.trans hDc.symm) (by rw [sum1, h2, Fintype.card_fin])
    have h4 : ∀ i, rlen (v i) = ((1 - mat (v i)).rank : ℕ∞) := fun i => by
      refine le_antisymm ?_ (low _)
      obtain ⟨l, a1, a2, a3⟩ := h3 (v i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      have := rlen_le (fun x hx => (cod_rank hR x).symm.trans (a1 x hx)) a3
      rwa [a2, cod_rank hR] at this
    rw [Finset.sum_congr rfl fun i _ => h4 i, ← Nat.cast_sum, h2]

/-- the same for an element that is regular for the inverse root of unity -/
theorem rlen_add' (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) {k : ℕ} {v : Fin k → W}
    (hv : (List.ofFn v).prod = c) : ∑ i, rlen (v i) = n ↔ ∑ i, (1 - mat (v i)).rank = n := by
  haveI := hW.finite
  have h1 : IsRegFor W c⁻¹ (Complex.exp (2 * Real.pi * Complex.I / h)) := by
    obtain ⟨x, h2, h3⟩ := hc
    refine ⟨x, h2, ?_⟩
    have h4 : mat c⁻¹ * mat c = 1 := by
      change (((c⁻¹ * c : W) : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1
      rw [inv_mul_cancel]; rfl
    have h5 : mat c⁻¹ *ᵥ (mat c *ᵥ x) = x := by rw [mulVec_mulVec, h4, one_mulVec]
    rw [h3, mulVec_smul] at h5
    rw [← h5, smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul, h5]
  have h2 := rlen_add hW hD h1 (v := fun i => (v (Fin.rev i))⁻¹) (by
    have e : (List.ofFn fun i => (v (Fin.rev i))⁻¹) = ((List.ofFn v).map fun x => x⁻¹).reverse := by
      rw [List.map_ofFn, rev_ofFn]; rfl
    rw [e, ← List.prod_inv_reverse, hv])
  simp only [rlen_inv, rank_inv] at h2
  have e1 : ∑ i, rlen (v (Fin.rev i)) = ∑ i, rlen (v i) := Equiv.sum_comp Fin.revPerm fun i => rlen (v i)
  have e2 : ∑ i, (1 - mat (v (Fin.rev i))).rank = ∑ i, (1 - mat (v i)).rank := Equiv.sum_comp Fin.revPerm fun i => (1 - mat (v i)).rank
  rwa [e1, e2] at h2

/-- the parking functions with the reflection length, as in the source -/
def LPark (c : W) (k : ℕ) : Set (Set W × (Fin (k + 1) → W)) :=
  {a | (∃ u, a.1 = cosetFix u (a.2 0)) ∧ (List.ofFn a.2).prod = c ∧ ∑ i, rlen (a.2 i) = n}

theorem LPark_eq (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (k : ℕ) : LPark c k = RPark c k := by
  ext a
  exact and_congr_right fun _ => and_congr_right fun h1 => rlen_add' hW hD hc h1

/-- **Theorem B (2)** with reflection lengths -/
theorem parking_len (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) {c : W} (hc : IsRegFor W c (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹) (m : ℕ)
    {θ' : Fin n → MvPolynomial (Fin n) ℂ} (hθ' : IsGoodMap W ((m + 1) * h + 1) θ') :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ') (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ', mat w *ᵥ x ∈ VT θ' ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ', om (m + 1) h • x ∈ VT θ' ∧ Φ (om (m + 1) h • x) = Rgen c (Φ x)) := by
  rw [LPark_eq hW hD hc]; exact parking_all hW hh hD hc m hθ'

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace NCAut

/-- an isomorphism of subfields extends to algebraically closed fields of the same uncountable cardinality -/
theorem ext_iso (K E F : Type) [Field K] [Countable K] [Field E] [Field F] [IsAlgClosed E] [IsAlgClosed F] [Algebra K E] [Algebra K F]
    (hE : Cardinal.aleph0 < Cardinal.mk E) (hEF : Cardinal.mk E = Cardinal.mk F) : ∃ τ : E ≃+* F, ∀ k, τ (algebraMap K E k) = algebraMap K F k := by
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' K E
  obtain ⟨κ, w, hw⟩ := exists_isTranscendenceBasis' K F
  have hK : Cardinal.mk K ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have c1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt v hv hK hE
  have c2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt w hw hK (hEF ▸ hE)
  simp only [Cardinal.lift_id] at c1 c2
  obtain ⟨e⟩ := Cardinal.eq.mp (c1.symm.trans (hEF.trans c2))
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let e' : Algebra.adjoin K (Set.range v) ≃ₐ[K] Algebra.adjoin K (Set.range w) := (hv.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv K e)).trans hw.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv E F e'.toRingEquiv, fun k => ?_⟩
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap E F e'.toRingEquiv (algebraMap K _ k)
  have h2 : e'.toRingEquiv (algebraMap K _ k) = algebraMap K _ k := e'.commutes k
  rw [h2] at h1; exact h1

/-- two primitive roots of unity of the same order are related by a field automorphism -/
theorem exists_aut {N : ℕ} (hN : 0 < N) {ω lam : ℂ} (h1 : IsPrimitiveRoot ω N) (h2 : IsPrimitiveRoot lam N) : ∃ τ : ℂ ≃+* ℂ, τ ω = lam := by
  haveI : Fact (Irreducible (Polynomial.cyclotomic N ℚ)) := ⟨Polynomial.cyclotomic.irreducible_rat hN⟩
  have hr : ∀ {x : ℂ}, IsPrimitiveRoot x N → Polynomial.eval₂ (algebraMap ℚ ℂ) x (Polynomial.cyclotomic N ℚ) = 0 := fun {x} hx => by
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hx.isRoot_cyclotomic hN
  let K := AdjoinRoot (Polynomial.cyclotomic N ℚ)
  let i1 : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) ω (hr h1)
  let i2 : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) lam (hr h2)
  haveI : Countable K := by
    have hs : Function.Surjective (AdjoinRoot.mk (Polynomial.cyclotomic N ℚ)) := AdjoinRoot.mk_surjective
    haveI : Countable (Polynomial ℚ) := by
      rw [← Cardinal.mk_le_aleph0_iff]
      exact (Polynomial.cardinalMk_le_max).trans (by simp)
    exact hs.countable
  have hc : Cardinal.aleph0 < Cardinal.mk ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨τ, hτ⟩ := @ext_iso K ℂ ℂ _ _ _ _ _ _ i1.toAlgebra i2.toAlgebra hc rfl
  refine ⟨τ, ?_⟩
  have h3 := hτ (AdjoinRoot.root _)
  have e1 : (@algebraMap K ℂ _ _ i1.toAlgebra) (AdjoinRoot.root _) = ω := AdjoinRoot.lift_root (hr h1)
  have e2 : (@algebraMap K ℂ _ _ i2.toAlgebra) (AdjoinRoot.root _) = lam := AdjoinRoot.lift_root (hr h2)
  rw [e1, e2] at h3; exact h3

end NCAut

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ}

section transport

variable (τ : ℂ ≃+* ℂ)

/-- coordinatewise -/
def tv (x : Fin n → ℂ) : Fin n → ℂ := fun i => τ (x i)

theorem tv_symm (x : Fin n → ℂ) : tv τ (tv τ.symm x) = x := funext fun i => τ.apply_symm_apply _

theorem symm_tv (x : Fin n → ℂ) : tv τ.symm (tv τ x) = x := funext fun i => τ.symm_apply_apply _

theorem tv_add (x y : Fin n → ℂ) : tv τ (x + y) = tv τ x + tv τ y := funext fun i => map_add τ _ _

theorem tv_smul (c : ℂ) (x : Fin n → ℂ) : tv τ (c • x) = τ c • tv τ x := funext fun i => map_mul τ _ _

theorem tv_zero : tv τ (0 : Fin n → ℂ) = 0 := funext fun i => map_zero τ

theorem tv_inj {x y : Fin n → ℂ} (h : tv τ x = tv τ y) : x = y := by rw [← symm_tv τ x, h, symm_tv]

theorem tv_mulVec (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : tv τ (A *ᵥ x) = A.map τ *ᵥ tv τ x := by
  funext i; simp only [tv, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

/-- on the coefficients -/
noncomputable def tp (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ := MvPolynomial.map (τ : ℂ →+* ℂ) p

theorem tp_eval (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval (tv τ x) (tp τ p) = τ (eval x p) := by
  rw [tp, eval_map]
  have := (eval₂_comp_left (τ : ℂ →+* ℂ) (RingHom.id ℂ) x p)
  rw [RingHom.comp_id] at this
  exact this.symm

theorem tp_eval' (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (tp τ p) = τ (eval (tv τ.symm x) p) := by rw [← tp_eval, tv_symm]

theorem tp_symm (p : MvPolynomial (Fin n) ℂ) : tp τ (tp τ.symm p) = p := pext fun x => by
  rw [tp_eval', tp_eval', RingEquiv.apply_symm_apply]; congr 1; exact congrArg _ (tv_symm τ x)

theorem rank_le (A : Matrix (Fin n) (Fin n) ℂ) : (A.map τ).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols]
  let b := Module.finBasis ℂ (Submodule.span ℂ (Set.range A.col))
  have h1 : Submodule.span ℂ (Set.range (A.map τ).col) ≤ Submodule.span ℂ (Set.range fun i => tv τ (b i : Fin n → ℂ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h2 := b.sum_repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
    have h3 : (∑ i, b.repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ i • (b i : Fin n → ℂ)) = A.col j := by
      have := congrArg (Submodule.subtype _) h2
      rw [map_sum] at this
      exact this
    have h4 : (A.map τ).col j = ∑ i, τ (b.repr ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩ i) • tv τ (b i : Fin n → ℂ) := by
      funext s
      have := congrArg τ (congrFun h3 s)
      rw [Finset.sum_apply, map_sum] at this
      rw [Finset.sum_apply]
      refine Eq.trans ?_ (this.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
      · rfl
      · rw [Pi.smul_apply, smul_eq_mul, map_mul]; rfl
    rw [h4]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine (Submodule.finrank_mono h1).trans ((finrank_range_le_card _).trans ?_)
  rw [Fintype.card_fin]

theorem rank_map (A : Matrix (Fin n) (Fin n) ℂ) : (A.map τ).rank = A.rank := by
  refine le_antisymm (rank_le τ A) ?_
  have := rank_le τ.symm (A.map τ)
  have e : (A.map τ).map τ.symm = A := by ext i j; simp
  rwa [e] at this

variable {W : Subgroup (GL (Fin n) ℂ)}

variable (W) in
/-- the conjugate group -/
def tW : Subgroup (GL (Fin n) ℂ) := W.map (Matrix.GeneralLinearGroup.map (τ : ℂ →+* ℂ))

theorem glmap_inj : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin n) (τ : ℂ →+* ℂ)) := fun g g' h => by
  ext i j
  have := congrFun (congrFun (congrArg (fun g : GL (Fin n) ℂ => (g : Matrix (Fin n) (Fin n) ℂ)) h) i) j
  exact τ.injective this

variable (W) in
noncomputable def ti : W ≃* tW τ W := W.equivMapOfInjective _ (glmap_inj τ)

theorem ti_mat (w : W) : mat (ti τ W w) = (mat w).map τ := rfl

theorem ti_act (w : W) (x : Fin n → ℂ) : mat (ti τ W w) *ᵥ tv τ x = tv τ (mat w *ᵥ x) := by rw [ti_mat, tv_mulVec]

theorem ti_act' (w : tW τ W) (x : Fin n → ℂ) : mat w *ᵥ x = tv τ (mat ((ti τ W).symm w) *ᵥ tv τ.symm x) := by
  rw [← ti_act, MulEquiv.apply_symm_apply, tv_symm]

theorem ti_refl (w : W) : (1 - mat (ti τ W w)).rank = (1 - mat w).rank := by
  rw [← rank_map τ (1 - mat w), ti_mat]; congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Matrix.one_apply]
  split_ifs <;> simp

theorem t_fin (h : IsFinIrr W) : IsFinIrr (tW τ W) := by
  haveI := h.finite
  refine ⟨Finite.of_equiv W (ti τ W).toEquiv, fun U hU => ?_, ?_⟩
  · let U' : Submodule ℂ (Fin n → ℂ) := ⟨⟨⟨{x | tv τ x ∈ U}, fun {a b} ha hb => by rw [Set.mem_setOf_eq, tv_add]; exact U.add_mem ha hb⟩, by rw [Set.mem_setOf_eq, tv_zero]; exact U.zero_mem⟩,
      fun c x hx => by change tv τ (c • x) ∈ U; rw [tv_smul]; exact U.smul_mem _ hx⟩
    have hm : ∀ x, x ∈ U' ↔ tv τ x ∈ U := fun _ => Iff.rfl
    rcases h.irr U' (fun w x hx => by rw [hm, ← ti_act]; exact hU _ _ hx) with h1 | h1
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h2 : tv τ.symm x ∈ U' := by rw [hm, tv_symm]; exact hx
      rw [h1, Submodule.mem_bot] at h2
      rw [← tv_symm τ x, h2, tv_zero]
    · right
      rw [Submodule.eq_top_iff']
      intro x
      have h2 : tv τ.symm x ∈ U' := by rw [h1]; trivial
      rwa [hm, tv_symm] at h2
  · obtain ⟨w, hw⟩ := h.nontriv
    exact ⟨ti τ W w, fun h1 => hw ((ti τ W).map_eq_one_iff.mp h1)⟩

theorem t_equiv {F : Fin n → MvPolynomial (Fin n) ℂ} (h : IsEquiv W F) : IsEquiv (tW τ W) (fun s => tp τ (F s)) := fun w x => by
  have h1 := h ((ti τ W).symm w) (tv τ.symm x)
  have h2 : tv τ.symm (mat w *ᵥ x) = mat ((ti τ W).symm w) *ᵥ tv τ.symm x := by rw [ti_act', symm_tv]
  have h3 : (fun s => eval x (tp τ (F s))) = tv τ (fun s => eval (tv τ.symm x) (F s)) := funext fun s => tp_eval' τ _ _
  have h4 : (fun s => eval (mat w *ᵥ x) (tp τ (F s))) = tv τ (fun s => eval (tv τ.symm (mat w *ᵥ x)) (F s)) := funext fun s => tp_eval' τ _ _
  rw [h3, h4, h2, h1, ti_act', symm_tv]

theorem t_equiv_symm {F : Fin n → MvPolynomial (Fin n) ℂ} (h : IsEquiv (tW τ W) F) : IsEquiv W (fun s => tp τ.symm (F s)) := fun w x => by
  have h1 := h (ti τ W w) (tv τ x)
  have h3 : ∀ y, (fun s => eval y (tp τ.symm (F s))) = tv τ.symm (fun s => eval (tv τ y) (F s)) := fun y => funext fun s => tp_eval' τ.symm _ _
  rw [h3, h3, ← ti_act, h1]
  apply tv_inj τ
  rw [tv_symm, ← ti_act, tv_symm]

theorem tp_aeval (f : Fin n → MvPolynomial (Fin n) ℂ) (q : MvPolynomial (Fin n) ℂ) : tp τ (aeval f q) = aeval (fun i => tp τ (f i)) (tp τ q) := pext fun x => by
  rw [tp_eval', eval_aeval, eval_aeval, ← tp_eval]
  congr 1; congr 1; funext i; exact (tp_eval' τ _ _).symm

theorem t_dual {h : ℕ} (hD : IsDuality W h) : IsDuality (tW τ W) h := by
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  refine ⟨fun i => tp τ (f i), d, fun j s => tp τ (θ j s), ds, ⟨fun i => (hf.hom i).map _, fun i w x => ?_, fun p hp => ?_⟩, ⟨fun j s => (hθ.hom j s).map _, fun j => t_equiv τ (hθ.equiv j), fun F hF => ?_⟩, hds⟩
  · rw [tp_eval', tp_eval', ti_act', symm_tv, hf.inv]
  · obtain ⟨q, hq⟩ := hf.gen (tp τ.symm p) (fun w x => by
      rw [tp_eval', tp_eval']; congr 1
      change eval (tv τ (mat w *ᵥ x)) p = eval (tv τ x) p
      rw [← ti_act]; exact hp _ _)
    exact ⟨tp τ q, by rw [← tp_aeval, ← hq, tp_symm]⟩
  · obtain ⟨a, ha⟩ := hθ.gen (fun s => tp τ.symm (F s)) (t_equiv_symm τ hF)
    refine ⟨fun j => tp τ (a j), fun s => ?_⟩
    have h1 := congrArg (tp τ) (ha s)
    rw [tp_symm] at h1
    rw [h1, tp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg (· * _) (tp_aeval τ f (a j))

theorem t_reg {c : W} {ζ : ℂ} (h : IsRegFor W c ζ) : IsRegFor (tW τ W) (ti τ W c) (τ ζ) := by
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨tv τ v, fun w hw => ?_, by rw [ti_act, h2, tv_smul]⟩
  rw [ti_act', symm_tv] at hw
  exact (ti τ W).symm.map_eq_one_iff.mp (h1 _ (tv_inj τ hw))

theorem t_VT (θ : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : tv τ x ∈ VT (fun i => tp τ (θ i)) ↔ x ∈ VT θ := by
  refine forall_congr' fun i => ?_
  rw [tp_eval]; exact τ.injective.eq_iff

theorem t_good {D : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ} (h : IsGoodMap W D θ) : IsGoodMap (tW τ W) D (fun i => tp τ (θ i)) := by
  refine ⟨fun i => (h.hom i).map _, fun x hx => ?_, t_equiv τ h.equiv, fun x hx => ?_⟩
  · have := h.zero (tv τ.symm x) fun i => τ.injective (by rw [← tp_eval', map_zero]; exact hx i)
    rw [← tv_symm τ x, this, tv_zero]
  · have h1 := h.simple (tv τ.symm x) ((t_VT τ θ _).mp (by rw [tv_symm]; exact hx))
    have h2 : (Matrix.of fun i j => eval x (pderiv j (tp τ (θ i) - X i))) = (Matrix.of fun i j => eval (tv τ.symm x) (pderiv j (θ i - X i))).map τ := by
      ext i j
      rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, ← tp_eval, tv_symm]
      congr 1
      rw [tp, tp, ← pderiv_map]; congr 1
      rw [map_sub, MvPolynomial.map_X]
    rw [h2]
    have h3 := RingHom.map_det (τ : ℂ →+* ℂ) (Matrix.of fun i j => eval (tv τ.symm x) (pderiv j (θ i - X i)))
    intro h4
    exact h1 (τ.injective (by rw [map_zero]; exact h3.trans h4))

theorem ti_refl' (w : W) : IsRefl (ti τ W w) ↔ IsRefl w := by rw [IsRefl, IsRefl, ti_refl]

theorem ti_rlen (w : W) : rlen (ti τ W w) = rlen w := by
  refine le_antisymm (le_iInf fun l => ?_) (le_iInf fun l => ?_)
  · have := rlen_le (w := ti τ W w) (l := l.1.map (ti τ W)) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact (ti_refl' τ y).mpr (l.2.1 y hy)) (by rw [← map_list_prod, l.2.2])
    simpa using this
  · have := rlen_le (w := w) (l := l.1.map (ti τ W).symm) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [← ti_refl' τ, MulEquiv.apply_symm_apply]; exact l.2.1 y hy) (by rw [← map_list_prod, l.2.2, MulEquiv.symm_apply_apply])
    simpa using this

/-- transport of a labelled coset -/
def tl {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {k : ℕ} (a : Set G × (Fin k → G)) : Set G' × (Fin k → G') := ({g | e.symm g ∈ a.1}, fun i => e (a.2 i))

theorem tl_symm {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {k : ℕ} (a : Set G' × (Fin k → G')) : tl e (tl e.symm a) = a := by
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · change e.symm.symm (e.symm g) ∈ a.1 ↔ _; simp
  · change e (e.symm (a.2 i)) = _; simp

theorem symm_tl {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {k : ℕ} (a : Set G × (Fin k → G)) : tl e.symm (tl e a) = a := by
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · change e.symm (e.symm.symm g) ∈ a.1 ↔ _; simp
  · change e.symm (e (a.2 i)) = _; simp

theorem t_coset (u x : W) (g : W) : ti τ W g ∈ cosetFix (ti τ W u) (ti τ W x) ↔ g ∈ cosetFix u x := by
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨(ti τ W).symm t, fun y hy => ?_, (ti τ W).injective (by rw [h2, map_mul, MulEquiv.apply_symm_apply])⟩
    have h3 := h1 (tv τ y) (by rw [ti_act, hy])
    rw [ti_act', symm_tv] at h3; exact tv_inj τ h3
  · rintro ⟨t, h1, rfl⟩
    refine ⟨ti τ W t, fun y hy => ?_, map_mul _ _ _⟩
    have h3 : mat x *ᵥ tv τ.symm y = tv τ.symm y := tv_inj τ (by rw [← ti_act, tv_symm]; exact hy)
    have h4 := h1 _ h3
    have h5 := ti_act τ t (tv τ.symm y)
    rw [tv_symm, h4, tv_symm] at h5; exact h5

theorem t_LPark {c : W} {k : ℕ} (a : Set W × (Fin (k + 1) → W)) : tl (ti τ W) a ∈ LPark (ti τ W c) k ↔ a ∈ LPark c k := by
  have e1 : (List.ofFn (tl (ti τ W) a).2).prod = ti τ W (List.ofFn a.2).prod := by
    rw [map_list_prod, List.map_ofFn]; rfl
  have e2 : ∑ i, rlen ((tl (ti τ W) a).2 i) = ∑ i, rlen (a.2 i) := Finset.sum_congr rfl fun i _ => ti_rlen τ _
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · rintro ⟨u, hu⟩
      refine ⟨(ti τ W).symm u, Set.ext fun g => ?_⟩
      rw [← t_coset τ, MulEquiv.apply_symm_apply]
      have h1 : ti τ W g ∈ (tl (ti τ W) a).1 ↔ g ∈ a.1 := by change (ti τ W).symm (ti τ W g) ∈ a.1 ↔ _; rw [MulEquiv.symm_apply_apply]
      rw [← h1, hu]; rfl
    · rintro ⟨u, hu⟩
      refine ⟨ti τ W u, Set.ext fun g => ?_⟩
      obtain ⟨g, rfl⟩ := (ti τ W).surjective g
      change (ti τ W).symm (ti τ W g) ∈ a.1 ↔ ti τ W g ∈ cosetFix (ti τ W u) (ti τ W (a.2 0))
      rw [t_coset, MulEquiv.symm_apply_apply, hu]
  · rw [e1]; exact (ti τ W).injective.eq_iff
  · rw [e2]

theorem t_Ract (w : W) {k : ℕ} (a : Set W × (Fin k → W)) : tl (ti τ W) (Ract w a) = Ract (ti τ W w) (tl (ti τ W) a) := by
  refine Prod.ext (Set.ext fun g => ?_) rfl
  obtain ⟨g, rfl⟩ := (ti τ W).surjective g
  change (ti τ W).symm (ti τ W g) ∈ (Ract w a).1 ↔ ∃ t, (ti τ W).symm t ∈ a.1 ∧ ti τ W g = ti τ W w * t
  rw [MulEquiv.symm_apply_apply]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨ti τ W t, by rwa [MulEquiv.symm_apply_apply], map_mul _ _ _⟩
  · rintro ⟨t, ht, h1⟩; exact ⟨_, ht, (ti τ W).injective (by rw [h1, map_mul, MulEquiv.apply_symm_apply])⟩

theorem t_Rgen (c : W) {m : ℕ} (a : Set W × (Fin (m + 2) → W)) : tl (ti τ W) (Rgen c a) = Rgen (ti τ W c) (tl (ti τ W) a) := by
  have e1 : (List.ofFn (Fin.init (tl (ti τ W) a).2)).prod = ti τ W (List.ofFn (Fin.init a.2)).prod := by
    rw [map_list_prod, List.map_ofFn]; rfl
  refine Prod.ext (Set.ext fun g => ?_) (funext fun i => ?_)
  · obtain ⟨g, rfl⟩ := (ti τ W).surjective g
    change (ti τ W).symm (ti τ W g) ∈ (Rgen c a).1 ↔ ∃ t, (ti τ W).symm t ∈ a.1 ∧ ti τ W g = t * ((List.ofFn (Fin.init (tl (ti τ W) a).2)).prod * (ti τ W c)⁻¹)
    rw [MulEquiv.symm_apply_apply, e1]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨ti τ W t, by rwa [MulEquiv.symm_apply_apply], by simp only [map_mul, map_inv]⟩
    · rintro ⟨t, ht, h1⟩; exact ⟨_, ht, (ti τ W).injective (by rw [h1]; simp only [map_mul, map_inv, MulEquiv.apply_symm_apply])⟩
  · change ti τ W ((Rgen c a).2 i) = _
    induction i using Fin.cases with
    | zero => simp [Rgen, tl]
    | succ i => induction i using Fin.cases with
      | zero => simp [Rgen, tl]
      | succ i => simp [Rgen, tl]

end transport

variable {W : Subgroup (GL (Fin n) ℂ)}

/-- **Theorem B (1), (2)** for every primitive root of unity `ω` of order `k h`, `k = m + 1`, with reflection lengths -/
theorem parking_prim (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W ((m + 1) * h + 1) θ) :
    ∃ Φ : (Fin n → ℂ) → Set W × (Fin (m + 2) → W), Set.BijOn Φ (VT θ) (LPark c (m + 1)) ∧
        (∀ w : W, ∀ x ∈ VT θ, mat w *ᵥ x ∈ VT θ ∧ Φ (mat w *ᵥ x) = Ract w (Φ x)) ∧
        (∀ x ∈ VT θ, ω • x ∈ VT θ ∧ Φ (ω • x) = Rgen c (Φ x)) := by
  have hN : 0 < (m + 1) * h := by positivity
  have hom : om (m + 1) h = Complex.exp (2 * Real.pi * Complex.I / (((m + 1) * h : ℕ) : ℂ)) := by rw [om]; push_cast; rfl
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hN hω (hom ▸ Complex.isPrimitiveRoot_exp _ hN.ne')
  have hc1 := t_reg τ hc
  have e1 : τ (ω ^ (m + 1))⁻¹ = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ := by
    rw [map_inv₀, map_pow, hτ, om, ← Complex.exp_nat_mul]
    congr 2
    have : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    field_simp
  rw [e1] at hc1
  obtain ⟨Φ, h1, h2, h3⟩ := parking_len (t_fin τ hW) hh (t_dual τ hD) hc1 m (t_good τ hθ)
  refine ⟨fun x => tl (ti τ W).symm (Φ (tv τ x)), ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun a ha => ?_⟩, fun w x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← t_LPark τ, tl_symm]; exact h1.1 ((t_VT τ θ x).mpr hx)
  · have h4 := congrArg (tl (ti τ W)) he
    beta_reduce at h4; rw [tl_symm, tl_symm] at h4
    exact tv_inj τ (h1.2.1 ((t_VT τ θ x).mpr hx) ((t_VT τ θ y).mpr hy) h4)
  · obtain ⟨y, hy, h4⟩ := h1.2.2 ((t_LPark τ a).mpr ha)
    refine ⟨tv τ.symm y, (t_VT τ θ _).mp (by rw [tv_symm]; exact hy), ?_⟩
    beta_reduce; rw [tv_symm, h4, symm_tl]
  · rw [← t_VT τ, ← ti_act]; exact (h2 _ _ ((t_VT τ θ x).mpr hx)).1
  · beta_reduce
    rw [← ti_act, (h2 _ _ ((t_VT τ θ x).mpr hx)).2]
    have h4 := t_Ract τ w (tl (ti τ W).symm (Φ (tv τ x)))
    rw [tl_symm] at h4
    rw [← h4, symm_tl]
  · rw [← t_VT τ, tv_smul, hτ]; exact (h3 _ ((t_VT τ θ x).mpr hx)).1
  · beta_reduce
    rw [tv_smul, hτ, (h3 _ ((t_VT τ θ x).mpr hx)).2]
    have h4 := t_Rgen τ c (tl (ti τ W).symm (Φ (tv τ x)))
    rw [tl_symm] at h4
    rw [← h4, symm_tl]

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **Theorem B (1)**, the existence of a good map of the degree `k h + 1` -/
theorem good_exists (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹) :
    ∃ θ, IsGoodMap W ((m + 1) * h + 1) θ := by
  have hN : 0 < (m + 1) * h := by positivity
  have hom : om (m + 1) h = Complex.exp (2 * Real.pi * Complex.I / (((m + 1) * h : ℕ) : ℂ)) := by rw [om]; push_cast; rfl
  obtain ⟨τ, hτ⟩ := NCAut.exists_aut hN hω (hom ▸ Complex.isPrimitiveRoot_exp _ hN.ne')
  have hc1 := t_reg τ hc
  have e1 : τ (ω ^ (m + 1))⁻¹ = (Complex.exp (2 * Real.pi * Complex.I / h))⁻¹ := by
    rw [map_inv₀, map_pow, hτ, om, ← Complex.exp_nat_mul]
    congr 2
    have : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
    field_simp
  rw [e1] at hc1
  obtain ⟨θ, h1, -⟩ := parking (t_fin τ hW) (t_dual τ hD) hc1 m
  have h2 := t_good τ.symm h1
  have h3 : tW τ.symm (tW τ W) = W := by
    ext g
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      have : Matrix.GeneralLinearGroup.map (n := Fin n) (τ.symm : ℂ →+* ℂ) (Matrix.GeneralLinearGroup.map (τ : ℂ →+* ℂ) g) = g := by
        ext i j; exact τ.symm_apply_apply _
      rw [this]; exact hg
    · intro hg
      refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
      ext i j; exact τ.symm_apply_apply _
  rw [h3] at h2
  exact ⟨_, h2⟩

theorem good_equiv' {N : ℕ} {ω : ℂ} (hω : ω ^ N = 1) {θ : Fin n → MvPolynomial (Fin n) ℂ} (hθ : IsGoodMap W (N + 1) θ) (w : W) (j : ℤ) (x : Fin n → ℂ) :
    (fun s => eval (ω ^ j • (mat w *ᵥ x)) (θ s)) = ω ^ j • (mat w *ᵥ fun s => eval x (θ s)) := by
  funext s
  rw [hom_eval (hθ.hom s), Pi.smul_apply, smul_eq_mul]
  have h1 : (ω ^ j) ^ (N + 1) = ω ^ j := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, pow_succ, hω, one_mul]
  rw [h1]; congr 1
  exact congrFun (hθ.equiv w x) s

/-- **Theorem B (3)** for every primitive root of unity: the number of parking functions that a set of pairs `(w, j)` fixes is `(k h + 1)^d`,
`d` the dimension of the space of the `x` with `ω^j w x = x` for each pair -/
theorem parking_fixed_prim (hW : IsFinIrr W) {h : ℕ} (hh : 1 ≤ h) (hD : IsDuality W h) (m : ℕ) {ω : ℂ} (hω : IsPrimitiveRoot ω ((m + 1) * h)) {c : W} (hc : IsRegFor W c (ω ^ (m + 1))⁻¹)
    (S : Set (W × ℕ)) :
    Set.ncard {a | a ∈ LPark c (m + 1) ∧ ∀ g ∈ S, Ract g.1 ((Rgen c)^[g.2] a) = a} =
      ((m + 1) * h + 1) ^ finrank ℂ (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' S) ω) := by
  obtain ⟨θ, hθ⟩ := good_exists hW hh hD m hω hc
  obtain ⟨Φ, h1, h2, h3⟩ := parking_prim hW hh hD m hω hc hθ
  have hk : 1 ≤ (m + 1) * h := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 := NCBez.bez_sub θ ((m + 1) * h + 1) (by omega) hθ.hom hθ.zero (fun x hx x' h1 => of_simple (hθ.simple x hx) x' h1)
    (Efix ((fun g : W × ℕ => (g.1, (g.2 : ℤ))) '' S) ω) (fun x hx g hg => by rw [← good_equiv' hω.pow_eq_one hθ, hx g hg])
  rw [← h4]
  symm
  have it : ∀ j : ℕ, ∀ x ∈ VT θ, ω ^ j • x ∈ VT θ ∧ Φ (ω ^ j • x) = (Rgen c)^[j] (Φ x) := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      obtain ⟨e1, e2⟩ := ih x hx
      obtain ⟨e3, e4⟩ := h3 _ e1
      rw [pow_succ', mul_smul, Function.iterate_succ_apply', ← e2]
      exact ⟨e3, e4⟩
  have key : ∀ x ∈ VT θ, ∀ g : W × ℕ, (Ract g.1 ((Rgen c)^[g.2] (Φ x)) = Φ x ↔ ω ^ (g.2 : ℤ) • (mat g.1 *ᵥ x) = x) := by
    intro x hx g
    obtain ⟨e1, e2⟩ := it g.2 x hx
    obtain ⟨e3, e4⟩ := h2 g.1 _ e1
    rw [← e2, ← e4, zpow_natCast, ← mulVec_smul]
    exact ⟨fun h5 => h1.2.1 e3 hx h5, fun h5 => by rw [h5]⟩
  refine Set.ncard_congr (fun x _ => Φ x) ?_ ?_ ?_
  · rintro x ⟨h5, hx⟩
    exact ⟨h1.1 hx, fun g hg => (key x hx g).mpr (h5 _ ⟨g, hg, rfl⟩)⟩
  · rintro x y ⟨-, hx⟩ ⟨-, hy⟩ h5; exact h1.2.1 hx hy h5
  · rintro a ⟨ha, h5⟩
    obtain ⟨x, hx, rfl⟩ := h1.2.2 ha
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    rintro _ ⟨g, hg, rfl⟩; exact (key x hx g).mp (h5 g hg)

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace PDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : PDat σ W)

theorem integral (x : MvPolynomial σ ℂ) : (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom.IsIntegralElem x := by
  classical
  let Q : Polynomial (MvPolynomial σ ℂ) := ∏ w : W, (Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _
  have hss : ∀ u w, sub (D.R u) (sub (D.R w) x) = sub (D.R (w * u)) x := by
    intro u w; refine pext fun z => ?_
    rw [eval_sub, eval_sub, eval_sub, Rp.R_mul, mulVec_mulVec]
  have hg : ∀ u, ∃ g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ, ∀ f, g f = sub (D.R u) f := fun u =>
    ⟨(aeval (fun i => ∑ j, C (D.R u i j) * X j) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom, fun _ => rfl⟩
  have hQi : ∀ u (g : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ), (∀ f, g f = sub (D.R u) f) → Q.map g = Q := by
    intro u g hg
    have key : ∀ w, (Polynomial.X - Polynomial.C (sub (D.R w) x)).map g = Polynomial.X - Polynomial.C (sub (D.R (w * u)) x) := by
      intro w
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg, hss]
    simp only [Q, Polynomial.map_prod, key]
    exact Equiv.prod_comp (Equiv.mulRight u) (fun w => Polynomial.X - Polynomial.C (sub (D.R w) x))
  have hl : Q ∈ Polynomial.lifts (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨q, hq⟩ := D.gen (Q.coeff n) (by
      intro u z
      obtain ⟨g, hg⟩ := hg u
      have h1 := congrArg (fun q => Polynomial.coeff q n) (hQi u g hg)
      simp only [Polynomial.coeff_map, hg] at h1
      rw [show D.ρ u = D.R u from rfl, ← eval_sub, h1])
    exact ⟨q, hq.symm⟩
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQm
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
  have : sub (D.R 1) x = x := pext fun z => by rw [eval_sub, R_one, one_mulVec]
  simp [this]

theorem aeval_inj : Function.Injective (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range D.p)) (MvPolynomial σ ℂ) := by
    refine ⟨fun x => ?_⟩
    have hr : ∀ p : MvPolynomial σ ℂ, aeval D.p p ∈ Algebra.adjoin ℂ (Set.range D.p) := fun p => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    let ψ : MvPolynomial σ ℂ →+* Algebra.adjoin ℂ (Set.range D.p) := ((aeval D.p).codRestrict _ hr).toRingHom
    obtain ⟨q, hq, h0⟩ := D.integral x
    have : IsIntegral (Algebra.adjoin ℂ (Set.range D.p)) x := by
      refine ⟨q.map ψ, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact h0
    exact this.isAlgebraic
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ D.p (by
    rw [MvPolynomial.trdeg_of_isDomain]; simp)
  exact this.1

theorem P_surj : Function.Surjective D.P := by
  intro q
  let f := (aeval D.p : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ).toRingHom
  have hI : (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)).IsMaximal := inferInstance
  have hf : f.IsIntegral := D.integral
  letI := f.toAlgebra
  haveI : Algebra.IsIntegral (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) := ⟨fun x => hf x⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial σ ℂ)
    (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) (by
      intro x hx
      have : x = 0 := D.aeval_inj (by rw [map_zero]; exact hx)
      rw [this]; exact Ideal.zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, funext fun j => ?_⟩
  have h1 : (X j - C (q j) : MvPolynomial σ ℂ) ∈ (vanishingIdeal ℂ {q} : Ideal (MvPolynomial σ ℂ)) :=
    (mem_vanishingIdeal_singleton_iff q _).mpr (by simp)
  rw [← hMc] at h1
  have h2 : f (X j - C (q j)) ∈ M := h1
  rw [hx, mem_vanishingIdeal_singleton_iff] at h2
  have h3 : f (X j - C (q j)) = D.p j - C (q j) := by simp [f, algebraMap_eq]
  rw [h3] at h2
  simpa [sub_eq_zero, P] using h2

end PDat

/-- the data without the duality: `m j` is the degree of the coefficients of the field `q j` -/
structure QDat (σ : Type) [Fintype σ] [DecidableEq σ] (W : Type) [Group W] [Fintype W] extends PDat σ W where
  d : σ → ℕ
  m : σ → ℕ
  h : ℕ
  hom : ∀ j, (p j).IsHomogeneous (d j)
  inv : ∀ w x j, eval (ρ w *ᵥ x) (p j) = eval x (p j)
  qhom : ∀ j s, (q j s).IsHomogeneous (m j)
  qinv : ∀ w x j, (fun s => eval (ρ w *ᵥ x) (q j s)) = ρ w *ᵥ fun s => eval x (q j s)
  d_ge : ∀ j, 2 ≤ d j
  d_le : ∀ j, d j ≤ h
  h_ge : 2 ≤ h
  v : σ → ℂ
  cv : ρ c *ᵥ v = Complex.exp (2 * Real.pi * Complex.I / h) • v
  v_reg : ∀ w, ρ w *ᵥ v = v → w = 1

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Topology Filter Asymptotics

open scoped ComplexOrder

namespace NCL.CRG

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace QDat

open Rp

variable {W : Type} [Group W] [Fintype W] (D : QDat σ W)

/-- a section near a puncture with the monodromy `r`: coordinates `ξ` in an eigenbasis `C` of `r`; `r` has the eigenvalue `exp(2 pi i A)` on the column `k1`, 1 on the others -/
structure Loc {ι : Type} (l : Filter ι) (ρ : ι → ℝ) (A : ℝ) (k1 : σ) (r : W) (C : Matrix σ σ ℂ) (ξ : ι → σ → ℂ) (ξ0 : σ → ℂ) : Prop where
  A0 : 0 < A
  A1 : A < 1
  hC : IsUnit C.det
  hr : D.R r * C = C * diagonal (fun k => if k = k1 then Complex.exp (2 * Real.pi * Complex.I * A) else 1)
  hρ : Tendsto ρ l (𝓝[>] 0)
  z0 : ξ0 k1 = 0
  lim : ∀ k, (fun u => ξ u k - ξ0 k) =O[l] fun u => ρ u ^ A
  alt : ((fun u => ρ u ^ A) =O[l] fun u => ξ u k1) ∨ ((fun u => ξ u k1) =O[l] fun u => ρ u ^ (1 + A))

variable {D} {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {A : ℝ} {k1 : σ} {r : W} {C : Matrix σ σ ℂ} {ξ : ι → σ → ℂ} {ξ0 : σ → ℂ}

namespace Loc

variable (L : D.Loc l ρ A k1 r C ξ ξ0)

include L

theorem col_eq (E : Matrix σ σ ℂ) (x : σ → ℂ) (i k : σ) : (D.J x * E) i k = (D.J x *ᵥ fun s => E s k) i := rfl

variable [l.NeBot] (hJ : (fun u => ρ u ^ (1 - A)) =O[l] fun u => (D.J (C *ᵥ ξ u)).det)

include hJ

end Loc

end QDat

end NCL.CRG

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open scoped ComplexOrder

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- **condition (C)**: `ρ` is a primitive root of unity of order `h`; there are basic invariants and basic equivariant fields, the degrees of the invariants are at most `h`;
`c` has an eigenvector with trivial stabilizer for the eigenvalue `ρ`; `c` is a product of `n` reflections -/
structure CoxC (W : Subgroup (GL (Fin n) ℂ)) (h : ℕ) (ρ : ℂ) (c : W) : Prop where
  prim : IsPrimitiveRoot ρ h
  basic : ∃ f d θ ds, BasicInv W f d ∧ BasicFields W f θ ds ∧ ∀ i, d i ≤ h
  reg : IsRegFor W c ρ
  len : ∃ t : Fin n → W, (∀ i, IsRefl (t i)) ∧ (List.ofFn t).prod = c

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open Module Matrix

open NCL.CRG NCL.CRG.Rp

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem mat_mulVec (p q : W) (y : Fin n → ℂ) : mat (p * q) *ᵥ y = mat p *ᵥ (mat q *ᵥ y) := by
  rw [mulVec_mulVec]; rfl

namespace CoxC

variable {h : ℕ} {ρ : ℂ} {c : W}

section

variable [Fintype W]

/-- the representation -/
def Rep (c : W) : Rp (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := c }

end

end CoxC

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

open NCL.CRG NCL.CRG.Rp

namespace ComplexParking

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a linear form as a polynomial -/
noncomputable def lf1 (u : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ s, C (u s) * X s

theorem lf1_eval (u x : Fin n → ℂ) : eval x (lf1 u) = u ⬝ᵥ x := by simp [lf1, dotProduct]

theorem lf1_ne {u : Fin n → ℂ} (h : u ≠ 0) : lf1 u ≠ 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp h
  intro h0
  have := congrArg (eval (Pi.single s 1)) h0
  rw [lf1_eval, dotProduct_single, mul_one, map_zero] at this
  exact hs this

/-- there are vectors with a trivial stabilizer -/
theorem exists_reg (hfin : Finite W) : ∃ v : Fin n → ℂ, ∀ w : W, mat w *ᵥ v = v → w = 1 := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  let R : Rp (Fin n) W := CoxC.Rep 1
  by_contra h; push Not at h
  let s : Finset (Subspace ℂ (Fin n → ℂ)) := (Finset.univ.filter fun r : W => r ≠ 1).image fun r => R.fixS r
  have h1 : ⊤ ∈ s := by
    refine Subspace.top_mem_of_biUnion_eq_univ (s := s) (Set.eq_univ_of_forall fun x => ?_)
    obtain ⟨r, hrx, hr⟩ := h x
    exact Set.mem_biUnion (x := R.fixS r) (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩) (R.mem_fixS.mpr hrx)
  obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp h1
  refine (Finset.mem_filter.mp hr).2 (mat_ext fun x => R.mem_fixS.mp ?_)
  rw [hrt]; trivial

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

open NCL.Dat (grad grad_sub grad_tr hom_eval grad_sub' grad_add grad_mul grad_C tr_sub tr_add euler_eval st st_lt st_add fl fl_iff im_shift sh_pos sh_neg le le_basis le_ne le_neBot le_mono Bs strip_ne st1 piM UU UU_open UU_cover root_ov root_cases hs' lf lf_one fl_addM st_addM rn lam lam_succ PhE expdiag_det PhI pr ex_fl generic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- Schur: a basic field of codegree 0 is a multiple of the Euler field -/
theorem schur_field [Nontrivial (Fin n → ℂ)] (hW : IsFinIrr W) {f : Fin n → MvPolynomial (Fin n) ℂ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hθ : BasicFields W f θ ds) (j : Fin n) (hj : ds j = 0) : ∃ l : ℂ, ∀ s, θ j s = C l * X s := by
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun s t => eval 0 (pderiv t (θ j s))
  have hA : ∀ x, (fun s => eval x (θ j s)) = A *ᵥ x := by
    intro x; funext s
    have h1 : (θ j s).IsHomogeneous 1 := by have := hθ.hom j s; rwa [hj, zero_add] at this
    have h2 := euler_eval h1 x
    rw [Nat.cast_one, one_mul] at h2
    rw [← h2, mulVec, dotProduct_comm]; congr 1; funext t
    have h3 : (pderiv t (θ j s)).IsHomogeneous 0 := h1.pderiv
    have h4 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h3.totalDegree_le)
    change eval x (pderiv t (θ j s)) = eval 0 (pderiv t (θ j s))
    rw [h4, eval_C, eval_C]
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (A.mulVecLin : Module.End ℂ (Fin n → ℂ))
  refine ⟨l, fun s => ?_⟩
  rcases hW.irr (Module.End.eigenspace (A.mulVecLin : Module.End ℂ (Fin n → ℂ)) l) (fun w x hx => by
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx ⊢
    rw [← hA, hθ.equiv j w x, hA, hx, mulVec_smul]) with h1 | h1
  · exact absurd h1 hl
  · refine pext fun x => ?_
    have h2 : x ∈ Module.End.eigenspace (A.mulVecLin : Module.End ℂ (Fin n → ℂ)) l := by rw [h1]; trivial
    rw [Module.End.mem_eigenspace_iff, mulVecLin_apply, ← hA] at h2
    have := congrFun h2 s
    rw [map_mul, eval_C, eval_X]; exact this

theorem deg_pos (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} {θ : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds : Fin n → ℕ}
    (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) (i : Fin n) : 0 < d i := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  by_contra h
  obtain ⟨x, hx⟩ := D.P_surj (Pi.single i 1)
  obtain ⟨y, hy⟩ := D.P_surj 0
  have h1 : ∀ z, eval z (f i) = (f i).coeff 0 := fun z => by
    have h2 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hf.hom i).totalDegree_le.trans (by omega)))
    conv_lhs => rw [h2]
    rw [eval_C]
  have e1 : eval x (f i) = 1 := by have := congrFun hx i; rwa [Pi.single_eq_same] at this
  have e2 : eval y (f i) = 0 := congrFun hy i
  rw [h1] at e1 e2; rw [e1] at e2; exact one_ne_zero e2

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG NCL.CRG.Rp

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

theorem duality_pos (hW : IsFinIrr W) {h : ℕ} (hD : IsDuality W h) : 0 < h := by
  obtain ⟨f, d, θ, ds, hf, hθ, hds⟩ := hD
  obtain ⟨w0, hw0⟩ := hW.nontriv
  have hn : Nonempty (Fin n) := by
    by_contra h0
    haveI := not_nonempty_iff.mp h0
    exact hw0 (mat_ext fun x => Subsingleton.elim _ _)
  obtain ⟨i⟩ := hn
  have := deg_pos hW.finite hf hθ i; have := hds i; omega

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- composition with an element of the group -/
noncomputable def sb (w : W) : S →ₐ[ℂ] S := aeval fun i => ∑ j, C (mat w i j) * X j

theorem eval_sb (w : W) (p : S) (x : Fin n → ℂ) : eval x (sb w p) = eval (mat w *ᵥ x) p := NCL.eval_sub (mat w) p x

theorem sb_mul (w u : W) (p : S) : sb u (sb w p) = sb (w * u) p := pext fun x => by rw [eval_sb, eval_sb, eval_sb, mat_mulVec]

theorem sb_one (p : S) : sb (1 : W) p = p := pext fun x => by
  rw [eval_sb]; congr 1; change eval ((1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = _; rw [one_mulVec]

theorem sb_hom (w : W) {p : S} {m : ℕ} (hp : p.IsHomogeneous m) : (sb w p).IsHomogeneous m := by
  have := hp.aeval (fun i => ∑ j, C (mat w i j) * X j : Fin n → S) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin n) (mat w i j)).mul (isHomogeneous_X ℂ j)
  rwa [one_mul] at this

/-- the invariants -/
def IsInv (W : Subgroup (GL (Fin n) ℂ)) (p : S) : Prop := ∀ (w : W) x, eval (mat w *ᵥ x) p = eval x p

theorem isInv_iff {p : S} : IsInv W p ↔ ∀ w : W, sb w p = p :=
  ⟨fun h w => pext fun x => by rw [eval_sb, h], fun h w x => by rw [← eval_sb, h]⟩

/-- the component of degree `m - d`, or 0 -/
noncomputable def hc (m d : ℕ) (g : S) : S := if d ≤ m then homogeneousComponent (m - d) g else 0

theorem hc_hom (m d : ℕ) (g : S) : (hc m d g).IsHomogeneous (m - d) := by
  unfold hc; split_ifs
  · exact homogeneousComponent_isHomogeneous _ _
  · exact isHomogeneous_zero _ _ _

theorem comp_of_hom {p : S} {d : ℕ} (hp : p.IsHomogeneous d) (m : ℕ) : homogeneousComponent m p = if m = d then p else 0 :=
  homogeneousComponent_of_mem hp

theorem comp_mul {f : S} {d : ℕ} (hf : f.IsHomogeneous d) (m : ℕ) (g : S) : homogeneousComponent m (f * g) = f * hc m d g := by
  conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
  have h1 : ∀ i, homogeneousComponent m (f * homogeneousComponent i g) = if m = d + i then f * homogeneousComponent i g else 0 := fun i =>
    comp_of_hom (hf.mul (homogeneousComponent_isHomogeneous i g)) m
  simp only [h1]
  unfold hc
  split_ifs with h
  · rcases lt_or_ge (m - d) (g.totalDegree + 1) with h2 | h2
    · rw [Finset.sum_eq_single (m - d)]
      · rw [if_pos (by omega)]
      · intro i _ hi; rw [if_neg (by omega)]
      · intro h3; exact absurd (Finset.mem_range.mpr h2) h3
    · rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun i _ => if_neg (by omega)

theorem comp_sb (w : W) (m : ℕ) (p : S) : homogeneousComponent m (sb w p) = sb w (homogeneousComponent m p) := by
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum, map_sum]
  have h1 : ∀ i, homogeneousComponent m (sb w (homogeneousComponent i p)) = if m = i then sb w (homogeneousComponent i p) else 0 := fun i =>
    comp_of_hom (sb_hom w (homogeneousComponent_isHomogeneous i p)) m
  simp only [h1]
  rcases lt_or_ge m (p.totalDegree + 1) with h2 | h2
  · rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr h2)]
  · rw [Finset.sum_ite_eq, if_neg (by rw [Finset.mem_range]; omega), homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem IsInv.comp {p : S} (hp : IsInv W p) (m : ℕ) : IsInv W (homogeneousComponent m p) :=
  isInv_iff.mpr fun w => by rw [← comp_sb, isInv_iff.mp hp]

theorem IsInv.hc {p : S} (hp : IsInv W p) (m d : ℕ) : IsInv W (hc m d p) := by
  unfold ComplexParking.hc; split_ifs
  · exact hp.comp _
  · intro w x; simp

theorem IsInv.zero : IsInv W (0 : S) := fun w x => by simp

theorem IsInv.C (a : ℂ) : IsInv W (C a : S) := fun w x => by simp

theorem IsInv.mul {p q : S} (hp : IsInv W p) (hq : IsInv W q) : IsInv W (p * q) := fun w x => by rw [map_mul, map_mul, hp, hq]

theorem IsInv.add {p q : S} (hp : IsInv W p) (hq : IsInv W q) : IsInv W (p + q) := fun w x => by rw [map_add, map_add, hp, hq]

section

variable [Fintype W]

/-- the average over the group -/
noncomputable def avg : S →ₗ[ℂ] S := (Fintype.card W : ℂ)⁻¹ • ∑ w : W, (sb w).toLinearMap

theorem avg_apply (p : S) : avg (W := W) p = C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, sb w p := by
  rw [← smul_eq_C_mul]; simp [avg]

theorem sb_C (w : W) (a : ℂ) : sb w (C a : S) = C a := pext fun x => by rw [eval_sb, eval_C, eval_C]

theorem cardW : (Fintype.card W : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

theorem avg_isInv (p : S) : IsInv W (avg (W := W) p) := isInv_iff.mpr fun u => by
  rw [avg_apply, map_mul, sb_C, map_sum]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  exact Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => sb_mul w u p

theorem avg_mul {f : S} (hf : IsInv W f) (p : S) : avg (W := W) (f * p) = f * avg (W := W) p := by
  rw [avg_apply, avg_apply, mul_left_comm]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_mul, isInv_iff.mp hf]

theorem avg_of {f : S} (hf : IsInv W f) : avg (W := W) f = f := by
  rw [avg_apply, Finset.sum_congr rfl fun w _ => isInv_iff.mp hf w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℂ →+* S), ← C_mul, inv_mul_cancel₀ cardW, C_1, one_mul]

theorem avg_hom {p : S} {m : ℕ} (hp : p.IsHomogeneous m) : (avg (W := W) p).IsHomogeneous m := by
  rw [avg_apply]
  have := (isHomogeneous_C (Fin n) (Fintype.card W : ℂ)⁻¹).mul (IsHomogeneous.sum Finset.univ (fun w : W => sb w p) m fun w _ => sb_hom w hp)
  rwa [zero_add] at this

end

theorem lf1_hom (u : Fin n → ℂ) : (lf1 u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun j _ => by simpa using (isHomogeneous_C (Fin n) (u j)).mul (isHomogeneous_X ℂ j)

theorem refl_form {r : W} (hr : IsRefl r) : ∃ u : Fin n → ℂ, u ≠ 0 ∧ ∀ p : S, ∃ q : S, sb r p - p = lf1 u * q := by
  obtain ⟨a, u, hau⟩ : ∃ a u : Fin n → ℂ, 1 - mat r = vecMulVec a u := by
    obtain ⟨a, -, ha⟩ := finrank_eq_one_iff'.mp (show finrank ℂ (LinearMap.range (1 - mat r).mulVecLin) = 1 from hr)
    choose u hu using fun j => ha ⟨(1 - mat r) *ᵥ Pi.single j 1, LinearMap.mem_range_self (1 - mat r).mulVecLin (Pi.single j 1)⟩
    refine ⟨a.1, u, Matrix.ext fun i j => ?_⟩
    have h1 : u j * a.1 i = ((1 - mat r) *ᵥ Pi.single j 1) i := congrFun (congrArg Subtype.val (hu j)) i
    rw [mulVec_single_one] at h1
    rw [vecMulVec_apply, mul_comm]; exact h1.symm
  refine ⟨u, ?_, fun p => ?_⟩
  · rintro rfl
    rw [IsRefl, hau, vecMulVec_zero, Matrix.rank_zero] at hr; omega
  · induction p using MvPolynomial.induction_on with
    | C c => exact ⟨0, by rw [mul_zero, sub_eq_zero]; simp [sb, algebraMap_eq]⟩
    | add p q hp hq =>
      obtain ⟨p', hp⟩ := hp; obtain ⟨q', hq⟩ := hq
      exact ⟨p' + q', by rw [map_add, mul_add, ← hp, ← hq]; ring⟩
    | mul_X p i hp =>
      obtain ⟨p', hp⟩ := hp
      have h1 : sb r (X i : S) - X i = lf1 u * C (-a i) := by
        refine pext fun x => ?_
        rw [map_sub, eval_sb, eval_X, eval_X, map_mul, lf1_eval, eval_C]
        have h2 : mat r *ᵥ x = x - (vecMulVec a u) *ᵥ x := by rw [← hau, sub_mulVec, one_mulVec]; abel
        rw [h2, Pi.sub_apply, vecMulVec_mulVec]
        simp; ring
      exact ⟨p' * sb r (X i) + p * C (-a i), by rw [map_mul, mul_add, ← mul_assoc, ← hp, mul_left_comm, ← h1]; ring⟩

/-- the ideal of the invariants of positive degree -/
def posInv (W : Subgroup (GL (Fin n) ℂ)) : Set S := {p | IsInv W p ∧ ∃ m, 0 < m ∧ p.IsHomogeneous m}

noncomputable def II (W : Subgroup (GL (Fin n) ℂ)) : Ideal S := Ideal.span (posInv W)

theorem sb_II (w : W) {p : S} (hp : p ∈ II W) : sb w p ∈ II W := by
  refine Submodule.span_induction (p := fun p _ => sb w p ∈ II W) (fun p hp => ?_) ?_ (fun p q _ _ h1 h2 => ?_) (fun a p _ h => ?_) hp
  · rw [isInv_iff.mp hp.1]; exact Ideal.subset_span hp
  · rw [map_zero]; exact Ideal.zero_mem _
  · rw [map_add]; exact Ideal.add_mem _ h1 h2
  · rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h

/-- **Chevalley's lemma**: `f0 g0 + ∑ f_i g_i = 0` with invariants `f`, `f0` not in the ideal of the `f_i` in the invariants, `g0` homogeneous: then `g0` is in the ideal of the invariants of positive degree -/
theorem chev (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {ι : Type} (T : Finset ι) {f0 : S} {f : ι → S} (h0 : IsInv W f0) (hf : ∀ i, IsInv W (f i))
    (hn : ∀ b : ι → S, (∀ i, IsInv W (b i)) → f0 ≠ ∑ i ∈ T, f i * b i) :
    ∀ (m : ℕ) (g0 : S) (g : ι → S), g0.IsHomogeneous m → f0 * g0 + ∑ i ∈ T, f i * g i = 0 → g0 ∈ II W := by
  haveI := hfin
  haveI := Fintype.ofFinite W
  intro m
  induction m with
  | zero =>
    intro g0 g hg0 h
    have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hg0.totalDegree_le)
    obtain ⟨a, h1⟩ : ∃ a, g0 = C a := ⟨_, h1⟩
    by_cases ha : a = 0
    · rw [h1, ha, C_0]; exact Ideal.zero_mem _
    · exfalso
      have h2 := congrArg (avg (W := W)) h
      rw [map_add, map_sum, map_zero, avg_mul h0, h1, avg_of (IsInv.C a), Finset.sum_congr rfl fun i _ => avg_mul (hf i) (g i)] at h2
      refine hn (fun i => avg (W := W) (g i) * C (-a⁻¹)) (fun i => (avg_isInv _).mul (IsInv.C _)) ?_
      have h3 : (C a : S) * C a⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ ha, C_1]
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, C_neg]
      linear_combination (C a⁻¹) * h2 - f0 * h3
  | succ m ih =>
    intro g0 g hg0 h
    have hstep : ∀ r : W, IsRefl r → sb r g0 - g0 ∈ II W := by
      intro r hr
      obtain ⟨u, hu, hq⟩ := refl_form hr
      choose q hq using hq
      have h1 : f0 * q g0 + ∑ i ∈ T, f i * q (g i) = 0 := by
        refine (mul_eq_zero.mp ?_).resolve_left (lf1_ne hu)
        have h2 := congrArg (sb r) h
        rw [map_add, map_sum, map_zero, map_mul, isInv_iff.mp h0, Finset.sum_congr rfl fun i _ => by rw [map_mul, isInv_iff.mp (hf i)]] at h2
        rw [mul_add, Finset.mul_sum, mul_left_comm, ← hq, Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, ← hq, mul_sub], Finset.sum_sub_distrib]
        linear_combination h2 - h
      have h3 : (q g0).IsHomogeneous m := by
        have h4 : (lf1 u * q g0).IsHomogeneous (m + 1) := by rw [← hq]; exact (sb_hom r hg0).sub hg0
        have h5 := comp_of_hom h4 (m + 1)
        rw [if_pos rfl, comp_mul (lf1_hom u)] at h5
        have h6 := mul_left_cancel₀ (lf1_ne hu) h5
        rw [← h6]; exact hc_hom _ _ _
      rw [hq]; exact Ideal.mul_mem_left _ _ (ih _ _ h3 h1)
    have hall : ∀ w : W, sb w g0 - g0 ∈ II W := by
      intro w
      have hw : w ∈ Subgroup.closure {r : W | IsRefl r} := by rw [hgen]; trivial
      induction hw using Subgroup.closure_induction with
      | mem r hr => exact hstep r hr
      | one => rw [sb_one, sub_self]; exact Ideal.zero_mem _
      | mul a b _ _ ha hb =>
        have : sb (a * b) g0 - g0 = sb b (sb a g0 - g0) + (sb b g0 - g0) := by rw [map_sub, sb_mul]; ring
        rw [this]; exact Ideal.add_mem _ (sb_II b ha) hb
      | inv a _ ha =>
        have : sb a⁻¹ g0 - g0 = -sb a⁻¹ (sb a g0 - g0) := by rw [map_sub, sb_mul, mul_inv_cancel, sb_one]; ring
        rw [this]; exact (Ideal.neg_mem_iff _).mpr (sb_II _ ha)
    have h1 : avg (W := W) g0 ∈ II W := Ideal.subset_span ⟨avg_isInv _, m + 1, Nat.succ_pos _, avg_hom hg0⟩
    have h2 : g0 = avg (W := W) g0 - C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, (sb w g0 - g0) := by
      have h3 : (C (Fintype.card W : ℂ)⁻¹ : S) * ((Fintype.card W : ℕ) : S) = 1 := by
        rw [← map_natCast (C : ℂ →+* S), ← C_mul, inv_mul_cancel₀ cardW, C_1]
      rw [avg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      linear_combination -g0 * h3
    rw [h2]
    exact Ideal.sub_mem _ h1 (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => hall w))

/-- the lemma for homogeneous `f` and each `g0` -/
theorem chev' (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {ι : Type} (T : Finset ι) {f0 : S} {f : ι → S} {D0 : ℕ} {D : ι → ℕ} (h0 : IsInv W f0) (hf : ∀ i, IsInv W (f i))
    (hh0 : f0.IsHomogeneous D0) (hh : ∀ i, (f i).IsHomogeneous (D i))
    (hn : ∀ b : ι → S, (∀ i, IsInv W (b i)) → f0 ≠ ∑ i ∈ T, f i * b i) {g0 : S} {g : ι → S} (h : f0 * g0 + ∑ i ∈ T, f i * g i = 0) : g0 ∈ II W := by
  rw [← sum_homogeneousComponent g0]
  refine Ideal.sum_mem _ fun m _ => chev hfin hgen T h0 hf hn m _ (fun i => hc (D0 + m) (D i) (g i)) (homogeneousComponent_isHomogeneous _ _) ?_
  have h1 := congrArg (homogeneousComponent (D0 + m)) h
  rw [map_add, map_sum, map_zero, comp_mul hh0, Finset.sum_congr rfl fun i _ => comp_mul (hh i) (D0 + m) (g i)] at h1
  rwa [show hc (D0 + m) D0 g0 = homogeneousComponent m g0 by unfold hc; rw [if_pos (by omega), Nat.add_sub_cancel_left]] at h1

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad hom_eval euler_eval grad_sub)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- a finite minimal subset of `X` with the same span -/
theorem min_span {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M] (X : Set M) :
    ∃ s : Finset M, (s : Set M) ⊆ X ∧ Submodule.span R (s : Set M) = Submodule.span R X ∧ ∀ x ∈ s, x ∉ Submodule.span R ((s : Set M) \ {x}) := by
  classical
  obtain ⟨s0, h1, h2⟩ := Submodule.fg_span_iff_fg_span_finset_subset X |>.mp (IsNoetherian.noetherian (Submodule.span R X))
  let P : ℕ → Prop := fun k => ∃ s : Finset M, s.card = k ∧ (s : Set M) ⊆ X ∧ Submodule.span R (s : Set M) = Submodule.span R X
  have hP : ∃ k, P k := ⟨_, s0, rfl, h1, h2.symm⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := Nat.find_spec hP
  refine ⟨s, hs2, hs3, fun x hx hmem => ?_⟩
  have h3 : P (s.erase x).card := by
    refine ⟨s.erase x, rfl, fun y hy => hs2 (Finset.mem_of_mem_erase hy), ?_⟩
    rw [← hs3]
    refine le_antisymm (Submodule.span_mono (by simp)) (Submodule.span_le.mpr fun y hy => ?_)
    rw [Finset.coe_erase]
    by_cases hyx : y = x
    · rw [hyx]; exact hmem
    · exact Submodule.subset_span ⟨hy, hyx⟩
  have h4 := Nat.find_min' hP h3
  have h5 := Finset.card_erase_lt_of_mem hx
  omega

/-- **the rank bound**: a non-trivial relation between homogeneous equivariant vectors gives a relation with one coefficient 1 modulo the ideal of the invariants of positive degree -/
theorem rel_unit (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → Fin n → S} {e : ι → ℕ}
    (hu : ∀ i k, (u i k).IsHomogeneous (e i)) (hE : ∀ w : W, ∃ A : Matrix (Fin n) (Fin n) ℂ, ∀ i x, (A *ᵥ fun k => eval (mat w *ᵥ x) (u i k)) = fun k => eval x (u i k))
    {H : ι → S} (hH : ∃ i, H i ≠ 0) (hrel : ∀ k, ∑ i, H i * u i k = 0) :
    ∃ i0, ∃ V : ι → S, ∀ k, u i0 k + ∑ j ∈ Finset.univ.erase i0, V j * u j k ∈ II W := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  obtain ⟨H1, hH1i, ⟨i1, hi1⟩, hrel1⟩ : ∃ H1 : ι → S, (∀ i, IsInv W (H1 i)) ∧ (∃ i, H1 i ≠ 0) ∧ ∀ k, ∑ i, H1 i * u i k = 0 := by
    obtain ⟨i1, hi1⟩ := hH
    let p : S := ∏ w ∈ Finset.univ.erase (1 : W), sb w (H i1)
    refine ⟨fun i => avg (W := W) (p * H i), fun i => avg_isInv _, ⟨i1, ?_⟩, fun k => ?_⟩
    · have h1 : p * H i1 = ∏ w : W, sb w (H i1) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : W)), sb_one]
      have h2 : IsInv W (p * H i1) := isInv_iff.mpr fun v => by
        rw [h1, map_prod]
        exact Fintype.prod_equiv (Equiv.mulRight v) _ _ fun w => sb_mul w v (H i1)
      beta_reduce; rw [avg_of h2, h1]
      refine Finset.prod_ne_zero_iff.mpr fun w _ h3 => hi1 ?_
      have := congrArg (sb w⁻¹) h3
      rwa [sb_mul, mul_inv_cancel, sb_one, map_zero] at this
    · have h1 : ∀ w : W, ∑ i, sb w (p * H i) * u i k = 0 := by
        intro w
        obtain ⟨A, hA⟩ := hE w
        refine pext fun x => ?_
        rw [map_zero, map_sum]
        have h2 : ∀ i, eval x (sb w (p * H i) * u i k) = (A *ᵥ (eval (mat w *ᵥ x) (p * H i) • fun k => eval (mat w *ᵥ x) (u i k))) k := fun i => by
          rw [mulVec_smul, hA, map_mul, eval_sb]; rfl
        simp only [h2]
        rw [← Finset.sum_apply, ← mulVec_sum]
        have h3 : ∑ i, (eval (mat w *ᵥ x) (p * H i) • fun k => eval (mat w *ᵥ x) (u i k)) = 0 := by
          funext k'
          rw [Finset.sum_apply]
          have h4 := congrArg (eval (mat w *ᵥ x)) (hrel k')
          rw [map_sum, map_zero] at h4
          have h5 : ∑ i, eval (mat w *ᵥ x) p * eval (mat w *ᵥ x) (H i * u i k') = 0 := by rw [← Finset.mul_sum, h4, mul_zero]
          refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h5
          rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, mul_assoc]
        rw [h3, mulVec_zero]; rfl
      have h6 : ∑ i, avg (W := W) (p * H i) * u i k = C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, ∑ i, sb w (p * H i) * u i k := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [avg_apply, mul_assoc, Finset.sum_mul]
      rw [h6, Finset.sum_eq_zero fun w _ => h1 w, mul_zero]
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponent m (H1 i1) ≠ 0 := by
    by_contra h; push Not at h
    exact hi1 (by rw [← sum_homogeneousComponent (H1 i1)]; exact Finset.sum_eq_zero fun i _ => h i)
  let D := e i1 + m
  let H2 : ι → S := fun i => hc D (e i) (H1 i)
  have hH2i : ∀ i, IsInv W (H2 i) := fun i => (hH1i i).hc _ _
  have hH2h : ∀ i, (H2 i).IsHomogeneous (D - e i) := fun i => hc_hom _ _ _
  have hH20 : H2 i1 ≠ 0 := by
    change hc D (e i1) (H1 i1) ≠ 0
    unfold hc; rw [if_pos (by omega), show D - e i1 = m by omega]; exact hm
  have hrel2 : ∀ k, ∑ i, H2 i * u i k = 0 := fun k => by
    have h1 := congrArg (homogeneousComponent D) (hrel1 k)
    rw [map_sum, map_zero] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [mul_comm (H1 i), comp_mul (hu i k), mul_comm]
  let Q : Finset ι → Prop := fun T => ∀ j, ∃ b : ι → S, (∀ i, IsInv W (b i)) ∧ H2 j = ∑ i ∈ T, H2 i * b i
  have hQ : ∃ k, ∃ T, T.card = k ∧ Q T := ⟨_, Finset.univ, rfl, fun j => ⟨Pi.single j 1, fun i => by
    by_cases h : i = j
    · subst h; rw [Pi.single_eq_same, ← C_1]; exact IsInv.C 1
    · rw [Pi.single_eq_of_ne h]; exact IsInv.zero, by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h⟩⟩
  obtain ⟨T, hT1, hT2⟩ := Nat.find_spec hQ
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨b, -, hb⟩ := hT2 i1
    rw [h, Finset.sum_empty] at hb; exact hH20 hb
  obtain ⟨i0, hi0⟩ := hTne
  have hnot : ∀ b : ι → S, (∀ i, IsInv W (b i)) → H2 i0 ≠ ∑ i ∈ T.erase i0, H2 i * b i := by
    intro b hb h
    have h1 : Q (T.erase i0) := by
      intro j
      obtain ⟨b', hb', h2⟩ := hT2 j
      refine ⟨fun i => b' i + b i * b' i0, fun i => (hb' i).add ((hb i).mul (hb' i0)), ?_⟩
      rw [h2, ← Finset.add_sum_erase _ _ hi0, h, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 := Nat.find_min' hQ ⟨_, rfl, h1⟩
    have h4 := Finset.card_erase_lt_of_mem hi0
    omega
  choose b hb hbe using hT2
  let b' : ι → ι → S := fun j => if j ∈ T then Pi.single j 1 else b j
  have hb'e : ∀ j, H2 j = ∑ i ∈ T, H2 i * b' j i := by
    intro j
    by_cases hj : j ∈ T
    · simp only [b', if_pos hj]
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, mul_one]
      · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
      · intro h; exact absurd hj h
    · simp only [b', if_neg hj]; exact hbe j
  refine ⟨i0, fun j => b' j i0, fun k => ?_⟩
  have h1 : H2 i0 * (∑ j, b' j i0 * u j k) + ∑ i ∈ T.erase i0, H2 i * (∑ j, b' j i * u j k) = 0 := by
    rw [Finset.add_sum_erase T (fun i => H2 i * ∑ j, b' j i * u j k) hi0, ← hrel2 k]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [hb'e j]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 := chev' hfin hgen (T.erase i0) (hH2i i0) hH2i (hH2h i0) hH2h hnot h1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h2
  have h3 : b' i0 i0 = 1 := by simp only [b', if_pos hi0, Pi.single_eq_same]
  rwa [h3, one_mul] at h2

/-- more than `n` vectors of length `n` over the polynomial ring have a relation -/
theorem exists_rel {ι : Type} [Fintype ι] (hc : n < Fintype.card ι) (u : ι → Fin n → S) : ∃ H : ι → S, (∃ i, H i ≠ 0) ∧ ∀ k, ∑ i, H i * u i k = 0 := by
  classical
  have h1 : ¬ LinearIndependent S u := fun h => by
    have := h.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at this; omega
  rw [Fintype.not_linearIndependent_iff] at h1
  obtain ⟨H, h2, h3⟩ := h1
  refine ⟨H, h3, fun k => ?_⟩
  have := congrFun h2 k
  rw [Finset.sum_apply] at this; exact this

theorem mem_span_family {ι : Type} [Fintype ι] {M : Type} [AddCommGroup M] [Module S M] {f : ι → M} {x : M} (h : x ∈ Submodule.span S (Set.range f)) : ∃ c : ι → S, x = ∑ i, c i • f i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp h
  exact ⟨c, hc.symm⟩

/-- **Basic invariants exist** for a finite group generated by reflections -/
theorem exists_basicInv (hfin : Finite W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) :
    ∃ (f : Fin n → S) (d : Fin n → ℕ), BasicInv W f d ∧ (∀ i, f i ≠ 0 → 0 < d i) ∧ II W = Ideal.span (Set.range f) := by
  classical
  haveI := hfin
  haveI := Fintype.ofFinite W
  obtain ⟨s, hsX, hsp, hmin⟩ := min_span (R := S) (posInv W)
  have hdeg : ∀ i : s, ∃ m, 0 < m ∧ (i : S).IsHomogeneous m := fun i => (hsX i.2).2
  choose d hd0 hd using hdeg
  have hinv : ∀ i : s, IsInv W (i : S) := fun i => (hsX i.2).1
  have hrange : Set.range (Subtype.val : s → S) = (s : Set S) := Subtype.range_coe
  have hII : II W = Submodule.span S (Set.range (Subtype.val : s → S)) := by rw [hrange, hsp]; rfl
  have hcard : Fintype.card s ≤ n := by
    by_contra hlt
    obtain ⟨H, hH, hrel⟩ := exists_rel (by omega : n < Fintype.card s) fun (i : s) k => pderiv k (i : S)
    obtain ⟨i0, V, hV⟩ := rel_unit hfin hgen (u := fun (i : s) k => pderiv k (i : S)) (e := fun i => d i - 1) (fun i k => (hd i).pderiv) (fun w => ⟨(mat w)ᵀ, fun i x => by
      have h1 := grad_sub (mat w) (i : S) x
      have h2 : NCL.sub (mat w) (i : S) = i := isInv_iff.mp (hinv i) w
      rw [h2] at h1; exact h1.symm⟩) hH hrel
    have h1 : ∀ k, ∃ c : s → S, pderiv k (i0 : S) + ∑ j ∈ Finset.univ.erase i0, V j * pderiv k (j : S) = ∑ l, c l * (l : S) := fun k => by
      obtain ⟨c, hcc⟩ := mem_span_family (f := (Subtype.val : s → S)) (by rw [← hII]; exact hV k)
      exact ⟨c, hcc⟩
    choose c hcc using h1
    have heul : ∀ i : s, ∑ k, X k * pderiv k (i : S) = C (d i : ℂ) * (i : S) := fun i => pext fun x => by
      rw [map_mul, eval_C, ← euler_eval (hd i) x, map_sum]
      simp [dotProduct, grad]
    have h2 : C (d i0 : ℂ) * (i0 : S) + ∑ j ∈ Finset.univ.erase i0, V j * (C (d j : ℂ) * (j : S)) = ∑ l : s, (l : S) * ∑ k, X k * c k l := by
      calc _ = ∑ k, X k * (pderiv k (i0 : S) + ∑ j ∈ Finset.univ.erase i0, V j * pderiv k (j : S)) := by
            simp only [mul_add, Finset.sum_add_distrib, heul, Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← heul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
            simp only [hcc, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    have h3 := congrArg (homogeneousComponent (d i0)) h2
    have h30 : homogeneousComponent (d i0) (C (d i0 : ℂ) * (i0 : S)) = C (d i0 : ℂ) * (i0 : S) := by
      have h4 : (C (d i0 : ℂ) * (i0 : S)).IsHomogeneous (d i0) := by simpa using (isHomogeneous_C (Fin n) (d i0 : ℂ)).mul (hd i0)
      rw [comp_of_hom h4, if_pos rfl]
    rw [map_add, map_sum, map_sum, h30, Finset.sum_congr rfl fun j _ => by rw [show V j * (C (d j : ℂ) * (j : S)) = (j : S) * (V j * C (d j : ℂ)) by ring, comp_mul (hd j)],
      Finset.sum_congr rfl fun l _ => comp_mul (hd l) (d i0) _, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h3
    have h5 : hc (d i0) (d i0) (∑ k, X k * c k i0) = 0 := by
      unfold ComplexParking.hc
      rw [if_pos le_rfl, Nat.sub_self, homogeneousComponent_zero, show ∀ p : S, p.coeff 0 = eval 0 p from fun p => by rw [eval_zero, constantCoeff_eq], map_sum]
      simp
    rw [h5, mul_zero, zero_add] at h3
    refine hmin i0 i0.2 ?_
    have h6 : (i0 : S) = C (d i0 : ℂ)⁻¹ * (∑ l ∈ Finset.univ.erase i0, (l : S) * hc (d i0) (d l) (∑ k, X k * c k l) - ∑ j ∈ Finset.univ.erase i0, (j : S) * hc (d i0) (d j) (V j * C (d j : ℂ))) := by
      rw [← h3, add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast (hd0 i0).ne'), C_1, one_mul]
    have h7 : ∀ g : s → S, ∑ l ∈ Finset.univ.erase i0, (l : S) * g l ∈ Submodule.span S ((s : Set S) \ {(i0 : S)}) := fun g =>
      Submodule.sum_mem _ fun l hl => by
        rw [mul_comm]
        exact Submodule.smul_mem _ (g l) (Submodule.subset_span ⟨l.2, fun h => (Finset.mem_erase.mp hl).1 (Subtype.ext h)⟩)
    have h8 := Submodule.smul_mem _ (C (d i0 : ℂ)⁻¹) (Submodule.sub_mem _ (h7 fun l => ComplexParking.hc (d i0) (d l) (∑ k, X k * c k l)) (h7 fun j => ComplexParking.hc (d i0) (d j) (V j * C (d j : ℂ))))
    rw [smul_eq_mul, ← h6] at h8; exact h8
  obtain ⟨φ⟩ : Nonempty (s ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hcard)
  let F : Fin n → S := fun i => if h : ∃ j, φ j = i then (h.choose : S) else 0
  let e : Fin n → ℕ := fun i => if h : ∃ j, φ j = i then d h.choose else 0
  have hφ : ∀ j : s, F (φ j) = j ∧ e (φ j) = d j := by
    intro j
    have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    have h1 : h.choose = j := φ.injective h.choose_spec
    exact ⟨by simp only [F]; rw [dif_pos h, h1], by simp only [e]; rw [dif_pos h, h1]⟩
  have hFcase : ∀ i, (∃ j : s, φ j = i ∧ F i = j ∧ e i = d j) ∨ F i = 0 := by
    intro i
    by_cases h : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := h; exact Or.inl ⟨j, rfl, hφ j⟩
    · exact Or.inr (by simp only [F, dif_neg h])
  have hspan : II W = Ideal.span (Set.range F) := by
    rw [hII]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨φ j, (hφ j).1⟩
    · rintro _ ⟨i, rfl⟩
      rcases hFcase i with ⟨j, -, h, -⟩ | h
      · rw [h]; exact Submodule.subset_span ⟨j, rfl⟩
      · rw [h]; exact Submodule.zero_mem _
  refine ⟨F, e, ⟨fun i => ?_, fun i => ?_, ?_⟩, fun i hi => ?_, hspan⟩
  · rcases hFcase i with ⟨j, -, h, h'⟩ | h
    · rw [h, h']; exact hd j
    · rw [h]; exact isHomogeneous_zero _ _ _
  · rcases hFcase i with ⟨j, -, h, -⟩ | h
    · rw [h]; exact hinv j
    · rw [h]; exact IsInv.zero
  ·
    have hhom : ∀ m, ∀ p : S, IsInv W p → p.IsHomogeneous m → ∃ q : S, p = aeval F q := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro p hp hpm
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · have h1 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hpm.totalDegree_le)
          exact ⟨C (p.coeff 0), by rw [aeval_C, algebraMap_eq]; exact h1⟩
        · have h1 : p ∈ II W := Ideal.subset_span ⟨hp, m, hm, hpm⟩
          rw [hII] at h1
          obtain ⟨c, hcc⟩ := mem_span_family h1
          have h2 := congrArg (avg (W := W)) hcc
          rw [avg_of hp, map_sum] at h2
          have h3 : p = ∑ i : s, (i : S) * hc m (d i) (avg (W := W) (c i)) := by
            have h4 := congrArg (homogeneousComponent m) h2
            rw [comp_of_hom hpm, if_pos rfl, map_sum] at h4
            rw [h4]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_comm, avg_mul (hinv i), comp_mul (hd i)]
          have h5 : ∀ i : s, ∃ q : S, (i : S) * hc m (d i) (avg (W := W) (c i)) = aeval F q := by
            intro i
            by_cases h6 : d i ≤ m
            · obtain ⟨q, hq⟩ := ih (m - d i) (by have := hd0 i; omega) _ ((avg_isInv (c i)).hc m (d i)) (hc_hom _ _ _)
              exact ⟨X (φ i) * q, by rw [map_mul, aeval_X, (hφ i).1, ← hq]⟩
            · exact ⟨0, by unfold ComplexParking.hc; rw [if_neg h6, mul_zero, map_zero]⟩
          choose q hq using h5
          exact ⟨∑ i, q i, by rw [map_sum, h3]; exact Finset.sum_congr rfl fun i _ => hq i⟩
    intro p hp
    choose q hq using fun m => hhom m (homogeneousComponent m p) (IsInv.comp hp m) (homogeneousComponent_isHomogeneous _ _)
    exact ⟨∑ m ∈ Finset.range (p.totalDegree + 1), q m, by
      rw [map_sum]; conv_lhs => rw [← sum_homogeneousComponent p]
      exact Finset.sum_congr rfl fun m _ => hq m⟩
  · rcases hFcase i with ⟨j, -, h, h'⟩ | h
    · rw [h']; exact hd0 j
    · exact absurd h hi

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

theorem isEquiv_iff {F : Fin n → S} : IsEquiv W F ↔ ∀ (w : W) k, sb w (F k) = ∑ s, C (mat w k s) * F s := by
  constructor
  · intro h w k; refine pext fun x => ?_
    rw [eval_sb]; refine (congrFun (h w x) k).trans ?_
    simp [mulVec, dotProduct]
  · intro h w x; funext k
    rw [← eval_sb, h]; simp [mulVec, dotProduct]

theorem IsEquiv.comp {F : Fin n → S} (hF : IsEquiv W F) (m : ℕ) : IsEquiv W fun k => homogeneousComponent m (F k) :=
  isEquiv_iff.mpr fun w k => by
    rw [← comp_sb, isEquiv_iff.mp hF, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [comp_mul (isHomogeneous_C (Fin n) (mat w k s))]; unfold hc; rw [if_pos (Nat.zero_le _), Nat.sub_zero]

theorem IsEquiv.hc {F : Fin n → S} (hF : IsEquiv W F) (m d : ℕ) : IsEquiv W fun k => hc m d (F k) := by
  unfold ComplexParking.hc
  by_cases h : d ≤ m
  · simp only [if_pos h]; exact hF.comp _
  · simp only [if_neg h]; intro w x; funext k; simp [mulVec, dotProduct]

section

variable [Fintype W]

/-- the average of a vector field -/
noncomputable def avgV (W : Subgroup (GL (Fin n) ℂ)) [Fintype W] (F : Fin n → S) (k : Fin n) : S := C (Fintype.card W : ℂ)⁻¹ * ∑ w : W, ∑ s, C (mat w⁻¹ k s) * sb w (F s)

theorem mat_mul_apply (w u : W) (k s : Fin n) : mat (w * u) k s = ∑ t, mat w k t * mat u t s := by
  rw [ComplexParking.mat_mul, Matrix.mul_apply]

theorem avgV_equiv (F : Fin n → S) : IsEquiv W (avgV W F) := isEquiv_iff.mpr fun u k => by
  simp only [avgV]
  rw [map_mul, sb_C, map_sum]
  simp only [mul_left_comm (C (mat u k _)) (C (Fintype.card W : ℂ)⁻¹)]
  rw [← Finset.mul_sum]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
  rw [Equiv.coe_mulRight, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, sb_C, sb_mul]
  simp only [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp only [← C_mul]
  rw [← map_sum, ← mat_mul_apply]
  congr 3; group

theorem avgV_of {F : Fin n → S} (hF : IsEquiv W F) : avgV W F = F := by
  funext k
  have h1 : ∀ w : W, ∑ s, C (mat w⁻¹ k s) * sb w (F s) = F k := by
    intro w
    simp only [isEquiv_iff.mp hF, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_eq, C_1, one_mul]
    · intro t _ ht
      simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_ne (Ne.symm ht), C_0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [avgV, Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← map_natCast (C : ℂ →+* S), ← C_mul, inv_mul_cancel₀ cardW, C_1, one_mul]

theorem avgV_add (F G : Fin n → S) (k : Fin n) : avgV W (fun k => F k + G k) k = avgV W F k + avgV W G k := by
  simp only [avgV, map_add, mul_add, Finset.sum_add_distrib]

theorem avgV_sum {ι : Type} (T : Finset ι) (F : ι → Fin n → S) (k : Fin n) : avgV W (fun k => ∑ i ∈ T, F i k) k = ∑ i ∈ T, avgV W (F i) k := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [avgV]
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    rw [avgV_add (W := W) (F a) (fun k => ∑ i ∈ T, F i k), ih]

theorem avgV_inv {f : S} (hf : IsInv W f) (F : Fin n → S) (k : Fin n) : avgV W (fun k => f * F k) k = f * avgV W F k := by
  simp only [avgV, map_mul, isInv_iff.mp hf]
  rw [mul_left_comm]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s _ => by ring

theorem avgV_field (p : S) {F : Fin n → S} (hF : IsEquiv W F) (k : Fin n) : avgV W (fun k => p * F k) k = avg (W := W) p * F k := by
  have h1 : ∀ w : W, ∑ s, C (mat w⁻¹ k s) * sb w (F s) = F k := by
    intro w
    simp only [isEquiv_iff.mp hF, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single k]
    · simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_eq, C_1, one_mul]
    · intro t _ ht
      simp only [← mul_assoc, ← C_mul]
      rw [← Finset.sum_mul, ← map_sum, ← mat_mul_apply, inv_mul_cancel, mat_one, one_apply_ne (Ne.symm ht), C_0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [avgV, avg_apply, map_mul]
  rw [mul_assoc, Finset.sum_mul]
  refine congrArg (C (Fintype.card W : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun w _ => ?_)
  rw [← h1 w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

end

/-- **Basic equivariant fields exist** for a finite irreducible group that is generated by reflections -/
theorem exists_basicFields (hW : IsFinIrr W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) {f : Fin n → S} {d : Fin n → ℕ}
    (hf : BasicInv W f d) (hpos : ∀ i, f i ≠ 0 → 0 < d i) (hII : II W = Ideal.span (Set.range f)) :
    ∃ (θ : Fin n → Fin n → S) (ds : Fin n → ℕ), BasicFields W f θ ds := by
  classical
  have hfin := hW.finite
  haveI := hfin
  haveI := Fintype.ofFinite W
  have hconst : ∀ F : Fin n → S, IsEquiv W F → ∀ k, homogeneousComponent 0 (F k) = 0 := by
    intro F hF
    let a : Fin n → ℂ := fun k => (F k).coeff 0
    have h1 : ∀ k, homogeneousComponent 0 (F k) = C (a k) := fun k => homogeneousComponent_zero _
    have h2 : ∀ w : W, mat w *ᵥ a = a := by
      intro w
      have h3 := hF.comp 0 w 0
      simp only [h1, eval_C] at h3; exact h3.symm
    have h4 : a = 0 := by
      by_contra ha
      obtain ⟨w0, hw0⟩ := hW.nontriv
      rcases hW.irr (Submodule.span ℂ {a}) (fun w x hx => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [mulVec_smul, h2]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)) with h | h
      · exact ha (Submodule.span_singleton_eq_bot.mp h)
      · refine hw0 (mat_ext fun x => ?_)
        have hx : x ∈ Submodule.span ℂ {a} := by rw [h]; trivial
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [mulVec_smul, h2]
    intro k; rw [h1, h4]; simp
  let X : Set (Fin n → S) := {F | IsEquiv W F ∧ ∃ m, ∀ k, (F k).IsHomogeneous (m + 1)}
  obtain ⟨s, hsX, hsp, hmin⟩ := min_span (R := S) X
  have hdeg : ∀ i : s, ∃ m, ∀ k, ((i : Fin n → S) k).IsHomogeneous (m + 1) := fun i => (hsX i.2).2
  choose e he using hdeg
  have heq : ∀ i : s, IsEquiv W (i : Fin n → S) := fun i => (hsX i.2).1
  have hrange : Set.range (Subtype.val : s → (Fin n → S)) = (s : Set (Fin n → S)) := Subtype.range_coe
  have hall : ∀ F, IsEquiv W F → ∃ c : s → S, ∀ k, F k = ∑ i, c i * (i : Fin n → S) k := by
    intro F hF
    have h1 : F ∈ Submodule.span S X := by
      obtain ⟨M, hM⟩ : ∃ M, ∀ k, (F k).totalDegree < M := ⟨(Finset.univ.sup fun k => (F k).totalDegree) + 1, fun k => Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (F k).totalDegree) (Finset.mem_univ k))⟩
      have h2 : F = ∑ m ∈ Finset.range M, fun k => homogeneousComponent (m + 1) (F k) := by
        funext k
        rw [Finset.sum_apply]
        have h3 : F k = ∑ m ∈ Finset.range (M + 1), homogeneousComponent m (F k) := by
          conv_lhs => rw [← sum_homogeneousComponent (F k)]
          refine Finset.sum_subset (Finset.range_subset_range.mpr (by have := hM k; omega)) fun m _ hm => homogeneousComponent_eq_zero _ _ ?_
          rw [Finset.mem_range] at hm; omega
        rw [Finset.sum_range_succ', hconst F hF, add_zero] at h3
        exact h3
      rw [h2]
      exact Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨hF.comp (m + 1), m, fun k => homogeneousComponent_isHomogeneous _ _⟩
    rw [← hsp, ← hrange] at h1
    obtain ⟨c, hcc⟩ := mem_span_family h1
    exact ⟨c, fun k => by rw [hcc, Finset.sum_apply]; rfl⟩
  have hcard : Fintype.card s ≤ n := by
    by_contra hlt
    obtain ⟨H, hH, hrel⟩ := exists_rel (by omega : n < Fintype.card s) fun (i : s) => (i : Fin n → S)
    obtain ⟨i0, V, hV⟩ := rel_unit hfin hgen (u := fun (i : s) => (i : Fin n → S)) (e := fun i => e i + 1) he (fun w => ⟨mat w⁻¹, fun i x => by
      have h1 := heq i w x
      change mat w⁻¹ *ᵥ (fun k => eval (mat w *ᵥ x) ((i : Fin n → S) k)) = _
      rw [h1, ← mat_mulVec, inv_mul_cancel]
      change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ = _
      rw [one_mulVec]⟩) hH hrel
    have h1 : ∀ k, ∃ c : Fin n → S, (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, V j * (j : Fin n → S) k = ∑ l, c l * f l := fun k => by
      obtain ⟨c, hcc⟩ := mem_span_family (f := f) (show (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, V j * (j : Fin n → S) k ∈ Submodule.span S (Set.range f) from (hII ▸ hV k : _ ∈ Ideal.span (Set.range f)))
      exact ⟨c, hcc⟩
    choose c hcc using h1
    have h2 : ∀ k, (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, avg (W := W) (V j) * (j : Fin n → S) k = ∑ l, f l * avgV W (fun k => c k l) k := by
      intro k
      have h3 := congrArg (fun G : Fin n → S => avgV W G k) (funext hcc)
      beta_reduce at h3
      rw [avgV_add (W := W) (fun k => (i0 : Fin n → S) k) (fun k => ∑ j ∈ Finset.univ.erase i0, V j * (j : Fin n → S) k), avgV_sum, avgV_sum, avgV_of (heq i0)] at h3
      rw [Finset.sum_congr rfl fun j _ => (avgV_field (V j) (heq j) k).symm, h3]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← avgV_inv (hf.inv l)]
      congr 1; funext k'; ring
    have h4 : ∀ k, (i0 : Fin n → S) k + ∑ j ∈ Finset.univ.erase i0, hc (e i0 + 1) (e j + 1) (avg (W := W) (V j)) * (j : Fin n → S) k
        = ∑ l, f l * hc (e i0 + 1) (d l) (avgV W (fun k => c k l) k) := by
      intro k
      have h5 := congrArg (homogeneousComponent (e i0 + 1)) (h2 k)
      rw [map_add, map_sum, map_sum, comp_of_hom (he i0 k), if_pos rfl, Finset.sum_congr rfl fun l _ => comp_mul (hf.hom l) (e i0 + 1) _] at h5
      rw [← h5]; congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (avg (W := W) (V j)), comp_mul (he j k), mul_comm]
    have h6 : ∀ l, ∃ g : s → S, g i0 = 0 ∧ ∀ k, f l * hc (e i0 + 1) (d l) (avgV W (fun k => c k l) k) = ∑ i, g i * (i : Fin n → S) k := by
      intro l
      by_cases hl : f l = 0
      · exact ⟨0, rfl, fun k => by rw [hl]; simp⟩
      by_cases hdl : d l ≤ e i0 + 1
      · have hG : IsEquiv W fun k => hc (e i0 + 1) (d l) (avgV W (fun k => c k l) k) := (avgV_equiv _).hc _ _
        obtain ⟨g, hg⟩ := hall _ hG
        refine ⟨fun i => f l * hc (e i0 + 1 - d l) (e i + 1) (g i), ?_, fun k => ?_⟩
        · have := hpos l hl
          beta_reduce; unfold ComplexParking.hc; rw [if_neg (by omega), mul_zero]
        · have h7 := congrArg (homogeneousComponent (e i0 + 1 - d l)) (hg k)
          rw [comp_of_hom (hc_hom _ _ _), if_pos rfl, map_sum] at h7
          rw [h7, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (g i), comp_mul (he i k)]; ring
      · exact ⟨0, rfl, fun k => by unfold ComplexParking.hc; rw [if_neg hdl]; simp⟩
    choose g hg0 hg using h6
    refine hmin i0 i0.2 ?_
    have h8 : (i0 : Fin n → S) = ∑ j ∈ Finset.univ.erase i0, ((∑ l, g l j) - hc (e i0 + 1) (e j + 1) (avg (W := W) (V j))) • (j : Fin n → S) := by
      funext k
      rw [Finset.sum_apply]
      have h9 := h4 k
      rw [Finset.sum_congr rfl fun l _ => hg l k, Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h9
      simp only [hg0, zero_mul, Finset.sum_const_zero, zero_add] at h9
      rw [eq_sub_of_add_eq h9, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_mul]
    have h10 : ∑ j ∈ Finset.univ.erase i0, ((∑ l, g l j) - hc (e i0 + 1) (e j + 1) (avg (W := W) (V j))) • (j : Fin n → S) ∈ Submodule.span S ((s : Set (Fin n → S)) \ {(i0 : Fin n → S)}) :=
      Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.2, fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)⟩)
    rw [← h8] at h10; exact h10
  obtain ⟨φ⟩ : Nonempty (s ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hcard)
  let F : Fin n → Fin n → S := fun i => if h : ∃ j, φ j = i then (h.choose : Fin n → S) else 0
  let ds : Fin n → ℕ := fun i => if h : ∃ j, φ j = i then e h.choose else 0
  have hφ : ∀ j : s, F (φ j) = j ∧ ds (φ j) = e j := by
    intro j
    have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
    have h1 : h.choose = j := φ.injective h.choose_spec
    exact ⟨by simp only [F]; rw [dif_pos h, h1], by simp only [ds]; rw [dif_pos h, h1]⟩
  have hFcase : ∀ i, (∃ j : s, φ j = i ∧ F i = j ∧ ds i = e j) ∨ ((¬ ∃ j, φ j = i) ∧ F i = 0) := by
    intro i
    by_cases h : ∃ j, φ j = i
    · obtain ⟨j, rfl⟩ := h; exact Or.inl ⟨j, rfl, hφ j⟩
    · exact Or.inr ⟨h, by simp only [F, dif_neg h]⟩
  refine ⟨F, ds, fun i k => ?_, fun i => ?_, fun G hG => ?_⟩
  · rcases hFcase i with ⟨j, -, h, h'⟩ | ⟨-, h⟩
    · rw [h, h']; exact he j k
    · rw [h]; exact isHomogeneous_zero _ _ _
  · rcases hFcase i with ⟨j, -, h, -⟩ | ⟨-, h⟩
    · rw [h]; exact heq j
    · rw [h]; intro w x; funext k; simp [mulVec, dotProduct]
  · obtain ⟨c, hcc⟩ := hall G hG
    choose q hq using fun i => hf.gen (avg (W := W) (c i)) (avg_isInv (c i))
    have h1 : ∀ k, G k = ∑ i : s, aeval f (q i) * (i : Fin n → S) k := by
      intro k
      have h3 := congrArg (fun G : Fin n → S => avgV W G k) (funext hcc)
      beta_reduce at h3
      rw [avgV_sum, avgV_of hG] at h3
      rw [h3]
      exact Finset.sum_congr rfl fun i _ => by rw [avgV_field (c i) (heq i) k, hq]
    refine ⟨fun i => if h : ∃ j, φ j = i then q h.choose else 0, fun k => ?_⟩
    rw [h1 k]
    refine Finset.sum_of_injOn φ φ.injective.injOn (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun i _ hi => ?_) (fun j _ => ?_)
    · have h2 : ¬ ∃ j, φ j = i := fun ⟨j, hj⟩ => hi ⟨j, Finset.mem_coe.mpr (Finset.mem_univ _), hj⟩
      beta_reduce; rw [dif_neg h2, map_zero, zero_mul]
    · have h : ∃ j', φ j' = φ j := ⟨j, rfl⟩
      have h2 : h.choose = j := φ.injective h.choose_spec
      beta_reduce; rw [dif_pos h, h2, (hφ j).1]

/-- **basic invariants and basic fields exist** for each finite irreducible group that is generated by reflections -/
theorem exists_basic (hW : IsFinIrr W) (hgen : Subgroup.closure {r : W | IsRefl r} = ⊤) :
    ∃ (f : Fin n → S) (d : Fin n → ℕ) (θ : Fin n → Fin n → S) (ds : Fin n → ℕ), BasicInv W f d ∧ BasicFields W f θ ds := by
  obtain ⟨f, d, hf, h1, h2⟩ := exists_basicInv hW.finite hgen
  obtain ⟨θ, ds, hθ⟩ := exists_basicFields hW hgen hf h1 h2
  exact ⟨f, d, θ, ds, hf, hθ⟩

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix Filter Topology

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (grad hom_eval)

variable {n : ℕ}

local notation "S" => MvPolynomial (Fin n) ℂ

/-- the Jacobian matrix of a system of polynomials -/
noncomputable def Jac (f : Fin n → S) (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i s => eval x (pderiv s (f i))

theorem Jac_smul {f : Fin n → S} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (t : ℂ) (x : Fin n → ℂ) : Jac f (t • x) = diagonal (fun i => t ^ (d i - 1)) * Jac f x := by
  ext i s
  rw [diagonal_mul]; exact hom_eval ((hf i).pderiv) t x

end ComplexParking

end

section

set_option linter.unusedSectionVars false

open MvPolynomial Module Matrix

namespace ComplexParking

open NCL NCL.CRG

open NCL.Dat (hom_eval)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

local notation "S" => MvPolynomial (Fin n) ℂ

theorem perm_le {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {a b : Fin n → ℕ} (hA : ∀ i j, Continuous fun t => A t i j) (hdet : (A 1).det ≠ 0)
    (hs : ∀ t : ℂ, t ≠ 0 → ∀ i j, A t i j * t ^ b j = t ^ a i * A 1 i j) : ∃ σ : Equiv.Perm (Fin n), ∀ j, b j ≤ a (σ j) := by
  rw [det_apply'] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun j => ?_⟩
  have h1 : A 1 (σ j) j ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) j (Finset.mem_univ j)
  by_contra hlt
  have h2 : (fun t : ℂ => A t (σ j) j * t ^ (b j - a (σ j))) = fun _ => A 1 (σ j) j := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ)) ((hA _ _).mul (continuous_id.pow _)) continuous_const fun t ht => ?_
    have ht : t ≠ 0 := ht
    have h3 := hs t ht (σ j) j
    rw [show b j = (b j - a (σ j)) + a (σ j) by omega, pow_add, ← mul_assoc, mul_comm (t ^ a (σ j))] at h3
    exact mul_right_cancel₀ (pow_ne_zero _ ht) h3
  have h5 := congrFun h2 0
  beta_reduce at h5
  rw [zero_pow (by omega), mul_zero] at h5
  exact h1 h5.symm

theorem perm_eq {a b : Fin n → ℕ} (h1 : ∃ σ : Equiv.Perm (Fin n), ∀ j, b j ≤ a (σ j)) (h2 : ∃ σ : Equiv.Perm (Fin n), ∀ j, a j ≤ b (σ j)) : ∃ σ : Equiv.Perm (Fin n), ∀ j, b j = a (σ j) := by
  obtain ⟨σ, h1⟩ := h1; obtain ⟨τ, h2⟩ := h2
  have h3 : ∑ j, b j ≤ ∑ j, a (σ j) := Finset.sum_le_sum fun j _ => h1 j
  have h4 : ∑ j, a j ≤ ∑ j, b (τ j) := Finset.sum_le_sum fun j _ => h2 j
  rw [Equiv.sum_comp τ] at h4
  have h5 := Equiv.sum_comp σ a
  exact ⟨σ, fun j => (Finset.sum_eq_sum_iff_of_le fun j _ => h1 j).mp (by omega) j (Finset.mem_univ j)⟩

/-- the fields for one system of basic invariants serve for each other system -/
theorem fields_change {f f' : Fin n → S} {d d' : Fin n → ℕ} {θ : Fin n → Fin n → S} {ds : Fin n → ℕ} (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f' θ ds) : BasicFields W f θ ds := by
  refine ⟨hθ.hom, hθ.equiv, fun F hF => ?_⟩
  obtain ⟨a, ha⟩ := hθ.gen F hF
  have h1 : ∀ j, ∃ b, aeval f' (a j) = aeval f b := fun j => hf.gen _ fun w x => by
    rw [eval_aeval, eval_aeval]; exact congrArg (fun y => eval y (a j)) (funext fun i => hf'.inv i w x)
  choose b hb using h1
  exact ⟨b, fun s => by rw [ha s]; exact Finset.sum_congr rfl fun j _ => by rw [hb]⟩

section

variable {f f' : Fin n → MvPolynomial (Fin n) ℂ} {d d' : Fin n → ℕ} {θ θ' : Fin n → Fin n → MvPolynomial (Fin n) ℂ} {ds ds' : Fin n → ℕ}

theorem Jac_ne (hfin : Finite W) (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) {v : Fin n → ℂ} (hv : ∀ w : W, mat w *ᵥ v = v → w = 1) :
    (Jac f v).det ≠ 0 ∧ (Matrix.of fun s j => eval v (θ j s)).det ≠ 0 := by
  haveI := hfin
  haveI := Fintype.ofFinite W
  let D : PDat (Fin n) W := { ρ := (Units.coeHom (Matrix (Fin n) (Fin n) ℂ)).comp W.subtype, c := 1, p := f, q := θ, gen := fun p hp => hf.gen p hp, qgen := fun F hF => hθ.gen F hF }
  exact ⟨D.det_J_ne_zero v hv, D.det_Tm_ne v hv⟩

theorem degrees_le (hfin : Finite W) (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f θ ds) : ∃ σ : Equiv.Perm (Fin n), ∀ j, d' j ≤ d (σ j) := by
  obtain ⟨v, hv⟩ := exists_reg hfin
  have hJ := (Jac_ne hfin hf hθ hv).1
  have hJ' := (Jac_ne hfin hf' (fields_change hf' hf hθ) hv).1
  choose φ hφ using fun i => hf'.gen (f i) (hf.inv i)
  let P' : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f' i)
  have hchain : ∀ x, Jac f x = Jac φ (P' x) * Jac f' x := by
    intro x; ext i s
    change eval x (pderiv s (f i)) = _
    rw [hφ i, NCBez.pderiv_aeval, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, eval_aeval]; rfl
  have hd : ∀ i, 0 < d i := fun i => deg_pos hfin hf hθ i
  have hd' : ∀ i, 0 < d' i := fun i => deg_pos hfin hf' (fields_change hf' hf hθ) i
  obtain ⟨σ, hσ⟩ := perm_le (A := fun t => Jac φ (P' (t • v))) (a := fun i => d i - 1) (b := fun i => d' i - 1) (fun i j => by
      have e1 : Continuous fun t : ℂ => P' (t • v) := continuous_pi fun k => (MvPolynomial.continuous_eval (f' k)).comp (continuous_id.smul continuous_const)
      exact (MvPolynomial.continuous_eval (pderiv j (φ i))).comp e1)
    (by rw [one_smul]; intro h0; exact hJ (by rw [hchain, det_mul, h0, zero_mul]))
    (fun t _ i j => by
      beta_reduce
      rw [one_smul]
      have h1 : Jac φ (P' (t • v)) * diagonal (fun i => t ^ (d' i - 1)) * Jac f' v = diagonal (fun i => t ^ (d i - 1)) * Jac φ (P' v) * Jac f' v := by
        rw [mul_assoc, ← Jac_smul hf'.hom, ← hchain, mul_assoc, ← hchain, Jac_smul hf.hom]
      have hu : IsUnit (Jac f' v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ')
      have h2 := congrFun (congrFun (hu.mul_left_injective h1) i) j
      rwa [mul_diagonal, diagonal_mul] at h2)
  exact ⟨σ, fun j => by have := hσ j; have := hd (σ j); have := hd' j; omega⟩

/-- **the degrees of the basic invariants are unique** -/
theorem degrees_unique (hfin : Finite W) (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f θ ds) : ∃ σ : Equiv.Perm (Fin n), ∀ j, d' j = d (σ j) :=
  perm_eq (degrees_le hfin hf hf' hθ) (degrees_le hfin hf' hf (fields_change hf' hf hθ))

theorem codegrees_le (hfin : Finite W) (hf : BasicInv W f d) (hθ : BasicFields W f θ ds) (hθ' : BasicFields W f θ' ds') : ∃ σ : Equiv.Perm (Fin n), ∀ j, ds j ≤ ds' (σ j) := by
  obtain ⟨v, hv⟩ := exists_reg hfin
  let T : (Fin n → Fin n → S) → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun θ x => Matrix.of fun s j => eval x (θ j s)
  have hT : (T θ v).det ≠ 0 := (Jac_ne hfin hf hθ hv).2
  have hT' : (T θ' v).det ≠ 0 := (Jac_ne hfin hf hθ' hv).2
  choose a ha using fun j => hθ.gen (θ' j) (hθ'.equiv j)
  let P : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f i)
  let A : ℂ → Matrix (Fin n) (Fin n) ℂ := fun t => Matrix.of fun i j => eval (P (t • v)) (a j i)
  have hAT : ∀ t : ℂ, T θ' (t • v) = T θ (t • v) * A t := by
    intro t; ext s j
    change eval (t • v) (θ' j s) = _
    rw [ha j s, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_aeval, mul_comm]; rfl
  have hsm : ∀ {θ : Fin n → Fin n → S} {ds : Fin n → ℕ}, (∀ j s, (θ j s).IsHomogeneous (ds j + 1)) → ∀ t : ℂ, T θ (t • v) = T θ v * diagonal fun j => t ^ (ds j + 1) := by
    intro θ ds h t; ext s j
    rw [mul_diagonal]; exact (hom_eval (h j s) t v).trans (mul_comm _ _)
  obtain ⟨σ, hσ⟩ := perm_le (A := fun t => (A t)ᵀ) (a := fun i => ds' i + 1) (b := fun i => ds i + 1) (fun i j => by
      have e1 : Continuous fun t : ℂ => P (t • v) := continuous_pi fun k => (MvPolynomial.continuous_eval (f k)).comp (continuous_id.smul continuous_const)
      exact (MvPolynomial.continuous_eval (a i j)).comp e1)
    (by rw [det_transpose]; intro h0; refine hT' ?_; have := hAT 1; rw [one_smul] at this; rw [this, det_mul, h0, mul_zero])
    (fun t _ i j => by
      have h1 : T θ v * (diagonal (fun j => t ^ (ds j + 1)) * A t) = T θ v * (A 1 * diagonal fun j => t ^ (ds' j + 1)) := by
        have h2 := hAT 1
        rw [one_smul] at h2
        rw [← mul_assoc, ← hsm hθ.hom, ← hAT, ← mul_assoc, ← h2, hsm hθ'.hom]
      have hu : IsUnit (T θ v) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT)
      have h2 := congrFun (congrFun (hu.mul_right_injective h1) j) i
      rw [diagonal_mul, mul_diagonal] at h2
      rw [transpose_apply, transpose_apply, mul_comm, h2, mul_comm])
  exact ⟨σ, fun j => by have := hσ j; omega⟩

/-- **the codegrees are unique** -/
theorem codegrees_unique (hfin : Finite W) (hf : BasicInv W f d) (hf' : BasicInv W f' d') (hθ : BasicFields W f θ ds) (hθ' : BasicFields W f' θ' ds') : ∃ σ : Equiv.Perm (Fin n), ∀ j, ds' j = ds (σ j) :=
  perm_eq (codegrees_le hfin hf (fields_change hf hf' hθ') hθ) (codegrees_le hfin hf hθ (fields_change hf hf' hθ'))

end

/-- a finite irreducible complex reflection group, not trivial -/
structure IsCRG (W : Subgroup (GL (Fin n) ℂ)) : Prop extends IsFinIrr W where
  gen : Subgroup.closure {r : W | IsRefl r} = ⊤

/-- `d` is a list of the degrees of `W` -/
def IsDegrees (W : Subgroup (GL (Fin n) ℂ)) (d : Fin n → ℕ) : Prop := ∃ f, BasicInv W f d

/-- `ds` is a list of the codegrees of `W` -/
def IsCodegrees (W : Subgroup (GL (Fin n) ℂ)) (ds : Fin n → ℕ) : Prop := ∃ f d θ, BasicInv W f d ∧ BasicFields W f θ ds

theorem degrees_perm (hW : IsCRG W) {d d' : Fin n → ℕ} (h : IsDegrees W d) (h' : IsDegrees W d') : ∃ σ : Equiv.Perm (Fin n), ∀ j, d' j = d (σ j) := by
  obtain ⟨f, d0, θ, ds, hf, hθ⟩ := exists_basic hW.toIsFinIrr hW.gen
  obtain ⟨g, hg⟩ := h; obtain ⟨g', hg'⟩ := h'
  exact degrees_unique hW.finite hg hg' (fields_change hg hf hθ)

theorem codegrees_perm (hW : IsCRG W) {ds ds' : Fin n → ℕ} (h : IsCodegrees W ds) (h' : IsCodegrees W ds') : ∃ σ : Equiv.Perm (Fin n), ∀ j, ds' j = ds (σ j) := by
  obtain ⟨f, d, θ, hf, hθ⟩ := h; obtain ⟨f', d', θ', hf', hθ'⟩ := h'
  exact codegrees_unique hW.finite hf hf' hθ hθ'

/-- the duality for one list of degrees and one list of codegrees -/
theorem duality_iff_lists (hW : IsCRG W) {h : ℕ} {d ds : Fin n → ℕ} (hd : IsDegrees W d) (hds : IsCodegrees W ds) :
    IsDuality W h ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + ds (σ i) = h := by
  constructor
  · rintro ⟨f, d0, θ, ds0, hf, hθ, h0⟩
    obtain ⟨σ, h1⟩ := degrees_perm hW ⟨f, hf⟩ hd
    obtain ⟨τ, h2⟩ := codegrees_perm hW hds ⟨f, d0, θ, hf, hθ⟩
    exact ⟨σ.trans τ, fun i => by rw [h1, Equiv.trans_apply, ← h2]; exact h0 _⟩
  · rintro ⟨σ, h0⟩
    obtain ⟨f, hf⟩ := hd
    obtain ⟨f', d', θ, hf', hθ⟩ := hds
    have hθ2 := fields_change hf hf' hθ
    refine ⟨f, d, fun j => θ (σ j), fun j => ds (σ j), hf, ⟨fun j => hθ2.hom (σ j), fun j => hθ2.equiv (σ j), fun F hF => ?_⟩, h0⟩
    obtain ⟨a, ha⟩ := hθ2.gen F hF
    exact ⟨fun j => a (σ j), fun i => by rw [ha]; exact (Equiv.sum_comp σ fun j => aeval f (a j) * θ j i).symm⟩

end ComplexParking

end

