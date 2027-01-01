/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OmRLin
public import Library.MilnorTools.PosoddOfBase

@[expose] public section

/-!
# Type D_n, odd m: wall flat fields with real dual periods, and the positivity statement

HAND PROOF. `n ≥ 4`. The simple roots are `dv i = e_i - e_(i+1)` for the nodes before the last one and `e_(n-2) + e_(n-1)` for the last node (the coordinates are counted from `0`); this gives the pairings `inner_dv_lt`, `inner_dv_last`.
(1) `mem_ch`: `x` is in the open chamber if and only if `x_j < x_i` and `x_i + x_j > 0` for all `i < j`. From the simple inequalities the coordinates fall along the index, and `x_i + x_j ≥ x_(n-2) + x_(n-1) > 0` for `i < j`. The converse takes special pairs. `mem_clo`: the closed chamber satisfies the weak
inequalities, because they define a closed set.
(2) `wallflat`: let `W_i` be the fields of the structure `WF`. The field `W_i`, read on the Euclidean space, satisfies the flat equation in the chamber: its derivative is the one of `WF.rf`, compared coordinate by coordinate. On the wall of the root `i` the function `⟨x, W_i(x)⟩` has the limit that `WF.wall` gives.
(3) `col_step`: along the diagram the colour changes at each edge, and the two last nodes are both joined to the node `n - 3`. By induction along the chain the colour of each node is given by the colour of the first node and the parity of the number `pc i`.
(4) `HV.neg`: if `l` has real periods, then `-l` has, because the kernel is linear in `l`; the height changes its sign.
(5) `baseReal`: take the fields `W_i` (`WF_ex`), the base point `v0` of the chamber and the dual basis `ℓ_i` of the vectors `W_i(v0)`. By `dual_HV` the vector `th(pc i) ℓ_i` has real periods, where `th` is `1` or `i` by the parity. By (3) and `i^m = ± i` for odd `m`, one constant `e` (it is `1` or `i`)
satisfies `e / ph_i = ± th(pc i)` for all `i`. So by (4) the vectors `(e / ph_i) ℓ_i` have real periods. This is the sentence `BaseReal`.
(6) `dnpos`: the statement `POSODDS` for the Cartan matrix of `D_n` and odd `m` follows from (5) by `posodd_of_base`.

FIDELITY. This is a support file. It states no printed result: `dnpos` is the case of the type `D_n`, `n ≥ 4`, `m` odd, of a positivity statement that other files use. The analytic facts in (2), (5) and (6) (`WF_ex`, `WF.wall`, `dual_HV`, `posodd_of_base`) are proved in the imported files.
-/

open FOLDU THMRED Metric Set Filter Topology

open scoped InnerProductSpace

namespace DNPOS

variable (n : ℕ) [hn : Fact (4 ≤ n)]

/-- coordinates of the real space -/
def co (x : ED n) : RV n := fun k => x k

omit hn in
theorem co_cont : Continuous (co n) := by unfold co; fun_prop

omit hn in
theorem toC_co (x : ED n) : toC n (x, 0) = Zc (co n x) := by funext k; apply Complex.ext <;> simp [toC, Zc, co]

theorem inner_dv_lt {i : Fin n} (h : i.val + 1 < n) (x : ED n) : ⟪dv n i, x⟫_ℝ = x i - x ⟨i.val + 1, h⟩ := by
  rw [dv_lt n h, inner_sub_left, inner_ev, inner_ev]

theorem inner_dv_last {i : Fin n} (h : ¬ i.val + 1 < n) (x : ED n) : ⟪dv n i, x⟫_ℝ = x (ix n 2 (by have := hn.out; omega)) + x (ix n 1 le_rfl) := by
  rw [dv_last n h, inner_add_left, inner_ev, inner_ev]

theorem mem_ch (x : ED n) : x ∈ chamber (dv n) ↔ co n x ∈ ChR n := by
  have hn4 := hn.out
  constructor
  · intro hx
    have h1 : ∀ i : Fin n, ∀ h : i.val + 1 < n, x ⟨i.val + 1, h⟩ < x i := fun i h => by have := hx i; rw [inner_dv_lt n h] at this; linarith
    have h2 : 0 < x (ix n 2 (by omega)) + x (ix n 1 le_rfl) := by
      have := hx (ix n 1 le_rfl); rwa [inner_dv_last n (by simp only [ix]; omega)] at this
    have h3 : ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d → x j ≤ x i := by
      intro d
      induction d with
      | zero => intro i j h; rw [Fin.ext (by omega : j.val = i.val)]
      | succ d ih =>
        intro i j h
        have h4 := ih i ⟨i.val + d, by have := j.2; omega⟩ rfl
        have h5 := h1 ⟨i.val + d, by have := j.2; omega⟩ (by have := j.2; simp only; omega)
        have : (⟨i.val + d + 1, by have := j.2; omega⟩ : Fin n) = j := Fin.ext (by simp only; omega)
        rw [this] at h5; linarith
    intro i j h
    have hij := Fin.lt_def.1 h
    have hj := j.2
    refine ⟨?_, ?_⟩
    · have h4 := h1 i (by omega)
      have h5 := h3 (j.val - (i.val + 1)) ⟨i.val + 1, by omega⟩ j (by simp only; omega)
      show x j < x i; linarith
    · have h4 := h3 (n - 1 - j.val) j (ix n 1 le_rfl) (by simp only [ix]; omega)
      have h5 := h3 (n - 2 - i.val) i (ix n 2 (by omega)) (by simp only [ix]; omega)
      show 0 < x i + x j; linarith
  · intro hx i
    by_cases h : i.val + 1 < n
    · rw [inner_dv_lt n h]; have := (hx i ⟨i.val + 1, h⟩ (Fin.lt_def.2 (by simp))).1; exact sub_pos.2 this
    · rw [inner_dv_last n h]; exact (hx (ix n 2 (by omega)) (ix n 1 le_rfl) (Fin.lt_def.2 (by simp only [ix]; omega))).2

theorem mem_clo {y : ED n} (hy : y ∈ closure (chamber (dv n))) : co n y ∈ ChC n := by
  have hc : IsClosed {y : ED n | co n y ∈ ChC n} := by
    have : {y : ED n | co n y ∈ ChC n} = ⋂ i, ⋂ j, {y : ED n | i < j → co n y j ≤ co n y i ∧ 0 ≤ co n y i + co n y j} := by ext; simp [ChC]
    rw [this]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases h : i < j
    · simp only [h, true_imp_iff]
      have c := fun i => (continuous_apply i).comp (co_cont n)
      exact (isClosed_le (c j) (c i)).inter (isClosed_le continuous_const ((c i).add (c j)))
    · simp [h]
  have hsub : chamber (dv n) ⊆ {y : ED n | co n y ∈ ChC n} := fun x hx => ChR_sub ((mem_ch n x).1 hx)
  exact closure_minimal hsub hc hy

/-- the field on the Euclidean space -/
def liftE (w : RV n → RV n) (x : ED n) : ED n := WithLp.toLp 2 (w (co n x))

/-- **The field `W_i` is wall flat.** -/
theorem wallflat {m : ℕ} (hm : Odd m) {W : Fin n → RV n → RV n} (H : WF m W) (i : Fin n) : IsWallFlat (Phi n) (dv n) m i (liftE n (W i)) := by
  have hn4 := hn.out
  refine ⟨fun x hx => ?_, fun y hy hiy => ?_⟩
  · have hx' := (mem_ch n x).1 hx
    choose D h1 h2 using H.rf i _ hx'
    let e : ED n →L[ℝ] RV n := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    have he : ∀ x, e x = co n x := fun x => rfl
    have h3 : ∀ k, HasFDerivAt (fun x => liftE n (W i) x k) ((D k).comp e) x := fun k => by
      have h4 : HasFDerivAt (fun x => W i x k) (D k) (e x) := h1 k
      exact h4.comp x e.hasFDerivAt
    have hd : DifferentiableAt ℝ (liftE n (W i)) x := differentiableAt_euclidean.2 fun k => (h3 k).differentiableAt
    refine ⟨hd, fun u => ?_⟩
    apply (cL n).injective
    rw [cL_apply, cL_apply, omega_toC, toC_co, toC_co, toC_co, toC_co]
    funext k
    have h5 : co n (liftE n (W i) x) = W i (co n x) := rfl
    rw [h5, OmR_eq]
    have h6 := (((EuclideanSpace.proj k : ED n →L[ℝ] ℝ).hasFDerivAt (x := liftE n (W i) x)).comp x hd.hasFDerivAt).unique (h3 k)
    have h7 := congrArg (fun L => L u) h6
    have h8 : co n (fderiv ℝ (liftE n (W i)) x u) k = D k (co n u) := h7
    show ((co n (fderiv ℝ (liftE n (W i)) x u) k : ℝ) : ℂ) = _
    rw [h8, h2, one_mul]
  · have h1 : Tendsto (co n) (𝓝[chamber (dv n)] y) (𝓝[ChR n] (co n y)) :=
      tendsto_nhdsWithin_iff.2 ⟨((co_cont n).tendsto y).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => (mem_ch n x).1 hx⟩
    have h2 : OnW i (co n y) := by
      refine ⟨fun k hk => ?_, fun h j hj => ?_⟩
      · have h3 : i.val + 1 < n := by rw [← hk]; exact k.2
        rw [inner_dv_lt n h3] at hiy
        have : k = ⟨i.val + 1, h3⟩ := Fin.ext hk
        rw [this]; exact sub_eq_zero.1 hiy
      · rw [inner_dv_last n (by omega)] at hiy
        have e1 : j = ix n 2 (by omega) := Fin.ext (by simp only [ix]; omega)
        have e2 : i = ix n 1 le_rfl := Fin.ext (by simp only [ix]; omega)
        show y j + y i = 0
        rw [e1, e2]; exact hiy
    refine ((H.wall hm (by omega) i (mem_clo n hy) h2).comp h1).congr fun x => ?_
    simp only [Function.comp, fR, bpR, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [co, liftE, mul_comm]

/-- two neighbours in the diagram -/
theorem col_step {χ : Fin n → Bool} (h : IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ) : ∀ i : Fin n, (χ i = true ↔ (Even (pc i) ↔ (Even (pc (⟨0, by have := hn.out; omega⟩ : Fin n)) ↔ χ ⟨0, by have := hn.out; omega⟩ = true))) := by
  have hn4 := hn.out
  have h1 : ∀ i j : Fin n, i.val + 1 = j.val → j.val + 1 < n → χ i ≠ χ j := fun i j hij hj => h i j (fun h => by rw [h] at hij; omega) (by
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num)
  have h2 : ∀ i j : Fin n, i.val + 3 = n → j.val + 1 = n → χ i ≠ χ j := fun i j hi hj => h i j (fun h => by rw [h] at hi; omega) (by
    simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num)
  have h3 : ∀ d : ℕ, ∀ hd : d + 1 < n, (χ ⟨d, by omega⟩ = true ↔ (Even d ↔ χ ⟨0, by omega⟩ = true)) := by
    intro d
    induction d with
    | zero => intro hd; simp
    | succ d ih =>
      intro hd
      have h4 := ih (by omega)
      have h5 := h1 ⟨d, by omega⟩ ⟨d + 1, by omega⟩ rfl hd
      rw [Nat.even_add_one]
      revert h4 h5
      cases χ ⟨d, by omega⟩ <;> cases χ ⟨d + 1, by omega⟩ <;> cases χ ⟨0, by omega⟩ <;> simp
  intro i
  have h0 : pc (⟨0, by omega⟩ : Fin n) = 1 := by unfold pc; rw [if_pos (by simp only; omega)]
  rw [h0]
  by_cases hi : i.val + 1 < n
  · have h4 := h3 i.val hi
    have h5 : pc i = i.val + 1 := by unfold pc; rw [if_pos hi]
    rw [h5, Nat.even_add_one]
    have : ¬ Even 1 := by decide
    tauto
  · have h4 := h3 (n - 3) (by omega)
    have h5 := h2 ⟨n - 3, by omega⟩ i (by simp only; omega) (by have := i.2; omega)
    have h6 : pc i = i.val := by unfold pc; rw [if_neg hi]
    have h7 : i.val = (n - 3) + 2 := by have := i.2; omega
    have h8 : Even i.val ↔ Even (n - 3) := by rw [iff_of_eq (congrArg Even h7), Nat.even_add]; simp
    rw [h6, h8]
    have h9 : ¬ Even 1 := by decide
    revert h4 h5
    cases χ ⟨n - 3, by omega⟩ <;> cases χ i <;> cases χ ⟨0, by omega⟩ <;> simp [h9]

theorem HV.neg {m : ℕ} {z l : CV n} (H : HV m z l) : HV m z (-l) := by
  obtain ⟨h, H⟩ := H
  have hk : ∀ p, kk m z (-l) p = -kk m z l p := fun p => by unfold kk; simp
  refine ⟨h, { H with loc := fun p hp h0 => ?_ }⟩
  refine (H.loc p hp h0).congr (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun _ => rfl)
  simp only [hk]; ring

/-- **The sentence on one real point holds.** -/
theorem baseReal (m : ℕ) (hm : Odd m) (χ : Fin n → Bool) (hχ : IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ) : BaseReal n χ m := by
  classical
  have hn4 := hn.out
  obtain ⟨W, H⟩ := WF_ex (n := n) hm (by omega)
  have hz : v0 n ∈ ChR n := v0_mem
  obtain ⟨ℓ, d1, d2⟩ := H.dual hm (by omega) hz
  obtain ⟨R, hR, h1, h2⟩ := Sp_ex (Zc_RegS (ChR_reg hz)) (fun k => by simp only [Zc]; exact_mod_cast (v0_pos k).ne') 3 (by norm_num)
  have hSp : Sp R (Zc (v0 n)) := ⟨h1, h2⟩
  have hHV : ∀ i, HV m (Zc (v0 n)) (th (pc i) • Zc (ℓ i)) := fun i => by
    refine dual_HV hm (by omega) H hR hSp (i := i) (fun h => ?_) fun j hj => by rw [d1, if_neg fun h => hj h.symm]
    have := d1 i i; rw [h] at this; simp [bpR] at this
  have hIm : Complex.I ^ m = Complex.I ∨ Complex.I ^ m = -Complex.I := by
    have : (Complex.I ^ m) ^ 2 = Complex.I ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq, hm.neg_one_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  obtain ⟨e, he, hph⟩ : ∃ e : ℂ, e ≠ 0 ∧ ∀ i, e / ph n χ m i = th (pc i) ∨ e / ph n χ m i = -th (pc i) := by
    have hc := col_step n hχ
    have i1 : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
    by_cases hb : (Even (pc (⟨0, by omega⟩ : Fin n)) ↔ χ ⟨0, by omega⟩ = true)
    · refine ⟨Complex.I, Complex.I_ne_zero, fun i => ?_⟩
      have h3 := hc i
      simp only [hb, iff_true] at h3
      unfold ph th
      by_cases h4 : χ i = true
      · rw [if_pos h4, if_pos (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · left; exact div_self Complex.I_ne_zero
        · right; rw [div_neg, div_self Complex.I_ne_zero]
      · rw [if_neg h4, if_neg fun h => h4 (h3.2 h)]; left; simp
    · refine ⟨1, one_ne_zero, fun i => ?_⟩
      have h3 := hc i
      simp only [hb, iff_false] at h3
      unfold ph th
      by_cases h4 : χ i = true
      · rw [if_pos h4, if_neg (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · right; rw [one_div, i1]
        · left; rw [one_div, inv_neg, i1, neg_neg]
      · rw [if_neg h4, if_pos (by by_contra h; exact h4 (h3.2 h))]; left; simp
  let z : ED n := WithLp.toLp 2 (v0 n)
  have hzc : co n z = v0 n := rfl
  refine ⟨e, he, fun i => liftE n (W i), fun i => wallflat n hm H i, z, (mem_ch n z).2 (by rw [hzc]; exact hz), fun k => (v0_pos k).ne', fun i => (e / ph n χ m i) • Zc (ℓ i), fun i j => ?_, fun i => ?_⟩
  · rw [toC_co]
    have h3 : co n (liftE n (W j) z) = W j (v0 n) := rfl
    rw [h3]
    have h4 : bp ((e / ph n χ m i) • Zc (ℓ i)) (Zc (W j (v0 n))) = (e / ph n χ m i) * bp (Zc (ℓ i)) (Zc (W j (v0 n))) := by
      unfold bp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h4, bpR_eq, d1]
    split_ifs with h5
    · rw [h5]; simp
    · simp
  · rw [toC_co, hzc]
    show HV m (Zc (v0 n)) ((e / ph n χ m i) • Zc (ℓ i))
    rcases hph i with h | h <;> rw [h]
    · exact hHV i
    · rw [neg_smul]; exact HV.neg n (hHV i)

/-- **Theorem DNPOS**, for the repaired set `SIG1S`. -/
theorem dnpos (m : ℕ) (hm : Odd m) : REDS.POSODDS (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) m :=
  posodd_of_base n m hm fun χ hχ => baseReal n m hm χ hχ

end DNPOS
