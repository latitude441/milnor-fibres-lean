/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GramLink
public import Library.MilnorTools.HasHeightOfA
public import Library.MilnorTools.DmLNe
public import Library.MilnorTools.AbsSinAddPi
public import Library.MilnorTools.GoodFMono
public import Library.MilnorTools.ScaleSec

@[expose] public section

/-!
# Good forms for the types `A`, `B`, `I_2` and `H_3`

HAND PROOF. A good form is a `W`-invariant homogeneous polynomial of degree `m h + 2` whose only
critical point is 0. Each type has an explicit form, moved to the coordinates of the geometric
representation by a linear substitution (`good_sub`). (1) Type `A_r`, `n = r + 1`: take the
symmetric form in `n` variables of degree `m n + 2` with this property: a point with coordinate sum
0 at which all partial derivatives are equal is 0. A critical point on the hyperplane of sum 0 is
such a point. (2) Type `B_n`: take `∑ x_k^(2mn+2)`. It is invariant under permutations and sign
changes, and its derivatives vanish only at 0. (3) Type `I_2(s+2)`: take `u v (u^N + (-1)^N v^N)`,
`N = m (s+2)`, where `u`, `v` are the two isotropic linear forms. A reflection exchanges `u` and `v`
up to a root of unity. The two derivative equations give `u = v = 0`. (4) Type `H_3`: let `A`, `B`,
`C` be the invariants of degrees 2, 6, 10. Their invariance under the three reflections is a direct
computation (`rfA`, `rfB`, `rfC`), and so are these two facts: `A = B = C = 0` only at 0
(`zero_ABC`), and `A = 0`, `dC = 0` only at 0 (`zero_AdC`). The form is `A^(5m+1) + l q` with a
transcendental number `l`, where `q` is `A C^m + B^k`, `A C^m + B^k C`, or `A C^m + A B^k' + B^k
C^2`, by the residue of `m` modulo 3. There is a derivation `δ` of `ℂ` with `δ(l) = 1` that kills
the algebraic coefficients (`ex_der`). At a critical point of `p + l q` Euler's identity gives `p +
l q = 0`; apply `δ` to it and use that the derivatives are 0; then `q = 0` and `p = 0`. So a
critical point lies on `A = 0`, `q = 0` and is critical for `q`. In each of the three cases the two
facts above then give the point 0 (`good_H`). `unitProof_GOODFORM` collects the four types, with `h
= r + 1`, `2n`, `s + 2` and 10.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. It treats only the four types named above.
-/


set_option autoImplicit false

noncomputable section

namespace MILJOIN

open F16 MvPolynomial

open N3LAST (lsub)

section Gen

variable {n d : ℕ} {W : Type} {M : CoxeterMatrix (Fin d)} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- the simple reflection in the coordinates of the simple roots -/
theorem gC_simple (i : Fin d) (z : Fin d → ℂ) (j : Fin d) :
    LINEZ.gC cs (cs.simple i) z j = z j - (if j = i then ∑ l, ((THMRED.gramOf M i l : ℝ) : ℂ) * z l else 0) := by
  have h1 : ∀ l : Fin d, F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot l) j = (if l = j then 1 else 0) - THMRED.gramOf M i l * (if i = j then 1 else 0) := fun l => by
    rw [F16.Glue.geometricRepresentation_simple_apply, MILROT.gram_two i l]
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    · exact Finsupp.single_apply
    · congr 1; exact Finsupp.single_apply
  have h2 : LINEZ.gC cs (cs.simple i) z j = ∑ l, z l * ((F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot l) j : ℝ) : ℂ) := by
    simp [LINEZ.gC, ContinuousLinearMap.sum_apply, Finset.sum_apply]; rfl
  rw [h2]
  simp only [h1]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single j (fun l _ hl => by rw [if_neg hl]; simp) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]; simp
  by_cases h : i = j
  · rw [if_pos h.symm]; exact Finset.sum_congr rfl fun l _ => by rw [if_pos h]; push_cast; ring
  · rw [if_neg (Ne.symm h)]; exact Finset.sum_eq_zero fun l _ => by rw [if_neg h]; simp

/-- the image of a simple reflection under a matrix `c`: `c (s_i z) = c z - (∑ G_il z_l) c_i` -/
theorem mv_simple (c : Matrix (Fin n) (Fin d) ℂ) (i : Fin d) (z : Fin d → ℂ) (k : Fin n) :
    c.mulVec (LINEZ.gC cs (cs.simple i) z) k = c.mulVec z k - c k i * ∑ l, ((THMRED.gramOf M i l : ℝ) : ℂ) * z l := by
  simp only [Matrix.mulVec, dotProduct, gC_simple, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **a good form by a linear substitution** -/
theorem good_sub (c : Matrix (Fin n) (Fin d) ℂ) {D : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous D)
    (hi : ∀ (i : Fin d) z, eval (fun k => c.mulVec z k - c k i * ∑ l, ((THMRED.gramOf M i l : ℝ) : ℂ) * z l) f = eval (c.mulVec z) f)
    (hc : ∀ z : Fin d → ℂ, (∀ j, ∑ k, c k j * eval (c.mulVec z) (pderiv k f) = 0) → z = 0) : MILROT.IsGood cs D (lsub c f) where
  hom := N3LAST.lsub_homog c hf
  inv := by
    intro w
    refine cs.simple_induction_left (p := fun w => ∀ z : Fin d → ℂ, eval (LINEZ.gC cs w z) (lsub c f) = eval z (lsub c f)) w (fun z => by rw [LINEZ.gC_one]) fun w i ih z => ?_
    rw [LINEZ.gC_mul, ← ih z]
    generalize LINEZ.gC cs w z = z
    rw [N3LAST.eval_lsub, N3LAST.eval_lsub, ← hi i z]
    congr 1; congr 1
    funext k; exact mv_simple cs c i z k
  crit := fun z hz => hc z fun j => by
    have h := hz j
    rw [N3LAST.pderiv_lsub, map_sum] at h
    simpa only [map_mul, eval_C, N3LAST.eval_lsub] using h

end Gen

section A

variable {r : ℕ}

/-- `α_j = e_j - e_(j+1)` in `ℂ^(r+1)` -/
def cA (r : ℕ) : Matrix (Fin (r + 1)) (Fin r) ℂ := fun k j => if k = j.castSucc then 1 else if k = j.succ then -1 else 0

theorem colA (j : Fin r) (y : Fin (r + 1) → ℂ) : ∑ k, cA r k j * y k = y j.castSucc - y j.succ := by
  have hne : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ).ne
  rw [Finset.sum_eq_add j.castSucc j.succ hne (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · simp [cA, hne.symm]; ring
  · simp [cA, hk.1, hk.2]

theorem cA_sum (z : Fin r → ℂ) : ∑ k, (cA r).mulVec z k = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_mul]
  have := colA j fun _ => 1
  simp only [mul_one, sub_self] at this
  rw [this, zero_mul]

theorem const_of (y : Fin (r + 1) → ℂ) (h : ∀ j : Fin r, y j.castSucc = y j.succ) (k : Fin (r + 1)) : y k = y 0 := by
  induction k using Fin.induction with
  | zero => rfl
  | succ j ih => rw [← h j, ih]

theorem cA_gram (i l : Fin r) : ((THMRED.gramOf (CoxeterMatrix.A r) i l : ℝ) : ℂ) = ∑ k, cA r k i * cA r k l := by
  rw [colA, ANPOS.gramA]
  unfold cA CartanMatrix.A
  simp only [Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem cA_inj {z : Fin r → ℂ} (h : (cA r).mulVec z = 0) : z = 0 := by
  have h1 : ∀ j : ℕ, ∀ hj : j < r, z ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h2 := congrFun h (Fin.castSucc ⟨j, hj⟩)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h2
      rw [Finset.sum_eq_single ⟨j, hj⟩] at h2
      · simpa [cA] using h2
      · intro b _ hb
        by_cases hlt : (b : ℕ) < j
        · rw [show b = ⟨b.1, b.2⟩ from rfl, ih b.1 hlt b.2, mul_zero]
        · have h3 : (j : ℕ) ≠ b := fun e => hb (Fin.ext e.symm)
          have h4 : ¬ j = (b : ℕ) + 1 := by omega
          simp [cA, Fin.ext_iff, h3, h4]
      · exact fun h => absurd (Finset.mem_univ _) h
  funext j; exact h1 j.1 j.2

theorem good_A (hr : 1 ≤ r) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A r) W) (m : ℕ) :
    ∃ Q, MILROT.IsGood cs (m * (r + 1) + 2) Q := by
  obtain ⟨h1, h2, h3⟩ := N3Form.unitProof_N3FORM (r + 1) (m * (r + 1) + 1) (by omega) (by omega) (by
    rw [Nat.coprime_mul_right_add_right]; exact Nat.coprime_one_right _)
  set f := map (algebraMap ℚ ℂ) (N3Form.resForm (r + 1) (m * (r + 1) + 1) (m * (r + 1) + 1 + 1))
  refine ⟨_, good_sub cs (cA r) h1 (fun i z => ?_) fun z hz => ?_⟩
  · have e1 : ∑ l, ((THMRED.gramOf (CoxeterMatrix.A r) i l : ℝ) : ℂ) * z l = (cA r).mulVec z i.castSucc - (cA r).mulVec z i.succ := by
      rw [← colA i ((cA r).mulVec z)]
      simp only [cA_gram, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [e1]
    set x := (cA r).mulVec z
    conv_rhs => rw [← h2 (Equiv.swap i.castSucc i.succ), eval_rename]
    congr 1; congr 1
    funext k
    have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
    simp only [Function.comp]
    by_cases k1 : k = i.castSucc
    · subst k1; rw [Equiv.swap_apply_left]; simp [cA]
    by_cases k2 : k = i.succ
    · subst k2; rw [Equiv.swap_apply_right]; simp [cA, hne.symm]
    · rw [Equiv.swap_apply_of_ne_of_ne k1 k2]; simp [cA, k1, k2]
  · refine cA_inj (h3 _ (cA_sum z) fun i j => ?_)
    have h4 := const_of (fun k => eval ((cA r).mulVec z) (pderiv k f)) fun j => by
      have := hz j; rw [colA] at this; exact sub_eq_zero.1 this
    exact (h4 i).trans (h4 j).symm

end A

end MILJOIN

end

noncomputable section

namespace MILJOIN

open F16 MvPolynomial

open N3LAST (lsub)

section B

variable {n : ℕ}

/-- `√2` in `ℂ` -/
def r2 : ℂ := ((√2 : ℝ) : ℂ)

theorem r2_sq : r2 * r2 = 2 := by
  unfold r2; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem r2_ne : r2 ≠ 0 := fun h => by have := r2_sq; rw [h] at this; norm_num at this

/-- `α_j = e_j - e_(j+1)` for `j < n - 1`, `α_(n-1) = √2 e_(n-1)` -/
def cB (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := fun k j =>
  if (j : ℕ) + 1 < n then (if (k : ℕ) = j then 1 else if (k : ℕ) = j + 1 then -1 else 0) else (if (k : ℕ) = j then r2 else 0)

theorem colB1 {j : Fin n} (hj : (j : ℕ) + 1 < n) (y : Fin n → ℂ) : ∑ k, cB n k j * y k = y j - y ⟨j + 1, hj⟩ := by
  have hne : j ≠ ⟨(j : ℕ) + 1, hj⟩ := fun h => by have := congrArg Fin.val h; simp at this
  rw [Finset.sum_eq_add j ⟨(j : ℕ) + 1, hj⟩ hne (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · simp [cB, hj]; ring
  · have h1 : (k : ℕ) ≠ j := fun h => hk.1 (Fin.ext h)
    have h2 : (k : ℕ) ≠ j + 1 := fun h => hk.2 (Fin.ext h)
    simp [cB, hj, h1, h2]

theorem colB2 {j : Fin n} (hj : ¬ (j : ℕ) + 1 < n) (y : Fin n → ℂ) : ∑ k, cB n k j * y k = r2 * y j := by
  rw [Finset.sum_eq_single j (fun k _ hk => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · simp [cB, hj]
  · have h1 : (k : ℕ) ≠ j := fun h => hk (Fin.ext h)
    simp [cB, hj, h1]

theorem gramB (hn : 2 ≤ n) (i l : Fin n) : THMRED.gramOf (CoxeterMatrix.B n) i l =
    if (i : ℕ) = l then 2 else if ((i : ℕ) = n - 1 ∧ (l : ℕ) = n - 2 ∨ (l : ℕ) = n - 1 ∧ (i : ℕ) = n - 2) then -√2 else if (l : ℕ) + 1 = i ∨ (i : ℕ) + 1 = l then -1 else 0 := by
  have h1 : (CoxeterMatrix.B n) i l = if i = l then 1 else if ((i : ℕ) = n - 1 ∧ (l : ℕ) = n - 2 ∨ (l : ℕ) = n - 1 ∧ (i : ℕ) = n - 2) then 4 else if (l : ℕ) + 1 = i ∨ (i : ℕ) + 1 = l then 3 else 2 := rfl
  have c4 : Real.cos (Real.pi / ((4 : ℕ) : ℝ)) = √2 / 2 := by push_cast; exact Real.cos_pi_div_four
  have c3 : Real.cos (Real.pi / ((3 : ℕ) : ℝ)) = 1 / 2 := by push_cast; exact Real.cos_pi_div_three
  have c2 : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by push_cast; exact Real.cos_pi_div_two
  have c1 : Real.cos (Real.pi / ((1 : ℕ) : ℝ)) = -1 := by push_cast; rw [div_one]; exact Real.cos_pi
  unfold THMRED.gramOf
  rw [h1]
  simp only [Fin.ext_iff]
  split_ifs
  · rw [c1]; norm_num
  · rw [c4]; ring
  · rw [c3]; norm_num
  · rw [c2]; norm_num

theorem cB_gram (hn : 2 ≤ n) (i l : Fin n) : ((THMRED.gramOf (CoxeterMatrix.B n) i l : ℝ) : ℂ) = ∑ k, cB n k i * cB n k l := by
  have hi := i.2; have hl := l.2
  rw [gramB hn]
  by_cases h : (i : ℕ) + 1 < n
  · rw [colB1 h]
    unfold cB
    dsimp only
    split_ifs <;> first | (exfalso; omega) | (simp [r2]; done) | norm_num
  · rw [colB2 h]
    unfold cB
    split_ifs <;> first | (exfalso; omega) | (rw [r2_sq]; norm_num; done) | (simp [r2]; done) | norm_num

theorem cB_ker (hn : 1 ≤ n) {y : Fin n → ℂ} (h : ∀ j, ∑ k, cB n k j * y k = 0) : y = 0 := by
  have h1 : ∀ d : ℕ, ∀ hd : d < n, y ⟨d, hd⟩ = y ⟨0, by omega⟩ := fun d => by
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      have h2 := h ⟨d, by omega⟩
      rw [colB1 (j := ⟨d, by omega⟩) hd] at h2
      rw [← ih (by omega)]; exact (sub_eq_zero.1 h2).symm
  have h3 := h ⟨n - 1, by omega⟩
  rw [colB2 (by simp; omega), h1 (n - 1)] at h3
  have h4 : y ⟨0, by omega⟩ = 0 := (mul_eq_zero.1 h3).resolve_left r2_ne
  funext k
  rw [show k = ⟨k.1, k.2⟩ from rfl, h1, h4]; rfl

theorem cB_inj (hn : 1 ≤ n) {z : Fin n → ℂ} (h : (cB n).mulVec z = 0) : z = 0 := by
  have hA : Function.Injective (cB n).vecMul := by
    intro u v huv
    refine sub_eq_zero.1 (cB_ker hn fun j => ?_)
    have h1 := congrFun huv j
    simp only [Matrix.vecMul, dotProduct] at h1
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [mul_comm] using h1
  exact Matrix.mulVec_injective_iff_isUnit.2 (Matrix.vecMul_injective_iff_isUnit.1 hA) (by rw [h, Matrix.mulVec_zero])

theorem good_B (hn : 2 ≤ n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (m : ℕ) :
    ∃ Q, MILROT.IsGood cs (m * (2 * n) + 2) Q := by
  set t := m * (2 * n) + 1 with ht
  have hev : Even (t + 1) := ⟨m * n + 1, by rw [ht]; ring⟩
  show ∃ Q, MILROT.IsGood cs (t + 1) Q
  have hf : (∑ k, X k ^ (t + 1) : MvPolynomial (Fin n) ℂ).IsHomogeneous (t + 1) :=
    IsHomogeneous.sum _ _ _ fun k _ => by simpa using (isHomogeneous_X ℂ k).pow (t + 1)
  refine ⟨_, good_sub cs (cB n) hf (fun i z => ?_) fun z hz => ?_⟩
  · have e1 : ∑ l, ((THMRED.gramOf (CoxeterMatrix.B n) i l : ℝ) : ℂ) * z l = ∑ p, cB n p i * (cB n).mulVec z p := by
      simp only [cB_gram hn, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [e1]
    set x := (cB n).mulVec z
    simp only [map_sum, map_pow, eval_X]
    by_cases h : (i : ℕ) + 1 < n
    · rw [colB1 h, ← Equiv.sum_comp (Equiv.swap i ⟨(i : ℕ) + 1, h⟩) fun k => x k ^ (t + 1)]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      by_cases h1 : k = i
      · subst h1; rw [Equiv.swap_apply_left]; simp [cB, h]
      by_cases h2 : k = ⟨(i : ℕ) + 1, h⟩
      · subst h2; rw [Equiv.swap_apply_right]; simp [cB, h]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have h1' : (k : ℕ) ≠ i := fun e => h1 (Fin.ext e)
        have h2' : (k : ℕ) ≠ i + 1 := fun e => h2 (Fin.ext e)
        simp [cB, h, h1', h2']
    · rw [colB2 h]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k = i
      · subst h1
        have e2 : x k - cB n k k * (r2 * x k) = -x k := by
          simp only [cB, h, if_false, if_true]; linear_combination (-x k) * r2_sq
        rw [e2, hev.neg_pow]
      · have h1' : (k : ℕ) ≠ i := fun e => h1 (Fin.ext e)
        simp [cB, h, h1']
  · have h1 : (fun k => ((t : ℂ) + 1) * (cB n).mulVec z k ^ t) = 0 := cB_ker (by omega) fun j => by
      rw [← hz j]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [map_sum, map_sum, Finset.sum_eq_single k]
      · rw [pderiv_pow, pderiv_X_self]; simp
      · intro l _ hl; rw [pderiv_pow, pderiv_X_of_ne hl]; simp
      · exact fun h => absurd (Finset.mem_univ _) h
    refine cB_inj (by omega) (funext fun k => ?_)
    have h4 := congrFun h1 k
    have h5 : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
    exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 h4).resolve_left h5)

end B

section I2

/-- `u = z_0 + ζ z_1`, `v = z_0 + ζ⁻¹ z_1` -/
def cI (e : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, e; 1, e⁻¹]

theorem good_I {s : ℕ} {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Q, MILROT.IsGood cs (m * (s + 2) + 2) Q := by
  have hk : ((s + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : s + 2 ≠ 0)
  set th : ℝ := Real.pi / ((s + 2 : ℕ) : ℝ) with hth
  set e : ℂ := -Complex.exp (th * Complex.I) with he
  have e0 : e ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hinv : e⁻¹ = -Complex.exp (-(th * Complex.I)) := by rw [he, inv_neg, Complex.exp_neg]
  have hsum : e + e⁻¹ = ((-2 * Real.cos th : ℝ) : ℂ) := by
    rw [hinv, he]; push_cast; rw [Complex.cos]; ring_nf
  have hpow : e ^ (2 * (s + 2)) = 1 := by
    rw [he, neg_pow, Even.neg_one_pow ⟨s + 2, by ring⟩, one_mul, ← Complex.exp_nat_mul]
    rw [show ((2 * (s + 2) : ℕ) : ℂ) * (th * Complex.I) = 2 * Real.pi * Complex.I by
      rw [hth]; push_cast; push_cast at hk; field_simp]
    exact Complex.exp_two_pi_mul_I
  have hne : e - e⁻¹ ≠ 0 := by
    rw [hinv, he]
    have h1 : 0 < Real.sin th := Real.sin_pos_of_pos_of_lt_pi (by rw [hth]; positivity) (by
      rw [hth]; exact div_lt_self Real.pi_pos (by push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))
    have h2 : -Complex.exp (th * Complex.I) - -Complex.exp (-(th * Complex.I)) = -2 * Complex.I * ((Real.sin th : ℝ) : ℂ) := by
      push_cast; rw [Complex.sin]; ring_nf; rw [Complex.I_sq]; ring_nf
    rw [h2]
    have h3 : ((Real.sin th : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h3
  have g00 : THMRED.gramOf (CoxeterMatrix.I s) 0 0 = 2 := by unfold THMRED.gramOf; simp
  have g11 : THMRED.gramOf (CoxeterMatrix.I s) 1 1 = 2 := by unfold THMRED.gramOf; simp
  have g01 : THMRED.gramOf (CoxeterMatrix.I s) 0 1 = -2 * Real.cos th := by
    unfold THMRED.gramOf; rw [show (CoxeterMatrix.I s) 0 1 = s + 2 from rfl]
  have g10 : THMRED.gramOf (CoxeterMatrix.I s) 1 0 = -2 * Real.cos th := by
    unfold THMRED.gramOf; rw [show (CoxeterMatrix.I s) 1 0 = s + 2 from rfl]
  set N := m * (s + 2) with hN
  have hN1 : 1 ≤ N := Nat.mul_pos hm (by omega)
  have hpN : e ^ (2 * N) = 1 := by rw [show 2 * N = 2 * (s + 2) * m by rw [hN]; ring, pow_mul, hpow, one_pow]
  have hpN' : (e⁻¹) ^ (2 * N) = 1 := by rw [inv_pow, hpN, inv_one]
  set ε : ℂ := (-1) ^ N with hε
  have hεε : ε * ε = 1 := by rw [hε, ← mul_pow]; norm_num
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hεε; norm_num at hεε
  let f : MvPolynomial (Fin 2) ℂ := X 0 * X 1 * (X 0 ^ N + C ε * X 1 ^ N)
  have hf : f.IsHomogeneous (N + 2) := by
    have h1 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)
    have h2 : (X 0 ^ N + C ε * X 1 ^ N : MvPolynomial (Fin 2) ℂ).IsHomogeneous N := by
      refine IsHomogeneous.add (by simpa using (isHomogeneous_X ℂ (0 : Fin 2)).pow N) ?_
      simpa using (isHomogeneous_C (Fin 2) ε).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow N)
    rw [add_comm]; exact h1.mul h2
  have ef : ∀ x : Fin 2 → ℂ, eval x f = x 0 * x 1 * (x 0 ^ N + ε * x 1 ^ N) := fun x => by simp [f]
  have mv0 : ∀ z, (cI e).mulVec z 0 = z 0 + e * z 1 := fun z => by simp [cI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have mv1 : ∀ z, (cI e).mulVec z 1 = z 0 + e⁻¹ * z 1 := fun z => by simp [cI, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hei : e * e⁻¹ = 1 := mul_inv_cancel₀ e0
  have np : ∀ x : ℂ, (-x) ^ N = ε * x ^ N := fun x => by rw [neg_pow]
  refine ⟨_, good_sub cs (cI e) hf (fun i z => ?_) fun z hz => ?_⟩
  · rw [ef, ef, mv0, mv1]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.sum_univ_two, g00, g01, ← hsum]
      rw [show cI e 0 0 = 1 from rfl, show cI e 1 0 = 1 from rfl]
      rw [show z 0 + e * z 1 - 1 * (((2 : ℝ) : ℂ) * z 0 + (e + e⁻¹) * z 1) = -(z 0 + e⁻¹ * z 1) by push_cast; ring,
        show z 0 + e⁻¹ * z 1 - 1 * (((2 : ℝ) : ℂ) * z 0 + (e + e⁻¹) * z 1) = -(z 0 + e * z 1) by push_cast; ring, np, np]
      linear_combination (z 0 + e * z 1) * (z 0 + e⁻¹ * z 1) * (z 0 + e * z 1) ^ N * hεε
    · simp only [Fin.mk_one, Fin.sum_univ_two, g10, g11, ← hsum]
      rw [show cI e 0 1 = e from rfl, show cI e 1 1 = e⁻¹ from rfl]
      rw [show z 0 + e * z 1 - e * ((e + e⁻¹) * z 0 + ((2 : ℝ) : ℂ) * z 1) = -(e ^ 2 * (z 0 + e⁻¹ * z 1)) by push_cast; linear_combination (-z 0 + e * z 1) * hei,
        show z 0 + e⁻¹ * z 1 - e⁻¹ * ((e + e⁻¹) * z 0 + ((2 : ℝ) : ℂ) * z 1) = -((e⁻¹) ^ 2 * (z 0 + e * z 1)) by push_cast; linear_combination (-z 0 + e⁻¹ * z 1) * hei, np, np, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hpN, hpN']
      have h2 : e ^ 2 * (e⁻¹) ^ 2 = 1 := by rw [← mul_pow, hei, one_pow]
      linear_combination (z 0 + e * z 1) * (z 0 + e⁻¹ * z 1) * (z 0 + e * z 1) ^ N * hεε + (z 0 + e * z 1) * (z 0 + e⁻¹ * z 1) * (ε * (z 0 + e⁻¹ * z 1) ^ N + ε * ε * (z 0 + e * z 1) ^ N) * h2
  · have h0 := hz 0
    have h1 := hz 1
    rw [Fin.sum_univ_two] at h0 h1
    rw [show cI e 0 0 = 1 from rfl, show cI e 1 0 = 1 from rfl] at h0
    rw [show cI e 0 1 = e from rfl, show cI e 1 1 = e⁻¹ from rfl] at h1
    have a0 : eval ((cI e).mulVec z) (pderiv 0 f) = 0 := by
      refine (mul_eq_zero.1 (?_ : (e - e⁻¹) * _ = 0)).resolve_left hne
      linear_combination h1 - e⁻¹ * h0
    have a1 : eval ((cI e).mulVec z) (pderiv 1 f) = 0 := by linear_combination h0 - a0
    obtain ⟨K, hK⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have n10 : (1 : Fin 2) ≠ 0 := by decide
    set u := (cI e).mulVec z 0 with hu
    set v := (cI e).mulVec z 1 with hv
    have b0 : v * ((N + 1) * u ^ N + ε * v ^ N) = 0 := by
      rw [← a0]
      simp only [f, Derivation.leibniz, map_add, map_mul, pderiv_X_self, pderiv_X_of_ne n10, pderiv_X_of_ne n10.symm, pderiv_pow, pderiv_C, smul_eq_mul, eval_X, map_pow, eval_C, map_zero, map_one, mul_zero, add_zero, zero_add, mul_one, map_natCast]
      rw [← hu, ← hv, hK]; push_cast; ring
    have b1 : u * (u ^ N + (N + 1) * ε * v ^ N) = 0 := by
      rw [← a1]
      simp only [f, Derivation.leibniz, map_add, map_mul, pderiv_X_self, pderiv_X_of_ne n10, pderiv_X_of_ne n10.symm, pderiv_pow, pderiv_C, smul_eq_mul, eval_X, map_pow, eval_C, map_zero, map_one, mul_zero, add_zero, zero_add, mul_one, map_natCast]
      rw [← hu, ← hv, hK]; push_cast; ring
    have hN0 : N ≠ 0 := by omega
    have huv : u = 0 ∧ v = 0 := by
      rcases mul_eq_zero.1 b0 with hv0 | b0
      · rw [hv0, zero_pow hN0, mul_zero, add_zero] at b1
        refine ⟨?_, hv0⟩
        rcases mul_eq_zero.1 b1 with h | h
        · exact h
        · exact pow_eq_zero_iff hN0 |>.1 h
      rcases mul_eq_zero.1 b1 with hu0 | b1
      · rw [hu0, zero_pow hN0, mul_zero, zero_add] at b0
        exact ⟨hu0, pow_eq_zero_iff hN0 |>.1 ((mul_eq_zero.1 b0).resolve_left hε0)⟩
      · have c1 : ((N : ℂ) * (N + 2)) * u ^ N = 0 := by linear_combination (N + 1 : ℂ) * b0 - b1
        have c2 : ((N : ℂ) * (N + 2)) ≠ 0 := mul_ne_zero (by exact_mod_cast hN0) (by exact_mod_cast (by omega : N + 2 ≠ 0))
        have c3 : u = 0 := pow_eq_zero_iff hN0 |>.1 ((mul_eq_zero.1 c1).resolve_left c2)
        rw [c3, zero_pow hN0, mul_zero, zero_add] at b0
        exact ⟨c3, pow_eq_zero_iff hN0 |>.1 ((mul_eq_zero.1 b0).resolve_left hε0)⟩
    rw [hu, hv, mv0, mv1] at huv
    have z1 : z 1 = 0 := (mul_eq_zero.1 (by linear_combination huv.1 - huv.2 : (e - e⁻¹) * z 1 = 0)).resolve_left hne
    have z0 : z 0 = 0 := by have := huv.1; rw [z1] at this; simpa using this
    funext j; fin_cases j
    · exact z0
    · exact z1

end I2

end MILJOIN

end

noncomputable section

namespace MILJOIN

section Der

open Polynomial

/-- there is a derivation of `ℂ` that is not zero -/
theorem ex_der : ∃ (δ : Derivation ℚ ℂ ℂ) (l : ℂ), δ l = 1 := by
  obtain ⟨l, hl⟩ : ∃ l : ℂ, Transcendental ℚ l := by
    by_contra h
    push Not at h
    have h1 : Algebra.IsAlgebraic ℚ ℂ := ⟨fun x => by simpa [Transcendental] using h x⟩
    have h2 := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
    rw [Cardinal.mk_complex] at h2
    simp only [Cardinal.mkRat, max_self] at h2
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h2)
  let K := RatFunc ℚ
  let e : ℚ[X] →ₐ[ℚ] DualNumber ℂ := aeval (TrivSqZeroExt.inl l + TrivSqZeroExt.inr 1)
  have he : ∀ p : ℚ[X], TrivSqZeroExt.fst (e p) = aeval l p := fun p => by
    have : (TrivSqZeroExt.fstHom ℚ ℂ ℂ).comp e = aeval l := by ext; simp [e]
    exact DFunLike.congr_fun this p
  have hu : ∀ y : nonZeroDivisors ℚ[X], IsUnit ((e : ℚ[X] →+* DualNumber ℂ) y) := fun y => by
    refine TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ?_
    have h1 : aeval l (y : ℚ[X]) ≠ 0 := fun h => nonZeroDivisors.ne_zero y.2 ((transcendental_iff.1 hl) _ h)
    exact isUnit_iff_ne_zero.2 (by rw [← he] at h1; exact h1)
  let j : K →+* DualNumber ℂ := IsLocalization.lift hu
  let i : K →+* ℂ := (TrivSqZeroExt.fstHom ℚ ℂ ℂ).toRingHom.comp j
  letI a1 : Algebra K (DualNumber ℂ) := j.toAlgebra
  letI a2 : Algebra K ℂ := i.toAlgebra
  haveI : Algebra.FormallySmooth K ℂ := by
    obtain ⟨v, hv⟩ := exists_isTranscendenceBasis K ℂ
    haveI := hv.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hv.1
  let g : DualNumber ℂ →ₐ[K] ℂ := { (TrivSqZeroExt.fstHom ℚ ℂ ℂ).toRingHom with commutes' := fun x => rfl }
  have hg : Function.Surjective g := fun x => ⟨TrivSqZeroExt.inl x, rfl⟩
  have hk : IsNilpotent (RingHom.ker (g : DualNumber ℂ →+* ℂ)) := by
    have h : RingHom.ker (g : DualNumber ℂ →+* ℂ) * RingHom.ker (g : DualNumber ℂ →+* ℂ) = ⊥ := by
      refine eq_bot_iff.2 (Ideal.mul_le.2 fun x hx y hy => ?_)
      have hx' : TrivSqZeroExt.fst x = 0 := hx
      have hy' : TrivSqZeroExt.fst y = 0 := hy
      rw [Ideal.mem_bot]
      ext
      · simp [hx']
      · simp [hx', hy']
    refine ⟨2, ?_⟩
    first
      | exact (Submodule.pow_succ (n := 1)).trans ((congrArg (· * _) Submodule.pow_one).trans h)
      | (rw [Submodule.pow_succ, Submodule.pow_one]; exact h)
      | (erw [pow_two]; exact h)
  let s : ℂ →ₐ[K] DualNumber ℂ := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id K ℂ) g hg hk
  have hs : ∀ x, TrivSqZeroExt.fst (s x) = x := fun x => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id K ℂ) g hg hk x
  have hl' : s l = TrivSqZeroExt.inl l + TrivSqZeroExt.inr 1 := by
    have h1 : algebraMap K ℂ (algebraMap ℚ[X] K X) = l := by
      show TrivSqZeroExt.fst (j (algebraMap ℚ[X] K X)) = l
      rw [show j (algebraMap ℚ[X] K X) = e X from IsLocalization.lift_eq hu X, he, aeval_X]
    have h2 := s.commutes (algebraMap ℚ[X] K X)
    rw [h1] at h2
    rw [h2]
    show j (algebraMap ℚ[X] K X) = _
    rw [show j (algebraMap ℚ[X] K X) = e X from IsLocalization.lift_eq hu X]
    simp [e]
  let δ : ℂ →+ ℂ := { toFun := fun x => TrivSqZeroExt.snd (s x), map_zero' := by simp, map_add' := fun x y => by simp }
  refine ⟨Derivation.mk' (δ.toRatLinearMap) fun x y => ?_, l, ?_⟩
  · show TrivSqZeroExt.snd (s (x * y)) = x • TrivSqZeroExt.snd (s y) + y • TrivSqZeroExt.snd (s x)
    rw [map_mul, TrivSqZeroExt.snd_mul, hs, hs]; simp [mul_comm]
  · show TrivSqZeroExt.snd (s l) = 1
    rw [hl']; simp

end Der

open F16 MvPolynomial

open N3LAST (lsub)

section Pencil

variable {n : ℕ} (δ : Derivation ℚ ℂ ℂ)

/-- `δ` does not see the coefficients of `p`: the chain rule holds with the partial derivatives only -/
def Flat (p : MvPolynomial (Fin n) ℂ) : Prop := ∀ x : Fin n → ℂ, δ (eval x p) = ∑ i, eval x (pderiv i p) * δ (x i)

variable {δ}

theorem Flat.C {c : ℂ} (h : δ c = 0) : Flat δ (C c : MvPolynomial (Fin n) ℂ) := fun x => by simp [h]

theorem Flat.X (i : Fin n) : Flat δ (X i : MvPolynomial (Fin n) ℂ) := fun x => by
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm]; simp) (fun h => absurd (Finset.mem_univ _) h)]; simp

theorem Flat.add {p q : MvPolynomial (Fin n) ℂ} (hp : Flat δ p) (hq : Flat δ q) : Flat δ (p + q) := fun x => by
  simp only [map_add, hp x, hq x, add_mul, Finset.sum_add_distrib]

theorem Flat.sub {p q : MvPolynomial (Fin n) ℂ} (hp : Flat δ p) (hq : Flat δ q) : Flat δ (p - q) := fun x => by
  simp only [map_sub, hp x, hq x, sub_mul, Finset.sum_sub_distrib]

theorem Flat.mul {p q : MvPolynomial (Fin n) ℂ} (hp : Flat δ p) (hq : Flat δ q) : Flat δ (p * q) := fun x => by
  rw [map_mul, δ.leibniz, hp x, hq x, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul]; simp only [map_add, map_mul, smul_eq_mul]; ring

theorem Flat.pow {p : MvPolynomial (Fin n) ℂ} (hp : Flat δ p) (k : ℕ) : Flat δ (p ^ k) := by
  induction k with
  | zero => rw [pow_zero, ← C_1]; exact Flat.C (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hp

/-- **the pencil lemma**: a critical point of `p + l q` lies on `p = q = 0`, if `δ l = 1` and `δ` does not see the coefficients -/
theorem pencil {l : ℂ} (hl : δ l = 1) {D : ℕ} (hD : D ≠ 0) {p q : MvPolynomial (Fin n) ℂ} (hp : Flat δ p) (hq : Flat δ q) (h1 : p.IsHomogeneous D) (h2 : q.IsHomogeneous D)
    {x : Fin n → ℂ} (hx : ∀ i, eval x (pderiv i p) + l * eval x (pderiv i q) = 0) : eval x p = 0 ∧ eval x q = 0 := by
  have eu : ∀ {f : MvPolynomial (Fin n) ℂ}, f.IsHomogeneous D → ∑ i, x i * eval x (pderiv i f) = D * eval x f := fun {f} hf => by
    have := congrArg (eval x) hf.sum_X_mul_pderiv
    simpa [map_sum] using this
  have h3 : eval x p + l * eval x q = 0 := by
    have h4 : (D : ℂ) * (eval x p + l * eval x q) = 0 := by
      rw [mul_add, ← eu h1, mul_left_comm, ← eu h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by linear_combination x i * hx i
    exact (mul_eq_zero.1 h4).resolve_left (by exact_mod_cast hD)
  have h5 := congrArg δ h3
  rw [map_add, δ.leibniz, hl, hp x, hq x, map_zero, smul_eq_mul, smul_eq_mul, mul_one, Finset.mul_sum] at h5
  have h6 : ∑ i, eval x (pderiv i p) * δ (x i) + ∑ i, l * (eval x (pderiv i q) * δ (x i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by linear_combination δ (x i) * hx i
  have h7 : eval x q = 0 := by linear_combination h5 - h6
  exact ⟨by rw [h7] at h3; simpa using h3, h7⟩

end Pencil

section H

/-- the golden ratio -/
def gr : ℝ := (1 + √5) / 2

theorem gr_sq : gr * gr = gr + 1 := by
  unfold gr; have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 5 by norm_num); linear_combination this / 4

theorem gr_pos : 0 < gr := by unfold gr; positivity

/-- the golden ratio in `ℂ` -/
def t : ℂ := (gr : ℂ)

theorem t_sq : t * t = t + 1 := by unfold t; exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) gr_sq

theorem re_ne {a : ℝ} (h : 0 < a) : (a : ℂ) ≠ 0 := by exact_mod_cast h.ne'

/-- `I_2` -/
def fA (x : Fin 3 → ℂ) : ℂ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

/-- `I_6`: the product of the 6 linear forms of the five-fold axes -/
def fB (x : Fin 3 → ℂ) : ℂ := ((t + 1) * x 0 ^ 2 - x 1 ^ 2) * ((t + 1) * x 1 ^ 2 - x 2 ^ 2) * ((t + 1) * x 2 ^ 2 - x 0 ^ 2)

/-- `I_10`: the product of the 10 linear forms of the three-fold axes -/
def fC (x : Fin 3 → ℂ) : ℂ := (x 0 ^ 2 - (3 * t + 2) * x 1 ^ 2) * (x 1 ^ 2 - (3 * t + 2) * x 2 ^ 2) * (x 2 ^ 2 - (3 * t + 2) * x 0 ^ 2) *
  (2 * (x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2) - x 0 ^ 4 - x 1 ^ 4 - x 2 ^ 4)

/-- the reflection in the root `(1, τ, τ - 1)/2` -/
def rf (x : Fin 3 → ℂ) : Fin 3 → ℂ := ![x 0 - (x 0 + t * x 1 + (t - 1) * x 2) / 2, x 1 - t * ((x 0 + t * x 1 + (t - 1) * x 2) / 2), x 2 - (t - 1) * ((x 0 + t * x 1 + (t - 1) * x 2) / 2)]

theorem rfA (x : Fin 3 → ℂ) : fA (rf x) = fA x := by
  simp only [fA, rf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((x 0 + t * x 1 + (t - 1) * x 2) ^ 2 / 2) * t_sq

theorem facB (x : Fin 3 → ℂ) : fB x = (t * x 0 + x 1) * (t * x 0 - x 1) * ((t * x 1 + x 2) * (t * x 1 - x 2)) * ((t * x 2 + x 0) * (t * x 2 - x 0)) := by
  have h1 : (t * x 0 + x 1) * (t * x 0 - x 1) = (t + 1) * x 0 ^ 2 - x 1 ^ 2 := by linear_combination x 0 ^ 2 * t_sq
  have h2 : (t * x 1 + x 2) * (t * x 1 - x 2) = (t + 1) * x 1 ^ 2 - x 2 ^ 2 := by linear_combination x 1 ^ 2 * t_sq
  have h3 : (t * x 2 + x 0) * (t * x 2 - x 0) = (t + 1) * x 2 ^ 2 - x 0 ^ 2 := by linear_combination x 2 ^ 2 * t_sq
  rw [h1, h2, h3]; rfl

theorem rfB (x : Fin 3 → ℂ) : fB (rf x) = fB x := by
  rw [facB, facB]
  simp only [rf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set a := x 0; set b := x 1; set c := x 2
  have h1 : t * (a - (a + t * b + (t - 1) * c) / 2) + (b - t * ((a + t * b + (t - 1) * c) / 2)) = -(t * b + c) := by linear_combination (-b - c) * t_sq
  have h2 : t * (a - (a + t * b + (t - 1) * c) / 2) - (b - t * ((a + t * b + (t - 1) * c) / 2)) = t * a - b := by ring
  have h3 : t * (b - t * ((a + t * b + (t - 1) * c) / 2)) + (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = -(t * a + b) := by
    linear_combination (-(a + t * b + (t - 1) * c) / 2 - b - c) * t_sq
  have h4 : t * (b - t * ((a + t * b + (t - 1) * c) / 2)) - (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = -(t * c + a) := by
    linear_combination (-(a + t * b + (t - 1) * c) / 2) * t_sq
  have h5 : t * (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) + (a - (a + t * b + (t - 1) * c) / 2) = -(t * b - c) := by
    linear_combination (-(a + t * b + (t - 1) * c) / 2) * t_sq
  have h6 : t * (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) - (a - (a + t * b + (t - 1) * c) / 2) = t * c - a := by
    linear_combination (-(a + t * b + (t - 1) * c) / 2) * t_sq
  rw [h1, h2, h3, h4, h5, h6]; ring

theorem facC (x : Fin 3 → ℂ) : fC x = (x 0 - (t + 1) * x 1) * (x 0 + (t + 1) * x 1) * ((x 1 - (t + 1) * x 2) * (x 1 + (t + 1) * x 2)) * ((x 2 - (t + 1) * x 0) * (x 2 + (t + 1) * x 0)) *
    ((x 0 + x 1 + x 2) * (-x 0 + x 1 + x 2) * (x 0 - x 1 + x 2) * (x 0 + x 1 - x 2)) := by
  have h : ∀ a b : ℂ, (a - (t + 1) * b) * (a + (t + 1) * b) = a ^ 2 - (3 * t + 2) * b ^ 2 := fun a b => by linear_combination (-b ^ 2) * t_sq
  rw [h, h, h]; unfold fC; ring

theorem rfC (x : Fin 3 → ℂ) : fC (rf x) = fC x := by
  rw [facC, facC]
  simp only [rf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set a := x 0; set b := x 1; set c := x 2
  have h1 : (a - (a + t * b + (t - 1) * c) / 2) - (t + 1) * (b - t * ((a + t * b + (t - 1) * c) / 2)) = c + (t + 1) * a := by linear_combination (((1/2))*a + ((1)+(1/2)*t)*b + ((1/2)+(1/2)*t)*c) * t_sq
  have h2 : (a - (a + t * b + (t - 1) * c) / 2) + (t + 1) * (b - t * ((a + t * b + (t - 1) * c) / 2)) = -(t * (a + b + c)) := by linear_combination (((-1/2))*a + ((-1)+(-1/2)*t)*b + ((-1/2)+(-1/2)*t)*c) * t_sq
  have h3 : (b - t * ((a + t * b + (t - 1) * c) / 2)) - (t + 1) * (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = b - (t + 1) * c := by linear_combination (((1/2))*a + ((1/2)*t)*b + ((-1/2)+(1/2)*t)*c) * t_sq
  have h4 : (b - t * ((a + t * b + (t - 1) * c) / 2)) + (t + 1) * (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = -(t * (a + b - c)) := by linear_combination (((-1/2))*a + ((-1)+(-1/2)*t)*b + ((-1/2)+(-1/2)*t)*c) * t_sq
  have h5 : (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) - (t + 1) * (a - (a + t * b + (t - 1) * c) / 2) = t * (-a + b + c) := by linear_combination ((0)*a + (0)*b + (0)*c) * t_sq
  have h6 : (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) + (t + 1) * (a - (a + t * b + (t - 1) * c) / 2) = a - (t + 1) * b := by linear_combination ((0)*a + ((-1))*b + ((-1))*c) * t_sq
  have h7 : (a - (a + t * b + (t - 1) * c) / 2) + (b - t * ((a + t * b + (t - 1) * c) / 2)) + (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = (1 - t) * (a + (t + 1) * b) := by linear_combination ((0)*a + (0)*b + ((-1))*c) * t_sq
  have h8 : -(a - (a + t * b + (t - 1) * c) / 2) + (b - t * ((a + t * b + (t - 1) * c) / 2)) + (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = (t - 1) * (c - (t + 1) * a) := by linear_combination (((1))*a + ((-1))*b + ((-1))*c) * t_sq
  have h9 : (a - (a + t * b + (t - 1) * c) / 2) - (b - t * ((a + t * b + (t - 1) * c) / 2)) + (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = a - b + c := by linear_combination ((0)*a + (0)*b + (0)*c) * t_sq
  have h10 : (a - (a + t * b + (t - 1) * c) / 2) + (b - t * ((a + t * b + (t - 1) * c) / 2)) - (c - (t - 1) * ((a + t * b + (t - 1) * c) / 2)) = (1 - t) * (b + (t + 1) * c) := by linear_combination ((0)*a + (0)*b + ((1))*c) * t_sq
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have e : t * (t - 1) = 1 := by linear_combination t_sq
  have e3 : t ^ 3 * (t - 1) ^ 3 = 1 := by rw [← mul_pow, e, one_pow]
  generalize a + (t + 1) * b = y1
  generalize a - (t + 1) * b = y2
  generalize b + (t + 1) * c = y3
  generalize b - (t + 1) * c = y4
  generalize c + (t + 1) * a = y5
  generalize c - (t + 1) * a = y6
  generalize a + b + c = y7
  generalize -a + b + c = y8
  generalize a + b - c = y9
  generalize a - b + c = y10
  linear_combination (y1 * y2 * y3 * y4 * y5 * y6 * y7 * y8 * y9 * y10) * e3

end H

end MILJOIN

end

noncomputable section

namespace MILJOIN

open F16 MvPolynomial

open N3LAST (lsub)

section Z

theorem gr_ne (a : ℝ) (h : 0 < a) {b : ℂ} (e : b = (a : ℂ)) : b ≠ 0 := by rw [e]; exact re_ne h

theorem z1 {x y z : ℂ} (hA : x ^ 2 + y ^ 2 + z ^ 2 = 0) (h : y ^ 2 = (t + 1) * x ^ 2)
    (hC : (x ^ 2 - (3 * t + 2) * y ^ 2) * (y ^ 2 - (3 * t + 2) * z ^ 2) * (z ^ 2 - (3 * t + 2) * x ^ 2) * (2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - x ^ 4 - y ^ 4 - z ^ 4) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hz : z ^ 2 = -(t + 2) * x ^ 2 := by linear_combination hA - h
  have g := gr_pos
  have c1 : (3 * t + 2) * (t + 1) - 1 ≠ 0 := gr_ne ((3 * gr + 2) * (gr + 1) - 1) (by nlinarith) (by unfold t; push_cast; ring)
  have c2 : (t + 1) + (3 * t + 2) * (t + 2) ≠ 0 := gr_ne ((gr + 1) + (3 * gr + 2) * (gr + 2)) (by positivity) (by unfold t; push_cast; ring)
  have c3 : (t + 2) + (3 * t + 2) ≠ 0 := gr_ne ((gr + 2) + (3 * gr + 2)) (by positivity) (by unfold t; push_cast; ring)
  have c4 : 1 + (t + 1) ^ 2 + (t + 2) ^ 2 ≠ 0 := gr_ne (1 + (gr + 1) ^ 2 + (gr + 2) ^ 2) (by positivity) (by unfold t; push_cast; ring)
  have e : (((3 * t + 2) * (t + 1) - 1) * ((t + 1) + (3 * t + 2) * (t + 2)) * ((t + 2) + (3 * t + 2)) * (1 + (t + 1) ^ 2 + (t + 2) ^ 2)) * x ^ 10 = 0 := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, show y ^ 4 = (y ^ 2) ^ 2 by ring, hz, h] at hC
    linear_combination (-1 / 2) * hC
  have hx : x = 0 := pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 e).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero c1 c2) c3) c4))
  rw [hx] at h hz
  exact ⟨hx, by simpa using h, by simpa using hz⟩

theorem zero_ABC {x : Fin 3 → ℂ} (hA : fA x = 0) (hB : fB x = 0) (hC : fC x = 0) : x = 0 := by
  unfold fA at hA; unfold fB at hB; unfold fC at hC
  have key : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    rcases mul_eq_zero.1 hB with hB | hB
    · rcases mul_eq_zero.1 hB with hB | hB
      · exact z1 hA (by linear_combination -hB) hC
      · obtain ⟨a, b, c⟩ := z1 (x := x 1) (y := x 2) (z := x 0) (by linear_combination hA) (by linear_combination -hB) (by linear_combination hC)
        exact ⟨c, a, b⟩
    · obtain ⟨a, b, c⟩ := z1 (x := x 2) (y := x 0) (z := x 1) (by linear_combination hA) (by linear_combination -hB) (by linear_combination hC)
      exact ⟨b, c, a⟩
  funext i; fin_cases i
  · exact key.1
  · exact key.2.1
  · exact key.2.2

/-- half of the partial derivative of `I_10` in `x` -/
def dC (x y z : ℂ) : ℂ := x * ((y ^ 2 - (3 * t + 2) * z ^ 2) * (z ^ 2 - (3 * t + 2) * x ^ 2) * (2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - x ^ 4 - y ^ 4 - z ^ 4)
  - (3 * t + 2) * ((x ^ 2 - (3 * t + 2) * y ^ 2) * (y ^ 2 - (3 * t + 2) * z ^ 2)) * (2 * (x ^ 2 * y ^ 2 + y ^ 2 * z ^ 2 + z ^ 2 * x ^ 2) - x ^ 4 - y ^ 4 - z ^ 4)
  + (x ^ 2 - (3 * t + 2) * y ^ 2) * (y ^ 2 - (3 * t + 2) * z ^ 2) * (z ^ 2 - (3 * t + 2) * x ^ 2) * (2 * (y ^ 2 + z ^ 2) - 2 * x ^ 2))

theorem z2 {x y z : ℂ} (hA : x ^ 2 + y ^ 2 + z ^ 2 = 0) (h : x ^ 2 = (3 * t + 2) * y ^ 2) (hd : dC x y z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hz : z ^ 2 = -(3 * t + 3) * y ^ 2 := by linear_combination hA - h
  have g := gr_pos
  have c0 : (3 * t + 2) ≠ 0 := gr_ne (3 * gr + 2) (by positivity) (by unfold t; push_cast; ring)
  have c1 : 1 + (3 * t + 2) * (3 * t + 3) ≠ 0 := gr_ne (1 + (3 * gr + 2) * (3 * gr + 3)) (by positivity) (by unfold t; push_cast; ring)
  have c2 : (3 * t + 3) + (3 * t + 2) ^ 2 ≠ 0 := gr_ne ((3 * gr + 3) + (3 * gr + 2) ^ 2) (by positivity) (by unfold t; push_cast; ring)
  have c3 : (3 * t + 2) ^ 2 + 1 + (3 * t + 3) ^ 2 ≠ 0 := gr_ne ((3 * gr + 2) ^ 2 + 1 + (3 * gr + 3) ^ 2) (by positivity) (by unfold t; push_cast; ring)
  have e : ((1 + (3 * t + 2) * (3 * t + 3)) * ((3 * t + 3) + (3 * t + 2) ^ 2) * ((3 * t + 2) ^ 2 + 1 + (3 * t + 3) ^ 2)) * (x * y ^ 8) = 0 := by
    unfold dC at hd
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, show x ^ 4 = (x ^ 2) ^ 2 by ring, hz, h] at hd
    linear_combination (1 / 2) * hd
  have hxy := (mul_eq_zero.1 e).resolve_left (mul_ne_zero (mul_ne_zero c1 c2) c3)
  have hy : y = 0 := by
    rcases mul_eq_zero.1 hxy with hx | hy
    · rw [hx] at h
      have h' : (3 * t + 2) * y ^ 2 = 0 := by rw [← h]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h').resolve_left c0)
    · exact pow_eq_zero_iff (by norm_num) |>.1 hy
  rw [hy] at h hz
  exact ⟨by simpa using h, hy, by simpa using hz⟩

theorem zero_AdC {x : Fin 3 → ℂ} (hA : fA x = 0) (hC : fC x = 0) (h0 : dC (x 0) (x 1) (x 2) = 0) (h1 : dC (x 1) (x 2) (x 0) = 0) (h2 : dC (x 2) (x 0) (x 1) = 0) : x = 0 := by
  unfold fA at hA; unfold fC at hC
  have key : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
    by_cases a1 : x 0 ^ 2 - (3 * t + 2) * x 1 ^ 2 = 0
    · exact z2 hA (sub_eq_zero.1 a1) h0
    by_cases a2 : x 1 ^ 2 - (3 * t + 2) * x 2 ^ 2 = 0
    · obtain ⟨a, b, c⟩ := z2 (x := x 1) (y := x 2) (z := x 0) (by linear_combination hA) (sub_eq_zero.1 a2) h1
      exact ⟨c, a, b⟩
    by_cases a3 : x 2 ^ 2 - (3 * t + 2) * x 0 ^ 2 = 0
    · obtain ⟨a, b, c⟩ := z2 (x := x 2) (y := x 0) (z := x 1) (by linear_combination hA) (sub_eq_zero.1 a3) h2
      exact ⟨b, c, a⟩
    have hL := mul_ne_zero (mul_ne_zero a1 a2) a3
    have hq := (mul_eq_zero.1 hC).resolve_left hL
    set L := (x 0 ^ 2 - (3 * t + 2) * x 1 ^ 2) * (x 1 ^ 2 - (3 * t + 2) * x 2 ^ 2) * (x 2 ^ 2 - (3 * t + 2) * x 0 ^ 2) with hLd
    have e0 : L * x 0 ^ 3 = 0 := by
      unfold dC at h0; rw [hq] at h0
      rw [hLd]; linear_combination (-1 / 4) * h0 + (1 / 2) * L * x 0 * hA
    have e1 : L * x 1 ^ 3 = 0 := by
      unfold dC at h1
      rw [show 2 * (x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 2 * x 0 ^ 2 + x 0 ^ 2 * x 1 ^ 2) - x 1 ^ 4 - x 2 ^ 4 - x 0 ^ 4 = 0 by linear_combination hq] at h1
      rw [hLd]; linear_combination (-1 / 4) * h1 + (1 / 2) * L * x 1 * hA
    have e2 : L * x 2 ^ 3 = 0 := by
      unfold dC at h2
      rw [show 2 * (x 2 ^ 2 * x 0 ^ 2 + x 0 ^ 2 * x 1 ^ 2 + x 1 ^ 2 * x 2 ^ 2) - x 2 ^ 4 - x 0 ^ 4 - x 1 ^ 4 = 0 by linear_combination hq] at h2
      rw [hLd]; linear_combination (-1 / 4) * h2 + (1 / 2) * L * x 2 * hA
    have fin : ∀ {a : ℂ}, L * a ^ 3 = 0 → a = 0 := fun h => pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h).resolve_left hL)
    exact ⟨fin e0, fin e1, fin e2⟩
  funext i; fin_cases i
  · exact key.1
  · exact key.2.1
  · exact key.2.2

end Z

section P

def pA : MvPolynomial (Fin 3) ℂ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

def pB : MvPolynomial (Fin 3) ℂ := (C (t + 1) * X 0 ^ 2 - X 1 ^ 2) * (C (t + 1) * X 1 ^ 2 - X 2 ^ 2) * (C (t + 1) * X 2 ^ 2 - X 0 ^ 2)

def pC : MvPolynomial (Fin 3) ℂ := (X 0 ^ 2 - C (3 * t + 2) * X 1 ^ 2) * (X 1 ^ 2 - C (3 * t + 2) * X 2 ^ 2) * (X 2 ^ 2 - C (3 * t + 2) * X 0 ^ 2) *
  (C 2 * (X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 0 ^ 2) - X 0 ^ 4 - X 1 ^ 4 - X 2 ^ 4)

theorem evA (x : Fin 3 → ℂ) : eval x pA = fA x := by simp [pA, fA]

theorem evB (x : Fin 3 → ℂ) : eval x pB = fB x := by simp [pB, fB]

theorem evC (x : Fin 3 → ℂ) : eval x pC = fC x := by simp [pC, fC]

theorem hX (i : Fin 3) (k : ℕ) : (X i ^ k : MvPolynomial (Fin 3) ℂ).IsHomogeneous k := by simpa using (isHomogeneous_X ℂ i).pow k

theorem hCX (c : ℂ) {p : MvPolynomial (Fin 3) ℂ} {k : ℕ} (h : p.IsHomogeneous k) : (C c * p).IsHomogeneous k := by simpa using (isHomogeneous_C (Fin 3) c).mul h

theorem homA : pA.IsHomogeneous 2 := ((hX 0 2).add (hX 1 2)).add (hX 2 2)

theorem homB : pB.IsHomogeneous 6 := (((hCX _ (hX 0 2)).sub (hX 1 2)).mul ((hCX _ (hX 1 2)).sub (hX 2 2))).mul ((hCX _ (hX 2 2)).sub (hX 0 2))

theorem homC : pC.IsHomogeneous 10 := ((((hX 0 2).sub (hCX _ (hX 1 2))).mul ((hX 1 2).sub (hCX _ (hX 2 2)))).mul ((hX 2 2).sub (hCX _ (hX 0 2)))).mul
  ((((hCX _ ((((hX 0 2).mul (hX 1 2)).add ((hX 1 2).mul (hX 2 2))).add ((hX 2 2).mul (hX 0 2)))).sub (hX 0 4)).sub (hX 1 4)).sub (hX 2 4))

theorem dA (x : Fin 3 → ℂ) (i : Fin 3) : eval x (pderiv i pA) = 2 * x i := by
  fin_cases i <;> simp [pA, pderiv_X, Pi.single_apply]

theorem dC0 (x : Fin 3 → ℂ) : eval x (pderiv 0 pC) = 2 * dC (x 0) (x 1) (x 2) := by
  simp [pC, dC, pderiv_X, Pi.single_apply]; ring

theorem dC1 (x : Fin 3 → ℂ) : eval x (pderiv 1 pC) = 2 * dC (x 1) (x 2) (x 0) := by
  simp [pC, dC, pderiv_X, Pi.single_apply]; ring

theorem dC2 (x : Fin 3 → ℂ) : eval x (pderiv 2 pC) = 2 * dC (x 2) (x 0) (x 1) := by
  simp [pC, dC, pderiv_X, Pi.single_apply]; ring

variable {δ : Derivation ℚ ℂ ℂ}

theorem δ_t : δ t = 0 := by
  have h := congrArg δ t_sq
  rw [δ.leibniz, map_add, show (1 : ℂ) = ((1 : ℕ) : ℂ) by norm_num, δ.map_natCast, smul_eq_mul, add_zero] at h
  have h2 : (2 * t - 1) * δ t = 0 := by linear_combination h
  refine (mul_eq_zero.1 h2).resolve_left ?_
  refine gr_ne (√5) (by positivity) ?_
  unfold t gr; push_cast; ring

theorem δ_n (n : ℕ) [n.AtLeastTwo] : δ (OfNat.ofNat n : ℂ) = 0 := by
  rw [← Nat.cast_ofNat (R := ℂ)]; exact δ.map_natCast _

theorem δ_1 : δ (1 : ℂ) = 0 := by have := δ.map_natCast 1; simpa using this

theorem flA : Flat δ pA := (((Flat.X 0).pow 2).add ((Flat.X 1).pow 2)).add ((Flat.X 2).pow 2)

theorem flB : Flat δ pB := by
  have h : δ (t + 1) = 0 := by rw [map_add, δ_t, δ_1, add_zero]
  exact ((((Flat.C h).mul ((Flat.X 0).pow 2)).sub ((Flat.X 1).pow 2)).mul (((Flat.C h).mul ((Flat.X 1).pow 2)).sub ((Flat.X 2).pow 2))).mul (((Flat.C h).mul ((Flat.X 2).pow 2)).sub ((Flat.X 0).pow 2))

theorem flC : Flat δ pC := by
  have h : δ (3 * t + 2) = 0 := by rw [map_add, δ.leibniz, δ_t, δ_n, δ_n]; simp
  have h2 : δ (2 : ℂ) = 0 := δ_n 2
  exact ((((((Flat.X 0).pow 2).sub ((Flat.C h).mul ((Flat.X 1).pow 2))).mul (((Flat.X 1).pow 2).sub ((Flat.C h).mul ((Flat.X 2).pow 2)))).mul (((Flat.X 2).pow 2).sub ((Flat.C h).mul ((Flat.X 0).pow 2))))).mul
    (((((Flat.C h2).mul (((((Flat.X 0).pow 2).mul ((Flat.X 1).pow 2)).add (((Flat.X 1).pow 2).mul ((Flat.X 2).pow 2))).add (((Flat.X 2).pow 2).mul ((Flat.X 0).pow 2)))).sub ((Flat.X 0).pow 4)).sub ((Flat.X 1).pow 4)).sub ((Flat.X 2).pow 4))

end P

end MILJOIN

end

noncomputable section

namespace MILJOIN

open F16 MvPolynomial

open N3LAST (lsub)

section HH

/-- one of three forms: a form `q` with critical points off the conic `I_2 = 0`, added to a power of `I_2` -/
theorem red {δ : Derivation ℚ ℂ ℂ} {l : ℂ} (hl : δ l = 1) {k : ℕ} (hk : 2 ≤ k) {q : MvPolynomial (Fin 3) ℂ} (hq : q.IsHomogeneous (2 * k)) (fq : Flat δ q)
    (hc : ∀ x, fA x = 0 → eval x q = 0 → (∀ i, eval x (pderiv i q) = 0) → x = 0) :
    (pA ^ k + C l * q).IsHomogeneous (2 * k) ∧ ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i (pA ^ k + C l * q)) = 0) → x = 0 := by
  have h1 : (pA ^ k).IsHomogeneous (2 * k) := homA.pow k
  refine ⟨h1.add (hCX l hq), fun x hx => ?_⟩
  have hx' : ∀ i, eval x (pderiv i (pA ^ k)) + l * eval x (pderiv i q) = 0 := fun i => by
    have := hx i; rwa [map_add, pderiv_C_mul, map_add, map_mul, eval_C] at this
  obtain ⟨e1, e2⟩ := pencil hl (by omega) (flA.pow k) fq h1 hq hx'
  rw [map_pow, evA] at e1
  have hA : fA x = 0 := pow_eq_zero_iff (by omega) |>.1 e1
  have hl0 : l ≠ 0 := fun h => by rw [h, map_zero] at hl; exact zero_ne_one hl
  refine hc x hA e2 fun i => ?_
  have h3 := hx' i
  rw [pderiv_pow, map_mul, map_mul, map_pow, evA, hA, zero_pow (by omega), mul_zero, zero_mul, zero_add] at h3
  exact (mul_eq_zero.1 h3).resolve_left hl0

theorem of_two {x : Fin 3 → ℂ} {c : ℂ} (hc : c ≠ 0) (h : ∀ i, 2 * x i * c = 0) : x = 0 := by
  funext i
  have h1 := (mul_eq_zero.1 (h i)).resolve_right hc
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- **the form in orthogonal coordinates**, every level `m ≥ 1` -/
theorem form_H {m : ℕ} (hm : 1 ≤ m) : ∃ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous (m * 10 + 2) ∧
    (∀ x y, fA x = fA y → fB x = fB y → fC x = fC y → eval x F = eval y F) ∧ ∀ x : Fin 3 → ℂ, (∀ i, eval x (pderiv i F) = 0) → x = 0 := by
  obtain ⟨δ, l, hl⟩ := ex_der
  have hm0 : m ≠ 0 := by omega
  have h10 : (pA * pC ^ m).IsHomogeneous (2 + 10 * m) := homA.mul (homC.pow m)
  have h2k : 2 * (5 * m + 1) = m * 10 + 2 := by ring
  rw [← h2k]
  have hcase : (∃ k, 2 ≤ k ∧ 3 * k = 5 * m + 1) ∨ (∃ k, 2 ≤ k ∧ 3 * k + 5 = 5 * m + 1) ∨ ∃ k k', 2 ≤ k ∧ 1 ≤ k' ∧ 3 * k + 10 = 5 * m + 1 ∧ 3 * k' = 5 * m := by
    have h := Nat.mod_lt m (show 0 < 3 by norm_num)
    obtain ⟨j, hj⟩ : ∃ j, j = m / 3 := ⟨_, rfl⟩
    have h2 := Nat.div_add_mod m 3
    interval_cases h3 : m % 3
    · exact Or.inr (Or.inr ⟨5 * j - 3, 5 * j, by omega, by omega, by omega, by omega⟩)
    · exact Or.inl ⟨5 * j + 2, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨5 * j + 2, by omega, by omega⟩)
  rcases hcase with ⟨k, hk, e⟩ | ⟨k, hk, e⟩ | ⟨k, k', hk, hk', e, e'⟩
  · have hq : (pA * pC ^ m + pB ^ k).IsHomogeneous (2 * (5 * m + 1)) := by
      have h := homB.pow k
      rw [show 6 * k = 2 * (5 * m + 1) by omega] at h
      rw [show 2 + 10 * m = 2 * (5 * m + 1) by ring] at h10
      exact h10.add h
    obtain ⟨h1, h2⟩ := red (k := 5 * m + 1) hl (by omega) hq ((flA.mul (flC.pow m)).add (flB.pow k)) fun x hA h0 hx => by
      rw [map_add, map_mul, map_pow, map_pow, evA, evB, evC, hA, zero_mul, zero_add] at h0
      have hB : fB x = 0 := pow_eq_zero_iff (by omega) |>.1 h0
      by_cases hC : fC x = 0
      · exact zero_ABC hA hB hC
      refine of_two (pow_ne_zero m hC) fun i => ?_
      have h3 := hx i
      simp only [map_add, pderiv_mul, pderiv_pow, map_mul, map_pow, evA, evB, evC, dA, hA, hB, zero_mul, mul_zero, add_zero, zero_pow (show k - 1 ≠ 0 by omega)] at h3
      exact h3
    refine ⟨_, h1, fun x y a b c => ?_, h2⟩
    simp only [map_add, map_mul, map_pow, evA, evB, evC, a, b, c, eval_C]
  · have hq : (pA * pC ^ m + pB ^ k * pC).IsHomogeneous (2 * (5 * m + 1)) := by
      have h := (homB.pow k).mul homC
      rw [show 6 * k + 10 = 2 * (5 * m + 1) by omega] at h
      rw [show 2 + 10 * m = 2 * (5 * m + 1) by ring] at h10
      exact h10.add h
    obtain ⟨h1, h2⟩ := red (k := 5 * m + 1) hl (by omega) hq ((flA.mul (flC.pow m)).add ((flB.pow k).mul flC)) fun x hA h0 hx => by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, evA, evB, evC, hA, zero_mul, zero_add] at h0
      by_cases hB : fB x = 0
      · by_cases hC : fC x = 0
        · exact zero_ABC hA hB hC
        refine of_two (pow_ne_zero m hC) fun i => ?_
        have h3 := hx i
        simp only [map_add, pderiv_mul, pderiv_pow, map_mul, map_pow, evA, evB, evC, dA, hA, hB, zero_mul, mul_zero, add_zero, zero_pow (show k - 1 ≠ 0 by omega), zero_pow (show k ≠ 0 by omega)] at h3
        exact h3
      · have hC : fC x = 0 := (mul_eq_zero.1 h0).resolve_left (pow_ne_zero k hB)
        have h4 : ∀ i, eval x (pderiv i pC) = 0 := fun i => by
          have h3 := hx i
          rw [map_add, pderiv_mul, pderiv_mul] at h3
          simp only [map_add, map_mul, map_pow, evA, evB, evC, dA, hA, hC, zero_mul, mul_zero, add_zero, zero_add, zero_pow hm0] at h3
          exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero k hB)
        have h5 : ∀ {a : ℂ}, 2 * a = 0 → a = 0 := fun h => (mul_eq_zero.1 h).resolve_left two_ne_zero
        exact zero_AdC hA hC (h5 ((dC0 x).symm.trans (h4 0))) (h5 ((dC1 x).symm.trans (h4 1))) (h5 ((dC2 x).symm.trans (h4 2)))
    refine ⟨_, h1, fun x y a b c => ?_, h2⟩
    simp only [map_add, map_mul, map_pow, evA, evB, evC, a, b, c, eval_C]
  · have hq : (pA * pC ^ m + pA * pB ^ k' + pB ^ k * pC ^ 2).IsHomogeneous (2 * (5 * m + 1)) := by
      have h := (homB.pow k).mul (homC.pow 2)
      have h' := homA.mul (homB.pow k')
      rw [show 6 * k + 10 * 2 = 2 * (5 * m + 1) by omega] at h
      rw [show 2 + 6 * k' = 2 * (5 * m + 1) by omega] at h'
      rw [show 2 + 10 * m = 2 * (5 * m + 1) by ring] at h10
      exact (h10.add h').add h
    obtain ⟨h1, h2⟩ := red (k := 5 * m + 1) hl (by omega) hq (((flA.mul (flC.pow m)).add (flA.mul (flB.pow k'))).add ((flB.pow k).mul (flC.pow 2))) fun x hA h0 hx => by
      simp only [map_add, map_mul, map_pow, evA, evB, evC, hA, zero_mul, zero_add] at h0
      by_cases hB : fB x = 0
      · by_cases hC : fC x = 0
        · exact zero_ABC hA hB hC
        refine of_two (pow_ne_zero m hC) fun i => ?_
        have h3 := hx i
        simp only [map_add, pderiv_mul, pderiv_pow, map_mul, map_pow, evA, evB, evC, dA, hA, hB, zero_mul, mul_zero, add_zero, zero_pow (show k - 1 ≠ 0 by omega), zero_pow (show k ≠ 0 by omega), zero_pow (show k' ≠ 0 by omega)] at h3
        exact h3
      · have hC : fC x = 0 := pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 h0).resolve_left (pow_ne_zero k hB))
        refine of_two (pow_ne_zero k' hB) fun i => ?_
        have h3 := hx i
        simp only [map_add, pderiv_mul, pderiv_pow, map_mul, map_pow, evA, evB, evC, dA, hA, hC, zero_mul, mul_zero, add_zero, zero_add, zero_pow hm0, zero_pow (show 2 ≠ 0 by norm_num), zero_pow (show 2 - 1 ≠ 0 by norm_num)] at h3
        exact h3
    refine ⟨_, h1, fun x y a b c => ?_, h2⟩
    simp only [map_add, map_mul, map_pow, evA, evB, evC, a, b, c, eval_C]

/-- `√2` times the simple roots (of length `√2`): `(2,0,0)`, `(-1,-τ,1-τ)`, `(0,2,0)` -/
def cH : Matrix (Fin 3) (Fin 3) ℂ := !![2, -1, 0; 0, -t, 2; 0, 1 - t, 0]

theorem good_H {W : Type} [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Q, MILROT.IsGood cs (m * 10 + 2) Q := by
  obtain ⟨F, h1, h2, h3⟩ := form_H hm
  have ht1 : 1 - t ≠ 0 := by
    have h : t * (t - 1) = 1 := by linear_combination t_sq
    intro h0
    rw [show t - 1 = -(1 - t) by ring, h0] at h; simp at h
  have m0 : ∀ z, cH.mulVec z 0 = 2 * z 0 - z 1 := fun z => by simp [cH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have m1 : ∀ z, cH.mulVec z 1 = -t * z 1 + 2 * z 2 := fun z => by simp [cH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have m2 : ∀ z, cH.mulVec z 2 = (1 - t) * z 1 := fun z => by simp [cH, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have gd : ∀ i, THMRED.gramOf CoxeterMatrix.H₃ i i = 2 := fun i => by unfold THMRED.gramOf; simp
  have c3 : Real.cos (Real.pi / ((3 : ℕ) : ℝ)) = 1 / 2 := by push_cast; exact Real.cos_pi_div_three
  have c2 : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by push_cast; exact Real.cos_pi_div_two
  have c5 : Real.cos (Real.pi / ((5 : ℕ) : ℝ)) = gr / 2 := by push_cast; rw [Real.cos_pi_div_five]; unfold gr; ring
  have g01 : THMRED.gramOf CoxeterMatrix.H₃ 0 1 = -1 := by unfold THMRED.gramOf; rw [show CoxeterMatrix.H₃ 0 1 = 3 from rfl, c3]; norm_num
  have g10 : THMRED.gramOf CoxeterMatrix.H₃ 1 0 = -1 := by unfold THMRED.gramOf; rw [show CoxeterMatrix.H₃ 1 0 = 3 from rfl, c3]; norm_num
  have g02 : THMRED.gramOf CoxeterMatrix.H₃ 0 2 = 0 := by unfold THMRED.gramOf; rw [show CoxeterMatrix.H₃ 0 2 = 2 from rfl, c2]; norm_num
  have g20 : THMRED.gramOf CoxeterMatrix.H₃ 2 0 = 0 := by unfold THMRED.gramOf; rw [show CoxeterMatrix.H₃ 2 0 = 2 from rfl, c2]; norm_num
  have g12 : THMRED.gramOf CoxeterMatrix.H₃ 1 2 = -gr := by unfold THMRED.gramOf; rw [show CoxeterMatrix.H₃ 1 2 = 5 from rfl, c5]; ring
  have g21 : THMRED.gramOf CoxeterMatrix.H₃ 2 1 = -gr := by unfold THMRED.gramOf; rw [show CoxeterMatrix.H₃ 2 1 = 5 from rfl, c5]; ring
  have mirror : ∀ x y : Fin 3 → ℂ, x 0 ^ 2 = y 0 ^ 2 → x 1 ^ 2 = y 1 ^ 2 → x 2 ^ 2 = y 2 ^ 2 → eval x F = eval y F := fun x y a b c => by
    have q : ∀ i, x i ^ 2 = y i ^ 2 → x i ^ 4 = y i ^ 4 := fun i h => by rw [show x i ^ 4 = (x i ^ 2) ^ 2 by ring, h]; ring
    refine h2 x y ?_ ?_ ?_
    · unfold fA; rw [a, b, c]
    · unfold fB; rw [a, b, c]
    · unfold fC; rw [a, b, c, q 0 a, q 1 b, q 2 c]
  refine ⟨_, good_sub cs cH h1 (fun i z => ?_) fun z hz => ?_⟩
  · fin_cases i
    · have e : ∑ l, ((THMRED.gramOf CoxeterMatrix.H₃ 0 l : ℝ) : ℂ) * z l = cH.mulVec z 0 := by
        rw [Fin.sum_univ_three, gd, g01, g02, m0]; push_cast; ring
      simp only [Fin.zero_eta, e]
      refine mirror _ _ ?_ ?_ ?_
      · simp [cH]; ring
      · simp [cH]
      · simp [cH]
    · have e : (fun k => cH.mulVec z k - cH k 1 * ∑ l, ((THMRED.gramOf CoxeterMatrix.H₃ 1 l : ℝ) : ℂ) * z l) = rf (cH.mulVec z) := by
        have e1 : ∑ l, ((THMRED.gramOf CoxeterMatrix.H₃ 1 l : ℝ) : ℂ) * z l = -(cH.mulVec z 0 + t * cH.mulVec z 1 + (t - 1) * cH.mulVec z 2) / 2 := by
          rw [Fin.sum_univ_three, gd, g10, g12, m0, m1, m2, show ((-gr : ℝ) : ℂ) = -t by unfold t; push_cast; ring]; push_cast; linear_combination (-z 1) * t_sq
        rw [e1]
        funext k; fin_cases k
        · simp [cH, rf]; ring
        · simp [cH, rf]; ring
        · simp [cH, rf]; ring
      show eval (fun k => cH.mulVec z k - cH k 1 * ∑ l, ((THMRED.gramOf CoxeterMatrix.H₃ 1 l : ℝ) : ℂ) * z l) F = _
      rw [e]
      exact h2 _ _ (rfA _) (rfB _) (rfC _)
    · have e : ∑ l, ((THMRED.gramOf CoxeterMatrix.H₃ 2 l : ℝ) : ℂ) * z l = cH.mulVec z 1 := by
        rw [Fin.sum_univ_three, gd, g20, g21, m1]; unfold t; push_cast; ring
      show eval (fun k => cH.mulVec z k - cH k 2 * ∑ l, ((THMRED.gramOf CoxeterMatrix.H₃ 2 l : ℝ) : ℂ) * z l) F = _
      rw [e]
      refine mirror _ _ ?_ ?_ ?_
      · simp [cH]
      · simp [cH]; ring
      · simp [cH]
  · have hg : ∀ g : Fin 3 → ℂ, (∀ j, ∑ k, cH k j * g k = 0) → ∀ i, g i = 0 := fun g hz => by
      have k0 := hz 0
      have k1 := hz 1
      have k2 := hz 2
      rw [Fin.sum_univ_three] at k0 k1 k2
      simp only [cH, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add] at k0 k1 k2
      have a0 := (mul_eq_zero.1 k0).resolve_left two_ne_zero
      have a1 := (mul_eq_zero.1 k2).resolve_left two_ne_zero
      have a2 : g 2 = 0 := by
        refine (mul_eq_zero.1 (?_ : (1 - t) * _ = 0)).resolve_left ht1
        linear_combination k1 + a0 + t * a1
      intro i; fin_cases i
      · exact a0
      · exact a1
      · exact a2
    have hx : cH.mulVec z = 0 := h3 _ (hg _ hz)
    have b0 := congrFun hx 0
    have b1 := congrFun hx 1
    have b2 := congrFun hx 2
    rw [m0, Pi.zero_apply] at b0
    rw [m1, Pi.zero_apply] at b1
    rw [m2, Pi.zero_apply] at b2
    have z1 := (mul_eq_zero.1 b2).resolve_left ht1
    rw [z1] at b0 b1
    funext j; fin_cases j
    · simpa using b0
    · exact z1
    · simpa using b1

end HH

end MILJOIN

end

noncomputable section

namespace MILJOIN

open F16

theorem ord_B {n : ℕ} (hn : 1 ≤ n) {W : Type} [Group W] [Finite W] {cs : CoxeterSystem (CoxeterMatrix.B n) W} (χ : Bicolouring cs) : χ.order = 2 * n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (FOLDB.order_B (CoxeterMatrix.A (2 * m + 1)).toCoxeterSystem χ).trans (by ring)

theorem irr_B {n : ℕ} (hn : 1 ≤ n) : IsIrreducible (CoxeterMatrix.B n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact FOLDB.irrB m

theorem ord_I {s : ℕ} (hs : 1 ≤ s) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs) :
    IsIrreducible (CoxeterMatrix.I s) ∧ χ.order = s + 2 := FANEXB.irrm (m := s + 2) (by omega) cs χ

end MILJOIN

/-- **GOODFORM** -/
def UNIT_GOODFORM : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∀ r : ℕ, 1 ≤ r → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A r) W) (χ : F16.Bicolouring cs), ∃ Q, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : F16.Bicolouring cs), ∃ Q, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : F16.Bicolouring cs), ∃ Q, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : F16.Bicolouring cs), ∃ Q, MILROT.IsGood cs (m * χ.order + 2) Q

theorem unitProof_GOODFORM : UNIT_GOODFORM := by
  refine fun m hm => ⟨fun r hr W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_, fun s hs W _ _ cs χ => ?_, fun W _ _ cs χ => ?_⟩
  · rw [DICTA.typeA_order χ (by omega)]; exact MILJOIN.good_A hr cs m
  · rw [MILJOIN.ord_B (by omega) χ]; exact MILJOIN.good_B hn cs m
  · rw [(MILJOIN.ord_I hs cs χ).2]; exact MILJOIN.good_I cs hm
  · rw [L85Row.TH3.order cs χ]; exact MILJOIN.good_H cs hm

end
