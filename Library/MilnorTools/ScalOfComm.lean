/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrSumRe
public import Library.MilnorTools.MutTNonlin
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.Bridge

@[expose] public section

/-!
# The half turns of the edge basis and a real form of the solutions

HAND PROOF. `C` is the open chamber, `W` is irreducible of rank at least `2`, and `p_j` is the solution on the tube `C + iV` with the values `δ_ij` at the edges `ω_i` (`EB.ex`).
(1) Half turns. The tube, and the set `D_j^±` where all positive roots but `α_j` have positive real part and `± Im α_j > 0`, are convex and meet no mirror. So a solution on the tube continues through `D_j^±` to the tube of `s_j C`, and in one way (`turn_ex`, `turn_uniq`).
(2) On a complex line through a point of the wall `j` the normal component `h` of the gradient has `h' = h/t + A`, and the other components have bounded coefficients. Growth estimates on rays give that all are bounded and that `h = O(√|t|)` (`Slice.bdd`, `Slice.h_sqrt`). So the integral over a small half circle gives the jump formula
`h(-r)/(-r) - h(r)/r = ± iπ A(r) + O(√r)` (`Slice.jump`, `turn_jump`).
(3) The values are continuous at the wall, so a half turn adds a multiple of `p_j` (`turn_num`). By (2) the multiple is `± i d_jk` with a real number `d_jk` (`jump_lim`). For `k = j` it is `0`, because `p_j` is `0` on the wall `j`. For `k ≠ j` it is positive if `α_j` and `α_k` are not orthogonal, because `p_k` is `0` on the wall `k` and positive off it, and then a sum with nonnegative weights is positive near the wall (`Sig.wall_data`,
`SR_data`, `NR_pos`, `numbers`).
(4) The continuation through `V + iC` along a reduced word is a product of half turns (`via_step`, `via_alt`). The two alternating words of length `m_jk` give the same element, so the matrices of the half turns satisfy the braid relation (`braid`). For `m_jk = 2` this gives `d_jk = 0` (`Alg.comm_zero`). For `m_jk ≥ 3` it makes the power `m_jk` of a product of two
transvections a scalar (`Alg.pow_scal`), and the eigenvalues give `d_jk d_kj = 4 cos²(π t/m_jk)` with `1 ≤ t < m_jk/2` (`Alg.cos_of_braid`, `half_bc`).
(5) Let `q_j = p_j` for one colour and `q_j = i p_j` for the other. By (4) the half turns are real in the basis `q` (`ph_uu`, `turn_real`), so the continuation through `V + iC` keeps the real span of the `q_j` (`via_real`, `RU_iff`). On a small box around a regular point this span does not depend on the tube that is used (`loc`). So it is a real form, invariant
under `W` and locally constant (`real_form`). `unitProof_CLHREAL` collects all parts.

FIDELITY. This is a support file. It states no printed result of the paper. The solutions are those of level one.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLSOL OBEDGE CLMAXI

attribute [local instance high] Finset.decidableDforallFinset

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The convex set `D_j^±` (`s = 1` or `s = -1`): `Re (b, z) > 0` for each positive root `b` that is not `α_j`, and `s Im (α_j, z) > 0`. It meets the tube `C + iV` and the tube `s_j(C + iV)`, that have the wall `H_j` in common. -/
def Dj (cs : CoxeterSystem M W) (s : ℝ) (j : B) : Set (B → ℂ) :=
  {z | (∀ u : Lbl cs, IsNonneg u.1 → u.1 ≠ simpleRoot j → 0 < (pr M u.1 z).re) ∧ 0 < s * (pr M (simpleRoot j) z).im}

/-- The action of `g ∈ W` on `V_ℂ`, in the complex coordinates. -/
noncomputable def wa (cs : CoxeterSystem M W) (g : W) (z : B → ℂ) : B → ℂ := vc cs (g • (vcH cs).symm z)

/-- `g` is the half turn of `f` through `D_j^±`: the function `f` on the tube `C + iV` has the continuation `F` through `D_j^±` to the tube `s_j(C + iV)`, and `g(z) = F(s_j z)`. -/
def IsTurn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (s : ℝ) (j : B) (f g : (B → ℂ) → ℂ) : Prop :=
  ∃ F : (B → ℂ) → ℂ, (∀ z ∈ Dj cs s j, IsSol cs χ F z) ∧ (∀ z ∈ tube M, z ∈ Dj cs s j → F z = f z) ∧ ∀ z ∈ tube M, wa cs (cs.simple j) z ∈ Dj cs s j → g z = F (wa cs (cs.simple j) z)

/-- `q_j = p_j` for the black nodes (colour `true`) and `q_j = i p_j` for the white nodes (colour `false`). -/
noncomputable def qq {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (j : B) (z : B → ℂ) : ℂ := (if χ.colour j then 1 else Complex.I) * p j z

end Def

/-- **THE HALF TURNS AND THE REAL FORM.** `W` finite irreducible of rank at least 2, with a colouring; `C` the open chamber, `tube M = C + iV`, `ω_i` the edges of the chamber (the dual basis of the simple roots). There are functions `p_j` and real numbers `d_jk` with:
(0) `p_j` is a solution on the tube, continuous on its closure, with the values `δ_ij` at `ω_i`; at the real points of the closed chamber it is real, `0` on the wall `H_j`, and positive off this wall; and at each point of the tube the gradients of the `p_j` are independent (so they are a basis of the solutions);
(a) the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j`, and there is no other; `d_jj = 0`;
(b) `d_jk = 0` if `m_jk = 2`;
(c) if `m = m_jk ≥ 3`, then `d_jk d_kj = 4 cos²(π t/m)` with an integer `t`, `1 ≤ t < m/2`; so it is `1` if `m = 3`;
(d) `d_jk > 0` if `m_jk ≥ 3`;
(e) there is a real form `R` of the solutions at all regular points, invariant under `W` and locally constant (`CLMAXI.IsRealForm`), that is the real span of the `q_j` at the points of the tube: `q_j = p_j` for the black nodes, `q_j = i p_j` for the white nodes. -/
def UNIT_CLHREAL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∃ (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ),
      (∀ j, (∀ z ∈ tube M, IsSol cs χ (p j) z) ∧ ContinuousOn (p j) (closure (tube M))) ∧
      (∀ i j, p j (cv (ω i)) = if i = j then 1 else 0) ∧
      (∀ j, ∀ x ∈ cCh M, (p j (re2c x)).im = 0 ∧ (prR M (simpleRoot j) x = 0 → p j (re2c x) = 0) ∧ (prR M (simpleRoot j) x ≠ 0 → 0 < (p j (re2c x)).re)) ∧
      (∀ z ∈ tube M, (fderiv ℂ (fun z i => p i z) z).IsInvertible) ∧
      (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z) ∧
        ∀ g, IsTurn cs χ s j (p k) g → ∀ z ∈ tube M, wa cs (cs.simple j) z ∈ Dj cs s j → g z = p k z + s * Complex.I * d j k * p j z) ∧
      (∀ j, d j j = 0) ∧
      (∀ j k, M j k = 2 → d j k = 0) ∧
      (∀ j k, 3 ≤ M j k → ∃ t : ℕ, 1 ≤ t ∧ 2 * t < M j k ∧ d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 ∧ (M j k = 3 → d j k * d k j = 1)) ∧
      (∀ j k, 3 ≤ M j k → 0 < d j k) ∧
      ∃ R : Reg cs → Set ((B → ℂ) → ℂ), CLMAXI.IsRealForm cs χ R ∧
        ∀ e : Reg cs, vc cs e.1 ∈ tube M → ∀ f, f ∈ R e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * qq χ p i z

end CLHREAL

section

namespace CLHREAL.Alg

open Matrix

/-- the alternating product of `n` factors `y, x, y, ...` with the leftmost factor `y`; `alt x y (n+1) = y * alt y x n` -/
def alt {G : Type*} [Monoid G] : ℕ → G → G → G
  | 0, _, _ => 1
  | n + 1, x, y => y * alt n y x

theorem alt_even {G : Type*} [Monoid G] (x y : G) (r : ℕ) : alt (2 * r) x y = (y * x) ^ r := by
  induction r with
  | zero => rw [pow_zero]; rfl
  | succ r ih =>
    show y * (x * alt (2 * r) x y) = _
    rw [ih, pow_succ', mul_assoc]

theorem alt_odd {G : Type*} [Monoid G] (x y : G) (r : ℕ) : alt (2 * r + 1) x y = (y * x) ^ r * y := by
  show y * alt (2 * r) y x = _
  rw [alt_even]
  exact SemiconjBy.pow_right (show SemiconjBy y (x * y) (y * x) from (mul_assoc _ _ _).symm) r

def Um (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, a; 0, 1]

def Lm (b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; b, 1]

theorem scal_of_comm {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {D : Matrix (Fin 2) (Fin 2) ℂ} (h1 : Um a * D = D * Um a) (h2 : Lm b * D = D * Lm b) : D = D 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h1 0) 0
  have e3 := congrFun (congrFun h2 0) 0
  simp [Um, Lm, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  have h10 : D 1 0 = 0 := by rcases e2 with h | h; exact absurd h ha; exact h
  have h01 : D 0 1 = 0 := by rcases e3 with h | h; exact h; exact absurd h hb
  have h11 : D 1 1 = D 0 0 := by
    have : a * (D 1 1 - D 0 0) = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h01, h11]

/-- the braid relation of length `m` makes the power `(U L)^m` the scalar `(-1)^m` -/
theorem pow_scal {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {m : ℕ} (h : alt m (Um a) (Lm b) = alt m (Lm b) (Um a)) : (Um a * Lm b) ^ m = (-1 : ℂ) ^ m • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hdet : (Um a * Lm b).det = 1 := by rw [Matrix.det_mul]; simp [Um, Lm]
  have s1 : ∀ r : ℕ, Um a * (Lm b * Um a) ^ r = (Um a * Lm b) ^ r * Um a := fun r =>
    (SemiconjBy.pow_right (show SemiconjBy (Um a) (Lm b * Um a) (Um a * Lm b) from (mul_assoc _ _ _).symm) r)
  have s2 : ∀ r : ℕ, Lm b * (Um a * Lm b) ^ r = (Lm b * Um a) ^ r * Lm b := fun r =>
    (SemiconjBy.pow_right (show SemiconjBy (Lm b) (Um a * Lm b) (Lm b * Um a) from (mul_assoc _ _ _).symm) r)
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · rw [alt_even, alt_even] at h
    have h1 := s1 r
    have h2 := s2 r
    rw [h] at h1 h2
    have h3 := scal_of_comm ha hb h1 h2
    have h4 := congrArg Matrix.det h3
    rw [Matrix.det_pow, hdet, one_pow, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h4
    rw [mul_comm 2 r, pow_mul, h3, smul_pow, one_pow, ← h4, mul_comm r 2, pow_mul]; norm_num
  · rw [alt_odd, alt_odd] at h
    set D := (Um a * Lm b) ^ r * Um a with hD
    have h1 : D * Um a = Lm b * D := by
      rw [hD, ← mul_assoc, s2, h]
    have h2 : Um a * D = D * Lm b := by
      rw [← h, ← mul_assoc, s1, ← hD, h]
    have h3 : D * D = (Um a * Lm b) ^ (2 * r + 1) := by
      nth_rewrite 2 [← h]
      rw [← s2, hD, mul_assoc, ← mul_assoc (Um a), ← pow_succ', ← pow_add]
      congr 1; omega
    have hd : D.det = 1 := by
      rw [hD, Matrix.det_mul, Matrix.det_pow, hdet, one_pow, one_mul]; simp [Um]
    have e1 := congrFun (congrFun h1 0) 1
    have e2 := congrFun (congrFun h2 0) 1
    simp [Um, Lm, Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    have h00 : D 0 0 = 0 := e1.resolve_right ha
    have h11 : D 1 1 = 0 := e2.resolve_left ha
    rw [Matrix.det_fin_two, h00, h11] at hd
    rw [← h3, pow_succ, pow_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11] <;> linear_combination -hd

/-- **two transvections with the braid relation of length `m`: `-ab = 4 cos²(π t/m)`** -/
theorem cos_of_braid {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {m : ℕ} (hm : 2 ≤ m) (h : alt m (Um a) (Lm b) = alt m (Lm b) (Um a)) :
    ∃ t : ℕ, 1 ≤ t ∧ 2 * t < m ∧ -(a * b) = ((4 * Real.cos (Real.pi * t / m) ^ 2 : ℝ) : ℂ) := by
  have hp := pow_scal ha hb h
  set C := Um a * Lm b with hC
  have c00 : C 0 0 = 1 + a * b := by simp [hC, Um, Lm, Matrix.mul_apply, Fin.sum_univ_two]
  have c01 : C 0 1 = a := by simp [hC, Um, Lm, Matrix.mul_apply, Fin.sum_univ_two]
  have c10 : C 1 0 = b := by simp [hC, Um, Lm, Matrix.mul_apply, Fin.sum_univ_two]
  have c11 : C 1 1 = 1 := by simp [hC, Um, Lm, Matrix.mul_apply, Fin.sum_univ_two]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  obtain ⟨l, hl⟩ : ∃ l : ℂ, l * l - (2 + a * b) * l + 1 = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 (-(2 + a * b)) (1 : ℂ)) (n := 2) (by norm_num)
    obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (a := (1 : ℂ)) (b := -(2 + a * b)) (c := 1) one_ne_zero ⟨s, by rw [← hs, sq]⟩
    exact ⟨x, by linear_combination hx⟩
  have hl0 : l ≠ 0 := fun h0 => by rw [h0] at hl; simp at hl
  have hlm : l ^ m = (-1) ^ m := by
    have hd : (C - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [Matrix.det_fin_two]; simp [c00, c01, c10, c11]; linear_combination hl
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have h1 : C *ᵥ v = l • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv; exact sub_eq_zero.1 hv
    have h2 : ∀ n : ℕ, (C ^ n) *ᵥ v = l ^ n • v := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul, pow_succ]
    have h3 := h2 m
    rw [hp, Matrix.smul_mulVec, Matrix.one_mulVec] at h3
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    have h4 := congrFun h3 i
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    exact (mul_right_cancel₀ hi h4).symm
  have hl1 : l ≠ -1 := fun h0 => by
    rw [h0] at hl
    have hab : a * b = -4 := by linear_combination hl
    have hsq : (C + 1) * (C + 1) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c00, c01, c10, c11] <;> (try linear_combination (1 + a * b) * hab) <;> (try linear_combination a * hab) <;> (try linear_combination b * hab) <;> linear_combination hab
    have hN : ∀ n : ℕ, C ^ n = (-1 : ℂ) ^ n • (1 - (n : ℂ) • (C + 1)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 : C = (C + 1) - 1 := by abel
        have h2 : (C + 1) * C = -(C + 1) := by
          have : (C + 1) * C = (C + 1) * (C + 1) - (C + 1) := by rw [mul_add, mul_one]; abel
          rw [this, hsq, zero_sub]
        rw [pow_succ, ih, Matrix.smul_mul, sub_mul, one_mul, Matrix.smul_mul, h2, pow_succ]
        push_cast
        module
    have h1 := hN m
    rw [hp] at h1
    have h2 := congrFun (congrFun h1 1) 1
    simp [c11] at h2
    omega
  haveI : NeZero m := ⟨by omega⟩
  have hpr := Complex.isPrimitiveRoot_exp m (by omega)
  have hln : (-l) ^ m = 1 := by rw [neg_pow, hlm, ← mul_pow]; norm_num
  obtain ⟨t, htm, ht⟩ := hpr.eq_pow_of_pow_eq_one hln
  have hexp : -l = Complex.exp (((2 * Real.pi * t / m : ℝ) : ℂ) * Complex.I) := by
    rw [← ht, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have hcos : -(a * b) = ((4 * Real.cos (Real.pi * t / m) ^ 2 : ℝ) : ℂ) := by
    have h1 : l + l⁻¹ = 2 + a * b := by field_simp; linear_combination hl
    have h2 : -(l + l⁻¹) = 2 * Complex.cos ((2 * Real.pi * t / m : ℝ) : ℂ) := by
      rw [Complex.two_cos, neg_mul, Complex.exp_neg, ← hexp, inv_neg]; ring
    have h3 : Real.cos (2 * Real.pi * t / m) = 2 * Real.cos (Real.pi * t / m) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    rw [← Complex.ofReal_cos, h3, h1] at h2
    push_cast at h2 ⊢
    linear_combination h2
  have ht0 : t ≠ 0 := fun h => hl1 (by rw [h, pow_zero] at ht; rw [ht, neg_neg])
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h2t : 2 * t ≠ m := fun h => by
    have h1 : Real.pi * t / m = Real.pi / 2 := by rw [← h]; push_cast; have : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
                                                  field_simp
    rw [h1, Real.cos_pi_div_two] at hcos
    simp at hcos
    exact hcos.elim ha hb
  rcases lt_or_gt_of_ne h2t with h | h
  · exact ⟨t, by omega, h, hcos⟩
  · refine ⟨m - t, by omega, by omega, ?_⟩
    rw [hcos, Nat.cast_sub htm.le]
    have : Real.pi * ((m : ℝ) - t) / m = Real.pi - Real.pi * t / m := by field_simp
    rw [this, Real.cos_pi_sub, neg_sq]

section Tr

variable {B : Type} [Fintype B] [DecidableEq B]

/-- `T_j c = c + (∑ φ_jk c_k) e_j` -/
def Tr (φ : B → B → ℂ) (j : B) : Module.End ℂ (B → ℂ) where
  toFun c := c + (∑ k, φ j k * c k) • Pi.single j 1
  map_add' c d := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_smul]; abel
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, Finset.mul_sum]
    congr 2; exact Finset.sum_congr rfl fun k _ => by ring

theorem Tr_apply (φ : B → B → ℂ) (j : B) (c : B → ℂ) : Tr φ j c = c + (∑ k, φ j k * c k) • Pi.single j 1 := rfl

theorem Tr_ne (φ : B → B → ℂ) {j i : B} (h : i ≠ j) (c : B → ℂ) : Tr φ j c i = c i := by simp [Tr_apply, h]

theorem Tr_self (φ : B → B → ℂ) (j : B) (c : B → ℂ) : Tr φ j c j = c j + ∑ k, φ j k * c k := by simp [Tr_apply]

variable {φ : B → B → ℂ} (h0 : ∀ j, φ j j = 0)

/-- commuting transvections -/
theorem comm_zero {j k : B} (hjk : j ≠ k) (hk : ∃ i, φ k i ≠ 0) (h : Tr φ j * Tr φ k = Tr φ k * Tr φ j) : φ j k = 0 := by
  obtain ⟨i, hi⟩ := hk
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single i 1)) j
  have h2 : (∑ l, φ k l * (Pi.single i 1 : B → ℂ) l) = φ k i := by simp [Pi.single_apply]
  rw [Module.End.mul_apply, Module.End.mul_apply, Tr_self, Tr_ne φ hjk, Tr_ne φ hjk, Tr_self, Tr_apply φ k, h2] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib] at h1
  have h3 : (∑ l, φ j l * (φ k i * (Pi.single k 1 : B → ℂ) l)) = φ j k * φ k i := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [h3] at h1
  have h4 : φ j k * φ k i = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h4).resolve_right hi

/-- the vector with the coordinates `v 0` at `j` and `v 1` at `k` -/
def em (j k : B) (v : Fin 2 → ℂ) : B → ℂ := v 0 • Pi.single j 1 + v 1 • Pi.single k 1

theorem sum_em (φ : B → B → ℂ) (i j k : B) (v : Fin 2 → ℂ) : ∑ l, φ i l * em j k v l = φ i j * v 0 + φ i k * v 1 := by
  simp only [em, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ j) h)]; simp
  · rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (fun h => absurd (Finset.mem_univ k) h)]; simp

include h0 in
theorem Tr_em_j (j k : B) (v : Fin 2 → ℂ) : Tr φ j (em j k v) = em j k (Um (φ j k) *ᵥ v) := by
  rw [Tr_apply, sum_em, h0]
  simp only [em, Um, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp; module

include h0 in
theorem Tr_em_k (j k : B) (v : Fin 2 → ℂ) : Tr φ k (em j k v) = em j k (Lm (φ k j) *ᵥ v) := by
  rw [Tr_apply, sum_em, h0]
  simp only [em, Lm, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp; module

include h0 in
theorem alt_em (j k : B) (n : ℕ) : ∀ v : Fin 2 → ℂ, alt n (Tr φ j) (Tr φ k) (em j k v) = em j k (alt n (Um (φ j k)) (Lm (φ k j)) *ᵥ v) ∧
    alt n (Tr φ k) (Tr φ j) (em j k v) = em j k (alt n (Lm (φ k j)) (Um (φ j k)) *ᵥ v) := by
  induction n with
  | zero => intro v; simp [alt]
  | succ n ih =>
    intro v
    constructor
    · show Tr φ k (alt n (Tr φ k) (Tr φ j) (em j k v)) = _
      rw [(ih v).2, Tr_em_k h0, Matrix.mulVec_mulVec]; rfl
    · show Tr φ j (alt n (Tr φ j) (Tr φ k) (em j k v)) = _
      rw [(ih v).1, Tr_em_j h0, Matrix.mulVec_mulVec]; rfl

theorem em_inj {j k : B} (hjk : j ≠ k) {v w : Fin 2 → ℂ} (h : em j k v = em j k w) : v = w := by
  have h1 := congrFun h j
  have h2 := congrFun h k
  simp [em, hjk, hjk.symm] at h1 h2
  funext i; fin_cases i
  · exact h1
  · exact h2

include h0 in
/-- the braid relation on the whole space gives the one of the two by two matrices -/
theorem braid_two {j k : B} (hjk : j ≠ k) {m : ℕ} (h : alt m (Tr φ j) (Tr φ k) = alt m (Tr φ k) (Tr φ j)) : alt m (Um (φ j k)) (Lm (φ k j)) = alt m (Lm (φ k j)) (Um (φ j k)) := by
  refine Matrix.mulVec_injective (funext fun v => em_inj hjk ?_)
  rw [← (alt_em h0 j k m v).1, ← (alt_em h0 j k m v).2, h]

end Tr

end CLHREAL.Alg

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLHREAL.Ray

/-- the closed half disc `{0 < |t| ≤ ρ, s Im t ≥ 0}` without the centre -/
def HD (s ρ : ℝ) : Set ℂ := {t | 0 < ‖t‖ ∧ ‖t‖ ≤ ρ ∧ 0 ≤ s * t.im}

theorem HD_ne {s ρ : ℝ} {t : ℂ} (h : t ∈ HD s ρ) : t ≠ 0 := norm_pos_iff.1 h.1

theorem HD_real {s ρ r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) : (r : ℂ) ∈ HD s ρ := by
  refine ⟨?_, ?_, by simp⟩ <;> rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0] <;> assumption

theorem HD_mul {s ρ r : ℝ} {e : ℂ} (he : ‖e‖ = 1) (hs : 0 ≤ s * e.im) (h0 : 0 < r) (h1 : r ≤ ρ) : (r : ℂ) * e ∈ HD s ρ := by
  have h2 : ‖(r : ℂ) * e‖ = r := by rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine ⟨by rw [h2]; exact h0, by rw [h2]; exact h1, ?_⟩
  rw [Complex.im_ofReal_mul]
  have : s * (r * e.im) = r * (s * e.im) := by ring
  rw [this]; exact mul_nonneg h0.le hs

/-- the data on a slice: `h` has the singular equation, the `u i` have regular ones, with linear bounds -/
structure Slice {ι : Type} [Fintype ι] (s ρ K : ℝ) (h A : ℂ → ℂ) (u Bf : ι → ℂ → ℂ) : Prop where
  dh : ∀ t ∈ HD s ρ, HasDerivAt h (h t / t + A t) t
  du : ∀ i, ∀ t ∈ HD s ρ, HasDerivAt (u i) (Bf i t) t
  bA : ∀ t ∈ HD s ρ, ‖A t‖ ≤ K * (‖h t‖ + ∑ i, ‖u i t‖)
  bB : ∀ i, ∀ t ∈ HD s ρ, ‖Bf i t‖ ≤ K * (‖h t‖ + ∑ i, ‖u i t‖)

section Sl

variable {ι : Type} [Fintype ι] {s ρ K : ℝ} {h A : ℂ → ℂ} {u Bf : ι → ℂ → ℂ}

theorem line_d (e : ℂ) (r : ℝ) : HasDerivAt (fun r : ℝ => (r : ℂ) * e) e r := by
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  simpa using h1.mul_const e

theorem Slice.ray_h (S : Slice s ρ K h A u Bf) {e : ℂ} (he : ‖e‖ = 1) (hs : 0 ≤ s * e.im) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) :
    HasDerivAt (fun r : ℝ => h ((r : ℂ) * e)) (r⁻¹ • h (r * e) + A (r * e) * e) r := by
  have h2 := (S.dh _ (HD_mul he hs h0 h1)).comp r (line_d e r)
  have he0 : e ≠ 0 := fun h => by rw [h, norm_zero] at he; exact zero_ne_one he
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine h2.congr_deriv ?_
  rw [Complex.real_smul]; push_cast; field_simp

theorem Slice.ray_u (S : Slice s ρ K h A u Bf) (i : ι) {e : ℂ} (he : ‖e‖ = 1) (hs : 0 ≤ s * e.im) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) :
    HasDerivAt (fun r : ℝ => u i ((r : ℂ) * e)) (Bf i (r * e) * e) r := (S.du i _ (HD_mul he hs h0 h1)).comp r (line_d e r)

theorem sq_le (a : ℝ) (b : ι → ℝ) : (a + ∑ i, b i) ^ 2 ≤ (Fintype.card ι + 1) * (a ^ 2 + ∑ i, b i ^ 2) := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option ι))) (f := fun o => o.elim a b)
  simpa [Fintype.sum_option, Finset.card_univ, Fintype.card_option] using h1

/-- the size on a ray does not grow faster than an exponential, towards the centre -/
theorem Slice.ray (S : Slice s ρ K h A u Bf) (hK : 0 ≤ K) {e : ℂ} (he : ‖e‖ = 1) (hs : 0 ≤ s * e.im) {r₀ : ℝ} (h0 : 0 < r₀) (h1 : r₀ ≤ ρ) :
    ‖h (r₀ * e)‖ ^ 2 + ∑ i, ‖u i (r₀ * e)‖ ^ 2 ≤ Real.exp (2 * K * (Fintype.card ι + 1) * ρ) * (‖h (ρ * e)‖ ^ 2 + ∑ i, ‖u i (ρ * e)‖ ^ 2) := by
  set C := 2 * K * (Fintype.card ι + 1) with hC
  have hC0 : 0 ≤ C := by positivity
  let N : ℝ → ℝ := fun r => ‖h (r * e)‖ ^ 2 + ∑ i, ‖u i (r * e)‖ ^ 2
  let N' : ℝ → ℝ := fun r => 2 * ⟪h (r * e), r⁻¹ • h (r * e) + A (r * e) * e⟫ + ∑ i, 2 * ⟪u i (r * e), Bf i (r * e) * e⟫
  have hN : ∀ r, 0 < r → r ≤ ρ → HasDerivAt N (N' r) r := fun r hr0 hr1 =>
    (S.ray_h he hs hr0 hr1).norm_sq.add (HasDerivAt.fun_sum fun i _ => (S.ray_u i he hs hr0 hr1).norm_sq)
  have hpos : ∀ r, 0 < r → r ≤ ρ → 0 ≤ C * N r + N' r := fun r hr0 hr1 => by
    have ht := HD_mul he hs hr0 hr1
    set t := (r : ℂ) * e
    have e1 : ⟪h t, r⁻¹ • h t + A t * e⟫ ≥ -(‖h t‖ * ‖A t‖) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (h t) (A t * e))
      rw [norm_mul, he, mul_one] at h2
      have h3 : 0 ≤ r⁻¹ * ‖h t‖ ^ 2 := by positivity
      linarith
    have e2 : ∀ i, ⟪u i t, Bf i t * e⟫ ≥ -(‖u i t‖ * ‖Bf i t‖) := fun i => by
      have h2 := neg_le_of_abs_le (abs_real_inner_le_norm (u i t) (Bf i t * e))
      rwa [norm_mul, he, mul_one] at h2
    set X := ‖h t‖ + ∑ i, ‖u i t‖ with hX
    have hX0 : 0 ≤ X := by positivity
    have e3 : ‖h t‖ * ‖A t‖ + ∑ i, ‖u i t‖ * ‖Bf i t‖ ≤ K * X ^ 2 := by
      calc _ ≤ ‖h t‖ * (K * X) + ∑ i, ‖u i t‖ * (K * X) :=
            add_le_add (mul_le_mul_of_nonneg_left (S.bA t ht) (norm_nonneg _)) (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (S.bB i t ht) (norm_nonneg _))
        _ = K * X ^ 2 := by rw [← Finset.sum_mul, ← add_mul, ← hX]; ring
    have e4 : X ^ 2 ≤ (Fintype.card ι + 1) * N r := sq_le _ _
    have e5 : ∑ i, 2 * ⟪u i t, Bf i t * e⟫ ≥ -(2 * ∑ i, ‖u i t‖ * ‖Bf i t‖) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => by have := e2 i; linarith
    have e6 : K * X ^ 2 ≤ K * ((Fintype.card ι + 1) * N r) := mul_le_mul_of_nonneg_left e4 hK
    have e7 : N' r = 2 * ⟪h t, r⁻¹ • h t + A t * e⟫ + ∑ i, 2 * ⟪u i t, Bf i t * e⟫ := rfl
    rw [e7, hC]
    nlinarith
  have hG : ∀ r, 0 < r → r ≤ ρ → HasDerivAt (fun r => Real.exp (C * r) * N r) (Real.exp (C * r) * (C * N r + N' r)) r := fun r hr0 hr1 => by
    have h2 : HasDerivAt (fun r => Real.exp (C * r)) (Real.exp (C * r) * C) r := by
      simpa using ((hasDerivAt_id r).const_mul C).exp
    refine (h2.mul (hN r hr0 hr1)).congr_deriv ?_
    ring
  have hm : MonotoneOn (fun r => Real.exp (C * r) * N r) (Set.Icc r₀ ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun r hr => (hG r (h0.trans_le hr.1) hr.2).continuousAt.continuousWithinAt) (fun r hr => ?_) (fun r hr => ?_)
    · rw [interior_Icc] at hr
      exact (hG r (h0.trans hr.1) hr.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      rw [(hG r (h0.trans hr.1) hr.2.le).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hpos r (h0.trans hr.1) hr.2.le)
  have h2 := hm ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
  have h3 : N r₀ ≤ Real.exp (C * r₀) * N r₀ := le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by positivity))
  exact h3.trans h2

/-- `h` and all `u i` are bounded on the half disc -/
theorem Slice.bdd (S : Slice s ρ K h A u Bf) (hK : 0 ≤ K) (hρ : 0 < ρ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ HD s ρ, ‖h t‖ ≤ C ∧ ∀ i, ‖u i t‖ ≤ C := by
  let N : ℂ → ℝ := fun t => ‖h t‖ ^ 2 + ∑ i, ‖u i t‖ ^ 2
  have hc : IsCompact {t : ℂ | ‖t‖ = ρ ∧ 0 ≤ s * t.im} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im))
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ρ)).subset fun t ht => by rw [mem_closedBall_zero_iff]; exact ht.1.le
  have hN : ContinuousOn N {t : ℂ | ‖t‖ = ρ ∧ 0 ≤ s * t.im} := fun t ht => by
    have h1 : t ∈ HD s ρ := ⟨by rw [ht.1]; exact hρ, ht.1.le, ht.2⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine ((S.dh t h1).continuousAt.norm.pow 2).add ?_
    exact tendsto_finsetSum _ fun i _ => (S.du i t h1).continuousAt.norm.pow 2
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hN
  set D := Real.exp (2 * K * (Fintype.card ι + 1) * ρ) * C with hD
  have h1 : ∀ t ∈ HD s ρ, N t ≤ D := fun t ht => by
    have ht0 : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
    set e : ℂ := t / ‖t‖
    have he : ‖e‖ = 1 := by rw [norm_div, Complex.norm_real, norm_norm, div_self ht.1.ne']
    have hte : (‖t‖ : ℂ) * e = t := mul_div_cancel₀ _ ht0
    have hes : 0 ≤ s * e.im := by
      have h2 : s * t.im = ‖t‖ * (s * e.im) := by rw [← hte, Complex.im_ofReal_mul]; simp [he]; ring
      have h3 := ht.2.2
      rw [h2] at h3
      exact nonneg_of_mul_nonneg_right h3 ht.1
    have h4 := S.ray hK he hes ht.1 ht.2.1
    rw [hte] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have h5 : ‖(ρ : ℂ) * e‖ = ρ := by rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact (Real.le_norm_self _).trans (hC _ ⟨h5, (HD_mul he hes hρ le_rfl).2.2⟩)
  refine ⟨Real.sqrt D, Real.sqrt_nonneg _, fun t ht => ⟨?_, fun i => ?_⟩⟩
  · refine Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right ?_).trans (h1 t ht))
    exact Finset.sum_nonneg fun i _ => by positivity
  · refine Real.le_sqrt_of_sq_le (le_trans ?_ (h1 t ht))
    refine (Finset.single_le_sum (f := fun i => ‖u i t‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)).trans ?_
    exact le_add_of_nonneg_left (by positivity)

/-- `h(t) = O(√|t|)` -/
theorem Slice.h_sqrt (S : Slice s ρ K h A u Bf) (hK : 0 ≤ K) (hρ : 0 < ρ) : ∃ C, 0 ≤ C ∧ ∀ t ∈ HD s ρ, ‖h t‖ ≤ C * Real.sqrt ‖t‖ := by
  obtain ⟨C, hC0, hC⟩ := S.bdd hK hρ
  set c := K * (C + Fintype.card ι * C) with hc
  have hc0 : 0 ≤ c := by positivity
  have hA : ∀ t ∈ HD s ρ, ‖A t‖ ≤ c := fun t ht => (S.bA t ht).trans (mul_le_mul_of_nonneg_left (add_le_add (hC t ht).1 (by
    refine (Finset.sum_le_sum fun i _ => (hC t ht).2 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])) hK)
  refine ⟨Real.sqrt (C ^ 2 / ρ + c ^ 2 * ρ), Real.sqrt_nonneg _, fun t ht => ?_⟩
  have ht0 : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  set e : ℂ := t / ‖t‖
  have he : ‖e‖ = 1 := by rw [norm_div, Complex.norm_real, norm_norm, div_self ht.1.ne']
  have hte : (‖t‖ : ℂ) * e = t := mul_div_cancel₀ _ ht0
  have hes : 0 ≤ s * e.im := by
    have h2 : s * t.im = ‖t‖ * (s * e.im) := by rw [← hte, Complex.im_ofReal_mul]; simp [he]; ring
    have h3 := ht.2.2
    rw [h2] at h3
    exact nonneg_of_mul_nonneg_right h3 ht.1
  have hG : ∀ r, 0 < r → r ≤ ρ → HasDerivAt (fun r : ℝ => ‖h (r * e)‖ ^ 2 / r + c ^ 2 * r)
      ((2 * ⟪h (r * e), r⁻¹ • h (r * e) + A (r * e) * e⟫ * r - ‖h (r * e)‖ ^ 2 * 1) / r ^ 2 + c ^ 2 * 1) r := fun r hr0 hr1 =>
    ((S.ray_h he hes hr0 hr1).norm_sq.div (hasDerivAt_id r) hr0.ne').add ((hasDerivAt_id r).const_mul (c ^ 2))
  have hm : MonotoneOn (fun r : ℝ => ‖h (r * e)‖ ^ 2 / r + c ^ 2 * r) (Set.Icc ‖t‖ ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun r hr => (hG r (ht.1.trans_le hr.1) hr.2).continuousAt.continuousWithinAt) (fun r hr => ?_) (fun r hr => ?_)
    · rw [interior_Icc] at hr
      exact (hG r (ht.1.trans hr.1) hr.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr
      have hr0 := ht.1.trans hr.1
      rw [(hG r hr0 hr.2.le).deriv]
      have hA1 := hA _ (HD_mul he hes hr0 hr.2.le)
      set H := h (r * e)
      set A1 := A (r * e)
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have h2 := neg_le_of_abs_le (abs_real_inner_le_norm H (A1 * e))
      rw [norm_mul, he, mul_one] at h2
      have h3 : (2 * (r⁻¹ * ‖H‖ ^ 2 + ⟪H, A1 * e⟫) * r - ‖H‖ ^ 2 * 1) = ‖H‖ ^ 2 + 2 * r * ⟪H, A1 * e⟫ := by field_simp; ring
      rw [h3, mul_one]
      have h4 : -(c ^ 2 * r ^ 2) ≤ ‖H‖ ^ 2 + 2 * r * ⟪H, A1 * e⟫ := by
        have h5 : ‖H‖ * ‖A1‖ ≤ ‖H‖ * c := mul_le_mul_of_nonneg_left hA1 (norm_nonneg _)
        have h6 : r * (-(‖H‖ * c)) ≤ r * ⟪H, A1 * e⟫ := mul_le_mul_of_nonneg_left (by linarith) hr0.le
        nlinarith [sq_nonneg (‖H‖ - r * c)]
      have h7 : -(c ^ 2) ≤ (‖H‖ ^ 2 + 2 * r * ⟪H, A1 * e⟫) / r ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
  have h2 := hm ⟨le_rfl, ht.2.1⟩ ⟨ht.2.1, le_rfl⟩ ht.2.1
  simp only at h2
  rw [hte] at h2
  have h3 : ‖h (ρ * e)‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC _ (HD_mul he hes hρ le_rfl)).1 2
  have h4 : ‖h t‖ ^ 2 / ‖t‖ ≤ C ^ 2 / ρ + c ^ 2 * ρ := by
    have h5 : ‖h (ρ * e)‖ ^ 2 / ρ ≤ C ^ 2 / ρ := div_le_div_of_nonneg_right h3 hρ.le
    have h6 : 0 ≤ c ^ 2 * ‖t‖ := by positivity
    linarith
  rw [div_le_iff₀ ht.1] at h4
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le h4

/-- the point of the half circle with the radius `r` and the angle `s θ` -/
noncomputable def arc (s r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I)

theorem arc_norm (s θ : ℝ) {r : ℝ} (h0 : 0 < r) : ‖arc s r θ‖ = r := by
  rw [arc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]

theorem arc_mem (hs : s = 1 ∨ s = -1) {r θ : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) (h2 : θ ∈ Set.Icc 0 Real.pi) : arc s r θ ∈ HD s ρ := by
  refine HD_mul (Complex.norm_exp_ofReal_mul_I _) ?_ h0 h1
  rw [Complex.exp_ofReal_mul_I_im]
  have h3 := Real.sin_nonneg_of_mem_Icc h2
  rcases hs with rfl | rfl
  · simpa using h3
  · simpa using h3

theorem arc_zero (s r : ℝ) : arc s r 0 = r := by simp [arc]

theorem arc_pi (hs : s = 1 ∨ s = -1) (r : ℝ) : arc s r Real.pi = -(r : ℂ) := by
  rcases hs with rfl | rfl
  · simp [arc, Complex.exp_pi_mul_I]
  · have : (((-1 * Real.pi : ℝ)) : ℂ) * Complex.I = -(Real.pi * Complex.I) := by push_cast; ring
    rw [arc, this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

theorem arc_d (s r θ : ℝ) : HasDerivAt (arc s r) (arc s r θ * (s * Complex.I)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => ((s * θ : ℝ) : ℂ) * Complex.I) (s * Complex.I) θ := by
    have h2 : HasDerivAt (fun θ : ℝ => ((s * θ : ℝ) : ℂ)) ((s * 1 : ℝ) : ℂ) θ := ((hasDerivAt_id θ).const_mul s).ofReal_comp
    simpa using h2.mul_const Complex.I
  refine (h1.cexp.const_mul (r : ℂ)).congr_deriv ?_
  rw [arc]; ring

theorem s_norm (hs : s = 1 ∨ s = -1) : ‖(s : ℂ) * Complex.I‖ = 1 := by
  rcases hs with rfl | rfl <;> simp

/-- a function with a bounded derivative changes little on a half circle -/
theorem arc_diff (hs : s = 1 ∨ s = -1) {f f' : ℂ → ℂ} {c r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) (hd : ∀ t ∈ HD s ρ, HasDerivAt f (f' t) t) (hb : ∀ t ∈ HD s ρ, ‖f' t‖ ≤ c)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) : ‖f (arc s r θ) - f r‖ ≤ c * r * Real.pi := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hb _ (HD_real h0 h1))
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivWithinAt (fun θ => f (arc s r θ)) (f' (arc s r x) * (arc s r x * (s * Complex.I))) (Set.Icc 0 Real.pi) x := fun x hx =>
    ((hd _ (arc_mem hs h0 h1 hx)).comp x (arc_d s r x)).hasDerivWithinAt
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (C := c * r) h2 (fun x hx => by
    have hx' := Set.Ico_subset_Icc_self hx
    rw [norm_mul, norm_mul, arc_norm s x h0, s_norm hs, mul_one]
    exact mul_le_mul_of_nonneg_right (hb _ (arc_mem hs h0 h1 hx')) h0.le) θ hθ
  rw [arc_zero, sub_zero] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left hθ.2 (by positivity))

/-- `φ` is bounded on the half disc, and `φ(t)` is near `φ(|t|)`: the difference is `O(√|t|)` -/
def SC (s ρ : ℝ) (φ : ℂ → ℂ) : Prop := ∃ C, 0 ≤ C ∧ ∀ t ∈ HD s ρ, ‖φ t‖ ≤ C ∧ ‖φ t - φ (‖t‖ : ℂ)‖ ≤ C * Real.sqrt ‖t‖

theorem HD_norm {t : ℂ} (h : t ∈ HD s ρ) : (‖t‖ : ℂ) ∈ HD s ρ := HD_real h.1 h.2.1

theorem SC.add {φ ψ : ℂ → ℂ} (h1 : SC s ρ φ) (h2 : SC s ρ ψ) : SC s ρ fun t => φ t + ψ t := by
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  refine ⟨C + D, add_nonneg hC hD, fun t ht => ⟨(norm_add_le _ _).trans (add_le_add (h1 t ht).1 (h2 t ht).1), ?_⟩⟩
  have : φ t + ψ t - (φ (‖t‖ : ℂ) + ψ (‖t‖ : ℂ)) = (φ t - φ (‖t‖ : ℂ)) + (ψ t - ψ (‖t‖ : ℂ)) := by ring
  rw [this, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h1 t ht).2 (h2 t ht).2)

theorem SC.mul {φ ψ : ℂ → ℂ} (h1 : SC s ρ φ) (h2 : SC s ρ ψ) : SC s ρ fun t => φ t * ψ t := by
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨D, hD, h2⟩ := h2
  refine ⟨2 * (C * D), by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · rw [norm_mul]
    have := mul_le_mul (h1 t ht).1 (h2 t ht).1 (norm_nonneg _) hC
    nlinarith [mul_nonneg hC hD]
  · have : φ t * ψ t - φ (‖t‖ : ℂ) * ψ (‖t‖ : ℂ) = (φ t - φ (‖t‖ : ℂ)) * ψ t + φ (‖t‖ : ℂ) * (ψ t - ψ (‖t‖ : ℂ)) := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul (h1 t ht).2 (h2 t ht).1 (norm_nonneg _) (by positivity)
    have e2 := mul_le_mul (h1 _ (HD_norm ht)).1 (h2 t ht).2 (norm_nonneg _) hC
    calc _ ≤ C * Real.sqrt ‖t‖ * D + C * (D * Real.sqrt ‖t‖) := add_le_add e1 e2
      _ = _ := by ring

theorem SC.const (c : ℂ) : SC s ρ fun _ => c := ⟨‖c‖, norm_nonneg _, fun t _ => ⟨le_rfl, by rw [sub_self, norm_zero]; positivity⟩⟩

theorem SC.sum {κ : Type} (J : Finset κ) {φ : κ → ℂ → ℂ} (h : ∀ k ∈ J, SC s ρ (φ k)) : SC s ρ fun t => ∑ k ∈ J, φ k t := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using SC.const (s := s) (ρ := ρ) 0
  | insert a J ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a J)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- a point of the half disc is on a half circle -/
theorem ex_arc (hs : s = 1 ∨ s = -1) {t : ℂ} (ht : t ∈ HD s ρ) : ∃ θ ∈ Set.Icc 0 Real.pi, arc s ‖t‖ θ = t := by
  have h1 := Complex.norm_mul_exp_arg_mul_I t
  rcases hs with rfl | rfl
  · refine ⟨t.arg, ⟨Complex.arg_nonneg_iff.2 (by simpa using ht.2.2), Complex.arg_le_pi t⟩, ?_⟩
    rw [arc, one_mul]; exact h1
  · by_cases h2 : t.im = 0
    · by_cases h3 : 0 ≤ t.re
      · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
        rw [arc_zero]
        have : t = (t.re : ℂ) := Complex.ext rfl (by simpa using h2)
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]
      · refine ⟨Real.pi, ⟨Real.pi_pos.le, le_rfl⟩, ?_⟩
        rw [arc_pi (Or.inr rfl)]
        have : t = (t.re : ℂ) := Complex.ext rfl (by simpa using h2)
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (not_le.1 h3)]; push_cast; ring
    · have h3 : t.im < 0 := lt_of_le_of_ne (by have := ht.2.2; linarith) h2
      refine ⟨-t.arg, ⟨by have := Complex.arg_neg_iff.2 h3; linarith, by have := Complex.neg_pi_lt_arg t; linarith⟩, ?_⟩
      rw [arc, neg_one_mul, neg_neg]; exact h1

theorem SC.of_deriv (hs : s = 1 ∨ s = -1) {f f' : ℂ → ℂ} {c c' : ℝ} (hc' : 0 ≤ c') (hρ1 : ρ ≤ 1) (hd : ∀ t ∈ HD s ρ, HasDerivAt f (f' t) t) (hb : ∀ t ∈ HD s ρ, ‖f' t‖ ≤ c) (hf : ∀ t ∈ HD s ρ, ‖f t‖ ≤ c') :
    SC s ρ f := by
  refine ⟨c' + |c| * Real.pi, by positivity, fun t ht => ⟨(hf t ht).trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  obtain ⟨θ, hθ, he⟩ := ex_arc hs ht
  have h1 := arc_diff hs ht.1 ht.2.1 hd hb hθ
  rw [he] at h1
  have h2 : ‖t‖ ≤ Real.sqrt ‖t‖ := Real.le_sqrt_of_sq_le (by nlinarith [ht.1, ht.2.1])
  calc _ ≤ c * ‖t‖ * Real.pi := h1
    _ ≤ |c| * ‖t‖ * Real.pi := by gcongr; exact le_abs_self c
    _ ≤ |c| * Real.sqrt ‖t‖ * Real.pi := by gcongr
    _ ≤ _ := by nlinarith [Real.sqrt_nonneg ‖t‖]

theorem SC.of_sqrt {f : ℂ → ℂ} {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hf : ∀ t ∈ HD s ρ, ‖f t‖ ≤ C') (h : ∀ t ∈ HD s ρ, ‖f t‖ ≤ C * Real.sqrt ‖t‖) : SC s ρ f := by
  refine ⟨C' + 2 * C, by positivity, fun t ht => ⟨(hf t ht).trans (le_add_of_nonneg_right (by positivity)), ?_⟩⟩
  have h1 := h _ (HD_norm ht)
  rw [Complex.norm_real, norm_norm] at h1
  refine (norm_sub_le _ _).trans ((add_le_add (h t ht) h1).trans ?_)
  nlinarith [Real.sqrt_nonneg ‖t‖]

/-- **the jump formula on a half circle**: `h(-r)/(-r) - h(r)/r = i s π A(r) + O(√r)` -/
theorem Slice.jump (S : Slice s ρ K h A u Bf) (hs : s = 1 ∨ s = -1) (hA : SC s ρ A) : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ ρ →
    ‖h (-(r : ℂ)) / (-(r : ℂ)) - h r / r - s * Complex.I * Real.pi * A r‖ ≤ C * Real.sqrt r := by
  obtain ⟨C, hC0, hC⟩ := hA
  refine ⟨C * Real.pi, by positivity, fun r h0 h1 => ?_⟩
  let k : ℝ → ℂ := fun θ => h (arc s r θ) / arc s r θ - θ * (s * Complex.I * A r)
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivWithinAt k (s * Complex.I * (A (arc s r x) - A r)) (Set.Icc 0 Real.pi) x := fun x hx => by
    have ht := arc_mem (ρ := ρ) hs h0 h1 hx
    have ht0 := HD_ne ht
    have e1 : HasDerivAt (fun t => h t / t) (((h (arc s r x) / arc s r x + A (arc s r x)) * arc s r x - h (arc s r x) * 1) / arc s r x ^ 2) (arc s r x) := (S.dh _ ht).div (hasDerivAt_id _) ht0
    have e2 := e1.comp x (arc_d s r x)
    have e3 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (s * Complex.I * A r)) (s * Complex.I * A r) x := by
      have h3 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      simpa using h3.mul_const (s * Complex.I * A r)
    refine (e2.sub e3).hasDerivWithinAt.congr_deriv ?_
    field_simp; ring
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (C := C * Real.sqrt r) h2 (fun x hx => by
    have ht := arc_mem (ρ := ρ) hs h0 h1 (Set.Ico_subset_Icc_self hx)
    have h4 := (hC _ ht).2
    rw [arc_norm s x h0] at h4
    rwa [norm_mul, s_norm hs, one_mul]) Real.pi ⟨Real.pi_pos.le, le_rfl⟩
  have e4 : k Real.pi - k 0 = h (-(r : ℂ)) / (-(r : ℂ)) - h r / r - s * Complex.I * Real.pi * A r := by
    simp only [k]; rw [arc_pi hs, arc_zero]; push_cast; ring
  rw [e4, sub_zero] at h3
  calc _ ≤ C * Real.sqrt r * Real.pi := h3
    _ = _ := by ring

end Sl

end CLHREAL.Ray

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLHREAL.Sig

open OBEDGE.Abs

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι]

variable {a o : J → E} {b : ι → E} {T μ κ : ℝ} {p : E → ℝ} {w : E → E}

/-- the gradient on the open chamber tends to the gradient of the restriction to an open facet -/
theorem facet_lim (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) {j : J} {a' : {k // k ≠ j} → Kf (a j)} (ha' : a' = fun k : {k // k ≠ j} => pj (a j) (a k)) {b' : ι → Kf (a j)} {w' : Kf (a j) → Kf (a j)}
    (H' : Flat a' b' μ κ (fun y => p (y : E)) w') {y : Kf (a j)} (hy : (y : E) ∈ Fa a j) : Tendsto w (𝓝[Ch a] (y : E)) (𝓝 (w' y : E)) := by
  subst ha'
  have hcl : ∀ {x}, x ∈ Cl a → x ∈ closure (Ch a) := fun {x} hx => by rw [F.closure_Ch]; exact hx
  obtain ⟨Z, hZ⟩ := H.lim F hμ hy
  have h1 : HasFDerivWithinAt p (innerSL ℝ (Z : E)) (closure (Ch a)) y := by
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv (fun x hx => (H.grad x hx).differentiableAt.differentiableWithinAt) convex_Ch isOpen_Ch
      (fun x hx => (H.cont x (by rw [← F.closure_Ch]; exact hx)).mono Ch_sub) ?_
    refine (((innerSL ℝ).continuous.tendsto (Z : E)).comp hZ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (H.grad x hx).fderiv.symm
  have h2 : HasFDerivWithinAt (fun y : Kf (a j) => p (y : E)) ((innerSL ℝ (Z : E)).comp (Kf (a j)).subtypeL) (Subtype.val ⁻¹' closure (Ch a)) y :=
    h1.comp y (Kf (a j)).subtypeL.hasFDerivAt.hasFDerivWithinAt fun x hx => hx
  have h3 := h2.hasFDerivAt (Filter.mem_of_superset (isOpen_Ch.mem_nhds (facet_Ch.2 hy)) fun x hx => hcl (Fa_sub (facet_Ch.1 hx)))
  have h4 := h3.unique (H'.grad y (facet_Ch.2 hy))
  have h5 : Z = w' y := ext_inner_right ℝ fun ξ => by
    have := DFunLike.congr_fun h4 ξ
    exact this
  rw [← h5]; exact hZ

/-- the point `∑_{l ≠ k} o_l` of the open facet `k` -/
noncomputable def e0 (o : J → E) (k : J) : E := ctr o - o k

/-- the segment from this point into the chamber -/
noncomputable def xt (o : J → E) (k : J) (t : ℝ) : E := e0 o k + t • o k

theorem inner_e0 (F : Fr a o b T) (k l : J) : ⟪a l, e0 o k⟫ = if l = k then 0 else 1 := by
  rw [e0, inner_sub_right, F.inner_ctr]
  split_ifs with h
  · rw [h, F.one, sub_self]
  · rw [F.dual l k h, sub_zero]

theorem e0_mem (F : Fr a o b T) (k : J) : e0 o k ∈ Fa a k := ⟨by rw [inner_e0 F, ite_eq_left rfl], fun l hl => by rw [inner_e0 F, ite_eq_right hl]; exact one_pos⟩

theorem xt_mem (F : Fr a o b T) (k : J) {t : ℝ} (ht : 0 < t) : xt o k t ∈ Ch a := fun l => by
  rw [xt, inner_add_right, inner_smul_right, inner_e0 F]
  split_ifs with h
  · rw [h, F.one]; linarith
  · rw [F.dual l k h]; norm_num

theorem xt_d (k : J) (t : ℝ) : HasDerivAt (xt o k) (o k) t :=
  (((hasDerivAt_id t).smul_const (o k)).const_add (e0 o k)).congr_deriv (one_smul _ _)

theorem xt_lim (F : Fr a o b T) (k : J) : Tendsto (xt o k) (𝓝[>] 0) (𝓝[Ch a] (e0 o k)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with t ht using xt_mem F k ht⟩
  have h := (xt_d (o := o) k 0).continuousAt.tendsto
  rw [show xt o k 0 = e0 o k by simp [xt]] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **the gradient on the segment**: for small `t` the component of the gradient along `a_k` is positive, and it bounds the gradient -/
theorem dom (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) (hκ : 0 < κ) (k : J) (h0 : ∀ x ∈ Cl a, ⟪a k, x⟫ = 0 → p x = 0) (hp : ∀ x ∈ Ch a, 0 < p x) :
    ∃ t₁ C, 0 < t₁ ∧ 0 ≤ C ∧ ∀ t, 0 < t → t < t₁ → 0 < ⟪a k, w (xt o k t)⟫ ∧ ‖w (xt o k t)‖ ≤ C * ⟪a k, w (xt o k t)⟫ := by
  set u : ℝ → E := fun t => w (xt o k t) with hu
  have hak : 0 < ‖a k‖ := norm_pos_iff.2 (F.a_ne k)
  have u0 : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨w', H'⟩ := H.facet F hμ k
    let y : Kf (a k) := ⟨e0 o k, mem_Kf.2 (e0_mem F k).1⟩
    have h1 := facet_lim F H hμ rfl H' (y := y) (e0_mem F k)
    have h2 : w' y = 0 := by
      have h3 := H'.grad y (facet_Ch.2 (e0_mem F k))
      have h4 : (fun y : Kf (a k) => p (y : E)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isOpen_Ch.mem_nhds (facet_Ch.2 (e0_mem F k) : y ∈ Ch _)] with z hz
        exact h0 _ (Fa_sub (facet_Ch.1 hz)) (mem_Kf.1 z.2)
      have h5 := h3.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq h4)
      have h6 := DFunLike.congr_fun h5 (w' y)
      exact inner_self_eq_zero.1 h6
    rw [h2] at h1
    exact h1.comp (xt_lim F k)
  have hmono : ∀ σ t, 0 < σ → σ ≤ t → ‖u σ‖ ≤ ‖u t‖ := fun σ t h1 h2 => by
    have h3 := H.mono F hμ.le (xt_mem F k h1) (smul_mem_Cl (sub_nonneg.2 h2) (F.edge_mem k))
    have h4 : xt o k σ + (t - σ) • o k = xt o k t := by rw [xt, xt]; module
    rwa [h4] at h3
  set K := μ * ‖pj (a k)‖ * ‖o k‖ * cf o b k (e0 o k) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (F.cf_nonneg (Fa_sub (e0_mem F k)))
  have hB : ∀ t, 0 < t → HasDerivAt (fun t => pj (a k) (u t)) (pj (a k) (Om b μ (xt o k t) (u t) (o k))) t := fun t ht =>
    (pj (a k)).hasFDerivAt.comp_hasDerivAt t ((H.sys _ (xt_mem F k ht)).comp_hasDerivAt t (xt_d k t))
  have hBn : ∀ t, 0 < t → ‖pj (a k) (Om b μ (xt o k t) (u t) (o k))‖ ≤ K * ‖u t‖ := fun t ht => by
    refine (F.sum_bound hμ.le (xt_mem F k ht) (pj (a k)) fun i hi => F.sg_pj hi).trans ?_
    have h1 := F.cf_anti (e0_mem F k) (smul_mem_Cl ht.le (F.edge_mem k))
    have h2 : 0 ≤ μ * ‖u t‖ * ‖pj (a k)‖ * ‖o k‖ := by positivity
    calc _ ≤ μ * ‖u t‖ * ‖pj (a k)‖ * ‖o k‖ * cf o b k (e0 o k) := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := by rw [hK]; ring
  have hBb : ∀ t, 0 < t → ‖pj (a k) (u t)‖ ≤ K * t * ‖u t‖ := fun t ht => by
    have h1 : ∀ σ, 0 < σ → σ ≤ t → ‖pj (a k) (u t) - pj (a k) (u σ)‖ ≤ K * ‖u t‖ * (t - σ) := fun σ h1 h2 =>
      norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (hB x (h1.trans_le hx.1)).hasDerivWithinAt) (fun x hx => (hBn x (h1.trans_le hx.1)).trans
        (mul_le_mul_of_nonneg_left (hmono x t (h1.trans_le hx.1) hx.2.le) hK0)) t ⟨h2, le_rfl⟩
    have h2 : Tendsto (fun σ => ‖pj (a k) (u t) - pj (a k) (u σ)‖) (𝓝[>] 0) (𝓝 ‖pj (a k) (u t) - pj (a k) 0‖) :=
      (tendsto_const_nhds.sub (((pj (a k)).continuous.tendsto 0).comp u0)).norm
    have h3 : Tendsto (fun σ : ℝ => K * ‖u t‖ * (t - σ)) (𝓝[>] 0) (𝓝 (K * ‖u t‖ * (t - 0))) :=
      ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 := le_of_tendsto_of_tendsto h2 h3 (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds ht)] with σ h5 h6 using h1 σ h5 h6)
    rw [map_zero, sub_zero, sub_zero] at h4
    calc _ ≤ K * ‖u t‖ * t := h4
      _ = _ := by ring
  set A : ℝ → ℝ := fun t => ⟪a k, u t⟫ with hA
  have hdec : ∀ t, u t = ((pj (a k) (u t) : Kf (a k)) : E) + (‖a k‖ ^ 2)⁻¹ • A t • a k := fun t => by
    rw [pj_coe, real_inner_self_eq_norm_sq, smul_smul]; simp [hA]
  set t₁ := 1 / (2 * (K * (1 + ‖o k‖ * ‖a k‖)) + 1) with ht₁
  have hd0 : 0 < 2 * (K * (1 + ‖o k‖ * ‖a k‖)) + 1 := by positivity
  have t1pos : 0 < t₁ := by positivity
  have hKt : ∀ t, 0 < t → t < t₁ → K * t ≤ 1 / 2 ∧ 2 * (K * t) * ‖o k‖ * ‖a k‖ ≤ 1 := fun t h1 h2 => by
    rw [ht₁, lt_div_iff₀ hd0] at h2
    have h3 : 0 ≤ K * t := by positivity
    have h4 : 0 ≤ K * t * (‖o k‖ * ‖a k‖) := by positivity
    constructor <;> nlinarith
  have hub : ∀ t, 0 < t → t < t₁ → ‖u t‖ ≤ 2 / ‖a k‖ * |A t| := fun t h1 h2 => by
    have h3 : ‖u t‖ ≤ ‖pj (a k) (u t)‖ + |A t| / ‖a k‖ := by
      conv_lhs => rw [hdec t]
      refine (norm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
      rw [norm_smul, norm_smul, norm_inv, norm_pow, norm_norm, Real.norm_eq_abs]; field_simp
    have h4 := hBb t h1
    have h5 := (hKt t h1 h2).1
    have h6 : K * t * ‖u t‖ ≤ 1 / 2 * ‖u t‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
    have h7 : 2 / ‖a k‖ * |A t| = 2 * (|A t| / ‖a k‖) := by ring
    rw [h7]; linarith
  have hA0 : ∀ t, 0 < t → t < t₁ → A t ≠ 0 := fun t h1 h2 h3 => by
    have h4 := hub t h1 h2
    rw [h3, abs_zero, mul_zero] at h4
    have h5 : u t = 0 := norm_le_zero_iff.1 h4
    have h6 := H.euler _ (xt_mem F k h1)
    have h7 : w (xt o k t) = 0 := h5
    rw [h7, inner_zero_left] at h6
    exact (mul_pos hκ (hp _ (xt_mem F k h1))).ne h6
  have hAc : ∀ t, 0 < t → ContinuousAt A t := fun t ht => continuousAt_const.inner ((H.sys _ (xt_mem F k ht)).comp_hasDerivAt t (xt_d k t)).continuousAt
  refine ⟨t₁, 2 / ‖a k‖, t1pos, by positivity, fun t h1 h2 => ?_⟩
  have hpos : 0 < A t := by
    by_contra hc
    have hc' : A t < 0 := lt_of_le_of_ne (not_lt.1 hc) (hA0 t h1 h2)
    have hneg : ∀ σ, 0 < σ → σ ≤ t → A σ < 0 := fun σ h3 h4 => by
      by_contra h5
      have h6 : ContinuousOn A (Set.Icc σ t) := fun x hx => (hAc x (h3.trans_le hx.1)).continuousWithinAt
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' h4 h6 ⟨hc'.le, not_lt.1 h5⟩
      exact hA0 x (h3.trans_le hx.1) (hx.2.trans_lt h2) hx0
    have hanti : AntitoneOn (fun t => p (xt o k t)) (Set.Icc 0 t) := by
      have hd : ∀ σ, 0 < σ → HasDerivAt (fun t => p (xt o k t)) ⟪u σ, o k⟫ σ := fun σ h3 => (H.grad _ (xt_mem F k h3)).comp_hasDerivAt σ (xt_d k σ)
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ (fun σ hσ => ?_) (fun σ hσ => ?_)
      · refine H.cont.comp (fun x _ => (xt_d k x).continuousAt.continuousWithinAt) fun x hx => ?_
        rcases hx.1.eq_or_lt with h3 | h3
        · rw [← h3, show xt o k 0 = e0 o k by simp [xt]]; exact Fa_sub (e0_mem F k)
        · exact Ch_sub (xt_mem F k h3)
      · rw [interior_Icc] at hσ; exact (hd σ hσ.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hσ
        rw [(hd σ hσ.1).deriv, hdec σ, inner_add_left, real_inner_smul_left, real_inner_smul_left, F.one, mul_one]
        have h3 := hneg σ hσ.1 hσ.2.le
        have h4 : ⟪((pj (a k) (u σ) : Kf (a k)) : E), o k⟫ ≤ ‖pj (a k) (u σ)‖ * ‖o k‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have h5 := hBb σ hσ.1
        have h6 := hub σ hσ.1 (hσ.2.trans h2)
        have h7 := (hKt σ hσ.1 (hσ.2.trans h2)).2
        rw [abs_of_neg h3] at h6
        have h8 : ‖pj (a k) (u σ)‖ * ‖o k‖ ≤ K * σ * (2 / ‖a k‖ * -A σ) * ‖o k‖ :=
          mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_left h6 (mul_nonneg hK0 hσ.1.le))) (norm_nonneg _)
        have h9 : K * σ * (2 / ‖a k‖ * -A σ) * ‖o k‖ = (2 * (K * σ) * ‖o k‖ * ‖a k‖) * ((‖a k‖ ^ 2)⁻¹ * -A σ) := by field_simp
        have h10 : 0 ≤ (‖a k‖ ^ 2)⁻¹ * -A σ := mul_nonneg (by positivity) (by linarith)
        have h11 := mul_le_mul_of_nonneg_right h7 h10
        rw [one_mul] at h11
        rw [h9] at h8
        linarith
    have h3 := hanti ⟨le_rfl, h1.le⟩ ⟨h1.le, le_rfl⟩ h1.le
    simp only at h3
    rw [show xt o k 0 = e0 o k by simp [xt], h0 _ (Fa_sub (e0_mem F k)) (e0_mem F k).1] at h3
    exact absurd (hp _ (xt_mem F k h1)) (not_lt.2 h3)
  refine ⟨hpos, ?_⟩
  have := hub t h1 h2
  rwa [abs_of_pos hpos] at this

/-- **the sum with nonnegative weights is positive near the wall** -/
theorem sum_pos (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) (hκ : 0 < κ) (k : J) (h0 : ∀ x ∈ Cl a, ⟪a k, x⟫ = 0 → p x = 0) (hp : ∀ x ∈ Ch a, 0 < p x)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {i₀ : ι} (hi : b i₀ = a k) (hc0 : 0 < c i₀) : ∃ x ∈ Ch a, 0 < ∑ i, c i / ⟪b i, x⟫ * ⟪b i, w x⟫ := by
  classical
  obtain ⟨t₁, C, ht1, hC, hd⟩ := dom F H hμ hκ k h0 hp
  let q : ι → ℝ := fun i => if Sg o b k i then 0 else c i / ⟪b i, e0 o k⟫ * ‖b i‖ * C
  have hq : ∀ i, 0 ≤ q i := fun i => by
    show 0 ≤ ite _ _ _
    split_ifs with h
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (div_nonneg (hc i) (F.sg_pos h (e0_mem F k)).le) (norm_nonneg _)) hC
  have hQ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hq i
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 < t ∧ t < min t₁ (c i₀ / (∑ i, q i + 1)) := exists_between (lt_min ht1 (by positivity))
  have ht2 := ht.trans_le (min_le_left _ _)
  have ht3 := ht.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at ht3
  obtain ⟨hA, hu⟩ := hd t ht0 ht2
  set x := xt o k t with hx
  have hxC : x ∈ Ch a := xt_mem F k ht0
  set A := ⟪a k, w x⟫ with hAd
  refine ⟨x, hxC, ?_⟩
  have hk : ⟪a k, x⟫ = t := by rw [hx, xt, inner_add_right, inner_smul_right, inner_e0 F, ite_eq_left rfl, F.one]; ring
  have h1 : ∀ i, (if i = i₀ then c i₀ * (A / t) else 0) - q i * A ≤ c i / ⟪b i, x⟫ * ⟪b i, w x⟫ := fun i => by
    by_cases hs : Sg o b k i
    · have hqi : q i = 0 := ite_eq_left hs
      rw [hqi, zero_mul, sub_zero]
      by_cases h2 : i = i₀
      · rw [ite_eq_left h2, h2, hi, hk]; exact le_of_eq (by ring)
      · rw [ite_eq_right h2, F.sg_eq hs, real_inner_smul_left, real_inner_smul_left, hk, ← hAd]
        have h3 := F.nonneg i k
        have h4 := hc i
        positivity
    · have h2 : i ≠ i₀ := fun h => hs (by rw [h]; intro l hl; rw [hi]; exact F.dual k l (Ne.symm hl))
      rw [ite_eq_right h2, zero_sub]
      have hqi : q i = c i / ⟪b i, e0 o k⟫ * ‖b i‖ * C := ite_eq_right hs
      have h3 := F.sg_pos hs (e0_mem F k)
      have h4 : ⟪b i, e0 o k⟫ ≤ ⟪b i, x⟫ := by
        rw [hx, xt, inner_add_right, inner_smul_right]; exact le_add_of_nonneg_right (mul_nonneg ht0.le (F.nonneg i k))
      have h5 : |c i / ⟪b i, x⟫ * ⟪b i, w x⟫| ≤ q i * A := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (hc i) (h3.trans_le h4).le), hqi]
        calc c i / ⟪b i, x⟫ * |⟪b i, w x⟫| ≤ c i / ⟪b i, e0 o k⟫ * (‖b i‖ * (C * A)) :=
              mul_le_mul (div_le_div_of_nonneg_left (hc i) h3 h4) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (abs_nonneg _) (div_nonneg (hc i) h3.le)
          _ = _ := by ring
      exact (neg_le_neg h5).trans (neg_abs_le _)
  refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun i _ => h1 i)
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul, ← mul_div_assoc, sub_pos, lt_div_iff₀ ht0]
  have h2 : (∑ i, q i) * A * t = (t * ∑ i, q i) * A := by ring
  rw [h2]
  exact mul_lt_mul_of_pos_right (by nlinarith) hA

/-- **the wall data**: the limit `G` of the gradient on the open facet `j`; it is 0 if `p` is 0 on the facet; and if `p` is 0 on another wall `k` and positive elsewhere, a weighted sum with `G` is positive somewhere on the open facet -/
theorem wall_data (F : Fr a o b T) (H : Flat a b μ κ p w) (hμ : 0 < μ) (hκ : 0 < κ) (j : J) : ∃ G : E → E, (∀ y ∈ Fa a j, Tendsto w (𝓝[Ch a] y) (𝓝 (G y))) ∧
    ((∀ x ∈ Cl a, ⟪a j, x⟫ = 0 → p x = 0) → ∀ y ∈ Fa a j, G y = 0) ∧
    ∀ k, k ≠ j → (∀ x ∈ Cl a, ⟪a k, x⟫ = 0 → p x = 0) → (∀ x ∈ Cl a, ⟪a k, x⟫ ≠ 0 → 0 < p x) → ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∀ i₀, b i₀ = a k → 0 < c i₀ →
      ∃ y ∈ Fa a j, 0 < ∑ i, c i / ⟪b i, y⟫ * ⟪b i, G y⟫ := by
  obtain ⟨w', H'⟩ := H.facet F hμ j
  have e : ∀ y ∈ Fa a j, ((pj (a j) y : Kf (a j)) : E) = y := fun y hy => congrArg Subtype.val (pj_self (a j) ⟨y, mem_Kf.2 hy.1⟩)
  refine ⟨fun y => (w' (pj (a j) y) : E), fun y hy => ?_, fun h0 y hy => ?_, fun k hk h0 hp c hc i₀ hi hc0 => ?_⟩
  · have h1 := facet_lim F H hμ rfl H' (y := pj (a j) y) (by rw [e y hy]; exact hy)
    rwa [e y hy] at h1
  · have hy' : ((pj (a j) y : Kf (a j)) : E) ∈ Fa a j := by rw [e y hy]; exact hy
    set z := pj (a j) y
    have h3 := H'.grad z (facet_Ch.2 hy')
    have h4 : (fun y : Kf (a j) => p (y : E)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isOpen_Ch.mem_nhds (facet_Ch.2 hy')] with x hx
      exact h0 _ (Fa_sub (facet_Ch.1 hx)) (mem_Kf.1 x.2)
    have h5 := h3.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq h4)
    have h6 := DFunLike.congr_fun h5 (w' z)
    have h7 : w' z = 0 := inner_self_eq_zero.1 h6
    show ((w' z : Kf (a j)) : E) = 0
    rw [h7]; rfl
  · obtain ⟨y, hy, hpos⟩ := sum_pos (F.facet j) H' hμ hκ ⟨k, hk⟩ (fun x hx hx0 => h0 _ (facet_Cl.1 hx) (by rwa [pj_inner] at hx0)) (fun x hx => by
        have h1 := facet_Ch.1 hx
        exact hp _ (Fa_sub h1) (h1.2 k hk).ne') hc (i₀ := i₀) (by rw [hi]) hc0
    refine ⟨y, facet_Ch.1 hy, lt_of_lt_of_eq hpos (Finset.sum_congr rfl fun i _ => ?_)⟩
    have h1 : pj (a j) (y : E) = y := pj_self (a j) y
    simp only [pj_inner, h1]

end Gen

end CLHREAL.Sig

end

section

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Cox

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Cp" => OBEDGE.tube M

open Classical in
/-- the finite set of the positive roots -/
noncomputable def PR (cs : CoxeterSystem M W) : Finset (B →₀ ℝ) := (aPos cs).filter IsNonneg

theorem mem_PR {b : B →₀ ℝ} : b ∈ PR cs ↔ b ∈ roots cs ∧ IsNonneg b := by
  classical
  unfold PR
  rw [Finset.mem_filter, F16.mem_aPos]
  constructor
  · rintro ⟨h | ⟨i, rfl⟩, h2⟩
    · exact h
    · have := h2 i
      rw [Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at this
      linarith
  · intro h; exact ⟨Or.inl h, h.2⟩

theorem sum_PR {X : Type} [AddCommMonoid X] (F : (B →₀ ℝ) → X) : (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then F u.1 else 0) = ∑ b ∈ PR cs, F b := by
  classical
  rw [PR, Finset.sum_filter, ← Finset.sum_coe_sort (aPos cs)]

theorem simple_PR (i : B) : simpleRoot i ∈ PR cs := by
  refine (mem_PR cs).2 ⟨F16.Glue.simpleRoot_mem_roots cs i, fun j => ?_⟩
  unfold simpleRoot
  rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem ne_PR {b : B →₀ ℝ} (hb : b ∈ PR cs) : b ≠ 0 := F16.Glue.root_ne_zero cs ((mem_PR cs).1 hb).1

open Classical in
/-- the positive one of `r`, `-r` -/
noncomputable def pb (r : B →₀ ℝ) : B →₀ ℝ := if IsNonneg r then r else -r

theorem pb_or (r : B →₀ ℝ) : pb r = r ∨ pb r = -r := by unfold pb; split_ifs <;> simp

theorem pb_mem {r : B →₀ ℝ} (hr : r ∈ roots cs) : pb r ∈ PR cs := by
  rw [mem_PR]
  unfold pb
  split_ifs with h
  · exact ⟨hr, h⟩
  · refine ⟨(F16.Glue.neg_mem_roots_iff cs r).2 hr, fun i => ?_⟩
    have := ((F73.Bridge.root_nonneg_or_nonpos cs hr).1.resolve_left h) i
    rw [Finsupp.neg_apply]; linarith

theorem pb_neg {r : B →₀ ℝ} (hr : r ∈ PR cs) : pb (-r) = r := by
  obtain ⟨h1, h2⟩ := (mem_PR cs).1 hr
  unfold pb
  rw [ite_eq_right, neg_neg]
  intro h3
  exact (F73.Bridge.root_nonneg_or_nonpos cs h1).2 ⟨h2, fun i => by have := h3 i; rw [Finsupp.neg_apply] at this; linarith⟩

theorem pb_pos {r : B →₀ ℝ} (hr : r ∈ PR cs) : pb r = r := by unfold pb; rw [ite_eq_left ((mem_PR cs).1 hr).2]

theorem pb_inv (g h : W) (hgh : ∀ v, σ h (σ g v) = v) {b : B →₀ ℝ} (hb : b ∈ PR cs) : pb (σ h (pb (σ g b))) = b := by
  rcases pb_or (σ g b) with h1 | h1
  · rw [h1, hgh, pb_pos cs hb]
  · rw [h1, map_neg, hgh, pb_neg cs hb]

/-- a sum of an even function over the positive roots is invariant under `W` -/
theorem sum_act {X : Type} [AddCommMonoid X] (F : (B →₀ ℝ) → X) (hF : ∀ b, F (-b) = F b) (g : W) : ∑ b ∈ PR cs, F (σ g b) = ∑ b ∈ PR cs, F b := by
  have hp : ∀ r, F (pb r) = F r := fun r => by
    rcases pb_or r with h | h
    · rw [h]
    · rw [h, hF]
  refine Finset.sum_nbij' (fun b => pb (σ g b)) (fun b => pb (σ g⁻¹ b)) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b _ => (hp _).symm)
  · exact pb_mem cs (F16.Glue.geometricRepresentation_mem_roots cs g ((mem_PR cs).1 hb).1)
  · exact pb_mem cs (F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ ((mem_PR cs).1 hb).1)
  · exact pb_inv cs g g⁻¹ (fun v => F16.Glue.geometricRepresentation_inv_apply_apply cs g v) hb
  · exact pb_inv cs g⁻¹ g (fun v => F16.Glue.geometricRepresentation_apply_inv_apply cs g v) hb

/-- `s_j` permutes the positive roots that are not `α_j` -/
theorem sj_PR (j : B) {b : B →₀ ℝ} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot j) : σ (cs.simple j) b ∈ PR cs := by
  obtain ⟨h1, h2⟩ := (mem_PR cs).1 hb
  have h3 := F16.Glue.geometricRepresentation_mem_roots cs (cs.simple j) h1
  refine (mem_PR cs).2 ⟨h3, (F73.Bridge.root_nonneg_or_nonpos cs h3).1.resolve_right fun h4 => ?_⟩
  have h5 : ∀ i, i ≠ j → b i = 0 := fun i hi => by
    have := h4 i
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply] at this
    unfold simpleRoot at this
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hi), smul_zero, sub_zero] at this
    exact le_antisymm this (h2 i)
  have h6 : b = b j • simpleRoot j := by
    ext i
    unfold simpleRoot
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hi : i = j
    · subst hi; simp
    · rw [h5 i hi, ite_eq_right (Ne.symm hi), smul_zero]
  have h7 := F73.RootApi.form_root_self cs h1
  rw [h6] at h7
  simp only [map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one] at h7
  have h8 : b j = 1 := by nlinarith [h2 j]
  exact hne (by rw [h6, h8, one_smul])

theorem vec_sum (v : B →₀ ℝ) : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by
  ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]

theorem gf_sum (b x : B →₀ ℝ) : gf b x = ∑ i, b i * gf (simpleRoot i) x := by
  conv_lhs => rw [vec_sum b]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem pr_sum (b : B →₀ ℝ) (z : B → ℂ) : pr M b z = ∑ i, (b i : ℂ) * pr M (simpleRoot i) z := by
  simp only [pr_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gf_sum b (simpleRoot k)]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem pr_neg (b : B →₀ ℝ) (z : B → ℂ) : pr M (-b) z = -pr M b z := CLSOL.pr_neg b z

theorem pr_cv (u v : B →₀ ℝ) : pr M u (cv v) = ((gf u v : ℝ) : ℂ) := CLSOL.pr_cv u v

theorem cv_neg (v : B →₀ ℝ) : cv (-v) = -cv v := CLSOL.cv_neg v

theorem cv_add (u v : B →₀ ℝ) : cv (u + v) = cv u + cv v := by funext i; simp [cv]

theorem cv_smul (r : ℝ) (v : B →₀ ℝ) : cv (r • v) = (r : ℂ) • cv v := by funext i; simp [cv]

theorem cv_simple (i : B) : cv (simpleRoot i) = Pi.single i 1 := by
  funext k; simp only [cv, simpleRoot, Finsupp.single_apply, Pi.single_apply]
  by_cases h : i = k
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp

theorem cv_sum (v : B →₀ ℝ) : cv v = ∑ i, (v i : ℂ) • cv (simpleRoot i) := by
  funext k
  simp [cv_simple, cv, Finset.sum_apply, Pi.single_apply]

/-- the point `x + i y` -/
noncomputable def ptt (x y : B →₀ ℝ) : B → ℂ := cv x + Complex.I • cv y

theorem pr_ptt (u x y : B →₀ ℝ) : pr M u (ptt x y) = ((gf u x : ℝ) : ℂ) + Complex.I * ((gf u y : ℝ) : ℂ) := by
  rw [ptt, map_add, map_smul, pr_cv, pr_cv, smul_eq_mul]

theorem ptt_re (u x y : B →₀ ℝ) : (pr M u (ptt x y)).re = gf u x := by rw [pr_ptt]; simp

theorem ptt_im (u x y : B →₀ ℝ) : (pr M u (ptt x y)).im = gf u y := by rw [pr_ptt]; simp

theorem ptt_surj (z : B → ℂ) : ∃ x y : B →₀ ℝ, z = ptt x y :=
  ⟨Finsupp.equivFunOnFinite.symm fun i => (z i).re, Finsupp.equivFunOnFinite.symm fun i => (z i).im, by
    funext i
    show z i = (((z i).re : ℝ) : ℂ) + Complex.I * (((z i).im : ℝ) : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im (z i)).symm⟩

theorem ptt_vc (x y : B →₀ ℝ) : vc cs (toVC cs (x, y)) = ptt x y := by
  funext i
  show (x i : ℂ) + (y i : ℂ) * Complex.I = _
  simp [ptt, cv, mul_comm]

/-- a positive root is positive where all simple roots are positive -/
theorem pos_PR {b : B →₀ ℝ} (hb : b ∈ PR cs) {t : B → ℝ} (ht : ∀ i, 0 < t i) : 0 < ∑ i, b i * t i := by
  have h2 := ((mem_PR cs).1 hb).2
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra hc; push Not at hc; exact ne_PR cs hb (Finsupp.ext hc)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (h2 i) (ht i).le) ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (h2 i) (Ne.symm hi)) (ht i)⟩

theorem gf_pos {b x : B →₀ ℝ} (hb : b ∈ PR cs) (hx : ∀ i, 0 < gf (simpleRoot i) x) : 0 < gf b x := by rw [gf_sum]; exact pos_PR cs hb hx

theorem re_pos {b : B →₀ ℝ} {z : B → ℂ} (hb : b ∈ PR cs) (hz : ∀ i, 0 < (pr M (simpleRoot i) z).re) : 0 < (pr M b z).re := by
  rw [pr_sum, Complex.re_sum]; simp only [Complex.re_ofReal_mul]; exact pos_PR cs hb hz

theorem im_pos {b : B →₀ ℝ} {z : B → ℂ} (hb : b ∈ PR cs) (hz : ∀ i, 0 < (pr M (simpleRoot i) z).im) : 0 < (pr M b z).im := by
  rw [pr_sum, Complex.im_sum]; simp only [Complex.im_ofReal_mul]; exact pos_PR cs hb hz

/-- the action of `g` on `V_ℂ` as a linear map -/
noncomputable def wC (g : W) : (B → ℂ) →L[ℂ] (B → ℂ) := ∑ k, (ContinuousLinearMap.proj k : (B → ℂ) →L[ℂ] ℂ).smulRight (cv (σ g (simpleRoot k)))

theorem wC_cv (g : W) (v : B →₀ ℝ) : wC cs g (cv v) = cv (σ g v) := by
  have h : σ g v = ∑ i, v i • σ g (simpleRoot i) := by
    conv_lhs => rw [vec_sum v]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h]
  funext k
  simp only [wC, cv, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_apply']
  push_cast
  exact Finset.sum_congr rfl fun i _ => by simp

theorem wC_ptt (g : W) (x y : B →₀ ℝ) : wC cs g (ptt x y) = ptt (σ g x) (σ g y) := by
  rw [ptt, map_add, map_smul, wC_cv, wC_cv, ptt]

theorem wC_vc (g : W) (e : VC cs) : wC cs g (vc cs e) = vc cs (g • e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [smul_toVC, show v = (v.1, v.2) from rfl, ptt_vc, wC_ptt]
  exact (ptt_vc cs _ _).symm

theorem wa_eq (g : W) (z : B → ℂ) : wa cs g z = wC cs g z := by
  unfold wa
  rw [← wC_vc, ← vcH_apply, Homeomorph.apply_symm_apply]

theorem wC_mul (g h : W) (z : B → ℂ) : wC cs (g * h) z = wC cs g (wC cs h z) := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  simp only [wC_ptt, F16.Glue.geometricRepresentation_mul_apply]

theorem wC_one (z : B → ℂ) : wC cs 1 z = z := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  simp only [wC_ptt, F16.Glue.geometricRepresentation_one_apply]

theorem wC_inv (g : W) (z : B → ℂ) : wC cs g⁻¹ (wC cs g z) = z := by rw [← wC_mul, inv_mul_cancel, wC_one]

theorem wC_inv' (g : W) (z : B → ℂ) : wC cs g (wC cs g⁻¹ z) = z := by rw [← wC_mul, mul_inv_cancel, wC_one]

theorem wC_sj (j : B) (z : B → ℂ) : wC cs (cs.simple j) (wC cs (cs.simple j) z) = z := by rw [← wC_mul, cs.simple_mul_simple_self, wC_one]

theorem gf_act (g : W) (u x : B →₀ ℝ) : gf u (σ g x) = gf (σ g⁻¹ u) x := by
  rw [← F16.Glue.geometricForm_geometricRepresentation cs g (σ g⁻¹ u) x, F16.Glue.geometricRepresentation_apply_inv_apply]

theorem pr_wC (g : W) (u : B →₀ ℝ) (z : B → ℂ) : pr M u (wC cs g z) = pr M (σ g⁻¹ u) z := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, pr_ptt, pr_ptt, gf_act, gf_act]

theorem pr_sj (j : B) (u : B →₀ ℝ) (z : B → ℂ) : pr M u (wC cs (cs.simple j) z) = pr M (σ (cs.simple j) u) z := by
  rw [pr_wC, cs.inv_simple]

theorem pr_sj_self (j : B) (z : B → ℂ) : pr M (simpleRoot j) (wC cs (cs.simple j) z) = -pr M (simpleRoot j) z := by
  rw [pr_sj, F16.Glue.geometricRepresentation_simple_simpleRoot, pr_neg]

theorem isSol_iff {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} : IsSol cs χ f z₀ ↔ AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ b ∈ PR cs, pr M b ξ * pr M b η / pr M b z * fderiv ℂ f z (cv b)) ∧
    fderiv ℂ f z z = (((χ.order : ℂ) + 2) / 2) * f z := by
  have h : ∀ z ξ η, (∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1) else 0) =
      ∑ b ∈ PR cs, pr M b ξ * pr M b η / pr M b z * fderiv ℂ f z (cv b) := fun z ξ η => sum_PR cs (fun b => pr M b ξ * pr M b η / pr M b z * fderiv ℂ f z (cv b))
  unfold IsSol
  simp only [h]

/-- **`f ∘ g` is a solution if `f` is a solution, `g ∈ W`** -/
theorem sol_act (g : W) {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (hf : IsSol cs χ f (wC cs g z₀)) : IsSol cs χ (fun z => f (wC cs g z)) z₀ := by
  rw [isSol_iff] at hf ⊢
  set L := wC cs g with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    simp only [ContinuousLinearMap.comp_apply]
    have h8 := sum_act cs (fun b => pr M b ξ * pr M b η / pr M b z * fderiv ℂ f (L z) (L (cv b)))
      (fun b => by simp only [pr_neg, cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]) g⁻¹
    rw [← h8]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hLd, pr_wC, pr_wC, pr_wC, wC_cv, F16.Glue.geometricRepresentation_apply_inv_apply]
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]

theorem sol_sum {ι : Type} (s : Finset ι) {G : ι → (B → ℂ) → ℂ} {z₀ : B → ℂ} (hG : ∀ i, IsSol cs χ (G i) z₀) (c : ι → ℂ) : IsSol cs χ (fun z => ∑ i ∈ s, c i * G i z) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CLSOL.isSol_zero cs χ z₀
  | insert a s ha ih =>
    refine CLSOL.isSol_congr cs χ (Eventually.of_forall fun z => ?_) (CLSOL.isSol_lin cs χ (hG a) ih (c a) 1).1
    show c a * G a z + 1 * ∑ i ∈ s, c i * G i z = ∑ i ∈ insert a s, c i * G i z
    rw [Finset.sum_insert ha, one_mul]

theorem convex_re (u : B →₀ ℝ) (c : ℝ) : Convex ℝ {z : B → ℂ | 0 < c * (pr M u z).re} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have : c * (pr M u (s • x + t • y)).re = s * (c * (pr M u x).re) + t * (c * (pr M u y).re) := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]; simp; ring
  rw [this]
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)

theorem convex_im (u : B →₀ ℝ) (c : ℝ) : Convex ℝ {z : B → ℂ | 0 < c * (pr M u z).im} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have : c * (pr M u (s • x + t • y)).im = s * (c * (pr M u x).im) + t * (c * (pr M u y).im) := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul]; simp; ring
  rw [this]
  rcases hs.eq_or_lt with h | h
  · subst h; rw [zero_add] at hst; subst hst; simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg ht hy.le)

/-- the tube `V + iC` -/
def Up (M : CoxeterMatrix B) : Set (B → ℂ) := {z | ∀ j, 0 < (pr M (simpleRoot j) z).im}

theorem isOpen_Up : IsOpen (Up M) := by
  have : Up M = ⋂ j, {z | 0 < (pr M (simpleRoot j) z).im} := by ext; simp [Up]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_im.comp (pr M (simpleRoot j)).continuous)

theorem convex_Up : Convex ℝ (Up M) := by
  have : Up M = ⋂ j, {z : B → ℂ | 0 < 1 * (pr M (simpleRoot j) z).im} := by ext; simp [Up]
  rw [this]
  exact convex_iInter fun j => convex_im _ _

theorem mem_Dj {s : ℝ} {j : B} {z : B → ℂ} : z ∈ Dj cs s j ↔ (∀ b ∈ PR cs, b ≠ simpleRoot j → 0 < (pr M b z).re) ∧ 0 < s * (pr M (simpleRoot j) z).im := by
  classical
  unfold Dj
  refine and_congr ⟨fun h b hb => ?_, fun h u hu => ?_⟩ Iff.rfl
  · exact h ⟨b, (Finset.mem_filter.1 hb).1⟩ (Finset.mem_filter.1 hb).2
  · exact h u.1 (Finset.mem_filter.2 ⟨u.2, hu⟩)

theorem Dj_eq (s : ℝ) (j : B) : Dj cs s j = (⋂ b : {b // b ∈ PR cs ∧ b ≠ simpleRoot j}, {z : B → ℂ | 0 < 1 * (pr M b.1 z).re}) ∩ {z | 0 < s * (pr M (simpleRoot j) z).im} := by
  ext z
  rw [mem_Dj]
  simp

theorem isOpen_Dj (s : ℝ) (j : B) : IsOpen (Dj cs s j) := by
  rw [Dj_eq]
  have : Finite {b // b ∈ PR cs ∧ b ≠ simpleRoot j} := Finite.of_injective (β := {b // b ∈ PR cs}) (fun b => ⟨b.1, b.2.1⟩) fun a b h => Subtype.ext (by simpa using h)
  refine IsOpen.inter (isOpen_iInter_of_finite fun b => ?_) ?_
  · exact isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.comp (pr M b.1).continuous))
  · exact isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_im.comp (pr M (simpleRoot j)).continuous))

theorem convex_Dj (s : ℝ) (j : B) : Convex ℝ (Dj cs s j) := by
  rw [Dj_eq]; exact (convex_iInter fun b => convex_re _ _).inter (convex_im _ _)

theorem noM_iff {U : Set (B → ℂ)} : CLSOL.NoMirror cs U ↔ ∀ z ∈ U, ∀ b ∈ PR cs, pr M b z ≠ 0 := by
  classical
  refine ⟨fun h z hz b hb => ?_, fun h z hz u hu => ?_⟩
  · exact h z hz ⟨b, (Finset.mem_filter.1 hb).1⟩ (Finset.mem_filter.1 hb).2
  · exact h z hz u.1 (Finset.mem_filter.2 ⟨u.2, hu⟩)

theorem noM_Up : CLSOL.NoMirror cs (Up M) := (noM_iff cs).2 fun z hz b hb h => by have := im_pos cs hb hz; rw [h] at this; simp at this

theorem noM_Dj (s : ℝ) (j : B) : CLSOL.NoMirror cs (Dj cs s j) := (noM_iff cs).2 fun z hz b hb h => by
  rw [mem_Dj] at hz
  by_cases hj : b = simpleRoot j
  · have := hz.2; rw [← hj, h] at this; simp at this
  · have := hz.1 b hb hj; rw [h] at this; simp at this

include cs in
/-- the point `ρ`: all simple roots have the value 1 -/
theorem rho_ex : ∃ r : B →₀ ℝ, ∀ i, gf (simpleRoot i) r = 1 := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  refine ⟨∑ i, ω i, fun j => ?_⟩
  rw [map_sum]
  have : ∀ i, gf (simpleRoot j) (ω i) = if j = i then 1 else 0 := fun i => hω i j
  simp [this]

end Cox

end CLHREAL

end

section

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open Ray

section Slic

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- a point of the open wall `H_j` of the chamber -/
structure IsWall (M : CoxeterMatrix B) (x₀ : B →₀ ℝ) (j : B) : Prop where
  zero : F16.CoxeterMatrix.geometricForm M (simpleRoot j) x₀ = 0
  pos : ∀ i, i ≠ j → 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot i) x₀

theorem ex_coord {j : B} {b : B →₀ ℝ} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot j) : ∃ i, i ≠ j ∧ 0 < b i := by
  obtain ⟨h1, h2⟩ := (mem_PR cs).1 hb
  by_contra hc
  push Not at hc
  have h5 : ∀ i, i ≠ j → b i = 0 := fun i hi => le_antisymm (hc i hi) (h2 i)
  have h6 : b = b j • simpleRoot j := by
    ext i
    unfold simpleRoot
    rw [Finsupp.smul_apply, Finsupp.single_apply]
    by_cases hi : i = j
    · subst hi; simp
    · rw [h5 i hi, ite_eq_right (Ne.symm hi), smul_zero]
  have h7 := F73.RootApi.form_root_self cs h1
  rw [h6] at h7
  simp only [map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one] at h7
  have h8 : b j = 1 := by nlinarith [h2 j]
  exact hne (by rw [h6, h8, one_smul])

variable {x₀ : B →₀ ℝ} {j : B}

theorem wall_pos (h : IsWall M x₀ j) {b : B →₀ ℝ} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot j) : 0 < gf b x₀ := by
  obtain ⟨i, hi, h1⟩ := ex_coord cs hb hne
  rw [gf_sum]
  refine Finset.sum_pos' (fun l _ => mul_nonneg (((mem_PR cs).1 hb).2 l) ?_) ⟨i, Finset.mem_univ i, mul_pos h1 (h.pos i hi)⟩
  by_cases hl : l = j
  · rw [hl, h.zero]
  · exact (h.pos l hl).le

/-- the point `x₀ + t α_j` -/
noncomputable def zt (x₀ : B →₀ ℝ) (j : B) (t : ℂ) : B → ℂ := cv x₀ + t • cv (simpleRoot j)

theorem pr_zt (u : B →₀ ℝ) (t : ℂ) : pr M u (zt x₀ j t) = ((gf u x₀ : ℝ) : ℂ) + t * ((gf u (simpleRoot j) : ℝ) : ℂ) := by
  rw [zt, map_add, map_smul, pr_cv, pr_cv, smul_eq_mul]

theorem zt_real (r : ℝ) : zt x₀ j (r : ℂ) = cv (x₀ + r • simpleRoot j) := by rw [cv_add, cv_smul]; rfl

theorem pr_zt_self (h : IsWall M x₀ j) (t : ℂ) : pr M (simpleRoot j) (zt x₀ j t) = t := by
  rw [pr_zt, h.zero, F16.Glue.geometricForm_simpleRoot_self]; simp

theorem zt_refl (h : IsWall M x₀ j) (t : ℂ) : wC cs (cs.simple j) (zt x₀ j t) = zt x₀ j (-t) := by
  rw [zt, map_add, map_smul, wC_cv, wC_cv, F16.Glue.geometricRepresentation_simple_simpleRoot, F16.Glue.geometricRepresentation_simple_apply, h.zero, mul_zero, zero_smul, sub_zero, cv_neg, zt]
  simp

/-- the radius of the slice -/
theorem ex_rho (h : IsWall M x₀ j) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ b ∈ PR cs, b ≠ simpleRoot j → ρ * |gf b (simpleRoot j)| ≤ gf b x₀ / 2 := by
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ b ∈ PR cs, b ≠ simpleRoot j → ρ * |gf b (simpleRoot j)| ≤ gf b x₀ / 2 := by
    rw [Filter.eventually_all_finset]
    intro b hb
    by_cases hne : b = simpleRoot j
    · exact Eventually.of_forall fun ρ h => absurd hne h
    · have h2 : Tendsto (fun ρ : ℝ => ρ * |gf b (simpleRoot j)|) (𝓝[>] 0) (𝓝 (0 * |gf b (simpleRoot j)|)) := ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h2
      exact (h2.eventually (gt_mem_nhds (half_pos (wall_pos cs h hb hne)))).mono fun ρ h3 _ => h3.le
  have h2 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
  obtain ⟨ρ, ⟨h3, h4⟩, h5⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨ρ, h5, h4, h3⟩

/-- the data of a slice -/
structure IsRho (cs : CoxeterSystem M W) (x₀ : B →₀ ℝ) (j : B) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  one : ρ ≤ 1
  low : ∀ b ∈ PR cs, b ≠ simpleRoot j → ρ * |gf b (simpleRoot j)| ≤ gf b x₀ / 2

variable {ρ s : ℝ}

theorem IsRho.mono (hρ : IsRho cs x₀ j ρ) {ρ' : ℝ} (h0 : 0 < ρ') (h : ρ' ≤ ρ) : IsRho cs x₀ j ρ' :=
  ⟨h0, h.trans hρ.one, fun b hb hne => (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (hρ.low b hb hne)⟩

theorem re_low (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {t : ℂ} (ht : ‖t‖ ≤ ρ) {b : B →₀ ℝ} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot j) : gf b x₀ / 2 ≤ (pr M b (zt x₀ j t)).re := by
  rw [pr_zt]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]
  have h1 := hρ.low b hb hne
  have h2 : |t.re * gf b (simpleRoot j)| ≤ ρ * |gf b (simpleRoot j)| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm t).trans ht) (abs_nonneg _)
  linarith [neg_abs_le (t.re * gf b (simpleRoot j))]

theorem norm_low (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {t : ℂ} (ht : ‖t‖ ≤ ρ) {b : B →₀ ℝ} (hb : b ∈ PR cs) (hne : b ≠ simpleRoot j) : gf b x₀ / 2 ≤ ‖pr M b (zt x₀ j t)‖ :=
  (re_low cs hw hρ ht hb hne).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

/-- the derivative of a component of the gradient along the slice -/
theorem grad_d {F : (B → ℂ) → ℂ} {t : ℂ} (hF : IsSol cs χ F (zt x₀ j t)) (v : B →₀ ℝ) : HasDerivAt (fun t => fderiv ℂ F (zt x₀ j t) (cv v))
    (∑ b ∈ PR cs, ((gf b (simpleRoot j) * gf b v : ℝ) : ℂ) / pr M b (zt x₀ j t) * fderiv ℂ F (zt x₀ j t) (cv b)) t := by
  have h1 : HasDerivAt (zt x₀ j) (cv (simpleRoot j)) t :=
    (((hasDerivAt_id t).smul_const (cv (simpleRoot j))).const_add (cv x₀)).congr_deriv (one_smul _ _)
  have h2 : HasFDerivAt (fun w => fderiv ℂ F w (cv v)) (fderiv ℂ (fun w => fderiv ℂ F w (cv v)) (zt x₀ j t)) (zt x₀ j t) :=
    ((hF.1.fderiv.differentiableAt).clm_apply (differentiableAt_const _)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  refine h3.congr_deriv ?_
  rw [(((isSol_iff cs χ).1 hF).2.self_of_nhds).1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pr_cv, pr_cv]; push_cast; rfl

theorem fun_d {F : (B → ℂ) → ℂ} {t : ℂ} (hF : IsSol cs χ F (zt x₀ j t)) : HasDerivAt (fun t => F (zt x₀ j t)) (fderiv ℂ F (zt x₀ j t) (cv (simpleRoot j))) t := by
  have h1 : HasDerivAt (zt x₀ j) (cv (simpleRoot j)) t :=
    (((hasDerivAt_id t).smul_const (cv (simpleRoot j))).const_add (cv x₀)).congr_deriv (one_smul _ _)
  exact hF.1.differentiableAt.hasFDerivAt.comp_hasDerivAt t h1

/-- the part of `α_i` tangent to the wall `H_j` -/
noncomputable def et (M : CoxeterMatrix B) (j i : B) : B →₀ ℝ := simpleRoot i - F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) • simpleRoot j

theorem et_zero (i : B) : gf (simpleRoot j) (et M j i) = 0 := by
  rw [et, map_sub, map_smul, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, mul_one, sub_self]

theorem cv_et (b : B →₀ ℝ) : cv b = ∑ i, (b i : ℂ) • (cv (et M j i) + ((gf (simpleRoot j) (simpleRoot i) : ℝ) : ℂ) • cv (simpleRoot j)) := by
  conv_lhs => rw [cv_sum b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (simpleRoot i : B →₀ ℝ) = et M j i + F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot i) • simpleRoot j := by rw [et, sub_add_cancel]
  conv_lhs => rw [h, cv_add, cv_smul]

/-- the regular part of the equation for the normal component -/
noncomputable def Sf (cs : CoxeterSystem M W) (x₀ : B →₀ ℝ) (j : B) (F : (B → ℂ) → ℂ) (t : ℂ) : ℂ :=
  ∑ b ∈ (PR cs).erase (simpleRoot j), ((gf b (simpleRoot j) * gf b (simpleRoot j) : ℝ) : ℂ) / pr M b (zt x₀ j t) * fderiv ℂ F (zt x₀ j t) (cv b)

theorem split (hw : IsWall M x₀ j) (F : (B → ℂ) → ℂ) (t : ℂ) (v : B →₀ ℝ) : (∑ b ∈ PR cs, ((gf b (simpleRoot j) * gf b v : ℝ) : ℂ) / pr M b (zt x₀ j t) * fderiv ℂ F (zt x₀ j t) (cv b)) =
    (gf (simpleRoot j) v : ℂ) / t * fderiv ℂ F (zt x₀ j t) (cv (simpleRoot j)) +
      ∑ b ∈ (PR cs).erase (simpleRoot j), ((gf b (simpleRoot j) * gf b v : ℝ) : ℂ) / pr M b (zt x₀ j t) * fderiv ℂ F (zt x₀ j t) (cv b) := by
  rw [← Finset.add_sum_erase _ _ (simple_PR cs j), pr_zt_self hw, F16.Glue.geometricForm_simpleRoot_self, one_mul]

variable {F : (B → ℂ) → ℂ}

/-- the size of a component by the normal and the tangent components -/
theorem comp_bound (b : B →₀ ℝ) (z : B → ℂ) : ‖fderiv ℂ F z (cv b)‖ ≤ (∑ i, |b i| * (1 + |gf (simpleRoot j) (simpleRoot i)|)) *
    (‖fderiv ℂ F z (cv (simpleRoot j))‖ + ∑ i, ‖fderiv ℂ F z (cv (et M j i))‖) := by
  set X := ‖fderiv ℂ F z (cv (simpleRoot j))‖ + ∑ i, ‖fderiv ℂ F z (cv (et M j i))‖ with hX
  rw [cv_et (M := M) (j := j) b, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, map_add, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, add_mul, one_mul]
  have h0 : 0 ≤ ∑ i, ‖fderiv ℂ F z (cv (et M j i))‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) (abs_nonneg _))
  exact (Finset.single_le_sum (f := fun i => ‖fderiv ℂ F z (cv (et M j i))‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem reg_bound (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) (c : (B →₀ ℝ) → ℝ) : ∃ K, 0 ≤ K ∧ ∀ (F : (B → ℂ) → ℂ) (t : ℂ), ‖t‖ ≤ ρ →
    ‖∑ b ∈ (PR cs).erase (simpleRoot j), ((c b : ℝ) : ℂ) / pr M b (zt x₀ j t) * fderiv ℂ F (zt x₀ j t) (cv b)‖ ≤
      K * (‖fderiv ℂ F (zt x₀ j t) (cv (simpleRoot j))‖ + ∑ i, ‖fderiv ℂ F (zt x₀ j t) (cv (et M j i))‖) := by
  have h0 : ∀ b ∈ (PR cs).erase (simpleRoot j), 0 ≤ |c b| / (gf b x₀ / 2) * (∑ i, |b i| * (1 + |gf (simpleRoot j) (simpleRoot i)|)) := fun b hb => by
    have := wall_pos cs hw (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
    positivity
  refine ⟨∑ b ∈ (PR cs).erase (simpleRoot j), |c b| / (gf b x₀ / 2) * (∑ i, |b i| * (1 + |gf (simpleRoot j) (simpleRoot i)|)), Finset.sum_nonneg h0, fun F t ht => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
  have h1 := wall_pos cs hw (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 := norm_low cs hw hρ ht (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) h2) (comp_bound b _) (norm_nonneg _) (by positivity)

/-- **a solution on the punctured half disc is a slice in the sense of part RAY** -/
theorem slice (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) : ∃ K, 0 ≤ K ∧ ∀ F : (B → ℂ) → ℂ, (∀ t ∈ HD s ρ, IsSol cs χ F (zt x₀ j t)) →
    Slice s ρ K (fun t => fderiv ℂ F (zt x₀ j t) (cv (simpleRoot j))) (Sf cs x₀ j F) (fun i t => fderiv ℂ F (zt x₀ j t) (cv (et M j i)))
      (fun i t => ∑ b ∈ (PR cs).erase (simpleRoot j), ((gf b (simpleRoot j) * gf b (et M j i) : ℝ) : ℂ) / pr M b (zt x₀ j t) * fderiv ℂ F (zt x₀ j t) (cv b)) := by
  obtain ⟨K0, h0, hK0⟩ := reg_bound cs hw hρ fun b => gf b (simpleRoot j) * gf b (simpleRoot j)
  choose K1 h1 hK1 using fun i => reg_bound cs hw hρ fun b => gf b (simpleRoot j) * gf b (et M j i)
  have h2 : 0 ≤ ∑ i, K1 i := Finset.sum_nonneg fun i _ => h1 i
  refine ⟨K0 + ∑ i, K1 i, add_nonneg h0 h2, fun F hF => ⟨fun t ht => ?_, fun i t ht => ?_, fun t ht => ?_, fun i t ht => ?_⟩⟩
  · refine (grad_d cs χ (hF t ht) (simpleRoot j)).congr_deriv ?_
    rw [split cs hw, F16.Glue.geometricForm_simpleRoot_self]
    unfold Sf; push_cast; ring
  · refine (grad_d cs χ (hF t ht) (et M j i)).congr_deriv ?_
    rw [split cs hw, et_zero]; simp
  · exact (hK0 F t ht.2.1).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h2) (by positivity))
  · exact (hK1 i F t ht.2.1).trans (mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun i _ => h1 i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left h0)) (by positivity))

/-- the regular part is almost constant on half circles -/
theorem Sf_SC (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) (hs : s = 1 ∨ s = -1) (hF : ∀ t ∈ HD s ρ, IsSol cs χ F (zt x₀ j t)) : SC s ρ (Sf cs x₀ j F) := by
  obtain ⟨K, hK, h⟩ := slice (s := s) cs χ hw hρ
  have S := h F hF
  obtain ⟨C, hC0, hC⟩ := S.bdd hK hρ.pos
  obtain ⟨D, hD0, hD⟩ := S.h_sqrt hK hρ.pos
  have e1 : SC s ρ fun t => fderiv ℂ F (zt x₀ j t) (cv (simpleRoot j)) := SC.of_sqrt hD0 hC0 (fun t ht => (hC t ht).1) hD
  have e2 : ∀ i, SC s ρ fun t => fderiv ℂ F (zt x₀ j t) (cv (et M j i)) := fun i =>
    SC.of_deriv hs hC0 hρ.one (S.du i) (fun t ht => (S.bB i t ht).trans (mul_le_mul_of_nonneg_left (add_le_add (hC t ht).1 (Finset.sum_le_sum fun i _ => (hC t ht).2 i)) hK)) (fun t ht => (hC t ht).2 i)
  have e3 : ∀ b : B →₀ ℝ, SC s ρ fun t => fderiv ℂ F (zt x₀ j t) (cv b) := fun b => by
    have : (fun t => fderiv ℂ F (zt x₀ j t) (cv b)) = fun t => ∑ i, (b i : ℂ) * (fderiv ℂ F (zt x₀ j t) (cv (et M j i)) + ((gf (simpleRoot j) (simpleRoot i) : ℝ) : ℂ) * fderiv ℂ F (zt x₀ j t) (cv (simpleRoot j))) := by
      funext t
      conv_lhs => rw [cv_et (M := M) (j := j) b]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_add, map_smul]; rfl
    rw [this]
    exact SC.sum _ fun i _ => (SC.const _).mul ((e2 i).add ((SC.const _).mul e1))
  unfold Sf
  refine SC.sum _ fun b hb => SC.mul ?_ (e3 b)
  have h1 := wall_pos cs hw (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  have h2 : ∀ t ∈ HD s ρ, gf b x₀ / 2 ≤ ‖pr M b (zt x₀ j t)‖ := fun t ht => norm_low cs hw hρ ht.2.1 (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)
  set c : ℂ := ((gf b (simpleRoot j) * gf b (simpleRoot j) : ℝ) : ℂ)
  have h3 : ∀ t ∈ HD s ρ, HasDerivAt (fun t => c / pr M b (zt x₀ j t)) (-(c * ((gf b (simpleRoot j) : ℝ) : ℂ)) / pr M b (zt x₀ j t) ^ 2) t := fun t ht => by
    have h4 : HasDerivAt (fun t => pr M b (zt x₀ j t)) ((gf b (simpleRoot j) : ℝ) : ℂ) t := by
      simp only [pr_zt]
      simpa using ((hasDerivAt_id t).mul_const ((gf b (simpleRoot j) : ℝ) : ℂ)).const_add ((gf b x₀ : ℝ) : ℂ)
    have h5 : pr M b (zt x₀ j t) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos h1) (h2 t ht))
    refine ((hasDerivAt_const t c).div h4 h5).congr_deriv ?_
    rw [zero_mul, zero_sub]
  refine SC.of_deriv hs (c' := ‖c‖ / (gf b x₀ / 2)) (c := ‖c * ((gf b (simpleRoot j) : ℝ) : ℂ)‖ / (gf b x₀ / 2) ^ 2) (by positivity) hρ.one h3 (fun t ht => ?_) (fun t ht => ?_)
  · rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (pow_le_pow_left₀ (by positivity) (h2 t ht) 2)
  · rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (h2 t ht)

end Slic

end CLHREAL

end

section

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open Ray

section Tur

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {U : Set (B → ℂ)}

/-- two solutions on a convex set that agree on an open set around one point agree -/
theorem sol_eqOn (hc : Convex ℝ U) {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ U, IsSol cs χ f z) (hg : ∀ z ∈ U, IsSol cs χ g z) {V : Set (B → ℂ)} (hV : IsOpen V) {z₀ : B → ℂ} (h0 : z₀ ∈ U) (h1 : z₀ ∈ V)
    (h : ∀ z ∈ V, z ∈ U → f z = g z) (hU : IsOpen U) : Set.EqOn f g U := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hf z hz).1) (fun z hz => (hg z hz).1) hc.isPreconnected h0 ?_
  filter_upwards [hV.mem_nhds h1, hU.mem_nhds h0] with z h2 h3 using h z h2 h3

/-- a solution on an open convex set `V` continues to a convex set `U` without mirror points that meets `V` -/
theorem sol_ext (hM : IsIrreducible M) (hU : IsOpen U) (hc : Convex ℝ U) (hm : CLSOL.NoMirror cs U) {V : Set (B → ℂ)} (hV : IsOpen V) (hcV : Convex ℝ V) {z₀ : B → ℂ} (h0 : z₀ ∈ U) (h1 : z₀ ∈ V)
    {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ V, IsSol cs χ f z) : ∃ F, (∀ z ∈ U, IsSol cs χ F z) ∧ ∀ z ∈ V, z ∈ U → F z = f z := by
  obtain ⟨F, ⟨h2, h3⟩, -⟩ := CLSOL.germ_ex cs χ hM hU hc hm h0 (hf z₀ h1)
  refine ⟨F, h2.1, fun z hz hz' => ?_⟩
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := V ∩ U) (fun z hz => (h2.1 z hz.2).1) (fun z hz => (hf z hz.1).1) (hcV.inter hc).isPreconnected ⟨h1, h0⟩ h3 ⟨hz, hz'⟩

/-- the preimage of `U` under `g` -/
def pre (cs : CoxeterSystem M W) (g : W) (U : Set (B → ℂ)) : Set (B → ℂ) := {z | wC cs g z ∈ U}

theorem isOpen_pre (g : W) (hU : IsOpen U) : IsOpen (pre cs g U) := hU.preimage (wC cs g).continuous

theorem convex_pre (g : W) (hU : Convex ℝ U) : Convex ℝ (pre cs g U) := hU.linear_preimage ((wC cs g).toLinearMap.restrictScalars ℝ)

theorem noM_pre (g : W) (hU : CLSOL.NoMirror cs U) : CLSOL.NoMirror cs (pre cs g U) := (noM_iff cs).2 fun z hz b hb h => by
  have h1 := pb_mem cs (F16.Glue.geometricRepresentation_mem_roots cs g ((mem_PR cs).1 hb).1)
  refine (noM_iff cs).1 hU _ hz _ h1 ?_
  have h2 : pr M (σ g b) (wC cs g z) = 0 := by rw [pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply, h]
  rcases pb_or (σ g b) with h3 | h3
  · rw [h3, h2]
  · rw [h3, pr_neg, h2, neg_zero]

theorem sol_pre (g : W) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ U, IsSol cs χ f z) : ∀ z ∈ pre cs g U, IsSol cs χ (fun z => f (wC cs g z)) z := fun z hz => sol_act cs χ g (hf _ hz)

variable {s : ℝ} (hs : s = 1 ∨ s = -1) {j : B}

include hs

theorem ss_pos : 0 < s * s := by rcases hs with rfl | rfl <;> norm_num

variable {r : B →₀ ℝ} (hr : ∀ i : B, F16.CoxeterMatrix.geometricForm M (simpleRoot i) r = (1 : ℝ))

include hr

theorem pt_tube (y : B →₀ ℝ) : ptt r y ∈ Tb := fun i => by rw [ptt_re, hr]; exact one_pos

theorem pt_Dj : ptt r (s • r) ∈ Dj cs s j := by
  rw [mem_Dj]
  refine ⟨fun b hb _ => ?_, ?_⟩
  · rw [ptt_re]; exact gf_pos cs hb fun i => by rw [hr]; exact one_pos
  · rw [ptt_im, map_smul, hr, smul_eq_mul, mul_one]; exact ss_pos hs

theorem pt_pre : ptt r (s • σ (cs.simple j) r) ∈ pre cs (cs.simple j) (Dj cs s j) := by
  show wC cs (cs.simple j) _ ∈ Dj cs s j
  rw [wC_ptt, mem_Dj]
  refine ⟨fun b hb hne => ?_, ?_⟩
  · rw [ptt_re, gf_act, cs.inv_simple]; exact gf_pos cs (sj_PR cs j hb hne) fun i => by rw [hr]; exact one_pos
  · rw [ptt_im, map_smul, map_smul, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply, hr, smul_eq_mul, mul_one]; exact ss_pos hs

omit hr

include cs in
/-- **the half turn exists** -/
theorem turn_ex (hM : IsIrreducible M) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSol cs χ f z) : ∃ g, (∀ z ∈ Tb, IsSol cs χ g z) ∧ IsTurn cs χ s j f g := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2⟩ := sol_ext cs χ hM (isOpen_Dj cs s j) (convex_Dj cs s j) (noM_Dj cs s j) OBEDGE.isOpen_tube OBEDGE.convex_tube (pt_Dj cs hs hr) (pt_tube hs hr _) hf
  obtain ⟨g, h3, h4⟩ := sol_ext cs χ hM OBEDGE.isOpen_tube OBEDGE.convex_tube (OBEDGE.noMirror_tube cs) (isOpen_pre cs (cs.simple j) (isOpen_Dj cs s j)) (convex_pre cs (cs.simple j) (convex_Dj cs s j))
    (pt_tube hs hr _) (pt_pre cs hs hr) (sol_pre cs χ (cs.simple j) h1)
  refine ⟨g, h3, F, h1, fun z hz hz' => h2 z hz hz', fun z hz hz' => ?_⟩
  rw [wa_eq] at hz' ⊢
  exact h4 z hz' hz

/-- the half turn is unique -/
theorem turn_uniq {f g g' : (B → ℂ) → ℂ} (h : IsTurn cs χ s j f g) (h' : IsTurn cs χ s j f g') : ∀ z ∈ Tb, wa cs (cs.simple j) z ∈ Dj cs s j → g z = g' z := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  intro z hz hz'
  rw [h3 z hz hz', h3' z hz hz']
  exact sol_eqOn cs χ (convex_Dj cs s j) h1 h1' OBEDGE.isOpen_tube (pt_Dj cs hs hr) (pt_tube hs hr _) (fun w hw hw' => by rw [h2 w hw hw', h2' w hw hw']) (isOpen_Dj cs s j) hz'

/-- two half turns that are solutions on the tube agree on the tube -/
theorem turn_uniq' {f g g' : (B → ℂ) → ℂ} (hg : ∀ z ∈ Tb, IsSol cs χ g z) (hg' : ∀ z ∈ Tb, IsSol cs χ g' z) (h : IsTurn cs χ s j f g) (h' : IsTurn cs χ s j f g') : ∀ z ∈ Tb, g z = g' z := by
  obtain ⟨r, hr⟩ := rho_ex cs
  refine sol_eqOn cs χ OBEDGE.convex_tube hg hg' (isOpen_pre cs (cs.simple j) (isOpen_Dj cs s j)) (pt_tube hs hr _) (pt_pre cs hs hr) (fun z hz hz' => ?_) OBEDGE.isOpen_tube
  exact turn_uniq cs χ hs h h' z hz' (by rw [wa_eq]; exact hz)

omit hs

/-- half turns and linear combinations -/
theorem turn_sum {ι : Type} (J : Finset ι) {f g : ι → (B → ℂ) → ℂ} (h : ∀ i, IsTurn cs χ s j (f i) (g i)) (c : ι → ℂ) : IsTurn cs χ s j (fun z => ∑ i ∈ J, c i * f i z) (fun z => ∑ i ∈ J, c i * g i z) := by
  choose F h1 h2 h3 using h
  exact ⟨fun z => ∑ i ∈ J, c i * F i z, fun z hz => sol_sum cs χ J (fun i => h1 i z hz) c, fun z hz hz' => Finset.sum_congr rfl fun i _ => by rw [h2 i z hz hz'],
    fun z hz hz' => Finset.sum_congr rfl fun i _ => by rw [h3 i z hz hz']⟩

theorem turn_congr {f f' g g' : (B → ℂ) → ℂ} (h : IsTurn cs χ s j f g) (hf : ∀ z ∈ Tb, f' z = f z) (hg : ∀ z ∈ Tb, g' z = g z) : IsTurn cs χ s j f' g' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, fun z hz hz' => by rw [h2 z hz hz', hf z hz], fun z hz hz' => by rw [hg z hz, h3 z hz hz']⟩

variable {x₀ : B →₀ ℝ} {ρ : ℝ}

theorem zt_tube (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {t : ℂ} (ht : ‖t‖ ≤ ρ) (h0 : 0 < t.re) : zt x₀ j t ∈ Tb := fun i => by
  by_cases hi : i = j
  · rw [hi, pr_zt_self hw]; exact h0
  · refine lt_of_lt_of_le (half_pos (hw.pos i hi)) (re_low cs hw hρ ht (simple_PR cs i) fun h => hi ?_)
    exact Finsupp.single_left_injective one_ne_zero h

theorem zt_Dj (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {t : ℂ} (ht : ‖t‖ ≤ ρ) (h0 : 0 < s * t.im) : zt x₀ j t ∈ Dj cs s j := by
  rw [mem_Dj, pr_zt_self hw]
  exact ⟨fun b hb hne => lt_of_lt_of_le (half_pos (wall_pos cs hw hb hne)) (re_low cs hw hρ ht hb hne), h0⟩

include hs in
/-- **the solution on the slice**: one function `H` that is a solution at all points of the punctured half disc, equal to `f` for `t > 0` and to `g ∘ s_j` for `t < 0` -/
theorem turn_slice (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSol cs χ f z) (hg : ∀ z ∈ Tb, IsSol cs χ g z) (h : IsTurn cs χ s j f g) :
    ∃ H : (B → ℂ) → ℂ, (∀ t ∈ HD s ρ, IsSol cs χ H (zt x₀ j t)) ∧ (∀ z ∈ Tb, H =ᶠ[𝓝 z] f) ∧ ∀ z ∈ Tb, H =ᶠ[𝓝 (wC cs (cs.simple j) z)] fun z => g (wC cs (cs.simple j) z) := by
  classical
  obtain ⟨F, h1, h2, h3⟩ := h
  let H : (B → ℂ) → ℂ := fun z => if z ∈ Tb then f z else if z ∈ Dj cs s j then F z else g (wC cs (cs.simple j) z)
  have e1 : ∀ z ∈ Tb, H z = f z := fun z hz => ite_eq_left hz
  have e2 : ∀ z ∈ Dj cs s j, H z = F z := fun z hz => by
    by_cases h4 : z ∈ Tb
    · rw [e1 z h4, h2 z h4 hz]
    · show ite _ _ _ = _
      rw [ite_eq_right h4, ite_eq_left hz]
  have e3 : ∀ z ∈ pre cs (cs.simple j) Tb, H z = g (wC cs (cs.simple j) z) := fun z hz => by
    have h4 : z ∉ Tb := fun h4 => by
      have h5 := h4 j
      have h6 : 0 < (pr M (simpleRoot j) (wC cs (cs.simple j) z)).re := hz j
      rw [pr_sj_self, Complex.neg_re] at h6; linarith
    by_cases h5 : z ∈ Dj cs s j
    · rw [e2 z h5, h3 _ hz (by rw [wa_eq, wC_sj]; exact h5), wa_eq, wC_sj]
    · show ite _ _ _ = _
      rw [ite_eq_right h4, ite_eq_right h5]
  have n1 : ∀ z ∈ Tb, H =ᶠ[𝓝 z] f := fun z hz => by filter_upwards [OBEDGE.isOpen_tube.mem_nhds hz] with y hy using e1 y hy
  have n2 : ∀ z ∈ Dj cs s j, H =ᶠ[𝓝 z] F := fun z hz => by filter_upwards [(isOpen_Dj cs s j).mem_nhds hz] with y hy using e2 y hy
  have n3 : ∀ z ∈ pre cs (cs.simple j) Tb, H =ᶠ[𝓝 z] fun z => g (wC cs (cs.simple j) z) := fun z hz => by
    filter_upwards [(isOpen_pre cs (cs.simple j) OBEDGE.isOpen_tube).mem_nhds hz] with y hy using e3 y hy
  refine ⟨H, fun t ht => ?_, n1, fun z hz => n3 _ (by show wC cs (cs.simple j) (wC cs (cs.simple j) z) ∈ Tb; rw [wC_sj]; exact hz)⟩
  by_cases h4 : 0 < s * t.im
  · have h5 := zt_Dj cs hw hρ ht.2.1 h4
    exact CLSOL.isSol_congr cs χ (n2 _ h5).symm (h1 _ h5)
  · have h5 : t.im = 0 := by
      have h6 : s * t.im = 0 := le_antisymm (not_lt.1 h4) ht.2.2
      rcases mul_eq_zero.1 h6 with h7 | h7
      · exfalso; rcases hs with rfl | rfl <;> norm_num at h7
      · exact h7
    have h6 : t.re ≠ 0 := fun h6 => HD_ne ht (Complex.ext h6 h5)
    rcases lt_or_gt_of_ne h6 with h7 | h7
    · have h8 : wC cs (cs.simple j) (zt x₀ j t) ∈ Tb := by
        rw [zt_refl cs hw]; exact zt_tube cs hw hρ (by rw [norm_neg]; exact ht.2.1) (by rw [Complex.neg_re]; linarith)
      exact CLSOL.isSol_congr cs χ (n3 _ h8).symm (sol_act cs χ _ (hg _ h8))
    · have h8 := zt_tube cs hw hρ ht.2.1 h7
      exact CLSOL.isSol_congr cs χ (n1 _ h8).symm (hf _ h8)

include hs in
/-- **the jump of the normal derivative at an open wall, and the continuity of the values** -/
theorem turn_jump (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSol cs χ f z) (hg : ∀ z ∈ Tb, IsSol cs χ g z) (h : IsTurn cs χ s j f g) :
    ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ ρ →
      ‖fderiv ℂ g (zt x₀ j r) (cv (simpleRoot j)) / r - fderiv ℂ f (zt x₀ j r) (cv (simpleRoot j)) / r - s * Complex.I * Real.pi * Sf cs x₀ j f r‖ ≤ C * Real.sqrt r ∧
      ‖g (zt x₀ j r) - f (zt x₀ j r)‖ ≤ C * r := by
  obtain ⟨H, h1, h2, h3⟩ := turn_slice cs χ hs hw hρ hf hg h
  obtain ⟨K, hK, hS⟩ := slice (s := s) cs χ hw hρ
  have S := hS H h1
  obtain ⟨C, hC0, hC⟩ := S.jump hs (Sf_SC cs χ hw hρ hs h1)
  obtain ⟨D, hD0, hD⟩ := S.bdd hK hρ.pos
  refine ⟨C + D * Real.pi, by positivity, fun r h0 hr => ?_⟩
  have ht : zt x₀ j (r : ℂ) ∈ Tb := zt_tube cs hw hρ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact hr) (by simpa using h0)
  have hm : wC cs (cs.simple j) (zt x₀ j (r : ℂ)) = zt x₀ j (-(r : ℂ)) := zt_refl cs hw _
  have e1 : fderiv ℂ H (zt x₀ j r) = fderiv ℂ f (zt x₀ j r) := (h2 _ ht).fderiv_eq
  have e2 : fderiv ℂ H (zt x₀ j (-(r : ℂ))) (cv (simpleRoot j)) = -fderiv ℂ g (zt x₀ j r) (cv (simpleRoot j)) := by
    have h5 := h3 _ ht
    rw [hm] at h5
    have h6 : wC cs (cs.simple j) (zt x₀ j (-(r : ℂ))) = zt x₀ j r := by rw [zt_refl cs hw, neg_neg]
    have h7 : HasFDerivAt (fun z => g (wC cs (cs.simple j) z)) ((fderiv ℂ g (zt x₀ j r)).comp (wC cs (cs.simple j))) (zt x₀ j (-(r : ℂ))) := by
      have h8 : HasFDerivAt g (fderiv ℂ g (zt x₀ j r)) (wC cs (cs.simple j) (zt x₀ j (-(r : ℂ)))) := by rw [h6]; exact (hg _ ht).1.differentiableAt.hasFDerivAt
      exact h8.comp _ (wC cs (cs.simple j)).hasFDerivAt
    rw [h5.fderiv_eq, h7.fderiv, ContinuousLinearMap.comp_apply, wC_cv, F16.Glue.geometricRepresentation_simple_simpleRoot, cv_neg, map_neg]
  constructor
  · have h4 := hC r h0 hr
    have e3 : Sf cs x₀ j H r = Sf cs x₀ j f r := by unfold Sf; rw [e1]
    rw [e1, e2, e3, neg_div_neg_eq] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  · have h4 := arc_diff hs h0 hr (f := fun t => H (zt x₀ j t)) (fun t ht => fun_d cs χ (h1 t ht)) (fun t ht => (hD t ht).1) (θ := Real.pi) ⟨Real.pi_pos.le, le_rfl⟩
    rw [arc_pi hs] at h4
    have e4 : H (zt x₀ j (-(r : ℂ))) = g (zt x₀ j r) := by
      have h5 := (h3 _ ht).eq_of_nhds
      rw [hm] at h5
      rw [h5, zt_refl cs hw, neg_neg]
    rw [e4, (h2 _ ht).eq_of_nhds] at h4
    calc _ ≤ D * r * Real.pi := h4
      _ ≤ _ := by nlinarith [mul_nonneg hC0 h0.le]

end Tur

end CLHREAL

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open Ray OBEDGE.Abs

section Wal

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- on the real chamber the gradient of a solution with real values is the real gradient -/
theorem real_grad {f : (B → ℂ) → ℂ} {q : (B → ℝ) → ℝ} (hf : ∀ z ∈ Tb, IsSol cs χ f z) (ho : IsOpen (oCh M)) (hq : ∀ x ∈ oCh M, f (re2c x) = ((q x : ℝ) : ℂ)) (hqd : ∀ x ∈ oCh M, DifferentiableAt ℝ q x)
    {x : B → ℝ} (hx : x ∈ oCh M) (v : B →₀ ℝ) : fderiv ℂ f (re2c x) (cv v) = ((fderiv ℝ q x v : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun x => f (re2c x)) (((fderiv ℂ f (re2c x)).restrictScalars ℝ).comp (RC B)) x := by
    have h2 : HasFDerivAt f ((fderiv ℂ f (re2c x)).restrictScalars ℝ) (RC B x) := ((hf _ (re2c_tube.2 hx)).1.differentiableAt.hasFDerivAt).restrictScalars ℝ
    exact h2.comp x (RC B).hasFDerivAt
  have h3 : HasFDerivAt (fun x => ((q x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ q x)) x := Complex.ofRealCLM.hasFDerivAt.comp x (hqd x hx).hasFDerivAt
  have h4 : (fun x => f (re2c x)) =ᶠ[𝓝 x] fun x => ((q x : ℝ) : ℂ) := by filter_upwards [ho.mem_nhds hx] with y hy using hq y hy
  have h5 := h1.unique (h3.congr_of_eventuallyEq h4)
  exact DFunLike.congr_fun h5 (v : B → ℝ)

variable {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y)

include hφ

/-- the regular sum at a real point, by the gradient in the model -/
noncomputable def SR (cs : CoxeterSystem M W) (φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B) (j : B) (x : B →₀ ℝ) (v : EV B) : ℝ :=
  ∑ b ∈ (PR cs).erase (simpleRoot j), F16.CoxeterMatrix.geometricForm M b (simpleRoot j) * F16.CoxeterMatrix.geometricForm M b (simpleRoot j) / F16.CoxeterMatrix.geometricForm M b x * ⟪v, φ b⟫

variable {x₀ : B →₀ ℝ} {j : B} {ρ : ℝ}

theorem slice_oCh (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) : ((x₀ + r • simpleRoot j : B →₀ ℝ) : B → ℝ) ∈ oCh M := by
  have h2 : zt x₀ j (r : ℂ) ∈ Tb := zt_tube cs hw hρ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1) (by simpa using h0)
  rw [zt_real] at h2
  exact re2c_tube.1 h2

variable {f : (B → ℂ) → ℂ} {q : (B → ℝ) → ℝ} (hf : ∀ z ∈ OBEDGE.tube M, IsSol cs χ f z) (hq : ∀ x ∈ oCh M, f (re2c x) = ((q x : ℝ) : ℂ)) (hqs : IsRSol cs χ q)

include hf hq hqs

theorem slice_grad (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) (v : B →₀ ℝ) :
    fderiv ℂ f (zt x₀ j r) (cv v) = ((⟪gr φ q (φ (x₀ + r • simpleRoot j)), φ v⟫ : ℝ) : ℂ) := by
  have h2 := slice_oCh cs hφ hw hρ h0 h1
  have h3 := real_grad cs hf (isOpen_oCh hφ) hq (fun x hx => (hqs.diff x hx).1) h2 v
  rw [inner_gr, Psi_symm, Psi_symm, ← h3, zt_real]; rfl

theorem Sf_real (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {r : ℝ} (h0 : 0 < r) (h1 : r ≤ ρ) :
    Sf cs x₀ j f r = ((SR cs φ j (x₀ + r • simpleRoot j) (gr φ q (φ (x₀ + r • simpleRoot j))) : ℝ) : ℂ) := by
  unfold Sf SR
  push_cast
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [slice_grad cs hφ hf hq hqs hw hρ h0 h1, pr_zt, map_add (gf b), map_smul (gf b), smul_eq_mul]
  push_cast; ring

omit hf hq

/-- **the wall data of a real solution**: the limit of the regular sum at the points of the open wall `H_j`; it is 0 if the solution is 0 on `H_j`; it is positive somewhere if the solution is 0 on another wall `H_k`,
positive elsewhere, and `α_j`, `α_k` are not orthogonal -/
theorem SR_data (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (j : B) : ∃ S : (B →₀ ℝ) → ℝ,
    (∀ x₀ ρ, IsWall M x₀ j → IsRho cs x₀ j ρ → Tendsto (fun r : ℝ => SR cs φ j (x₀ + r • simpleRoot j) (gr φ q (φ (x₀ + r • simpleRoot j)))) (𝓝[>] 0) (𝓝 (S x₀))) ∧
    ((∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q x = 0) → ∀ x₀, IsWall M x₀ j → S x₀ = 0) ∧
    ∀ k, k ≠ j → gf (simpleRoot k) (simpleRoot j) ≠ 0 → (∀ x ∈ cCh M, prR M (simpleRoot k) x = 0 → q x = 0) → (∀ x ∈ cCh M, prR M (simpleRoot k) x ≠ 0 → 0 < q x) → ∃ x₀, IsWall M x₀ j ∧ 0 < S x₀ := by
  have hF := frame cs hφ hM χ hω
  obtain ⟨G, h1, h2, h3⟩ := Sig.wall_data hF (hqs.flat cs hφ) one_pos (by positivity) j
  have hz : ∀ i, (∀ x ∈ cCh M, prR M (simpleRoot i) x = 0 → q x = 0) → ∀ x ∈ Cl (fun j => φ (simpleRoot j)), ⟪φ (simpleRoot i), x⟫ = 0 → q ((Psi φ).symm x) = 0 := fun i h0 x hx hx0 =>
    h0 _ ((mem_cCh' hφ).2 hx) (by rw [inner_symm hφ]; exact hx0)
  have hwF : ∀ x₀, IsWall M x₀ j → φ x₀ ∈ Fa (fun j => φ (simpleRoot j)) j := fun x₀ hw => ⟨by rw [hφ]; exact hw.zero, fun k hk => by rw [hφ]; exact hw.pos k hk⟩
  refine ⟨fun x₀ => SR cs φ j x₀ (G (φ x₀)), fun x₀ ρ hw hρ => ?_, fun h0 x₀ hw => ?_, fun k hk hjk h0 hp => ?_⟩
  · have h4 : Tendsto (fun r : ℝ => φ (x₀ + r • simpleRoot j)) (𝓝[>] 0) (𝓝[Ch (fun j => φ (simpleRoot j))] (φ x₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun r : ℝ => φ x₀ + r • φ (simpleRoot j) := by fun_prop
        have h4 := h3.tendsto 0
        simp only [zero_smul, add_zero] at h4
        refine (h4.mono_left nhdsWithin_le_nhds).congr fun r => ?_
        rw [map_add, map_smul]
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hρ.pos)] with r h3 h4
        have h5 := (mem_oCh hφ).1 (slice_oCh cs hφ hw hρ h3 h4)
        rwa [Psi_coe] at h5
    have h5 := (h1 _ (hwF x₀ hw)).comp h4
    unfold SR
    refine tendsto_finsetSum _ fun b hb => Tendsto.mul ?_ (h5.inner tendsto_const_nhds)
    have h6 : Tendsto (fun r : ℝ => gf b (x₀ + r • simpleRoot j)) (𝓝[>] 0) (𝓝 (gf b x₀)) := by
      have h5 : Continuous fun r : ℝ => gf b x₀ + r * gf b (simpleRoot j) := by fun_prop
      have h6 := h5.tendsto 0
      rw [zero_mul, add_zero] at h6
      refine (h6.mono_left nhdsWithin_le_nhds).congr fun r => ?_
      rw [map_add, map_smul, smul_eq_mul]
    exact tendsto_const_nhds.div h6 (wall_pos cs hw (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb)).ne'
  · show SR cs φ j x₀ (G (φ x₀)) = 0
    rw [h2 (hz j h0) _ (hwF x₀ hw)]
    unfold SR
    exact Finset.sum_eq_zero fun b _ => by rw [inner_zero_left, mul_zero]
  · have hne : (simpleRoot k : B →₀ ℝ) ≠ simpleRoot j := fun h => hk (Finsupp.single_left_injective one_ne_zero h)
    obtain ⟨y, hy, hpos⟩ := h3 k hk (hz k h0) (fun x hx hx0 => hp _ ((mem_cCh' hφ).2 hx) (by rw [inner_symm hφ]; exact hx0))
      (fun u : PL cs => gf u.1.1 (simpleRoot j) * gf u.1.1 (simpleRoot j) * (if u.1.1 = simpleRoot j then 0 else 1)) (fun u => mul_nonneg (mul_self_nonneg _) (by split_ifs <;> norm_num)) (simP cs k) rfl (by
        rw [simP_val, ite_eq_right hne, mul_one]; exact mul_self_pos.2 hjk)
    obtain ⟨x₀, rfl⟩ := φ.surjective y
    have hw : IsWall M x₀ j := ⟨by rw [← hφ]; exact hy.1, fun i hi => by rw [← hφ]; exact hy.2 i hi⟩
    refine ⟨x₀, hw, lt_of_lt_of_eq hpos ?_⟩
    have h4 : ∑ u : PL cs, gf u.1.1 (simpleRoot j) * gf u.1.1 (simpleRoot j) * (if u.1.1 = simpleRoot j then 0 else 1) / ⟪φ u.1.1, φ x₀⟫ * ⟪φ u.1.1, G (φ x₀)⟫ =
        ∑ b ∈ PR cs, gf b (simpleRoot j) * gf b (simpleRoot j) * (if b = simpleRoot j then 0 else 1) / ⟪φ b, φ x₀⟫ * ⟪φ b, G (φ x₀)⟫ :=
      (sum_PL cs fun b => gf b (simpleRoot j) * gf b (simpleRoot j) * (if b = simpleRoot j then 0 else 1) / ⟪φ b, φ x₀⟫ * ⟪φ b, G (φ x₀)⟫).symm.trans
        (sum_PR cs fun b => gf b (simpleRoot j) * gf b (simpleRoot j) * (if b = simpleRoot j then 0 else 1) / ⟪φ b, φ x₀⟫ * ⟪φ b, G (φ x₀)⟫)
    refine h4.trans ?_
    rw [← Finset.add_sum_erase _ _ (simple_PR cs j), ite_eq_left rfl, mul_zero, zero_div, zero_mul, zero_add]
    unfold SR
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hb), mul_one, hφ, real_inner_comm]

end Wal

end CLHREAL

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open Ray OBEDGE.Abs

section Nu

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- the edge basis with its real values on the closed chamber -/
structure EB (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (q : B → (B → ℝ) → ℝ) : Prop where
  bv : ∀ j, CLBOUND.BV cs χ (OBEDGE.tube M) (p j)
  rs : ∀ j, IsRSol cs χ (q j)
  val : ∀ i j, q j (ω i) = if i = j then 1 else 0
  re : ∀ j, ∀ x ∈ cCh M, p j (re2c x) = ((q j x : ℝ) : ℂ)
  wall : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x = 0 → q j x = 0
  pos : ∀ j, ∀ x ∈ cCh M, prR M (simpleRoot j) x ≠ 0 → 0 < q j x

theorem EB.ex (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ∃ p q, EB cs χ ω p q := by
  obtain ⟨p, h1, h2⟩ := CLBOUND.basis_ex cs χ hM hω
  choose q h3 h4 h5 using h2
  obtain ⟨φ, hφ⟩ := ex_model cs
  exact ⟨p, q, h1, h3, fun i j => h4 j i, h5, fun j => (three_c cs hφ hM hω (h3 j) (h4 j)).1, fun j => (three_c cs hφ hM hω (h3 j) (h4 j)).2.1⟩

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem om_cCh (hω : IsFundamentalWeights M ω) (i : B) : (ω i : B → ℝ) ∈ cCh M := fun j => by
  rw [prR_coe, hω i j]; split_ifs <;> norm_num

theorem EB.edge (E : EB cs χ ω p q) (hω : IsFundamentalWeights M ω) (i j : B) : p j (cv (ω i)) = if i = j then 1 else 0 := by
  have h := E.re j _ (om_cCh hω i)
  rw [E.val] at h
  refine Eq.trans h ?_
  split_ifs <;> simp

/-- **the half turn adds a multiple of `p_j`** -/
theorem turn_num (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {s : ℝ} (hs : s = 1 ∨ s = -1) {j : B} {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSol cs χ f z)
    (hg : ∀ z ∈ Tb, IsSol cs χ g z) (h : IsTurn cs χ s j f g) : ∃ c : ℂ, ∀ z ∈ Tb, g z = f z + c * p j z := by
  obtain ⟨F, hF, hFe⟩ := CLBOUND.BV.ex cs χ (CLBOUND.good_tube cs χ hM) (f := fun z => 1 * g z + (-1) * f z) fun z hz => (CLSOL.isSol_lin cs χ (hg z hz) (hf z hz) 1 (-1)).1
  have w0 : ∀ x₀, IsWall M x₀ j → F (cv x₀) = 0 := fun x₀ hw => by
    obtain ⟨ρ, h0, h1, h2⟩ := ex_rho cs hw
    have hρ : IsRho cs x₀ j ρ := ⟨h0, h1, h2⟩
    obtain ⟨C, hC, hj⟩ := turn_jump cs χ hs hw hρ hf hg h
    have hx : (x₀ : B → ℝ) ∈ cCh M := fun i => by
      rw [prR_coe]
      by_cases hi : i = j
      · rw [hi, hw.zero]
      · exact (hw.pos i hi).le
    have t1 : Tendsto (fun r : ℝ => zt x₀ j r) (𝓝[>] 0) (𝓝[closure Tb] (cv x₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun r : ℝ => zt x₀ j r := by unfold zt; fun_prop
        have h4 := h3.tendsto 0
        have h5 : zt x₀ j ((0 : ℝ) : ℂ) = cv x₀ := by simp [zt]
        rw [h5] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h0)] with r h3 h4
        have h5 : (0 : ℝ) < r := h3
        exact subset_closure (zt_tube cs hw hρ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5]; exact h4) (by simpa using h5))
    have t2 := (hF.2 _ (CLBOUND.re2c_cl cs χ hM hx)).tendsto.comp t1
    have t3 : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun r : ℝ => C * r := by fun_prop
      have h4 := h3.tendsto 0
      rw [mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have t4 : Tendsto (F ∘ fun r : ℝ => zt x₀ j r) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ t3
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h0)] with r h3 h4
      have h5 : (0 : ℝ) < r := h3
      have h6 := zt_tube cs hw hρ (t := r) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5]; exact h4) (by simpa using h5)
      show ‖F (zt x₀ j r)‖ ≤ _
      rw [hFe h6]
      have h7 := (hj r h5 h4).2
      have h8 : 1 * g (zt x₀ j r) + (-1) * f (zt x₀ j r) = g (zt x₀ j r) - f (zt x₀ j r) := by ring
      show ‖1 * g (zt x₀ j r) + (-1) * f (zt x₀ j r)‖ ≤ _
      rw [h8]; exact h7
    exact tendsto_nhds_unique t2 t4
  have w1 : ∀ i, i ≠ j → F (cv (ω i)) = 0 := fun i hi => by
    obtain ⟨r, hr⟩ := rho_ex cs
    have hx : ∀ t : ℝ, 0 < t → IsWall M (ω i + t • (r - ω j)) j := fun t ht => ⟨by
      rw [map_add, map_smul, map_sub, hr, hω i j, hω j j, ite_eq_right (Ne.symm hi), ite_eq_left rfl]; simp, fun k hk => by
      rw [map_add, map_smul, map_sub, hr, hω i k, hω j k, ite_eq_right hk, sub_zero, smul_eq_mul, mul_one]; split_ifs <;> linarith⟩
    have t1 : Tendsto (fun t : ℝ => (cv (ω i + t • (r - ω j)) : B → ℂ)) (𝓝[>] 0) (𝓝[closure Tb] (cv (ω i))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : Continuous fun t : ℝ => (cv (ω i) + (t : ℂ) • cv (r - ω j) : B → ℂ) := by fun_prop
        have h4 := h3.tendsto 0
        simp only [Complex.ofReal_zero, zero_smul, add_zero] at h4
        refine (h4.mono_left nhdsWithin_le_nhds).congr fun t => ?_
        rw [cv_add, cv_smul]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        refine CLBOUND.re2c_cl cs χ hM (x := ((ω i + t • (r - ω j) : B →₀ ℝ) : B → ℝ)) fun k => ?_
        rw [prR_coe]
        by_cases hk : k = j
        · rw [hk, (hx t ht).zero]
        · exact ((hx t ht).pos k hk).le
    have t2 := (hF.2 _ (CLBOUND.re2c_cl cs χ hM (om_cCh hω i))).tendsto.comp t1
    refine tendsto_nhds_unique t2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht using (w0 _ (hx t ht)).symm
  refine ⟨F (cv (ω j)), fun z hz => ?_⟩
  have h1 := CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) hF z (subset_closure hz)
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [w1 i hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), hFe hz] at h1
  have h2 : 1 * g z + (-1) * f z = F (cv (ω j)) * p j z := h1
  linear_combination h2

/-- the normal derivative of `p_j` over the distance to the wall -/
noncomputable def NR (φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B) (q : B → (B → ℝ) → ℝ) (j : B) (x₀ : B →₀ ℝ) (r : ℝ) : ℝ := ⟪gr φ (q j) (φ (x₀ + r • simpleRoot j)), φ (simpleRoot j)⟫ / r

variable {φ : (B →₀ ℝ) ≃ₗ[ℝ] EV B} (hφ : ∀ x y, ⟪φ x, φ y⟫ = F16.CoxeterMatrix.geometricForm M x y)

include hφ

/-- **the jump formula in the limit** -/
theorem jump_lim (E : EB cs χ ω p q) {s : ℝ} (hs : s = 1 ∨ s = -1) {j k : B} {g : (B → ℂ) → ℂ} (hg : ∀ z ∈ Tb, IsSol cs χ g z) (h : IsTurn cs χ s j (p k) g) {c : ℂ} (hc : ∀ z ∈ Tb, g z = p k z + c * p j z)
    {x₀ : B →₀ ℝ} (hw : IsWall M x₀ j) {S : ℝ}
    (hS : ∀ ρ, IsRho cs x₀ j ρ → Tendsto (fun r : ℝ => SR cs φ j (x₀ + r • simpleRoot j) (gr φ (q k) (φ (x₀ + r • simpleRoot j)))) (𝓝[>] 0) (𝓝 S)) :
    Tendsto (fun r : ℝ => c * ((NR φ q j x₀ r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (s * Complex.I * Real.pi * S)) := by
  obtain ⟨ρ, h0, h1, h2⟩ := ex_rho cs hw
  have hρ : IsRho cs x₀ j ρ := ⟨h0, h1, h2⟩
  obtain ⟨C, hC, hj⟩ := turn_jump cs χ hs hw hρ (E.bv k).1 hg h
  have hcl : ∀ i, ∀ x ∈ oCh M, p i (re2c x) = ((q i x : ℝ) : ℂ) := fun i x hx => E.re i x fun l => (hx l).le
  have t1 : Tendsto (fun r : ℝ => (s * Complex.I * Real.pi * ((SR cs φ j (x₀ + r • simpleRoot j) (gr φ (q k) (φ (x₀ + r • simpleRoot j))) : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (s * Complex.I * Real.pi * S)) :=
    ((Complex.continuous_ofReal.tendsto S).comp (hS ρ hρ)).const_mul _
  have t3 : Tendsto (fun r : ℝ => C * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun r : ℝ => C * Real.sqrt r := by fun_prop
    have h4 := h3.tendsto 0
    rw [Real.sqrt_zero, mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun r : ℝ => c * ((NR φ q j x₀ r : ℝ) : ℂ) - s * Complex.I * Real.pi * ((SR cs φ j (x₀ + r • simpleRoot j) (gr φ (q k) (φ (x₀ + r • simpleRoot j))) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ t3
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h0)] with r h3 h4
    have h5 : (0 : ℝ) < r := h3
    have hz := zt_tube cs hw hρ (t := r) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5]; exact h4) (by simpa using h5)
    have h6 := (hj r h5 h4).1
    have h7 : fderiv ℂ g (zt x₀ j r) = fderiv ℂ (p k) (zt x₀ j r) + c • fderiv ℂ (p j) (zt x₀ j r) := by
      have e1 : g =ᶠ[𝓝 (zt x₀ j r)] fun z => p k z + c * p j z := by filter_upwards [isOpen_tube.mem_nhds hz] with y hy using hc y hy
      rw [e1.fderiv_eq]
      exact (((E.bv k).1 _ hz).1.differentiableAt.hasFDerivAt.add (((E.bv j).1 _ hz).1.differentiableAt.hasFDerivAt.const_mul c)).fderiv
    rw [h7, Sf_real cs hφ (E.bv k).1 (hcl k) (E.rs k) hw hρ h5 h4] at h6
    have h8 := slice_grad cs hφ (E.bv j).1 (hcl j) (E.rs j) hw hρ h5 h4 (simpleRoot j)
    have h9 : (fderiv ℂ (p k) (zt x₀ j r) + c • fderiv ℂ (p j) (zt x₀ j r)) (cv (simpleRoot j)) / r - fderiv ℂ (p k) (zt x₀ j r) (cv (simpleRoot j)) / r = c * ((NR φ q j x₀ r : ℝ) : ℂ) := by
      rw [add_apply, smul_apply, h8, smul_eq_mul, NR]; push_cast; ring
    rwa [h9] at h6
  have t4 := t2.add t1
  rw [zero_add] at t4
  exact t4.congr fun r => by ring

/-- the normal derivative of `p_j` over the distance has a positive limit, if one half turn is not trivial -/
theorem NR_pos (hM : IsIrreducible M) (E : EB cs χ ω p q) {j : B} {x₀ : B →₀ ℝ} (hw : IsWall M x₀ j) {c : ℂ} {S : ℝ} (hS : 0 < S)
    (h : Tendsto (fun r : ℝ => c * ((NR φ q j x₀ r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (((1 : ℝ) : ℂ) * Complex.I * Real.pi * S))) : ∃ ν : ℝ, 0 < ν ∧ Tendsto (NR φ q j x₀) (𝓝[>] 0) (𝓝 ν) := by
  have hne : ((1 : ℝ) : ℂ) * Complex.I * Real.pi * S ≠ 0 := by
    have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    have h2 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    simp [h1, h2]
  have hc : c ≠ 0 := fun h0 => by
    rw [h0] at h
    simp only [zero_mul] at h
    exact hne (tendsto_nhds_unique h tendsto_const_nhds)
  set n0 : ℂ := c⁻¹ * (((1 : ℝ) : ℂ) * Complex.I * Real.pi * S) with hn0
  have hn : n0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hne
  have h1 : Tendsto (fun r : ℝ => ((NR φ q j x₀ r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 n0) := (h.const_mul c⁻¹).congr fun r => by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have h2 : Tendsto (NR φ q j x₀) (𝓝[>] 0) (𝓝 n0.re) := ((Complex.continuous_re.tendsto n0).comp h1).congr fun r => Complex.ofReal_re _
  have h3 : n0.im = 0 := by
    have h4 := (Complex.continuous_im.tendsto n0).comp h1
    exact tendsto_nhds_unique h4 (tendsto_const_nhds.congr fun r => by simp)
  have h4 : n0.re ≠ 0 := fun h => hn (Complex.ext h h3)
  refine ⟨n0.re, ?_, h2⟩
  by_contra hcon
  have h5 : n0.re < 0 := lt_of_le_of_ne (not_lt.1 hcon) h4
  obtain ⟨ρ, h0, h01, h02⟩ := ex_rho cs hw
  have hρ : IsRho cs x₀ j ρ := ⟨h0, h01, h02⟩
  obtain ⟨r₁, hr1, hr⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (h2.eventually (gt_mem_nhds h5))
  have hr1' : (0 : ℝ) < r₁ := hr1
  set r₂ := min r₁ ρ with hr2
  have hr20 : 0 < r₂ := lt_min hr1' h0
  have ho := isOpen_oCh (M := M) hφ
  let pth : ℝ → B → ℝ := fun r => (x₀ : B → ℝ) + r • (simpleRoot j : B →₀ ℝ)
  have hpth : ∀ r, pth r = ((x₀ + r • simpleRoot j : B →₀ ℝ) : B → ℝ) := fun r => rfl
  have hpd : ∀ r, HasDerivAt pth ((simpleRoot j : B →₀ ℝ) : B → ℝ) r := fun r =>
    (((hasDerivAt_id r).smul_const ((simpleRoot j : B →₀ ℝ) : B → ℝ)).const_add (x₀ : B → ℝ)).congr_deriv (one_smul _ _)
  have hx : (x₀ : B → ℝ) ∈ cCh M := fun i => by
    rw [prR_coe]
    by_cases hi : i = j
    · rw [hi, hw.zero]
    · exact (hw.pos i hi).le
  have hp0 : pth 0 = x₀ := by simp [pth]
  have hin : ∀ r, 0 < r → r ≤ r₂ → pth r ∈ oCh M := fun r h6 h7 => slice_oCh cs hφ hw hρ h6 (h7.trans (min_le_right _ _))
  have hd : ∀ r, 0 < r → r ≤ r₂ → HasDerivAt (fun r => q j (pth r)) (r * NR φ q j x₀ r) r := fun r h6 h7 => by
    have h8 := ((E.rs j).diff _ (hin r h6 h7)).1.hasFDerivAt.comp_hasDerivAt r (hpd r)
    refine h8.congr_deriv ?_
    rw [NR, inner_gr, Psi_symm, Psi_symm, mul_div_cancel₀ _ h6.ne']; rfl
  have hanti : AntitoneOn (fun r => q j (pth r)) (Set.Icc 0 r₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ (fun r hr' => ?_) (fun r hr' => ?_)
    · refine (E.rs j).cont.comp (fun r _ => (hpd r).continuousAt.continuousWithinAt) fun r hr' => ?_
      rcases hr'.1.eq_or_lt with h6 | h6
      · rw [← h6, hp0]; exact hx
      · exact fun i => (hin r h6 hr'.2 i).le
    · rw [interior_Icc] at hr'; exact (hd r hr'.1 hr'.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hr'
      rw [(hd r hr'.1 hr'.2.le).deriv]
      have h6 : NR φ q j x₀ r < 0 := hr ⟨hr'.1, hr'.2.le.trans (min_le_left _ _)⟩
      exact mul_nonpos_of_nonneg_of_nonpos hr'.1.le h6.le
  have h6 := hanti ⟨le_rfl, hr20.le⟩ ⟨hr20.le, le_rfl⟩ hr20.le
  simp only at h6
  rw [hp0, E.wall j _ hx (by rw [prR_coe]; exact hw.zero)] at h6
  have h7 := hin r₂ hr20 le_rfl
  exact absurd (E.pos j _ (fun i => (h7 i).le) (h7 j).ne') (not_lt.2 h6)

omit hφ

/-- in an irreducible group of rank at least 2 each node has a neighbour -/
theorem nbr (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (k : B) : ∃ i, i ≠ k ∧ gf (simpleRoot i) (simpleRoot k) ≠ 0 := by
  obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
  obtain ⟨w⟩ := hM.2.preconnected k k'
  cases w with
  | nil => exact absurd rfl hk'
  | @cons _ i _ h _ =>
    have h3 : k ≠ i ∧ M k i ≠ 2 := by
      have := h; unfold coxeterGraph at this; simpa [M.symmetric i k] using this
    refine ⟨i, h3.1.symm, fun h4 => h3.2 ?_⟩
    rw [F16.Glue.geometricForm_comm] at h4
    exact (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) k i h3.1).1 h4

/-- **HALF (a) and (d)**: the numbers `d_jk` for one `j` -/
theorem numbers (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (j : B) : ∃ d : B → ℝ, d j = 0 ∧
    (∀ k, k ≠ j → gf (simpleRoot k) (simpleRoot j) ≠ 0 → 0 < d k) ∧
    ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d k * p j z) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ k, ∃ g c, (∀ z ∈ Tb, IsSol cs χ g z) ∧ IsTurn cs χ s j (p k) g ∧ ∀ z ∈ Tb, g z = p k z + c * p j z := fun s hs k => by
    obtain ⟨g, h3, h4⟩ := turn_ex cs χ hs hM (E.bv k).1
    obtain ⟨c, hc⟩ := turn_num cs hM hω E hs (E.bv k).1 h3 h4
    exact ⟨g, c, h3, h4, hc⟩
  choose! g c hg ht hc using h1
  choose S hS1 hS2 hS3 using fun k => SR_data cs hφ (E.rs k) hM hω j
  have hL : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ k x₀, IsWall M x₀ j → Tendsto (fun r : ℝ => c s k * ((NR φ q j x₀ r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (s * Complex.I * Real.pi * S k x₀)) := fun s hs k x₀ hw =>
    jump_lim cs hφ E hs (hg s hs k) (ht s hs k) (hc s hs k) hw fun ρ hρ => hS1 k x₀ ρ hw hρ
  have hone : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hall : ∀ x₀, IsWall M x₀ j → ∀ ν : ℝ, 0 < ν → Tendsto (NR φ q j x₀) (𝓝[>] 0) (𝓝 ν) → ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ k, c s k = s * Complex.I * ((Real.pi * S k x₀ / ν : ℝ) : ℂ) := fun x₀ hw ν hν hlim s hs k => by
    have h3 := tendsto_nhds_unique (hL s hs k x₀ hw) (((Complex.continuous_ofReal.tendsto ν).comp hlim).const_mul (c s k))
    have h4 : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    push_cast
    field_simp
    linear_combination -h3
  obtain ⟨k₀, hk0, hk0'⟩ := nbr hM h2 j
  obtain ⟨x₀, hw, hpos⟩ := hS3 k₀ k₀ hk0 hk0' (E.wall k₀) (E.pos k₀)
  obtain ⟨ν, hν, hlim⟩ := NR_pos cs hφ hM E hw hpos (hL 1 hone k₀ x₀ hw)
  have h3 := hall x₀ hw ν hν hlim
  refine ⟨fun k => Real.pi * S k x₀ / ν, ?_, fun k hk hk' => ?_, fun s hs k => ?_⟩
  · show Real.pi * S j x₀ / ν = 0
    rw [hS2 j (E.wall j) x₀ hw, mul_zero, zero_div]
  · obtain ⟨x₁, hw1, hpos1⟩ := hS3 k k hk hk' (E.wall k) (E.pos k)
    obtain ⟨ν₁, hν1, hlim1⟩ := NR_pos cs hφ hM E hw1 hpos1 (hL 1 hone k x₁ hw1)
    have h4 := hall x₁ hw1 ν₁ hν1 hlim1 1 hone k
    rw [h3 1 hone k] at h4
    have h5 : ((Real.pi * S k x₀ / ν : ℝ) : ℂ) = ((Real.pi * S k x₁ / ν₁ : ℝ) : ℂ) := mul_left_cancel₀ (by simp : ((1 : ℝ) : ℂ) * Complex.I ≠ 0) h4
    have h6 : Real.pi * S k x₀ / ν = Real.pi * S k x₁ / ν₁ := by exact_mod_cast h5
    show 0 < Real.pi * S k x₀ / ν
    rw [h6]; have := Real.pi_pos; positivity
  · refine turn_congr cs χ (ht s hs k) (fun z _ => rfl) fun z hz => ?_
    rw [hc s hs k z hz, h3 s hs k]

end Nu

end CLHREAL

end

section

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

section Bra

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- `g` is the continuation of `f` from the tube `C + iV` through `V + iC` to the tube `w(C + iV)`, moved back by `w` -/
def Via (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) (f g : (B → ℂ) → ℂ) : Prop :=
  ∃ F : (B → ℂ) → ℂ, (∀ z ∈ Up M, IsSol cs χ F z) ∧ (∀ z ∈ OBEDGE.tube M, z ∈ Up M → F z = f z) ∧ ∀ z ∈ OBEDGE.tube M, wC cs w z ∈ Up M → g z = F (wC cs w z)

variable {f g g' : (B → ℂ) → ℂ}

theorem ptt_tube {r : B →₀ ℝ} (hr : ∀ i, gf (simpleRoot i) r = 1) (y : B →₀ ℝ) : ptt r y ∈ Tb := fun i => by rw [ptt_re, hr]; exact one_pos

theorem ptt_Up {r : B →₀ ℝ} (hr : ∀ i, gf (simpleRoot i) r = 1) (w : W) (x : B →₀ ℝ) : wC cs w (ptt x (σ w⁻¹ r)) ∈ Up M := fun i => by
  rw [wC_ptt, ptt_im, F16.Glue.geometricRepresentation_apply_inv_apply, hr]; exact one_pos

theorem via_ex (hM : IsIrreducible M) (w : W) (hf : ∀ z ∈ Tb, IsSol cs χ f z) : ∃ g, (∀ z ∈ Tb, IsSol cs χ g z) ∧ Via cs χ w f g := by
  obtain ⟨r, hr⟩ := rho_ex cs
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  obtain ⟨F, h1, h2⟩ := sol_ext cs χ hM isOpen_Up convex_Up (noM_Up cs) isOpen_tube convex_tube h0 (ptt_tube hr r) hf
  obtain ⟨g, h3, h4⟩ := sol_ext cs χ hM isOpen_tube convex_tube (noMirror_tube cs) (isOpen_pre cs w isOpen_Up) (convex_pre cs w convex_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (sol_pre cs χ w h1)
  exact ⟨g, h3, F, h1, h2, fun z hz hz' => h4 z hz' hz⟩

theorem via_uniq {w : W} (hg : ∀ z ∈ Tb, IsSol cs χ g z) (hg' : ∀ z ∈ Tb, IsSol cs χ g' z) (h : Via cs χ w f g) (h' : Via cs χ w f g') : ∀ z ∈ Tb, g z = g' z := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  have h4 := sol_eqOn cs χ convex_Up h1 h1' isOpen_tube h0 (ptt_tube hr r) (fun z hz hz' => by rw [h2 z hz hz', h2' z hz hz']) isOpen_Up
  exact sol_eqOn cs χ convex_tube hg hg' (isOpen_pre cs w isOpen_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (fun z hz hz' => by rw [h3 z hz' hz, h3' z hz' hz, h4 hz]) isOpen_tube

theorem via_one (hM : IsIrreducible M) (hf : ∀ z ∈ Tb, IsSol cs χ f z) : Via cs χ 1 f f := by
  obtain ⟨g, hg, F, h1, h2, h3⟩ := via_ex cs hM 1 hf
  exact ⟨F, h1, h2, fun z hz hz' => by rw [wC_one] at hz' ⊢; exact (h2 z hz hz').symm⟩

/-- **one step**: if `w α_k` is a positive root, the continuation to `w s_k (C + iV)` is the continuation to `w(C + iV)` followed by the half turn through `D_k^+` -/
theorem via_step {w : W} {k : B} (hpos : σ w (simpleRoot k) ∈ PR cs) (hg : ∀ z ∈ Tb, IsSol cs χ g z) (hg' : ∀ z ∈ Tb, IsSol cs χ g' z) (h : Via cs χ w f g) (h' : IsTurn cs χ 1 k g g') :
    Via cs χ (w * cs.simple k) f g' := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨G, h4, h5, h6⟩ := h'
  have him : 0 < (1 : ℝ) * (gf (simpleRoot k) (σ w⁻¹ r)) := by
    rw [one_mul, gf_act, inv_inv]; exact gf_pos cs hpos fun i => by rw [hr]; exact one_pos
  have p1 : ptt r (σ w⁻¹ r) ∈ Dj cs 1 k := by
    rw [mem_Dj, ptt_im]
    exact ⟨fun b hb _ => by rw [ptt_re]; exact gf_pos cs hb fun i => by rw [hr]; exact one_pos, him⟩
  have e1 : Set.EqOn G (fun z => F (wC cs w z)) (Dj cs 1 k ∩ pre cs w (Up M)) :=
    sol_eqOn cs χ ((convex_Dj cs 1 k).inter (convex_pre cs w convex_Up)) (fun z hz => h4 z hz.1) (fun z hz => sol_pre cs χ w h1 z hz.2) isOpen_tube ⟨p1, ptt_Up cs hr w r⟩ (ptt_tube hr _)
      (fun z hz hz' => by rw [h5 z hz hz'.1]; exact h3 z hz hz'.2) ((isOpen_Dj cs 1 k).inter (isOpen_pre cs w isOpen_Up))
  have hinv : σ (cs.simple k) (σ (w * cs.simple k)⁻¹ r) = σ w⁻¹ r := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have p2 : ptt r (σ (w * cs.simple k)⁻¹ r) ∈ pre cs (cs.simple k) (Dj cs 1 k) := by
    show wC cs (cs.simple k) _ ∈ Dj cs 1 k
    rw [wC_ptt, hinv, mem_Dj, ptt_im]
    refine ⟨fun b hb hne => ?_, him⟩
    rw [ptt_re, gf_act, cs.inv_simple]; exact gf_pos cs (sj_PR cs k hb hne) fun i => by rw [hr]; exact one_pos
  refine ⟨F, h1, h2, ?_⟩
  have e2 := sol_eqOn cs χ (U := Tb ∩ pre cs (w * cs.simple k) (Up M)) (f := g') (g := fun z => F (wC cs (w * cs.simple k) z)) (convex_tube.inter (convex_pre cs _ convex_Up)) (fun z hz => hg' z hz.1)
    (fun z hz => sol_pre cs χ _ h1 z hz.2) (isOpen_pre cs (cs.simple k) (isOpen_Dj cs 1 k)) ⟨ptt_tube hr _, ptt_Up cs hr _ r⟩ p2 (fun z hz hz' => by
      have h7 : wC cs (w * cs.simple k) z = wC cs w (wC cs (cs.simple k) z) := wC_mul cs _ _ _
      have h8 := h6 z hz'.1 (by rw [wa_eq]; exact hz)
      rw [wa_eq] at h8
      have h9 : wC cs (cs.simple k) z ∈ pre cs w (Up M) := by
        show wC cs w (wC cs (cs.simple k) z) ∈ Up M
        rw [← h7]; exact hz'.2
      rw [h8, h7]; exact e1 ⟨hz, h9⟩) (isOpen_tube.inter (isOpen_pre cs _ isOpen_Up))
  exact fun z hz hz' => e2 ⟨hz, hz'⟩

theorem alt_root (a b : B) (θ : ℝ) (hθ : Real.sin θ ≠ 0) (hab : gf (simpleRoot a) (simpleRoot b) = -Real.cos θ) (n : ℕ) :
    σ (cs.wordProd (CoxeterSystem.alternatingWord a b n)) (simpleRoot a) = (Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ) • simpleRoot (if Even n then a else b) + (Real.sin ((n : ℕ) * θ) / Real.sin θ) • simpleRoot (if Even n then b else a) ∧
    σ (cs.wordProd (CoxeterSystem.alternatingWord b a n)) (simpleRoot b) = (Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ) • simpleRoot (if Even n then b else a) + (Real.sin ((n : ℕ) * θ) / Real.sin θ) • simpleRoot (if Even n then a else b) := by
  have hba : gf (simpleRoot b) (simpleRoot a) = -Real.cos θ := by rw [F16.Glue.geometricForm_comm, hab]
  have hstep : ∀ (c d : B) (n : ℕ), cs.wordProd (CoxeterSystem.alternatingWord c d (n + 1)) = cs.wordProd (CoxeterSystem.alternatingWord d c n) * cs.simple d := fun c d n => by
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat]
  induction n using Nat.twoStepInduction with
  | zero => simp [CoxeterSystem.alternatingWord, div_self hθ]
  | one =>
    have h2 : Real.sin ((1 + 1 : ℕ) * θ) = 2 * Real.sin θ * Real.cos θ := by
      have e : ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ := by norm_num
      rw [e, Real.sin_two_mul]
    have h3 : ((1 : ℕ) : ℝ) * θ = θ := by simp
    rw [show (1 : ℕ) = 0 + 1 from rfl, hstep, hstep] at *
    simp only [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil, one_mul, F16.Glue.geometricRepresentation_simple_apply, hab, hba]
    rw [show (0 + 1 + 1 : ℕ) = (1 + 1 : ℕ) from rfl, h2, show (0 + 1 : ℕ) = 1 from rfl, h3, div_self hθ]
    have h4 : 2 * Real.sin θ * Real.cos θ / Real.sin θ = 2 * Real.cos θ := by field_simp
    rw [h4]
    constructor <;> simp <;> module
  | more n ih1 ih2 =>
    have hrec : Real.sin ((n + 2 + 1 : ℕ) * θ) = 2 * Real.cos θ * Real.sin ((n + 1 + 1 : ℕ) * θ) - Real.sin ((n + 1 : ℕ) * θ) := by
      have e1 : ((n + 2 + 1 : ℕ) : ℝ) * θ = (n + 1 + 1 : ℕ) * θ + θ := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℝ) * θ = (n + 1 + 1 : ℕ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
    have hrec' : Real.sin ((n + 2 : ℕ) * θ) = 2 * Real.cos θ * Real.sin ((n + 1 : ℕ) * θ) - Real.sin ((n : ℕ) * θ) := by
      have e1 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
      have e2 : ((n : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]; ring
    have key : ∀ c d : B, gf (simpleRoot d) (simpleRoot c) = -Real.cos θ → σ (cs.wordProd (CoxeterSystem.alternatingWord c d (n + 2))) (simpleRoot c) =
        (2 * Real.cos θ) • σ (cs.wordProd (CoxeterSystem.alternatingWord d c (n + 1))) (simpleRoot d) - σ (cs.wordProd (CoxeterSystem.alternatingWord c d n)) (simpleRoot c) := fun c d hcd => by
      rw [hstep c d (n + 1), F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_simple_apply, hcd, map_sub, map_smul]
      have h5 : σ (cs.wordProd (CoxeterSystem.alternatingWord d c (n + 1))) (simpleRoot c) = -σ (cs.wordProd (CoxeterSystem.alternatingWord c d n)) (simpleRoot c) := by
        rw [hstep d c n, F16.Glue.geometricRepresentation_mul_simple_simpleRoot]
      rw [h5]; module
    have hev : Even (n + 2) ↔ Even n := by simp [Nat.even_add]
    have hev1 : Even (n + 1) ↔ ¬Even n := Nat.even_add_one
    constructor
    · rw [key a b hba, ih2.2, ih1.1, hrec, hrec']
      by_cases h : Even n
      · simp only [hev, hev1, h, not_true_eq_false, if_true, if_false]; rw [sub_div, sub_div]; module
      · simp only [hev, hev1, h, not_false_eq_true, if_true, if_false]; rw [sub_div, sub_div]; module
    · rw [key b a hab, ih2.1, ih1.2, hrec, hrec']
      by_cases h : Even n
      · simp only [hev, hev1, h, not_true_eq_false, if_true, if_false]; rw [sub_div, sub_div]; module
      · simp only [hev, hev1, h, not_false_eq_true, if_true, if_false]; rw [sub_div, sub_div]; module

/-- the alternating words of length less than `m_ab` keep the next simple root positive -/
theorem alt_pos {a b : B} (hab : a ≠ b) {n : ℕ} (hn : n + 1 ≤ M a b) : σ (cs.wordProd (CoxeterSystem.alternatingWord a b n)) (simpleRoot a) ∈ PR cs := by
  have hm : 2 ≤ M a b := by
    have h1 := M.off_diagonal a b hab
    have h2 := F16.Glue.coxeterMatrix_ne_zero cs a b
    omega
  have hm0 : (0 : ℝ) < M a b := by exact_mod_cast (by omega : 0 < M a b)
  set θ := Real.pi / M a b with hθ
  have h0 : 0 < θ := div_pos Real.pi_pos hm0
  have hnn : ∀ l : ℕ, l ≤ M a b → 0 ≤ Real.sin (l * θ) := fun l hl => by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [hθ, mul_div_assoc', div_le_iff₀ hm0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) Real.pi_pos.le
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by
    rw [hθ, div_lt_iff₀ hm0]
    have : (2 : ℝ) ≤ M a b := by exact_mod_cast hm
    nlinarith [Real.pi_pos])
  have h1 := (alt_root cs a b θ hs.ne' (by rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]) n).1
  refine (mem_PR cs).2 ⟨F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs a), fun i => ?_⟩
  rw [h1, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
  have h2 : ∀ c, 0 ≤ (simpleRoot c : B →₀ ℝ) i := fun c => ((mem_PR cs).1 (simple_PR cs c)).2 i
  exact add_nonneg (mul_nonneg (div_nonneg (hnn _ hn) hs.le) (h2 _)) (mul_nonneg (div_nonneg (hnn _ (by omega)) hs.le) (h2 _))

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

/-- the solution with the coordinates `c` in the basis `p` -/
def lc (p : B → (B → ℂ) → ℂ) (c : B → ℂ) (z : B → ℂ) : ℂ := ∑ i, c i * p i z

theorem lc_sol (E : EB cs χ ω p q) (c : B → ℂ) : ∀ z ∈ Tb, IsSol cs χ (lc p c) z := (CLBOUND.BV.sum cs χ E.bv c Finset.univ).1

theorem lc_inj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {c c' : B → ℂ} (h : ∀ z ∈ Tb, lc p c z = lc p c' z) : c = c' := by
  have h1 := CLBOUND.eq_cl (CLBOUND.BV.sum cs χ E.bv c Finset.univ).2 (CLBOUND.BV.sum cs χ E.bv c' Finset.univ).2 h
  have h2 : ∀ (c : B → ℂ) i, ∑ k, c k * p k (cv (ω i)) = c i := fun c i => by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [E.edge cs hω, ite_eq_right (Ne.symm hk), mul_zero]) (fun h => absurd (Finset.mem_univ i) h), E.edge cs hω, ite_eq_left rfl, mul_one]
  funext i
  have h3 := h1 (CLBOUND.re2c_cl cs χ hM (om_cCh hω i))
  exact (h2 c i).symm.trans (h3.trans (h2 c' i))

/-- the numbers of the half turns through `D_j^+` -/
noncomputable def ph (d : B → B → ℝ) (j k : B) : ℂ := Complex.I * d j k

theorem lc_turn {d : B → B → ℝ} (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) (j : B) (c : B → ℂ) :
    IsTurn cs χ 1 j (lc p c) (lc p (Alg.Tr (ph d) j c)) := by
  refine turn_congr cs χ (turn_sum cs χ Finset.univ (fun i => ht 1 (Or.inl rfl) j i) c) (fun z _ => rfl) fun z _ => ?_
  show ∑ i, (c i + (∑ k, ph d j k * c k) * (Pi.single j 1 : B → ℂ) i) * p i z = _
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [ph]; push_cast; ring

/-- the continuation along an alternating word is the alternating product of the matrices -/
theorem via_alt (hM : IsIrreducible M) (E : EB cs χ ω p q) {d : B → B → ℝ} (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) (n : ℕ) :
    ∀ {a b : B}, a ≠ b → n ≤ M a b → ∀ c, Via cs χ (cs.wordProd (CoxeterSystem.alternatingWord a b n)) (lc p c) (lc p (Alg.alt n (Alg.Tr (ph d) a) (Alg.Tr (ph d) b) c)) := by
  induction n with
  | zero =>
    intro a b _ _ c
    simp only [CoxeterSystem.alternatingWord, CoxeterSystem.wordProd_nil]
    exact via_one cs hM (lc_sol cs E c)
  | succ n ih =>
    intro a b hab hn c
    rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat]
    have hn' : n + 1 ≤ M b a := by rw [M.symmetric]; exact hn
    exact via_step cs (alt_pos cs hab.symm hn') (lc_sol cs E _) (lc_sol cs E _) (ih hab.symm (by omega) c) (lc_turn cs ht b _)

/-- **the braid relation** -/
theorem braid (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {d : B → B → ℝ} (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z))
    {a b : B} (hab : a ≠ b) : Alg.alt (M a b) (Alg.Tr (ph d) a) (Alg.Tr (ph d) b) = Alg.alt (M a b) (Alg.Tr (ph d) b) (Alg.Tr (ph d) a) := by
  refine LinearMap.ext fun c => lc_inj cs hM hω E ?_
  have h1 := via_alt cs hM E ht (M a b) hab le_rfl c
  have h2 := via_alt cs hM E ht (M a b) hab.symm (by rw [M.symmetric]) c
  have h3 : cs.wordProd (CoxeterSystem.alternatingWord a b (M a b)) = cs.wordProd (CoxeterSystem.alternatingWord b a (M a b)) := by
    have := cs.wordProd_braidWord_eq a b
    unfold CoxeterSystem.braidWord at this
    rwa [M.symmetric b a] at this
  rw [h3] at h1
  exact via_uniq cs (lc_sol cs E _) (lc_sol cs E _) h1 h2

/-- **HALF (b) and (c)** -/
theorem half_bc (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {d : B → B → ℝ} (h0 : ∀ j, d j j = 0)
    (hpos : ∀ j k, k ≠ j → gf (simpleRoot k) (simpleRoot j) ≠ 0 → 0 < d j k) (ht : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)) :
    (∀ j k, M j k = 2 → d j k = 0) ∧ (∀ j k, 3 ≤ M j k → 0 < d j k) ∧
    ∀ j k, 3 ≤ M j k → ∃ t : ℕ, 1 ≤ t ∧ 2 * t < M j k ∧ d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 ∧ (M j k = 3 → d j k * d k j = 1) := by
  have hne : ∀ {j k}, 2 ≤ M j k → j ≠ k := fun {j k} h h1 => by rw [h1, M.diagonal] at h; omega
  have hp0 : ∀ j k, ph d j k = 0 ↔ d j k = 0 := fun j k => by simp [ph]
  have hp1 : ∀ j k, 3 ≤ M j k → 0 < d j k := fun j k h => by
    have h1 := hne (by omega : 2 ≤ M j k)
    refine hpos j k h1.symm fun h3 => ?_
    have := (F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) k j h1.symm).1 h3
    rw [M.symmetric] at this; omega
  refine ⟨fun j k h => ?_, hp1, fun j k h => ?_⟩
  · have h1 := hne h.ge
    have h3 := braid cs hM hω E ht h1
    rw [h] at h3
    obtain ⟨i, hi, hi'⟩ := nbr hM h2 k
    refine (hp0 j k).1 (Alg.comm_zero h1 ⟨i, fun h4 => (hpos k i hi hi').ne' ((hp0 k i).1 h4)⟩ ?_)
    have h4 : Alg.Tr (ph d) k * (Alg.Tr (ph d) j * 1) = Alg.Tr (ph d) j * (Alg.Tr (ph d) k * 1) := h3
    rw [mul_one, mul_one] at h4; exact h4.symm
  · have h1 := hne (by omega : 2 ≤ M j k)
    have h3 := Alg.braid_two (φ := ph d) (fun j => (hp0 j j).2 (h0 j)) h1 (braid cs hM hω E ht h1)
    obtain ⟨t, ht1, ht2, ht3⟩ := Alg.cos_of_braid (fun h4 => (hp1 j k h).ne' ((hp0 j k).1 h4)) (fun h4 => (hp1 k j (by rw [M.symmetric]; exact h)).ne' ((hp0 k j).1 h4)) (by omega) h3
    have h4 : d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 := by
      have h5 : -(ph d j k * ph d k j) = ((d j k * d k j : ℝ) : ℂ) := by
        simp only [ph]; push_cast; linear_combination (-(d j k : ℂ) * d k j) * Complex.I_mul_I
      rw [h5] at ht3; exact_mod_cast ht3
    refine ⟨t, ht1, ht2, h4, fun h5 => ?_⟩
    have h6 : t = 1 := by omega
    rw [h4, h5, h6]
    have h7 : Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi / 3 := by push_cast; ring
    rw [h7, Real.cos_pi_div_three]; norm_num

end Bra

end CLHREAL

end

section

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

section Rea

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

/-- the factor `1` or `i` of the colour -/
noncomputable def uu {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i : B) : ℂ := if χ.colour i then 1 else Complex.I

theorem uu_ne (i : B) : uu χ i ≠ 0 := by unfold uu; split_ifs <;> simp

/-- the real combination of the `q_i` -/
noncomputable def rc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (c : B → ℝ) (z : B → ℂ) : ℂ := ∑ i, (c i : ℂ) * qq χ p i z

theorem rc_lc (c : B → ℝ) (z : B → ℂ) : rc χ p c z = lc p (fun i => c i * uu χ i) z :=
  Finset.sum_congr rfl fun i _ => by
    show (c i : ℂ) * ((if χ.colour i then 1 else Complex.I) * p i z) = (c i * (if χ.colour i then 1 else Complex.I)) * p i z
    ring

theorem rc_sol (E : EB cs χ ω p q) (c : B → ℝ) : ∀ z ∈ Tb, IsSol cs χ (rc χ p c) z := fun z hz =>
  CLSOL.isSol_congr cs χ (Eventually.of_forall fun y => (rc_lc cs c y).symm) (lc_sol cs E _ z hz)

/-- `f` is a real combination of the `q_i` on the tube -/
def RS (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (f : (B → ℂ) → ℂ) : Prop := ∃ c : B → ℝ, ∀ z ∈ OBEDGE.tube M, f z = rc χ p c z

theorem lc_ex (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSol cs χ f z) : ∃ c, ∀ z ∈ Tb, f z = lc p c z := by
  obtain ⟨F, hF, hFe⟩ := CLBOUND.BV.ex cs χ (CLBOUND.good_tube cs χ hM) hf
  exact ⟨fun i => F (cv (ω i)), fun z hz => by rw [← hFe hz]; exact CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) hF z (subset_closure hz)⟩

variable {d : B → B → ℝ}

/-- the data of the half turns -/
structure TD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop where
  turn : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)
  diag : ∀ j, d j j = 0
  two : ∀ j k, M j k = 2 → d j k = 0

theorem TD.col (D : TD cs χ p d) {j k : B} (h : χ.colour j = χ.colour k) : d j k = 0 := by
  by_cases hjk : j = k
  · rw [hjk]; exact D.diag k
  · exact D.two j k (F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ hjk h)

/-- the matrix of a half turn is real in the basis `q` -/
theorem ph_uu (D : TD cs χ p d) (k l : B) : ph d k l * uu χ l = ((if χ.colour k then -d k l else d k l : ℝ) : ℂ) * uu χ k := by
  by_cases h : χ.colour k = χ.colour l
  · rw [ph, D.col cs h]; simp
  · unfold ph uu
    cases h1 : χ.colour k <;> cases h2 : χ.colour l
    · exact absurd (h1.trans h2.symm) h
    · simp; ring
    · simp; linear_combination (d k l : ℂ) * Complex.I_mul_I
    · exact absurd (h1.trans h2.symm) h

theorem sum_ph (D : TD cs χ p d) (k : B) (c : B → ℝ) : ∑ l, ph d k l * (c l * uu χ l) = ((∑ l, (if χ.colour k then -d k l else d k l) * c l : ℝ) : ℂ) * uu χ k := by
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h := ph_uu cs D k l
  rw [Complex.ofReal_mul]
  linear_combination (c l : ℂ) * h

/-- **a half turn keeps the real form** -/
theorem turn_real (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) {k : B} {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ Tb, IsSol cs χ f z) (hg : ∀ z ∈ Tb, IsSol cs χ g z)
    (h : IsTurn cs χ 1 k f g) : RS cs χ p f ↔ RS cs χ p g := by
  obtain ⟨c0, hc0⟩ := lc_ex cs hM hω E hf
  have h1 := lc_turn cs D.turn k c0
  have h2 := turn_uniq' cs χ (Or.inl rfl) hg (lc_sol cs E _) h (turn_congr cs χ h1 hc0 fun z _ => rfl)
  constructor
  · rintro ⟨c, hc⟩
    have h3 : c0 = fun i => (c i : ℂ) * uu χ i := lc_inj cs hM hω E fun z hz => by rw [← hc0 z hz, hc z hz, rc_lc]
    refine ⟨fun i => c i + if i = k then ∑ l, (if χ.colour k then -d k l else d k l) * c l else 0, fun z hz => ?_⟩
    rw [h2 z hz, rc_lc, h3]
    congr 1
    funext i
    rw [Alg.Tr_apply, sum_ph cs D]
    by_cases hi : i = k
    · subst hi; simp; ring
    · simp [hi]
  · rintro ⟨c, hc⟩
    have h3 : Alg.Tr (ph d) k c0 = fun i => (c i : ℂ) * uu χ i := lc_inj cs hM hω E fun z hz => by rw [← h2 z hz, hc z hz, rc_lc]
    have h4 : ∀ i, i ≠ k → c0 i = c i * uu χ i := fun i hi => by rw [← Alg.Tr_ne (ph d) hi c0, h3]
    have h5 : ∑ l, ph d k l * c0 l = ∑ l, ph d k l * (c l * uu χ l) := Finset.sum_congr rfl fun l _ => by
      by_cases hl : l = k
      · rw [hl, ph, D.diag]; simp
      · rw [h4 l hl]
    refine ⟨fun i => c i - if i = k then ∑ l, (if χ.colour k then -d k l else d k l) * c l else 0, fun z hz => ?_⟩
    rw [hc0 z hz, rc_lc]
    congr 1
    funext i
    by_cases hi : i = k
    · subst hi
      have h6 := congrFun h3 i
      rw [Alg.Tr_self, h5, sum_ph cs D] at h6
      simp only [if_true]
      push_cast at h6 ⊢
      linear_combination h6
    · rw [h4 i hi]; simp [hi]

theorem RS.congr {f g : (B → ℂ) → ℂ} (h : ∀ z ∈ Tb, f z = g z) : RS cs χ p f ↔ RS cs χ p g :=
  exists_congr fun c => forall₂_congr fun z hz => by rw [h z hz]

/-- **the continuation through `V + iC` keeps the real form** -/
theorem via_real (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) (n : ℕ) : ∀ {w : W}, cs.length w = n → ∀ {f g : (B → ℂ) → ℂ}, (∀ z ∈ Tb, IsSol cs χ f z) → (∀ z ∈ Tb, IsSol cs χ g z) →
    Via cs χ w f g → (RS cs χ p f ↔ RS cs χ p g) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw f g hf hg h
    by_cases h1 : w = 1
    · subst h1
      exact RS.congr cs (via_uniq cs hf hg (via_one cs hM hf) h)
    · obtain ⟨k, hk⟩ := cs.exists_rightDescent_of_ne_one h1
      have hw' : w = (w * cs.simple k) * cs.simple k := by rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
      have hlt : cs.length (w * cs.simple k) < cs.length ((w * cs.simple k) * cs.simple k) := by rw [← hw']; exact hk
      have hpos : σ (w * cs.simple k) (simpleRoot k) ∈ PR cs :=
        (mem_PR cs).2 ⟨F16.Glue.geometricRepresentation_mem_roots cs _ (F16.Glue.simpleRoot_mem_roots cs k), F16.Glue.nonneg_of_length_lt cs _ k hlt⟩
      obtain ⟨g₁, hg1, hv1⟩ := via_ex cs hM (w * cs.simple k) hf
      obtain ⟨g₂, hg2, ht2⟩ := turn_ex cs χ (s := 1) (j := k) (Or.inl rfl) hM hg1
      have h3 := via_step cs hpos hg1 hg2 hv1 ht2
      rw [← hw'] at h3
      rw [ih _ (by rw [← hw]; exact hk) rfl hf hg1 hv1, turn_real cs hM hω E D hg1 hg2 ht2]
      exact RS.congr cs (via_uniq cs hg2 hg h3 h)

/-- for a solution `G` on `V + iC` the condition "real on the cell of `w`" does not depend on `w` -/
theorem RU_iff (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) {G : (B → ℂ) → ℂ} (hG : ∀ z ∈ Up M, IsSol cs χ G z) (w w' : W)
    (h : ∃ c : B → ℝ, ∀ y ∈ Tb, wC cs w y ∈ Up M → G (wC cs w y) = rc χ p c y) : ∃ c : B → ℝ, ∀ y ∈ Tb, wC cs w' y ∈ Up M → G (wC cs w' y) = rc χ p c y := by
  obtain ⟨r, hr⟩ := rho_ex cs
  have h0 : ptt r r ∈ Up M := by
    have := ptt_Up cs hr 1 r
    rwa [inv_one, F16.Glue.geometricRepresentation_one_apply, wC_one] at this
  obtain ⟨f, hf, hfe⟩ := sol_ext cs χ hM isOpen_tube convex_tube (noMirror_tube cs) isOpen_Up convex_Up (ptt_tube hr r) h0 hG
  have hv : ∀ w, ∃ g, (∀ z ∈ Tb, IsSol cs χ g z) ∧ Via cs χ w f g ∧ ∀ y ∈ Tb, wC cs w y ∈ Up M → g y = G (wC cs w y) := fun w => by
    obtain ⟨g, h3, h4⟩ := sol_ext cs χ hM isOpen_tube convex_tube (noMirror_tube cs) (isOpen_pre cs w isOpen_Up) (convex_pre cs w convex_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (sol_pre cs χ w hG)
    exact ⟨g, h3, ⟨G, hG, fun z hz hz' => (hfe z hz' hz).symm, fun z hz hz' => h4 z hz' hz⟩, fun z hz hz' => h4 z hz' hz⟩
  obtain ⟨g, hg, hgv, hge⟩ := hv w
  obtain ⟨g', hg', hgv', hge'⟩ := hv w'
  obtain ⟨c, hc⟩ := h
  have h5 : RS cs χ p g := ⟨c, sol_eqOn cs χ convex_tube hg (rc_sol cs E c) (isOpen_pre cs w isOpen_Up) (ptt_tube hr (σ w⁻¹ r)) (ptt_Up cs hr w r) (fun z hz hz' => by rw [hge z hz' hz, hc z hz' hz]) isOpen_tube⟩
  obtain ⟨c', hc'⟩ := (via_real cs hM hω E D _ rfl hf hg' hgv').1 ((via_real cs hM hω E D _ rfl hf hg hgv).2 h5)
  exact ⟨c', fun y hy hy' => by rw [← hge' y hy hy', hc' y hy]⟩

/-- generic points: a small move along `ρ` leads into the interior of a chamber -/
theorem gen {r : B →₀ ℝ} (hr : ∀ i, gf (simpleRoot i) r = 1) (y : B →₀ ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ h : W, ∀ i, 0 < gf (simpleRoot i) (σ h (y + t • r)) := by
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ b ∈ PR cs, gf b (y + t • r) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro b hb
    have hbr : 0 < gf b r := gf_pos cs hb fun i => by rw [hr]; exact one_pos
    rcases le_or_gt 0 (gf b y) with h2 | h2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      rw [map_add, map_smul, smul_eq_mul]
      have := mul_pos ht' hbr
      linarith
    · have h3 : Tendsto (fun t : ℝ => gf b y + t * gf b r) (𝓝[>] 0) (𝓝 (gf b y + 0 * gf b r)) := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at h3
      filter_upwards [h3.eventually (gt_mem_nhds h2)] with t ht
      rw [map_add, map_smul, smul_eq_mul]; exact ht.ne
  filter_upwards [h1] with t ht
  obtain ⟨h, hh⟩ := F73.Bridge.exists_mem_closedChamber cs (y + t • r)
  refine ⟨h, fun i => lt_of_le_of_ne (hh i) fun h0 => ?_⟩
  have h2 : gf (σ h⁻¹ (simpleRoot i)) (y + t • r) = 0 := by rw [← gf_act]; exact h0.symm
  have h3 := pb_mem cs (F16.Glue.geometricRepresentation_mem_roots cs h⁻¹ (F16.Glue.simpleRoot_mem_roots cs i))
  refine ht _ h3 ?_
  rcases pb_or (σ h⁻¹ (simpleRoot i)) with h4 | h4
  · rw [h4, h2]
  · rw [h4, map_neg, LinearMap.neg_apply, h2, neg_zero]

/-- `f` is real on the part of `O` in the tube of `g` -/
def PrO (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (f : (B → ℂ) → ℂ) (O : Set (B → ℂ)) (g : W) : Prop :=
  ∃ c : B → ℝ, ∀ z ∈ O, wC cs g z ∈ OBEDGE.tube M → f z = rc χ p c (wC cs g z)

theorem ptt_tube_iff (g : W) (x y : B →₀ ℝ) : wC cs g (ptt x y) ∈ Tb ↔ ∀ i, 0 < gf (simpleRoot i) (σ g x) := by
  rw [wC_ptt]; exact forall_congr' fun i => by rw [ptt_re]

theorem ptt_Up_iff (g : W) (x y : B →₀ ℝ) : wC cs g (ptt x y) ∈ Up M ↔ ∀ i, 0 < gf (simpleRoot i) (σ g y) := by
  rw [wC_ptt]; exact forall_congr' fun i => by rw [ptt_im]

/-- **the real form does not depend on the tube**, on an open convex set `O` that is a product -/
theorem loc (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O)
    (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ O, IsSol cs χ f z) {g g' : W} {z₀ z₁ : B → ℂ} (h0 : z₀ ∈ O) (h0' : wC cs g z₀ ∈ Tb) (h1 : z₁ ∈ O) (h1' : wC cs g' z₁ ∈ Tb)
    (h : PrO cs χ p f O g) : PrO cs χ p f O g' := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨x0, y0, rfl⟩ := ptt_surj z₀
  obtain ⟨x1, y1, rfl⟩ := ptt_surj z₁
  obtain ⟨ys, hys, k, hk⟩ : ∃ ys, ptt x0 ys ∈ O ∧ ∃ k : W, ∀ i, 0 < gf (simpleRoot i) (σ k ys) := by
    have t1 : Tendsto (fun t : ℝ => ptt x0 (y0 + t • r)) (𝓝[>] 0) (𝓝 (ptt x0 y0)) := by
      have h3 : Continuous fun t : ℝ => (ptt x0 y0 + (Complex.I * t) • cv r : B → ℂ) := by fun_prop
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero] at h4
      refine (h4.mono_left nhdsWithin_le_nhds).congr fun t => ?_
      rw [ptt, ptt, cv_add, cv_smul, smul_add, smul_smul, add_assoc]
    obtain ⟨t, h3, h4⟩ := ((t1.eventually (hO.mem_nhds h0)).and (gen cs hr y0)).exists
    exact ⟨_, h3, h4⟩
  have p0 : ptt x0 ys ∈ O := hys
  have p1 : ptt x1 ys ∈ O := hbox _ _ _ _ h1 hys
  have u0 : ptt x0 ys ∈ pre cs k (Up M) := (ptt_Up_iff cs k _ _).2 hk
  have u1 : ptt x1 ys ∈ pre cs k (Up M) := (ptt_Up_iff cs k _ _).2 hk
  have q0 : wC cs g (ptt x0 ys) ∈ Tb := (ptt_tube_iff cs g _ _).2 ((ptt_tube_iff cs g _ _).1 h0')
  have q1 : wC cs g' (ptt x1 ys) ∈ Tb := (ptt_tube_iff cs g' _ _).2 ((ptt_tube_iff cs g' _ _).1 h1')
  have oU := isOpen_pre cs k (isOpen_Up (M := M))
  have cU := convex_pre cs k (convex_Up (M := M))
  obtain ⟨F, hF, hFe⟩ := sol_ext cs χ hM oU cU (noM_pre cs k (noM_Up cs)) hO hOc u0 p0 hf
  have hG : ∀ z ∈ Up M, IsSol cs χ (fun z => F (wC cs k⁻¹ z)) z := fun z hz => sol_act cs χ k⁻¹ (hF _ (by show wC cs k _ ∈ Up M; rw [wC_inv']; exact hz))
  have hkg : ∀ (l : W) (z : B → ℂ), wC cs (k * l⁻¹) (wC cs l z) = wC cs k z := fun l z => by rw [← wC_mul, inv_mul_cancel_right]
  have hkg' : ∀ (l : W) (y : B → ℂ), wC cs k⁻¹ (wC cs (k * l⁻¹) y) = wC cs l⁻¹ y := fun l y => by rw [← wC_mul, inv_mul_cancel_left]
  obtain ⟨c, hc⟩ := h
  have hop : ∀ l : W, IsOpen (pre cs l Tb) := fun l => isOpen_pre cs l isOpen_tube
  have hcp : ∀ l : W, Convex ℝ (pre cs l Tb) := fun l => convex_pre cs l convex_tube
  have e1 : Set.EqOn F (fun z => rc χ p c (wC cs g z)) (pre cs k (Up M) ∩ pre cs g Tb) :=
    sol_eqOn cs χ (cU.inter (hcp g)) (fun z hz => hF z hz.1) (fun z hz => sol_pre cs χ g (rc_sol cs E c) z hz.2) hO ⟨u0, q0⟩ p0 (fun z hz hz' => by rw [hFe z hz hz'.1, hc z hz hz'.2]) (oU.inter (hop g))
  obtain ⟨c', hc'⟩ := RU_iff cs hM hω E D hG (k * g⁻¹) (k * g'⁻¹) ⟨c, fun y hy hy' => by
    have h3 : wC cs g⁻¹ y ∈ pre cs k (Up M) := by show wC cs k (wC cs g⁻¹ y) ∈ Up M; rw [← wC_mul]; exact hy'
    have h4 := e1 ⟨h3, by show wC cs g (wC cs g⁻¹ y) ∈ Tb; rw [wC_inv']; exact hy⟩
    simp only [wC_inv'] at h4
    show F (wC cs k⁻¹ (wC cs (k * g⁻¹) y)) = _
    rw [hkg', h4]⟩
  refine ⟨c', fun z hz hz' => ?_⟩
  refine sol_eqOn cs χ (U := O ∩ pre cs g' Tb) (f := f) (g := fun z => rc χ p c' (wC cs g' z)) (hOc.inter (hcp g')) (fun z hz => hf z hz.1) (fun z hz => sol_pre cs χ g' (rc_sol cs E c') z hz.2) oU ⟨p1, q1⟩ u1
    (fun z hz hz' => ?_) (hO.inter (hop g')) ⟨hz, hz'⟩
  have h5 := hc' (wC cs g' z) hz'.2 (by rw [hkg]; exact hz)
  simp only [hkg, wC_inv] at h5
  rw [← hFe z hz'.1 hz, h5]

/-- the box around `e` -/
def Bx (e : B → ℂ) (r : ℝ) : Set (B → ℂ) := {z | ∀ i, |(z i - e i).re| < r ∧ |(z i - e i).im| < r}

theorem isOpen_Bx (e : B → ℂ) (r : ℝ) : IsOpen (Bx e r) := by
  have : Bx e r = ⋂ i, {z | |(z i - e i).re| < r} ∩ {z | |(z i - e i).im| < r} := by ext; simp [Bx]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

theorem convex_Bx (e : B → ℂ) (r : ℝ) : Convex ℝ (Bx e r) := by
  have h1 : ∀ (a b s t r : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 → |a| < r → |b| < r → |s * a + t * b| < r := fun a b s t r hs ht hst ha hb => by
    rw [abs_lt] at ha hb ⊢
    rcases hs.eq_or_lt with h | h
    · subst h; rw [zero_add] at hst; subst hst; simpa using hb
    · constructor <;> nlinarith
  intro x hx y hy s t hs ht hst i
  have e1 : (s • x + t • y) i - e i = s • (x i - e i) + t • (y i - e i) := by
    have : ((s : ℂ) + t) = 1 := by exact_mod_cast hst
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    linear_combination (e i) * this
  rw [e1]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact ⟨h1 _ _ _ _ _ hs ht hst (hx i).1 (hy i).1, h1 _ _ _ _ _ hs ht hst (hx i).2 (hy i).2⟩

theorem box_Bx (e : B → ℂ) (r : ℝ) : ∀ x y x' y', ptt x y ∈ Bx e r → ptt x' y' ∈ Bx e r → ptt x y' ∈ Bx e r := fun x y x' y' h h' i => by
  have h1 := h i
  have h2 := h' i
  have e1 : ∀ x y : B →₀ ℝ, ptt x y i = (x i : ℂ) + Complex.I * (y i : ℂ) := fun x y => rfl
  rw [e1] at h1 h2 ⊢
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im] at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · simpa using h1.1
  · simpa using h2.2

theorem mem_Bx (e : B → ℂ) {r : ℝ} (hr : 0 < r) : e ∈ Bx e r := fun i => by simp [hr]

theorem ex_Bx {e : B → ℂ} {U : Set (B → ℂ)} (hU : U ∈ 𝓝 e) : ∃ r, 0 < r ∧ Bx e r ⊆ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 4, by positivity, fun z hz => h ?_⟩
  rw [mem_ball_iff_norm]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).2 fun i => ?_) (half_lt_self hε)
  have h1 := Complex.norm_le_abs_re_add_abs_im (z i - e i)
  have h2 := hz i
  rw [Pi.sub_apply]; linarith

/-- the real form at the regular point `e`: the solutions `f` near `e` that are, on the part near `e` of one tube `g⁻¹(C + iV)` that comes near `e`, a real combination of the `q_i ∘ g` -/
def RF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (e : Reg cs) : Set ((B → ℂ) → ℂ) :=
  {f | IsSol cs χ f (vc cs e.1) ∧ ∃ g : W, (∃ᶠ z in 𝓝 (vc cs e.1), wC cs g z ∈ OBEDGE.tube M) ∧ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), wC cs g z ∈ OBEDGE.tube M → f z = rc χ p c (wC cs g z)}

theorem ex_g (e₀ : B → ℂ) : ∃ g : W, ∃ᶠ z in 𝓝 e₀, wC cs g z ∈ Tb := by
  obtain ⟨r, hr⟩ := rho_ex cs
  obtain ⟨x, y, rfl⟩ := ptt_surj e₀
  by_contra hc
  push Not at hc
  have h1 : ∀ᶠ z in 𝓝 (ptt x y), ∀ g : W, wC cs g z ∉ Tb := eventually_all.2 hc
  have t1 : Tendsto (fun t : ℝ => ptt (x + t • r) y) (𝓝[>] 0) (𝓝 (ptt x y)) := by
    have h3 : Continuous fun t : ℝ => (ptt x y + (t : ℂ) • cv r : B → ℂ) := by fun_prop
    have h4 := h3.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h4
    refine (h4.mono_left nhdsWithin_le_nhds).congr fun t => ?_
    rw [ptt, ptt, cv_add, cv_smul]; abel
  obtain ⟨t, h3, g, h4⟩ := ((t1.eventually h1).and (gen cs hr x)).exists
  exact h3 g ((ptt_tube_iff cs g _ _).2 h4)

theorem reg_nhds (e : Reg cs) : {z : B → ℂ | ∀ b ∈ PR cs, pr M b z ≠ 0} ∈ 𝓝 (vc cs e.1) := by
  have h : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ b ∈ PR cs, pr M b z ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro b hb
    exact (pr M b).continuous.continuousAt.eventually_ne (pr_ne cs ((mem_PR cs).1 hb).1 e.2)
  exact h

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d)

include hM hω E D

/-- from the germ to the box -/
theorem RF_out {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) {F : (B → ℂ) → ℂ} (hF : ∀ z ∈ O, IsSol cs χ F z) {g₀ : W} {z₀ : B → ℂ} (h0 : z₀ ∈ O)
    (h0' : wC cs g₀ z₀ ∈ Tb) {e : Reg cs} (he : vc cs e.1 ∈ O) {f : (B → ℂ) → ℂ} (hf : f ∈ RF cs χ p e) (hFf : F =ᶠ[𝓝 (vc cs e.1)] f) : PrO cs χ p F O g₀ := by
  obtain ⟨-, g, hg, c, hc⟩ := hf
  obtain ⟨V, hV, hVo, hVe⟩ := eventually_nhds_iff.1 (hFf.and hc)
  obtain ⟨z₁, h1, h2, h3⟩ := (hg.and_eventually ((hVo.eventually_mem hVe).and (hO.eventually_mem he))).exists
  refine loc cs hM hω E D hO hOc hbox hF h3 h1 h0 h0' ⟨c, fun z hz hz' => ?_⟩
  exact sol_eqOn cs χ (U := O ∩ pre cs g Tb) (g := fun z => rc χ p c (wC cs g z)) (hOc.inter (convex_pre cs g convex_tube)) (fun z hz => hF z hz.1) (fun z hz => sol_pre cs χ g (rc_sol cs E c) z hz.2) hVo ⟨h3, h1⟩ h2
    (fun z hz hz' => by rw [(hV z hz).1]; exact (hV z hz).2 hz'.2) (hO.inter (isOpen_pre cs g isOpen_tube)) ⟨hz, hz'⟩

/-- from the box to the germ -/
theorem RF_in {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hbox : ∀ x y x' y', ptt x y ∈ O → ptt x' y' ∈ O → ptt x y' ∈ O) {F : (B → ℂ) → ℂ} (hF : ∀ z ∈ O, IsSol cs χ F z) {g₀ : W} {z₀ : B → ℂ} (h0 : z₀ ∈ O)
    (h0' : wC cs g₀ z₀ ∈ Tb) {e : Reg cs} (he : vc cs e.1 ∈ O) {f : (B → ℂ) → ℂ} (h : PrO cs χ p F O g₀) (hFf : F =ᶠ[𝓝 (vc cs e.1)] f) : f ∈ RF cs χ p e := by
  obtain ⟨g, hg⟩ := ex_g cs (vc cs e.1)
  obtain ⟨z₁, h1, h2⟩ := (hg.and_eventually (hO.eventually_mem he)).exists
  obtain ⟨c, hc⟩ := loc cs hM hω E D hO hOc hbox hF h0 h0' h2 h1 h
  refine ⟨CLSOL.isSol_congr cs χ hFf (hF _ he), g, hg, c, ?_⟩
  filter_upwards [hFf, hO.mem_nhds he] with z h3 h4 h5
  rw [← h3]; exact hc z h4 h5

omit D in
/-- the frame on a box -/
theorem box_frame {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hm : CLSOL.NoMirror cs O) {g₀ : W} {z₀ : B → ℂ} (h0 : z₀ ∈ O) (h0' : wC cs g₀ z₀ ∈ Tb) : ∃ Q : (B → ℂ) → B → ℂ, (∀ i, ∀ z ∈ O, IsSol cs χ (fun z => Q z i) z) ∧
    (∀ c : B → ℝ, ∀ z ∈ O, wC cs g₀ z ∈ Tb → ∑ i, (c i : ℂ) * Q z i = rc χ p c (wC cs g₀ z)) ∧ ∀ e ∈ O, (fderiv ℂ Q e).IsInvertible := by
  have oT := isOpen_pre cs g₀ (isOpen_tube (M := M))
  have cT := convex_pre cs g₀ (convex_tube (M := M))
  have hone : ∀ i z, rc χ p (Pi.single i 1) z = qq χ p i z := fun i z => by
    unfold rc
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]; simp
  choose Q hQ hQe using fun i => sol_ext cs χ hM hO hOc hm oT cT h0 h0' (sol_pre cs χ g₀ (rc_sol cs E (Pi.single i 1)))
  have hsum : ∀ c : B → ℂ, ∀ z ∈ O, wC cs g₀ z ∈ Tb → ∑ i, c i * Q i z = ∑ i, c i * qq χ p i (wC cs g₀ z) := fun c z hz hz' => Finset.sum_congr rfl fun i _ => by rw [hQe i z hz' hz, hone]
  have hspan : ∀ f : (B → ℂ) → ℂ, (∀ z ∈ O, IsSol cs χ f z) → ∃ c : B → ℂ, ∀ z ∈ O, f z = ∑ i, c i * Q i z := fun f hf => by
    have k1 : wC cs g₀ z₀ ∈ pre cs g₀⁻¹ O := by show wC cs g₀⁻¹ (wC cs g₀ z₀) ∈ O; rw [wC_inv]; exact h0
    obtain ⟨h, h1, h2⟩ := sol_ext cs χ hM isOpen_tube convex_tube (noMirror_tube cs) (isOpen_pre cs g₀⁻¹ hO) (convex_pre cs g₀⁻¹ hOc) h0' k1 (sol_pre cs χ g₀⁻¹ hf)
    obtain ⟨c0, hc0⟩ := lc_ex cs hM hω E h1
    refine ⟨fun i => c0 i / uu χ i, ?_⟩
    refine sol_eqOn cs χ hOc hf (fun z hz => sol_sum cs χ Finset.univ (fun i => hQ i z hz) _) oT h0 h0' (fun z hz hz' => ?_) hO
    have h3 := h2 (wC cs g₀ z) (by show wC cs g₀⁻¹ (wC cs g₀ z) ∈ O; rw [wC_inv]; exact hz') hz
    simp only [wC_inv] at h3
    rw [hsum _ z hz' hz, ← h3, hc0 _ hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 := uu_ne (χ := χ) cs i
    show c0 i * p i _ = c0 i / uu χ i * (uu χ i * p i _)
    field_simp
  refine ⟨fun z i => Q i z, hQ, fun c z hz hz' => hsum (fun i => c i) z hz hz', fun e he => ?_⟩
  have h1 : Function.Injective (fderiv ℂ (fun z i => Q i z) e) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h2 : ∀ i, fderiv ℂ (Q i) e w = 0 := fun i => by
      rw [← fd_coord (G := fun z i => Q i z) (fun i => (hQ i e he).1.differentiableAt) w i, hw]; rfl
    funext i
    obtain ⟨f, hf, hfd⟩ := CLSOL.exist_sol cs χ hM hO hOc hm he (ContinuousLinearMap.proj i)
    obtain ⟨c, hc⟩ := hspan f hf
    have h3 : f =ᶠ[𝓝 e] fun z => ∑ i, c i * Q i z := by filter_upwards [hO.mem_nhds he] with z hz using hc z hz
    have h4 : HasFDerivAt (fun z => ∑ i, c i * Q i z) (∑ i, c i • fderiv ℂ (Q i) e) e := HasFDerivAt.fun_sum fun i _ => (hQ i e he).1.differentiableAt.hasFDerivAt.const_mul (c i)
    have h5 : fderiv ℂ f e w = 0 := by
      rw [h3.fderiv_eq, h4.fderiv, sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_apply, h2, smul_zero]
    rw [hfd] at h5; exact h5
  let eq := (LinearEquiv.ofInjectiveEndo (fderiv ℂ (fun z i => Q i z) e).toLinearMap h1).toContinuousLinearEquiv
  exact ⟨eq, ContinuousLinearMap.ext fun w => rfl⟩

/-- **HALF (e)** -/
theorem real_form : CLMAXI.IsRealForm cs χ (RF cs χ p) ∧
    ∀ e : Reg cs, vc cs e.1 ∈ Tb → ∀ f, f ∈ RF cs χ p e ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * qq χ p i z := by
  refine ⟨⟨fun e => ?_, fun w e f f' hf hff' => ?_⟩, fun e he f => ?_⟩
  · obtain ⟨r, hr, hrs⟩ := ex_Bx (reg_nhds cs e)
    set O := Bx (vc cs e.1) r with hOd
    have hO := isOpen_Bx (vc cs e.1) r
    have hOc := convex_Bx (vc cs e.1) r
    have hm : CLSOL.NoMirror cs O := (noM_iff cs).2 fun z hz => hrs hz
    have heO : vc cs e.1 ∈ O := mem_Bx _ hr
    obtain ⟨g₀, hg₀⟩ := ex_g cs (vc cs e.1)
    obtain ⟨z₀, h0', h0⟩ := (hg₀.and_eventually (hO.eventually_mem heO)).exists
    obtain ⟨Q, hQ, hQs, hQi⟩ := box_frame cs hM hω E hO hOc hm h0 h0'
    refine ⟨Q, ⟨fun i => hQ i _ heO, hQi _ heO⟩, ?_⟩
    have hc : Continuous fun e' : Reg cs => vc cs e'.1 := (vcH cs).continuous.comp continuous_subtype_val
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds heO)] with e' he' f
    have he'' : vc cs e'.1 ∈ O := he'
    constructor
    · intro hf
      obtain ⟨F, ⟨hF, hFf⟩, -⟩ := CLSOL.germ_ex cs χ hM hO hOc hm he'' hf.1
      obtain ⟨c, hc⟩ := RF_out cs hM hω E D hO hOc (box_Bx _ _) hF.1 h0 h0' he'' hf hFf
      have h1 := sol_eqOn cs χ hOc hF.1 (fun z hz => sol_sum cs χ Finset.univ (fun i => hQ i z hz) fun i => (c i : ℂ)) (isOpen_pre cs g₀ isOpen_tube) h0 h0' (fun z hz hz' => by rw [hc z hz' hz, hQs c z hz' hz]) hO
      refine ⟨c, ?_⟩
      filter_upwards [hFf, hO.mem_nhds he''] with z h2 h3
      rw [← h2]; exact h1 h3
    · rintro ⟨c, hc⟩
      exact RF_in cs hM hω E D hO hOc (box_Bx _ _) (F := fun z => ∑ i, (c i : ℂ) * Q z i) (fun z hz => sol_sum cs χ Finset.univ (fun i => hQ i z hz) fun i => (c i : ℂ)) h0 h0' he'' ⟨c, hQs c⟩ (by
        filter_upwards [hc] with z hz using hz.symm)
  · obtain ⟨h1, g, hg, c, hc⟩ := hf
    have hve : vc cs (w • e : Reg cs).1 = wC cs w (vc cs e.1) := (wC_vc cs w e.1).symm
    rw [hve] at h1 hg hc
    have t1 : Tendsto (wC cs w) (𝓝 (vc cs e.1)) (𝓝 (wC cs w (vc cs e.1))) := (wC cs w).continuous.tendsto _
    have t2 : Tendsto (wC cs w⁻¹) (𝓝 (wC cs w (vc cs e.1))) (𝓝 (vc cs e.1)) := by
      have := (wC cs w⁻¹).continuous.tendsto (wC cs w (vc cs e.1))
      rwa [wC_inv] at this
    have h2 : ∀ᶠ z in 𝓝 (vc cs e.1), f' z = f (wC cs w z) := by
      have t3 : Tendsto (vcH cs).symm (𝓝 (vc cs e.1)) (𝓝 e.1) := by
        have := (vcH cs).symm.continuous.tendsto (vcH cs e.1)
        rwa [Homeomorph.symm_apply_apply] at this
      filter_upwards [t3.eventually hff'] with z hz
      have h3 : vc cs ((vcH cs).symm z) = z := (vcH cs).apply_symm_apply z
      rw [← wC_vc, h3] at hz; exact hz
    refine ⟨CLSOL.isSol_congr cs χ (h2.mono fun z hz => hz.symm) (sol_act cs χ w h1), g * w, ?_, c, ?_⟩
    · refine t2.frequently (hg.mono fun z hz => ?_)
      rwa [← wC_mul, mul_assoc, mul_inv_cancel, mul_one]
    · filter_upwards [h2, t1.eventually hc] with z h3 h4 h5
      rw [wC_mul] at h5 ⊢
      rw [h3]; exact h4 h5
  · obtain ⟨r, hr, hrs⟩ := ex_Bx (isOpen_tube.mem_nhds he)
    set O := Bx (vc cs e.1) r with hOd
    have hO := isOpen_Bx (vc cs e.1) r
    have hOc := convex_Bx (vc cs e.1) r
    have hm : CLSOL.NoMirror cs O := fun z hz => noMirror_tube cs z (hrs hz)
    have heO : vc cs e.1 ∈ O := mem_Bx _ hr
    have h1 : wC cs 1 (vc cs e.1) ∈ Tb := by rw [wC_one]; exact he
    constructor
    · intro hf
      obtain ⟨F, ⟨hF, hFf⟩, -⟩ := CLSOL.germ_ex cs χ hM hO hOc hm heO hf.1
      obtain ⟨c, hc⟩ := RF_out cs hM hω E D hO hOc (box_Bx _ _) hF.1 heO h1 heO hf hFf
      refine ⟨c, ?_⟩
      filter_upwards [hFf, hO.mem_nhds heO] with z h2 h3
      have h4 := hc z h3 (by rw [wC_one]; exact hrs h3)
      rw [wC_one] at h4
      rw [← h2]; exact h4
    · rintro ⟨c, hc⟩
      exact RF_in cs hM hω E D hO hOc (box_Bx _ _) (F := rc χ p c) (fun z hz => rc_sol cs E c z (hrs hz)) heO h1 heO ⟨c, fun z _ _ => by rw [wC_one]⟩ (by
        filter_upwards [hc] with z hz using hz.symm)

end Rea

end CLHREAL

end

section

open Topology Filter

namespace CLHREAL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

theorem half_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) : ∃ p q d, EB cs χ ω p q ∧ TD cs χ p d ∧ (∀ j k, 3 ≤ M j k → 0 < d j k) ∧
    ∀ j k, 3 ≤ M j k → ∃ t : ℕ, 1 ≤ t ∧ 2 * t < M j k ∧ d j k * d k j = 4 * Real.cos (Real.pi * t / M j k) ^ 2 ∧ (M j k = 3 → d j k * d k j = 1) := by
  obtain ⟨p, q, E⟩ := EB.ex cs hM χ hω
  choose d h0 hpos ht using numbers cs hM h2 hω E
  obtain ⟨hb, hd, hc⟩ := half_bc cs hM h2 hω E h0 hpos (fun s hs j k => ht j s hs k)
  exact ⟨p, q, d, E, ⟨fun s hs j k => ht j s hs k, h0, hb⟩, hd, hc⟩

theorem unitProof_CLHREAL : UNIT_CLHREAL := by
  intro B W _ _ M _ _ cs hM h2 χ ω hω
  obtain ⟨p, q, d, E, D, hd, hc⟩ := half_all cs hM h2 χ hω
  refine ⟨p, d, E.bv, E.edge cs hω, fun j x hx => ⟨?_, fun h0 => ?_, fun h0 => ?_⟩, fun z hz => ?_, fun s hs j k => ⟨D.turn s hs j k, fun g hg => turn_uniq cs χ hs hg (D.turn s hs j k)⟩, D.diag, D.two, hc, hd,
    RF cs χ p, real_form cs hM hω E D⟩
  · rw [E.re j x hx, Complex.ofReal_im]
  · rw [E.re j x hx, E.wall j x hx h0, Complex.ofReal_zero]
  · rw [E.re j x hx, Complex.ofReal_re]; exact E.pos j x hx h0
  · exact CLBOUND.frame_tube cs χ hM E.bv (fun F hF => ⟨fun i => F (cv (ω i)), CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) hF⟩) hz

end CLHREAL

end
