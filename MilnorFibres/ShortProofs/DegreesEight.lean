/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.DegreesCoxeter

@[expose] public section

/-!
# The invariant of degree 8 and the sign changes

HAND PROOF. (1) `psum`: for a finite `W`-stable set `Y` the form `∑_{y ∈ Y} ⟪y, x⟫^b` is homogeneous
of degree `b` and invariant, because `W` permutes `Y`. `prod_inv`: if `W` permutes the vectors
`±f_i` of an orthonormal basis, then `∏ ⟪f_i, x⟫²` is invariant, for the same reason.

(2) `odd_zero`: let all `f_i ± f_l` be roots, for an orthonormal basis `f`. The product of the
reflections in `f_i + f_l` and `f_i - f_l` changes the signs of the coordinates `i` and `l` only.
Let `⟪f_i, x⟫ = 0`. The products of these elements over all `l ≠ i` give an element of the group
that sends `x` to `-x`. So an invariant form `q` of odd degree has `q(x) = q(-x) = -q(x)`, and `q(x)
= 0`.

(3) `deg8`: here `n = 8`, there are `240` roots of square length `2`, `μ² = -1`, and `M` is the
`μ`-eigenspace of `w₁ ∈ W`, of dimension at least `4`. Its conjugate gives the other half, so the
dimension is `4`, `w₁² = -1`, and `⟪b, w₁ b⟫ = 0` for all `b`. For a root `b` put `x_b = b - μ w₁
b`, a vector of `M`. For each root `c`, `⟪c, x_b⟫ = ⟪c, b⟫ - μ ⟪c, w₁ b⟫`. The two products are in
`{0, ±1, ±2}`; if one is `±2`, then `c = ±b` or `c = ±w₁ b` and the other one is `0`. By cases, with
`(1 ± μ)⁸ = 16`, the eighth power is `0`, `1`, `16` or `256`, and it is `256` for `c = b`. So `∑_c
⟪c, x_b⟫⁸ > 0`.

(4) It remains to find a root `b` with `x_b ∈ E`, where `E ⊆ M` is the fixed space of `H` and `dim E
≥ 3`. If `E = M`, each root serves. Else `dim E = 3`, and some `(g, z) ∈ H` does not fix a vector of
`M`. Its scalar is a power of `μ`, so for some `k` the element `w₁^(-k) g ∈ W` is not `1` and fixes
`E` pointwise. By `root_ex` some root `a` is orthogonal to `E`. As `a` is not orthogonal to `M`, `E
= M ∩ a^⊥` by the dimensions.

(5) `x_b` is orthogonal to `a` if `⟪b, a⟫ = ⟪b, w₁ a⟫ = 0`. The identity `∑_b ⟪b, v⟫² = 120` for
each root `v` gives `∑_b (⟪b, a⟫² + ⟪b, w₁ a⟫²) = 240`. If no root `b` had both products `0`, each
of the `240` terms would be an integer at least `1`, and so equal to `1`. But the term of `b = a` is
`4`. So such a root `b` exists.

FIDELITY. This is a support file for the proof of Proposition 7.13. It does not state the
proposition.

Proposition 7.13, part D: the invariant of degree 8 and the sign changes.
-/
noncomputable section
namespace MilnorFibres.Degrees
open MvPolynomial Module Matrix NCL FOLDU SETCMP MilnorFibres.RootSets
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- the power sum over a finite stable set is an invariant form -/
theorem psum {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {Y : Set (EV n)} (hY : Y.Finite) (hW : ∀ g ∈ W, ∀ y ∈ Y, g y ∈ Y) (b : ℕ) :
    ∃ f : MvPolynomial (Fin n) ℂ, f.IsHomogeneous b ∧ (∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) f = eval x f) ∧ ∀ x, eval x f = ∑ y ∈ hY.toFinset, br y x ^ b := by
  have ev : ∀ x : Fin n → ℂ, eval x (∑ y ∈ hY.toFinset, (∑ i, C ((y i : ℝ) : ℂ) * X i) ^ b) = ∑ y ∈ hY.toFinset, br y x ^ b := fun x => by
    rw [map_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_pow, map_sum, br_apply]; congr 1; exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨∑ y ∈ hY.toFinset, (∑ i, C ((y i : ℝ) : ℂ) * X i) ^ b, ?_, fun g hg x => ?_, ev⟩
  · refine IsHomogeneous.sum _ _ _ fun y _ => ?_
    have h1 : (∑ i, C ((y i : ℝ) : ℂ) * X i : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => by
      simpa using (isHomogeneous_C (Fin n) ((y i : ℝ) : ℂ)).mul (isHomogeneous_X ℂ i)
    simpa using h1.pow b
  · rw [ev, ev]
    refine Finset.sum_nbij' (fun y => g⁻¹ y) (fun y => g y) (fun y hy => ?_) (fun y hy => ?_) (fun y _ => g.apply_symm_apply y) (fun y _ => g.symm_apply_apply y) fun y _ => ?_
    · exact hY.mem_toFinset.2 (hW _ (W.inv_mem hg) _ (hY.mem_toFinset.1 hy))
    · exact hY.mem_toFinset.2 (hW _ hg _ (hY.mem_toFinset.1 hy))
    · have := br_act g (g⁻¹ y) x
      rw [show g (g⁻¹ y) = y from g.apply_symm_apply y] at this
      rw [this]

/-- `Φ` spans, in the form: a vector of `V_ℂ` is determined by its products with a spanning set -/
theorem br_ext {κ : Type} [Fintype κ] (f : OrthonormalBasis κ ℝ (EV n)) {x x' : Fin n → ℂ} (h : ∀ i, br (f i) x = br (f i) x') : x = x' := by
  have h1 : ∀ y : EV n, br y x = br y x' := fun y => by
    have h2 : ∀ z : Fin n → ℂ, br y z = ∑ i, ((⟪f i, y⟫ : ℝ) : ℂ) * br (f i) z := fun z => by
      conv_lhs => rw [← f.sum_repr' y]
      simp only [br_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h2, h2]; exact Finset.sum_congr rfl fun i _ => by rw [h i]
  funext i
  have h3 := h1 (EuclideanSpace.single i 1)
  simpa [br_apply, EuclideanSpace.single, Pi.single_apply, apply_ite] using h3

/-- **sign changes**: an invariant form of odd degree vanishes where one coordinate `⟪f_i, x⟫` does, when all `f_i ± f_j` are roots -/
theorem odd_zero {Φ : Set (EV n)} {κ : Type} [Fintype κ] [DecidableEq κ] (f : OrthonormalBasis κ ℝ (EV n)) (hΦ : ∀ i j, i ≠ j → f i - f j ∈ Φ ∧ f i + f j ∈ Φ) {q : MvPolynomial (Fin n) ℂ} {b : ℕ} (hq : q.IsHomogeneous b) (hb : Odd b)
    (hi : ∀ g ∈ reflGroup Φ, ∀ x, eval (cmat g *ᵥ x) q = eval x q) {x : Fin n → ℂ} (h0 : eval x q ≠ 0) (i : κ) : br (f i) x ≠ 0 := by
  intro hx
  -- the product of the two reflections changes the signs of the coordinates `i` and `l`
  have flip : ∀ l, l ≠ i → ∃ g ∈ reflGroup Φ, ∀ t, g⁻¹ (f t) = if t = i ∨ t = l then -f t else f t := fun l hl => by
    obtain ⟨h1, h2⟩ := hΦ i l hl.symm
    have n1 : ⟪f i - f l, f i - f l⟫ = 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; simp only [orthonormal_iff_ite.1 f.orthonormal, if_neg hl, if_neg hl.symm, if_true]; norm_num
    have n2 : ⟪f i + f l, f i + f l⟫ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right]; simp only [orthonormal_iff_ite.1 f.orthonormal, if_neg hl, if_neg hl.symm, if_true]; norm_num
    refine ⟨FOLDU.refl (f i + f l) * FOLDU.refl (f i - f l), mul_mem (Subgroup.subset_closure ⟨_, h2, rfl⟩) (Subgroup.subset_closure ⟨_, h1, rfl⟩), fun t => ?_⟩
    rw [_root_.mul_inv_rev, refl_inv, refl_inv]
    change FOLDU.refl (f i - f l) (FOLDU.refl (f i + f l) (f t)) = _
    rw [refl_apply2 n2, refl_apply2 n1]
    simp only [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_right, inner_add_right, orthonormal_iff_ite.1 f.orthonormal]
    by_cases h3 : t = i
    · subst h3; simp [hl, hl.symm]; try abel
    · by_cases h4 : t = l
      · subst h4; simp [hl, hl.symm]; try abel
      · simp [h3, h4, Ne.symm h3, Ne.symm h4]
  have step : ∀ S : Finset κ, i ∉ S → ∃ g ∈ reflGroup Φ, ∀ t, br (f t) (cmat g *ᵥ x) = if t ∈ S then -br (f t) x else br (f t) x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨1, one_mem _, fun t => by rw [MilnorFibres.Degrees.act_one]; simp⟩
    | insert l S hlS ih =>
      intro hiS
      rw [Finset.mem_insert, not_or] at hiS
      obtain ⟨g, hg, h1⟩ := ih hiS.2
      obtain ⟨g', hg', h2⟩ := flip l (Ne.symm hiS.1)
      refine ⟨g' * g, mul_mem hg' hg, fun t => ?_⟩
      rw [MilnorFibres.Degrees.act_mul]
      have h3 := br_act g' (g'⁻¹ (f t)) (cmat g *ᵥ x)
      rw [show g' (g'⁻¹ (f t)) = f t from g'.apply_symm_apply _] at h3
      rw [h3, h2]
      by_cases h4 : t = i
      · subst h4; rw [if_pos (Or.inl rfl), br_neg, h1, if_neg hiS.2, hx, if_neg (by simp [hiS.1, hiS.2]), neg_zero]
      · by_cases h5 : t = l
        · subst h5; rw [if_pos (Or.inr rfl), br_neg, h1, if_neg hlS, if_pos (Finset.mem_insert_self _ _)]
        · rw [if_neg (by simp [h4, h5]), h1]; simp [h5]
  obtain ⟨g, hg, h1⟩ := step (Finset.univ.erase i) (Finset.notMem_erase i _)
  have h2 : cmat g *ᵥ x = (-1 : ℂ) • x := br_ext f fun t => by
    rw [h1, br_smul]
    by_cases h3 : t = i
    · subst h3; rw [hx]; simp
    · rw [if_pos (Finset.mem_erase.2 ⟨h3, Finset.mem_univ _⟩)]; ring
  have h3 := hi g hg x
  rw [h2, MILROT.ev_smul hq, hb.neg_one_pow] at h3
  refine h0 ?_
  linear_combination (-1 / 2 : ℂ) * h3

/-- the product of the squares `⟪f_i, x⟫²` is an invariant form of degree `2n`, when the group permutes the `±f_i` -/
theorem prod_inv {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {κ : Type} [Fintype κ] [DecidableEq κ] (f : OrthonormalBasis κ ℝ (EV n)) (hW : ∀ g ∈ W, ∀ i, ∃ j, g (f i) = f j ∨ g (f i) = -f j) :
    ∃ q : MvPolynomial (Fin n) ℂ, q.IsHomogeneous (2 * Fintype.card κ) ∧ (∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) q = eval x q) ∧ ∀ x, eval x q = ∏ i, br (f i) x ^ 2 := by
  have ev : ∀ x : Fin n → ℂ, eval x (∏ i, (∑ t, C ((f i t : ℝ) : ℂ) * X t) ^ 2) = ∏ i, br (f i) x ^ 2 := fun x => by
    rw [map_prod]; refine Finset.prod_congr rfl fun y _ => ?_
    rw [map_pow, map_sum, br_apply]; congr 1; exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨∏ i, (∑ t, C ((f i t : ℝ) : ℂ) * X t) ^ 2, ?_, fun g hg x => ?_, ev⟩
  · have h1 : ∀ i, ((∑ t, C ((f i t : ℝ) : ℂ) * X t : MvPolynomial (Fin n) ℂ) ^ 2).IsHomogeneous 2 := fun i => by
      have h1 : (∑ t, C ((f i t : ℝ) : ℂ) * X t : MvPolynomial (Fin n) ℂ).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun t _ => by
        simpa using (isHomogeneous_C (Fin n) ((f i t : ℝ) : ℂ)).mul (isHomogeneous_X ℂ t)
      simpa using h1.pow 2
    have h2 := IsHomogeneous.prod Finset.univ _ (fun _ => 2) fun i _ => h1 i
    simpa [mul_comm] using h2
  · rw [ev, ev]
    choose σ hσ using hW g⁻¹ (W.inv_mem hg)
    have hinj : Function.Injective σ := fun i j hij => by
      by_contra hne
      have h1 : ⟪g⁻¹ (f i), g⁻¹ (f j)⟫ = 0 := by rw [LinearIsometryEquiv.inner_map_map]; exact f.orthonormal.2 hne
      have h2 : ⟪f (σ i), f (σ i)⟫ = 1 := by rw [real_inner_self_eq_norm_sq, f.orthonormal.1]; norm_num
      rcases hσ i with h3 | h3 <;> rcases hσ j with h4 | h4 <;> rw [h3, h4, ← hij] at h1 <;> simp [h2] at h1
    have hb : Function.Bijective σ := Finite.injective_iff_bijective.1 hinj
    rw [← hb.prod_comp fun i => br (f i) x ^ 2]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h3 := br_act g (g⁻¹ (f i)) x
    rw [show g (g⁻¹ (f i)) = f i from g.apply_symm_apply _] at h3
    rw [h3]
    rcases hσ i with h4 | h4 <;> rw [h4]
    rw [br_neg]; ring

/-- **the invariant of degree 8**: with `n = 8`, `h = 30`, `μ² = -1`, an element `w₁` with a `μ`-eigenspace `M` of dimension 4, and `E ⊂ M` of dimension at least 3 fixed by `H`, `∑_{c ∈ R} ⟪c, x⟫^8` is not zero on `E` -/
theorem deg8 {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Set (EV 8)} {a : ι → EV 8} (hs : IsSimpleSystem Φ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) (Z : IRS Φ) (hc : Φ.ncard = Module.finrank ℝ (EV 8) * 30)
    {H : Subgroup ((EV 8 ≃ₗᵢ[ℝ] EV 8) × ℂˣ)} [Finite H] (hH : ∀ q ∈ H, q.1 ∈ reflGroup Φ) (hs3 : 3 ≤ finrank ℂ (FE H))
    {μ : ℂ} (hμ : μ ^ 2 = -1) (hgen : ∀ q ∈ H, ∃ k : ℕ, ((q.2⁻¹ : ℂˣ) : ℂ) = μ ^ k) {w1 : EV 8 ≃ₗᵢ[ℝ] EV 8} (hw : w1 ∈ reflGroup Φ) (hEM : FE H ≤ Eg w1 μ) (hd : 4 ≤ finrank ℂ (Eg w1 μ)) :
    ∃ x ∈ FE H, ∑ c ∈ Z.rs.finite.toFinset, br c x ^ 8 ≠ 0 := by
  classical
  have hμc : (starRingEnd ℂ) μ ≠ μ := fun h => by
    have h1 := Complex.mul_conj μ
    rw [h, ← sq, hμ] at h1
    have h2 := congrArg Complex.re h1
    simp at h2
    linarith [Complex.normSq_nonneg μ]
  have hcμ : ((starRingEnd ℂ) μ) ^ 2 = -1 := by rw [← map_pow, hμ]; simp
  obtain ⟨h4, hall⟩ := half (w := w1) hμc
  have hd4 : finrank ℂ (Eg w1 μ) = 4 := by omega
  have hall := hall (by omega)
  have sqC : ∀ z : Fin 8 → ℂ, cmat w1 *ᵥ (cmat w1 *ᵥ z) = -z := fun z => by
    obtain ⟨x, hx, y, hy, rfl⟩ := hall z
    have e1 : cmat w1 *ᵥ x = μ • x := mem_Eg.1 hx
    have e2 : cmat w1 *ᵥ cj y = (starRingEnd ℂ) μ • cj y := by rw [← cj_act, mem_Eg.1 hy, cj_smul]
    rw [mulVec_add, mulVec_add, e1, e2, mulVec_smul, mulVec_smul, e1, e2, smul_smul, smul_smul, ← sq, ← sq, hμ, hcμ]
    rw [neg_smul, one_smul, neg_smul, one_smul, neg_add]
  have sqR : ∀ u : EV 8, w1 (w1 u) = -u := fun u => by
    have h1 := sqC (cr u.ofLp)
    rw [act_cr, act_cr] at h1
    refine WithLp.ofLp_injective 2 (cr_inj ?_)
    rw [h1]; funext i; simp [cr]
  have perp : ∀ u v : EV 8, ⟪u, w1 v⟫ = -⟪w1 u, v⟫ := fun u v => by
    rw [← w1.inner_map_map u (w1 v), sqR, inner_neg_right]
  have perp0 : ∀ u : EV 8, ⟪u, w1 u⟫ = 0 := fun u => by
    have h1 := perp u u
    rw [real_inner_comm u (w1 u)] at h1; linarith
  have hst : ∀ g ∈ reflGroup Φ, ∀ b ∈ Φ, g b ∈ Φ := fun g hg b hb => group_stable Z.rs hg b hb
  let xb : EV 8 → Fin 8 → ℂ := fun b => cr b.ofLp - μ • cr (w1 b).ofLp
  have xbM : ∀ b, xb b ∈ Eg w1 μ := fun b => mem_Eg.2 (by
    simp only [xb]
    rw [mulVec_sub, mulVec_smul, act_cr, act_cr, sqR, smul_sub, smul_smul, ← sq, hμ]
    funext i; simp [cr]; ring)
  have brx : ∀ c b, br c (xb b) = ((⟪c, b⟫ : ℝ) : ℂ) - μ * ((⟪c, w1 b⟫ : ℝ) : ℂ) := fun c b => by
    simp only [xb]
    rw [sub_eq_add_neg, ← neg_smul, br_add, br_smul, br_cr, br_cr]; ring
  have posb : ∀ b ∈ Φ, ∑ c ∈ Z.rs.finite.toFinset, br c (xb b) ^ 8 ≠ 0 := fun b hb => by
    have hμ4 : μ ^ 4 = 1 := by linear_combination (μ ^ 2 - 1) * hμ
    have hμ8 : μ ^ 8 = 1 := by linear_combination (μ ^ 4 + 1) * hμ4
    have p1 : (1 - μ) ^ 8 = 16 := by
      have e1 : (1 - μ) ^ 2 = -2 * μ := by linear_combination hμ
      calc (1 - μ) ^ 8 = ((1 - μ) ^ 2) ^ 4 := by ring
        _ = 16 := by rw [e1]; linear_combination 16 * hμ4
    have p2 : (1 + μ) ^ 8 = 16 := by
      have e1 : (1 + μ) ^ 2 = 2 * μ := by linear_combination hμ
      calc (1 + μ) ^ 8 = ((1 + μ) ^ 2) ^ 4 := by ring
        _ = 16 := by rw [e1]; linear_combination 16 * hμ4
    have val : ∀ c ∈ Φ, ∃ r : ℝ, 0 ≤ r ∧ br c (xb b) ^ 8 = r := fun c hc => by
      rw [brx]
      have hb2 := Z.two hb
      have hw2 : ⟪w1 b, w1 b⟫ = 2 := by rw [w1.inner_map_map]; exact hb2
      have q0 := perp0 b
      have q1 : ⟪w1 b, b⟫ = 0 := by rw [real_inner_comm]; exact q0
      rcases Z.five hc (hst w1 hw b hb) with e2 | e2 | e2 | e2 | e2
      · rcases Z.five hc hb with e1 | e1 | e1 | e1 | e1
        · exact ⟨0, le_rfl, by rw [e1, e2]; simp⟩
        · exact ⟨1, zero_le_one, by rw [e1, e2]; simp⟩
        · exact ⟨1, zero_le_one, by rw [e1, e2]; push_cast; ring⟩
        · exact ⟨256, by norm_num, by rw [e2, e1, hb2]; push_cast; ring⟩
        · exact ⟨256, by norm_num, by rw [e2, e1, inner_neg_left, hb2]; push_cast; ring⟩
      · rcases Z.five hc hb with e1 | e1 | e1 | e1 | e1
        · exact ⟨1, zero_le_one, by rw [e1, e2]; push_cast; linear_combination hμ8⟩
        · exact ⟨16, by norm_num, by rw [e1, e2]; push_cast; linear_combination p1⟩
        · exact ⟨16, by norm_num, by rw [e1, e2]; push_cast; linear_combination p2⟩
        · rw [e1, q0] at e2; norm_num at e2
        · rw [e1, inner_neg_left, q0] at e2; norm_num at e2
      · rcases Z.five hc hb with e1 | e1 | e1 | e1 | e1
        · exact ⟨1, zero_le_one, by rw [e1, e2]; push_cast; linear_combination hμ8⟩
        · exact ⟨16, by norm_num, by rw [e1, e2]; push_cast; linear_combination p2⟩
        · exact ⟨16, by norm_num, by rw [e1, e2]; push_cast; linear_combination p1⟩
        · rw [e1, q0] at e2; norm_num at e2
        · rw [e1, inner_neg_left, q0] at e2; norm_num at e2
      · exact ⟨256, by norm_num, by rw [e2, q1, hw2]; push_cast; linear_combination 256 * hμ8⟩
      · exact ⟨256, by norm_num, by rw [e2, inner_neg_left, inner_neg_left, q1, hw2]; push_cast; linear_combination 256 * hμ8⟩
    choose! r hr0 hr using val
    have hsum : ∑ c ∈ Z.rs.finite.toFinset, br c (xb b) ^ 8 = ((∑ c ∈ Z.rs.finite.toFinset, r c : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun c hc => hr c (Z.rs.finite.mem_toFinset.1 hc)
    have hrb : r b = 256 := by
      have h1 := hr b hb
      rw [brx, perp0, Z.two hb] at h1
      have : ((r b : ℝ) : ℂ) = ((256 : ℝ) : ℂ) := by rw [← h1]; push_cast; ring
      exact_mod_cast this
    have : 0 < ∑ c ∈ Z.rs.finite.toFinset, r c := by
      have h1 := Finset.single_le_sum (f := r) (fun c hc => hr0 c (Z.rs.finite.mem_toFinset.1 hc)) (Z.rs.finite.mem_toFinset.2 hb)
      rw [hrb] at h1; linarith
    rw [hsum]; exact_mod_cast this.ne'
  -- it remains to find `x_b` in `E`
  suffices ∃ b ∈ Φ, xb b ∈ FE H by obtain ⟨b, hb, h1⟩ := this; exact ⟨xb b, h1, posb b hb⟩
  have hne : Φ.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hc]; simp)
  by_cases hM : Eg w1 μ ≤ FE H
  · obtain ⟨b, hb⟩ := hne; exact ⟨b, hb, hM (xbM b)⟩
  obtain ⟨y, hyM, hyE⟩ := Set.not_subset.1 hM
  have hs3' : finrank ℂ (FE H) = 3 := by
    have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hEM hM); omega
  have hyE' : ¬ ∀ q ∈ H, (q.2 : ℂ) • (cmat q.1 *ᵥ y) = y := hyE
  push Not at hyE'
  obtain ⟨q, hq, hqy⟩ := hyE'
  obtain ⟨k, hk⟩ := hgen q hq
  have pw : ∀ (j : ℕ) (x : Fin 8 → ℂ), x ∈ Eg w1 μ → cmat (w1 ^ j) *ᵥ x = μ ^ j • x := fun j x hx => by
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul]; exact MilnorFibres.Degrees.act_one x
    | succ j ih => rw [pow_succ, MilnorFibres.Degrees.act_mul, mem_Eg.1 hx, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hμ0 : μ ≠ 0 := fun h => by rw [h] at hμ; norm_num at hμ
  have pinv : ∀ (j : ℕ) (x : Fin 8 → ℂ), x ∈ Eg w1 μ → cmat (w1 ^ j)⁻¹ *ᵥ (μ ^ j • x) = x := fun j x hx => by
    rw [← pw j x hx, ← MilnorFibres.Degrees.act_mul, inv_mul_cancel, MilnorFibres.Degrees.act_one]
  obtain ⟨a0, ha0, ha0E⟩ := root_ex Z.rs hs hsp (u := (w1 ^ k)⁻¹ * q.1) (mul_mem ((reflGroup Φ).inv_mem ((reflGroup Φ).pow_mem hw k)) (hH q hq)) (fun h1 => by
      have h2 : q.1 = w1 ^ k := (inv_mul_eq_one.1 h1).symm
      refine hqy ?_
      rw [h2, pw k y hyM, ← hk, smul_smul, Units.mul_inv, one_smul]) (FE H) (fun x hx => by
      rw [MilnorFibres.Degrees.act_mul, FE_eig hx hq, hk, pinv k x (hEM hx)])
  -- `E = M ∩ a^⊥`
  let l : (Fin 8 → ℂ) →ₗ[ℂ] ℂ := { toFun := fun x => br a0 x, map_add' := br_add a0, map_smul' := br_smul a0 }
  have hlt : Eg w1 μ ⊓ LinearMap.ker l < Eg w1 μ := by
    refine lt_of_le_of_ne inf_le_left fun h1 => ?_
    have h2 : ∀ x ∈ Eg w1 μ, br a0 x = 0 := fun x hx => by rw [← h1] at hx; exact hx.2
    obtain ⟨x, hx, y, hy, h3⟩ := hall (cr a0.ofLp)
    have h4 := br_cr a0 a0
    rw [h3, br_add, br_cj, h2 x hx, h2 y hy, Z.two ha0] at h4
    norm_num at h4
  have hEq : FE H = Eg w1 μ ⊓ LinearMap.ker l := by
    refine Submodule.eq_of_le_of_finrank_le (le_inf hEM fun x hx => ha0E x hx) ?_
    have := Submodule.finrank_lt_finrank_of_lt hlt; omega
  -- the quadratic identity gives the root `b`
  have quad : ∀ v ∈ Φ, ∑ b ∈ Z.rs.finite.toFinset, ⟪b, v⟫ ^ 2 = 120 := fun v hv => by
    have h1 := congrArg (fun u => ⟪v, u⟫) (second Z hc v)
    simp only [inner_sum, real_inner_smul_right, Z.two hv] at h1
    rw [← Finset.sum_congr rfl fun b _ => (by rw [real_inner_comm v b]; ring : ⟪b, v⟫ * ⟪v, b⟫ = ⟪b, v⟫ ^ 2), h1]; norm_num
  obtain ⟨b, hb, h1, h2⟩ : ∃ b ∈ Φ, ⟪b, a0⟫ = 0 ∧ ⟪b, w1 a0⟫ = 0 := by
    by_contra hcon
    push Not at hcon
    have ge1 : ∀ b ∈ Φ, (1 : ℝ) ≤ ⟪b, a0⟫ ^ 2 + ⟪b, w1 a0⟫ ^ 2 := fun b hb => by
      obtain ⟨u, hu⟩ := Z.int b hb a0 ha0
      obtain ⟨v, hv⟩ := Z.int b hb (w1 a0) (hst w1 hw a0 ha0)
      have h3 := hcon b hb
      rw [hu, hv] at h3 ⊢
      have h4 : (0 : ℤ) < u ^ 2 + v ^ 2 := by
        by_cases h5 : u = 0
        · have : v ≠ 0 := fun h6 => h3 (by rw [h5]; norm_num) (by rw [h6]; norm_num)
          positivity
        · positivity
      have h5 : (1 : ℤ) ≤ u ^ 2 + v ^ 2 := h4
      exact_mod_cast h5
    have h3 : ∑ b ∈ Z.rs.finite.toFinset, (⟪b, a0⟫ ^ 2 + ⟪b, w1 a0⟫ ^ 2) = 240 := by
      rw [Finset.sum_add_distrib, quad a0 ha0, quad _ (hst w1 hw a0 ha0)]; norm_num
    have h4 : (Z.rs.finite.toFinset.card : ℝ) = 240 := by
      rw [← Set.ncard_eq_toFinset_card _ Z.rs.finite, hc]; simp
    have h5 := Finset.sum_lt_sum (s := Z.rs.finite.toFinset) (f := fun _ => (1 : ℝ)) (g := fun b => ⟪b, a0⟫ ^ 2 + ⟪b, w1 a0⟫ ^ 2)
      (fun b hb => ge1 b (Z.rs.finite.mem_toFinset.1 hb)) ⟨a0, Z.rs.finite.mem_toFinset.2 ha0, by rw [Z.two ha0, perp0]; norm_num⟩
    rw [h3, Finset.sum_const, nsmul_eq_mul, mul_one, h4] at h5
    exact lt_irrefl _ h5
  refine ⟨b, hb, ?_⟩
  rw [hEq]
  refine ⟨xbM b, ?_⟩
  change br a0 (xb b) = 0
  rw [brx, perp, real_inner_comm b a0, h1, real_inner_comm b (w1 a0), h2]; simp
end MilnorFibres.Degrees
