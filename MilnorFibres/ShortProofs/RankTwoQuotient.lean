/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Example 1.3, third part: the map `q` and the quotient by the 8th roots of unity

From the paper on parking complexes and Milnor fibres of reflection groups. Let `W = S_3` and `m = 2`, and let `(z_1, z_2)` be coordinates of `V_ℂ` with `z_2 = conj z_1` on `V` in which the reflections are `(z_1, z_2) ↦ (ξ z_2, ξ⁻¹ z_1)`, `ξ³ = 1`. Put `q = (z_1⁴ + 2 z_1 z_2³, z_2⁴ + 2 z_1³ z_2)`. The claims:

(a) `q` is `W`-equivariant, homogeneous of degree `4 = D/2`, real on `V` and zero only at `0`. `P = ⟨q, q⟩` is a positive multiple of the product of the two components, and it is a good form of degree 8.
(b) The ratio `t = z_1/z_2` identifies `{P = 1}/μ_8` with the sphere `ℂ ∪ {∞}` without the 8 zeros of `P`: `t = 0`, `t = ∞` and the solutions of `t³ = -2` and of `t³ = -1/2`.
(c) A point of `{P = 1}` is in `Z` if the components of `q` are conjugate, that is, if they have the same absolute value. The image of `Z` in the sphere is the set `|t⁴ + 2t| = |2t³ + 1|`.

HAND PROOF.
(a) The first statements are direct from the formula, with `ξ³ = 1`. If `q(z) = 0`, then `z_1 (z_1³ + 2z_2³) = 0` and `z_2 (z_2³ + 2z_1³) = 0`, and in each of the four cases `z = 0`. Let `dP = 0` at `z`. By the formula of Euler `q_1 q_2 = 0`. If `q_1 = 0 ≠ q_2`, then `dq_1 = 0`, that is `4z_1³ + 2z_2³ = 0` and `6 z_1 z_2² = 0`, so `z = 0`; the case
`q_2 = 0 ≠ q_1` is the same. If both are `0`, then `z = 0`.
(b) `P(t z_2, z_2) = c z_2⁸ p(t)` with `p(t) = (t⁴ + 2t)(2t³ + 1)`. So on `{P = 1}` the coordinate `z_2` is not `0`, the ratio `t` is finite with `p(t) ≠ 0`, and each such `t` occurs with exactly the 8 values of `z_2` with `z_2⁸ = 1/(c p(t))`. The map is continuous, and it is open: through each point `z` there is a section
`t' ↦ (t' w, w)`, `w = z_2 (p(t)/p(t'))^(1/8)` with the principal root, which is continuous at `t`. So it induces a homeomorphism of the quotient.
(c) On `{P = 1}` the product `q_1 q_2` is the positive number `1/c`. Two numbers with a positive product are conjugate if and only if they have the same absolute value. As `q_1 = z_2⁴ (t⁴ + 2t)` and `q_2 = z_2⁴ (2t³ + 1)`, this is the equation for `t`.

FIDELITY. The bilinear form on `V_ℂ` is `⟨z, w⟩ = (c/2)(z_1 w_2 + z_2 w_1)` with a positive number `c` that depends on the scale of the coordinates; the statement is for each `c > 0`. The sphere is the one-point compactification `OnePoint ℂ`. `Fib c` is the Milnor fibre, `orb c` the relation of the orbits of `μ_8`, with the quotient topology on
the set of the classes; `Zer` is the set of the 8 points, and they are the zeros of `P` on the projective line. The rest of the properties of Theorem 1.2 for this `q`, the retraction and the homeomorphism of `Z` with the complex, is in the file on the link with Theorem 1.2. No other difference from the paper.

READER VERDICTS

* `quotient_picture`: SAME as its part of the printed statement 1.3: q, the formula of P, the quotient by mu_8 as the sphere without the 8 zeros, and Z given by equal absolute values and by the printed equation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankTwoQuotient
open Topology Filter Set

/-- the space `V_ℂ` with the coordinates `(z_1, z_2)` -/
abbrev V2 : Type := ℂ × ℂ
/-- the map `q = (z_1⁴ + 2 z_1 z_2³, z_2⁴ + 2 z_1³ z_2)` -/
def q (z : V2) : V2 := (z.1 ^ 4 + 2 * z.1 * z.2 ^ 3, z.2 ^ 4 + 2 * z.1 ^ 3 * z.2)
/-- the real space `V`: `z_2` is the conjugate of `z_1` -/
def V : Set V2 := {z | z.2 = (starRingEnd ℂ) z.1}
/-- the reflections of `W = S_3` -/
def refl (ξ : ℂ) (z : V2) : V2 := (ξ * z.2, ξ⁻¹ * z.1)
/-- the form `⟨q, q⟩`; the bilinear form is `⟨z, w⟩ = (c/2)(z_1 w_2 + z_2 w_1)` with a positive number `c` -/
def P (c : ℝ) (z : V2) : ℂ := c * ((q z).1 * (q z).2)

theorem q_refl {ξ : ℂ} (h : ξ ^ 3 = 1) (z : V2) : q (refl ξ z) = refl ξ (q z) := by
  have h0 : ξ ≠ 0 := by rintro rfl; norm_num at h
  have h1 : ξ⁻¹ ^ 3 = 1 := by rw [inv_pow, h, inv_one]
  have h2 : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ h0
  refine Prod.ext ?_ ?_
  · simp only [q, refl]
    linear_combination (ξ * z.2 ^ 4) * h + (2 * ξ * z.2 * z.1 ^ 3) * h1
  · simp only [q, refl]
    linear_combination (ξ⁻¹ * z.1 ^ 4) * h1 + (2 * ξ⁻¹ * z.2 ^ 3 * z.1) * h
theorem q_hom (r : ℂ) (z : V2) : q (r • z) = r ^ 4 • q z := by
  refine Prod.ext ?_ ?_ <;> simp only [q, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
theorem q_real {z : V2} (h : z ∈ V) : q z ∈ V := by
  change z.2 = _ at h
  change (q z).2 = (starRingEnd ℂ) (q z).1
  simp only [q, map_add, map_mul, map_pow, h, Complex.conj_conj, map_ofNat]; ring
theorem q_zero {z : V2} : q z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 : z.1 ^ 4 + 2 * z.1 * z.2 ^ 3 = 0 := congrArg Prod.fst h
    have h2 : z.2 ^ 4 + 2 * z.1 ^ 3 * z.2 = 0 := congrArg Prod.snd h
    have e1 : z.1 * (z.1 ^ 3 + 2 * z.2 ^ 3) = 0 := by linear_combination h1
    have e2 : z.2 * (z.2 ^ 3 + 2 * z.1 ^ 3) = 0 := by linear_combination h2
    have done : z.1 = 0 ∧ z.2 = 0 := by
      rcases mul_eq_zero.1 e1 with a | a <;> rcases mul_eq_zero.1 e2 with b | b
      · exact ⟨a, b⟩
      · rw [a] at b; exact ⟨a, pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination b)⟩
      · rw [b] at a; exact ⟨pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination a), b⟩
      · exact ⟨pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination (-1 / 3) * a + (2 / 3) * b), pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination (2 / 3) * a - (1 / 3) * b)⟩
    exact Prod.ext done.1 done.2
  · rintro rfl; simp [q]

theorem P_eq (c : ℝ) (z : V2) : P c z = c * ((z.1 ^ 4 + 2 * z.1 * z.2 ^ 3) * (z.2 ^ 4 + 2 * z.1 ^ 3 * z.2)) := rfl
theorem P_hom (c : ℝ) (r : ℂ) (z : V2) : P c (r • z) = r ^ 8 * P c z := by
  simp only [P, q_hom, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
theorem P_refl (c : ℝ) {ξ : ℂ} (h : ξ ^ 3 = 1) (z : V2) : P c (refl ξ z) = P c z := by
  have h0 : ξ ≠ 0 := by rintro rfl; norm_num at h
  simp only [P, q_refl h]; simp only [refl]; field_simp

/-- the partial derivatives of the two components -/
theorem q_fd (z v : V2) : HasFDerivAt q ((((4 * z.1 ^ 3 + 2 * z.2 ^ 3) • ContinuousLinearMap.fst ℂ ℂ ℂ + (6 * z.1 * z.2 ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    ((6 * z.1 ^ 2 * z.2) • ContinuousLinearMap.fst ℂ ℂ ℂ + (4 * z.2 ^ 3 + 2 * z.1 ^ 3) • ContinuousLinearMap.snd ℂ ℂ ℂ)) z := by
  have h1 : HasFDerivAt (fun z : V2 => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : V2 => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  refine HasFDerivAt.prodMk ?_ ?_
  · refine ((h1.pow 4).add ((h1.const_mul 2).mul (h2.pow 3))).congr_fderiv ?_
    ext <;> simp <;> ring
  · refine ((h2.pow 4).add (((h1.pow 3).const_mul 2).mul h2)).congr_fderiv ?_
    ext <;> simp <;> ring

/-- the only critical point of `P` is `0` -/
theorem P_crit {c : ℝ} (hc : 0 < c) (z : V2) : fderiv ℂ (P c) z = 0 ↔ z = 0 := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hq := q_fd z 0
  have hd : ∀ v : V2, fderiv ℂ (P c) z v = c * ((q z).1 * ((6 * z.1 ^ 2 * z.2) * v.1 + (4 * z.2 ^ 3 + 2 * z.1 ^ 3) * v.2) + (q z).2 * ((4 * z.1 ^ 3 + 2 * z.2 ^ 3) * v.1 + (6 * z.1 * z.2 ^ 2) * v.2)) := fun v => by
    have h1 := ((hq.fst.mul hq.snd).const_mul (c : ℂ)).fderiv
    have h2 : fderiv ℂ (P c) z = _ := h1
    rw [h2]; simp; ring
  constructor
  · intro h
    have hv : ∀ v : V2, (q z).1 * ((6 * z.1 ^ 2 * z.2) * v.1 + (4 * z.2 ^ 3 + 2 * z.1 ^ 3) * v.2) + (q z).2 * ((4 * z.1 ^ 3 + 2 * z.2 ^ 3) * v.1 + (6 * z.1 * z.2 ^ 2) * v.2) = 0 := fun v => by
      have := hd v; rw [h] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hc0
    -- the Euler formula
    have he : (q z).1 * (q z).2 = 0 := by
      have h1 := hv z
      have h2 : (6 * z.1 ^ 2 * z.2) * z.1 + (4 * z.2 ^ 3 + 2 * z.1 ^ 3) * z.2 = 4 * (q z).2 := by simp only [q]; ring
      have h3 : (4 * z.1 ^ 3 + 2 * z.2 ^ 3) * z.1 + (6 * z.1 * z.2 ^ 2) * z.2 = 4 * (q z).1 := by simp only [q]; ring
      rw [h2, h3] at h1
      linear_combination (1 / 8) * h1
    have a0 := hv (1, 0); have a1 := hv (0, 1)
    simp only [mul_one, mul_zero, add_zero, zero_add] at a0 a1
    refine q_zero.1 ?_
    by_contra hne
    have cube : ∀ {x : ℂ}, x ^ 3 = 0 → x = 0 := fun h => pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h
    rcases mul_eq_zero.1 he with h1 | h1
    · have h2 : (q z).2 ≠ 0 := fun h2 => hne (Prod.ext h1 h2)
      rw [h1, zero_mul, zero_add] at a0 a1
      have b0 := (mul_eq_zero.1 a0).resolve_left h2
      have b1 := (mul_eq_zero.1 a1).resolve_left h2
      have : z.1 = 0 ∨ z.2 = 0 := by
        rcases mul_eq_zero.1 b1 with h | h
        · exact Or.inl ((mul_eq_zero.1 h).resolve_left (by norm_num))
        · exact Or.inr (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)
      refine h2 ?_
      rcases this with h | h
      · rw [h] at b0
        have : z.2 = 0 := cube (by linear_combination (1 / 2) * b0)
        simp [q, h, this]
      · rw [h] at b0
        have : z.1 = 0 := cube (by linear_combination (1 / 4) * b0)
        simp [q, h, this]
    · have h2 : (q z).1 ≠ 0 := fun h2 => hne (Prod.ext h2 h1)
      rw [h1, zero_mul, add_zero] at a0 a1
      have b0 := (mul_eq_zero.1 a0).resolve_left h2
      have b1 := (mul_eq_zero.1 a1).resolve_left h2
      have : z.1 = 0 ∨ z.2 = 0 := by
        rcases mul_eq_zero.1 b0 with h | h
        · exact Or.inl (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 h).resolve_left (by norm_num)))
        · exact Or.inr h
      refine h2 ?_
      rcases this with h | h
      · rw [h] at b1
        have : z.2 = 0 := cube (by linear_combination (1 / 4) * b1)
        simp [q, h, this]
      · rw [h] at b1
        have : z.1 = 0 := cube (by linear_combination (1 / 2) * b1)
        simp [q, h, this]
  · rintro rfl
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hd]; simp [q]

/-! ### the quotient by `μ_8` -/

/-- the Milnor fibre `{P = 1}` -/
abbrev Fib (c : ℝ) : Type := {z : V2 // P c z = 1}
/-- the orbits of `μ_8` -/
def orb (c : ℝ) : Setoid (Fib c) where
  r z z' := ∃ w : ℂ, w ^ 8 = 1 ∧ z'.1 = w • z.1
  iseqv := ⟨fun z => ⟨1, by norm_num, (one_smul _ _).symm⟩, fun {z z'} ⟨w, h, e⟩ => ⟨w⁻¹, by rw [inv_pow, h, inv_one], by
      have h0 : w ≠ 0 := by rintro rfl; norm_num at h
      rw [e, smul_smul, inv_mul_cancel₀ h0, one_smul]⟩,
    fun {z z' z''} ⟨w, h, e⟩ ⟨w', h', e'⟩ => ⟨w' * w, by rw [mul_pow, h, h', one_mul], by rw [e', e, smul_smul]⟩⟩

/-- the ratio `t = z_1/z_2` of a point `≠ 0`, in the sphere `ℂ ∪ {∞}` -/
def ratio (z : V2) : OnePoint ℂ := if z.2 = 0 then OnePoint.infty else ((z.1 / z.2 : ℂ) : OnePoint ℂ)
/-- the points `0`, `∞` and the solutions of `t³ = -2` and `t³ = -1/2` -/
def Zer : Set (OnePoint ℂ) := insert OnePoint.infty ((fun t : ℂ => (t : OnePoint ℂ)) '' {t | t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2)})
theorem mem_Zer {t : ℂ} : (t : OnePoint ℂ) ∈ Zer ↔ t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2) := by
  unfold Zer
  rw [mem_insert_iff, or_iff_right (OnePoint.coe_ne_infty t), OnePoint.coe_injective.mem_set_image]; rfl

/-- `p(t) = (t⁴ + 2t)(2t³ + 1)`, so that `P(t z_2, z_2) = c z_2⁸ p(t)` -/
def pp (t : ℂ) : ℂ := (t ^ 4 + 2 * t) * (2 * t ^ 3 + 1)
theorem pp_zero {t : ℂ} : pp t = 0 ↔ t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2) := by
  have : pp t = t * (t ^ 3 + 2) * (2 * t ^ 3 + 1) := by unfold pp; ring
  rw [this, mul_eq_zero, mul_eq_zero, or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  · exact ⟨fun h => by linear_combination (1 / 2) * h, fun h => by linear_combination 2 * h⟩
theorem P_t (c : ℝ) (t w : ℂ) : P c (t * w, w) = c * w ^ 8 * pp t := by rw [P_eq]; unfold pp; ring

/-- the zeros of `P` on the projective line -/
theorem zero_iff {c : ℝ} (hc : 0 < c) {z : V2} (hz : z ≠ 0) : P c z = 0 ↔ ratio z ∈ Zer := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  unfold ratio
  split_ifs with h
  · refine ⟨fun _ => mem_insert _ _, fun _ => ?_⟩
    rw [P_eq, h]; ring
  · rw [mem_Zer, ← pp_zero]
    have h1 : z = (z.1 / z.2 * z.2, z.2) := Prod.ext (div_mul_cancel₀ _ h).symm rfl
    conv_lhs => rw [h1, P_t]
    rw [mul_eq_zero, or_iff_right (mul_ne_zero hc0 (pow_ne_zero _ h))]

theorem root_card {N : ℕ} (hN : 0 < N) {a : ℂ} (ha : a ≠ 0) : {t : ℂ | a * t ^ N = 1}.ncard = N := by
  classical
  have hp := Complex.isPrimitiveRoot_exp N hN.ne'
  have e : {t : ℂ | a * t ^ N = 1} = ((Polynomial.nthRoots N a⁻¹).toFinset : Set ℂ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN]
    constructor
    · intro h; exact eq_inv_of_mul_eq_one_right h
    · intro h; rw [h, mul_inv_cancel₀ ha]
  rw [e, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup (inv_ne_zero ha)), hp.card_nthRoots, ite_eq_left]
  exact IsAlgClosed.exists_pow_nat_eq _ hN

theorem cubes {a : ℂ} (ha : a ≠ 0) : {t : ℂ | t ^ 3 = a}.ncard = 3 := by
  refine Eq.trans (congrArg Set.ncard ?_) (root_card (N := 3) (by norm_num) (inv_ne_zero ha))
  ext t
  exact ⟨fun h => by change a⁻¹ * t ^ 3 = 1; rw [show t ^ 3 = a from h, inv_mul_cancel₀ ha], fun h => by
    have h : a⁻¹ * t ^ 3 = 1 := h
    change t ^ 3 = a
    rw [inv_mul_eq_one₀ ha] at h; exact h.symm⟩

theorem Zer_card : Zer.ncard = 8 := by
  have fin : ∀ {a : ℂ}, a ≠ 0 → {t : ℂ | t ^ 3 = a}.Finite := fun ha => Set.finite_of_ncard_ne_zero (by rw [cubes ha]; norm_num)
  have fA := fin (a := -2) (by norm_num); have fB := fin (a := -(1 / 2)) (by norm_num)
  have h1 : ({t | t ^ 3 = -2} ∪ {t | t ^ 3 = -(1 / 2)} : Set ℂ).ncard = 6 := by
    rw [ncard_union_eq (disjoint_left.2 fun t h h' => ?_) fA fB, cubes (by norm_num), cubes (by norm_num)]
    have h : t ^ 3 = -2 := h; have h' : t ^ 3 = -(1 / 2) := h'
    rw [h] at h'; norm_num at h'
  have h2 : ({t | t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2)} : Set ℂ) = insert 0 ({t | t ^ 3 = -2} ∪ {t | t ^ 3 = -(1 / 2)}) := rfl
  have h3 : ({t | t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2)} : Set ℂ).ncard = 7 := by
    rw [h2, ncard_insert_of_notMem _ (fA.union fB), h1]
    rintro (h | h)
    · have h : (0 : ℂ) ^ 3 = -2 := h; norm_num at h
    · have h : (0 : ℂ) ^ 3 = -(1 / 2) := h; norm_num at h
  have f3 : ({t | t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2)} : Set ℂ).Finite := by rw [h2]; exact (fA.union fB).insert 0
  unfold Zer
  rw [ncard_insert_of_notMem _ (f3.image _), ncard_image_of_injective _ OnePoint.coe_injective, h3]
  rintro ⟨t, -, h⟩; exact OnePoint.coe_ne_infty t h

theorem fib_ne {c : ℝ} (z : Fib c) : z.1.2 ≠ 0 := fun h => by
  have := z.2; rw [P_eq, h] at this; norm_num at this
theorem fib_ne' {c : ℝ} (z : Fib c) : z.1 ≠ 0 := fun h => fib_ne z (congrArg Prod.snd h)

/-- the map of the fibre to the sphere without the zeros of `P` -/
def tm {c : ℝ} (hc : 0 < c) (z : Fib c) : ↥(Zerᶜ) := ⟨ratio z.1, fun h => by
  have := (zero_iff hc (fib_ne' z)).2 h
  rw [z.2] at this; exact one_ne_zero this⟩
theorem tm_val {c : ℝ} (hc : 0 < c) (z : Fib c) : (tm hc z).1 = ((z.1.1 / z.1.2 : ℂ) : OnePoint ℂ) := if_neg (fib_ne z)

theorem tm_cont {c : ℝ} (hc : 0 < c) : Continuous (tm hc) := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ tm hc) = fun z : Fib c => ((z.1.1 / z.1.2 : ℂ) : OnePoint ℂ) := funext fun z => tm_val hc z
  rw [h]
  exact OnePoint.continuous_coe.comp ((continuous_fst.comp continuous_subtype_val).div (continuous_snd.comp continuous_subtype_val) fib_ne)

theorem tm_rel {c : ℝ} (hc : 0 < c) : orb c = Setoid.ker (tm hc) := by
  refine Setoid.ext fun z z' => ?_
  change (∃ w : ℂ, w ^ 8 = 1 ∧ z'.1 = w • z.1) ↔ tm hc z = tm hc z'
  constructor
  · rintro ⟨w, h, e⟩
    have h0 : w ≠ 0 := by rintro rfl; norm_num at h
    refine Subtype.ext ?_
    rw [tm_val, tm_val, e]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [mul_div_mul_left _ _ h0]
  · intro h
    have h1 := congrArg Subtype.val h
    rw [tm_val, tm_val] at h1
    have h1 : z.1.1 / z.1.2 = z'.1.1 / z'.1.2 := OnePoint.coe_injective h1
    have e2 := fib_ne z; have e2' := fib_ne z'
    have h3 : z'.1 = (z'.1.2 / z.1.2) • z.1 := by
      refine Prod.ext ?_ ?_
      · change z'.1.1 = z'.1.2 / z.1.2 * z.1.1
        rw [div_eq_div_iff e2 e2'] at h1; field_simp; linear_combination -h1
      · change z'.1.2 = z'.1.2 / z.1.2 * z.1.2
        rw [div_mul_cancel₀ _ e2]
    refine ⟨z'.1.2 / z.1.2, ?_, h3⟩
    have h4 := z'.2
    rw [h3, P_hom, z.2, mul_one] at h4; exact h4

/-- the set `ℂ` without the finite zeros -/
theorem coe_open : IsOpenEmbedding (fun t : ℂ => (t : OnePoint ℂ)) := OnePoint.isOpenEmbedding_coe

theorem tm_open {c : ℝ} (hc : 0 < c) : IsOpenQuotientMap (tm hc) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  -- a point of the sphere without the zeros is a number `t` with `p(t) ≠ 0`
  have fin : ∀ y : ↥(Zerᶜ), ∃ t : ℂ, y.1 = (t : OnePoint ℂ) ∧ pp t ≠ 0 := fun y => by
    obtain ⟨y, hy⟩ := y
    induction y using OnePoint.rec with
    | infty => exact absurd (mem_insert _ _) hy
    | coe t => exact ⟨t, rfl, fun h => hy (mem_Zer.2 (pp_zero.1 h))⟩
  choose τ hτ hp using fin
  have τc : Continuous τ := by
    refine coe_open.isInducing.continuous_iff.2 ?_
    have : ((fun t : ℂ => (t : OnePoint ℂ)) ∘ τ) = Subtype.val := funext fun y => (hτ y).symm
    rw [this]; exact continuous_subtype_val
  have ppc : Continuous pp := by unfold pp; fun_prop
  have hr : ∀ x : ℂ, (x ^ ((8 : ℕ) : ℂ)⁻¹) ^ 8 = x := fun x => Complex.cpow_nat_inv_pow x (by norm_num)
  refine ⟨fun y => ?_, tm_cont hc, IsOpenMap.of_sections fun z => ?_⟩
  · let w : ℂ := ((c * pp (τ y))⁻¹) ^ ((8 : ℕ) : ℂ)⁻¹
    have hw : w ^ 8 = (c * pp (τ y))⁻¹ := hr _
    have h1 : P c (τ y * w, w) = 1 := by
      rw [P_t, hw, mul_right_comm, mul_inv_cancel₀ (mul_ne_zero hc0 (hp y))]
    refine ⟨⟨_, h1⟩, Subtype.ext ?_⟩
    have h0 : w ≠ 0 := fun h => by rw [P_t, h] at h1; norm_num at h1
    rw [tm_val, hτ y]
    change ((τ y * w / w : ℂ) : OnePoint ℂ) = _
    rw [mul_div_cancel_right₀ _ h0]
  · -- the section through `z`
    have ht : τ (tm hc z) = z.1.1 / z.1.2 := OnePoint.coe_injective ((hτ _).symm.trans (tm_val hc z))
    have hz2 := fib_ne z
    have e1 : z.1 = (z.1.1 / z.1.2 * z.1.2, z.1.2) := Prod.ext (div_mul_cancel₀ _ hz2).symm rfl
    have hz : (c : ℂ) * z.1.2 ^ 8 * pp (τ (tm hc z)) = 1 := by rw [ht, ← P_t, ← e1, z.2]
    let ρ : ↥(Zerᶜ) → ℂ := fun y => (pp (τ (tm hc z)) / pp (τ y)) ^ ((8 : ℕ) : ℂ)⁻¹
    have hρ : ∀ y, ρ y ^ 8 * pp (τ y) = pp (τ (tm hc z)) := fun y => by
      change ((_ : ℂ) ^ ((8 : ℕ) : ℂ)⁻¹) ^ 8 * _ = _
      rw [hr, div_mul_cancel₀ _ (hp y)]
    have hρ0 : ∀ y, ρ y ≠ 0 := fun y h => hp (tm hc z) (by rw [← hρ y, h]; ring)
    have hs : ∀ y, P c (τ y * (z.1.2 * ρ y), z.1.2 * ρ y) = 1 := fun y => by
      rw [P_t, mul_pow]; refine Eq.trans ?_ hz; rw [← hρ y]; ring
    refine ⟨fun y => ⟨_, hs y⟩, ?_, ?_, fun y => Subtype.ext ?_⟩
    · have ρc : ContinuousAt ρ (tm hc z) := by
        refine ContinuousAt.cpow (continuousAt_const.div (ppc.comp τc).continuousAt (hp _)) continuousAt_const ?_
        change pp (τ (tm hc z)) / pp (τ (tm hc z)) ∈ _
        rw [div_self (hp _)]; exact Complex.one_mem_slitPlane
      have h1 : ContinuousAt (fun y => (τ y * (z.1.2 * ρ y), z.1.2 * ρ y)) (tm hc z) := (τc.continuousAt.mul (continuousAt_const.mul ρc)).prodMk (continuousAt_const.mul ρc)
      exact (IsInducing.subtypeVal (t := {z : V2 | P c z = 1})).continuousAt_iff.2 h1
    · refine Subtype.ext ?_
      have h1 : ρ (tm hc z) = 1 := by change (_ / _ : ℂ) ^ _ = _; rw [div_self (hp _), Complex.one_cpow]
      change (τ (tm hc z) * (z.1.2 * ρ (tm hc z)), z.1.2 * ρ (tm hc z)) = z.1
      rw [h1, mul_one, ht, ← e1]
    · rw [tm_val, hτ y]
      change ((τ y * (z.1.2 * ρ y) / (z.1.2 * ρ y) : ℂ) : OnePoint ℂ) = _
      rw [mul_div_cancel_right₀ _ (mul_ne_zero hz2 (hρ0 y))]

theorem quot_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsQuotientMap f) (s : Setoid X) (hs : s = Setoid.ker f) :
    ∃ e : Quotient s ≃ₜ Y, ∀ x, e (Quotient.mk s x) = f x := by
  subst hs
  let f' : C(X, Y) := ⟨f, hf.continuous⟩
  exact ⟨IsQuotientMap.homeomorph (f := f') hf, fun x => rfl⟩

/-! ### the set `Z` -/

/-- two numbers with a positive product are conjugate if and only if they have the same absolute value -/
theorem conj_iff {a b : ℂ} {r : ℝ} (hr : 0 < r) (h : a * b = r) : b = (starRingEnd ℂ) a ↔ ‖a‖ = ‖b‖ := by
  constructor
  · rintro rfl; exact (Complex.norm_conj a).symm
  · intro h1
    have ha : a ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact hr.ne (by exact_mod_cast h)
    have h2 : (‖a‖ ^ 2 : ℝ) = r := by
      have := congrArg norm h
      rwa [norm_mul, ← h1, Complex.norm_real, Real.norm_of_nonneg hr.le, ← pow_two] at this
    have h3 : a * (starRingEnd ℂ) a = r := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
    exact mul_left_cancel₀ ha (h.trans h3.symm)

/-- a point of the fibre is in `Z` if and only if the components of `q` have the same absolute value, and this is an equation for `t` -/
theorem mem_Z {c : ℝ} (hc : 0 < c) (z : Fib c) : (q z.1 ∈ V ↔ ‖(q z.1).1‖ = ‖(q z.1).2‖) ∧
    (‖(q z.1).1‖ = ‖(q z.1).2‖ ↔ ‖(z.1.1 / z.1.2) ^ 4 + 2 * (z.1.1 / z.1.2)‖ = ‖2 * (z.1.1 / z.1.2) ^ 3 + 1‖) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have h2 := fib_ne z
  constructor
  · refine conj_iff (inv_pos.2 hc) ?_
    have h1 : (c : ℂ) * ((q z.1).1 * (q z.1).2) = 1 := z.2
    rw [Complex.ofReal_inv]
    exact eq_inv_of_mul_eq_one_right h1
  · have e1 : (q z.1).1 = z.1.2 ^ 4 * ((z.1.1 / z.1.2) ^ 4 + 2 * (z.1.1 / z.1.2)) := by simp only [q]; field_simp
    have e2 : (q z.1).2 = z.1.2 ^ 4 * (2 * (z.1.1 / z.1.2) ^ 3 + 1) := by simp only [q]; field_simp; ring
    rw [e1, e2, norm_mul, norm_mul, mul_right_inj' (norm_ne_zero_iff.2 (pow_ne_zero _ h2))]

/-- **Example 1.3**, the map `q`, the form `P` and the quotient. Hand proof and fidelity: the head of the file. -/
theorem quotient_picture {c : ℝ} (hc : 0 < c) :
    -- `q` is equivariant, homogeneous of degree `4 = D/2`, real on `V` and zero only at `0`
    ((∀ ξ : ℂ, ξ ^ 3 = 1 → ∀ z, q (refl ξ z) = refl ξ (q z)) ∧ (∀ (r : ℂ) z, q (r • z) = r ^ 4 • q z) ∧ (∀ z ∈ V, q z ∈ V) ∧ ∀ z, q z = 0 ↔ z = 0) ∧
    -- `P = ⟨q, q⟩` is a positive multiple of the product of the components, and it is a good form of degree 8
    ((∀ z, P c z = c * ((z.1 ^ 4 + 2 * z.1 * z.2 ^ 3) * (z.2 ^ 4 + 2 * z.1 ^ 3 * z.2))) ∧ (∀ (r : ℂ) z, P c (r • z) = r ^ 8 * P c z) ∧
      (∀ ξ : ℂ, ξ ^ 3 = 1 → ∀ z, P c (refl ξ z) = P c z) ∧ ∀ z, fderiv ℂ (P c) z = 0 ↔ z = 0) ∧
    -- the 8 zeros of `P`
    (Zer.ncard = 8 ∧ ∀ z : V2, z ≠ 0 → (P c z = 0 ↔ ratio z ∈ Zer)) ∧
    -- the ratio identifies the quotient with the sphere without the zeros
    (∃ e : Quotient (orb c) ≃ₜ ↥(Zerᶜ), ∀ z : Fib c, (e (Quotient.mk (orb c) z)).1 = ((z.1.1 / z.1.2 : ℂ) : OnePoint ℂ)) ∧
    -- `Z`, and its image in the sphere
    (∀ z : Fib c, (q z.1 ∈ V ↔ ‖(q z.1).1‖ = ‖(q z.1).2‖) ∧ (‖(q z.1).1‖ = ‖(q z.1).2‖ ↔ ‖(z.1.1 / z.1.2) ^ 4 + 2 * (z.1.1 / z.1.2)‖ = ‖2 * (z.1.1 / z.1.2) ^ 3 + 1‖)) ∧
    (fun z : Fib c => (z.1.1 / z.1.2 : ℂ)) '' {z | q z.1 ∈ V} = {t : ℂ | ‖t ^ 4 + 2 * t‖ = ‖2 * t ^ 3 + 1‖} := by
  obtain ⟨e, he⟩ := quot_homeo (tm_open hc).isQuotientMap (orb c) (tm_rel hc)
  refine ⟨⟨fun ξ h => q_refl h, q_hom, fun z => q_real, fun z => q_zero⟩, ⟨P_eq c, P_hom c, fun ξ h => P_refl c h, P_crit hc⟩, ⟨Zer_card, fun z => zero_iff hc⟩,
    ⟨e, fun z => by rw [he, tm_val]⟩, mem_Z hc, ?_⟩
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_Z hc z).2.1 ((mem_Z hc z).1.1 hz)
  · intro ht
    have ht : ‖t ^ 4 + 2 * t‖ = ‖2 * t ^ 3 + 1‖ := ht
    have h1 : (t : OnePoint ℂ) ∈ Zerᶜ := fun h => by
      have h2 := mem_Zer.1 h
      rcases h2 with h2 | h2 | h2
      · rw [h2] at ht; norm_num at ht
      · rw [show t ^ 4 + 2 * t = t * (t ^ 3 + 2) by ring, h2] at ht; norm_num at ht
      · rw [show t ^ 4 + 2 * t = t * (t ^ 3 + 2) by ring, h2] at ht
        norm_num at ht
        rw [ht] at h2; norm_num at h2
    obtain ⟨z, hz⟩ := (tm_open hc).surjective ⟨_, h1⟩
    have h2 : (z.1.1 / z.1.2 : ℂ) = t := OnePoint.coe_injective ((tm_val hc z).symm.trans (congrArg Subtype.val hz))
    exact ⟨z, (mem_Z hc z).1.2 ((mem_Z hc z).2.2 (by rw [h2]; exact ht)), h2⟩
end MilnorFibres.RankTwoQuotient
end
#print axioms MilnorFibres.RankTwoQuotient.quotient_picture
