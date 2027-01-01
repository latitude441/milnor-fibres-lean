/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.RootSets
public import Library.MilnorBase.Noncrossing.InvariantTheory

@[expose] public section

/-!
# The fixed space, invariants on it, and power sums

HAND PROOF. `H` is a finite group of pairs `(w, z)`, `w ∈ W` and `z` a scalar, that act by `x ↦ z w
x`; `E` is its fixed space, `s = dim E`, and `e` is the order of the group of the scalars `z`.

(1) `gen_ex`: a finite group of scalars is cyclic, so some `(w, z) ∈ H` has a scalar of order `e`
that generates all scalars. On `E` the element `w` is the multiplication by `z⁻¹`. `sum_zero`: for
`e ≥ 2` the sum of the scalars over `H` is `0`, as it does not change when it is multiplied by a
scalar that is not `1`.

(2) `three_le`: for `e ≤ 2` the scalars are `±1`, so the conjugate of `E` is `E`. `two_s`: for `e ≥
3` the vectors of `E` and those of its conjugate have different eigenvalues for the `w` of (1), so
the two spaces have the intersection `0` and `2 s ≤ n`.

(3) `deg_dvd`: an invariant form `f` of degree `b` with `f(x) ≠ 0`, `x ∈ E`, has `f(x) = f(w x) =
z^(-b) f(x)`, so `e` divides `b`.

(4) `deg_min`: let `f` be an invariant form of degree `b > 0` with `f(x) ≠ 0`. If all basic
invariants `p_i` with `p_i(x) ≠ 0` had a degree larger than `b`, then on the line `t x` the
polynomial `f(t x) = t^b f(x)` would be a polynomial in terms that are divisible by `t^(b + 1)`, and
so constant modulo `t^(b + 1)`, a contradiction.

(5) `power`: let `Y` be a finite stable spanning set such that all products of different vectors are
equal, or such that `b` is even and `y`, `y'` are orthogonal for `y ≠ ±y'`. Let `e` divide `b` and
`e ≥ 3`. For `y ∈ Y` put `A(y) = ∑_{(w, z) ∈ H} z w y`, a vector of `E`. As `Y` spans and the sum
over `H` is the multiplication by `|H|` on `E ≠ 0`, some `x₀ = A(y₀)` is not `0`. Let `c₁ = ⟪y₀,
x₀⟫`. For `y = w y₀` with `(w, z) ∈ H` one has `⟪y, x₀⟫ = z c₁`, so `c₁ ≠ 0`: else `x₀` would be
orthogonal to its conjugate. For all other `y` (up to the sign in the second case) the products with
the `w y₀` are constant, and by (1) `⟪y, x₀⟫ = 0`. As `z^b = 1`, each term of `∑_y ⟪y, x₀⟫^b` is `0`
or `c₁^b`, and at least one is `c₁^b`. So this invariant form is not `0` at `x₀`.

(6) `integ`, `card_I`: each polynomial `f` is a root of the monic polynomial `∏_w (X - f ∘ w)`,
whose coefficients are invariant. So all polynomials are integral over the ring of the `p_i`.
Restrict to `E`: the polynomial ring in `s` variables is algebraic over the ring of the restrictions
of the `p_i`. If these are `0` for `i` not in `I`, the transcendence degree gives `s ≤ |I|`.

FIDELITY. This is a support file for the proof of Proposition 7.13. It does not state the
proposition.

Proposition 7.13, part A: the fixed space, invariants on it, and power sums.
-/
noncomputable section
namespace MilnorFibres.Degrees
open MvPolynomial Module Matrix NCL FOLDU
open scoped RealInnerProductSpace
variable {n : ℕ}

/-- `⟨y, x⟩` for `y ∈ V`, `x ∈ V_ℂ` (bilinear) -/
def br (y : EV n) (x : Fin n → ℂ) : ℂ := cr y.ofLp ⬝ᵥ x
theorem br_apply (y : EV n) (x : Fin n → ℂ) : br y x = ∑ i, (y i : ℂ) * x i := rfl
theorem br_add (y : EV n) (x x' : Fin n → ℂ) : br y (x + x') = br y x + br y x' := dotProduct_add _ _ _
theorem br_smul (y : EV n) (c : ℂ) (x : Fin n → ℂ) : br y (c • x) = c * br y x := by unfold br; rw [dotProduct_smul, smul_eq_mul]
theorem br_sum (y : EV n) {ι : Type} (s : Finset ι) (f : ι → Fin n → ℂ) : br y (∑ i ∈ s, f i) = ∑ i ∈ s, br y (f i) := by unfold br; rw [dotProduct_sum]
theorem br_neg (y : EV n) (x : Fin n → ℂ) : br (-y) x = -br y x := by rw [br_apply, br_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
theorem br_cr (y u : EV n) : br y (cr u.ofLp) = ((⟪y, u⟫ : ℝ) : ℂ) := by unfold br; rw [cr_dot, inner_dot]
theorem act_cr (g : EV n ≃ₗᵢ[ℝ] EV n) (u : EV n) : cmat g *ᵥ cr u.ofLp = cr (g u).ofLp := by rw [cmat_cr, mat_ofLp]
theorem split (x : Fin n → ℂ) : x = cr (WithLp.toLp 2 (re' x) : EV n).ofLp + Complex.I • cr (WithLp.toLp 2 (im' x) : EV n).ofLp := re_im x
theorem br_act (g : EV n ≃ₗᵢ[ℝ] EV n) (y : EV n) (x : Fin n → ℂ) : br (g y) (cmat g *ᵥ x) = br y x := by
  have h : ∀ u v : EV n, br (g y) (cmat g *ᵥ (cr u.ofLp + Complex.I • cr v.ofLp)) = br y (cr u.ofLp + Complex.I • cr v.ofLp) := fun u v => by
    rw [mulVec_add, mulVec_smul, act_cr, act_cr, br_add, br_add, br_smul, br_smul, br_cr, br_cr, br_cr, br_cr, g.inner_map_map, g.inner_map_map]
  rw [split x]; exact h _ _
theorem act_ext {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ u : EV n, A *ᵥ cr u.ofLp = B *ᵥ cr u.ofLp) (x : Fin n → ℂ) : A *ᵥ x = B *ᵥ x := by
  rw [split x, mulVec_add, mulVec_smul, mulVec_add, mulVec_smul, h, h]
theorem act_mul (g h : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℂ) : cmat (g * h) *ᵥ x = cmat g *ᵥ (cmat h *ᵥ x) := by
  rw [mulVec_mulVec]
  exact act_ext (fun u => by rw [← mulVec_mulVec, act_cr, act_cr, act_cr]; rfl) x
theorem act_one (x : Fin n → ℂ) : cmat (1 : EV n ≃ₗᵢ[ℝ] EV n) *ᵥ x = x := by
  refine (act_ext (B := 1) (fun u => by rw [act_cr, one_mulVec]; rfl) x).trans (one_mulVec x)
/-- conjugation -/
def cj (x : Fin n → ℂ) : Fin n → ℂ := fun i => (starRingEnd ℂ) (x i)
theorem cj_cj (x : Fin n → ℂ) : cj (cj x) = x := funext fun i => Complex.conj_conj _
theorem cj_smul (c : ℂ) (x : Fin n → ℂ) : cj (c • x) = (starRingEnd ℂ) c • cj x := funext fun i => map_mul _ _ _
theorem cj_act (g : EV n ≃ₗᵢ[ℝ] EV n) (x : Fin n → ℂ) : cj (cmat g *ᵥ x) = cmat g *ᵥ cj x := funext fun i => by
  simp [cj, cmat, mulVec, dotProduct]
theorem cj_cr (u : EV n) : cj (cr u.ofLp) = cr u.ofLp := funext fun i => Complex.conj_ofReal _
theorem br_cj (y : EV n) (x : Fin n → ℂ) : br y (cj x) = (starRingEnd ℂ) (br y x) := by
  rw [br_apply, br_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => by simp [cj]
theorem cj_sum {ι : Type} (s : Finset ι) (f : ι → Fin n → ℂ) : cj (∑ i ∈ s, f i) = ∑ i ∈ s, cj (f i) := funext fun j => by simp [cj]
theorem pos_self {x : Fin n → ℂ} (hx : x ≠ 0) : cj x ⬝ᵥ x ≠ 0 := by
  intro h
  refine hx (funext fun i => ?_)
  have h1 : cj x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    unfold dotProduct cj; push_cast; exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [h1] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 (Complex.ofReal_eq_zero.1 h) i (Finset.mem_univ i)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- the fixed space `E_H` of a group `H` of pairs `(w, z)`, `(w, z) x = z w x` -/
def FE (H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {x | ∀ q ∈ H, (q.2 : ℂ) • (cmat q.1 *ᵥ x) = x}
  add_mem' hx hy q hq := by rw [mulVec_add, smul_add, hx q hq, hy q hq]
  zero_mem' q _ := by rw [mulVec_zero, smul_zero]
  smul_mem' c x hx q hq := by rw [mulVec_smul, smul_comm, hx q hq]
variable {H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)}
theorem mem_FE {x : Fin n → ℂ} : x ∈ FE H ↔ ∀ q ∈ H, (q.2 : ℂ) • (cmat q.1 *ᵥ x) = x := Iff.rfl
theorem FE_eig {x : Fin n → ℂ} (hx : x ∈ FE H) {q : (EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ} (hq : q ∈ H) : cmat q.1 *ᵥ x = ((q.2⁻¹ : ℂˣ) : ℂ) • x := by
  have := hx q hq
  conv_rhs => rw [← this]
  rw [smul_smul, Units.inv_mul, one_smul]

/-- the order of the image of `H` in the scalars -/
def eo (H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)) : ℕ := Nat.card (H.map (MonoidHom.snd _ _))

section Img
variable [Finite H]
instance : Finite (H.map (MonoidHom.snd (EV n ≃ₗᵢ[ℝ] EV n) ℂˣ)) := Finite.of_surjective (fun q : H => (⟨q.1.2, q.1, q.2, rfl⟩ : H.map (MonoidHom.snd _ _))) (by
  rintro ⟨_, q, hq, rfl⟩; exact ⟨⟨q, hq⟩, rfl⟩)
theorem eo_pos : 0 < eo H := Nat.card_pos
theorem pow_eo {q : (EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ} (hq : q ∈ H) : (q.2 : ℂ) ^ eo H = 1 := by
  have h1 : (⟨q.2, q, hq, rfl⟩ : H.map (MonoidHom.snd _ _)) ^ eo H = 1 := pow_card_eq_one'
  have h2 := congrArg (fun z : H.map (MonoidHom.snd (EV n ≃ₗᵢ[ℝ] EV n) ℂˣ) => ((z.1 : ℂˣ) : ℂ)) h1
  simpa using h2
/-- an element of `H` whose scalar has the order `e` and generates all scalars -/
theorem gen_ex (H : Subgroup ((EV n ≃ₗᵢ[ℝ] EV n) × ℂˣ)) [Finite H] : ∃ q ∈ H, IsPrimitiveRoot ((q.2⁻¹ : ℂˣ) : ℂ) (eo H) ∧ ∀ q' ∈ H, ∃ k : ℕ, ((q'.2⁻¹ : ℂˣ) : ℂ) = ((q.2⁻¹ : ℂˣ) : ℂ) ^ k := by
  haveI : IsCyclic (H.map (MonoidHom.snd (EV n ≃ₗᵢ[ℝ] EV n) ℂˣ)) := inferInstance
  obtain ⟨⟨z, q, hq, hz⟩, hg⟩ := IsCyclic.exists_generator (α := H.map (MonoidHom.snd (EV n ≃ₗᵢ[ℝ] EV n) ℂˣ))
  have ho : orderOf z = eo H := by
    have := orderOf_eq_card_of_forall_mem_zpowers hg
    refine Eq.trans ?_ this; exact (Subgroup.orderOf_mk z _).symm
  have hz : q.2 = z := hz
  refine ⟨q, hq, ?_, fun q' hq' => ?_⟩
  · rw [hz, IsPrimitiveRoot.coe_units_iff, ← ho, ← orderOf_inv]; exact IsPrimitiveRoot.orderOf _
  · obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (hg ⟨q'.2, q', hq', rfl⟩)
    refine ⟨k, ?_⟩
    have hk' : z ^ k = q'.2 := congrArg Subtype.val hk
    rw [hz, ← hk', ← inv_pow]; push_cast; rfl
/-- the scalars sum to 0 over `H` -/
theorem sum_zero [Fintype H] (he : 2 ≤ eo H) : ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) = 0 := by
  obtain ⟨q, hq, hp, -⟩ := gen_ex H
  have h1 : ((q.2 : ℂˣ) : ℂ) ≠ 1 := fun h => by
    have : ((q.2⁻¹ : ℂˣ) : ℂ) = 1 := by rw [Units.val_inv_eq_inv_val, h, inv_one]
    rw [this] at hp
    have := hp.eq_orderOf; rw [orderOf_one] at this; omega
  have h2 : ((q.2 : ℂˣ) : ℂ) * ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) = ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨q, hq⟩ : H)) _ _ fun q' => by simp
  have h3 : (((q.2 : ℂˣ) : ℂ) - 1) * ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) = 0 := by rw [sub_mul, h2, one_mul, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h1)

/-- `e ≥ 3` when `E` is not real -/
theorem three_le (hr : ¬ ∀ x ∈ FE H, cj x ∈ FE H) : 3 ≤ eo H := by
  by_contra h
  refine hr fun x hx q hq => ?_
  have h1 : ((q.2 : ℂˣ) : ℂ) ^ 2 = 1 := by
    have h2 := pow_eo hq
    have h3 := eo_pos (H := H)
    obtain h4 | h4 : eo H = 1 ∨ eo H = 2 := by omega
    · rw [h4, pow_one] at h2; rw [h2, one_pow]
    · rwa [h4] at h2
  have h5 : (starRingEnd ℂ) ((q.2 : ℂˣ) : ℂ) = q.2 := by
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h1) with h | h <;> rw [h] <;> simp
  rw [← cj_act, ← h5, ← cj_smul, hx q hq]

/-- a homogeneous invariant that is not 0 on `E` has a degree divisible by `e` -/
theorem deg_dvd {f : MvPolynomial (Fin n) ℂ} {b : ℕ} (hf : f.IsHomogeneous b) (hi : ∀ q ∈ H, ∀ x, eval (cmat q.1 *ᵥ x) f = eval x f) {x : Fin n → ℂ} (hx : x ∈ FE H) (h0 : eval x f ≠ 0) : eo H ∣ b := by
  obtain ⟨q, hq, hp, -⟩ := gen_ex H
  have h1 := hi q hq x
  rw [FE_eig hx hq, MILROT.ev_smul hf] at h1
  exact hp.dvd_of_pow_eq_one _ (mul_right_cancel₀ h0 (h1.trans (one_mul _).symm))

/-- `E` and its conjugate are independent, so `2 s ≤ n` -/
theorem two_s (he : 3 ≤ eo H) : 2 * finrank ℂ (FE H) ≤ n := by
  obtain ⟨q, hq, hp, -⟩ := gen_ex H
  let E1 : Submodule ℝ (Fin n → ℂ) := (FE H).restrictScalars ℝ
  let c : (Fin n → ℂ) ≃ₗ[ℝ] (Fin n → ℂ) := { toFun := cj, invFun := cj, left_inv := cj_cj, right_inv := cj_cj, map_add' := fun x y => funext fun i => map_add _ _ _, map_smul' := fun r x => funext fun i => by simp [cj] }
  let E2 : Submodule ℝ (Fin n → ℂ) := E1.map (c : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ))
  have hd : Disjoint E1 E2 := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨y, hy, rfl⟩
    have h1 := FE_eig (H := H) (show cj y ∈ FE H from hx) hq
    have h2 := congrArg cj (FE_eig (H := H) (show y ∈ FE H from hy) hq)
    rw [cj_act, h1, cj_smul] at h2
    by_contra h0
    have h3 : ((q.2⁻¹ : ℂˣ) : ℂ) = (starRingEnd ℂ) ((q.2⁻¹ : ℂˣ) : ℂ) := by
      have h4 : (((q.2⁻¹ : ℂˣ) : ℂ) - (starRingEnd ℂ) ((q.2⁻¹ : ℂˣ) : ℂ)) • cj y = 0 := by rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h0)
    have h5 : ((q.2⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
      have h6 := Complex.mul_conj ((q.2⁻¹ : ℂˣ) : ℂ)
      rw [← h3, Complex.normSq_eq_norm_sq, hp.norm'_eq_one (by omega)] at h6
      rw [sq, h6]; simp
    have := Nat.le_of_dvd two_pos (hp.dvd_of_pow_eq_one _ h5); omega
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hd
  have h2 : finrank ℝ E2 = finrank ℝ E1 := LinearEquiv.finrank_map_eq c E1
  have h3 : finrank ℝ E1 = 2 * finrank ℂ (FE H) := finrank_real_of_complex (FE H)
  have h4 : finrank ℝ (Fin n → ℂ) = 2 * n := by rw [finrank_real_of_complex]; simp
  rw [h2, h3, h4] at h1
  omega
end Img

/-- **an invariant of positive degree that is not 0 at `x` has at least the degree of some basic invariant that is not 0 at `x`** -/
theorem deg_min {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv W p d) {f : MvPolynomial (Fin n) ℂ} {b : ℕ} (hb : 0 < b) (hf : f.IsHomogeneous b)
    (hi : ∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) f = eval x f) {x : Fin n → ℂ} (h0 : eval x f ≠ 0) : ∃ i, eval x (p i) ≠ 0 ∧ d i ≤ b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQ⟩ := hp.gen f hi
  -- along the line `t x`
  let c : Fin n → Polynomial ℂ := fun i => Polynomial.C (eval x (p i)) * Polynomial.X ^ d i
  let I : Ideal (Polynomial ℂ) := Ideal.span {(Polynomial.X : Polynomial ℂ) ^ (b + 1)}
  have h1 : aeval c Q = Polynomial.C (eval x f) * Polynomial.X ^ b := by
    refine Polynomial.funext fun t => ?_
    have h2 : Polynomial.eval t (aeval c Q) = eval (fun i => Polynomial.eval t (c i)) Q := by
      have := MvPolynomial.map_aeval c (Polynomial.evalRingHom t) Q
      simp only [Polynomial.coe_evalRingHom] at this
      rw [this]
      have h3 : (Polynomial.evalRingHom t).comp (algebraMap ℂ (Polynomial ℂ)) = RingHom.id ℂ := RingHom.ext fun z => by simp
      rw [h3]; rfl
    have h3 : (fun i => Polynomial.eval t (c i)) = fun i => eval (t • x) (p i) := funext fun i => by
      simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [MILROT.ev_smul (hp.hom i), mul_comm]
    rw [h2, h3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm, ← MILROT.ev_smul hf, hQ]
    rw [aeval_def, eval₂_eq_eval_map]
    have : ∀ y : Fin n → ℂ, eval y (aeval p Q) = eval (fun i => eval y (p i)) Q := fun y => by
      have := MvPolynomial.map_aeval p (eval y) Q
      rw [this]
      have h3 : (eval y).comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) = RingHom.id ℂ := RingHom.ext fun z => by simp
      rw [h3]; rfl
    rw [← eval₂_eq_eval_map, ← aeval_def, this]
  have h4 : ∀ i, Ideal.Quotient.mk I (c i) = 0 := fun i => by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    by_cases h : eval x (p i) = 0
    · simp [c, h]
    · exact Dvd.dvd.mul_left (pow_dvd_pow _ (hcon i h)) _
  have h5 : Ideal.Quotient.mk I (aeval c Q) = Ideal.Quotient.mk I (Polynomial.C (constantCoeff Q)) := by
    have h6 := MvPolynomial.map_aeval c (Ideal.Quotient.mk I) Q
    rw [h6, show (fun i => Ideal.Quotient.mk I (c i)) = fun _ => 0 from funext h4]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq_eval_map]
    have : eval (fun _ : Fin n => (0 : Polynomial ℂ ⧸ I)) = constantCoeff := MvPolynomial.eval_zero'
    rw [this, MvPolynomial.constantCoeff_map]
    rfl
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, h1] at h5
  have h7 := (Polynomial.X_pow_dvd_iff.1 h5) b (Nat.lt_succ_self b)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, Polynomial.coeff_C_of_ne_zero hb.ne', sub_zero] at h7
  exact h0 h7

section Sum
variable [Finite H]
/-- **invariants from small sets**: a finite stable spanning set `Y` with constant products, or with `Y = -Y` and orthogonal distinct lines -/
theorem power {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} (hH : ∀ q ∈ H, q.1 ∈ W) (he : 3 ≤ eo H) (hE : FE H ≠ ⊥) {Y : Set (EV n)} (hY : Y.Finite) (hsp : Submodule.span ℝ Y = ⊤) (hW : ∀ g ∈ W, ∀ y ∈ Y, g y ∈ Y) {b : ℕ} (hb0 : 0 < b) (hb : eo H ∣ b)
    (hc : (∃ c : ℝ, ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = c) ∨ (Even b ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y ≠ -y' → ⟪y, y'⟫ = 0))) :
    ∃ f : MvPolynomial (Fin n) ℂ, f.IsHomogeneous b ∧ (∀ g ∈ W, ∀ x, eval (cmat g *ᵥ x) f = eval x f) ∧ ∃ x ∈ FE H, eval x f ≠ 0 := by
  classical
  letI := Fintype.ofFinite H
  let A : EV n → Fin n → ℂ := fun y => ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) • cr (q.1.1 y).ofLp
  have AE : ∀ y, A y ∈ FE H := fun y q hq => by
    simp only [A]
    rw [mulVec_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨q, hq⟩ : H)) _ _ fun q' => ?_
    rw [mulVec_smul, act_cr, smul_smul]; simp
  -- some orbit sum is not zero
  obtain ⟨y0, hy0, hx0⟩ : ∃ y ∈ Y, A y ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : ∀ y, A y = 0 := fun y => by
      have : y ∈ Submodule.span ℝ Y := by rw [hsp]; trivial
      induction this using Submodule.span_induction with
      | mem y hy => exact h y hy
      | zero => simp only [A]; refine Finset.sum_eq_zero fun q _ => ?_; rw [map_zero]; funext i; simp [cr]
      | add y y' _ _ e e' =>
        have : A (y + y') = A y + A y' := by
          simp only [A]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [← smul_add, map_add]; congr 1; funext i; simp [cr]
        rw [this, e, e', add_zero]
      | smul c y _ e =>
        have : A (c • y) = (c : ℂ) • A y := by
          simp only [A]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          rw [smul_comm, map_smul]; congr 1; funext i; simp [cr]
        rw [this, e, smul_zero]
    refine hE ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have h2 : ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) • (cmat q.1.1 *ᵥ x) = 0 := by
      have h3 : ∑ q : H, ((q.1.2 : ℂˣ) : ℂ) • (cmat q.1.1 *ᵥ x) = A (WithLp.toLp 2 (re' x)) + Complex.I • A (WithLp.toLp 2 (im' x)) := by
        simp only [A]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        conv_lhs => rw [split x, mulVec_add, mulVec_smul, act_cr, act_cr, smul_add, smul_comm _ Complex.I]
      rw [h3, h1, h1, smul_zero, add_zero]
    rw [Finset.sum_congr rfl fun q _ => hx q.1 q.2, Finset.sum_const, Finset.card_univ] at h2
    have h3 : (Fintype.card H : ℂ) • x = 0 := by rw [← h2]; exact (Nat.cast_smul_eq_nsmul ℂ _ _)
    exact (smul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set x0 := A y0 with hx0'
  have x0E : x0 ∈ FE H := AE y0
  set c1 := br y0 x0 with hc1
  have orb : ∀ q : H, br (q.1.1 y0) x0 = ((q.1.2 : ℂˣ) : ℂ) * c1 := fun q => by
    conv_lhs => rw [← x0E q.1 q.2, br_smul, br_act]
  have c1ne : c1 ≠ 0 := fun h => by
    refine pos_self hx0 ?_
    have h1 : cj x0 = ∑ q : H, (starRingEnd ℂ) ((q.1.2 : ℂˣ) : ℂ) • cr (q.1.1 y0).ofLp := by
      rw [hx0']; simp only [A]; rw [cj_sum]; exact Finset.sum_congr rfl fun q _ => by rw [cj_smul, cj_cr]
    rw [h1, sum_dotProduct]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_dotProduct]
    have := orb q
    unfold br at this
    rw [this, h, mul_zero, smul_zero]
  have hs0 := sum_zero (H := H) (by omega)
  -- outside the orbit
  have out : ∀ y ∈ Y, (∀ q : H, y ≠ q.1.1 y0) → (Even b → ∀ q : H, y ≠ -(q.1.1 y0)) → br y x0 = 0 := fun y hy h1 h2 => by
    have h3 : ∃ c : ℝ, ∀ q : H, ⟪y, q.1.1 y0⟫ = c := by
      rcases hc with ⟨c, hc⟩ | ⟨h, hc⟩
      · exact ⟨c, fun q => hc y hy _ (hW _ (hH _ q.2) _ hy0) (h1 q)⟩
      · exact ⟨0, fun q => hc y hy _ (hW _ (hH _ q.2) _ hy0) (h1 q) (h2 h q)⟩
    obtain ⟨c, hc⟩ := h3
    rw [hx0']; simp only [A]
    rw [br_sum]
    simp only [br_smul, br_cr, hc]
    rw [← Finset.sum_mul, hs0, zero_mul]
  -- each summand is 0 or `c1^b`
  have val : ∀ y ∈ Y, br y x0 ^ b = 0 ∨ br y x0 ^ b = c1 ^ b := fun y hy => by
    have ht : ∀ q : H, (((q.1.2 : ℂˣ) : ℂ)) ^ b = 1 := fun q => by obtain ⟨k, rfl⟩ := hb; rw [pow_mul, pow_eo q.2, one_pow]
    by_cases h1 : ∃ q : H, y = q.1.1 y0
    · obtain ⟨q, rfl⟩ := h1
      right; rw [orb, mul_pow, ht, one_mul]
    · push Not at h1
      by_cases h2 : Even b ∧ ∃ q : H, y = -(q.1.1 y0)
      · obtain ⟨he, q, rfl⟩ := h2
        right; rw [br_neg, orb, he.neg_pow, mul_pow, ht, one_mul]
      · left
        rw [out y hy h1 fun he q h => h2 ⟨he, q, h⟩]
        exact zero_pow hb0.ne'
  have ev : ∀ x : Fin n → ℂ, eval x (∑ y ∈ hY.toFinset, (∑ i, C ((y i : ℝ) : ℂ) * X i) ^ b) = ∑ y ∈ hY.toFinset, br y x ^ b := fun x => by
    rw [map_sum]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_pow, map_sum, br_apply]; congr 1; exact Finset.sum_congr rfl fun i _ => by simp
  refine ⟨∑ y ∈ hY.toFinset, (∑ i, C ((y i : ℝ) : ℂ) * X i) ^ b, ?_, fun g hg x => ?_, x0, x0E, ?_⟩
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
  · rw [ev]
    obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 0 < k ∧ ∑ y ∈ hY.toFinset, br y x0 ^ b = (k : ℂ) * c1 ^ b := by
      refine ⟨(hY.toFinset.filter fun y => br y x0 ^ b = c1 ^ b).card, Finset.card_pos.2 ⟨y0, Finset.mem_filter.2 ⟨hY.mem_toFinset.2 hy0, rfl⟩⟩, ?_⟩
      rw [← Finset.sum_filter_add_sum_filter_not hY.toFinset (fun y => br y x0 ^ b = c1 ^ b)]
      rw [Finset.sum_congr rfl fun y hy => (Finset.mem_filter.1 hy).2, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_eq_zero fun y hy => (val y (hY.mem_toFinset.1 (Finset.mem_filter.1 hy).1)).resolve_right (Finset.mem_filter.1 hy).2, add_zero]
    rw [hk2]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hk1.ne') (pow_ne_zero _ c1ne)
end Sum
section Count
variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)} [Finite W]
/-- the orbit polynomial: each polynomial is integral over the invariants -/
theorem integ {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv W p d) (x : MvPolynomial (Fin n) ℂ) :
    ∃ q : Polynomial (MvPolynomial (Fin n) ℂ), q.Monic ∧ Polynomial.eval₂ (aeval p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom x q = 0 := by
  classical
  have := Fintype.ofFinite W
  let Q : Polynomial (MvPolynomial (Fin n) ℂ) := ∏ w : W, (Polynomial.X - Polynomial.C (NCL.sub (cmat w.1) x))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _
  have hss : ∀ u w : W, NCL.sub (cmat u.1) (NCL.sub (cmat w.1) x) = NCL.sub (cmat (w * u).1) x := fun u w => MvPolynomial.funext fun z => by
    rw [NCL.eval_sub, NCL.eval_sub, NCL.eval_sub]; exact congrArg (fun v => eval v x) (act_mul w.1 u.1 z).symm
  have hg : ∀ u : W, ∃ g : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ, ∀ f, g f = NCL.sub (cmat u.1) f := fun u =>
    ⟨(aeval (fun i => ∑ j, C (cmat u.1 i j) * X j) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom, fun _ => rfl⟩
  have hQi : ∀ (u : W) (g : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ), (∀ f, g f = NCL.sub (cmat u.1) f) → Q.map g = Q := fun u g hg => by
    have key : ∀ w : W, (Polynomial.X - Polynomial.C (NCL.sub (cmat w.1) x)).map g = Polynomial.X - Polynomial.C (NCL.sub (cmat (w * u).1) x) := fun w => by
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg, hss]
    simp only [Q, Polynomial.map_prod, key]
    exact Equiv.prod_comp (Equiv.mulRight u) (fun w : W => Polynomial.X - Polynomial.C (NCL.sub (cmat w.1) x))
  have hl : Q ∈ Polynomial.lifts (aeval p : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    obtain ⟨q, hq⟩ := hp.gen (Q.coeff k) (fun u hu z => by
      obtain ⟨g, hg⟩ := hg ⟨u, hu⟩
      have h1 := congrArg (fun q => Polynomial.coeff q k) (hQi ⟨u, hu⟩ g hg)
      simp only [Polynomial.coeff_map, hg] at h1
      rw [← NCL.eval_sub, h1])
    exact ⟨q, hq.symm⟩
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQm
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (1 : W)) ?_
  have : NCL.sub (cmat (1 : W).1) x = x := MvPolynomial.funext fun z => by rw [NCL.eval_sub]; exact congrArg (fun v => eval v x) (act_one z)
  rw [this]; simp

/-- **at least `s` basic invariants are not 0 on `E`** (transcendence degree) -/
theorem card_I {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv W p d) (E : Submodule ℂ (Fin n → ℂ)) {I : Finset (Fin n)} (hI : ∀ i, i ∉ I → ∀ x ∈ E, eval x (p i) = 0) :
    finrank ℂ E ≤ I.card := by
  classical
  let b := Module.finBasis ℂ E
  let P := MvPolynomial (Fin (finrank ℂ E)) ℂ
  let L : (Fin (finrank ℂ E) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := E.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hLi : Function.Injective L := E.injective_subtype.comp b.equivFun.symm.injective
  let res : MvPolynomial (Fin n) ℂ →ₐ[ℂ] P := aeval fun i => ∑ j, C (LinearMap.toMatrix' L i j) * X j
  have ev : ∀ f t, eval t (res f) = eval (L t) f := fun f t => by
    have h1 := MvPolynomial.map_aeval (fun i => (∑ j, C (LinearMap.toMatrix' L i j) * X j : P)) (eval t) f
    refine h1.trans ?_
    have h3 : (eval t).comp (algebraMap ℂ P) = RingHom.id ℂ := RingHom.ext fun z => by simp [P]
    rw [h3]
    change eval₂ (RingHom.id ℂ) _ f = eval₂ (RingHom.id ℂ) _ f
    congr 1; funext i
    rw [← LinearMap.toMatrix'_mulVec L t, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul]; congr 1 <;> [exact eval_C _; exact eval_X _]
  have hsurj : Function.Surjective res := by
    obtain ⟨K, hK⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hLi)
    rw [← AlgHom.range_eq_top, eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine ⟨∑ i, C (LinearMap.toMatrix' K j i) * X i, MvPolynomial.funext fun t => ?_⟩
    have h1 : eval t (res (∑ i, C (LinearMap.toMatrix' K j i) * X i)) = K (L t) j := by
      rw [ev, ← LinearMap.toMatrix'_mulVec K (L t)]; simp [mulVec, dotProduct]
    refine h1.trans ?_
    rw [show K (L t) = t from congrArg (fun l => l t) hK, eval_X]
  let S : Set P := (fun i => res (p i)) '' (I : Set (Fin n))
  have hr : ∀ q : MvPolynomial (Fin n) ℂ, res (aeval p q) ∈ Algebra.adjoin ℂ S := fun q => by
    have h1 : res (aeval p q) = aeval (fun i => res (p i)) q := by
      have := MvPolynomial.map_aeval p (res : MvPolynomial (Fin n) ℂ →+* P) q
      refine this.trans ?_
      have h3 : (res : MvPolynomial (Fin n) ℂ →+* P).comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) = algebraMap ℂ P := RingHom.ext fun z => res.commutes z
      rw [h3]; rfl
    rw [h1]
    have h2 : (aeval (fun i => res (p i)) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] P).range ≤ Algebra.adjoin ℂ S := by
      rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ I
      · exact Algebra.subset_adjoin ⟨i, hi, rfl⟩
      · have : res (p i) = 0 := MvPolynomial.funext fun t => by rw [ev, map_zero]; exact hI i hi _ (b.equivFun.symm t).2
        change res (p i) ∈ _
        rw [this]; exact zero_mem _
    exact h2 ⟨q, rfl⟩
  have alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ S) P := by
    refine ⟨fun x => ?_⟩
    obtain ⟨f, rfl⟩ := hsurj x
    obtain ⟨q, hq, h0⟩ := integ hp f
    let ψ : MvPolynomial (Fin n) ℂ →+* Algebra.adjoin ℂ S := ((res.comp (aeval p)).codRestrict _ hr).toRingHom
    have : IsIntegral (Algebra.adjoin ℂ S) (res f) := by
      refine ⟨q.map ψ, hq.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have h1 := congrArg res h0
      rw [map_zero] at h1
      rw [← h1]
      exact (Polynomial.hom_eval₂ q _ (res : MvPolynomial (Fin n) ℂ →+* P) f).symm
    exact this.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ S
  rw [MvPolynomial.trdeg_of_isDomain] at h1
  have h2 : Cardinal.mk S ≤ (I.card : Cardinal) := by
    refine Cardinal.mk_image_le.trans ?_
    simp
  have h3 := h1.trans h2
  simp only [Cardinal.mk_fin, Cardinal.lift_natCast, Nat.cast_le] at h3
  exact h3
end Count
end MilnorFibres.Degrees
