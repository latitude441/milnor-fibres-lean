/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.RelNear

/-!
# Remark 2.7: the fixed points of the gradient depend on the good form

From the paper on parking complexes and Milnor fibres of reflection groups. The claims of the remark, in the order of the text:

(a) The Milnor fibres of all good forms for `(W, m)` are `G`-equivariantly diffeomorphic (`good_diffeo`).
(b) For the gradient of a polynomial `P` for the bilinear form `Σ x_i y_i`, the fixed points are the critical points of `P(x) - ½⟨x, x⟩` (`fix_crit`).
(c) Let `W` be the group of the signed permutations of the coordinates `x, y`, and `m = 2`, so `D = 10`. Put `s = x² + y²`, `P = x¹⁰ + y¹⁰` (here `F`) and `Q = s⁵ + s x⁴ y⁴`. Both are good forms.
(d) `∇P` has 81 fixed points, all simple. `∇Q` has 49, not all simple. A fixed point is simple if the differential there does not have the eigenvalue `1`.
(e) Both gradients are systems of `(W, 2)`, and only the first is reduced. So the `G`-equivariant diffeomorphism type of the Milnor fibre does not determine whether the gradient system is reduced.
(f) A fixed point of the gradient of a form `f` is a zero of `x ∂_y f - y ∂_x f`, and this polynomial is `10xy(y⁸ - x⁸)` for `P` and `4s x³y³(x² - y²)` for `Q`. It vanishes on ten lines for `P` and on six lines for `Q`.
(g) On each of these lines `∇f(v) = λ(v) v` with `λ(v) ≠ 0` for `v ≠ 0`, and `λ` is homogeneous of degree 8. So each line contains 8 fixed points `≠ 0`.
(h) The differential of `∇P` at a fixed point is diagonal, and its entries are `0` or `9`. The differential of `∇Q` at the fixed points `(t, 0)`, `10t⁸ = 1`, is diagonal with the entries `9` and `1`.

HAND PROOF.
(a) The finite group `G` keeps an inner product of `V_ℂ`. In orthonormal coordinates both forms are polynomials whose only critical point is `0`, and `G` acts by unitary maps. Lemma 2.6 (`Z2PENCIL.pencil`) gives a homeomorphism `φ` of `ℂ^N` with `φ(0) = 0` that commutes with `G`, is real-analytic in both
directions off `0`, and carries the first form to the second.
(b) The partial derivatives of `P - ½ Σ x_i²` are `∂_i P - x_i`.
(c) Formulas: `P_x = 10x⁹`, `P_y = 10y⁹`, `Q_x = 10x s⁴ + 2x⁵y⁴ + 4s x³y⁴`, `Q_y = 10y s⁴ + 2x⁴y⁵ + 4s x⁴y³`. An element of `G` maps `s` to `z² s` and `(xy)⁴` to `z⁸ (xy)⁴`, and `z¹⁰ = 1`; so both forms are invariant. If `∇P = 0`, then `x = y = 0`. Let `∇Q = 0`. Then `s x³y³(x² - y²) = 0`. If `x = 0`, then
`Q_y = 10y⁹ = 0`. If `y = 0`, then `Q_x = 10x⁹ = 0`. If `s = 0`, then `y⁴ = x⁴` and `Q_x = 2x⁹ = 0`. If `y² = x²`, then `Q_x = 170x⁹ = 0`. In each case `x = y = 0`.
(d) Let `T` be a map with `T(tx) = t⁹ T(x)`, and let `v_j`, `j ∈ J`, be nonzero vectors on pairwise different lines with `T(v_j) = μ_j v_j`, `μ_j ≠ 0`, such that each fixed point is on one of these lines. Then `t v_j` with `t ≠ 0` is a fixed point if and only if `μ_j t⁸ = 1`, so `T` has `8|J| + 1` fixed points
(`fix_count`). A fixed point is on one of the lines of (f). For `P` each `μ_j` is `10`. For `Q` it is `10` at `(1,0)` and `(0,1)`, `170` at `(1,u)` with `u² = 1`, and `2` at `(1,u)` with `u² = -1`. The numbers are `8·10 + 1` and `8·6 + 1`. Simple: by (h).
(e) The gradient of an invariant polynomial commutes with the orthogonal group `W`; its coordinates have degree `9 = 2·4 + 1`, and its only zero is `0` by (c).
(f) If `∇f(x, y) = (x, y)`, then `x ∂_y f - y ∂_x f = xy - yx = 0`. The zeros of the first form in the projective line are `(1:0)`, `(0:1)` and `(1:u)` with `u⁸ = 1`; those of the second are `(1:0)`, `(0:1)` and `(1:u)` with `u⁴ = 1`.
(g) If `v_0 ∂_1 f(v) = v_1 ∂_0 f(v)`, then `∇f(v)` is a multiple of `v`, and it is not `0` as `f` is good. `∇f(tv) = t⁹ ∇f(v) = t⁸ λ(v) · tv`.
(h) The second derivatives of `P` are `90x⁸`, `0`, `90y⁸`. At a fixed point `10x⁹ = x`, so `90x⁸` is `0` or `9`, and the same holds for `y`. Those of `Q` at `(t, 0)` are `90t⁸`, `0` and `10t⁸`.

FIDELITY. `V2` is `ℂ²` as the functions on `Fin 2`, `E2` the same space with the Hermitian norm. `G` is the group of the maps `x ↦ z (e_i x_(σ i))_i` with `σ` a permutation of the two coordinates, `e_i = ±1`, `z¹⁰ = 1`, that is `W × μ_10` acting on `ℂ²`; `sp σ e` is the signed permutation. The Coxeter number of type
`B_2` is `4`, so `D = 2·4 + 2 = 10` and the degree of a system of `(W, 2)` is `2·4 + 1 = 9`; these two numbers stand in the statements. `IsSystem` is the definition of a system in the cited paper on the parking conjecture: equivariant, coordinates homogeneous polynomials of degree `9`, only zero `0`; it is reduced if all
fixed points are simple. "Diffeomorphic" is stated as: a homeomorphism of the whole space, real-analytic in both directions off `0`, commutes with `G` and maps one fibre onto the other; `0` is on no fibre, and the fibres are closed submanifolds, so the restriction is the diffeomorphism of the text. `dirs P` is the set of
the points of the projective line on which the homogeneous polynomial `P` is `0`. The cited formula in (f) (Abo, Seigal, Sturmfels) is proved. In (a) `W` is any finite Coxeter group with its geometric representation and `D ≥ 2`. No other difference from the paper.

READER VERDICTS

* `good_diffeo`: STRONGER than the printed statement 2.7: First sentence: the fibres of any two good forms are G-equivariantly diffeomorphic, by a map of the whole space; also for reducible W. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `fix_crit`: SAME as the printed statement 2.7: Fixed points of the gradient = critical points of P - <x,x>/2, in orthonormal coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `gradient_remark`: SAME as the printed statement 2.7: The B_2 example in full: 81 simple and 49 not all simple fixed points, the two polynomials, 10 and 6 lines, 8 points on each line, the differentials, and the diffeomorphism. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.Gradients
section Pencil
open MILROT
open MvPolynomial (eval pderiv)
open scoped ContDiff
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the first sentence of Remark 2.7: the Milnor fibres of two good forms are `G`-equivariantly diffeomorphic -/
theorem good_diffeo {D : ℕ} (hD : 2 ≤ D) {P Q : MvPolynomial B ℂ} (hP : IsGood cs D P) (hQ : IsGood cs D Q) :
    ∃ φ : (B → ℂ) ≃ₜ (B → ℂ), φ 0 = 0 ∧ ContDiffOn ℝ ω φ {0}ᶜ ∧ ContDiffOn ℝ ω φ.symm {0}ᶜ ∧ (∀ (g : GG cs D) x, φ (g • x) = g • φ x) ∧
      φ '' {x | eval x P = 1} = {x | eval x Q = 1} := by
  haveI : NeZero D := ⟨by omega⟩
  let E := Eu (GG cs D) B
  let ι : E ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := (stdOrthonormalBasis ℂ E).repr
  -- a form in orthonormal coordinates
  have key : ∀ {P : MvPolynomial B ℂ}, IsGood cs D P → ∃ p : MvPolynomial (Fin (Module.finrank ℂ E)) ℂ, p.IsHomogeneous D ∧ Z2PENCIL.OnlyCrit p ∧ ∀ y, Z2PENCIL.fn p y = evE (GG cs D) P (ι.symm y) := fun {P} hP => by
    obtain ⟨p, hp, ep⟩ := polF (G := GG cs D) hP.hom
    let K : (Fin (Module.finrank ℂ E) → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (N3RATL.crd E).toLinearMap ∘ₗ ι.symm.toLinearEquiv.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ E) → ℂ)).symm.toLinearMap
    obtain ⟨p', h1, h2⟩ : ∃ p' : MvPolynomial (Fin (Module.finrank ℂ E)) ℂ, p'.IsHomogeneous D ∧ ∀ z, eval z p' = eval (K z) p := by
      refine ⟨N3LAST.lsub (LinearMap.toMatrix' K) p, N3LAST.lsub_homog _ hp, fun z => ?_⟩
      rw [N3LAST.eval_lsub, LinearMap.toMatrix'_mulVec]
    have h3 : ∀ y, Z2PENCIL.fn p' y = evE (GG cs D) P (ι.symm y) := fun y => by unfold Z2PENCIL.fn; rw [h2, ep]; rfl
    refine ⟨p', h1, fun y => ⟨fun h => ?_, fun h => ?_⟩, h3⟩
    · by_contra hy
      have h4 : evE (GG cs D) P = Z2PENCIL.fn p' ∘ ι.toContinuousLinearEquiv := funext fun x => by
        rw [Function.comp_apply, h3]; exact congrArg _ (ι.symm_apply_apply x).symm
      refine fdE (hP.goodF (by omega)) (ι.symm y) (fun h0 => hy (by rw [← ι.apply_symm_apply y, h0, map_zero])) ?_
      rw [h4, fderiv_comp (ι.symm y) (((Z2PENCIL.fn_cd p').differentiable (by simp)) _) ι.toContinuousLinearEquiv.differentiableAt]
      have : ι.toContinuousLinearEquiv (ι.symm y) = y := ι.apply_symm_apply y
      rw [this, h, ContinuousLinearMap.zero_comp]
    · subst h
      refine (Z2PENCIL.fn_fd p' 0).2 fun i => ?_
      obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
      have k1 : (pderiv i p').IsHomogeneous (k + 1) := h1.pderiv
      have k2 := MILROT.ev_smul k1 (0 : ℂ) (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).ofLp
      rw [zero_pow (by omega), zero_mul] at k2
      rwa [show (0 : ℂ) • (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).ofLp = (0 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).ofLp from zero_smul ℂ _] at k2
  obtain ⟨p, p1, p2, p3⟩ := key hP
  obtain ⟨q, q1, q2, q3⟩ := key hQ
  -- the group as unitary maps
  let act : GG cs D →* (E ≃ₗᵢ[ℂ] E) :=
    { toFun := fun g => { toFun := fun x => g • x, invFun := fun x => g⁻¹ • x, map_add' := smul_add g, map_smul' := fun c x => N3RATL.UA.comm g c x, left_inv := inv_smul_smul g, right_inv := smul_inv_smul g, norm_map' := fun x => N3RATL.UA.nrm g x }
      map_one' := LinearIsometryEquiv.ext fun x => by change (1 : GG cs D) • x = x; exact one_smul _ x
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => mul_smul g h x }
  let act' : GG cs D →* (EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))) :=
    { toFun := fun g => ι.symm.trans ((act g).trans ι)
      map_one' := LinearIsometryEquiv.ext fun x => by change ι (act 1 (ι.symm x)) = x; rw [map_one]; exact ι.apply_symm_apply x
      map_mul' := fun g h => LinearIsometryEquiv.ext fun x => by
        change ι (act (g * h) (ι.symm x)) = ι (act g (ι.symm (ι (act h (ι.symm x)))))
        rw [map_mul, ι.symm_apply_apply]; rfl }
  have ha : ∀ g x, ι.symm (act' g x) = g • ι.symm x := fun g x => ι.symm_apply_apply _
  have inv : ∀ {P : MvPolynomial B ℂ} (hP : IsGood cs D P) (g : GG cs D) (x : E), evE (GG cs D) P (g • x) = evE (GG cs D) P x := fun hP g x => hP.inv' g x
  haveI : Finite act'.range := Finite.of_surjective act'.rangeRestrict act'.rangeRestrict_surjective
  obtain ⟨-, φ, f0, f1, f2, f3, f4, -⟩ := Z2PENCIL.pencil hD act'.range p1 q1 (by rintro _ ⟨g, rfl⟩ x; rw [p3, p3, ha, inv hP]) (by rintro _ ⟨g, rfl⟩ x; rw [q3, q3, ha, inv hQ]) p2 q2
  let u : E ≃ₜ E := ι.toHomeomorph.trans (φ.trans ι.symm.toHomeomorph)
  have hu : ∀ x, evE (GG cs D) Q (u x) = evE (GG cs D) P x := fun x => by
    change evE (GG cs D) Q (ι.symm (φ (ι x))) = _
    rw [← q3, f4, p3, ι.symm_apply_apply]
  have hug : ∀ (g : GG cs D) (x : E), u (g • x) = g • u x := fun g x => by
    change ι.symm (φ (ι (g • x))) = g • ι.symm (φ (ι x))
    rw [← ha, ← f3 _ ⟨g, rfl⟩]
    congr 2
    change _ = ι (g • ι.symm (ι x)); rw [ι.symm_apply_apply]
  -- the coordinates of the simple roots
  let l : E →L[ℂ] (B → ℂ) := ⟨euL, euL_c⟩
  let l' : (B → ℂ) →L[ℂ] E := ⟨euL', euL'_c⟩
  let e : (B → ℂ) ≃ₜ E := { toFun := l', invFun := l, left_inv := fun x => rfl, right_inv := fun x => rfl, continuous_toFun := l'.continuous, continuous_invFun := l.continuous }
  have sm : ∀ ψ : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃ₜ EuclideanSpace ℂ (Fin (Module.finrank ℂ E)), ContDiffOn ℝ ω ψ {0}ᶜ → ContDiffOn ℝ ω (fun x : B → ℂ => l (ι.symm (ψ (ι (l' x))))) {0}ᶜ := fun ψ hψ => by
    let L1 : (B → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) := (ι.toContinuousLinearEquiv : E →L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E))).comp l'
    let L2 : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] (B → ℂ) := l.comp (ι.symm.toContinuousLinearEquiv : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℂ] E)
    have k1 : ContDiff ℝ ω fun x : B → ℂ => ι (l' x) := (L1.contDiff (n := ω)).restrict_scalars ℝ
    have k2 : ContDiff ℝ ω fun y => l (ι.symm y) := (L2.contDiff (n := ω)).restrict_scalars ℝ
    refine k2.comp_contDiffOn (hψ.comp k1.contDiffOn fun x hx h => hx ?_)
    have h1 : l' x = 0 := by
      have h2 : ι (l' x) = 0 := h
      simpa using h2
    exact congrArg l h1
  refine ⟨e.trans (u.trans e.symm), ?_, sm φ f1, sm φ.symm f2, fun g x => hug g (l' x), ?_⟩
  · change l (ι.symm (φ (ι (l' 0)))) = 0
    rw [map_zero, map_zero, f0, map_zero, map_zero]
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact (hu (l' x)).trans hx
    · intro hy
      refine ⟨(e.trans (u.trans e.symm)).symm y, ?_, Homeomorph.apply_symm_apply _ y⟩
      have h1 := hu (u.symm (l' y))
      rw [Homeomorph.apply_symm_apply] at h1
      exact h1.symm.trans hy
end Pencil
end MilnorFibres.Gradients

open MvPolynomial Matrix
open scoped ContDiff
namespace MilnorFibres.Gradients

/-! ### Counting the fixed points of a homogeneous map by its eigenlines -/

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

theorem fix_count {E J : Type} [AddCommGroup E] [Module ℂ E] [Fintype J] {N : ℕ} (hN : 0 < N) (T : E → E)
    (hom : ∀ (t : ℂ) x, T (t • x) = t ^ (N + 1) • T x) (v : J → E) (μ : J → ℂ) (hv : ∀ j, v j ≠ 0) (hμ : ∀ j, μ j ≠ 0) (ev : ∀ j, T (v j) = μ j • v j)
    (ind : ∀ i j (t : ℂ), v i = t • v j → i = j) (all : ∀ x, T x = x → x ≠ 0 → ∃ j, ∃ t : ℂ, x = t • v j) :
    {x | T x = x}.ncard = Fintype.card J * N + 1 := by
  classical
  let S : J → Set ℂ := fun j => {t : ℂ | μ j * t ^ N = 1}
  have Sc : ∀ j, (S j).ncard = N := fun j => root_card hN (hμ j)
  have Sf : ∀ j, Finite (S j) := fun j => (Set.finite_of_ncard_ne_zero (by rw [Sc]; exact hN.ne')).to_subtype
  have S0 : ∀ j, ∀ t ∈ S j, t ≠ 0 := fun j t ht h0 => by
    have h1 : μ j * t ^ N = 1 := ht
    rw [h0, zero_pow hN.ne', mul_zero] at h1; exact zero_ne_one h1
  let f : Option (Σ j, S j) → E := fun o => o.elim 0 fun p => (p.2 : ℂ) • v p.1
  have T0 : T 0 = 0 := by have := hom 0 0; rwa [zero_smul, zero_pow (Nat.succ_ne_zero N), zero_smul] at this
  have fi : Function.Injective f := by
    rintro (_ | ⟨i, t, ht⟩) (_ | ⟨j, u, hu⟩) h
    · rfl
    · exact absurd h.symm (smul_ne_zero (S0 j u hu) (hv j))
    · exact absurd h (smul_ne_zero (S0 i t ht) (hv i))
    · have h1 : t • v i = u • v j := h
      have h2 : v i = (t⁻¹ * u) • v j := by rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (S0 i t ht), one_smul]
      obtain rfl := ind i j _ h2
      obtain rfl : t = u := smul_left_injective ℂ (hv i) h1
      rfl
  have fr : Set.range f = {x | T x = x} := by
    ext x; constructor
    · rintro ⟨(_ | ⟨j, t, ht⟩), rfl⟩
      · exact T0
      · show T (t • v j) = t • v j
        have h1 : μ j * t ^ N = 1 := ht
        rw [hom, ev, smul_smul, show t ^ (N + 1) * μ j = t * (μ j * t ^ N) by ring, h1, mul_one]
    · intro hx
      by_cases h0 : x = 0
      · exact ⟨none, h0.symm⟩
      · obtain ⟨j, t, rfl⟩ := all x hx h0
        have t0 : t ≠ 0 := fun h => h0 (by rw [h, zero_smul])
        have h1 : T (t • v j) = t • v j := hx
        rw [hom, ev, smul_smul] at h1
        have h2 : t ^ (N + 1) * μ j = t := smul_left_injective ℂ (hv j) h1
        exact ⟨some ⟨j, t, mul_left_cancel₀ t0 (by rw [mul_one]; linear_combination h2)⟩, rfl⟩
  rw [← fr, ← Set.image_univ, Set.ncard_image_of_injective _ fi, Set.ncard_univ, Finite.card_option, Nat.card_sigma]
  simp [Nat.card_coe_set_eq, Sc]

/-! ### The two forms -/

abbrev V2 := Fin 2 → ℂ
abbrev E2 := EuclideanSpace ℂ (Fin 2)
/-- `x^2 + y^2` -/
def s : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1 ^ 2
/-- `x^10 + y^10` -/
def F : MvPolynomial (Fin 2) ℂ := X 0 ^ 10 + X 1 ^ 10
/-- `s^5 + s x^4 y^4` -/
def Q : MvPolynomial (Fin 2) ℂ := s ^ 5 + s * X 0 ^ 4 * X 1 ^ 4
/-- the gradient of `P` for the bilinear form `x x' + y y'` -/
def grad (P : MvPolynomial (Fin 2) ℂ) (x : V2) : V2 := fun i => eval x (pderiv i P)
/-- the angular polynomial `x P_y - y P_x` -/
def ang (P : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ := X 0 * pderiv 1 P - X 1 * pderiv 0 P
theorem F0 (x : V2) : grad F x 0 = 10 * x 0 ^ 9 := by simp [grad, F, pderiv_X]
theorem F1 (x : V2) : grad F x 1 = 10 * x 1 ^ 9 := by simp [grad, F, pderiv_X]
theorem Q0 (x : V2) : grad Q x 0 = 10 * x 0 * (x 0 ^ 2 + x 1 ^ 2) ^ 4 + 2 * x 0 ^ 5 * x 1 ^ 4 + 4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 ^ 3 * x 1 ^ 4 := by
  simp [grad, Q, s, pderiv_pow, pderiv_mul, pderiv_X]; ring
theorem Q1 (x : V2) : grad Q x 1 = 10 * x 1 * (x 0 ^ 2 + x 1 ^ 2) ^ 4 + 2 * x 0 ^ 4 * x 1 ^ 5 + 4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 ^ 4 * x 1 ^ 3 := by
  simp [grad, Q, s, pderiv_pow, pderiv_mul, pderiv_X]; ring

theorem angF : ang F = 10 * X 0 * X 1 * (X 1 ^ 8 - X 0 ^ 8) := by simp [ang, F, pderiv_pow, pderiv_X]; ring
theorem angQ : ang Q = 4 * s * X 0 ^ 3 * X 1 ^ 3 * (X 0 ^ 2 - X 1 ^ 2) := by simp [ang, Q, s, pderiv_pow, pderiv_mul, pderiv_X]; ring

theorem homF : F.IsHomogeneous 10 := ((isHomogeneous_X ℂ 0).pow 10).add ((isHomogeneous_X ℂ 1).pow 10)
theorem homs : s.IsHomogeneous 2 := ((isHomogeneous_X ℂ 0).pow 2).add ((isHomogeneous_X ℂ 1).pow 2)
theorem homQ : Q.IsHomogeneous 10 := (homs.pow 5).add ((homs.mul ((isHomogeneous_X ℂ 0).pow 4)).mul ((isHomogeneous_X ℂ 1).pow 4))

theorem ext2 {x y : V2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by ext i; fin_cases i <;> assumption

theorem critF {x : V2} (h : grad F x = 0) : x = 0 := by
  have h0 := congrFun h 0; have h1 := congrFun h 1
  rw [F0] at h0; rw [F1] at h1
  exact ext2 (by simpa using h0) (by simpa using h1)

/-- on the zeros of the angular polynomial of `Q` -/
theorem Qdir {x : V2} (h : x 0 * grad Q x 1 = x 1 * grad Q x 0) : x 0 = 0 ∨ x 1 = 0 ∨ x 0 ^ 2 + x 1 ^ 2 = 0 ∨ x 0 ^ 2 = x 1 ^ 2 := by
  rw [Q0, Q1] at h
  have h1 : (x 0 ^ 2 + x 1 ^ 2) * x 0 ^ 3 * x 1 ^ 3 * (x 0 ^ 2 - x 1 ^ 2) = 0 := by linear_combination h / 4
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inr (Or.inr (Or.inl h4))
      · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.1 h4)
    · exact Or.inr (Or.inl (pow_eq_zero_iff (by norm_num) |>.1 h3))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.1 h2)))

theorem critQ {x : V2} (h : grad Q x = 0) : x = 0 := by
  have h0 : grad Q x 0 = 0 := congrFun h 0
  have h1 : grad Q x 1 = 0 := congrFun h 1
  have hd := Qdir (x := x) (by rw [h0, h1, mul_zero, mul_zero])
  rw [Q0] at h0; rw [Q1] at h1
  rcases hd with a | a | a | a
  · refine ext2 a ?_
    rw [a] at h1
    have : x 1 ^ 9 = 0 := by linear_combination h1 / 10
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  · refine ext2 ?_ a
    rw [a] at h0
    have : x 0 ^ 9 = 0 := by linear_combination h0 / 10
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  · have b : x 1 ^ 2 = - x 0 ^ 2 := by linear_combination a
    have c : x 0 ^ 9 = 0 := by
      have e : x 1 ^ 4 = x 0 ^ 4 := by rw [show x 1 ^ 4 = (x 1 ^ 2) ^ 2 by ring, b]; ring
      rw [a, e] at h0; linear_combination h0 / 2
    have d : x 0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 c
    refine ext2 d ?_
    rw [d] at b; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [b]; ring)
  · have c : x 0 ^ 9 = 0 := by
      have e : x 1 ^ 4 = x 0 ^ 4 := by rw [show x 1 ^ 4 = (x 1 ^ 2) ^ 2 by ring, ← a]; ring
      rw [e, ← a] at h0; linear_combination h0 / 170
    have d : x 0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 c
    refine ext2 d ?_
    rw [d] at a; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by rw [← a]; ring)

/-! ### The eigenlines and the counts -/

/-- the points `(1,0)`, `(0,1)` and `(1, w^k)` for `k < r` -/
def pt (w : ℂ) (r : ℕ) : Fin 2 ⊕ Fin r → V2 := Sum.elim ![![1, 0], ![0, 1]] fun k => ![1, w ^ (k : ℕ)]

theorem pt_ne (w : ℂ) (r : ℕ) (j) : pt w r j ≠ 0 := by
  rcases j with j | k
  · fin_cases j
    · exact fun h => one_ne_zero (α := ℂ) (congrFun h 0)
    · exact fun h => one_ne_zero (α := ℂ) (congrFun h 1)
  · exact fun h => one_ne_zero (α := ℂ) (congrFun h 0)

theorem pt_ind {w : ℂ} {r : ℕ} (hr : r ≠ 0) (hw : IsPrimitiveRoot w r) (i j) (t : ℂ) (h : pt w r i = t • pt w r j) : i = j := by
  have w0 : ∀ k : ℕ, w ^ k ≠ 0 := fun k => pow_ne_zero _ (hw.ne_zero hr)
  have h0 := congrFun h 0; have h1 := congrFun h 1
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> simp [pt] at h0 h1 ⊢
  · fin_cases i <;> simp [pt] at h0 h1
    · rcases h1 with h1 | h1
      · rw [h1] at h0; exact absurd h0 one_ne_zero
      · exact absurd h1.1 (hw.ne_zero hr)
    · rw [← h0, zero_mul] at h1; exact absurd h1 one_ne_zero
  · fin_cases j <;> simp [pt] at h0 h1
    exact absurd h1.1 (hw.ne_zero hr)
  · simp [pt] at h0 h1
    rw [← h0, one_mul] at h1
    exact congrArg Sum.inr (Fin.ext (hw.pow_inj i.2 j.2 h1))

theorem pt_all {w : ℂ} {r : ℕ} (hr : r ≠ 0) (hw : IsPrimitiveRoot w r) {x : V2} (h : x 0 = 0 ∨ x 1 = 0 ∨ x 1 ^ r = x 0 ^ r) : ∃ j, ∃ t : ℂ, x = t • pt w r j := by
  by_cases a : x 0 = 0
  · exact ⟨Sum.inl 1, x 1, ext2 (by simp [pt, a]) (by simp [pt])⟩
  by_cases b : x 1 = 0
  · exact ⟨Sum.inl 0, x 0, ext2 (by simp [pt]) (by simp [pt, b])⟩
  have c : (x 1 / x 0) ^ r = 1 := by
    rw [div_pow, (h.resolve_left a).resolve_left b, div_self (pow_ne_zero _ a)]
  have : NeZero r := ⟨hr⟩
  obtain ⟨k, hk, e⟩ := hw.eq_pow_of_pow_eq_one c
  exact ⟨Sum.inr ⟨k, hk⟩, x 0, ext2 (by simp [pt]) (by simp [pt, e]; field_simp)⟩

theorem grad_hom {P : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hP : P.IsHomogeneous (d + 1)) (t : ℂ) (x : V2) : grad P (t • x) = t ^ d • grad P x := by
  ext i
  have h := MILROT.ev_smul (hP.pderiv (i := i)) t x
  simpa [grad] using h

theorem fixF : {x | grad F x = x}.ncard = 81 := by
  have hw := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have w8 := hw.pow_eq_one
  set w := Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ))
  have h := fix_count (N := 8) (by norm_num) (grad F) (grad_hom homF) (pt w 8) (fun _ => 10) (pt_ne w 8) (fun _ => by norm_num) (fun j => ?_) (pt_ind (by norm_num) hw) (fun x hx _ => ?_)
  · rw [h]; simp
  · rcases j with j | k
    · fin_cases j <;> exact ext2 (by rw [F0]; simp [pt]) (by rw [F1]; simp [pt])
    · refine ext2 (by rw [F0]; simp [pt]) ?_
      rw [F1]
      have e : (w ^ (k : ℕ)) ^ 8 = 1 := by rw [← pow_mul, mul_comm, pow_mul, w8, one_pow]
      show 10 * (w ^ (k : ℕ)) ^ 9 = 10 * w ^ (k : ℕ)
      linear_combination 10 * w ^ (k : ℕ) * e
  · apply pt_all (by norm_num) hw
    have h0 := congrFun hx 0; have h1 := congrFun hx 1
    rw [F0] at h0; rw [F1] at h1
    by_cases a : x 0 = 0
    · exact Or.inl a
    by_cases b : x 1 = 0
    · exact Or.inr (Or.inl b)
    refine Or.inr (Or.inr ?_)
    have h2 : (x 0 * x 1) * (x 1 ^ 8 - x 0 ^ 8) = 0 := by linear_combination (x 0 * h1 - x 1 * h0) / 10
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero a b))

theorem fixQ : {x | grad Q x = x}.ncard = 49 := by
  have hw := Complex.isPrimitiveRoot_I
  have h := fix_count (N := 8) (by norm_num) (grad Q) (grad_hom homQ) (pt Complex.I 4) (Sum.elim (fun _ => 10) fun k => if (Complex.I ^ (k : ℕ)) ^ 2 = 1 then 170 else 2)
    (pt_ne _ 4) (fun j => ?_) (fun j => ?_) (pt_ind (by norm_num) hw) (fun x hx _ => ?_)
  · rw [h]; simp
  · rcases j with j | k
    · norm_num
    · simp only [Sum.elim_inr]; split_ifs <;> norm_num
  · rcases j with j | k
    · fin_cases j <;> exact ext2 (by rw [Q0]; simp [pt]) (by rw [Q1]; simp [pt])
    · have e : ((Complex.I ^ (k : ℕ)) ^ 2 - 1) * ((Complex.I ^ (k : ℕ)) ^ 2 + 1) = 0 := by
        have : (Complex.I ^ (k : ℕ)) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
        linear_combination this
      have a0 : pt Complex.I 4 (Sum.inr k) 0 = 1 := rfl
      have a1 : pt Complex.I 4 (Sum.inr k) 1 = Complex.I ^ (k : ℕ) := rfl
      simp only [Sum.elim_inr]
      generalize Complex.I ^ (k : ℕ) = u at e a1 ⊢
      split_ifs with hu
      · refine ext2 ?_ ?_
        · rw [Q0, Pi.smul_apply, a0, a1, smul_eq_mul, show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]; norm_num
        · rw [Q1, Pi.smul_apply, a0, a1, smul_eq_mul, show u ^ 5 = (u ^ 2) ^ 2 * u by ring, show u ^ 3 = u ^ 2 * u by ring, hu]; ring
      · have hv : u ^ 2 = -1 := by linear_combination (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hu)
        refine ext2 ?_ ?_
        · rw [Q0, Pi.smul_apply, a0, a1, smul_eq_mul, show u ^ 4 = (u ^ 2) ^ 2 by ring, hv]; norm_num
        · rw [Q1, Pi.smul_apply, a0, a1, smul_eq_mul, show u ^ 5 = (u ^ 2) ^ 2 * u by ring, show u ^ 3 = u ^ 2 * u by ring, hv]; ring
  · apply pt_all (by norm_num) hw
    rcases Qdir (x := x) (by rw [hx]; ring) with a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (by linear_combination (x 1 ^ 2 - x 0 ^ 2) * a))
    · exact Or.inr (Or.inr (by linear_combination -(x 1 ^ 2 + x 0 ^ 2) * a))

/-! ### The group `B_2 x mu_10`, invariance, and the fibres -/

/-- `x -> z (e_i x_{σ i})_i` with `σ` a permutation, signs `e_i` and `z^10 = 1`: the group `W x mu_D` for `W = B_2`, `D = 10`, acting on `C^2` -/
def IsG (g : E2 ≃ₗᵢ[ℂ] E2) : Prop := ∃ (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℂ) (z : ℂ), (∀ i, e i = 1 ∨ e i = -1) ∧ z ^ 10 = 1 ∧ ∀ x i, g x i = z * e i * x (σ i)

theorem sq1 {a : ℂ} (h : a = 1 ∨ a = -1) : a * a = 1 := by rcases h with rfl | rfl <;> norm_num

def G : Subgroup (E2 ≃ₗᵢ[ℂ] E2) where
  carrier := {g | IsG g}
  one_mem' := ⟨1, fun _ => 1, 1, fun _ => Or.inl rfl, one_pow _, fun x i => by simp⟩
  mul_mem' := by
    rintro g g' ⟨σ, e, z, he, hz, h⟩ ⟨σ', e', z', he', hz', h'⟩
    refine ⟨σ' * σ, fun i => e i * e' (σ i), z * z', fun i => ?_, by rw [mul_pow, hz, hz', one_mul], fun x i => ?_⟩
    · rcases he i with a | a <;> rcases he' (σ i) with b | b <;> simp [a, b]
    · show g (g' x) i = _
      rw [h, h']; simp only [Equiv.Perm.mul_apply]; ring
  inv_mem' := by
    rintro g ⟨σ, e, z, he, hz, h⟩
    have z0 : z ≠ 0 := fun h0 => by rw [h0] at hz; norm_num at hz
    refine ⟨σ⁻¹, fun i => e (σ⁻¹ i), z⁻¹, fun i => he _, by rw [inv_pow, hz, inv_one], fun x i => ?_⟩
    have h1 := h (g⁻¹ x) (σ⁻¹ i)
    have h2 : g (g⁻¹ x) = x := g.apply_symm_apply x
    rw [h2, show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h1
    show (g⁻¹ x) i = z⁻¹ * e (σ⁻¹ i) * x (σ⁻¹ i)
    rw [h1]
    have h3 := sq1 (he (σ⁻¹ i))
    field_simp
    linear_combination -(g⁻¹ x) i * h3

theorem G_mem (g : E2 ≃ₗᵢ[ℂ] E2) : g ∈ G ↔ IsG g := Iff.rfl

instance : Finite G := by
  classical
  let R : Set ℂ := ((Polynomial.nthRoots 10 (1 : ℂ)).toFinset : Set ℂ)
  have hR : ∀ c : ℂ, c ^ 10 = 1 → c ∈ R := fun c hc => by
    show c ∈ ((Polynomial.nthRoots 10 (1 : ℂ)).toFinset : Set ℂ)
    simpa [Polynomial.mem_nthRoots] using hc
  have : Finite R := (Finset.finite_toSet _).to_subtype
  have H : ∀ g : G, ∃ p : Equiv.Perm (Fin 2) × (Fin 2 → R), ∀ x i, g.1 x i = (p.2 i : ℂ) * x (p.1 i) := by
    rintro ⟨g, σ, e, z, he, hz, h⟩
    refine ⟨(σ, fun i => ⟨z * e i, hR _ ?_⟩), h⟩
    rw [mul_pow, hz, one_mul, show e i ^ 10 = (e i * e i) ^ 5 by ring, sq1 (he i), one_pow]
  choose p hp using H
  refine Finite.of_injective p fun g g' h => Subtype.ext (LinearIsometryEquiv.ext fun x => ?_)
  ext i; rw [hp, hp, h]

open Z2PENCIL in
theorem invF (g) (hg : g ∈ G) (x : E2) : fn F (g x) = fn F x := by
  obtain ⟨σ, e, z, he, hz, h⟩ := hg
  have c : ∀ i, (z * e i) ^ 10 = 1 := fun i => by rw [mul_pow, hz, one_mul, show e i ^ 10 = (e i * e i) ^ 5 by ring, sq1 (he i), one_pow]
  have k : fn F (g x) = x (σ 0) ^ 10 + x (σ 1) ^ 10 := by
    show eval (g x).ofLp F = _
    simp only [F, map_add, map_pow, eval_X, h, mul_pow (z * _), c, one_mul]
  have k' : fn F x = x 0 ^ 10 + x 1 ^ 10 := by simp [fn, F]
  rw [k, k']
  have := Equiv.sum_comp σ fun i => x i ^ 10
  simpa only [Fin.sum_univ_two] using this

open Z2PENCIL in
theorem invQ (g) (hg : g ∈ G) (x : E2) : fn Q (g x) = fn Q x := by
  obtain ⟨σ, e, z, he, hz, h⟩ := hg
  have k : ∀ y : E2, fn Q y = (y 0 ^ 2 + y 1 ^ 2) ^ 5 + (y 0 ^ 2 + y 1 ^ 2) * (y 0 * y 1) ^ 4 := fun y => by simp [fn, Q, s]; ring
  have q : ∀ i, g x i ^ 2 = z ^ 2 * x (σ i) ^ 2 := fun i => by rw [h]; linear_combination z ^ 2 * x (σ i) ^ 2 * sq1 (he i)
  have a : g x 0 ^ 2 + g x 1 ^ 2 = z ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
    have := Equiv.sum_comp σ fun i => x i ^ 2
    simp only [Fin.sum_univ_two] at this
    rw [q, q]; linear_combination z ^ 2 * this
  have b : (g x 0 * g x 1) ^ 4 = z ^ 8 * (x 0 * x 1) ^ 4 := by
    have := Equiv.prod_comp σ fun i => x i ^ 2
    simp only [Fin.prod_univ_two] at this
    have e1 : (g x 0 * g x 1) ^ 2 = z ^ 4 * (x 0 * x 1) ^ 2 := by rw [mul_pow, q, q]; linear_combination z ^ 4 * this
    rw [show (g x 0 * g x 1) ^ 4 = ((g x 0 * g x 1) ^ 2) ^ 2 by ring, e1]; ring
  rw [k, k, a, b]
  linear_combination ((x 0 ^ 2 + x 1 ^ 2) ^ 5 + (x 0 ^ 2 + x 1 ^ 2) * (x 0 * x 1) ^ 4) * hz

open Z2PENCIL in
theorem onlyF : OnlyCrit F := fun x => by
  rw [fn_fd]
  refine ⟨fun h => WithLp.ofLp_injective 2 (critF (funext h)), fun h i => ?_⟩
  rw [h]; fin_cases i
  · exact (F0 0).trans (by simp)
  · exact (F1 0).trans (by simp)

open Z2PENCIL in
theorem onlyQ : OnlyCrit Q := fun x => by
  rw [fn_fd]
  refine ⟨fun h => WithLp.ofLp_injective 2 (critQ (funext h)), fun h i => ?_⟩
  rw [h]; fin_cases i
  · exact (Q0 0).trans (by simp)
  · exact (Q1 0).trans (by simp)

/-! ### simple and not simple fixed points -/

theorem pd (i : Fin 2) (n : ℕ) [n.AtLeastTwo] : pderiv i (OfNat.ofNat n : MvPolynomial (Fin 2) ℂ) = 0 := by
  rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) n, pderiv_C]

theorem p10 (i : Fin 2) : pderiv i (10 : MvPolynomial (Fin 2) ℂ) = 0 := pd i 10
theorem p5 (i : Fin 2) : pderiv i (5 : MvPolynomial (Fin 2) ℂ) = 0 := pd i 5
theorem p4 (i : Fin 2) : pderiv i (4 : MvPolynomial (Fin 2) ℂ) = 0 := pd i 4
theorem p2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℂ) = 0 := pd i 2

/-! ### the directions -/

/-- the points of `P^1` on which `P` (homogeneous) vanishes -/
def dirs (P : MvPolynomial (Fin 2) ℂ) : Set (Projectivization ℂ V2) := {l | eval l.rep P = 0}

theorem dir_count {P : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hP : P.IsHomogeneous d) {w : ℂ} {r : ℕ} (hr : r ≠ 0) (hw : IsPrimitiveRoot w r)
    (h0 : ∀ j, eval (pt w r j) P = 0) (all : ∀ x : V2, eval x P = 0 → x 0 = 0 ∨ x 1 = 0 ∨ x 1 ^ r = x 0 ^ r) : (dirs P).ncard = 2 + r := by
  let f : Fin 2 ⊕ Fin r → Projectivization ℂ V2 := fun j => Projectivization.mk ℂ (pt w r j) (pt_ne w r j)
  have fi : Function.Injective f := fun i j h => by
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
    exact pt_ind hr hw i j t ht.symm
  have fr : Set.range f = dirs P := by
    ext l; constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (pt w r j) (pt_ne w r j)
      show eval (f j).rep P = 0
      rw [← ha]
      have := MILROT.ev_smul hP (a : ℂ) (pt w r j)
      rw [h0, mul_zero] at this
      exact this
    · intro h
      obtain ⟨j, t, ht⟩ := pt_all hr hw (all _ h)
      refine ⟨j, ?_⟩
      rw [← l.mk_rep]
      exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨t, ht.symm⟩).symm
  rw [← fr, ← Set.image_univ, Set.ncard_image_of_injective _ fi, Set.ncard_univ]
  simp

theorem dirsF : (dirs (ang F)).ncard = 10 := by
  have hw := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have ev : ∀ x : V2, eval x (ang F) = 10 * x 0 * x 1 * (x 1 ^ 8 - x 0 ^ 8) := fun x => by rw [angF]; simp
  have hh : (ang F).IsHomogeneous 10 := ((isHomogeneous_X ℂ 0).mul (homF.pderiv (i := 1))).sub ((isHomogeneous_X ℂ 1).mul (homF.pderiv (i := 0)))
  refine dir_count hh (r := 8) (by norm_num) hw (fun j => ?_) (fun x h => ?_)
  · rw [ev]
    rcases j with j | k
    · fin_cases j <;> simp [pt]
    · have e : (Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) ^ (k : ℕ)) ^ 8 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
      show 10 * (1 : ℂ) * _ * ((Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) ^ (k : ℕ)) ^ 8 - 1 ^ 8) = 0
      rw [e]; ring
  · rw [ev] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl ((mul_eq_zero.1 h).resolve_left (by norm_num))
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))

theorem dirsQ : (dirs (ang Q)).ncard = 6 := by
  have hw := Complex.isPrimitiveRoot_I
  have ev : ∀ x : V2, eval x (ang Q) = 4 * (x 0 ^ 2 + x 1 ^ 2) * x 0 ^ 3 * x 1 ^ 3 * (x 0 ^ 2 - x 1 ^ 2) := fun x => by rw [angQ]; simp [s]
  have hh : (ang Q).IsHomogeneous 10 := ((isHomogeneous_X ℂ 0).mul (homQ.pderiv (i := 1))).sub ((isHomogeneous_X ℂ 1).mul (homQ.pderiv (i := 0)))
  refine dir_count hh (r := 4) (by norm_num) hw (fun j => ?_) (fun x h => ?_)
  · rw [ev]
    rcases j with j | k
    · fin_cases j <;> simp [pt]
    · have e : (Complex.I ^ (k : ℕ)) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
      show 4 * ((1 : ℂ) ^ 2 + (Complex.I ^ (k : ℕ)) ^ 2) * 1 ^ 3 * (Complex.I ^ (k : ℕ)) ^ 3 * (1 ^ 2 - (Complex.I ^ (k : ℕ)) ^ 2) = 0
      linear_combination -4 * (Complex.I ^ (k : ℕ)) ^ 3 * e
  · have h2 : x 0 * grad Q x 1 = x 1 * grad Q x 0 := by
      rw [Q0, Q1]; rw [ev] at h; linear_combination h
    rcases Qdir h2 with a | a | a | a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (by linear_combination (x 1 ^ 2 - x 0 ^ 2) * a))
    · exact Or.inr (Or.inr (by linear_combination -(x 1 ^ 2 + x 0 ^ 2) * a))

/-! ### the claims on the gradients -/

/-- the fixed points of the gradient are the critical points of `P(x) - ½⟨x, x⟩` -/
theorem fix_crit {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (x : Fin N → ℂ) :
    (∀ i, eval x (pderiv i P) = x i) ↔ fderiv ℂ (fun z : Fin N → ℂ => eval z P - 1 / 2 * ∑ i, z i * z i) x = 0 := by
  let R : MvPolynomial (Fin N) ℂ := P - C (1 / 2) * ∑ i, X i * X i
  have hR : (fun z : Fin N → ℂ => eval z P - 1 / 2 * ∑ i, z i * z i) = fun z => eval z R := funext fun z => by simp [R]
  have hd : ∀ i, eval x (pderiv i R) = eval x (pderiv i P) - x i := fun i => by
    have h1 : pderiv i (∑ j, X j * X j : MvPolynomial (Fin N) ℂ) = 2 * X i := by
      rw [map_sum, Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_mul, pderiv_X_of_ne hj]; ring) (fun h => absurd (Finset.mem_univ i) h), pderiv_mul, pderiv_X_self]; ring
    simp only [R, map_sub, pderiv_C_mul, h1, map_mul, eval_C, eval_X, map_ofNat]; ring
  rw [hR]
  constructor
  · intro h
    refine ContinuousLinearMap.ext fun y => ?_
    rw [MILROT.fd_grad]
    exact Finset.sum_eq_zero fun i _ => by rw [hd, h, sub_self, mul_zero]
  · intro h i
    have h1 := MILROT.fd_grad R x (Pi.single i 1)
    rw [h] at h1
    have h2 : eval x (pderiv i R) = 0 := by simpa [Pi.single_apply] using h1.symm
    rw [hd] at h2; exact sub_eq_zero.1 h2

/-- the signed permutation `x ↦ (e_i x_(σ i))_i` -/
def sp (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℂ) (x : V2) : V2 := fun i => e i * x (σ i)

/-- a system of `(W, 2)`: a map that commutes with the signed permutations, with homogeneous coordinates of degree `2·4 + 1`, and with the only zero `0` -/
def IsSystem (T : V2 → V2) : Prop :=
  (∀ (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℂ), (∀ i, e i = 1 ∨ e i = -1) → ∀ x, T (sp σ e x) = sp σ e (T x)) ∧
  (∃ p : Fin 2 → MvPolynomial (Fin 2) ℂ, (∀ i, (p i).IsHomogeneous (2 * 4 + 1)) ∧ ∀ x i, T x i = eval x (p i)) ∧ ∀ x, T x = 0 ↔ x = 0

/-- `x` is simple for `T`: the differential of `T` at `x` does not have the eigenvalue `1` -/
def Simple (T : V2 → V2) (x : V2) : Prop := ∀ v : V2, fderiv ℂ T x v = v → v = 0

/-- the differential of the gradient is given by the second derivatives -/
theorem fd2 (P : MvPolynomial (Fin 2) ℂ) (x v : V2) (i : Fin 2) : fderiv ℂ (grad P) x v i = v 0 * eval x (pderiv 0 (pderiv i P)) + v 1 * eval x (pderiv 1 (pderiv i P)) := by
  have h1 : ∀ i, HasFDerivAt (fun z : V2 => grad P z i) (fderiv ℂ (fun z : V2 => eval z (pderiv i P)) x) x := fun i =>
    ((MILROT.ev_smooth (pderiv i P)).differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hasFDerivAt_pi.2 h1).fderiv
  have h3 : fderiv ℂ (grad P) x v i = fderiv ℂ (fun z : V2 => eval z (pderiv i P)) x v := by
    have : fderiv ℂ (grad P) x = _ := h2
    rw [this]; rfl
  rw [h3, MILROT.fd_grad, Fin.sum_univ_two]

theorem Fi (x : V2) (i : Fin 2) : grad F x i = 10 * x i ^ 9 := by fin_cases i; exacts [F0 x, F1 x]

theorem dF (x v : V2) (i : Fin 2) : fderiv ℂ (grad F) x v i = 90 * x i ^ 8 * v i := by
  rw [fd2]
  fin_cases i
  · simp [F, pderiv_X, p10, Derivation.leibniz]; ring
  · simp [F, pderiv_X, p10, Derivation.leibniz]; ring

theorem fix9 {t : ℂ} (h : 10 * t ^ 9 = t) : 90 * t ^ 8 = 0 ∨ 90 * t ^ 8 = 9 := by
  by_cases h0 : t = 0
  · left; rw [h0]; ring
  · right
    have h1 : t * (10 * t ^ 8 - 1) = 0 := by linear_combination h
    linear_combination 9 * (mul_eq_zero.1 h1).resolve_left h0

theorem simpleF {x : V2} (h : grad F x = x) : Simple (grad F) x := fun v hv => funext fun i => by
  have h1 := congrFun hv i
  rw [dF] at h1
  have h2 := congrFun h i
  rw [Fi] at h2
  rcases fix9 h2 with h3 | h3
  · rw [h3, zero_mul] at h1; exact h1.symm
  · rw [h3] at h1
    have : 8 * v i = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (by norm_num)

/-- at `(t, 0)`, `10 t⁸ = 1` -/
theorem dQ {t : ℂ} (ht : 10 * t ^ 8 = 1) : grad Q ![t, 0] = ![t, 0] ∧ ∀ v : V2, fderiv ℂ (grad Q) ![t, 0] v = ![9 * v 0, 1 * v 1] := by
  refine ⟨ext2 ?_ ?_, fun v => ext2 ?_ ?_⟩
  · rw [Q0]; show 10 * t * (t ^ 2 + 0 ^ 2) ^ 4 + 2 * t ^ 5 * 0 ^ 4 + 4 * (t ^ 2 + 0 ^ 2) * t ^ 3 * 0 ^ 4 = t
    linear_combination t * ht
  · rw [Q1]; show 10 * (0 : ℂ) * (t ^ 2 + 0 ^ 2) ^ 4 + 2 * t ^ 4 * 0 ^ 5 + 4 * (t ^ 2 + 0 ^ 2) * t ^ 4 * 0 ^ 3 = 0
    ring
  · have k : fderiv ℂ (grad Q) ![t, 0] v 0 = 90 * t ^ 8 * v 0 := by
      rw [fd2]; simp [Q, s, pderiv_X, p10, p5, p4, p2, Derivation.leibniz]; ring
    rw [k]; show _ = 9 * v 0
    linear_combination 9 * v 0 * ht
  · have k : fderiv ℂ (grad Q) ![t, 0] v 1 = 10 * t ^ 8 * v 1 := by
      rw [fd2]; simp [Q, s, pderiv_X, p10, p5, p4, p2, Derivation.leibniz]; ring
    rw [k]; show _ = 1 * v 1
    linear_combination v 1 * ht

theorem notSimpleQ : ∃ x : V2, grad Q x = x ∧ ¬ Simple (grad Q) x := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 10 : ℂ) (show 0 < 8 by norm_num)
  have ht' : 10 * t ^ 8 = 1 := by rw [ht]; norm_num
  refine ⟨![t, 0], (dQ ht').1, fun h => ?_⟩
  have h1 := h ![0, 1] (by rw [(dQ ht').2]; exact ext2 (by simp) (by simp))
  exact one_ne_zero (α := ℂ) (congrFun h1 1)

theorem perm2 (σ : Equiv.Perm (Fin 2)) : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by revert σ; decide

theorem sysF : IsSystem (grad F) := by
  refine ⟨fun σ e he x => funext fun i => ?_, ⟨fun i => pderiv i F, fun i => homF.pderiv, fun x i => rfl⟩, fun x => ⟨critF, fun h => ?_⟩⟩
  · rw [Fi]; change 10 * (e i * x (σ i)) ^ 9 = e i * grad F x (σ i)
    rw [Fi]
    rcases he i with h | h <;> rw [h] <;> ring
  · subst h; exact ext2 ((F0 0).trans (by simp)) ((F1 0).trans (by simp))

theorem sysQ : IsSystem (grad Q) := by
  refine ⟨fun σ e he x => ?_, ⟨fun i => pderiv i Q, fun i => homQ.pderiv, fun x i => rfl⟩, fun x => ⟨critQ, fun h => ?_⟩⟩
  · have a0 : sp σ e x 0 = e 0 * x (σ 0) := rfl
    have a1 : sp σ e x 1 = e 1 * x (σ 1) := rfl
    refine ext2 ?_ ?_
    · rw [Q0, a0, a1]; change _ = e 0 * grad Q x (σ 0)
      rcases perm2 σ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> rcases he 0 with k | k <;> rcases he 1 with k' | k' <;> rw [k, k'] <;> simp only [Q0, Q1] <;> ring
    · rw [Q1, a0, a1]; change _ = e 1 * grad Q x (σ 1)
      rcases perm2 σ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h'] <;> rcases he 0 with k | k <;> rcases he 1 with k' | k' <;> rw [k, k'] <;> simp only [Q0, Q1] <;> ring
  · subst h; exact ext2 ((Q0 0).trans (by simp)) ((Q1 0).trans (by simp))

/-- a fixed point of the gradient of any polynomial is a zero of the angular polynomial -/
theorem fix_ang (f : MvPolynomial (Fin 2) ℂ) {x : V2} (h : grad f x = x) : eval x (ang f) = 0 := by
  have h0 : eval x (pderiv 0 f) = x 0 := congrFun h 0
  have h1 : eval x (pderiv 1 f) = x 1 := congrFun h 1
  simp only [ang, map_sub, map_mul, eval_X, h0, h1]; ring

/-- the behaviour on one line -/
theorem on_line {f : MvPolynomial (Fin 2) ℂ} (hf : f.IsHomogeneous 10) (hc : ∀ x, grad f x = 0 → x = 0) {v : V2} (hv : v ≠ 0) (ha : eval v (ang f) = 0) :
    ∃ l : ℂ, l ≠ 0 ∧ grad f v = l • v ∧ (∀ t : ℂ, grad f (t • v) = (t ^ 8 * l) • (t • v)) ∧ {x : V2 | grad f x = x ∧ x ≠ 0 ∧ ∃ t : ℂ, x = t • v}.ncard = 8 := by
  have h1 : v 0 * grad f v 1 = v 1 * grad f v 0 := by
    have : v 0 * eval v (pderiv 1 f) - v 1 * eval v (pderiv 0 f) = 0 := by simpa [ang] using ha
    exact sub_eq_zero.1 this
  obtain ⟨l, hl⟩ : ∃ l : ℂ, grad f v = l • v := by
    by_cases h0 : v 0 = 0
    · have h2 : v 1 ≠ 0 := fun h => hv (ext2 h0 h)
      have h3 : grad f v 0 = 0 := by rw [h0, zero_mul] at h1; exact (mul_eq_zero.1 h1.symm).resolve_left h2
      exact ⟨grad f v 1 / v 1, ext2 (by simp [h3, h0]) (by simp [h2])⟩
    · exact ⟨grad f v 0 / v 0, ext2 (by simp [h0]) (by simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linear_combination h1)⟩
  have l0 : l ≠ 0 := fun h => hv (hc v (by rw [hl, h, zero_smul]))
  have hh : ∀ t : ℂ, grad f (t • v) = (t ^ 8 * l) • (t • v) := fun t => by
    rw [grad_hom (d := 9) hf, hl, smul_smul, smul_smul]; congr 1; ring
  refine ⟨l, l0, hl, hh, ?_⟩
  have e : {x : V2 | grad f x = x ∧ x ≠ 0 ∧ ∃ t : ℂ, x = t • v} = (fun t : ℂ => t • v) '' {t : ℂ | l * t ^ 8 = 1} := by
    ext x; constructor
    · rintro ⟨h2, h3, t, rfl⟩
      have t0 : t ≠ 0 := fun h => h3 (by rw [h, zero_smul])
      rw [hh, smul_smul] at h2
      have h4 : t ^ 8 * l * t = t := smul_left_injective ℂ hv h2
      exact ⟨t, mul_right_cancel₀ t0 (by rw [one_mul]; linear_combination h4), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have ht : l * t ^ 8 = 1 := ht
      have t0 : t ≠ 0 := by rintro rfl; simp at ht
      refine ⟨?_, smul_ne_zero t0 hv, t, rfl⟩
      change grad f (t • v) = t • v
      rw [hh, mul_comm, ht, one_smul]
  rw [e, Set.ncard_image_of_injective _ (smul_left_injective ℂ hv), root_card (by norm_num) l0]

/-- **Remark 2.7**, the claims on type `B_2`. Hand proof and fidelity: the head of the file. The first sentence is `good_diffeo`; the description of the fixed points is `fix_crit`. -/
theorem gradient_remark :
    -- both are good forms
    (F.IsHomogeneous 10 ∧ (∀ g ∈ G, ∀ x, Z2PENCIL.fn F (g x) = Z2PENCIL.fn F x) ∧ Z2PENCIL.OnlyCrit F) ∧
    (Q.IsHomogeneous 10 ∧ (∀ g ∈ G, ∀ x, Z2PENCIL.fn Q (g x) = Z2PENCIL.fn Q x) ∧ Z2PENCIL.OnlyCrit Q) ∧
    -- the fibres are `G`-equivariantly diffeomorphic
    (∃ φ : E2 ≃ₜ E2, φ 0 = 0 ∧ ContDiffOn ℝ ω φ {0}ᶜ ∧ ContDiffOn ℝ ω φ.symm {0}ᶜ ∧ (∀ g ∈ G, ∀ x, φ (g x) = g (φ x)) ∧
      φ '' {x | Z2PENCIL.fn F x = 1} = {x | Z2PENCIL.fn Q x = 1}) ∧
    -- the fixed points
    ({x | grad F x = x}.ncard = 81 ∧ {x | grad Q x = x}.ncard = 49) ∧ (∀ x, grad F x = x → Simple (grad F) x) ∧ (∃ x, grad Q x = x ∧ ¬ Simple (grad Q) x) ∧
    -- both gradients are systems of `(W, 2)`
    IsSystem (grad F) ∧ IsSystem (grad Q) ∧
    -- the angular polynomial
    (∀ (f : MvPolynomial (Fin 2) ℂ) (x : V2), grad f x = x → eval x (X 0 * pderiv 1 f - X 1 * pderiv 0 f) = 0) ∧
    X 0 * pderiv 1 F - X 1 * pderiv 0 F = 10 * X 0 * X 1 * (X 1 ^ 8 - X 0 ^ 8) ∧ X 0 * pderiv 1 Q - X 1 * pderiv 0 Q = 4 * s * X 0 ^ 3 * X 1 ^ 3 * (X 0 ^ 2 - X 1 ^ 2) ∧
    ((dirs (ang F)).ncard = 10 ∧ (dirs (ang Q)).ncard = 6) ∧
    -- on each line
    (∀ f, f = F ∨ f = Q → ∀ v : V2, v ≠ 0 → eval v (ang f) = 0 →
      ∃ l : ℂ, l ≠ 0 ∧ grad f v = l • v ∧ (∀ t : ℂ, grad f (t • v) = (t ^ 8 * l) • (t • v)) ∧ {x : V2 | grad f x = x ∧ x ≠ 0 ∧ ∃ t : ℂ, x = t • v}.ncard = 8) ∧
    -- the differentials
    (∀ x, grad F x = x → ∃ a : V2, (∀ i, a i = 0 ∨ a i = 9) ∧ ∀ v i, fderiv ℂ (grad F) x v i = a i * v i) ∧
    ∀ t : ℂ, 10 * t ^ 8 = 1 → grad Q ![t, 0] = ![t, 0] ∧ ∀ v : V2, fderiv ℂ (grad Q) ![t, 0] v = ![9 * v 0, 1 * v 1] := by
  obtain ⟨-, φ, h0, h1, h2, h3, -, h4⟩ := Z2PENCIL.pencil (by norm_num) G homF homQ invF invQ onlyF onlyQ
  refine ⟨⟨homF, invF, onlyF⟩, ⟨homQ, invQ, onlyQ⟩, ⟨φ, h0, h1, h2, h3, h4⟩, ⟨fixF, fixQ⟩, fun x => simpleF, notSimpleQ, sysF, sysQ, fun f x => fix_ang f, angF, angQ, ⟨dirsF, dirsQ⟩, ?_, fun x hx => ?_, fun t => dQ⟩
  · rintro f (rfl | rfl) v hv ha
    · exact on_line homF (fun x => critF) hv ha
    · exact on_line homQ (fun x => critQ) hv ha
  · refine ⟨fun i => 90 * x i ^ 8, fun i => fix9 ?_, fun v i => dF x v i⟩
    rw [← Fi, hx]

end MilnorFibres.Gradients
end
#print axioms MilnorFibres.Gradients.good_diffeo
#print axioms MilnorFibres.Gradients.fix_crit
#print axioms MilnorFibres.Gradients.gradient_remark
