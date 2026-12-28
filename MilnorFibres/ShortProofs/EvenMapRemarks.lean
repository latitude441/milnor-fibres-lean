/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.EvenMap

/-!
# Remarks 6.9 and 6.10: the even map on the projective space, and as a vector field

PRINTED TEXT (Remark 6.9). "The map $q$ induces a holomorphic map of $\PP(\VC)$. By Proposition 6.1 the points at which its differential is singular are on the mirrors, and it maps each mirror to itself. So it is a post-critically finite map. [...] As $dq^r_p(p)=\kappa^rp$ at a fixed point $p$ of $q^r$, the last result also gives statement (1)."
PRINTED TEXT (Remark 6.10). "Let $n\ge2$, $m=2k$, and let $D^{(m+1)}$ be the module of the polynomial vector fields $\theta$ on $\VC$ such that $\theta(b)$ is divisible by $b^{m+1}$ for each root $b$. [...] So the vector fields of the degree $kh+1$ in $D^{(m+1)}$ form a line. As $b^{m+1}$ divides $b\circ q$, this line is spanned by $\sum_jq_j\partial_j$, where the $q_j$ are the coordinates of $q$. So the degree and the divisibility determine $q$ up to a constant factor. [...]
By $\ip a{q(x)}-\ip a{q(s_bx)}=\ip ab\,b(q(x))$ the components of $q$ are invariant under $s_b$ up to a multiple of $b^{2k+1}$. So they are quasi-invariants of the multiplicity $k$".

HAND PROOF.
(1) `q` is homogeneous of degree `κ = kh+1` and is zero only at `0`, so `[x] ↦ [q(x)]` is defined on the projective space. By Euler's identity `dq_x(x) = κ q(x)`. So `dq_x` induces a linear map of `V_C/Cx` to `V_C/Cq(x)`, which is the differential of the induced map at `[x]`. If `x` is on no mirror, then `dq_x` is an isomorphism; if `dq_x(v) = c q(x) = dq_x(cκ⁻¹x)`, then `v = cκ⁻¹x`.
So the induced linear map is one-to-one, and it is onto because `dq_x` is. As `b^(m+1)` divides `b ∘ q`, `b(x) = 0` gives `b(q(x)) = 0`, and so for all iterates.
(2) If `F(cz) = c^N F(z)` for all numbers `c`, the derivative of `c ↦ F(cz)` at `1` gives `dF_z(z) = N F(z)`. Use this for `F = q^r`, `N = κ^r`. If `dq^r_p(v) = v`, `v ≠ 0`, at a fixed point `p ≠ 0`, then `v` is not in `Cp` as `κ^r ≠ 1`, so the class of `v` is an eigenvector for the eigenvalue `1` of the map that `dq^r_p` induces on `V_C/Cp`.
(3) Let `θ` be a homogeneous vector field of degree `κ` such that `b^(m+1)` divides `b ∘ θ` for each root `b`. This is a direct proof, not by the theorem of Terao. Let `J = dq`. By Proposition 6.1 `det J = c ∏ b^m`, `c ≠ 0`, over the positive roots. The combination of the rows of `J` with the coefficients of `b` is divisible by `b^m`, also after the replacement of a column by `θ`. So by Cramer's rule
there are polynomials `ε` with `J ε = cθ`, and the part `η` of `ε` of degree `1` satisfies `J η = cθ`, because the entries of `J` are homogeneous of degree `κ-1`. Write `b ∘ q = b^(m+1) r`. Then `b` does not divide `r`, because else `b^(m+1)` would divide `det J`. The derivative of `b ∘ q` along `η` is `c (b ∘ θ)`, so `b^(m+1)` divides
`(m+1) b^m r (b ∘ η) + b^(m+1) (…)`, and so `b` divides `b ∘ η`. Both are linear, so `b ∘ η = λ_b b`. If the simple roots `a`, `b` are joined in the diagram, then `b + ta` is a root with `t ≠ 0`, and `λ_b b + tλ_a a = λ(b + ta)` gives `λ_a = λ_b`. The diagram is connected, so all `λ_b` of the simple roots are one number `λ`, and `η = λx`. By Euler's identity `cθ = λκ q`.
(4) `q(s_b x) = s_b q(x) = q(x) - 2⟨b,q(x)⟩b` for a root `b` of length `1`; pair with `a` and use that `b^(m+1)` divides `b ∘ q`.

FIDELITY. `q` is any polynomial map with the properties `IsQ` of Proposition 6.1 and with components of the degree `(m/2)h + 1`; `m ≥ 1` is even (so `m = 2k`). `CLHREAL.PR cs` is the set of the positive roots, `pr M u` the linear form `⟨u, ·⟩`, `NFEXP.lf` the same form as a polynomial, `EVEN.Rg` the complement of the mirrors. Roots have length `1` here, so `⟨a,b⟩b(q)` of the print is `2⟨a,u⟩⟨u,q⟩` for `u = b/|b|`.
`projective_map`: the induced map `F` of the projective space with `F[x] = [q(x)]`; `Dq x` is the linear map `V_C/Cx → V_C/Cq(x)` with `[v] ↦ [dq_x(v)]`, the differential of `F` at `[x]` in the usual description of the tangent spaces of the projective space; if it is not bijective, then `x` is on a mirror that contains also all `q^r(x)`. So the critical points and all their iterates are on the finitely many mirrors ("post-critically finite").
"Holomorphic" is stated in the affine charts of the image: near each `x ≠ 0` a component `q_j` is not zero, and `y ↦ q(y)/q_j(y)` is holomorphic (as a map of `y ∈ V_C`, so also on each affine chart `y_i = 1` of the source).
`iterate_euler`: `d(q^r)_p(p) = κ^r p`; and if `1` is not an eigenvalue of the map that `d(q^r)_p` induces on `V_C/Cp`, then `1` is not an eigenvalue of `d(q^r)_p`. This is the step from the cited results on the projective space to statement (1) of Theorem 6.8; the cited results themselves are not used here; the module QuotedCycles has them as named hypotheses and applies them to `q`.
`line`: a homogeneous vector field `θ` of the degree `kh+1` is in `D^(m+1)` if and only if it is a multiple of `q`, and `q ≠ 0`; so these fields form a line, spanned by `q`. No cited hypothesis. Also for `n = 1`. For `m = 2` it is also the uniqueness that the text of 6.9 takes from Crass in type `A`, if "doubly critical on each mirror" is read as the divisibility by `b³`.
`quasi_invariant`: the printed formula, and the quotient by `u^(m+1)` as a polynomial. The history and the names of the theories in the two remarks need no theorem.

Reader verdicts:
- `MilnorFibres.EvenMapRemarks.projective_map`: SAME, Remark 6.9, the map on the projective space: Well defined, holomorphic, singular only on the mirrors, each mirror is kept, so post-critically finite. The map q of Proposition 6.1 enters as a premise by its properties.
- `MilnorFibres.EvenMapRemarks.iterate_euler`: STRONGER, Remark 6.9, dq^r_p(p) = kappa^r p: The formula and the step to the eigenvalue 1, for every homogeneous map of this degree.
- `MilnorFibres.EvenMapRemarks.line`: STRONGER, Remark 6.10, the line of vector fields: The fields of degree kh+1 with b^(m+1) dividing theta(b) are the multiples of q, and q is not 0; without the theorem of Terao, rank one included. The map q of Proposition 6.1 enters as a premise by its properties.
- `MilnorFibres.EvenMapRemarks.quasi_invariant`: SAME, Remark 6.10, quasi-invariants: The printed identity (the roots have norm 1 there, so there is a factor 2) and the factor b^(m+1) = b^(2k+1). The map q of Proposition 6.1 enters as a premise by its properties.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MvPolynomial (eval pderiv X C homogeneousComponent)
open Topology Module
open scoped Matrix
attribute [local instance] FLATFORM.fin_refl
namespace MilnorFibres.EvenMapRemarks
open MilnorFibres.EvenMap
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the map `q` -/
abbrev Qf (q : B → MvPolynomial B ℂ) (z : B → ℂ) : B → ℂ := fun i => eval z (q i)

theorem ev_ana (q : B → MvPolynomial B ℂ) (z : B → ℂ) (i : B) : AnalyticAt ℂ (fun z : B → ℂ => eval z (q i)) z := by
  have h : (fun z : B → ℂ => eval z (q i)) = fun z => MvPolynomial.aeval z (q i) := rfl
  rw [h]
  exact (AnalyticOnNhd.aeval_mvPolynomial (f := fun (z : B → ℂ) j => z j) (s := Set.univ) (fun j => fun x _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j).analyticAt x) (q i)) z (Set.mem_univ _)

theorem Qf_diff (q : B → MvPolynomial B ℂ) (z : B → ℂ) : DifferentiableAt ℂ (Qf q) z := differentiableAt_pi.2 fun i => (ev_ana q z i).differentiableAt

theorem Qf_hom {q : B → MvPolynomial B ℂ} {n : ℕ} (hq : ∀ i, (q i).IsHomogeneous n) (c : ℂ) (z : B → ℂ) : Qf q (c • z) = c ^ n • Qf q z := by
  funext i
  show eval (c • z) (q i) = c ^ n * eval z (q i)
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ j, d j = n := by
    have := hq i (MvPolynomial.mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

/-- Euler's identity from the scaling -/
theorem euler_of_scale {F : (B → ℂ) → B → ℂ} {p : B → ℂ} (hF : DifferentiableAt ℂ F p) {N : ℕ} (h : ∀ (c : ℂ) z, F (c • z) = c ^ N • F z) : fderiv ℂ F p p = (N : ℂ) • F p := by
  have h1 : HasDerivAt (fun c : ℂ => c • p) p 1 := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const p
  have hF' : HasFDerivAt F (fderiv ℂ F p) ((1 : ℂ) • p) := by rw [one_smul]; exact hF.hasFDerivAt
  have h2 := hF'.comp_hasDerivAt (1 : ℂ) h1
  have h3 : HasDerivAt (fun c : ℂ => c ^ N • F p) ((N : ℂ) • F p) 1 := by
    simpa using (hasDerivAt_pow N (1 : ℂ)).smul_const (F p)
  have e : F ∘ (fun c : ℂ => c • p) = fun c => c ^ N • F p := funext fun c => h c p
  rw [e] at h2
  exact h2.unique h3

/-! ### the uniqueness of `q` -/
theorem comp_mul {p e : MvPolynomial B ℂ} {a : ℕ} (hp : p.IsHomogeneous a) (n : ℕ) : homogeneousComponent (a + n) (p * e) = p * homogeneousComponent n e := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent e, Finset.mul_sum, map_sum]
  have h : ∀ i ∈ Finset.range (e.totalDegree + 1), homogeneousComponent (a + n) (p * homogeneousComponent i e) = if i = n then p * homogeneousComponent n e else 0 := fun i _ => by
    rw [MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (hp.mul (MvPolynomial.homogeneousComponent_isHomogeneous i e)))]
    by_cases hi : i = n
    · subst hi; simp
    · rw [if_neg hi, if_neg (by omega)]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  split_ifs with h1
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa using h1), mul_zero]

theorem pd_lf (l : (B → ℂ) →L[ℂ] ℂ) (j : B) : pderiv j (NFEXP.lf l) = C (l (Pi.single j 1)) := by
  unfold NFEXP.lf
  rw [map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [MvPolynomial.pderiv_X_of_ne hi]
  · simp

theorem prim (cs : CoxeterSystem M W) {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) : Prime (NFEXP.lf (pr M u)) := (NFEXP.lf_irr (pr_ne cs hu)).prime

/-- `b ∘ q = b^(m+1) r` with `b` not a divisor of `r` -/
theorem cofactor (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) {r : MvPolynomial B ℂ} (hr : ∑ i, C (pr M u (Pi.single i 1)) * q i = NFEXP.lf (pr M u) ^ (m + 1) * r) : ¬ NFEXP.lf (pr M u) ∣ r := by
  classical
  rintro ⟨r', rfl⟩
  have h1 : NFEXP.lf (pr M u) ^ (m + 1) ∣ (Jm q).det := det_dvd (m := m + 1) hu ⟨r', by rw [hr]; ring⟩
  obtain ⟨c, hc, hdet⟩ := det_eq hM hm he hq hQ
  rw [hdet, ← Finset.mul_prod_erase _ _ hu, pow_succ, mul_left_comm] at h1
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m (lf_ne0 cs hu))).1 h1
  rcases (prim cs hu).dvd_or_dvd h2 with h3 | h3
  · exact (prim cs hu).not_unit (isUnit_of_dvd_unit h3 ((isUnit_iff_ne_zero.2 hc).map C))
  · obtain ⟨v, hv, h4⟩ := (prim cs hu).exists_mem_finset_dvd h3
    obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
    exact (prim cs hu).not_unit ((rel_prime cs 1 hu hv2 (Ne.symm hv1)) (by show _ ∣ _ ^ 1; rw [pow_one]) (by show _ ∣ _ ^ 1; rw [pow_one]; exact (prim cs hu).dvd_of_dvd_pow h4))

theorem lin_ratio {l t : MvPolynomial B ℂ} (hl : l.IsHomogeneous 1) (ht : t.IsHomogeneous 1) (hl0 : l ≠ 0) (h : l ∣ t) : ∃ c : ℂ, t = C c * l := by
  obtain ⟨s, rfl⟩ := h
  by_cases hs : s = 0
  · exact ⟨0, by simp [hs]⟩
  have h2 := MvPolynomial.totalDegree_mul_of_isDomain hl0 hs
  rw [ht.totalDegree (mul_ne_zero hl0 hs), hl.totalDegree hl0] at h2
  have h3 : s.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h3
  exact ⟨s.coeff 0, by conv_lhs => rw [h3]
                       rw [mul_comm]⟩

/-- a linear map that has each root as an eigenvector (on the forms) is a scalar -/
theorem scalar_of_roots (hM : F16.IsIrreducible M) (L : (B → ℂ) → B → ℂ) (h : ∀ u ∈ CLHREAL.PR cs, ∃ c : ℂ, ∀ x, pr M u (L x) = c * pr M u x) : ∃ c : ℂ, ∀ x, L x = c • x := by
  choose! lam hlam using h
  have hs : ∀ i, simpleRoot i ∈ CLHREAL.PR cs := fun i => CLHREAL.simple_PR cs i
  have hadj : ∀ i j, (coxeterGraph M).Adj i j → lam (simpleRoot i) = lam (simpleRoot j) := by
    intro i j hij
    have hne : i ≠ j := hij.ne
    set t : ℝ := F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) with ht
    have ht0 : t ≠ 0 := by
      have h2 : M i j ≠ 2 := by
        have h3 := hij
        simp only [coxeterGraph, SimpleGraph.fromRel_adj] at h3
        rcases h3.2 with h3 | h3
        · exact h3
        · rwa [M.symmetric j i] at h3
      have h1 : M i j ≠ 1 := fun h => hne ((M.off_diagonal i j).mt (by simpa using h) |> not_not.1)
      have h0 : M i j ≠ 0 := by
        rw [← F16.Glue.orderOf_simple_mul_simple cs i j]; exact (orderOf_pos _).ne'
      have h4 : t = -Real.cos (Real.pi / M i j) := by
        rw [ht, F16.Glue.geometricForm_simpleRoot_simpleRoot]
      rw [h4, neg_ne_zero]
      refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
      · have : 0 ≤ Real.pi / M i j := by positivity
        linarith [Real.pi_pos]
      · have h5 : (3 : ℝ) ≤ M i j := by exact_mod_cast (by omega : 3 ≤ M i j)
        rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
    have hb : (simpleRoot j - (2 * t) • simpleRoot i : B →₀ ℝ) ∈ CLHREAL.PR cs := by
      have h1 := CLHREAL.sj_PR (cs := cs) (j := i) (hs j) (fun h => hne (by
        have := congrArg (fun f : B →₀ ℝ => f j) h
        by_contra hc
        simp [simpleRoot, Finsupp.single_apply, hc] at this))
      rwa [F16.Glue.geometricRepresentation_simple_apply] at h1
    -- the three eigenvalue equations at the vectors of the dual basis
    have hsep : ∀ k : B, ∃ x : B → ℂ, ∀ l, pr M (simpleRoot l) x = if l = k then 1 else 0 := fun k => by
      let T : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun l => (pr M (simpleRoot l)).toLinearMap
      have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun z hz => NFORM.nondeg cs fun l => congrFun hz l
      obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hT) fun l => if l = k then 1 else 0
      exact ⟨x, fun l => congrFun hx l⟩
    have hexp : ∀ x, pr M (simpleRoot j - (2 * t) • simpleRoot i) x = pr M (simpleRoot j) x - (2 * t : ℝ) * pr M (simpleRoot i) x := fun x => by
      rw [CLHREAL.pr_sum]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [← CLHREAL.pr_sum, ← CLHREAL.pr_sum]
    have key : ∀ x, lam (simpleRoot j) * pr M (simpleRoot j) x - (2 * t : ℝ) * (lam (simpleRoot i) * pr M (simpleRoot i) x) = lam (simpleRoot j - (2 * t) • simpleRoot i) * (pr M (simpleRoot j) x - (2 * t : ℝ) * pr M (simpleRoot i) x) := fun x => by
      rw [← hexp, ← hlam _ hb, hexp, hlam _ (hs j), hlam _ (hs i)]
    obtain ⟨x, hx⟩ := hsep j
    obtain ⟨y, hy⟩ := hsep i
    have k1 := key x
    have k2 := key y
    rw [hx, hx, if_pos rfl, if_neg hne] at k1
    rw [hy, hy, if_pos rfl, if_neg hne.symm] at k2
    have ht' : ((2 * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero ht0
    have k3 : lam (simpleRoot i) = lam (simpleRoot j - (2 * t) • simpleRoot i) := mul_left_cancel₀ ht' (by linear_combination -k2)
    rw [k3]; linear_combination -k1
  obtain ⟨⟨i₀⟩, hcon⟩ := hM
  have hall : ∀ i, lam (simpleRoot i) = lam (simpleRoot i₀) := fun i => by
    obtain ⟨p⟩ := hcon.preconnected i i₀
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  refine ⟨lam (simpleRoot i₀), fun x => ?_⟩
  refine sub_eq_zero.1 (NFORM.nondeg cs fun i => ?_)
  rw [map_sub, map_smul, hlam _ (hs i), hall i, smul_eq_mul, sub_self]

set_option maxHeartbeats 2000000 in
/-- **Remark 6.10**: the homogeneous vector fields of degree `kh + 1` in `D^(m+1)` are the multiples of `q` -/
theorem line (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    (∃ i, q i ≠ 0) ∧ ∀ θ : B → MvPolynomial B ℂ,
      ((∀ i, (θ i).IsHomogeneous (m / 2 * χ.order + 1)) ∧ ∀ u ∈ roots cs, NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * θ i) ↔ ∃ c : ℂ, ∀ i, θ i = C c * q i := by
  classical
  constructor
  · by_contra hc
    push Not at hc
    obtain ⟨i₀⟩ := hM.1
    have := zero_only hM hm he hq hQ (x := fun _ => 1) fun i => by rw [hc i, map_zero]
    exact one_ne_zero (congrFun this i₀)
  intro θ
  constructor
  swap
  · rintro ⟨c, hc⟩
    refine ⟨fun i => by rw [hc]; simpa using (MvPolynomial.isHomogeneous_C B c).mul (hq i), fun u hu => ?_⟩
    have e : ∑ i, C (pr M u (Pi.single i 1)) * θ i = C c * ∑ i, C (pr M u (Pi.single i 1)) * q i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hc]; ring
    rw [e]; exact dvd_mul_of_dvd_right (dvd_all_roots hM hm he hQ hu) _
  rintro ⟨hθ, hd⟩
  obtain ⟨c, hc, hdet⟩ := det_eq hM hm he hq hQ
  set A : MvPolynomial B ℂ := ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m with hA
  have hA0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (lf_ne0 cs hu)
  have hroot : ∀ {u : B →₀ ℝ}, u ∈ CLHREAL.PR cs → u ∈ roots cs := fun hu => ((CLHREAL.mem_PR cs).1 hu).1
  -- Cramer's rule
  have h1 : ∀ j, A ∣ ((Jm q).updateCol j θ).det := fun j =>
    Finset.prod_dvd_of_isRelPrime (rel_prime cs m) fun u hu => by
      obtain ⟨i₀, hi⟩ := NFEXP.lf_ne (pr_ne cs hu)
      refine dvd_det _ (fun i => pr M u (Pi.single i 1)) hi _ fun k => ?_
      by_cases hk : k = j
      · subst hk
        simp only [Matrix.updateCol_self, MvPolynomial.algebraMap_eq]
        exact (pow_dvd_pow _ (Nat.le_succ m)).trans (hd u (hroot hu))
      · simp only [Matrix.updateCol_ne hk]
        exact row_dvd (dvd_all_roots hM hm he hQ (hroot hu)) k
  choose ε hε using h1
  have h2 : ∀ i, ∑ j, pderiv j (q i) * ε j = C c * θ i := fun i => by
    have h3 := congrFun (Matrix.mulVec_cramer (Jm q) θ) i
    rw [Pi.smul_apply, smul_eq_mul, hdet] at h3
    have h4 : (Jm q *ᵥ (Jm q).cramer θ) i = A * ∑ j, pderiv j (q i) * ε j := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.cramer_apply, hε j]; change pderiv j (q i) * _ = _; ring
    rw [h4] at h3
    exact mul_left_cancel₀ hA0 (h3.trans (by ring))
  -- the linear part
  let η : B → MvPolynomial B ℂ := fun j => homogeneousComponent 1 (ε j)
  have hη : ∀ j, (η j).IsHomogeneous 1 := fun j => MvPolynomial.homogeneousComponent_isHomogeneous _ _
  have h3 : ∀ i, ∑ j, pderiv j (q i) * η j = C c * θ i := fun i => by
    have h4 := congrArg (homogeneousComponent (m / 2 * χ.order + 1)) (h2 i)
    rw [map_sum, MvPolynomial.homogeneousComponent_of_mem ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (by simpa using (MvPolynomial.isHomogeneous_C B c).mul (hθ i))), if_pos rfl] at h4
    rw [← h4]
    exact Finset.sum_congr rfl fun j _ => (comp_mul (by simpa using (hq i).pderiv (i := j)) 1).symm
  -- `b ∘ η = λ_b b`
  have h5 : ∀ u ∈ CLHREAL.PR cs, ∃ l : ℂ, ∀ x, pr M u (fun j => eval x (η j)) = l * pr M u x := fun u hu => by
    obtain ⟨r, hr⟩ := dvd_all_roots hM hm he hQ (hroot hu)
    have hnr := cofactor hM hm he hq hQ hu hr
    set l := NFEXP.lf (pr M u) with hl
    set T : MvPolynomial B ℂ := ∑ j, C (pr M u (Pi.single j 1)) * η j with hT
    have hTh : T.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by simpa using (MvPolynomial.isHomogeneous_C B (pr M u (Pi.single j 1))).mul (hη j)
    have e1 : ∑ j, pderiv j (∑ i, C (pr M u (Pi.single i 1)) * q i) * η j = C c * ∑ i, C (pr M u (Pi.single i 1)) * θ i := by
      simp only [map_sum, MvPolynomial.pderiv_C_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc ∑ j, C (pr M u (Pi.single i 1)) * pderiv j (q i) * η j = C (pr M u (Pi.single i 1)) * ∑ j, pderiv j (q i) * η j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [h3 i]; ring
    have e2 : ∀ j, pderiv j (l ^ (m + 1) * r) = l ^ m * (((m + 1 : ℕ) : MvPolynomial B ℂ) * C (pr M u (Pi.single j 1)) * r) + l ^ (m + 1) * pderiv j r := fun j => by
      rw [Derivation.leibniz, Derivation.leibniz_pow, hl, pd_lf]
      simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]; ring
    have e3 : l ^ (m + 1) ∣ l ^ m * (((m + 1 : ℕ) : MvPolynomial B ℂ) * (r * T)) := by
      have h6 : l ^ m * (((m + 1 : ℕ) : MvPolynomial B ℂ) * (r * T)) = C c * ∑ i, C (pr M u (Pi.single i 1)) * θ i - l ^ (m + 1) * ∑ j, pderiv j r * η j := by
        rw [← e1, hr, hT]
        simp only [e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        rw [eq_sub_iff_add_eq]
        congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
      rw [h6]
      exact dvd_sub (dvd_mul_of_dvd_right (hd u (hroot hu)) _) (dvd_mul_right _ _)
    rw [pow_succ] at e3
    have e4 := (mul_dvd_mul_iff_left (pow_ne_zero m (lf_ne0 cs hu))).1 e3
    have e5 : l ∣ T := by
      rcases (prim cs hu).dvd_or_dvd e4 with h7 | h7
      · refine absurd (isUnit_of_dvd_unit h7 ?_) (prim cs hu).not_unit
        have : ((m + 1 : ℕ) : MvPolynomial B ℂ) = C ((m + 1 : ℕ) : ℂ) := by simp
        rw [this]; exact (isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero m)).map C
      · exact ((prim cs hu).dvd_or_dvd h7).resolve_left hnr
    obtain ⟨s, hs⟩ := lin_ratio (lf_hom _) hTh (lf_ne0 cs hu) e5
    refine ⟨s, fun x => ?_⟩
    have h8 := congrArg (eval x) hs
    rw [hT, map_sum, map_mul, NFEXP.eval_lf, MvPolynomial.eval_C] at h8
    rw [pr_exp, ← h8]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C]
  obtain ⟨μ, hμ⟩ := scalar_of_roots (cs := cs) hM (fun x j => eval x (η j)) h5
  refine ⟨c⁻¹ * (μ * ((m / 2 * χ.order + 1 : ℕ) : ℂ)), fun i => MvPolynomial.funext fun x => ?_⟩
  have h9 := congrArg (eval x) (h3 i)
  have h10 := congrArg (eval x) (hq i).sum_X_mul_pderiv
  rw [map_sum, map_nsmul] at h10
  rw [map_sum, map_mul, MvPolynomial.eval_C] at h9
  have h11 : ∑ j, eval x (pderiv j (q i) * η j) = μ * (((m / 2 * χ.order + 1 : ℕ) : ℂ) * eval x (q i)) := by
    rw [← nsmul_eq_mul, ← h10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : eval x (η j) = μ * x j := congrFun (hμ x) j
    rw [map_mul, map_mul, MvPolynomial.eval_X, this]; ring
  rw [h11] at h9
  rw [map_mul, MvPolynomial.eval_C]
  field_simp
  linear_combination -h9

/-- **Remark 6.10**: the components of `q` are quasi-invariants of the multiplicity `k` -/
theorem quasi_invariant (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) (a : B →₀ ℝ) :
    (∀ x, pr M a (Qf q x) - pr M a (Qf q (CLHREAL.wC cs (rootRefl cs u) x)) = 2 * (F16.CoxeterMatrix.geometricForm M a u : ℝ) * pr M u (Qf q x)) ∧
    ∃ r : MvPolynomial B ℂ, ∀ x, pr M a (Qf q x) - pr M a (Qf q (CLHREAL.wC cs (rootRefl cs u) x)) = pr M u x ^ (m + 1) * eval x r := by
  have h1 : ∀ x, pr M a (Qf q x) - pr M a (Qf q (CLHREAL.wC cs (rootRefl cs u) x)) = 2 * (F16.CoxeterMatrix.geometricForm M a u : ℝ) * pr M u (Qf q x) := fun x => by
    have h2 : Qf q (CLHREAL.wC cs (rootRefl cs u) x) = CLHREAL.wC cs (rootRefl cs u) (Qf q x) := by rw [ew, ew]; exact hQ.equi _ x
    rw [h2, NFORM.wC_refl cs hu, map_sub, map_smul, CLHREAL.pr_cv, smul_eq_mul]; ring
  refine ⟨h1, ?_⟩
  obtain ⟨r, hr⟩ := dvd_all_roots hM hm he hQ ((CLHREAL.mem_PR cs).1 hu).1
  refine ⟨C (2 * ((F16.CoxeterMatrix.geometricForm M a u : ℝ) : ℂ)) * r, fun x => ?_⟩
  have h2 := congrArg (eval x) hr
  rw [map_sum, map_mul, map_pow, NFEXP.eval_lf] at h2
  have h3 : pr M u (Qf q x) = pr M u x ^ (m + 1) * eval x r := by
    rw [pr_exp, ← h2]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C]
  rw [h1, h3, map_mul, MvPolynomial.eval_C]; ring

/-! ### Remark 6.9 -/
/-- `dq_x` on the quotients: the differential of the induced map of the projective space at `[x]` -/
def Dq {q : B → MvPolynomial B ℂ} {n : ℕ} (hq : ∀ i, (q i).IsHomogeneous n) (x : B → ℂ) : ((B → ℂ) ⧸ Submodule.span ℂ {x}) →ₗ[ℂ] ((B → ℂ) ⧸ Submodule.span ℂ {Qf q x}) :=
  Submodule.mapQ _ _ (fderiv ℂ (Qf q) x).toLinearMap (by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    show fderiv ℂ (Qf q) x x ∈ _
    rw [euler_of_scale (Qf_diff q x) (Qf_hom hq)]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- **Remark 6.9**: the induced map of the projective space and its critical points -/
theorem projective_map (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    -- the induced map
    (∃ F : Projectivization ℂ (B → ℂ) → Projectivization ℂ (B → ℂ), ∀ x (hx : x ≠ 0), ∃ hq0 : Qf q x ≠ 0, F (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ (Qf q x) hq0) ∧
    -- it is holomorphic: near each `x ≠ 0` one component `q_j` is not zero, and `y ↦ q(y)/q_j(y)` is holomorphic at `x`
    (∀ x : B → ℂ, x ≠ 0 → ∃ j, eval x (q j) ≠ 0 ∧ AnalyticAt ℂ (fun y i => eval y (q i) / eval y (q j)) x) ∧
    -- off the mirrors its differential is bijective
    (∀ x, (∀ u ∈ CLHREAL.PR cs, pr M u x ≠ 0) → Function.Bijective (Dq hq x)) ∧
    -- each mirror is mapped to itself
    (∀ u ∈ CLHREAL.PR cs, ∀ x, pr M u x = 0 → pr M u (Qf q x) = 0) ∧
    -- a critical point and all its iterates are on one of the finitely many mirrors
    ∀ x, ¬ Function.Bijective (Dq hq x) → ∃ u ∈ CLHREAL.PR cs, ∀ r : ℕ, pr M u ((Qf q)^[r] x) = 0 := by
  have h0 : ∀ x : B → ℂ, x ≠ 0 → Qf q x ≠ 0 := fun x hx h => hx (zero_only hM hm he hq hQ fun i => congrFun h i)
  have hmir : ∀ u ∈ CLHREAL.PR cs, ∀ x, pr M u x = 0 → pr M u (Qf q x) = 0 := fun u hu x hx => by
    obtain ⟨r, hr⟩ := dvd_all_roots hM hm he hQ ((CLHREAL.mem_PR cs).1 hu).1
    have h2 := congrArg (eval x) hr
    rw [map_sum, map_mul, map_pow, NFEXP.eval_lf, hx, zero_pow (Nat.succ_ne_zero m), zero_mul] at h2
    rw [pr_exp, ← h2]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C]
  have hbij : ∀ x, (∀ u ∈ CLHREAL.PR cs, pr M u x ≠ 0) → Function.Bijective (Dq hq x) := fun x hx => by
    have hb := Yx_bij hM hm he hq hQ x
    have hY : Yx cs x = Set.univ := Set.eq_univ_of_forall fun v u hu h => absurd h (hx u hu)
    rw [hY, Set.bijOn_univ] at hb
    have hκ : (((m / 2 * χ.order + 1 : ℕ)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero (m / 2 * χ.order))
    have hE : fderiv ℂ (Qf q) x x = ((m / 2 * χ.order + 1 : ℕ) : ℂ) • Qf q x := euler_of_scale (Qf_diff q x) (Qf_hom hq)
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun v => ?_
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      intro hv
      have h1 : fderiv ℂ (Qf q) x v ∈ Submodule.span ℂ {Qf q x} := (Submodule.Quotient.mk_eq_zero _).1 hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton.2 ⟨c * (((m / 2 * χ.order + 1 : ℕ)) : ℂ)⁻¹, hb.injective ?_⟩)
      show fderiv ℂ (Qf q) x _ = fderiv ℂ (Qf q) x v
      rw [map_smul, hE, smul_smul, inv_mul_cancel_right₀ hκ, hc]
    · intro w
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨v, hv⟩ := hb.surjective w
      exact ⟨Submodule.Quotient.mk v, congrArg Submodule.Quotient.mk hv⟩
  refine ⟨⟨Projectivization.lift (fun x : {v : B → ℂ // v ≠ 0} => Projectivization.mk ℂ (Qf q x.1) (h0 _ x.2)) ?_, fun x hx => ⟨h0 x hx, rfl⟩⟩, fun x hx => ?_, hbij, hmir, fun x hx => ?_⟩
  · intro a b t hab
    have ht : t ≠ 0 := fun h => a.2 (by rw [hab, h, zero_smul])
    refine (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨t ^ (m / 2 * χ.order + 1), ?_⟩
    rw [hab, Qf_hom hq]
  · obtain ⟨j, hj⟩ : ∃ j, eval x (q j) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 x hx (funext hc)
    exact ⟨j, hj, analyticAt_pi_iff.2 fun i => (ev_ana q x i).div (ev_ana q x j) hj⟩
  · have h1 : ∃ u ∈ CLHREAL.PR cs, pr M u x = 0 := by
      by_contra hc
      push Not at hc
      exact hx (hbij x hc)
    obtain ⟨u, hu, h2⟩ := h1
    refine ⟨u, hu, fun r => ?_⟩
    induction r with
    | zero => exact h2
    | succ r ih => rw [Function.iterate_succ_apply']; exact hmir u hu _ ih

/-- the iterates are differentiable and homogeneous of the degree `κ^r` -/
theorem iter_facts {q : B → MvPolynomial B ℂ} {n : ℕ} (hq : ∀ i, (q i).IsHomogeneous n) (r : ℕ) : (∀ z, DifferentiableAt ℂ ((Qf q)^[r]) z) ∧ ∀ (c : ℂ) z, (Qf q)^[r] (c • z) = c ^ n ^ r • (Qf q)^[r] z := by
  induction r with
  | zero => exact ⟨fun z => differentiableAt_id, fun c z => by simp⟩
  | succ r ih =>
    refine ⟨fun z => ?_, fun c z => ?_⟩
    · rw [Function.iterate_succ']; exact (Qf_diff q _).comp z (ih.1 z)
    · rw [Function.iterate_succ_apply', ih.2, Qf_hom hq, ← pow_mul, ← pow_succ, Function.iterate_succ_apply']

/-- **Remark 6.9**: `d(q^r)_p(p) = κ^r p` at a fixed point `p` of `q^r`, and the step from the projective space to `V_C` -/
theorem iterate_euler (hM : F16.IsIrreducible M) (hm : 2 ≤ m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) {r : ℕ} (hr : 1 ≤ r) {p : B → ℂ} (hp : (Qf q)^[r] p = p) :
    fderiv ℂ ((Qf q)^[r]) p p = (((m / 2 * χ.order + 1) ^ r : ℕ) : ℂ) • p ∧
    ∃ hle : Submodule.span ℂ {p} ≤ (Submodule.span ℂ {p}).comap (fderiv ℂ ((Qf q)^[r]) p).toLinearMap,
      -- if `1` is no eigenvalue of the differential on `V_C/Cp`, then `1` is no eigenvalue of `d(q^r)_p`
      (p ≠ 0 → (∀ v, Submodule.mapQ _ _ (fderiv ℂ ((Qf q)^[r]) p).toLinearMap hle v = v → v = 0) → ∀ v, fderiv ℂ ((Qf q)^[r]) p v = v → v = 0) := by
  obtain ⟨h1, h2⟩ := iter_facts hq r
  have hE : fderiv ℂ ((Qf q)^[r]) p p = (((m / 2 * χ.order + 1) ^ r : ℕ) : ℂ) • p := by
    have := euler_of_scale (h1 p) h2
    rwa [hp] at this
  refine ⟨hE, ?_, fun hp0 h v hv => ?_⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    show fderiv ℂ ((Qf q)^[r]) p p ∈ _
    rw [hE]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h3 := h (Submodule.Quotient.mk v) (congrArg Submodule.Quotient.mk hv)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h3)
  rw [map_smul, hE, smul_smul] at hv
  have h4 : c * (((m / 2 * χ.order + 1) ^ r : ℕ) : ℂ) = c := smul_left_injective ℂ hp0 hv
  have ho : 0 < χ.order := by have := SGINST.two_le_order cs χ hM; omega
  have h5 : 2 ≤ m / 2 * χ.order + 1 := by have := Nat.mul_pos (show 0 < m / 2 by omega) ho; omega
  have h6 : (1 : ℕ) < (m / 2 * χ.order + 1) ^ r := Nat.one_lt_pow (by omega) (by omega)
  have h7 : c = 0 := by
    by_contra hc
    have h8 : (((m / 2 * χ.order + 1) ^ r : ℕ) : ℂ) = 1 := mul_left_cancel₀ hc (by rw [h4, mul_one])
    have : (m / 2 * χ.order + 1) ^ r = 1 := by exact_mod_cast h8
    omega
  rw [h7, zero_smul]
end MilnorFibres.EvenMapRemarks
end
#print axioms MilnorFibres.EvenMapRemarks.line
#print axioms MilnorFibres.EvenMapRemarks.quasi_invariant
#print axioms MilnorFibres.EvenMapRemarks.projective_map
#print axioms MilnorFibres.EvenMapRemarks.iterate_euler
