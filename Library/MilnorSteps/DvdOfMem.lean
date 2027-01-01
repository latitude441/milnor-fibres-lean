/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.TwoGen
public import Library.MilnorSteps.DegreesDvd
public import Library.MilnorTools.GcdEqOneOfDvdTwo
public import Library.MilnorTools.DlSmulSelf
public import Library.MilnorTools.FermatFibBouquet

@[expose] public section

/-!
# An invariant form with a given singular point on a fixed space

HAND PROOF. (1) `dvd_of_mem`: a form in the ring of forms `p_i` whose degrees `g` divides has a degree divisible by `g`. (2) `joinP`: let `R` be the ring of forms `p_i` in at least three variables, with a form of degree `mh + 2` in `R` with the only critical point `0`. Then the `p_i` have only the common zero `0`. Divide all degrees by their
greatest common divisor `g`. If the least degree is `g`, the theorem for a generator of degree one applies (`thm2`). If it is `2g`, take a second generator of least odd degree (`two_gen`); the cases `m ≥ 5` and `m = 3` are done apart. In each case there is a form of degree `mh + 2` in `R` with an `A₃` point off the zero set of a given
polynomial `G`. (3) `res`: the restriction of a polynomial along a linear map, with its values, its degree and its gradient. (4) `crit_res`: let `P` be invariant under a finite group `H` with the only critical point `0`. At a point `x` of the fixed space of `H` the differential of `P` is `H`-invariant. If it is `0` on the fixed space, it is `0` on
the whole space, by averaging over `H`; so `x = 0`. (5) `form_coord`: restrict the basic invariants of `W` to the fixed space of `H`. By (4) and the degree statement for `W` the conditions of (2) hold, and each form in the ring of the restrictions is the restriction of an invariant form of the same degree.

FIDELITY. This is a support file; it states no printed result by itself. `crit_res` is the usual fact that an isolated critical point restricts to the fixed space of a symmetry group (label lem:restrict); here the group is a subgroup of `W × μ_D` and the fixed space is given by an injective linear map.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

section joinP

variable {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → PS s} {d : ι → ℕ}

theorem dvd_of_mem (hp : ∀ i, (p i).IsHomogeneous (d i)) {f : PS s} (hf : f ∈ Rg p) {n g : ℕ} (hn : f.IsHomogeneous n) (h0 : f ≠ 0) (hg : ∀ i, g ∣ d i) : g ∣ n := by
  by_contra h
  apply h0
  have := mono_ind hp hf hn ⊥ fun μ hμ => by
    exfalso; apply h; rw [← hμ]; exact Finset.dvd_sum fun i _ => (hg i).mul_left _
  simpa using this

/-- Theorems 1, 2, 3 joined, for an abstract graded ring of polynomials -/
theorem joinP {h m g : ℕ} {i1 : ι} (hs : 3 ≤ s) (h2 : ∀ i, 0 < d i) (hle : ∀ i, d i ≤ h) (hp : ∀ i, (p i).IsHomogeneous (d i)) (hne : ∀ i, p i ≠ 0) (hm : 3 ≤ m) (hmo : m % 2 = 1)
    {f : PS s} (hf : f ∈ Rg p) (hfh : f.IsHomogeneous (m * h + 2)) (hfc : Crit0 f) (hg : ∀ i, g ∣ d i) (hgm : ∀ k, (∀ i, k ∣ d i) → k ∣ g) (hmin : ∀ i, d i1 ≤ d i) (ht : d i1 = g ∨ d i1 = 2 * g)
    (h3 : d i1 = 2 * g → m = 3 → (∃ f' ∈ Rg p, f'.IsHomogeneous (h + 2) ∧ Crit0 f') ∧ ∃ N H', 3 * h + 2 = g * N ∧ h + 2 = g * H' ∧
      ((N % 2 = 1 ∧ (2 ≤ g ∨ ∀ i, d i = 2 → i = i1)) ∨ (N % 2 = 0 ∧ H' % 2 = 0 ∧ Irreducible (p i1)))) (G : PS s) (hG : G ≠ 0) :
    ∃ x, eval x G ≠ 0 ∧ A3Form (Rg p) (m * h + 2) x := by
  classical
  have hfi := irr hs (by omega) hfh hfc
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun e => by have := h2 i1; have := Nat.eq_zero_of_zero_dvd (e ▸ hg i1); omega
  obtain ⟨N, hN⟩ := dvd_of_mem hp hf hfh hfi.ne_zero hg
  have hh1 : 0 < h := (h2 i1).trans_le (hle i1)
  have hmh : 3 * h ≤ m * h := Nat.mul_le_mul_right h hm
  have hz : ZO p Finset.univ := zo_of hp hf hfh hfc _ fun μ hμ => by
    have := count_le hle Finset.univ μ
    rw [hμ] at this
    by_contra hc
    have := Nat.mul_le_mul_right h (show ∑ i, μ i ≤ 1 by omega)
    omega
  choose δ hδ using hg
  have hδ0 : ∀ i, 0 < δ i := fun i => Nat.pos_of_ne_zero fun e => by have := h2 i; rw [hδ, e] at this; omega
  have hgcd : ∀ k, (∀ i, k ∣ δ i) → k = 1 := fun k hk => by
    have h4 := hgm (g * k) fun i => by rw [hδ]; exact Nat.mul_dvd_mul_left g (hk i)
    have h5 : g * k ∣ g * 1 := by rwa [mul_one]
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left hg0 h5)
  rw [hN] at hfh ⊢
  rcases ht with ht | ht
  · have h1 : δ i1 = 1 := Nat.eq_of_mul_eq_mul_left hg0 (by rw [← hδ, ht, mul_one])
    exact thm2 hs hg0 one_pos hδ h1 hδ0 hgcd hp hle hne hz (by rw [← hN]; omega) G hG
  · have h1 : δ i1 = 2 := Nat.eq_of_mul_eq_mul_left hg0 (by rw [← hδ, ht, mul_comm])
    have h22 : ∀ i, 2 ≤ δ i := fun i => by
      have h4 := hmin i
      rw [hδ, hδ i, h1] at h4
      exact Nat.le_of_mul_le_mul_left h4 hg0
    obtain ⟨j, hj⟩ : ∃ j, δ j % 2 = 1 := by
      by_contra hc
      push Not at hc
      have := hgcd 2 fun i => Nat.dvd_of_mod_eq_zero (by have := hc i; omega)
      omega
    obtain ⟨io, hio, hmio⟩ := Finset.exists_min_image (Finset.univ.filter fun i => δ i % 2 = 1) δ ⟨j, by simpa using hj⟩
    obtain ⟨x, hxG, T, tE, tO⟩ := two_gen (i1 := i1) (io := io) hs hg0 hδ h1 h22 (by simpa using hio) (fun j hj => hmio j (by simpa using hj)) hp hle hne G hG
    refine ⟨x, hxG, ?_⟩
    by_cases h5 : 5 ≤ m
    · have h6 : 5 * h ≤ m * h := Nat.mul_le_mul_right h h5
      exact T.m5 (by rw [← hN]; omega) hz hf hfh hfi
    · have hm3 : m = 3 := by omega
      subst hm3
      obtain ⟨⟨f', hf', hfh', hfc'⟩, N', H', hN', hH', h7⟩ := h3 ht rfl
      have : N' = N := Nat.eq_of_mul_eq_mul_left hg0 (hN'.symm.trans hN)
      subst this
      rcases h7 with ⟨h7, h8⟩ | ⟨h7, h8, h9⟩
      · exact T.m3odd hN'.symm h7 hH' h8 hz hf hfh hfi hf' hfh' hfc' tE tO
      · exact T.m3even hN'.symm h7 hH' h8 hz h9 hf' hfh' hfc'

end joinP

section res

variable {B : Type} [Fintype B] [DecidableEq B] {s : ℕ}

theorem hom_smul {P : MvPolynomial B ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (c : ℂ) (x : B → ℂ) : eval (c • x) P = c ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have h1 : ∑ i, μ i = n := by
    have : μ.degree = n := by
      by_contra h
      exact (mem_support_iff.1 hμ) (hP.coeff_eq_zero h)
    rw [← this, Finsupp.degree_eq_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, h1]; ring

theorem evB (P : MvPolynomial B ℂ) (x v : B → ℂ) : fderiv ℂ (fun y : B → ℂ => eval y P) x v = ∑ b, eval x (pderiv b P) * v b := by
  have an : ∀ P : MvPolynomial B ℂ, AnalyticAt ℂ (fun y => eval y P) x := fun P => AnalyticOnNhd.eval_mvPolynomial P x (Set.mem_univ x)
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have : (fun y : B → ℂ => eval y (p + q)) = fun y => eval y p + eval y q := by funext y; simp
    rw [this, fderiv_fun_add (an p).differentiableAt (an q).differentiableAt, ContinuousLinearMap.add_apply, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [map_add, map_add, add_mul]
  | mul_X p i hp =>
    have : (fun y : B → ℂ => eval y (p * X i)) = fun y => eval y p * y i := by funext y; simp
    have h2 : fderiv ℂ (fun y : B → ℂ => y i) x v = v i := by
      have : (fun y : B → ℂ => y i) = (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) i) := rfl
      rw [this, ContinuousLinearMap.fderiv]; rfl
    rw [this, fderiv_fun_mul (an p).differentiableAt (by fun_prop), ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hp, h2]
    have h3 : ∀ b, eval x (pderiv b (p * X i)) * v b = (if b = i then eval x p * v i else 0) + x i * (eval x (pderiv b p) * v b) := fun b => by
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : b = i
      · subst h; simp; ring
      · simp [h, Pi.single_apply, Ne.symm h]; ring
    rw [Finset.sum_congr rfl fun b _ => h3 b, Finset.sum_add_distrib, Finset.sum_ite_eq', ← Finset.mul_sum]
    simp

/-- the restriction of a polynomial along a linear map -/
def res (a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ)) : MvPolynomial B ℂ →ₐ[ℂ] PS s := aeval fun b => ∑ l, C (a (Pi.single l 1) b) * X l

theorem res_ev (a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ)) (P : MvPolynomial B ℂ) (y : Fin s → ℂ) : eval y (res a P) = eval (a y) P := by
  have h1 : ∀ b, eval y (∑ l, C (a (Pi.single l 1) b) * X l : PS s) = a y b := fun b => by
    have h2 : a y = ∑ l, y l • a (Pi.single l 1) := by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← map_smul]; congr 1
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [h2, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by simp [mul_comm]
  induction P using MvPolynomial.induction_on with
  | C c => simp [res]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, eval_X, res, aeval_X, h1]

theorem res_hom (a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ)) {P : MvPolynomial B ℂ} {n : ℕ} (hP : P.IsHomogeneous n) : (res a P).IsHomogeneous n := by
  have := hP.aeval (g := fun b => (∑ l, C (a (Pi.single l 1) b) * X l : PS s)) (n := 1) fun b => IsHomogeneous.sum _ _ _ fun l _ => by
    have := (isHomogeneous_C (Fin s) (a (Pi.single l 1) b)).mul (isHomogeneous_X ℂ l)
    rwa [zero_add] at this
  rwa [one_mul] at this

theorem res_gr (a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ)) (P : MvPolynomial B ℂ) (y v : Fin s → ℂ) : gr (res a P) y ⬝ᵥ v = ∑ b, eval (a y) (pderiv b P) * a v b := by
  rw [← ev_fd, ← evB]
  have h1 : (fun z : Fin s → ℂ => eval z (res a P)) = (fun x : B → ℂ => eval x P) ∘ a.toContinuousLinearMap := by funext z; exact res_ev a P z
  rw [h1, fderiv_comp _ (AnalyticOnNhd.eval_mvPolynomial P _ (Set.mem_univ _)).differentiableAt a.toContinuousLinearMap.differentiableAt, ContinuousLinearMap.fderiv]
  rfl

end res

section grp

open F1 F16 DegM

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {s D : ℕ}

theorem gg_ev {P : MvPolynomial B ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (hi : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) (g : MILROT.GG cs D) (z : B → ℂ) : eval (g • z) P = ((g.2 : ℂˣ) : ℂ) ^ n * eval z P := by
  rw [MILROT.gg_smul, hom_smul hP, hi]

/-- **lem:restrict** a form with the only critical point 0 that is invariant under `H` has this property on the fixed space of `H` -/
theorem crit_res (hD : D ≠ 0) {H : Subgroup (MILROT.GG cs D)} {P : MvPolynomial B ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (hi : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P)
    (hz : ∀ g ∈ H, ((g.2 : ℂˣ) : ℂ) ^ n = 1) (hc : ∀ x : B → ℂ, (∀ b, eval x (pderiv b P) = 0) → x = 0) (a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ)) (ha : Function.Injective a) (har : ∀ x, x ∈ FE cs D H ↔ ∃ y, a y = x) :
    Crit0 (res a P) := by
  haveI : NeZero D := ⟨hD⟩
  haveI : Finite (MILROT.GG cs D) := inferInstanceAs (Finite (W × rootsOfUnity D ℂ))
  haveI : Fintype H := Fintype.ofFinite H
  intro y hy
  have hx : a y ∈ FE cs D H := (har _).2 ⟨y, rfl⟩
  set φ := fderiv ℂ (fun x : B → ℂ => eval x P) (a y) with hφ
  have hdf : ∀ x, DifferentiableAt ℂ (fun x : B → ℂ => eval x P) x := fun x => (AnalyticOnNhd.eval_mvPolynomial P x (Set.mem_univ x)).differentiableAt
  have h0 : ∀ x ∈ FE cs D H, φ x = 0 := fun x hx' => by
    obtain ⟨v, rfl⟩ := (har x).1 hx'
    rw [hφ, evB, ← res_gr, hy, zero_dotProduct]
  have h1 : ∀ g ∈ H, ∀ v, φ (g • v) = φ v := by
    intro g hg v
    let L : (B → ℂ) →L[ℂ] (B → ℂ) := ((g.2 : ℂˣ) : ℂ) • (LINEZ.gC cs g.1 : (B → ℂ) →L[ℂ] (B → ℂ))
    have hL : ∀ z, L z = g • z := fun z => rfl
    have h2 : (fun x : B → ℂ => eval x P) ∘ L = fun x : B → ℂ => eval x P := by
      funext z
      change eval (L z) P = eval z P
      rw [hL, gg_ev hP hi, hz g hg, one_mul]
    have h3 := fderiv_comp (a y) (hdf (L (a y))) L.differentiableAt
    rw [h2, ContinuousLinearMap.fderiv, hL, hx g hg] at h3
    have h4 := congrArg (fun T : (B → ℂ) →L[ℂ] ℂ => T v) h3
    exact h4.symm
  have h5 : ∀ v, φ v = 0 := by
    intro v
    have h6 : (∑ g : H, g.1 • v) ∈ FE cs D H := fun g hg => by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ fun k => by rw [Equiv.coe_mulLeft, ← mul_smul]; rfl
    have h7 := h0 _ h6
    rw [map_sum, Finset.sum_congr rfl fun g _ => h1 g.1 g.2 v, Finset.sum_const, nsmul_eq_mul] at h7
    refine (mul_eq_zero.1 h7).resolve_left ?_
    rw [Finset.card_univ]; exact_mod_cast Fintype.card_ne_zero
  have h8 : a y = 0 := hc _ fun b => by
    have := h5 (Pi.single b 1)
    rw [hφ, evB] at this
    simpa [Pi.single_apply] using this
  exact ha (by rw [h8, map_zero])

/-- the hermitian form of the group is positive -/
theorem bfC_pos (cs : CoxeterSystem M W) {x : B → ℂ} (hx : L101MS.bfC M x (MILROT.cjv x) = 0) : x = 0 := by
  let u : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun b => (x b).re
  let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun b => (x b).im
  have h1 : (L101MS.bfC M x (MILROT.cjv x)).re = CoxeterMatrix.geometricForm M u u + CoxeterMatrix.geometricForm M v v := by
    rw [L101MS.bfC_apply, L101MS.form_eq, L101MS.form_eq]
    simp only [dotProduct, mulVec, Matrix.map_apply, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : MILROT.cjv x j = (starRingEnd ℂ) (x j) := rfl
    rw [h2]
    simp [u, v, Complex.mul_re, Complex.mul_im]
  rw [hx, Complex.zero_re] at h1
  have hnn : ∀ w : B →₀ ℝ, 0 ≤ CoxeterMatrix.geometricForm M w w := fun w => by
    by_cases hw : w = 0
    · rw [hw]; simp
    · exact (Glue.geometricForm_pos cs w hw).le
  have hu : u = 0 := by
    by_contra h
    have := Glue.geometricForm_pos cs u h
    have := hnn v
    linarith
  have hv : v = 0 := by
    by_contra h
    have := Glue.geometricForm_pos cs v h
    have := hnn u
    linarith
  funext b
  apply Complex.ext
  · exact DFunLike.congr_fun hu b
  · exact DFunLike.congr_fun hv b

/-- **the invariant form with an `A₃` point, in the coordinates of the simple roots.** `a` is a parametrisation of the fixed space `FE cs D H` -/
theorem form_coord (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) {D : ℕ} (hDdef : D = m * χ.order + 2) (H : Subgroup (MILROT.GG cs D)) (hs : 3 ≤ s)
    (a : (Fin s → ℂ) →ₗ[ℂ] (B → ℂ)) (ha : Function.Injective a) (har : ∀ x, x ∈ FE cs D H ↔ ∃ y, a y = x) (G : PS s) (hG : G ≠ 0) :
    ∃ F : MvPolynomial B ℂ, F.IsHomogeneous D ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) F = eval z F) ∧ ∃ x, eval x G ≠ 0 ∧ IsA3At (fun y : Fin s → ℂ => eval (a y) F) x := by
  have hdec : ‹DecidableEq B› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hdec
  classical
  have hD0 : D ≠ 0 := by omega
  obtain ⟨d, hd⟩ := L101PL.deg_exists (cs := cs) hM
  obtain ⟨p, hp⟩ := id hd
  have hBI : BI cs p d := hp
  obtain ⟨hpi, hpa, hpg⟩ := hp
  obtain ⟨h2, ⟨i2, hi2, hu2⟩, -⟩ := L101MS.laws_W cs hM hd
  have hle : ∀ i, d i ≤ χ.order := fun i => by
    obtain ⟨l, h3, h4⟩ := L101MS.max_deg hM χ hd
    by_cases h5 : i = l
    · rw [h5, h3]
    · exact (h4 i h5).le
  have hinv : ∀ i, ∀ (w : W) z, eval (LINEZ.gC cs w z) (p i) = eval z (p i) := fun i w z => DegP.inv_gC (hpi i).2.2 w z
  have hadj : ∀ Q : MvPolynomial B ℂ, (∀ (w : W) z, eval (LINEZ.gC cs w z) Q = eval z Q) → Q ∈ Algebra.adjoin ℂ (Set.range p) := fun Q hQ => hpg Q fun w x => by rw [DegP.mC_gC]; exact hQ w x
  have hinv' : ∀ Q ∈ Algebra.adjoin ℂ (Set.range p), ∀ (w : W) z, eval (LINEZ.gC cs w z) Q = eval z Q := fun Q hQ w z => by
    induction hQ using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hinv i w z
    | algebraMap r => exact (eval_C r).trans (eval_C r).symm
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  let I := Iset (FE cs D H) p
  let p' : I → PS s := fun i => res a (p i)
  let d' : I → ℕ := fun i => d i
  have hp' : ∀ i, (p' i).IsHomogeneous (d' i) := fun i => res_hom a (hpi i).2.1
  have hne : ∀ i, p' i ≠ 0 := fun i e => by
    obtain ⟨x, hx, h3⟩ := (Finset.mem_filter.1 i.2).2
    obtain ⟨y, rfl⟩ := (har x).1 hx
    exact h3 (by rw [← res_ev, show res a (p i) = 0 from e, map_zero])
  have h0 : ∀ i, i ∉ I → res a (p i) = 0 := fun i hi => MvPolynomial.funext fun y => by
    rw [res_ev, map_zero]
    by_contra h3
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, a y, (har _).2 ⟨y, rfl⟩, h3⟩)
  have hup : ∀ Q ∈ Algebra.adjoin ℂ (Set.range p), res a Q ∈ Rg p' := fun Q hQ => by
    induction hQ using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      by_cases hi : i ∈ I
      · exact Algebra.subset_adjoin ⟨⟨i, hi⟩, rfl⟩
      · rw [h0 i hi]; exact Subalgebra.zero_mem _
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  have hdn : ∀ Q ∈ Rg p', ∀ n, Q.IsHomogeneous n → ∃ F ∈ Algebra.adjoin ℂ (Set.range p), F.IsHomogeneous n ∧ res a F = Q := fun Q hQ n hn => by
    have := mono_ind hp' hQ hn ((Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range p)) ⊓ homogeneousSubmodule B ℂ n).map (res a).toLinearMap) fun μ hμ => by
      refine ⟨∏ i : I, p i ^ μ i, ⟨?_, ?_⟩, ?_⟩
      · exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i.1)) _
      · rw [SetLike.mem_coe, mem_homogeneousSubmodule]
        have := IsHomogeneous.prod Finset.univ (fun i : I => p i ^ μ i) (fun i => d i * μ i) fun i _ => (hpi i).2.1.pow (μ i)
        rwa [show ∑ i : I, d i * μ i = n by rw [← hμ]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _] at this
      · change res a _ = _
        rw [map_prod]; exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
    obtain ⟨F, ⟨h3, h4⟩, h5⟩ := this
    exact ⟨F, h3, h4, h5⟩
  obtain ⟨P, hP⟩ := OddJoin.good_ex (cs := cs) χ m hM (by omega)
  rw [← hDdef] at hP
  have hroot : ∀ g : MILROT.GG cs D, ((g.2 : ℂˣ) : ℂ) ^ D = 1 := fun g => by
    have := g.2.2
    rw [mem_rootsOfUnity] at this
    have h := congrArg Units.val this
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at h
  have hfc : Crit0 (res a P) := crit_res hD0 hP.hom hP.inv (fun g _ => hroot g) hP.crit a ha har
  obtain ⟨P1, hP1⟩ := OddJoin.good_ex (cs := cs) χ 1 hM le_rfl
  rw [one_mul] at hP1
  have hlev : (∀ g ∈ H, ((g.2 : ℂˣ) : ℂ) ^ (χ.order + 2) = 1) → ∃ f' ∈ Rg p', f'.IsHomogeneous (χ.order + 2) ∧ Crit0 f' := fun hz =>
    ⟨res a P1, hup _ (hadj _ hP1.inv), res_hom a hP1.hom, crit_res hD0 hP1.hom hP1.inv hz hP1.crit a ha har⟩
  have hodd : m % 2 = 1 := Nat.odd_iff.1 hmo
  suffices h : ∃ x, eval x G ≠ 0 ∧ A3Form (Rg p') (m * χ.order + 2) x by
    rw [← hDdef] at h
    obtain ⟨x, hx, Q, hQ, hQh, hQA⟩ := h
    obtain ⟨F, hF, hFh, rfl⟩ := hdn Q hQ D hQh
    refine ⟨F, hFh, hinv' F hF, x, hx, ?_⟩
    have : (fun y : Fin s → ℂ => eval y (res a F)) = fun y => eval (a y) F := funext fun y => res_ev a F y
    rwa [this] at hQA
  have hgcd : ∀ i : I, I.gcd d ∣ d' i := fun i => Finset.gcd_dvd i.2
  have hgcm : ∀ k, (∀ i : I, k ∣ d' i) → k ∣ I.gcd d := fun k hk => Finset.dvd_gcd fun i hi => hk ⟨i, hi⟩
  by_cases hr : ∃ x ∈ FE cs D H, MILROT.cjv x ∉ FE cs D H
  · have hfr : Module.finrank ℂ (FE cs D H) = s := by
      have h3 : FE cs D H = LinearMap.range a := by ext x; rw [har, LinearMap.mem_range]
      rw [h3, LinearMap.finrank_range_of_inj ha, Module.finrank_fin_fun]
    obtain ⟨he3, -, heg, i1, hi1, hmin, ht, hc⟩ : 3 ≤ eH cs D H ∧ 3 ≤ I.card ∧ eH cs D H ∣ I.gcd d ∧ ∃ i₁ ∈ I, (∀ i ∈ I, d i₁ ≤ d i) ∧ (d i₁ = I.gcd d ∨ d i₁ = 2 * I.gcd d) ∧
        (d i₁ = 2 * I.gcd d → ((I.gcd d = eH cs D H ∧ Odd (eH cs D H) ∧ eH cs D H ∣ m - 1) ∨ (Fintype.card B = 8 ∧ χ.order = 30 ∧ eH cs D H = 4 ∧ I.gcd d = 4)) ∧
          (m = 3 → I.gcd d ∣ χ.order + 2 ∧ Odd ((3 * χ.order + 2) / I.gcd d))) := by
      clear_value p' d'
      subst hDdef
      exact DegF.degrees B W M cs hM χ m hm hmo H (by rw [hfr]; exact hs) hr p d hBI
    refine joinP (i1 := (⟨i1, hi1⟩ : I)) hs (fun i => (hpi i).1) (fun i => hle i) hp' hne hm hodd (hup _ (hadj _ hP.inv)) (hDdef ▸ res_hom a hP.hom) hfc hgcd hgcm (fun i => hmin i i.2) ht (fun h3 h4 => ?_) G hG
    obtain ⟨-, h5⟩ := hc h3
    obtain ⟨h6, h7⟩ := h5 h4
    have hg3 : 0 < I.gcd d := Nat.pos_of_ne_zero fun e => by
      have := (hpi i1).1
      rw [show d i1 = 2 * I.gcd d from h3, e] at this; omega
    have hg2 : 2 ≤ I.gcd d := by have := Nat.le_of_dvd hg3 heg; omega
    refine ⟨hlev fun g hg => ?_, (3 * χ.order + 2) / I.gcd d, (χ.order + 2) / I.gcd d, ?_, (Nat.mul_div_cancel' h6).symm, Or.inl ⟨Nat.odd_iff.1 h7, Or.inl hg2⟩⟩
    · obtain ⟨c, hc'⟩ := heg.trans h6
      have h8 := (DegC.gen (cs := cs) (H := H) (Nat.pos_of_ne_zero hD0)).2.2.1 g hg
      have h9 : ((g.2 : ℂˣ) : ℂ) ^ eH cs D H = 1 := h8
      rw [hc', pow_mul, h9, one_pow]
    · have h8 : I.gcd d ∣ D := by
        have h9 := irr hs (by omega) (res_hom a hP.hom) hfc
        exact dvd_of_mem hp' (hup _ (hadj _ hP.inv)) (res_hom a hP.hom) h9.ne_zero hgcd
      rw [hDdef, h4] at h8
      exact (Nat.mul_div_cancel' h8).symm
  · push Not at hr
    obtain ⟨β, hβs, hβ⟩ := L101MS.quad_hom (hi2 ▸ (hpi i2).2.1)
    obtain ⟨c, hc⟩ := L101MS.quad_unique cs hM hβs fun w x => by rw [← hβ, ← hβ]; congr 1; exact (hpi i2).2.2 w x
    have F := L101MS.frm cs
    have hq : ∀ x, eval x (p i2) = c / 2 * L101MS.bfC M x x := fun x => by have := hβ x; rw [hc] at this; linear_combination this / 2
    have hc0 : c / 2 ≠ 0 := fun e => hpa.ne_zero i2 (MvPolynomial.funext fun x => by rw [hq, e, zero_mul, map_zero])
    have hpol : ∀ x y, eval (x + y) (p i2) - eval x (p i2) - eval y (p i2) = c * L101MS.bfC M x y := fun x y => by
      rw [hq, hq, hq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, F.sym y x]; ring
    have hc1 : c ≠ 0 := fun e => hc0 (by rw [e, zero_div])
    obtain ⟨y0, hy0⟩ : ∃ y : Fin s → ℂ, y ≠ 0 := ⟨fun _ => 1, fun e => one_ne_zero (congrFun e ⟨0, by omega⟩)⟩
    have hx0 : a y0 ≠ 0 := fun e => hy0 (ha (by rw [e, map_zero]))
    have hE0 : a y0 ∈ FE cs D H := (har _).2 ⟨y0, rfl⟩
    have hi2I : i2 ∈ I := by
      by_contra h3
      have h4 : ∀ x ∈ FE cs D H, eval x (p i2) = 0 := fun x hx => by
        by_contra h5; exact h3 (Finset.mem_filter.2 ⟨Finset.mem_univ i2, x, hx, h5⟩)
      have h5 := hpol (a y0) (MILROT.cjv (a y0))
      rw [h4 _ ((FE cs D H).add_mem hE0 (hr _ hE0)), h4 _ hE0, h4 _ (hr _ hE0), sub_zero, sub_zero] at h5
      exact hx0 (bfC_pos cs ((mul_eq_zero.1 h5.symm).resolve_left hc1))
    have hz2 : ∀ g ∈ H, ((g.2 : ℂˣ) : ℂ) ^ 2 = 1 := fun g hg => by
      have h3 := hE0 g hg
      have h4 := congrArg MILROT.cjv h3
      have h5 := hr _ hE0 g hg
      rw [MILROT.gg_smul, MILROT.cjv_smul, MILROT.cjv_W] at h4
      rw [MILROT.gg_smul] at h5
      set z : ℂ := ((g.2 : ℂˣ) : ℂ)
      have hz0 : z ≠ 0 := (g.2 : ℂˣ).ne_zero
      have h6 : (z - (starRingEnd ℂ) z) • LINEZ.gC cs g.1 (MILROT.cjv (a y0)) = 0 := by rw [sub_smul, h4, h5, sub_self]
      have h7 : LINEZ.gC cs g.1 (MILROT.cjv (a y0)) ≠ 0 := fun e => by
        rw [e, smul_zero] at h5
        apply hx0
        rw [← MILROT.cjv_cjv (a y0), ← h5]
        funext b; simp [MILROT.cjv]
      have h8 : (starRingEnd ℂ) z = z := (sub_eq_zero.1 ((smul_eq_zero.1 h6).resolve_right h7)).symm
      have h9 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hroot g) hD0
      have h10 := Complex.mul_conj z
      rw [h8, Complex.normSq_eq_norm_sq, h9] at h10
      rw [pow_two, h10]; norm_num
    have hqc : Crit0 (res a (p i2)) := fun y hy => by
      by_contra hy1
      have hay : a y ∈ FE cs D H := (har _).2 ⟨y, rfl⟩
      obtain ⟨v, hv⟩ := (har _).1 (hr _ hay)
      have h3 : gr (res a (p i2)) y ⬝ᵥ v = c * L101MS.bfC M (a y) (a v) := by
        rw [← ev_fd]
        have h4 : (fun z : Fin s → ℂ => eval z (res a (p i2))) = fun z => c / 2 * L101MS.bfC M (a z) (a z) := by funext z; rw [res_ev, hq]
        have h5 : HasDerivAt (fun t : ℂ => c / 2 * L101MS.bfC M (a (y + t • v)) (a (y + t • v))) (c * L101MS.bfC M (a y) (a v)) 0 := by
          have h6 : (fun t : ℂ => c / 2 * L101MS.bfC M (a (y + t • v)) (a (y + t • v))) = fun t => c / 2 * L101MS.bfC M (a y) (a y) + t * (c * L101MS.bfC M (a y) (a v)) + t ^ 2 * (c / 2 * L101MS.bfC M (a v) (a v)) := by
            funext t
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, F.sym (a v) (a y)]; ring
          rw [h6]
          have h7 := (((hasDerivAt_id (0 : ℂ)).mul_const (c * L101MS.bfC M (a y) (a v))).const_add (c / 2 * L101MS.bfC M (a y) (a y))).add (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const (c / 2 * L101MS.bfC M (a v) (a v)))
          refine (h7.congr_deriv ?_)
          simp
        have h8 : HasDerivAt (fun t : ℂ => eval (y + t • v) (res a (p i2))) (fderiv ℂ (fun z : Fin s → ℂ => eval z (res a (p i2))) y v) 0 := by
          have h9 : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
            have := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
            simpa using this
          have h10 := (ev_an (res a (p i2)) (y + (0 : ℂ) • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h9
          rw [zero_smul, add_zero] at h10
          exact h10
        refine h8.unique ?_
        have h11 : (fun t : ℂ => eval (y + t • v) (res a (p i2))) = fun t : ℂ => c / 2 * L101MS.bfC M (a (y + t • v)) (a (y + t • v)) := by funext t; exact congrFun h4 _
        rw [h11]; exact h5
      rw [hy, zero_dotProduct, hv] at h3
      exact hy1 (ha (by rw [bfC_pos cs ((mul_eq_zero.1 h3.symm).resolve_left hc1), map_zero]))
    have hgd : I.gcd d ∣ 2 := hi2 ▸ Finset.gcd_dvd hi2I
    have hg12 : I.gcd d = 1 ∨ I.gcd d = 2 := (Nat.dvd_prime Nat.prime_two).1 hgd
    refine joinP (i1 := (⟨i2, hi2I⟩ : I)) hs (fun i => (hpi i).1) (fun i => hle i) hp' hne hm hodd (hup _ (hadj _ hP.inv)) (hDdef ▸ res_hom a hP.hom) hfc hgcd hgcm (fun i => by change d i2 ≤ d i; rw [hi2]; exact h2 i)
      (by change d i2 = _ ∨ d i2 = _; rw [hi2]; rcases hg12 with h3 | h3 <;> rw [h3] <;> simp) (fun h3 h4 => ?_) G hG
    have hg1 : I.gcd d = 1 := by change d i2 = _ at h3; omega
    refine ⟨hlev fun g hg => ?_, 3 * χ.order + 2, χ.order + 2, by rw [hg1, one_mul], by rw [hg1, one_mul], ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one χ.order with h5 | h5
      · rw [show χ.order + 2 = 2 * ((χ.order + 2) / 2) by omega, pow_mul, hz2 g hg, one_pow]
      · have h6 : ((g.2 : ℂˣ) : ℂ) = 1 := by
          have h7 := hroot g
          have h8 := hz2 g hg
          generalize ((g.2 : ℂˣ) : ℂ) = z at h7 h8 ⊢
          rw [show D = 2 * (D / 2) + 1 by rw [hDdef, h4]; omega, pow_succ, pow_mul, h8, one_pow, one_mul] at h7
          exact h7
        rw [h6, one_pow]
    · rcases Nat.mod_two_eq_zero_or_one χ.order with h5 | h5
      · exact Or.inr ⟨by omega, by omega, irr hs le_rfl (hi2 ▸ hp' ⟨i2, hi2I⟩) hqc⟩
      · exact Or.inl ⟨by omega, Or.inr fun i hi => Subtype.ext (hu2 i hi)⟩

end grp

end PLUF

end
