/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.EvenMapRemarks
public import Library.MilnorBase.Koszul.DeformationForParking

@[expose] public section

/-!
# Remark 6.9: the eigenvalues along the cycles of the induced map, relative to the quoted theorems of Le

PRINTED TEXT (Remark 6.9). "The map $q$ induces a holomorphic map of $\PP(\VC)$. [...] So it is a post-critically finite map, and the periodic points of such maps have a general theory. [...] The statement itself also follows from the general theory: for the cycles off the mirrors, and for all cycles if $n=3$, from two theorems of Le [Le2022, Theorems 1 and 2], and for all cycles and all $n$ from his recent preprint [Le2026]. These results say that each eigenvalue of the differential along the cycle is zero or has an absolute value greater than one, and $dq^r_p(p)=\kappa^rp$ at a fixed point $p$ of $q^r$."

CITED HYPOTHESES (named, never axioms; none of them is proved here).
`LeOutside`: V. T. Le, Periodic points of post-critically algebraic holomorphic endomorphisms, Ergodic Theory Dynam. Systems 42 (2022), no. 7, 2382-2414, doi 10.1017/etds.2021.48, Theorem 2 in arXiv:1906.04097v2.
`LePlane`: the same paper, Theorem 1.
`LeAll`: V. T. Le, Periodic cycles of post-critically finite endomorphisms are either super-saddle or repelling, preprint, arXiv:2611.35828v1, 26 November 2026, Main Theorem. This is a preprint, not a refereed paper.

HAND PROOF of the part that is proved here.
(1) A homogeneous polynomial map `f` of `ℂ^n` of a degree `D ≥ 1` that is zero only at `0` is onto (`onto`). Let `c ≠ 0`, `c_k ≠ 0`. If no `x ≠ 0` has `f(x) ∈ ℂc`, then the forms `c_k f_i - c_i f_k` have no common zero but `0`. So these `n` forms are a regular sequence. But the form with `i = k` is `0`, and `0` is not regular modulo a proper ideal. So some `x ≠ 0` has `f(x) = μc`; here `μ ≠ 0`, and a multiple of `x` has the value `c`.
(2) `q` maps each mirror `H = {u = 0}` onto itself (`mirror_onto`). Let `π` be a linear projection to `H` along a vector `e`. The map `f(z) = q(π z) + u(z)^κ e` is homogeneous of the degree `κ`. As `q(H) ⊂ H`, `u(f(z)) = u(z)^κ u(e)`. So `f(z) ∈ H` only for `z ∈ H`, and there `f = q`. So `f` is zero only at `0`. By (1) `f` is onto, and each point of `H` is a value of `q` on `H`.
(3) The critical points of the induced map `F` are the points of the mirrors (`crit_eq`). Off the mirrors the differential is bijective (`projective_map`). At a point `x` of the mirror of `u` the image of `dq_x` is in the mirror, because `u^(m+1)` divides `u ∘ q`, and `q(x)` is in the mirror. So `dq_x` is not onto modulo `q(x)`.
(4) By (2) and (3) `⋃_{j≥1} F^j(C_F)` is the union of the mirrors (`postcrit_eq`). This is the zero set of the product of the linear forms of the positive roots. So `F` is post-critically finite (`induced_pcf`).
(5) `cycles`: apply the hypothesis to `F` and to `a = r`. If `p` is on no mirror, then no `q^j(p)` is on a mirror, since otherwise `p = q^(rj)(p)` is on it. If `n = 1`, the projective space is a point and there is no eigenvalue. An eigenvalue `1` of `d(q^r)_p` on `V_C` gives the eigenvalue `1` on `V_C/ℂp`, since `d(q^r)_p(p) = κ^r p` and `κ^r ≠ 1` (`iterate_euler`); but `1` is not `0`, and `|1| > 1` is false.

FIDELITY. A holomorphic endomorphism of `P^N` of the degree `d` is given by `N + 1` forms `f_i` of the degree `d` in `N + 1` variables without a common zero but `0`; `ι` is the set of the variables, so `N + 1 = card ι`. `Dq hf x` is the linear map `V/ℂx → V/ℂf(x)` of `df_x`, the differential at `[x]`.
`Crit`: the vectors over the critical set, where the differential is not surjective (the definition of Le 2022). `PostCrit`: the vectors over `⋃_{j≥1} F^j(C_F)`. `PCF`: this set is the zero set of homogeneous polynomials that are not all zero on the whole space. Le 2022 asks that the set is algebraic of codimension one, Le 2026 that its closure is a proper algebraic set. The condition `PCF` implies both: an algebraic set is closed; and `C_F` is a hypersurface for `d ≥ 2`, `F` is finite, so the set is a union of hypersurfaces. So the three hypotheses do not say more than the theorems of Le.
A periodic point `[x]` with `F^a[x] = [x]` has a representative `p` with `f^a(p) = p` (`lift_periodic`, proved). For this `p` the differential of `F^a` at `[p]` is the map `Dcyc` of `V/ℂp` that `d(f^a)_p` induces, without a factor. So "eigenvalue along the cycle" is an eigenvalue of `Dcyc`. The quoted theorems are for all periods `a ≥ 1` (`LeAll`), or for the smallest period (Le 2022). An eigenvalue for a multiple `a = s a_0` of the smallest period `a_0` is a power `λ^s` of an eigenvalue `λ` for `a_0`, so `λ = 0` or `|λ| > 1` gives the same for `λ^s`.
`q` is any polynomial map with the properties `EVEN.IsQ` of Proposition 6.1 and components of the degree `κ = (m/2)h + 1`; `m ≥ 2` is even. `CLHREAL.PR cs` are the positive roots, `pr M u` is the form `⟨u, ·⟩`. `cycles` has the three cases of the printed text as three clauses, each with its own hypothesis, and in each clause also the conclusion for statement (1) of Theorem 6.8. That statement has a proof without a cited theorem in the module PeriodicPoints. `induced_pcf`, `postcrit_eq` and `lift_periodic` have no cited hypothesis.

AI reader verdicts:
- `MilnorFibres.QuotedCycles.cycles`: SAME as its part of Remark 6.9, the eigenvalues along the cycles: the three printed cases (off all mirrors; n = 3; all n), each relative to its cited theorem of Le, give 0 or |mu| > 1 and that 1 is no eigenvalue. Off the mirrors |mu| > 1. The printed formula dq^r_p(p) = kappa^r p is not in it; it is in `MilnorFibres.EvenMapRemarks.iterate_euler`.
- `MilnorFibres.QuotedCycles.induced_pcf`: SAME as its part of Remark 6.9, "So it is a post-critically finite map": the post-critical set is a proper closed algebraic cone. No cited theorem is used. The paper prints no definition of the term.
- `MilnorFibres.QuotedCycles.postcrit_eq`: DIFFERENT from the printed text, a supporting result: the paper says only that the singular points are on the mirrors and that q maps each mirror to itself. The theorem says that the post-critical set is equal to the union of the mirrors, which is more than the paper infers, but it states neither printed fact; both are in `MilnorFibres.EvenMapRemarks.projective_map`.
- `MilnorFibres.QuotedCycles.lift_periodic`: DIFFERENT from the printed text, a supporting result: it turns a cycle of the map of the projective space into a fixed vector of q^r, which the remark uses without saying so.
The reader is a separate AI reader. It read the Lean statements and their definitions without the printed text and without the proofs, and its reading was then compared with the printed text. The reader did not compare the three cited hypotheses with the papers of Le. The quotations above were compared with the cited arXiv versions.
-/
set_option autoImplicit false
noncomputable section
open MvPolynomial (eval X C rename)
namespace MilnorFibres.QuotedCycles
open MilnorFibres.EvenMapRemarks (Qf Dq ev_ana Qf_diff Qf_hom euler_of_scale iter_facts projective_map iterate_euler)

/-! ### The quoted theorems of Le -/
section Cited
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- the vectors `x ≠ 0` whose points `[x]` are critical points of the map `[x] ↦ [f(x)]`: its differential `V/ℂx → V/ℂf(x)` at `[x]` is not surjective -/
def Crit {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ i, (f i).IsHomogeneous d) : Set (ι → ℂ) := {x | x ≠ 0 ∧ ¬ Function.Surjective (Dq hf x)}

/-- the vectors over the post-critical set `⋃_{j ≥ 1} F^j(C_F)` of the map `F[x] = [f(x)]` -/
def PostCrit {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ i, (f i).IsHomogeneous d) : Set (ι → ℂ) := ⋃ j : ℕ, (Qf f)^[j + 1] '' Crit hf

/-- `F` is post-critically finite: the post-critical set is a proper algebraic subset of the projective space, the zero set of homogeneous polynomials -/
def PCF {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ i, (f i).IsHomogeneous d) : Prop :=
  ∃ S : Set (MvPolynomial ι ℂ), (∀ P ∈ S, ∃ e, P.IsHomogeneous e) ∧ (∃ x : ι → ℂ, x ≠ 0 ∧ ∃ P ∈ S, eval x P ≠ 0) ∧
    ∀ y : ι → ℂ, y ≠ 0 → (y ∈ PostCrit hf ↔ ∀ P ∈ S, eval y P = 0)

theorem iter_span {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ i, (f i).IsHomogeneous d) {a : ℕ} {p : ι → ℂ} (hp : (Qf f)^[a] p = p) :
    Submodule.span ℂ {p} ≤ (Submodule.span ℂ {p}).comap (fderiv ℂ ((Qf f)^[a]) p).toLinearMap := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
  show fderiv ℂ ((Qf f)^[a]) p p ∈ _
  have := euler_of_scale ((iter_facts hf a).1 p) (iter_facts hf a).2
  rw [this, hp]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- the differential of `F^a` at the point `[p]`, where `f^a(p) = p`: the map of `V/ℂp` that `d(f^a)_p` induces -/
def Dcyc {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ i, (f i).IsHomogeneous d) {a : ℕ} {p : ι → ℂ} (hp : (Qf f)^[a] p = p) :
    Module.End ℂ ((ι → ℂ) ⧸ Submodule.span ℂ {p}) := Submodule.mapQ _ _ (fderiv ℂ ((Qf f)^[a]) p).toLinearMap (iter_span hf hp)

/-- **CITED HYPOTHESIS.** V. T. Le, Periodic cycles of post-critically finite endomorphisms are either super-saddle or repelling, preprint, arXiv:2611.35828v1 (2026), Main Theorem:
"Let `f : P^N → P^N` be a post-critically finite endomorphism of degree `d ≥ 2`. If `f^a(p) = p` for some `a ≥ 1`, then every eigenvalue of `D_p f^a` is zero or has modulus greater than one." -/
def LeAll : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (f : ι → MvPolynomial ι ℂ) (hf : ∀ i, (f i).IsHomogeneous d), 2 ≤ Fintype.card ι → 2 ≤ d → (∀ x, Qf f x = 0 → x = 0) → PCF hf →
  ∀ (a : ℕ) (p : ι → ℂ) (hp : (Qf f)^[a] p = p), 1 ≤ a → p ≠ 0 → ∀ μ : ℂ, (Dcyc hf hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖

/-- **CITED HYPOTHESIS.** V. T. Le, Periodic points of post-critically algebraic holomorphic endomorphisms, Ergodic Theory Dynam. Systems 42 (2022), 2382-2414, Theorem 1 (numbers of arXiv:1906.04097):
"Let `f` be a post-critically algebraic endomorphism of `CP²` of degree `d ≥ 2` and `λ` be an eigenvalue of `f` along a periodic cycle. Then either `λ = 0` or `|λ| > 1`." -/
def LePlane : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (f : ι → MvPolynomial ι ℂ) (hf : ∀ i, (f i).IsHomogeneous d), Fintype.card ι = 3 → 2 ≤ d → (∀ x, Qf f x = 0 → x = 0) → PCF hf →
  ∀ (a : ℕ) (p : ι → ℂ) (hp : (Qf f)^[a] p = p), 1 ≤ a → p ≠ 0 → ∀ μ : ℂ, (Dcyc hf hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖

/-- **CITED HYPOTHESIS.** The same paper of Le (2022), Theorem 2:
"Let `f` be a post-critically algebraic endomorphism of `CP^n` of degree `d ≥ 2` and `λ` be an eigenvalue of `f` along a periodic cycle outside the post-critical set. Then `|λ| > 1`." -/
def LeOutside : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (f : ι → MvPolynomial ι ℂ) (hf : ∀ i, (f i).IsHomogeneous d), 2 ≤ Fintype.card ι → 2 ≤ d → (∀ x, Qf f x = 0 → x = 0) → PCF hf →
  ∀ (a : ℕ) (p : ι → ℂ) (hp : (Qf f)^[a] p = p), 1 ≤ a → p ≠ 0 → (∀ j, (Qf f)^[j] p ∉ PostCrit hf) → ∀ μ : ℂ, (Dcyc hf hp).HasEigenvalue μ → 1 < ‖μ‖

/-- each periodic point of `F` is `[p]` with `f^a(p) = p`: a vector `x ≠ 0` with `f^a(x) ∈ ℂx` has a multiple that `f^a` fixes -/
theorem lift_periodic {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ i, (f i).IsHomogeneous d) (hd : 2 ≤ d) (h0 : ∀ x, Qf f x = 0 → x = 0) {a : ℕ} (ha : 1 ≤ a) {x : ι → ℂ} (hx : x ≠ 0)
    {c : ℂ} (h : (Qf f)^[a] x = c • x) : ∃ t : ℂ, t ≠ 0 ∧ (Qf f)^[a] (t • x) = t • x := by
  have hz : ∀ (r : ℕ) y, (Qf f)^[r] y = 0 → y = 0 := fun r => by
    induction r with
    | zero => exact fun y hy => hy
    | succ r ih => exact fun y hy => ih y (h0 _ (by rwa [Function.iterate_succ_apply'] at hy))
  have hc : c ≠ 0 := fun hc => hx (hz a x (by rw [h, hc, zero_smul]))
  have h1 : 1 < d ^ a := Nat.one_lt_pow (by omega) (by omega)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0 < d ^ a - 1 by omega)
  have ht0 : t ≠ 0 := fun h' => inv_ne_zero hc (by rw [← ht, h', zero_pow (by omega)])
  refine ⟨t, ht0, ?_⟩
  rw [(iter_facts hf a).2, h, smul_smul]
  congr 1
  obtain ⟨e, he⟩ : ∃ e, d ^ a = e + 1 := ⟨d ^ a - 1, by omega⟩
  rw [he, Nat.add_sub_cancel] at ht
  rw [he, pow_succ, ht]; field_simp
end Cited

/-! ### A homogeneous map that is zero only at `0` is onto -/
theorem line_hit_fin {n D : ℕ} (hD : 1 ≤ D) {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : ∀ i, (f i).IsHomogeneous D) (h0 : ∀ x, (∀ i, eval x (f i) = 0) → x = 0) {c : Fin n → ℂ} (hc : c ≠ 0) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ ∃ μ : ℂ, ∀ i, eval x (f i) = μ * c i := by
  by_contra hno
  push Not at hno
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
  let T : Fin n → MvPolynomial (Fin n) ℂ := fun i => C (c k) * f i - C (c i) * f k
  have hT : ∀ i, (T i).IsHomogeneous D := fun i => by
    have h1 := (MvPolynomial.isHomogeneous_C (Fin n) (c k)).mul (hf i)
    have h2 := (MvPolynomial.isHomogeneous_C (Fin n) (c i)).mul (hf k)
    rw [zero_add] at h1 h2
    exact h1.sub h2
  have hz : ∀ x, (∀ i, eval x (T i) = 0) → x = 0 := fun x hx => by
    by_contra hx0
    obtain ⟨i, hi⟩ := hno x hx0 (eval x (f k) / c k)
    refine hi ?_
    have := hx i
    simp only [T, map_sub, map_mul, MvPolynomial.eval_C] at this
    field_simp
    linear_combination this
  have hreg := N3LAST.hsop_reg hD T hT hz
  have hTk : T k = 0 := by simp only [T]; ring
  have h1 := hreg k 1 (by rw [hTk, zero_mul]; exact Submodule.zero_mem _)
  have h2 : ∀ P ∈ FCKOSZ.Jc T k.val, eval (0 : Fin n → ℂ) P = 0 := fun P hP => by
    have hle : FCKOSZ.Jc T k.val ≤ RingHom.ker (eval (0 : Fin n → ℂ)) := by
      unfold FCKOSZ.Jc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      show eval 0 (T j) = 0
      have := Qf_hom hT 0 0
      have h3 := congrFun this j
      rw [zero_smul, zero_pow (by omega), zero_smul] at h3
      exact h3
    exact hle hP
  have := h2 1 h1
  rw [map_one] at this
  exact one_ne_zero this

theorem onto {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} (hD : 1 ≤ D) {f : ι → MvPolynomial ι ℂ} (hf : ∀ i, (f i).IsHomogeneous D) (h0 : ∀ x, Qf f x = 0 → x = 0) (c : ι → ℂ) : ∃ x, Qf f x = c := by
  by_cases hc : c = 0
  · refine ⟨0, ?_⟩
    have := Qf_hom hf 0 0
    rw [zero_smul, zero_pow (by omega), zero_smul] at this
    rw [this, hc]
  let e := Fintype.equivFin ι
  have ev : ∀ (y : Fin (Fintype.card ι) → ℂ) i, eval y (rename e (f i)) = eval (y ∘ e) (f i) := fun y i => MvPolynomial.eval_rename _ _ _
  obtain ⟨y, hy, μ, h⟩ := line_hit_fin hD (f := fun j => rename e (f (e.symm j))) (fun j => (hf _).rename_isHomogeneous) (fun y hy => by
    have : y ∘ e = 0 := h0 _ (funext fun i => by
      have := hy (e i)
      rw [ev, e.symm_apply_apply] at this; exact this)
    funext j
    have := congrFun this (e.symm j)
    simpa using this) (c := c ∘ e.symm) (fun h => hc (funext fun i => by simpa using congrFun h (e i)))
  have h1 : Qf f (y ∘ e) = μ • c := funext fun i => by
    have := h (e i)
    rw [ev, e.symm_apply_apply, Function.comp_apply, e.symm_apply_apply] at this
    exact this
  have hμ : μ ≠ 0 := fun hμ => hy (by
    have := h0 _ (by rw [h1, hμ, zero_smul])
    funext j
    simpa using congrFun this (e.symm j))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq μ⁻¹ (show 0 < D by omega)
  exact ⟨t • (y ∘ e), by rw [Qf_hom hf, h1, smul_smul, ht, inv_mul_cancel₀ hμ, one_smul]⟩

/-! ### The map `q` -/
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MilnorFibres.EvenMap
attribute [local instance] FLATFORM.fin_refl
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `q` maps each mirror onto itself -/
theorem mirror_onto (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) {y : B → ℂ} (hy : pr M u y = 0) : ∃ x, pr M u x = 0 ∧ Qf q x = y := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, pr M u (Pi.single k 1) ≠ 0 := by
    by_contra h
    push Not at h
    exact pr_ne cs hu (ContinuousLinearMap.ext fun z => by rw [pr_exp]; simp [h])
  have hmir := (projective_map hM hm he hq hQ).2.2.2.1 u hu
  set l := NFEXP.lf (pr M u) with hl
  set b := pr M u (Pi.single k 1) with hb
  -- the projection to the mirror along the `k`-th basis vector
  let π : B → MvPolynomial B ℂ := fun i => if i = k then X k - C b⁻¹ * l else X i
  have hπ1 : ∀ i, (π i).IsHomogeneous 1 := fun i => by
    by_cases h : i = k
    · simp only [π, if_pos h]
      have h2 := (MvPolynomial.isHomogeneous_C B b⁻¹).mul (lf_hom (pr M u))
      rw [zero_add] at h2
      exact (MvPolynomial.isHomogeneous_X _ _).sub h2
    · simp only [π, if_neg h]; exact MvPolynomial.isHomogeneous_X _ _
  have hπ : ∀ z, (fun i => eval z (π i)) = z - (b⁻¹ * pr M u z) • (Pi.single k 1 : B → ℂ) := fun z => by
    funext i
    by_cases h : i = k
    · subst h; simp [π, hl, NFEXP.eval_lf]
    · simp [π, h]
  have hπm : ∀ z, pr M u (fun i => eval z (π i)) = 0 := fun z => by
    rw [hπ, map_sub, map_smul, ← hb, smul_eq_mul]; field_simp; ring
  -- the map `q ∘ π + l^κ e_k`
  let f : B → MvPolynomial B ℂ := fun i => MvPolynomial.bind₁ π (q i) + C ((Pi.single k 1 : B → ℂ) i) * l ^ (m / 2 * χ.order + 1)
  have hfe : ∀ z, Qf f z = Qf q (fun i => eval z (π i)) + (pr M u z ^ (m / 2 * χ.order + 1)) • (Pi.single k 1 : B → ℂ) := fun z => by
    funext i
    show eval z (MvPolynomial.bind₁ π (q i) + _) = _
    rw [map_add, map_mul, map_pow, MvPolynomial.eval_C, hl, NFEXP.eval_lf, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, MvPolynomial.aeval_bind₁]
    rfl
  have hf : ∀ i, (f i).IsHomogeneous (m / 2 * χ.order + 1) := fun i => by
    refine MvPolynomial.IsHomogeneous.add ?_ ?_
    · have := (hq i).aeval π hπ1
      rwa [one_mul] at this
    · have h2 := (MvPolynomial.isHomogeneous_C B ((Pi.single k 1 : B → ℂ) i)).mul ((lf_hom (pr M u)).pow (m / 2 * χ.order + 1))
      rwa [zero_add, one_mul] at h2
  have hval : ∀ z, pr M u (Qf f z) = pr M u z ^ (m / 2 * χ.order + 1) * b := fun z => by
    rw [hfe, map_add, hmir _ (hπm z), zero_add, map_smul, smul_eq_mul]
  have hker : ∀ z, pr M u (Qf f z) = 0 → pr M u z = 0 ∧ Qf f z = Qf q z := fun z hz => by
    rw [hval] at hz
    have h1 : pr M u z = 0 := by
      rcases mul_eq_zero.1 hz with h | h
      · exact (pow_eq_zero_iff (by omega)).1 h
      · exact absurd h hk
    refine ⟨h1, ?_⟩
    rw [hfe, h1, zero_pow (by omega), zero_smul, add_zero, hπ, h1, mul_zero, zero_smul, sub_zero]
  obtain ⟨x, hx⟩ := onto (by omega) hf (fun z hz => by
    obtain ⟨-, h2⟩ := hker z (by rw [hz, map_zero])
    rw [h2] at hz
    exact zero_only hM hm he hq hQ fun i => congrFun hz i) y
  obtain ⟨h1, h2⟩ := hker x (by rw [hx, hy])
  exact ⟨x, h1, by rw [← h2, hx]⟩

/-- at a point of a mirror the image of `dq` is in the mirror -/
theorem image_mirror (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs) {x : B → ℂ} (hx : pr M u x = 0) (v : B → ℂ) : pr M u (fderiv ℂ (Qf q) x v) = 0 := by
  obtain ⟨r, hr⟩ := dvd_all_roots hM hm he hQ ((CLHREAL.mem_PR cs).1 hu).1
  have h1 : (fun z => pr M u (Qf q z)) = fun z => pr M u z ^ (m + 1) * eval z r := by
    funext z
    have h2 := congrArg (eval z) hr
    rw [map_sum, map_mul, map_pow, NFEXP.eval_lf] at h2
    rw [pr_exp, ← h2]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, MvPolynomial.eval_C]
  have h2 : HasFDerivAt (fun z => pr M u (Qf q z)) ((pr M u).comp (fderiv ℂ (Qf q) x)) x := (pr M u).hasFDerivAt.comp x (Qf_diff q x).hasFDerivAt
  have h3 : HasFDerivAt (fun z => pr M u z ^ (m + 1)) (((m + 1 : ℕ) * pr M u x ^ m) • pr M u) x := by
    simpa using ((pr M u).hasFDerivAt (x := x)).pow (m + 1)
  have h4 : DifferentiableAt ℂ (fun z => eval z r) x := (ev_ana (fun _ : B => r) x (Classical.choice (by
    by_contra h
    rw [not_nonempty_iff] at h
    exact pr_ne cs hu (ContinuousLinearMap.ext fun z => by rw [Subsingleton.elim z 0, map_zero, map_zero])))).differentiableAt
  have h5 := h3.mul h4.hasFDerivAt
  rw [h1] at h2
  have h6 := congrArg (fun T : (B → ℂ) →L[ℂ] ℂ => T v) (h2.unique h5)
  simpa [hx, zero_pow (show m ≠ 0 by omega)] using h6

/-- the critical points of the induced map are the points of the mirrors -/
theorem crit_eq (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    Crit hq = {x | x ≠ 0 ∧ ∃ u ∈ CLHREAL.PR cs, pr M u x = 0} := by
  ext x
  show (x ≠ 0 ∧ ¬ Function.Surjective (Dq hq x)) ↔ (x ≠ 0 ∧ ∃ u ∈ CLHREAL.PR cs, pr M u x = 0)
  refine and_congr_right fun hx0 => ⟨fun h => ?_, ?_⟩
  · obtain ⟨u, hu, h1⟩ := (projective_map hM hm he hq hQ).2.2.2.2 x fun hb => h hb.surjective
    exact ⟨u, hu, h1 0⟩
  · rintro ⟨u, hu, hx⟩ hs
    refine pr_ne cs hu (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨v, hv⟩ := hs (Submodule.Quotient.mk w)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h1 : fderiv ℂ (Qf q) x v - w ∈ Submodule.span ℂ {Qf q x} := (Submodule.Quotient.eq _).1 hv
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
    have h2 := congrArg (pr M u) hc
    rw [map_smul, map_sub, (projective_map hM hm he hq hQ).2.2.2.1 u hu x hx, image_mirror hM hm he hQ hu hx, smul_zero, zero_sub] at h2
    exact neg_eq_zero.1 h2.symm

/-- the post-critical set of the induced map is the union of the mirrors -/
theorem postcrit_eq (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    PostCrit hq = {x | x ≠ 0 ∧ ∃ u ∈ CLHREAL.PR cs, pr M u x = 0} := by
  have h0 : ∀ x, Qf q x = 0 → x = 0 := fun x hx => zero_only hM hm he hq hQ fun i => congrFun hx i
  have hmir := (projective_map hM hm he hq hQ).2.2.2.1
  rw [PostCrit, crit_eq hM hm he hq hQ]
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨j, x, ⟨hx, u, hu, h⟩, rfl⟩
    have key : ∀ r : ℕ, (Qf q)^[r] x ≠ 0 ∧ pr M u ((Qf q)^[r] x) = 0 := fun r => by
      induction r with
      | zero => exact ⟨hx, h⟩
      | succ r ih => rw [Function.iterate_succ_apply']; exact ⟨fun h' => ih.1 (h0 _ h'), hmir u hu _ ih.2⟩
    exact ⟨(key _).1, u, hu, (key _).2⟩
  · rintro ⟨hy, u, hu, h⟩
    obtain ⟨x, h1, h2⟩ := mirror_onto hM hm he hq hQ hu h
    exact ⟨0, x, ⟨fun hx => hy (by rw [← h2, hx]; have := Qf_hom hq 0 0; rwa [zero_smul, zero_pow (by omega), zero_smul] at this), u, hu, h1⟩, h2⟩

/-- **Remark 6.9: the map that `q` induces is post-critically finite.** -/
theorem induced_pcf (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) : PCF hq := by
  have hne : (∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun u hu => lf_ne0 cs hu
  obtain ⟨x, hx⟩ : ∃ x : B → ℂ, eval x (∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (MvPolynomial.funext fun x => by rw [h x, map_zero])
  have hev : ∀ y : B → ℂ, eval y (∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u)) = 0 ↔ ∃ u ∈ CLHREAL.PR cs, pr M u y = 0 := fun y => by
    rw [map_prod, Finset.prod_eq_zero_iff]; simp only [NFEXP.eval_lf]
  refine ⟨{∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u)}, ?_, ⟨x, fun hx0 => ?_, _, rfl, hx⟩, fun y hy => ?_⟩
  · rintro P rfl
    exact ⟨_, MvPolynomial.IsHomogeneous.prod _ _ (fun _ => 1) fun u _ => lf_hom _⟩
  · have hc := card_PR hM χ
    have ho := SGINST.two_le_order cs χ hM
    have hB : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
    have : 0 < (CLHREAL.PR cs).card := by have := Nat.mul_pos hB (show 0 < χ.order by omega); omega
    obtain ⟨u, hu⟩ := Finset.card_pos.1 this
    exact hx ((hev x).2 ⟨u, hu, by rw [hx0, map_zero]⟩)
  · rw [postcrit_eq hM hm he hq hQ]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_setOf_eq, hev]
    exact and_iff_right hy

/-- **Remark 6.9, the sentence on the eigenvalues, relative to the quoted theorems of Le.** For a fixed point `p ≠ 0` of `q^r`: each eigenvalue of the differential of the induced map along the cycle of `[p]` is `0` or has an absolute value `> 1`
(1) if `[p]` is on no mirror (then it is `> 1`), by Theorem 2 of Le 2022; (2) if `n = 3`, by Theorem 1 of Le 2022; (3) always, by the Main Theorem of Le 2026. In each case `1` is not an eigenvalue of `d(q^r)_p`. -/
theorem cycles (hM : F16.IsIrreducible M) (hm : 2 ≤ m) (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i))
    {r : ℕ} (hr : 1 ≤ r) {p : B → ℂ} (hp0 : p ≠ 0) (hp : (Qf q)^[r] p = p) :
    (LeOutside → (∀ u ∈ CLHREAL.PR cs, pr M u p ≠ 0) → (∀ μ : ℂ, (Dcyc hq hp).HasEigenvalue μ → 1 < ‖μ‖) ∧ ∀ v, fderiv ℂ ((Qf q)^[r]) p v = v → v = 0) ∧
    (LePlane → Fintype.card B = 3 → (∀ μ : ℂ, (Dcyc hq hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖) ∧ ∀ v, fderiv ℂ ((Qf q)^[r]) p v = v → v = 0) ∧
    (LeAll → (∀ μ : ℂ, (Dcyc hq hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖) ∧ ∀ v, fderiv ℂ ((Qf q)^[r]) p v = v → v = 0) := by
  have hm1 : 1 ≤ m := by omega
  have h0 : ∀ x, Qf q x = 0 → x = 0 := fun x hx => zero_only hM hm1 he hq hQ fun i => congrFun hx i
  have hmir := (projective_map hM hm1 he hq hQ).2.2.2.1
  have hpcf := induced_pcf hM hm1 he hq hQ
  have hd : 2 ≤ m / 2 * χ.order + 1 := by
    have ho := SGINST.two_le_order cs χ hM
    have := Nat.mul_pos (show 0 < m / 2 by omega) (show 0 < χ.order by omega); omega
  -- `1` is no eigenvalue on `V`, if it is none on `V/ℂp`
  have fin : (∀ μ : ℂ, (Dcyc hq hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖) → ∀ v, fderiv ℂ ((Qf q)^[r]) p v = v → v = 0 := fun h => by
    obtain ⟨-, hle, h1⟩ := iterate_euler hM hm hq hr hp
    refine h1 hp0 fun v hv => ?_
    by_contra hv0
    have h2 : (Dcyc hq hp).HasEigenvalue 1 := Module.End.hasEigenvalue_of_hasEigenvector (x := v) ⟨Module.End.mem_eigenspace_iff.2 (by rw [one_smul]; exact hv), hv0⟩
    rcases h 1 h2 with h3 | h3
    · exact one_ne_zero h3
    · rw [norm_one] at h3; exact lt_irrefl _ h3
  -- in rank one the projective space is a point
  have rank1 : ¬ 2 ≤ Fintype.card B → ∀ μ : ℂ, ¬ (Dcyc hq hp).HasEigenvalue μ := fun hB μ hμ => by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine hv.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by by_contra h; push Not at h; exact hp0 (funext h)
    have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    refine Submodule.mem_span_singleton.2 ⟨w k / p k, funext fun i => ?_⟩
    rw [Subsingleton.elim i k, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hk]
  refine ⟨fun H hreg => ?_, fun H h3 => ?_, fun H => ?_⟩
  · have h1 : ∀ μ : ℂ, (Dcyc hq hp).HasEigenvalue μ → 1 < ‖μ‖ := fun μ hμ => by
      by_cases hB : 2 ≤ Fintype.card B
      · refine H B _ q hq hB hd h0 hpcf r p hp hr hp0 (fun j hj => ?_) μ hμ
        rw [postcrit_eq hM hm1 he hq hQ] at hj
        obtain ⟨-, u, hu, h2⟩ := hj
        have h3 : ∀ s : ℕ, pr M u ((Qf q)^[s] ((Qf q)^[j] p)) = 0 := fun s => by
          induction s with
          | zero => exact h2
          | succ s ih => rw [Function.iterate_succ_apply']; exact hmir u hu _ ih
        obtain ⟨s, hs⟩ : ∃ s, s + j = r * j := ⟨r * j - j, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))⟩
        have h4 := h3 s
        rw [← Function.iterate_add_apply, hs, Function.iterate_mul, Function.iterate_fixed hp] at h4
        exact hreg u hu h4
      · exact absurd hμ (rank1 hB μ)
    exact ⟨h1, fin fun μ hμ => Or.inr (h1 μ hμ)⟩
  · have h1 := H B _ q hq h3 hd h0 hpcf r p hp hr hp0
    exact ⟨h1, fin h1⟩
  · have h1 : ∀ μ : ℂ, (Dcyc hq hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖ := fun μ hμ => by
      by_cases hB : 2 ≤ Fintype.card B
      · exact H B _ q hq hB hd h0 hpcf r p hp hr hp0 μ hμ
      · exact absurd hμ (rank1 hB μ)
    exact ⟨h1, fin h1⟩
end MilnorFibres.QuotedCycles
end
