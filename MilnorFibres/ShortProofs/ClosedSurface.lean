/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.GenusOfSurface

/-!
# Examples 1.3 and 10.4: the completed Milnor fibre is a closed oriented surface

PRINTED TEXT (Example 1.3). "Let $W=\mathfrak S_3$ and $m=2$. Then $n=2$, $h=3$ and $D=8$. [...] A good form is here a $W$-invariant product of $8$ pairwise nonproportional linear forms in two variables, and its Milnor fibre is a surface of genus $21$ with $8$ punctures."
PRINTED TEXT (Example 10.4). "[...] whose shape space $\M(P)$ is the surface of genus $21$ with $8$ punctures, up to homeomorphism."

HAND PROOF. Let `F` be a form of degree `D ≥ 1` on `ℂ³` whose partial derivatives have only the common zero `0`, and let `S` be its curve in the projective plane. Take `[x] ∈ S`. By Euler's relation `dF_x(x) = 0`, and `dF_x ≠ 0`. So there is a basis `x, k, v` of `ℂ³` with `dF_x(k) = 0` and `dF_x(v) = 1`. The map
`(a, c) ↦ (a, F(x + a k + c v))` has the derivative `1` at `0`. By the inverse function theorem the points `x + a k + c v` of the cone near `x` are `s(a) = x + a k + c(a) v` with `c` holomorphic. The coordinates for the basis are linear forms `L₂, L₁, L₃`; on `[s(a)]` the function `L₁/L₂` has the value `a`. So `a ↦ [s(a)]` is an open embedding
into `S`, and its inverse is a chart `L₁/L₂` near `[x]`. A change of two such charts is `a ↦ L₁'(s(a))/L₂'(s(a))`, a quotient of holomorphic functions. It has a holomorphic inverse, so its complex derivative `c` is not zero, and its real determinant is `|c|² > 0`: the charts give an orientation. The projective plane is compact and Hausdorff: for
two points `[x] ≠ [y]` take linear forms `f, g` with `f(x) = 1`, `f(y) = 0`, `g(x) = 0`, `g(y) = 1`; the sets `|g| < |f|` and `|f| < |g|` separate the points. `S` is closed, so it is compact and Hausdorff, and finitely many charts give a countable basis. For the good form `Q` of level 2 of `𝔖₃` the closure of `{Q = 1}` is the smooth
connected curve `Q(x_0, x_1) = x_2^8`, with 8 points on the line at infinity.

FIDELITY. `IsClosedRiemannSurface S A`: `S` is compact, Hausdorff, connected, with a countable basis; with the atlas `A` of charts to `ℂ` it is a complex manifold (Mathlib's `IsManifold` for the class of analytic maps), and each change of charts has a positive real determinant at each point where it is defined. As `ℂ = ℝ²`, this is a closed oriented
surface. `smooth_curve` is this statement for each smooth connected plane curve and has no cited hypothesis. `closed_surface` is the statement of the two examples: for each good form `Q` of level 2 of `𝔖₃`, the closure `S` of `{Q = 1}` is a closed oriented surface of genus 21, and `{Q = 1}` is `S` without 8 points.
The genus is read as `H_1(S; ℤ)` free of rank 42. ONLY the genus uses the cited hypothesis `DegreeGenus` (the degree-genus formula; see `GenusOfSurface`); the manifold part does not, by `smooth_curve`. That `M(P)` is homeomorphic to `{Q = 1}` is the theorem of `ShapeSurface`, not restated here.

Reader verdicts:
- `MilnorFibres.ClosedSurface.closed_surface`: WEAKER, the printed statement 1.3: Missing: a proof of the genus (the hypothesis DegreeGenus: H_1 of a smooth plane curve of degree d has the rank (d-1)(d-2)), the 24 vertices and 72 edges, the Euler characteristic, the 49 circles, and the quotient by mu_8 with its graph.
- `MilnorFibres.ClosedSurface.closed_surface`: WEAKER, the printed statement 10.4: Only "genus 21 with 8 punctures", and that under the hypothesis DegreeGenus. Missing: all statements on polytopes, the annulus, the subgroups H.
- `MilnorFibres.ClosedSurface.smooth_curve`: WEAKER, the printed statement 1.3: Only the complex structure of a smooth plane curve, with connectedness as a premise. Missing: genus, punctures, the Milnor fibre.
- `MilnorFibres.ClosedSurface.smooth_curve`: WEAKER, the printed statement 10.4: As for 1.3: a support fact. Missing: genus, punctures, polytopes.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.ClosedSurface
open MvPolynomial (eval pderiv X C rename)
open RankTwoForm (V2 curve zeros)
open PuncturedSurface (nd)
open GenusOfSurface
open Projectivization Topology Filter
open scoped ContinuousMap LinearAlgebra.Projectivization Manifold ContDiff

abbrev C3 : Type := Fin 3 → ℂ

/-! ### 1. a holomorphic parameter near a point of the cone over the curve -/
theorem eval_cd (F : MvPolynomial (Fin 3) ℂ) : ContDiff ℂ ω fun y : C3 => eval y F :=
  contDiff_omega_iff_analyticOnNhd.2 (AnalyticOnNhd.eval_mvPolynomial F)

/-- a basis `x, k, v` of `ℂ³` with `dF_x(k) = 0`, `dF_x(v) = 1`, as three coordinate functions -/
theorem basis_ex {φ : C3 →L[ℂ] ℂ} {x : C3} (hx : x ≠ 0) (h0 : φ x = 0) (hφ : φ ≠ 0) :
    ∃ (k v : C3) (L₂ L₁ L₃ : C3 →L[ℂ] ℂ), φ k = 0 ∧ φ v = 1 ∧ (∀ y, y = L₂ y • x + L₁ y • k + L₃ y • v) ∧
      ∀ a b c : ℂ, L₂ (a • x + b • k + c • v) = a ∧ L₁ (a • x + b • k + c • v) = b ∧ L₃ (a • x + b • k + c • v) = c := by
  obtain ⟨v, hv⟩ : ∃ v, φ v = 1 := by
    obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by by_contra h; push Not at h; exact hφ (ContinuousLinearMap.ext h)
    exact ⟨(φ u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
  obtain ⟨k, hk, hli⟩ : ∃ k, φ k = 0 ∧ ∀ a b : ℂ, a • x + b • k = 0 → a = 0 ∧ b = 0 := by
    have h1 : Submodule.span ℂ {x, v} ≠ ⊤ := fun h => by
      have h2 := finrank_span_le_card (R := ℂ) ({x, v} : Set C3)
      rw [h, finrank_top, Module.finrank_fin_fun] at h2
      have h3 : ({x, v} : Set C3).toFinset.card ≤ 2 := by rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two
      omega
    obtain ⟨u, hu⟩ : ∃ u, u ∉ Submodule.span ℂ {x, v} := by by_contra h; push Not at h; exact h1 (Submodule.eq_top_iff'.2 h)
    refine ⟨u - φ u • v, by rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self], fun a b h => ?_⟩
    have hb : b = 0 := by
      by_contra hb
      refine hu (Submodule.mem_span_pair.2 ⟨-(b⁻¹ * a), φ u, ?_⟩)
      have : b⁻¹ • (a • x + b • (u - φ u • v)) = 0 := by rw [h, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul] at this
      rw [neg_smul]
      rw [eq_comm, ← sub_eq_zero, ← this]; abel
    rw [hb, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.1 h).resolve_right hx, hb⟩
  let T : (ℂ × ℂ × ℂ) →ₗ[ℂ] C3 := (LinearMap.toSpanSingleton ℂ C3 x).coprod ((LinearMap.toSpanSingleton ℂ C3 k).coprod (LinearMap.toSpanSingleton ℂ C3 v))
  have hT : ∀ a b c, T (a, b, c) = a • x + b • k + c • v := fun a b c => by simp [T, add_assoc]
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b, c⟩ h
    rw [hT] at h
    have hc : c = 0 := by
      have := congrArg φ h
      rwa [map_add, map_add, map_smul, map_smul, map_smul, h0, hk, hv, smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, mul_one, map_zero] at this
    rw [hc, zero_smul, add_zero] at h
    obtain ⟨ha, hb⟩ := hli a b h
    rw [ha, hb, hc]; rfl
  have hfr : Module.finrank ℂ (ℂ × ℂ × ℂ) = Module.finrank ℂ C3 := by simp
  let e : (ℂ × ℂ × ℂ) ≃ₗ[ℂ] C3 := LinearEquiv.ofInjectiveOfFinrankEq T hinj hfr
  have he : ∀ a b c, e (a, b, c) = a • x + b • k + c • v := hT
  let S : C3 →ₗ[ℂ] ℂ × ℂ × ℂ := e.symm.toLinearMap
  have hS : ∀ a b c, S (a • x + b • k + c • v) = (a, b, c) := fun a b c => by rw [← he]; exact e.symm_apply_apply _
  refine ⟨k, v, (LinearMap.fst ℂ ℂ (ℂ × ℂ) ∘ₗ S).toContinuousLinearMap, (LinearMap.fst ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ (ℂ × ℂ) ∘ₗ S).toContinuousLinearMap,
    (LinearMap.snd ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ (ℂ × ℂ) ∘ₗ S).toContinuousLinearMap, hk, hv, fun y => ?_, fun a b c => ⟨?_, ?_, ?_⟩⟩
  · have : y = e (S y) := (e.apply_symm_apply y).symm
    conv_lhs => rw [this]
    exact he _ _ _
  · exact congrArg (fun p : ℂ × ℂ × ℂ => p.1) (hS a b c)
  · exact congrArg (fun p : ℂ × ℂ × ℂ => p.2.1) (hS a b c)
  · exact congrArg (fun p : ℂ × ℂ × ℂ => p.2.2) (hS a b c)

variable {F : MvPolynomial (Fin 3) ℂ} {D : ℕ}

/-- near each point `x ≠ 0` of the cone the normed points of the cone have one holomorphic parameter, which is a linear coordinate -/
theorem param (hF : F.IsHomogeneous D) (hD : 1 ≤ D) (hcr : ∀ x : C3, (∀ i, eval x (pderiv i F) = 0) → x = 0) {x : C3} (hx : x ≠ 0) (hx0 : eval x F = 0) :
    ∃ (L₁ L₂ : C3 →L[ℂ] ℂ) (s : ℂ → C3) (U : Set ℂ), IsOpen U ∧ (0 : ℂ) ∈ U ∧ s 0 = x ∧ ContDiffOn ℂ ω s U ∧ (∀ u ∈ U, L₂ (s u) = 1 ∧ L₁ (s u) = u ∧ eval (s u) F = 0) ∧
      ∀ V ⊆ U, IsOpen V → ∃ O : Set C3, IsOpen O ∧ (∀ y ∈ O, L₂ y = 1 → eval y F = 0 → ∃ u ∈ V, y = s u) ∧ ∀ u ∈ V, s u ∈ O := by
  let φ : C3 →L[ℂ] ℂ := fderiv ℂ (fun y : C3 => eval y F) x
  have hd : HasFDerivAt (fun y : C3 => eval y F) φ x := ((eval_cd F).differentiable (by simp) x).hasFDerivAt
  have hφ : φ ≠ 0 := fun h => hx (hcr x fun i => by
    have h1 : φ (Pi.single i 1) = 0 := by rw [h]; rfl
    have h2 := MILROT.fd_grad F x (Pi.single i 1)
    rw [show fderiv ℂ (fun z : C3 => eval z F) x (Pi.single i 1) = 0 from h1, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul] at h2
    exact h2.symm)
  have h0 : φ x = 0 := by
    have h1 : HasDerivAt (fun t : ℂ => eval (t • x) F) (φ x) 1 := by
      have h2 : HasDerivAt (fun t : ℂ => t • x) ((1 : ℂ) • x) 1 := (hasDerivAt_id (1 : ℂ)).smul_const x
      rw [one_smul] at h2
      exact HasFDerivAt.comp_hasDerivAt (1 : ℂ) (by rw [one_smul]; exact hd) h2
    have h3 : (fun t : ℂ => eval (t • x) F) = fun _ => 0 := funext fun t => by rw [MILROT.ev_smul hF, hx0, mul_zero]
    rw [h3] at h1
    exact h1.unique (hasDerivAt_const _ _)
  obtain ⟨k, v, L₂, L₁, L₃, hk, hv, hy, hL⟩ := basis_ex hx h0 hφ
  let A : ℂ × ℂ → C3 := fun p => (1 : ℂ) • x + p.1 • k + p.2 • v
  have hA0 : A (0, 0) = x := by simp [A]
  have hAc : ContDiff ℂ ω A := (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  let G : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, eval (A p) F)
  have hGc : ContDiff ℂ ω G := contDiff_fst.prodMk ((eval_cd F).comp hAc)
  let A' : ℂ × ℂ →L[ℂ] C3 := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight k + (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  have hAd : HasFDerivAt A A' (0, 0) := by
    have := ((hasFDerivAt_const ((1 : ℂ) • x) ((0 : ℂ), (0 : ℂ))).add ((hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).smul_const k)).add ((hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).smul_const v)
    convert this using 1
    simp [A']
  have hGd : HasFDerivAt G ((ContinuousLinearEquiv.refl ℂ (ℂ × ℂ) : (ℂ × ℂ) ≃L[ℂ] ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ) (0, 0) := by
    have h1 : HasFDerivAt (fun p => eval (A p) F) (φ.comp A') (0, 0) :=
      HasFDerivAt.comp (g := fun y : C3 => eval y F) (0, 0) (by rw [hA0]; exact hd) hAd
    have h2 := (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (p := ((0 : ℂ), (0 : ℂ)))).prodMk h1
    convert h2 using 1
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    show p.2 = φ (p.1 • k + p.2 • v)
    rw [map_add, map_smul, map_smul, hk, hv]; simp
  let H := hGc.contDiffAt.toOpenPartialHomeomorph G hGd (by simp)
  have hHc : ∀ p, H p = G p := fun p => rfl
  have hG0 : G (0, 0) = (0, 0) := Prod.ext rfl (by show eval (A (0, 0)) F = 0; rw [hA0, hx0])
  have ht0 : ((0 : ℂ), (0 : ℂ)) ∈ H.target := by
    have := hGc.contDiffAt.image_mem_toOpenPartialHomeomorph_target hGd (by simp)
    rwa [hG0] at this
  have hs0 : H.symm (0, 0) = (0, 0) := by
    have h1 : ((0 : ℂ), (0 : ℂ)) ∈ H.source := hGc.contDiffAt.mem_toOpenPartialHomeomorph_source hGd (by simp)
    have := H.left_inv h1
    rwa [hHc, hG0] at this
  have hsc : ContDiffAt ℂ ω H.symm (0, 0) := by
    refine H.contDiffAt_symm ht0 (f₀' := ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)) ?_ ?_
    · rw [hs0]; exact hGd
    · rw [hs0]; exact hGc.contDiffAt
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 (hsc.eventually (by simp))
  let ι : ℂ → ℂ × ℂ := fun u => (u, 0)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  let U : Set ℂ := ι ⁻¹' (H.target ∩ N)
  let s : ℂ → C3 := fun u => A (u, (H.symm (u, 0)).2)
  have hU : ∀ u ∈ U, H.symm (u, 0) ∈ H.source ∧ (H.symm (u, 0)).1 = u ∧ eval (A (H.symm (u, 0))) F = 0 := fun u hu => by
    have h1 := H.right_inv hu.1
    rw [hHc] at h1
    exact ⟨H.map_target hu.1, congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hsA : ∀ u ∈ U, s u = A (H.symm (u, 0)) := fun u hu => by
    show A (u, _) = _
    congr 1
    exact Prod.ext (hU u hu).2.1.symm rfl
  refine ⟨L₁, L₂, s, U, (H.open_target.inter hNo).preimage hι, ⟨ht0, hN0⟩, ?_, ?_, fun u hu => ⟨(hL _ _ _).1, (hL _ _ _).2.1, ?_⟩, fun V hV hVo => ?_⟩
  · show A (0, (H.symm (0, 0)).2) = x
    rw [hs0]; exact hA0
  · refine hAc.comp_contDiffOn (contDiffOn_id.prodMk ?_)
    intro u hu
    refine (contDiffAt_snd.comp u ((hN (u, 0) hu.2).comp u ?_)).contDiffWithinAt
    exact (contDiff_id.prodMk contDiff_const).contDiffAt
  · rw [hsA u hu]; exact (hU u hu).2.2
  · refine ⟨{y | (L₁ y, L₃ y) ∈ H.source ∧ L₁ y ∈ V}, (H.open_source.preimage (L₁.continuous.prodMk L₃.continuous)).inter (hVo.preimage L₁.continuous), fun y hyO h1 h2 => ⟨L₁ y, hyO.2, ?_⟩, fun u hu => ?_⟩
    · have e : y = A (L₁ y, L₃ y) := by conv_lhs => rw [hy y, h1]
      have e2 : H (L₁ y, L₃ y) = (L₁ y, 0) := by rw [hHc]; exact Prod.ext rfl (by show eval (A _) F = 0; rw [← e, h2])
      have e3 : H.symm (L₁ y, 0) = (L₁ y, L₃ y) := by rw [← e2, H.left_inv hyO.1]
      show y = A (L₁ y, (H.symm (L₁ y, 0)).2)
      rw [e3]; exact e
    · have h3 : (L₁ (s u), L₃ (s u)) = H.symm (u, 0) := Prod.ext ((hL _ _ _).2.1.trans (hU u (hV hu)).2.1.symm) (hL _ _ _).2.2
      exact ⟨by rw [h3]; exact (hU u (hV hu)).1, by rw [(hL _ _ _).2.1]; exact hu⟩

/-! ### 2. the charts -/
/-- a chart of the curve that is a quotient of two linear forms and whose inverse has a holomorphic lift to `ℂ³` -/
def Nice (F : MvPolynomial (Fin 3) ℂ) (e : OpenPartialHomeomorph (planeCurve F) ℂ) : Prop :=
  (∃ L₁ L₂ : C3 →L[ℂ] ℂ, ∀ c ∈ e.source, L₂ c.1.rep ≠ 0 ∧ e c = L₁ c.1.rep / L₂ c.1.rep) ∧
    ∃ s : ℂ → C3, ContDiffOn ℂ ω s e.target ∧ ∀ u ∈ e.target, ∃ h : s u ≠ 0, (e.symm u).1 = mk ℂ (s u) h

theorem rep_smul (y : C3) (hy : y ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧ (mk ℂ y hy).rep = a • y := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep ℂ y hy
  exact ⟨a, a.ne_zero, ha.symm⟩

theorem ratio_mk (L₁ L₂ : C3 →L[ℂ] ℂ) (y : C3) (hy : y ≠ 0) : (L₂ (mk ℂ y hy).rep ≠ 0 ↔ L₂ y ≠ 0) ∧ L₁ (mk ℂ y hy).rep / L₂ (mk ℂ y hy).rep = L₁ y / L₂ y := by
  obtain ⟨a, ha, h⟩ := rep_smul y hy
  rw [h, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact ⟨by simp [ha], mul_div_mul_left _ _ ha⟩

theorem chart_ex (hF : F.IsHomogeneous D) (hD : 1 ≤ D) (hcr : ∀ x : C3, (∀ i, eval x (pderiv i F) = 0) → x = 0) (p : planeCurve F) :
    ∃ e : OpenPartialHomeomorph (planeCurve F) ℂ, p ∈ e.source ∧ Nice F e := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨L₁, L₂, s, U, hUo, hU0, hs0, hsc, hsU, hop⟩ := param hF hD hcr (rep_nonzero p) hp
  have hne : ∀ u ∈ U, s u ≠ 0 := fun u hu h => by have := (hsU u hu).1; rw [h, map_zero] at this; exact zero_ne_one this
  let j : U → planeCurve F := fun u => ⟨mk ℂ (s u) (hne u u.2), (mem_curve hF _ _).2 (hsU u u.2).2.2⟩
  have hjc : Continuous j := (continuous_mk (continuousOn_iff_continuous_restrict.1 hsc.continuousOn) fun u => hne u u.2).subtype_mk _
  have hjL : ∀ u : U, L₂ (j u).1.rep ≠ 0 ∧ L₁ (j u).1.rep / L₂ (j u).1.rep = u := fun u => by
    obtain ⟨h1, h2⟩ := ratio_mk L₁ L₂ (s u) (hne u u.2)
    exact ⟨h1.2 (by rw [(hsU u u.2).1]; exact one_ne_zero), h2.trans (by rw [(hsU u u.2).1, (hsU u u.2).2.1, div_one])⟩
  have hji : Function.Injective j := fun u u' h => Subtype.ext (by rw [← (hjL u).2, h, (hjL u').2])
  have hjo : IsOpenMap j := fun V hV => by
    obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨O, hO, h1, h2⟩ := hop (V' ∩ U) Set.inter_subset_right (hV'.inter hUo)
    let O' : Set Plane := {q | L₂ q.rep ≠ 0 ∧ (L₂ q.rep)⁻¹ • q.rep ∈ O}
    have key : ∀ (y : C3) (hy : y ≠ 0), mk ℂ y hy ∈ O' ↔ L₂ y ≠ 0 ∧ (L₂ y)⁻¹ • y ∈ O := fun y hy => by
      obtain ⟨a, ha, h⟩ := rep_smul y hy
      have e : (a * L₂ y)⁻¹ • a • y = (L₂ y)⁻¹ • y := by
        rw [smul_smul, mul_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      show L₂ (mk ℂ y hy).rep ≠ 0 ∧ (L₂ (mk ℂ y hy).rep)⁻¹ • (mk ℂ y hy).rep ∈ O ↔ _
      rw [h, map_smul, smul_eq_mul, e]
      simp [ha]
    have hO' : IsOpen O' := by
      rw [← isQuotientMap_mk'.isOpen_preimage]
      have : (mk' ℂ : {v : C3 // v ≠ 0} → Plane) ⁻¹' O' = {y | L₂ y.1 ≠ 0 ∧ (L₂ y.1)⁻¹ • y.1 ∈ O} := Set.ext fun y => key y.1 y.2
      rw [this]
      have hc : ContinuousOn (fun y : {v : C3 // v ≠ 0} => (L₂ y.1)⁻¹ • y.1) {y | L₂ y.1 ≠ 0} :=
        ((L₂.continuous.comp continuous_subtype_val).continuousOn.inv₀ fun y hy => hy).smul continuous_subtype_val.continuousOn
      exact hc.isOpen_inter_preimage (isOpen_ne_fun (L₂.continuous.comp continuous_subtype_val) continuous_const) hO
    have : j '' (Subtype.val ⁻¹' V') = Subtype.val ⁻¹' O' := by
      ext ⟨q, hq⟩
      constructor
      · rintro ⟨u, hu, h⟩
        rw [← h]
        refine (key _ _).2 ⟨by rw [(hsU u u.2).1]; exact one_ne_zero, ?_⟩
        rw [(hsU u u.2).1, inv_one, one_smul]; exact h2 u ⟨hu, u.2⟩
      · rintro ⟨h3, h4⟩
        obtain ⟨u, hu, h5⟩ := h1 _ h4 (by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h3]) (by rw [MILROT.ev_smul hF, show eval q.rep F = 0 from hq, mul_zero])
        refine ⟨⟨u, hu.2⟩, hu.1, Subtype.ext ?_⟩
        show mk ℂ (s u) _ = q
        conv_rhs => rw [← mk_rep q]
        exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(L₂ q.rep)⁻¹, h5⟩
    rw [this]; exact hO'.preimage continuous_subtype_val
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap hjc hji hjo
  haveI : Nonempty U := ⟨⟨0, hU0⟩⟩
  let E := hj.toOpenPartialHomeomorph j
  let O : TopologicalSpace.Opens ℂ := ⟨U, hUo⟩
  let i := O.openPartialHomeomorphSubtypeCoe ⟨⟨0, hU0⟩⟩
  let e := E.symm.trans i
  have hsrc : e.source = Set.range j := by simp [e, E, i]
  have htgt : e.target = U := by
    ext u
    simp [e, E, i, O]
  have hej : ∀ u : U, e (j u) = u := fun u => by
    show ((E.symm (j u) : U) : ℂ) = u
    rw [show E.symm (j u) = u from E.left_inv (by simp [E])]
  have hes : ∀ u (hu : u ∈ U), e.symm u = j ⟨u, hu⟩ := fun u hu => by
    have h1 : j ⟨u, hu⟩ ∈ e.source := by rw [hsrc]; exact ⟨_, rfl⟩
    have := e.left_inv h1
    rwa [hej] at this
  refine ⟨e, ?_, ⟨L₁, L₂, fun c hc => ?_⟩, s, by rw [htgt]; exact hsc, fun u hu => ?_⟩
  · rw [hsrc]
    refine ⟨⟨0, hU0⟩, Subtype.ext ?_⟩
    show mk ℂ (s 0) _ = p
    conv_rhs => rw [← mk_rep p]
    exact (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by rw [one_smul, hs0]⟩
  · rw [hsrc] at hc
    obtain ⟨u, rfl⟩ := hc
    exact ⟨(hjL u).1, by rw [hej, (hjL u).2]⟩
  · rw [htgt] at hu
    exact ⟨hne u hu, by rw [hes u hu]⟩

/-- the change between two such charts is holomorphic -/
theorem change {e e' : OpenPartialHomeomorph (planeCurve F) ℂ} (he : Nice F e) (he' : Nice F e') : ContDiffOn ℂ ω (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
  obtain ⟨-, s, hs, hm⟩ := he
  obtain ⟨⟨L₁, L₂, hL⟩, -⟩ := he'
  have hsub : (e.symm ≫ₕ e').source ⊆ e.target := by rw [OpenPartialHomeomorph.trans_source]; exact Set.inter_subset_left
  have hmem : ∀ u ∈ (e.symm ≫ₕ e').source, e.symm u ∈ e'.source := fun u hu => by rw [OpenPartialHomeomorph.trans_source] at hu; exact hu.2
  have key : ∀ u ∈ (e.symm ≫ₕ e').source, L₂ (s u) ≠ 0 ∧ (e.symm ≫ₕ e') u = L₁ (s u) / L₂ (s u) := fun u hu => by
    obtain ⟨h0, h1⟩ := hm u (hsub hu)
    obtain ⟨h2, h3⟩ := hL _ (hmem u hu)
    obtain ⟨r1, r2⟩ := ratio_mk L₁ L₂ (s u) h0
    rw [h1] at h2 h3
    exact ⟨r1.1 h2, h3.trans r2⟩
  refine ContDiffOn.congr ?_ fun u hu => (key u hu).2
  exact (L₁.contDiff.comp_contDiffOn (hs.mono hsub)).div (L₂.contDiff.comp_contDiffOn (hs.mono hsub)) fun u hu => (key u hu).1

theorem det_pos {f g : ℂ → ℂ} {u : ℂ} (hf : DifferentiableAt ℂ f u) (hg : DifferentiableAt ℂ g (f u)) (h : g ∘ f =ᶠ[𝓝 u] id) : 0 < (fderiv ℝ f u).det := by
  have h1 : deriv g (f u) * deriv f u = 1 := by
    have h2 := (hg.hasDerivAt.comp u hf.hasDerivAt).deriv
    rw [h.deriv_eq, deriv_id'] at h2
    exact h2.symm
  have h3 : deriv f u ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h4 : fderiv ℝ f u = (fderiv ℂ f u).restrictScalars ℝ := hf.fderiv_restrictScalars ℝ
  have h5 : (fderiv ℝ f u).det = Complex.normSq (deriv f u) := by
    rw [h4]
    show LinearMap.det ((fderiv ℂ f u).toLinearMap.restrictScalars ℝ) = _
    have h6 : (fderiv ℂ f u).toLinearMap.restrictScalars ℝ = Algebra.lmul ℝ ℂ (deriv f u) := LinearMap.ext fun z => by
      show fderiv ℂ f u z = deriv f u * z
      rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    rw [h6, ← Algebra.norm_apply, Algebra.norm_complex_eq]; rfl
  rw [h5]; exact Complex.normSq_pos.2 h3

theorem plane_t2 : T2Space Plane := by
  refine ⟨fun p q hpq => ?_⟩
  induction p using Projectivization.ind with
  | h x hx =>
  induction q using Projectivization.ind with
  | h y hy =>
  have hxy : ∀ a : ℂ, a • y ≠ x := fun a h => hpq ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, h⟩)
  have hyx : ∀ a : ℂ, a • x ≠ y := fun a h => hpq ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, h⟩).symm
  -- a linear map `S : ℂ³ → ℂ²` with `S x = e_0`, `S y = e_1`
  obtain ⟨f, f1, f2⟩ : ∃ f : C3 →ₗ[ℂ] ℂ, f x = 1 ∧ f y = 0 := by
    obtain ⟨f, h1, h2⟩ := Submodule.exists_le_ker_of_notMem (p := Submodule.span ℂ {y}) (v := x) fun h => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h; exact hxy a ha
    exact ⟨(f x)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ h1], by rw [LinearMap.smul_apply, show f y = 0 from h2 (Submodule.mem_span_singleton_self y), smul_zero]⟩
  obtain ⟨g, g1, g2⟩ : ∃ g : C3 →ₗ[ℂ] ℂ, g y = 1 ∧ g x = 0 := by
    obtain ⟨f, h1, h2⟩ := Submodule.exists_le_ker_of_notMem (p := Submodule.span ℂ {x}) (v := y) fun h => by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h; exact hyx a ha
    exact ⟨(f y)⁻¹ • f, by rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ h1], by rw [LinearMap.smul_apply, show f x = 0 from h2 (Submodule.mem_span_singleton_self x), smul_zero]⟩
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  have hgc : Continuous g := g.continuous_of_finiteDimensional
  have key : ∀ (f g : C3 →ₗ[ℂ] ℂ) (z : C3) (hz : z ≠ 0), ‖g (mk ℂ z hz).rep‖ < ‖f (mk ℂ z hz).rep‖ ↔ ‖g z‖ < ‖f z‖ := fun f g z hz => by
    obtain ⟨a, ha, h⟩ := rep_smul z hz
    rw [h, map_smul, map_smul, norm_smul, norm_smul]
    exact mul_lt_mul_iff_right₀ (norm_pos_iff.2 ha)
  have op : ∀ (f g : C3 →ₗ[ℂ] ℂ), Continuous f → Continuous g → IsOpen {q : Plane | ‖g q.rep‖ < ‖f q.rep‖} := fun f g hf hg => by
    rw [← isQuotientMap_mk'.isOpen_preimage]
    have : (mk' ℂ : {v : C3 // v ≠ 0} → Plane) ⁻¹' {q : Plane | ‖g q.rep‖ < ‖f q.rep‖} = {y | ‖g y.1‖ < ‖f y.1‖} := Set.ext fun y => key f g y.1 y.2
    rw [this]
    exact isOpen_lt (hg.comp continuous_subtype_val).norm (hf.comp continuous_subtype_val).norm
  refine ⟨_, _, op f g hfc hgc, op g f hgc hfc, (key f g x hx).2 (by rw [f1, g2]; simp), (key g f y hy).2 (by rw [f2, g1]; simp), Set.disjoint_left.2 fun q h1 h2 => ?_⟩
  exact absurd (show ‖g q.rep‖ < ‖f q.rep‖ from h1) (not_lt.2 (show ‖f q.rep‖ < ‖g q.rep‖ from h2).le)

/-- **a closed oriented surface**: a compact Hausdorff space with a countable basis and an atlas of charts to `ℂ` whose changes are holomorphic, so that they preserve the orientation of `ℂ = ℝ²` -/
structure IsClosedRiemannSurface (T : Type) [TopologicalSpace T] (A : ChartedSpace ℂ T) : Prop where
  compact : CompactSpace T
  hausdorff : T2Space T
  countable : SecondCountableTopology T
  conn : ConnectedSpace T
  holo : IsManifold 𝓘(ℂ) ω T
  orient : ∀ e ∈ atlas ℂ T, ∀ e' ∈ atlas ℂ T, ∀ u ∈ (e.symm ≫ₕ e').source, 0 < (fderiv ℝ (e.symm ≫ₕ e') u).det

/-- **A smooth plane curve is a closed oriented surface.** Hand proof and fidelity: the head of the file. -/
theorem smooth_curve (hF : F.IsHomogeneous D) (hD : 1 ≤ D) (hcr : ∀ x : C3, (∀ i, eval x (pderiv i F) = 0) → x = 0) (hcon : IsConnected (planeCurve F)) :
    ∃ A : ChartedSpace ℂ (planeCurve F), A.atlas = {e | Nice F e} ∧ IsClosedRiemannSurface (planeCurve F) A := by
  choose ch h1 h2 using chart_ex hF hD hcr
  let A : ChartedSpace ℂ (planeCurve F) := { atlas := {e | Nice F e}, chartAt := ch, mem_chart_source := h1, chart_mem_atlas := h2 }
  haveI := plane_compact
  haveI := plane_t2
  haveI hcp : CompactSpace (planeCurve F) := isCompact_iff_compactSpace.1 (curve_closed hF).isCompact
  refine ⟨A, rfl, hcp, inferInstance, ?_, isConnected_iff_connectedSpace.1 hcon, ?_, ?_⟩
  · letI := A
    exact ChartedSpace.secondCountable_of_sigmaCompact ℂ (planeCurve F)
  · letI := A
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω _ fun e e' he he' => ?_
    simpa using change he he'
  · intro e he e' he' u hu
    have hopen := (e.symm ≫ₕ e').open_source
    have d1 : DifferentiableAt ℂ (e.symm ≫ₕ e') u := ((change he he').differentiableOn (by simp) u hu).differentiableAt (hopen.mem_nhds hu)
    have hu' : (e.symm ≫ₕ e') u ∈ (e'.symm ≫ₕ e).source := by
      have := (e.symm ≫ₕ e').map_source hu
      simpa [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_target] using this
    have d2 : DifferentiableAt ℂ (e'.symm ≫ₕ e) ((e.symm ≫ₕ e') u) := ((change he' he).differentiableOn (by simp) _ hu').differentiableAt ((e'.symm ≫ₕ e).open_source.mem_nhds hu')
    refine det_pos d1 d2 (Filter.eventuallyEq_of_mem (hopen.mem_nhds hu) fun w hw => ?_)
    rw [OpenPartialHomeomorph.trans_source] at hw
    show e (e'.symm (e' (e.symm w))) = w
    rw [e'.left_inv hw.2, e.right_inv hw.1]

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- **Examples 1.3 and 10.4, the closed surface.** Hand proof and fidelity: the head of the file. -/
theorem closed_surface (hG : DegreeGenus) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {a b : B} (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (h3 : M a b = 3)
    (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs 8 Q) :
    ∃ j : hQ.Lev → Plane, IsEmbedding j ∧ (∀ z, ∃ h, j z = mk ℂ ![z.1 a, z.1 b, 1] h) ∧
      -- the closure `S` of `{Q = 1}` in the projective plane is a closed oriented surface, with charts that are quotients of linear forms
      (∃ A : ChartedSpace ℂ (closure (Set.range j)), IsClosedRiemannSurface (closure (Set.range j)) A) ∧
      closure (Set.range j) = planeCurve (curve 8 (rename (nd hB hab) Q)) ∧
      -- of genus 21, and `{Q = 1}` is `S` without 8 points
      HasGenus (closure (Set.range j)) 21 ∧ Set.range j = closure (Set.range j) \ infinity ∧ (closure (Set.range j) ∩ infinity).ncard = 8 := by
  obtain ⟨j, h1, h2, h4, h5, h6, -, h8, h9, h10, h11⟩ := (genus_twentyone hG cs χ hB hab h3).2 Q hQ
  refine ⟨j, h1, h2, ?_, h4, h9, h10, h11⟩
  rw [h4] at h8 ⊢
  obtain ⟨A, -, hA⟩ := smooth_curve h5 (by norm_num) h6 h8
  exact ⟨A, hA⟩
end MilnorFibres.ClosedSurface
end
#print axioms MilnorFibres.ClosedSurface.smooth_curve
#print axioms MilnorFibres.ClosedSurface.closed_surface
