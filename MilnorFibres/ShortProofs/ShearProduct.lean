/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.Tilt

/-!
# The text before Lemma A.11: the rotation of the fan is a product of three shears

PRINTED TEXT. "\emph{Shears and rotations.} For $t\in\R$ let $\sigma'_t(z)$ be the point of $\St(A)$, for $A$ at $z$, with $Q^A(\sigma'_tz)=Q^A(z)+\ii t\Re Q^A(z)$. [...] By (A.12) the definition does not depend on $A$. Let $\sigma_t=\zeta^{-1}\sigma'_{-t}\zeta$. By (A.14) it is
$Q_{(B)}\mapsto Q_{(B)}+t\Im Q_{(B)}$. Both are one-parameter groups of homeomorphisms of $\cM$ [...]. For $|t|<\pi$ put $\varrho_t=\sigma_{-\tan(t/2)}\,\sigma'_{\sin t}\,\sigma_{-\tan(t/2)}$. On the plane with the coordinates $\Re,\Im$ this product is the rotation by $t$. [...] This defines a one-parameter group $\varrho_t$, $t\in\R$, of homeomorphisms of $\cM$".

HAND PROOF. Write `ψ` for the real parts and `η_A` for the imaginary parts of `Q^A`.
(1) `σ'_t` is well defined. Two facets at `z` are joined by steps `A → A' = A ∖ a ∪ q` with `ψ_a(z) = 0`. In a step `η_(A')(q) = -η_A(a)` and `η_(A')(e) = η_A(e) + c_e η_A(a)` for `e ≠ a`, for each point of `St(A)` with `ψ_a = 0` and with the same sign of `η_A(a)`. The point `x` of `St(A)` with
`ψ(x) = ψ(z)`, `η_A(x) = η_A(z) + tψ(z)` has `ψ_a(x) = 0` and `η_A(x)(a) = η_A(z)(a)`, so it is in `St(A')` and has the same formula there. In the same way there is the map `D_c` with `ψ ↦ ψ/c`, `η ↦ cη`. The closed stars are finitely many and cover `𝓜`, so `(t, z) ↦ σ'_t z` is continuous.
(2) The same with the two copies of the complex exchanged gives `σ_t`: `Q_(B) ↦ Q_(B) + t Im Q_(B)` on `St'(B)`. By the rule for `ζ`, `ζσ_t = σ'_(-t)ζ`.
(3) In one cone `τ(A,B)` the map `σ_β` is `ψ ↦ ψ + βη_A`, `η_A ↦ η_A`, by the matrices `G`, `H` of the change between `Q^A` and `Q_(B)`. Let `z ∈ St(A)` and `ψ(z) + βη_A(z) ≥ 0`. Let `y(s)` be the point of `St(A)` with `ψ = ψ(z) + sβη_A(z)` and the same `η_A`. Then `s ↦ σ_(-sβ) y(s)` is continuous on `[0,1]`, and it is
constant on the set of the `s` with `y(s) ∈ τ(A,B)`, for each of the finitely many `B`. So it has finitely many values, and it is constant. So `σ_β z = y(1)`.
(4) By the tilt of Lemma A.11 there is, for each `x` and each sign, a facet `A` at `x` such that `ψ(x) + rη_A(x) ≥ ψ(x)/2` for all small `r` of this sign. So by (3) all relations between small shears, small rotations and `D_c` that hold for real 2 by 2 matrices hold at `x` inside one star, for parameters below some `δ(x) > 0`. We use
(a) `σ'_μ σ_α = σ_(α/c) D_c σ'_(μ/c)`, `c = 1 + αμ`, and its dual, and (b) `ϱ_t = σ_(-T) σ'_(2T/(1+T²)) σ_(-T)`, `T = tan(t/2)`.
(5) For a point `y` and any real `a` there is `δ > 0` such that (a) holds at `y` for `α = a` and `|μ| < δ`. For the set of these `a` contains `0`, and near `a₀` the relation at `(y, a₀ + α, μ)` is equivalent to the one at `(y, a₀, μ/(1 + αμ))` by (a) at the point `σ_(a₀) y`. So the set is open and closed.
(6) Fix `z`. The set of the real `T` for which (b) holds at `z` contains `0` and is closed. Let `T₀` be in it, let `T` be near `T₀`, and let `T = (T₀ + e)/(1 - T₀e)`. Then `ϱ_t z = ϱ_ε ϱ_(t₀) z`, and (b) for the small angle `ε` at the point `ϱ_(t₀) z`, then (5) twice, bring this into the form `σ_(-T) σ'_(2T/(1+T²)) σ_(-T) z`; the
parameters are those of the matrices. So the set is open. So it is the whole line, and `|t| < π` means that `T = tan(t/2)` is any real number.

DIFFERENCE. The paper proves that the product is a rotation by the continuation of the flat functions along paths in the regular part `𝓜°`. The proof here does not use `𝓜°`; it compares the product with the group of rotations that `rotation` gives (exactly one group with the properties `IsRot`), whose existence comes from the period map.

FIDELITY. `𝓜` is written as the pairs (real part, imaginary part) of vectors of `V`; `Stc A` is `St(A)`, `Std B` is `St'(B)`, `QU A z` is `Q^A(z)`, `QL B z` is `Q_(B)(z)`, `ze` is the multiplication by `ζ`. The theorem gives the family `S = σ'` of homeomorphisms with the printed formula for each facet `A` at `z` (so the definition does not
depend on `A`), its uniqueness, the group law and the continuity in `(t, z)`; the family `Sd = σ` with `ζσ_t = σ'_(-t)ζ`, where `ζ` is injective, so `σ_t = ζ⁻¹σ'_(-t)ζ`, and the formula with `Q_(B)`; and for each `t` with `|t| < π` and each `z ∈ 𝓜` the printed product formula for `ϱ_t`, where `ϱ` is any family with `IsRot`. By `rotation`
(Lemma A.11) there is exactly one such family; `IsRot` lists that it is a one-parameter group of homeomorphisms, keeps the mirrors, commutes with `W` and the scaling, the rule for the complex conjugation, (rotstar) and `ϱ_(π/2) = ζ`. `W` is any finite irreducible Coxeter group and `m ≥ 2`.
Not stated: that `ϱ_t` is holomorphic on `𝓜°`, and that each shear keeps the mirrors.

Reader verdict:
- `MilnorFibres.ShearProduct.shear_product`: WEAKER, Section A.6, shears and rotations: Both shear groups and their formulas agree. Missing: they keep the mirrors; the rotation group exists and has the listed properties (here a flow with them is a premise).
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
open Topology Filter

/-! ## 1. Algebra: two shear groups with one relation for small parameters -/
namespace MilnorFibres.ShearProduct
section Alg
variable {E : Type} [TopologicalSpace E] [T2Space E]

/-- the relation of `[1 0; μ 1][1 α; 0 1]` with `c = 1 + αμ`, at the point `x` -/
def Gr (U L D : ℝ → E → E) (x : E) (α μ : ℝ) : Prop := U μ (L α x) = L (α / (1 + α * μ)) (D (1 + α * μ) (U (μ / (1 + α * μ)) x))

structure Sh (U L D : ℝ → E → E) : Prop where
  D1 : ∀ x, D 1 x = x
  Dm : ∀ c c', 0 < c → 0 < c' → ∀ x, D c (D c' x) = D (c * c') x
  U0 : ∀ x, U 0 x = x
  Ua : ∀ s t x, U s (U t x) = U (s + t) x
  L0 : ∀ x, L 0 x = x
  La : ∀ s t x, L s (L t x) = L (s + t) x
  UD : ∀ c, 0 < c → ∀ s x, U s (D c x) = D c (U (s / c ^ 2) x)
  LD : ∀ c, 0 < c → ∀ s x, L s (D c x) = D c (L (s * c ^ 2) x)
  sm : ∀ x, ∃ δ > 0, ∀ α μ, |α| < δ → |μ| < δ → Gr U L D x α μ
  sm' : ∀ x, ∃ δ > 0, ∀ α μ, |α| < δ → |μ| < δ → Gr L U (fun c => D c⁻¹) x α μ

variable {U L D : ℝ → E → E}

theorem Sh.swap (h : Sh U L D) : Sh L U (fun c => D c⁻¹) where
  D1 x := by simpa using h.D1 x
  Dm c c' hc hc' x := by rw [h.Dm _ _ (inv_pos.2 hc) (inv_pos.2 hc'), mul_inv]
  U0 := h.L0
  Ua := h.La
  L0 := h.U0
  La := h.Ua
  UD c hc s x := by rw [h.LD _ (inv_pos.2 hc)]; congr 2; field_simp
  LD c hc s x := by rw [h.UD _ (inv_pos.2 hc)]; congr 2; field_simp
  sm := h.sm'
  sm' := by simpa using h.sm

theorem Sh.Linj (h : Sh U L D) (a : ℝ) : Function.Injective (L a) := fun x y e => by
  have := congrArg (L (-a)) e; rwa [h.La, h.La, neg_add_cancel, h.L0, h.L0] at this
theorem Sh.Dinj (h : Sh U L D) {c : ℝ} (hc : 0 < c) : Function.Injective (D c) := fun x y e => by
  have := congrArg (D c⁻¹) e; rwa [h.Dm _ _ (inv_pos.2 hc) hc, h.Dm _ _ (inv_pos.2 hc) hc, inv_mul_cancel₀ hc.ne', h.D1, h.D1] at this

theorem Sh.iff_step (h : Sh U L D) {y : E} {a₀ α μ : ℝ} (hc : 0 < 1 + α * μ) (hc2 : 0 < 1 + (a₀ + α) * μ) (hg : Gr U L D (L a₀ y) α μ) :
    Gr U L D y (a₀ + α) μ ↔ Gr U L D y a₀ (μ / (1 + α * μ)) := by
  unfold Gr at *
  set c := 1 + α * μ with hcd
  have e1 : 1 + a₀ * (μ / c) = (1 + (a₀ + α) * μ) / c := by field_simp; rw [hcd]; ring
  have hc' : 0 < 1 + a₀ * (μ / c) := by rw [e1]; positivity
  rw [show L (a₀ + α) y = L α (L a₀ y) by rw [h.La, add_comm], hg]
  have e2 : L ((a₀ + α) / (1 + (a₀ + α) * μ)) (D (1 + (a₀ + α) * μ) (U (μ / (1 + (a₀ + α) * μ)) y)) =
      L (α / c) (D c (L (a₀ / (1 + a₀ * (μ / c))) (D (1 + a₀ * (μ / c)) (U (μ / c / (1 + a₀ * (μ / c))) y)))) := by
    rw [e1]
    have h1 : a₀ / ((1 + (a₀ + α) * μ) / c) = (a₀ / (c * (1 + (a₀ + α) * μ))) * c ^ 2 := by field_simp
    rw [h1, ← h.LD c hc, h.La, h.Dm c _ hc (by positivity)]
    congr 1
    · field_simp; rw [hcd]; ring
    · congr 1
      · field_simp
      · congr 1; field_simp
  rw [e2]
  exact ⟨fun k => h.Dinj hc (h.Linj _ k), fun k => by rw [k]⟩

/-- the relation holds for each `a` and small `μ`, uniformly near `a` -/
theorem Sh.large (h : Sh U L D) (y : E) (a : ℝ) : ∃ δ > 0, ∀ a' μ, |a' - a| < δ → |μ| < δ → 0 < 1 + a' * μ ∧ Gr U L D y a' μ := by
  let S : Set ℝ := {a | ∃ δ > 0, ∀ μ, |μ| < δ → Gr U L D y a μ}
  have step : ∀ a₀, ∃ η > 0, ∀ α, |α| < η → ∀ μ, |μ| < η → 0 < 1 + (a₀ + α) * μ ∧ 1 / 2 < 1 + α * μ ∧ (Gr U L D y (a₀ + α) μ ↔ Gr U L D y a₀ (μ / (1 + α * μ))) := fun a₀ => by
    obtain ⟨δ, hδ, hs⟩ := h.sm (L a₀ y)
    have hp : 0 < 4 * (1 + |a₀|) := by positivity
    refine ⟨min δ (min (1 / 2) (1 / (4 * (1 + |a₀|)))), by positivity, fun α hα μ hμ => ?_⟩
    obtain ⟨a1, a2⟩ := lt_min_iff.1 hα
    obtain ⟨a2, -⟩ := lt_min_iff.1 a2
    obtain ⟨b1, b2⟩ := lt_min_iff.1 hμ
    obtain ⟨b2, b3⟩ := lt_min_iff.1 b2
    have k1 : |α * μ| < 1 / 4 := by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg μ]
    have k2 : |a₀ * μ| ≤ 1 / 4 := by
      rw [abs_mul]
      have : (1 + |a₀|) * |μ| ≤ 1 / 4 := by
        have := (lt_div_iff₀ hp).1 b3; nlinarith
      nlinarith [abs_nonneg μ]
    have k3 := abs_lt.1 k1
    have k4 := abs_le.1 k2
    have k5 : 0 < 1 + (a₀ + α) * μ := by nlinarith
    exact ⟨k5, by linarith, h.iff_step (by linarith) k5 (hs α μ a1 b1)⟩
  have hopen : ∀ a₀, ∀ᶠ a in 𝓝 a₀, (a ∈ S ↔ a₀ ∈ S) := fun a₀ => by
    obtain ⟨η, hη, hs⟩ := step a₀
    filter_upwards [Metric.ball_mem_nhds a₀ hη] with a ha
    have hα : |a - a₀| < η := by rwa [Metric.mem_ball, Real.dist_eq] at ha
    have e : a₀ + (a - a₀) = a := by ring
    constructor
    · rintro ⟨δ, hδ, hd⟩
      refine ⟨min (1 / (2 * (1 + η))) (min (δ / 2) (η / 2)), by positivity, fun ν hν => ?_⟩
      obtain ⟨n1, n2⟩ := lt_min_iff.1 hν
      obtain ⟨n2, n3⟩ := lt_min_iff.1 n2
      have n4 : |(a - a₀) * ν| < 1 / 2 := by
        rw [abs_mul]
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (1 + η))).1 n1
        nlinarith [abs_nonneg ν, abs_nonneg (a - a₀)]
      have n5 := abs_lt.1 n4
      have hu : 1 / 2 < 1 - (a - a₀) * ν := by linarith
      have hu0 : (1 - (a - a₀) * ν) ≠ 0 := by linarith
      have hμ : |ν / (1 - (a - a₀) * ν)| ≤ 2 * |ν| := by
        rw [abs_div, div_le_iff₀ (abs_pos.2 hu0), abs_of_pos (by linarith : 0 < 1 - (a - a₀) * ν)]
        nlinarith [abs_nonneg ν]
      obtain ⟨-, -, h3⟩ := hs (a - a₀) hα (ν / (1 - (a - a₀) * ν)) (by linarith)
      rw [e] at h3
      have h4 := h3.1 (hd _ (by linarith))
      have h5 : ν / (1 - (a - a₀) * ν) / (1 + (a - a₀) * (ν / (1 - (a - a₀) * ν))) = ν := by
        have : 1 + (a - a₀) * (ν / (1 - (a - a₀) * ν)) = 1 / (1 - (a - a₀) * ν) := by field_simp; ring
        rw [this, div_div, mul_one_div_cancel hu0, div_one]
      rwa [h5] at h4
    · rintro ⟨δ, hδ, hd⟩
      refine ⟨min η (δ / 2), by positivity, fun μ hμ => ?_⟩
      obtain ⟨n1, n2⟩ := lt_min_iff.1 hμ
      obtain ⟨-, h2, h3⟩ := hs (a - a₀) hα μ n1
      rw [e] at h3
      refine h3.2 (hd _ ?_)
      rw [abs_div, div_lt_iff₀ (abs_pos.2 (by linarith)), abs_of_pos (by linarith : 0 < 1 + (a - a₀) * μ)]
      nlinarith [abs_nonneg μ]
  have hS : S = Set.univ := by
    refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun a ha => (hopen a).mono fun b hb hb' => ha (hb.1 hb')), isOpen_iff_eventually.2 fun a ha => (hopen a).mono fun b hb => hb.2 ha⟩ ⟨0, 1, one_pos, fun μ _ => ?_⟩
    unfold Gr
    rw [zero_mul, add_zero, div_one, div_one, h.L0, h.L0, h.D1]
  obtain ⟨δ, hδ, hd⟩ : a ∈ S := hS ▸ Set.mem_univ a
  obtain ⟨η, hη, hs⟩ := step a
  refine ⟨min η (δ / 2), by positivity, fun a' μ ha' hμ => ?_⟩
  obtain ⟨n1, n2⟩ := lt_min_iff.1 hμ
  obtain ⟨h1, h2, h3⟩ := hs (a' - a) (lt_min_iff.1 ha').1 μ n1
  rw [show a + (a' - a) = a' by ring] at h1 h3
  refine ⟨h1, h3.2 (hd _ ?_)⟩
  rw [abs_div, div_lt_iff₀ (abs_pos.2 (by linarith)), abs_of_pos (by linarith : 0 < 1 + (a' - a) * μ)]
  nlinarith [abs_nonneg μ]

/-- **the rotation is the product of three shears**, if this holds for small angles at each point -/
theorem Sh.main (h : Sh U L D) (R : ℝ → E → E) (R0 : ∀ x, R 0 x = x) (Ra : ∀ s t x, R (s + t) x = R s (R t x)) (Rc : ∀ x, Continuous fun t => R t x)
    (Uc : Continuous fun p : ℝ × E => U p.1 p.2) (Lc : Continuous fun p : ℝ × E => L p.1 p.2)
    (Rs : ∀ x, ∃ δ > 0, ∀ T, |T| < δ → R (2 * Real.arctan T) x = L (-T) (U (2 * T / (1 + T ^ 2)) (L (-T) x))) (z : E) (T : ℝ) :
    R (2 * Real.arctan T) z = L (-T) (U (2 * T / (1 + T ^ 2)) (L (-T) z)) := by
  let S : Set ℝ := {T | R (2 * Real.arctan T) z = L (-T) (U (2 * T / (1 + T ^ 2)) (L (-T) z))}
  have hne : ∀ T : ℝ, 1 + T ^ 2 ≠ 0 := fun T => by positivity
  suffices S = Set.univ from (this ▸ Set.mem_univ T : T ∈ S)
  refine IsClopen.eq_univ ⟨isClosed_eq ((Rc z).comp (by fun_prop)) ?_, isOpen_iff_eventually.2 fun T₀ h0 => ?_⟩ ⟨0, ?_⟩
  · have c1 : Continuous fun T : ℝ => L (-T) z := Lc.comp (continuous_neg.prodMk continuous_const)
    have c2 : Continuous fun T : ℝ => 2 * T / (1 + T ^ 2) := by fun_prop (disch := exact hne)
    exact Lc.comp (continuous_neg.prodMk (Uc.comp (c2.prodMk c1)))
  · change R (2 * Real.arctan T₀) z = _ at h0
    set x' := L (-T₀) z with hx'
    set s₀ := 2 * T₀ / (1 + T₀ ^ 2) with hs0
    set y := U s₀ x' with hy
    obtain ⟨δ₁, hδ₁, r1⟩ := Rs (L (-T₀) y)
    obtain ⟨δ₂, hδ₂, r2⟩ := h.large y (-T₀)
    obtain ⟨δ₃, hδ₃, r3⟩ := h.swap.large x' s₀
    let e : ℝ → ℝ := fun T => (T - T₀) / (1 + T * T₀)
    let f : ℝ → ℝ := fun T => 2 * e T / (1 + e T ^ 2)
    let c : ℝ → ℝ := fun T => 1 + (-(e T) + -T₀) * f T
    let q : ℝ → ℝ := fun T => f T / c T + s₀
    let κ : ℝ → ℝ := fun T => (T₀ - T) * c T
    have hd0 : 1 + T₀ * T₀ ≠ 0 := by have := hne T₀; rwa [pow_two] at this
    have ce : ContinuousAt e T₀ := by fun_prop (disch := exact hd0)
    have e0 : e T₀ = 0 := by simp [e]
    have cf : ContinuousAt f T₀ := ContinuousAt.div (by fun_prop) (by fun_prop) (hne _)
    have f0 : f T₀ = 0 := by simp [f, e0]
    have cc : ContinuousAt c T₀ := by fun_prop
    have c0 : c T₀ = 1 := by simp [c, f0]
    have cq : ContinuousAt q T₀ := (cf.div cc (by rw [c0]; exact one_ne_zero)).add continuousAt_const
    have q0 : q T₀ = s₀ := by simp [q, f0]
    have cκ : ContinuousAt κ T₀ := by fun_prop
    have κ0 : κ T₀ = 0 := by simp [κ]
    have ev : ∀ (g : ℝ → ℝ) (v : ℝ), ContinuousAt g T₀ → g T₀ = v → ∀ δ > 0, ∀ᶠ T in 𝓝 T₀, |g T - v| < δ := fun g v hg hv δ hδ => by
      have : ∀ᶠ T in 𝓝 T₀, g T ∈ Metric.ball (g T₀) δ := hg (Metric.ball_mem_nhds _ hδ)
      filter_upwards [this] with T hT
      rwa [Metric.mem_ball, Real.dist_eq, hv] at hT
    have cu : ContinuousAt (fun T => 1 + T * T₀) T₀ := by fun_prop
    have cw : ContinuousAt (fun T => T₀ * e T) T₀ := by fun_prop
    filter_upwards [ev e 0 ce e0 δ₁ hδ₁, ev e 0 ce e0 δ₂ hδ₂, ev f 0 cf f0 δ₂ hδ₂, ev q s₀ cq q0 δ₃ hδ₃, ev κ 0 cκ κ0 δ₃ hδ₃, cu.eventually_ne hd0, ev _ 0 cw (by simp [e0]) 1 one_pos] with T h1 h2 h3 h4 h5 h6 h7
    rw [sub_zero] at h1 h3 h5 h7
    show R (2 * Real.arctan T) z = L (-T) (U (2 * T / (1 + T ^ 2)) (L (-T) z))
    have w1 : T₀ * e T < 1 := (abs_lt.1 h7).2
    have hT : (T₀ + e T) / (1 - T₀ * e T) = T := by
      have h8 : 1 + T * T₀ - T₀ * (T - T₀) ≠ 0 := by convert hne T₀ using 1; ring
      have h9 : e T * (1 + T * T₀) = T - T₀ := div_mul_cancel₀ _ h6
      have h10 : (1 - T₀ * e T) * (1 + T * T₀) = 1 + T * T₀ - T₀ * (T - T₀) := by linear_combination (-T₀) * h9
      have h11 : 1 - T₀ * e T ≠ 0 := by linarith
      rw [div_eq_iff h11]
      refine mul_right_cancel₀ h6 ?_
      linear_combination h9 - T * h10
    have ha : 2 * Real.arctan T = 2 * Real.arctan (e T) + 2 * Real.arctan T₀ := by
      rw [add_comm, ← mul_add, Real.arctan_add w1, hT]
    obtain ⟨p1, p2⟩ := r2 (-(e T) + -T₀) (f T) (by rw [show -(e T) + -T₀ - -T₀ = -(e T - 0) by ring, abs_neg]; exact h2) h3
    obtain ⟨p3, p4⟩ := r3 (q T) (κ T) h4 h5
    unfold Gr at p2 p4
    rw [ha, Ra, h0, r1 _ h1, h.La]
    show L (-(e T)) (U (f T) (L (-(e T) + -T₀) y)) = _
    rw [p2]
    change 0 < c T at p1
    show L (-(e T)) (L ((-(e T) + -T₀) / c T) (D (c T) (U (f T / c T) (U s₀ x')))) = _
    rw [h.Ua]
    -- the numbers
    have hu : 1 - T₀ * e T ≠ 0 := by linarith
    have hn := hne (e T)
    have hn0 := hne T₀
    have cval : c T = (1 - e T ^ 2 - 2 * e T * T₀) / (1 + e T ^ 2) := by simp only [c, f]; field_simp; ring
    have hv : 1 - e T ^ 2 - 2 * e T * T₀ ≠ 0 := fun hv => by rw [cval, hv, zero_div] at p1; exact lt_irrefl _ p1
    have hTT : 1 + T ^ 2 = (1 + T₀ ^ 2) * (1 + e T ^ 2) / (1 - T₀ * e T) ^ 2 := by
      conv_lhs => rw [← hT]
      field_simp; ring
    have hT2 : T * (1 - T₀ * e T) = T₀ + e T := ((div_eq_iff hu).1 hT).symm
    have sval : 2 * T / (1 + T ^ 2) = 2 * (T₀ + e T) * (1 - T₀ * e T) / ((1 + T₀ ^ 2) * (1 + e T ^ 2)) := by
      rw [hTT, div_div_eq_mul_div]; congr 1; linear_combination 2 * (1 - T₀ * e T) * hT2
    have n1 : q T * c T = 2 * T / (1 + T ^ 2) := by
      rw [sval]
      have : q T * c T = f T + s₀ * c T := by simp only [q]; field_simp
      rw [this, cval, hs0]; simp only [f]; field_simp; ring
    have αu : (T₀ - T) * (1 - T₀ * e T) = -(e T * (1 + T₀ ^ 2)) := by linear_combination (-1 : ℝ) * hT2
    have hcn : c T * (1 + e T ^ 2) = 1 - e T ^ 2 - 2 * e T * T₀ := by rw [cval, div_mul_cancel₀ _ hn]
    have n2 : 1 + q T * κ T = c T := by
      have : q T * κ T = (T₀ - T) * (q T * c T) := by simp only [κ]; ring
      rw [this, n1, sval, show (T₀ - T) * (2 * (T₀ + e T) * (1 - T₀ * e T) / ((1 + T₀ ^ 2) * (1 + e T ^ 2))) = 2 * (T₀ + e T) * ((T₀ - T) * (1 - T₀ * e T)) / ((1 + T₀ ^ 2) * (1 + e T ^ 2)) by ring, αu, cval]
      field_simp; ring
    have n3 : -(e T) + (-(e T) + -T₀) / c T - (T₀ - T) / c T = -T := by
      have h9 : T - 2 * T₀ - e T = (e T - T) * c T := mul_right_cancel₀ hn (by linear_combination 2 * hT2 - (e T - T) * hcn)
      rw [show -(e T) + (-(e T) + -T₀) / c T - (T₀ - T) / c T = -(e T) + (T - 2 * T₀ - e T) / c T by ring, h9, mul_div_cancel_right₀ _ p1.ne']; ring
    have n4 : κ T / c T = T₀ - T := by simp only [κ]; field_simp
    rw [n2, n4] at p4
    have p5 : U (q T) x' = L (-(κ T)) (U (q T / c T) (D (c T)⁻¹ (L (T₀ - T) x'))) := by
      rw [← p4, h.La, neg_add_cancel, h.L0]
    show L (-(e T)) (L ((-(e T) + -T₀) / c T) (D (c T) (U (q T) x'))) = _
    rw [p5, show -(κ T) = (-((T₀ - T) / c T)) * c T ^ 2 by simp only [κ]; field_simp, ← h.LD _ p1, show q T / c T = (q T * c T) / c T ^ 2 by field_simp, ← h.UD _ p1, h.Dm _ _ p1 (inv_pos.2 p1), mul_inv_cancel₀ p1.ne',
      h.D1, h.La, h.La, n1, hx', h.La, show T₀ - T + -T₀ = -T by ring, show -(e T) + (-(e T) + -T₀) / c T + -((T₀ - T) / c T) = -T by linear_combination n3]
  · show R (2 * Real.arctan 0) z = L (-0) (U (2 * 0 / (1 + 0 ^ 2)) (L (-0) z))
    rw [Real.arctan_zero, mul_zero, zero_div, neg_zero, R0, h.L0, h.U0, h.L0]
end Alg

/-! ## 2. The shears of a fan with linked pairs of facets -/
section Model
open FLATCHARTS Classical
variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]

structure Good (P : PM X E) : Prop where
  pt : ∀ A ∈ P.F, ∃ p : (X → ℝ) × (X → ℝ) → E, Continuous p ∧ ∀ q, (∀ a ∈ A, 0 ≤ q.1 a) → p q ∈ P.St A ∧ ∀ a ∈ A, P.psi (p q) a = q.1 a ∧ P.im A (p q) a = q.2 a
  un : ∀ A, ∀ x ∈ P.St A, ∀ y ∈ P.St A, (∀ a ∈ A, P.psi x a = P.psi y a ∧ P.im A x a = P.im A y a) → x = y
  cl : ∀ A, IsClosed (P.St A)
  c1 : ∀ i, Continuous fun z => P.psi z i
  c2 : ∀ i, Continuous fun z => P.phi z i

variable {P : PM X E}

theorem stF {A : Finset X} {z : E} (h : z ∈ P.St A) : A ∈ P.F := by obtain ⟨B, h⟩ := h; exact (P.lkF h.1).1

theorem good_of [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (c1 : ∀ i, Continuous fun z => P.psi z i) (c2 : ∀ i, Continuous fun z => P.phi z i) : Good P where
  pt A hA := by
    obtain ⟨e, he⟩ := PM.chart c1 c2 hA
    let k : (X → ℝ) × (X → ℝ) → {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := fun q => ⟨fun a => ((max (q.1 a) 0 : ℝ) : ℂ) + Complex.I * (q.2 a : ℝ), fun a => by simp⟩
    have hk : Continuous k := by
      refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
      have h1 : Continuous fun q : (X → ℝ) × (X → ℝ) => max (q.1 a) 0 := ((continuous_apply a.1).comp continuous_fst).max continuous_const
      have h2 : Continuous fun q : (X → ℝ) × (X → ℝ) => q.2 a := (continuous_apply a.1).comp continuous_snd
      exact (Complex.continuous_ofReal.comp h1).add (continuous_const.mul (Complex.continuous_ofReal.comp h2))
    refine ⟨fun q => (e.symm (k q)).1, continuous_subtype_val.comp (e.symm.continuous.comp hk), fun q hq => ⟨(e.symm (k q)).2, fun a ha => ?_⟩⟩
    have h1 := he (e.symm (k q)) ⟨a, ha⟩
    rw [e.apply_symm_apply] at h1
    have h2 : ((max (q.1 a) 0 : ℝ) : ℂ) + Complex.I * (q.2 a : ℝ) = P.psi (e.symm (k q)).1 a + Complex.I * P.im A (e.symm (k q)).1 a := h1
    have h3 := congrArg Complex.re h2
    have h4 := congrArg Complex.im h2
    simp at h3 h4
    exact ⟨by rw [← h3]; exact max_eq_left (hq a ha), h4.symm⟩
  un A x hx y hy h := by
    obtain ⟨e, he⟩ := PM.chart c1 c2 (stF hx)
    have : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext (funext fun a => by rw [he, he, (h a a.2).1, (h a a.2).2])
    exact congrArg Subtype.val (e.injective this)
  cl A := by
    have e : P.St A = ⋃ B ∈ (P.F : Set (Finset X)), {z | P.lk A B} ∩ ((⋂ i, ⋂ (_ : i ∉ A), {z | P.psi z i = 0}) ∩ ⋂ i, ⋂ (_ : i ∉ B), {z | P.phi z i = 0}) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
      exact ⟨fun ⟨B, h⟩ => ⟨B, (P.lkF h.1).2, h⟩, fun ⟨B, _, h⟩ => ⟨B, h⟩⟩
    rw [e]
    exact P.F.finite_toSet.isClosed_biUnion fun B _ => isClosed_const.inter
      ((isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c1 i) continuous_const).inter (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq (c2 i) continuous_const))
  c1 := c1
  c2 := c2

theorem Good.cim (hP : Good P) (A : Finset X) (a : X) : Continuous fun z => P.im A z a := by
  unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (hP.c2 b)

theorem psi_off {A : Finset X} {z : E} (h : z ∈ P.St A) {i : X} (hi : i ∉ A) : P.psi z i = 0 := by obtain ⟨B, h⟩ := h; exact h.2.1 i hi

/-- the triangular map with the numbers `l, s, μ` has one value for all facets at `z` -/
theorem act_step {l s μ : ℝ} (hμ : 0 ≤ μ) {z x : E} {A A' : Finset X} (h : P.St1 z A A') (hx : x ∈ P.St A)
    (hh : ∀ a ∈ A, P.psi x a = l * P.psi z a ∧ P.im A x a = μ * P.im A z a + s * P.psi z a) :
    x ∈ P.St A' ∧ ∀ a ∈ A', P.psi x a = l * P.psi z a ∧ P.im A' x a = μ * P.im A' z a + s * P.psi z a := by
  obtain ⟨C, a, h1, h2, ha, h0, hne, hs⟩ := h
  obtain ⟨e, he⟩ := PM.rgs h1.1 ha
  obtain ⟨q, c, hq⟩ := P.flA (P.lkF h1.1).1 a ha e
  obtain ⟨q1, q2, q3, q4⟩ := hq C h1.1 he
  obtain rfl := q4 A' h2.1 hne hs
  obtain ⟨-, c0, c1, c2⟩ := PM.change h1 ha h0 q1 q2 q3
  have i0 : 0 ≤ bsg e * P.im A z a := by
    rw [PM.im_eq h1, Finset.mul_sum]; exact Finset.sum_nonneg fun b hb => by rw [← mul_assoc]; exact mul_nonneg (he b hb) (P.phi0 z b)
  obtain ⟨x1, x2⟩ := hh a ha
  rw [h0, mul_zero] at x1
  rw [h0, mul_zero, add_zero] at x2
  obtain ⟨C', hC⟩ := hx
  obtain ⟨C2, k1, k2⟩ := PM.row_at hC ha e (by rw [x2]; nlinarith)
  obtain ⟨-, r2, r3, -⟩ := hq C2 k1.1 k2
  obtain ⟨d, d0, d1, d2⟩ := PM.change k1 ha x1 q1 r2 r3
  refine ⟨⟨C2, d⟩, fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | hi
  · rw [d0, c0, d1, c1, x2]; constructor <;> ring
  · obtain ⟨y1, y2⟩ := hh i (Finset.mem_of_mem_erase hi)
    rw [d2 i hi, c2 i hi, y1, y2, x2]; constructor <;> ring

theorem act_ex (hP : Good P) {l s μ : ℝ} (hl : 0 ≤ l) (hμ : 0 ≤ μ) (z : E) :
    ∃ x, ∀ A, z ∈ P.St A → x ∈ P.St A ∧ ∀ a ∈ A, P.psi x a = l * P.psi z a ∧ P.im A x a = μ * P.im A z a + s * P.psi z a := by
  obtain ⟨A, C, h⟩ := P.at_ex z
  obtain ⟨p, -, hp⟩ := hP.pt A (P.lkF h.1).1
  obtain ⟨p1, p2⟩ := hp (fun a => l * P.psi z a, fun a => μ * P.im A z a + s * P.psi z a) fun a _ => mul_nonneg hl (P.psi0 z a)
  refine ⟨p (fun a => l * P.psi z a, fun a => μ * P.im A z a + s * P.psi z a), fun A' hA' => ?_⟩
  have := PM.chain h hA'.choose_spec
  clear hA'
  induction this with
  | refl => exact ⟨p1, p2⟩
  | tail _ h1 ih => exact act_step hμ h1 ih.1 ih.2

/-- the triangular map: `ψ ↦ |l| ψ`, `Im Q^A ↦ |μ| Im Q^A + s ψ` on each star -/
noncomputable def act (hP : Good P) (l s μ : ℝ) (z : E) : E := (act_ex hP (abs_nonneg l) (abs_nonneg μ) (s := s) z).choose

theorem act_star (hP : Good P) (l s μ : ℝ) {z : E} {A : Finset X} (h : z ∈ P.St A) :
    act hP l s μ z ∈ P.St A ∧ ∀ a ∈ A, P.psi (act hP l s μ z) a = |l| * P.psi z a ∧ P.im A (act hP l s μ z) a = |μ| * P.im A z a + s * P.psi z a :=
  (act_ex hP (abs_nonneg l) (abs_nonneg μ) (s := s) z).choose_spec A h

theorem st_ex (P : PM X E) (z : E) : ∃ A, z ∈ P.St A := by obtain ⟨A, C, h⟩ := P.at_ex z; exact ⟨A, C, h⟩

/-- the shear `σ'_s` -/
noncomputable def Us (hP : Good P) (s : ℝ) : E → E := act hP 1 s 1
theorem Us_star (hP : Good P) (s : ℝ) {z : E} {A : Finset X} (h : z ∈ P.St A) :
    Us hP s z ∈ P.St A ∧ ∀ a ∈ A, P.psi (Us hP s z) a = P.psi z a ∧ P.im A (Us hP s z) a = P.im A z a + s * P.psi z a := by
  have := act_star hP 1 s 1 h
  rw [abs_one] at this
  exact ⟨this.1, fun a ha => ⟨(this.2 a ha).1.trans (one_mul _), (this.2 a ha).2.trans (by rw [one_mul])⟩⟩

theorem Us_add (hP : Good P) (s t : ℝ) (z : E) : Us hP s (Us hP t z) = Us hP (s + t) z := by
  obtain ⟨A, h⟩ := st_ex P z
  obtain ⟨h1, h2⟩ := Us_star hP t h
  obtain ⟨h3, h4⟩ := Us_star hP s h1
  obtain ⟨h5, h6⟩ := Us_star hP (s + t) h
  refine hP.un A _ h3 _ h5 fun a ha => ?_
  rw [(h4 a ha).1, (h4 a ha).2, (h6 a ha).1, (h6 a ha).2, (h2 a ha).1, (h2 a ha).2]
  exact ⟨rfl, by ring⟩

theorem Us_zero (hP : Good P) (z : E) : Us hP 0 z = z := by
  obtain ⟨A, h⟩ := st_ex P z
  obtain ⟨h1, h2⟩ := Us_star hP 0 h
  exact hP.un A _ h1 _ h fun a ha => by rw [(h2 a ha).1, (h2 a ha).2]; exact ⟨rfl, by ring⟩

theorem Us_cont (hP : Good P) : Continuous fun p : ℝ × E => Us hP p.1 p.2 := by
  refine LocallyFinite.continuous (f := fun A : P.F => {p : ℝ × E | p.2 ∈ P.St A.1}) (locallyFinite_of_finite _) ?_ (fun A => (hP.cl A.1).preimage continuous_snd) fun A => ?_
  · refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨A, h⟩ := st_ex P p.2
    exact Set.mem_iUnion.2 ⟨⟨A, stF h⟩, h⟩
  · obtain ⟨p, pc, hp⟩ := hP.pt A.1 A.2
    have : Continuous fun q : ℝ × E => p (fun a => P.psi q.2 a, fun a => P.im A.1 q.2 a + q.1 * P.psi q.2 a) :=
      pc.comp ((continuous_pi fun a => (hP.c1 a).comp continuous_snd).prodMk (continuous_pi fun a => ((hP.cim A.1 a).comp continuous_snd).add (continuous_fst.mul ((hP.c1 a).comp continuous_snd))))
    refine this.continuousOn.congr fun q hq => ?_
    obtain ⟨h1, h2⟩ := Us_star hP q.1 (show q.2 ∈ P.St A.1 from hq)
    obtain ⟨h3, h4⟩ := hp (fun a => P.psi q.2 a, fun a => P.im A.1 q.2 a + q.1 * P.psi q.2 a) fun a _ => P.psi0 _ a
    exact hP.un A.1 _ h1 _ h3 fun a ha => by rw [(h2 a ha).1, (h2 a ha).2, (h4 a ha).1, (h4 a ha).2]; exact ⟨rfl, rfl⟩

/-- the diagonal map `ψ ↦ ψ/c`, `Im Q^A ↦ c Im Q^A` -/
noncomputable def Dg (hP : Good P) (c : ℝ) : E → E := act hP c⁻¹ 0 c
theorem Dg_star (hP : Good P) {c : ℝ} (hc : 0 < c) {z : E} {A : Finset X} (h : z ∈ P.St A) :
    Dg hP c z ∈ P.St A ∧ ∀ a ∈ A, P.psi (Dg hP c z) a = P.psi z a / c ∧ P.im A (Dg hP c z) a = c * P.im A z a := by
  have := act_star hP c⁻¹ 0 c h
  rw [abs_of_pos hc, abs_of_pos (inv_pos.2 hc)] at this
  exact ⟨this.1, fun a ha => ⟨by rw [div_eq_inv_mul]; exact (this.2 a ha).1, by have := (this.2 a ha).2; rwa [zero_mul, add_zero] at this⟩⟩

theorem Dg_at (hP : Good P) {c : ℝ} (hc : 0 < c) {z : E} {A C : Finset X} (h : P.At z A C) :
    P.At (Dg hP c z) A C ∧ P.psi (Dg hP c z) = (fun a => P.psi z a / c) ∧ P.phi (Dg hP c z) = fun b => c * P.phi z b := by
  obtain ⟨u1, u2⟩ := P.uni h.1 (fun a => P.psi z a / c) (fun b => c * P.phi z b) (fun i => div_nonneg (P.psi0 z i) hc.le) (fun i => mul_nonneg hc.le (P.phi0 z i))
    (fun i hi => by simp only [h.2.1 i hi, zero_div]) (fun i hi => by simp only [h.2.2 i hi, mul_zero]) _ rfl
  set x := ∑ a ∈ A, (P.psi z a / c) • P.r1 a + ∑ b ∈ C, (c * P.phi z b) • P.r2 b
  have hx : P.At x A C := ⟨h.1, fun i hi => by simp only [u1, h.2.1 i hi, zero_div], fun i hi => by simp only [u2, h.2.2 i hi, mul_zero]⟩
  have e : Dg hP c z = x := by
    obtain ⟨h1, h2⟩ := Dg_star hP hc (A := A) ⟨C, h⟩
    refine hP.un A _ h1 _ ⟨C, hx⟩ fun a ha => ?_
    rw [(h2 a ha).1, (h2 a ha).2, u1, PM.im_eq h, PM.im_eq hx, u2, Finset.mul_sum]
    exact ⟨rfl, Finset.sum_congr rfl fun _ _ => by ring⟩
  rw [e]; exact ⟨hx, u1, u2⟩

theorem Dg_dual (hP : Good P) (hQ : Good P.dual) {c : ℝ} (hc : 0 < c) (z : E) : Dg hQ c⁻¹ z = Dg hP c z := by
  obtain ⟨A, C, h⟩ := P.at_ex z
  obtain ⟨h1, h2, h3⟩ := Dg_at hP hc h
  obtain ⟨k1, k2, k3⟩ := Dg_at hQ (inv_pos.2 hc) ((PM.At_dual P).2 h)
  have k1' := (PM.At_dual P).1 k1
  have k2' : P.phi (Dg hQ c⁻¹ z) = fun a => P.phi z a / c⁻¹ := k2
  have k3' : P.psi (Dg hQ c⁻¹ z) = fun a => c⁻¹ * P.psi z a := k3
  refine hP.un A _ ⟨C, k1'⟩ _ ⟨C, h1⟩ fun a ha => ?_
  rw [k3', h2, PM.im_eq k1', PM.im_eq h1, k2', h3]
  exact ⟨(div_eq_inv_mul _ _).symm, Finset.sum_congr rfl fun _ _ => by simp only [div_inv_eq_mul]; ring⟩

theorem UD (hP : Good P) {c : ℝ} (hc : 0 < c) (s : ℝ) (z : E) : Us hP s (Dg hP c z) = Dg hP c (Us hP (s / c ^ 2) z) := by
  obtain ⟨A, h⟩ := st_ex P z
  obtain ⟨h1, h2⟩ := Dg_star hP hc h
  obtain ⟨h3, h4⟩ := Us_star hP s h1
  obtain ⟨h5, h6⟩ := Us_star hP (s / c ^ 2) h
  obtain ⟨h7, h8⟩ := Dg_star hP hc h5
  refine hP.un A _ h3 _ h7 fun a ha => ?_
  rw [(h4 a ha).1, (h4 a ha).2, (h8 a ha).1, (h8 a ha).2, (h2 a ha).1, (h2 a ha).2, (h6 a ha).1, (h6 a ha).2]
  exact ⟨rfl, by field_simp⟩

/-- in one cone the dual shear is `ψ ↦ ψ + β Im Q^A` -/
theorem Ls_cone (hQ : Good P.dual) {z y : E} {A C : Finset X} (h : P.At z A C) (h' : P.At y A C) (β : ℝ)
    (e : ∀ a ∈ A, P.psi y a = P.psi z a + β * P.im A z a ∧ P.im A y a = P.im A z a) : Us hQ β z = y := by
  have hf : ∀ {w : E}, P.At w A C → ∀ b ∈ C, P.phi w b = ∑ a ∈ A, P.h C b a * P.im A w a := fun {w} hw b hb => by
    have := PM.psi_re (P := P.dual) ((PM.At_dual P).2 hw) hb
    exact this
  obtain ⟨h1, h2⟩ := Us_star hQ β (z := z) (A := C) ⟨A, (PM.At_dual P).2 h⟩
  refine hQ.un C _ h1 _ ⟨A, (PM.At_dual P).2 h'⟩ fun b hb => ?_
  have e1 : P.phi y b = P.phi z b := by rw [hf h' b hb, hf h b hb]; exact Finset.sum_congr rfl fun a ha => by rw [(e a ha).2]
  refine ⟨(h2 b hb).1.trans e1.symm, (h2 b hb).2.trans ?_⟩
  show P.re C z b + β * P.phi z b = P.re C y b
  rw [PM.re_eq h, PM.re_eq h', hf h b hb, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha => by rw [(e a ha).1]; ring

/-- in one star, as long as the real parts stay `≥ 0` -/
theorem Ls_star (hP : Good P) (hQ : Good P.dual) {z : E} {A : Finset X} (h : z ∈ P.St A) (β : ℝ) (hr : ∀ a ∈ A, 0 ≤ P.psi z a + β * P.im A z a) :
    Us hQ β z ∈ P.St A ∧ ∀ a ∈ A, P.psi (Us hQ β z) a = P.psi z a + β * P.im A z a ∧ P.im A (Us hQ β z) a = P.im A z a := by
  obtain ⟨p, pc, hp⟩ := hP.pt A (stF h)
  let y : unitInterval → E := fun t => p (fun a => P.psi z a + (t : ℝ) * β * P.im A z a, fun a => P.im A z a)
  have hy : ∀ t, y t ∈ P.St A ∧ ∀ a ∈ A, P.psi (y t) a = P.psi z a + (t : ℝ) * β * P.im A z a ∧ P.im A (y t) a = P.im A z a := fun t => hp _ fun a ha => by
    have h1 := hr a ha
    have h2 := P.psi0 z a
    have h3 := t.2.1
    have h4 := t.2.2
    show 0 ≤ P.psi z a + (t : ℝ) * β * P.im A z a
    nlinarith [mul_nonneg h3 h1, mul_nonneg (sub_nonneg.2 h4) h2]
  have yc : Continuous y := pc.comp ((continuous_pi fun a => by fun_prop).prodMk continuous_const)
  let G : unitInterval → E := fun t => Us hQ (-((t : ℝ) * β)) (y t)
  have Gc : Continuous G := (Us_cont hQ).comp ((by fun_prop : Continuous fun t : unitInterval => -((t : ℝ) * β)).prodMk yc)
  have hfin : (Set.range G).Finite := by
    refine ((P.F.finite_toSet).biUnion (t := fun C => G '' {t | P.At (y t) A C}) fun C _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
      have := Ls_cone hQ ht ht' (((t' : ℝ) - t) * β) fun a ha => by
        rw [((hy t').2 a ha).1, ((hy t').2 a ha).2, ((hy t).2 a ha).1, ((hy t).2 a ha).2]; exact ⟨by ring, rfl⟩
      show Us hQ _ (y t) = Us hQ _ (y t')
      rw [← this, Us_add]; congr 1; ring
    · rintro _ ⟨t, rfl⟩
      obtain ⟨C, hC⟩ := (hy t).1
      exact Set.mem_biUnion (P.lkF hC.1).2 ⟨t, hC, rfl⟩
  haveI := hfin.to_subtype
  haveI : DiscreteTopology (Set.range G) := inferInstance
  have hconst := PreconnectedSpace.constant inferInstance (Gc.codRestrict fun t => Set.mem_range_self t) (x := 0) (y := 1)
  have hG : G 0 = G 1 := congrArg Subtype.val hconst
  have y0 : y 0 = z := hP.un A _ (hy 0).1 _ h fun a ha => by rw [((hy 0).2 a ha).1, ((hy 0).2 a ha).2]; simp
  have g0 : G 0 = z := by show Us hQ _ (y 0) = z; rw [y0]; simp [Us_zero]
  have g1 : Us hQ β z = y 1 := by
    rw [← g0, hG]; show Us hQ β (Us hQ _ (y 1)) = _
    rw [Us_add]; simp [Us_zero]
  rw [g1]
  refine ⟨(hy 1).1, fun a ha => ?_⟩
  have := (hy 1).2 a ha
  simpa using this

/-- a facet at `x` in which small steps to one side are allowed -/
theorem margin (sg : ∀ z, ∀ s : Bool, ∃ A, z ∈ P.St A ∧ ∀ a ∈ A, P.psi z a = 0 → 0 ≤ bsg s * P.im A z a) (x : E) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ r : ℝ, ∃ A, x ∈ P.St A ∧ ∀ r', |r'| < δ → 0 ≤ r * r' → (r = 0 → r' = 0) → ∀ a ∈ A, 0 ≤ P.psi x a / 2 + r' * P.im A x a := by
  have key : ∀ s : Bool, ∃ A, x ∈ P.St A ∧ ∃ δ > 0, ∀ r', |r'| < δ → 0 ≤ bsg s * r' → ∀ a ∈ A, 0 ≤ P.psi x a / 2 + r' * P.im A x a := fun s => by
    obtain ⟨A, h, hA⟩ := sg x s
    refine ⟨A, h, ?_⟩
    have : ∀ᶠ r' in 𝓝 (0 : ℝ), ∀ a ∈ A, 0 ≤ bsg s * r' → 0 ≤ P.psi x a / 2 + r' * P.im A x a := by
      rw [Filter.eventually_all_finset]
      intro a ha
      rcases (P.psi0 x a).eq_or_lt with h0 | h0
      · refine Filter.Eventually.of_forall fun r' hr => ?_
        have h1 := hA a ha h0.symm
        rw [← h0]
        cases s <;> simp [bsg] at h1 hr ⊢ <;> nlinarith
      · have hc : ContinuousAt (fun r' : ℝ => P.psi x a / 2 + r' * P.im A x a) 0 := by fun_prop
        have := hc.eventually (lt_mem_nhds (show (0 : ℝ) < P.psi x a / 2 + 0 * P.im A x a by linarith))
        exact this.mono fun r' h _ => h.le
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨δ, hδ, fun r' h1 h2 a ha => hd (by simpa [Real.dist_eq] using h1) a ha h2⟩
  obtain ⟨A, h, δ, hδ, hd⟩ := key true
  obtain ⟨A', h', δ', hδ', hd'⟩ := key false
  refine ⟨min (1 / 2) (min δ δ'), by positivity, min_le_left _ _, fun r => ?_⟩
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨A, h, fun r' h1 h2 h3 => hd r' (h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ?_⟩
    rcases hr.eq_or_lt with h0 | h0
    · rw [h3 h0.symm, mul_zero]
    · simp only [bsg, if_true, one_mul]; exact nonneg_of_mul_nonneg_right h2 h0
  · refine ⟨A', h', fun r' h1 h2 h3 => hd' r' (h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))) ?_⟩
    simp only [bsg, Bool.false_eq_true, if_false]; nlinarith

theorem sh_model (hP : Good P) (hQ : Good P.dual) (sg : ∀ z, ∀ s : Bool, ∃ A, z ∈ P.St A ∧ ∀ a ∈ A, P.psi z a = 0 → 0 ≤ bsg s * P.im A z a) : Sh (Us hP) (Us hQ) (Dg hP) where
  D1 x := by
    obtain ⟨A, h⟩ := st_ex P x
    obtain ⟨h1, h2⟩ := Dg_star hP one_pos h
    exact hP.un A _ h1 _ h fun a ha => by rw [(h2 a ha).1, (h2 a ha).2]; simp
  Dm c c' hc hc' x := by
    obtain ⟨A, h⟩ := st_ex P x
    obtain ⟨h1, h2⟩ := Dg_star hP hc' h
    obtain ⟨h3, h4⟩ := Dg_star hP hc h1
    obtain ⟨h5, h6⟩ := Dg_star hP (mul_pos hc hc') h
    refine hP.un A _ h3 _ h5 fun a ha => ?_
    rw [(h4 a ha).1, (h4 a ha).2, (h6 a ha).1, (h6 a ha).2, (h2 a ha).1, (h2 a ha).2]
    exact ⟨by rw [div_div, mul_comm], by ring⟩
  U0 := Us_zero hP
  Ua := Us_add hP
  L0 := Us_zero hQ
  La := Us_add hQ
  UD c hc s x := UD hP hc s x
  LD c hc s x := by
    rw [← Dg_dual hP hQ hc, ← Dg_dual hP hQ hc, UD hQ (inv_pos.2 hc)]; congr 2; field_simp
  sm x := by
    obtain ⟨δ, hδ, hδ2, hd⟩ := margin sg x
    refine ⟨δ, hδ, fun α μ hα hμ => ?_⟩
    obtain ⟨A, h, hm⟩ := hd α
    have hk := hm α hα (mul_self_nonneg α) (fun h => h)
    have h1 : |α * μ| < 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg μ]
    have hc : 0 < 1 + α * μ := by linarith [(abs_lt.1 h1).1]
    unfold Gr
    set c := 1 + α * μ with hcd
    obtain ⟨a1, a2⟩ := Ls_star hP hQ h α fun a ha => by linarith [hk a ha, P.psi0 x a]
    obtain ⟨b1, b2⟩ := Us_star hP μ a1
    obtain ⟨c1, c2⟩ := Us_star hP (μ / c) h
    obtain ⟨d1, d2⟩ := Dg_star hP hc c1
    have key : ∀ a ∈ A, P.psi (Dg hP c (Us hP (μ / c) x)) a + α / c * P.im A (Dg hP c (Us hP (μ / c) x)) a = P.psi x a + α * P.im A x a := fun a ha => by
      rw [(d2 a ha).1, (d2 a ha).2, (c2 a ha).1, (c2 a ha).2]; field_simp; rw [hcd]; ring
    obtain ⟨e1, e2⟩ := Ls_star hP hQ d1 (α / c) fun a ha => by rw [key a ha]; linarith [hk a ha, P.psi0 x a]
    refine hP.un A _ b1 _ e1 fun a ha => ?_
    rw [(b2 a ha).1, (b2 a ha).2, (e2 a ha).1, (e2 a ha).2, key a ha, (a2 a ha).1, (a2 a ha).2, (d2 a ha).2, (c2 a ha).2]
    exact ⟨rfl, by field_simp; rw [hcd]; ring⟩
  sm' x := by
    obtain ⟨δ, hδ, hδ2, hd⟩ := margin sg x
    refine ⟨δ, hδ, fun α μ hα hμ => ?_⟩
    obtain ⟨A, h, hm⟩ := hd μ
    have hk := hm μ hμ (mul_self_nonneg μ) (fun h => h)
    have h1 : |α * μ| < 1 / 2 := by rw [abs_mul]; nlinarith [abs_nonneg α, abs_nonneg μ]
    have hc : 1 / 2 < 1 + α * μ := by linarith [(abs_lt.1 h1).1]
    have hc0 : 0 < 1 + α * μ := by linarith
    unfold Gr
    set c := 1 + α * μ with hcd
    have hn : ∀ a ∈ A, 0 ≤ c * P.psi x a + μ * P.im A x a := fun a ha => by nlinarith [hk a ha, P.psi0 x a]
    obtain ⟨a1, a2⟩ := Us_star hP α h
    have k1 : ∀ a ∈ A, P.psi (Us hP α x) a + μ * P.im A (Us hP α x) a = c * P.psi x a + μ * P.im A x a := fun a ha => by rw [(a2 a ha).1, (a2 a ha).2, hcd]; ring
    obtain ⟨b1, b2⟩ := Ls_star hP hQ a1 μ fun a ha => by rw [k1 a ha]; exact hn a ha
    have k2 : ∀ a ∈ A, P.psi x a + μ / c * P.im A x a = (c * P.psi x a + μ * P.im A x a) / c := fun a ha => by field_simp
    obtain ⟨c1, c2⟩ := Ls_star hP hQ h (μ / c) fun a ha => by rw [k2 a ha]; exact div_nonneg (hn a ha) hc0.le
    obtain ⟨d1, d2⟩ := Dg_star hP (inv_pos.2 hc0) c1
    obtain ⟨e1, e2⟩ := Us_star hP (α / c) d1
    refine hP.un A _ b1 _ e1 fun a ha => ?_
    rw [(b2 a ha).1, (b2 a ha).2, (e2 a ha).1, (e2 a ha).2, k1 a ha, (d2 a ha).1, (d2 a ha).2, (c2 a ha).1, (c2 a ha).2, (a2 a ha).2]
    exact ⟨by field_simp, by field_simp; rw [hcd]; ring⟩

theorem atnp {T : ℝ} (h : T ≤ 0) : Real.arctan T ≤ 0 := by have := Real.arctan_nonneg.2 (neg_nonneg.2 h); rw [Real.arctan_neg] at this; linarith

theorem rot_model (hP : Good P) (hQ : Good P.dual) (sg : ∀ z, ∀ s : Bool, ∃ A, z ∈ P.St A ∧ ∀ a ∈ A, P.psi z a = 0 → 0 ≤ bsg s * P.im A z a)
    (R : ℝ → E → E) (R0 : ∀ x, R 0 x = x) (Ra : ∀ s t x, R (s + t) x = R s (R t x)) (Rc : ∀ x, Continuous fun t => R t x)
    (star : ∀ (t : ℝ) A z, |t| < Real.pi / 2 → z ∈ P.St A → (∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ A, 0 ≤ Real.cos (u * t) * P.psi z a - Real.sin (u * t) * P.im A z a) →
      R t z ∈ P.St A ∧ ∀ a ∈ A, P.psi (R t z) a = Real.cos t * P.psi z a - Real.sin t * P.im A z a ∧ P.im A (R t z) a = Real.cos t * P.im A z a + Real.sin t * P.psi z a)
    (z : E) (T : ℝ) : R (2 * Real.arctan T) z = Us hQ (-T) (Us hP (2 * T / (1 + T ^ 2)) (Us hQ (-T) z)) := by
  refine (sh_model hP hQ sg).main R R0 Ra Rc (Us_cont hP) (Us_cont hQ) (fun x => ?_) z T
  obtain ⟨δ, hδ, hδ2, hd⟩ := margin sg x
  refine ⟨δ / 4, by positivity, fun T hT => ?_⟩
  obtain ⟨A, h, hm⟩ := hd (-T)
  have hat : |Real.arctan T| ≤ |T| := by
    rcases le_total 0 T with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.arctan_nonneg.2 h0)]; exact Real.arctan_le_self h0
    · rw [abs_of_nonpos h0, abs_of_nonpos (atnp h0), ← Real.arctan_neg]; exact Real.arctan_le_self (by linarith)
  have ht : |2 * Real.arctan T| ≤ 2 * |T| := by rw [abs_mul, abs_two]; linarith
  have hn := (by positivity : (1 + T ^ 2) ≠ 0)
  have hc2 : Real.cos (Real.arctan T) ^ 2 = 1 / (1 + T ^ 2) := Real.cos_sq_arctan T
  have hs1 : Real.sin (Real.arctan T) = T * Real.cos (Real.arctan T) := by
    rw [← Real.tan_mul_cos (Real.cos_arctan_pos T).ne', Real.tan_arctan]
  have hcos : Real.cos (2 * Real.arctan T) = (1 - T ^ 2) / (1 + T ^ 2) := by rw [Real.cos_two_mul, hc2]; field_simp; ring
  have hsin : Real.sin (2 * Real.arctan T) = 2 * T / (1 + T ^ 2) := by rw [Real.sin_two_mul, hs1, show 2 * (T * Real.cos (Real.arctan T)) * Real.cos (Real.arctan T) = 2 * T * Real.cos (Real.arctan T) ^ 2 by ring, hc2]; ring
  have hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ A, 0 ≤ Real.cos (u * (2 * Real.arctan T)) * P.psi x a - Real.sin (u * (2 * Real.arctan T)) * P.im A x a := fun u hu a ha => by
    have h1 : |u * (2 * Real.arctan T)| ≤ 2 * |T| := by rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [hu.2, abs_nonneg (2 * Real.arctan T)]
    have h2 : 1 / 2 ≤ Real.cos (u * (2 * Real.arctan T)) := by
      have := Real.one_sub_sq_div_two_le_cos (x := u * (2 * Real.arctan T))
      have h3 : (u * (2 * Real.arctan T)) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u * (2 * Real.arctan T))]
      linarith
    have h3 : |-Real.sin (u * (2 * Real.arctan T))| < δ := by rw [abs_neg]; exact (Real.abs_sin_le_abs).trans_lt (by linarith)
    have h4 : 0 ≤ -T * -Real.sin (u * (2 * Real.arctan T)) := by
      rw [neg_mul_neg]
      have b1 := (abs_le.1 h1)
      have hpi := Real.pi_gt_three
      have hT1 : 2 * |T| < 1 := by linarith
      rcases le_total 0 T with h0 | h0
      · exact mul_nonneg h0 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hu.1 (mul_nonneg two_pos.le (Real.arctan_nonneg.2 h0))) (by linarith))
      · exact mul_nonneg_of_nonpos_of_nonpos h0 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos hu.1 (mul_nonpos_of_nonneg_of_nonpos two_pos.le (atnp h0))) (by linarith))
    have h5 := hm _ h3 h4 (fun h => by rw [neg_eq_zero.1 h]; simp) a ha
    nlinarith [P.psi0 x a]
  obtain ⟨a1, a2⟩ := star _ A x (by have := Real.pi_gt_three; linarith) h hpos
  have hk := hm (-T) (by rw [abs_neg]; linarith) (mul_self_nonneg _) (fun h => h)
  have h1 := hpos 1 ⟨zero_le_one, le_rfl⟩
  rw [one_mul, hcos, hsin] at h1
  rw [hcos, hsin] at a2
  obtain ⟨b1, b2⟩ := Ls_star hP hQ h (-T) fun a ha => by linarith [hk a ha, P.psi0 x a]
  obtain ⟨c1, c2⟩ := Us_star hP (2 * T / (1 + T ^ 2)) b1
  have key : ∀ a ∈ A, P.psi (Us hP (2 * T / (1 + T ^ 2)) (Us hQ (-T) x)) a + -T * P.im A (Us hP (2 * T / (1 + T ^ 2)) (Us hQ (-T) x)) a =
      (1 - T ^ 2) / (1 + T ^ 2) * P.psi x a - 2 * T / (1 + T ^ 2) * P.im A x a := fun a ha => by
    rw [(c2 a ha).1, (c2 a ha).2, (b2 a ha).1, (b2 a ha).2]; field_simp; ring
  obtain ⟨d1, d2⟩ := Ls_star hP hQ c1 (-T) fun a ha => by rw [key a ha]; exact h1 a ha
  refine hP.un A _ a1 _ d1 fun a ha => ?_
  rw [(a2 a ha).1, (a2 a ha).2, (d2 a ha).1, (d2 a ha).2, key a ha, (c2 a ha).2, (b2 a ha).1, (b2 a ha).2]
  exact ⟨rfl, by field_simp; ring⟩
end Model

/-! ## 3. The printed rotation -/
section Final
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **the shears** `σ'_t`: `Q^A(σ'_t z) = Q^A(z) + i t Re Q^A(z)` on `St(A)`, for each facet `A` at `z` -/
structure IsShearR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (S : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) : Prop where
  star : ∀ (t : ℝ) A z, z ∈ Stc χ st m A → S t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (S t z) a = QU χ st m A z a + Complex.I * t * (QU χ st m A z a).re
  zero : ∀ z, S 0 z = z
  add : ∀ s t z, S (s + t) z = S s (S t z)
  cont : Continuous fun p : ℝ × ((B →₀ ℝ) × (B →₀ ℝ)) => S p.1 p.2

/-- **The rotation is the printed product of shears.** Hand proof and fidelity: the head of the file. -/
theorem shear_product {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    -- there is exactly one family `σ'` of homeomorphisms with the printed property, and it is a continuous one-parameter group
    ∃ S : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsShearR cs χ st m S ∧
      (∀ S' : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) → ((B →₀ ℝ) × (B →₀ ℝ)), (∀ (t : ℝ) A z, z ∈ Stc χ st m A → S' t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (S' t z) a = QU χ st m A z a + Complex.I * t * (QU χ st m A z a).re) → ∀ t z, S' t z = S t z) ∧
      -- `σ_t = ζ⁻¹ σ'_(-t) ζ`, again homeomorphisms, with `Q_(B)(σ_t z) = Q_(B)(z) + t Im Q_(B)(z)`
      ∃ Sd : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), (∀ t z, ze χ m (Sd t z) = S (-t) (ze χ m z)) ∧ Function.Injective (ze χ m : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) ∧
        (∀ (t : ℝ) A' z, z ∈ Std χ st m A' → Sd t z ∈ Std χ st m A' ∧ ∀ b ∈ A', QL χ st m A' (Sd t z) b = QL χ st m A' z b + t * (QL χ st m A' z b).im) ∧
        -- and `ϱ_t = σ_(-tan(t/2)) σ'_(sin t) σ_(-tan(t/2))` for `|t| < π`, for the group of rotations `ϱ` of the fan
        ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ t : ℝ, |t| < Real.pi → ∀ z,
          ro t z = Sd (-Real.tan (t / 2)) (S (Real.sin t) (Sd (-Real.tan (t / 2)) z)) := by
  obtain ⟨ro, hR, hu⟩ := rotation cs hM χ m hm2 st hst
  have f2 := flat2 hM χ hm2 hst
  have f5 := flat5 hM χ hm2 hst
  let P := MP hM χ hm2 hst
  have hP : Good P := good_of (fun i => (f2.2.1 i).1) fun i => (f2.2.1 i).2
  have hQ : Good P.dual := good_of (fun i => (f2.2.1 i).2) fun i => (f2.2.1 i).1
  have eS : ∀ A, Stc χ st m A = P.St A := fun A => Stc_eq hM χ hm2 hst A
  have eD : ∀ A, Std χ st m A = P.dual.St A := fun A => Std_eq hM χ hm2 hst A
  have eQ : ∀ A z a, QU χ st m A z a = P.psi z a + Complex.I * P.im A z a := fun A z a => QU_eq hM χ hm2 hst A z a
  have eL : ∀ A z b, QL χ st m A z b = (P.re A z b : ℝ) + Complex.I * (P.phi z b : ℝ) := fun A z b => QL_eq hM χ hm2 hst A z b
  have ere : ∀ A z a, (QU χ st m A z a).re = P.psi z a := fun A z a => by rw [eQ]; simp
  have eim : ∀ A z a, (QU χ st m A z a).im = P.im A z a := fun A z a => by rw [eQ]; simp
  have cj : ∀ z, cjL B (cjL B z) = z := fun z => by have := hR.conj 0 z; rwa [hR.zero, neg_zero, hR.zero] at this
  have sg : ∀ z, ∀ s : Bool, ∃ A, z ∈ P.St A ∧ ∀ a ∈ A, P.psi z a = 0 → 0 ≤ bsg s * P.im A z a := fun z s => by
    cases s
    · obtain ⟨⟨A, h, hA⟩, -⟩ := tilt cs hM χ m hm2 st hst ro hR (cjL B z)
      obtain ⟨h1, h2⟩ := f5.2.2.2 _ A h
      rw [cj] at h1 h2
      refine ⟨_, eS _ ▸ h1, fun x hx h0 => ?_⟩
      rw [img_eq, Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have h3 := h2 a ha
      have h4 := congrArg Complex.re h3
      have h5 := congrArg Complex.im h3
      rw [ere, Complex.conj_re, QU_re'] at h4
      rw [eim, Complex.conj_im] at h5
      rw [h5]
      have := hA a ha (h4.symm.trans h0)
      simp only [bsg, Bool.false_eq_true, if_false]; linarith
    · obtain ⟨⟨A, h, hA⟩, -⟩ := tilt cs hM χ m hm2 st hst ro hR z
      refine ⟨A, eS _ ▸ h, fun a ha h0 => ?_⟩
      have := hA a ha h0
      rw [eim] at this
      simpa [bsg] using this
  let S : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)) := fun t =>
    { toFun := Us hP t, invFun := Us hP (-t), left_inv := fun z => by rw [Us_add, neg_add_cancel, Us_zero], right_inv := fun z => by rw [Us_add, add_neg_cancel, Us_zero]
      continuous_toFun := (Us_cont hP).comp (continuous_const.prodMk continuous_id), continuous_invFun := (Us_cont hP).comp (continuous_const.prodMk continuous_id) }
  let Sd : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)) := fun t =>
    { toFun := Us hQ t, invFun := Us hQ (-t), left_inv := fun z => by rw [Us_add, neg_add_cancel, Us_zero], right_inv := fun z => by rw [Us_add, add_neg_cancel, Us_zero]
      continuous_toFun := (Us_cont hQ).comp (continuous_const.prodMk continuous_id), continuous_invFun := (Us_cont hQ).comp (continuous_const.prodMk continuous_id) }
  have hS : ∀ (t : ℝ) A z, z ∈ Stc χ st m A → Us hP t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (Us hP t z) a = QU χ st m A z a + Complex.I * t * (QU χ st m A z a).re := fun t A z hz => by
    rw [eS] at hz ⊢
    obtain ⟨h1, h2⟩ := Us_star hP t hz
    exact ⟨h1, fun a ha => by rw [ere, eQ, eQ, (h2 a ha).1, (h2 a ha).2]; push_cast; ring⟩
  have uS : ∀ A, ∀ x ∈ Stc χ st m A, ∀ y ∈ Stc χ st m A, (∀ a ∈ A, QU χ st m A x a = QU χ st m A y a) → x = y := fun A x hx y hy h =>
    hP.un A x (eS A ▸ hx) y (eS A ▸ hy) fun a ha => ⟨by rw [← ere A, h a ha, ere], by rw [← eim, h a ha, eim]⟩
  have hSd : ∀ (t : ℝ) A' z, z ∈ Std χ st m A' → Us hQ t z ∈ Std χ st m A' ∧ ∀ b ∈ A', QL χ st m A' (Us hQ t z) b = QL χ st m A' z b + t * (QL χ st m A' z b).im := fun t A' z hz => by
    rw [eD] at hz ⊢
    obtain ⟨h1, h2⟩ := Us_star hQ t hz
    refine ⟨h1, fun b hb => ?_⟩
    have h3 : P.phi (Us hQ t z) b = P.phi z b := (h2 b hb).1
    have h4 : P.re A' (Us hQ t z) b = P.re A' z b + t * P.phi z b := (h2 b hb).2
    have h5 : (QL χ st m A' z b).im = P.phi z b := by rw [eL]; simp
    rw [h5, eL, eL, h3, h4]; push_cast; ring
  refine ⟨S, ⟨hS, Us_zero hP, fun s t z => (Us_add hP s t z).symm, Us_cont hP⟩, fun S' h' t z => ?_, Sd, fun t z => ?_, ?_, hSd, fun ro' hR' t ht z => ?_⟩
  · obtain ⟨A, hA⟩ := st_ex P z
    rw [← eS] at hA
    obtain ⟨h1, h2⟩ := h' t A z hA
    obtain ⟨h3, h4⟩ := hS t A z hA
    exact uS A _ h1 _ h3 fun a ha => (h2 a ha).trans (h4 a ha).symm
  · obtain ⟨A', hA⟩ := st_ex P.dual z
    rw [← eD] at hA
    obtain ⟨h1, h2⟩ := hSd t A' z hA
    obtain ⟨h3, h4⟩ := f5.2.2.1 z A' hA
    obtain ⟨h5, h6⟩ := f5.2.2.1 _ A' h1
    obtain ⟨h7, h8⟩ := hS (-t) _ _ h3
    refine uS _ _ h5 _ h7 fun x hx => ?_
    have hx' := hx
    rw [img_eq, Finset.mem_image] at hx'
    obtain ⟨b, hb, rfl⟩ := hx'
    have h9 : (-Complex.I * QL χ st m A' z b).re = (QL χ st m A' z b).im := by simp
    refine Eq.trans ?_ (h8 _ hx).symm
    refine (h6 b hb).trans ?_
    rw [h2 b hb, h4 b hb, h9]; push_cast; ring
  · intro x y h
    rw [← hR.zeta, ← hR.zeta] at h
    exact (ro (Real.pi / 2)).injective h
  · have key := rot_model hP hQ sg (fun t => ro' t) hR'.zero hR'.add (fun x => hR'.cont.comp (continuous_id.prodMk continuous_const)) (fun t A z ht hz h => by
      rw [← eS] at hz ⊢
      have ex : ∀ (θ : ℝ) (w : ℂ), Complex.exp ((θ : ℂ) * Complex.I) * w = ((Real.cos θ * w.re - Real.sin θ * w.im : ℝ) : ℂ) + Complex.I * (Real.cos θ * w.im + Real.sin θ * w.re : ℝ) := fun θ w => by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        apply Complex.ext <;> simp
      obtain ⟨h1, h2⟩ := hR'.star t A z ht hz fun s hs a ha => by
        rw [ex, ere, eim]; have := h s hs a ha
        rw [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]; exact this
      refine ⟨h1, fun a ha => ?_⟩
      have h3 := h2 a ha
      rw [ex, ere, eim] at h3
      constructor
      · rw [← ere A, h3, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero, add_zero]
      · rw [← eim, h3, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]) z (Real.tan (t / 2))
    obtain ⟨t1, t2⟩ := abs_lt.1 ht
    have hat : Real.arctan (Real.tan (t / 2)) = t / 2 := Real.arctan_tan (by linarith) (by linarith)
    have hc : Real.cos (t / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hs : 2 * Real.tan (t / 2) / (1 + Real.tan (t / 2) ^ 2) = Real.sin t := by
      have h1 : 1 + Real.tan (t / 2) ^ 2 = 1 / Real.cos (t / 2) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]; field_simp; linarith [Real.sin_sq_add_cos_sq (t / 2)]
      conv_rhs => rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
      rw [h1, Real.tan_eq_sin_div_cos]; field_simp
    rw [hat, hs, show 2 * (t / 2) = t by ring] at key
    exact key
end Final
end MilnorFibres.ShearProduct
#print axioms MilnorFibres.ShearProduct.shear_product
