/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.MovingPaths

@[expose] public section

/-!
# Lemma 8.3: flat functions as integrals

HAND PROOF

**Statement.** Let `m ≥ 1`. (1) (`integrals_A`) Let `𝔖_N` act on `V = {∑ x_k = 0}`, the type `A_{N-1}`. If `δ` is a path between two of the `x_k` that avoids the others, moving with `x`, then `F(x) = ∫_δ P_x(t)^(m/2) dt`, `P_x(t) = ∏ (t - x_k)`, is a flat function of level `m`.
(2) Let `W` be of type `D_n`, `n ≥ 2`, and `φ_x(p) = p^(-2m) ∏ (p² - x_k²)^m`, `g_x = φ_x^(1/2)`. If `δ` is a path between two of the `±x_k` in `ℂ \ {0}` that avoids the others (`integrals_D`), or a loop in `ℂ \ {0, ±x_1, …, ±x_n}` on which `g_x` is one-valued (`integrals_loop`), then `F(x) = ∫_δ g_x(p) dp` is a flat function of level `m`.

**Proof.** Let `w_k = ∂_k F`. In (1) `w_k = -(m/2) ∫ P^(m/2)/(t - x_k) dt` and, for `k ≠ l`, `∂_l w_k = (m²/4) ∫ P^(m/2)/((t - x_k)(t - x_l)) dt = -(m/2)(w_k - w_l)/(x_k - x_l)`. By translation `∑_l ∂_l F = 0`. As `F` is homogeneous of degree `κ = mN/2 + 1`, `F = ⟨x, w⟩/κ`.
In (2) `w_k = -m x_k ∫ g_x/(p² - x_k²) dp`, and `∂_l w_k = (m/2)((w_k + w_l)/(x_k + x_l) - (w_k - w_l)/(x_k - x_l))`, and `F` is homogeneous of degree `κ = m(n-1) + 1`.
For the differentiation under the integral take at each `x₁` the motion `δ + τ(s)(x - x₁)`, where `τ` is the coordinate of the first end near `s = 0` and that of the second end near `s = 1`, for a path with positive speed at its ends. The integrals along two motions of a path are equal near `x₁`, also after a change of the path near its ends, by
the comparison of near paths. Being a flat function is a local property.

FIDELITY STATEMENT

**The Lean statements and the text.**
* "Moving with `x`" is `Motion`: on an open set `U` of regular points there is for each `x` a path `Δ x` with a branch `G x` of the root along it, and both are continuous in `(s, x)`. The ends of `Δ x` are the two points of the text for each `x ∈ U`. Every such motion is allowed. That a path has such a motion near each regular point is proved in the
  lemmas on which this file builds (for paths with positive speed at the ends if `m = 1`).
* `IsPath` says that a path is continuous on `[0,1]` and piecewise continuously differentiable with a bounded derivative, that it avoids the pole, and that it has no zero of the function in its interior. `val δ g 0 1` is the integral of `g` along `δ`.
* `IsFlatFn` is the definition of a flat function: `F = ⟨x, w⟩/κ` and `dF = ⟨w, dx⟩` for a solution `w` of the system `dw = Ω w` of level `m`; `IsFlA` and `IsFl` are the systems of the types `A` and `D` in the coordinates of `ℂ^N` and `ℂ^n`.
* The type `A` is on `ℂ^N`. The last clause says that the derivative of `F` in the direction `(1, …, 1)` is `0`. So `w` is in the space `∑ w_k = 0`, and `F` is a function on `V_ℂ`.
* The two ends of a path can be the same point.

READER VERDICTS

* `integrals_A` (Lemma 8.3)
  AI reader verdict: SAME as the printed Lemma 8.3: part (1), stated on C^N with derivative 0 along (1,...,1); moving the path by a translation gives the statement on sum x_k = 0; constant 1 + mN/2 as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `integrals_D` (Lemma 8.3)
  AI reader verdict: SAME as the printed Lemma 8.3: part (2) for paths between two of the points +-x_k that avoid 0; constant 1 + m(n-1) as printed; x_i, x_j not 0 follows from the printed "in C minus 0". The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `integrals_loop` (Lemma 8.3)
  AI reader verdict: SAME as the printed Lemma 8.3: part (2) for loops that avoid 0 and all +-x_k and on which the root returns to its value; the base point may move with x. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.FlatIntegrals
open Complex Set MeasureTheory Filter Topology Metric
open PLZ1 (IsPath val phi pole)
open PLZ1I PathIntegrals MovingPaths

/-- `(Δ x, G x)`, `x ∈ U`, is a path with a branch of the square root of `φ x` along it, and it moves continuously with `x` -/
structure Motion {n : ℕ} (φ : (Fin n → ℂ) → ℂ → ℂ) (Pole : Set ℂ) (U : Set (Fin n → ℂ)) (Δ G : (Fin n → ℂ) → ℝ → ℂ) : Prop where
  Δc : ContinuousOn (fun q : ℝ × (Fin n → ℂ) => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)
  Gc : ContinuousOn (fun q : ℝ × (Fin n → ℂ) => G q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)
  path : ∀ x ∈ U, IsPath (φ x) Pole (Δ x) (G x) 0 1

/-- being a flat function is a local property -/
theorem glue {n : ℕ} {Om : (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → Fin n → ℂ} {κ : ℂ} {F : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (h : ∀ x₁ ∈ U, ∃ (U' : Set (Fin n → ℂ)) (F' : (Fin n → ℂ) → ℂ), IsOpen U' ∧ x₁ ∈ U' ∧
      IsFlatFn (fun w U => ∀ z ∈ U, ∀ k, ∃ D : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun z => w z k) D z ∧ ∀ ξ, D ξ = Om z ξ (w z) k) κ F' U' ∧ F =ᶠ[𝓝 x₁] F') :
    IsFlatFn (fun w U => ∀ z ∈ U, ∀ k, ∃ D : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun z => w z k) D z ∧ ∀ ξ, D ξ = Om z ξ (w z) k) κ F U := by
  classical
  let w : (Fin n → ℂ) → (Fin n → ℂ) := fun x k => fderiv ℂ F x (_root_.Pi.single k 1)
  have key : ∀ x₁ ∈ U, ∃ w' : (Fin n → ℂ) → (Fin n → ℂ), (∀ᶠ x in 𝓝 x₁, w x = w' x) ∧ (∀ k, ∃ D : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun z => w' z k) D x₁ ∧ ∀ ξ, D ξ = Om x₁ ξ (w' x₁) k) ∧
      (∃ L : (Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt F L x₁ ∧ ∀ ξ, L ξ = ∑ k, w' x₁ k * ξ k) ∧ F x₁ = (∑ k, x₁ k * w' x₁ k) / κ := fun x₁ hx => by
    obtain ⟨U', F', hU', hx', ⟨w', h1, h2, h3⟩, h4⟩ := h x₁ hx
    refine ⟨w', ?_, h1 x₁ hx', ?_, by rw [h4.self_of_nhds]; exact h3 x₁ hx'⟩
    · filter_upwards [hU'.mem_nhds hx', eventually_eventually_nhds.2 h4] with x a1 a2
      obtain ⟨L, b1, b2⟩ := h2 x a1
      funext k
      change fderiv ℂ F x _ = _
      rw [(b1.congr_of_eventuallyEq a2).fderiv, b2, Finset.sum_eq_single k (fun l _ hl => by rw [_root_.Pi.single_eq_of_ne hl, mul_zero]) (fun hk => absurd (Finset.mem_univ k) hk), _root_.Pi.single_eq_same, mul_one]
    · obtain ⟨L, b1, b2⟩ := h2 x₁ hx'
      exact ⟨L, b1.congr_of_eventuallyEq h4, b2⟩
  refine ⟨w, fun x hx k => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w', h1, h2, -, -⟩ := key x hx
    obtain ⟨D, d1, d2⟩ := h2 k
    refine ⟨D, d1.congr_of_eventuallyEq (h1.mono fun z hz => congrFun hz k), ?_⟩
    rw [h1.self_of_nhds]; exact d2
  · obtain ⟨w', h1, -, h3, -⟩ := key x hx
    rw [h1.self_of_nhds]; exact h3
  · obtain ⟨w', h1, -, -, h4⟩ := key x hx
    rw [h1.self_of_nhds]; exact h4

/-! ## Type `A` -/

theorem PA_ph {N m : ℕ} (x : Fin N → ℂ) (p : ℂ) : PA N m x p = ph (fun _ : Fin N => (m : ℤ)) x p := by
  unfold PA ph; rw [← Finset.prod_pow]; simp

theorem fam_A {N m : ℕ} {U : Set (Fin N → ℂ)} {Δ G : (Fin N → ℂ) → ℝ → ℂ} (h1 : ContinuousOn (fun q : ℝ × (Fin N → ℂ) => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U))
    (h2 : ContinuousOn (fun q : ℝ × (Fin N → ℂ) => G q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)) (h3 : ∀ x ∈ U, IsPath (PA N m x) ∅ (Δ x) (G x) 0 1) : Fam (fun _ : Fin N => (m : ℤ)) (fun x => x) U Δ G :=
  ⟨h1, h2, fun x hx => congr_path (h3 x hx) (fun τ _ => PA_ph x _) fun _ _ => by simp⟩

/-- **Lemma 8.3, part (1).** -/
theorem integrals_A {N m : ℕ} (hm : 1 ≤ m) {U : Set (Fin N → ℂ)} (hU : IsOpen U) (hR : U ⊆ ANPOS.RegA N) {Δ G : (Fin N → ℂ) → ℝ → ℂ} (M : Motion (PA N m) ∅ U Δ G)
    (i j : Fin N) (en : ∀ x ∈ U, Δ x 0 = x i ∧ Δ x 1 = x j) :
    IsFlatFn (ANPOS.IsFlA 1 m) (1 + m * N / 2) (fun x => val (Δ x) (G x) 0 1) U ∧
      ∀ x ∈ U, ∀ L : (Fin N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun x => val (Δ x) (G x) 0 1) L x → L (fun _ => 1) = 0 := by
  have loc : ∀ x₁ ∈ U, ∃ (U' : Set (Fin N → ℂ)) (F' : (Fin N → ℂ) → ℂ), IsOpen U' ∧ x₁ ∈ U' ∧ IsFlatFn (ANPOS.IsFlA 1 m) (1 + m * N / 2) F' U' ∧ (fun x => val (Δ x) (G x) 0 1) =ᶠ[𝓝 x₁] F' ∧
      ∀ x ∈ U', ∀ L : (Fin N → ℂ) →L[ℂ] ℂ, HasFDerivAt F' L x → L (fun _ => 1) = 0 := fun x₁ hx => by
    have F := fam_A M.Δc M.Gc M.path
    have hne : ∀ a ν, ν ≠ a → x₁ ν ≠ x₁ a := fun a ν h => sub_ne_zero.1 (hR hx a ν (Ne.symm h))
    have he : ∀ ν : Fin N, ((fun _ => (m : ℤ)) ν) ≠ 0 := fun _ => by simp; omega
    obtain ⟨r, s₀, s₁, δ', g', hr, h0, h01, h1, sp, P, e0, e1, ag, ag', d0, d1, C, hC, hs⟩ :=
      nice (fun _ : Fin N => (m : ℤ)) hm (i := i) (j := j) rfl rfl (fun ν => ⟨hne i ν, hne j ν⟩) (F.path x₁ hx) (en x₁ hx).1 (en x₁ hx).2 he
    obtain ⟨U', Δ', G', hU', hx', -, mv, en', fl, tr⟩ := PL_integrals_A hm x₁ (hR hx) δ' g' (congr_path P (fun τ _ => (PA_ph x₁ _).symm) fun _ _ => by simp) i j e0 e1 fun _ => ⟨C, hC, hs⟩
    have F' := fam_A mv.Δc mv.Gc mv.path
    refine ⟨U', _, hU', hx', fl, ?_, tr⟩
    exact fam_path he continuousAt_id (hU.mem_nhds hx) (hU'.mem_nhds hx') F F' hm rfl rfl en en' h0 h01 h1 (by rw [mv.start.1]; exact ag) (by rw [mv.start.2]; exact ag') hr sp
      (by rw [mv.start.1]; exact d0) (by rw [mv.start.1]; exact d1)
  constructor
  · refine glue (Om := fun z ξ v k => 1 * ANPOS.OmA m z ξ v k) fun x₁ hx => ?_
    obtain ⟨U', F', a1, a2, a3, a4, -⟩ := loc x₁ hx
    exact ⟨U', F', a1, a2, a3, a4⟩
  · intro x hx L hL
    obtain ⟨U', F', a1, a2, a3, a4, a5⟩ := loc x hx
    exact a5 x a2 L (hL.congr_of_eventuallyEq a4.symm)

/-! ## Type `D` -/

theorem fam_D {n m : ℕ} {U : Set (Fin n → ℂ)} {Δ G : (Fin n → ℂ) → ℝ → ℂ} (h1 : ContinuousOn (fun q : ℝ × (Fin n → ℂ) => Δ q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U))
    (h2 : ContinuousOn (fun q : ℝ × (Fin n → ℂ) => G q.2 q.1) (Icc (0:ℝ) 1 ×ˢ U)) (h3 : ∀ x ∈ U, IsPath (phi m x) {0} (Δ x) (G x) 0 1) : Fam (eD n m) (fun x => YD n x) U Δ G :=
  ⟨h1, h2, fun x hx => congr_path (h3 x hx) (fun τ hτ => phi_prod m x ((h3 x hx).pole τ hτ)) fun _ _ => by simp⟩

theorem eD_ne {n m : ℕ} (hm : 1 ≤ m) (ν : Option (Fin n × Bool)) : eD n m ν ≠ 0 := by
  rcases ν with _ | q <;> simp [eD] <;> omega

/-- the points `±x_a`, not `0`, are different from the other points -/
theorem inj_D {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ DNPOS.RegS n) (a : Fin n) (b : Bool) (hab : sg b * x a ≠ 0) (ν : Option (Fin n × Bool)) (hν : ν ≠ some (a, b)) : YD n x ν ≠ YD n x (some (a, b)) := by
  intro h
  have sq : ∀ b, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp [sg]
  rcases ν with _ | ⟨k, c⟩
  · rw [YD_none, YD_some] at h; exact hab h.symm
  · rw [YD_some, YD_some] at h
    by_cases hk : k = a
    · subst hk
      have hbc : c ≠ b := fun h => hν (by rw [h])
      have h2 : sg c = sg b := mul_right_cancel₀ (right_ne_zero_of_mul hab) h
      cases b <;> cases c <;> simp [sg] at h2 hbc <;> norm_num [Complex.ext_iff] at h2
    · obtain ⟨a1, a2⟩ := hx a k (Ne.symm hk)
      simp only at h
      rcases sq c with h3 | h3 <;> rcases sq b with h4 | h4 <;> rw [h3, h4] at h
      · exact a1 (by linear_combination h)
      · exact a2 (by linear_combination h)
      · exact a2 (by linear_combination -h)
      · exact a1 (by linear_combination -h)

/-- **Lemma 8.3, part (2), paths.** -/
theorem integrals_D {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hR : U ⊆ DNPOS.RegS n) {Δ G : (Fin n → ℂ) → ℝ → ℂ} (M : Motion (phi m) {0} U Δ G)
    (i j : Fin n) (σ ρ : Bool) (en : ∀ x ∈ U, Δ x 0 = sg σ * x i ∧ Δ x 1 = sg ρ * x j) :
    IsFlatFn (DNPOS.IsFl 1 m) (1 + m * (n - 1)) (fun x => val (Δ x) (G x) 0 1) U := by
  refine glue (Om := fun z ξ v k => 1 * DNPOS.OmD m z ξ v k) fun x₁ hx => ?_
  have F := fam_D M.Δc M.Gc M.path
  have n0 : sg σ * x₁ i ≠ 0 := fun h => (M.path x₁ hx).pole 0 (left_mem_Icc.2 zero_le_one) (by rw [(en x₁ hx).1, h]; rfl)
  have n1 : sg ρ * x₁ j ≠ 0 := fun h => (M.path x₁ hx).pole 1 (right_mem_Icc.2 zero_le_one) (by rw [(en x₁ hx).2, h]; rfl)
  have he := eD_ne (n := n) hm
  obtain ⟨r, s₀, s₁, δ', g', hr, h0, h01, h1, sp, P, e0, e1, ag, ag', d0, d1, C, hC, hs⟩ :=
    nice (eD n m) hm (i := some (i, σ)) (j := some (j, ρ)) rfl rfl (fun ν => ⟨inj_D (hR hx) i σ n0 ν, inj_D (hR hx) j ρ n1 ν⟩) (F.path x₁ hx) (en x₁ hx).1 (en x₁ hx).2 he
  have pz : ∀ τ ∈ Icc (0:ℝ) 1, δ' τ ≠ 0 := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h2
    · rw [e0, YD_some]; exact n0
    · rcases hτ.2.eq_or_lt with rfl | h3
      · rw [e1, YD_some]; exact n1
      · exact ph_free he (P.free τ ⟨h2, h3⟩) none
  obtain ⟨U', Δ', G', hU', hx', -, mv, en', fl⟩ := PL_integrals_D hn hm x₁ (hR hx) δ' g' (congr_path P (fun τ hτ => (phi_prod m x₁ (pz τ hτ)).symm) pz) i j σ ρ e0 e1 fun _ => ⟨C, hC, hs⟩
  have F' := fam_D mv.Δc mv.Gc mv.path
  refine ⟨U', _, hU', hx', fl, ?_⟩
  exact fam_path he (YD n).continuous.continuousAt (hU.mem_nhds hx) (hU'.mem_nhds hx') F F' hm (i := some (i, σ)) (j := some (j, ρ)) rfl rfl en en' h0 h01 h1 (by rw [mv.start.1]; exact ag)
    (by rw [mv.start.2]; exact ag') hr sp (by rw [mv.start.1]; exact d0) (by rw [mv.start.1]; exact d1)

/-- **Lemma 8.3, part (2), loops.** -/
theorem integrals_loop {n m : ℕ} (hn : 2 ≤ n) {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hR : U ⊆ DNPOS.RegS n) {Δ G : (Fin n → ℂ) → ℝ → ℂ} (M : Motion (phi m) {0} U Δ G)
    (en : ∀ x ∈ U, Δ x 0 = Δ x 1 ∧ G x 0 = G x 1) (av : ∀ x ∈ U, ∀ s ∈ Icc (0:ℝ) 1, ∀ k, Δ x s ≠ x k ∧ Δ x s ≠ -x k) :
    IsFlatFn (DNPOS.IsFl 1 m) (1 + m * (n - 1)) (fun x => val (Δ x) (G x) 0 1) U := by
  refine glue (Om := fun z ξ v k => 1 * DNPOS.OmD m z ξ v k) fun x₁ hx => ?_
  have F := fam_D M.Δc M.Gc M.path
  obtain ⟨U', Δ', G', hU', hx', -, mv, en', fl⟩ := PL_integrals_loop (m := m) hn x₁ (hR hx) (Δ x₁) (G x₁) (M.path x₁ hx) (en x₁ hx).1 (en x₁ hx).2 (av x₁ hx)
  have F' := fam_D mv.Δc mv.Gc mv.path
  refine ⟨U', _, hU', hx', fl, ?_⟩
  refine fam_loop (YD n).continuous.continuousAt (hU.mem_nhds hx) (hU'.mem_nhds hx') F F' en (fun x hx => ⟨(en' x hx).1, (en' x hx).2.1⟩) (fun s hs ν => ?_) mv.start.1 mv.start.2
  rcases ν with _ | ⟨k, b⟩
  · exact (M.path x₁ hx).pole s hs
  · rw [YD_some]; cases b
    · simpa [sg] using (av x₁ hx s hs k).2
    · simpa [sg] using (av x₁ hx s hs k).1

end MilnorFibres.FlatIntegrals
end
