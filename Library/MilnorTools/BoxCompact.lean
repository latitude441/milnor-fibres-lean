/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameIndep
public import Library.MilnorTools.MemClTube

@[expose] public section

/-!
# The flows of the field of a real form

HAND PROOF. Let `R` be a real form of the solutions on the regular points. The theorem
`unitProof_FLOW` gives the unique vector field `X` with `df(X) = conj f` for all `f ∈ R`, the
inequality `|(u, X(x))| ≤ k |(u, x)|` for all positive roots `u` (`BD`), and the complete flows of
all fields `α x / κ + β X`, `κ = (h + 2) / 2`. The flow moves the solutions by the matrices `exp (v
↦ α v + β conj v)` (`Moves`). The theorems `flow` and `flow1` are the parts that other files use.

(1) The field. A frame `Q` of `R` has an invertible derivative at a regular point, so there is one
vector with `dQ_i(X) = conj Q_i` for all `i` (`fld_iff`). It is smooth (`ext_smooth`), and it
commutes with the group by uniqueness (`fld_equiv`).

(2) Complete flows (`flow_ex`). Let a `C¹` field on an open set `U` have this property: the
solutions of each cut-off field that start in a compact set stay, for a bounded time, in one compact
subset of `U` (`NoEsc`). Then all solutions exist for all times and depend continuously on the
start: a cut-off that is 1 on that compact set gives a globally Lipschitz field, its solutions are
solutions of the given field, and solutions are unique. By `BD` and the Gronwall inequality
(`gron_two`) each `|(u, x)|` changes in a bounded time by a bounded factor. So the solutions stay in
a set `|(u, x)| ≤ M`, `|(u, x)| ≥ m > 0`, which is compact because the simple roots are coordinates
(`box_compact`, `noEsc`).

(3) The inequality on the real chamber. Let `N = ∑ (d_b p)²` for one function `p_j` of the edge
basis. By the system, `N` increases in each coordinate of the chamber (`N_mono`). Since `p_j = 0` on
its wall `j`, the derivatives of `p_j` along the wall tend to 0 there (`wall_grad`), and `|d_k p_j|
≤ const · y_j √N / d` for `k ≠ j` (`offdiag`). Now scale the coordinates in a set `I` of nodes on
which the operator `∑ (·, b) b`, over the roots `b` with support in `I`, is a multiple `λ` of 1. A
differential inequality gives that `N_j`, `j ∈ I`, decreases at least as `t^λ` (`step`), and by the
trace `λ |I|` is the number of these roots (`lev_tr`). An induction over the number of the
coordinates different from 1, with the level sets of the eigenvalues as the sets `I`, gives `∏ N_j ≤
K ∏ |b(y)|` on the box `0 < y_i ≤ 1` (`ratio`). The square of the Jacobian of the edge basis is a
constant times the same product (`det_low`). So after a scaling of the rows and columns the linear
system for `X` has bounded entries and a determinant that is bounded below, and the Cramer rule
gives the bound (`cram`, `real_bound`, `chamber`).

(4) From the real chamber to all regular points (`bd`). In the tube the field satisfies `dp_j(X) =
ε_j conj p_j` with `|ε_j| = 1` (`field_tube`). For `x + i y` with `|b(y)| ≤ K b(x)` for all positive
roots `b`, the vector fields with constant values in the edge basis satisfy a linear equation along
`x + s i y`; its coefficients are bounded in the norm of the roots (`conn`, where the terms of a
root and of its reflection are paired), so the Gronwall inequality compares the points `x` and `x +
i y` in both directions (`trans`, `sector`). For a regular `z`, one of finitely many numbers `l`
turns all values `(b, z)` away from the imaginary axis (`turn`). A group element moves the real part
of `l z` into the chamber, and a positive factor moves it into the box. The field is homogeneous up
to a factor of absolute value 1 (`scal_norm`), so the bound at the new point is the bound at `z`.

(5) The action on the solutions. Along the flow a function `f` of the real form satisfies `f' = α f
+ β conj f`, because the Euler relation gives `df(x) = κ f`. So `f` moves by the exponential of `v ↦
α v + β conj v`; this holds for small times (`step`) and then for all times, by a chain of small
steps (`moves`). The exponentials for `β = 0` and for `α = 0` are computed (`exp_scal`, `exp_conj`).
Their products `pol` are exactly the maps `v ↦ a v + b conj v` with `|b| < |a|` (`pol_iff`), which
are the real matrices of positive determinant.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLFLOW

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- the real linear map `v ↦ α v + β conj v` of `ℂ = ℝ²`, `a = (α, β)`; each real 2×2 matrix is `gl a` for exactly one `a` -/
noncomputable def gl (a : ℂ × ℂ) : ℂ →L[ℝ] ℂ := a.1 • ContinuousLinearMap.id ℝ ℂ + a.2 • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

/-- the matrix `e^c exp(β conj)`: `v ↦ e^c (cosh |β| v + sinh |β| (β / |β|) conj v)` (for `β = 0`: `v ↦ e^c v`) -/
noncomputable def pol (c : ℂ × ℂ) : ℂ × ℂ := (Complex.exp c.1 * Real.cosh ‖c.2‖, Complex.exp c.1 * (Real.sinh ‖c.2‖ * (c.2 / ‖c.2‖)))

/-- `X` is the field of the real form `R`: `df(X) = conj f` for all `f ∈ R` -/
def IsFld (R : Reg cs → Set ((B → ℂ) → ℂ)) (X : Reg cs → B → ℂ) : Prop :=
  ∀ e, ∀ f ∈ R e, fderiv ℂ f (vc cs e.1) (X e) = starRingEnd ℂ (f (vc cs e.1))

/-- the inequality `BD(W)`: `|(u, X(x))| ≤ k |(u, x)|` for all regular `x` and all positive roots `u` -/
def BD (X : Reg cs → B → ℂ) : Prop := ∃ k : ℝ, ∀ (e : Reg cs) (u : Lbl cs), IsNonneg u.1 → ‖pr M u.1 (X e)‖ ≤ k * ‖pr M u.1 (vc cs e.1)‖

/-- `Ψ` moves the solutions by the matrices `A`: for each `f ∈ R(e)` and each `a₀` there is ONE function `f' ∈ R(Ψ(a₀, e))` such that `f'(Ψ(a, e')) = A(a) f(e')` for all `a` near `a₀` and all `e'` near `e` -/
def Moves (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : ℂ × ℂ → Reg cs → Reg cs) (A : ℂ × ℂ → ℂ →L[ℝ] ℂ) : Prop :=
  ∀ a₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ a₀ e), ∀ᶠ q : (ℂ × ℂ) × Reg cs in 𝓝 (a₀, e), f' (vc cs (Ψ q.1 q.2).1) = A q.1 (f (vc cs q.2.1))

end Def

def UNIT_FLOW : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (∃ R, CLMAXI.IsRealForm cs χ R) ∧ ∀ R : Reg cs → Set ((B → ℂ) → ℂ), CLMAXI.IsRealForm cs χ R →
    ∃ X : Reg cs → B → ℂ, IsFld cs R X ∧ (∀ X', IsFld cs R X' → X' = X) ∧
      (∀ (w : W) (e : Reg cs), X (w • e) = CLHREAL.wC cs w (X e)) ∧
      (∃ Y : (B → ℂ) → B → ℂ, ∀ e : Reg cs, Y (vc cs e.1) = X e ∧ ∀ n : ℕ, ContDiffAt ℝ n Y (vc cs e.1)) ∧
      BD cs X ∧
      ∃ Φ : ℂ × ℂ → Reg cs → Reg cs,
        (Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) ∧ (∀ e, Φ 0 e = e) ∧ (∀ (s t : ℝ) a e, Φ ((s + t) • a) e = Φ (s • a) (Φ (t • a) e)) ∧
        (∀ (a : ℂ × ℂ) (e : Reg cs) (t : ℝ), HasDerivAt (fun t : ℝ => vc cs (Φ (t • a) e).1) ((a.1 / (((χ.order : ℂ) + 2) / 2)) • vc cs (Φ (t • a) e).1 + a.2 • X (Φ (t • a) e)) t) ∧
        (∀ (w : W) a e, Φ a (w • e) = w • Φ a e) ∧
        Moves cs R Φ (fun a => NormedSpace.exp (gl a)) ∧
        (∀ (e : Reg cs) (τ : ℝ), HasDerivAt (fun τ : ℝ => vc cs (Φ (-(τ : ℂ) / 2, (τ : ℂ) / 2) e).1)
          ((1 / 2 : ℂ) • (X (Φ (-(τ : ℂ) / 2, (τ : ℂ) / 2) e) - (((χ.order : ℂ) + 2) / 2)⁻¹ • vc cs (Φ (-(τ : ℂ) / 2, (τ : ℂ) / 2) e).1)) τ) ∧
        (∀ (τ₀ : ℝ) (e : Reg cs), ∀ f ∈ R e, ∃ f' ∈ R (Φ (-(τ₀ : ℂ) / 2, (τ₀ : ℂ) / 2) e), ∀ᶠ q : ℝ × Reg cs in 𝓝 (τ₀, e),
          f' (vc cs (Φ (-(q.1 : ℂ) / 2, (q.1 : ℂ) / 2) q.2).1) = ((f (vc cs q.2.1)).re : ℂ) + Complex.I * Real.exp (-q.1) * ((f (vc cs q.2.1)).im : ℂ)) ∧
        ∃ Λ : ℂ × ℂ → Orb cs → Orb cs, (Continuous fun q : (ℂ × ℂ) × Orb cs => Λ q.1 q.2) ∧ (∀ c e, Λ c (oc cs e) = oc cs (Φ (c.1, 0) (Φ (0, c.2) e))) ∧
          Moves cs R (fun c e => Φ (c.1, 0) (Φ (0, c.2) e)) (fun c => gl (pol c)) ∧ ∀ a : ℂ × ℂ, ‖a.2‖ < ‖a.1‖ ↔ ∃ c, pol c = a

section Cor

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

def Flow : Prop := ∀ R : Reg cs → Set ((B → ℂ) → ℂ), CLMAXI.IsRealForm cs χ R → ∃ Φ : ℂ × ℂ → Reg cs → Reg cs,
  (Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) ∧ (∀ e, Φ 0 e = e) ∧ Moves cs R Φ (fun a => NormedSpace.exp (gl a))

def Flow1 : Prop := ∀ R : Reg cs → Set ((B → ℂ) → ℂ), CLMAXI.IsRealForm cs χ R → ∃ Ψ : ℝ → Reg cs → Reg cs,
  (Continuous fun q : ℝ × Reg cs => Ψ q.1 q.2) ∧ (∀ e, Ψ 0 e = e) ∧ (∀ s t e, Ψ (s + t) e = Ψ s (Ψ t e)) ∧ (∀ (g : W) t e, Ψ t (g • e) = g • Ψ t e) ∧
    ∀ t₀ e, ∀ f ∈ R e, ∃ f' ∈ R (Ψ t₀ e), ∀ᶠ q : ℝ × Reg cs in 𝓝 (t₀, e), f' (vc cs (Ψ q.1 q.2).1) = ((f (vc cs q.2.1)).re : ℂ) + Complex.I * Real.exp (-q.1) * ((f (vc cs q.2.1)).im : ℂ)

end Cor

end CLFLOW

namespace CLFLOW

section Gen

open Topology Filter Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gron_fwd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {y y' : ℝ → F} {a b c : ℝ} (hab : a ≤ b) (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) (hb : ∀ t ∈ Icc a b, ‖y' t‖ ≤ c * ‖y t‖) :
    ‖y b‖ ≤ Real.exp (c * (b - a)) * ‖y a‖ := by
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (f' := y') (δ := ‖y a‖) (K := c) (ε := 0) (a := a) (b := b) (fun t ht => (hy t ht).continuousWithinAt)
    (fun t ht => ((hy t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))) le_rfl (fun t ht => by rw [add_zero]; exact hb t ⟨ht.1, ht.2.le⟩) b ⟨hab, le_rfl⟩
  rwa [gronwallBound_ε0, mul_comm] at h1

theorem gron_bwd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {y y' : ℝ → F} {a b c : ℝ} (hab : a ≤ b) (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t) (hb : ∀ t ∈ Icc a b, ‖y' t‖ ≤ c * ‖y t‖) :
    ‖y a‖ ≤ Real.exp (c * (b - a)) * ‖y b‖ := by
  have hm : ∀ t ∈ Icc a b, a + b - t ∈ Icc a b := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := gron_fwd (y := fun t => y (a + b - t)) (y' := fun t => (-1 : ℝ) • y' (a + b - t)) hab (fun t ht => by
    have h2 : HasDerivWithinAt (fun t : ℝ => a + b - t) (-1) (Icc a b) t := ((hasDerivAt_id t).const_sub (a + b)).hasDerivWithinAt
    exact (hy _ (hm t ht)).scomp t h2 hm) (c := c) fun t ht => by rw [norm_smul]; simpa using hb _ (hm t ht)
  simpa using h1

/-- both directions from the time `0` -/
theorem gron_two {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {y y' : ℝ → F} {T c : ℝ} (hc : 0 ≤ c) (hy : ∀ t ∈ Icc (-T) T, HasDerivWithinAt y (y' t) (Icc (-T) T) t) (hb : ∀ t ∈ Icc (-T) T, ‖y' t‖ ≤ c * ‖y t‖) :
    ∀ t ∈ Icc (-T) T, ‖y t‖ ≤ Real.exp (c * T) * ‖y 0‖ ∧ ‖y 0‖ ≤ Real.exp (c * T) * ‖y t‖ := by
  intro t ht
  have hT : 0 ≤ T := by linarith [ht.1, ht.2]
  rcases le_total 0 t with h | h
  · have hs : Icc 0 t ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) ht.2
    have h1 := gron_fwd h (fun s hs' => (hy s (hs hs')).mono hs) (fun s hs' => hb s (hs hs'))
    have h2 := gron_bwd h (fun s hs' => (hy s (hs hs')).mono hs) (fun s hs' => hb s (hs hs'))
    have h3 : Real.exp (c * (t - 0)) ≤ Real.exp (c * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc)
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)), h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩
  · have hs : Icc t 0 ⊆ Icc (-T) T := Icc_subset_Icc ht.1 hT
    have h1 := gron_fwd h (fun s hs' => (hy s (hs hs')).mono hs) (fun s hs' => hb s (hs hs'))
    have h2 := gron_bwd h (fun s hs' => (hy s (hs hs')).mono hs) (fun s hs' => hb s (hs hs'))
    have h3 : Real.exp (c * (0 - t)) ≤ Real.exp (c * T) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hc)
    exact ⟨h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)), h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))⟩

variable [FiniteDimensional ℝ E] {U : Set E} {Z : E → E}

/-- a cut-off of the field: globally Lipschitz and bounded, equal to `Z` on the compact set `K` -/
theorem cut (hU : IsOpen U) (hZ : ∀ x ∈ U, ContDiffAt ℝ 1 Z x) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ρ : E → ℝ, (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧ (∀ x, x ∉ U → ρ x = 0) ∧ (∀ x ∈ K, ρ x = 1) ∧ (∃ L : NNReal, LipschitzWith L fun x => ρ x • Z x) ∧ ∃ L : NNReal, ∀ x, ‖ρ x • Z x‖ ≤ L := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hV hK.isClosed hKV
  have h0 : ∀ x, x ∉ V → ρ x = 0 := fun x hx => by rw [← h3] at hx; simpa using hx
  have hc : ContDiff ℝ 1 fun x => ρ x • Z x := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ closure V
    · exact h1.contDiffAt.smul (hZ x (hVU hx))
    · have : (fun x => ρ x • Z x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        rw [h0 y fun h => hy (subset_closure h), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hs : HasCompactSupport fun x => ρ x • Z x := HasCompactSupport.intro hVc fun x hx => by rw [h0 x fun h => hx (subset_closure h), zero_smul]
  refine ⟨ρ, fun x => h2 ⟨x, rfl⟩, fun x hx => h0 x fun h => hx (hVU (subset_closure h)), fun x hx => (h4 x).1 hx, ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero, ?_⟩
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc.continuous
  exact ⟨C.toNNReal, fun x => (hC x).trans (Real.le_coe_toNNReal C)⟩

/-- the cut-off field has solutions on each bounded time interval, jointly continuous -/
theorem cut_sol {Y : E → E} {L L' : NNReal} (h1 : LipschitzWith L Y) (h2 : ∀ x, ‖Y x‖ ≤ L') {T : ℝ} (hT : 0 < T) (x₀ : E) (r : NNReal) :
    ∃ α : E × ℝ → E, (∀ x ∈ Metric.closedBall x₀ r, α ⟨x, 0⟩ = x ∧ ∀ t ∈ Icc (-T) T, HasDerivWithinAt (α ⟨x, ·⟩) (Y (α ⟨x, t⟩)) (Icc (-T) T) t) ∧ ContinuousOn α (Metric.closedBall x₀ r ×ˢ Icc (-T) T) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hP : IsPicardLindelof (fun _ => Y) (⟨0, by constructor <;> linarith⟩ : Icc (-T) T) x₀ (L' * T.toNNReal + r) r L' L := by
    refine IsPicardLindelof.of_time_independent (fun x _ => h2 x) h1.lipschitzOnWith ?_
    simp [hT.le]
  exact hP.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn

/-- the bound that does not see a cut-off -/
def NoEsc (U : Set E) (Z : E → E) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U → ∀ T : ℝ, 0 < T → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ U ∧ ∀ ρ : E → ℝ, (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) → (∀ x, x ∉ U → ρ x = 0) →
    ∀ γ : ℝ → E, γ 0 ∈ K → (∀ t ∈ Icc (-T) T, HasDerivWithinAt γ (ρ (γ t) • Z (γ t)) (Icc (-T) T) t) → ∀ t ∈ Icc (-T) T, γ t ∈ K'

/-- solutions with values in `U` are unique -/
theorem uniq (hU : IsOpen U) (hZ : ∀ x ∈ U, ContDiffAt ℝ 1 Z x) {T : ℝ} (hT : 0 < T) {γ γ' : ℝ → E} (h1 : ∀ t ∈ Icc (-T) T, γ t ∈ U ∧ HasDerivWithinAt γ (Z (γ t)) (Icc (-T) T) t)
    (h2 : ∀ t ∈ Icc (-T) T, γ' t ∈ U ∧ HasDerivWithinAt γ' (Z (γ' t)) (Icc (-T) T) t) (h0 : γ 0 = γ' 0) : ∀ t ∈ Icc (-T) T, γ t = γ' t := by
  have c1 : ContinuousOn γ (Icc (-T) T) := fun t ht => (h1 t ht).2.continuousWithinAt
  have c2 : ContinuousOn γ' (Icc (-T) T) := fun t ht => (h2 t ht).2.continuousWithinAt
  have hK : IsCompact (γ '' Icc (-T) T ∪ γ' '' Icc (-T) T) := (isCompact_Icc.image_of_continuousOn c1).union (isCompact_Icc.image_of_continuousOn c2)
  obtain ⟨ρ, -, -, h3, ⟨L, hL⟩, -⟩ := cut hU hZ hK (by
    rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (h1 t ht).1
    · exact (h2 t ht).1)
  refine ODE_solution_unique_of_mem_Icc (v := fun _ x => ρ x • Z x) (s := fun _ => univ) (K := L) (t₀ := 0) (fun t _ => hL.lipschitzOnWith) ⟨by linarith, hT⟩ c1 (fun t ht => ?_) (fun _ _ => mem_univ _) c2 (fun t ht => ?_) (fun _ _ => mem_univ _) h0
  · have ht' := Ioo_subset_Icc_self ht
    rw [h3 _ (Or.inl ⟨t, ht', rfl⟩), one_smul]
    exact (h1 t ht').2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · have ht' := Ioo_subset_Icc_self ht
    rw [h3 _ (Or.inr ⟨t, ht', rfl⟩), one_smul]
    exact (h2 t ht').2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- **a complete flow** -/
theorem flow_ex (hU : IsOpen U) (hZ : ∀ x ∈ U, ContDiffAt ℝ 1 Z x) (H : NoEsc U Z) :
    ∃ Φ : ℝ → E → E, (∀ x ∈ U, Φ 0 x = x ∧ ∀ t, Φ t x ∈ U ∧ HasDerivAt (fun t => Φ t x) (Z (Φ t x)) t) ∧
      ContinuousOn (fun q : ℝ × E => Φ q.1 q.2) (univ ×ˢ U) ∧
      ∀ γ : ℝ → E, (∀ t, γ t ∈ U ∧ HasDerivAt γ (Z (γ t)) t) → ∀ t, γ t = Φ t (γ 0) := by
  have loc : ∀ x₀ ∈ U, ∀ T : ℝ, 0 < T → ∃ r : NNReal, 0 < r ∧ Metric.closedBall x₀ r ⊆ U ∧ ∃ α : E × ℝ → E, (∀ x ∈ Metric.closedBall x₀ r, α ⟨x, 0⟩ = x ∧
      ∀ t ∈ Icc (-T) T, α ⟨x, t⟩ ∈ U ∧ HasDerivWithinAt (α ⟨x, ·⟩) (Z (α ⟨x, t⟩)) (Icc (-T) T) t) ∧ ContinuousOn α (Metric.closedBall x₀ r ×ˢ Icc (-T) T) := fun x₀ hx₀ T hT => by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀)
    obtain ⟨K', hK', hK'U, hb⟩ := H _ (isCompact_closedBall x₀ r) hrU T hT
    obtain ⟨ρ, h1, h2, h3, ⟨L, hL⟩, ⟨L', hL'⟩⟩ := cut hU hZ hK' hK'U
    obtain ⟨α, h4, h5⟩ := cut_sol hL hL' hT x₀ ⟨r, hr.le⟩
    refine ⟨⟨r, hr.le⟩, hr, hrU, α, fun x hx => ⟨(h4 x hx).1, fun t ht => ?_⟩, h5⟩
    have h6 := hb ρ h1 h2 (fun t => α (x, t)) (by rw [(h4 x hx).1]; exact hx) (h4 x hx).2 t ht
    refine ⟨hK'U h6, ?_⟩
    have h7 := (h4 x hx).2 t ht
    rw [h3 _ h6, one_smul] at h7
    exact h7
  have ex1 : ∀ x ∈ U, ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x ∧ ∀ t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1), γ t ∈ U ∧ HasDerivWithinAt γ (Z (γ t)) (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)) t := fun x hx n => by
    obtain ⟨r, hr, -, α, h1, -⟩ := loc x hx (n + 1) (by positivity)
    have hx' : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self r.2
    exact ⟨fun t => α (x, t), (h1 x hx').1, (h1 x hx').2⟩
  choose! g hg0 hg using ex1
  have agree : ∀ x ∈ U, ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), g x n t = g x m t := fun x hx m n hmn t ht => by
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have hs : Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ⊆ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := Icc_subset_Icc (by linarith) (by linarith)
    exact uniq hU hZ (by positivity) (fun t ht => ⟨(hg x hx n t (hs ht)).1, (hg x hx n t (hs ht)).2.mono hs⟩) (hg x hx m) ((hg0 x hx n).trans (hg0 x hx m).symm) t ht
  let Φ : ℝ → E → E := fun t x => g x ⌈|t|⌉₊ t
  have hin : ∀ t : ℝ, ∀ n : ℕ, |t| ≤ n → t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := fun t n h => by
    have := abs_le.1 h; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hΦ : ∀ x ∈ U, ∀ n : ℕ, ∀ t : ℝ, |t| ≤ n → Φ t x = g x n t := fun x hx n t h => (agree x hx _ n (Nat.ceil_le.2 h) t (hin t _ (Nat.le_ceil _))).symm
  have main : ∀ x ∈ U, Φ 0 x = x ∧ ∀ t, Φ t x ∈ U ∧ HasDerivAt (fun t => Φ t x) (Z (Φ t x)) t := fun x hx => by
    refine ⟨hg0 x hx _, fun t => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    have h1 := hg x hx n t (hin t n hn.le)
    rw [hΦ x hx n t hn.le]
    refine ⟨h1.1, ?_⟩
    have ht := abs_lt.1 hn
    have h2 := h1.2.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hn] with s hs using hΦ x hx n s (le_of_lt hs)
  have unq : ∀ γ : ℝ → E, (∀ t, γ t ∈ U ∧ HasDerivAt γ (Z (γ t)) t) → ∀ t, γ t = Φ t (γ 0) := fun γ hγ t => by
    have hx := (hγ 0).1
    exact uniq hU hZ (T := |t| + 1) (by positivity) (fun s _ => ⟨(hγ s).1, (hγ s).2.hasDerivWithinAt⟩) (fun s _ => ⟨((main _ hx).2 s).1, ((main _ hx).2 s).2.hasDerivWithinAt⟩) (main _ hx).1.symm t
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  refine ⟨Φ, main, ?_, unq⟩
  rintro ⟨t₀, x₀⟩ ⟨-, hx₀⟩
  obtain ⟨r, hr, hrU, α, h1, h2⟩ := loc x₀ hx₀ (|t₀| + 1) (by positivity)
  have hmem : Metric.closedBall x₀ (r : ℝ) ×ˢ Icc (-(|t₀| + 1)) (|t₀| + 1) ∈ 𝓝 (x₀, t₀) :=
    prod_mem_nhds (Metric.closedBall_mem_nhds _ hr) (Icc_mem_nhds (by linarith [neg_abs_le t₀]) (by linarith [le_abs_self t₀]))
  have h3 : ContinuousAt (fun q : ℝ × E => α (q.2, q.1)) (t₀, x₀) := ContinuousAt.comp (f := fun q : ℝ × E => (q.2, q.1)) (x := (t₀, x₀)) (h2.continuousAt hmem) continuous_swap.continuousAt
  refine (h3.congr ?_).continuousWithinAt
  filter_upwards [continuous_swap.continuousAt.preimage_mem_nhds (show Metric.closedBall x₀ (r : ℝ) ×ˢ Icc (-(|t₀| + 1)) (|t₀| + 1) ∈ 𝓝 (Prod.swap (t₀, x₀)) from hmem)] with q hq
  have hx := hrU hq.1
  refine uniq hU hZ (T := |t₀| + 1) (by positivity) (h1 q.2 hq.1).2 (fun s _ => ⟨((main _ hx).2 s).1, ((main _ hx).2 s).2.hasDerivWithinAt⟩) ((h1 q.2 hq.1).1.trans (main _ hx).1.symm) q.1 hq.2

end Gen

end CLFLOW

namespace CLFLOW

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLHREAL CLRFUNIQ

open Topology Filter

section Fld

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the derivative of a real combination of a frame -/
theorem comb {Q : (B → ℂ) → B → ℂ} {z : B → ℂ} (hQ : ∀ i, DifferentiableAt ℂ (fun z => Q z i) z) {f : (B → ℂ) → ℂ} {c : B → ℝ} (hf : ∀ᶠ y in 𝓝 z, f y = ∑ i, (c i : ℂ) * Q y i) (v : B → ℂ) :
    fderiv ℂ f z v = ∑ i, (c i : ℂ) * fderiv ℂ (fun z => Q z i) z v := by
  have h2 : HasFDerivAt (fun z => ∑ i, (c i : ℂ) * Q z i) (∑ i, (c i : ℂ) • fderiv ℂ (fun z => Q z i) z) z := HasFDerivAt.fun_sum fun i _ => (hQ i).hasFDerivAt.const_mul (c i : ℂ)
  rw [(h2.congr_of_eventuallyEq hf).fderiv, _root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ => rfl

theorem comb_conj {Q : (B → ℂ) → B → ℂ} {z : B → ℂ} (hQ : ∀ i, DifferentiableAt ℂ (fun z => Q z i) z) {f : (B → ℂ) → ℂ} {c : B → ℝ} (hf : ∀ᶠ y in 𝓝 z, f y = ∑ i, (c i : ℂ) * Q y i) {v : B → ℂ}
    (hv : ∀ i, fderiv ℂ (fun z => Q z i) z v = starRingEnd ℂ (Q z i)) : fderiv ℂ f z v = starRingEnd ℂ (f z) := by
  rw [comb hQ hf, hf.self_of_nhds, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hv, map_mul, Complex.conj_ofReal]

/-- a frame of the real form that is good on a neighbourhood -/
theorem frame_nhds (hR : CLMAXI.IsRealForm cs χ R) (e : Reg cs) : ∃ Q : (B → ℂ) → B → ℂ, CLMAXI.IsFrame cs χ Q e ∧ ∀ᶠ e' : Reg cs in 𝓝 e, CLMAXI.IsFrame cs χ Q e' ∧ (∀ i, (fun z => Q z i) ∈ R e') ∧
    ∀ f, f ∈ R e' ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e'.1), f z = ∑ i, (c i : ℂ) * Q z i := by
  obtain ⟨Q, h1, h2⟩ := hR.1 e
  refine ⟨Q, h1, ?_⟩
  filter_upwards [h2, CLMAXI.frame_ev h1] with e' h3 h4
  refine ⟨h4, fun i => (h3 _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => ?_⟩, h3⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same]; simp

/-- the value of the field in a frame -/
noncomputable def XQ (Q : (B → ℂ) → B → ℂ) (z : B → ℂ) : B → ℂ := (fderiv ℂ Q z).inverse fun i => starRingEnd ℂ (Q z i)

theorem XQ_spec {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) (i : B) : fderiv ℂ (fun z => Q z i) (vc cs e.1) (XQ Q (vc cs e.1)) = starRingEnd ℂ (Q (vc cs e.1) i) := by
  obtain ⟨h1, L, hL⟩ := hQ
  rw [← fd_coord (fun i => (h1 i).1.differentiableAt) _ i, XQ, ← hL, ContinuousLinearMap.inverse_equiv]
  show L (L.symm _) i = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem XQ_uniq {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) {v : B → ℂ} (hv : ∀ i, fderiv ℂ (fun z => Q z i) (vc cs e.1) v = starRingEnd ℂ (Q (vc cs e.1) i)) : v = XQ Q (vc cs e.1) := by
  have h2 := XQ_spec cs hQ
  obtain ⟨h1, L, hL⟩ := hQ
  apply L.injective
  funext i
  have h3 : ∀ w, L w i = fderiv ℂ (fun z => Q z i) (vc cs e.1) w := fun w => by rw [← fd_coord (fun i => (h1 i).1.differentiableAt) w i, ← hL]; rfl
  rw [h3, h3, hv, h2]

theorem fld_iff (hR : CLMAXI.IsRealForm cs χ R) (e : Reg cs) : ∃! v : B → ℂ, ∀ f ∈ R e, fderiv ℂ f (vc cs e.1) v = starRingEnd ℂ (f (vc cs e.1)) := by
  obtain ⟨Q, h1, h2⟩ := frame_nhds cs hR e
  obtain ⟨-, h3, h4⟩ := h2.self_of_nhds
  refine ⟨XQ Q (vc cs e.1), fun f hf => ?_, fun v hv => XQ_uniq cs h1 fun i => hv _ (h3 i)⟩
  obtain ⟨c, hc⟩ := (h4 f).1 hf
  exact comb_conj (fun i => (h1.1 i).1.differentiableAt) hc (XQ_spec cs h1)

theorem fld_ex (hR : CLMAXI.IsRealForm cs χ R) : ∃ X, IsFld cs R X := ⟨fun e => (fld_iff cs hR e).choose, fun e => (fld_iff cs hR e).choose_spec.1⟩

variable {X : Reg cs → B → ℂ}

theorem fld_uniq (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) {X' : Reg cs → B → ℂ} (hX' : IsFld cs R X') : X' = X := by
  funext e; exact (fld_iff cs hR e).unique (hX' e) (hX e)

theorem fld_XQ (hX : IsFld cs R X) {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) (h : ∀ i, (fun z => Q z i) ∈ R e) : X e = XQ Q (vc cs e.1) := XQ_uniq cs hQ fun i => hX e _ (h i)

/-- the field commutes with `W` -/
theorem fld_equiv (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (w : W) (e : Reg cs) : X (w • e) = wC cs w (X e) := by
  refine (fld_iff cs hR (w • e)).unique (hX _) fun f hf => ?_
  have h1 := (inv_iff cs hR w e f).1 hf
  have h2 := hX e _ h1
  have h3 : wC cs w (vc cs e.1) = vc cs (w • e).1 := wC_vc cs w e.1
  have h4 : DifferentiableAt ℂ f (wC cs w (vc cs e.1)) := by rw [h3]; exact (mem_sol cs hR hf).1.differentiableAt
  have h5 : HasFDerivAt (fun z => f (wC cs w z)) ((fderiv ℂ f (wC cs w (vc cs e.1))).comp (wC cs w)) (vc cs e.1) := h4.hasFDerivAt.comp _ (wC cs w).hasFDerivAt
  rw [h5.fderiv] at h2
  rw [← h3]; exact h2

/-- the field as a function on the whole space -/
noncomputable def ext (X : Reg cs → B → ℂ) (z : B → ℂ) : B → ℂ := open Classical in if h : ∃ e : Reg cs, vc cs e.1 = z then X h.choose else 0

theorem ext_vc (X : Reg cs → B → ℂ) (e : Reg cs) : ext cs X (vc cs e.1) = X e := by
  have h : ∃ e' : Reg cs, vc cs e'.1 = vc cs e.1 := ⟨e, rfl⟩
  rw [ext, dif_pos h, show h.choose = e from Subtype.ext (vc_inj cs h.choose_spec)]

theorem reg_ev (e : Reg cs) : ∀ᶠ z in 𝓝 (vc cs e.1), ∃ e' : Reg cs, vc cs e'.1 = z := by
  filter_upwards [reg_nhds cs e] with z hz using reg_of cs hz

theorem ext_smooth (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (e : Reg cs) (n : ℕ) : ContDiffAt ℝ n (ext cs X) (vc cs e.1) := by
  obtain ⟨Q, h1, h2⟩ := frame_nhds cs hR e
  have h3 : ext cs X =ᶠ[𝓝 (vc cs e.1)] XQ Q := by
    filter_upwards [reg_ev cs e, vc_nhds cs e h2] with z ⟨e', he'⟩ h4
    obtain ⟨h5, h6, -⟩ := h4 e' he'
    rw [← he', ext_vc, fld_XQ cs hX h5 h6]
  refine ContDiffAt.congr_of_eventuallyEq ?_ h3
  have hQ := CLMAXI.frame_an h1
  have h4' : ContDiffAt ℂ n (fun z => (fderiv ℂ Q z).inverse) (vc cs e.1) := by
    obtain ⟨L, hL⟩ := h1.2
    have h5 : ContDiffAt ℂ n ContinuousLinearMap.inverse (fderiv ℂ Q (vc cs e.1)) := by rw [← hL]; exact contDiffAt_map_inverse L
    exact h5.comp _ hQ.fderiv.contDiffAt
  have h4 : ContDiffAt ℝ n (fun z => (fderiv ℂ Q z).inverse) (vc cs e.1) := h4'.restrict_scalars ℝ
  have h5 : ContDiffAt ℝ n (fun z i => starRingEnd ℂ (Q z i)) (vc cs e.1) := contDiffAt_pi.2 fun i => by
    have h6 : ContDiffAt ℝ n (fun z => Q z i) (vc cs e.1) := (h1.1 i).1.contDiffAt.restrict_scalars ℝ
    exact Complex.conjCLE.contDiff.contDiffAt.comp _ h6
  have h6 : ContDiffAt ℝ n (fun z => ((fderiv ℂ Q z).inverse).restrictScalars ℝ) (vc cs e.1) := (ContinuousLinearMap.restrictScalarsL ℂ (B → ℂ) (B → ℂ) ℝ ℝ).contDiff.contDiffAt.comp _ h4
  exact h6.clm_apply h5

end Fld

end CLFLOW

namespace CLFLOW

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLHREAL CLRFUNIQ

open Topology Filter Set

section Mv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ}

/-- the regular points as a set of coordinate vectors -/
def Rg (cs : CoxeterSystem M W) : Set (B → ℂ) := {z | ∀ b ∈ PR cs, pr M b z ≠ 0}

theorem Rg_iff {z : B → ℂ} : z ∈ Rg cs ↔ ∃ e : Reg cs, vc cs e.1 = z := by
  constructor
  · exact fun h => reg_of cs h
  · rintro ⟨e, rfl⟩ b hb
    exact pr_ne cs ((mem_PR cs).1 hb).1 e.2

theorem Rg_vc (e : Reg cs) : vc cs e.1 ∈ Rg cs := (Rg_iff cs).2 ⟨e, rfl⟩

theorem Rg_open : IsOpen (Rg cs) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
  exact reg_nhds cs e

theorem Rg_wC (w : W) {z : B → ℂ} (hz : z ∈ Rg cs) : wC cs w z ∈ Rg cs := by
  obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
  rw [wC_vc]; exact Rg_vc cs (w • e)

theorem ord_ne (hM : IsIrreducible M) (χ : Bicolouring cs) : (χ.order : ℂ) ≠ 0 := fun h0 => by
  obtain ⟨i⟩ := hM.1
  have h1 := CLSOL.casimirC cs χ hM (cv (simpleRoot i))
  rw [h0, zero_smul] at h1
  have h2 := congrArg (pr M (simpleRoot i)) h1
  rw [map_sum, map_zero] at h2
  have h3 : ∀ b ∈ CLSOL.RR cs, pr M (simpleRoot i) (pr M b (cv (simpleRoot i)) • cv b) = ((gf (simpleRoot i) b ^ 2 : ℝ) : ℂ) := fun b _ => by
    rw [map_smul, pr_cv, pr_cv, smul_eq_mul, F16.Glue.geometricForm_comm b (simpleRoot i)]; push_cast; ring
  rw [Finset.sum_congr rfl h3, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h2
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).1 h2 _ (CLSOL.simple_RR cs i)
  rw [CLSOL.one_RR cs (CLSOL.simple_RR cs i)] at h4
  norm_num at h4

/-- the simple roots are coordinates -/
theorem pr_inj (hM : IsIrreducible M) (χ : Bicolouring cs) {z : B → ℂ} (h : ∀ i, pr M (simpleRoot i) z = 0) : z = 0 := by
  have h1 := CLSOL.casimirC cs χ hM z
  rw [Finset.sum_eq_zero fun b _ => by rw [pr_sum, Finset.sum_eq_zero fun i _ => by rw [h, mul_zero], zero_smul]] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left (ord_ne cs hM χ)

/-- a compact set of regular points -/
theorem box_compact (hM : IsIrreducible M) (χ : Bicolouring cs) {m M₀ k : ℝ} (hm : 0 < m) : IsCompact {z : B → ℂ | ∀ b ∈ PR cs, ‖pr M b z‖ ≤ k * M₀ ∧ m ≤ k * ‖pr M b z‖} ∧ {z : B → ℂ | ∀ b ∈ PR cs, ‖pr M b z‖ ≤ k * M₀ ∧ m ≤ k * ‖pr M b z‖} ⊆ Rg cs := by
  constructor
  · let L : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun i => (pr M (simpleRoot i)).toLinearMap
    have hL : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro z hz
      exact pr_inj cs hM χ fun i => congrFun hz i
    have h1 : Topology.IsClosedEmbedding L := LinearMap.isClosedEmbedding_of_injective hL
    refine IsCompact.of_isClosed_subset (h1.isCompact_preimage (isCompact_closedBall (0 : B → ℂ) (|k * M₀|))) ?_ fun z hz => ?_
    · have h2 : {z : B → ℂ | ∀ b ∈ PR cs, ‖pr M b z‖ ≤ k * M₀ ∧ m ≤ k * ‖pr M b z‖} = ⋂ b ∈ PR cs, {z : B → ℂ | ‖pr M b z‖ ≤ k * M₀ ∧ m ≤ k * ‖pr M b z‖} := by ext z; simp
      rw [h2]
      exact isClosed_biInter fun b _ => (isClosed_le (pr M b).continuous.norm continuous_const).inter (isClosed_le continuous_const (continuous_const.mul (pr M b).continuous.norm))
    · rw [mem_preimage, mem_closedBall_zero_iff]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => (hz _ (simple_PR cs i)).1.trans (le_abs_self _)
  · intro z hz b hb h0
    have := (hz b hb).2
    rw [h0, norm_zero, mul_zero] at this
    linarith

/-- `κ = (h + 2) / 2` -/
noncomputable def kap (χ : Bicolouring cs) : ℂ := ((χ.order : ℂ) + 2) / 2

theorem kap_ne (χ : Bicolouring cs) : kap cs χ ≠ 0 := by
  have : ((χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (χ.order + 1))
  exact div_ne_zero this two_ne_zero

/-- the field `α x / κ + β X` -/
noncomputable def fd (χ : Bicolouring cs) (X : Reg cs → B → ℂ) (a : ℂ × ℂ) (z : B → ℂ) : B → ℂ := (a.1 / kap cs χ) • z + a.2 • ext cs X z

/-- the same with the parameters as constant coordinates -/
noncomputable def Zf (χ : Bicolouring cs) (X : Reg cs → B → ℂ) (p : (ℂ × ℂ) × (B → ℂ)) : (ℂ × ℂ) × (B → ℂ) := (0, fd cs χ X p.1 p.2)

theorem Zf_smooth (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) {p : (ℂ × ℂ) × (B → ℂ)} (hp : p.2 ∈ Rg cs) : ContDiffAt ℝ 1 (Zf cs χ X) p := by
  obtain ⟨e, he⟩ := (Rg_iff cs).1 hp
  have h1 : ContDiffAt ℝ 1 (ext cs X) p.2 := by rw [← he]; exact ext_smooth cs hR hX e 1
  have h2 : ContDiffAt ℝ 1 (fun p : (ℂ × ℂ) × (B → ℂ) => ext cs X p.2) p := h1.comp p contDiffAt_snd
  have h3 : ContDiffAt ℝ 1 (fun p : (ℂ × ℂ) × (B → ℂ) => p.1.1 / kap cs χ) p := (contDiffAt_fst.fst).div_const _
  exact contDiffAt_const.prodMk ((h3.smul contDiffAt_snd).add ((contDiffAt_fst.snd).smul h2))

theorem noEsc (hM : IsIrreducible M) (hBD : BD cs X) : NoEsc {p : (ℂ × ℂ) × (B → ℂ) | p.2 ∈ Rg cs} (Zf cs χ X) := by
  classical
  obtain ⟨c, hc⟩ := hBD
  intro K hK hKU T hT
  have hc' : ∀ z ∈ Rg cs, ∀ b ∈ PR cs, ‖pr M b (ext cs X z)‖ ≤ |c| * ‖pr M b z‖ := fun z hz b hb => by
    obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
    rw [ext_vc]
    exact (hc e ⟨b, (F16.CpfApi.mem_aPos cs b).2 (Or.inl ((mem_PR cs).1 hb))⟩ ((mem_PR cs).1 hb).2).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isCompact_empty, empty_subset _, fun ρ _ _ γ h => absurd h (notMem_empty _)⟩
  obtain ⟨A, hA⟩ := hK.isBounded.exists_norm_le
  have hA0 : 0 ≤ A := let ⟨x, hx⟩ := hne; (norm_nonneg x).trans (hA x hx)
  have hlow : ∃ m > 0, ∀ p ∈ K, ∀ b ∈ PR cs, m ≤ ‖pr M b p.2‖ := by
    have h1 : ∀ b ∈ PR cs, ∃ m > 0, ∀ p ∈ K, m ≤ ‖pr M b p.2‖ := fun b hb => by
      obtain ⟨p₀, hp₀, h2⟩ := hK.exists_isMinOn hne (((pr M b).continuous.comp continuous_snd).norm.continuousOn)
      exact ⟨_, norm_pos_iff.2 (hKU hp₀ b hb), fun p hp => h2 hp⟩
    choose! m hm0 hm using h1
    by_cases hP : (PR cs).Nonempty
    · exact ⟨(PR cs).inf' hP m, (Finset.lt_inf'_iff hP).2 hm0, fun p hp b hb => (Finset.inf'_le m hb).trans (hm b hb p hp)⟩
    · exact ⟨1, one_pos, fun p _ b hb => absurd ⟨b, hb⟩ hP⟩
  obtain ⟨m, hm0, hm⟩ := hlow
  have hup : ∃ M₀, ∀ p ∈ K, ∀ b ∈ PR cs, ‖pr M b p.2‖ ≤ M₀ := by
    refine ⟨(∑ b ∈ PR cs, ‖pr M b‖) * A, fun p hp b hb => ((pr M b).le_opNorm _).trans ?_⟩
    exact mul_le_mul (Finset.single_le_sum (f := fun b => ‖pr M b‖) (fun _ _ => norm_nonneg _) hb) ((norm_snd_le p).trans (hA p hp)) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨M₀, hM₀⟩ := hup
  set c₁ : ℝ := A / ‖kap cs χ‖ + A * |c| with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  obtain ⟨k1, k2⟩ := box_compact cs hM χ (m := m) (M₀ := M₀) (k := Real.exp (c₁ * T)) hm0
  refine ⟨Metric.closedBall 0 A ×ˢ _, (isCompact_closedBall (0 : ℂ × ℂ) A).prod k1, fun p hp => k2 hp.2, ?_⟩
  intro ρ hρ hρ0 γ h0 hγ t ht
  have h0t : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hpar : ∀ t ∈ Icc (-T) T, (γ t).1 = (γ 0).1 := fun t ht => by
    have h1 := gron_two (y := fun t => (γ t).1 - (γ 0).1) (y' := fun _ => 0) (T := T) (c := 0) le_rfl (fun t ht => by
      have h2 : HasDerivWithinAt (fun t => (γ t).1) ((ρ (γ t) • Zf cs χ X (γ t)).1) (Icc (-T) T) t := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (B → ℂ)).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
      have h3 : (ρ (γ t) • Zf cs χ X (γ t)).1 = 0 := by rw [Prod.smul_fst]; exact smul_zero _
      rw [h3] at h2
      exact h2.sub_const (γ 0).1) (fun t _ => by simp) t ht
    have h2 := h1.1
    simp only [sub_self, norm_zero, mul_zero] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hpA : ‖(γ 0).1‖ ≤ A := (norm_fst_le _).trans (hA _ h0)
  refine ⟨by rw [mem_closedBall_zero_iff, hpar t ht]; exact hpA, fun b hb => ?_⟩
  have h1 := gron_two (y := fun t => pr M b (γ t).2) (y' := fun t => pr M b (ρ (γ t) • Zf cs χ X (γ t)).2) (T := T) hc₁0 (fun t ht => by
    exact (((pr M b).restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (B → ℂ))).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)) (fun s hs => by
    show ‖pr M b (ρ (γ s) • fd cs χ X (γ s).1 (γ s).2)‖ ≤ c₁ * ‖pr M b (γ s).2‖
    by_cases hU : (γ s).2 ∈ Rg cs
    · rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hρ _).1]
      have h2 : ‖pr M b (fd cs χ X (γ s).1 (γ s).2)‖ ≤ c₁ * ‖pr M b (γ s).2‖ := by
        rw [fd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_div, hpar s hs, hc₁, add_mul]
        have h3 : ‖(γ 0).1.1‖ ≤ A := (norm_fst_le _).trans hpA
        have h4 : ‖(γ 0).1.2‖ ≤ A := (norm_snd_le _).trans hpA
        refine add_le_add (by gcongr) ?_
        rw [mul_assoc]
        exact mul_le_mul h4 (hc' _ hU b hb) (norm_nonneg _) hA0
      calc ρ (γ s) * ‖pr M b (fd cs χ X (γ s).1 (γ s).2)‖ ≤ 1 * ‖pr M b (fd cs χ X (γ s).1 (γ s).2)‖ := mul_le_mul_of_nonneg_right (hρ _).2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h2
    · rw [hρ0 _ hU, zero_smul, map_zero, norm_zero]; positivity) t ht
  exact ⟨h1.1.trans (mul_le_mul_of_nonneg_left (hM₀ _ h0 b hb) (Real.exp_pos _).le), (hm _ h0 b hb).trans h1.2⟩

/-- **the flows of all fields `α x / κ + β X`** -/
theorem psi_ex (hM : IsIrreducible M) (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (hBD : BD cs X) :
    ∃ ψ : ℝ → ℂ × ℂ → (B → ℂ) → B → ℂ, (∀ a, ∀ z ∈ Rg cs, ψ 0 a z = z ∧ ∀ t, ψ t a z ∈ Rg cs ∧ HasDerivAt (fun t => ψ t a z) (fd cs χ X a (ψ t a z)) t) ∧
      ContinuousOn (fun q : ℝ × (ℂ × ℂ) × (B → ℂ) => ψ q.1 q.2.1 q.2.2) {q | q.2.2 ∈ Rg cs} ∧
      ∀ a, ∀ γ : ℝ → B → ℂ, (∀ t, γ t ∈ Rg cs ∧ HasDerivAt γ (fd cs χ X a (γ t)) t) → ∀ t, γ t = ψ t a (γ 0) := by
  obtain ⟨Φ, h1, h2, h3⟩ := flow_ex (U := {p : (ℂ × ℂ) × (B → ℂ) | p.2 ∈ Rg cs}) ((Rg_open cs).preimage continuous_snd) (fun p hp => Zf_smooth cs hR hX hp) (noEsc cs (χ := χ) hM hBD)
  have hpar : ∀ p : (ℂ × ℂ) × (B → ℂ), p.2 ∈ Rg cs → ∀ t, (Φ t p).1 = p.1 := fun p hp t => by
    have h4 : ∀ t, HasDerivAt (fun t => (Φ t p).1) 0 t := fun t => (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (B → ℂ)).hasFDerivAt.comp_hasDerivAt t ((h1 p hp).2 t).2
    have h5 := is_const_of_deriv_eq_zero (fun t => (h4 t).differentiableAt) (fun t => (h4 t).deriv) t 0
    refine h5.trans ?_
    rw [(h1 p hp).1]
  refine ⟨fun t a z => (Φ t (a, z)).2, fun a z hz => ⟨by show (Φ 0 (a, z)).2 = z; rw [(h1 (a, z) hz).1], fun t => ⟨((h1 (a, z) hz).2 t).1, ?_⟩⟩, ?_, fun a γ hγ t => ?_⟩
  · have h4 := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (B → ℂ)).hasFDerivAt.comp_hasDerivAt t ((h1 (a, z) hz).2 t).2
    have h5 : (Zf cs χ X (Φ t (a, z))).2 = fd cs χ X a (Φ t (a, z)).2 := by rw [Zf, hpar (a, z) hz]
    rw [← h5]; exact h4
  · exact (h2.mono fun q hq => ⟨mem_univ _, hq⟩).snd
  · have h4 := h3 (fun t => (a, γ t)) (fun t => ⟨(hγ t).1, (hasDerivAt_const t a).prodMk (hγ t).2⟩) t
    exact congrArg Prod.snd h4

end Mv

end CLFLOW

namespace CLFLOW

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLHREAL CLRFUNIQ

open Topology Filter Set

section Ph

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ}

/-- a regular vector as a regular point -/
noncomputable def mkR (z : B → ℂ) (hz : z ∈ Rg cs) : Reg cs := ⟨(vcH cs).symm z, by
  obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
  rw [← vcH_apply, Homeomorph.symm_apply_apply]; exact e.2⟩

theorem vc_mkR (z : B → ℂ) (hz : z ∈ Rg cs) : vc cs (mkR cs z hz).1 = z := by
  rw [← vcH_apply]; exact Homeomorph.apply_symm_apply _ _

theorem vc_ext {e e' : Reg cs} (h : vc cs e.1 = vc cs e'.1) : e = e' := Subtype.ext (vc_inj cs h)

theorem ext_wC (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (w : W) {z : B → ℂ} (hz : z ∈ Rg cs) : ext cs X (wC cs w z) = wC cs w (ext cs X z) := by
  obtain ⟨e, rfl⟩ := (Rg_iff cs).1 hz
  rw [wC_vc, ext_vc]
  exact (ext_vc cs X (w • e)).trans (fld_equiv cs hR hX w e)

theorem fd_smul (t : ℝ) (a : ℂ × ℂ) (z : B → ℂ) : fd cs χ X (t • a) z = t • fd cs χ X a z := by
  funext i
  simp only [fd, Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, smul_eq_mul]
  ring

def IsFlow (χ : Bicolouring cs) (X : Reg cs → B → ℂ) (Φ : ℂ × ℂ → Reg cs → Reg cs) : Prop :=
  (Continuous fun q : (ℂ × ℂ) × Reg cs => Φ q.1 q.2) ∧ (∀ e, Φ 0 e = e) ∧ (∀ (s t : ℝ) a e, Φ ((s + t) • a) e = Φ (s • a) (Φ (t • a) e)) ∧
    (∀ (a : ℂ × ℂ) (e : Reg cs) (t : ℝ), HasDerivAt (fun t : ℝ => vc cs (Φ (t • a) e).1) ((a.1 / (((χ.order : ℂ) + 2) / 2)) • vc cs (Φ (t • a) e).1 + a.2 • X (Φ (t • a) e)) t) ∧
    (∀ (w : W) a e, Φ a (w • e) = w • Φ a e)

theorem phi_ex (hM : IsIrreducible M) (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (hBD : BD cs X) : ∃ Φ, IsFlow cs χ X Φ := by
  obtain ⟨ψ, h1, h2, h3⟩ := psi_ex cs hM hR hX hBD
  have hsc : ∀ a, ∀ z ∈ Rg cs, ∀ s t : ℝ, ψ (s * t) a z = ψ s (t • a) z := fun a z hz s t => by
    have h4 := h3 (t • a) (fun s => ψ (s * t) a z) (fun s => ⟨((h1 a z hz).2 _).1, by
      rw [fd_smul]
      exact ((h1 a z hz).2 (s * t)).2.scomp s (by simpa using (hasDerivAt_id s).mul_const t)⟩) s
    rw [h4]
    simp only [zero_mul]
    rw [(h1 a z hz).1]
  have hadd : ∀ a, ∀ z ∈ Rg cs, ∀ s t : ℝ, ψ (s + t) a z = ψ s a (ψ t a z) := fun a z hz s t => by
    have h4 := h3 a (fun s => ψ (s + t) a z) (fun s => ⟨((h1 a z hz).2 _).1, by
      have := ((h1 a z hz).2 (s + t)).2.scomp s ((hasDerivAt_id s).add_const t)
      rw [one_smul] at this; exact this⟩) s
    rw [h4]; simp only [zero_add]
  have hW : ∀ (w : W) a, ∀ z ∈ Rg cs, ∀ t, ψ t a (wC cs w z) = wC cs w (ψ t a z) := fun w a z hz t => by
    have h4 := h3 a (fun t => wC cs w (ψ t a z)) (fun s => ⟨Rg_wC cs w ((h1 a z hz).2 s).1, by
      have h5 : fd cs χ X a (wC cs w (ψ s a z)) = wC cs w (fd cs χ X a (ψ s a z)) := by
        rw [fd, fd, ext_wC cs hR hX w ((h1 a z hz).2 s).1, map_add, map_smul, map_smul]
      rw [h5]
      exact ((wC cs w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ((h1 a z hz).2 s).2⟩) t
    rw [h4]
    simp only [(h1 a z hz).1]
  let Φ : ℂ × ℂ → Reg cs → Reg cs := fun a e => mkR cs (ψ 1 a (vc cs e.1)) ((h1 a _ (Rg_vc cs e)).2 1).1
  have hΦ : ∀ a e, vc cs (Φ a e).1 = ψ 1 a (vc cs e.1) := fun a e => vc_mkR cs _ _
  have hΦt : ∀ (t : ℝ) a e, vc cs (Φ (t • a) e).1 = ψ t a (vc cs e.1) := fun t a e => by rw [hΦ, ← hsc a _ (Rg_vc cs e), one_mul]
  refine ⟨Φ, ?_, fun e => ?_, fun s t a e => ?_, fun a e t => ?_, fun w a e => ?_⟩
  · refine Continuous.subtype_mk ((vcH cs).symm.continuous.comp ?_) _
    exact h2.comp_continuous (f := fun q : (ℂ × ℂ) × Reg cs => ((1 : ℝ), q.1, vc cs q.2.1)) (continuous_const.prodMk (continuous_fst.prodMk ((vc_cont cs).comp continuous_snd))) fun q => Rg_vc cs q.2
  · have h4 := hΦt 0 0 e
    rw [zero_smul, (h1 0 _ (Rg_vc cs e)).1] at h4
    exact vc_ext cs h4
  · refine vc_ext cs ?_
    rw [hΦt, hΦt, hΦt, hadd a _ (Rg_vc cs e)]
  · have h4 := ((h1 a _ (Rg_vc cs e)).2 t).2
    have h5 : (fun t : ℝ => vc cs (Φ (t • a) e).1) = fun t => ψ t a (vc cs e.1) := funext fun t => hΦt t a e
    rw [h5, ← ext_vc cs X, hΦt]
    exact h4
  · refine vc_ext cs ?_
    have h4 : vc cs (w • e : Reg cs).1 = wC cs w (vc cs e.1) := (wC_vc cs w e.1).symm
    have h5 : vc cs (w • Φ a e : Reg cs).1 = wC cs w (vc cs (Φ a e).1) := (wC_vc cs w (Φ a e).1).symm
    rw [h5, hΦ, hΦ, h4, hW w a _ (Rg_vc cs e)]

theorem lin_ode {L : ℂ →L[ℝ] ℂ} {u : ℝ → ℂ} {ε : ℝ} (h : ∀ s, |s| < ε → HasDerivAt u (L (u s)) s) : ∀ s, |s| < ε → u s = NormedSpace.exp (s • L) (u 0) := by
  intro s hs
  have hε : 0 < ε := (abs_nonneg s).trans_lt hs
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • L) (u 0)) (L (NormedSpace.exp (t • L) (u 0))) t := fun t => by
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t (u 0))
    simpa using h2
  refine ODE_solution_unique_of_mem_Ioo (v := fun _ x => L x) (s := fun _ => univ) (K := ‖L‖₊) (a := -ε) (b := ε) (t₀ := 0) (fun _ _ => L.lipschitz.lipschitzOnWith) ⟨by linarith, hε⟩ (fun t ht => ⟨h t (abs_lt.2 ht), mem_univ _⟩)
    (fun t _ => ⟨h1 t, mem_univ _⟩) ?_ (abs_lt.1 hs)
  show u 0 = NormedSpace.exp ((0 : ℝ) • L) (u 0)
  have h3 : (0 : ℝ) • L = 0 := zero_smul ℝ L
  rw [h3, NormedSpace.exp_zero]; rfl

theorem exp_der (L : ℂ →L[ℝ] ℂ) (v : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • L) v) (L (NormedSpace.exp (t • L) v)) t := by
  have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) L t).clm_apply (hasDerivAt_const t v)
  simpa using h2

theorem exp_exp (s t : ℝ) (L : ℂ →L[ℝ] ℂ) (v : ℂ) : NormedSpace.exp (s • L) (NormedSpace.exp (t • L) v) = NormedSpace.exp ((s + t) • L) v := by
  have h1 := lin_ode (L := L) (u := fun s => NormedSpace.exp ((s + t) • L) v) (ε := |s| + 1) (fun r _ => by
    have h2 := (exp_der L v (r + t)).scomp r ((hasDerivAt_id r).add_const t)
    rw [one_smul] at h2; exact h2) s (by linarith)
  simp only [zero_add] at h1
  exact h1.symm

/-- a real combination of the functions of a frame -/
noncomputable def rco (Q : (B → ℂ) → B → ℂ) (c : B → ℝ) (z : B → ℂ) : ℂ := ∑ i, (c i : ℂ) * Q z i

variable {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem step (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (hΦ : IsFlow cs χ X Φ) (a₀ : ℂ × ℂ) (e₀ : Reg cs) : ∃ (Q : (B → ℂ) → B → ℂ) (ε : ℝ) (N : Set ((ℂ × ℂ) × Reg cs)), 0 < ε ∧ IsOpen N ∧ (a₀, e₀) ∈ N ∧
    ∀ q ∈ N, ∀ s : ℝ, |s| < ε → (∀ c, rco Q c ∈ R (Φ (s • q.1) q.2)) ∧ (∀ f ∈ R (Φ (s • q.1) q.2), ∃ c, f =ᶠ[𝓝 (vc cs (Φ (s • q.1) q.2).1)] rco Q c) ∧
      ∀ c, rco Q c (vc cs (Φ (s • q.1) q.2).1) = NormedSpace.exp (s • gl q.1) (rco Q c (vc cs q.2.1)) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hΦ
  obtain ⟨Q, -, hQ⟩ := frame_nhds cs hR e₀
  have hc : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => Φ (r.1 • r.2.1) r.2.2 := h1.comp ((continuous_fst.smul (continuous_snd.fst)).prodMk continuous_snd.snd)
  have h5 : ∀ᶠ r : ℝ × ((ℂ × ℂ) × Reg cs) in 𝓝 (0, (a₀, e₀)), CLMAXI.IsFrame cs χ Q (Φ (r.1 • r.2.1) r.2.2) ∧ (∀ i, (fun z => Q z i) ∈ R (Φ (r.1 • r.2.1) r.2.2)) ∧
      ∀ f, f ∈ R (Φ (r.1 • r.2.1) r.2.2) ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs (Φ (r.1 • r.2.1) r.2.2).1), f z = ∑ i, (c i : ℂ) * Q z i := by
    have h6 := hc.tendsto (0, (a₀, e₀))
    simp only [zero_smul, h2] at h6
    exact h6.eventually hQ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h5
  obtain ⟨pa, hpa, pb, hpb, h6⟩ := h5
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hpa
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 hpb
  refine ⟨Q, ε, N, hε, hNo, hN0, fun q hq s hs => ?_⟩
  have key : ∀ s : ℝ, |s| < ε → CLMAXI.IsFrame cs χ Q (Φ (s • q.1) q.2) ∧ (∀ i, (fun z => Q z i) ∈ R (Φ (s • q.1) q.2)) ∧
      ∀ f, f ∈ R (Φ (s • q.1) q.2) ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs (Φ (s • q.1) q.2).1), f z = ∑ i, (c i : ℂ) * Q z i := fun s hs => h6 (hεs (by simpa using hs)) (hN q hq)
  have hmem : ∀ c, ∀ s : ℝ, |s| < ε → rco Q c ∈ R (Φ (s • q.1) q.2) := fun c s hs => ((key s hs).2.2 _).2 ⟨c, Eventually.of_forall fun z => rfl⟩
  refine ⟨fun c => hmem c s hs, fun f hf => ((key s hs).2.2 f).1 hf, fun c => ?_⟩
  have h7 := lin_ode (L := gl q.1) (u := fun s : ℝ => rco Q c (vc cs (Φ (s • q.1) q.2).1)) (ε := ε) (fun s hs => ?_) s hs
  · simp only [zero_smul, h2] at h7
    exact h7
  · have h8 := hmem c s hs
    have h9 := mem_sol cs hR h8
    have h10 : HasFDerivAt (rco Q c) ((fderiv ℂ (rco Q c) (vc cs (Φ (s • q.1) q.2).1)).restrictScalars ℝ) (vc cs (Φ (s • q.1) q.2).1) := h9.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h11 := h10.comp_hasDerivAt s (h4 q.1 q.2 s)
    have h12 : fderiv ℂ (rco Q c) (vc cs (Φ (s • q.1) q.2).1) (vc cs (Φ (s • q.1) q.2).1) = (((χ.order : ℂ) + 2) / 2) * rco Q c (vc cs (Φ (s • q.1) q.2).1) := h9.2.self_of_nhds.2
    have h13 := hX _ _ h8
    have h14 : gl q.1 (rco Q c (vc cs (Φ (s • q.1) q.2).1)) = ((fderiv ℂ (rco Q c) (vc cs (Φ (s • q.1) q.2).1)).restrictScalars ℝ) ((q.1.1 / (((χ.order : ℂ) + 2) / 2)) • vc cs (Φ (s • q.1) q.2).1 + q.1.2 • X (Φ (s • q.1) q.2)) := by
      rw [ContinuousLinearMap.coe_restrictScalars', map_add, map_smul, map_smul, h12, h13, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (show ((χ.order : ℂ) + 2) / 2 ≠ 0 from kap_ne cs χ)]
      simp [gl]
    rw [h14]; exact h11

theorem moves (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (hΦ : IsFlow cs χ X Φ) : Moves cs R Φ (fun a => NormedSpace.exp (gl a)) := by
  intro a e f hf
  have hstep := step cs hR hX hΦ
  obtain ⟨h1, h2, h3, h4, -⟩ := hΦ
  have hc : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => Φ (r.1 • r.2.1) r.2.2 := h1.comp ((continuous_fst.smul (continuous_snd.fst)).prodMk continuous_snd.snd)
  let P : ℝ → Prop := fun t => ∃ f' ∈ R (Φ (t • a) e), ∀ᶠ r : ℝ × ((ℂ × ℂ) × Reg cs) in 𝓝 (t, (a, e)), f' (vc cs (Φ (r.1 • r.2.1) r.2.2).1) = NormedSpace.exp (r.1 • gl r.2.1) (f (vc cs r.2.2.1))
  have hexp : ∀ (s t : ℝ) (L : ℂ →L[ℝ] ℂ) (v : ℂ), NormedSpace.exp (s • L) (NormedSpace.exp (t • L) v) = NormedSpace.exp ((s + t) • L) v := fun s t L v => by
    exact (exp_exp s t L v)
  have loc : ∀ t₀ : ℝ, ∃ δ > 0, ∀ t₁ t₂, |t₁ - t₀| < δ → |t₂ - t₀| < δ → P t₁ → P t₂ := fun t₀ => by
    obtain ⟨Q, ε, N, hε, hNo, hN0, hN⟩ := hstep a (Φ (t₀ • a) e)
    have h5 : ∀ᶠ t in 𝓝 t₀, (a, Φ (t • a) e) ∈ N := by
      have h6 : Continuous fun t : ℝ => (a, Φ (t • a) e) := continuous_const.prodMk (hc.comp (f := fun t : ℝ => (t, (a, e))) (by fun_prop))
      exact h6.continuousAt.eventually_mem (hNo.mem_nhds hN0)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h5
    refine ⟨min δ (ε / 2), lt_min hδ (by linarith), fun t₁ t₂ ht₁ ht₂ => ?_⟩
    rintro ⟨f', hf', hP⟩
    have hN1 := hδs (show dist t₁ t₀ < δ from ht₁.trans_le (min_le_left _ _))
    have hN2 := hδs (show dist t₂ t₀ < δ from ht₂.trans_le (min_le_left _ _))
    have h6 := hN _ hN1 0 (by simpa using hε)
    simp only [zero_smul, h2] at h6
    obtain ⟨c, hc'⟩ := h6.2.1 f' hf'
    have h7 := hN _ hN2 0 (by simpa using hε)
    simp only [zero_smul, h2] at h7
    refine ⟨rco Q c, h7.1 c, ?_⟩
    have ht : |t₂ - t₁| < ε := by
      have a1 := ht₁.trans_le (min_le_right δ (ε / 2)); have a2 := ht₂.trans_le (min_le_right δ (ε / 2))
      rw [abs_lt] at *; constructor <;> linarith
    have c1 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => |r.1 - t₁| := by fun_prop
    have c2 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => Φ (t₁ • r.2.1) r.2.2 := hc.comp (continuous_const.prodMk continuous_snd)
    have c3 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => (r.2.1, Φ (t₁ • r.2.1) r.2.2) := continuous_snd.fst.prodMk c2
    have c4 : Tendsto (fun r : ℝ × ((ℂ × ℂ) × Reg cs) => (t₁, r.2)) (𝓝 (t₂, (a, e))) (𝓝 (t₁, (a, e))) := (continuous_const.prodMk continuous_snd).tendsto (t₂, (a, e))
    have c5 : Tendsto (fun r : ℝ × ((ℂ × ℂ) × Reg cs) => vc cs (Φ (t₁ • r.2.1) r.2.2).1) (𝓝 (t₂, (a, e))) (𝓝 (vc cs (Φ (t₁ • a) e).1)) := ((vc_cont cs).comp c2).tendsto (t₂, (a, e))
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds ht, c3.continuousAt.eventually_mem (hNo.mem_nhds hN1), c4.eventually hP, c5.eventually hc'] with r r1 r2 r3 r4
    have h8 := (hN _ r2 (r.1 - t₁) r1).2.2 c
    simp only at h8 r3
    rw [← h3, sub_add_cancel, ← r4, r3, hexp, sub_add_cancel] at h8
    exact h8
  have h0 : P 0 := by
    obtain ⟨Q, ε, N, hε, hNo, hN0, hN⟩ := hstep a e
    have h6 := hN _ hN0 0 (by simpa using hε)
    simp only [zero_smul, h2] at h6
    obtain ⟨c, hc'⟩ := h6.2.1 f hf
    refine ⟨rco Q c, by rw [zero_smul, h2]; exact h6.1 c, ?_⟩
    have c1 : Continuous fun r : ℝ × ((ℂ × ℂ) × Reg cs) => |r.1| := by fun_prop
    have c5 : Tendsto (fun r : ℝ × ((ℂ × ℂ) × Reg cs) => vc cs r.2.2.1) (𝓝 (0, (a, e))) (𝓝 (vc cs e.1)) := ((vc_cont cs).comp continuous_snd.snd).tendsto (0, (a, e))
    filter_upwards [(isOpen_lt c1 continuous_const).mem_nhds (show |(0 : ℝ)| < ε by simpa using hε), continuous_snd.continuousAt.eventually_mem (hNo.mem_nhds hN0), c5.eventually hc'] with r r1 r2 r3
    rw [(hN _ r2 r.1 r1).2.2 c, r3]
  have hall : ∀ t, P t := by
    have hcl : IsClopen {t | P t} := by
      constructor
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro t₀ ht₀
        obtain ⟨δ, hδ, h5⟩ := loc t₀
        exact ⟨δ, hδ, fun t ht h6 => ht₀ (h5 t t₀ ht (by simpa using hδ) h6)⟩
      · rw [Metric.isOpen_iff]
        intro t₀ ht₀
        obtain ⟨δ, hδ, h5⟩ := loc t₀
        exact ⟨δ, hδ, fun t ht => h5 t₀ t (by simpa using hδ) ht ht₀⟩
    have h5 := hcl.eq_univ ⟨0, h0⟩
    exact fun t => by have : t ∈ {t | P t} := h5 ▸ mem_univ t; exact this
  obtain ⟨f', hf', h5⟩ := hall 1
  rw [one_smul] at hf'
  refine ⟨f', hf', ?_⟩
  have h6 : Tendsto (fun q : (ℂ × ℂ) × Reg cs => ((1 : ℝ), q)) (𝓝 (a, e)) (𝓝 (1, (a, e))) := (continuous_const.prodMk continuous_id).tendsto (a, e)
  filter_upwards [h6.eventually h5] with q hq
  simpa using hq

end Ph

end CLFLOW

namespace CLFLOW

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLHREAL CLRFUNIQ

open Topology Filter Set

theorem gl_apply (a : ℂ × ℂ) (v : ℂ) : gl a v = a.1 * v + a.2 * starRingEnd ℂ v := by simp [gl]

theorem exp_of {L : ℂ →L[ℝ] ℂ} {u : ℝ → ℂ} (h : ∀ s, HasDerivAt u (L (u s)) s) : NormedSpace.exp L (u 0) = u 1 := by
  have h1 := lin_ode (L := L) (u := u) (ε := 2) (fun s _ => h s) 1 (by norm_num)
  rw [one_smul] at h1
  exact h1.symm

theorem exp_scal (c v : ℂ) : NormedSpace.exp (gl (c, 0)) v = Complex.exp c * v := by
  have h1 := exp_of (L := gl (c, 0)) (u := fun s : ℝ => Complex.exp (s * c) * v) (fun s => by
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c s := by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const c
    have h3 := (h2.cexp).mul_const v
    rw [gl_apply]
    convert h3 using 1
    simp only [zero_mul, add_zero]; ring)
  simpa using h1

theorem exp_conj (b v : ℂ) : NormedSpace.exp (gl (0, b)) v = Real.cosh ‖b‖ * v + Real.sinh ‖b‖ * (b / ‖b‖) * starRingEnd ℂ v := by
  have h1 := exp_of (L := gl (0, b)) (u := fun s : ℝ => ((Real.cosh (s * ‖b‖) : ℝ) : ℂ) * v + ((Real.sinh (s * ‖b‖) : ℝ) : ℂ) * (b / ‖b‖) * starRingEnd ℂ v) (fun s => by
    have h2 : HasDerivAt (fun s : ℝ => s * ‖b‖) ‖b‖ s := by simpa using (hasDerivAt_id s).mul_const ‖b‖
    have h3 := (((h2.cosh).ofReal_comp).mul_const v).add ((((h2.sinh).ofReal_comp).mul_const (b / ‖b‖)).mul_const (starRingEnd ℂ v))
    rw [gl_apply]
    convert h3 using 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj, map_div₀, zero_mul, zero_add]
    push_cast
    by_cases hb : b = 0
    · simp [hb]
    · have hn : (‖b‖ : ℂ) ≠ 0 := by simpa using hb
      have h4 : b * starRingEnd ℂ b = (‖b‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
      field_simp
      linear_combination (Complex.sinh (s * ‖b‖) * v) * h4)
  simpa using h1

theorem pol_exp (c : ℂ × ℂ) (v : ℂ) : NormedSpace.exp (gl (c.1, 0)) (NormedSpace.exp (gl (0, c.2)) v) = gl (pol c) v := by
  rw [exp_scal, exp_conj, gl_apply, pol]; ring

theorem exp_Ct (τ : ℝ) (v : ℂ) : NormedSpace.exp (gl (-(τ : ℂ) / 2, (τ : ℂ) / 2)) v = (v.re : ℂ) + Complex.I * Real.exp (-τ) * (v.im : ℂ) := by
  have h1 := exp_of (L := gl (-(τ : ℂ) / 2, (τ : ℂ) / 2)) (u := fun s : ℝ => (v.re : ℂ) + Complex.I * ((Real.exp (s * -τ) : ℝ) : ℂ) * (v.im : ℂ)) (fun s => by
    have h2 : HasDerivAt (fun s : ℝ => s * -τ) (-τ) s := by simpa using (hasDerivAt_id s).mul_const (-τ)
    have h3 := (((h2.exp).ofReal_comp).const_mul Complex.I).mul_const (v.im : ℂ) |>.const_add (v.re : ℂ)
    rw [gl_apply]
    convert h3 using 1
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring)
  have h4 : ((v.re : ℂ) + Complex.I * ((Real.exp (0 * -τ) : ℝ) : ℂ) * (v.im : ℂ)) = v := by
    rw [zero_mul, Real.exp_zero, Complex.ofReal_one, mul_one, mul_comm Complex.I]; exact Complex.re_add_im v
  simp only [h4, one_mul] at h1
  exact h1

/-- the matrices of the whole orbit are the real matrices of positive determinant -/
theorem pol_iff (a : ℂ × ℂ) : ‖a.2‖ < ‖a.1‖ ↔ ∃ c, pol c = a := by
  constructor
  · intro h
    have ha : a.1 ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg _))
    set ν := a.2 / a.1 with hν
    have hν1 : ‖ν‖ < 1 := by rw [hν, norm_div, div_lt_one (norm_pos_iff.2 ha)]; exact h
    have hd : 0 < 1 - ‖ν‖ ^ 2 := by nlinarith [norm_nonneg ν]
    set r := √(1 - ‖ν‖ ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hd
    have hr2 : r ^ 2 = 1 - ‖ν‖ ^ 2 := Real.sq_sqrt hd.le
    set t := Real.arsinh (‖ν‖ / r) with ht
    have hs : Real.sinh t = ‖ν‖ / r := Real.sinh_arsinh _
    have hc : Real.cosh t = 1 / r := by
      rw [ht, Real.cosh_arsinh, show 1 + (‖ν‖ / r) ^ 2 = (1 / r) ^ 2 by field_simp; rw [hr2]; ring, Real.sqrt_sq (by positivity)]
    have ht0 : 0 ≤ t := Real.arsinh_nonneg_iff.2 (by positivity)
    have hcp : (Real.cosh t : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos t).ne'
    refine ⟨(Complex.log (a.1 / Real.cosh t), t * (ν / ‖ν‖)), ?_⟩
    have hexp : Complex.exp (Complex.log (a.1 / Real.cosh t)) = a.1 / Real.cosh t := Complex.exp_log (div_ne_zero ha hcp)
    by_cases h0 : ν = 0
    · have h2 : a.2 = 0 := by rcases div_eq_zero_iff.1 h0 with h | h; exact h; exact absurd h ha
      have ht' : t = 0 := by rw [ht, h0]; simp
      refine Prod.ext ?_ ?_
      · simp only [pol, hexp, h0]; rw [ht']; simp
      · simp only [pol, h0, h2]; simp
    · have hn : (‖ν‖ : ℂ) ≠ 0 := by simpa using h0
      have h3 : ‖(t : ℂ) * (ν / ‖ν‖)‖ = t := by
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0), mul_one, Real.norm_of_nonneg ht0]
      have ht1 : t ≠ 0 := fun h => by
        rw [h, Real.sinh_zero] at hs
        exact (div_pos (norm_pos_iff.2 h0) hr0).ne hs
      have ht1' : (t : ℂ) ≠ 0 := by exact_mod_cast ht1
      refine Prod.ext ?_ ?_
      · simp only [pol, hexp, h3]; exact div_mul_cancel₀ _ hcp
      · simp only [pol, hexp, h3]
        have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
        rw [hs, hc]
        push_cast
        have h5 : a.1 * ν = a.2 := by rw [hν]; field_simp
        rw [← h5]
        field_simp
  · rintro ⟨c, rfl⟩
    simp only [pol]
    rw [norm_mul, norm_mul, Complex.norm_real, norm_mul, Complex.norm_real]
    refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.2 (Complex.exp_ne_zero _))
    have h1 : ‖c.2 / (‖c.2‖ : ℂ)‖ ≤ 1 := by rw [norm_div, Complex.norm_real, norm_norm]; exact div_self_le_one _
    have h2 : 0 ≤ Real.sinh ‖c.2‖ := Real.sinh_nonneg_iff.2 (norm_nonneg _)
    rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact (mul_le_of_le_one_right h2 h1).trans_lt (Real.sinh_lt_cosh _)

section Fn

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs}

theorem orbit_cont (hΦ : IsFlow cs χ X Φ) : Continuous fun q : (ℂ × ℂ) × Reg cs => Φ (q.1.1, 0) (Φ (0, q.1.2) q.2) := by
  have h1 := hΦ.1
  exact h1.comp ((continuous_fst.fst.prodMk continuous_const).prodMk (h1.comp ((continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd)))

theorem orbit_moves (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) (hΦ : IsFlow cs χ X Φ) : Moves cs R (fun c e => Φ (c.1, 0) (Φ (0, c.2) e)) (fun c => gl (pol c)) := by
  intro c e f hf
  obtain ⟨f₁, h1, h2⟩ := moves cs hR hX hΦ (0, c.2) e f hf
  obtain ⟨f₂, h3, h4⟩ := moves cs hR hX hΦ (c.1, 0) (Φ (0, c.2) e) f₁ h1
  refine ⟨f₂, h3, ?_⟩
  have t1 : Tendsto (fun q : (ℂ × ℂ) × Reg cs => (((0 : ℂ), q.1.2), q.2)) (𝓝 (c, e)) (𝓝 ((0, c.2), e)) :=
    ((continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd).tendsto (c, e)
  have t2 : Tendsto (fun q : (ℂ × ℂ) × Reg cs => ((q.1.1, (0 : ℂ)), Φ (0, q.1.2) q.2)) (𝓝 (c, e)) (𝓝 ((c.1, 0), Φ (0, c.2) e)) :=
    ((continuous_fst.fst.prodMk continuous_const).prodMk (hΦ.1.comp ((continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd))).tendsto (c, e)
  filter_upwards [t1.eventually h2, t2.eventually h4] with q h5 h6
  refine h6.trans ?_
  rw [h5, pol_exp]

theorem orbit_ex (hΦ : IsFlow cs χ X Φ) : ∃ Λ : ℂ × ℂ → Orb cs → Orb cs, (Continuous fun q : (ℂ × ℂ) × Orb cs => Λ q.1 q.2) ∧ ∀ c e, Λ c (oc cs e) = oc cs (Φ (c.1, 0) (Φ (0, c.2) e)) := by
  have hW := hΦ.2.2.2.2
  let g : ℂ × ℂ → Reg cs → Reg cs := fun c e => Φ (c.1, 0) (Φ (0, c.2) e)
  have hg : ∀ (w : W) c e, g c (w • e) = w • g c e := fun w c e => by simp only [g, hW]
  have hcong : ∀ c e e', oc cs e = oc cs e' → oc cs (g c e) = oc cs (g c e') := fun c e e' h => by
    obtain ⟨w, hw⟩ := (oc_eq cs).1 h
    have h1 : e = w • e' := Subtype.ext hw.symm
    exact (oc_eq cs).2 ⟨w, by rw [h1, hg]; rfl⟩
  choose s hs using oc_surj cs
  let Λ : ℂ × ℂ → Orb cs → Orb cs := fun c x => oc cs (g c (s x))
  have hΛ : ∀ c e, Λ c (oc cs e) = oc cs (g c e) := fun c e => hcong c _ _ (hs _)
  refine ⟨Λ, ?_, hΛ⟩
  have hoc := oc_quot cs
  have hq : IsOpenQuotientMap (Prod.map id (oc cs) : (ℂ × ℂ) × Reg cs → (ℂ × ℂ) × Orb cs) := IsOpenQuotientMap.id.prodMap hoc
  rw [hq.isQuotientMap.continuous_iff]
  refine (hoc.continuous.comp (orbit_cont cs hΦ)).congr fun q => ?_
  exact (hΛ q.1 q.2).symm

end Fn

end CLFLOW

open Topology Filter

namespace CLFLOWR

section Real

variable {B E : Type} [Fintype B] [DecidableEq B] [AddCommGroup E] [Module ℝ E]

structure RD (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : Finset E) (a o : B → E) (h : ℝ) : Prop where
  symm : ∀ x y, g x y = g y x
  pos : ∀ x, x ≠ 0 → 0 < g x x
  one : ∀ b ∈ R, g b b = 1
  refl : ∀ b ∈ R, ∀ c ∈ R, c - (2 * g b c) • b ∈ R
  simple : ∀ i, a i ∈ R
  dual : ∀ i j, g (a i) (o j) = if i = j then 1 else 0
  sign : ∀ b ∈ R, (∀ i, 0 ≤ g b (o i)) ∨ ∀ i, g b (o i) ≤ 0
  exp : ∀ x, x = ∑ i, g x (o i) • a i
  cas : ∀ y, ∑ b ∈ R, g y b • b = h • y

variable {g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {R : Finset E} {a o : B → E} {h : ℝ}

/-- the value of the root `b` at the point with the coordinates `y` -/
def lv (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (o : B → E) (b : E) (y : B → ℝ) : ℝ := ∑ i, g b (o i) * y i

/-- the same with the absolute values of the coordinates of `b` -/
def al (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (o : B → E) (b : E) (y : B → ℝ) : ℝ := ∑ i, |g b (o i)| * y i

/-- the size of a root -/
def cb (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (o : B → E) (b : E) : ℝ := ∑ i, |g b (o i)|

theorem cb_nonneg (b : E) : 0 ≤ cb g o b := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem le_cb (b : E) (i : B) : |g b (o i)| ≤ cb g o b := Finset.single_le_sum (f := fun i => |g b (o i)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem RD.sg (D : RD g R a o h) {b : E} (hb : b ∈ R) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y, lv g o b y = s * al g o b y := by
  rcases D.sign b hb with h1 | h1
  · exact ⟨1, Or.inl rfl, fun y => by simp only [lv, al, one_mul]; exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (h1 i)]⟩
  · exact ⟨-1, Or.inr rfl, fun y => by simp only [lv, al, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonpos (h1 i)]; ring⟩

theorem RD.ex_ne (D : RD g R a o h) {b : E} (hb : b ∈ R) : ∃ i, g b (o i) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 := D.exp b
  simp only [hc, zero_smul, Finset.sum_const_zero] at h1
  have h2 := D.one b hb
  rw [h1] at h2; simp at h2

theorem al_nonneg (b : E) {y : B → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ al g o b y := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hy i)

theorem le_al (b : E) {y : B → ℝ} (hy : ∀ i, 0 ≤ y i) (i : B) : |g b (o i)| * y i ≤ al g o b y :=
  Finset.single_le_sum (f := fun i => |g b (o i)| * y i) (fun i _ => mul_nonneg (abs_nonneg _) (hy i)) (Finset.mem_univ i)

theorem al_le_cb (b : E) {y : B → ℝ} (hy : ∀ i, y i ≤ 1) : al g o b y ≤ cb g o b := Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (abs_nonneg _) (hy i)

theorem RD.al_pos (D : RD g R a o h) {b : E} (hb : b ∈ R) {y : B → ℝ} (hy : ∀ i, 0 < y i) : 0 < al g o b y := by
  obtain ⟨i, hi⟩ := D.ex_ne hb
  exact (mul_pos (abs_pos.2 hi) (hy i)).trans_le (le_al b (fun i => (hy i).le) i)

theorem RD.rat (D : RD g R a o h) {b : E} (hb : b ∈ R) (η y : B → ℝ) : lv g o b η / lv g o b y = al g o b η / al g o b y := by
  obtain ⟨s, hs, h1⟩ := D.sg hb
  rw [h1, h1, mul_div_mul_left]
  rcases hs with rfl | rfl <;> norm_num

/-- `p` with the gradient `φ` solves the system at the points with positive coordinates, along each line. -/
structure IsS (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : Finset E) (o : B → E) (p : (B → ℝ) → ℝ) (φ : (B → ℝ) → E →ₗ[ℝ] ℝ) : Prop where
  dφ : ∀ (y η : B → ℝ) (t : ℝ), (∀ i, 0 < (y + t • η) i) → ∀ v, HasDerivAt (fun t : ℝ => φ (y + t • η) v)
    (1 / 2 * ∑ b ∈ R, lv g o b η / lv g o b (y + t • η) * g b v * φ (y + t • η) b) t
  dp : ∀ (y η : B → ℝ) (t : ℝ), (∀ i, 0 < (y + t • η) i) → HasDerivAt (fun t : ℝ => p (y + t • η)) (∑ i, η i * φ (y + t • η) (o i)) t

/-- `N = h |grad p|²` -/
def N (R : Finset E) (φ : (B → ℝ) → E →ₗ[ℝ] ℝ) (y : B → ℝ) : ℝ := ∑ b ∈ R, φ y b ^ 2

theorem N_nonneg (φ : (B → ℝ) → E →ₗ[ℝ] ℝ) (y : B → ℝ) : 0 ≤ N R φ y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem le_N (φ : (B → ℝ) → E →ₗ[ℝ] ℝ) (y : B → ℝ) {b : E} (hb : b ∈ R) : |φ y b| ≤ √(N R φ y) :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun b => φ y b ^ 2) (fun _ _ => sq_nonneg _) hb)

variable {p : (B → ℝ) → ℝ} {φ : (B → ℝ) → E →ₗ[ℝ] ℝ}

theorem N_deriv (D : RD g R a o h) (S : IsS g R o p φ) {y η : B → ℝ} {t : ℝ} (ht : ∀ i, 0 < (y + t • η) i) :
    HasDerivAt (fun t : ℝ => N R φ (y + t • η)) (h * ∑ b ∈ R, al g o b η / al g o b (y + t • η) * φ (y + t • η) b ^ 2) t := by
  have h1 := HasDerivAt.fun_sum (u := R) fun b _ => (S.dφ y η t ht b).pow 2
  refine h1.congr_deriv ?_
  set Y := y + t • η
  have h2 : ∀ u, ∑ b ∈ R, g u b * φ Y b = h * φ Y u := fun u => by
    have := congrArg (φ Y) (D.cas u); simpa [map_sum, map_smul] using this
  calc ∑ b ∈ R, ((2 : ℕ) : ℝ) * φ Y b ^ (2 - 1) * (1 / 2 * ∑ u ∈ R, lv g o u η / lv g o u Y * g u b * φ Y u)
      = ∑ b ∈ R, ∑ u ∈ R, (lv g o u η / lv g o u Y * φ Y u) * (g u b * φ Y b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        push_cast; ring
    _ = ∑ u ∈ R, (lv g o u η / lv g o u Y * φ Y u) * (h * φ Y u) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [← Finset.mul_sum, h2]
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu => by rw [D.rat hu]; ring

theorem N_mono (D : RD g R a o h) (hh : 0 ≤ h) (S : IsS g R o p φ) {y y' : B → ℝ} (hy : ∀ i, 0 < y i) (hyy : ∀ i, y i ≤ y' i) : N R φ y ≤ N R φ y' := by
  have hpos : ∀ t : ℝ, 0 ≤ t → ∀ i, 0 < (y + t • (y' - y)) i := fun t ht i => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    nlinarith [hy i, mul_nonneg ht (sub_nonneg.2 (hyy i))]
  have h1 : MonotoneOn (fun t : ℝ => N R φ (y + t • (y' - y))) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (N_deriv D S (hpos t ht.1)).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (N_deriv D S (hpos t ht.1.le)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(N_deriv D S (hpos t ht.1.le)).deriv]
      refine mul_nonneg hh (Finset.sum_nonneg fun b hb => mul_nonneg (div_nonneg (al_nonneg b fun i => ?_) (D.al_pos hb (hpos t ht.1.le)).le) (sq_nonneg _))
      simpa using hyy i
  have h2 := h1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simpa using h2

/-- the constant `∑ (∑ |b_i|)²` -/
def K0 (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : Finset E) (o : B → E) : ℝ := ∑ b ∈ R, cb g o b ^ 2

theorem K0_nonneg : 0 ≤ K0 g R o := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem al_single (b : E) (j : B) : al g o b (Pi.single j 1) = |g b (o j)| := by
  simp [al, Pi.single_apply]

/-- the bound of the second derivatives: along `om_j` the function `d_k p` has the derivative `1/2 ∑ |b_j| b_k d_b p / |b(y)|` -/
theorem dd_bound (D : RD g R a o h) (S : IsS g R o p φ) {Y : B → ℝ} (hY : ∀ i, 0 < Y i) (j k : B) {d : ℝ} (hd : 0 < d) (hD : ∀ b ∈ R, g b (o j) ≠ 0 → g b (o k) ≠ 0 → d ≤ al g o b Y) :
    |1 / 2 * ∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b Y * g b (o k) * φ Y b| ≤ K0 g R o / d * √(N R φ Y) := by
  have h1 : ∀ b ∈ R, |lv g o b (Pi.single j 1) / lv g o b Y * g b (o k) * φ Y b| ≤ cb g o b ^ 2 / d * √(N R φ Y) := fun b hb => by
    rw [D.rat hb, al_single, abs_mul, abs_mul, abs_div, abs_abs, abs_of_pos (D.al_pos hb hY)]
    refine mul_le_mul ?_ (le_N φ Y hb) (abs_nonneg _) (div_nonneg (sq_nonneg _) hd.le)
    by_cases hj : g b (o j) = 0
    · rw [hj]; simp; positivity
    by_cases hk : g b (o k) = 0
    · rw [hk]; simp; positivity
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (sq_nonneg _) ?_ hd (hD b hb hj hk)
    rw [sq]; exact mul_le_mul (le_cb b j) (le_cb b k) (abs_nonneg _) (cb_nonneg b)
  rw [abs_mul]
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul, ← Finset.sum_div] at h2
  have h3 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h3]
  have h4 : 0 ≤ K0 g R o / d * √(N R φ Y) := by have := K0_nonneg (g := g) (R := R) (o := o); positivity
  have h5 : K0 g R o = ∑ b ∈ R, cb g o b ^ 2 := rfl
  rw [← h5] at h2
  linarith [abs_nonneg (∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b Y * g b (o k) * φ Y b)]

theorem upd (y : B → ℝ) (j : B) (r : ℝ) : Function.update y j r = y + (r - y j) • (Pi.single j 1 : B → ℝ) := by
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

theorem upd_pos {y : B → ℝ} (hy : ∀ i, 0 < y i) (j : B) {r : ℝ} (hr : 0 < r) : ∀ i, 0 < Function.update y j r i := fun i => by
  by_cases hi : i = j
  · subst hi; simpa using hr
  · simpa [hi] using hy i

theorem upd_deriv (S : IsS g R o p φ) {y : B → ℝ} (hy : ∀ i, 0 < y i) (j : B) {r : ℝ} (hr : 0 < r) (v : E) :
    HasDerivAt (fun r : ℝ => φ (Function.update y j r) v) (1 / 2 * ∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b (Function.update y j r) * g b v * φ (Function.update y j r) b) r := by
  have h1 := S.dφ y (Pi.single j 1) (r - y j) (by rw [← upd]; exact upd_pos hy j hr) v
  have h2 := h1.comp_sub_const r (y j)
  simp only [← upd] at h2
  exact h2

theorem upd_deriv_p (S : IsS g R o p φ) {y : B → ℝ} (hy : ∀ i, 0 < y i) (j : B) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => p (Function.update y j r)) (φ (Function.update y j r) (o j)) r := by
  have h1 := S.dp y (Pi.single j 1) (r - y j) (by rw [← upd]; exact upd_pos hy j hr)
  have h2 := h1.comp_sub_const r (y j)
  simp only [← upd] at h2
  simpa [Pi.single_apply] using h2

/-- `p` is zero on the wall `H_j`. -/
def Wall (p : (B → ℝ) → ℝ) (j : B) : Prop := ∀ y : B → ℝ, (∀ i, 0 < y i) → Tendsto (fun r : ℝ => p (Function.update y j r)) (𝓝[>] 0) (𝓝 0)

/-- on the wall `H_j` of `p` the derivative of `p` along the wall is zero -/
theorem wall_grad (D : RD g R a o h) (hh : 0 ≤ h) (S : IsS g R o p φ) {j k : B} (hjk : k ≠ j) (hw : Wall p j) {y : B → ℝ} (hy : ∀ i, 0 < y i) {m0 : ℝ} (hm0 : 0 < m0)
    (hm : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|) : Tendsto (fun r : ℝ => φ (Function.update y j r) (o k)) (𝓝[>] 0) (𝓝 0) := by
  set y1 := Function.update y k (y k + 1) with hy1
  have hy1p : ∀ i, 0 < y1 i := upd_pos hy k (by linarith [hy k])
  set C := K0 g R o / (m0 * y k) * √(N R φ (Function.update y1 j 1)) with hC
  have hC0 : 0 ≤ C := by have := K0_nonneg (g := g) (R := R) (o := o); have := hy k; positivity
  have key : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      |p (Function.update (Function.update y k (y k + s)) j r) - p (Function.update y j r) - s * φ (Function.update y j r) (o k)| ≤ C * s * s := by
    intro r hr hr1 s hs hs1
    set Y := Function.update y j r with hYd
    have hY : ∀ i, 0 < Y i := upd_pos hy j hr
    have hYk : Y k = y k := by simp [hYd, hjk]
    have hcomm : ∀ q, Function.update (Function.update y k q) j r = Function.update Y k q := fun q => Function.update_comm hjk _ _ _
    have hd1 : ∀ q ∈ Set.Icc (y k) (y k + s), HasDerivWithinAt (fun q => φ (Function.update Y k q) (o k)) _ (Set.Icc (y k) (y k + s)) q := fun q hq =>
      (upd_deriv S hY k ((hy k).trans_le hq.1) (o k)).hasDerivWithinAt
    have hb1 : ∀ q ∈ Set.Icc (y k) (y k + s), ‖1 / 2 * ∑ b ∈ R, lv g o b (Pi.single k 1) / lv g o b (Function.update Y k q) * g b (o k) * φ (Function.update Y k q) b‖ ≤ C := fun q hq => by
      have hq0 : 0 < q := (hy k).trans_le hq.1
      have hp := upd_pos hY k hq0
      refine (dd_bound D S hp k k (mul_pos hm0 (hy k)) fun b hb hb1 _ => ?_).trans ?_
      · refine le_trans ?_ (le_al b (fun i => (hp i).le) k)
        rw [Function.update_self]
        exact mul_le_mul (hm b hb k hb1) hq.1 (hy k).le (abs_nonneg _)
      · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (N_mono D hh S hp fun i => ?_)) (div_nonneg K0_nonneg (mul_pos hm0 (hy k)).le)
        by_cases hij : i = j
        · subst hij; simp [hjk.symm, hYd, hr1]
        · by_cases hik : i = k
          · subst hik; simp [hij, hy1]; linarith [hq.2]
          · simp [hij, hik, hYd, hy1]
    have hφ : ∀ q ∈ Set.Icc (y k) (y k + s), |φ (Function.update Y k q) (o k) - φ Y (o k)| ≤ C * s := fun q hq => by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1 (convex_Icc _ _) ⟨le_rfl, by linarith⟩ hq
      have h2 : Function.update Y k (y k) = Y := by rw [← hYk]; exact Function.update_eq_self k Y
      rw [h2] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hq.1])]; linarith [hq.2]
    have hd2 : ∀ q ∈ Set.Icc (y k) (y k + s), HasDerivWithinAt (fun q => p (Function.update Y k q) - q * φ Y (o k)) (φ (Function.update Y k q) (o k) - φ Y (o k)) (Set.Icc (y k) (y k + s)) q := fun q hq => by
      have h1 := (upd_deriv_p S hY k ((hy k).trans_le hq.1)).sub ((hasDerivAt_id q).mul_const (φ Y (o k)))
      simp only [one_mul] at h1
      exact h1.hasDerivWithinAt
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd2 hφ (convex_Icc _ _) ⟨le_rfl, by linarith⟩ (⟨by linarith, le_rfl⟩ : y k + s ∈ Set.Icc (y k) (y k + s))
    have h2 : Function.update Y k (y k) = Y := by rw [← hYk]; exact Function.update_eq_self k Y
    rw [h2, Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hs] at h3
    rw [hcomm]
    refine le_trans (le_of_eq ?_) h3
    congr 1; ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s, hs, hs1, hsC⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ C * s ≤ ε / 2 := by
    refine ⟨min 1 (ε / (2 * (C + 1))), by positivity, min_le_left _ _, ?_⟩
    calc C * min 1 (ε / (2 * (C + 1))) ≤ (C + 1) * (ε / (2 * (C + 1))) := mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = ε / 2 := by field_simp
  have hys : ∀ i, 0 < Function.update y k (y k + s) i := upd_pos hy k (by linarith [hy k])
  have e1 := Metric.tendsto_nhds.1 (hw _ hys) (s * ε / 8) (by positivity)
  have e2 := Metric.tendsto_nhds.1 (hw _ hy) (s * ε / 8) (by positivity)
  have e3 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ≤ 1 := by
    have : ∀ᶠ r : ℝ in 𝓝 0, r ≤ 1 := Iic_mem_nhds one_pos
    exact this.filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with r h1 h2 h3 h4
  have h5 := key r h4 h3 s hs hs1
  rw [Real.dist_eq, sub_zero] at h1 h2 ⊢
  have h6 : s * |φ (Function.update y j r) (o k)| ≤ C * s * s + s * ε / 8 + s * ε / 8 := by
    rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
    have := abs_sub_abs_le_abs_sub (s * φ (Function.update y j r) (o k)) (p (Function.update (Function.update y k (y k + s)) j r) - p (Function.update y j r))
    have h7 := abs_sub (p (Function.update (Function.update y k (y k + s)) j r)) (p (Function.update y j r))
    rw [abs_sub_comm (s * φ (Function.update y j r) (o k))] at this
    linarith
  have h8 : s * |φ (Function.update y j r) (o k)| < s * ε := by nlinarith
  exact lt_of_mul_lt_mul_left h8 hs.le

/-- **off the diagonal**: `|d_k p_j| ≤ K0 y_j / d |grad p_j|` -/
theorem offdiag (D : RD g R a o h) (hh : 0 ≤ h) (S : IsS g R o p φ) {j k : B} (hjk : k ≠ j) (hw : Wall p j) {y : B → ℝ} (hy : ∀ i, 0 < y i) {m0 : ℝ} (hm0 : 0 < m0)
    (hm : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|) {d : ℝ} (hd : 0 < d)
    (hD : ∀ b ∈ R, g b (o j) ≠ 0 → g b (o k) ≠ 0 → ∀ r : ℝ, 0 < r → d ≤ al g o b (Function.update y j r)) : |φ y (o k)| ≤ K0 g R o / d * √(N R φ y) * y j := by
  set C := K0 g R o / d * √(N R φ y) with hC
  have hC0 : 0 ≤ C := by have := K0_nonneg (g := g) (R := R) (o := o); positivity
  have hd1 : ∀ q ∈ Set.Ioc 0 (y j), HasDerivWithinAt (fun q => φ (Function.update y j q) (o k)) _ (Set.Ioc 0 (y j)) q := fun q hq => (upd_deriv S hy j hq.1 (o k)).hasDerivWithinAt
  have hb1 : ∀ q ∈ Set.Ioc 0 (y j), ‖1 / 2 * ∑ b ∈ R, lv g o b (Pi.single j 1) / lv g o b (Function.update y j q) * g b (o k) * φ (Function.update y j q) b‖ ≤ C := fun q hq => by
    refine (dd_bound D S (upd_pos hy j hq.1) j k hd fun b hb h1 h2 => hD b hb h1 h2 q hq.1).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (N_mono D hh S (upd_pos hy j hq.1) fun i => ?_)) (div_nonneg K0_nonneg hd.le)
    by_cases hij : i = j
    · subst hij; simpa using hq.2
    · simp [hij]
  have h1 : ∀ r ∈ Set.Ioc 0 (y j), |φ y (o k)| ≤ C * y j + |φ (Function.update y j r) (o k)| := fun r hr => by
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd1 hb1 (convex_Ioc _ _) hr (⟨hy j, le_rfl⟩ : y j ∈ Set.Ioc 0 (y j))
    rw [Function.update_eq_self, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hr.2] : 0 ≤ y j - r)] at h2
    have h3 := abs_sub_abs_le_abs_sub (φ y (o k)) (φ (Function.update y j r) (o k))
    nlinarith [hr.1]
  have h2 : Tendsto (fun r : ℝ => C * y j + |φ (Function.update y j r) (o k)|) (𝓝[>] 0) (𝓝 (C * y j + |(0 : ℝ)|)) := tendsto_const_nhds.add (wall_grad D hh S hjk hw hy hm0 hm).abs
  rw [abs_zero, add_zero] at h2
  refine ge_of_tendsto h2 ?_
  filter_upwards [Ioc_mem_nhdsGT (hy j)] with r hr using h1 r hr

/-- the sum of the `|g (a k) (a l)|` -/
def Kg (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a : B → E) : ℝ := ∑ k, ∑ l, |g (a k) (a l)|

theorem Kg_nonneg : 0 ≤ Kg g a := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- each vector in the dual basis -/
theorem RD.exp' (D : RD g R a o h) (x : E) : x = ∑ i, g x (a i) • o i := by
  set d := x - ∑ i, g x (a i) • o i with hd
  have h1 : ∀ k, g d (a k) = 0 := fun k => by
    rw [hd, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
    · rw [map_smul, LinearMap.smul_apply, D.symm (o k), D.dual]; simp
    · intro i _ hi; rw [map_smul, LinearMap.smul_apply, D.symm (o i), D.dual, ite_eq_right_iff.2 (fun h => absurd h.symm hi)]; simp
    · intro h; exact absurd (Finset.mem_univ k) h
  have h2 : g d d = 0 := by
    nth_rewrite 2 [D.exp d]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h1]; simp
  by_contra hne
  have h3 : d ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0)
  exact absurd (D.pos d h3) (by rw [h2]; exact lt_irrefl _)

/-- the vector of a linear form -/
theorem RD.vec (D : RD g R a o h) (ψ : E →ₗ[ℝ] ℝ) (v : E) : ψ v = g (∑ i, ψ (o i) • a i) v := by
  conv_lhs => rw [D.exp' v]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, LinearMap.smul_apply, D.symm v, smul_eq_mul, smul_eq_mul, mul_comm]

/-- the roots with the support in `I` -/
noncomputable def RI (R : Finset E) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (o : B → E) (I : Finset B) : Finset E := open Classical in R.filter fun b => ∀ k, k ∉ I → g b (o k) = 0

theorem mem_RI {I : Finset B} {b : E} : b ∈ RI R g o I ↔ b ∈ R ∧ ∀ k, k ∉ I → g b (o k) = 0 := by classical exact Finset.mem_filter

/-- **the quadratic form of a set of nodes** -/
theorem quad (D : RD g R a o h) (hh : 0 ≤ h) {I : Finset B} {lam : ℝ} (hlam : 0 ≤ lam) (hI : ∀ i ∈ I, ∑ b ∈ RI R g o I, g (a i) b • b = lam • a i) (ψ : E →ₗ[ℝ] ℝ) {m : ℝ}
    (hm : ∀ k, k ∉ I → |ψ (o k)| ≤ m) : lam * (∑ b ∈ R, ψ b ^ 2) - lam * h * Kg g a * m ^ 2 ≤ h * ∑ b ∈ RI R g o I, ψ b ^ 2 := by
  classical
  set w := ∑ i, ψ (o i) • a i with hw
  set q := ∑ i ∈ I, ψ (o i) • a i with hq
  set z := ∑ i ∈ Iᶜ, ψ (o i) • a i with hz
  have hwqz : w = q + z := (Finset.sum_add_sum_compl I _).symm
  have hψ : ∀ v, ψ v = g w v := D.vec ψ
  have h1 : ∑ b ∈ R, ψ b ^ 2 = h * g w w := by
    have h2 := congrArg (g w) (D.cas w)
    rw [map_sum, map_smul, smul_eq_mul] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, hψ]; ring
  have h2 : ∑ b ∈ RI R g o I, g q b • b = lam • q := by
    rw [hq, Finset.smul_sum]
    simp only [map_sum, LinearMap.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_comm, ← hI i hi, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
  have h3 : ∀ v, ∑ b ∈ RI R g o I, g q b * g v b = lam * g q v := fun v => by
    have h4 := congrArg (g v) h2
    rw [map_sum, map_smul, smul_eq_mul] at h4
    rw [D.symm q v, ← h4]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  have h4 : lam * (g w w - g z z) ≤ ∑ b ∈ RI R g o I, ψ b ^ 2 := by
    have e1 : ∑ b ∈ RI R g o I, ψ b ^ 2 = ∑ b ∈ RI R g o I, g q b * g q b + 2 * ∑ b ∈ RI R g o I, g q b * g z b + ∑ b ∈ RI R g o I, g z b ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [hψ, hwqz, map_add, LinearMap.add_apply]; ring
    rw [e1, h3, h3, hwqz]
    have e2 : g (q + z) (q + z) = g q q + 2 * g q z + g z z := by
      simp only [map_add, LinearMap.add_apply]; rw [D.symm z q]; ring
    rw [e2]
    have := Finset.sum_nonneg (s := RI R g o I) fun b _ => sq_nonneg (g z b)
    linarith
  have h5 : g z z ≤ Kg g a * m ^ 2 := by
    have e1 : g z z = ∑ k ∈ Iᶜ, ∑ l ∈ Iᶜ, ψ (o k) * ψ (o l) * g (a k) (a l) := by
      simp only [hz, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [e1, Kg, Finset.sum_mul]
    refine (Finset.sum_le_sum (f := fun k => ∑ l ∈ Iᶜ, ψ (o k) * ψ (o l) * g (a k) (a l)) (g := fun k => (∑ l, |g (a k) (a l)|) * m ^ 2) fun k hk => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _))
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (f := fun l => ψ (o k) * ψ (o l) * g (a k) (a l)) (g := fun l => |g (a k) (a l)| * m ^ 2) fun l hl => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have e2 := hm k (Finset.mem_compl.1 hk)
    have e3 := hm l (Finset.mem_compl.1 hl)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [sq]; exact mul_le_mul e2 e3 (abs_nonneg _) ((abs_nonneg _).trans e2)
  rw [h1]
  have h6 : lam * (g w w - Kg g a * m ^ 2) ≤ ∑ b ∈ RI R g o I, ψ b ^ 2 := (mul_le_mul_of_nonneg_left (by linarith) hlam).trans h4
  have h7 := mul_le_mul_of_nonneg_left h6 hh
  linarith [h7]

/-- the coordinates in `I` times `t` -/
def sc (I : Finset B) (t : ℝ) (y : B → ℝ) : B → ℝ := fun i => if i ∈ I then t * y i else y i

/-- the constant of one step -/
noncomputable def Kst (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (R : Finset E) (a o : B → E) (h m0 : ℝ) : ℝ := h * Kg g a * (K0 g R o / m0) ^ 2

theorem Kst_nonneg (hh : 0 ≤ h) (m0 : ℝ) : 0 ≤ Kst g R a o h m0 := mul_nonneg (mul_nonneg hh Kg_nonneg) (sq_nonneg _)

theorem al_const (b : E) (I : Finset B) (hb : ∀ k, k ∉ I → g b (o k) = 0) (y : B → ℝ) (t : ℝ) : al g o b (sc I t y) = t * al g o b y := by
  simp only [al, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · simp only [sc, hi, if_true]; ring
  · rw [hb i hi]; simp

theorem sc_pos {I : Finset B} {t : ℝ} (ht : 0 < t) {y : B → ℝ} (hy : ∀ i, 0 < y i) : ∀ i, 0 < sc I t y i := fun i => by
  unfold sc; split_ifs
  · exact mul_pos ht (hy i)
  · exact hy i

theorem sc_line (I : Finset B) (t : ℝ) (y : B → ℝ) : sc I t y = sc I 0 y + t • sc Iᶜ 0 y := by
  funext i
  by_cases hi : i ∈ I <;> simp [sc, hi]

/-- **ONE STEP**: along the scaling of the coordinates in `I` the gradient of `p_j`, `j ∈ I`, decays at least as `t^(lam/2)` -/
theorem step (D : RD g R a o h) (hh : 0 ≤ h) (S : IsS g R o p φ) {j : B} (hw : Wall p j) {m0 : ℝ} (hm0 : 0 < m0) (hm : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|)
    {I : Finset B} (hj : j ∈ I) {lam : ℝ} (hlam : 0 ≤ lam) (hI : ∀ i ∈ I, ∑ b ∈ RI R g o I, g (a i) b • b = lam • a i) {y : B → ℝ} (hy : ∀ i, 0 < y i) (hy1 : ∀ i, y i ≤ 1)
    (hc : ∀ b ∈ R, (∃ i ∈ I, g b (o i) ≠ 0) → (∃ k, k ∉ I ∧ g b (o k) ≠ 0) → ∃ l, l ∉ I ∧ g b (o l) ≠ 0 ∧ y l = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    N R φ (sc I t y) ≤ Real.exp (lam * Kst g R a o h m0) * Real.exp (lam * Real.log t) * N R φ y := by
  set c := lam * Kst g R a o h m0 with hcd
  have hc0 : 0 ≤ c := mul_nonneg hlam (Kst_nonneg hh m0)
  let G : ℝ → ℝ := fun s => N R φ (sc I s y) * Real.exp (-lam * Real.log s + c * s ^ 2)
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => N R φ (sc I s y)) (h * ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2) s := fun s hs => by
    have h1 := N_deriv D S (y := sc I 0 y) (η := sc Iᶜ 0 y) (t := s) (by rw [← sc_line]; exact sc_pos hs hy)
    simp only [← sc_line] at h1
    exact h1
  have hlow : ∀ s, 0 < s → s ≤ 1 → (lam / s - c * s) * N R φ (sc I s y) ≤ h * ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2 := fun s hs hs1 => by
    set Y := sc I s y with hY
    have hYp : ∀ i, 0 < Y i := sc_pos hs hy
    have hn := N_nonneg (R := R) φ Y
    have e1 : ∀ k, k ∉ I → |φ Y (o k)| ≤ K0 g R o / m0 * √(N R φ Y) * s := fun k hk => by
      have hkj : k ≠ j := fun h => hk (h ▸ hj)
      have h1 := offdiag D hh S hkj hw hYp hm0 hm hm0 fun b hb hbj hbk r hr => by
        obtain ⟨l, hl, hbl, hyl⟩ := hc b hb ⟨j, hj, hbj⟩ ⟨k, hk, hbk⟩
        have hlj : l ≠ j := fun h => hl (h ▸ hj)
        have h2 := le_al (g := g) (o := o) b (y := Function.update Y j r) (fun i => (upd_pos hYp j hr i).le) l
        have h3 : Function.update Y j r l = 1 := by simp [hlj, hY, sc, hl, hyl]
        rw [h3, mul_one] at h2
        exact (hm b hb l hbl).trans h2
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg K0_nonneg hm0.le) (Real.sqrt_nonneg _)))
      simp only [hY, sc, hj, if_true]
      exact mul_le_of_le_one_right hs.le (hy1 j)
    have e2 := quad D hh hlam hI (φ Y) e1
    have e3 : (K0 g R o / m0 * √(N R φ Y) * s) ^ 2 = (K0 g R o / m0) ^ 2 * N R φ Y * s ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn]
    have e4 : ∑ b ∈ RI R g o I, (1 / s) * φ Y b ^ 2 ≤ ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b Y * φ Y b ^ 2 := by
      have hsub : RI R g o I ⊆ R := fun b hb => (mem_RI.1 hb).1
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun b hb => ?_)) (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => mul_nonneg (div_nonneg (al_nonneg b fun i => ?_) (D.al_pos hb hYp).le) (sq_nonneg _))
      · obtain ⟨hbR, hb0⟩ := mem_RI.1 hb
        have h1 : al g o b (sc Iᶜ 0 y) = al g o b y := by
          simp only [al]; refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ I
          · simp [sc, hi]
          · rw [hb0 i hi]; simp
        rw [h1, hY, al_const b I hb0]
        have := (D.al_pos hbR hy).ne'
        field_simp
      · unfold sc; split_ifs
        · simp
        · exact (hy i).le
    rw [← Finset.mul_sum] at e4
    have e5 := mul_le_mul_of_nonneg_left e4 hh
    refine le_trans ?_ e5
    have e6 : N R φ Y = ∑ b ∈ R, φ Y b ^ 2 := rfl
    rw [← e6, e3] at e2
    have e7 : (lam / s - c * s) * N R φ Y = 1 / s * (lam * N R φ Y - lam * h * Kg g a * ((K0 g R o / m0) ^ 2 * N R φ Y * s ^ 2)) := by
      rw [hcd, Kst]; field_simp
    rw [e7]
    calc _ ≤ 1 / s * (h * ∑ b ∈ RI R g o I, φ Y b ^ 2) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  have hG : ∀ s, 0 < s → HasDerivAt G ((h * ∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2) * Real.exp (-lam * Real.log s + c * s ^ 2) +
      N R φ (sc I s y) * (Real.exp (-lam * Real.log s + c * s ^ 2) * (-lam * s⁻¹ + c * (2 * s)))) s := fun s hs => by
    refine (hd s hs).mul (HasDerivAt.exp ?_)
    refine ((Real.hasDerivAt_log hs.ne').const_mul _).add ?_
    have := (hasDerivAt_pow 2 s).const_mul c
    simpa using this
  have hmono : MonotoneOn G (Set.Icc t 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t 1) (fun s hs => (hG s (ht.trans_le hs.1)).continuousAt.continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Icc] at hs
      exact (hG s (ht.trans hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs0 := ht.trans hs.1
      rw [(hG s hs0).deriv]
      have h1 := hlow s hs0 hs.2.le
      have h2 := N_nonneg (R := R) φ (sc I s y)
      have h3 : 0 ≤ h * (∑ b ∈ R, al g o b (sc Iᶜ 0 y) / al g o b (sc I s y) * φ (sc I s y) b ^ 2) + N R φ (sc I s y) * (-lam * s⁻¹ + c * (2 * s)) := by
        have h4 : (lam / s - c * s) * N R φ (sc I s y) + N R φ (sc I s y) * (-lam * s⁻¹ + c * (2 * s)) = c * s * N R φ (sc I s y) := by
          rw [div_eq_mul_inv]; ring
        have h5 : 0 ≤ c * s * N R φ (sc I s y) := by positivity
        linarith
      have h4 := mul_nonneg h3 (Real.exp_pos (-lam * Real.log s + c * s ^ 2)).le
      linarith [h4]
  have h1 := hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have h2 : sc I 1 y = y := by funext i; simp [sc]
  simp only [G, h2, Real.log_one, mul_zero, zero_add, one_pow, mul_one] at h1
  have h3 : Real.exp (-lam * Real.log t) ≤ Real.exp (-lam * Real.log t + c * t ^ 2) := Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])
  have h4 : N R φ (sc I t y) * Real.exp (-lam * Real.log t) ≤ N R φ y * Real.exp c := (mul_le_mul_of_nonneg_left h3 (N_nonneg _ _)).trans h1
  have h5 : Real.exp (-lam * Real.log t) * Real.exp (lam * Real.log t) = 1 := by rw [← Real.exp_add]; simp
  calc N R φ (sc I t y) = N R φ (sc I t y) * Real.exp (-lam * Real.log t) * Real.exp (lam * Real.log t) := by rw [mul_assoc, h5, mul_one]
    _ ≤ N R φ y * Real.exp c * Real.exp (lam * Real.log t) := mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = _ := by ring

end Real

end CLFLOWR

open Topology Filter

namespace CLFLOWR

section Real2

variable {B E : Type} [Fintype B] [DecidableEq B] [AddCommGroup E] [Module ℝ E]

variable {g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {R : Finset E} {a o : B → E} {h : ℝ}

/-- the eigenvalue of the root `a` for the roots with support in `I` -/
noncomputable def ev (R : Finset E) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (o : B → E) (I : Finset B) (x : E) : ℝ := ∑ b ∈ RI R g o I, g x b ^ 2

theorem simple_RI (D : RD g R a o h) {I : Finset B} {i : B} (hi : i ∈ I) : a i ∈ RI R g o I := mem_RI.2 ⟨D.simple i, fun k hk => by rw [D.dual, if_neg]; rintro rfl; exact hk hi⟩

theorem eig (D : RD g R a o h) {I : Finset B} {x : E} (hx : x ∈ RI R g o I) : ∑ b ∈ RI R g o I, g x b • b = ev R g o I x • x := by
  obtain ⟨hxR, hx0⟩ := mem_RI.1 hx
  have hinv : ∀ b ∈ RI R g o I, b - (2 * g x b) • x ∈ RI R g o I := fun b hb => by
    obtain ⟨h1, h2⟩ := mem_RI.1 hb
    refine mem_RI.2 ⟨D.refl x hxR b h1, fun k hk => ?_⟩
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h2 k hk, hx0 k hk]; simp
  have hgx : ∀ b, g x (b - (2 * g x b) • x) = -g x b := fun b => by rw [map_sub, map_smul, D.one x hxR, smul_eq_mul]; ring
  have h1 : ∑ b ∈ RI R g o I, g x b • b = ∑ b ∈ RI R g o I, g x (b - (2 * g x b) • x) • (b - (2 * g x b) • x) := by
    refine (Finset.sum_nbij' (fun b => b - (2 * g x b) • x) (fun b => b - (2 * g x b) • x) hinv hinv (fun b _ => ?_) (fun b _ => ?_) fun b _ => rfl).symm
    all_goals simp only [hgx]; module
  have h2 : ∑ b ∈ RI R g o I, g x (b - (2 * g x b) • x) • (b - (2 * g x b) • x) = -∑ b ∈ RI R g o I, g x b • b + (2 * ev R g o I x) • x := by
    rw [ev, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hgx]; module
  rw [h2] at h1
  have h3 : (2 : ℝ) • ∑ b ∈ RI R g o I, g x b • b = (2 : ℝ) • (ev R g o I x • x) := by
    rw [two_smul]; nth_rewrite 1 [h1]; module
  exact smul_right_injective E (two_ne_zero (α := ℝ)) h3

/-- the eigenvalue is the same at all nodes of a root -/
theorem ev_supp (D : RD g R a o h) {I : Finset B} {b : E} (hb : b ∈ RI R g o I) {k : B} (hk : g b (o k) ≠ 0) : ev R g o I (a k) = ev R g o I b := by
  have hb0 := (mem_RI.1 hb).2
  have hkI : k ∈ I := by by_contra hc; exact hk (hb0 k hc)
  have h1 := eig D hb
  have h2 : ∑ c ∈ RI R g o I, g b c • c = ∑ i, (g b (o i) * ev R g o I (a i)) • a i := by
    have h3 : ∀ i, (g b (o i) * ev R g o I (a i)) • a i = ∑ c ∈ RI R g o I, (g b (o i) * g (a i) c) • c := fun i => by
      by_cases hi : i ∈ I
      · rw [mul_smul, ← eig D (simple_RI D hi), Finset.smul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [mul_smul]
      · rw [hb0 i hi]; simp
    rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [D.exp b]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have h3 := congrArg (fun x => g x (o k)) (h2.symm.trans h1)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, D.dual] at h3
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [if_neg hi, mul_zero]) fun h => absurd (Finset.mem_univ k) h, if_pos rfl, mul_one, mul_comm] at h3
  exact mul_right_cancel₀ hk h3

/-- the nodes of `I` with the eigenvalue of `i₀` -/
noncomputable def lev (R : Finset E) (g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a o : B → E) (I : Finset B) (i₀ : B) : Finset B := open Classical in I.filter fun i => ev R g o I (a i) = ev R g o I (a i₀)

theorem mem_lev {I : Finset B} {i₀ i : B} : i ∈ lev R g a o I i₀ ↔ i ∈ I ∧ ev R g o I (a i) = ev R g o I (a i₀) := by classical exact Finset.mem_filter

/-- on a level set the operator of the level set is a multiple of 1 -/
theorem lev_eig (D : RD g R a o h) {I : Finset B} {i₀ i : B} (hi : i ∈ lev R g a o I i₀) : ∑ b ∈ RI R g o (lev R g a o I i₀), g (a i) b • b = ev R g o I (a i₀) • a i := by
  obtain ⟨hiI, hev⟩ := mem_lev.1 hi
  rw [← hev, ← eig D (simple_RI D hiI)]
  have hsub : RI R g o (lev R g a o I i₀) ⊆ RI R g o I := fun b hb => by
    obtain ⟨h1, h2⟩ := mem_RI.1 hb
    exact mem_RI.2 ⟨h1, fun k hk => h2 k fun h => hk (mem_lev.1 h).1⟩
  refine Finset.sum_subset hsub fun b hb hb' => ?_
  have h1 : ∃ k, k ∉ lev R g a o I i₀ ∧ g b (o k) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hb' (mem_RI.2 ⟨(mem_RI.1 hb).1, hc⟩)
  obtain ⟨k, hk, hbk⟩ := h1
  have hkI : k ∈ I := by by_contra hc; exact hbk ((mem_RI.1 hb).2 k hc)
  have h2 := ev_supp D hb hbk
  have h3 : ev R g o I b ≠ ev R g o I (a i) := fun h => hk (mem_lev.2 ⟨hkI, (h2.trans h).trans hev⟩)
  have h4 : ev R g o I (a i) * g (a i) b = ev R g o I b * g (a i) b := by
    have e1 := congrArg (fun x => g x b) (eig D (simple_RI D hiI))
    have e2 := congrArg (g (a i)) (eig D hb)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at e1 e2
    rw [← e1, ← e2]
    exact Finset.sum_congr rfl fun c _ => by rw [D.symm c b, mul_comm]
  have h5 : g (a i) b = 0 := by
    by_contra hc
    exact h3 (mul_right_cancel₀ hc h4).symm
  rw [h5, zero_smul]

/-- the trace -/
theorem lev_tr (D : RD g R a o h) {J : Finset B} {lam : ℝ} (hJ : ∀ i ∈ J, ∑ b ∈ RI R g o J, g (a i) b • b = lam • a i) : lam * J.card = (RI R g o J).card := by
  have h1 : ∀ i ∈ J, lam = ∑ b ∈ RI R g o J, g (a i) b * g b (o i) := fun i hi => by
    have e1 := congrArg (fun x => g x (o i)) (hJ i hi)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, D.dual, if_true, mul_one] at e1
    exact e1.symm
  have h2 : ∑ i ∈ J, lam = ∑ b ∈ RI R g o J, (1 : ℝ) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hbR, hb0⟩ := mem_RI.1 hb
    rw [← D.one b hbR]
    conv_rhs => arg 1; rw [D.exp b]
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun i hi => ?_) fun i _ => mul_comm _ _
    rw [hb0 i (Finset.mem_sdiff.1 hi).2, zero_mul]
  simpa [mul_comm] using h2

theorem al_eq_one_ge {b : E} {y : B → ℝ} (hy : ∀ i, 0 ≤ y i) {l : B} (hl : y l = 1) : |g b (o l)| ≤ al g o b y := by
  have := le_al (g := g) (o := o) b hy l; rwa [hl, mul_one] at this

/-- **THE RATIO**: `∏ N_j ≤ K ∏ |b|` on the box -/
theorem ratio (D : RD g R a o h) (hh : 0 ≤ h) {p : B → (B → ℝ) → ℝ} {φ : B → (B → ℝ) → E →ₗ[ℝ] ℝ} (S : ∀ j, IsS g R o (p j) (φ j)) (hw : ∀ j, Wall (p j) j) {m0 : ℝ} (hm0 : 0 < m0)
    (hm : ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)|) : ∃ K : ℝ, 0 < K ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → ∏ j, N R (φ j) y ≤ K * ∏ b ∈ R, al g o b y := by
  classical
  set κ : ℝ := m0 / (m0 + ∑ b ∈ R, cb g o b) with hκ
  have hsum : 0 ≤ ∑ b ∈ R, cb g o b := Finset.sum_nonneg fun b _ => cb_nonneg b
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by positivity)]; linarith
  have hκb : ∀ b ∈ R, κ * cb g o b ≤ m0 := fun b hb => by
    have h1 : cb g o b ≤ m0 + ∑ b ∈ R, cb g o b := by
      have := Finset.single_le_sum (f := fun b => cb g o b) (fun b _ => cb_nonneg b) hb
      linarith
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 hm0.le
  set C : ℝ := Real.exp (R.card * Kst g R a o h m0) / κ ^ R.card with hC
  have hC0 : 0 < C := by positivity
  set K₁ : ℝ := (∏ j, N R (φ j) 1 + 1) / ∏ b ∈ R, al g o b 1 with hK₁
  have hal1 : 0 < ∏ b ∈ R, al g o b 1 := Finset.prod_pos fun b hb => D.al_pos hb fun i => one_pos
  have hN1 : 0 ≤ ∏ j, N R (φ j) 1 := Finset.prod_nonneg fun j _ => N_nonneg _ _
  have hK₁0 : 0 < K₁ := by positivity
  have key : ∀ n : ℕ, ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → (Finset.univ.filter fun i => y i ≠ 1).card ≤ n → ∏ j, N R (φ j) y ≤ C ^ n * K₁ * ∏ b ∈ R, al g o b y := by
    intro n
    induction n with
    | zero =>
      intro y hy hy1 hn
      have h1 : y = 1 := by
        funext i
        by_contra hc
        have : i ∈ Finset.univ.filter fun i => y i ≠ 1 := Finset.mem_filter.2 ⟨Finset.mem_univ i, hc⟩
        rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at this
        exact absurd this (Finset.notMem_empty i)
      rw [h1, pow_zero, one_mul, hK₁, div_mul_cancel₀ _ hal1.ne']
      linarith
    | succ n ih =>
      intro y hy hy1 hn
      set I := Finset.univ.filter fun i => y i ≠ 1 with hI
      have hmI : ∀ i, i ∈ I ↔ y i ≠ 1 := fun i => by rw [hI]; simp
      by_cases hne : I.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have h1 := ih y hy hy1 (by rw [← hI, hne]; simp)
        refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ?_ (Nat.le_succ n)) hK₁0.le) (Finset.prod_nonneg fun b hb => (D.al_pos hb hy).le))
        rw [hC, le_div_iff₀ (by positivity), one_mul]
        exact (pow_le_one₀ hκ0.le hκ1).trans (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Kst_nonneg hh m0)))
      obtain ⟨i₀, hi₀⟩ := hne
      set J := lev R g a o I i₀ with hJ
      have hJI : ∀ i ∈ J, i ∈ I := fun i hi => (mem_lev.1 hi).1
      have hi₀J : i₀ ∈ J := mem_lev.2 ⟨hi₀, rfl⟩
      set lam := ev R g o I (a i₀) with hlam
      have hlam0 : 0 ≤ lam := Finset.sum_nonneg fun b _ => sq_nonneg _
      have heig : ∀ i ∈ J, ∑ b ∈ RI R g o J, g (a i) b • b = lam • a i := fun i hi => lev_eig D hi
      have htr := lev_tr D heig
      obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image J y ⟨i₀, hi₀J⟩
      set t := y i₁ with ht
      have ht0 : 0 < t := hy i₁
      have ht1 : t ≤ 1 := hy1 i₁
      set y' := sc J t⁻¹ y with hy'
      have hy'0 : ∀ i, 0 < y' i := sc_pos (inv_pos.2 ht0) hy
      have hy'1 : ∀ i, y' i ≤ 1 := fun i => by
        simp only [hy', sc]; split_ifs with hi
        · rw [inv_mul_le_iff₀ ht0, mul_one]; exact hmax i hi
        · exact hy1 i
      have hback : sc J t y' = y := by
        funext i; simp only [hy', sc]; split_ifs with hi
        · field_simp
        · rfl
      have hcard : (Finset.univ.filter fun i => y' i ≠ 1).card ≤ n := by
        have h1 : (Finset.univ.filter fun i => y' i ≠ 1) ⊆ I.erase i₁ := fun i hi => by
          have hi' : y' i ≠ 1 := (Finset.mem_filter.1 hi).2
          rw [Finset.mem_erase, hmI]
          refine ⟨fun h => hi' ?_, fun h => ?_⟩
          · rw [h]; simp only [hy', sc, hi₁, if_true]; exact inv_mul_cancel₀ ht0.ne'
          · by_cases hiJ : i ∈ J
            · exact (hmI i).1 (hJI i hiJ) h
            · apply hi'; simp only [hy', sc, hiJ, if_false]; exact h
        have h2 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem (hJI _ hi₁)] at h2
        omega
      have hc : ∀ b ∈ R, (∃ i ∈ J, g b (o i) ≠ 0) → (∃ k, k ∉ J ∧ g b (o k) ≠ 0) → ∃ l, l ∉ J ∧ g b (o l) ≠ 0 ∧ y l = 1 := by
        rintro b hb ⟨i, hi, hbi⟩ ⟨k, hk, hbk⟩
        by_contra hcon
        push Not at hcon
        have hbI : b ∈ RI R g o I := mem_RI.2 ⟨hb, fun l hl => by
          by_contra hbl
          exact hcon l (fun h => hl (hJI l h)) hbl (by by_contra h; exact hl ((hmI l).2 h))⟩
        have hkI : k ∈ I := by by_contra h; exact hbk ((mem_RI.1 hbI).2 k h)
        exact hk (mem_lev.2 ⟨hkI, ((ev_supp D hbI hbk).trans (ev_supp D hbI hbi).symm).trans (mem_lev.1 hi).2⟩)
      have hc' : ∀ b ∈ R, (∃ i ∈ J, g b (o i) ≠ 0) → (∃ k, k ∉ J ∧ g b (o k) ≠ 0) → ∃ l, l ∉ J ∧ g b (o l) ≠ 0 ∧ y' l = 1 := fun b hb h1 h2 => by
        obtain ⟨l, h3, h4, h5⟩ := hc b hb h1 h2
        exact ⟨l, h3, h4, by simp only [hy', sc, h3, if_false]; exact h5⟩
      have hNJ : ∀ j ∈ J, N R (φ j) y ≤ Real.exp (lam * Kst g R a o h m0) * Real.exp (lam * Real.log t) * N R (φ j) y' := fun j hj => by
        have := step D hh (S j) (hw j) hm0 hm hj hlam0 heig hy'0 hy'1 hc' ht0 ht1
        rwa [hback] at this
      have hNn : ∀ j, N R (φ j) y ≤ N R (φ j) y' := fun j => N_mono D hh (S j) hy fun i => by
        simp only [hy', sc]; split_ifs with hi
        · rw [← div_eq_inv_mul, le_div_iff₀ ht0]; exact mul_le_of_le_one_right (hy i).le ht1
        · exact le_rfl
      have h1 : ∏ j, N R (φ j) y ≤ (Real.exp (lam * Kst g R a o h m0) * Real.exp (lam * Real.log t)) ^ J.card * ∏ j, N R (φ j) y' := by
        have e1 : ∀ j, N R (φ j) y ≤ (if j ∈ J then Real.exp (lam * Kst g R a o h m0) * Real.exp (lam * Real.log t) else 1) * N R (φ j) y' := fun j => by
          split_ifs with hj
          · exact hNJ j hj
          · rw [one_mul]; exact hNn j
        refine (Finset.prod_le_prod₀ (fun j _ => N_nonneg _ _) fun j _ => e1 j).trans (le_of_eq ?_)
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
      have h2 : (Real.exp (lam * Kst g R a o h m0) * Real.exp (lam * Real.log t)) ^ J.card ≤ Real.exp (R.card * Kst g R a o h m0) * t ^ (RI R g o J).card := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        have e1 : (J.card : ℝ) * (lam * Kst g R a o h m0) = (RI R g o J).card * Kst g R a o h m0 := by rw [← htr]; ring
        have e2 : (J.card : ℝ) * (lam * Real.log t) = (RI R g o J).card * Real.log t := by rw [← htr]; ring
        rw [e1, e2, Real.exp_nat_mul (Real.log t), Real.exp_log ht0]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Kst_nonneg hh m0))) (by positivity)
        exact_mod_cast Finset.card_le_card fun b hb => (mem_RI.1 hb).1
      have h3 : t ^ (RI R g o J).card * κ ^ R.card * ∏ b ∈ R, al g o b y' ≤ ∏ b ∈ R, al g o b y := by
        have e1 : ∀ b ∈ R, (if b ∈ RI R g o J then t else 1) * κ * al g o b y' ≤ al g o b y := fun b hb => by
          have hp := D.al_pos hb hy'0
          split_ifs with hbJ
          · have e2 : al g o b y = t * al g o b y' := by rw [← hback]; exact al_const b J (mem_RI.1 hbJ).2 y' t
            rw [e2, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le hκ1) ht0.le
          · rw [one_mul]
            have hk : ∃ k, k ∉ J ∧ g b (o k) ≠ 0 := by
              by_contra hcon; push Not at hcon
              exact hbJ (mem_RI.2 ⟨hb, hcon⟩)
            by_cases hi : ∃ i ∈ J, g b (o i) ≠ 0
            · obtain ⟨l, hl, hbl, hyl⟩ := hc b hb hi hk
              calc κ * al g o b y' ≤ κ * cb g o b := mul_le_mul_of_nonneg_left (al_le_cb b hy'1) hκ0.le
                _ ≤ m0 := hκb b hb
                _ ≤ |g b (o l)| := hm b hb l hbl
                _ ≤ _ := al_eq_one_ge (fun i => (hy i).le) hyl
            · push Not at hi
              have e2 : al g o b y = al g o b y' := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hiJ : i ∈ J
                · rw [hi i hiJ]; simp
                · simp [hy', sc, hiJ]
              rw [e2]; exact mul_le_of_le_one_left hp.le hκ1
        have e2 := Finset.prod_le_prod₀ (fun b hb => ?_) e1
        · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem, Finset.prod_const] at e2
          rwa [Finset.inter_eq_right.2 fun b hb => (mem_RI.1 hb).1] at e2
        · have hp := (D.al_pos hb hy'0).le
          split_ifs <;> positivity
      have h4 := ih y' hy'0 hy'1 hcard
      have h5 : 0 ≤ ∏ b ∈ R, al g o b y' := Finset.prod_nonneg fun b hb => (D.al_pos hb hy'0).le
      calc ∏ j, N R (φ j) y ≤ _ := h1
        _ ≤ (Real.exp (R.card * Kst g R a o h m0) * t ^ (RI R g o J).card) * (C ^ n * K₁ * ∏ b ∈ R, al g o b y') := mul_le_mul h2 h4 (Finset.prod_nonneg fun j _ => N_nonneg _ _) (by positivity)
        _ = C ^ (n + 1) * K₁ * (t ^ (RI R g o J).card * κ ^ R.card * ∏ b ∈ R, al g o b y') := by rw [pow_succ, hC]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact ⟨C ^ Fintype.card B * K₁, by positivity, fun y hy hy1 => key _ y hy hy1 (Finset.card_le_univ _)⟩

end Real2

end CLFLOWR

open Topology Filter

namespace CLFLOWR

section Real3

variable {B E : Type} [Fintype B] [DecidableEq B] [AddCommGroup E] [Module ℝ E]

variable {g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {R : Finset E} {a o : B → E} {h : ℝ}

theorem ndet {A : Matrix B B ℂ} {x : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ x) : ‖A.det‖ ≤ (Fintype.card B).factorial * x ^ Fintype.card B := by
  have h1 := Matrix.det_le (A := A) (abv := NormedField.toAbsoluteValue ℂ) (x := x) hA
  rw [nsmul_eq_mul] at h1
  exact h1

/-- a linear system with bounded entries and a determinant that is bounded below -/
theorem cram {L : Matrix B B ℂ} {u : B → ℂ} {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) (hL : ∀ i j, ‖L i j‖ ≤ x) (hd : δ ≤ ‖L.det‖) {r : ℝ} (hr : 0 ≤ r) (hu : ∀ i, ‖L.mulVec u i‖ ≤ r * x) (k : B) :
    ‖u k‖ ≤ r * ((Fintype.card B).factorial * x ^ Fintype.card B) / δ := by
  have h1 : L.cramer (L.mulVec u) = L.det • u := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h2 : L.cramer ((r : ℂ) • fun i => if r = 0 then 0 else (r : ℂ)⁻¹ * L.mulVec u i) = L.cramer (L.mulVec u) := by
    congr 1; funext i
    by_cases h0 : r = 0
    · have := hu i; rw [h0, zero_mul] at this
      simp [h0, norm_le_zero_iff.1 this]
    · have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast h0
      simp only [Pi.smul_apply, smul_eq_mul, if_neg h0]; rw [mul_inv_cancel_left₀ hrC]
  have h3 := congrFun (h2.trans h1) k
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.cramer_apply] at h3
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr] at h4
  have h5 : ‖(L.updateCol k fun i => if r = 0 then 0 else (r : ℂ)⁻¹ * L.mulVec u i).det‖ ≤ (Fintype.card B).factorial * x ^ Fintype.card B := ndet fun i j => by
    by_cases hj : j = k
    · subst hj
      rw [Matrix.updateCol_self]
      split_ifs with h0
      · simpa using hx
      · have hr0 : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr, inv_mul_le_iff₀ hr0]
        exact hu i
    · rw [Matrix.updateCol_ne hj]; exact hL i j
  rw [le_div_iff₀ hδ]
  calc ‖u k‖ * δ ≤ ‖u k‖ * ‖L.det‖ := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ = r * _ := by rw [mul_comm, ← h4]
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hr

/-- **THE BOUND ON THE REAL CHAMBER** -/
theorem real_bound (D : RD g R a o h) (hh : 0 ≤ h) {p : B → (B → ℝ) → ℝ} {φ : B → (B → ℝ) → E →ₗ[ℝ] ℝ} (S : ∀ j, IsS g R o (p j) (φ j)) (hw : ∀ j, Wall (p j) j) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdet : ∀ y : B → ℝ, (∀ i, 0 < y i) → c₀ * ∏ b ∈ R, al g o b y ≤ (Matrix.det (Matrix.of fun j k => φ j y (o k))) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → ∀ (u v ε : B → ℂ), (∀ j, ‖ε j‖ = 1) →
      (∀ j, ∑ k, (φ j y (o k) : ℂ) * u k = ε j * starRingEnd ℂ (∑ k, (φ j y (o k) : ℂ) * v k)) → ∀ A : ℝ, 0 ≤ A → (∀ k, ‖v k‖ ≤ A * y k) → ∀ k, ‖u k‖ ≤ C * A * y k := by
  classical
  obtain ⟨m0, hm0, hm⟩ : ∃ m0 : ℝ, 0 < m0 ∧ ∀ b ∈ R, ∀ i, g b (o i) ≠ 0 → m0 ≤ |g b (o i)| := by
    set F := (R ×ˢ (Finset.univ : Finset B)).filter fun q => g q.1 (o q.2) ≠ 0 with hF
    by_cases hne : F.Nonempty
    · refine ⟨F.inf' hne fun q => |g q.1 (o q.2)|, (Finset.lt_inf'_iff hne).2 fun q hq => abs_pos.2 (Finset.mem_filter.1 hq).2, fun b hb i hi => ?_⟩
      exact Finset.inf'_le (f := fun q : E × B => |g q.1 (o q.2)|) (b := (b, i)) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, Finset.mem_univ i⟩, hi⟩)
    · exact ⟨1, one_pos, fun b hb i hi => absurd ⟨(b, i), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, Finset.mem_univ i⟩, hi⟩⟩ hne⟩
  obtain ⟨K, hK, hratio⟩ := ratio D hh S hw hm0 hm
  set x₀ : ℝ := K0 g R o / m0 + ∑ j, ∑ i, |g (o j) (o i)| with hx₀
  have hx1 : 0 ≤ ∑ j, ∑ i, |g (o j) (o i)| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hx2 : 0 ≤ K0 g R o / m0 := div_nonneg K0_nonneg hm0.le
  have hx₀0 : 0 ≤ x₀ := by positivity
  set δ : ℝ := √(c₀ / K) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  set n := Fintype.card B
  refine ⟨n * (n.factorial * x₀ ^ n) / δ, by positivity, fun y hy hy1 u v ε hε huv A hA hv k => ?_⟩
  set M : Matrix B B ℝ := Matrix.of fun j k => φ j y (o k) with hM
  set T : B → ℝ := fun j => √(N R (φ j) y) with hT
  have hprod : 0 < ∏ b ∈ R, al g o b y := Finset.prod_pos fun b hb => D.al_pos hb hy
  have hdet0 : 0 < M.det ^ 2 := lt_of_lt_of_le (by positivity) (hdet y hy)
  have hmem : ∀ j k, |M j k| ≤ x₀ * T j * (y j / y k) := fun j k => by
    by_cases hjk : k = j
    · subst hjk
      rw [div_self (hy k).ne', mul_one]
      have h1 : φ k y (o k) = ∑ i, g (o k) (o i) * φ k y (a i) := by
        conv_lhs => rw [D.exp (o k)]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      calc |M k k| = |∑ i, g (o k) (o i) * φ k y (a i)| := by rw [← h1]; rfl
        _ ≤ ∑ i, |g (o k) (o i)| * T k := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_N _ _ (D.simple i)) (abs_nonneg _))
        _ = (∑ i, |g (o k) (o i)|) * T k := by rw [Finset.sum_mul]
        _ ≤ x₀ * T k := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have := Finset.single_le_sum (f := fun j => ∑ i, |g (o j) (o i)|) (fun j _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
          linarith
    · have h1 := offdiag D hh (S j) hjk (hw j) hy hm0 hm (mul_pos hm0 (hy k)) fun b hb hbj hbk r hr => by
        have h2 := le_al (g := g) (o := o) b (y := Function.update y j r) (fun i => (upd_pos hy j hr i).le) k
        rw [Function.update_of_ne hjk] at h2
        exact (mul_le_mul_of_nonneg_right (hm b hb k hbk) (hy k).le).trans h2
      calc |M j k| ≤ K0 g R o / (m0 * y k) * T j * y j := h1
        _ = K0 g R o / m0 * T j * (y j / y k) := by have := (hy k).ne'; field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) (div_pos (hy j) (hy k)).le
  have hT0 : ∀ j, 0 < T j := fun j => by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => hdet0.ne' ?_
    have h1 : ∀ k, M j k = 0 := fun k => by have := hmem j k; rw [← h0, mul_zero, zero_mul] at this; exact abs_nonpos_iff.1 this
    rw [Matrix.det_eq_zero_of_row_eq_zero j h1]; norm_num
  set L : Matrix B B ℂ := Matrix.of fun j k => ((M j k * y k / (y j * T j) : ℝ) : ℂ) with hL
  have hLe : ∀ j k, ‖L j k‖ ≤ x₀ := fun j k => by
    have hp : 0 < y j * T j := mul_pos (hy j) (hT0 j)
    simp only [hL, Matrix.of_apply]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hy k), abs_of_pos hp, div_le_iff₀ hp]
    calc |M j k| * y k ≤ x₀ * T j * (y j / y k) * y k := mul_le_mul_of_nonneg_right (hmem j k) (hy k).le
      _ = _ := by have := (hy k).ne'; field_simp
  have hLd : δ ≤ ‖L.det‖ := by
    have h1 : L = (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y).map (fun r : ℝ => (r : ℂ)) := by
      ext j k
      simp only [hL, Matrix.of_apply, Matrix.map_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      push_cast; ring
    have h2 : L.det = (((∏ j, (y j * T j)⁻¹) * M.det * ∏ j, y j : ℝ) : ℂ) := by
      rw [h1]
      have h3 := (Complex.ofRealHom.map_det (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y)).symm
      have h4 : (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y).map (fun r : ℝ => (r : ℂ)) = Complex.ofRealHom.mapMatrix (Matrix.diagonal (fun j => (y j * T j)⁻¹) * M * Matrix.diagonal y) := rfl
      rw [h4, h3, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]; rfl
    have hyp : 0 < ∏ j, y j := Finset.prod_pos fun j _ => hy j
    have hTp : 0 < ∏ j, T j := Finset.prod_pos fun j _ => hT0 j
    have h3 : (∏ j, (y j * T j)⁻¹) * M.det * ∏ j, y j = M.det / ∏ j, T j := by
      rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib]; field_simp
    rw [h2, h3, Complex.norm_real, Real.norm_eq_abs, hδ]
    apply Real.sqrt_le_iff.2 ⟨abs_nonneg _, ?_⟩
    rw [sq_abs, div_pow, div_le_div_iff₀ hK (by positivity)]
    have h4 : (∏ j, T j) ^ 2 = ∏ j, N R (φ j) y := by
      rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => Real.sq_sqrt (N_nonneg _ _)
    rw [h4]
    calc c₀ * ∏ j, N R (φ j) y ≤ c₀ * (K * ∏ b ∈ R, al g o b y) := mul_le_mul_of_nonneg_left (hratio y hy hy1) hc₀.le
      _ = (c₀ * ∏ b ∈ R, al g o b y) * K := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hdet y hy) hK.le
  have hmul : ∀ (w : B → ℂ) j, L.mulVec (fun k => w k / y k) j = (∑ k, (φ j y (o k) : ℂ) * w k) / ((y j * T j : ℝ) : ℂ) := fun w j => by
    simp only [Matrix.mulVec, dotProduct, hL, Matrix.of_apply]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : (y k : ℂ) ≠ 0 := by exact_mod_cast (hy k).ne'
    have h2 : ((y j * T j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos (hy j) (hT0 j)).ne'
    have h3 : M j k = φ j y (o k) := rfl
    rw [h3]; push_cast at h2 ⊢; field_simp
  have h1 : ∀ j, ‖L.mulVec (fun k => u k / y k) j‖ ≤ n * A * x₀ := fun j => by
    have h2 : ‖L.mulVec (fun k => u k / y k) j‖ = ‖L.mulVec (fun k => v k / y k) j‖ := by
      rw [hmul, hmul, huv, norm_div, norm_div, norm_mul, hε, one_mul, RCLike.norm_conj]
    rw [h2]
    calc ‖L.mulVec (fun k => v k / y k) j‖ ≤ ∑ k, ‖L j k * (v k / y k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : B, x₀ * A := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        refine mul_le_mul (hLe j k) ?_ (norm_nonneg _) hx₀0
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy k).le, div_le_iff₀ (hy k)]; exact hv k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 := cram hx₀0 hδ0 hLe hLd (by positivity : 0 ≤ (n : ℝ) * A) h1 k
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hy k).le, div_le_iff₀ (hy k)] at h2
  refine h2.trans (le_of_eq ?_)
  ring

end Real3

end CLFLOWR

namespace CLFLOWR

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL

open Topology Filter

section Br

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem omd (hω : F8.IsFundamentalWeights M ω) (i j : B) : gf (simpleRoot j) (ω i) = if i = j then 1 else 0 := (hω i j).trans (if_congr eq_comm rfl rfl)

theorem om_coord (hω : F8.IsFundamentalWeights M ω) (b : B →₀ ℝ) (i : B) : gf b (ω i) = b i := by
  rw [gf_sum, Finset.sum_eq_single i (fun j _ hj => by rw [omd hω i j, if_neg (Ne.symm hj), mul_zero]) fun h => absurd (Finset.mem_univ i) h, omd hω i i, if_pos rfl, mul_one]

theorem rd (hM : IsIrreducible M) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) : RD gf (CLSOL.RR cs) (fun i => simpleRoot i) ω (χ.order : ℝ) where
  symm := fun x y => F16.Glue.geometricForm_comm x y
  pos := fun x hx => F16.Glue.geometricForm_pos cs x hx
  one := fun b hb => CLSOL.one_RR cs hb
  refl := fun b hb c hc => CLSOL.refl_RR cs hb hc
  simple := fun i => CLSOL.simple_RR cs i
  dual := fun i j => by rw [omd hω j i]; exact if_congr eq_comm rfl rfl
  sign := fun b hb => by
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact Or.inl fun i => by rw [om_coord hω]; exact h i
    · exact Or.inr fun i => by rw [om_coord hω]; exact h i
  exp := fun x => by
    conv_lhs => rw [vec_sum x]
    exact Finset.sum_congr rfl fun i _ => by rw [om_coord hω]
  cas := fun y => CLSOL.casimir cs hM χ y

/-- the point with the coordinates `y` -/
noncomputable def Yo (ω : B → B →₀ ℝ) (y : B → ℝ) : B →₀ ℝ := ∑ i, y i • ω i

theorem gf_Yo (b : B →₀ ℝ) (y : B → ℝ) : gf b (Yo ω y) = lv gf ω b y := by
  simp only [Yo, lv, map_sum, map_smul, smul_eq_mul, mul_comm]

theorem gf_Yo_simple (hω : F8.IsFundamentalWeights M ω) (y : B → ℝ) (i : B) : gf (simpleRoot i) (Yo ω y) = y i := by
  rw [gf_Yo, lv, Finset.sum_eq_single i (fun j _ hj => by rw [omd hω j i, if_neg hj, zero_mul]) fun h => absurd (Finset.mem_univ i) h, omd hω i i, if_pos rfl, one_mul]

theorem Yo_line (y η : B → ℝ) (t : ℝ) : Yo ω (y + t • η) = Yo ω y + t • Yo ω η := by
  simp only [Yo, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [add_smul, mul_smul]

theorem Yo_oCh (hω : F8.IsFundamentalWeights M ω) {y : B → ℝ} (hy : ∀ i, 0 < y i) : (Yo ω y : B → ℝ) ∈ oCh M := fun j => by rw [prR_coe, gf_Yo_simple hω]; exact hy j

theorem Yo_cCh (hω : F8.IsFundamentalWeights M ω) {y : B → ℝ} (hy : ∀ i, 0 ≤ y i) : (Yo ω y : B → ℝ) ∈ cCh M := fun j => by rw [prR_coe, gf_Yo_simple hω]; exact hy j

theorem Yo_tube (hω : F8.IsFundamentalWeights M ω) {y : B → ℝ} (hy : ∀ i, 0 < y i) : cv (Yo ω y) ∈ OBEDGE.tube M := re2c_tube.2 (Yo_oCh hω hy)

/-- the gradient of `p_j` at the real point `y` -/
noncomputable def gr (ω : B → B →₀ ℝ) (f : (B → ℂ) → ℂ) (y : B → ℝ) : (B →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun v := (fderiv ℂ f (cv (Yo ω y)) (cv v)).re
  map_add' v w := by rw [cv_add, map_add, Complex.add_re]
  map_smul' r v := by rw [cv_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl

/-- the value of `p_j` at the real point `y` -/
noncomputable def vl (ω : B → B →₀ ℝ) (f : (B → ℂ) → ℂ) (y : B → ℝ) : ℝ := (f (cv (Yo ω y))).re

/-- the gradient is real -/
theorem gr_real (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) (j : B) {y : B → ℝ} (hy : ∀ i, 0 < y i) (v : B →₀ ℝ) : fderiv ℂ (p j) (cv (Yo ω y)) (cv v) = ((gr ω (p j) y v : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have h1 := real_grad cs (E.bv j).1 (isOpen_oCh hφ) (fun x hx => E.re j x fun i => (hx i).le) (fun x hx => ((E.rs j).diff x hx).1) (Yo_oCh hω hy) v
  have h2 : fderiv ℂ (p j) (cv (Yo ω y)) (cv v) = ((fderiv ℝ (q j) (Yo ω y) v : ℝ) : ℂ) := h1
  show _ = (((fderiv ℂ (p j) (cv (Yo ω y)) (cv v)).re : ℝ) : ℂ)
  rw [h2, Complex.ofReal_re]

theorem line_der (y η : B → ℝ) (t : ℝ) : HasDerivAt (fun t : ℝ => cv (Yo ω (y + t • η))) (cv (Yo ω η)) t := by
  have h1 : (fun t : ℝ => cv (Yo ω (y + t • η))) = fun t : ℝ => cv (Yo ω y) + t • cv (Yo ω η) := by
    funext t; rw [Yo_line, cv_add, cv_smul]; rfl
  rw [h1]
  simpa using ((hasDerivAt_id t).smul_const (cv (Yo ω η))).const_add (cv (Yo ω y))

/-- the derivative of a derivative of a solution along a curve -/
theorem sol_dd {f : (B → ℂ) → ℂ} {γ : ℝ → B → ℂ} {ξ : B → ℂ} {t : ℝ} (hf : IsSol cs χ f (γ t)) (hγ : HasDerivAt γ ξ t) (v : B → ℂ) :
    HasDerivAt (fun t : ℝ => fderiv ℂ f (γ t) v) (∑ b ∈ PR cs, pr M b ξ * pr M b v / pr M b (γ t) * fderiv ℂ f (γ t) (cv b)) t := by
  have h1 := (isSol_iff cs χ).1 hf
  rw [← (h1.2.self_of_nhds).1 ξ v]
  have h2 : DifferentiableAt ℂ (fun w => fderiv ℂ f w v) (γ t) := (h1.1.fderiv.differentiableAt).clm_apply (differentiableAt_const v)
  exact (h2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ

/-- sums over the positive roots -/
theorem half_sum (F : (B →₀ ℝ) → ℂ) (hF : ∀ u, F (-u) = F u) : ∑ b ∈ PR cs, F b = 1 / 2 * ∑ b ∈ CLSOL.RR cs, F b := by
  rw [← sum_PR cs F, CLSOL.pos_sum cs F hF, smul_eq_mul]

theorem iss (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) (j : B) : IsS gf (CLSOL.RR cs) ω (vl ω (p j)) (gr ω (p j)) where
  dφ := fun y η t ht v => by
    have hz := (E.bv j).1 _ (Yo_tube hω ht)
    have h1 := sol_dd cs (γ := fun t : ℝ => cv (Yo ω (y + t • η))) hz (line_der y η t) (cv v)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    rw [half_sum cs (fun b => pr M b (cv (Yo ω η)) * pr M b (cv v) / pr M b (cv (Yo ω (y + t • η))) * fderiv ℂ (p j) (cv (Yo ω (y + t • η))) (cv b)) fun u => by
      simp only [pr_neg, cv_neg, map_neg]; ring]
    have h3 : ∀ b ∈ CLSOL.RR cs, pr M b (cv (Yo ω η)) * pr M b (cv v) / pr M b (cv (Yo ω (y + t • η))) * fderiv ℂ (p j) (cv (Yo ω (y + t • η))) (cv b) =
        ((lv gf ω b η / lv gf ω b (y + t • η) * gf b v * gr ω (p j) (y + t • η) b : ℝ) : ℂ) := fun b _ => by
      rw [gr_real cs hω E j ht, pr_cv, pr_cv, pr_cv, gf_Yo, gf_Yo]; push_cast; ring
    rw [Finset.sum_congr rfl h3, ← Complex.ofReal_sum]
    simp only [Complex.reCLM_apply]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  dp := fun y η t ht => by
    have hz := (E.bv j).1 _ (Yo_tube hω ht)
    have h1 := (hz.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (line_der y η t)
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    show (gr ω (p j) (y + t • η)) (Yo ω η) = _
    rw [Yo, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem wal (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) (j : B) : Wall (vl ω (p j)) j := by
  intro y hy
  have hc : Continuous fun r : ℝ => (Yo ω (Function.update y j r) : B → ℝ) := by
    refine continuous_pi fun k => ?_
    simp only [Yo, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun i _ => ?_
    have h0 : Continuous fun a : ℝ => Function.update y j a := continuous_const.update j continuous_id
    have h1 : Continuous fun a : ℝ => Function.update y j a i := (continuous_apply i).comp h0
    exact h1.mul continuous_const
  have h0 : ∀ i, 0 ≤ Function.update y j 0 i := fun i => by
    by_cases hi : i = j
    · subst hi; simp
    · simpa [hi] using (hy i).le
  have h1 := ((E.rs j).cont _ (Yo_cCh hω h0))
  have h2 : q j (Yo ω (Function.update y j 0)) = 0 := E.wall j _ (Yo_cCh hω h0) (by rw [prR_coe, gf_Yo_simple hω]; simp)
  have h3 : Tendsto (fun r : ℝ => q j (Yo ω (Function.update y j r))) (𝓝[>] 0) (𝓝 0) := by
    have h4 := h1.tendsto
    rw [h2] at h4
    refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact Yo_cCh hω fun i => (upd_pos hy j hr i).le
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h5 := E.re j _ (Yo_cCh hω fun i => (upd_pos hy j hr i).le)
  show _ = (p j (re2c (Yo ω (Function.update y j r)))).re
  rw [h5, Complex.ofReal_re]

theorem prod_RR {F : (B →₀ ℝ) → ℝ} (hF : ∀ b, F (-b) = F b) : ∏ b ∈ CLSOL.RR cs, F b = (∏ b ∈ PR cs, F b) ^ 2 := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (CLSOL.RR cs) IsNonneg F, sq]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext b; rw [Finset.mem_filter, mem_PR, CLSOL.mem_RR]
  · refine Finset.prod_nbij' (fun b => -b) (fun b => -b) (fun b hb => ?_) (fun b hb => ?_) (fun b _ => neg_neg b) (fun b _ => neg_neg b) fun b _ => (hF b).symm
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
      have h3 := CLSOL.neg_RR cs h1
      refine (mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 h3, fun i => ?_⟩
      rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 h1)).1 with h | h
      · exact absurd h h2
      · have := h i; simpa using this
    · have h1 := (mem_PR cs).1 hb
      refine Finset.mem_filter.2 ⟨CLSOL.neg_RR cs ((CLSOL.mem_RR cs).2 h1.1), fun h => ne_PR cs hb ?_⟩
      ext i
      have h3 := h i
      rw [Finsupp.neg_apply] at h3
      exact le_antisymm (by simpa using h3) (h1.2 i)

theorem norm_prodF (z : B → ℂ) : ‖CLSOL.prodF cs z‖ = ∏ b ∈ PR cs, ‖pr M b z‖ := by
  classical
  have h1 : CLSOL.prodF cs z = ∏ b ∈ PR cs, pr M b z := by
    rw [CLSOL.prodF, PR, Finset.prod_filter, ← Finset.prod_coe_sort (aPos cs)]
  rw [h1, norm_prod]

theorem inv_tube (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) : (fderiv ℂ (fun y i => p i y) z).IsInvertible :=
  CLBOUND.frame_tube cs χ hM E.bv (fun F hF => ⟨fun i => F (cv (ω i)), CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) hF⟩) hz

theorem dpi (E : EB cs χ ω p q) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) (v : B → ℂ) (j : B) : fderiv ℂ (fun y i => p i y) z v j = fderiv ℂ (p j) z v :=
  fd_coord (G := fun y i => p i y) (fun i => ((E.bv i).1 z hz).1.differentiableAt) v j

theorem cvs (v : B → ℂ) : v = ∑ i, v i • cv (simpleRoot i) := by
  funext k; simp [cv_simple, Finset.sum_apply, Pi.single_apply]

theorem Jm_ne (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) : (CLSOL.Jm p z).det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨L, hL⟩ := inv_tube cs hM hω E hz
  refine hv (L.injective ?_)
  rw [map_zero]
  funext j
  have h2 : L v j = fderiv ℂ (p j) z v := by rw [← dpi cs E hz, ← hL]; rfl
  rw [h2]
  refine Eq.trans ?_ (congrFun h1 j)
  conv_lhs => rw [cvs v]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, CLSOL.Jm, Matrix.of_apply, map_smul, smul_eq_mul, cv_simple, mul_comm]

theorem det_low (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) →
    c₀ * ∏ b ∈ CLSOL.RR cs, al gf ω b y ≤ (Matrix.det (Matrix.of fun j k => gr ω (p j) y (ω k))) ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := CLSOL.det_const cs χ isOpen_tube convex_tube (noMirror_tube cs) (p := p) fun i z hz => (E.bv i).1 z hz
  have hc0 : c ≠ 0 := fun h0 => by
    have hz := Yo_tube (y := fun _ => 1) hω fun _ => one_pos
    have := hc _ hz
    rw [h0, zero_mul] at this
    exact Jm_ne cs hM hω E hz this
  set Ω : Matrix B B ℂ := Matrix.of fun i k => ((ω k i : ℝ) : ℂ) with hΩ
  have hΩ0 : Ω.det ≠ 0 := by
    refine Matrix.det_ne_zero_of_left_inverse (B := Matrix.of fun l i => ((gf (simpleRoot l) (simpleRoot i) : ℝ) : ℂ)) ?_
    ext l k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : gf (simpleRoot l) (ω k) = ∑ i, ω k i * gf (simpleRoot l) (simpleRoot i) := by
      conv_lhs => rw [vec_sum (ω k)]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [omd hω k l] at h1
    simp only [hΩ, Matrix.of_apply]
    rw [show (∑ i, ((gf (simpleRoot l) (simpleRoot i) : ℝ) : ℂ) * ((ω k i : ℝ) : ℂ)) = ((∑ i, ω k i * gf (simpleRoot l) (simpleRoot i) : ℝ) : ℂ) by push_cast; exact Finset.sum_congr rfl fun i _ => mul_comm _ _, ← h1]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [if_neg hkl, if_neg (Ne.symm hkl)]; simp
  refine ⟨(‖c‖ * ‖Ω.det‖) ^ 2, by positivity, fun y hy => le_of_eq ?_⟩
  set z := cv (Yo ω y) with hzd
  have hz : z ∈ OBEDGE.tube M := Yo_tube hω hy
  have h1 : (Matrix.of fun j k => gr ω (p j) y (ω k)).map (fun r : ℝ => (r : ℂ)) = CLSOL.Jm p z * Ω := by
    ext j k
    rw [Matrix.map_apply, Matrix.of_apply, ← gr_real cs hω E j hy, Matrix.mul_apply]
    conv_lhs => rw [cv_sum (ω k)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm, cv_simple]; rfl
  have h2 : (((Matrix.of fun j k => gr ω (p j) y (ω k)).det : ℝ) : ℂ) = (CLSOL.Jm p z * Ω).det := by
    rw [← h1]; exact Complex.ofRealHom.map_det _
  have h3 := congrArg norm h2
  rw [Complex.norm_real, Matrix.det_mul, hc z hz, norm_mul, norm_mul, norm_prodF] at h3
  rw [← sq_abs (Matrix.det _), ← Real.norm_eq_abs, h3]
  have D := rd cs hM χ hω
  have h4 : ∏ b ∈ CLSOL.RR cs, al gf ω b y = ∏ b ∈ CLSOL.RR cs, ‖pr M b z‖ := Finset.prod_congr rfl fun b hb => by
    obtain ⟨s, hs, h5⟩ := D.sg hb
    rw [hzd, pr_cv, Complex.norm_real, gf_Yo, h5, norm_mul, Real.norm_of_nonneg (al_nonneg b fun i => (hy i).le)]
    rcases hs with rfl | rfl <;> simp
  rw [h4, prod_RR cs (F := fun b => ‖pr M b z‖) fun b => by rw [pr_neg, norm_neg]]
  ring

theorem ex_om (hM : IsIrreducible M) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (hin : ∀ z : B → ℂ, (∀ i, pr M (simpleRoot i) z = 0) → z = 0) (v : B → ℂ) : v = ∑ k, pr M (simpleRoot k) v • cv (ω k) := by
  refine sub_eq_zero.1 (hin _ fun i => ?_)
  rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single i (fun k _ hk => by rw [map_smul, pr_cv, omd hω k i, if_neg hk]; simp) fun h => absurd (Finset.mem_univ i) h]
  rw [map_smul, pr_cv, omd hω i i, if_pos rfl]; simp

/-- **the bound at the real points with coordinates at most 1** -/
theorem chamber (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) (hin : ∀ z : B → ℂ, (∀ i, pr M (simpleRoot i) z = 0) → z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : B → ℝ, (∀ i, 0 < y i) → (∀ i, y i ≤ 1) → ∀ (u v ε : B → ℂ), (∀ j, ‖ε j‖ = 1) →
      (∀ j, fderiv ℂ (p j) (cv (Yo ω y)) (∑ k, u k • cv (ω k)) = ε j * starRingEnd ℂ (fderiv ℂ (p j) (cv (Yo ω y)) (∑ k, v k • cv (ω k)))) →
      ∀ A : ℝ, 0 ≤ A → (∀ k, ‖v k‖ ≤ A * y k) → ∀ k, ‖u k‖ ≤ C * A * y k := by
  obtain ⟨c₀, hc₀, hdet⟩ := det_low cs hM hω E
  obtain ⟨C, hC, h1⟩ := real_bound (rd cs hM χ hω) (Nat.cast_nonneg _) (iss cs hω E) (wal cs hω E) hc₀ hdet
  refine ⟨C, hC, fun y hy hy1 u v ε hε huv => h1 y hy hy1 u v ε hε fun j => ?_⟩
  have h2 : ∀ w : B → ℂ, fderiv ℂ (p j) (cv (Yo ω y)) (∑ k, w k • cv (ω k)) = ∑ k, ((gr ω (p j) y (ω k) : ℝ) : ℂ) * w k := fun w => by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, gr_real cs hω E j hy, smul_eq_mul, mul_comm]
  rw [← h2, ← h2]; exact huv j

end Br

end CLFLOWR

namespace CLFLOWR

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL

open Topology Filter

/-- two terms that differ by a reflection -/
theorem pairb {x x' v v' z z' : ℂ} {K A β : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hz : z ≠ 0) (hz' : z' ≠ 0) (h1 : ‖x‖ ≤ K * ‖z‖) (h2 : ‖x'‖ ≤ K * ‖z'‖) (h3 : ‖v‖ ≤ A * ‖z‖) (h4 : ‖v'‖ ≤ A * ‖z'‖)
    (h5 : ‖x - x'‖ ≤ 2 * K * β) (h6 : ‖v - v'‖ ≤ 2 * A * β) (h7 : ‖z - z'‖ ≤ 2 * β) : ‖x * v / z - x' * v' / z'‖ ≤ 6 * K * A * β := by
  have key : ∀ {x x' v v' z z' : ℂ}, z ≠ 0 → z' ≠ 0 → ‖x'‖ ≤ K * ‖z'‖ → ‖v‖ ≤ A * ‖z‖ → ‖v'‖ ≤ A * ‖z'‖ → ‖x - x'‖ ≤ 2 * K * β → ‖v - v'‖ ≤ 2 * A * β → ‖z - z'‖ ≤ 2 * β → ‖z'‖ ≤ ‖z‖ →
      ‖x * v / z - x' * v' / z'‖ ≤ 6 * K * A * β := by
    intro x x' v v' z z' hz hz' h2 h3 h4 h5 h6 h7 h8
    have n1 := norm_pos_iff.2 hz
    have n2 := norm_pos_iff.2 hz'
    have e1 : x * v / z - x' * v' / z' = (x - x') * (v / z) + x' / z * (v - v') + x' / z * (v' / z') * (z' - z) := by field_simp; ring
    have a1 : ‖v / z‖ ≤ A := by rw [norm_div, div_le_iff₀ n1]; exact h3
    have a2 : ‖x' / z‖ ≤ K := by rw [norm_div, div_le_iff₀ n1]; exact h2.trans (mul_le_mul_of_nonneg_left h8 hK)
    have a3 : ‖v' / z'‖ ≤ A := by rw [norm_div, div_le_iff₀ n2]; exact h4
    have a4 : ‖z' - z‖ ≤ 2 * β := by rw [norm_sub_rev]; exact h7
    rw [e1]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have b1 := mul_le_mul h5 a1 (norm_nonneg _) (by positivity)
    have b2 := mul_le_mul a2 h6 (norm_nonneg _) hK
    have b3 := mul_le_mul (mul_le_mul a2 a3 (norm_nonneg _) hK) a4 (norm_nonneg _) (by positivity)
    linarith
  rcases le_total ‖z'‖ ‖z‖ with h | h
  · exact key hz hz' h2 h3 h4 h5 h6 h7 h
  · rw [norm_sub_rev]
    exact key hz' hz h1 h4 h3 (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) h

section Tr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem form_le_one {b u : B →₀ ℝ} (hb : b ∈ CLSOL.RR cs) (hu : u ∈ CLSOL.RR cs) : |gf b u| ≤ 1 := by
  have hn : ∀ x : B →₀ ℝ, 0 ≤ gf x x := fun x => by
    by_cases h : x = 0
    · rw [h]; simp
    · exact (F16.Glue.geometricForm_pos cs x h).le
  have h1 := hn (b + u)
  have h2 := hn (b - u)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, CLSOL.one_RR cs hb, CLSOL.one_RR cs hu, F16.Glue.geometricForm_comm u b] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem pr_add (u v : B →₀ ℝ) (z : B → ℂ) : pr M (u + v) z = pr M u z + pr M v z := by
  rw [pr_sum, pr_sum u, pr_sum v, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.add_apply]; push_cast; ring

theorem pr_smul (r : ℝ) (v : B →₀ ℝ) (z : B → ℂ) : pr M (r • v) z = (r : ℂ) * pr M v z := by
  rw [pr_sum, pr_sum v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; ring

/-- **the connection is bounded in the norm of the roots** -/
theorem conn {z ξ v : B → ℂ} {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hz : ∀ u ∈ CLSOL.RR cs, pr M u z ≠ 0) (h1 : ∀ u ∈ CLSOL.RR cs, ‖pr M u ξ‖ ≤ K * ‖pr M u z‖) (h2 : ∀ u ∈ CLSOL.RR cs, ‖pr M u v‖ ≤ A * ‖pr M u z‖)
    {b : B →₀ ℝ} (hb : b ∈ CLSOL.RR cs) : ‖∑ u ∈ CLSOL.RR cs, pr M u ξ * pr M u v / pr M u z * (gf b u : ℂ)‖ ≤ (CLSOL.RR cs).card * (3 * K * A) * ‖pr M b z‖ := by
  set F : (B →₀ ℝ) → ℂ := fun u => pr M u ξ * pr M u v / pr M u z with hF
  let s : (B →₀ ℝ) → B →₀ ℝ := fun u => u - (2 * gf b u) • b
  have hs : ∀ u ∈ CLSOL.RR cs, s u ∈ CLSOL.RR cs := fun u hu => CLSOL.refl_RR cs hb hu
  have hgs : ∀ u, gf b (s u) = -gf b u := fun u => by simp only [s, map_sub, map_smul, CLSOL.one_RR cs hb, smul_eq_mul]; ring
  have hss : ∀ u, s (s u) = u := fun u => by
    show s u - (2 * gf b (s u)) • b = u
    rw [hgs]; simp only [s]; module
  have e1 : ∑ u ∈ CLSOL.RR cs, F u * (gf b u : ℂ) = ∑ u ∈ CLSOL.RR cs, -(F (s u) * (gf b u : ℂ)) := by
    refine Finset.sum_nbij' s s hs hs (fun u _ => hss u) (fun u _ => hss u) fun u _ => ?_
    rw [hss, hgs]; push_cast; ring
  have e2 : (2 : ℂ) * ∑ u ∈ CLSOL.RR cs, F u * (gf b u : ℂ) = ∑ u ∈ CLSOL.RR cs, (F u - F (s u)) * (gf b u : ℂ) := by
    rw [two_mul]; nth_rewrite 2 [e1]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by ring
  have hps : ∀ u (w : B → ℂ), pr M u w - pr M (s u) w = 2 * (gf b u : ℂ) * pr M b w := fun u w => by
    simp only [s]
    rw [sub_eq_add_neg u, ← neg_smul, pr_add, pr_smul]; push_cast; ring
  have e3 : ∀ u ∈ CLSOL.RR cs, ‖(F u - F (s u)) * (gf b u : ℂ)‖ ≤ 6 * K * A * ‖pr M b z‖ := fun u hu => by
    have hg := form_le_one cs hb hu
    have hg' : ‖(gf b u : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact hg
    have h3 : ‖F u - F (s u)‖ ≤ 6 * K * A * ‖pr M b z‖ := by
      have hd : ∀ (w : B → ℂ) (C : ℝ), ‖pr M b w‖ ≤ C * ‖pr M b z‖ → ‖pr M u w - pr M (s u) w‖ ≤ 2 * C * ‖pr M b z‖ := fun w C hw => by
        rw [hps, norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖(gf b u : ℂ)‖ * ‖pr M b w‖ ≤ 2 * 1 * (C * ‖pr M b z‖) := mul_le_mul (mul_le_mul_of_nonneg_left hg' (by norm_num)) hw (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      refine pairb hK hA (norm_nonneg _) (hz u hu) (hz _ (hs u hu)) (h1 u hu) (h1 _ (hs u hu)) (h2 u hu) (h2 _ (hs u hu)) (hd ξ K (h1 b hb)) (hd v A (h2 b hb)) ?_
      have := hd z 1 (by rw [one_mul])
      rwa [mul_one] at this
    rw [norm_mul]
    calc _ ≤ 6 * K * A * ‖pr M b z‖ * 1 := mul_le_mul h3 hg' (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have e4 := (norm_sum_le _ _).trans (Finset.sum_le_sum e3)
  rw [← e2, norm_mul, Complex.norm_ofNat, Finset.sum_const, nsmul_eq_mul] at e4
  linarith

/-- the derivative of `df(v)` when the point and the vector move -/
theorem sol_dd2 {f : (B → ℂ) → ℂ} {γ v : ℝ → B → ℂ} {ξ w : B → ℂ} {t : ℝ} (hf : IsSol cs χ f (γ t)) (hγ : HasDerivAt γ ξ t) (hv : HasDerivAt v w t) :
    HasDerivAt (fun t : ℝ => fderiv ℂ f (γ t) (v t)) (∑ b ∈ PR cs, pr M b ξ * pr M b (v t) / pr M b (γ t) * fderiv ℂ f (γ t) (cv b) + fderiv ℂ f (γ t) w) t := by
  have h1 : HasDerivAt (fun t : ℝ => fderiv ℂ f (γ t)) ((fderiv ℂ (fderiv ℂ f) (γ t)) ξ) t := ((hf.1.fderiv.differentiableAt).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  have h2 : (fderiv ℂ (fderiv ℂ f) (γ t)) ξ (v t) = ∑ b ∈ PR cs, pr M b ξ * pr M b (v t) / pr M b (γ t) * fderiv ℂ f (γ t) (cv b) := by
    have h3 := sol_dd cs hf hγ (v t)
    have h4 : HasDerivAt (fun s : ℝ => fderiv ℂ f (γ s) (v t)) ((fderiv ℂ (fderiv ℂ f) (γ t)) ξ (v t)) t :=
      ((ContinuousLinearMap.apply ℂ ℂ (v t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1
    exact h4.unique h3
  rw [← h2]
  have h5 : HasDerivAt (fun t : ℝ => (fderiv ℂ f (γ t)).restrictScalars ℝ) (((fderiv ℂ (fderiv ℂ f) (γ t)) ξ).restrictScalars ℝ) t :=
    (ContinuousLinearMap.restrictScalarsL ℂ (B → ℂ) ℂ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h1
  exact h5.clm_apply hv

/-- the flat vector field with the constant values `l` in the edge basis -/
noncomputable def fv (p : B → (B → ℂ) → ℂ) (l : B → ℂ) (z : B → ℂ) : B → ℂ := (fderiv ℂ (fun y i => p i y) z).inverse l

theorem fv_spec (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) (l : B → ℂ) {z : B → ℂ} (hz : z ∈ OBEDGE.tube M) (j : B) : fderiv ℂ (p j) z (fv p l z) = l j := by
  obtain ⟨L, hL⟩ := inv_tube cs hM hω E hz
  rw [← dpi cs E hz, fv, ← hL, ContinuousLinearMap.inverse_equiv]
  show L (L.symm l) j = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem fv_uniq (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {z v w : B → ℂ} (hz : z ∈ OBEDGE.tube M) (h : ∀ j, fderiv ℂ (p j) z v = fderiv ℂ (p j) z w) : v = w := by
  obtain ⟨L, hL⟩ := inv_tube cs hM hω E hz
  refine L.injective (funext fun j => ?_)
  have h2 : ∀ v, L v j = fderiv ℂ (p j) z v := fun v => by rw [← dpi cs E hz, ← hL]; rfl
  rw [h2, h2, h]

theorem fv_der (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) (l : B → ℂ) {γ : ℝ → B → ℂ} {ξ : B → ℂ} {t : ℝ} (hγ : HasDerivAt γ ξ t) (hz : ∀ᶠ s in 𝓝 t, γ s ∈ OBEDGE.tube M) :
    HasDerivAt (fun t => fv p l (γ t)) (-∑ b ∈ PR cs, (pr M b ξ * pr M b (fv p l (γ t)) / pr M b (γ t)) • cv b) t := by
  have hzt := hz.self_of_nhds
  have h1 : DifferentiableAt ℂ (fv p l) (γ t) := by
    obtain ⟨L, hL⟩ := inv_tube cs hM hω E hzt
    have h2 : AnalyticAt ℂ (fun y i => p i y) (γ t) := AnalyticAt.pi fun i => ((E.bv i).1 _ hzt).1
    have h3 : ContDiffAt ℂ 1 ContinuousLinearMap.inverse (fderiv ℂ (fun y i => p i y) (γ t)) := by rw [← hL]; exact contDiffAt_map_inverse L
    have h4 : DifferentiableAt ℂ (fun z => (fderiv ℂ (fun y i => p i y) z).inverse) (γ t) := (h3.differentiableAt one_ne_zero).comp _ h2.fderiv.differentiableAt
    exact h4.clm_apply (differentiableAt_const l)
  have h2 : HasDerivAt (fun t => fv p l (γ t)) (fderiv ℂ (fv p l) (γ t) ξ) t := (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  refine h2.congr_deriv (fv_uniq cs hM hω E hzt fun j => ?_)
  have h3 := sol_dd2 cs ((E.bv j).1 _ hzt) hγ h2
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℂ (p j) (γ t) (fv p l (γ t))) 0 t := (hasDerivAt_const t (l j)).congr_of_eventuallyEq (hz.mono fun s hs => fv_spec cs hM hω E l hs j)
  have h5 := h3.unique h4
  rw [map_neg, map_sum]
  simp only [map_smul, smul_eq_mul]
  linear_combination h5

/-- **transport from `x` to `x + iy`** -/
theorem trans (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 < C ∧ ∀ x y : B →₀ ℝ, (∀ i, 0 < gf (simpleRoot i) x) → (∀ b ∈ PR cs, |gf b y| ≤ K * gf b x) →
    ∀ (l : B → ℂ) (A : ℝ), 0 ≤ A → ((∀ b ∈ PR cs, ‖pr M b (fv p l (cv x))‖ ≤ A * gf b x) → ∀ b ∈ PR cs, ‖pr M b (fv p l (ptt x y))‖ ≤ C * A * gf b x) ∧
      ((∀ b ∈ PR cs, ‖pr M b (fv p l (ptt x y))‖ ≤ A * gf b x) → ∀ b ∈ PR cs, ‖pr M b (fv p l (cv x))‖ ≤ C * A * gf b x) := by
  set c : ℝ := (CLSOL.RR cs).card * (3 * K) * (1 + K) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨Real.exp c, Real.exp_pos _, fun x y hx hxy l A hA => ?_⟩
  have hbx : ∀ b ∈ PR cs, 0 < gf b x := fun b hb => gf_pos cs hb hx
  let γ : ℝ → B → ℂ := fun s => ptt x (s • y)
  have hγr : ∀ s b, pr M b (γ s) = ((gf b x : ℝ) : ℂ) + Complex.I * ((s * gf b y : ℝ) : ℂ) := fun s b => by rw [pr_ptt, map_smul, smul_eq_mul]
  have hγt : ∀ s, γ s ∈ OBEDGE.tube M := fun s i => by rw [hγr]; simpa using hx i
  have hγd : ∀ s, HasDerivAt γ (Complex.I • cv y) s := fun s => by
    have h1 : γ = fun s : ℝ => cv x + s • (Complex.I • cv y) := by funext s; simp only [γ, ptt, cv_smul]; rw [smul_comm]; rfl
    rw [h1]
    simpa using ((hasDerivAt_id s).smul_const (Complex.I • cv y)).const_add (cv x)
  have hlow : ∀ s, ∀ b ∈ PR cs, gf b x ≤ ‖pr M b (γ s)‖ := fun s b hb => by
    have h1 := Complex.abs_re_le_norm (pr M b (γ s))
    rw [hγr] at h1 ⊢
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero] at h1
    exact (le_abs_self _).trans h1
  have hup : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ PR cs, ‖pr M b (γ s)‖ ≤ (1 + K) * gf b x := fun s hs b hb => by
    rw [hγr]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hbx b hb).le, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, add_mul, one_mul]
    have := mul_le_mul hs.2 (hxy b hb) (abs_nonneg _) zero_le_one
    linarith
  let Y : ℝ → (PR cs → ℂ) := fun s b => pr M b.1 (fv p l (γ s)) / ((gf b.1 x : ℝ) : ℂ)
  let Y' : ℝ → (PR cs → ℂ) := fun s b => pr M b.1 (-∑ u ∈ PR cs, (pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s)) • cv u) / ((gf b.1 x : ℝ) : ℂ)
  have hY : ∀ s, HasDerivAt Y (Y' s) s := fun s => hasDerivAt_pi.2 fun b => by
    have h1 := fv_der cs hM hω E l (hγd s) (Eventually.of_forall hγt)
    exact (((pr M b.1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1).div_const _
  have hYb : ∀ s (A : ℝ), 0 ≤ A → (‖Y s‖ ≤ A ↔ ∀ b ∈ PR cs, ‖pr M b (fv p l (γ s))‖ ≤ A * gf b x) := fun s A hA => by
    rw [pi_norm_le_iff_of_nonneg hA]
    have h1 : ∀ b ∈ PR cs, (‖pr M b (fv p l (γ s)) / ((gf b x : ℝ) : ℂ)‖ ≤ A ↔ ‖pr M b (fv p l (γ s))‖ ≤ A * gf b x) := fun b hb => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hbx b hb).le, div_le_iff₀ (hbx b hb)]
    exact ⟨fun h b hb => (h1 b hb).1 (h ⟨b, hb⟩), fun h b => (h1 b.1 b.2).2 (h b.1 b.2)⟩
  have hsgn : ∀ {P : (B →₀ ℝ) → Prop}, (∀ b ∈ PR cs, P b) → (∀ b, P b → P (-b)) → ∀ b ∈ CLSOL.RR cs, P b := fun {P} h1 h2 b hb => by
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact h1 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
    · have h3 := h2 _ (h1 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩))
      rwa [neg_neg] at h3
  have hgr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Y' s‖ ≤ c * ‖Y s‖ := fun s hs => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
    obtain ⟨b, hb⟩ := b
    have hbR : b ∈ CLSOL.RR cs := (CLSOL.mem_RR cs).2 ((mem_PR cs).1 hb).1
    have h1 := (hYb s ‖Y s‖ (norm_nonneg _)).1 le_rfl
    have h2 := conn cs (z := γ s) (ξ := Complex.I • cv y) (v := fv p l (γ s)) (K := K) (A := ‖Y s‖) hK (norm_nonneg _)
      (hsgn (fun b hb h0 => by have := hlow s b hb; rw [h0, norm_zero] at this; linarith [hbx b hb]) fun b h => by rw [pr_neg]; exact neg_ne_zero.2 h)
      (hsgn (fun b hb => by
        rw [map_smul, pr_cv, smul_eq_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact (hxy b hb).trans (mul_le_mul_of_nonneg_left (hlow s b hb) hK)) fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h)
      (hsgn (fun b hb => (h1 b hb).trans (mul_le_mul_of_nonneg_left (hlow s b hb) (norm_nonneg _))) fun b h => by rw [pr_neg, pr_neg, norm_neg, norm_neg]; exact h) hbR
    show ‖pr M b (-∑ u ∈ PR cs, (pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s)) • cv u) / ((gf b x : ℝ) : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hbx b hb).le, div_le_iff₀ (hbx b hb), map_neg, norm_neg, map_sum]
    have h3 : ∑ u ∈ PR cs, pr M b ((pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s)) • cv u) =
        1 / 2 * ∑ u ∈ CLSOL.RR cs, pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s) * (gf b u : ℂ) := by
      rw [← half_sum cs (fun u => pr M u (Complex.I • cv y) * pr M u (fv p l (γ s)) / pr M u (γ s) * (gf b u : ℂ)) fun u => by simp only [pr_neg, map_neg]; push_cast; ring]
      exact Finset.sum_congr rfl fun u _ => by rw [map_smul, pr_cv, smul_eq_mul]
    rw [h3, norm_mul]
    have h4 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
    have h5 : 0 ≤ (CLSOL.RR cs).card * (3 * K * ‖Y s‖) := by positivity
    calc _ ≤ 1 * ((CLSOL.RR cs).card * (3 * K * ‖Y s‖) * ‖pr M b (γ s)‖) := mul_le_mul h4 h2 (norm_nonneg _) zero_le_one
      _ ≤ 1 * ((CLSOL.RR cs).card * (3 * K * ‖Y s‖) * ((1 + K) * gf b x)) := by
        rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left (hup s hs b hb) h5
      _ = _ := by rw [hc]; ring
  have g1 := CLFLOW.gron_fwd zero_le_one (fun s _ => (hY s).hasDerivWithinAt) hgr
  have g2 := CLFLOW.gron_bwd zero_le_one (fun s _ => (hY s).hasDerivWithinAt) hgr
  rw [sub_zero, mul_one] at g1 g2
  have hγ0 : γ 0 = cv x := by simp only [γ, ptt, zero_smul]; funext k; simp [cv]
  have hγ1 : γ 1 = ptt x y := by simp only [γ, one_smul]
  have hCA : 0 ≤ Real.exp c * A := by positivity
  constructor
  · intro h
    have h1 := (hYb 0 A hA).2 (by rw [hγ0]; exact h)
    have h2 := (hYb 1 _ hCA).1 (g1.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))
    rwa [hγ1] at h2
  · intro h
    have h1 := (hYb 1 A hA).2 (by rw [hγ1]; exact h)
    have h2 := (hYb 0 _ hCA).1 (g2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))
    rwa [hγ0] at h2

end Tr

end CLFLOWR

namespace CLFLOWR

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ

open CLFLOW (IsFld BD ext ext_vc ext_smooth Rg Rg_iff Rg_vc mkR vc_mkR frame_nhds fld_equiv vc_ext pr_inj)

open Topology Filter

/-- one of the numbers `1 + k i`, `k ≤ N`, turns `N` numbers away from the imaginary axis -/
theorem turn {ι : Type} (S : Finset ι) (u : ι → ℂ) (hu : ∀ b ∈ S, u b ≠ 0) : ∃ l : ℂ, l ≠ 0 ∧ ∀ b ∈ S, ‖l * u b‖ ≤ 2 * (1 + (S.card : ℝ) ^ 2) * |(l * u b).re| := by
  classical
  let L : ℕ → ℂ := fun k => 1 + k * Complex.I
  have hL : ∀ k, L k ≠ 0 := fun k h => by have := congrArg Complex.re h; simp [L] at this
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : ℕ, ∃ b ∈ S, 2 * (1 + (S.card : ℝ) ^ 2) * |(L k * u b).re| < ‖L k * u b‖ := fun k => hcon (L k) (hL k)
  choose f hf hfb using h1
  obtain ⟨k, hk, k', hk', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S) (by simp) (f := f) fun k _ => hf k
  have e1 := hfb k
  have e2 := hfb k'
  rw [← heq] at e2
  set v := u (f k) with hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (hu _ (hf k))
  have hn : ∀ k ∈ Finset.range (S.card + 1), ‖L k‖ ^ 2 ≤ 1 + (S.card : ℝ) ^ 2 := fun k hk => by
    have h2 : (k : ℝ) ≤ S.card := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [L, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re, Complex.I_re, Complex.natCast_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  set T : ℝ := 1 + (S.card : ℝ) ^ 2 with hT
  have hT0 : 0 < T := by positivity
  have h3 : ((L k * v).im * (L k' * v).re - (L k * v).re * (L k' * v).im) = ((k : ℝ) - k') * ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [L, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re, Complex.I_re, Complex.natCast_im, Complex.I_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    ring
  have h4 : 1 ≤ |(k : ℝ) - k'| := by
    have : (1 : ℤ) ≤ |(k : ℤ) - k'| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
    exact_mod_cast this
  have h5 : ‖v‖ ^ 2 ≤ |(L k * v).im * (L k' * v).re - (L k * v).re * (L k' * v).im| := by
    rw [h3, abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]; exact le_mul_of_one_le_left (sq_nonneg _) h4
  have h6 : |(L k * v).im * (L k' * v).re - (L k * v).re * (L k' * v).im| ≤ ‖L k * v‖ * |(L k' * v).re| + |(L k * v).re| * ‖L k' * v‖ := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _))
  have n1 : 0 < ‖L k * v‖ := norm_pos_iff.2 (mul_ne_zero (hL k) (norm_pos_iff.1 hv0))
  have n2 : 0 < ‖L k' * v‖ := norm_pos_iff.2 (mul_ne_zero (hL k') (norm_pos_iff.1 hv0))
  have h7 : 2 * T * (‖L k * v‖ * |(L k' * v).re| + |(L k * v).re| * ‖L k' * v‖) < 2 * (‖L k * v‖ * ‖L k' * v‖) := by
    have a1 := mul_lt_mul_of_pos_left e2 n1
    have a2 := mul_lt_mul_of_pos_right e1 n2
    linarith
  have h8 : ‖L k * v‖ * ‖L k' * v‖ ≤ T * ‖v‖ ^ 2 := by
    rw [norm_mul, norm_mul]
    have a1 := hn k hk
    have a2 := hn k' hk'
    have a3 : ‖L k‖ * ‖L k'‖ ≤ T := by nlinarith [sq_nonneg (‖L k‖ - ‖L k'‖)]
    calc ‖L k‖ * ‖v‖ * (‖L k'‖ * ‖v‖) = ‖L k‖ * ‖L k'‖ * ‖v‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a3 (sq_nonneg _)
  have h9 : 2 * T * ‖v‖ ^ 2 < 2 * (T * ‖v‖ ^ 2) := by
    calc 2 * T * ‖v‖ ^ 2 ≤ 2 * T * (‖L k * v‖ * |(L k' * v).re| + |(L k * v).re| * ‖L k' * v‖) := mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
      _ < _ := h7
      _ ≤ _ := by linarith
  linarith

section Cv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ}

theorem Rg_smul {c : ℂ} (hc : c ≠ 0) {z : B → ℂ} (hz : z ∈ Rg cs) : c • z ∈ Rg cs := fun b hb => by
  rw [map_smul, smul_eq_mul]; exact mul_ne_zero hc (hz b hb)

theorem frame_inj {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) {v w : B → ℂ} (h : ∀ i, fderiv ℂ (fun z => Q z i) (vc cs e.1) v = fderiv ℂ (fun z => Q z i) (vc cs e.1) w) : v = w := by
  obtain ⟨h1, L, hL⟩ := hQ
  refine L.injective (funext fun i => ?_)
  have h3 : ∀ w, L w i = fderiv ℂ (fun z => Q z i) (vc cs e.1) w := fun w => by rw [← fd_coord (fun i => (h1 i).1.differentiableAt) w i, ← hL]; rfl
  rw [h3, h3, h]

theorem cas_half (hM : IsIrreducible M) (χ : Bicolouring cs) (z : B → ℂ) : ∑ b ∈ PR cs, pr M b z • cv b = ((χ.order : ℂ) / 2) • z := by
  have h1 : ∑ b ∈ PR cs, pr M b z • cv b = (1 / 2 : ℂ) • ∑ b ∈ CLSOL.RR cs, pr M b z • cv b := by
    rw [← sum_PR cs fun b => pr M b z • cv b, CLSOL.pos_sum cs fun b => pr M b z • cv b]
    intro u; rw [pr_neg, cv_neg, neg_smul_neg]
  rw [h1, CLSOL.casimirC cs χ hM, smul_smul]; congr 1; ring

/-- **the scaling law**: `X(e^(c t) z) = e^(m t) X(z)`, `m = κ conj c - c h / 2` -/
theorem scal (hM : IsIrreducible M) (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) {z : B → ℂ} (hz : z ∈ Rg cs) (c : ℂ) :
    ext cs X (Complex.exp c • z) = Complex.exp ((((χ.order : ℂ) + 2) / 2) * starRingEnd ℂ c - c * ((χ.order : ℂ) / 2)) • ext cs X z := by
  set κ : ℂ := ((χ.order : ℂ) + 2) / 2 with hκ
  set m : ℂ := κ * starRingEnd ℂ c - c * ((χ.order : ℂ) / 2) with hm
  have hκr : starRingEnd ℂ κ = κ := by
    have e1 : κ = ((((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by rw [hκ]; push_cast; rfl
    rw [e1, Complex.conj_ofReal]
  let γ : ℝ → B → ℂ := fun t => Complex.exp (t * c) • z
  have hγz : ∀ t, γ t ∈ Rg cs := fun t => Rg_smul cs (Complex.exp_ne_zero _) hz
  have hexp : ∀ (c : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => Complex.exp (t * c)) (c * Complex.exp (t * c)) t := fun c t => by
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * c) c t := by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
    simpa [mul_comm] using h2.cexp
  have hγd : ∀ t, HasDerivAt γ (c • γ t) t := fun t => by
    have := (hexp c t).smul_const z
    rwa [mul_smul] at this
  have hY : ∀ t, HasDerivAt (fun t => ext cs X (γ t)) (m • ext cs X (γ t)) t := fun t => by
    obtain ⟨e, he⟩ := (Rg_iff cs).1 (hγz t)
    have h1 : DifferentiableAt ℝ (ext cs X) (γ t) := by rw [← he]; exact (ext_smooth cs hR hX e 1).differentiableAt one_ne_zero
    have h2 : HasDerivAt (fun t => ext cs X (γ t)) (fderiv ℝ (ext cs X) (γ t) (c • γ t)) t := h1.hasFDerivAt.comp_hasDerivAt t (hγd t)
    generalize fderiv ℝ (ext cs X) (γ t) (c • γ t) = w at h2 ⊢
    refine h2.congr_deriv ?_
    obtain ⟨Q, hQ, hQn⟩ := frame_nhds cs hR e
    refine frame_inj cs hQ fun i => ?_
    rw [he]
    have hsol : IsSol cs χ (fun z => Q z i) (γ t) := by rw [← he]; exact hQ.1 i
    have h3 := sol_dd2 cs hsol (hγd t) h2
    have h4 : ∀ᶠ s in 𝓝 t, fderiv ℂ (fun z => Q z i) (γ s) (ext cs X (γ s)) = starRingEnd ℂ (Q (γ s) i) := by
      have h5 : ∀ᶠ y in 𝓝 (γ t), ∀ e' : Reg cs, vc cs e'.1 = y → (fun z => Q z i) ∈ R e' := by
        rw [← he]; exact vc_nhds cs e (hQn.mono fun e' h => h.2.1 i)
      filter_upwards [(hγd t).continuousAt.eventually h5] with s hs
      obtain ⟨e', he'⟩ := (Rg_iff cs).1 (hγz s)
      have h6 := hX e' _ (hs e' he')
      rw [← he', ext_vc]; exact h6
    have h5 : HasDerivAt (fun s => Q (γ s) i) (fderiv ℂ (fun z => Q z i) (γ t) (c • γ t)) t := (hsol.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγd t)
    have h6 : HasDerivAt (fun s => starRingEnd ℂ (Q (γ s) i)) (starRingEnd ℂ (fderiv ℂ (fun z => Q z i) (γ t) (c • γ t))) t := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t h5
    have h7 := h3.unique (h6.congr_of_eventuallyEq h4)
    have h8 : fderiv ℂ (fun z => Q z i) (γ t) (γ t) = κ * Q (γ t) i := (hsol.2.self_of_nhds).2
    have h9 : ∑ b ∈ PR cs, pr M b (c • γ t) * pr M b (ext cs X (γ t)) / pr M b (γ t) * fderiv ℂ (fun z => Q z i) (γ t) (cv b) = c * ((χ.order : ℂ) / 2) * fderiv ℂ (fun z => Q z i) (γ t) (ext cs X (γ t)) := by
      have a1 : ∑ b ∈ PR cs, pr M b (ext cs X (γ t)) * fderiv ℂ (fun z => Q z i) (γ t) (cv b) = ((χ.order : ℂ) / 2) * fderiv ℂ (fun z => Q z i) (γ t) (ext cs X (γ t)) := by
        rw [← smul_eq_mul ((χ.order : ℂ) / 2), ← map_smul, ← cas_half cs hM χ, map_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [mul_assoc, ← a1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have := hγz t b hb
      rw [map_smul, smul_eq_mul]; field_simp
    rw [h9, map_smul, smul_eq_mul, h8, map_mul, map_mul, hκr, ← h4.self_of_nhds] at h7
    rw [map_smul, smul_eq_mul, hm]
    linear_combination h7
  have hG : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp (t * -m) • ext cs X (γ t)) 0 t := fun t => by
    have h1 := (hexp (-m) t).smul (hY t)
    refine h1.congr_deriv ?_
    rw [smul_smul, ← add_smul]
    have : Complex.exp (t * -m) * m + -m * Complex.exp (t * -m) = 0 := by ring
    rw [this, zero_smul]
  have h1 := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt) (fun t => (hG t).deriv) 1 0
  have h2 : Complex.exp (-m) • ext cs X (Complex.exp c • z) = ext cs X z := by simpa [γ] using h1
  rw [← h2, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

theorem scal_norm (hM : IsIrreducible M) (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) {z : B → ℂ} (hz : z ∈ Rg cs) {l : ℂ} (hl : l ≠ 0) (b : B →₀ ℝ) : ‖pr M b (ext cs X (l • z))‖ = ‖l‖ * ‖pr M b (ext cs X z)‖ := by
  have h1 := scal cs hM hR hX hz (Complex.log l)
  rw [Complex.exp_log hl] at h1
  rw [h1, map_smul, smul_eq_mul, norm_mul, Complex.norm_exp]
  congr 1
  have h2 : ((((χ.order : ℂ) + 2) / 2) * starRingEnd ℂ (Complex.log l) - Complex.log l * ((χ.order : ℂ) / 2)).re = Real.log ‖l‖ := by
    have e1 : ((χ.order : ℂ) + 2) / 2 = ((((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have e2 : (χ.order : ℂ) / 2 = (((χ.order : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, e2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.conj_re, Complex.log_re]; ring
  rw [h2, Real.exp_log (norm_pos_iff.2 hl)]

theorem to_ch {x : B →₀ ℝ} (hx : ∀ b ∈ PR cs, gf b x ≠ 0) : ∃ g : W, ∀ i, 0 < gf (simpleRoot i) (σ g x) := by
  obtain ⟨r, hr⟩ := rho_ex cs
  by_contra hcon
  push Not at hcon
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ g : W, ∃ i, gf (simpleRoot i) (σ g (x + t • r)) < 0 := eventually_all.2 fun g => by
    obtain ⟨i, hi⟩ := hcon g
    have h2 : gf (simpleRoot i) (σ g x) < 0 := by
      refine lt_of_le_of_ne hi fun h0 => ?_
      rw [gf_act] at h0
      have h3 : σ g⁻¹ (simpleRoot i) ∈ roots cs := by
        have h4 := F16.Glue.geometricRepresentation_mem_roots cs g⁻¹ (F16.Glue.simpleRoot_mem_roots cs i)
        exact h4
      rcases (F73.Bridge.root_nonneg_or_nonpos cs h3).1 with h | h
      · exact hx _ ((mem_PR cs).2 ⟨h3, h⟩) h0
      · refine hx (-σ g⁻¹ (simpleRoot i)) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs ((CLSOL.mem_RR cs).2 h3)), fun k => by have := h k; simpa using this⟩) ?_
        rw [map_neg, LinearMap.neg_apply, h0, neg_zero]
    have h3 : Tendsto (fun t : ℝ => gf (simpleRoot i) (σ g (x + t • r))) (𝓝[>] 0) (𝓝 (gf (simpleRoot i) (σ g x))) := by
      have h4 : Continuous fun t : ℝ => gf (simpleRoot i) (σ g x) + t * gf (simpleRoot i) (σ g r) := by fun_prop
      have h5 := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simp only [zero_mul, add_zero] at h5
      refine h5.congr fun t => ?_
      rw [map_add, map_smul, map_add, map_smul, smul_eq_mul]
    exact (h3.eventually_lt_const h2).mono fun t ht => ⟨i, ht⟩
  obtain ⟨t, h2, g, h3⟩ := (h1.and (gen cs hr x)).exists
  obtain ⟨i, hi⟩ := h2 g
  exact absurd (h3 i) (not_lt.2 hi.le)

end Cv

end CLFLOWR

namespace CLFLOWR

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL CLRFUNIQ

open CLFLOW (IsFld BD ext ext_vc ext_smooth Rg Rg_iff Rg_vc mkR vc_mkR frame_nhds fld_equiv vc_ext pr_inj)

open Topology Filter

section Bd

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {X : Reg cs → B → ℂ}

/-- simple roots bound all positive roots -/
theorem simple_all {v : B → ℂ} {x : B →₀ ℝ} {A : ℝ} (h : ∀ i, ‖pr M (simpleRoot i) v‖ ≤ A * gf (simpleRoot i) x) : ∀ b ∈ PR cs, ‖pr M b v‖ ≤ A * gf b x := fun b hb => by
  have hb0 := ((mem_PR cs).1 hb).2
  rw [pr_sum, gf_sum b x, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb0 i)]
  calc b i * ‖pr M (simpleRoot i) v‖ ≤ b i * (A * gf (simpleRoot i) x) := mul_le_mul_of_nonneg_left (h i) (hb0 i)
    _ = _ := by ring

/-- **the bound in the sector of the tube** -/
theorem sector (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {K : ℝ} (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : B →₀ ℝ, (∀ i, 0 < gf (simpleRoot i) x) → (∀ i, gf (simpleRoot i) x ≤ 1) →
    (∀ b ∈ PR cs, |gf b y| ≤ K * gf b x) → ∀ (l ε : B → ℂ), (∀ j, ‖ε j‖ = 1) → ∀ A, 0 ≤ A → (∀ b ∈ PR cs, ‖pr M b (fv p l (ptt x y))‖ ≤ A * gf b x) →
    ∀ b ∈ PR cs, ‖pr M b (fv p (fun j => ε j * starRingEnd ℂ (l j)) (ptt x y))‖ ≤ C * A * gf b x := by
  have hin : ∀ z : B → ℂ, (∀ i, pr M (simpleRoot i) z = 0) → z = 0 := fun z h => pr_inj cs hM χ h
  obtain ⟨C₁, hC₁, h1⟩ := trans cs hM hω E hK
  obtain ⟨C₂, hC₂, h2⟩ := chamber cs hM hω E hin
  refine ⟨C₁ * (C₂ * C₁), by positivity, fun x y hx hx1 hxy l ε hε A hA hl => ?_⟩
  have e1 := (h1 x y hx hxy l A hA).2 hl
  set Y : B → ℝ := fun i => gf (simpleRoot i) x with hY
  have hYx : Yo ω Y = x := by
    have D := rd cs hM χ hω
    conv_rhs => rw [D.exp' x]
    exact Finset.sum_congr rfl fun i _ => by rw [hY]; simp only; rw [F16.Glue.geometricForm_comm]
  have hz : cv x ∈ OBEDGE.tube M := by rw [← hYx]; exact Yo_tube hω hx
  set u₀ := fv p (fun j => ε j * starRingEnd ℂ (l j)) (cv x) with hu₀
  set v₀ := fv p l (cv x) with hv₀
  have e2 := h2 Y hx hx1 (fun k => pr M (simpleRoot k) u₀) (fun k => pr M (simpleRoot k) v₀) ε hε (fun j => by
    rw [← ex_om cs hM χ hω hin, ← ex_om cs hM χ hω hin, hYx, hu₀, hv₀, fv_spec cs hM hω E _ hz, fv_spec cs hM hω E _ hz]) (C₁ * A) (by positivity) (fun k => e1 _ (simple_PR cs k))
  have e3 := (h1 x y hx hxy (fun j => ε j * starRingEnd ℂ (l j)) (C₂ * (C₁ * A)) (by positivity)).1 (simple_all cs e2)
  intro b hb
  refine (e3 b hb).trans (le_of_eq ?_)
  ring

/-- **the field in the tube**: `dp_j(X) = ε_j conj p_j` with numbers `ε_j` of absolute value 1 -/
theorem field_tube (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : F8.IsFundamentalWeights M ω) (E : EB cs χ ω p q) {d : B → B → ℝ} (D : TD cs χ p d) (hd : ∀ j k, 3 ≤ M j k → 0 < d j k) (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) :
    ∃ ε : B → ℂ, (∀ j, ‖ε j‖ = 1) ∧ ∀ e : Reg cs, vc cs e.1 ∈ OBEDGE.tube M → ∀ j, fderiv ℂ (p j) (vc cs e.1) (X e) = ε j * starRingEnd ℂ (p j (vc cs e.1)) := by
  classical
  obtain ⟨c, hc, h1⟩ := to_RF cs hM h2 hω E D hd hR
  set s : B → ℂ := fun j => c⁻¹ * uu χ j with hs
  have hs0 : ∀ j, s j ≠ 0 := fun j => mul_ne_zero (inv_ne_zero hc) (uu_ne cs j)
  refine ⟨fun j => starRingEnd ℂ (s j) / s j, fun j => by rw [norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 (hs0 j))], fun e he j => ?_⟩
  have h3 : (fun z => s j * p j z) ∈ R e := by
    rw [h1, (real_form cs hM hω E D).2 e he]
    refine ⟨Pi.single j 1, Eventually.of_forall fun z => ?_⟩
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same]
    show c * (c⁻¹ * uu χ j * p j z) = ((1 : ℝ) : ℂ) * (uu χ j * p j z)
    push_cast; field_simp
  have h4 := hX e _ h3
  have h5 : fderiv ℂ (fun z => s j * p j z) (vc cs e.1) = s j • fderiv ℂ (p j) (vc cs e.1) := (((E.bv j).1 _ he).1.differentiableAt.hasFDerivAt.const_mul (s j)).fderiv
  rw [h5, map_mul] at h4
  have h6 : s j * fderiv ℂ (p j) (vc cs e.1) (X e) = starRingEnd ℂ (s j) * starRingEnd ℂ (p j (vc cs e.1)) := h4
  have := hs0 j
  field_simp
  linear_combination h6

/-- **THE INEQUALITY BD(W)** -/
theorem bd (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hR : CLMAXI.IsRealForm cs χ R) (hX : IsFld cs R X) : BD cs X := by
  classical
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, q, d, E, D, hd, -⟩ := half_all cs hM h2 χ hω
  obtain ⟨ε, hε, hfld⟩ := field_tube cs hM h2 hω E D hd hR hX
  set K : ℝ := 2 * (1 + ((PR cs).card : ℝ) ^ 2) with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨C, hC, hsec⟩ := sector cs hM hω E hK0.le
  set κ : ℂ := ((χ.order : ℂ) + 2) / 2 with hκ
  have hκ0 : κ ≠ 0 := CLFLOW.kap_ne cs χ
  have hκr : starRingEnd ℂ κ = κ := by
    have e1 : κ = ((((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by rw [hκ]; push_cast; rfl
    rw [e1, Complex.conj_ofReal]
  refine ⟨‖κ⁻¹‖ * (C * (1 + K)), fun e u hu => ?_⟩
  set z := vc cs e.1 with hz
  have hzR : z ∈ Rg cs := Rg_vc cs e
  obtain ⟨l, hl, hl1⟩ := turn (PR cs) (fun b => pr M b z) fun b hb => hzR b hb
  obtain ⟨x', y', hxy'⟩ := ptt_surj (l • z)
  have hpr : ∀ b, l * pr M b z = ((gf b x' : ℝ) : ℂ) + Complex.I * ((gf b y' : ℝ) : ℂ) := fun b => by rw [← pr_ptt, ← hxy', map_smul, smul_eq_mul]
  have hre : ∀ b, (l * pr M b z).re = gf b x' := fun b => by rw [hpr]; simp
  have him : ∀ b, (l * pr M b z).im = gf b y' := fun b => by rw [hpr]; simp
  have hxne : ∀ b ∈ PR cs, gf b x' ≠ 0 := fun b hb h0 => by
    have h3 := hl1 b hb
    rw [hre, h0, abs_zero, mul_zero] at h3
    exact mul_ne_zero hl (hzR b hb) (norm_le_zero_iff.1 h3)
  have hy' : ∀ b ∈ CLSOL.RR cs, |gf b y'| ≤ K * |gf b x'| := by
    have h3 : ∀ b ∈ PR cs, |gf b y'| ≤ K * |gf b x'| := fun b hb => by
      rw [← him, ← hre]; exact (Complex.abs_im_le_norm _).trans (hl1 b hb)
    intro b hb
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact h3 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
    · have h4 := h3 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩)
      rwa [map_neg, LinearMap.neg_apply, LinearMap.neg_apply, abs_neg, abs_neg] at h4
  obtain ⟨g, hg⟩ := to_ch cs hxne
  set r : ℝ := (1 + ∑ i, gf (simpleRoot i) (σ g x'))⁻¹ with hr
  have hsum : 0 ≤ ∑ i, gf (simpleRoot i) (σ g x') := Finset.sum_nonneg fun i _ => (hg i).le
  have hr0 : 0 < r := by positivity
  set x := r • σ g x' with hx
  set y := r • σ g y' with hy
  have hx0 : ∀ i, 0 < gf (simpleRoot i) x := fun i => by rw [hx, map_smul, smul_eq_mul]; exact mul_pos hr0 (hg i)
  have hx1 : ∀ i, gf (simpleRoot i) x ≤ 1 := fun i => by
    rw [hx, map_smul, smul_eq_mul, hr, inv_mul_le_iff₀ (by positivity), mul_one]
    have := Finset.single_le_sum (f := fun i => gf (simpleRoot i) (σ g x')) (fun i _ => (hg i).le) (Finset.mem_univ i)
    linarith
  have hroot : ∀ b ∈ CLSOL.RR cs, ∀ g : W, σ g b ∈ CLSOL.RR cs := fun b hb g => (CLSOL.mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((CLSOL.mem_RR cs).1 hb))
  have hPR : ∀ b ∈ PR cs, b ∈ CLSOL.RR cs := fun b hb => (CLSOL.mem_RR cs).2 ((mem_PR cs).1 hb).1
  have hxy : ∀ b ∈ PR cs, |gf b y| ≤ K * gf b x := fun b hb => by
    have h3 := hy' _ (hroot b (hPR b hb) g⁻¹)
    have h4 : 0 < gf b x := gf_pos cs hb hx0
    rw [← abs_of_pos h4, hx, hy, map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_pos hr0, gf_act, gf_act]
    calc r * |gf (σ g⁻¹ b) y'| ≤ r * (K * |gf (σ g⁻¹ b) x'|) := mul_le_mul_of_nonneg_left h3 hr0.le
      _ = _ := by ring
  set L : ℂ := (r : ℂ) * l with hL
  have hL0 : L ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hl
  have hz1 : wC cs g (L • z) = ptt x y := by
    rw [hL, mul_smul, hxy', map_smul, wC_ptt, hx, hy, ptt, ptt, cv_smul, cv_smul, smul_add, smul_comm (r : ℂ) Complex.I]
  obtain ⟨e₁, he₁⟩ := (Rg_iff cs).1 (Rg_smul cs hL0 hzR)
  set e₂ : Reg cs := g • e₁ with he₂
  have hv₂ : vc cs e₂.1 = ptt x y := by
    have h3 : wC cs g (vc cs e₁.1) = vc cs e₂.1 := wC_vc cs g e₁.1
    rw [← h3, he₁, hz1]
  have htube : ptt x y ∈ OBEDGE.tube M := fun i => by rw [ptt_re]; exact hx0 i
  set lv : B → ℂ := fun j => κ * p j (ptt x y) with hlv
  have hpt : fv p lv (ptt x y) = ptt x y := fv_uniq cs hM hω E htube fun j => by
    rw [fv_spec cs hM hω E _ htube]
    exact (((E.bv j).1 _ htube).2.self_of_nhds.2).symm
  have hfl : κ • X e₂ = fv p (fun j => ε j * starRingEnd ℂ (lv j)) (ptt x y) := fv_uniq cs hM hω E htube fun j => by
    have h3 := hfld e₂ (by rw [hv₂]; exact htube) j
    rw [hv₂] at h3
    rw [fv_spec cs hM hω E _ htube, map_smul, smul_eq_mul, h3]
    simp only [hlv, map_mul, hκr]; ring
  have hup : ∀ b ∈ PR cs, ‖pr M b (ptt x y)‖ ≤ (1 + K) * gf b x := fun b hb => by
    rw [pr_ptt]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (gf_pos cs hb hx0).le, Real.norm_eq_abs, add_mul, one_mul]
    linarith [hxy b hb]
  have h3 := hsec x y hx0 hx1 hxy lv ε hε (1 + K) (by positivity) (by rw [hpt]; exact hup)
  have h4 : ∀ b ∈ PR cs, ‖pr M b (X e₂)‖ ≤ ‖κ⁻¹‖ * (C * (1 + K)) * ‖pr M b (ptt x y)‖ := fun b hb => by
    have h5 : X e₂ = κ⁻¹ • fv p (fun j => ε j * starRingEnd ℂ (lv j)) (ptt x y) := by rw [← hfl, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
    have h6 : gf b x ≤ ‖pr M b (ptt x y)‖ := by
      rw [← ptt_re b x y]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    rw [h5, map_smul, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h3 b hb).trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (norm_nonneg _)
  have h5 : ∀ b ∈ CLSOL.RR cs, ‖pr M b (X e₂)‖ ≤ ‖κ⁻¹‖ * (C * (1 + K)) * ‖pr M b (ptt x y)‖ := fun b hb => by
    rcases (F73.Bridge.root_nonneg_or_nonpos cs ((CLSOL.mem_RR cs).1 hb)).1 with h | h
    · exact h4 b ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 hb, h⟩)
    · have h6 := h4 (-b) ((mem_PR cs).2 ⟨(CLSOL.mem_RR cs).1 (CLSOL.neg_RR cs hb), fun i => by have := h i; simpa using this⟩)
      rwa [pr_neg, pr_neg, norm_neg, norm_neg] at h6
  have huR : u.1 ∈ CLSOL.RR cs := (CLSOL.mem_RR cs).2 (LINEZ.pos_root cs hu)
  have h6 := h5 _ (hroot u.1 huR g)
  have h7 : ∀ w : B → ℂ, pr M (σ g u.1) (wC cs g w) = pr M u.1 w := fun w => by rw [pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply]
  have h8 : X e₂ = wC cs g (ext cs X (L • z)) := by rw [he₂, fld_equiv cs hR hX, ← he₁, ext_vc]
  rw [h8, ← hz1, h7, h7, scal_norm cs hM hR hX hzR hL0, map_smul, smul_eq_mul, norm_mul L, hz, ext_vc] at h6
  have hLp : 0 < ‖L‖ := norm_pos_iff.2 hL0
  refine le_of_mul_le_mul_left (h6.trans (le_of_eq ?_)) hLp
  ring

end Bd

end CLFLOWR

namespace CLFLOW

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLHREAL CLRFUNIQ

open Topology Filter

theorem ct (τ : ℝ) : ((-(τ : ℂ) / 2, (τ : ℂ) / 2) : ℂ × ℂ) = τ • ((-1 / 2 : ℂ), (1 / 2 : ℂ)) := by
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, Complex.real_smul] <;> ring

/-- there is a real form -/
theorem form_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs) : ∃ R, CLMAXI.IsRealForm cs χ R := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨p, q, d, E, D, hd, -⟩ := half_all cs hM h2 χ hω
  exact ⟨_, (real_form cs hM hω E D).1⟩

theorem unitProof_FLOW : UNIT_FLOW := by
  intro B W _ _ M _ _ cs hM h2 χ
  refine ⟨form_ex cs hM h2 χ, fun R hR => ?_⟩
  obtain ⟨X, hX⟩ := fld_ex cs hR
  have hBD : BD cs X := CLFLOWR.bd cs hM h2 hR hX
  obtain ⟨Φ, hΦ⟩ := phi_ex cs hM hR hX hBD
  obtain ⟨Λ, h3, h4⟩ := orbit_ex cs hΦ
  refine ⟨X, hX, fun X' hX' => fld_uniq cs hR hX hX', fld_equiv cs hR hX, ⟨ext cs X, fun e => ⟨ext_vc cs X e, ext_smooth cs hR hX e⟩⟩, hBD,
    Φ, hΦ.1, hΦ.2.1, hΦ.2.2.1, hΦ.2.2.2.1, hΦ.2.2.2.2, moves cs hR hX hΦ, fun e τ => ?_, fun τ₀ e f hf => ?_, Λ, h3, h4, orbit_moves cs hR hX hΦ, pol_iff⟩
  · have h5 := hΦ.2.2.2.1 (-1 / 2, 1 / 2) e τ
    simp only [ct]
    refine h5.congr_deriv ?_
    rw [div_eq_mul_inv]
    module
  · obtain ⟨f', h5, h6⟩ := moves cs hR hX hΦ (-(τ₀ : ℂ) / 2, (τ₀ : ℂ) / 2) e f hf
    refine ⟨f', h5, ?_⟩
    have hc : Continuous fun q : ℝ × Reg cs => ((-(q.1 : ℂ) / 2, (q.1 : ℂ) / 2), q.2) := by fun_prop
    filter_upwards [(hc.tendsto (τ₀, e)).eventually h6] with q h7
    rw [← exp_Ct]; exact h7

section Cor

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- **the interface `CLBASE.Flow`** -/
theorem flow (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : Flow cs χ := fun R hR => by
  obtain ⟨X, -, -, -, -, -, Φ, h1, h3, -, -, -, h4, -⟩ := (unitProof_FLOW B W M cs hM h2 χ).2 R hR
  exact ⟨Φ, h1, h3, h4⟩

/-- **the interface `CLBELT.Flow1`** -/
theorem flow1 (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : Flow1 cs χ := fun R hR => by
  obtain ⟨X, -, -, -, -, -, Φ, h1, h3, h4, -, h5, -, -, h6, -⟩ := (unitProof_FLOW B W M cs hM h2 χ).2 R hR
  refine ⟨fun t e => Φ (-(t : ℂ) / 2, (t : ℂ) / 2) e, ?_, fun e => ?_, fun s t e => ?_, fun g t e => h5 g _ e, h6⟩
  · have hc : Continuous fun q : ℝ × Reg cs => ((-(q.1 : ℂ) / 2, (q.1 : ℂ) / 2), q.2) := by fun_prop
    exact h1.comp hc
  · have h0 : ((-((0 : ℝ) : ℂ) / 2, ((0 : ℝ) : ℂ) / 2) : ℂ × ℂ) = 0 := by rw [ct, zero_smul]
    show Φ (-((0 : ℝ) : ℂ) / 2, ((0 : ℝ) : ℂ) / 2) e = e
    rw [h0, h3]
  · show Φ (-((s + t : ℝ) : ℂ) / 2, ((s + t : ℝ) : ℂ) / 2) e = Φ (-(s : ℂ) / 2, (s : ℂ) / 2) (Φ (-(t : ℂ) / 2, (t : ℂ) / 2) e)
    rw [ct, ct, ct, h4]

end Cor

end CLFLOW
