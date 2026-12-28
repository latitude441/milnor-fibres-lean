/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FlatVectors

/-!
# Section 3.1, equation (3.2): the differential of a flat function and its scaling law along the path

PRINTED TEXT (Section 3.1): "A \emph{flat vector} is a multivalued solution of (3.1). Put $\kappa=1+\tfrac{mh}2=\tfrac D2$. [...] For a flat vector $w$ let $f(x)=\ip x{w(x)}/\kappa$. Then
$df=\ip w{dx},\qquad f(e^tx)=e^{\kappa t}f(x)\quad(t\in\C)$,
where the second equation is meant along the path $e^{ut}x$, $0\le u\le1$."

HAND PROOF. The first equation is the theorem `flat_solution` of the module FlatVectors: `d⟨x, w⟩ = ⟨w, dx⟩ + m ∑_b db ⟨b, w⟩/2 = κ⟨w, dx⟩`. Let `w_u` be the branch of `w` near `γ(u) = e^(ut) x`, and `f_u = ⟨x, w_u⟩/κ`. For `u'` near `u` the branches `w_u'` and `w_u` agree near `γ(u')`, so `f_u'` and `f_u` do. By the first equation `f_u` solves the system of second order with the equation of Euler, `df_u(y) y = κ f_u(y)`. So `F(u) = f_u(γ(u))` has the derivative `df_u(γ(u))(t γ(u)) = tκ F(u)`, and `F(1) = e^(κt) F(0)`. (The last step is `Integrable.homogeneous`.)

FIDELITY. `V_ℂ = B → ℂ` in the coordinates of the simple roots; the roots have length `1` in Lean, so `bil` is half of `⟨ , ⟩`, on both sides of each equation. `fl χ m w x = ⟨x, w(x)⟩/κ`, as `2/(mh+2) = 1/κ`.
A multivalued solution along the path is written as its branches: `w u` is a function near `γ(u) = e^(ut) x` that solves `dw = Ω w` on an open set `O u` without mirror points that contains `γ(u)` (`IsFlatm`), and for `u'` near `u` in `[0, 1]` the functions `w u'` and `w u` are equal near `γ(u')`. This is the usual continuation along the path.
`scaling`: (1) for each `u` in `[0, 1]` the branch `f_u` has at each point `z` of `O u` the differential `⟨w_u(z), dx⟩`; (2) the value at `e^t x` of the branch at the end of the path is `e^(κt)` times the value at `x` of the branch at the start. For each complex `t`.
`branch_ex`: the hypothesis can be satisfied for each start: for each flat vector `w` on an open set `U` without mirror points, each `x` in `U` and each `t` there is such a family with `w 0 = w` near `x`. It is `w_u(z) = e^((κ-1)ut) w(e^(-ut) z)`. `W` finite irreducible, each `m`. No cited theorem.

Reader verdicts:
- `MilnorFibres.FlatScaling.scaling`: STRONGER, Section 3.1, equation (3.2): df = <w,dx> on each branch and f(e^t x) = e^(kappa t) f(x) along e^(ut)x, kappa = D/2, all complex t; the paper has m >= 1 here, Lean has every m >= 0.
- `MilnorFibres.FlatScaling.branch_ex`: SAME, Section 3.1, equation (3.2), the branch along the path: Each local flat vector continues along e^(ut)x, u in [0,1]; this is what "multivalued solution" and "along the path" need, so `scaling` is not empty; every m >= 0.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FlatScaling
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open LOC6Z (bil)
open SOLM (IsSolm)
open BOUNDM (IsFlatm)
open CLSOL (NoMirror)
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `⟨x, w(x)⟩/κ` -/
def fl (χ : Bicolouring cs) (m : ℕ) (w : (B → ℂ) → B → ℂ) (x : B → ℂ) : ℂ := 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M x (w x)

/-- `w u` are the branches of a flat vector along the path `e^(ut) x`, `0 ≤ u ≤ 1` -/
structure IsBranch (cs : CoxeterSystem M W) (m : ℕ) (x : B → ℂ) (t : ℂ) (O : ℝ → Set (B → ℂ)) (w : ℝ → (B → ℂ) → B → ℂ) : Prop where
  opn : ∀ u ∈ Icc (0 : ℝ) 1, IsOpen (O u) ∧ NoMirror cs (O u) ∧ Complex.exp ((u : ℂ) * t) • x ∈ O u
  flat : ∀ u ∈ Icc (0 : ℝ) 1, IsFlatm cs m (w u) (O u)
  cont : ∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ u' in 𝓝[Icc 0 1] u, w u' =ᶠ[𝓝 (Complex.exp ((u' : ℂ) * t) • x)] w u

/-- **equation (3.2)** -/
theorem scaling (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (x : B → ℂ) (t : ℂ) {O : ℝ → Set (B → ℂ)} {w : ℝ → (B → ℂ) → B → ℂ} (h : IsBranch cs m x t O w) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ O u, HasFDerivAt (fl χ m (w u)) (bil M (w u z)) z) ∧
    fl χ m (w 1) (Complex.exp t • x) = Complex.exp (((m : ℂ) * (χ.order : ℂ) + 2) / 2 * t) * fl χ m (w 0) x := by
  have h1 := fun u hu => MilnorFibres.FlatVectors.flat_solution hM χ m (h.opn u hu).1 (h.opn u hu).2.1 (h.flat u hu)
  refine ⟨fun u hu z hz => (h1 u hu z hz).2, MilnorFibres.Integrable.homogeneous cs χ m x t (fun u => fl χ m (w u)) fun u hu => ⟨(h1 u hu _ (h.opn u hu).2.2).1, ?_⟩⟩
  filter_upwards [h.cont u hu] with u' h2
  filter_upwards [h2] with z hz
  unfold fl; rw [hz]

open CLHREAL (PR mem_PR)
/-- `Ω_z(z) = mh/2` -/
theorem Omm_self (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {z : B → ℂ} (hz : ∀ b ∈ PR cs, pr M b z ≠ 0) (x : B → ℂ) : BOUNDM.Omm cs m z z x = ((m : ℂ) * ((χ.order : ℂ) / 2)) • x := by
  rw [MilnorFibres.Integrable.Omm_sum, mul_smul, ← MilnorFibres.Integrable.sum_projections cs hM χ x, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [inv_mul_cancel₀ (hz b hb), one_mul, smul_smul]

theorem Omm_scale (m : ℕ) {c : ℂ} (hc : c ≠ 0) (z ξ x : B → ℂ) : BOUNDM.Omm cs m (c • z) (c • ξ) x = BOUNDM.Omm cs m z ξ x := by
  rw [MilnorFibres.Integrable.Omm_sum, MilnorFibres.Integrable.Omm_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  congr 3
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc, one_mul]

theorem Omm_lin (m : ℕ) (c : ℂ) (z ξ x : B → ℂ) : BOUNDM.Omm cs m z ξ (c • x) = c • BOUNDM.Omm cs m z ξ x := by
  rw [MilnorFibres.Integrable.Omm_sum, MilnorFibres.Integrable.Omm_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, smul_smul]; congr 1; ring

theorem nm {U : Set (B → ℂ)} (hN : NoMirror cs U) {z : B → ℂ} (hz : z ∈ U) : ∀ b ∈ PR cs, pr M b z ≠ 0 := fun b hb =>
  hN z hz ⟨b, (F44.Bridge.mem_aPos cs b).2 (Or.inl (by have := (mem_PR (cs := cs)).1 hb; exact ⟨this.1, this.2⟩))⟩ ((mem_PR (cs := cs)).1 hb).2

/-- a flat vector is homogeneous of degree `mh/2` along short dilations -/
theorem flat_hom (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hN : NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : IsFlatm cs m w U) (y : B → ℂ) (s : ℂ)
    (h : ∀ σ ∈ Icc (0 : ℝ) 1, Complex.exp (-((σ : ℂ) * s)) • y ∈ U) : Complex.exp ((m : ℂ) * ((χ.order : ℂ) / 2) * s) • w (Complex.exp (-s) • y) = w y := by
  set a : ℂ := (m : ℂ) * ((χ.order : ℂ) / 2) with ha
  let φ : ℝ → B → ℂ := fun σ => Complex.exp (a * ((σ : ℂ) * s)) • w (Complex.exp (-((σ : ℂ) * s)) • y)
  have d0 : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt φ 0 σ := fun σ hσ => by
    have h1 : HasDerivAt (fun σ : ℝ => (σ : ℂ) * s) (1 * s) σ := (Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const s
    have h2 := (h1.const_mul a).cexp
    have h3 := (h1.neg.cexp).smul_const y
    have h4 := H _ (h σ hσ)
    have h5 := HasFDerivAt.comp_hasDerivAt (f := fun σ : ℝ => Complex.exp (-((σ : ℂ) * s)) • y) σ (h4.1.hasFDerivAt.restrictScalars ℝ) h3
    have h6 := h2.smul h5
    refine h6.congr_deriv ?_
    have h7 : fderiv ℂ w (Complex.exp (-((σ : ℂ) * s)) • y) ((Complex.exp (-((σ : ℂ) * s)) * -(1 * s)) • y) = (-s * a) • w (Complex.exp (-((σ : ℂ) * s)) • y) := by
      rw [show (Complex.exp (-((σ : ℂ) * s)) * -(1 * s)) • y = (-s) • Complex.exp (-((σ : ℂ) * s)) • y by rw [smul_smul]; congr 1; ring, map_smul, h4.2, Omm_self hM χ m (nm hN (h σ hσ)), smul_smul]
    change Complex.exp (a * ((σ : ℂ) * s)) • (fderiv ℂ w (Complex.exp (-((σ : ℂ) * s)) • y) ((Complex.exp (-((σ : ℂ) * s)) * -(1 * s)) • y)) + (Complex.exp (a * ((σ : ℂ) * s)) * (a * (1 * s))) • w (Complex.exp (-((σ : ℂ) * s)) • y) = 0
    rw [h7, smul_smul, ← add_smul]
    convert zero_smul ℂ _ using 2
    ring
  have h1 := constant_of_has_deriv_right_zero (f := φ) (a := 0) (b := 1) (fun σ hσ => (d0 σ hσ).continuousAt.continuousWithinAt) (fun σ hσ => (d0 σ ⟨hσ.1, hσ.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  simpa [φ] using h1

/-- **each flat vector has branches along the path** -/
theorem branch_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : IsFlatm cs m w U) {x : B → ℂ} (hx : x ∈ U) (t : ℂ) :
    ∃ (O : ℝ → Set (B → ℂ)) (v : ℝ → (B → ℂ) → B → ℂ), IsBranch cs m x t O v ∧ O 0 = U ∧ v 0 = w := by
  set a : ℂ := (m : ℂ) * ((χ.order : ℂ) / 2) with ha
  have e1 : ∀ (c : ℂ) (z : B → ℂ), Complex.exp (-c) • Complex.exp c • z = z := fun c z => by rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  refine ⟨fun u => {z | Complex.exp (-((u : ℂ) * t)) • z ∈ U}, fun u z => Complex.exp (a * ((u : ℂ) * t)) • w (Complex.exp (-((u : ℂ) * t)) • z), ⟨fun u _ => ⟨hU.preimage (continuous_const_smul _), fun z hz b hb h => hN _ hz b hb (by rw [map_smul, h, smul_zero]), ?_⟩, fun u _ z hz => ?_, fun u _ => ?_⟩, ?_, ?_⟩
  · change Complex.exp (-((u : ℂ) * t)) • Complex.exp ((u : ℂ) * t) • x ∈ U; rw [e1]; exact hx
  · obtain ⟨h1, h2⟩ := H _ hz
    let c := Complex.exp (-((u : ℂ) * t))
    have h3 : HasFDerivAt (fun z : B → ℂ => c • z) (c • ContinuousLinearMap.id ℂ (B → ℂ)) z := (hasFDerivAt_id z).const_smul c
    have h4 := (HasFDerivAt.comp (g := w) z h1.hasFDerivAt h3).const_smul (Complex.exp (a * ((u : ℂ) * t)))
    refine ⟨h4.differentiableAt, fun ξ => ?_⟩
    rw [show (fun z : B → ℂ => Complex.exp (a * ((u : ℂ) * t)) • w (Complex.exp (-((u : ℂ) * t)) • z)) = Complex.exp (a * ((u : ℂ) * t)) • (w ∘ fun z => c • z) from rfl, h4.fderiv]
    change Complex.exp (a * ((u : ℂ) * t)) • fderiv ℂ w (c • z) (c • ξ) = BOUNDM.Omm cs m z ξ (Complex.exp (a * ((u : ℂ) * t)) • w (c • z))
    rw [h2, Omm_scale m (Complex.exp_ne_zero _), Omm_lin]
  · let F : ℂ × (B → ℂ) → B → ℂ := fun p => Complex.exp (-p.1) • Complex.exp (-((u : ℂ) * t)) • p.2
    have hF : Continuous F := by fun_prop
    have h1 : F ⁻¹' U ∈ 𝓝 ((0 : ℂ), Complex.exp ((u : ℂ) * t) • x) := (hU.preimage hF).mem_nhds (by
      change Complex.exp (-0) • Complex.exp (-((u : ℂ) * t)) • Complex.exp ((u : ℂ) * t) • x ∈ U
      rw [e1, neg_zero, Complex.exp_zero, one_smul]; exact hx)
    obtain ⟨P, hP, Q, hQ, h2⟩ := mem_nhds_prod_iff.1 h1
    obtain ⟨ε, hε, hP⟩ := Metric.mem_nhds_iff.1 hP
    have c1 : Continuous fun u' : ℝ => ((u' : ℂ) - u) * t := (Complex.continuous_ofReal.sub continuous_const).mul continuous_const
    have c2 : Continuous fun u' : ℝ => Complex.exp ((u' : ℂ) * t) • x := (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).smul continuous_const
    have k1 : ∀ᶠ u' : ℝ in 𝓝 u, ((u' : ℂ) - u) * t ∈ Metric.ball (0 : ℂ) ε := c1.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simpa using hε))
    have k2 : ∀ᶠ u' : ℝ in 𝓝 u, ∀ᶠ z in 𝓝 (Complex.exp ((u' : ℂ) * t) • x), z ∈ Q := c2.continuousAt.eventually (eventually_mem_nhds_iff.2 hQ)
    filter_upwards [nhdsWithin_le_nhds k1, nhdsWithin_le_nhds k2] with u' g1 g2
    filter_upwards [g2] with z hz
    set s : ℂ := ((u' : ℂ) - u) * t with hs
    have h3 := flat_hom hM χ m hN H (Complex.exp (-((u : ℂ) * t)) • z) s fun σ hσ => h2 (show ((σ : ℂ) * s, z) ∈ P ×ˢ Q from ⟨hP (by
      rw [mem_ball_zero_iff] at g1 ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ.2).trans_lt g1), hz⟩)
    change Complex.exp (a * ((u' : ℂ) * t)) • w (Complex.exp (-((u' : ℂ) * t)) • z) = Complex.exp (a * ((u : ℂ) * t)) • w (Complex.exp (-((u : ℂ) * t)) • z)
    rw [← h3, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    · rw [hs]; ring
    · congr 3; rw [hs]; ring
  · ext z; simp
  · funext z; simp
end MilnorFibres.FlatScaling
end
#print axioms MilnorFibres.FlatScaling.branch_ex
#print axioms MilnorFibres.FlatScaling.scaling
