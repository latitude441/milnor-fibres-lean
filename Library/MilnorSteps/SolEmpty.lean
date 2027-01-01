/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SingleFlip
public import Library.MilnorSteps.SimpleRR

@[expose] public section

/-!
# The equation of Euler, and the flat functions in rank one (Section 3.1)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Section 3.1: `f` is homogeneous of degree `κ = mh/2 + 1` (3.2); in rank one the flat functions are the multiples of `x^(m+1)`.

HAND PROOF of `euler_at`. A flat function near `z` is holomorphic at `z`, so it is holomorphic at the points near `z`. The equation of Euler `df_w(w) = κ f(w)` at the points `w` near `z` is one of the two equations in the definition.

HAND PROOF of `sol_one`. In rank one `V_ℂ = ℂ` with one coordinate `t`, `h = 2` and `κ = m + 1`. The root `b` is a multiple of `t`, and `b(z) ≠ 0`, so `t ≠ 0` on a disc around `z`. There Euler's equation is `t f'(t) = (m+1) f(t)`. So the derivative of `f(t)/t^(m+1)` is `0` on the disc, this quotient is constant, and `f` is a multiple of `b^(m+1)` near `z`.

FIDELITY STATEMENT. `IsSolm cs χ m f z`: `f` is a flat function of level `m` near `z`. `χ.order` is `h`. `pr M b w` is `b(w)`.
Differences: `euler_at` is the infinitesimal form of the law `f(e^t x) = e^(κt) f(x)`; the law is in `MilnorFibres.FlatScaling.scaling`. `sol_one` says only that a flat function is a multiple of `b^(m+1)`, and the multiple can be `0`. That `x^(m+1)/(m+1)` is a flat function with `w = x^m` is in `MilnorFibres.RankOneFlat.rank_one_flat`.
The readers' verdicts are in CORRESPONDENCE.md at Section 3.1.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSLINK (em pcs pchi Comps)

open SOLM (IsSolm)

open CLSOL (RR mem_RR)

open Z3Flat

open Z3Sec (YC Zr)

section One

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}

theorem euler_at {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSolm cs χ m f z) : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f w ∧ fderiv ℂ f w w = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f w := by
  filter_upwards [h.1.eventually_analyticAt, h.2] with w a b using ⟨a, b.2⟩

theorem sol_empty [IsEmpty B] {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSolm cs χ m f z) : ∀ w, f w = 0 := fun w => by
  have h1 := (euler_at χ h).self_of_nhds.2
  have hz : z = 0 := Subsingleton.elim _ _
  have hw : w = z := Subsingleton.elim _ _
  have hk : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 ≠ 0 := by
    have : ((m : ℂ) * (χ.order : ℂ) + 2) / 2 = (((m * χ.order + 2 : ℕ) : ℂ)) / 2 := by push_cast; ring
    rw [this]; exact div_ne_zero (Nat.cast_ne_zero.2 (by omega)) two_ne_zero
  have h2 : fderiv ℂ f z z = 0 := by conv_lhs => rw [show fderiv ℂ f z z = fderiv ℂ f z 0 from congrArg _ hz]
                                     exact map_zero _
  rw [h2] at h1
  rw [hw]; exact (mul_eq_zero.1 h1.symm).resolve_left hk

/-- a flat function in rank one is a multiple of the power `m + 1` of the coordinate -/
theorem sol_one [Subsingleton B] (l : B) {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : IsSolm cs χ m f z) {b : B →₀ ℝ} (hb : pr M b z ≠ 0) : ∃ a : ℂ, f =ᶠ[𝓝 z] fun w => a * pr M b w ^ (m + 1) := by
  have h1 := euler_at χ h
  rw [order_one χ l] at h1
  let L : ℂ → B → ℂ := fun t _ => t
  have hL : ∀ w : B → ℂ, L (w l) = w := fun w => funext fun i => by rw [Subsingleton.elim i l]
  have hLs : ∀ t, L t = t • L 1 := fun t => funext fun i => by simp [L]
  have hLc : Continuous L := continuous_pi fun _ => continuous_id
  set k := pr M b (L 1) with hk
  have hp : ∀ w : B → ℂ, pr M b w = w l * k := fun w => by conv_lhs => rw [← hL w, hLs, map_smul, smul_eq_mul]
  have hz0 : z l ≠ 0 := fun h => hb (by rw [hp, h, zero_mul])
  have hk0 : k ≠ 0 := fun h => hb (by rw [hp, h, mul_zero])
  have h2 : ∀ᶠ t in 𝓝 (z l), (AnalyticAt ℂ f (L t) ∧ fderiv ℂ f (L t) (L t) = (((m : ℂ) * ((2 : ℕ) : ℂ) + 2) / 2) * f (L t)) ∧ t ≠ 0 :=
    (hLc.continuousAt.eventually (by rw [hL]; exact h1)).and (isOpen_ne.mem_nhds hz0)
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  let q : ℂ → ℂ := fun t => f (L t) / t ^ (m + 1)
  have hd : ∀ t ∈ Metric.ball (z l) r, HasDerivAt q 0 t := fun t ht => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := h3 t ht
    have d1 : HasDerivAt L (L 1) t := hasDerivAt_pi.2 fun _ => hasDerivAt_id t
    have d2 : HasDerivAt (fun t => f (L t)) (fderiv ℂ f (L t) (L 1)) t := a1.differentiableAt.hasFDerivAt.comp_hasDerivAt t d1
    have d3 := d2.div (hasDerivAt_pow (m + 1) t) (pow_ne_zero _ a3)
    refine d3.congr_deriv ?_
    have a4 : t * fderiv ℂ f (L t) (L 1) = (m + 1) * f (L t) := by
      have : fderiv ℂ f (L t) (L t) = t * fderiv ℂ f (L t) (L 1) := by conv_lhs => rw [show fderiv ℂ f (L t) (L t) = fderiv ℂ f (L t) (t • L 1) from congrArg _ (hLs t)]
                                                                       rw [map_smul, smul_eq_mul]
      rw [← this, a2]; push_cast; ring
    rw [div_eq_zero_iff]; left
    rw [Nat.add_sub_cancel, pow_succ]; push_cast
    linear_combination t ^ m * a4
  have hc : ∀ t ∈ Metric.ball (z l) r, q t = q (z l) := fun t ht =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hd t ht).deriv) ht (Metric.mem_ball_self hr)
  refine ⟨q (z l) / k ^ (m + 1), ?_⟩
  have h4 : ∀ᶠ w : B → ℂ in 𝓝 z, w l ∈ Metric.ball (z l) r := (continuous_apply l).continuousAt.eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [h4] with w hw
  have a3 := (h3 _ hw).2
  have := hc _ hw
  rw [← this, hp]
  show f w = f (L (w l)) / w l ^ (m + 1) / k ^ (m + 1) * (w l * k) ^ (m + 1)
  rw [hL, mul_pow]; field_simp

end One

section Nf

attribute [local instance] FUSSLINK.setFin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hM hm in
theorem norm_one {j : B} {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ Finset.univ.erase j, b i = 0) :
    ∃ (u : (B → ℂ) → ℂ) (R : ℝ), 0 < R ∧ AnalyticAt ℂ u z ∧ u z = 1 ∧ ∀ S, IsSector cs z S → ∀ x ∈ S, x ∈ Metric.ball z R → (∀ b ∈ roots cs, pr M b x ≠ 0) → ∀ F, (∀ x ∈ S, IsSolm cs χ m F x) → Zr cs z S F →
      ∃ a : ℂ, F =ᶠ[𝓝 x] fun y => a * (pr M (simpleRoot j) y * u y) ^ (m + 1) := by
  classical
  obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M (Finset.univ.erase j)
  obtain ⟨p, R, hR, h1, -, -, h4, h5, -⟩ := normal_std hM χ hm hP hz
  have hcov : ∀ i, i = j ↔ ∃ c, i ∈ P c := fun i => by rw [← hP.cover i]; simp
  obtain ⟨c0, hc0⟩ := (hcov j).1 rfl
  let l : P c0 := ⟨j, hc0⟩
  obtain ⟨u, u1, u2, u3⟩ := h4 c0 _ (simple_RR' (pcs cs (P c0)) l)
  have hem : em (P c0) (simpleRoot l) = simpleRoot j := by exact FUSSLINK.em_simple l
  rw [hem] at u3
  obtain ⟨R', hR', hb⟩ := Metric.eventually_nhds_iff_ball.1 (u3.eventually_nhds.and (h1 c0).1.eventually_analyticAt)
  refine ⟨u, min R R', lt_min hR hR', u1, u2, fun S hS x hx hxb hxr F hF h0 => ?_⟩
  obtain ⟨-, -, on⟩ := h5 S hS x hx (Metric.ball_subset_ball (min_le_left _ _) hxb)
  obtain ⟨f', g1, g2⟩ := on F hF h0
  obtain ⟨hx', hpa⟩ := hb x (Metric.ball_subset_ball (min_le_right _ _) hxb)
  have : Subsingleton (P c0) := ⟨fun a b => Subtype.ext (((hcov a.1).2 ⟨c0, a.2⟩).trans ((hcov b.1).2 ⟨c0, b.2⟩).symm)⟩
  have hne : pr (F13.restrictMatrix M (P c0)) (simpleRoot l) (p c0 x) ≠ 0 := by
    rw [hx'.self_of_nhds.2]
    exact mul_ne_zero (hxr _ (F16.Glue.simpleRoot_mem_roots cs j)) hx'.self_of_nhds.1
  obtain ⟨a, ha⟩ := sol_one (pchi χ (P c0)) l (g1 c0) hne
  have hp0 : ∀ c, c ≠ c0 → ∀ w, f' c w = 0 := fun c hc => by
    have : IsEmpty (P c) := ⟨fun a => Set.disjoint_left.1 (hP.disj c c0 hc) a.2 (by rw [(hcov a.1).2 ⟨c, a.2⟩]; exact hc0)⟩
    exact sol_empty (pchi χ (P c)) (g1 c)
  have hcx : ContinuousAt (p c0) x := hpa.continuousAt
  refine ⟨a, ?_⟩
  filter_upwards [g2, hx', hcx.eventually ha] with y b1 b2 b3
  rw [b1, Finset.sum_eq_single c0 (fun c _ hc => hp0 c hc _) fun h => absurd (Finset.mem_univ c0) h, b3, b2.2]

end Nf

end PLZ5
