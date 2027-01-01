/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocClosed
public import Library.MilnorTools.ConeDense
public import Library.MilnorTools.CommZero
public import Library.MilnorTools.LiftTrueReal
public import Library.MilnorTools.LiftOfFlat
public import Library.MilnorTools.FrameSymm

@[expose] public section

/-!
# Sectors, real flat functions, and the locus `Σ`

HAND PROOF. (1) `good_nice`: let `S` be open and convex without mirror points. Up to finitely many choices of signs of the real parts of the roots, `S` is covered by the closures of its parts in the sign cones. On such a cone the gradient of a flat function is bounded on bounded parts, and a flat function on `S` extends from the common part to the cone. So its gradient is bounded on bounded parts of `S`. As `S` is convex, it is Lipschitz there and has a
limit at each point of the closure. (2) So a germ at a regular point `u` near `y` has a value at `y` (`Val`): take an open convex set of regular points with `u` in it and `y` in its closure (`nice_ex`, an open cone with apex `y` cut with a small ball). The value does not depend on this set, by the segment from `u` to `y` (`val_uniq`), and it does not change along a path near `y` (`cont_val`). (3) `reg_conn`: the regular points of an open convex set are connected: on the
complex line through two points only finitely many points are on mirrors, and one of finitely many arcs avoids them. (4) `comp_eq`, `sector_nice`, `sector_ex`: a sector at `z` is the part of a small ball where the real parts of `e b(x)`, `b(z) = 0`, have given signs. So it is open and convex, it has no mirror point, and `z` is in its closure. Sectors exist. (5) `real_ex`, `real_uniq`: a real structure on the flat functions with the given basis on the chamber exists by the
theorem on the real form, after a twist by `i^m`. It is unique: two such structures agree on the tube over the chamber, where both are the real span of the same basis, and so at each regular point by continuation and by the action of `W` (`form_le`). (6) `rlim_all`: the property that all real flat functions have a real limit at `x` does not depend on the open convex set: the statement that all values at `x` of the real germs at `v` are real is constant for `v` in the connected set of the
regular points near `x`. So `sig_iff`: `x ∈ Σ` can be tested on any one such set. (7) `hom_ray`: a flat function `f` on a cone has `f(rz) = r^κ f(z)` for `r > 0`, because the Euler equation makes the derivative of `e^(-κs) f(e^s z)` equal to 0.

FIDELITY. `Sig` is the set of Definition 3.3, `IsSector` is its sector and `IsRl` its real structure. The file prepares Lemma 3.4 and is a support file; the printed lemma is stated in the folder `MilnorFibres/`. A positive factor of a basis function does not change the real span.
-/

set_option autoImplicit false


noncomputable section

namespace Z3Flat

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open BOUNDM (Goodm)

open HREALM (IsRealFormm sol_ext sol_eqOn)

open ORTHM (IsEdgeBasism)

open CLSOL (NoMirror)

open CLBOUND (Zn)

open CLHREAL (wC)

open ODDPLAN (uS)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `S` is open, convex and has no point on a mirror -/
def Nice (cs : CoxeterSystem M W) (S : Set (B → ℂ)) : Prop := IsOpen S ∧ Convex ℝ S ∧ NoMirror cs S

theorem nm_iff {S : Set (B → ℂ)} : NoMirror cs S ↔ ∀ z ∈ S, ∀ b ∈ roots cs, pr M b z ≠ 0 := by
  constructor
  · intro h z hz b hb
    obtain ⟨e, rfl⟩ := SETCMP.reg_iff'.2 (h z hz)
    exact pr_ne cs hb e.2
  · intro h z hz u hu; exact h z hz _ (LINEZ.pos_root cs hu)

theorem reg_of {S : Set (B → ℂ)} (h : NoMirror cs S) {z : B → ℂ} (hz : z ∈ S) : ∃ e : Reg cs, vc cs e.1 = z := SETCMP.reg_iff'.2 (h z hz)

/-- a real direction off all mirrors -/
theorem dir_ex (hM : IsIrreducible M) (χ : Bicolouring cs) : ∃ d : B → ℂ, ∀ b ∈ roots cs, (pr M b d).re ≠ 0 := by
  obtain ⟨x₀, δ, hδ, h0, -, -⟩ := CLBOUND.reg_ex cs χ hM
  refine ⟨cv x₀, fun b hb h => ?_⟩
  rw [CLHREAL.pr_cv, Complex.ofReal_re] at h
  have := h0 b hb
  rw [h, abs_zero] at this; linarith

theorem gen_dir {d : B → ℂ} (hd : ∀ b ∈ roots cs, (pr M b d).re ≠ 0) (x : B → ℂ) : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ b ∈ roots cs, (pr M b (x + (s : ℂ) • d)).re ≠ 0 := by
  refine (CLBOUND.roots_fin cs).eventually_all.2 fun b hb => ?_
  have e1 : ∀ s : ℝ, (pr M b (x + (s : ℂ) • d)).re = (pr M b x).re + s * (pr M b d).re := fun s => by
    rw [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
  by_cases h : (pr M b x).re = 0
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [e1, h, zero_add]; exact mul_ne_zero (ne_of_gt hs) (hd b hb)
  · have hc : Continuous fun s : ℝ => (pr M b x).re + s * (pr M b d).re := by fun_prop
    have := hc.continuousAt.eventually_ne (x := (0 : ℝ)) (y := (0 : ℝ)) (by simpa using h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this] with s hs
    rw [e1]; exact hs

theorem dir_tend (x d : B → ℂ) : Tendsto (fun s : ℝ => x + (s : ℂ) • d) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous fun s : ℝ => x + (s : ℂ) • d := by fun_prop
  have := hc.tendsto 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- the finitely many choices of signs -/
theorem sig_fin (cs : CoxeterSystem M W) : {P : Set (B →₀ ℝ) | P ⊆ roots cs ∧ ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P}.Finite := (CLBOUND.roots_fin cs).finite_subsets.subset fun _ hP => hP.1

theorem sig_of {x : B → ℂ} (h : ∀ b ∈ roots cs, (pr M b x).re ≠ 0) : ∃ P ∈ {P : Set (B →₀ ℝ) | P ⊆ roots cs ∧ ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P}, x ∈ Zn M 1 P ∅ := by
  refine ⟨{b | b ∈ roots cs ∧ 0 < (pr M b x).re}, ⟨fun b hb => hb.1, fun b hb => ?_⟩, fun b hb => by rw [one_mul]; exact hb.2, fun b hb => absurd hb (notMem_empty b)⟩
  rcases lt_or_gt_of_ne (h b hb) with h' | h'
  · refine Or.inr ⟨CLBOUND.neg_root cs hb, ?_⟩
    rw [CLSOL.pr_neg, Complex.neg_re]; linarith
  · exact Or.inl ⟨hb, h'⟩

/-- **each open convex set without mirror points is good**: each flat function on it has a bounded gradient on bounded parts and extends continuously to the closure -/
theorem good_nice (hM : IsIrreducible M) {S : Set (B → ℂ)} (hS : Nice cs S) : Goodm cs χ m S := by
  obtain ⟨hO, hC, hN⟩ := hS
  refine ⟨hO, hC, hN, fun f hf => ?_⟩
  have h1 : ∀ r : ℝ, ∃ C : ℝ, ∀ z ∈ S, ‖z‖ ≤ r → ‖fderiv ℂ f z‖ ≤ C := fun r => by
    have h2 : ∀ P ∈ {P : Set (B →₀ ℝ) | P ⊆ roots cs ∧ ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P}, ∃ C : ℝ, ∀ z ∈ S, z ∈ Zn M 1 P ∅ → ‖z‖ ≤ r + 1 → ‖fderiv ℂ f z‖ ≤ C := fun P hP => by
      have hG : Goodm cs χ m (Zn M 1 P ∅) := BOUNDM.good_Zn cs χ m hM (by simp) hP.1 (empty_subset _) fun b hb => (hP.2 b hb).elim Or.inl fun h => Or.inr (Or.inl h)
      by_cases hne : ∃ z₀, z₀ ∈ S ∧ z₀ ∈ Zn M 1 P ∅
      · obtain ⟨z₀, h3, h4⟩ := hne
        obtain ⟨F, hF, hFe⟩ := sol_ext cs χ m hM hG.1 hG.2.1 hG.2.2.1 hO hC h4 h3 hf
        obtain ⟨C, hC'⟩ := (hG.2.2.2 F hF).1 (r + 1)
        refine ⟨C, fun z hz hz' hr => ?_⟩
        have h5 : F =ᶠ[𝓝 z] f := by filter_upwards [hO.mem_nhds hz, hG.1.mem_nhds hz'] with y h6 h7 using hFe y h6 h7
        rw [← h5.fderiv_eq]; exact hC' z hz' hr
      · exact ⟨0, fun z hz hz' => absurd ⟨z, hz, hz'⟩ hne⟩
    choose! C hC' using h2
    obtain ⟨c, hc⟩ := ((sig_fin cs).image C).bddAbove
    refine ⟨c, fun z hz hr => ?_⟩
    obtain ⟨d, hd⟩ := dir_ex hM χ
    have h3 : ContinuousAt (fun x => ‖fderiv ℂ f x‖) z := (hf z hz).1.fderiv.continuousAt.norm
    refine le_of_tendsto (h3.tendsto.comp (dir_tend z d)) ?_
    have h4 : ∀ᶠ x in 𝓝 z, x ∈ S ∧ ‖x‖ < r + 1 := (hO.eventually_mem hz).and (continuous_norm.continuousAt.eventually_lt continuousAt_const (by linarith))
    filter_upwards [gen_dir hd z, (dir_tend z d).eventually h4] with s h5 h6
    obtain ⟨P, hP, h7⟩ := sig_of h5
    exact (hC' P hP _ h6.1 h7 h6.2.le).trans (hc ⟨P, hP, rfl⟩)
  have h2 : ∀ r : ℝ, ∃ L : NNReal, LipschitzOnWith L f (S ∩ Metric.closedBall 0 r) := fun r => by
    obtain ⟨C, hC'⟩ := h1 r
    refine ⟨C.toNNReal, Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (𝕜 := ℂ) (fun x hx => (hf x hx.1).1.differentiableAt.hasFDerivAt.hasFDerivWithinAt) (fun x hx => ?_) (hC.inter (convex_closedBall _ _))⟩
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC' x hx.1 (mem_closedBall_zero_iff.1 hx.2)).trans (Real.le_coe_toNNReal C)
  exact ⟨h1, h2, LOC6Z.extends_cl h2 fun x hx => (hf x hx).1.continuousAt.continuousWithinAt⟩

theorem lim_ex (hM : IsIrreducible M) {S : Set (B → ℂ)} (hS : Nice cs S) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ S, IsSolm cs χ m f z) {y : B → ℂ} (hy : y ∈ closure S) : ∃ c, Tendsto f (𝓝[S] y) (𝓝 c) := by
  obtain ⟨-, -, F, h1, h2⟩ := (good_nice (χ := χ) (m := m) hM hS).2.2.2 f hf
  exact ⟨F y, (((h1 y hy).mono subset_closure).tendsto).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using h2 hz)⟩

/-- the points of the segment from `u` to `y`, without `y`, are in `S` -/
theorem seg_mem {S : Set (B → ℂ)} (hO : IsOpen S) (hC : Convex ℝ S) {y u : B → ℂ} (hu : u ∈ S) (hy : y ∈ closure S) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : y + (s : ℂ) • (u - y) ∈ S := by
  have h2 := hC.combo_interior_closure_mem_interior (hO.interior_eq.symm ▸ hu) hy h0 (sub_nonneg.2 h1) (by ring)
  rw [hO.interior_eq] at h2
  convert h2 using 1
  ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring

theorem seg_tend {S : Set (B → ℂ)} (hO : IsOpen S) (hC : Convex ℝ S) {y u : B → ℂ} (hu : u ∈ S) (hy : y ∈ closure S) : Tendsto (fun s : ℝ => y + (s : ℂ) • (u - y)) (𝓝[>] 0) (𝓝[S] y) :=
  tendsto_nhdsWithin_iff.2 ⟨dir_tend y _, by filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs using seg_mem hO hC hu hy hs.1 hs.2⟩

/-- `c` is the value at `y` of the germ `f` at `u`: the limit at `y` of the continuation of `f` to an open convex set of regular points with `u` in it and `y` in its closure -/
def Val (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (y u : B → ℂ) (f : (B → ℂ) → ℂ) (c : ℂ) : Prop :=
  ∃ S F, Nice cs S ∧ u ∈ S ∧ y ∈ closure S ∧ (∀ z ∈ S, IsSolm cs χ m F z) ∧ F =ᶠ[𝓝 u] f ∧ Tendsto F (𝓝[S] y) (𝓝 c)

theorem val_uniq {y u : B → ℂ} {f f' : (B → ℂ) → ℂ} {c c' : ℂ} (hf : f =ᶠ[𝓝 u] f') (h : Val cs χ m y u f c) (h' : Val cs χ m y u f' c') : c = c' := by
  obtain ⟨S, F, hS, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨S', F', hS', h1', h2', h3', h4', h5'⟩ := h'
  obtain ⟨V, hV, hVo, hVu⟩ := eventually_nhds_iff.1 ((h4.trans hf).trans h4'.symm)
  have h6 : Set.EqOn F F' (S ∩ S') := sol_eqOn cs χ m (hS.2.1.inter hS'.2.1) (fun z hz => h3 z hz.1) (fun z hz => h3' z hz.2) hVo ⟨h1, h1'⟩ hVu (fun z hz _ => hV z hz) (hS.1.inter hS'.1)
  refine tendsto_nhds_unique (h5.comp (seg_tend hS.1 hS.2.1 h1 h2)) ((h5'.comp (seg_tend hS'.1 hS'.2.1 h1' h2')).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  exact (h6 ⟨seg_mem hS.1 hS.2.1 h1 h2 hs.1 hs.2, seg_mem hS'.1 hS'.2.1 h1' h2' hs.1 hs.2⟩).symm

/-- `U` is a small neighbourhood of `y`: open, convex, and the mirrors that meet it contain `y` -/
def Small (cs : CoxeterSystem M W) (y : B → ℂ) (U : Set (B → ℂ)) : Prop := IsOpen U ∧ Convex ℝ U ∧ y ∈ U ∧ ∀ x ∈ U, ∀ b ∈ roots cs, pr M b y ≠ 0 → pr M b x ≠ 0

theorem small_ex (cs : CoxeterSystem M W) (y : B → ℂ) : ∃ r > 0, ∀ x ∈ Metric.ball y r, ∀ b ∈ roots cs, pr M b y ≠ 0 → pr M b x ≠ 0 := by
  have h : ∀ᶠ x in 𝓝 y, ∀ b ∈ roots cs, pr M b y ≠ 0 → pr M b x ≠ 0 := (CLBOUND.roots_fin cs).eventually_all.2 fun b _ => by
    by_cases h : pr M b y = 0
    · exact Eventually.of_forall fun x h' => absurd h h'
    · exact ((pr M b).continuous.continuousAt.eventually_ne h).mono fun x hx _ => hx
  exact Metric.eventually_nhds_iff_ball.1 h

theorem small_ball {y : B → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ x ∈ Metric.ball y r, ∀ b ∈ roots cs, pr M b y ≠ 0 → pr M b x ≠ 0) : Small cs y (Metric.ball y r) :=
  ⟨Metric.isOpen_ball, convex_ball _ _, Metric.mem_ball_self hr, h⟩

/-- the convex set for a regular point `u` near `y` -/
theorem nice_ex {y : B → ℂ} {U : Set (B → ℂ)} (hU : Small cs y U) {u : B → ℂ} (hu : u ∈ U) (hr : ∀ b ∈ roots cs, pr M b u ≠ 0) : ∃ S, Nice cs S ∧ S ⊆ U ∧ u ∈ S ∧ y ∈ closure S := by
  obtain ⟨hO, hC, hy, hs⟩ := hU
  have h1 : ∀ᶠ v in 𝓝 (u - y), ∀ b ∈ roots cs, pr M b y = 0 → pr M b v ≠ 0 := (CLBOUND.roots_fin cs).eventually_all.2 fun b hb => by
    by_cases h : pr M b y = 0
    · refine ((pr M b).continuous.continuousAt.eventually_ne ?_).mono fun x hx _ => hx
      rw [map_sub, h, sub_zero]; exact hr b hb
    · exact Eventually.of_forall fun x h' => absurd h' h
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  let K : Set (B → ℂ) := {x | ∃ s : ℝ, 0 < s ∧ (s : ℂ) • (x - y) ∈ Metric.ball (u - y) δ}
  have hKo : IsOpen K := by
    have : K = ⋃ s : {s : ℝ // 0 < s}, {x | (s.1 : ℂ) • (x - y) ∈ Metric.ball (u - y) δ} := by ext x; simp [K]
    rw [this]
    exact isOpen_iUnion fun s => Metric.isOpen_ball.preimage (by fun_prop : Continuous fun x : B → ℂ => (s.1 : ℂ) • (x - y))
  have hKc : Convex ℝ K := by
    rintro x ⟨s, hs0, hx⟩ x' ⟨s', hs0', hx'⟩ a b ha hb hab
    have hp : 0 < a * s' + b * s := by
      rcases ha.eq_or_lt with h | h
      · rw [← h] at hab ⊢; rw [zero_add] at hab; rw [hab]; simpa using hs0
      · have := mul_pos h hs0'; have := mul_nonneg hb hs0.le; linarith
    refine ⟨s * s' / (a * s' + b * s), by positivity, ?_⟩
    have h3 := convex_ball (u - y) δ hx hx' (show 0 ≤ a * s' / (a * s' + b * s) by positivity) (show 0 ≤ b * s / (a * s' + b * s) by positivity) (by field_simp)
    convert h3 using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
    have hp' : ((a : ℂ) * s' + b * s) ≠ 0 := by exact_mod_cast hp.ne'
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    push_cast
    linear_combination ((s : ℂ) * s' / ((a : ℂ) * s' + b * s) * y i) * hab'
  refine ⟨U ∩ K, ⟨hO.inter hKo, hC.inter hKc, nm_iff.2 ?_⟩, inter_subset_left, ⟨hu, 1, one_pos, by simpa using hδ⟩, ?_⟩
  · rintro x ⟨hx, s, hs0, hx'⟩ b hb h0
    by_cases h : pr M b y = 0
    · refine h2 _ hx' b hb h ?_
      rw [map_smul, map_sub, h0, h, sub_zero, smul_zero]
    · exact hs x hx b hb h h0
  · refine mem_closure_of_tendsto (dir_tend y (u - y)) ?_
    filter_upwards [self_mem_nhdsWithin, (dir_tend y (u - y)).eventually (hO.mem_nhds hy)] with s hs0 h3
    have hs0 : 0 < s := hs0
    refine ⟨h3, s⁻¹, inv_pos.2 hs0, ?_⟩
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0.ne'
    rw [add_sub_cancel_left, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hs', one_smul]
    exact Metric.mem_ball_self hδ

/-- a germ at a regular point near `y` has a value at `y`; the germs of its continuation to a neighbourhood have the same value -/
theorem val_ex (hM : IsIrreducible M) {y : B → ℂ} {U : Set (B → ℂ)} (hU : Small cs y U) {u : B → ℂ} (hu : u ∈ U) (hr : ∀ b ∈ roots cs, pr M b u ≠ 0) {f : (B → ℂ) → ℂ} (hf : IsSolm cs χ m f u) :
    ∃ S F c, Nice cs S ∧ S ⊆ U ∧ u ∈ S ∧ (∀ z ∈ S, IsSolm cs χ m F z) ∧ F =ᶠ[𝓝 u] f ∧ ∀ u' ∈ S, Val cs χ m y u' F c := by
  obtain ⟨S, hS, h1, h2, h3⟩ := nice_ex hU hu hr
  obtain ⟨F, ⟨hF, hFf⟩, -⟩ := SOLM.germ_ex cs χ m hM hS.1 hS.2.1 hS.2.2 h2 hf
  obtain ⟨c, hc⟩ := lim_ex hM hS hF.1 h3
  exact ⟨S, F, c, hS, h1, h2, hF.1, hFf, fun u' hu' => ⟨S, F, hS, hu', h3, hF.1, EventuallyEq.rfl, hc⟩⟩

/-- the regular points of an open convex set are connected -/
theorem reg_conn (cs : CoxeterSystem M W) {U : Set (B → ℂ)} (hU : IsOpen U) (hc : Convex ℝ U) : IsPreconnected {x | x ∈ U ∧ ∀ b ∈ roots cs, pr M b x ≠ 0} := by
  refine isPreconnected_of_forall_pair fun u hu v hv => ?_
  let f : ℂ → B → ℂ := fun z => u + z • (v - u)
  have hf : Continuous f := by fun_prop
  have f0 : f 0 = u := by simp [f]
  have f1 : f 1 = v := by simp [f]
  let bad : Set ℂ := ⋃ b ∈ roots cs, {z | pr M b (f z) = 0}
  have hbad : bad.Finite := (CLBOUND.roots_fin cs).biUnion fun b hb => by
    refine Set.Subsingleton.finite fun z hz z' hz' => ?_
    have e : ∀ z, pr M b (f z) = pr M b u + z * pr M b (v - u) := fun z => by simp only [f, map_add, map_smul, smul_eq_mul]
    have h1 : pr M b u + z * pr M b (v - u) = 0 := (e z).symm.trans hz
    have h2 : pr M b u + z' * pr M b (v - u) = 0 := (e z').symm.trans hz'
    have h3 : pr M b (v - u) ≠ 0 := fun h => hu.2 b hb (by rw [h, mul_zero, add_zero] at h1; exact h1)
    exact mul_right_cancel₀ h3 (by linear_combination h1 - h2)
  have hg : ∀ z, z ∉ bad ↔ ∀ b ∈ roots cs, pr M b (f z) ≠ 0 := fun z => by simp [bad]
  let pt : ℝ → ℝ → ℂ := fun η t => ⟨t, η * (t * (1 - t))⟩
  have cpt : Continuous fun v : ℝ × ℝ => pt v.1 v.2 := by
    have : (fun v : ℝ × ℝ => pt v.1 v.2) = fun v => Complex.equivRealProdCLM.symm (v.2, v.1 * (v.2 * (1 - v.2))) := by funext v; apply Complex.ext <;> simp [pt]
    rw [this]; fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, f (pt η t) ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hf.comp cpt).continuousAt.eventually (hU.mem_nhds ?_)
    show f (pt 0 t) ∈ U
    have h2 := hc hu.1 hv.1 (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h3 : f (pt 0 t) = (1 - t) • u + t • v := by
      have h4 : pt 0 t = (t : ℂ) := by apply Complex.ext <;> simp [pt]
      rw [h4]; ext i; simp only [f, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
    rw [h3]; exact h2
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨η, ⟨e1, e2⟩, e3⟩ := ((Ioo_infinite hδ).diff (hbad.image fun b : ℂ => b.im / (b.re * (1 - b.re)))).nonempty
  have h3 := h2 (y := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos e1]; exact e2)
  refine ⟨(fun t => f (pt η t)) '' Icc 0 1, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (hf.comp (cpt.comp (by fun_prop : Continuous fun t : ℝ => (η, t)))).continuousOn⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨h3 t ht, (hg _).1 fun hb => ?_⟩
    rcases ht.1.eq_or_lt with h | h
    · have : pt η t = 0 := by rw [← h]; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 0).2 (by rw [f0]; exact hu.2) hb
    rcases ht.2.eq_or_lt with h' | h'
    · have : pt η t = 1 := by rw [h']; apply Complex.ext <;> simp [pt]
      rw [this] at hb; exact (hg 1).2 (by rw [f1]; exact hv.2) hb
    · refine e3 ⟨_, hb, ?_⟩
      show η * (t * (1 - t)) / (t * (1 - t)) = η
      have : t * (1 - t) ≠ 0 := (mul_pos h (by linarith)).ne'
      field_simp
  · show f (pt η 0) = u
    have : pt η 0 = 0 := by apply Complex.ext <;> simp [pt]
    rw [this, f0]
  · show f (pt η 1) = v
    have : pt η 1 = 1 := by apply Complex.ext <;> simp [pt]
    rw [this, f1]

/-- a SECTOR at `z` for a number `e` of modulus one, in a small ball: a component of the set of the `x` near `z` with `Re (e b(x)) ≠ 0` for all roots `b` with `b(z) = 0` -/
def IsSector (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ)) : Prop :=
  ∃ (e : ℂ) (r : ℝ) (x₀ : B → ℂ), ‖e‖ = 1 ∧ 0 < r ∧ (∀ x ∈ Metric.ball z r, ∀ b ∈ roots cs, pr M b z ≠ 0 → pr M b x ≠ 0) ∧
    x₀ ∈ {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → (e * pr M b x).re ≠ 0} ∧
    S = connectedComponentIn {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → (e * pr M b x).re ≠ 0} x₀

/-- a sector is given by signs -/
theorem comp_eq (cs : CoxeterSystem M W) {z : B → ℂ} {e : ℂ} {r : ℝ} {x₀ : B → ℂ} (h0 : x₀ ∈ {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → (e * pr M b x).re ≠ 0}) :
    connectedComponentIn {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → (e * pr M b x).re ≠ 0} x₀ = {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → 0 < (e * pr M b x₀).re * (e * pr M b x).re} := by
  have hcv : Convex ℝ {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → 0 < (e * pr M b x₀).re * (e * pr M b x).re} := by
    intro x hx y hy s t hs ht hst
    refine ⟨convex_ball z r hx.1 hy.1 hs ht hst, fun b hb h => ?_⟩
    have h1 := hx.2 b hb h
    have h2 := hy.2 b hb h
    have h3 : (e * pr M b (s • x + t • y)).re = s * (e * pr M b x).re + t * (e * pr M b y).re := by
      rw [show s • x + t • y = (s : ℂ) • x + (t : ℂ) • y by ext i; simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add, Complex.add_re, mul_left_comm, mul_left_comm e, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [h3]
    have h4 : (e * pr M b x₀).re * (s * (e * pr M b x).re + t * (e * pr M b y).re) = s * ((e * pr M b x₀).re * (e * pr M b x).re) + t * ((e * pr M b x₀).re * (e * pr M b y).re) := by ring
    rw [h4]
    rcases hs.eq_or_lt with h5 | h5
    · rw [← h5, zero_add] at hst; rw [← h5, hst]; simpa using h2
    · have := mul_pos h5 h1; have := mul_nonneg ht h2.le; linarith
  refine Subset.antisymm (fun x hx => ?_) (hcv.isPreconnected.subset_connectedComponentIn ⟨h0.1, fun b hb h => ?_⟩ fun x hx => ⟨hx.1, fun b hb h h' => ?_⟩)
  · have hs := connectedComponentIn_subset _ _ hx
    refine ⟨hs.1, fun b hb h => ?_⟩
    by_contra hn
    have hn := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero (h0.2 b hb h) (hs.2 b hb h))
    have hc : ContinuousOn (fun y => (e * pr M b x₀).re * (e * pr M b y).re) (connectedComponentIn {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → (e * pr M b x).re ≠ 0} x₀) :=
      (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (pr M b).continuous))).continuousOn
    obtain ⟨y, hy, hy0⟩ := isPreconnected_connectedComponentIn.intermediate_value hx (mem_connectedComponentIn h0) hc ⟨hn.le, mul_self_nonneg (e * pr M b x₀).re⟩
    exact mul_ne_zero (h0.2 b hb h) ((connectedComponentIn_subset _ _ hy).2 b hb h) hy0
  · exact mul_self_pos.2 (h0.2 b hb h)
  · have := hx.2 b hb h
    rw [h', mul_zero] at this; exact lt_irrefl _ this

/-- the properties of a sector: open, convex, no mirror points; `Y_ℂ` near `z` is in its closure, `Y` the smallest flat with `z ∈ Y_ℂ` -/
theorem sector_nice {z : B → ℂ} {S : Set (B → ℂ)} (h : IsSector cs z S) : Nice cs S ∧ S.Nonempty ∧ z ∈ closure S ∧
    ∃ r > 0, S ⊆ Metric.ball z r ∧ (∀ x ∈ Metric.ball z r, ∀ b ∈ roots cs, pr M b z ≠ 0 → pr M b x ≠ 0) ∧ ∀ y ∈ Metric.ball z r, (∀ b ∈ roots cs, pr M b z = 0 → pr M b y = 0) → y ∈ closure S := by
  obtain ⟨e, r, x₀, he, hr, hs, h0, rfl⟩ := h
  rw [comp_eq cs h0]
  have hmem : x₀ ∈ {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → 0 < (e * pr M b x₀).re * (e * pr M b x).re} := ⟨h0.1, fun b hb h => mul_self_pos.2 (h0.2 b hb h)⟩
  have hcl : ∀ y ∈ Metric.ball z r, (∀ b ∈ roots cs, pr M b z = 0 → pr M b y = 0) → y ∈ closure {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → 0 < (e * pr M b x₀).re * (e * pr M b x).re} := fun y hy hy0 => by
    refine mem_closure_of_tendsto (dir_tend y (x₀ - y)) ?_
    filter_upwards [self_mem_nhdsWithin, (dir_tend y (x₀ - y)).eventually (Metric.isOpen_ball.mem_nhds hy)] with s hs0 h3
    refine ⟨h3, fun b hb h => ?_⟩
    have h4 : (e * pr M b (y + (s : ℂ) • (x₀ - y))).re = s * (e * pr M b x₀).re := by
      rw [map_add, map_smul, map_sub, hy0 b hb h, sub_zero, zero_add, smul_eq_mul, mul_left_comm, Complex.re_ofReal_mul]
    rw [h4, mul_left_comm]; exact mul_pos hs0 (mul_self_pos.2 (h0.2 b hb h))
  refine ⟨⟨?_, ?_, nm_iff.2 fun x hx b hb hb0 => ?_⟩, ⟨x₀, hmem⟩, hcl z (Metric.mem_ball_self hr) fun b _ h => h, r, hr, fun x hx => hx.1, hs, hcl⟩
  · have : {x | x ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b z = 0 → 0 < (e * pr M b x₀).re * (e * pr M b x).re} = Metric.ball z r ∩ ⋂ b ∈ {b | b ∈ roots cs ∧ pr M b z = 0}, {x | 0 < (e * pr M b x₀).re * (e * pr M b x).re} := by
      ext x; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, and_imp]
    rw [this]
    exact Metric.isOpen_ball.inter (((CLBOUND.roots_fin cs).subset (sep_subset _ _)).isOpen_biInter fun b _ => isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (pr M b).continuous))))
  · intro x hx y hy s t hs ht hst
    refine ⟨convex_ball z r hx.1 hy.1 hs ht hst, fun b hb h => ?_⟩
    have h1 := hx.2 b hb h
    have h2 := hy.2 b hb h
    have h3 : (e * pr M b (s • x + t • y)).re = s * (e * pr M b x).re + t * (e * pr M b y).re := by
      rw [show s • x + t • y = (s : ℂ) • x + (t : ℂ) • y by ext i; simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add, Complex.add_re, mul_left_comm, mul_left_comm e, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [h3]
    have h4 : (e * pr M b x₀).re * (s * (e * pr M b x).re + t * (e * pr M b y).re) = s * ((e * pr M b x₀).re * (e * pr M b x).re) + t * ((e * pr M b x₀).re * (e * pr M b y).re) := by ring
    rw [h4]
    rcases hs.eq_or_lt with h5 | h5
    · rw [← h5, zero_add] at hst; rw [← h5, hst]; simpa using h2
    · have := mul_pos h5 h1; have := mul_nonneg ht h2.le; linarith
  · by_cases h : pr M b z = 0
    · have := hx.2 b hb h
      rw [hb0, mul_zero, Complex.zero_re, mul_zero] at this; exact lt_irrefl _ this
    · exact hs x hx.1 b hb h hb0

theorem sector_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (z : B → ℂ) : ∃ S, IsSector cs z S := by
  obtain ⟨r, hr, h1⟩ := small_ex cs z
  obtain ⟨d, hd⟩ := dir_ex hM χ
  obtain ⟨s, h2, h3⟩ := ((gen_dir hd z).and ((dir_tend z d).eventually (Metric.ball_mem_nhds z hr))).exists
  exact ⟨_, 1, r, _, by simp, hr, h1, ⟨h3, fun b hb _ => by rw [one_mul]; exact h2 b hb⟩, rfl⟩

/-- `G t` is the germ at `γ t` of the continuation along the path `γ` -/
def IsCont (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (γ : ℝ → B → ℂ) (G : ℝ → (B → ℂ) → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, IsSolm cs χ m (G t) (γ t) ∧ ∀ᶠ t' in 𝓝[Icc 0 1] t, G t' =ᶠ[𝓝 (γ t')] G t

/-- the value at `y` does not change along a path near `y` -/
theorem cont_val (hM : IsIrreducible M) {y : B → ℂ} {U : Set (B → ℂ)} (hU : Small cs y U) {γ : ℝ → B → ℂ} {G : ℝ → (B → ℂ) → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∧ ∀ b ∈ roots cs, pr M b (γ t) ≠ 0)
    (hG : IsCont cs χ m γ G) {c : ℂ} (h0 : Val cs χ m y (γ 0) (G 0) c) : ∀ t ∈ Icc (0 : ℝ) 1, Val cs χ m y (γ t) (G t) c := by
  refine RAYM.const_on isPreconnected_Icc (p := fun t => Val cs χ m y (γ t) (G t) c) (fun t ht => ?_) ⟨le_rfl, zero_le_one⟩ h0
  obtain ⟨S, F, c', hS, h1, h2, h3, h4, h5⟩ := val_ex hM hU (hγU t ht).1 (hγU t ht).2 (hG t ht).1
  obtain ⟨V, hV, hVo, hVt⟩ := eventually_nhds_iff.1 h4
  have key : ∀ t', γ t' ∈ S → γ t' ∈ V → G t' =ᶠ[𝓝 (γ t')] G t → (Val cs χ m y (γ t') (G t') c ↔ c' = c) := fun t' a1 a2 a3 => by
    have h6 : F =ᶠ[𝓝 (γ t')] G t' := by filter_upwards [hVo.mem_nhds a2, a3] with z b1 b2; rw [hV z b1, b2]
    constructor
    · intro h; exact val_uniq h6 (h5 _ a1) h
    · rintro rfl
      obtain ⟨S', F', g1, g2, g3, g4, g5, g6⟩ := h5 _ a1
      exact ⟨S', F', g1, g2, g3, g4, g5.trans h6, g6⟩
  filter_upwards [(hG t ht).2, (hγ t ht).eventually (hS.1.mem_nhds h2), (hγ t ht).eventually (hVo.mem_nhds hVt)] with t' a1 a2 a3
  rw [key t' a2 a3 a1, key t h2 hVt EventuallyEq.rfl]

theorem val_of {y : B → ℂ} {S : Set (B → ℂ)} (hS : Nice cs S) {f g : (B → ℂ) → ℂ} (hf : ∀ z ∈ S, IsSolm cs χ m f z) {u : B → ℂ} (hu : u ∈ S) (hy : y ∈ closure S) (hg : f =ᶠ[𝓝 u] g) {c : ℂ} (hc : Tendsto f (𝓝[S] y) (𝓝 c)) : Val cs χ m y u g c :=
  ⟨S, f, hS, hu, hy, hf, hg, hc⟩

/-- `R` IS THE REAL STRUCTURE `𝒮_ℝ`: `R e` is the set of the germs at the regular point `e` of the real flat functions. `R` is a real form that is constant along continuation and stable under `W` (`IsRealFormm`), and on the chamber (the tube over it) it is the real span of `q_i = p_i` (`i ∈ I_0`, colour `false`)
and `q_k = i^m p_k` (`k ∈ I_1`, colour `true`), `p` the basis of lem:wall (`IsEdgeBasism`: `p_j(ω_l) = δ_jl`; positive factors of the `p_j` do not change the span). `real_uniq` and `real_ex`: there is exactly one such `R`. -/
structure IsRl (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Prop where
  form : IsRealFormm cs χ m R
  span : ∃ ω p, F8.IsFundamentalWeights M ω ∧ IsEdgeBasism cs χ m ω p ∧ FLOWM.SpanOn cs (uS χ m) p R

theorem weights_uniq {ω ω' : B → B →₀ ℝ} (h : F8.IsFundamentalWeights M ω) (h' : F8.IsFundamentalWeights M ω') (cs : CoxeterSystem M W) : ω = ω' := by
  funext i
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs (ω i - ω' i) (sub_ne_zero.2 hne)
  have h2 : ∀ v : B →₀ ℝ, CoxeterMatrix.geometricForm M v (ω i - ω' i) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single j c =>
      have h3 : (Finsupp.single j c : B →₀ ℝ) = c • Finsupp.single j 1 := by simp
      have h4 : CoxeterMatrix.geometricForm M (Finsupp.single j 1) (ω i) = if j = i then 1 else 0 := h i j
      have h5 : CoxeterMatrix.geometricForm M (Finsupp.single j 1) (ω' i) = if j = i then 1 else 0 := h' i j
      rw [h3, map_smul, LinearMap.smul_apply, map_sub, h4, h5, sub_self, smul_zero]
  rw [h2] at h1; exact lt_irrefl _ h1

theorem real_ex (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) : ∃ R, IsRl cs χ m R := by
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨p, hp⟩ := (ORTHM.unitProof_ORTHM B W M cs hM χ m hm ω hω).1
  obtain ⟨a, -, -, -, -, R, hR, hs⟩ := ODDREAL.unitProof_ODDREAL B W M cs hM χ m hm ω hω p hp
  have hI : (Complex.I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hI2 : (Complex.I ^ m : ℂ) * Complex.I ^ m = (((-1) ^ m : ℝ) : ℂ) := by rw [← mul_pow, Complex.I_mul_I]; push_cast; rfl
  refine ⟨BELTM.Rtw (Complex.I ^ m) R, BELTM.rtw_real hI hR, ω, p, hω, hp, fun e he f => (hs e he _).trans ?_⟩
  have e1 : ∀ i, ODDREAL.cw χ m i = Complex.I ^ m * (((if χ.colour i = true then (-1) ^ m else 1 : ℝ)) : ℂ) * uS χ m i := fun i => by
    unfold ODDREAL.cw uS
    split_ifs
    · rw [mul_assoc, mul_comm _ (Complex.I ^ m), ← mul_assoc, hI2, ← Complex.ofReal_mul, ← mul_pow]; norm_num
    · simp
  have hsq : ∀ i, (if χ.colour i = true then (-1) ^ m else 1 : ℝ) * (if χ.colour i = true then (-1) ^ m else 1 : ℝ) = 1 := fun i => by
    split_ifs
    · rw [← mul_pow]; norm_num
    · norm_num
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i * (if χ.colour i = true then (-1) ^ m else 1 : ℝ), hc.mono fun z hz => mul_left_cancel₀ hI (hz.trans ?_)⟩
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [e1]; push_cast; ring
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i * (if χ.colour i = true then (-1) ^ m else 1 : ℝ), hc.mono fun z hz => ?_⟩
    show Complex.I ^ m * f z = _
    rw [hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (fun r : ℝ => (r : ℂ)) (hsq i)
    simp only [Complex.ofReal_mul, Complex.ofReal_one] at this
    rw [e1, Complex.ofReal_mul]
    linear_combination (-(Complex.I ^ m * (c i : ℂ) * uS χ m i * p i z)) * this

/-- two real forms: an inclusion on the tube over the chamber gives the inclusion at each regular point -/
theorem form_le (hM : IsIrreducible M) {R R' : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) (hR' : IsRealFormm cs χ m R') (ht : ∀ e : Reg cs, vc cs e.1 ∈ OBEDGE.tube M → R e ⊆ R' e) (e : Reg cs) : R e ⊆ R' e := fun f hf => by
  obtain ⟨r, hr, h1⟩ := small_ex cs (vc cs e.1)
  have hN : NoMirror cs (Metric.ball (vc cs e.1) r) := nm_iff.2 fun z hz b hb => h1 z hz b hb (pr_ne cs hb e.2)
  have heO := Metric.mem_ball_self (x := vc cs e.1) hr
  obtain ⟨F, ⟨hF, hFf⟩, -⟩ := SOLM.germ_ex cs χ m hM Metric.isOpen_ball (convex_ball _ _) hN heO (RFJOINM.mem_sol cs hR hf)
  obtain ⟨g, hg⟩ := CLHREAL.ex_g cs (vc cs e.1)
  obtain ⟨z₀, h2, h3⟩ := (hg.and_eventually (Metric.ball_mem_nhds (vc cs e.1) hr)).exists
  obtain ⟨e₀, rfl⟩ := reg_of hN h3
  have h4 : F ∈ R e₀ := RFJOINM.along cs hR Metric.isOpen_ball (convex_ball _ _) hN hF.1 heO h3 (RAYM.real_germ hR hf hFf.symm)
  have h5 : F ∈ R' e₀ := by
    have e2 : ∀ {R : Reg cs → Set ((B → ℂ) → ℂ)}, IsRealFormm cs χ m R → (F ∈ R e₀ ↔ (fun z => F (wC cs g⁻¹ z)) ∈ R (g • e₀)) := fun {R} hR => by
      rw [FLOWM.inv_iff cs hR g e₀]
      simp only [CLHREAL.wC_inv]
    have h6 : vc cs (g • e₀).1 ∈ OBEDGE.tube M := by
      have := CLHREAL.wC_vc cs g e₀.1
      rw [this] at h2; exact h2
    exact (e2 hR').2 (ht _ h6 ((e2 hR).1 h4))
  exact RAYM.real_germ hR' (RFJOINM.along cs hR' Metric.isOpen_ball (convex_ball _ _) hN hF.1 h3 heO h5) hFf

theorem real_uniq (hM : IsIrreducible M) (hm : 1 ≤ m) {R R' : Reg cs → Set ((B → ℂ) → ℂ)} (h : IsRl cs χ m R) (h' : IsRl cs χ m R') : R = R' := by
  have key : ∀ {R R' : Reg cs → Set ((B → ℂ) → ℂ)}, IsRl cs χ m R → IsRl cs χ m R' → ∀ e, R e ⊆ R' e := fun {R R'} h h' => by
    obtain ⟨hR, ω, p, hω, hp, hs⟩ := h
    obtain ⟨hR', ω', p', hω', hp', hs'⟩ := h'
    obtain rfl := weights_uniq hω hω' cs
    have hpp : ∀ j, ∀ z ∈ OBEDGE.tube M, p j z = p' j z := fun j z hz => by
      have h2 := BOUNDM.expand cs χ m hm hM hω hp'.1 hp'.2 (hp.1 j) z (subset_closure hz)
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [hp.2, ite_eq_right hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), hp.2, ite_eq_left rfl, one_mul] at h2
      exact h2
    refine form_le hM hR hR' fun e h6 F h4 => ?_
    rw [hs' _ h6]
    rw [hs _ h6] at h4
    obtain ⟨c, hc⟩ := h4
    refine ⟨c, ?_⟩
    filter_upwards [hc, OBEDGE.isOpen_tube.mem_nhds h6] with z hz hz'
    rw [hz]; exact Finset.sum_congr rfl fun i _ => by rw [hpp i z hz']
  exact funext fun e => Subset.antisymm (key h h' e) (key h' h e)

/-- `f` is a real flat function on `S` -/
def RlOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (S : Set (B → ℂ)) (f : (B → ℂ) → ℂ) : Prop := (∀ z ∈ S, IsSolm cs χ m f z) ∧ ∀ e : Reg cs, vc cs e.1 ∈ S → f ∈ R e

/-- all real flat functions on `S` have a real limit at `x` -/
def RLim (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (x : B → ℂ) (S : Set (B → ℂ)) : Prop := ∀ f, RlOn cs χ m R S f → ∃ y : ℝ, Tendsto f (𝓝[S] x) (𝓝 (y : ℂ))

/-- **def:Sig**: the points `x` such that for one sector at `x` all real flat functions on this sector have a real limit at `x` -/
def Sig (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) : Set (B → ℂ) := {x | ∃ S, IsSector cs x S ∧ RLim cs χ m R x S}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem rl_ex (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {S : Set (B → ℂ)} (hS : Nice cs S) {e : Reg cs} (he : vc cs e.1 ∈ S) {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : ∃ F, RlOn cs χ m R S F ∧ F =ᶠ[𝓝 (vc cs e.1)] f := by
  obtain ⟨F, ⟨hF, hFf⟩, -⟩ := SOLM.germ_ex cs χ m hM hS.1 hS.2.1 hS.2.2 he (RFJOINM.mem_sol cs hR hf)
  exact ⟨F, ⟨hF.1, fun e' he' => RFJOINM.along cs hR hS.1 hS.2.1 hS.2.2 hF.1 he he' (RAYM.real_germ hR hf hFf.symm)⟩, hFf⟩

/-- **the condition does not depend on the sector**, and not on the shape of the sector: if it holds for one open convex set of regular points with `x` in its closure, then for all -/
theorem rlim_all (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {x : B → ℂ} {S S' : Set (B → ℂ)} (hS : Nice cs S) (hS' : Nice cs S') (hx : x ∈ closure S) (hx' : x ∈ closure S') (h : RLim cs χ m R x S) : RLim cs χ m R x S' := by
  obtain ⟨r, hr, h1⟩ := small_ex cs x
  have hU := small_ball hr h1
  obtain ⟨u, hu, huS⟩ := mem_closure_iff_nhds.1 hx _ (Metric.ball_mem_nhds x hr)
  obtain ⟨u', hu', huS'⟩ := mem_closure_iff_nhds.1 hx' _ (Metric.ball_mem_nhds x hr)
  let P : (B → ℂ) → Prop := fun v => ∀ e : Reg cs, vc cs e.1 = v → ∀ f ∈ R e, ∀ c, Val cs χ m x v f c → c.im = 0
  have hP : P u := by
    rintro e rfl f hf c hc
    obtain ⟨F, hF, hFf⟩ := rl_ex hM hR hS huS hf
    obtain ⟨y, hy⟩ := h F hF
    rw [val_uniq EventuallyEq.rfl hc (val_of hS hF.1 huS hx hFf hy)]; exact Complex.ofReal_im y
  have hP' : P u' := by
    refine RAYM.const_on (reg_conn cs hU.1 hU.2.1) (p := P) (fun v hv => ?_) ⟨hu, nm_iff.1 hS.2.2 u huS⟩ hP u' ⟨hu', nm_iff.1 hS'.2.2 u' huS'⟩
    obtain ⟨T, hT, h2, h3, h4⟩ := nice_ex hU hv.1 hv.2
    have key : ∀ v ∈ T, ∀ v' ∈ T, P v → P v' := by
      rintro v hv v' hv' h5 e' rfl f' hf' c hc
      obtain ⟨F, hF, hFf⟩ := rl_ex hM hR hT hv' hf'
      obtain ⟨e, rfl⟩ := reg_of hT.2.2 hv
      obtain ⟨c', hc'⟩ := lim_ex hM hT hF.1 h4
      rw [val_uniq EventuallyEq.rfl hc (val_of hT hF.1 hv' h4 hFf hc')]
      exact h5 e rfl F (hF.2 e hv) c' (val_of hT hF.1 hv h4 EventuallyEq.rfl hc')
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hT.1.mem_nhds h3)] with v' hv' using ⟨key v' hv' v h3, key v h3 v' hv'⟩
  intro f hf
  obtain ⟨c, hc⟩ := lim_ex hM hS' hf.1 hx'
  obtain ⟨e, rfl⟩ := reg_of hS'.2.2 huS'
  have h6 := hP' e rfl f (hf.2 e huS') c (val_of hS' hf.1 huS' hx' EventuallyEq.rfl hc)
  exact ⟨c.re, by rwa [show ((c.re : ℝ) : ℂ) = c from Complex.ext rfl (by simp [h6])]⟩

theorem sig_iff (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {x : B → ℂ} {S : Set (B → ℂ)} (hS : Nice cs S) (hx : x ∈ closure S) : x ∈ Sig cs χ m R ↔ RLim cs χ m R x S := by
  constructor
  · rintro ⟨S', h1, h2⟩
    obtain ⟨h3, -, h4, -⟩ := sector_nice h1
    exact rlim_all hM hR h3 hS h4 hx h2
  · intro h
    obtain ⟨S', h1⟩ := sector_ex hM χ x
    obtain ⟨h3, -, h4, -⟩ := sector_nice h1
    exact ⟨S', h1, rlim_all hM hR hS h3 hx h4 h⟩

/-- flat functions are homogeneous of degree `κ = (mh+2)/2` along rays -/
theorem hom_ray {S : Set (B → ℂ)} (hS : ∀ z ∈ S, ∀ t : ℝ, 0 < t → (t : ℂ) • z ∈ S) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ S, IsSolm cs χ m f z) {z : B → ℂ} (hz : z ∈ S) {r : ℝ} (hr : 0 < r) :
    f ((r : ℂ) • z) = ((r ^ (((m : ℝ) * χ.order + 2) / 2) : ℝ) : ℂ) * f z := by
  set κ : ℝ := ((m : ℝ) * χ.order + 2) / 2 with hκ
  let g : ℝ → ℂ := fun s => Complex.exp (-(κ * s : ℝ)) * f ((Real.exp s : ℂ) • z)
  have h1 : ∀ s, HasDerivAt g 0 s := fun s => by
    have hs := hf _ (hS z hz (Real.exp s) (Real.exp_pos s))
    have h2 : HasDerivAt (fun s : ℝ => ((Real.exp s : ℝ) : ℂ) • z) (((Real.exp s : ℝ) : ℂ) • z) s := ((Real.hasDerivAt_exp s).ofReal_comp).smul_const z
    have h3 := (hs.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h2
    have h4 : fderiv ℂ f (((Real.exp s : ℝ) : ℂ) • z) (((Real.exp s : ℝ) : ℂ) • z) = (κ : ℂ) * f (((Real.exp s : ℝ) : ℂ) • z) := by rw [hs.2.self_of_nhds.2, hκ]; push_cast; ring
    have h5 : HasDerivAt (fun s : ℝ => Complex.exp (-(κ * s : ℝ))) (Complex.exp (-(κ * s : ℝ)) * (-κ)) s := by
      have h6 : HasDerivAt (fun s : ℝ => (-(κ * s : ℝ) : ℂ)) (-κ : ℂ) s := by
        refine ((((hasDerivAt_id s).const_mul (-κ)).ofReal_comp).congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
      exact h6.cexp
    have h7 := h5.mul h3
    refine h7.congr_deriv ?_
    simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    rw [h4]; ring
  have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt) (fun s => (h1 s).deriv) (Real.log r) 0
  simp only [g, mul_zero, Real.exp_zero, Complex.ofReal_zero, Complex.ofReal_one, neg_zero, Complex.exp_zero, one_mul, one_smul, Real.exp_log hr] at h2
  have h3 : ((r ^ κ : ℝ) : ℂ) = Complex.exp ((κ * Real.log r : ℝ) : ℂ) := by rw [Real.rpow_def_of_pos hr, mul_comm, Complex.ofReal_exp]
  rw [← h2, h3, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end Z3Flat

end
