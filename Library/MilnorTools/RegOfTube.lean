/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.TwoOfCos
import Library.MilnorTools.LabelValues
import Library.MilnorTools.NearInv
import Library.MilnorTools.FrameAt
import Library.MilnorTools.EmNn
import Library.MilnorTools.RegBall

/-!
# The value at a vertex and the start of the shear function

Setting. `ω_i` is a fundamental weight, and `Π W_a` is its stabiliser, the product of the groups of the components `P_a` of the diagram without the node `i`. In the tube over the chamber each group has its edge functions `q_l`, the flat functions with a fixed behaviour at the walls, with positive factors `c_l`. `x(V, σ)` is the point whose edge functions have the values `V`, turned by `σ` on one colour. `m ≥ 2` is odd.

HAND PROOF.
1. (`arc_re`, `hom_tube`, `hom_pos`) The edge functions are homogeneous of degree `κ = (mh + 2)/2` along arcs in the tube.
2. (`reg_of_tube`, `inj_loc`, `uc`) A point of the tube is regular, and the edge functions are coordinates near it. So two paths in the tube with the same values and one common point are equal.
3. (`vv_of`, `ratio_all`, `quant`) Near `ω_i` the edge functions of `W` at the nodes `l ∈ P_a` are those of `W_a` at the point `p_a(y)`, up to factors, and the root forms have almost constant ratios. In a sector the value `q_i = 1` fixes the scale. So a point near `ω_i` with small other root forms and `q_i(y) = 1` is much nearer to `ω_i`.
4. (`real_loc`, `start`, `start3`) On the real chamber near `ω_i` the points `p_a(y)` are real. So at `s = 0` the point with the values `V = (1 at i, small at the other nodes)` is near `ω_i`, and `p_a` of it is the point of `W_a` with the values `V_a`.
5. (`hom4`, `path`) Now let `s` go from `0` to `1` in the angle `sσ`. The set of the `s` for which the turned point is near `ω_i` and `p_a` of it is the turned point of `W_a` is closed. It is open by the gap in step 3 and the uniqueness in step 2. So it is the whole interval. The points of `W_a` stay in the tube at all these angles by the theorem on good points (`UNIT_END`, `ex_good`); scaling makes them as small as needed (`good_smul`, `x_scale`).
6. (`GG`, `ql_start`, `ql_closed`, `ql_seg`) `Ql y` says that the belt map at the flat coordinates of `y` is the orbit of `y`. It holds at the end of the path of step 5 by the start value of the belt. It is an open and closed condition in the tube where the flat coordinates have positive real part. So it goes along segments.
7. (`seg_fib`, `fl_near`) Two points near `ω_i` with the same image under all `p_a` can be joined by a segment on which the images stay near the common image. So step 6 goes from the point of step 5 to the point that the section `ξ` gives.
8. (`tt_lim`, `UU_small`, `seed_core`) For the scaling `ρ → 0` the flat coordinate at the vertex is the function `k` plus `i` times a coordinate of the fan, which tends to `0`. So `k` tends to the limit of the normalised function `q_i`, which is `1`. For small `ρ` steps 6 and 7 give a point near `0` where the flat coordinates of the fan and the map `k` have the common value that the definition of a seed asks for.
The estimates in `quant`, `real_loc`, `path` and `seg_fib` are chains of explicit inequalities.

FIDELITY. This is a support file. It states no printed result. `unitProof_SEED` has no open hypothesis: the four statements in `seed_core` are theorems of other files.
-/

namespace HOLM
end HOLM

section Part_SDA

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open OBEDGE (tube)

open VROT (lam)

open RSTART (kap)

open JOINM (LO Fr1)

open CLBASE (Sp)

/-- between two points of the right half plane on one arc of length `< π` the arc stays in the right half plane -/
theorem arc_re {w : ℂ} {θ : ℝ} (h0 : 0 < w.re) (hθ : |θ| < Real.pi) (h1 : 0 < (Complex.exp ((θ : ℂ) * Complex.I) * w).re) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < (Complex.exp (((s * θ : ℝ) : ℂ) * Complex.I) * w).re := by
  have hw : w ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : ∀ t : ℝ, (Complex.exp ((t : ℂ) * Complex.I) * w).re = ‖w‖ * Real.cos (t + w.arg) := fun t => by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have ha : |w.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h0)
  rw [key] at h1 ⊢
  have hc : 0 < Real.cos (θ + w.arg) := (mul_pos_iff_of_pos_left hn).1 h1
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  obtain ⟨b1, b2⟩ := abs_lt.1 hθ
  have c1 : θ + w.arg < Real.pi / 2 := by
    by_contra h
    exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 h) (by linarith)) (not_le.2 hc)
  have c2 : -(Real.pi / 2) < θ + w.arg := by
    by_contra h
    rw [← Real.cos_neg] at hc
    exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [not_lt.1 h]) (by linarith)) (not_le.2 hc)
  refine mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (by linarith : 0 < θ + w.arg + Real.pi / 2), mul_nonneg (sub_nonneg.2 hs.2) (by linarith : 0 ≤ w.arg + Real.pi / 2)]
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (by linarith : 0 < Real.pi / 2 - (θ + w.arg)), mul_nonneg (sub_nonneg.2 hs.2) (by linarith : 0 ≤ Real.pi / 2 - w.arg)]

section G

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem kap_pos (χ : Bicolouring cs) (m : ℕ) : 0 < kap χ m := by unfold RSTART.kap; positivity

theorem tube_smul {y : B → ℂ} (h : y ∈ tube M) {t : ℝ} (ht : 0 < t) : (t : ℂ) • y ∈ tube M := fun j => by
  show 0 < (pr M (simpleRoot j) ((t : ℂ) • y)).re
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos ht (h j)

theorem tube_open : IsOpen (tube M) := by
  have : tube M = ⋂ j, {y : B → ℂ | 0 < (pr M (simpleRoot j) y).re} := by ext y; simp [OBEDGE.tube]
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (pr M (simpleRoot j)).continuous)

/-- homogeneity of a solution on the tube between two points of the tube on one arc -/
theorem hom_tube {q : (B → ℂ) → ℂ} (hq : ∀ z ∈ tube M, IsSolm cs χ m q z) {D : ℂ} {y : B → ℂ} (h0 : y ∈ tube M) (h1 : lam χ m D • y ∈ tube M) (hD : |D.im / kap χ m| < Real.pi) : q (lam χ m D • y) = Complex.exp D * q y := by
  refine VROT.hom_arc hq fun s hs j => ?_
  have e : Complex.exp ((s : ℂ) * (D / (((m : ℂ) * (χ.order : ℂ) + 2) / 2))) = ((Real.exp (s * (D.re / kap χ m)) : ℝ) : ℂ) * Complex.exp (((s * (D.im / kap χ m) : ℝ) : ℂ) * Complex.I) := by
    have e1 : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((kap χ m : ℝ) : ℂ) := by unfold RSTART.kap; push_cast; rfl
    rw [e1, Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    conv_lhs => rw [← Complex.re_add_im D]
    push_cast; ring
  show 0 < (pr M (simpleRoot j) (_ • y)).re
  rw [e, map_smul, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul]
  refine mul_pos (Real.exp_pos _) (arc_re (h0 j) hD ?_ hs)
  have h2 := h1 j
  rw [map_smul, smul_eq_mul, RSTART.lam_polar, mul_assoc, Complex.re_ofReal_mul] at h2
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h2

/-- the edge functions with their factors -/
def cq (c : B → ℝ) (q : B → (B → ℂ) → ℂ) (y : B → ℂ) : B → ℂ := fun j => (c j : ℂ) * q j y

variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j)

include hm hM hω hq hc

theorem cq_frame {e : Reg cs} (he : vc cs e.1 ∈ tube M) : IsFramem cs χ m (cq c q) e := by
  have h := ORTHM.QQ_frame cs hm hM hω hq hc (k := fun _ => 1) (by simp) he
  have e1 : ORTHM.QQ (fun _ => 1) c q = cq c q := by funext y j; unfold ORTHM.QQ cq; rw [one_mul]
  rw [e1] at h
  exact ⟨fun j => by have := h.1 j; simpa [ORTHM.QQ, cq] using this, h.2⟩

omit hq hc hω hm in
/-- a point of the tube is regular -/
theorem reg_of_tube (χ : Bicolouring cs) {y : B → ℂ} (h : y ∈ tube M) : ∃ e : Reg cs, vc cs e.1 = y := by
  have h1 : vc cs ((vcH cs).symm y) = y := (vcH cs).apply_symm_apply _
  refine ⟨⟨(vcH cs).symm y, (LINEZ.regC_iff cs _).1 ?_⟩, h1⟩
  rw [h1]; exact CLORTH.tube_reg cs hM χ h

/-- the edge functions are one to one near each point of the tube -/
theorem inj_loc {y : B → ℂ} (h : y ∈ tube M) : ∃ N ∈ 𝓝 y, Set.InjOn (cq c q) N := by
  obtain ⟨e, he⟩ := reg_of_tube hM χ h
  obtain ⟨H, h1, h2⟩ := ORTHM.frame_inv (cq_frame hm hM hω hq hc (e := e) (by rw [he]; exact h))
  rw [he] at h1
  exact ⟨H.source, H.open_source.mem_nhds h1, fun a ha b hb hab => H.injOn ha hb (by rw [h2, h2]; exact hab)⟩

/-- **UNIQUENESS OF PATHS IN THE TUBE** with given values of the edge functions -/
theorem uc {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {a b : X → B → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S) (ta : ∀ x ∈ S, a x ∈ tube M)
    (h : ∀ x ∈ S, cq c q (a x) = cq c q (b x)) {x₀ : X} (h0 : x₀ ∈ S) (he : a x₀ = b x₀) : Set.EqOn a b S := by
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have ha' : Continuous fun x : S => a x := continuousOn_iff_continuous_restrict.1 ha
  have hb' : Continuous fun x : S => b x := continuousOn_iff_continuous_restrict.1 hb
  have h1 : IsClosed {x : S | a x = b x} := isClosed_eq ha' hb'
  have h2 : IsOpen {x : S | a x = b x} := isOpen_iff_mem_nhds.2 fun x (hx : a x = b x) => by
    obtain ⟨N, hN, hi⟩ := inj_loc hm hM hω hq hc (ta x x.2)
    filter_upwards [ha'.continuousAt.eventually hN, hb'.continuousAt.eventually (show N ∈ 𝓝 (b x) from hx ▸ hN)] with x' h1 h2
    exact hi h1 h2 (h x' x'.2)
  have h3 : {x : S | a x = b x} = Set.univ := IsClopen.eq_univ ⟨h1, h2⟩ ⟨⟨x₀, h0⟩, he⟩
  intro x hx
  have : (⟨x, hx⟩ : S) ∈ {x : S | a x = b x} := by rw [h3]; trivial
  exact this

/-- **THE VALUES ALONG A LIFT**: near a point of the lift in the tube the property "the edge functions have the values of the family" is locally constant -/
theorem vl {P : Type} [TopologicalSpace P] {Q : P → B → ℂ} {S : Set P} (hS : IsOpen S) {x : P → Reg cs} (hx : LO cs χ m Q S x) {a₀ : P} (ha : a₀ ∈ S) (ht : vc cs (x a₀).1 ∈ tube M) :
    ∃ N ∈ 𝓝 a₀, N ⊆ S ∧ (∀ a ∈ N, vc cs (x a).1 ∈ tube M) ∧ ∀ (Z : Type) [TopologicalSpace Z] (f : Z → P) (z : Z), ContinuousAt f z → f z ∈ N → Sp (Q ∘ f) z → (∀ᶠ z' in 𝓝 z, cq c q (vc cs (x (f z')).1) = Q (f z')) → ∀ a ∈ N, cq c q (vc cs (x a).1) = Q a := by
  obtain ⟨g, hg⟩ := hx.2 a₀ ha
  have hxa : ContinuousAt x a₀ := hx.at hS ha
  have hxv : ContinuousAt (fun a => vc cs (x a).1) a₀ := CLBASE.rv_cont hxa
  have h1 : ∀ᶠ y in 𝓝 (vc cs (x a₀).1), AnalyticAt ℂ g y ∧ y ∈ tube M := (ORTHM.frame_an hg.1).eventually_analyticAt.and (tube_open.mem_nhds ht)
  obtain ⟨ρ, h2, h3⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h4 := JOINM.fr_near hxa hg
  obtain ⟨N, hN, oN, aN⟩ := mem_nhds_iff.1 (((hxv.eventually (Metric.ball_mem_nhds _ h2)).and (h4.and (hS.mem_nhds ha))))
  refine ⟨N, oN.mem_nhds aN, fun a h => (hN h).2.2, fun a h => (h3 _ (hN h).1).2, fun Z _ f z hf hz hs he a h => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hN hz
  have hxz : ContinuousAt (x ∘ f) z := ContinuousAt.comp (g := x) (f := f) (hx.at hS b3) hf
  have c1 : Fr1 cs χ m (Q ∘ f) (x ∘ f) g z := ⟨b2.1, hf.eventually b2.2⟩
  have c2 : Fr1 cs χ m (Q ∘ f) (x ∘ f) (cq c q) z := ⟨cq_frame hm hM hω hq hc (h3 _ b1).2, he⟩
  have c3 := JOINM.fr_uniq hM hxz hs c1 c2
  have c4 : AnalyticOnNhd ℂ g (Metric.ball (vc cs (x a₀).1) ρ) := fun y hy => (h3 y hy).1
  have c5 : AnalyticOnNhd ℂ (cq c q) (Metric.ball (vc cs (x a₀).1) ρ) := fun y hy => by
    obtain ⟨e, he⟩ := reg_of_tube hM χ (h3 y hy).2
    have := ORTHM.frame_an (cq_frame hm hM hω hq hc (e := e) (by rw [he]; exact (h3 y hy).2))
    rwa [he] at this
  have c6 := c4.eqOn_of_preconnected_of_eventuallyEq c5 (convex_ball _ _).isPreconnected b1 c3
  rw [← c6 (hN h).1]
  exact (hN h).2.1.2.self_of_nhds

end G

end SEEDU

end Part_SDA

section Part_SDB

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh)

attribute [local instance] FUSSLINK.setFin

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **THE DATA AT THE VERTEX, NOT TURNED**: at the point `ω_i` itself, on each sector `c_l q_l = c'_l (q'_l ∘ p₀_a)` -/
structure VV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (ω : B → B →₀ ℝ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (ω' : ∀ a, P a → P a →₀ ℝ) (q' : ∀ a, P a → (P a → ℂ) → ℂ) (c' : ∀ a, P a → ℝ)
    (t₀ : Fin r → ℝ) (p₀ : ∀ a, (B → ℂ) → P a → ℂ) : Prop where
  dat : Dat cs χ m i P ω q ω' q' t₀ p₀
  pos : ∀ j, 0 < c j
  pos' : ∀ a l, 0 < c' a l
  fr : ∀ k : ℝ, ∀ᶠ y in 𝓝 (cv (ω i) : B → ℂ), y ∈ Sec M i k → y ∈ tube M ∧ ∀ a, p₀ a y ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, (c l.1 : ℂ) * q l.1 y = (c' a l : ℂ) * q' a l (p₀ a y)

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

theorem im_lt (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (r : ℝ) (b : Bool) (s : ℝ) (hs : |s| ≤ 1) : |((r : ℂ) + (s : ℂ) * ctr m b).im / kap χ m| < Real.pi / 2 := by
  have h1 := RSTART.kap_ge hM χ m
  have h2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h3 := h2.trans_le h1
  have p0 := Real.pi_pos
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, RSTART.ctr_im', abs_div, abs_of_pos h3, div_lt_iff₀ h3, abs_mul]
  have h4 : |(if b then -(Real.pi * m / 2) else 0 : ℝ)| ≤ Real.pi * m / 2 := by
    split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have h5 : |s| * |(if b then -(Real.pi * m / 2) else 0 : ℝ)| ≤ 1 * (Real.pi * m / 2) := mul_le_mul hs h4 (abs_nonneg _) zero_le_one
  nlinarith

/-- the not turned data from the data `DV` -/
theorem vv_of {st s' R Hb R' Φ z p d x Hb' d' x' C} (D : RSTART.DV cs χ st m R Hb i P s' R' Φ z p ω q c d x Hb' ω' q' c' d' x' C t₀ p₀) : VV cs χ m i P ω q c ω' q' c' t₀ p₀ := by
  have H := D.dat
  obtain ⟨ρ, ρ0, h1, -⟩ := VEDGE.unitProof_S3 B W M cs χ m i r P ω q ω' q' t₀ p₀ H
  obtain ⟨k, k0, hf⟩ := D.frame
  have hCi : C = ((-Real.log (c i) : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ctr m (χ.colour i) := by rw [D.hC, Complex.ofReal_one, one_mul]
  have p0 := Real.pi_pos
  have im1 : |C.im / kap χ m| < Real.pi := by rw [hCi]; exact (im_lt H.irr χ m _ _ _ (by simp)).trans (by linarith)
  have im2 : ∀ a, |C.im / kap (pchi χ (P a)) m| < Real.pi := fun a => by rw [hCi]; exact (im_lt (H.comps.irr a) (pchi χ (P a)) m _ _ _ (by simp)).trans (by linarith)
  have key : ∀ a (l : P a), c l.1 * ρ a l = c' a l := fun a l => by
    have e1 : Tendsto (VEDGE.xx ω (ω i : B → ℝ)) (𝓝[>] 0) (𝓝 (cv (ω i))) := by
      have := (VEDGE.xx_cont (ω := ω) (ω i : B → ℝ)).tendsto 0
      rw [VEDGE.xx_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    have e2 : Tendsto (fun s => lam χ m C • VEDGE.xx ω (ω i : B → ℝ) s) (𝓝[>] 0) (𝓝 z) := by rw [D.hz]; exact e1.const_smul _
    obtain ⟨s, ⟨a1, a2⟩, a3⟩ := (((e1.eventually (h1 k)).and (e2.eventually hf)).and self_mem_nhdsWithin).exists
    have hy : ∀ j, 0 ≤ prR M (simpleRoot j) (ω i : B → ℝ) := fun j => by
      have h : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := H.wt i j
      rw [OBEDGE.prR_coe, h]; split_ifs <;> norm_num
    have hS := VEDGE.secO_sec (VEDGE.xx_sec (j := i) H.wt hy a3 k0)
    set η := VEDGE.xx ω (ω i : B → ℝ) s with hη
    obtain ⟨b1, b2⟩ := a1 hS
    obtain ⟨b3, b4⟩ := a2 (by rw [VROT.lam_c']; exact hS)
    obtain ⟨b5, b6⟩ := b2 a
    obtain ⟨b7, b8⟩ := b4 a
    have e3 : p a (lam χ m C • η) = lam (pchi χ (P a)) m C • p₀ a η := by
      rw [D.hp]; show lam (pchi χ (P a)) m C • p₀ a (lam χ m (-C) • lam χ m C • η) = _; rw [VROT.lam_c']
    have h3 := b8 l
    rw [e3] at b7 h3
    rw [hom_tube (fun y hy => (H.edge.1 l.1).1 y hy) b1 b3 im1, hom_tube (fun y hy => ((H.edge' a).1 l).1 y hy) b5 b7 (im2 a), b6 l] at h3
    have hne : q' a l (p₀ a η) ≠ 0 := fun h0 => by
      have h4 := b6 l
      rw [h0, mul_zero, hη, VEDGE.xx_real] at h4
      rw [hη, VEDGE.xx_real] at b1
      have h5 := OBEDGE.re2c_tube.1 b1
      have h6 : ∀ x, x ∈ oCh M → x ∈ cCh M := fun x hx j => (hx j).le
      rw [ORTHM.edge_real cs H.hm H.irr H.wt H.edge (h6 _ h5)] at h4
      exact ((ORTHM.PP_open cs H.hm H.irr H.wt H.edge (h6 _ h5)).1 h5 l.1).ne' (by exact_mod_cast h4)
    have h7 : ((c l.1 * ρ a l : ℝ) : ℂ) = ((c' a l : ℝ) : ℂ) := by
      have h8 := Complex.exp_ne_zero C
      apply mul_right_cancel₀ (mul_ne_zero h8 hne)
      push_cast; linear_combination h3
    exact_mod_cast h7
  refine ⟨H, D.bd.pos, fun a => (D.bd' a).pos, fun k => ?_⟩
  filter_upwards [h1 k] with y hy hS
  obtain ⟨b1, b2⟩ := hy hS
  refine ⟨b1, fun a => ⟨(b2 a).1, fun l => ?_⟩⟩
  rw [(b2 a).2 l, ← key a l]; push_cast; ring

end V

end SEEDU

end Part_SDB

section Part_SDC

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh)

attribute [local instance] FUSSLINK.setFin

/-- a number near a number of a sector is in a larger sector -/
theorem st_num {A B : ℂ} {t μ K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (h0 : 0 < μ) (hμ : μ * (1 + K) * (K + 2) ≤ 1) (h : ‖(t : ℂ) * A - B‖ ≤ μ * ‖B‖) (h1 : 0 < B.re) (h2 : |B.im| ≤ K * B.re) : 0 < A.re ∧ |A.im| ≤ (K + 1) * A.re := by
  have h3 : ‖B‖ ≤ (1 + K) * B.re := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos h1]; linarith
  set ν := μ * (1 + K) with hν
  have n0 : 0 < ν := by positivity
  have h4 : ‖(t : ℂ) * A - B‖ ≤ ν * B.re := h.trans (by rw [hν, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 h0.le)
  have a1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4)).1
  have a2 := (Complex.abs_im_le_norm _).trans h4
  rw [Complex.sub_re, Complex.re_ofReal_mul] at a1
  rw [Complex.sub_im, Complex.im_ofReal_mul] at a2
  have a3 : |t * A.im| ≤ (K + ν) * B.re := by
    have := abs_add_le (t * A.im - B.im) B.im
    rw [sub_add_cancel] at this; linarith
  rw [abs_mul, abs_of_pos ht] at a3
  have n1 : ν < 1 := by nlinarith
  have b1 : (1 - ν) * B.re ≤ t * A.re := by linarith
  have b2 : 0 < t * A.re := lt_of_lt_of_le (mul_pos (by linarith) h1) b1
  refine ⟨(mul_pos_iff_of_pos_left ht).1 b2, ?_⟩
  have b3 : (K + ν) * B.re ≤ (K + 1) * ((1 - ν) * B.re) := by
    have : K + ν ≤ (K + 1) * (1 - ν) := by nlinarith
    calc (K + ν) * B.re ≤ (K + 1) * (1 - ν) * B.re := mul_le_mul_of_nonneg_right this h1.le
      _ = _ := by ring
  have b4 : t * |A.im| ≤ t * ((K + 1) * A.re) := by
    calc t * |A.im| ≤ (K + 1) * ((1 - ν) * B.re) := a3.trans b3
      _ ≤ (K + 1) * (t * A.re) := mul_le_mul_of_nonneg_left b1 (by linarith)
      _ = _ := by ring
  exact le_of_mul_le_mul_left b4 ht

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

/-- the ratio of the root forms at `ω_i` -/
theorem ratio_all (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) {μ : ℝ} (m0 : 0 < μ) (m1 : μ < 1) : ∀ᶠ y in 𝓝 (cv (ω i) : B → ℂ), ∀ a (l : P a), ‖(t₀ a : ℂ) * pr M (simpleRoot l.1) y - pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a y)‖ ≤ μ * ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a y)‖ := by
  have h1 := eventually_all.2 fun a => (H.dat.loc a).ratio' (ε := t₀ a * μ / 2) (by have := (H.dat.loc a).pos; positivity)
  filter_upwards [h1] with y hy a l
  exact RSTART.pert (H.dat.loc a).pos m0 m1 (hy a l)

theorem norm_exp (hM : IsIrreducible M) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) (v : B → ℂ) : v = ∑ k, pr M (simpleRoot k) v • cv (ω k) :=
  CLFLOWR.ex_om cs hM χ hω (fun z h => CLFLOW.pr_inj cs hM χ h) v

/-- **THE POINT `ω_i` IS ISOLATED ON THE LEVEL `q_i = 1`** in a sector: the i-th value fixes the scale -/
theorem quant (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) {K : ℝ} (hK : 0 ≤ K) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ y : B → ℂ, y ∈ Sec M i K → ‖y - cv (ω i)‖ ≤ ε → (∀ l, l ≠ i → ‖pr M (simpleRoot l) y‖ < δ) → q i y = 1 → ‖y - cv (ω i)‖ < ε := by
  have hM := H.dat.irr
  have hω := H.dat.wt
  set Cc : ℝ := ∑ k, ‖(cv (ω k) : B → ℂ)‖ with hCc
  have Cc0 : 0 ≤ Cc := Finset.sum_nonneg fun k _ => norm_nonneg _
  have hle : ∀ (v : B → ℂ) (d : ℝ), (∀ k, ‖pr M (simpleRoot k) v‖ ≤ d) → ‖v‖ ≤ d * Cc := fun v d hd => by
    conv_lhs => rw [norm_exp hM χ hω v]
    refine (norm_sum_le _ _).trans ?_
    rw [hCc, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hd k) (norm_nonneg _)
  set Λ : (B → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (pr M (simpleRoot i)) with hΛ
  have hκ1 : 1 ≤ kap χ m := by have := RSTART.kap_ge hM χ m; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  set κ := kap χ m with hκ
  set ρ : ℝ := 1 / (4 * (1 + K) * (1 + κ)) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 / 4 := by rw [hρ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have ρ2 : ρ * K ≤ 1 / 4 := by rw [hρ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have ρ3 : κ * ρ ≤ 1 / 4 := by rw [hρ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨ρ / (‖Λ‖ + 1), by positivity, fun ε ε0 hε => ?_⟩
  set δ₂ : ℝ := min (1 / 2) (ε / (32 * (Cc + 1))) with hδ₂
  have d0 : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hvi : pr M (simpleRoot i) (cv (ω i) : B → ℂ) = 1 := by rw [VEDGE.om_val hω i, if_pos rfl]
  have hzc : (cv (ω i) : B → ℂ) ∈ closure (tube M) := by
    refine mem_closure_of_tendsto (f := fun s : ℝ => VEDGE.xx ω (ω i : B → ℝ) s) (b := 𝓝[>] 0) ?_ ?_
    · have := (VEDGE.xx_cont (ω := ω) (ω i : B → ℝ)).tendsto 0
      rw [VEDGE.xx_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs j
      have h : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω i j
      rw [VEDGE.xx_val hω, Complex.ofReal_re, OBEDGE.prR_coe, h]
      have : (0 : ℝ) < s := hs
      split_ifs <;> linarith
  have hqi : q i (cv (ω i)) = 1 := by rw [H.dat.edge.2 i i, if_pos rfl]
  have hct := (H.dat.edge.1 i).2 _ hzc
  obtain ⟨ρ₂, r0, hr⟩ := Metric.continuousWithinAt_iff.1 hct δ₂ d0
  refine ⟨min (ε / (4 * (Cc + 1))) (ρ₂ / (4 * (Cc + 1))), lt_min (by positivity) (by positivity), fun y hS hy hl h1 => ?_⟩
  set δ := min (ε / (4 * (Cc + 1))) (ρ₂ / (4 * (Cc + 1))) with hδ
  set μ := pr M (simpleRoot i) y with hμ
  have m1 : ‖μ - 1‖ ≤ ρ := by
    have e : μ - 1 = Λ (y - cv (ω i)) := by rw [map_sub]; show _ = pr M (simpleRoot i) y - pr M (simpleRoot i) (cv (ω i)); rw [hvi]
    rw [e]
    refine (Λ.le_opNorm _).trans ?_
    have h2 := hy.trans hε
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith [norm_nonneg Λ, norm_nonneg (y - cv (ω i))]
  have m2 := (abs_le.1 ((Complex.abs_re_le_norm _).trans m1)).1
  have m3 := (Complex.abs_im_le_norm _).trans m1
  rw [Complex.sub_re, Complex.one_re] at m2
  rw [Complex.sub_im, Complex.one_im, sub_zero] at m3
  have mre : 3 / 4 ≤ μ.re := by linarith
  have mne : μ ≠ 0 := fun h => by rw [h] at mre; norm_num at mre
  have mn : 1 / 2 ≤ ‖μ‖ := by have := (le_abs_self _).trans (Complex.abs_re_le_norm μ); linarith
  set y' := μ⁻¹ • y with hy'
  have pk : ∀ k, pr M (simpleRoot k) y' = μ⁻¹ * pr M (simpleRoot k) y := fun k => by rw [hy', map_smul, smul_eq_mul]
  have ty : y ∈ tube M := fun j => by
    by_cases hj : j = i
    · rw [hj]; show 0 < μ.re; linarith
    · exact (hS j hj).1
  have ty' : y' ∈ tube M := fun j => by
    show 0 < (pr M (simpleRoot j) y').re
    rw [pk]
    by_cases hj : j = i
    · rw [hj, inv_mul_cancel₀ mne]; norm_num
    · obtain ⟨g1, g2⟩ := hS j hj
      set w := pr M (simpleRoot j) y
      have e : μ⁻¹ * w = ((‖μ‖ ^ 2)⁻¹ : ℝ) * ((starRingEnd ℂ) μ * w) := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq]; push_cast; ring
      rw [e, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      refine mul_pos (by positivity) ?_
      have g3 : |μ.im * w.im| ≤ ρ * (K * w.re) := by rw [abs_mul]; exact mul_le_mul m3 g2 (abs_nonneg _) ρ0.le
      have g4 := (abs_le.1 g3).1
      nlinarith
  have hexp : lam χ m ((κ : ℂ) * Complex.log μ) • y' = y := by
    have e1 : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((kap χ m : ℝ) : ℂ) := by unfold RSTART.kap; push_cast; rfl
    unfold VROT.lam
    rw [e1, ← hκ, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith)), Complex.exp_log mne, hy', smul_smul, mul_inv_cancel₀ mne, one_smul]
  have hD : |((κ : ℂ) * Complex.log μ).im / κ| < Real.pi := by
    rw [Complex.im_ofReal_mul, mul_div_cancel_left₀ _ (by linarith), Complex.log_im]
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by linarith : 0 < μ.re))
    linarith [Real.pi_pos]
  have h2 := hom_tube (fun x hx => (H.dat.edge.1 i).1 x hx) ty' (by rw [hexp]; exact ty) hD
  rw [hexp, h1] at h2
  set D := (κ : ℂ) * Complex.log μ with hDd
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have inv2 : ‖μ⁻¹‖ ≤ 2 := by rw [norm_inv]; exact (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
  have n1 : ‖y' - cv (ω i)‖ < ρ₂ := by
    refine (hle _ (2 * δ) fun k => ?_).trans_lt ?_
    · rw [map_sub, pk]
      by_cases hk : k = i
      · rw [hk, inv_mul_cancel₀ mne, hvi, sub_self, norm_zero]; positivity
      · rw [VEDGE.om_val hω k, if_neg hk, sub_zero, norm_mul]
        exact mul_le_mul inv2 (hl k hk).le (norm_nonneg _) (by norm_num)
    · have : δ * (4 * (Cc + 1)) ≤ ρ₂ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      nlinarith
  have n2 : ‖q i y' - 1‖ < δ₂ := by
    have := hr (subset_closure ty') (by rw [dist_eq_norm]; exact n1)
    rwa [dist_eq_norm, hqi] at this
  have l1 : ‖Complex.log μ‖ ≤ 3 / 2 * ρ := by
    have := Complex.norm_log_one_add_half_le_self (z := μ - 1) (m1.trans (by linarith))
    rw [add_sub_cancel] at this; exact this.trans (by linarith)
  have l2 : ‖D‖ ≤ 1 / 2 := by
    rw [hDd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (Complex.log μ)]
  have l3 := Complex.norm_exp_sub_one_sub_id_le (x := D) (l2.trans (by norm_num))
  have l4 : ‖Complex.exp D - 1‖ ≤ 2 * δ₂ := by
    have e : Complex.exp D - 1 = Complex.exp D * (1 - q i y') := by rw [mul_sub, mul_one, ← h2]
    have e2 : ‖Complex.exp D‖ ≤ 2 := by
      have a1 : ‖Complex.exp D‖ ≤ ‖Complex.exp D - 1 - D‖ + ‖1 + D‖ := by
        have := norm_add_le (Complex.exp D - 1 - D) (1 + D); rwa [show Complex.exp D - 1 - D + (1 + D) = Complex.exp D by ring] at this
      have a2 : ‖1 + D‖ ≤ 1 + ‖D‖ := (norm_add_le _ _).trans (by simp)
      nlinarith [norm_nonneg D]
    rw [e, norm_mul]
    refine mul_le_mul e2 ?_ (norm_nonneg _) (by norm_num)
    rw [norm_sub_rev]; exact n2.le
  have l5 : ‖D‖ ≤ 4 * δ₂ := by
    have a1 : ‖D‖ ≤ ‖Complex.exp D - 1‖ + ‖Complex.exp D - 1 - D‖ := by
      have := norm_sub_le (Complex.exp D - 1) (Complex.exp D - 1 - D); rwa [sub_sub_cancel] at this
    nlinarith [norm_nonneg D]
  have l6 : ‖Complex.log μ‖ ≤ 4 * δ₂ := by
    refine le_trans ?_ l5
    rw [hDd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg (Complex.log μ)]
  have l7 : ‖μ - 1‖ ≤ 8 * δ₂ := by
    have a0 := Complex.norm_exp_sub_one_sub_id_le (x := Complex.log μ) (l1.trans (by linarith))
    rw [Complex.exp_log mne] at a0
    have a1 : ‖μ - 1‖ ≤ ‖Complex.log μ‖ + ‖μ - 1 - Complex.log μ‖ := by
      have := norm_add_le (Complex.log μ) (μ - 1 - Complex.log μ); rwa [add_sub_cancel] at this
    have a2 : ‖Complex.log μ‖ ≤ 1 := l1.trans (by linarith)
    nlinarith [norm_nonneg (Complex.log μ)]
  refine (hle _ (8 * δ₂ + δ) fun k => ?_).trans_lt ?_
  · rw [map_sub]
    by_cases hk : k = i
    · rw [hk, hvi]; exact l7.trans (by linarith)
    · rw [VEDGE.om_val hω k, if_neg hk, sub_zero]; exact (hl k hk).le.trans (by linarith)
  · have a1 : δ * (4 * (Cc + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    have a2 : δ₂ * (32 * (Cc + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith

end V

end SEEDU

end Part_SDC

section Part_SDD

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

attribute [local instance] FUSSLINK.setFin

section G

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem o_c {x : B → ℝ} (h : x ∈ oCh M) : x ∈ cCh M := fun j => (h j).le

theorem re2c_smul (t : ℝ) (x : B → ℝ) : re2c (t • x) = (t : ℂ) • re2c x := by funext j; simp [OBEDGE.re2c]

theorem re2c_cont : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold OBEDGE.re2c; fun_prop

theorem lam_realE (t : ℝ) : lam χ m (t : ℂ) = ((Real.exp (t / kap χ m) : ℝ) : ℂ) := RSTART.lam_real t

/-- real root forms: a real vector -/
theorem real_of_pr (hM : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {v : B → ℂ} (h : ∀ j, (pr M (simpleRoot j) v).im = 0) : v = re2c fun j => (v j).re := by
  funext j
  refine Complex.ext rfl ?_
  show (v j).im = (((v j).re : ℝ) : ℂ).im
  rw [Complex.ofReal_im]
  conv_lhs => rw [norm_exp hM χ hω v]
  rw [Finset.sum_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  show (pr M (simpleRoot k) v * ((ω k j : ℝ) : ℂ)).im = 0
  rw [Complex.im_mul_ofReal, h, zero_mul]

/-- scaling by a positive number: the values get one positive factor -/
theorem hom_pos {q : (B → ℂ) → ℂ} (hq : ∀ z ∈ tube M, IsSolm cs χ m q z) {t : ℝ} (ht : 0 < t) {y : B → ℂ} (h : y ∈ tube M) : q ((t : ℂ) • y) = ((Real.exp (kap χ m * Real.log t) : ℝ) : ℂ) * q y := by
  have h1 : lam χ m ((kap χ m * Real.log t : ℝ) : ℂ) = (t : ℂ) := by
    rw [lam_realE, mul_div_cancel_left₀ _ (kap_pos χ m).ne', Real.exp_log ht]
  have := hom_tube (D := ((kap χ m * Real.log t : ℝ) : ℂ)) hq h (by rw [h1]; exact tube_smul h ht) (by rw [Complex.ofReal_im, zero_div, abs_zero]; exact Real.pi_pos)
  rw [h1, ← Complex.ofReal_exp] at this; exact this

end G

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

/-- **THE LOCAL FORMS ARE REAL ON THE CHAMBER NEAR `ω_i`** -/
theorem real_loc (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) (a : Fin r) : ∀ᶠ y in 𝓝 (cv (ω i) : B → ℂ), ∀ y₁ : B → ℝ, y₁ ∈ oCh M → y = re2c y₁ → ∃ y₂ ∈ oCh (F13.restrictMatrix M (P a)), p₀ a y = re2c y₂ := by
  classical
  have hM := H.dat.irr
  have hω := H.dat.wt
  have hMa := H.dat.comps.irr a
  have L := H.dat.loc a
  obtain ⟨ε, ε0, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((H.fr 1).and L.an.eventually_analyticAt)
  filter_upwards [Metric.ball_mem_nhds _ ε0] with y hy y₁ hy₁ e
  subst e
  let o : B → ℝ := fun j => ω i j
  have ho : re2c o = cv (ω i) := rfl
  let g : ℝ → B → ℝ := fun τ => o + τ • (y₁ - o)
  have gc : Continuous g := by fun_prop
  have gv : ∀ τ j, prR M (simpleRoot j) (g τ) = (1 - τ) * (if j = i then 1 else 0) + τ * prR M (simpleRoot j) y₁ := fun τ j => by
    have h1 : prR M (simpleRoot j) o = if j = i then 1 else 0 := (OBEDGE.prR_coe _ _).trans (hω i j)
    show prR M (simpleRoot j) (o + τ • (y₁ - o)) = _
    rw [map_add, map_smul, map_sub, h1, smul_eq_mul]; ring
  have go : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, g τ ∈ oCh M := fun τ hτ j => by
    rw [gv]
    have h1 := mul_pos hτ.1 (hy₁ j)
    have h2 : 0 ≤ (1 - τ) * (if j = i then (1 : ℝ) else 0) := mul_nonneg (by linarith [hτ.2]) (by split_ifs <;> norm_num)
    linarith
  have gb : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, re2c (g τ) ∈ Metric.ball (cv (ω i) : B → ℂ) ε := fun τ hτ => by
    have e1 : re2c (g τ) - cv (ω i) = (τ : ℂ) • (re2c y₁ - cv (ω i)) := by
      rw [← ho]; funext j; simp [OBEDGE.re2c, g]
    rw [mem_ball_iff_norm] at hy ⊢
    rw [e1, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.1.le]
    nlinarith [norm_nonneg (re2c y₁ - cv (ω i)), hτ.2]
  have gS : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, re2c (g τ) ∈ Sec M i 1 := fun τ hτ j _ => by
    rw [pr_re2c, Complex.ofReal_re, Complex.ofReal_im, abs_zero, one_mul]; exact ⟨go τ hτ j, (go τ hτ j).le⟩
  let A : ℝ → P a → ℂ := fun τ => p₀ a (re2c (g τ))
  have Af : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, A τ ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, (c' a l : ℂ) * q' a l (A τ) = ((c l.1 * PP q (g τ) l.1 : ℝ) : ℂ) := fun τ hτ => by
    obtain ⟨-, h2⟩ := (hb _ (gb τ hτ)).1 (gS τ hτ)
    refine ⟨(h2 a).1, fun l => ?_⟩
    rw [← (h2 a).2 l, ORTHM.edge_real cs H.dat.hm hM hω H.dat.edge (o_c (go τ hτ)) l.1]; push_cast; rfl
  have Rp : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ j, 0 < PP q (g τ) j := fun τ hτ => (ORTHM.PP_open cs H.dat.hm hM hω H.dat.edge (o_c (go τ hτ))).1 (go τ hτ)
  obtain ⟨ψ, p1, p2, p3, p4⟩ := ORTHM.PP_symm (pcs cs (P a)) (χ := pchi χ (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a)
  let rr : ℝ → P a → ℝ := fun τ l => (c' a l)⁻¹ * (c l.1 * PP q (g τ) l.1)
  have rp : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ l, 0 < rr τ l := fun τ hτ l => mul_pos (inv_pos.2 (H.pos' a l)) (mul_pos (H.pos _) (Rp τ hτ _))
  let Bb : ℝ → P a → ℂ := fun τ => re2c (ψ (rr τ))
  have Bv : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ l : P a, (c' a l : ℂ) * q' a l (Bb τ) = ((c l.1 * PP q (g τ) l.1 : ℝ) : ℂ) := fun τ hτ l => by
    obtain ⟨h1, h2⟩ := p1 (rr τ) fun l => (rp τ hτ l).le
    show (c' a l : ℂ) * q' a l (re2c (ψ (rr τ))) = _
    rw [ORTHM.edge_real (pcs cs (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a) h1 l, h2]
    have := (H.pos' a l).ne'
    rw [← Complex.ofReal_mul]; congr 1; simp only [rr]; field_simp
  have real_eq : ∀ τ ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ cCh (F13.restrictMatrix M (P a)), A τ = re2c u → A τ = Bb τ := fun τ hτ u hu e => by
    have h1 : PP (q' a) u = rr τ := by
      funext l
      have h2 := (Af τ hτ).2 l
      rw [e, ORTHM.edge_real (pcs cs (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a) hu l, ← Complex.ofReal_mul] at h2
      have h3 := Complex.ofReal_injective h2
      simp only [rr]; rw [← h3, inv_mul_cancel_left₀ (H.pos' a l).ne']
    rw [e]; show re2c u = re2c (ψ (rr τ)); rw [← h1, p2 u hu]
  let v : B → ℂ := re2c (y₁ - o)
  let ζ : P a → ℂ := ((t₀ a : ℂ) • CXV.prL cs (P a)) v
  have ζv : ∀ l : P a, pr (F13.restrictMatrix M (P a)) (simpleRoot l) ζ = ((t₀ a * prR M (simpleRoot l.1) y₁ : ℝ) : ℂ) := fun l => by
    have h1 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (CXV.prL cs (P a) v) = pr M (simpleRoot l.1) v := CXV.prL_spec cs (P a) l v
    have hli : l.1 ≠ i := fun h => ((H.dat.comps.cover l.1).2 ⟨a, l.2⟩) (by simp [h])
    show pr _ _ ((t₀ a : ℂ) • CXV.prL cs (P a) v) = _
    have h2 : prR M (simpleRoot l.1) o = 0 := (OBEDGE.prR_coe _ _).trans ((hω i l.1).trans (if_neg hli))
    rw [map_smul, h1, smul_eq_mul, pr_re2c, map_sub, h2, sub_zero, ← Complex.ofReal_mul]
  have ζt : ζ ∈ tube (F13.restrictMatrix M (P a)) := fun l => by
    show 0 < (pr (F13.restrictMatrix M (P a)) (simpleRoot l) ζ).re
    rw [ζv, Complex.ofReal_re]; exact mul_pos L.pos (hy₁ _)
  have ζr := real_of_pr hMa (pchi χ (P a)) (H.dat.wt' a) (v := ζ) fun l => by rw [ζv, Complex.ofReal_im]
  have ζo : (fun j => (ζ j).re) ∈ oCh (F13.restrictMatrix M (P a)) := OBEDGE.re2c_tube.1 (by rw [← ζr]; exact ζt)
  have lim1 : Tendsto (fun τ : ℝ => ((τ⁻¹ : ℝ) : ℂ) • A τ) (𝓝[>] 0) (𝓝 ζ) := by
    have h1 : HasDerivAt (fun τ : ℝ => (cv (ω i) : B → ℂ) + (τ : ℂ) • v) ((1 : ℂ) • v) 0 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const v).const_add _
    have h2 : HasFDerivAt (p₀ a) (((t₀ a : ℂ) • CXV.prL cs (P a)).restrictScalars ℝ) ((cv (ω i) : B → ℂ) + (((0 : ℝ) : ℂ)) • v) := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]; exact L.der.restrictScalars ℝ
    have h3 := (h2.comp_hasDerivAt (0 : ℝ) h1).tendsto_slope_zero
    have h4 : ((((t₀ a : ℂ) • CXV.prL cs (P a)).restrictScalars ℝ) ((1 : ℂ) • v)) = ζ := by rw [one_smul]; rfl
    rw [h4] at h3
    refine (h3.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).congr fun τ => ?_
    have h5 : (cv (ω i) : B → ℂ) + (((0 + τ : ℝ)) : ℂ) • v = re2c (g τ) := by rw [zero_add, ← ho]; funext j; simp [OBEDGE.re2c, g, v]
    show τ⁻¹ • (p₀ a (_ + (((0 + τ : ℝ)) : ℂ) • v) - p₀ a (_ + (((0 : ℝ)) : ℂ) • v)) = _
    rw [h5, Complex.ofReal_zero, zero_smul, add_zero, L.zero, sub_zero]
    funext l; simp [A]
  obtain ⟨N, hN, hi⟩ := inj_loc (cs := pcs cs (P a)) (χ := pchi χ (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a) (H.pos' a) ζt
  let F : (P a → ℂ) → P a → ℝ := fun w l => (q' a l w).re
  have Fz : F ζ = PP (q' a) (fun j => (ζ j).re) := by funext l; show (q' a l ζ).re = (q' a l (re2c _)).re; rw [← ζr]
  have Fpos : ∀ l, 0 < F ζ l := by rw [Fz]; exact (ORTHM.PP_open (pcs cs (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a) (o_c ζo)).1 ζo
  have Fc : ContinuousAt F ζ := continuousAt_pi.2 fun l => Complex.continuous_re.continuousAt.comp (((H.dat.edge' a).1 l).1 ζ ζt).1.continuousAt
  have lim2 : Tendsto (fun τ : ℝ => re2c (ψ (F (((τ⁻¹ : ℝ) : ℂ) • A τ)))) (𝓝[>] 0) (𝓝 ζ) := by
    have h1 : ContinuousAt ψ (F ζ) := (p4 _ Fpos).continuousAt
    have h2 := (re2c_cont.continuousAt.comp (f := ψ) h1).tendsto.comp (Fc.tendsto.comp lim1)
    have h3 : (re2c ∘ ψ) (F ζ) = ζ := by show re2c (ψ (F ζ)) = ζ; rw [Fz, p2 _ (o_c ζo)]; exact ζr.symm
    rw [h3] at h2; exact h2
  obtain ⟨τ₀, ⟨⟨k1, k2⟩, k3⟩, k4⟩ := (((lim1.eventually hN).and (lim2.eventually hN)).and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).and self_mem_nhdsWithin |>.exists
  have inv0 : 0 < τ₀⁻¹ := inv_pos.2 k4
  have vals : ∀ l, ∃ s : ℝ, 0 < s ∧ q' a l (((τ₀⁻¹ : ℝ) : ℂ) • A τ₀) = (s : ℂ) := fun l => by
    obtain ⟨h1, h2⟩ := Af τ₀ k3
    have h3 := hom_pos (fun z hz => ((H.dat.edge' a).1 l).1 z hz) inv0 h1
    have h4 : q' a l (A τ₀) = ((rr τ₀ l : ℝ) : ℂ) := by
      have h5 : (c' a l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (H.pos' a l).ne'
      apply mul_left_cancel₀ h5
      rw [h2 l, ← Complex.ofReal_mul]; congr 1; simp only [rr]; have := (H.pos' a l).ne'; field_simp
    exact ⟨_, mul_pos (Real.exp_pos _) (rp τ₀ k3 l), by rw [h3, h4, ← Complex.ofReal_mul]⟩
  have hF0 : ∀ l, 0 ≤ F (((τ₀⁻¹ : ℝ) : ℂ) • A τ₀) l := fun l => by
    obtain ⟨s, s0, hs⟩ := vals l
    show 0 ≤ (q' a l _).re
    rw [hs, Complex.ofReal_re]; exact s0.le
  obtain ⟨u1, u2⟩ := p1 _ hF0
  have eqq : ((τ₀⁻¹ : ℝ) : ℂ) • A τ₀ = re2c (ψ (F (((τ₀⁻¹ : ℝ) : ℂ) • A τ₀))) := hi k1 k2 (by
    funext l
    show (c' a l : ℂ) * q' a l _ = (c' a l : ℂ) * q' a l _
    rw [ORTHM.edge_real (pcs cs (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a) u1 l, u2]
    obtain ⟨s, s0, hs⟩ := vals l
    show _ = (c' a l : ℂ) * (((q' a l _).re : ℝ) : ℂ)
    rw [hs, Complex.ofReal_re])
  have start : A τ₀ = Bb τ₀ := by
    refine real_eq τ₀ k3 (τ₀ • ψ (F (((τ₀⁻¹ : ℝ) : ℂ) • A τ₀))) (fun j => ?_) ?_
    · show 0 ≤ prR _ _ (τ₀ • _)
      rw [map_smul]; exact mul_nonneg (le_of_lt k4) (u1 j)
    · rw [re2c_smul, ← eqq, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt k4), Complex.ofReal_one, one_smul]
  have cA : ContinuousOn A (Set.Ioc 0 1) := fun τ hτ => (ContinuousAt.comp (g := p₀ a) (f := fun τ => re2c (g τ)) (hb _ (gb τ hτ)).2.continuousAt (re2c_cont.comp gc).continuousAt).continuousWithinAt
  have cR : ContinuousOn rr (Set.Ioc 0 1) := continuousOn_pi.2 fun l => continuousOn_const.mul (continuousOn_const.mul (((continuousOn_pi.1 (ORTHM.PP_cont cs H.dat.hm hM hω H.dat.edge)) l.1).comp gc.continuousOn fun τ hτ => o_c (go τ hτ)))
  have cB : ContinuousOn Bb (Set.Ioc 0 1) := re2c_cont.comp_continuousOn (fun τ hτ => ContinuousAt.comp_continuousWithinAt (g := ψ) (f := rr) (p4 _ (rp τ hτ)).continuousAt (cR τ hτ))
  have fin := uc (cs := pcs cs (P a)) (χ := pchi χ (P a)) H.dat.hm hMa (H.dat.wt' a) (H.dat.edge' a) (H.pos' a) isPreconnected_Ioc cA cB (fun τ hτ => (Af τ hτ).1)
    (fun τ hτ => by funext l; exact ((Af τ hτ).2 l).trans (Bv τ hτ l).symm) k3 start (Set.right_mem_Ioc.2 zero_lt_one)
  have g1 : g 1 = y₁ := by simp only [g]; rw [one_smul]; abel
  refine ⟨ψ (rr 1), p3 _ (rp 1 (Set.right_mem_Ioc.2 zero_lt_one)), ?_⟩
  have : A 1 = p₀ a (re2c y₁) := by show p₀ a (re2c (g 1)) = _; rw [g1]
  rw [← this]; exact fin

end V

end SEEDU

end Part_SDD

section Part_SDE

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

/-- the logarithm of the factor between `x(V, s σ)` and the point near `ω_i` -/
noncomputable def Ds {B W : Type} [Group W] {M : CoxeterMatrix B} (_cs : CoxeterSystem M W) (ci : ℝ) (m : ℕ) (b : Bool) (s : ℝ) : ℂ := ((Real.log ci : ℝ) : ℂ) + ((-s : ℝ) : ℂ) * ctr m b

theorem sgc_strip (m : ℕ) (b : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (s : ℂ) * sgc m b ∈ Strip m := by
  have p0 := Real.pi_pos
  have h1 : |(sgc m b).im| ≤ Real.pi * m / 2 := by
    unfold RSTART.sgc ODDPLAN.centre
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one, abs_mul, abs_of_pos p0]
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      rw [show (m : ℝ) - (m : ℝ) / 2 = (m : ℝ) / 2 by ring, abs_of_nonneg (by positivity)]; linarith
    · simp only [ite_true]
      rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]; linarith
  show |((s : ℂ) * sgc m b).im| < (m + 1) * Real.pi / 2
  rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs.1]
  nlinarith [mul_le_mul hs.2 h1 (abs_nonneg _) zero_le_one]

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

theorem Ds_cont (cs : CoxeterSystem M W) (ci : ℝ) (m : ℕ) (b : Bool) : Continuous (Ds cs ci m b) := by unfold Ds; fun_prop

theorem Ds_im (cs : CoxeterSystem M W) {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} (hM : IsIrreducible M') (χ' : Bicolouring cs') (m : ℕ) (ci : ℝ) (b : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : |(Ds cs ci m b s).im / kap χ' m| < Real.pi / 2 :=
  im_lt hM χ' m _ b (-s) (by rw [abs_neg, abs_of_nonneg hs.1]; exact hs.2)

theorem val_i {V : B → ℝ} (h : V i = 1) {ci : ℝ} (hc : 0 < ci) (s : ℝ) : Complex.exp (Ds cs ci m (χ.colour i) s) * FamS χ (V, (s : ℂ) * sgc m (χ.colour i)) i = (ci : ℂ) := by
  have e : Complex.exp ((Real.log ci : ℝ) : ℂ) = (ci : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hc]
  unfold Ds ODDPLAN.FamS RSTART.ctr RSTART.sgc
  cases hb : χ.colour i
  · simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]; rw [e, h, Complex.ofReal_one, mul_one]
  · simp only [ite_true]
    rw [h, Complex.ofReal_one, mul_one, Complex.exp_add, e, mul_assoc, ← Complex.exp_add]
    rw [show ((-s : ℝ) : ℂ) * ODDPLAN.centre m 0 + (s : ℂ) * ODDPLAN.centre m 0 = 0 by push_cast; ring, Complex.exp_zero, mul_one]

/-- the point near `ω_i` that belongs to `x(V, sσ)` -/
noncomputable def Yp (χ : Bicolouring cs) (m : ℕ) (i : B) (c : B → ℝ) (x : (B → ℝ) × ℂ → Reg cs) (V : B → ℝ) (s : ℝ) : B → ℂ := lam χ m (Ds cs (c i) m (χ.colour i) s) • vc cs (x (V, (s : ℂ) * sgc m (χ.colour i))).1

/-- the point `x_a(V_a, sσ)`, turned in the same way -/
noncomputable def Wp (χ : Bicolouring cs) (m : ℕ) (i : B) (c : B → ℝ) (P : Fin r → Set B) (xa : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (V : B → ℝ) (s : ℝ) (a : Fin r) : P a → ℂ :=
  lam (pchi χ (P a)) m (Ds cs (c i) m (χ.colour i) s) • vc (pcs cs (P a)) (xa a (fun l => V l.1, (s : ℂ) * sgc m (χ.colour i))).1

/-- the turn back from `Yp` to `x(V, sσ)`, without its positive factor -/
noncomputable def Et (χ : Bicolouring cs) (m : ℕ) (i : B) (c : B → ℝ) (s : ℝ) : ℂ := Complex.exp (((-(Ds cs (c i) m (χ.colour i) s).im / kap χ m : ℝ) : ℂ) * Complex.I)

/-- **THE CONTINUITY ARGUMENT**: along `0 ≤ s ≤ 1` the point `η(s) = λ(D(s)) x(V, sσ)` stays near `ω_i`, and `p₀_a(η(s)) = λ_a(D(s)) x_a(V_a, sσ)` -/
theorem hom4 (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) {x : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {xa : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} (hxa : ∀ a, ContinuousOn (xa a) (Orth (P a) ×ˢ Strip m))
    {ε K μ δ : ℝ} (ε0 : 0 < ε) (hK : 0 ≤ K) (m0 : 0 < μ) (hμ : μ * (1 + K) * (K + 2) ≤ 1)
    (hqu : ∀ y : B → ℂ, y ∈ Sec M i (K + 1) → ‖y - cv (ω i)‖ ≤ ε → (∀ l, l ≠ i → ‖pr M (simpleRoot l) y‖ < δ) → q i y = 1 → ‖y - cv (ω i)‖ < ε)
    (hb : ∀ y ∈ Metric.ball (cv (ω i) : B → ℂ) (2 * ε), (y ∈ Sec M i (K + 2) → y ∈ tube M ∧ ∀ a, p₀ a y ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, (c l.1 : ℂ) * q l.1 y = (c' a l : ℂ) * q' a l (p₀ a y)) ∧ (∀ a, AnalyticAt ℂ (p₀ a) y) ∧
      (∀ a (l : P a), ‖(t₀ a : ℂ) * pr M (simpleRoot l.1) y - pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a y)‖ ≤ μ * ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a y)‖) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (Et χ m i c s * pr M (simpleRoot i) y).re)
    {V : B → ℝ} (hV : V ∈ Orth B) (hVi : V i = 1)
    (g1 : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, vc (pcs cs (P a)) (xa a (fun l => V l.1, (s : ℂ) * sgc m (χ.colour i))).1 ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l, (c' a l : ℂ) * q' a l (vc (pcs cs (P a)) (xa a (fun l => V l.1, (s : ℂ) * sgc m (χ.colour i))).1) = FamS (pchi χ (P a)) (fun l => V l.1, (s : ℂ) * sgc m (χ.colour i)) l)
    (g2 : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, Wp χ m i c P xa V s a ∈ SecA (F13.restrictMatrix M (P a)) K)
    (g3 : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, Et χ m i c s • Wp χ m i c P xa V s a ∈ SecA (F13.restrictMatrix M (P a)) K)
    (g4 : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ l, (1 + μ) * ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (Wp χ m i c P xa V s a)‖ < t₀ a * δ)
    (s1 : ‖Yp χ m i c x V 0 - cv (ω i)‖ < ε) (s2 : ∀ a, p₀ a (Yp χ m i c x V 0) = Wp χ m i c P xa V 0 a)
    (s3 : ∀ᶠ e in 𝓝 (V, ((0 : ℝ) : ℂ) * sgc m (χ.colour i)), cq c q (vc cs (x e).1) = FamS χ e) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Yp χ m i c x V s - cv (ω i)‖ < ε ∧ (∀ a, p₀ a (Yp χ m i c x V s) = Wp χ m i c P xa V s a) ∧
      ∀ᶠ e in 𝓝 (V, (s : ℂ) * sgc m (χ.colour i)), cq c q (vc cs (x e).1) = FamS χ e := by
  classical
  have hM := H.dat.irr
  have hω := H.dat.wt
  set b := χ.colour i with hbd
  set σ := sgc m b with hσ
  set D : ℝ → ℂ := Ds cs (c i) m b with hD
  have oS : IsOpen (Orth B ×ˢ Strip m) := RSTART.orth_open.prod (RSTART.strip_open m)
  let I : Type := {s : ℝ // s ∈ Set.Icc (0 : ℝ) 1}
  let X : I → B → ℂ := fun s => vc cs (x (V, ((s : ℝ) : ℂ) * σ)).1
  let Y : I → B → ℂ := fun s => Yp χ m i c x V s
  let ca : ∀ a, I → P a → ℂ := fun a s => vc (pcs cs (P a)) (xa a (fun l => V l.1, ((s : ℝ) : ℂ) * σ)).1
  let w : ∀ a, I → P a → ℂ := fun a s => Wp χ m i c P xa V s a
  let par : I → (B → ℝ) × ℂ := fun s => (V, ((s : ℝ) : ℂ) * σ)
  have ic : Continuous fun s : I => (s : ℝ) := continuous_subtype_val (p := fun s : ℝ => s ∈ Set.Icc (0 : ℝ) 1)
  have ic2 : Continuous fun s : I => ((s : ℝ) : ℂ) * σ := (Complex.continuous_ofReal.comp ic).mul continuous_const
  have parc : Continuous par := continuous_const.prodMk ic2
  have parm : ∀ s : I, par s ∈ Orth B ×ˢ Strip m := fun s => ⟨hV, sgc_strip m b s.2⟩
  have Xc : Continuous X := by
    have h1 : Continuous fun s : I => x (par s) := continuous_iff_continuousAt.2 fun s => ContinuousAt.comp (g := x) (f := par) (hx.at oS (parm s)) parc.continuousAt
    exact ((vcH cs).continuous.comp continuous_subtype_val).comp h1
  have cac : ∀ a, Continuous (ca a) := fun a => by
    have h1 : Continuous fun s : I => xa a (fun l => V l.1, ((s : ℝ) : ℂ) * σ) := (hxa a).comp_continuous (continuous_const.prodMk ic2) fun s => ⟨fun l => hV l.1, sgc_strip m b s.2⟩
    exact ((vcH (pcs cs (P a))).continuous.comp continuous_subtype_val).comp h1
  have Dc : Continuous fun s : I => D s := (Ds_cont cs (c i) m b).comp (continuous_subtype_val (p := fun s : ℝ => s ∈ Set.Icc (0 : ℝ) 1))
  have Yc : Continuous Y := (show Continuous fun s : I => lam χ m (D s) by unfold VROT.lam; exact Complex.continuous_exp.comp (Dc.div_const _)).smul Xc
  have wc : ∀ a, Continuous (w a) := fun a => (show Continuous fun s : I => lam (pchi χ (P a)) m (D s) by unfold VROT.lam; exact Complex.continuous_exp.comp (Dc.div_const _)).smul (cac a)
  have wt : ∀ a s, w a s ∈ tube (F13.restrictMatrix M (P a)) := fun a s l => (g2 a s s.2 l).1
  let T : Set I := {s | ‖Y s - cv (ω i)‖ < ε ∧ (∀ a, p₀ a (Y s) = w a s) ∧ ∀ᶠ e in 𝓝 (par s), cq c q (vc cs (x e).1) = FamS χ e}
  have cover : ∀ l, l ≠ i → ∃ a, l ∈ P a := fun l hl => (H.dat.comps.cover l).1 (by simpa using hl)
  have step : ∀ s₀ ∈ closure T, T ∈ 𝓝 s₀ := fun s₀ h0 => by
    have hne : (𝓝[T] s₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
    have a1 : ‖Y s₀ - cv (ω i)‖ ≤ ε := by
      have : closure T ⊆ {s | ‖Y s - cv (ω i)‖ ≤ ε} := closure_minimal (fun s hs => hs.1.le) (isClosed_le (Yc.sub continuous_const).norm continuous_const)
      exact this h0
    have a1b : Y s₀ ∈ Metric.ball (cv (ω i) : B → ℂ) (2 * ε) := by rw [mem_ball_iff_norm]; linarith
    obtain ⟨b1, b2, b3, b4⟩ := hb _ a1b
    have a2 : ∀ a, p₀ a (Y s₀) = w a s₀ := fun a => by
      have h1 : ContinuousAt (fun s => p₀ a (Y s)) s₀ := ContinuousAt.comp (g := p₀ a) (f := Y) (b2 a).continuousAt Yc.continuousAt
      refine tendsto_nhds_unique (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := T))) ((((wc a).tendsto s₀).mono_left (nhdsWithin_le_nhds (s := T))).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs using (hs.2.1 a).symm
    have a3 : Y s₀ ∈ Sec M i (K + 1) := fun l hl => by
      obtain ⟨a, ha⟩ := cover l hl
      have h1 := b3 a ⟨l, ha⟩
      rw [a2 a] at h1
      exact st_num (H.dat.loc a).pos hK m0 hμ h1 (g2 a s₀ s₀.2 ⟨l, ha⟩).1 (g2 a s₀ s₀.2 ⟨l, ha⟩).2
    have a3' : Y s₀ ∈ SecO M i (K + 2) := fun l hl => ⟨(a3 l hl).1, by have := (a3 l hl).1; have := (a3 l hl).2; nlinarith⟩
    obtain ⟨a4, -⟩ := b1 (VEDGE.secO_sec a3')
    have XY : ∀ s, X s = lam χ m (-(D s)) • Y s := fun s => (VROT.lam_c' _ _).symm
    have a5 : X s₀ ∈ tube M := fun l => by
      show 0 < (pr M (simpleRoot l) (X s₀)).re
      rw [XY, map_smul, smul_eq_mul, RSTART.lam_polar, mul_assoc, Complex.re_ofReal_mul]
      refine mul_pos (Real.exp_pos _) ?_
      rw [Complex.neg_im]
      change 0 < (Et χ m i c s₀ * _).re
      by_cases hl : l = i
      · rw [hl]; exact b4 s₀ s₀.2
      · obtain ⟨a, ha⟩ := cover l hl
        have h1 := b3 a ⟨l, ha⟩
        rw [a2 a] at h1
        have h2 := g3 a s₀ s₀.2 ⟨l, ha⟩
        rw [map_smul, smul_eq_mul] at h2
        have e1 : ‖Et χ m i c s₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        refine (st_num (A := Et χ m i c s₀ * pr M (simpleRoot l) (Y s₀)) (H.dat.loc a).pos hK m0 hμ ?_ h2.1 h2.2).1
        rw [mul_left_comm, ← mul_sub, norm_mul, norm_mul, e1, one_mul, one_mul]; exact h1
    obtain ⟨N, hN, hNS, hNt, hNv⟩ := vl H.dat.hm hM hω H.dat.edge H.pos oS hx (parm s₀) a5
    have a6 : ∀ e ∈ N, cq c q (vc cs (x e).1) = FamS χ e := by
      have h1 : ∃ᶠ s in 𝓝 s₀, s ∈ T := mem_closure_iff_frequently.1 h0
      obtain ⟨s₁, h2, h3⟩ := (h1.and_eventually (parc.continuousAt.eventually hN)).exists
      exact hNv ((B → ℝ) × ℂ) id (par s₁) continuousAt_id h3 (RSTART.famS_sp' _) h2.2.2
    have hDi : ∀ s : I, |(D s).im / kap χ m| < Real.pi := fun s => (Ds_im cs hM χ m (c i) b s.2).trans (by linarith [Real.pi_pos])
    have hDia : ∀ a, ∀ s : I, |(D s).im / kap (pchi χ (P a)) m| < Real.pi := fun a s => (Ds_im cs (H.dat.comps.irr a) (pchi χ (P a)) m (c i) b s.2).trans (by linarith [Real.pi_pos])
    have vY : ∀ s, X s ∈ tube M → Y s ∈ tube M → par s ∈ N → ∀ l, (c l : ℂ) * q l (Y s) = Complex.exp (D s) * FamS χ (par s) l := fun s h1 h2 h3 l => by
      rw [show q l (Y s) = _ from hom_tube (fun y hy => (H.dat.edge.1 l).1 y hy) h1 h2 (hDi s), mul_left_comm]
      congr 1; exact congrFun (a6 _ h3) l
    have vw : ∀ a s l, (c' a l : ℂ) * q' a l (w a s) = Complex.exp (D s) * FamS χ (par s) l.1 := fun a s l => by
      rw [show q' a l (w a s) = _ from hom_tube (fun y hy => ((H.dat.edge' a).1 l).1 y hy) (g1 a s s.2).1 (wt a s) (hDia a s), mul_left_comm]
      congr 1; exact (g1 a s s.2).2 l
    have a7 : ‖Y s₀ - cv (ω i)‖ < ε := by
      refine hqu _ a3 a1 (fun l hl => ?_) ?_
      · obtain ⟨a, ha⟩ := cover l hl
        have h1 := b3 a ⟨l, ha⟩
        rw [a2 a] at h1
        have h2 := g4 a s₀ s₀.2 ⟨l, ha⟩
        have t0 := (H.dat.loc a).pos
        have h3 : t₀ a * ‖pr M (simpleRoot l) (Y s₀)‖ ≤ (1 + μ) * ‖pr (F13.restrictMatrix M (P a)) (simpleRoot ⟨l, ha⟩) (w a s₀)‖ := by
          have h4 := norm_add_le ((t₀ a : ℂ) * pr M (simpleRoot l) (Y s₀) - pr (F13.restrictMatrix M (P a)) (simpleRoot ⟨l, ha⟩) (w a s₀)) (pr (F13.restrictMatrix M (P a)) (simpleRoot ⟨l, ha⟩) (w a s₀))
          rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg t0.le] at h4
          refine h4.trans ?_
          rw [add_comm (1 : ℝ), add_mul, one_mul]; exact add_le_add h1 le_rfl
        exact lt_of_mul_lt_mul_left (h3.trans_lt h2) t0.le
      · have h1 := vY s₀ a5 a4 (mem_of_mem_nhds hN) i
        have h2 : Complex.exp (D s₀) * FamS χ (par s₀) i = (c i : ℂ) := val_i hVi (H.pos i) _
        rw [h2] at h1
        have h3 : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (H.pos i).ne'
        exact mul_left_cancel₀ h3 (h1.trans (mul_one _).symm)
    have o1 : ∀ᶠ s in 𝓝 s₀, ‖Y s - cv (ω i)‖ < ε := (Yc.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds a7)
    have o2 : ∀ᶠ s in 𝓝 s₀, Y s ∈ SecO M i (K + 2) := Yc.continuousAt.eventually ((VEDGE.secO_open _).mem_nhds a3')
    have o3 : ∀ᶠ s in 𝓝 s₀, X s ∈ tube M := Xc.continuousAt.eventually (tube_open.mem_nhds a5)
    have o4 : ∀ᶠ s in 𝓝 s₀, N ∈ 𝓝 (par s) := parc.continuousAt.eventually (eventually_mem_nhds_iff.2 hN)
    have o5 : ∀ a, ∀ᶠ s in 𝓝 s₀, p₀ a (Y s) = w a s := fun a => by
      obtain ⟨Na, n1, n2⟩ := inj_loc (cs := pcs cs (P a)) (χ := pchi χ (P a)) H.dat.hm (H.dat.comps.irr a) (H.dat.wt' a) (H.dat.edge' a) (H.pos' a) (wt a s₀)
      have h1 : ContinuousAt (fun s => p₀ a (Y s)) s₀ := ContinuousAt.comp (g := p₀ a) (f := Y) (b2 a).continuousAt Yc.continuousAt
      filter_upwards [h1.eventually (show Na ∈ 𝓝 (p₀ a (Y s₀)) from a2 a ▸ n1), (wc a).continuousAt.eventually n1, o1, o2, o3, o4] with s k1 k2 k3 k4 k5 k6
      obtain ⟨f1, -, -, -⟩ := hb (Y s) (by rw [mem_ball_iff_norm]; linarith)
      obtain ⟨f2, f3⟩ := f1 (VEDGE.secO_sec k4)
      refine n2 k1 k2 (funext fun l => ?_)
      show (c' a l : ℂ) * q' a l (p₀ a (Y s)) = (c' a l : ℂ) * q' a l (w a s)
      rw [← (f3 a).2 l, vY s k5 f2 (mem_of_mem_nhds k6), vw]
    filter_upwards [o1, o4, eventually_all.2 o5] with s k1 k2 k3
    exact ⟨k1, k3, by filter_upwards [k2] with e he using a6 e he⟩
  have hcl : IsClosed T := isClosed_of_closure_subset fun s hs => mem_of_mem_nhds (step s hs)
  have hop : IsOpen T := isOpen_iff_mem_nhds.2 fun s hs => step s (subset_closure hs)
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have huniv : T = Set.univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨0, Set.left_mem_Icc.2 zero_le_one⟩, s1, s2, s3⟩
  intro s hs
  have : (⟨s, hs⟩ : I) ∈ T := by rw [huniv]; trivial
  exact this

end V

end SEEDU

end Part_SDE

section Part_SDF

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

/-- the values of the family at the real slice, scaled by `c_i` -/
theorem scaled_val {x : (B → ℝ) × ℂ → Reg cs} (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hq : IsEdgeBasism cs χ m ω q)
    (hr : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ oCh M, vc cs (x (v, (s : ℂ))).1 = re2c y ∧ ∀ j, (c j : ℂ) * q j (re2c y) = FamS χ (v, (s : ℂ)) j) {ci : ℝ} (hc : 0 < ci) {v : B → ℝ} (hv : v ∈ Orth B) (σ : ℂ) :
    ∃ y ∈ oCh M, lam χ m ((Real.log ci : ℝ) : ℂ) • vc cs (x (v, ((0 : ℝ) : ℂ) * σ)).1 = re2c y ∧ ∀ j, (c j : ℂ) * q j (re2c y) = ((ci * v j : ℝ) : ℂ) := by
  obtain ⟨y, h1, h2, h3⟩ := hr v hv 0
  have e0 : ((0 : ℝ) : ℂ) * σ = ((0 : ℝ) : ℂ) := by simp
  rw [e0, h2]
  have hl : lam χ m ((Real.log ci : ℝ) : ℂ) = ((Real.exp (Real.log ci / kap χ m) : ℝ) : ℂ) := lam_realE _
  have e1 : lam χ m ((Real.log ci : ℝ) : ℂ) • re2c y = re2c (Real.exp (Real.log ci / kap χ m) • y) := by rw [hl, re2c_smul]
  refine ⟨Real.exp (Real.log ci / kap χ m) • y, fun j => ?_, e1, fun j => ?_⟩
  · show 0 < prR M (simpleRoot j) (_ • y)
    rw [map_smul]; exact mul_pos (Real.exp_pos _) (h1 j)
  · rw [← e1, show q j (lam χ m ((Real.log ci : ℝ) : ℂ) • re2c y) = _ from hom_tube (fun z hz => (hq.1 j).1 z hz) (OBEDGE.re2c_tube.2 h1) (by rw [hl]; exact tube_smul (OBEDGE.re2c_tube.2 h1) (Real.exp_pos _)) (by rw [Complex.ofReal_im, zero_div, abs_zero]; exact Real.pi_pos), mul_left_comm, h3 j, ← Complex.ofReal_exp, Real.exp_log hc]
    unfold ODDPLAN.FamS; split_ifs <;> simp

theorem Ds_zero (cs : CoxeterSystem M W) (ci : ℝ) (m : ℕ) (b : Bool) : Ds cs ci m b 0 = ((Real.log ci : ℝ) : ℂ) := by unfold Ds; simp

/-- **THE START** at `s = 0`: for `V` near `(1 at i, 0)` the point `η(0)` is near `ω_i` and `p₀_a(η(0))` is the turned point of `W_a` -/
theorem start (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) {x : (B → ℝ) × ℂ → Reg cs} {xa : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))}
    (hr : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ oCh M, vc cs (x (v, (s : ℂ))).1 = re2c y ∧ ∀ j, (c j : ℂ) * q j (re2c y) = FamS χ (v, (s : ℂ)) j)
    (hra : ∀ a, ∀ v ∈ Orth (P a), ∀ s : ℝ, ∃ y ∈ oCh (F13.restrictMatrix M (P a)), vc (pcs cs (P a)) (xa a (v, (s : ℂ))).1 = re2c y ∧ ∀ j, (c' a j : ℂ) * q' a j (re2c y) = FamS (pchi χ (P a)) (v, (s : ℂ)) j)
    {ε : ℝ} (ε0 : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ V ∈ Orth B, V i = 1 → (∀ l, l ≠ i → V l < δ) → ‖Yp χ m i c x V 0 - cv (ω i)‖ < ε ∧ ∀ a, p₀ a (Yp χ m i c x V 0) = Wp χ m i c P xa V 0 a := by
  classical
  have hM := H.dat.irr
  have hω := H.dat.wt
  have hm := H.dat.hm
  have hq := H.dat.edge
  have hG : ∀ᶠ y in 𝓝 (cv (ω i) : B → ℂ), ‖y - cv (ω i)‖ < ε ∧ (∀ a, ∀ y₁ : B → ℝ, y₁ ∈ oCh M → y = re2c y₁ → ∃ y₂ ∈ oCh (F13.restrictMatrix M (P a)), p₀ a y = re2c y₂) ∧
      (y ∈ Sec M i 1 → y ∈ tube M ∧ ∀ a, p₀ a y ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, (c l.1 : ℂ) * q l.1 y = (c' a l : ℂ) * q' a l (p₀ a y)) := by
    refine Eventually.and ?_ ((eventually_all.2 fun a => real_loc H a).and (H.fr 1))
    filter_upwards [Metric.ball_mem_nhds _ ε0] with y hy using mem_ball_iff_norm.1 hy
  let o : B → ℝ := fun j => ω i j
  have ho : re2c o = cv (ω i) := rfl
  have oc' : o ∈ cCh M := fun j => by
    have h1 : prR M (simpleRoot j) o = if j = i then 1 else 0 := (OBEDGE.prR_coe _ _).trans (hω i j)
    rw [h1]; split_ifs <;> norm_num
  obtain ⟨Hh, hH⟩ := ORTHM.PP_homeo cs hm hM hω hq
  have hP1 : ∀ j, PP q o j = if j = i then 1 else 0 := fun j => by
    have h1 := ORTHM.edge_real cs hm hM hω hq oc' j
    rw [ho, hq.2 i j] at h1
    by_cases h : j = i
    · rw [if_pos h.symm] at h1; rw [if_pos h]; exact_mod_cast h1.symm
    · rw [if_neg (Ne.symm h)] at h1; rw [if_neg h]; exact_mod_cast h1.symm
  have hG2 : ∀ᶠ u in 𝓝 (Hh ⟨o, oc'⟩), ‖re2c (Hh.symm u).1 - cv (ω i)‖ < ε ∧ (∀ a, ∀ y₁ : B → ℝ, y₁ ∈ oCh M → re2c (Hh.symm u).1 = re2c y₁ → ∃ y₂ ∈ oCh (F13.restrictMatrix M (P a)), p₀ a (re2c (Hh.symm u).1) = re2c y₂) ∧
      (re2c (Hh.symm u).1 ∈ Sec M i 1 → re2c (Hh.symm u).1 ∈ tube M ∧ ∀ a, p₀ a (re2c (Hh.symm u).1) ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, (c l.1 : ℂ) * q l.1 (re2c (Hh.symm u).1) = (c' a l : ℂ) * q' a l (p₀ a (re2c (Hh.symm u).1))) := by
    have h1 : Continuous fun u => re2c (Hh.symm u).1 := re2c_cont.comp (continuous_subtype_val.comp Hh.symm.continuous)
    have h2 := h1.tendsto (Hh ⟨o, oc'⟩)
    rw [Hh.symm_apply_apply] at h2
    exact h2.eventually hG
  obtain ⟨δ₁, d1, hδ⟩ := Metric.eventually_nhds_iff.1 hG2
  set S : ℝ := 1 + ∑ j, c i / c j with hS
  have S0 : 0 < S := by have : 0 ≤ ∑ j, c i / c j := Finset.sum_nonneg fun j _ => (div_pos (H.pos i) (H.pos j)).le; linarith
  refine ⟨δ₁ / S, div_pos d1 S0, fun V hV hVi hVl => ?_⟩
  obtain ⟨y, y1, y2, y3⟩ := scaled_val (c := c) hm hM hω hq hr (H.pos i) hV (sgc m (χ.colour i))
  have eY : Yp χ m i c x V 0 = re2c y := by unfold Yp; rw [Ds_zero]; exact y2
  have hPy : ∀ j, PP q y j = c i / c j * V j := fun j => by
    have h1 := y3 j
    rw [ORTHM.edge_real cs hm hM hω hq (o_c y1) j, ← Complex.ofReal_mul] at h1
    have h2 := Complex.ofReal_injective h1
    have h3 := (H.pos j).ne'
    field_simp; linarith
  have hd : dist (Hh ⟨y, o_c y1⟩) (Hh ⟨o, oc'⟩) < δ₁ := by
    rw [Subtype.dist_eq, hH, hH, dist_pi_lt_iff d1]
    intro j
    rw [hP1 j, hPy j, Real.dist_eq]
    by_cases hj : j = i
    · rw [if_pos hj, hj, hVi, div_self (H.pos i).ne', one_mul, sub_self, abs_zero]; exact d1
    · have h1 := div_pos (H.pos i) (H.pos j)
      rw [if_neg hj, sub_zero, abs_of_pos (mul_pos h1 (hV j))]
      have h2 : c i / c j ≤ S := by
        have := Finset.single_le_sum (f := fun j => c i / c j) (fun k _ => (div_pos (H.pos i) (H.pos k)).le) (Finset.mem_univ j)
        linarith
      calc c i / c j * V j < c i / c j * (δ₁ / S) := mul_lt_mul_of_pos_left (hVl j hj) h1
        _ ≤ S * (δ₁ / S) := mul_le_mul_of_nonneg_right h2 (div_pos d1 S0).le
        _ = δ₁ := by field_simp
  obtain ⟨k1, k2, k3⟩ := hδ hd
  rw [Hh.symm_apply_apply] at k1 k2 k3
  refine ⟨by rw [eY]; exact k1, fun a => ?_⟩
  obtain ⟨y₂, z1, z2⟩ := k2 a y y1 rfl
  have hS1 : re2c y ∈ Sec M i 1 := fun j _ => by
    rw [pr_re2c, Complex.ofReal_re, Complex.ofReal_im, abs_zero, one_mul]; exact ⟨y1 j, (y1 j).le⟩
  obtain ⟨-, k4⟩ := k3 hS1
  have hVa : (fun l : P a => V l.1) ∈ Orth (P a) := fun l => hV l.1
  obtain ⟨u, u1, u2, u3⟩ := scaled_val (cs := pcs cs (P a)) (χ := pchi χ (P a)) (c := c' a) hm (H.dat.comps.irr a) (H.dat.wt' a) (H.dat.edge' a) (hra a) (H.pos i) hVa (sgc m (χ.colour i))
  have eW : Wp χ m i c P xa V 0 a = re2c u := by unfold Wp; rw [Ds_zero]; exact u2
  rw [eY, eW, z2]
  congr 1
  refine ORTHM.PP_inj (pcs cs (P a)) hm (H.dat.comps.irr a) (H.dat.wt' a) (H.dat.edge' a) (o_c z1) (o_c u1) (funext fun l => ?_)
  have h1 := (k4 a).2 l
  rw [z2, y3 l.1, ORTHM.edge_real (pcs cs (P a)) hm (H.dat.comps.irr a) (H.dat.wt' a) (H.dat.edge' a) (o_c z1) l] at h1
  have h2 := u3 l
  rw [ORTHM.edge_real (pcs cs (P a)) hm (H.dat.comps.irr a) (H.dat.wt' a) (H.dat.edge' a) (o_c u1) l, h1] at h2
  exact Complex.ofReal_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (H.pos' a l).ne') h2.symm)

/-- the values near the real slice -/
theorem start3 (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hq : IsEdgeBasism cs χ m ω q) (hc : ∀ j, 0 < c j) {x : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x)
    (hr : ∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ oCh M, vc cs (x (v, (s : ℂ))).1 = re2c y ∧ ∀ j, (c j : ℂ) * q j (re2c y) = FamS χ (v, (s : ℂ)) j) {V : B → ℝ} (hV : V ∈ Orth B) (σ : ℂ) :
    ∀ᶠ e in 𝓝 (V, ((0 : ℝ) : ℂ) * σ), cq c q (vc cs (x e).1) = FamS χ e := by
  have e0 : ((0 : ℝ) : ℂ) * σ = ((0 : ℝ) : ℂ) := by simp
  rw [e0]
  have oS : IsOpen (Orth B ×ˢ Strip m) := RSTART.orth_open.prod (RSTART.strip_open m)
  have hm0 : (V, ((0 : ℝ) : ℂ)) ∈ Orth B ×ˢ Strip m := ⟨hV, by rw [Complex.ofReal_zero]; exact RSTART.strip_zero m⟩
  obtain ⟨y, y1, y2, -⟩ := hr V hV 0
  obtain ⟨N, hN, -, -, h⟩ := vl hm hM hω hq hc oS hx hm0 (by rw [y2]; exact OBEDGE.re2c_tube.2 y1)
  have h1 := h (B → ℝ) (fun v => (v, ((0 : ℝ) : ℂ))) V (by fun_prop) (mem_of_mem_nhds hN) (RSTART.famS_sp V _) (by
    filter_upwards [RSTART.orth_open.mem_nhds hV] with v hv
    obtain ⟨y, -, y2, y3⟩ := hr v hv 0
    rw [y2]; exact funext y3)
  filter_upwards [hN] with e he using h1 e he

end V

end SEEDU

end Part_SDF

section Part_SDG

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

open VIII11M FLATCHARTS

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

open RSTART (Good UNIT_END UNIT_KAP DV BD bs ang)

/-- the largest angle in `UNIT_END` -/
noncomputable def mx {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (b : Bool) : ℝ := if b then Real.pi * m / 2 / kap χ m else 0

section Gd

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

/-- good points exist, with all angles, and they are good near the point -/
theorem ex_good (hE : UNIT_END) (hM : IsIrreducible M) (hm : Odd m) (hst : ODDPLAN.IsSt cs χ st) {R Hb b ω q c d x} (hR : HREALM.IsRealFormm cs χ m R) (D : BD cs χ st m R Hb b ω q c d x) :
    ∃ v ∈ Orth B, ∀ᶠ w in 𝓝 v, ∀ φ : ℝ, 0 ≤ φ → φ ≤ mx χ m b → Good cs χ m b φ q c x w := by
  obtain ⟨r, r0, h⟩ := hE B W M cs hM χ m hm st hst R Hb b ω q c d x hR D true (fun _ => 1) (fun _ => one_pos)
  let v₀ : B → ℝ := fun j => if χ.colour j = true then r / 2 else 1
  have hv : v₀ ∈ Orth B := fun j => by simp only [v₀]; split_ifs <;> [positivity; exact one_pos]
  obtain ⟨h1, -⟩ := h v₀ (fun j hj => if_neg hj) fun j hj => by simp only [v₀, if_pos hj]; constructor <;> linarith
  exact ⟨v₀, hv, by rwa [(RSTART.orth_open).nhdsWithin_eq hv] at h1⟩

theorem good_smul (hM : IsIrreducible M) (hm : 1 ≤ m) {R Hb b ω q c d x} (D : BD cs χ st m R Hb b ω q c d x) {v : B → ℝ} (h : ∀ᶠ w in 𝓝 v, ∀ φ : ℝ, 0 ≤ φ → φ ≤ mx χ m b → Good cs χ m b φ q c x w) (t : ℝ) :
    ∀ᶠ w in 𝓝 (Real.exp t • v), ∀ φ : ℝ, 0 ≤ φ → φ ≤ mx χ m b → Good cs χ m b φ q c x w := by
  have h1 : Tendsto (fun w : B → ℝ => Real.exp (-t) • w) (𝓝 (Real.exp t • v)) (𝓝 v) := by
    have := (continuous_const_smul (Real.exp (-t))).tendsto (Real.exp t • v)
    rwa [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at this
  filter_upwards [h1.eventually h] with w hw φ p0 p1
  have := RSTART.good_scale hM hm D (hw φ p0 p1) t
  rwa [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul] at this

/-- the scaled point: `x(ρ^κ v, sσ) = ρ x(v, sσ)` -/
theorem x_scale (hM : IsIrreducible M) (hm : 1 ≤ m) {R Hb b b' ω q c d x} (D : BD cs χ st m R Hb b ω q c d x) {v : B → ℝ} (hv : v ∈ Orth B) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    vc cs (x (Real.exp (kap χ m * Real.log ρ) • v, (s : ℂ) * sgc m b')).1 = (ρ : ℂ) • vc cs (x (v, (s : ℂ) * sgc m b')).1 := by
  rw [RSTART.lift_scale hM hm D.wt D.edge D.pos D.lift D.real _ hv (sgc_strip m b' hs), RSTART.lam_real, mul_div_cancel_left₀ _ (kap_pos χ m).ne', Real.exp_log hρ]

end Gd

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}

/-- the joint label values: `1` at `i`, `w_a` on `P_a` -/
theorem glue (hP : Comps M {i} P) (w : ∀ a, P a → ℝ) : ∃ V : B → ℝ, V i = 1 ∧ ∀ a (l : P a), V l.1 = w a l := by
  classical
  refine ⟨fun l => if h : ∃ a, l ∈ P a then w h.choose ⟨l, h.choose_spec⟩ else 1, ?_, fun a l => ?_⟩
  · have h : ¬ ∃ a, i ∈ P a := fun h => (hP.cover i).2 h (by simp)
    simp only [dif_neg h]
  · have h : ∃ a, l.1 ∈ P a := ⟨a, l.2⟩
    simp only [dif_pos h]
    have h1 : h.choose = a := by
      by_contra h2
      exact Set.disjoint_left.1 (hP.disj _ _ h2) h.choose_spec l.2
    have : ∀ (a' : Fin r) (h' : l.1 ∈ P a'), a' = a → w a' ⟨l.1, h'⟩ = w a l := fun a' h' e => by subst e; rfl
    exact this _ _ h1

theorem glue_orth (hP : Comps M {i} P) {w : ∀ a, P a → ℝ} (hw : ∀ a, w a ∈ Orth (P a)) {V : B → ℝ} (h1 : V i = 1) (h2 : ∀ a (l : P a), V l.1 = w a l) : V ∈ Orth B := fun l => by
  by_cases hl : l = i
  · rw [hl, h1]; exact one_pos
  · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
    have := h2 a ⟨l, ha⟩
    rw [show V l = _ from this]; exact hw a _

variable {st : B → B} {s' : ∀ a, P a → P a} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)} {Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))} {z : B → ℂ} {p : ∀ a, (B → ℂ) → P a → ℂ}
  {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {d : B → B → ℝ} {x : (B → ℝ) × ℂ → Reg cs} {Hb' : ∀ a, Set (ℤ × P a) → (ℤ × P a → ℂ) → Orb (pcs cs (P a))} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ} {d' : ∀ a, P a → P a → ℝ}
  {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} {C : ℂ} {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

/-- the scaled values -/
noncomputable def vs (χ : Bicolouring cs) (m : ℕ) (v : ∀ a, P a → ℝ) (ρ : ℝ) (a : Fin r) : P a → ℝ := Real.exp (kap (pchi χ (P a)) m * Real.log ρ) • v a

theorem vs_lim (v : ∀ a, P a → ℝ) (a : Fin r) (l : P a) : Tendsto (fun ρ => vs χ m v ρ a l) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ρ : ℝ => Real.exp (kap (pchi χ (P a)) m * Real.log ρ)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Real.tendsto_log_nhdsGT_zero.const_mul_atBot (kap_pos (pchi χ (P a)) m))
  have := h1.mul_const (v a l); rw [zero_mul] at this; exact this

theorem Ds_imv (cs : CoxeterSystem M W) (ci : ℝ) (m : ℕ) (b : Bool) (s : ℝ) : (Ds cs ci m b s).im = if b then s * (Real.pi * m / 2) else 0 := by
  unfold Ds
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, RSTART.ctr_im']
  split_ifs <;> ring

theorem lam_dir {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} (χ' : Bicolouring cs') (cs : CoxeterSystem M W) (ci : ℝ) (m : ℕ) (b : Bool) (s : ℝ) : ∃ a : ℝ, 0 < a ∧ lam χ' m (Ds cs ci m b s) = (a : ℂ) * Complex.exp (((s * mx χ' m b : ℝ) : ℂ) * Complex.I) := by
  refine ⟨Real.exp ((Ds cs ci m b s).re / kap χ' m), Real.exp_pos _, ?_⟩
  have e : (Ds cs ci m b s).im / kap χ' m = s * mx χ' m b := by
    rw [Ds_imv]; unfold mx; split_ifs
    · ring
    · simp
  rw [RSTART.lam_polar, e]

theorem mx_nn {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} (χ' : Bicolouring cs') (m : ℕ) (b : Bool) : 0 ≤ mx χ' m b := by
  have := kap_pos χ' m
  have := Real.pi_pos
  unfold mx; split_ifs <;> positivity

/-- **THE PATH**: for `v` good with all angles and `ρ → 0` the continuity argument applies to `V = (1 at i, ρ^κ_a v_a)` -/
theorem path (hK : UNIT_KAP) (D : DV cs χ st m R Hb i P s' R' Φ z p ω q c d x Hb' ω' q' c' d' x' C t₀ p₀) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a))
    (hg : ∀ a (φ : ℝ), 0 ≤ φ → φ ≤ mx (pchi χ (P a)) m (χ.colour i) → Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) φ (q' a) (c' a) (x' a) (v a)) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ V : B → ℝ, V i = 1 → (∀ a (l : P a), V l.1 = vs χ m v ρ a l) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Yp χ m i c x V s - cv (ω i)‖ < ε ∧ (∀ a, p₀ a (Yp χ m i c x V s) = Wp χ m i c P x' V s a) ∧
      ∀ᶠ e in 𝓝 (V, (s : ℂ) * sgc m (χ.colour i)), cq c q (vc cs (x e).1) = FamS χ e := by
  classical
  have H := vv_of D
  have hM := H.dat.irr
  have hω := H.dat.wt
  have hP := H.dat.comps
  have hm := H.dat.hm
  have p0 := Real.pi_pos
  have hK0 := RSTART.KK_pos m
  set K := KK m with hKd
  set b := χ.colour i with hb
  set μ : ℝ := 1 / (2 * (1 + K) * (K + 2)) with hμ
  have m0 : 0 < μ := by positivity
  have m2 : μ * (1 + K) * (K + 2) ≤ 1 := by
    have h1 : (1 + K) ≠ 0 := by positivity
    have h2 : (K + 2) ≠ 0 := by positivity
    have : 1 / (2 * (1 + K) * (K + 2)) * (1 + K) * (K + 2) = 1 / 2 := by field_simp
    rw [hμ, this]; norm_num
  have m1 : μ < 1 := by
    rw [hμ, div_lt_one (by positivity)]; nlinarith
  have hEt : ∀ᶠ y in 𝓝 (cv (ω i) : B → ℂ), ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (Et χ m i c s * pr M (simpleRoot i) y).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h1 : Continuous fun e : (B → ℂ) × ℝ => (Et χ m i c e.2 * pr M (simpleRoot i) e.1).re := by
      have h2 : Continuous fun s : ℝ => Et χ m i c s := by
        unfold Et
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ((Complex.continuous_im.comp (Ds_cont cs _ _ _)).neg.div_const _)).mul continuous_const)
      exact Complex.continuous_re.comp ((h2.comp continuous_snd).mul ((pr M (simpleRoot i)).continuous.comp continuous_fst))
    refine h1.continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < (Et χ m i c s * pr M (simpleRoot i) (cv (ω i))).re
    rw [VEDGE.om_val hω i, if_pos rfl, mul_one]
    unfold Et
    rw [Complex.exp_ofReal_mul_I_re, neg_div, Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo (abs_lt.1 (Ds_im cs hM χ m (c i) b hs))
  obtain ⟨ε₁, e1, hqu⟩ := quant H (K := K + 1) (by linarith)
  obtain ⟨η, η0, hη⟩ := Metric.eventually_nhds_iff_ball.1 ((H.fr (K + 2)).and ((eventually_all.2 fun a => (H.dat.loc a).an.eventually_analyticAt).and ((ratio_all H m0 m1).and hEt)))
  set ε₂ := min ε (min ε₁ (η / 2)) with hε₂
  have e2 : 0 < ε₂ := lt_min ε0 (lt_min e1 (by linarith))
  have e3 : 2 * ε₂ ≤ η := by have := (min_le_right ε (min ε₁ (η / 2))).trans (min_le_right _ _); linarith
  obtain ⟨δ, d0, hδ⟩ := hqu ε₂ e2 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨δ', d0', hst⟩ := start H D.bd.real (fun a => (D.bd' a).real) e2
  have hbd : ∀ a, ∃ L : ℝ, 0 < L ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ l, ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (lam (pchi χ (P a)) m (Ds cs (c i) m b s) • vc (pcs cs (P a)) (x' a (v a, (s : ℂ) * sgc m b)).1)‖ < L := fun a => by
    have h1 : ContinuousOn (fun s : ℝ => lam (pchi χ (P a)) m (Ds cs (c i) m b s) • vc (pcs cs (P a)) (x' a (v a, (s : ℂ) * sgc m b)).1) (Set.Icc 0 1) := by
      have h6 : Continuous fun s : ℝ => lam (pchi χ (P a)) m (Ds cs (c i) m b s) := by unfold VROT.lam; exact Complex.continuous_exp.comp ((Ds_cont cs _ _ _).div_const _)
      have h3 : Continuous fun s : ℝ => (v a, (s : ℂ) * sgc m b) := by fun_prop
      have h4 : ContinuousOn (fun s : ℝ => x' a (v a, (s : ℂ) * sgc m b)) (Set.Icc 0 1) := (D.bd' a).lift.1.comp h3.continuousOn fun s hs => ⟨hv a, sgc_strip m b hs⟩
      have h5 : Continuous fun e : Reg (pcs cs (P a)) => vc (pcs cs (P a)) e.1 := (vcH (pcs cs (P a))).continuous.comp continuous_subtype_val
      exact h6.continuousOn.smul (h5.comp_continuousOn h4)
    have h2 : ∀ l : P a, ∃ L : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (lam (pchi χ (P a)) m (Ds cs (c i) m b s) • vc (pcs cs (P a)) (x' a (v a, (s : ℂ) * sgc m b)).1)‖ ≤ L := fun l =>
      isCompact_Icc.exists_bound_of_continuousOn ((pr (F13.restrictMatrix M (P a)) (simpleRoot l)).continuous.comp_continuousOn h1)
    choose L hL using h2
    refine ⟨1 + ∑ l, |L l|, by have : 0 ≤ ∑ l, |L l| := Finset.sum_nonneg fun _ _ => abs_nonneg _; linarith, fun s hs l => ?_⟩
    have h3 := Finset.single_le_sum (f := fun l => |L l|) (fun k _ => abs_nonneg _) (Finset.mem_univ l)
    have h4 := (hL l s hs).trans (le_abs_self _)
    linarith
  choose L L0 hL using hbd
  have f1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ a (l : P a), vs χ m v ρ a l < δ' := eventually_all.2 fun a => eventually_all.2 fun l => (vs_lim v a l).eventually (gt_mem_nhds d0')
  have f2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ a, (1 + μ) * (ρ * L a) < t₀ a * δ := eventually_all.2 fun a => by
    have h1 : Tendsto (fun ρ : ℝ => (1 + μ) * (ρ * L a)) (𝓝 0) (𝓝 ((1 + μ) * (0 * L a))) := (by fun_prop : Continuous fun ρ : ℝ => (1 + μ) * (ρ * L a)).tendsto 0
    rw [zero_mul, mul_zero] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (mul_pos (H.dat.loc a).pos d0))
  filter_upwards [f1, f2, self_mem_nhdsWithin] with ρ k1 k2 k3 V hVi hVa
  have ρ0 : 0 < ρ := k3
  have hVf : ∀ a, (fun l : P a => V l.1) = vs χ m v ρ a := fun a => funext (hVa a)
  have hvs : ∀ a, vs χ m v ρ a ∈ Orth (P a) := fun a l => mul_pos (Real.exp_pos _) (hv a l)
  have hV : V ∈ Orth B := glue_orth hP hvs hVi hVa
  have hgs : ∀ a (φ : ℝ), 0 ≤ φ → φ ≤ mx (pchi χ (P a)) m b → Good (pcs cs (P a)) (pchi χ (P a)) m b φ (q' a) (c' a) (x' a) (vs χ m v ρ a) := fun a φ h0 h1 => RSTART.good_scale (hP.irr a) hm (D.bd' a) (hg a φ h0 h1) _
  have sm : ∀ {x y : ℝ}, 0 ≤ y → x ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ x * y ∧ x * y ≤ y := fun h0 hx => ⟨mul_nonneg hx.1 h0, mul_le_of_le_one_left h0 hx.2⟩
  have hsm : ∀ {B' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} {y : B' → ℂ} {K a : ℝ}, 0 < a → y ∈ SecA M' K → (a : ℂ) • y ∈ SecA M' K := fun h hy => RSTART.secA_smul h hy
  have hkap : ∀ a, mx χ m b ≤ mx (pchi χ (P a)) m b := fun a => by
    have h1 : kap (pchi χ (P a)) m ≤ kap χ m := by
      have := hK B W M cs hM χ i r P hP a
      have h2 : ((pchi χ (P a)).order : ℝ) ≤ χ.order := by exact_mod_cast this
      unfold RSTART.kap
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    unfold mx; split_ifs
    · exact div_le_div_of_nonneg_left (by positivity) (kap_pos _ m) h1
    · exact le_rfl
  have r := hom4 H (x := x) D.bd.lift (xa := x') (fun a => (D.bd' a).lift.1) e2 hK0.le m0 m2 hδ (fun y hy => hη y (Metric.ball_subset_ball e3 hy)) hV hVi
    (fun a s hs => by
      rw [hVf a]
      obtain ⟨h1, -, h3⟩ := (hgs a 0 le_rfl (mx_nn _ _ _)).2 s hs
      exact ⟨fun l => (h1 l).1, h3⟩)
    (fun a s hs => by
      unfold Wp; rw [hVf a]
      obtain ⟨t, t0, ht⟩ := lam_dir (pchi χ (P a)) cs (c i) m b s
      obtain ⟨h0, h1⟩ := sm (mx_nn (pchi χ (P a)) m b) hs
      obtain ⟨-, h2, -⟩ := (hgs a _ h0 h1).2 s hs
      rw [ht, mul_smul]; exact hsm t0 h2)
    (fun a s hs => by
      unfold Wp; rw [hVf a]
      obtain ⟨t, t0, ht⟩ := lam_dir (pchi χ (P a)) cs (c i) m b s
      have h0 : 0 ≤ s * (mx (pchi χ (P a)) m b - mx χ m b) := mul_nonneg hs.1 (sub_nonneg.2 (hkap a))
      have h1 : s * (mx (pchi χ (P a)) m b - mx χ m b) ≤ mx (pchi χ (P a)) m b :=
        (mul_le_of_le_one_left (sub_nonneg.2 (hkap a)) hs.2).trans (by linarith [mx_nn χ m b])
      obtain ⟨-, h2, -⟩ := (hgs a _ h0 h1).2 s hs
      have e : Et χ m i c s * lam (pchi χ (P a)) m (Ds cs (c i) m b s) = (t : ℂ) * Complex.exp (((s * (mx (pchi χ (P a)) m b - mx χ m b) : ℝ) : ℂ) * Complex.I) := by
        rw [ht]; unfold Et
        have h3 : -(Ds cs (c i) m b s).im / kap χ m = -(s * mx χ m b) := by rw [Ds_imv]; unfold mx; split_ifs <;> ring
        rw [← hb, h3, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [smul_smul, e, mul_smul]; exact hsm t0 h2)
    (fun a s hs l => by
      unfold Wp; rw [hVf a]
      have e : vc (pcs cs (P a)) (x' a (vs χ m v ρ a, (s : ℂ) * sgc m b)).1 = (ρ : ℂ) • vc (pcs cs (P a)) (x' a (v a, (s : ℂ) * sgc m b)).1 := x_scale (hP.irr a) hm (D.bd' a) (hv a) ρ0 hs
      rw [e, smul_comm, map_smul, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ0.le]
      refine lt_trans ?_ (k2 a)
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hL a s hs l) ρ0) (by linarith))
    (hst V hV hVi fun l hl => by
      obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
      rw [show V l = _ from hVa a ⟨l, ha⟩]; exact k1 a _).1
    (hst V hV hVi fun l hl => by
      obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
      rw [show V l = _ from hVa a ⟨l, ha⟩]; exact k1 a _).2
    (start3 hm hM hω H.dat.edge H.pos D.bd.lift D.bd.real hV _)
  exact fun s hs => ⟨(r s hs).1.trans_le (min_le_left _ _), (r s hs).2.1, (r s hs).2.2⟩

end V

end SEEDU

end Part_SDG

section Part_SDH

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

open CLMAXI (rv rv_emb ev_iff)

section Q

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- the flat coordinates on the tube, `E_l c_l q_l` -/
def GG (E : B → ℂ) (c : B → ℝ) (q : B → (B → ℂ) → ℂ) (y : B → ℂ) : B → ℂ := fun l => E l * cq c q y l

/-- near `y` the belt map `f` at the flat coordinates is the orbit of the point -/
def Ql (cs : CoxeterSystem M W) (f : (B → ℂ) → Orb cs) (E : B → ℂ) (c : B → ℝ) (q : B → (B → ℂ) → ℂ) (y : B → ℂ) : Prop := ∀ᶠ y' in 𝓝 y, ∀ e : Reg cs, vc cs e.1 = y' → f (GG E c q y') = oc cs e

variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j) {E : B → ℂ} (hE : ∀ l, E l ≠ 0)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {f : (B → ℂ) → Orb cs} (hf : ∀ w ∈ ODDEND.RP B, RAYM.Flm cs χ m R f w)

include hm hM hω hq hc hE

theorem GG_frame {e : Reg cs} (he : vc cs e.1 ∈ tube M) : IsFramem cs χ m (GG E c q) e := BASEM.frame_diag (cq_frame hm hM hω hq hc he) hE

theorem GG_an {y : B → ℂ} (h : y ∈ tube M) : AnalyticAt ℂ (GG E c q) y := by
  obtain ⟨e, he⟩ := reg_of_tube hM χ h
  have := ORTHM.frame_an (GG_frame hm hM hω hq hc hE (e := e) (by rw [he]; exact h))
  rwa [he] at this

include hf

/-- a frame of `f` at `(G y₀, y₀)` that is `G` near `y₀` gives the property at `y₀` -/
theorem ql_of {e₀ : Reg cs} (h0 : vc cs e₀.1 ∈ tube M) (hR : GG E c q (vc cs e₀.1) ∈ ODDEND.RP B) {g : (B → ℂ) → B → ℂ} (hg : ORTHM.TFramem cs χ m f (GG E c q (vc cs e₀.1)) e₀ g) (h : g =ᶠ[𝓝 (vc cs e₀.1)] GG E c q) : Ql cs f E c q (vc cs e₀.1) := by
  obtain ⟨N, oN, wN, cf, -⟩ := hf _ hR
  obtain ⟨-, h1⟩ := ORTHM.near_right hg (cf.continuousAt (oN.mem_nhds wN))
  have h2 : ∀ᶠ e' : Reg cs in 𝓝 e₀, f (GG E c q (rv cs e')) = oc cs e' := by
    have h3 : ∀ᶠ e' : Reg cs in 𝓝 e₀, g (rv cs e') = GG E c q (rv cs e') := (ev_iff (p := fun z => g z = GG E c q z)).2 h
    filter_upwards [h1, h3] with e' a b
    rw [← b]; exact a
  have h4 : ∀ᶠ e' : Reg cs in 𝓝 e₀, ∀ e : Reg cs, vc cs e.1 = rv cs e' → f (GG E c q (rv cs e')) = oc cs e := by
    filter_upwards [h2] with e' a e he
    have : e = e' := (rv_emb (cs := cs)).injective he
    rw [this]; exact a
  exact (ev_iff (p := fun y' => ∀ e : Reg cs, vc cs e.1 = y' → f (GG E c q y') = oc cs e)).1 h4

/-- **THE START** at the end of the path -/
theorem ql_start {x : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {V : B → ℝ} (hV : V ∈ Orth B) {σ : ℂ} (hσ : σ ∈ Strip m) (hE2 : ∀ v : B → ℝ, ∀ l, E l * FamS χ (v, σ) l = (v l : ℂ))
    (ht : vc cs (x (V, σ)).1 ∈ tube M) (hv : ∀ᶠ e in 𝓝 (V, σ), cq c q (vc cs (x e).1) = FamS χ e) (hfx : ∀ v ∈ Orth B, f (fun l => (v l : ℂ)) = oc cs (x (v, σ))) : Ql cs f E c q (vc cs (x (V, σ)).1) := by
  have oS : IsOpen (Orth B ×ˢ Strip m) := RSTART.orth_open.prod (RSTART.strip_open m)
  have ax : ContinuousAt x (V, σ) := hx.at oS ⟨hV, hσ⟩
  have cp : ContinuousAt (fun v : B → ℝ => (v, σ)) V := by fun_prop
  have ax' : ContinuousAt (fun v : B → ℝ => x (v, σ)) V := ContinuousAt.comp (g := x) (f := fun v : B → ℝ => (v, σ)) ax cp
  have gv : ∀ᶠ v in 𝓝 V, GG E c q (vc cs (x (v, σ)).1) = fun l => (v l : ℂ) := by
    filter_upwards [cp.eventually hv] with v h
    funext l; unfold GG; rw [h]; exact hE2 v l
  have g0 : GG E c q (vc cs (x (V, σ)).1) = fun l => (V l : ℂ) := gv.self_of_nhds
  have hR : GG E c q (vc cs (x (V, σ)).1) ∈ ODDEND.RP B := by rw [g0]; exact fun l => by simpa using hV l
  obtain ⟨N, oN, wN, cf, fr⟩ := hf _ hR
  obtain ⟨g, hg, -⟩ := fr _ wN (x (V, σ)) (by rw [g0]; exact hfx V hV)
  refine ql_of hm hM hω hq hc hE hf ht hR hg ?_
  have cv : Continuous fun v : B → ℝ => fun l => (v l : ℂ) := by fun_prop
  have h1 : ∀ᶠ v : B → ℝ in 𝓝 V, g (vc cs (x (v, σ)).1) = fun l => (v l : ℂ) := by
    have h2 : Tendsto (fun v : B → ℝ => ((fun l => (v l : ℂ)), x (v, σ))) (𝓝 V) (𝓝 (GG E c q (vc cs (x (V, σ)).1), x (V, σ))) := by
      rw [g0]; exact cv.continuousAt.prodMk_nhds ax'
    filter_upwards [h2.eventually hg.2.2, RSTART.orth_open.mem_nhds hV] with v a b
    exact a (hfx v b)
  have sp : Sp (fun v : B → ℝ => fun l => (v l : ℂ)) V := by
    have := ENDSEC.sp_diag χ (D := fun _ : B => 1) (fun _ => one_ne_zero) V
    simpa using this
  exact JOINM.fr_uniq (x := fun v : B → ℝ => x (v, σ)) (q := fun v : B → ℝ => fun l => (v l : ℂ)) (p := V) hM ax' sp ⟨hg.2.1, h1⟩ ⟨GG_frame hm hM hω hq hc hE ht, gv⟩

/-- the property is closed in the points of the tube with `Re G > 0` -/
theorem ql_closed {y₀ : B → ℂ} (h0 : y₀ ∈ tube M) (hR : GG E c q y₀ ∈ ODDEND.RP B) (h : ∃ᶠ y in 𝓝 y₀, Ql cs f E c q y) : Ql cs f E c q y₀ := by
  haveI : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  obtain ⟨e₀, rfl⟩ := reg_of_tube hM χ h0
  obtain ⟨N, oN, wN, cf, fr⟩ := hf _ hR
  have cG := (GG_an hm hM hω hq hc hE h0).continuousAt
  have crv : ContinuousAt (rv cs) e₀ := (rv_emb (cs := cs)).continuous.continuousAt
  have cGr : ContinuousAt (fun e : Reg cs => GG E c q (rv cs e)) e₀ := ContinuousAt.comp (g := GG E c q) (f := rv cs) cG crv
  have hfr : ∃ᶠ e : Reg cs in 𝓝 e₀, f (GG E c q (rv cs e)) = oc cs e := fun hn => h ((ev_iff (p := fun y => ¬ Ql cs f E c q y)).1 (hn.mono fun e he hQ => he (hQ.self_of_nhds e rfl)))
  have e1 : f (GG E c q (vc cs e₀.1)) = oc cs e₀ := by
    have h1 : Tendsto (fun e : Reg cs => f (GG E c q (rv cs e))) (𝓝 e₀) (𝓝 (f (GG E c q (vc cs e₀.1)))) := (cf.continuousAt (oN.mem_nhds wN)).tendsto.comp cGr
    exact tendsto_nhds_unique_of_frequently_eq h1 ((CLFOLDOPP.oc_quot cs).continuous.tendsto e₀) hfr
  obtain ⟨g, hg, -⟩ := fr _ wN e₀ e1
  refine ql_of hm hM hω hq hc hE hf h0 hR hg ?_
  have h2 : ∀ᶠ e : Reg cs in 𝓝 e₀, f (GG E c q (rv cs e)) = oc cs e → g (rv cs e) = GG E c q (rv cs e) := (cGr.prodMk continuousAt_id).tendsto.eventually hg.2.2
  have h3 : ∀ᶠ y in 𝓝 (vc cs e₀.1), ∀ e : Reg cs, vc cs e.1 = y → f (GG E c q y) = oc cs e → g y = GG E c q y := by
    refine (ev_iff (p := fun y => ∀ e : Reg cs, vc cs e.1 = y → f (GG E c q y) = oc cs e → g y = GG E c q y)).1 (h2.mono fun e a e' he' => ?_)
    have : e' = e := (rv_emb (cs := cs)).injective he'
    rw [this]; exact a
  obtain ⟨ρ, r0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and ((ORTHM.frame_an hg.2.1).eventually_analyticAt.and (tube_open.mem_nhds h0)))
  obtain ⟨y₁, h4, h5⟩ := (h.and_eventually (Metric.ball_mem_nhds _ r0)).exists
  have h6 : g =ᶠ[𝓝 y₁] GG E c q := by
    filter_upwards [h4, Metric.isOpen_ball.mem_nhds h5] with y a b
    obtain ⟨k1, -, k3⟩ := hb y b
    obtain ⟨e, he⟩ := reg_of_tube hM χ k3
    exact k1 e he (a e he)
  have a1 : AnalyticOnNhd ℂ g (Metric.ball (vc cs e₀.1) ρ) := fun y hy => (hb y hy).2.1
  have a2 : AnalyticOnNhd ℂ (GG E c q) (Metric.ball (vc cs e₀.1) ρ) := fun y hy => GG_an hm hM hω hq hc hE (hb y hy).2.2
  filter_upwards [Metric.ball_mem_nhds _ r0] with y hy using a1.eqOn_of_preconnected_of_eventuallyEq a2 (convex_ball _ _).isPreconnected h5 h6 hy

/-- **THE CONTINUATION** along a segment -/
theorem ql_seg {y₁ y₂ : B → ℂ} (hS : ∀ y ∈ segment ℝ y₁ y₂, y ∈ tube M ∧ GG E c q y ∈ ODDEND.RP B) (h : Ql cs f E c q y₁) : Ql cs f E c q y₂ := by
  have h1 : IsPreconnected (segment ℝ y₁ y₂) := (convex_segment y₁ y₂).isPreconnected
  have h2 : IsOpen {y | Ql cs f E c q y} := isOpen_setOfPred_eventually_nhds
  have h3 := h1.subset_of_closure_inter_subset h2 ⟨y₁, left_mem_segment ℝ y₁ y₂, h⟩ fun y ⟨a, b⟩ => ql_closed hm hM hω hq hc hE hf (hS y b).1 (hS y b).2 (mem_closure_iff_frequently.1 a)
  exact h3 (right_mem_segment ℝ y₁ y₂)

end Q

end SEEDU

end Part_SDH

section Part_SDI

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

/-- the points near `w₀` in terms of the root forms -/
theorem nb_pr (hM : IsIrreducible M) (χ : Bicolouring cs) (hω : F8.IsFundamentalWeights M ω) {w₀ : B → ℂ} {A : Set (B → ℂ)} (hA : A ∈ 𝓝 w₀) : ∃ θ : ℝ, 0 < θ ∧ ∀ w, (∀ l, ‖pr M (simpleRoot l) w - pr M (simpleRoot l) w₀‖ ≤ θ) → w ∈ A := by
  obtain ⟨ε, e0, hε⟩ := Metric.mem_nhds_iff.1 hA
  set Cc : ℝ := ∑ k, ‖(cv (ω k) : B → ℂ)‖ with hCc
  have Cc0 : 0 ≤ Cc := Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨ε / (2 * (Cc + 1)), by positivity, fun w hw => hε ?_⟩
  rw [mem_ball_iff_norm]
  have h1 : ‖w - w₀‖ ≤ ε / (2 * (Cc + 1)) * Cc := by
    conv_lhs => rw [norm_exp hM χ hω (w - w₀)]
    refine (norm_sum_le _ _).trans ?_
    rw [hCc, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, map_sub]; exact mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- **THE SEGMENT BETWEEN TWO POINTS OF ONE FIBRE** near `ω_i`: the images stay near the common image, relative to its size -/
theorem seg_fib (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) {K : ℝ} (hK : 0 ≤ K) {w₀ : ∀ a, P a → ℂ} (hw : ∀ a, w₀ a ∈ SecA (F13.restrictMatrix M (P a)) K) {A : ∀ a, Set (P a → ℂ)} (hA : ∀ a, A a ∈ 𝓝 (w₀ a)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, 0 < ρ → ∀ y₁ y₂ : B → ℂ, ‖y₁ - cv (ω i)‖ < ε → ‖y₂ - cv (ω i)‖ < ε → (∀ a, p₀ a y₁ = (ρ : ℂ) • w₀ a) → (∀ a, p₀ a y₂ = (ρ : ℂ) • w₀ a) →
      ∀ y ∈ segment ℝ y₁ y₂, y ∈ Sec M i (K + 1) ∧ ∀ a, ∃ w ∈ A a, p₀ a y = (ρ : ℂ) • w := by
  classical
  have hP := H.dat.comps
  choose θ θ0 hθ using fun a => nb_pr (hP.irr a) (pchi χ (P a)) (H.dat.wt' a) (hA a)
  set S : ℝ := 1 + ∑ a, ∑ l : P a, ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ / θ a with hS
  have hS1 : ∀ a (l : P a), ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ / θ a ≤ S := fun a l => by
    have h1 := Finset.single_le_sum (f := fun l : P a => ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ / θ a) (fun k _ => div_nonneg (norm_nonneg _) (θ0 a).le) (Finset.mem_univ l)
    have h2 := Finset.single_le_sum (f := fun a => ∑ l : P a, ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ / θ a) (fun k _ => Finset.sum_nonneg fun l _ => div_nonneg (norm_nonneg _) (θ0 k).le) (Finset.mem_univ a)
    linarith
  have S0 : 0 < S := by have : 0 ≤ ∑ a, ∑ l : P a, ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ / θ a := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun l _ => div_nonneg (norm_nonneg _) (θ0 a).le
                        linarith
  set μ : ℝ := min (1 / (2 * (1 + K) * (K + 2))) (1 / (3 * S)) with hμ
  have m0 : 0 < μ := lt_min (by positivity) (by positivity)
  have mh : μ ≤ 1 / 2 := by
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have m1 : μ < 1 := by linarith
  have m2 : μ * (1 + K) * (K + 2) ≤ 1 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + K) * (K + 2))).1 (min_le_left (1 / (2 * (1 + K) * (K + 2))) (1 / (3 * S)))
    rw [← hμ] at h1; nlinarith [mul_pos m0 (by positivity : (0 : ℝ) < (1 + K) * (K + 2))]
  have m3 : ∀ a (l : P a), 3 * μ * ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ ≤ θ a := fun a l => by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * S)).1 (min_le_right (1 / (2 * (1 + K) * (K + 2))) (1 / (3 * S)))
    rw [← hμ] at h1
    have h2 := (div_le_iff₀ (θ0 a)).1 (hS1 a l)
    calc 3 * μ * ‖_‖ ≤ 3 * μ * (S * θ a) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = μ * (3 * S) * θ a := by ring
      _ ≤ 1 * θ a := mul_le_mul_of_nonneg_right h1 (θ0 a).le
      _ = θ a := one_mul _
  obtain ⟨ε, e0, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((ratio_all H m0 m1).and (eventually_all.2 fun a => (H.dat.loc a).ratio' (ε := t₀ a * μ) (mul_pos (H.dat.loc a).pos m0)))
  refine ⟨ε, e0, fun ρ ρ0 y₁ y₂ h1 h2 p1 p2 y hy => ?_⟩
  have b1 := (hb y₁ (mem_ball_iff_norm.2 h1)).1
  have b2 := (hb y₂ (mem_ball_iff_norm.2 h2)).1
  have hyb : y ∈ Metric.ball (cv (ω i) : B → ℂ) ε := (convex_ball _ _).segment_subset (mem_ball_iff_norm.2 h1) (mem_ball_iff_norm.2 h2) hy
  obtain ⟨-, b3⟩ := hb y hyb
  obtain ⟨s, s', hs, hs', hss, rfl⟩ := hy
  have k1 : ∀ a (l : P a), ‖(t₀ a : ℂ) * pr M (simpleRoot l.1) (s • y₁ + s' • y₂) - (ρ : ℂ) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ ≤ μ * ‖(ρ : ℂ) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)‖ := fun a l => by
    have c1 := b1 a l
    have c2 := b2 a l
    rw [p1 a, map_smul, smul_eq_mul] at c1
    rw [p2 a, map_smul, smul_eq_mul] at c2
    set u := (ρ : ℂ) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a)
    have e : pr M (simpleRoot l.1) (s • y₁ + s' • y₂) = (s : ℂ) * pr M (simpleRoot l.1) y₁ + (s' : ℂ) * pr M (simpleRoot l.1) y₂ := by
      have : s • y₁ + s' • y₂ = (s : ℂ) • y₁ + (s' : ℂ) • y₂ := by funext k; simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e2 : (t₀ a : ℂ) * pr M (simpleRoot l.1) (s • y₁ + s' • y₂) - u = (s : ℂ) * ((t₀ a : ℂ) * pr M (simpleRoot l.1) y₁ - u) + (s' : ℂ) * ((t₀ a : ℂ) * pr M (simpleRoot l.1) y₂ - u) := by
      have h3 : (s : ℂ) + (s' : ℂ) = 1 := by exact_mod_cast hss
      rw [e]; linear_combination u * h3
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg hs']
    calc _ ≤ s * (μ * ‖u‖) + s' * (μ * ‖u‖) := add_le_add (mul_le_mul_of_nonneg_left c1 hs) (mul_le_mul_of_nonneg_left c2 hs')
      _ = (s + s') * (μ * ‖u‖) := by ring
      _ = _ := by rw [hss, one_mul]
  refine ⟨fun l hl => ?_, fun a => ⟨(ρ : ℂ)⁻¹ • p₀ a (s • y₁ + s' • y₂), hθ a _ fun l => ?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
    have c1 := hw a ⟨l, ha⟩
    refine st_num (H.dat.loc a).pos hK m0 m2 (k1 a ⟨l, ha⟩) ?_ ?_
    · rw [Complex.re_ofReal_mul]; exact mul_pos ρ0 c1.1
    · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ρ0, mul_left_comm]; exact mul_le_mul_of_nonneg_left c1.2 ρ0.le
  · have c1 := k1 a l
    have c2 := b3 a l
    have t0 := (H.dat.loc a).pos
    set β := pr (F13.restrictMatrix M (P a)) (simpleRoot l) (w₀ a) with hβ
    set A := pr M (simpleRoot l.1) (s • y₁ + s' • y₂)
    set Q := pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a (s • y₁ + s' • y₂))
    have nρ : ‖(ρ : ℂ) * β‖ = ρ * ‖β‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ0.le]
    rw [nρ] at c1
    have c3 : t₀ a * ‖A‖ ≤ (1 + μ) * (ρ * ‖β‖) := by
      have h4 := norm_add_le ((t₀ a : ℂ) * A - (ρ : ℂ) * β) ((ρ : ℂ) * β)
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg t0.le, nρ] at h4
      linarith
    have c4 : ‖Q - (ρ : ℂ) * β‖ ≤ 3 * μ * (ρ * ‖β‖) := by
      have h4 := norm_add_le (Q - (t₀ a : ℂ) * A) ((t₀ a : ℂ) * A - (ρ : ℂ) * β)
      rw [sub_add_sub_cancel] at h4
      have h5 : t₀ a * μ * ‖A‖ ≤ μ * ((1 + μ) * (ρ * ‖β‖)) := by
        calc t₀ a * μ * ‖A‖ = μ * (t₀ a * ‖A‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left c3 m0.le
      have h6 : 0 ≤ ρ * ‖β‖ := by positivity
      have h7 : μ * ((1 + μ) * (ρ * ‖β‖)) ≤ 2 * μ * (ρ * ‖β‖) := by
        have : μ * (1 + μ) ≤ 2 * μ := by nlinarith
        calc _ = μ * (1 + μ) * (ρ * ‖β‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this h6
      linarith
    have ρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ρ0.ne'
    have e : pr (F13.restrictMatrix M (P a)) (simpleRoot l) ((ρ : ℂ)⁻¹ • p₀ a (s • y₁ + s' • y₂)) - β = (ρ : ℂ)⁻¹ * (Q - (ρ : ℂ) * β) := by
      rw [map_smul, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ ρc]
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ρ0.le]
    refine le_trans ?_ (m3 a l)
    calc ρ⁻¹ * ‖Q - (ρ : ℂ) * β‖ ≤ ρ⁻¹ * (3 * μ * (ρ * ‖β‖)) := mul_le_mul_of_nonneg_left c4 (inv_nonneg.2 ρ0.le)
      _ = 3 * μ * ‖β‖ := by field_simp
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ρ0.ne'), one_smul]

end V

end SEEDU

end Part_SDI

section Part_SDJ

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

open VIII11M FLATCHARTS

open CLMAXI (rv rv_emb ev_iff)

open PERC (Joint jp)

open HOLM (FlatCo)

open TUBE (Lab)

open VTX (US fp URg tt)

open FUSSPL (IsPl Fw lv shk)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the factor of the flat coordinate at the node `l` -/
noncomputable def EE {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (σ : ℂ) (l : B) : ℂ := if χ.colour l = true then Complex.exp (-σ) else 1

section F

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem EE_ne (σ : ℂ) (l : B) : EE χ σ l ≠ 0 := by unfold EE; split_ifs <;> [exact Complex.exp_ne_zero _; exact one_ne_zero]

theorem EE_fam (σ : ℂ) (v : B → ℝ) (l : B) : EE χ σ l * FamS χ (v, σ) l = (v l : ℂ) := by
  unfold EE ODDPLAN.FamS; split_ifs
  · rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  · rw [one_mul]

/-- **THE FLAT COORDINATES AT THE FACET OF THE HUB ARE `E_l c_l q_l`** near a point of the belt (one irreducible group) -/
theorem fl_near (hm2 : 2 ≤ m) (hM : IsIrreducible M) (hst : ODDPLAN.IsSt cs χ st) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j)
    {x : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {σ : ℂ} (hσ : σ ∈ Strip m) {Φ : VC cs ≃ₜ VC cs} {J : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {xl : B → ℤ × B} (hA : Fct χ st m J y f A) (hE : Enu χ st m J xl)
    (flat : ∀ v ∈ Orth B, FlatCo cs χ st m J y A xl (Φ (x (v, σ)).1) fun l => (v l : ℂ))
    (per : ∀ e : Reg cs, (∃ w, FlatCo cs χ st m J y A xl (Φ e.1) w) → ∃ g, IsFramem cs χ m g e ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ w, FlatCo cs χ st m J y A xl (Φ e'.1) w → w = g (vc cs e'.1))
    {V : B → ℝ} (hV : V ∈ Orth B) (ht : vc cs (x (V, σ)).1 ∈ tube M) (hv : ∀ᶠ v in 𝓝 V, cq c q (vc cs (x (v, σ)).1) = FamS χ (v, σ)) :
    ∀ᶠ y₁ in 𝓝 (vc cs (x (V, σ)).1), ∃ w, FlatCo cs χ st m J y A xl (Φ ((vcH cs).symm y₁)) w ∧ (∀ l, 0 < (w l).re) ∧ ∀ l, w l = EE χ σ l * cq c q y₁ l := by
  have hm : 1 ≤ m := by omega
  have oS : IsOpen (Orth B ×ˢ Strip m) := RSTART.orth_open.prod (RSTART.strip_open m)
  have ax : ContinuousAt x (V, σ) := hx.at oS ⟨hV, hσ⟩
  have cp : ContinuousAt (fun v : B → ℝ => (v, σ)) V := by fun_prop
  have ax' : ContinuousAt (fun v : B → ℝ => x (v, σ)) V := ContinuousAt.comp (g := x) (f := fun v : B → ℝ => (v, σ)) ax cp
  obtain ⟨g, g1, g2⟩ := per (x (V, σ)) ⟨_, flat V hV⟩
  have h1 : ∀ᶠ v : B → ℝ in 𝓝 V, g (vc cs (x (v, σ)).1) = fun l => (v l : ℂ) := by
    filter_upwards [ax'.eventually g2, RSTART.orth_open.mem_nhds hV] with v a b
    exact (a _ (flat v b)).symm
  have gv : ∀ᶠ v in 𝓝 V, GG (EE χ σ) c q (vc cs (x (v, σ)).1) = fun l => (v l : ℂ) := by
    filter_upwards [hv] with v h
    funext l; unfold GG; rw [h]; exact EE_fam σ v l
  have sp : Sp (fun v : B → ℝ => fun l => (v l : ℂ)) V := by
    have := ENDSEC.sp_diag χ (D := fun _ : B => 1) (fun _ => one_ne_zero) V
    simpa using this
  have h2 := JOINM.fr_uniq (x := fun v : B → ℝ => x (v, σ)) (q := fun v : B → ℝ => fun l => (v l : ℂ)) (p := V) hM ax' sp ⟨g1, h1⟩ ⟨GG_frame hm hM hω hq hc (EE_ne (χ := χ) σ) ht, gv⟩
  have h3 := LIFTM.star_near hM χ hst hm2 hA hE (flat V hV) fun l => by rw [Complex.ofReal_re]; exact hV l
  have h4 : ∀ᶠ e' : Reg cs in 𝓝 (x (V, σ)), ∃ w', FlatCo cs χ st m J y A xl (Φ e'.1) w' ∧ ∀ l, 0 < (w' l).re := (Φ.continuous.comp continuous_subtype_val).continuousAt.eventually h3
  have h5 : ∀ᶠ e' : Reg cs in 𝓝 (x (V, σ)), g (rv cs e') = GG (EE χ σ) c q (rv cs e') := (ev_iff (p := fun z => g z = GG (EE χ σ) c q z)).2 h2
  refine (ev_iff (p := fun y₁ => ∃ w, FlatCo cs χ st m J y A xl (Φ ((vcH cs).symm y₁)) w ∧ (∀ l, 0 < (w l).re) ∧ ∀ l, w l = EE χ σ l * cq c q y₁ l)).1 ?_
  filter_upwards [h4, h5, g2] with e' ⟨w, a1, a2⟩ a3 a4
  refine ⟨w, by rw [show (vcH cs).symm (rv cs e') = e'.1 from VTX.symm_vc _]; exact a1, a2, fun l => ?_⟩
  rw [a4 w a1]; exact congrFun a3 l

end F

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}

theorem C_im {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} {cs' : CoxeterSystem M' W'} (hM : IsIrreducible M') (χ' : Bicolouring cs') (ci : ℝ) {C : ℂ} {b : Bool} (hC : C = ((-Real.log ci : ℝ) : ℂ) + ctr m b) : |C.im / kap χ' m| < Real.pi := by
  rw [show C = ((-Real.log ci : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * ctr m b by rw [hC, Complex.ofReal_one, one_mul]]
  exact (im_lt hM χ' m _ _ _ (by simp)).trans (by linarith [Real.pi_pos])

/-- the values at a point `λ(C) y`, `y` near `ω_i` in a sector -/
theorem tw_val (H : VV cs χ m i P ω q c ω' q' c' t₀ p₀) {C : ℂ} {ci : ℝ} {b : Bool} (hC : C = ((-Real.log ci : ℝ) : ℂ) + ctr m b) {y : B → ℂ} (h1 : y ∈ tube M) (h2 : lam χ m C • y ∈ tube M) (a : Fin r) (h3 : p₀ a y ∈ tube (F13.restrictMatrix M (P a)))
    (h4 : lam (pchi χ (P a)) m C • p₀ a y ∈ tube (F13.restrictMatrix M (P a))) (l : P a) (h5 : (c l.1 : ℂ) * q l.1 y = (c' a l : ℂ) * q' a l (p₀ a y)) :
    (c l.1 : ℂ) * q l.1 (lam χ m C • y) = (c' a l : ℂ) * q' a l (lam (pchi χ (P a)) m C • p₀ a y) := by
  rw [hom_tube (fun y hy => (H.dat.edge.1 l.1).1 y hy) h1 h2 (C_im H.dat.irr χ ci hC), hom_tube (fun y hy => ((H.dat.edge' a).1 l).1 y hy) h3 h4 (C_im (H.dat.comps.irr a) (pchi χ (P a)) ci hC), mul_left_comm, h5, mul_left_comm]

end V

section Z

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

/-- `Φ(0) = 0` -/
theorem fp_zero (hP : Comps M {i} P) (hm2 : 2 ≤ m) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hS : VTX.Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) :
    fp cs Φ 0 = 0 := by
  have h1 : Tendsto (fun s : ℝ => fp cs Φ (TAUG.pw χ m P u s)) atBot (𝓝 (fp cs Φ 0)) := ((REGKSEAM.fp_cont hP).tendsto 0).comp (TAUG.pwL u)
  have h2 : Tendsto (fun s : ℝ => fp cs Φ (TAUG.pw χ m P u s)) atBot (𝓝 ((0 : ℝ) • fp cs Φ u)) := by
    refine (Real.tendsto_exp_atBot.smul_const (fp cs Φ u)).congr fun s => ?_
    exact (TAUG.pwF hP hm2 hs hS hur s).symm
  rw [zero_smul] at h2
  exact tendsto_nhds_unique h1 h2

/-- `t_A(Φ(u)) → 0` for `u → 0` -/
theorem tt_lim (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 2 ≤ m) (hst : ODDPLAN.IsSt cs χ st) (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ} (hF : LINKM.FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
    {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hS : VTX.Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) :
    Tendsto (fun u => tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u)) (𝓝 0) (𝓝 0) := by
  obtain ⟨-, -, -, -, h1, -⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
  obtain ⟨h2, h3⟩ := h1 A
  have h4 : Tendsto (fun u => tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u)) (𝓝 0) (𝓝 (tt hM χ hm2 hst hP hs κ τ A (fp cs Φ 0))) := (h2.comp (REGKSEAM.fp_cont hP)).tendsto 0
  rw [fp_zero hP hm2 hs hS hur] at h4
  rw [show tt hM χ hm2 hst hP hs κ τ A 0 = 0 from h3] at h4
  exact h4

end Z

end SEEDU

end Part_SDJ

section Part_SDK

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace SEEDU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism IsFramem)

open CLORTH (PP)

open OBEDGE (tube)

open VROT (lam turn)

open RSTART (kap SecA KK ctr sgc)

open FUSSLINK (em pcs pchi Comps)

open VEDGE (Dat Sec SecO IsLoc)

open CLSOL (RR)

open OBEDGE (re2c prR oCh cCh pr_re2c)

open ODDPLAN (Orth Strip FamS)

open JOINM (LO)

open CLBASE (Sp)

attribute [local instance] FUSSLINK.setFin

open VIII11M FLATCHARTS

open CLMAXI (rv rv_emb ev_iff)

open PERC (Joint jp)

open HOLM (FlatCo)

open TUBE (Lab)

open VTX (US fp URg tt)

open FUSSPL (IsPl Fw lv shk)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

open RSTART (Good UNIT_END UNIT_KAP DV BD bs ang UU IsG0 HUB UNIT_SEED UNIT_LAB2)

open VTX

section V

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}

/-- the points of the hub are scaled together -/
theorem UU_scale (hP : Comps M {i} P) (hm : 1 ≤ m) {st : B → B} {s' : ∀ a, P a → P a} {R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)} {b : Bool} {Hb' : ∀ a, Set (ℤ × P a) → (ℤ × P a → ℂ) → Orb (pcs cs (P a))} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ} {d' : ∀ a, P a → P a → ℝ}
    {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} (D : ∀ a, BD (pcs cs (P a)) (pchi χ (P a)) (s' a) m (R' a) (Hb' a) b (ω' a) (q' a) (c' a) (d' a) (x' a)) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a)) {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    UU (cs := cs) m b x' (vs χ m v ρ) s = (ρ : ℂ) • UU (cs := cs) m b x' v s := funext fun a => x_scale (hP.irr a) hm (D a) (hv a) hρ hs

/-- for small `ρ` the whole segment is in a given neighbourhood of `0` -/
theorem UU_small {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} (hx : ∀ a, ContinuousOn (x' a) (Orth (P a) ×ˢ Strip m)) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a)) (b : Bool) {O : Set (US P)} (hO : O ∈ 𝓝 0) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1, ((ρ : ℝ) : ℂ) • UU (cs := cs) m b x' v s ∈ O := by
  refine nhdsWithin_le_nhds (isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_)
  have h1 : ContinuousAt (fun s => UU (cs := cs) m b x' v s) s := continuousAt_pi.2 fun a => by
    have oS : IsOpen (Orth (P a) ×ˢ Strip m) := RSTART.orth_open.prod (RSTART.strip_open m)
    have h2 : ContinuousAt (x' a) (v a, (s : ℂ) * sgc m b) := (hx a).continuousAt (oS.mem_nhds ⟨hv a, sgc_strip m b hs⟩)
    have h3 : ContinuousAt (fun s : ℝ => (v a, (s : ℂ) * sgc m b)) s := (by fun_prop : Continuous fun s : ℝ => (v a, (s : ℂ) * sgc m b)).continuousAt
    have h4 : ContinuousAt (fun s : ℝ => x' a (v a, (s : ℂ) * sgc m b)) s := ContinuousAt.comp (g := x' a) (f := fun s : ℝ => (v a, (s : ℂ) * sgc m b)) h2 h3
    have h5 : Continuous fun e : Reg (pcs cs (P a)) => vc (pcs cs (P a)) e.1 := (vcH (pcs cs (P a))).continuous.comp continuous_subtype_val
    exact h5.continuousAt.comp h4
  have h6 : Tendsto (fun e : ℝ × ℝ => ((e.1 : ℝ) : ℂ) • UU (cs := cs) m b x' v e.2) (𝓝 (0, s)) (𝓝 (((0 : ℝ) : ℂ) • UU (cs := cs) m b x' v s)) :=
    (Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).smul (ContinuousAt.comp (g := fun s => UU (cs := cs) m b x' v s) (f := Prod.snd) h1 continuousAt_snd)
  rw [Complex.ofReal_zero, zero_smul] at h6
  exact h6.eventually hO

end V

theorem seed_core (hE : UNIT_END) (hK : UNIT_KAP) (hL2 : UNIT_LAB2) (hX : RSTART.UNIT_XI) : UNIT_SEED := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ k hk0
  obtain ⟨O, hO, hform⟩ := hk0
  have hm1 : 1 ≤ m := hm.pos
  have VH := vv_of D
  have hω := D.bd.wt
  have hq := D.bd.edge
  have hK0 := RSTART.KK_pos m
  have hJE : Enu χ st m (Joint χ st m (bs (χ.colour i)) ∅) (jp χ (bs (χ.colour i)) ∅) := ODDEND.jp_enu hM χ hm1 hst _ _
  have hJi : jp χ (bs (χ.colour i)) ∅ i = LINKM.va χ i := by
    cases hc : χ.colour i
    · rw [RSTART.jp_f (χ := χ) _ hc]; unfold LINKM.va; simp [hc]
    · rw [RSTART.jp_t (χ := χ) _ hc]; unfold LINKM.va; simp [hc]
  have U' : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A (jp χ (bs (χ.colour i)) ∅) i := ⟨U.fct', U.flat, U.star, U.fct, hJE, U.vec, hJi⟩
  have hLAB := hL2 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A _ i U'
  have hXI := hX B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ
  choose v hv hgn using fun a => ex_good hE (hP.irr a) hm (hs a) (hS.real a) (D.bd' a)
  have hg : ∀ a (φ : ℝ), 0 ≤ φ → φ ≤ mx (pchi χ (P a)) m (χ.colour i) → Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) φ (q' a) (c' a) (x' a) (v a) := fun a => (hgn a).self_of_nhds
  have hvs : ∀ ρ a, vs χ m v ρ a ∈ Orth (P a) := fun ρ a l => mul_pos (Real.exp_pos _) (hv a l)
  have hgs : ∀ ρ a, ∀ᶠ w in 𝓝 (vs χ m v ρ a), ∀ φ : ℝ, 0 ≤ φ → φ ≤ mx (pchi χ (P a)) m (χ.colour i) → Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) φ (q' a) (c' a) (x' a) w := fun ρ a => good_smul (hP.irr a) hm1 (D.bd' a) (hgn a) _
  have hang : ∀ a, 0 ≤ ang χ m i (P a) ∧ ang χ m i (P a) ≤ mx (pchi χ (P a)) m (χ.colour i) := fun a => by
    have h1 : kap (pchi χ (P a)) m ≤ kap χ m := by
      have h2 : ((pchi χ (P a)).order : ℝ) ≤ χ.order := by exact_mod_cast hK B W M cs hM χ i r P hP a
      unfold RSTART.kap
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have k1 := kap_pos (pchi χ (P a)) m
    have k2 := kap_pos χ m
    have p0 := Real.pi_pos
    unfold RSTART.ang mx; split_ifs
    · have h3 : 1 / kap χ m ≤ 1 / kap (pchi χ (P a)) m := one_div_le_one_div_of_le k1 h1
      have h4 : 0 ≤ Real.pi * m / 2 := by positivity
      refine ⟨mul_nonneg h4 (by linarith), ?_⟩
      rw [div_eq_mul_one_div (Real.pi * m / 2) (kap (pchi χ (P a)) m)]
      exact mul_le_mul_of_nonneg_left (by have := (one_div_pos.2 k2).le; linarith) h4
    · exact ⟨le_rfl, le_rfl⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set b := χ.colour i with hbd
  set u₀ : US P := UU (cs := cs) m b x' v 1 with hu₀
  have hu0r : URg cs u₀ := SECTU.uu_reg m b x' v 1
  have hUs : ∀ {ρ : ℝ}, 0 < ρ → ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → UU (cs := cs) m b x' (vs χ m v ρ) s = (ρ : ℂ) • UU (cs := cs) m b x' v s := fun h1 _ h2 => UU_scale (st := st) hP hm1 D.bd' hv h1 h2
  have hσ : ((1 : ℝ) : ℂ) * sgc m b = sgc m b := by rw [Complex.ofReal_one, one_mul]
  have lu : Tendsto (fun ρ : ℝ => ((ρ : ℝ) : ℂ) • u₀) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => ((ρ : ℝ) : ℂ) • u₀) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • u₀)) := (by fun_prop : Continuous fun ρ : ℝ => ((ρ : ℝ) : ℂ) • u₀).tendsto 0
    rw [Complex.ofReal_zero, zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
  have cξ : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have lξ : Tendsto (fun ρ : ℝ => ξ (((ρ : ℝ) : ℂ) • u₀)) (𝓝[>] 0) (𝓝 z) := cξ.comp lu
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hsec : ∀ ρ : ℝ, 0 < ρ → ∀ a, (((ρ : ℝ) : ℂ) • u₀) a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) ∧ Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) • (((ρ : ℝ) : ℂ) • u₀) a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) := fun ρ ρ0 a => by
    rw [hu₀, ← hUs ρ0 i1]
    obtain ⟨h1, h2, -⟩ := ((hgs ρ a).self_of_nhds _ (hang a).1 (hang a).2).2 1 i1
    exact ⟨h1, h2⟩
  have hT : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ξ (((ρ : ℝ) : ℂ) • u₀) ∈ tube M := by
    filter_upwards [lu.eventually hXI, hpos] with ρ h1 h2 using (h1 (hsec ρ h2)).1
  have g0E : ∀ y, RSTART.g0 m b (c i) (q i) y = GG (EE χ (sgc m b)) c q y i := fun y => by
    unfold RSTART.g0 GG EE cq
    cases hc : χ.colour i
    · have : b = false := by rw [hbd, hc]
      rw [this]; simp [RSTART.ctr]
    · have : b = true := by rw [hbd, hc]
      rw [this]; simp [RSTART.ctr, RSTART.sgc]
  have g0val : Tendsto (RSTART.g0 m b (c i) (q i)) (𝓝[tube M] z) (𝓝 1) := by
    have h1 := D.val.const_mul (Complex.exp (-RSTART.ctr m b))
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at h1; exact h1
  have g0ξ : Tendsto (fun ρ : ℝ => RSTART.g0 m b (c i) (q i) (ξ (((ρ : ℝ) : ℂ) • u₀))) (𝓝[>] 0) (𝓝 1) := g0val.comp (tendsto_nhdsWithin_iff.2 ⟨lξ, hT⟩)
  have hfm : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ u' in 𝓝 (((ρ : ℝ) : ℂ) • u₀), k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = RSTART.g0 m b (c i) (q i) (ξ u') := by
    filter_upwards [UU_small (cs := cs) (fun a => (D.bd' a).lift.1) hv b hO, hpos] with ρ h1 h2
    have h3 := hform (vs χ m v ρ) (fun a => (hgs ρ a).self_of_nhds _ (hang a).1 (hang a).2) fun s hs => by rw [hUs h2 hs]; exact h1 s hs
    rw [hUs h2 i1] at h3; exact h3
  refine ⟨⟨u₀, fun s h1 _ => SECTU.urg_smul hu0r (Complex.ofReal_ne_zero.2 h1.ne'), ?_⟩, fun N hN => ?_⟩
  · have h1 := ((Complex.continuous_ofReal.tendsto 0).comp ((tt_lim hM χ hm2 hst hP hs hF hW hS hu0r A).comp lu)).const_mul Complex.I
    have h2 := g0ξ.sub h1
    rw [Complex.ofReal_zero, mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hfm] with ρ h3
    rw [← h3.self_of_nhds]; simp only [Function.comp]; ring
  · have hE0 := EE_ne (χ := χ) (sgc m b)
    have hC' : C = ((-Real.log (c i) : ℝ) : ℂ) + ctr m b := D.hC
    have hDC : Ds cs (c i) m b 1 = -C := by unfold Ds; rw [hC']; push_cast; ring
    let w₀ : ∀ a, P a → ℂ := fun a => lam (pchi χ (P a)) m (-C) • u₀ a
    have hu0t : ∀ a, u₀ a ∈ tube (F13.restrictMatrix M (P a)) := fun a l => (((hg a 0 le_rfl (mx_nn _ _ _)).2 1 i1).1 l).1
    have hw₀ : ∀ a, w₀ a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) := fun a => by
      obtain ⟨t', t0, ht⟩ := lam_dir (pchi χ (P a)) cs (c i) m b 1
      rw [hDC, one_mul] at ht
      obtain ⟨-, h2, -⟩ := (hg a _ (mx_nn (pchi χ (P a)) m b) le_rfl).2 1 i1
      show lam (pchi χ (P a)) m (-C) • u₀ a ∈ _
      rw [ht, mul_smul]; exact RSTART.secA_smul t0 h2
    let As : ∀ a, Set (P a → ℂ) := fun a => {w | lam (pchi χ (P a)) m C • w ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, 0 < (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l (lam (pchi χ (P a)) m C • w))).re}
    have hAs : ∀ a, As a ∈ 𝓝 (w₀ a) := fun a => by
      have e1 : lam (pchi χ (P a)) m C • w₀ a = u₀ a := VROT.lam_c _ _
      have c1 : ContinuousAt (fun w : P a → ℂ => lam (pchi χ (P a)) m C • w) (w₀ a) := (continuous_const_smul _).continuousAt
      have c2 : ∀ᶠ w in 𝓝 (u₀ a), w ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, 0 < (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l w)).re := by
        refine Filter.Eventually.and (tube_open.mem_nhds (hu0t a)) (eventually_all.2 fun l => ?_)
        have h1 : ContinuousAt (fun w => (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l w)).re) (u₀ a) := Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (continuousAt_const.mul (((D.bd' a).edge.1 l).1 _ (hu0t a)).1.continuousAt))
        refine h1.eventually (lt_mem_nhds ?_)
        have h2 := ((hg a 0 le_rfl (mx_nn _ _ _)).2 1 i1).2.2 l
        show 0 < (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l (vc (pcs cs (P a)) (x' a (v a, ((1 : ℝ) : ℂ) * sgc m b)).1))).re
        rw [h2, hσ]
        have h3 : EE χ (sgc m b) l.1 * FamS (pchi χ (P a)) (v a, sgc m b) l = (v a l : ℂ) := EE_fam (χ := pchi χ (P a)) (sgc m b) (v a) l
        rw [h3, Complex.ofReal_re]; exact hv a l
      have c3 := c1.tendsto
      rw [e1] at c3
      exact c3.eventually c2
    obtain ⟨ε₁, e1, hseg⟩ := seg_fib VH hK0.le hw₀ hAs
    have hzl : Tendsto (fun η : B → ℂ => lam χ m C • η) (𝓝 (cv (ω i))) (𝓝 z) := by rw [D.hz]; exact (continuous_const_smul _).tendsto _
    have n1 : ∀ᶠ Y in 𝓝 z, Y ∈ tube M → 0 < (GG (EE χ (sgc m b)) c q Y i).re := by
      have h1 : ∀ᶠ Y in 𝓝[tube M] z, 0 < (RSTART.g0 m b (c i) (q i) Y).re := (Complex.continuous_re.continuousAt.tendsto.comp g0val).eventually (lt_mem_nhds (by simp))
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with Y h2 h3
      rw [← g0E]; exact h2 h3
    have n2 := SECTU.tube_of D.dat D.hp D.hC D.hz hK0.le
    have n3 : ∀ᶠ Y in 𝓝 z, ∀ a, AnalyticAt ℂ (p a) Y := eventually_all.2 fun a => (hLo.loc a).an.eventually_analyticAt
    obtain ⟨ε₂, e2, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hzl.eventually (n1.and (n2.and n3))).and (VH.fr (KK m + 2)))
    have lη : Tendsto (fun ρ : ℝ => lam χ m (-C) • ξ (((ρ : ℝ) : ℂ) • u₀)) (𝓝[>] 0) (𝓝 (cv (ω i))) := by
      have h1 := lξ.const_smul (lam χ m (-C))
      rwa [D.hz, VROT.lam_c'] at h1
    have r1 := path hK D hv hg (lt_min e1 e2)
    have r2 := lη.eventually (Metric.ball_mem_nhds _ (lt_min e1 e2))
    have r3 := lu.eventually hN
    have r4 := lu.eventually hξ.sec
    obtain ⟨ρ, ρ0, q1, q2, q3, q4, q5, q6⟩ := (hpos.and (r1.and (r2.and (r3.and (r4.and (hT.and hfm)))))).exists
    set u : US P := ((ρ : ℝ) : ℂ) • u₀ with hu
    have huU : ∀ a, u a = vc (pcs cs (P a)) (x' a (vs χ m v ρ a, sgc m b)).1 := fun a => by
      have h1 := congrFun (hUs ρ0 i1) a
      rw [hu, hu₀, ← h1]; show vc (pcs cs (P a)) (x' a (vs χ m v ρ a, ((1 : ℝ) : ℂ) * sgc m b)).1 = _; rw [hσ]
    obtain ⟨V, hVi, hVa⟩ := glue hP (vs χ m v ρ)
    have hV : V ∈ Orth B := glue_orth hP (hvs ρ) hVi hVa
    obtain ⟨s1, s2, s3⟩ := q1 V hVi hVa 1 i1
    rw [hσ] at s3
    set X₁ := vc cs (x (V, sgc m b)).1 with hX₁
    set η₁ := Yp χ m i c x V 1 with hη₁
    have hη1 : η₁ = lam χ m (-C) • X₁ := by rw [hη₁]; unfold Yp; rw [← hbd, hDC, hσ]
    have hXη : X₁ = lam χ m C • η₁ := by rw [hη1, VROT.lam_c]
    set X₂ := ξ u with hX₂
    set η₂ := lam χ m (-C) • X₂ with hη₂
    have hXη2 : X₂ = lam χ m C • η₂ := by rw [hη₂, VROT.lam_c]
    have s1' := lt_min_iff.1 s1
    have q2' := lt_min_iff.1 (mem_ball_iff_norm.1 q2)
    have pp : ∀ a η, p a (lam χ m C • η) = lam (pchi χ (P a)) m C • p₀ a η := fun a η => by
      rw [D.hp]; show lam (pchi χ (P a)) m C • p₀ a (lam χ m (-C) • lam χ m C • η) = _; rw [VROT.lam_c']
    have t1 : ∀ a, p₀ a η₁ = ((ρ : ℝ) : ℂ) • w₀ a := fun a => by
      rw [s2 a]; unfold Wp
      have h1 : (fun l : P a => V l.1) = vs χ m v ρ a := funext (hVa a)
      rw [h1, ← hbd, hDC, hσ, ← huU a, hu]; show lam (pchi χ (P a)) m (-C) • ((ρ : ℝ) : ℂ) • u₀ a = ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m (-C) • u₀ a; exact smul_comm _ _ _
    have t2 : ∀ a, p₀ a η₂ = ((ρ : ℝ) : ℂ) • w₀ a := fun a => by
      have h1 := q4 a
      rw [hXη2, pp a] at h1
      have h2 := congrArg (fun w => lam (pchi χ (P a)) m (-C) • w) h1
      rw [VROT.lam_c'] at h2
      rw [h2, hu]; show lam (pchi χ (P a)) m (-C) • ((ρ : ℝ) : ℂ) • u₀ a = ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m (-C) • u₀ a; exact smul_comm _ _ _
    have hseg' := hseg ρ ρ0 η₁ η₂ s1'.1 q2'.1 t1 t2
    have px1 : ∀ a, p a X₁ = u a := fun a => by
      rw [hXη, pp a, t1 a, smul_comm]; show ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m C • lam (pchi χ (P a)) m (-C) • u₀ a = _; rw [VROT.lam_c]; rfl
    have hX1t : X₁ ∈ tube M := by
      have h1 := ((hb η₁ (mem_ball_iff_norm.2 s1'.2)).1).2.1
      rw [← hXη] at h1
      refine h1 fun a l => ?_
      have h2 := (hsec ρ ρ0 a).2 l
      rw [px1 a]; rw [map_smul, smul_eq_mul] at h2; exact h2
    have hin : ∀ η ∈ segment ℝ η₁ η₂, η ∈ Metric.ball (cv (ω i) : B → ℂ) ε₂ := fun η hη => (convex_ball _ _).segment_subset (mem_ball_iff_norm.2 s1'.2) (mem_ball_iff_norm.2 q2'.2) hη
    have hsc : ∀ {η : B → ℂ}, η ∈ Sec M i (KK m + 1) → η ∈ SecO M i (KK m + 2) := fun h l hl => ⟨(h l hl).1, by have h1 := (h l hl).1; have h2 := (h l hl).2; nlinarith⟩
    have hvalY : ∀ η ∈ segment ℝ η₁ η₂, lam χ m C • η ∈ tube M → ∀ a (l : P a), 0 < (GG (EE χ (sgc m b)) c q (lam χ m C • η) l.1).re := fun η hη ht a l => by
      obtain ⟨h1, h2⟩ := hseg' η hη
      obtain ⟨w, hw, h3⟩ := h2 a
      obtain ⟨h4, h5⟩ := (hb η (hin η hη)).2 (VEDGE.secO_sec (hsc h1))
      obtain ⟨h6, h7⟩ := h5 a
      have h8 : lam (pchi χ (P a)) m C • p₀ a η = ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m C • w := by rw [h3]; exact smul_comm _ _ _
      have h9 := tw_val VH hC' h4 ht a h6 (by rw [h8]; exact tube_smul hw.1 ρ0) l (h7 l)
      have h10 := hom_pos (fun z hz => ((D.bd' a).edge.1 l).1 z hz) ρ0 hw.1
      show 0 < (EE χ (sgc m b) l.1 * ((c l.1 : ℂ) * q l.1 (lam χ m C • η))).re
      rw [h9, h8, h10, mul_left_comm (c' a l : ℂ), mul_left_comm, Complex.re_ofReal_mul]
      exact mul_pos (Real.exp_pos _) (hw.2 l)
    have hsegY : ∀ Y ∈ segment ℝ X₁ X₂, Y ∈ tube M ∧ GG (EE χ (sgc m b)) c q Y ∈ ODDEND.RP B := fun Y hY => by
      have hYt : Y ∈ tube M := OBEDGE.convex_tube.segment_subset hX1t q5 hY
      obtain ⟨s, s'', a1, a2, a3, rfl⟩ := hY
      have e : s • X₁ + s'' • X₂ = lam χ m C • (s • η₁ + s'' • η₂) := by
        rw [smul_add, smul_comm (lam χ m C) s, smul_comm (lam χ m C) s'', ← hXη, ← hXη2]
      have hη : s • η₁ + s'' • η₂ ∈ segment ℝ η₁ η₂ := ⟨s, s'', a1, a2, a3, rfl⟩
      refine ⟨hYt, fun l => ?_⟩
      rw [e] at hYt ⊢
      by_cases hl : l = i
      · rw [hl]; exact (hb _ (hin _ hη)).1.1 hYt
      · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
        exact hvalY _ hη hYt a ⟨l, ha⟩
    obtain ⟨ff, hff, hbelt⟩ := H.tube (bs b)
    have hfx : ∀ v ∈ Orth B, ff (fun l => (v l : ℂ)) = oc cs (x (v, sgc m b)) := fun v hv => by
      obtain ⟨w, w1, w2, w3⟩ := LIFTM.lab_of hM χ hst (PERC.joint_cl hM χ hm1 hst (bs b) ∅) hJE fun l => (v l : ℂ)
      have h1 := hbelt w w1 fun a ha => by
        obtain ⟨l, hl⟩ := w3 a ha
        rw [hl, Complex.ofReal_re]; exact hv l
      have h2 : (fun l => w (jp χ (bs b) ∅ l)) = fun l => (v l : ℂ) := funext w2
      rw [h2] at h1
      rw [← h1]
      refine D.bd.anc v hv w w1 (fun j hj => ?_) fun j hj => ?_
      · have := w2 j; rwa [RSTART.jp_f (χ := χ) _ hj] at this
      · have := w2 j; rwa [RSTART.jp_t (χ := χ) _ hj] at this
    have hσs : sgc m b ∈ Strip m := by have := sgc_strip m b i1; rwa [hσ] at this
    have Q1 : Ql cs ff (EE χ (sgc m b)) c q X₁ := ql_start hm1 hM hω hq D.bd.pos hE0 hff D.bd.lift hV hσs (EE_fam (sgc m b)) hX1t s3 hfx
    have Q2 : Ql cs ff (EE χ (sgc m b)) c q X₂ := ql_seg hm1 hM hω hq D.bd.pos hE0 hff hsegY Q1
    have hη2s : η₂ ∈ segment ℝ η₁ η₂ := right_mem_segment ℝ _ _
    have cp2 : ∀ a, ContinuousAt (p a) X₂ := fun a => by
      have := (hb η₂ (hin _ hη2s)).1.2.2 a
      rw [← hXη2] at this; exact this.continuousAt
    have hut : ∀ a, u a ∈ tube (F13.restrictMatrix M (P a)) := fun a l => ((hsec ρ ρ0 a).1 l).1
    have hval : ∀ᶠ X in 𝓝 X₂, ∀ a (l : P a), (c l.1 : ℂ) * q l.1 X = (c' a l : ℂ) * q' a l (p a X) := by
      have h1 : Tendsto (fun X => lam χ m (-C) • X) (𝓝 X₂) (𝓝 η₂) := (continuous_const_smul _).tendsto _
      have h2 : ∀ᶠ X in 𝓝 X₂, ∀ a, p a X ∈ tube (F13.restrictMatrix M (P a)) := eventually_all.2 fun a => (cp2 a).eventually (tube_open.mem_nhds (by rw [q4 a]; exact hut a))
      filter_upwards [h1.eventually (Metric.isOpen_ball.mem_nhds (hin _ hη2s)), h1.eventually ((VEDGE.secO_open _).mem_nhds (hsc (hseg' _ hη2s).1)), h2, tube_open.mem_nhds q5] with X a1 a2 a3 a4 a l
      obtain ⟨h4, h5⟩ := (hb _ a1).2 (VEDGE.secO_sec a2)
      obtain ⟨h6, h7⟩ := h5 a
      have e3 : lam χ m C • lam χ m (-C) • X = X := VROT.lam_c _ _
      have e4 : p a X = lam (pchi χ (P a)) m C • p₀ a (lam χ m (-C) • X) := by rw [← pp a, e3]
      have := tw_val VH hC' h4 (by rw [e3]; exact a4) a h6 (by rw [← e4]; exact a3 a) l (h7 l)
      rwa [e3, ← e4] at this
    have hflc : ∀ᶠ X in 𝓝 X₂, ∀ a, ∃ w' : P a → ℂ, FlatCo (pcs cs (P a)) (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs b) ∅) (y' a) (A' a) (jp (pchi χ (P a)) (bs b) ∅) (Φ a ((vcH (pcs cs (P a))).symm (p a X))) w' ∧ (∀ l, 0 < (w' l).re) ∧
        ∀ l, w' l = EE (pchi χ (P a)) (sgc m b) l * cq (c' a) (q' a) (p a X) l := eventually_all.2 fun a => by
      have h1 := fl_near hm2 (hP.irr a) (hs a) (D.bd' a).wt (D.bd' a).edge (D.bd' a).pos (D.bd' a).lift hσs (U.fct' a) (ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) hm1 (hs a) _ _) (U.flat a)
        (fun e he => by
          obtain ⟨g, g1, -, g2⟩ := hS.perR a e _ _ _ _ _ (U.fct' a) (ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) hm1 (hs a) _ _) he
          exact ⟨g, g1, g2⟩) (hvs ρ a) (by rw [← huU a]; exact hut a) (by
          filter_upwards [hgs ρ a] with w hw
          have := ((hw 0 le_rfl (mx_nn _ _ _)).2 1 i1).2.2
          rw [hσ] at this; exact funext this)
      rw [← huU a, ← q4 a] at h1
      exact (cp2 a).eventually h1
    obtain ⟨x₀, hx₀⟩ := reg_of_tube hM χ q5
    have hAtL := (hLAB u (fun a l => (vs χ m v ρ a l : ℂ)) (fun a => by rw [huU a, VTX.symm_vc]; exact U.flat a _ (hvs ρ a)) fun a l => by rw [Complex.ofReal_re]; exact hvs ρ a l).1
    have g0pos : ∀ᶠ X in 𝓝 X₂, 0 < (RSTART.g0 m b (c i) (q i) X).re := by
      have h1 : 0 < (GG (EE χ (sgc m b)) c q X₂ i).re := (hsegY X₂ (right_mem_segment ℝ _ _)).2 i
      have h2 : ContinuousAt (fun X => (GG (EE χ (sgc m b)) c q X i).re) X₂ := Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp (GG_an hm1 hM hω hq D.bd.pos hE0 q5).continuousAt)
      filter_upwards [h2.eventually (lt_mem_nhds h1)] with X h3
      rw [g0E]; exact h3
    refine ⟨u, q3, x₀, hx₀, y, f, A, jp χ (bs b) ∅, i, U.fct, hJE, U.vec, hJi, hAtL, RSTART.g0 m b (c i) (q i), SECTU.g0_mem D.bd hm (by rw [hx₀]; exact q5), q6, ?_⟩
    filter_upwards [Q2, hval, hflc, g0pos] with X a1 a2 a3 a4 e w hpz hw hwj
    choose w' b1 b2 b3 using a3
    have h1 := (hLAB (fun a => p a X) w' b1 b2).2 e w hpz hw (by rw [hwj]; exact a4)
    have hwG : ∀ l, w l = GG (EE χ (sgc m b)) c q X l := fun l => by
      by_cases hl : l = i
      · rw [hl, hwj, g0E]
      · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
        rw [show w l = w' a ⟨l, ha⟩ from h1 a ⟨l, ha⟩ l rfl, b3 a]
        show EE χ (sgc m b) l * ((c' a ⟨l, ha⟩ : ℂ) * q' a ⟨l, ha⟩ (p a X)) = EE χ (sgc m b) l * ((c l : ℂ) * q l X)
        rw [← a2 a ⟨l, ha⟩]
    have hwpos : ∀ l, 0 < (w l).re := fun l => by
      by_cases hl : l = i
      · rw [hl, hwj]; exact a4
      · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
        rw [show w l = w' a ⟨l, ha⟩ from h1 a ⟨l, ha⟩ l rfl]; exact b2 a _
    refine ⟨hwpos, fun Q hQ hQw h => ?_⟩
    have h2 := hbelt Q hQ fun a ha => by
      obtain ⟨l, hl, -⟩ := hJE.2 a ha
      rw [TUBE.lab_SL hM χ hst (PERC.joint_cl hM χ hm1 hst (bs b) ∅).1 hQ (hJE.1 l) hl, hQw]; exact hwpos l
    rw [h2]
    have h3 : (fun l => Q (jp χ (bs b) ∅ l)) = GG (EE χ (sgc m b)) c q X := funext fun l => by rw [hQw, hwG]
    rw [h3]
    exact a1 ⟨_, h⟩ ((vcH cs).apply_symm_apply X)

end SEEDU

end Part_SDK

theorem SEEDU.unitProof_SEED : RSTART.UNIT_SEED := SEEDU.seed_core ENDSEC.unitProof_END KAPU.unitProof_KAP RSTART.unitProof_LAB2 RSTART.unitProof_XI
