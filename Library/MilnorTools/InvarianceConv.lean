/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameSmul
public import Library.MilnorTools.FrameUniq
public import Library.MilnorTools.TframeNear

@[expose] public section

/-!
# The ray lemma: real points to which flat maps on tubes extend

HAND PROOF. `Φ_i` are flat maps on the tubes `P + i K_i`, `P` an open cone of real points, `K_i` open connected cones. A real point `r` is known (`Known`) if one flat map near `r` agrees with all `Φ_i` there; `E` is the set of the points of `P` that are not known.
(1) `step`, `invariance`: let the constant vector `X` point into no ball that lies in `P` and touches `E` from outside. If `y` is a nearest point of `E` to `x`, half of `x - y` is a contact normal, so the squared distance to `E` grows along `X` by at most `s² |X|²` in a step `s`. With `n` steps of length `T/n` and `n → ∞` the distance stays `0`: a segment in `P` in the direction `X` that starts in `E` stays in `E`.
(2) `Contact.cone`: if `E` is invariant under scalings, a contact normal `ν` at `r` has `Λ(r) = 0`, `Λ = lin ν`.
(3) `extend`: the contraction `r + i y ↦ r + i e^(-t) y` acts on the flat maps (`ActSys`). So the germ at a known real point is carried to all imaginary directions, and this gives one flat map `Ψ` over the known points that agrees with all `Φ_i`.
(4) `numbers`, `lemmaK`: let `r` be a contact point with the normal `ν`, and `y ∈ K_i` with `Λ(y) = 0`. The discs `J(s, z) = r + k ρ² (4s + z² + 2iz) ν + ρ z y`, `0 ≤ s ≤ 1`, have for a large `k` and a small `ρ` the circle `|z| = 1` and the full disc `s = 1` in the region where `Ψ` is flat: over the touching ball or in the tube. By the continuity principle (`disc` of `FlatSys`) the germs continue to all discs. The curve `s = (t² + 2t)/4`, `z = i t` has `J = r + i ρ t y` and ends at `r` for `t = 0`; along it the germs agree with `Φ_i` (`path_germ`), and so they do near `r` in the tube, since the cone is connected (`spread`).
(5) `ray`: so `r` would be known, first for `K_i` and then for each `K_j`, by comparison at real points in the ball. Thus at a contact point of `E`, `Λ(r) = 0` and `Λ` has no zero on any `K_i`.
(6) `signs`, `to_face`, `two_cones`, `all_known`: let the closures of two of the cones contain the unit vectors, with one sign each, of `J₁` and `J₂`, `J₁ ∪ J₂` all indices. By (5) `Λ` has a weak sign on each cone, and with `Λ(r) = 0`, `r > 0`, the coordinates of `ν` in `J₁ ∩ J₂` are `0`. By (1) a non-empty `E` then comes near each point of the open face of `J₁ ∩ J₂`. If one point of this face has a neighbourhood of known points, `E` is empty. `full_tube` is then (3) for all of `P`.
(7) The part `RAYM` shows that the tubes of level `m` in the regular orbits are such a flat system (`flat_sys`). `flatW`: frames of solutions are a flat structure. `germ_ex`: a frame in the real form is locally invertible, and its inverse is a tube. `disc`: the tube lifts along the discs to the regular points by the covering property (`lift_ex`), the lift continues over the family of discs by the joining theorem `CLJOIN.join1`, and the real form is kept, since it is locally constant on a connected set. `act_sys`, `act_flow`, `act_scale`: the flows with the matrices `exp(t a)` carry real frames to real frames, so contraction and scaling act on the tubes.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter Set

open scoped RealInnerProductSpace

namespace RAY

section Def

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **CONTACT.** `Contact P E r ν`: the open ball with the centre `r + ν` that has the point `r` on its boundary lies in `P` and has no point of `E`; `r` is in `E`; and `ν ≠ 0`. So `ν` is a normal of `E` at `r`; it points away from `E`. -/
def Contact (P E : Set V) (r ν : V) : Prop := r ∈ E ∧ ν ≠ 0 ∧ ∀ x, ‖x - (r + ν)‖ < ‖ν‖ → x ∈ P ∧ x ∉ E

/-- **CLEAN CONTACT**: the closed ball lies in `P`, and `r` is its only point in `E`. -/
def Contact' (P E : Set V) (r ν : V) : Prop := r ∈ E ∧ ν ≠ 0 ∧ ∀ x, ‖x - (r + ν)‖ ≤ ‖ν‖ → x ∈ P ∧ (x ∈ E → x = r)

end Def

section Def

variable {B : Type*} [Fintype B]

/-- the linear form `Λ(y) = ∑_j ν_j y_j` of the vector `ν` -/
def lin (ν y : B → ℝ) : ℝ := ∑ j, ν j * y j

/-- the open orthant `{r : r_j > 0 for all j}` -/
def Pos (B : Type*) : Set (B → ℝ) := {r | ∀ j, 0 < r j}

/-- **TOUCHING BALL**, in coordinates: `r ∈ E`, `ν ≠ 0`, and the open Euclidean ball with the centre `r + ν` and the radius `|ν|` lies in `P` and has no point of `E`. Its normal form at `r` is `Λ = lin ν`. -/
def Touch (P E : Set (B → ℝ)) (r ν : B → ℝ) : Prop := r ∈ E ∧ ν ≠ 0 ∧ ∀ x : B → ℝ, ∑ j, (x j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 → x ∈ P ∧ x ∉ E

/-- the same with the closed ball in `P`, and `r` its only point in `E` -/
def Touch' (P E : Set (B → ℝ)) (r ν : B → ℝ) : Prop := r ∈ E ∧ ν ≠ 0 ∧ ∀ x : B → ℝ, ∑ j, (x j - (r j + ν j)) ^ 2 ≤ ∑ j, ν j ^ 2 → x ∈ P ∧ (x ∈ E → x = r)

/-- `K` is invariant under the scalings `s > 0` -/
def Cone (K : Set (B → ℝ)) : Prop := ∀ y ∈ K, ∀ s : ℝ, 0 < s → s • y ∈ K

/-- the point `r + i y` of `ℂ^B` -/
def pt (r y : B → ℝ) : B → ℂ := fun j => (r j : ℂ) + (y j : ℂ) * Complex.I

/-- the real part -/
def rp (w : B → ℂ) : B → ℝ := fun j => (w j).re

/-- the imaginary part -/
def ip (w : B → ℂ) : B → ℝ := fun j => (w j).im

/-- the points `r + i y`, `r ∈ P`, `y ∈ K` -/
def Tb (P K : Set (B → ℝ)) : Set (B → ℂ) := {w | rp w ∈ P ∧ ip w ∈ K}

variable {T : Type*} {ι : Type*}

/-- **KNOWN REAL POINT.** `r` is known for the maps `Φ_i` on `P + i K_i`: there is ONE flat map `f` near `r` that agrees, for each `i`, with `Φ_i` at the points of `P + i K_i` near `r`. -/
def Known (Fl : ((B → ℂ) → T) → (B → ℂ) → Prop) (Φ : ι → (B → ℂ) → T) (P : Set (B → ℝ)) (K : ι → Set (B → ℝ)) (r : B → ℝ) : Prop := ∃ f, Fl f (pt r 0) ∧ ∀ i, ∀ᶠ w in 𝓝 (pt r 0), w ∈ Tb P (K i) → f w = Φ i w

/-- **THE BAD SET**: the real points of `P` that are not known -/
def Bad (Fl : ((B → ℂ) → T) → (B → ℂ) → Prop) (Φ : ι → (B → ℂ) → T) (P : Set (B → ℝ)) (K : ι → Set (B → ℝ)) : Set (B → ℝ) := {r | r ∈ P ∧ ¬ Known Fl Φ P K r}

end Def

end RAY

namespace RAYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ORTHM (IsFramem TFramem IsEdgeBasism)

open HREALM (IsRealFormm)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def IsTubem (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → ℂ) → Orb cs) (N : Set (B → ℂ)) : Prop :=
  ContinuousOn Γ N ∧ ∀ w ∈ N, ∀ e, Γ w = oc cs e → ∃ g, TFramem cs χ m Γ w e g ∧ ∀ i, (fun z => g z i) ∈ R e

/-- `Γ` is a tube near the point `w` -/
def Flm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → ℂ) → Orb cs) (w : B → ℂ) : Prop := ∃ N, IsOpen N ∧ w ∈ N ∧ IsTubem cs χ m R Γ N

end Def

end RAYM

namespace RAY

open Set Metric Filter Topology

open scoped RealInnerProductSpace

section Geo

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- if a curve of `E` starts at `r` with the direction `X`, then `X` does not point into the contact ball -/
theorem Contact.curve {P E : Set V} {r ν X : V} (h : Contact P E r ν) {γ : ℝ → V} (h0 : γ 0 = r) (hd : HasDerivAt γ X 0) (hE : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ E) : ⟪ν, X⟫ ≤ 0 := by
  by_contra hc
  push Not at hc
  let f : ℝ → ℝ := fun t => ‖γ t - (r + ν)‖ ^ 2
  have h1 : HasDerivAt f (2 * ⟪γ 0 - (r + ν), X⟫) 0 := (hd.sub_const (r + ν)).norm_sq
  have h2 : 2 * ⟪γ 0 - (r + ν), X⟫ < 0 := by
    rw [h0, sub_add_cancel_left, inner_neg_left]; linarith
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
    have h4 := hasDerivAt_iff_tendsto_slope.1 h1
    have h5 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t < 0 := (h4.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).eventually (gt_mem_nhds h2)
    filter_upwards [h5, self_mem_nhdsWithin] with t h6 h7
    rw [slope_def_field, sub_zero] at h6
    have h8 := (div_neg_iff.1 h6).resolve_left (fun h => absurd h.2 (not_lt.2 (le_of_lt h7)))
    linarith [h8.1]
  obtain ⟨t, h4, h5⟩ := (h3.and hE).exists
  have h6 : f 0 = ‖ν‖ ^ 2 := by simp only [f]; rw [h0, sub_add_cancel_left, norm_neg]
  rw [h6] at h4
  exact (h.2.2 (γ t) (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h4)).2 h5

/-- the contact normals of a set that is invariant under the scalings `s > 0` are orthogonal to the point of contact -/
theorem Contact.cone {P E : Set V} {r ν : V} (h : Contact P E r ν) (hE : ∀ x ∈ E, ∀ s : ℝ, 0 < s → s • x ∈ E) : ⟪ν, r⟫ = 0 := by
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < 1 + t ∧ 0 < 1 - t := by
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), (0 : ℝ) < 1 + t ∧ 0 < 1 - t := by
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact h2.filter_mono nhdsWithin_le_nhds
  refine le_antisymm (h.curve (γ := fun t => (1 + t) • r) (by simp) ?_ (h1.mono fun t ht => hE r h.1 _ ht.1)) ?_
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const r
  · have h2 : ⟪ν, -r⟫ ≤ 0 := h.curve (γ := fun t => (1 - t) • r) (by simp) (by simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const r) (h1.mono fun t ht => hE r h.1 _ ht.2)
    rw [inner_neg_right] at h2; linarith

/-- one step: if `x` is near `E`, then the squared distance to `E` grows along `X` by at most `s² |X|²` -/
theorem step [ProperSpace V] {P E F : Set V} (hF : IsClosed F) (hEF : E = P ∩ F) {X : V} (hX : ∀ r ν, Contact' P E r ν → ⟪ν, X⟫ ≤ 0) {x : V} {δ : ℝ} (hb : ball x δ ⊆ P) (hne : F.Nonempty) (hd : infDist x F < δ) {s : ℝ} (hs : 0 ≤ s) :
    infDist (x + s • X) F ^ 2 ≤ infDist x F ^ 2 + s ^ 2 * ‖X‖ ^ 2 := by
  obtain ⟨y, hy, hxy⟩ := hF.exists_infDist_eq_dist hne x
  have h1 : infDist (x + s • X) F ≤ ‖x + s • X - y‖ := by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hy
  have h2 : ‖x + s • X - y‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * (s * ⟪x - y, X⟫) + s ^ 2 * ‖X‖ ^ 2 := by
    rw [show x + s • X - y = (x - y) + s • X by abel, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h3 : ⟪x - y, X⟫ ≤ 0 := by
    rcases eq_or_ne x y with h | h
    · simp [h]
    have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
    have hxy' : infDist x F = ‖x - y‖ := by rw [hxy, dist_eq_norm]
    have hyP : y ∈ P := hb (by rw [mem_ball, dist_comm, ← hxy]; exact hd)
    have h4 : Contact' P E y ((1 / 2 : ℝ) • (x - y)) := by
      refine ⟨hEF ▸ ⟨hyP, hy⟩, smul_ne_zero (by norm_num) (sub_ne_zero.2 h), fun z hz => ?_⟩
      have h5 : ‖(1 / 2 : ℝ) • (x - y)‖ = ‖x - y‖ / 2 := by rw [norm_smul]; norm_num; ring
      rw [h5] at hz
      have h6 : ‖z - x‖ ≤ ‖x - y‖ := by
        have : z - x = (z - (y + (1 / 2 : ℝ) • (x - y))) + (-(1 / 2 : ℝ)) • (x - y) := by module
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]; norm_num; linarith
      refine ⟨hb (by rw [mem_ball, dist_eq_norm]; exact h6.trans_lt (hxy' ▸ hd)), fun hzE => ?_⟩
      have hzF : z ∈ F := (hEF ▸ hzE : z ∈ P ∩ F).2
      have h7 : ‖x - y‖ ≤ ‖z - x‖ := by rw [← hxy', norm_sub_rev, ← dist_eq_norm]; exact infDist_le_dist_of_mem hzF
      have h8 := parallelogram_law_with_norm ℝ (z - (y + (1 / 2 : ℝ) • (x - y))) ((1 / 2 : ℝ) • (x - y))
      have h9 : z - (y + (1 / 2 : ℝ) • (x - y)) - (1 / 2 : ℝ) • (x - y) = z - x := by module
      have h10 : z - (y + (1 / 2 : ℝ) • (x - y)) + (1 / 2 : ℝ) • (x - y) = z - y := by module
      rw [h9, h10, h5] at h8
      have h11 : ‖z - y‖ * ‖z - y‖ ≤ 0 := by nlinarith [norm_nonneg (z - (y + (1 / 2 : ℝ) • (x - y))), norm_nonneg (z - x)]
      have h12 : ‖z - y‖ = 0 := by nlinarith [norm_nonneg (z - y)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h12)
    have h5 := hX _ _ h4
    rw [inner_smul_left] at h5
    simp only [map_div₀, map_one, map_ofNat] at h5
    linarith
  have h4 : infDist (x + s • X) F ^ 2 ≤ ‖x + s • X - y‖ ^ 2 := pow_le_pow_left₀ infDist_nonneg h1 2
  rw [h2] at h4
  rw [hxy, dist_eq_norm]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hs h3]

/-- **THE INVARIANCE STEP** (one direction). `P` is open, `E` is closed in `P`, and the constant vector `X` points at no contact into the contact ball. If `r ∈ E` and the segment from `r` to `r + T X` lies in `P`, then `r + T X ∈ E`. -/
theorem invariance [ProperSpace V] {P E F : Set V} (hP : IsOpen P) (hF : IsClosed F) (hEF : E = P ∩ F) {X : V} (hX : ∀ r ν, Contact' P E r ν → ⟪ν, X⟫ ≤ 0) {r : V} (hr : r ∈ E) {T : ℝ} (hT : 0 ≤ T) (hseg : ∀ t ∈ Icc 0 T, r + t • X ∈ P) :
    r + T • X ∈ E := by
  have hrF : r ∈ F := (hEF ▸ hr : r ∈ P ∩ F).2
  have hne : F.Nonempty := ⟨r, hrF⟩
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, ∀ t ∈ Icc 0 T, ball (r + t • X) δ ⊆ P := by
    have h1 : IsCompact ((fun t : ℝ => r + t • X) '' Icc 0 T) := isCompact_Icc.image (by fun_prop)
    obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open hP (by rintro _ ⟨t, ht, rfl⟩; exact hseg t ht)
    exact ⟨δ, hδ, fun t ht => (ball_subset_thickening (mem_image_of_mem _ ht) δ).trans h2⟩
  have key : ∀ n : ℕ, 0 < n → T ^ 2 * ‖X‖ ^ 2 / n < δ ^ 2 → infDist (r + T • X) F ^ 2 ≤ T ^ 2 * ‖X‖ ^ 2 / n := fun n hn hs => by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∀ k : ℕ, k ≤ n → infDist (r + (k * (T / n)) • X) F ^ 2 ≤ k * ((T / n) ^ 2 * ‖X‖ ^ 2) := fun k => by
      induction k with
      | zero => intro _; simp [infDist_zero_of_mem hrF]
      | succ k ih =>
        intro hk
        have h2 := ih (by omega)
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        have h3 : (k : ℝ) * ((T / n) ^ 2 * ‖X‖ ^ 2) < δ ^ 2 := by
          refine lt_of_le_of_lt ?_ hs
          have : T ^ 2 * ‖X‖ ^ 2 / n = n * ((T / n) ^ 2 * ‖X‖ ^ 2) := by field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h4 : infDist (r + (k * (T / n)) • X) F < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le (h2.trans_lt h3)
        have h5 : (k : ℝ) * (T / n) ∈ Icc 0 T := ⟨by positivity, by
          rw [mul_div_assoc', div_le_iff₀ hn']; nlinarith⟩
        have h6 := step hF hEF hX (hsub _ h5) hne h4 (show 0 ≤ T / n by positivity)
        have h7 : r + (k * (T / n)) • X + (T / n) • X = r + (((k + 1 : ℕ) : ℝ) * (T / n)) • X := by push_cast; module
        rw [h7] at h6
        push_cast at h6 ⊢
        linarith
    have h2 := h1 n le_rfl
    rw [mul_div_cancel₀ _ hn'.ne'] at h2
    refine h2.trans (le_of_eq ?_)
    field_simp
  have hlim : Tendsto (fun n : ℕ => T ^ 2 * ‖X‖ ^ 2 / (n : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h0 : infDist (r + T • X) F ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ ^ 2 by positivity)), eventually_gt_atTop 0] with n h1 h2
    exact key n h2 h1
  have h1 : infDist (r + T • X) F = 0 := by
    have := infDist_nonneg (x := r + T • X) (s := F)
    nlinarith
  exact hEF ▸ ⟨hseg T ⟨hT, le_rfl⟩, (hF.mem_iff_infDist_zero hne).2 h1⟩

end Geo

end RAY

namespace RAY

open Set Metric Filter Topology

open scoped RealInnerProductSpace

section Coord

variable {B : Type*} [Fintype B]

theorem inner_lin (ν y : EuclideanSpace ℝ B) : ⟪ν, y⟫ = lin ν.ofLp y.ofLp := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem nsq (x : EuclideanSpace ℝ B) : ‖x‖ ^ 2 = ∑ j, x.ofLp j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem touch'_of {P E : Set (B → ℝ)} {r ν : EuclideanSpace ℝ B} (h : Contact' (WithLp.ofLp ⁻¹' P) (WithLp.ofLp ⁻¹' E) r ν) : Touch' P E r.ofLp ν.ofLp := by
  refine ⟨h.1, fun h0 => h.2.1 (WithLp.ofLp_injective 2 h0), fun x hx => ?_⟩
  have h1 : ‖WithLp.toLp 2 x - (r + ν)‖ ^ 2 ≤ ‖ν‖ ^ 2 := by rw [nsq, nsq]; exact hx
  have h2 := h.2.2 (WithLp.toLp 2 x) (le_of_sq_le_sq h1 (norm_nonneg _))
  exact ⟨h2.1, fun h3 => congrArg WithLp.ofLp (h2.2 h3)⟩

theorem contact_of {P E : Set (B → ℝ)} {r ν : B → ℝ} (h : Touch P E r ν) : Contact (WithLp.ofLp ⁻¹' P) (WithLp.ofLp ⁻¹' E) (WithLp.toLp 2 r) (WithLp.toLp 2 ν : EuclideanSpace ℝ B) := by
  refine ⟨h.1, fun h0 => h.2.1 (congrArg WithLp.ofLp h0), fun x hx => ?_⟩
  refine h.2.2 x.ofLp ?_
  have h1 : ‖x - (WithLp.toLp 2 r + WithLp.toLp 2 ν : EuclideanSpace ℝ B)‖ ^ 2 < ‖(WithLp.toLp 2 ν : EuclideanSpace ℝ B)‖ ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
  rw [nsq, nsq] at h1
  exact h1

theorem Touch'.touch {P E : Set (B → ℝ)} {r ν : B → ℝ} (h : Touch' P E r ν) : Touch P E r ν := by
  refine ⟨h.1, h.2.1, fun x hx => ⟨(h.2.2 x hx.le).1, fun hE => ?_⟩⟩
  have := (h.2.2 x hx.le).2 hE
  subst this
  simp at hx

/-- `Λ(r) = 0`, if `E` is invariant under the scalings -/
theorem Touch.cone {P E : Set (B → ℝ)} {r ν : B → ℝ} (h : Touch P E r ν) (hE : ∀ x ∈ E, ∀ s : ℝ, 0 < s → s • x ∈ E) : lin ν r = 0 := by
  have h1 := (contact_of h).cone fun x hx s hs => hE _ hx s hs
  rwa [inner_lin] at h1

/-- **INVARIANCE**, in coordinates -/
theorem inv_coord {P E F : Set (B → ℝ)} (hP : IsOpen P) (hF : IsClosed F) (hEF : E = P ∩ F) {X : B → ℝ} (hX : ∀ r ν, Touch' P E r ν → lin ν X ≤ 0) {r : B → ℝ} (hr : r ∈ E) {T : ℝ} (hT : 0 ≤ T)
    (hseg : ∀ t ∈ Icc 0 T, r + t • X ∈ P) : r + T • X ∈ E := by
  have hc : Continuous (WithLp.ofLp : EuclideanSpace ℝ B → B → ℝ) := PiLp.continuous_ofLp 2 _
  exact invariance (V := EuclideanSpace ℝ B) (P := WithLp.ofLp ⁻¹' P) (E := WithLp.ofLp ⁻¹' E) (F := WithLp.ofLp ⁻¹' F) (X := WithLp.toLp 2 X) (r := WithLp.toLp 2 r) (hP.preimage hc) (hF.preimage hc)
    (by rw [hEF]; rfl) (fun r ν h => by rw [inner_lin]; exact hX _ _ (touch'_of h)) hr hT hseg

theorem pos_open : IsOpen (Pos B) := by
  have : Pos B = ⋂ j, {r : B → ℝ | 0 < r j} := by ext r; simp [Pos]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

theorem lin_cont (ν : B → ℝ) : Continuous (lin ν) := by unfold lin; fun_prop

theorem lin_single [DecidableEq B] (ν : B → ℝ) (j : B) (a : ℝ) : lin ν (Pi.single j a) = ν j * a := by
  unfold lin
  rw [Finset.sum_eq_single j (fun i _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

/-- a linear form without zero on a connected set has one weak sign on its closure -/
theorem one_sign {K : Set (B → ℝ)} (hK : IsPreconnected K) {ν : B → ℝ} (h : ∀ y ∈ K, lin ν y ≠ 0) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ y ∈ closure K, 0 ≤ s * lin ν y := by
  have h1 := hK.image (lin ν) (lin_cont ν).continuousOn
  have hcl : ∀ s : ℝ, (∀ y ∈ K, 0 ≤ s * lin ν y) → ∀ y ∈ closure K, 0 ≤ s * lin ν y := fun s hs y hy =>
    closure_minimal (show K ⊆ {y | 0 ≤ s * lin ν y} from hs) (isClosed_le continuous_const (continuous_const.mul (lin_cont ν))) hy
  by_cases hp : ∃ y ∈ K, 0 < lin ν y
  · obtain ⟨y₀, hy₀, h2⟩ := hp
    refine ⟨1, Or.inl rfl, hcl 1 fun y hy => ?_⟩
    rw [one_mul]
    by_contra h3
    push Not at h3
    obtain ⟨z, hz, h4⟩ := h1.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hy₀) (⟨h3.le, h2.le⟩ : (0 : ℝ) ∈ Icc (lin ν y) (lin ν y₀))
    exact h z hz h4
  · push Not at hp
    exact ⟨-1, Or.inr rfl, hcl (-1) fun y hy => by have := hp y hy; linarith⟩

theorem signs [DecidableEq B] {K₁ K₂ : Set (B → ℝ)} (h₁ : IsPreconnected K₁) (h₂ : IsPreconnected K₂) {J₁ J₂ : Set B} (hJ : J₁ ∪ J₂ = univ) {c₁ c₂ : ℝ} (hc₁ : c₁ = 1 ∨ c₁ = -1) (hc₂ : c₂ = 1 ∨ c₂ = -1)
    (hK₁ : ∀ j ∈ J₁, Pi.single j c₁ ∈ closure K₁) (hK₂ : ∀ j ∈ J₂, Pi.single j c₂ ∈ closure K₂) {ν r : B → ℝ} (hr : r ∈ Pos B) (hν : lin ν r = 0) (hn₁ : ∀ y ∈ K₁, lin ν y ≠ 0) (hn₂ : ∀ y ∈ K₂, lin ν y ≠ 0) :
    ∀ j ∈ J₁ ∩ J₂, ν j = 0 := by
  have key : ∀ (K : Set (B → ℝ)) (J : Set B) (c : ℝ), IsPreconnected K → (c = 1 ∨ c = -1) → (∀ j ∈ J, Pi.single j c ∈ closure K) → (∀ y ∈ K, lin ν y ≠ 0) → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j ∈ J, 0 ≤ s * ν j := fun K J c hK hc hKJ hn => by
    obtain ⟨s, hs, h⟩ := one_sign hK hn
    refine ⟨s * c, ?_, fun j hj => ?_⟩
    · rcases hs with rfl | rfl <;> rcases hc with rfl | rfl <;> norm_num
    · have := h _ (hKJ j hj)
      rw [lin_single] at this
      linarith
  obtain ⟨s₁, hs₁, H₁⟩ := key K₁ J₁ c₁ h₁ hc₁ hK₁ hn₁
  obtain ⟨s₂, hs₂, H₂⟩ := key K₂ J₂ c₂ h₂ hc₂ hK₂ hn₂
  rintro j ⟨hj₁, hj₂⟩
  by_contra h0
  have h3 : s₁ = s₂ := by
    have a := H₁ j hj₁
    have b := H₂ j hj₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · rfl
    · exact absurd (le_antisymm (by linarith) (by linarith)) h0
    · exact absurd (le_antisymm (by linarith) (by linarith)) h0
    · rfl
  subst h3
  have h4 : ∀ i, 0 ≤ s₁ * ν i := fun i => by
    rcases (hJ ▸ mem_univ i : i ∈ J₁ ∪ J₂) with h | h
    · exact H₁ i h
    · exact H₂ i h
  have h5 : 0 < s₁ * lin ν r := by
    have h6 : s₁ * lin ν r = ∑ i, s₁ * ν i * r i := by unfold lin; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h6]
    refine Finset.sum_pos' (fun i _ => mul_nonneg (h4 i) (hr i).le) ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (h4 j) ?_) (hr j)⟩
    rcases hs₁ with rfl | rfl
    · rw [one_mul]; exact fun h => h0 h.symm
    · exact fun h => h0 (by linarith)
  rw [hν, mul_zero] at h5
  exact lt_irrefl _ h5

/-- **TO THE FACE.** `E` is closed in the open orthant and invariant under the scalings, and no contact normal has a coordinate in `J`. If `E` is not empty, then each point of the open face `{q_j > 0 for j ∈ J, q_j = 0 for j ∉ J}` is a limit of points of `E`. -/
theorem to_face {E F : Set (B → ℝ)} (hF : IsClosed F) (hEF : E = Pos B ∩ F) (hs : ∀ x ∈ E, ∀ s : ℝ, 0 < s → s • x ∈ E) {J : Set B} (hJ : ∀ r ν, Touch' (Pos B) E r ν → ∀ j ∈ J, ν j = 0) (hne : E.Nonempty)
    {q : B → ℝ} (hq1 : ∀ j ∈ J, 0 < q j) (hq0 : ∀ j ∉ J, q j = 0) : q ∈ closure E := by
  obtain ⟨r, hr⟩ := hne
  have hrP : r ∈ Pos B := (hEF ▸ hr : r ∈ Pos B ∩ F).1
  have hq : ∀ j, 0 ≤ q j := fun j => by
    by_cases h : j ∈ J
    · exact (hq1 j h).le
    · exact (hq0 j h).ge
  have h1 : ∀ T : ℝ, 0 ≤ T → r + T • q ∈ E := fun T hT => by
    refine inv_coord pos_open hF hEF (fun r' ν h => le_of_eq ?_) hr hT fun t ht j => ?_
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h' : j ∈ J
      · rw [hJ _ _ h j h', zero_mul]
      · rw [hq0 j h', mul_zero]
    · have := mul_nonneg ht.1 (hq j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hrP j]
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, s • r + q ∈ E := by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    have hs0' : (0 : ℝ) < s := hs0
    have := hs _ (h1 s⁻¹ (inv_nonneg.2 hs0'.le)) s hs0'
    rwa [smul_add, smul_smul, mul_inv_cancel₀ hs0'.ne', one_smul] at this
  have h3 : Tendsto (fun s : ℝ => s • r + q) (𝓝[>] 0) (𝓝 q) := by
    have : Tendsto (fun s : ℝ => s • r + q) (𝓝 0) (𝓝 ((0 : ℝ) • r + q)) := (by fun_prop : Continuous fun s : ℝ => s • r + q).tendsto 0
    rw [zero_smul, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h3 h2

/-- **TWO KNOWN NEIGHBOURS.** `E` is closed in the open orthant and invariant under the scalings; no normal form of a touching ball has a zero on `K₁` or on `K₂`; `J₁ ∪ J₂` is everything. If one point of the open face of `J₁ ∩ J₂` has a neighbourhood without points of `E`, then `E` is empty. -/
theorem two_cones [DecidableEq B] {E F : Set (B → ℝ)} (hF : IsClosed F) (hEF : E = Pos B ∩ F) (hs : ∀ x ∈ E, ∀ s : ℝ, 0 < s → s • x ∈ E) {K₁ K₂ : Set (B → ℝ)} (h₁ : IsPreconnected K₁) (h₂ : IsPreconnected K₂)
    {J₁ J₂ : Set B} (hJ : J₁ ∪ J₂ = univ) {c₁ c₂ : ℝ} (hc₁ : c₁ = 1 ∨ c₁ = -1) (hc₂ : c₂ = 1 ∨ c₂ = -1) (hK₁ : ∀ j ∈ J₁, Pi.single j c₁ ∈ closure K₁) (hK₂ : ∀ j ∈ J₂, Pi.single j c₂ ∈ closure K₂)
    (hn : ∀ r ν, Touch' (Pos B) E r ν → (∀ y ∈ K₁, lin ν y ≠ 0) ∧ ∀ y ∈ K₂, lin ν y ≠ 0)
    {q : B → ℝ} (hq1 : ∀ j ∈ J₁ ∩ J₂, 0 < q j) (hq0 : ∀ j ∉ J₁ ∩ J₂, q j = 0) (hq : ∀ᶠ x in 𝓝 q, x ∉ E) : E = ∅ := by
  by_contra hne
  have h3 := to_face hF hEF hs (J := J₁ ∩ J₂) (fun r ν h => signs h₁ h₂ hJ hc₁ hc₂ hK₁ hK₂ (hEF ▸ h.1 : r ∈ Pos B ∩ F).1 (h.touch.cone hs) (hn r ν h).1 (hn r ν h).2) (nonempty_iff_ne_empty.2 hne) hq1 hq0
  obtain ⟨x, hx1, hx2⟩ := ((mem_closure_iff_frequently.1 h3).and_eventually hq).exists
  exact hx2 hx1

end Coord

end RAY

namespace RAY

open Set Metric Filter Topology

section Sys

variable {B : Type} [Fintype B] {T : Type*}

/-- **A FLAT SYSTEM on `ℂ^B` with values in the set `T`.** `Fl f w` reads: the map `f`, defined near the point `w` of `ℂ^B`, is flat at `w`. Only four rules are asked for.
(ev) flat at `w` implies flat near `w`; (congr) it depends on the germ at `w` only; (uniq) two flat germs at `w` that agree near points as close to `w` as we like are equal;
(disc) CONTINUITY PRINCIPLE: `J(s, ·)`, `0 ≤ s ≤ 1`, is a continuous family of holomorphic discs; one map `f` is flat at the points of all the circles `J(s, |z| = 1)` and of the whole disc `J(1, |z| ≤ 1)`. Then there are flat germs `G(s, z)` at all points `J(s, z)`, `|z| ≤ 1`, that are locally constant in `(s, z)` and equal to `f` on the circles. -/
structure FlatSys (Fl : ((B → ℂ) → T) → (B → ℂ) → Prop) : Prop where
  ev : ∀ f w, Fl f w → ∀ᶠ v in 𝓝 w, Fl f v
  congr : ∀ f g w, Fl f w → f =ᶠ[𝓝 w] g → Fl g w
  uniq : ∀ f g w, Fl f w → Fl g w → (∃ᶠ v in 𝓝 w, f =ᶠ[𝓝 v] g) → f =ᶠ[𝓝 w] g
  disc : ∀ (f : (B → ℂ) → T) (J : ℝ × ℂ → B → ℂ), Continuous J → (∀ s, Differentiable ℂ fun z => J (s, z)) → (∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → Fl f (J (s, z))) → (∀ z : ℂ, ‖z‖ ≤ 1 → Fl f (J (1, z))) →
    ∃ G : ℝ × ℂ → (B → ℂ) → T, (∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → Fl (G (s, z)) (J (s, z)) ∧ ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1] (s, z), G q =ᶠ[𝓝 (J q)] G (s, z)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → G (s, z) =ᶠ[𝓝 (J (s, z))] f

/-- **A ONE-PARAMETER GROUP that acts on a flat system**: `A_t` on `ℂ^B`, jointly continuous, and `C_t` on `T`. (move) `C_t ∘ f ∘ A_(-t)` is flat where `f` is flat; (near) at a point where `f` is flat, `C_t f(A_(-t) w) = f(w)` for small `t`. -/
structure ActSys (Fl : ((B → ℂ) → T) → (B → ℂ) → Prop) (A : ℝ → (B → ℂ) → B → ℂ) (C : ℝ → T → T) : Prop where
  A0 : ∀ w, A 0 w = w
  Aadd : ∀ s t w, A (s + t) w = A s (A t w)
  Acont : Continuous fun q : ℝ × (B → ℂ) => A q.1 q.2
  C0 : ∀ x, C 0 x = x
  Cadd : ∀ s t x, C (s + t) x = C s (C t x)
  move : ∀ f w t, Fl f (A (-t) w) → Fl (fun v => C t (f (A (-t) v))) w
  near : ∀ f w, Fl f w → ∀ᶠ t in 𝓝 (0 : ℝ), C t (f (A (-t) w)) = f w

/-- THE FLOW on `ℂ^B`: `A_t(r + i y) = r + i e^(-t) y` -/
noncomputable def flA (t : ℝ) (w : B → ℂ) : B → ℂ := pt (rp w) (Real.exp (-t) • ip w)

/-- THE SCALING on `ℂ^B`: `w ↦ e^t w` -/
noncomputable def scA (t : ℝ) (w : B → ℂ) : B → ℂ := (Real.exp t : ℂ) • w

theorem rp_pt (r y : B → ℝ) : rp (pt r y) = r := by funext j; simp [rp, pt]

theorem ip_pt (r y : B → ℝ) : ip (pt r y) = y := by funext j; simp [ip, pt]

theorem pt_eta (w : B → ℂ) : pt (rp w) (ip w) = w := by funext j; simp [rp, ip, pt, Complex.re_add_im]

theorem rp_cont : Continuous (rp : (B → ℂ) → B → ℝ) := by classical exact CLPCHAIN.rp_cont

theorem ip_cont : Continuous (ip : (B → ℂ) → B → ℝ) := by classical exact CLPCHAIN.ip_cont

theorem pt_cont : Continuous fun q : (B → ℝ) × (B → ℝ) => pt q.1 q.2 := by unfold pt; fun_prop

theorem rp_flA (t : ℝ) (w : B → ℂ) : rp (flA t w) = rp w := rp_pt _ _

theorem ip_flA (t : ℝ) (w : B → ℂ) : ip (flA t w) = Real.exp (-t) • ip w := ip_pt _ _

variable {Fl : ((B → ℂ) → T) → (B → ℂ) → Prop} {A : ℝ → (B → ℂ) → B → ℂ} {C : ℝ → T → T}

/-- two flat maps on a connected open set that agree near one of its points agree on it -/
theorem FlatSys.eqOn (hF : FlatSys Fl) {f g : (B → ℂ) → T} {N : Set (B → ℂ)} (hN : IsPreconnected N) (hf : ∀ w ∈ N, Fl f w) (hg : ∀ w ∈ N, Fl g w) {w₀ : B → ℂ} (h0 : w₀ ∈ N) (h : f =ᶠ[𝓝 w₀] g) : ∀ w ∈ N, f =ᶠ[𝓝 w] g := by
  have h1 : IsOpen {w | f =ᶠ[𝓝 w] g} := isOpen_iff_mem_nhds.2 fun w hw => eventually_eventually_nhds.2 hw
  have h2 : N ⊆ {w | f =ᶠ[𝓝 w] g} := hN.subset_of_closure_inter_subset h1 ⟨w₀, h0, h⟩ fun w ⟨hw1, hw2⟩ => hF.uniq f g w (hf w hw2) (hg w hw2) (mem_closure_iff_frequently.1 hw1)
  exact h2

/-- `C_t f(A_(-t) w) = f(w)` as long as `f` is flat along the path -/
theorem ActSys.along (hA : ActSys Fl A C) {f : (B → ℂ) → T} {w : B → ℂ} {t : ℝ} (h : ∀ s ∈ uIcc 0 t, Fl f (A (-s) w)) : C t (f (A (-t) w)) = f w := by
  let u : ℝ → T := fun s => C s (f (A (-s) w))
  have h1 : ∀ s ∈ uIcc 0 t, ∀ᶠ s' in 𝓝 s, u s' = u s := fun s hs => by
    have h2 := hA.near f _ (h s hs)
    have h3 : Tendsto (fun s' : ℝ => s' - s) (𝓝 s) (𝓝 0) := by
      have : Tendsto (fun s' : ℝ => s' - s) (𝓝 s) (𝓝 (s - s)) := (by fun_prop : Continuous fun s' : ℝ => s' - s).tendsto s
      rwa [sub_self] at this
    filter_upwards [h3.eventually h2] with s' h4
    show C s' (f (A (-s') w)) = C s (f (A (-s) w))
    rw [← h4, ← hA.Cadd, ← hA.Aadd]
    congr 3 <;> ring_nf
  have h2 : ∀ s ∈ uIcc 0 t, u s = u 0 := by
    have h3 : uIcc 0 t ⊆ {s | u s = u 0} := by
      refine isPreconnected_uIcc.subset_of_closure_inter_subset (u := interior {s | u s = u 0}) isOpen_interior ⟨0, left_mem_uIcc, ?_⟩ ?_ |>.trans interior_subset
      · exact mem_interior_iff_mem_nhds.2 (h1 0 left_mem_uIcc)
      · rintro s ⟨hs1, hs2⟩
        have h4 := h1 s hs2
        have h5 : ∃ᶠ s' in 𝓝 s, u s' = u 0 := (mem_closure_iff_frequently.1 hs1).mono fun s' h => (interior_subset h : _)
        obtain ⟨s', h6, h7⟩ := (h5.and_eventually h4).exists
        have h8 : u s = u 0 := h7.symm.trans h6
        exact mem_interior_iff_mem_nhds.2 (h4.mono fun s'' h => h.trans h8)
    exact fun s hs => h3 hs
  have h3 := h2 t right_mem_uIcc
  simp only [u] at h3
  rw [h3, neg_zero, hA.C0, hA.A0]

theorem tb_open {P K : Set (B → ℝ)} (hP : IsOpen P) (hK : IsOpen K) : IsOpen (Tb P K) := (hP.preimage rp_cont).inter (hK.preimage ip_cont)

variable {ι : Type*} {Φ : ι → (B → ℂ) → T} {P : Set (B → ℝ)} {K : ι → Set (B → ℝ)}

theorem path_lim (r y : B → ℝ) : Tendsto (fun t : ℝ => pt r (t • y)) (𝓝[>] 0) (𝓝 (pt r 0)) := by
  have h : Continuous fun t : ℝ => pt r (t • y) := pt_cont.comp (show Continuous fun t : ℝ => (r, t • y) by fun_prop)
  have := h.tendsto 0
  simp only [zero_smul] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- a germ is determined by its values on `P + i K`, `K` a non-empty open cone -/
theorem FlatSys.side (hF : FlatSys Fl) (hP : IsOpen P) {k : Set (B → ℝ)} (hk : IsOpen k) (hc : Cone k) (hne : k.Nonempty) {r : B → ℝ} (hr : r ∈ P) {f g : (B → ℂ) → T} (hf : Fl f (pt r 0)) (hg : Fl g (pt r 0))
    (h : ∀ᶠ w in 𝓝 (pt r 0), w ∈ Tb P k → f w = g w) : f =ᶠ[𝓝 (pt r 0)] g := by
  obtain ⟨y, hy⟩ := hne
  refine hF.uniq f g _ hf hg ((path_lim r y).frequently (Eventually.frequently ?_))
  filter_upwards [(path_lim r y).eventually h.eventually_nhds, self_mem_nhdsWithin] with t h1 h2
  have h3 : pt r (t • y) ∈ Tb P k := ⟨by rw [rp_pt]; exact hr, by rw [ip_pt]; exact hc y hy t h2⟩
  filter_upwards [h1, (tb_open hP hk).mem_nhds h3] with w h4 h5 using h4 h5

theorem Known.ev [Finite ι] (hF : FlatSys Fl) {r : B → ℝ} (h : Known Fl Φ P K r) : ∀ᶠ r' in 𝓝 r, Known Fl Φ P K r' := by
  obtain ⟨f, h1, h2⟩ := h
  have h3 : Tendsto (fun r' : B → ℝ => pt r' 0) (𝓝 r) (𝓝 (pt r 0)) := (pt_cont.comp (Continuous.prodMk_left (0 : B → ℝ))).tendsto r
  filter_upwards [h3.eventually (hF.ev f _ h1), h3.eventually ((eventually_all.2 h2).eventually_nhds)] with r' h4 h5
  exact ⟨f, h4, fun i => h5.mono fun w h => h i⟩

theorem flA_near {r : B → ℝ} {N : Set (B → ℂ)} (hN : N ∈ 𝓝 (pt r 0)) {w₀ : B → ℂ} (hw : rp w₀ = r) : ∃ τ₀ : ℝ, ∀ᶠ w in 𝓝 w₀, ∀ τ, τ₀ ≤ τ → flA τ w ∈ N := by
  have h1 : Continuous fun q : ℝ × (B → ℂ) => pt (rp q.2) (q.1 • ip q.2) := pt_cont.comp ((rp_cont.comp continuous_snd).prodMk (continuous_fst.smul (ip_cont.comp continuous_snd)))
  have h2 : Tendsto (fun q : ℝ × (B → ℂ) => pt (rp q.2) (q.1 • ip q.2)) (𝓝 ((0 : ℝ), w₀)) (𝓝 (pt r 0)) := by
    have := h1.tendsto ((0 : ℝ), w₀)
    simpa [hw] using this
  have h3 := h2.eventually hN
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h3
  have h4 : Tendsto (fun τ : ℝ => Real.exp (-τ)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨τ₀, h5⟩ := eventually_atTop.1 (h4.eventually hp1)
  exact ⟨τ₀, hp2.mono fun w hw τ hτ => hp (h5 τ hτ) hw⟩

/-- the value that the flow carries from `f` near the real point to `w` is constant for large times -/
theorem flow_val (hA : ActSys Fl flA C) {f : (B → ℂ) → T} {w : B → ℂ} {τ₀ τ : ℝ} (h : ∀ τ, τ₀ ≤ τ → Fl f (flA τ w)) (hτ : τ₀ ≤ τ) : C (-τ) (f (flA τ w)) = C (-τ₀) (f (flA τ₀ w)) := by
  have h1 : C (-(τ - τ₀)) (f (flA (-(-(τ - τ₀))) (flA τ₀ w))) = f (flA τ₀ w) := by
    refine hA.along (w := flA τ₀ w) (t := -(τ - τ₀)) fun s hs => ?_
    rw [← hA.Aadd]
    refine h _ ?_
    have : s ≤ 0 := by
      rw [uIcc_of_ge (by linarith)] at hs; exact hs.2
    linarith
  rw [← h1, ← hA.Cadd, ← hA.Aadd]
  congr 3 <;> ring_nf

/-- **THE FLOW CARRIES THE KNOWN GERMS TO THE FULL IMAGINARY DIRECTIONS.** There is one map `Ψ` that is flat at each point `w` with a known real part, and that is equal to `Φ_i` at the points of `P + i K_i` with a known real part. -/
theorem extend [Finite ι] [Nonempty ι] (hF : FlatSys Fl) (hA : ActSys Fl flA C) (hP : IsOpen P) (hK : ∀ i, IsOpen (K i)) (hc : ∀ i, Cone (K i)) (hne : ∀ i, (K i).Nonempty) (hΦ : ∀ i, ∀ w ∈ Tb P (K i), Fl (Φ i) w) :
    ∃ Ψ : (B → ℂ) → T, (∀ w, rp w ∈ P → Known Fl Φ P K (rp w) → Fl Ψ w) ∧ ∀ i, ∀ w ∈ Tb P (K i), Known Fl Φ P K (rp w) → Ψ w = Φ i w := by
  classical
  have hval : ∀ (w : B → ℂ) (f : (B → ℂ) → T), Fl f (pt (rp w) 0) → ∃ x, ∀ᶠ τ : ℝ in atTop, C (-τ) (f (flA τ w)) = x := fun w f hf => by
    obtain ⟨τ₀, h1⟩ := flA_near (hF.ev f _ hf) (w₀ := w) rfl
    exact ⟨_, (eventually_ge_atTop τ₀).mono fun τ hτ => flow_val hA (fun τ hτ => h1.self_of_nhds τ hτ) hτ⟩
  let Ψ : (B → ℂ) → T := fun w => if h : Known Fl Φ P K (rp w) then (hval w h.choose h.choose_spec.1).choose else Φ (Classical.arbitrary ι) w
  have hΨ : ∀ (w : B → ℂ) (f : (B → ℂ) → T), rp w ∈ P → Fl f (pt (rp w) 0) → (∀ i, ∀ᶠ v in 𝓝 (pt (rp w) 0), v ∈ Tb P (K i) → f v = Φ i v) → ∀ᶠ τ : ℝ in atTop, C (-τ) (f (flA τ w)) = Ψ w := fun w f hw hf hfi => by
    have h : Known Fl Φ P K (rp w) := ⟨f, hf, hfi⟩
    have h1 : Ψ w = (hval w h.choose h.choose_spec.1).choose := dite_eq_left h
    rw [h1]
    let i₀ := Classical.arbitrary ι
    have h2 : f =ᶠ[𝓝 (pt (rp w) 0)] h.choose := hF.side hP (hK i₀) (hc i₀) (hne i₀) hw hf h.choose_spec.1 (by
      filter_upwards [hfi i₀, h.choose_spec.2 i₀] with v h3 h4 h5; rw [h3 h5, h4 h5])
    obtain ⟨τ₀, h3⟩ := flA_near h2 (w₀ := w) rfl
    filter_upwards [(hval w h.choose h.choose_spec.1).choose_spec, eventually_ge_atTop τ₀] with τ h4 h5
    rw [show f (flA τ w) = h.choose (flA τ w) from h3.self_of_nhds τ h5]; exact h4
  refine ⟨Ψ, fun w₀ hw₀ h => ?_, fun i w hw h => ?_⟩
  · obtain ⟨f, hf, hfi⟩ := h
    have h1 : ∀ᶠ v in 𝓝 (pt (rp w₀) 0), Fl f v ∧ ∀ i, v ∈ Tb P (K i) → f v = Φ i v := (hF.ev f _ hf).and (eventually_all.2 hfi)
    obtain ⟨τ₀, h2⟩ := flA_near (h1.eventually_nhds) (w₀ := w₀) rfl
    have h3 : Fl (fun v => C (-τ₀) (f (flA (- -τ₀) v))) w₀ := hA.move f w₀ (-τ₀) (by rw [neg_neg]; exact (h2.self_of_nhds τ₀ le_rfl).self_of_nhds.1)
    refine hF.congr _ _ _ h3 ?_
    have h4 : ∀ᶠ w in 𝓝 w₀, rp w ∈ P := (rp_cont.tendsto w₀).eventually (hP.mem_nhds hw₀)
    have h5 : ∀ᶠ w in 𝓝 w₀, ∀ᶠ v in 𝓝 (pt (rp w) 0), Fl f v ∧ ∀ i, v ∈ Tb P (K i) → f v = Φ i v := by
      have h6 : Tendsto (fun w : B → ℂ => pt (rp w) 0) (𝓝 w₀) (𝓝 (pt (rp w₀) 0)) := ((pt_cont.comp (Continuous.prodMk_left (0 : B → ℝ))).comp rp_cont).tendsto w₀
      exact h6.eventually h1.eventually_nhds
    filter_upwards [h2, h4, h5] with w h6 h7 h8
    obtain ⟨τ, h9, h10⟩ := ((hΨ w f h7 h8.self_of_nhds.1 fun i => h8.mono fun v h => h.2 i).and (eventually_ge_atTop τ₀)).exists
    rw [neg_neg, ← h9]
    exact (flow_val hA (fun τ hτ => (h6 τ hτ).self_of_nhds.1) h10).symm
  · obtain ⟨f, hf, hfi⟩ := h
    obtain ⟨τ₀, h2⟩ := flA_near (hfi i) (w₀ := w) rfl
    obtain ⟨τ, h3, h4, h5⟩ := ((hΨ w f hw.1 hf hfi).and ((eventually_ge_atTop τ₀).and (eventually_ge_atTop 0))).exists
    have h6 : ∀ s, flA s w ∈ Tb P (K i) := fun s => ⟨by rw [rp_flA]; exact hw.1, by rw [ip_flA]; exact hc i _ hw.2 _ (Real.exp_pos _)⟩
    rw [← h3, h2.self_of_nhds τ h4 (h6 τ)]
    have h7 := hA.along (f := Φ i) (w := w) (t := -τ) fun s _ => hΦ i _ (h6 _)
    rwa [neg_neg] at h7

end Sys

end RAY

namespace RAY

open Set Metric Filter Topology

section Disc

variable {B : Type} [Fintype B] {T : Type*} {Fl : ((B → ℂ) → T) → (B → ℂ) → Prop} {C : ℝ → T → T}

/-- the real number `4 s + Re(z² + 2 i z)` -/
noncomputable def qr (s : ℝ) (z : ℂ) : ℝ := 4 * s + (z.re ^ 2 - z.im ^ 2 - 2 * z.im)

/-- THE DISCS: `J(s, z) = r + k ρ² (4 s + z² + 2 i z) ν + ρ z y` -/
noncomputable def Jd (r ν y : B → ℝ) (k ρ : ℝ) (q : ℝ × ℂ) : B → ℂ := fun j => (r j : ℂ) + ((k * ρ ^ 2 : ℝ) : ℂ) * (4 * (q.1 : ℂ) + q.2 ^ 2 + 2 * Complex.I * q.2) * (ν j : ℂ) + (ρ : ℂ) * q.2 * (y j : ℂ)

theorem Jd_cont (r ν y : B → ℝ) (k ρ : ℝ) : Continuous (Jd r ν y k ρ) := by unfold Jd; fun_prop

theorem Jd_diff (r ν y : B → ℝ) (k ρ s : ℝ) : Differentiable ℂ fun z => Jd r ν y k ρ (s, z) := by
  refine differentiable_pi.2 fun j => ?_
  simp only [Jd]
  fun_prop

theorem Jd_rp (r ν y : B → ℝ) (k ρ s : ℝ) (z : ℂ) : rp (Jd r ν y k ρ (s, z)) = r + (k * ρ ^ 2 * qr s z) • ν + (ρ * z.re) • y := by
  funext j
  simp only [rp, Jd, qr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, pow_two, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem Jd_ip (r ν y : B → ℝ) (k ρ s : ℝ) (z : ℂ) : ip (Jd r ν y k ρ (s, z)) = (k * ρ ^ 2 * (2 * z.re * (z.im + 1))) • ν + (ρ * z.im) • y := by
  funext j
  simp only [ip, Jd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, pow_two, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- the points `r + a ν + b y` with `b² |y|² < a (2 - a) |ν|²` are in the touching ball, if `Λ(y) = 0` -/
theorem in_ball {r ν y : B → ℝ} (h0 : lin ν y = 0) {a b : ℝ} (h : b ^ 2 * ∑ j, y j ^ 2 < a * (2 - a) * ∑ j, ν j ^ 2) : ∑ j, ((r + a • ν + b • y) j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 := by
  have h1 : ∑ j, ((r + a • ν + b • y) j - (r j + ν j)) ^ 2 = (a - 1) ^ 2 * ∑ j, ν j ^ 2 + 2 * (a - 1) * b * lin ν y + b ^ 2 * ∑ j, y j ^ 2 := by
    unfold lin
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h0]
  nlinarith

/-- a property that is locally constant along a connected set of times -/
theorem const_along {I : Set ℝ} (hI : IsPreconnected I) {p : ℝ → Prop} (h : ∀ t ∈ I, ∀ᶠ t' in 𝓝[I] t, (p t ↔ p t')) {t₁ : ℝ} (h1 : t₁ ∈ I) (hp : p t₁) : ∀ t ∈ I, p t := fun t ht => by
  have : PreconnectedSpace I := Subtype.preconnectedSpace hI
  have h2 : IsLocallyConstant fun t : I => p t := (IsLocallyConstant.iff_eventually_eq _).2 fun t => (eventually_nhds_subtype_iff I t fun t' => p t' = p t).2 ((h t t.2).mono fun t' h => propext h.symm)
  have h3 : p t = p t₁ := h2.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₁, h1⟩
  exact h3 ▸ hp

/-- the part of an open connected cone in a ball around 0 is connected -/
theorem cone_ball {Ω : Set (B → ℝ)} (hc : Cone Ω) (hconn : IsPreconnected Ω) {δ : ℝ} (hδ : 0 < δ) : IsPreconnected (Ω ∩ ball 0 δ) := by
  have h1 : Ω ∩ ball 0 δ = (fun q : (B → ℝ) × ℝ => (q.2 * δ / (1 + ‖q.1‖)) • q.1) '' (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      rw [mem_ball, dist_zero_right] at h2
      have h3 : 0 < δ - ‖v‖ := by linarith
      have h4 : 0 < 2 / (δ - ‖v‖) := by positivity
      have h5 : 0 < 1 + 2 / (δ - ‖v‖) * ‖v‖ := by positivity
      refine ⟨((2 / (δ - ‖v‖)) • v, (1 + 2 / (δ - ‖v‖) * ‖v‖) / (δ * (2 / (δ - ‖v‖)))), ⟨hc v h1 _ h4, by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]
        have : (2 / (δ - ‖v‖)) * (δ - ‖v‖) = 2 := div_mul_cancel₀ _ h3.ne'
        nlinarith
      · simp only
        rw [norm_smul, Real.norm_of_nonneg h4.le, smul_smul]
        have : (1 + 2 / (δ - ‖v‖) * ‖v‖) / (δ * (2 / (δ - ‖v‖))) * δ / (1 + 2 / (δ - ‖v‖) * ‖v‖) * (2 / (δ - ‖v‖)) = 1 := by field_simp
        rw [this, one_smul]
    · rintro ⟨⟨v, s⟩, ⟨h1, h2, h3⟩, rfl⟩
      have h4 : 0 < 1 + ‖v‖ := by positivity
      refine ⟨hc v h1 _ (by positivity), ?_⟩
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ h4]
      have h5 : s * (δ * ‖v‖) ≤ 1 * (δ * ‖v‖) := mul_le_mul_of_nonneg_right (le_of_lt h3) (by positivity)
      show s * δ * ‖v‖ < δ * (1 + ‖v‖)
      linarith
  rw [h1]
  refine (hconn.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  exact ((continuous_snd.mul continuous_const).div (continuous_const.add continuous_fst.norm) fun q => (by positivity : (0 : ℝ) < 1 + ‖q.1‖).ne').smul continuous_fst

/-- if a flat map near the real point `r` agrees with `Φ` near points of `P + i Ω` as close to `r` as we like, then it agrees with `Φ` at all points of `P + i Ω` near `r` -/
theorem spread (hF : FlatSys Fl) {P Ω : Set (B → ℝ)} (hP : IsOpen P) (hc : Cone Ω) (hconn : IsPreconnected Ω) {f Φ : (B → ℂ) → T} (hΦ : ∀ w ∈ Tb P Ω, Fl Φ w) {r : B → ℝ} (hr : r ∈ P) (hf : Fl f (pt r 0))
    (h : ∃ᶠ w in 𝓝 (pt r 0), w ∈ Tb P Ω ∧ f =ᶠ[𝓝 w] Φ) : ∀ᶠ w in 𝓝 (pt r 0), w ∈ Tb P Ω → f w = Φ w := by
  have h1 : ∀ᶠ q : (B → ℝ) × (B → ℝ) in 𝓝 (r, 0), q.1 ∈ P ∧ Fl f (pt q.1 q.2) := ((continuous_fst.tendsto (r, (0 : B → ℝ))).eventually (hP.mem_nhds hr)).and ((pt_cont.tendsto (r, 0)).eventually (hF.ev f _ hf))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ q ∈ ball r δ ×ˢ (Ω ∩ ball 0 δ), q.1 ∈ P ∧ Fl f (pt q.1 q.2) := fun q hq => h2 q (by rw [mem_ball, Prod.dist_eq]; exact max_lt hq.1 hq.2.2)
  have h4 : IsPreconnected ((fun q : (B → ℝ) × (B → ℝ) => pt q.1 q.2) '' (ball r δ ×ˢ (Ω ∩ ball 0 δ))) := ((convex_ball r δ).isPreconnected.prod (cone_ball hc hconn hδ)).image _ pt_cont.continuousOn
  have h5 : ∀ᶠ w in 𝓝 (pt r 0), rp w ∈ ball r δ ∧ ip w ∈ ball (0 : B → ℝ) δ :=
    ((rp_cont.tendsto (pt r 0)).eventually (by rw [rp_pt]; exact ball_mem_nhds r hδ)).and ((ip_cont.tendsto (pt r 0)).eventually (by rw [ip_pt]; exact ball_mem_nhds 0 hδ))
  have h6 : ∀ w, rp w ∈ ball r δ ∧ ip w ∈ ball (0 : B → ℝ) δ → w ∈ Tb P Ω → w ∈ (fun q : (B → ℝ) × (B → ℝ) => pt q.1 q.2) '' (ball r δ ×ˢ (Ω ∩ ball 0 δ)) := fun w h7 h8 => ⟨(rp w, ip w), ⟨h7.1, h8.2, h7.2⟩, pt_eta w⟩
  obtain ⟨w₀, ⟨h7, h8⟩, h9⟩ := (h.and_eventually h5).exists
  have h10 := hF.eqOn h4 (f := f) (g := Φ) (by rintro _ ⟨q, hq, rfl⟩; exact (h3 q hq).2) (by rintro _ ⟨q, hq, rfl⟩; exact hΦ _ ⟨by rw [rp_pt]; exact (h3 q hq).1, by rw [ip_pt]; exact hq.2.1⟩) (h6 w₀ h9 h7) h8
  exact h5.mono fun w h11 h12 => (h10 w (h6 w h11 h12)).self_of_nhds

/-- germs that are locally constant along a path, flat along it, and equal to `Ψ` at the time 1, are equal to `Ψ` at all times `0 < t ≤ 1` at which `Ψ` is flat -/
theorem path_germ (hF : FlatSys Fl) {γ : ℝ → B → ℂ} (hγ : Continuous γ) {g : ℝ → (B → ℂ) → T} {Ψ : (B → ℂ) → T} (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, g t' =ᶠ[𝓝 (γ t')] g t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Fl (g t) (γ t)) (hΨ : ∀ t : ℝ, 0 < t → Fl Ψ (γ t)) (h1 : g 1 =ᶠ[𝓝 (γ 1)] Ψ) : ∀ t ∈ Ioc (0 : ℝ) 1, g t =ᶠ[𝓝 (γ t)] Ψ := by
  refine const_along isPreconnected_Ioc (p := fun t => g t =ᶠ[𝓝 (γ t)] Ψ) (fun t ht => ?_) (right_mem_Ioc.2 zero_lt_one) h1
  have h2 := (hloc t (Ioc_subset_Icc_self ht)).filter_mono (nhdsWithin_mono t (Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 1)))
  have hγt : Tendsto γ (𝓝[Ioc (0 : ℝ) 1] t) (𝓝 (γ t)) := (hγ.tendsto t).mono_left nhdsWithin_le_nhds
  by_cases h3 : g t =ᶠ[𝓝 (γ t)] Ψ
  · filter_upwards [h2, hγt.eventually (eventually_eventually_nhds.2 h3)] with t' h5 h6
    exact iff_of_true h3 (h5.trans h6)
  · have h4 : ∀ᶠ t' in 𝓝[Ioc (0 : ℝ) 1] t, ¬ g t =ᶠ[𝓝 (γ t')] Ψ := by
      rw [← not_frequently]
      exact fun h6 => h3 (hF.uniq _ _ _ (hg t (Ioc_subset_Icc_self ht)) (hΨ t ht.1) (hγt.frequently h6))
    filter_upwards [h2, h4] with t' h5 h6
    exact iff_of_false h3 fun h7 => h6 (h5.symm.trans h7)

set_option maxHeartbeats 1600000 in
/-- **THE NUMBERS.** For a point `r ∈ P`, `ν ≠ 0`, and a direction `y ∈ Ω` with `Λ(y) = 0` there are `k` and `ρ > 0` such that the discs have their points with `Im z ≥ 1/4` in `P + i Ω`, and all the other points of the circles `|z| = 1` and of the last disc `s = 1` over the open ball around `r + ν` -/
theorem numbers {P Ω : Set (B → ℝ)} (hP : IsOpen P) (hΩ : IsOpen Ω) (hc : Cone Ω) {r ν y : B → ℝ} (hr : r ∈ P) (hν : ν ≠ 0) (hy : y ∈ Ω) (h0 : lin ν y = 0) :
    ∃ k ρ : ℝ, 0 < ρ ∧ (∀ (s : ℝ) (z : ℂ), s ∈ Icc (0 : ℝ) 1 → ‖z‖ ≤ 1 → 1 / 4 ≤ z.im → Jd r ν y k ρ (s, z) ∈ Tb P Ω) ∧
      (∀ (s : ℝ) (z : ℂ), s ∈ Icc (0 : ℝ) 1 → ‖z‖ = 1 → z.im ≤ 1 / 4 → ∑ j, (rp (Jd r ν y k ρ (s, z)) j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ∑ j, (rp (Jd r ν y k ρ (1, z)) j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 := by
  set N : ℝ := ∑ j, ν j ^ 2 with hN
  set Y : ℝ := ∑ j, y j ^ 2 with hY
  have hN0 : 0 < N := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hν
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by have : ν j ≠ 0 := hj; positivity⟩
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => sq_nonneg _
  set k : ℝ := 3 * Y / N + 1 with hk
  have hk0 : 0 < k := by positivity
  have hkN : k * N = 3 * Y + N := by rw [hk]; field_simp
  obtain ⟨ε, hε, hεP⟩ : ∃ ε > 0, ∀ a b : ℝ, |a| < ε → |b| < ε → r + a • ν + b • y ∈ P := by
    have h1 : Continuous fun q : ℝ × ℝ => r + q.1 • ν + q.2 • y := by fun_prop
    have h2 : (fun q : ℝ × ℝ => r + q.1 • ν + q.2 • y) ⁻¹' P ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := h1.continuousAt.preimage_mem_nhds (by simpa using hP.mem_nhds hr)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
    refine ⟨ε, hε, fun a b ha hb => @h3 (a, b) ?_⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]; exact max_lt ha hb
  obtain ⟨η, hη, hηΩ⟩ : ∃ η > 0, ∀ a : ℝ, |a| < η → a • ν + y ∈ Ω := by
    have h1 : Continuous fun a : ℝ => a • ν + y := by fun_prop
    have h2 : (fun a : ℝ => a • ν + y) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) := h1.continuousAt.preimage_mem_nhds (by simpa using hΩ.mem_nhds hy)
    obtain ⟨η, hη, h3⟩ := Metric.mem_nhds_iff.1 h2
    exact ⟨η, hη, fun a ha => h3 (by rwa [mem_ball, Real.dist_eq, sub_zero])⟩
  obtain ⟨ρ, hρ0, hρ1, hρ2, hρ3, hρ4⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧ 7 * k * ρ ^ 2 < ε ∧ 16 * k * ρ < η ∧ 7 * k * ρ ^ 2 < 1 := by
    have h1 : ∀ᶠ ρ : ℝ in 𝓝 0, ρ < ε ∧ 7 * k * ρ ^ 2 < ε ∧ 16 * k * ρ < η ∧ 7 * k * ρ ^ 2 < 1 := by
      have c1 : Continuous fun ρ : ℝ => 7 * k * ρ ^ 2 := by fun_prop
      have c2 : Continuous fun ρ : ℝ => 16 * k * ρ := by fun_prop
      refine (gt_mem_nhds hε).and (((c1.tendsto 0).eventually (gt_mem_nhds (by simpa using hε))).and (((c2.tendsto 0).eventually (gt_mem_nhds (by simpa using hη))).and ((c1.tendsto 0).eventually (gt_mem_nhds (by simp)))))
    obtain ⟨ρ, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ρ, h3, h2⟩
  set κ : ℝ := k * ρ ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hB : ∀ (s : ℝ) (z : ℂ), ‖z‖ ≤ 1 → 3 / 8 ≤ qr s z → qr s z ≤ 7 → ∑ j, (rp (Jd r ν y k ρ (s, z)) j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 := fun s z hz h1 h2 => by
    rw [Jd_rp]
    refine in_ball h0 ?_
    have h3 : z.re ^ 2 ≤ 1 := by
      have := Complex.abs_re_le_norm z
      nlinarith [abs_nonneg z.re, sq_abs z.re]
    have h4 : κ * qr s z ≤ 1 := by nlinarith
    have h5 : (ρ * z.re) ^ 2 * Y ≤ ρ ^ 2 * Y := by rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg ρ) hY0]
    have h6 : κ * (3 / 8) * N ≤ κ * qr s z * (2 - κ * qr s z) * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN0.le
      have h7 : κ * (3 / 8) ≤ κ * qr s z := mul_le_mul_of_nonneg_left h1 hκ0.le
      have h8 : 0 ≤ κ * qr s z := by positivity
      nlinarith
    have h7 : ρ ^ 2 * Y < κ * (3 / 8) * N := by
      have : κ * (3 / 8) * N = ρ ^ 2 * (3 / 8 * (k * N)) := by rw [hκ]; ring
      rw [this, hkN]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    exact h5.trans_lt (h7.trans_le h6)
  have hS : ∀ (s : ℝ) (z : ℂ), s ∈ Icc (0 : ℝ) 1 → ‖z‖ ≤ 1 → 1 / 4 ≤ z.im → Jd r ν y k ρ (s, z) ∈ Tb P Ω := fun s z hs hz h1 => by
    have h2 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have h3 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    have h4 : z.re ^ 2 ≤ 1 := by nlinarith
    have h5 : z.im ^ 2 ≤ 1 := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [Jd_rp]
      refine hεP _ _ ?_ ?_
      · have h6 : |qr s z| ≤ 7 := by
          unfold qr; rw [abs_le]
          constructor <;> nlinarith [hs.1, hs.2]
        rw [abs_mul, abs_of_pos hκ0]
        calc κ * |qr s z| ≤ κ * 7 := mul_le_mul_of_nonneg_left h6 hκ0.le
          _ < ε := by rw [hκ]; linarith
      · rw [abs_mul, abs_of_pos hρ0]
        calc ρ * |z.re| ≤ ρ * 1 := mul_le_mul_of_nonneg_left (abs_le.2 h2) hρ0.le
          _ < ε := by linarith
    · rw [Jd_ip]
      have hS0 : 0 < ρ * z.im := by nlinarith
      have h6 : (κ * (2 * z.re * (z.im + 1))) • ν + (ρ * z.im) • y = (ρ * z.im) • ((κ * (2 * z.re * (z.im + 1)) / (ρ * z.im)) • ν + y) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hS0.ne']
      rw [h6]
      refine hc _ (hηΩ _ ?_) _ hS0
      rw [abs_div, abs_of_pos hS0, div_lt_iff₀ hS0, abs_mul, abs_of_pos hκ0]
      have h7 : |2 * z.re * (z.im + 1)| ≤ 4 := by
        rw [abs_le]; constructor <;> nlinarith
      calc κ * |2 * z.re * (z.im + 1)| ≤ κ * 4 := mul_le_mul_of_nonneg_left h7 hκ0.le
        _ = 16 * k * ρ * (ρ * (1 / 4)) := by rw [hκ]; ring
        _ < η * (ρ * (1 / 4)) := mul_lt_mul_of_pos_right hρ3 (by positivity)
        _ ≤ η * (ρ * z.im) := by gcongr
  refine ⟨k, ρ, hρ0, hS, fun s z hs hz h => ?_, fun z hz => ?_⟩
  · have h3 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
    have h4 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this; nlinarith
    refine hB s z hz.le ?_ ?_ <;> unfold qr <;> nlinarith [hs.1, hs.2]
  · have h2 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
    have h3 := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
    have h4 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
      have := Complex.sq_norm z
      rw [Complex.normSq_apply] at this; nlinarith [norm_nonneg z]
    refine hB 1 z hz ?_ ?_ <;> unfold qr <;> nlinarith

/-- **LEMMA K, for one cone.** `Φ` is flat on `P + i Ω`, `Ω` an open connected cone. `Ψ` is flat on `P + i Ω`, where it is equal to `Φ`, and at all points with real part in the open ball around `r + ν` with `r` on its boundary. If `y ∈ Ω` and `Λ(y) = 0`, `Λ = lin ν`,
then there is a flat map near the real point `r` that is equal to `Φ` at the points of `P + i Ω` near `r`. -/
theorem lemmaK (hF : FlatSys Fl) {P Ω : Set (B → ℝ)} (hP : IsOpen P) (hΩ : IsOpen Ω) (hc : Cone Ω) (hconn : IsPreconnected Ω) {Φ Ψ : (B → ℂ) → T} (hΨ : ∀ w ∈ Tb P Ω, Fl Ψ w) (hΦΨ : ∀ w ∈ Tb P Ω, Ψ w = Φ w)
    {r ν y : B → ℝ} (hr : r ∈ P) (hν : ν ≠ 0) (hball : ∀ w, ∑ j, (rp w j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 → Fl Ψ w) (hy : y ∈ Ω) (h0 : lin ν y = 0) :
    ∃ f, Fl f (pt r 0) ∧ ∀ᶠ w in 𝓝 (pt r 0), w ∈ Tb P Ω → f w = Φ w := by
  obtain ⟨k, ρ, hρ0, hS, hB1, hB2⟩ := numbers hP hΩ hc hr hν hy h0
  have hb1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → Fl Ψ (Jd r ν y k ρ (s, z)) := fun s hs z hz => by
    rcases le_total (1 / 4) z.im with h | h
    · exact hΨ _ (hS s z hs hz.le h)
    · exact hball _ (hB1 s z hs hz h)
  obtain ⟨G, hG1, hG2⟩ := hF.disc Ψ (Jd r ν y k ρ) (Jd_cont _ _ _ _ _) (Jd_diff _ _ _ _ _) hb1 fun z hz => hball _ (hB2 z hz)
  let p : ℝ → ℝ × ℂ := fun t => ((t ^ 2 + 2 * t) / 4, (t : ℂ) * Complex.I)
  have hpc : Continuous p := by fun_prop
  have hpS : ∀ t ∈ Icc (0 : ℝ) 1, (p t).1 ∈ Icc (0 : ℝ) 1 ∧ ‖(p t).2‖ ≤ 1 := fun t ht => by
    refine ⟨⟨by have := ht.1; positivity, by show (t ^ 2 + 2 * t) / 4 ≤ 1; nlinarith [ht.1, ht.2]⟩, ?_⟩
    show ‖(t : ℂ) * Complex.I‖ ≤ 1
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hJp : ∀ t : ℝ, Jd r ν y k ρ (p t) = pt r ((ρ * t) • y) := fun t => by
    rw [← pt_eta (Jd r ν y k ρ (p t)), Jd_rp, Jd_ip]
    have h1 : ((t : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ((t : ℂ) * Complex.I).im = t := by simp
    rw [h1, h2]
    have h3 : qr ((t ^ 2 + 2 * t) / 4) ((t : ℂ) * Complex.I) = 0 := by unfold qr; rw [h1, h2]; ring
    rw [h3]; congr 1 <;> simp
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ t' in 𝓝[Icc (0 : ℝ) 1] t, G (p t') =ᶠ[𝓝 (Jd r ν y k ρ (p t'))] G (p t) := fun t ht => by
    have h1 : Tendsto p (𝓝[Icc (0 : ℝ) 1] t) (𝓝[Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1] (p t)) :=
      (hpc.continuousWithinAt).tendsto_nhdsWithin fun t' ht' => ⟨(hpS t' ht').1, by rw [mem_closedBall, dist_zero_right]; exact (hpS t' ht').2⟩
    exact h1.eventually (hG1 _ (hpS t ht).1 _ (hpS t ht).2).2
  have hflG : ∀ t ∈ Icc (0 : ℝ) 1, Fl (G (p t)) (Jd r ν y k ρ (p t)) := fun t ht => (hG1 _ (hpS t ht).1 _ (hpS t ht).2).1
  have hJT : ∀ t : ℝ, 0 < t → Jd r ν y k ρ (p t) ∈ Tb P Ω := fun t ht => by
    rw [hJp]; exact ⟨by rw [rp_pt]; exact hr, by rw [ip_pt]; exact hc y hy _ (by positivity)⟩
  have hJc : Continuous fun t => Jd r ν y k ρ (p t) := (Jd_cont _ _ _ _ _).comp hpc
  have hJ0 : Jd r ν y k ρ (p 0) = pt r 0 := by rw [hJp, mul_zero, zero_smul]
  have hSall := path_germ hF hJc hloc hflG (fun t ht => hΨ _ (hJT t ht)) (hG2 _ (hpS 1 (right_mem_Icc.2 zero_le_one)).1 _ (by simp))
  refine ⟨G (p 0), hJ0 ▸ hflG 0 (left_mem_Icc.2 zero_le_one), ?_⟩
  refine spread hF hP hc hconn (fun w hw => hF.congr _ _ _ (hΨ w hw) ?_) hr (hJ0 ▸ hflG 0 (left_mem_Icc.2 zero_le_one)) ?_
  · filter_upwards [(tb_open hP hΩ).mem_nhds hw] with v hv using hΦΨ v hv
  · have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Jd r ν y k ρ (p t) ∈ Tb P Ω ∧ G (p 0) =ᶠ[𝓝 (Jd r ν y k ρ (p t))] Φ := by
      have h2 := hloc 0 (left_mem_Icc.2 zero_le_one)
      rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at h2
      filter_upwards [h2.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self), Ioc_mem_nhdsGT zero_lt_one] with t h3 h4
      refine ⟨hJT t h4.1, h3.symm.trans ((hSall t h4).trans ?_)⟩
      filter_upwards [(tb_open hP hΩ).mem_nhds (hJT t h4.1)] with v hv using hΦΨ v hv
    have h2 : Tendsto (fun t => Jd r ν y k ρ (p t)) (𝓝[>] 0) (𝓝 (pt r 0)) := by
      have := hJc.tendsto 0
      rw [hJ0] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h2.frequently h1.frequently

end Disc

end RAY

namespace RAY

open Set Metric Filter Topology

section Fam

variable {B : Type} [Fintype B] {T : Type*} {Fl : ((B → ℂ) → T) → (B → ℂ) → Prop} {C S : ℝ → T → T}

variable {ι : Type*} {Φ : ι → (B → ℂ) → T} {P : Set (B → ℝ)} {K : ι → Set (B → ℝ)}

/-- THE INPUT for a finite family: `P` is an open cone of real points; for each `i`, `K_i` is a non-empty open connected cone of directions and `Φ_i` is flat on `P + i K_i` -/
structure Input (Fl : ((B → ℂ) → T) → (B → ℂ) → Prop) (Φ : ι → (B → ℂ) → T) (P : Set (B → ℝ)) (K : ι → Set (B → ℝ)) : Prop where
  Po : IsOpen P
  Pc : Cone P
  Ko : ∀ i, IsOpen (K i)
  Kc : ∀ i, Cone (K i)
  Kn : ∀ i, (K i).Nonempty
  Kp : ∀ i, IsPreconnected (K i)
  fl : ∀ i, ∀ w ∈ Tb P (K i), Fl (Φ i) w

/-- the bad set is closed in `P` -/
theorem bad_closed [Finite ι] (hF : FlatSys Fl) (h : Input Fl Φ P K) : ∃ F, IsClosed F ∧ Bad Fl Φ P K = P ∩ F := by
  refine ⟨{r | Known Fl Φ P K r}ᶜ, (isOpen_iff_mem_nhds.2 fun r hr => ?_).isClosed_compl, ?_⟩
  · exact Known.ev hF hr
  · ext r; rfl

theorem scA_rp (t : ℝ) (w : B → ℂ) : rp (scA t w) = Real.exp t • rp w := by funext j; simp [rp, scA, ← Complex.ofReal_exp]

theorem scA_ip (t : ℝ) (w : B → ℂ) : ip (scA t w) = Real.exp t • ip w := by funext j; simp [ip, scA, ← Complex.ofReal_exp]

theorem scA_pt (t : ℝ) (r y : B → ℝ) : scA t (pt r y) = pt (Real.exp t • r) (Real.exp t • y) := by
  rw [← pt_eta (scA t (pt r y)), scA_rp, scA_ip, rp_pt, ip_pt]

/-- the scalings carry known points to known points -/
theorem Known.scale (hS : ActSys Fl scA S) (h : Input Fl Φ P K) {r : B → ℝ} (hr : Known Fl Φ P K r) (t : ℝ) : Known Fl Φ P K (Real.exp t • r) := by
  obtain ⟨f, hf, hfi⟩ := hr
  have h1 : scA (-t) (pt (Real.exp t • r) 0) = pt r 0 := by
    rw [scA_pt, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_zero]
  refine ⟨fun v => S t (f (scA (-t) v)), hS.move f _ t (by rw [h1]; exact hf), fun i => ?_⟩
  have h2 : Tendsto (fun w => scA (-t) w) (𝓝 (pt (Real.exp t • r) 0)) (𝓝 (pt r 0)) := by
    have := (hS.Acont.comp (Continuous.prodMk_right (-t))).tendsto (pt (Real.exp t • r) 0)
    simp only [Function.comp_apply, h1] at this
    exact this
  filter_upwards [h2.eventually (hfi i)] with w h3 h4
  have h5 : ∀ s, scA s w ∈ Tb P (K i) := fun s => ⟨by rw [scA_rp]; exact h.Pc _ h4.1 _ (Real.exp_pos _), by rw [scA_ip]; exact h.Kc i _ h4.2 _ (Real.exp_pos _)⟩
  show S t (f (scA (-t) w)) = Φ i w
  rw [h3 (h5 _)]
  exact hS.along fun s _ => h.fl i _ (h5 _)

/-- the bad set is invariant under the scalings -/
theorem bad_scale (hS : ActSys Fl scA S) (h : Input Fl Φ P K) : ∀ r ∈ Bad Fl Φ P K, ∀ s : ℝ, 0 < s → s • r ∈ Bad Fl Φ P K := fun r hr s hs => by
  refine ⟨h.Pc r hr.1 s hs, fun hk => hr.2 ?_⟩
  have := hk.scale hS h (-Real.log s)
  rwa [Real.exp_neg, Real.exp_log hs, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at this

/-- **THE RAY LEMMA.** An open ball of known real points touches the bad set at `r`, with the normal form `Λ = lin ν`. Then `Λ(r) = 0`, and `Λ` has no zero on any of the cones `K_i`. -/
theorem ray [Finite ι] (hF : FlatSys Fl) (hA : ActSys Fl flA C) (hS : ActSys Fl scA S) (h : Input Fl Φ P K) {r ν : B → ℝ} (ht : Touch P (Bad Fl Φ P K) r ν) : lin ν r = 0 ∧ ∀ i, ∀ y ∈ K i, lin ν y ≠ 0 := by
  classical
  refine ⟨ht.cone (bad_scale hS h), fun i y hy h0 => ht.1.2 ?_⟩
  have : Nonempty ι := ⟨i⟩
  have hr : r ∈ P := ht.1.1
  have hknown : ∀ x : B → ℝ, ∑ j, (x j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 → x ∈ P ∧ Known Fl Φ P K x := fun x hx => by
    obtain ⟨h1, h2⟩ := ht.2.2 x hx
    exact ⟨h1, by by_contra h3; exact h2 ⟨h1, h3⟩⟩
  obtain ⟨Ψ, h1, h2⟩ := extend hF hA h.Po h.Ko h.Kc h.Kn h.fl
  let Ψ' : (B → ℂ) → T := fun w => if w ∈ Tb P (K i) then Φ i w else Ψ w
  have h3 : ∀ w ∈ Tb P (K i), Ψ' w = Φ i w := fun w hw => ite_eq_left hw
  have h4 : ∀ w ∈ Tb P (K i), Fl Ψ' w := fun w hw => hF.congr _ _ _ (h.fl i w hw) (by
    filter_upwards [(tb_open h.Po (h.Ko i)).mem_nhds hw] with v hv using (h3 v hv).symm)
  have h5 : ∀ w, ∑ j, (rp w j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 → Fl Ψ' w := fun w hw => by
    refine hF.congr _ _ _ (h1 w (hknown _ hw).1 (hknown _ hw).2) ?_
    have h6 : ∀ᶠ v in 𝓝 w, ∑ j, (rp v j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 := by
      have : Continuous fun v : B → ℂ => ∑ j, (rp v j - (r j + ν j)) ^ 2 := by unfold rp; fun_prop
      exact this.continuousAt.eventually (gt_mem_nhds hw)
    filter_upwards [h6] with v hv
    by_cases h7 : v ∈ Tb P (K i)
    · rw [h3 v h7]; exact h2 i v h7 (hknown _ hv).2
    · exact (ite_eq_right h7).symm
  obtain ⟨f, hf, hfi⟩ := lemmaK hF h.Po (h.Ko i) (h.Kc i) (h.Kp i) h4 h3 hr ht.2.1 h5 hy h0
  refine ⟨f, hf, fun j => spread hF h.Po (h.Kc j) (h.Kp j) (h.fl j) hr hf ?_⟩
  have h6 : Tendsto (fun t : ℝ => pt (r + t • ν) 0) (𝓝[>] 0) (𝓝 (pt r 0)) := by
    have h7 : Continuous fun t : ℝ => pt (r + t • ν) 0 := pt_cont.comp (show Continuous fun t : ℝ => (r + t • ν, (0 : B → ℝ)) by fun_prop)
    have := h7.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine frequently_frequently_nhds.1 (h6.frequently (Eventually.frequently ?_))
  have hN : 0 < ∑ j, ν j ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ht.2.1
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by have : ν j ≠ 0 := hj; positivity⟩
  filter_upwards [h6.eventually ((hF.ev f _ hf).and hfi.eventually_nhds), Ioo_mem_nhdsGT zero_lt_one] with t ⟨h7, h8⟩ ht1
  have h9 : ∑ j, ((r + t • ν) j - (r j + ν j)) ^ 2 < ∑ j, ν j ^ 2 := by
    have : ∑ j, ((r + t • ν) j - (r j + ν j)) ^ 2 = (1 - t) ^ 2 * ∑ j, ν j ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]
    have h10 : (1 - t) ^ 2 < 1 := by nlinarith [ht1.1, ht1.2]
    nlinarith
  obtain ⟨hP', g, hg, hgi⟩ := hknown _ h9
  have h10 : f =ᶠ[𝓝 (pt (r + t • ν) 0)] g := hF.side h.Po (h.Ko i) (h.Kc i) (h.Kn i) hP' h7 hg (by
    filter_upwards [h8, hgi i] with w h11 h12 h13; rw [h11 h13, h12 h13])
  obtain ⟨y', hy'⟩ := h.Kn j
  refine (path_lim (r + t • ν) y').frequently (Eventually.frequently ?_)
  filter_upwards [(path_lim (r + t • ν) y').eventually (h10.eventually_nhds.and (hgi j).eventually_nhds), self_mem_nhdsWithin] with s h11 h12
  have h13 : pt (r + t • ν) (s • y') ∈ Tb P (K j) := ⟨by rw [rp_pt]; exact hP', by rw [ip_pt]; exact h.Kc j y' hy' s h12⟩
  refine ⟨h13, ?_⟩
  filter_upwards [h11.1, h11.2, (tb_open h.Po (h.Ko j)).mem_nhds h13] with w h14 h15 h16
  rw [h14, h15 h16]

theorem all_known [DecidableEq B] [Finite ι] (hF : FlatSys Fl) (hA : ActSys Fl flA C) (hS : ActSys Fl scA S) (h : Input Fl Φ (Pos B) K) (i₁ i₂ : ι) {J₁ J₂ : Set B} (hJ : J₁ ∪ J₂ = univ) {c₁ c₂ : ℝ} (hc₁ : c₁ = 1 ∨ c₁ = -1) (hc₂ : c₂ = 1 ∨ c₂ = -1)
    (hK₁ : ∀ j ∈ J₁, Pi.single j c₁ ∈ closure (K i₁)) (hK₂ : ∀ j ∈ J₂, Pi.single j c₂ ∈ closure (K i₂)) {q : B → ℝ} (hq1 : ∀ j ∈ J₁ ∩ J₂, 0 < q j) (hq0 : ∀ j ∉ J₁ ∩ J₂, q j = 0)
    (hq : ∀ᶠ x in 𝓝 q, x ∈ Pos B → Known Fl Φ (Pos B) K x) : ∀ r ∈ Pos B, Known Fl Φ (Pos B) K r := by
  obtain ⟨F, hF1, hF2⟩ := bad_closed hF h
  have h1 : Bad Fl Φ (Pos B) K = ∅ := two_cones hF1 hF2 (bad_scale hS h) (h.Kp i₁) (h.Kp i₂) hJ hc₁ hc₂ hK₁ hK₂ (fun r ν ht => ⟨(ray hF hA hS h ht.touch).2 i₁, (ray hF hA hS h ht.touch).2 i₂⟩) hq1 hq0 (hq.mono fun x hx hb => hb.2 (hx hb.1))
  intro r hr
  by_contra h2
  exact (h1 ▸ (⟨hr, h2⟩ : r ∈ Bad Fl Φ (Pos B) K) : r ∈ (∅ : Set (B → ℝ)))

/-- **THE FULL TUBE** from the known real points -/
theorem full_tube [Finite ι] [Nonempty ι] (hF : FlatSys Fl) (hA : ActSys Fl flA C) (h : Input Fl Φ P K) (hk : ∀ r ∈ P, Known Fl Φ P K r) :
    ∃ Ψ : (B → ℂ) → T, (∀ w, rp w ∈ P → Fl Ψ w) ∧ ∀ i, ∀ w ∈ Tb P (K i), Ψ w = Φ i w := by
  obtain ⟨Ψ, h1, h2⟩ := extend hF hA h.Po h.Ko h.Kc h.Kn h.fl
  exact ⟨Ψ, fun w hw => h1 w hw (hk _ hw), fun i w hw => h2 i w hw (hk _ hw.1)⟩

end Fam

end RAY

open Topology Filter Set

namespace RAYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem IsEdgeBasism frame_an frame_inv near_lift near_right eq_near uniq_cont)

open HREALM (IsRealFormm)

open CLMAXI (rv rv_emb ev_iff)

open CLDISC (vc_cont)

section Str

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)

local notation "V" => (B → ℂ)

/-- the frames of level `m` at a point of `ℂ^n` -/
def FrWm (z : V) (g : V → V) : Prop := CLSOL.prodF cs z ≠ 0 ∧ (∀ i, IsSolm cs χ m (fun w => g w i) z) ∧ (fderiv ℂ g z).IsInvertible

theorem frW_iff (e : Reg cs) (g : V → V) : FrWm cs χ m (vc cs e.1) g ↔ IsFramem cs χ m g e := ⟨fun h => h.2, fun h => ⟨(CLJOIN.prodF_reg cs e.1).2 e.2, h⟩⟩

theorem flatW (hM : IsIrreducible M) : CLJOIN.IsFlatStr {z : V | CLSOL.prodF cs z ≠ 0} (FrWm cs χ m) := by
  refine ⟨fun z g h => h.1, fun z₀ hz₀ => ?_⟩
  have hUo : IsOpen {z : V | CLSOL.prodF cs z ≠ 0} := isOpen_ne_fun (CLJOIN.prodF_diff cs).continuous continuous_const
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z₀ hz₀
  set N := Metric.ball z₀ r with hN
  have hNo : IsOpen N := Metric.isOpen_ball
  have hNc : Convex ℝ N := convex_ball _ _
  have hNm : CLSOL.NoMirror cs N := fun z hz => (CLJOIN.prodF_iff cs z).1 (hrU hz)
  have h0 : z₀ ∈ N := Metric.mem_ball_self hr
  let p : Module.Basis B ℂ (SOLM.Sol cs χ m N) := ((Pi.basisFun ℂ B).dualBasis.map (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ))).map (SOLM.gradE cs χ m hM hNo hNc hNm h0).symm
  let g₀ : V → V := fun y i => (p i).1 y
  have hg₀ : ∀ z ∈ N, AnalyticAt ℂ g₀ z := fun z hz => AnalyticAt.pi fun i => ((p i).2.1 z hz).1
  have hinv : ∀ z ∈ N, (fderiv ℂ g₀ z).IsInvertible := fun z hz => SOLM.frame_inv cs χ m hM hNo hNc hNm p hz
  refine ⟨g₀, ?_⟩
  filter_upwards [hNo.mem_nhds h0] with z hz
  refine ⟨hrU hz, hg₀ z hz, hinv z hz, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨-, h1, a, ha⟩
    have h2 : ∀ i, ∃ c : B → ℂ, (fun w => g w i) =ᶠ[𝓝 z] fun w => ∑ k, c k * g₀ w k := fun i => by
      obtain ⟨F, ⟨hF, hFe⟩, -⟩ := SOLM.germ_ex cs χ m hM hNo hNc hNm hz (h1 i)
      refine ⟨fun k => p.repr ⟨F, hF⟩ k, hFe.symm.trans (Eventually.of_forall fun w => ?_)⟩
      have h3 := congrArg (fun f : SOLM.Sol cs χ m N => f.1 w) (p.sum_repr ⟨F, hF⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
      exact h3.symm
    choose c hc using h2
    let L : V →L[ℂ] V := (Matrix.toLin' (Matrix.of c)).toContinuousLinearMap
    have hL : g =ᶠ[𝓝 z] fun w => L (g₀ w) := by
      filter_upwards [eventually_all.2 hc] with w hw
      funext i
      rw [hw i]
      show _ = (Matrix.toLin' (Matrix.of c)) (g₀ w) i
      rw [Matrix.toLin'_apply]; rfl
    have hD : fderiv ℂ g z = L ∘L fderiv ℂ g₀ z := by
      rw [hL.fderiv_eq]
      exact (L.hasFDerivAt.comp z (hg₀ z hz).differentiableAt.hasFDerivAt).fderiv
    obtain ⟨b, hb⟩ := hinv z hz
    have hT : ((b.symm.trans a : V ≃L[ℂ] V) : V →L[ℂ] V) = L := by
      ext w : 1
      show a (b.symm w) = L w
      have h3 := congrArg (fun D : V →L[ℂ] V => D (b.symm w)) hD
      rw [← ha, ← hb] at h3
      simpa using h3
    exact ⟨b.symm.trans a, hL.trans (Eventually.of_forall fun w => (congrArg (fun D : V →L[ℂ] V => D (g₀ w)) hT).symm)⟩
  · rintro ⟨T, hT⟩
    refine ⟨hrU hz, fun i => ?_, ?_⟩
    · let F : SOLM.Sol cs χ m N := ∑ k, T (Pi.single k 1) i • p k
      refine SOLM.isSol_congr cs χ m (f := F.1) ?_ (F.2.1 z hz)
      filter_upwards [hT] with w hw
      rw [hw]
      have h3 : F.1 w = ∑ k, T (Pi.single k 1) i * g₀ w k := by
        simp only [F, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
      rw [h3]
      conv_rhs => rw [← Finset.univ_sum_single (g₀ w), map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 : (Pi.single k (g₀ w k) : V) = g₀ w k • Pi.single k 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h4, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · obtain ⟨b, hb⟩ := hinv z hz
      refine ⟨b.trans T, ?_⟩
      rw [hT.fderiv_eq]
      have h3 : HasFDerivAt (fun w => T (g₀ w)) ((T : V →L[ℂ] V) ∘L fderiv ℂ g₀ z) z := (T : V →L[ℂ] V).hasFDerivAt.comp z (hg₀ z hz).differentiableAt.hasFDerivAt
      rw [h3.fderiv, ← hb]; rfl

variable {cs χ m}

variable {f f' : (B → ℂ) → Orb cs} {p : B → ℂ} {e : Reg cs} {g g' : (B → ℂ) → B → ℂ}

/-- two frames with the same derivative at one point have the same germ -/
theorem frame_eq_fd (hM : IsIrreducible M) (h : IsFramem cs χ m g e) (h' : IsFramem cs χ m g' e) (hd : fderiv ℂ g (vc cs e.1) = fderiv ℂ g' (vc cs e.1)) : g =ᶠ[𝓝 (vc cs e.1)] g' := by
  have h0 := (frW_iff cs χ m e g).2 h
  have h0' := (frW_iff cs χ m e g').2 h'
  obtain ⟨g₀, hg₀⟩ := (flatW cs χ m hM).2 _ ((flatW cs χ m hM).1 _ _ h0)
  obtain ⟨-, h1, h2, h3⟩ := hg₀.self_of_nhds
  obtain ⟨T, hT⟩ := (h3 g).1 h0
  obtain ⟨T', hT'⟩ := (h3 g').1 h0'
  have h4 : ∀ T : (B → ℂ) ≃L[ℂ] (B → ℂ), fderiv ℂ (fun w => T (g₀ w)) (vc cs e.1) = (T : (B → ℂ) →L[ℂ] (B → ℂ)) ∘L fderiv ℂ g₀ (vc cs e.1) := fun T =>
    ((T : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp _ h1.differentiableAt.hasFDerivAt).fderiv
  rw [hT.fderiv_eq, hT'.fderiv_eq, h4, h4] at hd
  have h5 : T = T' := ContinuousLinearEquiv.coe_injective (CLJOIN.equiv_ext h2 hd)
  subst h5
  exact hT.trans hT'.symm

theorem tframe_ev (h : TFramem cs χ m f p e g) : ∀ᶠ q : (B → ℂ) × Reg cs in 𝓝 (p, e), f q.1 = oc cs q.2 → TFramem cs χ m f q.1 q.2 g := by
  filter_upwards [h.2.2.eventually_nhds, (continuous_snd.tendsto (p, e)).eventually (FLOWM.frame_ev h.2.1)] with q h1 h2 h3
  exact ⟨h3, h2, h1⟩

theorem tframe_val (h : TFramem cs χ m f p e g) : g (vc cs e.1) = p := h.2.2.self_of_nhds h.1

/-- the germ of the frame of a map is unique -/
theorem tframe_germ (h : TFramem cs χ m f p e g) (h' : TFramem cs χ m f p e g') (hc : ContinuousAt f p) : g =ᶠ[𝓝 (vc cs e.1)] g' := by
  refine ev_iff.1 ?_
  have h6 : Tendsto (fun e' : Reg cs => (g (vc cs e'.1), e')) (𝓝 e) (𝓝 (p, e)) := by
    have := (frame_an h.2.1).continuousAt.tendsto.comp (vc_cont.tendsto e)
    rw [tframe_val h] at this
    exact this.prodMk_nhds tendsto_id
  filter_upwards [(near_right h hc).2, h6.eventually h'.2.2] with e' h1 h2
  exact (h2 h1).symm

theorem TFramem_congr (h : TFramem cs χ m f p e g) (hE : f =ᶠ[𝓝 p] f') : TFramem cs χ m f' p e g := by
  refine ⟨hE.self_of_nhds.symm.trans h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, (continuous_fst.tendsto (p, e)).eventually hE] with q h1 h2 h3
  exact h1 (h2.trans h3)

open Classical in
/-- the derivative of the frame of `f` at the lift `e` of `f(p)` -/
noncomputable def Fd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (f : (B → ℂ) → Orb cs) (p : B → ℂ) (e : Reg cs) : (B → ℂ) →L[ℂ] (B → ℂ) :=
  if h : ∃ g, TFramem cs χ m f p e g then fderiv ℂ h.choose (vc cs e.1) else 0

theorem Fd_eq (h : TFramem cs χ m f p e g) (hc : ContinuousAt f p) : Fd cs χ m f p e = fderiv ℂ g (vc cs e.1) := by
  have h1 : ∃ g, TFramem cs χ m f p e g := ⟨g, h⟩
  rw [Fd, dite_eq_left h1]
  exact (tframe_germ h1.choose_spec h hc).fderiv_eq

/-- a continuous lift of `f ∘ Q` is a flat lift of `Q`, with the derivatives of the frames of `f` -/
theorem lift_of_flat {P : Type*} [TopologicalSpace P] {Q : P → B → ℂ} {S : Set P} {x : P → Reg cs} (hQ : ContinuousOn Q S) (hx : ContinuousOn x S) (h : ∀ q ∈ S, f (Q q) = oc cs (x q))
    (hf : ∀ q ∈ S, ContinuousAt f (Q q) ∧ ∃ g, TFramem cs χ m f (Q q) (x q) g) : CLJOIN.IsLift (FrWm cs χ m) Q S (fun q => vc cs (x q).1) fun q => Fd cs χ m f (Q q) (x q) := fun q hq => by
  obtain ⟨-, g, hg⟩ := hf q hq
  refine ⟨vc_cont.continuousAt.comp_continuousWithinAt (hx q hq), g, (frW_iff cs χ m _ g).2 hg.2.1, ?_⟩
  have h1 : Tendsto (fun q' => (Q q', x q')) (𝓝[S] q) (𝓝 (Q q, x q)) := (hQ q hq).tendsto.prodMk_nhds (hx q hq).tendsto
  filter_upwards [h1.eventually hg.2.2, h1.eventually (tframe_ev hg), self_mem_nhdsWithin] with q' h2 h3 h4
  exact ⟨h2 (h q' h4), (Fd_eq (h3 (h q' h4)) (hf q' h4).1).symm⟩

/-- a lift in `ℂ^n` is a lift in the regular points -/
theorem rlift_of {P : Type*} [TopologicalSpace P] {Q : P → V} {S : Set P} {x : P → V} {N : P → V →L[ℂ] V} (h : CLJOIN.IsLift (FrWm cs χ m) Q S x N) (e₀ : Reg cs) : ∃ X : P → Reg cs, (∀ p ∈ S, vc cs (X p).1 = x p) ∧
    ∀ p ∈ S, ContinuousWithinAt X S p ∧ ∃ g, IsFramem cs χ m g (X p) ∧ ∀ᶠ p' in 𝓝[S] p, g (vc cs (X p').1) = Q p' ∧ fderiv ℂ g (vc cs (X p').1) = N p' := by
  classical
  have h1 : ∀ p ∈ S, (vcH cs).symm (x p) ∈ Reg cs := fun p hp => by
    obtain ⟨-, g, hg, -⟩ := h p hp
    rw [← CLJOIN.prodF_reg, ← vcH_apply, Homeomorph.apply_symm_apply]; exact hg.1
  let X : P → Reg cs := fun p => if hp : p ∈ S then ⟨_, h1 p hp⟩ else e₀
  have h2 : ∀ p ∈ S, vc cs (X p).1 = x p := fun p hp => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left hp, ← vcH_apply]; exact (vcH cs).apply_symm_apply _
  refine ⟨X, h2, fun p hp => ?_⟩
  obtain ⟨h3, g, h4, h5⟩ := CLJOIN.At.congr (h p hp) hp (eventually_nhdsWithin_of_forall fun p' hp' => ⟨(h2 p' hp').symm, rfl⟩ : ∀ᶠ p' in 𝓝[S] p, x p' = vc cs (X p').1 ∧ N p' = N p')
  exact ⟨(CLJOIN.vc_emb cs).continuousWithinAt_iff.2 h3, g, (frW_iff cs χ m _ g).1 h4, h5⟩

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem real_germ (hR : IsRealFormm cs χ m R) {φ ψ : (B → ℂ) → ℂ} (h : φ ∈ R e) (hE : φ =ᶠ[𝓝 (vc cs e.1)] ψ) : ψ ∈ R e := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds φ).1 h
  exact (hq.self_of_nhds ψ).2 ⟨c, by filter_upwards [hc, hE] with z h1 h2; rw [← h2, h1]⟩

/-- `φ ∈ R(e')` is locally constant in `e'` -/
theorem real_const (hR : IsRealFormm cs χ m R) {φ : (B → ℂ) → ℂ} (hφ : AnalyticAt ℂ φ (vc cs e.1)) : ∀ᶠ e' in 𝓝 e, (φ ∈ R e' ↔ φ ∈ R e) := by
  obtain ⟨q, hq, hq2⟩ := hR.1 e
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.eventually_analyticAt.and (eventually_all.2 fun i => (hq.1 i).1.eventually_analyticAt))
  filter_upwards [hq2, (vc_cont.tendsto e).eventually (Metric.ball_mem_nhds _ hρ)] with e' h2 h3
  rw [h2, hq2.self_of_nhds]
  have h4 : ∀ c : B → ℝ, AnalyticOnNhd ℂ (fun z => ∑ i, (c i : ℂ) * q z i) (Metric.ball (vc cs e.1) ρ) := fun c z hz => Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((h1 z hz).2 i)
  have h5 : AnalyticOnNhd ℂ φ (Metric.ball (vc cs e.1) ρ) := fun z hz => (h1 z hz).1
  have h6 : IsPreconnected (Metric.ball (vc cs e.1) ρ) := (convex_ball _ _).isPreconnected
  refine exists_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds _ hρ] with z hz using h5.eqOn_of_preconnected_of_eventuallyEq (h4 c) h6 h3 h hz
  · filter_upwards [Metric.isOpen_ball.mem_nhds h3] with z hz using h5.eqOn_of_preconnected_of_eventuallyEq (h4 c) h6 (Metric.mem_ball_self hρ) h hz

/-- a frame in the real form at one lift gives a frame in the real form at each other lift -/
theorem frame_lift (hR : IsRealFormm cs χ m R) {e' : Reg cs} (h : TFramem cs χ m f p e g) (hr : ∀ i, (fun z => g z i) ∈ R e) (he : oc cs e = oc cs e') : ∃ g', TFramem cs χ m f p e' g' ∧ ∀ i, (fun z => g' z i) ∈ R e' := by
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
  obtain ⟨a, ha⟩ := (oc_eq cs).1 he
  have hv : LINEZ.gC cs a (vc cs e'.1) = vc cs e.1 := by rw [LINEZ.gC_vc, ha]
  have h7 : a • e' = e := Subtype.ext ha
  refine ⟨fun z => g (LINEZ.gC cs a z), ⟨h1.trans he, ⟨fun i => ?_, ?_⟩, ?_⟩, fun i => ?_⟩
  · exact ORTHM.sol_gC cs m a (f := fun z => g z i) (by rw [hv]; exact h2 i)
  · obtain ⟨E, hE⟩ := h3
    refine ⟨(CLORTH.gE cs a).trans E, ?_⟩
    have h5 : HasFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (LINEZ.gC cs a (vc cs e'.1)) := by
      rw [hv, hE]; exact (differentiableAt_pi.2 fun i => (h2 i).1.differentiableAt).hasFDerivAt
    exact (h5.comp (vc cs e'.1) (LINEZ.gC cs a).hasFDerivAt).fderiv.symm
  · have h6 : Continuous fun p : (B → ℂ) × Reg cs => (p.1, a • p.2) := continuous_fst.prodMk ((continuous_const_smul a).comp continuous_snd)
    have h8 := h6.tendsto (p, e')
    simp only [h7] at h8
    filter_upwards [h8.eventually h4] with p h9 h10
    have h11 : oc cs (a • p.2) = oc cs p.2 := (oc_eq cs).2 ⟨a, rfl⟩
    have h12 := h9 (h10.trans h11.symm)
    show g (LINEZ.gC cs a (vc cs p.2.1)) = p.1
    rw [LINEZ.gC_vc]; exact h12
  · exact hR.2 a e' (fun z => g z i) _ (by rw [h7]; exact hr i) (Eventually.of_forall fun e'' => by show g (LINEZ.gC cs a (vc cs e'')) i = _; rw [LINEZ.gC_vc])

/-- **a frame in the real form is the frame of a tube near its value** -/
theorem germ_ex (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (hg : IsFramem cs χ m g e) (hr : ∀ i, (fun z => g z i) ∈ R e) : ∃ Γ, Flm cs χ m R Γ (g (vc cs e.1)) ∧ TFramem cs χ m Γ (g (vc cs e.1)) e g := by
  obtain ⟨H, hH1, hH2⟩ := frame_inv hg
  obtain ⟨U, hU, hinj⟩ := CLCOVER.oc_inj (cs := cs) hM χ e
  have hev : ∀ᶠ e' in 𝓝 e, e' ∈ U ∧ rv cs e' ∈ H.source ∧ IsFramem cs χ m g e' ∧ ∀ i, (fun z => g z i) ∈ R e' :=
    Filter.Eventually.and (p := fun e' => e' ∈ U) hU ((ev_iff.2 (H.open_source.mem_nhds hH1)).and ((FLOWM.frame_ev hg).and (eventually_all.2 fun i => (real_const hR (hg.1 i).1).mono fun e' h => h.2 (hr i))))
  obtain ⟨O, hO, hOo, heO⟩ := eventually_nhds_iff.1 hev
  have hi : ∀ e₁ ∈ O, ∀ e₂ ∈ O, g (rv cs e₁) = g (rv cs e₂) → e₁ = e₂ := fun e₁ h1 e₂ h2 h => rv_emb.injective (H.injOn (hO e₁ h1).2.1 (hO e₂ h2).2.1 (by rw [hH2, hH2, h]))
  classical
  let s : (B → ℂ) → Reg cs := fun w => if h : ∃ e' ∈ O, g (rv cs e') = w then h.choose else e
  have hs : ∀ e' ∈ O, s (g (rv cs e')) = e' := fun e' he' => by
    have h : ∃ e'' ∈ O, g (rv cs e'') = g (rv cs e') := ⟨e', he', rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h]
    exact hi _ h.choose_spec.1 _ he' h.choose_spec.2
  have hnh : ∀ e' ∈ O, 𝓝 (g (rv cs e')) = map (fun e'' => g (rv cs e'')) (𝓝 e') := fun e' he' => by
    have h1 := H.map_nhds_eq (hO e' he').2.1
    rw [← rv_emb.map_nhds_eq, Filter.map_map, hH2] at h1
    rw [← h1]
    exact Filter.map_congr (Eventually.of_forall fun e'' => hH2 _)
  have hsc : ∀ e' ∈ O, Tendsto s (𝓝 (g (rv cs e'))) (𝓝 e') := fun e' he' => by
    rw [hnh e' he', tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hOo.mem_nhds he'] with e'' h using (hs e'' h).symm
  have hN : ∀ e' ∈ O, ∀ᶠ w in 𝓝 (g (rv cs e')), ∃ e'' ∈ O, g (rv cs e'') = w := fun e' he' => by
    rw [hnh e' he', eventually_map]
    filter_upwards [hOo.mem_nhds he'] with e'' h using ⟨e'', h, rfl⟩
  have hTF : ∀ e' ∈ O, TFramem cs χ m (fun w => oc cs (s w)) (g (rv cs e')) e' g := fun e' he' => by
    refine ⟨congrArg (oc cs) (hs e' he'), (hO e' he').2.2.1, ?_⟩
    filter_upwards [(continuous_fst.tendsto (g (rv cs e'), e')).eventually (hN e' he'), (continuous_snd.tendsto (g (rv cs e'), e')).eventually (hOo.mem_nhds he')] with q ⟨e₁, h1, h2⟩ h3 h4
    rw [← h2, hs e₁ h1] at h4
    rw [← h2, ← hinj (hO e₁ h1).1 (hO q.2 h3).1 h4]; rfl
  refine ⟨fun w => oc cs (s w), ⟨{w | ∃ e' ∈ O, g (rv cs e') = w}, isOpen_iff_mem_nhds.2 ?_, ⟨e, heO, rfl⟩, ?_, ?_⟩, hTF e heO⟩
  · rintro _ ⟨e', he', rfl⟩; exact hN e' he'
  · rintro _ ⟨e', he', rfl⟩
    refine ContinuousAt.continuousWithinAt (((oc_cont cs).tendsto _).comp ?_)
    show Tendsto s _ (𝓝 (s (g (rv cs e'))))
    rw [hs e' he']; exact hsc e' he'
  · rintro _ ⟨e', he', rfl⟩ e'' h
    exact frame_lift hR (hTF e' he') (hO e' he').2.2.2 ((congrArg (oc cs) (hs e' he')).symm.trans h)

theorem Flm.cont {w : B → ℂ} (h : Flm cs χ m R f w) : ContinuousAt f w := by
  obtain ⟨N, h1, h2, h3, -⟩ := h
  exact h3.continuousAt (h1.mem_nhds h2)

theorem Flm.fr {w : B → ℂ} (h : Flm cs χ m R f w) (he : f w = oc cs e) : ∃ g, TFramem cs χ m f w e g ∧ ∀ i, (fun z => g z i) ∈ R e := by
  obtain ⟨N, h1, h2, -, h3⟩ := h
  exact h3 w h2 e he

theorem Flm.ev {w : B → ℂ} (h : Flm cs χ m R f w) : ∀ᶠ v in 𝓝 w, Flm cs χ m R f v := by
  obtain ⟨N, h1, h2, h3⟩ := h
  filter_upwards [h1.mem_nhds h2] with v hv using ⟨N, h1, hv, h3⟩

theorem Flm.congr {w : B → ℂ} (h : Flm cs χ m R f w) (hE : f =ᶠ[𝓝 w] f') : Flm cs χ m R f' w := by
  obtain ⟨N, h1, h2, h3⟩ := h
  have h4 : IsOpen {v | f =ᶠ[𝓝 v] f'} := isOpen_iff_mem_nhds.2 fun v hv => eventually_eventually_nhds.2 hv
  refine ⟨N ∩ {v | f =ᶠ[𝓝 v] f'}, h1.inter h4, ⟨h2, hE⟩, fun v hv => ?_, fun v hv e he => ?_⟩
  · exact ((h3.1.continuousAt (h1.mem_nhds hv.1)).congr hv.2).continuousWithinAt
  · obtain ⟨g, hg, hr⟩ := h3.2 v hv.1 e (hv.2.self_of_nhds.trans he)
    exact ⟨g, TFramem_congr hg hv.2, hr⟩

theorem Flm.uniq (hM : IsIrreducible M) {w : B → ℂ} (h : Flm cs χ m R f w) (h' : Flm cs χ m R f' w) (hE : ∃ᶠ v in 𝓝 w, f =ᶠ[𝓝 v] f') : f =ᶠ[𝓝 w] f' := by
  obtain ⟨N, h1, h2, h3⟩ := h
  obtain ⟨N', h1', h2', h3'⟩ := h'
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (h1.inter h1') w ⟨h2, h2'⟩
  obtain ⟨v, hv1, hv2⟩ := (hE.and_eventually (Metric.ball_mem_nhds w hρ)).exists
  have h5 := uniq_cont hM Metric.isOpen_ball (convex_ball w ρ).isPreconnected (h3.1.mono fun v hv => (hb hv).1) (h3'.1.mono fun v hv => (hb hv).2)
    (fun v hv e he => (h3.2 v (hb hv).1 e he).imp fun _ h => h.1) (fun v hv e he => (h3'.2 v (hb hv).2 e he).imp fun _ h => h.1) hv2 hv1
  filter_upwards [Metric.ball_mem_nhds w hρ] with v hv using h5 hv

end Str

end RAYM

open Topology Filter Set

namespace RAYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsFramem TFramem IsEdgeBasism frame_an frame_inv near_lift near_right eq_near uniq_cont)

open HREALM (IsRealFormm)

open CLMAXI (rv rv_emb ev_iff)

open CLDISC (vc_cont)

open CLFLOW (gl)

/-- a property that is locally constant on a connected set -/
theorem const_on {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsPreconnected S) {p : P → Prop} (h : ∀ t ∈ S, ∀ᶠ t' in 𝓝[S] t, (p t' ↔ p t)) {t₁ : P} (h1 : t₁ ∈ S) (hp : p t₁) : ∀ t ∈ S, p t := fun t ht => by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have h2 : IsLocallyConstant fun t : S => p t := (IsLocallyConstant.iff_eventually_eq _).2 fun t => (eventually_nhds_subtype_iff S t fun t' => p t' = p t).2 ((h t t.2).mono fun t' h => propext h)
  have h3 : p t = p t₁ := h2.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t₁, h1⟩
  exact h3 ▸ hp

section Disc

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- **the lift**: `f ∘ J` lifts from the circles and from the last disc to the regular points -/
theorem lift_ex (hM : IsIrreducible M) (χ : Bicolouring cs) {f : (B → ℂ) → Orb cs} {J : ℝ × ℂ → B → ℂ} (hJ : Continuous J) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → ContinuousAt f (J (s, z))) (h2 : ∀ z : ℂ, ‖z‖ ≤ 1 → ContinuousAt f (J (1, z))) :
    ∃ (x : unitInterval × ℂ → Reg cs) (x₁ : ℂ → Reg cs), ContinuousOn x (univ ×ˢ Metric.sphere (0 : ℂ) 1) ∧ ContinuousOn x₁ (Metric.closedBall (0 : ℂ) 1) ∧ (∀ v, ∀ z ∈ Metric.sphere (0 : ℂ) 1, f (J (v.1, z)) = oc cs (x (v, z))) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, f (J (1, z)) = oc cs (x₁ z)) ∧ ∀ z ∈ Metric.sphere (0 : ℂ) 1, x (1, z) = x₁ z := by
  classical
  have hcov := CLDISC.oc_cov (cs := cs) hM χ
  obtain ⟨e₀, he₀⟩ := oc_surj cs (f (J (1, 0)))
  have hn : ∀ q : unitInterval × Metric.closedBall (0 : ℂ) 1, ‖((q.1.1 : ℝ) : ℂ) * q.2.1‖ ≤ 1 := fun q => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg q.1.2.1]
    exact mul_le_one₀ q.1.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 q.2.2)
  let H₁ : C(unitInterval × Metric.closedBall (0 : ℂ) 1, Orb cs) := ⟨fun q => f (J (1, ((q.1.1 : ℝ) : ℂ) * q.2.1)), continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := f) (h2 _ (hn q)) (hJ.comp (by fun_prop : Continuous fun q : unitInterval × Metric.closedBall (0 : ℂ) 1 => ((1 : ℝ), ((q.1.1 : ℝ) : ℂ) * q.2.1))).continuousAt⟩
  have hH1 : ∀ a, H₁ (0, a) = oc cs (ContinuousMap.const (Metric.closedBall (0 : ℂ) 1) e₀ a) := fun a => by
    show f (J (1, ((0 : ℝ) : ℂ) * a.1)) = oc cs e₀
    rw [he₀, Complex.ofReal_zero, zero_mul]
  let L₁ := hcov.liftHomotopy H₁ (ContinuousMap.const (Metric.closedBall (0 : ℂ) 1) e₀) hH1
  have hL1 : ∀ q, oc cs (L₁ q) = H₁ q := fun q => congrFun (hcov.liftHomotopy_lifts H₁ _ hH1) q
  have hsn : ∀ z : Metric.sphere (0 : ℂ) 1, ‖z.1‖ = 1 := fun z => by simp
  let H₂ : C(unitInterval × Metric.sphere (0 : ℂ) 1, Orb cs) := ⟨fun q => f (J (1 - q.1.1, q.2.1)), continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (g := f) (h1 _ (unitInterval.symm q.1).2 _ (hsn q.2)) (hJ.comp (by fun_prop : Continuous fun q : unitInterval × Metric.sphere (0 : ℂ) 1 => ((1 - q.1.1 : ℝ), q.2.1))).continuousAt⟩
  let f₂ : C(Metric.sphere (0 : ℂ) 1, Reg cs) := ⟨fun z => L₁ (1, ⟨z.1, Metric.sphere_subset_closedBall z.2⟩), L₁.continuous.comp (by fun_prop : Continuous fun z : Metric.sphere (0 : ℂ) 1 => ((1 : unitInterval), (⟨z.1, Metric.sphere_subset_closedBall z.2⟩ : Metric.closedBall (0 : ℂ) 1)))⟩
  have hH2 : ∀ a, H₂ (0, a) = oc cs (f₂ a) := fun a => by
    refine Eq.trans ?_ (hL1 _).symm
    show f (J (1 - (0 : ℝ), a.1)) = f (J (1, ((1 : ℝ) : ℂ) * a.1))
    rw [sub_zero, Complex.ofReal_one, one_mul]
  let L₂ := hcov.liftHomotopy H₂ f₂ hH2
  have hL2 : ∀ q, oc cs (L₂ q) = H₂ q := fun q => congrFun (hcov.liftHomotopy_lifts H₂ _ hH2) q
  have hL20 : ∀ a, L₂ (0, a) = f₂ a := fun a => hcov.liftHomotopy_zero H₂ _ hH2 a
  let x : unitInterval × ℂ → Reg cs := fun q => if h : q.2 ∈ Metric.sphere (0 : ℂ) 1 then L₂ (unitInterval.symm q.1, ⟨q.2, h⟩) else e₀
  let x₁ : ℂ → Reg cs := fun z => if h : z ∈ Metric.closedBall (0 : ℂ) 1 then L₁ (1, ⟨z, h⟩) else e₀
  have hx : ∀ v z (h : z ∈ Metric.sphere (0 : ℂ) 1), x (v, z) = L₂ (unitInterval.symm v, ⟨z, h⟩) := fun v z h => dite_eq_left h
  have hx1 : ∀ z (h : z ∈ Metric.closedBall (0 : ℂ) 1), x₁ z = L₁ (1, ⟨z, h⟩) := fun z h => dite_eq_left h
  refine ⟨x, x₁, ?_, ?_, fun v z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h3 : Continuous fun q : (univ ×ˢ Metric.sphere (0 : ℂ) 1 : Set (unitInterval × ℂ)) => L₂ (unitInterval.symm q.1.1, ⟨q.1.2, q.2.2⟩) :=
      L₂.continuous.comp (by fun_prop : Continuous fun q : (univ ×ˢ Metric.sphere (0 : ℂ) 1 : Set (unitInterval × ℂ)) => (unitInterval.symm q.1.1, (⟨q.1.2, q.2.2⟩ : Metric.sphere (0 : ℂ) 1)))
    exact h3.congr fun q => (hx q.1.1 q.1.2 q.2.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    have h3 : Continuous fun q : Metric.closedBall (0 : ℂ) 1 => L₁ (1, q) := L₁.continuous.comp (by fun_prop)
    exact h3.congr fun q => (hx1 q.1 q.2).symm
  · rw [hx v z hz, hL2]
    show f (J (v.1, z)) = f (J (1 - (1 - v.1), z))
    rw [sub_sub_cancel]
  · rw [hx1 z hz, hL1]
    show f (J (1, z)) = f (J (1, ((1 : ℝ) : ℂ) * z))
    rw [Complex.ofReal_one, one_mul]
  · rw [hx 1 z hz, hx1 z (Metric.sphere_subset_closedBall hz), unitInterval.symm_one, hL20]
    rfl

/-- **THE CONTINUITY PRINCIPLE FOR TUBES OF LEVEL `m`** (JOIN, `CLJOIN.join1`, on the discs) -/
theorem disc (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (f : (B → ℂ) → Orb cs) (J : ℝ × ℂ → B → ℂ) (hJ : Continuous J) (hJd : ∀ s, Differentiable ℂ fun z => J (s, z)) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → Flm cs χ m R f (J (s, z)))
    (h2 : ∀ z : ℂ, ‖z‖ ≤ 1 → Flm cs χ m R f (J (1, z))) :
    ∃ G : ℝ × ℂ → (B → ℂ) → Orb cs, (∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → Flm cs χ m R (G (s, z)) (J (s, z)) ∧ ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1] (s, z), G q =ᶠ[𝓝 (J q)] G (s, z)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → G (s, z) =ᶠ[𝓝 (J (s, z))] f := by
  classical
  obtain ⟨x, x₁, hxc, hx1c, hxf, hx1f, hxx⟩ := lift_ex hM χ hJ (fun s hs z hz => (h1 s hs z hz).cont) fun z hz => (h2 z hz).cont
  let Q : unitInterval × ℂ → B → ℂ := fun q => J (q.1.1, q.2)
  have hQc : Continuous Q := hJ.comp (by fun_prop : Continuous fun q : unitInterval × ℂ => ((q.1.1 : ℝ), q.2))
  let N₀ : unitInterval × ℂ → (B → ℂ) →L[ℂ] (B → ℂ) := fun q => Fd cs χ m f (Q q) (x q)
  have hsp : ∀ {z : ℂ}, z ∈ Metric.sphere (0 : ℂ) 1 → ‖z‖ = 1 := fun h => by simpa using h
  have hcb : ∀ {z : ℂ}, z ∈ Metric.closedBall (0 : ℂ) 1 → ‖z‖ ≤ 1 := fun h => by simpa using h
  have hb : CLJOIN.IsLift (FrWm cs χ m) Q (univ ×ˢ Metric.sphere (0 : ℂ) 1) (fun q => vc cs (x q).1) N₀ := lift_of_flat hQc.continuousOn hxc (fun q hq => hxf q.1 q.2 hq.2) fun q hq =>
    ⟨(h1 _ q.1.2 _ (hsp hq.2)).cont, ((h1 _ q.1.2 _ (hsp hq.2)).fr (hxf q.1 q.2 hq.2)).imp fun _ h => h.1⟩
  have hb1 : CLJOIN.IsLift (FrWm cs χ m) (fun l => Q (1, l)) (Metric.closedBall (0 : ℂ) 1) (fun l => vc cs (x₁ l).1) fun l => Fd cs χ m f (Q (1, l)) (x₁ l) :=
    lift_of_flat (hQc.comp (by fun_prop : Continuous fun l : ℂ => ((1 : unitInterval), l))).continuousOn hx1c (fun l hl => hx1f l hl) fun l hl => ⟨(h2 l (hcb hl)).cont, ((h2 l (hcb hl)).fr (hx1f l hl)).imp fun _ h => h.1⟩
  let Ω := Metric.ball (0 : ℂ) 1
  have hfr : frontier Ω = Metric.sphere (0 : ℂ) 1 := frontier_ball (0 : ℂ) one_ne_zero
  have hcl : closure Ω = Metric.closedBall 0 1 := closure_ball (0 : ℂ) one_ne_zero
  have hcomp : IsCompact (closure Ω) := by rw [hcl]; exact isCompact_closedBall 0 1
  obtain ⟨hgood, X, N, hX, hXb⟩ := CLJOIN.join1 (Q := Q) (x := fun q => vc cs (x q).1) (M := N₀) (CLJOIN.prodF_diff cs) (flatW cs χ m hM) Metric.isOpen_ball hcomp hQc.continuousOn (fun v => (hJd v.1).differentiableOn) (by rw [hfr]; exact hb)
  have hv0 : (1 : unitInterval) ∈ CLJOIN.Good (FrWm cs χ m) Q Ω (fun q => vc cs (x q).1) N₀ := by
    refine ⟨fun l => vc cs (x₁ l).1, fun l => Fd cs χ m f (Q (1, l)) (x₁ l), by rw [hcl]; exact hb1, fun l hl => ?_⟩
    rw [hfr] at hl
    show vc cs (x₁ l).1 = vc cs (x (1, l)).1 ∧ Fd cs χ m f (Q (1, l)) (x₁ l) = Fd cs χ m f (Q (1, l)) (x (1, l))
    rw [hxx l hl]; exact ⟨rfl, rfl⟩
  rw [hgood.eq_univ ⟨1, hv0⟩, hcl] at hX
  rw [hgood.eq_univ ⟨1, hv0⟩, hfr] at hXb
  obtain ⟨X', hX1, hX2⟩ := rlift_of hX (x₁ 0)
  set S : Set (unitInterval × ℂ) := univ ×ˢ Metric.closedBall 0 1 with hS
  have hXx : ∀ v, ∀ z ∈ Metric.sphere (0 : ℂ) 1, X' (v, z) = x (v, z) ∧ N (v, z) = N₀ (v, z) := fun v z hz =>
    ⟨CLJOIN.vc_inj cs ((hX1 (v, z) ⟨mem_univ _, Metric.sphere_subset_closedBall hz⟩).trans (hXb v (mem_univ _) z hz).1), (hXb v (mem_univ _) z hz).2⟩
  have hreal : ∀ q ∈ S, ∃ g, IsFramem cs χ m g (X' q) ∧ fderiv ℂ g (vc cs (X' q).1) = N q ∧ ∀ i, (fun z => g z i) ∈ R (X' q) := by
    have hSc : IsPreconnected S := isPreconnected_univ.prod (convex_closedBall _ _).isPreconnected
    have h11 : ((1 : unitInterval), (1 : ℂ)) ∈ S := ⟨mem_univ _, by simp⟩
    refine const_on hSc (p := fun q => ∃ g, IsFramem cs χ m g (X' q) ∧ fderiv ℂ g (vc cs (X' q).1) = N q ∧ ∀ i, (fun z => g z i) ∈ R (X' q)) (fun q hq => ?_) h11 ?_
    · obtain ⟨hc, g₀, hg₀, hev⟩ := hX2 q hq
      have key : ∀ q', IsFramem cs χ m g₀ (X' q') → fderiv ℂ g₀ (vc cs (X' q').1) = N q' → ((∃ g, IsFramem cs χ m g (X' q') ∧ fderiv ℂ g (vc cs (X' q').1) = N q' ∧ ∀ i, (fun z => g z i) ∈ R (X' q')) ↔ ∀ i, (fun z => g₀ z i) ∈ R (X' q')) := fun q' a b =>
        ⟨fun ⟨g, c1, c2, c3⟩ i => real_germ hR (c3 i) ((frame_eq_fd hM c1 a (c2.trans b.symm)).mono fun z h => congrFun h i), fun h => ⟨g₀, a, b, h⟩⟩
      have h3 : ∀ᶠ e' in 𝓝 (X' q), ∀ i, ((fun z => g₀ z i) ∈ R e' ↔ (fun z => g₀ z i) ∈ R (X' q)) := eventually_all.2 fun i => real_const hR (hg₀.1 i).1
      filter_upwards [hev, hc.eventually h3, hc.eventually (FLOWM.frame_ev hg₀)] with q' a1 a2 a3
      rw [key q' a3 a1.2, key q hg₀ (hev.self_of_nhdsWithin hq).2]
      exact forall_congr' a2
    · have hs1 : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
      obtain ⟨g, hg, hr⟩ := (h1 1 ⟨zero_le_one, le_rfl⟩ 1 (by simp)).fr (hxf 1 1 hs1)
      refine ⟨g, ?_, ?_, ?_⟩
      · rw [(hXx 1 1 hs1).1]; exact hg.2.1
      · rw [(hXx 1 1 hs1).1, (hXx 1 1 hs1).2]; exact (Fd_eq hg (h1 1 ⟨zero_le_one, le_rfl⟩ 1 (by simp)).cont).symm
      · rw [(hXx 1 1 hs1).1]; exact hr
  have hmap : ∀ q, ∃ (Γ : (B → ℂ) → Orb cs) (g : (B → ℂ) → B → ℂ), q ∈ S → Flm cs χ m R Γ (Q q) ∧ TFramem cs χ m Γ (Q q) (X' q) g ∧ fderiv ℂ g (vc cs (X' q).1) = N q := fun q => by
    by_cases hq : q ∈ S
    · obtain ⟨g, a1, a2, a3⟩ := hreal q hq
      obtain ⟨-, g₀, hg₀, hev⟩ := hX2 q hq
      have h3 := hev.self_of_nhdsWithin hq
      have h4 : g (vc cs (X' q).1) = Q q := (frame_eq_fd hM a1 hg₀ (a2.trans h3.2.symm)).self_of_nhds.trans h3.1
      obtain ⟨Γ, b1, b2⟩ := germ_ex hM hR a1 a3
      rw [h4] at b1 b2
      exact ⟨Γ, g, fun _ => ⟨b1, b2, a2⟩⟩
    · exact ⟨f, fun _ => 0, fun h => absurd h hq⟩
  choose Γ gg hΓ using hmap
  have key : ∀ q₀ ∈ S, ∀ᶠ q in 𝓝[S] q₀, Γ q =ᶠ[𝓝 (Q q)] Γ q₀ := fun q₀ hq₀ => by
    obtain ⟨b1, b2, b3⟩ := hΓ q₀ hq₀
    obtain ⟨hc, g₀, hg₀, hev⟩ := hX2 q₀ hq₀
    have h3 := frame_eq_fd hM b2.2.1 hg₀ (b3.trans (hev.self_of_nhdsWithin hq₀).2.symm)
    have h4 : ∀ᶠ e' in 𝓝 (X' q₀), gg q₀ =ᶠ[𝓝 (vc cs e'.1)] g₀ := (vc_cont.tendsto _).eventually (eventually_eventually_nhds.2 h3)
    have hQt : Tendsto Q (𝓝[S] q₀) (𝓝 (Q q₀)) := (hQc.tendsto q₀).mono_left nhdsWithin_le_nhds
    have h5 : Tendsto (fun q => (Q q, X' q)) (𝓝[S] q₀) (𝓝 (Q q₀, X' q₀)) := hQt.prodMk_nhds hc.tendsto
    filter_upwards [hev, hc.eventually h4, hc.eventually (near_right b2 b1.cont).2, h5.eventually (tframe_ev b2), hQt.eventually b1.ev, self_mem_nhdsWithin] with q a1 a2 a3 a4 a5 a6
    have a7 : gg q₀ (vc cs (X' q).1) = Q q := a2.self_of_nhds.trans a1.1
    have a8 : Γ q₀ (Q q) = oc cs (X' q) := by rw [← a7]; exact a3
    have a9 := a4 a8
    obtain ⟨c1, c2, c3⟩ := hΓ q a6
    exact eq_near c2 a9 c1.cont a5.cont (frame_eq_fd hM c2.2.1 a9.2.1 (c3.trans (a2.fderiv_eq.trans a1.2).symm))
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, ((projIcc (0 : ℝ) 1 zero_le_one s : unitInterval) : ℝ) = s := fun s hs => by rw [projIcc_of_mem zero_le_one hs]
  refine ⟨fun p => Γ (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2), fun s hs z hz => ⟨?_, ?_⟩, fun s hs z hz => ?_⟩
  · have h3 := (hΓ (projIcc (0 : ℝ) 1 zero_le_one s, z) ⟨mem_univ _, by simpa using hz⟩).1
    simp only [Q, hI s hs] at h3
    exact h3
  · have h3 : Tendsto (fun p : ℝ × ℂ => ((projIcc (0 : ℝ) 1 zero_le_one p.1, p.2) : unitInterval × ℂ)) (𝓝[Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1] (s, z)) (𝓝[S] (projIcc (0 : ℝ) 1 zero_le_one s, z)) :=
      tendsto_nhdsWithin_iff.2 ⟨(((continuous_projIcc.comp continuous_fst).prodMk continuous_snd).tendsto (s, z)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun p hp => ⟨mem_univ _, hp.2⟩⟩
    filter_upwards [h3.eventually (key _ ⟨mem_univ _, by simpa using hz⟩), self_mem_nhdsWithin] with p h4 h5
    simp only [Q, hI p.1 h5.1] at h4
    exact h4
  · have hz' : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hz
    obtain ⟨c1, c2, c3⟩ := hΓ (projIcc (0 : ℝ) 1 zero_le_one s, z) ⟨mem_univ _, by simpa using hz.le⟩
    have h3 := h1 _ (projIcc (0 : ℝ) 1 zero_le_one s).2 z hz
    obtain ⟨g, hg, -⟩ := h3.fr (hxf _ z hz')
    rw [(hXx _ z hz').1] at c2 c3
    rw [(hXx _ z hz').2] at c3
    have h4 := eq_near c2 hg c1.cont h3.cont (frame_eq_fd hM c2.2.1 hg.2.1 (c3.trans (Fd_eq hg h3.cont)))
    simp only [Q, hI s hs] at h4
    exact h4

/-- **the tubes of level `m` for the real form `R` are a flat system** -/
theorem flat_sys (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) : RAY.FlatSys (Flm cs χ m R) :=
  ⟨fun _ _ h => h.ev, fun _ _ _ h hE => h.congr hE, fun _ _ _ h h' hE => h.uniq hM h' hE, disc hM hR⟩

theorem gl_smul (t : ℝ) (a : ℂ × ℂ) : gl (t • a) = t • gl a := by
  ext v
  simp [gl]; ring

theorem gl_zero : NormedSpace.exp (gl 0) = 1 := by
  have : gl (0 : ℂ × ℂ) = 0 := by ext v; simp [gl]
  rw [this, NormedSpace.exp_zero]

theorem exp_inj (a : ℂ × ℂ) {v : ℂ} (h : NormedSpace.exp (gl a) v = 0) : v = 0 := by
  have h1 := CLFLOW.exp_exp (-1) 1 (gl a) v
  have h2 : ((-1 : ℝ) + 1) • gl a = 0 := by ext v; simp
  rw [one_smul, h, map_zero, h2, NormedSpace.exp_zero] at h1
  exact h1.symm

/-- the flows carry real frames to real frames -/
theorem flow_frame (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a)) (a₀ : ℂ × ℂ) {e : Reg cs} {g : (B → ℂ) → B → ℂ}
    (hg : IsFramem cs χ m g e) (hgR : ∀ i, (fun z => g z i) ∈ R e) :
    ∃ g', IsFramem cs χ m g' (Φ a₀ e) ∧ (∀ i, (fun z => g' z i) ∈ R (Φ a₀ e)) ∧ ∀ᶠ r : (ℂ × ℂ) × Reg cs in 𝓝 (a₀, e), ∀ i, g' (vc cs (Φ r.1 r.2).1) i = NormedSpace.exp (gl r.1) (g (vc cs r.2.1) i) := by
  choose f hfR hf using fun i => hm a₀ e (fun z => g z i) (hgR i)
  refine ⟨fun z i => f i z, FLOW1M.frame_of_indep hR hfR fun c hc => ?_, hfR, eventually_all.2 hf⟩
  have c2 : Continuous fun e' : Reg cs => ((a₀, e') : (ℂ × ℂ) × Reg cs) := Continuous.prodMk_right _
  have h1 : ∀ᶠ e' in 𝓝 e, ∑ i, (c i : ℂ) * f i (vc cs (Φ a₀ e').1) = 0 := ((hΦ.1.comp c2).tendsto e).eventually (CLMAXI.ev_iff.2 hc)
  have h2 : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, (c i : ℂ) * g z i = 0 := by
    refine CLMAXI.ev_iff.1 ?_
    filter_upwards [h1, (c2.tendsto e).eventually (eventually_all.2 hf)] with e' b1 b2
    refine exp_inj a₀ ?_
    rw [← b1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.real_smul, map_smul, Complex.real_smul, b2 i]; rfl
  have h3 := FLOW1M.frame_uniq hg h2
  funext i
  exact Complex.ofReal_eq_zero.1 (congrFun h3 i)

/-- **a flow with the matrices `exp(t a)` acts on the tubes** -/
theorem act_sys (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a)) (a : ℂ × ℂ) {A : ℝ → (B → ℂ) → B → ℂ}
    (hA : ∀ t w i, A t w i = NormedSpace.exp (gl (t • a)) (w i)) (hAc : Continuous fun q : ℝ × (B → ℂ) => A q.1 q.2) :
    ∃ D : ℝ → Orb cs → Orb cs, (∀ t e, D t (oc cs e) = oc cs (Φ (t • a) e)) ∧ RAY.ActSys (Flm cs χ m R) A D := by
  have hcong : ∀ (t : ℝ) e e', oc cs e = oc cs e' → oc cs (Φ (t • a) e) = oc cs (Φ (t • a) e') := fun t e e' h => by
    obtain ⟨w, hw⟩ := (oc_eq cs).1 h
    have h1 : e = w • e' := Subtype.ext hw.symm
    exact (oc_eq cs).2 ⟨w, by rw [h1, hΦ.2.2.2.2]; rfl⟩
  choose s hs using oc_surj cs
  let D : ℝ → Orb cs → Orb cs := fun t x => oc cs (Φ (t • a) (s x))
  have hD : ∀ t e, D t (oc cs e) = oc cs (Φ (t • a) e) := fun t e => hcong t _ _ (hs _)
  have hc : Continuous fun q : ℝ × Reg cs => Φ (q.1 • a) q.2 := hΦ.1.comp (((continuous_fst (X := ℝ) (Y := Reg cs)).smul (continuous_const (y := a))).prodMk continuous_snd)
  have hDc : ∀ t, Continuous (D t) := fun t => by
    rw [(oc_quot cs).isQuotientMap.continuous_iff]
    exact ((oc_cont cs).comp (hc.comp (Continuous.prodMk_right t))).congr fun e => (hD t e).symm
  have h0 : ∀ e, Φ ((0 : ℝ) • a) e = e := fun e => by rw [zero_smul, hΦ.2.1]
  have hD0 : ∀ x, D 0 x = x := fun x => by
    obtain ⟨e, rfl⟩ := oc_surj cs x
    rw [hD, h0]
  have hDa : ∀ s t x, D (s + t) x = D s (D t x) := fun s t x => by
    obtain ⟨e, rfl⟩ := oc_surj cs x
    rw [hD, hD t e, hD, hΦ.2.2.1]
  have hA0 : ∀ w, A 0 w = w := fun w => by
    funext i; rw [hA, zero_smul, gl_zero]; rfl
  have hAa : ∀ s t w, A (s + t) w = A s (A t w) := fun s t w => by
    funext i; rw [hA, hA, hA, gl_smul, gl_smul, gl_smul, CLFLOW.exp_exp]
  have hA1 : ∀ t w, A t (A (-t) w) = w := fun t w => by rw [← hAa, add_neg_cancel, hA0]
  refine ⟨D, hD, hA0, hAa, hAc, hD0, hDa, fun f w t hf => ?_, fun f w hf => ?_⟩
  ·
    obtain ⟨N, hN, hwN, hfc, hff⟩ := hf
    have hAt : Continuous (A (-t)) := hAc.comp (Continuous.prodMk_right (-t))
    refine ⟨A (-t) ⁻¹' N, hN.preimage hAt, hwN, (hDc t).comp_continuousOn (hfc.comp hAt.continuousOn fun v hv => hv), fun v hv e he => ?_⟩
    have h1 : f (A (-t) v) = oc cs (Φ ((-t) • a) e) := by
      rw [← hD, ← he, ← hDa, neg_add_cancel, hD0]
    have h2 : ∀ (t : ℝ) e, Φ (t • a) (Φ ((-t) • a) e) = e := fun t e => by rw [← hΦ.2.2.1, add_neg_cancel, h0]
    obtain ⟨g, hg, hgR⟩ := hff _ hv _ h1
    obtain ⟨g', b1, b2, b3⟩ := flow_frame hR hΦ hm (t • a) hg.2.1 hgR
    rw [h2] at b1 b2
    refine ⟨g', ⟨he, b1, ?_⟩, b2⟩
    have hΦt : Continuous (Φ ((-t) • a)) := hc.comp (Continuous.prodMk_right (-t))
    have h3 : Tendsto (fun q : (B → ℂ) × Reg cs => (A (-t) q.1, Φ ((-t) • a) q.2)) (𝓝 (v, e)) (𝓝 (A (-t) v, Φ ((-t) • a) e)) := ((hAt.comp continuous_fst).prodMk (hΦt.comp continuous_snd)).tendsto (v, e)
    have h4 : Tendsto (fun q : (B → ℂ) × Reg cs => ((t • a, Φ ((-t) • a) q.2) : (ℂ × ℂ) × Reg cs)) (𝓝 (v, e)) (𝓝 (t • a, Φ ((-t) • a) e)) := (continuous_const.prodMk (hΦt.comp continuous_snd)).tendsto (v, e)
    filter_upwards [h3.eventually hg.2.2, h4.eventually b3] with q c1 c2 c3
    have c4 : f (A (-t) q.1) = oc cs (Φ ((-t) • a) q.2) := by rw [← hD, ← c3, ← hDa, neg_add_cancel, hD0]
    have c5 := c1 c4
    funext i
    have c6 := c2 i
    simp only [h2] at c6
    rw [c6]
    have c7 : g (vc cs (Φ ((-t) • a) q.2).1) i = A (-t) q.1 i := congrFun c5 i
    rw [c7, ← hA, hA1]
  ·
    obtain ⟨e, he⟩ := oc_surj cs (f w)
    obtain ⟨g, hg, hgR⟩ := hf.fr he.symm
    obtain ⟨g', b1, b2, b3⟩ := flow_frame hR hΦ hm 0 hg.2.1 hgR
    have h1 : ∀ᶠ e' in 𝓝 e, ∀ i, g' (vc cs e'.1) i = g (vc cs e'.1) i := by
      filter_upwards [((Continuous.prodMk_right (0 : ℂ × ℂ)).tendsto e).eventually b3] with e' h i
      have h2 := h i
      simp only [hΦ.2.1, gl_zero] at h2
      exact h2
    have h2 : Tendsto (fun t : ℝ => (((-t) • a, e) : (ℂ × ℂ) × Reg cs)) (𝓝 0) (𝓝 (0, e)) := by
      have := (by fun_prop : Continuous fun t : ℝ => (((-t) • a, e) : (ℂ × ℂ) × Reg cs)).tendsto 0
      simpa using this
    have h3 : Tendsto (fun t : ℝ => Φ ((-t) • a) e) (𝓝 0) (𝓝 e) := by
      have := (hΦ.1.tendsto (0, e)).comp h2
      simp only [hΦ.2.1] at this
      exact this
    filter_upwards [h2.eventually b3, h3.eventually h1, h3.eventually (near_right hg hf.cont).2] with t c1 c2 c3
    have c4 : g (vc cs (Φ ((-t) • a) e).1) = A (-t) w := by
      funext i
      rw [← c2 i, c1 i, hA, tframe_val hg]
    have c5 : f (A (-t) w) = oc cs (Φ ((-t) • a) e) := by rw [← c4]; exact c3
    rw [c5, ← hD, ← hDa, add_neg_cancel, hD0, he]

/-- the contraction flow acts on the tubes, over `r + i y ↦ r + i e^(-t) y` -/
theorem act_flow (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a)) : ∃ C : ℝ → Orb cs → Orb cs, RAY.ActSys (Flm cs χ m R) RAY.flA C := by
  obtain ⟨D, -, h⟩ := act_sys hR hΦ hm ((-1 / 2 : ℂ), (1 / 2 : ℂ)) (A := RAY.flA) (fun t w i => by
    rw [FLOW1M.sq_eq]
    show ((w i).re : ℂ) + ((Real.exp (-t) * (w i).im : ℝ) : ℂ) * Complex.I = ((w i).re : ℂ) + Complex.I * Real.exp (-t) * ((w i).im : ℂ)
    push_cast; ring) (RAY.pt_cont.comp (by unfold RAY.rp RAY.ip; fun_prop : Continuous fun q : ℝ × (B → ℂ) => (RAY.rp q.2, Real.exp (-q.1) • RAY.ip q.2)))
  exact ⟨D, h⟩

/-- the scaling acts on the tubes, over `w ↦ e^t w` -/
theorem act_scale (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a)) : ∃ S : ℝ → Orb cs → Orb cs, RAY.ActSys (Flm cs χ m R) RAY.scA S := by
  obtain ⟨D, -, h⟩ := act_sys hR hΦ hm ((1 : ℂ), (0 : ℂ)) (A := RAY.scA) (fun t w i => by
    have h1 : t • ((1 : ℂ), (0 : ℂ)) = ((t : ℂ), (0 : ℂ)) := by ext <;> simp
    rw [h1, CLFLOW.exp_scal]
    show ((Real.exp t : ℝ) : ℂ) * w i = _
    rw [Complex.ofReal_exp]) (by unfold RAY.scA; fun_prop)
  exact ⟨D, h⟩

end Disc

end RAYM

open Topology Filter Set

open scoped RealInnerProductSpace
