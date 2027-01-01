/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FormsFinite
public import Library.MilnorTools.ExistsCoprimeAdd

@[expose] public section

/-!
# The level of an invariant form with an isolated critical point does not depend on the form

HAND PROOF. `F` and `G` are forms of degree `D = t + 1` on `ℂ^d`, invariant under a group that acts by real orthogonal matrices, and their gradients vanish only at `0`. Let `P_s = (1-s)F + sG`. (1) Retractions (`rt_ex`). Let `n(u)` be the conjugate gradient of
`P_(s₀)` divided by its square length; the derivative of `P_(s₀)` along `n(u)` is `1`. For `z` with `|P_s(z) - 1| ≤ κ|z|^D` there is one small `μ` with `P_s(z + μ|z| n(z/|z|)) = 1`, because the derivative in `μ` is near
to `1` (`solve_near`), with constants that hold for all `s` near `s₀` (the unit sphere is compact). This is a retraction to the level `P_s = 1`; it commutes with the group because the gradient does (`gn_act`, `gn_dir`). (2) Local constancy (`lc_pencil`). For `s`
near `s₀` the levels are near to each other relative to `|z|^D`, so the retractions give maps in both directions. Each composite is joined to the identity by the straight segment, moved back to the level by the retraction (`lc_half`, `lc_equiv`). (3) Finitely
many bad members (`bad_fin`). In a high degree the partial derivatives of `F` span all forms (Nullstellensatz, `am_surj`). With a right inverse of this map, a bad `s ≠ 0` gives the eigenvalue `-1/s` of one endomorphism of a space of finite
dimension. (4) The plane without a finite set is connected, so the levels of `F` and `G` are homotopy equivalent for the group (`mf_indep`). (5) With `G = ∑ x_i^D` and the known homotopy type of the Fermat level, the level is a wedge of `t^d` spheres
of dimension `d - 1` (`lv_wedge`).

FIDELITY. This is a support file; it states no printed result. Statement (5) is the theorem of Milnor for a homogeneous polynomial with an isolated critical point; here the proof is direct.
-/

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

set_option linter.unusedVariables false

section PartTE

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function Metric N3LAST MvPolynomial

open scoped NNReal unitInterval

/-- the level `F = 1` -/
def Lv {d : ℕ} (F : Po d) : Set (Fin d → ℂ) := {x | eval x F = 1}

/-- an equation in one variable, when the derivative is near one -/
theorem solve_near (φ φ' : ℂ → ℂ) (δ : ℝ) (hδ : 0 ≤ δ) (h1 : ∀ μ, ‖μ‖ ≤ δ → HasDerivAt φ (φ' μ) μ) (h2 : ∀ μ, ‖μ‖ ≤ δ → ‖φ' μ - 1‖ ≤ 1 / 2) :
    (∀ μ ν, ‖μ‖ ≤ δ → ‖ν‖ ≤ δ → ‖μ - ν‖ ≤ 2 * ‖φ μ - φ ν‖) ∧ ∀ w, ‖w - φ 0‖ ≤ δ / 2 → ∃ μ, ‖μ‖ ≤ δ ∧ φ μ = w := by
  have hL : ∀ μ ν, ‖μ‖ ≤ δ → ‖ν‖ ≤ δ → ‖(φ μ - μ) - (φ ν - ν)‖ ≤ 1 / 2 * ‖μ - ν‖ := fun μ ν hμ hν =>
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun μ => φ μ - μ) (f' := fun μ => φ' μ - 1) (s := closedBall (0 : ℂ) δ)
      (fun x hx => ((h1 x (mem_closedBall_zero_iff.1 hx)).sub (hasDerivAt_id x)).hasDerivWithinAt) (fun x hx => h2 x (mem_closedBall_zero_iff.1 hx))
      (convex_closedBall 0 δ) (mem_closedBall_zero_iff.2 hν) (mem_closedBall_zero_iff.2 hμ)
  refine ⟨fun μ ν hμ hν => ?_, fun w hw => ?_⟩
  · have h3 : ‖μ - ν‖ ≤ ‖φ μ - φ ν‖ + ‖(φ μ - μ) - (φ ν - ν)‖ := by
      calc ‖μ - ν‖ = ‖(φ μ - φ ν) - ((φ μ - μ) - (φ ν - ν))‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have := hL μ ν hμ hν
    linarith
  · let T : ℂ → ℂ := fun μ => w - (φ μ - μ)
    have hT : ∀ μ ν, ‖μ‖ ≤ δ → ‖ν‖ ≤ δ → ‖T μ - T ν‖ ≤ 1 / 2 * ‖μ - ν‖ := fun μ ν hμ hν => by
      have : T μ - T ν = (φ ν - ν) - (φ μ - μ) := by simp only [T]; ring
      rw [this, norm_sub_rev μ ν]; exact hL ν μ hν hμ
    have hm : MapsTo T (closedBall 0 δ) (closedBall 0 δ) := fun μ hμ => by
      rw [mem_closedBall_zero_iff] at hμ ⊢
      have h3 := hT μ 0 hμ (by rwa [norm_zero])
      have h4 : T 0 = w - φ 0 := by simp only [T, sub_zero]
      rw [sub_zero] at h3
      have h5 : ‖T 0‖ ≤ δ / 2 := by rw [h4]; exact hw
      calc ‖T μ‖ = ‖(T μ - T 0) + T 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖T μ - T 0‖ + ‖T 0‖ := norm_add_le _ _
        _ ≤ δ := by linarith
    have hc : ContractingWith (1 / 2 : ℝ≥0) (hm.restrict T _ _) := ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have := hT a.1 b.1 (mem_closedBall_zero_iff.1 a.2) (mem_closedBall_zero_iff.1 b.2)
      simpa using this⟩
    obtain ⟨μ, h3, h4, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm (mem_closedBall_self hδ) (edist_ne_top _ _)
    refine ⟨μ, mem_closedBall_zero_iff.1 h3, ?_⟩
    have h5 : w - (φ μ - μ) = μ := h4
    linear_combination -h5

section

variable {d : ℕ}

/-- the derivative of a polynomial along a line -/
theorem hd_line {J : Type} [Fintype J] (p : MvPolynomial J ℂ) (x v : J → ℂ) (s : ℂ) : HasDerivAt (fun s : ℂ => eval (x + s • v) p) (∑ i, eval (x + s • v) (pderiv i p) * v i) s := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const s a
  | add p q hp hq =>
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have h1 : HasDerivAt (fun s : ℂ => x i + s * v i) (v i) s := by
      simpa using ((hasDerivAt_id s).mul_const (v i)).const_add (x i)
    have h3 : ∀ j, eval (x + s • v) (pderiv j (p * X i)) * v j = eval (x + s • v) (pderiv j p) * v j * (x i + s * v i) + (if j = i then eval (x + s • v) p * v i else 0) := fun j => by
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
      by_cases h : j = i
      · subst h; rw [pderiv_X_self, map_one, ite_eq_left rfl]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      · rw [pderiv_X_of_ne (Ne.symm h), map_zero, ite_eq_right h]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' Finset.univ i (fun _ => eval (x + s • v) p * v i), ite_eq_left (Finset.mem_univ _)]
    have h2 := hp.mul h1
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact h2

/-- the pencil of two polynomials -/
def Pn (F G : Po d) (s : ℂ) : Po d := C (1 - s) * F + C s * G

theorem pn_eval (F G : Po d) (s : ℂ) (x : Fin d → ℂ) : eval x (Pn F G s) = (1 - s) * eval x F + s * eval x G := by
  simp only [Pn, map_add, map_mul, eval_C]

theorem pn_pderiv (F G : Po d) (s : ℂ) (i : Fin d) : pderiv i (Pn F G s) = Pn (pderiv i F) (pderiv i G) s := by
  simp only [Pn, map_add, pderiv_C_mul]

theorem pn_cont (F G : Po d) : Continuous fun q : ℂ × (Fin d → ℂ) => eval q.2 (Pn F G q.1) := by
  simp only [pn_eval]
  exact ((continuous_const.sub continuous_fst).mul ((MvPolynomial.continuous_eval F).comp continuous_snd)).add (continuous_fst.mul ((MvPolynomial.continuous_eval G).comp continuous_snd))

theorem pn_homog {F G : Po d} {D : ℕ} (hF : F.IsHomogeneous D) (hG : G.IsHomogeneous D) (s : ℂ) : (Pn F G s).IsHomogeneous D := by
  unfold Pn
  rw [← smul_eq_C_mul, ← smul_eq_C_mul]
  exact (homogeneousSubmodule (Fin d) ℂ D).add_mem ((homogeneousSubmodule (Fin d) ℂ D).smul_mem _ hF) ((homogeneousSubmodule (Fin d) ℂ D).smul_mem _ hG)

def un (z : Fin d → ℂ) : Fin d → ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) • z

theorem un_norm {z : Fin d → ℂ} (h : z ≠ 0) : ‖un z‖ = 1 := by
  unfold un; rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem un_smul {z : Fin d → ℂ} (h : z ≠ 0) : ((‖z‖ : ℝ) : ℂ) • un z = z := by
  unfold un; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), Complex.ofReal_one, one_smul]

theorem un_cont {z : Fin d → ℂ} (h : z ≠ 0) : ContinuousAt un z := by
  unfold un
  exact (Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h))).smul continuousAt_id

theorem scale {P : Po d} {D : ℕ} (hP : P.IsHomogeneous D) (r : ℝ) (x : Fin d → ℂ) : eval ((r : ℂ) • x) P = (r : ℂ) ^ D * eval x P := homog_scale hP _ x

/-- the points near the level in the relative sense -/
def Tb (P : Po d) (D : ℕ) (κ : ℝ) : Set (Fin d → ℂ) := {z | z ≠ 0 ∧ ‖eval z P - 1‖ ≤ κ * ‖z‖ ^ D}

/-- a retraction to the level, equivariant for the action of the group -/
structure Rt {G : Type} [Group G] (ρ : G →* Matrix (Fin d) (Fin d) ℝ) (P : Po d) (D : ℕ) (κ B : ℝ) (r : (Fin d → ℂ) → (Fin d → ℂ)) : Prop where
  eqv : ∀ g, ∀ z ∈ Tb P D κ, (cm (ρ g)).mulVec z ∈ Tb P D κ → r ((cm (ρ g)).mulVec z) = (cm (ρ g)).mulVec (r z)
  cont : ContinuousOn r (Tb P D κ)
  lev : ∀ z ∈ Tb P D κ, eval (r z) P = 1
  near : ∀ z ∈ Tb P D κ, ‖r z - z‖ * ‖z‖ ^ D ≤ B * ‖eval z P - 1‖ * ‖z‖

section rt

variable (P₀ : Po d)

/-- the square length of the gradient -/
def ga (u : Fin d → ℂ) : ℝ := ∑ i, ‖eval u (pderiv i P₀)‖ ^ 2

/-- the normalized direction of the gradient -/
def gn (u : Fin d → ℂ) : Fin d → ℂ := fun i => ((ga P₀ u)⁻¹ : ℝ) * (starRingEnd ℂ) (eval u (pderiv i P₀))

theorem ga_cont : Continuous (ga P₀) := continuous_finsetSum _ fun i _ => ((MvPolynomial.continuous_eval _).norm).pow 2

variable {P₀}

theorem ga_pos (h0 : OnlyZero (grad P₀)) {u : Fin d → ℂ} (hu : u ≠ 0) : 0 < ga P₀ u := by
  obtain ⟨i, hi⟩ : ∃ i, eval u (pderiv i P₀) ≠ 0 := by
    by_contra h; push Not at h; exact hu (h0 u h)
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

theorem gn_cont (h0 : OnlyZero (grad P₀)) {u : Fin d → ℂ} (hu : u ≠ 0) : ContinuousAt (gn P₀) u := by
  refine continuousAt_pi.2 fun i => ?_
  exact (Complex.continuous_ofReal.continuousAt.comp ((ga_cont P₀).continuousAt.inv₀ (ga_pos h0 hu).ne')).mul (Complex.continuous_conj.comp (MvPolynomial.continuous_eval _)).continuousAt

theorem gn_one (h0 : OnlyZero (grad P₀)) {u : Fin d → ℂ} (hu : u ≠ 0) : ∑ i, eval u (pderiv i P₀) * gn P₀ u i = 1 := by
  have h1 : ∀ i, eval u (pderiv i P₀) * gn P₀ u i = ((ga P₀ u)⁻¹ : ℝ) * ((‖eval u (pderiv i P₀)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    unfold gn
    rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  change (((ga P₀ u)⁻¹ * ga P₀ u : ℝ) : ℂ) = 1
  rw [inv_mul_cancel₀ (ga_pos h0 hu).ne', Complex.ofReal_one]

theorem gn_scale {t : ℕ} (hP : P₀.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad P₀)) {z : Fin d → ℂ} (hz : z ≠ 0) :
    ((‖z‖ : ℝ) : ℂ) • gn P₀ (un z) = ((‖z‖ : ℝ) : ℂ) ^ (t + 1) • gn P₀ z := by
  have hN : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  have h1 : ∀ i, eval z (pderiv i P₀) = ((‖z‖ : ℝ) : ℂ) ^ t * eval (un z) (pderiv i P₀) := fun i => by
    have := scale (grad_homog hP i) ‖z‖ (un z)
    rwa [un_smul hz] at this
  have h2 : ga P₀ z = (‖z‖ ^ t) ^ 2 * ga P₀ (un z) := by
    unfold ga
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_pow]
  have hu : un z ≠ 0 := fun h => by have := un_norm hz; rw [h, norm_zero] at this; exact zero_ne_one this
  have h3 : ((ga P₀ (un z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ga_pos h0 hu).ne'
  funext i
  change ((‖z‖ : ℝ) : ℂ) * ((((ga P₀ (un z))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (eval (un z) (pderiv i P₀))) =
    ((‖z‖ : ℝ) : ℂ) ^ (t + 1) * ((((ga P₀ z)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (eval z (pderiv i P₀)))
  rw [h1, h2, map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  field_simp
  ring

section act

variable {G : Type} [Group G] {ρ : G →* Matrix (Fin d) (Fin d) ℝ}

theorem cm_dot (h : Orth ρ) (g : G) (a b : Fin d → ℂ) : (cm (ρ g)).mulVec a ⬝ᵥ (cm (ρ g)).mulVec b = a ⬝ᵥ b := by
  have h1 : (cm (ρ g)).transpose * cm (ρ g) = 1 := mul_eq_one_comm.1 (h.mul_transpose g)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h1, Matrix.vecMul_one]

theorem grad_act (h : Orth ρ) {p : Po d} (hp : InvPoly ρ p) (g : G) (x : Fin d → ℂ) (j : Fin d) :
    eval ((cm (ρ g)).mulVec x) (pderiv j p) = (cm (ρ g)).mulVec (fun i => eval x (pderiv i p)) j := by
  have h1 := congrArg (MvPolynomial.eval x) (grad_equiv h hp g⁻¹ j)
  rw [pact_eq, inv_inv, eval_lsub] at h1
  refine h1.trans ?_
  unfold FCKOSZ.comb
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, eval_C]; rfl

theorem conj_mv (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℂ) (i : Fin d) : (starRingEnd ℂ) ((cm M).mulVec w i) = (cm M).mulVec (fun i => (starRingEnd ℂ) (w i)) i := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (starRingEnd ℂ) ((M i k : ℝ) : ℂ) * _ = ((M i k : ℝ) : ℂ) * _
  rw [Complex.conj_ofReal]

theorem sq_dot (w : Fin d → ℂ) : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = (fun i => (starRingEnd ℂ) (w i)) ⬝ᵥ w := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (starRingEnd ℂ) (w i) * w i
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem ga_act (h : Orth ρ) {p : Po d} (hp : InvPoly ρ p) (g : G) (x : Fin d → ℂ) : ga p ((cm (ρ g)).mulVec x) = ga p x := by
  refine Complex.ofReal_injective ?_
  have h1 := sq_dot fun i => eval ((cm (ρ g)).mulVec x) (pderiv i p)
  have h2 := sq_dot fun i => eval x (pderiv i p)
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Eq.trans ?_ (cm_dot h g _ _)
  congr 1
  · funext i; rw [grad_act h hp, conj_mv]
  · funext i; exact grad_act h hp g x i

theorem gn_act (h : Orth ρ) {p : Po d} (hp : InvPoly ρ p) (g : G) (x : Fin d → ℂ) : gn p ((cm (ρ g)).mulVec x) = (cm (ρ g)).mulVec (gn p x) := by
  have h1 : gn p x = (((ga p x)⁻¹ : ℝ) : ℂ) • fun i => (starRingEnd ℂ) (eval x (pderiv i p)) := rfl
  rw [h1, Matrix.mulVec_smul]
  funext i
  change (((ga p ((cm (ρ g)).mulVec x))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (eval ((cm (ρ g)).mulVec x) (pderiv i p)) = (((ga p x)⁻¹ : ℝ) : ℂ) * (cm (ρ g)).mulVec (fun i => (starRingEnd ℂ) (eval x (pderiv i p))) i
  rw [ga_act h hp, grad_act h hp, conj_mv]

/-- the direction field is equivariant up to the scalar of the homogeneous degree -/
theorem gn_dir (h : Orth ρ) {t : ℕ} (hP : P₀.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad P₀)) (hp : InvPoly ρ P₀) (g : G) (z : Fin d → ℂ) (hz : z ≠ 0) (hz' : (cm (ρ g)).mulVec z ≠ 0) :
    ∃ c : ℂ, ‖c‖ * ‖(cm (ρ g)).mulVec z‖ ^ (t + 1) = ‖z‖ ^ (t + 1) ∧
      (cm (ρ g)).mulVec (((‖z‖ : ℝ) : ℂ) • gn P₀ (un z)) = c • (((‖(cm (ρ g)).mulVec z‖ : ℝ) : ℂ) • gn P₀ (un ((cm (ρ g)).mulVec z))) := by
  have hN' : ‖(cm (ρ g)).mulVec z‖ ^ (t + 1) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hz')
  refine ⟨((‖z‖ ^ (t + 1) / ‖(cm (ρ g)).mulVec z‖ ^ (t + 1) : ℝ) : ℂ), ?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hN']
  · rw [gn_scale hP h0 hz, gn_scale hP h0 hz', gn_act h hp, Matrix.mulVec_smul, smul_smul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, div_mul_cancel₀ _ hN']

end act

end rt

theorem rt_of {G : Type} [Group G] {ρ : G →* Matrix (Fin d) (Fin d) ℝ} {P : Po d} {D : ℕ} (hP : P.IsHomogeneous D) (n : (Fin d → ℂ) → (Fin d → ℂ)) (hinv : InvPoly ρ P)
    (hdir : ∀ (g : G) (z : Fin d → ℂ), z ≠ 0 → (cm (ρ g)).mulVec z ≠ 0 → ∃ c : ℂ, ‖c‖ * ‖(cm (ρ g)).mulVec z‖ ^ D = ‖z‖ ^ D ∧
      (cm (ρ g)).mulVec (((‖z‖ : ℝ) : ℂ) • n (un z)) = c • (((‖(cm (ρ g)).mulVec z‖ : ℝ) : ℂ) • n (un ((cm (ρ g)).mulVec z))))
     (hn : ∀ u, u ≠ 0 → ContinuousAt n u) {δ B₀ : ℝ} (hδ : 0 < δ) (hB₀ : ∀ u ∈ sphere (0 : Fin d → ℂ) 1, ‖n u‖ ≤ B₀)
    (hab : ∀ u ∈ sphere (0 : Fin d → ℂ) 1, ∀ μ : ℂ, ‖μ‖ ≤ δ → ‖∑ i, eval (u + μ • n u) (pderiv i P) * n u i - 1‖ ≤ 1 / 2) : ∃ r, Rt ρ P D (δ / 2) (2 * max B₀ 0) r := by
  let v : (Fin d → ℂ) → (Fin d → ℂ) := fun z => ((‖z‖ : ℝ) : ℂ) • n (un z)
  have hvA : ∀ (g : G) (z : Fin d → ℂ), z ≠ 0 → (cm (ρ g)).mulVec z ≠ 0 → ∃ c : ℂ, ‖c‖ * ‖(cm (ρ g)).mulVec z‖ ^ D = ‖z‖ ^ D ∧ (cm (ρ g)).mulVec (v z) = c • v ((cm (ρ g)).mulVec z) := hdir
  have hv : ∀ (z : Fin d → ℂ) (μ : ℂ), z ≠ 0 → z + μ • v z = ((‖z‖ : ℝ) : ℂ) • (un z + μ • n (un z)) := fun z μ hz => by
    rw [smul_add, un_smul hz, smul_smul, mul_comm, ← smul_smul]
  have hz0 : ∀ z : Fin d → ℂ, z ≠ 0 → ((‖z‖ : ℝ) : ℂ) ^ D ≠ 0 := fun z hz => pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))
  have hev : ∀ (z : Fin d → ℂ) (μ : ℂ), z ≠ 0 → eval (z + μ • v z) P = ((‖z‖ : ℝ) : ℂ) ^ D * eval (un z + μ • n (un z)) P := fun z μ hz => by
    rw [hv z μ hz, scale hP]
  have sol : ∀ z ∈ Tb P D (δ / 2), (∀ μ ν : ℂ, ‖μ‖ ≤ δ → ‖ν‖ ≤ δ → eval (z + μ • v z) P = eval (z + ν • v z) P → μ = ν) ∧
      ∃ μ : ℂ, ‖μ‖ ≤ δ ∧ eval (z + μ • v z) P = 1 ∧ ‖μ‖ * ‖z‖ ^ D ≤ 2 * ‖eval z P - 1‖ := fun z hz => by
    have hu : un z ∈ sphere (0 : Fin d → ℂ) 1 := mem_sphere_zero_iff_norm.2 (un_norm hz.1)
    have hzD : 0 < ‖z‖ ^ D := pow_pos (norm_pos_iff.2 hz.1) D
    obtain ⟨s1, s2⟩ := solve_near (fun μ => eval (un z + μ • n (un z)) P) (fun μ => ∑ i, eval (un z + μ • n (un z)) (pderiv i P) * n (un z) i) δ hδ.le
      (fun μ _ => hd_line P (un z) (n (un z)) μ) (hab (un z) hu)
    have e0 : eval z P = ((‖z‖ : ℝ) : ℂ) ^ D * eval (un z + (0 : ℂ) • n (un z)) P := by
      have := hev z 0 hz.1; rwa [zero_smul, add_zero] at this
    have e1 : ‖(((‖z‖ : ℝ) : ℂ) ^ D)⁻¹ - eval (un z + (0 : ℂ) • n (un z)) P‖ * ‖z‖ ^ D = ‖eval z P - 1‖ := by
      have h5 : ‖z‖ ^ D = ‖((‖z‖ : ℝ) : ℂ) ^ D‖ := by rw [norm_pow, Complex.norm_real, norm_norm]
      rw [h5, ← norm_mul, sub_mul, inv_mul_cancel₀ (hz0 z hz.1), mul_comm (eval _ P), ← e0, norm_sub_rev]
    refine ⟨fun μ ν hμ hν h => ?_, ?_⟩
    · rw [hev z μ hz.1, hev z ν hz.1] at h
      have h5 := s1 μ ν hμ hν
      have h6 : eval (un z + μ • n (un z)) P = eval (un z + ν • n (un z)) P := mul_left_cancel₀ (hz0 z hz.1) h
      change ‖μ - ν‖ ≤ 2 * ‖eval (un z + μ • n (un z)) P - eval (un z + ν • n (un z)) P‖ at h5
      rw [h6, sub_self, norm_zero, mul_zero] at h5
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h5)
    · obtain ⟨μ, h5, h6⟩ := s2 (((‖z‖ : ℝ) : ℂ) ^ D)⁻¹ (by
        have := hz.2; rw [← e1] at this
        exact le_of_mul_le_mul_right this hzD)
      refine ⟨μ, h5, ?_, ?_⟩
      · rw [hev z μ hz.1]
        change eval (un z + μ • n (un z)) P = _ at h6
        rw [h6, mul_inv_cancel₀ (hz0 z hz.1)]
      · have h7 := s1 μ 0 h5 (by rw [norm_zero]; exact hδ.le)
        change ‖μ - 0‖ ≤ 2 * ‖eval (un z + μ • n (un z)) P - eval (un z + (0 : ℂ) • n (un z)) P‖ at h7
        change eval (un z + μ • n (un z)) P = _ at h6
        rw [sub_zero, h6] at h7
        rw [← e1, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h7 hzD.le
  choose uq ex using sol
  choose m m1 m2 m3 using ex
  have vc : ∀ z : Fin d → ℂ, z ≠ 0 → ContinuousAt v z := fun z hz => by
    have h5 : un z ≠ 0 := fun h => by have := un_norm hz; rw [h, norm_zero] at this; exact zero_ne_one this
    exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt.smul (ContinuousAt.comp (f := un) (g := n) (hn _ h5) (un_cont hz))
  have vs : Continuous fun z : Tb P D (δ / 2) => v z.1 := continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (f := Subtype.val) (g := v) (vc z.1 z.2.1) continuousAt_subtype_val
  have hvb : ∀ z : Fin d → ℂ, z ≠ 0 → ‖v z‖ ≤ ‖z‖ * max B₀ 0 := fun z hz => by
    change ‖((‖z‖ : ℝ) : ℂ) • n (un z)‖ ≤ _
    rw [norm_smul, Complex.norm_real, norm_norm]
    exact mul_le_mul_of_nonneg_left ((hB₀ _ (mem_sphere_zero_iff_norm.2 (un_norm hz))).trans (le_max_left _ _)) (norm_nonneg _)
  clear_value v
  let m' : Tb P D (δ / 2) → closedBall (0 : ℂ) δ := fun z => ⟨m z.1 z.2, mem_closedBall_zero_iff.2 (m1 z.1 z.2)⟩
  have hm' : ∀ z, (m' z).1 = m z.1 z.2 := fun _ => rfl
  clear_value m'
  have hE : Continuous fun q : Tb P D (δ / 2) × closedBall (0 : ℂ) δ => eval (q.1.1 + q.2.1 • v q.1.1) P :=
    (MvPolynomial.continuous_eval P).comp ((continuous_subtype_val.comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).smul (vs.comp continuous_fst)))
  have hm : Continuous m' := by
    have : CompactSpace (closedBall (0 : ℂ) δ) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine continuous_of_isClosed_graph ?_
    have h5 : m'.graph = {q : Tb P D (δ / 2) × closedBall (0 : ℂ) δ | eval (q.1.1 + q.2.1 • v q.1.1) P = 1} := by
      ext q
      constructor
      · intro h
        have h6 : m' q.1 = q.2 := h
        change eval (q.1.1 + q.2.1 • v q.1.1) P = 1
        rw [← h6, hm']; exact m2 q.1.1 q.1.2
      · intro h
        have h7 : eval (q.1.1 + q.2.1 • v q.1.1) P = 1 := h
        change m' q.1 = q.2
        exact Subtype.ext ((hm' _).trans (uq q.1.1 q.1.2 _ _ (m1 q.1.1 q.1.2) (mem_closedBall_zero_iff.1 q.2.2) ((m2 q.1.1 q.1.2).trans h7.symm)))
    rw [h5]
    exact isClosed_eq hE continuous_const
  classical
  refine ⟨fun z => if h : z ∈ Tb P D (δ / 2) then z + m z h • v z else z, fun g z hz hz' => ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := hvA g z hz.1 hz'.1
    have hD' : 0 < ‖(cm (ρ g)).mulVec z‖ ^ D := pow_pos (norm_pos_iff.2 hz'.1) D
    have a1 : (cm (ρ g)).mulVec (z + m z hz • v z) = (cm (ρ g)).mulVec z + (m z hz * c) • v ((cm (ρ g)).mulVec z) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hc2, smul_smul]
    have a2 : eval ((cm (ρ g)).mulVec z + (m z hz * c) • v ((cm (ρ g)).mulVec z)) P = 1 := by
      rw [← a1, hinv.eval_eq]; exact m2 z hz
    have a3 : ‖m z hz * c‖ ≤ δ := by
      refine le_of_mul_le_mul_right ?_ hD'
      have b1 := m3 z hz
      have b2 := hz'.2
      rw [hinv.eval_eq] at b2
      calc ‖m z hz * c‖ * ‖(cm (ρ g)).mulVec z‖ ^ D = ‖m z hz‖ * ‖z‖ ^ D := by rw [norm_mul, mul_assoc, hc1]
        _ ≤ 2 * ‖eval z P - 1‖ := b1
        _ ≤ 2 * (δ / 2 * ‖(cm (ρ g)).mulVec z‖ ^ D) := by linarith
        _ = δ * ‖(cm (ρ g)).mulVec z‖ ^ D := by ring
    have a4 := uq _ hz' _ _ (m1 _ hz') a3 ((m2 _ hz').trans a2.symm)
    rw [dite_eq_left hz, dite_eq_left hz', a1, a4]
  · rw [continuousOn_iff_continuous_domRestrict]
    have h5 : (Tb P D (δ / 2)).domRestrict (fun z => if h : z ∈ Tb P D (δ / 2) then z + m z h • v z else z) = fun z => z.1 + (m' z).1 • v z.1 := funext fun z => by
      change (if h : z.1 ∈ Tb P D (δ / 2) then z.1 + m z.1 h • v z.1 else z.1) = _
      rw [dite_eq_left z.2, hm']
    rw [h5]
    exact continuous_subtype_val.add ((continuous_subtype_val.comp hm).smul vs)
  · rw [dite_eq_left hz]; exact m2 z hz
  · rw [dite_eq_left hz, add_sub_cancel_left, norm_smul]
    have h5 : ‖v z‖ ≤ ‖z‖ * max B₀ 0 := hvb z hz.1
    calc ‖m z hz‖ * ‖v z‖ * ‖z‖ ^ D = ‖m z hz‖ * ‖z‖ ^ D * ‖v z‖ := by ring
      _ ≤ 2 * ‖eval z P - 1‖ * (‖z‖ * max B₀ 0) := mul_le_mul (m3 z hz) h5 (norm_nonneg _) (by positivity)
      _ = 2 * max B₀ 0 * ‖eval z P - 1‖ * ‖z‖ := by ring

/-- **Retractions near a good member of a pencil**, with the same constants. -/
theorem pn_inv {W : Type} [Group W] {ρ : W →* Matrix (Fin d) (Fin d) ℝ} {F G : Po d} (iF : InvPoly ρ F) (iG : InvPoly ρ G) (s : ℂ) : InvPoly ρ (Pn F G s) := fun g => by
  have h1 := iF g
  have h2 := iG g
  rw [pact_eq] at h1 h2 ⊢
  unfold Pn
  rw [map_add, map_mul, map_mul, h1, h2, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]

theorem rt_ex {W : Type} [Group W] {ρ : W →* Matrix (Fin d) (Fin d) ℝ} (ho : Orth ρ) {F G : Po d} (iF : InvPoly ρ F) (iG : InvPoly ρ G) {D : ℕ} (hD : 1 ≤ D) (hF : F.IsHomogeneous D) (hG : G.IsHomogeneous D)
    (s₀ : ℂ) (h0 : OnlyZero (grad (Pn F G s₀))) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in 𝓝 s₀, ∃ r, Rt ρ (Pn F G s) D κ B r := by
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  let P₀ := Pn F G s₀
  let n := gn P₀
  have hS : IsCompact (sphere (0 : Fin d → ℂ) 1) := isCompact_sphere _ _
  have hS0 : ∀ u ∈ sphere (0 : Fin d → ℂ) 1, u ≠ 0 := fun u hu h => by
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hu; exact zero_ne_one hu
  let Θ : (ℂ × ℂ) → (Fin d → ℂ) → ℂ := fun z u => ∑ i, eval (u + z.2 • n u) (pderiv i (Pn F G z.1)) * n u i
  have h1 : ∀ᶠ z : ℂ × ℂ in 𝓝 (s₀, 0), ∀ u ∈ sphere (0 : Fin d → ℂ) 1, ‖Θ z u - 1‖ < 1 / 2 := by
    refine hS.eventually_forall_of_forall_eventually fun u hu => ?_
    have hn : ContinuousAt n u := gn_cont h0 (hS0 u hu)
    have hn' : ContinuousAt (fun z : (ℂ × ℂ) × (Fin d → ℂ) => n z.2) ((s₀, 0), u) := ContinuousAt.comp (f := Prod.snd) (g := n) hn continuousAt_snd
    have h2 : ContinuousAt (fun z : (ℂ × ℂ) × (Fin d → ℂ) => ‖Θ z.1 z.2 - 1‖) ((s₀, 0), u) := by
      refine (ContinuousAt.sub ?_ continuousAt_const).norm
      refine tendsto_finsetSum _ fun i _ => ?_
      refine ContinuousAt.mul ?_ ((continuous_apply i).continuousAt.comp hn')
      simp only [pn_pderiv]
      have h3 : ContinuousAt (fun z : (ℂ × ℂ) × (Fin d → ℂ) => (z.1.1, z.2 + z.1.2 • n z.2)) ((s₀, 0), u) :=
        (continuousAt_fst.fst).prodMk (continuousAt_snd.add (continuousAt_fst.snd.smul hn'))
      exact ContinuousAt.comp (f := fun z : (ℂ × ℂ) × (Fin d → ℂ) => (z.1.1, z.2 + z.1.2 • n z.2)) (g := fun q : ℂ × (Fin d → ℂ) => eval q.2 (Pn (pderiv i F) (pderiv i G) q.1))
        (pn_cont _ _).continuousAt h3
    have h4 : ‖Θ (s₀, 0) u - 1‖ = 0 := by
      have : Θ (s₀, 0) u = 1 := by
        change ∑ i, eval (u + (0 : ℂ) • n u) (pderiv i P₀) * n u i = 1
        rw [zero_smul, add_zero]; exact gn_one h0 (hS0 u hu)
      rw [this, sub_self, norm_zero]
    exact h2.eventually_lt continuousAt_const (by change ‖Θ (s₀, 0) u - 1‖ < 1 / 2; rw [h4]; norm_num)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, hab⟩ := h1
  obtain ⟨δ, hδ, hδb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hb
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn (f := n) fun u hu => (gn_cont h0 (hS0 u hu)).continuousWithinAt
  exact ⟨δ / 2, by positivity, 2 * max B₀ 0, by positivity, ha.mono fun s hs => rt_of (pn_homog hF hG s) n (pn_inv iF iG s) (fun g z hz hz' => gn_dir ho (pn_homog hF hG s₀) h0 (pn_inv iF iG s₀) g z hz hz') (fun u hu => gn_cont h0 hu) hδ hB₀
    fun u hu μ hμ => (hab hs (hδb (mem_closedBall_zero_iff.2 hμ)) u hu).le⟩

end

end N3RECB

end

end PartTE

section PartTF

noncomputable section

namespace N3RECB

open N3REC

open Set Topology Function Metric N3LAST MvPolynomial

open scoped unitInterval ContinuousMap

section

variable {W : Type} [Group W] {d : ℕ} {ρ : W →* Matrix (Fin d) (Fin d) ℝ}

/-- a point of the level -/
def Mf.mk {f : Po d} (i : InvPoly ρ f) (x : Fin d → ℂ) (h : eval x f = 1) : Mf ρ f i := (⟨x, h⟩ : {x : Fin d → ℂ // eval x f = 1})

theorem mf_mk {f : Po d} (i : InvPoly ρ f) {T : Type} [TopologicalSpace T] {u : T → (Fin d → ℂ)} (hu : Continuous u) (h : ∀ t, eval (u t) f = 1) : Continuous fun t => Mf.mk i (u t) (h t) := hu.subtype_mk h

theorem mf_val {f : Po d} {i : InvPoly ρ f} : Continuous fun x : Mf ρ f i => x.1 := continuous_subtype_val

theorem Rt.fix {P : Po d} {D : ℕ} {κ B : ℝ} {r : (Fin d → ℂ) → (Fin d → ℂ)} (h : Rt ρ P D κ B r) (hκ : 0 ≤ κ) {x : Fin d → ℂ} (hx0 : x ≠ 0) (hx : eval x P = 1) : x ∈ Tb P D κ ∧ r x = x := by
  have h1 : x ∈ Tb P D κ := ⟨hx0, by rw [hx, sub_self, norm_zero]; positivity⟩
  refine ⟨h1, ?_⟩
  have h2 := h.near x h1
  rw [hx, sub_self, norm_zero, mul_zero, zero_mul] at h2
  have h3 : 0 < ‖x‖ ^ D := pow_pos (norm_pos_iff.2 hx0) D
  have h4 : ‖r x - x‖ ≤ 0 := le_of_mul_le_mul_right (by rwa [zero_mul]) h3
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)

theorem Rt.stp {P P' : Po d} {D : ℕ} {κ B ε : ℝ} {r' : (Fin d → ℂ) → (Fin d → ℂ)} (h' : Rt ρ P' D κ B r') (hB : 0 ≤ B) (hε : ε ≤ κ) {x : Fin d → ℂ} (hx0 : x ≠ 0) (hx : eval x P = 1)
    (e1 : ‖eval x P' - eval x P‖ ≤ ε * ‖x‖ ^ D) : x ∈ Tb P' D κ ∧ ‖r' x - x‖ ≤ B * ε * ‖x‖ := by
  have h3 : 0 < ‖x‖ ^ D := pow_pos (norm_pos_iff.2 hx0) D
  rw [hx] at e1
  have h1 : x ∈ Tb P' D κ := ⟨hx0, e1.trans (mul_le_mul_of_nonneg_right hε h3.le)⟩
  refine ⟨h1, le_of_mul_le_mul_right ((h'.near x h1).trans ?_) h3⟩
  calc B * ‖eval x P' - 1‖ * ‖x‖ ≤ B * (ε * ‖x‖ ^ D) * ‖x‖ := by gcongr
    _ = B * ε * ‖x‖ * ‖x‖ ^ D := by ring

/-- one half of the comparison of two near levels -/
theorem lc_half {P P' : Po d} (iP : InvPoly ρ P) (iP' : InvPoly ρ P') {D : ℕ} {κ B ε θ : ℝ} {r r' : (Fin d → ℂ) → (Fin d → ℂ)} (h : Rt ρ P D κ B r) (h' : Rt ρ P' D κ B r') (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε : ε ≤ κ) (hθ : θ ≤ 1 / 2)
    (h3 : 3 * (B * ε) ≤ θ) (e1 : ∀ x, ‖eval x P' - eval x P‖ ≤ ε * ‖x‖ ^ D) (e2 : ∀ x z, ‖z - x‖ ≤ θ * ‖x‖ → ‖eval z P - eval x P‖ ≤ κ * (‖x‖ / 2) ^ D)
    (z0 : eval 0 P = 0) (z0' : eval 0 P' = 0) (φ : C(Mf ρ P iP, Mf ρ P' iP')) (ψ : C(Mf ρ P' iP', Mf ρ P iP)) (hφ : ∀ x, (φ x).1 = r' x.1) (hψ : ∀ y, (ψ y).1 = r y.1) (eφ : Eqv W φ) (eψ : Eqv W ψ) :
    GHo W (ψ.comp φ) (ContinuousMap.id (Mf ρ P iP)) := by
  have nz : ∀ x : Mf ρ P iP, x.1 ≠ 0 := fun x hx => by
    have h1 : eval x.1 P = 1 := x.2
    rw [hx, z0] at h1; exact zero_ne_one h1
  have nz' : ∀ x : Mf ρ P' iP', x.1 ≠ 0 := fun x hx => by
    have h1 : eval x.1 P' = 1 := x.2
    rw [hx, z0'] at h1; exact zero_ne_one h1
  have dst : ∀ x : Mf ρ P iP, ‖(ψ (φ x)).1 - x.1‖ ≤ θ * ‖x.1‖ := fun x => by
    have hx : 0 ≤ ‖x.1‖ := norm_nonneg _
    have a1 := (h'.stp hB hε (nz x) x.2 (e1 x.1)).2
    have a2 := (h.stp hB hε (nz' (φ x)) (φ x).2 (by rw [norm_sub_rev]; exact e1 (φ x).1)).2
    rw [← hφ] at a1
    rw [← hψ] at a2
    have hBε : 0 ≤ B * ε := mul_nonneg hB hε0
    have a3 : ‖(φ x).1‖ ≤ 2 * ‖x.1‖ := by
      calc ‖(φ x).1‖ = ‖((φ x).1 - x.1) + x.1‖ := by rw [sub_add_cancel]
        _ ≤ ‖(φ x).1 - x.1‖ + ‖x.1‖ := norm_add_le _ _
        _ ≤ 1 * ‖x.1‖ + ‖x.1‖ := by
          have : B * ε * ‖x.1‖ ≤ 1 * ‖x.1‖ := mul_le_mul_of_nonneg_right (by linarith) hx
          linarith
        _ = 2 * ‖x.1‖ := by ring
    calc ‖(ψ (φ x)).1 - x.1‖ = ‖((ψ (φ x)).1 - (φ x).1) + ((φ x).1 - x.1)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖(ψ (φ x)).1 - (φ x).1‖ + ‖(φ x).1 - x.1‖ := norm_add_le _ _
      _ ≤ B * ε * (2 * ‖x.1‖) + B * ε * ‖x.1‖ := add_le_add (a2.trans (mul_le_mul_of_nonneg_left a3 hBε)) a1
      _ = 3 * (B * ε) * ‖x.1‖ := by ring
      _ ≤ θ * ‖x.1‖ := mul_le_mul_of_nonneg_right h3 hx
  let Z : I × Mf ρ P iP → (Fin d → ℂ) := fun q => q.2.1 + ((q.1.1 : ℝ) : ℂ) • ((ψ (φ q.2)).1 - q.2.1)
  have hZc : Continuous Z := (mf_val.comp continuous_snd).add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
    ((mf_val.comp (ψ.continuous.comp (φ.continuous.comp continuous_snd))).sub (mf_val.comp continuous_snd)))
  have eZ : ∀ (g : W) (t : I) (x : Mf ρ P iP), Z (t, g • x) = (cm (ρ g)).mulVec (Z (t, x)) := fun g t x => by
    have a1 : ψ (φ (g • x)) = g • ψ (φ x) := by rw [eφ, eψ]
    change (g • x).1 + ((t.1 : ℝ) : ℂ) • ((ψ (φ (g • x))).1 - (g • x).1) = _
    rw [a1]
    change (cm (ρ g)).mulVec x.1 + ((t.1 : ℝ) : ℂ) • ((cm (ρ g)).mulVec (ψ (φ x)).1 - (cm (ρ g)).mulVec x.1) = (cm (ρ g)).mulVec (x.1 + ((t.1 : ℝ) : ℂ) • ((ψ (φ x)).1 - x.1))
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub]
  have hZ : ∀ q, Z q ∈ Tb P D κ := fun q => by
    have hx : 0 < ‖q.2.1‖ := norm_pos_iff.2 (nz q.2)
    have b1 : ‖Z q - q.2.1‖ ≤ θ * ‖q.2.1‖ := by
      change ‖q.2.1 + ((q.1.1 : ℝ) : ℂ) • ((ψ (φ q.2)).1 - q.2.1) - q.2.1‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_of_nonneg q.1.2.1]
      calc q.1.1 * ‖(ψ (φ q.2)).1 - q.2.1‖ ≤ 1 * ‖(ψ (φ q.2)).1 - q.2.1‖ := mul_le_mul_of_nonneg_right q.1.2.2 (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact dst q.2
    have b2 : ‖q.2.1‖ / 2 ≤ ‖Z q‖ := by
      have b3 : ‖q.2.1‖ ≤ ‖Z q‖ + ‖Z q - q.2.1‖ := by
        calc ‖q.2.1‖ = ‖Z q - (Z q - q.2.1)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      have b4 : θ * ‖q.2.1‖ ≤ 1 / 2 * ‖q.2.1‖ := mul_le_mul_of_nonneg_right hθ hx.le
      linarith
    refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
    have b5 := e2 q.2.1 (Z q) b1
    rw [show eval q.2.1 P = 1 from q.2.2] at b5
    refine b5.trans (mul_le_mul_of_nonneg_left ?_ hκ)
    exact pow_le_pow_left₀ (by positivity) b2 D
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Mf ρ P iP)) (ψ.comp φ) :=
    { toFun := fun q => Mf.mk iP (r (Z q)) (h.lev _ (hZ q))
      continuous_toFun := mf_mk iP (h.cont.comp_continuous hZc hZ) _
      map_zero_left := fun x => Subtype.ext (by
        have c1 : Z (0, x) = x.1 := by
          change x.1 + (((0 : I).1 : ℝ) : ℂ) • ((ψ (φ x)).1 - x.1) = x.1
          rw [show ((0 : I).1 : ℝ) = 0 from rfl, Complex.ofReal_zero, zero_smul, add_zero]
        change r (Z (0, x)) = x.1
        rw [c1]; exact (h.fix hκ (nz x) x.2).2)
      map_one_left := fun x => Subtype.ext (by
        have c1 : Z (1, x) = (ψ (φ x)).1 := by
          change x.1 + (((1 : I).1 : ℝ) : ℂ) • ((ψ (φ x)).1 - x.1) = _
          rw [show ((1 : I).1 : ℝ) = 1 from rfl, Complex.ofReal_one, one_smul, add_sub_cancel]
        change r (Z (1, x)) = (ψ (φ x)).1
        rw [c1]; exact (h.fix hκ (nz _) (ψ (φ x)).2).2) }
  refine GHo.symm ⟨H, fun g t x => Subtype.ext ?_⟩
  change r (Z (t, g • x)) = (cm (ρ g)).mulVec (r (Z (t, x)))
  rw [eZ]
  exact h.eqv g _ (hZ (t, x)) (by rw [← eZ]; exact hZ (t, g • x))

/-- two near levels are equivalent for the group -/
theorem lc_equiv {P P' : Po d} (iP : InvPoly ρ P) (iP' : InvPoly ρ P') {D : ℕ} {κ B ε θ : ℝ} {r r' : (Fin d → ℂ) → (Fin d → ℂ)} (h : Rt ρ P D κ B r) (h' : Rt ρ P' D κ B r') (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hε0 : 0 ≤ ε) (hε : ε ≤ κ) (hθ : θ ≤ 1 / 2)
    (h3 : 3 * (B * ε) ≤ θ) (e1 : ∀ x, ‖eval x P' - eval x P‖ ≤ ε * ‖x‖ ^ D) (e2 : ∀ x z, ‖z - x‖ ≤ θ * ‖x‖ → ‖eval z P - eval x P‖ ≤ κ * (‖x‖ / 2) ^ D)
    (e2' : ∀ x z, ‖z - x‖ ≤ θ * ‖x‖ → ‖eval z P' - eval x P'‖ ≤ κ * (‖x‖ / 2) ^ D) (z0 : eval 0 P = 0) (z0' : eval 0 P' = 0) : GEquiv W (Mf ρ P iP) (Mf ρ P' iP') := by
  have e1' : ∀ x, ‖eval x P - eval x P'‖ ≤ ε * ‖x‖ ^ D := fun x => by rw [norm_sub_rev]; exact e1 x
  have nz : ∀ x : Mf ρ P iP, x.1 ≠ 0 := fun x hx => by
    have h1 : eval x.1 P = 1 := x.2
    rw [hx, z0] at h1; exact zero_ne_one h1
  have nz' : ∀ x : Mf ρ P' iP', x.1 ≠ 0 := fun x hx => by
    have h1 : eval x.1 P' = 1 := x.2
    rw [hx, z0'] at h1; exact zero_ne_one h1
  have m1 : ∀ x : Mf ρ P iP, x.1 ∈ Tb P' D κ := fun x => (h'.stp hB hε (nz x) x.2 (e1 x.1)).1
  have m2 : ∀ x : Mf ρ P' iP', x.1 ∈ Tb P D κ := fun x => (h.stp hB hε (nz' x) x.2 (e1' x.1)).1
  let φ : C(Mf ρ P iP, Mf ρ P' iP') := ⟨fun x => Mf.mk iP' (r' x.1) (h'.lev _ (m1 x)), mf_mk iP' (h'.cont.comp_continuous mf_val m1) _⟩
  let ψ : C(Mf ρ P' iP', Mf ρ P iP) := ⟨fun x => Mf.mk iP (r x.1) (h.lev _ (m2 x)), mf_mk iP (h.cont.comp_continuous mf_val m2) _⟩
  have eφ : Eqv W φ := fun g x => Subtype.ext (h'.eqv g x.1 (m1 x) (m1 (g • x)))
  have eψ : Eqv W ψ := fun g x => Subtype.ext (h.eqv g x.1 (m2 x) (m2 (g • x)))
  exact ⟨φ, ψ, eφ, eψ, lc_half iP iP' h h' hκ hB hε0 hε hθ h3 e1 e2 z0 z0' φ ψ (fun _ => rfl) (fun _ => rfl) eφ eψ,
    lc_half iP' iP h' h hκ hB hε0 hε hθ h3 e1' e2' z0' z0 ψ φ (fun _ => rfl) (fun _ => rfl) eψ eφ⟩

theorem ev_zero {P : Po d} {D : ℕ} (hP : P.IsHomogeneous D) (hD : 1 ≤ D) : eval 0 P = 0 := by
  have h := homog_scale hP 0 (0 : Fin d → ℂ)
  rwa [zero_smul, zero_pow (by omega), zero_mul] at h

theorem pn_near {F G : Po d} {D : ℕ} (hF : F.IsHomogeneous D) (hG : G.IsHomogeneous D) (hD : 1 ≤ D) (s₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 s₀, ∀ x, ‖eval x (Pn F G s) - eval x (Pn F G s₀)‖ ≤ ε * ‖x‖ ^ D := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn (f := fun u => eval u F - eval u G) ((MvPolynomial.continuous_eval F).sub (MvPolynomial.continuous_eval G)).continuousOn
  have h1 : ∀ x, ‖eval x F - eval x G‖ ≤ max M 0 * ‖x‖ ^ D := fun x => by
    by_cases hx : x = 0
    · subst hx; rw [ev_zero hF hD, ev_zero hG hD, sub_self, norm_zero]; positivity
    · have h2 : eval x F - eval x G = ((‖x‖ : ℝ) : ℂ) ^ D * (eval (un x) F - eval (un x) G) := by
        rw [mul_sub, ← scale hF, ← scale hG, un_smul hx]
      rw [h2, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM _ (mem_sphere_zero_iff_norm.2 (un_norm hx))).trans (le_max_left _ _)) (by positivity)
  have h2 : ∀ᶠ s in 𝓝 s₀, ‖s₀ - s‖ * max M 0 < ε := by
    have hc : Continuous fun s : ℂ => ‖s₀ - s‖ * max M 0 := (continuous_const.sub continuous_id).norm.mul continuous_const
    exact hc.continuousAt.eventually_lt continuousAt_const (by rw [sub_self, norm_zero, zero_mul]; exact hε)
  filter_upwards [h2] with s hs x
  have h3 : eval x (Pn F G s) - eval x (Pn F G s₀) = (s₀ - s) * (eval x F - eval x G) := by rw [pn_eval, pn_eval]; ring
  rw [h3, norm_mul]
  calc ‖s₀ - s‖ * ‖eval x F - eval x G‖ ≤ ‖s₀ - s‖ * (max M 0 * ‖x‖ ^ D) := mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _)
    _ = ‖s₀ - s‖ * max M 0 * ‖x‖ ^ D := by ring
    _ ≤ ε * ‖x‖ ^ D := mul_le_mul_of_nonneg_right hs.le (by positivity)

theorem pn_unif {F G : Po d} {D : ℕ} (hF : F.IsHomogeneous D) (hG : G.IsHomogeneous D) (s₀ : ℂ) {κ' : ℝ} (hκ : 0 < κ') :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ ∀ᶠ s in 𝓝 s₀, ∀ x z, ‖z - x‖ ≤ θ * ‖x‖ → ‖eval z (Pn F G s) - eval x (Pn F G s)‖ ≤ κ' * ‖x‖ ^ D := by
  have hc : Continuous fun w : (ℂ × (Fin d → ℂ)) × (Fin d → ℂ) => ‖eval (w.2 + w.1.2) (Pn F G w.1.1) - eval w.2 (Pn F G w.1.1)‖ :=
    (((pn_cont F G).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.add (continuous_snd.comp continuous_fst)))).sub
      ((pn_cont F G).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).norm
  have h1 : ∀ᶠ z : ℂ × (Fin d → ℂ) in 𝓝 (s₀, 0), ∀ u ∈ sphere (0 : Fin d → ℂ) 1, ‖eval (u + z.2) (Pn F G z.1) - eval u (Pn F G z.1)‖ < κ' :=
    (isCompact_sphere (0 : Fin d → ℂ) 1).eventually_forall_of_forall_eventually fun u _ => hc.continuousAt.eventually_lt continuousAt_const (by
      change ‖eval (u + 0) (Pn F G s₀) - eval u (Pn F G s₀)‖ < κ'
      rw [add_zero, sub_self, norm_zero]; exact hκ)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, hab⟩ := h1
  obtain ⟨δ, hδ, hδb⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hb
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, ha.mono fun s hs x z hz => ?_⟩
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, mul_zero, sub_zero] at hz
    rw [norm_le_zero_iff.1 hz, sub_self, norm_zero]; positivity
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    let v : Fin d → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • (z - x)
    have hv : ‖v‖ ≤ δ := by
      change ‖((‖x‖⁻¹ : ℝ) : ℂ) • (z - x)‖ ≤ δ
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ hx', mul_comm]
      exact hz.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hx'.le)
    have hzv : z = ((‖x‖ : ℝ) : ℂ) • (un x + v) := by
      rw [smul_add, un_smul hx, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx'.ne', Complex.ofReal_one, one_smul, add_sub_cancel]
    have hP := pn_homog hF hG s
    have h2 := hab hs (hδb (mem_closedBall_zero_iff.2 hv)) (un x) (mem_sphere_zero_iff_norm.2 (un_norm hx))
    have h3 : eval z (Pn F G s) - eval x (Pn F G s) = ((‖x‖ : ℝ) : ℂ) ^ D * (eval (un x + v) (Pn F G s) - eval (un x) (Pn F G s)) := by
      rw [mul_sub, ← scale hP, ← scale hP, ← hzv, un_smul hx]
    rw [h3, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right h2.le (by positivity)

/-- **The level is locally constant** in a pencil, up to homotopy equivalence. -/
theorem lc_pencil (ho : Orth ρ) {F G : Po d} (iF : InvPoly ρ F) (iG : InvPoly ρ G) {D : ℕ} (hD : 1 ≤ D) (hF : F.IsHomogeneous D) (hG : G.IsHomogeneous D) (s₀ : ℂ) (h0 : OnlyZero (grad (Pn F G s₀))) :
    ∀ᶠ s in 𝓝 s₀, GEquiv W (Mf ρ (Pn F G s₀) (pn_inv iF iG s₀)) (Mf ρ (Pn F G s) (pn_inv iF iG s)) := by
  obtain ⟨κ, hκ, B, hB, hr⟩ := rt_ex ho iF iG hD hF hG s₀ h0
  obtain ⟨θ, hθ, hθ2, hu⟩ := pn_unif hF hG s₀ (κ' := κ / 2 ^ D) (by positivity)
  let ε := min κ (θ / (3 * (B + 1)))
  have hε : 0 < ε := lt_min hκ (by positivity)
  have h3 : 3 * (B * ε) ≤ θ := by
    have h4 : ε ≤ θ / (3 * (B + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith
  obtain ⟨r₀, hr₀⟩ := hr.self_of_nhds
  have hu0 := hu.self_of_nhds
  have cv : ∀ x : Fin d → ℂ, κ / 2 ^ D * ‖x‖ ^ D = κ * (‖x‖ / 2) ^ D := fun x => by rw [div_pow]; ring
  filter_upwards [hr, hu, pn_near hF hG hD s₀ hε] with s hrs hus hns
  obtain ⟨r, hrs⟩ := hrs
  exact lc_equiv _ _ hr₀ hrs hκ.le hB hε.le (min_le_left _ _) hθ2 h3 hns (fun x z hz => (hu0 x z hz).trans (cv x).le) (fun x z hz => (hus x z hz).trans (cv x).le)
    (ev_zero (pn_homog hF hG _) hD) (ev_zero (pn_homog hF hG _) hD)

/-- multiplication by the partial derivatives -/
def Am {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (k : ℕ) : (Fin d → homogeneousSubmodule (Fin d) ℂ k) →ₗ[ℂ] homogeneousSubmodule (Fin d) ℂ (k + t) where
  toFun q := ⟨∑ i, (q i).1 * pderiv i F, (homogeneousSubmodule (Fin d) ℂ (k + t)).sum_mem fun i _ => ((q i).2 : (q i).1.IsHomogeneous k).mul (grad_homog hF i)⟩
  map_add' q q' := Subtype.ext (by
    change ∑ i, ((q i).1 + (q' i).1) * pderiv i F = ∑ i, (q i).1 * pderiv i F + ∑ i, (q' i).1 * pderiv i F
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => add_mul _ _ _)
  map_smul' c q := Subtype.ext (by
    change ∑ i, (c • (q i).1) * pderiv i F = c • ∑ i, (q i).1 * pderiv i F
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _)

theorem am_surj {F : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : ∃ k, 1 ≤ k ∧ Surjective (Am hF k) := by
  obtain ⟨N, hN⟩ := high_mem (Ideal.span (range (grad F))) fun x hx => h0 x fun i => hx _ (Ideal.subset_span ⟨i, rfl⟩)
  refine ⟨N + 1, by omega, fun s => ?_⟩
  have h1 : s.1 ∈ Ideal.span (range (grad F)) := hN (N + 1 + t) (by omega) s.1 s.2
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
  refine ⟨fun i => ⟨homogeneousComponent (N + 1) (c i), homogeneousComponent_isHomogeneous _ _⟩, Subtype.ext ?_⟩
  change ∑ i, homogeneousComponent (N + 1) (c i) * pderiv i F = s.1
  have h2 : homogeneousComponent (N + 1 + t) s.1 = s.1 := (homogeneousComponent_of_mem s.2).trans (ite_eq_left rfl)
  rw [← h2, ← hc, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (c i), FCKOSZ.comp_mul _ _ (grad_homog hF i), mul_comm]; rfl

/-- **A pencil with one good member has finitely many bad members.** -/
theorem bad_fin {F G : Po d} {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (hG : G.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : {s : ℂ | ¬ OnlyZero (grad (Pn F G s))}.Finite := by
  obtain ⟨k, hk, hs⟩ := am_surj hF h0
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective (Am hF k) (LinearMap.range_eq_top.2 hs)
  let K : Module.End ℂ (homogeneousSubmodule (Fin d) ℂ (k + t)) := (Am hG k) ∘ₗ R - LinearMap.id
  refine ((Module.End.finite_hasEigenvalue K).preimage (f := fun s : ℂ => -s⁻¹) fun a _ b _ h => inv_injective (neg_injective h)).subset fun s hs' => ?_
  by_contra hne
  apply hs'
  let A : Module.End ℂ (homogeneousSubmodule (Fin d) ℂ (k + t)) := LinearMap.id + s • K
  have h1 : Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv0
    have h2 : v + s • K v = 0 := hv
    have hs0 : s ≠ 0 := fun h => hv0 (by rwa [h, zero_smul, add_zero] at h2)
    have h3 : K v = (-s⁻¹) • v := by
      have h4 : s • K v = -v := eq_neg_of_add_eq_zero_right h2
      rw [← inv_smul_smul₀ hs0 (K v), h4]
      exact (smul_neg s⁻¹ v).trans (neg_smul s⁻¹ v).symm
    exact hne (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 h3, hv0⟩)
  have h2 : Surjective A := LinearMap.injective_iff_surjective.1 h1
  have h3 : ∀ w, (∑ i, (R w i).1 * pderiv i (Pn F G s) : Po d) = (A w).1 := fun w => by
    have h4 : ∑ i, (R w i).1 * pderiv i F = w.1 := congrArg Subtype.val (LinearMap.congr_fun hR w)
    change _ = w.1 + s • (∑ i, (R w i).1 * pderiv i G - w.1)
    have h5 : ∀ i, (R w i).1 * pderiv i (Pn F G s) = C (1 - s) * ((R w i).1 * pderiv i F) + C s * ((R w i).1 * pderiv i G) := fun i => by
      rw [pn_pderiv]; unfold Pn; ring
    rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h4, smul_eq_C_mul, C_sub, C_1]; ring
  intro x hx
  funext j
  obtain ⟨w, hw⟩ := h2 ⟨X j ^ (k + t), by
    have := (isHomogeneous_X ℂ j).pow (k + t)
    rwa [one_mul] at this⟩
  have h4 : eval x (X j ^ (k + t) : Po d) = 0 := by
    have h5 := (h3 w).trans (congrArg Subtype.val hw)
    change _ = (X j ^ (k + t) : Po d) at h5
    rw [← h5, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_mul, show eval x (pderiv i (Pn F G s)) = 0 from hx i, mul_zero]
  rw [map_pow, eval_X] at h4
  exact pow_eq_zero_iff (by omega) |>.1 h4

/-- the Fermat form -/
def Fm (d D : ℕ) : Po d := ∑ i, X i ^ D

theorem fm_homog (D : ℕ) : (Fm d D).IsHomogeneous D := (homogeneousSubmodule (Fin d) ℂ D).sum_mem fun i _ => by
  have := (isHomogeneous_X ℂ i).pow D
  rwa [one_mul] at this

theorem fm_good {t : ℕ} (ht : 1 ≤ t) : OnlyZero (grad (Fm d (t + 1))) := fun x hx => by
  funext j
  have h1 : eval x (pderiv j (Fm d (t + 1))) = 0 := hx j
  unfold Fm at h1
  rw [map_sum, Finset.sum_eq_single j (fun i _ hi => by rw [pderiv_pow, pderiv_X_of_ne hi, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), pderiv_pow, pderiv_X_self, mul_one, map_mul, map_natCast, Nat.add_sub_cancel, map_pow, eval_X] at h1
  exact pow_eq_zero_iff (by omega) |>.1 ((mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 (by omega)))

theorem mf_congr {P P' : Po d} (e : P = P') (iP : InvPoly ρ P) (iP' : InvPoly ρ P') : GEquiv W (Mf ρ P iP) (Mf ρ P' iP') := by
  subst e
  exact ⟨ContinuousMap.id _, ContinuousMap.id _, fun _ _ => rfl, fun _ _ => rfl, ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩, ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩⟩

/-- **The level of an invariant form with an isolated critical point does not depend on the form**, up to homotopy equivalence for the group. -/
theorem mf_indep (ho : Orth ρ) {F G : Po d} (iF : InvPoly ρ F) (iG : InvPoly ρ G) {t : ℕ} (hF : F.IsHomogeneous (t + 1)) (hG : G.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) (h1 : OnlyZero (grad G)) :
    GEquiv W (Mf ρ F iF) (Mf ρ G iG) := by
  let S : Set ℂ := {s | ¬ OnlyZero (grad (Pn F G s))}
  have hS : S.Finite := bad_fin hF hG h0
  have hc : IsPreconnected Sᶜ := (hS.countable.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have e0 : Pn F G 0 = F := by simp [Pn]
  have e1 : Pn F G 1 = G := by simp [Pn]
  have m0 : (0 : ℂ) ∈ Sᶜ := fun h => h (by rw [e0]; exact h0)
  have m1 : (1 : ℂ) ∈ Sᶜ := fun h => h (by rw [e1]; exact h1)
  have key := hc.induction₂ (fun s s' => GEquiv W (Mf ρ (Pn F G s) (pn_inv iF iG s)) (Mf ρ (Pn F G s') (pn_inv iF iG s')))
    (fun s hs => nhdsWithin_le_nhds (lc_pencil ho iF iG (by omega) hF hG s (not_not.1 hs)))
    (fun _ _ _ _ _ _ a b => a.trans b) (fun _ _ _ _ a => a.symm) m0 m1
  exact (mf_congr e0.symm iF _).trans (key.trans (mf_congr e1 _ iG))

end

theorem tr_inv {d : ℕ} (p : Po d) : InvPoly (1 : Unit →* Matrix (Fin d) (Fin d) ℝ) p := fun g => poly_ext fun x => by
  rw [pact_eq, eval_lsub, MonoidHom.one_apply, cm_one, Matrix.one_mulVec]

/-- **Every good form has the level of the Fermat form**, up to homotopy equivalence. -/
theorem lv_fermat {d : ℕ} {F : Po d} {t : ℕ} (ht : 1 ≤ t) (hF : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : Nonempty (Lv F ≃ₕ Lv (Fm d (t + 1))) := by
  obtain ⟨f, f', -, -, ⟨H, -⟩, ⟨H', -⟩⟩ := mf_indep (ρ := (1 : Unit →* Matrix (Fin d) (Fin d) ℝ)) (fun g => by rw [MonoidHom.one_apply, Matrix.transpose_one, Matrix.mul_one])
    (tr_inv F) (tr_inv (Fm d (t + 1))) hF (fm_homog (t + 1)) h0 (fm_good ht)
  have e : Mf (1 : Unit →* Matrix (Fin d) (Fin d) ℝ) F (tr_inv F) ≃ₕ Mf (1 : Unit →* Matrix (Fin d) (Fin d) ℝ) (Fm d (t + 1)) (tr_inv _) := ⟨f, f', ⟨H⟩, ⟨H'⟩⟩
  exact ⟨e⟩

/-- **The homotopy type of the level** of a form with an isolated critical point. -/
theorem lv_wedge {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) {F : Po d} (hF : F.IsHomogeneous (t + 1)) (h0 : OnlyZero (grad F)) : Nonempty (Lv F ≃ₕ Wdg (t ^ d) (d - 1)) := by
  have key : ∀ h, h = 1 * (t + 1) → Nonempty (Lv (Fm d h) ≃ₕ Wdg ((h - 1) ^ d) (d - 1)) := by
    rintro _ rfl
    have : NeZero (1 * (t + 1)) := ⟨by omega⟩
    obtain ⟨f, f', H, H', -⟩ := N3FERM.equivYF (r := 1) (n := d) (k := t + 1)
    have e1 : N3FERM.Y d (1 * (t + 1)) ≃ₕ N3FERM.Fer d (1 * (t + 1)) := ⟨f, f', ⟨H⟩, ⟨H'⟩⟩
    have e2 : Lv (Fm d (1 * (t + 1))) ≃ₜ N3FERM.Fer d (1 * (t + 1)) := (Homeomorph.refl (Fin d → ℂ)).subtype fun x => by
      change eval x (Fm d (1 * (t + 1))) = 1 ↔ ∑ i, x i ^ (1 * (t + 1)) = 1
      unfold Fm
      simp only [map_sum, map_pow, eval_X]
    obtain ⟨e3⟩ := N3FERM.Y_wedge d (1 * (t + 1)) hd
    rw [show ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) by omega] at e3
    obtain ⟨e4⟩ := wdg_of ((1 * (t + 1) - 1) ^ d) (d - 1)
    exact ⟨e2.toHomotopyEquiv.trans (e1.symm.trans (e3.trans e4))⟩
  obtain ⟨a⟩ := lv_fermat ht hF h0
  obtain ⟨b⟩ := key (t + 1) (one_mul _).symm
  exact ⟨a.trans b⟩

end N3RECB

end

end PartTF
