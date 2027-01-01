/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OrthConvex
public import Library.MilnorTools.OneOfOpen
public import Library.MilnorTools.FrameIndep

@[expose] public section

/-!
# From one base map and the quarter turns to the period map

HAND PROOF. `FlatOn` is a continuous map `Γ` from an open set of `ℂⁿ` to the regular orbit space that is locally the inverse of `n` independent solutions of the
flat system. Two such maps on a connected open set that agree near a point are equal (`FlatOn.uniq`). By uniqueness on the convex tube, `Γ(e^(iθ) w)` is `Γ(w)`
turned by the corresponding angle, `|θ| < π` (`FlatOn.rot`).

(1) Glueing at a wall. After a small turn both one-sided limits on a half wall exist (`rt_lim`). If the two maps agree near one point of the half wall, they
agree along all of it, as the overlap is convex (`wall_core`). It is enough that they agree at the points with one real coordinate, because an analytic function
that is 0 there is 0 (`germ_of`, `real_id`).

(2) `cross`: if the quarter turn relations hold from the cluster `C` to `X`, and `Y` is a flip of `X`, they hold from `C` to `Y`: take a point whose image is on
the common wall and pass from `X` to `Y` there. A generic segment shows that each cluster is reached from the first one by such flips (`walk`). So `Bridge`
gives all relations, and a compatible family of maps on the tubes (`allRel`, `fam_wall`, `tube_of_bridge`).

(3) `slit_flat`: the family glues to a flat map over the walls. Near a point of an open wall the first function is `ν t²/2 (1 + o(1))` with `ν > 0`
(`wall_loc`). So a small half circle round the wall lifts (`small`, `half_turn`), and it returns to its start up to a real shear.

(4) `shear_zero`: the shear is 0. Else there is a point of the closed chamber on another wall whose sheared coordinates are still in the domain. Then the map to
the regular orbit space would have a limit at a point that is not regular, which is not possible (`no_lim`).

(5) `one_sheet`: so all half turns close, the lift over the chamber extends to a section over the regular set (`section_ex`), and the covering is injective.

(6) `hol_of_base`: the two inputs `Base` (one base map) and `Bridge` (the quarter turns) give the period theorem at level one, `HolForm`.

FIDELITY. Support file: it states no printed result of a paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm)

open FANCHAR (Lists)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `A w`, for a real matrix `A` and a complex vector `w`. -/
noncomputable def rm (A : Matrix B B ℝ) (w : B → ℂ) : B → ℂ := (A.map ((↑) : ℝ → ℂ)).mulVec w

/-- The turn by the angle `θ` on `V_ℂ^reg / W`: `[z] ↦ [e^(2iθ/(h+2)) z]`. It multiplies the solutions by `e^(iθ)`. -/
noncomputable def tn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : ℝ) : Orb cs → Orb cs := mo cs (REDUCE.lam χ * ((θ : ℂ) * Complex.I))

/-- A FLAT MAP on `N ⊆ ℂ^n`: `Γ : N → V_ℂ^reg / W` is continuous, and near each point, for each lift of its value, it is a local inverse of `n` independent solutions (this is (T1) of `REDUCE.IsTube`, on `N`). -/
def FlatOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Γ : (B → ℂ) → Orb cs) (N : Set (B → ℂ)) : Prop :=
  ContinuousOn Γ N ∧ ∀ w ∈ N, ∀ e, Γ w = oc cs e → ∃ g, TFrame cs χ Γ w e g

def Left {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Γ₀ : (B → ℂ) → Orb cs) (c : B → B →₀ ℝ) (Γ : (B → ℂ) → Orb cs) : Prop :=
  ∀ w ∈ HP B, Complex.I • rm (Gm cs χ c O)⁻¹ w ∈ HP B → Γ w = tn cs χ (-(Real.pi / 2)) (Γ₀ (Complex.I • rm (Gm cs χ c O)⁻¹ w))

/-- The same for the turn by `+π/2`: `Γ(w) = e^(iπ/(h+2)) Γ₀(-i G(O,c) w)` at all `w` in the tube for which the point `-i G(O,c) w` is in the tube. -/
def Right {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Γ₀ : (B → ℂ) → Orb cs) (c : B → B →₀ ℝ) (Γ : (B → ℂ) → Orb cs) : Prop :=
  ∀ w ∈ HP B, -Complex.I • rm (Gm cs χ O c) w ∈ HP B → Γ w = tn cs χ (Real.pi / 2) (Γ₀ (-Complex.I • rm (Gm cs χ O c) w))

/-- **STEP, in the form without walls.** For each cluster list `c` one flat map on the full tube joins the two quarter turns of the base map `Γ₀`. -/
def Bridge {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Γ₀ : (B → ℂ) → Orb cs) : Prop :=
  ∀ c, Lists χ c → ∃ Γ, FlatOn cs χ Γ (HP B) ∧ Left χ Γ₀ c Γ ∧ Right χ Γ₀ c Γ

def Base (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (s : B → ℝ) (Γ₀ : (B → ℂ) → Orb cs) : Prop :=
  FlatOn cs χ Γ₀ (HP B) ∧ ∃ t ∈ Set.Ioo 0 (Real.pi / 2), ∃ x ∈ oCh M, ∃ e : Reg cs, vc cs e.1 = Complex.exp (2 / ((χ.order : ℂ) + 2) * ((t : ℂ) * Complex.I)) • re2c x ∧
    TFrame cs χ Γ₀ (QQ χ s p (vc cs e.1)) e (QQ χ s p)

end Def

end CLCROSS

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame frame_scale euler mo_add mo_zero HP_open)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (IsRealForm IsFrame rv rv_emb ev_iff frame_inv frame_an)

open FANCHAR (Lists)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem tn_add (s t : ℝ) (x : Orb cs) : tn cs χ (s + t) x = tn cs χ s (tn cs χ t x) := by
  unfold tn; rw [← mo_add]; congr 1; push_cast; ring

theorem tn_zero (x : Orb cs) : tn cs χ 0 x = x := by
  unfold tn; rw [Complex.ofReal_zero, zero_mul, mul_zero, mo_zero]

theorem tn_neg (t : ℝ) (x : Orb cs) : tn cs χ (-t) (tn cs χ t x) = x := by rw [← tn_add, neg_add_cancel, tn_zero]

theorem tn_neg' (t : ℝ) (x : Orb cs) : tn cs χ t (tn cs χ (-t) x) = x := by rw [← tn_add, add_neg_cancel, tn_zero]

theorem tn_cont' (t : ℝ) : Continuous (tn cs χ t) := by
  have h1 : Continuous fun x : Orb cs => ((REDUCE.lam χ * ((t : ℂ) * Complex.I), x) : ℂ × Orb cs) := Continuous.prodMk_right _
  exact (mo_cont cs).comp h1

variable {Γ Γ' : (B → ℂ) → Orb cs} {N N' : Set (B → ℂ)}

theorem FlatOn.mono (h : FlatOn cs χ Γ N) (hN : N' ⊆ N) : FlatOn cs χ Γ N' := ⟨h.1.mono hN, fun w hw => h.2 w (hN hw)⟩

theorem FlatOn.at (h : FlatOn cs χ Γ N) (hN : IsOpen N) {w : B → ℂ} (hw : w ∈ N) : ContinuousAt Γ w := h.1.continuousAt (hN.mem_nhds hw)

/-- a flat map after a linear change of the coordinates and before a turn is flat -/
theorem FlatOn.lin (h : FlatOn cs χ Γ N) (θ : ℝ) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) : FlatOn cs χ (fun w => tn cs χ θ (Γ (L w))) (L ⁻¹' N) := by
  have hL : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
  refine ⟨(tn_cont' θ).comp_continuousOn (h.1.comp hL.continuousOn fun w hw => hw), fun w hw e he => ?_⟩
  set s : ℂ := REDUCE.lam χ * (((-θ : ℝ) : ℂ) * Complex.I) with hs
  let e₁ : Reg cs := ⟨mv cs s e.1, reg_mv cs e.2⟩
  have h1 : Γ (L w) = oc cs e₁ := by
    have h2 := congrArg (tn cs χ (-θ)) he
    simp only [tn_neg] at h2
    rw [h2]; rfl
  obtain ⟨g, h3, h4, h5⟩ := h.2 (L w) hw e₁ h1
  refine ⟨fun z => L.symm (g (Complex.exp s • z)), he, frame_scale (vc_mv cs s e.1) h4 L.symm, ?_⟩
  have h6 : Continuous fun q : (B → ℂ) × Reg cs => (L q.1, (⟨mv cs s q.2.1, reg_mv cs q.2.2⟩ : Reg cs)) :=
    (hL.comp continuous_fst).prodMk (((mv_cont cs).comp (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
  filter_upwards [(h6.tendsto (w, e)).eventually h5] with q h7 h8
  have h9 : Γ (L q.1) = oc cs ⟨mv cs s q.2.1, reg_mv cs q.2.2⟩ := by
    have h2 := congrArg (tn cs χ (-θ)) h8
    simp only [tn_neg] at h2
    rw [h2]; rfl
  have h10 := h7 h9
  show L.symm (g (Complex.exp s • vc cs q.2.1)) = q.1
  rw [LinearEquiv.symm_apply_eq, ← h10]
  exact congrArg g (vc_mv cs s q.2.1).symm

theorem FlatOn.congr (h : FlatOn cs χ Γ N) (hN : IsOpen N) (hE : Set.EqOn Γ' Γ N) : FlatOn cs χ Γ' N := by
  refine ⟨h.1.congr hE, fun w hw e he => ?_⟩
  obtain ⟨g, h1, h2, h3⟩ := h.2 w hw e ((hE hw).symm.trans he)
  refine ⟨g, he, h2, ?_⟩
  filter_upwards [h3, (continuous_fst.tendsto (w, e)).eventually (hN.mem_nhds hw)] with q h4 h5 h6
  exact h4 ((hE h5).symm.trans h6)

/-- uniqueness of the continuation -/
theorem FlatOn.uniq (hM : IsIrreducible M) (hN : IsOpen N) (hc : IsPreconnected N) (h : FlatOn cs χ Γ N) (h' : FlatOn cs χ Γ' N) {w₀ : B → ℂ} (h0 : w₀ ∈ N) (he : Γ =ᶠ[𝓝 w₀] Γ') : Set.EqOn Γ Γ' N :=
  uniq_cont hM hN hc h.1 h'.1 h.2 h'.2 h0 he

/-- homogeneity for small angles -/
theorem FlatOn.hom (h : FlatOn cs χ Γ N) (hN : IsOpen N) {w : B → ℂ} (hw : w ∈ N) : ∀ᶠ t : ℝ in 𝓝 0, Γ (Complex.exp ((t : ℂ) * Complex.I) • w) = tn cs χ t (Γ w) := by
  obtain ⟨e, he⟩ := oc_surj cs (Γ w)
  obtain ⟨g, hf⟩ := h.2 w hw e he.symm
  obtain ⟨h0, h1⟩ := near_right hf (h.at hN hw)
  have h4 : Tendsto (fun t : ℝ => (⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs)) (𝓝 0) (𝓝 e) := by
    have : Continuous fun t : ℝ => (⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs) :=
      ((mv_cont cs).comp ((by fun_prop : Continuous fun t : ℝ => REDUCE.lam χ * ((t : ℂ) * Complex.I)).prodMk continuous_const)).subtype_mk _
    have h5 := this.tendsto 0
    have h6 : (⟨mv cs (REDUCE.lam χ * (((0 : ℝ) : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs) = e := Subtype.ext (by simp [mv_zero])
    rwa [h6] at h5
  filter_upwards [h4.eventually h1, euler hf.2.1] with t h2 h3
  have h5 : g (rv cs ⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩) = Complex.exp ((t : ℂ) * Complex.I) • w := by
    show g (vc cs (mv cs _ e.1)) = _
    rw [vc_mv, h3]; exact congrArg _ h0
  rw [h5] at h2
  rw [h2, ← he]; rfl

theorem im_exp_mul (t : ℝ) (z : ℂ) : (Complex.exp ((t : ℂ) * Complex.I) * z).im = Real.cos t * z.im + Real.sin t * z.re := by
  rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem exp_smul_smul (s t : ℝ) (w : B → ℂ) : Complex.exp ((s : ℂ) * Complex.I) • Complex.exp ((t : ℂ) * Complex.I) • w = Complex.exp (((s + t : ℝ) : ℂ) * Complex.I) • w := by
  rw [smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring

/-- between two times in the open half-plane, less than `π` apart, the point stays in the half-plane -/
theorem HP_between {w : B → ℂ} (h0 : w ∈ HP B) {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (h1 : Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B) {t : ℝ} (ht : t ∈ Set.Icc 0 θ) :
    Complex.exp ((t : ℂ) * Complex.I) • w ∈ HP B := fun i => by
  have a0 : 0 < (w i).im := h0 i
  have a1 : 0 < Real.cos θ * (w i).im + Real.sin θ * (w i).re := by rw [← im_exp_mul]; exact h1 i
  show 0 < (Complex.exp ((t : ℂ) * Complex.I) * w i).im
  rw [im_exp_mul]
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hπ
  have s1 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hπ.le)
  have s2 : 0 ≤ Real.sin (θ - t) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have e1 : Real.sin θ * (Real.cos t * (w i).im + Real.sin t * (w i).re) = Real.sin (θ - t) * (w i).im + Real.sin t * (Real.cos θ * (w i).im + Real.sin θ * (w i).re) := by
    rw [Real.sin_sub]; ring
  have e2 : 0 < Real.sin θ * (Real.cos t * (w i).im + Real.sin t * (w i).re) := by
    rw [e1]
    rcases s1.eq_or_lt with h | h
    · have h2 : t = 0 := by
        rcases ht.1.eq_or_lt with h3 | h3
        · exact h3.symm
        · exact absurd h (Real.sin_pos_of_pos_of_lt_pi h3 (lt_of_le_of_lt ht.2 hπ)).ne
      rw [h2, sub_zero, Real.sin_zero, zero_mul, add_zero]; exact mul_pos s0 a0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg s2 a0.le) (mul_pos h a1)
  exact pos_of_mul_pos_right (by linarith) s0.le

/-- homogeneity in the tube, for a positive angle -/
theorem FlatOn.rot' (hM : IsIrreducible M) (h : FlatOn cs χ Γ (HP B)) {w : B → ℂ} (h0 : w ∈ HP B) {θ : ℝ} (hθ : 0 < θ) (hπ : θ < Real.pi) (h1 : Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B) :
    Γ (Complex.exp ((θ : ℂ) * Complex.I) • w) = tn cs χ θ (Γ w) := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have : PreconnectedSpace (Set.Icc 0 θ) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  let f : Set.Icc 0 θ → Orb cs := fun t => tn cs χ (-t.1) (Γ (Complex.exp (((t.1 : ℝ) : ℂ) * Complex.I) • w))
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    have h2 := h.hom HP_open (HP_between h0 hθ hπ h1 t.2)
    have h3 : Tendsto (fun t' : Set.Icc 0 θ => t'.1 - t.1) (𝓝 t) (𝓝 0) := by
      have h4 : Continuous fun t' : Set.Icc 0 θ => t'.1 - t.1 := by fun_prop
      simpa using h4.tendsto t
    filter_upwards [h3.eventually h2] with t' h5
    show tn cs χ _ (Γ _) = tn cs χ _ (Γ _)
    rw [exp_smul_smul, sub_add_cancel] at h5
    rw [h5, ← tn_add]; congr 1; ring
  have h6 := hf.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ ⟨θ, hθ.le, le_rfl⟩) (Set.mem_univ ⟨0, le_rfl, hθ.le⟩)
  have h7 : tn cs χ (-θ) (Γ (Complex.exp ((θ : ℂ) * Complex.I) • w)) = Γ w := by
    have h8 : tn cs χ (-θ) (Γ (Complex.exp ((θ : ℂ) * Complex.I) • w)) = tn cs χ (-0) (Γ (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • w)) := h6
    rw [h8]; simp [tn_zero]
  rw [← h7, tn_neg']

/-- **homogeneity in the tube**: `Γ(e^(iθ) w) = tn(θ) Γ(w)` if both points are in the tube and `|θ| < π` -/
theorem FlatOn.rot (hM : IsIrreducible M) (h : FlatOn cs χ Γ (HP B)) {w : B → ℂ} (h0 : w ∈ HP B) {θ : ℝ} (hθ : |θ| < Real.pi) (h1 : Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B) :
    Γ (Complex.exp ((θ : ℂ) * Complex.I) • w) = tn cs χ θ (Γ w) := by
  rcases lt_trichotomy θ 0 with h2 | h2 | h2
  · have h3 := h.rot' hM (w := Complex.exp ((θ : ℂ) * Complex.I) • w) h1 (θ := -θ) (by linarith) (by rwa [abs_of_neg h2] at hθ) (by rw [exp_smul_smul, neg_add_cancel]; simpa using h0)
    rw [exp_smul_smul, neg_add_cancel] at h3
    have h4 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) • w = w := by simp
    rw [h4] at h3
    rw [h3, tn_neg']
  · subst h2; simp [tn_zero]
  · exact h.rot' hM h0 h2 (by rwa [abs_of_pos h2] at hθ) h1

end A

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open CLMAXI (rv rv_emb ev_iff frame_inv frame_an)

open FANCHAR (Lists)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {Γ Γ' Δ : (B → ℂ) → Orb cs} {N U : Set (B → ℂ)}

theorem HP_convex : Convex ℝ (HP B) := by
  have : HP B = ⋂ i, {w : B → ℂ | 0 < (w i).im} := by ext w; simp [HP]
  rw [this]
  refine convex_iInter fun i => ?_
  exact convex_halfSpace_gt (IsLinearMap.mk (fun x y => by simp) fun c x => by simp) 0

/-- the multiplication by `e^(iθ)` -/
noncomputable def sE (B : Type) (θ : ℝ) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) (Complex.exp_ne_zero _)

/-- `Γ` read after a turn by `θ`: `w ↦ tn(-θ) Γ(e^(iθ) w)` -/
noncomputable def rt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : ℝ) (Γ : (B → ℂ) → Orb cs) (w : B → ℂ) : Orb cs := tn cs χ (-θ) (Γ (Complex.exp ((θ : ℂ) * Complex.I) • w))

theorem lin_cont (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) : Continuous L := L.toLinearMap.continuous_of_finiteDimensional

theorem rt_flat (h : FlatOn cs χ Γ N) (θ : ℝ) : FlatOn cs χ (rt cs χ θ Γ) {w | Complex.exp ((θ : ℂ) * Complex.I) • w ∈ N} := h.lin (-θ) (sE B θ)

theorem rt_eq (hM : IsIrreducible M) (h : FlatOn cs χ Γ (HP B)) {θ : ℝ} (hθ : |θ| < Real.pi) {w : B → ℂ} (h0 : w ∈ HP B) (h1 : Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B) : rt cs χ θ Γ w = Γ w := by
  unfold rt; rw [h.rot hM h0 hθ h1, tn_neg]

theorem lin_flat (h : FlatOn cs χ Γ N) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) : FlatOn cs χ (fun w => Γ (L w)) (L ⁻¹' N) := by
  have h1 := h.lin 0 L
  simp only [tn_zero] at h1
  exact h1

theorem pre_open (hN : IsOpen N) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) : IsOpen (L ⁻¹' N) := hN.preimage (lin_cont L)

theorem pre_convex (hN : Convex ℝ N) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) : Convex ℝ (L ⁻¹' N) := hN.linear_preimage (L.toLinearMap.restrictScalars ℝ)

/-- the limit of a flat map at a point that a turn moves into the tube -/
theorem rt_lim (hM : IsIrreducible M) (h : FlatOn cs χ Γ (HP B)) {θ : ℝ} (hθ : |θ| < Real.pi) {w : B → ℂ} (h1 : Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B) :
    Tendsto Γ (𝓝[HP B] w) (𝓝 (rt cs χ θ Γ w)) := by
  have ho : IsOpen {w : B → ℂ | Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B θ)
  refine (((rt_flat h θ).at ho h1).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ho.mem_nhds h1)] with v h2 h3 using rt_eq hM h hθ h2 h3

/-- the half walls: `w_k` is real with the sign `σ`, the other coordinates are in the open half-plane -/
def HWall (σ : ℝ) (k : B) (w : B → ℂ) : Prop := (w k).im = 0 ∧ 0 < σ * (w k).re ∧ ∀ i, i ≠ k → 0 < (w i).im

theorem HWall.turn {σ : ℝ} {k : B} {w : B → ℂ} (h : HWall σ k w) : ∀ᶠ θ : ℝ in 𝓝[>] 0, Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : i = k
  · subst hi
    have hσ : σ ≠ 0 := fun h0 => by have := h.2.1; rw [h0, zero_mul] at this; exact lt_irrefl _ this
    have h2 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < Real.pi / |σ| := nhdsWithin_le_nhds (gt_mem_nhds (div_pos Real.pi_pos (abs_pos.2 hσ)))
    filter_upwards [self_mem_nhdsWithin, h2] with θ (h3 : 0 < θ) h4
    show 0 < (Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I) * w i).im
    rw [im_exp_mul, h.1, mul_zero, zero_add]
    have h5 : |σ| * θ < Real.pi := by rw [lt_div_iff₀ (abs_pos.2 hσ)] at h4; linarith
    have h6 := h.2.1
    rcases lt_or_gt_of_ne hσ with h7 | h7
    · rw [abs_of_neg h7] at h5
      have h8 : 0 < Real.sin (-(σ * θ)) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by linarith)
      rw [Real.sin_neg] at h8
      have h9 : (w i).re < 0 := by nlinarith
      nlinarith
    · rw [abs_of_pos h7] at h5
      have h8 : 0 < Real.sin (σ * θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) h5
      have h9 : 0 < (w i).re := by nlinarith
      positivity
  · have h1 : Continuous fun θ : ℝ => (Complex.exp (((σ * θ : ℝ) : ℂ) * Complex.I) * w i).im := by fun_prop
    have h2 := h1.tendsto 0
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    exact (h2.eventually (lt_mem_nhds (h.2.2 i hi))).filter_mono nhdsWithin_le_nhds

theorem HWall.cl {σ : ℝ} {k : B} {w : B → ℂ} (h : HWall σ k w) : (𝓝[HP B] w).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨w + fun _ => ((ε / 2 : ℝ) : ℂ) * Complex.I, fun i => ?_, ?_⟩
  · show 0 < (w i + ((ε / 2 : ℝ) : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    by_cases hi : i = k
    · subst hi; rw [h.1]; linarith
    · have := h.2.2 i hi; linarith
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ε / 2)).2 fun i => ?_) (half_lt_self hε)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- a function that is 0 at the points with a real coordinate `k` is 0 -/
theorem slice_zero {f : (B → ℂ) → ℂ} {w₀ : B → ℂ} (hf : AnalyticAt ℂ f w₀) {k : B} (hk : (w₀ k).im = 0) (h : ∀ᶠ v in 𝓝 w₀, (v k).im = 0 → f v = 0) : ∀ᶠ v in 𝓝 w₀, f v = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.eventually_analyticAt.and h)
  filter_upwards [Metric.ball_mem_nhds w₀ hr] with v hv
  have hup : ∀ ζ ∈ Metric.ball (w₀ k) r, Function.update v k ζ ∈ Metric.ball w₀ r := fun ζ hζ => by
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hv ⊢
    intro i
    by_cases hi : i = k
    · subst hi; rw [Function.update_self]; exact hζ
    · rw [Function.update_of_ne hi]; exact hv i
  have h1 : AnalyticOnNhd ℂ (fun ζ : ℂ => f (Function.update v k ζ)) (Metric.ball (w₀ k) r) := fun ζ hζ => by
    have h2 : AnalyticAt ℂ (fun ζ : ℂ => Function.update v k ζ) ζ := by
      refine AnalyticAt.pi fun i => ?_
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne hi]; exact analyticAt_const
    exact AnalyticAt.comp (g := f) (f := fun ζ : ℂ => Function.update v k ζ) (hb _ (hup ζ hζ)).1 h2
  have h3 : ∃ᶠ ζ in 𝓝[≠] (w₀ k), f (Function.update v k ζ) = 0 := by
    have h4 : Tendsto (fun t : ℝ => w₀ k + (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] (w₀ k)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h5 : Continuous fun t : ℝ => w₀ k + (t : ℂ) := by fun_prop
        have h6 := h5.tendsto 0
        rw [Complex.ofReal_zero, add_zero] at h6
        exact h6.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht h5
        exact ht (by simpa using h5)
    refine h4.frequently (Eventually.frequently ?_)
    have h7 : Tendsto (fun t : ℝ => w₀ k + (t : ℂ)) (𝓝[≠] 0) (𝓝 (w₀ k)) := h4.mono_right nhdsWithin_le_nhds
    filter_upwards [h7.eventually (Metric.ball_mem_nhds _ hr)] with t ht
    exact (hb _ (hup _ ht)).2 (by simp [hk])
  have h8 := h1.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) h3
  have h9 := h8 (show v k ∈ Metric.ball (w₀ k) r from by rw [Metric.mem_ball, dist_pi_lt_iff hr] at hv; exact hv k)
  simpa using h9

/-- two flat maps that agree at the points with a real coordinate `k` agree -/
theorem real_id (hU : IsOpen U) (h₁ : FlatOn cs χ Γ U) (h₂ : FlatOn cs χ Γ' U) {w₀ : B → ℂ} (h0 : w₀ ∈ U) {k : B} (hk : (w₀ k).im = 0) (h : ∀ᶠ v in 𝓝 w₀, (v k).im = 0 → Γ v = Γ' v) :
    Γ =ᶠ[𝓝 w₀] Γ' := by
  obtain ⟨e, he⟩ := oc_surj cs (Γ w₀)
  obtain ⟨g₁, k₁⟩ := h₁.2 w₀ h0 e he.symm
  obtain ⟨g₂, k₂⟩ := h₂.2 w₀ h0 e (by rw [← h.self_of_nhds hk, he])
  have c₁ := h₁.at hU h0
  have c₂ := h₂.at hU h0
  obtain ⟨H, a1, a2, a3⟩ := loc_inv (frame_an k₁.2.1) k₁.2.1.2
  have b0 : g₁ (vc cs e.1) = w₀ := (near_right k₁ c₁).1
  have b1 : H (vc cs e.1) = w₀ := (a1 _).trans b0
  rw [b0] at a3
  have b2 : H.symm w₀ = vc cs e.1 := by rw [← b1]; exact H.left_inv a2
  have hF : AnalyticAt ℂ (fun v => g₂ (H.symm v)) w₀ := AnalyticAt.comp (g := g₂) (f := H.symm) (by rw [b2]; exact frame_an k₂.2.1) a3
  have h3 := k₂.2.2
  rw [nhds_prod_eq, eventually_prod_iff] at h3
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := h3
  have h4 : ∀ᶠ v in 𝓝 w₀, (v k).im = 0 → ∀ i, g₂ (H.symm v) i - v i = 0 := by
    filter_upwards [near_lift k₁ c₁ (hp2.and (ev_iff.2 (H.open_source.mem_nhds a2))), h, hp1] with v ⟨e', ⟨c1, c2⟩, c3, c4⟩ c5 c6 c7 i
    have c8 : H.symm v = rv cs e' := by rw [← c4, ← a1]; exact H.left_inv c2
    have c9 : g₂ (rv cs e') = v := hp c6 c1 (by rw [← c5 c7, c3])
    rw [c8, c9, sub_self]
  have h5 : ∀ᶠ v in 𝓝 w₀, ∀ i, g₂ (H.symm v) i - v i = 0 := eventually_all.2 fun i =>
    slice_zero (f := fun v => g₂ (H.symm v) i - v i) ((((ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).analyticAt _).comp hF).sub ((ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ).analyticAt w₀)) hk (h4.mono fun v hv hv' => hv hv' i)
  refine eq_near k₁ k₂ c₁ c₂ ?_
  have h6 : Tendsto g₁ (𝓝 (rv cs e)) (𝓝 w₀) := by
    have := (frame_an k₁.2.1).continuousAt.tendsto
    rw [b0] at this; exact this
  filter_upwards [h6.eventually h5, H.open_source.mem_nhds a2] with z h7 h8
  have h9 : H.symm (g₁ z) = z := by rw [← a1]; exact H.left_inv h8
  rw [h9] at h7
  exact funext fun i => (sub_eq_zero.1 (h7 i)).symm

end A

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open ONECLUSTER (flip_neg)

open CLMAXI (rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists)

section Mat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

theorem rm_cx (A : Matrix B B ℝ) (u v : B → ℝ) : rm A (cx u v) = cx (A.mulVec u) (A.mulVec v) := cx_mul A u v

theorem rm_mul (A C : Matrix B B ℝ) (w : B → ℂ) : rm (A * C) w = rm A (rm C w) := by
  unfold rm; rw [Matrix.mulVec_mulVec, map_mulc]

theorem rm_one (w : B → ℂ) : rm (1 : Matrix B B ℝ) w = w := by unfold rm; rw [map_onec, Matrix.one_mulVec]

theorem rm_smul (A : Matrix B B ℝ) (z : ℂ) (w : B → ℂ) : rm A (z • w) = z • rm A w := by unfold rm; rw [Matrix.mulVec_smul]

theorem rm_im (A : Matrix B B ℝ) (w : B → ℂ) (i : B) : (rm A w i).im = A.mulVec (fun j => (w j).im) i := by
  show (∑ j, ((A i j : ℝ) : ℂ) * w j).im = ∑ j, A i j * (w j).im
  rw [Complex.im_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Complex.im_ofReal_mul]

theorem rm_re (A : Matrix B B ℝ) (w : B → ℂ) (i : B) : (rm A w i).re = A.mulVec (fun j => (w j).re) i := by
  show (∑ j, ((A i j : ℝ) : ℂ) * w j).re = ∑ j, A i j * (w j).re
  rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => by rw [Complex.re_ofReal_mul]

/-- a complex number of absolute value 1 times an invertible real matrix, as a linear equivalence -/
noncomputable def zE (z : ℂ) (hz : z ≠ 0) {A C : Matrix B B ℝ} (h1 : A * C = 1) (h2 : C * A = 1) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := (mEq h1 h2).trans (LinearEquiv.smulOfNeZero ℂ (B → ℂ) z hz)

theorem zE_apply (z : ℂ) (hz : z ≠ 0) {A C : Matrix B B ℝ} (h1 : A * C = 1) (h2 : C * A = 1) (w : B → ℂ) : zE z hz h1 h2 w = z • rm A w := rfl

variable (hM : IsIrreducible M)

include hM

theorem Gm_r {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) : Gm cs χ a c * (Gm cs χ a c)⁻¹ = 1 := by
  rw [Matrix.inv_eq_right_inv (Gm_op cs χ hM ha hc)]; exact Gm_op cs χ hM ha hc

theorem Gm_l {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) : (Gm cs χ a c)⁻¹ * Gm cs χ a c = 1 := by
  rw [Matrix.inv_eq_right_inv (Gm_op cs χ hM ha hc)]; exact Gm_op' cs χ hM ha hc

/-- on the cone of `d` the chart of `a` is the matrix `G(a, d)` -/
theorem q_on {a d : B → B →₀ ℝ} (hd : Lists χ d) {φ : TT χ} (hφ : φ.1 ∈ TTD χ d) : q χ a φ.1 = (Gm cs χ a d).mulVec (q χ d φ.1) := by
  rw [q_own cs χ hM hd hφ]; exact q_TTD cs χ hd hφ.2 χ a

/-- the shift of a point of the cone of `c`, read at `d` -/
theorem q_shift {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) {φ : TT χ} (hφ : φ.1 ∈ TTD χ c) : (Gm cs χ c d).mulVec (q χ d (TH cs χ hM φ).1) = -q χ c φ.1 := by
  have h1 : q χ c (TH cs χ hM φ).1 = -q χ c φ.1 := by
    funext i
    rw [q_own cs χ hM hc hφ]
    exact q_T cs χ hM hc hφ.2 i
  have h2 : ∀ i, 0 ≤ q χ c φ.1 i := fun i => by rw [q_own cs χ hM hc hφ]; exact φ.2.1 _
  rw [← h1]
  exact lem4 cs χ hM hc hd (y := 0) (v := q χ c φ.1) (fun i => le_rfl) h2 (by rw [h1, Matrix.mulVec_zero, zero_sub])

theorem q_shift' {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) {φ : TT χ} (hφ : φ.1 ∈ TTD χ c) : q χ d (TH cs χ hM φ).1 = -(Gm cs χ c d)⁻¹.mulVec (q χ c φ.1) := by
  have h1 := congrArg (Gm cs χ c d)⁻¹.mulVec (q_shift hM hc hd hφ)
  rwa [Matrix.mulVec_mulVec, Gm_l hM hc hd, Matrix.one_mulVec, Matrix.mulVec_neg] at h1

theorem pos_near {u : B → ℝ} (hu : ∀ i, 0 < u i) : ∀ᶠ u' in 𝓝 u, ∀ i, 0 ≤ u' i := eventually_all.2 fun i =>
  (((continuous_apply i).tendsto u).eventually (lt_mem_nhds (hu i))).mono fun u' h => h.le

/-- the matrix of a flip, seen from the cone of `a` on its negative side -/
theorem mat_left {c c' a : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) {u : B → ℝ} (hu : ∀ i, 0 < u i) (h : (Gm cs χ c a).mulVec u k < 0) :
    Gm cs χ c' a = Gm cs χ c c' * Gm cs χ c a := by
  have hc : Continuous fun u' : B → ℝ => (Gm cs χ c a).mulVec u' k := (continuous_apply k).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  refine mat_ext (r := u) ?_
  filter_upwards [pos_near hM hu, (hc.tendsto u).eventually (gt_mem_nhds h)] with u' h1 h2
  obtain ⟨φ, h3, h4⟩ := pt_cone cs χ hM ha h1
  have h5 := q_on hM ha h3 (a := c)
  have h6 := q_on hM ha h3 (a := c')
  rw [h4] at h5 h6
  rw [← h6, flip_neg cs χ hM hf φ.2 (by rw [h5]; exact h2.le), h5, Matrix.mulVec_mulVec]

/-- the matrix of a flip, seen from the shifted cone of `a` on its negative side -/
theorem mat_right {c c' a : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) {u : B → ℝ} (hu : ∀ i, 0 < u i) (h : 0 < (Gm cs χ a c)⁻¹.mulVec u k) :
    (Gm cs χ a c')⁻¹ = Gm cs χ c c' * (Gm cs χ a c)⁻¹ := by
  have hc : Continuous fun u' : B → ℝ => (Gm cs χ a c)⁻¹.mulVec u' k := (continuous_apply k).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  refine mat_ext (r := u) ?_
  filter_upwards [pos_near hM hu, (hc.tendsto u).eventually (lt_mem_nhds h)] with u' h1 h2
  obtain ⟨φ, h3, h4⟩ := pt_cone cs χ hM ha h1
  have h5 := q_shift' hM ha hf.1 h3
  have h6 := q_shift' hM ha hf.2.1 h3
  rw [h4] at h5 h6
  have h7 := flip_neg cs χ hM hf (TH cs χ hM φ).2 (by rw [h5]; simpa using h2.le)
  rw [h5, h6, Matrix.mulVec_neg, neg_inj] at h7
  rw [h7, Matrix.mulVec_mulVec]

/-- the inverse of the matrix of a flip -/
theorem flip_r {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) : Gm cs χ c c' * (Gm cs χ c c')⁻¹ = 1 := Gm_r hM hf.1 hf.2.1

theorem flip_l {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) : (Gm cs χ c c')⁻¹ * Gm cs χ c c' = 1 := Gm_l hM hf.1 hf.2.1

/-- the matrix of the flip carries the half wall of `c` onto the half wall of `c'` -/
theorem flip_wall {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) {w : B → ℂ} (h : HWall (-1) k w) : HWall 1 k (rm (Gm cs χ c c') w) := by
  have h1 : ∀ i, rm (Gm cs χ c c') w i = if i = k then -w k else w i + (Gm cs χ c c' i k : ℂ) * w k := Gm_vec cs χ hM hf w
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [h1, ite_eq_left rfl, Complex.neg_im, h.1, neg_zero]
  · rw [h1, ite_eq_left rfl, Complex.neg_re, one_mul]; have := h.2.1; linarith
  · rw [h1, ite_eq_right hi, Complex.add_im, Complex.im_ofReal_mul, h.1, mul_zero, add_zero]; exact h.2.2 i hi

end Mat

section Wal

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {Γ Γ' Γ₀ Δ : (B → ℂ) → Orb cs} {U V S : Set (B → ℂ)}

/-- two flat maps near `v` that agree on an open set with `v` in its closure agree near `v` -/
theorem eq_side (hM : IsIrreducible M) (h : FlatOn cs χ Γ U) (h' : FlatOn cs χ Δ V) {v : B → ℂ} (hU : U ∈ 𝓝 v) (hV : V ∈ 𝓝 v) (hS : IsOpen S) (hv : (𝓝[S] v).NeBot)
    (he : ∀ᶠ w in 𝓝 v, w ∈ S → Γ w = Δ w) : Γ =ᶠ[𝓝 v] Δ := by
  have hUV : ∀ᶠ w in 𝓝 v, w ∈ U ∩ V := Filter.inter_mem hU hV
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hUV.and he)
  obtain ⟨w, hwS, hwb⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := S) (a := v)) (nhdsWithin_le_nhds (Metric.ball_mem_nhds v hr))).exists
  have h1 : Γ =ᶠ[𝓝 w] Δ := by
    filter_upwards [hS.mem_nhds hwS, Metric.isOpen_ball.mem_nhds hwb] with z hz1 hz2 using (hb z hz2).2 hz1
  have h2 := (h.mono fun w hw => ((hb w hw).1).1).uniq hM Metric.isOpen_ball (convex_ball v r).isPreconnected (h'.mono fun w hw => ((hb w hw).1).2) hwb h1
  filter_upwards [Metric.ball_mem_nhds v hr] with z hz using h2 hz

/-- the maps `Γ` of `c` and `Γ'` of the flip `c'` have equal limits along the whole half wall `w_k < 0` -/
def Glue (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (k : B) (Γ Γ' : (B → ℂ) → Orb cs) : Prop :=
  ∀ w, HWall (-1) k w → ∃ o, Tendsto Γ (𝓝[HP B] w) (𝓝 o) ∧ Tendsto Γ' (𝓝[HP B] rm (Gm cs χ c c') w) (𝓝 o)

variable (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (h : FlatOn cs χ Γ (HP B)) (h' : FlatOn cs χ Γ' (HP B))

include hM hf h h'

/-- the turn that moves `w` and `N w` into the tubes -/
theorem wall_turn {w : B → ℂ} (hw : HWall (-1) k w) : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < Real.pi ∧ Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B ∧ Complex.exp ((θ : ℂ) * Complex.I) • rm (Gm cs χ c c') w ∈ HP B := by
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos), hw.turn, (flip_wall hM hf hw).turn] with θ h1 h2 h3
  rw [neg_one_mul] at h2; rw [one_mul] at h3
  exact ⟨h1, h2, h3⟩

theorem wall_lims {w : B → ℂ} {θ : ℝ} (h0 : 0 < θ) (hθ : θ < Real.pi) (h1 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B) (h2 : Complex.exp ((θ : ℂ) * Complex.I) • rm (Gm cs χ c c') w ∈ HP B) :
    Tendsto Γ (𝓝[HP B] w) (𝓝 (rt cs χ (-θ) Γ w)) ∧ Tendsto Γ' (𝓝[HP B] rm (Gm cs χ c c') w) (𝓝 (rt cs χ θ Γ' (rm (Gm cs χ c c') w))) :=
  ⟨rt_lim hM h (by rw [abs_neg, abs_of_pos h0]; exact hθ) h1, rt_lim hM h' (by rwa [abs_of_pos h0]) h2⟩

/-- the turned map of `c'`, read at `c` -/
theorem wall_flat (θ : ℝ) : FlatOn cs χ (fun w => rt cs χ θ Γ' (rm (Gm cs χ c c') w)) {w | Complex.exp ((θ : ℂ) * Complex.I) • rm (Gm cs χ c c') w ∈ HP B} :=
  lin_flat (rt_flat h' θ) (mEq (flip_r hM hf) (flip_l hM hf))

theorem wall_open (θ : ℝ) : IsOpen {w : B → ℂ | Complex.exp ((θ : ℂ) * Complex.I) • rm (Gm cs χ c c') w ∈ HP B} :=
  pre_open (pre_open HP_open (sE B θ)) (mEq (flip_r hM hf) (flip_l hM hf))

/-- **from a germ at one point to the whole half wall** -/
theorem wall_core {v : B → ℂ} (hv : HWall (-1) k v) (hg : ∀ᶠ θ : ℝ in 𝓝[>] 0, rt cs χ (-θ) Γ =ᶠ[𝓝 v] fun w => rt cs χ θ Γ' (rm (Gm cs χ c c') w)) : Glue χ c c' k Γ Γ' := fun w hw => by
  have h0 : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨θ, ⟨⟨h1, ⟨h2, h3, h4⟩⟩, ⟨-, h5, h6⟩⟩, h7⟩ := (((h0.and (wall_turn hM hf h h' hv)).and (wall_turn hM hf h h' hw)).and hg).exists
  have h1' : 0 < θ := h1
  let K : Set (B → ℂ) := {w | Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B} ∩ {w | Complex.exp ((θ : ℂ) * Complex.I) • rm (Gm cs χ c c') w ∈ HP B}
  have o1 : IsOpen {w : B → ℂ | Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B (-θ))
  have o2 := wall_open hM hf h h' θ
  have c1 : Convex ℝ {w : B → ℂ | Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B} := pre_convex HP_convex (sE B (-θ))
  have c2 : Convex ℝ {w : B → ℂ | Complex.exp ((θ : ℂ) * Complex.I) • rm (Gm cs χ c c') w ∈ HP B} := pre_convex (pre_convex HP_convex (sE B θ)) (mEq (flip_r hM hf) (flip_l hM hf))
  have h8 := ((rt_flat h (-θ)).mono (N' := K) fun w hw => hw.1).uniq hM (o1.inter o2) (c1.inter c2).isPreconnected ((wall_flat hM hf h h' θ).mono fun w hw => hw.2) ⟨h3, h4⟩ h7 ⟨h5, h6⟩
  obtain ⟨h9, h10⟩ := wall_lims hM hf h h' h1' h2 h5 h6
  exact ⟨_, h9, by rw [h8]; exact h10⟩

/-- **from equal limits near one point to a germ** -/
theorem germ_of {v : B → ℂ} (hv : HWall (-1) k v) (hl : ∀ᶠ w in 𝓝 v, (w k).im = 0 → ∃ o, Tendsto Γ (𝓝[HP B] w) (𝓝 o) ∧ Tendsto Γ' (𝓝[HP B] rm (Gm cs χ c c') w) (𝓝 o)) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, rt cs χ (-θ) Γ =ᶠ[𝓝 v] fun w => rt cs χ θ Γ' (rm (Gm cs χ c c') w) := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  filter_upwards [self_mem_nhdsWithin, wall_turn hM hf h h' hv] with θ (h1 : 0 < θ) ⟨h2, h3, h4⟩
  have o1 : IsOpen {w : B → ℂ | Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B (-θ))
  have o2 := wall_open hM hf h h' θ
  refine real_id (o1.inter o2) ((rt_flat h (-θ)).mono fun w hw => hw.1) ((wall_flat hM hf h h' θ).mono fun w hw => hw.2) ⟨h3, h4⟩ hv.1 ?_
  have hre : ∀ᶠ w : B → ℂ in 𝓝 v, 0 < -1 * (w k).re := by
    have hc : Continuous fun w : B → ℂ => -1 * (w k).re := continuous_const.mul (Complex.continuous_re.comp (continuous_apply k))
    exact (hc.tendsto v).eventually (lt_mem_nhds hv.2.1)
  have him : ∀ᶠ w : B → ℂ in 𝓝 v, ∀ i, i ≠ k → 0 < (w i).im := eventually_all.2 fun i => by
    by_cases hi : i = k
    · exact Eventually.of_forall fun w h => absurd hi h
    · have hc : Continuous fun w : B → ℂ => (w i).im := Complex.continuous_im.comp (continuous_apply i)
      exact ((hc.tendsto v).eventually (lt_mem_nhds (hv.2.2 i hi))).mono fun w hw _ => hw
  filter_upwards [hl, (o1.inter o2).mem_nhds ⟨h3, h4⟩, hre, him] with w h5 h6 h7 h8 h9
  obtain ⟨o, a1, a2⟩ := h5 h9
  obtain ⟨b1, b2⟩ := wall_lims hM hf h h' h1 h2 h6.1 h6.2
  have hw : HWall (-1) k w := ⟨h9, h7, h8⟩
  have := hw.cl
  have := (flip_wall hM hf hw).cl
  exact (tendsto_nhds_unique b1 a1).trans (tendsto_nhds_unique b2 a2).symm

theorem Glue.germ (hg : Glue χ c c' k Γ Γ') {v : B → ℂ} (hv : HWall (-1) k v) : ∀ᶠ θ : ℝ in 𝓝[>] 0, rt cs χ (-θ) Γ =ᶠ[𝓝 v] fun w => rt cs χ θ Γ' (rm (Gm cs χ c c') w) := by
  refine germ_of hM hf h h' hv ?_
  have hre : ∀ᶠ w : B → ℂ in 𝓝 v, 0 < -1 * (w k).re := by
    have hc : Continuous fun w : B → ℂ => -1 * (w k).re := continuous_const.mul (Complex.continuous_re.comp (continuous_apply k))
    exact (hc.tendsto v).eventually (lt_mem_nhds hv.2.1)
  have him : ∀ᶠ w : B → ℂ in 𝓝 v, ∀ i, i ≠ k → 0 < (w i).im := eventually_all.2 fun i => by
    by_cases hi : i = k
    · exact Eventually.of_forall fun w h => absurd hi h
    · have hc : Continuous fun w : B → ℂ => (w i).im := Complex.continuous_im.comp (continuous_apply i)
      exact ((hc.tendsto v).eventually (lt_mem_nhds (hv.2.2 i hi))).mono fun w hw _ => hw
  filter_upwards [hre, him] with w h1 h2 h3 using hg w ⟨h3, h1, h2⟩

/-- **a common flat map near one point of the half wall** gives equal limits along the half wall -/
theorem glue_of (h₀ : FlatOn cs χ Γ₀ (HP B)) (θ : ℝ) (L L' : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (hL : ∀ v, L' (rm (Gm cs χ c c') v) = L v) (e : ∀ w ∈ HP B, L w ∈ HP B → Γ w = tn cs χ θ (Γ₀ (L w)))
    (e' : ∀ w ∈ HP B, L' w ∈ HP B → Γ' w = tn cs χ θ (Γ₀ (L' w))) {v : B → ℂ} (hv : HWall (-1) k v) (hLv : L v ∈ HP B) : Glue χ c c' k Γ Γ' := by
  refine wall_core hM hf h h' hv ?_
  have hΔ := h₀.lin θ L
  have oL : IsOpen (L ⁻¹' HP B) := pre_open HP_open L
  have hNe := (flip_wall hM hf hv).cl
  filter_upwards [self_mem_nhdsWithin, wall_turn hM hf h h' hv] with ε (h1 : 0 < ε) ⟨h2, h3, h4⟩
  have o1 : IsOpen {w : B → ℂ | Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B (-ε))
  have o2 := wall_open hM hf h h' ε
  have := hv.cl
  have r1 : rt cs χ (-ε) Γ =ᶠ[𝓝 v] fun w => tn cs χ θ (Γ₀ (L w)) := by
    refine eq_side hM (rt_flat h (-ε)) hΔ (o1.mem_nhds h3) (oL.mem_nhds hLv) (S := HP B) HP_open hv.cl ?_
    filter_upwards [o1.mem_nhds h3, oL.mem_nhds hLv] with w a1 a2 a3
    rw [rt_eq hM h (by rw [abs_neg, abs_of_pos h1]; exact h2) a3 a1]; exact e w a3 a2
  let NE := mEq (flip_r hM hf) (flip_l hM hf)
  have hNEa : ∀ w, NE w = rm (Gm cs χ c c') w := fun w => rfl
  have r2 : (fun w => rt cs χ ε Γ' (rm (Gm cs χ c c') w)) =ᶠ[𝓝 v] fun w => tn cs χ θ (Γ₀ (L w)) := by
    refine eq_side hM (wall_flat hM hf h h' ε) hΔ (o2.mem_nhds h4) (oL.mem_nhds hLv) (S := NE ⁻¹' HP B) (pre_open HP_open NE) ?_ ?_
    ·
      have t1 : Tendsto NE.symm (𝓝[HP B] (NE v)) (𝓝[NE ⁻¹' HP B] v) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (lin_cont NE.symm).tendsto (NE v)
          rw [LinearEquiv.symm_apply_apply] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz
          show NE (NE.symm z) ∈ HP B
          rw [LinearEquiv.apply_symm_apply]; exact hz
      have : (𝓝[HP B] (NE v)).NeBot := hNe
      exact t1.neBot
    · filter_upwards [o2.mem_nhds h4, oL.mem_nhds hLv] with w a1 a2 a3
      have a3' : rm (Gm cs χ c c') w ∈ HP B := a3
      rw [rt_eq hM h' (by rw [abs_of_pos h1]; exact h2) a3' a1, e' _ a3' (by rw [hL]; exact a2), hL]
  exact r1.trans r2.symm

end Wal

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open ONECLUSTER (flip_neg)

open CLMAXI (rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists)

section Q

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- `Γ` (for the list `c`) is `Γ'` (for the list `d`) after a quarter turn: `Γ(w) = tn(-π/2) Γ'(i G(c,d)⁻¹ w)`. -/
def Rel (χ : Bicolouring cs) (c d : B → B →₀ ℝ) (Γ Γ' : (B → ℂ) → Orb cs) : Prop :=
  ∀ w ∈ HP B, Complex.I • rm (Gm cs χ c d)⁻¹ w ∈ HP B → Γ w = tn cs χ (-(Real.pi / 2)) (Γ' (Complex.I • rm (Gm cs χ c d)⁻¹ w))

theorem cx_re (u v : B → ℝ) (i : B) : (cx u v i).re = u i := by simp [cx]

theorem cx_im (u v : B → ℝ) (i : B) : (cx u v i).im = v i := by simp [cx]

theorem I_cx (u v : B → ℝ) : Complex.I • cx u v = cx (-v) u := by
  funext i; apply Complex.ext <;> simp [cx]

theorem nI_cx (u v : B → ℝ) : -Complex.I • cx u v = cx v (-u) := by
  funext i; apply Complex.ext <;> simp [cx]

theorem ex_pos {A C : Matrix B B ℝ} (h : A * C = 1) (k : B) : ∃ u : B → ℝ, (∀ i, 0 < u i) ∧ A.mulVec u k ≠ 0 := by
  by_contra hn
  push Not at hn
  have h1 := hn (fun _ => 1) fun _ => one_pos
  have h2 : ∀ j, A k j = 0 := fun j => by
    have h3 := hn ((fun _ => 1) + Pi.single j 1) fun i => by
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]
    rw [Matrix.mulVec_add, Pi.add_apply, h1, zero_add, Matrix.mulVec_single_one] at h3
    exact h3
  have h4 := congrFun (congrFun h k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero fun j _ => by rw [h2, zero_mul]] at h4
  exact zero_ne_one h4

/-- the closure of the tube under a linear map -/
theorem ne_pre (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) {v : B → ℂ} (h : (𝓝[HP B] (L v)).NeBot) : (𝓝[L ⁻¹' HP B] v).NeBot := by
  have t1 : Tendsto L.symm (𝓝[HP B] (L v)) (𝓝[L ⁻¹' HP B] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (lin_cont L.symm).tendsto (L v)
      rw [LinearEquiv.symm_apply_apply] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show L (L.symm z) ∈ HP B
      rw [LinearEquiv.apply_symm_apply]; exact hz
  exact t1.neBot

variable (hM : IsIrreducible M) {Γ Γ' Γ₀ ΓC ΓX ΓY : (B → ℂ) → Orb cs}

include hM

/-- the quarter turn as a linear equivalence -/
noncomputable def qE {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := zE Complex.I Complex.I_ne_zero (Gm_l (cs := cs) hM hc hd) (Gm_r (cs := cs) hM hc hd)

theorem qE_apply {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (w : B → ℂ) : qE hM hc hd w = Complex.I • rm (Gm cs χ c d)⁻¹ w := rfl

theorem rm_l {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (w : B → ℂ) : rm (Gm cs χ c d)⁻¹ (rm (Gm cs χ c d) w) = w := by rw [← rm_mul, Gm_l hM hc hd, rm_one]

theorem rm_r {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (w : B → ℂ) : rm (Gm cs χ c d) (rm (Gm cs χ c d)⁻¹ w) = w := by rw [← rm_mul, Gm_r hM hc hd, rm_one]

/-- the other form of the quarter turn -/
theorem rel_iff {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) :
    Rel χ c d Γ Γ' ↔ ∀ w ∈ HP B, -Complex.I • rm (Gm cs χ c d) w ∈ HP B → Γ' w = tn cs χ (Real.pi / 2) (Γ (-Complex.I • rm (Gm cs χ c d) w)) := by
  have e1 : ∀ w, Complex.I • rm (Gm cs χ c d)⁻¹ (-Complex.I • rm (Gm cs χ c d) w) = w := fun w => by
    rw [rm_smul, rm_l hM hc hd, smul_smul]; simp
  have e2 : ∀ w, -Complex.I • rm (Gm cs χ c d) (Complex.I • rm (Gm cs χ c d)⁻¹ w) = w := fun w => by
    rw [rm_smul, rm_r hM hc hd, smul_smul]; simp
  constructor
  · intro h w h1 h2
    rw [h _ h2 (by rw [e1]; exact h1), e1, tn_neg']
  · intro h w h1 h2
    rw [h _ h2 (by rw [e2]; exact h1), e2, tn_neg]

variable (h : FlatOn cs χ Γ (HP B)) (h' : FlatOn cs χ Γ' (HP B)) (h₀ : FlatOn cs χ Γ₀ (HP B))

include h h' h₀ in
/-- **a wall whose negative side contains a part of the cone of `a`** -/
theorem glue_left {c c' a : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) (r : Rel χ c a Γ Γ₀) (r' : Rel χ c' a Γ' Γ₀) {u : B → ℝ} (hu : ∀ i, 0 < u i)
    (hn : (Gm cs χ c a).mulVec u k < 0) : Glue χ c c' k Γ Γ' := by
  have hm := mat_left hM hf ha hu hn
  have hv : HWall (-1) k (cx ((Gm cs χ c a).mulVec u) fun i => if i = k then 0 else 1) := by
    refine ⟨by rw [cx_im]; simp, by rw [cx_re]; linarith, fun i hi => by rw [cx_im]; simp [hi]⟩
  refine glue_of hM hf h h' h₀ (-(Real.pi / 2)) (qE hM hf.1 ha) (qE hM hf.2.1 ha) (fun v => ?_) (fun w h1 h2 => r w h1 h2) (fun w h1 h2 => r' w h1 h2) hv ?_
  · rw [qE_apply, qE_apply]
    congr 1
    calc rm (Gm cs χ c' a)⁻¹ (rm (Gm cs χ c c') v) = rm (Gm cs χ c' a)⁻¹ (rm (Gm cs χ c' a) (rm (Gm cs χ c a)⁻¹ v)) := by
          rw [hm, rm_mul (Gm cs χ c c'), rm_r hM hf.1 ha]
      _ = _ := rm_l hM hf.2.1 ha _
  · intro i
    show 0 < (qE hM hf.1 ha _ i).im
    rw [qE_apply, rm_cx, I_cx, cx_im, Matrix.mulVec_mulVec, Gm_l hM hf.1 ha, Matrix.one_mulVec]; exact hu i

include h h' h₀ in
/-- **a wall whose negative side contains a part of the shifted cone of `a`** -/
theorem glue_right {c c' a : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) (r : Rel χ a c Γ₀ Γ) (r' : Rel χ a c' Γ₀ Γ') {u : B → ℝ} (hu : ∀ i, 0 < u i)
    (hn : 0 < (Gm cs χ a c)⁻¹.mulVec u k) : Glue χ c c' k Γ Γ' := by
  have hm := mat_right hM hf ha hu hn
  have hv : HWall (-1) k (cx (-(Gm cs χ a c)⁻¹.mulVec u) fun i => if i = k then 0 else 1) := by
    refine ⟨by rw [cx_im]; simp, by rw [cx_re, Pi.neg_apply]; linarith, fun i hi => by rw [cx_im]; simp [hi]⟩
  have hI : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  refine glue_of hM hf h h' h₀ (Real.pi / 2) (zE (-Complex.I) hI (Gm_r (cs := cs) hM ha hf.1) (Gm_l hM ha hf.1)) (zE (-Complex.I) hI (Gm_r (cs := cs) hM ha hf.2.1) (Gm_l hM ha hf.2.1)) (fun v => ?_)
    (fun w h1 h2 => (rel_iff hM ha hf.1).1 r w h1 h2) (fun w h1 h2 => (rel_iff hM ha hf.2.1).1 r' w h1 h2) hv ?_
  · rw [zE_apply, zE_apply]
    congr 1
    calc rm (Gm cs χ a c') (rm (Gm cs χ c c') v) = rm (Gm cs χ a c') (rm (Gm cs χ a c')⁻¹ (rm (Gm cs χ a c) v)) := by
          rw [hm, rm_mul (Gm cs χ c c'), rm_l hM ha hf.1]
      _ = _ := rm_r hM ha hf.2.1 _
  · intro i
    show 0 < (zE (-Complex.I) hI (Gm_r (cs := cs) hM ha hf.1) (Gm_l hM ha hf.1) _ i).im
    rw [zE_apply, rm_cx, nI_cx, cx_im, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Gm_r hM ha hf.1, Matrix.one_mulVec]; exact hu i

variable (hC : FlatOn cs χ ΓC (HP B)) (hX : FlatOn cs χ ΓX (HP B)) (hY : FlatOn cs χ ΓY (HP B))

include hC hX hY

/-- the continuation of `Γ_C` along a path that leaves the region of `X` (coordinates `L`) and enters the region of `Y` (coordinates `L'`); the change is at one point `w₀` of the open tube of `C` -/
theorem cross0 (θ₀ : ℝ) (L L' : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) (r : ∀ w ∈ HP B, L w ∈ HP B → ΓC w = tn cs χ θ₀ (ΓX (L w))) {w₀ : B → ℂ} (h0 : w₀ ∈ HP B)
    (n1 : (𝓝[HP B] (L w₀)).NeBot) (n2 : (𝓝[HP B] (L' w₀)).NeBot) {θ θ' : ℝ} (hθ : |θ| < Real.pi) (hθ' : |θ'| < Real.pi)
    (t1 : Complex.exp ((θ : ℂ) * Complex.I) • L w₀ ∈ HP B) (t2 : Complex.exp ((θ' : ℂ) * Complex.I) • L' w₀ ∈ HP B)
    (hE : (fun w => rt cs χ θ ΓX (L w)) =ᶠ[𝓝 w₀] fun w => rt cs χ θ' ΓY (L' w)) : ∀ w ∈ HP B, L' w ∈ HP B → ΓC w = tn cs χ θ₀ (ΓY (L' w)) := by
  have o1 : IsOpen {w | Complex.exp ((θ : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B θ)
  have o2 : IsOpen {w | Complex.exp ((θ' : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B θ')
  have m1 := (pre_open o1 L).mem_nhds t1
  have m2 := (pre_open o2 L').mem_nhds t2
  have m0 := HP_open.mem_nhds h0
  have e1 : ΓC =ᶠ[𝓝 w₀] fun w => tn cs χ θ₀ (rt cs χ θ ΓX (L w)) := by
    refine eq_side hM hC ((rt_flat hX θ).lin θ₀ L) m0 m1 (pre_open HP_open L) (ne_pre L n1) ?_
    filter_upwards [m0, m1] with w a0 a1 a2
    rw [rt_eq hM hX hθ a2 a1]; exact r w a0 a2
  have e2 : ∀ᶠ w in 𝓝 w₀, L' w ∈ HP B → ΓC w = tn cs χ θ₀ (ΓY (L' w)) := by
    filter_upwards [e1, hE, m2] with w a1 a2 a3 a4
    rw [a1, ← rt_eq hM hY hθ' a4 a3, ← a2]
  have := ne_pre L' n2
  obtain ⟨w₁, ⟨a1, a2⟩, a3⟩ := (((eventually_eventually_nhds.2 e2).and m0).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := L' ⁻¹' HP B) (a := w₀))).exists
  have o3 := pre_open HP_open L'
  have e3 := (hC.mono (N' := HP B ∩ L' ⁻¹' HP B) Set.inter_subset_left).uniq hM (HP_open.inter o3) (HP_convex.inter (pre_convex HP_convex L')).isPreconnected
    ((hY.lin θ₀ L').mono Set.inter_subset_right) ⟨a2, a3⟩ (by filter_upwards [a1, o3.mem_nhds a3] with w b1 b2 using b1 b2)
  exact fun w b1 b2 => e3 ⟨b1, b2⟩

/-- the sign of the `k`-th coordinate of a shifted point changes at the flip -/
theorem flip_sign {a c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (ha : Lists χ a) {u : B → ℝ} (hu : ∀ i, 0 < u i) : (Gm cs χ a c')⁻¹.mulVec u k = -(Gm cs χ a c)⁻¹.mulVec u k := by
  obtain ⟨φ, h3, h4⟩ := pt_cone cs χ hM ha fun i => (hu i).le
  have h5 := q_shift' hM ha hf.1 h3
  have h6 := q_shift' hM ha hf.2.1 h3
  have h7 : q χ c' (TH cs χ hM φ).1 k = -q χ c (TH cs χ hM φ).1 k := (mutq cs χ hM hf (TH cs χ hM φ).2).1
  rw [h5, h6, h4, Pi.neg_apply, Pi.neg_apply] at h7
  linarith

/-- **the quarter turns to `X` give the quarter turns to the flip `Y`**, if the maps of `X` and `Y` fit along both half walls -/
theorem cross {C X Y : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ X Y k) (lC : Lists χ C) (r : Rel χ C X ΓC ΓX) (g1 : Glue χ X Y k ΓX ΓY) (g2 : Glue χ Y X k ΓY ΓX) : Rel χ C Y ΓC ΓY := by
  have lX := hf.1
  have lY := hf.2.1
  obtain ⟨u, hu, hk⟩ := ex_pos (Gm_l (cs := cs) hM lC lX) k
  let ξ : B → ℝ := fun i => if i = k then 0 else 1
  have hw : ∀ G : Matrix B B ℝ, cx (G.mulVec ξ) u ∈ HP B := fun G i => by show 0 < (cx _ _ i).im; rw [cx_im]; exact hu i
  have hq : ∀ {D : B → B →₀ ℝ} (lD : Lists χ D), qE (cs := cs) hM lC lD (cx ((Gm cs χ C D).mulVec ξ) u) = cx (-(Gm cs χ C D)⁻¹.mulVec u) ξ := fun lD => by
    rw [qE_apply, rm_cx, I_cx, Matrix.mulVec_mulVec, Gm_l hM lC lD, Matrix.one_mulVec]
  have hv : ∀ {D : B → B →₀ ℝ}, 0 < (Gm cs χ C D)⁻¹.mulVec u k → HWall (-1) k (cx (-(Gm cs χ C D)⁻¹.mulVec u) ξ) := fun h => by
    refine ⟨by rw [cx_im]; simp [ξ], by rw [cx_re, Pi.neg_apply]; linarith, fun i hi => by rw [cx_im]; simp [ξ, hi]⟩
  have hz : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  rcases lt_or_gt_of_ne hk with h1 | h1
  ·
    have hf' := flip_symm cs χ hf
    have h2 : 0 < (Gm cs χ C Y)⁻¹.mulVec u k := by rw [flip_sign hM hC hX hY hf lC hu]; linarith
    have hm := mat_right hM hf' lC hu h2
    have hL : ∀ w, qE (cs := cs) hM lC lX w = rm (Gm cs χ Y X) (qE (cs := cs) hM lC lY w) := fun w => by rw [qE_apply, qE_apply, hm, rm_mul, rm_smul]
    have hvY := hv h2
    rw [← hq lY] at hvY
    obtain ⟨θ, ⟨h0, h3, h4, h5⟩, h6⟩ := ((hz.and (wall_turn hM hf' hY hX hvY)).and (g2.germ hM hf' hY hX hvY)).exists
    have h0' : 0 < θ := h0
    refine cross0 hM hC hX hY (-(Real.pi / 2)) (qE (cs := cs) hM lC lX) (qE (cs := cs) hM lC lY) r (hw (Gm cs χ C Y)) (by rw [hL]; exact (flip_wall hM hf' hvY).cl) hvY.cl (θ := θ) (θ' := -θ) (by rwa [abs_of_pos h0']) (by rwa [abs_neg, abs_of_pos h0']) (by rw [hL]; exact h5) h4 ?_
    have h7 := ((lin_cont (qE (cs := cs) hM lC lY)).tendsto _).eventually h6
    filter_upwards [h7] with w h8
    rw [hL, h8]
  · have hm := mat_right hM hf lC hu h1
    have hL : ∀ w, qE (cs := cs) hM lC lY w = rm (Gm cs χ X Y) (qE (cs := cs) hM lC lX w) := fun w => by rw [qE_apply, qE_apply, hm, rm_mul, rm_smul]
    have hvX := hv h1
    rw [← hq lX] at hvX
    obtain ⟨θ, ⟨h0, h3, h4, h5⟩, h6⟩ := ((hz.and (wall_turn hM hf hX hY hvX)).and (g1.germ hM hf hX hY hvX)).exists
    have h0' : 0 < θ := h0
    refine cross0 hM hC hX hY (-(Real.pi / 2)) (qE (cs := cs) hM lC lX) (qE (cs := cs) hM lC lY) r (hw (Gm cs χ C X)) hvX.cl (by rw [hL]; exact (flip_wall hM hf hvX).cl) (θ := -θ) (θ' := θ) (by rwa [abs_neg, abs_of_pos h0']) (by rwa [abs_of_pos h0']) h4 (by rw [hL]; exact h5) ?_
    have h7 := ((lin_cont (qE (cs := cs) hM lC lX)).tendsto _).eventually h6
    filter_upwards [h7] with w h8
    rw [hL, ← h8]

end Q

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (rv rv_emb ev_iff frame_inv frame_an mat_ext IsRealForm)

open FANCHAR (Lists)

section Path

variable {I C : Type} [Fintype I] [DecidableEq I] [Finite C]

theorem seg_step' (F : C → (I → ℝ) ≃ₜ (I → ℝ))
    {V v : I → ℝ} (P : C → Prop) (hflip : ∀ c k, P c → F c (-v) k < 0 → ∃ c', P c' ∧ ∃ m : I → ℝ, ∀ w, F c w k ≤ 0 → ∀ e, F c' w e = if e = k then -F c w k else F c w e + m e * F c w k)
    (h1 : ∀ c i, F c (-v) i ≠ 0) (h2 : ∀ c i j, i ≠ j → F c (-v) i * F c V j ≠ F c (-v) j * F c V i)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {c : C} (hc : Good F V v c) (hp : P c) (hs : ∀ i, 0 ≤ seg F V v c x i) :
    ∃ c', (Good F V v c' ∧ P c') ∧ ∀ᶠ s in 𝓝[>] x, ∀ i, 0 ≤ seg F V v c' s i := by
  have hlin : ∀ c s i, seg F V v c s i = seg F V v c x i + (s - x) * (F c V i + F c (-v) i) := fun c s i => by unfold seg; ring
  have hpos : ∀ {f : ℝ → ℝ}, Continuous f → 0 < f x → ∀ᶠ s in 𝓝[>] x, 0 ≤ f s := fun {f} hf h =>
    ((hf.tendsto x).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds |>.mono fun s hs => hs.le
  by_cases hz : ∃ k, seg F V v c x k = 0 ∧ F c V k + F c (-v) k < 0
  · obtain ⟨k, hk0, hk1⟩ := hz
    have hx : 0 < x := by
      rcases hx0.eq_or_lt with h | h
      · subst h
        exfalso; apply h1 c k
        unfold seg at hk0; linarith
      · exact h
    have hx' : 0 < 1 - x := by linarith
    have hk2 : x * F c V k = (1 - x) * F c (-v) k := by unfold seg at hk0; linarith
    have hVk : F c V k < 0 := by
      by_contra h; push Not at h
      have h3 : 0 ≤ (1 - x) * F c (-v) k := hk2 ▸ mul_nonneg hx.le h
      have h4 : 0 ≤ F c (-v) k := nonneg_of_mul_nonneg_right h3 hx'
      linarith
    have hNk : F c (-v) k < 0 := by
      by_contra h; push Not at h
      have h3 : 0 ≤ x * F c V k := hk2 ▸ mul_nonneg hx'.le h
      have h4 : 0 ≤ F c V k := nonneg_of_mul_nonneg_right h3 hx
      linarith
    obtain ⟨c', hp', m, hm⟩ := hflip c k hp hNk
    have hV := hm V hVk.le
    have hN := hm (-v) hNk.le
    have hseg : ∀ s e, seg F V v c' s e = if e = k then -seg F V v c s k else seg F V v c s e + m e * seg F V v c s k := fun s e => by
      unfold seg; rw [hV e, hN e]; split_ifs <;> ring
    refine ⟨c', ⟨fun t s ht hs => ?_, hp'⟩, ?_⟩
    · have h3 := hc t s ht hs
      have h4 : F c (t • V - s • v) k ≤ 0 := by
        rw [h3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg ht (neg_nonneg.2 hVk.le), mul_nonneg hs (neg_nonneg.2 hNk.le)]
      funext e
      rw [hm _ h4 e, h3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hV e, hN e]
      split_ifs <;> ring
    · rw [Filter.eventually_all]
      intro e
      by_cases he : e = k
      · filter_upwards [self_mem_nhdsWithin] with s hs'
        rw [hseg, ite_eq_left he, hlin, hk0]
        have : 0 < s - x := sub_pos.2 hs'
        nlinarith
      · refine hpos (seg_cont F V v c' e) ?_
        rw [hseg, ite_eq_right he, hk0, mul_zero, add_zero]
        refine lt_of_le_of_ne (hs e) fun h => h2 c k e (Ne.symm he) ?_
        have h5 : x * F c V e = (1 - x) * F c (-v) e := by unfold seg at h; linarith
        have h6 : (1 - x) * (F c (-v) k * F c V e) = (1 - x) * (F c (-v) e * F c V k) := by
          calc (1 - x) * (F c (-v) k * F c V e) = ((1 - x) * F c (-v) k) * F c V e := by ring
            _ = (x * F c V e) * F c V k := by rw [← hk2]; ring
            _ = _ := by rw [h5]; ring
        exact mul_left_cancel₀ hx'.ne' h6
  · push Not at hz
    refine ⟨c, ⟨hc, hp⟩, ?_⟩
    rw [Filter.eventually_all]
    intro e
    rcases (hs e).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      rw [hlin, ← h, zero_add]
      exact mul_nonneg (sub_pos.2 hs').le (hz e h.symm)
    · exact hpos (seg_cont F V v c e) h

theorem path' (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (a : C) (hFa : ∀ w, F a w = w)
    {V v : I → ℝ} (P : C → Prop) (hflip : ∀ c k, P c → F c (-v) k < 0 → ∃ c', P c' ∧ ∃ m : I → ℝ, ∀ w, F c w k ≤ 0 → ∀ e, F c' w e = if e = k then -F c w k else F c w e + m e * F c w k)
    (ha : P a) (hv : ∀ i, 0 ≤ v i) (h1 : ∀ c i, F c (-v) i ≠ 0) (h2 : ∀ c i j, i ≠ j → F c (-v) i * F c V j ≠ F c (-v) j * F c V i) :
    ∃ c, P c ∧ ∀ i, 0 ≤ F c V i := by
  let U : Set ℝ := {s | ∃ c, (Good F V v c ∧ P c) ∧ ∀ i, 0 ≤ seg F V v c s i}
  have hU : U = ⋃ c ∈ {c | Good F V v c ∧ P c}, {s | ∀ i, 0 ≤ seg F V v c s i} := by
    ext s; simp [U]
  have hcl : IsClosed U := by
    rw [hU]
    refine (Set.toFinite {c | Good F V v c ∧ P c}).isClosed_biUnion fun c _ => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (seg_cont F V v c i)
  have h0 : (0 : ℝ) ∈ U := ⟨a, ⟨fun t s _ _ => by rw [hFa, hFa, hFa, smul_neg, sub_eq_add_neg], ha⟩, fun i => by unfold seg; rw [hFa, hFa]; simpa using hv i⟩
  have h := IsClosed.Icc_subset_of_forall_exists_gt (a := (0 : ℝ)) (b := 1) (s := U) (hcl.inter isClosed_Icc) h0 fun x hx y hy => by
    obtain ⟨⟨c, ⟨hc, hp⟩, hs⟩, hx0, hx1⟩ := hx
    obtain ⟨c', hc', hev⟩ := seg_step' F P hflip h1 h2 hx0 hx1 hc hp hs
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioc_mem_nhdsGT hy)).exists
    exact ⟨s, ⟨c', hc', hs1⟩, hs2⟩
  obtain ⟨c, ⟨-, hp⟩, hs⟩ := h ⟨zero_le_one, le_rfl⟩
  exact ⟨c, hp, fun i => by have := hs i; unfold seg at this; linarith⟩

/-- a generic direction `v > 0`, and for it a generic end point -/
theorem gen_dir (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (G : C → (I → ℝ) ≃ₗ[ℝ] (I → ℝ)) :
    ∃ v : I → ℝ, (∀ i, 0 < v i) ∧ (∀ c i, F c (-v) i ≠ 0) ∧ ∀ d, ∃ y : I → ℝ, (∀ i, 0 < y i) ∧ ∀ c i j, i ≠ j → F c (-v) i * F c (G d y) j ≠ F c (-v) j * F c (G d y) i := by
  classical
  have D1 : Dense {v : I → ℝ | ∀ c i, F c (-v) i ≠ 0} := by
    have : {v : I → ℝ | ∀ c i, F c (-v) i ≠ 0} = ⋂ ci : C × I, ((Homeomorph.neg (I → ℝ)).trans (F ci.1)) ⁻¹' {u | (LinearMap.proj ci.2 : (I → ℝ) →ₗ[ℝ] ℝ) u ≠ 0} := by
      ext v; simp
    rw [this]
    have h3 : ∀ i : I, (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) ≠ 0 := fun i h => by
      have := LinearMap.congr_fun h (Pi.single i 1); simp at this
    exact dense_iInter_of_isOpen (fun ci => (ne_dense _ (h3 ci.2)).1.preimage (Homeomorph.continuous _)) fun ci => (ne_dense _ (h3 ci.2)).2.preimage (Homeomorph.isOpenMap _)
  have D2 : ∀ (d : C) (v : I → ℝ), (∀ c i, F c (-v) i ≠ 0) → Dense {y : I → ℝ | ∀ c i j, i ≠ j → F c (-v) i * F c (G d y) j ≠ F c (-v) j * F c (G d y) i} := by
    intro d v h1
    let Gh : (I → ℝ) ≃ₜ (I → ℝ) := (G d).toContinuousLinearEquiv.toHomeomorph
    have hGh : ∀ y, Gh y = G d y := fun y => rfl
    let l : C × I × I → ((I → ℝ) →ₗ[ℝ] ℝ) := fun p => F p.1 (-v) p.2.1 • LinearMap.proj p.2.2 - F p.1 (-v) p.2.2 • LinearMap.proj p.2.1
    have hl : ∀ p : {p : C × I × I // p.2.1 ≠ p.2.2}, l p.1 ≠ 0 := fun p h => by
      have := LinearMap.congr_fun h (Pi.single p.1.2.2 1)
      simp [l, p.2] at this
      exact h1 _ _ this
    have : {y : I → ℝ | ∀ c i j, i ≠ j → F c (-v) i * F c (G d y) j ≠ F c (-v) j * F c (G d y) i} =
        ⋂ p : {p : C × I × I // p.2.1 ≠ p.2.2}, (Gh.trans (F p.1.1)) ⁻¹' {u | l p.1 u ≠ 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Homeomorph.trans_apply, hGh]
      constructor
      · intro h p hp
        refine h p.1.1 p.1.2.1 p.1.2.2 p.2 (sub_eq_zero.1 ?_)
        simpa [l] using hp
      · intro h c i j hij he
        refine h ⟨(c, i, j), hij⟩ ?_
        simp only [l, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        exact sub_eq_zero.2 he
    rw [this]
    exact dense_iInter_of_isOpen (fun p => (ne_dense _ (hl p)).1.preimage (Homeomorph.continuous _)) fun p => (ne_dense _ (hl p)).2.preimage (Homeomorph.isOpenMap _)
  have hO : IsOpen (Set.univ.pi (fun _ : I => Set.Ioi (0 : ℝ))) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hN : (Set.univ.pi (fun _ : I => Set.Ioi (0 : ℝ))).Nonempty := ⟨fun _ => 1, fun _ _ => Set.mem_Ioi.2 one_pos⟩
  obtain ⟨v, hv1, hv2⟩ := D1.inter_open_nonempty _ hO hN
  refine ⟨v, fun i => hv1 i (Set.mem_univ i), hv2, fun d => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := (D2 d v hv2).inter_open_nonempty _ hO hN
  exact ⟨y, fun i => hy1 i (Set.mem_univ i), hy2⟩

end Path

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open COVERTUBE (IsTube0 OneFibre)

open CLMAXI (rv rv_emb ev_iff frame_inv frame_an mat_ext IsRealForm)

open FANCHAR (Lists)

section Fam

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- all quarter turns into the list `d` hold for the family `Γ` -/
def AllRel (χ : Bicolouring cs) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) (d : B → B →₀ ℝ) : Prop := ∀ c, Lists χ c → Rel χ c d (Γ c) (Γ d)

variable (hM : IsIrreducible M)

include hM

theorem lists_comp {c : B → B →₀ ℝ} (hc : Lists χ c) (e : Equiv.Perm B) : Lists χ (c ∘ e) := by
  refine ⟨hc.1.comp e.injective, ?_⟩
  have h : Finset.univ.image (c ∘ e) = Finset.univ.image c := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨i, h⟩ => ⟨e.symm i, by rw [e.apply_symm_apply]; exact h⟩⟩
  rw [h]; exact hc.2

theorem rm_perm_l {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (e : Equiv.Perm B) (w : B → ℂ) : rm (Gm cs χ (c ∘ e) d)⁻¹ (w ∘ e) = rm (Gm cs χ c d)⁻¹ w := by
  have h1 : ∀ x, rm (Gm cs χ (c ∘ e) d) x = rm (Gm cs χ c d) x ∘ e := fun x => funext fun i => by
    show ∑ j, ((col cs χ (c ∘ e) (d j) i : ℝ) : ℂ) * x j = ∑ j, ((col cs χ c (d j) (e i) : ℝ) : ℂ) * x j
    exact Finset.sum_congr rfl fun j _ => by rw [col_perm cs χ hM hc]
  have h2 := h1 (rm (Gm cs χ c d)⁻¹ w)
  rw [rm_r hM hc hd] at h2
  rw [← h2, rm_l hM (lists_comp hM hc e) hd]

theorem rm_perm_r {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (e : Equiv.Perm B) (w : B → ℂ) : rm (Gm cs χ c (d ∘ e))⁻¹ w = rm (Gm cs χ c d)⁻¹ w ∘ e := by
  have h1 : ∀ x : B → ℂ, rm (Gm cs χ c (d ∘ e)) (x ∘ e) = rm (Gm cs χ c d) x := fun x => funext fun i => by
    show ∑ j, ((col cs χ c (d (e j)) i : ℝ) : ℂ) * x (e j) = ∑ j, ((col cs χ c (d j) i : ℝ) : ℂ) * x j
    exact Equiv.sum_comp e fun j => ((col cs χ c (d j) i : ℝ) : ℂ) * x j
  have h2 := h1 (rm (Gm cs χ c d)⁻¹ w)
  rw [rm_r hM hc hd] at h2
  conv_lhs => rw [← h2]
  exact rm_l hM hc (lists_comp hM hd e) _

/-- the real form of `Gm_vec` at the coordinate `k` -/
theorem flip_k {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (u : B → ℝ) : (Gm cs χ c c').mulVec u k = -u k := by
  have h1 : rm (Gm cs χ c c') (cx u 0) k = -(cx u 0 k) := (Gm_vec cs χ hM hf (cx u 0) k).trans (ite_eq_left rfl)
  have h2 := congrArg Complex.re h1
  rwa [rm_cx, cx_re, Complex.neg_re, cx_re] at h2

variable {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs} (hfl : ∀ c, Lists χ c → FlatOn cs χ (Γ c) (HP B))

include hfl

/-- the maps of two lists of one cluster -/
theorem fam_perm (hL : AllRel χ Γ O) {c : B → B →₀ ℝ} (hc : Lists χ c) (e : Equiv.Perm B) : ∀ w ∈ HP B, Γ (c ∘ e) (w ∘ e) = Γ c w := by
  have hO := lists_O cs χ
  have hce := lists_comp hM hc e
  let P : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e
  have hP : ∀ w, P w = w ∘ e := fun w => rfl
  have hPi : ∀ w ∈ HP B, P w ∈ HP B := fun w hw i => hw (e i)
  let w₀ : B → ℂ := cx ((Gm cs χ c O).mulVec fun _ => 1) fun _ => 1
  have h0 : w₀ ∈ HP B := fun i => by show 0 < (cx _ _ i).im; rw [cx_im]; exact one_pos
  have h1 : qE (cs := cs) hM hc hO w₀ ∈ HP B := fun i => by
    show 0 < (qE hM hc hO _ i).im
    rw [qE_apply, rm_cx, I_cx, cx_im, Matrix.mulVec_mulVec, Gm_l hM hc hO, Matrix.one_mulVec]; exact one_pos
  have h2 := ((lin_flat (hfl _ hce) P).mono (N' := HP B) hPi).uniq hM HP_open HP_convex.isPreconnected (hfl c hc) h0 (by
    filter_upwards [HP_open.mem_nhds h0, (pre_open HP_open (qE (cs := cs) hM hc hO)).mem_nhds h1] with w a1 a2
    show Γ (c ∘ e) (w ∘ e) = Γ c w
    rw [hL c hc w a1 a2, hL (c ∘ e) hce (w ∘ e) (fun i => a1 (e i)) (by rw [rm_perm_l hM hc hO]; exact a2), rm_perm_l hM hc hO])
  exact fun w hw => h2 hw

theorem allRel_perm (hL : AllRel χ Γ O) {d : B → B →₀ ℝ} (hd : Lists χ d) (h : AllRel χ Γ d) (e : Equiv.Perm B) : AllRel χ Γ (d ∘ e) := fun c hc w h1 h2 => by
  rw [rm_perm_r hM hc hd] at h2 ⊢
  have h3 : Complex.I • rm (Gm cs χ c d)⁻¹ w ∈ HP B := fun i => by
    have := h2 (e.symm i)
    simpa using this
  rw [h c hc w h1 h3, ← fam_perm hM hfl hL hd e _ h3]; rfl

/-- the step of the walk: a flip whose wall is crossed from the negative side by the shifted cone of the first cluster -/
theorem allRel_step (hR : ∀ c, Lists χ c → Rel χ O c (Γ O) (Γ c)) {X Y : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ X Y k) (hX : AllRel χ Γ X) {u : B → ℝ} (hu : ∀ i, 0 < u i) (hn : 0 < (Gm cs χ O X)⁻¹.mulVec u k) :
    AllRel χ Γ Y := fun C hC => by
  have hO := lists_O cs χ
  have g1 := glue_right hM (hfl X hf.1) (hfl Y hf.2.1) (hfl O hO) hf hO (hR X hf.1) (hR Y hf.2.1) hu hn
  have g2 := glue_left hM (hfl Y hf.2.1) (hfl X hf.1) (hfl X hf.1) (flip_symm cs χ hf) hf.1 (hX Y hf.2.1) (hX X hf.1) (u := fun _ => 1) (fun _ => one_pos) (by rw [flip_k hM (flip_symm cs χ hf)]; norm_num)
  exact cross hM (hfl C hC) (hfl X hf.1) (hfl Y hf.2.1) hf hC (hX C hC) g1 g2

omit hfl in
/-- **the walk**: a property of cluster lists that holds for the first cluster and passes along each flip whose wall is crossed from the negative side by the shifted cone of the first cluster holds for each cluster, for some order of the list -/
theorem walk (P : (B → B →₀ ℝ) → Prop) (hP : P O) (hs : ∀ X Y k, IsFlipAt χ X Y k → P X → (∃ u : B → ℝ, (∀ i, 0 < u i) ∧ 0 < (Gm cs χ O X)⁻¹.mulVec u k) → P Y) {D : B → B →₀ ℝ} (hD : Lists χ D) :
    ∃ c, Lists χ c ∧ P c ∧ ∃ e : Equiv.Perm B, D = c ∘ e := by
  classical
  have hO := lists_O cs χ
  have : Finite {c : B → B →₀ ℝ // Lists χ c} := (lists_fin cs χ).to_subtype
  let F : {c : B → B →₀ ℝ // Lists χ c} → (B → ℝ) ≃ₜ (B → ℝ) := fun c => (hq cs χ hM hO).symm.trans (hq cs χ hM c.2)
  have hF : ∀ (c : {c : B → B →₀ ℝ // Lists χ c}) (φ : TT χ), F c (q χ O φ.1) = q χ c.1 φ.1 := fun c φ => by
    show hq cs χ hM c.2 ((hq cs χ hM hO).symm (hq cs χ hM hO φ)) = _
    rw [Homeomorph.symm_apply_apply]; rfl
  have hsur : ∀ w : B → ℝ, ∃ φ : TT χ, q χ O φ.1 = w := fun w => (hq cs χ hM hO).surjective w
  let G : {c : B → B →₀ ℝ // Lists χ c} → ((B → ℝ) ≃ₗ[ℝ] (B → ℝ)) := fun d => LinearEquiv.ofLinearMap (Gm cs χ O d.1).mulVecLin (Gm cs χ O d.1)⁻¹.mulVecLin
    (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Gm_r hM hO d.2, Matrix.one_mulVec, LinearMap.id_apply])
    (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Gm_l hM hO d.2, Matrix.one_mulVec, LinearMap.id_apply])
  obtain ⟨v, hv, h1, hy⟩ := gen_dir F G
  obtain ⟨y, hy0, h2⟩ := hy ⟨D, hD⟩
  obtain ⟨ψ, p1, p2⟩ := pt_cone cs χ hM hO fun i => (hv i).le
  have p3 : ∀ {c : B → B →₀ ℝ} (hc : Lists χ c), F ⟨c, hc⟩ (-v) = -(Gm cs χ O c)⁻¹.mulVec v := fun {c} hc => by
    have h3 := q_shift' hM hO hO p1
    rw [Gm_self cs χ hM hO, inv_one, Matrix.one_mulVec, p2] at h3
    rw [← h3, hF]
    have h4 := q_shift' hM hO hc p1
    rw [h4, p2]
  obtain ⟨c, hc, hs'⟩ := path' F ⟨O, hO⟩ (fun w => by obtain ⟨φ, rfl⟩ := hsur w; exact hF ⟨O, hO⟩ φ) (fun c => P c.1) (fun c k hc hk => by
    obtain ⟨c', hf⟩ := flip_exists cs χ hM c.2 k
    refine ⟨⟨c', hf.2.1⟩, hs c.1 c' k hf hc ⟨v, hv, ?_⟩, mu cs χ c.1 c' k, fun w hw e => ?_⟩
    · have := p3 c.2
      rw [show F ⟨c.1, c.2⟩ = F c from rfl] at this
      rw [this, Pi.neg_apply] at hk; linarith
    · obtain ⟨φ, rfl⟩ := hsur w
      rw [hF] at hw
      have h1 := mutq cs χ hM hf φ.2
      rw [hF, hF]
      split_ifs with he
      · subst he; exact h1.1
      · exact (h1.2 e he).2 hw) hP (fun i => (hv i).le) h1 h2
  obtain ⟨φ, h4, h5⟩ := pt_cone cs χ hM hD fun i => (hy0 i).le
  have h6 : G ⟨D, hD⟩ y = q χ O φ.1 := by rw [q_on hM hD h4, h5]; rfl
  have h7 : φ.1 ∈ TTD χ c.1 := cone_of_nonneg cs χ hM c.2 fun i => by
    have := hs' i
    rwa [h6, hF] at this
  have h8 : ∀ j, ∃ i, c.1 i = D j := fun j => h7.2 (lab hD j) (by
    have := congrFun (q_own cs χ hM hD h4) j
    rw [h5] at this
    rw [← this]; exact (hy0 j).ne')
  choose f hf using h8
  have hfi : Function.Injective f := fun i j e => hD.1 (by rw [← hf, ← hf, e])
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
  have he : D = c.1 ∘ e := funext fun j => (hf j).symm
  exact ⟨c.1, c.2, hc, e, he⟩

/-- **CROSS: the quarter turns between all pairs of clusters** -/
theorem allRel (hL : AllRel χ Γ O) (hR : ∀ c, Lists χ c → Rel χ O c (Γ O) (Γ c)) {D : B → B →₀ ℝ} (hD : Lists χ D) : AllRel χ Γ D := by
  obtain ⟨c, hc, h, e, rfl⟩ := walk hM (AllRel χ Γ) hL (fun X Y k hf hX ⟨u, hu, hn⟩ => allRel_step hM hfl hR hf hX hu hn) hD
  exact allRel_perm hM hfl hL hc h e

/-- **the walls**: all of (T2) -/
theorem fam_wall (hL : AllRel χ Γ O) (hR : ∀ c, Lists χ c → Rel χ O c (Γ O) (Γ c)) {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) : Glue χ c c' k (Γ c) (Γ c') :=
  glue_left hM (hfl c hf.1) (hfl c' hf.2.1) (hfl c' hf.2.1) hf hf.2.1 (allRel hM hfl hL hR hf.2.1 c hf.1) (allRel hM hfl hL hR hf.2.1 c' hf.2.1) (u := fun _ => 1) (fun _ => one_pos) (by rw [flip_k hM hf]; norm_num)

/-- **the family of tube maps** -/
theorem fam_tube {R : Reg cs → Set ((B → ℂ) → ℂ)} (hL : AllRel χ Γ O) (hR : ∀ c, Lists χ c → Rel χ O c (Γ O) (Γ c)) (h0 : ∃ w ∈ HP B, ∃ e g, TFrame cs χ (Γ O) w e g ∧ ∀ i, (fun z => g z i) ∈ R e) : IsTube0 cs χ R Γ where
  real := by obtain ⟨w, hw, e, g, h1, h2⟩ := h0; exact ⟨O, w, e, g, lists_O cs χ, hw, h1, h2⟩
  cont c hc := (hfl c hc).1
  flat c hc := (hfl c hc).2
  wall c c' k hf w h1 h2 h3 := fam_wall hM hfl hL hR hf w ⟨h1, by linarith, h3⟩
  perm c hc e := fam_perm hM hfl hL hc e

omit hfl in
/-- the quarter turn of a flat map into itself -/
theorem rel_self {Γ₀ : (B → ℂ) → Orb cs} (h : FlatOn cs χ Γ₀ (HP B)) {c : B → B →₀ ℝ} (hc : Lists χ c) : Rel χ c c Γ₀ Γ₀ := fun w h1 h2 => by
  rw [Gm_self cs χ hM hc, inv_one, rm_one] at h2 ⊢
  have h3 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by push_cast; exact Complex.exp_pi_div_two_mul_I
  have h4 := h.rot hM h1 (θ := Real.pi / 2) (by rw [abs_of_pos Real.pi_div_two_pos]; linarith [Real.pi_pos]) (by rw [h3]; exact h2)
  rw [h3] at h4
  rw [h4, tn_neg]

theorem TFrame.congr {Γ Γ' : (B → ℂ) → Orb cs} {w : B → ℂ} {e : Reg cs} {g : (B → ℂ) → B → ℂ} (h : TFrame cs χ Γ w e g) (hE : Γ =ᶠ[𝓝 w] Γ') : TFrame cs χ Γ' w e g := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hE.self_of_nhds ▸ h1, h2, ?_⟩
  filter_upwards [h3, (continuous_fst.tendsto (w, e)).eventually hE] with q h4 h5 h6
  exact h4 (h5.trans h6)

omit hfl in
/-- **(1), forward: `Bridge` gives the tube maps** -/
theorem tube_of_bridge {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ₀ : (B → ℂ) → Orb cs} (h : FlatOn cs χ Γ₀ (HP B)) (hr : ∃ w ∈ HP B, ∃ e g, TFrame cs χ Γ₀ w e g ∧ ∀ i, (fun z => g z i) ∈ R e) (hB : Bridge χ Γ₀) :
    ∃ Γ, IsTube0 cs χ R Γ ∧ Set.EqOn (Γ O) Γ₀ (HP B) := by
  classical
  have hO := lists_O cs χ
  choose Γ₁ h1 using fun c : {c : B → B →₀ ℝ // Lists χ c} => hB c.1 c.2
  let Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs := fun c => if hc : Lists χ c ∧ c ≠ O then Γ₁ ⟨c, hc.1⟩ else Γ₀
  have e0 : Γ O = Γ₀ := dite_eq_right fun h => h.2 rfl
  have e1 : ∀ c (hc : Lists χ c) (h : c ≠ O), Γ c = Γ₁ ⟨c, hc⟩ := fun c hc h => dite_eq_left ⟨hc, h⟩
  refine ⟨Γ, fam_tube hM (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (by rw [e0]; exact hr), by rw [e0]; exact fun _ _ => rfl⟩
  · by_cases hcO : c = O
    · rw [hcO, e0]; exact h
    · rw [e1 c hc hcO]; exact (h1 ⟨c, hc⟩).1
  · rw [e0]
    by_cases hcO : c = O
    · rw [hcO, e0]; exact rel_self hM h hO
    · rw [e1 c hc hcO]; exact (h1 ⟨c, hc⟩).2.1
  · rw [e0]
    by_cases hcO : c = O
    · rw [hcO, e0]; exact rel_self hM h hO
    · rw [e1 c hc hcO]; exact (rel_iff hM hO hc).2 (h1 ⟨c, hc⟩).2.2

end Fam

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open ONECLUSTER (flip_neg Tube wq wqH tube_CS)

open CLMAXI (rv rv_emb ev_iff frame_inv frame_an mat_ext)

open FANCHAR (Lists)

section Cont

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {Γ Γ' : (B → ℂ) → Orb cs} {N : Set (B → ℂ)} {d : Orb cs}

/-- the orbit map in the complex coordinates, with a dummy value at the points that are not regular -/
noncomputable def oz (cs : CoxeterSystem M W) (d : Orb cs) (z : B → ℂ) : Orb cs := CLSHEET.ocx cs d ((vcH cs).symm z)

theorem oz_rv (e : Reg cs) : oz cs d (rv cs e) = oc cs e := by
  unfold oz
  have h : (vcH cs).symm (rv cs e) = e.1 := (vcH cs).symm_apply_apply e.1
  rw [h, CLSHEET.ocx_eq e.2]

/-- the regular points in the complex coordinates -/
def RegZ (cs : CoxeterSystem M W) : Set (B → ℂ) := {z | (vcH cs).symm z ∈ Reg cs}

theorem regZ_ex {z : B → ℂ} (h : z ∈ RegZ cs) : ∃ e : Reg cs, rv cs e = z := ⟨⟨_, h⟩, (vcH cs).apply_symm_apply z⟩

theorem oz_cont {z : B → ℂ} (h : z ∈ RegZ cs) : ContinuousAt (oz cs d) z := by
  obtain ⟨e, rfl⟩ := regZ_ex h
  have h1 : Tendsto (oz cs d) (map (rv cs) (𝓝 e)) (𝓝 (oc cs e)) := by
    rw [tendsto_map'_iff]
    exact ((oc_cont cs).tendsto e).congr fun e' => (oz_rv e').symm
  rw [rv_emb.map_nhds_eq] at h1
  unfold ContinuousAt; rwa [oz_rv]

/-- **continuation**: `Γ` flat, `f` analytic; if `Γ(f(z)) = [z]` near one point of a connected set `K` with `f(K)` in the domain, then near all points of `K` -/
theorem cont_z (hM : IsIrreducible M) (hN : IsOpen N) (h : FlatOn cs χ Γ N) {f : (B → ℂ) → B → ℂ} {K : Set (B → ℂ)} (hK : IsPreconnected K) (ha : ∀ z ∈ K, AnalyticAt ℂ f z) (hf : ∀ z ∈ K, f z ∈ N) (hr : K ⊆ RegZ cs)
    {z₀ : B → ℂ} (h0 : z₀ ∈ K) (hs : ∀ᶠ z in 𝓝 z₀, Γ (f z) = oz cs d z) : ∀ z ∈ K, ∀ᶠ z' in 𝓝 z, Γ (f z') = oz cs d z' := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  let U : Set (B → ℂ) := {z | ∀ᶠ z' in 𝓝 z, Γ (f z') = oz cs d z'}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  refine hK.subset_of_closure_inter_subset hU ⟨z₀, h0, hs⟩ fun z ⟨hz, hzK⟩ => ?_
  obtain ⟨e, rfl⟩ := regZ_ex (hr hzK)
  have c1 : ContinuousAt (fun z => Γ (f z)) (rv cs e) := ContinuousAt.comp (g := Γ) (f := f) (h.at hN (hf _ hzK)) (ha _ hzK).continuousAt
  have hne : (𝓝[U] (rv cs e)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have e0 : Γ (f (rv cs e)) = oc cs e := by
    rw [← oz_rv (d := d) e]
    refine tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := U))) (((oz_cont (hr hzK)).tendsto.mono_left (nhdsWithin_le_nhds (s := U))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with v (hv : ∀ᶠ z' in 𝓝 v, Γ (f z') = oz cs d z') using hv.self_of_nhds.symm
  obtain ⟨g, hg⟩ := h.2 _ (hf _ hzK) e e0
  obtain ⟨b0, b1⟩ := near_right hg (h.at hN (hf _ hzK))
  have b1' : ∀ᶠ z in 𝓝 (rv cs e), Γ (g z) = oz cs d z := ev_iff.1 (b1.mono fun e' he' => by rw [oz_rv]; exact he')
  have b2 : ∀ᶠ z in 𝓝 (rv cs e), Γ (f z) = oz cs d z → g z = f z := by
    refine ev_iff.1 ?_
    have b3 : ContinuousAt (fun e' => (f (rv cs e'), e')) e := (ContinuousAt.comp (g := f) (f := rv cs) (ha _ hzK).continuousAt rv_emb.continuous.continuousAt).prodMk continuousAt_id
    filter_upwards [b3.eventually hg.2.2] with e' h1 h2
    rw [oz_rv] at h2; exact h1 h2
  obtain ⟨r, hr0, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((b2.and (frame_an hg.2.1).eventually_analyticAt).and (ha _ hzK).eventually_analyticAt)
  obtain ⟨v, hvU, hvb⟩ := (Filter.Eventually.and (self_mem_nhdsWithin (s := U) (a := rv cs e)) (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hr0))).exists
  have h3 : g =ᶠ[𝓝 v] f := by
    have hvU' : ∀ᶠ z' in 𝓝 v, Γ (f z') = oz cs d z' := hvU
    filter_upwards [hvU', Metric.isOpen_ball.mem_nhds hvb] with z' h4 h5 using (hb z' h5).1.1 h4
  have h4 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (hb z hz).1.2) (fun z hz => (hb z hz).2) (convex_ball (rv cs e) r).isPreconnected hvb h3
  show ∀ᶠ z' in 𝓝 (rv cs e), Γ (f z') = oz cs d z'
  filter_upwards [b1', Metric.ball_mem_nhds _ hr0] with z' h5 h6
  rw [← h4 h6]; exact h5

/-- from `z` to `w`: if `Γ(f(z)) = [z] = Γ'(f(z))` near a regular point `z₀`, then `Γ = Γ'` near `f(z₀)` -/
theorem to_w (hN : IsOpen N) (h : FlatOn cs χ Γ N) {f : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hr : z₀ ∈ RegZ cs) (hf : f z₀ ∈ N) (ha : ContinuousAt f z₀) (h1 : ∀ᶠ z in 𝓝 z₀, Γ (f z) = oz cs d z) (h2 : ∀ᶠ z in 𝓝 z₀, Γ' (f z) = oz cs d z) :
    Γ =ᶠ[𝓝 (f z₀)] Γ' := by
  obtain ⟨e, rfl⟩ := regZ_ex hr
  have e0 : Γ (f (rv cs e)) = oc cs e := by rw [← oz_rv (d := d) e]; exact h1.self_of_nhds
  obtain ⟨g, hg⟩ := h.2 _ hf e e0
  have b2 : ∀ᶠ e' in 𝓝 e, Γ (f (rv cs e')) = oc cs e' ∧ Γ' (f (rv cs e')) = oc cs e' ∧ g (rv cs e') = f (rv cs e') := by
    have b3 : ContinuousAt (fun e' => (f (rv cs e'), e')) e := (ContinuousAt.comp (g := f) (f := rv cs) ha rv_emb.continuous.continuousAt).prodMk continuousAt_id
    filter_upwards [b3.eventually hg.2.2, ev_iff.2 h1, ev_iff.2 h2] with e' h4 h5 h6
    rw [oz_rv] at h5 h6; exact ⟨h5, h6, h4 h5⟩
  filter_upwards [near_lift hg (h.at hN hf) b2] with w ⟨e', ⟨h4, h5, h6⟩, h7, h8⟩
  rw [← h8, h6, h4, h5]

/-- flatness is a local property -/
theorem flat_local (h : ∀ w ∈ N, ∃ (U : Set (B → ℂ)) (Δ : (B → ℂ) → Orb cs), IsOpen U ∧ w ∈ U ∧ FlatOn cs χ Δ U ∧ Set.EqOn Γ Δ U) : FlatOn cs χ Γ N := by
  constructor
  · intro w hw
    obtain ⟨U, Δ, hU, hwU, h1, h2⟩ := h w hw
    exact ((h1.congr hU h2).at hU hwU).continuousWithinAt
  · intro w hw e he
    obtain ⟨U, Δ, hU, hwU, h1, h2⟩ := h w hw
    exact (h1.congr hU h2).2 w hwU e he

/-- **no limit at a mirror**: if regular points `e` tend to `v` and their orbits have a limit in `V_ℂ^reg / W`, then `v` is regular -/
theorem no_lim {ι : Type} {l : Filter ι} [l.NeBot] {e : ι → Reg cs} {v : VC cs} (h : Tendsto (fun i => (e i).1) l (𝓝 v)) {o : Orb cs} (ho : Tendsto (fun i => oc cs (e i)) l (𝓝 o)) : v ∈ Reg cs := by
  obtain ⟨y, rfl⟩ := oc_surj cs o
  have : LocallyCompactSpace (VC cs) := inferInstanceAs (LocallyCompactSpace ((B → ℝ) × (B → ℝ)))
  have : T2Space (VC cs) := inferInstanceAs (T2Space ((B → ℝ) × (B → ℝ)))
  obtain ⟨C, hC, hCR, hCc⟩ := local_compact_nhds ((isOpen_reg cs).mem_nhds y.2)
  have h1 : ∀ᶠ u in 𝓝 (oc cs y), ∃ e', e'.1 ∈ C ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds (continuous_subtype_val.continuousAt.preimage_mem_nhds hC)
  have hcl : IsClosed (⋃ g : W, {x : VC cs | g • x ∈ C}) := isClosed_iUnion_of_finite fun g => hCc.isClosed.preimage (cont_smul cs g)
  have h2 : ∀ᶠ i in l, (e i).1 ∈ ⋃ g : W, {x : VC cs | g • x ∈ C} := by
    filter_upwards [ho.eventually h1] with i ⟨e', h3, h4⟩
    obtain ⟨g, hg⟩ := (oc_eq cs).1 h4
    exact Set.mem_iUnion.2 ⟨g, by show g • (e i).1 ∈ C; rw [hg]; exact h3⟩
  obtain ⟨g, hg⟩ := Set.mem_iUnion.1 (hcl.mem_of_tendsto h h2)
  have h3 : g • v ∈ Reg cs := hCR hg
  have h4 := reg_smul cs g⁻¹ h3
  rwa [inv_smul_smul] at h4

end Cont

section Slit

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the coordinates over the wall between the tubes of `c` and of its flip `c'` at `k`: `u_k` is not in `[0, ∞)`, the other coordinates at `c` and at `c'` are in the open half-plane -/
def Dm (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (k : B) : Set (B → ℂ) := {u | ((u k).im ≠ 0 ∨ (u k).re < 0) ∧ ∀ i, i ≠ k → 0 < (u i).im ∧ 0 < (rm (Gm cs χ c c') u i).im}

variable (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {k : B}

theorem rm_cont (A : Matrix B B ℝ) : Continuous (rm A) := Continuous.matrix_mulVec continuous_const continuous_id

theorem Dm_open : IsOpen (Dm χ c c' k) := by
  have : Dm χ c c' k = ({u | (u k).im ≠ 0} ∪ {u | (u k).re < 0}) ∩ ⋂ i : {i // i ≠ k}, {u | 0 < (u i.1).im} ∩ {u | 0 < (rm (Gm cs χ c c') u i.1).im} := by
    ext u; simp only [Dm, Set.mem_inter_iff, Set.mem_union, Set.mem_iInter, Subtype.forall]; rfl
  rw [this]
  have hk : ∀ i, Continuous fun u : B → ℂ => u i := fun i => continuous_apply i
  refine ((isOpen_ne_fun (Complex.continuous_im.comp (hk k)) continuous_const).union (isOpen_lt (Complex.continuous_re.comp (hk k)) continuous_const)).inter (isOpen_iInter_of_finite fun i => ?_)
  exact (isOpen_lt continuous_const (Complex.continuous_im.comp (hk i.1))).inter (isOpen_lt continuous_const (Complex.continuous_im.comp ((hk i.1).comp (rm_cont _))))

/-- the point of `S` with the coordinates `u ∈ Dm`: by the chart of `c` for `Im u_k ≥ 0`, by the chart of `c'` for `Im u_k ≤ 0` -/
noncomputable def La (hc : Lists χ c) (hc' : Lists χ c') (k : B) (u : B → ℂ) : TT χ × TT χ :=
  open Classical in if 0 ≤ (u k).im then (wqH cs χ hM hc).symm u else (wqH cs χ hM hc').symm (rm (Gm cs χ c c') u)

variable (hf : IsFlipAt χ c c' k)

include hM hf

/-- at the points of the wall the two charts agree -/
theorem wall_charts {u : B → ℂ} (h0 : (u k).im = 0) (h1 : (u k).re < 0) : (wqH cs χ hM hf.1).symm u = (wqH cs χ hM hf.2.1).symm (rm (Gm cs χ c c') u) := by
  rw [Homeomorph.eq_symm_apply]
  set z := (wqH cs χ hM hf.1).symm u with hz
  have hzw : wq χ c z = u := (wqH cs χ hM hf.1).apply_symm_apply u
  have e0 : wq χ c z = cx (q χ c z.1.1) (q χ c z.2.1) := rfl
  have y1 : q χ c z.2.1 k = 0 := by rw [← hzw, e0, cx_im] at h0; exact h0
  have x1 : q χ c z.1.1 k < 0 := by rw [← hzw, e0, cx_re] at h1; exact h1
  show cx (q χ c' z.1.1) (q χ c' z.2.1) = _
  rw [flip_neg cs χ hM hf z.1.2 x1.le, flip_neg cs χ hM hf z.2.2 y1.le, ← rm_cx, ← e0, hzw]

theorem La_cont : ContinuousOn (La hM hf.1 hf.2.1 k) (Dm χ c c' k) := by
  classical
  have hk : Continuous fun u : B → ℂ => (u k).im := Complex.continuous_im.comp (continuous_apply k)
  unfold La
  refine ContinuousOn.if (fun u hu => ?_) (wqH cs χ hM hf.1).symm.continuous.continuousOn ((wqH cs χ hM hf.2.1).symm.continuous.comp (rm_cont _)).continuousOn
  have h0 : (u k).im = 0 := (frontier_le_subset_eq continuous_const hk hu.2).symm
  exact wall_charts hM hf h0 (hu.1.1.resolve_left fun h => h h0)

theorem flip_im {u : B → ℂ} (h : u ∈ Dm χ c c' k) (hk : (u k).im < 0) : rm (Gm cs χ c c') u ∈ HP B := fun i => by
  show 0 < (rm (Gm cs χ c c') u i).im
  by_cases hi : i = k
  · rw [hi, show rm (Gm cs χ c c') u k = -u k from (Gm_vec cs χ hM hf u k).trans (ite_eq_left rfl), Complex.neg_im]; linarith
  · exact (h.2 i hi).2

omit hM hf in
theorem Dm_im {u : B → ℂ} (h : u ∈ Dm χ c c' k) (hk : 0 < (u k).im) : u ∈ HP B := fun i => by
  by_cases hi : i = k
  · rw [hi]; exact hk
  · exact (h.2 i hi).1

theorem La_S {u : B → ℂ} (h : u ∈ Dm χ c c' k) : La hM hf.1 hf.2.1 k u ∈ CS χ := by
  classical
  unfold La
  by_cases h0 : (u k).im = 0
  · rw [ite_eq_left (by rw [h0]), wall_charts hM hf h0 (h.1.resolve_left fun h => h h0)]
    refine ⟨c', hf.2.1, fun i => ?_⟩
    have e1 : wq χ c' ((wqH cs χ hM hf.2.1).symm (rm (Gm cs χ c c') u)) = rm (Gm cs χ c c') u := (wqH cs χ hM hf.2.1).apply_symm_apply _
    refine (mem_Hhalf _ _).2 ?_
    have e2 := congrFun e1 i
    have e3 : (wq χ c' ((wqH cs χ hM hf.2.1).symm (rm (Gm cs χ c c') u)) i).im = q χ c' ((wqH cs χ hM hf.2.1).symm (rm (Gm cs χ c c') u)).2.1 i := cx_im _ _ i
    have e4 : (wq χ c' ((wqH cs χ hM hf.2.1).symm (rm (Gm cs χ c c') u)) i).re = q χ c' ((wqH cs χ hM hf.2.1).symm (rm (Gm cs χ c c') u)).1.1 i := cx_re _ _ i
    rw [← e3, ← e4, e2]
    by_cases hi : i = k
    · rw [hi, show rm (Gm cs χ c c') u k = -u k from (Gm_vec cs χ hM hf u k).trans (ite_eq_left rfl), Complex.neg_im, Complex.neg_re, h0]
      exact Or.inr ⟨neg_zero, by have := h.1.resolve_left fun h => h h0; linarith⟩
    · exact Or.inl (h.2 i hi).2
  · rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [ite_eq_right (not_le.2 h1)]
      exact tube_CS cs χ hf.2.1 (REDUCE.pt_tube cs χ hM hf.2.1 (flip_im hM hf h h1))
    · rw [ite_eq_left h1.le]
      exact tube_CS cs χ hf.1 (REDUCE.pt_tube cs χ hM hf.1 (Dm_im h h1))

/-- **the chart over the wall**: a map `Δ` on `Dm` that is continuous, is `Γ` for `Im u_k > 0` and `Γ' ∘ N` for `Im u_k < 0`, with `Γ`, `Γ'` that fit along the wall, is flat -/
theorem slit_flat {Γ Γ' Δ : (B → ℂ) → Orb cs} (h : FlatOn cs χ Γ (HP B)) (h' : FlatOn cs χ Γ' (HP B)) (hg : Glue χ c c' k Γ Γ') (hc : ContinuousOn Δ (Dm χ c c' k))
    (h1 : ∀ u ∈ Dm χ c c' k, 0 < (u k).im → Δ u = Γ u) (h2 : ∀ u ∈ Dm χ c c' k, (u k).im < 0 → Δ u = Γ' (rm (Gm cs χ c c') u)) : FlatOn cs χ Δ (Dm χ c c' k) := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have hk : Continuous fun u : B → ℂ => (u k).im := Complex.continuous_im.comp (continuous_apply k)
  have hk' : Continuous fun u : B → ℂ => (u k).re := Complex.continuous_re.comp (continuous_apply k)
  refine flat_local fun u hu => ?_
  by_cases h0 : (u k).im = 0
  · have hv : HWall (-1) k u := ⟨h0, by have := hu.1.resolve_left fun h => h h0; linarith, fun i hi => (hu.2 i hi).1⟩
    have hz : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨θ, ⟨hθ, h3, h4, h5⟩, h6⟩ := ((hz.and (wall_turn hM hf h h' hv)).and (hg.germ hM hf h h' hv)).exists
    have hθ' : 0 < θ := hθ
    have o1 : IsOpen {w : B → ℂ | Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B (-θ))
    have o2 := wall_open hM hf h h' θ
    obtain ⟨U, hU, hUo, huU⟩ := eventually_nhds_iff.1 (((h6.and (o1.mem_nhds h4)).and (o2.mem_nhds h5)).and (Dm_open.mem_nhds hu))
    refine ⟨U, rt cs χ (-θ) Γ, hUo, huU, (rt_flat h (-θ)).mono fun v hv => (hU v hv).1.1.2, fun v hvU => ?_⟩
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hU v hvU
    by_cases b0 : (v k).im = 0
    · have hv' : HWall (-1) k v := ⟨b0, by have := a4.1.resolve_left fun h => h b0; linarith, fun i hi => (a4.2 i hi).1⟩
      have := hv'.cl
      have t1 := (wall_lims hM hf h h' hθ' h3 a2 a3).1
      have t2 : Tendsto Δ (𝓝[HP B] v) (𝓝 (Δ v)) := (hc.continuousAt (Dm_open.mem_nhds a4)).tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (t2.congr' ?_) t1
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Dm_open.mem_nhds a4)] with y y1 y2 using h1 y y2 (y1 k)
    · rcases lt_or_gt_of_ne b0 with b1 | b1
      · rw [h2 v a4 b1, a1]; exact (rt_eq hM h' (by rwa [abs_of_pos hθ']) (flip_im hM hf a4 b1) a3).symm
      · rw [h1 v a4 b1, rt_eq hM h (by rwa [abs_neg, abs_of_pos hθ']) (Dm_im a4 b1) a2]
  · rcases lt_or_gt_of_ne h0 with b1 | b1
    · refine ⟨Dm χ c c' k ∩ {v | (v k).im < 0}, _, Dm_open.inter (isOpen_lt hk continuous_const), ⟨hu, b1⟩, (lin_flat h' (mEq (flip_r hM hf) (flip_l hM hf))).mono fun v hv => ?_, fun v hv => h2 v hv.1 hv.2⟩
      exact flip_im hM hf hv.1 hv.2
    · exact ⟨Dm χ c c' k ∩ {v | 0 < (v k).im}, Γ, Dm_open.inter (isOpen_lt continuous_const hk), ⟨hu, b1⟩, h.mono fun v hv => Dm_im hv.1 hv.2, fun v hv => h1 v hv.1 hv.2⟩

end Slit

end CLCROSS

end

section

open Topology Filter

open scoped RealInnerProductSpace

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL

open CLHREAL.Ray OBEDGE.Abs

section Disc

variable {ι : Type} [Fintype ι] {s ρ K : ℝ} {h A : ℂ → ℂ} {u Bf : ι → ℂ → ℂ}

/-- the jump formula along the whole half circle -/
theorem jump_arc (S : Slice s ρ K h A u Bf) (hs : s = 1 ∨ s = -1) (hA : SC s ρ A) : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → r ≤ ρ → ∀ θ ∈ Set.Icc 0 Real.pi,
    ‖h (arc s r θ) / arc s r θ - h r / r - θ * (s * Complex.I * A r)‖ ≤ C * Real.sqrt r := by
  obtain ⟨C, hC0, hC⟩ := hA
  refine ⟨C * Real.pi, by positivity, fun r h0 h1 θ hθ => ?_⟩
  let k : ℝ → ℂ := fun θ => h (arc s r θ) / arc s r θ - θ * (s * Complex.I * A r)
  have h2 : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivWithinAt k (s * Complex.I * (A (arc s r x) - A r)) (Set.Icc 0 Real.pi) x := fun x hx => by
    have ht := arc_mem (ρ := ρ) hs h0 h1 hx
    have ht0 := HD_ne ht
    have e1 : HasDerivAt (fun t => h t / t) (((h (arc s r x) / arc s r x + A (arc s r x)) * arc s r x - h (arc s r x) * 1) / arc s r x ^ 2) (arc s r x) := (S.dh _ ht).div (hasDerivAt_id _) ht0
    have e2 := e1.comp x (arc_d s r x)
    have e3 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (s * Complex.I * A r)) (s * Complex.I * A r) x := by
      have h3 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      simpa using h3.mul_const (s * Complex.I * A r)
    refine (e2.sub e3).hasDerivWithinAt.congr_deriv ?_
    field_simp; ring
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment' (C := C * Real.sqrt r) h2 (fun x hx => by
    have ht := arc_mem (ρ := ρ) hs h0 h1 (Set.Ico_subset_Icc_self hx)
    have h4 := (hC _ ht).2
    rw [arc_norm s x h0] at h4
    rwa [norm_mul, s_norm hs, one_mul]) θ hθ
  have e4 : k θ - k 0 = h (arc s r θ) / arc s r θ - h r / r - θ * (s * Complex.I * A r) := by
    simp only [k]; rw [arc_zero]; push_cast; ring
  rw [e4, sub_zero] at h3
  calc _ ≤ C * Real.sqrt r * θ := h3
    _ ≤ C * Real.sqrt r * Real.pi := mul_le_mul_of_nonneg_left hθ.2 (by positivity)
    _ = _ := by ring

/-- the quotient `h(t)/t` has a limit on the half disc, if it has it on the ray and the regular part tends to 0 -/
theorem lim_div (S : Slice s ρ K h A u Bf) (hs : s = 1 ∨ s = -1) (hA : SC s ρ A) {ν : ℂ} (h1 : Tendsto (fun r : ℝ => h r / r) (𝓝[>] 0) (𝓝 ν)) (h2 : Tendsto (fun r : ℝ => A r) (𝓝[>] 0) (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD s ρ, ‖t‖ ≤ δ → ‖h t / t - ν‖ ≤ ε := fun ε hε => by
  obtain ⟨C, hC0, hC⟩ := jump_arc S hs hA
  have hp := Real.pi_pos
  have t3 : Tendsto (fun r : ℝ => C * Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Continuous fun r : ℝ => C * Real.sqrt r := by fun_prop
    have h4 := h3.tendsto 0
    rw [Real.sqrt_zero, mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have a1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖h r / r - ν‖ < ε / 3 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 h1).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity)); exact this
  have a2 : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖A r‖ < ε / (3 * Real.pi) := by
    have := (tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually (gt_mem_nhds (show (0 : ℝ) < ε / (3 * Real.pi) by positivity)); exact this
  have a3 : ∀ᶠ r : ℝ in 𝓝[>] 0, C * Real.sqrt r < ε / 3 := t3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((a1.and a2).and a3)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := hδ' ⟨ht.1, htd⟩
  obtain ⟨θ, hθ, e⟩ := ex_arc hs ht
  have b4 := hC _ ht.1 ht.2.1 θ hθ
  rw [e] at b4
  have b5 : ‖(θ : ℂ) * (s * Complex.I * A (‖t‖ : ℂ))‖ ≤ ε / 3 := by
    rw [norm_mul, norm_mul, s_norm hs, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    calc θ * ‖A (‖t‖ : ℂ)‖ ≤ Real.pi * (ε / (3 * Real.pi)) := mul_le_mul hθ.2 b2.le (norm_nonneg _) hp.le
      _ = ε / 3 := by field_simp
  have e2 : h t / t - ν = (h t / t - h (‖t‖ : ℂ) / (‖t‖ : ℂ) - θ * (s * Complex.I * A (‖t‖ : ℂ))) + (h (‖t‖ : ℂ) / (‖t‖ : ℂ) - ν) + θ * (s * Complex.I * A (‖t‖ : ℂ)) := by ring
  rw [e2]
  refine (norm_add₃_le).trans ?_
  have b1' : ‖h (‖t‖ : ℂ) / (‖t‖ : ℂ) - ν‖ < ε / 3 := b1
  linarith

theorem HD_scale {t : ℂ} (ht : t ∈ HD s ρ) {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) : (v : ℂ) * t ∈ HD s ρ := by
  have e : ‖(v : ℂ) * t‖ = v * ‖t‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  refine ⟨by rw [e]; exact mul_pos h0 ht.1, by rw [e]; exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans ht.2.1, ?_⟩
  rw [Complex.im_ofReal_mul]
  have : s * (v * t.im) = v * (s * t.im) := by ring
  rw [this]; exact mul_nonneg h0.le ht.2.2

/-- `f(t) = ν t²/2 (1 + o(1))` on the half disc, if `f' = h`, `f → 0` and `h(t)/t → ν` -/
theorem quad {f : ℂ → ℂ} (hd : ∀ t ∈ HD s ρ, HasDerivAt f (h t) t) (h0 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD s ρ, ‖t‖ ≤ δ → ‖f t‖ ≤ ε) {ν : ℂ} (h1 : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD s ρ, ‖t‖ ≤ δ → ‖h t / t - ν‖ ≤ ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD s ρ, ‖t‖ ≤ δ → ‖f t - ν / 2 * t ^ 2‖ ≤ ε * ‖t‖ ^ 2 := fun ε hε => by
  obtain ⟨δ, hδ, hb⟩ := h1 ε hε
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have ht0 := HD_ne ht
  let g : ℝ → ℂ := fun v => f ((v : ℂ) * t) - ν / 2 * ((v : ℂ) * t) ^ 2
  have hg : ∀ v : ℝ, 0 < v → v ≤ 1 → HasDerivAt g (t * h ((v : ℂ) * t) - ν * v * t ^ 2) v := fun v h2 h3 => by
    have e1 : HasDerivAt (fun v : ℝ => (v : ℂ) * t) t v := line_d t v
    have e2 := (hd _ (HD_scale ht h2 h3)).comp v e1
    have e3 := ((e1.pow 2).const_mul (ν / 2))
    refine (e2.sub e3).congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hgb : ∀ v : ℝ, 0 < v → v ≤ 1 → ‖t * h ((v : ℂ) * t) - ν * v * t ^ 2‖ ≤ ε * ‖t‖ ^ 2 := fun v h2 h3 => by
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    have h4 := hb _ (HD_scale ht h2 h3) (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
      exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans htd)
    have e : t * h ((v : ℂ) * t) - ν * v * t ^ 2 = v * t ^ 2 * (h ((v : ℂ) * t) / ((v : ℂ) * t) - ν) := by field_simp
    rw [e, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2]
    calc v * ‖t‖ ^ 2 * ‖h ((v : ℂ) * t) / ((v : ℂ) * t) - ν‖ ≤ 1 * ‖t‖ ^ 2 * ε := by gcongr
      _ = _ := by ring
  have h5 : ∀ v : ℝ, 0 < v → v ≤ 1 → ‖g 1 - g v‖ ≤ ε * ‖t‖ ^ 2 := fun v h2 h3 => by
    have h6 := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := v) (b := 1) (C := ε * ‖t‖ ^ 2) (fun x hx => (hg x (h2.trans_le hx.1) hx.2).hasDerivWithinAt) (fun x hx => hgb x (h2.trans_le hx.1) hx.2.le) 1 ⟨h3, le_rfl⟩
    refine h6.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h6 : ∀ η > 0, ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ ‖g v‖ ≤ η := fun η hη => by
    obtain ⟨δ₁, hδ1, hb1⟩ := h0 (η / 2) (by positivity)
    have e1 : ∀ᶠ v : ℝ in 𝓝[>] 0, v * ‖t‖ ≤ δ₁ := by
      have h7 : Continuous fun v : ℝ => v * ‖t‖ := by fun_prop
      have h8 := h7.tendsto 0
      rw [zero_mul] at h8
      exact nhdsWithin_le_nhds (h8.eventually (ge_mem_nhds hδ1))
    have e2 : ∀ᶠ v : ℝ in 𝓝[>] 0, ‖ν / 2 * ((v : ℂ) * t) ^ 2‖ ≤ η / 2 := by
      have h7 : Continuous fun v : ℝ => ‖ν / 2 * ((v : ℂ) * t) ^ 2‖ := by fun_prop
      have h8 := h7.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_zero] at h8
      exact nhdsWithin_le_nhds (h8.eventually (ge_mem_nhds (by positivity)))
    have e3 : ∀ᶠ v : ℝ in 𝓝[>] 0, v ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
    have e4 : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
    obtain ⟨v, ⟨⟨h7, h8⟩, h9⟩, h10⟩ := (((e1.and e2).and e3).and e4).exists
    refine ⟨v, h10, h9, (norm_sub_le _ _).trans ?_⟩
    have := hb1 _ (HD_scale ht h10 h9) (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h10]; exact h7)
    linarith
  have h7 : ‖g 1‖ ≤ ε * ‖t‖ ^ 2 := le_of_forall_pos_le_add fun η hη => by
    obtain ⟨v, h8, h9, h10⟩ := h6 η hη
    have h11 : g 1 = (g 1 - g v) + g v := by ring
    rw [h11]
    exact (norm_add_le _ _).trans (add_le_add (h5 v h8 h9) h10)
  have h8 : g 1 = f t - ν / 2 * t ^ 2 := by simp [g]
  rwa [h8] at h7

end Disc

section Wl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ}

theorem eb_of (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : CLORTH.IsEdgeBasis cs χ ω p) : ∃ q, EB cs χ ω p q := by
  obtain ⟨p₁, q, E⟩ := EB.ex cs hM χ hω
  have h : ∀ j, ∀ z ∈ closure Tb, p j z = p₁ j z := fun j z hz => by
    have h1 := CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) (hp.1 j) z hz
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [hp.2 i j, ite_eq_right hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), hp.2 j j, ite_eq_left rfl, one_mul] at h1
    exact h1
  exact ⟨q, hp.1, E.rs, E.val, fun j x hx => (h j _ (CLBOUND.re2c_cl cs χ hM hx)).trans (E.re j x hx), E.wall, E.pos⟩

theorem wall_cCh {x₀ : B →₀ ℝ} {j : B} (hw : IsWall M x₀ j) : (x₀ : B → ℝ) ∈ cCh M := fun i => by
  rw [prR_coe]
  by_cases hi : i = j
  · rw [hi, hw.zero]
  · exact (hw.pos i hi).le

/-- the values on the slice tend to the value at the wall point -/
theorem val_lim (hM : IsIrreducible M) (E : EB cs χ ω p q) {x₀ : B →₀ ℝ} {j k : B} {ρ : ℝ} (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {H : (B → ℂ) → ℂ} (hH : ∀ t ∈ HD 1 ρ, IsSol cs χ H (zt x₀ j t)) (hHp : ∀ z ∈ Tb, H =ᶠ[𝓝 z] p k) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD 1 ρ, ‖t‖ ≤ δ → ‖H (zt x₀ j t) - ((q k x₀ : ℝ) : ℂ)‖ ≤ ε := fun ε hε => by
  have hone : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  obtain ⟨K, hK, hS⟩ := slice (s := 1) cs χ hw hρ
  obtain ⟨D, hD0, hD⟩ := (hS H hH).bdd hK hρ.pos
  have hp := Real.pi_pos
  have t1 : Tendsto (fun r : ℝ => zt x₀ j r) (𝓝[>] 0) (𝓝[closure Tb] (cv x₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun r : ℝ => zt x₀ j r := by unfold zt; fun_prop
      have h4 := h3.tendsto 0
      have h5 : zt x₀ j ((0 : ℝ) : ℂ) = cv x₀ := by simp [zt]
      rw [h5] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hρ.pos)] with r h3 h4
      have h5 : (0 : ℝ) < r := h3
      exact subset_closure (zt_tube cs hw hρ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h5]; exact h4) (by simpa using h5))
  have t2 : Tendsto (fun r : ℝ => p k (zt x₀ j r)) (𝓝[>] 0) (𝓝 ((q k x₀ : ℝ) : ℂ)) := by
    rw [← E.re k _ (wall_cCh hw)]
    exact ((E.bv k).2 _ (CLBOUND.re2c_cl cs χ hM (wall_cCh hw))).tendsto.comp t1
  have a1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ‖p k (zt x₀ j r) - ((q k x₀ : ℝ) : ℂ)‖ < ε / 2 := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 t2).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)); exact this
  have a2 : ∀ᶠ r : ℝ in 𝓝[>] 0, D * r * Real.pi < ε / 2 := by
    have h3 : Continuous fun r : ℝ => D * r * Real.pi := by fun_prop
    have h4 := h3.tendsto 0
    rw [mul_zero, zero_mul] at h4
    exact (h4.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (a1.and a2)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  obtain ⟨b1, b2⟩ := hδ' ⟨ht.1, htd⟩
  obtain ⟨θ, hθ, e⟩ := ex_arc hone ht
  have b3 := arc_diff hone ht.1 ht.2.1 (f := fun t => H (zt x₀ j t)) (fun t ht => fun_d cs χ (hH t ht)) (fun t ht => (hD t ht).1) hθ
  rw [e] at b3
  have hz : zt x₀ j (‖t‖ : ℂ) ∈ Tb := zt_tube cs hw hρ (by rw [Complex.norm_real, norm_norm]; exact ht.2.1) (by simpa using HD_ne ht)
  simp only [(hHp _ hz).eq_of_nhds] at b3
  have b1' : ‖p k (zt x₀ j (‖t‖ : ℂ)) - ((q k x₀ : ℝ) : ℂ)‖ < ε / 2 := b1
  have e2 : H (zt x₀ j t) - ((q k x₀ : ℝ) : ℂ) = (H (zt x₀ j t) - p k (zt x₀ j (‖t‖ : ℂ))) + (p k (zt x₀ j (‖t‖ : ℂ)) - ((q k x₀ : ℝ) : ℂ)) := by ring
  rw [e2]
  exact (norm_add_le _ _).trans (by linarith)

/-- **the first function near its wall**: at one point `x₀` of the open wall `H_j` the continuation of `p_j` is `ν t²/2 (1 + o(1))` on the closed half disc, with `ν > 0` -/
theorem wall_loc (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (j : B) : ∃ (x₀ : B →₀ ℝ) (ρ ν : ℝ), IsWall M x₀ j ∧ IsRho cs x₀ j ρ ∧ 0 < ν ∧
    ∀ H : (B → ℂ) → ℂ, (∀ t ∈ HD 1 ρ, IsSol cs χ H (zt x₀ j t)) → (∀ z ∈ Tb, H =ᶠ[𝓝 z] p j) → ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD 1 ρ, ‖t‖ ≤ δ → ‖H (zt x₀ j t) - (ν : ℂ) / 2 * t ^ 2‖ ≤ ε * ‖t‖ ^ 2 := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  have hone : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  choose S hS1 hS2 hS3 using fun k => SR_data cs hφ (E.rs k) hM hω j
  obtain ⟨k₀, hk0, hk0'⟩ := nbr hM h2 j
  obtain ⟨x₀, hw, hpos⟩ := hS3 k₀ k₀ hk0 hk0' (E.wall k₀) (E.pos k₀)
  obtain ⟨g, hg, ht⟩ := turn_ex cs χ hone hM (E.bv k₀).1 (j := j)
  obtain ⟨c, hc⟩ := turn_num cs hM hω E hone (E.bv k₀).1 hg ht
  obtain ⟨ν, hν, hlim⟩ := NR_pos cs hφ hM E hw hpos (jump_lim cs hφ E hone hg ht hc hw fun ρ hρ => hS1 k₀ x₀ ρ hw hρ)
  obtain ⟨ρ, h0, h1, h2⟩ := ex_rho cs hw
  have hρ : IsRho cs x₀ j ρ := ⟨h0, h1, h2⟩
  refine ⟨x₀, ρ, ν, hw, hρ, hν, fun H hH hHp => ?_⟩
  obtain ⟨K, hK, hS⟩ := slice (s := 1) cs χ hw hρ
  have hcl : ∀ x ∈ oCh M, p j (re2c x) = ((q j x : ℝ) : ℂ) := fun x hx => E.re j x fun l => (hx l).le
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds h0)] with r h3 h4 using ⟨h3, h4⟩
  have hz : ∀ r : ℝ, 0 < r → r ≤ ρ → zt x₀ j (r : ℂ) ∈ Tb := fun r h3 h4 => zt_tube cs hw hρ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3]; exact h4) (by simpa using h3)
  have l1 : Tendsto (fun r : ℝ => fderiv ℂ H (zt x₀ j r) (cv (simpleRoot j)) / r) (𝓝[>] 0) (𝓝 (ν : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto ν).comp hlim).congr' ?_
    filter_upwards [ev] with r ⟨h3, h4⟩
    rw [(hHp _ (hz r h3 h4)).fderiv_eq, slice_grad cs hφ (E.bv j).1 hcl (E.rs j) hw hρ h3 h4 (simpleRoot j)]
    show ((NR φ q j x₀ r : ℝ) : ℂ) = _
    rw [NR]; push_cast; rfl
  have l2 : Tendsto (fun r : ℝ => Sf cs x₀ j H r) (𝓝[>] 0) (𝓝 0) := by
    have h5 := (Complex.continuous_ofReal.tendsto _).comp (hS1 j x₀ ρ hw hρ)
    rw [hS2 j (E.wall j) x₀ hw, Complex.ofReal_zero] at h5
    refine h5.congr' ?_
    filter_upwards [ev] with r ⟨h3, h4⟩
    have e3 : Sf cs x₀ j H r = Sf cs x₀ j (p j) r := by unfold Sf; rw [(hHp _ (hz r h3 h4)).fderiv_eq]
    rw [e3, Sf_real cs hφ (E.bv j).1 hcl (E.rs j) hw hρ h3 h4]; rfl
  refine quad (fun t ht => fun_d cs χ (hH t ht)) (fun ε hε => ?_) (lim_div (hS H hH) hone (Sf_SC cs χ hw hρ hone hH) l1 l2)
  obtain ⟨δ, hδ, hb⟩ := val_lim hM E hw hρ hH hHp ε hε
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  have h6 := hb t ht htd
  rwa [E.wall j _ (wall_cCh hw) (by rw [prR_coe]; exact hw.zero), Complex.ofReal_zero, sub_zero] at h6

end Wl

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open CLMAXI (rv rv_emb ev_iff)

open CLHREAL (EB IsWall IsRho zt)

open CLHREAL.Ray (HD)

section Bas

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {Γ₀ : (B → ℂ) → Orb cs} {d : Orb cs}

theorem regZ_of {z : B → ℂ} (h : z ∈ LINEZ.RegC cs) : z ∈ RegZ cs := (LINEZ.regC_iff cs _).1 (by rw [show vc cs ((vcH cs).symm z) = z from (vcH cs).apply_symm_apply z]; exact h)

theorem oCh_convex : Convex ℝ (oCh M) := by
  have : oCh M = ⋂ j, {x | 0 < prR M (simpleRoot j) x} := by ext; simp [oCh]
  rw [this]; exact convex_iInter fun j => convex_halfSpace_gt (prR M (simpleRoot j)).toLinearMap.isLinear 0

theorem ray_turn (t θ : ℝ) (r : B → ℝ) : Complex.exp ((θ : ℂ) * Complex.I) • ray χ t r = ray χ (t + θ) r := by
  funext j
  show Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((t : ℂ) * Complex.I) * _) = Complex.exp (((t + θ : ℝ) : ℂ) * Complex.I) * _
  rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem tp_cont : Continuous fun y : ℝ × (B → ℝ) => tp cs χ y.1 y.2 := by
  have h : Continuous fun x : B → ℝ => re2c x := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  unfold tp
  exact (Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).smul (h.comp continuous_snd)

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)

include hM hω hp hs

theorem QQ_an {z : B → ℂ} (hz : z ∈ tube M) : AnalyticAt ℂ (QQ χ s p) z := AnalyticAt.pi fun j => ((QQ_frame cs hM hω hp hs hz).1 j).1

theorem QQ_ray {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) : QQ χ s p (tp cs χ t x) ∈ HP B := by
  have := Real.pi_pos
  rw [QQ_tp cs hM hω hp hs hx ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  exact rays_HP (cs := cs) χ ⟨t, ht, _, fun j => mul_pos (hs j) ((PP_open cs hM hω hp fun i => (hx i).le).1 hx j), rfl⟩

theorem QQ_ray' {x : B → ℝ} (hx : x ∈ oCh M) {t : ℝ} (ht : t ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)) : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • QQ χ s p (tp cs χ t x) ∈ HP B := by
  have := Real.pi_pos
  rw [QQ_tp cs hM hω hp hs hx ⟨by linarith [ht.1], by linarith [ht.2]⟩, ray_turn]
  exact rays_HP (cs := cs) χ ⟨t + Real.pi / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, _, fun j => mul_pos (hs j) ((PP_open cs hM hω hp fun i => (hx i).le).1 hx j), rfl⟩

theorem tp_zero (x : B → ℝ) : tp cs χ 0 x = re2c x := by unfold tp; simp

/-- **the base map over the real chamber**: with `Base`, the map `Γ₀` turned by `π/4` satisfies `Γ(Q(z)) = [z]` near each real point of the chamber -/
theorem base_real (h : Base cs χ p s Γ₀) {x : B → ℝ} (hx : x ∈ oCh M) : ∀ᶠ z in 𝓝 (re2c x), rt cs χ (Real.pi / 4) Γ₀ (QQ χ s p z) = oz cs d z := by
  obtain ⟨hF, t₁, ht₁, x₁, hx₁, e, he, hT⟩ := h
  have pi0 := Real.pi_pos
  have hreg : ∀ x ∈ oCh M, ∀ t ∈ Set.Ioo (-Real.pi) Real.pi, tp cs χ t x ∈ tube M := fun x hx t ht => tp_tube cs hM ht hx
  have s0 : ∀ᶠ z in 𝓝 (tp cs χ t₁ x₁), Γ₀ (QQ χ s p z) = oz cs d z := by
    have he' : vc cs e.1 = tp cs χ t₁ x₁ := he
    have hw : QQ χ s p (vc cs e.1) ∈ HP B := by rw [he']; exact QQ_ray hM hω hp hs hx₁ ht₁
    have h1 := (near_right hT (hF.at HP_open hw)).2
    have h2 : ∀ᶠ z in 𝓝 (rv cs e), Γ₀ (QQ χ s p z) = oz cs d z := ev_iff.1 (h1.mono fun e' he' => by rw [oz_rv]; exact he')
    rwa [show rv cs e = tp cs χ t₁ x₁ from he'] at h2
  have m1 : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), t ∈ Set.Ioo (-Real.pi) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m2 : ∀ t ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4), t ∈ Set.Ioo (-Real.pi) Real.pi := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have m3 : Real.pi / 8 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have m4 : Real.pi / 8 ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) := ⟨by linarith, by linarith⟩
  have s1 : ∀ᶠ z in 𝓝 (tp cs χ (Real.pi / 8) x₁), Γ₀ (QQ χ s p z) = oz cs d z := by
    refine cont_z hM HP_open hF (K := (fun t => tp cs χ t x₁) '' Set.Ioo 0 (Real.pi / 2)) (isPreconnected_Ioo.image _ (tp_cont.comp (continuous_id.prodMk continuous_const)).continuousOn) ?_ ?_ ?_ ⟨t₁, ht₁, rfl⟩ s0 _ ⟨_, m3, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact QQ_an hM hω hp hs (hreg _ hx₁ t (m1 t ht))
    · rintro _ ⟨t, ht, rfl⟩; exact QQ_ray hM hω hp hs hx₁ ht
    · rintro _ ⟨t, ht, rfl⟩; exact regZ_of (tube_reg cs hM χ (hreg _ hx₁ t (m1 t ht)))
  have o1 : IsOpen {w : B → ℂ | Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • w ∈ HP B} := pre_open HP_open (sE B (Real.pi / 4))
  have s2 : ∀ᶠ z in 𝓝 (tp cs χ (Real.pi / 8) x₁), rt cs χ (Real.pi / 4) Γ₀ (QQ χ s p z) = oz cs d z := by
    have hc := (QQ_an hM hω hp hs (hreg _ hx₁ _ (m1 _ m3))).continuousAt
    filter_upwards [s1, hc.eventually (HP_open.mem_nhds (QQ_ray hM hω hp hs hx₁ m3)), hc.eventually (o1.mem_nhds (QQ_ray' hM hω hp hs hx₁ m4))] with z h1 h2 h3
    rw [rt_eq hM hF (by rw [abs_of_pos (by linarith)]; linarith) h2 h3, h1]
  rw [← tp_zero (cs := cs) (χ := χ) hM hω hp hs x]
  refine cont_z hM o1 (rt_flat hF (Real.pi / 4)) (K := (fun y : ℝ × (B → ℝ) => tp cs χ y.1 y.2) '' (Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) ×ˢ oCh M))
    (((convex_Ioo _ _).prod oCh_convex).isPreconnected.image _ tp_cont.continuousOn) ?_ ?_ ?_ ⟨(Real.pi / 8, x₁), ⟨m4, hx₁⟩, rfl⟩ s2 _ ⟨(0, x), ⟨⟨by linarith, by linarith⟩, hx⟩, rfl⟩
  · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact QQ_an hM hω hp hs (hreg _ hy t (m2 t ht))
  · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact QQ_ray' hM hω hp hs hy ht
  · rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩; exact regZ_of (tube_reg cs hM χ (hreg _ hy t (m2 t ht)))

end Bas

section Alg

theorem slit_core {x y e f m : ℝ} (hm : m = x ^ 2 + y ^ 2) (h0 : 0 < m) (he : |e| ≤ m / 4) (hf : |f| ≤ m / 4) (hA : |x ^ 2 - y ^ 2 + e| ≤ m / 4) (hB : |2 * x * y + f| ≤ m / 4) : False := by
  rw [abs_le] at he hf hA hB
  have a1 : (x ^ 2 - y ^ 2) ^ 2 ≤ (m / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have a2 : (2 * x * y) ^ 2 ≤ (m / 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have a3 : (x ^ 2 - y ^ 2) ^ 2 + (2 * x * y) ^ 2 = m ^ 2 := by rw [hm]; ring
  nlinarith

theorem exp_q : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- the position of `e^(iπ/4) κ C (t² + η)` with respect to the real axis, for `κ = 1` and for `κ = i` -/
theorem slit_alg {κ : ℂ} (hκ : κ = 1 ∨ κ = Complex.I) {C : ℝ} (hC : 0 < C) {t η w : ℂ} (ht : t ≠ 0) (hη : ‖η‖ ≤ ‖t‖ ^ 2 / 4) (hw : w = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (κ * ((C : ℂ) * (t ^ 2 + η)))) :
    (0 ≤ t.re * t.im → w.im ≠ 0 ∨ w.re < 0) ∧ (t.re * t.im ≤ 0 → w.im ≠ 0 ∨ 0 < w.re) ∧ (t.im = 0 → 0 < w.im) ∧ (t.re = 0 → w.im < 0) := by
  have hm : ‖t‖ ^ 2 = t.re ^ 2 + t.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 : 0 < ‖t‖ ^ 2 := by have := norm_pos_iff.2 ht; positivity
  have he := (Complex.abs_re_le_norm η).trans hη
  have hf := (Complex.abs_im_le_norm η).trans hη
  have hcore := slit_core hm h0 he hf
  set m := ‖t‖ ^ 2
  set x := t.re
  set y := t.im
  have hA : (t ^ 2 + η).re = x ^ 2 - y ^ 2 + η.re := by rw [Complex.add_re, sq, Complex.mul_re]; ring
  have hB : (t ^ 2 + η).im = 2 * x * y + η.im := by rw [Complex.add_im, sq, Complex.mul_im]; ring
  set a := x ^ 2 - y ^ 2 + η.re with ha
  set b := 2 * x * y + η.im with hb
  have hσ : 0 < √2 / 2 * C := by positivity
  set σ := √2 / 2 * C with hσd
  have he' := abs_le.1 he
  have hf' := abs_le.1 hf
  rcases hκ with rfl | rfl
  · have h1 : w.re = σ * (a - b) := by
      rw [hw, exp_q, one_mul]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, hA, hB]; ring_nf; rw [hσd]; ring
    have h2 : w.im = σ * (a + b) := by
      rw [hw, exp_q, one_mul]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, hA, hB]; ring_nf; rw [hσd]; ring
    rw [h1, h2]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_contra hcon
      push Not at hcon
      have c1 : a + b = 0 := (mul_eq_zero.1 hcon.1).resolve_left hσ.ne'
      have c2 : 0 ≤ a - b := nonneg_of_mul_nonneg_right hcon.2 hσ
      exact hcore (abs_le.2 ⟨by linarith, by nlinarith⟩) (abs_le.2 ⟨by nlinarith, by linarith⟩)
    · by_contra hcon
      push Not at hcon
      have c1 : a + b = 0 := (mul_eq_zero.1 hcon.1).resolve_left hσ.ne'
      have c2 : a - b ≤ 0 := nonpos_of_mul_nonpos_right hcon.2 hσ
      exact hcore (abs_le.2 ⟨by nlinarith, by linarith⟩) (abs_le.2 ⟨by linarith, by nlinarith⟩)
    · refine mul_pos hσ ?_
      have : a + b = m + η.re + η.im := by rw [ha, hb, hm, h]; ring
      rw [this]; linarith [he'.1, hf'.1]
    · refine mul_neg_of_pos_of_neg hσ ?_
      have : a + b = -m + η.re + η.im := by rw [ha, hb, hm, h]; ring
      rw [this]; linarith [he'.2, hf'.2]
  · have h1 : w.re = σ * (-a - b) := by
      rw [hw, exp_q]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, hA, hB]; ring_nf; rw [hσd]; ring
    have h2 : w.im = σ * (a - b) := by
      rw [hw, exp_q]; simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, hA, hB]; ring_nf; rw [hσd]; ring
    rw [h1, h2]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_contra hcon
      push Not at hcon
      have c1 : a - b = 0 := (mul_eq_zero.1 hcon.1).resolve_left hσ.ne'
      have c2 : 0 ≤ -a - b := nonneg_of_mul_nonneg_right hcon.2 hσ
      exact hcore (abs_le.2 ⟨by nlinarith, by linarith⟩) (abs_le.2 ⟨by nlinarith, by linarith⟩)
    · by_contra hcon
      push Not at hcon
      have c1 : a - b = 0 := (mul_eq_zero.1 hcon.1).resolve_left hσ.ne'
      have c2 : -a - b ≤ 0 := nonpos_of_mul_nonpos_right hcon.2 hσ
      exact hcore (abs_le.2 ⟨by linarith, by nlinarith⟩) (abs_le.2 ⟨by linarith, by nlinarith⟩)
    · refine mul_pos hσ ?_
      have : a - b = m + η.re - η.im := by rw [ha, hb, hm, h]; ring
      rw [this]; linarith [he'.1, hf'.2]
    · refine mul_neg_of_pos_of_neg hσ ?_
      have : a - b = -m + η.re - η.im := by rw [ha, hb, hm, h]; ring
      rw [this]; linarith [he'.2, hf'.1]

end Alg

section Sm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {ω : B → B →₀ ℝ} {p H : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {s : B → ℝ}

theorem kc_or (k : B) : kc χ k = 1 ∨ kc χ k = Complex.I := by unfold kc; split_ifs; exacts [Or.inl rfl, Or.inr rfl]

/-- the turned real points of the chart have positive imaginary parts -/
theorem im_q (k : B) (a : ℝ) : (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (kc χ k * (a : ℂ))).im = √2 / 2 * a := by
  rw [exp_q]; rcases kc_or (χ := χ) k with h | h <;> rw [h] <;> simp

theorem tends_of {ρ : ℝ} {f : ℂ → ℂ} {a : ℂ} (h : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD 1 ρ, ‖t‖ ≤ δ → ‖f t - a‖ ≤ ε) : Tendsto f (𝓝[HD 1 ρ] 0) (𝓝 a) :=
  Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => by
    obtain ⟨δ, hδ, hb⟩ := h (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun t ht hd => ?_⟩
    rw [dist_zero_right] at hd
    rw [dist_eq_norm]; exact (hb t ht hd.le).trans_lt (by linarith)

/-- **the coordinates on a small half disc**: the first quarter turn is in the domain of the chart over the wall from `O` to `c'`, the second in the domain of the chart over the wall from `c'` to `O` -/
theorem small (hM : IsIrreducible M) (E : EB cs χ ω p q) (hs : ∀ j, 0 < s j) {c' : B → B →₀ ℝ} {j : B} (hf : IsFlipAt χ O c' j) {x₀ : B →₀ ℝ} {ρ ν : ℝ} (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) (hν : 0 < ν)
    (h1 : ∀ k, ∀ t ∈ HD 1 ρ, IsSol cs χ (H k) (zt x₀ j t)) (h2 : ∀ k, ∀ z ∈ tube M, H k =ᶠ[𝓝 z] p k)
    (hq : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ HD 1 ρ, ‖t‖ ≤ δ → ‖H j (zt x₀ j t) - (ν : ℂ) / 2 * t ^ 2‖ ≤ ε * ‖t‖ ^ 2) :
    ∃ r₀, 0 < r₀ ∧ r₀ ≤ ρ ∧ ∀ t ∈ HD 1 r₀, ∀ u, u = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • QQ χ s H (zt x₀ j t) →
      (0 ≤ t.re → u ∈ Dm χ O c' j) ∧ (t.re ≤ 0 → rm (Gm cs χ O c') u ∈ Dm χ c' O j) ∧ (t.im = 0 → 0 < (u j).im) ∧ (t.re = 0 → (u j).im < 0) := by
  have hc0 := wall_cCh hw
  have hf' : IsFlipAt χ c' O j := flip_symm cs χ hf
  let u₀ : B → ℂ := fun k => Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (kc χ k * ((s k : ℂ) * ((q k x₀ : ℝ) : ℂ)))
  have hj0 : u₀ j = 0 := by
    show _ * (_ * (_ * ((q j x₀ : ℝ) : ℂ))) = 0
    rw [E.wall j _ hc0 (by rw [prR_coe]; exact hw.zero)]; simp
  have hi0 : ∀ i, i ≠ j → 0 < (u₀ i).im := fun i hi => by
    have h3 : 0 < q i x₀ := E.pos i _ hc0 (by rw [prR_coe]; exact (hw.pos i hi).ne')
    show 0 < (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (kc χ i * ((s i : ℂ) * ((q i x₀ : ℝ) : ℂ)))).im
    rw [← Complex.ofReal_mul, im_q]
    have := hs i
    positivity
  have hN : ∀ {c d : B → B →₀ ℝ}, IsFlipAt χ c d j → ∀ u : B → ℂ, ∀ i, rm (Gm cs χ c d) u i = if i = j then -u j else u i + (Gm cs χ c d i j : ℂ) * u j := fun hf u i => Gm_vec cs χ hM hf u i
  have hNu : ∀ i, i ≠ j → rm (Gm cs χ O c') u₀ i = u₀ i := fun i hi => by rw [hN hf, ite_eq_right hi, hj0, mul_zero, add_zero]
  have hNj : rm (Gm cs χ O c') u₀ j = 0 := by rw [hN hf, ite_eq_left rfl, hj0, neg_zero]
  have hV : ∀ᶠ u in 𝓝 u₀, ∀ i, i ≠ j → 0 < (u i).im ∧ 0 < (rm (Gm cs χ O c') u i).im ∧ 0 < (rm (Gm cs χ c' O) (rm (Gm cs χ O c') u) i).im := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = j
    · exact Eventually.of_forall fun u h => absurd hi h
    · have t1 : Continuous fun u : B → ℂ => (u i).im := Complex.continuous_im.comp (continuous_apply i)
      have t2 : Continuous fun u : B → ℂ => (rm (Gm cs χ O c') u i).im := Complex.continuous_im.comp ((continuous_apply i).comp (rm_cont _))
      have t3 : Continuous fun u : B → ℂ => (rm (Gm cs χ c' O) (rm (Gm cs χ O c') u) i).im := Complex.continuous_im.comp ((continuous_apply i).comp ((rm_cont _).comp (rm_cont _)))
      have b1 := hi0 i hi
      have b2 : 0 < (rm (Gm cs χ O c') u₀ i).im := by rw [hNu i hi]; exact b1
      have b3 : 0 < (rm (Gm cs χ c' O) (rm (Gm cs χ O c') u₀) i).im := by rw [hN hf', ite_eq_right hi, hNj, mul_zero, add_zero]; exact b2
      filter_upwards [(t1.tendsto u₀).eventually (lt_mem_nhds b1), (t2.tendsto u₀).eventually (lt_mem_nhds b2), (t3.tendsto u₀).eventually (lt_mem_nhds b3)] with u a1 a2 a3 _ using ⟨a1, a2, a3⟩
  have hT : Tendsto (fun t => Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) • QQ χ s H (zt x₀ j t)) (𝓝[HD 1 ρ] 0) (𝓝 u₀) := tendsto_pi_nhds.2 fun k =>
    (((tends_of (val_lim hM E hw hρ (h1 k) (h2 k))).const_mul (s k : ℂ)).const_mul (kc χ k)).const_mul (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I))
  obtain ⟨δ₂, hδ2, hb2⟩ := Metric.mem_nhdsWithin_iff.1 (hT.eventually hV)
  obtain ⟨δ₁, hδ1, hb1⟩ := hq (ν / 8) (by positivity)
  refine ⟨min ρ (min δ₁ (δ₂ / 2)), lt_min hρ.pos (lt_min hδ1 (by positivity)), min_le_left _ _, fun t ht u hu => ?_⟩
  have ht1 : t ∈ HD 1 ρ := ⟨ht.1, ht.2.1.trans (min_le_left _ _), ht.2.2⟩
  have hd1 : ‖t‖ ≤ δ₁ := ht.2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd2 : ‖t‖ ≤ δ₂ / 2 := ht.2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  have a0 : ∀ i, i ≠ j → 0 < (u i).im ∧ 0 < (rm (Gm cs χ O c') u i).im ∧ 0 < (rm (Gm cs χ c' O) (rm (Gm cs χ O c') u) i).im := by
    rw [hu]; exact hb2 ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith, ht1⟩
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have a1 := hb1 t ht1 hd1
  have a2 : ‖2 / (ν : ℂ) * H j (zt x₀ j t) - t ^ 2‖ ≤ ‖t‖ ^ 2 / 4 := by
    have e1 : 2 / (ν : ℂ) * H j (zt x₀ j t) - t ^ 2 = 2 / (ν : ℂ) * (H j (zt x₀ j t) - (ν : ℂ) / 2 * t ^ 2) := by field_simp
    have e2 : ‖2 / (ν : ℂ)‖ = 2 / ν := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hν]; norm_num
    rw [e1, norm_mul, e2]
    calc 2 / ν * _ ≤ 2 / ν * (ν / 8 * ‖t‖ ^ 2) := mul_le_mul_of_nonneg_left a1 (by positivity)
      _ = _ := by field_simp; ring
  have a3 : u j = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * (kc χ j * (((s j * (ν / 2) : ℝ) : ℂ) * (t ^ 2 + (2 / (ν : ℂ) * H j (zt x₀ j t) - t ^ 2)))) := by
    rw [hu]
    show _ * (kc χ j * ((s j : ℂ) * H j (zt x₀ j t))) = _
    push_cast; field_simp; ring
  obtain ⟨b1, b2, b3, b4⟩ := slit_alg (kc_or j) (by have := hs j; positivity : 0 < s j * (ν / 2)) (CLHREAL.Ray.HD_ne ht) a2 a3
  have him : 0 ≤ t.im := by have := ht.2.2; rwa [one_mul] at this
  refine ⟨fun h => ⟨b1 (mul_nonneg h him), fun i hi => ⟨(a0 i hi).1, (a0 i hi).2.1⟩⟩, fun h => ⟨?_, fun i hi => (a0 i hi).2⟩, b3, b4⟩
  rw [hN hf, ite_eq_left rfl, Complex.neg_im, Complex.neg_re]
  exact (b2 (mul_nonpos_of_nonpos_of_nonneg h him)).imp (fun h => neg_ne_zero.2 h) fun h => by linarith

end Sm

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open REDUCE (HP TFrame HP_open Gm_vec)

open ONECLUSTER (Tube wq wqH tube_CS)

open COVERTUBE (pt pt_wq pt_mem G_pt)

open CLMAXI (rv rv_emb ev_iff)

open CLHREAL (EB IsWall IsRho zt wC TD IsTurn PR)

open CLHREAL.Ray (HD arc)

open FANCHAR (Lists)

section Path

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the turn by `π/4` of the coordinates -/
noncomputable def e4 : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

section Ch

variable (hM : IsIrreducible M) {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) (s₁ : CS χ)

open Classical in
/-- the chart over the wall as a map to `S` -/
noncomputable def LaS (u : B → ℂ) : CS χ := if h : La hM hf.1 hf.2.1 k u ∈ CS χ then ⟨_, h⟩ else s₁

theorem LaS_val {u : B → ℂ} (h : u ∈ Dm χ c c' k) : (LaS hM hf s₁ u).1 = La hM hf.1 hf.2.1 k u := by
  unfold LaS; rw [dite_eq_left (La_S hM hf h)]

theorem LaS_cont : ContinuousOn (LaS hM hf s₁) (Dm χ c c' k) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((La_cont hM hf).congr fun u hu => LaS_val hM hf s₁ hu)

theorem LaS_pos {u : B → ℂ} (h : u ∈ Dm χ c c' k) (hk : 0 < (u k).im) (hw : u ∈ HP B) : LaS hM hf s₁ u = pt hM hf.1 hw := by
  refine Subtype.ext ?_
  rw [LaS_val hM hf s₁ h]; unfold La
  rw [ite_eq_left hk.le]; rfl

theorem LaS_neg {u : B → ℂ} (h : u ∈ Dm χ c c' k) (hk : (u k).im < 0) (hw : rm (Gm cs χ c c') u ∈ HP B) : LaS hM hf s₁ u = pt hM hf.2.1 hw := by
  refine Subtype.ext ?_
  rw [LaS_val hM hf s₁ h]; unfold La
  rw [ite_eq_right (not_le.2 hk)]; rfl

theorem pt_congr {c : B → B →₀ ℝ} (hc : Lists χ c) {w w' : B → ℂ} (hw : w ∈ HP B) (e : w = w') : pt hM hc hw = pt hM hc (e ▸ hw) := by subst e; rfl

variable {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs} {G : CS χ → Orb cs} (hGc : Continuous G) (hG : ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1))
  (hfl : ∀ c, Lists χ c → FlatOn cs χ (Γ c) (HP B)) (hwl : ∀ c c' k, IsFlipAt χ c c' k → Glue χ c c' k (Γ c) (Γ c'))

include hG

theorem G_pos {u : B → ℂ} (h : u ∈ Dm χ c c' k) (hk : 0 < (u k).im) : G (LaS hM hf s₁ u) = Γ c u := by
  rw [LaS_pos hM hf s₁ h hk (Dm_im h hk), G_pt hM hG hf.1]

theorem G_neg {u : B → ℂ} (h : u ∈ Dm χ c c' k) (hk : (u k).im < 0) : G (LaS hM hf s₁ u) = Γ c' (rm (Gm cs χ c c') u) := by
  rw [LaS_neg hM hf s₁ h hk (flip_im hM hf h hk), G_pt hM hG hf.2.1]

include hGc hfl hwl in
theorem G_flat : FlatOn cs χ (fun u => G (LaS hM hf s₁ u)) (Dm χ c c' k) :=
  slit_flat hM hf (hfl c hf.1) (hfl c' hf.2.1) (hwl c c' k hf) (hGc.comp_continuousOn (LaS_cont hM hf s₁)) (fun u h hk => G_pos hM hf s₁ hG h hk) fun u h hk => G_neg hM hf s₁ hG h hk

end Ch

variable {x₀ : B →₀ ℝ} {j : B} {ρ : ℝ}

theorem zt_reg (hw : IsWall M x₀ j) (hρ : IsRho cs x₀ j ρ) {t : ℂ} (h0 : t ≠ 0) (ht : ‖t‖ ≤ ρ) : zt x₀ j t ∈ RegZ cs := regZ_of fun u hu => by
  by_cases h : u.1 = simpleRoot j
  · rw [h, CLHREAL.pr_zt_self hw]; exact h0
  · have hb : u.1 ∈ PR cs := (CLHREAL.mem_PR cs).2 ⟨((F16.CpfApi.mem_aPos cs u.1).1 u.2).elim (fun h => h.1) (fun ⟨i, hi⟩ => absurd hu fun h => by
      have := h i; rw [hi] at this; simp [simpleRoot] at this; linarith), hu⟩
    exact norm_pos_iff.1 (lt_of_lt_of_le (half_pos (CLHREAL.wall_pos cs hw hb h)) (CLHREAL.norm_low cs hw hρ ht hb h))

theorem arc_re (r θ : ℝ) : (arc 1 r θ).re = r * Real.cos θ := by
  unfold arc; rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, one_mul]

theorem arc_im (r θ : ℝ) : (arc 1 r θ).im = r * Real.sin θ := by
  unfold arc; rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, one_mul]

/-- the point of the half circle -/
noncomputable def hc (x₀ : B →₀ ℝ) (j : B) (r θ : ℝ) : B → ℂ := zt x₀ j (arc 1 r θ)

theorem hc_cont (r : ℝ) : Continuous (hc x₀ j r) := by
  have h : Continuous fun θ : ℝ => arc 1 r θ := by unfold arc; fun_prop
  unfold hc zt; exact continuous_const.add (h.smul continuous_const)

theorem rm_an (A : Matrix B B ℝ) (w : B → ℂ) : AnalyticAt ℂ (rm A) w := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (A.map ((↑) : ℝ → ℂ)))).analyticAt w

/-- the real shear `w ↦ w + w_j δ` -/
noncomputable def sh (δ : B → ℝ) (j : B) (w : B → ℂ) : B → ℂ := fun i => w i + (δ i : ℂ) * w j

/-- the half turn is a real shear in the coordinates `Q` -/
theorem shear {p : B → (B → ℂ) → ℂ} {dd : B → B → ℝ} (D : TD cs χ p dd) {s : B → ℝ} (hs : ∀ j, 0 < s j) (hM : IsIrreducible M) {c' : B → B →₀ ℝ} (hf : IsFlipAt χ O c' j) : ∃ δ : B → ℝ, δ j = 0 ∧
    ∀ y, rm (Gm cs χ c' O) (rm (Gm cs χ O c') (QQ χ s (fun k z => p k z + ((1 : ℝ) : ℂ) * Complex.I * dd j k * p j z) y)) = sh δ j (QQ χ s p y) := by
  have hf' : IsFlipAt χ c' O j := flip_symm cs χ hf
  let ee : B → ℝ := fun k => if χ.colour k = true then dd j k else -dd j k
  have h1 : ∀ k, kc χ k * Complex.I * dd j k = (ee k : ℂ) * kc χ j := fun k => by
    by_cases h : χ.colour j = χ.colour k
    · have : dd j k = 0 := D.col cs h
      simp only [ee, this]; simp
    · simp only [ee]; unfold kc
      cases h1 : χ.colour k <;> cases h2 : χ.colour j
      · exact absurd (h2.trans h1.symm) h
      · simp
      · simp; ring
      · exact absurd (h2.trans h1.symm) h
  have h2 : ∀ k y, QQ χ s (fun k z => p k z + ((1 : ℝ) : ℂ) * Complex.I * dd j k * p j z) y k = QQ χ s p y k + ((s k / s j * ee k : ℝ) : ℂ) * QQ χ s p y j := fun k y => by
    show kc χ k * ((s k : ℂ) * (p k y + ((1 : ℝ) : ℂ) * Complex.I * dd j k * p j y)) = kc χ k * ((s k : ℂ) * p k y) + _ * (kc χ j * ((s j : ℂ) * p j y))
    have h3 : (s j : ℂ) ≠ 0 := by exact_mod_cast (hs j).ne'
    push_cast
    have h4 : (s k : ℂ) / s j * ee k * (kc χ j * ((s j : ℂ) * p j y)) = (s k : ℂ) * (ee k * kc χ j) * p j y := by field_simp
    rw [h4, ← h1 k]; ring
  have h3 : ee j = 0 := by simp only [ee, D.diag j]; simp
  refine ⟨fun i => if i = j then 0 else s i / s j * ee i + Gm cs χ O c' i j - Gm cs χ c' O i j, ite_eq_left rfl, fun y => funext fun i => ?_⟩
  have hN : ∀ {c d : B → B →₀ ℝ}, IsFlipAt χ c d j → ∀ u : B → ℂ, ∀ i, rm (Gm cs χ c d) u i = if i = j then -u j else u i + (Gm cs χ c d i j : ℂ) * u j := fun hf u i => Gm_vec cs χ hM hf u i
  unfold sh
  beta_reduce
  rw [hN hf', hN hf, hN hf, ite_eq_left rfl]
  by_cases hi : i = j
  · rw [hi, ite_eq_left rfl, ite_eq_left rfl, h2, h3]; simp
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, h2, h2 j, h3]; push_cast; ring

variable {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs} {G : CS χ → Orb cs} {d₀ : Orb cs}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {s : B → ℝ} {dd : B → B → ℝ}

/-- **THE HALF TURN AT ONE WALL.** With the tube maps `Γ_c` that glue to `G` and with `Γ_O(Q(z)) = [z]` (turned by `π/4`) over the real chamber: at some point `x₀` of the open wall `H_j` the half circle
`x₀ + r e^(iθ) α_j` lifts to `S`, from the point with the coordinates `e^(iπ/4) Q(y₁)` of the tube of `O` to the point with the coordinates `e^(iπ/4) (Q(y₁) + Q_j(y₁) δ)` of the same tube, `δ` real with `δ_j = 0`; and `Γ_O(Q + Q_j δ) = [y]` near `y₁`. -/
theorem half_turn (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p dd) (hs : ∀ j, 0 < s j)
    (hGc : Continuous G) (hG : ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1))
    (hfl : ∀ c, Lists χ c → FlatOn cs χ (Γ c) (HP B)) (hwl : ∀ c c' k, IsFlipAt χ c c' k → Glue χ c c' k (Γ c) (Γ c'))
    (hb : ∀ x ∈ oCh M, ∀ᶠ z in 𝓝 (re2c x), rt cs χ (Real.pi / 4) (Γ O) (QQ χ s p z) = oz cs d₀ z) (hO : Lists χ O) (j : B) :
    ∃ (x₀ : B →₀ ℝ) (r : ℝ) (δ : B → ℝ), IsWall M x₀ j ∧ IsRho cs x₀ j r ∧ δ j = 0 ∧ (∀ᶠ y in 𝓝 (zt x₀ j r), rt cs χ (Real.pi / 4) (Γ O) (sh δ j (QQ χ s p y)) = oz cs d₀ y) ∧
      ∃ (h1 : e4 • QQ χ s p (zt x₀ j r) ∈ HP B) (h3 : e4 • sh δ j (QQ χ s p (zt x₀ j r)) ∈ HP B) (l : ℝ → CS χ), ContinuousOn l (Set.Icc 0 Real.pi) ∧
        (∀ θ ∈ Set.Icc 0 Real.pi, tn cs χ (-(Real.pi / 4)) (G (l θ)) = oz cs d₀ (hc x₀ j r θ)) ∧ l 0 = pt hM hO h1 ∧ l Real.pi = pt hM hO h3 := by
  classical
  have hone : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have pi0 := Real.pi_pos
  obtain ⟨c', hf⟩ := flip_exists cs χ hM hO j
  have hf' : IsFlipAt χ c' O j := flip_symm cs χ hf
  obtain ⟨x₀, ρ, ν, hw, hρ, hν, hquad⟩ := wall_loc hM h2 hω E j
  let g : B → (B → ℂ) → ℂ := fun k z => p k z + ((1 : ℝ) : ℂ) * Complex.I * dd j k * p j z
  have hgs : ∀ k, ∀ z ∈ tube M, IsSol cs χ (g k) z := fun k z hz =>
    CLSOL.isSol_congr cs χ (Eventually.of_forall fun y => by show 1 * p k y + (((1 : ℝ) : ℂ) * Complex.I * dd j k) * p j y = _; rw [one_mul]) (CLSOL.isSol_lin cs χ ((E.bv k).1 z hz) ((E.bv j).1 z hz) 1 (((1 : ℝ) : ℂ) * Complex.I * dd j k)).1
  choose H hH1 hH2 hH3 using fun k => CLHREAL.turn_slice cs χ hone hw hρ (E.bv k).1 (hgs k) (D.turn 1 hone j k)
  obtain ⟨r, hr0, hrρ, hsm⟩ := small hM E hs hf hw hρ hν hH1 hH2 (hquad (H j) (hH1 j) (hH2 j))
  have hρr := hρ.mono cs hr0 hrρ
  set F : (B → ℂ) → B → ℂ := QQ χ s H with hF
  set N := Gm cs χ O c'
  set N' := Gm cs χ c' O
  obtain ⟨δ, hδ, hδe⟩ := shear D hs hM hf
  have hmem : ∀ θ ∈ Set.Icc 0 Real.pi, arc 1 r θ ∈ HD 1 r := fun θ hθ => CLHREAL.Ray.arc_mem hone hr0 le_rfl hθ
  have hmem' : ∀ θ ∈ Set.Icc 0 Real.pi, arc 1 r θ ∈ HD 1 ρ := fun θ hθ => CLHREAL.Ray.arc_mem hone hr0 hrρ hθ
  have hFa : ∀ θ ∈ Set.Icc 0 Real.pi, AnalyticAt ℂ F (hc x₀ j r θ) := fun θ hθ => AnalyticAt.pi fun k => analyticAt_const.mul (analyticAt_const.mul (hH1 k _ (hmem' θ hθ)).1)
  have hreg : ∀ θ ∈ Set.Icc 0 Real.pi, hc x₀ j r θ ∈ RegZ cs := fun θ hθ => zt_reg hw hρr (CLHREAL.Ray.HD_ne (hmem θ hθ)) (hmem θ hθ).2.1
  have hs1 : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), θ ∈ Set.Icc 0 Real.pi := fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩
  have hs2 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, θ ∈ Set.Icc 0 Real.pi := fun θ hθ => ⟨by linarith [hθ.1], hθ.2⟩
  have hD1 : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), e4 • F (hc x₀ j r θ) ∈ Dm χ O c' j := fun θ hθ => (hsm _ (hmem θ (hs1 θ hθ)) _ rfl).1 (by
    rw [arc_re]; exact mul_nonneg hr0.le (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩))
  have hD2 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, rm N (e4 • F (hc x₀ j r θ)) ∈ Dm χ c' O j := fun θ hθ => (hsm _ (hmem θ (hs2 θ hθ)) _ rfl).2.1 (by
    rw [arc_re]; exact mul_nonpos_of_nonneg_of_nonpos hr0.le (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])))
  have m0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by linarith⟩
  have m1 : Real.pi / 2 ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith, le_rfl⟩
  have m1' : Real.pi / 2 ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨le_rfl, by linarith⟩
  have m2 : Real.pi ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨by linarith, le_rfl⟩
  have i0 : 0 < ((e4 • F (hc x₀ j r 0)) j).im := (hsm _ (hmem 0 (hs1 0 m0)) _ rfl).2.2.1 (by rw [arc_im, Real.sin_zero, mul_zero])
  have i1 : ((e4 • F (hc x₀ j r (Real.pi / 2))) j).im < 0 := (hsm _ (hmem _ (hs1 _ m1)) _ rfl).2.2.2 (by rw [arc_re, Real.cos_pi_div_two, mul_zero])
  have i2 : 0 < ((e4 • F (hc x₀ j r Real.pi)) j).im := (hsm _ (hmem _ (hs2 _ m2)) _ rfl).2.2.1 (by rw [arc_im, Real.sin_pi, mul_zero])
  have hNj : ∀ u : B → ℂ, rm N u j = -u j := fun u => (Gm_vec cs χ hM hf u j).trans (ite_eq_left rfl)
  have i1' : 0 < ((rm N (e4 • F (hc x₀ j r (Real.pi / 2)))) j).im := by rw [hNj, Complex.neg_im]; linarith
  have i2' : ((rm N (e4 • F (hc x₀ j r Real.pi))) j).im < 0 := by rw [hNj, Complex.neg_im]; linarith
  have z0 : hc x₀ j r 0 = zt x₀ j r := by unfold hc; rw [CLHREAL.Ray.arc_zero]
  have zπ : hc x₀ j r Real.pi = zt x₀ j (-(r : ℂ)) := by unfold hc; rw [CLHREAL.Ray.arc_pi hone]
  have ht1 : zt x₀ j (r : ℂ) ∈ tube M := CLHREAL.zt_tube cs hw hρr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]) (by simpa using hr0)
  have hF0 : F =ᶠ[𝓝 (zt x₀ j r)] QQ χ s p := by
    have : ∀ᶠ z in 𝓝 (zt x₀ j (r : ℂ)), ∀ k, H k z = p k z := eventually_all.2 fun k => hH2 k _ ht1
    filter_upwards [this] with z hz
    funext k; show kc χ k * ((s k : ℂ) * H k z) = kc χ k * ((s k : ℂ) * p k z); rw [hz k]
  have hrefl : wC cs (cs.simple j) (zt x₀ j (r : ℂ)) = zt x₀ j (-(r : ℂ)) := CLHREAL.zt_refl cs hw _
  have hFπ : ∀ᶠ y in 𝓝 (zt x₀ j (r : ℂ)), F (wC cs (cs.simple j) y) = QQ χ s g y := by
    have h5 : ∀ᶠ z in 𝓝 (wC cs (cs.simple j) (zt x₀ j (r : ℂ))), ∀ k, H k z = g k (wC cs (cs.simple j) z) := eventually_all.2 fun k => hH3 k _ ht1
    filter_upwards [(wC cs (cs.simple j)).continuous.continuousAt.eventually h5] with y hy
    funext k; show kc χ k * ((s k : ℂ) * H k _) = kc χ k * ((s k : ℂ) * g k y); rw [hy k, CLHREAL.wC_sj]
  let s₁ : CS χ := pt hM hO (w := fun _ => Complex.I) fun i => by simp
  let L1 := LaS hM hf s₁
  let L2 := LaS hM hf' s₁
  have o1 : IsOpen {w : B → ℂ | e4 • w ∈ Dm χ O c' j} := pre_open Dm_open (sE B (Real.pi / 4))
  have o2 : IsOpen {w : B → ℂ | e4 • w ∈ Dm χ c' O j} := pre_open Dm_open (sE B (Real.pi / 4))
  have f1 : FlatOn cs χ (rt cs χ (Real.pi / 4) fun u => G (L1 u)) {w | e4 • w ∈ Dm χ O c' j} := rt_flat (G_flat hM hf s₁ hGc hG hfl hwl) (Real.pi / 4)
  have f2 : FlatOn cs χ (rt cs χ (Real.pi / 4) fun u => G (L2 u)) {w | e4 • w ∈ Dm χ c' O j} := rt_flat (G_flat hM hf' s₁ hGc hG hfl hwl) (Real.pi / 4)
  have cim : Continuous fun u : B → ℂ => (u j).im := Complex.continuous_im.comp (continuous_apply j)
  have ce : Continuous fun u : B → ℂ => e4 • u := continuous_const_smul e4
  have cF : ∀ θ ∈ Set.Icc 0 Real.pi, ContinuousAt (fun z => e4 • F z) (hc x₀ j r θ) := fun θ hθ => ce.continuousAt.comp (hFa θ hθ).continuousAt
  have cN : ∀ θ ∈ Set.Icc 0 Real.pi, ContinuousAt (fun z => rm N (e4 • F z)) (hc x₀ j r θ) := fun θ hθ => (rm_cont N).continuousAt.comp (cF θ hθ)
  have p0 : ∀ᶠ z in 𝓝 (hc x₀ j r 0), rt cs χ (Real.pi / 4) (fun u => G (L1 u)) (F z) = oz cs d₀ z := by
    have b1 := hb _ (CLHREAL.slice_oCh cs (ex_model cs).choose_spec hw hρr hr0 le_rfl)
    have b2 : re2c ((x₀ + r • simpleRoot j : B →₀ ℝ) : B → ℝ) = zt x₀ j (r : ℂ) := (CLHREAL.zt_real r).symm
    rw [b2, ← z0] at b1
    rw [← z0] at hF0
    filter_upwards [b1, hF0, (cF 0 (hs1 0 m0)).eventually (Dm_open.mem_nhds (hD1 0 m0)), (cF 0 (hs1 0 m0)).eventually (cim.continuousAt.eventually (lt_mem_nhds i0))] with z a1 a2 a3 a4
    rw [← a1, ← a2]
    show tn cs χ _ (G (L1 (e4 • F z))) = tn cs χ _ (Γ O (e4 • F z))
    rw [G_pos hM hf s₁ hG a3 a4]
  have p1 : ∀ θ ∈ Set.Icc 0 (Real.pi / 2), ∀ᶠ z in 𝓝 (hc x₀ j r θ), rt cs χ (Real.pi / 4) (fun u => G (L1 u)) (F z) = oz cs d₀ z := fun θ hθ => by
    refine cont_z hM o1 f1 (K := hc x₀ j r '' Set.Icc 0 (Real.pi / 2)) (isPreconnected_Icc.image _ (hc_cont r).continuousOn) ?_ ?_ ?_ ⟨0, m0, rfl⟩ p0 _ ⟨θ, hθ, rfl⟩
    · rintro _ ⟨θ, hθ, rfl⟩; exact hFa θ (hs1 θ hθ)
    · rintro _ ⟨θ, hθ, rfl⟩; exact hD1 θ hθ
    · rintro _ ⟨θ, hθ, rfl⟩; exact hreg θ (hs1 θ hθ)
  have p2 : ∀ᶠ z in 𝓝 (hc x₀ j r (Real.pi / 2)), rt cs χ (Real.pi / 4) (fun u => G (L2 u)) (rm N (F z)) = oz cs d₀ z := by
    have q0 := hs1 _ m1
    filter_upwards [p1 _ m1, (cF _ q0).eventually (Dm_open.mem_nhds (hD1 _ m1)), (cF _ q0).eventually (cim.continuousAt.eventually (gt_mem_nhds i1)),
      (cN _ q0).eventually (Dm_open.mem_nhds (hD2 _ m1')), (cN _ q0).eventually (cim.continuousAt.eventually (lt_mem_nhds i1'))] with z a1 a2 a3 a4 a5
    rw [← a1]
    show tn cs χ _ (G (L2 (e4 • rm N (F z)))) = tn cs χ _ (G (L1 (e4 • F z)))
    rw [← rm_smul, G_pos hM hf' s₁ hG a4 a5, G_neg hM hf s₁ hG a2 a3]
  have p3 : ∀ θ ∈ Set.Icc (Real.pi / 2) Real.pi, ∀ᶠ z in 𝓝 (hc x₀ j r θ), rt cs χ (Real.pi / 4) (fun u => G (L2 u)) (rm N (F z)) = oz cs d₀ z := fun θ hθ => by
    refine cont_z hM o2 f2 (f := fun z => rm N (F z)) (K := hc x₀ j r '' Set.Icc (Real.pi / 2) Real.pi) (isPreconnected_Icc.image _ (hc_cont r).continuousOn) ?_ ?_ ?_ ⟨_, m1', rfl⟩ p2 _ ⟨θ, hθ, rfl⟩
    · rintro _ ⟨θ, hθ, rfl⟩; exact (rm_an N _).comp (hFa θ (hs2 θ hθ))
    · rintro _ ⟨θ, hθ, rfl⟩; show e4 • rm N (F (hc x₀ j r θ)) ∈ Dm χ c' O j; rw [← rm_smul]; exact hD2 θ hθ
    · rintro _ ⟨θ, hθ, rfl⟩; exact hreg θ (hs2 θ hθ)
  have qπ := hs2 _ m2
  have p4 : ∀ᶠ z in 𝓝 (hc x₀ j r Real.pi), rt cs χ (Real.pi / 4) (Γ O) (rm N' (rm N (F z))) = oz cs d₀ z := by
    filter_upwards [p3 _ m2, (cN _ qπ).eventually (Dm_open.mem_nhds (hD2 _ m2)), (cN _ qπ).eventually (cim.continuousAt.eventually (gt_mem_nhds i2'))] with z a1 a2 a3
    rw [← a1]
    show tn cs χ _ (Γ O (e4 • rm N' (rm N (F z)))) = tn cs χ _ (G (L2 (e4 • rm N (F z))))
    rw [← rm_smul, ← rm_smul, G_neg hM hf' s₁ hG a2 a3]
  have p5 : ∀ᶠ y in 𝓝 (zt x₀ j (r : ℂ)), rt cs χ (Real.pi / 4) (Γ O) (sh δ j (QQ χ s p y)) = oz cs d₀ y := by
    rw [zπ, ← hrefl] at p4
    filter_upwards [hFπ, (wC cs (cs.simple j)).continuous.continuousAt.eventually p4] with y a1 a2
    rw [← hδe y, ← a1, a2]
    have e1 : (vcH cs).symm (wC cs (cs.simple j) y) = cs.simple j • (vcH cs).symm y := by
      rw [Homeomorph.symm_apply_eq]
      conv_lhs => rw [← (vcH cs).apply_symm_apply y]
      exact CLHREAL.wC_vc cs _ _
    unfold oz; rw [e1, CLSHEET.ocx_smul]
  have eF : F (hc x₀ j r Real.pi) = QQ χ s g (zt x₀ j r) := by rw [zπ, ← hrefl]; exact hFπ.self_of_nhds
  have eF0 : F (hc x₀ j r 0) = QQ χ s p (zt x₀ j r) := by rw [z0]; exact hF0.self_of_nhds
  have hh1 : e4 • QQ χ s p (zt x₀ j r) ∈ HP B := by rw [← eF0]; exact Dm_im (hD1 0 m0) i0
  have hh3' : rm N' (rm N (e4 • F (hc x₀ j r Real.pi))) ∈ HP B := flip_im hM hf' (hD2 _ m2) i2'
  have eh : rm N' (rm N (e4 • F (hc x₀ j r Real.pi))) = e4 • sh δ j (QQ χ s p (zt x₀ j r)) := by rw [rm_smul, rm_smul, eF, hδe]
  refine ⟨x₀, r, δ, hw, hρr, hδ, p5, hh1, eh ▸ hh3', fun θ => if θ ≤ Real.pi / 2 then L1 (e4 • F (hc x₀ j r θ)) else L2 (rm N (e4 • F (hc x₀ j r θ))), ?_, fun θ hθ => ?_, ?_, ?_⟩
  · have hz : ∀ θ ∈ Set.Icc 0 Real.pi, ContinuousAt (fun θ => e4 • F (hc x₀ j r θ)) θ := fun θ hθ => ContinuousAt.comp (g := fun z => e4 • F z) (cF θ hθ) (hc_cont r).continuousAt
    refine ContinuousOn.if (fun θ hθ => ?_) ?_ ?_
    · have e1 : θ = Real.pi / 2 := frontier_le_subset_eq continuous_id continuous_const hθ.2
      subst e1
      show LaS hM hf s₁ _ = LaS hM hf' s₁ _
      have h7 := flip_im hM hf (hD1 _ m1) i1
      rw [LaS_neg hM hf s₁ (hD1 _ m1) i1 h7, LaS_pos hM hf' s₁ (hD2 _ m1') i1' h7]
    · intro θ hθ
      have h8 : θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨hθ.1.1, (closure_minimal (Set.Subset.refl _) (isClosed_le continuous_id continuous_const) hθ.2 : θ ∈ {a : ℝ | a ≤ Real.pi / 2})⟩
      have h9 := (LaS_cont hM hf s₁).continuousAt (Dm_open.mem_nhds (hD1 θ h8))
      exact (ContinuousAt.comp (g := LaS hM hf s₁) (f := fun θ => e4 • F (hc x₀ j r θ)) h9 (hz θ hθ.1)).continuousWithinAt
    · intro θ hθ
      have h8 : θ ∈ Set.Icc (Real.pi / 2) Real.pi := ⟨(closure_minimal (show {a : ℝ | ¬a ≤ Real.pi / 2} ⊆ {a : ℝ | Real.pi / 2 ≤ a} from fun a h => (not_le.1 h).le) (isClosed_le continuous_const continuous_id) hθ.2 : θ ∈ {a : ℝ | Real.pi / 2 ≤ a}), hθ.1.2⟩
      have h9 := (LaS_cont hM hf' s₁).continuousAt (Dm_open.mem_nhds (hD2 θ h8))
      exact (ContinuousAt.comp (g := LaS hM hf' s₁) (f := fun θ => rm N (e4 • F (hc x₀ j r θ))) h9 (ContinuousAt.comp (g := rm N) (f := fun θ => e4 • F (hc x₀ j r θ)) (rm_cont N).continuousAt (hz θ hθ.1))).continuousWithinAt
  · show tn cs χ _ (G (ite _ _ _)) = _
    by_cases h : θ ≤ Real.pi / 2
    · rw [ite_eq_left h]; exact (p1 θ ⟨hθ.1, h⟩).self_of_nhds
    · rw [ite_eq_right h, rm_smul]; exact (p3 θ ⟨(not_le.1 h).le, hθ.2⟩).self_of_nhds
  · show ite _ _ _ = _
    rw [ite_eq_left (by linarith : (0 : ℝ) ≤ Real.pi / 2)]
    show LaS hM hf s₁ _ = _
    rw [LaS_pos hM hf s₁ (hD1 0 m0) i0 (Dm_im (hD1 0 m0) i0)]
    exact pt_congr hM hO _ (by rw [eF0])
  · show ite _ _ _ = _
    rw [ite_eq_right (by linarith : ¬Real.pi ≤ Real.pi / 2)]
    show LaS hM hf' s₁ _ = _
    rw [LaS_neg hM hf' s₁ (hD2 _ m2) i2' hh3']
    exact pt_congr hM hO _ eh

end Path

end CLCROSS

end

section

open Topology Filter

namespace CLCROSS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLSHEET

open REDUCE (HP TFrame HP_open Gm_vec)

open ONECLUSTER (Tube wq wqH tube_CS)

open COVERTUBE (pt_wq pt_mem G_pt IsTube0 OneFibre)

open CLMAXI (rv rv_emb ev_iff)

open CLHREAL (EB IsWall IsRho zt wC TD IsTurn PR)

open CLHREAL.Ray (HD arc)

open FANCHAR (Lists)

section Sh

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the shear as a linear equivalence -/
noncomputable def shE (δ : B → ℝ) (j : B) (hδ : δ j = 0) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) where
  toFun := sh δ j
  map_add' u v := funext fun i => by show u i + v i + (δ i : ℂ) * (u j + v j) = (u i + (δ i : ℂ) * u j) + (v i + (δ i : ℂ) * v j); ring
  map_smul' c u := funext fun i => by show c * u i + (δ i : ℂ) * (c * u j) = c * (u i + (δ i : ℂ) * u j); ring
  invFun := sh (fun i => -δ i) j
  left_inv u := funext fun i => by
    show (u i + (δ i : ℂ) * u j) + ((-δ i : ℝ) : ℂ) * (u j + (δ j : ℂ) * u j) = u i
    rw [hδ]; push_cast; ring
  right_inv u := funext fun i => by
    show (u i + ((-δ i : ℝ) : ℂ) * u j) + (δ i : ℂ) * (u j + ((-δ j : ℝ) : ℂ) * u j) = u i
    rw [hδ]; push_cast; ring

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p) {s : B → ℝ} (hs : ∀ j, 0 < s j)

include hM hω hp hs

/-- `Q` at the real points of the closed chamber -/
theorem QQ_real {x : B → ℝ} (hx : x ∈ cCh M) (i : B) : QQ χ s p (re2c x) i = kc χ i * ((s i * PP p x i : ℝ) : ℂ) := by
  show kc χ i * ((s i : ℂ) * p i (re2c x)) = _
  rw [edge_real cs hM hω hp hx]; push_cast; ring

theorem QQ_HP {x : B → ℝ} (hx : x ∈ oCh M) : e4 • QQ χ s p (re2c x) ∈ HP B := by
  have := QQ_ray' hM hω hp hs hx (t := 0) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rwa [tp_zero hM hω hp hs] at this

/-- **THE SHEAR IS TRIVIAL.** If `Γ(Q(z)) = [z]` over the real chamber and `Γ(Q + Q_j δ) = [z]` near one real point, then `δ = 0`: else the map `Γ` has a limit at a point of another wall. -/
theorem shear_zero {Γ₀ : (B → ℂ) → Orb cs} {d : Orb cs} (hF : FlatOn cs χ Γ₀ (HP B)) (hb : ∀ x ∈ oCh M, ∀ᶠ z in 𝓝 (re2c x), rt cs χ (Real.pi / 4) Γ₀ (QQ χ s p z) = oz cs d z) {δ : B → ℝ} {j : B} (hδ : δ j = 0) {x₁ : B → ℝ} (hx₁ : x₁ ∈ oCh M)
    (h3 : e4 • sh δ j (QQ χ s p (re2c x₁)) ∈ HP B) (h : ∀ᶠ y in 𝓝 (re2c x₁), rt cs χ (Real.pi / 4) Γ₀ (sh δ j (QQ χ s p y)) = oz cs d y) : δ = 0 := by
  set T := rt cs χ (Real.pi / 4) Γ₀ with hT
  let N : Set (B → ℂ) := {w | e4 • w ∈ HP B}
  have oN : IsOpen N := pre_open HP_open (sE B (Real.pi / 4))
  have cN : Convex ℝ N := pre_convex HP_convex (sE B (Real.pi / 4))
  have fT : FlatOn cs χ T N := rt_flat hF (Real.pi / 4)
  have hreg : ∀ x ∈ oCh M, re2c x ∈ RegZ cs := fun x hx => regZ_of (tube_reg cs hM χ (re2c_tube.2 hx))
  have key : ∀ w, w ∈ N → sh δ j w ∈ N → T w = T (sh δ j w) := fun w hw hw' => by
    have a1 := to_w (Γ' := fun w => T (sh δ j w)) oN fT (hreg _ hx₁) (QQ_HP hM hω hp hs hx₁) (QQ_an hM hω hp hs (re2c_tube.2 hx₁)).continuousAt (hb _ hx₁) h
    have f2 : FlatOn cs χ (fun w => T (sh δ j w)) (shE δ j hδ ⁻¹' N) := lin_flat fT (shE δ j hδ)
    exact FlatOn.uniq hM (oN.inter (pre_open oN (shE δ j hδ))) (cN.inter (pre_convex cN (shE δ j hδ))).isPreconnected (fT.mono Set.inter_subset_left) (f2.mono Set.inter_subset_right) ⟨QQ_HP hM hω hp hs hx₁, h3⟩ a1 ⟨hw, hw'⟩
  by_contra hne
  obtain ⟨e, he⟩ := Function.ne_iff.1 hne
  obtain ⟨δ', hj, he', key'⟩ : ∃ δ' : B → ℝ, δ' j = 0 ∧ 0 < δ' e ∧ ∀ w, w ∈ N → sh δ' j w ∈ N → T w = T (sh δ' j w) := by
    rcases lt_or_gt_of_ne he with h1 | h1
    · refine ⟨fun i => -δ i, by show -δ j = 0; rw [hδ, neg_zero], neg_pos.2 h1, fun w hw hw' => ?_⟩
      have e1 : sh δ j (sh (fun i => -δ i) j w) = w := (shE δ j hδ).right_inv w
      have := key _ hw' (by rw [e1]; exact hw)
      rw [e1] at this; exact this.symm
    · exact ⟨δ, hδ, h1, key⟩
  have hej : e ≠ j := fun h1 => by rw [h1, hj] at he'; exact lt_irrefl _ he'
  obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ i, 0 < s i + δ' i * (s j * η) := by
    have a1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, 0 < s i + δ' i * (s j * η) := eventually_all.2 fun i => by
      have h4 : Continuous fun η : ℝ => s i + δ' i * (s j * η) := by fun_prop
      have h5 := h4.tendsto 0
      simp only [mul_zero, add_zero] at h5
      exact nhdsWithin_le_nhds (h5.eventually (lt_mem_nhds (hs i)))
    have a2 : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
    obtain ⟨η, h4, h5⟩ := (a2.and a1).exists
    exact ⟨η, h4, h5⟩
  let y : B → ℝ := fun i => if i = e then 0 else if i = j then η else 1
  have ye : y e = 0 := ite_eq_left rfl
  have yj : y j = η := (ite_eq_right hej.symm).trans (ite_eq_left rfl)
  have y0 : ∀ i, 0 ≤ y i := fun i => by simp only [y]; split_ifs <;> linarith
  have ypos : ∀ i, 0 < s i * y i + δ' i * (s j * y j) := fun i => by
    rw [yj]
    by_cases h1 : i = e
    · rw [h1, ye]; have := mul_pos he' (mul_pos (hs j) hη0); linarith
    · by_cases h2 : i = j
      · rw [h2, yj, hj]; have := mul_pos (hs j) hη0; linarith
      · have : y i = 1 := (ite_eq_right h1).trans (ite_eq_right h2)
        rw [this, mul_one]; exact hη i
  obtain ⟨x₂, hx₂, hPx⟩ := PP_onto cs hM hω hp y0
  let xe : ℝ → B → ℝ := fun t => x₂ + t • x₁
  have hxe : ∀ t, 0 < t → xe t ∈ oCh M := fun t ht i => by
    show 0 < prR M (simpleRoot i) (x₂ + t • x₁)
    rw [map_add, map_smul, smul_eq_mul]; have := mul_pos ht (hx₁ i); have := hx₂ i; linarith
  have tpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have t0 : Tendsto xe (𝓝[>] 0) (𝓝[cCh M] x₂) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, tpos.mono fun t ht i => (hxe t ht i).le⟩
    have h4 : Continuous xe := continuous_const.add (continuous_id.smul continuous_const)
    have h5 := h4.tendsto 0
    simp only [xe, zero_smul, add_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto (fun t => PP p (xe t)) (𝓝[>] 0) (𝓝 y) := by
    rw [← hPx]; exact (PP_cont cs hM hω hp x₂ hx₂).tendsto.comp t0
  let w₀ : B → ℂ := fun i => kc χ i * ((s i * y i : ℝ) : ℂ)
  have t2 : Tendsto (fun t => QQ χ s p (re2c (xe t))) (𝓝[>] 0) (𝓝 w₀) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h4 : Tendsto (fun t => kc χ i * ((s i * PP p (xe t) i : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (w₀ i)) :=
      ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.1 t1 i).const_mul (s i))).const_mul (kc χ i)
    exact h4.congr' (tpos.mono fun t ht => (QQ_real hM hω hp hs (fun i => (hxe t ht i).le) i).symm)
  have t3 : Tendsto (fun t => sh δ' j (QQ χ s p (re2c (xe t)))) (𝓝[>] 0) (𝓝 (sh δ' j w₀)) := ((lin_cont (shE δ' j hj)).tendsto w₀).comp t2
  have hw₀ : sh δ' j w₀ ∈ N := fun i => by
    show 0 < (e4 * (kc χ i * ((s i * y i : ℝ) : ℂ) + (δ' i : ℂ) * (kc χ j * ((s j * y j : ℝ) : ℂ)))).im
    have e1 : e4 * (kc χ i * ((s i * y i : ℝ) : ℂ) + (δ' i : ℂ) * (kc χ j * ((s j * y j : ℝ) : ℂ))) = e4 * (kc χ i * ((s i * y i : ℝ) : ℂ)) + (δ' i : ℂ) * (e4 * (kc χ j * ((s j * y j : ℝ) : ℂ))) := by ring
    have e2 := im_q (χ := χ) i (s i * y i)
    have e3 := im_q (χ := χ) j (s j * y j)
    rw [e1, Complex.add_im, Complex.im_ofReal_mul, show e4 = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) from rfl, e2, e3]
    have h4 := ypos i
    have h5 : √2 / 2 * (s i * y i) + δ' i * (√2 / 2 * (s j * y j)) = √2 / 2 * (s i * y i + δ' i * (s j * y j)) := by ring
    rw [h5]; positivity
  have t4 : Tendsto (fun t => oz cs d (re2c (xe t))) (𝓝[>] 0) (𝓝 (T (sh δ' j w₀))) := by
    refine ((fT.at oN hw₀).tendsto.comp t3).congr' ?_
    filter_upwards [tpos, t3.eventually (oN.mem_nhds hw₀)] with t ht h4
    show T (sh δ' j (QQ χ s p (re2c (xe t)))) = _
    rw [← key' _ (QQ_HP hM hω hp hs (hxe t ht)) h4]
    exact (hb _ (hxe t ht)).self_of_nhds
  obtain ⟨e₀, -⟩ := regZ_ex (hreg _ hx₁)
  have h5 : ∀ t, 0 < t → vc cs (lif cs e₀ (re2c (xe t))).1 = re2c (xe t) := fun t ht => lif_vc cs e₀ (tube_reg cs hM χ (re2c_tube.2 (hxe t ht)))
  have cre : Continuous fun x : B → ℝ => re2c x := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have h6 : (vcH cs).symm (re2c x₂) ∈ Reg cs := by
    refine no_lim (l := 𝓝[>] (0 : ℝ)) (e := fun t => lif cs e₀ (re2c (xe t))) ?_ (t4.congr' ?_)
    · refine ((((vcH cs).symm.continuous.comp cre).tendsto x₂).comp (t0.mono_right nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [tpos] with t ht
      show (vcH cs).symm (re2c (xe t)) = _
      rw [Homeomorph.symm_apply_eq]; exact (h5 t ht).symm
    · filter_upwards [tpos] with t ht
      have h7 := oz_rv (d := d) (lif cs e₀ (re2c (xe t)))
      rwa [show rv cs (lif cs e₀ (re2c (xe t))) = re2c (xe t) from h5 t ht] at h7
  have h7 := pr_ne cs (F16.Glue.simpleRoot_mem_roots cs e) h6
  rw [show vc cs ((vcH cs).symm (re2c x₂)) = re2c x₂ from (vcH cs).apply_symm_apply _, pr_re2c] at h7
  refine h7 ?_
  rw [(PP_sign cs hM hω hp hx₂ e).2.1 (by rw [hPx]; exact ye), Complex.ofReal_zero]

end Sh

section Lifts

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the turn is a homeomorphism of `V_ℂ^reg / W` -/
noncomputable def tnH (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : ℝ) : Orb cs ≃ₜ Orb cs where
  toFun := tn cs χ θ
  invFun := tn cs χ (-θ)
  left_inv := tn_neg θ
  right_inv := tn_neg' θ
  continuous_toFun := tn_cont' θ
  continuous_invFun := tn_cont' (-θ)

theorem ro_pr (u : B →₀ ℝ) (z : B → ℂ) : ro cs u ((vcH cs).symm z) = (pr M u z).re ∧ io cs u ((vcH cs).symm z) = (pr M u z).im := by
  obtain ⟨v, hv⟩ := (toVC cs).surjective ((vcH cs).symm z)
  have h1 : z = vc cs (toVC cs v) := by rw [hv]; exact ((vcH cs).apply_symm_apply z).symm
  rw [← hv, ro_to, io_to, h1, pr_vc]
  constructor <;> simp

theorem symm_real (x : B →₀ ℝ) : (vcH cs).symm (re2c (x : B → ℝ)) = toVC cs (x, 0) := by
  rw [Homeomorph.symm_apply_eq]
  show _ = vc cs (toVC cs (x, 0))
  rw [CLHREAL.ptt_vc]; funext i; simp [CLHREAL.ptt, re2c, cv]

theorem symm_act (g : W) (z : B → ℂ) : (vcH cs).symm (wC cs g z) = g • (vcH cs).symm z := by
  rw [Homeomorph.symm_apply_eq]
  conv_lhs => rw [← (vcH cs).apply_symm_apply z]
  exact CLHREAL.wC_vc cs _ _

variable (hM : IsIrreducible M)

open Classical in
/-- the point of the tube of `c`, with a dummy value outside the coordinates of the tube -/
noncomputable def ptT {c : B → B →₀ ℝ} (hc : Lists χ c) (s₁ : CS χ) (w : B → ℂ) : CS χ := if h : w ∈ HP B then COVERTUBE.pt hM hc h else s₁

theorem ptT_eq {c : B → B →₀ ℝ} (hc : Lists χ c) (s₁ : CS χ) {w : B → ℂ} (h : w ∈ HP B) : ptT hM hc s₁ w = COVERTUBE.pt hM hc h := dite_eq_left h

theorem ptT_cont {c : B → B →₀ ℝ} (hc : Lists χ c) (s₁ : CS χ) : ContinuousOn (ptT hM hc s₁) (HP B) :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 ((wqH cs χ hM hc).symm.continuous.continuousOn.congr fun w hw => by
    show (ptT hM hc s₁ w).1 = _; rw [ptT_eq hM hc s₁ hw]; rfl)

variable {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs} {G : CS χ → Orb cs} {d₀ : Orb cs}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {s : B → ℝ} {dd : B → B → ℝ}

include hM

/-- **ONE SHEET.** With tube maps that glue to a covering `G`, and with `Γ_O(Q(z)) = [z]` (turned by `π/4`) over the real chamber, all half turns are closed in `S`, so `G` is one to one. -/
theorem one_sheet (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (E : EB cs χ ω p q) (D : TD cs χ p dd) (hs : ∀ j, 0 < s j)
    (hcov : IsCoveringMap G) (hG : ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1))
    (hfl : ∀ c, Lists χ c → FlatOn cs χ (Γ c) (HP B)) (hwl : ∀ c c' k, IsFlipAt χ c c' k → Glue χ c c' k (Γ c) (Γ c'))
    (hb : ∀ x ∈ oCh M, ∀ᶠ z in 𝓝 (re2c x), rt cs χ (Real.pi / 4) (Γ O) (QQ χ s p z) = oz cs d₀ z) : Function.Injective G := by
  have : PreconnectedSpace (CS χ) := (CLMAXI.orb_top hM χ).2.1
  have hO := lists_O cs χ
  have pi0 := Real.pi_pos
  let P : CS χ → Orb cs := fun u => tn cs χ (-(Real.pi / 4)) (G u)
  have hP : IsCoveringMap P := hcov.homeomorph_comp (tnH cs χ (-(Real.pi / 4)))
  obtain ⟨x, hx1⟩ := CLHREAL.rho_ex cs
  have hx : IsCh M x := fun i => by rw [hx1]; exact one_pos
  have hxo : (x : B → ℝ) ∈ oCh M := fun i => by rw [prR_coe]; exact hx i
  have hxC := base_CT (cs := cs) hx
  let s₁ : CS χ := COVERTUBE.pt hM hO (QQ_HP hM hω hp hs hxo)
  let L : (B → ℝ) → CS χ := fun y => ptT hM hO s₁ (e4 • QQ χ s p (re2c y))
  have hL : ∀ y ∈ oCh M, P (L y) = ocx cs d₀ ((vcH cs).symm (re2c y)) := fun y hy => by
    show tn cs χ _ (G (ptT hM hO s₁ _)) = _
    rw [ptT_eq hM hO s₁ (QQ_HP hM hω hp hs hy), G_pt hM hG hO]
    exact (hb y hy).self_of_nhds
  have hLc : ContinuousOn L (oCh M) := fun y hy => by
    have c1 : Continuous fun x : B → ℝ => re2c x := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
    have c2 : ContinuousAt (fun y : B → ℝ => e4 • QQ χ s p (re2c y)) y := (continuous_const_smul e4).continuousAt.comp (ContinuousAt.comp (g := QQ χ s p) (f := fun y : B → ℝ => re2c y) (QQ_an hM hω hp hs (re2c_tube.2 hy)).continuousAt c1.continuousAt)
    exact (ContinuousAt.comp (g := ptT hM hO s₁) (f := fun y : B → ℝ => e4 • QQ χ s p (re2c y)) ((ptT_cont hM hO s₁).continuousAt (HP_open.mem_nhds (QQ_HP hM hω hp hs hy))) c2).continuousWithinAt
  have hs₁ : P s₁ = ocx cs d₀ (toVC cs (x, 0)) := by
    have := hL x hxo
    rw [symm_real] at this
    rw [← this]; show P s₁ = P (ptT hM hO s₁ _); rw [ptT_eq hM hO s₁ (QQ_HP hM hω hp hs hxo)]
  obtain ⟨σ₀, h0, h0'⟩ := Lft.ex hP (CT_open cs) ((CT_convex cs).starConvex hxC) (CT_reg cs) hxC hs₁
  have hCT : ∀ z ∈ tube M, (vcH cs).symm z ∈ CT cs := fun z hz i => by rw [(ro_pr _ z).1]; exact hz i
  have hreal : ∀ y ∈ oCh M, σ₀ ((vcH cs).symm (re2c y)) = L y := by
    have c1 : Continuous fun x : B → ℝ => (vcH cs).symm (re2c x) := (vcH cs).symm.continuous.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
    refine hP.eqOn_of_comp_eqOn oCh_convex.isPreconnected (h0.1.comp c1.continuousOn fun y hy => hCT _ (re2c_tube.2 hy)) hLc (fun y hy => ?_) hxo ?_
    · show P (σ₀ _) = P (L y)
      rw [h0.2 _ (hCT _ (re2c_tube.2 hy)), hL y hy]
    · show σ₀ ((vcH cs).symm (re2c x)) = L x
      rw [symm_real, h0']; exact (ptT_eq hM hO s₁ (QQ_HP hM hω hp hs hxo)).symm
  have hHL : HL cs d₀ P σ₀ := fun j => by
    obtain ⟨x₀, r, δ, hw, hρ, hδ, h3, h4, h5, l, l1, l2, l3, l4⟩ := half_turn hM h2 hω E D hs hcov.continuous hG hfl hwl hb hO j
    have hr0 := hρ.pos
    have hxr := CLHREAL.slice_oCh cs (ex_model cs).choose_spec hw hρ hr0 le_rfl
    have er : zt x₀ j (r : ℂ) = re2c ((x₀ + r • simpleRoot j : B →₀ ℝ) : B → ℝ) := CLHREAL.zt_real r
    have hδ0 : δ = 0 := by
      rw [er] at h3 h5
      exact shear_zero hM hω hp hs (hfl O hO) hb hδ hxr h5 h3
    have esh : sh δ j (QQ χ s p (zt x₀ j r)) = QQ χ s p (zt x₀ j r) := funext fun i => by
      show _ + (δ i : ℂ) * _ = _; rw [hδ0]; simp
    have hll : l Real.pi = l 0 := by rw [l3, l4]; exact pt_congr hM hO _ (by rw [esh])
    obtain ⟨c, hcO, hstar⟩ := Om_star cs hx j
    obtain ⟨θ, t1, t2⟩ := Lft.ex hP (Om_open cs j) hstar (Om_reg cs j) (CT_Om cs j hxC) hs₁
    have t3 := (t1.mono (CT_Om cs j)).uniq hP (CT_convex cs).isPreconnected h0 hxC (t2.trans h0'.symm)
    have hz1 : zt x₀ j (r : ℂ) ∈ tube M := by rw [er]; exact re2c_tube.2 hxr
    have hOm : ∀ a ∈ Set.Icc 0 Real.pi, (vcH cs).symm (hc x₀ j r a) ∈ Om cs j := fun a ha => by
      have ht := CLHREAL.Ray.arc_mem (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) hr0 (le_refl r) ha
      refine ⟨fun u hu hne => ?_, ?_⟩
      · rw [(ro_pr _ _).1]
        have hb' : u ∈ PR cs := (CLHREAL.mem_PR cs).2 hu
        exact lt_of_lt_of_le (half_pos (CLHREAL.wall_pos cs hw hb' hne)) (CLHREAL.re_low cs hw hρ ht.2.1 hb' hne)
      · rw [(ro_pr _ _).1, (ro_pr _ _).2, show pr M (simpleRoot j) (hc x₀ j r a) = arc 1 r a from CLHREAL.pr_zt_self hw _]
        by_contra hcon
        push Not at hcon
        have h6 := ht.2.2
        rw [one_mul] at h6
        exact CLHREAL.Ray.HD_ne ht (Complex.ext hcon.1 (le_antisymm hcon.2 h6))
    have z0 : hc x₀ j r 0 = zt x₀ j r := by unfold hc; rw [CLHREAL.Ray.arc_zero]
    have zπ : hc x₀ j r Real.pi = zt x₀ j (-(r : ℂ)) := by unfold hc; rw [CLHREAL.Ray.arc_pi (Or.inl rfl)]
    have e0 : σ₀ ((vcH cs).symm (zt x₀ j r)) = l 0 := by
      rw [er, hreal _ hxr, l3]
      show ptT hM hO s₁ _ = _
      rw [ptT_eq hM hO s₁ (QQ_HP hM hω hp hs hxr)]
      exact pt_congr hM hO _ (by rw [er])
    have t4 : Set.EqOn (fun a => θ ((vcH cs).symm (hc x₀ j r a))) l (Set.Icc 0 Real.pi) := by
      refine hP.eqOn_of_comp_eqOn isPreconnected_Icc (t1.1.comp ((vcH cs).symm.continuous.comp (hc_cont r)).continuousOn hOm) l1 (fun a ha => ?_) (⟨le_rfl, pi0.le⟩ : (0 : ℝ) ∈ Set.Icc 0 Real.pi) ?_
      · show P (θ _) = P (l a)
        rw [t1.2 _ (hOm a ha)]; exact (l2 a ha).symm
      · show θ ((vcH cs).symm (hc x₀ j r 0)) = l 0
        rw [z0, t3 _ (hCT _ hz1), e0]
    have t5 : θ ((vcH cs).symm (hc x₀ j r Real.pi)) = l Real.pi := t4 ⟨pi0.le, le_rfl⟩
    have e3 : cs.simple j • (vcH cs).symm (hc x₀ j r Real.pi) = (vcH cs).symm (zt x₀ j r) := by
      rw [← symm_act, zπ, CLHREAL.zt_refl cs hw, neg_neg]
    refine ⟨θ, t1, t3, ?_⟩
    have b1 : Lft d₀ P {y | cs.simple j • y ∈ CT cs} fun y => σ₀ (cs.simple j • y) := h0.tr _
    have b2 : Convex ℝ {y : VC cs | cs.simple j • y ∈ CT cs} := (CT_convex cs).linear_preimage (rho cs (cs.simple j))
    refine (t1.mono fun y hy => (side_Om cs hy).1).uniq hP b2.isPreconnected b1 (y := (vcH cs).symm (hc x₀ j r Real.pi)) (by show _ ∈ CT cs; rw [e3]; exact hCT _ hz1) ?_
    show θ _ = σ₀ (cs.simple j • _)
    rw [t5, hll, e3, e0]
  obtain ⟨S, s1, s2, s3⟩ := section_ex hP hx h0 h0' hHL
  let e0 : Reg cs := ⟨toVC cs (x, 0), CT_reg cs hxC⟩
  have h6 : S ∘ P = id := hP.eq_of_comp_eq (s1.comp hP.continuous) continuous_id (funext fun u => s2 (P u)) s₁ (by
    show S (P s₁) = s₁; rw [hs₁, ocx_eq (CT_reg cs hxC)]; exact s3 e0 rfl)
  have h7 : Function.Injective P := Function.LeftInverse.injective (g := S) fun u => congrFun h6 u
  exact fun u v huv => h7 (by show tn cs χ _ (G u) = tn cs χ _ (G v); rw [huv])

/-- **(3): BASE and STEP give the period map** -/
theorem hol_of_base (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) (hs : ∀ j, 0 < s j) {Γ₀ : (B → ℂ) → Orb cs} (h : Base cs χ p s Γ₀) (hBr : Bridge χ Γ₀) : HolForm cs χ := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have hO := lists_O cs χ
  have pi0 := Real.pi_pos
  obtain ⟨q, E⟩ := eb_of hM hω hp
  choose dd d1 d2 d3 using CLHREAL.numbers cs hM h2 hω E
  have D : TD cs χ p dd := ⟨fun s hs j k => d3 j s hs k, d1, (CLHREAL.half_bc cs hM h2 hω E d1 (fun j k => d2 j k) fun s hs j k => d3 j s hs k).1⟩
  obtain ⟨hR, hRe⟩ := CLHREAL.real_form cs hM hω E D
  obtain ⟨hF, t₁, ht₁, x₁, hx₁, e, he, hTF⟩ := h
  have he' : vc cs e.1 = tp cs χ t₁ x₁ := he
  have hw : QQ χ s p (vc cs e.1) ∈ HP B := by rw [he']; exact QQ_ray hM hω hp hs hx₁ ht₁
  have het : vc cs e.1 ∈ tube M := by rw [he']; exact tp_tube cs hM ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩ hx₁
  have hreal : ∀ i, (fun z => QQ χ s p z i) ∈ CLHREAL.RF cs χ p e := fun i => (hRe e het _).2 ⟨Pi.single i (s i), Eventually.of_forall fun z => by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    show kc χ i * ((s i : ℂ) * p i z) = (s i : ℂ) * ((if χ.colour i then 1 else Complex.I) * p i z)
    unfold kc; ring⟩
  obtain ⟨Γ, hT, hΓ⟩ := tube_of_bridge hM hF ⟨_, hw, e, _, hTF, hreal⟩ hBr
  obtain ⟨G, a1, a2, hG⟩ := COVERTUBE.glued hM hT
  have hcov := CLCOVER.cover hM h2 hR a1 a2
  have hB' : Base cs χ p s (Γ O) := ⟨⟨hT.cont O hO, hT.flat O hO⟩, t₁, ht₁, x₁, hx₁, e, he, TFrame.congr hM (fun c hc => ⟨hT.cont c hc, hT.flat c hc⟩) hTF (by filter_upwards [HP_open.mem_nhds hw] with w hw using (hΓ hw).symm)⟩
  have hi : Function.Injective G := one_sheet hM h2 hω hp E D hs hcov hG (fun c hc => ⟨hT.cont c hc, hT.flat c hc⟩)
    (fun c c' k hf w hw => hT.wall c c' k hf w hw.1 (by have := hw.2.1; linarith) hw.2.2) (d₀ := oc cs e) fun x hx => base_real hM hω hp hs hB' hx
  exact (COVERTUBE.unitProof_COVERTUBE B W M cs hM h2 χ).2.1.2 ⟨_, Γ, hR, hT, COVERTUBE.inj_one hM a1.1 hG hi⟩

end Lifts

end CLCROSS

end
