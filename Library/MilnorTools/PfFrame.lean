/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SignConst
public import Library.MilnorTools.ShOfNf
public import Library.MilnorTools.OvSimpleIff

@[expose] public section

/-!
# A flat lift over the whole strip for one positive vector

HAND PROOF.
1. `sol_L`, `bv_L`. Let `L` be the linear map from the plane of the dihedral group `I_2(h)` onto the Coxeter plane that is given by a positive eigenvector. A solution of level `m` for `W` gives, after `L`, a solution for `I_2(h)`: the chain rule, and the identity that turns the sum over the positive roots of `W` into the sum over those of `I_2(h)`.
2. `base_L`. So the edge basis `p_j` of `W`, restricted to the plane, is expanded in the edge basis of `I_2(h)`. At the two edges of the sector, `p_j` is positive at the edge of its own colour and `0` at the other. So `p_j` is a positive number `s_j` times the basis function of its colour.
3. `lift_of`. The edge basis has degree `κ`. Let `n(λ)` be a path in the tube with `p(n(λ)) = e^(a(λ)) q(λ)`, `a` continuous. Then `e^(-a/κ) n` is a flat lift of `q`: near each parameter the frame `p`, transported by the scaling, is one fixed frame (`gs_ev`), because two transports with near scalings are equal.
4. `slice_ex`. Let `m` be odd. The theorem of rank two (`unitProof_RK2M`) gives a path in the tube of `I_2(h)` over the strip `|Im σ| < (m+1)π/2` on which the quotient of the two basis functions is `e^σ`. Map it to the space of `W` by `L`; by step 2 the values of `p` are `e^(a) P(s, σ)` with a continuous logarithm `a`, which is real for real `σ`. Step 3 gives the lift, with `v = s`. For real `σ` the scaling is by a positive number, so the point stays in the chamber and the frame is `p`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace SLICEM

open F1 F16 F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP

open CLSTAB hiding vec

open CLRANK2 (R2 order_eq)

open OBEDGE hiding order_ge IsRSol SolEx IntSol toE bridge kpos hT one_c two_c three_c two_e grad_uniq re_ext zero_tube solEx three_complex UNIT_EDGE UNIT_EDGESOL unitProof_EDGE unitProof_EDGESOL

open SOLM (IsSolm)

open BOUNDM (BVm)

open ORTHM (IsEdgeBasism IsFramem)

open HREALM (EBm)

open CLSOL (RR mem_RR one_RR refl_RR neg_RR simple_RR)

open CLHREAL (ptt ptt_surj pr_ptt cv_add cv_smul)

open CLORTH (PP lif lif_vc tube_reg)

open CLRK2HOL (lif_contR)

open CLSLICE (nd IsPv Lr Lc wb_ne nd_col form_L sum_L pr_L Lc_cv Lc_apply pr_Ls tube_L ctube_L three_le pv_ex i2 i2_wb i2_fin i2c i2_R2)

open RK2M (km km_ne hom_tube Sig Sig_open Sig_convex real_Sig log_exS)

open JOINM (IsRLiftm)

open ENDSM (Pm AtP)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Sum

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

/-- **a solution of `W` restricts on the plane to a solution of `I_2(h)`**, at each point of the plane -/
theorem sol_L (ho : χ'.order = χ.order) {f : (B → ℂ) → ℂ} {z₀ : B' → ℂ} (hf : IsSolm cs χ m f (Lc χ ρ w b z₀)) : IsSolm cs' χ' m (fun z => f (Lc χ ρ w b z)) z₀ := by
  classical
  set L := Lc χ ρ w b with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    let A : (B →₀ ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun v => fderiv ℂ f (L z) (cv v)
        map_add' := fun v w => by rw [← map_add, cv_add]
        map_smul' := fun r v => by rw [cv_smul, map_smul]; simp }
    have k1 := CLSOL.pos_sum cs (fun u => (m : ℂ) * (pr M u (L ξ) * pr M u (L η) / pr M u (L z) * fderiv ℂ f (L z) (cv u))) fun u => by
      simp only [CLSOL.pr_neg, CLSOL.cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]
    have k2 := CLSOL.pos_sum cs' (fun u => (m : ℂ) * (pr M' u ξ * pr M' u η / pr M' u z * ((fderiv ℂ f (L z)).comp L) (cv u))) fun u => by
      simp only [CLSOL.pr_neg, CLSOL.cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]
    refine k1.trans (Eq.trans ?_ k2.symm)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    refine (sum_L r hh P A ξ η z).trans (Finset.sum_congr rfl fun u' _ => ?_)
    rw [ContinuousLinearMap.comp_apply, hLd, Lc_cv]; rfl
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2, ho]

end Sum

section Base

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

theorem bv_L (hM : IsIrreducible M) (ho : χ'.order = χ.order) {F : (B → ℂ) → ℂ} (h : BVm cs χ m (tube M) F) : BVm cs' χ' m (tube M') fun z => F (Lc χ ρ w b z) :=
  ⟨fun z hz => sol_L r hh P ho (h.1 _ (tube_L r hh P hz)), h.2.comp (Lc χ ρ w b).continuous.continuousOn fun z hz => ctube_L r hh P hM hz⟩

variable (hm : 1 ≤ m)

include hm

/-- **the base frame of `W` on the plane is the base pair of `I_2(h)`**, with positive factors -/
theorem base_L (hM : IsIrreducible M) (ho : χ'.order = χ.order) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasism cs χ m ω p)
    {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasism cs' χ' m ω' p') :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ z ∈ closure (tube M'), ∀ j, p j (Lc χ ρ w b z) = (s j : ℂ) * p' (nd w b (χ.colour j)) z := by
  have e1 : ∀ i, Lc χ ρ w b (cv (ω' i)) = re2c fun j => Lr χ ρ w b (ω' i) j := fun i => by rw [Lc_cv]; rfl
  have e2 : ∀ i k, prR M (simpleRoot k) (fun j => Lr χ ρ w b (ω' i) j) = if nd w b (χ.colour k) = i then ρ k else 0 := fun i k => by
    have h : gf M' (simpleRoot (nd w b (χ.colour k))) (ω' i) = if nd w b (χ.colour k) = i then 1 else 0 := hω' i _
    rw [prR_coe, form_L r hh P, h]; split_ifs <;> simp
  have e3 : ∀ i, (fun j => Lr χ ρ w b (ω' i) j) ∈ cCh M := fun i k => by rw [e2]; split_ifs; exacts [(P.pos k).le, le_rfl]
  refine ⟨fun j => PP p (fun k => Lr χ ρ w b (ω' (nd w b (χ.colour j))) k) j, fun j => ?_, fun z hz j => ?_⟩
  · have h1 := ORTHM.PP_sign cs hm hM hω hp (e3 (nd w b (χ.colour j))) j
    refine lt_of_le_of_ne h1.1 fun h => ?_
    have h2 := h1.2.1 h.symm
    rw [e2, ite_eq_left rfl] at h2
    exact (P.pos j).ne' h2
  · rw [BOUNDM.expand cs' χ' m hm r.irr hω' hp'.1 hp'.2 (bv_L r hh P hM ho (hp.1 j)) z hz, Finset.sum_eq_single (nd w b (χ.colour j)) (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [e1, ORTHM.edge_real cs hm hM hω hp (e3 _)]
    · have h1 : PP p (fun k => Lr χ ρ w b (ω' i) k) j = 0 := (ORTHM.PP_sign cs hm hM hω hp (e3 i) j).2.2 (by rw [e2, ite_eq_right (Ne.symm hi)])
      show p j (Lc χ ρ w b (cv (ω' i))) * _ = 0
      rw [e1, ORTHM.edge_real cs hm hM hω hp (e3 _), h1]; simp

end Base

section Scale

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ}

/-- the edge basis as one map -/
def pf (p : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j => p j z

/-- the edge basis is a frame on the tube -/
theorem pf_frame (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) {e : Reg cs} (he : vc cs e.1 ∈ tube M) : IsFramem cs χ m (pf p) e := by
  refine ⟨fun j => (hp.1 j).1 _ he, ?_⟩
  obtain ⟨E, hE⟩ := BOUNDM.frame_tube cs χ m hM hp.1 (fun F hF => ⟨fun i => F (cv (ω i)), BOUNDM.expand cs χ m hm hM hω hp.1 hp.2 hF⟩) he
  exact ⟨E, hE⟩

/-- the frame `p`, transported by the scaling `e^(a/κ)` -/
noncomputable def gs (χ : Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) (a : ℂ) (z : B → ℂ) : B → ℂ := Complex.exp (-a) • pf p (Complex.exp (a / km χ m) • z)

variable (hp : IsEdgeBasism cs χ m ω p)

include hp in
/-- homogeneity of the frame `p` in the tube -/
theorem pf_hom {z : B → ℂ} {s : ℂ} (hz : z ∈ tube M) (hz' : Complex.exp s • z ∈ tube M) (hs : |s.im| < Real.pi) :
    pf p (Complex.exp s • z) = Complex.exp (km χ m * s) • pf p z := by
  funext j
  show p j (Complex.exp s • z) = Complex.exp (km χ m * s) * p j z
  exact hom_tube (hp.1 j).1 hz hz' hs

include hp in
/-- two transported frames with near scalings are equal near each point -/
theorem gs_ev {a a' : ℂ} {z : B → ℂ} (h1 : Complex.exp (a / km χ m) • z ∈ tube M) (h2 : Complex.exp (a' / km χ m) • z ∈ tube M) (hs : |((a' - a) / km χ m).im| < Real.pi) : gs χ m p a' =ᶠ[𝓝 z] gs χ m p a := by
  have hc : ∀ c : ℂ, Tendsto (fun y : B → ℂ => Complex.exp c • y) (𝓝 z) (𝓝 (Complex.exp c • z)) := fun c => (continuous_const_smul (Complex.exp c)).tendsto z
  filter_upwards [(hc _).eventually ((OBEDGE.isOpen_tube (M := M)).mem_nhds h1), (hc _).eventually ((OBEDGE.isOpen_tube (M := M)).mem_nhds h2)] with y k1 k2
  have hk := km_ne (χ := χ) (m := m)
  have e1 : Complex.exp (a' / km χ m) • y = Complex.exp ((a' - a) / km χ m) • (Complex.exp (a / km χ m) • y) := by
    rw [smul_smul, ← Complex.exp_add]; congr 2; ring
  unfold gs
  rw [e1] at k2 ⊢
  rw [pf_hom hp k1 k2 hs, smul_smul, ← Complex.exp_add]
  congr 2
  rw [mul_div_cancel₀ _ hk]; ring

variable (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω)

include hp hm hM hω

/-- the transported frame is a frame -/
theorem gs_frame (e₀ : Reg cs) {a : ℂ} {z : B → ℂ} (hz : z ∈ LINEZ.RegC cs) (h1 : Complex.exp (a / km χ m) • z ∈ tube M) : IsFramem cs χ m (gs χ m p a) (lif cs e₀ z) := by
  have h2 := lif_vc cs e₀ (tube_reg cs hM χ h1)
  exact ENDSM.frame_scale (g := pf p) (e := lif cs e₀ z) (e₁ := lif cs e₀ (Complex.exp (a / km χ m) • z)) (s := a / km χ m)
    (by rw [lif_vc cs e₀ hz, h2]) (pf_frame hm hM hω hp (by rw [h2]; exact h1)) (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (-a)) (Complex.exp_ne_zero _))

/-- **a lift from a path in the tube with a continuous logarithm**: if `n(λ)` is in the tube and `p(n(λ)) = e^(a(λ)) q(λ)` with a continuous `a`, then `e^(-a/κ) n` is a flat lift of `q` -/
theorem lift_of (e₀ : Reg cs) {S : Set ℂ} (hS : IsOpen S) {n : ℂ → B → ℂ} {a : ℂ → ℂ} {q : ℂ → B → ℂ} (hn : ContinuousOn n S) (ha : ContinuousOn a S) (ht : ∀ l ∈ S, n l ∈ tube M)
    (hq : ∀ l ∈ S, pf p (n l) = Complex.exp (a l) • q l) :
    IsRLiftm cs χ m q S (fun l => lif cs e₀ (Complex.exp (-(a l / km χ m)) • n l)) fun l => fderiv ℂ (gs χ m p (a l)) (Complex.exp (-(a l / km χ m)) • n l) := by
  have hk := km_ne (χ := χ) (m := m)
  have hr : ∀ l ∈ S, Complex.exp (-(a l / km χ m)) • n l ∈ LINEZ.RegC cs := fun l hl => CLRK2HOL.reg_smul (Complex.exp_ne_zero _) (tube_reg cs hM χ (ht l hl))
  have hb : ∀ l, Complex.exp (a l / km χ m) • Complex.exp (-(a l / km χ m)) • n l = n l := fun l => by
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  intro l₀ h0
  have cm := hn.continuousAt (hS.mem_nhds h0)
  have ca := ha.continuousAt (hS.mem_nhds h0)
  have cx : ContinuousAt (fun l => Complex.exp (-(a l / km χ m)) • n l) l₀ := (Complex.continuous_exp.continuousAt.comp (ca.div_const _).neg).smul cm
  refine ⟨(ContinuousAt.comp (f := fun l => Complex.exp (-(a l / km χ m)) • n l) (g := lif cs e₀) (lif_contR e₀ (hr l₀ h0)) cx).continuousWithinAt, gs χ m p (a l₀),
    gs_frame hp hm hM hω e₀ (hr l₀ h0) (by rw [hb]; exact ht l₀ h0), ?_⟩
  have e4 : ∀ᶠ l in 𝓝 l₀, Complex.exp (a l₀ / km χ m) • Complex.exp (-(a l / km χ m)) • n l ∈ tube M := by
    have h1 : ContinuousAt (fun l => Complex.exp (a l₀ / km χ m) • Complex.exp (-(a l / km χ m)) • n l) l₀ :=
      ContinuousAt.comp (g := fun y : B → ℂ => Complex.exp (a l₀ / km χ m) • y) (f := fun l => Complex.exp (-(a l / km χ m)) • n l) (continuous_const_smul _).continuousAt cx
    refine h1.eventually ((OBEDGE.isOpen_tube (M := M)).mem_nhds ?_)
    show Complex.exp (a l₀ / km χ m) • Complex.exp (-(a l₀ / km χ m)) • n l₀ ∈ _
    rw [hb]; exact ht l₀ h0
  have e3 : ∀ᶠ l in 𝓝 l₀, |((a l₀ - a l) / km χ m).im| < Real.pi := by
    have h1 : ContinuousAt (fun l => |((a l₀ - a l) / km χ m).im|) l₀ := (Complex.continuous_im.continuousAt.comp ((continuousAt_const.sub ca).div_const _)).abs
    refine h1.eventually (gt_mem_nhds ?_)
    show |((a l₀ - a l₀) / km χ m).im| < Real.pi
    rw [sub_self, zero_div]; simpa using Real.pi_pos
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hS.mem_nhds h0), mem_nhdsWithin_of_mem_nhds e3, mem_nhdsWithin_of_mem_nhds e4] with l hl k3 k4
  have hev := gs_ev hp (z := Complex.exp (-(a l / km χ m)) • n l) (a := a l) (a' := a l₀) (by rw [hb]; exact ht l hl) k4 k3
  rw [lif_vc cs e₀ (hr l hl)]
  refine ⟨?_, hev.fderiv_eq⟩
  rw [hev.self_of_nhds]
  unfold gs
  rw [hb, hq l hl, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

omit hm hM hω in
/-- at a real scaling of a real chamber point the frame of the lift is `dp` -/
theorem gs_real {a : ℂ} (ha : a.im = 0) {z : B → ℂ} (hz : z ∈ tube M) : (∃ t : ℝ, -(a / km χ m) = (t : ℂ)) ∧ Complex.exp (-(a / km χ m)) • z ∈ tube M ∧
    fderiv ℂ (gs χ m p a) (Complex.exp (-(a / km χ m)) • z) = fderiv ℂ (pf p) (Complex.exp (-(a / km χ m)) • z) := by
  have hk : km χ m = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by unfold km; push_cast; rfl
  have h1 : a = ((a.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using ha)
  have h2 : ∃ t : ℝ, -(a / km χ m) = (t : ℂ) := ⟨-(a.re / (((m : ℝ) * (χ.order : ℝ) + 2) / 2)), by rw [hk, h1]; push_cast; simp⟩
  refine ⟨h2, ?_⟩
  obtain ⟨t, ht⟩ := h2
  have h3 : Complex.exp (-(a / km χ m)) • z ∈ tube M := fun j => by
    rw [ht, ← Complex.ofReal_exp, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos t) (hz j)
  refine ⟨h3, ?_⟩
  have h4 := gs_ev hp (z := Complex.exp (-(a / km χ m)) • z) (a := 0) (a' := a) (by rw [zero_div, Complex.exp_zero, one_smul]; exact h3)
    (by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]; exact hz) (by
      rw [sub_zero, show a / km χ m = ((-t : ℝ) : ℂ) by push_cast; rw [← ht, neg_neg], Complex.ofReal_im, abs_zero]; exact Real.pi_pos)
  rw [h4.fderiv_eq]
  congr 1
  funext y
  unfold gs
  rw [neg_zero, zero_div, Complex.exp_zero, one_smul, one_smul]

end Scale

/-- **ONE GOOD `v`.** `W` finite irreducible of rank at least 2, `m` odd, `p` the edge basis of level `m`. For one `v > 0` the path `σ ↦ P(v, σ)` (`v_j` for black `j`, `e^σ v_j` for white `j`) has a flat lift `y` over the whole strip `|Im σ| < (m+1)π/2`, with the derivatives `N` of the frames as data;
for real `σ` the point `y(σ)` is the chamber point with the values `P(v, σ)` of `p`, and the frame there is `p`. -/
theorem slice_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs)
    {m : ℕ} (ho : Odd m) {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) :
    ∃ (v : B → ℝ) (y : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLiftm cs χ m (fun s => Pm χ (v, s)) (Sig m) y N ∧
      ∀ s : ℝ, AtP cs χ p v s (y s) ∧ N s = fderiv ℂ (pf p) (vc cs (y s).1) := by
  have hm : 1 ≤ m := ho.pos
  have h3 := three_le cs χ hM h2
  have h1 : χ.order ≠ 1 := by omega
  obtain ⟨ρ, P⟩ := pv_ex cs χ hM h2
  have hf := i2_fin χ.order h1 (by omega)
  obtain ⟨ω', hω'⟩ := F8.exists_isFundamentalWeights (i2 χ.order h1).toCoxeterSystem
  have r : R2 (i2c χ.order h1) false true := i2_R2 χ.order h3
  have hh : i2 χ.order h1 false true = χ.order := i2_wb _ _
  have hor : (i2c χ.order h1).order = χ.order := by rw [order_eq r]; exact hh
  obtain ⟨p', q', E'⟩ := EBm.ex (cs := (i2 χ.order h1).toCoxeterSystem) hm r.irr (i2c χ.order h1) hω'
  have hp' : IsEdgeBasism (i2 χ.order h1).toCoxeterSystem (i2c χ.order h1) m ω' p' := ⟨E'.bv, E'.edge _ hω'⟩
  obtain ⟨ν, n1, n2, n3⟩ := RK2M.unitProof_RK2M Bool _ (i2 χ.order h1) (i2 χ.order h1).toCoxeterSystem (i2c χ.order h1) false true r m ho ω' hω' p' hp'
  obtain ⟨s, hs, hsp⟩ := base_L r hh P hm hM hor hω hp hω' hp'
  have pos : ∀ x : ℝ, ∃ y : ℝ, 0 < y ∧ p' true (ν x) = (y : ℂ) := fun x => by
    obtain ⟨y, hy, hy'⟩ := n3 x
    have hyc : y ∈ cCh (i2 χ.order h1) := fun j => (hy j).le
    exact ⟨q' true y, E'.pos true y hyc (hy true).ne', by rw [hy']; exact E'.re true y hyc⟩
  choose β hβ hβ' using pos
  have gc : ContinuousOn (fun s => p' true (ν s)) (Sig m) := fun s hs => ((hp'.1 true).1 _ (n2 s hs).1).1.continuousAt.comp_continuousWithinAt (n1 s hs)
  have h0S : (0 : ℂ) ∈ Sig m := by have := real_Sig m 0; rwa [Complex.ofReal_zero] at this
  obtain ⟨La, l1, l2, l3⟩ := log_exS (Sig_convex m) (Sig_open m) gc (fun s hs => (n2 s hs).2.1) (l := ((Real.log (β 0) : ℝ) : ℂ)) h0S (by
    have := hβ' 0; rw [Complex.ofReal_zero] at this
    rw [this, ← Complex.ofReal_exp, Real.exp_log (hβ 0)])
  have lre : ∀ x : ℝ, (La x).im = 0 := by
    have c1 : Continuous fun x : ℝ => La x := l1.comp_continuous Complex.continuous_ofReal fun x => real_Sig m x
    have c0 : Continuous fun x : ℝ => p' true (ν x) := gc.comp_continuous Complex.continuous_ofReal fun x => real_Sig m x
    have c2 : Continuous β := by
      have : β = fun x : ℝ => (p' true (ν x)).re := funext fun x => by rw [hβ' x, Complex.ofReal_re]
      rw [this]; exact Complex.continuous_re.comp c0
    have c3 : Continuous fun x : ℝ => ((Real.log (β x) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (c2.log fun x => (hβ x).ne')
    have h4 := CLRK2HOL.log_uniq (isPreconnected_univ (α := ℝ)) c1.continuousOn c3.continuousOn (fun x _ => by
      rw [l2 _ (real_Sig m x), hβ' x, ← Complex.ofReal_exp, Real.exp_log (hβ x)]) (Set.mem_univ (0 : ℝ)) (by show La ((0 : ℝ) : ℂ) = _; rw [Complex.ofReal_zero, l3])
    intro x
    have h5 : La x = ((Real.log (β x) : ℝ) : ℂ) := h4 (Set.mem_univ x)
    rw [h5, Complex.ofReal_im]
  have hk := km_ne (χ := χ) (m := m)
  have ht : ∀ σ ∈ Sig m, Lc χ ρ false true (ν σ) ∈ tube M := fun σ hσ => tube_L r hh P (n2 σ hσ).1
  have hq : ∀ σ ∈ Sig m, pf p (Lc χ ρ false true (ν σ)) = Complex.exp (La σ) • Pm χ (s, σ) := fun σ hσ => by
    funext j
    show p j (Lc χ ρ false true (ν σ)) = Complex.exp (La σ) * Pm χ (s, σ) j
    rw [hsp _ (subset_closure (n2 σ hσ).1), l2 σ hσ]
    unfold Pm nd
    cases hc : χ.colour j
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, (n2 σ hσ).2.2]; ring
    · rw [ite_eq_left rfl, ite_eq_left rfl]; ring
  let e₀ : Reg cs := ⟨(vcH cs).symm (Lc χ ρ false true (ν 0)), (LINEZ.regC_iff cs _).1 (by
    have h5 : vc cs ((vcH cs).symm (Lc χ ρ false true (ν 0))) = Lc χ ρ false true (ν 0) := (vcH cs).apply_symm_apply _
    rw [h5]; exact tube_reg cs hM χ (ht 0 h0S))⟩
  refine ⟨s, _, _, hs, lift_of hp hm hM hω e₀ (Sig_open m) (n := fun σ => Lc χ ρ false true (ν σ)) (a := La) ((Lc χ ρ false true).continuous.comp_continuousOn n1) l1 ht hq, fun x => ?_⟩
  have hxS := real_Sig m x
  obtain ⟨⟨t, ht'⟩, k1, k2⟩ := gs_real hp (lre x) (ht x hxS)
  have k3 := lif_vc cs e₀ (tube_reg cs hM χ k1)
  constructor
  swap
  · show fderiv ℂ (gs χ m p (La x)) _ = _
    rw [k2]; congr 1; exact k3.symm
  obtain ⟨x', hx'o, hx'⟩ := n3 x
  have hy : Complex.exp (-(La x / km χ m)) • Lc χ ρ false true (ν x) = re2c fun j => Real.exp t * (ρ j * x' (nd false true (χ.colour j))) := by
    rw [ht', hx']
    funext j
    show Complex.exp (t : ℂ) * ((ρ j : ℂ) * (x' (nd false true (χ.colour j)) : ℂ)) = ((Real.exp t * (ρ j * x' (nd false true (χ.colour j))) : ℝ) : ℂ)
    push_cast; ring
  have ho' : (fun j => Real.exp t * (ρ j * x' (nd false true (χ.colour j)))) ∈ oCh M := re2c_tube.1 (hy ▸ k1)
  refine ⟨_, ho', k3.trans hy, fun j => ?_⟩
  have h5 : pf p (Complex.exp (-(La x / km χ m)) • Lc χ ρ false true (ν x)) = Pm χ (s, (x : ℂ)) := by
    rw [pf_hom hp (ht _ hxS) k1 (by rw [ht', Complex.ofReal_im, abs_zero]; exact Real.pi_pos), hq _ hxS, smul_smul, ← Complex.exp_add]
    rw [show km χ m * -(La x / km χ m) + La x = 0 by rw [mul_neg, mul_div_cancel₀ _ hk, neg_add_cancel], Complex.exp_zero, one_smul]
  have h6 := congrFun h5 j
  rw [hy] at h6
  have h7 : p j (re2c fun j => Real.exp t * (ρ j * x' (nd false true (χ.colour j)))) = Pm χ (s, (x : ℂ)) j := h6
  unfold CLORTH.PP
  rw [h7]
  unfold Pm
  cases hc : χ.colour j
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [ite_eq_left rfl, ite_eq_left rfl, Complex.ofReal_re]

end SLICEM
