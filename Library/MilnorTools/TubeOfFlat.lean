/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PermOfSub
public import Library.MilnorTools.MutTNonlin

@[expose] public section

/-!
# The tube maps and the flat one-to-one map are the same data

HAND PROOF. (1) The transition matrix of an exchange sends `w` to the vector with `-w_k` at `k` and `w_i + G_ik w_k` at the other places, with `G_ik ≥ 0` (`Gm_vec`, `Gm_nn`).
(2) From the tube maps `Γ_c` to a flat map `G`. The frames are homogeneous, so `Γ_c(e^(it) w) = e^(2it/(h+2)) Γ_c(w)` (`tube_hom`). For a point `s` of the space choose an angle `θ` such that `e^(iθ) s` lies in the tube of some cluster `c`, and put `G(s) = e^(-2iθ/(h+2)) Γ_c(w(e^(iθ) s))`.
This value is locally constant in `θ`. By the wall condition it is the same on the two sides of a wall (`Gt_wall`). So it does not depend on `θ` and `c` on a dense set of points (`Gt_all`), and by continuity at all points (`Gt_eq`). The other conditions on the tube maps say that `G` is flat, one to one, and has a real frame.
(3) `tube_of_flat`: from `G` to the tube maps, `Γ_c(w)` is the value of `G` at the point with the coordinates `w`. (4) For rank at least 2 a one-to-one flat map with a real frame is a homeomorphism, by the maximality theorem of the library, and its inverse is the period map. So the period statement and the tube statement are equivalent.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace REDUCE

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP ONECLUSTER

open CLMAXI (IsFrame FrameAt IsFlat IsRealForm RealAt)

open FANCHAR (Lists)

open Topology Filter

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The product of the open upper half-planes, `{w ∈ ℂ^n : Im w_i > 0 for all i}`. -/
def HP (B : Type) : Set (B → ℂ) := {w | ∀ i, 0 < (w i).im}

def TFrame (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Γ : (B → ℂ) → Orb cs) (w : B → ℂ) (e : Reg cs) (g : (B → ℂ) → B → ℂ) : Prop :=
  Γ w = oc cs e ∧ IsFrame cs χ g e ∧ ∀ᶠ p : (B → ℂ) × Reg cs in 𝓝 (w, e), Γ p.1 = oc cs p.2 → g (vc cs p.2.1) = p.1

/-- The conditions (T0) to (T4) on the maps `Γ_c : HP → V_ℂ^reg / W`, one for each cluster list `c`, and a real form `R` of the solutions. -/
structure IsTube (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) : Prop where
  /-- (T0) for one cluster and one point there is a real frame -/
  real : ∃ c w e g, Lists χ c ∧ w ∈ HP B ∧ TFrame cs χ (Γ c) w e g ∧ ∀ i, (fun z => g z i) ∈ R e
  /-- (T1) `Γ_c` is continuous, -/
  cont : ∀ c, Lists χ c → ContinuousOn (Γ c) (HP B)
  /-- and near each point `w`, for each lift of `Γ_c(w)`, it is a local inverse of a frame -/
  flat : ∀ c, Lists χ c → ∀ w ∈ HP B, ∀ e, Γ c w = oc cs e → ∃ g, TFrame cs χ (Γ c) w e g
  /-- (T2) at a wall (`w_k < 0` real, the other `w_i` in the open half-plane) the limits of `Γ_c` at `w` and of `Γ_c'` at `N w` exist and are equal; `c'` is the flip of `c` at `k` and `N = G(c, c')` -/
  wall : ∀ c c' k, IsFlipAt χ c c' k → ∀ w : B → ℂ, (w k).im = 0 → (w k).re < 0 → (∀ i, i ≠ k → 0 < (w i).im) →
    ∃ o, Tendsto (Γ c) (𝓝[HP B] w) (𝓝 o) ∧ Tendsto (Γ c') (𝓝[HP B] ((Gm cs χ c c').map ((↑) : ℝ → ℂ)).mulVec w) (𝓝 o)
  /-- (T3) two equal values belong to one cluster and to one point, up to the order of the list -/
  inj : ∀ c d, Lists χ c → Lists χ d → ∀ w ∈ HP B, ∀ w' ∈ HP B, Γ c w = Γ d w' → ∃ e : Equiv.Perm B, d = c ∘ e ∧ w' = w ∘ e
  /-- (T4) the maps of two lists of one cluster are the same map up to the order -/
  perm : ∀ c, Lists χ c → ∀ e : Equiv.Perm B, ∀ w ∈ HP B, Γ (c ∘ e) (w ∘ e) = Γ c w

/-- The sentence `TUBE*(W, χ)`: there are a real form `R` of the solutions and maps `Γ_c` with (T0) to (T4). -/
def TubeStar (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsRealForm cs χ R ∧ IsTube cs χ R Γ

end Defs

def UNIT_REDUCE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    (∀ (c c' : B → B →₀ ℝ) (k : B), IsFlipAt χ c c' k → (∀ i, i ≠ k → 0 ≤ Gm cs χ c c' i k) ∧
      ∀ (w : B → ℂ) (i : B), ((Gm cs χ c c').map ((↑) : ℝ → ℂ)).mulVec w i = if i = k then -w k else w i + (Gm cs χ c c' i k : ℂ) * w k) ∧
    (TubeStar cs χ ↔ ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R ∧ IsFlat cs χ G ∧ Function.Injective G ∧ RealAt cs χ R G) ∧
    (2 ≤ Fintype.card B →
      (∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsRealForm cs χ R → IsTube cs χ R Γ →
        ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → Φ (Γ c (wq χ c s.1)) = s) ∧
      (HolForm cs χ ↔ TubeStar cs χ))

end REDUCE

namespace REDUCE

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP ONECLUSTER

open CLMAXI (IsFrame FrameAt IsFlat IsRealForm RealAt rv rv_emb ev_iff frame_inv frame_an)

open FANCHAR (Lists mem_ap)

open Topology Filter

section Sol

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

/-- the solutions are invariant under the scalings of `V_ℂ` -/
theorem sol_scale {f : (B → ℂ) → ℂ} {z₀ : B → ℂ} (l : ℂ) (hf : IsSol cs χ f (l • z₀)) : IsSol cs χ (fun z => f (l • z)) z₀ := by
  let L : (B → ℂ) →L[ℂ] (B → ℂ) := l • ContinuousLinearMap.id ℂ (B → ℂ)
  have hLa : ∀ z, L z = l • z := fun z => rfl
  have hL : Tendsto L (𝓝 z₀) (𝓝 (l • z₀)) := L.continuous.tendsto _
  have ha : ∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ f (L z) := hL.eventually hf.1.eventually_analyticAt
  refine ⟨AnalyticAt.comp (g := f) (f := L) hf.1 (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [ha] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, ha, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    show fderiv ℂ (fun w => fderiv ℂ (fun z => f (L z)) w η) z ξ = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ (fun z => f (L z)) z (cv u.1) else 0
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : IsNonneg u.1
    · rw [ite_eq_left hu, ite_eq_left hu, ContinuousLinearMap.comp_apply, hLa, hLa, hLa, hLa, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      by_cases h0 : pr M u.1 z = 0
      · rw [h0]; simp
      by_cases hl : l = 0
      · rw [hl]; simp
      field_simp
    · rw [ite_eq_right hu, ite_eq_right hu]
  · show fderiv ℂ (fun z => f (L z)) z z = _
    rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2]; rfl

/-- a linear combination of solutions is a solution -/
theorem sol_lin {G : (B → ℂ) → B → ℂ} {z₀ : B → ℂ} (hG : ∀ i, IsSol cs χ (fun z => G z i) z₀) (a : B → ℂ) : IsSol cs χ (fun z => ∑ i, a i * G z i) z₀ := by
  have h0 : IsSol cs χ (fun _ => 0) z₀ := ⟨analyticAt_const, Eventually.of_forall fun z => ⟨fun ξ η => by simp, by simp⟩⟩
  have h := (sol_comb cs χ h0 hG fun i => -a i).1
  have e : (fun z => (0 : ℂ) - ∑ i, -a i * G z i) = fun z => ∑ i, a i * G z i := by
    funext z; simp [Finset.sum_neg_distrib]
  rwa [e] at h

/-- a frame at `e^s e` gives a frame at `e`, with a linear change of the coordinates -/
theorem frame_scale {g : (B → ℂ) → B → ℂ} {e e₁ : Reg cs} {s : ℂ} (h1 : vc cs e₁.1 = Complex.exp s • vc cs e.1) (h : IsFrame cs χ g e₁) (L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)) :
    IsFrame cs χ (fun z => L (g (Complex.exp s • z))) e := by
  have hs : ∀ i, IsSol cs χ (fun z => g (Complex.exp s • z) i) (vc cs e.1) := fun i => sol_scale (Complex.exp s) (f := fun z => g z i) (h1 ▸ h.1 i)
  constructor
  · intro i
    have h2 := sol_lin (G := fun z => g (Complex.exp s • z)) hs fun j => L (Pi.single j 1) i
    refine (congrArg (fun f => IsSol cs χ f (vc cs e.1)) (funext fun z => ?_)).mpr h2
    show L (g (Complex.exp s • z)) i = _
    generalize g (Complex.exp s • z) = v
    have h3 : v = ∑ j, v j • (Pi.single j 1 : B → ℂ) := by funext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h3]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨E, hE⟩ := h.2
    let S : (B → ℂ) ≃L[ℂ] (B → ℂ) := (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp s) (Complex.exp_ne_zero s)).toContinuousLinearEquiv
    let L' : (B → ℂ) ≃L[ℂ] (B → ℂ) := L.toContinuousLinearEquiv
    refine ⟨(S.trans E).trans L', ?_⟩
    have h2 : HasFDerivAt g (E : (B → ℂ) →L[ℂ] (B → ℂ)) (S (vc cs e.1)) := by
      have h3 : S (vc cs e.1) = vc cs e₁.1 := h1.symm
      rw [hE, h3]
      exact (frame_an h).differentiableAt.hasFDerivAt
    have h4 := (L' : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt.comp (vc cs e.1) (h2.comp (vc cs e.1) (S : (B → ℂ) →L[ℂ] (B → ℂ)).hasFDerivAt)
    exact h4.fderiv.symm

/-- the factor `2/(h + 2)` -/
noncomputable def lam (χ : Bicolouring cs) : ℂ := 2 / ((χ.order : ℂ) + 2)

/-- the Euler equation: `g(e^(2 i t/(h+2)) e) = e^(i t) g(e)` for small `t` -/
theorem euler {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) :
    ∀ᶠ t : ℝ in 𝓝 0, g (Complex.exp (lam χ * ((t : ℂ) * Complex.I)) • vc cs e.1) = Complex.exp ((t : ℂ) * Complex.I) • g (vc cs e.1) := by
  let γ : ℝ → B → ℂ := fun t => Complex.exp (lam χ * ((t : ℂ) * Complex.I)) • vc cs e.1
  have hγ : Continuous γ := by
    show Continuous fun t : ℝ => Complex.exp (lam χ * ((t : ℂ) * Complex.I)) • vc cs e.1
    fun_prop
  have hγ0 : γ 0 = vc cs e.1 := by show Complex.exp (lam χ * (((0 : ℝ) : ℂ) * Complex.I)) • vc cs e.1 = _; simp
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ i, IsSol cs χ (fun z => g z i) z := eventually_all.2 fun i => CLMAXI.sol_ev (h.1 i)
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, IsSol cs χ (fun z => g z i) (γ t) := (hγ.tendsto 0).eventually (by rw [hγ0]; exact h1)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hd : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I)) • g (γ t)) 0 t := by
    intro t ht
    have a1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using this
    have a2 : HasDerivAt γ ((lam χ * Complex.I) • γ t) t := by
      have := (a1.const_mul (lam χ)).cexp.smul_const (vc cs e.1)
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_comm]
    have a3 : DifferentiableAt ℂ g (γ t) := differentiableAt_pi.2 fun i => (hb t ht i).1.differentiableAt
    have a4 : HasDerivAt (fun t => g (γ t)) (Complex.I • g (γ t)) t := by
      have b1 : HasFDerivAt (𝕜 := ℝ) g ((fderiv ℂ g (γ t)).restrictScalars ℝ) (γ t) := a3.hasFDerivAt.restrictScalars ℝ
      have b2 : HasDerivAt (fun t => g (γ t)) _ t := b1.comp_hasDerivAt t a2
      convert b2 using 1
      show _ = fderiv ℂ g (γ t) ((lam χ * Complex.I) • γ t)
      funext i
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, fd_coord (fun i => (hb t ht i).1.differentiableAt), (hb t ht i).2.self_of_nhds.2, smul_eq_mul, smul_eq_mul]
      have := hh cs χ
      unfold lam
      field_simp
    have a5 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I) t := a1.neg.cexp
    have a6 := a5.smul a4
    convert a6 using 1
    rw [smul_smul, ← add_smul]
    have : Complex.exp (-((t : ℂ) * Complex.I)) * Complex.I + Complex.exp (-((t : ℂ) * Complex.I)) * -Complex.I = 0 := by ring
    rw [this, zero_smul]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℝ) δ).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) ht (Metric.mem_ball_self hδ)
  simp only [hγ0, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_smul] at h5
  rw [← h5, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

theorem mo_add (s t : ℂ) (x : Orb cs) : mo cs (s + t) x = mo cs s (mo cs t x) := by
  obtain ⟨e, rfl⟩ := oc_surj cs x
  rw [mo_oc, mo_oc, mo_oc]
  exact congrArg (oc cs) (Subtype.ext (mv_add cs s t e.1))

theorem mo_zero (x : Orb cs) : mo cs 0 x = x := by
  obtain ⟨e, rfl⟩ := oc_surj cs x
  rw [mo_oc]
  exact congrArg (oc cs) (Subtype.ext (mv_zero cs e.1))

theorem HP_open : IsOpen (HP B) := by
  have : HP B = ⋂ i, {w | 0 < (w i).im} := by ext w; simp [HP]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i))

end Sol

section Tube

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs} (hT : IsTube cs χ R Γ)

include hM in
theorem wq_perm {c : B → B →₀ ℝ} (hc : Lists χ c) (e : Equiv.Perm B) (z : TT χ × TT χ) : wq χ (c ∘ e) z = wq χ c z ∘ e := funext fun i => by
  show ((q χ (c ∘ e) z.1.1 i : ℝ) : ℂ) + ((q χ (c ∘ e) z.2.1 i : ℝ) : ℂ) * Complex.I = _
  rw [q_perm cs χ hM hc e, q_perm cs χ hM hc e]; rfl

include hT in
/-- homogeneity of a tube map: `Γ_c(e^(it) w) = e^(2it/(h+2)) Γ_c(w)` for small `t` -/
theorem tube_hom {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) :
    ∀ᶠ t : ℝ in 𝓝 0, Γ c (Complex.exp ((t : ℂ) * Complex.I) • w) = mo cs (lam χ * ((t : ℂ) * Complex.I)) (Γ c w) := by
  obtain ⟨e, he⟩ := oc_surj cs (Γ c w)
  obtain ⟨g, -, hfr, hev⟩ := hT.flat c hc w hw e he.symm
  obtain ⟨H, hH1, hH2⟩ := frame_inv hfr
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := hev
  have e0 : g (rv cs e) = w := hp hp1.self_of_nhds hp2.self_of_nhds he.symm
  have hU : ∀ᶠ e' in 𝓝 e, p2 e' ∧ rv cs e' ∈ H.source := hp2.and (ev_iff.2 (H.open_source.mem_nhds hH1))
  have h1 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hU
  have hct : ContinuousAt (Γ c) w := (hT.cont c hc).continuousAt (HP_open.mem_nhds hw)
  have h2 : ∀ᶠ w' in 𝓝 w, p1 w' ∧ ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = Γ c w' := hp1.and (hct.eventually (by rw [← he]; exact h1))
  have h3 : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • w) (𝓝 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • w := by fun_prop
    simpa using this.tendsto 0
  have h4 : Tendsto (fun t : ℝ => (⟨mv cs (lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs)) (𝓝 0) (𝓝 e) := by
    have : Continuous fun t : ℝ => (⟨mv cs (lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs) :=
      ((mv_cont cs).comp ((by fun_prop : Continuous fun t : ℝ => lam χ * ((t : ℂ) * Complex.I)).prodMk continuous_const)).subtype_mk _
    have h5 := this.tendsto 0
    have h6 : (⟨mv cs (lam χ * (((0 : ℝ) : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs) = e := Subtype.ext (by simp [mv_zero])
    rwa [h6] at h5
  filter_upwards [h3.eventually h2, h4.eventually hU, euler hfr] with t ⟨h5, e', ⟨h6, h7⟩, h8⟩ ⟨_, h9⟩ h10
  have h11 : g (rv cs e') = Complex.exp ((t : ℂ) * Complex.I) • w := hp h5 h6 h8.symm
  have h12 : g (rv cs ⟨mv cs (lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩) = Complex.exp ((t : ℂ) * Complex.I) • w := by
    show g (vc cs (mv cs _ e.1)) = _
    rw [vc_mv, h10]; exact congrArg _ e0
  have h13 : e' = ⟨mv cs (lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ := rv_emb.injective (H.injOn h7 h9 (by rw [hH2, hH2, h11, h12]))
  rw [← h8, h13, ← he, mo_oc]

variable {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act)

/-- the value of the glued map at `s`, computed at the time `θ` with the cluster `c` -/
noncomputable def Gt (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) (act : ℂ → CS χ → CS χ) (θ : ℝ) (c : B → B →₀ ℝ) (s : CS χ) : Orb cs :=
  mo cs (-(lam χ * ((θ : ℂ) * Complex.I))) (Γ c (wq χ c (rot act θ s).1))

include hF in
theorem rot_tube (s : CS χ) (θ₀ : ℝ) {c : B → B →₀ ℝ} (h : (rot act θ₀ s).1 ∈ Tube χ c) : ∀ᶠ θ in 𝓝 θ₀, (rot act θ s).1 ∈ Tube χ c := by
  have hco : Continuous fun θ : ℝ => (rot act θ s).1 := continuous_subtype_val.comp ((rot_cont cs χ hF).comp (continuous_id.prodMk continuous_const))
  exact hco.continuousAt.eventually ((tube_open cs χ c).mem_nhds h)

include hM hT hF in
theorem Gt_loc (s : CS χ) (θ₀ : ℝ) {c : B → B →₀ ℝ} (hc : Lists χ c) (h : (rot act θ₀ s).1 ∈ Tube χ c) : ∀ᶠ θ in 𝓝 θ₀, Gt cs χ Γ act θ c s = Gt cs χ Γ act θ₀ c s := by
  have h1 := rot_loc cs χ hM hF s θ₀ (α := (⟨c, hc⟩, Finset.univ)) (by rw [← tube_Ut cs χ hM hc]; exact h)
  have h2 : Tendsto (fun θ : ℝ => θ - θ₀) (𝓝 θ₀) (𝓝 0) := by
    have h0 : Continuous fun θ : ℝ => θ - θ₀ := by fun_prop
    have h3 := h0.tendsto θ₀
    simp only [sub_self] at h3
    exact h3
  filter_upwards [h1, rot_tube cs χ hF s θ₀ h, h2.eventually (tube_hom cs χ hT hc (w := wq χ c (rot act θ₀ s).1) h)] with θ h3 h4 h5
  rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h4), wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h), mul_comm] at h3
  unfold Gt
  rw [h3, h5, ← mo_add]
  congr 1
  push_cast; ring

include hM hT in
theorem Gt_perm (s : CS χ) (θ : ℝ) {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (h : (rot act θ s).1 ∈ Tube χ c) (h' : (rot act θ s).1 ∈ Tube χ d) :
    Gt cs χ Γ act θ c s = Gt cs χ Γ act θ d s := by
  obtain ⟨e, rfl⟩ := tube_perm cs χ hM hc hd h h'
  unfold Gt
  rw [wq_perm cs χ hM hc, hT.perm c hc e _ h]

include hM hT hF in
/-- the value is constant on an interval of times in one tube -/
theorem Gt_side (s : CS χ) {a b : ℝ} {c : B → B →₀ ℝ} (hc : Lists χ c) (h : ∀ θ ∈ Set.Ioo a b, (rot act θ s).1 ∈ Tube χ c) {l : Filter ℝ} [l.NeBot] (hl : Set.Ioo a b ∈ l) {x : Orb cs}
    (hx : Tendsto (fun θ => Gt cs χ Γ act θ c s) l (𝓝 x)) : ∀ θ ∈ Set.Ioo a b, Gt cs χ Γ act θ c s = x := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have : PreconnectedSpace (Set.Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hlc : IsLocallyConstant fun θ : Set.Ioo a b => Gt cs χ Γ act θ.1 c s :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun θ => (continuous_subtype_val.tendsto θ).eventually (Gt_loc cs χ hM hT hF s θ.1 hc (h θ.1 θ.2))
  intro θ hθ
  have h1 : ∀ᶠ θ' in l, Gt cs χ Γ act θ' c s = Gt cs χ Γ act θ c s := by
    filter_upwards [hl] with θ' hθ'
    exact hlc.apply_eq_of_preconnectedSpace ⟨θ', hθ'⟩ ⟨θ, hθ⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)) hx

/-- all values at the time `θ` are equal to `x` -/
def Val (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) (act : ℂ → CS χ → CS χ) (s : CS χ) (θ : ℝ) (x : Orb cs) : Prop :=
  ∀ c : B → B →₀ ℝ, Lists χ c → (rot act θ s).1 ∈ Tube χ c → Gt cs χ Γ act θ c s = x

include hM hT hF in
/-- **the values just before and just after each time are equal, also at a wall** -/
theorem Gt_wall {s : CS χ} (hs : s ∈ GD cs χ act) (θ₀ : ℝ) : ∃ x, ∀ᶠ θ in 𝓝[≠] θ₀, Val cs χ Γ act s θ x := by
  have hco : Continuous fun θ : ℝ => (rot act θ s).1 := continuous_subtype_val.comp ((rot_cont cs χ hF).comp (continuous_id.prodMk continuous_const))
  rcases GD_cross cs χ hM hF hs θ₀ with ⟨c, hc, h⟩ | ⟨c, c', k, ⟨hf, ⟨w1, w2, w3⟩, -, hN⟩, hl, hr⟩
  · refine ⟨Gt cs χ Γ act θ₀ c s, ((h.and (Gt_loc cs χ hM hT hF s θ₀ hc h.self_of_nhds)).filter_mono nhdsWithin_le_nhds).mono fun θ ⟨h1, h2⟩ d hd h3 => ?_⟩
    rw [← h2]; exact Gt_perm cs χ hM hT s θ hd hc h3 h1
  · obtain ⟨o, ho, ho'⟩ := hT.wall c c' k hf _ w1 w2 w3
    rw [← hN] at ho'
    have hc := hf.1
    have hc' := hf.2.1
    have lim : ∀ (d : B → B →₀ ℝ) (hd : Lists χ d) (l : Filter ℝ), l ≤ 𝓝 θ₀ → (∀ᶠ θ in l, (rot act θ s).1 ∈ Tube χ d) → Tendsto (Γ d) (𝓝[HP B] (wq χ d (rot act θ₀ s).1)) (𝓝 o) →
        Tendsto (fun θ => Gt cs χ Γ act θ d s) l (𝓝 (mo cs (-(lam χ * ((θ₀ : ℂ) * Complex.I))) o)) := by
      intro d hd l hl h1 h2
      have h3 : Tendsto (fun θ => wq χ d (rot act θ s).1) l (𝓝[HP B] (wq χ d (rot act θ₀ s).1)) :=
        tendsto_nhdsWithin_iff.2 ⟨(((wqH cs χ hM hd).continuous.comp hco).tendsto θ₀).mono_left hl, h1⟩
      have h4 : Tendsto (fun θ : ℝ => -(lam χ * ((θ : ℂ) * Complex.I))) l (𝓝 (-(lam χ * ((θ₀ : ℂ) * Complex.I)))) :=
        ((by fun_prop : Continuous fun θ : ℝ => -(lam χ * ((θ : ℂ) * Complex.I))).tendsto θ₀).mono_left hl
      exact ((mo_cont cs).tendsto (_, o)).comp (h4.prodMk_nhds (h2.comp h3))
    refine ⟨mo cs (-(lam χ * ((θ₀ : ℂ) * Complex.I))) o, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    constructor
    · obtain ⟨a, ha, hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hl
      have hm : Set.Ioo a θ₀ ∈ 𝓝[<] θ₀ := Ioo_mem_nhdsLT ha
      have h5 := Gt_side cs χ hM hT hF s hc (fun θ hθ => hI hθ) hm (lim c hc _ nhdsWithin_le_nhds hl ho)
      filter_upwards [hm] with θ hθ d hd h6
      rw [← h5 θ hθ]; exact Gt_perm cs χ hM hT s θ hd hc h6 (hI hθ)
    · obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
      have hm : Set.Ioo θ₀ b ∈ 𝓝[>] θ₀ := Ioo_mem_nhdsGT hb
      have h5 := Gt_side cs χ hM hT hF s hc' (fun θ hθ => hI hθ) hm (lim c' hc' _ nhdsWithin_le_nhds hr ho')
      filter_upwards [hm] with θ hθ d hd h6
      rw [← h5 θ hθ]; exact Gt_perm cs χ hM hT s θ hd hc' h6 (hI hθ)

include hM hF in
theorem ev_tube {s : CS χ} (hs : s ∈ GD cs χ act) (θ₀ : ℝ) : ∀ᶠ θ in 𝓝[≠] θ₀, ∃ c : B → B →₀ ℝ, Lists χ c ∧ (rot act θ s).1 ∈ Tube χ c := by
  rcases GD_cross cs χ hM hF hs θ₀ with ⟨c, hc, h⟩ | ⟨c, c', k, h, h2, h3⟩
  · exact (h.filter_mono nhdsWithin_le_nhds).mono fun θ hθ => ⟨c, hc, hθ⟩
  · rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨h2.mono fun θ hθ => ⟨c, h.1.1, hθ⟩, h3.mono fun θ hθ => ⟨c', h.1.2.1, hθ⟩⟩

include hM hT hF in
/-- on the good set the value does not depend on the time -/
theorem Gt_all {s : CS χ} (hs : s ∈ GD cs χ act) : ∃ x, ∀ θ, Val cs χ Γ act s θ x := by
  choose o ho using Gt_wall cs χ hM hT hF hs
  have hlc : IsLocallyConstant o := (IsLocallyConstant.iff_eventually_eq _).2 fun θ₀ => by
    have h1 := eventually_eventually_nhdsWithin.2 (ho θ₀)
    have h2 : ∀ᶠ θ₁ in 𝓝 θ₀, θ₁ ≠ θ₀ → ∀ᶠ θ in 𝓝[≠] θ₀, Val cs χ Γ act s θ (o θ₀) := Eventually.of_forall fun _ _ => ho θ₀
    have h3 : ∀ᶠ θ₁ in 𝓝 θ₀, θ₁ ∈ ({θ₀}ᶜ : Set ℝ) → ∀ᶠ θ in 𝓝 θ₁, θ ∈ ({θ₀}ᶜ : Set ℝ) → Val cs χ Γ act s θ (o θ₀) :=
      (eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 (ho θ₀))).mono fun θ₁ h _ => h
    filter_upwards [h3] with θ₁ h4
    by_cases he : θ₁ = θ₀
    · rw [he]
    · have h5 : ∀ᶠ θ in 𝓝 θ₁, Val cs χ Γ act s θ (o θ₀) := by
        filter_upwards [h4 he, isOpen_compl_singleton.mem_nhds (show θ₁ ∈ ({θ₀}ᶜ : Set ℝ) from he)] with θ h6 h7 using h6 h7
      obtain ⟨θ, h6, h7, c, hc, h8⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and ((ho θ₁).and (ev_tube cs χ hM hF hs θ₁))).exists
      rw [← h7 c hc h8, h6 c hc h8]
  refine ⟨o 0, fun θ c hc h => ?_⟩
  obtain ⟨θ', h1, h2, h3⟩ := ((ho θ).and (((rot_tube cs χ hF s θ h).filter_mono nhdsWithin_le_nhds).and ((Gt_loc cs χ hM hT hF s θ hc h).filter_mono nhdsWithin_le_nhds))).exists
  rw [← h3, h1 c hc h2, hlc.apply_eq_of_preconnectedSpace θ 0]

include hM hT hF in
theorem Gt_cont {s : CS χ} {θ : ℝ} {c : B → B →₀ ℝ} (hc : Lists χ c) (h : (rot act θ s).1 ∈ Tube χ c) : ContinuousAt (fun s' => Gt cs χ Γ act θ c s') s := by
  have h1 : ContinuousAt (Γ c) (wq χ c (rot act θ s).1) := (hT.cont c hc).continuousAt (HP_open.mem_nhds h)
  have h2 : Continuous fun s' : CS χ => wq χ c (rot act θ s').1 := (wqH cs χ hM hc).continuous.comp (continuous_subtype_val.comp (rotH cs χ hF θ).continuous)
  have h3 : Continuous fun x : Orb cs => mo cs (-(lam χ * ((θ : ℂ) * Complex.I))) x := (mo_cont cs).comp (continuous_const.prodMk continuous_id)
  exact h3.continuousAt.comp (ContinuousAt.comp (f := fun s' : CS χ => wq χ c (rot act θ s').1) h1 h2.continuousAt)

include hF in
theorem near_tube {s : CS χ} {θ : ℝ} {c : B → B →₀ ℝ} (h : (rot act θ s).1 ∈ Tube χ c) : ∀ᶠ s' in 𝓝 s, (rot act θ s').1 ∈ Tube χ c :=
  (continuous_subtype_val.comp (rotH cs χ hF θ).continuous).continuousAt.eventually ((tube_open cs χ c).mem_nhds h)

include hM hT hF in
/-- **the value at `s` does not depend on the time and the cluster, for every `s`** -/
theorem Gt_eq (s : CS χ) {θ θ' : ℝ} {c c' : B → B →₀ ℝ} (hc : Lists χ c) (hc' : Lists χ c') (h : (rot act θ s).1 ∈ Tube χ c) (h' : (rot act θ' s).1 ∈ Tube χ c') :
    Gt cs χ Γ act θ c s = Gt cs χ Γ act θ' c' s := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have hne : (𝓝[GD cs χ act] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (GD_dense cs χ hM hF s)
  refine tendsto_nhds_unique (((Gt_cont cs χ hM hT hF hc h).tendsto.mono_left (nhdsWithin_le_nhds (s := GD cs χ act))).congr' ?_) ((Gt_cont cs χ hM hT hF hc' h').tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [(near_tube cs χ hF h).filter_mono nhdsWithin_le_nhds, (near_tube cs χ hF h').filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s' h1 h2 h3
  obtain ⟨x, hx⟩ := Gt_all cs χ hM hT hF h3
  rw [hx θ c hc h1, hx θ' c' hc' h2]

include hM hF in
theorem small (s : CS χ) : ∃ c : B → B →₀ ℝ, Lists χ c ∧ ∀ᶠ θ in 𝓝[>] (0 : ℝ), (rot act θ s).1 ∈ Tube χ c := by
  obtain ⟨c, hc, h⟩ := s.2
  exact ⟨c, hc, rot_right cs χ hM hF s 0 hc fun i => by rw [rot_zero cs χ hF]; exact (mem_Hhalf _ _).1 (h i)⟩

include hM hT hF in
/-- **the glued map** -/
theorem glue : ∃ G : CS χ → Orb cs, ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s := by
  have h : ∀ s : CS χ, ∃ x, ∀ θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → x = Gt cs χ Γ act θ c s := fun s => by
    obtain ⟨c, hc, h⟩ := small cs χ hM hF s
    obtain ⟨θ, h1⟩ := h.exists
    exact ⟨_, fun θ' c' hc' h' => Gt_eq cs χ hM hT hF s hc hc' h1 h'⟩
  choose G hG using h
  exact ⟨G, hG⟩

include hF in
theorem Gt_zero (c : B → B →₀ ℝ) (s : CS χ) : Gt cs χ Γ act 0 c s = Γ c (wq χ c s.1) := by
  unfold Gt; rw [rot_zero cs χ hF]
  have : -(lam χ * (((0 : ℝ) : ℂ) * Complex.I)) = 0 := by simp
  rw [this, mo_zero]

include hM hT hF in
theorem glue_flat {G : CS χ → Orb cs} (hG : ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s) : IsFlat cs χ G := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨c, hc, h⟩ := small cs χ hM hF s
    obtain ⟨θ, h1⟩ := h.exists
    refine (Gt_cont cs χ hM hT hF hc h1).congr ?_
    filter_upwards [near_tube cs χ hF h1] with s' h2
    exact (hG s' θ c hc h2).symm
  · intro s α e hα he
    obtain ⟨c, hc, h⟩ := small cs χ hM hF s
    obtain ⟨θ, h1⟩ := h.exists
    set m : ℂ := lam χ * ((θ : ℂ) * Complex.I) with hm
    let v : Reg cs → Reg cs := fun e' => ⟨mv cs m e'.1, reg_mv cs e'.2⟩
    have hv : Continuous v := ((mv_cont cs).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    have hval : ∀ (s' : CS χ) (e' : Reg cs), (rot act θ s').1 ∈ Tube χ c → G s' = oc cs e' → Γ c (wq χ c (rot act θ s').1) = oc cs (v e') := by
      intro s' e' h2 h3
      rw [hG s' θ c hc h2] at h3
      have h4 := congrArg (mo cs m) h3
      unfold Gt at h4
      rw [← mo_add, add_neg_cancel, mo_zero, mo_oc] at h4
      exact h4
    obtain ⟨g, -, hfr, hev⟩ := hT.flat c hc _ h1 (v e) (hval s e h1 he)
    obtain ⟨act₀, hF₀, hlin, -, -⟩ := flow_main cs χ hM (J_S cs χ hM)
    have hact : act = act₀ := flow_unique (w := wH cs χ hM) (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) hF hF₀
    subst hact
    obtain ⟨L, hL⟩ := hlin ((θ : ℂ) * Complex.I) α (⟨c, hc⟩, Finset.univ) s hα (by
      have : (rot act θ s).1 ∈ Ut χ (⟨c, hc⟩, Finset.univ) := by rw [← tube_Ut cs χ hM hc]; exact h1
      exact this)
    refine ⟨fun z => L.symm (g (Complex.exp m • z)), hα, he, frame_scale (vc_mv cs m e.1) hfr L.symm, ?_⟩
    have t1 : Tendsto (fun p : CS χ × Reg cs => (wq χ c (rot act θ p.1).1, v p.2)) (𝓝 (s, e)) (𝓝 (wq χ c (rot act θ s).1, v e)) := by
      have : Continuous fun p : CS χ × Reg cs => (wq χ c (rot act θ p.1).1, v p.2) :=
        (((wqH cs χ hM hc).continuous.comp (continuous_subtype_val.comp (rotH cs χ hF θ).continuous)).comp continuous_fst).prodMk (hv.comp continuous_snd)
      exact this.tendsto (s, e)
    filter_upwards [t1.eventually hev, (continuous_fst.tendsto (s, e)).eventually hL, (continuous_fst.tendsto (s, e)).eventually (near_tube cs χ hF h1)] with p h2 h3 h4 h5
    have h6 : g (vc cs (v p.2).1) = wq χ c (rot act θ p.1).1 := h2 (hval p.1 p.2 h4 h5)
    have h7 : vc cs (v p.2).1 = Complex.exp m • vc cs p.2.1 := vc_mv cs m _
    have h8 : wm χ (⟨c, hc⟩, Finset.univ) (rot act θ p.1).1 = L (wm χ α p.1.1) := h3
    rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h4)] at h8
    show _ = L.symm (g (Complex.exp m • vc cs p.2.1))
    rw [← h7, h6, h8, LinearEquiv.symm_apply_apply]

include hM hT hF in
theorem glue_inj {G : CS χ → Orb cs} (hG : ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s) : Function.Injective G := by
  intro s s' h
  obtain ⟨c, hc, h1⟩ := small cs χ hM hF s
  obtain ⟨d, hd, h2⟩ := small cs χ hM hF s'
  obtain ⟨θ, h3, h4⟩ := (h1.and h2).exists
  rw [hG s θ c hc h3, hG s' θ d hd h4] at h
  have h5 := congrArg (mo cs (lam χ * ((θ : ℂ) * Complex.I))) h
  unfold Gt at h5
  rw [← mo_add, ← mo_add, add_neg_cancel, mo_zero, mo_zero] at h5
  obtain ⟨e, rfl, h6⟩ := hT.inj c d hc hd _ h3 _ h4 h5
  have h7 : (rot act θ s').1 = (rot act θ s).1 := (wqH cs χ hM hd).injective (h6.trans (wq_perm cs χ hM hc e _).symm)
  exact ((rotH cs χ hF θ).injective (Subtype.ext h7)).symm

include hM hT hF in
theorem glue_real {G : CS χ → Orb cs} (hG : ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s) : RealAt cs χ R G := by
  obtain ⟨c, w, e, g, hc, hw, ⟨h1, h2, h3⟩, h4⟩ := hT.real
  have hz := (wqH cs χ hM hc).apply_symm_apply w
  have hz' : wq χ c ((wqH cs χ hM hc).symm w) = w := hz
  have hzT : (wqH cs χ hM hc).symm w ∈ Tube χ c := fun i => by rw [hz']; exact hw i
  let s : CS χ := ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc hzT⟩
  have hG0 : ∀ s' : CS χ, s'.1 ∈ Tube χ c → G s' = Γ c (wq χ c s'.1) := fun s' h => by
    rw [hG s' 0 c hc (by rw [rot_zero cs χ hF]; exact h), Gt_zero cs χ hF]
  refine ⟨s, (⟨c, hc⟩, Finset.univ), e, g, ⟨by rw [← tube_Ut cs χ hM hc]; exact hzT, ?_, h2, ?_⟩, h4⟩
  · rw [hG0 s hzT]; show Γ c (wq χ c ((wqH cs χ hM hc).symm w)) = _; rw [hz', h1]
  · have t1 : Tendsto (fun p : CS χ × Reg cs => (wq χ c p.1.1, p.2)) (𝓝 (s, e)) (𝓝 (w, e)) := by
      have : Continuous fun p : CS χ × Reg cs => (wq χ c p.1.1, p.2) := ((wqH cs χ hM hc).continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
      have h5 := this.tendsto (s, e)
      rwa [show (wq χ c s.1, e) = (w, e) from Prod.ext hz' rfl] at h5
    have t2 : ∀ᶠ p : CS χ × Reg cs in 𝓝 (s, e), p.1.1 ∈ Tube χ c := (continuous_subtype_val.comp continuous_fst).continuousAt.eventually ((tube_open cs χ c).mem_nhds hzT)
    filter_upwards [t1.eventually h3, t2] with p h5 h6 h7
    rw [hG0 p.1 h6] at h7
    rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h6), h5 h7]

end Tube

section Conv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem Gm_vec {c c' : B → B →₀ ℝ} {k : B} (hM : IsIrreducible M) (hf : IsFlipAt χ c c' k) (w : B → ℂ) (i : B) :
    ((Gm cs χ c c').map ((↑) : ℝ → ℂ)).mulVec w i = if i = k then -w k else w i + (Gm cs χ c c' i k : ℂ) * w k := by
  have hcol : ∀ e j, j ≠ k → Gm cs χ c c' e j = if e = j then 1 else 0 := fun e j hj => by
    show col cs χ c (c' j) e = _
    rw [hf.2.2.1 j hj, col_self cs χ hM hf.1]
  have hkk : Gm cs χ c c' k k = -1 := by
    show col cs χ c (c' k) k = -1
    have h4 := col_neg cs χ hM (flip_symm cs χ hf) (mem_ap cs χ hf.2.1 k)
    rw [col_self cs χ hM hf.2.1, ite_eq_left rfl] at h4
    linarith
  show ∑ j, ((Gm cs χ c c' i j : ℝ) : ℂ) * w j = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  by_cases he : i = k
  · subst he
    rw [ite_eq_left rfl, Finset.sum_eq_zero fun j hj => by rw [hcol i j (Finset.mem_erase.1 hj).1, ite_eq_right (Finset.mem_erase.1 hj).1.symm, Complex.ofReal_zero, zero_mul], add_zero, hkk]
    push_cast; ring
  · rw [ite_eq_right he, Finset.sum_eq_single i (fun j hj hje => by rw [hcol i j (Finset.mem_erase.1 hj).1, ite_eq_right (Ne.symm hje), Complex.ofReal_zero, zero_mul])
      (fun h => absurd (Finset.mem_erase.2 ⟨he, Finset.mem_univ i⟩) h), hcol i i he, ite_eq_left rfl]
    push_cast; ring

include hM in
theorem Gm_nn {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) {i : B} (hi : i ≠ k) : 0 ≤ Gm cs χ c c' i k := by
  rcases row_one cs χ hM hf.1 hf.2.1 i with h | h
  · exact h k
  · have h1 := h i
    rw [hf.2.2.1 i hi, col_self cs χ hM hf.1, ite_eq_left rfl] at h1
    linarith

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {G : CS χ → Orb cs}

include hM in
theorem pt_tube {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) : (wqH cs χ hM hc).symm w ∈ Tube χ c := fun i => by
  have hz' : wq χ c ((wqH cs χ hM hc).symm w) = w := (wqH cs χ hM hc).apply_symm_apply w
  rw [hz']; exact hw i

open Classical in
/-- the tube maps of a map on `S` -/
noncomputable def GG' (o : Orb cs) (G : CS χ → Orb cs) (c : B → B →₀ ℝ) (w : B → ℂ) : Orb cs :=
  if h : Lists χ c ∧ w ∈ HP B then G ⟨(wqH cs χ hM h.1).symm w, tube_CS cs χ h.1 (pt_tube cs χ hM h.1 h.2)⟩ else o

theorem GG_eq (o : Orb cs) (G : CS χ → Orb cs) {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) :
    GG' cs χ hM o G c w = G ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc (pt_tube cs χ hM hc hw)⟩ := by
  unfold GG'; rw [dite_eq_left ⟨hc, hw⟩]

theorem GG_wq (o : Orb cs) (G : CS χ → Orb cs) {c : B → B →₀ ℝ} (hc : Lists χ c) {s : CS χ} (h : s.1 ∈ Tube χ c) : GG' cs χ hM o G c (wq χ c s.1) = G s := by
  rw [GG_eq cs χ hM o G hc h]
  exact congrArg G (Subtype.ext ((wqH cs χ hM hc).symm_apply_apply s.1))

/-- the points of the tube near a point of `S` -/
theorem near_pt {c : B → B →₀ ℝ} (hc : Lists χ c) (s : CS χ) {p : CS χ → Prop} (hp : ∀ᶠ s' in 𝓝 s, p s') :
    ∀ᶠ w in 𝓝 (wq χ c s.1), ∀ h : (wqH cs χ hM hc).symm w ∈ CS χ, p ⟨(wqH cs χ hM hc).symm w, h⟩ := by
  rw [nhds_subtype_eq_comap] at hp
  obtain ⟨U, hU, hUp⟩ := mem_comap.1 hp
  have h1 : Tendsto (wqH cs χ hM hc).symm (𝓝 (wq χ c s.1)) (𝓝 s.1) := by
    have := (wqH cs χ hM hc).symm.continuous.tendsto (wq χ c s.1)
    rwa [show (wqH cs χ hM hc).symm (wq χ c s.1) = s.1 from (wqH cs χ hM hc).symm_apply_apply s.1] at this
  filter_upwards [h1 hU] with w hw h
  exact hUp hw

theorem GG_lim (o : Orb cs) (hG : Continuous G) {c : B → B →₀ ℝ} (hc : Lists χ c) (s : CS χ) : Tendsto (GG' cs χ hM o G c) (𝓝[HP B] (wq χ c s.1)) (𝓝 (G s)) := by
  intro V hV
  have h1 := near_pt cs χ hM hc s (hG.continuousAt.eventually hV)
  have h4 : ∀ᶠ w in 𝓝[HP B] (wq χ c s.1), w ∈ HP B := self_mem_nhdsWithin
  have h5 : ∀ᶠ w in 𝓝[HP B] (wq χ c s.1), GG' cs χ hM o G c w ∈ V := by
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h4] with w h2 h3
    rw [GG_eq cs χ hM o G hc h3]
    exact h2 _
  exact h5

include hM in
/-- **an injective flat map with a real frame gives tube maps with (T0) to (T4)** -/
theorem tube_of_flat (hR : IsRealForm cs χ R) (hG : IsFlat cs χ G) (hi : Function.Injective G) (h1 : RealAt cs χ R G) : ∃ Γ, IsTube cs χ R Γ := by
  obtain ⟨s₁, -⟩ := id h1
  have hfl : ∀ c, Lists χ c → ∀ w ∈ HP B, ∀ e, GG' cs χ hM (G s₁) G c w = oc cs e →
      ∃ g, TFrame cs χ (GG' cs χ hM (G s₁) G c) w e g ∧ ∃ s α, FrameAt cs χ G s α e g := by
    intro c hc w hw e he
    have hT := pt_tube cs χ hM hc hw
    let s : CS χ := ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc hT⟩
    have hsw : wq χ c s.1 = w := (wqH cs χ hM hc).apply_symm_apply w
    have he' : G s = oc cs e := by rw [← he, GG_eq cs χ hM _ G hc hw]
    obtain ⟨g, hg⟩ := hG.2 s (⟨c, hc⟩, Finset.univ) e (by rw [← tube_Ut cs χ hM hc]; exact hT) he'
    refine ⟨g, ⟨he, hg.2.2.1, ?_⟩, s, _, hg⟩
    have hev := hg.2.2.2
    rw [nhds_prod_eq, eventually_prod_iff] at hev ⊢
    obtain ⟨p1, hp1, p2, hp2, hp⟩ := hev
    have h2 := near_pt cs χ hM hc s hp1
    rw [hsw] at h2
    have hHP : ∀ᶠ w' in 𝓝 w, w' ∈ HP B := HP_open.mem_nhds hw
    refine ⟨fun w' => w' ∈ HP B ∧ ∀ h : (wqH cs χ hM hc).symm w' ∈ CS χ, p1 ⟨(wqH cs χ hM hc).symm w', h⟩, hHP.and h2, p2, hp2, ?_⟩
    rintro w' ⟨h3, h4⟩ e' h5 h6
    have hT' := pt_tube cs χ hM hc h3
    have h7 := hp (h4 (tube_CS cs χ hc hT')) h5 (by rw [← GG_eq cs χ hM (G s₁) G hc h3]; exact h6)
    rw [← h7]
    show wm χ (⟨c, hc⟩, Finset.univ) ((wqH cs χ hM hc).symm w') = w'
    rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc hT')]
    exact (wqH cs χ hM hc).apply_symm_apply w'
  refine ⟨GG' cs χ hM (G s₁) G, ⟨?_, fun c hc w hw => ?_, fun c hc w hw e he => ?_, fun c c' k hf w w1 w2 w3 => ?_, fun c d hc hd w hw w' hw' h => ?_, fun c hc e w hw => ?_⟩⟩
  · have hw : (fun _ => Complex.I : B → ℂ) ∈ HP B := fun i => by simp
    obtain ⟨e, he⟩ := oc_surj cs (GG' cs χ hM (G s₁) G O fun _ => Complex.I)
    obtain ⟨g, hg, s, α, hF⟩ := hfl O (lists_O cs χ) _ hw e he.symm
    exact ⟨O, _, e, g, lists_O cs χ, hw, hg, CLMAXI.all_real hM hR hG h1 hF⟩
  · have hT := pt_tube cs χ hM hc hw
    have h2 := GG_lim cs χ hM (G s₁) hG.1 hc ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc hT⟩
    have hsw : wq χ c ((wqH cs χ hM hc).symm w) = w := (wqH cs χ hM hc).apply_symm_apply w
    show Tendsto _ (𝓝[HP B] w) (𝓝 _)
    rw [GG_eq cs χ hM _ G hc hw]
    simp only [hsw] at h2
    exact h2
  · obtain ⟨g, hg, -⟩ := hfl c hc w hw e he
    exact ⟨g, hg⟩
  ·
    have hc := hf.1
    have hc' := hf.2.1
    set z := (wqH cs χ hM hc).symm w with hz
    have hzw : wq χ c z = w := (wqH cs χ hM hc).apply_symm_apply w
    have y1 : q χ c z.2.1 k = 0 := by rw [← wq_im, hzw]; exact w1
    have x1 : q χ c z.1.1 k < 0 := by rw [← wq_re, hzw]; exact w2
    have hN : wq χ c' z = ((Gm cs χ c c').map ((↑) : ℝ → ℂ)).mulVec w := by
      rw [← hzw]
      unfold wq
      rw [cx_mul, ← flip_neg cs χ hM hf z.1.2 x1.le, ← flip_neg cs χ hM hf z.2.2 y1.le]
    have hzS : z ∈ CS χ := by
      refine ⟨c', hc', fun i => (mem_Hhalf _ _).2 ?_⟩
      have hi := congrFun hN i
      rw [Gm_vec cs χ hM hf] at hi
      by_cases h : i = k
      · rw [ite_eq_left h] at hi
        have e1 := congrArg Complex.im hi
        have e2 := congrArg Complex.re hi
        rw [wq_im, Complex.neg_im, w1, neg_zero] at e1
        rw [wq_re, Complex.neg_re] at e2
        exact Or.inr ⟨e1, by rw [e2]; linarith⟩
      · rw [ite_eq_right h] at hi
        have e1 := congrArg Complex.im hi
        rw [wq_im, Complex.add_im, Complex.im_ofReal_mul, w1, mul_zero, add_zero] at e1
        exact Or.inl (by rw [e1]; exact w3 i h)
    refine ⟨G ⟨z, hzS⟩, ?_, ?_⟩
    · have := GG_lim cs χ hM (G s₁) hG.1 hc ⟨z, hzS⟩
      simp only [hzw] at this
      exact this
    · have := GG_lim cs χ hM (G s₁) hG.1 hc' ⟨z, hzS⟩
      simp only [hN] at this
      exact this
  · rw [GG_eq cs χ hM _ G hc hw, GG_eq cs χ hM _ G hd hw'] at h
    have h2 := congrArg Subtype.val (hi h)
    simp only at h2
    have hT := pt_tube cs χ hM hc hw
    have hT' := pt_tube cs χ hM hd hw'
    obtain ⟨e, he⟩ := tube_perm cs χ hM hc hd hT (by rw [h2]; exact hT')
    refine ⟨e, he, ?_⟩
    have e1 : wq χ c ((wqH cs χ hM hc).symm w) = w := (wqH cs χ hM hc).apply_symm_apply w
    have e2 : wq χ d ((wqH cs χ hM hd).symm w') = w' := (wqH cs χ hM hd).apply_symm_apply w'
    rw [← e2, ← h2, he, wq_perm cs χ hM hc, e1]
  · have hT := pt_tube cs χ hM hc hw
    have e1 : wq χ c ((wqH cs χ hM hc).symm w) = w := (wqH cs χ hM hc).apply_symm_apply w
    let s : CS χ := ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc hT⟩
    have hce := lists_perm cs χ hc e
    have e2 : wq χ (c ∘ e) s.1 = w ∘ e := by rw [wq_perm cs χ hM hc]; exact congrArg (· ∘ e) e1
    have hT' : s.1 ∈ Tube χ (c ∘ e) := fun i => by rw [e2]; exact hw (e i)
    rw [← e2, GG_wq cs χ hM _ G hce hT', GG_eq cs χ hM _ G hc hw]

end Conv

theorem unitProof_REDUCE : UNIT_REDUCE := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨act, hF, -, -, -⟩ := flow_main cs χ hM (J_S cs χ hM)
  have k1 : ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsTube cs χ R Γ →
      ∃ G : CS χ → Orb cs, IsFlat cs χ G ∧ Function.Injective G ∧ RealAt cs χ R G ∧ ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1) := by
    intro R Γ hT
    obtain ⟨G, hG⟩ := glue cs χ hM hT hF
    refine ⟨G, glue_flat cs χ hM hT hF hG, glue_inj cs χ hM hT hF hG, glue_real cs χ hM hT hF hG, fun c hc s h => ?_⟩
    rw [hG s 0 c hc (by rw [rot_zero cs χ hF]; exact h), Gt_zero cs χ hF]
  have k2 : TubeStar cs χ ↔ ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : CS χ → Orb cs), IsRealForm cs χ R ∧ IsFlat cs χ G ∧ Function.Injective G ∧ RealAt cs χ R G := by
    constructor
    · rintro ⟨R, Γ, hR, hT⟩
      obtain ⟨G, h1, h2, h3, -⟩ := k1 R Γ hT
      exact ⟨R, G, hR, h1, h2, h3⟩
    · rintro ⟨R, G, hR, h1, h2, h3⟩
      obtain ⟨Γ, hT⟩ := tube_of_flat cs χ hM hR h1 h2 h3
      exact ⟨R, Γ, hR, hT⟩
  refine ⟨fun c c' k hf => ⟨fun i hi => Gm_nn cs χ hM hf hi, fun w i => Gm_vec cs χ hM hf w i⟩, k2, fun hB => ?_⟩
  obtain ⟨m1, m2⟩ := CLMAXI.unitProof_CLMAXI B W M cs hM hB χ
  refine ⟨fun R Γ hR hT => ?_, m2.trans k2.symm⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := k1 R Γ hT
  obtain ⟨Φ, h5, h6⟩ := m1 R G hR h1 h2 h3
  exact ⟨Φ, h6, fun c hc s h => by rw [← h4 c hc s h, h5]⟩

end REDUCE
