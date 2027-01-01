/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TwoOfCos
public import Library.MilnorTools.SmulSimple

@[expose] public section

/-!
# The start section near a vertex, and its formula

HAND PROOF. (1) `rect`. Consider germs of functions with unique continuation on a good set, and a continuous map of a convex neighbourhood of the unit square into this set. Let `k₀` be a section on three sides of the square and `k₁` on the fourth side. If the germs agree at one end of the fourth side, they agree at the other end. The germs along the square form a locally constant sheaf on a convex set, so the section `k₀` extends
over the square, and it agrees with `k₁` along the fourth side by unique continuation.
(2) `tube_of`: if `y` is near the vertex and the root forms of its components, turned by the angles `ang a`, are in a fixed sector of the right half-plane, then `y` is in the tube of `W`. The turned forms at `y` are near a positive multiple of the given numbers, and a number that is near a number of a sector has a positive real part (`re_near`, `near_inv`).
(3) The facet of the hub belongs to all points near a point of the belt (`hub_near`). So near such a point the function `-i t_A` is a section: a local section plus an element of the real form, by the formula of the chart on the facet `A` (`belt_sec`).
(4) `unitProof_SECT`. The set `S`, the tube of the components intersected with a small ball, is open and convex, and all its points are regular. So a section near one of its points extends to `S`. If no good belt parameter `v` has its whole path in the ball, any section on `S` is enough, because the formula has no case to satisfy. If there is a good `v₀`, take the section `h₀` on `S` that near the end of the path of `v₀` is `-i t_A` plus the start
function `g₀`; by (2) `g₀` is in the real form there. For another good `v₁`, join `v₀` and `v₁` by a segment, and apply (1) to the square of the parameters `(t, s)`, with a radial retraction that keeps the image in the ball. On three sides the section is `h₀ - g₀`, and on the fourth side it is `-i t_A`. So the formula for `h₀` holds also at `v₁`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM


set_option maxHeartbeats 1000000

open Topology Filter

section Part2

namespace SECTU

section Rect

variable {X : Type*} [TopologicalSpace X]

/-- the germ class of `k` at `u`, as a set of functions -/
def cg (u : X) (k : X → ℂ) : Set (X → ℂ) := {k' | k' =ᶠ[𝓝 u] k}

theorem cg_iff {u : X} {k k' : X → ℂ} : cg u k = cg u k' ↔ k =ᶠ[𝓝 u] k' := by
  constructor
  · intro h
    have : k ∈ cg u k' := h ▸ (EventuallyEq.refl _ k : k ∈ cg u k)
    exact this
  · intro h; ext g; exact ⟨fun h' => EventuallyEq.trans h' h, fun h' => EventuallyEq.trans h' h.symm⟩

/-- **THE RECTANGLE**: a sheaf with unique continuation on the good set `N`, a map `f` of a convex neighbourhood `Ω` of the square into `N`; `k₀` is a section on three sides, `k₁` on the fourth side; if the germs are equal at one end of the fourth side, they are equal at the other end -/
theorem rect {N : Set X} {G : X → (X → ℂ) → Prop} (opn : ∀ u ∈ N, ∀ h, G u h → ∀ᶠ y in 𝓝 u, y ∈ N → G y h)
    (ball : ∀ u ∈ N, ∃ V ∈ 𝓝 u, ∀ y ∈ V, y ∈ N → ∀ h, G y h → ∃ h', (∀ z ∈ V, z ∈ N → G z h') ∧ h' =ᶠ[𝓝 y] h)
    (uniq : ∀ u ∈ N, ∀ h h', G u h → G u h' → (∃ᶠ y in 𝓝 u, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 u] h') {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hsq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω)
    {f : ℝ × ℝ → X} (hf : ContinuousOn f Ω) (hN : ∀ e ∈ Ω, f e ∈ N) {k₀ k₁ : X → ℂ} (h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, G (f (t, 0)) k₀) (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G (f (0, s)) k₀) (h3 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G (f (1, s)) k₀)
    (h4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, G (f (t, 1)) k₁) (h5 : k₀ =ᶠ[𝓝 (f (0, 1))] k₁) : k₀ =ᶠ[𝓝 (f (1, 1))] k₁ := by
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have fc : ∀ e ∈ Ω, Tendsto f (𝓝 e) (𝓝 (f e)) := fun e he => hf.continuousAt (hΩ.mem_nhds he)
  let GE : ℝ × ℝ → (ℝ × ℝ → Set (X → ℂ)) → Prop := fun e H => ∃ k, G (f e) k ∧ ∀ᶠ e' in 𝓝 e, H e' = cg (f e') k
  have germE : ∀ x ∈ Ω, ∀ h h' : ℝ × ℝ → Set (X → ℂ), h =ᶠ[𝓝 x] h' → GE x h → GE x h' := fun x _ h h' e ⟨k, a, b⟩ => ⟨k, a, by filter_upwards [e, b] with y y1 y2; rw [← y1, y2]⟩
  have opnE : ∀ x ∈ Ω, ∀ h, GE x h → ∀ᶠ y in 𝓝 x, GE y h := fun x hx h ⟨k, a, b⟩ => by
    filter_upwards [(fc x hx).eventually (opn _ (hN x hx) k a), b.eventually_nhds, hΩ.mem_nhds hx] with y y1 y2 y3
    exact ⟨k, y1 (hN y y3), y2⟩
  have uniqE : ∀ x ∈ Ω, ∀ h h', GE x h → GE x h' → (∃ᶠ y in 𝓝 x, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 x] h' := fun x hx h h' ⟨k, a, b⟩ ⟨k', a', b'⟩ hfr => by
    have e : k =ᶠ[𝓝 (f x)] k' := by
      refine uniq _ (hN x hx) k k' a a' ((fc x hx).frequently ((hfr.and_eventually (b.and b')).mono fun y ⟨y1, y2, y3⟩ => ?_))
      exact cg_iff.1 (by rw [← y2, ← y3]; exact y1.self_of_nhds)
    filter_upwards [b, b', (fc x hx).eventually e.eventuallyEq_nhds] with y y1 y2 y3
    rw [y1, y2]; exact cg_iff.2 y3
  have ballE : ∀ x ∈ Ω, ∃ V ∈ 𝓝 x, ∀ y ∈ V, y ∈ Ω → ∀ h, GE y h → ∃ h', (∀ z ∈ V, z ∈ Ω → GE z h') ∧ h' =ᶠ[𝓝 y] h := fun x hx => by
    obtain ⟨V, hV, hb⟩ := ball _ (hN x hx)
    refine ⟨f ⁻¹' V, fc x hx hV, fun y hy hyΩ h ⟨k, a, b⟩ => ?_⟩
    obtain ⟨k', c1, c2⟩ := hb (f y) hy (hN y hyΩ) k a
    refine ⟨fun e => cg (f e) k', fun z hz hzΩ => ⟨k', c1 _ hz (hN z hzΩ), Eventually.of_forall fun _ => rfl⟩, ?_⟩
    filter_upwards [b, (fc y hyΩ).eventually c2.eventuallyEq_nhds] with e e1 e2
    rw [e1]; exact cg_iff.2 e2
  have mk : ∀ {e k}, G (f e) k → GE e fun e' => cg (f e') k := fun {e k} h => ⟨k, h, Eventually.of_forall fun _ => rfl⟩
  have m00 : ((0 : ℝ), (0 : ℝ)) ∈ Ω := hsq ⟨i0, i0⟩
  obtain ⟨H, H1, H2⟩ := GEN.tors (G := GE) hΩ germE opnE ballE uniqE (hc.starConvex m00) m00 (mk (h1 0 i0))
  have pA : IsPreconnected ((fun t : ℝ => (t, (0 : ℝ))) '' Set.Icc 0 1) := isPreconnected_Icc.image _ (by fun_prop)
  have pB : IsPreconnected ((fun s : ℝ => ((0 : ℝ), s)) '' Set.Icc 0 1) := isPreconnected_Icc.image _ (by fun_prop)
  have pC : IsPreconnected ((fun s : ℝ => ((1 : ℝ), s)) '' Set.Icc 0 1) := isPreconnected_Icc.image _ (by fun_prop)
  have pD : IsPreconnected ((fun t : ℝ => (t, (1 : ℝ))) '' Set.Icc 0 1) := isPreconnected_Icc.image _ (by fun_prop)
  have sA : (fun t : ℝ => (t, (0 : ℝ))) '' Set.Icc 0 1 ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hsq ⟨ht, i0⟩
  have sB : (fun s : ℝ => ((0 : ℝ), s)) '' Set.Icc 0 1 ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hsq ⟨i0, ht⟩
  have sC : (fun s : ℝ => ((1 : ℝ), s)) '' Set.Icc 0 1 ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hsq ⟨i1, ht⟩
  have sD : (fun t : ℝ => (t, (1 : ℝ))) '' Set.Icc 0 1 ⊆ Ω := by rintro _ ⟨t, ht, rfl⟩; exact hsq ⟨ht, i1⟩
  have eA := GEN.eqon (G := GE) uniqE pA sA (fun x hx => H1 x (sA hx)) (h' := fun e => cg (f e) k₀) (by rintro _ ⟨t, ht, rfl⟩; exact mk (h1 t ht)) ⟨0, i0, rfl⟩ H2
  have eB := GEN.eqon (G := GE) uniqE pB sB (fun x hx => H1 x (sB hx)) (h' := fun e => cg (f e) k₀) (by rintro _ ⟨t, ht, rfl⟩; exact mk (h2 t ht)) ⟨0, i0, rfl⟩ H2
  have eC := GEN.eqon (G := GE) uniqE pC sC (fun x hx => H1 x (sC hx)) (h' := fun e => cg (f e) k₀) (by rintro _ ⟨t, ht, rfl⟩; exact mk (h3 t ht)) (y := (1, 0)) ⟨0, i0, rfl⟩ (eA (1, 0) ⟨1, i1, rfl⟩)
  have e01 : H =ᶠ[𝓝 ((0 : ℝ), (1 : ℝ))] fun e => cg (f e) k₁ := by
    refine (eB (0, 1) ⟨1, i1, rfl⟩).trans ?_
    filter_upwards [(fc _ (hsq ⟨i0, i1⟩)).eventually h5.eventuallyEq_nhds] with e he
    exact cg_iff.2 he
  have eD := GEN.eqon (G := GE) uniqE pD sD (fun x hx => H1 x (sD hx)) (h' := fun e => cg (f e) k₁) (by rintro _ ⟨t, ht, rfl⟩; exact mk (h4 t ht)) (y := (0, 1)) ⟨0, i0, rfl⟩ e01
  have a1 := (eC (1, 1) ⟨1, i1, rfl⟩).self_of_nhds
  have a2 := (eD (1, 1) ⟨1, i1, rfl⟩).self_of_nhds
  exact cg_iff.1 (a1.symm.trans a2)

end Rect

end SECTU

end Part2

open Topology Filter

section Part1

namespace SECTU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn S4At IsLocC)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- a number near a number of a sector has a positive real part -/
theorem re_near {K : ℝ} (hK : 0 ≤ K) {w x : ℂ} (h1 : 0 < w.re) (h2 : |w.im| ≤ K * w.re) (h : ‖x - w‖ ≤ ‖w‖ / (2 + K)) : 0 < x.re := by
  have h3 : ‖w‖ ≤ (1 + K) * w.re := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_pos h1]; nlinarith
  have h4 : ‖w‖ / (2 + K) < w.re := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h5 := (Complex.abs_re_le_norm (x - w)).trans h
  rw [Complex.sub_re] at h5
  linarith [(abs_le.1 h5).1]

/-- `x` with `‖b - t x‖ ≤ δ t ‖x‖`, `δ = 1/(3 + K)`, is near `b/t` -/
theorem near_inv {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) {b x : ℂ} (h : ‖b - (t : ℂ) * x‖ ≤ t / (3 + K) * ‖x‖) : ‖x - (t : ℂ)⁻¹ * b‖ ≤ ‖(t : ℂ)⁻¹ * b‖ / (2 + K) := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have h1 : ‖x - (t : ℂ)⁻¹ * b‖ ≤ ‖x‖ / (3 + K) := by
    have : x - (t : ℂ)⁻¹ * b = -((t : ℂ)⁻¹ * (b - (t : ℂ) * x)) := by field_simp; ring
    rw [this, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
    calc t⁻¹ * ‖b - (t : ℂ) * x‖ ≤ t⁻¹ * (t / (3 + K) * ‖x‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 ht.le)
      _ = ‖x‖ / (3 + K) := by field_simp
  have h2 : ‖x‖ ≤ ‖(t : ℂ)⁻¹ * b‖ + ‖x - (t : ℂ)⁻¹ * b‖ := by
    have := norm_add_le ((t : ℂ)⁻¹ * b) (x - (t : ℂ)⁻¹ * b)
    rwa [add_sub_cancel] at this
  rw [le_div_iff₀ (by linarith)]
  rw [le_div_iff₀ (by linarith)] at h1
  nlinarith

section Tub

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

theorem ctr_im' (m : ℕ) (b : Bool) : (ctr m b).im = if b then -(Real.pi * m / 2) else 0 := by
  cases b
  · simp [ctr]
  · have h : (centre m 0).im = (((0 : ℕ) : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    unfold ctr; simp only [ite_true]; rw [h]; push_cast; ring

/-- **THE TUBE**: if `y` is near `z`, and the root forms of `p_a(y)`, turned by `ang a`, are in a sector, then `y` is in the tube of `W` -/
theorem tube_of {ω q ω' q' t₀ p₀ z p} {C : ℂ} {ci : ℝ} (D : Dat cs χ m i P ω q ω' q' t₀ p₀) (hp : p = fun a => turn cs χ m C (P a) (p₀ a)) (hC : C = (ci : ℂ) + ctr m (χ.colour i)) (hz : z = lam χ m C • cv (ω i)) {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ y in 𝓝 z, (∀ a, ∀ l : P a, 0 < (Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p a y)).re ∧
      |(Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p a y)).im| ≤ K * (Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p a y)).re) → y ∈ tube M := by
  subst hp hz
  have hk0 : 0 < kap χ m := by unfold kap; positivity
  have hka0 : ∀ a, 0 < kap (pchi χ (P a)) m := fun a => by unfold kap; positivity
  have hkc : (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = ((kap χ m : ℝ) : ℂ) := by unfold kap; push_cast; rfl
  have hkac : ∀ a, (((m : ℂ) * ((pchi χ (P a)).order : ℂ) + 2) / 2) = ((kap (pchi χ (P a)) m : ℝ) : ℂ) := fun a => by unfold kap; push_cast; rfl
  have hCi : C.im = if χ.colour i then -(Real.pi * m / 2) else 0 := by rw [hC, Complex.add_im, Complex.ofReal_im, zero_add, ctr_im']
  obtain ⟨-, g2, -⟩ := VROT.unitProof_ROT3 B W M cs χ m i r P ω q ω' q' _ _ D
  have h0 : ∀ᶠ y in 𝓝 (lam χ m C • cv (ω i)), 0 < (pr M (simpleRoot i) y).re := by
    have e : pr M (simpleRoot i) (lam χ m C • cv (ω i)) = lam χ m C := by
      have hj : pr M (simpleRoot i) (cv (ω i)) = 1 := by
        rw [CLSOL.pr_cv]
        exact (congrArg (fun r : ℝ => (r : ℂ)) ((D.wt i i).trans (by simp))).trans Complex.ofReal_one
      rw [map_smul, hj, smul_eq_mul, mul_one]
    refine (Complex.continuous_re.comp (pr M (simpleRoot i)).continuous).continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < (pr M (simpleRoot i) (lam χ m C • cv (ω i))).re
    rw [e]; unfold VROT.lam
    rw [hkc, Complex.exp_re, Complex.div_ofReal_im]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have h1 : |C.im / kap χ m| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
      refine lt_of_le_of_lt ?_ g2
      rw [hCi]; split_ifs
      · rw [abs_neg, abs_of_nonneg (by positivity)]
      · rw [abs_zero]; positivity
    exact abs_lt.1 h1
  have h2 : ∀ᶠ y in 𝓝 (lam χ m C • cv (ω i)), ∀ a, ∀ l : P a, ‖pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a (lam χ m (-C) • y)) - (t₀ a : ℂ) * pr M (simpleRoot l.1) (lam χ m (-C) • y)‖ ≤ t₀ a / (3 + K) * ‖pr M (simpleRoot l.1) (lam χ m (-C) • y)‖ :=
    eventually_all.2 fun a => eventually_all.2 fun l => (VROT.tend C _).eventually (VROT.ratio (D.loc a) l (div_pos (D.loc a).pos (by linarith)))
  filter_upwards [h0, h2] with y y0 y1 hy l
  by_cases hl : l = i
  · rw [hl]; exact y0
  obtain ⟨a, ha⟩ := (D.comps.cover l).1 (by simpa using hl)
  obtain ⟨h3, h4⟩ := hy a ⟨l, ha⟩
  have h5 := near_inv hK (D.loc a).pos (y1 a ⟨l, ha⟩)
  set x := pr M (simpleRoot l) (lam χ m (-C) • y) with hx
  set b := pr (F13.restrictMatrix M (P a)) (simpleRoot ⟨l, ha⟩) (p₀ a (lam χ m (-C) • y)) with hb
  have e1 : pr M (simpleRoot l) y = lam χ m C * x := by rw [hx, map_smul, smul_eq_mul, ← mul_assoc, VROT.lam_mul, one_mul]
  have e2 : pr (F13.restrictMatrix M (P a)) (simpleRoot ⟨l, ha⟩) (turn cs χ m C (P a) (p₀ a) y) = lam (pchi χ (P a)) m C * b := by
    unfold VROT.turn; rw [map_smul, smul_eq_mul]
  rw [e2] at h3 h4
  set w := Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * (lam (pchi χ (P a)) m C * b) with hw
  set ρ : ℝ := (t₀ a)⁻¹ * Real.exp (C.re / kap χ m - C.re / kap (pchi χ (P a)) m) with hρ
  have ρ0 : 0 < ρ := mul_pos (inv_pos.2 (D.loc a).pos) (Real.exp_pos _)
  have e3 : lam χ m C * ((t₀ a : ℂ)⁻¹ * b) = (ρ : ℂ) * w := by
    have e4 : lam χ m C = ((Real.exp (C.re / kap χ m - C.re / kap (pchi χ (P a)) m) : ℝ) : ℂ) * (Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * lam (pchi χ (P a)) m C) := by
      unfold VROT.lam
      rw [hkc, hkac, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hk1 := hk0.ne'
      have hk2 := (hka0 a).ne'
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.div_ofReal_re]; ring
      · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.div_ofReal_im]
        rw [hCi]; unfold ang; split_ifs <;> ring
    rw [e4, hw, hρ]; push_cast; ring
  have h6 : ‖pr M (simpleRoot l) y - (ρ : ℂ) * w‖ ≤ ‖(ρ : ℂ) * w‖ / (2 + K) := by
    rw [e1, ← e3, ← mul_sub, norm_mul, norm_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
  refine re_near hK (w := (ρ : ℂ) * w) ?_ ?_ h6
  · rw [Complex.re_ofReal_mul]; exact mul_pos ρ0 h3
  · rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ρ0]; nlinarith

/-- `g₀ ∈ R` at the points of the tube -/
theorem g0_mem {R Hb ω q c d x} (D : BD cs χ st m R Hb (χ.colour i) ω q c d x) (hm : Odd m) {e : Reg cs} (he : vc cs e.1 ∈ tube M) : RSTART.g0 m (χ.colour i) (c i) (q i) ∈ R e := by
  refine (D.span e he _).2 ?_
  have hc : ∃ s : ℝ, Complex.exp (-ctr m (χ.colour i)) = (s : ℂ) * uS χ m i := by
    unfold ODDPLAN.uS
    cases h : χ.colour i
    · exact ⟨1, by simp [ctr]⟩
    · refine ⟨1, ?_⟩
      have e1 : -ctr m true = (m : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) := by
        unfold ctr ODDPLAN.centre; simp only [ite_true]; push_cast; ring
      rw [e1, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]; simp
  obtain ⟨s, hs⟩ := hc
  refine ⟨Pi.single i (s * c i), Eventually.of_forall fun y => ?_⟩
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk]; simp) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  unfold RSTART.g0; rw [hs]; push_cast; ring

/-- the angle is smaller than `π/2` -/
theorem ang_lt {ω q ω' q' t₀ p₀} (D : Dat cs χ m i P ω q ω' q' t₀ p₀) (a : Fin r) : 0 < Real.cos (ang χ m i (P a)) := by
  obtain ⟨-, g2, g3⟩ := VROT.unitProof_ROT3 B W M cs χ m i r P ω q ω' q' _ _ D
  have g3 := g3 a
  have hk0 : 0 < kap χ m := by unfold kap; positivity
  have hka0 : 0 < kap (pchi χ (P a)) m := by unfold kap; positivity
  have h1 : Real.pi * m / 2 * (1 / kap χ m) < Real.pi / 2 := by rw [mul_one_div, div_lt_iff₀ hk0]; exact g2
  have h2 : Real.pi * m / 2 * (1 / kap (pchi χ (P a)) m) < Real.pi / 2 := by rw [mul_one_div, div_lt_iff₀ hka0]; exact g3
  have h3 : 0 ≤ Real.pi * m / 2 * (1 / kap χ m) := by positivity
  have h4 : 0 ≤ Real.pi * m / 2 * (1 / kap (pchi χ (P a)) m) := by positivity
  unfold ang; split_ifs
  · exact Real.cos_pos_of_mem_Ioo ⟨by rw [mul_sub]; linarith, by rw [mul_sub]; linarith⟩
  · simp

end Tub

end SECTU

end Part1

open Topology Filter

section Part3

namespace SECTU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn S4At IsLocC)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Belt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- `R` is closed under the minus sign -/
theorem rneg {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : (fun y => -f y) ∈ R e := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds f).1 hf
  refine (hq.self_of_nhds _).2 ⟨fun k => -c k, ?_⟩
  filter_upwards [hc] with y hy
  rw [hy, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

section H

variable {Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))} {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} {y' : ∀ a, ℤ × P a → P a →₀ ℝ} {f' : ∀ a, ℤ → F13.parabolic cs (P a)} {A' : ∀ a, Set (Set ((ℤ × P a) × (P a →₀ ℝ)))} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {xl : B → ℤ × B} {j : B}

include hM hst hm2 hP hs in
/-- the facet of the hub is a facet at `v_i`, and its parts are the facets of the hub -/
theorem hub_fac (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) :
    A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A ∧ ∀ a, (FANVM.lnk χ hm2 hP hs i κ τ 1 a A : Set (Vx (P a))) = A' a := by
  have h1 : ∀ a, A' a ∈ Fcs (pchi χ (P a)) (s' a) m := fun a => fct_mem _ (hP.irr a) (by omega) (hs a) (U.fct' a)
  have h2 : Star χ st m i κ τ 1 A' ∈ {A | A ∈ Fcs χ st m ∧ vt χ st m i 1 ∈ A} := (hF 1).1.mapsTo h1
  rw [← U.star] at h2
  exact ⟨(mem_Fs hM χ (by omega) hst).2 h2.1, h2.2, fun a => FANVM.lnk_star χ hm2 hP hs hF h1 U.star.symm a⟩

include hM hst in
/-- **THE FACET OF THE HUB BELONGS TO ALL POINTS NEAR A POINT OF THE BELT** -/
theorem hub_near (hF : FACETS cs χ st m i P s' κ τ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a)) :
    ∀ᶠ u' in 𝓝 (UU (cs := cs) m (χ.colour i) x' v 1), AtL χ hm2 hP hs κ τ A (fp cs Φ u') := by
  obtain ⟨-, -, h3⟩ := hub_fac hM χ hm2 hst hP hs κ τ hF U
  refine eventually_all.2 fun a => ?_
  have h4 := U.flat a (v a) (hv a)
  have hE : Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) (by omega) (hs a) _ _
  have hFc := U.fct' a
  rw [← h3 a] at h4 hFc
  have h5 := LIFTM.star_near (hP.irr a) (pchi χ (P a)) (hs a) hm2 hFc hE h4 fun l => by rw [Complex.ofReal_re]; exact hv a l
  have e1 : (vcH (pcs cs (P a))).symm (UU (cs := cs) m (χ.colour i) x' v 1 a) = (x' a (v a, sgc m (χ.colour i))).1 := by
    show (vcH (pcs cs (P a))).symm (vc (pcs cs (P a)) (x' a (v a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1) = _
    rw [Complex.ofReal_one, one_mul, VTX.symm_vc]
  have h6 : Tendsto (fun u : US P => Φ a ((vcH (pcs cs (P a))).symm (u a))) (𝓝 (UU (cs := cs) m (χ.colour i) x' v 1)) (𝓝 (Φ a (x' a (v a, sgc m (χ.colour i))).1)) := by
    rw [← e1]
    exact ((Φ a).continuous.comp ((vcH (pcs cs (P a))).symm.continuous.comp (continuous_apply a))).tendsto _
  filter_upwards [h6.eventually h5] with u' h9
  obtain ⟨w', h7, -⟩ := h9
  obtain ⟨B', h8, -⟩ := HOLREGM.flat_qt (hP.irr a) (pchi χ (P a)) hm2 (hs a) hFc hE h7
  exact ⟨B', h8⟩

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

/-- **`-i t_A` IS A SECTION AT THE POINTS OF THE BELT** -/
theorem belt_sec (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) (U : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j) {v : ∀ a, P a → ℝ} (hv : ∀ a, v a ∈ Orth (P a))
    (G : Gd cs R R' p ξ (UU (cs := cs) m (χ.colour i) x' v 1)) : SC (UU (cs := cs) m (χ.colour i) x' v 1) fun u' => -(Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u')) := by
  obtain ⟨h, H⟩ := ls hM χ hm2 hst hP hs hF hW (by omega) hR hS G
  obtain ⟨x, hx⟩ := G.x
  obtain ⟨a1, a2, -⟩ := hub_fac hM χ hm2 hst hP hs κ τ hF U
  have h1 := hub_near hM χ hm2 hst hP hs κ τ hF U hv
  have H0 := H
  obtain ⟨-, x₁, hx₁, h2⟩ := H0
  obtain ⟨g, hg, h3⟩ := h2 A a1 a2 h1.self_of_nhds
  have H' := sc_add hM χ hm2 hst hP hs hR G H hx₁ (rneg χ hR hg)
  refine sc_germ hM χ hm2 hst hP hs ?_ H'
  filter_upwards [h1, h3] with u' b1 b2
  have := b2 b1
  show h u' + -g (ξ u') = _
  rw [← this]; ring

end H

end Belt

end SECTU

end Part3

open Topology Filter

section Part4

namespace SECTU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn S4At IsLocC)

open ODDPLAN VTX REGKSEAM RSTART

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}

/-- the radial retraction to the ball of radius `ρ` -/
noncomputable def rr (ρ : ℝ) (u : US P) : ℝ := ρ / max ρ ‖u‖

theorem rr_pos {ρ : ℝ} (h : 0 < ρ) (u : US P) : 0 < rr ρ u := div_pos h (lt_max_of_lt_left h)

theorem rr_one {ρ : ℝ} (h : 0 < ρ) {u : US P} (hu : ‖u‖ ≤ ρ) : rr ρ u = 1 := by unfold rr; rw [max_eq_left hu, div_self h.ne']

theorem rr_norm {ρ : ℝ} (h : 0 < ρ) (u : US P) : ‖((rr ρ u : ℝ) : ℂ) • u‖ ≤ ρ := by
  have h1 : 0 < max ρ ‖u‖ := lt_max_of_lt_left h
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (rr_pos h u).le]; unfold rr
  rw [div_mul_eq_mul_div, div_le_iff₀ h1]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) h.le

theorem rr_cont {ρ : ℝ} (h : 0 < ρ) : Continuous fun u : US P => ((rr ρ u : ℝ) : ℂ) • u := by
  refine Continuous.smul (Complex.continuous_ofReal.comp ?_) continuous_id
  exact continuous_const.div (continuous_const.max continuous_norm) fun u => (lt_max_of_lt_left h).ne'

/-- the chamber tube is open and convex, and its points are regular -/
theorem tu_open : IsOpen (TU M P) := by
  have : TU M P = ⋂ a, ⋂ b : P a, {u : US P | 0 < (CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b) (u a)).re} := by ext u; simp [TU]
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (Complex.continuous_re.comp ((CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b)).continuous.comp (continuous_apply a)))

theorem tu_conv : Convex ℝ (TU M P) := fun u hu v hv s t hs ht hst a b => by
  have e : CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b) ((s • u + t • v) a) = (s : ℂ) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b) (u a) + (t : ℂ) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b) (v a) := by
    have : (s • u + t • v) a = (s : ℂ) • u a + (t : ℂ) • v a := by funext k; simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h1 := hu a b
  have h2 := hv a b
  rcases hs.lt_or_eq with h | h
  · have := mul_pos h h1; have := mul_nonneg ht h2.le; linarith
  · rw [← h] at hst ⊢; rw [zero_add] at hst; rw [hst]; linarith

theorem tu_reg (hP : Comps M {i} P) {u : US P} (hu : u ∈ TU M P) : URg cs u := by
  have h1 : (pU cs hP).symm u ∈ CLSHEET.CT (cJ cs i) := (ctU hP _).2 (by rw [(pU cs hP).apply_symm_apply]; exact hu)
  have := (regU hP _).1 (CLSHEET.CT_reg _ h1)
  rwa [(pU cs hP).apply_symm_apply] at this

theorem urg_smul {u : US P} (hu : URg cs u) {t : ℂ} (ht : t ≠ 0) : URg cs (t • u) := fun c b hb => by
  show CLFOLDOPP.pr _ b (t • u c) ≠ 0
  rw [map_smul]; exact smul_ne_zero ht (hu c b hb)

theorem uu_reg (m : ℕ) (b : Bool) (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (v : ∀ a, P a → ℝ) (s : ℝ) : URg cs (UU (cs := cs) m b x' v s) :=
  fun c b' hb => (VTX.reg_pr _).1 (x' c _).2 b' hb

/-- the sector condition of the tube claim at the point `u` of `U` -/
def NS (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (i : B) (K : ℝ) (u : US P) : Prop := ∀ a, ∀ l : P a, 0 < (Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re ∧
      |(Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).im| ≤ K * (Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re

theorem ns_smul {χ : Bicolouring cs} {m : ℕ} {K t : ℝ} (ht : 0 < t) {u : US P} (h : NS cs χ m i K u) : NS cs χ m i K ((t : ℂ) • u) := fun a l => by
  obtain ⟨h1, h2⟩ := h a l
  have e : Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (((t : ℂ) • u) a) = (t : ℂ) * (Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)) := by
    show _ * CLFOLDOPP.pr _ _ ((t : ℂ) • u a) = _
    rw [map_smul, smul_eq_mul]; ring
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos ht]
  exact ⟨mul_pos ht h1, by nlinarith⟩

theorem tu_smul {t : ℝ} (ht : 0 < t) {u : US P} (h : u ∈ TU M P) : (t : ℂ) • u ∈ TU M P := fun a l => by
  show 0 < (CLFOLDOPP.pr _ _ ((t : ℂ) • u a)).re
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos ht (h a l)

end Main

theorem unitProof_SECT : UNIT_SECT := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ
  have hm1 : 1 ≤ m := by omega
  have hR := H.real
  let K : ℝ := |KK m| + ∑ a, |Real.tan (ang χ m i (P a))|
  have hK0 : 0 ≤ K := by positivity
  have hK1 : KK m ≤ K := (le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hK2 : ∀ a, |Real.tan (ang χ m i (P a))| ≤ K := fun a => (Finset.single_le_sum (f := fun a => |Real.tan (ang χ m i (P a))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hct : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have hDn : ∀ᶠ u in 𝓝 (0 : US P), (URg cs u → Gd cs R R' p ξ u) ∧ (NS cs χ m i K u → ξ u ∈ tube M) := by
    filter_upwards [gd_near χ hm1 hLo hξ hP, hct.eventually (tube_of D.dat D.hp D.hC D.hz hK0), hξ.sec] with u h1 h2 h3
    exact ⟨h1, fun h => h2 fun a l => by rw [h3 a]; exact h a l⟩
  obtain ⟨D', hD, hDo, hD0⟩ := eventually_nhds_iff.1 hDn
  have hD1 := fun u hu => (hD u hu).1
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.isOpen_iff.1 hDo 0 hD0
  let ρ : ℝ := ρ₂ / 2
  have hρ : 0 < ρ := half_pos hρ₂
  have hbD : ∀ u : US P, ‖u‖ ≤ ρ → u ∈ D' ∧ u ∈ Metric.ball (0 : US P) ρ₂ := fun u hu => by
    have : u ∈ Metric.ball (0 : US P) ρ₂ := by rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hu (half_lt_self hρ₂)
    exact ⟨hball this, this⟩
  have addg : ∀ u ∈ D', URg cs u → NS cs χ m i K u → ∀ h, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u (fun u' => h u' + RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u')) ∧
      Sc hM χ hm2 hst hP hs κ τ R Φ ξ u (fun u' => h u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u')) := fun u hu hur hn h hh => by
    have G := hD1 u hu hur
    obtain ⟨e, he⟩ := G.x
    have g := g0_mem D.bd hm (e := e) (by rw [he]; exact (hD u hu).2 hn)
    exact ⟨sc_add hM χ hm2 hst hP hs hR G hh he g, sc_add hM χ hm2 hst hP hs hR G hh he (rneg χ hR g)⟩
  let k₁ : US P → ℂ := fun u' => -(Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u'))
  let Gv : (∀ a, P a → ℝ) → Prop := fun v => ∀ a, Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) (ang χ m i (P a)) (q' a) (c' a) (x' a) (v a)
  have gT : ∀ v, Gv v → ∀ s ∈ Set.Icc (0 : ℝ) 1, UU (cs := cs) m (χ.colour i) x' v s ∈ TU M P ∧ NS cs χ m i K (UU (cs := cs) m (χ.colour i) x' v s) := fun v hv s hs' => by
    refine ⟨fun a l => (((hv a).2 s hs').1 l).1, fun a l => ?_⟩
    have h1 := ((hv a).2 s hs').2.1 l
    rw [map_smul, smul_eq_mul] at h1
    exact ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_right hK1 h1.1.le)⟩
  let S : Set (US P) := TU M P ∩ Metric.ball 0 ρ₂
  have hSo : IsOpen S := tu_open.inter Metric.isOpen_ball
  have hSc : Convex ℝ S := tu_conv.inter (convex_ball _ _)
  have hSD : ∀ u ∈ S, u ∈ D' ∧ URg cs u := fun u hu => ⟨hball hu.2, tu_reg hP hu.1⟩
  have ex : ∀ y₀ ∈ S, ∀ h, Sc hM χ hm2 hst hP hs κ τ R Φ ξ y₀ h → ∃ h₀, (∀ u ∈ S, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) ∧ h₀ =ᶠ[𝓝 y₀] h := fun y₀ hy₀ h hh => by
    obtain ⟨h₀, a1, a2, -⟩ := sc_ext hM χ hm2 hst hP hs hF hW hm1 hR hS hDo hD1 hSo hSD (hSc.starConvex hy₀) hy₀ hh
    exact ⟨h₀, a1, a2⟩
  have near : ∀ {h₀ : US P → ℂ}, (∀ u ∈ S, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) → ∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀ := fun {h₀} h => by
    filter_upwards [Metric.ball_mem_nhds (0 : US P) hρ₂] with u hu hT; exact h u ⟨hT, hu⟩
  by_cases hg : ∃ v, Gv v ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, UU (cs := cs) m (χ.colour i) x' v s ∈ Metric.ball (0 : US P) ρ
  swap
  ·
    have : ∃ h₀, ∀ u ∈ S, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀ := by
      by_cases hne : S.Nonempty
      · obtain ⟨y₀, hy₀⟩ := hne
        obtain ⟨h, hh⟩ := ls hM χ hm2 hst hP hs hF hW hm1 hR hS (hD1 _ (hSD _ hy₀).1 (hSD _ hy₀).2)
        obtain ⟨h₀, a1, -⟩ := ex y₀ hy₀ h hh
        exact ⟨h₀, a1⟩
      · exact ⟨0, fun u hu => absurd ⟨u, hu⟩ hne⟩
    obtain ⟨h₀, a1⟩ := this
    exact ⟨h₀, near a1, Metric.ball 0 ρ, Metric.ball_mem_nhds _ hρ, fun v hv hs' => absurd ⟨v, hv, hs'⟩ hg⟩
  obtain ⟨v₀, hv₀, hs₀⟩ := hg
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have bn : ∀ {u : US P}, u ∈ Metric.ball (0 : US P) ρ → ‖u‖ ≤ ρ := fun h => (mem_ball_zero_iff.1 h).le
  have hy₀ : UU (cs := cs) m (χ.colour i) x' v₀ 1 ∈ S := ⟨(gT v₀ hv₀ 1 i1).1, (hbD _ (bn (hs₀ 1 i1))).2⟩
  have b0 := belt_sec hM χ hm2 hst hP hs κ τ hF hW hR hS U (fun a => (hv₀ a).1) (hD1 _ (hSD _ hy₀).1 (hSD _ hy₀).2)
  obtain ⟨h₀, a1, a2⟩ := ex _ hy₀ _ (addg _ (hSD _ hy₀).1 (hSD _ hy₀).2 (gT v₀ hv₀ 1 i1).2 _ b0).1
  refine ⟨h₀, near a1, Metric.ball 0 ρ, Metric.ball_mem_nhds _ hρ, fun v₁ hv₁ hs₁ => ?_⟩
  let k₀ : US P → ℂ := fun u' => h₀ u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u')
  let V : ℝ × ℝ → ∀ a, P a → ℝ := fun e a => v₀ a + e.1 • (v₁ a - v₀ a)
  let φ : ℝ × ℝ → US P := fun e => UU (cs := cs) m (χ.colour i) x' (V e) e.2
  let g : ℝ × ℝ → US P := fun e => ((rr ρ (φ e) : ℝ) : ℂ) • φ e
  let Ω : Set (ℝ × ℝ) := {e | (∀ a, V e a ∈ Orth (P a)) ∧ (e.2 : ℂ) * sgc m (χ.colour i) ∈ Strip m}
  have hΩo : IsOpen Ω := by
    have h1 : IsOpen {e : ℝ × ℝ | ∀ a, V e a ∈ Orth (P a)} := by
      have : {e : ℝ × ℝ | ∀ a, V e a ∈ Orth (P a)} = ⋂ a, (fun e => V e a) ⁻¹' Orth (P a) := by ext e; simp
      rw [this]; exact isOpen_iInter_of_finite fun a => orth_open.preimage (by fun_prop)
    exact h1.inter ((strip_open m).preimage (by fun_prop))
  have hΩc : Convex ℝ Ω := by
    intro e he e' he' s t hs ht hst
    refine ⟨fun a => ?_, ?_⟩
    · have : V (s • e + t • e') a = s • V e a + t • V e' a := by
        funext l; simp only [V, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination (1 - s - t) * v₀ a l + 0 * hst - (v₀ a l) * (1 - s - t) - (v₀ a l) * hst
      rw [this]; exact orth_conv (he.1 a) (he'.1 a) hs ht hst
    · have : (((s • e + t • e').2 : ℝ) : ℂ) * sgc m (χ.colour i) = s • ((e.2 : ℂ) * sgc m (χ.colour i)) + t • ((e'.2 : ℂ) * sgc m (χ.colour i)) := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Complex.real_smul]; push_cast; ring
      rw [this]; exact strip_conv m he.2 he'.2 hs ht hst
  have hstr : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * sgc m (χ.colour i) ∈ Strip m := fun s hs' => by
    have hh : ∀ k ≤ m, |(centre m k).im| < ((m : ℝ) + 1) * Real.pi / 2 := fun k hk => by
      have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      have p0 := Real.pi_pos
      rw [h2, abs_lt]; constructor <;> nlinarith
    show |((s : ℂ) * sgc m (χ.colour i)).im| < _
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_nonneg hs'.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hs'.2) (hh _ (by split_ifs <;> omega))
  have hsq : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Ω := fun e he => by
    refine ⟨fun a => ?_, hstr _ he.2⟩
    have : V e a = (1 - e.1) • v₀ a + e.1 • v₁ a := by funext l; simp only [V, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [this]; exact orth_conv (hv₀ a).1 (hv₁ a).1 (by linarith [he.1.2]) he.1.1 (by ring)
  have hφ : ContinuousOn φ Ω := continuousOn_pi.2 fun a => by
    have h1 : ContinuousOn (x' a) (Orth (P a) ×ˢ Strip m) := (D.bd' a).lift.1
    have h2 : ContinuousOn (fun e : ℝ × ℝ => x' a (V e a, (e.2 : ℂ) * sgc m (χ.colour i))) Ω := h1.comp (Continuous.continuousOn (by fun_prop)) fun e he => ⟨he.1 a, he.2⟩
    exact ((vcH (pcs cs (P a))).continuous.comp continuous_subtype_val).comp_continuousOn h2
  have hgc : ContinuousOn g Ω := (rr_cont hρ).comp_continuousOn hφ
  have hgN : ∀ e, g e ∈ {u : US P | u ∈ D' ∧ URg cs u} := fun e =>
    ⟨(hbD _ (rr_norm hρ _)).1, urg_smul (uu_reg m _ x' _ _) (Complex.ofReal_ne_zero.2 (rr_pos hρ _).ne')⟩
  have V0 : ∀ s, V (0, s) = v₀ := fun s => by funext a l; simp [V]
  have V1 : ∀ s, V (1, s) = v₁ := fun s => by funext a l; simp [V]
  have g0' : ∀ s ∈ Set.Icc (0 : ℝ) 1, g (0, s) = UU (cs := cs) m (χ.colour i) x' v₀ s := fun s hs' => by
    have e : φ (0, s) = UU (cs := cs) m (χ.colour i) x' v₀ s := by show UU (cs := cs) m _ x' (V (0, s)) s = _; rw [V0]
    show ((rr ρ (φ (0, s)) : ℝ) : ℂ) • φ (0, s) = _
    rw [e, rr_one hρ (bn (hs₀ s hs')), Complex.ofReal_one, one_smul]
  have g1' : ∀ s ∈ Set.Icc (0 : ℝ) 1, g (1, s) = UU (cs := cs) m (χ.colour i) x' v₁ s := fun s hs' => by
    have e : φ (1, s) = UU (cs := cs) m (χ.colour i) x' v₁ s := by show UU (cs := cs) m _ x' (V (1, s)) s = _; rw [V1]
    show ((rr ρ (φ (1, s)) : ℝ) : ℂ) • φ (1, s) = _
    rw [e, rr_one hρ (bn (hs₁ s hs')), Complex.ofReal_one, one_smul]
  have k0s : ∀ u : US P, ‖u‖ ≤ ρ → u ∈ TU M P → NS cs χ m i K u → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u k₀ := fun u h1 h2 h3 =>
    (addg u (hbD u h1).1 (tu_reg hP h2) h3 _ (a1 u ⟨h2, (hbD u h1).2⟩)).2
  have hch : ∀ e ∈ Ω, e.2 = 0 → φ e ∈ TU M P ∧ NS cs χ m i K (φ e) := fun e he h0 => by
    have key : ∀ a, ∀ l : P a, ∃ y : ℝ, 0 < y ∧ CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot l) (φ e a) = (y : ℂ) := fun a l => by
      obtain ⟨y, y1, y2, -⟩ := (D.bd' a).real (V e a) (he.1 a) 0
      refine ⟨_, y1 l, ?_⟩
      have : φ e a = OBEDGE.re2c y := by
        rw [← y2]; show vc _ (x' a (V e a, (e.2 : ℂ) * sgc m (χ.colour i))).1 = _
        rw [h0, Complex.ofReal_zero, zero_mul]
      rw [this]; exact OBEDGE.pr_re2c _ _
    refine ⟨fun a l => ?_, fun a l => ?_⟩
    · obtain ⟨y, y1, y2⟩ := key a l; rw [y2, Complex.ofReal_re]; exact y1
    · obtain ⟨y, y1, y2⟩ := key a l
      have hcos := ang_lt D.dat a
      rw [y2, mul_comm, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos y1]
      refine ⟨mul_pos y1 hcos, ?_⟩
      have h1 := hK2 a
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos, div_le_iff₀ hcos] at h1
      nlinarith
  have key := rect (N := {u : US P | u ∈ D' ∧ URg cs u}) (G := fun u h => Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h) (fun u hu h hh => (sc_opn hM χ hm2 hst hP hs hDo hD1 hR hu.1 hu.2 hh).mono fun _ h _ => h)
    (fun u hu => by
      obtain ⟨V', hV, hb⟩ := sc_ball hM χ hm2 hst hP hs hF hW hDo hD1 hm1 hR hS hu.1 hu.2
      refine ⟨V', hV, fun y hy hyN h hh => ?_⟩
      obtain ⟨h', e1, e2⟩ := hb y hy hyN.1 hyN.2 h hh
      exact ⟨h', fun z hz hzN => e1 z hz hzN.1 hzN.2, e2⟩)
    (fun u hu h h' H1 H2 hf => sc_uniq hM χ hm2 hst hP hs hF hW hDo hD1 hR hu.1 hu.2 H1 H2 hf) hΩo hΩc hsq hgc (fun e _ => hgN e) (k₀ := k₀) (k₁ := k₁)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hch (t, 0) (hsq ⟨ht, i0⟩) rfl
      exact k0s _ (rr_norm hρ _) (tu_smul (rr_pos hρ _) h1) (ns_smul (rr_pos hρ _) h2))
    (fun s hs' => by rw [g0' s hs']; exact k0s _ (bn (hs₀ s hs')) (gT v₀ hv₀ s hs').1 (gT v₀ hv₀ s hs').2)
    (fun s hs' => by rw [g1' s hs']; exact k0s _ (bn (hs₁ s hs')) (gT v₁ hv₁ s hs').1 (gT v₁ hv₁ s hs').2)
    (fun t ht => by
      have hO := (hsq (show ((t, 1) : ℝ × ℝ) ∈ _ from ⟨ht, i1⟩)).1
      let T : ℝ := Real.log (rr ρ (φ (t, 1)))
      let v' : ∀ a, P a → ℝ := fun a => Real.exp (T * kap (pchi χ (P a)) m) • V (t, 1) a
      have hka0 : ∀ a, 0 < kap (pchi χ (P a)) m := fun a => by unfold kap; positivity
      have e : g (t, 1) = UU (cs := cs) m (χ.colour i) x' v' 1 := by
        funext a
        have h1 := lift_scale (hP.irr a) hm1 (D.bd' a).wt (D.bd' a).edge (D.bd' a).pos (D.bd' a).lift (D.bd' a).real (T * kap (pchi χ (P a)) m) (hO a) (hstr 1 i1)
        show _ = vc _ (x' a (v' a, ((1 : ℝ) : ℂ) * sgc m (χ.colour i))).1
        rw [show v' a = Real.exp (T * kap (pchi χ (P a)) m) • V (t, 1) a from rfl, h1, lam_real, mul_div_assoc, div_self (hka0 a).ne', mul_one, Real.exp_log (rr_pos hρ _)]
        rfl
      rw [e]
      exact belt_sec hM χ hm2 hst hP hs κ τ hF hW hR hS U (fun a l => mul_pos (Real.exp_pos _) (hO a l)) (by rw [← e]; exact hD1 _ (hgN _).1 (hgN _).2))
    (by
      rw [g0' 1 i1]
      filter_upwards [a2] with u' hu'
      show h₀ u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u') = k₁ u'
      rw [hu']; show k₁ u' + _ + -_ = _; ring)
  rw [g1' 1 i1] at key
  filter_upwards [key] with u' hu'
  have h1 : h₀ u' + -RSTART.g0 m (χ.colour i) (c i) (q i) (ξ u') = -(Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u')) := hu'
  linear_combination h1

end SECTU

end Part4
