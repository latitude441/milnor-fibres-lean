/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FlatSpan
public import Library.MilnorSteps.CircCont
public import Library.MilnorTools.DenseRr
public import Library.MilnorTools.AtOfLnk

@[expose] public section

/-!
# `𝓜 ∖ {0}` is a complex manifold in exactly one way (Proposition A.16)

PRINTED TEXT. Proposition A.16 of "Cluster parking complexes and Milnor fibres": "`𝓜 ∖ {0}` has exactly one structure of a complex manifold that extends that of `𝓜°`. The group `W`, the maps `ϱ_t` and `ζ` act on it by holomorphic maps, and complex conjugation by an antiholomorphic map.
Each `z ∈ 𝓜 ∖ {0}` has a neighbourhood that is isomorphic, together with the action of `W_z` and the affine structure of the regular part, to a neighbourhood of a point of `V_ℂ` whose stabiliser is conjugate to `W_z`."

HAND PROOF. Let `Φ : V_ℂ → 𝓜` be the period homeomorphism of level `m` (`MPO.period`) and `u : 𝓜 → ℂ^B` the coordinates of `Φ⁻¹`.
(1) Existence. Let `𝒜` be the set of the charts `c` with `0` not in the source such that `c ∘ u⁻¹` and `u ∘ c⁻¹` are holomorphic. The chart `u` itself, outside of 0, is one of them, so `𝒜` covers `𝓜 ∖ {0}`, its members are holomorphic in each other, and it is maximal.
A flat chart `c` of the regular part is in `𝒜`: near a point `z` there is a frame `G` of flat functions of level `m` at `u(z)`, and `c ∘ u⁻¹ = L G + b`, `G = L' (c ∘ u⁻¹) + b'`, with matrices `L, L'`. The differential of `G` is invertible, so that of `c ∘ u⁻¹` is, and
the inverse function theorem applies.
(2) Actions. In the coordinates `u` the elements of `W` are linear, `ϱ_t` is the multiplication by `e^(it/κ)`, `ζ` is the multiplication by `e^(iπ/(mh+2))`, and the complex conjugation is the complex conjugation.
(3) Uniqueness. Let `𝒜'` be a second structure and `c ∈ 𝒜'`. Then `g = c ∘ u⁻¹` is a homeomorphism between open sets of `ℂ^B`. At a point off the mirrors there is a flat chart, and it is in both structures, so `g` and `g⁻¹` are holomorphic there. The mirrors are
hyperplanes in the coordinates `u`. A continuous map that is holomorphic off finitely many hyperplanes is holomorphic, so `g` is holomorphic. By `inv_hol` `g⁻¹` is holomorphic. So `c ∈ 𝒜`, and by maximality `𝒜' = 𝒜`.
(4) Local model. `u` commutes with `W`, so the stabiliser of `u(z)` is `W_z`, and by (1) the flat charts correspond to the frames of flat functions of level `m`, up to affine maps.

FIDELITY STATEMENT. A structure of a complex manifold on `𝓜 ∖ {0}` is a maximal atlas of homeomorphisms `c` from open subsets of `𝓜 ∖ {0}` onto open subsets of `ℂ^B` with holomorphic changes of charts (`IsCx`). Holomorphic means complex `C¹` on an open set (`ContDiffOn ℂ 1`), which is
the same as holomorphic. "Extends that of `𝓜°`" means that the flat charts of the regular part are in the atlas (`FlatCh`: on each star `St(A)` in its source `c = T_A Q^A` with a real invertible `T_A`, as in Lemma A.10; by Lemma A.10 they cover the regular part).
`ϱ_t` is the rotation of `PLZ5.rotation`. The statement on the local model is proved in a stronger form: one isomorphism `u` of all of `𝓜` onto `V_ℂ` (in coordinates) that commutes with `W`; the stabiliser of `u(z)` is `W_z` itself. The paper proves the proposition by
induction before the period theorem and uses it there; here the order is reversed: the proposition is deduced from the period theorem, whose proof here does not use it. Hypotheses: every finite irreducible `W`, each two-colouring, `m ≥ 2`; no cited hypothesis.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the flat charts of the regular part: homeomorphisms `c` from an open set without mirror points onto an open set of `ℂ^B` such that on each star `c = T_A Q^A` and `Q^A = S_A c` with real matrices -/
def FlatCh (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (c : OpenPartialHomeomorph (V × V) (B → ℂ)) : Prop :=
  (∀ z ∈ c.source, ¬ OnMir cs z) ∧ ∃ z₀, FCh χ st m z₀ c

/-- `c` and `c'` are holomorphic in each other where both are defined -/
def Compat (c c' : OpenPartialHomeomorph (V × V) (B → ℂ)) : Prop :=
  ContDiffOn ℂ 1 (fun x => c' (c.symm x)) (c.target ∩ c.symm ⁻¹' c'.source) ∧ ContDiffOn ℂ 1 (fun x => c (c'.symm x)) (c'.target ∩ c'.symm ⁻¹' c.source)

/-- a structure of a complex manifold on `𝓜 ∖ {0}`, as a maximal holomorphic atlas, that extends the structure of the regular part -/
structure IsCx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))) : Prop where
  src : ∀ c ∈ 𝒜, (0 : V × V) ∉ c.source
  cov : ∀ z : V × V, z ≠ 0 → ∃ c ∈ 𝒜, z ∈ c.source
  hol : ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, Compat c c'
  max : ∀ c, (0 : V × V) ∉ c.source → (∀ c' ∈ 𝒜, Compat c c') → c ∈ 𝒜
  ext : ∀ c, FlatCh cs χ st m c → c ∈ 𝒜

/-- `f` is holomorphic for the atlas -/
def Hol (𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))) (f : V × V → V × V) : Prop :=
  ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, ContDiffOn ℂ 1 (fun x => c' (f (c.symm x))) (c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source))

/-- `f` is antiholomorphic for the atlas: its composition with the complex conjugation of the coordinates is holomorphic -/
def AHol (𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))) (f : V × V → V × V) : Prop :=
  ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, ContDiffOn ℂ 1 (fun x i => (starRingEnd ℂ) (c' (f (c.symm x)) i)) (c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source))

/-- the complex coordinates of the period map from the fan to the system -/
noncomputable def uM (Φ' : VC cs ≃ₜ VC cs) : (V × V) ≃ₜ (B → ℂ) := (tv cs).trans (Φ'.symm.trans (vcH cs))

/-- the atlas of all charts that are holomorphic in the coordinates `u` -/
def At0 (u : (V × V) ≃ₜ (B → ℂ)) : Set (OpenPartialHomeomorph (V × V) (B → ℂ)) :=
  {c | (0 : V × V) ∉ c.source ∧ ContDiffOn ℂ 1 (fun x => c (u.symm x)) (u.symm ⁻¹' c.source) ∧ ContDiffOn ℂ 1 (fun y => u (c.symm y)) c.target}

theorem at0_hol (u : (V × V) ≃ₜ (B → ℂ)) {c c' : OpenPartialHomeomorph (V × V) (B → ℂ)} (h : c ∈ At0 u) (h' : c' ∈ At0 u) {f : V × V → V × V} {g : (B → ℂ) → B → ℂ} (hg : ContDiff ℂ 1 g) (hf : ∀ z, u (f z) = g (u z)) :
    ContDiffOn ℂ 1 (fun x => c' (f (c.symm x))) (c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source)) := by
  have h1 : ∀ x, f (c.symm x) = u.symm (g (u (c.symm x))) := fun x => by rw [← hf, u.symm_apply_apply]
  have h2 : (fun x => c' (f (c.symm x))) = (fun x => c' (u.symm x)) ∘ g ∘ fun y => u (c.symm y) := funext fun x => by
    simp only [Function.comp_apply]; rw [← h1]
  rw [h2]
  exact h'.2.1.comp ((hg.comp_contDiffOn h.2.2).mono Set.inter_subset_left) fun x hx => by
    show u.symm (g (u (c.symm x))) ∈ c'.source
    rw [← h1]; exact hx.2

theorem at0_compat (u : (V × V) ≃ₜ (B → ℂ)) {c c' : OpenPartialHomeomorph (V × V) (B → ℂ)} (h : c ∈ At0 u) (h' : c' ∈ At0 u) : Compat c c' :=
  ⟨at0_hol u h h' (f := id) contDiff_id fun _ => rfl, at0_hol u h' h (f := id) contDiff_id fun _ => rfl⟩

/-- the coordinates `u` outside of 0 -/
noncomputable def u0 (u : (V × V) ≃ₜ (B → ℂ)) : OpenPartialHomeomorph (V × V) (B → ℂ) := u.toOpenPartialHomeomorph.restrOpen {0}ᶜ isOpen_compl_singleton

theorem u0_src (u : (V × V) ≃ₜ (B → ℂ)) : (u0 u).source = {0}ᶜ := by simp [u0]

theorem u0_mem (u : (V × V) ≃ₜ (B → ℂ)) : u0 u ∈ At0 u := by
  refine ⟨by rw [u0_src]; simp, ?_, ?_⟩
  · exact contDiff_id.contDiffOn.congr fun x _ => u.apply_symm_apply x
  · exact contDiff_id.contDiffOn.congr fun x _ => u.apply_symm_apply x

theorem at0_max (u : (V × V) ≃ₜ (B → ℂ)) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (h0 : (0 : V × V) ∉ c.source) (h : Compat c (u0 u)) : c ∈ At0 u := by
  refine ⟨h0, h.2.mono fun x hx => ⟨?_, hx⟩, h.1.mono fun x hx => ⟨hx, ?_⟩⟩
  · have h1 : u.symm x ∈ (u0 u).source := by rw [u0_src]; rintro h; exact h0 (by rw [← (h : u.symm x = 0)]; exact hx)
    have := (u0 u).map_source h1
    rwa [show (u0 u) (u.symm x) = x from u.apply_symm_apply x] at this
  · show c.symm x ∈ (u0 u).source
    rw [u0_src]; rintro h; exact h0 (by rw [← (h : c.symm x = 0)]; exact c.map_target hx)

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

include hM in
theorem mir0 : OnMir cs (0 : V × V) := by
  obtain ⟨i⟩ : Nonempty B := by
    exact hM.1
  exact ⟨_, ⟨1, i, rfl⟩, map_zero _, map_zero _⟩

include hM hst hm2 hH in
/-- **the flat charts in the coordinates `u`**: they are frames of flat functions composed with a linear map -/
theorem flat_fr {c : OpenPartialHomeomorph (V × V) (B → ℂ)} {z : V × V} (hc : FCh χ st m z c) (hz : ¬ OnMir cs z) :
    ∃ G, IsFramem cs χ m G (uM Φ' z) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : B → ℂ), (∀ᶠ x in 𝓝 (uM Φ' z), c ((uM Φ').symm x) = L.mulVec (G x) + b) ∧ ∀ᶠ x in 𝓝 (uM Φ' z), G x = L'.mulVec (c ((uM Φ').symm x)) + b' := by
  obtain ⟨Φ, hΦ, hP, -, -⟩ := restr hH
  obtain ⟨e, he⟩ := TT_surj (Φ := Φ) hz
  have hT : ∀ e, uM Φ' (TT Φ 1 e) = vc cs e.1 := fun e => by
    have h1 : TT Φ 1 e = (tv cs).symm (Φ' e.1) := by unfold ENDN.TT; rw [one_smul, rm_val, ← hΦ]; rfl
    rw [h1]
    show vcH cs (Φ'.symm (tv cs ((tv cs).symm (Φ' e.1)))) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]; rfl
  have hT' : ∀ e, TT Φ 1 e = (uM Φ').symm (vc cs e.1) := fun e => by rw [← hT, Homeomorph.symm_apply_apply]
  have tr : ∀ {P : (B → ℂ) → Prop}, (∀ᶠ e' in 𝓝 e, P (vc cs e'.1)) → ∀ᶠ x in 𝓝 (vc cs e.1), P x := fun {P} h => by
    obtain ⟨r, hr, h1⟩ := ball_of h
    exact Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun x hx => by obtain ⟨e', h2, h3⟩ := h1 x hx; rw [← h2]; exact h3⟩
  obtain ⟨c₁, h1, h2⟩ := ch_ex hM χ hm2 hst (TT_off Φ e)
  obtain ⟨G, g1, g2⟩ := h2 Φ hP e rfl
  have hid : Continuous fun z : V × V => (1 : ℝ) • z := continuous_const_smul _
  have hc' : FCh χ st m ((1 : ℝ) • TT Φ 1 e) c := by rw [one_smul, he]; exact hc
  obtain ⟨L, b, l1⟩ := aff_ch χ hid (aff_dil hM χ hm2 hst one_pos _) hc' h1 (frame_an g1) g2
  simp only [one_smul] at l1
  have hg : AnalyticAt ℂ (fun x => L.mulVec (G x) + b) (vc cs e.1) := by
    refine AnalyticAt.add ?_ analyticAt_const
    exact AnalyticAt.pi fun i => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (frame_an g1) j)
  obtain ⟨L', b', l2⟩ := aff_ch χ hid (aff_dil hM χ hm2 hst one_pos _) (by rw [one_smul]; exact h1) (by rw [he]; exact hc) hg l1
  simp only [one_smul] at l2
  have hz' : uM Φ' z = vc cs e.1 := by rw [← he, hT]
  rw [hz']
  refine ⟨G, g1, L, L', b, b', tr ?_, tr ?_⟩
  · filter_upwards [l1] with e' k; rw [← hT', k]
  · filter_upwards [l1, l2, g2] with e' k1 k2 k3; rw [← hT', k1, ← k2, k3]

include hM hst hm2 hH in
/-- the flat charts are in the atlas -/
theorem flat_at0 {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FlatCh cs χ st m c) : c ∈ At0 (uM Φ') := by
  obtain ⟨h1, z₀, h2⟩ := hc
  have hF : ∀ z ∈ c.source, FCh χ st m z c := fun z hz => ⟨hz, h2.dn, h2.up⟩
  let g : OpenPartialHomeomorph (B → ℂ) (B → ℂ) := (uM Φ').symm.toOpenPartialHomeomorph.trans c
  have g0 : ∀ x, g x = c ((uM Φ').symm x) := fun x => rfl
  have g1 : ∀ y, g.symm y = uM Φ' (c.symm y) := fun y => rfl
  have key : ∀ z ∈ c.source, ContDiffAt ℂ 1 g (uM Φ' z) ∧ ContDiffAt ℂ 1 g.symm (c z) := fun z hz => by
    obtain ⟨G, k1, L, L', b, b', k2, k3⟩ := flat_fr hM χ hm2 hst hH (hF z hz) (h1 z hz)
    have an : ContDiffAt ℂ 1 G (uM Φ' z) := (frame_an k1).contDiffAt
    have hL : ∀ (L : Matrix B B ℂ) (b : B → ℂ), ContDiff ℂ 1 fun y : B → ℂ => L.mulVec y + b := fun L b => ((Matrix.mulVecLin L).toContinuousLinearMap.contDiff).add contDiff_const
    have h3 : ContDiffAt ℂ 1 g (uM Φ' z) := ((hL L b).contDiffAt.comp _ an).congr_of_eventuallyEq k2
    refine ⟨h3, ?_⟩
    have hd := (h3.differentiableAt one_ne_zero).hasFDerivAt
    have hinj : LinearMap.ker (fderiv ℂ g (uM Φ' z) : (B → ℂ) →ₗ[ℂ] (B → ℂ)) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have h4 : HasFDerivAt G (((Matrix.mulVecLin L').toContinuousLinearMap).comp (fderiv ℂ g (uM Φ' z))) (uM Φ' z) := by
        have h5 : HasFDerivAt (fun y : B → ℂ => L'.mulVec y + b') (Matrix.mulVecLin L').toContinuousLinearMap (g (uM Φ' z)) := ((Matrix.mulVecLin L').toContinuousLinearMap.hasFDerivAt).add_const b'
        exact (h5.comp _ hd).congr_of_eventuallyEq k3
      obtain ⟨E, hE⟩ := k1.2.1
      have h6 := h4.fderiv
      rw [← hE] at h6
      have h7 : E v = 0 := by
        have := congrArg (fun T : (B → ℂ) →L[ℂ] (B → ℂ) => T v) h6
        simp only [ContinuousLinearMap.comp_apply] at this
        rw [show fderiv ℂ g (uM Φ' z) v = 0 from hv, map_zero] at this
        exact this
      exact E.map_eq_zero_iff.1 h7
    let E := (LinearEquiv.ofInjectiveEndo _ (LinearMap.ker_eq_bot.1 hinj)).toContinuousLinearEquiv
    have hE : (E : (B → ℂ) →L[ℂ] (B → ℂ)) = fderiv ℂ g (uM Φ' z) := ContinuousLinearMap.ext fun v => rfl
    have ht : c z ∈ g.target := by
      show c z ∈ c.target ∩ _
      exact ⟨c.map_source hz, Set.mem_univ _⟩
    have hs : g.symm (c z) = uM Φ' z := by rw [g1, c.left_inv hz]
    exact g.contDiffAt_symm ht (f₀' := E) (by rw [hs, hE]; exact hd) (by rw [hs]; exact h3)
  refine ⟨fun h => h1 _ h (mir0 hM), fun x hx => ?_, fun y hy => ?_⟩
  · have := (key _ hx).1
    rw [Homeomorph.apply_symm_apply] at this
    exact this.contDiffWithinAt
  · have := (key _ (c.map_target hy)).2
    rw [c.right_inv hy] at this
    exact this.contDiffWithinAt

theorem uM_W (hH : IsHolForm cs χ st m Φ') (w : W) (z : V × V) : uM Φ' (FUSSRAY.wL cs w z) = LINEZ.gC cs w (uM Φ' z) := by
  have h1 : tv cs (FUSSRAY.wL cs w z) = w • tv cs z := by
    apply (tv cs).symm.injective
    rw [Homeomorph.symm_apply_apply]
    have := tv_smul (cs := cs) w (tv cs z)
    rw [tv_symm, this, ← tv_symm, Homeomorph.symm_apply_apply]
  have h2 : Φ'.symm (w • tv cs z) = w • Φ'.symm (tv cs z) := by apply Φ'.injective; rw [hH.2.1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  show vc cs (Φ'.symm (tv cs (FUSSRAY.wL cs w z))) = LINEZ.gC cs w (vc cs (Φ'.symm (tv cs z)))
  rw [h1, h2, LINEZ.gC_vc]

theorem uM_Rt (τ : ℂ) (z : V × V) : uM Φ' (Rt χ m Φ' τ z) = Complex.exp (τ / ka χ m) • uM Φ' z := by
  rw [Rt_apply]
  show vc cs (Φ'.symm (tv cs ((tv cs).symm (Φ' _)))) = _
  rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, vc_mv]; rfl

theorem uM_cj (hH : IsHolForm cs χ st m Φ') (z : V × V) : uM Φ' (cjL B z) = CLBOUND.CJ B (uM Φ' z) := by
  have e : tv cs (cjL B z) = cj cs (tv cs z) := by rw [cjH]; show _ = toVC cs (cjL B ((tv cs).symm (tv cs z))); rw [Homeomorph.symm_apply_apply]; rfl
  have h2 : Φ'.symm (cj cs (tv cs z)) = cj cs (Φ'.symm (tv cs z)) := by apply Φ'.injective; rw [hH.2.2.1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  show vc cs (Φ'.symm (tv cs (cjL B z))) = CLBOUND.CJ B (vc cs (Φ'.symm (tv cs z)))
  rw [e, h2, cj_vc]

include hM hst hm2 hH in
theorem uM_ze (z : V × V) : uM Φ' (ze χ m z) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I / ka χ m) • uM Φ' z := by
  rw [← (rt_rot hM χ hm2 hst hH).zeta, uM_Rt]

theorem uM_zero (hH : IsHolForm cs χ st m Φ') : uM Φ' (0 : V × V) = 0 := by
  have h : Φ'.symm (toVC cs 0) = toVC cs 0 := by apply Φ'.injective; rw [hH.1, Homeomorph.apply_symm_apply]
  show vc cs (Φ'.symm (toVC cs 0)) = 0
  rw [h]
  funext i
  show (((0 : V) i : ℝ) : ℂ) + (((0 : V) i : ℝ) : ℂ) * Complex.I = 0
  simp

include hM hst hm2 hH in
theorem at0_cx : IsCx cs χ st m (At0 (uM Φ')) where
  src c hc := hc.1
  cov z hz := ⟨u0 _, u0_mem _, by rw [u0_src]; exact hz⟩
  hol c hc c' hc' := at0_compat _ hc hc'
  max c h0 h := at0_max _ h0 (h _ (u0_mem _))
  ext c hc := flat_at0 hM χ hm2 hst hH hc

theorem hol_of (u : (V × V) ≃ₜ (B → ℂ)) {f : V × V → V × V} {g : (B → ℂ) → B → ℂ} (hg : ContDiff ℂ 1 g) (hf : ∀ z, u (f z) = g (u z)) : Hol (At0 u) f :=
  fun c hc c' hc' => at0_hol u hc hc' hg hf

/-- `v ↦ conj (T (conj v))` -/
noncomputable def cK (T : (B → ℂ) →L[ℂ] (B → ℂ)) : (B → ℂ) →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun v => CLBOUND.CJ B (T (CLBOUND.CJ B v))
    map_add' := fun v w => by rw [map_add, map_add, map_add]
    map_smul' := fun a v => by
      have h : ∀ (a : ℂ) (v : B → ℂ), CLBOUND.CJ B (a • v) = (starRingEnd ℂ) a • CLBOUND.CJ B v := fun a v => by
        funext i; simp [CLBOUND.CJ_apply]
      rw [h, map_smul, h, Complex.conj_conj]; rfl }

theorem cK_apply (T : (B → ℂ) →L[ℂ] (B → ℂ)) (v : B → ℂ) : cK T v = CLBOUND.CJ B (T (CLBOUND.CJ B v)) := rfl

theorem cK_cont : Continuous (cK : ((B → ℂ) →L[ℂ] (B → ℂ)) → _) := by
  let K : ((B → ℂ) →L[ℂ] (B → ℂ)) →ₗ[ℝ] ((B → ℂ) →L[ℂ] (B → ℂ)) :=
    { toFun := cK
      map_add' := fun S T => ContinuousLinearMap.ext fun v => by simp [cK_apply]
      map_smul' := fun a T => ContinuousLinearMap.ext fun v => by simp [cK_apply] }
  exact K.continuous_of_finiteDimensional

theorem c1_iff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {S : Set E} (hS : IsOpen S) : ContDiffOn ℂ 1 f S ↔ DifferentiableOn ℂ f S ∧ ContinuousOn (fderiv ℂ f) S := by
  have h := contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℂ) (n := 0) (f := f) hS
  rw [zero_add, contDiffOn_zero] at h
  rw [h]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun h => absurd h (by simp), h.2⟩⟩

/-- the conjugate of a holomorphic map is holomorphic -/
theorem conj_hol {F : (B → ℂ) → B → ℂ} {S : Set (B → ℂ)} (hS : IsOpen S) (hF : ContDiffOn ℂ 1 F S) : ContDiffOn ℂ 1 (fun x => CLBOUND.CJ B (F (CLBOUND.CJ B x))) (CLBOUND.CJ B ⁻¹' S) := by
  have hS' : IsOpen (CLBOUND.CJ B ⁻¹' S) := hS.preimage (CLBOUND.CJ B).continuous
  have hd : ∀ x ∈ CLBOUND.CJ B ⁻¹' S, HasFDerivAt (fun x => CLBOUND.CJ B (F (CLBOUND.CJ B x))) (cK (fderiv ℂ F (CLBOUND.CJ B x))) x := fun x hx => by
    have h1 := ((hF.contDiffAt (hS.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ
    have h2 := (CLBOUND.CJ B).hasFDerivAt.comp x (h1.comp x (CLBOUND.CJ B).hasFDerivAt)
    exact hasFDerivAt_of_restrictScalars ℝ h2 (ContinuousLinearMap.ext fun v => rfl)
  rw [c1_iff hS']
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
  have h3 := ((c1_iff hS).1 hF).2
  exact (cK_cont.comp_continuousOn (h3.comp (CLBOUND.CJ B).continuous.continuousOn fun x hx => hx)).congr fun x hx => (hd x hx).fderiv

/-- a map that is the complex conjugation in the coordinates `u` is antiholomorphic -/
theorem ahol_of (u : (V × V) ≃ₜ (B → ℂ)) {f : V × V → V × V} (hf : ∀ z, u (f z) = CLBOUND.CJ B (u z)) : AHol (At0 u) f := by
  intro c hc c' hc'
  have h1 : ∀ x, f (c.symm x) = u.symm (CLBOUND.CJ B (u (c.symm x))) := fun x => by rw [← hf, u.symm_apply_apply]
  have h2 : (fun x i => (starRingEnd ℂ) (c' (f (c.symm x)) i)) = (fun x => CLBOUND.CJ B ((fun x => c' (u.symm x)) (CLBOUND.CJ B x))) ∘ fun y => u (c.symm y) := funext fun x => by
    simp only [Function.comp_apply]; rw [← h1]; rfl
  rw [h2]
  exact (conj_hol (c'.open_source.preimage u.symm.continuous) hc'.2.1).comp (hc.2.2.mono Set.inter_subset_left) fun x hx => by
    show u.symm (CLBOUND.CJ B (u (c.symm x))) ∈ c'.source
    rw [← h1]; exact hx.2

theorem off_open : IsOpen {z : V × V | ¬ OnMir cs z} := by
  have h : {z : V × V | ¬ OnMir cs z} = tv cs ⁻¹' (Reg cs) := by
    ext z
    have := reg_mir (cs := cs) (tv cs z)
    rw [show (toVC cs).symm (tv cs z) = z from (tv cs).symm_apply_apply z] at this
    exact this
  rw [h]; exact (isOpen_reg cs).preimage (tv cs).continuous

include hM hst hm2 in
/-- a flat chart at each point of the regular part -/
theorem flat_ex {z : V × V} (hz : ¬ OnMir cs z) : ∃ c, FlatCh cs χ st m c ∧ z ∈ c.source := by
  obtain ⟨c, h, -⟩ := ch_ex hM χ hm2 hst hz
  exact ⟨c.restrOpen _ (off_open (cs := cs)), ⟨fun y hy => hy.2, z, ⟨h.src, hz⟩, by obtain ⟨T, hT⟩ := h.dn; exact ⟨T, fun y hy => hT y hy.1⟩, by obtain ⟨T, hT⟩ := h.up; exact ⟨T, fun y hy => hT y hy.1⟩⟩, h.src, hz⟩

include hM hst hm2 hH in
theorem off_reg (x : B → ℂ) : ¬ OnMir cs ((uM Φ').symm x) ↔ ∀ b : CLSOL.RR cs, pr M b.1 x ≠ 0 := by
  have h2 : ∀ e, Φ' e ∈ Reg cs ↔ e ∈ Reg cs := fun e => by
    refine forall_congr' fun t => forall_congr' fun _ => not_congr ?_
    rw [← hH.2.1]; exact Φ'.injective.eq_iff
  have h1 : (toVC cs).symm (Φ' ((vcH cs).symm x)) = (uM Φ').symm x := rfl
  rw [← h1, reg_mir, h2, VTX.reg_pr]
  have h3 : vc cs ((vcH cs).symm x) = x := (vcH cs).apply_symm_apply x
  rw [h3]; exact ⟨fun h b => h b.1 b.2, fun h b hb => h ⟨b, hb⟩⟩

include hM hst hm2 hH in
/-- **uniqueness**: a structure that extends the flat structure has only charts of the atlas `At0` -/
theorem cx_sub {𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))} (h : IsCx cs χ st m 𝒜) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : c ∈ 𝒜) : c ∈ At0 (uM Φ') := by
  let g : OpenPartialHomeomorph (B → ℂ) (B → ℂ) := (uM Φ').symm.toOpenPartialHomeomorph.trans c
  have gs : g.source = (uM Φ').symm ⁻¹' c.source := by ext x; exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩
  have gt : g.target = c.target := by ext x; exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
  have reg : ∀ z ∈ c.source, ¬ OnMir cs z → ContDiffAt ℂ 1 g (uM Φ' z) ∧ ContDiffAt ℂ 1 g.symm (c z) := fun z hz h0 => by
    obtain ⟨c₁, k1, k2⟩ := flat_ex hM χ hm2 hst h0
    have k3 := h.hol c hc c₁ (h.ext c₁ k1)
    have k4 := flat_at0 hM χ hm2 hst hH k1
    have hz1 : uM Φ' z ∈ (uM Φ').symm ⁻¹' c₁.source := by rw [Set.mem_preimage, Homeomorph.symm_apply_apply]; exact k2
    have hz2 : c z ∈ c.target ∩ c.symm ⁻¹' c₁.source := ⟨c.map_source hz, by rw [Set.mem_preimage, c.left_inv hz]; exact k2⟩
    have hz3 : c₁ z ∈ c₁.target ∩ c₁.symm ⁻¹' c.source := ⟨c₁.map_source k2, by rw [Set.mem_preimage, c₁.left_inv k2]; exact hz⟩
    constructor
    · have a1 : ContDiffAt ℂ 1 (fun x => c₁ ((uM Φ').symm x)) (uM Φ' z) := k4.2.1.contDiffAt ((c₁.open_source.preimage (uM Φ').symm.continuous).mem_nhds hz1)
      have a2 : ContDiffAt ℂ 1 (fun x => c (c₁.symm x)) (c₁ ((uM Φ').symm (uM Φ' z))) := by
        rw [Homeomorph.symm_apply_apply]
        exact k3.2.contDiffAt ((c₁.isOpen_inter_preimage_symm c.open_source).mem_nhds hz3)
      refine (ContDiffAt.comp (g := fun x => c (c₁.symm x)) (f := fun x => c₁ ((uM Φ').symm x)) _ a2 a1).congr_of_eventuallyEq ?_
      filter_upwards [(c₁.open_source.preimage (uM Φ').symm.continuous).mem_nhds hz1] with x hx
      exact congrArg c (c₁.left_inv hx).symm
    · have a1 : ContDiffAt ℂ 1 (fun x => c₁ (c.symm x)) (c z) := k3.1.contDiffAt ((c.isOpen_inter_preimage_symm c₁.open_source).mem_nhds hz2)
      have a2 : ContDiffAt ℂ 1 (fun x => uM Φ' (c₁.symm x)) (c₁ (c.symm (c z))) := by
        rw [c.left_inv hz]; exact k4.2.2.contDiffAt (c₁.open_target.mem_nhds (c₁.map_source k2))
      refine (ContDiffAt.comp (g := fun x => uM Φ' (c₁.symm x)) (f := fun x => c₁ (c.symm x)) _ a2 a1).congr_of_eventuallyEq ?_
      filter_upwards [(c.isOpen_inter_preimage_symm c₁.open_source).mem_nhds hz2] with x hx
      exact congrArg (uM Φ') (c₁.left_inv hx.2).symm
  have hα : ∀ b : CLSOL.RR cs, pr M b.1 ≠ 0 := fun b h => by
    have := congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L (cv b.1)) h
    rw [CLSOL.pr_cv, CLSOL.one_RR cs b.2] at this; simp at this
  have g1 : ContDiffOn ℂ 1 g g.source := by
    refine HART.cd (fun b : CLSOL.RR cs => pr M b.1) hα g.open_source g.continuousOn fun x hx => ContDiffAt.contDiffWithinAt ?_
    have h1 : (uM Φ').symm x ∈ c.source := by have := hx.1; rwa [gs] at this
    have := (reg _ h1 ((off_reg hM χ hm2 hst hH x).2 hx.2)).1
    rwa [Homeomorph.apply_symm_apply] at this
  have g2 := inv_hol g (fun b : CLSOL.RR cs => pr M b.1) hα g1 fun y hy hb => by
    rw [gt] at hy
    have h1 : ¬ OnMir cs (c.symm y) := by
      have := (off_reg hM χ hm2 hst hH (g.symm y)).2 hb
      rwa [show (uM Φ').symm (g.symm y) = c.symm y from (uM Φ').symm_apply_apply _] at this
    have := (reg _ (c.map_target hy) h1).2
    rwa [c.right_inv hy] at this
  rw [gs] at g1; rw [gt] at g2
  exact ⟨h.src c hc, g1, g2⟩

include hM hst hm2 hH in
theorem cx_uniq {𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))} (h : IsCx cs χ st m 𝒜) : 𝒜 = At0 (uM Φ') :=
  Set.Subset.antisymm (fun c hc => cx_sub hM χ hm2 hst hH h hc) fun c hc => h.max c hc.1 fun c' hc' => at0_compat _ hc (cx_sub hM χ hm2 hst hH h hc')

end A

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **Proposition A.16**. Hand proof and fidelity: head of the file. -/
theorem mfd {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro) :
    ∃ 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
      IsCx cs χ st m 𝒜 ∧ (∀ 𝒜', IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
      (∀ w, Hol 𝒜 (FUSSRAY.wL cs w)) ∧ (∀ t, Hol 𝒜 (ro t)) ∧ Hol 𝒜 (ze χ m) ∧ AHol 𝒜 (cjL B) ∧
      ∃ u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ), u 0 = 0 ∧ (∀ w z, u (FUSSRAY.wL cs w z) = LINEZ.gC cs w (u z)) ∧
        (∀ c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), c ∈ 𝒜 ↔ (0 : (B →₀ ℝ) × (B →₀ ℝ)) ∉ c.source ∧ ContDiffOn ℂ 1 (fun x => c (u.symm x)) (u.symm ⁻¹' c.source) ∧ ContDiffOn ℂ 1 (fun y => u (c.symm y)) c.target) ∧
        ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, ∃ G, IsFramem cs χ m G (u z) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : B → ℂ),
          (∀ᶠ x in 𝓝 (u z), c (u.symm x) = L.mulVec (G x) + b) ∧ ∀ᶠ x in 𝓝 (u z), G x = L'.mulVec (c (u.symm x)) + b' := by
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  refine ⟨At0 (uM Φ'), at0_cx hM χ hm2 hst hH, fun 𝒜' h => cx_uniq hM χ hm2 hst hH h, fun w => hol_of _ (LINEZ.gC cs w).contDiff (uM_W χ hH w), fun t => ?_,
    hol_of _ (contDiff_const_smul _) (uM_ze hM χ hm2 hst hH), ahol_of _ (uM_cj χ hH), uM Φ', uM_zero χ hH, uM_W χ hH, fun c => Iff.rfl, fun c hc z hz => ?_⟩
  · have h1 : ∀ z, ro t z = Rt χ m Φ' ((t : ℂ) * Complex.I) z := fun z => hR.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH) t z
    exact hol_of _ (contDiff_const_smul (Complex.exp ((t : ℂ) * Complex.I / ka χ m))) fun z => by rw [h1, uM_Rt]
  · obtain ⟨h1, z₀, h2⟩ := hc
    exact flat_fr hM χ hm2 hst hH ⟨hz, h2.dn, h2.up⟩ (h1 z hz)

end Final

end PLZ5
