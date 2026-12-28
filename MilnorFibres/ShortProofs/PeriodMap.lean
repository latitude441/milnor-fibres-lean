/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.DimTwo
import MilnorFibres.ShortProofs.EvaluationMap
import MilnorFibres.ShortProofs.ConnectionComparison

/-!
# Proposition A.13, fourth step: the period map

HAND PROOF

1. Take the complex structure of `𝓜 ∖ {0}` of Proposition A.16 and the coordinate `u` of Lemma A.17 for `X = V`. The evaluation map gives `U : 𝓜 → V_ℂ` with `U(0) = 0` that commutes with `W` and the conjugation, carries `C` to `C` and `*` to the scalar multiplication.
2. `e^(πi/D) * z = ζ z`, so `U(ζ z) = ζ U(z)`.
3. The flat coordinates of the fan in the coordinate `x = U(z)` have the properties `FlatData`: a chart exists at each regular point; for real `t` the action `*` is the scaling by `e^(κt)`, and the flat coordinates are linear under a scaling, so they have degree `κ`; and the local model of Proposition A.16 at `z₀ ≠ 0`, read in the coordinate `x`, is a holomorphic map `Y` near `x₀ = U(z₀)` with an invertible derivative that commutes with the stabiliser (`flatData`).
4. So the flat coordinates are frames of the flat functions of level `m`, by the comparison of the connections. With the coordinates at a labelled facet this is the statement that the inverse of `U` is a period map (`period_of`).

FIDELITY STATEMENT

`LocalModels` is the statement of Proposition A.16 on the local models: at each point `z₀ ≠ 0` there is a holomorphic chart that commutes with the stabiliser of `z₀`, whose value at `z₀` has no larger stabiliser, and in which the flat charts are affine functions of a frame of flat functions.
`period_of`: if the fan space without `0` has a complex structure for which `W` acts by holomorphic maps and the conjugation by an antiholomorphic map, with these local models, and `u` is the coordinate of Lemma A.17 for `X = V`, then there is a period map: a homeomorphism of `V_ℂ` onto `𝓜` that fixes `0`, commutes with `W`, the conjugation and `ζ`, carries the chamber to the chamber, and in which the flat coordinates are frames of flat functions of level `m`.
`period_new`: the same without the two assumptions, by the library form of statements of Proposition A.16 and Lemma A.17.
NOTE ON THE ORDER. The proof of `period_of` uses no period theorem. The two quoted statements, Proposition A.16 and Lemma A.17, are quoted as the text quotes them; their Lean proofs in `Library/` take the period theorem of the library. So the order of the proofs in Lean differs from the order of the print below these two statements, without a circle. `m ≥ 2`, `W` finite and irreducible, any two-colouring.
-/

namespace MilnorFibres.PeriodMap
set_option linter.all false
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
open EvaluationMap ConnectionComparison

section A
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "bf" => F16.CoxeterMatrix.geometricForm M
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **The local models of Lemma A.16.** At each point `z₀ ≠ 0` there is a holomorphic chart `φ` that commutes with the stabiliser of `z₀`, whose value at `z₀` has no larger stabiliser, and in which the flat charts are affine functions of a frame of flat functions. -/
def LocalModels (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))) : Prop :=
  ∀ z₀ : V × V, z₀ ≠ 0 → ∃ φ ∈ 𝒜, z₀ ∈ φ.source ∧ (∀ w, FUSSRAY.wL cs w z₀ = z₀ → ∀ᶠ z in 𝓝 z₀, φ (FUSSRAY.wL cs w z) = LINEZ.gC cs w (φ z)) ∧
    (∀ w, LINEZ.gC cs w (φ z₀) = φ z₀ → FUSSRAY.wL cs w z₀ = z₀) ∧
    ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, z ∈ φ.source → ∃ G, IsFramem cs χ m G (φ z) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : B → ℂ),
      (∀ᶠ y in 𝓝 z, c y = L.mulVec (G (φ y)) + b) ∧ ∀ᶠ y in 𝓝 z, G (φ y) = L'.mulVec (c y) + b'

/-- the flat coordinates of the fan in the coordinate `U` -/
def Flt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (U : (V × V) ≃ₜ (B → ℂ)) (x : B → ℂ) (g : (B → ℂ) → B → ℂ) : Prop :=
  ∃ c, FlatCh cs χ st m c ∧ U.symm x ∈ c.source ∧ g = fun y => c (U.symm y)

theorem reg_iff {U : (V × V) ≃ₜ (B → ℂ)} (hW : ∀ w z, U (FUSSRAY.wL cs w z) = LINEZ.gC cs w (U z)) (z : V × V) : U z ∈ Rr (al cs) ↔ ¬ OnMir cs z := by
  have fix : ∀ w, FUSSRAY.wL cs w z = z ↔ LINEZ.gC cs w (U z) = U z := fun w => by rw [← hW, U.injective.eq_iff]
  constructor
  · rintro h ⟨w, ⟨g, i, rfl⟩, h1, h2⟩
    obtain ⟨e, he⟩ := reg_Rr.1 h
    have h3 := (fix _).1 (Prod.ext h1 h2)
    rw [← he, LINEZ.gC_vc] at h3
    exact e.2 _ ⟨g, i, rfl⟩ (vc_inj cs h3)
  · refine fun h => al_ne fun u hu h0 => h ?_
    obtain ⟨t, ⟨g, i, rfl⟩, ht⟩ := LINEZ.refl_gC cs (LINEZ.pos_root cs hu)
    have h1 := (fix (g * cs.simple i * g⁻¹)).2 (by rw [ht, show pr M u.1 (U z) = 0 from h0, mul_zero, zero_smul, sub_zero])
    exact ⟨_, ⟨g, i, rfl⟩, congrArg Prod.fst h1, congrArg Prod.snd h1⟩

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the flat coordinates of the fan have in the coordinate `U` the properties that the comparison of the connections needs -/
theorem flatData {ro : ℝ → (V × V) ≃ₜ (V × V)} {𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))} (hR : IsRot cs χ st m ro) (hL : LocalModels cs χ st m 𝒜) {U : (V × V) ≃ₜ (B → ℂ)} (E : Eval χ m ro 𝒜 U)
    (hW : ∀ w z, U (FUSSRAY.wL cs w z) = LINEZ.gC cs w (U z)) : FlatData cs χ m (Flt cs χ st m U) := by
  have ri : ∀ x, x ∈ Rr (al cs) ↔ ¬ OnMir cs (U.symm x) := fun x => by rw [← reg_iff hW, Homeomorph.apply_symm_apply]
  obtain ⟨i₀⟩ := hM.1
  refine ⟨?_, fun x hx => ?_, ?_, ?_, fun x₀ hx => ?_⟩
  · rintro x g ⟨c, h1, h2, -⟩
    have h3 := (ri x).2 (h1.1 _ h2)
    refine ⟨h3, fun h => ?_⟩
    obtain ⟨u, hu, -⟩ := LINEZ.root_sign cs (⟨1, i₀, rfl⟩ : F16.CoxeterSystem.geometricRepresentation cs 1 (simpleRoot i₀) ∈ roots cs)
    exact h3 u (by rw [h, map_zero])
  · obtain ⟨c, h1, h2⟩ := flat_ex hM χ hm2 hst ((ri x).1 hx)
    exact ⟨_, c, h1, h2, rfl⟩
  · rintro x g ⟨c, h1, h2, h3⟩
    filter_upwards [U.symm.continuous.continuousAt (c.open_source.mem_nhds h2)] with y hy
    exact ⟨c, h1, hy, h3⟩
  · rintro x g ⟨c, h1, h2, rfl⟩
    obtain ⟨z₀, hc⟩ := h1.2
    have k1 : Continuous fun p : ℝ × (B → ℂ) => U.symm (((Real.exp p.1 : ℝ) : ℂ) • p.2) := U.symm.continuous.comp (by fun_prop)
    have k2 : ∀ᶠ p : ℝ × (B → ℂ) in 𝓝 (0, x), U.symm (((Real.exp p.1 : ℝ) : ℂ) • p.2) ∈ c.source := k1.continuousAt.eventually (c.open_source.mem_nhds (by simpa using h2))
    have k3 : ∀ᶠ p : ℝ × (B → ℂ) in 𝓝 (0, x), U.symm p.2 ∈ c.source := (U.symm.continuous.comp continuous_snd).continuousAt.eventually (c.open_source.mem_nhds h2)
    filter_upwards [k2, k3] with p a1 a2
    have e1 : U.symm (((Real.exp p.1 : ℝ) : ℂ) • p.2) = Real.exp (ka χ m * p.1) • U.symm p.2 := by
      rw [Complex.ofReal_exp, symm_star E, stA, Complex.ofReal_re, Complex.ofReal_im, mul_zero, hR.zero]
    show c (U.symm _) = _
    rw [e1] at a1 ⊢
    rw [FCh.dil χ hM hm2 hst hc a2 (Real.exp_pos _).le a1]
    congr 1
    rw [Complex.ofReal_exp]; congr 1
    unfold kp ka; push_cast; rfl
  · have z0 : U.symm x₀ ≠ 0 := fun h => hx (by rw [← U.apply_symm_apply x₀, h, E.zero])
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := hL _ z0
    rw [E.atl] at h1
    obtain ⟨-, a1, a2⟩ := h1
    have oS : IsOpen (U.symm ⁻¹' φ.source) := φ.open_source.preimage U.symm.continuous
    have x0 : x₀ ∈ U.symm ⁻¹' φ.source := h2
    have aY : AnalyticAt ℂ (fun x => φ (U.symm x)) x₀ := CLSOL.AN.analyticOnNhd_fd (a1.differentiableOn one_ne_zero) oS x₀ x0
    have aZ : AnalyticAt ℂ (fun y => U (φ.symm y)) (φ (U.symm x₀)) := CLSOL.AN.analyticOnNhd_fd (a2.differentiableOn one_ne_zero) φ.open_target _ (φ.map_source h2)
    have cU := U.symm.continuous.continuousAt (x := x₀)
    refine ⟨fun x => φ (U.symm x), aY, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · have d1 : HasFDerivAt (fun x => U (φ.symm (φ (U.symm x)))) _ x₀ := HasFDerivAt.comp (g := fun y => U (φ.symm y)) (f := fun x => φ (U.symm x)) x₀ aZ.differentiableAt.hasFDerivAt aY.differentiableAt.hasFDerivAt
      have d2 : (fun x => U (φ.symm (φ (U.symm x)))) =ᶠ[𝓝 x₀] id := by
        filter_upwards [oS.mem_nhds x0] with x hx
        rw [φ.left_inv hx, Homeomorph.apply_symm_apply]; rfl
      have d3 := DFunLike.congr_fun (d1.unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq d2)) w
      rw [ContinuousLinearMap.comp_apply, hw, map_zero] at d3
      exact d3.symm
    · have e1 : ∀ x, U.symm (LINEZ.gC cs w x) = FUSSRAY.wL cs w (U.symm x) := fun x => by apply U.injective; rw [hW, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
      filter_upwards [cU.eventually (h3 w (by rw [← e1, hw]))] with x hx
      rw [e1, hx]
    · have := h4 w hw
      rw [← U.injective.eq_iff, hW, Homeomorph.apply_symm_apply] at this; exact this
    · filter_upwards [oS.mem_nhds x0] with x hx g hg
      obtain ⟨c, c1, c2, rfl⟩ := hg
      obtain ⟨G, g1, L, L', b, b', g2, g3⟩ := h5 c c1 _ c2 hx
      have cU := U.symm.continuous.continuousAt (x := x)
      exact ⟨G, g1, L, L', b, b', cU.eventually g2, cU.eventually g3⟩

/-- the open chamber, for the two forms of the space -/
theorem cham_vc (e : VC cs) : (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ (((toVC cs).symm e).2 = 0 ∧ ∀ j, 0 < bf (simpleRoot j) ((toVC cs).symm e).1) := by
  obtain ⟨z, rfl⟩ := (toVC cs).surjective e
  rw [LinearEquiv.symm_apply_apply]
  refine and_congr ?_ (forall_congr' fun j => ?_)
  · constructor
    · intro h; exact Finsupp.ext fun i => congrFun h i
    · intro h; exact funext fun i => DFunLike.congr_fun h i
  · rw [pr_vc]; simp

theorem cham_cv (e : VC cs) : (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ ∃ v : V, (∀ j, 0 < bf (simpleRoot j) v) ∧ vc cs e = cv v := by
  have h1 : ∀ v : V, vc cs (toVC cs (v, 0)) = cv v := fun v => by
    funext i
    show ((v i : ℝ) : ℂ) + (((0 : V) i : ℝ) : ℂ) * Complex.I = _
    simp [cv]
  rw [cham_vc]
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨_, h3, ?_⟩
    rw [← h1]; congr 1
    rw [← LinearEquiv.symm_apply_eq]; exact Prod.ext rfl h2
  · rintro ⟨v, h2, h3⟩
    rw [← h1] at h3
    rw [vc_inj cs h3, LinearEquiv.symm_apply_apply]; exact ⟨rfl, h2⟩

include hM hst hm2 in
/-- **THE PERIOD MAP FROM THE LEMMAS A.16 AND A.17.** Let the fan space without `0` have a complex structure for which `W` acts by holomorphic maps, the conjugation by an antiholomorphic map, and that has the local models of Lemma A.16; and let `u` be the coordinate
of Lemma A.17 for `X = V`. Then there is a period map. -/
theorem period_of {ro : ℝ → (V × V) ≃ₜ (V × V)} {𝒜 : Set (OpenPartialHomeomorph (V × V) (B → ℂ))} (hR : IsRot cs χ st m ro) (hW : ∀ w, Hol 𝒜 (FUSSRAY.wL cs w)) (hC : AHol 𝒜 (cjL B)) (hL : LocalModels cs χ st m 𝒜)
    {u : (V × V) ≃ₜ (B → ℂ)} (hu : Eval χ m ro 𝒜 u) : ∃ Φ' : VC cs ≃ₜ VC cs, IsHolForm cs χ st m Φ' := by
  classical
  obtain ⟨U, E, U1, U2, U3⟩ := matched hR hu hW hC
  have D := flatData hM χ hm2 hst hR hL E U1
  have hm : 1 ≤ m := by omega
  have hk : kp χ m - 1 ≠ 0 := by
    have h1 : 0 < χ.order := orderOf_pos _
    have h2 : kp χ m - 1 = ((m * χ.order : ℕ) : ℂ) / 2 := by unfold kp; push_cast; ring
    rw [h2]
    have : m * χ.order ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    exact div_ne_zero (by exact_mod_cast this) two_ne_zero
  let Φ' : VC cs ≃ₜ VC cs := (vcH cs).trans (U.symm.trans (tv cs))
  have hΦ : ∀ e, Φ' e = toVC cs (U.symm (vc cs e)) := fun e => rfl
  have hΦs : ∀ e, (toVC cs).symm (Φ' e) = U.symm (vc cs e) := fun e => by rw [hΦ, LinearEquiv.symm_apply_apply]
  refine ⟨Φ', ?_, fun g e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
  · have h1 : vc cs (toVC cs 0) = 0 := by
      funext i
      show (((0 : V) i : ℝ) : ℂ) + (((0 : V) i : ℝ) : ℂ) * Complex.I = 0
      simp
    rw [hΦ, h1]; congr 1
    apply U.injective; rw [Homeomorph.apply_symm_apply, E.zero]
  · apply (toVC cs).symm.injective
    rw [hΦs, tv_smul, hΦs, ← LINEZ.gC_vc]
    apply U.injective; rw [U1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  · rw [cjH (cs := cs) (Φ' e), hΦs, hΦ, cj_vc]; congr 1
    apply U.injective; rw [U2, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  · have h1 : zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Φ' e) = toVC cs (ze χ m ((toVC cs).symm (Φ' e))) := rfl
    rw [h1, hΦs, hΦ, zc_mv, vc_mv, symm_star E]; congr 1
    rw [← hR.zeta, stA]
    have h2 : (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I).im = Real.pi / ((m : ℝ) * χ.order + 2) := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    have h3 : (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I).re = 0 := by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
    rw [h2, h3, mul_zero, Real.exp_zero, one_smul]
    congr 1
    have : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
    unfold ka; field_simp
  · rw [cham_cv, cham_vc, hΦs, U3, Homeomorph.apply_symm_apply]
  · intro e he C y f A0 x hA hx ⟨w₀, hw₀⟩
    obtain ⟨A, rfl⟩ : ∃ A : Finset Cl, (A : Set Cl) = A0 := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
    let F : B → Cl := fun i => cl χ st m (x i) (y (x i))
    have Fi : Function.Injective F := vert_inj hM χ hst hA hx
    have FA : vs F = A := Finset.coe_injective ((vs_coe _).trans (vert_rng hM χ hst hA hx).symm)
    have stc : ∀ {z : VC cs} {w}, HOLM.FlatCo cs χ st m C y (A : Set Cl) x z w → (toVC cs).symm z ∈ Stc χ st m (vs F) ∧ ∀ i, w i = QU χ st m (vs F) ((toVC cs).symm z) (F i) := fun {z w} h => by
      obtain ⟨A', h1, h2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx h
      rw [FA]
      exact ⟨⟨A', h1.1, (tau_iff hM χ hm2 hst h1.1 _).2 h1⟩, h2⟩
    have z1 := (stc hw₀).1
    rw [hΦs] at z1
    have rg : vc cs e ∈ Rr (al cs) := reg_Rr.2 ⟨⟨e, he⟩, rfl⟩
    have hz : ¬ OnMir cs (U.symm (vc cs e)) := (reg_iff U1 _).1 (by rw [Homeomorph.apply_symm_apply]; exact rg)
    obtain ⟨c, h1, h2, -⟩ := ch_exD hM χ hm2 hst hz Fi z1
    let c' := c.restrOpen _ (off_open (cs := cs))
    have h3 : FlatCh cs χ st m c' := ⟨fun y hy => hy.2, _, ⟨h1.src, hz⟩, by obtain ⟨T, hT⟩ := h1.dn; exact ⟨T, fun y hy => hT y hy.1⟩, by obtain ⟨T, hT⟩ := h1.up; exact ⟨T, fun y hy => hT y hy.1⟩⟩
    have h4 : Flt cs χ st m U (vc cs e) (fun y => c (U.symm y)) := ⟨c', h3, ⟨h1.src, hz⟩, rfl⟩
    refine ⟨fun y => c (U.symm y), ?_, flat_frame D hk h4⟩
    have cc : Continuous fun e' : VC cs => U.symm (vc cs e') := U.symm.continuous.comp (vcH cs).continuous
    filter_upwards [cc.continuousAt.eventually (c.open_source.mem_nhds h1.src)] with e' h5 w hw
    obtain ⟨h6, h7⟩ := stc hw
    rw [hΦs] at h6 h7
    funext i
    rw [h7 i]; exact (h2 _ h5 h6 i).symm

/-- **THE PERIOD MAP**, with the library form of statements of Lemma A.16 and Lemma A.17 -/
theorem period_new (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (ro : ℝ → (V × V) ≃ₜ (V × V)) (hR : IsRot cs χ st m ro) : ∃ Φ' : VC cs ≃ₜ VC cs, IsHolForm cs χ st m Φ' := by
  obtain ⟨𝒜, hA, -, hW, -, -, hC, v, v0, v1, v2, v3⟩ := mfd cs hM χ m hm2 st hst ro hR
  obtain ⟨-, u, h0, -, -, u1, u2, -⟩ := Pk cs hM χ m hm2 st hst ro hR 𝒜 hA ∅ (fun b hb => absurd hb (Set.notMem_empty b))
  refine period_of hM χ hm2 hst hR hW hC (fun z₀ hz => ?_) (⟨h0, u1, u2⟩ : Eval χ m ro 𝒜 u)
  have a1 : 𝒜 = At0 v := by ext c; exact v2 c
  refine ⟨u0 v, a1 ▸ u0_mem v, by rw [u0_src]; exact hz, fun w _ => Eventually.of_forall fun z => v1 w z, fun w hw => ?_, fun c hc z hz _ => ?_⟩
  · have h1 : v (FUSSRAY.wL cs w z₀) = v z₀ := (v1 w z₀).trans hw
    exact v.injective h1
  · obtain ⟨G, g1, L, L', b, b', g2, g3⟩ := v3 c hc z hz
    refine ⟨G, g1, L, L', b, b', ?_, ?_⟩
    · filter_upwards [v.continuous.continuousAt.eventually g2] with y hy
      rw [Homeomorph.symm_apply_apply] at hy; exact hy
    · filter_upwards [v.continuous.continuousAt.eventually g3] with y hy
      rw [Homeomorph.symm_apply_apply] at hy; exact hy
end A
end MilnorFibres.PeriodMap

#print axioms MilnorFibres.PeriodMap.period_of
#print axioms MilnorFibres.PeriodMap.period_new
