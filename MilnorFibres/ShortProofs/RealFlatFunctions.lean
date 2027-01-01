/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all MilnorFibres.ShortProofs.BaseLoops
public import MilnorFibres.ShortProofs.AppendixAllLevels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The real flat functions under the period map, for every level `m ≥ 1`

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Proposition A.13 (prop:full): "`f ↦ f ∘ Ψ` is an isomorphism from the local system of the flat functions onto `𝒮^𝓜` that maps the real flat functions to the real ones".
The theorem is `RealForms.full_period_map_real`; words, hand proof and fidelity statement are in its comment. `shift`, `chart_frame` and `forms_chart` are its steps.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace RealForms
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM
open SOLM (IsSolm)
open HREALM (IsRealFormm)
open Z3Flat (IsRl)
open Z3Per (IsPR)
open PLZ5
open ODDPLAN (uS)
open CLHREAL (wC)
open Set (Icc)
open private chamber_value rotated_chamber from MilnorFibres.ShortProofs.BaseLoops

section Loc
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm hst in
/-- a step in the first parts: `Q^A(z + ∑ t_a ρ_1(a)) = Q^A(z) + t` for `t ≥ 0` on `A`, and the point stays in the star of `A` -/
theorem shift {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) (t : Cl → ℝ) (ht : ∀ a, 0 ≤ t a) :
    z + ∑ a ∈ A, t a • rv χ m false a ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (z + ∑ a ∈ A, t a • rv χ m false a) a = QU χ st m A z a + t a := by
  set P := K1.FLATCHARTS.MP hM χ hm hst
  rw [K1.FLATCHARTS.Stc_eq hM χ hm hst] at hz ⊢
  obtain ⟨A', h⟩ := hz
  have hpos : (∀ a, 0 ≤ P.psi z a) ∧ ∀ b, 0 ≤ P.phi z b := ⟨P.psi0 z, P.phi0 z⟩
  have hu := P.uni h.1 (fun a => P.psi z a + if a ∈ A then t a else 0) (P.phi z) (fun a => add_nonneg (hpos.1 a) (by split_ifs; exacts [ht a, le_rfl])) hpos.2
    (fun a ha => by rw [h.2.1 a ha, if_neg ha, add_zero]) h.2.2 (z + ∑ a ∈ A, t a • rv χ m false a) (by
      conv_lhs => rw [h.eq]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [if_pos ha, add_smul]; rfl)
  refine ⟨⟨A', h.1, fun a ha => ?_, fun b hb => ?_⟩, fun a ha => ?_⟩
  · rw [hu.1]; simp only; rw [h.2.1 a ha, if_neg ha, add_zero]
  · rw [hu.2]; exact h.2.2 b hb
  · rw [K1.FLATCHARTS.QU_eq hM χ hm hst, K1.FLATCHARTS.QU_eq hM χ hm hst]
    show ((P.psi _ a : ℝ) : ℂ) + Complex.I * ((P.im A _ a : ℝ) : ℂ) = ((P.psi _ a : ℝ) : ℂ) + Complex.I * ((P.im A _ a : ℝ) : ℂ) + (t a : ℂ)
    have e : P.im A (z + ∑ a ∈ A, t a • rv χ m false a) a = P.im A z a := by unfold PM.im; rw [hu.2]
    rw [e, hu.1]; simp only; rw [if_pos ha]; push_cast; ring

theorem comb (d : B → ℂ) (N : Matrix B B ℂ) (w : B → ℂ) : ∑ i, d i * N.mulVec w i = ∑ j, (∑ i, d i * N i j) * w j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs}

include hM hm hst in
/-- **the chart is a real frame**: near `z` the components of a flat chart are a frame of flat functions in the real form, composed with the period map -/
theorem chart_frame (hP : IsPR cs χ st m R Φ') {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FlatCh cs χ st m c) {z : V × V} (hz : z ∈ c.source) :
    ∃ e : Reg cs, vc cs e.1 = uM Φ' z ∧ ∃ g : (B → ℂ) → B → ℂ, IsFramem cs χ m g (vc cs e.1) ∧ ORTHM.IsFramem cs χ m g e ∧ (∀ i, (fun x => g x i) ∈ R e) ∧
      ∃ T S : Matrix B B ℝ, (∀ᶠ z' in 𝓝 z, c z' = (T.map ((↑) : ℝ → ℂ)).mulVec (g (uM Φ' z'))) ∧ ∀ᶠ z' in 𝓝 z, g (uM Φ' z') = (S.map ((↑) : ℝ → ℂ)).mulVec (c z') := by
  classical
  obtain ⟨hoff, z₀, hF⟩ := hc
  have hFz : FCh χ st m z c := ⟨hz, hF.dn, hF.up⟩
  obtain ⟨Φ, hΦ, -, -, -⟩ := restr hP.hol
  have sj : ∀ z' ∈ c.source, ∃ e : Reg cs, Φ' e.1 = toVC cs z' ∧ e.1 = Φ'.symm (tv cs z') := fun z' h => by
    obtain ⟨e, he⟩ := TT_surj (Φ := Φ) (hoff z' h)
    have h1 : Φ' e.1 = toVC cs z' := by
      rw [← he]; unfold ENDN.TT; rw [one_smul, rm_val, ← hΦ]; exact ((toVC cs).apply_symm_apply _).symm
    exact ⟨e, h1, by rw [Homeomorph.eq_symm_apply]; exact h1⟩
  have huM : ∀ z', uM Φ' z' = vc cs (Φ'.symm (tv cs z')) := fun z' => rfl
  obtain ⟨e, he, he'⟩ := sj z hz
  refine ⟨e, by rw [huM, he'], ?_⟩
  obtain ⟨A, hA, hzA⟩ := K1.Z3Per.Stc_cover1 hM χ hm hst z
  obtain ⟨C, y, f, hf⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hf.clu
  have hfl := K1.ENDC.flatCo hM χ hm hst hf hx hzA
  obtain ⟨g, hg, hgR, hgv⟩ := hP.perR e C y f (A : Set Cl) x hf hx ⟨_, by rw [he]; exact hfl⟩
  let v : B → Cl := fun i => cl χ st m (x i) (y (x i))
  have hvi : Function.Injective v := vert_inj hM χ hst hf hx
  have hvm : ∀ i, v i ∈ A := fun i => Finset.mem_coe.1 (by rw [vert_rng hM χ hst hf hx]; exact Set.mem_range_self i)
  -- (1) on the star of `A` the frame is `Q^A`
  have k1 : ∀ᶠ z' in 𝓝 z, z' ∈ Stc χ st m A → ∀ i, g (uM Φ' z') i = QU χ st m A z' (v i) := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hgv
    have hct : Tendsto (fun z' => Φ'.symm (tv cs z')) (𝓝 z) (𝓝 e.1) := by
      rw [he']; exact (Φ'.symm.continuous.comp (tv cs).continuous).continuousAt
    filter_upwards [hct.eventually hgv, c.open_source.mem_nhds hz] with z' h1 h2 h3 i
    obtain ⟨e₁, h4, h5⟩ := sj z' h2
    have h6 := h1 e₁ h5 _ (by rw [h4]; exact K1.ENDC.flatCo hM χ hm hst hf hx h3)
    rw [huM, ← h5]; exact (congrFun h6 i).symm
  -- (2) on the star of `A` the chart is a real matrix times `Q^A`
  obtain ⟨T₀, hT₀⟩ := hF.dn
  let T : Matrix B B ℝ := Matrix.of fun i k => T₀ A i (v k)
  have hAv : A = Finset.univ.image v := by
    apply Finset.coe_injective
    rw [vert_rng hM χ hst hf hx, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have k2 : ∀ z' ∈ c.source, z' ∈ Stc χ st m A → ∀ i, c z' i = ∑ k, (T i k : ℂ) * QU χ st m A z' (v k) := fun z' h1 h2 i => by
    rw [hT₀ z' h1 A h2 i]
    conv_lhs => rw [hAv]
    rw [Finset.sum_image fun a _ b _ h => hvi h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hAv]; rfl
  -- (3) the frame is an affine function of the chart, with complex numbers
  obtain ⟨G, hG, L, L', b, b', l1, l2⟩ := LV1.PLZ5.flat_fr hM χ hm hst hP.hol hFz (hoff z hz)
  have hez : uM Φ' z = vc cs e.1 := by rw [huM, he']
  rw [hez] at hG l1 l2
  choose a ha using fun i => hG.2.2 _ (hg.1 i)
  have hcu : Tendsto (uM Φ') (𝓝 z) (𝓝 (vc cs e.1)) := by rw [← hez]; exact (uM Φ').continuous.continuousAt
  let P : Matrix B B ℂ := Matrix.of fun i j => ∑ k, a i k * L' k j
  let q : B → ℂ := fun i => ∑ k, a i k * b' k
  have k3 : ∀ᶠ z' in 𝓝 z, g (uM Φ' z') = P.mulVec (c z') + q := by
    filter_upwards [hcu.eventually (eventually_all.2 ha), hcu.eventually l2] with z' h1 h2
    funext i
    rw [h1 i, h2, Homeomorph.symm_apply_apply]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, P, q, Matrix.of_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  let TC : Matrix B B ℂ := T.map ((↑) : ℝ → ℂ)
  -- (4) so `w = (P T) w + q` for the values `w` of `Q^A` near `z` on the star
  have k4 : ∀ᶠ z' in 𝓝 z, z' ∈ Stc χ st m A → (fun i => QU χ st m A z' (v i)) = (P * TC).mulVec (fun i => QU χ st m A z' (v i)) + q := by
    filter_upwards [k1, k3, c.open_source.mem_nhds hz] with z' h1 h2 h3 h4
    have h5 : c z' = TC.mulVec fun i => QU χ st m A z' (v i) := funext fun i => k2 z' h3 h4 i
    rw [← Matrix.mulVec_mulVec, ← h5, ← h2]
    exact funext fun i => (h1 h4 i).symm
  have hPT : P * TC = 1 := by
    have key : ∀ k, (P * TC).mulVec (Pi.single k (1 : ℂ)) = Pi.single k 1 := fun k => by
      have hct : Tendsto (fun s : ℝ => z + ∑ a ∈ A, (if a = v k then s else 0) • rv χ m false a) (𝓝[>] 0) (𝓝 z) := by
        have h1 : ∀ s : ℝ, ∑ a ∈ A, (if a = v k then s else 0) • rv χ m false a = s • rv χ m false (v k) := fun s => by
          rw [Finset.sum_eq_single (v k)]
          · rw [if_pos rfl]
          · intro a _ h; rw [if_neg h, zero_smul]
          · intro h; exact absurd (hvm k) h
        simp only [h1]
        have h2 : Continuous fun s : ℝ => z + s • rv χ m false (v k) := continuous_const.add (continuous_id.smul continuous_const)
        have h3 := h2.tendsto 0
        rw [zero_smul, add_zero] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      obtain ⟨s, h1, hs⟩ := ((hct.eventually k4).and self_mem_nhdsWithin).exists
      have hs : 0 < s := hs
      obtain ⟨h2, h3⟩ := shift hM χ hm hst hzA (fun a => if a = v k then s else 0) fun a => by split_ifs; exacts [hs.le, le_rfl]
      have h4 := h1 h2
      have h5 := k4.self_of_nhds hzA
      have h6 : (fun i => QU χ st m A (z + ∑ a ∈ A, (if a = v k then s else 0) • rv χ m false a) (v i)) = (fun i => QU χ st m A z (v i)) + (s : ℂ) • Pi.single k (1 : ℂ) := by
        funext i
        rw [h3 _ (hvm i)]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        by_cases hik : i = k
        · subst hik; simp
        · rw [if_neg fun h => hik (hvi h), Pi.single_eq_of_ne hik]; simp
      rw [h6, Matrix.mulVec_add, Matrix.mulVec_smul, add_right_comm, ← h5] at h4
      have h7 := add_left_cancel h4
      exact (smul_right_injective _ (by exact_mod_cast hs.ne' : (s : ℂ) ≠ 0) h7).symm
    refine Matrix.ext fun i k => ?_
    have := congrFun (key k) i
    rw [Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply] using this
  have hq : q = 0 := by
    have h := k4.self_of_nhds hzA
    rw [hPT, Matrix.one_mulVec] at h
    exact (left_eq_add.1 h)
  -- (5) the inverse of a real matrix is real
  let S : Matrix B B ℝ := P.map Complex.re
  have hST : S * T = 1 := by
    refine Matrix.ext fun i k => ?_
    have := congrArg Complex.re (congrFun (congrFun hPT i) k)
    rw [Matrix.mul_apply, Complex.re_sum] at this
    rw [Matrix.mul_apply]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (this.trans ?_)
    · show (P i j).re * T j k = (P i j * (T j k : ℂ)).re
      rw [Complex.re_mul_ofReal]
    · by_cases h : i = k <;> simp [Matrix.one_apply, h]
  have hSC : (S.map ((↑) : ℝ → ℂ)) * TC = 1 := by
    have h := congrArg (fun A : Matrix B B ℝ => A.map Complex.ofRealHom) hST
    simp only [Matrix.map_mul] at h
    refine h.trans ?_
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hTP : TC * P = 1 := mul_eq_one_comm.1 hPT
  have hPS : P = S.map ((↑) : ℝ → ℂ) := by
    calc P = (S.map ((↑) : ℝ → ℂ)) * TC * P := by rw [hSC, one_mul]
      _ = _ := by rw [mul_assoc, hTP, mul_one]
  have hcT : ∀ᶠ z' in 𝓝 z, c z' = TC.mulVec (g (uM Φ' z')) := by
    filter_upwards [k3] with z' h
    rw [h, hq, add_zero, Matrix.mulVec_mulVec, hTP, Matrix.one_mulVec]
  -- (6) the frame spans: a flat function is `δ · g + β`, and `β = 0` because a flat function without derivative is `0`
  have hcb : ∀ {p : (B → ℂ) → Prop}, (∀ᶠ z' in 𝓝 z, p (uM Φ' z')) → ∀ᶠ x in 𝓝 (vc cs e.1), p x := fun {p} h => by
    have h3 : Tendsto (uM Φ').symm (𝓝 (vc cs e.1)) (𝓝 z) := by
      have := (uM Φ').symm.continuous.continuousAt (x := vc cs e.1)
      rwa [ContinuousAt, ← hez, Homeomorph.symm_apply_apply, hez] at this
    filter_upwards [h3.eventually h] with x hx
    rwa [Homeomorph.apply_symm_apply] at hx
  have hgf : IsFramem cs χ m g (vc cs e.1) := by
    refine ⟨hg.1, hg.2, fun f hf => ?_⟩
    obtain ⟨d, hd⟩ := hG.2.2 f hf
    let δ : B → ℂ := fun j => ∑ i, d i * (L' * TC) i j
    let β : ℂ := ∑ i, d i * b' i
    have h1 : ∀ᶠ x in 𝓝 (vc cs e.1), f x = ∑ j, δ j * g x j + β := hcb (by
      filter_upwards [hcu.eventually hd, hcu.eventually l2, hcT] with z' a1 a2 a3
      rw [a1, a2, Homeomorph.symm_apply_apply, a3, Matrix.mulVec_mulVec]
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [comb])
    have h2 : IsSolm cs χ m (fun x => ∑ j, δ j * g x j) (vc cs e.1) := ENDN.solm_sum cs χ Finset.univ hg.1 δ
    obtain ⟨h3, -⟩ := SOLM.isSol_lin cs χ m hf h2 1 (-1)
    have h4 : (fun x => 1 * f x + (-1) * ∑ j, δ j * g x j) =ᶠ[𝓝 (vc cs e.1)] fun _ => β := by
      filter_upwards [h1] with x hx; rw [hx]; ring
    have h5 := SOLM.sol_zero cs χ m h3 ((Z3Flat.nm_iff (cs := cs) (S := {vc cs e.1})).2 (fun y hy b hb => by rw [Set.mem_singleton_iff.1 hy]; exact _root_.CLFOLDOPP.pr_ne cs hb e.2) _ rfl) (by
      rw [h4.fderiv_eq]; simp)
    refine ⟨δ, ?_⟩
    filter_upwards [h5] with x hx
    linear_combination hx
  refine ⟨g, hgf, hg, hgR, T, S, hcT, ?_⟩
  filter_upwards [k3] with z' h
  rw [h, hq, add_zero, hPS]

include hM hm hst in
/-- the flat functions and the real flat functions in a flat chart -/
theorem forms_chart (hP : IsPR cs χ st m R Φ') {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FlatCh cs χ st m c) {z : V × V} (hz : z ∈ c.source) :
    ∃ e : Reg cs, vc cs e.1 = uM Φ' z ∧
      (∀ f : (B → ℂ) → ℂ, IsSolm cs χ m f (vc cs e.1) ↔ ∃ d : B → ℂ, ∀ᶠ z' in 𝓝 z, f (uM Φ' z') = ∑ i, d i * c z' i) ∧
      ∀ f : (B → ℂ) → ℂ, f ∈ R e ↔ ∃ d : B → ℝ, ∀ᶠ z' in 𝓝 z, f (uM Φ' z') = ∑ i, (d i : ℂ) * c z' i := by
  obtain ⟨e, he, g, hg, hg', hgR, T, S, h1, h2⟩ := chart_frame hM χ hm hst hP hc hz
  have hcu : Tendsto (uM Φ') (𝓝 z) (𝓝 (vc cs e.1)) := by rw [he]; exact (uM Φ').continuous.continuousAt
  have hcb : ∀ {p : (B → ℂ) → Prop}, (∀ᶠ z' in 𝓝 z, p (uM Φ' z')) → ∀ᶠ x in 𝓝 (vc cs e.1), p x := fun {p} h => by
    have h3 : Tendsto (uM Φ').symm (𝓝 (vc cs e.1)) (𝓝 z) := by
      have := (uM Φ').symm.continuous.continuousAt (x := vc cs e.1)
      rwa [ContinuousAt, he, Homeomorph.symm_apply_apply, ← he] at this
    filter_upwards [h3.eventually h] with x hx
    rwa [Homeomorph.apply_symm_apply] at hx
  refine ⟨e, he, fun f => ⟨fun hf => ?_, ?_⟩, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := hg.2.2 f hf
    refine ⟨fun j => ∑ i, d i * (S i j : ℂ), ?_⟩
    filter_upwards [hcu.eventually hd, h2] with z' k1 k2
    rw [k1, k2, comb]; rfl
  · rintro ⟨d, hd⟩
    have k : ∀ᶠ x in 𝓝 (vc cs e.1), ∑ j, (∑ i, d i * (T i j : ℂ)) * g x j = f x := hcb (by
      filter_upwards [hd, h1] with z' k1 k2
      rw [k1, k2, comb]; rfl)
    exact SOLM.isSol_congr cs χ m k (ENDN.solm_sum cs χ Finset.univ hg.1 _)
  · obtain ⟨d, hd⟩ := Z3Per.real_span hP.real.form hg' hgR hf
    refine ⟨fun j => ∑ i, d i * S i j, ?_⟩
    filter_upwards [hcu.eventually hd, h2] with z' k1 k2
    rw [k1, k2, comb]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rfl
  · rintro ⟨d, hd⟩
    have k : ∀ᶠ x in 𝓝 (vc cs e.1), f x = ∑ j, ((∑ i, d i * T i j : ℝ) : ℂ) * g x j := hcb (by
      filter_upwards [hd, h1] with z' k1 k2
      rw [k1, k2, comb]
      exact Finset.sum_congr rfl fun j _ => by push_cast; rfl)
    have k' := Z3Per.real_lin hP.real.form hgR fun j => ∑ i, d i * T i j
    obtain ⟨q, -, hq⟩ := hP.real.form.1 e
    obtain ⟨r, hr⟩ := (hq.self_of_nhds _).1 k'
    refine (hq.self_of_nhds _).2 ⟨r, ?_⟩
    filter_upwards [k, hr] with x a1 a2
    rw [a1]; exact a2
end Loc

section Final
open Topology Filter Set
local notation "I" => unitInterval
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **Proposition A.13 (prop:full) for every `m ≥ 1`, with the clause on the real flat functions.**
WORDS. All of `AllLevels.full_period_map`: the rotation group `ϱ` exists and is unique; there is a homeomorphism `Ψ` with `Ψ(0) = 0`, `Ψ(C) = C`, that commutes with `W`, the conjugation and `ζ`, with the two scaling rules, `q_j ∘ Ψ = Q_j` on `C`, and the loops `T_j` for both lines of the formula (eq:QC).
And for the same `Ψ`: it carries the complement of the mirrors onto the regular points; `f ↦ f ∘ Ψ` is an isomorphism from the local system of the flat functions onto that of the space with the fan, and it maps the real flat functions onto the real ones. That is, in each flat chart `c` and at each point `z` of it,
the functions `f ∘ Ψ`, `f` flat near `Ψ(z)`, are exactly the complex combinations of the components of `c`, and `f` is a real flat function if and only if `f ∘ Ψ` is a real combination of the components of `c`.
HAND PROOF. The clauses of `full_period_map` have the proof given there, now with the period map `Ψ` of `K1.Z3Per.per_ex`, which comes with the real form `R`: for each facet `A` at `z` there is a frame `g` of flat functions near `Ψ(z)`, with all `g_i` in `R`, such that `g ∘ Ψ = Q^A` on the points of `St(A)` near `z`.
(1) On `St(A)` the chart is `c = T Q^A` with a real matrix `T`. (2) The chart is a frame of flat functions up to an affine map, so `g ∘ Ψ = P c + q` near `z`, with a complex matrix `P` and a vector `q`. (3) By (1) and (2) `w = P T w + q` for the values `w = Q^A(z')` at the points `z'` of `St(A)` near `z`.
For `s > 0` and `a ∈ A` the point `z + s ρ_1(a)` is in `St(A)`, and there `Q^A` has the value `Q^A(z) + s e_a` (`shift`). So `P T = 1` and `q = 0`. (4) So `P` is the inverse of the real matrix `T` and is real, and near `z` we have `g ∘ Ψ = P c`, `c = T (g ∘ Ψ)` on a full neighbourhood.
(5) A flat function `f` near `Ψ(z)` is `δ · g + β` by (2) and (4), with a constant `β`. The flat function `f - δ · g = β` has derivative `0`, so it is `0`. Hence the flat functions are the complex combinations of the `g_i`, and by (4) of the components of `c`. The real flat functions are the real combinations of the `g_i`, because all `g_i` are in `R` and they are a frame. By (4) they are the real combinations of the components of `c`.
FIDELITY. `IsRl cs χ m R` says that `R` is the real form of Section 3: `R e` are the real flat functions near the regular point `e`; `R` is constant along continuation and stable under `W`, and over `C` it is the real span of `q_i = p_i` (`i ∈ I_0`) and `q_k = i^m p_k` (`k ∈ I_1`); there is exactly one `R`. `IsSolm cs χ m f x`: `f` is a flat function of level `m` near `x`.
`FlatCh`: a chart `c`, defined outside the mirrors, with `c = T_A Q^A` and `Q^A = S_A c` on each `St(A)`, with real matrices. So its components are a basis of the real form of the local system of the space with the fan, as in the print. Equality "near `z`" is equality of germs; since `Ψ` is a homeomorphism, `f ↦ f ∘ Ψ` is injective on germs.
Not in this theorem: that `Ψ` is biholomorphic for the complex structure of the space with the fan; this is Proposition A.16 (`AllLevels.complex_structure`). `W` is irreducible. No cited hypothesis. -/
theorem full_period_map_real {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∃ R : Reg cs → Set ((B → ℂ) → ℂ), IsRl cs χ m R ∧ (∀ R', IsRl cs χ m R' → R' = R) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro →
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), FullSt cs χ m st ro Ψ ∧
      (∃ p : B → (B → ℂ) → ℂ, PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p ∧ ∀ z, Cham M z → ∀ l, QC χ m false z l = uS χ m l * p l (vc cs (toVC cs (Ψ z)))) ∧
      (∀ (σ : Bool) (j : B) (x : B → ℝ), (∀ l, l ≠ j → 0 < x l) → ∀ᶠ δ : ℝ in 𝓝[>] 0,
        ∃ γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ), γ 0 = ZQ χ m σ (Function.update x j δ) 0 ∧ γ ((m + 1) * Real.pi + 1) = FUSSRAY.wL cs (cs.simple j) (γ 0) ∧ IsLoop cs χ st m j (fun t => γ (t * ((m + 1) * Real.pi))) ∧
          (∀ φ ∈ Icc ((m + 1) * Real.pi) ((m + 1) * Real.pi + 1), Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple j) (γ φ))) ∧
          ∃ (a b a' b' : Rg cs) (κ : Path a b) (g : Path a a') (κ' : Path a' b') (h : Path b b'),
            (∀ t : I, (κ t).1 = vc cs (toVC cs (Ψ (ZQ χ m σ (Function.update x j δ) (t * m))))) ∧ (∀ t : I, (g t).1 = vc cs (toVC cs (Ψ (γ (t * ((m + 1) * Real.pi + 1)))))) ∧ (∀ t : I, (κ' t).1 = wC cs (cs.simple j) (κ t).1) ∧
            (∀ t : I, (h t).1 = zq χ m σ • hf M j (vc cs (toVC cs (Ψ (chP M (Function.update x j δ))))) t) ∧ ((κ.symm.trans g).trans κ').Homotopic h) ∧
      -- `Ψ` carries the complement of the mirrors onto the regular points of `V_ℂ`
      (∀ z, ¬ OnMir cs z ↔ toVC cs (Ψ z) ∈ Reg cs) ∧
      -- each point outside the mirrors has a flat chart, and in each flat chart `c` the map `f ↦ f ∘ Ψ` carries the flat functions onto the complex
      -- combinations of the components of `c`, and the REAL flat functions onto the REAL combinations
      (∀ z, ¬ OnMir cs z → ∃ c, FlatCh cs χ st m c ∧ z ∈ c.source) ∧
      ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, ∃ e : Reg cs, e.1 = toVC cs (Ψ z) ∧
        (∀ f : (B → ℂ) → ℂ, IsSolm cs χ m f (vc cs e.1) ↔ ∃ d : B → ℂ, ∀ᶠ z' in 𝓝 z, f (vc cs (toVC cs (Ψ z'))) = ∑ i, d i * c z' i) ∧
        ∀ f : (B → ℂ) → ℂ, f ∈ R e ↔ ∃ d : B → ℝ, ∀ᶠ z' in 𝓝 z, f (vc cs (toVC cs (Ψ z'))) = ∑ i, (d i : ℂ) * c z' i := by
  obtain ⟨st', hst', R, Φ', hP⟩ := K1.Z3Per.per_ex (m := m) hM χ hm2
  obtain rfl : st' = st := (MilnorFibres.PeriodExistence.star_unique (cs := cs) hM χ).unique hst' hst
  refine ⟨(AllLevels.tilt_flat cs hM χ m hm2 st' hst).1, R, hP.real, fun R' h => Z3Flat.real_uniq hM hm2 h hP.real, fun ro hR => ?_⟩
  have hH := hP.hol
  obtain ⟨Ψ, hu, hF⟩ := LV1.PLZ5.fullW cs hM χ m hm2 st' hst ro hR hH
  refine ⟨Ψ, hF, ?_, ?_, fun z => ⟨fun hz => ?_, fun hz h0 => ?_⟩, fun z hz => LV1.PLZ5.flat_ex hM χ hm2 hst hz, fun c hc z hz => ?_⟩
  · obtain ⟨p, hp⟩ := LV1.MilnorFibres.BaseLoops.normalize_wall hM χ hm2 hst hH
    have ep : PNorm cs χ m (fun z => vc cs (toVC cs (Ψ z))) p := by
      rw [show (fun z => vc cs (toVC cs (Ψ z))) = uM Φ' from funext hu]
      exact hp
    exact ⟨p, ep, chamber_value χ ep⟩
  · intro σ j x hx
    have hend := rotated_chamber χ (cs := cs) hF.2.2.2.2.1 σ
    have hlin : ∀ (c : ℂ) (y : B → ℂ) (t : ℝ), hf M j (c • y) t = c • hf M j y t := fun c y t => by
      unfold hf; rw [map_smul, smul_add, smul_smul, smul_eq_mul]; congr 2; ring
    filter_upwards [LV1.MilnorFibres.BaseLoops.carry_turn hM χ hm2 hst hH σ j hx] with δ h
    obtain ⟨γ, g1, g2, g3, g4, a, b, a', b', κ, g, κ', h, k1, k2, k3, k4, k5⟩ := h
    refine ⟨γ, g1, g2, g3, g4, a, b, a', b', κ, g, κ', h, fun t => (k1 t).trans (hu _).symm, fun t => (k2 t).trans (hu _).symm, k3, fun t => ?_, k5⟩
    have hb : b.1 = zq χ m σ • vc cs (toVC cs (Ψ (chP M (Function.update x j δ)))) := by
      rw [← hend, hu]
      have := k1 1
      rw [κ.target] at this
      rw [this, show ((1 : I) : ℝ) = 1 from rfl, one_mul]
    rw [k4, hb, hlin]
  · obtain ⟨c, hc, hz'⟩ := LV1.PLZ5.flat_ex hM χ hm2 hst hz
    obtain ⟨e, h1, -⟩ := forms_chart hM χ hm2 hst hP hc hz'
    rw [← (vcH cs).injective (h1.trans (hu z).symm)]; exact e.2
  · obtain ⟨Φ, hΦ, -, -, -⟩ := restr hH
    have h1 := TT_off Φ ⟨_, hz⟩
    have h2 : TT Φ 1 ⟨_, hz⟩ = z := by
      unfold ENDN.TT; rw [one_smul, rm_val, ← hΦ]
      have h3 : toVC cs (Ψ z) = Φ'.symm (tv cs z) := (vcH cs).injective (hu z)
      show (toVC cs).symm (Φ' (toVC cs (Ψ z))) = z
      rw [h3, Homeomorph.apply_symm_apply]; exact (toVC cs).symm_apply_apply z
    rw [h2] at h1; exact h1 h0
  · obtain ⟨e, h1, h2, h3⟩ := forms_chart hM χ hm2 hst hP hc hz
    refine ⟨e, (vcH cs).injective (h1.trans (hu z).symm), fun f => (h2 f).trans ?_, fun f => (h3 f).trans ?_⟩
    · simp only [hu]
    · simp only [hu]
end Final
end RealForms
end
