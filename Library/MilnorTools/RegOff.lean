/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftMem
public import Library.MilnorTools.FrameUniq

@[expose] public section

/-!
# A flat map to the orbit space is a covering

Setting. `W` has rank at least 2 and `m ≥ 2`. `G` is a flat map from the regular points of the fan of level `m` to the regular orbit space.

HAND PROOF.
1. (`reg_off`) A point is regular if and only if it is on no mirror of the fan.
2. (`box`) Near each point of the orbit space, the values of a frame of flat functions are coordinates. A small box in these coordinates, with `G`, has the data that the theorem on sections over a box needs.
3. (`secs`) By this theorem, with the condition on the mirrors (`mir_all`), `G` is injective near each point, and through each preimage of a point of the box there is a continuous section over the whole box.
4. (`lho`) So `G` is a local homeomorphism. Two sections over the connected box are equal or have disjoint images. So `G` is a covering over the box. The image of `G` is open and closed in the connected orbit space, so `G` is onto.
5. `G` is constant on the orbits of `W`. So it factors through a map `Gb` of the orbit space, and `Gb` is a covering too, because the quotient map is a covering.
6. A covering of a connected space with one fibre of one point is a homeomorphism. Also, if `Gb` carries the loops to loops that generate the fundamental group, then `Gb` is injective: a path between two points of one fibre goes to a loop, and this loop is the image of a loop at the first point, so by unique lifting the path is closed.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

open Topology Filter

namespace COVERM

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

noncomputable def Qz (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : Set ((ℤ × B) × (B →₀ ℝ))) : ℂ :=
  ((∑ b ∈ A', gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * (QL χ st m A' z b).re : ℝ) : ℂ) + (((QU χ st m A z a).im : ℝ) : ℂ) * Complex.I

/-- `G` is a FLAT MAP of level `m` from the regular part of `V_ℂ` (with the fan of level `m`) to the orbit space `V_ℂ^reg / W`, with frames in the real form `R`: it is continuous, constant on the orbits of `W`,
and for each regular point `z₀`, each lift `e` of `G(z₀)`, each linked pair `(A, A')` with `z₀` in its cone and each numbering `x` of the vertices of `A` there is a frame `g` of solutions of level `m` near `e`, with all `g_i` in `R(e)`,
such that `Qz(z)_(x i) = g_i(e')` for all `z` near `z₀` and all lifts `e'` of `G(z)` near `e`. -/
structure IsFlatm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (G : Reg cs → Orb cs) : Prop where
  cont : Continuous G
  winv : ∀ (w : W) z, G (w • z) = G z
  flat : ∀ z₀ e : Reg cs, G z₀ = oc cs e → ∀ A A', LK χ st m A A' → (toVC cs).symm z₀.1 ∈ tau χ m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) A' → ∀ x : B ≃ A,
    ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ R e) ∧ ∀ᶠ p : Reg cs × Reg cs in 𝓝 (z₀, e), G p.1 = oc cs p.2 → ∀ i, Qz cs χ st m A A' ((toVC cs).symm p.1.1) (x i) = g (vc cs p.2.1) i

end Def

/-- **COVER AT THE LEVEL `m ≥ 2`.** `W` is a finite irreducible Coxeter group of rank at least 2, `χ` a two-colouring, `m ≥ 2`, `st` the permutation `i ↦ i*`, `R` a real form of the solutions of level `m`.
Each flat map `G` of level `m` with frames in `R` is a covering map of `V_ℂ^reg` onto `V_ℂ^reg / W`. The induced map `Gb` of `V_ℂ^reg / W` to itself is a covering map onto `V_ℂ^reg / W`; it is a homeomorphism if and only if some point has exactly one preimage;
and it is injective if the classes of the images of loops generate the fundamental group. -/
def UNIT_COVERM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealFormm cs χ m R → ∀ G, IsFlatm cs χ st m R G →
      (IsCoveringMap G ∧ Function.Surjective G) ∧
      ∃ Gb : Orb cs → Orb cs, (∀ z, Gb (oc cs z) = G z) ∧ IsCoveringMap Gb ∧ Function.Surjective Gb ∧
        ((∃ Φ : Orb cs ≃ₜ Orb cs, ∀ s, Φ s = Gb s) ↔ ∃ u, ∃! s, Gb s = u) ∧
        ∀ (hG : Continuous Gb) (s₀ : Orb cs) (T : Set (FundamentalGroup (Orb cs) (Gb s₀))), Subgroup.closure T = ⊤ →
          (∀ t ∈ T, ∃ l : FundamentalGroup (Orb cs) s₀, FundamentalGroup.map ⟨Gb, hG⟩ s₀ l = t) → Function.Injective Gb

end COVERM

namespace COVERM

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP COVA

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open CLMAXI (rv rv_emb ev_iff real_mat)

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the coordinates as a homeomorphism -/
noncomputable def TV (cs : CoxeterSystem M W) : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ VC cs where
  toEquiv := (toVC cs).toEquiv
  continuous_toFun := by
    have h : Continuous fun v : B →₀ ℝ => (v : B → ℝ) := continuous_induced_dom
    exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)
  continuous_invFun := by
    have h1 : Continuous fun z : VC cs => ((toVC cs).symm z).1 := continuous_induced_rng.2 (continuous_fst (X := B → ℝ) (Y := B → ℝ))
    have h2 : Continuous fun z : VC cs => ((toVC cs).symm z).2 := continuous_induced_rng.2 (continuous_snd (X := B → ℝ) (Y := B → ℝ))
    exact h1.prodMk h2

theorem TV_ap (z) : TV cs z = toVC cs z := rfl

theorem sm_TV (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : w • toVC cs z = toVC cs (FUSSRAY.wL cs w z) := smul_toVC cs w z

theorem rf_iff (w : W) : IsRf cs w ↔ cs.IsReflection w := by
  constructor
  · rintro ⟨u, i, h⟩; exact ⟨u, i, h⟩
  · rintro ⟨u, i, h⟩; exact ⟨u, i, h⟩

/-- the regular points are the points off the mirrors of the fan -/
theorem reg_off (z : (B →₀ ℝ) × (B →₀ ℝ)) : toVC cs z ∈ Reg cs ↔ (MP hM χ hm2 hst).Off z := by
  constructor
  · intro h
    by_contra hO
    obtain ⟨w, hw, h1⟩ := off_or hM χ hm2 hst hO
    exact h w ((rf_iff w).1 hw) (by rw [sm_TV, h1])
  · intro h w hw h1
    rw [sm_TV] at h1
    have h2 := (toVC cs).injective h1
    obtain ⟨A, A', hz, a, ha, h3, h4⟩ := ((RP hM χ hm2 hst).mirror (crd_all hM χ hm2 hst).1 (crd_all hM χ hm2 hst).2.1 z).1 ⟨⟨w, (rf_iff w).2 hw⟩, h2⟩
    exact (h A A' hz).1 a ha h3 h4

/-- the parts of the flat coordinate in the abstract model -/
theorem Qz_eq (A A' : Finset Cl) (z : (B →₀ ℝ) × (B →₀ ℝ)) (a : Cl) :
    Qz cs χ st m A A' z a = ((∑ b ∈ A', (MP hM χ hm2 hst).g A a b * (MP hM χ hm2 hst).re A' z b : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A z a : ℝ) : ℂ) * Complex.I := by
  unfold Qz
  have h1 : ∀ b, (QL χ st m A' z b).re = (MP hM χ hm2 hst).re A' z b := fun b => by rw [QL_eq hM χ hm2 hst]; simp
  have h2 : (QU χ st m A z a).im = (MP hM χ hm2 hst).im A z a := by rw [QU_eq hM χ hm2 hst]; simp [PM.QA]
  rw [h2]
  simp only [h1]
  rfl

theorem frame_unit {g q : (B → ℂ) → B → ℂ} {e : Reg cs} (hg : IsFramem cs χ m g e) {N : Matrix B B ℝ}
    (h : ∀ᶠ z in 𝓝 (vc cs e.1), g z = (N.map ((↑) : ℝ → ℂ)).mulVec (q z)) : IsUnit N := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hvN⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv
  have h1 : (fun i => (v i : ℂ)) = 0 := by
    refine FLOW1M.frame_uniq hg (h.mono fun z hz => ?_)
    have h2 : ∑ i, (v i : ℂ) * g z i = ∑ j, ((Matrix.vecMul v N j : ℝ) : ℂ) * q z j := by
      rw [hz]
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.ofReal_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hvN]; simp
  funext i
  have := congrFun h1 i
  simpa using this

/-- the point of the model for a regular point -/
noncomputable def pt (z : Reg cs) : (B →₀ ℝ) × (B →₀ ℝ) := (toVC cs).symm z.1

/-- the map on the model; its value on the mirrors has no meaning -/
noncomputable def Ge (G : Reg cs → Orb cs) (u₀ : Orb cs) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Orb cs := by
  classical exact if h : toVC cs z ∈ Reg cs then G ⟨toVC cs z, h⟩ else u₀

theorem Ge_of (G : Reg cs → Orb cs) (u₀ : Orb cs) {z : (B →₀ ℝ) × (B →₀ ℝ)} (h : toVC cs z ∈ Reg cs) : Ge G u₀ z = G ⟨toVC cs z, h⟩ := by
  unfold Ge; exact dite_eq_left h

theorem Ge_pt (G : Reg cs → Orb cs) (u₀ : Orb cs) (z : Reg cs) : Ge G u₀ (pt z) = G z := by
  have h : toVC cs (pt z) = z.1 := (toVC cs).apply_symm_apply _
  rw [Ge_of G u₀ (by rw [h]; exact z.2)]
  exact congrArg G (Subtype.ext h)

theorem Ge_inv {G : Reg cs → Orb cs} (hG : ∀ (w : W) z, G (w • z) = G z) (u₀ : Orb cs) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Ge G u₀ (FUSSRAY.wL cs w z) = Ge G u₀ z := by
  classical
  by_cases h : toVC cs z ∈ Reg cs
  · have h1 : toVC cs (FUSSRAY.wL cs w z) ∈ Reg cs := by rw [← sm_TV]; exact reg_smul cs w h
    rw [Ge_of G u₀ h, Ge_of G u₀ h1, ← hG w ⟨toVC cs z, h⟩]
    exact congrArg G (Subtype.ext (sm_TV w z).symm)
  · have h1 : toVC cs (FUSSRAY.wL cs w z) ∉ Reg cs := fun h1 => h (by
      rw [← sm_TV] at h1
      have := reg_smul cs w⁻¹ h1
      rwa [inv_smul_smul] at this)
    unfold Ge
    rw [dite_eq_right h, dite_eq_right h1]

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {G : Reg cs → Orb cs}

theorem orb_top (hM : IsIrreducible M) (χ : Bicolouring cs) : PathConnectedSpace (Orb cs) ∧ T2Space (Orb cs) ∧ Nonempty (Reg cs) := by
  obtain ⟨t1, t2, t3⟩ := CLMAXI.orb_top hM χ
  obtain ⟨z, hz⟩ := CS_nonempty cs χ hM
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  obtain ⟨Ψ, hΨ⟩ := CLFOLDOPP.PP_homeo cs χ hM hω hk hp
  obtain ⟨e, he⟩ := oc_surj cs (Ψ.symm ⟨z, hz⟩)
  have h1 : PathConnectedSpace (Reg cs) := isPathConnected_iff_pathConnectedSpace.1 (reg_path cs e.2)
  exact ⟨(oc_quot cs).surjective.pathConnectedSpace (oc_cont cs), t3, ⟨e⟩⟩

include hM hst hm2 in
/-- **the box**: near each point of the orbit space the data of the abstract model hold -/
theorem box (hR : IsRealFormm cs χ m R) (hG : IsFlatm cs χ st m R G) (u₀ : Orb cs) (e : Reg cs) :
    ∃ (K₁ K₂ : Set (B → ℝ)) (β : (B → ℝ) × (B → ℝ) → Orb cs) (w₀ : (B → ℝ) × (B → ℝ)), Convex ℝ K₁ ∧ Convex ℝ K₂ ∧ w₀ ∈ K₁ ×ˢ K₂ ∧ β w₀ = oc cs e ∧ Dat (MP hM χ hm2 hst) (K₁ ×ˢ K₂) β (Ge G u₀) ∧
      IsOpenEmbedding fun b : (K₁ ×ˢ K₂ : Set _) => β b.1 := by
  classical
  obtain ⟨q, hq, hqn⟩ := FLOWM.frame_nhds cs hR e
  obtain ⟨H, hH1, hH2⟩ := ORTHM.frame_inv hq
  obtain ⟨Ue, hUe, hUi⟩ := CLCOVER.oc_inj hM χ e
  have : Nonempty (Reg cs) := ⟨e⟩
  let K : OpenPartialHomeomorph (Reg cs) ((B → ℝ) × (B → ℝ)) := (rv_emb.toOpenPartialHomeomorph (rv cs)).trans (H.transHomeomorph cxH.symm)
  have hKs : ∀ e', e' ∈ K.source ↔ rv cs e' ∈ H.source := fun e' => by simp [K]
  have hKe : ∀ e', cxH (K e') = q (rv cs e') := fun e' => by
    show cxH (cxH.symm (H (rv cs e'))) = _
    rw [Homeomorph.apply_symm_apply, hH2]
  have heK : e ∈ K.source := (hKs e).2 hH1
  have hsy : Tendsto K.symm (𝓝 (K e)) (𝓝 e) := K.tendsto_symm heK
  have h3 : ∀ᶠ b in 𝓝 (K e), b ∈ K.target ∧ (IsFramem cs χ m q (K.symm b) ∧ (∀ i, (fun z => q z i) ∈ R (K.symm b)) ∧ ∀ f, f ∈ R (K.symm b) ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs (K.symm b).1), f z = ∑ i, (c i : ℂ) * q z i) ∧ K.symm b ∈ Ue :=
    Filter.Eventually.and (K.open_target.mem_nhds (K.map_source heK)) ((hsy.eventually hqn).and (hsy hUe))
  obtain ⟨U1, hU1, U2, hU2, hUU⟩ := mem_nhds_prod_iff.1 h3
  obtain ⟨ε1, hε1, hb1⟩ := Metric.mem_nhds_iff.1 hU1
  obtain ⟨ε2, hε2, hb2⟩ := Metric.mem_nhds_iff.1 hU2
  set K1 := Metric.ball (K e).1 ε1
  set K2 := Metric.ball (K e).2 ε2
  have hbox := fun b (hb : b ∈ K1 ×ˢ K2) => hUU (show b ∈ U1 ×ˢ U2 from ⟨hb1 hb.1, hb2 hb.2⟩)
  have hqb : ∀ b ∈ K.target, q (rv cs (K.symm b)) = cxH b := fun b hb => by rw [← hKe, K.right_inv hb]
  have hTo : IsOpen (K1 ×ˢ K2) := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hinj : Set.InjOn (fun b => oc cs (K.symm b)) (K1 ×ˢ K2) := fun b hb b' hb' h => by
    have h4 := hUi (hbox b hb).2.2 (hbox b' hb').2.2 h
    rw [← K.right_inv (hbox b hb).1, h4, K.right_inv (hbox b' hb').1]
  have hbc : ContinuousOn (fun b => oc cs (K.symm b)) (K1 ×ˢ K2) := (oc_cont cs).comp_continuousOn (K.continuousOn_symm.mono fun b hb => (hbox b hb).1)
  refine ⟨K1, K2, fun b => oc cs (K.symm b), K e, convex_ball _ _, convex_ball _ _, ⟨Metric.mem_ball_self hε1, Metric.mem_ball_self hε2⟩, congrArg (oc cs) (K.left_inv heK), ?_, ?_⟩
  · refine ⟨(crd_all hM χ hm2 hst).1, (crd_all hM χ hm2 hst).2.1, hTo, (convex_ball _ _).prod (convex_ball _ _), hinj, hbc, fun z hz => ?_, fun z hz w hw hzw A A' hAt => ?_⟩
    · have hz' := (reg_off hM χ hm2 hst z).2 hz
      have ho : IsOpen {z : (B →₀ ℝ) × (B →₀ ℝ) | toVC cs z ∈ Reg cs} := (isOpen_reg cs).preimage (TV cs).continuous
      have hc : ContinuousOn (Ge G u₀) {z : (B →₀ ℝ) × (B →₀ ℝ) | toVC cs z ∈ Reg cs} := by
        rw [continuousOn_iff_continuous_restrict]
        have h5 : Continuous fun z : {z : (B →₀ ℝ) × (B →₀ ℝ) | toVC cs z ∈ Reg cs} => G ⟨toVC cs z.1, z.2⟩ := hG.cont.comp (((TV cs).continuous.comp continuous_subtype_val).subtype_mk _)
        exact h5.congr fun z => (Ge_of G u₀ z.2).symm
      exact hc.continuousAt (ho.mem_nhds hz')
    · have hz' := (reg_off hM χ hm2 hst z).2 hz
      have hzr : pt (cs := cs) ⟨toVC cs z, hz'⟩ = z := (toVC cs).symm_apply_apply z
      rw [Ge_of G u₀ hz'] at hzw
      obtain ⟨hwt, ⟨hw1, hw2, hw3⟩, -⟩ := hbox w hw
      have hcard : Fintype.card B = Fintype.card A := by
        rw [Fintype.card_coe]; exact ((MP hM χ hm2 hst).cd ((MP hM χ hm2 hst).lkF hAt.1).1).symm
      let x : B ≃ A := Fintype.equivOfCardEq hcard
      obtain ⟨g, g1, g2, g3⟩ := hG.flat ⟨toVC cs z, hz'⟩ (K.symm w) hzw A A' hAt.1 ((tau_iff hM χ hm2 hst hAt.1 _).2 (by rw [show (toVC cs).symm (toVC cs z) = z from hzr]; exact hAt)) x
      obtain ⟨N, hN⟩ := real_mat (q := q) fun i => (hw3 _).1 (g2 i)
      have hNu : IsUnit N := frame_unit χ g1 hN
      have hNd : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 hNu
      let f : Cl → (B → ℝ) := fun a => if h : a ∈ A then fun j => N⁻¹ j (x.symm ⟨a, h⟩) else 0
      have hf : ∀ c : Cl → ℝ, ∑ a ∈ A, c a • f a = N⁻¹.mulVec fun i => c (x i) := fun c => by
        rw [← Finset.sum_coe_sort A fun a => c a • f a, ← Equiv.sum_comp x]
        funext j
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : f (x i) = fun j => N⁻¹ j i := by
          show (if h : (x i : Cl) ∈ A then fun j => N⁻¹ j (x.symm ⟨x i, h⟩) else 0) = _
          rw [dite_eq_left (x i).2]; simp
        rw [this]; exact mul_comm _ _
      have hNN : ∀ v, N⁻¹.mulVec (N.mulVec v) = v := fun v => by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hNd, Matrix.one_mulVec]
      have hNN' : ∀ v, N.mulVec (N⁻¹.mulVec v) = v := fun v => by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hNd, Matrix.one_mulVec]
      have key : ∀ (z' : (B →₀ ℝ) × (B →₀ ℝ)) (e' : Reg cs), (∀ i, Qz cs χ st m A A' z' (x i) = g (vc cs e'.1) i) → g (vc cs e'.1) = (N.map ((↑) : ℝ → ℂ)).mulVec (q (vc cs e'.1)) →
          (∑ a ∈ A, (∑ b ∈ A', (MP hM χ hm2 hst).g A a b * (MP hM χ hm2 hst).re A' z' b) • f a, ∑ a ∈ A, (MP hM χ hm2 hst).im A z' a • f a) = K e' := fun z' e' h5 h6 => by
        have h7 : cx (fun i => ∑ b ∈ A', (MP hM χ hm2 hst).g A (x i) b * (MP hM χ hm2 hst).re A' z' b) (fun i => (MP hM χ hm2 hst).im A z' (x i)) = cx (N.mulVec (K e').1) (N.mulVec (K e').2) := by
          have h8 : cx (K e').1 (K e').2 = q (vc cs e'.1) := hKe e'
          have h12 : cx (N.mulVec (K e').1) (N.mulVec (K e').2) = (N.map ((↑) : ℝ → ℂ)).mulVec (cx (K e').1 (K e').2) := (cx_mul N _ _).symm
          rw [h12, h8, ← h6]
          funext i
          rw [← h5 i, Qz_eq hM χ hm2 hst]; rfl
        have h9 := cxH.injective (a₁ := (_, _)) (a₂ := (_, _)) h7
        have h10 := (Prod.mk.inj h9).1
        have h11 := (Prod.mk.inj h9).2
        refine Prod.ext ?_ ?_
        · show ∑ a ∈ A, _ • f a = _
          rw [hf fun a => ∑ b ∈ A', (MP hM χ hm2 hst).g A a b * (MP hM χ hm2 hst).re A' z' b]; exact (congrArg N⁻¹.mulVec h10).trans (hNN _)
        · show ∑ a ∈ A, _ • f a = _
          rw [hf fun a => (MP hM χ hm2 hst).im A z' a]; exact (congrArg N⁻¹.mulVec h11).trans (hNN _)
      refine ⟨f, ?_, ?_, ?_⟩
      · have h5 : ⇑(NL A f) = N⁻¹.mulVec ∘ fun p i => p (x i) := by
          funext p
          rw [Function.comp_apply, NL_ap]
          have := hf fun a => if h : a ∈ A then p ⟨a, h⟩ else 0
          rw [← Finset.sum_coe_sort A] at this
          simp only [Finset.coe_mem, dite_true, Subtype.coe_eta] at this
          exact this
        unfold Bj
        rw [h5]
        refine Function.Bijective.comp ⟨fun v v' h => ?_, fun v => ⟨N.mulVec v, hNN v⟩⟩ ⟨fun p p' h => funext fun a => ?_, fun p => ⟨fun a => p (x.symm a), funext fun i => by simp⟩⟩
        · rw [← hNN' v, h, hNN']
        · have := congrFun h (x.symm a); simpa using this
      · have h5 := g3.self_of_nhds hzw
        have h6 := key z (K.symm w) (fun i => by have := h5 i; rwa [show (toVC cs).symm (toVC cs z) = z from hzr] at this) hN.self_of_nhds
        rw [h6, K.right_inv hwt]
      ·
        rw [nhds_prod_eq, eventually_prod_iff] at g3
        obtain ⟨p1, hp1, p2, hp2, hp⟩ := g3
        have hN' : ∀ᶠ e' in 𝓝 (K.symm w), g (rv cs e') = (N.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) := ev_iff.2 hN
        have hsrc : ∀ᶠ e' in 𝓝 (K.symm w), e' ∈ K.source := K.open_source.mem_nhds (K.map_target hwt)
        have h5 : ∀ᶠ u in 𝓝 (oc cs (K.symm w)), ∃ e', (p2 e' ∧ g (rv cs e') = (N.map ((↑) : ℝ → ℂ)).mulVec (q (rv cs e')) ∧ e' ∈ K.source) ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds (hp2.and (hN'.and hsrc))
        have ho : IsOpen {z : (B →₀ ℝ) × (B →₀ ℝ) | toVC cs z ∈ Reg cs} := (isOpen_reg cs).preimage (TV cs).continuous
        have h6 : Tendsto (fun z' : {z : (B →₀ ℝ) × (B →₀ ℝ) | toVC cs z ∈ Reg cs} => (⟨toVC cs z'.1, z'.2⟩ : Reg cs)) (𝓝 ⟨z, hz'⟩) (𝓝 ⟨toVC cs z, hz'⟩) := (((TV cs).continuous.comp continuous_subtype_val).subtype_mk _).tendsto _
        have h7 : Tendsto G (𝓝 ⟨toVC cs z, hz'⟩) (𝓝 (oc cs (K.symm w))) := by rw [← hzw]; exact hG.cont.tendsto _
        have h8 := h6.eventually (hp1.and (h7.eventually h5))
        rw [nhds_subtype_eq_comap, eventually_comap] at h8
        filter_upwards [h8, ho.mem_nhds hz'] with z' h9 hz1
        obtain ⟨b1, e', ⟨b2, b3, b4⟩, b5⟩ := h9 ⟨z', hz1⟩ rfl
        have h10 := hp b1 b2 b5.symm
        have hz2 : (toVC cs).symm (toVC cs z') = z' := (toVC cs).symm_apply_apply z'
        rw [Ge_of G u₀ hz1, ← b5]
        have h11 := key z' e' (fun i => by have := h10 i; rwa [show (toVC cs).symm (toVC cs z') = z' from hz2] at this) b3
        rw [h11]
        show _ = oc cs (K.symm (K e'))
        rw [K.left_inv b4]
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuousOn_iff_continuous_restrict.1 hbc) (fun b b' h => Subtype.ext (hinj b.2 b'.2 h)) fun V hV => ?_
    have h4 : IsOpen (Subtype.val '' V) := hTo.isOpenMap_subtype_val V hV
    have h5 := K.isOpen_image_symm_of_subset_target h4 (by rintro _ ⟨b, -, rfl⟩; exact (hbox b.1 b.2).1)
    have h6 := (oc_quot cs).isOpenMap _ h5
    rwa [Set.image_image, Set.image_image] at h6

include hM hst hm2 in
/-- sections through each point over a box, in the regular part -/
theorem secs (hB : 2 ≤ Fintype.card B) (hR : IsRealFormm cs χ m R) (hG : IsFlatm cs χ st m R G) (e : Reg cs) :
    ∃ (T : Set ((B → ℝ) × (B → ℝ))) (P : T → Orb cs) (t₀ : T), PreconnectedSpace T ∧ IsOpenEmbedding P ∧ P t₀ = oc cs e ∧ (∀ (s : Reg cs) t, G s = P t → ∃ F : T → Reg cs, Continuous F ∧ F t = s ∧ ∀ t', G (F t') = P t') ∧
      ∀ s : Reg cs, G s = oc cs e → ∃ V ∈ 𝓝 s, Set.InjOn G V := by
  obtain ⟨-, t2, -⟩ := orb_top hM χ
  obtain ⟨K₁, K₂, β, w₀, c1, c2, h1, h2, D, h3⟩ := box hM χ hm2 hst hR hG (oc cs e) e
  have hMir := mir_all hM χ hm2 hst hB D fun w z => Ge_inv hG.winv _ w z
  have hoff : ∀ s : Reg cs, (MP hM χ hm2 hst).Off (pt s) := fun s => (reg_off hM χ hm2 hst _).1 (by rw [show toVC cs (pt s) = s.1 from (toVC cs).apply_symm_apply _]; exact s.2)
  refine ⟨K₁ ×ˢ K₂, fun b => β b.1, ⟨w₀, h1⟩, isPreconnected_iff_preconnectedSpace.1 (c1.prod c2).isPreconnected, h3, h2, fun s t hst' => ?_, fun s hs => ?_⟩
  · obtain ⟨F, f1, f2, f3⟩ := sec D c2 hMir (hoff s) t.2 ((Ge_pt G _ s).trans hst')
    refine ⟨fun b => ⟨toVC cs (F b.1), (reg_off hM χ hm2 hst _).2 (f3 _ b.2).1⟩, ((TV cs).continuous.comp (continuousOn_iff_continuous_restrict.1 f1)).subtype_mk _, Subtype.ext ?_, fun b => ?_⟩
    · show toVC cs (F t.1) = s.1
      rw [f2]; exact (toVC cs).apply_symm_apply _
    · exact (Ge_of G _ ((reg_off hM χ hm2 hst _).2 (f3 _ b.2).1)).symm.trans (f3 _ b.2).2
  · obtain ⟨N, hN, hi⟩ := locinj D (hoff s) h1 ((Ge_pt G _ s).trans (hs.trans h2.symm))
    have hc : Continuous (pt (cs := cs)) := (TV cs).symm.continuous.comp continuous_subtype_val
    refine ⟨pt ⁻¹' N, hc.continuousAt.preimage_mem_nhds hN, fun a ha b hb hab => ?_⟩
    have h5 := hi ha hb ((Ge_pt G _ a).trans (hab.trans (Ge_pt G _ b).symm))
    exact Subtype.ext ((toVC cs).symm.injective h5)

/-- a continuous map with sections over open charts through all points and local injectivity is a local homeomorphism -/
theorem lho {S O : Type} [TopologicalSpace S] [TopologicalSpace O] {G : S → O} (hG : Continuous G) (h : ∀ s, ∃ (T : Type) (_ : TopologicalSpace T) (P : T → O) (t : T) (F : T → S), IsOpenEmbedding P ∧ Continuous F ∧ F t = s ∧ ∀ t', G (F t') = P t')
    (hi : ∀ s, ∃ V ∈ 𝓝 s, Set.InjOn G V) : IsLocalHomeomorph G := by
  have ho : IsOpenMap G := by
    rw [isOpenMap_iff_nhds_le]
    intro s V hV
    obtain ⟨T, _, P, t, F, h1, h2, h3, h4⟩ := h s
    have h5 : ∀ᶠ t' in 𝓝 t, F t' ∈ G ⁻¹' V := h2.continuousAt.eventually_mem (by rw [h3]; exact hV)
    have h6 := h1.isOpenMap.image_mem_nhds h5
    rw [← h3, h4]
    filter_upwards [h6] with u ⟨t', h7, h8⟩
    rw [← h8, ← h4]; exact h7
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun s => ?_
  obtain ⟨V, hV, hi⟩ := hi s
  obtain ⟨U, hUV, hUo, hsU⟩ := mem_nhds_iff.1 hV
  exact ⟨U, hUo.mem_nhds hsU, IsOpenEmbedding.of_continuous_injective_isOpenMap (hG.comp continuous_subtype_val) (fun a b h => Subtype.ext (hi (hUV a.2) (hUV b.2) h)) (ho.comp hUo.isOpenMap_subtype_val)⟩

end Prf

theorem unitProof_COVERM : UNIT_COVERM := by
  intro B W _ _ M _ _ cs hM hB χ m hm2 st hst R hR G hG
  obtain ⟨t1, t2, ⟨e₀⟩⟩ := orb_top hM χ
  have hS := secs hM χ hm2 hst hB hR hG
  have hinj : ∀ s : Reg cs, ∃ V ∈ 𝓝 s, Set.InjOn G V := fun s => by
    obtain ⟨e, he⟩ := oc_surj cs (G s)
    obtain ⟨T, P, t₀, -, -, -, -, h5⟩ := hS e
    exact h5 s he.symm
  have hlG : IsLocalHomeomorph G := lho hG.cont (fun s => by
    obtain ⟨e, he⟩ := oc_surj cs (G s)
    obtain ⟨T, P, t₀, -, h2, h3, h4, -⟩ := hS e
    obtain ⟨F, f1, f2, f3⟩ := h4 s t₀ (he.symm.trans h3.symm)
    exact ⟨T, inferInstance, P, t₀, F, h2, f1, f2, f3⟩) hinj
  have cG : IsCoveringMap G := fun u => by
    obtain ⟨e, rfl⟩ := oc_surj cs u
    obtain ⟨T, P, t₀, h1, h2, h3, h4, -⟩ := hS e
    have := CLCOVER.ec h2 hlG h4 t₀
    rwa [h3] at this
  have sG : Function.Surjective G := Set.range_eq_univ.1 (IsClopen.eq_univ ⟨CLCOVER.cov_range cG, cG.isOpenMap.isOpen_range⟩ ⟨_, ⟨e₀, rfl⟩⟩)
  choose sc hsc using oc_surj cs
  let Gb : Orb cs → Orb cs := fun u => G (sc u)
  have hGb : ∀ z, Gb (oc cs z) = G z := fun z => by
    obtain ⟨w, hw⟩ := (oc_eq cs).1 (hsc (oc cs z))
    have h1 : sc (oc cs z) = w • z := Subtype.ext hw.symm
    show G (sc (oc cs z)) = G z
    rw [h1, hG.winv]
  have hcomp : Gb ∘ oc cs = G := funext hGb
  have cGb : Continuous Gb := by rw [(oc_quot cs).isQuotientMap.continuous_iff, hcomp]; exact hG.cont
  have hlGb : IsLocalHomeomorph Gb := lho cGb (fun u => by
    obtain ⟨s, rfl⟩ := oc_surj cs u
    obtain ⟨e, he⟩ := oc_surj cs (G s)
    obtain ⟨T, P, t₀, -, h2, h3, h4, -⟩ := hS e
    obtain ⟨F, f1, f2, f3⟩ := h4 s t₀ (he.symm.trans h3.symm)
    exact ⟨T, inferInstance, P, t₀, oc cs ∘ F, h2, (oc_cont cs).comp f1, congrArg (oc cs) f2, fun t' => (hGb _).trans (f3 t')⟩) fun u => by
      obtain ⟨s, rfl⟩ := oc_surj cs u
      obtain ⟨V, hV, hi⟩ := hinj s
      refine ⟨oc cs '' V, (oc_quot cs).isOpenMap.image_mem_nhds hV, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      rw [hGb, hGb] at hab
      rw [hi ha hb hab]
  have cvb : IsCoveringMap Gb := fun u => by
    obtain ⟨e, rfl⟩ := oc_surj cs u
    obtain ⟨T, P, t₀, h1, h2, h3, h4, -⟩ := hS e
    have := CLCOVER.ec h2 hlGb (fun s t hst' => by
      obtain ⟨z, rfl⟩ := oc_surj cs s
      obtain ⟨F, f1, f2, f3⟩ := h4 z t ((hGb z).symm.trans hst')
      exact ⟨oc cs ∘ F, (oc_cont cs).comp f1, congrArg (oc cs) f2, fun t' => (hGb _).trans (f3 t')⟩) t₀
    rwa [h3] at this
  have sGb : Function.Surjective Gb := fun u => by obtain ⟨z, hz⟩ := sG u; exact ⟨oc cs z, (hGb z).trans hz⟩
  refine ⟨⟨cG, sG⟩, Gb, hGb, cvb, sGb, ⟨?_, ?_⟩, fun hc s₀ T hT hl => CLCOVER.cov_pi1 cvb hc s₀ T hT hl⟩
  · rintro ⟨Φ, hΦ⟩
    refine ⟨Φ (oc cs e₀), oc cs e₀, (hΦ _).symm, fun s hs => ?_⟩
    have hs : Gb s = Φ (oc cs e₀) := hs
    exact Φ.injective ((hΦ s).trans hs)
  · rintro ⟨u, s, hs, hu⟩
    have hinj' := CLCOVER.cov_inj cvb ⟨u, fun a b ha hb => (hu a ha).trans (hu b hb).symm⟩
    exact ⟨(Equiv.ofBijective Gb ⟨hinj', sGb⟩).toHomeomorphOfContinuousOpen cGb cvb.isOpenMap, fun s => rfl⟩

end COVERM
