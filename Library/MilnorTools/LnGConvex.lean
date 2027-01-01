/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.KKFrontier
public import Library.MilnorTools.CoordSelf

@[expose] public section

/-!
# Rank two, `m` even: the labels of a facet agree

HAND PROOF of `unitProof_RANK2`. `W` has rank two, `m` is even, and `Q` is an equivariant flat map. The labels satisfy the given label rules. The claim is that all labels of a facet agree.
1. (`contG`) Let a lift of a proper polynomial map be given near a point of a convex set. Along a segment the values of the lift have a cluster value, because the map is proper (`clusG`). If the cluster values are regular, the lift extends past the end (`ext_endG`). So the lift exists on the whole convex set.
2. (`reg_two`) Let `γ = 2cos(π/m_jk) < 2`, and let `z` be off the two simple mirrors with `Re(α_k conj α_j) ≥ -(γ/2)|α_j|²` and `≥ -(γ/2)|α_k|²`. If a positive root `bα_j + cα_k` is zero at `z`, then `b ≤ cγ/2` and `c ≤ bγ/2`. So `b = c = 0`. Hence `z` is on no mirror.
3. Lift the curve `q_j = e^(-ξ)`, `q_k = e^ξ` over the strips `|Im ξ| < lπ/2`. Near the wall `α_j = 0` the quotient `Q_j/Q_k` is `u^n G(u)` with `u = α_j/α_k`, `n ≥ m+1` and `G(0) > 0` (`loc`). So the lift is near the ray of the weight `ω_k` far to the right, and `Re(α_k conj α_j) > 0` there (`core`, `asym_cc`).
4. (`trap1`) If one of the inequalities of step 2 becomes an equality at a point of the strip, that point is a multiple of the image of its conjugate under a simple reflection. The uniqueness of lifts continues this symmetry along the path where `Re e^(2ξ)` is constant. Far to the right this contradicts step 3. So the inequalities hold in the strip, and step 1 with the section over the tube at the next line (`tubeline`) gives the lift over the next strip (`lift_step`). By induction the lift exists for `|Im ξ| < (m/2+1)π/2` (`lift_all`).
5. (`strip_ex`) The lines `Im ξ = qπ/2` lie in real cells, and neighbours are joined by half turns (`zc_half`), which are unique (`half_uniq`). So the `m+1` facets around a vertex have the cells of these lines as labels (`chain`), and the second vertex of each facet is in the closure of the label at the first vertex (`star`, `star2`).
6. (`rank2`) Let a facet have the vertices `u`, `u'`. The facet at `u'` with the label that the first facet has at `u` has a second vertex `w` in the closure of the same cell. An open convex cone in a plane has at most two boundary rays (`two_rays`). So `w = u`, the two facets are equal, and the labels agree.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : A → B → ℂ}

/-- `ψ` is a continuous lift of `f` with regular values on the set `U` -/
def SecG (Q : B → MvPolynomial B ℂ) (f : A → B → ℂ) (U : Set A) (ψ : A → B → ℂ) : Prop := ∀ v ∈ U, ContinuousAt ψ v ∧ ψ v ∈ Rg cs ∧ Fm Q (ψ v) = f v

section

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hf : Continuous f)

include P hm

theorem secG_uniq {U : Set A} (hU : IsPreconnected U) {ψ ψ' : A → B → ℂ} (h1 : SecG cs Q f U ψ) (h2 : SecG cs Q f U ψ') {v₀ : A} (h0 : v₀ ∈ U) (h : ψ v₀ = ψ' v₀) : ∀ v ∈ U, ψ v = ψ' v :=
  lift_uniq cs P hm hU (fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1⟩) (fun v hv => ⟨(h2 v hv).1, (h2 v hv).2.1⟩) (fun v hv => by rw [(h1 v hv).2.2, (h2 v hv).2.2]) h0 h

include hf

theorem nbhd_secG {T : Set A} (hT : IsCompact T) (hTc : Convex ℝ T) {g : A → B → ℂ} (hg : ContinuousOn g T) (hgR : ∀ v ∈ T, g v ∈ Rg cs) (hgF : ∀ v ∈ T, Fm Q (g v) = f v) :
    ∃ U ψ, IsOpen U ∧ Convex ℝ U ∧ T ⊆ U ∧ SecG cs Q f U ψ ∧ ∀ v ∈ T, ψ v = g v := by
  classical
  set Φ : A × (B → ℂ) → A × (B → ℂ) := fun q => (q.1, Fm Q q.2) with hΦ
  have hΦc : Continuous Φ := continuous_fst.prodMk ((Fm_cont Q).comp continuous_snd)
  have hF : Continuous fun v : A => (v, f v) := continuous_id.prodMk hf
  set gg : A → A × (B → ℂ) := fun v => (v, g v) with hgg
  have hS : IsCompact (gg '' T) := hT.image_of_continuousOn (continuousOn_id.prodMk hg)
  have hinj : Set.InjOn Φ (gg '' T) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    have h1 : v = v' := congrArg Prod.fst h
    rw [h1]
  have ch : ∀ q : A × (B → ℂ), q.2 ∈ Rg cs → ∃ e : OpenPartialHomeomorph (A × (B → ℂ)) (A × (B → ℂ)), (∀ y, e y = Φ y) ∧ q ∈ e.source := fun q hq => by
    obtain ⟨e, h1, h2, -⟩ := chart cs P hm hq
    refine ⟨(OpenPartialHomeomorph.refl A).prod e, fun y => ?_, ?_⟩
    · show ((OpenPartialHomeomorph.refl A) y.1, e y.2) = _
      rw [h1]; rfl
    · rw [OpenPartialHomeomorph.prod_source]; exact ⟨trivial, h2⟩
  obtain ⟨O₁, hO1, hO2, hO3⟩ := hinj.exists_isOpen_superset hS (fun x _ => hΦc.continuousAt) (by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨e, h1, h2⟩ := ch (gg v) (hgR v hv)
    exact ⟨e.source, e.open_source.mem_nhds h2, fun x hx y hy h => e.injOn hx hy (by rw [h1, h1, h])⟩)
  have hRo : IsOpen {q : A × (B → ℂ) | q.2 ∈ Rg cs} := (Rg_open cs).preimage continuous_snd
  set O := O₁ ∩ {q : A × (B → ℂ) | q.2 ∈ Rg cs} with hO
  have hOo : IsOpen O := hO1.inter hRo
  have hOi : Set.InjOn Φ O := hO3.mono Set.inter_subset_left
  have hSO : gg '' T ⊆ O := fun z hz => ⟨hO2 hz, by obtain ⟨v, hv, rfl⟩ := hz; exact hgR v hv⟩
  have key : ∀ z ∈ O, ∃ e : OpenPartialHomeomorph (A × (B → ℂ)) (A × (B → ℂ)), (∀ y, e y = Φ y) ∧ z ∈ e.source ∧ e.source ⊆ O := fun z hz => by
    obtain ⟨e, h1, h2⟩ := ch z hz.2
    exact ⟨e.restrOpen O hOo, h1, ⟨h2, hz⟩, fun y hy => hy.2⟩
  have hIo : IsOpen (Φ '' O) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, h1, h2, h3⟩ := key z hz
    refine mem_of_superset (e.open_target.mem_nhds (by rw [← h1]; exact e.map_source h2)) fun w hw => ⟨e.symm w, h3 (e.map_target hw), ?_⟩
    rw [← h1]; exact e.right_inv hw
  obtain ⟨δ, hδ, hsub⟩ := hT.exists_thickening_subset_open (hIo.preimage hF) (fun v hv => ⟨gg v, hSO ⟨v, hv, rfl⟩, Prod.ext rfl (hgF v hv)⟩)
  have hfst : ∀ {q : A × (B → ℂ)} {v : A}, Φ q = (v, f v) → q.1 = v ∧ Fm Q q.2 = f v := fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine ⟨Metric.thickening δ T, fun v => (Function.invFunOn Φ O (v, f v)).2, Metric.isOpen_thickening, hTc.thickening δ, Metric.self_subset_thickening hδ T, fun v hv => ?_, fun v hv => ?_⟩
  · have h1 : ∃ z ∈ O, Φ z = (v, f v) := hsub hv
    have h2 := Function.invFunOn_mem h1
    have h3 := Function.invFunOn_eq h1
    refine ⟨?_, h2.2, (hfst h3).2⟩
    obtain ⟨e, k1, k2, k3⟩ := key _ h2
    have k4 : (v, f v) ∈ e.target := by rw [← h3, ← k1]; exact e.map_source k2
    have k5 : ContinuousAt (fun v => (e.symm (v, f v)).2) v := continuous_snd.continuousAt.comp (ContinuousAt.comp (g := e.symm) (f := fun v => (v, f v)) (e.continuousAt_symm k4) hF.continuousAt)
    refine k5.congr ?_
    filter_upwards [(e.open_target.preimage hF).mem_nhds k4, Metric.isOpen_thickening.mem_nhds hv] with y y1 y2
    have h4 : ∃ z ∈ O, Φ z = (y, f y) := hsub y2
    refine congrArg Prod.snd (hOi (k3 (e.map_target y1)) (Function.invFunOn_mem h4) ?_)
    rw [Function.invFunOn_eq h4, ← k1]; exact e.right_inv y1
  · have h1 : ∃ z ∈ O, Φ z = (v, f v) := ⟨gg v, hSO ⟨v, hv, rfl⟩, Prod.ext rfl (hgF v hv)⟩
    exact congrArg Prod.snd (hOi (Function.invFunOn_mem h1) (hSO ⟨v, hv, rfl⟩) (by rw [Function.invFunOn_eq h1]; show (v, f v) = (v, Fm Q (g v)); rw [hgF v hv]))

omit P hm hf in
theorem lnG_cont (y v : A) : Continuous fun t : ℝ => y + t • (v - y) := by fun_prop

omit P hm hf in
theorem lnG_convex (y v : A) {s : Set ℝ} (hs : Convex ℝ s) : Convex ℝ ((fun t : ℝ => y + t • (v - y)) '' s) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ α β hα hβ hαβ
  refine ⟨α * t + β * t', hs ht ht' hα hβ hαβ, ?_⟩
  have h : β = 1 - α := by linarith
  subst h
  show y + (α * t + (1 - α) * t') • (v - y) = α • (y + t • (v - y)) + (1 - α) • (y + t' • (v - y))
  module

/-- the points `v` that lie with `y₀` in an open convex set with a lift that has the value `z₀` at `y₀` -/
def KG (cs : CoxeterSystem M W) (Q : B → MvPolynomial B ℂ) (f : A → B → ℂ) (y₀ : A) (z₀ : B → ℂ) : Set A := {v | ∃ U ψ, IsOpen U ∧ Convex ℝ U ∧ y₀ ∈ U ∧ v ∈ U ∧ SecG cs Q f U ψ ∧ ψ y₀ = z₀}

variable {y₀ : A} {z₀ : B → ℂ}

omit P hm hf in
theorem KG_open : IsOpen (KG cs Q f y₀ z₀) := isOpen_iff_mem_nhds.2 fun v ⟨U, ψ, h1, h2, h3, h4, h5, h6⟩ => mem_of_superset (h1.mem_nhds h4) fun y hy => ⟨U, ψ, h1, h2, h3, hy, h5, h6⟩

omit hf in
/-- the lift over `KG` -/
theorem KG_sec : ∃ ψ, SecG cs Q f (KG cs Q f y₀ z₀) ψ ∧ (y₀ ∈ KG cs Q f y₀ z₀ → ψ y₀ = z₀) := by
  classical
  choose! U ψ h1 h2 h3 h4 h5 h6 using fun v (hv : v ∈ KG cs Q f y₀ z₀) => hv
  have key : ∀ v ∈ KG cs Q f y₀ z₀, ∀ y ∈ U v, ψ y y = ψ v y := fun v hv y hy => by
    have hyK : y ∈ KG cs Q f y₀ z₀ := ⟨U v, ψ v, h1 v hv, h2 v hv, h3 v hv, hy, h5 v hv, h6 v hv⟩
    exact secG_uniq cs P hm ((h2 y hyK).inter (h2 v hv)).isPreconnected (fun x hx => h5 y hyK x hx.1) (fun x hx => h5 v hv x hx.2) ⟨h3 y hyK, h3 v hv⟩ (by rw [h6 y hyK, h6 v hv]) y ⟨h4 y hyK, hy⟩
  refine ⟨fun v => ψ v v, fun v hv => ⟨?_, (h5 v hv v (h4 v hv)).2⟩, fun h => h6 _ h⟩
  refine (h5 v hv v (h4 v hv)).1.congr ?_
  filter_upwards [(h1 v hv).mem_nhds (h4 v hv)] with y hy using (key v hv y hy).symm

theorem ext_genG {K H : Set A} (hH : Convex ℝ H) (hHK : H ⊆ K) {ψ : A → B → ℂ} (hψ : SecG cs Q f K ψ) {v : A} {z : B → ℂ} (hz : z ∈ Rg cs) (hF : Fm Q z = f v) (hc : MapClusterPt z (𝓝[H] v) ψ) :
    Tendsto ψ (𝓝[H] v) (𝓝 z) := by
  obtain ⟨e, h1, h2, h3⟩ := chartR cs P hm hz
  have h4 : f v ∈ e.target := by rw [← hF, ← h1]; exact e.map_source h2
  obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 (e.open_target.preimage hf) v h4
  have h6 : ∃ᶠ x in 𝓝[H] v, ψ x ∈ e.source := hc.frequently (e.open_source.mem_nhds h2)
  have h7 : ∀ᶠ x in 𝓝[H] v, x ∈ H ∩ Metric.ball v ε := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v hε))
  obtain ⟨x₁, h8, h9⟩ := (h6.and_eventually h7).exists
  have h10 : ∀ x ∈ H ∩ Metric.ball v ε, ψ x = e.symm (f x) := by
    refine lift_uniq cs P hm (hH.inter (convex_ball v ε)).isPreconnected (fun x hx => ⟨(hψ x (hHK hx.1)).1, (hψ x (hHK hx.1)).2.1⟩) (fun x hx => ⟨?_, h3 (e.map_target (h5 hx.2))⟩) (fun x hx => ?_) h9 ?_
    · exact ContinuousAt.comp (g := e.symm) (f := f) (e.continuousAt_symm (h5 hx.2)) hf.continuousAt
    · rw [(hψ x (hHK hx.1)).2.2, ← h1]; exact (e.right_inv (h5 hx.2)).symm
    · have := e.left_inv h8
      rw [h1, (hψ x₁ (hHK h9.1)).2.2] at this; exact this.symm
  have h11 : Tendsto (fun x => e.symm (f x)) (𝓝[H] v) (𝓝 z) := by
    have h12 : ContinuousAt (fun x => e.symm (f x)) v := ContinuousAt.comp (g := e.symm) (f := f) (e.continuousAt_symm h4) hf.continuousAt
    have h13 : e.symm (f v) = z := by rw [← hF, ← h1]; exact e.left_inv h2
    have h14 := h12.tendsto
    rw [h13] at h14
    exact h14.mono_left nhdsWithin_le_nhds
  exact h11.congr' (h7.mono fun x hx => (h10 x hx).symm)

theorem ext_endG {ψ : A → B → ℂ} (hψ : SecG cs Q f (KG cs Q f y₀ z₀) ψ) (hψ0 : ψ y₀ = z₀) (h0 : y₀ ∈ KG cs Q f y₀ z₀) {v : A} (hv : ∀ t : ℝ, 0 ≤ t → t < 1 → y₀ + t • (v - y₀) ∈ KG cs Q f y₀ z₀)
    {z : B → ℂ} (hz : z ∈ Rg cs) (hF : Fm Q z = f v) (hc : MapClusterPt z (𝓝[(fun t : ℝ => y₀ + t • (v - y₀)) '' Set.Ico 0 1] v) ψ) : v ∈ KG cs Q f y₀ z₀ := by
  classical
  by_cases hvy : v = y₀
  · rw [hvy]; exact h0
  set H := (fun t : ℝ => y₀ + t • (v - y₀)) '' Set.Ico 0 1 with hH
  have hHK : H ⊆ KG cs Q f y₀ z₀ := by rintro _ ⟨t, ht, rfl⟩; exact hv t ht.1 ht.2
  have h1 := ext_genG cs P hm hf (lnG_convex y₀ v (convex_Ico 0 1)) hHK hψ hz hF hc
  set T := (fun t : ℝ => y₀ + t • (v - y₀)) '' Set.Icc 0 1 with hT
  have hTH : ∀ x ∈ T, x ≠ v → x ∈ H := by
    rintro _ ⟨t, ht, rfl⟩ hx
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun h => hx ?_⟩, rfl⟩
    show y₀ + t • (v - y₀) = v
    rw [h, one_smul, add_sub_cancel]
  obtain ⟨U, ψ', k1, k2, k3, k4, k5⟩ := nbhd_secG cs P hm hf (T := T) (isCompact_Icc.image (lnG_cont y₀ v)) (lnG_convex y₀ v (convex_Icc 0 1)) (g := Function.update ψ v z) (fun x hx => by
      by_cases hxv : x = v
      · rw [hxv]
        exact continuousWithinAt_update_same.2 (h1.mono_left (nhdsWithin_mono _ fun y hy => hTH y hy.1 hy.2))
      · exact ((continuousAt_update_of_ne hxv).2 (hψ x (hHK (hTH x hx hxv))).1).continuousWithinAt) (fun x hx => by
      by_cases hxv : x = v
      · rw [hxv, Function.update_self]; exact hz
      · rw [Function.update_of_ne hxv]; exact (hψ x (hHK (hTH x hx hxv))).2.1) (fun x hx => by
      by_cases hxv : x = v
      · rw [hxv, Function.update_self]; exact hF
      · rw [Function.update_of_ne hxv]; exact (hψ x (hHK (hTH x hx hxv))).2.2)
  have h2 : y₀ ∈ T := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h3 : v ∈ T := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  exact ⟨U, ψ', k1, k2, k3 h2, k3 h3, k4, by rw [k5 y₀ h2, Function.update_of_ne (Ne.symm hvy), hψ0]⟩

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include hM hω hp

/-- cluster values exist, as the polynomial map is proper -/
theorem clusG {K : Set A} {ψ : A → B → ℂ} (hψ : SecG cs Q f K ψ) {v : A} {F : Filter A} [NeBot F] (hF : F ≤ 𝓝[K] v) :
    ∃ z, MapClusterPt z F ψ ∧ Fm Q z = f v ∧ ∀ S : Set (B → ℂ), IsClosed S → (∀ᶠ x in F, ψ x ∈ S) → z ∈ S := by
  have hprop := Fm_proper cs P hm hM hω hp
  have h1 : IsCompact (Fm Q ⁻¹' Metric.closedBall (f v) 1) := hprop.isCompact_preimage (isCompact_closedBall _ _)
  set U : Ultrafilter A := Ultrafilter.of F with hU
  have hUF : (U : Filter A) ≤ F := Ultrafilter.of_le F
  have h2 : ∀ᶠ x in F, x ∈ K ∧ f x ∈ Metric.closedBall (f v) 1 := by
    have h3 : ∀ᶠ x in 𝓝[K] v, x ∈ K := self_mem_nhdsWithin
    have h4 : ∀ᶠ x in 𝓝[K] v, f x ∈ Metric.closedBall (f v) 1 := mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos))
    exact hF (h3.and h4)
  obtain ⟨z, -, hz⟩ := h1.ultrafilter_le_nhds (U.map ψ) (le_principal_iff.2 (hUF (h2.mono fun x hx => by
    show Fm Q (ψ x) ∈ Metric.closedBall (f v) 1
    rw [(hψ x hx.1).2.2]; exact hx.2)))
  have h5 : Tendsto ψ U (𝓝 z) := hz
  refine ⟨z, mapClusterPt_iff_ultrafilter.2 ⟨U, hUF, h5⟩, ?_, fun S hS h => hS.mem_of_tendsto h5 (hUF h)⟩
  have h6 : Tendsto (fun x => Fm Q (ψ x)) U (𝓝 (Fm Q z)) := ((Fm_cont Q).tendsto z).comp h5
  have h7 : Tendsto f (U : Filter A) (𝓝 (f v)) := (hf.tendsto v).mono_left (hUF.trans (hF.trans nhdsWithin_le_nhds))
  exact tendsto_nhds_unique (h6.congr' (hUF (h2.mono fun x hx => (hψ x hx.1).2.2))) h7

/-- **CONTINUATION.** Let `Ω` be convex with `y₀ ∈ Ω`, and suppose that each cluster value of the lift at the end of a segment of `Ω` from `y₀`, on which the lift exists, is regular. Then the lift exists on all of `Ω`. -/
theorem contG {Ω : Set A} (hΩ : Convex ℝ Ω) (hy : y₀ ∈ Ω) (h0 : y₀ ∈ KG cs Q f y₀ z₀) {ψ : A → B → ℂ} (hψ : SecG cs Q f (KG cs Q f y₀ z₀) ψ) (hψ0 : ψ y₀ = z₀)
    (hreg : ∀ v ∈ Ω, (∀ t : ℝ, 0 ≤ t → t < 1 → y₀ + t • (v - y₀) ∈ KG cs Q f y₀ z₀) → ∀ z, Fm Q z = f v → (∀ S : Set (B → ℂ), IsClosed S → (∀ t : ℝ, 0 ≤ t → t < 1 → ψ (y₀ + t • (v - y₀)) ∈ S) → z ∈ S) → z ∈ Rg cs) :
    Ω ⊆ KG cs Q f y₀ z₀ := by
  intro v hv
  set T : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ s, 0 ≤ s → s ≤ t → y₀ + s • (v - y₀) ∈ KG cs Q f y₀ z₀} with hT
  have hT0 : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, fun s h1 h2 => by rw [le_antisymm h2 h1, zero_smul, add_zero]; exact h0⟩
  have hbd : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup T with hτ
  have hτ0 : 0 ≤ τ := le_csSup hbd hT0
  have hτ1 : τ ≤ 1 := csSup_le ⟨0, hT0⟩ fun t ht => ht.1.2
  have hbel : ∀ s, 0 ≤ s → s < τ → y₀ + s • (v - y₀) ∈ KG cs Q f y₀ z₀ := fun s h1 h2 => by
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨0, hT0⟩ h2
    exact ht.2 s h1 hst.le
  set v' : A := y₀ + τ • (v - y₀) with hv'
  have hv'Ω : v' ∈ Ω := by
    have h := hΩ hy hv (sub_nonneg.2 hτ1) hτ0 (by ring)
    convert h using 1
    rw [hv']; module
  have hseg : ∀ t : ℝ, y₀ + t • (v' - y₀) = y₀ + (t * τ) • (v - y₀) := fun t => by rw [hv']; module
  have hmem : v' ∈ KG cs Q f y₀ z₀ := by
    rcases hτ0.eq_or_lt with h | h
    · rw [hv', ← h, zero_smul, add_zero]; exact h0
    have hv1 : ∀ t : ℝ, 0 ≤ t → t < 1 → y₀ + t • (v' - y₀) ∈ KG cs Q f y₀ z₀ := fun t h1 h2 => by
      rw [hseg]; exact hbel _ (by positivity) (by nlinarith)
    set H := (fun t : ℝ => y₀ + t • (v' - y₀)) '' Set.Ico 0 1 with hH
    have hHK : H ⊆ KG cs Q f y₀ z₀ := by rintro _ ⟨t, ht, rfl⟩; exact hv1 t ht.1 ht.2
    have hne : NeBot (𝓝[H] v') := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have h3 : (1 : ℝ) ∈ closure (Set.Ico (0 : ℝ) 1) := by rw [closure_Ico (zero_ne_one)]; exact ⟨zero_le_one, le_rfl⟩
      have h4 := image_closure_subset_closure_image (lnG_cont y₀ v') ⟨1, h3, rfl⟩
      simpa using h4
    obtain ⟨z, c1, c2, c3⟩ := clusG cs P hm hf hM hω hp hψ (v := v') (F := 𝓝[H] v') (nhdsWithin_mono _ hHK)
    have hz : z ∈ Rg cs := hreg v' hv'Ω hv1 z c2 fun S hS hS' => c3 S hS (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hS' t ht.1 ht.2)
    exact ext_endG cs P hm hf hψ hψ0 h0 hv1 hz c2 c1
  have hτe : τ = 1 := by
    by_contra hne
    have hlt : τ < 1 := lt_of_le_of_ne hτ1 hne
    have h1 : ContinuousAt (fun s : ℝ => y₀ + s • (v - y₀)) τ := (lnG_cont y₀ v).continuousAt
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.preimage_mem_nhds ((KG_open cs).mem_nhds hmem))
    set t' := min 1 (τ + ε / 2) with ht'
    have h3 : t' ∈ T := by
      refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, fun s hs1 hs2 => ?_⟩
      rcases lt_or_ge s τ with h | h
      · exact hbel s hs1 h
      · refine h2 ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        have := hs2.trans (min_le_right _ _)
        linarith
    have h4 : t' ≤ τ := le_csSup hbd h3
    have h5 : τ < t' := lt_min hlt (by linarith)
    linarith
  have h := hmem
  rw [hv', hτe, one_smul, add_sub_cancel] at h
  exact h

end

end Gen

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

/-- `γ = 2 cos(π/m_jk)` -/
noncomputable def gam (M : CoxeterMatrix B) (j k : B) : ℝ := -(2 * F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot j))

/-- `Re (α_k(z) conj α_j(z))` -/
noncomputable def cc (M : CoxeterMatrix B) (j k : B) (z : B → ℂ) : ℝ := (pr M (simpleRoot k) z * (starRingEnd ℂ) (pr M (simpleRoot j) z)).re

theorem gam_comm (j k : B) : gam M j k = gam M k j := by rw [gam, gam, F16.Glue.geometricForm_comm]

theorem cc_comm (j k : B) (z : B → ℂ) : cc M j k z = cc M k j z := by
  simp only [cc, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

include cs in
theorem gam_lt {j k : B} (hjk : j ≠ k) : gam M j k < 2 := by
  have h1 : (simpleRoot j + simpleRoot k : B →₀ ℝ) ≠ 0 := fun h => by
    have h2 := DFunLike.congr_fun h j
    simp [simpleRoot, Finsupp.single_apply, hjk.symm] at h2
  have h3 := F16.Glue.geometricForm_pos cs _ h1
  simp only [map_add, LinearMap.add_apply, F16.Glue.geometricForm_simpleRoot_self] at h3
  rw [F16.Glue.geometricForm_comm (simpleRoot j) (simpleRoot k)] at h3
  rw [gam]; linarith

include cs in
theorem gam_nn {j k : B} (hjk : j ≠ k) : 0 ≤ gam M j k := by
  rw [gam, F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have h1 := F16.Glue.coxeterMatrix_ne_zero cs k j
  have h2 : M k j ≠ 1 := M.off_diagonal k j hjk.symm
  have h3 : (2 : ℝ) ≤ (M k j : ℝ) := by exact_mod_cast (by omega : 2 ≤ M k j)
  have h4 : 0 ≤ Real.cos (Real.pi / (M k j : ℝ)) := by
    refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
    · have : 0 ≤ Real.pi / (M k j : ℝ) := by positivity
      linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos h3
  linarith

theorem al_refl (j k : B) (z : B → ℂ) : al[k] (wC cs (cs.simple j) z) = al[k] z + (gam M j k : ℂ) * al[j] z := by
  rw [wC_simple, map_sub, map_smul, pr_cv, gam, smul_eq_mul]; push_cast; ring

theorem al_ne {z : B → ℂ} (hz : z ∈ Rg cs) (i : B) : al[i] z ≠ 0 := (Rg_iff cs).1 hz _ (simple_PR cs i)

include cs in
theorem pr_inj {z : B → ℂ} (h : ∀ i, al[i] z = 0) : z = 0 := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have h1 : ∀ i, gf (simpleRoot i) x = 0 ∧ gf (simpleRoot i) y = 0 := fun i => by
    have h2 := h i
    rw [pr_ptt] at h2
    constructor
    · simpa using congrArg Complex.re h2
    · simpa using congrArg Complex.im h2
  have h3 : ∀ v : B →₀ ℝ, (∀ i, gf (simpleRoot i) v = 0) → v = 0 := fun v hv => by
    by_contra hne
    refine (F16.Glue.geometricForm_pos cs v hne).ne' ?_
    rw [gf_sum]; exact Finset.sum_eq_zero fun i _ => by rw [hv, mul_zero]
  rw [h3 x fun i => (h1 i).1, h3 y fun i => (h1 i).2]
  funext i; simp [CLHREAL.ptt, cv]

include cs in
theorem pr_ext {z z' : B → ℂ} (h : ∀ i, al[i] z = al[i] z') : z = z' := sub_eq_zero.1 (pr_inj cs fun i => by rw [map_sub, h, sub_self])

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k)

include hjk hB

omit [DecidableEq B] in
theorem sum_two {E : Type*} [AddCommMonoid E] (F : B → E) : ∑ i, F i = F j + F k := by
  classical
  have : (Finset.univ : Finset B) = {j, k} := by ext i; simp [hB i]
  rw [this, Finset.sum_pair hjk]

/-- **the trap**: a point off the two simple mirrors with `Re(α_k conj α_j) ≥ -γ/2 |α_j|², -γ/2 |α_k|²` is on no mirror -/
theorem reg_two {z : B → ℂ} (h1 : al[j] z ≠ 0) (h2 : al[k] z ≠ 0) (h3 : 0 ≤ cc M j k z + gam M j k / 2 * Complex.normSq (al[j] z)) (h4 : 0 ≤ cc M j k z + gam M j k / 2 * Complex.normSq (al[k] z)) :
    z ∈ Rg cs := by
  refine (Rg_iff cs).2 fun b hb h0 => ?_
  rw [pr_sum, sum_two hjk hB] at h0
  have hnn : ∀ i, 0 ≤ b i := ((mem_PR cs).1 hb).2
  have hne : b ≠ 0 := ne_PR cs hb
  have n1 := Complex.normSq_pos.2 h1
  have n2 := Complex.normSq_pos.2 h2
  have hγ := gam_lt cs hjk
  have hγ0 := gam_nn cs hjk
  set γ := gam M j k with hγd
  set x := al[j] z
  set y := al[k] z
  have e1 : b j * Complex.normSq x + b k * cc M j k z = 0 := by
    have h5 := congrArg (fun w => (w * (starRingEnd ℂ) x).re) h0
    simp only [zero_mul, Complex.zero_re] at h5
    rw [← h5, cc, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have e2 : b k * Complex.normSq y + b j * cc M j k z = 0 := by
    have h5 := congrArg (fun w => (w * (starRingEnd ℂ) y).re) h0
    simp only [zero_mul, Complex.zero_re] at h5
    rw [← h5, cc, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have f1 : b j ≤ b k * (γ / 2) := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_nonneg (hnn k) h3
    nlinarith [mul_pos (sub_pos.2 hlt) n1]
  have f2 : b k ≤ b j * (γ / 2) := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_nonneg (hnn j) h4
    nlinarith [mul_pos (sub_pos.2 hlt) n2]
  have g1 : b j = 0 := by
    have h7 : b j ≤ b j * (γ / 2) * (γ / 2) := f1.trans (mul_le_mul_of_nonneg_right f2 (by linarith))
    have h8 : γ / 2 * (γ / 2) < 1 := by nlinarith
    nlinarith [hnn j]
  have g2 : b k = 0 := le_antisymm (by rw [g1, zero_mul] at f2; exact f2) (hnn k)
  exact hne (by
    ext i
    rcases hB i with h | h
    · rw [h, g1]; rfl
    · rw [h, g2]; rfl)

theorem refl_iff {z : B → ℂ} (h1 : al[j] z ≠ 0) : cc M j k z + gam M j k / 2 * Complex.normSq (al[j] z) = 0 → wC cs (cs.simple j) (CJ B z) = (-(starRingEnd ℂ) (al[j] z) / al[j] z) • z := fun h => by
  refine pr_ext cs fun i => ?_
  rw [map_smul, smul_eq_mul]
  rcases hB i with hi | hi
  · subst hi
    rw [CLHREAL.pr_sj_self, pr_conj]; field_simp
  · subst hi
    rw [al_refl, pr_conj, pr_conj, div_mul_eq_mul_div, eq_div_iff h1]
    have h5 : ((2 * cc M j i z + gam M j i * Complex.normSq (al[j] z) : ℝ) : ℂ) = 0 := by rw [Complex.ofReal_eq_zero]; linarith
    have h6 : (2 * cc M j i z : ℂ) = al[i] z * (starRingEnd ℂ) (al[j] z) + (starRingEnd ℂ) (al[i] z) * al[j] z := by
      have h7 := Complex.add_conj (al[i] z * (starRingEnd ℂ) (al[j] z))
      rw [map_mul, Complex.conj_conj] at h7
      rw [h7, cc]; push_cast; ring
    push_cast at h5
    rw [h6, ← Complex.mul_conj] at h5
    linear_combination h5

omit hjk hB in
theorem refl_back {z : B → ℂ} (h1 : al[j] z ≠ 0) {l : ℂ} (h : wC cs (cs.simple j) (CJ B z) = l • z) : cc M j k z + gam M j k / 2 * Complex.normSq (al[j] z) = 0 := by
  have hj := congrArg (al[j]) h
  have hk := congrArg (al[k]) h
  rw [CLHREAL.pr_sj_self, pr_conj, map_smul, smul_eq_mul] at hj
  rw [al_refl, pr_conj, pr_conj, map_smul, smul_eq_mul] at hk
  have h6 : (2 * cc M j k z : ℂ) = al[k] z * (starRingEnd ℂ) (al[j] z) + (starRingEnd ℂ) (al[k] z) * al[j] z := by
    have h7 := Complex.add_conj (al[k] z * (starRingEnd ℂ) (al[j] z))
    rw [map_mul, Complex.conj_conj] at h7
    rw [h7, cc]; push_cast; ring
  have h5 : ((2 * cc M j k z + gam M j k * Complex.normSq (al[j] z) : ℝ) : ℂ) = 0 := by
    push_cast
    rw [h6, ← Complex.mul_conj]
    linear_combination (al[j] z) * hk - (al[k] z) * hj
  rw [Complex.ofReal_eq_zero] at h5
  linarith

end

section

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m)

include P hm

variable (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)

include hM hω hp

/-- the polynomial map is real -/
theorem Fm_CJ (z : B → ℂ) (i : B) : Fm Q (CJ B z) i = (starRingEnd ℂ) (Fm Q z i) := by
  obtain ⟨q, E⟩ := ex_model' cs hm hM hω hp
  set Q' : MvPolynomial B ℂ := MvPolynomial.map (starRingEnd ℂ) (Q i) with hQ'
  have h1 : ∀ z, MvPolynomial.eval z Q' = (starRingEnd ℂ) (Fm Q (CJ B z) i) := fun z => by
    show _ = (starRingEnd ℂ) (MvPolynomial.eval (CJ B z) (Q i))
    rw [hQ', MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    congr 1
    funext l; exact (Complex.conj_conj _).symm
  have h2 : ∀ z ∈ tube M, MvPolynomial.eval z Q' = MvPolynomial.eval z (Q i) := fun z hz => by
    rw [h1]
    show (starRingEnd ℂ) (MvPolynomial.eval (CJ B z) (Q i)) = _
    rw [P.cl i _ (subset_closure (CJ_tube hz)), P.cl i _ (subset_closure hz)]
    exact E.conj cs hm hM hω i z hz
  obtain ⟨i₀⟩ := hM.1
  obtain ⟨x₀, hx₀⟩ := closure_nonempty_iff.1 ⟨_, re2c_cl cs χ hM (CLHREAL.om_cCh hω i₀)⟩
  have h3 : ∀ z, MvPolynomial.eval z Q' = MvPolynomial.eval z (Q i) := fun z => congrFun
    (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => eval_an Q' z) (fun z _ => eval_an (Q i) z) (z₀ := x₀) (by
      filter_upwards [isOpen_tube.mem_nhds hx₀] with z hz using h2 z hz)) z
  have h4 := h3 z
  rw [h1] at h4
  have h5 := congrArg (starRingEnd ℂ) h4
  rw [Complex.conj_conj] at h5
  exact h5

theorem Fm_refl (j l : B) (z : B → ℂ) : Fm Q (wC cs (cs.simple j) (CJ B z)) l = (starRingEnd ℂ) (Fm Q z l) + a j l * (starRingEnd ℂ) (Fm Q z j) := by
  rw [Fm_act cs P, Fm_CJ cs P hm hM hω hp, Fm_CJ cs P hm hM hω hp]

end

end Two

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open PP_onto PP_inj)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

theorem prodF_PR (z : B → ℂ) : CLSOL.prodF cs z = ∏ b ∈ PR cs, pr M b z := by
  have h1 := CLHREAL.sum_PR cs (X := Additive ℂ) (fun b => Additive.ofMul (pr M b z))
  have h2 := congrArg Additive.toMul h1
  rw [toMul_sum, toMul_sum] at h2
  refine Eq.trans ?_ h2
  unfold CLSOL.prodF
  exact Finset.prod_congr rfl fun u _ => by split_ifs <;> rfl

theorem det_two {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k) (A : Matrix B B ℂ) : A.det = A j j * A k k - A j k * A k j := by
  have hb : Function.Bijective (![j, k] : Fin 2 → B) := by
    constructor
    · intro x y h
      fin_cases x <;> fin_cases y <;> simp at h ⊢
      · exact hjk h
      · exact hjk h.symm
    · intro i
      rcases hB i with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hb) A, Matrix.det_fin_two]
  rfl

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

/-- the point `u ω_j + ω_k` -/
noncomputable def zu (ω : B → B →₀ ℝ) (j k : B) (u : ℂ) : B → ℂ := u • cv (ω j) + cv (ω k)

include hω in
theorem al_om (i l : B) : al[i] (cv (ω l)) = if i = l then 1 else 0 := by
  rw [pr_cv, hω l i]; split_ifs <;> simp

include hω hjk in
theorem al_zu (u : ℂ) : al[j] (zu ω j k u) = u ∧ al[k] (zu ω j k u) = 1 := by
  constructor
  · rw [zu, map_add, map_smul, al_om hω, al_om hω, if_pos rfl, if_neg hjk]; simp
  · rw [zu, map_add, map_smul, al_om hω, al_om hω, if_pos rfl, if_neg hjk.symm]; simp

include cs hω hjk hB in
theorem z_zu (z : B → ℂ) (h : al[k] z ≠ 0) : z = al[k] z • zu ω j k (al[j] z / al[k] z) := by
  refine pr_ext cs fun i => ?_
  rw [map_smul, smul_eq_mul]
  rcases hB i with hi | hi
  · rw [hi, (al_zu hjk hω _).1]; field_simp
  · rw [hi, (al_zu hjk hω _).2, mul_one]

theorem zu_cont : Continuous (zu ω j k) := by unfold zu; fun_prop

include hω hjk hB in
/-- the product of the root forms on the line -/
theorem prod_zu : ∃ S : ℂ → ℂ, (∀ u, AnalyticAt ℂ S u) ∧ S 0 ≠ 0 ∧ ∀ u, CLSOL.prodF cs (zu ω j k u) = u * S u := by
  refine ⟨fun u => ∏ b ∈ (PR cs).erase (simpleRoot j), pr M b (zu ω j k u), fun u => ?_, ?_, fun u => ?_⟩
  · refine Finset.analyticAt_fun_prod _ fun b _ => ?_
    have : (fun u => pr M b (zu ω j k u)) = fun u => u * pr M b (cv (ω j)) + pr M b (cv (ω k)) := by
      funext u; rw [zu, map_add, map_smul, smul_eq_mul]
    rw [this]; fun_prop
  · refine Finset.prod_ne_zero_iff.2 fun b hb h0 => ?_
    have hb1 := Finset.mem_of_mem_erase hb
    have hb2 := Finset.ne_of_mem_erase hb
    rw [zu, zero_smul, zero_add, pr_sum, sum_two hjk hB, al_om hω, al_om hω, if_neg hjk, if_pos rfl, mul_zero, zero_add, mul_one, Complex.ofReal_eq_zero] at h0
    have h1 : b = b j • simpleRoot j := by
      ext i
      rcases hB i with hi | hi
      · subst hi; simp [simpleRoot]
      · subst hi; simp [simpleRoot, Finsupp.single_apply, hjk, h0]
    have h2 : gf b b = 1 := F73.RootApi.form_root_self cs ((mem_PR cs).1 hb1).1
    rw [h1, map_smul, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self, smul_eq_mul, smul_eq_mul, mul_one] at h2
    have h3 : 0 ≤ b j := ((mem_PR cs).1 hb1).2 j
    have h4 : b j = 1 := by nlinarith
    exact hb2 (by rw [h1, h4, one_smul])
  · rw [prodF_PR, ← Finset.mul_prod_erase _ _ (simple_PR cs j), (al_zu hjk hω u).1]

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m)

include P hm hω hjk hB

/-- the Wronskian of the two polynomials on the line -/
theorem wron_ev : ∃ S : ℂ → ℂ, (∀ u, AnalyticAt ℂ S u) ∧ S 0 ≠ 0 ∧ ∀ u,
    deriv (fun u => Fm Q (zu ω j k u) j) u * Fm Q (zu ω j k u) k - Fm Q (zu ω j k u) j * deriv (fun u => Fm Q (zu ω j k u) k) u = u ^ m * S u := by
  obtain ⟨S, hS1, hS2, hS3⟩ := prod_zu cs hjk hB hω
  obtain ⟨c, hc, hj⟩ := P.jac
  set N : ℂ := ((m / 2 * χ.order + 1 : ℕ) : ℂ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  set d : ℂ := cv (ω j) j * cv (ω k) k - cv (ω j) k * cv (ω k) j with hd
  have hd0 : d ≠ 0 := by
    intro h0
    have h1 : cv (ω k) k • cv (ω j) - cv (ω j) k • cv (ω k) = 0 := by
      funext i
      rcases hB i with hi | hi
      · subst hi; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination h0
      · subst hi; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
    have h2 := congrArg (al[j]) h1
    have h3 := congrArg (al[k]) h1
    rw [map_sub, map_smul, map_smul, al_om hω, al_om hω, if_pos rfl, if_neg hjk, map_zero] at h2
    rw [map_sub, map_smul, map_smul, al_om hω, al_om hω, if_pos rfl, if_neg hjk.symm, map_zero] at h3
    simp only [smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h2 h3
    have h4 : cv (ω k) = cv (ω k) j • cv (simpleRoot j) := by
      funext i
      rcases hB i with hi | hi
      · subst hi; simp [CLHREAL.cv_simple]
      · subst hi; rw [h2]; simp [CLHREAL.cv_simple, Pi.single_apply, hjk.symm]
    have h5 : cv (ω j) = cv (ω j) j • cv (simpleRoot j) := by
      funext i
      rcases hB i with hi | hi
      · subst hi; simp [CLHREAL.cv_simple]
      · subst hi; rw [h3]; simp [CLHREAL.cv_simple, Pi.single_apply, hjk.symm]
    have h6 := al_om hω j k
    have h7 := al_om hω j j
    rw [h4, map_smul, pr_cv, F16.Glue.geometricForm_simpleRoot_self, if_neg hjk] at h6
    have h8 : cv (ω k) = 0 := by rw [h4]; simp at h6; rw [h6, zero_smul]
    have h9 := al_om hω k k
    rw [h8, map_zero, if_pos rfl] at h9
    exact zero_ne_one h9
  have hder : ∀ u i, deriv (fun u => Fm Q (zu ω j k u) i) u = fderiv ℂ (Fm Q) (zu ω j k u) (cv (ω j)) i := fun u i => by
    have h1 : HasDerivAt (zu ω j k) (cv (ω j)) u := by
      have := ((hasDerivAt_id u).smul_const (cv (ω j))).add_const (cv (ω k))
      rw [one_smul] at this
      exact this
    have h2 := (Fm_an Q (zu ω j k u)).differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
    exact ((hasDerivAt_pi.1 h2) i).deriv
  have heul : ∀ z i, fderiv ℂ (Fm Q) z z i = N * Fm Q z i := fun z i => by
    have h1 : HasDerivAt (fun t : ℂ => t • z) z 1 := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
    have h2 : HasFDerivAt (Fm Q) (fderiv ℂ (Fm Q) z) ((1 : ℂ) • z) := by rw [one_smul]; exact (Fm_an Q z).differentiableAt.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (1 : ℂ) h1
    have h4 : HasDerivAt (fun t : ℂ => Fm Q (t • z)) (N • Fm Q z) 1 := by
      have h5 : (fun t : ℂ => Fm Q (t • z)) = fun t : ℂ => t ^ (m / 2 * χ.order + 1) • Fm Q z := funext fun t => Fm_smul cs P t z
      rw [h5]
      have h6 := (hasDerivAt_pow (m / 2 * χ.order + 1) (1 : ℂ)).smul_const (Fm Q z)
      simpa [hN] using h6
    exact congrFun (h3.unique h4) i
  refine ⟨fun u => N⁻¹ * (c * d) * S u ^ m, fun u => ?_, ?_, fun u => ?_⟩
  · exact analyticAt_const.mul ((hS1 u).pow m)
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero hN0) (mul_ne_zero hc hd0)) (pow_ne_zero m hS2)
  · have h1 := hj (zu ω j k u)
    rw [det_two hjk hB, hS3] at h1
    have e1 := heul (zu ω j k u) j
    have e2 := heul (zu ω j k u) k
    have hz1 : zu ω j k u j = u * cv (ω j) j + cv (ω k) j := rfl
    have hz2 : zu ω j k u k = u * cv (ω j) k + cv (ω k) k := rfl
    rw [hder, hder, Fm_fd cs P hm, Fm_fd cs P hm, sum_two hjk hB, sum_two hjk hB]
    rw [Fm_fd cs P hm, sum_two hjk hB, hz1, hz2] at e1 e2
    set J := CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) (zu ω j k u) with hJ
    refine mul_left_cancel₀ hN0 ?_
    have h3 : N * (N⁻¹ * (c * d)) = c * d := by field_simp
    rw [show N * (u ^ m * (N⁻¹ * (c * d) * S u ^ m)) = d * (c * (u * S u) ^ m) by rw [mul_pow]; linear_combination (u ^ m * S u ^ m) * h3, ← h1, hd]
    linear_combination (-(cv (ω j) j * J j j + cv (ω j) k * J j k)) * e2 + (cv (ω j) j * J k j + cv (ω j) k * J k k) * e1

end

end Two

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open PP_onto PP_inj)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the strip `|Im ξ| < η` -/
def St (η : ℝ) : Set ℂ := {ξ | |ξ.im| < η}

theorem St_open (η : ℝ) : IsOpen (St η) := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem St_convex (η : ℝ) : Convex ℝ (St η) := by
  have : St η = Complex.imLm ⁻¹' (Set.Ioo (-η) η) := by ext ξ; simp [St, abs_lt]
  rw [this]; exact (convex_Ioo _ _).linear_preimage _

theorem root_one {T : Set ℂ} (hT : IsPreconnected T) {H : ℂ → ℂ} (hc : ContinuousOn H T) {n : ℕ} (hn : n ≠ 0) (h : ∀ ξ ∈ T, H ξ ^ n = 1) {s₀ : ℂ} (hs : s₀ ∈ T) {x : ℝ} (hx : 0 < x) (h0 : H s₀ = x) : ∀ ξ ∈ T, H ξ = 1 := by
  have hf : Set.Finite {w : ℂ | w ^ n = 1} := by
    refine Set.Finite.subset (Polynomial.nthRoots n (1 : ℂ)).toFinset.finite_toSet fun w hw => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)]; exact hw
  have hd : IsDiscrete {w : ℂ | w ^ n = 1} := by
    have := hf.to_subtype
    rw [isDiscrete_iff_discreteTopology]; infer_instance
  intro ξ hξ
  rw [hT.constant_of_mapsTo hd hc (fun ξ hξ => h ξ hξ) hξ hs, h0]
  have h1 := h s₀ hs
  rw [h0] at h1
  have h2 : x ^ n = 1 := by exact_mod_cast h1
  rw [(pow_eq_one_iff_of_nonneg hx.le hn).1 h2]; simp

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

/-- the curve `q_j = e^(-ξ)`, `q_k = e^ξ` -/
noncomputable def fe (j : B) (ξ : ℂ) : B → ℂ := fun i => if i = j then Complex.exp (-ξ) else Complex.exp ξ

theorem fe_cont (j : B) : Continuous (fe j) := continuous_pi fun i => by unfold fe; split_ifs <;> fun_prop

/-- a lift of the curve over the strip with values in the chamber at the real points -/
structure IsLift (cs : CoxeterSystem M W) (Q : B → MvPolynomial B ℂ) (j : B) (η : ℝ) (E : ℂ → B → ℂ) : Prop where
  sec : SecG cs Q (fe j) (St η) E
  ch : ∀ s : ℝ, ∃ x ∈ oCh M, E s = re2c x

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k)

include hjk hB in
theorem fe_neg (ξ : ℂ) : fe j (-ξ) = fe k ξ := by
  funext i
  rcases hB i with h | h
  · subst h; simp [fe, hjk]
  · subst h; simp [fe, hjk.symm]

include hjk hB in
theorem IsLift.swap {η : ℝ} {E : ℂ → B → ℂ} (h : IsLift cs Q j η E) : IsLift cs Q k η fun ξ => E (-ξ) where
  sec v hv := by
    have hv' : -v ∈ St η := by show |(-v).im| < η; rw [Complex.neg_im, abs_neg]; exact hv
    obtain ⟨h1, h2, h3⟩ := h.sec _ hv'
    exact ⟨ContinuousAt.comp (g := E) h1 continuous_neg.continuousAt, h2, by rw [h3, fe_neg hjk hB]⟩
  ch s := by
    obtain ⟨x, hx, h1⟩ := h.ch (-s)
    exact ⟨x, hx, by rw [← h1]; push_cast; rfl⟩

variable {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

include hω hjk hB

theorem zu_real {u : ℝ} (hu : 0 < u) : ∃ x ∈ oCh M, zu ω j k u = re2c x := by
  have hx : zu ω j k u = re2c fun i => u * ω j i + ω k i := by
    funext i; simp [zu, re2c, cv]
  refine ⟨_, fun i => ?_, hx⟩
  have h := OBEDGE.pr_re2c (M := M) (simpleRoot i) fun i => u * ω j i + ω k i
  rw [← hx] at h
  rcases hB i with hi | hi
  · rw [hi, (al_zu hjk hω _).1] at h
    rw [hi]
    have h2 : u = prR M (simpleRoot j) fun i => u * ω j i + ω k i := by exact_mod_cast h
    rw [← h2]; exact hu
  · rw [hi, (al_zu hjk hω _).2] at h
    rw [hi]
    have h2 : (1 : ℝ) = prR M (simpleRoot k) fun i => u * ω j i + ω k i := by exact_mod_cast h
    rw [← h2]; exact one_pos

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hp : IsEdgeBasism cs χ m ω p)

include P hm hM hp

omit hjk hB hm in
theorem Fm_om (l i : B) : Fm Q (cv (ω l)) i = if l = i then 1 else 0 := by
  rw [← hp.2 l i]; exact P.cl i _ (re2c_cl cs χ hM (CLHREAL.om_cCh hω l))

theorem Fm_zu_pos {u : ℝ} (hu : 0 < u) (i : B) : ∃ y : ℝ, 0 < y ∧ Fm Q (zu ω j k u) i = y := by
  obtain ⟨x, hx, h⟩ := zu_real hjk hB hω hu
  have hx' : x ∈ cCh M := fun i => (hx i).le
  exact ⟨PP p x i, (PP_open cs hm hM hω hp hx').1 hx i, by rw [h, Fm_re cs P hm hM hω hp hx']⟩

/-- **the local form at the wall `α_j = 0`**: `Q_j/Q_k = u^n G(u)` with `n ≥ m + 1` and `G(0) > 0` -/
theorem loc : ∃ (n : ℕ) (G : ℂ → ℂ) (g₀ : ℝ), m + 1 ≤ n ∧ 0 < g₀ ∧ AnalyticAt ℂ G 0 ∧ G 0 = g₀ ∧ ∀ᶠ u in 𝓝 0, Fm Q (zu ω j k u) j = u ^ n * G u * Fm Q (zu ω j k u) k := by
  have hzan : ∀ u, AnalyticAt ℂ (zu ω j k) u := fun u => by unfold zu; fun_prop
  have hFa : ∀ i u, AnalyticAt ℂ (fun u => Fm Q (zu ω j k u) i) u := fun i u => AnalyticAt.comp (g := fun z => Fm Q z i) (eval_an (Q i) _) (hzan u)
  have z0 : zu ω j k 0 = cv (ω k) := by rw [zu, zero_smul, zero_add]
  have hj0 : Fm Q (zu ω j k 0) j = 0 := by rw [z0, Fm_om cs hω P hM hp, if_neg hjk.symm]
  have hk0 : Fm Q (zu ω j k 0) k = 1 := by rw [z0, Fm_om cs hω P hM hp, if_pos rfl]
  set F : ℂ → ℂ := fun u => Fm Q (zu ω j k u) j / Fm Q (zu ω j k u) k with hF
  have hFan : AnalyticAt ℂ F 0 := (hFa j 0).div (hFa k 0) (by show Fm Q (zu ω j k 0) k ≠ 0; rw [hk0]; exact one_ne_zero)
  have hF0 : F 0 = 0 := by show Fm Q (zu ω j k 0) j / _ = 0; rw [hj0, zero_div]
  have hne : ∀ᶠ u in 𝓝 0, Fm Q (zu ω j k u) k ≠ 0 := (hFa k 0).continuousAt.eventually_ne (by show Fm Q (zu ω j k 0) k ≠ 0; rw [hk0]; exact one_ne_zero)
  obtain ⟨S, hS1, hS2, hS3⟩ := wron_ev cs hjk hB hω P hm
  have hd : (m : ℕ∞) ≤ analyticOrderAt (deriv F) 0 := by
    rw [natCast_le_analyticOrderAt hFan.deriv]
    refine ⟨fun u => S u / Fm Q (zu ω j k u) k ^ 2, (hS1 0).div ((hFa k 0).pow 2) (by show Fm Q (zu ω j k 0) k ^ 2 ≠ 0; rw [hk0]; norm_num), ?_⟩
    filter_upwards [hne] with u hu
    have h1 : HasDerivAt F ((deriv (fun u => Fm Q (zu ω j k u) j) u * Fm Q (zu ω j k u) k - Fm Q (zu ω j k u) j * deriv (fun u => Fm Q (zu ω j k u) k) u) / Fm Q (zu ω j k u) k ^ 2) u :=
      (hFa j u).differentiableAt.hasDerivAt.div (hFa k u).differentiableAt.hasDerivAt hu
    rw [h1.deriv, hS3, sub_zero, smul_eq_mul, mul_div_assoc]
  have hd2 : ((m : ℕ∞) + 1) ≤ analyticOrderAt F 0 := (analyticOrderAt_deriv_ge_iff hFan hF0).1 hd
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  have hto : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have hFr : ∀ u : ℝ, 0 < u → ∃ y : ℝ, 0 < y ∧ F u = y := fun u hu => by
    obtain ⟨y1, h1, h2⟩ := Fm_zu_pos cs hjk hB hω P hm hM hp hu j
    obtain ⟨y2, h3, h4⟩ := Fm_zu_pos cs hjk hB hω P hm hM hp hu k
    exact ⟨y1 / y2, div_pos h1 h3, by show Fm Q _ j / Fm Q _ k = _; rw [h2, h4]; push_cast; rfl⟩
  have htop : analyticOrderAt F 0 ≠ ⊤ := fun h => by
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨u, h1, h2⟩ := (hpos.and (hto.eventually h)).exists
    obtain ⟨y, h3, h4⟩ := hFr u h1
    rw [h4] at h2
    exact h3.ne' (by exact_mod_cast h2)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  obtain ⟨G, hG1, hG2, hG3⟩ := hFan.analyticOrderAt_eq_natCast.1 hn.symm
  have hG4 : ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ y : ℝ, 0 < y ∧ G u = y := by
    filter_upwards [hpos, hto.eventually hG3] with u h1 h2
    obtain ⟨y, h3, h4⟩ := hFr u h1
    have h5 : (u : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    refine ⟨y / u ^ n, by positivity, ?_⟩
    rw [h4, sub_zero, smul_eq_mul] at h2
    push_cast
    rw [h2]; field_simp
  have hG5 : Tendsto (fun u : ℝ => G u) (𝓝[>] 0) (𝓝 (G 0)) := hG1.continuousAt.tendsto.comp hto
  have him : (G 0).im = 0 := by
    have h1 := (Complex.continuous_im.tendsto (G 0)).comp hG5
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hG4] with u ⟨y, _, h⟩
    show 0 = (G u).im
    rw [h, Complex.ofReal_im]
  have hre : 0 ≤ (G 0).re := by
    have h1 := (Complex.continuous_re.tendsto (G 0)).comp hG5
    refine ge_of_tendsto h1 ?_
    filter_upwards [hG4] with u ⟨y, h0, h⟩
    show 0 ≤ (G u).re
    rw [h, Complex.ofReal_re]; exact h0.le
  have hG0 : G 0 = ((G 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨n, G, (G 0).re, ?_, lt_of_le_of_ne hre fun h => hG2 (by rw [hG0, ← h]; simp), hG1, hG0, ?_⟩
  · rw [← hn] at hd2; exact_mod_cast hd2
  · filter_upwards [hG3, hne] with u h1 h2
    rw [sub_zero, smul_eq_mul] at h1
    rw [← h1]; show _ = Fm Q _ j / Fm Q _ k * _
    field_simp

end

end Two

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open PP_onto PP_inj)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

/-- `α_j(z)/α_k(z)` -/
noncomputable def rr (M : CoxeterMatrix B) (j k : B) (z : B → ℂ) : ℂ := pr M (simpleRoot j) z / pr M (simpleRoot k) z

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hp : IsEdgeBasism cs χ m ω p)

local notation "NN" => (m / 2 * χ.order + 1)

include cs in
theorem al_real (i : B) {x : B → ℝ} (hx : x ∈ oCh M) : ∃ y : ℝ, 0 < y ∧ al[i] (re2c x) = y := ⟨prR M (simpleRoot i) x, hx i, OBEDGE.pr_re2c (M := M) (simpleRoot i) x⟩

theorem rr_real {η : ℝ} {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) (s : ℝ) : ∃ y : ℝ, 0 < y ∧ rr M j k (E s) = y := by
  obtain ⟨x, hx, h⟩ := hE.ch s
  obtain ⟨y1, h1, h2⟩ := al_real cs j hx
  obtain ⟨y2, h3, h4⟩ := al_real cs k hx
  exact ⟨y1 / y2, div_pos h1 h3, by rw [rr, h, h2, h4]; push_cast; rfl⟩

theorem rr_cont {η : ℝ} {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) {ξ : ℂ} (hξ : ξ ∈ St η) : ContinuousAt (fun ξ => rr M j k (E ξ)) ξ := by
  obtain ⟨h1, h2, h3⟩ := hE.sec ξ hξ
  exact ((pr M (simpleRoot j)).continuous.continuousAt.comp h1).div ((pr M (simpleRoot k)).continuous.continuousAt.comp h1) (al_ne cs h2 k)

include hω hjk hB P

theorem lift_eq {η : ℝ} {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) {ξ : ℂ} (hξ : ξ ∈ St η) :
    E ξ = al[k] (E ξ) • zu ω j k (rr M j k (E ξ)) ∧ Complex.exp (-ξ) = al[k] (E ξ) ^ NN * Fm Q (zu ω j k (rr M j k (E ξ))) j ∧
      Complex.exp ξ = al[k] (E ξ) ^ NN * Fm Q (zu ω j k (rr M j k (E ξ))) k ∧ Fm Q (zu ω j k (rr M j k (E ξ))) j = Complex.exp (-(2 * ξ)) * Fm Q (zu ω j k (rr M j k (E ξ))) k := by
  obtain ⟨h1, h2, h3⟩ := hE.sec ξ hξ
  have hk := al_ne cs h2 k
  have e1 : E ξ = al[k] (E ξ) • zu ω j k (rr M j k (E ξ)) := z_zu cs hjk hB hω (E ξ) hk
  have h4 : ∀ i, fe j ξ i = al[k] (E ξ) ^ NN * Fm Q (zu ω j k (rr M j k (E ξ))) i := fun i => by
    rw [← h3]
    conv_lhs => rw [e1, Fm_smul cs P]
    rfl
  have e2 : Complex.exp (-ξ) = al[k] (E ξ) ^ NN * Fm Q (zu ω j k (rr M j k (E ξ))) j := by rw [← h4]; simp [fe]
  have e3 : Complex.exp ξ = al[k] (E ξ) ^ NN * Fm Q (zu ω j k (rr M j k (E ξ))) k := by rw [← h4]; simp [fe, hjk.symm]
  refine ⟨e1, e2, e3, mul_left_cancel₀ (pow_ne_zero NN hk) ?_⟩
  rw [← e2, mul_left_comm, ← e3, ← Complex.exp_add]
  congr 1; ring

include hm hM hp

/-- at a real point far to the right the quotient is as small as we want -/
theorem real_small {η : ℝ} (hη : 0 < η) {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ s : ℝ, R < s ∧ ∃ u : ℝ, 0 < u ∧ u < ρ ∧ rr M j k (E s) = u := by
  have hj0 : Fm Q (zu ω j k 0) j = 0 := by rw [zu, zero_smul, zero_add, Fm_om cs hω P hM hp, if_neg hjk.symm]
  have hk0 : Fm Q (zu ω j k 0) k = 1 := by rw [zu, zero_smul, zero_add, Fm_om cs hω P hM hp, if_pos rfl]
  have hc : ∀ i, Continuous fun u : ℂ => Fm Q (zu ω j k u) i := fun i => (continuous_apply i).comp ((Fm_cont Q).comp zu_cont)
  have h1 : Tendsto (fun u : ℝ => Fm Q (zu ω j k (u : ℂ)) j / Fm Q (zu ω j k (u : ℂ)) k) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun u : ℂ => Fm Q (zu ω j k u) j / Fm Q (zu ω j k u) k) 0 := (hc j).continuousAt.div (hc k).continuousAt (by rw [hk0]; exact one_ne_zero)
    have h3 := h2.tendsto
    simp only [hj0, zero_div] at h3
    refine h3.comp ?_
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h4 : ∀ᶠ u : ℝ in 𝓝[>] 0, u < ρ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ)
  have h5 : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, h6, h7, h8⟩ := ((h1.eventually (Metric.ball_mem_nhds 0 (Real.exp_pos (-(2 * R))))).and (h4.and h5)).exists
  obtain ⟨A, hA, hA'⟩ := Fm_zu_pos cs hjk hB hω P hm hM hp h8 j
  obtain ⟨C, hC, hC'⟩ := Fm_zu_pos cs hjk hB hω P hm hM hp h8 k
  have h9 : A / C < Real.exp (-(2 * R)) := by
    have h10 : ‖Fm Q (zu ω j k (u : ℂ)) j / Fm Q (zu ω j k (u : ℂ)) k‖ < Real.exp (-(2 * R)) := by simpa using h6
    rw [hA', hC', ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (div_pos hA hC).le] at h10
    exact h10
  set s : ℝ := -(1 / 2) * Real.log (A / C) with hs
  have hs1 : Real.exp (-(2 * s)) = A / C := by rw [hs, show -(2 * (-(1 / 2) * Real.log (A / C))) = Real.log (A / C) by ring, Real.exp_log (div_pos hA hC)]
  have hsR : R < s := by
    rw [← hs1] at h9
    have := Real.exp_lt_exp.1 h9
    linarith
  refine ⟨s, hsR, u, h8, h7, ?_⟩
  obtain ⟨x, hx, hxu⟩ := zu_real hjk hB hω h8
  obtain ⟨x', hx', hxE⟩ := hE.ch s
  set t : ℝ := (Real.exp s / C) ^ (((NN : ℕ) : ℝ)⁻¹) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos (div_pos (Real.exp_pos s) hC) _
  have ht1 : t ^ NN = Real.exp s / C := Real.rpow_inv_natCast_pow (div_pos (Real.exp_pos s) hC).le (Nat.succ_ne_zero _)
  have hxt : t • x ∈ oCh M := fun i => by rw [map_smul, smul_eq_mul]; exact mul_pos ht0 (hx i)
  have hre : re2c (t • x) = (t : ℂ) • re2c x := funext fun i => by simp [re2c]
  have hFt : ∀ i, Fm Q (re2c (t • x)) i = fe j (s : ℂ) i := fun i => by
    rw [hre, Fm_smul cs P, ← hxu]
    show (t : ℂ) ^ NN * Fm Q (zu ω j k u) i = _
    rcases hB i with hi | hi
    · subst hi
      rw [hA']
      have h11 : t ^ NN * A = Real.exp (-s) := by
        rw [ht1, div_mul_eq_mul_div, mul_div_assoc, ← hs1, ← Real.exp_add]; congr 1; ring
      simp only [fe, if_true]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← h11]; push_cast; rfl
    · subst hi
      rw [hC']
      have h11 : t ^ NN * C = Real.exp s := by rw [ht1]; field_simp
      simp only [fe, if_neg hjk.symm]
      rw [← Complex.ofReal_exp, ← h11]; push_cast; rfl
  have h12 : x' = t • x := by
    refine PP_inj cs hm hM hω hp (fun i => (hx' i).le) (fun i => (hxt i).le) (funext fun i => ?_)
    have h13 := (hE.sec s (by show |((s : ℝ) : ℂ).im| < η; simpa using hη)).2.2
    have h14 := congrFun h13 i
    rw [hxE, ← hFt, Fm_re cs P hm hM hω hp (fun i => (hx' i).le), Fm_re cs P hm hM hω hp (fun i => (hxt i).le)] at h14
    exact_mod_cast h14
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  rw [hxE, h12, hre, ← hxu, rr, map_smul, map_smul, (al_zu hjk hω _).1, (al_zu hjk hω _).2, smul_eq_mul, smul_eq_mul, mul_one]
  field_simp

/-- **the lift stays near the ray of `ω_k`** far to the right -/
theorem core {η : ℝ} (hη : 0 < η) {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) {n : ℕ} {G : ℂ → ℂ} {g₀ ρ : ℝ} (hg : 0 < g₀) (hρ : 0 < ρ)
    (h : ∀ u, ‖u‖ ≤ ρ → Fm Q (zu ω j k u) k ≠ 0 ∧ Fm Q (zu ω j k u) j = u ^ n * G u * Fm Q (zu ω j k u) k ∧ g₀ / 2 ≤ ‖G u‖) : ∃ R : ℝ, ∀ ξ ∈ St η, R < ξ.re → ‖rr M j k (E ξ)‖ < ρ := by
  have hq : 0 < ρ ^ n * (g₀ / 2) := by positivity
  set R : ℝ := -(1 / 2) * Real.log (ρ ^ n * (g₀ / 2)) with hR
  have hR1 : Real.exp (-(2 * R)) = ρ ^ n * (g₀ / 2) := by rw [hR, show -(2 * (-(1 / 2) * Real.log (ρ ^ n * (g₀ / 2)))) = Real.log (ρ ^ n * (g₀ / 2)) by ring, Real.exp_log hq]
  refine ⟨R, fun ξ hξ hRξ => ?_⟩
  by_contra hge
  rw [not_lt] at hge
  obtain ⟨s, hs, u, hu0, hu1, hu2⟩ := real_small cs hjk hB hω P hm hM hp hη hE R hρ
  set T : Set ℂ := St η ∩ {ξ | R < ξ.re} with hT
  have hTc : Convex ℝ T := (St_convex η).inter (convex_halfSpace_gt Complex.reLm.isLinear R)
  have hsT : (s : ℂ) ∈ T := ⟨by show |((s : ℝ) : ℂ).im| < η; simpa using hη, by show R < ((s : ℝ) : ℂ).re; simpa using hs⟩
  have hcont : ContinuousOn (fun ξ => ‖rr M j k (E ξ)‖) T := fun ξ hξ => (rr_cont cs hE hξ.1).norm.continuousWithinAt
  obtain ⟨ζ, hζ, h1⟩ := hTc.isPreconnected.intermediate_value hsT ⟨hξ, hRξ⟩ hcont ⟨by
    show ‖rr M j k (E s)‖ ≤ ρ
    rw [hu2, Complex.norm_real, Real.norm_of_nonneg hu0.le]; exact hu1.le, hge⟩
  have h1' : ‖rr M j k (E ζ)‖ = ρ := h1
  obtain ⟨k1, k2, k3⟩ := h _ h1'.le
  have h2 := (lift_eq cs hjk hB hω P hE hζ.1).2.2.2
  rw [k2] at h2
  have h3 := mul_right_cancel₀ k1 h2
  have h4 := congrArg norm h3
  rw [norm_mul, norm_pow, h1', Complex.norm_exp] at h4
  have h5 : (-(2 * ζ)).re = -(2 * ζ.re) := by simp
  rw [h5] at h4
  have h6 : Real.exp (-(2 * ζ.re)) < Real.exp (-(2 * R)) := Real.exp_lt_exp.2 (by have : R < ζ.re := hζ.2; linarith)
  rw [hR1, ← h4] at h6
  exact absurd h6 (not_lt.2 (mul_le_mul_of_nonneg_left k3 (by positivity)))

end

end Two

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open PP_onto PP_inj)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

theorem T_convex (η R : ℝ) : Convex ℝ (St η ∩ {ξ : ℂ | R < ξ.re}) := (St_convex η).inter (convex_halfSpace_gt Complex.reLm.isLinear R)

/-- `cc` in terms of the quotient -/
theorem cc_rr {j k : B} {z : B → ℂ} (h : al[k] z ≠ 0) : cc M j k z = Complex.normSq (al[k] z) * (rr M j k z).re := by
  have h1 : al[j] z = rr M j k z * al[k] z := by rw [rr]; field_simp
  rw [cc, h1, map_mul, show al[k] z * ((starRingEnd ℂ) (rr M j k z) * (starRingEnd ℂ) (al[k] z)) = (Complex.normSq (al[k] z) : ℂ) * (starRingEnd ℂ) (rr M j k z) by rw [← Complex.mul_conj]; ring]
  rw [Complex.re_ofReal_mul, Complex.conj_re]

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hp : IsEdgeBasism cs χ m ω p)

local notation "NN" => (m / 2 * χ.order + 1)

include hω hjk hB P hm hM hp

/-- **the real part of `α_k conj α_j` is positive far to the right**, on the strip `|Im ξ| ≤ η'` with `2 η' < (m+1) π/2` -/
theorem asym_cc {η : ℝ} (hη : 0 < η) {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) {η' : ℝ} (hη' : 2 * η' < ((m : ℝ) + 1) * (Real.pi / 2)) : ∃ R : ℝ, ∀ ξ ∈ St η, |ξ.im| ≤ η' → R < ξ.re → 0 < cc M j k (E ξ) := by
  obtain ⟨n, G, g₀, hn, hg, hG1, hG0, hG3⟩ := loc cs hjk hB hω P hm hM hp
  have hg' : (g₀ : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hn0 : n ≠ 0 := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  have hj0 : Fm Q (zu ω j k 0) j = 0 := by rw [zu, zero_smul, zero_add, Fm_om cs hω P hM hp, if_neg hjk.symm]
  have hk0 : Fm Q (zu ω j k 0) k = 1 := by rw [zu, zero_smul, zero_add, Fm_om cs hω P hM hp, if_pos rfl]
  have hc : ∀ i, Continuous fun u : ℂ => Fm Q (zu ω j k u) i := fun i => (continuous_apply i).comp ((Fm_cont Q).comp zu_cont)
  set ε : ℝ := ((m : ℝ) + 1) * (Real.pi / 2) - 2 * η' with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have q1 : ∀ᶠ u in 𝓝 (0 : ℂ), Fm Q (zu ω j k u) k ≠ 0 := (hc k).continuousAt.eventually_ne (by rw [hk0]; exact one_ne_zero)
  have hGg : ContinuousAt (fun u => G u / g₀) 0 := hG1.continuousAt.div_const _
  have hGg0 : G 0 / g₀ = 1 := by rw [hG0]; field_simp
  have q2 : ∀ᶠ u in 𝓝 (0 : ℂ), G u / g₀ ∈ Complex.slitPlane := hGg.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by rw [hGg0]; exact Complex.one_mem_slitPlane))
  have q3 : ∀ᶠ u in 𝓝 (0 : ℂ), |Complex.arg (G u / g₀)| < ε := by
    have h1 : ContinuousAt (fun u => |Complex.arg (G u / g₀)|) 0 := by
      refine continuous_abs.continuousAt.comp ?_
      exact ContinuousAt.comp (g := Complex.arg) (by rw [hGg0]; exact Complex.continuousAt_arg Complex.one_mem_slitPlane) hGg
    have h2 := h1.tendsto
    rw [hGg0, Complex.arg_one, abs_zero] at h2
    exact h2.eventually (Iio_mem_nhds hε0)
  have q4 : ∀ᶠ u in 𝓝 (0 : ℂ), g₀ / 2 ≤ ‖G u‖ := by
    have h1 := hG1.continuousAt.norm.tendsto
    rw [hG0, Complex.norm_real, Real.norm_of_nonneg hg.le] at h1
    exact (h1.eventually (Ioi_mem_nhds (by linarith : g₀ / 2 < g₀))).mono fun u hu => le_of_lt hu
  have q5 : ∀ᶠ u in 𝓝 (0 : ℂ), ContinuousAt G u := hG1.eventually_analyticAt.mono fun u hu => hu.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (q1.and (q2.and (q3.and (q4.and (q5.and hG3)))))
  have hb : ∀ u : ℂ, ‖u‖ ≤ δ / 2 → _ := fun u hu => hball (y := u) (by rw [dist_zero_right]; linarith)
  obtain ⟨R, hR⟩ := core cs hjk hB hω P hm hM hp hη hE (n := n) (G := G) hg (half_pos hδ) fun u hu => ⟨(hb u hu).1, (hb u hu).2.2.2.2.2, (hb u hu).2.2.2.1⟩
  refine ⟨R, ?_⟩
  set T : Set ℂ := St η ∩ {ξ | R < ξ.re} with hT
  have hgood : ∀ ξ ∈ T, _ := fun ξ hξ => hb (rr M j k (E ξ)) (hR ξ hξ.1 hξ.2).le
  have hpow : ∀ ξ ∈ T, rr M j k (E ξ) ^ n * G (rr M j k (E ξ)) = Complex.exp (-(2 * ξ)) := fun ξ hξ => by
    have h2 := (lift_eq cs hjk hB hω P hE hξ.1).2.2.2
    rw [(hgood ξ hξ).2.2.2.2.2] at h2
    exact mul_right_cancel₀ (hgood ξ hξ).1 h2
  set c₀ : ℝ := g₀ ^ ((n : ℝ)⁻¹) with hc₀
  have hc0 : 0 < c₀ := Real.rpow_pos_of_pos hg _
  have hc1 : c₀ ^ n = g₀ := Real.rpow_inv_natCast_pow hg.le hn0
  have hc0' : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  set H : ℂ → ℂ := fun ξ => rr M j k (E ξ) * c₀ * Complex.exp (Complex.log (G (rr M j k (E ξ)) / g₀) / n) * Complex.exp (2 * ξ / n) with hH
  have hgne : ∀ ξ ∈ T, G (rr M j k (E ξ)) / g₀ ≠ 0 := fun ξ hξ => Complex.slitPlane_ne_zero (hgood ξ hξ).2.1
  have hexpn : ∀ x : ℂ, Complex.exp (x / n) ^ n = Complex.exp x := fun x => by rw [← Complex.exp_nat_mul]; congr 1; field_simp
  have hHn : ∀ ξ ∈ T, H ξ ^ n = 1 := fun ξ hξ => by
    have h1 : (c₀ : ℂ) ^ n = g₀ := by rw [← hc1]; push_cast; rfl
    rw [hH]
    simp only [mul_pow]
    rw [hexpn, hexpn, Complex.exp_log (hgne ξ hξ), h1, show rr M j k (E ξ) ^ n * (g₀ : ℂ) * (G (rr M j k (E ξ)) / g₀) = rr M j k (E ξ) ^ n * G (rr M j k (E ξ)) by field_simp, hpow ξ hξ, ← Complex.exp_add]
    simp
  have hHc : ContinuousOn H T := fun ξ hξ => by
    have h1 := rr_cont (k := k) cs hE hξ.1
    have h2 : ContinuousAt (fun ξ => G (rr M j k (E ξ)) / g₀) ξ := (ContinuousAt.comp (g := G) (f := fun ξ => rr M j k (E ξ)) (hgood ξ hξ).2.2.2.2.1 h1).div_const _
    have h3 : ContinuousAt (fun ξ => Complex.exp (Complex.log (G (rr M j k (E ξ)) / g₀) / n)) ξ := Complex.continuous_exp.continuousAt.comp ((h2.clog (hgood ξ hξ).2.1).div_const _)
    have h4 : ContinuousAt (fun ξ : ℂ => Complex.exp (2 * ξ / n)) ξ := by fun_prop
    exact (((h1.mul continuousAt_const).mul h3).mul h4).continuousWithinAt
  have hsT : (((R + 1 : ℝ)) : ℂ) ∈ T := ⟨by show |((R + 1 : ℝ) : ℂ).im| < η; simpa using hη, by show R < ((R + 1 : ℝ) : ℂ).re; simp⟩
  obtain ⟨y, hy0, hy⟩ := rr_real (k := k) cs hE (R + 1)
  have hGy : G (rr M j k (E ((R + 1 : ℝ) : ℂ))) / g₀ = ((Real.exp (-(2 * (R + 1))) / y ^ n / g₀ : ℝ) : ℂ) := by
    have h1 := hpow _ hsT
    rw [hy] at h1 ⊢
    have h2 : (y : ℂ) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hy0.ne')
    have h3 : G (y : ℂ) = Complex.exp (-(2 * ((R + 1 : ℝ) : ℂ))) / (y : ℂ) ^ n := by rw [← h1]; field_simp
    rw [h3]; push_cast; ring
  have hγ : 0 < Real.exp (-(2 * (R + 1))) / y ^ n / g₀ := by positivity
  have hone := root_one (T_convex η R).isPreconnected hHc hn0 hHn hsT
    (x := y * c₀ * Real.exp (Real.log (Real.exp (-(2 * (R + 1))) / y ^ n / g₀) / n) * Real.exp (2 * (R + 1) / n)) (by positivity) (by
      rw [hH]
      simp only []
      rw [hGy, hy, ← Complex.ofReal_log hγ.le]; push_cast; ring)
  intro ξ hξ hξη hξR
  have hξT : ξ ∈ T := ⟨hξ, hξR⟩
  have h1 := hone ξ hξT
  rw [cc_rr (al_ne cs (hE.sec ξ hξ).2.1 k)]
  refine mul_pos (Complex.normSq_pos.2 (al_ne cs (hE.sec ξ hξ).2.1 k)) ?_
  have h2 : rr M j k (E ξ) = ((c₀⁻¹ : ℝ) : ℂ) * Complex.exp (-((Complex.log (G (rr M j k (E ξ)) / g₀) + 2 * ξ) / n)) := by
    have h3 : rr M j k (E ξ) * c₀ * Complex.exp ((Complex.log (G (rr M j k (E ξ)) / g₀) + 2 * ξ) / n) = 1 := by
      rw [add_div, Complex.exp_add, ← mul_assoc]; exact h1
    rw [Complex.exp_neg]
    push_cast
    rw [eq_comm, ← mul_inv]
    exact inv_eq_of_mul_eq_one_left (by linear_combination h3)
  rw [h2, Complex.re_ofReal_mul, Complex.exp_re]
  refine mul_pos (inv_pos.2 hc0) (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_))
  have h4 : (-((Complex.log (G (rr M j k (E ξ)) / g₀) + 2 * ξ) / n)).im = -((Complex.arg (G (rr M j k (E ξ)) / g₀) + 2 * ξ.im) / n) := by
    rw [Complex.neg_im, Complex.div_natCast_im, Complex.add_im, Complex.log_im]; simp
  rw [h4]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
  have h5 : |Complex.arg (G (rr M j k (E ξ)) / g₀) + 2 * ξ.im| < n * (Real.pi / 2) := by
    have h6 := (hgood ξ hξT).2.2.1
    have h7 : |2 * ξ.im| ≤ 2 * η' := by rw [abs_mul, abs_two]; linarith
    have h8 : ((m : ℝ) + 1) * (Real.pi / 2) ≤ n * (Real.pi / 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hn
    calc _ ≤ _ := abs_add_le _ _
      _ < ε + 2 * η' := by linarith
      _ = ((m : ℝ) + 1) * (Real.pi / 2) := by rw [hε]; ring
      _ ≤ _ := h8
  rw [abs_lt] at h5
  constructor
  · rw [neg_lt_neg_iff, div_lt_iff₀ hnr]; linarith [h5.2]
  · rw [neg_lt, lt_div_iff₀ hnr]; linarith [h5.1]

/-- **the limit far to the right**: `e^(-ξ/N) E(ξ)` tends to `ω_k`, uniformly on the strip -/
theorem asym_lim {η : ℝ} (hη : 0 < η) {E : ℂ → B → ℂ} (hE : IsLift cs Q j η E) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 (cv (ω k))) : ∃ R : ℝ, ∀ ξ ∈ St η, R < ξ.re → Complex.exp (-(ξ / ((NN : ℕ) : ℂ))) • E ξ ∈ U := by
  obtain ⟨n, G, g₀, hn, hg, hG1, hG0, hG3⟩ := loc cs hjk hB hω P hm hM hp
  have hk0 : Fm Q (zu ω j k 0) k = 1 := by rw [zu, zero_smul, zero_add, Fm_om cs hω P hM hp, if_pos rfl]
  have hc : ∀ i, Continuous fun u : ℂ => Fm Q (zu ω j k u) i := fun i => (continuous_apply i).comp ((Fm_cont Q).comp zu_cont)
  have hN0 : (NN : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have hnc : ((NN : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  set La : ℂ → B → ℂ := fun u => Complex.exp (-(Complex.log (Fm Q (zu ω j k u) k) / ((NN : ℕ) : ℂ))) • zu ω j k u with hLa
  have hLa0 : La 0 = cv (ω k) := by rw [hLa]; simp only []; rw [hk0, Complex.log_one, zero_div, neg_zero, Complex.exp_zero, one_smul, zu, zero_smul, zero_add]
  have hs0 : Fm Q (zu ω j k 0) k ∈ Complex.slitPlane := by rw [hk0]; exact Complex.one_mem_slitPlane
  have hLc : ContinuousAt La 0 := by
    have h1 : ContinuousAt (fun u => Complex.log (Fm Q (zu ω j k u) k)) 0 := (hc k).continuousAt.clog hs0
    exact (Complex.continuous_exp.continuousAt.comp (h1.div_const _).neg).smul zu_cont.continuousAt
  have q1 : ∀ᶠ u in 𝓝 (0 : ℂ), La u ∈ U := hLc.eventually_mem (by rw [hLa0]; exact hU)
  have q2 : ∀ᶠ u in 𝓝 (0 : ℂ), Fm Q (zu ω j k u) k ∈ Complex.slitPlane := (hc k).continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hs0)
  have q4 : ∀ᶠ u in 𝓝 (0 : ℂ), g₀ / 2 ≤ ‖G u‖ := by
    have h1 := hG1.continuousAt.norm.tendsto
    rw [hG0, Complex.norm_real, Real.norm_of_nonneg hg.le] at h1
    exact (h1.eventually (Ioi_mem_nhds (by linarith : g₀ / 2 < g₀))).mono fun u hu => le_of_lt hu
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (q1.and (q2.and (q4.and hG3)))
  have hb : ∀ u : ℂ, ‖u‖ ≤ δ / 2 → _ := fun u hu => hball (y := u) (by rw [dist_zero_right]; linarith)
  obtain ⟨R, hR⟩ := core cs hjk hB hω P hm hM hp hη hE (n := n) (G := G) hg (half_pos hδ) fun u hu => ⟨Complex.slitPlane_ne_zero (hb u hu).2.1, (hb u hu).2.2.2, (hb u hu).2.2.1⟩
  refine ⟨R, ?_⟩
  set T : Set ℂ := St η ∩ {ξ | R < ξ.re} with hT
  have hgood : ∀ ξ ∈ T, _ := fun ξ hξ => hb (rr M j k (E ξ)) (hR ξ hξ.1 hξ.2).le
  set H : ℂ → ℂ := fun ξ => al[k] (E ξ) * Complex.exp (Complex.log (Fm Q (zu ω j k (rr M j k (E ξ))) k) / ((NN : ℕ) : ℂ)) * Complex.exp (-ξ / ((NN : ℕ) : ℂ)) with hH
  have hexpn : ∀ x : ℂ, Complex.exp (x / ((NN : ℕ) : ℂ)) ^ (NN : ℕ) = Complex.exp x := fun x => by rw [← Complex.exp_nat_mul]; congr 1; field_simp
  have hHn : ∀ ξ ∈ T, H ξ ^ (NN : ℕ) = 1 := fun ξ hξ => by
    rw [hH]
    simp only [mul_pow]
    rw [hexpn, hexpn, Complex.exp_log (Complex.slitPlane_ne_zero (hgood ξ hξ).2.1), ← (lift_eq cs hjk hB hω P hE hξ.1).2.2.1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hHc : ContinuousOn H T := fun ξ hξ => by
    have h1 := rr_cont (k := k) cs hE hξ.1
    have h0 : ContinuousAt (fun ξ => al[k] (E ξ)) ξ := (pr M (simpleRoot k)).continuous.continuousAt.comp (hE.sec ξ hξ.1).1
    have h2 : ContinuousAt (fun ξ => Fm Q (zu ω j k (rr M j k (E ξ))) k) ξ := ContinuousAt.comp (g := fun u => Fm Q (zu ω j k u) k) (hc k).continuousAt h1
    have h3 : ContinuousAt (fun ξ => Complex.exp (Complex.log (Fm Q (zu ω j k (rr M j k (E ξ))) k) / ((NN : ℕ) : ℂ))) ξ := Complex.continuous_exp.continuousAt.comp ((h2.clog (hgood ξ hξ).2.1).div_const _)
    have h4 : ContinuousAt (fun ξ : ℂ => Complex.exp (-ξ / ((NN : ℕ) : ℂ))) ξ := by fun_prop
    exact ((h0.mul h3).mul h4).continuousWithinAt
  have hsT : (((R + 1 : ℝ)) : ℂ) ∈ T := ⟨by show |((R + 1 : ℝ) : ℂ).im| < η; simpa using hη, by show R < ((R + 1 : ℝ) : ℂ).re; simp⟩
  obtain ⟨x, hx, hxE⟩ := hE.ch (R + 1)
  obtain ⟨y, hy0, hy⟩ := al_real cs k hx
  rw [← hxE] at hy
  have hFy : Fm Q (zu ω j k (rr M j k (E ((R + 1 : ℝ) : ℂ)))) k = ((Real.exp (R + 1) / y ^ (NN : ℕ) : ℝ) : ℂ) := by
    have h1 := (lift_eq cs hjk hB hω P hE hsT.1).2.2.1
    rw [hy] at h1
    have h2 : (y : ℂ) ^ (NN : ℕ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hy0.ne')
    have h3 : Fm Q (zu ω j k (rr M j k (E ((R + 1 : ℝ) : ℂ)))) k = Complex.exp ((R + 1 : ℝ) : ℂ) / (y : ℂ) ^ (NN : ℕ) := by rw [h1]; field_simp
    rw [h3]; push_cast; rfl
  have hγ : 0 < Real.exp (R + 1) / y ^ (NN : ℕ) := by positivity
  have hone := root_one (T_convex η R).isPreconnected hHc hN0 hHn hsT
    (x := y * Real.exp (Real.log (Real.exp (R + 1) / y ^ (NN : ℕ)) / ((NN : ℕ) : ℝ)) * Real.exp (-(R + 1) / ((NN : ℕ) : ℝ))) (by positivity) (by
      rw [hH]
      simp only []
      rw [hFy, hy, ← Complex.ofReal_log hγ.le]; push_cast; ring)
  intro ξ hξ hξR
  have hξT : ξ ∈ T := ⟨hξ, hξR⟩
  have h1 := hone ξ hξT
  have h2 : Complex.exp (-(ξ / ((NN : ℕ) : ℂ))) • E ξ = La (rr M j k (E ξ)) := by
    conv_lhs => rw [(lift_eq cs hjk hB hω P hE hξ).1]
    rw [smul_smul, hLa]
    simp only []
    congr 1
    rw [Complex.exp_neg (Complex.log _ / _)]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h1, hH]
    simp only []
    rw [neg_div]; ring
  rw [h2]; exact (hgood ξ hξT).1

end

end Two

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open PP_onto PP_inj)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

theorem Rg_CJ {z : B → ℂ} (hz : z ∈ Rg cs) : CJ B z ∈ Rg cs := (Rg_iff cs).2 fun b hb => by
  rw [pr_conj]; exact (map_ne_zero _).2 ((Rg_iff cs).1 hz b hb)

/-- the first trap function -/
noncomputable def T1 (M : CoxeterMatrix B) (j k : B) (z : B → ℂ) : ℝ := cc M j k z + gam M j k / 2 * Complex.normSq (pr M (simpleRoot j) z)

theorem T1_cont (j k : B) : Continuous (T1 M j k) := by
  unfold T1 cc
  have h1 := (pr M (simpleRoot j)).continuous
  have h2 := (pr M (simpleRoot k)).continuous
  exact (Complex.continuous_re.comp (h2.mul (Complex.continuous_conj.comp h1))).add (continuous_const.mul (Complex.continuous_normSq.comp h1))

/-- the path `s ↦ s + i θ(s)` with `Re e^(2ξ)` constant, and `θ` between its start value and the middle of its layer -/
theorem path (s₁ θ₁ : ℝ) {l : ℕ} (hl : 1 ≤ l) (hθ : |θ₁| < l * (Real.pi / 2)) : ∃ (θ : ℝ → ℝ) (η' : ℝ), Continuous θ ∧ θ 0 = θ₁ ∧ η' < l * (Real.pi / 2) ∧ (∀ t, 0 ≤ t → |θ t| ≤ η') ∧
    ∀ t, 0 ≤ t → Real.exp (2 * (s₁ + t)) * Real.cos (2 * θ t) = Real.exp (2 * s₁) * Real.cos (2 * θ₁) := by
  have hπ := Real.pi_pos
  set n₀ : ℤ := ⌊2 * θ₁ / Real.pi⌋ with hn
  have h1 : (n₀ : ℝ) * Real.pi ≤ 2 * θ₁ := by have := Int.floor_le (2 * θ₁ / Real.pi); rwa [le_div_iff₀ hπ] at this
  have h2 : 2 * θ₁ < ((n₀ : ℝ) + 1) * Real.pi := by have := Int.lt_floor_add_one (2 * θ₁ / Real.pi); rwa [div_lt_iff₀ hπ] at this
  rw [abs_lt] at hθ
  have h3 : -(l : ℤ) ≤ n₀ := by
    have : -(l : ℝ) < (n₀ : ℝ) + 1 := by
      by_contra h; rw [not_lt] at h
      have := mul_le_mul_of_nonneg_right h hπ.le
      nlinarith [hθ.1]
    have h' : -(l : ℤ) < n₀ + 1 := by exact_mod_cast this
    omega
  have h4 : n₀ ≤ (l : ℤ) - 1 := by
    have : (n₀ : ℝ) < l := by
      by_contra h; rw [not_lt] at h
      have := mul_le_mul_of_nonneg_right h hπ.le
      nlinarith [hθ.2]
    have h' : n₀ < (l : ℤ) := by exact_mod_cast this
    omega
  have h3' : -(l : ℝ) ≤ n₀ := by exact_mod_cast h3
  have h4' : (n₀ : ℝ) ≤ l - 1 := by exact_mod_cast h4
  set τ : ℝ := n₀ * (Real.pi / 2) + Real.pi / 4 with hτ
  set δ : ℝ := 2 * θ₁ - 2 * τ with hδ
  have hδ1 : -(Real.pi / 2) ≤ δ := by rw [hδ, hτ]; linarith
  have hδ2 : δ ≤ Real.pi / 2 := by rw [hδ, hτ]; linarith
  have hτc : Real.cos (2 * τ) = 0 := by
    rw [Real.cos_eq_zero_iff]; exact ⟨n₀, by rw [hτ]; ring⟩
  have hτ1 : |τ| ≤ l * (Real.pi / 2) - Real.pi / 4 := by
    rw [abs_le, hτ]; constructor <;> nlinarith
  have hsin : ∀ t, 0 ≤ t → -1 ≤ Real.exp (-(2 * t)) * Real.sin δ ∧ Real.exp (-(2 * t)) * Real.sin δ ≤ 1 := fun t ht => by
    have e1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 := Real.exp_pos (-(2 * t))
    have e3 := Real.neg_one_le_sin δ
    have e4 := Real.sin_le_one δ
    constructor <;> nlinarith
  refine ⟨fun t => τ + Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) / 2, max |θ₁| |τ|, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have : Continuous fun t : ℝ => Real.exp (-(2 * t)) * Real.sin δ := by fun_prop
    exact continuous_const.add ((Real.continuous_arcsin.comp this).div_const _)
  · simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [Real.arcsin_sin hδ1 hδ2, hδ]; ring
  · exact max_lt (abs_lt.2 hθ) (by linarith)
  ·
    have e1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have e2 := Real.exp_pos (-(2 * t))
    have e5 : θ₁ = τ + δ / 2 := by rw [hδ]; ring
    show |τ + Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) / 2| ≤ max |θ₁| |τ|
    rcases le_total 0 δ with h | h
    · have e6 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
      have e7 : 0 ≤ Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) := Real.arcsin_nonneg.2 (by positivity)
      have e8 : Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) ≤ δ := by
        have e9 : Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) ≤ Real.arcsin (Real.sin δ) := Real.arcsin_le_arcsin (by nlinarith)
        rwa [Real.arcsin_sin hδ1 hδ2] at e9
      rw [abs_le]
      constructor
      · have := neg_abs_le τ
        have := le_max_right |θ₁| |τ|
        linarith
      · have := le_abs_self θ₁
        have := le_max_left |θ₁| |τ|
        linarith
    · have e6 : Real.sin δ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)
      have e7 : Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) ≤ 0 := Real.arcsin_nonpos.2 (mul_nonpos_of_nonneg_of_nonpos e2.le e6)
      have e8 : δ ≤ Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) := by
        have e9 : Real.arcsin (Real.sin δ) ≤ Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) := Real.arcsin_le_arcsin (by nlinarith)
        rwa [Real.arcsin_sin hδ1 hδ2] at e9
      rw [abs_le]
      constructor
      · have := neg_abs_le θ₁
        have := le_max_left |θ₁| |τ|
        linarith
      · have := le_abs_self τ
        have := le_max_right |θ₁| |τ|
        linarith
  · show Real.exp (2 * (s₁ + t)) * Real.cos (2 * (τ + Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) / 2)) = _
    have e5 : 2 * θ₁ = 2 * τ + δ := by rw [hδ]; ring
    rw [show 2 * (τ + Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) / 2) = 2 * τ + Real.arcsin (Real.exp (-(2 * t)) * Real.sin δ) by ring, e5, Real.cos_add, Real.cos_add, hτc,
      Real.sin_arcsin (hsin t ht).1 (hsin t ht).2, show 2 * (s₁ + t) = 2 * s₁ + 2 * t by ring, Real.exp_add, Real.exp_neg]
    have h := mul_inv_cancel₀ (Real.exp_pos (2 * t)).ne'
    linear_combination (-(Real.exp (2 * s₁) * Real.sin (2 * τ) * Real.sin δ)) * h

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hp : IsEdgeBasism cs χ m ω p)

local notation "NN" => (m / 2 * χ.order + 1)

include hω hjk hB P hm hM hp

theorem trap1 {l : ℕ} (hl : 1 ≤ l) (hlm : 2 * l ≤ m) {E : ℂ → B → ℂ} (hE : IsLift cs Q j (l * (Real.pi / 2)) E) : ∀ ξ ∈ St (l * (Real.pi / 2)), 0 < T1 M j k (E ξ) := by
  have hπ := Real.pi_pos
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hη : 0 < (l : ℝ) * (Real.pi / 2) := by positivity
  have hγ := gam_nn cs hjk
  by_contra hneg
  push Not at hneg
  obtain ⟨ζ, hζ, hζ0⟩ := hneg
  have h0S : ((0 : ℝ) : ℂ) ∈ St ((l : ℝ) * (Real.pi / 2)) := by show |((0 : ℝ) : ℂ).im| < _; simpa using hη
  have hstart : 0 < T1 M j k (E ((0 : ℝ) : ℂ)) := by
    obtain ⟨x, hx, h⟩ := hE.ch 0
    obtain ⟨y1, h1, h2⟩ := al_real cs j hx
    obtain ⟨y2, h3, h4⟩ := al_real cs k hx
    have h5 : cc M j k (re2c x) = y2 * y1 := by rw [cc, h2, h4, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h, T1, h5]
    have := Complex.normSq_nonneg (al[j] (re2c x))
    have := mul_pos h3 h1
    positivity
  have hcont : ContinuousOn (fun ξ => T1 M j k (E ξ)) (St ((l : ℝ) * (Real.pi / 2))) := fun ξ hξ => ((T1_cont j k).continuousAt.comp (hE.sec ξ hξ).1).continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hT⟩ := (St_convex _).isPreconnected.intermediate_value hζ h0S hcont ⟨hζ0, hstart.le⟩
  have hT' : T1 M j k (E ξ₁) = 0 := hT
  obtain ⟨θ, η', hθc, hθ0, hη'1, hη'2, hθ⟩ := path ξ₁.re ξ₁.im hl hξ₁
  set c : ℝ → ℂ := fun t => ((ξ₁.re + t : ℝ) : ℂ) + (θ t : ℂ) * Complex.I with hc
  have hcc : Continuous c := by
    have h1 : Continuous fun t => ((θ t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hθc
    have h2 : Continuous fun t : ℝ => ((ξ₁.re + t : ℝ) : ℂ) := Complex.continuous_ofReal.comp (by fun_prop)
    exact h2.add (h1.mul continuous_const)
  have hcre : ∀ t, (c t).re = ξ₁.re + t := fun t => by simp [hc]
  have hcim : ∀ t, (c t).im = θ t := fun t => by simp [hc]
  have hc0 : c 0 = ξ₁ := Complex.ext (by rw [hcre, add_zero]) (by rw [hcim, hθ0])
  have hcS : ∀ t, 0 ≤ t → c t ∈ St ((l : ℝ) * (Real.pi / 2)) := fun t ht => by show |(c t).im| < _; rw [hcim]; exact (hη'2 t ht).trans_lt hη'1
  set z₁ := E ξ₁ with hz₁
  have hzR := (hE.sec ξ₁ hξ₁).2.1
  have hzF := (hE.sec ξ₁ hξ₁).2.2
  have hα := al_ne cs hzR j
  set lam : ℂ := -(starRingEnd ℂ) (al[j] z₁) / al[j] z₁ with hlam
  have hlam0 : lam ≠ 0 := div_ne_zero (neg_ne_zero.2 ((map_ne_zero _).2 hα)) hα
  have hrefl : wC cs (cs.simple j) (CJ B z₁) = lam • z₁ := refl_iff cs hjk hB hα hT'
  have hN0 : (NN : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have hnc : ((NN : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hfej : ∀ ξ, fe j ξ j = (Complex.exp ξ)⁻¹ := fun ξ => by simp [fe, Complex.exp_neg]
  have hfek : ∀ ξ, fe j ξ k = Complex.exp ξ := fun ξ => by simp [fe, hjk.symm]
  have hX0 : ∀ ξ : ℂ, Complex.exp ξ ≠ 0 := fun ξ => Complex.exp_ne_zero ξ
  have hXb0 : ∀ ξ : ℂ, (starRingEnd ℂ) (Complex.exp ξ) ≠ 0 := fun ξ => (map_ne_zero _).2 (hX0 ξ)
  have hajj : ((a j j : ℝ) : ℂ) = -2 := by rw [P.neg]; push_cast; rfl
  have hlN : lam ^ (NN : ℕ) = -(Complex.exp ξ₁ / (starRingEnd ℂ) (Complex.exp ξ₁)) := by
    have h1 := congrFun (congrArg (Fm Q) hrefl) j
    rw [Fm_refl cs P hm hM hω hp, Fm_smul cs P, hzF, hajj] at h1
    simp only [Pi.smul_apply, smul_eq_mul, hfej, map_inv₀] at h1
    have h2 := hX0 ξ₁
    have h3 := hXb0 ξ₁
    field_simp at h1 ⊢
    linear_combination -h1
  have ha : ((a j k : ℝ) : ℂ) = -(Complex.exp ξ₁ ^ 2 + (starRingEnd ℂ) (Complex.exp ξ₁) ^ 2) := by
    have h1 := congrFun (congrArg (Fm Q) hrefl) k
    rw [Fm_refl cs P hm hM hω hp, Fm_smul cs P, hzF] at h1
    simp only [Pi.smul_apply, smul_eq_mul, hfej, hfek, map_inv₀, hlN] at h1
    have h2 := hX0 ξ₁
    have h3 := hXb0 ξ₁
    field_simp at h1
    linear_combination h1
  have hsq : ∀ ξ : ℂ, Complex.exp ξ ^ 2 + (starRingEnd ℂ) (Complex.exp ξ) ^ 2 = ((2 * (Real.exp (2 * ξ.re) * Real.cos (2 * ξ.im)) : ℝ) : ℂ) := fun ξ => by
    rw [← map_pow, Complex.add_conj, ← Complex.exp_nat_mul, Complex.exp_re]; simp
  have hat : ∀ t, 0 ≤ t → ((a j k : ℝ) : ℂ) = -(Complex.exp (c t) ^ 2 + (starRingEnd ℂ) (Complex.exp (c t)) ^ 2) := fun t ht => by
    rw [ha, hsq, hsq, hcre, hcim, hθ t ht]
  set mu : ℝ → ℂ := fun t => lam⁻¹ * Complex.exp (-(2 * (θ t - ξ₁.im) * Complex.I) / ((NN : ℕ) : ℂ)) with hmu
  have hmu0 : ∀ t, mu t ≠ 0 := fun t => mul_ne_zero (inv_ne_zero hlam0) (Complex.exp_ne_zero _)
  have hmuc : Continuous mu := by
    have h1 : Continuous fun t => ((θ t : ℝ) : ℂ) := Complex.continuous_ofReal.comp hθc
    exact continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  have hquot : ∀ ξ : ℂ, (starRingEnd ℂ) (Complex.exp ξ) / Complex.exp ξ = Complex.exp (-(2 * ξ.im * Complex.I)) := fun ξ => by
    rw [← Complex.exp_conj, ← Complex.exp_sub]; congr 1
    apply Complex.ext <;> simp; ring
  have hmuN : ∀ t, mu t ^ (NN : ℕ) = -((starRingEnd ℂ) (Complex.exp (c t)) / Complex.exp (c t)) := fun t => by
    have h1 : Complex.exp (-(2 * (θ t - ξ₁.im) * Complex.I) / ((NN : ℕ) : ℂ)) ^ (NN : ℕ) = Complex.exp (-(2 * (θ t - ξ₁.im) * Complex.I)) := by rw [← Complex.exp_nat_mul]; congr 1; field_simp
    have h2 : (-(Complex.exp ξ₁ / (starRingEnd ℂ) (Complex.exp ξ₁)))⁻¹ = -((starRingEnd ℂ) (Complex.exp ξ₁) / Complex.exp ξ₁) := by rw [inv_neg, inv_div]
    rw [hmu]
    simp only [mul_pow]
    rw [h1, inv_pow, hlN, h2, hquot, hquot, hcim, neg_mul, ← Complex.exp_add]
    congr 2; ring
  have hEc : ∀ t, t ∈ Set.Ici (0 : ℝ) → ContinuousAt (fun t => E (c t)) t ∧ E (c t) ∈ Rg cs := fun t ht =>
    ⟨ContinuousAt.comp (g := E) (f := c) (hE.sec _ (hcS t ht)).1 hcc.continuousAt, (hE.sec _ (hcS t ht)).2.1⟩
  have huniq := lift_uniq cs P hm (S := Set.Ici (0 : ℝ)) isPreconnected_Ici (f := fun t => E (c t)) (g := fun t => mu t • wC cs (cs.simple j) (CJ B (E (c t)))) hEc
    (fun t ht => ⟨hmuc.continuousAt.smul ((wC cs (cs.simple j)).continuous.continuousAt.comp ((CJ B).continuous.continuousAt.comp (hEc t ht).1)), Rg_smul cs (Rg_wC cs _ (Rg_CJ cs (hEc t ht).2)) (hmu0 t)⟩)
    (fun t ht => by
      have h1 := (hE.sec _ (hcS t ht)).2.2
      have h2 := hX0 (c t)
      have h3 := hXb0 (c t)
      rw [h1, Fm_smul cs P]
      funext i
      rcases hB i with hi | hi
      · rw [hi, Pi.smul_apply, Fm_refl cs P hm hM hω hp, h1, smul_eq_mul, hmuN, hfej, map_inv₀, hajj]
        field_simp; ring
      · rw [hi, Pi.smul_apply, Fm_refl cs P hm hM hω hp, h1, smul_eq_mul, hmuN, hfej, hfek, map_inv₀, hat t ht]
        field_simp; ring) (x₀ := 0) (Set.mem_Ici.2 le_rfl) (by
      show E (c 0) = mu 0 • wC cs (cs.simple j) (CJ B (E (c 0)))
      have h1 : mu 0 = lam⁻¹ := by rw [hmu]; simp only []; rw [hθ0]; simp
      rw [hc0, h1, hrefl, smul_smul, inv_mul_cancel₀ hlam0, one_smul])
  obtain ⟨R, hR⟩ := asym_cc cs hjk hB hω P hm hM hp hη hE (η' := η') (by
    have h1 : (2 * l : ℝ) ≤ m := by exact_mod_cast hlm
    nlinarith)
  set t : ℝ := max 0 (R - ξ₁.re + 1) with ht
  have ht0 : 0 ≤ t := le_max_left _ _
  have h7 := hR (c t) (hcS t ht0) (by rw [hcim]; exact hη'2 t ht0) (by rw [hcre]; have := le_max_right 0 (R - ξ₁.re + 1); linarith)
  have h8 : E (c t) = mu t • wC cs (cs.simple j) (CJ B (E (c t))) := huniq t ht0
  have h9 : wC cs (cs.simple j) (CJ B (E (c t))) = (mu t)⁻¹ • E (c t) := by
    conv_rhs => rw [h8]
    rw [smul_smul, inv_mul_cancel₀ (hmu0 t), one_smul]
  have h10 := refl_back cs (j := j) (k := k) (al_ne cs (hEc t ht0).2 j) h9
  have h11 := Complex.normSq_nonneg (al[j] (E (c t)))
  have h12 := mul_nonneg (div_nonneg hγ two_pos.le) h11
  linarith

omit hjk hB hω P hm hM hp in
theorem T1_swap (z : B → ℂ) : T1 M k j z = cc M j k z + gam M j k / 2 * Complex.normSq (al[k] z) := by rw [T1, cc_comm, gam_comm]

theorem trap2 {l : ℕ} (hl : 1 ≤ l) (hlm : 2 * l ≤ m) {E : ℂ → B → ℂ} (hE : IsLift cs Q j (l * (Real.pi / 2)) E) : ∀ ξ ∈ St (l * (Real.pi / 2)), 0 < T1 M k j (E ξ) := fun ξ hξ => by
  have h1 := trap1 cs hjk.symm (fun i => (hB i).symm) hω P hm hM hp hl hlm (hE.swap cs hjk hB) (-ξ) (by show |(-ξ).im| < _; rw [Complex.neg_im, abs_neg]; exact hξ)
  simpa using h1

end

end Two

end RK2M

end

section

open Topology Filter unitInterval

namespace RK2M

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open PP_onto PP_inj)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK CELLM

open CLBOUND (re2c_cl cv_re2c CJ CJ_CJ CJ_tube pr_conj CJ_smul)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR pr_cv simple_PR mem_PR ne_PR ptt_surj pr_ptt gf_sum pr_sum)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "al[" i "]" => pr M (simpleRoot i)

/-- the real points over which the line `Im ξ = c` lies: `cos(2c) q_j > 0`, `q_k > 0` -/
def KQ {B : Type} (j k : B) (c : ℝ) : Set (B → ℝ) := {v | 0 < Real.cos (2 * c) * v j ∧ 0 < v k}

theorem KQ_open {B : Type} (j k : B) (c : ℝ) : IsOpen (KQ j k c) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_apply j))).inter (isOpen_lt continuous_const (continuous_apply k))

theorem exp_line {c : ℝ} (hc : Real.sin (2 * c) = 0) : Complex.exp (-(2 * c * Complex.I)) = ((Real.cos (2 * c) : ℝ) : ℂ) ∧ Real.cos (2 * c) * Real.cos (2 * c) = 1 := by
  constructor
  · have h : -(2 * (c : ℂ) * Complex.I) = ((-(2 * c) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hc]; simp
  · have := Real.sin_sq_add_cos_sq (2 * c)
    rw [hc] at this; nlinarith

section

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hp : IsEdgeBasism cs χ m ω p)

local notation "NN" => (m / 2 * χ.order + 1)

include P in
/-- `Q_j` vanishes on the mirror of `α_j` -/
theorem wall_zero {i : B} {z : B → ℂ} (h : al[i] z = 0) : Fm Q z i = 0 := by
  have h1 := Fm_act cs P i z i
  rw [wall_fix cs h, P.neg] at h1
  push_cast at h1
  linear_combination (1 / 2 : ℂ) * h1

include hω hjk hB P hm hM hp

/-- **the section over the full tube at a line** `Im ξ = c`, `c` a multiple of `π/2` -/
theorem tubeline {c : ℝ} (hc : Real.sin (2 * c) = 0) {L : ℝ → B → ℂ} (hL : ∀ s : ℝ, ContinuousAt L s ∧ L s ∈ Rg cs ∧ Fm Q (L s) = fe j ((s : ℂ) + c * Complex.I)) :
    ∃ G : (B → ℂ) → B → ℂ, (∀ w ∈ TK (KQ j k c), AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Fm Q (G w) = w) ∧
      ∀ s : ℝ, Complex.exp (c * Complex.I / ((NN : ℕ) : ℂ)) • G (Complex.exp (-(c * Complex.I)) • fe j ((s : ℂ) + c * Complex.I)) = L s := by
  obtain ⟨he1, he2⟩ := exp_line hc
  set ε := Real.cos (2 * c) with hε
  have hN0 : (NN : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have hnc : ((NN : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
  have hε0 : ε ≠ 0 := fun h => by rw [h] at he2; norm_num at he2
  set sv : (B → ℝ) → ℝ := fun v => 1 / 2 * Real.log (v k / (ε * v j)) with hsv
  set tv : (B → ℝ) → ℝ := fun v => ((ε * v j) * v k) ^ (((2 * NN : ℕ) : ℝ)⁻¹) with htv
  set φ : (B → ℝ) → B → ℂ := fun v => (tv v : ℂ) • Complex.exp (-(c * Complex.I / ((NN : ℕ) : ℂ))) • L (sv v) with hφ
  have key : ∀ v ∈ KQ j k c, 0 < tv v ∧ tv v ^ (NN : ℕ) * Real.exp (-(sv v)) = ε * v j ∧ tv v ^ (NN : ℕ) * Real.exp (sv v) = v k := fun v hv => by
    have hA : 0 < ε * v j := hv.1
    have hC : 0 < v k := hv.2
    have hvj0 : v j ≠ 0 := right_ne_zero_of_mul hA.ne'
    have ht0 : 0 < tv v := Real.rpow_pos_of_pos (mul_pos hA hC) _
    have ht : (tv v ^ (NN : ℕ)) ^ 2 = (ε * v j) * v k := by rw [← pow_mul, mul_comm]; exact Real.rpow_inv_natCast_pow (mul_pos hA hC).le (by omega)
    have hs : Real.exp (sv v) ^ 2 = v k / (ε * v j) := by
      rw [← Real.exp_nat_mul, hsv]
      show Real.exp (((2 : ℕ) : ℝ) * (1 / 2 * Real.log (v k / (ε * v j)))) = _
      rw [show ((2 : ℕ) : ℝ) * (1 / 2 * Real.log (v k / (ε * v j))) = Real.log (v k / (ε * v j)) by push_cast; ring, Real.exp_log (div_pos hC hA)]
    have h1 := Real.exp_pos (sv v)
    have h2 := pow_pos ht0 (NN : ℕ)
    have hk : tv v ^ (NN : ℕ) * Real.exp (sv v) = v k := by
      refine (pow_left_inj₀ (by positivity) hC.le two_ne_zero).1 ?_
      rw [mul_pow, ht, hs]; field_simp
    refine ⟨ht0, ?_, hk⟩
    refine (pow_left_inj₀ (by positivity) hA.le two_ne_zero).1 ?_
    rw [Real.exp_neg, mul_pow, ht, inv_pow, hs]; field_simp
  have hzN : Complex.exp (-(c * Complex.I / ((NN : ℕ) : ℂ))) ^ (NN : ℕ) = Complex.exp (-(c * Complex.I)) := by rw [← Complex.exp_nat_mul]; congr 1; field_simp
  have hexj : ∀ s : ℝ, Complex.exp (-(c * Complex.I)) * Complex.exp (-((s : ℂ) + c * Complex.I)) = ((Real.exp (-s) * ε : ℝ) : ℂ) := fun s => by
    rw [← Complex.exp_add, show -((c : ℂ) * Complex.I) + -((s : ℂ) + c * Complex.I) = -(s : ℂ) + -(2 * c * Complex.I) by ring, Complex.exp_add, he1]; push_cast; rfl
  have hexk : ∀ s : ℝ, Complex.exp (-(c * Complex.I)) * Complex.exp ((s : ℂ) + c * Complex.I) = ((Real.exp s : ℝ) : ℂ) := fun s => by
    rw [← Complex.exp_add, show -((c : ℂ) * Complex.I) + ((s : ℂ) + c * Complex.I) = (s : ℂ) by ring]; push_cast; rfl
  have hφF : ∀ v ∈ KQ j k c, φ v ∈ Rg cs ∧ Fm Q (φ v) = re2c v := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := key v hv
    have h1' : (tv v : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    refine ⟨Rg_smul cs (Rg_smul cs (hL _).2.1 (Complex.exp_ne_zero _)) h1', ?_⟩
    rw [hφ]
    simp only []
    rw [Fm_smul cs P, Fm_smul cs P, (hL _).2.2, hzN]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hB i with hi | hi
    · subst hi
      simp only [fe, if_true]
      rw [hexj]
      show _ = ((v i : ℝ) : ℂ)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_assoc, h2]
      congr 1; linear_combination (v i) * he2
    · subst hi
      simp only [fe, if_neg hjk.symm]
      rw [hexk]
      show _ = ((v i : ℝ) : ℂ)
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, h3]
  have hφc : ∀ v ∈ KQ j k c, ContinuousAt φ v := fun v hv => by
    have hA : 0 < ε * v j := hv.1
    have hC : 0 < v k := hv.2
    have c1 : ContinuousAt (fun v : B → ℝ => ε * v j) v := (continuous_const.mul (continuous_apply j)).continuousAt
    have c2 : ContinuousAt (fun v : B → ℝ => v k) v := (continuous_apply k).continuousAt
    have c3 : ContinuousAt sv v := continuousAt_const.mul ((c2.div c1 hA.ne').log (div_pos hC hA).ne')
    have c4 : ContinuousAt tv v := (c1.mul c2).rpow_const (Or.inl (mul_pos hA hC).ne')
    have c5 : ContinuousAt (fun v => L (sv v)) v := ContinuousAt.comp (g := L) (hL _).1 c3
    have c6 := c5.const_smul (Complex.exp (-(c * Complex.I / ((NN : ℕ) : ℂ))))
    exact (Complex.continuous_ofReal.continuousAt.comp c4).smul c6
  obtain ⟨G, hG1, hG2⟩ := sectO cs P hm hM hω hp (KQ_open j k c) hφF hφc
  refine ⟨G, hG1, fun s => ?_⟩
  set vs : B → ℝ := fun i => if i = j then Real.exp (-s) * ε else Real.exp s with hvs
  have hvj : vs j = Real.exp (-s) * ε := by simp [hvs]
  have hvk : vs k = Real.exp s := by simp [hvs, hjk.symm]
  have hveq : Complex.exp (-(c * Complex.I)) • fe j ((s : ℂ) + c * Complex.I) = re2c vs := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, re2c]
    rcases hB i with hi | hi
    · rw [hi, hvj, ← hexj]; simp [fe]
    · rw [hi, hvk, ← hexk]; simp [fe, hjk.symm]
  have hv1 : ε * vs j = Real.exp (-s) := by rw [hvj]; linear_combination (Real.exp (-s)) * he2
  have hvK : vs ∈ KQ j k c := ⟨by show 0 < ε * vs j; rw [hv1]; exact Real.exp_pos _, by rw [hvk]; exact Real.exp_pos _⟩
  rw [hveq, hG2 vs hvK, hφ]
  simp only []
  have hs1 : sv vs = s := by
    rw [hsv]; simp only []
    rw [hv1, hvk, ← Real.exp_sub, Real.log_exp]; ring
  have ht1 : tv vs = 1 := by
    rw [htv]; simp only []
    rw [hv1, hvk, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Real.one_rpow]
  rw [hs1, ht1, Complex.ofReal_one, one_smul, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

omit hω hB P hm hM hp in
/-- the points of the strip around the line go into the tube -/
theorem fe_tube {c : ℝ} (hc : Real.sin (2 * c) = 0) {ξ : ℂ} (h : |ξ.im - c| < Real.pi / 2) : Complex.exp (-(c * Complex.I)) • fe j ξ ∈ TK (KQ j k c) := by
  obtain ⟨he1, he2⟩ := exp_line hc
  rw [abs_lt] at h
  have hcos : 0 < Real.cos (ξ.im - c) := Real.cos_pos_of_mem_Ioo ⟨h.1, h.2⟩
  have h1 : (Complex.exp (-(c * Complex.I)) • fe j ξ) j = Complex.exp (-ξ - c * Complex.I) := by
    simp only [Pi.smul_apply, smul_eq_mul, fe, if_true]; rw [← Complex.exp_add]; congr 1; ring
  have h2 : (Complex.exp (-(c * Complex.I)) • fe j ξ) k = Complex.exp (ξ - c * Complex.I) := by
    simp only [Pi.smul_apply, smul_eq_mul, fe, if_neg hjk.symm]; rw [← Complex.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · show 0 < Real.cos (2 * c) * ((Complex.exp (-(c * Complex.I)) • fe j ξ) j).re
    rw [h1, Complex.exp_re]
    have h3 : (-ξ - c * Complex.I).im = -(ξ.im + c) := by simp; ring
    have h4 : Real.cos (2 * c) * Real.cos (ξ.im + c) = Real.cos (ξ.im - c) := by
      rw [show ξ.im - c = (ξ.im + c) - 2 * c by ring, Real.cos_sub (ξ.im + c) (2 * c), hc]; ring
    rw [h3, Real.cos_neg, mul_left_comm, h4]
    exact mul_pos (Real.exp_pos _) hcos
  · show 0 < ((Complex.exp (-(c * Complex.I)) • fe j ξ) k).re
    rw [h2, Complex.exp_re]
    have h3 : (ξ - c * Complex.I).im = ξ.im - c := by simp
    rw [h3]; exact mul_pos (Real.exp_pos _) hcos

/-- the section over the tube gives a lift over the strip around the line -/
theorem tube_lift {c : ℝ} (hc : Real.sin (2 * c) = 0) {G : (B → ℂ) → B → ℂ} (hG : ∀ w ∈ TK (KQ j k c), AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Fm Q (G w) = w) :
    SecG cs Q (fe j) {ξ | |ξ.im - c| < Real.pi / 2} fun ξ => Complex.exp (c * Complex.I / ((NN : ℕ) : ℂ)) • G (Complex.exp (-(c * Complex.I)) • fe j ξ) := fun ξ hξ => by
  have hnc : ((NN : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have h1 := fe_tube hjk hc hξ
  obtain ⟨h2, h3, h4⟩ := hG _ h1
  refine ⟨?_, Rg_smul cs h3 (Complex.exp_ne_zero _), ?_⟩
  · have h5 := ((fe_cont (B := B) j).const_smul (Complex.exp (-(c * Complex.I)))).continuousAt (x := ξ)
    have h6 := ContinuousAt.comp (g := G) (f := fun ξ => Complex.exp (-(c * Complex.I)) • fe j ξ) h2.continuousAt h5
    exact h6.const_smul (Complex.exp (c * Complex.I / ((NN : ℕ) : ℂ)))
  · rw [Fm_smul cs P, h4, smul_smul, ← Complex.exp_nat_mul, ← Complex.exp_add, show ((NN : ℕ) : ℂ) * (c * Complex.I / ((NN : ℕ) : ℂ)) + -(c * Complex.I) = 0 by field_simp; ring, Complex.exp_zero, one_smul]

/-- the lift over the first strip: the section of the chamber -/
theorem lift_one : ∃ E, IsLift cs Q j (((1 : ℕ) : ℝ) * (Real.pi / 2)) E := by
  obtain ⟨G, hG1, hG2⟩ := sect cs P hm hM hω hp
  refine ⟨fun ξ => G (fe j ξ), fun ξ hξ => ?_, fun s => ?_⟩
  · have hξ' : |ξ.im| < Real.pi / 2 := by have : |ξ.im| < ((1 : ℕ) : ℝ) * (Real.pi / 2) := hξ; simpa using this
    have hcos : 0 < Real.cos ξ.im := Real.cos_pos_of_mem_Ioo (abs_lt.1 hξ')
    have hR : fe j ξ ∈ RT B := fun i => by
      unfold fe
      split_ifs
      · rw [Complex.exp_re, Complex.neg_im, Real.cos_neg]; exact mul_pos (Real.exp_pos _) hcos
      · rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) hcos
    obtain ⟨h1, h2, h3⟩ := hG1 _ hR
    exact ⟨ContinuousAt.comp (g := G) h1.continuousAt (fe_cont j).continuousAt, h2, h3⟩
  · obtain ⟨x, hx, hy⟩ := PP_onto cs hm hM hω hp (y := fun i => if i = j then Real.exp (-s) else Real.exp s) (fun i => by split_ifs <;> positivity)
    have hxo : x ∈ oCh M := (PP_open cs hm hM hω hp hx).2 fun i => by rw [hy]; dsimp only; split_ifs <;> positivity
    refine ⟨x, hxo, ?_⟩
    have h1 : Fm Q (re2c x) = fe j s := funext fun i => by
      rw [Fm_re cs P hm hM hω hp hx, hy]
      by_cases h : i = j <;> simp [fe, h]
    show G (fe j s) = _
    rw [← h1]; exact hG2 x hxo

/-- **the step**: from the strip `|Im ξ| < l π/2` to the next strip, `2l ≤ m` -/
theorem lift_step {l : ℕ} (hl : 1 ≤ l) (hlm : 2 * l ≤ m) {E : ℂ → B → ℂ} (hE : IsLift cs Q j (l * (Real.pi / 2)) E) : ∃ E', IsLift cs Q j (((l + 1 : ℕ) : ℝ) * (Real.pi / 2)) E' ∧ ∀ ξ ∈ St (l * (Real.pi / 2)), E' ξ = E ξ := by
  have hπ := Real.pi_pos
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  set η : ℝ := l * (Real.pi / 2) with hη
  have hη0 : 0 < η := by positivity
  have hf := fe_cont (B := B) j
  have h0S : (0 : ℂ) ∈ St η := by show |(0 : ℂ).im| < _; simpa using hη0
  obtain ⟨ψ, hψ, hψ0⟩ := KG_sec cs P hm (f := fe j) (y₀ := (0 : ℂ)) (z₀ := E 0)
  have hSK : St η ⊆ KG cs Q (fe j) 0 (E 0) := fun v hv => ⟨St η, E, St_open η, St_convex η, h0S, hv, hE.sec, rfl⟩
  have hψ00 := hψ0 (hSK h0S)
  have hψE : ∀ v ∈ St η, ψ v = E v := secG_uniq cs P hm (St_convex η).isPreconnected (fun v hv => hψ v (hSK hv)) hE.sec h0S hψ00
  have hsm : ∀ (t : ℝ) (v : ℂ), (0 : ℂ) + t • (v - 0) = t • v := fun t v => by rw [zero_add, sub_zero]
  have him : ∀ (t : ℝ) (v : ℂ), (t • v).im = t * v.im := fun t v => by simp
  have hreg1 : ∀ v : ℂ, |v.im| ≤ η → ∀ z, Fm Q z = fe j v → (∀ S : Set (B → ℂ), IsClosed S → (∀ t : ℝ, 0 ≤ t → t < 1 → ψ (0 + t • (v - 0)) ∈ S) → z ∈ S) → z ∈ Rg cs := fun v hv z hz hS => by
    have h1 : IsClosed {z : B → ℂ | 0 ≤ T1 M j k z ∧ 0 ≤ T1 M k j z} := (isClosed_le continuous_const (T1_cont j k)).inter (isClosed_le continuous_const (T1_cont k j))
    obtain ⟨h2, h3⟩ := hS _ h1 fun t ht0 ht1 => by
      have h4 : t • v ∈ St η := by
        show |(t • v).im| < η
        rw [him, abs_mul, abs_of_nonneg ht0]
        rcases ht0.eq_or_lt with h | h
        · rw [← h, zero_mul]; exact hη0
        · calc t * |v.im| ≤ t * η := by gcongr
            _ < 1 * η := by gcongr
            _ = η := one_mul _
      rw [hsm, hψE _ h4]
      exact ⟨(trap1 cs hjk hB hω P hm hM hp hl hlm hE _ h4).le, (trap2 cs hjk hB hω P hm hM hp hl hlm hE _ h4).le⟩
    have hj : al[j] z ≠ 0 := fun h => by
      have h4 := wall_zero cs P h
      rw [hz] at h4; simp [fe] at h4
    have hk : al[k] z ≠ 0 := fun h => by
      have h4 := wall_zero cs P h
      rw [hz] at h4; simp [fe, hjk.symm] at h4
    exact reg_two cs hjk hB hj hk h2 (by rw [← T1_swap]; exact h3)
  have hClc : Convex ℝ {ξ : ℂ | |ξ.im| ≤ η} := by
    have : {ξ : ℂ | |ξ.im| ≤ η} = Complex.imLm ⁻¹' (Set.Icc (-η) η) := by ext ξ; simp [abs_le]
    rw [this]; exact (convex_Icc _ _).linear_preimage _
  have hCl : {ξ : ℂ | |ξ.im| ≤ η} ⊆ KG cs Q (fe j) 0 (E 0) := contG cs P hm hf hM hω hp hClc (by simpa using hη0.le) (hSK h0S) hψ hψ00 fun v hv _ => hreg1 v hv
  have hline : ∀ c : ℝ, Real.sin (2 * c) = 0 → |c| ≤ η → ∃ E' : ℂ → B → ℂ, SecG cs Q (fe j) {ξ | |ξ.im - c| < Real.pi / 2} E' ∧ ∀ s : ℝ, E' ((s : ℂ) + c * Complex.I) = ψ ((s : ℂ) + c * Complex.I) := fun c hc hcη => by
    have h1 : ∀ s : ℝ, ((s : ℂ) + c * Complex.I) ∈ KG cs Q (fe j) 0 (E 0) := fun s => hCl (by show |((s : ℂ) + c * Complex.I).im| ≤ η; simpa using hcη)
    obtain ⟨G, hG1, hG2⟩ := tubeline cs hjk hB hω P hm hM hp hc (L := fun s => ψ ((s : ℂ) + c * Complex.I)) fun s => by
      obtain ⟨k1, k2, k3⟩ := hψ _ (h1 s)
      exact ⟨ContinuousAt.comp (g := ψ) (f := fun s : ℝ => (s : ℂ) + c * Complex.I) k1 (by fun_prop), k2, k3⟩
    exact ⟨_, tube_lift cs hjk hB hω P hm hM hp hc hG1, hG2⟩
  have hreg2 : ∀ (c : ℝ), Real.sin (2 * c) = 0 → |c| ≤ η → ∀ v : ℂ, |v.im - c| < Real.pi / 2 → ∀ t₀ : ℝ, 0 ≤ t₀ → t₀ < 1 → t₀ * v.im = c → (∀ t : ℝ, t₀ ≤ t → t < 1 → |t * v.im - c| < Real.pi / 2) →
      (∀ t : ℝ, 0 ≤ t → t < 1 → 0 + t • (v - 0) ∈ KG cs Q (fe j) 0 (E 0)) → ∀ z, (∀ S : Set (B → ℂ), IsClosed S → (∀ t : ℝ, 0 ≤ t → t < 1 → ψ (0 + t • (v - 0)) ∈ S) → z ∈ S) → z ∈ Rg cs := fun c hc hcη v hv t₀ ht0 ht1 htc hbet hseg z hS => by
    obtain ⟨E', hE1, hE2⟩ := hline c hc hcη
    have hvc : Continuous fun t : ℝ => t • v := by fun_prop
    have hK : ∀ t : ℝ, 0 ≤ t → t < 1 → t • v ∈ KG cs Q (fe j) 0 (E 0) := fun t h1 h2 => by rw [← hsm]; exact hseg t h1 h2
    have hD : ∀ t : ℝ, t₀ ≤ t → t < 1 → t • v ∈ {ξ : ℂ | |ξ.im - c| < Real.pi / 2} := fun t h1 h2 => by show |(t • v).im - c| < _; rw [him]; exact hbet t h1 h2
    have hag := lift_uniq cs P hm (S := Set.Ico t₀ 1) isPreconnected_Ico (f := fun t : ℝ => ψ (t • v)) (g := fun t : ℝ => E' (t • v))
      (fun t ht => ⟨ContinuousAt.comp (g := ψ) (hψ _ (hK t (ht0.trans ht.1) ht.2)).1 hvc.continuousAt, (hψ _ (hK t (ht0.trans ht.1) ht.2)).2.1⟩)
      (fun t ht => ⟨ContinuousAt.comp (g := E') (hE1 _ (hD t ht.1 ht.2)).1 hvc.continuousAt, (hE1 _ (hD t ht.1 ht.2)).2.1⟩)
      (fun t ht => by rw [(hψ _ (hK t (ht0.trans ht.1) ht.2)).2.2, (hE1 _ (hD t ht.1 ht.2)).2.2]) (x₀ := t₀) ⟨le_rfl, ht1⟩ (by
        have h1 : t₀ • v = ((t₀ * v.re : ℝ) : ℂ) + c * Complex.I := by apply Complex.ext <;> simp [← htc]
        show ψ (t₀ • v) = E' (t₀ • v)
        rw [h1, hE2])
    have hE1v : v ∈ {ξ : ℂ | |ξ.im - c| < Real.pi / 2} := hv
    have hcomp : IsCompact ((fun t : ℝ => ψ (t • v)) '' Set.Icc 0 t₀ ∪ (fun t : ℝ => E' (t • v)) '' Set.Icc t₀ 1) := by
      refine (isCompact_Icc.image_of_continuousOn fun t ht => ?_).union (isCompact_Icc.image_of_continuousOn fun t ht => ?_)
      · exact (ContinuousAt.comp (g := ψ) (f := fun t : ℝ => t • v) (hψ _ (hK t ht.1 (ht.2.trans_lt ht1))).1 hvc.continuousAt).continuousWithinAt
      · rcases ht.2.eq_or_lt with h | h
        · have h' : t • v ∈ {ξ : ℂ | |ξ.im - c| < Real.pi / 2} := by rw [h, one_smul]; exact hv
          exact (ContinuousAt.comp (g := E') (f := fun t : ℝ => t • v) (hE1 _ h').1 hvc.continuousAt).continuousWithinAt
        · exact (ContinuousAt.comp (g := E') (f := fun t : ℝ => t • v) (hE1 _ (hD t ht.1 h)).1 hvc.continuousAt).continuousWithinAt
    have hz := hS _ hcomp.isClosed fun t h1 h2 => by
      rw [hsm]
      rcases le_or_gt t t₀ with h | h
      · exact Or.inl ⟨t, ⟨h1, h⟩, rfl⟩
      · exact Or.inr ⟨t, ⟨h.le, h2.le⟩, (hag t ⟨h.le, h2⟩).symm⟩
    rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact (hψ _ (hK t ht.1 (ht.2.trans_lt ht1))).2.1
    · rcases ht.2.eq_or_lt with h | h
      · show E' (t • v) ∈ _
        rw [h, one_smul]; exact (hE1 _ hv).2.1
      · exact (hE1 _ (hD t ht.1 h)).2.1
  have hsinη : Real.sin (2 * η) = 0 := by rw [hη, show 2 * ((l : ℝ) * (Real.pi / 2)) = l * Real.pi by ring]; exact Real.sin_nat_mul_pi l
  have hnext : ((l + 1 : ℕ) : ℝ) * (Real.pi / 2) = η + Real.pi / 2 := by rw [hη]; push_cast; ring
  have hΩ : St (((l + 1 : ℕ) : ℝ) * (Real.pi / 2)) ⊆ KG cs Q (fe j) 0 (E 0) := by
    refine contG cs P hm hf hM hω hp (St_convex _) (by show |(0 : ℂ).im| < _; rw [hnext]; simpa using (by positivity : 0 < η + Real.pi / 2)) (hSK h0S) hψ hψ00 fun v hv hseg z hz hS => ?_
    have hv' : |v.im| < η + Real.pi / 2 := by rw [← hnext]; exact hv
    rcases le_or_gt |v.im| η with h | h
    · exact hreg1 v h z hz hS
    · rw [abs_lt] at hv'
      rcases le_total 0 v.im with h0 | h0
      · rw [abs_of_nonneg h0] at h
        have hv0 : 0 < v.im := hη0.trans h
        refine hreg2 η hsinη (abs_of_pos hη0).le v (by rw [abs_lt]; constructor <;> linarith [hv'.2]) (η / v.im) (by positivity) ((div_lt_one hv0).2 h) (by field_simp) (fun t h1 h2 => ?_) hseg z hS
        have h3 : η ≤ t * v.im := (div_le_iff₀ hv0).1 h1
        have h4 : t * v.im < v.im := by nlinarith
        rw [abs_lt]; constructor <;> linarith [hv'.2]
      · rw [abs_of_nonpos h0] at h
        have hv0 : 0 < -v.im := hη0.trans h
        refine hreg2 (-η) (by rw [mul_neg, Real.sin_neg, hsinη, neg_zero]) (by rw [abs_neg]; exact (abs_of_pos hη0).le) v (by rw [abs_lt]; constructor <;> linarith [hv'.1]) (η / -v.im) (by positivity) ((div_lt_one hv0).2 h) (by
          have := hv0.ne'
          rw [div_mul_eq_mul_div, div_eq_iff this]; ring) (fun t h1 h2 => ?_) hseg z hS
        have h3 : η ≤ t * -v.im := (div_le_iff₀ hv0).1 h1
        have h4 : t * -v.im < -v.im := by nlinarith
        rw [abs_lt]; constructor <;> linarith [hv'.1]
  refine ⟨ψ, ⟨fun v hv => hψ v (hΩ hv), fun s => ?_⟩, hψE⟩
  obtain ⟨x, hx, h⟩ := hE.ch s
  exact ⟨x, hx, by rw [hψE _ (by show |((s : ℝ) : ℂ).im| < η; simpa using hη0), h]⟩

/-- **all strips up to `(m/2 + 1) π/2`** -/
theorem lift_all {l : ℕ} (hl : 1 ≤ l) (hlm : 2 * l ≤ m + 2) : ∃ E, IsLift cs Q j ((l : ℝ) * (Real.pi / 2)) E := by
  induction l, hl using Nat.le_induction with
  | base => exact lift_one cs hjk hB hω P hm hM hp
  | succ l hl ih =>
    obtain ⟨E, hE⟩ := ih (by omega)
    obtain ⟨E', hE', -⟩ := lift_step cs hjk hB hω P hm hM hp hl (by omega) hE
    exact ⟨E', hE'⟩

end

end Two

end RK2M

end

section

open Topology Filter

namespace RK2E

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism)

open OBEDGE (tube re2c oCh prR)

open HREALM POLYM TUBEM TUBEK CELLM

open RK2M (St_open St_convex fe fe_cont IsLift)

open EVEN (IsQ IsCell Xr Kc CELLS Half r1 deg ep rc Cham LABELS Fc Cn)

/-- the strip `|Im ξ| < (m/2 + 1) π/2` -/
noncomputable def Sm (m : ℕ) : Set ℂ := RK2M.St (((m / 2 + 1 : ℕ) : ℝ) * (Real.pi / 2))

section Lin

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem ent_ext {f g : (B → ℂ) → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z) {z₀ : B → ℂ} (h : ∀ᶠ z in 𝓝 z₀, f z = g z) (z : B → ℂ) : f z = g z :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf z) (fun z _ => hg z) h) z

variable {p : B → (B → ℂ) → ℂ} {P : B → MvPolynomial B ℂ} {a : B → B → ℝ} {ω : B → B →₀ ℝ}

/-- the values of the polynomial map at the edges -/
theorem edge (D : PD cs χ m p P a) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p) (i k : B) : Fm P (cv (ω i)) k = if i = k then 1 else 0 := by
  have h1 : cv (ω i) ∈ closure (tube M) := by
    rw [CLBOUND.closure_tube cs χ hM]
    intro j
    have h2 : F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := hω i j
    rw [CLSOL.pr_cv, Complex.ofReal_re, h2]; split_ifs <;> norm_num
  show MvPolynomial.eval _ (P k) = _
  rw [D.cl k _ h1, hp.2]

theorem q_form (D : PD cs χ m p P a) (hm : 1 ≤ m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasism cs χ m ω p)
    {Q : (B → ℂ) → B → ℂ} (hQ : IsQ cs χ m Q) {z₀ : B → ℂ} (hz₀ : z₀ ∈ EVEN.Rg cs) (z : B → ℂ) : Q z = ∑ l, Fm P z l • Q (cv (ω l)) := by
  have h1 : (CLSOL.Jm (fun i z => MvPolynomial.eval z (P i)) z₀).det ≠ 0 := by
    obtain ⟨c, hc, h1⟩ := D.jac
    rw [h1]; exact mul_ne_zero hc (pow_ne_zero m (CLSOL.prodF_ne cs hz₀))
  have hsol : ∀ i, IsSolm cs χ m (fun z => Q z i) z₀ := fun i =>
    (hQ.sol z₀ hz₀ _).2 ⟨Pi.single i 1, Eventually.of_forall fun z => by simp [Pi.single_apply]⟩
  choose b hb using fun i => (POLYM.span_uniq cs hz₀ (fun j => D.sol j z₀ hz₀) h1 (hsol i)).exists
  have hQi : ∀ z i, Q z i = ∑ j, b i j * Fm P z j := fun z i =>
    ent_ext (f := fun z => Q z i) (g := fun z => ∑ j, b i j * Fm P z j) (fun z => analyticAt_pi_iff.1 (hQ.ana z) i)
      (fun z => Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.1 (Fm_an P z) j)) (hb i) z
  funext i
  rw [hQi, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, hQi (cv (ω l)) i, Finset.sum_eq_single l (fun k _ hk => by rw [edge D hM hω hp, if_neg hk.symm, mul_zero]) (fun h => absurd (Finset.mem_univ l) h), edge D hM hω hp, if_pos rfl, mul_one, mul_comm]

theorem wC_add (g : W) (z z' : B → ℂ) : EVEN.wC cs g (z + z') = EVEN.wC cs g z + EVEN.wC cs g z' := by
  unfold EVEN.wC; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]

theorem wC_cont (g : W) : Continuous (EVEN.wC cs g) := by unfold EVEN.wC; fun_prop

theorem wC_eq (w : W) (z : B → ℂ) : EVEN.wC cs w z = CLHREAL.wC cs w z := by
  unfold EVEN.wC CLHREAL.wC
  rw [ContinuousLinearMap.sum_apply]; rfl

theorem rg_act (g : W) {b : ℂ} (hb : b ≠ 0) {z : B → ℂ} (hz : z ∈ EVEN.Rg cs) : b • EVEN.wC cs g z ∈ EVEN.Rg cs := by
  rw [wC_eq]; exact Rg_smul cs (Rg_wC cs g hz) hb

theorem q_act {Q : (B → ℂ) → B → ℂ} (hQ : IsQ cs χ m Q) (g : W) (b : ℂ) (z : B → ℂ) : Q (b • EVEN.wC cs g z) = b ^ deg χ m • EVEN.wC cs g (Q z) := by
  rw [hQ.hom, hQ.equi]

theorem cham_smul {s : ℝ} (hs : 0 < s) {z : B → ℂ} (hz : z ∈ Cham M) : (s : ℂ) • z ∈ Cham M := by
  obtain ⟨v, rfl, hv⟩ := hz
  have e : (s : ℂ) • rc v = rc (s • v) := by funext i; simp [EVEN.rc]
  refine ⟨s • v, e, fun j => ?_⟩
  rw [← e, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos hs (hv j)

variable {j k : B} (hjk : j ≠ k) (hB : ∀ i : B, i = j ∨ i = k)

include hjk hB

/-- **THE STRIP.** Rank two. For each flat map `Q`, each `g` in `W` and each number `b ≠ 0` there is a continuous map `Y` on the strip `|Im ξ| < (m/2 + 1) π/2` with regular values over the curve
`Q(b g ω_j) + e^(2ξ) Q(b g ω_k)`; on the real line it is in the chamber `b g C`; and `e^(-2ξ/d) Y(ξ)` tends to `b g ω_k` far to the right. -/
theorem strip_ex (hm : 1 ≤ m) (he : Even m) (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω) {Q : (B → ℂ) → B → ℂ} (hQ : IsQ cs χ m Q) (g : W) {b : ℂ} (hb : b ≠ 0) :
    ∃ Y : ℂ → B → ℂ, (∀ ξ ∈ Sm m, ContinuousAt Y ξ ∧ Y ξ ∈ EVEN.Rg cs ∧
        Q (Y ξ) = Q (b • EVEN.wC cs g (cv (ω j))) + Complex.exp (2 * ξ) • Q (b • EVEN.wC cs g (cv (ω k)))) ∧
      (∀ s : ℝ, ∃ z ∈ Cham M, Y s = b • EVEN.wC cs g z) ∧
      ∀ U ∈ 𝓝 (b • EVEN.wC cs g (cv (ω k))), ∃ R : ℝ, ∀ ξ ∈ Sm m, R < ξ.re → Complex.exp (-(2 * ξ / ((deg χ m : ℕ) : ℂ))) • Y ξ ∈ U := by
  obtain ⟨p, q, E0⟩ := EBm.ex (cs := cs) hm hM χ hω
  have hp : IsEdgeBasism cs χ m ω p := ⟨E0.bv, E0.edge _ hω⟩
  obtain ⟨P, a, D⟩ := PD.ex cs hm he hM hω hp
  obtain ⟨E, hE⟩ := RK2M.lift_all cs hjk hB hω D hm hM hp (l := m / 2 + 1) (by omega) (by omega)
  have hη : 0 < ((m / 2 + 1 : ℕ) : ℝ) * (Real.pi / 2) := by positivity
  have h0S : (0 : ℂ) ∈ Sm m := by show |(0 : ℂ).im| < (((m / 2 + 1 : ℕ) : ℝ) * (Real.pi / 2)); simpa using hη
  have hd0 : ((deg χ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by unfold deg; omega)
  have hQE : ∀ ξ ∈ Sm m, Q (E ξ) = Complex.exp (-ξ) • Q (cv (ω j)) + Complex.exp ξ • Q (cv (ω k)) := fun ξ hξ => by
    rw [q_form D hm hM hω hp hQ (hE.sec 0 h0S).2.1 (E ξ), (hE.sec ξ hξ).2.2, Fintype.sum_eq_add j k hjk fun x hx => absurd (hB x) (by tauto)]
    unfold fe; rw [if_pos rfl, if_neg hjk.symm]
  refine ⟨fun ξ => (b * Complex.exp (ξ / ((deg χ m : ℕ) : ℂ))) • EVEN.wC cs g (E ξ), fun ξ hξ => ⟨?_, ?_, ?_⟩, fun s => ?_, fun U hU => ?_⟩
  · have h1 : ContinuousAt (fun ξ : ℂ => b * Complex.exp (ξ / ((deg χ m : ℕ) : ℂ))) ξ := by fun_prop
    exact h1.smul (ContinuousAt.comp (g := EVEN.wC cs g) (wC_cont g).continuousAt (hE.sec ξ hξ).1)
  · exact rg_act g (mul_ne_zero hb (Complex.exp_ne_zero _)) (hE.sec ξ hξ).2.1
  · rw [q_act hQ, q_act hQ, q_act hQ, hQE ξ hξ, wC_add, EVEN.wC_smul, EVEN.wC_smul, mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, smul_add, smul_smul, smul_smul, smul_smul]
    have e1 : b ^ deg χ m * Complex.exp ξ * Complex.exp (-ξ) = b ^ deg χ m := by rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have e2 : b ^ deg χ m * Complex.exp ξ * Complex.exp ξ = Complex.exp (2 * ξ) * b ^ deg χ m := by rw [mul_assoc, ← Complex.exp_add, two_mul, mul_comm]
    rw [e1, e2]
  · obtain ⟨x, hx, hxE⟩ := hE.ch s
    refine ⟨((Real.exp (s / ((deg χ m : ℕ) : ℝ)) : ℝ) : ℂ) • rc x, cham_smul (Real.exp_pos _) ⟨x, rfl, fun i => ?_⟩, ?_⟩
    · show 0 < (pr M (simpleRoot i) (re2c x)).re
      rw [OBEDGE.pr_re2c, Complex.ofReal_re]; exact hx i
    · show (b * Complex.exp (s / ((deg χ m : ℕ) : ℂ))) • EVEN.wC cs g (E s) = _
      rw [hxE, EVEN.wC_smul, smul_smul]; congr 2; push_cast; rfl
  · have hc : Continuous fun z : B → ℂ => b • EVEN.wC cs g z := (wC_cont g).const_smul b
    obtain ⟨R, hR⟩ := RK2M.asym_lim cs hjk hB hω D hm hM hp hη hE (hc.continuousAt.preimage_mem_nhds hU)
    refine ⟨R, fun ξ hξ h => ?_⟩
    have h1 := hR ξ hξ h
    simp only [Set.mem_preimage] at h1
    convert h1 using 1
    rw [EVEN.wC_smul, smul_smul, smul_smul]; congr 1
    rw [mul_comm b, mul_comm b, ← mul_assoc, ← Complex.exp_add]; congr 2
    show -(2 * ξ / ((deg χ m : ℕ) : ℂ)) + ξ / ((deg χ m : ℕ) : ℂ) = -(ξ / ((deg χ m : ℕ) : ℂ))
    ring

end Lin

end RK2E

end

section

open Topology Filter

namespace RK2E

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVEN (IsQ IsCell Xr Kc CELLS Half r1 deg ep rc Cham kj)

section Cells

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

theorem cell_eq {Z Z' : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hZ' : IsCell cs Q Z') {y : B → ℂ} (h1 : y ∈ Z) (h2 : y ∈ Z') : Z = Z' := by
  obtain ⟨z, -, rfl⟩ := hZ
  obtain ⟨z', -, rfl⟩ := hZ'
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

theorem lift_eq {T Y Z : Type} [TopologicalSpace T] [TopologicalSpace Y] [T2Space Y] {Q : Y → Z} {S : Set T} (hS : IsPreconnected S) {f g : T → Y} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hQ : ∀ t ∈ S, ∃ N ∈ 𝓝 (f t), Set.InjOn Q N) (h : ∀ t ∈ S, Q (f t) = Q (g t)) {t₀ : T} (h0 : t₀ ∈ S) (he : f t₀ = g t₀) : Set.EqOn f g S := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hf' := continuousOn_iff_continuous_domRestrict.1 hf
  have hg' := continuousOn_iff_continuous_domRestrict.1 hg
  have hc : IsClopen {t : S | f t = g t} := by
    refine ⟨isClosed_eq hf' hg', ?_⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ (e : f t = g t)
    obtain ⟨N, hN, hNi⟩ := hQ t ht
    have n1 : ∀ᶠ s : S in 𝓝 ⟨t, ht⟩, f s ∈ N := (hf'.tendsto ⟨t, ht⟩).eventually hN
    have n2 : ∀ᶠ s : S in 𝓝 ⟨t, ht⟩, g s ∈ N := (hg'.tendsto ⟨t, ht⟩).eventually (show N ∈ 𝓝 (g t) by rw [← e]; exact hN)
    filter_upwards [n1, n2] with s m1 m2
    exact hNi m1 m2 (h s s.2)
  have := hc.eq_univ ⟨⟨t₀, h0⟩, he⟩
  exact fun t ht => (this ▸ Set.mem_univ (⟨t, ht⟩ : S) : (⟨t, ht⟩ : S) ∈ {t : S | f t = g t})

theorem Q_inj (hQ : IsQ cs χ m Q) : ∀ z ∈ EVEN.Rg cs, ∃ N ∈ 𝓝 z, Set.InjOn Q N := fun z hz => by
  obtain ⟨e, he⟩ := (hQ.inv z).2 hz
  have h : HasStrictFDerivAt Q (e : (B → ℂ) →L[ℂ] B → ℂ) z := by rw [he]; exact (hQ.ana z).hasStrictFDerivAt
  exact ⟨_, (h.toOpenPartialHomeomorph Q).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph Q).injOn⟩

theorem half_uniq (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z Z₁ Z₂ : Set (B → ℂ)} (hZ : IsCell cs Q Z) (h₁ : IsCell cs Q Z₁) (h₂ : IsCell cs Q Z₂) {η y : B → ℝ}
    (H₁ : Half cs Q Z Z₁ η y) (H₂ : Half cs Q Z Z₂ η y) : Z₁ = Z₂ := by
  obtain ⟨a₁, L₁, h1, c1, p1⟩ := H₁
  obtain ⟨a₂, L₂, h2, c2, p2⟩ := H₂
  obtain ⟨-, -, -, -, inj, -⟩ := hC Z hZ
  let a := min a₁ a₂ / 2
  have ha : 0 < min a₁ a₂ := lt_min h1 h2
  have m1 : a ∈ Set.Ioo 0 a₁ := ⟨half_pos ha, (half_lt_self ha).trans_le (min_le_left _ _)⟩
  have m2 : a ∈ Set.Ioo 0 a₂ := ⟨half_pos ha, (half_lt_self ha).trans_le (min_le_right _ _)⟩
  obtain ⟨s1, t1, q1⟩ := p1 a m1
  obtain ⟨s2, t2, q2⟩ := p2 a m2
  have hpi : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have cc : Continuous fun θ : ℝ => (a, θ) := by fun_prop
  have k1 : ContinuousOn (fun θ => L₁ a θ) (Set.Icc 0 Real.pi) := c1.comp cc.continuousOn fun θ hθ => ⟨m1, hθ⟩
  have k2 : ContinuousOn (fun θ => L₂ a θ) (Set.Icc 0 Real.pi) := c2.comp cc.continuousOn fun θ hθ => ⟨m2, hθ⟩
  have h := lift_eq isPreconnected_Icc k1 k2 (fun θ hθ => Q_inj hQ _ (q1 θ hθ).1) (fun θ hθ => (q1 θ hθ).2.trans (q2 θ hθ).2.symm) hpi
    (inj s1 s2 ((q1 0 hpi).2.trans (q2 0 hpi).2.symm)) (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩)
  exact cell_eq h₁ h₂ t1 (by rw [show L₁ a Real.pi = L₂ a Real.pi from h]; exact t2)

/-- the point `s + i q π/2` -/
noncomputable def ln (q : ℤ) (s : ℝ) : ℂ := (s : ℂ) + ((q * (Real.pi / 2) : ℝ) : ℂ) * Complex.I

theorem ln_re (q : ℤ) (s : ℝ) : (ln q s).re = s := by simp [ln]

theorem ln_im (q : ℤ) (s : ℝ) : (ln q s).im = q * (Real.pi / 2) := by unfold ln; rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring

theorem mem_Sm {ξ : ℂ} (h : |ξ.im| ≤ (m / 2 : ℕ) * (Real.pi / 2)) : ξ ∈ Sm m := by
  show |ξ.im| < ((m / 2 + 1 : ℕ) : ℝ) * (Real.pi / 2)
  have := Real.pi_pos
  push_cast at h ⊢; nlinarith

theorem ln_mem {q : ℤ} (hq : |q| ≤ (m / 2 : ℕ)) (s : ℝ) : ln q s ∈ Sm m := by
  refine mem_Sm ?_
  rw [ln_im, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
  have h : ((|q| : ℤ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by have := (Int.cast_le (R := ℝ)).2 hq; rwa [Int.cast_natCast] at this
  rw [Int.cast_abs] at h
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem exp_ln (q : ℤ) (s : ℝ) : Complex.exp (2 * ln q s) = ((Real.exp (2 * s) * (-1 : ℝ) ^ q : ℝ) : ℂ) := by
  have h : 2 * ln q s = ((2 * s : ℝ) : ℂ) + (q : ℂ) * (Real.pi * Complex.I) := by unfold ln; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; push_cast; rfl

/-- the strip over the curve `η₀ + e^(2ξ) y₀` -/
structure StripD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (η₀ y₀ : B → ℝ) (Pk : B → ℂ) (Y : ℂ → B → ℂ) : Prop where
  val : ∀ ξ ∈ Sm m, ContinuousAt Y ξ ∧ Y ξ ∈ EVEN.Rg cs ∧ Q (Y ξ) = rc η₀ + Complex.exp (2 * ξ) • rc y₀
  lim : ∀ U ∈ 𝓝 Pk, ∃ R : ℝ, ∀ ξ ∈ Sm m, R < ξ.re → Complex.exp (-(2 * ξ / ((deg χ m : ℕ) : ℂ))) • Y ξ ∈ U

/-- the cell of the line `Im ξ = q π/2` -/
noncomputable def Zc (cs : CoxeterSystem M W) (Q : (B → ℂ) → B → ℂ) (Y : ℂ → B → ℂ) (q : ℤ) : Set (B → ℂ) := connectedComponentIn (Xr cs Q) (Y (ln q 0))

variable {η₀ y₀ : B → ℝ} {Pk : B → ℂ} {Y : ℂ → B → ℂ} (S : StripD cs χ m Q η₀ y₀ Pk Y)

include S

theorem ln_xr {q : ℤ} (hq : |q| ≤ (m / 2 : ℕ)) (s : ℝ) : Y (ln q s) ∈ Xr cs Q := by
  refine ⟨(S.val _ (ln_mem hq s)).2.1, fun i => ?_⟩
  rw [(S.val _ (ln_mem hq s)).2.2, exp_ln, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  show ((η₀ i : ℂ) + _ * (y₀ i : ℂ)).im = 0
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; exact Complex.ofReal_im _

theorem zc_cell {q : ℤ} (hq : |q| ≤ (m / 2 : ℕ)) : IsCell cs Q (Zc cs Q Y q) := ⟨_, ln_xr S hq 0, rfl⟩

theorem ln_in {q : ℤ} (hq : |q| ≤ (m / 2 : ℕ)) (s : ℝ) : Y (ln q s) ∈ Zc cs Q Y q := by
  have h1 : IsPreconnected ((fun s : ℝ => Y (ln q s)) '' Set.univ) := isPreconnected_univ.image _ fun s _ => by
    have h2 : Continuous fun s : ℝ => ln q s := by unfold ln; fun_prop
    exact (ContinuousAt.comp (g := Y) (f := fun s : ℝ => ln q s) (S.val _ (ln_mem hq s)).1 h2.continuousAt).continuousWithinAt
  refine h1.subset_connectedComponentIn ⟨0, trivial, rfl⟩ ?_ ⟨s, trivial, rfl⟩
  rintro _ ⟨s, -, rfl⟩; exact ln_xr S hq s

/-- the second weight, with its phase, is in the closure of the cell -/
theorem zc_clos (hQ : IsQ cs χ m Q) {q : ℤ} (hq : |q| ≤ (m / 2 : ℕ)) {τ : ℝ} (hτ : 0 < τ) : ((τ : ℂ) * Complex.exp (q * (Real.pi * Complex.I) / ((deg χ m : ℕ) : ℂ))) • Pk ∈ closure (Zc cs Q Y q) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  have hc : Continuous fun z : B → ℂ => ((τ : ℂ) * Complex.exp (q * (Real.pi * Complex.I) / ((deg χ m : ℕ) : ℂ))) • z := continuous_const_smul _
  obtain ⟨R, hR⟩ := S.lim _ (hc.continuousAt.preimage_mem_nhds hU)
  have h1 := hR (ln q (R + 1)) (ln_mem hq _) (by rw [ln_re]; linarith)
  simp only [Set.mem_preimage] at h1
  rw [smul_smul] at h1
  have h2 : (τ : ℂ) * Complex.exp (q * (Real.pi * Complex.I) / ((deg χ m : ℕ) : ℂ)) * Complex.exp (-(2 * ln q (R + 1) / ((deg χ m : ℕ) : ℂ))) = ((τ * Real.exp (-(2 * (R + 1) / ((deg χ m : ℕ) : ℝ))) : ℝ) : ℂ) := by
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    unfold ln; push_cast; ring
  rw [h2] at h1
  exact ⟨_, h1, EVEN.cell_smul hQ (zc_cell S hq) (mul_pos hτ (Real.exp_pos _)) (ln_in S hq _)⟩

/-- **the half turn from line to line** -/
theorem zc_half (hQ : IsQ cs χ m Q) {q : ℤ} (hq : |q| ≤ (m / 2 : ℕ)) (hq' : |q - 1| ≤ (m / 2 : ℕ)) {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) :
    Half cs Q (Zc cs Q Y q) (Zc cs Q Y (q - 1)) (β • η₀) ((κ * (-1 : ℝ) ^ q) • y₀) := by
  have hd : deg χ m ≠ 0 := by unfold deg; omega
  set r : ℝ := β ^ (((deg χ m : ℕ) : ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hβ _
  have hrd : r ^ deg χ m = β := Real.rpow_inv_natCast_pow hβ.le hd
  let pt : ℝ → ℝ → ℂ := fun a θ => ((1 / 2 * Real.log (a * κ / β) : ℝ) : ℂ) + (((q * Real.pi - θ) / 2 : ℝ) : ℂ) * Complex.I
  have him : ∀ a θ, (pt a θ).im = (q * Real.pi - θ) / 2 := fun a θ => by
    show (((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I).im = _
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]; ring
  have hmem : ∀ a, ∀ θ ∈ Set.Icc 0 Real.pi, pt a θ ∈ Sm m := fun a θ hθ => by
    refine mem_Sm ?_
    rw [him]
    have h1 : ((|q| : ℤ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by have := (Int.cast_le (R := ℝ)).2 hq; rwa [Int.cast_natCast] at this
    have h2 : ((|q - 1| : ℤ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by have := (Int.cast_le (R := ℝ)).2 hq'; rwa [Int.cast_natCast] at this
    rw [Int.cast_abs, abs_le] at h1 h2
    have := Real.pi_pos
    push_cast at h2
    rw [abs_le]
    constructor
    · nlinarith [hθ.1, hθ.2, h2.1]
    · nlinarith [hθ.1, hθ.2, h1.2]
  have e0 : ∀ a, pt a 0 = ln q (1 / 2 * Real.log (a * κ / β)) := fun a => by simp only [pt, ln]; congr 3; ring
  have e1 : ∀ a, pt a Real.pi = ln (q - 1) (1 / 2 * Real.log (a * κ / β)) := fun a => by simp only [pt, ln]; congr 3; push_cast; ring
  refine ⟨1, fun a θ => (r : ℂ) • Y (pt a θ), one_pos, ?_, fun a ha => ⟨?_, ?_, fun θ hθ => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨a, θ⟩ ⟨ha, hθ⟩
    have h1 : ContinuousAt (fun p : ℝ × ℝ => pt p.1 p.2) (a, θ) := by
      have h2 : a * κ / β ≠ 0 := by have := ha.1; positivity
      have h3 : ContinuousAt (fun p : ℝ × ℝ => Real.log (p.1 * κ / β)) (a, θ) := ContinuousAt.log (by fun_prop) h2
      simp only [pt]; fun_prop
    exact ((ContinuousAt.comp (g := Y) (f := fun p : ℝ × ℝ => pt p.1 p.2) (S.val _ (hmem a θ hθ)).1 h1).const_smul (r : ℂ)).continuousWithinAt
  · show (r : ℂ) • Y (pt a 0) ∈ _
    rw [e0]; exact EVEN.cell_smul hQ (zc_cell S hq) hr0 (ln_in S hq _)
  · show (r : ℂ) • Y (pt a Real.pi) ∈ _
    rw [e1]; exact EVEN.cell_smul hQ (zc_cell S hq') hr0 (ln_in S hq' _)
  · exact CELLM.Rg_smul cs (S.val _ (hmem a θ hθ)).2.1 (by exact_mod_cast hr0.ne')
  · have ha0 := ha.1
    have hx : 0 < a * κ / β := by positivity
    have h1 : Complex.exp (2 * pt a θ) = ((a * κ / β * (-1 : ℝ) ^ q : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I)) := by
      have h2 : 2 * pt a θ = ((Real.log (a * κ / β) : ℝ) : ℂ) + (q : ℂ) * (Real.pi * Complex.I) + -(θ * Complex.I) := by simp only [pt]; push_cast; ring
      rw [h2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hx]; push_cast; rfl
    show Q ((r : ℂ) • Y (pt a θ)) = _
    rw [EVEN.q_smul hQ, hrd, (S.val _ (hmem a θ hθ)).2.2, h1]
    funext i
    simp only [EVEN.rc, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    push_cast; field_simp

/-- **THE CHAIN.** If the cells `Λ 0, ..., Λ m` are joined by half turns at the ray of `η₀` in the directions `± y₀`, and the middle one is the cell of the real line, then all of them are the cells of the lines -/
theorem chain (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (he : Even m) (Λ : ℕ → Set (B → ℂ)) (h0 : ∀ k ≤ m, IsCell cs Q (Λ k)) (hmid : Λ (m / 2) = Zc cs Q Y 0)
    (hh : ∀ k, k + 1 ≤ m → ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ Half cs Q (Λ (k + 1)) (Λ k) (β • η₀) ((κ * (-1 : ℝ) ^ ((k : ℤ) + 1 - (m / 2 : ℕ))) • y₀)) :
    ∀ k ≤ m, Λ k = Zc cs Q Y ((k : ℤ) - (m / 2 : ℕ)) := by
  have hm2 : m / 2 + m / 2 = m := by obtain ⟨p, hp⟩ := he; omega
  have down : ∀ i, i ≤ m / 2 → Λ (m / 2 - i) = Zc cs Q Y (-(i : ℤ)) := by
    intro i
    induction i with
    | zero => intro _; simpa using hmid
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨β, κ, hβ, hκ, H⟩ := hh (m / 2 - (i + 1)) (by omega)
      have e1 : m / 2 - (i + 1) + 1 = m / 2 - i := by omega
      have e2 : ((m / 2 - (i + 1) : ℕ) : ℤ) + 1 - (m / 2 : ℕ) = -(i : ℤ) := by omega
      rw [e1, e2] at H
      have b1 : |-(i : ℤ)| ≤ (m / 2 : ℕ) := by rw [abs_neg, Nat.abs_cast]; omega
      have b2 : |-(i : ℤ) - 1| ≤ (m / 2 : ℕ) := by rw [abs_le]; omega
      have H' := zc_half S hQ b1 b2 hβ hκ
      rw [h1] at H
      have := half_uniq hQ hC (zc_cell S b1) (h0 _ (by omega)) (zc_cell S b2) H H'
      rw [this]; congr 1; push_cast; ring
  have upw : ∀ i, i ≤ m / 2 → Λ (m / 2 + i) = Zc cs Q Y (i : ℤ) := by
    intro i
    induction i with
    | zero => intro _; simpa using hmid
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨β, κ, hβ, hκ, H⟩ := hh (m / 2 + i) (by omega)
      have e2 : ((m / 2 + i : ℕ) : ℤ) + 1 - (m / 2 : ℕ) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e2, h1] at H
      have b1 : |((i + 1 : ℕ) : ℤ)| ≤ (m / 2 : ℕ) := by rw [Nat.abs_cast]; omega
      have b2 : |((i + 1 : ℕ) : ℤ) - 1| ≤ (m / 2 : ℕ) := by rw [abs_le]; omega
      have b3 : |(i : ℤ)| ≤ (m / 2 : ℕ) := by rw [Nat.abs_cast]; omega
      have H' := zc_half S hQ b1 b2 hβ hκ
      have e3 : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
      rw [e3] at H'
      have := half_uniq hQ hC (EVEN.cell_kj hQ (zc_cell S b3)) (EVEN.cell_kj hQ (h0 (m / 2 + (i + 1)) (by omega))) (EVEN.cell_kj hQ (zc_cell S b1)) (EVEN.half_back hQ H) (EVEN.half_back hQ H')
      exact Set.image_injective.2 (kj B).injective this
  intro k hk
  rcases le_total k (m / 2) with h | h
  · have := down (m / 2 - k) (by omega)
    rw [show m / 2 - (m / 2 - k) = k by omega] at this
    rw [this]; congr 1; omega
  · have := upw (k - m / 2) (by omega)
    rw [show m / 2 + (k - m / 2) = k by omega] at this
    rw [this]; congr 1; omega

end Cells

end RK2E

end

section

open Topology Filter

namespace RK2E

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open EVEN (Far mx Mx)

section Two

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the place at the time `s - 1 - k h` -/
noncomputable def xk (χ : Bicolouring cs) (st : B → B) (s : ℤ) (l : B) (k : ℕ) : ℤ × B := (dn χ st)^[k] (s - 1, l)

variable {s : ℤ} {o l : B} (ho : IsPl χ (s, o)) (hl : ¬ IsPl χ (s, l)) (hB : ∀ i : B, i = o ∨ i = l)

include hM hst hl in
theorem xk_pl (k : ℕ) : IsPl χ (xk χ st s l k) := (TUBE.dn_it hM χ hst k (s - 1, l)).2.1 ((EVEN.pls_or χ s l).resolve_left hl)

include hM hst in
theorem xk_fst (k : ℕ) : (xk χ st s l k).1 = s - 1 - (k : ℤ) * χ.order := (TUBE.dn_it hM χ hst k (s - 1, l)).1

theorem xk_succ (k : ℕ) : xk χ st s l (k + 1) = dn χ st (xk χ st s l k) := Function.iterate_succ_apply' _ _ _

include hM hst in
theorem xk_lv (k : ℕ) : lv χ (xk χ st s l k) = (-1 : ℝ) ^ k • lv χ (s - 1, l) := by
  induction k with
  | zero => simp [xk]
  | succ k ih => rw [xk_succ, lv_dn hM χ hst, ih, pow_succ]; simp

include ho in
theorem mx_o (r : B → ℕ) : mx χ st s r o = (s, o) := by unfold EVEN.mx; exact if_pos ho

include hl in
theorem mx_l (r : B → ℕ) : mx χ st s r l = xk χ st s l (r l) := by unfold EVEN.mx; exact if_neg hl

include hM hst ho hl hB in
theorem far_mem (k : ℕ) (x : ℤ × B) : x ∈ Far χ st m s k ↔ SL χ st m (s, o) x ∨ SL χ st m (xk χ st s l k) x := by
  rw [EVEN.far_eq hM χ hst]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rcases hB i with rfl | rfl
    · rw [mx_o χ ho] at h; exact Or.inl h
    · rw [mx_l χ hl] at h; exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ o), by rw [mx_o χ ho]; exact h⟩
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ l), by rw [mx_l χ hl]; exact h⟩

include hM hst hm in
theorem far_cl {k : ℕ} (hk : k ≤ m) : IsCl χ st m (Far χ st m s k) := by rw [EVEN.far_eq hM χ hst]; exact EVEN.mx_cl hM χ hm hst s fun _ => hk

theorem kh_le {k : ℕ} (hk : k ≤ m) : (0 : ℤ) ≤ (k : ℤ) * χ.order ∧ (k : ℤ) * χ.order ≤ (m : ℤ) * χ.order :=
  ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)⟩

include hM hst ho hl hB in
/-- the places of the cluster in a window that holds the time `s` and the time `s - 1 - k h` -/
theorem wn_far {k : ℕ} (hk : k ≤ m) {s' : ℤ} (h1 : s - 1 - (m : ℤ) * χ.order ≤ s') (h2 : s' ≤ s - 1 - (k : ℤ) * χ.order) (x : ℤ × B) :
    x ∈ Wn χ m (Far χ st m s k) s' ↔ x = (s, o) ∨ x = xk χ st s l k := by
  have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
  obtain ⟨k1, k2⟩ := kh_le χ hk
  have w1 : s' ≤ ((s, o) : ℤ × B).1 ∧ ((s, o) : ℤ × B).1 ≤ s' + LL - 1 := by dsimp only; omega
  have w2 : s' ≤ (xk χ st s l k).1 ∧ (xk χ st s l k).1 ≤ s' + LL - 1 := by rw [xk_fst hM χ hst]; omega
  rw [mem_Wn, far_mem hM χ hst ho hl hB]
  constructor
  · rintro ⟨h | h, h3⟩
    · exact Or.inl (win_ne hM χ w1 h3 h).symm
    · exact Or.inr (win_ne hM χ w2 h3 h).symm
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (SL_refl χ _), w1⟩
    · exact ⟨Or.inr (SL_refl χ _), w2⟩

include hM hst ho hl hB in
theorem mem_fac {k : ℕ} (hk : k ≤ m) (g : W) {s' : ℤ} (h1 : s - 1 - (m : ℤ) * χ.order ≤ s') (h2 : s' ≤ s - 1 - (k : ℤ) * χ.order) (v : Vx B) :
    v ∈ fac χ st m (Far χ st m s k) g s' ↔ v = cl χ st m (s, o) (ρ cs g (lv χ (s, o))) ∨ v = cl χ st m (xk χ st s l k) (ρ cs g (lv χ (xk χ st s l k))) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (wn_far hM χ hst ho hl hB hk h1 h2 x).1 hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, (wn_far hM χ hst ho hl hB hk h1 h2 _).2 (Or.inl rfl), rfl⟩
    · exact ⟨_, (wn_far hM χ hst ho hl hB hk h1 h2 _).2 (Or.inr rfl), rfl⟩

include hM hst hm ho hl hB in
/-- **the next flip around the label `(s, o)`** -/
theorem nxt_far {k : ℕ} (hk : k + 1 ≤ m) : Add χ st m (Rem χ st m (Far χ st m s (k + 1)) (xk χ st s l (k + 1))) (xk χ st s l k) = Far χ st m s k ∧
    Nxt χ st m (Rem χ st m (Far χ st m s (k + 1)) (xk χ st s l (k + 1))) (xk χ st s l (k + 1)) (xk χ st s l k) := by
  have hh := PERC.two_h hM χ
  have f1 := xk_fst (l := l) (s := s) hM χ hst k
  have f2 := xk_fst (l := l) (s := s) hM χ hst (k + 1)
  have key := EVEN.img_flip hM χ hm hst (EVEN.mx_inj hM χ hst s fun _ => k + 1) (EVEN.mx_inj hM χ hst s fun _ => k) (EVEN.mx_cmp hM χ hm hst s fun _ => hk) (EVEN.mx_cmp hM χ hm hst s fun _ => by omega) (j := l)
    (fun i hi => by rw [(hB i).resolve_right hi, mx_o χ ho, mx_o χ ho]) (by rw [mx_l χ hl, mx_l χ hl, f1, f2]; push_cast; nlinarith) (by rw [mx_l χ hl, mx_l χ hl, f1, f2]; push_cast; linarith) (by
      have h8 := e1 hM χ (x := xk χ st s l k) (y := xk χ st s l k) rfl
      rw [if_pos rfl] at h8
      rw [mx_l χ hl, mx_l χ hl, xk_succ]; unfold bk at h8 ⊢
      rw [dv_dn hM χ hst, map_neg, LinearMap.neg_apply, h8]; norm_num)
  rw [mx_l χ hl, mx_l χ hl] at key
  rw [EVEN.far_eq hM χ hst, EVEN.far_eq hM χ hst]; exact key

include hM hst hm ho hl hB in
theorem wallC_far {k : ℕ} (hk : k + 1 ≤ m) : WallC χ st m (Far χ st m s (k + 1)) (Far χ st m s k) (xk χ st s l (k + 1)) (xk χ st s l k) (fun _ => 0) where
  clu := far_cl hM χ hm hst hk
  mem := (far_mem hM χ hst ho hl hB _ _).2 (Or.inr (SL_refl χ _))
  nx := (nxt_far hM χ hm hst ho hl hB hk).2
  eq := (nxt_far hM χ hm hst ho hl hB hk).1.symm
  nn := fun _ _ => le_rfl
  sh := fun _ _ => rfl
  bt := fun _ _ h => absurd rfl h
  dr := by rw [xk_succ, dv_dn hM χ hst]; simp
  lr := by rw [xk_succ, lv_dn hM χ hst]; simp

include hM hst hm ho hl hB in
/-- **the next facet around the vertex** `[(s, o); g l]`: the coefficient is `0` -/
theorem wallF_far {k : ℕ} (hk : k + 1 ≤ m) (g : W) :
    WallF χ st m (fac χ st m (Far χ st m s (k + 1)) g (s - 1 - (m : ℤ) * χ.order)) (fac χ st m (Far χ st m s k) g (s - 1 - (m : ℤ) * χ.order))
      (cl χ st m (xk χ st s l (k + 1)) (ρ cs g (lv χ (xk χ st s l (k + 1))))) (cl χ st m (xk χ st s l k) (ρ cs g (lv χ (xk χ st s l k)))) (fun _ => 0) := by
  have f2 := xk_fst (l := l) (s := s) hM χ hst (k + 1)
  have h1 := kh_le χ hk
  have h2 := kh_le χ (show k ≤ m by omega)
  have h3 : (k : ℤ) * χ.order ≤ ((k + 1 : ℕ) : ℤ) * χ.order := by push_cast; nlinarith [PERC.two_h hM χ]
  refine ⟨_, _, _, _, _, g, wallC_far hM χ hm hst ho hl hB hk, ?_, ?_, rfl, rfl, fun _ _ => rfl⟩
  · ext v; rw [mem_fac hM χ hst ho hl hB hk g le_rfl (by omega), mem_fac hM χ hst ho hl hB hk g (by rw [f2]; omega) (by rw [f2])]
  · ext v; rw [mem_fac hM χ hst ho hl hB (by omega) g le_rfl (by omega), mem_fac hM χ hst ho hl hB (by omega) g (by rw [f2]; omega) (by rw [f2]; omega)]

include hM hst hm ho hl hB in
theorem enu_far {k : ℕ} (hk : k ≤ m) : Enu χ st m (Far χ st m s k) (mx χ st s fun _ => k) := by
  have h0 := (Cmp_def χ).1 (EVEN.mx_cmp hM χ hm hst s fun _ => hk)
  have h1 : ∀ i, mx χ st s (fun _ => k) i ∈ Far χ st m s k := fun i => by
    rw [far_mem hM χ hst ho hl hB]
    rcases hB i with rfl | rfl
    · rw [mx_o χ ho]; exact Or.inl (SL_refl χ _)
    · rw [mx_l χ hl]; exact Or.inr (SL_refl χ _)
  refine ⟨h1, fun a ha => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, SL χ st m (mx χ st s (fun _ => k) i) a := by
    rcases (far_mem hM χ hst ho hl hB k a).1 ha with h | h
    · exact ⟨o, by rw [mx_o χ ho]; exact h⟩
    · exact ⟨l, by rw [mx_l χ hl]; exact h⟩
  refine ⟨i, hi, fun i' hi' => EVEN.mx_inj hM χ hst s (fun _ => k) ?_⟩
  dsimp only at hi'
  exact win_ne hM χ (h0.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i'))).2 (h0.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2 (SL_trans hM χ hst hi' (SL_symm hM χ hst hi))

include hM hst hm ho hl hB in
/-- **the clusters with the label `(s, o)`** in rank two -/
theorem cl_far {C : Set (ℤ × B)} (hC : IsCl χ st m C) (ha : (s, o) ∈ C) : ∃ k ≤ m, C = Far χ st m s k := by
  have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
  have hh := PERC.two_h hM χ
  have hol : o ≠ l := fun e => hl (e ▸ ho)
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hC
  obtain ⟨i₀, h0, h0u⟩ := hx.2 _ ha
  obtain ⟨i₁, h1⟩ : ∃ i₁, i₁ ≠ i₀ := by
    rcases hB i₀ with rfl | rfl
    · exact ⟨l, hol.symm⟩
    · exact ⟨o, hol⟩
  have hB' : ∀ i, i = i₀ ∨ i = i₁ := fun i => by
    rcases hB i with rfl | rfl <;> rcases hB i₀ with e0 | e0 <;> rcases hB i₁ with e1 | e1 <;> simp_all
  set b := lif χ st m (s - 1 - (m : ℤ) * χ.order) (x i₁) with hb
  have b1 : SL χ st m (x i₁) b := lif_SL χ _ _
  have b2 := lif_win hM χ (st := st) (m := m) (s - 1 - (m : ℤ) * χ.order) (x i₁)
  have b3 : b ∈ C := by obtain ⟨k, hk⟩ := b1; rw [hk]; exact hC.1.sh _ (hx.1 i₁) k
  have b4 : b ≠ (s, o) := fun e => h1 (h0u i₁ (e ▸ b1))
  have b5 := hC.1.pl b b3
  have b6 : b.1 ≠ s := fun e => by
    have e2 : b = (s, b.2) := Prod.ext e rfl
    rcases hB b.2 with h | h
    · exact b4 (by rw [e2, h])
    · rw [e2, h] at b5; exact hl b5
  have hCb : ∀ y, y ∈ C ↔ SL χ st m (s, o) y ∨ SL χ st m b y := fun y => by
    constructor
    · intro hy
      obtain ⟨i, hi, -⟩ := hx.2 y hy
      rcases hB' i with rfl | rfl
      · exact Or.inl (SL_trans hM χ hst (SL_symm hM χ hst h0) hi)
      · exact Or.inr (SL_trans hM χ hst (SL_symm hM χ hst b1) hi)
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact hC.1.sh _ ha k
      · exact hC.1.sh _ b3 k
  obtain ⟨k, hk, k1, k2⟩ : ∃ k : ℕ, k + 1 ≤ m ∧ s - 1 - ((k + 1 : ℕ) : ℤ) * χ.order ≤ b.1 ∧ b.1 ≤ s - 1 - (k : ℤ) * χ.order := by
    have t0 : b.1 ≤ s - 1 := by have := b2.2; rw [← hb] at this; omega
    have t1 : s - 1 - (m : ℤ) * χ.order ≤ b.1 := b2.1
    have key : ∀ K : ℕ, 1 ≤ K → s - 1 - (K : ℤ) * χ.order ≤ b.1 → ∃ k : ℕ, k + 1 ≤ K ∧ s - 1 - ((k + 1 : ℕ) : ℤ) * χ.order ≤ b.1 ∧ b.1 ≤ s - 1 - (k : ℤ) * χ.order := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base => intro h; exact ⟨0, le_rfl, h, by simpa using t0⟩
      | succ K hK ih =>
        intro h
        rcases le_total (s - 1 - (K : ℤ) * χ.order) b.1 with h2 | h2
        · obtain ⟨k, q1, q2⟩ := ih h2; exact ⟨k, by omega, q2⟩
        · exact ⟨K, le_rfl, h, h2⟩
    exact key m hm t1
  obtain ⟨n1, n2⟩ := nxt_far hM χ hm hst ho hl hB hk
  have hN : ∀ y, y ∈ Rem χ st m (Far χ st m s (k + 1)) (xk χ st s l (k + 1)) ↔ SL χ st m (s, o) y := fun y => by
    have n3 : ¬ SL χ st m (xk χ st s l (k + 1)) (s, o) := fun h => by
      have q1 := kh_le χ hk
      have := win_ne hM χ (s := s - 1 - (m : ℤ) * χ.order) (by rw [xk_fst hM χ hst]; omega) (by dsimp only; omega) h
      have := congrArg Prod.fst this
      rw [xk_fst hM χ hst] at this; dsimp only at this; omega
    show y ∈ Far χ st m s (k + 1) ∧ ¬ SL χ st m (xk χ st s l (k + 1)) y ↔ _
    rw [far_mem hM χ hst ho hl hB]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · exact fun h => ⟨Or.inl h, fun h' => n3 (SL_trans hM χ hst h' (SL_symm hM χ hst h))⟩
  have hadd : Add χ st m (Rem χ st m (Far χ st m s (k + 1)) (xk χ st s l (k + 1))) b = C := by
    ext y; rw [hCb]
    show y ∈ Rem χ st m (Far χ st m s (k + 1)) (xk χ st s l (k + 1)) ∨ SL χ st m b y ↔ _
    rw [hN]
  have g := n2.gap b b5 (by rw [hadd]; exact hC) (by rw [xk_fst hM χ hst]; exact k1) (by rw [xk_fst hM χ hst]; exact k2)
  rcases g with g | g
  · refine ⟨k + 1, hk, ?_⟩
    ext y; rw [hCb, far_mem hM χ hst ho hl hB, g]
  · refine ⟨k, by omega, ?_⟩
    ext y; rw [hCb, far_mem hM χ hst ho hl hB, g]

end Two

end RK2E

end

section

open Topology Filter

namespace RK2E

section Plane

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- a point of the closure that is not in the open convex cone has a supporting line -/
theorem supp (ho : IsOpen K) (hc : Convex ℝ K) (hs : ∀ r : ℝ, 0 < r → ∀ v ∈ K, r • v ∈ K) {y : E} (hy : y ∈ closure K) (hn : y ∉ K) :
    ∃ f : E →L[ℝ] ℝ, f y = 0 ∧ (∀ a ∈ K, f a < 0) ∧ ∀ a ∈ closure K, f a ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc ho hn
  have h1 : ∀ a ∈ K, f a ≤ 0 := fun a ha => by
    by_contra h
    push Not at h
    have h2 := hf _ (hs ((|f y| + 1) / f a) (by positivity) a ha)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h.ne'] at h2
    linarith [le_abs_self (f y)]
  have h3 : ∀ a ∈ closure K, f a ≤ 0 := fun a ha => closure_minimal (s := K) (t := {a | f a ≤ 0}) h1 (isClosed_le f.continuous continuous_const) ha
  have h4 : 0 ≤ f y := by
    obtain ⟨a, ha⟩ : K.Nonempty := closure_nonempty_iff.1 ⟨y, hy⟩
    by_contra h
    push Not at h
    have h5 := hf a ha
    have h6 : f a < 0 := h5.trans h
    have h7 := hf _ (hs (f y / f a / 2) (by have := div_pos_of_neg_of_neg h h6; positivity) a ha)
    rw [map_smul, smul_eq_mul, div_div, div_mul_eq_mul_div, div_lt_iff_of_neg (by linarith)] at h7
    nlinarith
  have h5 := le_antisymm (h3 y hy) h4
  exact ⟨f, h5, fun a ha => h5 ▸ hf a ha, h3⟩

/-- **at most two rays**: in a plane, an open convex cone has at most two rays in its frontier -/
theorem two_rays (ho : IsOpen K) (hc : Convex ℝ K) (hs : ∀ r : ℝ, 0 < r → ∀ v ∈ K, r • v ∈ K) {y₁ y₂ y₃ : E} (h1 : y₁ ∈ closure K) (h2 : y₂ ∈ closure K) (h3 : y₃ ∈ closure K)
    (n1 : y₁ ∉ K) (n2 : y₂ ∉ K) (n3 : y₃ ∉ K) (s1 : ∀ w : E, ∃ c c' : ℝ, w = c • y₁ + c' • y₂) (s2 : ∀ w : E, ∃ c c' : ℝ, w = c • y₂ + c' • y₃) : ∃ β : ℝ, 0 < β ∧ y₃ = β • y₁ := by
  obtain ⟨a, ha⟩ : K.Nonempty := closure_nonempty_iff.1 ⟨y₁, h1⟩
  obtain ⟨f₁, a1, b1, c1⟩ := supp ho hc hs h1 n1
  obtain ⟨f₂, a2, b2, c2⟩ := supp ho hc hs h2 n2
  obtain ⟨f₃, a3, b3, c3⟩ := supp ho hc hs h3 n3
  have q1 : f₂ y₁ < 0 := lt_of_le_of_ne (c2 _ h1) fun h => by
    obtain ⟨c, c', e⟩ := s1 a
    have := b2 a ha; rw [e, map_add, map_smul, map_smul, h, a2] at this; simp at this
  have q3 : f₂ y₃ < 0 := lt_of_le_of_ne (c2 _ h3) fun h => by
    obtain ⟨c, c', e⟩ := s2 a
    have := b2 a ha; rw [e, map_add, map_smul, map_smul, h, a2] at this; simp at this
  have q2 : f₁ y₂ < 0 := lt_of_le_of_ne (c1 _ h2) fun h => by
    obtain ⟨c, c', e⟩ := s1 a
    have := b1 a ha; rw [e, map_add, map_smul, map_smul, h, a1] at this; simp at this
  have q4 : f₃ y₂ < 0 := lt_of_le_of_ne (c3 _ h2) fun h => by
    obtain ⟨c, c', e⟩ := s2 a
    have := b3 a ha; rw [e, map_add, map_smul, map_smul, h, a3] at this; simp at this
  obtain ⟨α, β, e⟩ := s1 y₃
  have r1 : f₂ y₃ = α * f₂ y₁ := by rw [e, map_add, map_smul, map_smul, a2]; simp
  have r2 : f₁ y₃ = β * f₁ y₂ := by rw [e, map_add, map_smul, map_smul, a1]; simp
  have r3 : α * f₃ y₁ + β * f₃ y₂ = 0 := by have h := a3; rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h; exact h
  have hα : 0 < α := by
    by_contra h; push Not at h
    have := mul_nonneg_of_nonpos_of_nonpos h q1.le; rw [← r1] at this; linarith
  have hβ : 0 ≤ β := by
    by_contra h; push Not at h
    have := mul_pos_of_neg_of_neg h q2; rw [← r2] at this; linarith [c1 _ h3]
  have hβ' : β ≤ 0 := by
    by_contra h; push Not at h
    have g1 := mul_neg_of_pos_of_neg h q4
    have g2 := mul_nonpos_of_nonneg_of_nonpos hα.le (c3 _ h1)
    linarith
  exact ⟨α, hα, by rw [e, le_antisymm hβ' hβ]; simp⟩

end Plane

section Cham

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open EVEN (IsQ IsCell Xr Kc CELLS Half r1 deg ep rc Cham)

open HREALM POLYM TUBEM TUBEK CELLM

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable {o l : B} (hol : o ≠ l) (hB : ∀ i : B, i = o ∨ i = l)

theorem act_inv (g : W) {b : ℂ} (hb : b ≠ 0) (z : B → ℂ) : b⁻¹ • EVEN.wC cs g⁻¹ (b • EVEN.wC cs g z) = z := by
  rw [EVEN.wC_smul, smul_smul, inv_mul_cancel₀ hb, one_smul, wC_eq, wC_eq, ← CLHREAL.wC_mul, inv_mul_cancel, CLHREAL.wC_one]

theorem act_inv' (g : W) {b : ℂ} (hb : b ≠ 0) (z : B → ℂ) : b • EVEN.wC cs g (b⁻¹ • EVEN.wC cs g⁻¹ z) = z := by
  rw [EVEN.wC_smul, smul_smul, mul_inv_cancel₀ hb, one_smul, wC_eq, wC_eq, ← CLHREAL.wC_mul, mul_inv_cancel, CLHREAL.wC_one]

theorem rg_back (g : W) {b : ℂ} (hb : b ≠ 0) {z : B → ℂ} (h : b • EVEN.wC cs g z ∈ EVEN.Rg cs) : z ∈ EVEN.Rg cs := by
  have := rg_act (cs := cs) g⁻¹ (inv_ne_zero hb) h
  rwa [act_inv g hb] at this

/-- a fundamental weight is on a mirror, in rank at least two -/
theorem om_nreg {i j : B} (hij : i ≠ j) : cv (TWM.fundW M j) ∉ EVEN.Rg cs := fun h => by
  have h1 := (Rg_iff cs).1 h (simpleRoot i) (CLHREAL.simple_PR cs i)
  rw [CLSOL.pr_cv, EVEN.gf_om (cs := cs), if_neg hij] at h1; simp at h1

include hol hB in
theorem r1_nreg (x : ℤ × B) (g : W) : r1 cs χ m (cl χ st m x (ρ cs g (lv χ x))) ∉ EVEN.Rg cs := by
  rw [EVEN.r1_cl]
  intro h
  unfold lv at h
  rw [← EVEN.wC_cv] at h
  have h1 := rg_back _ (Complex.exp_ne_zero _) h
  rw [← EVEN.wC_cv, ← one_smul ℂ (EVEN.wC cs _ _)] at h1
  have h2 := rg_back _ one_ne_zero h1
  rcases hB x.2 with e | e
  · exact om_nreg (cs := cs) (i := l) (j := x.2) (by rw [e]; exact hol.symm) h2
  · exact om_nreg (cs := cs) (i := o) (j := x.2) (by rw [e]; exact hol) h2

theorem cham_clos {z : B → ℂ} (hz : z ∈ closure (Cham M)) (j : B) : (pr M (simpleRoot j) z).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) z).re := by
  have hc : IsClosed {z : B → ℂ | (pr M (simpleRoot j) z).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) z).re} :=
    (isClosed_eq (Complex.continuous_im.comp (pr M (simpleRoot j)).continuous) continuous_const).inter (isClosed_le continuous_const (Complex.continuous_re.comp (pr M (simpleRoot j)).continuous))
  refine closure_minimal ?_ hc hz
  rintro _ ⟨v, rfl, hv⟩
  refine ⟨?_, (hv j).le⟩
  show (pr M (simpleRoot j) (OBEDGE.re2c v)).im = 0
  rw [OBEDGE.pr_re2c]; exact Complex.ofReal_im _

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

include hol hB hω in
/-- **a mirror point of a closed chamber in rank two** is a positive multiple of a weight -/
theorem cham_vertex (hK : Cham M ⊆ EVEN.Rg cs) (g : W) {b : ℂ} (hb : b ≠ 0) {p : B → ℂ} (hp : p ∈ closure ((fun z => b • EVEN.wC cs g z) '' Cham M)) (hn : p ∉ EVEN.Rg cs) (h0 : p ≠ 0) :
    ∃ (i : B) (τ : ℝ), 0 < τ ∧ p = (τ : ℂ) • (b • EVEN.wC cs g (cv (ω i))) := by
  obtain ⟨z, hz⟩ : ∃ z, z = b⁻¹ • EVEN.wC cs g⁻¹ p := ⟨_, rfl⟩
  have hpz : p = b • EVEN.wC cs g z := by rw [hz]; exact (act_inv' g hb p).symm
  have hzc : z ∈ closure (Cham M) := by
    have hc : Continuous fun z : B → ℂ => b⁻¹ • EVEN.wC cs g⁻¹ z := by have := (wC_cont (cs := cs) g⁻¹).const_smul b⁻¹; exact this
    rw [hz]
    refine map_mem_closure (f := fun z : B → ℂ => b⁻¹ • EVEN.wC cs g⁻¹ z) hc hp ?_
    rintro _ ⟨y, hy, rfl⟩
    show b⁻¹ • EVEN.wC cs g⁻¹ (b • EVEN.wC cs g y) ∈ _
    rw [act_inv g hb]; exact hy
  have hr : ∀ j, pr M (simpleRoot j) z = (((pr M (simpleRoot j) z).re : ℝ) : ℂ) := fun j => Complex.ext rfl (by rw [(cham_clos hzc j).1, Complex.ofReal_im])
  have hpr : ∀ i j, pr M (simpleRoot i) (cv (ω j)) = if i = j then 1 else 0 := fun i j => by
    have h2 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = if i = j then 1 else 0 := hω j i
    rw [CLSOL.pr_cv, h2]; split_ifs <;> simp
  have hsum : z = (((pr M (simpleRoot o) z).re : ℝ) : ℂ) • cv (ω o) + (((pr M (simpleRoot l) z).re : ℝ) : ℂ) • cv (ω l) := by
    refine RK2M.pr_ext cs fun i => ?_
    rw [map_add, map_smul, map_smul, hpr, hpr]
    rcases hB i with rfl | rfl
    · rw [if_pos rfl, if_neg hol, ← hr i]; simp
    · rw [if_pos rfl, if_neg hol.symm, ← hr i]; simp
  have h1 := (cham_clos hzc o).2
  have h2 := (cham_clos hzc l).2
  rcases h1.eq_or_lt with h1 | h1
  · rcases h2.eq_or_lt with h2 | h2
    · rw [← h1, ← h2] at hsum
      refine absurd ?_ h0
      rw [hpz, hsum, wC_eq]; simp
    · refine ⟨l, _, h2, ?_⟩
      rw [← h1, Complex.ofReal_zero, zero_smul, zero_add] at hsum
      rw [hpz, hsum, EVEN.wC_smul, smul_comm]
      congr 2; rw [← hsum]
  · rcases h2.eq_or_lt with h2 | h2
    · refine ⟨o, _, h1, ?_⟩
      rw [← h2, Complex.ofReal_zero, zero_smul, add_zero] at hsum
      rw [hpz, hsum, EVEN.wC_smul, smul_comm]
      congr 2; rw [← hsum]
    · refine absurd ?_ hn
      have hzr : z = EVEN.rc fun i => (z i).re := by
        funext i
        have h3 := congrFun hsum i
        refine Complex.ext rfl ?_
        show (z i).im = (((z i).re : ℝ) : ℂ).im
        rw [Complex.ofReal_im, h3, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
        simp [cv]
      rw [hpz]
      refine rg_act g hb (hK ⟨fun i => (z i).re, hzr, fun j => ?_⟩)
      rw [← hzr]
      rcases hB j with rfl | rfl
      · exact h1
      · exact h2

end Cham

end RK2E

end

section

open Topology Filter

namespace RK2E

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open EVEN (Far mx Mx IsQ IsCell Xr Kc CELLS CHAMBER Half r1 deg ep rc Cham LABELS Fc Cn Agree)

section Star

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {s : ℤ} {o l : B} (ho : IsPl χ (s, o)) (hl : ¬ IsPl χ (s, l)) (hB : ∀ i : B, i = o ∨ i = l)

variable {Q : (B → ℂ) → B → ℂ}

include hM hst in
/-- **the phase of the second vertex**: one step further in the list turns `r_1` by `e^(πi/d)` -/
theorem r1_xk (he : Even m) (g : W) (k : ℕ) : r1 cs χ m (cl χ st m (xk χ st s l k) (ρ cs g (lv χ (xk χ st s l k)))) =
    Complex.exp ((((k : ℤ) - (m / 2 : ℕ) : ℤ) : ℂ) * (Real.pi * Complex.I) / ((deg χ m : ℕ) : ℂ)) • r1 cs χ m (cl χ st m (xk χ st s l (m / 2)) (ρ cs g (lv χ (xk χ st s l (m / 2))))) := by
  obtain ⟨p, rfl⟩ := he
  have h2 : (p + p) / 2 = p := by omega
  have hd : deg χ (p + p) = p * χ.order + 1 := by unfold deg; rw [h2]
  rw [EVEN.r1_cl, EVEN.r1_cl, xk_lv hM χ hst, xk_lv hM χ hst, map_smul, map_smul, EVEN.cv_smul', EVEN.cv_smul', smul_smul, smul_smul, smul_smul, xk_fst hM χ hst, xk_fst hM χ hst, h2, hd]
  congr 1
  have e1 : ∀ n : ℕ, (((-1 : ℝ) ^ n : ℝ) : ℂ) = Complex.exp ((n : ℂ) * (Real.pi * Complex.I)) := fun n => by rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]; push_cast; rfl
  rw [e1, e1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h3 : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
  push_cast
  rw [show ((p : ℂ) + p) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
  field_simp; ring

theorem r1_ne (x : ℤ × B) (g : W) : r1 cs χ m (cl χ st m x (ρ cs g (lv χ x))) ≠ 0 := by
  rw [EVEN.r1_cl]
  refine smul_ne_zero (Complex.exp_ne_zero _) (EVEN.cv_ne fun h => ?_)
  have h1 : ∀ (w : W) (u : B →₀ ℝ), ρ cs w u = 0 → u = 0 := fun w u hu => by
    have := congrArg (ρ cs w⁻¹) hu
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
  exact EVEN.om_ne (cs := cs) x.2 (h1 _ _ (h1 _ _ h))

/-- the value `Q(r_1)` divided by the scale -/
theorem val_scale (hQ : IsQ cs χ m Q) {p : B → ℂ} {τ t : ℝ} (hτ : 0 < τ) {u : B →₀ ℝ} (h : Q ((τ : ℂ) • p) = (t : ℂ) • cv u) : Q p = rc fun i => t / τ ^ deg χ m * u i := by
  rw [EVEN.q_smul hQ] at h
  funext i
  have h3 := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul, cv] at h3
  have h4 : ((τ ^ deg χ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hτ _).ne'
  show Q p i = ((t / τ ^ deg χ m * u i : ℝ) : ℂ)
  rw [div_mul_eq_mul_div, Complex.ofReal_div, eq_div_iff h4, mul_comm, h3]; push_cast; rfl

include hM hst hm ho hl hB in
/-- **THE SECOND VERTEX IS IN THE CLOSURE OF THE LABEL OF THE FIRST** -/
theorem star (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hK : CHAMBER cs χ m Q) {lam : Vx B → Set (Vx B) → Set (B → ℂ)} (hL : LABELS cs χ st m Q lam) (g : W) {k : ℕ} (hk : k ≤ m) :
    r1 cs χ m (cl χ st m (xk χ st s l k) (ρ cs g (lv χ (xk χ st s l k)))) ∈
      closure (lam (cl χ st m (s, o) (ρ cs g (lv χ (s, o)))) (fac χ st m (Far χ st m s k) g (s - 1 - (m : ℤ) * χ.order))) := by
  have hol : o ≠ l := fun e => hl (e ▸ ho)
  obtain ⟨L1, -, -, L4, L5, -⟩ := hL
  set s0 := s - 1 - (m : ℤ) * χ.order with hs0
  set v := cl χ st m (s, o) (ρ cs g (lv χ (s, o))) with hv
  let vk : ℕ → Vx B := fun k => cl χ st m (xk χ st s l k) (ρ cs g (lv χ (xk χ st s l k)))
  let A : ℕ → Set (Vx B) := fun k => fac χ st m (Far χ st m s k) g s0
  have hwin : ∀ k ≤ m, s0 ≤ s - 1 - (k : ℤ) * χ.order := fun k hk => by have := kh_le χ hk; omega
  have hA : ∀ k ≤ m, A k ∈ Fcs χ st m := fun k hk => fac_mem hM χ hm hst (far_cl hM χ hm hst hk) g s0
  have hvA : ∀ k ≤ m, v ∈ A k := fun k hk => (mem_fac hM χ hst ho hl hB hk g le_rfl (hwin k hk) v).2 (Or.inl rfl)
  have hvkA : ∀ k ≤ m, vk k ∈ A k := fun k hk => (mem_fac hM χ hst ho hl hB hk g le_rfl (hwin k hk) _).2 (Or.inr rfl)
  have h0 : ∀ k ≤ m, IsCell cs Q (lam v (A k)) := fun k hk => (L1 _ (hA k hk) v (hvA k hk)).1
  have hμ : m / 2 ≤ m := Nat.div_le_self _ _
  have hpk : ∀ k, IsPl χ (xk χ st s l k) := xk_pl hM χ hst hl
  have hvV : v ∈ Vtx χ st m := ⟨_, g, ho, rfl⟩
  have hvkV : ∀ k, vk k ∈ Vtx χ st m := fun k => ⟨_, g, hpk k, rfl⟩
  have hne : ∀ k ≤ m, v ≠ vk k := fun k hk h => by
    obtain ⟨n, hn, -⟩ := (cl_iff hM χ hst).1 h
    have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
    have q1 := kh_le χ hk
    have := win_ne hM χ (s := s0) (x := (s, o)) (y := xk χ st s l k) (by dsimp only; omega) (by rw [xk_fst hM χ hst]; omega) ⟨n, hn⟩
    have := congrArg Prod.fst this
    rw [xk_fst hM χ hst] at this; dsimp only at this; omega
  obtain ⟨g', b, hb, h5⟩ := L5 s (A (m / 2)) ⟨far_cl hM χ hm hst hμ, g, s0, rfl⟩
  have c1 : r1 cs χ m v ∈ closure ((fun z => b • EVEN.wC cs g' z) '' Cham M) := by rw [← h5 v (hvA _ hμ)]; exact (L1 _ (hA _ hμ) v (hvA _ hμ)).2
  have c2 : r1 cs χ m (vk (m / 2)) ∈ closure ((fun z => b • EVEN.wC cs g' z) '' Cham M) := by rw [← h5 _ (hvkA _ hμ)]; exact (L1 _ (hA _ hμ) _ (hvkA _ hμ)).2
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs
  have hKR : Cham M ⊆ EVEN.Rg cs := fun z hz => (EVEN.cell_sub hK.1 hz).1
  obtain ⟨t, ht, q1⟩ := EVEN.rayq (st := st) χ hm he hQ ho g
  obtain ⟨t', ht', q2⟩ := EVEN.rayq (st := st) χ hm he hQ (hpk (m / 2)) g
  obtain ⟨j, τ, hτ, e1⟩ := cham_vertex hol hB hω hKR g' hb c1 (r1_nreg hol hB _ g) (r1_ne χ _ g)
  obtain ⟨j', τ', hτ', e2⟩ := cham_vertex hol hB hω hKR g' hb c2 (r1_nreg hol hB _ g) (r1_ne χ _ g)
  have hjj : j ≠ j' := by
    rintro rfl
    refine hne _ hμ (EVEN.r1_inj hM χ hm he hst hvV (hvkV _) (c := τ / τ') (by positivity) ?_)
    rw [e1, e2, smul_smul ((τ / τ' : ℝ) : ℂ) (τ' : ℂ), ← Complex.ofReal_mul, div_mul_cancel₀ _ hτ'.ne']
  have hBj : ∀ i, i = j ∨ i = j' := fun i => by
    rcases hB i with a | a <;> rcases hB j with b | b <;> rcases hB j' with c | c <;> first | exact Or.inl (a.trans b.symm) | exact Or.inr (a.trans c.symm) | exact absurd (b.trans c.symm) hjj
  obtain ⟨Y, Y1, Y2, Y3⟩ := strip_ex hjj hBj hm he hM hω hQ g' hb
  have w1 := val_scale χ hQ hτ (by rw [← e1]; exact q1)
  have w2 := val_scale χ hQ hτ' (by rw [← e2]; exact q2)
  have S : StripD cs χ m Q _ _ (b • EVEN.wC cs g' (cv (ω j'))) Y := ⟨fun ξ hξ => by
    obtain ⟨a1, a2, a3⟩ := Y1 ξ hξ
    exact ⟨a1, a2, by rw [a3, w1, w2]⟩, Y3⟩
  have hmid : lam v (A (m / 2)) = Zc cs Q Y 0 := by
    obtain ⟨z, hz, hz'⟩ := Y2 0
    have a1 : Y (ln 0 0) = b • EVEN.wC cs g' z := by rw [← hz']; congr 1; simp [ln]
    have h00 : |(0 : ℤ)| ≤ ((m / 2 : ℕ) : ℤ) := by rw [abs_zero]; exact Int.natCast_nonneg _
    refine cell_eq (h0 _ hμ) (zc_cell S h00) (y := Y (ln 0 0)) ?_ (ln_in S h00 0)
    rw [h5 v (hvA _ hμ), a1]; exact ⟨z, hz, rfl⟩
  have key := chain S hQ hC he (fun k => lam v (A k)) h0 hmid (fun k hk => by
    obtain ⟨y, f, hF, hf⟩ := fct_ex hM χ hm hst (far_cl hM χ hm hst (s := s) hk) g s0
    have ey : ∀ x ∈ Wn χ m (Far χ st m s (k + 1)) s0, y x = ρ cs g (lv χ x) := fun x hx => by rw [← hf]; exact hF.el s0 x hx
    have y1 : y (s, o) = ρ cs g (lv χ (s, o)) := ey _ ((wn_far hM χ hst ho hl hB hk le_rfl (hwin _ hk) _).2 (Or.inl rfl))
    have y2 : y (xk χ st s l (k + 1)) = ρ cs g (lv χ (xk χ st s l (k + 1))) := ey _ ((wn_far hM χ hst ho hl hB hk le_rfl (hwin _ hk) _).2 (Or.inr rfl))
    have hE := enu_far hM χ hm hst ho hl hB hk
    have xo : mx χ st s (fun _ => k + 1) o = (s, o) := mx_o χ ho _
    have xl : mx χ st s (fun _ => k + 1) l = xk χ st s l (k + 1) := mx_l χ hl _
    have hw := wallF_far hM χ hm hst ho hl hB hk g
    obtain ⟨η, ⟨c, d1, d2, d3⟩, -, H⟩ := L4 _ y f _ _ hF hE o l hol (A k) (vk k) (fun _ => 0) (by rw [xl, y2]; exact hw) 1 one_pos
    rw [xo, xl, y1, y2] at H
    have d0 := d1 o hol
    refine ⟨c o * τ ^ deg χ m / t, τ' ^ deg χ m / t', by positivity, by positivity, ?_⟩
    convert H using 1
    · rw [d3]
      funext i
      rw [Fintype.sum_eq_add o l hol fun x hx => absurd (hB x) (by tauto), d2, xo, y1, Pi.smul_apply, smul_eq_mul]
      have := (pow_pos hτ (deg χ m)).ne'
      field_simp; ring
    · funext i
      rw [Pi.smul_apply, smul_eq_mul, xk_lv hM χ hst, xk_lv hM χ hst, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : (-1 : ℝ) ^ ((k : ℤ) + 1 - (m / 2 : ℕ)) * (-1 : ℝ) ^ (m / 2) = (-1) ^ (k + 1) := by
        rw [← zpow_natCast (-1 : ℝ) (m / 2), ← zpow_add₀ (by norm_num), ← zpow_natCast]; congr 1; push_cast; ring
      have := (pow_pos hτ' (deg χ m)).ne'
      rw [← h1]; field_simp) k hk
  have hq : |(k : ℤ) - (m / 2 : ℕ)| ≤ (m / 2 : ℕ) := by obtain ⟨p, hp⟩ := he; rw [abs_le]; omega
  show r1 cs χ m (vk k) ∈ closure (lam v (A k))
  rw [show lam v (A k) = _ from key, show r1 cs χ m (vk k) = _ from r1_xk hM χ hst he g k, show r1 cs χ m (cl χ st m (xk χ st s l (m / 2)) (ρ cs g (lv χ (xk χ st s l (m / 2))))) = _ from e2, smul_smul, mul_comm]
  exact zc_clos S hQ hq hτ'

end Star

end RK2E

end

section

open Topology Filter

namespace RK2E

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open EVEN (Far mx Mx IsQ IsCell Xr Kc CELLS CHAMBER Half r1 deg ep rc Cham LABELS Fc Cn Agree)

section Rank2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ}

/-- the real vector `Q(r_1(v))` -/
noncomputable def qv (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (v : Vx B) : B → ℝ := fun i => (Q (r1 cs χ m v) i).re

theorem qv_of {v : Vx B} {t : ℝ} {u : B →₀ ℝ} (h : Q (r1 cs χ m v) = (t : ℂ) • cv u) : qv cs χ m Q v = t • fun i => u i := by
  funext i; show (Q (r1 cs χ m v) i).re = t * u i
  rw [h, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]; rfl

include hm in
theorem qv_rc (he : Even m) (hQ : IsQ cs χ m Q) {v : Vx B} (hv : v ∈ Vtx χ st m) : Q (r1 cs χ m v) = rc (qv cs χ m Q v) := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  obtain ⟨t, ht, h⟩ := EVEN.rayq (st := st) χ hm he hQ hx g
  rw [qv_of χ h, h]; funext i; simp [EVEN.rc, cv]

include hM hst hm in
/-- **each vertex of each facet, in rank two** -/
theorem star2 (h2 : Fintype.card B = 2) (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hK : CHAMBER cs χ m Q) {lam : Vx B → Set (Vx B) → Set (B → ℂ)} (hL : LABELS cs χ st m Q lam)
    {A : Set (Vx B)} (hA : A ∈ Fcs χ st m) {v : Vx B} (hv : v ∈ A) :
    v ∈ Vtx χ st m ∧ r1 cs χ m v ∉ EVEN.Rg cs ∧ ∃ v' ∈ A, v' ≠ v ∧ (∀ u ∈ A, u = v ∨ u = v') ∧ v' ∈ Vtx χ st m ∧ r1 cs χ m v' ∈ closure (lam v A) ∧
      ∀ w : B → ℝ, ∃ c c' : ℝ, w = c • qv cs χ m Q v + c' • qv cs χ m Q v' := by
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨⟨s, o⟩, ha, rfl⟩ := (hF.vec v).1 hv
  have ho : IsPl χ (s, o) := hF.clu.1.pl _ ha
  obtain ⟨-, l, hl1⟩ := EVEN.colours hM χ (by omega) s
  have hl : ¬ IsPl χ (s, l) := EVEN.pls_not χ hl1 s (by omega)
  have hol : o ≠ l := fun e => hl (e ▸ ho)
  have hB : ∀ i : B, i = o ∨ i = l := fun i => by
    have h3 : ({o, l} : Finset B) = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_pair hol, h2])
    have := Finset.mem_univ i
    rw [← h3] at this; simpa using this
  obtain ⟨k, hk, rfl⟩ := cl_far hM χ hm hst ho hl hB hF.clu ha
  have hwin := kh_le χ hk
  have eA := fct_fac hM χ hm hst hF (s - 1 - (m : ℤ) * χ.order)
  have y1 : y (s, o) = ρ cs (f (s - 1 - (m : ℤ) * χ.order)) (lv χ (s, o)) := hF.el _ _ ((wn_far hM χ hst ho hl hB hk le_rfl (by omega) _).2 (Or.inl rfl))
  have y2 : y (xk χ st s l k) = ρ cs (f (s - 1 - (m : ℤ) * χ.order)) (lv χ (xk χ st s l k)) := hF.el _ _ ((wn_far hM χ hst ho hl hB hk le_rfl (by omega) _).2 (Or.inr rfl))
  have hpk := xk_pl hM χ hst hl (s := s) k
  have mA := mem_fac hM χ hst ho hl hB hk (f (s - 1 - (m : ℤ) * χ.order)) le_rfl (by omega : s - 1 - (m : ℤ) * χ.order ≤ s - 1 - (k : ℤ) * χ.order)
  obtain ⟨t, ht, q1⟩ := EVEN.rayq (st := st) χ hm he hQ ho (f (s - 1 - (m : ℤ) * χ.order))
  obtain ⟨t', ht', q2⟩ := EVEN.rayq (st := st) χ hm he hQ hpk (f (s - 1 - (m : ℤ) * χ.order))
  obtain ⟨bb, hbb⟩ := EVEN.bas_ex' hM χ hm hst he hF (enu_far hM χ hm hst ho hl hB hk)
  have b1 := hbb o; have b2 := hbb l
  rw [mx_o χ ho, y1] at b1
  rw [mx_l χ hl, y2] at b2
  rw [y1]
  refine ⟨⟨_, _, ho, rfl⟩, r1_nreg hol hB _ _, cl χ st m (xk χ st s l k) (ρ cs (f (s - 1 - (m : ℤ) * χ.order)) (lv χ (xk χ st s l k))), ?_, ?_, ?_, ⟨_, _, hpk, rfl⟩, ?_, ?_⟩
  · rw [eA]; exact (mA _).2 (Or.inr rfl)
  · intro h
    obtain ⟨n, hn, -⟩ := (cl_iff hM χ hst).1 h
    have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
    have := win_ne hM χ (s := s - 1 - (m : ℤ) * χ.order) (x := xk χ st s l k) (y := (s, o)) (by rw [xk_fst hM χ hst]; omega) (by dsimp only; omega) ⟨n, hn⟩
    have := congrArg Prod.fst this
    rw [xk_fst hM χ hst] at this; dsimp only at this; omega
  · intro u hu; rw [eA] at hu; exact (mA u).1 hu
  · have := star hM χ hm hst ho hl hB he hQ hC hK hL (f (s - 1 - (m : ℤ) * χ.order)) hk
    rwa [← eA] at this
  · intro w
    refine ⟨bb.repr w o / t, bb.repr w l / t', ?_⟩
    rw [qv_of χ q1, qv_of χ q2, ← b1, ← b2, smul_smul, smul_smul, div_mul_cancel₀ _ ht.ne', div_mul_cancel₀ _ ht'.ne']
    conv_lhs => rw [← bb.sum_repr w]
    exact Fintype.sum_eq_add o l hol fun x hx => absurd (hB x) (by tauto)

include hM hst hm in
/-- **E9: IN RANK TWO ALL LABELS OF A FACET AGREE** -/
theorem rank2 (h2 : Fintype.card B = 2) (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hK : CHAMBER cs χ m Q) {lam : Vx B → Set (Vx B) → Set (B → ℂ)} (hL : LABELS cs χ st m Q lam)
    {A : Set (Vx B)} (hA : A ∈ Fcs χ st m) : Agree lam A := by
  intro u hu u' hu'
  by_cases e : u' = u
  · rw [e]
  obtain ⟨vu, ru, v', hv', n1, n2, vv, n3, n4⟩ := star2 hM χ hm hst h2 he hQ hC hK hL hA hu
  obtain rfl : u' = v' := (n2 u' hu').resolve_left e
  have L1 := hL.1
  have L2 := hL.2.1
  have hZ : IsCell cs Q (lam u A) := (L1 A hA u hu).1
  have cu : r1 cs χ m u ∈ closure (lam u A) := (L1 A hA u hu).2
  obtain ⟨A', ⟨hA', hvA', hl'⟩, -⟩ := L2 u' vv _ hZ n3
  obtain ⟨-, rv, w, hw, k1, k2, vw, k3, k4⟩ := star2 hM χ hm hst h2 he hQ hC hK hL hA' hvA'
  have rw' : r1 cs χ m w ∉ EVEN.Rg cs := (star2 hM χ hm hst h2 he hQ hC hK hL hA' hw).2.1
  rw [hl'] at k3
  have hwu : w = u := by
    obtain ⟨ho, hc, -, hs, -, -⟩ := hC _ hZ
    have nn : ∀ {p : B → ℂ} {q : B → ℝ}, p ∈ closure (lam u A) → p ∉ EVEN.Rg cs → Q p = rc q → q ∉ Kc Q (lam u A) := by
      rintro p q hp hn hq ⟨z, hz, hz'⟩
      refine hn ?_
      rw [EVEN.inj_clos hQ hC hZ hp (subset_closure hz) (hq.trans hz'.symm)]
      exact (EVEN.cell_sub hZ hz).1
    have q1 := qv_rc χ hm he hQ vu
    have q2 := qv_rc χ hm he hQ vv
    have q3 := qv_rc χ hm he hQ vw
    obtain ⟨β, hβ, h3⟩ := two_rays ho hc hs (EVEN.val_clos hQ hZ cu q1) (EVEN.val_clos hQ hZ n3 q2) (EVEN.val_clos hQ hZ k3 q3) (nn cu ru q1) (nn n3 rv q2) (nn k3 rw' q3) n4 k4
    have hd : deg χ m ≠ 0 := by unfold deg; omega
    have hs0 : 0 < β ^ (((deg χ m : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hβ _
    have hsd : (β ^ (((deg χ m : ℕ) : ℝ)⁻¹)) ^ deg χ m = β := Real.rpow_inv_natCast_pow hβ.le hd
    refine EVEN.r1_inj hM χ hm he hst vw vu hs0 (EVEN.inj_clos hQ hC hZ k3 (EVEN.clos_smul hQ hZ hs0 cu) ?_)
    rw [EVEN.q_smul hQ, hsd, q1, q3, h3]
    funext i; simp [EVEN.rc]
  rw [← hl']
  congr 1
  subst hwu
  ext x
  constructor
  · intro hx; rcases k2 x hx with rfl | rfl
    · exact hu'
    · exact hu
  · intro hx; rcases n2 x hx with rfl | rfl
    · exact hw
    · exact hvA'

end Rank2

theorem unitProof_RANK2 : EVEN.UNIT_RANK2 := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst Q hQ hC hN hK h2 lam hL A hA
  exact rank2 hM χ hm hst h2 he hQ hC hK hL hA

end RK2E

end
