/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TkConvex

@[expose] public section

/-!
# The set of the points that see a base point by a regular section is a convex cone

HAND PROOF. `P` is the polynomial map in question; `z₀` is a regular point and `y₀` its value. `KK` is the set of the points `v` that lie with `y₀` in one open convex set on which `P` has a regular section with the value `z₀` at `y₀`.
(1) `KK` is open and star-shaped about `y₀`. The sections agree on common points, by the uniqueness of lifts (`lift_uniq`), so `KK` has one section (`KK_sec`). A section over a compact convex set extends to a convex open neighbourhood (`nbhd_sec`).
(2) If a half-open segment lies in `KK` and the section has a regular cluster value at its end, then the end lies in `KK` (`ext_gen`, `ext_end`). Cluster values exist, because `P` is proper (`clus`). The section also extends to a holomorphic section over the tube with base `KK` (`sectO`).
(3) The main step (`close_step`). Take a triangle with the vertices `y₀`, `a'`, `b'`, where the direction `b' - a'` is on none of finitely many hyperplanes that contain all images of mirror points. Move the segment from `a'` to `b'` towards `y₀` by a factor `t`; by induction the moved segments with smaller `t` lie in `KK`. On the complex line through a moved segment take the product of the root forms at the section. On the boundary circle of a disc this product has a positive lower bound: at real boundary points by continuity, and at the other points because one of the linear forms has a non-zero imaginary part there, so the value is not the image of a mirror point. The bound holds for all `t` near the end value. The maximum principle for the inverse of the product gives the same bound inside the disc. So the limit at the end of the segment is regular, and (2) applies.
(4) Hence `KK` contains the segments with a generic direction (`seg_gen`). For any segment move the two ends by a small vector (`avoid`) and use that `KK` is open. So `KK` is convex (`KK_convex`).
(5) The image of `KK` under the section is open and closed in the real locus, so it is the connected component of `z₀` (`KK_comp`). The components of `P` are homogeneous of one degree, so `z ↦ sz`, `s > 0`, keeps this component, and `KK` is closed under positive multiples (`KK_cone`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/


open Topology Filter unitInterval

namespace CELLM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM TUBEK

open CLBOUND (re2c_cl cv_re2c)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Sect

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

theorem r2c_cont : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem r2c_inj : Function.Injective (re2c : (B → ℝ) → B → ℂ) := fun x y h => funext fun j => Complex.ofReal_injective (congrFun h j)

/-- a continuous section of `Q` with regular values over a set of real points -/
def Sec (Q : B → MvPolynomial B ℂ) (U : Set (B → ℝ)) (ψ : (B → ℝ) → B → ℂ) : Prop := ∀ v ∈ U, ContinuousAt ψ v ∧ ψ v ∈ Rg cs ∧ Fm Q (ψ v) = re2c v

section

variable (P : PD cs χ m p Q a) (hm : 1 ≤ m)

include P hm

/-- the chart with regular source -/
theorem chartR {z : B → ℂ} (hz : z ∈ Rg cs) : ∃ e : OpenPartialHomeomorph (B → ℂ) (B → ℂ), (∀ y, e y = Fm Q y) ∧ z ∈ e.source ∧ e.source ⊆ Rg cs := by
  obtain ⟨e, h1, h2, -⟩ := chart cs P hm hz
  exact ⟨e.restrOpen (Rg cs) (Rg_open cs), h1, ⟨h2, hz⟩, fun y hy => hy.2⟩

theorem lhR : IsLocalHomeomorph fun z : Rg cs => Fm Q z.1 := by
  have hloc : IsLocalHomeomorphOn (Fm Q) (Rg cs) := IsLocalHomeomorphOn.mk _ _ fun z hz => by
    obtain ⟨e, h1, h2, -⟩ := chart cs P hm hz
    exact ⟨e, h2, fun y _ => (h1 y).symm⟩
  have h3 : IsLocalHomeomorph (Subtype.val : Rg cs → B → ℂ) := (Rg_open cs).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h3 ⊢
  exact hloc.comp h3 fun x _ => x.2

/-- two lifts on a connected set that agree at one point agree -/
theorem lift_uniq {A : Type*} [TopologicalSpace A] {S : Set A} (hS : IsPreconnected S) {f g : A → B → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x ∧ f x ∈ Rg cs) (hg : ∀ x ∈ S, ContinuousAt g x ∧ g x ∈ Rg cs)
    (hfg : ∀ x ∈ S, Fm Q (f x) = Fm Q (g x)) {x₀ : A} (h0 : x₀ ∈ S) (h : f x₀ = g x₀) : ∀ x ∈ S, f x = g x := by
  have hsep : IsSeparatedMap fun z : Rg cs => Fm Q z.1 := T2Space.isSeparatedMap _
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hc : ∀ f : A → B → ℂ, (∀ x ∈ S, ContinuousAt f x) → Continuous fun x : S => f x.1 := fun f hF => continuous_iff_continuousAt.2 fun w => (hF w.1 w.2).comp continuousAt_subtype_val
  have h3 := hsep.eq_of_comp_eq (lhR cs P hm).isLocallyInjective (A := S) (g₁ := fun x => (⟨f x.1, (hf x.1 x.2).2⟩ : Rg cs)) (g₂ := fun x => ⟨g x.1, (hg x.1 x.2).2⟩)
    ((hc f fun x hx => (hf x hx).1).subtype_mk _) ((hc g fun x hx => (hg x hx).1).subtype_mk _) (by
      funext x
      exact hfg x.1 x.2) ⟨x₀, h0⟩ (Subtype.ext h)
  exact fun x hx => congrArg Subtype.val (congrFun h3 ⟨x, hx⟩)

theorem sec_uniq {U : Set (B → ℝ)} (hU : IsPreconnected U) {ψ ψ' : (B → ℝ) → B → ℂ} (h1 : Sec cs Q U ψ) (h2 : Sec cs Q U ψ') {v₀ : B → ℝ} (h0 : v₀ ∈ U) (h : ψ v₀ = ψ' v₀) : ∀ v ∈ U, ψ v = ψ' v :=
  lift_uniq cs P hm hU (fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1⟩) (fun v hv => ⟨(h2 v hv).1, (h2 v hv).2.1⟩) (fun v hv => by rw [(h1 v hv).2.2, (h2 v hv).2.2]) h0 h

/-- **a section over a compact convex set extends to a convex open neighbourhood** -/
theorem nbhd_sec {T : Set (B → ℝ)} (hT : IsCompact T) (hTc : Convex ℝ T) {g : (B → ℝ) → B → ℂ} (hg : ContinuousOn g T) (hgR : ∀ v ∈ T, g v ∈ Rg cs) (hgF : ∀ v ∈ T, Fm Q (g v) = re2c v) :
    ∃ U ψ, IsOpen U ∧ Convex ℝ U ∧ T ⊆ U ∧ Sec cs Q U ψ ∧ ∀ v ∈ T, ψ v = g v := by
  classical
  have hS : IsCompact (g '' T) := hT.image_of_continuousOn hg
  have hinj : Set.InjOn (Fm Q) (g '' T) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    rw [hgF v hv, hgF v' hv'] at h
    rw [r2c_inj h]
  obtain ⟨O₁, hO1, hO2, hO3⟩ := hinj.exists_isOpen_superset hS (fun x _ => (Fm_cont Q).continuousAt) (by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨e, h1, h2, -⟩ := chart cs P hm (hgR v hv)
    exact ⟨e.source, e.open_source.mem_nhds h2, fun x hx y hy h => e.injOn hx hy (by rw [h1, h1, h])⟩)
  set O := O₁ ∩ Rg cs with hO
  have hOo : IsOpen O := hO1.inter (Rg_open cs)
  have hOi : Set.InjOn (Fm Q) O := hO3.mono Set.inter_subset_left
  have hSO : g '' T ⊆ O := fun z hz => ⟨hO2 hz, by obtain ⟨v, hv, rfl⟩ := hz; exact hgR v hv⟩
  have key : ∀ z ∈ O, ∃ e : OpenPartialHomeomorph (B → ℂ) (B → ℂ), (∀ y, e y = Fm Q y) ∧ z ∈ e.source ∧ e.source ⊆ O := fun z hz => by
    obtain ⟨e, h1, h2, -⟩ := chart cs P hm hz.2
    exact ⟨e.restrOpen O hOo, h1, ⟨h2, hz⟩, fun y hy => hy.2⟩
  have hIo : IsOpen (Fm Q '' O) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, h1, h2, h3⟩ := key z hz
    refine mem_of_superset (e.open_target.mem_nhds (by rw [← h1]; exact e.map_source h2)) fun w hw => ⟨e.symm w, h3 (e.map_target hw), ?_⟩
    rw [← h1]; exact e.right_inv hw
  obtain ⟨δ, hδ, hsub⟩ := hT.exists_thickening_subset_open (hIo.preimage r2c_cont) (fun v hv => ⟨g v, hSO ⟨v, hv, rfl⟩, hgF v hv⟩)
  refine ⟨Metric.thickening δ T, fun v => Function.invFunOn (Fm Q) O (re2c v), Metric.isOpen_thickening, hTc.thickening δ, Metric.self_subset_thickening hδ T, fun v hv => ?_, fun v hv => ?_⟩
  · have h1 : ∃ z ∈ O, Fm Q z = re2c v := hsub hv
    have h2 := Function.invFunOn_mem h1
    have h3 := Function.invFunOn_eq h1
    refine ⟨?_, h2.2, h3⟩
    obtain ⟨e, k1, k2, k3⟩ := key _ h2
    have k4 : re2c v ∈ e.target := by rw [← h3, ← k1]; exact e.map_source k2
    have k5 : ContinuousAt (fun v => e.symm (re2c v)) v := ContinuousAt.comp (g := e.symm) (f := re2c) (e.continuousAt_symm k4) r2c_cont.continuousAt
    refine k5.congr ?_
    filter_upwards [(e.open_target.preimage r2c_cont).mem_nhds k4, Metric.isOpen_thickening.mem_nhds hv] with y y1 y2
    have h4 : ∃ z ∈ O, Fm Q z = re2c y := hsub y2
    refine hOi (k3 (e.map_target y1)) (Function.invFunOn_mem h4) ?_
    rw [Function.invFunOn_eq h4, ← k1]; exact e.right_inv y1
  · have h1 : ∃ z ∈ O, Fm Q z = re2c v := ⟨g v, hSO ⟨v, hv, rfl⟩, hgF v hv⟩
    exact hOi (Function.invFunOn_mem h1) (hSO ⟨v, hv, rfl⟩) (by rw [Function.invFunOn_eq h1, hgF v hv])

omit P hm in
theorem ln_cont (y v : B → ℝ) : Continuous fun t : ℝ => y + t • (v - y) := by fun_prop

omit P hm in
theorem ln_convex (y v : B → ℝ) {s : Set ℝ} (hs : Convex ℝ s) : Convex ℝ ((fun t : ℝ => y + t • (v - y)) '' s) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ α β hα hβ hαβ
  refine ⟨α * t + β * t', hs ht ht' hα hβ hαβ, ?_⟩
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (-(y j)) * hαβ

/-- the points `v` that lie with `y₀` in an open convex set with a section that has the value `z₀` at `y₀` -/
def KK (cs : CoxeterSystem M W) (Q : B → MvPolynomial B ℂ) (y₀ : B → ℝ) (z₀ : B → ℂ) : Set (B → ℝ) := {v | ∃ U ψ, IsOpen U ∧ Convex ℝ U ∧ y₀ ∈ U ∧ v ∈ U ∧ Sec cs Q U ψ ∧ ψ y₀ = z₀}

variable {y₀ : B → ℝ} {z₀ : B → ℂ}

omit P hm in
theorem KK_open : IsOpen (KK cs Q y₀ z₀) := isOpen_iff_mem_nhds.2 fun v ⟨U, ψ, h1, h2, h3, h4, h5, h6⟩ => mem_of_superset (h1.mem_nhds h4) fun y hy => ⟨U, ψ, h1, h2, h3, hy, h5, h6⟩

omit P hm in
theorem KK_star {v : B → ℝ} (hv : v ∈ KK cs Q y₀ z₀) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : y₀ + t • (v - y₀) ∈ KK cs Q y₀ z₀ := by
  obtain ⟨U, ψ, k1, k2, k3, k4, k5, k6⟩ := hv
  refine ⟨U, ψ, k1, k2, k3, ?_, k5, k6⟩
  have h := k2 k3 k4 (sub_nonneg.2 h1) h0 (by ring)
  convert h using 1
  funext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

theorem KK_base (hz : z₀ ∈ Rg cs) (h0 : Fm Q z₀ = re2c y₀) : y₀ ∈ KK cs Q y₀ z₀ := by
  obtain ⟨U, ψ, h1, h2, h3, h4, h5⟩ := nbhd_sec cs P hm (T := {y₀}) isCompact_singleton (convex_singleton _) (g := fun _ => z₀) continuousOn_const (fun _ _ => hz) (fun v hv => by rw [hv]; exact h0)
  exact ⟨U, ψ, h1, h2, h3 rfl, h3 rfl, h4, h5 y₀ rfl⟩

/-- the section over `KK` -/
theorem KK_sec : ∃ ψ, Sec cs Q (KK cs Q y₀ z₀) ψ ∧ (y₀ ∈ KK cs Q y₀ z₀ → ψ y₀ = z₀) := by
  classical
  choose! U ψ h1 h2 h3 h4 h5 h6 using fun v (hv : v ∈ KK cs Q y₀ z₀) => hv
  have key : ∀ v ∈ KK cs Q y₀ z₀, ∀ y ∈ U v, ψ y y = ψ v y := fun v hv y hy => by
    have hyK : y ∈ KK cs Q y₀ z₀ := ⟨U v, ψ v, h1 v hv, h2 v hv, h3 v hv, hy, h5 v hv, h6 v hv⟩
    exact sec_uniq cs P hm ((h2 y hyK).inter (h2 v hv)).isPreconnected (fun x hx => h5 y hyK x hx.1) (fun x hx => h5 v hv x hx.2) ⟨h3 y hyK, h3 v hv⟩ (by rw [h6 y hyK, h6 v hv]) y ⟨h4 y hyK, hy⟩
  refine ⟨fun v => ψ v v, fun v hv => ⟨?_, (h5 v hv v (h4 v hv)).2⟩, fun h => h6 _ h⟩
  refine (h5 v hv v (h4 v hv)).1.congr ?_
  filter_upwards [(h1 v hv).mem_nhds (h4 v hv)] with y hy using (key v hv y hy).symm

/-- a section over a convex set that has a regular cluster value at a point `v` has a limit there -/
theorem ext_gen {K H : Set (B → ℝ)} (hH : Convex ℝ H) (hHK : H ⊆ K) {ψ : (B → ℝ) → B → ℂ} (hψ : Sec cs Q K ψ) {v : B → ℝ} {z : B → ℂ} (hz : z ∈ Rg cs) (hF : Fm Q z = re2c v) (hc : MapClusterPt z (𝓝[H] v) ψ) :
    Tendsto ψ (𝓝[H] v) (𝓝 z) := by
  obtain ⟨e, h1, h2, h3⟩ := chartR cs P hm hz
  have h4 : re2c v ∈ e.target := by rw [← hF, ← h1]; exact e.map_source h2
  obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 (e.open_target.preimage r2c_cont) v h4
  have h6 : ∃ᶠ x in 𝓝[H] v, ψ x ∈ e.source := hc.frequently (e.open_source.mem_nhds h2)
  have h7 : ∀ᶠ x in 𝓝[H] v, x ∈ H ∩ Metric.ball v ε := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds v hε))
  obtain ⟨x₁, h8, h9⟩ := (h6.and_eventually h7).exists
  have h10 : ∀ x ∈ H ∩ Metric.ball v ε, ψ x = e.symm (re2c x) := by
    refine lift_uniq cs P hm (hH.inter (convex_ball v ε)).isPreconnected (fun x hx => ⟨(hψ x (hHK hx.1)).1, (hψ x (hHK hx.1)).2.1⟩) (fun x hx => ⟨?_, h3 (e.map_target (h5 hx.2))⟩) (fun x hx => ?_) h9 ?_
    · exact ContinuousAt.comp (g := e.symm) (f := re2c) (e.continuousAt_symm (h5 hx.2)) r2c_cont.continuousAt
    · rw [(hψ x (hHK hx.1)).2.2, ← h1]; exact (e.right_inv (h5 hx.2)).symm
    · have := e.left_inv h8
      rw [h1, (hψ x₁ (hHK h9.1)).2.2] at this; exact this.symm
  have h11 : Tendsto (fun x => e.symm (re2c x)) (𝓝[H] v) (𝓝 z) := by
    have h12 : ContinuousAt (fun x => e.symm (re2c x)) v := ContinuousAt.comp (g := e.symm) (f := re2c) (e.continuousAt_symm h4) r2c_cont.continuousAt
    have h13 : e.symm (re2c v) = z := by rw [← hF, ← h1]; exact e.left_inv h2
    have h14 := h12.tendsto
    rw [h13] at h14
    exact h14.mono_left nhdsWithin_le_nhds
  exact h11.congr' (h7.mono fun x hx => (h10 x hx).symm)

/-- **the extension criterion**: a regular cluster value at the end of a half-open segment -/
theorem ext_end {ψ : (B → ℝ) → B → ℂ} (hψ : Sec cs Q (KK cs Q y₀ z₀) ψ) (hψ0 : ψ y₀ = z₀) (h0 : y₀ ∈ KK cs Q y₀ z₀) {v : B → ℝ} (hv : ∀ t : ℝ, 0 ≤ t → t < 1 → y₀ + t • (v - y₀) ∈ KK cs Q y₀ z₀)
    {z : B → ℂ} (hz : z ∈ Rg cs) (hF : Fm Q z = re2c v) (hc : MapClusterPt z (𝓝[(fun t : ℝ => y₀ + t • (v - y₀)) '' Set.Ico 0 1] v) ψ) : v ∈ KK cs Q y₀ z₀ := by
  classical
  by_cases hvy : v = y₀
  · rw [hvy]; exact h0
  set H := (fun t : ℝ => y₀ + t • (v - y₀)) '' Set.Ico 0 1 with hH
  have hHK : H ⊆ KK cs Q y₀ z₀ := by rintro _ ⟨t, ht, rfl⟩; exact hv t ht.1 ht.2
  have h1 := ext_gen cs P hm (ln_convex y₀ v (convex_Ico 0 1)) hHK hψ hz hF hc
  set T := (fun t : ℝ => y₀ + t • (v - y₀)) '' Set.Icc 0 1 with hT
  have hTH : ∀ x ∈ T, x ≠ v → x ∈ H := by
    rintro _ ⟨t, ht, rfl⟩ hx
    refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun h => hx ?_⟩, rfl⟩
    show y₀ + t • (v - y₀) = v
    rw [h, one_smul, add_sub_cancel]
  obtain ⟨U, ψ', k1, k2, k3, k4, k5⟩ := nbhd_sec cs P hm (T := T) (isCompact_Icc.image (ln_cont y₀ v)) (ln_convex y₀ v (convex_Icc 0 1)) (g := Function.update ψ v z) (fun x hx => by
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
theorem clus {K : Set (B → ℝ)} {ψ : (B → ℝ) → B → ℂ} (hψ : Sec cs Q K ψ) {v : B → ℝ} {F : Filter (B → ℝ)} [NeBot F] (hF : F ≤ 𝓝[K] v) :
    ∃ z, MapClusterPt z F ψ ∧ Fm Q z = re2c v ∧ ∀ S : Set (B → ℂ), IsClosed S → (∀ᶠ x in F, ψ x ∈ S) → z ∈ S := by
  have hprop := Fm_proper cs P hm hM hω hp
  have h1 : IsCompact (Fm Q ⁻¹' Metric.closedBall (re2c v) 1) := hprop.isCompact_preimage (isCompact_closedBall _ _)
  set U : Ultrafilter (B → ℝ) := Ultrafilter.of F with hU
  have hUF : (U : Filter (B → ℝ)) ≤ F := Ultrafilter.of_le F
  have h2 : ∀ᶠ x in F, x ∈ K ∧ re2c x ∈ Metric.closedBall (re2c v) 1 := by
    have h3 : ∀ᶠ x in 𝓝[K] v, x ∈ K := self_mem_nhdsWithin
    have h4 : ∀ᶠ x in 𝓝[K] v, re2c x ∈ Metric.closedBall (re2c v) 1 := mem_nhdsWithin_of_mem_nhds (r2c_cont.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ one_pos))
    exact hF (h3.and h4)
  obtain ⟨z, -, hz⟩ := h1.ultrafilter_le_nhds (U.map ψ) (le_principal_iff.2 (hUF (h2.mono fun x hx => by
    show Fm Q (ψ x) ∈ Metric.closedBall (re2c v) 1
    rw [(hψ x hx.1).2.2]; exact hx.2)))
  have h5 : Tendsto ψ U (𝓝 z) := hz
  refine ⟨z, mapClusterPt_iff_ultrafilter.2 ⟨U, hUF, h5⟩, ?_, fun S hS h => hS.mem_of_tendsto h5 (hUF h)⟩
  have h6 : Tendsto (fun x => Fm Q (ψ x)) U (𝓝 (Fm Q z)) := ((Fm_cont Q).tendsto z).comp h5
  have h7 : Tendsto re2c (U : Filter (B → ℝ)) (𝓝 (re2c v)) := (r2c_cont.tendsto v).mono_left (hUF.trans (hF.trans nhdsWithin_le_nhds))
  exact tendsto_nhds_unique (h6.congr' (hUF (h2.mono fun x hx => (hψ x hx.1).2.2))) h7

/-- the extension of a section over an open set `K` of real points to the tube `K + iℝ^n` (the proof is that of `TUBEK.sectK`; it does not use that `K` is convex) -/
theorem sectO {K : Set (B → ℝ)} (hK : IsOpen K) {ψ : (B → ℝ) → B → ℂ} (hst : ∀ v ∈ K, ψ v ∈ Rg cs ∧ Fm Q (ψ v) = re2c v) (hψc : ∀ v ∈ K, ContinuousAt ψ v) :
    ∃ G : (B → ℂ) → B → ℂ, (∀ w ∈ TK K, AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Fm Q (G w) = w) ∧ ∀ v ∈ K, G (re2c v) = ψ v := by
  obtain ⟨l, hl, hyp⟩ := hyper cs P
  have : Finite (W × B) := inferInstance
  obtain ⟨u, hu⟩ := avoid hl
  set L : W × B → (B → ℂ) →L[ℂ] ℂ := fun i => ∑ j, (l i j : ℂ) • ContinuousLinearMap.proj j with hL
  have hLa : ∀ i w, L i w = ∑ j, (l i j : ℂ) * w j := fun i w => by simp [hL, sum_apply]
  have hLu : ∀ i, L i (re2c u) ≠ 0 := fun i => by
    rw [hLa]
    have := hu i
    show ∑ j, (l i j : ℂ) * ((u j : ℝ) : ℂ) ≠ 0
    exact_mod_cast this
  set D : Set (B → ℂ) := {w | w ∈ TK K ∧ ∀ i, L i w ≠ 0} with hD
  have hDo : IsOpen D := off_open (tk_open hK)
  have hDR : ∀ z, Fm Q z ∈ D → z ∈ Rg cs := fun z hz => by
    by_contra h
    obtain ⟨i, hi⟩ := hyp z h
    exact hz.2 i (by rw [hLa]; exact hi)
  have hprop := Fm_proper cs P hm hM hω hp
  have hloc : IsLocalHomeomorphOn (Fm Q) (Rg cs) := IsLocalHomeomorphOn.mk _ _ fun z hz => by
    obtain ⟨e, h1, h2, -⟩ := chart cs P hm hz
    exact ⟨e, h2, fun y _ => (h1 y).symm⟩
  have hcov : IsCoveringMapOn (Fm Q) D := by
    refine hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun w hw => ?_) (hloc.mono fun z hz => hDR z hz)
    have h1 : IsCompact (Fm Q ⁻¹' {w}) := hprop.isCompact_preimage isCompact_singleton
    refine h1.finite (IsDiscrete.of_openPartialHomeomorph (Fm Q) subset_rfl fun z hz => ?_)
    obtain ⟨e, h2, h3, -⟩ := chart cs P hm (hDR z (by rw [show Fm Q z = w from hz]; exact hw))
    exact ⟨e, h3, funext h2⟩
  set γ : I × D → B → ℂ := fun q j => ((q.2.1 j).re : ℂ) + ((q.1 : ℝ) : ℂ) * (((q.2.1 j).im : ℂ) * Complex.I) with hγ
  have hγc : Continuous γ := by
    refine continuous_pi fun j => ?_
    have h1 : Continuous fun q : I × D => q.2.1 j := (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
    exact (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h1)).add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp h1)).mul continuous_const))
  have hγ1 : ∀ w : D, γ (1, w) = w.1 := fun w => funext fun j => by simp [hγ, Complex.re_add_im]
  have hγ0 : ∀ w : D, γ (0, w) = re2c fun j => (w.1 j).re := fun w => funext fun j => by simp [hγ, re2c]
  have hγD : ∀ (w : D) (s : I), s ≠ 0 → γ (s, w) ∈ D := fun w s hs => by
    have hs' : (s : ℝ) ≠ 0 := fun h => hs (Subtype.ext h)
    refine ⟨by
      have h9 : (fun j => (γ (s, w) j).re) = fun j => (w.1 j).re := funext fun j => by simp [hγ]
      show (fun j => (γ (s, w) j).re) ∈ K
      rw [h9]; exact w.2.1, fun i h => w.2.2 i ?_⟩
    rw [hLa] at h ⊢
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp [hγ, Complex.re_sum, Complex.im_sum] at e1 e2
    have e3 : ∑ j, l i j * (w.1 j).im = 0 := by
      have : (s : ℝ) * ∑ j, l i j * (w.1 j).im = 0 := by rw [Finset.mul_sum, ← e2]; exact Finset.sum_congr rfl fun j _ => by ring
      exact (mul_eq_zero.1 this).resolve_left hs'
    refine Complex.ext ?_ ?_
    · simpa [Complex.re_sum] using e1
    · simpa [Complex.im_sum] using e3
  have hlift : ∀ w : D, ∃ g : C(I, B → ℂ), (∀ s, Fm Q (g s) = γ (s, w)) ∧ g 0 = ψ fun j => (w.1 j).re := fun w => by
    obtain ⟨h1, h2⟩ := hst (fun j => (w.1 j).re) w.2.1
    obtain ⟨e, h3, h4, -⟩ := chart cs P hm h1
    exact lift_start hcov ⟨fun s => γ (s, w), hγc.comp (Continuous.prodMk_left w)⟩ (hγD w) e h3 h4 (by rw [h2]; exact (hγ0 w).symm)
  choose g hg1 hg2 using hlift
  have hgR : ∀ w s, g w s ∈ Rg cs := fun w s => by
    by_cases hs : s = 0
    · subst hs; rw [hg2]; exact (hst _ w.2.1).1
    · exact hDR _ (by rw [hg1]; exact hγD w s hs)
  set pr' : Rg cs → B → ℂ := fun z => Fm Q z.1 with hpr'
  have hloc' : IsLocalHomeomorph pr' := by
    have h3 : IsLocalHomeomorph (Subtype.val : Rg cs → B → ℂ) := (Rg_open cs).isOpenEmbedding_subtypeVal.isLocalHomeomorph
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ] at h3 ⊢
    exact hloc.comp h3 fun x _ => x.2
  have hsep : IsSeparatedMap pr' := T2Space.isSeparatedMap _
  have hjoint : Continuous fun q : I × D => (⟨g q.2 q.1, hgR q.2 q.1⟩ : Rg cs) := by
    refine hloc'.continuous_lift hsep ⟨γ, hγc⟩ (funext fun q => hg1 q.2 q.1) ?_ fun w => (g w).continuous.subtype_mk _
    refine Continuous.subtype_mk ?_ _
    simp only [hg2]
    refine continuous_iff_continuousAt.2 fun w => ?_
    have h1 : Continuous fun w : D => fun j => (w.1 j).re := continuous_pi fun j => Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val)
    exact ContinuousAt.comp (g := ψ) (f := fun w : D => fun j => (w.1 j).re) (hψc _ w.2.1) h1.continuousAt
  classical
  set Γ : (B → ℂ) → B → ℂ := fun w => if h : w ∈ D then g ⟨w, h⟩ 1 else 0 with hΓ
  have hΓe : ∀ w (h : w ∈ D), Γ w = g ⟨w, h⟩ 1 := fun w h => by simp only [hΓ, dif_pos h]
  have hΓF : ∀ w ∈ D, Fm Q (Γ w) = w := fun w h => by rw [hΓe w h, hg1, hγ1]
  have hΓR : ∀ w ∈ D, Γ w ∈ Rg cs := fun w h => by rw [hΓe w h]; exact hgR _ _
  have hΓc : ∀ w ∈ D, ContinuousAt Γ w := fun w h => by
    have h1 : ContinuousOn Γ D := by
      rw [continuousOn_iff_continuous_restrict]
      have h2 : Continuous fun w : D => ((⟨g w 1, hgR w 1⟩ : Rg cs) : B → ℂ) := continuous_subtype_val.comp (hjoint.comp (Continuous.prodMk_right 1))
      exact h2.congr fun w => (hΓe w.1 w.2).symm
    exact h1.continuousAt (hDo.mem_nhds h)
  have hΓa : ∀ w ∈ D, AnalyticAt ℂ Γ w := fun w h => by
    obtain ⟨e, h1, h2, h3⟩ := chart cs P hm (hΓR w h)
    rw [hΓF w h] at h3
    refine h3.congr ?_
    filter_upwards [(hΓc w h).eventually (e.open_source.mem_nhds h2), hDo.mem_nhds h] with y hy hyD
    have h4 := e.left_inv hy
    rw [h1, hΓF y hyD] at h4; exact h4
  obtain ⟨G, hG1, hG2⟩ := ext_glob (Γ := Γ) (tk_open hK) hLu (fun w hw hwL => hΓa w ⟨hw, hwL⟩) fun w₀ h0 => by
    have h1 : IsCompact (Fm Q ⁻¹' Metric.closedBall w₀ 1) := hprop.isCompact_preimage (isCompact_closedBall _ _)
    obtain ⟨C, hC⟩ := h1.isBounded.exists_norm_le
    refine ⟨C, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds w₀ one_pos, (tk_open hK).mem_nhds h0] with w hw hwT hwL
    exact hC _ (by rw [Set.mem_preimage, hΓF w ⟨hwT, hwL⟩]; exact hw)
  have hGF : ∀ w ∈ TK K, Fm Q (G w) = w := fun w hw => by
    refine tendsto_nhds_unique_of_frequently_eq ((Fm_cont Q).continuousAt.comp (hG1 w hw).continuousAt) continuousAt_id (((off_freq hLu w).and_eventually ((tk_open hK).eventually_mem hw)).mono ?_)
    rintro y ⟨h1, h2⟩
    show Fm Q (G y) = y
    rw [hG2 y h2 h1, hΓF y ⟨h2, h1⟩]
  have hGR : ∀ w ∈ TK K, G w ∈ Rg cs := fun w hw => by
    refine jac_reg cs P hm fun h => ?_
    have h1 : HasFDerivAt (fun w => Fm Q (G w)) ((fderiv ℂ (Fm Q) (G w)).comp (fderiv ℂ G w)) w := (Fm_an Q (G w)).differentiableAt.hasFDerivAt.comp w (hG1 w hw).hasFDerivAt
    have h2 : HasFDerivAt (fun w => Fm Q (G w)) (ContinuousLinearMap.id ℂ (B → ℂ)) w := (hasFDerivAt_id w).congr_of_eventuallyEq (by filter_upwards [(tk_open hK).mem_nhds hw] with y hy using hGF y hy)
    have h3 := h1.unique h2
    set N : Matrix B B ℂ := Matrix.of fun k l => fderiv ℂ G w (Pi.single l 1) k with hN
    have h4 : CLSOL.Jm (fun i z => MvPolynomial.eval z (Q i)) (G w) * N = 1 := by
      ext i l
      have h5 : fderiv ℂ (Fm Q) (G w) (fderiv ℂ G w (Pi.single l 1)) i = (Pi.single l 1 : B → ℂ) i := by
        have := congrArg (fun A : (B → ℂ) →L[ℂ] (B → ℂ) => A (Pi.single l 1) i) h3; exact this
      rw [Fm_fd cs P hm] at h5
      have h7 : (1 : Matrix B B ℂ) i l = (Pi.single l 1 : B → ℂ) i := by rw [Matrix.one_apply, Pi.single_apply]
      rw [Matrix.mul_apply, h7, ← h5]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h6 := congrArg Matrix.det h4
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h6
    exact zero_ne_one h6
  refine ⟨G, fun w hw => ⟨?_, hGR w hw, hGF w hw⟩, fun v₀ hv => ?_⟩
  · obtain ⟨e, h1, h2, h3⟩ := chart cs P hm (hGR w hw)
    rw [hGF w hw] at h3
    refine h3.congr ?_
    filter_upwards [(hG1 w hw).continuousAt.eventually (e.open_source.mem_nhds h2), (tk_open hK).mem_nhds hw] with y hy hyD
    have h4 := e.left_inv hy
    rw [h1, hGF y hyD] at h4; exact h4
  have hreal : ∀ v ∈ K, re2c v ∈ D → G (re2c v) = ψ v := fun v hv hvD => by
    rw [hG2 _ hvD.1 hvD.2, hΓe _ hvD]
    have h0 := hst v hv
    have hre : (fun j => ((re2c v) j).re) = v := funext fun j => Complex.ofReal_re _
    have h1 := hsep.eq_of_comp_eq hloc'.isLocallyInjective (A := I) (g₁ := fun s => (⟨g ⟨_, hvD⟩ s, hgR _ s⟩ : Rg cs)) (g₂ := fun _ => ⟨ψ v, h0.1⟩) ((g _).continuous.subtype_mk _) continuous_const (by
      funext s
      show Fm Q (g ⟨_, hvD⟩ s) = Fm Q (ψ v)
      rw [hg1, h0.2]
      funext j
      simp [hγ, re2c]) 0 (Subtype.ext (by show g ⟨_, hvD⟩ 0 = _; rw [hg2]; simp only [hre]))
    exact congrArg Subtype.val (congrFun h1 1)
  have hc : Continuous (re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have h1 : ContinuousAt (fun v => G (re2c v)) (v₀) := by
    have h2 : re2c v₀ ∈ TK K := re_tk hv
    exact ContinuousAt.comp (g := G) (f := re2c) (hG1 _ h2).continuousAt hc.continuousAt
  have h2 : ∃ᶠ v in 𝓝 (v₀), v ∈ K ∧ re2c v ∈ D := by
    have h3 : Tendsto (fun t : ℝ => v₀ + t • u) (𝓝[≠] 0) (𝓝 (v₀)) := by
      have h1 : Continuous fun s : ℝ => v₀ + s • u := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h3.frequently (Eventually.frequently ?_)
    have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, v₀ + t • u ∈ K := h3.eventually (hK.mem_nhds hv)
    have h5 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ∑ j, l i j * (v₀ + t • u) j ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      have h6 : ∀ t : ℝ, ∑ j, l i j * (v₀ + t • u) j = ∑ j, l i j * v₀ j + t * ∑ j, l i j * u j := fun t => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [h6]
      by_cases h7 : ∑ j, l i j * v₀ j = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h7, zero_add]; exact mul_ne_zero ht (hu i)
      · have h8 : Tendsto (fun t : ℝ => ∑ j, l i j * v₀ j + t * ∑ j, l i j * u j) (𝓝[≠] 0) (𝓝 (∑ j, l i j * v₀ j + 0 * ∑ j, l i j * u j)) := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
        rw [zero_mul, add_zero] at h8
        exact h8.eventually_ne h7
    filter_upwards [h4, h5] with t h6 h7
    refine ⟨h6, re_tk h6, fun i => ?_⟩
    rw [hLa]
    have := h7 i
    show ∑ j, (l i j : ℂ) * (((v₀ + t • u) j : ℝ) : ℂ) ≠ 0
    exact_mod_cast this
  exact tendsto_nhds_unique_of_frequently_eq h1 (hψc _ hv) (h2.mono fun v h => hreal v h.1 h.2)

omit P hm hM hω hp in
theorem reg_of {z : B → ℂ} (h : CLSOL.prodF cs z ≠ 0) : z ∈ Rg cs := by
  intro u hu h2
  refine h ?_
  unfold CLSOL.prodF
  exact Finset.prod_eq_zero (Finset.mem_univ u) (by rw [if_pos hu]; exact h2)

omit P hm hM hω hp in
theorem prod_cont : Continuous (CLSOL.prodF cs) := continuous_iff_continuousAt.2 fun z => (prodF_an cs z).continuousAt

/-- a lower bound of the product of the roots near a point that is not the image of a mirror point -/
theorem low_loc {w : B → ℂ} (h : ∀ z, Fm Q z = w → z ∈ Rg cs) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 w, ∀ z, Fm Q z = y → c ≤ ‖CLSOL.prodF cs z‖ := by
  have hprop := Fm_proper cs P hm hM hω hp
  have hpc : Continuous (CLSOL.prodF cs) := prod_cont cs
  have h1 : IsClosed (Fm Q '' {z | CLSOL.prodF cs z = 0}) := hprop.isClosedMap _ (isClosed_eq hpc continuous_const)
  have h2 : w ∉ Fm Q '' {z | CLSOL.prodF cs z = 0} := by
    rintro ⟨z, hz, hw⟩
    exact CLSOL.prodF_ne cs (h z hw) hz
  obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.isOpen_compl.mem_nhds h2)
  have h4 : IsCompact (Fm Q ⁻¹' Metric.closedBall w r) := hprop.isCompact_preimage (isCompact_closedBall _ _)
  obtain ⟨c, hc, h5⟩ := h4.exists_forall_le' hpc.norm.continuousOn (a := 0) fun z hz => norm_pos_iff.2 fun h0 => h3 hz ⟨z, h0, rfl⟩
  refine ⟨c, hc, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds w hr] with y hy z hz using h5 z (by rw [Set.mem_preimage, hz]; exact hy)

/-- **the closing step**, by the maximum principle for the inverse of the product of the roots -/
theorem close_step {l : W × B → B → ℝ} (hyp : ∀ z, z ∉ Rg cs → ∃ i, ∑ j, (l i j : ℂ) * Fm Q z j = 0) (hz : z₀ ∈ Rg cs) (hz0 : Fm Q z₀ = re2c y₀)
    {a' b' : B → ℝ} (ha : a' ∈ KK cs Q y₀ z₀) (hb : b' ∈ KK cs Q y₀ z₀) (hf : ∀ i, ∑ j, l i j * (b' j - a' j) ≠ 0) {t₁ : ℝ} (h0 : 0 < t₁) (h1 : t₁ ≤ 1)
    (hind : ∀ t : ℝ, 0 ≤ t → t < t₁ → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → y₀ + t • (a' + s • (b' - a') - y₀) ∈ KK cs Q y₀ z₀) :
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → y₀ + t₁ • (a' + s • (b' - a') - y₀) ∈ KK cs Q y₀ z₀ := by
  classical
  have hKo : IsOpen (KK cs Q y₀ z₀) := KK_open cs
  have hbase : y₀ ∈ KK cs Q y₀ z₀ := KK_base cs P hm hz hz0
  obtain ⟨ψ, hψ, hψ0⟩ := KK_sec cs P hm (y₀ := y₀) (z₀ := z₀)
  obtain ⟨G, hG1, hG2⟩ := sectO cs P hm hM hω hp hKo (ψ := ψ) (fun v hv => (hψ v hv).2) fun v hv => (hψ v hv).1
  set K := KK cs Q y₀ z₀ with hK
  set y : ℝ → ℝ → B → ℝ := fun t s => y₀ + t • (a' + s • (b' - a') - y₀) with hy
  have hyc : Continuous fun q : ℝ × ℝ => y q.2 q.1 := by simp only [hy]; fun_prop
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, y t s ∈ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun s t => y t s ∈ K) fun t ht => ?_
    have h : y t 0 ∈ K := by simpa [hy] using KK_star cs ha ht.1 ht.2
    exact (hyc.continuousAt (x := ((0 : ℝ), t))).preimage_mem_nhds (hKo.mem_nhds h)
  have e2 : ∀ᶠ s in 𝓝 (1 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, y t s ∈ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun s t => y t s ∈ K) fun t ht => ?_
    have h : y t 1 ∈ K := by simpa [hy] using KK_star cs hb ht.1 ht.2
    exact (hyc.continuousAt (x := ((1 : ℝ), t))).preimage_mem_nhds (hKo.mem_nhds h)
  obtain ⟨δ₁, hδ₁, d1⟩ := Metric.eventually_nhds_iff.1 e1
  obtain ⟨δ₂, hδ₂, d2⟩ := Metric.eventually_nhds_iff.1 e2
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ := ⟨min δ₁ δ₂ / 2, by positivity, by have := min_le_left δ₁ δ₂; have : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂; linarith [min_le_left δ₁ δ₂], by have : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂; linarith [min_le_right δ₁ δ₂]⟩
  have hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, -δ ≤ s → s ≤ 0 → y t s ∈ K := fun t ht s h3 h4 => d1 (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith) t ht
  have hy2 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, 1 ≤ s → s ≤ 1 + δ → y t s ∈ K := fun t ht s h3 h4 => d2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) t ht
  have hyK : ∀ t, 0 ≤ t → t < t₁ → ∀ s, -δ ≤ s → s ≤ 1 + δ → y t s ∈ K := fun t h3 h4 s h5 h6 => by
    rcases le_total s 0 with h7 | h7
    · exact hy1 t ⟨h3, by linarith⟩ s h5 h7
    rcases le_total 1 s with h8 | h8
    · exact hy2 t ⟨h3, by linarith⟩ s h8 h6
    · exact hind t h3 h4 s h7 h8
  set Y : ℝ → ℂ → B → ℂ := fun t ζ j => ((y₀ j + t * (a' j - y₀ j) : ℝ) : ℂ) + ζ * ((t * (b' j - a' j) : ℝ) : ℂ) with hY
  have hYre : ∀ t ζ, (fun j => (Y t ζ j).re) = y t ζ.re := fun t ζ => by
    funext j; simp only [hY, hy, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hYr : ∀ t (s : ℝ), Y t (s : ℂ) = re2c (y t s) := fun t s => by
    funext j; simp only [hY, hy, re2c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; push_cast; ring
  have hYc : Continuous fun q : ℝ × ℂ => Y q.1 q.2 := by simp only [hY]; fun_prop
  have hYT : ∀ t ζ, y t ζ.re ∈ K → Y t ζ ∈ TK K := fun t ζ h => by show (fun j => (Y t ζ j).re) ∈ K; rw [hYre]; exact h
  set F : ℝ → ℂ → ℂ := fun t ζ => CLSOL.prodF cs (G (Y t ζ)) with hF
  have hsph : ∀ ζ ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 2 + δ), -δ ≤ ζ.re ∧ ζ.re ≤ 1 + δ := fun ζ hζ => by
    rw [mem_closedBall_iff_norm] at hζ
    have h3 := (Complex.abs_re_le_norm _).trans hζ
    rw [abs_le] at h3
    simp at h3
    constructor <;> linarith [h3.1, h3.2]
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 t₁, ∀ ζ ∈ Metric.sphere (1 / 2 : ℂ) (1 / 2 + δ), 0 ≤ t → t < t₁ → c ≤ ‖F t ζ‖ := by
    refine (isCompact_sphere (1 / 2 : ℂ) (1 / 2 + δ)).induction_on (p := fun S => ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 t₁, ∀ ζ ∈ S, 0 ≤ t → t < t₁ → c ≤ ‖F t ζ‖) ⟨1, one_pos, Eventually.of_forall fun t ζ h => absurd h (Set.notMem_empty _)⟩
      (fun S S' hS ⟨c, h3, h4⟩ => ⟨c, h3, h4.mono fun t ht ζ hζ => ht ζ (hS hζ)⟩) (fun S S' ⟨c, h3, h4⟩ ⟨c', h3', h4'⟩ => ⟨min c c', lt_min h3 h3', ?_⟩) fun ζ₀ hζ₀ => ?_
    · filter_upwards [h4, h4'] with t ht ht' ζ hζ k1 k2
      rcases hζ with hζ | hζ
      · exact (min_le_left _ _).trans (ht ζ hζ k1 k2)
      · exact (min_le_right _ _).trans (ht' ζ hζ k1 k2)
    · have key : ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : ℝ × ℂ in 𝓝 (t₁, ζ₀), 0 ≤ q.1 → q.1 < t₁ → q.2 ∈ Metric.sphere (1 / 2 : ℂ) (1 / 2 + δ) → c ≤ ‖F q.1 q.2‖ := by
        by_cases him : ζ₀.im = 0
        · have h3 : y t₁ ζ₀.re ∈ K := by
            rw [mem_sphere_iff_norm] at hζ₀
            have h4 : ζ₀ - 1 / 2 = ((ζ₀.re - 1 / 2 : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
            rw [h4, Complex.norm_real, Real.norm_eq_abs] at hζ₀
            rcases abs_cases (ζ₀.re - 1 / 2) with h5 | h5
            · exact hy2 t₁ ⟨h0.le, h1⟩ _ (by linarith) (by linarith)
            · exact hy1 t₁ ⟨h0.le, h1⟩ _ (by linarith) (by linarith)
          have h4 := hG1 _ (hYT t₁ ζ₀ h3)
          have h5 : ContinuousAt (fun q : ℝ × ℂ => ‖F q.1 q.2‖) (t₁, ζ₀) := by
            have h6 : ContinuousAt (fun q : ℝ × ℂ => G (Y q.1 q.2)) (t₁, ζ₀) := ContinuousAt.comp (g := G) (f := fun q : ℝ × ℂ => Y q.1 q.2) h4.1.continuousAt hYc.continuousAt
            exact ((prod_cont cs).continuousAt.comp h6).norm
          have h7 : 0 < ‖F t₁ ζ₀‖ := norm_pos_iff.2 (CLSOL.prodF_ne cs h4.2.1)
          exact ⟨‖F t₁ ζ₀‖ / 2, half_pos h7, (h5.eventually (lt_mem_nhds (half_lt_self h7))).mono fun q hq _ _ _ => hq.le⟩
        · obtain ⟨c, hc, h3⟩ := low_loc cs P hm hM hω hp (w := Y t₁ ζ₀) fun z hzw => by
            by_contra hzR
            obtain ⟨i, hi⟩ := hyp z hzR
            rw [hzw] at hi
            have h4 := congrArg Complex.im hi
            have h5 : (∑ j, (l i j : ℂ) * Y t₁ ζ₀ j).im = ζ₀.im * t₁ * ∑ j, l i j * (b' j - a' j) := by
              rw [Complex.im_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [hY, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_re, Complex.mul_re]
              ring
            rw [h5] at h4
            exact mul_ne_zero (mul_ne_zero him h0.ne') (hf i) h4
          refine ⟨c, hc, (hYc.continuousAt.eventually h3).mono fun q hq k1 k2 k3 => hq _ ?_⟩
          have h6 := hsph q.2 (Metric.sphere_subset_closedBall k3)
          exact (hG1 _ (hYT q.1 q.2 (hyK q.1 k1 k2 _ h6.1 h6.2))).2.2
      obtain ⟨c, hc, h3⟩ := key
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at h3
      obtain ⟨pa, h4, pb, h5, h6⟩ := h3
      exact ⟨{ζ | pb ζ} ∩ Metric.sphere (1 / 2 : ℂ) (1 / 2 + δ), inter_mem (mem_nhdsWithin_of_mem_nhds h5) self_mem_nhdsWithin, c, hc, h4.mono fun t ht ζ hζ k1 k2 => h6 ht hζ.1 k1 k2 hζ.2⟩
  obtain ⟨c, hc, hlow⟩ := hlow
  have hmax : ∀ t, 0 ≤ t → t < t₁ → (∀ ζ ∈ Metric.sphere (1 / 2 : ℂ) (1 / 2 + δ), c ≤ ‖F t ζ‖) → ∀ ζ ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 2 + δ), c ≤ ‖F t ζ‖ := fun t k1 k2 k3 ζ hζ => by
    have hr : (1 / 2 + δ : ℝ) ≠ 0 := by positivity
    have hT : ∀ ζ ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 2 + δ), Y t ζ ∈ TK K := fun ζ hζ => hYT t ζ (hyK t k1 k2 _ (hsph ζ hζ).1 (hsph ζ hζ).2)
    have hne : ∀ ζ ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 2 + δ), F t ζ ≠ 0 := fun ζ hζ => CLSOL.prodF_ne cs (hG1 _ (hT ζ hζ)).2.1
    have hd : ∀ ζ ∈ Metric.closedBall (1 / 2 : ℂ) (1 / 2 + δ), DifferentiableAt ℂ (F t) ζ := fun ζ hζ => by
      have h3 : DifferentiableAt ℂ (Y t) ζ := differentiableAt_pi.2 fun j => by simp only [hY]; fun_prop
      have h4 : DifferentiableAt ℂ (fun ζ => G (Y t ζ)) ζ := DifferentiableAt.comp ζ (g := G) (f := Y t) (hG1 _ (hT ζ hζ)).1.differentiableAt h3
      exact DifferentiableAt.comp ζ (g := CLSOL.prodF cs) (f := fun ζ => G (Y t ζ)) (prodF_an cs _).differentiableAt h4
    have h5 := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun ζ => (F t ζ)⁻¹) (U := Metric.ball (1 / 2 : ℂ) (1 / 2 + δ)) Metric.isBounded_ball
      (DifferentiableOn.diffContOnCl (by
        rw [closure_ball _ hr]
        exact fun ζ hζ => ((hd ζ hζ).inv (hne ζ hζ)).differentiableWithinAt)) (C := c⁻¹) (fun ζ hζ => by
        rw [frontier_ball _ hr] at hζ
        rw [norm_inv]; exact inv_anti₀ hc (k3 ζ hζ)) (z := ζ) (by rw [closure_ball _ hr]; exact hζ)
    rw [norm_inv] at h5
    exact (inv_le_inv₀ (norm_pos_iff.2 (hne ζ hζ)) hc).1 h5
  intro s hs0 hs1
  show y t₁ s ∈ K
  have hys : ∀ r : ℝ, y₀ + r • (y t₁ s - y₀) = y (r * t₁) s := fun r => by
    funext j; simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hv : ∀ r : ℝ, 0 ≤ r → r < 1 → y₀ + r • (y t₁ s - y₀) ∈ K := fun r h3 h4 => by
    rw [hys]; exact hind _ (by positivity) (by nlinarith) s hs0 hs1
  set H := (fun r : ℝ => y₀ + r • (y t₁ s - y₀)) '' Set.Ico 0 1 with hH
  have hHK : H ⊆ K := by rintro _ ⟨r, hr, rfl⟩; exact hv r hr.1 hr.2
  have hlt : ∀ᶠ t in 𝓝[<] t₁, 0 < t ∧ t < t₁ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h0)] with t k1 k2 using ⟨k2, k1⟩
  have hle : map (fun t => y t s) (𝓝[<] t₁) ≤ 𝓝[H] (y t₁ s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hlt.mono fun t ht => ⟨t / t₁, ⟨(div_pos ht.1 h0).le, (div_lt_one h0).2 ht.2⟩, ?_⟩⟩
    · have h3 : Continuous fun t => y t s := by simp only [hy]; fun_prop
      exact (h3.tendsto t₁).mono_left nhdsWithin_le_nhds
    · show y₀ + (t / t₁) • (y t₁ s - y₀) = y t s
      rw [hys, div_mul_cancel₀ _ h0.ne']
  obtain ⟨z, k1, k2, k3⟩ := clus cs P hm hM hω hp (K := H) (fun x hx => hψ x (hHK hx)) hle
  have h6 : z ∈ {z | c ≤ ‖CLSOL.prodF cs z‖} := by
    refine k3 _ (isClosed_le continuous_const (prod_cont cs).norm) ?_
    rw [Filter.eventually_map]
    filter_upwards [hlt, mem_nhdsWithin_of_mem_nhds hlow] with t ht ht'
    have h7 := hmax t ht.1.le ht.2 (fun ζ hζ => ht' ζ hζ ht.1.le ht.2) (s : ℂ) (by
      rw [mem_closedBall_iff_norm]
      have h8 : (s : ℂ) - 1 / 2 = ((s - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h8, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith)
    show c ≤ ‖CLSOL.prodF cs (ψ (y t s))‖
    rw [← hG2 _ (hind t ht.1.le ht.2 s hs0 hs1), ← hYr]; exact h7
  exact ext_end cs P hm hψ (hψ0 hbase) hbase hv (reg_of cs (norm_pos_iff.1 (hc.trans_le h6))) k2 (k1.mono hle)

/-- a segment with generic direction stays in the domain -/
theorem seg_gen {l : W × B → B → ℝ} (hyp : ∀ z, z ∉ Rg cs → ∃ i, ∑ j, (l i j : ℂ) * Fm Q z j = 0) (hz : z₀ ∈ Rg cs) (hz0 : Fm Q z₀ = re2c y₀)
    {a' b' : B → ℝ} (ha : a' ∈ KK cs Q y₀ z₀) (hb : b' ∈ KK cs Q y₀ z₀) (hf : ∀ i, ∑ j, l i j * (b' j - a' j) ≠ 0) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : a' + s • (b' - a') ∈ KK cs Q y₀ z₀ := by
  have hKo : IsOpen (KK cs Q y₀ z₀) := KK_open cs
  have hbase : y₀ ∈ KK cs Q y₀ z₀ := KK_base cs P hm hz hz0
  set K := KK cs Q y₀ z₀ with hK
  set y : ℝ → ℝ → B → ℝ := fun t s => y₀ + t • (a' + s • (b' - a') - y₀) with hy
  have hyc : Continuous fun q : ℝ × ℝ => y q.1 q.2 := by simp only [hy]; fun_prop
  set S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ ∀ s ∈ Set.Icc (0 : ℝ) 1, y t s ∈ K} with hS
  have hS0 : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, y 1 s ∈ K := by
    by_contra h1
    have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, h1⟩
    have h2 : 0 ≤ sInf S := le_csInf ⟨1, h1S⟩ fun t ht => ht.1.1
    have h3 : sInf S ≤ 1 := csInf_le hS0 h1S
    have h4 : ∀ t : ℝ, 0 ≤ t → t < sInf S → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → y t s ∈ K := fun t k1 k2 s k3 k4 => by
      by_contra h
      exact notMem_of_lt_csInf k2 hS0 ⟨⟨k1, by linarith⟩, fun h' => h (h' s ⟨k3, k4⟩)⟩
    have h5 : ∀ s ∈ Set.Icc (0 : ℝ) 1, y (sInf S) s ∈ K := fun s hs => by
      rcases h2.eq_or_lt with h | h
      · rw [← h]; simpa [hy] using hbase
      · exact close_step cs P hm hM hω hp hyp hz hz0 ha hb hf h h3 h4 s hs.1 hs.2
    have h6 : ∀ᶠ t in 𝓝 (sInf S), ∀ s ∈ Set.Icc (0 : ℝ) 1, y t s ∈ K := isCompact_Icc.eventually_forall_of_forall_eventually (P := fun t s => y t s ∈ K) fun s hs => (hyc.continuousAt (x := (sInf S, s))).preimage_mem_nhds (hKo.mem_nhds (h5 s hs))
    obtain ⟨ε, hε, h7⟩ := Metric.eventually_nhds_iff.1 h6
    obtain ⟨t, h8, h9⟩ := exists_lt_of_csInf_lt ⟨1, h1S⟩ (lt_add_of_pos_right (sInf S) hε)
    exact h8.2 (h7 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [csInf_le hS0 h8]))
  have h := h1 s ⟨hs0, hs1⟩
  simpa [hy] using h

/-- **the domain is convex** -/
theorem KK_convex (hz : z₀ ∈ Rg cs) (hz0 : Fm Q z₀ = re2c y₀) : Convex ℝ (KK cs Q y₀ z₀) := by
  obtain ⟨l, hl, hyp⟩ := hyper cs P
  have : Finite (W × B) := inferInstance
  obtain ⟨u, hu⟩ := avoid hl
  have hKo : IsOpen (KK cs Q y₀ z₀) := KK_open cs
  intro a' ha b' hb α β hα hβ hαβ
  have h1 : ∀ᶠ e : ℝ in 𝓝[≠] 0, a' - (β * e) • u ∈ KK cs Q y₀ z₀ := by
    have h2 : Continuous fun e : ℝ => a' - (β * e) • u := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (h2.continuousAt.preimage_mem_nhds (hKo.mem_nhds (by simpa using ha)))
  have h2 : ∀ᶠ e : ℝ in 𝓝[≠] 0, b' + (α * e) • u ∈ KK cs Q y₀ z₀ := by
    have h2 : Continuous fun e : ℝ => b' + (α * e) • u := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds (h2.continuousAt.preimage_mem_nhds (hKo.mem_nhds (by simpa using hb)))
  have h3 : ∀ᶠ e : ℝ in 𝓝[≠] 0, ∀ i, ∑ j, l i j * ((b' + (α * e) • u) j - (a' - (β * e) • u) j) ≠ 0 := by
    rw [Filter.eventually_all]
    intro i
    have h6 : ∀ e : ℝ, ∑ j, l i j * ((b' + (α * e) • u) j - (a' - (β * e) • u) j) = ∑ j, l i j * (b' j - a' j) + e * ∑ j, l i j * u j := fun e => by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (l i j * e * u j) * hαβ
    simp only [h6]
    by_cases h7 : ∑ j, l i j * (b' j - a' j) = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h7, zero_add]; exact mul_ne_zero ht (hu i)
    · have h8 : Tendsto (fun e : ℝ => ∑ j, l i j * (b' j - a' j) + e * ∑ j, l i j * u j) (𝓝[≠] 0) (𝓝 (∑ j, l i j * (b' j - a' j) + 0 * ∑ j, l i j * u j)) := ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at h8
      exact h8.eventually_ne h7
  obtain ⟨e, h4, h5, h6⟩ := (h1.and (h2.and h3)).exists
  have h7 := seg_gen cs P hm hM hω hp hyp hz hz0 h4 h5 h6 β hβ (by linarith)
  convert h7 using 1
  funext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (a' j - β * e * u j) * hαβ

/-- the real locus: the regular points with a real value of the polynomial map -/
def RL (cs : CoxeterSystem M W) (Q : B → MvPolynomial B ℂ) : Set (B → ℂ) := {z | z ∈ Rg cs ∧ ∀ j, (Fm Q z j).im = 0}

omit P hm hM hω hp in
theorem RL_re {z : B → ℂ} (hz : z ∈ RL cs Q) : Fm Q z = re2c fun j => (Fm Q z j).re := funext fun j => Complex.ext (by simp [re2c]) (by simpa [re2c] using hz.2 j)

omit P hm hM hω hp in
theorem Rg_smul {z : B → ℂ} (hz : z ∈ Rg cs) {ζ : ℂ} (hζ : ζ ≠ 0) : ζ • z ∈ Rg cs := (Rg_iff cs).2 fun b hb => by rw [map_smul, smul_eq_mul]; exact mul_ne_zero hζ ((Rg_iff cs).1 hz b hb)

omit hM hω hp in
/-- a section over a convex set of the tube with a regular cluster value has a limit there -/
theorem ext_cx {Ω : Set (B → ℂ)} (hΩ : Convex ℝ Ω) {G : (B → ℂ) → B → ℂ} (hG : ∀ w ∈ Ω, ContinuousAt G w ∧ G w ∈ Rg cs ∧ Fm Q (G w) = w) {z : B → ℂ} (hz : z ∈ Rg cs) (hc : MapClusterPt z (𝓝[Ω] (Fm Q z)) G) :
    Tendsto G (𝓝[Ω] (Fm Q z)) (𝓝 z) := by
  obtain ⟨e, h1, h2, h3⟩ := chartR cs P hm hz
  have h4 : Fm Q z ∈ e.target := by rw [← h1]; exact e.map_source h2
  obtain ⟨ε, hε, h5⟩ := Metric.isOpen_iff.1 e.open_target _ h4
  have h6 : ∃ᶠ x in 𝓝[Ω] (Fm Q z), G x ∈ e.source := hc.frequently (e.open_source.mem_nhds h2)
  have h7 : ∀ᶠ x in 𝓝[Ω] (Fm Q z), x ∈ Ω ∩ Metric.ball (Fm Q z) ε := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε))
  obtain ⟨x₁, h8, h9⟩ := (h6.and_eventually h7).exists
  have h10 : ∀ x ∈ Ω ∩ Metric.ball (Fm Q z) ε, G x = e.symm x := by
    refine lift_uniq cs P hm (hΩ.inter (convex_ball _ ε)).isPreconnected (fun x hx => ⟨(hG x hx.1).1, (hG x hx.1).2.1⟩) (fun x hx => ⟨e.continuousAt_symm (h5 hx.2), h3 (e.map_target (h5 hx.2))⟩) (fun x hx => ?_) h9 ?_
    · rw [(hG x hx.1).2.2, ← h1]; exact (e.right_inv (h5 hx.2)).symm
    · have := e.left_inv h8
      rw [h1, (hG x₁ h9.1).2.2] at this; exact this.symm
  have h11 : Tendsto e.symm (𝓝[Ω] (Fm Q z)) (𝓝 z) := by
    have h14 := (e.continuousAt_symm h4).tendsto
    rw [show e.symm (Fm Q z) = z by rw [← h1]; exact e.left_inv h2] at h14
    exact h14.mono_left nhdsWithin_le_nhds
  exact h11.congr' (h7.mono fun x hx => (h10 x hx).symm)

/-- **the image of the domain is a connected component of the real locus** -/
theorem KK_comp (hz : z₀ ∈ Rg cs) (hz0 : Fm Q z₀ = re2c y₀) {G : (B → ℂ) → B → ℂ} (hG : ∀ w ∈ TK (KK cs Q y₀ z₀), AnalyticAt ℂ G w ∧ G w ∈ Rg cs ∧ Fm Q (G w) = w) (hG0 : G (re2c y₀) = z₀) :
    G '' (re2c '' KK cs Q y₀ z₀) = connectedComponentIn (RL cs Q) z₀ := by
  have hKo : IsOpen (KK cs Q y₀ z₀) := KK_open cs
  have hbase : y₀ ∈ KK cs Q y₀ z₀ := KK_base cs P hm hz hz0
  have hKc := KK_convex cs P hm hM hω hp hz hz0
  set K := KK cs Q y₀ z₀ with hK
  have hTo := tk_open hKo
  have hψ : Sec cs Q K fun v => G (re2c v) := fun v hv => ⟨ContinuousAt.comp (g := G) (f := re2c) (hG _ (re_tk hv)).1.continuousAt r2c_cont.continuousAt, (hG _ (re_tk hv)).2⟩
  have hsub : G '' (re2c '' K) ⊆ RL cs Q := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨(hψ v hv).2.1, fun j => by rw [(hψ v hv).2.2]; exact Complex.ofReal_im _⟩
  refine Set.Subset.antisymm ?_ ?_
  · refine IsPreconnected.subset_connectedComponentIn ?_ ⟨_, ⟨y₀, hbase, rfl⟩, hG0⟩ hsub
    rw [Set.image_image]
    exact hKc.isPreconnected.image _ fun v hv => (hψ v hv).1.continuousWithinAt
  · set C := connectedComponentIn (RL cs Q) z₀ with hC
    have hCR : C ⊆ RL cs Q := connectedComponentIn_subset _ _
    set U : Set (B → ℂ) := {z | Fm Q z ∈ TK K ∧ G (Fm Q z) = z} with hU
    have hgc : ∀ z, Fm Q z ∈ TK K → ContinuousAt (fun z => G (Fm Q z)) z := fun z hz => ContinuousAt.comp (g := G) (f := Fm Q) (hG _ hz).1.continuousAt (Fm_cont Q).continuousAt
    have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz => by
      have hzR : z ∈ Rg cs := by rw [← hz.2]; exact (hG _ hz.1).2.1
      obtain ⟨e, k1, k2, -⟩ := chart cs P hm hzR
      have k3 : ∀ᶠ y in 𝓝 z, G (Fm Q y) ∈ e.source := (hgc z hz.1).eventually (e.open_source.mem_nhds (by show G (Fm Q z) ∈ e.source; rw [hz.2]; exact k2))
      filter_upwards [k3, e.open_source.mem_nhds k2, (hTo.preimage (Fm_cont Q)).mem_nhds hz.1] with y y1 y2 y3
      exact ⟨y3, e.injOn y1 y2 (by rw [k1, k1, (hG _ y3).2.2])⟩
    have hUR : ∀ z ∈ U, z ∈ RL cs Q → z ∈ G '' (re2c '' K) := fun z hz hzR => ⟨Fm Q z, ⟨fun j => (Fm Q z j).re, hz.1, (RL_re cs hzR).symm⟩, hz.2⟩
    have h1 : C ⊆ U := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo ⟨z₀, mem_connectedComponentIn ⟨hz, fun j => by rw [hz0]; exact Complex.ofReal_im _⟩, ?_, ?_⟩ ?_
      · show Fm Q z₀ ∈ TK K
        rw [hz0]; exact re_tk hbase
      · show G (Fm Q z₀) = z₀
        rw [hz0, hG0]
      · rintro z ⟨hz1, hz2⟩
        have hzR := hCR hz2
        set v : B → ℝ := fun j => (Fm Q z j).re with hv
        have hFz : Fm Q z = re2c v := RL_re cs hzR
        have h2 : MapClusterPt z (𝓝[TK K] (Fm Q z)) G := by
          rw [mapClusterPt_iff_frequently]
          intro N hN
          rw [frequently_nhdsWithin_iff, Filter.frequently_iff]
          intro S hS
          obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := mem_closure_iff_nhds.1 hz1 (N ∩ Fm Q ⁻¹' S) (inter_mem hN ((Fm_cont Q).continuousAt.preimage_mem_nhds hS))
          exact ⟨Fm Q y, hy2, by rw [hy3.2]; exact hy1, hy3.1⟩
        have h3 := ext_cx cs P hm (tk_convex hKc) (fun w hw => ⟨(hG w hw).1.continuousAt, (hG w hw).2⟩) hzR.1 h2
        have h4 : Tendsto re2c (𝓝[K] v) (𝓝[TK K] (Fm Q z)) := by
          rw [hFz]
          exact tendsto_nhdsWithin_iff.2 ⟨(r2c_cont.tendsto v).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using re_tk hx⟩
        have h5 : Tendsto (fun v => G (re2c v)) (𝓝[K] v) (𝓝 z) := h3.comp h4
        have h6 : v ∈ closure K := by
          rw [mem_closure_iff_nhds]
          intro S hS
          have h7 : (fun w : B → ℂ => fun j => (w j).re) ⁻¹' S ∈ 𝓝 (Fm Q z) := re_cont.continuousAt.preimage_mem_nhds hS
          obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hz1 (Fm Q ⁻¹' ((fun w : B → ℂ => fun j => (w j).re) ⁻¹' S)) ((Fm_cont Q).continuousAt.preimage_mem_nhds h7)
          exact ⟨fun j => (Fm Q y j).re, hy1, hy2.1⟩
        have hseg : ∀ t : ℝ, 0 ≤ t → t < 1 → y₀ + t • (v - y₀) ∈ K := fun t h0 h1 => by
          have h2 := hKc.combo_interior_closure_mem_interior (by rw [hKo.interior_eq]; exact hbase) h6 (sub_pos.2 h1) h0 (by ring)
          rw [hKo.interior_eq] at h2
          convert h2 using 1
          funext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        set H := (fun r : ℝ => y₀ + r • (v - y₀)) '' Set.Ico 0 1 with hH
        have hHK : H ⊆ K := by rintro _ ⟨r, hr, rfl⟩; exact hseg r hr.1 hr.2
        have hcl : v ∈ closure H := by
          refine image_closure_subset_closure_image (ln_cont y₀ v) ⟨1, ?_, by simp⟩
          rw [closure_Ico (zero_ne_one' ℝ)]; exact ⟨zero_le_one, le_rfl⟩
        have : NeBot (𝓝[H] v) := mem_closure_iff_nhdsWithin_neBot.1 hcl
        have h8 : v ∈ K := ext_end cs P hm hψ hG0 hbase hseg hzR.1 hFz (h5.mono_left (nhdsWithin_mono v hHK)).mapClusterPt
        have : NeBot (𝓝[K] v) := mem_closure_iff_nhdsWithin_neBot.1 h6
        have h9 : z = G (re2c v) := tendsto_nhds_unique h5 ((hψ v h8).1.tendsto.mono_left nhdsWithin_le_nhds)
        exact ⟨by rw [hFz]; exact re_tk h8, by rw [hFz]; exact h9.symm⟩
    exact fun z hz => hUR z (h1 hz) (hCR hz)

/-- **the domain is a cone** -/
theorem KK_cone (hz : z₀ ∈ Rg cs) (hz0 : Fm Q z₀ = re2c y₀) {r : ℝ} (hr : 0 < r) {v : B → ℝ} (hv : v ∈ KK cs Q y₀ z₀) : r • v ∈ KK cs Q y₀ z₀ := by
  have hKo : IsOpen (KK cs Q y₀ z₀) := KK_open cs
  have hbase : y₀ ∈ KK cs Q y₀ z₀ := KK_base cs P hm hz hz0
  obtain ⟨ψ, hψ, hψ0⟩ := KK_sec cs P hm (y₀ := y₀) (z₀ := z₀)
  obtain ⟨G, hG1, hG2⟩ := sectO cs P hm hM hω hp hKo (ψ := ψ) (fun v hv => (hψ v hv).2) fun v hv => (hψ v hv).1
  have hC := KK_comp cs P hm hM hω hp hz hz0 hG1 (by rw [hG2 _ hbase, hψ0 hbase])
  set K := KK cs Q y₀ z₀ with hK
  set κ := m / 2 * χ.order + 1 with hκ
  set z := G (re2c v) with hzd
  have hz1 := hG1 _ (re_tk hv)
  have hzC : z ∈ connectedComponentIn (RL cs Q) z₀ := by rw [← hC]; exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  set ρ : ℝ := r ^ (1 / (κ : ℝ)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr _
  have hρκ : ρ ^ κ = r := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), Real.rpow_one]
  have h1 : ((ρ : ℂ) • z) ∈ connectedComponentIn (RL cs Q) z₀ := by
    rw [connectedComponentIn_eq hzC]
    refine IsPreconnected.subset_connectedComponentIn (s := (fun s : ℝ => (s : ℂ) • z) '' Set.Ioi 0) ((convex_Ioi 0).isPreconnected.image _ (by fun_prop)) ⟨1, Set.mem_Ioi.2 one_pos, by simp⟩ ?_ ⟨ρ, hρ0, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨Rg_smul cs hz1.2.1 (by exact_mod_cast (ne_of_gt hs)), fun j => ?_⟩
    show (Fm Q ((s : ℂ) • z) j).im = 0
    rw [Fm_smul cs P, hz1.2.2, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_pow]
    show (((s ^ (m / 2 * χ.order + 1) : ℝ) : ℂ) * ((v j : ℝ) : ℂ)).im = 0
    rw [← Complex.ofReal_mul]; exact Complex.ofReal_im _
  rw [← hC] at h1
  obtain ⟨_, ⟨v', hv', rfl⟩, h2⟩ := h1
  have h3 := congrArg (Fm Q) h2
  rw [(hG1 _ (re_tk hv')).2.2, Fm_smul cs P, hz1.2.2, ← hκ, ← Complex.ofReal_pow, hρκ] at h3
  have h4 : v' = r • v := r2c_inj (h3.trans (funext fun j => by simp [re2c]))
  rw [← h4]; exact hv'

end

end Sect

end CELLM
