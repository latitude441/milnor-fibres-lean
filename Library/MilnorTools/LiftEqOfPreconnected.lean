/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TorusMapMemPiSphere
public import Library.MilnorTools.MutTNonlin

@[expose] public section

/-!
# Continuation of flat lifts by the maximum principle

HAND PROOF. A flat structure gives at each point of `U` one frame up to an invertible linear map. A flat lift of `Q` is a continuous map `x` to `U` with a frame `g` such that `g(x) = Q`, together with the derivative `M` of `g` along `x`. (1) In a chart with a reference frame `g₀`, a lift is `Q = T g₀(x)`, `M = T Dg₀(x)` with
one `T` (`at_chart`). So two lifts that agree with their `M` at one point agree near it, the condition is open, and a lift near a point exists by the inverse of `g₀` (`at_uniq`, `at_open`, `at_ex`). Two lifts on a preconnected set that agree at one point are equal (`lift_eq_of_preconnected`). (2) Let the parameter be
`(v, λ)`, `Ω` open with compact closure, `Q` holomorphic in `λ`, and `U = {π ≠ 0}` for an entire function `π`. Suppose that a lift is given on the boundary of `Ω` for each `v`. The set of the good `v`, for which it extends to the closure of `Ω`, is open: local lifts along the compact set glue
(`glue`, `lift_near`), and near the boundary they are the given lift. (3) It is closed (`good_closed`): the four functions `x`, `M`, `M⁻¹`, `1/π(x)` are holomorphic in `Ω` and continuous on the closure. By the maximum principle a difference of two of them, for two good parameters, is not larger
inside than on the boundary. So they converge uniformly when the parameter goes to a limit. The limit of `1/π(x)` shows `π(x) ≠ 0`, the limit of `M⁻¹` shows that `M` is invertible, and the limit of the lifts is a lift (`lim_lift`). The same principle gives uniqueness (`ext_uniq`). So the good set is open and closed, with
one joint lift over it (`join1`). (4) `join2`: let `T` be open, and let the lift be given on a set `S` with connected slices that contains all `λ` outside a compact set, locally uniformly in `v`. Around each parameter take `Ω` with the lift given outside `Ω` (`dom_local`); by (3) the good
parameters are open and closed. The parameter space is connected and one parameter is good, so all are good, and the lifts glue by uniqueness. (5) `join3`: the regular points of the reflection group are the set where the product of the root forms is not 0, and the frames there are a flat structure (`flatW`), so (4)
applies. (6) `join4`: the case of the family with the coordinates `v_j` and `λ v_j` for the two colours, with `v` in the positive orthant and `Re λ > 0`. The values near a point span the space, so the frame along the family is unique (`frame_eq`), and the slices are connected (`slice_conn`). `rlift_eq` is (1) for the
regular points.

FIDELITY. A support file. It states no printed result. The word "statement" with a number in the comments below counts the steps of this file. The lifts on the boundary and at one parameter are hypotheses.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter Set

namespace CLJOIN

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFrame)

section Def

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A FLAT STRUCTURE on the set `U` of the complex space `E`, with values in `F`. `Fr z g` reads: `g` is a frame at the point `z`; then `z` is in `U`. Near each point `z₀` of `U` there is one map `g₀` such that for all `z` near `z₀`:
`z` is in `U`, `g₀` is holomorphic at `z` with an invertible derivative, and the frames at `z` are exactly the germs at `z` of the maps `T ∘ g₀`, `T` an invertible linear map of `F`. -/
def IsFlatStr (U : Set E) (Fr : E → (E → F) → Prop) : Prop :=
  (∀ z g, Fr z g → z ∈ U) ∧ ∀ z₀ ∈ U, ∃ g₀ : E → F, ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ AnalyticAt ℂ g₀ z ∧ (fderiv ℂ g₀ z).IsInvertible ∧ ∀ g, Fr z g ↔ ∃ T : F ≃L[ℂ] F, g =ᶠ[𝓝 z] fun w => T (g₀ w)

/-- `(x, M)` is a FLAT LIFT of the map `Q : P → F` on the set `S` of parameters: `x : P → E` is continuous on `S`, and near each `p ∈ S` there is one frame `g` at `x(p)` such that `g(x(p')) = Q(p')` and `Dg(x(p')) = M(p')` for all `p' ∈ S` near `p`.
So `M` is the derivative of the frame that is carried along `x`. -/
def IsLift (Fr : E → (E → F) → Prop) {P : Type*} [TopologicalSpace P] (Q : P → F) (S : Set P) (x : P → E) (M : P → E →L[ℂ] F) : Prop :=
  ∀ p ∈ S, ContinuousWithinAt x S p ∧ ∃ g, Fr (x p) g ∧ ∀ᶠ p' in 𝓝[S] p, g (x p') = Q p' ∧ fderiv ℂ g (x p') = M p'

/-- The good parameters: the lift `(x, M)` of `Q(v, ·)` on the boundary of `Ω` extends to a lift on the closure of `Ω`. -/
def Good (Fr : E → (E → F) → Prop) {V Λ : Type*} [TopologicalSpace V] [TopologicalSpace Λ] (Q : V × Λ → F) (Ω : Set Λ) (x : V × Λ → E) (M : V × Λ → E →L[ℂ] F) : Set V :=
  {v | ∃ x₁ M₁, IsLift Fr (fun l => Q (v, l)) (closure Ω) x₁ M₁ ∧ ∀ l ∈ frontier Ω, x₁ l = x (v, l) ∧ M₁ l = M (v, l)}

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def IsRLift (cs : CoxeterSystem M W) (χ : Bicolouring cs) {P : Type*} [TopologicalSpace P] (Q : P → B → ℂ) (S : Set P) (x : P → Reg cs) (N : P → (B → ℂ) →L[ℂ] (B → ℂ)) : Prop :=
  ∀ p ∈ S, ContinuousWithinAt x S p ∧ ∃ g, IsFrame cs χ g (x p) ∧ ∀ᶠ p' in 𝓝[S] p, g (vc cs (x p').1) = Q p' ∧ fderiv ℂ g (vc cs (x p').1) = N p'

/-- The family of BASE: `Q_v(λ) = (v_j` for black `j`, `λ v_j` for white `j)`. -/
def Qb {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = true then (p.1 j : ℂ) else p.2 * (p.1 j : ℂ)

end Def

end CLJOIN

open Topology Filter Set

namespace CLJOIN

section Loc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {U : Set E} {Fr : E → (E → F) → Prop} {P : Type*} [TopologicalSpace P] {Q : P → F} {S : Set P} {x : P → E} {M : P → E →L[ℂ] F} {p : P}

/-- the condition of a flat lift at one point -/
def At (Fr : E → (E → F) → Prop) (Q : P → F) (S : Set P) (x : P → E) (M : P → E →L[ℂ] F) (p : P) : Prop :=
  ContinuousWithinAt x S p ∧ ∃ g, Fr (x p) g ∧ ∀ᶠ p' in 𝓝[S] p, g (x p') = Q p' ∧ fderiv ℂ g (x p') = M p'

/-- a chart of the flat structure: an open set `O` with one reference frame `g₀`, injective on `O` with a holomorphic inverse `H⁻¹` -/
structure Ch (U : Set E) (Fr : E → (E → F) → Prop) (O : Set E) (g₀ : E → F) (H : OpenPartialHomeomorph E F) : Prop where
  op : IsOpen O
  src : O ⊆ H.source
  eq : ∀ z, H z = g₀ z
  an : ∀ z ∈ O, AnalyticAt ℂ g₀ z
  inv : ∀ z ∈ O, (fderiv ℂ g₀ z).IsInvertible
  sub : O ⊆ U
  fr : ∀ z ∈ O, ∀ g, Fr z g ↔ ∃ T : F ≃L[ℂ] F, g =ᶠ[𝓝 z] fun w => T (g₀ w)

theorem chart (h : IsFlatStr U Fr) {z₀ : E} (hz : z₀ ∈ U) : ∃ O g₀ H, z₀ ∈ O ∧ Ch U Fr O g₀ H := by
  obtain ⟨g₀, hg⟩ := h.2 z₀ hz
  obtain ⟨O, hO, ho, h0⟩ := eventually_nhds_iff.1 hg
  obtain ⟨-, h1, ⟨e, he⟩, -⟩ := hO z₀ h0
  have h2 : HasStrictFDerivAt g₀ (e : E →L[ℂ] F) z₀ := by rw [he]; exact h1.hasStrictFDerivAt
  refine ⟨O ∩ (h2.toOpenPartialHomeomorph g₀).source, g₀, h2.toOpenPartialHomeomorph g₀, ⟨h0, h2.mem_toOpenPartialHomeomorph_source⟩, ?_⟩
  exact ⟨ho.inter (h2.toOpenPartialHomeomorph g₀).open_source, inter_subset_right, fun z => rfl, fun z hz => (hO z hz.1).2.1, fun z hz => (hO z hz.1).2.2.1,
    fun z hz => (hO z hz.1).1, fun z hz => (hO z hz.1).2.2.2⟩

variable {O : Set E} {g₀ : E → F} {H : OpenPartialHomeomorph E F}

/-- in a chart: a lift is `Q = T g₀(x)`, `M = T Dg₀(x)` with one `T` near `p` -/
theorem at_chart (hc : Ch U Fr O g₀ H) (h : At Fr Q S x M p) (hp : x p ∈ O) :
    ∃ T : F ≃L[ℂ] F, ∀ᶠ p' in 𝓝[S] p, x p' ∈ O ∧ Q p' = T (g₀ (x p')) ∧ M p' = (T : F →L[ℂ] F) ∘L fderiv ℂ g₀ (x p') := by
  obtain ⟨h1, g, hg, h2⟩ := h
  obtain ⟨T, hT⟩ := (hc.fr _ hp g).1 hg
  refine ⟨T, ?_⟩
  have h3 : ∀ᶠ z in 𝓝 (x p), z ∈ O ∧ g =ᶠ[𝓝 z] fun w => T (g₀ w) := (hc.op.eventually_mem hp).and hT.eventually_nhds
  filter_upwards [h2, h1.eventually h3] with p' h4 h5
  refine ⟨h5.1, by rw [← h4.1, h5.2.self_of_nhds], ?_⟩
  rw [← h4.2, h5.2.fderiv_eq]
  exact (T : F →L[ℂ] F).hasFDerivAt.comp _ (hc.an _ h5.1).differentiableAt.hasFDerivAt |>.fderiv

/-- the converse -/
theorem at_of (hc : Ch U Fr O g₀ H) (hx : ContinuousWithinAt x S p) (hp : x p ∈ O) (T : F ≃L[ℂ] F)
    (h : ∀ᶠ p' in 𝓝[S] p, Q p' = T (g₀ (x p')) ∧ M p' = (T : F →L[ℂ] F) ∘L fderiv ℂ g₀ (x p')) : At Fr Q S x M p := by
  refine ⟨hx, fun w => T (g₀ w), (hc.fr _ hp _).2 ⟨T, EventuallyEq.rfl⟩, ?_⟩
  filter_upwards [h, hx.eventually (hc.op.mem_nhds hp)] with p' h4 h5
  refine ⟨h4.1.symm, ?_⟩
  rw [h4.2]
  exact (T : F →L[ℂ] F).hasFDerivAt.comp _ (hc.an _ h5).differentiableAt.hasFDerivAt |>.fderiv

theorem at_mem (hs : IsFlatStr U Fr) (h : At Fr Q S x M p) : x p ∈ U := by
  obtain ⟨-, g, hg, -⟩ := h
  exact hs.1 _ _ hg

theorem equiv_ext {T T' : F →L[ℂ] F} {D : E →L[ℂ] F} (hD : D.IsInvertible) (h : T ∘L D = T' ∘L D) : T = T' := by
  obtain ⟨e, rfl⟩ := hD
  ext w
  have := congrArg (fun L : E →L[ℂ] F => L (e.symm w)) h
  simpa using this

/-- a lift is unique near each point where it is given -/
theorem at_uniq (hs : IsFlatStr U Fr) {x' : P → E} {M' : P → E →L[ℂ] F} (hp : p ∈ S) (h : At Fr Q S x M p) (h' : At Fr Q S x' M' p) (hx : x p = x' p) (hM : M p = M' p) :
    ∀ᶠ p' in 𝓝[S] p, x p' = x' p' ∧ M p' = M' p' := by
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (at_mem hs h)
  obtain ⟨T, hT⟩ := at_chart hc h h0
  obtain ⟨T', hT'⟩ := at_chart hc h' (hx ▸ h0)
  have h1 := (hT.self_of_nhdsWithin hp).2.2
  have h2 := (hT'.self_of_nhdsWithin hp).2.2
  rw [hM, hx] at h1
  have h3 : T = T' := ContinuousLinearEquiv.coe_injective (equiv_ext (hc.inv _ (hx ▸ h0)) (h1.symm.trans h2))
  subst h3
  filter_upwards [hT, hT'] with p' h4 h5
  have h6 : x p' = x' p' := by
    refine H.injOn (hc.src h4.1) (hc.src h5.1) ?_
    rw [hc.eq, hc.eq]
    exact T.injective (h4.2.1.symm.trans h5.2.1)
  exact ⟨h6, by rw [h4.2.2, h5.2.2, h6]⟩

/-- pull-back of a lift -/
theorem At.comp {P' : Type*} [TopologicalSpace P'] {f : P' → P} {S' : Set P'} {q : P'} (h : At Fr Q S x M (f q)) (hf : ContinuousWithinAt f S' q) (hm : MapsTo f S' S) :
    At Fr (Q ∘ f) S' (x ∘ f) (M ∘ f) q := by
  obtain ⟨h1, g, hg, h2⟩ := h
  have h3 : Tendsto f (𝓝[S'] q) (𝓝[S] (f q)) := hf.tendsto_nhdsWithin hm
  exact ⟨h1.comp hf hm, g, hg, h3.eventually h2⟩

theorem At.mono {S' : Set P} (h : At Fr Q S x M p) (hS : S' ⊆ S) : At Fr Q S' x M p := h.comp (f := id) continuousWithinAt_id fun _ h => hS h

theorem At.congr {x' : P → E} {M' : P → E →L[ℂ] F} (h : At Fr Q S x M p) (hp : p ∈ S) (he : ∀ᶠ p' in 𝓝[S] p, x p' = x' p' ∧ M p' = M' p') : At Fr Q S x' M' p := by
  obtain ⟨h1, g, hg, h2⟩ := h
  have h3 := (he.self_of_nhdsWithin hp).1
  refine ⟨h1.congr_of_eventuallyEq (he.mono fun _ h => h.1.symm) h3.symm, g, h3 ▸ hg, ?_⟩
  filter_upwards [h2, he] with p' h4 h5
  rw [← h5.1, ← h5.2]; exact h4

theorem at_cont (hs : IsFlatStr U Fr) (hp : p ∈ S) (h : At Fr Q S x M p) : ContinuousWithinAt M S p ∧ (M p).IsInvertible := by
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (at_mem hs h)
  obtain ⟨T, hT⟩ := at_chart hc h h0
  have h1 := (hT.self_of_nhdsWithin hp).2.2
  constructor
  · have h2 : ContinuousAt (fun z => (T : F →L[ℂ] F) ∘L fderiv ℂ g₀ z) (x p) := continuousAt_const.clm_comp (hc.an _ h0).fderiv.continuousAt
    exact (h2.comp_continuousWithinAt h.1).congr_of_eventuallyEq (hT.mono fun _ h => h.2.2) h1
  · obtain ⟨e, he⟩ := hc.inv _ h0
    exact ⟨e.trans T, by rw [h1, ← he]; rfl⟩

/-- if `Q` is continuous on `S`, then the condition at `p` gives the condition at the points of `S` near `p` -/
theorem at_open (hs : IsFlatStr U Fr) (hQ : ContinuousOn Q S) (hp : p ∈ S) (h : At Fr Q S x M p) : ∀ᶠ p' in 𝓝[S] p, At Fr Q S x M p' := by
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (at_mem hs h)
  obtain ⟨T, hT⟩ := at_chart hc h h0
  filter_upwards [eventually_eventually_nhdsWithin.2 hT, self_mem_nhdsWithin] with p' h1 h2
  have h3 := h1.self_of_nhdsWithin h2
  have h4 : ∀ᶠ q in 𝓝[S] p', x q = H.symm (T.symm (Q q)) := h1.mono fun q hq => by
    rw [hq.2.1, T.symm_apply_apply, ← hc.eq, H.left_inv (hc.src hq.1)]
  refine at_of hc ?_ h3.1 T (h1.mono fun _ h => h.2)
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h4 (h4.self_of_nhdsWithin h2)
  have h5 : ContinuousAt H.symm (T.symm (Q p')) := by
    refine H.continuousAt_symm ?_
    rw [h3.2.1, T.symm_apply_apply, ← hc.eq]
    exact H.map_source (hc.src h3.1)
  exact ContinuousAt.comp_continuousWithinAt (f := fun q => T.symm (Q q)) h5 (T.symm.continuous.continuousAt.comp_continuousWithinAt (hQ p' h2))

/-- the lift of `Q` near `p₀` by the inverse of a frame -/
theorem at_ex (hs : IsFlatStr U Fr) {p₀ : P} (hp₀ : p₀ ∈ S) (hQ : ContinuousWithinAt Q S p₀) {P' : Type*} [TopologicalSpace P'] {f : P' → P} {S' : Set P'} {q : P'} (hq : q ∈ S') (hf : f q = p₀)
    {x₀ : P' → E} {M₀ : P' → E →L[ℂ] F} (h : At Fr (Q ∘ f) S' x₀ M₀ q) :
    ∃ x M, At Fr Q S x M p₀ ∧ ∀ᶠ q' in 𝓝[S'] q, x (f q') = x₀ q' ∧ M (f q') = M₀ q' := by
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (at_mem hs h)
  obtain ⟨T, hT⟩ := at_chart hc h h0
  have h1 := hT.self_of_nhdsWithin hq
  have h2 : T.symm (Q p₀) = H (x₀ q) := by rw [← hf, hc.eq]; exact (T.symm_apply_eq).2 h1.2.1
  have h3 : T.symm (Q p₀) ∈ H.target := h2 ▸ H.map_source (hc.src h0)
  have h4 : H.symm (T.symm (Q p₀)) = x₀ q := by rw [h2, H.left_inv (hc.src h0)]
  have h5 : ContinuousWithinAt (fun p => T.symm (Q p)) S p₀ := T.symm.continuous.continuousAt.comp_continuousWithinAt hQ
  refine ⟨fun p => H.symm (T.symm (Q p)), fun p => (T : F →L[ℂ] F) ∘L fderiv ℂ g₀ (H.symm (T.symm (Q p))), ?_, ?_⟩
  · refine at_of hc (ContinuousAt.comp_continuousWithinAt (f := fun p => T.symm (Q p)) (H.continuousAt_symm h3) h5) (by simpa only [h4] using h0) T ?_
    filter_upwards [h5.eventually (H.open_target.mem_nhds h3)] with p hp
    exact ⟨by rw [← hc.eq, H.right_inv hp, T.apply_symm_apply], rfl⟩
  · filter_upwards [hT] with q' h6
    have h7 : H.symm (T.symm (Q (f q'))) = x₀ q' := by
      have : Q (f q') = T (g₀ (x₀ q')) := h6.2.1
      rw [this, T.symm_apply_apply, ← hc.eq, H.left_inv (hc.src h6.1)]
    exact ⟨h7, by rw [h7]; exact h6.2.2.symm⟩

end Loc

end CLJOIN

open Topology Filter Set

namespace CLJOIN

section Glue

variable {J V Λ : Type*} [TopologicalSpace V] [PseudoMetricSpace Λ] {C : Set Λ} {v₀ : V}

theorem nh_slice {v : V} {l : Λ} : 𝓝[(univ : Set V) ×ˢ C] (v, l) = 𝓝 v ×ˢ 𝓝[C] l := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]

/-- Gluing near `{v₀} × C`, `C` compact, for a local property `L` of maps into any type: if two maps with `L` at `p` that are equal at `p` are equal near `p`, then local maps along `{v₀} × C` with the values `j₀` glue to one map near `{v₀} × C`. -/
theorem glue [Nonempty J] (hC : IsCompact C) (L : (V × Λ → J) → V × Λ → Prop)
    (hcongr : ∀ j j' p, p ∈ (univ : Set V) ×ˢ C → L j p → j =ᶠ[𝓝[univ ×ˢ C] p] j' → L j' p)
    (hopen : ∀ j p, p ∈ (univ : Set V) ×ˢ C → L j p → ∀ᶠ p' in 𝓝[univ ×ˢ C] p, L j p')
    (huniq : ∀ j j' p, p ∈ (univ : Set V) ×ˢ C → L j p → L j' p → j p = j' p → j =ᶠ[𝓝[univ ×ˢ C] p] j')
    (j₀ : Λ → J) (h₀ : ∀ l ∈ C, ∃ j, L j (v₀, l) ∧ ∀ᶠ l' in 𝓝[C] l, j (v₀, l') = j₀ l') :
    ∃ j, (∀ᶠ v in 𝓝 v₀, ∀ l ∈ C, L j (v, l)) ∧ ∀ l ∈ C, j (v₀, l) = j₀ l := by
  classical
  have h1 : ∀ l ∈ C, ∃ (j : V × Λ → J) (r : ℝ), 0 < r ∧ (∀ᶠ v in 𝓝 v₀, ∀ l' ∈ C, dist l' l < 2 * r → L j (v, l')) ∧ ∀ l' ∈ C, dist l' l < 2 * r → j (v₀, l') = j₀ l' := by
    intro l hl
    obtain ⟨j, hj, hj0⟩ := h₀ l hl
    have h2 := hopen j _ ⟨mem_univ _, hl⟩ hj
    rw [nh_slice, eventually_prod_iff] at h2
    obtain ⟨pa, ha, pb, hb, hab⟩ := h2
    obtain ⟨r, hr, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hb.and hj0)
    refine ⟨j, r / 2, by positivity, ha.mono fun v hv l' hl' hd => hab hv (h3 ⟨?_, hl'⟩).1, fun l' hl' hd => (h3 ⟨?_, hl'⟩).2⟩ <;>
    · rw [Metric.mem_ball]; linarith
  choose! j r hr hL hj0 using h1
  obtain ⟨t, htC, ht⟩ := hC.elim_nhds_subcover (fun l => Metric.ball l (r l)) fun l hl => Metric.ball_mem_nhds l (hr l hl)
  have h2 : ∀ l ∈ C, ∃ i ∈ t, dist l i < r i := fun l hl => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hl)
    exact ⟨i, hi, h⟩
  choose! i hit hid using h2
  have h3 : ∀ a ∈ t, ∀ b ∈ t, ∀ᶠ v in 𝓝 v₀, ∀ l ∈ C ∩ (Metric.closedBall a (r a) ∩ Metric.closedBall b (r b)), ∀ᶠ p in 𝓝[univ ×ˢ C] (v, l), j a p = j b p := by
    intro a ha b hb
    have hK : IsCompact (C ∩ (Metric.closedBall a (r a) ∩ Metric.closedBall b (r b))) := hC.inter_right (Metric.isClosed_closedBall.inter Metric.isClosed_closedBall)
    refine (hK.eventually_forall_of_forall_eventually (P := fun v l => l ∈ C → ∀ᶠ p in 𝓝[univ ×ˢ C] (v, l), j a p = j b p) fun l hl => ?_).mono fun v hv l hl => hv l hl hl.1
    have hda : dist l a < 2 * r a := lt_of_le_of_lt hl.2.1 (by linarith [hr a (htC a ha)])
    have hdb : dist l b < 2 * r b := lt_of_le_of_lt hl.2.2 (by linarith [hr b (htC b hb)])
    have h4 := huniq (j a) (j b) (v₀, l) ⟨mem_univ _, hl.1⟩ ((hL a (htC a ha)).self_of_nhds l hl.1 hda) ((hL b (htC b hb)).self_of_nhds l hl.1 hdb)
      ((hj0 a (htC a ha) l hl.1 hda).trans (hj0 b (htC b hb) l hl.1 hdb).symm)
    have h5 := eventually_eventually_nhdsWithin.2 h4
    filter_upwards [eventually_nhdsWithin_iff.1 h5] with p hp hpC
    exact hp ⟨mem_univ _, hpC⟩
  refine ⟨fun p => j (i p.2) p, ?_, fun l hl => hj0 _ (htC _ (hit l hl)) l hl (by linarith [hid l hl, hr _ (htC _ (hit l hl))])⟩
  have h6 : ∀ᶠ v in 𝓝 v₀, ∀ a ∈ t, ∀ b ∈ t, ∀ l ∈ C ∩ (Metric.closedBall a (r a) ∩ Metric.closedBall b (r b)), ∀ᶠ p in 𝓝[univ ×ˢ C] (v, l), j a p = j b p :=
    (Filter.eventually_all_finset t).2 fun a ha => (Filter.eventually_all_finset t).2 fun b hb => h3 a ha b hb
  have h7 : ∀ᶠ v in 𝓝 v₀, ∀ a ∈ t, ∀ l' ∈ C, dist l' a < 2 * r a → L (j a) (v, l') := (Filter.eventually_all_finset t).2 fun a ha => hL a (htC a ha)
  filter_upwards [h6, h7] with v hv hv' l hl
  have hi := hit l hl
  refine hcongr (j (i l)) _ _ ⟨mem_univ _, hl⟩ (hv' _ hi l hl (by linarith [hid l hl, hr _ (htC _ hi)])) ?_
  have h8 : ∀ᶠ p : V × Λ in 𝓝[univ ×ˢ C] (v, l), ∀ b ∈ t, dist p.2 b < r b → j (i l) p = j b p := by
    refine (Filter.eventually_all_finset t).2 fun b hb => ?_
    by_cases hlb : dist l b ≤ r b
    · exact (hv _ hi b hb l ⟨hl, (hid l hl).le, hlb⟩).mono fun p hp _ => hp
    · have h9 : ∀ᶠ p : V × Λ in 𝓝 (v, l), r b < dist p.2 b := (continuous_snd.dist continuous_const).continuousAt.eventually (lt_mem_nhds (not_le.1 hlb))
      exact (h9.filter_mono nhdsWithin_le_nhds).mono fun p hp h => absurd h hp.not_gt
  filter_upwards [h8, self_mem_nhdsWithin] with p hp hpC
  exact hp _ (hit _ hpC.2) (hid _ hpC.2)

end Glue

section Open

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {U : Set E} {Fr : E → (E → F) → Prop} {V Λ : Type*} [TopologicalSpace V] [PseudoMetricSpace Λ] {Q : V × Λ → F} {C : Set Λ} {v₀ : V}

/-- a lift over the compact set `{v₀} × C` extends to a lift over `W × C`, `W` a neighbourhood of `v₀` -/
theorem lift_near (hs : IsFlatStr U Fr) (hC : IsCompact C) (hQ : ContinuousOn Q (univ ×ˢ C)) {x₀ : Λ → E} {M₀ : Λ → E →L[ℂ] F} (h₀ : IsLift Fr (fun l => Q (v₀, l)) C x₀ M₀) :
    ∃ x M, (∀ᶠ v in 𝓝 v₀, ∀ l ∈ C, At Fr Q (univ ×ˢ C) x M (v, l)) ∧ ∀ l ∈ C, x (v₀, l) = x₀ l ∧ M (v₀, l) = M₀ l := by
  obtain ⟨j, h1, h2⟩ := glue (v₀ := v₀) hC (fun (j : V × Λ → E × (E →L[ℂ] F)) p => At Fr Q (univ ×ˢ C) (fun p => (j p).1) (fun p => (j p).2) p)
    (fun j j' p hp h he => At.congr h hp (he.mono fun q hq => ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩))
    (fun j p hp h => at_open hs hQ hp h)
    (fun j j' p hp h h' he => (at_uniq hs hp h h' (congrArg Prod.fst he) (congrArg Prod.snd he)).mono fun q hq => Prod.ext hq.1 hq.2)
    (fun l => (x₀ l, M₀ l)) (fun l hl => by
      obtain ⟨x, M, h3, h4⟩ := at_ex hs (S := univ ×ˢ C) (p₀ := (v₀, l)) ⟨mem_univ _, hl⟩ (hQ _ ⟨mem_univ _, hl⟩) (f := fun l => (v₀, l)) hl rfl (h₀ l hl)
      exact ⟨fun p => (x p, M p), h3, h4.mono fun l' h => Prod.ext h.1 h.2⟩)
  exact ⟨fun p => (j p).1, fun p => (j p).2, h1, fun l hl => ⟨congrArg Prod.fst (h2 l hl), congrArg Prod.snd (h2 l hl)⟩⟩

/-- two joint lifts that are equal on `{v₀} × K`, `K` compact, are equal on `{v} × K` for `v` near `v₀` -/
theorem lift_eq_near (hs : IsFlatStr U Fr) {K : Set Λ} (hK : IsCompact K) {x x' : V × Λ → E} {M M' : V × Λ → E →L[ℂ] F} (h : ∀ l ∈ K, At Fr Q (univ ×ˢ K) x M (v₀, l))
    (h' : ∀ l ∈ K, At Fr Q (univ ×ˢ K) x' M' (v₀, l)) (he : ∀ l ∈ K, x (v₀, l) = x' (v₀, l) ∧ M (v₀, l) = M' (v₀, l)) :
    ∀ᶠ v in 𝓝 v₀, ∀ l ∈ K, x (v, l) = x' (v, l) ∧ M (v, l) = M' (v, l) := by
  refine (hK.eventually_forall_of_forall_eventually (P := fun v l => l ∈ K → x (v, l) = x' (v, l) ∧ M (v, l) = M' (v, l)) fun l hl => ?_).mono fun v hv l hl => hv l hl hl
  have h1 := at_uniq (S := univ ×ˢ K) hs ⟨mem_univ _, hl⟩ (h l hl) (h' l hl) (he l hl).1 (he l hl).2
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with p hp hpK
  exact hp ⟨mem_univ _, hpK⟩

end Open

end CLJOIN

open Topology Filter Set

namespace CLJOIN

section Lim

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {U : Set E} {Fr : E → (E → F) → Prop} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

/-- the four functions of the maximum principle: `x`, `M`, `M⁻¹`, `1/π(x)` -/
noncomputable def jet (π : E → ℂ) (x : E) (M : E →L[ℂ] F) : E × (E →L[ℂ] F) × (F →L[ℂ] E) × ℂ := (x, M, M.inverse, (π x)⁻¹)

theorem inv_cda {M : E →L[ℂ] F} (hM : M.IsInvertible) : ContDiffAt ℂ 1 (ContinuousLinearMap.inverse : (E →L[ℂ] F) → (F →L[ℂ] E)) M := by
  obtain ⟨e, rfl⟩ := hM
  exact contDiffAt_map_inverse e

theorem jet_cont {P : Type*} [TopologicalSpace P] {π : E → ℂ} (hπ : Continuous π) {x : P → E} {M : P → E →L[ℂ] F} {S : Set P} {p : P} (hx : ContinuousWithinAt x S p) (hM : ContinuousWithinAt M S p)
    (h1 : (M p).IsInvertible) (h2 : π (x p) ≠ 0) : ContinuousWithinAt (fun p => jet π (x p) (M p)) S p :=
  hx.prodMk (hM.prodMk ((ContinuousAt.comp_continuousWithinAt (f := M) (inv_cda h1).continuousAt hM).prodMk
    ((ContinuousAt.comp_continuousWithinAt (f := x) hπ.continuousAt hx).inv₀ h2)))

theorem jet_diff {π : E → ℂ} (hπ : Differentiable ℂ π) {x : Λ → E} {M : Λ → E →L[ℂ] F} {l : Λ} (hx : DifferentiableAt ℂ x l) (hM : DifferentiableAt ℂ M l)
    (h1 : (M l).IsInvertible) (h2 : π (x l) ≠ 0) : DifferentiableAt ℂ (fun l => jet π (x l) (M l)) l :=
  hx.prodMk (hM.prodMk ((DifferentiableAt.comp l (f := M) ((inv_cda h1).differentiableAt one_ne_zero) hM).prodMk
    ((DifferentiableAt.comp l (f := x) (hπ _) hx).inv h2)))

/-- a lift of a holomorphic map is holomorphic -/
theorem at_diff (hs : IsFlatStr U Fr) {q : Λ → F} {S : Set Λ} {x : Λ → E} {M : Λ → E →L[ℂ] F} {l : Λ} (h : At Fr q S x M l) (hS : S ∈ 𝓝 l) (hq : DifferentiableAt ℂ q l) :
    DifferentiableAt ℂ x l ∧ DifferentiableAt ℂ M l := by
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (at_mem hs h)
  obtain ⟨T, hT⟩ := at_chart hc h h0
  rw [nhdsWithin_eq_nhds.2 hS] at hT
  have h1 := hT.self_of_nhds
  have h2 : T.symm (q l) = H (x l) := by rw [hc.eq]; exact (T.symm_apply_eq).2 h1.2.1
  have h3 : T.symm (q l) ∈ H.target := h2 ▸ H.map_source (hc.src h0)
  have h4 : H.symm (T.symm (q l)) = x l := by rw [h2, H.left_inv (hc.src h0)]
  have h5 : DifferentiableAt ℂ x l := by
    obtain ⟨e, he⟩ := hc.inv _ h0
    have hH : (H : E → F) = g₀ := funext hc.eq
    have h6 : HasFDerivAt H (e : E →L[ℂ] F) (H.symm (T.symm (q l))) := by
      rw [h4, he, hH]; exact (hc.an _ h0).differentiableAt.hasFDerivAt
    have h7 : DifferentiableAt ℂ (fun l => H.symm (T.symm (q l))) l :=
      DifferentiableAt.comp l (f := fun l => T.symm (q l)) (H.hasFDerivAt_symm h3 h6).differentiableAt (T.symm.differentiableAt.comp l hq)
    refine h7.congr_of_eventuallyEq (hT.mono fun l' hl' => ?_)
    show x l' = H.symm (T.symm (q l'))
    rw [hl'.2.1, T.symm_apply_apply, ← hc.eq, H.left_inv (hc.src hl'.1)]
  refine ⟨h5, ?_⟩
  have h8 : DifferentiableAt ℂ (fun l => (T : F →L[ℂ] F) ∘L fderiv ℂ g₀ (x l)) l :=
    (differentiableAt_const _).clm_comp (DifferentiableAt.comp l (f := x) (hc.an _ h0).fderiv.differentiableAt h5)
  exact h8.congr_of_eventuallyEq (hT.mono fun l' hl' => hl'.2.2)

theorem lift_dcc {π : E → ℂ} (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) {q : Λ → F} {Ω : Set Λ} (hΩ : IsOpen Ω) (hq : DifferentiableOn ℂ q Ω) {x : Λ → E} {M : Λ → E →L[ℂ] F}
    (h : IsLift Fr q (closure Ω) x M) : DiffContOnCl ℂ (fun l => jet π (x l) (M l)) Ω := by
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · have h1 : At Fr q (closure Ω) x M l := h l (subset_closure hl)
    obtain ⟨h2, h3⟩ := at_diff hs h1 (mem_of_superset (hΩ.mem_nhds hl) subset_closure) ((hq l hl).differentiableAt (hΩ.mem_nhds hl))
    exact (jet_diff hπ h2 h3 (at_cont hs (subset_closure hl) h1).2 (at_mem hs h1)).differentiableWithinAt
  · have h1 : At Fr q (closure Ω) x M l := h l hl
    obtain ⟨h2, h3⟩ := at_cont hs hl h1
    exact jet_cont hπ.continuous h1.1 h2 h3 (at_mem hs h1)

/-- a function that is locally constant along a preconnected set is constant on it -/
theorem const_of_loc {X Y : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f : X → Y} (h : ∀ a ∈ s, ∀ᶠ b in 𝓝[s] a, f b = f a) {a b : X} (ha : a ∈ s) (hb : b ∈ s) : f a = f b :=
  hs.induction₂ (fun a b => f a = f b) (fun a ha => (h a ha).mono fun b hb => hb.symm) (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) ha hb

theorem tcomp {V : Type*} {φ : Filter V} {a' : V → E →L[ℂ] F} {b : V → F →L[ℂ] E} {A : E →L[ℂ] F} {b₀ : F →L[ℂ] E} (h : Tendsto a' φ (𝓝 A)) (h' : Tendsto b φ (𝓝 b₀)) :
    Tendsto (fun u => a' u ∘L b u) φ (𝓝 (A ∘L b₀)) :=
  ((continuous_fst.clm_comp continuous_snd).tendsto (A, b₀)).comp (h.prodMk_nhds h')

theorem tapp {V : Type*} {φ : Filter V} {a : V → F →L[ℂ] F} {b : V → F} {A : F →L[ℂ] F} {b₀ : F} (h : Tendsto a φ (𝓝 A)) (h' : Tendsto b φ (𝓝 b₀)) :
    Tendsto (fun u => a u (b u)) φ (𝓝 (A b₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto (A, b₀)).comp (h.prodMk_nhds h')

/-- **the limit of lifts is a lift**: uniform convergence of `x`, pointwise convergence of `M` and `Q` on the closure of the open set `Ω`, and the limit is a lift along the boundary -/
theorem lim_lift (hs : IsFlatStr U Fr) {Ω : Set Λ} (hΩ : IsOpen Ω) {V : Type*} {φ : Filter V} [NeBot φ] {q : V → Λ → F} {xx : V → Λ → E} {MM : V → Λ → E →L[ℂ] F} (hL : ∀ᶠ u in φ, IsLift Fr (q u) (closure Ω) (xx u) (MM u))
    {q₁ : Λ → F} {x : Λ → E} {M : Λ → E →L[ℂ] F} (hx : TendstoUniformlyOn xx x φ (closure Ω)) (hxc : ContinuousOn x (closure Ω)) (hMc : ContinuousOn M (closure Ω)) (hM : ∀ l ∈ closure Ω, Tendsto (fun u => MM u l) φ (𝓝 (M l)))
    (hq : ∀ l ∈ closure Ω, Tendsto (fun u => q u l) φ (𝓝 (q₁ l))) (hU : ∀ l ∈ closure Ω, x l ∈ U ∧ (M l).IsInvertible) (hb : IsLift Fr q₁ (frontier Ω) x M) : IsLift Fr q₁ (closure Ω) x M := by
  intro l₀ hl₀
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (hU l₀ hl₀).1
  obtain ⟨r, hr, h1, h2⟩ : ∃ r > 0, (∀ l ∈ Metric.ball l₀ r ∩ closure Ω, x l ∈ O) ∧ ∀ᶠ u in φ, ∀ l ∈ Metric.ball l₀ r ∩ closure Ω, xx u l ∈ O := by
    obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 hc.op _ h0
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 ((hxc l₀ hl₀).eventually (Metric.ball_mem_nhds (x l₀) (half_pos hρ)))
    refine ⟨r, hr, fun l hl => h3 (Metric.ball_subset_ball (by linarith) (h4 hl)), ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hx _ (half_pos hρ)] with u hu l hl
    refine h3 (Metric.mem_ball.2 ?_)
    have h5 : dist (x l) (x l₀) < ρ / 2 := h4 hl
    have h6 := hu l hl.2
    rw [dist_comm] at h6
    linarith [dist_triangle (xx u l) (x l) (x l₀)]
  let τ : Λ → F →L[ℂ] F := fun l => M l ∘L (fderiv ℂ g₀ (x l)).inverse
  let ττ : V → Λ → F →L[ℂ] F := fun u l => MM u l ∘L (fderiv ℂ g₀ (xx u l)).inverse
  have hinv : ∀ {D : E →L[ℂ] F} {L : F →L[ℂ] F}, D.IsInvertible → (L ∘L D) ∘L D.inverse = L := by
    rintro _ L ⟨e, rfl⟩
    ext w; simp
  have hinv' : ∀ {D L : E →L[ℂ] F}, D.IsInvertible → (L ∘L D.inverse) ∘L D = L := by
    rintro _ L ⟨e, rfl⟩
    ext w; simp
  have hDc : ∀ z ∈ O, ContinuousAt (fun z => (fderiv ℂ g₀ z).inverse) z := fun z hz =>
    ContinuousAt.comp (f := fun z => fderiv ℂ g₀ z) (inv_cda (hc.inv z hz)).continuousAt (hc.an z hz).fderiv.continuousAt
  have hτlim : ∀ l ∈ Metric.ball l₀ r ∩ closure Ω, Tendsto (fun u => ττ u l) φ (𝓝 (τ l)) := fun l hl =>
    tcomp (hM l hl.2) ((hDc _ (h1 l hl)).tendsto.comp (hx.tendsto_at hl.2))
  have hτc : ContinuousOn τ (Metric.ball l₀ r ∩ closure Ω) := fun l hl =>
    ((hMc l hl.2).mono inter_subset_right).clm_comp (ContinuousAt.comp_continuousWithinAt (f := x) (hDc _ (h1 l hl)) ((hxc l hl.2).mono inter_subset_right))
  have hττ : ∀ u, IsLift Fr (q u) (closure Ω) (xx u) (MM u) → ∀ l ∈ closure Ω, xx u l ∈ O → (∀ᶠ l' in 𝓝[closure Ω] l, ττ u l' = ττ u l) ∧ q u l = ττ u l (g₀ (xx u l)) := by
    intro u hu l hl hlO
    obtain ⟨T, hT⟩ := at_chart hc (hu l hl) hlO
    have h3 : ∀ᶠ l' in 𝓝[closure Ω] l, ττ u l' = (T : F →L[ℂ] F) ∧ q u l' = T (g₀ (xx u l')) := hT.mono fun l' h => ⟨by
      show MM u l' ∘L _ = _
      rw [h.2.2, hinv (hc.inv _ h.1)], h.2.1⟩
    have h4 := h3.self_of_nhdsWithin hl
    exact ⟨h3.mono fun l' h => h.1.trans h4.1.symm, by rw [h4.1]; exact h4.2⟩
  have hball : ∀ l ∈ Metric.ball l₀ r ∩ Ω, ∀ᶠ l' in 𝓝 l, τ l' = τ l := by
    intro l hl
    obtain ⟨s, hs0, h3⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.inter hΩ) l hl
    have h4 : Metric.ball l s ⊆ Metric.ball l₀ r ∩ closure Ω := h3.trans (inter_subset_inter_right _ subset_closure)
    filter_upwards [Metric.ball_mem_nhds l hs0] with l' hl'
    have hls : l ∈ Metric.ball l s := Metric.mem_ball_self hs0
    refine tendsto_nhds_unique (hτlim l' (h4 hl')) ((hτlim l (h4 hls)).congr' ?_)
    filter_upwards [hL, h2] with u hu hu2
    exact const_of_loc (convex_ball l s).isPreconnected (fun a ha => (hττ u hu a (h4 ha).2 (hu2 a (h4 ha))).1.filter_mono (nhdsWithin_mono _ fun b hb => (h4 hb).2)) hls hl'
  have hQ : ∀ l ∈ Metric.ball l₀ r ∩ closure Ω, q₁ l = τ l (g₀ (x l)) := fun l hl => by
    refine tendsto_nhds_unique (hq l hl.2) ((tapp (hτlim l hl) ((hc.an _ (h1 l hl)).continuousAt.tendsto.comp (hx.tendsto_at hl.2))).congr' ?_)
    filter_upwards [hL, h2] with u hu hu2
    exact ((hττ u hu l hl.2 (hu2 l hl)).2).symm
  have hl0 : l₀ ∈ Metric.ball l₀ r ∩ closure Ω := ⟨Metric.mem_ball_self hr, hl₀⟩
  have hfin : ∀ᶠ l in 𝓝[closure Ω] l₀, τ l = τ l₀ := by
    by_cases hin : l₀ ∈ Ω
    · exact (hball l₀ ⟨hl0.1, hin⟩).filter_mono nhdsWithin_le_nhds
    · have hfr : l₀ ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hl₀, hin⟩
      obtain ⟨T, hT⟩ := at_chart hc (hb l₀ hfr) h0
      have h3 : ∀ᶠ l in 𝓝[frontier Ω] l₀, τ l = (T : F →L[ℂ] F) := hT.mono fun l' h => by
        show M l' ∘L _ = _
        rw [h.2.2, hinv (hc.inv _ h.1)]
      obtain ⟨s, hs0, h4⟩ := Metric.mem_nhdsWithin_iff.1 h3
      have h5 : ∀ l ∈ Metric.ball l₀ (min r s) ∩ frontier Ω, τ l = τ l₀ := fun l hl =>
        (h4 ⟨Metric.ball_subset_ball (min_le_right _ _) hl.1, hl.2⟩ : τ l = T).trans (h4 ⟨Metric.mem_ball_self hs0, hfr⟩ : τ l₀ = T).symm
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds l₀ (lt_min hr hs0))] with l hlC hlB
      by_contra hne
      have hlΩ : l ∈ Ω := by
        by_contra h; exact hne (h5 l ⟨hlB, by rw [hΩ.frontier_eq]; exact ⟨hlC, h⟩⟩)
      have hBr : Metric.ball l₀ (min r s) ⊆ Metric.ball l₀ r := Metric.ball_subset_ball (min_le_left _ _)
      let u : Set Λ := {a | a ∈ Metric.ball l₀ (min r s) ∩ Ω ∧ τ a = τ l}
      have huo : IsOpen u := by
        rw [isOpen_iff_mem_nhds]
        rintro a ⟨ha, hat⟩
        filter_upwards [(Metric.isOpen_ball.inter hΩ).mem_nhds ha, hball a ⟨hBr ha.1, ha.2⟩] with b hb1 hb2
        exact ⟨hb1, hb2.trans hat⟩
      have hseg : segment ℝ l l₀ ⊆ Metric.ball l₀ (min r s) := (convex_ball _ _).segment_subset hlB (Metric.mem_ball_self (lt_min hr hs0))
      have h6 : segment ℝ l l₀ ⊆ u := by
        refine (convex_segment l l₀).isPreconnected.subset_of_closure_inter_subset huo ⟨l, left_mem_segment ℝ l l₀, ⟨hlB, hlΩ⟩, rfl⟩ ?_
        rintro a ⟨hau, has⟩
        have haB := hseg has
        have huC : u ⊆ Metric.ball l₀ r ∩ closure Ω := fun b hb => ⟨hBr hb.1.1, subset_closure hb.1.2⟩
        have haC : a ∈ closure Ω := closure_mono (show u ⊆ Ω from fun b hb => hb.1.2) hau
        have hat : τ a = τ l := by
          have h7 : ContinuousWithinAt τ u a := (hτc a ⟨hBr haB, haC⟩).mono huC
          have : NeBot (𝓝[u] a) := mem_closure_iff_nhdsWithin_neBot.1 hau
          exact tendsto_nhds_unique h7 (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun b hb => hb.2.symm))
        refine ⟨⟨haB, ?_⟩, hat⟩
        by_contra h
        exact hne (hat.symm.trans (h5 a ⟨haB, by rw [hΩ.frontier_eq]; exact ⟨haC, h⟩⟩))
      exact hin (h6 (right_mem_segment ℝ l l₀)).1.2
  obtain ⟨e, he⟩ : (τ l₀).IsInvertible := by
    obtain ⟨a, ha⟩ := (hU l₀ hl₀).2
    obtain ⟨b, hb⟩ := hc.inv _ h0
    refine ⟨b.symm.trans a, ?_⟩
    show _ = M l₀ ∘L (fderiv ℂ g₀ (x l₀)).inverse
    rw [← ha, ← hb, ContinuousLinearMap.inverse_equiv]; rfl
  refine at_of hc (hxc l₀ hl₀) h0 e ?_
  filter_upwards [hfin, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds l₀ hr)] with l h3 h4 h5
  have h6 := hQ l ⟨h5, h4⟩
  rw [h3, ← he] at h6
  refine ⟨h6, ?_⟩
  rw [he, ← h3]
  exact (hinv' (hc.inv _ (h1 l ⟨h5, h4⟩))).symm

end Lim

end CLJOIN

open Topology Filter Set

namespace CLJOIN

section Join

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {Λ V : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] [Nontrivial Λ] [TopologicalSpace V]

variable {π : E → ℂ} {Fr : E → (E → F) → Prop} {Ω : Set Λ} {Q : V × Λ → F} {x : V × Λ → E} {M : V × Λ → E →L[ℂ] F}

theorem slice {K : Set Λ} {v : V} {l : Λ} (h : At Fr Q (univ ×ˢ K) x M (v, l)) : At Fr (fun l => Q (v, l)) K (fun l => x (v, l)) (fun l => M (v, l)) l :=
  At.comp (f := fun l => (v, l)) h (by fun_prop) fun l hl => ⟨mem_univ _, hl⟩

/-- two lifts on the closure of `Ω` that are equal on the boundary are equal (maximum principle) -/
theorem ext_uniq (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) (hΩ : IsOpen Ω) (hC : IsCompact (closure Ω)) {q : Λ → F} (hq : DifferentiableOn ℂ q Ω) {x₁ x₂ : Λ → E} {M₁ M₂ : Λ → E →L[ℂ] F}
    (h1 : IsLift Fr q (closure Ω) x₁ M₁) (h2 : IsLift Fr q (closure Ω) x₂ M₂) (h : ∀ l ∈ frontier Ω, x₁ l = x₂ l ∧ M₁ l = M₂ l) : ∀ l ∈ closure Ω, x₁ l = x₂ l ∧ M₁ l = M₂ l := by
  have h3 := Complex.eqOn_closure_of_eqOn_frontier (hC.isBounded.subset subset_closure) (lift_dcc hπ hs hΩ hq h1) (lift_dcc hπ hs hΩ hq h2) fun l hl => by
    show jet π _ _ = jet π _ _
    rw [(h l hl).1, (h l hl).2]
  intro l hl
  have h4 : jet π (x₁ l) (M₁ l) = jet π (x₂ l) (M₂ l) := h3 hl
  exact ⟨congrArg Prod.fst h4, congrArg (fun p => p.2.1) h4⟩

/-- near a good parameter the extension is one joint lift -/
theorem good_near {U : Set E} (hs : IsFlatStr U Fr) (hC : IsCompact (closure Ω)) (hQ : ContinuousOn Q (univ ×ˢ closure Ω)) (hb : IsLift Fr Q (univ ×ˢ frontier Ω) x M) {v₀ : V} (h₀ : v₀ ∈ Good Fr Q Ω x M) :
    ∃ X N, ∀ᶠ v in 𝓝 v₀, (∀ l ∈ closure Ω, At Fr Q (univ ×ˢ closure Ω) X N (v, l)) ∧ ∀ l ∈ frontier Ω, X (v, l) = x (v, l) ∧ N (v, l) = M (v, l) := by
  obtain ⟨x₁, M₁, h1, h2⟩ := h₀
  obtain ⟨X, N, h3, h4⟩ := lift_near hs hC hQ h1
  have hK : IsCompact (frontier Ω) := hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have h5 := lift_eq_near (Q := Q) (v₀ := v₀) hs hK (x := X) (x' := x) (M := N) (M' := M)
    (fun l hl => (h3.self_of_nhds l (frontier_subset_closure hl)).mono (prod_mono_right frontier_subset_closure)) (fun l hl => hb _ ⟨mem_univ _, hl⟩)
    fun l hl => ⟨(h4 l (frontier_subset_closure hl)).1.trans (h2 l hl).1, (h4 l (frontier_subset_closure hl)).2.trans (h2 l hl).2⟩
  exact ⟨X, N, h3.and h5⟩

theorem good_open {U : Set E} (hs : IsFlatStr U Fr) (hC : IsCompact (closure Ω)) (hQ : ContinuousOn Q (univ ×ˢ closure Ω)) (hb : IsLift Fr Q (univ ×ˢ frontier Ω) x M) : IsOpen (Good Fr Q Ω x M) := by
  rw [isOpen_iff_mem_nhds]
  intro v₀ h₀
  obtain ⟨X, N, h⟩ := good_near hs hC hQ hb h₀
  filter_upwards [h] with v hv
  exact ⟨fun l => X (v, l), fun l => N (v, l), fun l hl => slice (hv.1 l hl), hv.2⟩

/-- **closedness**: the maximum principle for `x`, `M`, `M⁻¹`, `1/π(x)`. No estimate inside `Ω` is used. -/
theorem good_closed (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) (hΩ : IsOpen Ω) (hC : IsCompact (closure Ω)) (hQ : ContinuousOn Q (univ ×ˢ closure Ω)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) Ω)
    (hb : IsLift Fr Q (univ ×ˢ frontier Ω) x M) : IsClosed (Good Fr Q Ω x M) := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have hne : NeBot (𝓝[Good Fr Q Ω x M] v) := mem_closure_iff_nhdsWithin_neBot.1 hv
  set φ := 𝓝[Good Fr Q Ω x M] v with hφ
  have hφG : ∀ᶠ u in φ, u ∈ Good Fr Q Ω x M := self_mem_nhdsWithin
  have hK : IsCompact (frontier Ω) := hC.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hex : ∀ u, ∃ (x₁ : Λ → E) (M₁ : Λ → E →L[ℂ] F), u ∈ Good Fr Q Ω x M → IsLift Fr (fun l => Q (u, l)) (closure Ω) x₁ M₁ ∧ ∀ l ∈ frontier Ω, x₁ l = x (u, l) ∧ M₁ l = M (u, l) := fun u => by
    by_cases h : u ∈ Good Fr Q Ω x M
    · obtain ⟨x₁, M₁, h1⟩ := h; exact ⟨x₁, M₁, fun _ => h1⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h' => absurd h' h⟩
  choose xx MM hG using hex
  let Ψ : V → Λ → E × (E →L[ℂ] F) × (F →L[ℂ] E) × ℂ := fun u l => jet π (xx u l) (MM u l)
  let Ψb : V × Λ → E × (E →L[ℂ] F) × (F →L[ℂ] E) × ℂ := fun p => jet π (x p) (M p)
  have hΨb : ContinuousOn Ψb (univ ×ˢ frontier Ω) := fun p hp =>
    jet_cont hπ.continuous (hb p hp).1 (at_cont hs hp (hb p hp)).1 (at_cont hs hp (hb p hp)).2 (at_mem hs (hb p hp))
  have hbd : ∀ ε > 0, ∀ᶠ u in 𝓝 v, ∀ l ∈ frontier Ω, dist (Ψb (u, l)) (Ψb (v, l)) < ε := by
    intro ε hε
    refine (hK.eventually_forall_of_forall_eventually (P := fun u l => l ∈ frontier Ω → dist (Ψb (u, l)) (Ψb (v, l)) < ε) fun l hl => ?_).mono fun u hu l hl => hu l hl hl
    have h1 : ∀ᶠ p in 𝓝[univ ×ˢ frontier Ω] (v, l), dist (Ψb p) (Ψb (v, l)) < ε / 2 := (hΨb (v, l) ⟨mem_univ _, hl⟩).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    rw [eventually_nhdsWithin_iff] at h1
    have h2 : Tendsto (fun p : V × Λ => (v, p.2)) (𝓝 (v, l)) (𝓝 (v, l)) := (by fun_prop : Continuous fun p : V × Λ => (v, p.2)).tendsto (v, l)
    filter_upwards [h1, h2.eventually h1] with p hp hp' hpl
    have h3 := hp ⟨mem_univ _, hpl⟩
    have h4 := hp' ⟨mem_univ _, hpl⟩
    rw [dist_comm] at h4
    linarith [dist_triangle (Ψb p) (Ψb (v, l)) (Ψb (v, p.2))]
  have hcauchy : UniformCauchySeqOn Ψ φ (closure Ω) := by
    intro 𝓊 h𝓊
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 h𝓊
    have h1 : ∀ᶠ u in φ, u ∈ Good Fr Q Ω x M ∧ ∀ l ∈ frontier Ω, dist (Ψb (u, l)) (Ψb (v, l)) < ε / 3 := hφG.and ((hbd _ (by positivity)).filter_mono nhdsWithin_le_nhds)
    filter_upwards [h1.prod_mk h1] with p hp l hl
    refine hεu ?_
    obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
    have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le (hC.isBounded.subset subset_closure) ((lift_dcc hπ hs hΩ (hQ' _) (hG _ hp1).1).sub (lift_dcc hπ hs hΩ (hQ' _) (hG _ hp3).1)) (C := 2 * (ε / 3)) (fun l hl => by
      have e1 : jet π (xx p.1 l) (MM p.1 l) = Ψb (p.1, l) := by show _ = jet π _ _; rw [((hG _ hp1).2 l hl).1, ((hG _ hp1).2 l hl).2]
      have e2 : jet π (xx p.2 l) (MM p.2 l) = Ψb (p.2, l) := by show _ = jet π _ _; rw [((hG _ hp3).2 l hl).1, ((hG _ hp3).2 l hl).2]
      show ‖jet π (xx p.1 l) (MM p.1 l) - jet π (xx p.2 l) (MM p.2 l)‖ ≤ _
      rw [e1, e2, ← dist_eq_norm]
      have h3 := hp2 l hl
      have h4 := hp4 l hl
      rw [dist_comm] at h4
      linarith [dist_triangle (Ψb (p.1, l)) (Ψb (v, l)) (Ψb (p.2, l))]) hl
    show dist (Ψ p.1 l) (Ψ p.2 l) < ε
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h2 (by linarith)
  have hlim : ∀ l, ∃ y, l ∈ closure Ω → Tendsto (fun u => Ψ u l) φ (𝓝 y) := fun l => by
    by_cases hl : l ∈ closure Ω
    · obtain ⟨y, hy⟩ := cauchy_map_iff_exists_tendsto.1 (hcauchy.cauchy_map hl); exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose Y hY using hlim
  have hunif : TendstoUniformlyOn Ψ Y φ (closure Ω) := hcauchy.tendstoUniformlyOn_of_tendsto hY
  have hYc : ContinuousOn Y (closure Ω) := hunif.continuousOn ((hφG.mono fun u hu => (lift_dcc hπ hs hΩ (hQ' _) (hG _ hu).1).2).frequently)
  have h1 : ∀ l ∈ closure Ω, Tendsto (fun u => xx u l) φ (𝓝 (Y l).1) := fun l hl => (continuous_fst.tendsto _).comp (hY l hl)
  have h2 : ∀ l ∈ closure Ω, Tendsto (fun u => MM u l) φ (𝓝 (Y l).2.1) := fun l hl => ((continuous_fst.comp continuous_snd).tendsto _).comp (hY l hl)
  have h3 : ∀ l ∈ closure Ω, Tendsto (fun u => (MM u l).inverse) φ (𝓝 (Y l).2.2.1) := fun l hl => ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (hY l hl)
  have h4 : ∀ l ∈ closure Ω, Tendsto (fun u => (π (xx u l))⁻¹) φ (𝓝 (Y l).2.2.2) := fun l hl => ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto _).comp (hY l hl)
  have hbv : ∀ l ∈ frontier Ω, (Y l).1 = x (v, l) ∧ (Y l).2.1 = M (v, l) := fun l hl => by
    have h5 : Tendsto (fun u => Ψb (u, l)) φ (𝓝 (Ψb (v, l))) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ((hbd ε hε).filter_mono nhdsWithin_le_nhds).mono fun u hu => hu l hl
    have h6 : Y l = Ψb (v, l) := tendsto_nhds_unique (hY l (frontier_subset_closure hl)) (h5.congr' (hφG.mono fun u hu => by
      show jet π _ _ = jet π _ _
      rw [((hG _ hu).2 l hl).1, ((hG _ hu).2 l hl).2]))
    exact ⟨congrArg Prod.fst h6, congrArg (fun p => p.2.1) h6⟩
  refine ⟨fun l => (Y l).1, fun l => (Y l).2.1, ?_, hbv⟩
  refine lim_lift hs hΩ (hφG.mono fun u hu => (hG u hu).1) (q₁ := fun l => Q (v, l)) ?_ (continuous_fst.comp_continuousOn hYc) ((continuous_fst.comp continuous_snd).comp_continuousOn hYc) h2 ?_ ?_ ?_
  · exact uniformContinuous_fst.comp_tendstoUniformlyOn hunif
  · intro l hl
    have h5 : ContinuousWithinAt (fun u => Q (u, l)) univ v := ContinuousWithinAt.comp (f := fun u => (u, l)) (t := univ ×ˢ closure Ω) (hQ (v, l) ⟨mem_univ _, hl⟩) (by fun_prop) fun u _ => ⟨mem_univ _, hl⟩
    exact (continuousWithinAt_univ _ _ |>.1 h5).tendsto.mono_left nhdsWithin_le_nhds
  · intro l hl
    have h5 : ∀ᶠ u in φ, π (xx u l) ≠ 0 ∧ (MM u l).IsInvertible := hφG.mono fun u hu => ⟨at_mem hs ((hG u hu).1 l hl), (at_cont hs hl ((hG u hu).1 l hl)).2⟩
    constructor
    · intro h0
      have h6 : Tendsto (fun u => π (xx u l) * (π (xx u l))⁻¹) φ (𝓝 (π (Y l).1 * (Y l).2.2.2)) := ((hπ.continuous.tendsto _).comp (h1 l hl)).mul (h4 l hl)
      have h7 : π (Y l).1 * (Y l).2.2.2 = 1 := tendsto_nhds_unique h6 (tendsto_const_nhds.congr' (h5.mono fun u hu => (mul_inv_cancel₀ hu.1).symm))
      rw [show π (Y l).1 = 0 from h0, zero_mul] at h7
      exact zero_ne_one h7
    · have h6 : (Y l).2.1 ∘L (Y l).2.2.1 = ContinuousLinearMap.id ℂ F := by
        refine tendsto_nhds_unique (((continuous_fst.clm_comp continuous_snd).tendsto ((Y l).2.1, (Y l).2.2.1)).comp ((h2 l hl).prodMk_nhds (h3 l hl))) (tendsto_const_nhds.congr' (h5.mono fun u hu => ?_))
        obtain ⟨e, he⟩ := hu.2
        show _ = MM u l ∘L (MM u l).inverse
        rw [← he]; ext w; simp
      have h7 : (Y l).2.2.1 ∘L (Y l).2.1 = ContinuousLinearMap.id ℂ E := by
        refine tendsto_nhds_unique (((continuous_fst.clm_comp continuous_snd).tendsto ((Y l).2.2.1, (Y l).2.1)).comp ((h3 l hl).prodMk_nhds (h2 l hl))) (tendsto_const_nhds.congr' (h5.mono fun u hu => ?_))
        obtain ⟨e, he⟩ := hu.2
        show _ = (MM u l).inverse ∘L MM u l
        rw [← he]; ext w; simp
      exact ⟨ContinuousLinearEquiv.equivOfInverse (Y l).2.1 (Y l).2.2.1 (fun w => congrArg (fun L : E →L[ℂ] E => L w) h7) fun w => congrArg (fun L : F →L[ℂ] F => L w) h6, rfl⟩
  · intro l hl
    have h5 : At Fr (fun l => Q (v, l)) (frontier Ω) (fun l => x (v, l)) (fun l => M (v, l)) l := slice (hb (v, l) ⟨mem_univ _, hl⟩)
    exact h5.congr hl (eventually_nhdsWithin_of_forall fun l hl => ⟨(hbv l hl).1.symm, (hbv l hl).2.symm⟩)

/-- **statement (1)** -/
theorem join1 (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) (hΩ : IsOpen Ω) (hC : IsCompact (closure Ω)) (hQ : ContinuousOn Q (univ ×ˢ closure Ω)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) Ω)
    (hb : IsLift Fr Q (univ ×ˢ frontier Ω) x M) :
    IsClopen (Good Fr Q Ω x M) ∧ ∃ X N, IsLift Fr Q (Good Fr Q Ω x M ×ˢ closure Ω) X N ∧ ∀ v ∈ Good Fr Q Ω x M, ∀ l ∈ frontier Ω, X (v, l) = x (v, l) ∧ N (v, l) = M (v, l) := by
  have hcl : IsClopen (Good Fr Q Ω x M) := ⟨good_closed hπ hs hΩ hC hQ hQ' hb, good_open hs hC hQ hb⟩
  refine ⟨hcl, ?_⟩
  have hex : ∀ u, ∃ (x₁ : Λ → E) (M₁ : Λ → E →L[ℂ] F), u ∈ Good Fr Q Ω x M → IsLift Fr (fun l => Q (u, l)) (closure Ω) x₁ M₁ ∧ ∀ l ∈ frontier Ω, x₁ l = x (u, l) ∧ M₁ l = M (u, l) := fun u => by
    by_cases h : u ∈ Good Fr Q Ω x M
    · obtain ⟨x₁, M₁, h1⟩ := h; exact ⟨x₁, M₁, fun _ => h1⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h' => absurd h' h⟩
  choose xx MM hG using hex
  refine ⟨fun p => xx p.1 p.2, fun p => MM p.1 p.2, ?_, fun v hv => (hG v hv).2⟩
  rintro ⟨v₀, l₀⟩ ⟨hv₀, hl₀⟩
  obtain ⟨X, N, h⟩ := good_near hs hC hQ hb hv₀
  have h1 : ∀ᶠ v in 𝓝 v₀, ∀ l ∈ closure Ω, X (v, l) = xx v l ∧ N (v, l) = MM v l := by
    filter_upwards [h, hcl.2.mem_nhds hv₀] with v hv hvG
    exact ext_uniq hπ hs hΩ hC (hQ' v) (fun l hl => slice (hv.1 l hl)) (hG v hvG).1 fun l hl => ⟨(hv.2 l hl).1.trans ((hG v hvG).2 l hl).1.symm, (hv.2 l hl).2.trans ((hG v hvG).2 l hl).2.symm⟩
  refine At.congr ((h.self_of_nhds.1 l₀ hl₀).mono (prod_mono_left (subset_univ _))) ⟨hv₀, hl₀⟩ ?_
  have h2 : ∀ᶠ p : V × Λ in 𝓝 (v₀, l₀), ∀ l ∈ closure Ω, X (p.1, l) = xx p.1 l ∧ N (p.1, l) = MM p.1 l := (continuous_fst.tendsto (v₀, l₀)).eventually h1
  filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hpS
  exact hp _ hpS.2

end Join

end CLJOIN

open Topology Filter Set

namespace CLJOIN

section Tr

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {U : Set E} {Fr : E → (E → F) → Prop} {P : Type*} [TopologicalSpace P] {Q : P → F} {S S' : Set P} {x : P → E} {M : P → E →L[ℂ] F} {p : P}

/-- transfer along a map that carries the neighbourhoods -/
theorem At.of_map {P' : Type*} [TopologicalSpace P'] {f : P' → P} {S' : Set P'} {q : P'} (h : At Fr (Q ∘ f) S' (x ∘ f) (M ∘ f) q) (hf : map f (𝓝[S'] q) = 𝓝[S] (f q)) : At Fr Q S x M (f q) := by
  obtain ⟨h1, g, hg, h2⟩ := h
  refine ⟨?_, g, hg, ?_⟩
  · show Tendsto x (𝓝[S] (f q)) _
    rw [← hf]; exact h1
  · rw [← hf]; exact h2

theorem At.nhds_eq (h : At Fr Q S x M p) (hS : 𝓝[S] p = 𝓝[S'] p) : At Fr Q S' x M p := At.of_map (f := id) h (by rw [Filter.map_id]; exact hS)

theorem At.union (hs : IsFlatStr U Fr) (h : At Fr Q S x M p) (h' : At Fr Q S' x M p) (hp : p ∈ S) (hp' : p ∈ S') : At Fr Q (S ∪ S') x M p := by
  obtain ⟨O, g₀, H, h0, hc⟩ := chart hs (at_mem hs h)
  obtain ⟨T, hT⟩ := at_chart hc h h0
  obtain ⟨T', hT'⟩ := at_chart hc h' h0
  have h3 : T = T' := ContinuousLinearEquiv.coe_injective (equiv_ext (hc.inv _ h0) ((hT.self_of_nhdsWithin hp).2.2.symm.trans (hT'.self_of_nhdsWithin hp').2.2))
  subst h3
  refine at_of hc (h.1.union h'.1) h0 T ?_
  rw [nhdsWithin_union, eventually_sup]
  exact ⟨hT.mono fun _ h => h.2, hT'.mono fun _ h => h.2⟩

/-- two lifts on a preconnected set that are equal at one point are equal -/
theorem lift_eq_of_preconnected (hs : IsFlatStr U Fr) (hS : IsPreconnected S) {x' : P → E} {M' : P → E →L[ℂ] F} (h : IsLift Fr Q S x M) (h' : IsLift Fr Q S x' M') (hp : p ∈ S) (h1 : x p = x' p) (h2 : M p = M' p) :
    ∀ q ∈ S, x q = x' q ∧ M q = M' q := by
  intro q hq
  have h3 := const_of_loc hS (f := fun a => (x a, M a) = (x' a, M' a)) (fun a ha => ?_) hp hq
  · have h4 : (x q, M q) = (x' q, M' q) := by rw [← show ((x p, M p) = (x' p, M' p)) = _ from h3, h1, h2]
    exact ⟨congrArg Prod.fst h4, congrArg Prod.snd h4⟩
  · by_cases hab : (x a, M a) = (x' a, M' a)
    · filter_upwards [at_uniq hs ha (h a ha) (h' a ha) (congrArg Prod.fst hab) (congrArg Prod.snd hab)] with b hb
      exact propext ⟨fun _ => hab, fun _ => Prod.ext hb.1 hb.2⟩
    · have h5 : ContinuousWithinAt (fun a => (x a, M a)) S a := (h a ha).1.prodMk (at_cont hs ha (h a ha)).1
      have h6 : ContinuousWithinAt (fun a => (x' a, M' a)) S a := (h' a ha).1.prodMk (at_cont hs ha (h' a ha)).1
      filter_upwards [(h5.prodMk h6).eventually ((isClosed_diagonal (X := E × (E →L[ℂ] F))).isOpen_compl.mem_nhds hab)] with b hb
      exact propext ⟨fun h => absurd h hb, fun h => absurd h hab⟩

end Tr

section Dom

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

variable {Λ V : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] [Nontrivial Λ] [ProperSpace Λ] [TopologicalSpace V]

variable {π : E → ℂ} {Fr : E → (E → F) → Prop} {T : Set Λ} {Q : V × Λ → F} {S : Set (V × Λ)} {x : V × Λ → E} {M : V × Λ → E →L[ℂ] F}

/-- an open set is not covered by a compact subset -/
theorem open_diff_compact (hT : IsOpen T) (hne : T.Nonempty) {K : Set Λ} (hK : IsCompact K) (hKT : K ⊆ T) : (T \ K).Nonempty := by
  by_contra h
  have h1 : T = K := Subset.antisymm (sdiff_eq_empty.1 (not_nonempty_iff_eq_empty.1 h)) hKT
  have h2 : IsClopen T := ⟨h1 ▸ hK.isClosed, hT⟩
  have h3 : T = univ := h2.eq_univ hne
  have : NoncompactSpace Λ := NormedSpace.noncompactSpace ℂ Λ
  exact noncompact_univ Λ (by rw [← h3, h1]; exact hK)

/-- the good parameters for the open set `T` -/
def GoodT (Fr : E → (E → F) → Prop) (Q : V × Λ → F) (T : Set Λ) (S : Set (V × Λ)) (x : V × Λ → E) (M : V × Λ → E →L[ℂ] F) : Set V :=
  {v | ∃ x₁ M₁, IsLift Fr (fun l => Q (v, l)) T x₁ M₁ ∧ ∀ l, (v, l) ∈ S → x₁ l = x (v, l) ∧ M₁ l = M (v, l)}

/-- near each parameter: a neighbourhood `W` and an open set `Ω` around a given point `l₁`, with compact closure in `T`, such that the lift is given on `W × (T \ Ω)`; the good parameters in `W` are the same for `Ω` and for `T` -/
theorem dom_local (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) (hT : IsOpen T) (hQ : ContinuousOn Q (univ ×ˢ T)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) T)
    (hS : S ⊆ univ ×ˢ T) (hSc : ∀ v, IsPreconnected {l | (v, l) ∈ S}) (hSz : ∀ v₁, ∃ Z ⊆ T, IsCompact Z ∧ ∀ᶠ v in 𝓝 v₁, ∀ l ∈ T \ Z, (v, l) ∈ S) (hb : IsLift Fr Q S x M) (v₁ : V) {l₁ : Λ} (hl₁ : l₁ ∈ T) :
    ∃ (W : Set V) (Ω : Set Λ) (X : ↥W × Λ → E) (N : ↥W × Λ → E →L[ℂ] F), W ∈ 𝓝 v₁ ∧ IsOpen Ω ∧ l₁ ∈ Ω ∧ closure Ω ⊆ T ∧ IsCompact (closure Ω) ∧ (∀ v ∈ W, ∀ l ∈ T \ Ω, (v, l) ∈ S) ∧ IsClopen {w : ↥W | w.1 ∈ GoodT Fr Q T S x M} ∧
      IsLift Fr (fun p : ↥W × Λ => Q (p.1.1, p.2)) ({w : ↥W | w.1 ∈ GoodT Fr Q T S x M} ×ˢ closure Ω) X N ∧ ∀ w : ↥W, w.1 ∈ GoodT Fr Q T S x M → ∀ l ∈ frontier Ω, X (w, l) = x (w.1, l) ∧ N (w, l) = M (w.1, l) := by
  obtain ⟨Z, hZT, hZ, hW⟩ := hSz v₁
  obtain ⟨Ω, hΩ, hZΩ, hΩT, hC⟩ := exists_open_between_and_isCompact_closure (hZ.union (isCompact_singleton (x := l₁))) hT (union_subset hZT (singleton_subset_iff.2 hl₁))
  set W : Set V := {v | ∀ l ∈ T \ Z, (v, l) ∈ S} with hWdef
  have hWS : ∀ v ∈ W, ∀ l ∈ T \ Ω, (v, l) ∈ S := fun v hv l hl => hv l ⟨hl.1, fun h => hl.2 (hZΩ (Or.inl h))⟩
  have hfr : frontier Ω ⊆ T \ Ω := fun l hl => by rw [hΩ.frontier_eq] at hl; exact ⟨hΩT hl.1, hl.2⟩
  let f : ↥W × Λ → V × Λ := fun p => (p.1.1, p.2)
  have hf : Continuous f := by fun_prop
  have hb' : IsLift Fr (Q ∘ f) (univ ×ˢ frontier Ω) (x ∘ f) (M ∘ f) := fun p hp =>
    At.comp (hb (f p) (hWS _ p.1.2 _ (hfr hp.2))) hf.continuousWithinAt fun q hq => hWS _ q.1.2 _ (hfr hq.2)
  have hGood : Good Fr (Q ∘ f) Ω (x ∘ f) (M ∘ f) = {w : ↥W | w.1 ∈ GoodT Fr Q T S x M} := by
    ext w
    constructor
    · rintro ⟨x₂, M₂, h1, h2⟩
      classical
      let x₃ : Λ → E := fun l => if l ∈ closure Ω then x₂ l else x (w.1, l)
      let M₃ : Λ → E →L[ℂ] F := fun l => if l ∈ closure Ω then M₂ l else M (w.1, l)
      have e1 : ∀ l ∈ closure Ω, x₂ l = x₃ l ∧ M₂ l = M₃ l := fun l hl => ⟨(ite_eq_left hl).symm, (ite_eq_left hl).symm⟩
      have e2 : ∀ l ∈ T \ Ω, x (w.1, l) = x₃ l ∧ M (w.1, l) = M₃ l := fun l hl => by
        by_cases h : l ∈ closure Ω
        · have h3 := h2 l (by rw [hΩ.frontier_eq]; exact ⟨h, hl.2⟩)
          exact ⟨h3.1.symm.trans (e1 l h).1, h3.2.symm.trans (e1 l h).2⟩
        · exact ⟨(ite_eq_right h).symm, (ite_eq_right h).symm⟩
      have a1 : ∀ l ∈ closure Ω, At Fr (fun l => Q (w.1, l)) (closure Ω) x₃ M₃ l := fun l hl => At.congr (h1 l hl) hl (eventually_nhdsWithin_of_forall e1)
      have a0 : IsLift Fr (fun l => Q (w.1, l)) {l | (w.1, l) ∈ S} (fun l => x (w.1, l)) (fun l => M (w.1, l)) := fun l hl =>
        At.comp (f := fun l => (w.1, l)) (hb (w.1, l) hl) (by fun_prop) fun l hl => hl
      have a2 : ∀ l ∈ T \ Ω, At Fr (fun l => Q (w.1, l)) (T \ Ω) x₃ M₃ l := fun l hl =>
        At.congr (At.mono (a0 l (hWS _ w.2 l hl)) fun l' hl' => hWS _ w.2 l' hl') hl (eventually_nhdsWithin_of_forall e2)
      have a3 : IsLift Fr (fun l => Q (w.1, l)) T x₃ M₃ := by
        intro l hl
        by_cases h3 : l ∈ Ω
        · refine At.nhds_eq (a1 l (subset_closure h3)) ?_
          rw [nhdsWithin_eq_nhds.2 (mem_of_superset (hΩ.mem_nhds h3) subset_closure), nhdsWithin_eq_nhds.2 (hT.mem_nhds hl)]
        by_cases h4 : l ∈ closure Ω
        · refine At.mono (At.union hs (a1 l h4) (a2 l ⟨hl, h3⟩) h4 ⟨hl, h3⟩) fun a ha => ?_
          by_cases h5 : a ∈ Ω
          · exact Or.inl (subset_closure h5)
          · exact Or.inr ⟨ha, h5⟩
        · refine At.nhds_eq (a2 l ⟨hl, h3⟩) ?_
          have h5 : T \ Ω ∈ 𝓝 l := mem_of_superset ((hT.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hl, h4⟩) fun a ha => ⟨ha.1, fun h => ha.2 (subset_closure h)⟩
          rw [nhdsWithin_eq_nhds.2 h5, nhdsWithin_eq_nhds.2 (hT.mem_nhds hl)]
      refine ⟨x₃, M₃, a3, ?_⟩
      obtain ⟨a, haT, haC⟩ := open_diff_compact hT ⟨l₁, hl₁⟩ hC hΩT
      have ha : a ∈ T \ Ω := ⟨haT, fun h => haC (subset_closure h)⟩
      exact fun l hl => lift_eq_of_preconnected hs (hSc w.1) (p := a) (fun l hl => At.mono (a3 l (hS hl).2) fun l' hl' => (hS hl').2) a0 (hWS _ w.2 a ha) (e2 a ha).1.symm (e2 a ha).2.symm l hl
    · rintro ⟨x₁, M₁, h1, h2⟩
      exact ⟨x₁, M₁, fun l hl => At.mono (h1 l (hΩT hl)) hΩT, fun l hl => h2 l (hWS _ w.2 l (hfr hl))⟩
  obtain ⟨h1, X, N, h2, h3⟩ := join1 hπ hs hΩ hC (hQ.comp hf.continuousOn fun p hp => ⟨mem_univ _, hΩT hp.2⟩) (fun w => (hQ' w.1).mono (subset_closure.trans hΩT)) hb'
  rw [hGood] at h1 h2 h3
  exact ⟨W, Ω, X, N, hW, hΩ, hZΩ (Or.inr rfl), hΩT, hC, hWS, h1, h2, h3⟩

theorem goodT_clopen (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) (hT : IsOpen T) (hne : T.Nonempty) (hQ : ContinuousOn Q (univ ×ˢ T)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) T)
    (hS : S ⊆ univ ×ˢ T) (hSc : ∀ v, IsPreconnected {l | (v, l) ∈ S}) (hSz : ∀ v₁, ∃ Z ⊆ T, IsCompact Z ∧ ∀ᶠ v in 𝓝 v₁, ∀ l ∈ T \ Z, (v, l) ∈ S) (hb : IsLift Fr Q S x M) : IsClopen (GoodT Fr Q T S x M) := by
  obtain ⟨l₁, hl₁⟩ := hne
  have h1 : ∀ v₁, (v₁ ∈ GoodT Fr Q T S x M → ∀ᶠ v in 𝓝 v₁, v ∈ GoodT Fr Q T S x M) ∧ (v₁ ∉ GoodT Fr Q T S x M → ∀ᶠ v in 𝓝 v₁, v ∉ GoodT Fr Q T S x M) := by
    intro v₁
    obtain ⟨W, Ω, X, N, hW, -, -, -, -, -, h1, -, -⟩ := dom_local hπ hs hT hQ hQ' hS hSc hSz hb v₁ hl₁
    have h2 := map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hW) hW
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h2]; exact h1.2.mem_nhds h
    · rw [← h2]; exact h1.1.isOpen_compl.mem_nhds h
  exact ⟨⟨isOpen_iff_mem_nhds.2 fun v hv => (h1 v).2 hv⟩, isOpen_iff_mem_nhds.2 fun v hv => (h1 v).1 hv⟩

/-- **statement (2)** -/
theorem join2 [PreconnectedSpace V] (hπ : Differentiable ℂ π) (hs : IsFlatStr {z | π z ≠ 0} Fr) (hT : IsOpen T) (hQ : ContinuousOn Q (univ ×ˢ T)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) T)
    (hS : S ⊆ univ ×ˢ T) (hSc : ∀ v, IsPreconnected {l | (v, l) ∈ S}) (hSz : ∀ v₁, ∃ Z ⊆ T, IsCompact Z ∧ ∀ᶠ v in 𝓝 v₁, ∀ l ∈ T \ Z, (v, l) ∈ S) (hb : IsLift Fr Q S x M)
    {v₀ : V} {l₀ : Λ} {x₀ : Λ → E} {M₀ : Λ → E →L[ℂ] F} (h₀ : IsLift Fr (fun l => Q (v₀, l)) T x₀ M₀) (h0S : (v₀, l₀) ∈ S) (hx₀ : x₀ l₀ = x (v₀, l₀)) (hM₀ : M₀ l₀ = M (v₀, l₀)) :
    ∃ X N, IsLift Fr Q (univ ×ˢ T) X N ∧ ∀ p ∈ S, X p = x p ∧ N p = M p := by
  have hne : T.Nonempty := ⟨l₀, (hS h0S).2⟩
  have hsl : ∀ v, IsLift Fr (fun l => Q (v, l)) {l | (v, l) ∈ S} (fun l => x (v, l)) (fun l => M (v, l)) := fun v l hl =>
    At.comp (f := fun l => (v, l)) (hb (v, l) hl) (by fun_prop) fun l hl => hl
  have hv₀ : v₀ ∈ GoodT Fr Q T S x M := ⟨x₀, M₀, h₀, fun l hl =>
    lift_eq_of_preconnected hs (hSc v₀) (p := l₀) (fun l hl => At.mono (h₀ l (hS hl).2) fun l' hl' => (hS hl').2) (hsl v₀) h0S hx₀ hM₀ l hl⟩
  have huniv : GoodT Fr Q T S x M = univ := (goodT_clopen hπ hs hT hne hQ hQ' hS hSc hSz hb).eq_univ ⟨v₀, hv₀⟩
  have hG : ∀ v, v ∈ GoodT Fr Q T S x M := fun v => huniv ▸ mem_univ v
  choose xx MM h1 h2 using hG
  refine ⟨fun p => xx p.1 p.2, fun p => MM p.1 p.2, ?_, fun p hp => h2 p.1 p.2 hp⟩
  rintro ⟨v₁, l₁⟩ ⟨-, hl₁⟩
  obtain ⟨W, Ω, X, N, hW, hΩ, hl₁Ω, hΩT, hC, hWS, -, h3, h4⟩ := dom_local hπ hs hT hQ hQ' hS hSc hSz hb v₁ hl₁
  have hfr : frontier Ω ⊆ T \ Ω := fun l hl => by rw [hΩ.frontier_eq] at hl; exact ⟨hΩT hl.1, hl.2⟩
  have hw1 : {w : ↥W | w.1 ∈ GoodT Fr Q T S x M} = univ := by rw [huniv]; rfl
  rw [hw1] at h3
  have h5 : ∀ w : ↥W, ∀ l ∈ closure Ω, X (w, l) = xx w.1 l ∧ N (w, l) = MM w.1 l := fun w =>
    ext_uniq hπ hs hΩ hC (q := fun l => Q (w.1, l)) ((hQ' w.1).mono (subset_closure.trans hΩT)) (fun l hl => slice (h3 (w, l) ⟨mem_univ _, hl⟩)) (fun l hl => At.mono (h1 w.1 l (hΩT hl)) hΩT) fun l hl => by
      have a := h4 w (by rw [huniv]; trivial) l hl
      have b := h2 w.1 l (hWS _ w.2 l (hfr hl))
      exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩
  let f : ↥W × Λ → V × Λ := fun p => (p.1.1, p.2)
  let w₁ : ↥W := ⟨v₁, mem_of_mem_nhds hW⟩
  have h6 : At Fr (Q ∘ f) (univ ×ˢ closure Ω) ((fun p : V × Λ => xx p.1 p.2) ∘ f) ((fun p : V × Λ => MM p.1 p.2) ∘ f) (w₁, l₁) :=
    At.congr (h3 (w₁, l₁) ⟨mem_univ _, subset_closure hl₁Ω⟩) ⟨mem_univ _, subset_closure hl₁Ω⟩ (eventually_nhdsWithin_of_forall fun p hp => h5 p.1 p.2 hp.2)
  refine At.of_map (q := (w₁, l₁)) (f := f) h6 ?_
  have h7 : (univ : Set ↥W) ×ˢ closure Ω ∈ 𝓝 (w₁, l₁) := prod_mem_nhds univ_mem (mem_of_superset (hΩ.mem_nhds hl₁Ω) subset_closure)
  have h8 : (univ : Set V) ×ˢ T ∈ 𝓝 (v₁, l₁) := prod_mem_nhds univ_mem (hT.mem_nhds hl₁)
  rw [nhdsWithin_eq_nhds.2 h7, show f (w₁, l₁) = (v₁, l₁) from rfl, nhdsWithin_eq_nhds.2 h8, nhds_prod_eq, nhds_prod_eq]
  have h9 := Filter.prod_map_map_eq (f₁ := 𝓝 w₁) (f₂ := 𝓝 l₁) (m₁ := (Subtype.val : ↥W → V)) (m₂ := id)
  rw [Filter.map_id, map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hW) hW] at h9
  exact h9.symm

end Dom

end CLJOIN

open Topology Filter Set

namespace CLJOIN

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFrame)

section Cox

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B → ℂ)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem lbl_root {u : Lbl cs} (h : IsNonneg u.1) : u.1 ∈ roots cs := by
  rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h1 | ⟨i, hi⟩
  · exact h1.1
  · have := h i
    rw [hi] at this
    simp [simpleRoot] at this
    linarith

theorem prodF_iff (z : V) : CLSOL.prodF cs z ≠ 0 ↔ ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0 := by
  refine ⟨fun h u hu => ?_, fun h => CLSOL.prodF_ne cs h⟩
  have := Finset.prod_ne_zero_iff.1 h u (Finset.mem_univ _)
  rwa [ite_eq_left hu] at this

theorem prodF_diff : Differentiable ℂ (CLSOL.prodF cs) := by
  classical
  intro z
  unfold CLSOL.prodF
  refine (HasFDerivAt.finsetProd (g' := fun u : Lbl cs => if IsNonneg u.1 then pr M u.1 else 0) fun u _ => ?_).differentiableAt
  by_cases h : IsNonneg u.1
  · simp only [ite_eq_left h]; exact (pr M u.1).hasFDerivAt
  · simp only [ite_eq_right h]; exact hasFDerivAt_const _ _

/-- the points where no positive root form is 0 are the regular points -/
theorem prodF_reg (e : VC cs) : CLSOL.prodF cs (vc cs e) ≠ 0 ↔ e ∈ Reg cs := by
  rw [prodF_iff]
  refine ⟨fun h => ?_, fun h u hu => pr_ne cs (lbl_root cs hu) h⟩
  rintro t ⟨w, i, rfl⟩ ht
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  have hur : σ w (simpleRoot i) ∈ roots cs := ⟨w, i, rfl⟩
  have hu0 : σ w (simpleRoot i) ≠ 0 := F9.Glue.root_ne_zero cs (show σ w (simpleRoot i) ∈ F9.roots cs from hur)
  have h1 : ∀ y : B →₀ ℝ, σ (w * cs.simple i * w⁻¹) y = y → F16.CoxeterMatrix.geometricForm M (σ w (simpleRoot i)) y = 0 := fun y hy => by
    have h2 : σ (w * cs.simple i * w⁻¹) y = y - (2 * F16.CoxeterMatrix.geometricForm M (σ w (simpleRoot i)) y) • σ w (simpleRoot i) := F9.Glue.geometricRepresentation_conj_apply cs w i y
    rw [h2, sub_eq_self, smul_eq_zero] at hy
    have := hy.resolve_right hu0
    linarith
  rw [smul_toVC] at ht
  have h2 := (toVC cs).injective ht
  refine CLSOL.pr_ne_RR cs h ((CLSOL.mem_RR cs).2 hur) ?_
  rw [pr_vc, h1 v.1 (congrArg Prod.fst h2), h1 v.2 (congrArg Prod.snd h2)]
  simp

def FrW (z : V) (g : V → V) : Prop := CLSOL.prodF cs z ≠ 0 ∧ (∀ i, IsSol cs χ (fun w => g w i) z) ∧ (fderiv ℂ g z).IsInvertible

theorem frW_iff (e : Reg cs) (g : V → V) : FrW cs χ (vc cs e.1) g ↔ IsFrame cs χ g e := ⟨fun h => h.2, fun h => ⟨(prodF_reg cs e.1).2 e.2, h⟩⟩

theorem flatW (hM : IsIrreducible M) : IsFlatStr {z : V | CLSOL.prodF cs z ≠ 0} (FrW cs χ) := by
  refine ⟨fun z g h => h.1, fun z₀ hz₀ => ?_⟩
  have hUo : IsOpen {z : V | CLSOL.prodF cs z ≠ 0} := isOpen_ne_fun (prodF_diff cs).continuous continuous_const
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z₀ hz₀
  set N := Metric.ball z₀ r with hN
  have hNo : IsOpen N := Metric.isOpen_ball
  have hNc : Convex ℝ N := convex_ball _ _
  have hNm : CLSOL.NoMirror cs N := fun z hz => (prodF_iff cs z).1 (hrU hz)
  have h0 : z₀ ∈ N := Metric.mem_ball_self hr
  let p : Module.Basis B ℂ (CLSOL.Sol cs χ N) := ((Pi.basisFun ℂ B).dualBasis.map (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := ℂ))).map (CLSOL.gradE cs χ hM hNo hNc hNm h0).symm
  let g₀ : V → V := fun y i => (p i).1 y
  have hg₀ : ∀ z ∈ N, AnalyticAt ℂ g₀ z := fun z hz => AnalyticAt.pi fun i => ((p i).2.1 z hz).1
  have hinv : ∀ z ∈ N, (fderiv ℂ g₀ z).IsInvertible := fun z hz => CLSOL.frame_inv cs χ hM hNo hNc hNm p hz
  refine ⟨g₀, ?_⟩
  filter_upwards [hNo.mem_nhds h0] with z hz
  refine ⟨hrU hz, hg₀ z hz, hinv z hz, fun g => ⟨?_, ?_⟩⟩
  · rintro ⟨-, h1, a, ha⟩
    have h2 : ∀ i, ∃ c : B → ℂ, (fun w => g w i) =ᶠ[𝓝 z] fun w => ∑ k, c k * g₀ w k := fun i => by
      obtain ⟨F, ⟨hF, hFe⟩, -⟩ := CLSOL.germ_ex cs χ hM hNo hNc hNm hz (h1 i)
      refine ⟨fun k => p.repr ⟨F, hF⟩ k, hFe.symm.trans (Eventually.of_forall fun w => ?_)⟩
      have h3 := congrArg (fun f : CLSOL.Sol cs χ N => f.1 w) (p.sum_repr ⟨F, hF⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
      exact h3.symm
    choose c hc using h2
    let L : V →L[ℂ] V := (Matrix.toLin' (Matrix.of c)).toContinuousLinearMap
    have hL : g =ᶠ[𝓝 z] fun w => L (g₀ w) := by
      filter_upwards [eventually_all.2 hc] with w hw
      funext i
      rw [hw i]
      show _ = (Matrix.toLin' (Matrix.of c)) (g₀ w) i
      rw [Matrix.toLin'_apply]; rfl
    have hD : fderiv ℂ g z = L ∘L fderiv ℂ g₀ z := by
      rw [hL.fderiv_eq]
      exact (L.hasFDerivAt.comp z (hg₀ z hz).differentiableAt.hasFDerivAt).fderiv
    obtain ⟨b, hb⟩ := hinv z hz
    have hT : ((b.symm.trans a : V ≃L[ℂ] V) : V →L[ℂ] V) = L := by
      ext w : 1
      show a (b.symm w) = L w
      have h3 := congrArg (fun D : V →L[ℂ] V => D (b.symm w)) hD
      rw [← ha, ← hb] at h3
      simpa using h3
    exact ⟨b.symm.trans a, hL.trans (Eventually.of_forall fun w => (congrArg (fun D : V →L[ℂ] V => D (g₀ w)) hT).symm)⟩
  · rintro ⟨T, hT⟩
    refine ⟨hrU hz, fun i => ?_, ?_⟩
    · let F : CLSOL.Sol cs χ N := ∑ k, T (Pi.single k 1) i • p k
      refine CLSOL.isSol_congr cs χ (f := F.1) ?_ (F.2.1 z hz)
      filter_upwards [hT] with w hw
      rw [hw]
      have h3 : F.1 w = ∑ k, T (Pi.single k 1) i * g₀ w k := by
        simp only [F, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
      rw [h3]
      conv_rhs => rw [← Finset.univ_sum_single (g₀ w), map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h4 : (Pi.single k (g₀ w k) : V) = g₀ w k • Pi.single k 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h4, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · obtain ⟨b, hb⟩ := hinv z hz
      refine ⟨b.trans T, ?_⟩
      rw [hT.fderiv_eq]
      have h3 : HasFDerivAt (fun w => T (g₀ w)) ((T : V →L[ℂ] V) ∘L fderiv ℂ g₀ z) z := (T : V →L[ℂ] V).hasFDerivAt.comp z (hg₀ z hz).differentiableAt.hasFDerivAt
      rw [h3.fderiv, ← hb]; rfl

theorem vc_emb : IsInducing (fun e : Reg cs => vc cs e.1) := (vcH cs).isInducing.comp IsInducing.subtypeVal

theorem rlift_iff {P : Type*} [TopologicalSpace P] {Q : P → V} {S : Set P} {x : P → Reg cs} {N : P → V →L[ℂ] V} : IsRLift cs χ Q S x N ↔ IsLift (FrW cs χ) Q S (fun p => vc cs (x p).1) N := by
  refine forall₂_congr fun p hp => and_congr ?_ (exists_congr fun g => and_congr (frW_iff cs χ (x p) g).symm Iff.rfl)
  exact (vc_emb cs).continuousWithinAt_iff

/-- a lift in `ℂ^n` is a lift in the regular points -/
theorem rlift_of {P : Type*} [TopologicalSpace P] {Q : P → V} {S : Set P} {x : P → V} {N : P → V →L[ℂ] V} (h : IsLift (FrW cs χ) Q S x N) (e₀ : Reg cs) : ∃ X : P → Reg cs, (∀ p ∈ S, vc cs (X p).1 = x p) ∧ IsRLift cs χ Q S X N := by
  classical
  have h1 : ∀ p ∈ S, (vcH cs).symm (x p) ∈ Reg cs := fun p hp => by
    obtain ⟨-, g, hg, -⟩ := h p hp
    rw [← prodF_reg, ← vcH_apply, Homeomorph.apply_symm_apply]; exact hg.1
  let X : P → Reg cs := fun p => if hp : p ∈ S then ⟨_, h1 p hp⟩ else e₀
  have h2 : ∀ p ∈ S, vc cs (X p).1 = x p := fun p hp => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left hp, ← vcH_apply]; exact (vcH cs).apply_symm_apply _
  refine ⟨X, h2, (rlift_iff cs χ).2 fun p hp => At.congr (h p hp) hp (eventually_nhdsWithin_of_forall fun p' hp' => ⟨(h2 p' hp').symm, rfl⟩)⟩

theorem vc_inj {a b : Reg cs} (h : vc cs a.1 = vc cs b.1) : a = b := Subtype.ext ((vcH cs).injective h)

/-- **statement (3)** -/
theorem join3 (hM : IsIrreducible M) {Λ Y : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] [Nontrivial Λ] [ProperSpace Λ] [TopologicalSpace Y] [PreconnectedSpace Y]
    {T : Set Λ} {Q : Y × Λ → V} {S : Set (Y × Λ)} {x : Y × Λ → Reg cs} {N : Y × Λ → V →L[ℂ] V} (hT : IsOpen T) (hQ : ContinuousOn Q (univ ×ˢ T)) (hQ' : ∀ v, DifferentiableOn ℂ (fun l => Q (v, l)) T)
    (hS : S ⊆ univ ×ˢ T) (hSc : ∀ v, IsPreconnected {l | (v, l) ∈ S}) (hSz : ∀ v₁, ∃ Z ⊆ T, IsCompact Z ∧ ∀ᶠ v in 𝓝 v₁, ∀ l ∈ T \ Z, (v, l) ∈ S) (hb : IsRLift cs χ Q S x N)
    {v₀ : Y} {l₀ : Λ} {x₀ : Λ → Reg cs} {N₀ : Λ → V →L[ℂ] V} (h₀ : IsRLift cs χ (fun l => Q (v₀, l)) T x₀ N₀) (h0S : (v₀, l₀) ∈ S) (hx₀ : x₀ l₀ = x (v₀, l₀)) (hN₀ : N₀ l₀ = N (v₀, l₀)) :
    ∃ X N', IsRLift cs χ Q (univ ×ˢ T) X N' ∧ ∀ p ∈ S, X p = x p ∧ N' p = N p := by
  obtain ⟨X, N', h1, h2⟩ := join2 (prodF_diff cs) (flatW cs χ hM) hT hQ hQ' hS hSc hSz ((rlift_iff cs χ).1 hb) ((rlift_iff cs χ).1 h₀) h0S (by simp only [hx₀]) hN₀
  obtain ⟨X', h3, h4⟩ := rlift_of cs χ h1 (x (v₀, l₀))
  exact ⟨X', N', h4, fun p hp => ⟨vc_inj cs ((h3 p (hS hp)).trans (h2 p hp).1), (h2 p hp).2⟩⟩

end Cox

end CLJOIN

open Topology Filter Set

namespace CLJOIN

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFrame)

section Base

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B → ℂ)

theorem Qb_cont : Continuous (Qb χ) := by
  refine continuous_pi fun j => ?_
  unfold Qb
  split_ifs <;> fun_prop

/-- the values `Q_v(λ)`, `v` near a point, `λ ≠ 0` fixed, span `ℂ^n` -/
theorem Qb_span {v : B → ℝ} {l : ℂ} (hl : l ≠ 0) (R : V →L[ℂ] V) (h : ∀ᶠ q in 𝓝 (v, l), R (Qb χ q) = Qb χ q) : ∀ w, R w = w := by
  have h1 : ∀ j, R (Pi.single j 1) = Pi.single j 1 := by
    intro j
    have hc : Continuous fun t : ℝ => ((v + t • Pi.single j 1, l) : (B → ℝ) × ℂ) := by fun_prop
    have h2 := (hc.tendsto 0).eventually (show ∀ᶠ q in 𝓝 ((v + (0 : ℝ) • Pi.single j 1, l) : (B → ℝ) × ℂ), R (Qb χ q) = Qb χ q by simpa using h)
    obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    set κ : ℂ := if χ.colour j = true then 1 else l with hκ
    have hκ0 : κ ≠ 0 := by rw [hκ]; split_ifs; exacts [one_ne_zero, hl]
    have h3 : Qb χ (v + t • Pi.single j 1, l) = Qb χ (v, l) + ((t : ℂ) * κ) • Pi.single j 1 := by
      funext i
      simp only [Qb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [hκ]
        split_ifs
        · simp
        · simp; ring
      · simp [Pi.single_eq_of_ne hij]
    have h4 : R (Qb χ (v, l)) = Qb χ (v, l) := h.self_of_nhds
    rw [h3, map_add, h4, map_smul] at ht
    have h5 : ((t : ℂ) * κ) ≠ 0 := mul_ne_zero (by exact_mod_cast ht0) hκ0
    exact smul_right_injective _ h5 (add_left_cancel ht)
  intro w
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  conv_rhs => rw [← Finset.univ_sum_single w]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h4 : (Pi.single k (w k) : V) = w k • Pi.single k 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h4, map_smul, h1]

/-- the frame along the family of BASE is unique -/
theorem frame_eq (hM : IsIrreducible M) {x : (B → ℝ) × ℂ → Reg cs} {p : (B → ℝ) × ℂ} (hp : p.2 ≠ 0) (hx : ContinuousAt x p) {g g' : V → V} (hg : IsFrame cs χ g (x p)) (hg' : IsFrame cs χ g' (x p))
    (h : ∀ᶠ q in 𝓝 p, g (vc cs (x q).1) = Qb χ q) (h' : ∀ᶠ q in 𝓝 p, g' (vc cs (x q).1) = Qb χ q) : g =ᶠ[𝓝 (vc cs (x p).1)] g' := by
  obtain ⟨g₀, h0⟩ := (flatW cs χ hM).2 (vc cs (x p).1) ((prodF_reg cs _).2 (x p).2)
  obtain ⟨-, -, -, h1⟩ := h0.self_of_nhds
  obtain ⟨T, hT⟩ := (h1 g).1 ((frW_iff cs χ _ g).2 hg)
  obtain ⟨T', hT'⟩ := (h1 g').1 ((frW_iff cs χ _ g').2 hg')
  have hx' : ContinuousAt (fun q => vc cs (x q).1) p := ((vc_emb cs).continuous.continuousAt).comp hx
  let R : V →L[ℂ] V := (T.symm.trans T' : V ≃L[ℂ] V)
  have h2 : ∀ᶠ q in 𝓝 p, R (Qb χ q) = Qb χ q := by
    filter_upwards [h, h', hx'.eventually hT, hx'.eventually hT'] with q a b c d
    show T' (T.symm (Qb χ q)) = _
    rw [← a, c, T.symm_apply_apply, ← d, b, ← a, c]
  have h3 := Qb_span cs χ (v := p.1) (l := p.2) hp R h2
  filter_upwards [hT, hT'] with w a b
  rw [a, b]
  have h4 : T' (T.symm (T (g₀ w))) = T (g₀ w) := h3 _
  rw [T.symm_apply_apply] at h4
  exact h4.symm

/-- the slices of the set `S` of BASE are connected: two open quarter planes that meet at the small real numbers -/
theorem slice_conn {A : Set ℂ} (h1 : A ⊆ {l | 0 < l.re}) (h2 : ∀ l : ℂ, 0 < l.re → l.im ≠ 0 → l ∈ A) {a : ℝ} (ha : 0 < a) (h3 : ∀ l : ℂ, 0 < l.re → ‖l‖ < a → l ∈ A) : IsPreconnected A := by
  have key : ∀ s : ℝ, s ≠ 0 → IsPreconnected (A ∩ {l | 0 ≤ s * l.im}) := by
    intro s hs
    have hc : Convex ℝ {l : ℂ | 0 < l.re ∧ 0 < s * l.im} := by
      have e : {l : ℂ | 0 < l.re ∧ 0 < s * l.im} = {l : ℂ | 0 < Complex.reLm l} ∩ {l : ℂ | 0 < (s • Complex.imLm) l} := by ext l; simp
      rw [e]
      exact (convex_halfSpace_gt (LinearMap.isLinear _) 0).inter (convex_halfSpace_gt (LinearMap.isLinear _) 0)
    refine hc.isPreconnected.subset_closure (fun l hl => ⟨h2 l hl.1 fun h => ?_, hl.2.le⟩) fun l hl => ?_
    · have := hl.2; rw [h, mul_zero] at this; exact lt_irrefl _ this
    · have h4 : Tendsto (fun t : ℝ => l + ((t * s : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 l) := by
        have : Continuous fun t : ℝ => l + ((t * s : ℝ) : ℂ) * Complex.I := by fun_prop
        have := this.tendsto 0
        simp only [zero_mul, Complex.ofReal_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto h4 (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht : 0 < t := ht
      have hl2 : 0 ≤ s * l.im := hl.2
      have hs2 : 0 < s * s := mul_self_pos.2 hs
      constructor
      · simpa using h1 hl.1
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
        nlinarith [mul_pos ht hs2]
  have e : A = (A ∩ {l | 0 ≤ (1 : ℝ) * l.im}) ∪ (A ∩ {l | 0 ≤ (-1 : ℝ) * l.im}) := by
    ext l
    constructor
    · intro h
      rcases le_total 0 l.im with h5 | h5
      · exact Or.inl ⟨h, by simpa using h5⟩
      · exact Or.inr ⟨h, by simpa using h5⟩
    · rintro (h | h) <;> exact h.1
  have hm : ((a / 2 : ℝ) : ℂ) ∈ A := h3 _ (by simpa using ha) (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
  rw [e]
  exact (key 1 one_ne_zero).union ((a / 2 : ℝ) : ℂ) ⟨hm, by simp⟩ ⟨hm, by simp⟩ (key (-1) (by norm_num))

/-- the positive orthant as a space -/
abbrev Ort (B : Type) : Type := {v : B → ℝ // ∀ j, 0 < v j}

/-- **statement (4)** -/
theorem join4 (hM : IsIrreducible M) {S : Set ((B → ℝ) × ℂ)} {x : (B → ℝ) × ℂ → Reg cs} (hSo : IsOpen S) (hS : S ⊆ {v | ∀ j, 0 < v j} ×ˢ {l | 0 < l.re})
    (hSi : ∀ v l, (∀ j, 0 < v j) → 0 < l.re → l.im ≠ 0 → (v, l) ∈ S)
    (hSe : ∀ v₁ : B → ℝ, (∀ j, 0 < v₁ j) → ∃ a b : ℝ, 0 < a ∧ ∀ᶠ v in 𝓝 v₁, ∀ l : ℂ, 0 < l.re → ‖l‖ < a ∨ b < ‖l‖ → (v, l) ∈ S)
    (hx : ContinuousOn x S) (hb : ∀ p ∈ S, ∃ g, IsFrame cs χ g (x p) ∧ ∀ᶠ p' in 𝓝 p, g (vc cs (x p').1) = Qb χ p')
    {v₀ : B → ℝ} {l₀ : ℂ} {x₀ : ℂ → Reg cs} {N₀ : ℂ → V →L[ℂ] V} (h₀ : IsRLift cs χ (fun l => Qb χ (v₀, l)) {l | 0 < l.re} x₀ N₀) (h0S : (v₀, l₀) ∈ S) (hx₀ : x₀ l₀ = x (v₀, l₀))
    (hN₀ : ∃ g, IsFrame cs χ g (x (v₀, l₀)) ∧ (∀ᶠ p in 𝓝 (v₀, l₀), g (vc cs (x p).1) = Qb χ p) ∧ N₀ l₀ = fderiv ℂ g (vc cs (x (v₀, l₀)).1)) :
    ∃ X N, IsRLift cs χ (Qb χ) ({v | ∀ j, 0 < v j} ×ˢ {l | 0 < l.re}) X N ∧ ∀ p ∈ S, X p = x p := by
  classical
  have hl0 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp h => by
    have h1 : 0 < p.2.re := (hS hp).2
    rw [h] at h1; exact lt_irrefl _ h1
  have hxa : ∀ p ∈ S, ContinuousAt x p := fun p hp => hx.continuousAt (hSo.mem_nhds hp)
  have hex : ∀ p, ∃ g : V → V, p ∈ S → IsFrame cs χ g (x p) ∧ ∀ᶠ p' in 𝓝 p, g (vc cs (x p').1) = Qb χ p' := fun p => by
    by_cases hp : p ∈ S
    · obtain ⟨g, hg⟩ := hb p hp; exact ⟨g, fun _ => hg⟩
    · exact ⟨id, fun h => absurd h hp⟩
  choose G hG using hex
  let N : (B → ℝ) × ℂ → V →L[ℂ] V := fun p => fderiv ℂ (G p) (vc cs (x p).1)
  have hlift : IsRLift cs χ (Qb χ) S x N := by
    intro p hp
    refine ⟨hx p hp, G p, (hG p hp).1, ?_⟩
    have h1 : ∀ᶠ p' in 𝓝 p, IsFrame cs χ (G p) (x p') := (hxa p hp).eventually (CLMAXI.frame_ev (hG p hp).1)
    filter_upwards [(h1.and (hG p hp).2.eventually_nhds).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p' h2 h3
    exact ⟨h2.2.self_of_nhds, (frame_eq cs χ hM (hl0 p' h3) (hxa p' h3) h2.1 (hG p' h3).1 h2.2 (hG p' h3).2).fderiv_eq⟩
  have hYc : Convex ℝ {v : B → ℝ | ∀ j, 0 < v j} := by
    have e : {v : B → ℝ | ∀ j, 0 < v j} = ⋂ j, {v : B → ℝ | 0 < v j} := by ext v; simp
    rw [e]; exact convex_iInter fun j => convex_halfSpace_gt (LinearMap.isLinear (LinearMap.proj j)) 0
  have hYo : IsOpen {v : B → ℝ | ∀ j, 0 < v j} := by
    have e : {v : B → ℝ | ∀ j, 0 < v j} = ⋂ j, {v : B → ℝ | 0 < v j} := by ext v; simp
    rw [e]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hYp : PreconnectedSpace (Ort B) := Subtype.preconnectedSpace hYc.isPreconnected
  let f : Ort B × ℂ → (B → ℝ) × ℂ := fun p => (p.1.1, p.2)
  have hf : Continuous f := by fun_prop
  have hTo : IsOpen {l : ℂ | 0 < l.re} := isOpen_lt continuous_const Complex.continuous_re
  have h0V : ∀ j, 0 < v₀ j := (hS h0S).1
  have hN₀' : N₀ l₀ = N (v₀, l₀) := by
    obtain ⟨g, h1, h2, h3⟩ := hN₀
    rw [h3]
    exact (frame_eq cs χ hM (hl0 _ h0S) (hxa _ h0S) h1 (hG _ h0S).1 h2 (hG _ h0S).2).fderiv_eq
  obtain ⟨X, N', h1, h2⟩ := join3 cs χ hM (Y := Ort B) (Q := Qb χ ∘ f) (S := f ⁻¹' S) (x := x ∘ f) (N := N ∘ f) (v₀ := ⟨v₀, h0V⟩) (l₀ := l₀) (x₀ := x₀) (N₀ := N₀) hTo ((Qb_cont cs χ).comp hf).continuousOn
    (fun v => by
      have : Differentiable ℂ fun l : ℂ => Qb χ (v.1, l) := differentiable_pi.2 fun j => by
        by_cases h : χ.colour j = true
        · simp only [Qb, ite_eq_left h]; exact differentiable_const _
        · simp only [Qb, ite_eq_right h]; exact differentiable_id.mul_const _
      exact this.differentiableOn)
    (fun p hp => ⟨mem_univ _, (hS hp).2⟩)
    (fun v => by
      obtain ⟨a, b, ha, h⟩ := hSe v.1 v.2
      exact slice_conn (fun l hl => (hS hl).2) (fun l h1 h2 => hSi v.1 l v.2 h1 h2) ha fun l h1 h2 => h.self_of_nhds l h1 (Or.inl h2))
    (fun v₁ => by
      obtain ⟨a, b, ha, h⟩ := hSe v₁.1 v₁.2
      refine ⟨{l : ℂ | a ≤ ‖l‖ ∧ ‖l‖ ≤ b ∧ l.im = 0 ∧ 0 ≤ l.re}, fun l hl => ?_, ?_, ?_⟩
      · refine lt_of_le_of_ne hl.2.2.2 fun h0 => ?_
        have : l = 0 := Complex.ext h0.symm hl.2.2.1
        have h3 := hl.1
        rw [this, norm_zero] at h3
        exact absurd ha h3.not_gt
      · refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ fun l hl => by simpa using hl.2.1
        exact (isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_norm continuous_const).inter ((isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)))
      · filter_upwards [(continuous_subtype_val.tendsto v₁).eventually h] with v hv l hl
        by_cases him : l.im = 0
        · refine hv l hl.1 ?_
          by_contra hcon
          push Not at hcon
          exact hl.2 ⟨hcon.1, hcon.2, him, le_of_lt hl.1⟩
        · exact hSi v.1 l v.2 hl.1 him)
    (fun p hp => (rlift_iff cs χ).2 (fun q hq => At.comp (Q := Qb χ) (x := fun p => vc cs (x p).1) (M := N) (f := f) (S := S) ((rlift_iff cs χ).1 hlift (f q) hq) hf.continuousWithinAt fun q hq => hq) p hp)
    h₀ h0S hx₀ hN₀'
  let X' : (B → ℝ) × ℂ → Reg cs := fun p => if h : ∀ j, 0 < p.1 j then X (⟨p.1, h⟩, p.2) else x p
  let N'' : (B → ℝ) × ℂ → V →L[ℂ] V := fun p => if h : ∀ j, 0 < p.1 j then N' (⟨p.1, h⟩, p.2) else 0
  have hX : ∀ q : Ort B × ℂ, X' (f q) = X q := fun q => dite_eq_left q.1.2
  have hN : ∀ q : Ort B × ℂ, N'' (f q) = N' q := fun q => dite_eq_left q.1.2
  refine ⟨X', N'', (rlift_iff cs χ).2 ?_, fun p hp => ?_⟩
  · rintro ⟨v, l⟩ ⟨hv, hl⟩
    have h3 : At (FrW cs χ) (Qb χ ∘ f) (univ ×ˢ {l | 0 < l.re}) ((fun p => vc cs (X' p).1) ∘ f) (N'' ∘ f) (⟨v, hv⟩, l) :=
      At.congr ((rlift_iff cs χ).1 h1 (⟨v, hv⟩, l) ⟨mem_univ _, hl⟩) ⟨mem_univ _, hl⟩ (Eventually.of_forall fun q => ⟨by show _ = vc cs (X' (f q)).1; rw [hX], (hN q).symm⟩)
    refine At.of_map (q := (⟨v, hv⟩, l)) (f := f) h3 ?_
    have h7 : (univ : Set (Ort B)) ×ˢ {l : ℂ | 0 < l.re} ∈ 𝓝 ((⟨v, hv⟩, l) : Ort B × ℂ) := prod_mem_nhds univ_mem (hTo.mem_nhds hl)
    have h8 : {v : B → ℝ | ∀ j, 0 < v j} ×ˢ {l : ℂ | 0 < l.re} ∈ 𝓝 (v, l) := prod_mem_nhds (hYo.mem_nhds hv) (hTo.mem_nhds hl)
    rw [nhdsWithin_eq_nhds.2 h7, show f (⟨v, hv⟩, l) = (v, l) from rfl, nhdsWithin_eq_nhds.2 h8]
    exact ((hYo.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id).map_nhds_eq (⟨v, hv⟩, l)
  · have hv := (hS hp).1
    have h3 := (h2 (⟨p.1, hv⟩, p.2) hp).1
    exact (hX (⟨p.1, hv⟩, p.2)).trans h3

end Base

end CLJOIN

open Topology Filter Set

namespace CLJOIN

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLMAXI (IsFrame)

section Use

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

local notation "V" => (B → ℂ)

/-- CLOSING: two lifts of one `Q` in the regular points, on a preconnected set, that are equal with their frames at one point are equal. (For BASE: the two lifts on `V × {Im λ < 0}` from the two ends.) -/
theorem rlift_eq (hM : IsIrreducible M) {P : Type*} [TopologicalSpace P] {Q : P → V} {S : Set P} (hS : IsPreconnected S) {x x' : P → Reg cs} {N N' : P → V →L[ℂ] V} (h : IsRLift cs χ Q S x N) (h' : IsRLift cs χ Q S x' N')
    {p : P} (hp : p ∈ S) (h1 : x p = x' p) (h2 : N p = N' p) : ∀ q ∈ S, x q = x' q ∧ N q = N' q := fun q hq => by
  have h3 := lift_eq_of_preconnected (flatW cs χ hM) hS ((rlift_iff cs χ).1 h) ((rlift_iff cs χ).1 h') hp (by simp only [h1]) h2 q hq
  exact ⟨vc_inj cs h3.1, h3.2⟩

end Use

end CLJOIN
