/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Library.MilnorTools.SumNonposZero

@[expose] public section

/-!
# Coverings, deck groups and the complex structure of a space of stability conditions

HAND PROOF. (1) A map that is a linear isomorphism in charts is a local biholomorphism, and a continuous lift of a local biholomorphism through a local biholomorphism is one also (`ld_lin`, `ld_lift`): write the map as chart, linear map, inverse chart. (2) `cov_iso`: two simply connected
coverings of a locally path connected space are isomorphic, by the lifting property in both directions. `deck_iso`: an isomorphism of a covering with a quotient covering by a group `G` takes the deck transformations to `G`. (3) `ev_lin`: if the classes of the `S_i` generate `K_0`, an additive
function is 0 when it is 0 at the `S_i`, so its value at an object is a linear function of its values at the `S_i`. So each autoequivalence of the braid group acts linearly on the central charges at the `S_i` (`br_lin`), and the linear map is unique, because the central charges fill an open set
(`lin_uniq`). This gives the representation `ρ` of the group on `ℂ^B` (`rho_ex`). (4) `sAtlas_ex`, `s_mfd`: the restrictions of the central charge to open sets are an atlas, and each change of charts is the identity. In this atlas the group acts by biholomorphic maps, and the central charge and the map to the
orbit space are local biholomorphisms (`act_ld`, `Zc_ld`, `cl_ld`). (5) `free`: if `g σ = σ`, then `σ' ↦ g σ'` and the identity are two lifts of the class map that agree at one point, so they are equal on the connected space, and `g = 1`. So the class map is a quotient covering (`quo_cov`).
(6) `lift_quo`: let `p : X → Z` and `o : E → Z` be the quotient coverings of `G` and `W`, `X` simply connected and `E` path connected. Then `p` lifts to `P : X → E`. For `g ∈ G` the maps `P(g x)` and `w P(x)`, with `w` from one point, are lifts of the same map, so they are equal; this defines `κ(g) = w`,
and `κ` is a homomorphism, because `W` acts freely. Lifting of paths shows that `P` is surjective, so `κ` is surjective. If `P(x) = P(y)`, then `x = g y` with `κ(g) = 1`, so `P` is the quotient covering of the kernel of `κ`.

FIDELITY. A support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABUC

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG STABZ

section Source

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **THE NATURAL STRUCTURE** of `Stab(D)`: its charts are exactly the restrictions of the central charge `σ ↦ (Z_σ(S_i))_i` to open sets on which this map is a chart (Bridgeland's structure, in the basis `[S_i]` of `K_0(D)`). -/
def IsSAtlas (S : B → DQ B) (c : ChartedSpace (B → ℂ) (Stab B)) : Prop := c.atlas = {h : OpenPartialHomeomorph (Stab B) (B → ℂ) | Set.EqOn h (Zc S) h.source}

end Source

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

/-- the projection `σ ↦ Ξ[σ]` from `Stab(D)` to `V_ℂ^reg / W` -/
noncomputable def pr {B W : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (Ξ : StabBr B → Orb cs) (σ : Stab B) : Orb cs := Ξ (cl σ)

end STABUC

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABUC

section Loc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [ChartedSpace E X] [ChartedSpace E Y] [ChartedSpace E Z]

theorem ld_congr {f g : X → Y} {x : X} (h : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω g x) (hf : ∀ᶠ y in 𝓝 x, f y = g y) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f x := by
  obtain ⟨Φ, hx, hg⟩ := h
  obtain ⟨V, h1, h2, h3⟩ := eventually_nhds_iff.1 hf
  let K := Φ.toOpenPartialHomeomorph.restrOpen V h2
  have hs : K.source = Φ.source ∩ V := OpenPartialHomeomorph.restrOpen_source _ _ _
  refine ⟨⟨K.toPartialEquiv, K.open_source, K.open_target, ?_, ?_⟩, ?_, ?_⟩
  · exact Φ.contMDiffOn_toFun.mono fun y hy => by have : y ∈ K.source := hy; rw [hs] at this; exact this.1
  · refine Φ.contMDiffOn_invFun.mono fun y hy => ?_
    have h4 : K.symm y ∈ K.source := K.map_target hy
    rw [hs] at h4
    have h5 : Φ.toOpenPartialHomeomorph (K.symm y) = y := K.right_inv hy
    rw [← h5]; exact Φ.map_source h4.1
  · show x ∈ K.source
    rw [hs]; exact ⟨hx, h3⟩
  · intro y hy
    have hy : y ∈ K.source := hy
    rw [hs] at hy
    exact (h1 y hy.2).trans (hg hy.1)

theorem ld_comp {f : X → Y} {g : Y → Z} {x : X} (hf : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f x) (hg : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω g (f x)) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω (fun y => g (f y)) x :=
  IsLocalDiffeomorphAt.comp (K := 𝓘(ℂ, E)) (P := Z) hf hg

theorem ld_clm (L : E ≃L[ℂ] E) (z : E) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L z :=
  ⟨⟨L.toHomeomorph.toOpenPartialHomeomorph.toPartialEquiv, isOpen_univ, isOpen_univ, L.contDiff.contMDiff.contMDiffOn, L.symm.contDiff.contMDiff.contMDiffOn⟩, trivial, fun _ _ => rfl⟩

/-- a chart of the atlas is a local biholomorphism -/
theorem ld_chart [IsManifold 𝓘(ℂ, E) ω X] {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X) {x : X} (hx : x ∈ c.source) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c x :=
  ⟨⟨c.toPartialEquiv, c.open_source, c.open_target, contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc), contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)⟩, hx, fun _ _ => rfl⟩

theorem ld_chart_symm [IsManifold 𝓘(ℂ, E) ω X] {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X) {z : E} (hz : z ∈ c.target) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm z :=
  ⟨⟨c.symm.toPartialEquiv, c.open_target, c.open_source, contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc), contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)⟩, hz, fun _ _ => rfl⟩

/-- a map that is a linear isomorphism in charts is a local biholomorphism -/
theorem ld_lin [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℂ, E) ω Y] {f : X → Y} {x : X} {c : OpenPartialHomeomorph X E} (hc : c ∈ atlas E X) (hx : x ∈ c.source) {d : OpenPartialHomeomorph Y E} (hd : d ∈ atlas E Y) (L : E ≃L[ℂ] E)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ d.source ∧ d (f y) = L (c y)) : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω f x := by
  have h0 := h.self_of_nhds
  have h1 : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω L (c x) := ld_clm L _
  have h2 : IsLocalDiffeomorphAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω d.symm (L (c x)) := ld_chart_symm hd (by rw [← h0.2]; exact d.map_source h0.1)
  refine ld_congr (ld_comp (ld_comp (ld_chart hc hx) h1) h2) ?_
  filter_upwards [h] with y hy
  show f y = d.symm (L (c y))
  rw [← hy.2, d.left_inv hy.1]

/-- a continuous lift of a local biholomorphism through a local biholomorphism is a local biholomorphism -/
theorem ld_lift {f : X → Y} {p : Y → Z} (hf : Continuous f) (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ω p) (hq : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ω fun x => p (f x)) : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ω f := fun x => by
  have h1 := hp (f x)
  refine ld_congr (ld_comp (hq x) h1.localInverse_isLocalDiffeomorphAt) ?_
  filter_upwards [hf.continuousAt.eventually h1.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

end Loc

section Cov

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- a covering space of a Hausdorff space is Hausdorff -/
theorem cov_t2 {p : X → Z} (hp : IsCoveringMap p) [T2Space Z] : T2Space X := ⟨fun x y hxy => by
  by_cases h : p x = p y
  · exact hp.isSeparatedMap x y h hxy
  · obtain ⟨U, V, h1, h2, h3, h4, h5⟩ := t2_separation h
    exact ⟨p ⁻¹' U, p ⁻¹' V, h1.preimage hp.continuous, h2.preimage hp.continuous, h3, h4, h5.preimage p⟩⟩

/-- the total space of a covering of a locally path connected space is locally path connected -/
theorem cov_lpc {p : X → Z} (hp : IsLocalHomeomorph p) [LocallyPathConnectedSpace Z] : LocallyPathConnectedSpace X := by
  let _ : ChartedSpace Z X := { atlas := Set.univ, chartAt := fun x => (hp x).choose, mem_chart_source := fun x => (hp x).choose_spec.1, chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyPathConnectedSpace Z X

/-- two simply connected coverings are isomorphic, with given base points -/
theorem cov_iso [SimplyConnectedSpace X] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Z] {p : X → Z} {q : Y → Z} (hp : IsCoveringMap p) (hq : IsCoveringMap q) {x₀ : X} {y₀ : Y} (h : q y₀ = p x₀) :
    ∃ Φ : Y ≃ₜ X, Φ y₀ = x₀ ∧ ∀ y, p (Φ y) = q y := by
  have := cov_lpc hp.isLocalHomeomorph
  have := cov_lpc hq.isLocalHomeomorph
  obtain ⟨F, ⟨f1, f2⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨q, hq.continuous⟩ y₀ x₀ h.symm
  obtain ⟨G, ⟨g1, g2⟩, -⟩ := hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x₀ y₀ h
  have h1 : (G : X → Y) ∘ F = id := hq.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id (by rw [← Function.comp_assoc, g2]; exact f2) y₀ (by show G (F y₀) = y₀; rw [f1, g1])
  have h2 : (F : Y → X) ∘ G = id := hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id (by rw [← Function.comp_assoc, f2]; exact g2) x₀ (by show F (G x₀) = x₀; rw [g1, f1])
  exact ⟨⟨⟨F, G, congrFun h1, congrFun h2⟩, F.continuous, G.continuous⟩, f1, congrFun f2⟩

/-- an isomorphism of a covering `q` with a quotient covering `p` takes the deck transformations to the group -/
theorem deck_iso {G : Type*} [Group G] [MulAction G X] {p : X → Z} {q : Y → Z} (hp : IsQuotientCoveringMap p G) [PreconnectedSpace X] [Nonempty X] (Φ : Y ≃ₜ X) (hΦ : ∀ y, p (Φ y) = q y) :
    ∃ δ : deck q ≃* G, ∀ (d : deck q) (y : Y), Φ (d • y) = δ d • Φ y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hc := hp.isCoveringMap
  have hcs := hp.toContinuousConstSMul
  have hca := hp.isCancelSMul
  have h1 : ∀ d : deck q, ∃ g : G, ∀ y, Φ (d • y) = g • Φ y := fun d => by
    have h2 : p (Φ (d • Φ.symm x₀)) = p x₀ := by rw [hΦ, deck.proj_smul (p := q), ← hΦ, Φ.apply_symm_apply]
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h2
    have h3 : (fun x => Φ (d • Φ.symm x)) = fun x => g • x := by
      refine hc.eq_of_comp_eq (Φ.continuous.comp ((continuous_const_smul d).comp Φ.symm.continuous)) (continuous_const_smul g) (funext fun x => ?_) x₀ hg.symm
      show p (Φ (d • Φ.symm x)) = p (g • x)
      rw [hΦ, deck.proj_smul (p := q), ← hΦ, Φ.apply_symm_apply, hp.map_smul]
    exact ⟨g, fun y => by have := congrFun h3 (Φ y); simpa only [Φ.symm_apply_apply] using this⟩
  choose δ hδ using h1
  have hm : ∀ d d', δ (d * d') = δ d * δ d' := fun d d' => IsCancelSMul.right_cancel _ _ x₀ (by
    have := hδ (d * d') (Φ.symm x₀)
    rw [Φ.apply_symm_apply] at this
    rw [← this, mul_smul, hδ, hδ, Φ.apply_symm_apply, mul_smul])
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' δ hm) ⟨fun d d' h => ?_, fun g => ?_⟩, hδ⟩
  · have h : δ d = δ d' := h
    refine Subtype.ext (Homeomorph.ext fun y => Φ.injective ?_)
    exact (hδ d y).trans ((by rw [h]) : _) |>.trans (hδ d' y).symm
  · let k : Y ≃ₜ Y := (Φ.trans (Homeomorph.smul g)).trans Φ.symm
    have hk : k ∈ deck q := by
      refine deck.mem_iff.2 (funext fun y => ?_)
      show q (Φ.symm (g • Φ y)) = q y
      rw [← hΦ, Φ.apply_symm_apply, hp.map_smul, hΦ]
    refine ⟨⟨k, hk⟩, IsCancelSMul.right_cancel _ _ x₀ ?_⟩
    have := hδ ⟨k, hk⟩ (Φ.symm x₀)
    rw [Φ.apply_symm_apply] at this
    show δ ⟨k, hk⟩ • x₀ = g • x₀
    rw [← this]
    show Φ (Φ.symm (g • Φ (Φ.symm x₀))) = g • x₀
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply]

end Cov

end STABUC

end

section

namespace STABUC

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab STABZ

open scoped ZeroObject

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {ι : Type} (S : ι → C) (hK : ∀ f : C → ℂ, IsAdd f → (∀ i, f (S i) = 0) → ∀ E, f E = 0)

/-- the additive functions are a vector space -/
def AddF (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] : Submodule ℂ (C → ℂ) where
  carrier := {f | IsAdd f}
  add_mem' := fun {f g} hf hg t ht => by
    show f t.obj₂ + g t.obj₂ = (f t.obj₁ + g t.obj₁) + (f t.obj₃ + g t.obj₃)
    rw [hf t ht, hg t ht]; ring
  zero_mem' := fun t ht => (add_zero (0 : ℂ)).symm
  smul_mem' := fun a f hf t ht => by
    show a * f t.obj₂ = a * f t.obj₁ + a * f t.obj₃
    rw [hf t ht]; ring

include hK in
/-- if the classes of the `S_i` generate `K_0`, then the value of an additive function at `E` is a linear function of its values at the `S_i` -/
theorem ev_lin (E : C) : ∃ l : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ f : C → ℂ, IsAdd f → f E = l fun i => f (S i) := by
  let ev : AddF C →ₗ[ℂ] (ι → ℂ) := { toFun := fun f i => f.1 (S i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev : LinearMap.ker ev = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun f hf => Subtype.ext (funext fun E => hK f.1 f.2 (fun i => congrFun hf i) E)
  obtain ⟨k, hk⟩ := ev.exists_leftInverse_of_injective hev
  let at' : AddF C →ₗ[ℂ] ℂ := { toFun := fun f => f.1 E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨at'.comp k, fun f hf => ?_⟩
  have h1 : k (ev ⟨f, hf⟩) = ⟨f, hf⟩ := LinearMap.congr_fun hk ⟨f, hf⟩
  show f E = at' (k (ev ⟨f, hf⟩))
  rw [h1]; rfl

/-- the central charges at the `S_i` -/
def Zv (σ : Cond C) : ι → ℂ := fun i => σ.Z (S i)

/-- the permutations that act linearly through the central charge, with their inverses -/
def LinG : Subgroup (Equiv.Perm (Cond C)) where
  carrier := {π | (∃ L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ), ∀ σ, Zv S (π σ) = L (Zv S σ)) ∧ ∃ L : (ι → ℂ) →ₗ[ℂ] (ι → ℂ), ∀ σ, Zv S (π.symm σ) = L (Zv S σ)}
  one_mem' := ⟨⟨LinearMap.id, fun _ => rfl⟩, ⟨LinearMap.id, fun _ => rfl⟩⟩
  mul_mem' := by
    rintro a b ⟨⟨L, h1⟩, ⟨L', h2⟩⟩ ⟨⟨K, h3⟩, ⟨K', h4⟩⟩
    exact ⟨⟨L.comp K, fun σ => (h1 (b σ)).trans (congrArg L (h3 σ))⟩, ⟨K'.comp L', fun σ => (h4 (a.symm σ)).trans (congrArg K' (h2 σ))⟩⟩
  inv_mem' := fun {a} h => ⟨h.2, h.1⟩

include hK in
theorem br_lin [Linear ℂ C] (s : C → Prop) : Br s ≤ LinG S := by
  choose l hl using ev_lin S hK
  refine (Subgroup.closure_le _).2 ?_
  rintro π ⟨S', Φ, -, hΦ, hc⟩
  obtain ⟨h1, -, ⟨h2, h3⟩, -⟩ := hΦ
  refine ⟨⟨LinearMap.pi fun i => l (Φ.objPreimage (S i)), fun σ => funext fun i => ?_⟩, ⟨LinearMap.pi fun i => l (Φ.obj (S i)), fun σ => funext fun i => ?_⟩⟩
  · show (π σ).Z (S i) = l (Φ.objPreimage (S i)) (Zv S σ)
    rw [← add_iso (π σ).add (Φ.objObjPreimageIso (S i)), (hc σ).1]
    exact hl _ _ (isAdd_Z σ)
  · show (π.symm σ).Z (S i) = l (Φ.obj (S i)) (Zv S σ)
    have h4 := (hc (π.symm σ)).1 (S i)
    rw [Equiv.apply_symm_apply] at h4
    rw [← h4]
    exact hl _ _ (isAdd_Z σ)

end Gen

end STABUC

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABUC

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG VIII10C.CatStab STABZ

section Str

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {S : B → DQ B}

theorem lin_uniq (hZ : IsLocalHomeomorph (Zc S)) [Nonempty (Stab B)] {L L' : (B → ℂ) →ₗ[ℂ] (B → ℂ)} (h : ∀ σ, L (Zc S σ) = L' (Zc S σ)) : L = L' := by
  have h1 : LinearMap.ker (L - L') = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ?_
    obtain ⟨σ⟩ := ‹Nonempty (Stab B)›
    refine ⟨Zc S σ, mem_interior.2 ⟨Set.range (Zc S), ?_, hZ.isOpenMap.isOpen_range, ⟨σ, rfl⟩⟩⟩
    rintro _ ⟨τ, rfl⟩
    show (L - L') (Zc S τ) = 0
    rw [LinearMap.sub_apply, h, sub_self]
  exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 h1)

/-- **the representation of `Br(D)` on `ℂ^B`** -/
theorem rho_ex (hZ : IsLocalHomeomorph (Zc S)) (hK : K0Gen S) [Nonempty (Stab B)] : ∃ ρ : Gr B →* ((B → ℂ) ≃L[ℂ] (B → ℂ)), ∀ (g : Gr B) (σ : Stab B), Zc S (g • σ) = ρ g (Zc S σ) := by
  have h1 : ∀ g : Gr B, ∃ L : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ σ : Stab B, Zc S (g • σ) = L (Zc S σ) := fun g => (br_lin S hK _ g.2).1
  choose L hL using h1
  have h2 : ∀ g g', L (g * g') = (L g).comp (L g') := fun g g' => lin_uniq hZ fun σ => by
    rw [← hL, mul_smul, hL, hL]; rfl
  have h3 : L 1 = LinearMap.id := lin_uniq hZ fun σ => by rw [← hL, one_smul]; rfl
  let R : Gr B → ((B → ℂ) ≃L[ℂ] (B → ℂ)) := fun g => (LinearEquiv.ofLinearMap (L g) (L g⁻¹) (by rw [← h2, mul_inv_cancel, h3]) (by rw [← h2, inv_mul_cancel, h3])).toContinuousLinearEquiv
  exact ⟨MonoidHom.mk' R fun g g' => ContinuousLinearEquiv.ext (funext fun v => LinearMap.congr_fun (h2 g g') v), fun g σ => hL g σ⟩

theorem sAtlas_ex (hZ : IsLocalHomeomorph (Zc S)) : ∃ c : ChartedSpace (B → ℂ) (Stab B), IsSAtlas S c :=
  ⟨{ atlas := {h : OpenPartialHomeomorph (Stab B) (B → ℂ) | Set.EqOn h (Zc S) h.source}
     chartAt := fun σ => (hZ σ).choose
     mem_chart_source := fun σ => (hZ σ).choose_spec.1
     chart_mem_atlas := fun σ x _ => (congrFun (hZ σ).choose_spec.2 x).symm }, rfl⟩

variable [c : ChartedSpace (B → ℂ) (Stab B)] (hc : IsSAtlas S c)

include hc in
theorem s_atl {h : OpenPartialHomeomorph (Stab B) (B → ℂ)} (hh : h ∈ atlas (B → ℂ) (Stab B)) : Set.EqOn h (Zc S) h.source := by
  have h1 : h ∈ c.atlas := hh
  rw [hc] at h1; exact h1

include hc in
theorem s_mfd : IsManifold 𝓘(ℂ, B → ℂ) ω (Stab B) := by
  refine isManifold_of_contDiffOn _ _ _ fun h h' hh hh' => ?_
  rintro v ⟨hv, -⟩
  replace hv : v ∈ (h.symm ≫ₕ h').source := hv
  refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(h.symm ≫ₕ h').open_source.mem_nhds hv] with u hu
  rw [OpenPartialHomeomorph.trans_source] at hu
  have hu1 : u ∈ h.target := hu.1
  show h' (h.symm u) = u
  rw [s_atl hc hh' hu.2, ← s_atl hc hh (h.map_target hu1), h.right_inv hu1]

variable {ρ : Gr B →* ((B → ℂ) ≃L[ℂ] (B → ℂ))} (hρ : ∀ (g : Gr B) (σ : Stab B), Zc S (g • σ) = ρ g (Zc S σ))

include hc hρ in
/-- `Br(D)` acts by biholomorphic maps -/
theorem act_ld (g : Gr B) : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω fun σ : Stab B => g • σ := fun σ => by
  have := s_mfd hc
  refine ld_lin (chart_mem_atlas (B → ℂ) σ) (mem_chart_source _ σ) (chart_mem_atlas (B → ℂ) (g • σ)) (ρ g) ?_
  filter_upwards [(chartAt (B → ℂ) σ).open_source.mem_nhds (mem_chart_source _ σ), (continuous_const_smul g).continuousAt.eventually ((chartAt (B → ℂ) (g • σ)).open_source.mem_nhds (mem_chart_source _ (g • σ)))] with τ h1 h2
  refine ⟨h2, ?_⟩
  rw [s_atl hc (chart_mem_atlas _ _) h2, s_atl hc (chart_mem_atlas _ _) h1, hρ]

include hc in
/-- the central charge is a local biholomorphism -/
theorem Zc_ld : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (Zc S) := fun σ => by
  have := s_mfd hc
  refine ld_congr (ld_chart (chart_mem_atlas (B → ℂ) σ) (mem_chart_source _ σ)) ?_
  filter_upwards [(chartAt (B → ℂ) σ).open_source.mem_nhds (mem_chart_source _ σ)] with τ h1
  exact (s_atl hc (chart_mem_atlas _ _) h1).symm

include hc hρ in
/-- the class map is a local biholomorphism -/
theorem cl_ld [c' : ChartedSpace (B → ℂ) (StabBr B)] (hc' : IsZAtlas S c') [IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B)] : IsLocalDiffeomorph 𝓘(ℂ, B → ℂ) 𝓘(ℂ, B → ℂ) ω (cl : Stab B → StabBr B) := fun σ => by
  have := s_mfd hc
  have h0 : chartAt (B → ℂ) (cl σ) ∈ c'.atlas := chart_mem_atlas (B → ℂ) (cl σ)
  rw [hc'] at h0
  obtain ⟨σ', h1, h2⟩ := h0 _ (mem_chart_source _ (cl σ))
  obtain ⟨g, rfl⟩ := (cl_iff _ _).1 h1
  refine ld_lin (chart_mem_atlas (B → ℂ) σ) (mem_chart_source _ σ) (chart_mem_atlas (B → ℂ) (cl σ)) (ρ g) ?_
  filter_upwards [(chartAt (B → ℂ) σ).open_source.mem_nhds (mem_chart_source _ σ), cl_cont.continuousAt.eventually ((chartAt (B → ℂ) (cl σ)).open_source.mem_nhds (mem_chart_source _ (cl σ))),
    (continuous_const_smul g).continuousAt.eventually h2] with τ h3 h4 h5
  refine ⟨h4, ?_⟩
  rw [cl_smul] at h5
  rw [h5, hρ, s_atl hc (chart_mem_atlas _ _) h3]

end Str

section Free

variable {B : Type} [Fintype B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- **`Br(D)` acts freely** on a connected `Stab(D)`: an element with a fixed point is a lift of the class map that agrees with the identity at one point -/
theorem free (hc : IsCoveringMap (cl : Stab B → StabBr B)) [PreconnectedSpace (Stab B)] {g : Gr B} {σ : Stab B} (h : g • σ = σ) : g = 1 := by
  have h1 : (fun τ : Stab B => g • τ) = id := hc.eq_of_comp_eq (continuous_const_smul g) continuous_id (funext fun τ => cl_smul g τ) σ h
  exact Subtype.ext (Equiv.ext fun τ => congrFun h1 τ)

variable [DecidableEq B] {A : TropAtlas} {S : B → DQ B}

theorem quo_cov {Ω : StabBr B ≃ₜ A.S} (hL : Loc A S Ω) (hK : K0Gen S) [PreconnectedSpace (Stab B)] : IsQuotientCoveringMap (cl : Stab B → StabBr B) (Gr B) where
  toIsQuotientMap := cl_open.isQuotientMap cl_cont cl_surj
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := fun {σ τ} => cl_iff σ τ
  disjoint := fun σ => by
    obtain ⟨r, h1, h2⟩ := ball_inj hL hK σ
    refine ⟨Bl σ r, (bl_open σ h1).mem_nhds (Or.inl rfl), fun g => ?_⟩
    rintro ⟨_, ⟨τ, h3, rfl⟩, h4⟩
    exact free (cl_cov hL hK) (h2 _ h4 _ h3 (cl_smul g τ))

end Free

end STABUC

end

section

open Topology Filter

namespace STABUC

section Lift

variable {X E Z G W : Type*} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Z] [Group G] [MulAction G X] [Group W] [MulAction W E]

/-- Let `p : X → Z` and `o : E → Z` be the quotient coverings of `G` and `W`, `X` simply connected and `E` path connected. Then `p` lifts to `P : X → E`; there is a surjective homomorphism `κ : G → W` with `P(gx) = κ(g) P(x)`; and `P` is the quotient covering of the kernel of `κ`. -/
theorem lift_quo {p : X → Z} {o : E → Z} (hp : IsQuotientCoveringMap p G) (ho : IsQuotientCoveringMap o W) [SimplyConnectedSpace X] [PathConnectedSpace E] [LocallyPathConnectedSpace Z] :
    ∃ (P : X → E) (κ : G →* W), Continuous P ∧ (∀ x, o (P x) = p x) ∧ (∀ (g : G) x, P (g • x) = κ g • P x) ∧ Function.Surjective κ ∧ IsQuotientCoveringMap P κ.ker := by
  have hpc := hp.isCoveringMap
  have hoc := ho.isCoveringMap
  have := cov_lpc hpc.isLocalHomeomorph
  have i1 := hp.toContinuousConstSMul
  have i2 := ho.toContinuousConstSMul
  have i3 := ho.isCancelSMul
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨e₀, he₀⟩ := ho.surjective (p x₀)
  obtain ⟨P, ⟨P0, hP⟩, -⟩ := hoc.existsUnique_continuousMap_lifts ⟨p, hpc.continuous⟩ x₀ e₀ he₀
  have hP : ∀ x, o (P x) = p x := congrFun hP
  have h1 : ∀ g : G, ∃ w : W, ∀ x, P (g • x) = w • P x := fun g => by
    obtain ⟨w, hw⟩ := ho.apply_eq_iff_mem_orbit.1 (show o (P (g • x₀)) = o (P x₀) by rw [hP, hP, hp.map_smul])
    refine ⟨w, congrFun (hoc.eq_of_comp_eq (g₁ := fun x => P (g • x)) (g₂ := fun x => w • P x) (P.continuous.comp (continuous_const_smul g)) (P.continuous.const_smul w) (funext fun x => ?_) x₀ hw.symm)⟩
    show o (P (g • x)) = o (w • P x)
    rw [hP, hp.map_smul, ho.map_smul, hP]
  choose κ hκ using h1
  have hm : ∀ g g', κ (g * g') = κ g * κ g' := fun g g' => IsCancelSMul.right_cancel _ _ (P x₀) (by rw [← hκ, mul_smul, hκ, hκ, mul_smul])
  have hs : Function.Surjective P := fun e => by
    obtain ⟨γ⟩ : Nonempty (Path (P x₀) e) := ⟨PathConnectedSpace.somePath _ _⟩
    obtain ⟨Γ, g1, g2⟩ := hpc.exists_path_lifts ⟨fun t => o (γ t), hoc.continuous.comp γ.continuous⟩ x₀ (by show o (γ 0) = p x₀; rw [γ.source, hP])
    have h2 : (fun t => P (Γ t)) = γ := hoc.eq_of_comp_eq (P.continuous.comp Γ.continuous) γ.continuous (funext fun t => (hP _).trans (congrFun g1 t)) 0 (by show P (Γ 0) = γ 0; rw [g2, γ.source])
    exact ⟨Γ 1, (congrFun h2 1).trans γ.target⟩
  have hl : IsLocalHomeomorph P := IsLocalHomeomorph.of_comp (g := o) (f := P) (by have : o ∘ P = p := funext hP; rw [this]; exact hpc.isLocalHomeomorph) hoc.isLocalHomeomorph P.continuous
  refine ⟨P, MonoidHom.mk' κ hm, P.continuous, hP, hκ, fun w => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hs (w • P x₀)
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (show p x = p x₀ by rw [← hP, hx, ho.map_smul, hP])
    have hg : g • x₀ = x := hg
    exact ⟨g, IsCancelSMul.right_cancel _ _ (P x₀) (by show κ g • P x₀ = w • P x₀; rw [← hκ, hg, hx])⟩
  · exact
    { toIsQuotientMap := hl.isOpenMap.isQuotientMap P.continuous hs
      continuous_const_smul := fun g => continuous_const_smul (g : G)
      apply_eq_iff_mem_orbit := fun {x y} => by
        constructor
        · intro h
          obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (show p x = p y by rw [← hP, h, hP])
          have hg : g • y = x := hg
          refine ⟨⟨g, ?_⟩, hg⟩
          show κ g = 1
          exact IsCancelSMul.right_cancel _ _ (P y) (by rw [← hκ, hg, h, one_smul])
        · rintro ⟨⟨g, hg⟩, h⟩
          have hg : κ g = 1 := hg
          have h : g • y = x := h
          rw [← h, hκ, hg, one_smul]
      disjoint := fun x => by
        obtain ⟨U, hU, h⟩ := hp.disjoint x
        exact ⟨U, hU, fun g hg => Subtype.ext (h g.1 hg)⟩ }

end Lift

end STABUC

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABUC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open BRCHART VIII10C.DG STABZ

section Reg

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem oc_qc : IsQuotientCoveringMap (oc cs) W := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

theorem reg_pc : PathConnectedSpace (Reg cs) := by
  obtain ⟨e⟩ : Nonempty (Reg cs) := inferInstance
  exact isPathConnected_iff_pathConnectedSpace.1 (reg_path cs e.2)

end Reg

end STABUC

end
