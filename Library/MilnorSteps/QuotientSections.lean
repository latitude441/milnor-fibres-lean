/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.DimTwo

@[expose] public section

/-! # The quotient of a flat by the free action of `ℂ^*`, with its line bundles

Supporting facts for Lemma A.17. `X_𝓜` is the part of a flat on the fan side without 0, a submanifold of `𝓜 ∖ {0}`, and `𝓑(X) = X_𝓜 / ℂ^*`. `HolSub` is "holomorphic on a part of the submanifold" for the atlas of `𝓜 ∖ {0}`, `SecB l U` is the set of the sections of `𝒪(l)` over a part `U` of `𝓑(X)` as the paper defines them, and `SecP l U` is
the same for a projective space: the functions on the cone over `U` that are holomorphic and homogeneous of degree `l`.

HAND PROOF of `sections_iff`. Let `u` be the global coordinate with `u(e^t * z) = e^t u(z)`; it maps `X_𝓜` onto `X_ℂ ∖ {0}`. (1) The inverse image of `U` in `X_𝓜` goes to the cone over `U`, which is open (`cone_open`). (2) Let `f` be holomorphic on the inverse image. Near a point it is `F ∘ c` with a chart `c` of the atlas, and `c ∘ u⁻¹` is holomorphic. So
`f ∘ u⁻¹` is holomorphic on the cone. (3) Conversely let `f ∘ u⁻¹` be holomorphic on the cone and let `g : ℂ^B → X_ℂ` be a linear projection. Then `f = F ∘ u` with `F = (f ∘ u⁻¹) ∘ g`, and `u` is a chart. (4) As each `c ≠ 0` is `e^t` with `t = log c`, the rule `f(e^t * z) = e^(lt) f(z)` is the rule `F(c x) = c^l F(x)`.

FIDELITY. For `l = 0` the statement says that the homeomorphism `e` carries the holomorphic functions on each open set to the holomorphic functions, that is, it is an isomorphism of complex manifolds. For each `l` it says that `𝒪(l)` corresponds to the bundle of the homogeneous functions of degree `l`, which for `l = 1` is the hyperplane bundle.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/


namespace PLZ5

open Topology Filter LinearAlgebra.Projectivization
open F16 CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS CONFN ENDN EXTENDM

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `f` is holomorphic on the part `U` of the submanifold `X_𝓜`: near each point of `U` it is the restriction of a holomorphic function of the coordinates of a chart of the atlas `𝒜` of `𝓜 ∖ {0}` -/
def HolSub (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (S : Set (B →₀ ℝ)) (U : Set (XMo M S)) (f : XMo M S → ℂ) : Prop :=
  ∀ z ∈ U, ∃ c ∈ 𝒜, z.1 ∈ c.source ∧ ∃ (N : Set (B → ℂ)) (F : (B → ℂ) → ℂ), IsOpen N ∧ c z.1 ∈ N ∧ DifferentiableOn ℂ F N ∧ ∀ z' ∈ U, z'.1 ∈ c.source → c z'.1 ∈ N → f z' = F (c z'.1)

/-- `f` is a section of `𝒪(l)` over the part `U` of `𝓑(X) = X_𝓜 / ℂ^*`: holomorphic on the inverse image of `U`, with `f(e^t * z) = e^(lt) f(z)`. For `l = 0` these are the holomorphic functions on `U`. -/
def SecB (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (S : Set (B →₀ ℝ)) (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (l : ℤ)
    (U : Set (Quot (OrbR (M := M) S χ m ro))) (f : XMo M S → ℂ) : Prop :=
  HolSub 𝒜 S {z | Quot.mk _ z ∈ U} f ∧ ∀ (t : ℂ) (z z' : XMo M S), Quot.mk _ z ∈ U → z'.1 = stA χ m ro t z.1 → f z' = Complex.exp (l * t) * f z

/-- the cone without 0 over a part `U` of a projective space -/
def Cone {E : Type} [AddCommGroup E] [Module ℂ E] (U : Set (ℙ ℂ E)) : Set E := {x | ∃ h : x ≠ 0, Projectivization.mk ℂ x h ∈ U}

/-- `F` is a section over `U` of the bundle `𝒪(l)` of a projective space, `𝒪(1)` the hyperplane bundle: holomorphic on the cone over `U` without 0 and homogeneous of degree `l` -/
def SecP {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : ℤ) (U : Set (ℙ ℂ E)) (F : E → ℂ) : Prop :=
  DifferentiableOn ℂ F (Cone U) ∧ ∀ (c : ℂ) (x : E), c ≠ 0 → x ∈ Cone U → F (c • x) = c ^ l * F x

theorem cone_open {S : Set (B →₀ ℝ)} {U : Set (ℙ ℂ (XC M S))} (hU : IsOpen U) : IsOpen (Cone U) := by
  have h : Cone U = Subtype.val '' {x : {x : XC M S // x ≠ 0} | Projectivization.mk ℂ x.1 x.2 ∈ U} := by
    ext x; constructor
    · rintro ⟨h, h1⟩; exact ⟨⟨x, h⟩, h1, rfl⟩
    · rintro ⟨x, h1, rfl⟩; exact ⟨x.2, h1⟩
  rw [h]
  refine (isOpen_compl_singleton (x := (0 : XC M S))).isOpenMap_subtype_val _ ?_
  exact hU.preimage (continuous_quot_mk (r := (projectivizationSetoid ℂ (XC M S)).r))

/-- **the quotient of the flat is the projective space, with all bundles `𝒪(l)`** -/
theorem sections_iff (S : Set (B →₀ ℝ)) (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ)) (h : ∀ t z, u (stA χ m ro t z) = Complex.exp t • u z) (h0 : u 0 = 0)
    (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0) {e : Quot (OrbR S χ m ro) ≃ₜ ℙ ℂ (XC M S)} (he : ∀ z : XMo M S, e (Quot.mk _ z) = Projectivization.mk ℂ (uX S u h0 hu z).1 (uX S u h0 hu z).2)
    (l : ℤ) {U : Set (ℙ ℂ (XC M S))} (hU : IsOpen U) (f : XMo M S → ℂ) : SecB (At0 u) S χ m ro l (e ⁻¹' U) f ↔ SecP l U (exF S u h0 hu f) := by
  have e1 : ∀ x (hx : x ≠ 0), exF S u h0 hu f x = f ((uX S u h0 hu).symm ⟨x, hx⟩) := fun x hx => by unfold exF; exact dif_pos hx
  have e2 : ∀ z : XMo M S, exF S u h0 hu f (uX S u h0 hu z).1 = f z := fun z => by rw [e1 _ (uX S u h0 hu z).2]; exact congrArg f ((uX S u h0 hu).symm_apply_apply z)
  have m1 : ∀ z : XMo M S, (Quot.mk _ z ∈ e ⁻¹' U ↔ (uX S u h0 hu z).1 ∈ Cone U) := fun z => by
    show e _ ∈ U ↔ _
    rw [he]; exact ⟨fun k => ⟨_, k⟩, fun ⟨_, k⟩ => k⟩
  have m2 : ∀ x (hx : x ≠ 0), (Quot.mk _ ((uX S u h0 hu).symm ⟨x, hx⟩) ∈ e ⁻¹' U ↔ x ∈ Cone U) := fun x hx => by rw [m1, Homeomorph.apply_symm_apply]
  have hO := cone_open hU
  refine and_congr ⟨fun k x hx => ?_, fun k z hz => ?_⟩ ⟨fun k c x hc hx => ?_, fun k t z z' hz hz' => ?_⟩
  · obtain ⟨hx0, -⟩ := id hx
    obtain ⟨c, hc, hs, N, F, hN, hcN, hF, hfF⟩ := k ((uX S u h0 hu).symm ⟨x, hx0⟩) ((m2 x hx0).2 hx)
    have hs' : u.symm (x : B → ℂ) ∈ c.source := hs
    have hN' : c (u.symm (x : B → ℂ)) ∈ N := hcN
    have hO1 : IsOpen (u.symm ⁻¹' c.source) := c.open_source.preimage u.symm.continuous
    have d1 : DifferentiableAt ℂ (fun y => c (u.symm y)) (x : B → ℂ) := ((hc.2.1.differentiableOn (by norm_num)) _ hs').differentiableAt (hO1.mem_nhds hs')
    have d2 : DifferentiableAt ℂ (fun y : XC M S => F (c (u.symm (y : B → ℂ)))) x :=
      DifferentiableAt.comp (g := F) (f := fun y : XC M S => c (u.symm (y : B → ℂ))) x ((hF _ hN').differentiableAt (hN.mem_nhds hN')) (DifferentiableAt.comp (g := fun y => c (u.symm y)) (f := fun y : XC M S => (y : B → ℂ)) x d1 (XC M S).subtypeL.differentiableAt)
    refine (d2.congr_of_eventuallyEq ?_).differentiableWithinAt
    have c1 : Tendsto (fun y : XC M S => (y : B → ℂ)) (𝓝 x) (𝓝 (x : B → ℂ)) := continuous_subtype_val.tendsto x
    filter_upwards [hO.mem_nhds hx, c1.eventually (hO1.mem_nhds hs'), c1.eventually (d1.continuousAt.eventually (hN.mem_nhds hN'))] with y a1 a2 a3
    obtain ⟨hy0, -⟩ := id a1
    rw [e1 y hy0]
    exact hfF _ ((m2 y hy0).2 a1) a2 a3
  · have hz1 := (m1 z).1 hz
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (XC M S).subtype (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    let G : (B → ℂ) →L[ℂ] XC M S := LinearMap.toContinuousLinearMap g
    have hG : ∀ y : XC M S, G (y : B → ℂ) = y := fun y => LinearMap.congr_fun hg y
    refine ⟨u0 u, u0_mem u, by rw [u0_src]; exact z.2.1, G ⁻¹' Cone U, fun y => exF S u h0 hu f (G y), hO.preimage G.continuous, ?_, fun y hy => ?_, fun z' hz' _ _ => ?_⟩
    · show G ((uX S u h0 hu z).1 : B → ℂ) ∈ Cone U
      rw [hG]; exact hz1
    · exact (DifferentiableAt.comp y ((k _ hy).differentiableAt (hO.mem_nhds hy)) G.differentiableAt).differentiableWithinAt
    · show f z' = exF S u h0 hu f (G ((uX S u h0 hu z').1 : B → ℂ))
      rw [hG, e2]
  · obtain ⟨hx0, -⟩ := id hx
    have hcx : c • x ≠ 0 := smul_ne_zero hc hx0
    rw [e1 _ hcx, e1 _ hx0, k (Complex.log c) ((uX S u h0 hu).symm ⟨x, hx0⟩) _ ((m2 x hx0).2 hx) ?_, Complex.exp_int_mul, Complex.exp_log hc]
    refine u.injective ?_
    rw [h, Complex.exp_log hc]
    show u (u.symm (c • (x : B → ℂ))) = c • u (u.symm (x : B → ℂ))
    rw [u.apply_symm_apply, u.apply_symm_apply]
  · rw [← e2, ← e2 z, Complex.exp_int_mul, ← k _ _ (Complex.exp_ne_zero t) ((m1 z).1 hz)]
    refine congrArg _ (Subtype.ext ?_)
    show u z'.1 = Complex.exp t • u z.1
    rw [hz', h]

end PLZ5
