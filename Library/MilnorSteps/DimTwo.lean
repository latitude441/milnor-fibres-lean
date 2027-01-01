/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.CKApply

@[expose] public section

/-!
# The quotient of a flat is a projective space (Lemma A.17)

PRINTED TEXT. Lemma A.17 of "Cluster parking complexes and Milnor fibres" and the text before it: for `t = α + iβ` put `e^t * z = ϱ_(κβ)(e^(κα) z)`; so `ℂ^*` acts, and the action is free. For a flat `X` of dimension `k ≥ 1`, `X_𝓜` is the fixed set of `W_X` in `𝓜 ∖ {0}`, and `𝓑(X) = X_𝓜 / ℂ^*`; `𝒪(l)` is the line bundle
whose sections are the functions `f` with `f(e^t * z) = e^(lt) f(z)`. The lemma: "`𝓑(X)` is isomorphic to `ℙ^(k-1)`, and `𝒪(1)` is the hyperplane bundle."

HAND PROOF. Let `u : 𝓜 → ℂ^B` be the coordinates of the inverse of the period homeomorphism of level `m`. By `cx_uniq` the complex structure of `𝓜 ∖ {0}` is the one of the coordinates `u`.
(1) `u(ϱ_t z) = e^(it/κ) u(z)` and `u(r z) = r^(1/κ) u(z)`, so `u(e^t * z) = e^t u(z)`. So the action is free on `𝓜 ∖ {0}` modulo `2πiℤ`.
(2) `u` commutes with `W`, and the mirror of a root `b` is the fixed set of its reflection, so `u` maps it onto the hyperplane `b = 0` of `V_ℂ`. So `u` maps `X_𝓜` onto `X_ℂ ∖ {0}`, a complex linear space without 0, of complex dimension `dim_ℝ X = k`, since `X_ℂ = X ⊕ iX`.
(3) So `u` gives a homeomorphism of `X_𝓜 / ℂ^*` onto `(X_ℂ ∖ {0}) / ℂ^* = ℙ(X_ℂ)`.
(4) Let `f` be a holomorphic function on `X_ℂ ∖ {0}` with `f(e^t x) = e^t f(x)`, and `f(0) = 0`. Then `f(cx) = c f(x)` for all `c`, and `|f(x)| ≤ C |x|` by compactness of the sphere. For independent `x, y` the function `t ↦ f(x + ty)` is entire of growth at most 1, so it is
`f(x) + ct` (Liouville), and `f(sx + y) = s f(x) + c` for `s ≠ 0` gives `c = f(y)` as `s → 0`. So `f` is additive, hence linear. Conversely each linear form has weight one.

FIDELITY STATEMENT. The flat is given by a set `S` of roots: `XR S = {v : ⟨b, v⟩ = 0, b ∈ S}`, and each flat has this form; a point of `𝓜` is fixed by `W_X` if and only if it is on the mirrors of the roots of `S`. The lemma is stated for each `S`, also for `k = 0`. `𝓑(X)` is `Quot (OrbR S)` with the
quotient topology. The isomorphism of complex manifolds and of line bundles is stated on the total spaces: `u` is a chart of the unique complex structure `𝒜` (`u0 u ∈ 𝒜`, `𝒜 = At0 u`) that maps `X_𝓜` onto `X_ℂ ∖ {0}` and `*` to the scalar multiplication. `X_𝓜 → 𝓑(X)` and
`X_ℂ ∖ {0} → ℙ(X_ℂ)` are the principal `ℂ^*`-bundles that define the complex structures of the quotients and all bundles `𝒪(l)`, so this is an isomorphism `𝓑(X) → ℙ^(k-1)` that carries `𝒪(1)` to the hyperplane bundle. The induced homeomorphism of the quotients and the global
sections of `𝒪(1)` (the linear forms of `X_ℂ`) are stated in addition. The paper proves the lemma before the period theorem and uses it there; here it is deduced from the period theorem, whose proof here does not use it. Every finite irreducible `W`, each two-colouring, `m ≥ 2`; no cited
hypothesis.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

open Topology Filter LinearAlgebra.Projectivization

namespace PLZ5

theorem dim_two (E : Type) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] : Module.finrank ℝ (E × E) = 2 * Module.finrank ℝ E := by
  have : Module.Free ℝ E := Module.Free.of_divisionRing ℝ E
  rw [Module.finrank_prod]; ring

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

/-- an entire function of growth at most 1 is affine -/
theorem ent_aff {φ : ℂ → ℂ} (h : Differentiable ℂ φ) {C : ℝ} (hC : ∀ t, ‖φ t‖ ≤ C * (1 + ‖t‖)) : ∃ c, ∀ t, φ t = φ 0 + t * c := by
  have h1 : Differentiable ℂ (dslope φ 0) := by
    intro t
    exact (((Complex.differentiableOn_dslope (s := Set.univ) Filter.univ_mem).2 h.differentiableOn) t trivial).differentiableAt Filter.univ_mem
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (hC 0); simpa using this
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn h1.continuous.continuousOn
  have hb : ∀ t, ‖dslope φ 0 t‖ ≤ max K (3 * C) := fun t => by
    by_cases ht : ‖t‖ ≤ 1
    · exact (hK t (mem_closedBall_zero_iff.2 ht)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      push Not at ht
      have h0 : t ≠ 0 := by rintro rfl; simp at ht; linarith
      rw [dslope_of_ne _ h0, slope_def_field, sub_zero, norm_div, div_le_iff₀ (by linarith)]
      have k1 := hC t
      have k2 := hC 0
      rw [norm_zero, add_zero, mul_one] at k2
      refine (norm_sub_le _ _).trans ?_
      nlinarith
  refine ⟨dslope φ 0 0, fun t => ?_⟩
  have h2 : dslope φ 0 t = dslope φ 0 0 := h1.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨_, by rintro _ ⟨t, rfl⟩; exact hb t⟩) _ _
  have h3 := sub_smul_dslope φ 0 t
  rw [h2, sub_zero, smul_eq_mul] at h3
  rw [h3]; ring

/-- **a holomorphic function of weight one off 0 is a linear form** -/
theorem wt_one {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] {F : X → ℂ} (h0 : F 0 = 0) (hF : DifferentiableOn ℂ F {0}ᶜ) (hw : ∀ (t : ℂ) x, x ≠ 0 → F (Complex.exp t • x) = Complex.exp t * F x) : ∃ ℓ : X →ₗ[ℂ] ℂ, ∀ x, F x = ℓ x := by
  have hm : ∀ (c : ℂ) x, F (c • x) = c * F x := fun c x => by
    by_cases hc : c = 0
    · rw [hc, zero_smul, zero_mul, h0]
    · by_cases hx : x = 0
      · rw [hx, smul_zero, h0, mul_zero]
      · rw [← Complex.exp_log hc, hw _ x hx]
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖F x‖ ≤ C * ‖x‖ := by
    have : ProperSpace X := FiniteDimensional.proper ℂ X
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : X) 1).exists_bound_of_continuousOn (hF.continuousOn.mono fun x hx h => by rw [Set.mem_singleton_iff.1 h] at hx; simp at hx)
    refine ⟨C, fun x => ?_⟩
    by_cases hx : x = 0
    · rw [hx, h0]; simp
    · have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h2 := hC (((‖x‖ : ℂ))⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ h1])
      rw [hm, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ (norm_pos_iff.2 hx)] at h2
      linarith
  have hC0 : 0 ≤ C ∨ ∀ x : X, x = 0 := by
    by_cases h : ∀ x : X, x = 0
    · exact Or.inr h
    · push Not at h; obtain ⟨x, hx⟩ := h
      have := (norm_nonneg _).trans (hC x)
      exact Or.inl (nonneg_of_mul_nonneg_left this (norm_pos_iff.2 hx))
  have ha : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    rcases hC0 with hC0 | h
    swap
    · rw [h x, h y, add_zero, h0, add_zero]
    by_cases hy : y = 0
    · rw [hy, add_zero, h0, add_zero]
    by_cases hd : ∃ c : ℂ, x = c • y
    · obtain ⟨c, rfl⟩ := hd
      rw [show c • y + y = (c + 1) • y by module, hm, hm]; ring
    · have hne : ∀ t : ℂ, x + t • y ≠ 0 := fun t h => hd ⟨-t, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h⟩
      have h1 : Differentiable ℂ fun t : ℂ => F (x + t • y) := fun t => by
        have h2 := (hF _ (hne t)).differentiableAt (isOpen_compl_singleton.mem_nhds (hne t))
        exact h2.comp t (by fun_prop)
      obtain ⟨c, hc⟩ := ent_aff h1 (C := C * (‖x‖ + ‖y‖)) fun t => (hC _).trans (by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hC0
        rw [norm_smul]; nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg t, mul_nonneg (norm_nonneg x) (norm_nonneg t)])
      simp only [zero_smul, add_zero] at hc
      have h3 : ∀ s : ℂ, s ≠ 0 → F (s • x + y) = s * F x + c := fun s hs => by
        have := hc s⁻¹
        rw [show s • x + y = s • (x + s⁻¹ • y) by rw [smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul], hm, this]
        field_simp
      have h4 : Tendsto (fun s : ℂ => F (s • x + y)) (𝓝[≠] 0) (𝓝 (F y)) := by
        have h5 : ContinuousAt F y := (hF _ hy).differentiableAt (isOpen_compl_singleton.mem_nhds hy) |>.continuousAt
        have h6 : Tendsto (fun s : ℂ => s • x + y) (𝓝[≠] 0) (𝓝 y) := by
          have : Continuous fun s : ℂ => s • x + y := by fun_prop
          have := this.tendsto 0; simp only [zero_smul, zero_add] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h5.tendsto.comp h6
      have h7 : Tendsto (fun s : ℂ => s * F x + c) (𝓝[≠] 0) (𝓝 c) := by
        have : Continuous fun s : ℂ => s * F x + c := by fun_prop
        have := this.tendsto 0; simp only [zero_mul, zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      have h8 : F y = c := tendsto_nhds_unique (h4.congr' (eventually_mem_nhdsWithin.mono fun s hs => h3 s hs)) h7
      have := hc 1
      rw [one_smul, one_mul] at this
      rw [this, h8]
  exact ⟨{ toFun := F, map_add' := ha, map_smul' := hm }, fun x => rfl⟩

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the action `e^t * z = ϱ_(κβ)(e^(κα) z)`, `t = α + iβ`, of `ℂ` on the fan side -/
noncomputable def stA (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → (V × V) ≃ₜ (V × V)) (t : ℂ) (z : V × V) : V × V := ro (ka χ m * t.im) (Real.exp (ka χ m * t.re) • z)

/-- the real flat given by a set `S` of roots -/
noncomputable def XR (M : CoxeterMatrix B) (S : Set V) : Submodule ℝ V := ⨅ b ∈ S, LinearMap.ker (ip M b)

/-- its complexification in the coordinates of `V_ℂ` -/
noncomputable def XC (M : CoxeterMatrix B) (S : Set V) : Submodule ℂ (B → ℂ) := ⨅ b ∈ S, LinearMap.ker (pr M b : (B → ℂ) →ₗ[ℂ] ℂ)

/-- the points `≠ 0` of the flat on the fan side: `z` is on the mirrors of all `b ∈ S` -/
def XMo (M : CoxeterMatrix B) (S : Set V) : Type := {z : V × V // z ≠ 0 ∧ ∀ b ∈ S, OnM M b z}

instance (S : Set V) : TopologicalSpace (XMo M S) := inferInstanceAs (TopologicalSpace {z : V × V // z ≠ 0 ∧ ∀ b ∈ S, OnM M b z})

theorem mem_XC {S : Set V} {x : B → ℂ} : x ∈ XC M S ↔ ∀ b ∈ S, pr M b x = 0 := by simp [XC]

theorem mem_XR {S : Set V} {x : V} : x ∈ XR M S ↔ ∀ b ∈ S, ip M b x = 0 := by simp [XR]

theorem onM_pr (b : V) (z : V × V) : OnM M b z ↔ pr M b (vc cs (toVC cs z)) = 0 := by
  rw [pr_vc]
  have h : ∀ a c : ℝ, (a : ℂ) + (c : ℂ) * Complex.I = 0 ↔ a = 0 ∧ c = 0 := fun a c => by
    constructor
    · intro h; have h1 := congrArg Complex.re h; have h2 := congrArg Complex.im h; simp at h1 h2; exact ⟨h1, h2⟩
    · rintro ⟨rfl, rfl⟩; simp
  rw [h]
  have k : ∀ v, ip M b v = 2 * F16.CoxeterMatrix.geometricForm M b v := fun v => rfl
  unfold OnM; rw [k, k]; simp

/-- real and imaginary part -/
theorem XC_dim (cs : CoxeterSystem M W) (S : Set V) : Module.finrank ℂ (XC M S) = Module.finrank ℝ (XR M S) := by
  let f : (V × V) →ₗ[ℝ] (B → ℂ) :=
    { toFun := fun p i => (p.1 i : ℂ) + (p.2 i : ℂ) * Complex.I
      map_add' := fun p q => by funext i; simp; ring
      map_smul' := fun a p => by funext i; simp; ring }
  have hf : ∀ z, f z = vc cs (toVC cs z) := fun z => rfl
  have hi : Function.Injective f := fun p q h => (toVC cs).injective (vc_inj cs h)
  have hs : ∀ x, ∃ z, f z = x := fun x => by
    obtain ⟨e, he⟩ := (vcH cs).surjective x
    exact ⟨(toVC cs).symm e, by rw [hf, LinearEquiv.apply_symm_apply]; exact he⟩
  let g : (XR M S × XR M S) →ₗ[ℝ] (B → ℂ) := f ∘ₗ (XR M S).subtype.prodMap (XR M S).subtype
  have hg : Function.Injective g := hi.comp fun p q h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have h1 : LinearMap.range g = (XC M S).restrictScalars ℝ := by
    ext x
    rw [LinearMap.mem_range, Submodule.restrictScalars_mem, mem_XC]
    constructor
    · rintro ⟨⟨⟨v, h1⟩, ⟨w, h2⟩⟩, rfl⟩ b hb
      exact (onM_pr (cs := cs) b (v, w)).1 ⟨mem_XR.1 h1 b hb, mem_XR.1 h2 b hb⟩
    · intro h
      obtain ⟨z, rfl⟩ := hs x
      have h3 : ∀ b ∈ S, OnM M b z := fun b hb => (onM_pr (cs := cs) b z).2 (h b hb)
      exact ⟨(⟨z.1, mem_XR.2 fun b hb => (h3 b hb).1⟩, ⟨z.2, mem_XR.2 fun b hb => (h3 b hb).2⟩), rfl⟩
  have h2 := LinearMap.finrank_range_of_inj hg
  have h3 : Module.finrank ℝ (XR M S × XR M S) = 2 * Module.finrank ℝ (XR M S) := by
    exact dim_two (XR M S)
  have h4 : Module.finrank ℝ ((XC M S).restrictScalars ℝ) = 2 * Module.finrank ℂ (XC M S) := finrank_real_of_complex (XC M S)
  rw [h1, h3, h4] at h2
  omega

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B} {Φ' : VC cs ≃ₜ VC cs}

theorem uM_mir (hH : IsHolForm cs χ st m Φ') {b : V} (hb : IsRoot cs b) (z : V × V) : OnM M b z ↔ pr M b (uM Φ' z) = 0 := by
  obtain ⟨w, -, -, h⟩ := onM_fix hb
  obtain ⟨z', hz'⟩ : ∃ z', (tv cs) z' = Φ'.symm (tv cs z) := (tv cs).surjective _
  have h1 : uM Φ' z = vc cs (toVC cs z') := by show vc cs (Φ'.symm (tv cs z)) = _; rw [← hz']; rfl
  rw [h1, ← onM_pr, h, h, ← (uM Φ').injective.eq_iff, uM_W χ hH, h1, LINEZ.gC_vc]
  have h2 : w • toVC cs z' = toVC cs (FUSSRAY.wL cs w z') := by apply (toVC cs).symm.injective; rw [tv_smul]; simp
  rw [h2]
  constructor
  · intro h; have := vc_inj cs h; exact (toVC cs).injective this
  · intro h; rw [h]

variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m)

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
theorem uM_st (hH : IsHolForm cs χ st m Φ') {ro : ℝ → (V × V) ≃ₜ (V × V)} (hR : IsRot cs χ st m ro) (t : ℂ) (z : V × V) : uM Φ' (stA χ m ro t z) = Complex.exp t • uM Φ' z := by
  unfold stA
  rw [hR.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH), ← rt_dil hM χ hm2 hst hH, uM_Rt, uM_Rt, smul_smul, ← Complex.exp_add]
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  congr 2
  rw [← add_div, div_eq_iff hk]
  conv_rhs => rw [← Complex.re_add_im t]
  push_cast; ring

/-- two points of the flat are in one orbit of the action `*` -/
def OrbR (S : Set V) (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → (V × V) ≃ₜ (V × V)) (z z' : XMo M S) : Prop := ∃ t : ℂ, z'.1 = stA χ m ro t z.1

/-- the homeomorphism of the flat on the fan side onto the complex linear space without 0 -/
noncomputable def uX (S : Set V) (u : (V × V) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0) : XMo M S ≃ₜ {x : XC M S // x ≠ 0} where
  toFun z := ⟨⟨u z.1, mem_XC.2 fun b hb => (hu b hb _).1 (z.2.2 b hb)⟩, fun h => z.2.1 (u.injective ((congrArg Subtype.val h).trans h0.symm))⟩
  invFun x := ⟨u.symm x.1.1, fun h => x.2 (Subtype.ext (by rw [Homeomorph.symm_apply_eq, h0] at h; exact h)), fun b hb => (hu b hb _).2 (by rw [Homeomorph.apply_symm_apply]; exact mem_XC.1 x.1.2 b hb)⟩
  left_inv z := Subtype.ext (u.symm_apply_apply _)
  right_inv x := Subtype.ext (Subtype.ext (u.apply_symm_apply _))
  continuous_toFun := ((u.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := (u.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

/-- the quotient of the flat is the projective space -/
theorem quo (S : Set V) (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → (V × V) ≃ₜ (V × V)) (u : (V × V) ≃ₜ (B → ℂ)) (h : ∀ t z, u (stA χ m ro t z) = Complex.exp t • u z) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0) :
    ∃ e : Quot (OrbR S χ m ro) ≃ₜ ℙ ℂ (XC M S), ∀ z : XMo M S, e (Quot.mk _ z) = Projectivization.mk ℂ (uX S u h0 hu z).1 (uX S u h0 hu z).2 := by
  have hr : ∀ z z' : XMo M S, OrbR S χ m ro z z' ↔ (projectivizationSetoid ℂ (XC M S)).r (uX S u h0 hu z) (uX S u h0 hu z') := fun z z' => by
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨Units.mk0 (Complex.exp (-t)) (Complex.exp_ne_zero _), Subtype.ext ?_⟩
      show Complex.exp (-t) • u z'.1 = u z.1
      rw [ht, h, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
    · rintro ⟨g, hg⟩
      have h1 : (g : ℂ) • u z'.1 = u z.1 := congrArg Subtype.val hg
      refine ⟨-Complex.log g, u.injective ?_⟩
      rw [h, ← h1, smul_smul, Complex.exp_neg, Complex.exp_log g.ne_zero, inv_mul_cancel₀ g.ne_zero, one_smul]
  let U := uX S u h0 hu
  let e : Quot (OrbR S χ m ro) ≃ Quot (projectivizationSetoid ℂ (XC M S)).r :=
    { toFun := Quot.map U fun z z' h => (hr z z').1 h
      invFun := Quot.map U.symm fun x x' h => (hr _ _).2 (by rw [U.apply_symm_apply, U.apply_symm_apply]; exact h)
      left_inv := by rintro ⟨z⟩; exact congrArg (Quot.mk _) (U.symm_apply_apply z)
      right_inv := by rintro ⟨x⟩; exact congrArg (Quot.mk _) (U.apply_symm_apply x) }
  refine ⟨(⟨e, ?_, ?_⟩ : Quot (OrbR S χ m ro) ≃ₜ Quot (projectivizationSetoid ℂ (XC M S)).r), fun z => rfl⟩
  · exact continuous_quot_lift _ (continuous_quot_mk.comp U.continuous)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp U.symm.continuous)

/-- the function on the complex linear space that is `f` off 0 -/
noncomputable def exF (S : Set V) (u : (V × V) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0) (f : XMo M S → ℂ) (x : XC M S) : ℂ := by
  classical exact if h : x ≠ 0 then f ((uX S u h0 hu).symm ⟨x, h⟩) else 0

theorem wt_iff (S : Set V) (χ : Bicolouring cs) (m : ℕ) (ro : ℝ → (V × V) ≃ₜ (V × V)) (u : (V × V) ≃ₜ (B → ℂ)) (h : ∀ t z, u (stA χ m ro t z) = Complex.exp t • u z) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0) (f : XMo M S → ℂ) :
    (DifferentiableOn ℂ (exF S u h0 hu f) {0}ᶜ ∧ ∀ (t : ℂ) (z z' : XMo M S), z'.1 = stA χ m ro t z.1 → f z' = Complex.exp t * f z) ↔ ∃ ℓ : XC M S →ₗ[ℂ] ℂ, ∀ z, f z = ℓ (uX S u h0 hu z).1 := by
  have e1 : ∀ x (hx : x ≠ 0), exF S u h0 hu f x = f ((uX S u h0 hu).symm ⟨x, hx⟩) := fun x hx => by unfold exF; exact dif_pos hx
  constructor
  · rintro ⟨k1, k2⟩
    obtain ⟨ℓ, hℓ⟩ := wt_one (F := exF S u h0 hu f) (by unfold exF; exact dif_neg (fun h => h rfl)) k1 fun t x hx => by
      have hx' : Complex.exp t • x ≠ 0 := smul_ne_zero (Complex.exp_ne_zero _) hx
      rw [e1 x hx, e1 _ hx']
      refine k2 t _ _ (u.injective ?_)
      rw [h]
      show u (u.symm (Complex.exp t • x.1)) = Complex.exp t • u (u.symm x.1)
      rw [u.apply_symm_apply, u.apply_symm_apply]
    exact ⟨ℓ, fun z => by rw [← hℓ, e1 _ (uX S u h0 hu z).2]; exact congrArg f ((uX S u h0 hu).symm_apply_apply z).symm⟩
  · rintro ⟨ℓ, hℓ⟩
    refine ⟨(LinearMap.toContinuousLinearMap ℓ).differentiable.differentiableOn.congr fun x hx => ?_, fun t z z' hz => ?_⟩
    · rw [e1 x hx, hℓ, Homeomorph.apply_symm_apply]; rfl
    · rw [hℓ, hℓ, ← smul_eq_mul, ← map_smul]
      refine congrArg ℓ (Subtype.ext ?_)
      show u z'.1 = Complex.exp t • u z.1
      rw [hz, h]

end A

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **Lemma A.17**. Hand proof and fidelity: head of the file. -/
theorem Pk {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro)
    (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (hA : IsCx cs χ st m 𝒜) (S : Set (B →₀ ℝ)) (hS : ∀ b ∈ S, IsRoot cs b) :
    (∀ z, z ≠ 0 → ∀ t, stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
    ∃ (u : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ z, OnM M b z ↔ pr M b (u z) = 0), u0 u ∈ 𝒜 ∧ 𝒜 = At0 u ∧ (∀ t z, u (stA χ m ro t z) = Complex.exp t • u z) ∧
      Module.finrank ℂ (XC M S) = Module.finrank ℝ (XR M S) ∧
      (∃ e : Quot (OrbR S χ m ro) ≃ₜ ℙ ℂ (XC M S), ∀ z : XMo M S, e (Quot.mk _ z) = Projectivization.mk ℂ (uX S u h0 hu z).1 (uX S u h0 hu z).2) ∧
      ∀ f : XMo M S → ℂ, (DifferentiableOn ℂ (exF S u h0 hu f) {0}ᶜ ∧ ∀ (t : ℂ) (z z' : XMo M S), z'.1 = stA χ m ro t z.1 → f z' = Complex.exp t * f z) ↔ ∃ ℓ : XC M S →ₗ[ℂ] ℂ, ∀ z, f z = ℓ (uX S u h0 hu z).1 := by
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  have h := uM_st χ hM hm2 hst hH hR
  have h0 := uM_zero χ hH
  have e := cx_uniq hM χ hm2 hst hH hA
  refine ⟨fun z hz t => ?_, uM Φ', h0, fun b hb z => uM_mir χ hH (hS b hb) z, e ▸ u0_mem _, e, h, XC_dim cs S, quo S χ m ro _ h _ _, wt_iff S χ m ro _ h _ _⟩
  rw [← (uM Φ').injective.eq_iff, h]
  have h1 : uM Φ' z ≠ 0 := fun k => hz ((uM Φ').injective (k.trans h0.symm))
  constructor
  · intro k
    have : (Complex.exp t - 1) • uM Φ' z = 0 := by rw [sub_smul, k, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right h1)
  · intro k; rw [k, one_smul]

end Final

end PLZ5
