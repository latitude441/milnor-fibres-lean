/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Topology.Subpath
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Library.MilnorBase.ThirdParty.UnitInterval
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Topology/Homotopy/Path.lean). -/

public section

open scoped unitInterval

open Topology Set

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- Restrict a path whose image lies in a subset to a path in the corresponding subtype.
The source and target are the given subtype endpoints, and coercing the restricted path back to
`X` recovers the original path pointwise. -/
def codRestrict {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) :
    Path x y where
  toFun := s.codRestrict γ hmem
  continuous_toFun := γ.continuous.codRestrict hmem
  source' := Subtype.ext γ.source
  target' := Subtype.ext γ.target

/-- The underlying point of `γ.codRestrict hmem` at time `t` is just `γ t`, viewed in `X`. -/
@[simp]
theorem codRestrict_coe {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) (t : I) :
    (γ.codRestrict hmem t : X) = γ t := by
  rfl

/-- Mapping `γ.codRestrict hmem` back along the subtype inclusion recovers `γ`. -/
@[simp]
theorem map_codRestrict {s : Set X} {x y : s} (γ : Path x.val y.val) (hmem : ∀ t, γ t ∈ s) :
    (γ.codRestrict hmem).map continuous_subtype_val = γ := by
  ext t
  simp

/-- Mapping a constant path gives the constant path at the image point. -/
@[simp]
theorem map_refl {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) (a : X) :
    (refl a).map hf = refl (f a) :=
  rfl

/-- The value of `γ.trans δ` at `u` is the value of `γ` at any `v` with `v = 2 * u`. -/
theorem trans_apply_of_eq_two_mul {x y z : X} (γ : Path x y) (δ : Path y z) {u : I}
    (v : I) (hv : (v : ℝ) = 2 * u) : γ.trans δ u = γ v := by
  rw [trans_apply]
  split_ifs with h
  · exact congrArg γ (Subtype.ext hv.symm)
  · exfalso
    linarith [v.2.2]

/-- The value of `γ.trans δ` at `u` is the value of `δ` at any `v` with `v = 2 * u - 1`. -/
theorem trans_apply_of_eq_two_mul_sub_one {x y z : X} (γ : Path x y) (δ : Path y z) {u : I}
    (v : I) (hv : (v : ℝ) = 2 * u - 1) : γ.trans δ u = δ v := by
  rw [trans_apply]
  split_ifs with h
  · have hu' : (u : ℝ) = 1 / 2 := le_antisymm h (by linarith [v.2.1])
    have hv_zero : v = 0 := Subtype.ext (by rw [hv, hu']; norm_num)
    rw [hv_zero, δ.source]
    convert γ.target using 2
    exact Subtype.ext (by norm_num [hu'])
  · exact congrArg δ (Subtype.ext hv.symm)

/-- A subpath of `γ` between two parameters of an interval that `γ` maps into `V` lies in `V`. -/
theorem subpath_apply_mem {x y : X} {γ : Path x y} {V : Set X} {lo hi : I}
    (hγ : ∀ t ∈ Icc lo hi, γ t ∈ V) {a b : I} (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (t : I) :
    γ.subpath a b t ∈ V := by
  obtain ⟨s, hs, hst⟩ : γ.subpath a b t ∈ γ '' uIcc a b :=
    range_subpath γ a b ▸ mem_range_self t
  exact hst ▸ hγ s (uIcc_subset_Icc ha hb hs)

/-- The function underlying a subpath is composition with the affine parameter map. -/
@[simp]
theorem coe_subpath {x y : X} (γ : Path x y) (s t : I) :
    ⇑(γ.subpath s t) = γ ∘ Icc.convexComb s t := (rfl)

/-- A subpath of a subpath of `γ` between parameters `r`, `s` of the inner interval `[lo, hi]` is
the subpath of `γ` between their images in `[lo, hi]`, evaluated at the combined parameter. -/
theorem subpath_subpath_apply {x y : X} (γ : Path x y) (lo hi r s t : I) :
    γ.subpath (Icc.convexComb lo hi r) (Icc.convexComb lo hi s) t =
      γ (Icc.convexComb lo hi (Icc.convexComb r s t)) := by
  refine congrArg γ (Subtype.ext ?_)
  simp only [Icc.coe_convexComb]
  ring

/-- Casting the subpath `r → s` of a path `p` in `S` that parametrises `γ` on `[lo, hi]` agrees with
the corestriction to `S` of the corresponding subpath of `γ`. -/
theorem cast_subpath_eq_codRestrict {x y : X} {S : Set X} (γ : Path x y) {lo hi : I}
    {u v : S} (p : Path u v) (hp : ∀ t, (p t : X) = γ (Icc.convexComb lo hi t)) (r s : I) :
    (p.subpath r s).cast
        (Subtype.ext (hp r).symm : (⟨_, hp r ▸ (p r).2⟩ : S) = p r)
        (Subtype.ext (hp s).symm : (⟨_, hp s ▸ (p s).2⟩ : S) = p s) =
      (γ.subpath (Icc.convexComb lo hi r) (Icc.convexComb lo hi s)).codRestrict
        fun t ↦ by
          rw [subpath_subpath_apply, ← hp]
          exact (p _).2 := by
  apply Path.ext
  funext t
  apply Subtype.ext
  simp only [cast_coe, codRestrict_coe, coe_subpath, Function.comp_apply]
  rw [hp]
  exact (subpath_subpath_apply γ lo hi r s t).symm

/-- The family of initial segments of `γ : Path a b`: at parameter `t : I`, the path
`s ↦ γ.extend (min s t)` from `a` to `γ t` (`initialSegmentFamily_apply`). At `t = 0` this is
the constant path at `a` (`initialSegmentFamily_zero`); at `t = 1` it is `γ` itself, up to a
trivial right-endpoint cast (`initialSegmentFamily_one`). The property consumers actually need
is joint continuity in `(t, s)`, recorded as `continuous_initialSegmentFamily_uncurry`. -/
noncomputable def initialSegmentFamily {a b : X} (γ : Path a b) (t : I) :
    Path a (γ t) :=
  (γ.truncate 0 t).cast (by rw [min_eq_left t.2.1, γ.extend_zero]) (γ.extend_apply t.2).symm

/-- Every point on a path lies in the path component of its source. -/
theorem mem_pathComponent {a b : X} (γ : Path a b) (t : I) : γ t ∈ pathComponent a :=
  ⟨γ.initialSegmentFamily t⟩

/-- **Paths in a subspace containing a path component.** If the path component of `a` lies in a
subspace `S`, the inclusion of `S` induces a homeomorphism from the paths in `S` from `a` to `b`
to the paths in the ambient space from `a` to `b`: every such path stays in the path component of
`a`, hence in `S`. -/
def subtypeValHomeomorph {S : Set X} {a b : S} (hS : pathComponent (a : X) ⊆ S) :
    Path a b ≃ₜ Path (a : X) b where
  toFun γ := γ.map continuous_subtype_val
  invFun γ := γ.codRestrict fun t ↦ hS (γ.mem_pathComponent t)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 <|
    (ContinuousMap.continuous_postcomp ⟨Subtype.val, continuous_subtype_val⟩).comp
      continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 <|
    (ContinuousMap.isEmbedding_postcomp ⟨Subtype.val, continuous_subtype_val⟩
      IsEmbedding.subtypeVal).isInducing.continuous_iff.2 continuous_induced_dom

@[simp]
theorem subtypeValHomeomorph_apply {S : Set X} {a b : S} (hS : pathComponent (a : X) ⊆ S)
    (γ : Path a b) (t : I) : subtypeValHomeomorph hS γ t = γ t :=
  (rfl)

@[simp]
theorem coe_subtypeValHomeomorph_symm_apply {S : Set X} {a b : S}
    (hS : pathComponent (a : X) ⊆ S) (γ : Path (a : X) b) (t : I) :
    ((subtypeValHomeomorph hS).symm γ t : X) = γ t :=
  (rfl)

@[simp] theorem initialSegmentFamily_apply {a b : X} (γ : Path a b) (t s : I) :
    initialSegmentFamily γ t s = γ.extend (min (s : ℝ) t) := by
  simp [initialSegmentFamily, truncate, max_eq_left s.2.1]

@[simp] theorem initialSegmentFamily_zero {a b : X} (γ : Path a b) :
    initialSegmentFamily γ 0 = (refl a).cast rfl (by simp) := by
  ext s
  simp [initialSegmentFamily_apply, γ.extend_zero, refl, min_eq_right s.2.1]
  rfl

@[simp] theorem initialSegmentFamily_one {a b : X} (γ : Path a b) :
    initialSegmentFamily γ 1 = γ.cast rfl (by simp) := by
  ext s
  simp [initialSegmentFamily_apply, min_eq_left s.2.2, γ.extend_apply s.2]

/-- The continuous family of paths from `x₀` to `x₁` given by a jointly continuous map `F` on
`Y × [0, 1]` which sends `Y × {0}` to `x₀` and `Y × {1}` to `x₁`. -/
def continuousFamily {Y : Type*} [TopologicalSpace Y] {x₀ x₁ : X} (F : Y → I → X)
    (hF : Continuous ↿F) (h₀ : ∀ y, F y 0 = x₀) (h₁ : ∀ y, F y 1 = x₁) : C(Y, Path x₀ x₁) where
  toFun y := ⟨⟨F y, hF.comp (continuous_const.prodMk continuous_id)⟩, h₀ y, h₁ y⟩
  continuous_toFun := continuous_uncurry_iff.1 hF

@[simp]
theorem continuousFamily_apply {Y : Type*} [TopologicalSpace Y] {x₀ x₁ : X} (F : Y → I → X)
    (hF : Continuous ↿F) (h₀ : ∀ y, F y 0 = x₀) (h₁ : ∀ y, F y 1 = x₁) (y : Y) (t : I) :
    continuousFamily F hF h₀ h₁ y t = F y t :=
  (rfl)

/-- The path from `p` to `q` in the space of paths from `x₀` to `x₁` given by a jointly continuous
map `F` on `[0, 1] × [0, 1]` which sends `[0, 1] × {0}` to `x₀` and `[0, 1] × {1}` to `x₁`, and
restricts to `p` on `{0} × [0, 1]` and to `q` on `{1} × [0, 1]`. -/
def ofContinuousFamily {x₀ x₁ : X} {p q : Path x₀ x₁} (F : I → I → X) (hF : Continuous ↿F)
    (h₀ : ∀ s, F s 0 = x₀) (h₁ : ∀ s, F s 1 = x₁) (hp : ∀ t, F 0 t = p t)
    (hq : ∀ t, F 1 t = q t) : Path p q where
  toContinuousMap := continuousFamily F hF h₀ h₁
  source' := Path.ext (funext fun t ↦ (continuousFamily_apply F hF h₀ h₁ 0 t).trans (hp t))
  target' := Path.ext (funext fun t ↦ (continuousFamily_apply F hF h₀ h₁ 1 t).trans (hq t))

@[simp]
theorem ofContinuousFamily_apply {x₀ x₁ : X} {p q : Path x₀ x₁} (F : I → I → X)
    (hF : Continuous ↿F) (h₀ : ∀ s, F s 0 = x₀) (h₁ : ∀ s, F s 1 = x₁) (hp : ∀ t, F 0 t = p t)
    (hq : ∀ t, F 1 t = q t) (s t : I) : ofContinuousFamily F hF h₀ h₁ hp hq s t = F s t :=
  (rfl)

/-- If every parameter `s` has some `γ ⁻¹' U i` as a neighbourhood, then `γ` can be subdivided
at finitely many monotone times, starting at `0` and ending at `1`, so that the subpath between
any two consecutive times has range in some `U i`. -/
theorem exists_monotone_range_subpath_subset {ι : Type*} {U : ι → Set X} {x y : X}
    (γ : Path x y) (hU : ∀ s, ∃ i, γ ⁻¹' U i ∈ 𝓝 s) :
    ∃ (n : ℕ) (t : Fin (n + 1) → I), t 0 = 0 ∧ t (Fin.last n) = 1 ∧ Monotone t ∧
      ∀ k : Fin n, ∃ i, range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ U i := by
  obtain ⟨t, ht0, ht_mono, ⟨N, hN⟩, ht_cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ interior (γ ⁻¹' U i))
      (fun i ↦ isOpen_interior)
      (fun s _ ↦ by
        obtain ⟨i, hi⟩ := hU s
        exact mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 hi⟩)
  refine ⟨N, fun k ↦ t k, by simpa using ht0, by simpa using hN N le_rfl,
    fun a b hab ↦ ht_mono (by simpa using hab), fun k ↦ ?_⟩
  obtain ⟨i, hi⟩ := ht_cover k
  refine ⟨i, ?_⟩
  rw [range_subpath_of_le _ _ _ (ht_mono (by simp))]
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s ∈ γ ⁻¹' U i := interior_subset (hi (by simpa using hs))
  exact hs'

end Path

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

namespace Homotopic.Quotient

/-- Reversing a path-homotopy class twice recovers the original class. -/
@[simp]
theorem symm_symm {x₀ x₁ : X} (γ : Homotopic.Quotient x₀ x₁) : γ.symm.symm = γ := by
  induction γ using Quotient.ind with
  | mk γ => exact congrArg mk (Path.symm_symm γ)

/-- The reverse of the constant path-homotopy class is the constant class. -/
@[simp]
theorem symm_refl (x : X) : (refl x).symm = refl x := by
  rw [← mk_refl, ← mk_symm, Path.refl_symm, mk_refl]

/-- The quotient topology on path-homotopy classes. This instance is load-bearing:
`Path.Homotopic.Quotient` is a `def` over `Quotient`, and instance search does not unfold it to
find the generic `TopologicalSpace (Quotient _)`. -/
instance instTopologicalSpace (x₀ x : X) :
    TopologicalSpace (Path.Homotopic.Quotient x₀ x) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

/-- The concatenation identity `Path.Homotopic.mk_subpath_trans_mk_subpath` with endpoints
recast to given points. This cuts a path into pieces with prescribed, named endpoints. -/
theorem subpath_cast_trans {x y : X} (p : Path x y) (a b c : unitInterval) {x₀ x₁ x₂ : X}
    (h₀ : x₀ = p a) (h₁ : x₁ = p b) (h₂ : x₂ = p c) :
    trans (mk ((p.subpath a b).cast h₀ h₁)) (mk ((p.subpath b c).cast h₁ h₂)) =
      mk ((p.subpath a c).cast h₀ h₂) := by
  subst h₀ h₁ h₂
  simp

end Homotopic.Quotient

end Path

namespace Path.Homotopic

variable {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}

namespace Quotient

variable {x₀ x₁ : X}

/-- Casting the reflexivity class at `x` along `h : y = x` gives the reflexivity class at `y`. -/
@[simp, grind =]
theorem refl_cast {x y : X} (h : y = x) : (refl x).cast h h = refl y := by
  cases h; rfl

end Quotient

end Path.Homotopic
