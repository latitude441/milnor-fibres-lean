/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Library.ThirdParty.Algebra.Homology.Boundaries
public import Library.ThirdParty.Algebra.Homology.Ext.Presentation
public import Library.ThirdParty.Algebra.Homology.HomologicalComplex.Projective.Dimension
public import Library.ThirdParty.Algebra.Homology.Kronecker
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ShortExact

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/UniversalCoefficient/Basic.lean). -/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Abelian

universe w

namespace TauCeti.ChainComplex

variable {C : Type*} [Category* C] [Abelian C] {α : Type*} [AddRightCancelSemigroup α] [One α]

section Boundaries

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C α} {Y : C}

variable (k Y) in
/-- The map `Hom(Bⱼ, Y) →ₗ[k] Hⁱ(Hom(X, Y))` sending `β` to the class of the cocycle
`Xᵢ ⟶ Bⱼ ⟶ Y`. -/
private abbrev boundariesHom (i j : α) :
    (kernel (X.homologyπ j) ⟶ Y) →ₗ[k] (X.linearYonedaObj k Y).homology i :=
  homologyClassOfComp k Y (X.toBoundaries i j) (X.d_toBoundaries _ i j)

/-- `TauCeti.kernelSequence_shortExact` for `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0`, with the terms of the
sequence unfolded, so that its extension class has source `Hⱼ(X)` and target `Bⱼ` up to
reducible defeq. -/
private lemma boundaries_shortExact (j : α) :
    (ShortComplex.mk (kernel.ι (X.homologyπ j)) (X.homologyπ j) (kernel.condition _)).ShortExact :=
  kernelSequence_shortExact (X.homologyπ j)

/-- A morphism `Bⱼ ⟶ Y` extending to the cycles `Zⱼ` gives a coboundary, when the inclusion of
the cycles `Zⱼ ⟶ Xⱼ` is split: it extends to `Xⱼ`. -/
private lemma range_leftComp_le_ker (i j : α) [IsSplitMono (X.iCycles j)] :
    LinearMap.range (Linear.leftComp k Y (kernel.ι (X.homologyπ j))) ≤
      LinearMap.ker (boundariesHom k Y (X := X) i j) := by
  rintro _ ⟨γ, rfl⟩
  rw [LinearMap.mem_ker, homologyClassOfComp_eq _ _ _
    ((X.linearYonedaObj k Y).toCycles j i (retraction (X.iCycles j) ≫ γ))
    ((linearYonedaObj_iCycles_toCycles_apply j i _).trans (by
      rw [Linear.leftComp_apply, X.toBoundaries_ι_assoc, ← X.toCycles_i_assoc,
        IsSplitMono.id_assoc]))]
  exact linearYonedaObj_homologyπ_toCycles_apply j i _

/-- In degree `i = j + 1`, a cohomology class of `Hom(X, Y)` evaluates to zero on homology
precisely when it comes from a morphism `Bⱼ ⟶ Y` via `Xᵢ ⟶ Bⱼ`. -/
private lemma exact_boundariesHom_kronecker {i j : α} (hij : j + 1 = i) :
    Function.Exact (boundariesHom k Y (X := X) i j) (kronecker k X Y i) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ i x
    obtain ⟨a, ha⟩ : ∃ a : X.X i ⟶ Y, (X.linearYonedaObj k Y).iCycles i φ = a := ⟨_, rfl⟩
    have hcyc : X.iCycles i ≫ a = 0 := by
      rw [← ha, ← kronecker_homologyπ, LinearMap.mem_ker.1 hx, comp_zero]
    obtain ⟨β, hβ⟩ := CokernelCofork.IsColimit.desc' (X.toBoundariesIsCokernel hij) a hcyc
    exact ⟨β, homologyClassOfComp_eq _ _ β φ (ha.trans hβ.symm)⟩
  · rintro _ ⟨β, rfl⟩
    rw [LinearMap.mem_ker, ← cancel_epi (X.homologyπ i), homologyπ_kronecker_homologyClassOfComp,
      X.iCycles_toBoundaries_assoc, zero_comp, comp_zero]

end Boundaries

section Ext

variable {k : Type*} [CommRing k] [Linear k C] [HasExt.{w} C] {X : ChainComplex C α} {Y : C}

variable (k X Y) in
/-- **The `Ext` term of the universal coefficient sequence**: the `k`-linear map
`Ext¹(Hⱼ(X), Y) →ₗ[k] Hⁱ(Hom(X, Y))`. The image of `β : Bⱼ ⟶ Y` under precomposition with the
extension class of `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0` goes to the class of the cocycle `Xᵢ ⟶ Bⱼ ⟶ Y`
(`TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀`). It is defined when the cycles `Zⱼ` are
projective and their inclusion `Zⱼ ⟶ Xⱼ` is split, and is injective when `i = j + 1`. -/
def extToHomology (i j : α) [Projective (X.cycles j)] [IsSplitMono (X.iCycles j)] :
    Ext.{w} (X.homology j) Y 1 →ₗ[k] (X.linearYonedaObj k Y).homology i :=
  ((LinearMap.range _).liftQ (boundariesHom k Y (X := X) i j) (range_leftComp_le_ker i j)).comp
    (homCokernelEquivExt k (boundaries_shortExact j) Y).symm.toLinearMap

/-- `TauCeti.ChainComplex.extToHomology` sends the image of `β : Bⱼ ⟶ Y` in `Ext¹(Hⱼ(X), Y)` to
the class of the cocycle `Xᵢ ⟶ Bⱼ ⟶ Y`. -/
private lemma extToHomology_homBoundary (i j : α) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] (β : kernel (X.homologyπ j) ⟶ Y) :
    extToHomology.{w} k X Y i j (homBoundary k (boundaries_shortExact j) Y β) =
      boundariesHom k Y i j β := by
  rw [homBoundary_apply, extToHomology, LinearMap.comp_apply, LinearEquiv.coe_coe,
    homCokernelEquivExt_symm_comp_mk₀, Submodule.liftQ_apply]

/-- **Injectivity in the universal coefficient sequence**: in degree `i = j + 1`, the map
`Ext¹(Hⱼ(X), Y) →ₗ[k] Hⁱ(Hom(X, Y))` is injective. If the cocycle `Xᵢ ⟶ Bⱼ ⟶ Y` is the coboundary
of `ψ : Xⱼ ⟶ Y`, then `β` is the restriction of `ψ` to `Bⱼ`, so it extends to `Zⱼ` and its
class in `Ext¹(Hⱼ(X), Y)` vanishes. -/
theorem extToHomology_injective {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] : Function.Injective (extToHomology.{w} k X Y i j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro e he
  obtain ⟨β, rfl⟩ := homBoundary_surjective k (boundaries_shortExact (X := X) j) Y e
  have hβ : boundariesHom k Y i j β = 0 := (extToHomology_homBoundary i j β).symm.trans he
  have hφ := iCycles_cocycleOfComp (k := k) _ (X.d_toBoundaries _ i j) β
  rw [homologyClassOfComp_eq _ _ β _ hφ] at hβ
  obtain ⟨ψ, hψ⟩ := ((ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
      ((X.linearYonedaObj k Y).toCycles_comp_homologyπ j i))
      ((X.linearYonedaObj k Y).homologyIsCokernel j i ((ComplexShape.up α).prev_eq' hij)))) _ hβ
  rw [← hψ, linearYonedaObj_iCycles_toCycles_apply] at hφ
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : X.X j ⟶ Y, ψ' = ψ := ⟨ψ, rfl⟩
  have := X.epi_toBoundaries hij
  have hβψ : kernel.ι (X.homologyπ j) ≫ X.iCycles j ≫ ψ' = β := by
    rw [← cancel_epi (X.toBoundaries i j), ← hφ, X.toBoundaries_ι_assoc, X.toCycles_i_assoc]
  exact LinearMap.mem_ker.1
    ((ker_homBoundary k (boundaries_shortExact j) Y).ge ⟨X.iCycles j ≫ ψ', hβψ⟩)

/-- **Exactness in the middle of the universal coefficient sequence**: in degree `i = j + 1`, a
cohomology class of `Hom(X, Y)` evaluates to zero on homology exactly when it comes from
`Ext¹(Hⱼ(X), Y)`. A cocycle vanishing on the cycles `Zᵢ` factors through the corestriction
`Xᵢ ⟶ Bⱼ` of the differential, which is the cokernel of `Zᵢ ⟶ Xᵢ`. -/
theorem exact_extToHomology_kronecker {i j : α} (hij : j + 1 = i) [Projective (X.cycles j)]
    [IsSplitMono (X.iCycles j)] :
    Function.Exact (extToHomology.{w} k X Y i j) (kronecker k X Y i) := by
  rw [LinearMap.exact_iff,
    (exact_boundariesHom_kronecker (k := k) (X := X) (Y := Y) hij).linearMap_ker_eq,
    extToHomology, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    Submodule.range_liftQ]

end Ext

section ProjectiveHomologyAt

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C α} {Y : C}

/-- **The universal coefficient theorem in one degree with projective homology below it**: in
degree `i = j + 1`, if the inclusions `Zⱼ ⟶ Xⱼ` and `Zᵢ ⟶ Xᵢ` are split and `Hⱼ(X)` is projective,
then the Kronecker map `Hⁱ(Hom(X, Y)) →ₗ[k] (Hᵢ(X) ⟶ Y)` is bijective over any ring `k`, for every
object `Y`: the boundary sequence `0 ⟶ Bⱼ ⟶ Zⱼ ⟶ Hⱼ(X) ⟶ 0` splits, so every morphism out of `Bⱼ`
extends to `Zⱼ` and hence to `Xⱼ`. -/
theorem kronecker_bijective_of_projective_homology_of_add_one_eq {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] : Function.Bijective (kronecker k X Y i) := by
  refine ⟨?_, kronecker_surjective_of_isSplitMono _⟩
  have : IsSplitMono (kernel.ι (X.homologyπ j)) :=
    (boundaries_shortExact (X := X) j).isSplitMono_f_iff_isSplitEpi_g.2 inferInstance
  rw [← LinearMap.ker_eq_bot,
    (exact_boundariesHom_kronecker (k := k) (X := X) (Y := Y) hij).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  exact LinearMap.ext fun β ↦ range_leftComp_le_ker i j
    ⟨retraction (kernel.ι (X.homologyπ j)) ≫ β, IsSplitMono.id_assoc _ _⟩

variable (k X Y) in
/-- **The Kronecker isomorphism in one degree with projective homology below it**: in degree
`i = j + 1`, when `Zⱼ ⟶ Xⱼ` and `Zᵢ ⟶ Xᵢ` split and `Hⱼ(X)` is projective, the Kronecker map is a
`k`-linear equivalence `Hⁱ(Hom(X, Y)) ≃ₗ[k] (Hᵢ(X) ⟶ Y)`. -/
def kroneckerEquivOfProjectiveHomologyOfAddOneEq {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] :
    (X.linearYonedaObj k Y).homology i ≃ₗ[k] (X.homology i ⟶ Y) :=
  LinearEquiv.ofBijective (kronecker k X Y i)
    (kronecker_bijective_of_projective_homology_of_add_one_eq hij)

/-- The equivalence `TauCeti.ChainComplex.kroneckerEquivOfProjectiveHomologyOfAddOneEq` is the
Kronecker map. -/
@[simp]
lemma kroneckerEquivOfProjectiveHomologyOfAddOneEq_apply {i j : α} (hij : j + 1 = i)
    [IsSplitMono (X.iCycles j)] [IsSplitMono (X.iCycles i)]
    [Projective (X.homology j)] (x : (X.linearYonedaObj k Y).homology i) :
    kroneckerEquivOfProjectiveHomologyOfAddOneEq k X Y hij x = kronecker k X Y i x :=
  (rfl)

end ProjectiveHomologyAt

section ProjectiveHomology

variable {k : Type*} [Ring k] [Linear k C] {X : ChainComplex C ℕ} {Y : C}
  [∀ n, Projective (X.X n)]

/-- **The universal coefficient theorem below the first non-projective homology**: for a chain
complex `X` indexed by `ℕ` with projective terms whose homology objects are projective below
degree `n`, the Kronecker map `Hⁿ(Hom(X, Y)) →ₗ[k] (Hₙ(X) ⟶ Y)` is bijective, for every object
`Y`. In particular this holds when `X` is exact below degree `n`. -/
theorem kronecker_bijective_of_projective_homology_lt (n : ℕ)
    (h : ∀ j < n, Projective (X.homology j)) : Function.Bijective (kronecker k X Y n) := by
  cases n with
  | zero => exact kronecker_bijective_of_isIso 0
  | succ n =>
    have := X.isSplitMono_iCycles_of_projective_homology_lt (n + 1) h
    have := X.isSplitMono_iCycles_of_projective_homology_lt n
      fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have := h n (Nat.lt_succ_self n)
    exact kronecker_bijective_of_projective_homology_of_add_one_eq rfl

end ProjectiveHomology

section Hereditary

variable {k : Type*} [Ring k] [Linear k C] [∀ V : C, HasProjectiveDimensionLE V 1]
  {X : ChainComplex C ℕ} {Y : C} [∀ n, Projective (X.X n)]

/-- **The universal coefficient theorem above a projective homology object**, when every object
has projective dimension at most one, as for modules over a principal ideal domain: for a chain
complex `X` indexed by `ℕ` with projective terms whose homology `Hₙ(X)` is projective, the
Kronecker map `Hⁿ⁺¹(Hom(X, Y)) →ₗ[k] (Hₙ₊₁(X) ⟶ Y)` is bijective, for every object `Y`. Nothing
is assumed about the homology in the other degrees. -/
theorem kronecker_bijective_succ_of_projective_homology (n : ℕ) [Projective (X.homology n)] :
    Function.Bijective (kronecker k X Y (n + 1)) :=
  kronecker_bijective_of_projective_homology_of_add_one_eq rfl

end Hereditary

end TauCeti.ChainComplex
