/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Library.ThirdParty.Algebra.Module.Submodule.Ker
public import Library.ThirdParty.LinearAlgebra.Quotient.Prod

/-! Changed copy of a file of github.com/TauCetiProject/TauCeti (TauCeti/Algebra/Homology/SquareZero.lean). -/

public section

open CategoryTheory

namespace LinearMap

section Semiring

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] (d : M →ₗ[S] M)

/-- The intersection of the image and kernel of a linear endomorphism `d`, viewed as a submodule
of the kernel. For a square-zero endomorphism, this is its full image. -/
abbrev boundariesInKer : Submodule S (ker d) :=
  (range d).comap (ker d).subtype

/-- An element of the kernel of `d` is a boundary exactly when it is a value of `d`. -/
theorem mem_boundariesInKer {z : ker d} : z ∈ d.boundariesInKer ↔ (z : M) ∈ range d :=
  Iff.rfl

end Semiring

section Ring

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M] (d : M →ₗ[S] M)

/-- The homology `ker d ⧸ im d` of a square-zero linear endomorphism `d`. -/
abbrev homology (_hd : d ∘ₗ d = 0) : Type _ :=
  ker d ⧸ d.boundariesInKer

/-- The class in the homology of `d` of an element of the kernel of `d`. -/
noncomputable def homologyπ (hd : d ∘ₗ d = 0) : ker d →ₗ[S] d.homology hd :=
  d.boundariesInKer.mkQ

/-- The class of an element of the kernel is its class modulo the boundaries. -/
@[simp]
theorem homologyπ_apply (hd : d ∘ₗ d = 0) (z : ker d) :
    d.homologyπ hd z = Submodule.Quotient.mk z :=
  (rfl)

section Map

variable {N : Type*} [AddCommGroup N] [Module S N] {d} {e : N →ₗ[S] N}

/-- The map on homology induced by a chain map `f` from `(M, d)` to `(N, e)`, that is, a linear
map with `f ∘ d = e ∘ f`: the class of a cycle `z` goes to the class of `f z`. -/
noncomputable def homologyMap (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) : d.homology hd →ₗ[S] e.homology he :=
  d.boundariesInKer.mapQ e.boundariesInKer
    (f.restrict fun _ ↦ map_mem_ker_of_comp_eq (d := d) (e := e) f hf) <| by
    rintro z ⟨w, hw⟩
    refine ⟨f w, ?_⟩
    rw [Submodule.subtype_apply, coe_restrict_apply, ← comp_apply e f, ← hf, comp_apply, hw,
      Submodule.subtype_apply]

/-- The induced map on homology sends the class of a cycle `z` to the class of `f z`. -/
@[simp]
theorem homologyMap_mk (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) (z : ker d) :
    homologyMap f hd he hf (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z, map_mem_ker_of_comp_eq (d := d) (e := e) f hf z.2⟩ :=
  (rfl)

variable (d) in
/-- The identity chain map induces the identity map on homology. -/
@[simp]
theorem homologyMap_id (hd : d ∘ₗ d = 0) :
    homologyMap LinearMap.id hd hd (by simp) = LinearMap.id := by
  ext z
  simp

variable (d e) in
/-- The zero chain map induces the zero map on homology. -/
@[simp]
theorem homologyMap_zero (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) :
    homologyMap (0 : M →ₗ[S] N) hd he (by simp) = 0 := by
  ext z
  simp

/-- The map on homology induced by `-f` is the negative of the map induced by `f`. -/
@[simp]
theorem homologyMap_neg (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) :
    homologyMap (-f) hd he (by rw [neg_comp, comp_neg, hf]) = -homologyMap f hd he hf := by
  ext z
  simp [← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]

/-- The map on homology induced by `f + g` is the sum of the maps induced by `f` and `g`. -/
@[simp]
theorem homologyMap_add (f g : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ d = e ∘ₗ g) :
    homologyMap (f + g) hd he (by rw [add_comp, comp_add, hf, hg]) =
      homologyMap f hd he hf + homologyMap g hd he hg := by
  ext z
  simp [← Submodule.Quotient.mk_add]

/-- The map on homology induced by `f - g` is the difference of the maps induced by `f` and
`g`. -/
@[simp]
theorem homologyMap_sub (f g : M →ₗ[S] N) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ d = e ∘ₗ g) :
    homologyMap (f - g) hd he (by rw [sub_comp, comp_sub, hf, hg]) =
      homologyMap f hd he hf - homologyMap g hd he hg := by
  ext z
  simp [← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]

variable {P : Type*} [AddCommGroup P] [Module S P] {q : P →ₗ[S] P}

/-- The map on homology induced by a composite is the composite of the induced maps. -/
theorem homologyMap_comp (g : N →ₗ[S] P) (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hg : g ∘ₗ e = q ∘ₗ g) :
    homologyMap (g ∘ₗ f) hd hq (by rw [comp_assoc, hf, ← comp_assoc, hg, comp_assoc]) =
      homologyMap g he hq hg ∘ₗ homologyMap f hd he hf := by
  ext z
  simp

/-- The composite of two induced maps on homology is the map induced by the composite. This is
`homologyMap_comp` read right to left, the orientation usable by `simp`: its left-hand side
mentions the intermediate differential `e`, which the left-hand side of `homologyMap_comp` does
not. -/
@[simp]
theorem homologyMap_comp_homologyMap (g : N →ₗ[S] P) (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hg : g ∘ₗ e = q ∘ₗ g) :
    homologyMap g he hq hg ∘ₗ homologyMap f hd he hf =
      homologyMap (g ∘ₗ f) hd hq (by rw [comp_assoc, hf, ← comp_assoc, hg, comp_assoc]) :=
  (homologyMap_comp g f hd he hq hf hg).symm

/-- Applying two induced maps on homology in turn is applying the map induced by the composite. -/
@[simp]
theorem homologyMap_homologyMap (g : N →ₗ[S] P) (f : M →ₗ[S] N) (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hq : q ∘ₗ q = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hg : g ∘ₗ e = q ∘ₗ g) (c : d.homology hd) :
    homologyMap g he hq hg (homologyMap f hd he hf c) =
      homologyMap (g ∘ₗ f) hd hq (by rw [comp_assoc, hf, ← comp_assoc, hg, comp_assoc]) c :=
  congr($(homologyMap_comp_homologyMap g f hd he hq hf hg) c)

end Map

section Product

variable {N : Type*} [AddCommGroup N] [Module S N] (e : N →ₗ[S] N)

/-- Homology of a product differential is the product of the two homologies. -/
noncomputable def homologyProdEquiv (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) :
    (d.prodMap e).homology (by rw [prodMap_comp, hd, he]; ext <;> simp) ≃ₗ[S]
      d.homology hd × e.homology he := by
  let E : ker (d.prodMap e) ≃ₗ[S] ker d × ker e :=
    (LinearEquiv.ofEq _ _ (ker_prodMap d e)).trans ((ker d).prodEquiv (ker e))
  refine (Submodule.Quotient.equiv (d.prodMap e).boundariesInKer
    (d.boundariesInKer.prod e.boundariesInKer) E ?_).trans
      (Submodule.quotientProdEquiv _ _)
  ext z
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv⟩ := (mem_boundariesInKer _).mp hw
    exact ⟨⟨v.1, congrArg Prod.fst hv⟩, ⟨v.2, congrArg Prod.snd hv⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    refine ⟨E.symm z, ?_, E.apply_symm_apply z⟩
    exact ⟨(u, v), Prod.ext hu hv⟩

/-- The product-homology equivalence sends a cycle class to its two component classes. -/
@[simp]
theorem homologyProdEquiv_mk (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (z : ker (d.prodMap e)) :
    d.homologyProdEquiv e hd he (Submodule.Quotient.mk z) =
      (Submodule.Quotient.mk ⟨z.1.1, congrArg Prod.fst (mem_ker.mp z.2)⟩,
        Submodule.Quotient.mk ⟨z.1.2, congrArg Prod.snd (mem_ker.mp z.2)⟩) := by
  simp [homologyProdEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]

/-- The inverse product-homology equivalence sends two cycle classes to their product class. -/
@[simp]
theorem homologyProdEquiv_symm_mk (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (x : ker d) (y : ker e) :
    (d.homologyProdEquiv e hd he).symm (Submodule.Quotient.mk x, Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ⟨((x : M), (y : N)), mem_ker.mpr (Prod.ext (mem_ker.mp x.2) (mem_ker.mp y.2))⟩ := by
  apply (d.homologyProdEquiv e hd he).injective
  simp only [LinearEquiv.apply_symm_apply, homologyProdEquiv_mk]

end Product

end Ring

section MappingCone

variable {S M N : Type*} [Semiring S] [AddCommGroup M] [Module S M] [AddCommMonoid N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

variable (d e) in
/-- The mapping cone of a linear map `f : M → N` between modules with endomorphisms `d` and `e`:
the endomorphism `(m, n) ↦ (-d m, f m + e n)` of `M × N`. It squares to zero when `d` and `e` do
and `f` is a chain map (`LinearMap.mappingCone_comp_self`). -/
def mappingCone (f : M →ₗ[S] N) : M × N →ₗ[S] M × N :=
  ((-d) ∘ₗ fst S M N).prod (f.coprod e)

/-- The mapping cone sends `(m, n)` to `(-d m, f m + e n)`. -/
@[simp]
theorem mappingCone_apply (f : M →ₗ[S] N) (x : M × N) :
    mappingCone d e f x = (-d x.1, f x.1 + e x.2) :=
  (rfl)

end MappingCone

section SumMappingCone

open Finsupp

variable {S ι κ : Type*} [Ring S]

/-- The mapping cone of a map `f : (ι →₀ S) → (κ →₀ S)` between free modules with endomorphisms
`d` and `e`, as an endomorphism of the free module `(ι ⊕ κ) →₀ S` on the disjoint union of the two
bases: `LinearMap.mappingCone d e f` transported along `Finsupp.sumFinsuppLEquivProdFinsupp`. -/
noncomputable def sumMappingCone (d : (ι →₀ S) →ₗ[S] (ι →₀ S)) (e : (κ →₀ S) →ₗ[S] (κ →₀ S))
    (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) : ((ι ⊕ κ) →₀ S) →ₗ[S] ((ι ⊕ κ) →₀ S) :=
  (sumFinsuppLEquivProdFinsupp S).symm.conjRingEquiv (mappingCone d e f)

/-- The mapping cone on `(ι ⊕ κ) →₀ S` is the mapping cone on `(ι →₀ S) × (κ →₀ S)` between the
two `Finsupp` sum-product equivalences. -/
@[simp]
theorem sumMappingCone_apply (d : (ι →₀ S) →ₗ[S] (ι →₀ S)) (e : (κ →₀ S) →ₗ[S] (κ →₀ S))
    (f : (ι →₀ S) →ₗ[S] (κ →₀ S)) (x : (ι ⊕ κ) →₀ S) :
    sumMappingCone d e f x =
      (sumFinsuppLEquivProdFinsupp S).symm (mappingCone d e f (sumFinsuppLEquivProdFinsupp S x)) :=
  (rfl)

end SumMappingCone

end LinearMap
