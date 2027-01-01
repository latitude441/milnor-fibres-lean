/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step4.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Duality in the top degree for maps of free groups

HAND PROOF. `extend_from_ker`: let `f : ℤ^n → ℤ^m` be linear. The image of `f` is a subgroup of a
free group, so it is free, and `f` has a section `s` over its image. So `x ↦ x - s(f(x))` is a
projection of `ℤ^n` onto `ker f`. So each linear function on `ker f` extends to `ℤ^n`.
`ker_finite_free`: `ker f` is finitely generated and free.

`dual_coker_equiv`: let `g` be a second map with `im f = ker g`. Then the cokernel of the transpose
of `f` is the dual of `ker f`. The restriction of functions from `ℤ^n` to `ker f` is surjective by
the first statement. Its kernel has the functions `ψ` that are `0` on `ker f`. Such a `ψ` is `θ ∘ f`
for a function `θ` on `im f = ker g`. By the first statement for `g`, `θ` extends to `ℤ^m`, so `ψ`
is in the image of the transpose. The converse is clear.

The other two statements only rewrite the definition of the homology groups.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F4.TopUct

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V]

/-- Internal (suggested): vanishing of the statement's homology as an inclusion of submodules. -/
theorem subsingleton_homology_iff (Δ : Finset (Finset V)) (n : ℤ) :
    Subsingleton (homology Δ n) ↔
      LinearMap.ker (bd Δ n (n - 1)) ≤ LinearMap.range (bd Δ (n + 1) n) := by
  show Subsingleton (_ ⧸ _) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]

/-- Internal (proved here; the index trick): `range (bd Δ m n)` is a submodule of `Chains Δ n` whatever `m` is,
so an index equation `m = q` can be used on it (e.g. `m = q - 1 + 1`). -/
theorem range_bd_congr (Δ : Finset (Finset V)) (m q n : ℤ) (h : m = q) :
    LinearMap.range (bd Δ m n) = LinearMap.range (bd Δ q n) := by
  subst h; rfl

theorem ker_finite_free {ι : Type*} [Fintype ι] {N : Type*} [AddCommGroup N] [Module ℤ N]
    (f : (ι → ℤ) →ₗ[ℤ] N) :
    Module.Finite ℤ (LinearMap.ker f) ∧ Module.Free ℤ (LinearMap.ker f) := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) (LinearMap.ker f)
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

theorem extend_from_ker {ι κ : Type*} [Fintype ι] [Fintype κ] (f : (ι → ℤ) →ₗ[ℤ] (κ → ℤ))
    (φ : LinearMap.ker f →ₗ[ℤ] ℤ) :
    ∃ ψ : (ι → ℤ) →ₗ[ℤ] ℤ, ψ ∘ₗ (LinearMap.ker f).subtype = φ := by
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range f)
  have : Module.Free ℤ (LinearMap.range f) := Module.Free.of_basis b
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict f)
  have hrs : ∀ z, f.rangeRestrict (s z) = z := fun z => LinearMap.congr_fun hs z
  have hfs : ∀ z, f (s z) = (z : κ → ℤ) := fun z => congrArg Subtype.val (hrs z)
  let p : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - s ∘ₗ f.rangeRestrict
  have hmem : ∀ x, p x ∈ LinearMap.ker f := by
    intro x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
      hfs]
    exact sub_eq_zero.mpr rfl
  let π : (ι → ℤ) →ₗ[ℤ] LinearMap.ker f := p.codRestrict (LinearMap.ker f) hmem
  refine ⟨φ ∘ₗ π, LinearMap.ext fun x => ?_⟩
  have h0 : f.rangeRestrict (x : ι → ℤ) = 0 := Subtype.ext (LinearMap.mem_ker.mp x.2)
  have hπ : π x = x := by
    apply Subtype.ext
    show (x : ι → ℤ) - s (f.rangeRestrict (x : ι → ℤ)) = x
    rw [h0, map_zero, sub_zero]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply, hπ]

/-- Internal (suggested): the abstract top-degree UCT. If `range f = ker g` (exactness at the middle), then the
cokernel of `fᵀ` is the dual of `ker f`. -/
theorem dual_coker_equiv {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (f : (ι → ℤ) →ₗ[ℤ] (κ → ℤ)) (g : (κ → ℤ) →ₗ[ℤ] (μ → ℤ))
    (hex : LinearMap.range f = LinearMap.ker g) :
    Nonempty ((Module.Dual ℤ (ι → ℤ) ⧸ LinearMap.range f.dualMap) ≃ₗ[ℤ]
      Module.Dual ℤ (LinearMap.ker f)) := by
  let R : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (LinearMap.ker f) :=
    (LinearMap.ker f).subtype.dualMap
  have hR : ∀ ψ x, R ψ x = ψ (x : ι → ℤ) := fun _ _ => rfl
  have hsurj : Function.Surjective R := by
    intro φ
    obtain ⟨ψ, hψ⟩ := extend_from_ker f φ
    exact ⟨ψ, hψ⟩
  have hker : LinearMap.ker R = LinearMap.range f.dualMap := by
    apply le_antisymm
    · intro ψ hψ
      have hv : ∀ x ∈ LinearMap.ker f, ψ x = 0 := fun x hx => by
        have h1 := LinearMap.congr_fun (LinearMap.mem_ker.mp hψ) ⟨x, hx⟩
        rwa [hR] at h1
      have hle : LinearMap.ker f ≤ LinearMap.ker ψ := fun x hx => hv x hx
      let θ : LinearMap.range f →ₗ[ℤ] ℤ :=
        (LinearMap.ker f).liftQ ψ hle ∘ₗ f.quotKerEquivRange.symm.toLinearMap
      have hθ : ∀ x, θ (f.rangeRestrict x) = ψ x := by
        intro x
        have e : f.rangeRestrict x = f.quotKerEquivRange (Submodule.Quotient.mk x) := rfl
        show (LinearMap.ker f).liftQ ψ hle (f.quotKerEquivRange.symm (f.rangeRestrict x)) = ψ x
        rw [e, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
      let θ' : LinearMap.ker g →ₗ[ℤ] ℤ := θ ∘ₗ (LinearEquiv.ofEq _ _ hex.symm).toLinearMap
      obtain ⟨χ, hχ⟩ := extend_from_ker g θ'
      refine ⟨χ, LinearMap.ext fun x => ?_⟩
      have hfx : f x ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f x
      have h2 := LinearMap.congr_fun hχ ⟨f x, hfx⟩
      have h3 : (LinearEquiv.ofEq _ _ hex.symm) ⟨f x, hfx⟩ = f.rangeRestrict x := Subtype.ext rfl
      rw [LinearMap.comp_apply, Submodule.subtype_apply] at h2
      rw [LinearMap.dualMap_apply, h2]
      show θ ((LinearEquiv.ofEq _ _ hex.symm) ⟨f x, hfx⟩) = ψ x
      rw [h3, hθ]
    · rintro ψ ⟨χ, rfl⟩
      refine LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)
      rw [hR, LinearMap.dualMap_apply, LinearMap.mem_ker.mp x.2, map_zero, LinearMap.zero_apply]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (R.quotKerEquivOfSurjective hsurj)⟩

end F4.TopUct
