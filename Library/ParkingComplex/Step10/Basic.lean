/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Maps of the long exact sequence of a pair, and stellar subdivision: definitions

HAND PROOF. The file defines, for complexes `A ⊆ B`, the extension of chains by zero, the map
`H~_n(A) → H~_n(B)`, the relative homology `H_n(B, A)` as the homology of the faces of `B` that are
not in `A`, the projection `H~_n(B) → H_n(B, A)` and the connecting map. It also defines the stellar
subdivision of `Δ` at a face `τ` with the new vertex `n`, its iteration along a list, and the
connected component of a vertex.

Two facts are proved, so that the maps are defined. Extension by zero commutes with the boundary:
for a face `t` of `A` both sides are the same sum, and for `t` not in `A` no face of `A` contains
`t`, so the sum is `0` (`bd_extZero`). The projection commutes with the boundary: a face of `A` has
no facet outside `A`, so the faces of `A` do not contribute to the coefficient at a face outside `A`
(`bd_relProj`). The maps are defined as `0` if the condition on `A` and `B` is not true.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10

open F1

attribute [local instance high] Finset.decidableDforallFinset

section Incl

variable {V : Type*} [LinearOrder V]

/-- Extension of chains by zero: an `n`-chain of `A` as an `n`-chain of `B` (a face of `B` that is not
an `n`-face of `A` gets coefficient `0`). -/
def extZero (A B : Finset (Finset V)) (n : ℤ) : Chains A n →ₗ[ℤ] Chains B n where
  toFun c t := if h : (t : Finset V) ∈ faces A n then c ⟨t, h⟩ else 0
  map_add' a b := by
    funext t
    by_cases h : (t : Finset V) ∈ faces A n <;> simp [h]
  map_smul' r a := by
    funext t
    by_cases h : (t : Finset V) ∈ faces A n <;> simp [h]

/-- Extension by zero commutes with the boundary when `A` is closed under subsets and `A ⊆ B`
(needed to define `inclHom`). -/
theorem bd_extZero {A B : Finset (Finset V)} (hA : ∀ s ∈ A, ∀ t, t ⊆ s → t ∈ A) (hAB : A ⊆ B)
    (m n : ℤ) (c : Chains A m) :
    bd B m n (extZero A B m c) = extZero A B n (bd A m n c) := by
  have hfm : faces A m ⊆ faces B m := fun s hs => by
    simp only [faces, Finset.mem_filter] at hs ⊢
    exact ⟨hAB hs.1, hs.2⟩
  funext t
  let g : Finset V → ℤ := fun s =>
    (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) *
      (if h : s ∈ faces A m then c ⟨s, h⟩ else 0)
  have hL : bd B m n (extZero A B m c) t = ∑ s ∈ faces B m, g s := by
    simp only [bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix, extZero,
      LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_coe_sort (faces B m) g
  rw [hL]
  by_cases ht : (t : Finset V) ∈ faces A n
  · have hR : extZero A B n (bd A m n c) t = ∑ s ∈ faces A m, g s := by
      simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ht, bd, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, bdMatrix]
      rw [← Finset.sum_coe_sort (faces A m) g]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [g, dite_eq_left s.2]
    rw [hR]
    symm
    apply Finset.sum_subset hfm
    intro s _ hs
    simp only [g, dite_eq_right hs, mul_zero]
  · have hR : extZero A B n (bd A m n c) t = 0 := by
      simp only [extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right ht]
    rw [hR]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs : s ∈ faces A m
    · have h0 : (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) = 0 := by
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [ite_eq_right]
        intro hv
        apply ht
        have ht2 := t.2
        simp only [faces, Finset.mem_filter] at hs ht2 ⊢
        exact ⟨hA s hs.1 _ (hv ▸ Finset.erase_subset v s), ht2.2⟩
      simp only [g, h0, zero_mul]
    · simp only [g, dite_eq_right hs, mul_zero]

/-- The map `H~_n(A; ℤ) → H~_n(B; ℤ)` induced by the inclusion of the subcomplex `A ⊆ B`: the class of
a cycle `z` of `A` goes to the class of `z` extended by zero. (The zero map unless `A` is a complex
contained in `B`.) -/
noncomputable def inclHom (A B : Finset (Finset V)) (n : ℤ) : homology A n →ₗ[ℤ] homology B n :=
  open Classical in
  if h : IsComplex A ∧ A ⊆ B then
    Submodule.mapQ _ _
      (LinearMap.codRestrict (LinearMap.ker (bd B n (n - 1)))
        ((extZero A B n).comp (LinearMap.ker (bd A n (n - 1))).subtype)
        (fun z => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, bd_extZero h.1.2 h.2,
            Submodule.subtype_apply, LinearMap.mem_ker.1 z.2, map_zero]))
      (fun z hz => by
        rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range] at hz
        obtain ⟨y, hy⟩ := hz
        refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (LinearMap.mem_range.2
          ⟨extZero A B (n + 1) y, ?_⟩))
        rw [bd_extZero h.1.2 h.2, hy]
        rfl)
  else 0

/-- `σ_n`: the sum over the caps `c ∈ C` of the maps `H~_n(lk_Δ {c}) → H~_n(Δ[V \ C])` induced by the
inclusions, on the product of the `H~_n(lk_Δ {c})`. -/
noncomputable def capSum [Fintype V] (Δ : Finset (Finset V)) (C : Finset V) (n : ℤ) :
    ((c : C) → homology (link Δ {(c : V)}) n) →ₗ[ℤ] homology (induced Δ Cᶜ) n :=
  ∑ c : C, (inclHom (link Δ {(c : V)}) (induced Δ Cᶜ) n).comp (LinearMap.proj c)

end Incl

section Rel

variable {V : Type*} [LinearOrder V]

/-- Relative chains of the pair `(B, A)` in degree `n`: integer coefficients on the `n`-faces of `B`
that are not faces of `A` (the standard basis of `C~_n(B)/C~_n(A)`). -/
abbrev relChains (B A : Finset (Finset V)) (n : ℤ) : Type _ :=
  Chains (B \ A) n

/-- The relative boundary `C_m(B, A) → C_n(B, A)` (used with `m = n + 1`): the boundary of `B` followed
by the projection killing the faces of `A`. Its matrix is `bdMatrix` on the faces of `B \ A`. -/
def relBd (B A : Finset (Finset V)) (m n : ℤ) : relChains B A m →ₗ[ℤ] relChains B A n :=
  bd (B \ A) m n

abbrev relHomology (B A : Finset (Finset V)) (n : ℤ) : Type _ :=
  LinearMap.ker (relBd B A n (n - 1)) ⧸
    (LinearMap.range (relBd B A (n + 1) n)).comap (LinearMap.ker (relBd B A n (n - 1))).subtype

/-- The projection `C~_n(B) → C_n(B, A)`: a chain of `B` restricted to the faces of `B` not in `A`
(`extZero` from `B` to `B \ A`, whose condition always holds since every face of `B \ A` is one of
`B`). -/
def relProj (B A : Finset (Finset V)) (n : ℤ) : Chains B n →ₗ[ℤ] relChains B A n :=
  extZero B (B \ A) n

/-- The projection commutes with the boundaries when `A` is closed under subsets (needed to define
`relProjHom`). -/
theorem bd_relProj {B A : Finset (Finset V)} (hA : ∀ s ∈ A, ∀ t, t ⊆ s → t ∈ A) (m n : ℤ)
    (c : Chains B m) : relBd B A m n (relProj B A m c) = relProj B A n (bd B m n c) := by
  have hsub : ∀ k : ℤ, faces (B \ A) k ⊆ faces B k := fun k s hs => by
    simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at hs ⊢
    exact ⟨hs.1.1, hs.2⟩
  funext t
  let g : Finset V → ℤ := fun s =>
    (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) *
      (if h : s ∈ faces B m then c ⟨s, h⟩ else 0)
  have hL : relBd B A m n (relProj B A m c) t = ∑ s ∈ faces (B \ A) m, g s := by
    simp only [relBd, relProj, bd, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix,
      extZero, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_coe_sort (faces (B \ A) m) g
  have ht : (t : Finset V) ∈ faces B n := hsub n t.2
  have hR : relProj B A n (bd B m n c) t = ∑ s ∈ faces B m, g s := by
    simp only [relProj, extZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ht, bd,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bdMatrix]
    rw [← Finset.sum_coe_sort (faces B m) g]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [g, dite_eq_left s.2]
  rw [hL, hR]
  apply Finset.sum_subset (hsub m)
  intro s hs hs'
  have hsA : s ∈ A := by
    by_contra hsA
    apply hs'
    simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at hs ⊢
    exact ⟨⟨hs.1, hsA⟩, hs.2⟩
  have h0 : (∑ v ∈ s, if s.erase v = (t : Finset V) then sign s v else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [ite_eq_right]
    intro hv
    have ht2 := t.2
    simp only [faces, Finset.mem_filter, Finset.mem_sdiff] at ht2
    exact absurd (hA s hsA _ (hv ▸ Finset.erase_subset v s)) ht2.1.2
  simp only [g, h0, zero_mul]

/-- `j_n : H~_n(B; ℤ) → H_n(B, A; ℤ)`, induced by the projection: the class of a cycle `z` of `B` goes
to the class of `z` restricted to the faces not in `A`. (The zero map unless `A` is a complex contained
in `B`.) -/
noncomputable def relProjHom (B A : Finset (Finset V)) (n : ℤ) :
    homology B n →ₗ[ℤ] relHomology B A n :=
  open Classical in
  if h : IsComplex A ∧ A ⊆ B then
    Submodule.mapQ _ _
      (LinearMap.codRestrict (LinearMap.ker (relBd B A n (n - 1)))
        ((relProj B A n).comp (LinearMap.ker (bd B n (n - 1))).subtype)
        (fun z => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, bd_relProj h.1.2, Submodule.subtype_apply,
            LinearMap.mem_ker.1 z.2, map_zero]))
      (fun z hz => by
        rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range] at hz
        obtain ⟨y, hy⟩ := hz
        refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (LinearMap.mem_range.2
          ⟨relProj B A (n + 1) y, ?_⟩))
        rw [bd_relProj h.1.2, hy]
        rfl)
  else 0

/-- The chain-level connecting map `C_m(B, A) → C~_n(A)` (used with `m = n + 1`): a relative chain is
extended by zero to a chain of `B` (a lift through the projection), its boundary is taken in `B` and
restricted to the faces of `A`. -/
def connChain (B A : Finset (Finset V)) (m n : ℤ) : relChains B A m →ₗ[ℤ] Chains A n :=
  (extZero B A n).comp ((bd B m n).comp (extZero (B \ A) B m))

noncomputable def connHom (B A : Finset (Finset V)) (m n : ℤ) :
    relHomology B A m →ₗ[ℤ] homology A n :=
  open Classical in
  if h : (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)),
        connChain B A m n x ∈ LinearMap.ker (bd A n (n - 1))) ∧
      (∀ x ∈ LinearMap.ker (relBd B A m (m - 1)), x ∈ LinearMap.range (relBd B A (m + 1) m) →
        connChain B A m n x ∈ LinearMap.range (bd A (n + 1) n)) then
    Submodule.mapQ _ _
      (LinearMap.codRestrict (LinearMap.ker (bd A n (n - 1)))
        ((connChain B A m n).comp (LinearMap.ker (relBd B A m (m - 1))).subtype)
        (fun x => h.1 x x.2))
      (fun x hx => by
        rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
        exact Submodule.mem_comap.2 (Submodule.mem_comap.2 (h.2 x x.2 hx)))
  else 0

end Rel

section F10Defs

variable {V : Type*} [LinearOrder V]

def stellar (Δ : Finset (Finset V)) (τ : Finset V) (n : V) : Finset (Finset V) :=
  Δ.filter (fun ρ => ¬ τ ⊆ ρ) ∪
    ((τ.powerset.filter (fun α => α ≠ τ)) ×ˢ link Δ τ).image (fun p => insert n (p.1 ∪ p.2))

/-- Iterated stellar subdivision: at `L[0].1` with new vertex `L[0].2`, then (in the result) at
`L[1].1` with new vertex `L[1].2`, and so on, in the order of the list. -/
def stellarSeq (Δ : Finset (Finset V)) (L : List (Finset V × V)) : Finset (Finset V) :=
  L.foldl (fun Γ p => stellar Γ p.1 p.2) Δ

/-- The vertex set of the connected component of `c` in `Δ`: the vertices `v` of `Δ` joined to `c` by a
path of edges of `Δ` (a finite chain `c = v₀, v₁, …, v_k = v` with `{v_{j-1}, v_j} ∈ Δ`). Empty if `c` is
not a vertex of `Δ`. -/
noncomputable def compVerts (Δ : Finset (Finset V)) (c : V) : Finset V :=
  open Classical in
  (Δ.biUnion id).filter (fun v => Relation.ReflTransGen (fun u w => ({u, w} : Finset V) ∈ Δ) c v)

/-- The connected component of `c` in `Δ`: the faces of `Δ` all of whose vertices lie in
`compVerts Δ c` (the induced subcomplex on the component's vertices; `{∅}` if `c` is no vertex). -/
noncomputable def component (Δ : Finset (Finset V)) (c : V) : Finset (Finset V) :=
  induced Δ (compVerts Δ c)

end F10Defs

end F10
