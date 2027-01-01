/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Stellar
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Sum.Order

@[expose] public section

/-!
# A complete simplicial fan is a homology sphere, from the sweep theorem

HAND PROOF. `fanSphere_of_sweepFanSphere`: each complete simplicial fan in a space `E` is, as a complex, a `ℤ`-homology sphere of dimension `dim E -
1`. The proof puts five facts together, each a hypothesis with its own name.
Add infinitely many new indices to the index set; the fan stays a complete simplicial fan with the same cones (`isCompleteFan_push`). By `ExistsCut`
there is a list of stellar subdivisions at edges, with new indices, after which the fan is still complete and its facets are separated step by step by
hyperplanes. By `ExistsGeneric` the new fan has a generic point `p`, by `SweepRankOfBSP` the facets have a sweep rank for `p`, and by `SweepFanSphere`
the subdivided complex is a homology sphere. By `StellarSeqReflect` a complex is a homology sphere if a list of stellar subdivisions of it is one. The
renaming of the vertices does not change this.

FIDELITY. This is a support file. It states no printed result of the paper. The five facts are explicit hypotheses of the theorem; other files of the
library prove them.
-/

namespace HXT15

open F1 F10

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

def IsCompleteFan (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) : Prop :=
  IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
    (∀ c ∈ Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))) ∧
    (∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) ∧
    ∀ x ∈ E, ∃ c ∈ Φ, x ∈ coneOf ρ c

open Classical in
/-- The coordinates of `x` in the rays of `c` (chosen; unique when the rays of `c` are independent), `0` when `x` is
not a combination of them. -/
noncomputable def coordIn (ρ : ι → U) (c : Finset ι) (x : U) : ι → ℝ :=
  if h : ∃ l : ι → ℝ, (∀ a, a ∉ c → l a = 0) ∧ x = ∑ a ∈ c, l a • ρ a then Classical.choose h else 0

/-- `p` is GENERIC: it lies in `E` and has no zero coordinate in any facet. -/
def IsGeneric (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) (p : U) : Prop :=
  p ∈ E ∧ ∀ c ∈ facets Φ, ∀ a ∈ c, coordIn ρ c p a ≠ 0

/-- The restriction set of a facet `c` for the sweep from `p`: the rays with a positive coordinate. -/
noncomputable def restr (ρ : ι → U) (c : Finset ι) (p : U) : Finset ι :=
  c.filter (fun a => 0 < coordIn ρ c p a)

def IsSweepRank (ρ : ι → U) (Φ : Finset (Finset ι)) (p : U) (rk : Finset ι → ℕ) : Prop :=
  ∀ c ∈ facets Φ, ∀ c' ∈ facets Φ, ∀ G : Finset ι, restr ρ c p ⊆ G → G ⊆ c → ∀ v ∈ restr ρ c p,
    restr ρ c' p ⊆ G.erase v → G.erase v ⊆ c' → rk c' < rk c

inductive IsBSP (ρ : ι → U) : Finset (Finset ι) → Prop
  | small (C : Finset (Finset ι)) (h : C.card ≤ 1) : IsBSP ρ C
  | split (C Cp Cm : Finset (Finset ι)) (g : U →ₗ[ℝ] ℝ) (hC : C = Cp ∪ Cm)
      (hp : ∀ c ∈ Cp, (∀ x ∈ c, 0 ≤ g (ρ x)) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
      (hm : ∀ c ∈ Cm, (∀ x ∈ c, g (ρ x) ≤ 0) ∧ ∃ x ∈ c, g (ρ x) ≠ 0)
      (h1 : IsBSP ρ Cp) (h2 : IsBSP ρ Cm) : IsBSP ρ C

end Defs

section StellarDefs

variable {V : Type} [LinearOrder V]

def StellarValid : Finset (Finset V) → List (Finset V × V) → Prop
  | _, [] => True
  | Δ, (τ, n) :: L => τ ∈ Δ ∧ τ.Nonempty ∧ (∀ s ∈ Δ, n ∉ s) ∧ StellarValid (stellar Δ τ n) L

end StellarDefs

section Props

def FanSphere : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    IsCompleteFan E ρ Φ → IsHomologySphere Φ ((Module.finrank ℝ E : ℤ) - 1)

def SweepFanSphere : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)) (p : U) (rk : Finset ι → ℕ),
    IsCompleteFan E ρ Φ → IsGeneric E ρ Φ p → IsSweepRank ρ Φ p rk →
      IsHomologySphere Φ ((Module.finrank ℝ E : ℤ) - 1)

/-- CUT-1 (`stellarSeq_reflect`): stellar reflect along a valid list of stellar steps. -/
def StellarSeqReflect : Prop :=
  ∀ (V : Type) [LinearOrder V] (Δ : Finset (Finset V)) (d : ℤ), IsComplex Δ → ∀ (L : List (Finset V × V)),
    StellarValid Δ L → IsHomologySphere (stellarSeq Δ L) d → IsHomologySphere Δ d

/-- CUT-2 (`sweepRank_of_bsp`): if the facets of a complete simplicial fan form a BSP family, every generic
point has a sweep rank. -/
def SweepRankOfBSP : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    IsCompleteFan E ρ Φ → IsBSP ρ (facets Φ) → ∀ (p : U), IsGeneric E ρ Φ p →
      ∃ rk : Finset ι → ℕ, IsSweepRank ρ Φ p rk

/-- CUT-4 (`exists_cut`, with its hypothesis `hEdge` given by `isCompleteFan_stellar_edge`): with
infinitely many fresh indices, a complete simplicial fan is cut by a valid list of edge stellar steps into a
complete simplicial fan whose facets form a BSP family. -/
def ExistsCut : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    IsCompleteFan E ρ Φ → ∀ (fresh : ℕ → ι), Function.Injective fresh → (∀ k, ∀ s ∈ Φ, fresh k ∉ s) →
      ∃ (L : List (Finset ι × ι)) (ρ' : ι → U), StellarValid Φ L ∧
        (∀ s ∈ Φ, ∀ x ∈ s, ρ' x = ρ x) ∧ IsCompleteFan E ρ' (stellarSeq Φ L) ∧
        IsBSP ρ' (facets (stellarSeq Φ L))

def ExistsGeneric : Prop :=
  ∀ (U : Type) [AddCommGroup U] [Module ℝ U] (ι : Type) [LinearOrder ι] (E : Submodule ℝ U)
    [FiniteDimensional ℝ E] (ρ : ι → U) (Φ : Finset (Finset ι)),
    IsCompleteFan E ρ Φ → ∃ p : U, IsGeneric E ρ Φ p

end Props

section Push

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

/-- A complete simplicial fan pushed along an order embedding of the index types (rays carried along) is a complete
simplicial fan in the same `E`. -/
theorem isCompleteFan_push {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    (f : ι ↪o κ) (ρ' : κ → U) (hρ : ∀ a, ρ' (f a) = ρ a) : IsCompleteFan E ρ' (push f Φ) := by
  rcases hF with ⟨hcx, hE, hind, hfan, hcomp⟩
  have hcone : ∀ s : Finset ι, coneOf ρ' (s.map f.toEmbedding) = coneOf ρ s := by
    intro s
    ext x
    constructor
    · rintro ⟨l', hl', rfl⟩
      refine ⟨fun a => l' (f a), fun a ha => hl' (f a) (Finset.mem_map.2 ⟨a, ha, rfl⟩), ?_⟩
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ => ?_
      change l' (f a) • ρ' (f a) = l' (f a) • ρ a
      rw [hρ a]
    · rintro ⟨l, hl, rfl⟩
      refine ⟨Function.extend f.toEmbedding l (fun _ => (0 : ℝ)), ?_, ?_⟩
      · intro b hb
        obtain ⟨a, ha, hfa⟩ := Finset.mem_map.1 hb
        rw [← hfa, f.toEmbedding.injective.extend_apply]
        exact hl a ha
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [f.toEmbedding.injective.extend_apply]
        change l a • ρ a = l a • ρ' (f a)
        rw [hρ a]
  refine ⟨(F10.Stellar.push_isComplex_iff f Φ).2 hcx, ?_, ?_, ?_, ?_⟩
  · intro c' hc' b hb
    obtain ⟨s, hs, rfl⟩ := (F10.Stellar.mem_push_iff f Φ c').1 hc'
    obtain ⟨a, ha, hfa⟩ := Finset.mem_map.1 hb
    rw [← hfa]
    change ρ' (f a) ∈ E
    rw [hρ a]
    exact hE s hs a ha
  · intro c' hc'
    obtain ⟨s, hs, rfl⟩ := (F10.Stellar.mem_push_iff f Φ c').1 hc'
    let e : s ≃ (s.map f.toEmbedding) :=
      Equiv.ofBijective (fun a => ⟨f.toEmbedding a, Finset.mem_map.2 ⟨a.1, a.2, rfl⟩⟩)
        ⟨fun a₁ a₂ h => Subtype.ext (f.toEmbedding.injective (congrArg Subtype.val h)),
         fun b => by
           obtain ⟨a, ha, hfa⟩ := Finset.mem_map.1 b.2
           exact ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
    refine (linearIndependent_equiv' e
      (f := fun b : s.map f.toEmbedding => ρ' (b : κ))
      (g := fun a : s => ρ (a : ι)) ?_).1 (hind s hs)
    funext a
    exact hρ a.1
  · intro d₁ hd₁ d₂ hd₂
    obtain ⟨s₁, hs₁, rfl⟩ := (F10.Stellar.mem_push_iff f Φ d₁).1 hd₁
    obtain ⟨s₂, hs₂, rfl⟩ := (F10.Stellar.mem_push_iff f Φ d₂).1 hd₂
    rw [hcone s₁, hcone s₂, ← Finset.map_inter, hcone (s₁ ∩ s₂)]
    exact hfan s₁ hs₁ s₂ hs₂
  · intro x hx
    obtain ⟨s, hs, hx_cone⟩ := hcomp x hx
    refine ⟨s.map f.toEmbedding, (F10.Stellar.map_mem_push_iff f Φ s).2 hs, ?_⟩
    rwa [hcone s]

end Push

section Main

/-- FANSPHERE FROM SWEEPFANSPHERE (CUT-5): with the kits of the route CUT, every complete simplicial fan is a
`ℤ`-homology sphere of dimension `dim E - 1`. -/
theorem fanSphere_of_sweepFanSphere (hS : SweepFanSphere) (hR : StellarSeqReflect) (hB : SweepRankOfBSP)
    (hC : ExistsCut) (hG : ExistsGeneric) : FanSphere := by
  intro U _ _ ι _ E _ ρ Φ hF
  let f : ι ↪o (ι ⊕ₗ ℕ) :=
    ⟨⟨fun a => Sum.inlₗ a, fun _ _ h => Sum.inl.inj (toLex.injective h)⟩,
     Sum.Lex.inl_le_inl_iff⟩
  let ρ'' : (ι ⊕ₗ ℕ) → U := fun x => Sum.elim ρ (fun _ => (0 : U)) (ofLex x)
  have hF_push : IsCompleteFan E ρ'' (push f Φ) :=
    isCompleteFan_push hF f ρ'' (fun _ => rfl)
  let fresh : ℕ → (ι ⊕ₗ ℕ) := fun k => Sum.inrₗ k
  have hf_inj : Function.Injective fresh :=
    fun _ _ h => Sum.inr.inj (toLex.injective h)
  have hf_not_mem : ∀ k, ∀ s' ∈ push f Φ, fresh k ∉ s' := by
    intro k s' hs' hmem
    obtain ⟨s, _, rfl⟩ := (F10.Stellar.mem_push_iff f Φ s').1 hs'
    obtain ⟨a, _, hfa⟩ := Finset.mem_map.1 hmem
    nomatch toLex.injective hfa
  obtain ⟨L, ρ''', hValid, _, hF_cut, hBSP⟩ :=
    hC U (ι ⊕ₗ ℕ) E ρ'' (push f Φ) hF_push fresh hf_inj hf_not_mem
  obtain ⟨p, hp⟩ := hG U (ι ⊕ₗ ℕ) E ρ''' (stellarSeq (push f Φ) L) hF_cut
  obtain ⟨rk, hrk⟩ := hB U (ι ⊕ₗ ℕ) E ρ''' (stellarSeq (push f Φ) L) hF_cut hBSP p hp
  have hSph_seq : IsHomologySphere (stellarSeq (push f Φ) L) ((Module.finrank ℝ E : ℤ) - 1) :=
    hS U (ι ⊕ₗ ℕ) E ρ''' (stellarSeq (push f Φ) L) p rk hF_cut hp hrk
  have hSph_push : IsHomologySphere (push f Φ) ((Module.finrank ℝ E : ℤ) - 1) :=
    hR (ι ⊕ₗ ℕ) (push f Φ) ((Module.finrank ℝ E : ℤ) - 1) hF_push.1 L hValid hSph_seq
  exact (F10.Stellar.push_isHomologySphere_iff f Φ ((Module.finrank ℝ E : ℤ) - 1)).1 hSph_push

end Main

end HXT15
