/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The fixed part of an invariant complete simplicial fan

HAND PROOF. Let `Φ` be a complete simplicial fan in `E`, let the linear map `σ` permute its rays by the permutation `π` of the indices, and let `π`
map `Φ` to itself. `isCompleteFan_trace`: the faces of `Φ` that are unions of `π`-orbits give a complete simplicial fan in the fixed space of `σ` in
`E`; its rays are the sums of the rays of an orbit.
(a) For an invariant face, the cone over the orbit sums is the fixed part of the cone (`coneOf_orbitSum`). An orbit sum is fixed (`sigma_orbitSum`).
If a point of the cone is fixed, `σ` permutes its coefficients, and these are unique, so they are constant on each orbit (`const_on_atom`). (b) The
orbits are disjoint, so a relation between orbit sums is a relation between rays of one face, and its coefficients are `0`. (c) The cones of two
invariant faces meet in the cone of the common face; take fixed parts and use (a). (d) Let `x` in `E` be fixed. It lies in the cone of a face; let
`c₀` be the set of the rays with a positive coefficient. `σ x = x` lies in the cone of `π(c₀)` also, so it lies in the cone of `c₀ ∩ π(c₀)`. The
coefficients on `c₀` are unique and positive, so `π(c₀) = c₀`, and `x` is in the fixed part of the cone of an invariant face.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT22

open F1 F16

attribute [local instance] F16.AtomOf.linearOrder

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

end Defs

section TraceDefs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*}

def orbitSum (ρ : ι → U) (A : AtomOf ι) : U :=
  ∑ a ∈ A.val, ρ a

def fixIn (E : Submodule ℝ U) (σ : U →ₗ[ℝ] U) : Submodule ℝ U :=
  E ⊓ LinearMap.ker (σ - 1)

end TraceDefs

section Trace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

private theorem atom_val_mem_atoms {Φ : Finset (Finset ι)} {π : ι ≃ ι}
    {A : AtomOf ι} (hA : A ∈ (atoms Φ π).map (AtomOf.emb ι)) : A.val ∈ atoms Φ π := by
  obtain ⟨s, hs, hse⟩ := Finset.mem_map.mp hA
  have hval : s = A.val := congr_arg AtomOf.val hse
  rwa [← hval]

private theorem pairwiseDisjoint_atoms {Φ : Finset (Finset ι)} {π : ι ≃ ι} (hcx : IsComplex Φ)
    {S : Finset (AtomOf ι)} (hS : S ⊆ (atoms Φ π).map (AtomOf.emb ι)) :
    Set.PairwiseDisjoint (S : Set (AtomOf ι)) AtomOf.val := by
  intro A hA B hB hne
  change Disjoint A.val B.val
  rw [Finset.disjoint_left]
  intro v hvA hvB
  apply hne
  have heq : A.val = B.val :=
    OrbitApi.atom_eq_of_mem hcx
      (atom_val_mem_atoms (hS (Finset.mem_coe.mp hA)))
      (atom_val_mem_atoms (hS (Finset.mem_coe.mp hB))) hvA hvB
  cases A
  cases B
  exact congr_arg AtomOf.mk heq

private theorem const_on_atom {Φ : Finset (Finset ι)} {π : ι ≃ ι} (hcx : IsComplex Φ)
    {s : Finset ι} (hs : s ∈ atoms Φ π) {m : ι → ℝ} (hm : ∀ b ∈ s, m (π b) = m b)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) : m b = m a := by
  obtain ⟨hsΦ, -, hsT, hsmin⟩ := OrbitApi.mem_atoms_iff.mp hs
  let t : Finset ι := s.filter (fun x => m x = m a)
  have ht_sub : t ⊆ s := Finset.filter_subset _ s
  have htΦ : t ∈ Φ := hcx.2 s hsΦ t ht_sub
  have ha_t : a ∈ t := Finset.mem_filter.mpr ⟨ha, rfl⟩
  have htT : t.image π = t := by
    apply OrbitApi.image_eq_of_subset hsT ht_sub
    intro x hx
    obtain ⟨hxs, hmx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨OrbitApi.mem_of_image_eq hsT hxs, (hm x hxs).trans hmx⟩
  have hts : t = s := hsmin t htΦ ht_sub ⟨a, ha_t⟩ htT
  have hb_t : b ∈ t := hts.symm ▸ hb
  exact (Finset.mem_filter.mp hb_t).2

private theorem sigma_orbitSum {ρ : ι → U} {Φ : Finset (Finset ι)} (σ : U →ₗ[ℝ] U) (π : ι ≃ ι)
    (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (π a) = σ (ρ a)) {A : AtomOf ι} (hA : A.val ∈ atoms Φ π) :
    σ (orbitSum ρ A) = orbitSum ρ A := by
  obtain ⟨hAΦ, -, hAT, -⟩ := OrbitApi.mem_atoms_iff.mp hA
  unfold orbitSum
  rw [map_sum]
  have h1 : ∑ a ∈ A.val, σ (ρ a) = ∑ a ∈ A.val, ρ (π a) :=
    Finset.sum_congr rfl fun a ha => (hρ A.val hAΦ a ha).symm
  have himg : ∑ x ∈ A.val.image π, ρ x = ∑ a ∈ A.val, ρ (π a) :=
    Finset.sum_image π.injective.injOn
  rw [h1, ← himg, hAT]

private theorem mem_fixIn_iff {E : Submodule ℝ U} {σ : U →ₗ[ℝ] U} {x : U} :
    x ∈ fixIn E σ ↔ x ∈ E ∧ σ x = x := by
  unfold fixIn
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

private theorem cone_eq_zero_of_sum {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {f : ι → ℝ}
    (hsum : ∑ a ∈ c, f a • ρ a = 0) {a : ι} (ha : a ∈ c) : f a = 0 := by
  have hind := Fintype.linearIndependent_iff.mp (hF.2.2.1 c hc)
  have hsum' : ∑ x : c, f (x : ι) • ρ (x : ι) = 0 := by
    rw [c.sum_coe_sort (fun x => f x • ρ x)]
    exact hsum
  exact hind (fun x => f (x : ι)) hsum' ⟨a, ha⟩

private theorem cone_eq_of_sum_eq {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : IsCompleteFan E ρ Φ) {c : Finset ι} (hc : c ∈ Φ) {f g : ι → ℝ}
    (hsum : ∑ a ∈ c, f a • ρ a = ∑ a ∈ c, g a • ρ a) {a : ι} (ha : a ∈ c) : f a = g a := by
  have hsub : ∑ x ∈ c, (f x - g x) • ρ x = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hsum
  exact sub_eq_zero.mp (cone_eq_zero_of_sum hF hc hsub ha)

/-- STEP (a): THE CONE OF AN INVARIANT FACE MEETS THE FIXED SPACE IN THE CONE OVER ITS ORBIT SUMS.  For a face `S`
of the orbit complex, the cone over the orbit sums of its atoms is the `σ`-fixed part of the cone over the union. -/
theorem coneOf_orbitSum {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    (σ : U →ₗ[ℝ] U) (π : ι ≃ ι) (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (π a) = σ (ρ a))
    {S : Finset (AtomOf ι)} (hS : S ∈ orbitC Φ π) :
    coneOf (orbitSum ρ) S = coneOf ρ (S.biUnion AtomOf.val) ∩ {x | σ x = x} := by
  obtain ⟨hS_atoms, hcΦ⟩ := OrbitApi.mem_orbitC_iff.mp hS
  have hdisj : Set.PairwiseDisjoint (S : Set (AtomOf ι)) AtomOf.val :=
    pairwiseDisjoint_atoms hF.1 hS_atoms
  ext x
  rw [Set.mem_inter_iff]
  constructor
  · rintro ⟨l, hl_nonneg, rfl⟩
    refine ⟨?_, ?_⟩
    · let m : ι → ℝ := fun a => ∑ B ∈ S, if a ∈ B.val then l B else 0
      have hm_eq : ∀ A ∈ S, ∀ a ∈ A.val, m a = l A := by
        intro A hA a ha
        dsimp only [m]
        rw [Finset.sum_eq_single A]
        · split_ifs
          rfl
        · intro B hBS hBA
          split_ifs with haB
          · exfalso
            exact Finset.disjoint_left.mp
              (hdisj (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hBS) hBA.symm) ha haB
          · rfl
        · intro hAS
          exact absurd hA hAS
      refine ⟨m, ?_, ?_⟩
      · intro a _
        refine Finset.sum_nonneg fun B hB => ?_
        split_ifs
        · exact hl_nonneg B hB
        · exact le_rfl
      · rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun A hA => ?_
        unfold orbitSum
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hm_eq A hA a ha]
    · change σ (∑ A ∈ S, l A • orbitSum ρ A) = ∑ A ∈ S, l A • orbitSum ρ A
      rw [map_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [map_smul, sigma_orbitSum σ π hρ (atom_val_mem_atoms (hS_atoms hA))]
  · rintro ⟨⟨m, hm_nonneg, hx_eq⟩, (hx_fix : σ x = x)⟩
    have hc_inv : (S.biUnion AtomOf.val).image π = S.biUnion AtomOf.val := by
      rw [Finset.biUnion_image]
      refine Finset.biUnion_congr rfl fun A hA => ?_
      exact (OrbitApi.mem_atoms_iff.mp (atom_val_mem_atoms (hS_atoms hA))).2.2.1
    have hσx : σ x = ∑ b ∈ S.biUnion AtomOf.val, m (π.symm b) • ρ b := by
      rw [hx_eq, map_sum]
      have h1 : ∑ a ∈ S.biUnion AtomOf.val, σ (m a • ρ a) =
          ∑ a ∈ S.biUnion AtomOf.val, m (π.symm (π a)) • ρ (π a) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [map_smul, ← hρ _ hcΦ a ha, π.symm_apply_apply]
      have himg : ∑ b ∈ (S.biUnion AtomOf.val).image π, m (π.symm b) • ρ b =
          ∑ a ∈ S.biUnion AtomOf.val, m (π.symm (π a)) • ρ (π a) :=
        Finset.sum_image π.injective.injOn
      rw [h1, ← himg, hc_inv]
    have hm_symm : ∀ b ∈ S.biUnion AtomOf.val, m (π.symm b) = m b := fun b hb =>
      cone_eq_of_sum_eq hF hcΦ (hσx.symm.trans (hx_fix.trans hx_eq)) hb
    have hm_inv : ∀ A ∈ S, ∀ a ∈ A.val, m (π a) = m a := by
      intro A hA a ha
      have hAT : A.val.image π = A.val :=
        (OrbitApi.mem_atoms_iff.mp (atom_val_mem_atoms (hS_atoms hA))).2.2.1
      have hπa : π a ∈ S.biUnion AtomOf.val :=
        Finset.mem_biUnion.mpr ⟨A, hA, OrbitApi.mem_of_image_eq hAT ha⟩
      have h2 := hm_symm (π a) hπa
      rw [π.symm_apply_apply] at h2
      exact h2.symm
    let l : AtomOf ι → ℝ := fun A => if h : A.val.Nonempty then m (A.val.min' h) else 0
    refine ⟨l, ?_, ?_⟩
    · intro A hA
      dsimp only [l]
      split_ifs with hne
      · exact hm_nonneg (A.val.min' hne)
          (Finset.mem_biUnion.mpr ⟨A, hA, Finset.min'_mem A.val hne⟩)
      · exact le_rfl
    · rw [hx_eq, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA_atom : A.val ∈ atoms Φ π := atom_val_mem_atoms (hS_atoms hA)
      unfold orbitSum
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hma : m a = l A := by
        dsimp only [l]
        split_ifs with hne
        · exact const_on_atom hF.1 hA_atom (hm_inv A hA) (Finset.min'_mem A.val hne) ha
        · exact absurd ⟨a, ha⟩ hne
      rw [hma]

/-- FAN-TRACE (Theorem S, steps (a)-(d)): the trace of a `σ`-invariant complete simplicial fan on the fixed space
of `σ` is a complete simplicial fan; its face complex is the orbit complex `orbitC Φ π` and its rays are the orbit
sums. -/
theorem isCompleteFan_trace {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)} (hF : IsCompleteFan E ρ Φ)
    (σ : U →ₗ[ℝ] U) (π : ι ≃ ι) (hρ : ∀ c ∈ Φ, ∀ a ∈ c, ρ (π a) = σ (ρ a)) (hΦ : ∀ c ∈ Φ, c.image π ∈ Φ) :
    IsCompleteFan (fixIn E σ) (orbitSum ρ) (orbitC Φ π) := by
  refine ⟨F16.orbitC_isComplex Φ π hF.1, ?_, ?_, ?_, ?_⟩
  · intro S hS A hA
    obtain ⟨hS_atoms, -⟩ := OrbitApi.mem_orbitC_iff.mp hS
    have hA_atom : A.val ∈ atoms Φ π := atom_val_mem_atoms (hS_atoms hA)
    have hAΦ : A.val ∈ Φ := (OrbitApi.mem_atoms_iff.mp hA_atom).1
    rw [mem_fixIn_iff]
    refine ⟨?_, sigma_orbitSum σ π hρ hA_atom⟩
    unfold orbitSum
    exact Submodule.sum_mem E fun a ha => hF.2.1 A.val hAΦ a ha
  · intro S hS
    obtain ⟨hS_atoms, hcΦ⟩ := OrbitApi.mem_orbitC_iff.mp hS
    have hdisj : Set.PairwiseDisjoint (S : Set (AtomOf ι)) AtomOf.val :=
      pairwiseDisjoint_atoms hF.1 hS_atoms
    refine Fintype.linearIndependent_iff.mpr fun g hg x0 => ?_
    let l : AtomOf ι → ℝ := fun A => if hA : A ∈ S then g ⟨A, hA⟩ else 0
    have hlx : ∀ x : S, l (x : AtomOf ι) = g x := by
      rintro ⟨A, hA⟩
      dsimp only [l]
      split_ifs
      rfl
    have hl_sum : ∑ A ∈ S, l A • orbitSum ρ A = 0 := by
      rw [← S.sum_coe_sort (fun A => l A • orbitSum ρ A)]
      have h1 : ∑ x : S, l (x : AtomOf ι) • orbitSum ρ (x : AtomOf ι) =
          ∑ x : S, g x • orbitSum ρ (x : AtomOf ι) :=
        Finset.sum_congr rfl fun x _ => by rw [hlx x]
      rw [h1]
      exact hg
    let m : ι → ℝ := fun a => ∑ B ∈ S, if a ∈ B.val then l B else 0
    have hm_eq : ∀ A ∈ S, ∀ a ∈ A.val, m a = l A := by
      intro A hA a ha
      dsimp only [m]
      rw [Finset.sum_eq_single A]
      · split_ifs
        rfl
      · intro B hBS hBA
        split_ifs with haB
        · exfalso
          exact Finset.disjoint_left.mp
            (hdisj (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hBS) hBA.symm) ha haB
        · rfl
      · intro hAS
        exact absurd hA hAS
    have hm_sum : ∑ a ∈ S.biUnion AtomOf.val, m a • ρ a = 0 := by
      rw [Finset.sum_biUnion hdisj]
      have h2 : ∑ A ∈ S, ∑ a ∈ A.val, m a • ρ a = ∑ A ∈ S, l A • orbitSum ρ A := by
        refine Finset.sum_congr rfl fun A hA => ?_
        unfold orbitSum
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hm_eq A hA a ha]
      rw [h2, hl_sum]
    have hx0_atom : (x0 : AtomOf ι).val ∈ atoms Φ π :=
      atom_val_mem_atoms (hS_atoms x0.2)
    obtain ⟨a0, ha0⟩ := (OrbitApi.mem_atoms_iff.mp hx0_atom).2.1
    have ha0_c : a0 ∈ S.biUnion AtomOf.val :=
      Finset.mem_biUnion.mpr ⟨(x0 : AtomOf ι), x0.2, ha0⟩
    have hma0 : m a0 = 0 := cone_eq_zero_of_sum hF hcΦ hm_sum ha0_c
    rw [hm_eq (x0 : AtomOf ι) x0.2 a0 ha0, hlx x0] at hma0
    exact hma0
  · intro S hS S' hS'
    have hSS' : S ∩ S' ∈ orbitC Φ π :=
      (F16.orbitC_isComplex Φ π hF.1).2 S hS (S ∩ S') Finset.inter_subset_left
    obtain ⟨hS_atoms, hcΦ⟩ := OrbitApi.mem_orbitC_iff.mp hS
    obtain ⟨hS'_atoms, hc'Φ⟩ := OrbitApi.mem_orbitC_iff.mp hS'
    have hbiUnion_inter :
        (S ∩ S').biUnion AtomOf.val = S.biUnion AtomOf.val ∩ S'.biUnion AtomOf.val := by
      ext v
      rw [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_biUnion]
      constructor
      · rintro ⟨A, hASS', hvA⟩
        obtain ⟨hAS, hAS'⟩ := Finset.mem_inter.mp hASS'
        exact ⟨⟨A, hAS, hvA⟩, ⟨A, hAS', hvA⟩⟩
      · rintro ⟨⟨A, hAS, hvA⟩, ⟨B, hBS', hvB⟩⟩
        have heq : A.val = B.val :=
          OrbitApi.atom_eq_of_mem hF.1
            (atom_val_mem_atoms (hS_atoms hAS))
            (atom_val_mem_atoms (hS'_atoms hBS')) hvA hvB
        have hAB : A = B := by
          cases A
          cases B
          exact congr_arg AtomOf.mk heq
        exact ⟨A, Finset.mem_inter.mpr ⟨hAS, hAB ▸ hBS'⟩, hvA⟩
    rw [coneOf_orbitSum hF σ π hρ hS,
        coneOf_orbitSum hF σ π hρ hS',
        coneOf_orbitSum hF σ π hρ hSS',
        hbiUnion_inter,
        ← hF.2.2.2.1 _ hcΦ _ hc'Φ]
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ⟨⟨h1, h3⟩, h2⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3, h2⟩⟩
  · intro x hx
    obtain ⟨hxE, hx_fix⟩ := mem_fixIn_iff.mp hx
    obtain ⟨c, hcΦ, l, hl_nonneg, hx_eq⟩ := hF.2.2.2.2 x hxE
    let c0 : Finset ι := c.filter (fun a => 0 < l a)
    have hc0_sub : c0 ⊆ c := Finset.filter_subset _ c
    have hc0Φ : c0 ∈ Φ := hF.1.2 c hcΦ c0 hc0_sub
    have hx_c0 : x = ∑ a ∈ c0, l a • ρ a := by
      rw [hx_eq]
      refine (Finset.sum_subset hc0_sub fun a hac hanc0 => ?_).symm
      have hl0 : l a = 0 := by
        refine le_antisymm (not_lt.mp fun hpos => ?_) (hl_nonneg a hac)
        exact hanc0 (Finset.mem_filter.mpr ⟨hac, hpos⟩)
      rw [hl0, zero_smul]
    have hx_cone_c0 : x ∈ coneOf ρ c0 :=
      ⟨l, fun a ha => le_of_lt (Finset.mem_filter.mp ha).2, hx_c0⟩
    let c1 : Finset ι := c0.image π
    have hc1Φ : c1 ∈ Φ := hΦ c0 hc0Φ
    have hx_cone_c1 : x ∈ coneOf ρ c1 := by
      refine ⟨fun b => l (π.symm b), ?_, ?_⟩
      · intro b hb
        obtain ⟨a, ha_c0, rfl⟩ := Finset.mem_image.mp hb
        dsimp only
        rw [π.symm_apply_apply]
        exact le_of_lt (Finset.mem_filter.mp ha_c0).2
      · rw [← hx_fix, hx_c0, map_sum]
        have h1 : ∑ a ∈ c0, σ (l a • ρ a) = ∑ a ∈ c0, l (π.symm (π a)) • ρ (π a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [map_smul, ← hρ c0 hc0Φ a ha, π.symm_apply_apply]
        have himg : ∑ b ∈ c0.image π, l (π.symm b) • ρ b =
            ∑ a ∈ c0, l (π.symm (π a)) • ρ (π a) :=
          Finset.sum_image π.injective.injOn
        rw [h1, ← himg]
    have hx_inter : x ∈ coneOf ρ (c0 ∩ c1) := by
      rw [← hF.2.2.2.1 c0 hc0Φ c1 hc1Φ]
      exact ⟨hx_cone_c0, hx_cone_c1⟩
    obtain ⟨m, -, hx_m⟩ := hx_inter
    let m' : ι → ℝ := fun a => if a ∈ c0 ∩ c1 then m a else 0
    have hx_m' : x = ∑ a ∈ c0, m' a • ρ a := by
      rw [hx_m]
      have hsub : ∑ a ∈ c0 ∩ c1, m' a • ρ a = ∑ a ∈ c0, m' a • ρ a := by
        refine Finset.sum_subset Finset.inter_subset_left fun a _ hni => ?_
        dsimp only [m']
        split_ifs
        exact zero_smul ℝ (ρ a)
      rw [← hsub]
      refine Finset.sum_congr rfl fun a ha => ?_
      dsimp only [m']
      split_ifs
      rfl
    have hc0_sub_c1 : c0 ⊆ c1 := by
      intro a ha_c0
      have hl_eq : l a = m' a :=
        cone_eq_of_sum_eq hF hc0Φ (hx_c0.symm.trans hx_m') ha_c0
      have hpos : 0 < l a := (Finset.mem_filter.mp ha_c0).2
      dsimp only [m'] at hl_eq
      split_ifs at hl_eq with hi
      · exact (Finset.mem_inter.mp hi).2
      · exfalso
        exact (ne_of_gt hpos) hl_eq
    have hc0_inv : c0.image π = c0 :=
      (Finset.eq_of_subset_of_card_le hc0_sub_c1
        (Finset.card_image_of_injective c0 π.injective).le).symm
    have hc0_filt : c0 ∈ Φ.filter (fun s => s.image π = s) :=
      Finset.mem_filter.mpr ⟨hc0Φ, hc0_inv⟩
    rw [← (F16.orbitC_faces Φ π hF.1).1] at hc0_filt
    obtain ⟨S0, hS0_mem, hS0_union⟩ := Finset.mem_image.mp hc0_filt
    refine ⟨S0, hS0_mem, ?_⟩
    rw [coneOf_orbitSum hF σ π hρ hS0_mem, hS0_union]
    exact ⟨hx_cone_c0, hx_fix⟩

end Trace

end HXT22
