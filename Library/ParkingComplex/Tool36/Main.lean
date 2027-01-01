/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Main
public import Mathlib

@[expose] public section

/-!
# A local certificate for a complete simplicial fan: each point is covered

HAND PROOF. A certificate `FanCert` for a complex with rays in a space E contains these data: each facet has dim E linearly independent rays in E;
each ridge of a facet is in exactly one other facet; a functional has the two facets on opposite sides of the wall; and one generic point p is in
exactly one facet cone. The file proves that then each generic point is in exactly one facet cone (`existsUnique_cone`) and each point of E is in at
least one (`exists_cone`).
For two generic points u and v the number of facet cones that contain them is the same (`ncard_cones_eq`). Choose a point z that is outside a finite
number of proper subspaces (`good_point`, `avoid_linear`), such that on the segments from u to z and from v to z at most one coordinate of a cone is
zero at a time (`line_one_zero`). Count each facet cone with weight 2 when the point is inside, 1 when it is on the boundary, and 0 when it is
outside. Along a segment the weight of a cone changes only at a wall (`weight_stable`). At a wall the facets with this zero coordinate come in pairs
(`boundary_partner`), the wall functional gives opposite signs to the coordinates of the two partners (`wall_functional`, `wall_weight_pair`,
`signWeight_opposite`), and the sum of the two weights does not change (`paired_sum`). So the weighted count is constant on the segment
(`weighted_line`), and at a generic point it is twice the number of the cones (`weighted_generic`).
Compare with p: the number is 1 at each generic point. An arbitrary point is a limit of generic points (`generic_positive`), and a finite union of
closed cones is closed. Thus it is in a facet cone.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT36

open F1

section Defs

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

/-- The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations. `coneOf ρ ∅ = {0}`. -/
def coneOf (ρ : ι → U) (c : Finset ι) : Set U :=
  {x | ∃ l : ι → ℝ, (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}

structure FanCert (E : Submodule ℝ U) (ρ : ι → U) (Φ : Finset (Finset ι)) where
  complex   : IsComplex Φ
  card_eq   : ∀ c ∈ facets Φ, c.card = Module.finrank ℝ E
  indep     : ∀ c ∈ facets Φ, LinearIndependent ℝ (fun a : c => ρ (a : ι))
  mem       : ∀ c ∈ facets Φ, ∀ a ∈ c, ρ a ∈ E
  closed    : ∀ c ∈ facets Φ, ∀ a ∈ c, ∃! c', c' ∈ facets Φ ∧ c' ≠ c ∧ c.erase a ⊆ c'
  sep       : ∀ c ∈ facets Φ, ∀ a ∈ c, ∀ c' ∈ facets Φ, c' ≠ c → c.erase a ⊆ c' →
                ∃ ℓ : U →ₗ[ℝ] ℝ, ℓ (ρ a) = 1 ∧ (∀ b ∈ c.erase a, ℓ (ρ b) = 0) ∧ ∀ b ∈ c', b ∉ c → ℓ (ρ b) < 0
  p         : U
  p_mem     : p ∈ E
  p_generic : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → p ∉ coneOf ρ s
  cover     : ∃! c, c ∈ facets Φ ∧ p ∈ coneOf ρ c

end Defs

section Cert

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

noncomputable def facetBasis {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ) :
    Module.Basis c ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank' (fun a : c => (⟨ρ a, hC.mem c hc a a.property⟩ : E))
    (LinearIndependent.of_comp E.subtype (hC.indep c hc)) (by simpa only [Fintype.card_coe] using hC.card_eq c hc)

lemma facetBasis_val {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ) (a : c) :
    ((facetBasis hC c hc a : E) : U) = ρ a := by
  simp only [facetBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

noncomputable def coord {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ) (a : ι) :
    E →ₗ[ℝ] ℝ :=
  if ha : a ∈ c then (facetBasis hC c hc).coord ⟨a, ha⟩ else 0

lemma coord_out {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ)
    {a : ι} (ha : a ∉ c) : coord hC c hc a = 0 := by simp only [coord, dif_neg ha]

lemma coord_sum {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ) (x : E) :
    (x : U) = ∑ a ∈ c, coord hC c hc a x • ρ a := by
  have h := congrArg E.subtype ((facetBasis hC c hc).sum_repr x)
  simp only [map_sum, map_smul, Submodule.subtype_apply, facetBasis_val] at h
  have hh : ∀ a : c, coord hC c hc a x = (facetBasis hC c hc).repr x a := by
    intro a
    simp only [coord, dif_pos a.property, Module.Basis.coord_apply]
  calc
    (x : U) = ∑ a : c, (facetBasis hC c hc).repr x a • ρ a := h.symm
    _ = ∑ a : c, coord hC c hc a x • ρ a :=
      Finset.sum_congr rfl (fun a _ => by rw [hh a])
    _ = _ := Finset.sum_coe_sort c (fun a => coord hC c hc a x • ρ a)

lemma coord_unique {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ)
    (x : E) (l : ι → ℝ) (hl : ∀ a, a ∉ c → l a = 0)
    (he : (x : U) = ∑ a ∈ c, l a • ρ a) : l = fun a => coord hC c hc a x := by
  have hh := linearIndepOn_finset_iffₛ.mp (hC.indep c hc) l (fun a => coord hC c hc a x)
    (he.symm.trans (coord_sum hC c hc x))
  funext a
  by_cases ha : a ∈ c
  · exact hh a ha
  · simp only [hl a ha, coord_out hC c hc ha, LinearMap.zero_apply]

def cutCoeff (c : Finset ι) (l : ι → ℝ) (a : ι) : ℝ := if a ∈ c then l a else 0

lemma sum_cut_subset (ρ : ι → U) {d c : Finset ι} (hdc : d ⊆ c) (l : ι → ℝ) :
    ∑ a ∈ c, cutCoeff d l a • ρ a = ∑ a ∈ d, l a • ρ a := by
  calc
    _ = ∑ a ∈ d, cutCoeff d l a • ρ a :=
      (Finset.sum_subset hdc (by intro a ha hn; simp [cutCoeff, hn])).symm
    _ = _ := Finset.sum_congr rfl (by intro a ha; simp [cutCoeff, ha])

lemma coord_ray {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ)
    {a b : ι} (ha : a ∈ c) (hb : b ∈ c) :
    coord hC c hc a ⟨ρ b, hC.mem c hc b hb⟩ = if a = b then 1 else 0 := by
  rw [coord, dif_pos ha]
  have he : (⟨ρ b, hC.mem c hc b hb⟩ : E) = facetBasis hC c hc ⟨b, hb⟩ :=
    Subtype.ext (facetBasis_val hC c hc ⟨b, hb⟩).symm
  rw [he]
  simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Subtype.mk.injEq, eq_comm]

lemma cone_coord_iff {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ) (x : E) :
    (x : U) ∈ coneOf ρ c ↔ ∀ a ∈ c, 0 ≤ coord hC c hc a x := by
  constructor
  · rintro ⟨l, hl, he⟩
    have hh := linearIndepOn_finset_iffₛ.mp (hC.indep c hc) l (fun a => coord hC c hc a x)
      (he.symm.trans (coord_sum hC c hc x))
    intro a ha
    rw [← hh a ha]
    exact hl a ha
  · intro h
    exact ⟨fun a => coord hC c hc a x, h, coord_sum hC c hc x⟩

lemma coord_of_subcone {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ)
    (x : E) {s : Finset ι} (hs : s ⊆ c) (hx : (x : U) ∈ coneOf ρ s) {a : ι} (ha : a ∉ s) :
    coord hC c hc a x = 0 := by
  obtain ⟨l, hl, he⟩ := hx
  have hu := coord_unique hC c hc x (cutCoeff s l)
    (by intro b hb; have hb' : b ∉ s := fun h => hb (hs h); simp [cutCoeff, hb'])
    (he.trans (sum_cut_subset ρ hs l).symm)
  have hv := congrFun hu a
  simpa only [cutCoeff, if_neg ha] using hv.symm

lemma cone_erase_of_zero {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ)
    (x : E) {a : ι} (ha : a ∈ c) (hx : (x : U) ∈ coneOf ρ c) (hz : coord hC c hc a x = 0) :
    (x : U) ∈ coneOf ρ (c.erase a) := by
  refine ⟨fun b => coord hC c hc b x, fun b hb => (cone_coord_iff hC c hc x).mp hx b (Finset.mem_of_mem_erase hb), ?_⟩
  have he := Finset.sum_erase_add c (fun b => coord hC c hc b x • ρ b) ha
  rw [hz, zero_smul, add_zero] at he
  exact (coord_sum hC c hc x).trans he.symm

lemma generic_positive {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (c : Finset ι) (hc : c ∈ facets Φ)
    (x : E) (hxg : ∀ d ∈ facets Φ, ∀ s, s ⊂ d → (x : U) ∉ coneOf ρ s)
    (hx : (x : U) ∈ coneOf ρ c) : ∀ a ∈ c, 0 < coord hC c hc a x := by
  intro a ha
  have hnonneg := (cone_coord_iff hC c hc x).mp hx a ha
  have hne : coord hC c hc a x ≠ 0 := fun hz =>
    hxg c hc _ (Finset.erase_ssubset ha) (cone_erase_of_zero hC c hc x ha hx hz)
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

lemma strong_generic {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E)
    (hx : ∀ c hc, ∀ a ∈ c, coord hC c hc a x ≠ 0) :
    ∀ c ∈ facets Φ, ∀ s, s ⊂ c → (x : U) ∉ coneOf ρ s := by
  intro c hc s hs hxs
  obtain ⟨a, ha, has⟩ := Finset.exists_of_ssubset hs
  exact hx c hc a ha (coord_of_subcone hC c hc x (le_of_lt hs) hxs has)

lemma partner_extra {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ)
    {c c' : Finset ι} (hc : c ∈ facets Φ) (hc' : c' ∈ facets Φ) {a : ι} (ha : a ∈ c)
    (hne : c' ≠ c) (hsub : c.erase a ⊆ c') : ∃ b, b ∉ c ∧ c' = insert b (c.erase a) := by
  have hcard : (c' \ c.erase a).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 := Finset.card_erase_of_mem ha
    have h3 := (hC.card_eq c hc).trans (hC.card_eq c' hc').symm
    have hpos := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hbnot : b ∉ c.erase a := (Finset.mem_sdiff.mp (hb.symm ▸ Finset.mem_singleton_self b)).2
  have he : c' = insert b (c.erase a) := by
    have h := Finset.sdiff_union_of_subset hsub
    simpa only [hb, Finset.singleton_union] using h.symm
  refine ⟨b, ?_, he⟩
  intro hbc
  have hba : b = a := by
    by_contra h
    exact hbnot (Finset.mem_erase.mpr ⟨h, hbc⟩)
  exact hne (by rw [he, hba, Finset.insert_erase ha])

lemma functional_coord {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ)
    (c : Finset ι) (hc : c ∈ facets Φ) {a : ι} (ha : a ∈ c) (l : U →ₗ[ℝ] ℝ)
    (hl : ∀ b ∈ c.erase a, l (ρ b) = 0) (x : E) : l x = l (ρ a) * coord hC c hc a x := by
  rw [coord_sum hC c hc x, map_sum]
  rw [Finset.sum_eq_single a]
  · rw [map_smul, smul_eq_mul, mul_comm]
  · intro b hb hba
    rw [map_smul, hl b (Finset.mem_erase.mpr ⟨hba, hb⟩), smul_zero]
  · exact fun h => False.elim (h ha)

lemma wall_functional {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ)
    {c c' : Finset ι} (hc : c ∈ facets Φ) (hc' : c' ∈ facets Φ)
    {a b : ι} (ha : a ∈ c) (hb : b ∉ c) (he : c' = insert b (c.erase a)) :
    ∃ μ : ℝ, μ < 0 ∧ ∀ x : E, coord hC c hc a x = μ * coord hC c' hc' b x := by
  have hne : c' ≠ c := fun h => hb (h ▸ (he.symm ▸ Finset.mem_insert_self b _))
  have hsub : c.erase a ⊆ c' := by rw [he]; exact Finset.subset_insert _ _
  obtain ⟨l, hla, hl0, hlneg⟩ := hC.sep c hc a ha c' hc' hne hsub
  have hbc' : b ∈ c' := by rw [he]; exact Finset.mem_insert_self _ _
  refine ⟨l (ρ b), hlneg b hbc' hb, ?_⟩
  intro x
  have h1 := functional_coord hC c hc ha l hl0 x
  rw [hla, one_mul] at h1
  rw [← h1]
  apply functional_coord hC c' hc' hbc' l
  intro i hi
  have hi' : i ∈ c.erase a := by
    rw [he] at hi
    exact (Finset.mem_insert.mp (Finset.mem_of_mem_erase hi)).resolve_left (Finset.ne_of_mem_erase hi)
  exact hl0 i hi'

lemma wall_other_coord {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ)
    {c c' : Finset ι} (hc : c ∈ facets Φ) (hc' : c' ∈ facets Φ)
    {a b : ι} (ha : a ∈ c) (he : c' = insert b (c.erase a)) (x : E)
    (hz : coord hC c hc a x = 0) {i : ι} (hi : i ∈ c.erase a) :
    coord hC c' hc' i x = coord hC c hc i x := by
  have hsub : c.erase a ⊆ c' := by rw [he]; exact Finset.subset_insert _ _
  have hsum : (x : U) = ∑ j ∈ c.erase a, coord hC c hc j x • ρ j := by
    have h := Finset.sum_erase_add c (fun j => coord hC c hc j x • ρ j) ha
    rw [hz, zero_smul, add_zero] at h
    exact (coord_sum hC c hc x).trans h.symm
  have hu := coord_unique hC c' hc' x (cutCoeff (c.erase a) (fun j => coord hC c hc j x))
    (by intro j hj; have hn : j ∉ c.erase a := fun h => hj (hsub h); simp [cutCoeff, hn])
    (hsum.trans (sum_cut_subset ρ hsub _).symm)
  have h := congrFun hu i
  simpa only [cutCoeff, if_pos hi] using h.symm

lemma avoid_linear {V : Type*} [AddCommGroup V] [Module ℝ V] (F : Finset (V →ₗ[ℝ] ℝ)) :
    ∃ z : V, ∀ l ∈ F, l ≠ 0 → l z ≠ 0 := by
  classical
  let S := (F.erase 0).image LinearMap.ker
  have ht : (⊤ : Submodule ℝ V) ∉ S := by
    rintro h
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hl).1 (LinearMap.ker_eq_top.mp he)
  have hne := Subspace.biUnion_ne_univ_of_top_notMem ht
  have hex : ∃ z : V, z ∉ ⋃ p ∈ S, (p : Set V) := by
    by_contra h
    push_neg at h
    exact hne (Set.eq_univ_of_forall h)
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, ?_⟩
  intro l hl h0 he
  apply hz
  exact Set.mem_iUnion.mpr ⟨LinearMap.ker l, Set.mem_iUnion.mpr
    ⟨Finset.mem_image.mpr ⟨l, Finset.mem_erase.mpr ⟨h0, hl⟩, rfl⟩, he⟩⟩

lemma good_point {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (us : Finset E) :
    ∃ z : E, (∀ c hc, ∀ a ∈ c, coord hC c hc a z ≠ 0) ∧
      ∀ u ∈ us, ∀ c hc, ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
        (coord hC c hc a u ≠ 0 ∨ coord hC c hc b u ≠ 0) →
        coord hC c hc a u * coord hC c hc b z - coord hC c hc b u * coord hC c hc a z ≠ 0 := by
  classical
  let C := (facets Φ)
  let D (u : E) (c : C) (a b : ι) : E →ₗ[ℝ] ℝ :=
    coord hC c c.property a u • coord hC c c.property b -
      coord hC c c.property b u • coord hC c c.property a
  let F0 : Finset (E →ₗ[ℝ] ℝ) := Finset.univ.biUnion fun c : C => c.val.image (coord hC c c.property)
  let FD : Finset (E →ₗ[ℝ] ℝ) := us.biUnion fun u =>
    Finset.univ.biUnion fun c : C => (c.val.product c.val).image fun ab => D u c ab.1 ab.2
  obtain ⟨z, hz⟩ := avoid_linear (F0 ∪ FD)
  refine ⟨z, ?_, ?_⟩
  · intro c hc a ha
    apply hz _ (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
      ⟨⟨c, hc⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩)))
    intro he
    have h := coord_ray hC c hc ha ha
    rw [he, LinearMap.zero_apply, if_pos rfl] at h
    norm_num at h
  · intro u hu c hc a ha b hb hab hnon
    have hD : D u ⟨c, hc⟩ a b ≠ 0 := by
      intro he
      have h1 := congrArg (fun l : E →ₗ[ℝ] ℝ => l ⟨ρ a, hC.mem c hc a ha⟩) he
      have h2 := congrArg (fun l : E →ₗ[ℝ] ℝ => l ⟨ρ b, hC.mem c hc b hb⟩) he
      simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        coord_ray hC c hc ha ha, coord_ray hC c hc hb ha, coord_ray hC c hc ha hb,
        coord_ray hC c hc hb hb, if_pos rfl, if_neg hab, if_neg hab.symm,
        ite_true, mul_zero, mul_one, zero_sub, sub_zero, LinearMap.zero_apply] at h1 h2
      exact hnon.elim (fun h => h h2) (fun h => h (neg_eq_zero.mp h1))
    have hmem : D u ⟨c, hc⟩ a b ∈ F0 ∪ FD := Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_biUnion.mpr ⟨⟨c, hc⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩⟩))
    exact hz _ hmem hD

lemma line_one_zero {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (u z : E)
    (hug : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → (u : U) ∉ coneOf ρ s)
    (hzg : ∀ c hc, ∀ a ∈ c, coord hC c hc a z ≠ 0)
    (hdet : ∀ c hc, ∀ a ∈ c, ∀ b ∈ c, a ≠ b →
      (coord hC c hc a u ≠ 0 ∨ coord hC c hc b u ≠ 0) →
      coord hC c hc a u * coord hC c hc b z - coord hC c hc b u * coord hC c hc a z ≠ 0)
    (t : ℝ) (c : Finset ι) (hc : c ∈ facets Φ)
    (hx : ((u + t • (z - u) : E) : U) ∈ coneOf ρ c) {a b : ι} (ha : a ∈ c) (hb : b ∈ c)
    (hza : coord hC c hc a (u + t • (z - u)) = 0)
    (hzb : coord hC c hc b (u + t • (z - u)) = 0) : a = b := by
  by_contra hab
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul, add_zero] at hx hza
    exact ne_of_gt (generic_positive hC c hc u hug hx a ha) hza
  · simp only [map_add, map_smul, map_sub, smul_eq_mul] at hza hzb
    have hnon : coord hC c hc a u ≠ 0 ∨ coord hC c hc b u ≠ 0 := by
      by_contra h
      push_neg at h
      rw [h.1, zero_add, sub_zero] at hza
      exact (mul_ne_zero ht (hzg c hc a ha)) hza
    apply mul_ne_zero ht (hdet c hc a ha b hb hab hnon)
    linear_combination coord hC c hc a u * hzb - coord hC c hc b u * hza

noncomputable def boundarySet {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E) : Finset (facets Φ) :=
  Finset.univ.filter fun c => (∀ a ∈ c.val, 0 ≤ coord hC c c.property a x) ∧
    ∃ a ∈ c.val, coord hC c c.property a x = 0

def WallRel {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E) (c d : facets Φ) : Prop :=
  c ≠ d ∧ ∃ a ∈ c.val, ∃ b ∈ d.val, coord hC c c.property a x = 0 ∧
    coord hC d d.property b x = 0 ∧ c.val.erase a = d.val.erase b

lemma wallRel_symm {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E) {c d : facets Φ}
    (h : WallRel hC x c d) : WallRel hC x d c := by
  obtain ⟨hne, a, ha, b, hb, hza, hzb, he⟩ := h
  exact ⟨hne.symm, b, hb, a, ha, hzb, hza, he.symm⟩

lemma boundary_partner {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E)
    (hone : ∀ c hc, (x : U) ∈ coneOf ρ c → ∀ a ∈ c, ∀ b ∈ c,
      coord hC c hc a x = 0 → coord hC c hc b x = 0 → a = b)
    (c : facets Φ) (hc : c ∈ boundarySet hC x) :
    ∃! d : facets Φ, d ∈ boundarySet hC x ∧ WallRel hC x c d := by
  classical
  obtain ⟨hpos, a, ha, hza⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨d, ⟨hd, hne, hsub⟩, hunique⟩ := hC.closed c c.property a ha
  obtain ⟨b, hb, he⟩ := partner_extra hC c.property hd ha hne hsub
  have hbd : b ∈ d := by rw [he]; exact Finset.mem_insert_self _ _
  obtain ⟨μ, hμ, hμrel⟩ := wall_functional hC c.property hd ha hb he
  have hzb : coord hC d hd b x = 0 := by
    have h := hμrel x
    rw [hza] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_lt hμ)
  have hdpos : ∀ i ∈ d, 0 ≤ coord hC d hd i x := by
    intro i hi
    rw [he] at hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [hzb]
    · rw [wall_other_coord hC c.property hd ha he x hza hi]
      exact hpos i (Finset.mem_of_mem_erase hi)
  have herase : d.erase b = c.val.erase a := by
    rw [he]
    exact Finset.erase_insert (fun h => hb (Finset.mem_of_mem_erase h))
  refine ⟨⟨d, hd⟩, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdpos, b, hbd, hzb⟩,
    ⟨fun h => hne (congrArg Subtype.val h).symm, a, ha, b, hbd, hza, hzb, herase.symm⟩⟩, ?_⟩
  intro d' hd'
  obtain ⟨hne', a', ha', b', hb', hza', hzb', he'⟩ := hd'.2
  have haa : a' = a := hone c c.property ((cone_coord_iff hC c c.property x).mpr hpos)
    a' ha' a ha hza' hza
  apply Subtype.ext
  apply hunique d'.val
  refine ⟨d'.property, ?_, ?_⟩
  · intro h
    exact hne' (Subtype.ext h.symm)
  · rw [haa] at he'
    rw [he']
    exact Finset.erase_subset _ _

noncomputable def signWeight (r : ℝ) : ℕ := if 0 < r then 2 else if r = 0 then 1 else 0

noncomputable def facetWeight (c : Finset ι) (r : ι → ℝ) : ℕ :=
  if ∀ a ∈ c, 0 < r a then 2 else if ∀ a ∈ c, 0 ≤ r a then 1 else 0

lemma weight_at_wall (c : Finset ι) (r : ι → ℝ) {a : ι} (ha : a ∈ c)
    (h : ∀ i ∈ c, i ≠ a → 0 < r i) : facetWeight c r = signWeight (r a) := by
  classical
  by_cases hp : 0 < r a
  · have hall : ∀ i ∈ c, 0 < r i := by
      intro i hi
      by_cases he : i = a
      · simpa only [he] using hp
      · exact h i hi he
    simp only [facetWeight, signWeight, if_pos hall, if_pos hp]
  · have hnot : ¬ ∀ i ∈ c, 0 < r i := fun hh => hp (hh a ha)
    by_cases hz : r a = 0
    · have hall : ∀ i ∈ c, 0 ≤ r i := by
        intro i hi
        by_cases he : i = a
        · simp only [he, hz, le_refl]
        · exact (h i hi he).le
      simp only [facetWeight, signWeight, if_neg hnot, if_pos hall, if_neg hp, if_pos hz]
    · have hnot' : ¬ ∀ i ∈ c, 0 ≤ r i := fun hh => hz (le_antisymm (le_of_not_gt hp) (hh a ha))
      simp only [facetWeight, signWeight, if_neg hnot, if_neg hnot', if_neg hp, if_neg hz]

lemma signWeight_opposite {μ r q : ℝ} (hμ : μ < 0) (he : r = μ * q) :
    signWeight r + signWeight q = 2 := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have hr : 0 < r := by rw [he]; exact mul_pos_of_neg_of_neg hμ hq
    simp only [signWeight, if_pos hr, if_neg (not_lt_of_ge hq.le), if_neg (ne_of_lt hq), add_zero]
  · rw [hq, mul_zero] at he
    simp only [signWeight, he, hq, lt_self_iff_false, if_false, if_true]
  · have hr : r < 0 := by rw [he]; exact mul_neg_of_neg_of_pos hμ hq
    simp only [signWeight, if_neg (not_lt_of_ge hr.le), if_neg (ne_of_lt hr), if_pos hq, zero_add]

lemma paired_sum {X : Type*} [DecidableEq X] (s : Finset X) (f : X → ℕ) (j : X → X)
    (hj : ∀ x ∈ s, j x ∈ s) (hjj : ∀ x ∈ s, j (j x) = x)
    (hp : ∀ x ∈ s, f x + f (j x) = 2) : ∑ x ∈ s, f x = s.card := by
  have hsum : ∑ x ∈ s, f (j x) = ∑ x ∈ s, f x := by
    apply Finset.sum_bij (fun x _ => j x) hj
    · intro x hx y hy he
      have h := congrArg j he
      simpa only [hjj x hx, hjj y hy] using h
    · intro y hy
      exact ⟨j y, hj y hy, hjj y hy⟩
    · intro x hx
      rfl
  have h : (∑ x ∈ s, f x) + ∑ x ∈ s, f (j x) = 2 * s.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ x ∈ s, 2 := Finset.sum_congr rfl hp
      _ = _ := by simp [mul_comm]
  omega

lemma weight_stable (c : Finset ι) (r q : ι → ℝ)
    (hsign : ∀ a ∈ c, (0 < r a → 0 < q a) ∧ (r a < 0 → q a < 0))
    (hb : ¬ ((∀ a ∈ c, 0 ≤ r a) ∧ ∃ a ∈ c, r a = 0)) : facetWeight c q = facetWeight c r := by
  classical
  by_cases hn : ∀ a ∈ c, 0 ≤ r a
  · have hp : ∀ a ∈ c, 0 < r a := by
      intro a ha
      exact lt_of_le_of_ne (hn a ha) (fun he => hb ⟨hn, a, ha, he.symm⟩)
    have hq : ∀ a ∈ c, 0 < q a := fun a ha => (hsign a ha).1 (hp a ha)
    simp only [facetWeight, if_pos hp, if_pos hq]
  · obtain ⟨a, hna⟩ := not_forall.mp hn
    obtain ⟨ha, hneg⟩ := not_imp.mp hna
    have hr : r a < 0 := lt_of_not_ge hneg
    have hq : q a < 0 := (hsign a ha).2 hr
    have hnp : ¬ ∀ a ∈ c, 0 < r a := fun h => hn (fun a ha => (h a ha).le)
    have hnq : ¬ ∀ a ∈ c, 0 ≤ q a := fun h => not_le_of_gt hq (h a ha)
    have hpq : ¬ ∀ a ∈ c, 0 < q a := fun h => hnq (fun a ha => (h a ha).le)
    simp only [facetWeight, if_neg hn, if_neg hnp, if_neg hnq, if_neg hpq]

lemma wall_weight_pair {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x y : E)
    (hone : ∀ c hc, (x : U) ∈ coneOf ρ c → ∀ a ∈ c, ∀ b ∈ c,
      coord hC c hc a x = 0 → coord hC c hc b x = 0 → a = b)
    {c d : facets Φ} (hc : c ∈ boundarySet hC x) (hd : d ∈ boundarySet hC x)
    (hrel : WallRel hC x c d)
    (hsign : ∀ c : facets Φ, ∀ a ∈ c.val, 0 < coord hC c c.property a x → 0 < coord hC c c.property a y) :
    facetWeight c.val (fun a => coord hC c c.property a y) +
      facetWeight d.val (fun a => coord hC d d.property a y) = 2 := by
  classical
  obtain ⟨hne, a, ha, b, hb, hza, hzb, herase⟩ := hrel
  have hcp := (Finset.mem_filter.mp hc).2.1
  have hdp := (Finset.mem_filter.mp hd).2.1
  have hpos (q : facets Φ) (hq : ∀ i ∈ q.val, 0 ≤ coord hC q q.property i x)
      (j : ι) (hj : j ∈ q.val) (hz : coord hC q q.property j x = 0) :
      ∀ i ∈ q.val, i ≠ j → 0 < coord hC q q.property i y := by
    intro i hi hij
    apply hsign q i hi
    apply lt_of_le_of_ne (hq i hi)
    intro he
    exact hij (hone q q.property ((cone_coord_iff hC q q.property x).mpr hq) i hi j hj he.symm hz)
  rw [weight_at_wall c.val _ ha (hpos c hcp a ha hza), weight_at_wall d.val _ hb (hpos d hdp b hb hzb)]
  have he : d.val = insert b (c.val.erase a) := by rw [herase, Finset.insert_erase hb]
  have hbnot : b ∉ c.val := by
    intro hbc
    have hba : b = a := by
      by_contra hba
      have hber := Finset.mem_erase.mpr ⟨hba, hbc⟩
      rw [herase] at hber
      exact Finset.notMem_erase b d.val hber
    have hdc : d.val = c.val := by rw [he, hba, Finset.insert_erase ha]
    exact hne (Subtype.ext hdc.symm)
  obtain ⟨μ, hμ, hμrel⟩ := wall_functional hC c.property d.property ha hbnot he
  exact signWeight_opposite hμ (hμrel y)

noncomputable def weightedCount {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E) : ℕ :=
  ∑ c : facets Φ, facetWeight c.val (fun a => coord hC c c.property a x)

open scoped Topology in
lemma weighted_line {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (u z : E)
    (hone : ∀ t : ℝ, ∀ c hc, ((u + t • (z - u) : E) : U) ∈ coneOf ρ c → ∀ a ∈ c, ∀ b ∈ c,
      coord hC c hc a (u + t • (z - u)) = 0 → coord hC c hc b (u + t • (z - u)) = 0 → a = b) :
    weightedCount hC u = weightedCount hC z := by
  classical
  let line (t : ℝ) : E := u + t • (z - u)
  let f (t : ℝ) (c : facets Φ) := facetWeight c.val (fun a => coord hC c c.property a (line t))
  have hloc : IsLocallyConstant (fun t : ℝ => weightedCount hC (line t)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t0
    let B := boundarySet hC (line t0)
    let j (c : facets Φ) : facets Φ := if hc : c ∈ B then
      Classical.choose (boundary_partner hC (line t0) (hone t0) c hc) else c
    have hj : ∀ c ∈ B, j c ∈ B ∧ WallRel hC (line t0) c (j c) := by
      intro c hc
      dsimp only [j]
      rw [dif_pos hc]
      exact (Classical.choose_spec (boundary_partner hC (line t0) (hone t0) c hc)).1
    have hjj : ∀ c ∈ B, j (j c) = c := by
      intro c hc
      have hjc := (hj c hc).1
      have h := (Classical.choose_spec (boundary_partner hC (line t0) (hone t0) (j c) hjc)).2
        c ⟨hc, wallRel_symm hC (line t0) (hj c hc).2⟩
      simpa only [j, dif_pos hjc] using h.symm
    have hevent : ∀ᶠ t in 𝓝 t0, ∀ c : facets Φ, ∀ a ∈ c.val,
        (0 < coord hC c c.property a (line t0) → 0 < coord hC c c.property a (line t)) ∧
        (coord hC c c.property a (line t0) < 0 → coord hC c c.property a (line t) < 0) := by
      apply Filter.eventually_all.mpr
      intro c
      apply (Filter.eventually_all_finset c.val).mpr
      intro a ha
      have hcont : Continuous (fun t : ℝ => coord hC c c.property a (line t)) := by
        simp only [line, map_add, map_smul, map_sub, smul_eq_mul]
        exact continuous_const.add (continuous_id.mul continuous_const)
      apply Filter.Eventually.and
      · by_cases hp : 0 < coord hC c c.property a (line t0)
        · exact (continuousAt_const.eventually_lt hcont.continuousAt hp).mono (fun t ht _ => ht)
        · exact Filter.Eventually.of_forall (fun t h => False.elim (hp h))
      · by_cases hn : coord hC c c.property a (line t0) < 0
        · exact (hcont.continuousAt.eventually_lt continuousAt_const hn).mono (fun t ht _ => ht)
        · exact Filter.Eventually.of_forall (fun t h => False.elim (hn h))
    filter_upwards [hevent] with t ht
    have hBt : ∑ c ∈ B, f t c = B.card := paired_sum B (f t) j (fun c hc => (hj c hc).1) hjj
      (fun c hc => wall_weight_pair hC (line t0) (line t) (hone t0) hc (hj c hc).1 (hj c hc).2
        (fun c a ha => (ht c a ha).1))
    have hB0 : ∑ c ∈ B, f t0 c = B.card := paired_sum B (f t0) j (fun c hc => (hj c hc).1) hjj
      (fun c hc => wall_weight_pair hC (line t0) (line t0) (hone t0) hc (hj c hc).1 (hj c hc).2
        (fun _ _ _ h => h))
    have hout : ∑ c ∈ Finset.univ \ B, f t c = ∑ c ∈ Finset.univ \ B, f t0 c := by
      apply Finset.sum_congr rfl
      intro c hc
      apply weight_stable c.val _ _ (ht c)
      intro h
      exact (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
    have partition (q : (facets Φ) → ℕ) :
        (∑ c ∈ B, q c) + ∑ c ∈ Finset.univ \ B, q c = ∑ c : facets Φ, q c := by
      have hd : Disjoint B (Finset.univ \ B) := Finset.disjoint_left.mpr
        (fun c hc hc' => (Finset.mem_sdiff.mp hc').2 hc)
      rw [← Finset.sum_union hd, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
    have h1 := partition (f t)
    have h0 := partition (f t0)
    change (∑ c : facets Φ, f t c) = ∑ c : facets Φ, f t0 c
    omega
  have h := hloc.apply_eq_of_isPreconnected (s := Set.univ) isPreconnected_univ
    (x := (0 : ℝ)) (y := (1 : ℝ)) (Set.mem_univ _) (Set.mem_univ _)
  simpa only [line, zero_smul, add_zero, one_smul, add_sub_cancel] using h

lemma weighted_generic {E : Submodule ℝ U} [FiniteDimensional ℝ E]
    {ρ : ι → U} {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (x : E)
    (hxg : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → (x : U) ∉ coneOf ρ s) :
    weightedCount hC x = 2 * {c | c ∈ facets Φ ∧ (x : U) ∈ coneOf ρ c}.ncard := by
  classical
  let A := (facets Φ).filter fun c => (x : U) ∈ coneOf ρ c
  let D := (Finset.univ : Finset (facets Φ)).filter fun c => (x : U) ∈ coneOf ρ c.val
  have hcard : D.card = A.card := by
    apply Finset.card_bij (fun c _ => c.val)
    · intro c hc
      exact Finset.mem_filter.mpr ⟨c.property, (Finset.mem_filter.mp hc).2⟩
    · intro c hc d hd he
      exact Subtype.ext he
    · intro c hc
      exact ⟨⟨c, (Finset.mem_filter.mp hc).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩
  have hset : {c | c ∈ facets Φ ∧ (x : U) ∈ coneOf ρ c} = (A : Set (Finset ι)) := by
    ext c
    exact (Finset.mem_filter (p := fun c => (x : U) ∈ coneOf ρ c)).symm
  have hw : weightedCount hC x = 2 * D.card := by
    unfold weightedCount
    calc
      _ = ∑ c : facets Φ, if (x : U) ∈ coneOf ρ c.val then 2 else 0 := by
        apply Finset.sum_congr rfl
        intro c hc
        by_cases hx : (x : U) ∈ coneOf ρ c.val
        · rw [if_pos hx, facetWeight, if_pos (generic_positive hC c c.property x hxg hx)]
        · have hn : ¬ ∀ a ∈ c.val, 0 ≤ coord hC c c.property a x :=
            fun h => hx ((cone_coord_iff hC c c.property x).mpr h)
          have hp : ¬ ∀ a ∈ c.val, 0 < coord hC c c.property a x := fun h => hn (fun a ha => (h a ha).le)
          rw [if_neg hx, facetWeight, if_neg hp, if_neg hn]
      _ = _ := by simp [Finset.sum_ite, Finset.sum_const, D, mul_comm]
  rw [hw, hcard, hset, Set.ncard_coe_finset]

/-- STEP 1: two generic points (on no boundary of a facet cone) lie in the same number of facet cones. -/
theorem ncard_cones_eq {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ) {x y : U} (hx : x ∈ E) (hy : y ∈ E)
    (hxg : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) (hyg : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → y ∉ coneOf ρ s) :
    {c | c ∈ facets Φ ∧ x ∈ coneOf ρ c}.ncard = {c | c ∈ facets Φ ∧ y ∈ coneOf ρ c}.ncard := by
  classical
  let u : E := ⟨x, hx⟩
  let v : E := ⟨y, hy⟩
  obtain ⟨z, hzg, hdet⟩ := good_point hC {u, v}
  have hu : weightedCount hC u = weightedCount hC z := by
    apply weighted_line hC u z
    intro t c hc hcone a ha b hb hza hzb
    exact line_one_zero hC u z hxg hzg (hdet u (by simp)) t c hc hcone ha hb hza hzb
  have hv : weightedCount hC v = weightedCount hC z := by
    apply weighted_line hC v z
    intro t c hc hcone a ha b hb hza hzb
    exact line_one_zero hC v z hyg hzg (hdet v (by simp)) t c hc hcone ha hb hza hzb
  have he := hu.trans hv.symm
  rw [weighted_generic hC u hxg, weighted_generic hC v hyg] at he
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

/-- STEP 2 (N = 1 AT GENERIC POINTS): every generic point of `E` lies in exactly one facet cone. -/
theorem existsUnique_cone {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ) : ∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) →
      ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c := by
  intro x hx hxg
  have he := ncard_cones_eq hC hx hC.p_mem hxg hC.p_generic
  obtain ⟨d, hd, hdu⟩ := hC.cover
  have hp : {c | c ∈ facets Φ ∧ hC.p ∈ coneOf ρ c} = {d} := by
    ext c
    constructor
    · intro hc
      exact hdu c hc
    · intro hc
      have he : c = d := hc
      subst c
      exact hd
  rw [hp, Set.ncard_singleton] at he
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp he
  refine ⟨c, ?_, ?_⟩
  · change c ∈ {c | c ∈ facets Φ ∧ x ∈ coneOf ρ c}
    rw [hc]
    exact Set.mem_singleton c
  · intro d hd
    change d ∈ {c | c ∈ facets Φ ∧ x ∈ coneOf ρ c} at hd
    rw [hc] at hd
    exact hd

/-- COVER: every point of `E` lies in some facet cone. -/
theorem exists_cone {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ) : ∀ x ∈ E, ∃ c ∈ facets Φ, x ∈ coneOf ρ c := by
  classical
  intro x hx
  let u : E := ⟨x, hx⟩
  obtain ⟨w, hw, _⟩ := good_point hC ∅
  let line (t : ℝ) : E := u + t • w
  let bad : Finset ℝ := Finset.univ.biUnion fun c : facets Φ =>
    c.val.image fun a => -coord hC c c.property a u / coord hC c c.property a w
  have hgeneric (t : ℝ) (ht : t ∉ bad) :
      ∀ c ∈ facets Φ, ∀ s, s ⊂ c → (line t : U) ∉ coneOf ρ s := by
    apply strong_generic hC (line t)
    intro c hc a ha hz
    apply ht
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨c, hc⟩, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ha, ?_⟩⟩
    apply (div_eq_iff (hw c hc a ha)).mpr
    simp only [line, map_add, map_smul, smul_eq_mul] at hz
    linarith
  let C (c : Finset ι) : Set ℝ := {t | (line t : U) ∈ coneOf ρ c}
  let S : Set ℝ := ⋃ c ∈ facets Φ, C c
  have hclosed : IsClosed S := by
    apply isClosed_biUnion_finset
    intro c hc
    have he : C c = ⋂ (a : ι) (_ha : a ∈ c),
        {t : ℝ | 0 ≤ coord hC c hc a (line t)} := by
      ext t
      simp only [C, Set.mem_setOf_eq, Set.mem_iInter]
      exact cone_coord_iff hC c hc (line t)
    rw [he]
    apply isClosed_iInter
    intro a
    apply isClosed_iInter
    intro ha
    apply isClosed_le continuous_const
    simp only [line, map_add, map_smul, smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have hdense : Dense S := by
    apply ((bad.finite_toSet.countable).dense_compl ℝ).mono
    intro t ht
    obtain ⟨c, hc, _⟩ := existsUnique_cone hC (line t) (line t).property (hgeneric t ht)
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc.1, hc.2⟩⟩
  have hzero : (0 : ℝ) ∈ S := by
    rw [← hclosed.closure_eq]
    exact hdense 0
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hzero
  obtain ⟨hcf, hcx⟩ := Set.mem_iUnion.mp hc
  refine ⟨c, hcf, ?_⟩
  simpa only [C, Set.mem_setOf_eq, line, zero_smul, add_zero] using hcx

end Cert

end HXT36
