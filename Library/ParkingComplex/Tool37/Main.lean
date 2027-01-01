/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# From the local certificate to a complete simplicial fan

HAND PROOF. The input is the local certificate of a fan (independent rays in each facet, two facets at each wall on opposite sides of a functional)
and two hypotheses: each generic point is in exactly one facet cone, and the facet cones cover the space. The result is that the complex is a complete
simplicial fan (`isCompleteFan_of_fanCert`).
The step with content is `coeff_unique_facet`: if x is a nonnegative combination of the rays of a facet d1 and also of a facet d2, then the two
coefficient functions agree. Choose directions w1 and w2, with all coordinates positive in d1 and d2 respectively, that avoid a finite number of
hyperplanes (`exists_perturbation`), and take the segment from x + e w1 to x + e w2 for a small e > 0. If e is small, then a coordinate that is zero
somewhere on the segment is zero at x, and at each point of the segment at most one coordinate of a given facet is zero.
Let A be the set of the facets d that contain all rays with a nonzero coefficient in the first combination. The parameters whose points lie in the
cone of a member of A form a closed set that contains 0. It is also open to the right: inside a cone this is clear, and at a wall the dropped ray has
coordinate zero at x, so the facet on the other side of the wall is also in A (`wall_partner`) and contains the next points. So the set is the full
interval. The end point is generic, and it lies in the cone of a member of A and in the cone of d2. By the uniqueness hypothesis d2 is in A. Thus both
combinations use rays of d2 only, and the independence of these rays gives equal coefficients.
Each face lies in a facet, so the same holds for two faces (`global_unique`). Then two cones meet exactly in the cone of the common rays
(`coneOf_inter`), and the covering hypothesis completes the definition of a complete fan.

FIDELITY. This is a support file. It states no printed result of the paper. The uniqueness at generic points and the covering are explicit hypotheses.
-/

namespace HXT37

open F1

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

section Step3

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {ι : Type*} [LinearOrder ι]

private lemma exists_facet_superset {Φ : Finset (Finset ι)} {c : Finset ι} (hc : c ∈ Φ) :
    ∃ d ∈ facets Φ, c ⊆ d := by
  let S : Finset (Finset ι) := Φ.filter (fun t => c ⊆ t)
  have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc, Finset.Subset.rfl⟩
  obtain ⟨d, hdS, hdmax⟩ := Finset.exists_max_image S Finset.card ⟨c, hcS⟩
  obtain ⟨hdΦ, hcd⟩ := Finset.mem_filter.mp hdS
  refine ⟨d, Finset.mem_filter.mpr ⟨hdΦ, fun t htΦ hdt => ?_⟩, hcd⟩
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨htΦ, hcd.trans hdt⟩
  exact Finset.eq_of_subset_of_card_le hdt (hdmax t htS)

private lemma exists_forall_apply_ne_zero {M : Type*} [AddCommGroup M] [Module ℝ M]
    {α : Type*} [Finite α] (f : α → M →ₗ[ℝ] ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ z : M, ∀ i, f i z ≠ 0 := by
  by_contra h
  have hall : ∀ z : M, ∃ i, f i z = 0 := by
    intro z
    by_contra hz
    exact h ⟨z, fun i hiz => hz ⟨i, hiz⟩⟩
  have hcovers : (⋃ i, (LinearMap.ker (f i) : Set M)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z => Set.mem_iUnion.mpr (hall z)
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcovers
  exact hf i (LinearMap.ker_eq_top.mp hi)

private lemma exists_pos_mul_lt_finset {α : Type*} [DecidableEq α] (s : Finset α) (num den : α → ℝ)
    (hden : ∀ i, 0 ≤ den i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, 0 < num i → t * den i < num i := by
  induction s using Finset.induction with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ hi => False.elim (Finset.notMem_empty _ hi)⟩
  | @insert a s ha ih =>
    obtain ⟨t1, ht1, hs1⟩ := ih
    by_cases hna : 0 < num a
    · have hda : 0 ≤ den a := hden a
      have hpos_den : 0 < 2 * (den a + 1) := by linarith
      let t2 : ℝ := num a / (2 * (den a + 1))
      have ht2 : 0 < t2 := div_pos hna hpos_den
      refine ⟨min t1 t2, lt_min ht1 ht2, fun i hi hni => ?_⟩
      rcases Finset.mem_insert.mp hi with hia | his
      · rw [hia]
        have hle : min t1 t2 * den a ≤ t2 * den a :=
          mul_le_mul_of_nonneg_right (min_le_right t1 t2) hda
        have hlt2 : t2 * (2 * (den a + 1)) = num a := div_mul_cancel₀ (num a) (ne_of_gt hpos_den)
        have hlt : t2 * den a < num a := by nlinarith
        linarith
      · have hle : min t1 t2 * den i ≤ t1 * den i :=
          mul_le_mul_of_nonneg_right (min_le_left t1 t2) (hden i)
        linarith [hs1 i his hni]
    · refine ⟨t1, ht1, fun i hi hni => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact False.elim (hna hni)
      · exact hs1 i his hni

private lemma exists_pos_mul_lt_of_pos {α : Type*} [Finite α] (num den : α → ℝ)
    (hden : ∀ i, 0 ≤ den i) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 < num i → t * den i < num i := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨t, ht, hs⟩ := exists_pos_mul_lt_finset (Finset.univ : Finset α) num den hden
  exact ⟨t, ht, fun i hni => hs i (Finset.mem_univ i) hni⟩

private lemma exists_perturbation {M : Type*} [AddCommGroup M] [Module ℝ M]
    {α : Type*} [Finite α] (f : α → M →ₗ[ℝ] ℝ) (hf : ∀ i, f i ≠ 0) (u : M) :
    ∃ w : M, (∀ i, f i w ≠ 0) ∧ (∀ i, 0 < f i u → 0 < f i w) := by
  obtain ⟨z, hz⟩ := exists_forall_apply_ne_zero f hf
  obtain ⟨t, ht, hbound⟩ := exists_pos_mul_lt_of_pos
    (fun i => |f i u|) (fun i => |f i z|) (fun i => abs_nonneg _)
  refine ⟨u + t • z, ?_, ?_⟩
  · intro i
    rw [map_add, map_smul, smul_eq_mul]
    by_cases h0 : f i u = 0
    · rw [h0, zero_add]
      exact mul_ne_zero (ne_of_gt ht) (hz i)
    · have hlt : t * |f i z| < |f i u| := hbound i (abs_pos.mpr h0)
      intro heq
      have hneg : f i u = -(t * f i z) := eq_neg_of_add_eq_zero_left heq
      have habs : |f i u| = t * |f i z| := by
        rw [hneg, abs_neg, abs_mul, abs_of_pos ht]
      linarith
  · intro i hpos
    rw [map_add, map_smul, smul_eq_mul]
    have hlt : t * |f i z| < |f i u| := hbound i (abs_pos.mpr (ne_of_gt hpos))
    rw [abs_of_pos hpos] at hlt
    have hge : -|f i z| ≤ f i z := neg_abs_le (f i z)
    have hmul : -(t * |f i z|) ≤ t * f i z := by nlinarith
    linarith

private lemma indep_in_E {E : Submodule ℝ U} {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ) {c : Finset ι} (hc : c ∈ facets Φ) :
    LinearIndependent ℝ (fun a : ↥c => (⟨ρ a.1, hC.mem c hc a.1 a.2⟩ : E)) :=
  LinearIndependent.of_comp E.subtype (hC.indep c hc)

private noncomputable def bFacet {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) : Module.Basis ↥c ℝ E :=
  have hc_ne : c.Nonempty := Finset.card_pos.mp (by rw [hC.card_eq c hc]; exact hn)
  have : Nonempty ↥c := ⟨⟨hc_ne.choose, hc_ne.choose_spec⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (indep_in_E hC hc)
    ((Fintype.card_coe c).trans (hC.card_eq c hc))

private lemma bFacet_apply {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) (x : ↥c) :
    bFacet hC hn hc x = ⟨ρ x.1, hC.mem c hc x.1 x.2⟩ := by
  unfold bFacet
  have hc_ne : c.Nonempty := Finset.card_pos.mp (by rw [hC.card_eq c hc]; exact hn)
  have : Nonempty ↥c := ⟨⟨hc_ne.choose, hc_ne.choose_spec⟩⟩
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank]

private noncomputable def coordL {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) (a : ι) : E →ₗ[ℝ] ℝ :=
  if ha : a ∈ c then (bFacet hC hn hc).coord ⟨a, ha⟩ else 0

private lemma coordL_ray {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) {a b : ι} (ha : a ∈ c) (hb : b ∈ c) :
    coordL hC hn hc a ⟨ρ b, hC.mem c hc b hb⟩ = if b = a then 1 else 0 := by
  have h1 : coordL hC hn hc a = (bFacet hC hn hc).coord ⟨a, ha⟩ := by simp [coordL, ha]
  rw [h1, show (⟨ρ b, hC.mem c hc b hb⟩ : E) = bFacet hC hn hc ⟨b, hb⟩ from
    (bFacet_apply hC hn hc ⟨b, hb⟩).symm]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hba : b = a
  · have hsub : (⟨b, hb⟩ : ↥c) = ⟨a, ha⟩ := Subtype.ext hba
    rw [ite_eq_left hsub, ite_eq_left hba]
  · have hsub : ¬ ((⟨b, hb⟩ : ↥c) = ⟨a, ha⟩) := fun h => hba (congrArg Subtype.val h)
    rw [ite_eq_right hsub, ite_eq_right hba]

private lemma coordL_ne_zero {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) {a : ι} (ha : a ∈ c) :
    coordL hC hn hc a ≠ 0 := by
  intro h0
  have heval : coordL hC hn hc a ⟨ρ a, hC.mem c hc a ha⟩ = 0 := by
    rw [h0, LinearMap.zero_apply]
  rw [coordL_ray hC hn hc ha ha, ite_eq_left rfl] at heval
  exact one_ne_zero heval

private lemma sum_coordL_smul {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) (y : E) :
    ∑ a ∈ c, (coordL hC hn hc a y) • ρ a = (y : U) := by
  have hrepr := congrArg (E.subtype : E →ₗ[ℝ] U) (Module.Basis.sum_repr (bFacet hC hn hc) y)
  rw [map_sum] at hrepr
  have hrepr' : (∑ x : ↥c, (coordL hC hn hc x.1 y) • ρ x.1) = (y : U) := by
    refine Eq.trans ?_ hrepr
    refine Finset.sum_congr rfl fun x _ => ?_
    have hc_eq : coordL hC hn hc x.1 y = (bFacet hC hn hc).repr y x := by
      have h1 : coordL hC hn hc x.1 = (bFacet hC hn hc).coord ⟨x.1, x.2⟩ := by simp [coordL, x.2]
      rw [h1, Module.Basis.coord_apply]
    rw [hc_eq, map_smul, bFacet_apply]
    rfl
  rw [Finset.univ_eq_attach c, Finset.sum_attach c (fun a => (coordL hC hn hc a y) • ρ a)] at hrepr'
  exact hrepr'

private lemma coordL_eq_of_sum_eq {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) (y : E) (l : ι → ℝ)
    (hsum : ∑ a ∈ c, l a • ρ a = (y : U)) {a : ι} (ha : a ∈ c) :
    coordL hC hn hc a y = l a := by
  have hsum1 := sum_coordL_smul hC hn hc y
  rw [← Finset.sum_attach c (fun b => (coordL hC hn hc b y) • ρ b), ← Finset.univ_eq_attach c] at hsum1
  rw [← Finset.sum_attach c (fun b => l b • ρ b), ← Finset.univ_eq_attach c] at hsum
  exact (hC.indep c hc).eq_coords_of_eq (hsum1.trans hsum.symm) ⟨a, ha⟩

private lemma mem_coneOf_iff_coordL_nonneg {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) (y : E) :
    (y : U) ∈ coneOf ρ c ↔ ∀ a ∈ c, 0 ≤ coordL hC hn hc a y := by
  constructor
  · rintro ⟨l, hl, hy⟩ a ha
    rw [coordL_eq_of_sum_eq hC hn hc y l hy.symm ha]
    exact hl a ha
  · intro h
    exact ⟨fun a => coordL hC hn hc a y, h, (sum_coordL_smul hC hn hc y).symm⟩

private lemma wall_partner {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U}
    {Φ : Finset (Finset ι)} (hC : FanCert E ρ Φ) (hn : 0 < Module.finrank ℝ E)
    {c : Finset ι} (hc : c ∈ facets Φ) {a : ι} (ha : a ∈ c) :
    ∃ (c' : Finset ι) (hc' : c' ∈ facets Φ) (b : ι) (μ : ℝ),
      b ∉ c.erase a ∧ c' = insert b (c.erase a) ∧ μ < 0 ∧
      (∀ y : E, coordL hC hn hc a y = μ * coordL hC hn hc' b y) ∧
      (∀ y : E, coordL hC hn hc a y = 0 →
        ∀ i ∈ c.erase a, coordL hC hn hc' i y = coordL hC hn hc i y) := by
  obtain ⟨c', ⟨hc', hne, herase⟩, -⟩ := hC.closed c hc a ha
  have hcard_c : c.card = Module.finrank ℝ E := hC.card_eq c hc
  have hcard_c' : c'.card = Module.finrank ℝ E := hC.card_eq c' hc'
  have hnot_sub : ¬ (c' ⊆ c) := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨b, hbc', hb_not_c⟩ := Finset.not_subset.mp hnot_sub
  have hb_not_er : b ∉ c.erase a := fun h => hb_not_c (Finset.mem_of_mem_erase h)
  have hins_sub : insert b (c.erase a) ⊆ c' := Finset.insert_subset_iff.mpr ⟨hbc', herase⟩
  have hcard_ins : (insert b (c.erase a)).card = c'.card := by
    rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem ha]
    omega
  have hc'_eq : c' = insert b (c.erase a) :=
    (Finset.eq_of_subset_of_card_le hins_sub (by omega)).symm
  obtain ⟨ℓ, hℓa, hℓer, hℓneg⟩ := hC.sep c hc a ha c' hc' hne herase
  refine ⟨c', hc', b, ℓ (ρ b), hb_not_er, hc'_eq, hℓneg b hbc' hb_not_c, ?_, ?_⟩
  · intro y
    have hsplit_c : ∑ i ∈ c, (coordL hC hn hc i y) • ρ i =
        (coordL hC hn hc a y) • ρ a + ∑ i ∈ c.erase a, (coordL hC hn hc i y) • ρ i :=
      (congrArg (fun s : Finset ι => ∑ i ∈ s, (coordL hC hn hc i y) • ρ i)
        (Finset.insert_erase ha).symm).trans (Finset.sum_insert (Finset.notMem_erase a c))
    have hy_c : ℓ (y : U) = coordL hC hn hc a y := by
      have hs := sum_coordL_smul hC hn hc y
      rw [← hs, hsplit_c, map_add, map_smul, smul_eq_mul, hℓa, mul_one, map_sum]
      have h0 : ∑ i ∈ c.erase a, ℓ ((coordL hC hn hc i y) • ρ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_smul, smul_eq_mul, hℓer i hi, mul_zero]
      rw [h0, add_zero]
    have hsplit_c' : ∑ i ∈ c', (coordL hC hn hc' i y) • ρ i =
        (coordL hC hn hc' b y) • ρ b + ∑ i ∈ c.erase a, (coordL hC hn hc' i y) • ρ i :=
      (congrArg (fun s : Finset ι => ∑ i ∈ s, (coordL hC hn hc' i y) • ρ i) hc'_eq).trans
        (Finset.sum_insert hb_not_er)
    have hy_c' : ℓ (y : U) = ℓ (ρ b) * coordL hC hn hc' b y := by
      have hs := sum_coordL_smul hC hn hc' y
      rw [← hs, hsplit_c', map_add, map_smul, smul_eq_mul, map_sum]
      have h0 : ∑ i ∈ c.erase a, ℓ ((coordL hC hn hc' i y) • ρ i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [map_smul, smul_eq_mul, hℓer i hi, mul_zero]
      rw [h0, add_zero, mul_comm]
    exact hy_c.symm.trans hy_c'
  · intro y hy0 i hi
    let l_er : ι → ℝ := fun j => if j ∈ c.erase a then coordL hC hn hc j y else 0
    have hsplit_c : ∑ j ∈ c, (coordL hC hn hc j y) • ρ j =
        (coordL hC hn hc a y) • ρ a + ∑ j ∈ c.erase a, (coordL hC hn hc j y) • ρ j :=
      (congrArg (fun s : Finset ι => ∑ j ∈ s, (coordL hC hn hc j y) • ρ j)
        (Finset.insert_erase ha).symm).trans (Finset.sum_insert (Finset.notMem_erase a c))
    have hsum_er : ∑ j ∈ c', l_er j • ρ j = (y : U) := by
      rw [← Finset.sum_subset herase (fun j _ hj => by
        change (if j ∈ c.erase a then coordL hC hn hc j y else 0) • ρ j = 0
        rw [ite_eq_right hj, zero_smul])]
      have hcongr : ∑ j ∈ c.erase a, l_er j • ρ j = ∑ j ∈ c.erase a, (coordL hC hn hc j y) • ρ j :=
        Finset.sum_congr rfl fun j hj => by
          change (if j ∈ c.erase a then coordL hC hn hc j y else 0) • ρ j = _
          rw [ite_eq_left hj]
      rw [hcongr]
      have hs := sum_coordL_smul hC hn hc y
      rw [hsplit_c, hy0, zero_smul, zero_add] at hs
      exact hs
    have hcoord := coordL_eq_of_sum_eq hC hn hc' y l_er hsum_er (herase hi)
    change coordL hC hn hc' i y = if i ∈ c.erase a then coordL hC hn hc i y else 0 at hcoord
    rwa [ite_eq_left hi] at hcoord

/-- STEP 3 ON FACETS: given N = 1 at generic points, nonnegative coefficients supported on two facets that give the
same point are equal. -/
theorem coeff_unique_facet {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ)
    (hN1 : ∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) → ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c)
    {d1 d2 : Finset ι} (h1 : d1 ∈ facets Φ) (h2 : d2 ∈ facets Φ) (l1 l2 : ι → ℝ)
    (n1 : ∀ a, 0 ≤ l1 a) (n2 : ∀ a, 0 ≤ l2 a) (s1 : ∀ a, a ∉ d1 → l1 a = 0) (s2 : ∀ a, a ∉ d2 → l2 a = 0)
    (hx : ∑ a ∈ d1, l1 a • ρ a = ∑ a ∈ d2, l2 a • ρ a) : l1 = l2 := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · have hd1_emp : d1 = ∅ := Finset.card_eq_zero.mp (by rw [hC.card_eq d1 h1, hn0])
    have hd2_emp : d2 = ∅ := Finset.card_eq_zero.mp (by rw [hC.card_eq d2 h2, hn0])
    funext a
    have ha1 : a ∉ d1 := by rw [hd1_emp]; exact Finset.notMem_empty a
    have ha2 : a ∉ d2 := by rw [hd2_emp]; exact Finset.notMem_empty a
    rw [s1 a ha1, s2 a ha2]
  · have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    let xE : E := ⟨∑ a ∈ d1, l1 a • ρ a,
      Submodule.sum_mem E (fun a ha => E.smul_mem (l1 a) (hC.mem d1 h1 a ha))⟩
    have hxE1 : ∑ a ∈ d1, l1 a • ρ a = (xE : U) := rfl
    have hxE2 : ∑ a ∈ d2, l2 a • ρ a = (xE : U) := hx.symm
    let S1 : Finset (Finset ι × ι) := (facets Φ).biUnion (fun c => c.image (fun a => (c, a)))
    have hS1_mem : ∀ c a, (c, a) ∈ S1 ↔ c ∈ facets Φ ∧ a ∈ c := by
      intro c a
      simp only [S1, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨c', hc', b, hb, hpair⟩
        cases hpair
        exact ⟨hc', hb⟩
      · rintro ⟨hc, ha⟩
        exact ⟨c, hc, a, ha, rfl⟩
    let f1 : ↥S1 → E →ₗ[ℝ] ℝ := fun p => coordL hC hn ((hS1_mem p.1.1 p.1.2).mp p.2).1 p.1.2
    have hf1_ne : ∀ p : ↥S1, f1 p ≠ 0 := fun p =>
      coordL_ne_zero hC hn ((hS1_mem p.1.1 p.1.2).mp p.2).1 ((hS1_mem p.1.1 p.1.2).mp p.2).2
    let u1 : E := ∑ x ∈ d1.attach, ⟨ρ x.1, hC.mem d1 h1 x.1 x.2⟩
    have hu1_pos : ∀ a ∈ d1, 0 < coordL hC hn h1 a u1 := by
      intro a ha
      have hval : coordL hC hn h1 a u1 = 1 := by
        rw [show u1 = _ from rfl, map_sum]
        have hcongr : ∑ x ∈ d1.attach, coordL hC hn h1 a ⟨ρ x.1, hC.mem d1 h1 x.1 x.2⟩ =
            ∑ x ∈ d1.attach, (if x.1 = a then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => coordL_ray hC hn h1 ha x.2
        rw [hcongr, Finset.sum_attach d1 (fun b => if b = a then (1 : ℝ) else 0),
          ← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a d1),
          ite_eq_left rfl]
        have h0 : ∑ b ∈ d1.erase a, (if b = a then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => ite_eq_right (Finset.ne_of_mem_erase hb)
        rw [h0, add_zero]
      rw [hval]
      exact zero_lt_one
    obtain ⟨w1, hw1_ne', hw1_pos'⟩ := exists_perturbation f1 hf1_ne u1
    have hw1_ne : ∀ c (hc : c ∈ facets Φ), ∀ a ∈ c, coordL hC hn hc a w1 ≠ 0 :=
      fun c hc a ha => hw1_ne' ⟨(c, a), (hS1_mem c a).mpr ⟨hc, ha⟩⟩
    have hw1_pos : ∀ a ∈ d1, 0 < coordL hC hn h1 a w1 :=
      fun a ha => hw1_pos' ⟨(d1, a), (hS1_mem d1 a).mpr ⟨h1, ha⟩⟩ (hu1_pos a ha)
    let S2 : Finset (Finset ι × ι × ι) :=
      (facets Φ).biUnion (fun c =>
        ((c ×ˢ c).filter (fun aa => aa.1 ≠ aa.2)).image (fun aa => (c, aa.1, aa.2)))
    have hS2_mem : ∀ c a a', (c, a, a') ∈ S2 ↔ c ∈ facets Φ ∧ a ∈ c ∧ a' ∈ c ∧ a ≠ a' := by
      intro c a a'
      simp only [S2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨c', hc', ⟨b, b'⟩, ⟨⟨hb, hb'⟩, hne⟩, htrip⟩
        cases htrip
        exact ⟨hc', hb, hb', hne⟩
      · rintro ⟨hc, ha, ha', hne⟩
        exact ⟨c, hc, (a, a'), ⟨⟨ha, ha'⟩, hne⟩, rfl⟩
    let detL : ↥S2 → E →ₗ[ℝ] ℝ := fun q =>
      let hq := (hS2_mem q.1.1 q.1.2.1 q.1.2.2).mp q.2
      (coordL hC hn hq.1 q.1.2.1 w1) • coordL hC hn hq.1 q.1.2.2 -
        (coordL hC hn hq.1 q.1.2.2 w1) • coordL hC hn hq.1 q.1.2.1
    have hdetL_ne : ∀ q : ↥S2, detL q ≠ 0 := by
      intro q h0
      have hq := (hS2_mem q.1.1 q.1.2.1 q.1.2.2).mp q.2
      have heval : detL q ⟨ρ q.1.2.2, hC.mem q.1.1 hq.1 q.1.2.2 hq.2.2.1⟩ = 0 := by
        rw [h0, LinearMap.zero_apply]
      simp only [detL, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at heval
      rw [coordL_ray hC hn hq.1 hq.2.2.1 hq.2.2.1, ite_eq_left rfl,
        coordL_ray hC hn hq.1 hq.2.1 hq.2.2.1, ite_eq_right hq.2.2.2.symm,
        mul_one, mul_zero, sub_zero] at heval
      exact hw1_ne q.1.1 hq.1 q.1.2.1 hq.2.1 heval
    let f2 : ↥S1 ⊕ ↥S2 → E →ₗ[ℝ] ℝ := Sum.elim f1 detL
    have hf2_ne : ∀ r : ↥S1 ⊕ ↥S2, f2 r ≠ 0 := by
      rintro (p | q)
      · exact hf1_ne p
      · exact hdetL_ne q
    let u2 : E := ∑ x ∈ d2.attach, ⟨ρ x.1, hC.mem d2 h2 x.1 x.2⟩
    have hu2_pos : ∀ a ∈ d2, 0 < coordL hC hn h2 a u2 := by
      intro a ha
      have hval : coordL hC hn h2 a u2 = 1 := by
        rw [show u2 = _ from rfl, map_sum]
        have hcongr : ∑ x ∈ d2.attach, coordL hC hn h2 a ⟨ρ x.1, hC.mem d2 h2 x.1 x.2⟩ =
            ∑ x ∈ d2.attach, (if x.1 = a then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun x _ => coordL_ray hC hn h2 ha x.2
        rw [hcongr, Finset.sum_attach d2 (fun b => if b = a then (1 : ℝ) else 0),
          ← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a d2),
          ite_eq_left rfl]
        have h0 : ∑ b ∈ d2.erase a, (if b = a then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => ite_eq_right (Finset.ne_of_mem_erase hb)
        rw [h0, add_zero]
      rw [hval]
      exact zero_lt_one
    obtain ⟨w2, hw2_ne', hw2_pos'⟩ := exists_perturbation f2 hf2_ne u2
    have hw2_ne : ∀ c (hc : c ∈ facets Φ), ∀ a ∈ c, coordL hC hn hc a w2 ≠ 0 :=
      fun c hc a ha => hw2_ne' (Sum.inl ⟨(c, a), (hS1_mem c a).mpr ⟨hc, ha⟩⟩)
    have hw2_det : ∀ c (hc : c ∈ facets Φ), ∀ a ∈ c, ∀ a' ∈ c, a ≠ a' →
        coordL hC hn hc a w1 * coordL hC hn hc a' w2 -
          coordL hC hn hc a' w1 * coordL hC hn hc a w2 ≠ 0 := by
      intro c hc a ha a' ha' hne
      simpa [f2, detL] using hw2_ne' (Sum.inr ⟨(c, a, a'), (hS2_mem c a a').mpr ⟨hc, ha, ha', hne⟩⟩)
    have hw2_pos : ∀ a ∈ d2, 0 < coordL hC hn h2 a w2 :=
      fun a ha => hw2_pos' (Sum.inl ⟨(d2, a), (hS1_mem d2 a).mpr ⟨h2, ha⟩⟩) (hu2_pos a ha)
    obtain ⟨ε, hε, hε_bound⟩ := exists_pos_mul_lt_of_pos
      (fun p : ↥S1 => |f1 p xE|)
      (fun p : ↥S1 => |f1 p w1| + |f1 p w2|)
      (fun p => add_nonneg (abs_nonneg _) (abs_nonneg _))
    let sigmaE : ℝ → E := fun s => xE + ε • ((1 - s) • w1 + s • w2)
    have hcoord_sigma : ∀ c (hc : c ∈ facets Φ) (a : ι) (s : ℝ),
        coordL hC hn hc a (sigmaE s) =
          coordL hC hn hc a xE + ε * ((1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2) := by
      intro c hc a s
      simp only [sigmaE, map_add, map_smul, smul_eq_mul]
    have hcont : ∀ c (hc : c ∈ facets Φ) (a : ι),
        Continuous (fun s : ℝ => coordL hC hn hc a (sigmaE s)) := by
      intro c hc a
      have hfun : (fun s : ℝ => coordL hC hn hc a (sigmaE s)) =
          fun s : ℝ => coordL hC hn hc a xE +
            ε * ((1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2) :=
        funext (hcoord_sigma c hc a)
      rw [hfun]
      exact continuous_const.add (continuous_const.mul
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)))
    have hball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c (hc : c ∈ facets Φ), ∀ a ∈ c,
        coordL hC hn hc a (sigmaE s) = 0 → coordL hC hn hc a xE = 0 := by
      rintro s ⟨hs0, hs1⟩ c hc a ha hzero
      by_contra hne
      let p : ↥S1 := ⟨(c, a), (hS1_mem c a).mpr ⟨hc, ha⟩⟩
      have hlt : ε * (|coordL hC hn hc a w1| + |coordL hC hn hc a w2|) < |coordL hC hn hc a xE| :=
        hε_bound p (abs_pos.mpr hne)
      rw [hcoord_sigma c hc a s] at hzero
      have heq : coordL hC hn hc a xE =
          -(ε * ((1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2)) :=
        eq_neg_of_add_eq_zero_left hzero
      have habs_x : |coordL hC hn hc a xE| =
          ε * |(1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2| := by
        rw [heq, abs_neg, abs_mul, abs_of_pos hε]
      have h1s : 0 ≤ 1 - s := by linarith
      have htri : |(1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2| ≤
          (1 - s) * |coordL hC hn hc a w1| + s * |coordL hC hn hc a w2| := by
        calc
          |(1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2|
              ≤ |(1 - s) * coordL hC hn hc a w1| + |s * coordL hC hn hc a w2| := abs_add_le _ _
          _ = (1 - s) * |coordL hC hn hc a w1| + s * |coordL hC hn hc a w2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1s, abs_of_nonneg hs0]
      have hcomb : (1 - s) * |coordL hC hn hc a w1| + s * |coordL hC hn hc a w2| ≤
          |coordL hC hn hc a w1| + |coordL hC hn hc a w2| := by
        have hw1_a := abs_nonneg (coordL hC hn hc a w1)
        have hw2_a := abs_nonneg (coordL hC hn hc a w2)
        nlinarith
      nlinarith
    have hgen_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ c (hc : c ∈ facets Φ), ∀ a ∈ c, ∀ a' ∈ c,
        coordL hC hn hc a (sigmaE s) = 0 → coordL hC hn hc a' (sigmaE s) = 0 → a = a' := by
      intro s hs c hc a ha a' ha' hza hza'
      by_contra hne
      have hxa : coordL hC hn hc a xE = 0 := hball s hs c hc a ha hza
      have hxa' : coordL hC hn hc a' xE = 0 := hball s hs c hc a' ha' hza'
      rw [hcoord_sigma c hc a s, hxa, zero_add] at hza
      rw [hcoord_sigma c hc a' s, hxa', zero_add] at hza'
      have heq1 : (1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2 = 0 :=
        (mul_eq_zero.mp hza).resolve_left (ne_of_gt hε)
      have heq2 : (1 - s) * coordL hC hn hc a' w1 + s * coordL hC hn hc a' w2 = 0 :=
        (mul_eq_zero.mp hza').resolve_left (ne_of_gt hε)
      by_cases hs0 : s = 0
      · rw [hs0, sub_zero, one_mul, zero_mul, add_zero] at heq1
        exact hw1_ne c hc a ha heq1
      · have hid : s * (coordL hC hn hc a w1 * coordL hC hn hc a' w2 -
            coordL hC hn hc a' w1 * coordL hC hn hc a w2) =
            coordL hC hn hc a w1 * ((1 - s) * coordL hC hn hc a' w1 + s * coordL hC hn hc a' w2) -
            coordL hC hn hc a' w1 * ((1 - s) * coordL hC hn hc a w1 + s * coordL hC hn hc a w2) := by
          ring
        rw [heq1, heq2, mul_zero, mul_zero, sub_self] at hid
        have hdet0 := (mul_eq_zero.mp hid).resolve_left hs0
        exact hw2_det c hc a ha a' ha' hne hdet0
    classical
    let A_fin : Finset (Finset ι) :=
      (facets Φ).filter (fun d => (∀ i, i ∉ d → l1 i = 0) ∧ ∑ i ∈ d, l1 i • ρ i = (xE : U))
    let S : Set ℝ := ⋃ d : ↥A_fin, ⋂ a : ↥(d.1),
      {s : ℝ | 0 ≤ coordL hC hn (Finset.mem_filter.mp d.2).1 a.1 (sigmaE s)}
    have hmem_S : ∀ s : ℝ, s ∈ S ↔ ∃ d ∈ A_fin, (sigmaE s : U) ∈ coneOf ρ d := by
      intro s
      simp only [S, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨d.1, d.2, (mem_coneOf_iff_coordL_nonneg hC hn (Finset.mem_filter.mp d.2).1 (sigmaE s)).mpr ?_⟩
        intro a ha
        exact hd ⟨a, ha⟩
      · rintro ⟨d, hdA, hcone⟩
        refine ⟨⟨d, hdA⟩, fun a => ?_⟩
        exact (mem_coneOf_iff_coordL_nonneg hC hn (Finset.mem_filter.mp hdA).1 (sigmaE s)).mp hcone a.1 a.2
    have hS_closed : IsClosed S :=
      isClosed_iUnion_of_finite fun d =>
        isClosed_iInter fun a =>
          isClosed_le continuous_const (hcont d.1 (Finset.mem_filter.mp d.2).1 a.1)
    have hd1_A : d1 ∈ A_fin := Finset.mem_filter.mpr ⟨h1, s1, hxE1⟩
    have h0_mem : (0 : ℝ) ∈ S := by
      rw [hmem_S]
      refine ⟨d1, hd1_A, (mem_coneOf_iff_coordL_nonneg hC hn h1 (sigmaE 0)).mpr ?_⟩
      intro a ha
      rw [hcoord_sigma d1 h1 a 0, sub_zero, one_mul, zero_mul, add_zero,
        coordL_eq_of_sum_eq hC hn h1 xE l1 hxE1 ha]
      have hl1 : 0 ≤ l1 a := n1 a
      have hw1a : 0 < coordL hC hn h1 a w1 := hw1_pos a ha
      nlinarith
    have hstep : ∀ s0 ∈ S ∩ Set.Ico (0 : ℝ) 1, S ∈ nhdsWithin s0 (Set.Ioi s0) := by
      rintro s0 ⟨hs0_S, hs0_Ico⟩
      have hs0_Icc : s0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0_Ico.1, le_of_lt hs0_Ico.2⟩
      obtain ⟨d, hdA, hcone0⟩ := (hmem_S s0).mp hs0_S
      obtain ⟨hd_fac, hd_supp, hd_sum⟩ := Finset.mem_filter.mp hdA
      have hd_nonneg : ∀ i ∈ d, 0 ≤ coordL hC hn hd_fac i (sigmaE s0) :=
        (mem_coneOf_iff_coordL_nonneg hC hn hd_fac (sigmaE s0)).mp hcone0
      by_cases hzero_ex : ∃ a ∈ d, coordL hC hn hd_fac a (sigmaE s0) = 0
      · obtain ⟨a, ha_d, ha_zero⟩ := hzero_ex
        have hpos_er : ∀ i ∈ d.erase a, 0 < coordL hC hn hd_fac i (sigmaE s0) := by
          intro i hi
          have hne_ia : i ≠ a := Finset.ne_of_mem_erase hi
          have hi_d : i ∈ d := Finset.mem_of_mem_erase hi
          have hne0 : coordL hC hn hd_fac i (sigmaE s0) ≠ 0 :=
            fun hz => hne_ia (hgen_seg s0 hs0_Icc d hd_fac i hi_d a ha_d hz ha_zero)
          exact lt_of_le_of_ne (hd_nonneg i hi_d) hne0.symm
        obtain ⟨d', hd'_fac, b, μ, hb_not_er, hd'_eq, hμ_neg, hwall_rel, hwall_eq⟩ :=
          wall_partner hC hn hd_fac ha_d
        have hxa0 : coordL hC hn hd_fac a xE = 0 := hball s0 hs0_Icc d hd_fac a ha_d ha_zero
        have hl1_a0 : l1 a = 0 := by
          rw [← coordL_eq_of_sum_eq hC hn hd_fac xE l1 hd_sum ha_d, hxa0]
        have hl1_er : ∀ i, i ∉ d.erase a → l1 i = 0 := by
          intro i hi
          by_cases hia : i = a
          · rw [hia, hl1_a0]
          · exact hd_supp i (fun hid => hi (Finset.mem_erase.mpr ⟨hia, hid⟩))
        have herase_sub_d' : d.erase a ⊆ d' := by
          rw [hd'_eq]
          exact Finset.subset_insert b (d.erase a)
        have hd'_supp : ∀ i, i ∉ d' → l1 i = 0 :=
          fun i hi => hl1_er i (fun hier => hi (herase_sub_d' hier))
        have hd'_sum : ∑ i ∈ d', l1 i • ρ i = (xE : U) := by
          rw [← Finset.sum_subset herase_sub_d' (fun i _ hi => by rw [hl1_er i hi, zero_smul]),
            Finset.sum_subset (Finset.erase_subset a d) (fun i _ hi => by rw [hl1_er i hi, zero_smul])]
          exact hd_sum
        have hd'_A : d' ∈ A_fin := Finset.mem_filter.mpr ⟨hd'_fac, hd'_supp, hd'_sum⟩
        have hpos_er' : ∀ i ∈ d.erase a, 0 < coordL hC hn hd'_fac i (sigmaE s0) := by
          intro i hi
          rw [hwall_eq (sigmaE s0) ha_zero i hi]
          exact hpos_er i hi
        let U1 : Set ℝ := ⋂ x : ↥(d.erase a), {s : ℝ | 0 < coordL hC hn hd_fac x.1 (sigmaE s)}
        let U2 : Set ℝ := ⋂ x : ↥(d.erase a), {s : ℝ | 0 < coordL hC hn hd'_fac x.1 (sigmaE s)}
        have hU1 : U1 ∈ nhds s0 := Filter.iInter_mem.mpr fun x =>
          (isOpen_lt continuous_const (hcont d hd_fac x.1)).mem_nhds (hpos_er x.1 x.2)
        have hU2 : U2 ∈ nhds s0 := Filter.iInter_mem.mpr fun x =>
          (isOpen_lt continuous_const (hcont d' hd'_fac x.1)).mem_nhds (hpos_er' x.1 x.2)
        refine nhdsWithin_le_nhds (Filter.mem_of_superset (Filter.inter_mem hU1 hU2) ?_)
        rintro s ⟨hs1, hs2⟩
        rw [hmem_S]
        by_cases hsign : 0 ≤ coordL hC hn hd_fac a (sigmaE s)
        · refine ⟨d, hdA, (mem_coneOf_iff_coordL_nonneg hC hn hd_fac (sigmaE s)).mpr ?_⟩
          intro j hj
          by_cases hja : j = a
          · rwa [hja]
          · have hjer : j ∈ d.erase a := Finset.mem_erase.mpr ⟨hja, hj⟩
            exact le_of_lt (Set.mem_iInter.mp hs1 ⟨j, hjer⟩)
        · have hneg : coordL hC hn hd_fac a (sigmaE s) < 0 := lt_of_not_ge hsign
          have hpos_b : 0 < coordL hC hn hd'_fac b (sigmaE s) := by
            have hrel := hwall_rel (sigmaE s)
            by_contra hle
            have hle' : coordL hC hn hd'_fac b (sigmaE s) ≤ 0 := le_of_not_gt hle
            nlinarith
          refine ⟨d', hd'_A, (mem_coneOf_iff_coordL_nonneg hC hn hd'_fac (sigmaE s)).mpr ?_⟩
          intro j hj
          rw [hd'_eq] at hj
          rcases Finset.mem_insert.mp hj with rfl | hjer
          · exact le_of_lt hpos_b
          · exact le_of_lt (Set.mem_iInter.mp hs2 ⟨j, hjer⟩)
      · have hpos_all : ∀ i ∈ d, 0 < coordL hC hn hd_fac i (sigmaE s0) := by
          intro i hi
          have hne0 : coordL hC hn hd_fac i (sigmaE s0) ≠ 0 := fun hz => hzero_ex ⟨i, hi, hz⟩
          exact lt_of_le_of_ne (hd_nonneg i hi) hne0.symm
        let U0 : Set ℝ := ⋂ x : ↥d, {s : ℝ | 0 < coordL hC hn hd_fac x.1 (sigmaE s)}
        have hU0 : U0 ∈ nhds s0 := Filter.iInter_mem.mpr fun x =>
          (isOpen_lt continuous_const (hcont d hd_fac x.1)).mem_nhds (hpos_all x.1 x.2)
        refine nhdsWithin_le_nhds (Filter.mem_of_superset hU0 ?_)
        intro s hs
        rw [hmem_S]
        refine ⟨d, hdA, (mem_coneOf_iff_coordL_nonneg hC hn hd_fac (sigmaE s)).mpr ?_⟩
        intro j hj
        exact le_of_lt (Set.mem_iInter.mp hs ⟨j, hj⟩)
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ S :=
      (hS_closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0_mem hstep
    have h1_mem : (1 : ℝ) ∈ S := hIcc_sub ⟨by norm_num, le_rfl⟩
    obtain ⟨d, hdA, hcone1⟩ := (hmem_S 1).mp h1_mem
    obtain ⟨hd_fac, hd_supp, hd_sum⟩ := Finset.mem_filter.mp hdA
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have h1_coord_ne : ∀ c (hc : c ∈ facets Φ), ∀ a ∈ c, coordL hC hn hc a (sigmaE 1) ≠ 0 := by
      intro c hc a ha hz
      have hxa : coordL hC hn hc a xE = 0 := hball 1 h1_Icc c hc a ha hz
      rw [hcoord_sigma c hc a 1, hxa, zero_add, sub_self, zero_mul, zero_add, one_mul] at hz
      exact hw2_ne c hc a ha ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hε))
    have h1_gen : ∀ c ∈ facets Φ, ∀ s, s ⊂ c → (sigmaE 1 : U) ∉ coneOf ρ s := by
      intro c hc s hs ⟨l, _, hys⟩
      obtain ⟨a0, ha0c, ha0s⟩ := Finset.exists_of_ssubset hs
      let l' : ι → ℝ := fun a => if a ∈ s then l a else 0
      have hsum : ∑ a ∈ c, l' a • ρ a = (sigmaE 1 : U) := by
        rw [← Finset.sum_subset hs.subset (fun a _ has => by simp [l', has]), hys]
        exact Finset.sum_congr rfl fun a has => by simp [l', has]
      have hcoord := coordL_eq_of_sum_eq hC hn hc (sigmaE 1) l' hsum ha0c
      simp only [l', ite_eq_right ha0s] at hcoord
      exact h1_coord_ne c hc a0 ha0c hcoord
    have h1_d2 : (sigmaE 1 : U) ∈ coneOf ρ d2 := by
      refine (mem_coneOf_iff_coordL_nonneg hC hn h2 (sigmaE 1)).mpr fun a ha => ?_
      rw [hcoord_sigma d2 h2 a 1, sub_self, zero_mul, zero_add, one_mul,
        coordL_eq_of_sum_eq hC hn h2 xE l2 hxE2 ha]
      have hl2 : 0 ≤ l2 a := n2 a
      have hw2a : 0 < coordL hC hn h2 a w2 := hw2_pos a ha
      nlinarith
    obtain ⟨c0, -, hc0_uniq⟩ := hN1 (sigmaE 1 : U) (sigmaE 1).2 h1_gen
    have hd_eq_d2 : d = d2 :=
      (hc0_uniq d ⟨hd_fac, hcone1⟩).trans (hc0_uniq d2 ⟨h2, h1_d2⟩).symm
    subst hd_eq_d2
    funext a
    by_cases ha : a ∈ d
    · have hc1 := coordL_eq_of_sum_eq hC hn hd_fac xE l1 hd_sum ha
      have hc2 := coordL_eq_of_sum_eq hC hn hd_fac xE l2 hxE2 ha
      exact hc1.symm.trans hc2
    · rw [hd_supp a ha, s2 a ha]

/-- GLOBAL UNIQUENESS (the hypothesis `hGU` of `coneOf_inter_of_global_unique`), on all faces. -/
theorem global_unique {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ)
    (hN1 : ∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) → ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c) :
    ∀ c1 ∈ Φ, ∀ c2 ∈ Φ, ∀ l1 l2 : ι → ℝ, (∀ a, 0 ≤ l1 a) → (∀ a, 0 ≤ l2 a) →
      (∀ a, a ∉ c1 → l1 a = 0) → (∀ a, a ∉ c2 → l2 a = 0) →
      ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ c2, l2 a • ρ a → l1 = l2 := by
  intro c1 hc1 c2 hc2 l1 l2 n1 n2 sc1 sc2 hx
  obtain ⟨d1, hd1, hsub1⟩ := exists_facet_superset hc1
  obtain ⟨d2, hd2, hsub2⟩ := exists_facet_superset hc2
  have sd1 : ∀ a, a ∉ d1 → l1 a = 0 := fun a ha => sc1 a (fun h => ha (hsub1 h))
  have sd2 : ∀ a, a ∉ d2 → l2 a = 0 := fun a ha => sc2 a (fun h => ha (hsub2 h))
  have hsum1 : ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ d1, l1 a • ρ a :=
    Finset.sum_subset hsub1 (fun a _ ha => by rw [sc1 a ha, zero_smul])
  have hsum2 : ∑ a ∈ c2, l2 a • ρ a = ∑ a ∈ d2, l2 a • ρ a :=
    Finset.sum_subset hsub2 (fun a _ ha => by rw [sc2 a ha, zero_smul])
  exact coeff_unique_facet hC hN1 hd1 hd2 l1 l2 n1 n2 sd1 sd2 (hsum1.symm.trans (hx.trans hsum2))

/-- THE INTERSECTION AXIOM: two cones meet in the cone over their common rays. -/
theorem coneOf_inter {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ)
    (hN1 : ∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) → ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c)
    (hCI : ∀ {ρ : ι → U} {Φ : Finset (Finset ι)},
      (∀ c1 ∈ Φ, ∀ c2 ∈ Φ, ∀ l1 l2 : ι → ℝ, (∀ a, 0 ≤ l1 a) → (∀ a, 0 ≤ l2 a) →
        (∀ a, a ∉ c1 → l1 a = 0) → (∀ a, a ∉ c2 → l2 a = 0) →
        ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ c2, l2 a • ρ a → l1 = l2) →
      ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) :
    ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c') := by
  exact hCI (global_unique hC hN1)

theorem isCompleteFan_of_fanCert {E : Submodule ℝ U} [FiniteDimensional ℝ E] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hC : FanCert E ρ Φ)
    (hN1 : ∀ x ∈ E, (∀ c ∈ facets Φ, ∀ s, s ⊂ c → x ∉ coneOf ρ s) → ∃! c, c ∈ facets Φ ∧ x ∈ coneOf ρ c)
    (hcov : ∀ x ∈ E, ∃ c ∈ facets Φ, x ∈ coneOf ρ c)
    (hCI : ∀ {ρ : ι → U} {Φ : Finset (Finset ι)},
      (∀ c1 ∈ Φ, ∀ c2 ∈ Φ, ∀ l1 l2 : ι → ℝ, (∀ a, 0 ≤ l1 a) → (∀ a, 0 ≤ l2 a) →
        (∀ a, a ∉ c1 → l1 a = 0) → (∀ a, a ∉ c2 → l2 a = 0) →
        ∑ a ∈ c1, l1 a • ρ a = ∑ a ∈ c2, l2 a • ρ a → l1 = l2) →
      ∀ c ∈ Φ, ∀ c' ∈ Φ, coneOf ρ c ∩ coneOf ρ c' = coneOf ρ (c ∩ c')) :
    IsCompleteFan E ρ Φ := by
  refine ⟨hC.complex, ?_, ?_, coneOf_inter hC hN1 hCI, ?_⟩
  · intro c hc a ha
    obtain ⟨d, hd, hcd⟩ := exists_facet_superset hc
    exact hC.mem d hd a (hcd ha)
  · intro c hc
    obtain ⟨d, hd, hcd⟩ := exists_facet_superset hc
    exact (hC.indep d hd).comp (Set.inclusion hcd) (Set.inclusion_injective hcd)
  · intro x hxE
    obtain ⟨c, hc_fac, hx_cone⟩ := hcov x hxE
    exact ⟨c, (Finset.mem_filter.mp hc_fac).1, hx_cone⟩

end Step3

end HXT37
