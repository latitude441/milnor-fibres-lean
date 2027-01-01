/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubsingletonHomologyHigh

@[expose] public section

/-!
# The rational homology of a shellable complex from its shelling

HAND PROOF of `SPHRQ.unitProof_SPHRQ`. Let `X` be a finite complex with a shelling. The reduced rational homology of `X` is zero outside the degree `dim X`, and in that degree its dimension is the number of the facets of the shelling whose least new face is the full facet.
1. A shellable complex is Cohen-Macaulay over the integers. So its homology is zero outside the degree `dim X`.
2. Take the identity map of `X`. All its signs are `1` (`osign_refl`), its chain map is the identity, and its orbits are single vertices. So its orbit complex is `X` itself: the bijection sends a set of orbits to its union, and a face to the set of its one-element orbits. The reduced Euler characteristics are equal (`rchiK_refl`).
3. The trace formula for the identity has only one term that is not zero, by step 1, and the trace of the identity is the dimension of the homology.
4. The shelling formula gives the Euler characteristic as `(-1)^(dim X)` times the number of the facets whose least new face is the full facet. The two signs cancel (`units_sign`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace SPHRQ

open F1

/-- For every finite complex `X` on a finite linearly ordered vertex type with a shelling `Fc 0, ..., Fc (N-1)` (SHL's
definition): the reduced rational homology `H k = H~_(k-1)(X; ℚ)` is `0` for every `k ≠ dim X + 1`, and
`H (dim X + 1) = H~_(dim X)(X; ℚ)` has dimension `N(Fc)`, the number of facets of the shelling whose least new face is
the whole facet (TRE's `Nsph`). -/
def UNIT_SPHRQ : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V),
    SHL.IsShelling X N Fc →
      (∀ k : ℕ, (k : ℤ) ≠ dim X + 1 → Subsingleton (LCTRO.H V X k)) ∧
      Module.finrank ℚ (LCTRO.H V X (dim X + 1).toNat) = LCTRE.Nsph (fun k : Fin N => Fc k)

end SPHRQ

namespace HXSPHRQAux

open F1

section Refl

variable {V : Type} [Fintype V] [LinearOrder V]

theorem osign_refl (s : Finset V) : LCTRO.osign (Equiv.refl V) s = 1 := by
  unfold LCTRO.osign
  rw [Finset.filter_false_of_mem]
  · simp
  · intro p _ hp
    simp only [Equiv.refl_apply] at hp
    exact lt_asymm hp.1 hp.2

theorem gC_refl_apply (X : Finset (Finset V)) (k : ℕ) (z : LCTRO.Fc V X k → ℚ) :
    LCTRO.gC X (Equiv.refl V) k z = z := by
  funext τ
  simp only [LCTRO.gC, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single τ]
  · rw [if_pos (by simp), osign_refl, one_mul]
  · intro σ _ hne
    rw [if_neg]
    · simp
    · intro h
      apply hne
      apply Subtype.ext
      simpa using h.symm
  · intro h
    exact absurd (Finset.mem_univ τ) h

theorem orbit_refl (v : V) : LCTRO.orbit (Equiv.refl V) v = {v} := by
  ext u
  simp only [LCTRO.orbit, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have h1 : (Equiv.refl V : Equiv.Perm V) = 1 := rfl
  rw [h1, Equiv.Perm.sameCycle_one, eq_comm]

theorem mem_atoms_refl (X : Finset (Finset V)) (O : Finset V) :
    O ∈ LCTRO.atoms X (Equiv.refl V) ↔ (∃ v, O = {v}) ∧ O ∈ X := by
  simp only [LCTRO.atoms, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, orbit_refl]
  constructor
  · rintro ⟨⟨v, rfl⟩, h⟩
    exact ⟨⟨v, rfl⟩, h⟩
  · rintro ⟨⟨v, rfl⟩, h⟩
    exact ⟨⟨v, rfl⟩, h⟩

/-- The orbit complex of the identity is the complex itself: `rchiK X 1 = rchi X`. -/
theorem rchiK_refl (X : Finset (Finset V)) (hX : LCTRO.IsCx X) :
    LCTRO.rchiK X (Equiv.refl V) = ((LCTRE.rchi X : ℤ) : ℚ) := by
  unfold LCTRO.rchiK LCTRE.rchi
  push_cast
  have hmemK : ∀ A, A ∈ LCTRO.K X (Equiv.refl V) ↔
      (∀ a ∈ A, (∃ v, a = {v}) ∧ a ∈ X) ∧ LCTRO.U A ∈ X := by
    intro A
    simp only [LCTRO.K, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hA, hU⟩
      exact ⟨fun a ha => (mem_atoms_refl X a).1 (hA ha), hU⟩
    · rintro ⟨hA, hU⟩
      exact ⟨fun a ha => (mem_atoms_refl X a).2 (hA a ha), hU⟩
  have linv : ∀ A ∈ LCTRO.K X (Equiv.refl V), (LCTRO.U A).image (fun v => ({v} : Finset V)) = A := by
    intro A hA
    have hA' := ((hmemK A).1 hA).1
    ext x
    simp only [Finset.mem_image, LCTRO.U, Finset.mem_biUnion, id]
    constructor
    · rintro ⟨v, ⟨a, ha, hva⟩, rfl⟩
      obtain ⟨⟨w, rfl⟩, -⟩ := hA' a ha
      rw [Finset.mem_singleton] at hva
      rw [hva]
      exact ha
    · intro hx
      obtain ⟨⟨w, rfl⟩, -⟩ := hA' x hx
      exact ⟨w, ⟨{w}, hx, Finset.mem_singleton_self w⟩, rfl⟩
  have hUs : ∀ s : Finset V, LCTRO.U (s.image (fun v => ({v} : Finset V))) = s := by
    intro s
    ext x
    simp [LCTRO.U]
  apply Finset.sum_nbij' (fun A => LCTRO.U A) (fun s => s.image (fun v => ({v} : Finset V)))
  · intro A hA
    exact ((hmemK A).1 hA).2
  · intro s hs
    rw [hmemK]
    refine ⟨?_, by rw [hUs]; exact hs⟩
    intro a ha
    simp only [Finset.mem_image] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    exact ⟨⟨v, rfl⟩, hX s hs {v} (Finset.singleton_subset_iff.2 hv)⟩
  · exact linv
  · intro s _
    exact hUs s
  · intro A hA
    have hc : ((LCTRO.U A).image (fun v => ({v} : Finset V))).card = (LCTRO.U A).card :=
      Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h)
    rw [linv A hA] at hc
    rw [hc]

end Refl

theorem units_sign (k0 : ℕ) (d : ℤ) (h : (k0 : ℤ) = d + 1) :
    (((((-1 : ℤˣ) ^ d : ℤˣ) : ℤ)) : ℚ) = (-1 : ℚ) ^ (k0 + 1) := by
  have hk : (((k0 + 1 : ℕ)) : ℤ) = d + 2 := by push_cast; omega
  rcases Int.even_or_odd d with he | ho
  · have he' : Even (k0 + 1) := by
      rw [← Int.even_coe_nat, hk]
      exact he.add even_two
    rw [he.neg_one_zpow, he'.neg_one_pow]
    simp
  · have ho' : Odd (k0 + 1) := by
      rw [← Int.odd_coe_nat, hk]
      exact ho.add_even even_two
    rw [ho.neg_one_zpow, ho'.neg_one_pow]
    simp

end HXSPHRQAux

open F1 in
theorem SPHRQ.unitProof_SPHRQ : SPHRQ.UNIT_SPHRQ := by
  intro V _ _ X N Fc h
  have hcx : LCTRO.IsCx X := by
    intro σ hσ τ hτ
    obtain ⟨i, hi, hs⟩ := (h.2.1 σ).1 hσ
    exact (h.2.1 τ).2 ⟨i, hi, hτ.trans hs⟩
  have hcm : IsCM X := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ ⟨N, Fc, h⟩
  have hvan : ∀ k : ℕ, (k : ℤ) ≠ dim X + 1 → Subsingleton (LCTRO.H V X k) := by
    intro k hk
    apply HXG1DAux.hq_of_hz
    apply HXG1DAux.homology_ne_dim _ hcm
    omega
  refine ⟨hvan, ?_⟩
  have h2 := h.2.2.1 0 h.1
  have hd0 : (0 : ℤ) ≤ dim X + 1 := by rw [← h2]; positivity
  have hk0 : (((dim X + 1).toNat : ℕ) : ℤ) = dim X + 1 := Int.toNat_of_nonneg hd0
  have hk0V : (dim X + 1).toNat ≤ Fintype.card V := by
    have : (Fc 0).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hmap : ∀ σ ∈ X, σ.map (Equiv.refl V).toEmbedding ∈ X := by
    intro σ hσ
    simpa using hσ
  have hind : ∀ (k : ℕ) (z z' : LCTRO.Z V X k), (z' : LCTRO.Fc V X k → ℚ) = LCTRO.gC X (Equiv.refl V) k z →
      (LinearMap.id : LCTRO.H V X k →ₗ[ℚ] LCTRO.H V X k) (LCTRO.hcls V X k z) = LCTRO.hcls V X k z' := by
    intro k z z' hz
    rw [HXSPHRQAux.gC_refl_apply] at hz
    rw [LinearMap.id_apply, show z' = z from Subtype.ext hz]
  have hfin : ∀ k, Module.Finite ℚ (LCTRO.H V X k) := fun k => by
    unfold LCTRO.H
    infer_instance
  have htr : ∀ k, LinearMap.trace ℚ (LCTRO.H V X k) LinearMap.id = (Module.finrank ℚ (LCTRO.H V X k) : ℚ) :=
    fun k => by rw [LinearMap.trace_id]
  obtain ⟨-, htro⟩ := LCTRO.unitProof_TRO V X (Equiv.refl V) hcx hmap
  have hs := htro (fun _ => LinearMap.id) hind
  simp only [htr] at hs
  rw [Finset.sum_eq_single (dim X + 1).toNat] at hs
  · obtain ⟨hinj, hcard, hgen, hsh⟩ := HXLTJAux.tre_hyps X N Fc h
    have hT := LCTRE.unitProof_TRE V N (fun k : Fin N => Fc k) X (dim X) h.1 hinj hcard hgen hsh
    rw [HXSPHRQAux.rchiK_refl X hcx, hT, Int.cast_mul, HXSPHRQAux.units_sign _ (dim X) (by omega),
      Int.cast_natCast] at hs
    have := mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℚ) ≠ 0)) hs
    exact_mod_cast this
  · intro b _ hb
    have := hvan b (by omega)
    rw [Module.finrank_zero_of_subsingleton]
    simp
  · intro hn
    exact absurd (Finset.mem_range.2 (by omega)) hn
