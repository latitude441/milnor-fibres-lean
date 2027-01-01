/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step10.Defs
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step4.Basic
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step1.Bridge
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step6.LesMaps
public import Library.ParkingComplex.Step6.LesExact

@[expose] public section

/-!
# A stellar subdivision has the same homology

HAND PROOF. (1) A cone is acyclic: if `K` has a vertex `a` with `s ∪ a ∈ K` for each `s ∈ K`, write
a cycle as `z = z₀ + cone(w)`, where `w` is the part of `z` at the faces with `a`, with `a` removed.
The cone formula for the boundary shows that `z` is the boundary of the cone over `z₀`
(`cone_acyclic`).

(2) If `A ⊆ B` and `A` is acyclic, then `H~_n(B) → H_n(B, A)` is bijective, by the long exact
sequence of the pair (`relProjHom_bijective_of_acyclic`).

(3) Let `Δ'` be the stellar subdivision of `Δ` at the non-empty face `τ`, with the new vertex `n`.
Let `St` be the closed star of `τ` in `Δ`, that is, the faces `ρ` with `ρ ∪ τ ∈ Δ`; it is a cone
over each vertex of `τ`. Let `St'` be the set of the faces `ρ` of `Δ'` with `(ρ ∖ n) ∪ τ ∈ Δ`; it is
a cone over `n`. The faces of `Δ` outside `St` and the faces of `Δ'` outside `St'` are the same sets
(`not_subset_erase`). So `H~_i(Δ') ≅ H_i(Δ', St') = H_i(Δ, St) ≅ H~_i(Δ)`
(`stellarHomology_of_mem`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F10.Glueing

open F1 F10

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- Internal (suggested): a cone is acyclic. If `a` is a vertex of the complex `K` and `insert a s ∈ K` for every
`s ∈ K`, then `H~_i(K; ℤ) = 0` for every `i` (the empty face included: `K ≠ {∅}`). -/
theorem cone_acyclic [Fintype V] (K : Finset (Finset V)) (hK : IsComplex K) (a : V) (_ha : {a} ∈ K)
    (hcone : ∀ s ∈ K, insert a s ∈ K) (i : ℤ) : Subsingleton (homology K i) := by
  rw [F1.Bridge.vanish_iff K i hK]
  intro z hz hgz
  obtain ⟨hzK, hzg⟩ := Submodule.mem_inf.1 hz
  have hF := F5.Cone.coneFacts (V := V)
  set w : Finset V → ℤ := F5.capRestr a z with hw
  have hwa : ∀ t : Finset V, a ∈ t → w t = 0 := fun t ht => by
    rw [hw, F5.Cone.capRestr_apply, if_pos ht]
  have hcw : F5.capCone a w = fun u => if a ∈ u then z u else 0 := by
    funext u
    rw [F5.Cone.capCone_apply]
    by_cases hu : a ∈ u
    · rw [if_pos hu, if_pos hu, hw, F5.Cone.capRestr_apply, if_neg (Finset.notMem_erase a u),
        Finset.insert_erase hu, ← mul_assoc, F1.Chain.sign_mul_self, one_mul]
    · rw [if_neg hu, if_neg hu]
  have hcc : ∀ x : Finset V → ℤ, F5.capCone a (F5.capCone a x) = 0 := fun x => by
    funext u
    rw [F5.Cone.capCone_apply]
    by_cases hu : a ∈ u
    · rw [if_pos hu, F5.Cone.capCone_apply, if_neg (Finset.notMem_erase a u), mul_zero]
      rfl
    · rw [if_neg hu]
      rfl
  set z0 : Finset V → ℤ := z - F5.capCone a w with hz0
  have hz0a : ∀ t : Finset V, a ∈ t → z0 t = 0 := fun t ht => by
    rw [hz0, Pi.sub_apply, hcw]
    show z t - (if a ∈ t then z t else 0) = 0
    rw [if_pos ht, sub_self]
  have hz0g : z0 ∈ gradeC V i := by
    refine Submodule.sub_mem _ hzg ?_
    rw [hcw, F1.Chain.mem_gradeC]
    intro s hs
    show (if a ∈ s then z s else 0) = 0
    rw [(F1.Chain.mem_gradeC).1 hzg s hs, ite_self]
  refine ⟨F5.capCone a z0, Submodule.mem_inf.2 ⟨?_, hF.cone_grade a i z0 hz0g⟩, ?_⟩
  · rw [F1.Chain.mem_supp]
    intro u hu
    rw [F5.Cone.capCone_apply]
    by_cases hau : a ∈ u
    · rw [if_pos hau]
      have hne : u.erase a ∉ K := fun h => hu (Finset.insert_erase hau ▸ hcone _ h)
      rw [hz0, Pi.sub_apply, hcw]
      show sign u a * (z (u.erase a) - (if a ∈ u.erase a then z (u.erase a) else 0)) = 0
      rw [if_neg (Finset.notMem_erase a u), sub_zero, (F1.Chain.mem_supp).1 hzK _ hne, mul_zero]
    · rw [if_neg hau]
  · have hg0 : gbd z0 = -(w - F5.capCone a (gbd w)) := by
      rw [hz0, map_sub, hgz, hF.cone_bd a w hwa, zero_sub]
    rw [hF.cone_bd a z0 hz0a, hg0, map_neg, map_sub, hcc, sub_zero, hz0]
    abel

theorem relProjHom_bijective_of_acyclic (A B : Finset (Finset V)) (hA : IsComplex A) (hB : IsComplex B)
    (hAB : A ⊆ B) (hacyc : ∀ i : ℤ, Subsingleton (homology A i)) (n : ℤ) :
    Function.Bijective (relProjHom B A n) := by
  have hT : LinearMap.range (inclHom A B n) = LinearMap.ker (relProjHom B A n) :=
    F6.LesExact.exactTotal_of F6.RelChain.bdBd F6.RelChain.sesFacts
      (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts) A B hA hB hAB n
  have hR : LinearMap.range (relProjHom B A n) = LinearMap.ker (connHom B A n (n - 1)) :=
    F6.LesExact.exactRel_of F6.RelChain.bdBd F6.RelChain.sesFacts
      (F6.LesMaps.lesMapFacts_of F6.RelChain.bdBd F6.RelChain.sesFacts) A B hA hB hAB n
  haveI := hacyc n
  haveI := hacyc (n - 1)
  constructor
  · rw [← LinearMap.ker_eq_bot, ← hT, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · rw [← LinearMap.range_eq_top, hR, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x => Subsingleton.elim _ _

/-- Internal: relative homology depends only on `B \ A` (it is definitionally `homology (B \ A)`). -/
noncomputable def relEquivOfSdiff (B A B' A' : Finset (Finset V)) (h : B \ A = B' \ A') (n : ℤ) :
    relHomology B A n ≃ₗ[ℤ] relHomology B' A' n := by
  have key : ∀ D : Finset (Finset V), B \ A = D → (relHomology B A n ≃ₗ[ℤ] homology D n) := by
    intro D hD
    subst hD
    exact LinearEquiv.refl ℤ _
  exact key _ h

section Stellar

variable (Δ : Finset (Finset V)) (τ : Finset V) (n : V)

/-- Internal: a proper subset of `τ` together with a set disjoint from `τ` never contains `τ`. -/
theorem not_subset_union (α β : Finset V) (hα : α ⊂ τ) (hβ : Disjoint β τ) : ¬ τ ⊆ α ∪ β := by
  intro h
  apply hα.2
  intro x hx
  rcases Finset.mem_union.1 (h hx) with h1 | h1
  · exact h1
  · exact absurd hx (Finset.disjoint_left.1 hβ h1)

/-- Internal: `(s ∩ τ) ∪ (s \ τ) = s`. -/
theorem inter_union_sdiff' (s : Finset V) : s ∩ τ ∪ s \ τ = s := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

variable {Δ τ n}

/-- Internal: the stellar subdivision is a complex (from the face description `hM`). -/
theorem stellar_isComplex_of
    (hM : ∀ ρ, ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β))
    (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) (hτne : τ.Nonempty) : IsComplex (stellar Δ τ n) := by
  refine ⟨(hM ∅).2 (Or.inl ⟨hΔ.1, fun h => hτne.ne_empty (Finset.subset_empty.1 h)⟩), ?_⟩
  intro ρ hρ t ht
  rcases (hM ρ).1 hρ with ⟨hρΔ, hρτ⟩ | ⟨α, hα, β, hβ, rfl⟩
  · exact (hM t).2 (Or.inl ⟨hΔ.2 ρ hρΔ t ht, fun h => hρτ (h.trans ht)⟩)
  · obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link Δ τ β).1 hβ
    have hαβ : α ∪ β ⊆ β ∪ τ := Finset.union_subset (hα.1.trans Finset.subset_union_right)
      Finset.subset_union_left
    by_cases hnt : n ∈ t
    · refine (hM t).2 (Or.inr ⟨t.erase n ∩ τ, ?_, t.erase n \ τ, ?_, ?_⟩)
      · refine Finset.ssubset_of_subset_of_ssubset ?_ hα
        intro x hx
        rw [Finset.mem_inter, Finset.mem_erase] at hx
        have hx' := ht hx.1.2
        rw [Finset.mem_insert, Finset.mem_union] at hx'
        rcases hx' with h | h | h
        · exact absurd h hx.1.1
        · exact h
        · exact absurd hx.2 (Finset.disjoint_left.1 hβτ h)
      · have hsub : t.erase n \ τ ⊆ β := by
          intro x hx
          rw [Finset.mem_sdiff, Finset.mem_erase] at hx
          have hx' := ht hx.1.2
          rw [Finset.mem_insert, Finset.mem_union] at hx'
          rcases hx' with h | h | h
          · exact absurd h hx.1.1
          · exact absurd (hα.1 h) hx.2
          · exact h
        exact (F1.Sphere.isComplex_link Δ τ hΔ hτ).2 β hβ _ hsub
      · rw [inter_union_sdiff', Finset.insert_erase hnt]
    · have htab : t ⊆ α ∪ β := (Finset.subset_insert_iff_of_notMem hnt).1 ht
      exact (hM t).2 (Or.inl ⟨hΔ.2 _ hβτΔ t (htab.trans hαβ),
        fun h => not_subset_union τ α β hα hβτ (h.trans htab)⟩)

/-- Internal: no face of the stellar subdivision contains `τ` after removing `n`. -/
theorem not_subset_erase
    (hM : ∀ ρ, ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β))
    (hτ : τ ∈ Δ) (hn : ∀ s ∈ Δ, n ∉ s) (ρ : Finset V) (hρ : ρ ∈ stellar Δ τ n) :
    ¬ τ ⊆ ρ.erase n ∧ (ρ.erase n ∪ τ ∈ Δ ↔ ρ ∉ Δ ∨ ρ ∪ τ ∈ Δ) := by
  rcases (hM ρ).1 hρ with ⟨hρΔ, hρτ⟩ | ⟨α, hα, β, hβ, rfl⟩
  · rw [Finset.erase_eq_of_notMem (hn ρ hρΔ)]
    exact ⟨hρτ, by tauto⟩
  · obtain ⟨hβΔ, hβτ, hβτΔ⟩ := (F1.Sphere.mem_link Δ τ β).1 hβ
    have hnab : n ∉ α ∪ β := fun h => by
      rcases Finset.mem_union.1 h with h | h
      · exact hn τ hτ (hα.1 h)
      · exact hn β hβΔ h
    rw [Finset.erase_insert hnab]
    have hu : α ∪ β ∪ τ = β ∪ τ := by
      ext x
      simp only [Finset.mem_union]
      have := @hα.1 x
      tauto
    refine ⟨not_subset_union τ α β hα hβτ, ?_⟩
    rw [hu]
    exact ⟨fun _ => Or.inl (fun h => hn _ h (Finset.mem_insert_self n _)), fun _ => hβτΔ⟩

/-- Internal: the homology of the stellar subdivision, from the face description `hM`. -/
theorem stellarHomology_of_mem [Fintype V]
    (hM : ∀ ρ, ρ ∈ stellar Δ τ n ↔
      (ρ ∈ Δ ∧ ¬ τ ⊆ ρ) ∨ ∃ α, α ⊂ τ ∧ ∃ β ∈ link Δ τ, ρ = insert n (α ∪ β))
    (hΔ : IsComplex Δ) (hτ : τ ∈ Δ) (hτne : τ.Nonempty) (hn : ∀ s ∈ Δ, n ∉ s) (i : ℤ) :
    Nonempty (homology (stellar Δ τ n) i ≃ₗ[ℤ] homology Δ i) := by
  have hΔ' : IsComplex (stellar Δ τ n) := stellar_isComplex_of hM hΔ hτ hτne
  have hNS := not_subset_erase hM hτ hn
  obtain ⟨v, hv⟩ := hτne
  set St : Finset (Finset V) := Δ.filter (fun ρ => ρ ∪ τ ∈ Δ) with hSt
  have mSt : ∀ ρ, ρ ∈ St ↔ ρ ∈ Δ ∧ ρ ∪ τ ∈ Δ := fun ρ => Finset.mem_filter
  have hStC : IsComplex St := by
    refine ⟨(mSt ∅).2 ⟨hΔ.1, by rw [Finset.empty_union]; exact hτ⟩, ?_⟩
    intro s hs t hts
    rw [mSt] at hs ⊢
    exact ⟨hΔ.2 s hs.1 t hts, hΔ.2 _ hs.2 _ (Finset.union_subset_union hts subset_rfl)⟩
  have hStv : {v} ∈ St := by
    rw [mSt, Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hv)]
    exact ⟨hΔ.2 τ hτ _ (Finset.singleton_subset_iff.2 hv), hτ⟩
  have hStcone : ∀ s ∈ St, insert v s ∈ St := by
    intro s hs
    rw [mSt] at hs ⊢
    have he : insert v s ∪ τ = s ∪ τ := by
      rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right s hv)]
    rw [he]
    refine ⟨hΔ.2 _ hs.2 _ ?_, hs.2⟩
    exact Finset.insert_subset (Finset.mem_union_right s hv) Finset.subset_union_left
  set Co : Finset (Finset V) := (stellar Δ τ n).filter (fun ρ => ρ.erase n ∪ τ ∈ Δ) with hCo
  have mCo : ∀ ρ, ρ ∈ Co ↔ ρ ∈ stellar Δ τ n ∧ ρ.erase n ∪ τ ∈ Δ := fun ρ => Finset.mem_filter
  have hCoC : IsComplex Co := by
    refine ⟨(mCo ∅).2 ⟨hΔ'.1, by rw [Finset.erase_empty, Finset.empty_union]; exact hτ⟩, ?_⟩
    intro s hs t hts
    rw [mCo] at hs ⊢
    exact ⟨hΔ'.2 s hs.1 t hts,
      hΔ.2 _ hs.2 _ (Finset.union_subset_union (Finset.erase_subset_erase n hts) subset_rfl)⟩
  have hCon : {n} ∈ Co := by
    rw [mCo, Finset.erase_singleton, Finset.empty_union]
    refine ⟨(hM {n}).2 (Or.inr ⟨∅, Finset.empty_ssubset.2 ⟨v, hv⟩, ∅,
      (F1.Sphere.isComplex_link Δ τ hΔ hτ).1, by simp⟩), hτ⟩
  have hCocone : ∀ s ∈ Co, insert n s ∈ Co := by
    intro s hs
    rw [mCo] at hs ⊢
    rw [Finset.erase_insert_eq_erase]
    refine ⟨?_, hs.2⟩
    have hns := (hNS s hs.1).1
    have hdis : Disjoint (s.erase n \ τ) τ := Finset.sdiff_disjoint
    have hβ : s.erase n \ τ ∈ link Δ τ := by
      rw [F1.Sphere.mem_link, Finset.sdiff_union_self_eq_union]
      exact ⟨hΔ.2 _ hs.2 _ (Finset.sdiff_subset.trans Finset.subset_union_left), hdis, hs.2⟩
    have hα : s.erase n ∩ τ ⊂ τ :=
      ssubset_of_subset_not_subset Finset.inter_subset_right
        (fun h => hns (h.trans Finset.inter_subset_left))
    refine (hM _).2 (Or.inr ⟨s.erase n ∩ τ, hα, s.erase n \ τ, hβ, ?_⟩)
    rw [inter_union_sdiff', Finset.insert_erase_eq_insert]
  have key : Δ \ St = stellar Δ τ n \ Co := by
    ext ρ
    rw [Finset.mem_sdiff, Finset.mem_sdiff, mSt, mCo]
    constructor
    · rintro ⟨hρΔ, hns⟩
      have hρτ : ρ ∪ τ ∉ Δ := fun h => hns ⟨hρΔ, h⟩
      have hρ' : ρ ∈ stellar Δ τ n := (hM ρ).2 (Or.inl ⟨hρΔ, fun h => hρτ (by
        rw [Finset.union_eq_left.2 h]; exact hρΔ)⟩)
      refine ⟨hρ', fun h => ?_⟩
      rcases (hNS ρ hρ').2.1 h.2 with h1 | h1
      · exact h1 hρΔ
      · exact hρτ h1
    · rintro ⟨hρ', hnc⟩
      have h2 : ¬ (ρ.erase n ∪ τ ∈ Δ) := fun h => hnc ⟨hρ', h⟩
      rw [(hNS ρ hρ').2, not_or, not_not] at h2
      exact ⟨h2.1, fun h => h2.2 h.2⟩
  have hacSt : ∀ j : ℤ, Subsingleton (homology St j) := fun j => cone_acyclic St hStC v hStv hStcone j
  have hacCo : ∀ j : ℤ, Subsingleton (homology Co j) := fun j => cone_acyclic Co hCoC n hCon hCocone j
  let e1 := LinearEquiv.ofBijective _
    (relProjHom_bijective_of_acyclic St Δ hStC hΔ (Finset.filter_subset _ _) hacSt i)
  let e3 := LinearEquiv.ofBijective _
    (relProjHom_bijective_of_acyclic Co (stellar Δ τ n) hCoC hΔ' (Finset.filter_subset _ _) hacCo i)
  exact ⟨e3.trans ((relEquivOfSdiff _ _ _ _ key i).symm.trans e1.symm)⟩

end Stellar

theorem stellarHomology_of (hMem : StellarMemProp) : StellarHomologyProp := by
  intro W _ _ Δ τ n hΔ hτ hτne hn i
  exact stellarHomology_of_mem (fun ρ => hMem W Δ τ n ρ) hΔ hτ hτne hn i

end F10.Glueing
