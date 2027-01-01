/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step53.EmbApi
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# The stabiliser of a face as a product of irreducible Coxeter groups

HAND PROOF. Let the stabiliser of a face be a conjugate `z W_K z⁻¹` of a parabolic subgroup. The theorem `pres_core` gives a presentation of it as a
product of irreducible Coxeter systems, with colourings, whose ranks have the sum `|K|`. Take for the blocks the connected components of the Coxeter
graph on `K`. Nodes of different components have no edge, so their label is `2`; each block is nonempty and connected. For such a division
`pres_of_partition` builds the data: for each block the Coxeter system of `Step53.EmbApi`, with the inherited colours, and the injective homomorphism
to `W` followed by the conjugation with `z`. The images generate `z W_K z⁻¹`, because the simple reflections of the blocks are those of `K`. The count
of the ranks is the count of the disjoint blocks.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F53

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace PresApi

/-- Assembly of a presentation from a partition `C` of `K` into blocks that are pairwise orthogonal (`M = 2`
across blocks), nonempty and connected in the Coxeter graph of the restricted matrix: one factor per block
(`EmbApi.restrict_embed`), `y = z`, `e j = Subtype.val`, `iota j = conj z ∘ ι_j`. -/
theorem pres_of_partition {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (z : W)
    (K : Finset B)
    (hstab : stabF cs σ = (F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom)
    (r : ℕ) (C : Fin r → Finset B)
    (hdisj : ∀ j j' b, b ∈ C j → b ∈ C j' → j = j')
    (hcov : ∀ b, b ∈ K ↔ ∃ j, b ∈ C j)
    (hcross : ∀ j j' i i', j ≠ j' → i ∈ C j → i' ∈ C j' → M i i' = 2)
    (hne : ∀ j, (C j).Nonempty)
    (hconn : ∀ j (MC : CoxeterMatrix (C j)), (∀ i i' : C j, MC i i' = M i i') →
      (F16.coxeterGraph MC).Preconnected) :
    ∃ pres : ParaPres B W, IsParaPres cs χ σ pres ∧ rankP pres = K.card := by
  choose G inst MC csC ι hM hs hinj using fun j => EmbApi.restrict_embed cs (C j)
  have hcomm : ∀ j (i i' : C j), χ.colour i = χ.colour i' →
      @Commute (G j) (inst j).toMul ((csC j).simple i) ((csC j).simple i') := by
    intro j i i' h
    let instj := inst j
    show (csC j).simple i * (csC j).simple i' = (csC j).simple i' * (csC j).simple i
    apply hinj j
    rw [map_mul, map_mul, hs, hs]
    exact χ.comm _ _ h
  let fac : Fin r → CoxFactor := fun j =>
    { B := C j, M := MC j, G := G j, instGroup := inst j,
      instFinite := @Finite.of_injective (G j) W _ (ι j) (hinj j),
      cs := csC j, chi := ⟨fun i => χ.colour i, hcomm j⟩,
      irr := ⟨(hne j).coe_sort, { preconnected := hconn j (MC j) (hM j), nonempty := (hne j).coe_sort }⟩ }
  let pres : ParaPres B W :=
    { r := r, Q := fac, y := z, e := fun j (i : C j) => (i : B),
      iota := fun j => (MulAut.conj z).toMonoidHom.comp (ι j) }
  have hU : (⋃ j, Set.range (fun i : C j => (i : B))) = (K : Set B) := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_coe, hcov]
    constructor
    · rintro ⟨j, i, rfl⟩
      exact ⟨j, i.2⟩
    · rintro ⟨j, h⟩
      exact ⟨j, ⟨b, h⟩, rfl⟩
  refine ⟨pres, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j i
    change (MulAut.conj z) (ι j ((csC j).simple i)) = z * cs.simple i * z⁻¹
    rw [hs, MulAut.conj_apply]
  · intro j i i'
    exact hM j i i'
  · intro j i
    rfl
  · rintro ⟨j, i⟩ ⟨j', i'⟩ h
    change (i : B) = (i' : B) at h
    obtain rfl := hdisj j j' i i.2 (h ▸ i'.2)
    obtain rfl : i = i' := Subtype.ext h
    rfl
  · intro j j' i i' hjj
    exact hcross j j' i i' hjj i.2 i'.2
  · intro j a b h
    change (MulAut.conj z) (ι j a) = (MulAut.conj z) (ι j b) at h
    exact hinj j ((MulAut.conj z).injective h)
  · rw [hstab]
    change _ = (F16.parabolic cs (⋃ j, Set.range (fun i : C j => (i : B)))).map
      (MulAut.conj z).toMonoidHom
    rw [hU]
  · change ∑ j, Fintype.card (C j) = K.card
    simp only [Fintype.card_coe]
    have hK : K = Finset.univ.biUnion C := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hcov]
    rw [hK, Finset.card_biUnion]
    intro j _ j' _ hjj
    exact Finset.disjoint_left.2 fun b h1 h2 => hjj (hdisj j j' b h1 h2)

theorem pres_core {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (z : W) (K : Finset B)
    (hstab : stabF cs σ = (F16.parabolic cs (K : Set B)).map (MulAut.conj z).toMonoidHom) :
    ∃ pres : ParaPres B W, IsParaPres cs χ σ pres ∧ rankP pres = K.card := by
  classical
  let Γ : SimpleGraph (K : Set B) := (F16.coxeterGraph M).induce (K : Set B)
  have : Finite Γ.ConnectedComponent :=
    Finite.of_surjective Γ.connectedComponentMk fun c => c.exists_rep
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite _
  let enum : Fin (Fintype.card Γ.ConnectedComponent) ≃ Γ.ConnectedComponent := (Fintype.equivFin _).symm
  let C : Fin (Fintype.card Γ.ConnectedComponent) → Finset B := fun j =>
    K.filter fun b => ∃ h : b ∈ K, Γ.connectedComponentMk ⟨b, h⟩ = enum j
  have hmem : ∀ j b, b ∈ C j ↔ ∃ h : b ∈ K, Γ.connectedComponentMk ⟨b, h⟩ = enum j := by
    intro j b
    simp only [C, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hadj : ∀ (a b : B) (ha : a ∈ K) (hb : b ∈ K), a ≠ b → M a b ≠ 2 →
      Γ.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b ha hb hab h
    show (F16.coxeterGraph M).Adj a b
    simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj]
    exact ⟨hab, Or.inl h⟩
  refine pres_of_partition cs χ σ z K hstab _ C ?_ ?_ ?_ ?_ ?_
  · intro j j' b h1 h2
    obtain ⟨h, e1⟩ := (hmem j b).1 h1
    obtain ⟨h', e2⟩ := (hmem j' b).1 h2
    exact enum.injective (e1.symm.trans e2)
  · intro b
    constructor
    · intro hb
      exact ⟨enum.symm (Γ.connectedComponentMk ⟨b, hb⟩),
        (hmem _ b).2 ⟨hb, (enum.apply_symm_apply _).symm⟩⟩
    · rintro ⟨j, hj⟩
      exact ((hmem j b).1 hj).1
  · intro j j' i i' hjj hi hi'
    obtain ⟨h, e1⟩ := (hmem j i).1 hi
    obtain ⟨h', e2⟩ := (hmem j' i').1 hi'
    by_contra hM2
    have hne : i ≠ i' := by
      rintro rfl
      exact hjj (enum.injective (e1.symm.trans e2))
    exact hjj (enum.injective (e1.symm.trans
      ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (hadj i i' h h' hne hM2)).trans e2)))
  · intro j
    obtain ⟨v, hv⟩ := (enum j).exists_rep
    exact ⟨v.1, (hmem j v.1).2 ⟨v.2, hv⟩⟩
  · intro j MC hMC u v
    obtain ⟨hu, eu⟩ := (hmem j u.1).1 u.2
    obtain ⟨hv, ev⟩ := (hmem j v.1).1 v.2
    have hreach := (enum j).reachable_toSimpleGraph (u := ⟨u.1, hu⟩) (v := ⟨v.1, hv⟩)
      (((enum j).mem_supp_iff _).2 eu) (((enum j).mem_supp_iff _).2 ev)
    let f : (enum j).toSimpleGraph →g F16.coxeterGraph MC :=
      { toFun := fun x => ⟨x.1.1, (hmem j x.1.1).2 ⟨x.1.2, ((enum j).mem_supp_iff x.1).1 x.2⟩⟩
        map_rel' := by
          intro x y hxy
          have hxy' : (F16.coxeterGraph M).Adj x.1.1 y.1.1 := hxy
          unfold F16.coxeterGraph at hxy' ⊢
          rw [SimpleGraph.fromRel_adj] at hxy' ⊢
          refine ⟨fun h => hxy'.1 (congrArg (fun a : C j => (a : B)) h), ?_⟩
          rw [hMC, hMC]
          exact hxy'.2 }
    exact hreach.map f

end PresApi

end F53
