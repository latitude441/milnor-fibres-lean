/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# The part over a fixed factor

HAND PROOF. Let `π(j) = j`, and let `T` act on the fibre over `j` as a map `T_j` on `CPF(P_j)`. The
embedding `v ↦ (j, v)` carries a set of vertices to a face of the join exactly when the set is a
face of `CPF(P_j)`, as the other fibres are empty (`fib_face_iff`). It commutes with `T_j` and `T`.
By the transport of invariant faces, the complex of the invariant faces of `CPF(P_j)` is isomorphic
to the subcomplex of `K(P, T)` on the atoms in the fibre over `j`. An atom is in this fibre exactly
when its index set is contained in `{j, π(j)} = {j}`, so this subcomplex is the part of `K(P, T)`
over the orbit of `j` (`filter_eq_orbPart`). The second clause of `orbPart_fixed` says that the part
belongs to the class of such complexes when the diagram map is an involution that keeps the matrix
and the colours; it holds by the definition of the class.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

namespace PieceFix

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

/-- Every element of a face of an orbit complex `O_T(Y)` is (the vertex of) an atom of `Y` under `T`. -/
theorem mem_atoms_of_mem_orbitC {V : Type*} [LinearOrder V] (Y : Finset (Finset V)) (T : V → V)
    (A : Finset (AtomOf V)) (hA : A ∈ orbitC Y T) (a : AtomOf V) (ha : a ∈ A) : a.val ∈ atoms Y T := by
  unfold orbitC at hA
  rw [Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp (hA.1 ha)
  exact hb

section PresInternal

variable {B W : Type} [Group W]

/-- The fibre embedding `v ↦ (j, v)` of the vertices of factor `j` into the vertex type of `CPF(P)` (Sigma pairs,
no casts; stated for `PVtx pres`, so that every use unifies first-order). -/
def pfib (pres : ParaPres B W) (j : Fin pres.r) : CPFVtx (pres.Q j).B ↪ PVtx pres :=
  ⟨fun v => toLex ⟨j, v⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (toLex.injective h)).2⟩

/-- `pfib` on a vertex, as a Sigma pair. -/
theorem pfib_apply (pres : ParaPres B W) (j : Fin pres.r) (v : CPFVtx (pres.Q j).B) :
    pfib pres j v = (toLex ⟨j, v⟩ : PVtx pres) :=
  rfl

/-- Membership of a vertex of fibre `j` in the image of a set under `pfib pres j`. -/
theorem mem_map_pfib (pres : ParaPres B W) (j : Fin pres.r) (s : Finset (CPFVtx (pres.Q j).B))
    (v : CPFVtx (pres.Q j).B) : (toLex ⟨j, v⟩ : PVtx pres) ∈ s.map (pfib pres j) ↔ v ∈ s :=
  Finset.mem_map' (pfib pres j)

/-- A vertex of another fibre `k ≠ j` is not in the image of `pfib pres j`. -/
theorem not_mem_map_pfib (pres : ParaPres B W) (j k : Fin pres.r) (hk : k ≠ j)
    (s : Finset (CPFVtx (pres.Q j).B)) (v : CPFVtx (pres.Q k).B) :
    (toLex ⟨k, v⟩ : PVtx pres) ∉ s.map (pfib pres j) := by
  intro hv
  obtain ⟨w, -, hw⟩ := Finset.mem_map.mp hv
  rw [pfib_apply] at hw
  exact hk (Sigma.mk.inj_iff.mp (toLex.injective hw)).1.symm

theorem cpfP_isComplex' (pres : ParaPres B W) : IsComplex (cpfP pres) :=
  JoinApi.joinF_isComplex _ fun _ => F16.cpf_isComplex _ _

/-- The faces of `CPF(P)` inside the fibre of factor `j` are exactly the images under `pfib pres j` of the faces of
`CPF(P_j)` (the other fibres take the empty face). -/
theorem fib_face_iff (pres : ParaPres B W) (j : Fin pres.r) (s : Finset (CPFVtx (pres.Q j).B)) :
    s ∈ cpf (pres.Q j).cs (pres.Q j).chi ↔ s.map (pfib pres j) ∈ cpfP pres := by
  unfold cpfP
  rw [JoinApi.mem_joinF_iff]
  constructor
  · intro hs k
    by_cases hk : k = j
    · subst hk
      exact ⟨s, hs, fun v => mem_map_pfib pres _ s v⟩
    · refine ⟨∅, (F16.cpf_isComplex _ _).1, fun v => ?_⟩
      exact iff_of_false (not_mem_map_pfib pres j k hk s v) (Finset.notMem_empty v)
  · intro h
    obtain ⟨t, ht, htv⟩ := h j
    have hst : s = t := by
      ext v
      exact (mem_map_pfib pres j s v).symm.trans (htv v)
    rw [hst]
    exact ht

/-- A vertex of `CPF(P)` over the factor `j` lies in the image under `pfib pres j` of the vertices of `CPF(P_j)`. -/
theorem mem_map_verts_of_fst (pres : ParaPres B W) (j : Fin pres.r) (x : PVtx pres)
    (hx : x ∈ verts (cpfP pres)) (hxj : (ofLex x).1 = j) :
    x ∈ (verts (cpf (pres.Q j).cs (pres.Q j).chi)).map (pfib pres j) := by
  obtain ⟨k, v⟩ := x
  change k = j at hxj
  subst hxj
  have hv := (JoinApi.mem_verts_joinF (fun i => cpf (pres.Q i).cs (pres.Q i).chi)
    (fun _ => F16.cpf_isComplex _ _) _ v).mp hx
  exact (mem_map_pfib pres _ _ v).mpr hv

/-- For a set `s` of vertices of `CPF(P)` and `π j = j`: `s` lies in the fibre of `j` (as the image of vertices of
`CPF(P_j)`) iff its fibre indices lie in the `π`-orbit `{j, π j} = {j}`. -/
theorem subset_map_iff_fibIdx (pres : ParaPres B W) (π : Equiv.Perm (Fin pres.r)) (j : Fin pres.r)
    (hj : π j = j) (s : Finset (PVtx pres)) (hs : s ⊆ verts (cpfP pres)) :
    s ⊆ (verts (cpf (pres.Q j).cs (pres.Q j).chi)).map (pfib pres j) ↔ fibIdx s ⊆ {j, π j} := by
  constructor
  · intro h k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (h hx)
    exact Finset.mem_insert_self j {π j}
  · intro h x hx
    have hk : (ofLex x).1 ∈ fibIdx s := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hxj : (ofLex x).1 = j := by
      rcases Finset.mem_insert.mp (h hk) with h1 | h1
      · exact h1
      · exact (Finset.mem_singleton.mp h1).trans hj
    exact mem_map_verts_of_fst pres j x (hs hx) hxj

/-- For `π j = j`: the part of `K(P, T) = O_T(CPF(P))` transported from factor `j` (the faces all of whose atoms
lie in the fibre of `j`) is the orbit part `K_{j}` (`orbPart`, atoms over `{j, π j}`). The filter predicate `p`
and its decidability instance `inst` are arguments matched by unification (the two filters come from different
contexts; compared through `Finset.mem_filter`, never by `rfl`). -/
theorem filter_eq_orbPart (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (j : Fin pres.r) (hj : π j = j) {p : Finset (AtomOf (PVtx pres)) → Prop} {inst : DecidablePred p}
    (hp : ∀ A, p A ↔ ∀ a ∈ A, a.val ⊆ (verts (cpf (pres.Q j).cs (pres.Q j).chi)).map (pfib pres j)) :
    @Finset.filter _ p inst (orbitC (cpfP pres) T) = orbPart pres T π j := by
  have hsub : ∀ A ∈ orbitC (cpfP pres) T, ∀ a ∈ A, a.val ⊆ verts (cpfP pres) := by
    intro A hA a ha
    have hat := mem_atoms_of_mem_orbitC (cpfP pres) T A hA a ha
    exact JoinApi.face_subset_verts (cpfP pres) (cpfP_isComplex' pres) a.val (F16.atoms_spec _ _ a.val hat).1
  ext A
  unfold orbPart memberK
  rw [@Finset.mem_filter _ p inst, Finset.mem_filter]
  refine and_congr_right fun hA => ?_
  rw [hp A]
  constructor
  · intro h a ha
    exact (subset_map_iff_fibIdx pres π j hj a.val (hsub A hA a ha)).mp (h a ha)
  · intro h a ha
    exact (subset_map_iff_fibIdx pres π j hj a.val (hsub A hA a ha)).mpr (h a ha)

end PresInternal

section Exports

theorem orbPart_fixed {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (j : Fin pres.r) (hj : π j = j) (F : Option F16.Refl) (u : (pres.Q j).G)
    (δ : Equiv.Perm (pres.Q j).B)
    (hTj : ∀ v ∈ verts (cpf (pres.Q j).cs (pres.Q j).chi),
      T (toLex ⟨j, v⟩) = toLex ⟨j, pieceT (pres.Q j) F u δ v⟩) :
    SimpIso (orbPart pres T π j) (piece (pres.Q j) F u δ) ∧
      (IsColDiag (pres.Q j) δ → δ * δ = 1 → InPStar (orbPart pres T π j)) := by
  have h1 := JoinApi.orbitC_transport (cpf (pres.Q j).cs (pres.Q j).chi) (pieceT (pres.Q j) F u δ)
    (cpfP pres) T (F16.cpf_isComplex _ _) (cpfP_isComplex' pres) (pfib pres j) (fib_face_iff pres j) hTj
  rw [filter_eq_orbPart pres T π j hj (fun A => Iff.rfl)] at h1
  have h2 : SimpIso (orbPart pres T π j) (piece (pres.Q j) F u δ) := F16.Glue.simpIso_symm _ _ h1
  exact ⟨h2, fun hcol hinv => Or.inr ⟨pres.Q j, F, u, δ, hcol, hinv, h2⟩⟩

end Exports

end PieceFix

end F18
