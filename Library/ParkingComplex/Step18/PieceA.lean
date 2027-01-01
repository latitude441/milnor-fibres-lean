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
# Invariant faces of a join split over the orbits of the factors

HAND PROOF. Let `CPF(P)` be the join of the complexes of the factors, and let `T` be an automorphism
that sends the fibre `j` to the fibre `π(j)`, such that `T²` keeps each fibre. Then `π(π(j)) = j`
for each fibre `j` with a vertex.

(1) Let `a` be an atom, `x ∈ a` a vertex over `j`, and let `b` be the part of `a` over `{j, π(j)}`.
`T` maps `b` into itself and is injective, so `b` is a non-empty invariant face in `a`. By the
minimality of atoms `b = a` (`atom_fibIdx_subset`).

(2) Let `A` be a set of atoms. If `A` is a face, each subset is a face. Conversely, let the part of
`A` over each orbit `{j, π(j)}` be a face. The union of `A` is a face of the join if each of its
fibres is a face. By (1) the fibre over `k` has only vertices of atoms over the orbit of `k`, so it
is the fibre of the union of that part, which is a face (`memberK_iff_parts`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

namespace PieceA

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Generic

variable {V : Type*} [LinearOrder V]

theorem eq_atom_of_subset (Y : Finset (Finset V)) (T : V → V) (a : Finset V) (ha : a ∈ atoms Y T)
    (b : Finset V) (hbY : b ∈ Y) (hba : b ⊆ a) (hb : b.Nonempty) (hmaps : ∀ y ∈ b, T y ∈ b)
    (hinj : Set.InjOn T ↑b) : b = a := by
  unfold atoms at ha
  rw [Finset.mem_filter] at ha
  refine ha.2.2.2 b hbY hba hb ?_
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    exact hmaps y hy
  · exact (Finset.card_image_of_injOn hinj).ge

theorem map_mem_atom (Y : Finset (Finset V)) (T : V → V) (a : Finset V) (ha : a ∈ atoms Y T)
    (y : V) (hy : y ∈ a) : T y ∈ a :=
  (Finset.ext_iff.mp (atoms_spec Y T a ha).2.2 (T y)).mp (Finset.mem_image_of_mem T hy)

end Generic

section Internal

variable {B W : Type} [Group W]

theorem cpfP_isComplex_aux (pres : ParaPres B W) : IsComplex (cpfP pres) :=
  JoinApi.joinF_isComplex _ fun j => cpf_isComplex (pres.Q j).cs (pres.Q j).chi

/-- (L0) Every face of `CPF(P)` is a set of its vertices. -/
theorem cpfP_face_subset_verts_aux (pres : ParaPres B W) : ∀ s ∈ cpfP pres, s ⊆ verts (cpfP pres) :=
  JoinApi.face_subset_verts _ (cpfP_isComplex_aux pres)

/-- `pact` keeps the fibre index (by definition). -/
theorem fst_pact (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres) :
    (ofLex (pact pres g x)).1 = (ofLex x).1 := rfl

/-- (L1) `π` is an involution on the fibres that carry a vertex of `CPF(P)`: the fibre of `T (T v)` is
`π (π k)` by (A0) twice, and it is `k` by (A2) (`pact` keeps the fibre). -/
theorem pi_pi_of_mem_verts (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) (v : PVtx pres)
    (hv : v ∈ verts (cpfP pres)) : π (π (ofLex v).1) = (ofLex v).1 := by
  have hTv : T v ∈ verts (cpfP pres) := hT.1.mapsTo hv
  have h1 : (ofLex (T (T v))).1 = π (ofLex (T v)).1 := hA0 (T v) hTv
  rw [hA0 v hv, hA2 v hv, fst_pact] at h1
  exact h1.symm

/-- PART 1: every atom of `T` on `CPF(P)` lies over one `π`-orbit `{j, π j}` of factors. For `x` in the atom
`a` with fibre `j`, the part of `a` over `{j, π j}` is a nonempty face, mapped into itself by `T` ((A0) and
(L1)) and injectively, hence `T`-invariant, hence equal to `a` by the minimality of atoms. -/
theorem atom_fibIdx_subset (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    ∀ a ∈ atoms (cpfP pres) T, ∃ j, fibIdx a ⊆ {j, π j} := by
  intro a ha
  obtain ⟨haY, ⟨x, hx⟩, -⟩ := atoms_spec _ _ a ha
  have hav : a ⊆ verts (cpfP pres) := cpfP_face_subset_verts_aux pres a haY
  obtain ⟨j, hj⟩ : ∃ j, (ofLex x).1 = j := ⟨_, rfl⟩
  have hjj : π (π j) = j := by
    have h := pi_pi_of_mem_verts pres T π g2 hT hA0 hA2 x (hav hx)
    rw [hj] at h
    exact h
  obtain ⟨b, hbdef⟩ : ∃ b : Finset (PVtx pres),
      b = a.filter (fun y => (ofLex y).1 ∈ ({j, π j} : Finset (Fin pres.r))) := ⟨_, rfl⟩
  have hmemb : ∀ y, y ∈ b ↔ y ∈ a ∧ (ofLex y).1 ∈ ({j, π j} : Finset (Fin pres.r)) := by
    intro y
    rw [hbdef, Finset.mem_filter]
  have hba : b ⊆ a := fun y hy => ((hmemb y).mp hy).1
  have hbY : b ∈ cpfP pres := (cpfP_isComplex_aux pres).2 a haY b hba
  have hxb : x ∈ b := by
    refine (hmemb x).mpr ⟨hx, ?_⟩
    rw [hj]
    exact Finset.mem_insert_self j _
  have hinj : Set.InjOn T ↑b := hT.1.injOn.mono (Finset.coe_subset.mpr (hba.trans hav))
  have hmaps : ∀ y ∈ b, T y ∈ b := by
    intro y hy
    obtain ⟨hya, hyj⟩ := (hmemb y).mp hy
    refine (hmemb (T y)).mpr ⟨map_mem_atom _ _ a ha y hya, ?_⟩
    rw [hA0 y (hav hya)]
    rw [Finset.mem_insert, Finset.mem_singleton] at hyj ⊢
    rcases hyj with h | h
    · right
      rw [h]
    · left
      rw [h, hjj]
  have hbeq : b = a := eq_atom_of_subset _ _ a ha b hbY hba ⟨x, hxb⟩ hmaps hinj
  refine ⟨j, ?_⟩
  intro k hk
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
  rw [← hbeq] at hy
  exact ((hmemb y).mp hy).2

/-- PART 2: a set `A` of atoms is a face of `K(P, T)` iff for every `j` its subset over `{j, π j}` is a face of
the orbit part. (→) `K(P, T)` is a complex; (←) the union of `A` is a face of the join `CPF(P)`, fibre by fibre:
its fibre over `k` is the fibre over `k` of the union of the `{k, π k}`-part of `A` (PART 1 and (L1)). -/
theorem memberK_iff_parts (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    ∀ A ⊆ verts (memberK pres T),
      (A ∈ memberK pres T ↔ ∀ j, A.filter (fun a => fibIdx a.val ⊆ {j, π j}) ∈ orbPart pres T π j) := by
  intro A hA
  have hYc : IsComplex (cpfP pres) := cpfP_isComplex_aux pres
  have hKc : IsComplex (memberK pres T) := orbitC_isComplex _ T hYc
  constructor
  · intro hAK j
    refine Finset.mem_filter.mpr ⟨hKc.2 A hAK _ (Finset.filter_subset _ _), ?_⟩
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro hparts
    have hAat : A ⊆ (atoms (cpfP pres) T).map (AtomOf.emb (PVtx pres)) := by
      intro a ha
      have ha' : a ∈ verts (orbitC (cpfP pres) T) := hA ha
      rw [verts_orbitC (cpfP pres) T] at ha'
      exact ha'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAat, ?_⟩
    refine (JoinApi.mem_joinF_iff (fun j => cpf (pres.Q j).cs (pres.Q j).chi) _).mpr ?_
    intro k
    have hk := (Finset.mem_filter.mp (Finset.mem_filter.mp (hparts k)).1).2
    obtain ⟨t, ht, htiff⟩ := (JoinApi.mem_joinF_iff (fun j => cpf (pres.Q j).cs (pres.Q j).chi) _).mp hk k
    refine ⟨t, ht, fun v => Iff.trans ?_ (htiff v)⟩
    constructor
    · intro hv
      obtain ⟨a, haA, hva⟩ := Finset.mem_biUnion.mp hv
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, ?_⟩, hva⟩
      obtain ⟨a', ha', hae⟩ := Finset.mem_map.mp (hAat haA)
      have hval : a.val = a' := (congrArg AtomOf.val hae).symm
      rw [hval] at hva ⊢
      obtain ⟨j, hj⟩ := atom_fibIdx_subset pres T π g2 hT hA0 hA2 a' ha'
      have hvv : toLex (⟨k, v⟩ : Σ j, CPFVtx (pres.Q j).B) ∈ verts (cpfP pres) :=
        cpfP_face_subset_verts_aux pres a' (atoms_spec _ _ a' ha').1 hva
      have hkk : π (π k) = k := pi_pi_of_mem_verts pres T π g2 hT hA0 hA2 _ hvv
      have hkj : k ∈ ({j, π j} : Finset (Fin pres.r)) := hj (Finset.mem_image.mpr ⟨_, hva, rfl⟩)
      intro i hi
      have hij : i ∈ ({j, π j} : Finset (Fin pres.r)) := hj hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hkj hij ⊢
      rcases hkj with rfl | rfl
      · exact hij
      · rcases hij with rfl | rfl
        · right
          exact (π.injective hkk).symm
        · left
          rfl
    · intro hv
      exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _) hv

end Internal

section Exports

theorem memberK_orbit_join {B W : Type} [Group W] (pres : ParaPres B W) (T : PVtx pres → PVtx pres)
    (π : Equiv.Perm (Fin pres.r)) (g2 : ∀ j, (pres.Q j).G) (hT : IsSimpAut (cpfP pres) T)
    (hA0 : ∀ v ∈ verts (cpfP pres), (ofLex (T v)).1 = π (ofLex v).1)
    (hA2 : ∀ v ∈ verts (cpfP pres), T (T v) = pact pres g2 v) :
    (∀ a ∈ atoms (cpfP pres) T, ∃ j, fibIdx a ⊆ {j, π j}) ∧
      ∀ A ⊆ verts (memberK pres T),
        (A ∈ memberK pres T ↔ ∀ j, A.filter (fun a => fibIdx a.val ⊆ {j, π j}) ∈ orbPart pres T π j) := by
  exact ⟨atom_fibIdx_subset pres T π g2 hT hA0 hA2, memberK_iff_parts pres T π g2 hT hA0 hA2⟩

end Exports

end PieceA

end F18
