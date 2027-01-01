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
# The stabilizer of a face fixes each vertex

HAND PROOF. Let `u ∈ W` map a face `s` of `CPF(W)` to itself. For a vertex `v ∈ s` the vertex `u v`
is in `s` and has the same root as `v`, because `W` does not change the root. Two vertices of a face
with the same root are equal, so `u v = v`. The other direction is clear.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F18

namespace StabApi

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Exports

section APIc

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_stabF_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) (hs : s ∈ cpf cs χ) (u : W) :
    u ∈ stabF cs s ↔ ∀ v ∈ s, act cs u v = v := by
  constructor
  · intro h v hv
    have h' : s.image (act cs u) = s := h
    have hmem : act cs u v ∈ s := by
      have h'' := Finset.mem_image_of_mem (act cs u) hv
      rwa [h'] at h''
    exact F16.cpf_root_injOn cs χ s hs (act cs u v) hmem v hv rfl
  · intro h
    show s.image (act cs u) = s
    rw [Finset.image_congr (g := id) (fun v hv => h v hv), Finset.image_id]

end APIc

end Exports

end StabApi

end F18
