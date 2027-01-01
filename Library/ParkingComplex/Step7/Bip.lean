/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step7.Bridge

@[expose] public section

/-!
# A colour-changing involution of a finite graph

HAND PROOF. Let `φ` be an automorphism of a finite graph with `φ² = 1` that sends each vertex to a vertex of the other colour of a colouring with two
colours. Then `φ` is a bijection between the two colour classes. So the classes have the same size, and the number of vertices is even.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F7.Bip

variable {V : Type*}

theorem bip_swap_card_even' [Fintype V] (G : SimpleGraph V) (c : V → Bool) (φ : G ≃g G)
    (hinv : ∀ v, φ (φ v) = v) (hswap : ∀ v, c (φ v) ≠ c v) :
    Even (Fintype.card V) := by
  classical
  have hXY : (Finset.univ.filter fun v => c v = true).card
      = (Finset.univ.filter fun v => ¬ c v = true).card := by
    apply Finset.card_nbij' (fun v => φ v) (fun v => φ v)
    · intro v hv
      have hv' : c v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hs := hswap v
      rw [hv'] at hs
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · intro v hv
      have hv' : ¬ c v = true := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      have hs := hswap v
      rw [Bool.not_eq_true] at hv'
      rw [hv', ne_eq, Bool.not_eq_false] at hs
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · intro v _
      exact hinv v
    · intro v _
      exact hinv v
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (fun v => c v = true)
  rw [Finset.card_univ] at hsum
  exact ⟨(Finset.univ.filter fun v => c v = true).card, by omega⟩

end F7.Bip
