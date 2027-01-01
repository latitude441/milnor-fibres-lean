/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PfSubIff
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap

@[expose] public section

/-!
# Each face of the `m`-cluster complex is in an `m`-cluster

HAND PROOF. Exchange the two colours: this turns the complex `gammaP` into the complex `gammaM` (`gammaP_eq_gammaM_swap`). The map `code` is a bijection of the labels to the codes of the frame model, with the inverse `icode`, and a set of labels is a face exactly if its codes form a face there (`mem_gamma`, `mem_labels`). In the
frame model each face is in a face with `n` elements (`HXFUSS.pure`). Take the codes of `f`, a face `C'` with `n` elements that contains them, and the labels `C = icode(C')`. As `icode` is injective on `C'` and `code(icode x) = x`, the set `C` is a face with `n` labels, that is, an `m`-cluster, and it contains `f`.

FIDELITY. This is a support file. It states no result that is printed in the paper.
-/

namespace P1MIN4

open F1 F16 F18 HXRF DIMC FUSS P1OF

theorem lem43b_proved : P1F5.LEM43B := by
  intro B W _ _ M _ _ cs hirr χ m hm f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  rw [P1F1.gammaP_eq_gammaM_swap] at hf
  have hf' : f ∈ gammaM Q.chi m := hf
  obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 hf'
  obtain ⟨C', hC', hC'card, hsub⟩ := HXFUSS.pure Q m hm _ true _ hface rfl
  have hcod : ∀ x ∈ C', HXFUSS.Cod Q m (HXFUSS.icode Q m x) x := fun x hx => HXFUSS.icode_cod Q m (hC'.1 x hx)
  have hci : ∀ x ∈ C', HXFUSS.code Q m (HXFUSS.icode Q m x) = x := fun x hx => HXFUSS.cod_code Q m (hcod x hx)
  have hinj : Set.InjOn (HXFUSS.icode Q m) ↑C' := by
    intro x hx y hy he
    rw [← hci x hx, ← hci y hy, he]
  have himg : (C'.image (HXFUSS.icode Q m)).image (HXFUSS.code Q m) = C' := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Function.comp_apply, hci y hy]
      exact hy
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, by rw [Function.comp_apply, hci x hx]⟩
  refine ⟨C'.image (HXFUSS.icode Q m), ⟨?_, ?_⟩, ?_⟩
  · rw [P1F1.gammaP_eq_gammaM_swap]
    show C'.image (HXFUSS.icode Q m) ∈ gammaM Q.chi m
    refine (HXFUSS.mem_gamma Q m hm).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      refine (HXFUSS.mem_labels Q m hm).2 ?_
      rw [hci x hx]
      exact hcod x hx
    · rw [himg]
      exact hC'
  · rw [Finset.card_image_of_injOn hinj]
    exact hC'card
  · intro a ha
    have hca : HXFUSS.Cod Q m a (HXFUSS.code Q m a) := (HXFUSS.mem_labels Q m hm).1 (hlab a ha)
    have hx : HXFUSS.code Q m a ∈ C' := hsub (Finset.mem_image_of_mem _ ha)
    exact Finset.mem_image.2 ⟨_, hx, HXFUSS.cod_icode Q m hca⟩

end P1MIN4
