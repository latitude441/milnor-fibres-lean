/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# The vertex vectors of one face are linearly independent over `ℂ`

HAND PROOF. Let `t` be a face of the cluster complex. By the theorem on the fan (`unitProof_FUSSRAY`), the rays of the vertices of `t` and their rotations by `π/2` are together linearly independent over `ℝ`. The coordinate map `kap` turns the rotation by `π/2` into the multiplication by `i`. Let `∑ c_v ρ(v) = 0` with complex `c_v`. Write
`c_v = Re c_v + i Im c_v`. The relation becomes a real relation between the rays, with the coefficients `Re c_v`, and the rotated rays, with the coefficients `Im c_v`. So all these real numbers are 0, and `c_v = 0`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

noncomputable section

open F1 F16 F18 F74 F16.Glue FUSS P1OF FUSSPL FUSSRAY FUSSRED R3EVEN ROTCM

open Module Set

open scoped ContinuousMap

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

namespace Z2FAN

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

section Fix

open MILROT N3REC HXP3T95HT

variable {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)

include hM hm2 in
/-- the vectors `ρ₁(v)` of the vertices of one face are linearly independent over `ℂ` -/
theorem rc_li {t : Finset (VT χ m)} (ht : t ∈ Kx χ m) (c : VT χ m → ℂ) (h : ∑ v ∈ t, c v • rc χ (m := m) (vv v) = 0) : ∀ v ∈ t, c v = 0 := by
  have h1 := (unitProof_FUSSRAY B W M cs hM χ m (by omega)).2.2.1 _ (mem_Kx.1 ht) false
  have hI : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), kap cs (rotL B (Real.pi / 2) z) = Complex.I • kap cs z := fun z => by
    rw [kap_rot]; congr 1; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hre : ∀ (r : ℝ) (z : B → ℂ), r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  rw [Fintype.linearIndependent_iff] at h1
  let q : FussVtx B → ℂ := fun x => if hx : ∃ v : VT χ m, vv v = x then c hx.choose else 0
  have hq : ∀ v, q (vv v) = c v := fun v => by
    have hx : ∃ v' : VT χ m, vv v' = vv v := ⟨v, rfl⟩
    show (if hx : ∃ v' : VT χ m, vv v' = vv v then c hx.choose else 0) = _
    rw [dif_pos hx, vv_inj hx.choose_spec]
  have h2 := h1 (Sum.elim (fun x => (q x.1).re) fun x => (q x.1).im) ?_
  · intro v hv
    have hv' : vv v ∈ t.image vv := Finset.mem_image_of_mem _ hv
    have a1 := h2 (Sum.inl ⟨_, hv'⟩)
    have a2 := h2 (Sum.inr ⟨_, hv'⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, hq] at a1 a2
    exact Complex.ext a1 a2
  · apply (kap cs).injective
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum, map_zero, ← Finset.sum_add_distrib, ← h]
    simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hI]
    refine Eq.trans (Finset.sum_coe_sort (t.image vv) fun x => (q x).re • kap cs (ray χ m false x) + (q x).im • Complex.I • kap cs (ray χ m false x)) ?_
    rw [Finset.sum_image vv_inj.injOn]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hq, hre, hre, smul_smul, ← add_smul, Complex.re_add_im]; rfl

end Fix

end Z2FAN

end
