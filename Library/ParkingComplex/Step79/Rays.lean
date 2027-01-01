/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Basic

@[expose] public section

/-!
# The rays of the doubled complex and their angles

HAND PROOF. (1) By definition the ray of a vertex with the point `y` is `(cos θ y, sin θ y)`. (2) A group element that moves the vertex moves the ray
by `g × g`, because the angle depends only on the root. (3) For a decoration `k` the angle is `π/(h+2)` times the level of the root, plus one step on
the second copy: a decoration is equal to the level modulo `2(h+2)`, and the level is at most `h + 1`, so there is no reduction.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.Rays

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xiRay_eq_rayOf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v : XiVtx B) : xiRay χ k v = rayOf (xiAngle χ k v) v.vtx.pt := by
  rfl

theorem xiRay_act (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (g : W) (h : Bool) (v : CPFVtx B) :
    xiRay χ k ⟨h, act cs g v⟩ =
      LinearMap.prodMap (CoxeterSystem.geometricRepresentation cs g) (CoxeterSystem.geometricRepresentation cs g)
        (xiRay χ k ⟨h, v⟩) := by
  simp only [xiRay, LinearMap.prodMap_apply, map_smul]
  rfl

theorem xiAngle_of_isDecoration (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (h : Bool) (v : CPFVtx B)
    (hv : v.root ∈ aPos cs) :
    xiAngle χ k ⟨h, v⟩ = Real.pi * ((levIdx χ v.root : ℝ) + (if h then 1 else 0)) / ((χ.order : ℝ) + 2) := by
  have hk' := HXT41.eq_kDec_of_isDecoration cs hM χ hk v.root hv
  have hl := (HXT41.levIdx_spec cs hM χ hv).1
  have hval : ((k v.root).val : ℝ) = (levIdx χ v.root : ℝ) := by
    rw [hk']
    unfold kDec
    rw [ZMod.val_cast_of_lt (by omega)]
  show Real.pi * (((k v.root).val : ℝ) + (if h then 1 else 0)) / ((χ.order : ℝ) + 2) = _
  rw [hval]

end U3

end F79.Rays
