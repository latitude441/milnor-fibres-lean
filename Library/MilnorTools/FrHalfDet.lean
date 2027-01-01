/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NormSqSumExp
public import Library.MilnorTools.FrameDisjoint

@[expose] public section

namespace CLINJFRAME1
end CLINJFRAME1

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedTactic false

set_option linter.unnecessarySeqFocus false

namespace CLINJCODIM1

open Matrix Complex Set Filter Topology

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLINJFRAME1

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap Eab)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The frame of the cluster with the list `a`: `v ↦ ∑_i v_i u_i`, `u_i = ζ^(t_i) x_(a i)`, `t_i` the level of `a i`, `x_b` the weight of the label `b`; a real linear map `ℂ^B → V_ℂ`. -/
noncomputable def ell (a : B → B →₀ ℝ) : (B → ℂ) →ₗ[ℝ] VC cs where
  toFun v := toVC cs (∑ i, (v i * zeta χ.order ^ (levIdx χ (a i) : ℤ)).re • xv χ (a i), ∑ i, (v i * zeta χ.order ^ (levIdx χ (a i) : ℤ)).im • xv χ (a i))
  map_add' v w := by
    rw [← map_add]; congr 1
    simp only [Pi.add_apply, add_mul, add_re, add_im, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk]
  map_smul' s v := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    simp only [Pi.smul_apply, real_smul, mul_assoc, re_ofReal_mul, im_ofReal_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk]

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {pr : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k pr)

end CLINJCODIM1
