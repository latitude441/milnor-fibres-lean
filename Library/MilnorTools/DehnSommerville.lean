/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RhoSimple
public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.OrderOfFree
public import Library.MilnorTools.ConeOfCone

@[expose] public section

/-!
# The form E is not positive inside one Coxeter period

HAND PROOF. (1) `om_fw`: in the normalization `(α_i, ω_j) = δ_ij / 2` for unit simple roots, twice the vectors `ω_j` are the fundamental weights. (2) `Fs_Fw`:
the two descriptions of the element of `W` that makes `t` half steps agree. (3) `bk_nonpos`: if the times of two places differ by at least `1` and at most `h +
1`, then `E ≤ 0`. After the identifications (1) and (2) this is the sign statement for the step elements, which is proved in an imported file.

FIDELITY. Support file. It states no printed result of the paper. The name of the file does not describe its content.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

set_option linter.unusedVariables false

set_option linter.style.longLine false

namespace SMALLROWS

open F1 F16 F74 FUSSPL VIII11M

section Adms

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include cs in
theorem om_fw : IsFundamentalWeights M (fun i => (2 : ℝ) • TWM.fundW M i) := by
  intro i j
  have h := HXE1Aux.weight_pair cs i (simpleRoot j)
  unfold E1.formP at h
  dsimp only
  rw [map_smul, F16.Glue.geometricForm_comm, smul_eq_mul, h]
  unfold simpleRoot
  rw [Finsupp.single_apply]

theorem Fs_Fw (t : ℤ) : FANPLACE.Fs χ t = Fw χ t := by
  unfold FANPLACE.Fs
  rw [FUSSFAN.gT_F cs χ t, ← mul_assoc, HXT190.colour_prod_sq, one_mul]

include hM in
/-- Lemma 2A.1 (iii): `E(x, y) ≤ 0` for `1 ≤ t_y - t_x ≤ h + 1` -/
theorem bk_nonpos {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h0 : 1 ≤ y.1 - x.1) (h1 : y.1 - x.1 ≤ χ.order + 1) : bk χ x y ≤ 0 := by
  have h := FANPLACE.n2 cs χ hM (om_fw (cs := cs)) (x := x) (y := y) hx hy h0 h1
  have e1 : FANPLACE.dd χ x = dv χ x := by unfold FANPLACE.dd dv; rw [Fs_Fw]
  have e2 : FANPLACE.ll χ (fun i => (2 : ℝ) • TWM.fundW M i) y = lv χ y := by
    unfold FANPLACE.ll lv; rw [Fs_Fw, smul_smul]; norm_num
  rw [e1, e2] at h
  exact h

end Adms

end SMALLROWS
