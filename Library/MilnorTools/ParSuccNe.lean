/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.ZeroPairingForCompat
import Mathlib
import Library.MilnorTools.FacePointsNotOpposite
import Library.MilnorTools.WeightImageEqIffCosetEq
import Library.MilnorTools.SubMemMov
import Library.ParkingComplex.Step9.Main
import Library.MilnorTools.OsignInsertDelete
import Library.MilnorTools.SubsingletonHomologyHigh
import Library.MilnorTools.LevNegWhite

/-!
# Two rules of the geometric representation

HAND PROOF. `act_mul`: the product `uv` acts as `v` followed by `u`, because the geometric representation is a homomorphism. `isom`: each group element keeps the bilinear form, because each simple reflection does. Both are the general facts of the representation, written for the notation of this folder.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HXRNCVX

open F16 P6V Classical

open private extend_face cluster_labels column_data cluster_expansion wall_at_label single_wall_pair from Library.MilnorTools.ZeroPairingForCompat

set_option maxHeartbeats 1000000

set_option linter.unusedSectionVars false

set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs}

local notation "G" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "V" => (B →₀ ℝ)

theorem act_mul (u v : W) (x : V) : σ (u * v) x = σ u (σ v x) := Glue.geometricRepresentation_mul_apply cs u v x

theorem isom (u : W) (x y : V) : G (σ u x) (σ u y) = G x y := Glue.geometricForm_geometricRepresentation cs u x y

end HXRNCVX
