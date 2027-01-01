/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LPLenAll
public import Library.MilnorBase.Koszul.Deformation
public import Library.MilnorTools.ShellingOnFlats
public import Mathlib
public import Library.MilnorTools.EvalZeroOfHom
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.SubsingletonHomologyHigh
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main

@[expose] public section

/-!
# The rotation and the group act on the vertices of the full complex

HAND PROOF. Let `D = mh + 2`, let `R` be the rotation of the vertices of the complex and `T_w` the action of `w ∈ W`.
1. `act_R`: the two maps commute on vertices, because the rotation changes the label and the sign of the point, and the group acts linearly on the point alone.
2. `exists_perms`: by the facts on the rays of the complex (`FUSSRAY.unitProof_FUSSRAY`) `R` sends vertices to vertices and `R^D = 1`. So `R` is a permutation, with the inverse `R^(D-1)`, and `T` is a homomorphism from `W` to the permutations.
3. `fa_keep`: a map of vertices that sends facets to facets sends faces to faces, because each face is in a facet and subsets of faces are faces. `R_keep` and `W_keep` use this for the rotation and for `W`.
4. `R_pow`, `TR_comm`, `R_it`, `TR_val` state the same facts for any `R` and `T` with these values.
5. `mu_add`, `mu_D`: `μ(j) = e^(2πij/D)` is additive in the exponent, and it is `1` for multiples of `D`. `red`: so an integer exponent can be replaced by its remainder modulo `D`, at the same time in `R^j` and in `μ(j)`.

FIDELITY. This is a support file and states no printed result.
-/


set_option autoImplicit false

namespace N3Cor

open F1 F16 FUSS P1OF R3EVEN FUSSRAY N3LAST

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder

section Stm

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- The vertices of the full complex `Σ = CPF^(m)(W)`. -/
abbrev Vx (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Type := {v : FussVtx B // v ∈ verts (cpfL cs χ m)}

open Classical in
/-- The faces of `Σ_A`: the sets of vertices that are faces of `Σ` with all points in `A`; the empty face is one of them. -/
noncomputable def Face (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (A : Submodule ℝ (B →₀ ℝ)) : Finset (Finset (Vx cs χ m)) :=
  Finset.univ.filter fun F => F.map (Function.Embedding.subtype _) ∈ cpfmOn cs χ m A

/-- The rotation `R` as a permutation of the vertices. -/
def IsRot (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ} (R : Equiv.Perm (Vx cs χ m)) : Prop := ∀ v, (R v).1 = fuR χ m v.1

/-- The action of `W` on the vertices. -/
def IsAct (cs : CoxeterSystem M W) (χ : Bicolouring cs) {m : ℕ} (T : W →* Equiv.Perm (Vx cs χ m)) : Prop := ∀ w v, (T w v).1 = fuAct cs w v.1

/-- `exp(2πi j/D)` with `D = m h + 2`. -/
noncomputable def mu {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * j / ((m : ℂ) * χ.order + 2))

end Stm

end N3Cor

namespace N3Cor

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed

attribute [local instance] FUSS.FussVtx.linearOrder

section Cx

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable [DecidableEq B] (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (A : Submodule ℝ (B →₀ ℝ))

theorem act_R (w : W) (v : FussVtx B) : fuR χ m (fuAct cs w v) = fuAct cs w (fuR χ m v) := by
  unfold fuR fuAct
  dsimp only
  split_ifs <;> simp

omit [DecidableEq B] in
theorem mem_Face {F : Finset (Vx cs χ m)} : F ∈ Face cs χ m A ↔ F.map (Function.Embedding.subtype _) ∈ cpfmOn cs χ m A := by
  classical
  simp [Face]

include hI hm in
theorem exists_perms : ∃ (R : Equiv.Perm (Vx cs χ m)) (T : W →* Equiv.Perm (Vx cs χ m)), (∀ v, (R v).1 = fuR χ m v.1) ∧ (∀ w v, (T w v).1 = fuAct cs w v.1) ∧
    R ^ (m * χ.order + 2) = 1 ∧ ∀ w, Commute (T w) R := by
  classical
  obtain ⟨h1, -, -, h4, -, -⟩ := FUSSRAY.unitProof_FUSSRAY B W M cs hI χ m hm
  have hit : ∀ (n : ℕ) (v : Vx cs χ m), (fun v : Vx cs χ m => (⟨fuR χ m v.1, (h1 v.1 v.2).2.1⟩ : Vx cs χ m))^[n] v = ⟨(fuR χ m)^[n] v.1, by
      induction n with
      | zero => exact v.2
      | succ n ih => rw [Function.iterate_succ_apply']; exact (h1 _ ih).2.1⟩ := by
    intro n v
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; exact Subtype.ext (Function.iterate_succ_apply' (fuR χ m) n v.1).symm
  let r : Vx cs χ m → Vx cs χ m := fun v => ⟨fuR χ m v.1, (h1 v.1 v.2).2.1⟩
  have hr : ∀ v, r^[m * χ.order + 2] v = v := fun v => by rw [hit]; exact Subtype.ext (h4 v.1 v.2).1
  let R : Equiv.Perm (Vx cs χ m) := ⟨r, r^[m * χ.order + 1], fun v => (Function.iterate_succ_apply r _ v).symm.trans (hr v),
    fun v => (Function.iterate_succ_apply' r _ v).symm.trans (hr v)⟩
  let T : W →* Equiv.Perm (Vx cs χ m) := MonoidHom.toHomPerm
    { toFun := fun w v => ⟨fuAct cs w v.1, ((h1 v.1 v.2).1 w).1⟩
      map_one' := funext fun v => Subtype.ext (by
        change fuAct cs 1 v.1 = v.1
        unfold fuAct; rw [F16.Glue.geometricRepresentation_one_apply])
      map_mul' := fun a b => funext fun v => Subtype.ext (by
        change fuAct cs (a * b) v.1 = fuAct cs a (fuAct cs b v.1)
        unfold fuAct; dsimp only; rw [F16.Glue.geometricRepresentation_mul_apply]) }
  refine ⟨R, T, fun v => rfl, fun w v => rfl, ?_, fun w => ?_⟩
  · ext1 v
    rw [Equiv.Perm.coe_pow]; exact hr v
  · refine Equiv.ext fun v => Subtype.ext ?_
    exact (act_R cs χ w v.1).symm

end Cx

end N3Cor

namespace N3Cor

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder

section Keep

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

include hI hm in
theorem fa_keep {φ : FussVtx B → FussVtx B} (hφ : ∀ A, FUSSFAN.Fa cs χ m A → FUSSFAN.Fa cs χ m (A.image φ)) {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) :
    f.image φ ∈ cpfL cs χ m := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  obtain ⟨f', h1, h2, h3⟩ := FUSSFAN.pure' Q (χ := χ) rfl hm f hf
  exact (FUSSRAY.cpf_cx Q (χ := χ) rfl hm).2 _ (hφ f' ⟨h1, h3⟩).1 _ (Finset.image_subset_image h2)

include hI hm in
theorem R_keep {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (fuR χ m) ∈ cpfL cs χ m := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hI χ hm
  exact fa_keep cs hI χ hm (fun A hA => FUSSFAN.Fa_R cs χ hI hV hm hA) hf

include hI hm in
theorem W_keep (w : W) {f : Finset (FussVtx B)} (hf : f ∈ cpfL cs χ m) : f.image (fuAct cs w) ∈ cpfL cs χ m := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hI χ hm
  exact fa_keep cs hI χ hm (fun A hA => FUSSFAN.Fa_W cs χ hV hm hA w) hf

variable {R : Equiv.Perm (Vx cs χ m)} {T : W →* Equiv.Perm (Vx cs χ m)} (hR : IsRot cs χ R) (hT : IsAct cs χ T)

include hI hm hR in
theorem R_pow : R ^ (m * χ.order + 2) = 1 := by
  obtain ⟨R', -, h1, -, h2, -⟩ := exists_perms cs hI χ hm
  have : R = R' := Equiv.ext fun v => Subtype.ext ((hR v).trans (h1 v).symm)
  rw [this]; exact h2

include hR hT in
theorem TR_comm (w : W) : Commute (T w) R := by
  refine Equiv.ext fun v => Subtype.ext ?_
  change (T w (R v)).1 = (R (T w v)).1
  rw [hT, hR, hR, hT, act_R]

include hR in
theorem R_it (k : ℕ) (v : Vx cs χ m) : ((R ^ k) v).1 = (fuR χ m)^[k] v.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hR, ih, Function.iterate_succ_apply']

include hR hT in
theorem TR_val (w : W) (k : ℕ) (v : Vx cs χ m) : ((T w * R ^ k) v).1 = rotT χ m (k, w) v.1 := by
  rw [((TR_comm cs χ hR hT w).pow_right k).eq, Equiv.Perm.mul_apply, R_it cs χ hR, hT]; rfl

end Keep

end N3Cor

namespace N3Cor

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Mixed

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M)
  (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {R : Equiv.Perm (Vx cs χ m)} {T : W →* Equiv.Perm (Vx cs χ m)} (hR : IsRot cs χ R) (hT : IsAct cs χ T)

omit [DecidableEq B] in
theorem mu_ne : ((m : ℂ) * χ.order + 2) ≠ 0 := by
  have : ((m * χ.order + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast at this; exact this

omit [DecidableEq B] in
theorem mu_add (i j : ℤ) : mu χ m (i + j) = mu χ m i * mu χ m j := by
  unfold mu; rw [← Complex.exp_add]; congr 1; push_cast; ring

omit [DecidableEq B] in
theorem mu_D (i : ℤ) : mu χ m (((m * χ.order + 2 : ℕ) : ℤ) * i) = 1 := by
  unfold mu; rw [Complex.exp_eq_one_iff]
  refine ⟨i, ?_⟩
  have := mu_ne cs χ (m := m)
  push_cast; field_simp

include hI hm hR in
/-- each integer exponent is one of the exponents `0, ..., D - 1` -/
theorem red (j : ℤ) : ∃ k : ℕ, R ^ j = R ^ k ∧ mu χ m j = mu χ m (k : ℤ) := by
  set D : ℤ := ((m * χ.order + 2 : ℕ) : ℤ) with hD
  have h0 : D ≠ 0 := by rw [hD]; exact_mod_cast (show m * χ.order + 2 ≠ 0 by omega)
  have h1 := Int.emod_nonneg j h0
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h1
  have h2 : j = (k : ℤ) + D * (j / D) := by rw [← hk]; exact (Int.emod_add_mul_ediv j D).symm
  refine ⟨k, ?_, ?_⟩
  · conv_lhs => rw [h2]
    have e : R ^ D = 1 := by rw [hD, zpow_natCast]; exact R_pow cs hI χ hm hR
    rw [zpow_add, zpow_mul, e, one_zpow, mul_one, zpow_natCast]
  · conv_lhs => rw [h2]
    rw [mu_add, hD, mu_D, mul_one]

end Main

end N3Cor
