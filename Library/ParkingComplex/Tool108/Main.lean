/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic

@[expose] public section

/-!
# The projection to minimal coset representatives keeps the Bruhat order

HAND PROOF. `projR cs J x` is the element of `x W_J` without a right descent in `J`. It exists (`projR_spec`) and is the only one (`projR_eq_of_mem`),
by the unique factorization `x = z v` with `z` minimal and `v` in `W_J`. As the lengths add, a reduced word of `z` followed by one of `v` is a reduced
word of `x`, so `projR cs J x ≤ x` (`projR_le`).
`projMono`: `x ≤ y` gives `projR cs J x ≤ projR cs J y`. Take the reduced word of `y` that is a reduced word of its projection followed by a word in
`J`. By the subword property, `x` is the product of a subword; it splits into a subword of the first part, with product `a`, and a word in `J`. So `x`
and `a` are in the same coset of `W_J` and have the same projection. This projection is below `a`, and `a` is below the projection of `y`;
transitivity ends the proof.

FIDELITY. This is a support file. It states no printed result of the paper. The fact is standard (Björner and Brenti, *Combinatorics of Coxeter
Groups*, Section 2.5). The subword property and the transitivity of the order are explicit hypotheses of `projMono`.
-/

namespace HXT108

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- (`W^J`): `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- (`x^J`, the least element of `x W_J`): an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

end NamedInputs

section BruhatLib

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def SubwordProperty (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → ∀ ws : List B, cs.IsReduced ws → cs.wordProd ws = y →
    ∃ ws' : List B, ws'.Sublist ws ∧ cs.wordProd ws' = x

def BruhatTrans (cs : CoxeterSystem M W) : Prop :=
  ∀ x y z : W, bruhatLE cs x y → bruhatLE cs y z → bruhatLE cs x z

end BruhatLib

section Proj

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem parabolic_eq_F2 {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) :
    parabolic cs J = F2.CoxParabolic.parabolic cs J := by
  rw [F16.Glue.parabolic_eq_F9, F9.Glue.parabolic_eq_F8, F8.Bridge.parabolic_eq_port]

theorem minimal_of_noRight {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) {z : W} (hz : NoRightDescent cs J z) :
    F2.CoxParabolic.IsMinimalCosetRep cs J z := by
  refine (F2.CoxParabolic.isMinimalCosetRep_iff cs).2 ?_
  intro i hi hdesc
  exact lt_asymm (hz i hi) hdesc

theorem noRight_of_minimal {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (J : Set B) {z : W}
    (hz : F2.CoxParabolic.IsMinimalCosetRep cs J z) : NoRightDescent cs J z := by
  intro i hi
  have hnot : ¬ cs.IsRightDescent z i :=
    ((F2.CoxParabolic.isMinimalCosetRep_iff cs).1 hz) i hi
  have hlen : cs.length (z * cs.simple i) = cs.length z + 1 :=
    (cs.not_isRightDescent_iff).1 hnot
  omega

/-- THE PROJECTION EXISTS (`x^J`): `projR cs J x` lies in `x W_J` and has no right descent in `J`.  Hand
proof: some `z ∈ x W_J` has no right descent in `J` (take `z ∈ x W_J` of least length: if `l(z s) < l(z)` with
`s ∈ J`, then `z s ∈ x W_J` is shorter; `parabolic` is a subgroup containing `cs.simple s`); then
`Classical.epsilon_spec`. -/
theorem projR_spec (cs : CoxeterSystem M W) (J : Set B) (x : W) :
    (∃ v ∈ parabolic cs J, x = projR cs J x * v) ∧ NoRightDescent cs J (projR cs J x) := by
  have hp := parabolic_eq_F2 cs J
  obtain ⟨v, hv, hmin⟩ := F2.CoxParabolic.exists_isMinimalCosetRep cs J x
  have hmem : v⁻¹ ∈ parabolic cs J := by
    rw [hp]
    exact inv_mem hv
  have hmul : x = (x * v) * v⁻¹ := by
    rw [mul_assoc, mul_inv_cancel, mul_one]
  have hnd : NoRightDescent cs J (x * v) := noRight_of_minimal cs J hmin
  have hex : ∃ z, (∃ w ∈ parabolic cs J, x = z * w) ∧ NoRightDescent cs J z :=
    ⟨x * v, ⟨v⁻¹, hmem, hmul⟩, hnd⟩
  simpa [projR] using Classical.epsilon_spec hex

theorem projR_eq_of_mem (cs : CoxeterSystem M W) (J : Set B) {x z : W}
    (hz : ∃ v ∈ parabolic cs J, x = z * v) (hzJ : NoRightDescent cs J z) : projR cs J x = z := by
  obtain ⟨v, hv, hx⟩ := hz
  obtain ⟨v', hv', hx'⟩ := (projR_spec cs J x).1
  have hp := parabolic_eq_F2 cs J
  have hminz := minimal_of_noRight cs J hzJ
  have hminp := minimal_of_noRight cs J (projR_spec cs J x).2
  have huniq := F2.CoxParabolic.existsUnique_isMinimalCosetRep_mul cs J x
  have hzp : F2.CoxParabolic.IsMinimalCosetRep cs J z ∧
      v ∈ F2.CoxParabolic.parabolic cs J ∧ x = z * v :=
    ⟨hminz, by rw [← hp]; exact hv, hx⟩
  have hpp : F2.CoxParabolic.IsMinimalCosetRep cs J (projR cs J x) ∧
      v' ∈ F2.CoxParabolic.parabolic cs J ∧ x = projR cs J x * v' :=
    ⟨hminp, by rw [← hp]; exact hv', hx'⟩
  have heq : (projR cs J x, v') = (z, v) := by
    apply huniq.unique
    · exact hpp
    · exact hzp
  exact congrArg Prod.fst heq

theorem projR_le (cs : CoxeterSystem M W) (J : Set B) (x : W) : bruhatLE cs (projR cs J x) x := by
  obtain ⟨v, hv, hx⟩ := (projR_spec cs J x).1
  have hp := parabolic_eq_F2 cs J
  have hmin := minimal_of_noRight cs J (projR_spec cs J x).2
  have hv2 : v ∈ F2.CoxParabolic.parabolic cs J := by rw [← hp]; exact hv
  have hlen := F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin hv2
  obtain ⟨ζ, hζ, hζp⟩ := cs.exists_isReduced (projR cs J x)
  obtain ⟨η, hη, hηp⟩ := cs.exists_isReduced v
  have hwx : cs.wordProd (ζ ++ η) = x := by
    rw [cs.wordProd_append, ← hζp, ← hηp]
    exact hx.symm
  have hred : cs.IsReduced (ζ ++ η) := by
    unfold CoxeterSystem.IsReduced
    rw [cs.wordProd_append, ← hζp, ← hηp, hlen, hζp, hηp, hζ.eq, hη.eq, List.length_append]
  exact ⟨ζ ++ η, ζ, hred, hwx, List.sublist_append_left ζ η, hζp.symm⟩

theorem projMono (cs : CoxeterSystem M W) (hSP : SubwordProperty cs) (hTr : BruhatTrans cs) : ProjMono cs := by
  intro J x y hxy
  obtain ⟨v, hv, hy⟩ := (projR_spec cs J y).1
  have hp := parabolic_eq_F2 cs J
  have hmin := minimal_of_noRight cs J (projR_spec cs J y).2
  have hv2 : v ∈ F2.CoxParabolic.parabolic cs J := by rw [← hp]; exact hv
  have hlen := F2.CoxParabolic.length_mul_of_isMinimalCosetRep cs hmin hv2
  obtain ⟨ζ, hζ, hζp⟩ := cs.exists_isReduced (projR cs J y)
  obtain ⟨η, hη, hηJ, hηp⟩ :=
    F2.CoxParabolic.exists_isReduced_wordProd_eq_of_mem_parabolic cs hv2
  have hηp' : v = cs.wordProd η := hηp.symm
  have hwy : cs.wordProd (ζ ++ η) = y := by
    rw [cs.wordProd_append, ← hζp, ← hηp']
    exact hy.symm
  have hred : cs.IsReduced (ζ ++ η) := by
    unfold CoxeterSystem.IsReduced
    rw [cs.wordProd_append, ← hζp, ← hηp', hlen, hζp, hηp', hζ.eq, hη.eq,
      List.length_append]
  obtain ⟨σ, hσsub, hσx⟩ := hSP x y hxy (ζ ++ η) hred hwy
  obtain ⟨σ1, σ2, rfl, hσ1, hσ2⟩ := List.sublist_append_iff.mp hσsub
  have hσ2J : ∀ i ∈ σ2, i ∈ J := fun i hi => hηJ i (hσ2.subset hi)
  have hmem : cs.wordProd σ2 ∈ parabolic cs J := by
    rw [hp]
    exact F2.CoxParabolic.wordProd_mem_parabolic cs hσ2J
  have hxuv : x = cs.wordProd σ1 * cs.wordProd σ2 := by
    rw [← hσx, cs.wordProd_append]
  obtain ⟨v1, hv1, hu1⟩ := (projR_spec cs J (cs.wordProd σ1)).1
  have hmem2 : v1 * cs.wordProd σ2 ∈ parabolic cs J := mul_mem hv1 hmem
  have hxfac : x = projR cs J (cs.wordProd σ1) * (v1 * cs.wordProd σ2) := by
    rw [← mul_assoc, ← hu1]
    exact hxuv
  have hproj :=
    projR_eq_of_mem cs J ⟨v1 * cs.wordProd σ2, hmem2, hxfac⟩
      (projR_spec cs J (cs.wordProd σ1)).2
  have hle1 : bruhatLE cs (cs.wordProd σ1) (projR cs J y) :=
    ⟨ζ, σ1, hζ, hζp.symm, hσ1, rfl⟩
  have hle0 : bruhatLE cs (projR cs J (cs.wordProd σ1)) (cs.wordProd σ1) :=
    projR_le cs J (cs.wordProd σ1)
  have hle := hTr (projR cs J (cs.wordProd σ1)) (cs.wordProd σ1) (projR cs J y) hle0 hle1
  simpa [← hproj] using hle

end Proj

end HXT108
