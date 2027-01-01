/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.MilnorTools.DistinctWordFixedIff
public import Mathlib
public import Library.MilnorTools.DistinctWordFixedIff
public import Library.ParkingComplex.Step26.MainOpt
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step13.Para

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The roots as a finite set with an action, and conjugate Coxeter elements

HAND PROOF.
1. `roots_fin`: each root is `w α_i`, and there are finitely many pairs `(w, i)`. `rtAct`: `W` acts on the set of the roots, because the geometric representation is a homomorphism and keeps the roots.
2. `cox_conj`: two words that contain each simple reflection once have conjugate products. This is `distinct_words_conjugate` for the whole set of the nodes.
3. `orderOf_isConj`: conjugation is an automorphism of the group, so conjugate elements have the same order.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace JALL

open PRINTBR

section Inst

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "ℓ" => PRINTBR.reflLen cs

/-- The roots as a type; the group acts on it by the geometric representation. -/
abbrev Rt (cs : CoxeterSystem M W) : Type := {b : B →₀ ℝ // b ∈ F16.roots cs}

theorem roots_fin [Finite W] : (F16.roots cs).Finite := by
  have : Finite B := F16.Glue.finite_index cs
  refine (Set.finite_range fun p : W × B => σ p.1 (F16.simpleRoot p.2)).subset ?_
  rintro b ⟨w, i, rfl⟩
  exact ⟨(w, i), rfl⟩

noncomputable instance [Finite W] : Fintype (Rt cs) := (roots_fin cs).fintype

noncomputable instance : DecidableEq (Rt cs) := Classical.decEq _

noncomputable instance rtAct : MulAction W (Rt cs) where
  smul w b := ⟨σ w b.1, F16.Glue.geometricRepresentation_mem_roots cs w b.2⟩
  one_smul b := Subtype.ext (F16.Glue.geometricRepresentation_one_apply cs b.1)
  mul_smul g h b := Subtype.ext (F16.Glue.geometricRepresentation_mul_apply cs g h b.1)

variable [Finite W]

variable [Fintype B]

variable [DecidableEq B] {l : List B} (hl : P2BJVP.IsStdWord l)

include hl

end Inst

end JALL

namespace JALL

open PRINTBR Polynomial

section Loc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "Bf" => F16.CoxeterMatrix.geometricForm M

local notation "ℓ" => PRINTBR.reflLen cs

open private distinct_words_conjugate from Library.MilnorTools.DistinctWordFixedIff in
/-- All Coxeter elements are conjugate. -/
theorem cox_conj {l m : List B} (hl : P2BJVP.IsStdWord l) (hm : P2BJVP.IsStdWord m) : IsConj (cs.wordProd l) (cs.wordProd m) :=
  distinct_words_conjugate cs (J := Set.univ) hl.1 hm.1 (fun i => by simp [hl.2 i]) (fun i => by simp [hm.2 i])

theorem orderOf_isConj {G : Type*} [Group G] {a b : G} (h : IsConj a b) : orderOf a = orderOf b := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [← hg]
  exact ((MulAut.conj g).orderOf_eq a).symm

variable [Fintype W] [DecidableEq W]

end Loc

end JALL
