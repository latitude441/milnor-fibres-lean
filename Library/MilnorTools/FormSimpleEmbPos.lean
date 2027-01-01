/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShellingOrder
public import Library.ParkingComplex.Step61.RankApi
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step25.Main
public import Library.ParkingComplex.Step19.Main
public import Library.ParkingComplex.Step13.MainOpt
public import Library.MilnorBase.RootSystem.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Tactic.Group
public import Library.ParkingComplex.Step2.Basic
public import Library.MilnorTools.CardLeOfShelling

@[expose] public section

/-!
# The geometric representation of a Coxeter group with a split diagram

HAND PROOF. Let `p` be a set of nodes with no edge to the other nodes (`Split`). (1) The map that
sends the simple reflections in `p` to those of the restricted system and the others to `1` keeps
the relations (`fC_liftable`, by the four cases of a pair of nodes), so it gives `psi : W → W_p`.
The inclusion `iota` of the simple reflections gives a map back, and `psi ∘ iota` is the identity,
as it is so on generators. So `W_p` is finite if `W` is (`finite_restr`). (2) `emb` puts the vectors
of the block into the space of all nodes. A simple reflection of the block acts on them as in the
restricted system, because the forms agree (`refl_emb_pos`); any other simple reflection acts as the
identity, because its root is orthogonal to the block, `cos(π/2) = 0` (`refl_emb_neg`). Induction on
a word for `w` gives `w (emb x) = emb (psi(w) x)` (`grep_emb`). (3) A two-colouring of the diagram
gives one of the block (`chiR`): the relation that nodes of one colour commute passes through `psi`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`.
-/

namespace HXBRGAux

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

section Split

variable {B : Type} [DecidableEq B] (M : CoxeterMatrix B) (p : B → Prop) [DecidablePred p]

/-- The Coxeter matrix restricted to the nodes with `p`. -/
def restr : CoxeterMatrix {b // p b} where
  M := fun i j => M i.1 j.1
  isSymm := Matrix.IsSymm.ext (fun i j => M.symmetric j.1 i.1)
  diagonal i := M.diagonal i.1
  off_diagonal i j h := M.off_diagonal i.1 j.1 (fun e => h (Subtype.ext e))

theorem restr_apply (i j : {b // p b}) : restr M p i j = M i.1 j.1 := rfl

/-- The images of the simple reflections in the group of the restricted matrix (`1` off `p`). -/
noncomputable def fC : B → (restr M p).Group := fun b => if h : p b then (restr M p).simple ⟨b, h⟩ else 1

variable {M p}

/-- No edge between the nodes with `p` and the others. -/
def Split : Prop := ∀ b b', p b → ¬ p b' → M b b' = 2

theorem Split.symm' (hp : Split (M := M) (p := p)) : ∀ b b', ¬ p b → p b' → M b b' = 2 :=
  fun b b' hb hb' => by rw [M.symmetric]; exact hp b' b hb' hb

theorem fC_liftable (hp : Split (M := M) (p := p)) : M.IsLiftable (fC M p) := by
  intro i j
  by_cases hi : p i <;> by_cases hj : p j
  · simp only [fC, dif_pos hi, dif_pos hj]
    have := (restr M p).toCoxeterSystem.simple_mul_simple_pow ⟨i, hi⟩ ⟨j, hj⟩
    simpa [restr_apply] using this
  · simp only [fC, dif_pos hi, dif_neg hj, mul_one, hp i j hi hj]
    rw [pow_two]; exact (restr M p).toCoxeterSystem.simple_mul_simple_self ⟨i, hi⟩
  · simp only [fC, dif_neg hi, dif_pos hj, one_mul, hp.symm' i j hi hj]
    rw [pow_two]; exact (restr M p).toCoxeterSystem.simple_mul_simple_self ⟨j, hj⟩
  · simp [fC, dif_neg hi, dif_neg hj]

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

/-- The projection `W → W_p` (`W_p` the group of the restricted matrix). -/
noncomputable def psi (hp : Split (M := M) (p := p)) : W →* (restr M p).Group :=
  cs.lift ⟨fC M p, fC_liftable hp⟩

/-- The inclusion `W_p → W`. -/
noncomputable def iota : (restr M p).Group →* W :=
  (restr M p).toCoxeterSystem.lift ⟨fun i => cs.simple i.1, fun i j => cs.simple_mul_simple_pow i.1 j.1⟩

theorem psi_simple (hp : Split (M := M) (p := p)) (b : B) : psi cs hp (cs.simple b) = fC M p b := by
  simp [psi, CoxeterSystem.lift_apply_simple]

theorem iota_simple (i : {b // p b}) : iota cs ((restr M p).simple i) = cs.simple i.1 := by
  have := (restr M p).toCoxeterSystem.lift_apply_simple
    (f := fun i : {b // p b} => cs.simple i.1) (fun i j => cs.simple_mul_simple_pow i.1 j.1) i
  simpa [iota] using this

theorem psi_iota (hp : Split (M := M) (p := p)) (x : (restr M p).Group) : psi cs hp (iota cs x) = x := by
  have : (psi cs hp).comp (iota cs) = MonoidHom.id _ := by
    apply (restr M p).toCoxeterSystem.ext_simple
    intro i
    simp only [MonoidHom.comp_apply, CoxeterMatrix.toCoxeterSystem_simple, iota_simple, psi_simple, fC,
      dif_pos i.2, MonoidHom.id_apply]
  exact congrArg (fun f => f x) this

theorem finite_restr [Finite W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p)) : Finite (restr M p).Group :=
  Finite.of_surjective (psi cs hp) (fun x => ⟨iota cs x, psi_iota cs hp x⟩)

end Split

set_option linter.unusedSectionVars false

section Geom

variable {B : Type} [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

/-- The embedding of the vectors of the block `p` into `B →₀ ℝ`. -/
noncomputable def emb (p : B → Prop) : ({b // p b} →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ Subtype.val

theorem emb_apply_val (x : {b // p b} →₀ ℝ) (i : {b // p b}) : emb p x i.1 = x i :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

theorem emb_apply_not (x : {b // p b} →₀ ℝ) {b : B} (hb : ¬ p b) : emb p x b = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, rfl⟩; exact hb i.2)

theorem emb_single (i : {b // p b}) (c : ℝ) : emb p (Finsupp.single i c) = Finsupp.single i.1 c :=
  Finsupp.mapDomain_single

theorem grep_simple {W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (b : B) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple b) = F16.CoxeterMatrix.geometricReflection M b := by
  simp [F16.CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]

theorem refl_apply {C : Type} (N : CoxeterMatrix C) (b : C) (v : C →₀ ℝ) :
    F16.CoxeterMatrix.geometricReflection N b v =
      v - (2 * F16.CoxeterMatrix.geometricForm N (Finsupp.single b 1) v) • Finsupp.single b 1 := by
  simp only [F16.CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem form_single {C : Type} (N : CoxeterMatrix C) (b : C) (v : C →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm N (Finsupp.single b 1) v =
      Finsupp.linearCombination ℝ (fun i : C => -Real.cos (Real.pi / (N b i : ℝ))) v := by
  simp only [F16.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single, one_smul]

theorem form_single_emb (b : B) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (Finsupp.single b 1) (emb p x) =
      Finsupp.linearCombination ℝ (fun i : {b // p b} => -Real.cos (Real.pi / (M b i.1 : ℝ))) x := by
  rw [form_single, emb, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rfl

theorem refl_emb_pos (b : B) (hb : p b) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricReflection M b (emb p x) =
      emb p (F16.CoxeterMatrix.geometricReflection (restr M p) ⟨b, hb⟩ x) := by
  rw [refl_apply, refl_apply, form_single_emb, form_single, map_sub, map_smul, emb_single]
  rfl

theorem refl_emb_neg (hp : Split (M := M) (p := p)) (b : B) (hb : ¬ p b) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterMatrix.geometricReflection M b (emb p x) = emb p x := by
  have h0 : (fun i : {b // p b} => -Real.cos (Real.pi / (M b i.1 : ℝ))) = 0 := by
    funext i
    rw [hp.symm' b i.1 hb i.2]
    simp [Real.cos_pi_div_two]
  rw [refl_apply, form_single_emb, h0, Finsupp.linearCombination_zero_apply]
  simp

variable {W : Type} [Group W] (cs : CoxeterSystem M W)

/-- The geometric representation acts block by block: on the block `p` as the geometric representation of the
restricted system at the projection `psi`. -/
theorem grep_emb (hp : Split (M := M) (p := p)) (w : W) (x : {b // p b} →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs w (emb p x) =
      emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp w) x) := by
  revert x
  refine cs.simple_induction_left (p := fun w => ∀ x : {b // p b} →₀ ℝ,
      F16.CoxeterSystem.geometricRepresentation cs w (emb p x) =
        emb p (F16.CoxeterSystem.geometricRepresentation (restr M p).toCoxeterSystem (psi cs hp w) x)) w ?_ ?_
  · intro x; simp
  · intro w b ih x
    rw [map_mul, Module.End.mul_apply, ih, map_mul, map_mul, Module.End.mul_apply, grep_simple, psi_simple]
    by_cases hb : p b
    · rw [fC, dif_pos hb, ← CoxeterMatrix.toCoxeterSystem_simple, grep_simple, refl_emb_pos b hb]
    · rw [fC, dif_neg hb, map_one, Module.End.one_apply, refl_emb_neg hp b hb]

end Geom

section Colour

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {p : B → Prop} [DecidablePred p]

variable {W : Type} [Group W] (cs : CoxeterSystem M W) (hp : Split (M := M) (p := p))

/-- The colouring of the block `p`. -/
def chiR (χ : Bicolouring cs) : Bicolouring (restr M p).toCoxeterSystem where
  colour i := χ.colour i.1
  comm i j h := by
    have := (χ.comm i.1 j.1 h).map (psi cs hp)
    rw [psi_simple, psi_simple, fC, fC, dif_pos i.2, dif_pos j.2] at this
    exact this

end Colour

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

end HXBRGAux

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder
