/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Step72.Basic
public import Library.ParkingComplex.Step73.Main
public import Mathlib.LinearAlgebra.Trace
public import Library.ParkingComplex.Step73.MainOpt
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step69.TV
public import Library.ParkingComplex.Step72.Main

@[expose] public section

/-!
# A component with a branch root and its image in the second frame

HAND PROOF. Let two frames of faces, one for each colour, have the elements `g` and `g' = x g x⁻¹`, and let the bound for the first be attained at a
component `C_0`; then `C_0` is a component for the fixed space of `g²` and has a canonical simple root with three neighbours. The theorem `r1Tripod`
says that `x C_0` lies in a component `C'` of the second frame that its involution `t'` keeps and that has such a root also. (1) `x C_0` is a
component for the fixed space of `g'²`, which contains the space `H'` of the second frame. So it lies in a component `C'` for `H'`
(`component_subset`). (2) A node with three neighbours forces all labels to be `2` or `3`. The branch root of `C_0` and its three neighbours form a
claw: one root that is not orthogonal to three pairwise orthogonal roots (`claw_of_branch`). (3) If a component contains a claw, it has a canonical
simple root with three neighbours (`branch_of_claw`). If not, its canonical simple roots form a path, each root of the component is, up to sign, the
sum over an interval, and two such roots have product different from `0` only if they share an end (`path_pair_zero`); one interval has only two ends,
so three pairwise orthogonal roots cannot all meet it. (4) By (3), `C'` and `t' C'` both have a branch root. The canonical simple roots for `H'`
contain at most one such root. So the two components have a common root and are equal, and `t'` keeps `C'`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT100

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable abbrev sig (cs : CoxeterSystem M W) (w : W) : Module.End ℝ (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs w

open Classical in
noncomputable def trOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℝ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℝ U (f.restrict h) else 0

noncomputable def nonrealOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (f * f - 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

end Defs

section Frame

structure FaceFrame (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) where
  /-- The sheet. -/
  u : Q.G
  /-- The labels: one cluster. -/
  f : Finset (Q.B →₀ ℝ)
  hf : f ∈ gammaC Q.chi
  hsheet : s.biUnion AtomOf.val =
    f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a)⟩ : CPFVtx Q.B))

open Classical in
noncomputable def aNodes (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) : Finset Q.B :=
  Finset.univ.filter fun i => Q.chi.colour i = false ∧ ∃ x ∈ s,
    F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A ∧ ∃ v ∈ x.val, v.root = -simpleRoot i

noncomputable def frameT (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) : Q.G :=
  F72.prodOn Q.cs Q.chi (Finset.univ \ aNodes Q w s) false

noncomputable def FaceFrame.g {Q : CoxFactor} {w : Q.G} {s : Finset (AtomOf (CPFVtx Q.B))}
    (fr : FaceFrame Q w s) : Q.G :=
  (fr.u * Q.chi.prod false)⁻¹ * w * (fr.u * Q.chi.prod false)

noncomputable def FaceFrame.H {Q : CoxFactor} {w : Q.G} {s : Finset (AtomOf (CPFVtx Q.B))}
    (fr : FaceFrame Q w s) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((fun a => F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) ''
    (fr.f : Set (Q.B →₀ ℝ)))

end Frame

section Helpers

set_option linter.unusedVariables false

def T56_fix_conj : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x y : W),
    LinearMap.ker (sig cs (x * y * x⁻¹) - 1) = (LinearMap.ker (sig cs y - 1)).map (sig cs x)

def T56_conj_component : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
      (cs : CoxeterSystem M W) (x : W) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
      (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
    F73.IsRootComponent cs (F73.fixer cs (U.map (sig cs x))) (⇑(sig cs x) '' C)

end Helpers

section FrameDefs

def SatComp (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    (C0 : Set (Q.B →₀ ℝ)) : Prop :=
  F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C0 ∧
      (∀ β ∈ C0, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C0) ∧
      (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0 ∧ c ≠ b0 ∧
          F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) ∧
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C0) = 2 ∧
      (∀ x ∈ Submodule.span ℝ C0, sig Q.cs fr.g x ∈ Submodule.span ℝ C0) ∧
      nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0) ∧
      F73.IsRootComponent Q.cs
        (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1))) C0

def R1Tripod : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    ∀ C0 : Set (Q.B →₀ ℝ), SatComp Q w s fr C0 →
    ∀ s' ∈ Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi Refl.S w, ∀ fr' : FaceFrame (F62.qSwap Q) w s',
    ∀ x : Q.G, fr'.g = x * fr.g * x⁻¹ →
      ∃ C' : Set (Q.B →₀ ℝ), F73.IsRootComponent Q.cs (F73.fixer Q.cs fr'.H) C' ∧
        ⇑(sig Q.cs x) '' C0 ⊆ C' ∧
        (∀ β ∈ C', F16.CoxeterSystem.geometricRepresentation Q.cs (frameT (F62.qSwap Q) w s') β ∈ C') ∧
        (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ C',
          3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr'.H) ∩ C' ∧ c ≠ b0 ∧
            F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard)

end FrameDefs

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma rootComponent_exists (cs : CoxeterSystem M W) (P : Subgroup W) (b : B →₀ ℝ)
    (hb : b ∈ F73.rootsIn cs P) :
    ∃ D, F73.IsRootComponent cs P D ∧ b ∈ D := by
  let R : (B →₀ ℝ) → (B →₀ ℝ) → Prop := fun a d =>
    a ∈ F73.rootsIn cs P ∧ d ∈ F73.rootsIn cs P ∧ CoxeterMatrix.geometricForm M a d ≠ 0
  let D := {a | Relation.ReflTransGen R b a}
  have hsub : D ⊆ F73.rootsIn cs P := by
    intro a ha
    induction ha with
    | refl => exact hb
    | tail _ h _ => exact h.2.1
  have hcl : ∀ a ∈ D, ∀ d ∈ F73.rootsIn cs P, CoxeterMatrix.geometricForm M a d ≠ 0 → d ∈ D := by
    intro a ha d hd had
    exact ha.tail ⟨hsub ha, hd, had⟩
  have hrev : ∀ {a d}, Relation.ReflTransGen R a d → Relation.ReflTransGen R d a := by
    intro a d h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      exact ih.head ⟨h.2.1, h.1, by rw [Glue.geometricForm_comm]; exact h.2.2⟩
  have hclosed : ∀ {a d}, Relation.ReflTransGen R a d → ∀ S : Set (B →₀ ℝ),
      (∀ u ∈ S, ∀ v ∈ F73.rootsIn cs P, CoxeterMatrix.geometricForm M u v ≠ 0 → v ∈ S) → a ∈ S → d ∈ S := by
    intro a d h
    induction h with
    | refl => exact fun S _ ha => ha
    | tail _ h ih => exact fun S hs ha => hs _ (ih S hs ha) _ h.2.1 h.2.2
  refine ⟨D, ⟨⟨b, .refl⟩, hsub, hcl, ?_⟩, .refl⟩
  intro S hSD hSne hScl
  obtain ⟨d, hd⟩ := hSne
  have hglobal : ∀ u ∈ S, ∀ v ∈ F73.rootsIn cs P, CoxeterMatrix.geometricForm M u v ≠ 0 → v ∈ S := by
    intro u hu v hv huv
    exact hScl u hu v (hcl u (hSD hu) v hv huv) huv
  have hbS : b ∈ S := hclosed (hrev (hSD hd)) S hglobal hd
  exact Set.Subset.antisymm hSD (fun a ha => hclosed ha S hglobal hbS)

theorem component_subset [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (H E : Submodule ℝ (B →₀ ℝ)) (hHE : H ≤ E) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs (F73.fixer cs E) C) :
    ∃ C' : Set (B →₀ ℝ), F73.IsRootComponent cs (F73.fixer cs H) C' ∧ C ⊆ C' := by
  have hP := (F73.nested_fixer_conj cs H E hHE).1
  have hsub : C ⊆ F73.rootsIn cs (F73.fixer cs H) := fun b hb =>
    ⟨(hC.2.1 hb).1, hP (hC.2.1 hb).2⟩
  obtain ⟨b, hb⟩ := hC.1
  obtain ⟨D, hD, hbD⟩ := rootComponent_exists cs (F73.fixer cs H) b (hsub hb)
  have heq : C ∩ D = C := hC.2.2.2 (C ∩ D) Set.inter_subset_left ⟨b, hb, hbD⟩ (by
    intro a ha d hd had
    exact ⟨hd, hD.2.2.1 a ha.2 d (hsub hd) had⟩)
  refine ⟨D, hD, ?_⟩
  intro a ha
  rw [← heq] at ha
  exact ha.2

lemma all3_form_ne (cs : CoxeterSystem M W)
    (hall3 : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3) (i j : B) (hne : i ≠ j)
    (hB : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≠ 0) :
    CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) = -(1 / 2 : ℝ) := by
  rcases hall3 i j hne with h2 | h3
  · exfalso
    apply hB
    rw [Glue.geometricForm_simpleRoot_simpleRoot, h2]
    norm_num
  · rw [Glue.geometricForm_simpleRoot_simpleRoot, h3]
    norm_num [Real.cos_pi_div_three]

lemma simple_neighbours_orthogonal [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hall3 : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3) (i j k : B)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hijB : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≠ 0)
    (hikB : CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot k) ≠ 0) :
    CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot k) = 0 := by
  by_contra hjkB
  have h1 := all3_form_ne cs hall3 i j hij hijB
  have h2 := all3_form_ne cs hall3 i k hik hikB
  have h3 := all3_form_ne cs hall3 j k hjk hjkB
  have hv : (simpleRoot i + simpleRoot j + simpleRoot k : B →₀ ℝ) ≠ 0 := by
    intro hv
    have h := congrArg (fun v : B →₀ ℝ => v i) hv
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hij, Ne.symm hik] at h
  have hp := Glue.geometricForm_pos cs _ hv
  simp only [map_add, LinearMap.add_apply, Glue.geometricForm_simpleRoot_self] at hp
  rw [Glue.geometricForm_comm (M := M) (simpleRoot j) (simpleRoot i),
    Glue.geometricForm_comm (M := M) (simpleRoot k) (simpleRoot i),
    Glue.geometricForm_comm (M := M) (simpleRoot k) (simpleRoot j), h1, h2, h3] at hp
  norm_num at hp

lemma canon_neighbours_orthogonal [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hall3 : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3) (U : Submodule ℝ (B →₀ ℝ))
    (b a d : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U))
    (ha : a ∈ F73.canonSimple cs (F73.fixer cs U)) (hd : d ∈ F73.canonSimple cs (F73.fixer cs U))
    (hab : a ≠ b) (hdb : d ≠ b) (had : a ≠ d)
    (hba : CoxeterMatrix.geometricForm M b a ≠ 0) (hbd : CoxeterMatrix.geometricForm M b d ≠ 0) :
    CoxeterMatrix.geometricForm M a d = 0 := by
  obtain ⟨x, K, _, hK⟩ := F73.canon_simple_conj cs U
  rw [hK] at hb ha hd
  obtain ⟨_, ⟨i, _, rfl⟩, rfl⟩ := hb
  obtain ⟨_, ⟨j, _, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨k, _, rfl⟩, rfl⟩ := hd
  rw [Glue.geometricForm_geometricRepresentation] at hba hbd ⊢
  apply simple_neighbours_orthogonal cs hall3 i j k
  · intro h; subst j; exact hab rfl
  · intro h; subst k; exact hdb rfl
  · intro h; subst k; exact had rfl
  · exact hba
  · exact hbd

theorem claw_of_branch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hall3 : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (b0 : B →₀ ℝ) (hb0 : b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C)
    (h3 : 3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard) :
    ∃ β1 ∈ C, ∃ β2 ∈ C, ∃ β3 ∈ C,
      F16.CoxeterMatrix.geometricForm M b0 β1 ≠ 0 ∧ F16.CoxeterMatrix.geometricForm M b0 β2 ≠ 0 ∧
      F16.CoxeterMatrix.geometricForm M b0 β3 ≠ 0 ∧ F16.CoxeterMatrix.geometricForm M β1 β2 = 0 ∧
      F16.CoxeterMatrix.geometricForm M β1 β3 = 0 ∧ F16.CoxeterMatrix.geometricForm M β2 β3 = 0 := by
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp (show 2 < _ from h3)
  refine ⟨a, ha.1.2, b, hb.1.2, d, hd.1.2, ha.2.2, hb.2.2, hd.2.2, ?_, ?_, ?_⟩
  · exact canon_neighbours_orthogonal cs hall3 U b0 a b hb0.1 ha.1.1 hb.1.1 ha.2.1 hb.2.1 hab ha.2.2 hb.2.2
  · exact canon_neighbours_orthogonal cs hall3 U b0 a d hb0.1 ha.1.1 hd.1.1 ha.2.1 hd.2.1 had ha.2.2 hd.2.2
  · exact canon_neighbours_orthogonal cs hall3 U b0 b d hb0.1 hb.1.1 hd.1.1 hb.2.1 hd.2.1 hbd hb.2.2 hd.2.2

namespace TripodAux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def formGraph (M : CoxeterMatrix B) : SimpleGraph (B →₀ ℝ) :=
  SimpleGraph.fromRel fun x y => CoxeterMatrix.geometricForm M x y ≠ 0

noncomputable def gamma (cs : CoxeterSystem M W) (x : W) (i : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs x (simpleRoot i)

lemma simple_inj : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  classical
  intro i j h
  by_contra hij
  have hh := congrArg (fun v : B →₀ ℝ => v i) h
  simp [simpleRoot, hij] at hh

lemma gamma_inj (cs : CoxeterSystem M W) (x : W) : Function.Injective (gamma cs x) :=
  fun _ _ h => simple_inj (F16.Glue.geometricRepresentation_apply_injective cs x h)

lemma gamma_form (cs : CoxeterSystem M W) (x : W) (i j : B) :
    F16.CoxeterMatrix.geometricForm M (gamma cs x i) (gamma cs x j) =
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) :=
  F16.Glue.geometricForm_geometricRepresentation cs x _ _

lemma form_adj_iff (v w : B →₀ ℝ) :
    (formGraph M).Adj v w ↔ v ≠ w ∧ F16.CoxeterMatrix.geometricForm M v w ≠ 0 := by
  simp only [formGraph, SimpleGraph.fromRel_adj]
  rw [F16.Glue.geometricForm_comm w v]
  tauto

lemma cox_adj_iff (i j : B) : (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  simp only [coxeterGraph, SimpleGraph.fromRel_adj, M.symmetric j i]
  tauto

lemma gamma_adj (cs : CoxeterSystem M W) (x : W) (i j : B) :
    (formGraph M).Adj (gamma cs x i) (gamma cs x j) ↔ (coxeterGraph M).Adj i j := by
  rw [form_adj_iff, cox_adj_iff, gamma_form, (gamma_inj cs x).ne_iff]
  by_cases h : i = j
  · simp [h]
  · rw [and_iff_right h, and_iff_right h]
    exact not_congr (F73.RootApi.form_simpleRoot_eq_zero_iff i j h)

lemma canon_image [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (U : Submodule ℝ (B →₀ ℝ)) : ∃ x : W, ∃ K : Set B,
      F73.fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom ∧
      F73.canonSimple cs (F73.fixer cs U) = gamma cs x '' K := by
  obtain ⟨x, K, hP, hS⟩ := F73.canon_simple_conj cs U
  exact ⟨x, K, hP, by rw [hS, Set.image_image]; rfl⟩

lemma component_reachable (cs : CoxeterSystem M W) (P : Subgroup W) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs P C) (x : W) (K : Set B)
    (hK : ∀ i ∈ K, gamma cs x i ∈ F73.rootsIn cs P) (i j : K)
    (hr : ((coxeterGraph M).induce K).Reachable i j) :
    gamma cs x i ∈ C → gamma cs x j ∈ C := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact id
  | @cons a b c hab p ih =>
    intro ha
    apply ih
    exact hC.2.2.1 _ ha _ (hK b b.property)
      ((form_adj_iff _ _).mp ((gamma_adj cs x a b).mpr hab)).2

lemma pullback_root [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (P : Subgroup W) (x : W) (K : Set B)
    (hP : P = (parabolic cs K).map (MulAut.conj x).toMonoidHom)
    (b : B →₀ ℝ) (hb : b ∈ F73.rootsIn cs P) :
    F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b ∈ roots cs ∧
    ∀ i, F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b i ≠ 0 → i ∈ K := by
  have hr := (F73.RootApi.mem_rootsIn_map_conj cs (parabolic cs K) x b).mp (hP ▸ hb)
  refine ⟨hr.1, ?_⟩
  intro i hi
  by_contra hik
  exact hi ((F73.root_support_iff cs K _ hr.1).mpr hr i hik)

lemma support_reachable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (v : B →₀ ℝ)
    (hv : v ∈ roots cs) (K : Set B) (hK : ∀ i, v i ≠ 0 → i ∈ K)
    (i j : B) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ((coxeterGraph M).induce K).Reachable ⟨i, hK i hi⟩ ⟨j, hK j hj⟩ := by
  let φ : (coxeterGraph M).induce {i | v i ≠ 0} →g (coxeterGraph M).induce K :=
    { toFun := fun a => ⟨a, hK a a.property⟩
      map_rel' := fun h => h }
  exact ((F73.root_support_connected cs v hv).preconnected ⟨i, hi⟩ ⟨j, hj⟩).map φ

lemma component_support [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (P : Subgroup W) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C)
    (x : W) (K : Set B) (hP : P = (parabolic cs K).map (MulAut.conj x).toMonoidHom)
    (hK : ∀ i ∈ K, gamma cs x i ∈ F73.rootsIn cs P)
    (b : B →₀ ℝ) (hb : b ∈ C) (i : B)
    (hi : F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b i ≠ 0) : gamma cs x i ∈ C := by
  classical
  let v := F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b
  obtain ⟨hv, hvK⟩ := pullback_root cs P x K hP b (hC.2.1 hb)
  have hvb : F16.CoxeterSystem.geometricRepresentation cs x v = b :=
    F16.Glue.geometricRepresentation_apply_inv_apply cs x b
  have hex : ∃ j, v j ≠ 0 ∧ F16.CoxeterMatrix.geometricForm M (simpleRoot j) v ≠ 0 := by
    by_contra! h
    have hz : F16.CoxeterMatrix.geometricForm M v v = 0 := by
      rw [F73.RootApi.form_eq_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : v j = 0
      · rw [hj, zero_mul]
      · rw [h j hj, mul_zero]
    exact (ne_of_gt (F16.Glue.geometricForm_pos cs v (F16.Glue.root_ne_zero cs hv))) hz
  obtain ⟨j, hj, hform⟩ := hex
  have hjC : gamma cs x j ∈ C := by
    apply hC.2.2.1 b hb _ (hK j (hvK j hj))
    rw [F16.Glue.geometricForm_comm]
    change F16.CoxeterMatrix.geometricForm M
      (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot j)) b ≠ 0
    rw [← hvb, F16.Glue.geometricForm_geometricRepresentation]
    exact hform
  exact component_reachable cs P C hC x K hK ⟨j, hvK j hj⟩ ⟨i, hvK i hi⟩
    (support_reachable cs v hv K hvK j i hj hi) hjC

lemma support_nonempty (cs : CoxeterSystem M W) (v : B →₀ ℝ) (hv : v ∈ roots cs) :
    ∃ i, v i ≠ 0 := by
  by_contra! h
  apply F16.Glue.root_ne_zero cs hv
  ext i
  exact h i

lemma form_support_pair [Fintype B] (v w : B →₀ ℝ)
    (h : F16.CoxeterMatrix.geometricForm M v w ≠ 0) :
    ∃ i j, v i ≠ 0 ∧ w j ≠ 0 ∧
      F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≠ 0 := by
  classical
  by_contra! hn
  apply h
  rw [F73.RootApi.form_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : v i = 0
  · rw [hi, zero_mul]
  · suffices hh : F16.CoxeterMatrix.geometricForm M (simpleRoot i) w = 0 by rw [hh, mul_zero]
    rw [F73.RootApi.form_simpleRoot_eq_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : w j = 0
    · rw [hj, zero_mul]
    · rw [hn i j hi hj, mul_zero]

lemma root_form_reachable [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (v w : B →₀ ℝ) (hv : v ∈ roots cs) (hw : w ∈ roots cs)
    (J : Set B) (hvJ : ∀ i, v i ≠ 0 → i ∈ J) (hwJ : ∀ i, w i ≠ 0 → i ∈ J)
    (hform : F16.CoxeterMatrix.geometricForm M v w ≠ 0)
    (i j : B) (hi : v i ≠ 0) (hj : w j ≠ 0) :
    ((coxeterGraph M).induce J).Reachable ⟨i, hvJ i hi⟩ ⟨j, hwJ j hj⟩ := by
  obtain ⟨p, q, hp, hq, hpq⟩ := form_support_pair v w hform
  have hpqr : ((coxeterGraph M).induce J).Reachable ⟨p, hvJ p hp⟩ ⟨q, hwJ q hq⟩ := by
    by_cases heq : p = q
    · subst q
      exact .rfl
    · apply SimpleGraph.Adj.reachable
      exact (cox_adj_iff p q).mpr ⟨heq, fun h => hpq ((F73.RootApi.form_simpleRoot_eq_zero_iff p q heq).mpr h)⟩
  exact (support_reachable cs v hv J hvJ i p hi hp).trans
    (hpqr.trans (support_reachable cs w hw J hwJ q j hq hj))

lemma component_indices_connected [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (x : W) (K : Set B) (hP : F73.fixer cs U = (parabolic cs K).map (MulAut.conj x).toMonoidHom)
    (hS : F73.canonSimple cs (F73.fixer cs U) = gamma cs x '' K) :
    ((coxeterGraph M).induce {i | i ∈ K ∧ gamma cs x i ∈ C}).Connected := by
  classical
  let J : Set B := {i | i ∈ K ∧ gamma cs x i ∈ C}
  let v : (B →₀ ℝ) → B →₀ ℝ := fun b => F16.CoxeterSystem.geometricRepresentation cs x⁻¹ b
  have hK (i : B) (hi : i ∈ K) : gamma cs x i ∈ F73.rootsIn cs (F73.fixer cs U) := by
    have hh : gamma cs x i ∈ F73.canonSimple cs (F73.fixer cs U) := hS.symm ▸ ⟨i, hi, rfl⟩
    exact hh.1
  have hv (b : B →₀ ℝ) (hb : b ∈ C) : v b ∈ roots cs :=
    (pullback_root cs _ x K hP b (hC.2.1 hb)).1
  have hvJ (b : B →₀ ℝ) (hb : b ∈ C) (i : B) (hi : v b i ≠ 0) : i ∈ J :=
    ⟨(pullback_root cs _ x K hP b (hC.2.1 hb)).2 i hi,
      component_support cs _ C hC x K hP hK b hb i hi⟩
  obtain ⟨b0, hb0⟩ := hC.1
  obtain ⟨i0, hi0⟩ := support_nonempty cs (v b0) (hv b0 hb0)
  let a : J := ⟨i0, hvJ b0 hb0 i0 hi0⟩
  have hvγ (i : B) : v (gamma cs x i) = simpleRoot i :=
    F16.Glue.geometricRepresentation_inv_apply_apply cs x (simpleRoot i)
  let D : Set (B →₀ ℝ) := {b | ∃ hb : b ∈ C, ∀ i, ∀ hi : v b i ≠ 0,
    ((coxeterGraph M).induce J).Reachable a ⟨i, hvJ b hb i hi⟩}
  have hDsub : D ⊆ C := fun _ h => h.choose
  have hDne : D.Nonempty := by
    refine ⟨b0, hb0, ?_⟩
    intro i hi
    exact support_reachable cs (v b0) (hv b0 hb0) J (hvJ b0 hb0) i0 i hi0 hi
  have hDclosed : ∀ b ∈ D, ∀ c ∈ C, F16.CoxeterMatrix.geometricForm M b c ≠ 0 → c ∈ D := by
    rintro b ⟨hb, hbD⟩ c hc hbc
    refine ⟨hc, ?_⟩
    intro j hj
    obtain ⟨i, hi⟩ := support_nonempty cs (v b) (hv b hb)
    apply (hbD i hi).trans
    apply root_form_reachable cs (v b) (v c) (hv b hb) (hv c hc) J (hvJ b hb) (hvJ c hc) _ i j hi hj
    simpa only [v, F16.Glue.geometricForm_geometricRepresentation] using hbc
  have hDC : D = C := hC.2.2.2 D hDsub hDne hDclosed
  have hreach (j : J) : ((coxeterGraph M).induce J).Reachable a j := by
    have hjD : gamma cs x j ∈ D := hDC.symm ▸ j.property.2
    obtain ⟨hjC, hjr⟩ := hjD
    have hj : v (gamma cs x j) j ≠ 0 := by rw [hvγ]; simp [simpleRoot]
    exact hjr j hj
  haveI : Nonempty J := ⟨a⟩
  exact ⟨fun i j => (hreach i).symm.trans (hreach j)⟩

end TripodAux

lemma path_covers_of_no_branch {V : Type*} [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hdeg : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b = c ∨ b = d ∨ c = d) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ ∀ x, x ∈ p.support := by
  classical
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hclosed : ∀ a ∈ p.support, ∀ z, G.Adj a z → z ∈ p.support := by
    intro a ha z haz
    by_contra hz
    obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp ha
    by_cases hi0 : i = 0
    · have hau : a = u := by simpa [hi0] using hi.symm
      have hazu : G.Adj u z := hau ▸ haz
      have hh := hmax z v (.cons hazu.symm p) (hp.cons hz)
      simp only [SimpleGraph.Walk.length_cons] at hh
      omega
    by_cases hit : i = p.length
    · have hav : a = v := by simpa [hit] using hi.symm
      have hazv : G.Adj v z := hav ▸ haz
      have hh := hmax u z (p.concat hazv) (hp.concat hz hazv)
      simp only [SimpleGraph.Walk.length_concat] at hh
      omega
    have hi1 : i - 1 + 1 = i := by omega
    have hprev : G.Adj a (p.getVert (i - 1)) := by
      have h := (p.adj_getVert_succ (i := i - 1) (by omega)).symm
      simpa only [hi1, hi] using h
    have hnext : G.Adj a (p.getVert (i + 1)) := by
      simpa only [hi] using p.adj_getVert_succ (i := i) (by omega)
    rcases hdeg a (p.getVert (i - 1)) (p.getVert (i + 1)) z hprev hnext haz with heq | heq | heq
    · have hh := hp.getVert_injOn (show i - 1 ≤ p.length by omega) (show i + 1 ≤ p.length by omega) heq
      omega
    · exact hz (heq ▸ p.getVert_mem_support (i - 1))
    · exact hz (heq ▸ p.getVert_mem_support (i + 1))
  refine ⟨u, v, p, hp, ?_⟩
  intro x
  have hreach := (SimpleGraph.reachable_iff_reflTransGen (G := G) u x).mp (hconn.preconnected u x)
  induction hreach with
  | refl => exact p.start_mem_support
  | tail _ h ih => exact hclosed _ ih _ h

lemma path_no_chord {V : Type*} (G : SimpleGraph V) (hacyc : G.IsAcyclic)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (i j : ℕ) (hij : i + 1 < j) (hj : j ≤ p.length) :
    ¬G.Adj (p.getVert i) (p.getVert j) := by
  intro hadj
  have hstart : (p.take j).getVert i = p.getVert i := by
    rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega)]
  let q : G.Walk (p.getVert i) (p.getVert j) := ((p.take j).drop i).copy hstart rfl
  have hq : q.IsPath := by simpa only [q, SimpleGraph.Walk.isPath_copy] using (hp.take j).drop i
  have heq := (hacyc.subsingleton_path (p.getVert i) (p.getVert j)).elim
    (⟨q, hq⟩ : G.Path _ _) ⟨hadj.toWalk, hadj.isPath_toWalk⟩
  have hlen := congrArg (fun r : G.Path (p.getVert i) (p.getVert j) => r.val.length) heq
  have hlen' : j - i = 1 := by simpa [q, Nat.min_eq_left hj] using hlen
  omega

namespace TripodAux

noncomputable def pathCoord {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (x : ℕ) : ℝ :=
  if h : x < m then v (p ⟨x, h⟩) else 0

theorem pathCoord_fin {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (k : Fin m) :
    pathCoord p v k.val = v (p k) := by
  unfold pathCoord
  rw [dif_pos k.isLt]

theorem pathCoord_ge {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) {x : ℕ} (hx : m ≤ x) :
    pathCoord p v x = 0 := by
  unfold pathCoord
  rw [dif_neg (by omega)]

theorem sum_eq_sum_path [Fintype B] {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (f : B → ℝ) (hf : ∀ j, j ∉ Set.range p → f j = 0) :
    ∑ j, f j = ∑ k, f (p k) := by
  classical
  rw [← Finset.sum_image (fun x _ y _ h => hp h)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hf j ?_)).symm
  rintro ⟨k, rfl⟩
  exact hj (Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩)

theorem form_path {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2) (k l : Fin m) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) (simpleRoot (p l)) =
      if l.val = k.val then 1 else if l.val = k.val + 1 ∨ l.val + 1 = k.val then -1 / 2 else 0 := by
  split_ifs with h1 h2
  · rw [Fin.ext h1]
    exact F16.Glue.geometricForm_simpleRoot_self _
  · rcases h2 with h | h
    · exact F73.RootApi.form_simpleRoot_of_eq_three _ _ (hadj k l h.symm)
    · exact F73.RootApi.form_simpleRoot_of_eq_three _ _ (by rw [M.symmetric]; exact hadj l k h)
  · have hne : p k ≠ p l := hp.ne (fun h => h1 (by rw [h]))
    rw [F73.RootApi.form_simpleRoot_eq_zero_iff _ _ hne]
    rcases lt_or_gt_of_ne (fun h => h1 h.symm : k.val ≠ l.val) with h | h
    · exact hfar k l (by omega)
    · rw [M.symmetric]
      exact hfar l k (by omega)

theorem sum_pathCoord_ite {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (a : ℕ) :
    ∑ x ∈ Finset.range m, pathCoord p v x * (if x = a then 1 else 0) = pathCoord p v a := by
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [pathCoord_ge p v h]

theorem sum_pathCoord_ite_pred {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (a : ℕ) :
    ∑ x ∈ Finset.range m, pathCoord p v x * (if x + 1 = a then 1 else 0) =
      if 0 < a then pathCoord p v (a - 1) else 0 := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h
    simp
  · rw [if_pos h, ← sum_pathCoord_ite p v (a - 1)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    split_ifs <;> first | rfl | (exfalso; omega)

theorem form_path_sum [Fintype B] {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (v : B →₀ ℝ) (hv : ∀ i, i ∉ Set.range p → v i = 0) (k : Fin m) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) v =
      v (p k) - 1 / 2 * pathCoord p v (k.val + 1) -
        1 / 2 * (if 0 < k.val then pathCoord p v (k.val - 1) else 0) := by
  rw [F73.RootApi.form_simpleRoot_eq_sum,
    sum_eq_sum_path p hp _ (fun j hj => by rw [hv j hj, zero_mul])]
  have hterm : ∀ l : Fin m, v (p l) * F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) (simpleRoot (p l)) =
      pathCoord p v l.val * ((if l.val = k.val then 1 else 0) -
        1 / 2 * (if l.val = k.val + 1 then 1 else 0) - 1 / 2 * (if l.val + 1 = k.val then 1 else 0)) := by
    intro l
    rw [pathCoord_fin, form_path p hp hadj hfar k l]
    congr 1
    split_ifs <;> first | (exfalso; omega) | norm_num
  have hsum : ∑ l : Fin m, v (p l) * F16.CoxeterMatrix.geometricForm M (simpleRoot (p k)) (simpleRoot (p l)) =
      ∑ x ∈ Finset.range m, pathCoord p v x * ((if x = k.val then 1 else 0) -
        1 / 2 * (if x = k.val + 1 then 1 else 0) - 1 / 2 * (if x + 1 = k.val then 1 else 0)) := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl (fun l _ => hterm l)
  rw [hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum,
    sum_pathCoord_ite, sum_pathCoord_ite_pred, pathCoord_fin]

end TripodAux

namespace TripodAux

def intervalVal (s t k : ℕ) : ℝ := if s ≤ k ∧ k ≤ t then 1 else 0

lemma interval_laplacian (s t k : ℕ) (hst : s ≤ t) :
    intervalVal s t k - 1 / 2 * intervalVal s t (k + 1) -
        1 / 2 * (if 0 < k then intervalVal s t (k - 1) else 0) =
      1 / 2 * ((if k = s then (1 : ℝ) else 0) + (if k = t then 1 else 0) -
        (if k + 1 = s then 1 else 0) - (if k = t + 1 then 1 else 0)) := by
  unfold intervalVal
  split_ifs <;> first | omega | norm_num

lemma interval_endpoints (s t u z : ℕ) (hst : s ≤ t) (huz : u ≤ z) :
    intervalVal s t u + intervalVal s t z -
        (if 0 < u then intervalVal s t (u - 1) else 0) - intervalVal s t (z + 1) =
      (if s = u then (1 : ℝ) else 0) + (if t + 1 = z + 1 then 1 else 0) -
        (if s = z + 1 then 1 else 0) - (if t + 1 = u then 1 else 0) := by
  unfold intervalVal
  split_ifs <;> first | omega | norm_num

lemma endpoint_zero_iff (s t u z : ℕ) (hst : s ≤ t) (huz : u ≤ z) :
    (1 / 2 : ℝ) * ((if s = u then 1 else 0) + (if t + 1 = z + 1 then 1 else 0) -
      (if s = z + 1 then 1 else 0) - (if t + 1 = u then 1 else 0)) = 0 ↔
      s ≠ u ∧ s ≠ z + 1 ∧ t + 1 ≠ u ∧ t + 1 ≠ z + 1 := by
  split_ifs <;> simp_all <;> omega

lemma pathCoord_neg {m : ℕ} (p : Fin m → B) (v : B →₀ ℝ) (k : ℕ) :
    pathCoord p (-v) k = -pathCoord p v k := by
  unfold pathCoord
  split_ifs <;> simp

lemma path_positive_profile [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (v : B →₀ ℝ) (hv : v ∈ positiveRoots cs) (hsupp : ∀ i, i ∉ Set.range p → v i = 0) :
    ∃ s t : ℕ, s ≤ t ∧ t < m ∧ ∀ k : ℕ, pathCoord p v k = intervalVal s t k := by
  obtain ⟨s, t, hst, htm, h⟩ := F73.all3_path_interval cs m p hp hadj hfar v hv hsupp
  refine ⟨s, t, hst, htm, ?_⟩
  intro k
  by_cases hk : k < m
  · exact (pathCoord_fin p v ⟨k, hk⟩).trans (h ⟨k, hk⟩)
  · rw [pathCoord_ge p v (by omega)]
    simp only [intervalVal, if_neg (show ¬(s ≤ k ∧ k ≤ t) by omega)]

lemma path_profile [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (v : B →₀ ℝ) (hv : v ∈ roots cs) (hsupp : ∀ i, i ∉ Set.range p → v i = 0) :
    ∃ s t : ℕ, s ≤ t ∧ t < m ∧
      ((∀ k : ℕ, pathCoord p v k = intervalVal s t k) ∨
        (∀ k : ℕ, pathCoord p v k = -intervalVal s t k)) := by
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hv with h | h
  · obtain ⟨s, t, hst, htm, hprof⟩ := path_positive_profile cs p hp hadj hfar v h hsupp
    exact ⟨s, t, hst, htm, Or.inl hprof⟩
  · obtain ⟨s, t, hst, htm, hprof⟩ := path_positive_profile cs p hp hadj hfar (-v) h
      (fun i hi => by simp [hsupp i hi])
    refine ⟨s, t, hst, htm, Or.inr (fun k => ?_)⟩
    have h := hprof k
    rw [pathCoord_neg] at h
    linarith

lemma path_pair_formula [Fintype B] {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (v w : B →₀ ℝ) (hv : ∀ i, i ∉ Set.range p → v i = 0) (hw : ∀ i, i ∉ Set.range p → w i = 0)
    (s t u z : ℕ) (hst : s ≤ t) (huz : u ≤ z)
    (hvprof : ∀ k, pathCoord p v k = intervalVal s t k)
    (hwprof : ∀ k, pathCoord p w k = intervalVal u z k) :
    CoxeterMatrix.geometricForm M v w =
      (1 / 2 : ℝ) * ((if s = u then 1 else 0) + (if t + 1 = z + 1 then 1 else 0) -
        (if s = z + 1 then 1 else 0) - (if t + 1 = u then 1 else 0)) := by
  have hterm (k : Fin m) : CoxeterMatrix.geometricForm M (simpleRoot (p k)) w =
      (1 / 2 : ℝ) * ((if k.val = u then 1 else 0) + (if k.val = z then 1 else 0) -
        (if k.val + 1 = u then 1 else 0) - (if k.val = z + 1 then 1 else 0)) := by
    rw [form_path_sum p hp hadj hfar w hw k, ← pathCoord_fin p w k]
    simp_rw [hwprof]
    exact interval_laplacian u z k.val huz
  have hs : CoxeterMatrix.geometricForm M v w =
      ∑ k ∈ Finset.range m, pathCoord p v k * ((1 / 2 : ℝ) *
        ((if k = u then 1 else 0) + (if k = z then 1 else 0) -
          (if k + 1 = u then 1 else 0) - (if k = z + 1 then 1 else 0))) := by
    rw [F73.RootApi.form_eq_sum, sum_eq_sum_path p hp _ (fun i hi => by rw [hv i hi, zero_mul]), Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [pathCoord_fin, hterm]
  rw [hs]
  have hterm' (k : ℕ) : pathCoord p v k * ((1 / 2 : ℝ) *
        ((if k = u then 1 else 0) + (if k = z then 1 else 0) -
          (if k + 1 = u then 1 else 0) - (if k = z + 1 then 1 else 0))) =
      (1 / 2 : ℝ) * (pathCoord p v k * (if k = u then 1 else 0) +
        pathCoord p v k * (if k = z then 1 else 0) - pathCoord p v k * (if k + 1 = u then 1 else 0) -
        pathCoord p v k * (if k = z + 1 then 1 else 0)) := by ring
  simp_rw [hterm', ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_pathCoord_ite, sum_pathCoord_ite_pred, hvprof]
  rw [interval_endpoints s t u z hst huz]

lemma path_pair_zero [Fintype B] {m : ℕ} (p : Fin m → B) (hp : Function.Injective p)
    (hadj : ∀ k l : Fin m, k.val + 1 = l.val → M (p k) (p l) = 3)
    (hfar : ∀ k l : Fin m, k.val + 1 < l.val → M (p k) (p l) = 2)
    (v w : B →₀ ℝ) (hv : ∀ i, i ∉ Set.range p → v i = 0) (hw : ∀ i, i ∉ Set.range p → w i = 0)
    (s t u z : ℕ) (hst : s ≤ t) (huz : u ≤ z)
    (hvprof : (∀ k, pathCoord p v k = intervalVal s t k) ∨ (∀ k, pathCoord p v k = -intervalVal s t k))
    (hwprof : (∀ k, pathCoord p w k = intervalVal u z k) ∨ (∀ k, pathCoord p w k = -intervalVal u z k)) :
    CoxeterMatrix.geometricForm M v w = 0 ↔
      s ≠ u ∧ s ≠ z + 1 ∧ t + 1 ≠ u ∧ t + 1 ≠ z + 1 := by
  have base (a b : B →₀ ℝ) (ha : ∀ i, i ∉ Set.range p → a i = 0) (hb : ∀ i, i ∉ Set.range p → b i = 0)
      (hpa : ∀ k, pathCoord p a k = intervalVal s t k) (hpb : ∀ k, pathCoord p b k = intervalVal u z k) :
      CoxeterMatrix.geometricForm M a b = 0 ↔
        s ≠ u ∧ s ≠ z + 1 ∧ t + 1 ≠ u ∧ t + 1 ≠ z + 1 := by
    rw [path_pair_formula p hp hadj hfar a b ha hb s t u z hst huz hpa hpb]
    exact endpoint_zero_iff s t u z hst huz
  rcases hvprof with hpa | hpa <;> rcases hwprof with hpb | hpb
  · exact base v w hv hw hpa hpb
  · have hh := base v (-w) hv (fun i hi => by simp [hw i hi]) hpa
      (fun k => by rw [pathCoord_neg, hpb k, neg_neg])
    simpa only [map_neg, neg_eq_zero] using hh
  · have hh := base (-v) w (fun i hi => by simp [hv i hi]) hw
      (fun k => by rw [pathCoord_neg, hpa k, neg_neg]) hpb
    simpa only [map_neg, LinearMap.neg_apply, neg_eq_zero] using hh
  · have hh := base (-v) (-w) (fun i hi => by simp [hv i hi]) (fun i hi => by simp [hw i hi])
      (fun k => by rw [pathCoord_neg, hpa k, neg_neg]) (fun k => by rw [pathCoord_neg, hpb k, neg_neg])
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hh

end TripodAux

theorem branch_of_claw [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hall3 : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C) (β0 β1 β2 β3 : B →₀ ℝ)
    (h0 : β0 ∈ C) (h1 : β1 ∈ C) (h2 : β2 ∈ C) (h3 : β3 ∈ C)
    (h01 : F16.CoxeterMatrix.geometricForm M β0 β1 ≠ 0) (h02 : F16.CoxeterMatrix.geometricForm M β0 β2 ≠ 0)
    (h03 : F16.CoxeterMatrix.geometricForm M β0 β3 ≠ 0) (h12 : F16.CoxeterMatrix.geometricForm M β1 β2 = 0)
    (h13 : F16.CoxeterMatrix.geometricForm M β1 β3 = 0) (h23 : F16.CoxeterMatrix.geometricForm M β2 β3 = 0) :
    ∃ b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
      3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
        F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard := by
  classical
  by_contra! hbranch
  obtain ⟨x, K, hP, hS⟩ := TripodAux.canon_image cs U
  let J : Set B := {i | i ∈ K ∧ TripodAux.gamma cs x i ∈ C}
  let G := (coxeterGraph M).induce J
  have hconn : G.Connected := TripodAux.component_indices_connected cs U C hC x K hP hS
  have hg (i : J) : TripodAux.gamma cs x i ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C :=
    ⟨hS.symm ▸ ⟨i, i.property.1, rfl⟩, i.property.2⟩
  have hginj : Function.Injective (fun i : J => TripodAux.gamma cs x i) :=
    (TripodAux.gamma_inj cs x).comp Subtype.val_injective
  have hdeg : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → b = c ∨ b = d ∨ c = d := by
    intro a b c d hab hac had
    by_contra! hne
    have hmem (j : J) (haj : G.Adj a j) : TripodAux.gamma cs x j ∈
        {r | r ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ r ≠ TripodAux.gamma cs x a ∧
          CoxeterMatrix.geometricForm M (TripodAux.gamma cs x a) r ≠ 0} := by
      have hh := (TripodAux.form_adj_iff _ _).mp ((TripodAux.gamma_adj cs x a j).mpr haj)
      exact ⟨hg j, Ne.symm hh.1, hh.2⟩
    have hfin : {r | r ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ r ≠ TripodAux.gamma cs x a ∧
        CoxeterMatrix.geometricForm M (TripodAux.gamma cs x a) r ≠ 0}.Finite :=
      ((Set.toFinite K).image (TripodAux.gamma cs x)).subset (fun r hr => hS ▸ hr.1.1)
    have hcard := (Set.two_lt_ncard_iff hfin).mpr
      ⟨_, _, _, hmem b hab, hmem c hac, hmem d had, hginj.ne hne.1, hginj.ne hne.2.1, hginj.ne hne.2.2⟩
    have hh := hbranch (TripodAux.gamma cs x a) (hg a)
    omega
  obtain ⟨a, b, walk, hwalk, hcover⟩ := path_covers_of_no_branch G hconn hdeg
  let p : Fin (walk.length + 1) → B := fun k => (walk.getVert k.val).val
  have hpinj : Function.Injective p := by
    intro k l h
    apply Fin.ext
    exact hwalk.getVert_injOn (show k.val ≤ walk.length by omega) (show l.val ≤ walk.length by omega) (Subtype.ext h)
  have hrange : Set.range p = J := by
    apply Set.Subset.antisymm
    · rintro i ⟨k, rfl⟩
      exact (walk.getVert k.val).property
    · intro i hi
      obtain ⟨k, hk, hkl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hcover ⟨i, hi⟩)
      exact ⟨⟨k, by omega⟩, congrArg Subtype.val hk⟩
  have hadj : ∀ k l : Fin (walk.length + 1), k.val + 1 = l.val → M (p k) (p l) = 3 := by
    intro k l hkl
    have ha : G.Adj (walk.getVert k.val) (walk.getVert l.val) := by
      rw [← hkl]
      exact walk.adj_getVert_succ (by have := l.isLt; omega)
    have hh := (TripodAux.cox_adj_iff (p k) (p l)).mp ha
    exact (hall3 (p k) (p l) hh.1).resolve_left hh.2
  have hfar : ∀ k l : Fin (walk.length + 1), k.val + 1 < l.val → M (p k) (p l) = 2 := by
    intro k l hkl
    by_contra hn
    have hne : p k ≠ p l := hpinj.ne (by intro heq; subst l; omega)
    have ha : G.Adj (walk.getVert k.val) (walk.getVert l.val) :=
      (TripodAux.cox_adj_iff _ _).mpr ⟨hne, hn⟩
    exact path_no_chord G ((Glue.coxeterGraph_isAcyclic cs).induce J) walk hwalk k.val l.val hkl
      (by have := l.isLt; omega) ha
  let v : (B →₀ ℝ) → B →₀ ℝ := fun r => CoxeterSystem.geometricRepresentation cs x⁻¹ r
  have hv (r : B →₀ ℝ) (hr : r ∈ C) : v r ∈ roots cs :=
    (TripodAux.pullback_root cs _ x K hP r (hC.2.1 hr)).1
  have hsupp (r : B →₀ ℝ) (hr : r ∈ C) : ∀ i, i ∉ Set.range p → v r i = 0 := by
    intro i hi
    by_contra hn
    apply hi
    rw [hrange]
    refine ⟨(TripodAux.pullback_root cs _ x K hP r (hC.2.1 hr)).2 i hn, ?_⟩
    apply TripodAux.component_support cs _ C hC x K hP _ r hr i hn
    intro j hj
    exact (show TripodAux.gamma cs x j ∈ F73.canonSimple cs (F73.fixer cs U) from hS.symm ▸ ⟨j, hj, rfl⟩).1
  obtain ⟨s0, t0, hst0, _, hp0⟩ := TripodAux.path_profile cs p hpinj hadj hfar (v β0) (hv β0 h0) (hsupp β0 h0)
  obtain ⟨s1, t1, hst1, _, hp1⟩ := TripodAux.path_profile cs p hpinj hadj hfar (v β1) (hv β1 h1) (hsupp β1 h1)
  obtain ⟨s2, t2, hst2, _, hp2⟩ := TripodAux.path_profile cs p hpinj hadj hfar (v β2) (hv β2 h2) (hsupp β2 h2)
  obtain ⟨s3, t3, hst3, _, hp3⟩ := TripodAux.path_profile cs p hpinj hadj hfar (v β3) (hv β3 h3) (hsupp β3 h3)
  have he01 := TripodAux.path_pair_zero p hpinj hadj hfar (v β0) (v β1) (hsupp β0 h0) (hsupp β1 h1)
    s0 t0 s1 t1 hst0 hst1 hp0 hp1
  have he02 := TripodAux.path_pair_zero p hpinj hadj hfar (v β0) (v β2) (hsupp β0 h0) (hsupp β2 h2)
    s0 t0 s2 t2 hst0 hst2 hp0 hp2
  have he03 := TripodAux.path_pair_zero p hpinj hadj hfar (v β0) (v β3) (hsupp β0 h0) (hsupp β3 h3)
    s0 t0 s3 t3 hst0 hst3 hp0 hp3
  have he12 := TripodAux.path_pair_zero p hpinj hadj hfar (v β1) (v β2) (hsupp β1 h1) (hsupp β2 h2)
    s1 t1 s2 t2 hst1 hst2 hp1 hp2
  have he13 := TripodAux.path_pair_zero p hpinj hadj hfar (v β1) (v β3) (hsupp β1 h1) (hsupp β3 h3)
    s1 t1 s3 t3 hst1 hst3 hp1 hp3
  have he23 := TripodAux.path_pair_zero p hpinj hadj hfar (v β2) (v β3) (hsupp β2 h2) (hsupp β3 h3)
    s2 t2 s3 t3 hst2 hst3 hp2 hp3
  simp only [v, Glue.geometricForm_geometricRepresentation] at he01 he02 he03 he12 he13 he23
  have hn01 : s0 = s1 ∨ s0 = t1 + 1 ∨ t0 + 1 = s1 ∨ t0 + 1 = t1 + 1 := by
    by_contra! hn
    exact h01 (he01.mpr hn)
  have hn02 : s0 = s2 ∨ s0 = t2 + 1 ∨ t0 + 1 = s2 ∨ t0 + 1 = t2 + 1 := by
    by_contra! hn
    exact h02 (he02.mpr hn)
  have hn03 : s0 = s3 ∨ s0 = t3 + 1 ∨ t0 + 1 = s3 ∨ t0 + 1 = t3 + 1 := by
    by_contra! hn
    exact h03 (he03.mpr hn)
  have hd12 := he12.mp h12
  have hd13 := he13.mp h13
  have hd23 := he23.mp h23
  omega

lemma branch_ncard_mono [Fintype B] [Finite W] (cs : CoxeterSystem M W) (P : Subgroup W)
    (C : Set (B →₀ ℝ)) (b : B →₀ ℝ) :
    {c | c ∈ F73.canonSimple cs P ∩ C ∧ c ≠ b ∧ CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤
      {c | c ∈ F73.canonSimple cs P ∧ c ≠ b ∧ CoxeterMatrix.geometricForm M b c ≠ 0}.ncard := by
  have hsub : {c | c ∈ F73.canonSimple cs P ∩ C ∧ c ≠ b ∧ CoxeterMatrix.geometricForm M b c ≠ 0} ⊆
      {c | c ∈ F73.canonSimple cs P ∧ c ≠ b ∧ CoxeterMatrix.geometricForm M b c ≠ 0} :=
    fun c hc => ⟨hc.1.1, hc.2⟩
  exact Set.ncard_le_ncard hsub ((F73.RootApi.roots_finite cs).subset (fun c hc => hc.1.1.1))

lemma all3_of_canon_branch (Q : CoxFactor) (U : Submodule ℝ (Q.B →₀ ℝ)) (C : Set (Q.B →₀ ℝ))
    (b : Q.B →₀ ℝ) (hb : b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U) ∩ C)
    (h3 : 3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U) ∩ C ∧ c ≠ b ∧
      CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard) :
    ∀ i j : Q.B, i ≠ j → Q.M i j = 2 ∨ Q.M i j = 3 := by
  classical
  obtain ⟨x, K, _, hS⟩ := TripodAux.canon_image Q.cs U
  obtain ⟨k, _, rfl⟩ := hS.subset hb.1
  let N : Finset Q.B := Finset.univ.filter (fun j => j ≠ k ∧ Q.M k j ≠ 2)
  have hsub : {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U) ∩ C ∧ c ≠ TripodAux.gamma Q.cs x k ∧
      CoxeterMatrix.geometricForm Q.M (TripodAux.gamma Q.cs x k) c ≠ 0} ⊆
      TripodAux.gamma Q.cs x '' (N : Set Q.B) := by
    rintro c ⟨hc, hne, hB⟩
    obtain ⟨j, _, rfl⟩ := hS.subset hc.1
    have hjk : j ≠ k := by intro h; subst j; exact hne rfl
    rw [TripodAux.gamma_form] at hB
    refine ⟨j, ?_, rfl⟩
    change j ∈ N
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjk, fun h2 => hB ((F73.RootApi.form_simpleRoot_eq_zero_iff k j (Ne.symm hjk)).mpr h2)⟩
  have hh := h3.trans ((Set.ncard_le_ncard hsub (N.finite_toSet.image _)).trans
    (Set.ncard_image_le N.finite_toSet))
  apply F69.TV.branch_all_three Q (c := k)
  simpa only [Set.ncard_coe_finset] using hh

lemma mapped_claw_branch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hall3 : ∀ i j : B, i ≠ j → M i j = 2 ∨ M i j = 3) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C) (x : W)
    (b a d e : B →₀ ℝ)
    (hb : sig cs x b ∈ C) (ha : sig cs x a ∈ C) (hd : sig cs x d ∈ C) (he : sig cs x e ∈ C)
    (hba : CoxeterMatrix.geometricForm M b a ≠ 0) (hbd : CoxeterMatrix.geometricForm M b d ≠ 0)
    (hbe : CoxeterMatrix.geometricForm M b e ≠ 0) (had : CoxeterMatrix.geometricForm M a d = 0)
    (hae : CoxeterMatrix.geometricForm M a e = 0) (hde : CoxeterMatrix.geometricForm M d e = 0) :
    ∃ b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
      3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
        CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard := by
  apply branch_of_claw cs hall3 U C hC (sig cs x b) (sig cs x a) (sig cs x d) (sig cs x e) hb ha hd he
  · simpa only [sig, Glue.geometricForm_geometricRepresentation] using hba
  · simpa only [sig, Glue.geometricForm_geometricRepresentation] using hbd
  · simpa only [sig, Glue.geometricForm_geometricRepresentation] using hbe
  · simpa only [sig, Glue.geometricForm_geometricRepresentation] using had
  · simpa only [sig, Glue.geometricForm_geometricRepresentation] using hae
  · simpa only [sig, Glue.geometricForm_geometricRepresentation] using hde

theorem r1Tripod (h56fix : T56_fix_conj) (h56comp : T56_conj_component)
    (h40keep : ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
    (h40sq : ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x) :
    R1Tripod := by
  intro Q w s hs fr C0 hsat s' hs' fr' x hx
  classical
  obtain ⟨hC0, _, ⟨b0, hb0, hbranch⟩, _, _, _, hCE⟩ := hsat
  have hall3 := all3_of_canon_branch Q fr.H C0 b0 hb0 hbranch
  obtain ⟨b1, hb1, b2, hb2, b3, hb3, h01, h02, h03, h12, h13, h23⟩ :=
    claw_of_branch Q.cs hall3 fr.H C0 b0 hb0 hbranch
  let gp : Q.G := fr'.g
  let H : Submodule ℝ (Q.B →₀ ℝ) := fr'.H
  have hgp : gp = x * fr.g * x⁻¹ := hx
  let E := LinearMap.ker (sig Q.cs (fr.g * fr.g) - 1)
  let E' := LinearMap.ker (sig Q.cs (gp * gp) - 1)
  have hgg : gp * gp = x * (fr.g * fr.g) * x⁻¹ := by rw [hgp]; group
  have hEE : E' = E.map (sig Q.cs x) := by
    dsimp only [E', E]
    rw [hgg]
    exact h56fix Q.cs x (fr.g * fr.g)
  have hCx : F73.IsRootComponent Q.cs (F73.fixer Q.cs E') (⇑(sig Q.cs x) '' C0) := by
    rw [hEE]
    exact h56comp Q.cs x E C0 hCE
  have hHE : H ≤ E' := by
    intro v hv
    change sig Q.cs (gp * gp) v - v = 0
    exact sub_eq_zero.mpr (h40sq (F62.qSwap Q) w s' hs' fr' v hv)
  obtain ⟨C', hC', hsub⟩ := component_subset Q.cs H E' hHE (⇑(sig Q.cs x) '' C0) hCx
  have hxC (b : Q.B →₀ ℝ) (hb : b ∈ C0) : sig Q.cs x b ∈ C' := hsub ⟨b, hb, rfl⟩
  have hbrC := mapped_claw_branch Q.cs hall3 H C' hC' x b0 b1 b2 b3
    (hxC b0 hb0.2) (hxC b1 hb1) (hxC b2 hb2) (hxC b3 hb3) h01 h02 h03 h12 h13 h23
  let t : Q.G := frameT (F62.qSwap Q) w s'
  have ht2 : t * t = 1 := F72.Prim.prodOn_mul_self (F62.qSwap Q).cs (F62.qSwap Q).chi _ false
  have hkeep : ∀ v ∈ H, sig Q.cs t v ∈ H := h40keep (F62.qSwap Q) w s' hs' fr'
  have hHmap : H.map (sig Q.cs t) = H := by
    apply le_antisymm
    · rintro v ⟨u, hu, rfl⟩
      exact hkeep u hu
    · intro v hv
      refine ⟨sig Q.cs t v, hkeep v hv, ?_⟩
      change CoxeterSystem.geometricRepresentation Q.cs t (CoxeterSystem.geometricRepresentation Q.cs t v) = v
      rw [← Glue.geometricRepresentation_mul_apply, ht2, Glue.geometricRepresentation_one_apply]
  let D := ⇑(sig Q.cs t) '' C'
  have hD : F73.IsRootComponent Q.cs (F73.fixer Q.cs H) D := by
    have h := h56comp Q.cs t H C' hC'
    rw [hHmap] at h
    exact h
  have htxD (b : Q.B →₀ ℝ) (hb : b ∈ C0) : sig Q.cs (t * x) b ∈ D := by
    rw [sig, Glue.geometricRepresentation_mul_apply]
    exact ⟨sig Q.cs x b, hxC b hb, rfl⟩
  have hbrD := mapped_claw_branch Q.cs hall3 H D hD (t * x) b0 b1 b2 b3
    (htxD b0 hb0.2) (htxD b1 hb1) (htxD b2 hb2) (htxD b3 hb3) h01 h02 h03 h12 h13 h23
  obtain ⟨c, hc, hc3⟩ := hbrC
  obtain ⟨d, hd, hd3⟩ := hbrD
  have hcd : c = d := F73.para_one_branch Q.cs Q.irr H c d hc.1 hd.1
    (hc3.trans (branch_ncard_mono Q.cs _ C' c)) (hd3.trans (branch_ncard_mono Q.cs _ D d))
  have hDC : D = C' := by
    by_contra hne
    have hz := F73.rootComponent_orth Q.cs _ D C' hD hC' hne d c hd.2 hc.2
    rw [← hcd, F73.RootApi.form_root_self Q.cs (hC'.2.1 hc.2).1] at hz
    norm_num at hz
  refine ⟨C', hC', hsub, ?_, c, hc, hc3⟩
  intro b hb
  exact hDC ▸ (show sig Q.cs t b ∈ D from ⟨b, hb, rfl⟩)

end Theorems

end HXT100
