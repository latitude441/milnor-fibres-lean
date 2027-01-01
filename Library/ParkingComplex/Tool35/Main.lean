/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step41.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step72.Main
public import Mathlib

@[expose] public section

/-!
# Face frames and the index formula for a face of the orbit complex

HAND PROOF. Let s be a face of K(S, w). A face frame gives one group element u (the sheet) and one cluster f such that the vertices of the atoms of s
are the points (a, u x_a), a in f. It exists by the definition of the complex (`exists_faceFrame`). Let I be the set of white nodes i such that a
one-point atom of the fixed kind (kind A) of s has the label -alpha_i. Let t be the product of the white simple reflections outside I, and let H be
the span of the vectors c_w x_a, a in f.
The theorem `actual_face_index` says: the dimension of the (-1)-space of t on the orthogonal complement of H, plus the number of atoms of s, is the
number of white nodes.
First, t fixes c_w x_a for a = -alpha_i, i in I (`frameT_fix_A`). For the other labels a, compatibility gives a_i = 0 for i in I (`frame_label_zero`),
and t(c_w x_a) = -c_w x_{S a} (`frameT_point`), where S is the reflection of the labels. So t keeps H, and H is the direct sum of the spans of the
atoms.
On the span of one atom the dimension of the (-1)-space is 0 for kind A, and 1 for the two other kinds: a single vector with sign -1, or an exchanged
pair (`exchange_dim`). These numbers add (`negIndex_sup`, `partition_negIndex`), so H carries the number of atoms that are not of kind A.
On the full space the (-1)-space of t has as its dimension the number of white nodes outside I (`prodOn_negative_dim`), and I has as many members as
there are kind A atoms (`aNodes_card`). The form is positive definite and t is orthogonal, so the space is the sum of H and its orthogonal complement,
and t keeps both. Subtract the two numbers.

FIDELITY. This is a support file. It states no printed result of the paper. The classification of the atoms (one or two vertices, exactly one kind) is
an explicit hypothesis of the index formula.
-/

namespace HXT35

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def nCol [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Y : Bool) : ℕ :=
  (Finset.univ.filter (fun i => χ.colour i = Y)).card

end Defs

section Frame

/-- A FRAME of a face `s` of `K(S, w)`: ONE sheet `u` and ONE cluster `f ∈ Γ` whose vertices
`(a, σ(u) x_a)`, `a ∈ f`, are exactly the vertices of the atoms of `s` (the dimension map's N44). -/
structure FaceFrame (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) where
  /-- The sheet. -/
  u : Q.G
  /-- The labels: one cluster. -/
  f : Finset (Q.B →₀ ℝ)
  hf : f ∈ gammaC Q.chi
  hsheet : s.biUnion AtomOf.val =
    f.image (fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs u (xv Q.chi a)⟩ : CPFVtx Q.B))

open Classical in
/-- THE A-NODE SET `I` of a face `s` of `K(S, w)`: the white `i` such that some atom of `s` has kind A and a
vertex with root `-α_i` (the dimension map's `hI`). -/
noncomputable def aNodes (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) : Finset Q.B :=
  Finset.univ.filter fun i => Q.chi.colour i = false ∧ ∃ x ∈ s,
    F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A ∧ ∃ v ∈ x.val, v.root = -simpleRoot i

noncomputable def frameT (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) : Q.G :=
  F72.prodOn Q.cs Q.chi (Finset.univ \ aNodes Q w s) false

/-- THE REFRAMED SPAN `H = span {σ(c_w) x_a : a ∈ f}`. -/
noncomputable def FaceFrame.H {Q : CoxFactor} {w : Q.G} {s : Finset (AtomOf (CPFVtx Q.B))}
    (fr : FaceFrame Q w s) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((fun a => F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) ''
    (fr.f : Set (Q.B →₀ ℝ)))

end Frame

section Core

/-- FACE-FRAME (N44): every face of `K(S, w)` has a frame. -/
theorem exists_faceFrame (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) : Nonempty (FaceFrame Q w s) := by
  classical
  have hsf := (F16.OrbitApi.mem_orbitC_iff.mp hs).2
  obtain ⟨f, hf, u, hu⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mp hsf
  refine ⟨⟨u, f, hf, ?_⟩⟩
  ext v
  exact (hu v).trans Finset.mem_image.symm

lemma face_atom (Q : CoxFactor) (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))}
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) {x : AtomOf (CPFVtx Q.B)} (hx : x ∈ s) :
    x.val ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ((F16.OrbitApi.mem_orbitC_iff.mp hs).1 hx)
  exact ha

lemma cpf_point_ne_zero (Q : CoxFactor) {c : Finset (CPFVtx Q.B)} (hc : c ∈ cpf Q.cs Q.chi)
    {v : CPFVtx Q.B} (hv : v ∈ c) : v.pt ≠ 0 := by
  classical
  obtain ⟨f, hf, u, hu⟩ := (F16.CpfApi.mem_cpf_iff Q.cs Q.chi _).mp hc
  obtain ⟨a, ha, rfl⟩ := (hu v).mp hv
  intro he
  apply (F72.full_face_fix Q.cs Q.irr Q.chi f hf).1.ne_zero ⟨a, ha⟩
  apply F16.Glue.geometricRepresentation_apply_injective Q.cs u
  rw [map_zero]
  exact he

lemma kindA_label (Q : CoxFactor) (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))}
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) {x : AtomOf (CPFVtx Q.B)} (hx : x ∈ s)
    (hA : F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A) :
    ∃ i, Q.chi.colour i = false ∧ ∃ v, x.val = {v} ∧ v.root = -simpleRoot i := by
  classical
  have hxa := face_atom Q w hs hx
  obtain ⟨v, hv, hTv, heig⟩ :=
    (F39.hasKind_atom _ (F16.cpf_isComplex Q.cs Q.chi) _ _ _ hxa).2.1.mp hA
  have hvx : v ∈ x.val := by rw [hv]; exact Finset.mem_singleton_self _
  have hxf := (F16.OrbitApi.mem_atoms_iff.mp hxa).1
  have hvV : v ∈ verts (cpf Q.cs Q.chi) := by
    exact F16.cpf_face_subset_verts Q.cs Q.chi _ hxf hvx
  have he : F16.CoxeterSystem.geometricRepresentation Q.cs w v.pt = v.pt := by
    simpa only [F39.eigW, one_smul] using heig
  have hw : ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i := by
    by_contra hn
    have ht := congrArg CPFVtx.pt hTv
    change (Sx Q.chi (act Q.cs w v)).pt = v.pt at ht
    rw [F44.sx_eq Q.cs Q.chi _ (F52.Shared.act_mem_verts Q w hvV)] at ht
    simp only [F52.Shared.act_root, F52.Shared.act_pt, if_neg hn, he] at ht
    apply cpf_point_ne_zero Q hxf hvx
    ext i
    have hh := congrArg (fun z : Q.B →₀ ℝ => z i) ht
    simp only [Finsupp.coe_neg, Pi.neg_apply] at hh
    change v.pt i = 0
    linarith
  obtain ⟨i, hi, hvi⟩ := hw
  exact ⟨i, hi, v, hv, hvi⟩

lemma singleton_atom_same_root (Q : CoxFactor) (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))}
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) {x y : AtomOf (CPFVtx Q.B)} (hx : x ∈ s) (hy : y ∈ s)
    {v v' : CPFVtx Q.B} (hv : x.val = {v}) (hv' : y.val = {v'}) (he : v.root = v'.root) : x = y := by
  have hxf : v ∈ s.biUnion AtomOf.val := Finset.mem_biUnion.mpr
    ⟨x, hx, by rw [hv]; exact Finset.mem_singleton_self _⟩
  have hyf : v' ∈ s.biUnion AtomOf.val := Finset.mem_biUnion.mpr
    ⟨y, hy, by rw [hv']; exact Finset.mem_singleton_self _⟩
  have he' := F16.cpf_root_injOn Q.cs Q.chi _ (F16.OrbitApi.mem_orbitC_iff.mp hs).2
    _ hxf _ hyf he
  have hval : x.val = y.val := by rw [hv, hv', he']
  cases x; cases y
  exact congrArg AtomOf.mk hval

open Classical in
/-- `|I|` is the number of kind-A atoms of the face. -/
theorem aNodes_card (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) :
    (aNodes Q w s).card =
      (s.filter fun x => F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A).card := by
  classical
  let A := s.filter fun x => F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A
  have hd : ∀ x ∈ A, ∃ i, Q.chi.colour i = false ∧ ∃ v, x.val = {v} ∧ v.root = -simpleRoot i := by
    intro x hx
    exact kindA_label Q w hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  let f : ∀ x ∈ A, Q.B := fun x hx => Classical.choose (hd x hx)
  have hf : ∀ x hx, Q.chi.colour (f x hx) = false ∧
      ∃ v, x.val = {v} ∧ v.root = -simpleRoot (f x hx) := fun x hx => Classical.choose_spec (hd x hx)
  symm
  apply Finset.card_bij f
  · intro x hx
    obtain ⟨hc, v, hv, hvr⟩ := hf x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hc, x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2,
      v, by rw [hv]; exact Finset.mem_singleton_self _, hvr⟩
  · intro x hx y hy he
    obtain ⟨_, v, hv, hvr⟩ := hf x hx
    obtain ⟨_, v', hv', hvr'⟩ := hf y hy
    exact singleton_atom_same_root Q w hs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      hv hv' (by rw [hvr, hvr', he])
  · intro i hi
    obtain ⟨_, x, hx, hA, v, hv, hvr⟩ := (Finset.mem_filter.mp hi).2
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, hA⟩
    obtain ⟨_, v', hv', hvr'⟩ := hf x hxA
    have hvv : v = v' := Finset.mem_singleton.mp (hv' ▸ hv)
    refine ⟨x, hxA, ?_⟩
    have he : simpleRoot (f x hxA) = simpleRoot i :=
      neg_injective (hvr'.symm.trans (hvv ▸ hvr))
    exact Finsupp.single_left_injective one_ne_zero he

/-- `t` fixes the reframed A points `σ(c_w) x_{-α_i}`, `i ∈ I`. -/
theorem frameT_fix_A (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (i : Q.B)
    (hi : i ∈ aNodes Q w s) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i))) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i)) := by
  classical
  have hiw := (Finset.mem_filter.mp hi).2.1
  rw [F44.Orth.cw_xv_neg_white Q.cs Q.chi hiw, frameT, F72.Prim.prodOn_apply,
    sub_eq_self]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨hj, hjw⟩ := Finset.mem_filter.mp hj
  have hji : j ≠ i := by intro he; subst j; exact (Finset.mem_sdiff.mp hj).2 hi
  rw [map_add, (F44.form_xv Q.cs Q.chi _).1 j hjw,
    F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hji (hjw.trans hiw.symm)]
  simp [simpleRoot, Ne.symm hji]

lemma aNodes_white (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    {i : Q.B} (hi : i ∈ aNodes Q w s) : Q.chi.colour i = false := by
  classical
  exact (Finset.mem_filter.mp hi).2.1

lemma aNodes_label (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (fr : FaceFrame Q w s) {i : Q.B} (hi : i ∈ aNodes Q w s) : -simpleRoot i ∈ fr.f := by
  classical
  obtain ⟨_, x, hx, _, v, hv, hroot⟩ := (Finset.mem_filter.mp hi).2
  have hv' : v ∈ s.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
  rw [fr.hsheet] at hv'
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hv'
  have he' := congrArg CPFVtx.root he
  change a = v.root at he'
  rwa [he', hroot] at ha

lemma frame_label_zero (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (fr : FaceFrame Q w s) (a : Q.B →₀ ℝ) (ha : a ∈ fr.f)
    (haw : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i)
    {i : Q.B} (hi : i ∈ aNodes Q w s) : a i = 0 := by
  have hif := aNodes_label Q w s fr hi
  have hf := (F16.CpfApi.mem_gammaC_iff Q.chi _).mp fr.hf
  have hne : -simpleRoot i ≠ a := fun he => haw ⟨i, aNodes_white Q w s hi, he.symm⟩
  have hcomp := hf.2 _ hif _ ha hne
  have h := ((F49.compat_c1 Q.cs Q.chi).2 _ (hf.1 hif) _ (hf.1 ha) 0 i rfl).mp hcomp
  exact h

/-- `t (c_w x_a) = -c_w x_{S a}` for every label `a ∉ -Π_w` of the frame. -/
theorem frameT_point (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) (haw : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i) :
    F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
      -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (Sphi Q.chi a)) := by
  classical
  have he : F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) (xv Q.chi a) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a) := by
    rw [frameT, F72.Prim.prodOn_apply, F72.Prim.prod_eq_prodOn_univ, F72.Prim.prodOn_apply]
    congr 1
    apply Finset.sum_subset
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    · intro j hj hj'
      have hjw := (Finset.mem_filter.mp hj).2
      have hjI : j ∈ aNodes Q w s := by
        by_contra h
        exact hj' (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, h⟩, hjw⟩)
      rw [(F44.form_xv Q.cs Q.chi a).1 j hjw, frame_label_zero Q w s fr a ha haw hjI]
      simp
  have hSq : F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
      (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) (xv Q.chi a)) = xv Q.chi a := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, frameT, F72.Prim.prodOn_mul_self,
      F16.Glue.geometricRepresentation_one_apply]
  have hS : xv Q.chi (Sphi Q.chi a) =
      -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a) := by
    have h41 := F41.xv_Sphi Q.cs ⟨Q.chi.colour, Q.chi.comm⟩
    by_cases hb : ∃ i, Q.chi.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · obtain ⟨i, hi, hia⟩ := hb
      exact h41.2 i hi a hia
    · apply h41.1 a (((F16.CpfApi.mem_gammaC_iff Q.chi _).mp fr.hf).1 ha)
      show Sphi Q.chi a = F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) a
      rw [Sphi, if_neg haw, if_neg hb]
  rw [← he, hSq, hS, map_neg, neg_neg]
  rw [← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self,
    F16.Glue.geometricRepresentation_one_apply]

noncomputable def negIndex {E : Type} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (U : Submodule ℝ E) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (f + 1) ⊓ U : Submodule ℝ E)

lemma involution_apply {V : Type} [AddCommGroup V] [Module ℝ V]
    {t : Module.End ℝ V} (ht : t * t = 1) (x : V) : t (t x) = x :=
  congrArg (fun f : Module.End ℝ V => f x) ht

lemma exchange_dim {V : Type} [AddCommGroup V] [Module ℝ V]
    (t : Module.End ℝ V) (ht : t * t = 1) (U1 U2 : Submodule ℝ V)
    (hd : Disjoint U1 U2) (hmap : U1.map t = U2) :
    Module.finrank ℝ (LinearMap.ker (t + 1) ⊓ (U1 ⊔ U2) : Submodule ℝ V) = Module.finrank ℝ U1 := by
  have hm : ∀ x ∈ U1, t x ∈ U2 := by
    intro x hx
    rw [← hmap]
    exact ⟨x,hx,rfl⟩
  have hm' : ∀ x ∈ U2, t x ∈ U1 := by
    intro x hx
    rw [← hmap] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change t (t y) ∈ U1
    rw [involution_apply ht]
    exact hy
  let K := LinearMap.ker (t + 1) ⊓ (U1 ⊔ U2)
  let f : U1 →ₗ[ℝ] K := ((1 - t).comp U1.subtype).codRestrict K (by
    intro x
    constructor
    · change t ((x : V) - t x) + ((x : V) - t x) = 0
      rw [map_sub, involution_apply ht]
      abel
    · exact Submodule.sub_mem _ (Submodule.mem_sup_left x.property)
        (Submodule.mem_sup_right (hm x x.property)))
  have hinj : Function.Injective f := by
    intro x y he
    have he' : (x : V) - t x = (y : V) - t y := congrArg Subtype.val he
    have hfix : t ((x : V) - y) = (x : V) - y := by
      rw [map_sub]
      apply sub_eq_zero.mp
      calc
        _ = -(((x : V) - t x) - ((y : V) - t y)) := by abel
        _ = 0 := by rw [he', sub_self, neg_zero]
    have hzero : (x : V) - y = 0 := hd.le_bot
      ⟨U1.sub_mem x.property y.property, hfix ▸ hm _ (U1.sub_mem x.property y.property)⟩
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp x.property.2
    have hx : t (x : V) + (x : V) = 0 := LinearMap.mem_ker.mp x.property.1
    have heq : a + t b = -(t a + b) := by
      rw [← hab, map_add] at hx
      apply eq_neg_of_add_eq_zero_left
      calc
        _ = t a + t b + (a + b) := by abel
        _ = 0 := hx
    have hzero : a + t b = 0 := hd.le_bot ⟨U1.add_mem ha (hm' b hb),
      heq ▸ U2.neg_mem (U2.add_mem (hm a ha) hb)⟩
    have hzero' : t a + b = 0 := by
      have h := congrArg t hzero
      simpa only [map_add, map_zero, involution_apply ht] using h
    have hb' : b = -t a := eq_neg_of_add_eq_zero_right hzero'
    refine ⟨⟨a,ha⟩,Subtype.ext ?_⟩
    change a - t a = (x : V)
    rw [← hab, hb']
    exact sub_eq_add_neg _ _
  exact (LinearEquiv.ofBijective f ⟨hinj,hsurj⟩).finrank_eq.symm

lemma negIndex_sup {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : Module.End ℝ E) (U1 U2 : Submodule ℝ E) (hd : Disjoint U1 U2)
    (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2) :
    negIndex f (U1 ⊔ U2) = negIndex f U1 + negIndex f U2 := by
  let K := LinearMap.ker (f + 1)
  have heq : K ⊓ (U1 ⊔ U2) = (K ⊓ U1) ⊔ (K ⊓ U2) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx.2
      have hsum : (f a + a) + (f b + b) = 0 := by
        have h : f (a + b) + (a + b) = 0 := LinearMap.mem_ker.mp hx.1
        rw [map_add] at h
        calc
          _ = f a + f b + (a + b) := by abel
          _ = 0 := h
      have hneg : f a + a = -(f b + b) := eq_neg_of_add_eq_zero_left hsum
      have hzero : f a + a = 0 := hd.le_bot
        ⟨U1.add_mem (h1 a ha) ha, hneg ▸ U2.neg_mem (U2.add_mem (h2 b hb) hb)⟩
      have hzero' : f b + b = 0 := by rw [hzero, zero_add] at hsum; exact hsum
      exact Submodule.mem_sup.mpr ⟨a,⟨hzero,ha⟩,b,⟨hzero',hb⟩,rfl⟩
    · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have hdK : Disjoint (K ⊓ U1) (K ⊓ U2) := hd.mono inf_le_right inf_le_right
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ U1) (K ⊓ U2)
  rw [hdK.eq_bot, finrank_bot, add_zero, ← heq] at hdim
  exact hdim

lemma span_inv {E V : Type} [AddCommGroup E] [Module ℝ E] (G : Module.End ℝ E)
    (z : V → E) (U : Set V) (h : ∀ v ∈ U, G (z v) ∈ Submodule.span ℝ (z '' U)) :
    ∀ x ∈ Submodule.span ℝ (z '' U), G x ∈ Submodule.span ℝ (z '' U) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨v, hv, rfl⟩ := hy; exact h v hv
  | zero => simpa using (Submodule.zero_mem (Submodule.span ℝ (z '' U)))
  | add x y hx hy hx' hy' => simpa using Submodule.add_mem _ hx' hy'
  | smul r x hx hx' => simpa using Submodule.smul_mem _ r hx'

lemma negIndex_fixed {E : Type} [AddCommGroup E] [Module ℝ E] (G : Module.End ℝ E)
    (U : Submodule ℝ E) (h : ∀ x ∈ U, G x = x) : negIndex G U = 0 := by
  have hk : LinearMap.ker (G + 1) ⊓ U = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have he : G x + x = 0 := LinearMap.mem_ker.mp hx.1
    rw [h x hx.2, ← two_smul ℝ x] at he
    exact (smul_eq_zero.mp he).resolve_left two_ne_zero
  unfold negIndex
  rw [hk, finrank_bot]

lemma negIndex_neg {E : Type} [AddCommGroup E] [Module ℝ E] (G : Module.End ℝ E)
    (U : Submodule ℝ E) (h : ∀ x ∈ U, G x = -x) : negIndex G U = Module.finrank ℝ U := by
  have hk : U ≤ LinearMap.ker (G + 1) := by
    intro x hx
    change G x + x = 0
    rw [h x hx, neg_add_cancel]
  unfold negIndex
  rw [inf_eq_right.mpr hk]

lemma span_disjoint {E V : Type} [AddCommGroup E] [Module ℝ E] (z : V → E) (U A B : Set V)
    (hi : LinearIndepOn ℝ z U) (hA : A ⊆ U) (hB : B ⊆ U) (hd : Disjoint A B) :
    Disjoint (Submodule.span ℝ (z '' A)) (Submodule.span ℝ (z '' B)) :=
  ((linearIndepOn_union_iff hd).mp (hi.mono (Set.union_subset hA hB))).2.2

lemma partition_negIndex {E V X : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq V] [DecidableEq X] (G : Module.End ℝ E) (z : V → E)
    (U : Finset V) (s : Finset X) (val : X → Finset V) (P : X → Prop) [DecidablePred P]
    (hli : LinearIndepOn ℝ z (U : Set V)) (hsub : ∀ x ∈ s, val x ⊆ U)
    (hdis : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (val x) (val y))
    (hinv : ∀ x ∈ s, ∀ v ∈ Submodule.span ℝ (z '' (val x : Set V)),
      G v ∈ Submodule.span ℝ (z '' (val x : Set V)))
    (hind : ∀ x ∈ s, negIndex G (Submodule.span ℝ (z '' (val x : Set V))) = if P x then 0 else 1) :
    (∀ v ∈ Submodule.span ℝ (z '' (s.biUnion val : Set V)),
      G v ∈ Submodule.span ℝ (z '' (s.biUnion val : Set V))) ∧
      negIndex G (Submodule.span ℝ (z '' (s.biUnion val : Set V))) = (s.filter fun x => ¬ P x).card := by
  have aux : ∀ q : Finset X, q ⊆ s →
      (∀ v ∈ Submodule.span ℝ (z '' (q.biUnion val : Set V)),
        G v ∈ Submodule.span ℝ (z '' (q.biUnion val : Set V))) ∧
      negIndex G (Submodule.span ℝ (z '' (q.biUnion val : Set V))) = (q.filter fun x => ¬ P x).card := by
    intro q
    induction q using Finset.induction_on with
    | empty =>
      intro _
      constructor
      · simp only [Finset.biUnion_empty, Finset.coe_empty, Set.image_empty, Submodule.span_empty]
        intro v hv
        have hv0 : v = 0 := hv
        subst v
        exact G.map_zero
      · simp only [Finset.biUnion_empty, Finset.coe_empty, Set.image_empty, Submodule.span_empty,
          Finset.filter_empty, Finset.card_empty]
        unfold negIndex
        rw [inf_bot_eq, finrank_bot]
    | @insert x q hx ih =>
      intro hq
      have hxs := hq (Finset.mem_insert_self _ _)
      have hqs : q ⊆ s := fun y hy => hq (Finset.mem_insert_of_mem hy)
      obtain ⟨hqinv, hqind⟩ := ih hqs
      have hqU : q.biUnion val ⊆ U := by
        intro v hv
        obtain ⟨y, hy, hv⟩ := Finset.mem_biUnion.mp hv
        exact hsub y (hqs hy) hv
      have hd : Disjoint (val x : Set V) (q.biUnion val : Set V) := by
        apply Set.disjoint_left.mpr
        intro v hvx hvq
        obtain ⟨y, hy, hvy⟩ := Finset.mem_biUnion.mp hvq
        have hxy : x ≠ y := fun he => hx (he ▸ hy)
        exact Finset.disjoint_left.mp (hdis x hxs y (hqs hy) hxy) hvx hvy
      have hdH := span_disjoint z (U : Set V) _ _ hli (hsub x hxs) hqU hd
      rw [Finset.biUnion_insert, Finset.coe_union, Set.image_union, Submodule.span_union]
      constructor
      · intro v hv
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hinv x hxs a ha))
          (Submodule.mem_sup_right (hqinv b hb))
      · rw [negIndex_sup _ _ _ hdH (hinv x hxs) hqinv, hind x hxs, hqind]
        by_cases hp : P x
        · simp only [Finset.filter_insert, not_true_eq_false, hp, if_false, if_true, zero_add]
        · simp only [Finset.filter_insert, hp, not_false_eq_true, if_true, if_false]
          rw [Finset.card_insert_of_notMem (fun he => hx (Finset.mem_filter.mp he).1)]
          omega
  exact aux s Finset.Subset.rfl

lemma prodOn_negative_dim (Q : CoxFactor) (J : Finset Q.B) (b : Bool) :
    Module.finrank ℝ (LinearMap.ker
      (F16.CoxeterSystem.geometricRepresentation Q.cs (F72.prodOn Q.cs Q.chi J b) + 1)) =
      (J.filter fun j => Q.chi.colour j = b).card := by
  classical
  let N := J.filter fun j => Q.chi.colour j = b
  let G := F16.CoxeterSystem.geometricRepresentation Q.cs (F72.prodOn Q.cs Q.chi J b)
  let U := Submodule.span ℝ (simpleRoot '' (N : Set Q.B))
  have hk : LinearMap.ker (G + 1) = U := by
    apply le_antisymm
    · intro x hx
      have hx' : G x = -x := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp hx)
      have hsum : x + x = ∑ j ∈ N,
          (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) x) • simpleRoot j := by
        have he := F72.Prim.prodOn_apply Q.cs Q.chi J b x
        change G x = x - _ at he
        rw [hx'] at he
        calc
          x + x = x - (-x) := by abel
          _ = _ := by rw [he]; abel
      have hm : ∑ j ∈ N, (2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) x) • simpleRoot j ∈ U := by
        apply Submodule.sum_mem
        intro j hj
        exact Submodule.smul_mem U _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [← hsum, ← two_smul ℝ x] at hm
      exact (Submodule.smul_mem_iff U two_ne_zero).mp hm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, hj, rfl⟩
      change G (simpleRoot j) + simpleRoot j = 0
      have hneg := F72.Prim.prodOn_apply_simpleRoot_self Q.cs Q.chi J b
        (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
      rw [hneg, neg_add_cancel]
  change Module.finrank ℝ (LinearMap.ker (G + 1)) = N.card
  rw [hk]
  have hi : LinearIndependent ℝ (fun j : N => (simpleRoot (j : Q.B) : Q.B →₀ ℝ)) :=
    (Finsupp.linearIndependent_single_one (ι := Q.B) (R := ℝ)).comp _ Subtype.val_injective
  have hr : Set.range (fun j : N => (simpleRoot (j : Q.B) : Q.B →₀ ℝ)) = simpleRoot '' (N : Set Q.B) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j, j.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  change Module.finrank ℝ (Submodule.span ℝ (simpleRoot '' (N : Set Q.B))) = N.card
  rw [← hr]
  simpa only [Fintype.card_coe] using finrank_span_eq_card hi

lemma frame_root_mem (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (fr : FaceFrame Q w s) {v : CPFVtx Q.B} (hv : v ∈ s.biUnion AtomOf.val) : v.root ∈ fr.f := by
  classical
  rw [fr.hsheet] at hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  exact ha

lemma frame_root_image (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (fr : FaceFrame Q w s) : CPFVtx.root '' (s.biUnion AtomOf.val : Set (CPFVtx Q.B)) =
      (fr.f : Set (Q.B →₀ ℝ)) := by
  classical
  ext a
  constructor
  · rintro ⟨v, hv, rfl⟩; exact frame_root_mem Q w s fr hv
  · intro ha
    refine ⟨⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs fr.u (xv Q.chi a)⟩, ?_, rfl⟩
    rw [fr.hsheet]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩

lemma white_vertex_kindA (Q : CoxFactor) (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))}
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) {x : AtomOf (CPFVtx Q.B)} (hx : x ∈ s)
    {v : CPFVtx Q.B} (hv : v ∈ x.val)
    (hw : ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i) :
    F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A := by
  classical
  have hxa := face_atom Q w hs hx
  obtain ⟨hxf, _, hTx, hmin⟩ := F16.OrbitApi.mem_atoms_iff.mp hxa
  have hTvx : Tmap Q.chi Refl.S w v ∈ x.val := hTx ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hvV := F16.cpf_face_subset_verts Q.cs Q.chi _ hxf hv
  have hroot : (Tmap Q.chi Refl.S w v).root = v.root := by
    change (Sx Q.chi (act Q.cs w v)).root = v.root
    rw [F52.Shared.sx_root, F52.Shared.act_root]
    rw [Sphi, if_pos hw]
  have hTv := F16.cpf_root_injOn Q.cs Q.chi _ hxf _ hTvx _ hv hroot
  have hval : x.val = {v} := (hmin {v}
    ((F16.cpf_isComplex Q.cs Q.chi).2 _ hxf _ (Finset.singleton_subset_iff.mpr hv))
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    (by simp only [Finset.image_singleton, hTv])).symm
  refine ⟨v, hval, ?_⟩
  have hp := congrArg CPFVtx.pt hTv
  change (Sx Q.chi (act Q.cs w v)).pt = v.pt at hp
  rw [F44.sx_eq Q.cs Q.chi _ (F52.Shared.act_mem_verts Q w hvV)] at hp
  have hw' : ∃ i, Q.chi.colour i = false ∧ (act Q.cs w v).root = -simpleRoot i := hw
  rw [if_pos hw'] at hp
  simpa only [F52.Shared.act_pt, F39.eigW, one_smul] using hp

/-- INDEX (N46): the minus index of `t` on `H^⊥` plus the number of atoms of the face is `n_white`. -/
theorem actual_face_index (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w)
    (hkind : ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w),
      (s.card = 1 ∨ s.card = 2) ∧
        ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) s k)
    (fr : FaceFrame Q w s) :
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
        (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card =
      nCol Q.chi false := by
  classical
  let U := s.biUnion AtomOf.val
  let z : CPFVtx Q.B → Q.B →₀ ℝ := fun v =>
    F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi v.root)
  let G := F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
  let P : AtomOf (CPFVtx Q.B) → Prop := fun x =>
    F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) x.val F39.Kind.A
  have hUf : U ∈ cpf Q.cs Q.chi := (F16.OrbitApi.mem_orbitC_iff.mp hs).2
  have hxU : ∀ x ∈ s, x.val ⊆ U := by
    intro x hx v hv
    exact Finset.mem_biUnion.mpr ⟨x, hx, hv⟩
  have hH : fr.H = Submodule.span ℝ (z '' (U : Set (CPFVtx Q.B))) := by
    unfold FaceFrame.H
    change Submodule.span ℝ _ = Submodule.span ℝ
      (((fun a => F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) ∘
        CPFVtx.root) '' (U : Set (CPFVtx Q.B)))
    rw [Set.image_comp, frame_root_image Q w s fr]
  have hzli : LinearIndepOn ℝ z (U : Set (CPFVtx Q.B)) := by
    have hli := ((F72.full_face_fix Q.cs Q.irr Q.chi fr.f fr.hf).1).map'
      (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false))
      (LinearMap.ker_eq_bot.mpr (F16.Glue.geometricRepresentation_apply_injective Q.cs (Q.chi.prod false)))
    let f : U → fr.f := fun v => ⟨v.val.root, frame_root_mem Q w s fr v.property⟩
    have hfi : Function.Injective f := by
      intro v v' he
      apply Subtype.ext
      exact F16.cpf_root_injOn Q.cs Q.chi _ hUf _ v.property _ v'.property (congrArg Subtype.val he)
    exact hli.comp f hfi
  have hz0 : ∀ v ∈ U, z v ≠ 0 := fun v hv => hzli.ne_zero hv
  have hGg : frameT Q w s * frameT Q w s = 1 := F72.Prim.prodOn_mul_self Q.cs Q.chi _ _
  have hGsq : G * G = 1 := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) *
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) = 1
    rw [← map_mul, hGg, map_one]
  have hTx : ∀ x ∈ s, ∀ v ∈ x.val, Tmap Q.chi Refl.S w v ∈ x.val := by
    intro x hx v hv
    have h := (F16.OrbitApi.mem_atoms_iff.mp (face_atom Q w hs hx)).2.2.1
    rw [← h]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  have hAct : ∀ x ∈ s, ∀ v ∈ x.val,
      G (z v) = if P x then z v else -z (Tmap Q.chi Refl.S w v) := by
    intro x hx v hv
    by_cases hp : P x
    · rw [if_pos hp]
      obtain ⟨i, hiw, v', hval, hvr⟩ := kindA_label Q w hs hx hp
      have hvv : v = v' := Finset.mem_singleton.mp (hval ▸ hv)
      subst v
      have hi : i ∈ aNodes Q w s := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hiw, x, hx, hp, v', by rw [hval]; exact Finset.mem_singleton_self _, hvr⟩
      change F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi v'.root)) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi v'.root)
      rw [hvr]
      exact frameT_fix_A Q w s i hi
    · rw [if_neg hp]
      have haw : ¬ ∃ i, Q.chi.colour i = false ∧ v.root = -simpleRoot i :=
        fun h => hp (white_vertex_kindA Q w hs hx hv h)
      have hroot : (Tmap Q.chi Refl.S w v).root = Sphi Q.chi v.root := by
        change (Sx Q.chi (act Q.cs w v)).root = _
        rw [F52.Shared.sx_root, F52.Shared.act_root]
      have h := frameT_point Q w s fr v.root (frame_root_mem Q w s fr (hxU x hx hv)) haw
      change G (z v) = -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false)
        (xv Q.chi (Tmap Q.chi Refl.S w v).root)
      rw [hroot]
      exact h
  have hInv : ∀ x ∈ s, ∀ v ∈ Submodule.span ℝ (z '' (x.val : Set (CPFVtx Q.B))),
      G v ∈ Submodule.span ℝ (z '' (x.val : Set (CPFVtx Q.B))) := by
    intro x hx
    apply span_inv
    intro v hv
    rw [hAct x hx v hv]
    split_ifs
    · exact Submodule.subset_span ⟨v, hv, rfl⟩
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨_, hTx x hx v hv, rfl⟩)
  have hDis : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint x.val y.val := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    have he := F16.OrbitApi.atom_eq_of_mem (F16.cpf_isComplex Q.cs Q.chi)
      (face_atom Q w hs hx) (face_atom Q w hs hy) hv hv'
    apply hxy
    cases x; cases y
    exact congrArg AtomOf.mk he
  have hInd : ∀ x ∈ s, negIndex G (Submodule.span ℝ (z '' (x.val : Set (CPFVtx Q.B)))) =
      if P x then 0 else 1 := by
    intro x hx
    have hxa := face_atom Q w hs hx
    obtain ⟨_, k, hk, huniq⟩ := hkind x.val hxa
    by_cases hp : P x
    · rw [if_pos hp]
      apply negIndex_fixed
      have hle : Submodule.span ℝ (z '' (x.val : Set (CPFVtx Q.B))) ≤ LinearMap.ker (G - 1) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨v, hv, rfl⟩
        change G (z v) - z v = 0
        rw [hAct x hx v hv, if_pos hp, sub_self]
      intro v hv
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hv))
    · rw [if_neg hp]
      cases k with
      | A => exact False.elim (hp hk)
      | B =>
        obtain ⟨v, hval, hTv, _⟩ :=
          (F39.hasKind_atom _ (F16.cpf_isComplex Q.cs Q.chi) _ _ _ hxa).2.2.mp hk
        have hv : v ∈ x.val := by rw [hval]; exact Finset.mem_singleton_self _
        have hle : Submodule.span ℝ (z '' (x.val : Set (CPFVtx Q.B))) ≤ LinearMap.ker (G + 1) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨v', hv', rfl⟩
          have he : v' = v := Finset.mem_singleton.mp (hval ▸ hv')
          subst v'
          change G (z v) + z v = 0
          rw [hAct x hx v hv, if_neg hp, hTv, neg_add_cancel]
        rw [negIndex_neg G _ (fun v hv => eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp (hle hv)))]
        rw [hval, Finset.coe_singleton, Set.image_singleton]
        exact finrank_span_singleton (hz0 v (hxU x hx hv))
      | C =>
        obtain ⟨v, hne, hTT, hval⟩ := hk
        have hv : v ∈ x.val := by rw [hval]; simp
        have hvT := hTx x hx v hv
        let A := Submodule.span ℝ ({z v} : Set (Q.B →₀ ℝ))
        let B := Submodule.span ℝ ({z (Tmap Q.chi Refl.S w v)} : Set (Q.B →₀ ℝ))
        have hd : Disjoint A B := by
          have h := span_disjoint z (U : Set (CPFVtx Q.B)) {v} {Tmap Q.chi Refl.S w v}
            hzli (Set.singleton_subset_iff.mpr (hxU x hx hv))
            (Set.singleton_subset_iff.mpr (hxU x hx hvT)) (Set.disjoint_singleton.mpr hne.symm)
          simpa only [Set.image_singleton] using h
        have hm : A.map G = B := by
          change (Submodule.span ℝ {z v}).map G = Submodule.span ℝ {z (Tmap Q.chi Refl.S w v)}
          rw [Submodule.map_span, Set.image_singleton, hAct x hx v hv, if_neg hp]
          apply le_antisymm <;> apply Submodule.span_le.mpr
          · intro y hy
            rw [Set.mem_singleton_iff] at hy
            subst y
            exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
          · intro y hy
            rw [Set.mem_singleton_iff] at hy
            subst y
            have hmem : -z (Tmap Q.chi Refl.S w v) ∈
                Submodule.span ℝ {-z (Tmap Q.chi Refl.S w v)} :=
              Submodule.subset_span (Set.mem_singleton _)
            have hmem' := Submodule.neg_mem _ hmem
            rw [neg_neg] at hmem'
            exact hmem'
        have hspan : Submodule.span ℝ (z '' (x.val : Set (CPFVtx Q.B))) = A ⊔ B := by
          simp only [hval, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
            Submodule.span_insert, A, B]
        rw [hspan]
        exact (exchange_dim G hGsq A B hd hm).trans (finrank_span_singleton (hz0 v (hxU x hx hv)))
  obtain ⟨hHU, hHI⟩ := partition_negIndex G z U s AtomOf.val P hzli hxU hDis hInv hInd
  have hHinv : ∀ v ∈ fr.H, G v ∈ fr.H := by simpa only [hH] using hHU
  have hHind : negIndex G fr.H = (s.filter fun x => ¬ P x).card := by simpa only [hH] using hHI
  let form := F16.CoxeterMatrix.geometricForm Q.M
  have hd : Disjoint fr.H (form.orthogonal fr.H) := by
    apply Submodule.disjoint_def.mpr
    intro v hv hv'
    by_contra h0
    have hpos : 0 < form v v := F9.Glue.geometricForm_pos Q.cs v h0
    exact ne_of_gt hpos (hv' v hv)
  have hrefl : form.IsRefl := by
    intro x y h
    change F16.CoxeterMatrix.geometricForm Q.M y x = 0
    rw [F16.Glue.geometricForm_comm]
    exact h
  have hc := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := form) (W := fr.H) hrefl).mpr hd
  have hperp : ∀ v ∈ form.orthogonal fr.H, G v ∈ form.orthogonal fr.H := by
    intro v hv x hx
    change F16.CoxeterMatrix.geometricForm Q.M x
      (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) v) = 0
    rw [← F44.Orth.form_selfAdj Q.cs hGg]
    exact hv _ (hHinv x hx)
  have hadd := negIndex_sup G fr.H (form.orthogonal fr.H) hd hHinv hperp
  rw [hc.sup_eq_top, hHind] at hadd
  unfold negIndex at hadd
  rw [inf_top_eq] at hadd
  have hglobal : Module.finrank ℝ (LinearMap.ker (G + 1)) + (aNodes Q w s).card = nCol Q.chi false := by
    have hdim := prodOn_negative_dim Q (Finset.univ \ aNodes Q w s) false
    change Module.finrank ℝ (LinearMap.ker (G + 1)) = _ at hdim
    apply (congrArg (fun n : ℕ => n + (aNodes Q w s).card) hdim).trans
    let C := Finset.univ.filter fun j => Q.chi.colour j = false
    have hI : aNodes Q w s ⊆ C := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, aNodes_white Q w s hi⟩
    have he : (Finset.univ \ aNodes Q w s).filter (fun j => Q.chi.colour j = false) = C \ aNodes Q w s := by
      ext i
      simp only [C, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [he]
    exact Finset.card_sdiff_add_card_eq_card hI
  have hAcard : (aNodes Q w s).card = (s.filter P).card := aNodes_card Q w s hs
  have hcount := Finset.card_filter_add_card_filter_not (s := s) P
  change Module.finrank ℝ (LinearMap.ker (G + 1) ⊓ form.orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card = _
  omega

end Core

end HXT35
