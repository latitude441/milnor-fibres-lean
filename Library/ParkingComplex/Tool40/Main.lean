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
# The conjugated element of a face frame agrees with an involution on the frame space

HAND PROOF. Let s be a face of K(S, w) with a frame: sheet u, cluster f. Put g = (u c_w)^{-1} w (u c_w), let H be the span of the vectors c_w x_a, a
in f, and let t be the white product of the frame.
`frame_point`: the vertices of the atoms are closed under the map of the complex, so w(u x_a) is u x_{S a} with a sign, which is + if a = -alpha_i
with i white and - in the other cases. On the generators c_w x_a of H this gives the values of g, and the two known formulas for t give the same
values. So g = t on H (`frame_g_eq_t`).
The consequences are short. The space H is kept by g and by t, and t^2 = 1. So g^2 is the identity on H (`frame_fixSq`), and t g is the identity on H
(`frame_tg_fix`). Both maps are isometries, so they also keep the orthogonal complement of H (`frame_keep`). Since g is conjugate to w, the fixed
spaces of g^2 and w^2 have equal dimensions (`eFix_frame_g`).

FIDELITY. This is a support file. It states no printed result of the paper. The two formulas for the values of the white product on the generators of
the frame space are explicit hypotheses.
-/

namespace HXT40

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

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

section Core

lemma face_atom (Q : CoxFactor) (w : Q.G) {s : Finset (AtomOf (CPFVtx Q.B))}
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) {x : AtomOf (CPFVtx Q.B)} (hx : x ∈ s) :
    x.val ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w) := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ((F16.OrbitApi.mem_orbitC_iff.mp hs).1 hx)
  exact ha

/-- (1) THE SHEET EQUATION. -/
theorem frame_point (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) :
    Sphi Q.chi a ∈ fr.f ∧
      F16.CoxeterSystem.geometricRepresentation Q.cs w
          (F16.CoxeterSystem.geometricRepresentation Q.cs fr.u (xv Q.chi a)) =
        (if ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i then (1 : ℝ) else -1) •
          F16.CoxeterSystem.geometricRepresentation Q.cs fr.u (xv Q.chi (Sphi Q.chi a)) := by
  classical
  let v : CPFVtx Q.B := ⟨a, F16.CoxeterSystem.geometricRepresentation Q.cs fr.u (xv Q.chi a)⟩
  have hvU : v ∈ s.biUnion AtomOf.val := by
    rw [fr.hsheet]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  obtain ⟨x, hx, hv⟩ := Finset.mem_biUnion.mp hvU
  have hxa := F16.OrbitApi.mem_atoms_iff.mp (face_atom Q w hs hx)
  have hTv : Tmap Q.chi Refl.S w v ∈ x.val :=
    F16.OrbitApi.mem_of_image_eq hxa.2.2.1 hv
  have hTvU := Finset.mem_biUnion.mpr ⟨x, hx, hTv⟩
  rw [fr.hsheet] at hTvU
  obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hTvU
  have hr := congrArg CPFVtx.root he
  change b = (Sx Q.chi (act Q.cs w v)).root at hr
  rw [F52.Shared.sx_root, F52.Shared.act_root] at hr
  change b = Sphi Q.chi a at hr
  subst b
  refine ⟨hb, ?_⟩
  have hvV := F16.cpf_face_subset_verts Q.cs Q.chi _ hxa.1 hv
  have hp := congrArg CPFVtx.pt he
  change F16.CoxeterSystem.geometricRepresentation Q.cs fr.u (xv Q.chi (Sphi Q.chi a)) =
    (Sx Q.chi (act Q.cs w v)).pt at hp
  rw [F44.sx_eq Q.cs Q.chi _ (F52.Shared.act_mem_verts Q w hvV)] at hp
  by_cases hw : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i
  · have hw' : ∃ i, Q.chi.colour i = false ∧ (act Q.cs w v).root = -simpleRoot i := hw
    rw [if_pos hw'] at hp
    simpa only [if_pos hw, one_smul, F52.Shared.act_pt, v] using hp.symm
  · have hw' : ¬ ∃ i, Q.chi.colour i = false ∧ (act Q.cs w v).root = -simpleRoot i := hw
    rw [if_neg hw'] at hp
    simpa only [if_neg hw, neg_one_smul, neg_neg, F52.Shared.act_pt, v] using (congrArg Neg.neg hp).symm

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

lemma frame_white_node (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) (i : Q.B)
    (hi : Q.chi.colour i = false) (ha : -simpleRoot i ∈ fr.f) : i ∈ aNodes Q w s := by
  classical
  let v : CPFVtx Q.B := ⟨-simpleRoot i, F16.CoxeterSystem.geometricRepresentation Q.cs fr.u (xv Q.chi (-simpleRoot i))⟩
  have hvU : v ∈ s.biUnion AtomOf.val := by
    rw [fr.hsheet]
    exact Finset.mem_image.mpr ⟨-simpleRoot i, ha, rfl⟩
  obtain ⟨x, hx, hv⟩ := Finset.mem_biUnion.mp hvU
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, x, hx,
    white_vertex_kindA Q w hs hx hv ⟨i, hi, rfl⟩, v, hv, rfl⟩

lemma frame_g_generator (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) :
    F16.CoxeterSystem.geometricRepresentation Q.cs fr.g
      (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
    (if ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i then (1 : ℝ) else -1) •
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (Sphi Q.chi a)) := by
  classical
  let v := fr.u * Q.chi.prod false
  have hvc : v * Q.chi.prod false = fr.u := by
    dsimp only [v]
    rw [mul_assoc, F44.Bridge.prod_mul_self, mul_one]
  have hvg : v * fr.g = w * v := by
    dsimp only [v, FaceFrame.g]
    group
  have hvgc : v * (fr.g * Q.chi.prod false) = w * fr.u := by
    rw [← mul_assoc, hvg, mul_assoc, hvc]
  apply F16.Glue.geometricRepresentation_apply_injective Q.cs v
  simp only [map_smul, ← F16.Glue.geometricRepresentation_mul_apply]
  rw [hvgc, hvc, F16.Glue.geometricRepresentation_mul_apply]
  exact (frame_point Q w s hs fr a ha).2

/-- (2) `g = t` ON `H`. -/
theorem frame_g_eq_t (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hfixA35 : ∀ (i : Q.B) (hi : i ∈ aNodes Q w s),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i)))
    (hpt35 : ∀ (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) (haw : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
        -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (Sphi Q.chi a))) :
    ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x =
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x := by
  classical
  have hgen (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) :
      F16.CoxeterSystem.geometricRepresentation Q.cs fr.g
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) := by
    have h := frame_g_generator Q w s hs fr a ha
    by_cases hw : ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i
    · rw [if_pos hw, one_smul, Sphi, if_pos hw] at h
      obtain ⟨i, hi, rfl⟩ := hw
      exact h.trans (hfixA35 i (frame_white_node Q w s hs fr i hi ha)).symm
    · rw [if_neg hw, neg_one_smul] at h
      exact h.trans (hpt35 a ha hw).symm
  intro x hx
  change x ∈ Submodule.span ℝ _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | zero => simp only [map_zero]
  | add x y hx hy ihx ihy => simp only [map_add, ihx, ihy]
  | smul a x hx ih => simp only [map_smul, ih]

lemma frameT_sq (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    frameT Q w s * frameT Q w s = 1 := F72.Prim.prodOn_mul_self Q.cs Q.chi _ _

lemma frame_g_invariant (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s) :
    ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x ∈ fr.H := by
  intro x hx
  change x ∈ Submodule.span ℝ _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    rw [frame_g_generator Q w s hs fr a ha]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨Sphi Q.chi a, (frame_point Q w s hs fr a ha).1, rfl⟩
  | zero => simpa only [map_zero] using fr.H.zero_mem
  | add x y hx hy ihx ihy => simpa only [map_add] using fr.H.add_mem ihx ihy
  | smul a x hx ih => simpa only [map_smul] using fr.H.smul_mem a ih

/-- (3) `g²` FIXES `H` POINTWISE (`H ≤ ker (σ(g * g) - 1)`). -/
theorem frame_fixSq (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hfixA35 : ∀ (i : Q.B) (hi : i ∈ aNodes Q w s),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i)))
    (hpt35 : ∀ (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) (haw : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
        -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (Sphi Q.chi a))) :
    ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x := by
  have he := frame_g_eq_t Q w s hs fr hfixA35 hpt35
  intro x hx
  have htH : F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H := by
    rw [← he x hx]
    exact frame_g_invariant Q w s hs fr x hx
  rw [F16.Glue.geometricRepresentation_mul_apply, he x hx, he _ htH,
    ← F16.Glue.geometricRepresentation_mul_apply, frameT_sq, map_one, Module.End.one_apply]

/-- (4) `t g` FIXES `H` POINTWISE (so `t g ∈ fixer H`). -/
theorem frame_tg_fix (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hfixA35 : ∀ (i : Q.B) (hi : i ∈ aNodes Q w s),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i)))
    (hpt35 : ∀ (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) (haw : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
        -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (Sphi Q.chi a))) :
    ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x := by
  intro x hx
  rw [F16.Glue.geometricRepresentation_mul_apply, frame_g_eq_t Q w s hs fr hfixA35 hpt35 x hx,
    ← F16.Glue.geometricRepresentation_mul_apply, frameT_sq, map_one, Module.End.one_apply]

/-- (5) `t` AND `g` KEEP `H` AND `H^⊥`. -/
theorem frame_keep (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hfixA35 : ∀ (i : Q.B) (hi : i ∈ aNodes Q w s),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i))) =
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (-simpleRoot i)))
    (hpt35 : ∀ (a : Q.B →₀ ℝ) (ha : a ∈ fr.f) (haw : ¬ ∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i),
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)
          (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) =
        -F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi (Sphi Q.chi a))) :
    (∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H) ∧
      (∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x ∈ fr.H) ∧
      (∀ x ∈ (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H,
        F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H) ∧
      (∀ x ∈ (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H,
        F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x ∈
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H) := by
  have he := frame_g_eq_t Q w s hs fr hfixA35 hpt35
  have hg := frame_g_invariant Q w s hs fr
  have ht : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H := by
    intro x hx
    rw [← he x hx]
    exact hg x hx
  refine ⟨ht, hg, ?_, ?_⟩
  · intro x hx y hy
    change F16.CoxeterMatrix.geometricForm Q.M y
      (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x) = 0
    rw [← F44.Orth.form_selfAdj Q.cs (frameT_sq Q w s)]
    exact hx _ (ht y hy)
  · intro x hx y hy
    have hgg := frame_fixSq Q w s hs fr hfixA35 hpt35 y hy
    rw [F16.Glue.geometricRepresentation_mul_apply] at hgg
    change F16.CoxeterMatrix.geometricForm Q.M y
      (F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x) = 0
    conv_lhs => lhs; rw [← hgg]
    rw [F16.Glue.geometricForm_geometricRepresentation]
    exact hx _ (hg y hy)

lemma fixed_kernel_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A G L : E →ₗ[ℝ] E) (hL : Function.Bijective L)
    (h : ∀ x, A (L x) = L (G x)) :
    Module.finrank ℝ (LinearMap.ker (G - LinearMap.id)) =
      Module.finrank ℝ (LinearMap.ker (A - LinearMap.id)) := by
  have mem (Q : E →ₗ[ℝ] E) (x : E) :
      x ∈ LinearMap.ker (Q - LinearMap.id) ↔ Q x = x := by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  let f : LinearMap.ker (G - LinearMap.id) →ₗ[ℝ] LinearMap.ker (A - LinearMap.id) :=
    { toFun := fun x => ⟨L x, (mem A _).mpr (by rw [h, (mem G _).mp x.property])⟩
      map_add' := by intro x y; apply Subtype.ext; exact L.map_add _ _
      map_smul' := by intro r x; apply Subtype.ext; exact L.map_smul r _ }
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      apply Subtype.ext
      exact hL.1 (congrArg Subtype.val he)
    · intro y
      obtain ⟨x, hx⟩ := hL.2 (y : E)
      have hG : G x = x := hL.1 (by rw [← h, hx, (mem A _).mp y.property])
      exact ⟨⟨x, (mem G _).mpr hG⟩, Subtype.ext hx⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq

theorem eFix_frame_g (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s) :
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) := by
  let v := fr.u * Q.chi.prod false
  have hconj : (w * w) * v = v * (fr.g * fr.g) := by
    dsimp only [v, FaceFrame.g]
    group
  have hbij : Function.Bijective (F16.CoxeterSystem.geometricRepresentation Q.cs v) := by
    refine ⟨F16.Glue.geometricRepresentation_apply_injective Q.cs v, ?_⟩
    intro y
    refine ⟨F16.CoxeterSystem.geometricRepresentation Q.cs v⁻¹ y, ?_⟩
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
  apply fixed_kernel_finrank _ _ (F16.CoxeterSystem.geometricRepresentation Q.cs v) hbij
  intro x
  simp only [← F16.Glue.geometricRepresentation_mul_apply]
  rw [hconj]

end Core

end HXT40
