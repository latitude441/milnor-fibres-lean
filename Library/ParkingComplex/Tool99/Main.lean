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
public import Library.ParkingComplex.Step44.Orth
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step73.RootApi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Zero coordinates for the frame of a face

HAND PROOF. Let a face have the frame `f` (a set of pairwise compatible roots), let `t` be the class
of the first colour, and let `H` be the span of the vectors `t x_a`, `a ∈ f`. Let `J` be a set of
generators of the first colour such that `α_j` is a root of the pointwise stabilizer of `H` for `j ∈
J`.

(1) `form_simpleRoot_cw_xv`: `Q(α_j, t x_a) = -½ a_j` for `j` of the first colour. So `a_j = 0` for
all `a ∈ f` and `j ∈ J`.

(2) `frame_fix_spaces`: by the hypothesis `hEXT` the set `f' = f ∪ {-α_j : j ∈ J}` is a set of
pairwise compatible roots. For such a set the vectors `x_a` are independent, and their span is the
fixed space of some group element (`full_face_fix`). Conjugation by `t` gives `z`, `z'` with `ker(z
- 1) = H` and `ker(z' - 1)` the span of the `t x_a`, `a ∈ f'`. The first space is in the second one.
The union is disjoint, by the coordinates at `j`, so the dimensions differ by `|J|`. As `t x_(-α_j)
= ½ ω_j`, the second space contains `ω_j`.

(3) `multiAFace`: these are the conditions of the statement `CanonVanish`, which is a hypothesis
here. So a canonical simple root of the stabilizer of `H` that is not one of the `α_j`, `j ∈ J`, has
the coordinate `0` at all `j ∈ J`. The theorem applies this to the generators of the first colour
whose simple roots are in a given component.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT99

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

def CanonVanish : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ), IsFundamentalWeights M ω → ∀ (z z' : W) (J : Finset B),
      LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1) ≤
          LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1) →
      (∀ j ∈ J, ω j ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1)) →
      Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z' - 1)) =
          Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)) + J.card →
      (∀ j ∈ J, simpleRoot j ∈
        F73.rootsIn cs (F73.fixer cs (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1)))) →
      ∀ b ∈ F73.canonSimple cs (F73.fixer cs (LinearMap.ker (CoxeterSystem.geometricRepresentation cs z - 1))),
        (∀ j ∈ J, b ≠ simpleRoot j) → ∀ j ∈ J, b j = 0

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

noncomputable def FaceFrame.H {Q : CoxFactor} {w : Q.G} {s : Finset (AtomOf (CPFVtx Q.B))}
    (fr : FaceFrame Q w s) : Submodule ℝ (Q.B →₀ ℝ) :=
  Submodule.span ℝ ((fun a => F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a)) ''
    (fr.f : Set (Q.B →₀ ℝ)))

end Frame

def MultiAFace : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
    (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
    ∀ J0 : Finset Q.B, (∀ j, j ∈ J0 ↔ Q.chi.colour j = false ∧ j ∉ aNodes Q w s ∧ simpleRoot j ∈ C) →
    ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) → ∀ j ∈ J0, b j = 0

private lemma prod_false_simpleRoot_white {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {j : B}
    (hj : χ.colour j = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (simpleRoot j) = -simpleRoot j := by
  have hs : ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = false),
      (2 * CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)) • simpleRoot i =
        (2 : ℝ) • simpleRoot j := by
    rw [Finset.sum_eq_single j]
    · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
    · intro i hi hij
      rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hij
        ((Finset.mem_filter.mp hi).2.trans hj.symm), mul_zero, zero_smul]
    · intro hj'
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hj'
  rw [F44.Bridge.prod_apply, hs, two_smul]
  abel

private lemma cw_xv_neg_simpleRoot_eq_half_weight {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {j : B} (hj : χ.colour j = false) :
    CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ (-simpleRoot j)) =
      (1 / 2 : ℝ) • ω j := by
  have hxv : xv χ (-simpleRoot j) =
      CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω j) := by
    rw [F44.Bridge.xv_eq_iff]
    have h1 : CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω j) =
        (1 / 2 : ℝ) • (ω j - (2 : ℝ) • simpleRoot j) := by
      rw [map_smul, F44.Orth.prod_weight_eq cs χ hω hj]
    have h2 : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) ((1 / 2 : ℝ) • ω j)) =
        (1 / 2 : ℝ) • ω j := by
      rw [← F16.Glue.geometricRepresentation_mul_apply, mul_assoc,
        F44.Bridge.prod_mul_self cs χ false, mul_one, map_smul,
        F44.Orth.prod_weight_ne cs χ hω (by rw [hj]; decide)]
    have h12 : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    rw [h2, h1, smul_sub, smul_smul, h12, one_smul]
    abel
  rw [hxv, ← F16.Glue.geometricRepresentation_mul_apply, F44.Bridge.prod_mul_self cs χ false,
    F16.Glue.geometricRepresentation_one_apply]

private lemma ker_conj_involution {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {t : W} (ht : t * t = 1) (g : W) :
    LinearMap.ker (CoxeterSystem.geometricRepresentation cs (t * g * t) - 1) =
      (LinearMap.ker (CoxeterSystem.geometricRepresentation cs g - 1)).map
        (CoxeterSystem.geometricRepresentation cs t) := by
  ext y
  simp only [LinearMap.mem_ker, Submodule.mem_map, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero]
  constructor
  · intro hy
    refine ⟨CoxeterSystem.geometricRepresentation cs t y, ?_, ?_⟩
    · have hmul : t * (t * g * t) = g * t := by
        rw [← mul_assoc, ← mul_assoc, ht, one_mul]
      calc
        CoxeterSystem.geometricRepresentation cs g (CoxeterSystem.geometricRepresentation cs t y)
            = CoxeterSystem.geometricRepresentation cs (t * (t * g * t)) y := by
                rw [hmul, F16.Glue.geometricRepresentation_mul_apply]
        _ = CoxeterSystem.geometricRepresentation cs t y := by
              rw [F16.Glue.geometricRepresentation_mul_apply, hy]
    · rw [← F16.Glue.geometricRepresentation_mul_apply, ht,
        F16.Glue.geometricRepresentation_one_apply]
  · rintro ⟨x, hx, rfl⟩
    have hmul : (t * g * t) * t = t * g := by
      rw [mul_assoc, ht, mul_one]
    calc
      CoxeterSystem.geometricRepresentation cs (t * g * t)
          (CoxeterSystem.geometricRepresentation cs t x)
          = CoxeterSystem.geometricRepresentation cs (t * g) x := by
              rw [← F16.Glue.geometricRepresentation_mul_apply, hmul]
      _ = CoxeterSystem.geometricRepresentation cs t x := by
            rw [F16.Glue.geometricRepresentation_mul_apply, hx]

private lemma finrank_map_involution {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {t : W} (ht : t * t = 1) (K : Submodule ℝ (B →₀ ℝ)) :
    Module.finrank ℝ (K.map (CoxeterSystem.geometricRepresentation cs t)) =
      Module.finrank ℝ K := by
  have hinv : ∀ v, CoxeterSystem.geometricRepresentation cs t
      (CoxeterSystem.geometricRepresentation cs t v) = v := fun v => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, ht,
      F16.Glue.geometricRepresentation_one_apply]
  let e : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
    { CoxeterSystem.geometricRepresentation cs t with
      invFun := CoxeterSystem.geometricRepresentation cs t
      left_inv := hinv
      right_inv := hinv }
  exact e.finrank_map_eq K

private lemma finrank_span_xv_eq_card {B W : Type} [Group W] {M : CoxeterMatrix B}
    [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (g : Finset (B →₀ ℝ))
    (hli : LinearIndependent ℝ (fun a : g => xv χ (a : B →₀ ℝ))) :
    Module.finrank ℝ (Submodule.span ℝ (xv χ '' (g : Set (B →₀ ℝ)))) = g.card := by
  have hrange : xv χ '' (g : Set (B →₀ ℝ)) = Set.range (fun a : g => xv χ (a : B →₀ ℝ)) := by
    ext x
    simp
  rw [hrange, finrank_span_eq_card hli, Fintype.card_coe]

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem form_simpleRoot_cw_xv [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {j : B} (hj : χ.colour j = false) (a : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (simpleRoot j)
        (CoxeterSystem.geometricRepresentation cs (χ.prod false) (xv χ a)) = -(1 / 2 : ℝ) * a j := by
  have hinv : χ.prod false * χ.prod false = 1 := F44.Bridge.prod_mul_self cs χ false
  rw [← F44.Orth.form_selfAdj cs hinv (simpleRoot j) (xv χ a),
    prod_false_simpleRoot_white cs χ hj, map_neg, LinearMap.neg_apply,
    (F44.Orth.orth cs χ a).1 j hj]
  ring

open Classical in
theorem frame_fix_spaces
    (hEXT : ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
      (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)), f ∈ gammaC χ → ∀ J0 : Finset B,
        (∀ a ∈ f, ∀ j ∈ J0, a j = 0) → f ∪ J0.image (fun j => -simpleRoot j) ∈ gammaC χ)
    (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    {ω : Q.B → Q.B →₀ ℝ} (hω : IsFundamentalWeights Q.M ω) (J : Finset Q.B)
    (hJw : ∀ j ∈ J, Q.chi.colour j = false)
    (hJ : ∀ j ∈ J, simpleRoot j ∈ F73.rootsIn Q.cs (F73.fixer Q.cs fr.H)) :
    ∃ z z' : Q.G, fr.H = LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z - 1) ∧
      LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z - 1) ≤
        LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z' - 1) ∧
      (∀ j ∈ J, ω j ∈ LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z' - 1)) ∧
      Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z' - 1)) =
        Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z - 1)) + J.card := by
  have ha_zero : ∀ a ∈ fr.f, ∀ j ∈ J, a j = 0 := by
    intro a ha j hj
    obtain ⟨hsr_root, hsr_refl⟩ := (F73.RootApi.mem_rootsIn_iff Q.cs _ _).mp (hJ j hj)
    have horth := (F73.RootApi.rootRefl_mem_fixer_iff Q.cs hsr_root fr.H).mp hsr_refl
    have hmem : CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi a) ∈ fr.H :=
      Submodule.subset_span ⟨a, Finset.mem_coe.mpr ha, rfl⟩
    have hform := horth _ hmem
    rw [form_simpleRoot_cw_xv Q.cs Q.chi (hJw j hj) a] at hform
    linarith
  let f' : Finset (Q.B →₀ ℝ) := fr.f ∪ J.image (fun j => -simpleRoot j)
  have hf' : f' ∈ gammaC Q.chi := hEXT Q.B Q.G Q.cs Q.chi fr.f fr.hf J ha_zero
  have hdisj : Disjoint fr.f (J.image (fun j => -simpleRoot j)) := by
    refine Finset.disjoint_right.mpr fun x hx_img hx_f => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx_img
    have h0 := ha_zero (-simpleRoot j) hx_f j hj
    simp only [Finsupp.coe_neg, Pi.neg_apply, F16.Glue.simpleRoot_apply_self] at h0
    norm_num at h0
  have hneg_inj : Function.Injective (fun j : Q.B => -simpleRoot j) := by
    intro j₁ j₂ h
    have hr := congrArg (rootRefl Q.cs) (neg_inj.mp h)
    rw [F73.RootApi.rootRefl_simpleRoot, F73.RootApi.rootRefl_simpleRoot] at hr
    exact F16.Glue.simple_injective Q.cs hr
  have hcard : f'.card = fr.f.card + J.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective J hneg_inj]
  obtain ⟨hli, z₀, hz₀⟩ := F72.full_face_fix Q.cs Q.irr Q.chi fr.f fr.hf
  obtain ⟨hli', z₀', hz₀'⟩ := F72.full_face_fix Q.cs Q.irr Q.chi f' hf'
  let tp : Q.G := Q.chi.prod false
  have htp : tp * tp = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  let z : Q.G := tp * z₀ * tp
  let z' : Q.G := tp * z₀' * tp
  have hz_ker : LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z - 1) = fr.H := by
    rw [ker_conj_involution Q.cs htp z₀, hz₀, Submodule.map_span, Set.image_image]
    rfl
  let H' : Submodule ℝ (Q.B →₀ ℝ) :=
    Submodule.span ℝ
      ((fun a => CoxeterSystem.geometricRepresentation Q.cs tp (xv Q.chi a)) ''
        (f' : Set (Q.B →₀ ℝ)))
  have hz'_ker : LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z' - 1) = H' := by
    rw [ker_conj_involution Q.cs htp z₀', hz₀', Submodule.map_span, Set.image_image]
  refine ⟨z, z', hz_ker.symm, ?_, ?_, ?_⟩
  · rw [hz_ker, hz'_ker]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_left))
  · intro j hj
    rw [hz'_ker]
    have hmem_f' : -simpleRoot j ∈ f' :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    have hv : CoxeterSystem.geometricRepresentation Q.cs tp (xv Q.chi (-simpleRoot j)) ∈ H' :=
      Submodule.subset_span ⟨-simpleRoot j, Finset.mem_coe.mpr hmem_f', rfl⟩
    rw [cw_xv_neg_simpleRoot_eq_half_weight Q.cs Q.chi hω (hJw j hj)] at hv
    have h2v := H'.smul_mem (2 : ℝ) hv
    have h2half : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rwa [smul_smul, h2half, one_smul] at h2v
  · have hdim_z : Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z - 1)) =
        fr.f.card := by
      rw [ker_conj_involution Q.cs htp z₀, finrank_map_involution Q.cs htp, hz₀,
        finrank_span_xv_eq_card Q.chi fr.f hli]
    have hdim_z' : Module.finrank ℝ (LinearMap.ker (CoxeterSystem.geometricRepresentation Q.cs z' - 1)) =
        f'.card := by
      rw [ker_conj_involution Q.cs htp z₀', finrank_map_involution Q.cs htp, hz₀',
        finrank_span_xv_eq_card Q.chi f' hli']
    rw [hdim_z', hdim_z, hcard]

open Classical in
theorem multiAFace (hCORE : CanonVanish)
    (hEXT : ∀ (B W : Type) [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
      (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset (B →₀ ℝ)), f ∈ gammaC χ → ∀ J0 : Finset B,
        (∀ a ∈ f, ∀ j ∈ J0, a j = 0) → f ∪ J0.image (fun j => -simpleRoot j) ∈ gammaC χ) :
    MultiAFace := by
  intro Q w s _hs fr C hC _hkept J0 hJ0 b hb _hbC hb_ne j hj
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  have hJ0w : ∀ k ∈ J0, Q.chi.colour k = false := fun k hk => ((hJ0 k).mp hk).1
  have hJ0_roots : ∀ k ∈ J0, simpleRoot k ∈ F73.rootsIn Q.cs (F73.fixer Q.cs fr.H) :=
    fun k hk => hC.2.1 ((hJ0 k).mp hk).2.2
  obtain ⟨z, z', hz, hle, hω_ker, hdim⟩ :=
    frame_fix_spaces hEXT Q w s fr hω J0 hJ0w hJ0_roots
  rw [hz] at hJ0_roots hb
  exact hCORE Q.B Q.G Q.M Q.cs ω hω z z' J0 hle hω_ker hdim hJ0_roots b hb hb_ne j hj

end Theorems

end HXT99
