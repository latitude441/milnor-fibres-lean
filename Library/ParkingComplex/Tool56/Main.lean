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
public import Library.ParkingComplex.Step72.Main

@[expose] public section

/-!
# Conjugation of root components, and the case of equality without a positive trace

HAND PROOF. `fix_conj` and `conj_component`: the fixed space of x y x^{-1} is the image under x of the fixed space of y, and x sends the root
components of the stabiliser of a space U to those of the stabiliser of x U. The stabiliser of x U is the conjugate of that of U (`fixer_map`), and x
keeps the form. `frame_conj`: the elements g and g' of a frame for one colouring and of a frame for the opposite colouring are conjugate, because both
are conjugates of w.
`exact_terms`: assume that a face frame satisfies rho(w) = 2 index, and that the trace of t is at most 0 on each kept component with a branch vertex
and at most 1 on each kept component whose diagram is a path. Then on the span of each kept component the nonreal dimension of g is exactly twice the
index of t. By the trace bounds each term (nonreal dimension minus 2 index) of the orbit sum is at most 0. By the assumption the sum is at least 0. So
each term is 0.
`exact_zero`: if also the trace of t on the span of a kept component is at most 0, then this trace is 0, the nonreal dimension of g is the dimension
of the span, and the component is a component of the stabiliser of the fixed space of g^2. The trace is dim - 2 index, and 2 index is the nonreal
dimension, which is at most dim. So the trace is also at least 0. The last statement is the hypothesis on components with full nonreal dimension.

FIDELITY. This is a support file. It states no printed result of the paper. The facts on the frame, on the components, on the traces, the orbit sum
and the transfer of a component with full nonreal dimension are explicit hypotheses.
-/

namespace HXT56

open F1 F16 F18

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def eFix (cs : CoxeterSystem M W) (w : W) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1))

noncomputable def rho [Fintype B] (cs : CoxeterSystem M W) (w : W) : ℤ :=
  (Fintype.card B : ℤ) - (eFix cs w : ℤ)

noncomputable abbrev sig (cs : CoxeterSystem M W) (w : W) : Module.End ℝ (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs w

open Classical in
noncomputable def trOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℝ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℝ U (f.restrict h) else 0

noncomputable def indOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (f + 1) ⊓ U : Submodule ℝ (B →₀ ℝ))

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

noncomputable def frameInd (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
    (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ))

end Frame

section Core

/-- (1) CONJUGATING A FIXED SPACE: `ker (σ(x y x⁻¹) - 1) = σ(x) (ker (σ(y) - 1))`. -/
theorem fix_conj {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x y : W) :
    LinearMap.ker (sig cs (x * y * x⁻¹) - 1) = (LinearMap.ker (sig cs y - 1)).map (sig cs x) := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
  constructor
  · intro hv
    refine Submodule.mem_map.mpr ⟨sig cs x⁻¹ v, ?_, Glue.geometricRepresentation_apply_inv_apply cs x v⟩
    have hh := congrArg (sig cs x⁻¹) hv
    simpa only [sig, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply, LinearMap.mem_ker,
      LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] using hh
  · rintro ⟨u, hu, rfl⟩
    have hu' : sig cs y u = u := sub_eq_zero.mp hu
    simp only [sig, Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_inv_apply_apply]
    rw [hu']

lemma fixer_map {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (x : W) (U : Submodule ℝ (B →₀ ℝ)) :
    F73.fixer cs (U.map (sig cs x)) = (F73.fixer cs U).map (MulAut.conj x).toMonoidHom := by
  ext g
  rw [F73.RootApi.mem_map_conj, F73.RootApi.mem_fixer_iff, F73.RootApi.mem_fixer_iff]
  constructor
  · intro hg v hv
    have hh := congrArg (sig cs x⁻¹) (hg (sig cs x v) (Submodule.mem_map.mpr ⟨v, hv, rfl⟩))
    simpa only [sig, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using hh
  · intro hg v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
    have hh := congrArg (sig cs x) (hg u hu)
    simpa only [sig, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_apply_inv_apply] using hh

/-- (2) CONJUGATING A FIXER COMPONENT: `σ(x)` maps a root component of `fixer U` onto a root component of
`fixer (σ(x) U)`. -/
theorem conj_component {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (x : W) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C) :
    F73.IsRootComponent cs (F73.fixer cs (U.map (sig cs x))) (⇑(sig cs x) '' C) := by
  rw [fixer_map cs x U]
  have hinv (v : B →₀ ℝ) := Glue.geometricRepresentation_inv_apply_apply cs x v
  have hback (v : B →₀ ℝ) := Glue.geometricRepresentation_apply_inv_apply cs x v
  have hroots (v : B →₀ ℝ) := F73.RootApi.mem_rootsIn_map_conj cs (F73.fixer cs U) x v
  have himage (v : B →₀ ℝ) : v ∈ (⇑(sig cs x) '' C) ↔ sig cs x⁻¹ v ∈ C := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [sig, hinv] using ha
    · intro hv
      exact ⟨sig cs x⁻¹ v, hv, hback v⟩
  refine ⟨hC.1.image _, ?_, ?_, ?_⟩
  · rintro v hv
    exact (hroots v).mpr (hC.2.1 ((himage v).mp hv))
  · intro a ha b hb hab
    apply (himage b).mpr
    apply hC.2.2.1 _ ((himage a).mp ha) _ ((hroots b).mp hb)
    rwa [Glue.geometricForm_geometricRepresentation]
  · intro D hD hDn hclosed
    let E : Set (B →₀ ℝ) := (sig cs x) ⁻¹' D
    have hEC : E ⊆ C := by
      intro a ha
      have hh := (himage (sig cs x a)).mp (hD ha)
      simpa only [sig, hinv] using hh
    have hEn : E.Nonempty := by
      obtain ⟨a, ha⟩ := hDn
      refine ⟨sig cs x⁻¹ a, ?_⟩
      change sig cs x (sig cs x⁻¹ a) ∈ D
      simpa only [sig, hback] using ha
    have heq : E = C := hC.2.2.2 E hEC hEn (by
      intro a ha b hb hab
      apply hclosed (sig cs x a) ha (sig cs x b) ⟨b, hb, rfl⟩
      rwa [Glue.geometricForm_geometricRepresentation])
    apply Set.Subset.antisymm hD
    rintro a ⟨b, hb, rfl⟩
    exact (show b ∈ E from heq.symm ▸ hb)

theorem frame_conj (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    (s' : Finset (AtomOf (CPFVtx (F62.qSwap Q).B))) (fr' : FaceFrame (F62.qSwap Q) w s') :
    ∃ x : Q.G, fr'.g = x * fr.g * x⁻¹ := by
  let a : Q.G := fr.u * Q.chi.prod false
  let b : Q.G := fr'.u * (F62.qSwap Q).chi.prod false
  refine ⟨b⁻¹ * a, ?_⟩
  change b⁻¹ * w * b = (b⁻¹ * a) * (a⁻¹ * w * a) * (b⁻¹ * a)⁻¹
  group

lemma frameT_sq (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    frameT Q w s * frameT Q w s = 1 :=
  F72.Prim.prodOn_mul_self Q.cs Q.chi _ false

lemma frame_sig_sq (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    sig Q.cs (frameT Q w s) * sig Q.cs (frameT Q w s) = 1 := by
  rw [← map_mul, frameT_sq, map_one]

lemma span_kept {V : Type} [AddCommGroup V] [Module ℝ V] (t : Module.End ℝ V)
    (ht : t * t = 1) (C : Set V) (hk : ∀ x ∈ C, t x ∈ C) :
    (∀ x ∈ Submodule.span ℝ C, t x ∈ Submodule.span ℝ C) ∧
      (Submodule.span ℝ C).map t = Submodule.span ℝ C := by
  have hle : (Submodule.span ℝ C).map t ≤ Submodule.span ℝ C := by
    rw [Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span (hk x hx)
  have hkeep (x) (hx : x ∈ Submodule.span ℝ C) : t x ∈ Submodule.span ℝ C :=
    hle (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  refine ⟨hkeep, le_antisymm hle ?_⟩
  intro x hx
  refine Submodule.mem_map.mpr ⟨t x, hkeep x hx, ?_⟩
  change (t * t) x = x
  rw [ht, Module.End.one_apply]

open Classical in
theorem exact_terms (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hexact : rho Q.cs w = 2 * (frameInd Q w s fr : ℤ))
    (h40keep : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
    (h40tg : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x)
    (h40sq : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x)
    (h40e : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)))
    (h53compl : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      IsCompl fr.H ((F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H))
    (h53comp : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (htH : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
      (hz : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x),
      ∃ 𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ)),
        (∀ U, U ∈ 𝒞 ↔ ∃ C, F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C ∧ U = Submodule.span ℝ C) ∧
        iSupIndep (fun U : 𝒞 => U.1) ∧
        (⨆ U ∈ 𝒞, U) = (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H ∧
        (∀ U ∈ 𝒞, U.map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)) ∈ 𝒞) ∧
        (∀ U ∈ 𝒞, U.map (F16.CoxeterSystem.geometricRepresentation Q.cs fr.g) =
          U.map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s))))
    (h53kept : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (htH : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
      (hz : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x)
      (C : Set (Q.B →₀ ℝ)) (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
      (hk : (Submodule.span ℝ C).map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)) =
        Submodule.span ℝ C),
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) ∧
        ∀ x ∈ Submodule.span ℝ C,
          F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x ∈ Submodule.span ℝ C)
    (h52top : ∀ (g : Module.End ℝ (Q.B →₀ ℝ)) (H K : Submodule ℝ (Q.B →₀ ℝ)) (hHK : H ⊔ K = ⊤)
      (hfix : ∀ x ∈ H, (g * g) x = x),
      (Fintype.card Q.B : ℤ) - (Module.finrank ℝ (LinearMap.ker (g * g - 1)) : ℤ) ≤ (nonrealOn g K : ℤ))
    (h52sum : ∀ (t g : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1)
      (𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
      (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞)
      (h19pair : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ))
        (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
      (h19sup : ∀ (f : Module.End ℝ (Q.B →₀ ℝ)) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ)) (hd : Disjoint U1 U2)
        (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2),
      (nonrealOn g (⨆ U ∈ 𝒞, U) : ℤ) - 2 * (indOn t (⨆ U ∈ 𝒞, U) : ℤ) ≤
        ∑ U ∈ 𝒞.filter (fun U => U.map t = U), ((nonrealOn g U : ℤ) - 2 * (indOn t U : ℤ)))
    (h19pair : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ))
      (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
    (h19sup : ∀ (f : Module.End ℝ (Q.B →₀ ℝ)) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ)) (hd : Disjoint U1 U2)
      (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2)
    (h19inv : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U : Submodule ℝ (Q.B →₀ ℝ))
      (hU : ∀ x ∈ U, t x ∈ U),
      trOn t U = (Module.finrank ℝ U : ℝ) - 2 * (indOn t U : ℝ))
    (h38even : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Bf : LinearMap.BilinForm ℝ V) (hcomm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ x, x ≠ 0 → 0 < Bf x x)
      (g : Module.End ℝ V) (hg : ∀ x y, Bf (g x) (g y) = Bf x y) (U : Submodule ℝ V)
      (hU : ∀ x ∈ U, g x ∈ U),
      Even (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V)))
    (h39nr : ∀ (t g : Q.G) (U : Submodule ℝ (Q.B →₀ ℝ)) (k : ℕ)
      (ht : t * t = 1) (hUt : ∀ x ∈ U, sig Q.cs t x ∈ U) (hUg : ∀ x ∈ U, sig Q.cs g x ∈ U)
      (htr : trOn (sig Q.cs t) U ≤ 2 * (k : ℝ) + 1)
      (heven38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (Bf : LinearMap.BilinForm ℝ V) (hcomm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ x, x ≠ 0 → 0 < Bf x x)
        (g : Module.End ℝ V) (hg : ∀ x y, Bf (g x) (g y) = Bf x y) (U : Submodule ℝ V)
        (hU : ∀ x ∈ U, g x ∈ U),
        Even (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V)))
      (hinv19 : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U : Submodule ℝ (Q.B →₀ ℝ))
        (hU : ∀ x ∈ U, t x ∈ U),
        trOn t U = (Module.finrank ℝ U : ℝ) - 2 * (indOn t U : ℝ)),
      nonrealOn (sig Q.cs g) U ≤ 2 * indOn (sig Q.cs t) U + 2 * k)
    (hpath : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      (∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 1)
    (hopp : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b0 ∧
          F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0) :
    ∀ C : Set (Q.B →₀ ℝ), F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C) =
        2 * indOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) := by
  classical
  have ht := frame_sig_sq Q w s
  have htH := h40keep s hs fr
  have hz := h40tg s hs fr
  obtain ⟨𝒞, hmem, hind, hsum, htC, hgC⟩ := h53comp s fr htH hz
  have hlower := h52top (sig Q.cs fr.g) fr.H _ (h53compl s fr).sup_eq_top (by
    intro x hx
    change (sig Q.cs fr.g * sig Q.cs fr.g) x = x
    rw [← map_mul]
    exact h40sq s hs fr x hx)
  have he : Module.finrank ℝ (LinearMap.ker (sig Q.cs fr.g * sig Q.cs fr.g - 1)) = eFix Q.cs w := by
    rw [← map_mul]
    exact h40e s fr
  rw [he] at hlower
  change rho Q.cs w ≤ (nonrealOn (sig Q.cs fr.g)
    ((CoxeterMatrix.geometricForm Q.M).orthogonal fr.H) : ℤ) at hlower
  have hbound := h52sum (sig Q.cs (frameT Q w s)) (sig Q.cs fr.g) ht 𝒞 hind htC h19pair h19sup
  rw [hsum] at hbound
  change (nonrealOn (sig Q.cs fr.g) ((CoxeterMatrix.geometricForm Q.M).orthogonal fr.H) : ℤ) -
      2 * (frameInd Q w s fr : ℤ) ≤ _ at hbound
  have hterm (U) (hU : U ∈ 𝒞.filter (fun U => U.map (sig Q.cs (frameT Q w s)) = U)) :
      (nonrealOn (sig Q.cs fr.g) U : ℤ) - 2 * (indOn (sig Q.cs (frameT Q w s)) U : ℤ) ≤ 0 := by
    obtain ⟨hU, hk⟩ := Finset.mem_filter.mp hU
    obtain ⟨C, hC, rfl⟩ := (hmem U).mp hU
    obtain ⟨hkeep, hUg⟩ := h53kept s fr htH hz C hC hk
    have hUt := (span_kept _ ht C hkeep).1
    have htr : trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 1 := by
      by_cases hp : ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2
      · exact hpath s hs fr C hC hkeep hp
      · push_neg at hp
        obtain ⟨b, hb, hdeg⟩ := hp
        have hh := hopp s hs fr C hC hkeep ⟨b, hb, by omega⟩
        linarith
    have hnr := h39nr (frameT Q w s) fr.g (Submodule.span ℝ C) 0
      (frameT_sq Q w s) hUt hUg (by simpa using htr) h38even h19inv
    omega
  have hzero : (∑ U ∈ 𝒞.filter (fun U => U.map (sig Q.cs (frameT Q w s)) = U),
      ((nonrealOn (sig Q.cs fr.g) U : ℤ) - 2 * (indOn (sig Q.cs (frameT Q w s)) U : ℤ))) = 0 := by
    apply le_antisymm (Finset.sum_nonpos hterm)
    omega
  intro C hC hkeep
  have hU : Submodule.span ℝ C ∈ 𝒞.filter (fun U => U.map (sig Q.cs (frameT Q w s)) = U) :=
    Finset.mem_filter.mpr ⟨(hmem _).mpr ⟨C, hC, rfl⟩, (span_kept _ ht C hkeep).2⟩
  have hh := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hzero _ hU
  omega

open Classical in
theorem exact_zero (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hexact : rho Q.cs w = 2 * (frameInd Q w s fr : ℤ))
    (h40keep : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
    (h40tg : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x)
    (h40sq : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
      ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x)
    (h40e : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)))
    (h53compl : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
      IsCompl fr.H ((F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H))
    (h53comp : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (htH : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
      (hz : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x),
      ∃ 𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ)),
        (∀ U, U ∈ 𝒞 ↔ ∃ C, F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C ∧ U = Submodule.span ℝ C) ∧
        iSupIndep (fun U : 𝒞 => U.1) ∧
        (⨆ U ∈ 𝒞, U) = (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H ∧
        (∀ U ∈ 𝒞, U.map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)) ∈ 𝒞) ∧
        (∀ U ∈ 𝒞, U.map (F16.CoxeterSystem.geometricRepresentation Q.cs fr.g) =
          U.map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s))))
    (h53kept : ∀ (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (htH : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
      (hz : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x)
      (C : Set (Q.B →₀ ℝ)) (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
      (hk : (Submodule.span ℝ C).map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)) =
        Submodule.span ℝ C),
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) ∧
        ∀ x ∈ Submodule.span ℝ C,
          F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x ∈ Submodule.span ℝ C)
    (h52top : ∀ (g : Module.End ℝ (Q.B →₀ ℝ)) (H K : Submodule ℝ (Q.B →₀ ℝ)) (hHK : H ⊔ K = ⊤)
      (hfix : ∀ x ∈ H, (g * g) x = x),
      (Fintype.card Q.B : ℤ) - (Module.finrank ℝ (LinearMap.ker (g * g - 1)) : ℤ) ≤ (nonrealOn g K : ℤ))
    (h52sum : ∀ (t g : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1)
      (𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
      (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞)
      (h19pair : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ))
        (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
      (h19sup : ∀ (f : Module.End ℝ (Q.B →₀ ℝ)) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ)) (hd : Disjoint U1 U2)
        (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2),
      (nonrealOn g (⨆ U ∈ 𝒞, U) : ℤ) - 2 * (indOn t (⨆ U ∈ 𝒞, U) : ℤ) ≤
        ∑ U ∈ 𝒞.filter (fun U => U.map t = U), ((nonrealOn g U : ℤ) - 2 * (indOn t U : ℤ)))
    (h19pair : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ))
      (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
    (h19sup : ∀ (f : Module.End ℝ (Q.B →₀ ℝ)) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ)) (hd : Disjoint U1 U2)
      (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2)
    (h19inv : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U : Submodule ℝ (Q.B →₀ ℝ))
      (hU : ∀ x ∈ U, t x ∈ U),
      trOn t U = (Module.finrank ℝ U : ℝ) - 2 * (indOn t U : ℝ))
    (h38even : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (Bf : LinearMap.BilinForm ℝ V) (hcomm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ x, x ≠ 0 → 0 < Bf x x)
      (g : Module.End ℝ V) (hg : ∀ x y, Bf (g x) (g y) = Bf x y) (U : Submodule ℝ V)
      (hU : ∀ x ∈ U, g x ∈ U),
      Even (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V)))
    (h39nr : ∀ (t g : Q.G) (U : Submodule ℝ (Q.B →₀ ℝ)) (k : ℕ)
      (ht : t * t = 1) (hUt : ∀ x ∈ U, sig Q.cs t x ∈ U) (hUg : ∀ x ∈ U, sig Q.cs g x ∈ U)
      (htr : trOn (sig Q.cs t) U ≤ 2 * (k : ℝ) + 1)
      (heven38 : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
        (Bf : LinearMap.BilinForm ℝ V) (hcomm : ∀ x y, Bf x y = Bf y x) (hpos : ∀ x, x ≠ 0 → 0 < Bf x x)
        (g : Module.End ℝ V) (hg : ∀ x y, Bf (g x) (g y) = Bf x y) (U : Submodule ℝ V)
        (hU : ∀ x ∈ U, g x ∈ U),
        Even (Module.finrank ℝ U - Module.finrank ℝ (LinearMap.ker (g * g - 1) ⊓ U : Submodule ℝ V)))
      (hinv19 : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U : Submodule ℝ (Q.B →₀ ℝ))
        (hU : ∀ x ∈ U, t x ∈ U),
        trOn t U = (Module.finrank ℝ U : ℝ) - 2 * (indOn t U : ℝ)),
      nonrealOn (sig Q.cs g) U ≤ 2 * indOn (sig Q.cs t) U + 2 * k)
    (hpath : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      (∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 1)
    (hopp : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b0 ∧
          F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0)
    (h55int : ∀ (g : Q.G) (H : Submodule ℝ (Q.B →₀ ℝ)) (hsq : ∀ x ∈ H, sig Q.cs (g * g) x = x)
      (C0 : Set (Q.B →₀ ℝ)) (hC0 : F73.IsRootComponent Q.cs (F73.fixer Q.cs H) C0)
      (hUg : ∀ x ∈ Submodule.span ℝ C0, sig Q.cs g x ∈ Submodule.span ℝ C0)
      (hfull : nonrealOn (sig Q.cs g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0)),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs (LinearMap.ker (sig Q.cs (g * g) - 1))) C0) :
    ∀ C : Set (Q.B →₀ ℝ), F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0 →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) = 0 ∧
      (∀ x ∈ Submodule.span ℝ C, sig Q.cs fr.g x ∈ Submodule.span ℝ C) ∧
      nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C) = Module.finrank ℝ (Submodule.span ℝ C) ∧
      F73.IsRootComponent Q.cs
        (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1))) C := by
  intro C hC hkeep htr
  have hbal := exact_terms Q w s hs fr hexact h40keep h40tg h40sq h40e h53compl
    h53comp h53kept h52top h52sum h19pair h19sup h19inv h38even h39nr hpath hopp C hC hkeep
  have ht := frame_sig_sq Q w s
  obtain ⟨hUt, hk⟩ := span_kept (sig Q.cs (frameT Q w s)) ht C hkeep
  have hUg := (h53kept s fr (h40keep s hs fr) (h40tg s hs fr) C hC hk).2
  have htrace := h19inv (sig Q.cs (frameT Q w s)) ht (Submodule.span ℝ C) hUt
  have hnrle : nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C) ≤
      Module.finrank ℝ (Submodule.span ℝ C) := Nat.sub_le _ _
  have hindle : (2 : ℝ) * (indOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) : ℝ) ≤
      (Module.finrank ℝ (Submodule.span ℝ C) : ℝ) := by
    rw [hbal] at hnrle
    exact_mod_cast hnrle
  have htr0 : trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) = 0 := by linarith
  have hdim : Module.finrank ℝ (Submodule.span ℝ C) =
      2 * indOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) := by
    have hh : (Module.finrank ℝ (Submodule.span ℝ C) : ℝ) =
        2 * (indOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) : ℝ) := by linarith
    exact_mod_cast hh
  have hfull := hbal.trans hdim.symm
  exact ⟨htr0, hUg, hfull, h55int fr.g fr.H (h40sq s hs fr) C hC hUg hfull⟩

end Core

end HXT56
