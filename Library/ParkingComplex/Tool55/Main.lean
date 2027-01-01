/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step72.Basic
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.MainOpt
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The component that causes equality in the bound for a face frame

HAND PROOF. `nonreal_perp`: let g keep a space U on which g^2 - 1 has no kernel. Then U is orthogonal to the fixed space of g^2. On U the map g^2 - 1
is injective, so it is surjective. Write x = g^2 u - u with u in U. For y fixed by g^2, B(g^2 u, y) = B(g^2 u, g^2 y) = B(u, y), so B(x, y) = 0.
`intrinsic_comp`: let g^2 be the identity on H, let C0 be a root component of the stabiliser of H, and let g keep its span with full nonreal
dimension. Then C0 is also a root component of the stabiliser of the fixed space of g^2. This fixed space contains H, and C0 is orthogonal to it by
`nonreal_perp`, so C0 consists of roots of the smaller stabiliser, and a component of the larger one that lies in the smaller one is a component
there.
`sat_component`: assume that a face frame has equality, rho(w) = 2 index + 2. Then the stabiliser of the frame space has a component C0 that t keeps,
whose diagram has a branch vertex, on whose span t has the trace 2, and whose span g keeps with full nonreal dimension. By `intrinsic_comp` C0 is a
component of the stabiliser of the fixed space of g^2.
For the proof, the sum over the kept components of (nonreal dimension minus 2 index) is at least 2. A kept component contributes at most 0 if its
diagram is a path, and at most 2 if it has a branch vertex; at most one component has a branch vertex. So this component exists and contributes
exactly 2. Its nonreal dimension is 2 index + 2, which is at most the dimension of its span. The trace is the dimension minus 2 index and is at most
2. So both are equalities.

FIDELITY. This is a support file. It states no printed result of the paper. The facts on the frame, on the components, on the traces and the orbit sum
are explicit hypotheses.
-/

namespace HXT55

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

/-- (1) A FULLY NONREAL `g`-INVARIANT SUBSPACE IS ORTHOGONAL TO `ker (σ(g g) - 1)`. -/
theorem nonreal_perp {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (g : W) (U : Submodule ℝ (B →₀ ℝ))
    (hUg : ∀ x ∈ U, sig cs g x ∈ U) (hfull : nonrealOn (sig cs g) U = Module.finrank ℝ U) :
    ∀ x ∈ U, ∀ y ∈ LinearMap.ker (sig cs (g * g) - 1), F16.CoxeterMatrix.geometricForm M x y = 0 := by
  intro x hx y hy
  let gσ : Module.End ℝ (B →₀ ℝ) := sig cs g
  have hmul : gσ * gσ = sig cs (g * g) := by
    refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply]
    simpa [gσ, sig] using (F16.Glue.geometricRepresentation_mul_apply cs g g v).symm
  have hDU : ∀ z ∈ U, (sig cs (g * g) - 1) z ∈ U := by
    intro z hz
    have hz1 : sig cs g z ∈ U := hUg z hz
    have hz2 : sig cs g (sig cs g z) ∈ U := hUg _ hz1
    have hgg : sig cs (g * g) z = sig cs g (sig cs g z) := by
      simpa [sig] using F16.Glue.geometricRepresentation_mul_apply cs g g z
    have : (sig cs (g * g) - 1) z = sig cs g (sig cs g z) - z := by
      simp [LinearMap.sub_apply, Module.End.one_apply, hgg]
    rw [this]
    exact Submodule.sub_mem U hz2 hz
  have hker0 : Module.finrank ℝ
      (LinearMap.ker (sig cs (g * g) - 1) ⊓ U : Submodule ℝ (B →₀ ℝ)) = 0 := by
    set a : ℕ := Module.finrank ℝ U
    set b : ℕ := Module.finrank ℝ
      (LinearMap.ker (gσ * gσ - 1) ⊓ U : Submodule ℝ (B →₀ ℝ))
    have hle : b ≤ a := by
      simpa [a, b] using
        (Submodule.finrank_mono (inf_le_right :
          (LinearMap.ker (gσ * gσ - 1) ⊓ U : Submodule ℝ (B →₀ ℝ)) ≤ U))
    have hsub : a - b = a := by
      simpa [a, b, nonrealOn, gσ] using hfull
    have hsum : a + b = a := by
      calc a + b = (a - b) + b := by conv_lhs => rw [← hsub]
        _ = a := Nat.sub_add_cancel hle
    have hb0 : b = 0 := by
      apply Nat.add_left_cancel (n := a) (m := b) (k := 0)
      simpa [Nat.add_zero] using hsum
    simpa [hmul, b] using hb0
  have hbot : (LinearMap.ker (sig cs (g * g) - 1) ⊓ U : Submodule ℝ (B →₀ ℝ)) = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  let D : U →ₗ[ℝ] U := (sig cs (g * g) - 1).restrict hDU
  have hinj : Function.Injective D := by
    change Function.Injective ((sig cs (g * g) - 1).restrict hDU)
    rw [LinearMap.injective_restrict_iff, disjoint_iff]
    simpa [inf_comm] using hbot
  have hsurj : Function.Surjective (⇑D) := by
    exact @LinearMap.surjective_of_injective ℝ (↥U) _ _ _
      (@FiniteDimensional.finiteDimensional_submodule ℝ (B →₀ ℝ) _ _ _ (by infer_instance) U)
      D hinj
  obtain ⟨u, hu⟩ := hsurj ⟨x, hx⟩
  have hxD : (sig cs (g * g) - 1) u.1 = x := by
    have := congrArg (fun t : U => (t : B →₀ ℝ)) hu
    simpa [D, LinearMap.restrict_apply] using this
  have hyfix : sig cs (g * g) y = y := by
    have hy0 : (sig cs (g * g) - 1) y = 0 := (LinearMap.mem_ker).mp hy
    rw [LinearMap.sub_apply, Module.End.one_apply] at hy0
    exact sub_eq_zero.mp hy0
  let Bf := F16.CoxeterMatrix.geometricForm M
  have hxeq : x = sig cs (g * g) u.1 - u.1 := by
    have : (sig cs (g * g) - 1) u.1 = sig cs (g * g) u.1 - u.1 := by
      simp only [LinearMap.sub_apply, Module.End.one_apply]
    rw [← this, hxD]
  have hpres := F16.Glue.geometricForm_geometricRepresentation cs (g * g) u.1 y
  have hBy : Bf (sig cs (g * g) u.1) y = Bf u.1 y := by
    simpa only [Bf, sig, hyfix] using hpres
  have hsub : Bf (sig cs (g * g) u.1 - u.1) y = Bf (sig cs (g * g) u.1) y - Bf u.1 y := by
    rw [map_sub, LinearMap.sub_apply]
  have : Bf x y = 0 := by
    rw [hxeq, hsub, hBy, sub_self]
  simpa [Bf] using this

/-- (2) N50 INTRINSIC (N20 use): a fully nonreal root component of `fixer H` kept by `g`, with `g g` fixing `H`, is
a root component of `fixer (ker (σ(g g) - 1))`. -/
theorem intrinsic_comp {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (g : W) (H : Submodule ℝ (B →₀ ℝ)) (hsq : ∀ x ∈ H, sig cs (g * g) x = x)
    (C0 : Set (B →₀ ℝ)) (hC0 : F73.IsRootComponent cs (F73.fixer cs H) C0)
    (hUg : ∀ x ∈ Submodule.span ℝ C0, sig cs g x ∈ Submodule.span ℝ C0)
    (hfull : nonrealOn (sig cs g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0)) :
    F73.IsRootComponent cs (F73.fixer cs (LinearMap.ker (sig cs (g * g) - 1))) C0 := by
  let E : Submodule ℝ (B →₀ ℝ) := LinearMap.ker (sig cs (g * g) - 1)
  have hHE : H ≤ E := by
    intro z hz
    show (sig cs (g * g) - 1) z = 0
    have : (sig cs (g * g) - 1) z = sig cs (g * g) z - z := by
      simp only [LinearMap.sub_apply, Module.End.one_apply]
    rw [this, hsq z hz, sub_self]
  have hCE : ∀ b ∈ C0, ∀ y ∈ E, F16.CoxeterMatrix.geometricForm M b y = 0 := by
    intro b hb y hy
    exact nonreal_perp cs g (Submodule.span ℝ C0) hUg hfull b (Submodule.subset_span hb) y hy
  exact F73.component_of_nested_fixer cs H E hHE C0 hC0 hCE

lemma noncomm_sq {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (T : Finset B)
    (comm : (T : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    T.noncommProd cs.simple comm * T.noncommProd cs.simple comm = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, one_mul]
  | insert a S ha ih =>
    have comm' : (S : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      comm.mono (Finset.coe_subset.mpr (Finset.subset_insert a S))
    have hc : Commute (cs.simple a) (S.noncommProd cs.simple comm') :=
      Finset.noncommProd_commute S cs.simple comm' (cs.simple a) (fun k hk =>
        comm (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hk)) (fun h => ha (h ▸ hk)))
    rw [Finset.noncommProd_insert_of_notMem S a cs.simple comm ha]
    change cs.simple a * S.noncommProd cs.simple comm' *
      (cs.simple a * S.noncommProd cs.simple comm') = 1
    rw [hc.symm.mul_mul_mul_comm, cs.simple_mul_simple_self, ih comm', one_mul]

lemma frameT_mul_self (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    frameT Q w s * frameT Q w s = 1 := by
  simpa [frameT, F72.prodOn] using
    noncomm_sq Q.cs ((Finset.univ \ aNodes Q w s).filter (fun i => Q.chi.colour i = false))
      (fun i hi j hj _ => Q.chi.comm i j
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

lemma frameT_end_sq (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) :
    sig Q.cs (frameT Q w s) * sig Q.cs (frameT Q w s) = 1 := by
  refine LinearMap.ext fun v => ?_
  simp only [Module.End.mul_apply, Module.End.one_apply]
  have hmul :=
    (F16.Glue.geometricRepresentation_mul_apply Q.cs (frameT Q w s) (frameT Q w s) v).symm
  rw [frameT_mul_self Q w s] at hmul
  rw [hmul]
  simpa [sig] using F16.Glue.geometricRepresentation_one_apply Q.cs v

open Classical in
/-- (3) N50 SATURATION: a framed face with `ρ = 2 frameInd + 2` has a kept, fully nonreal, intrinsic tripod
component of trace `2`. -/
theorem sat_component (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (hs : s ∈ Kfw Q.cs Q.chi Refl.S w) (fr : FaceFrame Q w s)
    (hsat : rho Q.cs w = 2 * (frameInd Q w s fr : ℤ) + 2)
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
    (htrip : ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 2) :
    ∃ C0 : Set (Q.B →₀ ℝ), F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C0 ∧
      (∀ β ∈ C0, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C0) ∧
      (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0 ∧ c ≠ b0 ∧
          F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) ∧
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C0) = 2 ∧
      (∀ x ∈ Submodule.span ℝ C0, sig Q.cs fr.g x ∈ Submodule.span ℝ C0) ∧
      nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0) ∧
      F73.IsRootComponent Q.cs
        (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1))) C0 := by
  let tG : Q.G := frameT Q w s
  let tσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs tG
  let gσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs fr.g
  let K : Submodule ℝ (Q.B →₀ ℝ) := (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H
  have htmul : tσ * tσ = 1 := by simpa [tσ, tG] using frameT_end_sq Q w s
  have hmul : gσ * gσ = sig Q.cs (fr.g * fr.g) := by
    refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply, gσ]
    simpa [sig] using (F16.Glue.geometricRepresentation_mul_apply Q.cs fr.g fr.g v).symm
  have hfix : ∀ x ∈ fr.H, (gσ * gσ) x = x := by
    intro x hx
    rw [hmul]
    simpa [sig] using h40sq s hs fr x hx
  have hker : Module.finrank ℝ (LinearMap.ker (gσ * gσ - 1)) =
      Module.finrank ℝ (LinearMap.ker (sig Q.cs (w * w) - 1)) := by
    rw [hmul]
    simpa [sig] using h40e s fr
  have htop := h52top gσ fr.H K (h53compl s fr).sup_eq_top hfix
  have hrho : rho Q.cs w ≤ (nonrealOn gσ K : ℤ) := by
    have hrho0 : rho Q.cs w =
        (Fintype.card Q.B : ℤ) - (Module.finrank ℝ (LinearMap.ker (gσ * gσ - 1)) : ℤ) := by
      simp only [rho, eFix]
      congr 1
      exact congrArg Nat.cast hker.symm
    rw [hrho0]
    simpa [gσ, K] using htop
  obtain ⟨𝒞, hmem, hind, hsup, htperm, -⟩ :=
    h53comp s fr (h40keep s hs fr) (h40tg s hs fr)
  have htC : ∀ U ∈ 𝒞, U.map tσ ∈ 𝒞 := by
    intro U hU
    simpa [tσ, tG, sig] using htperm U hU
  have hge : 2 ≤ (nonrealOn gσ K : ℤ) - 2 * (indOn tσ K : ℤ) := by
    have heq : frameInd Q w s fr = indOn tσ K := by
      simp [frameInd, indOn, tσ, tG, sig, K]
    have hsat' : rho Q.cs w = 2 * (indOn tσ K : ℤ) + 2 := by simpa [heq] using hsat
    linarith
  let isTrip : Submodule ℝ (Q.B →₀ ℝ) → Prop := fun U =>
    ∃ C, F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C ∧ U = Submodule.span ℝ C ∧
      ∃ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard
  let k : Submodule ℝ (Q.B →₀ ℝ) → ℕ := fun U => if isTrip U then 1 else 0
  let kept := 𝒞.filter (fun U => U.map tσ = U)
  let term : Submodule ℝ (Q.B →₀ ℝ) → ℤ :=
    fun U => (nonrealOn gσ U : ℤ) - 2 * (indOn tσ U : ℤ)
  have hnbr {C : Set (Q.B →₀ ℝ)} (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
      {b : Q.B →₀ ℝ} (hbC : b ∈ C) :
      {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard =
      {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard := by
    apply congrArg Set.ncard
    ext c
    constructor
    · intro hc
      exact ⟨hc.1.1, hc.2.1, hc.2.2⟩
    · intro hc
      refine ⟨⟨hc.1, ?_⟩, hc.2.1, hc.2.2⟩
      have hroot : c ∈ F73.rootsIn Q.cs (F73.fixer Q.cs fr.H) :=
        ((F73.RootApi.mem_canonSimple_iff Q.cs (F73.fixer Q.cs fr.H) c).mp hc.1).1
      exact hC.2.2.1 b hbC c hroot hc.2.2
  have hone : ∀ U1 U2, U1 ∈ 𝒞 → U2 ∈ 𝒞 → isTrip U1 → isTrip U2 → U1 = U2 := by
    intro U1 U2 hU1 hU2 ht1 ht2
    rcases ht1 with ⟨C1, hC1, hspan1, b1, hb1, hn1⟩
    rcases ht2 with ⟨C2, hC2, hspan2, b2, hb2, hn2⟩
    have h3a : 3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∧ c ≠ b1 ∧
        F16.CoxeterMatrix.geometricForm Q.M b1 c ≠ 0}.ncard := by
      rw [← hnbr hC1 hb1.2]; exact hn1
    have h3b : 3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∧ c ≠ b2 ∧
        F16.CoxeterMatrix.geometricForm Q.M b2 c ≠ 0}.ncard := by
      rw [← hnbr hC2 hb2.2]; exact hn2
    have hb12 : b1 = b2 :=
      F73.para_one_branch Q.cs Q.irr fr.H b1 b2 hb1.1 hb2.1 h3a h3b
    have hCeq : C1 = C2 := by
      by_contra hne
      have hb2mem : b1 ∈ C2 := by simpa [hb12] using hb2.2
      have horth := F73.rootComponent_orth Q.cs (F73.fixer Q.cs fr.H) C1 C2 hC1 hC2 hne b1 b1
        hb1.2 hb2mem
      have hbroot : b1 ∈ F16.roots Q.cs :=
        ((F73.RootApi.mem_rootsIn_iff Q.cs (F73.fixer Q.cs fr.H) b1).mp
          ((F73.RootApi.mem_canonSimple_iff Q.cs (F73.fixer Q.cs fr.H) b1).mp hb1.1).1).1
      have hself := F73.RootApi.form_root_self Q.cs hbroot
      have : (0 : ℝ) = 1 := by rw [← horth, hself]
      norm_num at this
    simp [hspan1, hspan2, hCeq]
  have hcard : (kept.filter (fun U => isTrip U)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro U1 h1 U2 h2
    have hU1c : U1 ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ h1)).1
    have hU2c : U2 ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ h2)).1
    exact hone U1 U2 hU1c hU2c (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hkcard : ∑ U ∈ kept, k U = (kept.filter (fun U => isTrip U)).card := by
    have hpos : ∀ U ∈ kept, k U ≠ 0 → isTrip U := by
      intro U _ hne
      by_contra hnot
      have : k U = 0 := by simp [k, hnot]
      exact hne this
    have heq : ∑ U ∈ kept.filter (fun U => isTrip U), k U = ∑ U ∈ kept, k U :=
      Finset.sum_filter_of_ne hpos
    have hconst : ∑ U ∈ kept.filter (fun U => isTrip U), k U =
        (kept.filter (fun U => isTrip U)).card := by
      have honev : ∀ U ∈ kept.filter (fun U => isTrip U), k U = 1 := by
        intro U hU
        simp [k, (Finset.mem_filter.mp hU).2]
      rw [Finset.sum_congr rfl honev, Finset.sum_const, smul_eq_mul, mul_one]
    exact heq.symm.trans hconst
  have hterm_le : ∀ U ∈ 𝒞, U.map tσ = U → term U ≤ 2 * (k U : ℤ) := by
    intro U hU hkeep
    obtain ⟨C, hC, hUC⟩ := (hmem U).mp hU
    have hkmap : (Submodule.span ℝ C).map tσ = Submodule.span ℝ C := by simpa [hUC] using hkeep
    have hkept := h53kept s fr (h40keep s hs fr) (h40tg s hs fr) C hC
      (by simpa [sig, tσ, tG] using hkmap)
    have hUg : ∀ x ∈ Submodule.span ℝ C, gσ x ∈ Submodule.span ℝ C := by
      simpa [gσ, sig] using hkept.2
    have hUt : ∀ x ∈ Submodule.span ℝ C, tσ x ∈ Submodule.span ℝ C := by
      intro x hx
      have hx' : tσ x ∈ (Submodule.span ℝ C).map tσ := Submodule.mem_map_of_mem hx
      simpa [hkmap] using hx'
    have htr : trOn tσ (Submodule.span ℝ C) ≤ 2 * (k U : ℝ) + 1 := by
      by_cases histrip : isTrip U
      · have hle2 := htrip s hs fr C hC (by simpa [sig, tG] using hkept.1)
        have hle2' : trOn tσ (Submodule.span ℝ C) ≤ 2 := by simpa [tσ, tG] using hle2
        have hk1 : (k U : ℝ) = 1 := by simp [k, histrip]
        calc trOn tσ (Submodule.span ℝ C) ≤ 2 := hle2'
          _ ≤ 2 * (k U : ℝ) + 1 := by rw [hk1]; linarith
      · have hdeg : ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
            {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
              F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2 := by
          intro b hb
          by_contra hgt
          have h3 : 3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
              F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard := by omega
          exact histrip ⟨C, hC, hUC, b, hb, h3⟩
        have hle1 := hpath s hs fr C hC (by simpa [sig, tG] using hkept.1) hdeg
        have hle1' : trOn tσ (Submodule.span ℝ C) ≤ 1 := by simpa [tσ, tG] using hle1
        have hk0 : (k U : ℝ) = 0 := by simp [k, histrip]
        calc trOn tσ (Submodule.span ℝ C) ≤ 1 := hle1'
          _ ≤ 2 * (k U : ℝ) + 1 := by rw [hk0]; linarith
    have hnr := h39nr tG fr.g (Submodule.span ℝ C) (k U) (frameT_mul_self Q w s)
      (by simpa [tσ, tG] using hUt) (by simpa [gσ] using hUg) (by simpa [tσ, tG] using htr)
      h38even h19inv
    have hnrU : nonrealOn gσ U ≤ 2 * indOn tσ U + 2 * k U := by
      simpa [hUC, tσ, gσ] using hnr
    have hZ : (nonrealOn gσ U : ℤ) ≤ 2 * (indOn tσ U : ℤ) + 2 * (k U : ℤ) := by
      exact_mod_cast hnrU
    have hdiff : (nonrealOn gσ U : ℤ) - 2 * (indOn tσ U : ℤ) ≤ 2 * (k U : ℤ) := by
      linarith
    simpa [term] using hdiff
  have hsum_ge : 2 ≤ ∑ U ∈ kept, term U := by
    have hdiff := h52sum tσ gσ htmul 𝒞 hind htC h19pair h19sup
    have hdiff' : (nonrealOn gσ K : ℤ) - 2 * (indOn tσ K : ℤ) ≤ ∑ U ∈ kept, term U := by
      simpa [hsup, K, kept, term] using hdiff
    linarith
  have hsum_le : ∑ U ∈ kept, term U ≤ 2 * ((∑ U ∈ kept, k U : ℕ) : ℤ) := by
    calc ∑ U ∈ kept, term U ≤ ∑ U ∈ kept, 2 * (k U : ℤ) :=
          Finset.sum_le_sum fun U hU => hterm_le U (Finset.mem_filter.mp hU).1 (Finset.mem_filter.mp hU).2
      _ = 2 * ∑ U ∈ kept, (k U : ℤ) := by rw [Finset.mul_sum]
      _ = 2 * ((∑ U ∈ kept, k U : ℕ) : ℤ) := by simp [Nat.cast_sum]
  have hkone : ∑ U ∈ kept, k U = 1 := by
    have hkle : ∑ U ∈ kept, k U ≤ 1 := by simpa [hkcard] using hcard
    have hsumk : (2 : ℤ) ≤ 2 * ((∑ U ∈ kept, k U : ℕ) : ℤ) := by linarith
    have honeN : (1 : ℤ) ≤ ((∑ U ∈ kept, k U : ℕ) : ℤ) := by linarith
    have hge1 : 1 ≤ ∑ U ∈ kept, k U := by exact_mod_cast honeN
    omega
  have hsum_eq : ∑ U ∈ kept, term U = 2 := by
    have hle2 : ∑ U ∈ kept, term U ≤ 2 := by simpa [hkone] using hsum_le
    linarith
  have hcard1 : (kept.filter (fun U => isTrip U)).card = 1 := by simpa [hkcard] using hkone
  obtain ⟨U0, hsing⟩ := Finset.card_eq_one.mp hcard1
  have hU0filt : U0 ∈ kept.filter (fun U => isTrip U) := by simp [hsing]
  have hU0kept : U0 ∈ kept := (Finset.mem_filter.mp hU0filt).1
  have hU0trip : isTrip U0 := (Finset.mem_filter.mp hU0filt).2
  have hU0c : U0 ∈ 𝒞 := (Finset.mem_filter.mp hU0kept).1
  have hU0map : U0.map tσ = U0 := (Finset.mem_filter.mp hU0kept).2
  have hnonpos : ∑ U ∈ kept.filter (fun U => ¬ isTrip U), term U ≤ 0 := by
    calc ∑ U ∈ kept.filter (fun U => ¬ isTrip U), term U
        ≤ ∑ U ∈ kept.filter (fun U => ¬ isTrip U), (0 : ℤ) := by
          apply Finset.sum_le_sum
          intro U hU
          have hnot : ¬ isTrip U := (Finset.mem_filter.mp hU).2
          have hUk : U ∈ kept := (Finset.mem_filter.mp hU).1
          have hk0 : k U = 0 := by simp [k, hnot]
          have hle := hterm_le U (Finset.mem_filter.mp hUk).1 (Finset.mem_filter.mp hUk).2
          simpa [hk0] using hle
      _ = 0 := by simp
  have hsplit : ∑ U ∈ kept, term U =
      ∑ U ∈ kept.filter (fun U => isTrip U), term U +
        ∑ U ∈ kept.filter (fun U => ¬ isTrip U), term U := by
    have hleft : ∑ U ∈ kept.filter (fun U => isTrip U), term U =
        ∑ U ∈ kept, (if isTrip U then term U else 0) :=
      Finset.sum_filter (s := kept) (fun U => isTrip U) term
    have hright : ∑ U ∈ kept.filter (fun U => ¬ isTrip U), term U =
        ∑ U ∈ kept, (if ¬ isTrip U then term U else 0) :=
      Finset.sum_filter (s := kept) (fun U => ¬ isTrip U) term
    have hpoint : ∀ U ∈ kept, term U =
        (if isTrip U then term U else 0) + (if ¬ isTrip U then term U else 0) := by
      intro U _
      by_cases h : isTrip U <;> simp [h]
    calc ∑ U ∈ kept, term U
        = ∑ U ∈ kept, ((if isTrip U then term U else 0) + (if ¬ isTrip U then term U else 0)) := by
          exact Finset.sum_congr rfl hpoint
      _ = ∑ U ∈ kept, (if isTrip U then term U else 0) +
            ∑ U ∈ kept, (if ¬ isTrip U then term U else 0) := Finset.sum_add_distrib
      _ = ∑ U ∈ kept.filter (fun U => isTrip U), term U +
            ∑ U ∈ kept.filter (fun U => ¬ isTrip U), term U := by rw [← hleft, ← hright]
  have hU0term : term U0 = 2 := by
    have hsingle : ∑ U ∈ kept.filter (fun U => isTrip U), term U = term U0 := by
      simp [hsing, Finset.sum_singleton]
    have hk1 : (k U0 : ℤ) = 1 := by simp [k, hU0trip]
    have hle2 : term U0 ≤ 2 := by simpa [hk1] using hterm_le U0 hU0c hU0map
    have hge2 : 2 ≤ term U0 := by
      have hrest : term U0 + ∑ U ∈ kept.filter (fun U => ¬ isTrip U), term U = 2 := by
        simpa [hsplit, hsingle] using hsum_eq
      linarith
    linarith
  rcases hU0trip with ⟨C0, hC0, hUC0, b0, hb0, hdeg0⟩
  have hkmap : (Submodule.span ℝ C0).map tσ = Submodule.span ℝ C0 := by simpa [hUC0] using hU0map
  have hkept := h53kept s fr (h40keep s hs fr) (h40tg s hs fr) C0 hC0
    (by simpa [sig, tσ, tG] using hkmap)
  have hUg : ∀ x ∈ Submodule.span ℝ C0, gσ x ∈ Submodule.span ℝ C0 := by
    simpa [gσ, sig] using hkept.2
  have hUt : ∀ x ∈ Submodule.span ℝ C0, tσ x ∈ Submodule.span ℝ C0 := by
    intro x hx
    have hx' : tσ x ∈ (Submodule.span ℝ C0).map tσ := Submodule.mem_map_of_mem hx
    simpa [hkmap] using hx'
  have hinv := h19inv tσ htmul (Submodule.span ℝ C0) hUt
  have hle2 := htrip s hs fr C0 hC0 (by simpa [sig, tG] using hkept.1)
  have htrle : trOn tσ (Submodule.span ℝ C0) ≤ 2 := by simpa [tσ, tG] using hle2
  have htermC : (nonrealOn gσ (Submodule.span ℝ C0) : ℤ) -
      2 * (indOn tσ (Submodule.span ℝ C0) : ℤ) = 2 := by simpa [term, hUC0] using hU0term
  have hnle : nonrealOn gσ (Submodule.span ℝ C0) ≤ Module.finrank ℝ (Submodule.span ℝ C0) := by
    simpa [nonrealOn] using
      Nat.sub_le (Module.finrank ℝ (Submodule.span ℝ C0))
        (Module.finrank ℝ (LinearMap.ker (gσ * gσ - 1) ⊓ Submodule.span ℝ C0 :
          Submodule ℝ (Q.B →₀ ℝ)))
  have htrge : 2 ≤ trOn tσ (Submodule.span ℝ C0) := by
    have hinv' : trOn tσ (Submodule.span ℝ C0) =
        (Module.finrank ℝ (Submodule.span ℝ C0) : ℝ) -
          2 * (indOn tσ (Submodule.span ℝ C0) : ℝ) := hinv
    have hcast : (nonrealOn gσ (Submodule.span ℝ C0) : ℝ) -
        2 * (indOn tσ (Submodule.span ℝ C0) : ℝ) = 2 := by exact_mod_cast htermC
    have hleR : (nonrealOn gσ (Submodule.span ℝ C0) : ℝ) ≤
        (Module.finrank ℝ (Submodule.span ℝ C0) : ℝ) := by exact_mod_cast hnle
    linarith
  have htr2 : trOn tσ (Submodule.span ℝ C0) = 2 := le_antisymm htrle htrge
  have hfull : nonrealOn gσ (Submodule.span ℝ C0) =
      Module.finrank ℝ (Submodule.span ℝ C0) := by
    have hinv' : (Module.finrank ℝ (Submodule.span ℝ C0) : ℝ) -
        2 * (indOn tσ (Submodule.span ℝ C0) : ℝ) = 2 := by
      simpa [htr2] using hinv.symm
    have hcast : (nonrealOn gσ (Submodule.span ℝ C0) : ℝ) -
        2 * (indOn tσ (Submodule.span ℝ C0) : ℝ) = 2 := by exact_mod_cast htermC
    have : (nonrealOn gσ (Submodule.span ℝ C0) : ℝ) =
        (Module.finrank ℝ (Submodule.span ℝ C0) : ℝ) := by linarith
    exact_mod_cast this
  have hintr := intrinsic_comp Q.cs fr.g fr.H (by simpa [sig] using h40sq s hs fr) C0 hC0
    (by simpa [gσ, sig] using hUg) (by simpa [gσ] using hfull)
  refine ⟨C0, hC0, ?_, ⟨b0, hb0, hdeg0⟩, ?_, ?_, ?_, hintr⟩
  · simpa [sig, tG] using hkept.1
  · simpa [tσ, tG] using htr2
  · simpa [gσ, sig] using hUg
  · simpa [gσ] using hfull

end Core

end HXT55
