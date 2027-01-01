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
# The bound for a face frame by the traces on the root components

HAND PROOF. Let s be a face of K(S, w) with a frame, H the frame space, K its orthogonal complement, t the white product and g the conjugate of w. Let
rho(w) be the rank minus the dimension of the fixed space of w^2. The frame index is the dimension of the (-1)-space of t on K.
`face_rho_le`: rho(w) is at most the nonreal dimension of g on K, because g^2 is the identity on H and the fixed spaces of g^2 and w^2 have equal
dimensions.
`frame_gd2`: rho(w) <= 2 index + 2. The space K is the direct sum of the spans of the root components of the stabiliser of H, and t permutes them. For
a component that t keeps, the trace of t on its span is at most 1 if its diagram is a path, and at most 2 if it has a branch vertex (hypotheses). So
its nonreal dimension is at most 2 index in the first case and at most 2 index + 2 in the second. At most one component has a branch vertex, since a
parabolic subgroup of an irreducible group has at most one branch vertex, and different components are orthogonal. The orbit bound with the total 1
gives the result.
`frame_exact`: if the trace is at most 0 on each kept component with a branch vertex, then no component contributes the extra 2, and the same argument
with the total 0 gives rho(w) <= 2 index.

FIDELITY. This is a support file. It states no printed result of the paper. The facts on the frame, on the components, on the traces and the orbit
bound are explicit hypotheses.
-/

namespace HXT54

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

def FrameGD2 (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    rho Q.cs w ≤ 2 * (frameInd Q w s fr : ℤ) + 2

end Frame

section Core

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

/-- (1) THE FACE CARRIES `ρ` ON `H^⊥`: `ρ ≤ nonreal(g | H^⊥)`. -/
theorem face_rho_le (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
    (hsq : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) x = x)
    (he : Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1)) =
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)))
    (hcompl : IsCompl fr.H ((F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H))
    (h52top : ∀ (g : Module.End ℝ (Q.B →₀ ℝ)) (H K : Submodule ℝ (Q.B →₀ ℝ)) (hHK : H ⊔ K = ⊤)
      (hfix : ∀ x ∈ H, (g * g) x = x),
      (Fintype.card Q.B : ℤ) - (Module.finrank ℝ (LinearMap.ker (g * g - 1)) : ℤ) ≤ (nonrealOn g K : ℤ)) :
    rho Q.cs w ≤ (nonrealOn (sig Q.cs fr.g) ((F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H) : ℤ) := by
  let gσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs fr.g
  let K : Submodule ℝ (Q.B →₀ ℝ) := (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H
  have hmul : gσ * gσ = sig Q.cs (fr.g * fr.g) := by
    refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply, gσ]
    simpa [sig] using
      (F16.Glue.geometricRepresentation_mul_apply Q.cs fr.g fr.g v).symm
  have hfix : ∀ x ∈ fr.H, (gσ * gσ) x = x := by
    intro x hx
    rw [hmul]
    simpa [sig] using hsq x hx
  have hker : Module.finrank ℝ (LinearMap.ker (gσ * gσ - 1)) =
      Module.finrank ℝ (LinearMap.ker (sig Q.cs (w * w) - 1)) := by
    rw [hmul]
    simpa [sig] using he
  have htop := h52top gσ fr.H K hcompl.sup_eq_top hfix
  have hrho : rho Q.cs w =
      (Fintype.card Q.B : ℤ) - (Module.finrank ℝ (LinearMap.ker (gσ * gσ - 1)) : ℤ) := by
    simp only [rho, eFix]
    congr 1
    exact congrArg Nat.cast hker.symm
  rw [hrho]
  simpa [gσ, K] using htop

open Classical in
theorem frame_gd2 (Q : CoxFactor) (w : Q.G)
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
    (h52bound : ∀ (t g : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1)
      (𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
      (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞) (k : Submodule ℝ (Q.B →₀ ℝ) → ℕ) (m : ℕ)
      (hk : ∀ U ∈ 𝒞, U.map t = U → nonrealOn g U ≤ 2 * indOn t U + 2 * k U)
      (hm : ∑ U ∈ 𝒞.filter (fun U => U.map t = U), k U ≤ m)
      (h19pair : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ))
        (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
      (h19sup : ∀ (f : Module.End ℝ (Q.B →₀ ℝ)) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ)) (hd : Disjoint U1 U2)
        (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2),
      nonrealOn g (⨆ U ∈ 𝒞, U) ≤ 2 * indOn t (⨆ U ∈ 𝒞, U) + 2 * m)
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
    FrameGD2 Q w := by
  intro s hs fr
  let tG : Q.G := frameT Q w s
  let tσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs tG
  let gσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs fr.g
  let K : Submodule ℝ (Q.B →₀ ℝ) := (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H
  have hrho := face_rho_le Q w s fr (h40sq s hs fr) (h40e s fr) (h53compl s fr) h52top
  obtain ⟨𝒞, hmem, hind, hsup, htperm, -⟩ :=
    h53comp s fr (h40keep s hs fr) (h40tg s hs fr)
  have htmul : tσ * tσ = 1 := by
    simpa [tσ, tG] using frameT_end_sq Q w s
  let isTrip : Submodule ℝ (Q.B →₀ ℝ) → Prop := fun U =>
    ∃ C, F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C ∧ U = Submodule.span ℝ C ∧
      ∃ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard
  let k : Submodule ℝ (Q.B →₀ ℝ) → ℕ := fun U => if isTrip U then 1 else 0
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
    simpa [hspan1, hspan2, hCeq]
  have hsum : ∑ U ∈ 𝒞.filter (fun U => U.map tσ = U), k U ≤ 1 := by
    classical
    let S := 𝒞.filter (fun U => U.map tσ = U)
    have hcard : (S.filter (fun U => isTrip U)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro U1 h1 U2 h2
      have hU1c : U1 ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ h1)).1
      have hU2c : U2 ∈ 𝒞 := (Finset.mem_filter.mp (Finset.mem_of_mem_filter _ h2)).1
      exact hone U1 U2 hU1c hU2c (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hpos : ∀ U ∈ S, k U ≠ 0 → isTrip U := by
      intro U _ hne
      by_contra hnot
      have : k U = 0 := by simp [k, hnot]
      exact hne this
    have heq : ∑ U ∈ S.filter (fun U => isTrip U), k U = ∑ U ∈ S, k U :=
      Finset.sum_filter_of_ne hpos
    have hconst : ∑ U ∈ S.filter (fun U => isTrip U), k U =
        (S.filter (fun U => isTrip U)).card := by
      have honev : ∀ U ∈ S.filter (fun U => isTrip U), k U = 1 := by
        intro U hU
        simp [k, (Finset.mem_filter.mp hU).2]
      rw [Finset.sum_congr rfl honev, Finset.sum_const, smul_eq_mul, mul_one]
    have : ∑ U ∈ S, k U = (S.filter (fun U => isTrip U)).card :=
      heq.symm.trans hconst
    simpa [S] using (this.symm ▸ hcard)
  have hkbound : ∀ U ∈ 𝒞, U.map tσ = U → nonrealOn gσ U ≤ 2 * indOn tσ U + 2 * k U := by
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
        have hle2' : trOn tσ (Submodule.span ℝ C) ≤ 2 := by
          simpa [tσ, tG] using hle2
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
        have hle1' : trOn tσ (Submodule.span ℝ C) ≤ 1 := by
          simpa [tσ, tG] using hle1
        have hk0 : (k U : ℝ) = 0 := by simp [k, histrip]
        calc trOn tσ (Submodule.span ℝ C) ≤ 1 := hle1'
          _ ≤ 2 * (k U : ℝ) + 1 := by rw [hk0]; linarith
    have hnr := h39nr tG fr.g (Submodule.span ℝ C) (k U) (frameT_mul_self Q w s)
      (by simpa [tσ, tG] using hUt) (by simpa [gσ] using hUg) (by simpa [tσ, tG] using htr)
      h38even h19inv
    simpa [hUC, tσ, gσ] using hnr
  have htC : ∀ U ∈ 𝒞, U.map tσ ∈ 𝒞 := by
    intro U hU
    simpa [tσ, tG, sig] using htperm U hU
  have horbit := h52bound tσ gσ htmul 𝒞 hind htC k 1 hkbound hsum h19pair h19sup
  have hnat : nonrealOn gσ K ≤ 2 * frameInd Q w s fr + 2 := by
    have hB : nonrealOn gσ K ≤ 2 * indOn tσ K + 2 := by simpa [hsup, K] using horbit
    simpa [frameInd, indOn, tσ, tG, sig, K] using hB
  have hZ : (nonrealOn gσ K : ℤ) ≤ 2 * (frameInd Q w s fr : ℤ) + 2 := by exact_mod_cast hnat
  have hrhoK : rho Q.cs w ≤ (nonrealOn gσ K : ℤ) := by simpa [gσ, K] using hrho
  linarith

open Classical in
/-- (3) N49 OPP-EXACT AT THE FRAME LEVEL: if no kept tripod component has positive trace, every framed face has
`ρ ≤ 2 frameInd`. -/
theorem frame_exact (Q : CoxFactor) (w : Q.G)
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
    (h52bound : ∀ (t g : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1)
      (𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
      (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞) (k : Submodule ℝ (Q.B →₀ ℝ) → ℕ) (m : ℕ)
      (hk : ∀ U ∈ 𝒞, U.map t = U → nonrealOn g U ≤ 2 * indOn t U + 2 * k U)
      (hm : ∑ U ∈ 𝒞.filter (fun U => U.map t = U), k U ≤ m)
      (h19pair : ∀ (t : Module.End ℝ (Q.B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ))
        (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
      (h19sup : ∀ (f : Module.End ℝ (Q.B →₀ ℝ)) (U1 U2 : Submodule ℝ (Q.B →₀ ℝ)) (hd : Disjoint U1 U2)
        (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2),
      nonrealOn g (⨆ U ∈ 𝒞, U) ≤ 2 * indOn t (⨆ U ∈ 𝒞, U) + 2 * m)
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
    ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, rho Q.cs w ≤ 2 * (frameInd Q w s fr : ℤ) := by
  intro s hs fr
  let tG : Q.G := frameT Q w s
  let tσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs tG
  let gσ : Module.End ℝ (Q.B →₀ ℝ) := sig Q.cs fr.g
  let K : Submodule ℝ (Q.B →₀ ℝ) := (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H
  have hrho := face_rho_le Q w s fr (h40sq s hs fr) (h40e s fr) (h53compl s fr) h52top
  obtain ⟨𝒞, hmem, hind, hsup, htperm, -⟩ :=
    h53comp s fr (h40keep s hs fr) (h40tg s hs fr)
  have htmul : tσ * tσ = 1 := by
    simpa [tσ, tG] using frameT_end_sq Q w s
  have hkbound : ∀ U ∈ 𝒞, U.map tσ = U → nonrealOn gσ U ≤ 2 * indOn tσ U + 2 * 0 := by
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
    have htr : trOn tσ (Submodule.span ℝ C) ≤ 1 := by
      by_cases hhi : ∃ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
          3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
            F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard
      · have hle0 := hopp s hs fr C hC (by simpa [sig, tG] using hkept.1) hhi
        have hle0' : trOn tσ (Submodule.span ℝ C) ≤ 0 := by
          simpa [tσ, tG] using hle0
        linarith
      · have hdeg : ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
            {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
              F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2 := by
          intro b hb
          by_contra hgt
          have h3 : 3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
              F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard := by omega
          exact hhi ⟨b, hb, h3⟩
        have hle1 := hpath s hs fr C hC (by simpa [sig, tG] using hkept.1) hdeg
        simpa [tσ, tG] using hle1
    have htr0 : trOn (sig Q.cs tG) (Submodule.span ℝ C) ≤ 2 * ((0 : ℕ) : ℝ) + 1 := by
      have htr' : trOn (sig Q.cs tG) (Submodule.span ℝ C) ≤ 1 := by
        simpa [tσ, tG] using htr
      have hone : (2 : ℝ) * ((0 : ℕ) : ℝ) + 1 = 1 := by simp
      rw [hone]
      exact htr'
    have hnr := h39nr tG fr.g (Submodule.span ℝ C) 0 (frameT_mul_self Q w s)
      (by simpa [tσ, tG] using hUt) (by simpa [gσ] using hUg) htr0 h38even h19inv
    simpa [hUC, tσ, gσ] using hnr
  have htC : ∀ U ∈ 𝒞, U.map tσ ∈ 𝒞 := by
    intro U hU
    simpa [tσ, tG, sig] using htperm U hU
  have hsum : ∑ U ∈ 𝒞.filter (fun U => U.map tσ = U), (0 : ℕ) ≤ 0 := by simp
  have horbit := h52bound tσ gσ htmul 𝒞 hind htC (fun _ => 0) 0 hkbound hsum h19pair h19sup
  have hnat : nonrealOn gσ K ≤ 2 * frameInd Q w s fr := by
    have hB : nonrealOn gσ K ≤ 2 * indOn tσ K + 2 * 0 := by simpa [hsup, K] using horbit
    have hB' : nonrealOn gσ K ≤ 2 * indOn tσ K := by simpa using hB
    simpa [frameInd, indOn, tσ, tG, sig, K] using hB'
  have hZ : (nonrealOn gσ K : ℤ) ≤ 2 * (frameInd Q w s fr : ℤ) := by exact_mod_cast hnat
  have hrhoK : rho Q.cs w ≤ (nonrealOn gσ K : ℤ) := by simpa [gσ, K] using hrho
  linarith

end Core

end HXT54
