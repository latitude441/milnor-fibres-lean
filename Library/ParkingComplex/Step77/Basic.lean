/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step71.Basic
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Tool39.Main
public import Library.ParkingComplex.Tool50.Main
public import Library.ParkingComplex.Tool53.Main
public import Library.ParkingComplex.Tool54.Main

@[expose] public section

attribute [-instance] CompleteLattice.toCompletePartialOrder

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Helpers

set_option linter.unusedVariables false

def T52_nonreal_top_le : Prop :=
  ∀ {B : Type} [Fintype B] (g : Module.End ℝ (B →₀ ℝ)) (H K : Submodule ℝ (B →₀ ℝ)) (hHK : H ⊔ K = ⊤)
      (hfix : ∀ x ∈ H, (g * g) x = x),
    (Fintype.card B : ℤ) - (Module.finrank ℝ (LinearMap.ker (g * g - 1)) : ℤ) ≤ (nonrealOn g K : ℤ)

open Classical in
def T52_orbit_sum : Prop :=
  ∀ {B : Type} [Fintype B] (t g : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1)
      (𝒞 : Finset (Submodule ℝ (B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
      (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞)
      (h19pair : ∀ (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
        (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
      (h19sup : ∀ (f : Module.End ℝ (B →₀ ℝ)) (U1 U2 : Submodule ℝ (B →₀ ℝ)) (hd : Disjoint U1 U2)
        (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2),
    (nonrealOn g (⨆ U ∈ 𝒞, U) : ℤ) - 2 * (indOn t (⨆ U ∈ 𝒞, U) : ℤ) ≤
        ∑ U ∈ 𝒞.filter (fun U => U.map t = U), ((nonrealOn g U : ℤ) - 2 * (indOn t U : ℤ))

open Classical in
def T52_orbit_bound : Prop :=
  ∀ {B : Type} [Fintype B] (t g : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1)
      (𝒞 : Finset (Submodule ℝ (B →₀ ℝ))) (hind : iSupIndep (fun U : 𝒞 => U.1))
      (htC : ∀ U ∈ 𝒞, U.map t ∈ 𝒞) (k : Submodule ℝ (B →₀ ℝ) → ℕ) (m : ℕ)
      (hk : ∀ U ∈ 𝒞, U.map t = U → nonrealOn g U ≤ 2 * indOn t U + 2 * k U)
      (hm : ∑ U ∈ 𝒞.filter (fun U => U.map t = U), k U ≤ m)
      (h19pair : ∀ (t : Module.End ℝ (B →₀ ℝ)) (ht : t * t = 1) (U1 U2 : Submodule ℝ (B →₀ ℝ))
        (hd : Disjoint U1 U2) (hmap : U1.map t = U2), indOn t (U1 ⊔ U2) = Module.finrank ℝ U1)
      (h19sup : ∀ (f : Module.End ℝ (B →₀ ℝ)) (U1 U2 : Submodule ℝ (B →₀ ℝ)) (hd : Disjoint U1 U2)
        (h1 : ∀ x ∈ U1, f x ∈ U1) (h2 : ∀ x ∈ U2, f x ∈ U2), indOn f (U1 ⊔ U2) = indOn f U1 + indOn f U2),
    nonrealOn g (⨆ U ∈ 𝒞, U) ≤ 2 * indOn t (⨆ U ∈ 𝒞, U) + 2 * m

def T53_frameH_isCompl : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s),
    IsCompl fr.H ((F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H)

def T53_comp_vanish_A : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (b : Q.B →₀ ℝ) (hb : b ∈ F73.rootsIn Q.cs (F73.fixer Q.cs fr.H)),
    ∀ i ∈ aNodes Q w s, b i = 0

def T53_face_components : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (htH : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
      (hz : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x),
    ∃ 𝒞 : Finset (Submodule ℝ (Q.B →₀ ℝ)),
        (∀ U, U ∈ 𝒞 ↔ ∃ C, F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C ∧ U = Submodule.span ℝ C) ∧
        iSupIndep (fun U : 𝒞 => U.1) ∧
        (⨆ U ∈ 𝒞, U) = (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H ∧
        (∀ U ∈ 𝒞, U.map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)) ∈ 𝒞) ∧
        (∀ U ∈ 𝒞, U.map (F16.CoxeterSystem.geometricRepresentation Q.cs fr.g) =
          U.map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)))

def T53_kept_comp : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (htH : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) x ∈ fr.H)
      (hz : ∀ x ∈ fr.H, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s * fr.g) x = x)
      (C : Set (Q.B →₀ ℝ)) (hC : F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C)
      (hk : (Submodule.span ℝ C).map (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s)) =
        Submodule.span ℝ C),
    (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) ∧
        ∀ x ∈ Submodule.span ℝ C,
          F16.CoxeterSystem.geometricRepresentation Q.cs fr.g x ∈ Submodule.span ℝ C

open Classical in
def T54_frame_gd2 : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G)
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
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 2),
    FrameGD2 Q w

open Classical in
def T54_frame_exact : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G)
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
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0),
    ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, rho Q.cs w ≤ 2 * (frameInd Q w s fr : ℤ)

def T55_intrinsic_comp : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
      (cs : CoxeterSystem M W) (g : W) (H : Submodule ℝ (B →₀ ℝ)) (hsq : ∀ x ∈ H, sig cs (g * g) x = x)
      (C0 : Set (B →₀ ℝ)) (hC0 : F73.IsRootComponent cs (F73.fixer cs H) C0)
      (hUg : ∀ x ∈ Submodule.span ℝ C0, sig cs g x ∈ Submodule.span ℝ C0)
      (hfull : nonrealOn (sig cs g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0)),
    F73.IsRootComponent cs (F73.fixer cs (LinearMap.ker (sig cs (g * g) - 1))) C0

open Classical in
def T55_sat_component : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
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
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 2),
    ∃ C0 : Set (Q.B →₀ ℝ), F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C0 ∧
        (∀ β ∈ C0, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C0) ∧
        (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0,
          3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C0 ∧ c ≠ b0 ∧
            F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) ∧
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C0) = 2 ∧
        (∀ x ∈ Submodule.span ℝ C0, sig Q.cs fr.g x ∈ Submodule.span ℝ C0) ∧
        nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C0) = Module.finrank ℝ (Submodule.span ℝ C0) ∧
        F73.IsRootComponent Q.cs
          (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1))) C0

def T56_fix_conj : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x y : W),
    LinearMap.ker (sig cs (x * y * x⁻¹) - 1) = (LinearMap.ker (sig cs y - 1)).map (sig cs x)

def T56_conj_component : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W]
      (cs : CoxeterSystem M W) (x : W) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
      (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
    F73.IsRootComponent cs (F73.fixer cs (U.map (sig cs x))) (⇑(sig cs x) '' C)

def T56_frame_conj : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s)
      (s' : Finset (AtomOf (CPFVtx (F62.qSwap Q).B))) (fr' : FaceFrame (F62.qSwap Q) w s'),
    ∃ x : Q.G, fr'.g = x * fr.g * x⁻¹

open Classical in
def T56_exact_zero : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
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
        F73.IsRootComponent Q.cs (F73.fixer Q.cs (LinearMap.ker (sig Q.cs (g * g) - 1))) C0),
    ∀ C : Set (Q.B →₀ ℝ), F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
        (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0 →
        trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) = 0 ∧
        (∀ x ∈ Submodule.span ℝ C, sig Q.cs fr.g x ∈ Submodule.span ℝ C) ∧
        nonrealOn (sig Q.cs fr.g) (Submodule.span ℝ C) = Module.finrank ℝ (Submodule.span ℝ C) ∧
        F73.IsRootComponent Q.cs
          (F73.fixer Q.cs (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (fr.g * fr.g) - 1))) C

end Helpers

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def jZero [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Bool) (I : Finset B)
    (C : Set (B →₀ ℝ)) : Finset B :=
  Finset.univ.filter fun j => χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C

def InnerOn [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (Y : Bool) (I : Finset B)
    (C : Set (B →₀ ℝ)) : Prop :=
  ∀ b ∈ C, sig cs (prodOn cs χ (jZero cs χ Y I C) Y * prodOn cs χ (Finset.univ \ I) Y) b = b

end Defs

section FrameDefs

def PathTr (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      (∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b ∧
          F16.CoxeterMatrix.geometricForm Q.M b c ≠ 0}.ncard ≤ 2) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 1

def TripTr (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 2

def OppTr (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
      F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
      (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
      (∃ b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H) ∩ C ∧ c ≠ b0 ∧
          F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) →
      trOn (sig Q.cs (frameT Q w s)) (Submodule.span ℝ C) ≤ 0

def BranchCol (Q : CoxFactor) (Y : Bool) : Prop :=
  ∀ c : Q.B, 3 ≤ (Finset.univ.filter fun t => t ≠ c ∧ Q.M c t ≠ 2).card → Q.chi.colour c = Y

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

def MultiAFace : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s, ∀ C : Set (Q.B →₀ ℝ),
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr.H) C →
    (∀ β ∈ C, F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) β ∈ C) →
    ∀ J0 : Finset Q.B, (∀ j, j ∈ J0 ↔ Q.chi.colour j = false ∧ j ∉ aNodes Q w s ∧ simpleRoot j ∈ C) →
    ∀ b ∈ F73.canonSimple Q.cs (F73.fixer Q.cs fr.H), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) → ∀ j ∈ J0, b j = 0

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

def R2Inner : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    ∀ C0 : Set (Q.B →₀ ℝ), SatComp Q w s fr C0 →
    ∀ s' ∈ Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi Refl.S w, ∀ fr' : FaceFrame (F62.qSwap Q) w s',
    ∀ x : Q.G, fr'.g = x * fr.g * x⁻¹ →
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr'.H) (⇑(sig Q.cs x) '' C0) →
    (∀ β ∈ ⇑(sig Q.cs x) '' C0,
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT (F62.qSwap Q) w s') β ∈ ⇑(sig Q.cs x) '' C0) →
      InnerOn Q.cs Q.chi false (aNodes Q w s) C0 ∧
        InnerOn (F62.qSwap Q).cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0)

def R3Bipart : Prop :=
  ∀ (Q : CoxFactor) (w : Q.G), ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    ∀ C0 : Set (Q.B →₀ ℝ), SatComp Q w s fr C0 →
    ∀ s' ∈ Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi Refl.S w, ∀ fr' : FaceFrame (F62.qSwap Q) w s',
    ∀ x : Q.G, fr'.g = x * fr.g * x⁻¹ →
    F73.IsRootComponent Q.cs (F73.fixer Q.cs fr'.H) (⇑(sig Q.cs x) '' C0) →
    (∀ β ∈ ⇑(sig Q.cs x) '' C0,
      F16.CoxeterSystem.geometricRepresentation Q.cs (frameT (F62.qSwap Q) w s') β ∈ ⇑(sig Q.cs x) '' C0) →
    BranchCol Q false →
    InnerOn Q.cs Q.chi false (aNodes Q w s) C0 →
    InnerOn (F62.qSwap Q).cs (F62.qSwap Q).chi false (aNodes (F62.qSwap Q) w s') (⇑(sig Q.cs x) '' C0) →
      trOn (sig Q.cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ (⇑(sig Q.cs x) '' C0)) = -2

end FrameDefs

end F77
