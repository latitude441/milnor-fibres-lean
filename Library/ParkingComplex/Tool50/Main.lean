/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step62.Basic
public import Library.ParkingComplex.Step71.Main
public import Library.ParkingComplex.Step72.Basic
public import Mathlib.Algebra.Group.Int.Even

@[expose] public section

/-!
# The upper bound for the sum of two dimensions, from bounds on face frames

HAND PROOF. For a face s with a frame, the frame index is the dimension of the (-1)-space of the white product t on the orthogonal complement of the
frame space. The index formula (a hypothesis here) says that it is the number of the white nodes minus |s| (`frameInd_cast_eq`).
`gd2At_of_frames` and `compAt_of_frames` use this formula to translate the two frame conditions, rho(w) <= 2 index + 2, and rho(w) + 2 <= 2 index for
the frames of the opposite colouring when equality holds, into the conditions on the sizes of the faces. A frame exists for each face by hypothesis.
`even_rho`: rho(w) is even. The dimension of the kernel of w^2 - 1 is the sum of the dimensions of the two eigenspaces of w for 1 and -1, and this sum
has the parity of the rank. Both facts are hypotheses.
`swap_dim`: isomorphic complexes have equal dimensions. `dim_upper` puts these four facts, for both colourings, into the bound that follows from
conditions on single faces. The result is (dim K(S, w) + 1) + (dim K(SR, w) + 1) <= dim of the fixed space of w^2.

FIDELITY. This is a support file. It states no printed result of the paper. The frame conditions, the existence of frames, the index formula, the
kinds of the atoms and the other imported facts are explicit hypotheses.
-/

namespace HXT50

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

def nCol [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Y : Bool) : ℕ :=
  (Finset.univ.filter (fun i => χ.colour i = Y)).card

def GD2At [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : Prop :=
  ∀ s ∈ Kfw cs χ Refl.S w,
    rho cs w ≤ 2 * ((nCol χ false : ℤ) - (s.card : ℤ)) + 2

def CompAt [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W) : Prop :=
  (∃ s ∈ Kfw cs χ Refl.S w, rho cs w = 2 * ((nCol χ false : ℤ) - (s.card : ℤ)) + 2) →
    ∀ s' ∈ Kfw cs (F62.swapChi χ) Refl.S w,
      rho cs w + 2 ≤ 2 * ((nCol (F62.swapChi χ) false : ℤ) - (s'.card : ℤ))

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

/-- THE FRAME INDEX: the minus index of `t` on `H^⊥` (the left summand of `actual_face_index`). -/
noncomputable def frameInd (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B))) (fr : FaceFrame Q w s) : ℕ :=
  Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
    (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ))

def FrameGD2 (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    rho Q.cs w ≤ 2 * (frameInd Q w s fr : ℤ) + 2

def FrameComp (Q : CoxFactor) (w : Q.G) : Prop :=
  ∀ s ∈ Kfw Q.cs Q.chi Refl.S w, ∀ fr : FaceFrame Q w s,
    rho Q.cs w = 2 * (frameInd Q w s fr : ℤ) + 2 →
      ∀ s' ∈ Kfw (F62.qSwap Q).cs (F62.qSwap Q).chi Refl.S w, ∀ fr' : FaceFrame (F62.qSwap Q) w s',
        rho Q.cs w + 2 ≤ 2 * (frameInd (F62.qSwap Q) w s' fr' : ℤ)

end Frame

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (1) N18 EVEN-RHO: `ρ(w)` is even. -/
theorem even_rho [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (w : W)
    (h2fix : ∀ (u : W),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (u * u) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u - 1)) +
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u + 1)))
    (h2mod : ∀ (u : W),
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u - 1)) +
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u + 1))) % 2 =
        Fintype.card B % 2) :
    Even (rho cs w) := by
  have hpar : eFix cs w % 2 = Fintype.card B % 2 := by
    rw [eFix, h2fix w]
    exact h2mod w
  unfold rho
  rw [Int.even_sub, Int.even_natCast, Int.even_natCast, Nat.even_iff, Nat.even_iff]
  simp [hpar]

/-- (2) N07 SWAP-DIM: isomorphic complexes have the same dimension. -/
theorem swap_dim [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (w : W)
    (hiso : SimpIso (Kfw cs χ Refl.SR w) (Kfw cs (F62.swapChi χ) Refl.S w)) :
    dim (Kfw cs χ Refl.SR w) = dim (Kfw cs (F62.swapChi χ) Refl.S w) := by
  exact F71.dim_eq_of_simpIso _ _ hiso

end Core

section Bridge

lemma frameInd_cast_eq (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
    (fr : FaceFrame Q w s) (hidx : frameInd Q w s fr + s.card = nCol Q.chi false) :
    (frameInd Q w s fr : ℤ) = (nCol Q.chi false : ℤ) - (s.card : ℤ) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_add]
  exact congrArg (fun n : ℕ => (n : ℤ)) hidx

/-- (3) FRAMES GIVE `GD2At`. -/
theorem gd2At_of_frames (Q : CoxFactor) (w : Q.G) (hGD2 : FrameGD2 Q w)
    (hkind34 : ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
      ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi F w) (F39.eigW Q.cs w) s k)
    (hex35 : ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w), Nonempty (FaceFrame Q w s))
    (hidx35 : ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w)
      (hkind : ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) s k)
      (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card =
        nCol Q.chi false) :
    GD2At Q.cs Q.chi w := by
  intro s hs
  obtain ⟨fr⟩ := hex35 Q w s hs
  have hidx := hidx35 Q w s hs (hkind34 Q Refl.S w) fr
  have hind := frameInd_cast_eq Q w s fr hidx
  simpa [hind] using hGD2 s hs fr

/-- (4) FRAMES GIVE `CompAt`. -/
theorem compAt_of_frames (Q : CoxFactor) (w : Q.G) (hComp : FrameComp Q w)
    (hkind34 : ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
      ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi F w) (F39.eigW Q.cs w) s k)
    (hex35 : ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w), Nonempty (FaceFrame Q w s))
    (hidx35 : ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w)
      (hkind : ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) s k)
      (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card =
        nCol Q.chi false) :
    CompAt Q.cs Q.chi w := by
  intro hsat
  obtain ⟨s, hs, heq⟩ := hsat
  obtain ⟨fr⟩ := hex35 Q w s hs
  have hidx := hidx35 Q w s hs (hkind34 Q Refl.S w) fr
  have hind := frameInd_cast_eq Q w s fr hidx
  have hsatF : rho Q.cs w = 2 * (frameInd Q w s fr : ℤ) + 2 := by
    rw [heq, hind]
  intro s' hs'
  obtain ⟨fr'⟩ := hex35 (F62.qSwap Q) w s' hs'
  have hidx' := hidx35 (F62.qSwap Q) w s' hs' (hkind34 (F62.qSwap Q) Refl.S w) fr'
  have hind' := frameInd_cast_eq (F62.qSwap Q) w s' fr' hidx'
  have hbound := hComp s hs fr hsatF s' hs' fr'
  rw [hind'] at hbound
  simp only [nCol] at hbound ⊢
  exact hbound

theorem dim_upper {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs) (w : W)
    (hGD2 : ∀ (Q : CoxFactor) (w : Q.G), FrameGD2 Q w)
    (hComp : ∀ (Q : CoxFactor) (w : Q.G), FrameComp Q w)
    (hkind34 : ∀ (Q : CoxFactor) (F : Refl) (w : Q.G),
      ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi F w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi F w) (F39.eigW Q.cs w) s k)
    (hex35 : ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w), Nonempty (FaceFrame Q w s))
    (hidx35 : ∀ (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))
      (hs : s ∈ Kfw Q.cs Q.chi Refl.S w)
      (hkind : ∀ s ∈ atoms (cpf Q.cs Q.chi) (Tmap Q.chi Refl.S w),
        (s.card = 1 ∨ s.card = 2) ∧
          ∃! k : F39.Kind, F39.HasKind (Tmap Q.chi Refl.S w) (F39.eigW Q.cs w) s k)
      (fr : FaceFrame Q w s),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (frameT Q w s) + 1) ⊓
          (F16.CoxeterMatrix.geometricForm Q.M).orthogonal fr.H : Submodule ℝ (Q.B →₀ ℝ)) + s.card =
        nCol Q.chi false)
    (h5top : ∀ (χ : Bicolouring cs) (w : W) (hE : Even (rho cs w))
      (h1 : GD2At cs χ w) (h2 : GD2At cs (F62.swapChi χ) w)
      (h3 : CompAt cs χ w) (h4 : CompAt cs (F62.swapChi χ) w)
      (hsw : dim (Kfw cs χ Refl.SR w) = dim (Kfw cs (F62.swapChi χ) Refl.S w)),
      (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤ (eFix cs w : ℤ))
    (h5swap : ∀ (χ : Bicolouring cs) (w : W),
      SimpIso (Kfw cs χ Refl.SR w) (Kfw cs (F62.swapChi χ) Refl.S w))
    (h2fix : ∀ (u : W),
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (u * u) - 1)) =
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u - 1)) +
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u + 1)))
    (h2mod : ∀ (u : W),
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u - 1)) +
        Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u + 1))) % 2 =
        Fintype.card B % 2) :
    (dim (Kfw cs χ Refl.S w) + 1) + (dim (Kfw cs χ Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (w * w) - 1)) : ℤ) := by
  let Q : CoxFactor := { B := B, M := M, G := W, cs := cs, chi := χ, irr := hirr }
  let Q' : CoxFactor :=
    { B := B, M := M, G := W, cs := cs, chi := F62.swapChi χ, irr := hirr }
  exact h5top χ w (even_rho cs w h2fix h2mod)
    (gd2At_of_frames Q w (hGD2 Q w) hkind34 hex35 hidx35)
    (gd2At_of_frames Q' w (hGD2 Q' w) hkind34 hex35 hidx35)
    (compAt_of_frames Q w (hComp Q w) hkind34 hex35 hidx35)
    (compAt_of_frames Q' w (hComp Q' w) hkind34 hex35 hidx35)
    (swap_dim cs χ w (h5swap χ w))

end Bridge

end HXT50
