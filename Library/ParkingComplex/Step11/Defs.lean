/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step11.Basic

@[expose] public section

namespace F11

open F1

attribute [local instance high] Finset.decidableDforallFinset

structure SIFacts : Prop where
  refl : ∀ (V : Type) [LinearOrder V] (X : Finset (Finset V)), IsComplex X → SimpIso X X
  symm : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → SimpIso Y X
  trans : ∀ (V W U : Type) [LinearOrder V] [LinearOrder W] [LinearOrder U] (X : Finset (Finset V))
    (Y : Finset (Finset W)) (Z : Finset (Finset U)), SimpIso X Y → SimpIso Y Z → SimpIso X Z
  faces_onto : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W))
    (e : verts X ≃ verts Y), IsSimpIsoMap X Y e →
      (∀ s ∈ X, imageFace X Y e s ∈ Y ∧ (imageFace X Y e s).card = s.card) ∧
        ∀ t ∈ Y, ∃ s ∈ X, imageFace X Y e s = t
  isComplex : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → (IsComplex X ↔ IsComplex Y)
  homIso : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → HomIso X Y
  lowerVanishing : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V))
    (Y : Finset (Finset W)), SimpIso X Y → (LowerVanishing X ↔ LowerVanishing Y)
  isCM : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    SimpIso X Y → (IsCM X ↔ IsCM Y)
  link_map : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (X : Finset (Finset V)) (Y : Finset (Finset W)),
    IsComplex X → ∀ (e : verts X ≃ verts Y), IsSimpIsoMap X Y e → ∀ s ∈ X,
      SimpIso (link X s) (link Y (imageFace X Y e s))
  image : ∀ (V W : Type) [LinearOrder V] [LinearOrder W] (f : V ↪ W) (X : Finset (Finset V)),
    IsComplex X → SimpIso X (X.image (Finset.map f))

end F11
