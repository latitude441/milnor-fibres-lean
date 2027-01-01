/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Mathlib.Order.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

@[expose] public section

namespace F18

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section JoinF

variable {r : ℕ} {V : Fin r → Type*} [∀ j, LinearOrder (V j)]

def joinF (X : ∀ j, Finset (Finset (V j))) : Finset (Finset (Σₗ j, V j)) :=
  (Fintype.piFinset X).image fun t => (Finset.univ.sigma t).map toLex.toEmbedding

end JoinF

section FibIdx

variable {r : ℕ} {V : Fin r → Type*}

def fibIdx (a : Finset (Σₗ j, V j)) : Finset (Fin r) :=
  a.image fun x => (ofLex x).1

end FibIdx

structure CoxFactor : Type 1 where
  /-- The index set of the simple reflections. -/
  B : Type
  [instFintype : Fintype B]
  [instDecEq : DecidableEq B]
  /-- The Coxeter matrix. -/
  M : CoxeterMatrix B
  /-- The group. -/
  G : Type
  [instGroup : Group G]
  [instFinite : Finite G]
  /-- The Coxeter system. -/
  cs : CoxeterSystem M G
  /-- The bicolouring (`true` = black). -/
  chi : Bicolouring cs
  /-- Irreducibility: `B` nonempty and the Coxeter graph connected. -/
  irr : IsIrreducible M

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

section Stab

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def stabF (cs : CoxeterSystem M W) (σ : Finset (CPFVtx B)) : Subgroup W where
  carrier := {u | σ.image (act cs u) = σ}
  one_mem' := by
    change σ.image (act cs 1) = σ
    have h : act cs (1 : W) = id := by
      funext v
      change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs 1 v.pt) = v
      rw [map_one, Module.End.one_apply]
    rw [h, Finset.image_id]
  mul_mem' := by
    intro a b ha hb
    change σ.image (act cs a) = σ at ha
    change σ.image (act cs b) = σ at hb
    change σ.image (act cs (a * b)) = σ
    have h : act cs (a * b) = act cs a ∘ act cs b := by
      funext v
      change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs (a * b) v.pt) =
        CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs a
          (F16.CoxeterSystem.geometricRepresentation cs b v.pt))
      rw [map_mul, Module.End.mul_apply]
    rw [h, ← Finset.image_image, hb, ha]
  inv_mem' := by
    intro a ha
    change σ.image (act cs a) = σ at ha
    change σ.image (act cs a⁻¹) = σ
    have h : act cs a⁻¹ ∘ act cs a = id := by
      funext v
      change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs a⁻¹
        (F16.CoxeterSystem.geometricRepresentation cs a v.pt)) = v
      rw [Representation.inv_self_apply]
    conv_lhs => rw [← ha]
    rw [Finset.image_image, h, Finset.image_id]

end Stab

structure ParaPres (B W : Type) [Group W] : Type 1 where
  /-- The number of irreducible factors. -/
  r : ℕ
  /-- The factors `P_j`, as abstract bundled systems. -/
  Q : Fin r → CoxFactor
  /-- The conjugator: `P = y W_J y⁻¹`. -/
  y : W
  /-- The index maps `B_j → B` (`J = ⋃_j e_j(B_j)`). -/
  e : ∀ j, (Q j).B → B
  /-- The inclusions `P_j → W`. -/
  iota : ∀ j, (Q j).G →* W

section Pres

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsParaPres (cs : CoxeterSystem M W) (χ : Bicolouring cs) (σ : Finset (CPFVtx B)) (pres : ParaPres B W) :
    Prop :=
  (∀ j i, pres.iota j ((pres.Q j).cs.simple i) = pres.y * cs.simple (pres.e j i) * pres.y⁻¹) ∧
    (∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i')) ∧
    (∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i)) ∧
    Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2) ∧
    (∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2) ∧
    (∀ j, Function.Injective (pres.iota j)) ∧
    stabF cs σ = (F16.parabolic cs (⋃ j, Set.range (pres.e j))).map (MulAut.conj pres.y).toMonoidHom

end Pres

section PresObjects

variable {B W : Type} [Group W]

/-- **D17, VERTEX TYPE of `CPF(P)`**: `Σₗ j : Fin r, CPFVtx (Q j).B` (the vertex `(j, v)` is the vertex `v` of
`CPF(P_j)` in the `j`-th join factor). -/
abbrev PVtx (pres : ParaPres B W) : Type :=
  Σₗ j : Fin pres.r, CPFVtx (pres.Q j).B

noncomputable def cpfP (pres : ParaPres B W) : Finset (Finset (PVtx pres)) :=
  joinF fun j => cpf (pres.Q j).cs (pres.Q j).chi

def pelt (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) : W :=
  (List.ofFn fun j => pres.iota j (g j)).prod

noncomputable def pact (pres : ParaPres B W) (g : ∀ j, (pres.Q j).G) (x : PVtx pres) : PVtx pres :=
  toLex ⟨(ofLex x).1, act (pres.Q (ofLex x).1).cs (g (ofLex x).1) (ofLex x).2⟩

end PresObjects

def IsColDiag (Q : CoxFactor) (δ : Equiv.Perm Q.B) : Prop :=
  (∀ i i', Q.M (δ i) (δ i') = Q.M i i') ∧ ∀ i, Q.chi.colour (δ i) = Q.chi.colour i

noncomputable def dact {B : Type} (δ : Equiv.Perm B) (v : CPFVtx B) : CPFVtx B :=
  ⟨Finsupp.mapDomain δ v.root, Finsupp.mapDomain δ v.pt⟩

noncomputable def FxO (Q : CoxFactor) : Option F16.Refl → CPFVtx Q.B → CPFVtx Q.B
  | none => id
  | some F => Fx Q.chi F

noncomputable def pieceT (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    CPFVtx Q.B → CPFVtx Q.B :=
  FxO Q F ∘ act Q.cs u ∘ dact δ

def IsSimpAut {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V) : Prop :=
  Set.BijOn T ↑(verts X) ↑(verts X) ∧ ∀ s : Finset V, s ⊆ verts X → (s ∈ X ↔ s.image T ∈ X)

section Members

variable {B W : Type} [Group W]

noncomputable def memberK (pres : ParaPres B W) (T : PVtx pres → PVtx pres) :
    Finset (Finset (AtomOf (PVtx pres))) :=
  orbitC (cpfP pres) T

noncomputable def orbPart (pres : ParaPres B W) (T : PVtx pres → PVtx pres) (π : Equiv.Perm (Fin pres.r))
    (j : Fin pres.r) : Finset (Finset (AtomOf (PVtx pres))) :=
  (memberK pres T).filter fun A => ∀ a ∈ A, fibIdx a.val ⊆ {j, π j}

def rankP (pres : ParaPres B W) : ℕ :=
  ∑ j, Fintype.card (pres.Q j).B

end Members

def JVTGT : Prop :=
  ∀ (Wc : CoxFactor) (F : F16.Refl),
    IsSimpAut (cpf Wc.cs Wc.chi) (Fx Wc.chi F) ∧
      (∀ u : Wc.G, ∀ v ∈ verts (cpf Wc.cs Wc.chi),
        Fx Wc.chi F (act Wc.cs u v) = act Wc.cs u (Fx Wc.chi F v)) ∧
      ∀ v ∈ verts (cpf Wc.cs Wc.chi), Fx Wc.chi F (Fx Wc.chi F v) = v

noncomputable def piece (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  orbitC (cpf Q.cs Q.chi) (pieceT Q F u δ)

def InPStar {V : Type*} [LinearOrder V] (K : Finset (Finset V)) : Prop :=
  K = {∅} ∨ ∃ (Q : CoxFactor) (F : Option F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B),
    IsColDiag Q δ ∧ δ * δ = 1 ∧ SimpIso K (piece Q F u δ)

end F18
