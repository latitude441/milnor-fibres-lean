/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.Basic
public import Library.ParkingComplex.Step71.Basic
public import Library.ParkingComplex.Tool41.Main
public import Library.ParkingComplex.Tool61.Main
public import Library.ParkingComplex.Tool63.Main
public import Library.ParkingComplex.Tool64.Main
public import Library.ParkingComplex.Tool70.Main
public import Library.ParkingComplex.Tool71.Main
public import Library.ParkingComplex.Tool72.Main
public import Library.ParkingComplex.Tool73.Main
public import Library.ParkingComplex.Tool74.Main
public import Library.ParkingComplex.Tool80.Main
public import Library.ParkingComplex.Tool90.Main

@[expose] public section

namespace F78

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section HelperDefs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def FormXvCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f → ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p →
    e ∈ lev χ p → f ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ e) f = 0

def BeltVanish [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a b : B →₀ ℝ, ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p → p ≤ q + 1 → a ∈ lev χ p → b ∈ lev χ q → a ≠ b →
    CoxeterMatrix.geometricForm M (xv χ a) b = 0

def ClusterRot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C C' : Finset (B →₀ ℝ), (∀ a ∈ C, a ∈ aPos cs) → (∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) →
    (IsCluster χ C ↔ IsCluster χ C')

def GramRot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C C' : Finset (B →₀ ℝ), IsCluster χ C → (∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b) →
    ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f → ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 →
      e ∈ lev χ p → f ∈ lev χ q →
      (CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
          CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) ↔
        CoxeterMatrix.geometricForm M (labelY cs χ C' ((p + 2) % (χ.order + 2)) (Rphi χ e))
            (labelY cs χ C' ((q + 2) % (χ.order + 2)) (Rphi χ f)) =
          CoxeterMatrix.geometricForm M (xv χ (Rphi χ e)) (xv χ (Rphi χ f)))

def GramGapLeThree [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p → p ≤ q + 3 → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def GramMemLeft [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q + 2 ≤ p → e ∈ lev χ p → f ∈ lev χ q → e ∈ C →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def GramMemRight [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q + 2 ≤ p → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def GramGapFourCore [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → p = q + 4 → e ∈ lev χ p → f ∈ lev χ q → e ∉ C →
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∉ C →
      (∀ a ∈ C, a ∈ lev χ (q + 3) →
        CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e = 0) →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def LeafLink [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e f a : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
    ∀ q : ℕ, q + 4 ≤ χ.order + 1 → e ∈ lev χ (q + 4) → f ∈ lev χ q → a ∈ C → a ∈ lev χ (q + 3) →
      CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e ≠ 0 →
      e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C

def G2Middle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q + 5 ≤ p → p + 3 ≤ q + χ.order → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end HelperDefs

section HelperProps

def T91_gram_of_gap_le_three : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
      (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
      (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q ≤ p) (hpq : p ≤ q + 3)
      (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q),
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def T91_gram_of_mem_left : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
      (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
      (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q + 2 ≤ p)
      (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) (heC : e ∈ C),
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def T91_gram_of_mem_right : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
      (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
      (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q + 2 ≤ p)
      (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q)
      (hFC : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C),
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def T91_gram_gap_four_core : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hCP : ClusterPairwise cs χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
      (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
      (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hpq : p = q + 4)
      (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) (heC : e ∉ C)
      (hFC : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∉ C)
      (hcore : ∀ a ∈ C, a ∈ lev χ (q + 3) →
        CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e = 0),
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

def HX91 : Prop :=
  T91_gram_of_gap_le_three ∧ T91_gram_of_mem_left ∧ T91_gram_of_mem_right ∧ T91_gram_gap_four_core

def T92_isCluster_rot_iff : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (C C' : Finset (B →₀ ℝ)) (hCa : ∀ a ∈ C, a ∈ aPos cs)
      (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b),
    IsCluster χ C ↔ IsCluster χ C'

def T92_gram_rot_iff : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hCP : ClusterPure χ) (hEC : FormXvCompat cs χ) (hBV : BeltVanish cs χ)
      (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hRC : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b)
      {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {p q : ℕ}
      (hp : p ≤ χ.order + 1) (hq : q ≤ χ.order + 1) (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q),
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
          CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) ↔
        CoxeterMatrix.geometricForm M (labelY cs χ C' ((p + 2) % (χ.order + 2)) (Rphi χ e))
            (labelY cs χ C' ((q + 2) % (χ.order + 2)) (Rphi χ f)) =
          CoxeterMatrix.geometricForm M (xv χ (Rphi χ e)) (xv χ (Rphi χ f))

def HX92 : Prop :=
  T92_isCluster_rot_iff ∧ T92_gram_rot_iff

def T93_leaf_link : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hROT : ClusterRot cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
      {e f a : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {q : ℕ}
      (hqh : q + 4 ≤ χ.order + 1) (hep : e ∈ lev χ (q + 4)) (hfq : f ∈ lev χ q) (haC : a ∈ C)
      (haq : a ∈ lev χ (q + 3))
      (hne : CoxeterMatrix.geometricForm M (xv χ a) f * CoxeterMatrix.geometricForm M (xv χ a) e ≠ 0),
    e ∈ C ∨ CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C

def HX93 : Prop :=
  T93_leaf_link

def T94_gramLabel_of_middle : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
      (χ : Bicolouring cs) (hG3 : GramGapLeThree cs χ) (hGL : GramMemLeft cs χ) (hGR : GramMemRight cs χ)
      (hG4 : GramGapFourCore cs χ) (hLL : LeafLink cs χ) (hROT : ClusterRot cs χ) (hGROT : GramRot cs χ)
      (hMID : G2Middle cs χ),
    GramLabel cs χ

def HX94 : Prop :=
  T94_gramLabel_of_middle

def T95_coxFlag : Prop :=
  CoxFlag

def HX95 : Prop :=
  T95_coxFlag

def T96_xiStarRays : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
      (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
      (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
      (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
      (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p),
    XiStarRays cs χ ω k

def HX96 : Prop :=
  T96_xiStarRays

def T97_xiRealPairs : Prop :=
  ∀ {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
      (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
      (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
      (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
      (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
      (hADJ : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ g g' : W,
        (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
            ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
          ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
              CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
            CoxeterSystem.geometricRepresentation cs u
                (CoxeterSystem.geometricRepresentation cs
                  ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
              CoxeterSystem.geometricRepresentation cs g' (xv χ b))),
    XiRealPairs cs χ ω k

def HX97 : Prop :=
  T97_xiRealPairs

end HelperProps

def XiUnfoldedAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (ω : B → B →₀ ℝ),
      IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → XiUnfolded cs χ ω k

def G2MiddleAll : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs, G2Middle cs χ

end F78
