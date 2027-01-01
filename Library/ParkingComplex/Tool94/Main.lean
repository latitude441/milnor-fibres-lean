/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step72.Rot

@[expose] public section

/-!
# The Gram identity of the labels from its cases

HAND PROOF. The Gram identity is `Q(y(C, e), y(C, f)) = Q(x_e, x_f)` for compatible roots `e`, `f`
of the levels `p`, `q`, where `y(C, e)` is the label relative to the cluster `C`. By the symmetry of
the form and of compatibility let `q ≤ p`. The cases that other files prove are named hypotheses
here.

(1) `gram_of_gap_le_four`: `p ≤ q + 4`. For `p ≤ q + 3` this is a hypothesis. For `p = q + 4` there
are three cases: `e ∈ C`, or `c f ∈ C`, or neither. In the third case the hypothesis `LeafLink` says
that no root `a ∈ C` of level `q + 3` has both `Q(x_a, f) ≠ 0` and `Q(x_a, e) ≠ 0`, and then the
core case applies.

(2) `gram_of_large_gap`: `p ≥ q + 5` and `p + 2 ≥ q + h`. Rotate `C`, `e` and `f`; the identity is
true before the rotation exactly if it is true after it. If `p < h`, both levels increase by `2`,
and one uses induction on `h + 1 - p`. If `p ≥ h`, the level of `e` becomes `p - h` and that of `f`
becomes `q + 2`. The difference is between `0` and `4`, so (1) applies with `e` and `f` exchanged.

(3) `gramLabel_of_middle`: for `p ≥ q + 5` and `p + 3 ≤ q + h` the identity is the hypothesis
`G2Middle`. The three cases are all cases.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT94

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Gram

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def GramLabel [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end Gram

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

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

end Inputs

section Assembly

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem gram_of_gap_le_four [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hG3 : GramGapLeThree cs χ) (hGL : GramMemLeft cs χ) (hGR : GramMemRight cs χ)
    (hG4 : GramGapFourCore cs χ) (hLL : LeafLink cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs) (hef : Compat χ e f) {p q : ℕ}
    (hp : p ≤ χ.order + 1) (hqp : q ≤ p) (hpq : p ≤ q + 4) (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  by_cases h3 : p ≤ q + 3
  · exact hG3 C hC e f he hf hef p q hp hqp h3 hep hfq
  have h4 : p = q + 4 := by omega
  by_cases heC : e ∈ C
  · exact hGL C hC e f he hf hef p q hp (by omega) hep hfq heC
  by_cases hFC : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) f ∈ C
  · exact hGR C hC e f he hf hef p q hp (by omega) hep hfq hFC
  apply hG4 C hC e f he hf hef p q hp h4 hep hfq heC hFC
  intro a haC haq
  by_contra hne
  have hmem := hLL C hC e f a he hf hef q (by omega) (by simpa [h4] using hep) hfq haC haq hne
  exact hmem.elim heC hFC

theorem gram_of_large_gap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hG3 : GramGapLeThree cs χ) (hGL : GramMemLeft cs χ) (hGR : GramMemRight cs χ)
    (hG4 : GramGapFourCore cs χ) (hLL : LeafLink cs χ) (hROT : ClusterRot cs χ) (hGROT : GramRot cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) {e f : B →₀ ℝ} (he : e ∈ aPos cs) (hf : f ∈ aPos cs)
    (hef : Compat χ e f) {p q : ℕ} (hp : p ≤ χ.order + 1) (hqp : q + 5 ≤ p) (hpq : q + χ.order ≤ p + 2)
    (hep : e ∈ lev χ p) (hfq : f ∈ lev χ q) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
      CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
  classical
  have hL := F72.Rot.levelsL1_of cs hM χ
  have aux : ∀ (n : ℕ) (C : Finset (B →₀ ℝ)) (e f : B →₀ ℝ) (p q : ℕ),
      χ.order + 1 - p = n → IsCluster χ C → e ∈ aPos cs → f ∈ aPos cs → Compat χ e f →
      p ≤ χ.order + 1 → q + 5 ≤ p → q + χ.order ≤ p + 2 → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro C e f p q hn hC he hf hef hp hqp hpq hep hfq
      let C' := C.image (Rphi χ)
      have himage : ∀ b, b ∈ C' ↔ ∃ a ∈ C, Rphi χ a = b := by
        intro b
        exact Finset.mem_image
      have hC' : IsCluster χ C' :=
        (hROT C C' (fun a ha => ((CpfApi.mem_gammaC_iff χ C).mp hC.1).1 ha) himage).mp hC
      have hRe := (F72.Rot.compat_rot cs hM χ e he).1
      have hRf := (F72.Rot.compat_rot cs hM χ f hf).1
      have hcomp := ((F72.Rot.compat_rot cs hM χ e he).2 f hf).1.mp hef
      have hq : q ≤ χ.order + 1 := by omega
      have hplev : Rphi χ e ∈ lev χ ((p + 2) % (χ.order + 2)) := by
        rw [← hL.2.2 p hp]
        exact ⟨e, hep, rfl⟩
      have hqlev : Rphi χ f ∈ lev χ ((q + 2) % (χ.order + 2)) := by
        rw [← hL.2.2 q hq]
        exact ⟨f, hfq, rfl⟩
      apply (hGROT C C' hC himage e f he hf hef p q hp hq hep hfq).mpr
      have hqm : (q + 2) % (χ.order + 2) = q + 2 := Nat.mod_eq_of_lt (by omega)
      by_cases hwrap : χ.order ≤ p
      · have hpm : (p + 2) % (χ.order + 2) = p - χ.order := by
          rw [show p + 2 = (p - χ.order) + (χ.order + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hpm, hqm] at hplev hqlev ⊢
        have hswap := (F49.compat_c1 cs χ).1 _ hRe _ hRf |>.mp hcomp
        have hg := gram_of_gap_le_four cs χ hG3 hGL hGR hG4 hLL C' hC'
          hRf hRe hswap (p := q + 2) (q := p - χ.order) (by omega) (by omega) (by omega) hqlev hplev
        exact (Glue.geometricForm_comm (M := M) _ _).trans
          (hg.trans (Glue.geometricForm_comm (M := M) _ _))
      · have hpm : (p + 2) % (χ.order + 2) = p + 2 := Nat.mod_eq_of_lt (by omega)
        simp only [hpm, hqm] at hplev hqlev ⊢
        exact ih (χ.order + 1 - (p + 2)) (by omega) C' (Rphi χ e) (Rphi χ f)
          (p + 2) (q + 2) rfl hC' hRe hRf hcomp (by omega) (by omega) (by omega) hplev hqlev
  exact aux (χ.order + 1 - p) C e f p q rfl hC he hf hef hp hqp hpq hep hfq

theorem gramLabel_of_middle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (hG3 : GramGapLeThree cs χ) (hGL : GramMemLeft cs χ) (hGR : GramMemRight cs χ)
    (hG4 : GramGapFourCore cs χ) (hLL : LeafLink cs χ) (hROT : ClusterRot cs χ) (hGROT : GramRot cs χ)
    (hMID : G2Middle cs χ) :
    GramLabel cs χ := by
  have ordered : ∀ (C : Finset (B →₀ ℝ)), IsCluster χ C →
      ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f → ∀ p q : ℕ,
      p ≤ χ.order + 1 → q ≤ p → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f) := by
    intro C hC e he f hf hef p q hp hqp hep hfq
    by_cases hsmall : p ≤ q + 4
    · exact gram_of_gap_le_four cs χ hG3 hGL hGR hG4 hLL C hC he hf hef hp hqp hsmall hep hfq
    by_cases hmiddle : p + 3 ≤ q + χ.order
    · exact hMID C hC e he f hf hef p q hp (by omega) hmiddle hep hfq
    · exact gram_of_large_gap cs hM χ hG3 hGL hGR hG4 hLL hROT hGROT C hC
        he hf hef hp (by omega) (by omega) hep hfq
  intro C hC e he f hf hef p q hp hq hep hfq
  by_cases hqp : q ≤ p
  · exact ordered C hC e he f hf hef p q hp hqp hep hfq
  · have hswap := (F49.compat_c1 cs χ).1 e he f hf |>.mp hef
    have hg := ordered C hC f hf e he hswap q p hq (by omega) hfq hep
    exact (Glue.geometricForm_comm (M := M) _ _).trans
      (hg.trans (Glue.geometricForm_comm (M := M) _ _))

end Assembly

end HXT94
