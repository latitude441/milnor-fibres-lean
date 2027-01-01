/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LdChartSymm
public import Library.MilnorTools.ChiDSimple

@[expose] public section

/-!
# Stability conditions modulo the braid group, with the simple objects supplied

HAND PROOF. This file joins results that are proved in other files. (1) `unitProof_FAM`: for an orientation of a finite Dynkin diagram a family of simple objects exists, and two families are isomorphic node by node (`unitProof_SIMPLES`). An additive function has equal values on isomorphic objects, so the central charges of the two families are the same, and the hypothesis `BR94Z`, in which the family enters only through the values of additive functions, is true for one family exactly if it is true for the other (`br_iso`). The classes of the simple objects are a basis of the Grothendieck group by `unitProof_K0FREE`. (2) `br_all`: so the hypothesis `BR94Q`, which speaks of one family and one exchange graph, gives the sentence for each family. (3) `unitProof_STABZF`: apply the theorem `unitProof_STABZ` with this sentence. It gives the charts, the manifold and the isomorphism `Ξ` to the regular orbit space, for which the central charge is a period map. For a second exchange graph with the same matrix, `unitProof_ADE` gives an isomorphism `Θ` of the regular orbit space with its cluster stability space, and `Ξ` followed by `Θ` is the isomorphism that is claimed. (4) `headline` takes the part on `Ξ` from (3).

FIDELITY. This is a support file. The theorems have one cited hypothesis, `BR94Q`: Theorem 9.4 of Bridgeland and Ruddat (arXiv:2505.03433v1) with its proof, stated for one exchange graph and one family of simple objects. It is a hypothesis of the theorems, not an axiom, and it is not proved here.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABFIN

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG STABZ STABUC

/-- **THE ONE CITED HYPOTHESIS OF ALL CLAUSES**: Bridgeland and Ruddat, arXiv:2505.03433v1, Theorem 9.4 and its proof, for the quiver `Q` on `B`, stated ONCE: for ONE exchange graph `A` that has the matrix of `Q` at some vertex `s₀`, and for ONE family `S` of simple objects of the standard heart, the sentence `STABZ.BR94Z A S` holds. (By `UNIT_FAM` it holds then for each family.) -/
def BR94Q (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] : Prop :=
  ∃ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (S : B → DQ B), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) ∧ IsSimples S ∧ BR94Z A S

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

def UNIT_FAM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (_ : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
    (∃ S : B → DQ B, IsSimples S) ∧ ∀ S S' : B → DQ B, IsSimples S → IsSimples S' →
      (∀ i, Nonempty (S i ≅ S' i)) ∧ K0FREE.IsK0Basis S ∧ (∀ σ, Zc S σ = Zc S' σ) ∧ ∀ A : TropAtlas, BR94Z A S ↔ BR94Z A S'

def HEADLINE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → BR94Q B →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S → ∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c ∧
        letI := c
        IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧ ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
          ∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧ ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)

/-- **`UNIT_STABZ` with the simple objects supplied.** From `BR94Q` alone. The clauses (1), (3), (4) are those of `STABZ.UNIT_STABZ`; clause (2) is STRONGER: it holds for EVERY exchange graph with the matrix of `Q` at some vertex, and `STABZ.UNIT_STABZ` has it only for the exchange graph of the hypothesis. (1) the charts of the central charge make `Stab(D)/Br(D)` a complex manifold; (2) it is isomorphic to the cluster stability space `𝒮` with the charts of the source, for every such exchange graph `A`; (3) a biholomorphic `Ξ` to `V_ℂ^reg / W` for which the central charge is a period map; (4) the same along paths. -/
def UNIT_STABZF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → ∀ χ : Bicolouring cs,
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M → BR94Q B →
      (∃ S : B → DQ B, IsSimples S) ∧ ∀ S : B → DQ B, IsSimples S →
        (∃ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c) ∧ ∀ c : ChartedSpace (B → ℂ) (StabBr B), IsZAtlas S c →
          letI := c
          IsManifold 𝓘(ℂ, B → ℂ) ω (StabBr B) ∧
          (∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) → ∀ cA : ChartedSpace (B → ℂ) A.S, IsAtlas A cA → BridgelandRuddat94For A cA 𝓘(ℂ, B → ℂ) (StabBr B)) ∧
          ∃ Ξ : StabBr B ≃ₘ^ω⟮𝓘(ℂ, B → ℂ), 𝓘(ℂ, B → ℂ)⟯ Orb cs,
            (∀ (σ : Stab B) (e : Reg cs), Ξ (cl σ) = oc cs e → ∃ G, IsFrame cs χ G (vc cs e.1) ∧
              ∀ᶠ p in 𝓝 σ ×ˢ 𝓝 e, Ξ (cl p.1) = oc cs p.2 → Zc S p.1 = G (vc cs p.2.1)) ∧
            ∀ (σ : C(unitInterval, Stab B)) (e : C(unitInterval, Reg cs)), (∀ t, Ξ (cl (σ t)) = oc cs (e t)) → ∀ t₀, ∃ G, IsFrame cs χ G (vc cs (e t₀).1) ∧ ∀ᶠ t in 𝓝 t₀, Zc S (σ t) = G (vc cs (e t).1)

end STABFIN

end

section

namespace STABFIN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {f : C → ℂ}

theorem bridge (h : STABZ.IsAdd f) : SIMPLES.IsAdd f := h

theorem add_iso' (h : STABZ.IsAdd f) {X Y : C} (i : X ≅ Y) : f X = f Y := STABZ.add_iso h i

end Gen

end STABFIN

end

section

open Topology Filter

open scoped Manifold ContDiff

namespace STABFIN

open CLCHART (TropAtlas)

open BRCHART VIII10C.DG STABZ STABUC

section Fam

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

theorem k0gen {W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hQ : VIII10C.IsOrient M) {S : B → DQ B} (hS : IsSimples S) : K0Gen S :=
  fun f hf h0 E => ((SIMPLES.unitProof_SIMPLES.2.2.2 B W M cs hQ).2.2 S hS).1 f (bridge hf) h0 E

theorem br_iso {S S' : B → DQ B} (h : ∀ i, Nonempty (S i ≅ S' i)) {A : TropAtlas} (H : BR94Z A S) : BR94Z A S' := by
  obtain ⟨Ω, H⟩ := H
  refine ⟨Ω, fun σ => ?_⟩
  obtain ⟨s, τ, w, o, T, g, h1, h2, h3, h4, h5, hT, h6⟩ := H σ
  refine ⟨s, τ, w, o, T, g, h1, h2, h3, h4, h5, fun f hf i => (hT f hf i).trans (Finset.sum_congr rfl fun j _ => ?_), h6⟩
  rw [add_iso' hf (h j).some]

end Fam

theorem unitProof_FAM : UNIT_FAM := by
  intro B W _ _ M _ _ cs _ _ hQ
  obtain ⟨h1, h2, -⟩ := SIMPLES.unitProof_SIMPLES.2.2.2 B W M cs hQ
  refine ⟨h1, fun S S' hS hS' => ⟨h2 S S' hS hS', (K0FREE.unitProof_K0FREE.2.2 B W M cs hQ).2 S hS, fun σ => funext fun i => add_iso' (isAdd_Z σ) (h2 S S' hS hS' i).some, fun A => ⟨br_iso (h2 S S' hS hS'), br_iso (h2 S' S hS' hS)⟩⟩⟩

/-- the hypothesis for one family gives it for each family -/
theorem br_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hQ : VIII10C.IsOrient M) (H : BR94Q B) {S : B → DQ B} (hS : IsSimples S) :
    ∃ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) ∧ BR94Z A S := by
  obtain ⟨A, s₀, e₀, S', he, hS', H⟩ := H
  exact ⟨A, s₀, e₀, he, ((unitProof_FAM B W M cs hQ).2 S' S hS' hS).2.2.2 A |>.1 H⟩

theorem unitProof_STABZF : UNIT_STABZF := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ H
  refine ⟨(unitProof_FAM B W M cs hQ).1, fun S hS => ?_⟩
  obtain ⟨A, s₀, e₀, he, H⟩ := br_all cs hQ H hS
  obtain ⟨h1, h2⟩ := unitProof_STABZ B W M cs hM hs χ hQ A s₀ e₀ he S hS H
  refine ⟨h1, fun c hc => ?_⟩
  let _ := c
  obtain ⟨m, -, Ξ, h3, h4⟩ := h2 c hc
  refine ⟨m, fun A' s₁ e₁ he' cA hcA => ?_, Ξ, h3, h4⟩
  let _ := cA
  obtain ⟨-, ⟨Θ⟩⟩ := (unitProof_ADE B W M cs hM hs hQ A' s₁ e₁ he').2 cA hcA
  exact ⟨Ξ.trans Θ⟩

theorem headline : HEADLINE := by
  intro B W _ _ M _ _ cs hM hs χ _ _ hQ H
  obtain ⟨h1, h2⟩ := unitProof_STABZF B W M cs hM hs χ hQ H
  refine ⟨h1, fun S hS => ?_⟩
  obtain ⟨⟨c, hc⟩, h3⟩ := h2 S hS
  obtain ⟨m, -, Ξ, h4, -⟩ := h3 c hc
  exact ⟨c, hc, m, Ξ, h4⟩

end STABFIN

end
