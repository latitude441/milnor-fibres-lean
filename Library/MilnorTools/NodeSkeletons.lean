/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemOfAll
public import Library.MilnorTools.FacetSkeleton

@[expose] public section

/-!
# Local coordinates and the local formula from the separate statements

HAND PROOF. Two statements are put into the form that the final step uses.
(1) `nodeS5_of`. The classes of the simple objects are a basis of `K_0`. With this basis, the theorem on the charges gives a homeomorphism `e` from an open neighbourhood of `σ` to an open set of `ℂ^B` with `e τ = (Z_τ(Y_i))_i`. So the charges of the `Y_i` are local coordinates at `σ`.
(2) `nodeG9loc_of`. The confluence statement gives, for each reachable collection `Y`, a vertex `s` and names `o` for which the coordinates of `Y` are the chart at `s`, and for which the matrix of `Y` is the matrix at `s`. The given family `q` is equal to the family of that statement, because this family is unique on the
reachable collections. With `s` and `o`, the statement on the cell gives the cell of `Ω[σ]` and the formula for the charges near `σ`.

FIDELITY. This is a support file. It states no printed result of the paper.  The statements on `K_0`, on the charges, on the confluence and on the cell are hypotheses of these two lemmas; they are proved in other files.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace OMHOMEO

open Topology Filter

open CLCHART (TropAtlas)

open BRCHART STABZ VIII10C.DG SMCD

section

variable {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- S5 with the basis of `K_0` from K2 gives the local coordinates -/
theorem nodeS5_of (h2 : SKEL.K2 B) (h5 : SKEL.S5 (DQ B) B) : NodeS5 B := fun Y σ hY hσ => by
  obtain ⟨⟨S, hS⟩, h⟩ := h2
  obtain ⟨b, -⟩ := (h S hS).2.1
  obtain ⟨α, e, -, -, h3, h4, -⟩ := h5 b Y hY σ hσ
  exact ⟨e, h3, fun σ' hσ' => funext fun i => h4 σ' hσ' i⟩

/-- G9a with a vertex from G6 gives the two clauses at each `σ` -/
theorem nodeG9loc_of (h6 : SKEL.G6 B) (h9 : SKEL.G9a B) {S : B → DQ B} (hS : ∀ i, IsSimpleAt i (S i)) {A : TropAtlas} {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j)
    {q : (B → DQ B) → A.X → B → ℝ} (hq : SKEL.IsCoord S A s₀ e₀ q) {Ω : StabBr B ≃ A.S} (hΩ : SKEL.IsOm S A q Ω) : NodeG9loc A S Ω := fun σ Y hY hσ => by
  obtain ⟨q₀, -, hu, hc⟩ := h6 S hS A s₀ e₀ he
  obtain ⟨s, o, h1, h2⟩ := hc Y hY
  have h3 : ∀ x i, q Y x i = x.1 s (o i) := fun x i => by rw [hu q hq Y hY]; exact h1 x i
  obtain ⟨h4, h5, h7⟩ := h9 S hS A s₀ e₀ he q hq Ω hΩ σ Y hY hσ s o h3 h2
  exact ⟨s, o, fun i j => (h2 i j).symm, ⟨h4, h5⟩, h7⟩

end

end OMHOMEO
