/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.FaceXSubInv

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A list of the pairs (cluster, group element)

HAND PROOF. `listing_exists`: the pairs of a cluster and a group element `w` are a finite set. Order them lexicographically by the length of `w`, the index of
`w` in a fixed list of the group, and the sorted ranks of the elements of the cluster. The ranks are injective on the labels, so different pairs have different
codes. List the pairs in increasing order of the codes. Each pair occurs once, the lengths do not decrease, and for one `w` the clusters come in their order.

`WF` is the pointwise stabilizer that the other files use.

FIDELITY. Support file: it states no printed result of a paper.
-/

namespace P1C53B

open F1 F16 FUSS P1OF

open Classical in
/-- `W_f` (Section 4.3): the pointwise stabiliser of `λ(f)`. -/
noncomputable def WF {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : Finset W :=
  letI : Fintype W := Fintype.ofFinite W
  Finset.univ.filter fun w => ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs w (lamL χ a) = lamL χ a

end P1C53B

namespace HXP1C53BAux

open F1 F16 FUSS P1OF F16.Glue

open scoped BigOperators

set_option maxHeartbeats 1200000

set_option maxRecDepth 16000

section Listing

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)

omit [DecidableEq B] in
private theorem listing_exists (hρ : IsLabOrd cs χ m ρ) :
    ∃ N Cs zs, IsPaperList cs χ m ρ N Cs zs := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let K := (gammaP χ m).filter (IsCl χ m)
  let P := K ×ˢ (Finset.univ : Finset W)
  let rank := Fintype.equivFin W
  let code (p : ↥P) := cs.length p.val.2 :: (rank p.val.2).val ::
    (p.val.1.image ρ).sort (· ≤ ·)
  have cluster (p : ↥P) : IsCl χ m p.val.1 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp p.property).1).2
  have labs (p : ↥P) : p.val.1 ∈ (labelsM cs m).powerset :=
    (Finset.mem_filter.mp (cluster p).1).1
  have hinj : Function.Injective code := by
    intro p q he
    obtain ⟨_, es⟩ := List.cons.inj he
    obtain ⟨ew, ec⟩ := List.cons.inj es
    apply Subtype.ext
    apply Prod.ext
    · apply Finset.image_injOn_powerset_of_injOn hρ.1 (labs p) (labs q)
      simpa using congrArg List.toFinset ec
    · exact rank.injective (Fin.ext ew)
  let _ : LinearOrder ↥P := LinearOrder.lift' code hinj
  let N := (Finset.univ : Finset ↥P).card
  let seq := (Finset.univ : Finset ↥P).orderEmbOfFin (k := N) rfl
  let pair (i : ℕ) := if h : i < N then (seq ⟨i, h⟩).val else (∅, 1)
  have get (i : ℕ) (hi : i < N) : pair i = (seq ⟨i, hi⟩).val := by simp [pair, hi]
  refine ⟨N, fun i => (pair i).1, fun i => (pair i).2, ?_, ?_, ?_, ?_⟩
  · intro i hi
    change IsCl χ m (pair i).1
    rw [get i hi]
    exact cluster _
  · intro C z hC
    have hp : (C,z) ∈ P := Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hC.1, hC⟩, Finset.mem_univ _⟩
    have hp' : (⟨(C,z),hp⟩ : ↥P) ∈ Set.range seq := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_univ _
    obtain ⟨i, ei⟩ := hp'
    exact ⟨i, i.isLt, congrArg Prod.fst ((get i i.isLt).trans (congrArg Subtype.val ei)),
      congrArg Prod.snd ((get i i.isLt).trans (congrArg Subtype.val ei))⟩
  · intro i hi j hj eC ez
    change (pair i).1 = (pair j).1 at eC
    change (pair i).2 = (pair j).2 at ez
    rw [get i hi, get j hj] at eC ez
    exact congrArg Fin.val (seq.injective (Subtype.ext (Prod.ext eC ez)))
  · intro i j hij hj
    have hi := hij.trans hj
    change cs.length (pair i).2 ≤ cs.length (pair j).2 ∧
      ((pair i).2 = (pair j).2 → lexLt ρ (pair i).1 (pair j).1)
    rw [get i hi, get j hj]
    let p := seq ⟨i, hi⟩
    let q := seq ⟨j, hj⟩
    have lt : code p < code q := seq.strictMono (show (⟨i, hi⟩ : Fin N) < ⟨j, hj⟩ from hij)
    have lex : List.Lex (· < ·) (code p) (code q) := List.lex_lt.mpr lt
    change cs.length p.val.2 ≤ cs.length q.val.2 ∧
      (p.val.2 = q.val.2 → lexLt ρ p.val.1 q.val.1)
    constructor
    · have first {a b : ℕ} {s t : List ℕ} (h : List.Lex (· < ·) (a :: s) (b :: t)) :
          a ≤ b := by cases h with | rel h => exact h.le | cons _ => rfl
      exact first lex
    · intro ez
      dsimp only [code] at lex
      rw [ez] at lex
      exact List.lex_cons_iff.mp (List.lex_cons_iff.mp lex)

end Listing

end HXP1C53BAux
