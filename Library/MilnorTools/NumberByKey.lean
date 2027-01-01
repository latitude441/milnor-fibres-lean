/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step1.Basic
public import Library.MilnorTools.RelVanishIffInclusion

@[expose] public section

/-!
# Relative shellability from pieces with intervals

HAND PROOF. A complex `U` with a subcomplex `O` is covered by pieces. Each piece `i` has facets `F` with a subset `τ_i(F) ⊆ F`, a distance `rk i` from a base chart, and an order function `val i`. The hypotheses are: each new face `S` (in `U`, not in `O`) is owned by a piece; it is then in a facet `Fac_i(S)` of the piece; the faces owned by the piece `i` with the facet `F` are exactly the sets
between `τ_i(F)` and `F`; if a facet of another piece contains `S`, that piece is strictly farther; and `Fac_i(S)` has the largest value among the facets of its piece that contain `S`.
Order all the pairs (piece, facet) by the distance, then by the piece, then by decreasing value; ties are broken in any way (`numberByKey`: a finite set can be numbered such that the numbers increase with a given key). By the last two hypotheses, `Fac_i(S)` is the first facet in this order that contains the owned face `S`. So for `S ⊆ F`: the face `S` is new and is in no earlier facet
exactly when `τ(F) ⊆ S`. This is the condition of a relative shelling with the restriction sets `τ(F)`. The set `τ(F)` is not empty, because otherwise the empty face would be new, and it is in `O`. Each face of `U` is in `O` or in a facet of the list, by the covering hypothesis.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace TASM

open F1

/-- PIECE DATA of a pair `(U, O)` in dimension `d`, indexed by the pieces `i : ι` (piece `i` lies over a chart; `rk i` is the distance of its chart from
the base chart): `Fs i` the facets of piece `i`, `τ i F ⊆ F`, `Own i S`: the new face `S` is a cell of piece `i` in no descent wall, `Fac i S` its facet,
`val i F` the value of the order function. -/
structure PieceData {V : Type*} [LinearOrder V] {ι : Type*} (U O : Finset (Finset V)) (d : ℤ) (rk : ι → ℕ) (Fs : ι → Finset (Finset V))
    (τ : ι → Finset V → Finset V) (val : ι → Finset V → ℝ) (Own : ι → Finset V → Prop) (Fac : ι → Finset V → Finset V) : Prop where
  /-- the facets are faces of `U` with `d + 1` vertices, and `τ i F ⊆ F` -/
  facet : ∀ i, ∀ F ∈ Fs i, F ∈ U ∧ (F.card : ℤ) = d + 1 ∧ τ i F ⊆ F
  /-- every new face is owned by a piece -/
  cover : ∀ S ∈ U, S ∉ O → ∃ i, Own i S
  /-- an owned face is new, and `Fac i S` is a facet of the piece that contains it -/
  own : ∀ i S, Own i S → S ∉ O ∧ Fac i S ∈ Fs i ∧ S ⊆ Fac i S
  /-- the faces owned by piece `i` with facet `F` are exactly the sets between `τ i F` and `F` -/
  interval : ∀ i, ∀ F ∈ Fs i, ∀ S ⊆ F, (τ i F ⊆ S ↔ Own i S ∧ Fac i S = F)
  /-- another piece with a facet that contains an owned face lies over a chart strictly farther from the base -/
  far : ∀ i S, Own i S → ∀ j, ∀ F ∈ Fs j, S ⊆ F → j = i ∨ rk i < rk j
  /-- `Fac i S` has the largest value among the facets of the piece that contain `S` -/
  first : ∀ i S, Own i S → ∀ F ∈ Fs i, S ⊆ F → F ≠ Fac i S → val i F < val i (Fac i S)

def UNIT_TASM.{u, v} : Prop :=
  ∀ (V : Type u) [LinearOrder V] (ι : Type v) [Finite ι] (U O : Finset (Finset V)) (d : ℤ) (rk : ι → ℕ) (Fs : ι → Finset (Finset V))
    (τ : ι → Finset V → Finset V) (val : ι → Finset V → ℝ) (Own : ι → Finset V → Prop) (Fac : ι → Finset V → Finset V),
    IsComplex U → IsComplex O → O ⊆ U → PieceData U O d rk Fs τ val Own Fac → RELSH.RelShellable U O d

end TASM

namespace HXTASMAux

/-- Number finite entries in increasing key order. An arbitrary finite numbering breaks ties. -/
theorem numberByKey {α K : Type*} [Fintype α] [LinearOrder K] (key : α → K) :
    ∃ pos : α ≃ Fin (Fintype.card α), ∀ a b, key a < key b → pos a < pos b := by
  classical
  let tie := Fintype.equivFin α
  let tagged (a : α) : K ×ₗ Fin (Fintype.card α) := toLex (key a, tie a)
  have inj : Function.Injective tagged := by
    intro a b h
    exact tie.injective (congrArg (fun t : K ×ₗ Fin (Fintype.card α) => (ofLex t).2) h)
  let : LinearOrder α := LinearOrder.lift' tagged inj
  let e := Fintype.orderIsoFinOfCardEq α rfl
  refine ⟨e.symm.toEquiv, fun a b h => ?_⟩
  apply e.symm.strictMono
  change tagged a < tagged b
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

end HXTASMAux

theorem TASM.unitProof_TASM : TASM.UNIT_TASM := by
  classical
  intro V _ ι _ U O d rk Fs τ val Own Fac hU hO hOU data
  let : Fintype ι := Fintype.ofFinite ι
  let E := (i : ι) × ↥(Fs i)
  let N := Fintype.card E
  let key (a : E) : ℕ ×ₗ Fin (Fintype.card ι) ×ₗ ℝ :=
    toLex (rk a.1, toLex (Fintype.equivFin ι a.1, -val a.1 a.2.val))
  obtain ⟨pos, hpos⟩ := HXTASMAux.numberByKey key
  let chosen (i : ι) (S : Finset V) (h : Own i S) : E :=
    ⟨i, ⟨Fac i S, (data.own i S h).2.1⟩⟩
  have earliest (i : ι) (S : Finset V) (h : Own i S) (a : E) (hs : S ⊆ a.2.val) :
      a = chosen i S h ∨ pos (chosen i S h) < pos a := by
    rcases a with ⟨j, F, hF⟩
    rcases data.far i S h j F hF hs with heq | hr
    · subst j
      by_cases he : F = Fac i S
      · subst F
        exact Or.inl rfl
      · apply Or.inr
        apply hpos
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl,
          Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, neg_lt_neg (data.first i S h F hF hs he)⟩)⟩)
    · apply Or.inr
      apply hpos
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl hr)
  have intervalAt (a : E) (S : Finset V) (hs : S ⊆ a.2.val) :
      (S ∉ O ∧ ∀ b : E, pos b < pos a → ¬ S ⊆ b.2.val) ↔ τ a.1 a.2.val ⊆ S := by
    constructor
    · rintro ⟨hnew, hbefore⟩
      have hSU := hU.2 _ (data.facet a.1 _ a.2.property).1 S hs
      obtain ⟨i, h⟩ := data.cover S hSU hnew
      rcases earliest i S h a hs with rfl | hlt
      · exact (data.interval i _ (data.own i S h).2.1 S hs).mpr ⟨h, rfl⟩
      · exact (hbefore _ hlt (data.own i S h).2.2).elim
    · intro hτ
      obtain ⟨h, he⟩ := (data.interval a.1 _ a.2.property S hs).mp hτ
      have ha : chosen a.1 S h = a := by
        rcases a with ⟨i, F, hF⟩
        change Fac i S = F at he
        subst F
        rfl
      refine ⟨(data.own _ _ h).1, fun b hb hSb => ?_⟩
      rcases earliest a.1 S h b hSb with heq | hlt
      · exact (ne_of_lt hb) (congrArg pos (heq.trans ha))
      · rw [ha] at hlt
        exact (not_lt_of_gt hb) hlt
  let Fc (k : ℕ) : Finset V := if hk : k < N then (pos.symm ⟨k, hk⟩).2.val else ∅
  let T (k : ℕ) : Finset V :=
    if hk : k < N then τ (pos.symm ⟨k, hk⟩).1 (pos.symm ⟨k, hk⟩).2.val else ∅
  have hFc (a : E) : Fc (pos a).val = a.2.val := by
    calc
      Fc (pos a).val = (pos.symm (pos a)).2.val := dite_eq_left (pos a).isLt
      _ = a.2.val := congrArg (fun b : E => b.2.val) (pos.symm_apply_apply a)
  have hT (a : E) : T (pos a).val = τ a.1 a.2.val := by
    calc
      T (pos a).val = τ (pos.symm (pos a)).1 (pos.symm (pos a)).2.val :=
        dite_eq_left (pos a).isLt
      _ = τ a.1 a.2.val := congrArg (fun b : E => τ b.1 b.2.val) (pos.symm_apply_apply a)
  refine ⟨N, Fc, T, hU, hO, hOU, ?_, ?_⟩
  · intro k hk
    let a := pos.symm ⟨k, hk⟩
    have ha : (pos a).val = k := congrArg Fin.val (pos.apply_symm_apply ⟨k, hk⟩)
    rw [← ha, hFc, hT]
    obtain ⟨_, hcard, hsub⟩ := data.facet a.1 _ a.2.property
    refine ⟨hcard, ?_, hsub, ?_⟩
    · by_contra hempty
      have he := Finset.not_nonempty_iff_eq_empty.mp hempty
      have hi := (data.interval a.1 _ a.2.property ∅ (Finset.empty_subset _)).mp
        (by rw [he])
      exact (data.own _ _ hi.1).1 hO.1
    · intro S hs
      rw [← intervalAt a S hs]
      apply and_congr_right
      intro _
      constructor
      · intro h b hb
        simpa only [hFc] using h (pos b).val hb
      · intro h j hj
        let b := pos.symm ⟨j, lt_trans hj (pos a).isLt⟩
        have hb : (pos b).val = j := congrArg Fin.val (pos.apply_symm_apply _)
        have hlt : pos b < pos a := (show (pos b).val < (pos a).val by simpa only [hb] using hj)
        rw [← hb, hFc]
        exact h b hlt
  · intro S
    constructor
    · intro hSU
      by_cases hSO : S ∈ O
      · exact Or.inl hSO
      · obtain ⟨i, h⟩ := data.cover S hSU hSO
        let a := chosen i S h
        refine Or.inr ⟨(pos a).val, (pos a).isLt, ?_⟩
        rw [hFc]
        exact (data.own i S h).2.2
    · rintro (hSO | ⟨k, hk, hs⟩)
      · exact hOU hSO
      · let a := pos.symm ⟨k, hk⟩
        have he : Fc k = a.2.val := dite_eq_left hk
        exact hU.2 _ (data.facet a.1 _ a.2.property).1 _ (he ▸ hs)
