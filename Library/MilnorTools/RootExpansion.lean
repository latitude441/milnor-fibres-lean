/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormB
public import Library.MilnorTools.PureMinusOne

@[expose] public section

/-!
# Each vector is a positive combination of a face of the cluster complex

HAND PROOF of `rootExpansion`.
1. Split the Coxeter system into its irreducible components, with the induced two-colourings (`component_presentation`).
2. For each component the part of `x` with the coordinates in this component is a combination, with positive coefficients, of the elements of one face of the cluster complex of the component (`gammaC_positive_expansion3`).
3. The union of these faces is a face of the cluster complex of the whole system (`boundary3_joins`). The sum of the parts is `x`, because each node is in exactly one component. So `x` is a positive combination of this union. The sum is formed by induction over the components (`boundary3_add`).

FIDELITY. This is a support file. It states no printed result. The Coxeter system is finite and can be reducible.
-/

namespace HXP1T23O5Aux

open HXRF.U22tAux

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq
  F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- Expand each component and take the union of the embedded faces. -/
theorem rootExpansion {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (x : B →₀ ℝ) :
    ∃ f ∈ F16.gammaC χ, RootRelint3 f x := by
  classical
  obtain ⟨P, hP, _⟩ := component_presentation cs χ
  let part (j : Fin P.r) := Finsupp.equivFunOnFinite.symm (fun i => x (P.e j i))
  choose face hface hexp using fun j => gammaC_positive_expansion3 (P.Q j) (part j)
  let faces (j : Fin P.r) := (face j).image (Finsupp.mapDomain (P.e j))
  let vec (j : Fin P.r) := Finsupp.mapDomain (P.e j) (part j)
  have hsum (s : Finset (Fin P.r)) : RootRelint3 (s.biUnion faces) (∑ j ∈ s, vec j) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert j s hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      exact boundary3_add (boundary3_map (P.e j) (hP.e_inj j) (hexp j)) ih
  refine ⟨_, boundary3_joins cs χ P hP face hface, ?_⟩
  have htotal : ∑ j, vec j = x := by
    ext b
    obtain ⟨j, k, rfl⟩ := hP.cov b
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · change Finsupp.mapDomain (P.e j) (part j) (P.e j k) = _
      rw [Finsupp.mapDomain_apply_of_injective (hP.e_inj j)]
      rfl
    · intro l _ hlj
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨i, hi⟩
      have he : (⟨l, i⟩ : Σ s, (P.Q s).B) = ⟨j, k⟩ := hP.inj hi
      exact hlj (congrArg Sigma.fst he)
    · simp
  exact htotal ▸ hsum Finset.univ

end HXP1T23O5Aux
