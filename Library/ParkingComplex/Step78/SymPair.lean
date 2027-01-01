/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step78.Basic
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main

@[expose] public section

/-!
# Adjacent pairs under the reflection

HAND PROOF. The theorem `pair_lemma` says: if the vertices `v` and `w` of the parking complex are adjacent in the mixed sense, then `S v` and `S R w`
are adjacent. The rule for a pair asks for a group element that moves the points to multiples of a fundamental weight and of an alternating product
applied to a fundamental weight; the length of the alternating product is the distance of the decorations. The proof is an earlier theorem that uses
the longest element `w_0`: it permutes the fundamental weights up to sign, and conjugation by it exchanges or keeps the two colour products. The file
supplies the inputs: the change of the distance under the maps, its parity, the colours of the labels, and the identities for `w_0` and alternating
products.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F78.SymPair

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY GramLabel IsFlip FlipConnected ClusterSpans LabelsAdjacent LabelsOfCluster RidgeReflection)

open HXT63 (ClusterPairwise BaseAdjacent)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Glue

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem ite_inst_eq {α : Sort*} {p : Prop} (h₁ h₂ : Decidable p) (x y : α) :
    @ite α p h₁ x y = @ite α p h₂ x y := by
  rw [Subsingleton.elim h₁ h₂]

theorem pair_lemma (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k)
    {v w : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) (hw : w ∈ verts (cpf cs χ)) (hadj : mixedAdj cs χ ω k v w) :
    mixedAdj cs χ ω k (Tmap χ Refl.S 1 v) (Tmap χ Refl.SR 1 w) := by
  have hDEC := HXT41.eq_kDec_of_isDecoration cs hM χ hk
  have hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) :=
    HXT41.levIdx_spec cs hM χ
  have hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p :=
    HXT41.levIdx_eq cs hM χ
  have hABS : ∀ {v w : CPFVtx B}, v.root ∈ aPos cs → w.root ∈ aPos cs →
      absDk χ k v w = ((levIdx χ w.root : ℤ) + 1 - (levIdx χ v.root : ℤ)).natAbs :=
    HXT43.absDk_eq cs χ k hDEC hSPEC
  exact HXT72.mixedAdj_tmap cs hM χ hω k
    (fun hv => (HXT70.tmapS_one cs χ hv).trans (congrArg (CPFVtx.mk _) (ite_inst_eq _ _ _ _)))
    (fun hw => (HXT70.tmapSR_one cs hM χ hw).trans (congrArg (CPFVtx.mk _) (ite_inst_eq _ _ _ _)))
    (fun hv hw => (HXT70.absDk_tmap cs hM χ (k := k) hk hv hw).trans (ite_inst_eq _ _ _ _))
    (HXT70.absDk_flip_range cs hM χ (k := k) hSPEC hLEV hABS)
    (HXT70.absDk_even_iff cs χ (k := k) hABS)
    (HXT70.colour_label cs χ hω hSPEC (HXT42.lev_even cs hM χ hω) (HXT42.lev_odd cs hM χ hω))
    (HXT71.longest_mul_longest cs) (HXT71.longest_omega cs hω) (HXT71.longest_conj_altProd cs hM χ)
    (HXT71.altProd_mul_longest cs hM χ) (HXT71.longest_mul_altProd cs hM χ) (HXT71.prod_omega cs χ hω)
    (HXT71.altProd_succ_omega cs χ hω) hv hw hadj

end Glue

end F78.SymPair
