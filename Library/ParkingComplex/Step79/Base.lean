/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step79.Basic
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main
public import Library.ParkingComplex.Tool62.Main
public import Library.ParkingComplex.Tool63.Main
public import Library.ParkingComplex.Tool64.Main

@[expose] public section

/-!
# Facts on levels, clusters and adjacent pairs

HAND PROOF. The file restates facts of earlier files as inputs for this folder. Each almost positive root has exactly one level between `0` and `h +
1`. For roots `a`, `b` the pair `(a, g x_a)`, `(b, g' x_b)` is adjacent exactly when some group element sends `x_a` to `g x_a` and `c^ε x_b` to `g'
x_b`, with `ε = 1` if the level of `a` is at least two higher than that of `b`, and `0` if not. For different roots `a`, `b` of a cluster, with the
level of `b` not higher, `B(x_a, b) = 0`. The partial products of the reflections of a cluster fix the vectors `x_a` of the lower levels
(`chainFixLow`) or of the higher levels (`chainFixHigh`). A cluster has `n` elements, and its vectors `x_a` span the space.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F79.Base

open F1 F16 F74 F76

open HXT41 (levIdx kDec)

open HXT61 (chainU chainV labelY ClusterSpans)

open HXT64 (ClusterPure)

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section U3

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- `hSPEC` (`levIdx_spec`): an almost positive root has level `≤ h + 1` and lies in its level. -/
theorem spec (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a) :=
  fun ha => HXT41.levIdx_spec cs hM χ ha

/-- `hLEV` (`levIdx_eq`): a root of level `p ≤ h + 1` has `levIdx = p`. -/
theorem levEq (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p :=
  fun hp ha => HXT41.levIdx_eq cs hM χ hp ha

/-- `hMIX` (`mixedAdj_iff`, its inputs from `eq_kDec_of_isDecoration` / `levIdx_spec` and `lev_even` / `lev_odd`): the rule in belt form. -/
theorem mixIff (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) :
    ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      (mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
          ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ ↔
        ∃ u : W, CoxeterSystem.geometricRepresentation cs u (xv χ a) =
            CoxeterSystem.geometricRepresentation cs g (xv χ a) ∧
          CoxeterSystem.geometricRepresentation cs u
              (CoxeterSystem.geometricRepresentation cs
                ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)) =
            CoxeterSystem.geometricRepresentation cs g' (xv χ b)) :=
  fun ha hb g g' => HXT43.mixedAdj_iff cs χ hω k (HXT41.eq_kDec_of_isDecoration cs hM χ hk)
    (fun ha' => HXT41.levIdx_spec cs hM χ ha') (fun {_} hm {_} ha' => HXT42.lev_even cs hM χ hω hm ha')
    (fun {_} hm {_} ha' => HXT42.lev_odd cs hM χ hω hm ha') ha hb g g'

/-- `hPW` (`cluster_pairwise`; the named hypothesis `ClusterPairwise`, written out). -/
theorem pairwise (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
      p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ a) b = 0 :=
  fun C hC a b ha hb hab p q hp hqp hap hbq => HXT62.cluster_pairwise cs hM χ C hC a b ha hb hab p q hp hqp hap hbq

/-- `hCFL` (`chain_fix_low`). -/
theorem chainFixLow (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → p ≤ θ →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a :=
  fun C hC a ha p θ hp hpθ hap => HXT63.chain_fix_low cs hM χ (pairwise cs hM χ) C hC a ha p θ hp hpθ hap

/-- `hCFH` (`chain_fix_high`). -/
theorem chainFixHigh (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) :
    ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ p θ : ℕ, p ≤ χ.order + 1 → θ < p →
      a ∈ lev χ p → CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a :=
  fun C hC a ha p θ hp hθp hap => HXT63.chain_fix_high cs hM χ (pairwise cs hM χ) C hC a ha p θ hp hθp hap

theorem clusterPure (cs : CoxeterSystem M W) (χ : Bicolouring cs) : ClusterPure χ := by
  intro C hC
  obtain ⟨-, g, hg, hCg, hgc⟩ := F60.gamma_pure cs χ C hC.1
  rw [hC.2 g hg hCg]
  exact hgc

/-- `hCS` (`clusterSpans_of_pure` with `hPW` and `hPURE`): the labels of every cluster span `V`. -/
theorem clusterSpans (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) : ClusterSpans χ :=
  HXT64.clusterSpans_of_pure cs hM χ (pairwise cs hM χ) (clusterPure cs χ)

end U3

end F79.Base
