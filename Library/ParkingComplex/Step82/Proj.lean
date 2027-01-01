/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step82.Basic
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Tool41.Main
public import Library.ParkingComplex.Tool42.Main
public import Library.ParkingComplex.Tool43.Main
public import Library.ParkingComplex.Tool62.Main
public import Library.ParkingComplex.Tool63.Main
public import Library.ParkingComplex.Tool64.Main
public import Library.ParkingComplex.Tool77.Main
public import Library.ParkingComplex.Tool90.Main

@[expose] public section

/-!
# Facts on levels, clusters and labels

HAND PROOF. The theorem joins five facts for each irreducible system. (1) Each almost positive root has exactly one level between `0` and `h + 1`. (2)
Two different roots of equal or neighbour levels are compatible. (3) A root `a` of the top level `h + 1` and a root `b` of the level `0` are
compatible: the rotation `R` sends them to the levels `1` and `2`, which are neighbours, so `R a` and `R b` are compatible by (2), and compatibility
is symmetric and does not change under `R`. (4) The vectors `x_a` of a cluster span the space; this uses `B(x_a, b) = 0` for pairs in a cluster and
the size `n` of a cluster. (5) The label of a root `b` over a cluster has the coefficients `± g_a` in the vectors `x_a`, where the `g_a` are the
coefficients of `b` in the roots of the cluster, lifted at the window, and the sign is `-` for the lifted roots. The facts (1), (2), (4) and (5) are
references to earlier files, with their inputs supplied here.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F82.Proj

open F1 F16 F82

open scoped Polynomial

theorem projAll_holds : ProjAll := by
  intro B W _ _ M _ _ cs hM χ
  have hPW : ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
      p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q →
        CoxeterMatrix.geometricForm M (xv χ a) b = 0 :=
    fun C hC a b ha hb hab p q hp hqp hap hbq =>
      HXT62.cluster_pairwise cs hM χ C hC a b ha hb hab p q hp hqp hap hbq
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  ·
    exact fun ha => HXT41.levIdx_spec cs hM χ ha
  ·
    exact fun hp ha => HXT41.levIdx_eq cs hM χ hp ha
  ·
    exact fun hp hqp hpq ha hb hab => HXT90.compat_of_lev_adj cs hM χ hp hqp hpq ha hb hab
  ·
    intro a b ha hb
    have hh : 0 < χ.order := orderOf_pos _
    have L1 := F72.Rot.levelsL1_of cs hM χ
    have haP : a ∈ aPos cs := L1.1 (χ.order + 1) le_rfl ha
    have hbP : b ∈ aPos cs := L1.1 0 (Nat.zero_le _) hb
    have hRa : Rphi χ a ∈ lev χ 1 := by
      have himg := L1.2.2 (χ.order + 1) le_rfl
      have h1 : (χ.order + 1 + 2) % (χ.order + 2) = 1 := by
        rw [show χ.order + 1 + 2 = 1 + (χ.order + 2) by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1] at himg
      rw [← himg]
      exact Set.mem_image_of_mem _ ha
    have hRb : Rphi χ b ∈ lev χ 2 := by
      have himg := L1.2.2 0 (Nat.zero_le _)
      have h2 : (0 + 2) % (χ.order + 2) = 2 := Nat.mod_eq_of_lt (by omega)
      rw [h2] at himg
      rw [← himg]
      exact Set.mem_image_of_mem _ hb
    have hRaP : Rphi χ a ∈ aPos cs := L1.1 1 (by omega) hRa
    have hRbP : Rphi χ b ∈ aPos cs := L1.1 2 (by omega) hRb
    have hne : Rphi χ b ≠ Rphi χ a := by
      intro heq
      have e2 := HXT41.levIdx_eq cs hM χ (show 2 ≤ χ.order + 1 by omega) hRb
      have e1 := HXT41.levIdx_eq cs hM χ (show 1 ≤ χ.order + 1 by omega) hRa
      rw [heq] at e2
      omega
    have hC : Compat χ (Rphi χ b) (Rphi χ a) :=
      HXT90.compat_of_lev_adj cs hM χ (show 2 ≤ χ.order + 1 by omega) (show 1 ≤ 2 by omega)
        (show 2 ≤ 1 + 1 by omega) hRb hRa hne
    have hC' : Compat χ (Rphi χ a) (Rphi χ b) := ((F49.compat_c1 cs χ).1 _ hRbP _ hRaP).1 hC
    exact ((F72.Rot.compat_rot cs hM χ a haP).2 b hbP).1.mpr hC'
  ·
    have hPURE : ClusterPure χ := by
      intro C hC
      obtain ⟨-, g, hg, hCg, hgc⟩ := F60.gamma_pure cs χ C hC.1
      rw [hC.2 g hg hCg]
      exact hgc
    exact HXT64.clusterSpans_of_pure cs hM χ hPW hPURE
  ·
    intro C hC b p g hb
    exact HXT77.labelY_window cs χ (fun ha => HXT41.levIdx_spec cs hM χ ha)
      (fun C hC a ha p θ hp hpθ hap => HXT63.chain_fix_low cs hM χ hPW C hC a ha p θ hp hpθ hap)
      (fun C hC a ha p θ hp hθp hap => HXT63.chain_fix_high cs hM χ hPW C hC a ha p θ hp hθp hap)
      C hC b p g hb

end F82.Proj
