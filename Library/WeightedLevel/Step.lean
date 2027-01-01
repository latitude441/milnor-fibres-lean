/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.AlgebraicTopology.Singular.Excision
public import Library.ThirdParty.AlgebraicTopology.Singular.Contractible
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere
public import Library.ThirdParty.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import Mathlib.Algebra.Category.ModuleCat.Free
public import Library.WeightedLevel.Recog

public section

/-!
# One handle, seen from above

`Sph d s X`: `X` is simply connected, and `H_k(X; ℤ)` is 0 for `k ≥ 1`, `k ≠ d`, and free of rank `s` for `k = d`.
`step`: let `X = U ∪ V` with `U, V` open, `V` contractible, and `U ∩ V` of the type `Sph d 1`, `d ≥ 2`. If `X` is `Sph d s`, then `U` is `Sph d (s + 1)`.

HAND PROOF. `U` is connected: a separation of `U` has `U ∩ V` on one side, so it separates `X`. By van Kampen `π_1(U) * π_1(V) = π_1(X) = 1`. By
excision `H_{k+1}(X, U) = H_{k+1}(V, U ∩ V) = H_k(U ∩ V)` for `k ≥ 1`. The exact sequence of `(X, U)` gives the rest; in degree `d` it is
`0 → ℤ → H_d(U) → H_d(X) → 0`.
-/

noncomputable section
open CategoryTheory Limits AlgebraicTopology TauCeti Set Topology

namespace WLevel

/-- integral homology -/
abbrev HH (k : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ := (TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) k

/-- simply connected with the integral homology of a wedge of `s` spheres of dimension `d` -/
structure Sph (d s : ℕ) (X : Type) [TopologicalSpace X] : Prop where
  sc : SimplyConnectedSpace X
  zero : ∀ k, 1 ≤ k → k ≠ d → IsZero (HH k X)
  free : Module.Free ℤ (HH d X)
  fin : Module.Finite ℤ (HH d X)
  rk : Module.finrank ℤ (HH d X) = s

theorem HH_iso (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) : Nonempty (HH k X ≅ HH k Y) :=
  ⟨e.singularHomologyIso (ModuleCat.of ℤ ℤ) k⟩

theorem sc_of {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X) [Subsingleton (FundamentalGroup X x)] : SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y γ => ?_⟩
  have h : Subsingleton (FundamentalGroup X y) := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y).symm.toEquiv.subsingleton
  have h2 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y)) := Subsingleton.elim _ _
  exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h2)

theorem Sph.of_he {d s : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : Sph d s X) (e : ContinuousMap.HomotopyEquiv X Y) : Sph d s Y := by
  have h1 := h.sc; have h2 := h.free; have h3 := h.fin
  obtain ⟨i⟩ := HH_iso d e
  exact ⟨e.symm.simplyConnectedSpace, fun k h1 h2 => (h.zero k h1 h2).of_iso (HH_iso k e).some.symm, Module.Free.of_equiv i.toLinearEquiv,
    Module.Finite.equiv i.toLinearEquiv, by rw [← h.rk]; exact i.toLinearEquiv.finrank_eq.symm⟩

theorem HH_contr (k : ℕ) (hk : k ≠ 0) (X : Type) [TopologicalSpace X] [ContractibleSpace X] : IsZero (HH k X) :=
  isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ) (TopCat.of X) hk

theorem Sph.contr {d : ℕ} (hd : d ≠ 0) (X : Type) [TopologicalSpace X] [ContractibleSpace X] : Sph d 0 X := by
  have h := ModuleCat.subsingleton_of_isZero (HH_contr d hd X)
  exact ⟨inferInstance, fun k h1 _ => HH_contr k (by omega) X, inferInstance, inferInstance, Module.finrank_zero_of_subsingleton⟩

theorem u_conn {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hI : IsPreconnected (U ∩ V)) : IsPreconnected U := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hs hd
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → U ⊆ u ∪ v → U ∩ (u ∩ v) = ∅ → U ∩ V ⊆ u → U ⊆ u ∨ U ⊆ v := by
    intro u v hu hv hs hd h1
    have h2 := (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_univ (α := X))) ((U ∩ u) ∪ V) (U ∩ v) ((hU.inter hu).union hV) (hU.inter hv)
      (fun x _ => by
        rcases (hUV ▸ mem_univ x : x ∈ U ∪ V) with h | h
        · rcases hs h with h3 | h3
          · exact Or.inl (Or.inl ⟨h, h3⟩)
          · exact Or.inr ⟨h, h3⟩
        · exact Or.inl (Or.inr h))
      (by
        rw [univ_inter, eq_empty_iff_forall_notMem]
        rintro x ⟨h3 | h3, h4⟩
        · exact (hd ▸ ⟨h4.1, h3.2, h4.2⟩ : x ∈ (∅ : Set X))
        · exact (hd ▸ ⟨h4.1, h1 ⟨h4.1, h3⟩, h4.2⟩ : x ∈ (∅ : Set X)))
    rcases h2 with h2 | h2
    · left
      intro x hx
      rcases h2 (mem_univ x) with h3 | h3
      · exact h3.2
      · exact h1 ⟨hx, h3⟩
    · right
      exact fun x _ => (h2 (mem_univ x)).2
  rcases (isPreconnected_iff_subset_of_disjoint.1 hI) u v hu hv (inter_subset_left.trans hs)
    (by rw [eq_empty_iff_forall_notMem]; rintro x ⟨h1, h2⟩; exact (hd ▸ ⟨h1.1, h2⟩ : x ∈ (∅ : Set X))) with h | h
  · exact key u v hu hv hs hd h
  · exact (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h).symm

theorem step {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [hVc : ContractibleSpace V] {d s : ℕ} (hd : 2 ≤ d) (hI : Sph d 1 (Subtype.val ⁻¹' U : Set V)) (hX : Sph d s X) : Sph d (s + 1) U := by
  let R := ModuleCat.of ℤ ℤ
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) U
  let Q : TopPair.{0} := TopPair.interPair (X := TopCat.of X) V U
  have ex : ∀ k, Nonempty (Q.singularHomology R k ≅ P.singularHomology R k) := fun k => by
    have := TopPair.isIso_singularHomologyMap_excisionMap R V U (by rw [hU.interior_eq, hV.interior_eq, union_comm]; exact hUV) k (X := TopCat.of X)
    exact ⟨asIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) V U) R k)⟩
  have rel0 : ∀ k, 1 ≤ k → k ≠ d → IsZero (P.singularHomology R (k + 1)) := fun k h1 h2 => by
    have h3 := (Q.singularHomology_exact_relative R (k + 1) k).isZero_of_both_zeros
      ((HH_contr (k + 1) (by omega) V).eq_of_src _ _) ((hI.zero k h1 h2).eq_of_tgt _ _)
    exact IsZero.of_iso h3 (ex (k + 1)).some.symm
  have relT : Nonempty (P.singularHomology R (d + 1) ≅ HH d (Subtype.val ⁻¹' U : Set V)) := by
    have m : Mono (Q.singularHomologyδ R (d + 1) d) :=
      (Q.singularHomology_exact_relative R (d + 1) d).mono_g ((HH_contr (d + 1) (by omega) V).eq_of_src _ _)
    have e : Epi (Q.singularHomologyδ R (d + 1) d) :=
      (Q.singularHomology_exact_subspace R (d + 1) d).epi_f ((HH_contr d (by omega) V).eq_of_tgt _ _)
    have i : IsIso (Q.singularHomologyδ R (d + 1) d rfl) := isIso_of_mono_of_epi _
    exact ⟨(ex (d + 1)).some.symm ≪≫ @asIso _ _ _ _ (Q.singularHomologyδ R (d + 1) d rfl) i⟩
  have hz : ∀ k, 1 ≤ k → k ≠ d → IsZero (HH k U) := fun k h1 h2 =>
    (P.singularHomology_exact_subspace R (k + 1) k).isZero_of_both_zeros ((rel0 k h1 h2).eq_of_src _ _) ((hX.zero k h1 h2).eq_of_tgt _ _)
  -- the degree `d`
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk _ _ (P.singularHomologyδ_comp R (d + 1) d)
  have hS : S.ShortExact := by
    have m : Mono S.f := (P.singularHomology_exact_relative R (d + 1) d).mono_g ((hX.zero (d + 1) (by omega) (by omega)).eq_of_src _ _)
    have e : Epi S.g := by
      obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
      exact (P.singularHomology_exact_space R (c + 1)).epi_f ((rel0 c (by omega) (by omega)).eq_of_tgt _ _)
    exact ⟨P.singularHomology_exact_subspace R (d + 1) d⟩
  obtain ⟨i⟩ := relT
  have a1 := hI.free; have a2 := hI.fin; have a3 := hX.free; have a4 := hX.fin
  have b1 : Module.Free ℤ S.X₁ := Module.Free.of_equiv i.symm.toLinearEquiv
  have b2 : Module.Finite ℤ S.X₁ := Module.Finite.equiv i.symm.toLinearEquiv
  have b3 : Module.Free ℤ S.X₃ := a3
  have b4 : Module.Finite ℤ S.X₃ := a4
  have c1 : Module.Free ℤ S.X₂ := ModuleCat.free_shortExact hS
  have r1 : Module.finrank ℤ S.X₁ = 1 := by rw [i.toLinearEquiv.finrank_eq]; exact hI.rk
  have c3 : Module.finrank ℤ S.X₂ = 1 + s := ModuleCat.free_shortExact_finrank_add hS r1 hX.rk
  have c2 : Module.Finite ℤ S.X₂ := Module.finite_of_finrank_pos (by omega)
  -- the fundamental group
  have sX := hX.sc; have sI := hI.sc
  have hJ : IsSimplyConnected (U ∩ V) := by
    have h1 : (Subtype.val '' (Subtype.val ⁻¹' U : Set V)) = U ∩ V := (Subtype.image_preimage_coe V U).trans (inter_comm _ _)
    rw [← h1]
    exact Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.2 sI
  have hUc : IsPathConnected U := by
    refine hU.isConnected_iff_isPathConnected.1 ⟨hJ.nonempty.mono inter_subset_left, ?_⟩
    exact u_conn hU hV hUV hJ.isPathConnected.isConnected.isPreconnected
  have hVp : IsPathConnected V := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have sU : SimplyConnectedSpace U := by
    obtain ⟨x, hx⟩ := hJ.nonempty
    have hpc : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hUc
    have bij := TauCeti.vanKampenLift_bijective (by rw [hU.interior_eq, hV.interior_eq]; exact hUV) hUc hVp hJ hx.1 hx.2
    have h1 : Subsingleton (FundamentalGroup U ⟨x, hx.1⟩) := ⟨fun a b => by
      refine Monoid.Coprod.inl_injective (N := FundamentalGroup V ⟨x, hx.2⟩) (bij.1 ?_)
      exact Subsingleton.elim _ _⟩
    exact sc_of (⟨x, hx.1⟩ : U)
  exact ⟨sU, hz, c1, c2, by rw [add_comm]; exact c3⟩

end WLevel
end
end
