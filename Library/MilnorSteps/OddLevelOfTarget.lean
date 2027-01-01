/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Topology.CWComplex.Classical.Subcomplex
public import Mathlib
public import Library.MilnorTools.ThreadedCycles
public import Library.MilnorSteps.PropHighstage
public import Library.MilnorSteps.CancelLemma

@[expose] public section

/-!
# The equivalence from free summands in the target only

HAND PROOF. The aim is to extend a `G`-map stage by stage over the orbit types to a `G`-homotopy equivalence `X → Lv f`. (1) `exists_delta_target`: `f : X → Y` is a cellular `N`-map of free relative complexes that is an isomorphism in homology on the subcomplexes, and `p + 1` is the top dimension. By Schanuel's lemma the cellular chain modules make the two top homology modules stably isomorphic. If the module of `Y` has two free summands, cancellation (`top_alg_target`) gives an isomorphism, and it
can be chosen as the map of `f` plus a map that factors through the top cells. (2) `core_target`: extend the given map on the subcomplex over the lower skeleta, and change it on the free top cells by (1). The result is a map that is bijective in homology between simply connected complexes, so it is a homotopy equivalence. (3) `conestable_target`, `stage_target`: the same for `H`-fixed points with the group `N(H)/H`, where the points with a larger stabiliser are the subcomplex. (4) `reg2_ge`: an
equivariant homotopy equivalence carries the free summands along. (5) `reduction_target`: replace the level set by a simplicial complex, with the fixed sets wedges of spheres of the same number in source and target. The stages for a fixed space of dimension 2 are the hypothesis `O1`, for dimension at least 3 they follow from (3), and the remaining subgroups give no condition or reduce to a larger closed subgroup. Then `gequiv_of_stages` gives the equivalence. (6) `prop_highstage_target` and
`equivalence_of_target` are (3) and (5) for the cluster complex, whose dimensions and wedges come from `cpf_recD`.

FIDELITY. The file is a support file: the statements prepare Proposition 7.10 and the reduction to stages of Section 7. The printed statements are in the folder `MilnorFibres/`.
-/

set_option autoImplicit false


set_option maxHeartbeats 4000000

set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace PLUNI

section spaces

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex N3CANC AlgebraicTopology N3LAT

open scoped MonoidAlgebra ContinuousMap

open NoJac

section asym

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (a : CellAct N S) (b : CellAct N T)
  (f : X → Y) (hf : Continuous f) (he : ∀ g : N, ∀ x, f (g • x) = g • f x) (hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i))

section fin

variable [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)]

theorem exists_delta_target (p M : ℕ) (hMX' : (univ : Set X) ⊆ Sk univ (p + 2)) (hpM : p + 2 ≤ M) (hMY : (univ : Set Y) ⊆ Sk univ M)
    (hS : ∀ i ≤ p, Bijective (fs (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn hs i))
    (hT : ∀ i ≤ p, Bijective (ft (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) i))
    (hXp : ∀ z : Hp p (empty_subset (univ : Set X)), z = 0)
    (hSX : ∀ z : Hp (p + 1) (empty_subset (Sk (univ : Set X) 0)), z = 0) (hSY : ∀ k ≥ p + 1, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0)
    (hSt : TF (Hp p (empty_subset (Sk (univ : Set X) 0)))) (hTt : TF (Hp p (empty_subset (Sk (univ : Set Y) 0))))
    (hY : ∀ k > p + 1, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hYt : TF (HM (p + 1) (wP N Y)))
    (hrank : Module.finrank ℤ (HM (p + 1) (a.topP (p + 1))) = Module.finrank ℤ (HM (p + 1) (wP N Y))) [Module.Finite ℤ (HM (p + 1) (wP N Y))]
    (h2 : Fr1Eich.Reg2 N (HM (p + 1) (wP N Y))) :
    ∃ δ : HM (p + 1) (a.skP (p + 1)) →ₗ[ℤ[N]] HM (p + 1) (wP N Y), Bijective fun x => b.pL (p + 1) (kL a b f hf he hs (p + 1) x) + δ (a.jL (p + 1) x) := by
  have hMX : (univ : Set X) ⊆ Sk univ M := hMX'.trans (skm hpM)
  have hfr := five (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) hs p hS hT
  have hStX : ∀ i, StFree ℤ[N] (HM i (a.skP i)) := fun i => by
    obtain ⟨t, ⟨e⟩⟩ := a.chain_free i
    exact StFree.of_equiv e.symm (StFree.pi t)
  have hStY : ∀ i, StFree ℤ[N] (HM i (b.skP i)) := fun i => by
    obtain ⟨t, ⟨e⟩⟩ := b.chain_free i
    exact StFree.of_equiv e.symm (StFree.pi t)
  obtain ⟨c, d, Φ, hΦ⟩ := stable_iso (CX := fun i => HM i (a.skP i)) (CY := fun i => HM i (b.skP i)) p a.dL b.dL (fL a b f hf he hs)
    (fun i x => by rw [a.dL_apply, b.dL_apply]; exact fc_bd f hf.continuousOn hs i x) hStX hStY
    (fun i x => by rw [a.dL_apply, a.dL_apply]; exact bd_bd i x) (fun i x => by rw [b.dL_apply, b.dL_apply]; exact bd_bd i x)
    (fun i hi x hx h => by
      obtain ⟨y, hy⟩ := h
      obtain ⟨z, hz⟩ := chain_inj f hf.continuousOn (mapsTo_univ _ _) hs hMX hMY i (hfr i hi) x ((cyc_iff a i x).1 hx) ⟨y, hy.trans (b.dL_apply i y)⟩
      exact ⟨z, (a.dL_apply i z).trans hz⟩)
    (fun i hi y hy => by
      obtain ⟨x, hx, z, hz⟩ := chain_sur f hf.continuousOn (mapsTo_univ _ _) hs hMX hMY i (hfr i hi) y ((cyc_iff b i y).1 hy)
      exact ⟨x, (cyc_iff a i x).2 hx, z, hz.trans (congrArg (fun t => fch f hf.continuousOn hs i x + t) (b.dL_apply i z).symm)⟩)
    (a.jL (p + 1)) (b.jL (p + 1)) (kL a b f hf he hs (p + 1)) (jj_inj (p + 1) hSX) (jj_inj (p + 1) (hSY (p + 1) le_rfl)) (fun x => (fc_jj f hf.continuousOn hs (p + 1) x).symm)
    (fun x => (a.dL_apply p _).trans (jj_cyc p x)) (fun x => (b.dL_apply p _).trans (jj_cyc p x))
    (fun z hz h => top_two f hf.continuousOn hs p (hS p le_rfl).1 z ((a.dL_apply p z).symm.trans hz) h)
    (fun y hy => by
      obtain ⟨z, hz, k, hk⟩ := top_three (M := 0) f hf.continuousOn hs p hMX' (hS p le_rfl).2 hXp y ((b.dL_apply p y).symm.trans hy)
      exact ⟨z, (a.dL_apply p z).trans hz, k, hk⟩)
  obtain ⟨t, ⟨eF⟩⟩ := a.chain_free (p + 1)
  obtain ⟨hp1, hp2⟩ := pL_facts b p M hMY hSY hTt hY hYt
  obtain ⟨c', d', Φ', hΦ'⟩ := stable_quot (K' := HM (p + 1) (b.topP (p + 1))) (K := HM (p + 1) (wP N Y)) hYt (b.pL (p + 1)) hp1 hp2 (kL a b f hf he hs (p + 1)) Φ hΦ
  exact top_alg_target (F := HM (p + 1) (a.skP (p + 1))) (KX := HM (p + 1) (a.topP (p + 1))) (KY := HM (p + 1) (wP N Y)) t eF (a.jL (p + 1)) (jj_inj (p + 1) hSX) (fun n hn z hz => jj_prim p hSt n hn z hz) hYt
    (b.pL (p + 1) ∘ₗ kL a b f hf he hs (p + 1)) Φ' hΦ' hrank h2

end fin

include a b in
theorem core_target [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)] (n r M : ℕ)
    (hMX : (univ : Set X) ⊆ Sk univ (n + 3)) (hM : n + 3 ≤ M) (hMY : (univ : Set Y) ⊆ Sk univ M)
    (wX : WF r (n + 2) X) (wY : WF r (n + 2) Y) [CWType X] [CWType Y]
    (hSX : ∀ z : Hp (n + 2) (empty_subset S), z = 0) (hSY : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset T), z = 0) (hSt : TF (Hp (n + 1) (empty_subset S))) (hTt : TF (Hp (n + 1) (empty_subset T)))
    (h2 : Fr1Eich.Reg2 N (KTw (1 : N →* ℤˣ) (n + 2) Y))
    (g : C(S, T)) (hge : ∀ (h : N) (x : X) (hx : x ∈ S) (hx' : h • x ∈ S), (g ⟨h • x, hx'⟩ : Y) = h • (g ⟨x, hx⟩ : Y)) (hgH : ∀ k, Bijective (hh k g)) :
    ∃ f : C(X, Y), (∀ (h : N) (x : X), f (h • x) = h • f x) ∧ (∀ x : S, f x = g x) ∧ ∃ e : X ≃ₕ Y, e.toFun = f := by
  classical
  have := wX.sc
  have := wY.sc
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have s0X : Sk (univ : Set X) 0 = S := CellAct.sk_zero
  have s0Y : Sk (univ : Set Y) 0 = T := CellAct.sk_zero
  have uX : (univ : Set X) = Sk univ (n + 3) := hMX.antisymm (subset_univ _)
  let g0 : X → Y := fun x => if h : x ∈ S then g ⟨x, h⟩ else y0
  have hg0 : ∀ x : S, g0 x = g x := fun x => dite_eq_left x.2
  obtain ⟨f, f1, f2, f3, f4⟩ := a.ext_map b (n + 2) (fun k hk y => wY.pi y k hk) g0
    (by rw [continuousOn_iff_continuous_domRestrict]; exact (continuous_subtype_val.comp g.continuous).congr fun x => (hg0 x).symm)
    (fun x hx => by rw [hg0 ⟨x, hx⟩]; exact (g ⟨x, hx⟩).2)
    (fun h x hx => by
      have hx' := a.inv h x hx
      rw [hg0 ⟨x, hx⟩, hg0 ⟨h • x, hx'⟩]; exact hge h x hx hx') (n + 3) le_rfl
  have hf : Continuous f := continuousOn_univ.1 (f1.mono hMX)
  have he : ∀ h : N, ∀ x, f (h • x) = h • f x := fun h x => f3 h x (hMX (mem_univ x))
  have hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i) := by
    intro i
    rcases le_or_gt i (n + 3) with hi | hi
    · exact f4 i hi
    · exact fun x _ => skm hi.le (f4 (n + 3) le_rfl (hMX (mem_univ x)))
  have hfg : ∀ x : S, f x = g x := fun x => (f2 x x.2).trans (hg0 x)
  let eX : X ≃ₜ (univ : Set X) := (Homeomorph.Set.univ X).symm
  let eY : Y ≃ₜ (univ : Set Y) := (Homeomorph.Set.univ Y).symm
  have zX : ∀ k, k ≠ 0 → k ≠ n + 2 → ∀ z : Hp k (empty_subset (univ : Set X)), z = 0 := fun k h0 h1 z => by
    obtain ⟨w, rfl⟩ := (br_bij k eX).2 z
    rw [wX.zero k h0 h1 w, map_zero]
  have zY : ∀ k, k ≠ 0 → k ≠ n + 2 → ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0 := fun k h0 h1 z => by
    obtain ⟨w, rfl⟩ := (br_bij k eY).2 z
    rw [wY.zero k h0 h1 w, map_zero]
  have hS : ∀ i ≤ n + 1, Bijective (fs (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn hs i) := fun i _ =>
    (br_bij_iff i (Homeomorph.setCongr s0X.symm) (Homeomorph.setCongr s0Y.symm) g f _ (hs 0) (fun z => hfg z)).2 (hgH i)
  have hT : ∀ i ≤ n + 1, Bijective (ft (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) i) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      refine (br_bij_iff 0 eX eY ⟨f, hf⟩ f _ (mapsTo_univ _ _) (fun z => rfl)).2 ?_
      exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_singularHomology_zero_of_pathConnected (ModuleCat.of ℤ ℤ) (⟨f, hf⟩ : C(X, Y)))
    · exact hm_bij_of_zero _ (zX i h0 (by omega)) (zY i h0 (by omega))
  obtain ⟨tX⟩ := wX.top
  obtain ⟨tY⟩ := wY.top
  let aX : HM (n + 2) (a.topP (n + 2)) ≃+ (Fin r → ℤ) := (AddEquiv.ofBijective _ (br_bij (n + 2) (eX.trans (Homeomorph.setCongr uX)))).symm.trans tX
  let aY : HM (n + 2) (wP N Y) ≃+ (Fin r → ℤ) := (AddEquiv.ofBijective _ (br_bij (n + 2) eY)).symm.trans tY
  have : Module.Finite ℤ (HM (n + 2) (wP N Y)) := Module.Finite.equiv aY.symm.toIntLinearEquiv
  have hYt : TF (HM (n + 2) (wP N Y)) := fun m z hm hz => by
    refine aY.injective ((funext fun i => ?_ : aY z = 0).trans (map_zero aY).symm)
    have h1 : m • aY z = 0 := by rw [← map_zsmul, hz, map_zero]
    exact (mul_eq_zero.1 (congrFun h1 i : m * aY z i = 0)).resolve_left hm
  have hrank : Module.finrank ℤ (HM (n + 2) (a.topP (n + 2))) = Module.finrank ℤ (HM (n + 2) (wP N Y)) :=
    aX.toIntLinearEquiv.finrank_eq.trans aY.toIntLinearEquiv.finrank_eq.symm
  obtain ⟨κ⟩ := ktw_equiv (1 : N →* ℤˣ) (n + 2) (wP N Y) rfl rfl
  have hSY' : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0 := fun k hk => conv_zero s0Y.symm _ (hSY k hk)
  obtain ⟨δ, hδ⟩ := exists_delta_target a b f hf he hs (n + 1) M hMX hM hMY hS hT (zX (n + 1) (by omega) (by omega)) (conv_zero s0X.symm _ hSX) hSY'
    (conv_tf s0X.symm _ hSt) (conv_tf s0Y.symm _ hTt) (fun k hk => zY k (by omega) (by omega)) hYt hrank (reg2_untw (reg2_map κ h2))
  obtain ⟨f', hf', he', hff, hre⟩ := realize' a b f hf he hs n hMX (fun y k hk => wY.pi y k hk) hSY' δ
  refine ⟨⟨f', hf'⟩, he', fun x => ?_, ?_⟩
  · refine (hff x (skm (Nat.zero_le _) ?_)).trans (hfg x)
    rw [s0X]; exact x.2
  · have icb : ∀ {Z : Type} [TopologicalSpace Z] {A : Set Z} (hA : (univ : Set Z) ⊆ A), Bijective (ic (n + 2) (empty_subset (univ : Set Z)) (empty_subset A) hA subset_rfl) := by
      intro Z _ A hA
      obtain rfl : A = univ := univ_subset_iff.1 hA
      have : ∀ z, ic (n + 2) (empty_subset (univ : Set Z)) (empty_subset univ) hA subset_rfl z = z := fun z => ic_self _ _ _ z
      exact ⟨fun x y h => by rwa [this, this] at h, fun y => ⟨y, this y⟩⟩
    have hb : Bijective (hm (n + 2) (empty_subset (univ : Set X)) (empty_subset (univ : Set Y)) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _)) := by
      have h2 := hδ.comp (icb hMX)
      have h3 : ⇑(hm (n + 2) (empty_subset (univ : Set X)) (empty_subset (univ : Set Y)) f' hf'.continuousOn (mapsTo_univ _ _) (mapsTo_empty _ _)) = _ := funext hre
      rw [h3]; exact h2
    refine ContinuousMap.exists_homotopyEquiv_of_singularHomologyMap_int ⟨f', hf'⟩ fun k hk => ?_
    by_cases hkn : k = n + 2
    · subst hkn
      exact (br_bij_iff (n + 2) eX eY ⟨f', hf'⟩ f' hf'.continuousOn (mapsTo_univ _ _) (fun z => rfl)).1 hb
    · exact (br_bij_iff k eX eY ⟨f', hf'⟩ f' hf'.continuousOn (mapsTo_univ _ _) (fun z => rfl)).1
        (hm_bij_of_zero _ (zX k (by omega) hkn) (zY k (by omega) hkn))

end asym

theorem conestable_target {N : Type} [Group N] [Fintype N] (q r M : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
    (cX : NCW N X) (cY : NCW N Y) (SX : cX.Sub) (SY : cY.Sub)
    (dX : ∀ n > q, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n))
    (dSX : ∀ n ≥ q, SX.S.I n = ∅) (fX : SX.Free) (fY : SY.Free)
    (wX : WF r q X) (wY : WF r q Y)
    (h2 : Fr1Eich.Reg2 N (KTw (1 : N →* ℤˣ) q Y))
    (g : C((SX.S : Set X), (SY.S : Set Y))) (hge : ∀ (h : N) (x : X) (hx : x ∈ (SX.S : Set X)) (hx' : h • x ∈ (SX.S : Set X)), (g ⟨h • x, hx'⟩ : Y) = h • (g ⟨x, hx⟩ : Y))
    (hgH : ∀ k, Bijective (g.singularHomologyMap ℤ k)) :
    ∃ f : C(X, Y), (∀ (h : N) (x : X), f (h • x) = h • f x) ∧ (∀ x : (SX.S : Set X), f x = g x) ∧ ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  have key : ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)] (S : Subcomplex (univ : Set Z)) (_ : ∀ m ≥ n + 2, S.I m = ∅),
      (∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (S : Set Z)), z = 0) ∧ TF (Hp (n + 1) (empty_subset (S : Set Z))) := by
    intro Z _ _ _ S hS
    have h1 : (S : Set Z) ⊆ Sk (S : Set Z) (n + 2) := sub_skel (C := (S : Set Z)) (n + 2) fun m hm => by
      have : IsEmpty (S.I m) := by rw [hS m hm]; exact inferInstanceAs (IsEmpty (∅ : Set _))
      exact this
    have h2 : Sk (S : Set Z) (n + 2) = (S : Set Z) := (skc (C := (S : Set Z)) (n + 2)).antisymm h1
    have h3 : Sk (S : Set Z) 0 = ∅ := by
      change ((skeletonLT (S : Set Z) ((0 : ℕ) : ℕ∞) : Set Z)) = ∅
      rw [Nat.cast_zero]; exact skeletonLT_zero_eq_base
    have h4 : ∀ {A B : Set Z} (hA : A = ∅) (hB : B = (S : Set Z)) (h : A ⊆ B), (∀ k ≥ n + 2, ∀ z : Hp k h, z = 0) → TF (Hp (n + 1) h) →
        (∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (S : Set Z)), z = 0) ∧ TF (Hp (n + 1) (empty_subset (S : Set Z))) := by
      intro A B hA hB h p1 p2
      subst hA; subst hB; exact ⟨p1, p2⟩
    exact h4 h3 h2 (skm (Nat.zero_le _)) (fun k hk => sk_zero_of (Nat.zero_le _) (Or.inr hk) _) (base_tf (n + 1) _)
  obtain ⟨kX0, kXt⟩ := key SX.S dSX
  have tr : ∀ k, Bijective ((br k (Homeomorph.refl (SY.S : Set Y)) : Hh k (SY.S : Set Y) →+ Hp k (empty_subset (SY.S : Set Y))).comp ((hh k g).comp (AddEquiv.ofBijective _ (br_bij k (Homeomorph.refl (SX.S : Set X)))).symm.toAddMonoidHom)) := fun k =>
    (br_bij k (Homeomorph.refl (SY.S : Set Y))).comp ((hgH k).comp (AddEquiv.ofBijective _ (br_bij k (Homeomorph.refl (SX.S : Set X)))).symm.bijective)
  have kY0 : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (SY.S : Set Y)), z = 0 := fun k hk z => by
    obtain ⟨w, rfl⟩ := (tr k).2 z; rw [kX0 k hk w, map_zero]
  have kYt : TF (Hp (n + 1) (empty_subset (SY.S : Set Y))) := fun m z hm hz => by
    obtain ⟨w, rfl⟩ := (tr (n + 1)).2 z
    rw [← map_zsmul] at hz
    rw [kXt m w hm ((tr (n + 1)).1 (hz.trans (map_zero _).symm)), map_zero]
  have cwX : CWType X := inferInstance
  have cwY : CWType Y := inferInstance
  have finX : ∀ m, _root_.Finite (cell (univ : Set X) m) := fun m => FiniteType.finite_cell m
  have finY : ∀ m, _root_.Finite (cell (univ : Set Y) m) := fun m => FiniteType.finite_cell m
  have uX := @sub_skel X _ _ univ _ SX.S.relCWComplex (n + 3) (fun m hm => ⟨fun e => (dX m (by omega)).false e.1⟩)
  have uY := @sub_skel Y _ _ univ _ SY.S.relCWComplex M (fun m hm => ⟨fun e => (dY m hm).false e.1⟩)
  exact @core_target N _ X Y _ _ _ _ _ _ _ _ (SX.S : Set X) SX.S.relCWComplex (SY.S : Set Y) SY.S.relCWComplex (SX.cellAct fX) (SY.cellAct fY) _
    (fun m => @Subtype.finite _ (finX m) _) (fun m => @Subtype.finite _ (finY m) _) n r M uX hqM uY wX wY
    cwX cwY (kX0 (n + 2) le_rfl) kY0 kXt kYt h2 g hge hgH

end spaces

section stages

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3CANC AlgebraicTopology N3REC

open scoped MonoidAlgebra

section stage

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

include c c' in
theorem stage_target [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)] (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) [Nonempty Y] (q r : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    (aX : ∀ n > q, ∀ e : cell (univ : Set X) n, ¬ H ≤ cst c e)
    (bX : ∀ n ≥ q, ∀ e : cell (univ : Set X) n, ¬ H < cst c e)
    (hX : Nonempty (Fx H X ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q))) (hY : Nonempty (Fx H Y ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q)))
    (h2 : Fr1Eich.Reg2 (Nq H) (KTw (1 : Nq H →* ℤˣ) q (Fx H Y))) : StOK X Y H := by
  have : _root_.Finite (Nq H) := inferInstance
  have := Fintype.ofFinite (Nq H)
  refine stage_of c c' H M dX dY fun g hg hb => ?_
  exact @conestable_target (Nq H) _ _ q r M hq hqM (Fx H X) (Fx H Y) _ _ _ _ (cwF c H) (finF c H) _ _ _ _ (cwF c' H) (finF c' H) (ncwF c H) (ncwF c' H) (sgS c H) (sgS c' H)
    (fun n hn => ⟨fun e => aX n hn (upc c H e).1 (upc c H e).2⟩) (fun n hn => ⟨fun e => (dY n hn).false (upc c' H e).1⟩)
    (fun n hn => Set.eq_empty_of_forall_notMem fun e he => bX n hn (upc c H e).1 he)
    (sgS_free c H) (sgS_free c' H) (wf_of_equiv r q hq _ hX) (wf_of_equiv r q hq _ hY) h2 g hg hb

end stage

/-- two regular summands in the homology pass along a `Γ`-homotopy equivalence -/
theorem reg2_ge {N : Type} [Group N] [Finite N] {A A' : Type} [TopologicalSpace A] [MulAction N A] [ContinuousConstSMul N A] [TopologicalSpace A'] [MulAction N A'] [ContinuousConstSMul N A']
    (h : GEquiv N A A') (q : ℕ) (h2 : Fr1Eich.Reg2 N (KTw (1 : N →* ℤˣ) q A)) : Fr1Eich.Reg2 N (KTw (1 : N →* ℤˣ) q A') := by
  have := Fintype.ofFinite N
  obtain ⟨f, f', h1, _, ⟨K, _⟩, ⟨K', _⟩⟩ := h
  obtain ⟨κ⟩ := ktw_he (1 : N →* ℤˣ) q (⟨f, f', ⟨K⟩, ⟨K'⟩⟩ : A ≃ₕ A') fun x a => h1 x a
  exact NoJac.reg2_map κ h2

end stages

section reduction

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap AbstractSimplicialComplex Fr1G3

open scoped unitInterval ContinuousMap MonoidAlgebra

section red

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

theorem reduction_target {b : ℕ} (hb : 1 ≤ b) {f : E → ℂ} [Iv G f] (hf : PolF (b + 1) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (c : NCW G X) (h0E : 0 < Module.finrank ℂ E) (R0 : RecD c (dm E) fun q => b ^ q)
    (O1 : ∀ H : Subgroup G, Closed E H → dm E H = 2 → Nontrivial (Nq H) → StOK X (Lv f) H)
    (O23 : ∀ H : Subgroup G, Closed E H → 3 ≤ dm E H →
      Fr1Eich.Reg2 (Nq H) (KTw (1 : Nq H →* ℤˣ) (dm E H - 1) (Fx H (Lv f)))):
    GEquiv G X (Lv f) := by
  classical
  have := Fintype.ofFinite G
  let δ : Subgroup G → ℕ := dm E
  have eH : ∀ {H J : Subgroup G}, H ≤ J → EH E J ≤ EH E H := fun hJ x hx g hg => hx g (hJ hg)
  have mono : ∀ {H J : Subgroup G}, H ≤ J → δ J ≤ δ H := fun hJ => Submodule.finrank_mono (eH hJ)
  have h0B : 0 < δ ⊥ := by
    change 0 < Module.finrank ℂ (EH E (⊥ : Subgroup G))
    rw [show EH E (⊥ : Subgroup G) = ⊤ from eq_top_iff.2 fun v _ g hg => by rw [Subgroup.mem_bot.1 hg, one_smul], finrank_top]
    exact h0E
  obtain ⟨A, J0, ch⟩ := N3SIG.M.ex_chart (G := G) (E := E)
  obtain ⟨V, i1, i2, i3, K, i4, hK, E1⟩ := lv_model (G := G) hf.isF (by omega) nd ch
  let Y := Realization (ChC K)
  let c' : NCW G Y := rlN G K
  have E0 : GEquiv G (Lv f) Y := E1.trans (subdiv hK).symm
  obtain ⟨t, ht⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  have hf' : PolF (t + 2) f := by rw [ht] at hf; exact hf
  have wY : ∀ H : Subgroup G, 0 < δ H → Nonempty (Fx H Y ≃ₕ Wdg (b ^ δ H) (δ H - 1)) := fun H h => by
    obtain ⟨e1⟩ := E0.fxe H
    obtain ⟨e2⟩ := lv_wed H hf' nd h
    rw [← ht] at e2
    exact ⟨e1.symm.trans e2⟩
  have eY : ∀ H : Subgroup G, δ H = 0 → Fx H Y = ∅ := fun H h => by
    obtain ⟨e1⟩ := E0.fxe H
    have h1 := lv_emp H hf.isF (by omega) h
    refine Set.eq_empty_of_forall_notMem fun y hy => ?_
    exact (Set.eq_empty_iff_forall_notMem.1 h1) _ (e1.symm ⟨y, hy⟩).2
  have nY : Nonempty Y := (ne_of_wedge (wY ⊥ h0B)).map Subtype.val
  let M := Fintype.card V + δ ⊥ + 2
  have dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n) := fun n hn => ⟨fun e => by have := R0.dim ⊥ n e bot_le; change n < δ ⊥ at this; omega⟩
  have dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n) := fun n hn => rl_dim K (M := Fintype.card V) (fun s _ => Finset.card_le_univ s) n (by omega)
  have st : ∀ H : Subgroup G, StOK X Y H := fun H => by
    rcases Nat.eq_zero_or_pos (δ H) with h0 | h0
    · exact stage0 H (R0.emp h0) (eY H h0)
    by_cases hcl : ∀ J, H < J → δ J < δ H
    · by_cases h1 : δ H = 1
      · have fL : _root_.Finite (Lv (rs H f)) := lv_fin H hf' nd h1
        have tL : T2Space (Lv (rs H f)) := inferInstanceAs (T2Space {x // rs H f x = 1})
        have e2 : GEquiv (Nq H) (Fx H (Lv f)) (Lv (rs H f)) := GEq.of_homeo (lvH H) fun q x => by
          induction q using QuotientGroup.induction_on with
          | _ n => exact Subtype.ext (Subtype.ext rfl)
        exact low1 H R0 c' h1 hcl eY (wY H h0) ((GEq.fxN E0 H).symm.trans e2)
      by_cases h2 : δ H = 2
      · rcases subsingleton_or_nontrivial (Nq H) with hN | hN
        · exact low2t H R0 c' h2 hcl (wY H h0) hN
        · exact stok_transfer c c' H M dX E0 (O1 H hcl h2 hN)
      · have h3 : 3 ≤ δ H := by omega
        have ha' : δ H ≤ δ ⊥ := mono bot_le
        exact stage_target c c' H M dX dY (δ H - 1) (b ^ δ H) (by omega) (by omega)
          (fun n hn e he => by have := R0.dim H n e he; change n < δ H at this; omega)
          (fun n hn e he => by have h4 := hcl _ he; have := R0.dim _ n e le_rfl; change n < δ _ at this; omega)
          (R0.wed H h0) (wY H h0) (reg2_ge (GEq.fxN E0 H) _ (O23 H hcl h3))
    · push Not at hcl
      obtain ⟨J, hJ, hd⟩ := hcl
      have hdJ : δ J = δ H := le_antisymm (mono hJ.le) hd
      have hE : EH E J = EH E H := Submodule.eq_of_le_of_finrank_eq (eH hJ.le) hdJ
      have hL : Fx H (Lv f) ⊆ Fx J (Lv f) := fun x hx => by
        have h1 : x.1 ∈ EH E J := by rw [hE]; exact fun g hg => congrArg Subtype.val (hx g hg)
        exact fun g hg => Subtype.ext (h1 g hg)
      exact stage_open' H R0 c' (wY H h0) hJ hdJ h0 (incl_eq E0 hJ.le hL)
  exact (gequiv_of_stages c c' M dX dY st).trans E0.symm

end red

end reduction

section gam

open PLZ4 N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap AbstractSimplicialComplex Fr1G3

open scoped unitInterval ContinuousMap MonoidAlgebra

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

include c c' in
theorem stage_gam_target [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)] (M : ℕ)
    (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) [Nonempty (Fx H Y)] (q r : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    (aX : ∀ n > q, ∀ e : cell (univ : Set X) n, ¬ H ≤ cst c e)
    (bX : ∀ n ≥ q, ∀ e : cell (univ : Set X) n, ¬ H < cst c e)
    (hX : Nonempty (Fx H X ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q))) (hY : Nonempty (Fx H Y ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q)))
    (h2 : Fr1Eich.Reg2 (Nq H) (KTw (1 : Nq H →* ℤˣ) q (Fx H Y))) : StOK (Fx H X) (Fx H Y) (⊥ : Subgroup (Nq H)) := by
  obtain ⟨e1⟩ := hX
  obtain ⟨e2⟩ := hY
  exact @stage_target (Nq H) _ _ (Fx H X) (Fx H Y) _ _ _ _ (cwF c H) _ _ _ _ (cwF c' H) (ncwF c H) (ncwF c' H) ⊥ (finF c H) (finF c' H) M
    (fun n hn => ⟨fun e => aX n (by omega) (upc c H e).1 (upc c H e).2⟩) (fun n hn => ⟨fun e => (dY n hn).false (upc c' H e).1⟩) _ q r hq hqM
    (fun n hn e _ => aX n hn (upc c H e).1 (upc c H e).2) (fun n hn e h => bX n hn (upc c H e).1 (gam_st c H e h))
    ⟨(fxBot (Γ := Nq H) (Z := Fx H X)).toHomotopyEquiv.trans e1⟩ ⟨(fxBot (Γ := Nq H) (Z := Fx H Y)).toHomotopyEquiv.trans e2⟩ (reg2_bot q h2)

end gam

section main

open PLZ4 F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap AbstractSimplicialComplex Fr1G3

open scoped unitInterval ContinuousMap MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

abbrev KY (f : E → ℂ) [Iv (GD χ m) f] (H : Subgroup (GD χ m)) : Type := KTw (1 : Nq H →* ℤˣ) (ds H - 1) (Fx H (Lv f))

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

theorem prop_highstage_target (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (GD χ m)) (hH : Cl H) (hs : 3 ≤ ds H) (h2 : TwoFree ℤ[Nq H] (KY f H)) :
    StOK (Fx H (Xc A)) (Fx H (Lv f)) (⊥ : Subgroup (Nq H)) := by
  classical
  have e : ∀ H : Subgroup (GD χ m), dm E H = ds H := dm_eq hL
  have h2' : Fr1Eich.Reg2 (Nq H) (KY f H) := twoFree_iff.1 h2
  have R0 := cpf_recD hL A hA hI hm
  have := Fintype.ofFinite (GD χ m)
  let c := rlN (GD χ m) (KA A)
  obtain ⟨A', J0, ch⟩ := N3SIG.M.ex_chart (G := GD χ m) (E := E)
  obtain ⟨V, i1, i2, i3, K, i4, hK, E1⟩ := lv_model (G := GD χ m) hf.isF (by omega) nd ch
  let Y := Realization (ChC K)
  let c' : NCW (GD χ m) Y := rlN (GD χ m) K
  have E0 : GEquiv (GD χ m) (Lv f) Y := E1.trans (subdiv hK).symm
  have h0 : 0 < dm E H := by rw [e]; omega
  have wL : Nonempty (Fx H (Lv f) ≃ₕ Wdg ((m * χ.order + 1) ^ dm E H) (dm E H - 1)) := lv_wed (t := m * χ.order) H hf nd h0
  have wY : Nonempty (Fx H Y ≃ₕ Wdg ((m * χ.order + 1) ^ dm E H) (dm E H - 1)) := by
    obtain ⟨e1⟩ := E0.fxe H
    obtain ⟨e2⟩ := wL
    exact ⟨e1.symm.trans e2⟩
  have nY : Nonempty (Fx H Y) := ne_of_wedge wY
  have nL : Nonempty (Fx H (Lv f)) := ne_of_wedge wL
  have e0 : dm E H = ds H := e H
  let N := Fintype.card V + ds H + 2
  have dY : ∀ n ≥ N, IsEmpty (cell (univ : Set Y) n) := fun n hn => rl_dim K (M := Fintype.card V) (fun s _ => Finset.card_le_univ s) n (by omega)
  have aX : ∀ n > ds H - 1, ∀ e : cell (univ : Set (Xc A)) n, ¬ H ≤ cst c e := fun n hn e he => by have := R0.dim H n e he; omega
  have bX : ∀ n ≥ ds H - 1, ∀ e : cell (univ : Set (Xc A)) n, ¬ H < cst c e := fun n hn e' he => by
    have h4 := hH _ he
    have h5 : n < ds (cst c e') := by rw [← e]; exact R0.dim _ n e' le_rfl
    omega
  have key : StOK (Fx H (Xc A)) (Fx H Y) (⊥ : Subgroup (Nq H)) :=
    stage_gam_target c c' H N dY (ds H - 1) ((m * χ.order + 1) ^ dm E H) (by omega) (by omega) aX
      bX
      (by rw [← e0]; exact R0.wed H h0) (by rw [← e0]; exact wY) (reg2_ge (GEq.fxN E0 H) _ h2')
  exact @stok_to (Nq H) _ _ (Fx H (Xc A)) (Fx H (Lv f)) (Fx H Y) _ _ _ _ (cwF c H) _ _ _ _ _ _ (ncwF c H) ⊥ nL (ds H)
    (fun n hn => ⟨fun e => aX n (by omega) (upc c H e).1 (upc c H e).2⟩) (GEq.fxN E0 H).symm key

theorem equivalence_of_target (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (P : ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 → StOK (Xc A) (Lv f) H)
    (O : ∀ H : Subgroup (GD χ m), Cl H → 3 ≤ ds H → TwoFree ℤ[Nq H] (KY f H)) :
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) := by
  classical
  have e : ∀ H : Subgroup (GD χ m), dm E H = ds H := dm_eq hL
  have cl : ∀ H : Subgroup (GD χ m), Closed E H → Cl H := fun H h J hJ => by rw [← e, ← e]; exact h J hJ
  have hB : Nonempty B := hI.1
  have h0 : 0 < Module.finrank ℂ E := by
    rw [← L.finrank_eq, Module.finrank_baseChange, Module.finrank_finsupp_self]
    exact Fintype.card_pos
  refine (subdiv (G := GD χ m) (K := KA A) (KA_cx A hI (by omega))).symm.trans ?_
  refine reduction_target (b := m * χ.order + 1) (by omega) hf nd (rlN (GD χ m) (KA A)) h0 (cpf_recD hL A hA hI hm) (fun H h1 h2 _ => P H (cl H h1) ((e H).symm.trans h2)) fun H h1 h3 => ?_
  have h4 := twoFree_iff.1 (O H (cl H h1) (by rw [← e]; exact h3))
  rw [e]
  exact h4

end main

end PLUNI

end
