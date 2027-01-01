/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Topology.CWComplex.Classical.Subcomplex
import all Library.ThirdParty.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import Mathlib
public import Library.MilnorTools.OddeqLow
public import Library.MilnorTools.FpCountZero
public import Library.MilnorTools.SixNoRotation

@[expose] public section

/-!
# An equivariant homotopy equivalence of the complex with a level set, from one condition on homology

HAND PROOF. (1) The condition `Reg2` on a module over `ℤ[N]` asks for two elements `w_1, w_2` and two functionals `l_1, l_2` with `l_i(n w_j) = 1` if `i = j` and `n = 1`, and `0` if not. So the module has two free summands. The condition goes along isomorphisms and along a trivial twist (`reg2_map`, `reg2_untw`).
(2) `exists_delta_2`, `core_2`, `conestable_2`: an equivariant map between two subcomplexes extends over the skeleton. The relative cellular chain modules are free, so the two top homology modules are stably isomorphic. `Reg2` allows cancellation, so they are isomorphic, and the map is corrected in the top dimension until it induces an isomorphism in homology.
(3) `stage_2`: this is one stage, for one isotropy group `H` and its normaliser quotient. `reduction_2`: induction over a chain of closed families of isotropy groups. The strata of dimension 2 have a separate hypothesis; the strata of dimension at least 3 use `Reg2`.
(4) `oddequivred_2`: the case of the cyclically extended group that acts on the complex and on the level set of an invariant homogeneous polynomial of degree `mh + 2` with an isolated zero. (5) `full_of_reg2` and `full_e6`, `full_e7`, `full_e8`, `full_f4`, `full_h4`: apply (4) with the `Reg2` results of these types. These last steps are by types.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false

set_option maxHeartbeats 4000000

set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace NoJac

open scoped MonoidAlgebra

open N3CANC N3LAT

variable {N : Type} [Group N]

theorem reg2_map {K K' : Type} [AddCommGroup K] [Module ℤ[N] K] [AddCommGroup K'] [Module ℤ[N] K'] (κ : K ≃ₗ[ℤ[N]] K')
    (h : Fr1Eich.Reg2 N K) : Fr1Eich.Reg2 N K' := by
  obtain ⟨w, l, hw⟩ := h
  refine ⟨fun i => κ (w i), fun i => (l i).comp κ.symm.toLinearMap.toAddMonoidHom, fun i j n => ?_⟩
  change l i (κ.symm ((MonoidAlgebra.single n 1 : ℤ[N]) • κ (w j))) = _
  rw [map_smul, LinearEquiv.symm_apply_apply]
  exact hw i j n

theorem reg2_untw {M : Type} [AddCommGroup M] [Module ℤ[N] M] (h : Fr1Eich.Reg2 N (Tw (1 : N →* ℤˣ) M)) : Fr1Eich.Reg2 N M := by
  obtain ⟨w, l, hw⟩ := h
  refine ⟨w, l, fun i j n => ?_⟩
  have e : ((MonoidAlgebra.single n 1 : ℤ[N]) • (show Tw (1 : N →* ℤˣ) M from w j) : Tw (1 : N →* ℤˣ) M) =
      ((MonoidAlgebra.single n 1 : ℤ[N]) • (show M from w j) : M) := by
    change (sig (1 : N →* ℤˣ) (MonoidAlgebra.single n 1) • (show M from w j) : M) = _
    rw [sig_single]; simp
  rw [← hw i j n]
  exact congrArg (l i) e.symm

end NoJac

namespace N3LAT

open CategoryTheory Set Topology TauCeti Function Metric Topology.RelCWComplex N3CANC AlgebraicTopology

open scoped MonoidAlgebra ContinuousMap

open NoJac

section asym

variable {N : Type} [Group N] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X]
  [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] {S : Set X} [RelCWComplex (univ : Set X) S] {T : Set Y} [RelCWComplex (univ : Set Y) T]
  (a : CellAct N S) (b : CellAct N T)
  (f : X → Y) (hf : Continuous f) (he : ∀ g : N, ∀ x, f (g • x) = g • f x) (hs : ∀ i, MapsTo f (Sk (univ : Set X) i) (Sk (univ : Set Y) i))

section fin

variable [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)]

theorem exists_delta_2 (p M : ℕ) (hMX' : (univ : Set X) ⊆ Sk univ (p + 2)) (hpM : p + 2 ≤ M) (hMY : (univ : Set Y) ⊆ Sk univ M)
    (hS : ∀ i ≤ p, Bijective (fs (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn hs i))
    (hT : ∀ i ≤ p, Bijective (ft (C := (univ : Set X)) (C' := (univ : Set Y)) f hf.continuousOn (mapsTo_univ _ _) i))
    (hXp : ∀ z : Hp p (empty_subset (univ : Set X)), z = 0)
    (hSX : ∀ z : Hp (p + 1) (empty_subset (Sk (univ : Set X) 0)), z = 0) (hSY : ∀ k ≥ p + 1, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0)
    (hSt : TF (Hp p (empty_subset (Sk (univ : Set X) 0)))) (hTt : TF (Hp p (empty_subset (Sk (univ : Set Y) 0))))
    (hY : ∀ k > p + 1, ∀ z : Hp k (empty_subset (univ : Set Y)), z = 0) (hYt : TF (HM (p + 1) (wP N Y)))
    (hrank : Module.finrank ℤ (HM (p + 1) (a.topP (p + 1))) = Module.finrank ℤ (HM (p + 1) (wP N Y))) [Module.Finite ℤ (HM (p + 1) (wP N Y))]
    (h2 : Fr1Eich.Reg2 N (HM (p + 1) (a.topP (p + 1)))) :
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
  exact NoJac.top_alg_2 (F := HM (p + 1) (a.skP (p + 1))) (KX := HM (p + 1) (a.topP (p + 1))) (KY := HM (p + 1) (wP N Y)) t eF (a.jL (p + 1)) (jj_inj (p + 1) hSX) (fun n hn z hz => jj_prim p hSt n hn z hz) hYt
    (b.pL (p + 1) ∘ₗ kL a b f hf he hs (p + 1)) Φ' hΦ' hrank h2

end fin

include a b in
theorem core_2 [Fintype N] [∀ i, Finite (cell (univ : Set X) i)] [∀ i, Finite (cell (univ : Set Y) i)] (n r M : ℕ)
    (hMX : (univ : Set X) ⊆ Sk univ (n + 3)) (hM : n + 3 ≤ M) (hMY : (univ : Set Y) ⊆ Sk univ M)
    (wX : WF r (n + 2) X) (wY : WF r (n + 2) Y) [CWType X] [CWType Y]
    (hSX : ∀ z : Hp (n + 2) (empty_subset S), z = 0) (hSY : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset T), z = 0) (hSt : TF (Hp (n + 1) (empty_subset S))) (hTt : TF (Hp (n + 1) (empty_subset T)))
    (h2 : Fr1Eich.Reg2 N (KTw (1 : N →* ℤˣ) (n + 2) X))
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
  obtain ⟨κ⟩ := ktw_equiv (1 : N →* ℤˣ) (n + 2) (a.topP (n + 2)) rfl uX.symm
  have hSY' : ∀ k ≥ n + 2, ∀ z : Hp k (empty_subset (Sk (univ : Set Y) 0)), z = 0 := fun k hk => conv_zero s0Y.symm _ (hSY k hk)
  obtain ⟨δ, hδ⟩ := exists_delta_2 a b f hf he hs (n + 1) M hMX hM hMY hS hT (zX (n + 1) (by omega) (by omega)) (conv_zero s0X.symm _ hSX) hSY'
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

theorem conestable_2 {N : Type} [Group N] [Fintype N] (q r M : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction N X] [ContinuousConstSMul N X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [MulAction N Y] [ContinuousConstSMul N Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
    (cX : NCW N X) (cY : NCW N Y) (SX : cX.Sub) (SY : cY.Sub)
    (dX : ∀ n > q, IsEmpty (cell (univ : Set X) n)) (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n))
    (dSX : ∀ n ≥ q, SX.S.I n = ∅) (fX : SX.Free) (fY : SY.Free)
    (wX : WF r q X) (wY : WF r q Y)
    (h2 : Fr1Eich.Reg2 N (KTw (1 : N →* ℤˣ) q X))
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
  exact @core_2 N _ X Y _ _ _ _ _ _ _ _ (SX.S : Set X) SX.S.relCWComplex (SY.S : Set Y) SY.S.relCWComplex (SX.cellAct fX) (SY.cellAct fY) _
    (fun m => @Subtype.finite _ (finX m) _) (fun m => @Subtype.finite _ (finY m) _) n r M uX hqM uY wX wY
    cwX cwY (kX0 (n + 2) le_rfl) kY0 kXt kYt h2 g hge hgH

end N3LAT

namespace N3REC

open Set Topology TauCeti Function Metric Topology.RelCWComplex ContinuousMap N3LAT N3CANC AlgebraicTopology

open scoped MonoidAlgebra

section stage

variable {G : Type} [Group G] [Finite G] {X Y : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousConstSMul G Y] [CWComplex (univ : Set Y)] (c : NCW G X) (c' : NCW G Y) (H : Subgroup G)

include c c' in
theorem stage_2 [RelCWComplex.Finite (univ : Set X)] [RelCWComplex.Finite (univ : Set Y)] (M : ℕ) (dX : ∀ n ≥ M, IsEmpty (cell (univ : Set X) n))
    (dY : ∀ n ≥ M, IsEmpty (cell (univ : Set Y) n)) [Nonempty Y] (q r : ℕ) (hq : 2 ≤ q) (hqM : q + 1 ≤ M)
    (aX : ∀ n > q, ∀ e : cell (univ : Set X) n, ¬ H ≤ cst c e)
    (bX : ∀ n ≥ q, ∀ e : cell (univ : Set X) n, ¬ H < cst c e)
    (hX : Nonempty (Fx H X ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q))) (hY : Nonempty (Fx H Y ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin r => q)))
    (h2 : Fr1Eich.Reg2 (Nq H) (KTw (1 : Nq H →* ℤˣ) q (Fx H X))) : StOK X Y H := by
  have : _root_.Finite (Nq H) := inferInstance
  have := Fintype.ofFinite (Nq H)
  refine stage_of c c' H M dX dY fun g hg hb => ?_
  exact @conestable_2 (Nq H) _ _ q r M hq hqM (Fx H X) (Fx H Y) _ _ _ _ (cwF c H) (finF c H) _ _ _ _ (cwF c' H) (finF c' H) (ncwF c H) (ncwF c' H) (sgS c H) (sgS c' H)
    (fun n hn => ⟨fun e => aX n hn (upc c H e).1 (upc c H e).2⟩) (fun n hn => ⟨fun e => (dY n hn).false (upc c' H e).1⟩)
    (fun n hn => Set.eq_empty_of_forall_notMem fun e he => bX n hn (upc c H e).1 he)
    (sgS_free c H) (sgS_free c' H) (wf_of_equiv r q hq _ hX) (wf_of_equiv r q hq _ hY) h2 g hg hb

end stage

end N3REC

namespace Fr1G3

open N3CANC N3LAT N3RATL N3REC Topology Set Topology.RelCWComplex ContinuousMap AbstractSimplicialComplex

open scoped unitInterval ContinuousMap MonoidAlgebra

section red

variable {G : Type} [Group G] [Finite G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [UA G E]

variable {X : Type} [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

theorem reduction_2 {b : ℕ} (hb : 1 ≤ b) {f : E → ℂ} [Iv G f] (hf : PolF (b + 1) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (c : NCW G X) (h0E : 0 < Module.finrank ℂ E) (R0 : RecD c (dm E) fun q => b ^ q)
    (O1 : ∀ H : Subgroup G, Closed E H → dm E H = 2 → Nontrivial (Nq H) → StOK X (Lv f) H)
    (O23 : ∀ H : Subgroup G, Closed E H → 3 ≤ dm E H →
      Fr1Eich.Reg2 (Nq H) (KTw (1 : Nq H →* ℤˣ) (dm E H - 1) (Fx H X))):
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
        exact stage_2 c c' H M dX dY (δ H - 1) (b ^ δ H) (by omega) (by omega)
          (fun n hn e he => by have := R0.dim H n e he; change n < δ H at this; omega)
          (fun n hn e he => by have h4 := hcl _ he; have := R0.dim _ n e le_rfl; change n < δ _ at this; omega)
          (R0.wed H h0) (wY H h0) (O23 H hcl h3)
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

end Fr1G3

namespace Fr1G3

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex

open scoped ContinuousMap MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section thms

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]

variable (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

theorem oddequivred_2 (hA : IsFull A) (hI : IsIrreducible M) (hm : 2 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f)
    (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) (P : ∀ H : Subgroup (GD χ m), Cl H → ds H = 2 → StOK (Xc A) (Lv f) H)
    (O : ∀ H : Subgroup (GD χ m), Cl H → 3 ≤ ds H → Fr1Eich.Reg2 (Nq H) (KE A H)):
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) := by
  classical
  have e : ∀ H : Subgroup (GD χ m), dm E H = ds H := dm_eq hL
  have cl : ∀ H : Subgroup (GD χ m), Closed E H → Cl H := fun H h J hJ => by rw [← e, ← e]; exact h J hJ
  have hB : Nonempty B := hI.1
  have h0 : 0 < Module.finrank ℂ E := by
    rw [← L.finrank_eq, Module.finrank_baseChange, Module.finrank_finsupp_self]
    exact Fintype.card_pos
  refine (subdiv (G := GD χ m) (K := KA A) (KA_cx A hI (by omega))).symm.trans ?_
  refine reduction_2 (b := m * χ.order + 1) (by omega) hf nd (rlN (GD χ m) (KA A)) h0 (cpf_recD hL A hA hI hm) (fun H h1 h2 _ => P H (cl H h1) ((e H).symm.trans h2)) fun H h1 h3 => ?_
  rw [e] at h3 ⊢
  exact O H (cl H h1) h3

end thms

end Fr1G3

namespace NoJac

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT AbstractSimplicialComplex Fr1G3

open scoped ContinuousMap MonoidAlgebra

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

theorem full_of_reg2 {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) (hI : IsIrreducible M) (h3 : 3 ≤ Fintype.card B)
    (hh : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), 10 ≤ χ.order)
    (h2 : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m →
      ∀ (A : GD χ m →* Equiv.Perm (Vx cs χ m)), IsFull A → ∀ [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)), Cl H → 3 ≤ ds H →
        Fr1Eich.Reg2 (Nq H) (KE A H)) : Fr1Oj.ODDEQFULL M := by
  refine Fr1Oj.full_of hI ?_
  intro W _ _ cs χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd
  have h1 := Nat.mul_le_mul hm (hh W cs χ)
  have hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact oddequivred_2 A hA hI (by omega) hL hf nd
    (fun H hc hd => Fr1Pr.oddplanes B W M cs hI χ m (by omega) ho A hA E L hL f hf nd H hc hd
      (o1planes E8SphFree.springerEigen B W M cs hI h3 χ m hm ho hD E L hL f hf nd H hc hd))
    (fun H hc hd => h2 W cs χ m hm ho A hA H hc hd)

theorem full_e6 : Fr1Oj.ODDEQFULL CoxeterMatrix.E₆ :=
  full_of_reg2 _ L85Row.TE6.irr (by simp) (fun W _ _ cs χ => by rw [L85Row.TE6.order cs χ]; norm_num)
    (fun W _ _ cs χ m hm ho A hA _ H hc hd => reg2_e6 W cs χ m hm ho A hA H hc hd)

theorem full_e7 : Fr1Oj.ODDEQFULL CoxeterMatrix.E₇ :=
  full_of_reg2 _ L85Row.TE7.irr (by simp) (fun W _ _ cs χ => by rw [L85Row.TE7.order cs χ]; norm_num)
    (fun W _ _ cs χ m hm ho A hA _ H hc hd => reg2_e7 W cs χ m hm ho A hA H hc hd)

theorem full_e8 : Fr1Oj.ODDEQFULL CoxeterMatrix.E₈ :=
  full_of_reg2 _ L85Row.TE8.irr (by simp) (fun W _ _ cs χ => by rw [L85Row.TE8.order cs χ]; norm_num)
    (fun W _ _ cs χ m hm ho A hA _ H hc hd => reg2_e8 W cs χ m hm ho A hA H hc hd)

theorem full_f4 : Fr1Oj.ODDEQFULL CoxeterMatrix.F₄ :=
  full_of_reg2 _ L85Row.TF4.irr (by simp) (fun W _ _ cs χ => by rw [L85Row.TF4.order cs χ]; norm_num)
    (fun W _ _ cs χ m hm ho A hA _ H hc hd => reg2_f4 W cs χ m hm ho A hA H hc hd)

theorem full_h4 : Fr1Oj.ODDEQFULL CoxeterMatrix.H₄ :=
  full_of_reg2 _ L85Row.TH4.irr (by simp) (fun W _ _ cs χ => by rw [L85Row.TH4.order cs χ]; norm_num)
    (fun W _ _ cs χ m hm ho A hA _ H hc hd => reg2_h4 W cs χ m hm ho A hA H hc hd)

end NoJac

end
