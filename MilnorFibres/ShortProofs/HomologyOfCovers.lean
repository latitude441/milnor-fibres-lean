/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.BigOperators.AlternatingSum
import all Library.ThirdParty.Algebra.BigOperators.Finset.PartialSum
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Basic
import all Library.ThirdParty.Algebra.Homology.HomologicalComplex.Biprod
import all Library.ThirdParty.Algebra.Homology.HomologySequenceBiprod
import all Library.ThirdParty.Algebra.Homology.Homotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialObject.ChainHomotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Fiber
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Coproduct
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.DeformationRetract
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homology.Zero
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Homotopy
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.InternalHom
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.Restrict
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.StdSimplex
import all Library.ThirdParty.AlgebraicTopology.SimplicialSet.TopAdj
import all Library.ThirdParty.AlgebraicTopology.Singular.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Contractible
import all Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Homotopy.Invariance
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Natural
import all Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Reduced
import all Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Reduced
import all Library.ThirdParty.AlgebraicTopology.Singular.ReducedRelative
import all Library.ThirdParty.AlgebraicTopology.Singular.Relative
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.AffineChain
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Homotopy
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Basic
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Chains
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Small.Equiv
import all Library.ThirdParty.AlgebraicTopology.Singular.Subdivision.Subcomplex
import all Library.ThirdParty.AlgebraicTopology.Singular.Subspace
import all Library.ThirdParty.AlgebraicTopology.TopologicalSimplex
import all Library.ThirdParty.Analysis.Convex.StdSimplex
import all Library.ThirdParty.Analysis.Normed.Affine.Centroid
import all Library.ThirdParty.CategoryTheory.Limits.Shapes.Products
import all Library.ThirdParty.Data.Set.Lattice
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Barycenter
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Dist
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Library.ThirdParty.Geometry.Convex.ConvexSpace.Topology
import all Library.ThirdParty.LinearAlgebra.AffineSpace.Centroid
import all Library.ThirdParty.Topology.Category.TopCat.Action
import all Library.ThirdParty.Topology.Category.TopCat.Fiber
import all Library.ThirdParty.Topology.Category.TopCat.Subspace
import all Library.ThirdParty.Topology.Category.TopPair
import all Library.ThirdParty.Topology.ContinuousMap.RestrictPreimage
import all Library.ThirdParty.Topology.Homotopy.Contractible
import all Library.ThirdParty.Topology.Sets.FinTwo
public import Library.ThirdParty.AlgebraicTopology.Singular.MayerVietoris.Natural
public import Mathlib

@[expose] public section

/-!
# The first homology of a space with a cyclic symmetry that is glued from two open sets

HAND PROOF. All homology groups are singular, with integral coefficients. Let `T` be a map of `X` to itself with `T^d = 1`, and let `N = 1 + T_* + ... + T_*^(d-1)` on `H_1(X)`. The property `Cov T d r` says: `X` is path connected, `H_1(X)` is free of the rank `r`, and `N = 0`.
(`glue`) Let `X = U ∪ V` with open `T`-stable sets, `Cov (T|U) d r`, `V` path connected with `H_1(V) = 0`, and let `U ∩ V` have `d` components, each contractible, that `T` permutes transitively. The sequence of Mayer and Vietoris is `0 → H_1(U) → H_1(X) → K → 0`, where `K` is the kernel of the augmentation of `H_0(U ∩ V)`. The last group is free of the rank `d`, so `K` is free of the rank `d - 1`, and `H_1(X)` is free of the rank `r + d - 1`. The class `[p] + [Tp] + ...` of `H_0(U ∩ V)` does not depend on the point `p`, so `N` is `0` on `K`. As `N` commutes with the connecting map, `N x` comes from `H_1(U)` for each `x` in `H_1(X)`, and `N (N x) = 0`. But `N N = d N`, and `H_1(X)` has no torsion, so `N x = 0`.
(`cap`) Let `X = U ∪ V` as before, but with `U ∩ V` path connected and `T` homotopic to the identity on `U ∩ V`. Then `H_1(U) → H_1(X)` is bijective: it is onto, because `H_0(U ∩ V) → H_0(U)` is injective. An element `u` of its kernel comes from `H_1(U ∩ V)`, so `T_* u = u` and `0 = N u = d u`, and `u = 0`.

FIDELITY STATEMENT. These are lemmas for the genus of a plane curve; they are not in the paper. `Hh n X` is the singular homology of Mathlib with coefficients in `k`; `k` is a principal ideal domain of characteristic 0, for example `ℤ`. No cited theorem.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.HomologyOfCovers
open CategoryTheory Limits Topology TauCeti ContinuousMap
variable (k : Type) [CommRing k]

/-- singular homology with integral coefficients -/
abbrev Hh (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} k := ((singularChains k).obj (TopCat.of X)).homology n
/-- the map on homology -/
abbrev hm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) (f : C(X, Y)) : Hh k n X →ₗ[k] Hh k n Y := singularHomologyMap k n f

variable {k}
/-- the restriction of a self map to a stable set -/
def rs {X : Type} [TopologicalSpace X] (T : C(X, X)) {U : Set X} (h : Set.MapsTo T U U) : C(U, U) := ⟨h.restrict, T.continuous.restrict h⟩

variable {X : Type} [TopologicalSpace X] {U V : Set X}
abbrev vl (U : Set X) : C(U, X) := ContinuousMap.subtypeVal U
abbrev il (U V : Set X) : C(↥(U ∩ V), U) := ContinuousMap.inclusion Set.inter_subset_left
abbrev ir (U V : Set X) : C(↥(U ∩ V), V) := ContinuousMap.inclusion Set.inter_subset_right

theorem lift_ap {A B D : ModuleCat.{0} k} (f : A ⟶ B) (g : A ⟶ D) (x : A) : biprod.lift f g x = (biprod.inl : B ⟶ B ⊞ D) (f x) + (biprod.inr : D ⟶ B ⊞ D) (g x) := by
  rw [biprod.lift_eq]; rfl
theorem desc_ap {A B D : ModuleCat.{0} k} (f : A ⟶ D) (g : B ⟶ D) (x : ↑(A ⊞ B)) : biprod.desc f g x = f ((biprod.fst : A ⊞ B ⟶ A) x) + g ((biprod.snd : A ⊞ B ⟶ B) x) := by
  rw [biprod.desc_eq]; rfl

theorem desc_in {A B D : ModuleCat.{0} k} (f : A ⟶ D) (g : B ⟶ D) (u : A) (v : B) : biprod.desc f g ((biprod.inl : A ⟶ A ⊞ B) u + (biprod.inr : B ⟶ A ⊞ B) v) = f u + g v := by
  rw [map_add]
  exact congrArg₂ (· + ·) (congrArg (fun h : A ⟶ D => h.hom u) (biprod.inl_desc f g)) (congrArg (fun h : B ⟶ D => h.hom v) (biprod.inr_desc f g))
theorem fst_lift {A B D : ModuleCat.{0} k} (f : A ⟶ B) (g : A ⟶ D) (x : A) : (biprod.fst : B ⊞ D ⟶ B) (biprod.lift f g x) = f x :=
  congrArg (fun h : A ⟶ B => h.hom x) (biprod.lift_fst f g)
theorem fst_in {A B : ModuleCat.{0} k} (u : A) (v : B) : (biprod.fst : A ⊞ B ⟶ A) ((biprod.inl : A ⟶ A ⊞ B) u + (biprod.inr : B ⟶ A ⊞ B) v) = u := by
  rw [map_add]
  refine (congrArg₂ (· + ·) (congrArg (fun h : A ⟶ A => h.hom u) biprod.inl_fst) (congrArg (fun h : B ⟶ A => h.hom v) biprod.inr_fst)).trans ?_
  exact add_zero u

/-- the sequence of Mayer and Vietoris, with elements -/
theorem mv (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) : ∃ δ : Hh k 1 X →ₗ[k] Hh k 0 ↥(U ∩ V),
    (∀ x, δ x = 0 → ∃ u v, x = hm k 1 (vl U) u + hm k 1 (vl V) v) ∧ (∀ u v, δ (hm k 1 (vl U) u + hm k 1 (vl V) v) = 0) ∧
    (∀ w, hm k 0 (il U V) w = 0 → hm k 0 (ir U V) w = 0 → ∃ x, δ x = w) ∧ (∀ x, hm k 0 (il U V) (δ x) = 0) ∧
    (∀ u v, hm k 1 (vl U) u + hm k 1 (vl V) v = 0 → ∃ z, u = hm k 1 (il U V) z) ∧
    ∀ (T : C(X, X)) (h1 : Set.MapsTo T U U) (h2 : Set.MapsTo T V V) (x), hm k 0 (rs T (h1.inter_inter h2)) (δ x) = δ (hm k 1 T x) := by
  let R : ModuleCat.{0} k := ModuleCat.of k k
  let Xt : TopCat.{0} := TopCat.of X
  have e1 := (ShortComplex.moduleCat_exact_iff _).1 (TopCat.mayerVietoris_exact₁ (X := Xt) R hU hV hUV 1 0)
  have e2 := (ShortComplex.moduleCat_exact_iff _).1 (TopCat.mv_exact₂ (X := Xt) R hU hV hUV 1)
  have e3 := (ShortComplex.moduleCat_exact_iff _).1 (TopCat.mayerVietoris_exact₃ (X := Xt) R hU hV hUV 1 0)
  let δ := TopCat.mayerVietorisδ (X := Xt) R hU hV hUV 1 0
  have z1 := TopCat.mayerVietorisδ_toBiprod (X := Xt) R hU hV hUV 1 0
  have z3 := TopCat.mayerVietorisFromBiprod_δ (X := Xt) R hU hV hUV 1 0
  refine ⟨δ.hom, fun x hx => ?_, fun u v => ?_, fun w h1 h2 => ?_, fun x => ?_, fun u v h => ?_, fun T h1 h2 x => ?_⟩
  · obtain ⟨y, hy⟩ := e3 x hx
    let A : ModuleCat.{0} k := Hh k 1 U; let B : ModuleCat.{0} k := Hh k 1 V; let D : ModuleCat.{0} k := Hh k 1 X
    exact ⟨_, _, hy.symm.trans (desc_ap (A := A) (B := B) (D := D) (ModuleCat.ofHom (hm k 1 (vl U))) (ModuleCat.ofHom (hm k 1 (vl V))) y)⟩
  · let A : ModuleCat.{0} k := Hh k 1 U; let B : ModuleCat.{0} k := Hh k 1 V; let D : ModuleCat.{0} k := Hh k 1 X
    refine (congrArg δ.hom (desc_in (A := A) (B := B) (D := D) (ModuleCat.ofHom (hm k 1 (vl U))) (ModuleCat.ofHom (hm k 1 (vl V))) u v)).symm.trans ?_
    exact congrArg (fun f => ModuleCat.Hom.hom f ((biprod.inl : A ⟶ A ⊞ B) u + (biprod.inr : B ⟶ A ⊞ B) v)) z3
  · let A : ModuleCat.{0} k := Hh k 0 ↥(U ∩ V); let B : ModuleCat.{0} k := Hh k 0 U; let D : ModuleCat.{0} k := Hh k 0 V
    refine e1 w ((lift_ap (A := A) (B := B) (D := D) (ModuleCat.ofHom (hm k 0 (il U V))) (-ModuleCat.ofHom (hm k 0 (ir U V))) w).trans ?_)
    have a : (ModuleCat.ofHom (hm k 0 (il U V)) : A ⟶ B) w = 0 := h1
    have b : (-ModuleCat.ofHom (hm k 0 (ir U V)) : A ⟶ D) w = 0 := by
      show -(hm k 0 (ir U V) w) = 0
      rw [h2, neg_zero]
    refine (congrArg₂ (· + ·) (congrArg (biprod.inl : B ⟶ B ⊞ D).hom a) (congrArg (biprod.inr : D ⟶ B ⊞ D).hom b)).trans ?_
    exact (congrArg₂ (· + ·) (map_zero (biprod.inl : B ⟶ B ⊞ D).hom) (map_zero (biprod.inr : D ⟶ B ⊞ D).hom)).trans (add_zero _)
  · let A : ModuleCat.{0} k := Hh k 0 ↥(U ∩ V); let B : ModuleCat.{0} k := Hh k 0 U; let D : ModuleCat.{0} k := Hh k 0 V
    refine (fst_lift (A := A) (B := B) (D := D) (ModuleCat.ofHom (hm k 0 (il U V))) (-ModuleCat.ofHom (hm k 0 (ir U V))) (δ.hom x)).symm.trans (Eq.trans ?_ (map_zero (biprod.fst : B ⊞ D ⟶ B).hom))
    exact congrArg (fun y => (biprod.fst : B ⊞ D ⟶ B) y) (congrArg (fun f => ModuleCat.Hom.hom f x) z1)
  · let I : ModuleCat.{0} k := Hh k 1 ↥(U ∩ V); let A : ModuleCat.{0} k := Hh k 1 U; let B : ModuleCat.{0} k := Hh k 1 V; let D : ModuleCat.{0} k := Hh k 1 X
    obtain ⟨z, hz⟩ := e2 _ ((desc_in (A := A) (B := B) (D := D) (ModuleCat.ofHom (hm k 1 (vl U))) (ModuleCat.ofHom (hm k 1 (vl V))) u v).trans h)
    exact ⟨z, (fst_in (A := A) (B := B) u v).symm.trans ((congrArg (fun y => (biprod.fst : A ⊞ B ⟶ A) y) hz).symm.trans (fst_lift (A := I) (B := A) (D := B) (ModuleCat.ofHom (hm k 1 (il U V))) (-ModuleCat.ofHom (hm k 1 (ir U V))) z))⟩
  · exact congrArg (fun f => f.hom x) (TopCat.mv_naturality (X := Xt) (Y := Xt) R hU hV hUV hU hV hUV (TopCat.ofHom T) h1 h2 1 0)

/-! ### degree zero -/
variable (k) in
/-- the class of a point -/
def pt (x : X) : Hh k 0 X := (singularHomology₀Section (ModuleCat.of k k) (X := TopCat.of X) x).hom (1 : k)

theorem hm_pt {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (x : X) : hm k 0 f (pt k x) = pt k (f x) :=
  congrArg (fun g => g.hom (1 : k)) (singularHomology₀Section_naturality (ModuleCat.of k k) (X := TopCat.of X) (Y := TopCat.of Y) (TopCat.ofHom f) x)

theorem pt_joined {x y : X} (h : Joined x y) : pt k x = pt k y :=
  congrArg (fun g => g.hom (1 : k)) (singularHomology₀Section_eq_of_joined (ModuleCat.of k k) (X := TopCat.of X) h)

theorem h0_ext {M : ModuleCat.{0} k} {f g : Hh k 0 X →ₗ[k] M} (h : ∀ x, f (pt k x) = g (pt k x)) : f = g := by
  have := singularHomology₀_hom_ext (ModuleCat.of k k) (X := TopCat.of X) (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g) fun x =>
    ModuleCat.hom_ext (LinearMap.ext_ring (h x))
  exact congrArg ModuleCat.Hom.hom this

theorem h0_desc {M : ModuleCat.{0} k} (v : X → M) (hv : ∀ x y, Joined x y → v x = v y) : ∃ f : Hh k 0 X →ₗ[k] M, ∀ x, f (pt k x) = v x := by
  refine ⟨(singularHomology₀Desc (ModuleCat.of k k) (X := TopCat.of X) (fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton k M (v x))) fun x y γ => by rw [hv x y ⟨γ⟩]).hom, fun x => ?_⟩
  have := singularHomology₀Section_singularHomology₀Desc (ModuleCat.of k k) (X := TopCat.of X) (Y := M) (fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton k M (v x))) (fun x y γ => by rw [hv x y ⟨γ⟩]) x
  exact (congrArg (fun g => ModuleCat.Hom.hom g (1 : k)) this).trans (one_smul k (v x))

variable (k) in
/-- the augmentation -/
theorem aug_ex (X : Type) [TopologicalSpace X] : ∃ f : Hh k 0 X →ₗ[k] k, ∀ x, f (pt k x) = 1 := h0_desc (M := ModuleCat.of k k) (fun _ => (1 : k)) fun _ _ _ => rfl
variable (k) in
def aug (X : Type) [TopologicalSpace X] : Hh k 0 X →ₗ[k] k := (aug_ex k X).choose
theorem aug_pt (x : X) : aug k X (pt k x) = 1 := (aug_ex k X).choose_spec x

theorem aug_hm {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) (w : Hh k 0 X) : aug k Y (hm k 0 f w) = aug k X w := by
  have : aug k Y ∘ₗ hm k 0 f = aug k X := h0_ext (M := ModuleCat.of k k) fun x => by
    show aug k Y (hm k 0 f (pt k x)) = _
    rw [hm_pt, aug_pt, aug_pt]
  exact LinearMap.congr_fun this w

theorem eq_aug [PathConnectedSpace X] (x : X) (w : Hh k 0 X) : w = aug k X w • pt k x := by
  have : LinearMap.id = (LinearMap.toSpanSingleton k (Hh k 0 X) (pt k x)) ∘ₗ aug k X := h0_ext fun y => by
    show pt k y = aug k X (pt k y) • pt k x
    rw [aug_pt, one_smul]; exact pt_joined (PathConnectedSpace.joined y x)
  exact LinearMap.congr_fun this w

theorem hm_zero [PathConnectedSpace X] {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (w : Hh k 0 Y) : hm k 0 f w = 0 ↔ aug k Y w = 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  constructor
  · intro h; rw [← aug_hm f, h, map_zero]
  · intro h; rw [eq_aug x (hm k 0 f w), aug_hm, h, zero_smul]

variable (k) in
/-- the homology in degree zero of a finite discrete space -/
theorem h0_disc [Nontrivial k] (M : Type) [TopologicalSpace M] [DiscreteTopology M] [Finite M] : Module.Free k (Hh k 0 M) ∧ Module.Finite k (Hh k 0 M) ∧ Module.finrank k (Hh k 0 M) = Nat.card M := by
  classical
  haveI := Fintype.ofFinite M
  obtain ⟨f, hf⟩ := h0_desc (X := M) (M := ModuleCat.of k (M → k)) (fun x => (Pi.single x 1 : M → k)) fun x y h => by
    have : x = y := by
      haveI : TotallyDisconnectedSpace M := inferInstance
      obtain ⟨p⟩ := h
      have := (isPreconnected_range p.continuous).subsingleton (Set.mem_range_self 0) (Set.mem_range_self 1)
      simpa using this
    rw [this]
  let g : (M → k) →ₗ[k] Hh k 0 M := ∑ x, (LinearMap.toSpanSingleton k (Hh k 0 M) (pt k x)) ∘ₗ LinearMap.proj x
  have hg : ∀ u, g u = ∑ x, u x • pt k x := fun u => by simp [g]
  have h1 : g ∘ₗ (show Hh k 0 M →ₗ[k] (M → k) from f) = LinearMap.id := h0_ext fun x => by
    show g (f (pt k x)) = pt k x
    rw [hf, hg, Finset.sum_eq_single x]
    · rw [Pi.single_eq_same, one_smul]
    · intro y _ hy; rw [Pi.single_eq_of_ne hy, zero_smul]
    · intro h; exact absurd (Finset.mem_univ x) h
  have h2 : (show Hh k 0 M →ₗ[k] (M → k) from f) ∘ₗ g = LinearMap.id := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
    show f (g (Pi.single x 1)) = Pi.single x 1
    rw [hg, map_sum, Finset.sum_eq_single x]
    · rw [Pi.single_eq_same, one_smul, hf]
    · intro y _ hy; rw [Pi.single_eq_of_ne hy, zero_smul, map_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  let e : Hh k 0 M ≃ₗ[k] (M → k) := LinearEquiv.ofLinear _ g h2 h1
  exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]⟩

variable (k) in
theorem h1_disc (M : Type) [TopologicalSpace M] [DiscreteTopology M] : Subsingleton (Hh k 1 M) :=
  ModuleCat.isZero_iff_subsingleton.mp (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} k) 1 (ModuleCat.of k k) (TopCat.of M) one_ne_zero)
variable (k) in
theorem h1_contr (M : Type) [TopologicalSpace M] [ContractibleSpace M] : Subsingleton (Hh k 1 M) :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of k k) (TopCat.of M) one_ne_zero)

/-- a homotopy equivalence gives an isomorphism -/
def eqv {Y : Type} [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : Hh k n X ≃ₗ[k] Hh k n Y :=
  LinearEquiv.ofBijective (hm k n e.toFun) (ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap k n e)

/-! ### spaces with a cyclic symmetry -/
/-- the norm of a linear map -/
def Nm {M : Type*} [AddCommGroup M] [Module k M] (t : M →ₗ[k] M) (d : ℕ) : M →ₗ[k] M := ∑ i ∈ Finset.range d, t ^ i

theorem Nm_ap {M : Type*} [AddCommGroup M] [Module k M] (t : M →ₗ[k] M) (d : ℕ) (x : M) : Nm t d x = ∑ i ∈ Finset.range d, (t ^ i) x := by simp [Nm]

theorem Nm_nat {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M'] {t : M →ₗ[k] M} {t' : M' →ₗ[k] M'} (f : M →ₗ[k] M') (h : ∀ x, f (t x) = t' (f x)) (d : ℕ) (x : M) :
    f (Nm t d x) = Nm t' d (f x) := by
  have : ∀ i x, f ((t ^ i) x) = (t' ^ i) (f x) := fun i => by
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
  rw [Nm_ap, Nm_ap, map_sum]; exact Finset.sum_congr rfl fun i _ => this i x

theorem Nm_fix {M : Type*} [AddCommGroup M] [Module k M] {t : M →ₗ[k] M} {x : M} (h : t x = x) (d : ℕ) : Nm t d x = d • x := by
  have : ∀ i, (t ^ i) x = x := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, Module.End.mul_apply, h, ih]
  rw [Nm_ap, Finset.sum_congr rfl fun i _ => this i, Finset.sum_const, Finset.card_range]

theorem t_Nm {M : Type*} [AddCommGroup M] [Module k M] {t : M →ₗ[k] M} {d : ℕ} (h : t ^ d = 1) (x : M) : t (Nm t d x) = Nm t d x := by
  rw [Nm_ap, map_sum]
  have e : ∀ i, t ((t ^ i) x) = (t ^ (i + 1)) x := fun i => by rw [pow_succ', Module.End.mul_apply]
  rw [Finset.sum_congr rfl fun i _ => e i]
  have a := Finset.sum_range_succ (fun i => (t ^ i) x) d
  rw [Finset.sum_range_succ' (fun i => (t ^ i) x) d, h, pow_zero] at a
  exact add_right_cancel a

theorem hm_pow (n : ℕ) (T : C(X, X)) (i : ℕ) (x : Hh k n X) : (hm k n T ^ i) x = hm k n ⟨T^[i], T.continuous.iterate i⟩ x := by
  induction i with
  | zero => exact (singularHomologyMap_id x).symm
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← singularHomologyMap_comp]
    congr 2; ext y; exact (Function.iterate_succ_apply' T i y).symm

theorem hm_ord (n : ℕ) {T : C(X, X)} {d : ℕ} (hT : ∀ x, T^[d] x = x) : hm k n T ^ d = 1 := by
  refine LinearMap.ext fun x => ?_
  rw [hm_pow, show (⟨T^[d], T.continuous.iterate d⟩ : C(X, X)) = ContinuousMap.id X from ContinuousMap.ext hT, singularHomologyMap_id]; rfl

variable (k) in
/-- `X` is path connected, `H_1(X)` is free of the rank `r`, and the norm of `T` is zero on it -/
def Cov (T : C(X, X)) (d r : ℕ) : Prop :=
  PathConnectedSpace X ∧ Module.Free k (Hh k 1 X) ∧ Module.Finite k (Hh k 1 X) ∧ Module.finrank k (Hh k 1 X) = r ∧ ∀ x : Hh k 1 X, Nm (hm k 1 T) d x = 0

variable [IsDomain k] [IsPrincipalIdealRing k] [CharZero k]
theorem tf {M : Type*} [AddCommGroup M] [Module k M] [Module.Free k M] {d : ℕ} (hd : 1 ≤ d) {x : M} (h : d • x = 0) : x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (by omega))

theorem Cov.zero [ContractibleSpace X] (T : C(X, X)) (d : ℕ) : Cov k T d 0 := by
  haveI := h1_contr k X
  exact ⟨inferInstance, inferInstance, inferInstance, Module.finrank_zero_of_subsingleton, fun x => Subsingleton.elim _ _⟩

theorem Cov.homeo {Y : Type} [TopologicalSpace Y] {T : C(X, X)} {T' : C(Y, Y)} {d r : ℕ} (h : Cov k T d r) (e : X ≃ₜ Y) (he : ∀ x, e (T x) = T' (e x)) : Cov k T' d r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  let E := eqv (k := k) e.toHomotopyEquiv 1
  have hE : ∀ x, E (hm k 1 T x) = hm k 1 T' (E x) := fun x => by
    show hm k 1 (e : C(X, Y)) (hm k 1 T x) = hm k 1 T' (hm k 1 (e : C(X, Y)) x)
    rw [← singularHomologyMap_comp, ← singularHomologyMap_comp]
    congr 2; ext y; exact he y
  refine ⟨e.surjective.pathConnectedSpace e.continuous, Module.Free.of_equiv E, Module.Finite.equiv E, by rw [← E.finrank_eq, h4], fun x => ?_⟩
  obtain ⟨y, rfl⟩ := E.surjective x
  exact (Nm_nat (t := hm k 1 T) (t' := hm k 1 T') E.toLinearMap hE d y).symm.trans ((congrArg E (h5 y)).trans (map_zero E))

theorem vl_nat (T : C(X, X)) (h1 : Set.MapsTo T U U) (n : ℕ) (u : Hh k n U) : hm k n (vl U) (hm k n (rs T h1) u) = hm k n T (hm k n (vl U) u) := by
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp]; rfl
theorem il_nat (T : C(X, X)) (h1 : Set.MapsTo T U U) (h2 : Set.MapsTo T V V) (n : ℕ) (u : Hh k n ↥(U ∩ V)) :
    hm k n (il U V) (hm k n (rs T (h1.inter_inter h2)) u) = hm k n (rs T h1) (hm k n (il U V) u) := by
  rw [← singularHomologyMap_comp, ← singularHomologyMap_comp]; rfl

/-- **glue along `d` contractible pieces** -/
theorem glue (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (T : C(X, X)) (h1 : Set.MapsTo T U U) (h2 : Set.MapsTo T V V) {d r : ℕ} (hd : 1 ≤ d) (hT : ∀ x, T^[d] x = x)
    (cU : Cov k (rs T h1) d r) (pV : PathConnectedSpace V) (zV : Subsingleton (Hh k 1 V)) {M : Type} [TopologicalSpace M] [DiscreteTopology M] [Finite M] (hM : Nat.card M = d)
    (e : ContinuousMap.HomotopyEquiv ↥(U ∩ V) M) (hj : ∀ x y : ↥(U ∩ V), ∃ j, Joined y ((rs T (h1.inter_inter h2))^[j] x)) : Cov k T d (r + (d - 1)) := by
  obtain ⟨pU, fU, nU, rU, NU⟩ := cU
  obtain ⟨δ, d1, d2, d3, d4, d5, d6⟩ := mv (k := k) hU hV hUV
  set S := rs T (h1.inter_inter h2) with hS
  have hSd : ∀ x, S^[d] x = x := fun x => Subtype.ext (by
    have : ∀ i, (S^[i] x).1 = T^[i] x.1 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
    rw [this, hT])
  haveI zI : Subsingleton (Hh k 1 ↥(U ∩ V)) := by haveI := h1_disc k M; exact (eqv (k := k) e 1).toEquiv.subsingleton
  obtain ⟨f0, n0, r0⟩ := h0_disc k M
  let E0 := eqv (k := k) e 0
  haveI : Module.Free k (Hh k 0 ↥(U ∩ V)) := Module.Free.of_equiv E0.symm
  haveI : Module.Finite k (Hh k 0 ↥(U ∩ V)) := Module.Finite.equiv E0.symm
  have r0' : Module.finrank k (Hh k 0 ↥(U ∩ V)) = d := by rw [E0.finrank_eq, r0, hM]
  obtain ⟨m⟩ : Nonempty M := (Nat.card_pos_iff.1 (by omega)).1
  let p : ↥(U ∩ V) := e.invFun m
  -- the kernel of the augmentation
  let K := LinearMap.ker (aug k ↥(U ∩ V))
  have hK : ∀ w, w ∈ K ↔ ∃ x, δ x = w := fun w => by
    constructor
    · intro h; exact d3 w ((hm_zero _ _).2 h) ((hm_zero _ _).2 h)
    · rintro ⟨x, rfl⟩; exact (hm_zero (il U V) _).1 (d4 x)
  have rK : Module.finrank k K = d - 1 := by
    have a := LinearMap.finrank_range_add_finrank_ker (aug k ↥(U ∩ V))
    have b : LinearMap.range (aug k ↥(U ∩ V)) = ⊤ := LinearMap.range_eq_top.2 fun z => ⟨z • pt k p, by rw [map_smul, aug_pt, smul_eq_mul, mul_one]⟩
    rw [b, finrank_top, Module.finrank_self, r0'] at a
    show Module.finrank k (LinearMap.ker (aug k ↥(U ∩ V))) = _
    omega
  -- the map of `H_1(U)`
  have inj : Function.Injective (hm k 1 (vl U)) := (injective_iff_map_eq_zero _).2 fun u hu => by
    obtain ⟨z, hz⟩ := d5 u 0 (by rw [hu, map_zero, add_zero])
    rw [hz, Subsingleton.elim z 0, map_zero]
  have rg : ∀ x, δ x = 0 ↔ ∃ u, hm k 1 (vl U) u = x := fun x => by
    constructor
    · intro h; obtain ⟨u, v, huv⟩ := d1 x h
      exact ⟨u, by rw [huv, Subsingleton.elim v 0, map_zero, add_zero]⟩
    · rintro ⟨u, rfl⟩; simpa using d2 u 0
  let δ' : Hh k 1 X →ₗ[k] K := δ.codRestrict K fun x => (hK _).2 ⟨x, rfl⟩
  have sδ : Function.Surjective δ' := fun w => by obtain ⟨x, hx⟩ := (hK _).1 w.2; exact ⟨x, Subtype.ext hx⟩
  have kδ : LinearMap.ker δ' = LinearMap.range (hm k 1 (vl U)) := by
    ext x; rw [LinearMap.mem_ker, LinearMap.mem_range, ← rg]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let i1 : Hh k 1 U ≃ₗ[k] LinearMap.ker δ' := (LinearEquiv.ofInjective _ inj).trans (LinearEquiv.ofEq _ _ kδ.symm)
  haveI : Module.Free k (LinearMap.ker δ') := Module.Free.of_equiv i1
  haveI : Module.Finite k (LinearMap.ker δ') := Module.Finite.equiv i1
  haveI : Module.Finite k K := inferInstance
  haveI : Module.Free k K := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_lifting_property δ' LinearMap.id sδ
  have hs' : ∀ w, δ' (s w) = w := fun w => LinearMap.congr_fun hs w
  let q : Hh k 1 X ≃ₗ[k] LinearMap.ker δ' × K :=
    { toFun := fun x => (⟨x - s (δ' x), by rw [LinearMap.mem_ker, map_sub, hs', sub_self]⟩, δ' x)
      invFun := fun y => y.1.1 + s y.2
      map_add' := fun x y => Prod.ext (Subtype.ext (by simp only [map_add]; show _ = (x - s (δ' x)) + (y - s (δ' y)); abel)) (map_add _ _ _)
      map_smul' := fun c x => Prod.ext (Subtype.ext (by simp only [map_smul]; show _ = c • (x - s (δ' x)); rw [smul_sub])) (map_smul _ _ _)
      left_inv := fun x => sub_add_cancel _ _
      right_inv := fun y => by
        have h : δ' (y.1.1 + s y.2) = y.2 := by rw [map_add, hs', LinearMap.mem_ker.1 y.1.2, zero_add]
        refine Prod.ext (Subtype.ext ?_) h
        show y.1.1 + s y.2 - s (δ' (y.1.1 + s y.2)) = _
        rw [h, add_sub_cancel_right] }
  haveI fX : Module.Free k (Hh k 1 X) := Module.Free.of_equiv q.symm
  haveI nX : Module.Finite k (Hh k 1 X) := Module.Finite.equiv q.symm
  haveI := pU; haveI := pV
  refine ⟨?_, fX, nX, by rw [q.finrank_eq, Module.finrank_prod, rK, ← i1.finrank_eq, rU], fun x => ?_⟩
  · have a : IsPathConnected (U ∪ V) := (isPathConnected_iff_pathConnectedSpace.2 pU).union (isPathConnected_iff_pathConnectedSpace.2 pV) ⟨p.1, p.2⟩
    rw [hUV] at a; exact pathConnectedSpace_iff_univ.2 a
  · have hσ : ∀ y : ↥(U ∩ V), Nm (hm k 0 S) d (pt k y) = Nm (hm k 0 S) d (pt k p) := fun y => by
      obtain ⟨j, hj⟩ := hj p y
      rw [pt_joined hj]
      have : ∀ j, Nm (hm k 0 S) d (pt k (S^[j] p)) = Nm (hm k 0 S) d (pt k p) := fun j => by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', ← hm_pt, ← Nm_nat (t := hm k 0 S) (t' := hm k 0 S) (hm k 0 S) (fun _ => rfl), t_Nm (hm_ord 0 hSd), ih]
      exact this j
    have hN : ∀ w : Hh k 0 ↥(U ∩ V), Nm (hm k 0 S) d w = aug k _ w • Nm (hm k 0 S) d (pt k p) := fun w => by
      have : Nm (hm k 0 S) d = (LinearMap.toSpanSingleton k (Hh k 0 ↥(U ∩ V)) (Nm (hm k 0 S) d (pt k p))) ∘ₗ aug k _ := h0_ext fun y => by
        show Nm (hm k 0 S) d (pt k y) = aug k _ (pt k y) • Nm (hm k 0 S) d (pt k p)
        rw [aug_pt, one_smul, hσ]
      exact LinearMap.congr_fun this w
    have a : δ (Nm (hm k 1 T) d x) = 0 := by
      rw [Nm_nat (t' := hm k 0 S) δ (fun y => (d6 T h1 h2 y).symm), hN, show aug k _ (δ x) = 0 from (hK _).2 ⟨x, rfl⟩, zero_smul]
    obtain ⟨u, hu⟩ := (rg _).1 a
    have b : Nm (hm k 1 T) d (Nm (hm k 1 T) d x) = 0 := by
      rw [← hu, ← Nm_nat (t := hm k 1 (rs T h1)) (hm k 1 (vl U)) (vl_nat T h1 1), NU, map_zero]
    rw [Nm_fix (t_Nm (hm_ord 1 hT) x)] at b
    exact tf (k := k) hd b

/-- **the last piece** -/
theorem cap (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (T : C(X, X)) (h1 : Set.MapsTo T U U) (h2 : Set.MapsTo T V V) {d r : ℕ} (hd : 1 ≤ d)
    (cU : Cov k (rs T h1) d r) (zV : Subsingleton (Hh k 1 V)) (pI : PathConnectedSpace ↥(U ∩ V))
    (hh : ContinuousMap.Homotopic (rs T (h1.inter_inter h2)) (ContinuousMap.id _)) : Module.Free k (Hh k 1 X) ∧ Module.finrank k (Hh k 1 X) = r := by
  obtain ⟨pU, fU, nU, rU, NU⟩ := cU
  obtain ⟨δ, d1, d2, d3, d4, d5, d6⟩ := mv (k := k) hU hV hUV
  obtain ⟨p⟩ : Nonempty ↥(U ∩ V) := inferInstance
  have dz : ∀ x, δ x = 0 := fun x => by
    have := (hm_zero (il U V) _).1 (d4 x)
    rw [eq_aug p (δ x), this, zero_smul]
  have inj : Function.Injective (hm k 1 (vl U)) := (injective_iff_map_eq_zero _).2 fun u hu => by
    obtain ⟨z, hz⟩ := d5 u 0 (by rw [hu, map_zero, add_zero])
    have a : hm k 1 (rs T h1) u = u := by
      have c : hm k 1 (rs T (h1.inter_inter h2)) = LinearMap.id := (singularHomologyMap_eq_of_homotopic k 1 hh).trans singularHomologyMap_id'
      rw [hz, ← il_nat T h1 h2 1 z, c]; rfl
    have b := NU u
    rw [Nm_fix a] at b
    exact tf (k := k) hd b
  have sur : Function.Surjective (hm k 1 (vl U)) := fun x => by
    obtain ⟨u, v, h⟩ := d1 x (dz x)
    exact ⟨u, by rw [h, Subsingleton.elim v 0, map_zero, add_zero]⟩
  let E := LinearEquiv.ofBijective _ ⟨inj, sur⟩
  exact ⟨Module.Free.of_equiv E, by rw [← E.finrank_eq, rU]⟩
end MilnorFibres.HomologyOfCovers
end
