/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Chain
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.MapMemFacesPush
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Set.Card
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step10.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step1.Main
public import Library.ParkingComplex.Step11.Main
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step10.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step4.RelPreds
public import Library.ParkingComplex.Step4.RelChain
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.MilnorTools.SubMemMov
public import Library.ParkingComplex.Step9.Main
public import Library.MilnorTools.ToRightInsInl
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.CJCoordOther
public import Library.ParkingComplex.Step26.Main
public import Library.ParkingComplex.Step60.Gamma
public import Library.ParkingComplex.Step13.Para
public import Library.ParkingComplex.Step73.Supp
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step16.CpfApi
public import Mathlib
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step44.Vert
public import Library.ParkingComplex.Step49.Main
public import Library.MilnorTools.ProdOtherColourFundW
public import Library.MilnorTools.EGamGam
public import Batteries.Tactic.OpenPrivate
public import Library.ParkingComplex.Step6.Main
public import Library.ParkingComplex.Step71.Main
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step43.Main
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Library.ParkingComplex.Step59.OppAux
public import Library.ParkingComplex.Step73.Main
public import Library.MilnorTools.RotPEqRotMSwap

@[expose] public section

/-!
# The roots, the labels and the group of the components of the complement of a set of nodes

Setting. `N` is a set of nodes, and `P_0, …, P_(r-1)` are the connected components of the Coxeter graph on the nodes outside `N`. `W_K` is the parabolic subgroup of a set `K` of nodes, with its own Coxeter system, and `em` is the inclusion of the span of the simple roots of `K`.

HAND PROOF.
1. (`em_form`, `rep_em`) `em` keeps the form. `W_K` acts on this span as in its own geometric representation: this is true for the generators, and so for all elements.
2. (`pos_descend`, `root_descend`, `apos_descend`) A positive root of `W` with support in `K` is a root of `W_K`. Proof by induction on the depth: a positive root that is not simple is `s_i` of a smaller positive root with support in `K`.
3. (`comps_exist`, `one_comp`, `apos_comp`) The support of a root is connected. So a root with the coordinate `0` at `N` has its support in one component.
4. (`form_zero`, `orth`) Simple roots of different components are orthogonal, so the spans of different components are orthogonal.
5. (`compat_par`, `compat_cross`, `compat_neg`) The compatibility of two labels is computed from the form, the coordinates and the colours. So labels of `W_K` are compatible in `W_K` if and only if they are compatible in `W`; labels of different components are compatible; and the label `-α_i` is compatible with exactly the labels with the coordinate `0` at `i`.
6. (`tt_orth`) Let `t(x) = λ(x) - λ_K(x)` be the difference of the weight vectors of `x` in `W` and in `W_K`. Both have the same pairing with the simple roots of `K`, and both are orthogonal to the simple roots of the other components. So `t(x)` is orthogonal to all simple roots outside `N`.
7. (`split_ex`, `glue_ex`) An element of the parabolic subgroup of the complement of `N` acts on the span of each component as an element of the group of this component, by the generators. Conversely, the product of elements of the component groups is one element with these parts, because the elements of one component fix the spans of the others.

FIDELITY. This is a support file. It states no printed result.
-/

namespace FUSSLINK

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the finite set structure of a set of nodes (any one would do) -/
@[instance_reducible]
noncomputable def setFin {B : Type} [Fintype B] (K : Set B) : Fintype K := Fintype.ofFinite K

attribute [local instance] setFin

section Para

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "φ" => F16.CoxeterMatrix.geometricForm

/-- the standard parabolic subgroup `W_K` with its Coxeter system -/
noncomputable abbrev pcs (K : Set B) : CoxeterSystem (F13.restrictMatrix M K) (F13.parabolic cs K) := F59.OppAux.compCs cs K

/-- the inclusion of the span of the simple roots of `K` -/
noncomputable abbrev em (K : Set B) : (K →₀ ℝ) → (B →₀ ℝ) := Finsupp.mapDomain Subtype.val

/-- the colouring of `K` -/
noncomputable abbrev pchi {cs : CoxeterSystem M W} (χ : Bicolouring cs) (K : Set B) : Bicolouring (pcs cs K) := F59.OppAux.compChi cs χ K

variable {cs}

omit [Fintype B] [DecidableEq B] in
theorem em_inj (K : Set B) : Function.Injective (em K) := Finsupp.mapDomain_injective Subtype.val_injective

omit [Fintype B] [DecidableEq B] in
theorem em_at {K : Set B} (x : K →₀ ℝ) (i : K) : em K x i.1 = x i := Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i

omit [Fintype B] [DecidableEq B] in
theorem em_off {K : Set B} (x : K →₀ ℝ) {i : B} (hi : i ∉ K) : em K x i = 0 :=
  Finsupp.mapDomain_of_notMem_range x i (by rintro ⟨k, rfl⟩; exact hi k.2)

omit [Fintype B] [DecidableEq B] in
theorem em_add {K : Set B} (x y : K →₀ ℝ) : em K (x + y) = em K x + em K y := Finsupp.mapDomain_add

omit [Fintype B] [DecidableEq B] in
theorem em_neg {K : Set B} (x : K →₀ ℝ) : em K (-x) = -em K x := F59.OppAux.mapDomain_neg' _ _

omit [Fintype B] [DecidableEq B] in
theorem em_sub {K : Set B} (x y : K →₀ ℝ) : em K (x - y) = em K x - em K y := by rw [sub_eq_add_neg, em_add, em_neg, ← sub_eq_add_neg]

omit [Fintype B] [DecidableEq B] in
theorem em_smul {K : Set B} (c : ℝ) (x : K →₀ ℝ) : em K (c • x) = c • em K x := Finsupp.mapDomain_smul c x

omit [Fintype B] [DecidableEq B] in
theorem em_simple {K : Set B} (i : K) : em K (simpleRoot i) = simpleRoot i.1 := F59.OppAux.mapDomain_simpleRoot _ i

omit [Fintype B] [DecidableEq B] in
theorem em_form {K : Set B} (x y : K →₀ ℝ) : φ M (em K x) (em K y) = φ (F13.restrictMatrix M K) x y := F13.Para.form_embed M K x y

omit [DecidableEq B] in
theorem rep_simple {K : Set B} (i : K) (x : K →₀ ℝ) : ρ cs (cs.simple i.1) (em K x) = em K (ρ (pcs cs K) ((pcs cs K).simple i) x) := by
  rw [F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, em_sub, em_smul, em_simple, ← em_form, em_simple]

omit [DecidableEq B] in
/-- the elements of `W_K` act on the span of the simple roots of `K` as in the group `W_K` -/
theorem rep_em {K : Set B} (g : F13.parabolic cs K) : ∀ x : K →₀ ℝ, ρ cs g.1 (em K x) = em K (ρ (pcs cs K) g x) := by
  refine (pcs cs K).simple_induction (p := fun g => ∀ x : K →₀ ℝ, ρ cs g.1 (em K x) = em K (ρ (pcs cs K) g x)) g ?_ ?_ ?_
  · intro i x
    rw [F59.OppAux.compCs_simple, rep_simple]
  · intro x; simp
  · intro a b ha hb x
    rw [Subgroup.coe_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]

omit [Fintype B] [DecidableEq B] [Finite W] in
/-- a vector orthogonal to a pair with zero products -/
theorem form_zero {x y : B →₀ ℝ} (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → φ M (simpleRoot i) (simpleRoot j) = 0) : φ M x y = 0 := by
  have hx : x = x.sum fun i a => a • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    exact Finsupp.sum_congr fun i _ => by simp [simpleRoot]
  have hy : y = y.sum fun i a => a • (simpleRoot i : B →₀ ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single y]
    exact Finsupp.sum_congr fun i _ => by simp [simpleRoot]
  have h1 : ∀ i, x i ≠ 0 → φ M (simpleRoot i) y = 0 := by
    intro i hi
    rw [hy, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [map_smul, h i j hi (Finsupp.mem_support_iff.1 hj), smul_zero]
  rw [F16.Glue.geometricForm_comm, hx, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, F16.Glue.geometricForm_comm, h1 i (Finsupp.mem_support_iff.1 hi), smul_zero]

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem simple_two {i j : B} (h : M i j = 2) : φ M (simpleRoot i) (simpleRoot j) = 0 := by
  rw [F16.CoxeterMatrix.geometricForm, simpleRoot, simpleRoot, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single]
  simp [h]

omit [DecidableEq B] in
/-- a positive root of `W` with support in `K` is a positive root of `W_K` -/
theorem pos_descend (K : Set B) : ∀ b ∈ positiveRoots cs, (∀ i, i ∉ K → b i = 0) → ∃ x ∈ positiveRoots (pcs cs K), em K x = b := by
  classical
  refine F73.RootApi.posRoot_induction cs _ ?_ ?_
  · intro i hi
    have hk : i ∈ K := by
      by_contra hk
      have := hi i hk
      simp [simpleRoot] at this
    exact ⟨simpleRoot ⟨i, hk⟩, F20.TauApi.TauInt.simpleRoot_mem_positiveRoots _ _, em_simple _⟩
  · intro b hb i hi _ _ ih hs
    have hk : i ∈ K := by
      by_contra hk
      exact hi.ne' (hs i hk)
    obtain ⟨x, hx, he⟩ := ih fun j hj => by
      have hij : i ≠ j := fun h => hj (h ▸ hk)
      rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, hs j hj]
      simp [simpleRoot, Finsupp.single_apply, hij]
    have hy : em K (ρ (pcs cs K) ((pcs cs K).simple ⟨i, hk⟩) x) = b := by
      rw [← rep_simple, he]
      change ρ cs (cs.simple i) (ρ cs (cs.simple i) b) = b
      rw [← Module.End.mul_apply, ← map_mul, cs.simple_mul_simple_self, map_one, Module.End.one_apply]
    refine ⟨ρ (pcs cs K) ((pcs cs K).simple ⟨i, hk⟩) x, ⟨F9.Glue.geometricRepresentation_mem_roots (pcs cs K) _ hx.1, fun j => ?_⟩, hy⟩
    rw [← em_at, hy]; exact hb.2 _

omit [DecidableEq B] in
theorem root_descend (K : Set B) {b : B →₀ ℝ} (hb : b ∈ roots cs) (hs : ∀ i, i ∉ K → b i = 0) : ∃ x ∈ roots (pcs cs K), em K x = b := by
  classical
  rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hb with h | h
  · obtain ⟨x, hx, he⟩ := pos_descend K b h hs
    exact ⟨x, hx.1, he⟩
  · obtain ⟨x, hx, he⟩ := pos_descend K (-b) h fun i hi => by rw [Finsupp.neg_apply, hs i hi, neg_zero]
    obtain ⟨u, i, hu⟩ := hx.1
    refine ⟨-x, ⟨u * (pcs cs K).simple i, i, ?_⟩, by rw [em_neg, he, neg_neg]⟩
    rw [map_mul, Module.End.mul_apply, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricForm_simpleRoot_self, ← hu, ← map_neg]
    congr 1
    rw [mul_one, two_smul]; abel

omit [DecidableEq B] in
/-- an almost positive root of `W` with support in `K` is one of `W_K` -/
theorem apos_descend (K : Set B) {b : B →₀ ℝ} (hb : b ∈ aPos cs) (hs : ∀ i, i ∉ K → b i = 0) : ∃ x ∈ aPos (pcs cs K), em K x = b := by
  rcases (F16.mem_aPos cs b).1 hb with h | ⟨i, rfl⟩
  · obtain ⟨x, hx, he⟩ := pos_descend K b h hs
    exact ⟨x, (F16.mem_aPos _ x).2 (Or.inl hx), he⟩
  · have hk : i ∈ K := by
      by_contra hk
      have := hs i hk
      simp [simpleRoot] at this
    exact ⟨-simpleRoot ⟨i, hk⟩, (F16.mem_aPos _ _).2 (Or.inr ⟨_, rfl⟩), by rw [em_neg, em_simple]⟩

end Para

section Comps

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

omit [Fintype B] [DecidableEq B] in
theorem adj_iff {a b : B} : (coxeterGraph M).Adj a b ↔ a ≠ b ∧ M a b ≠ 2 := by
  unfold F16.coxeterGraph
  simp only [SimpleGraph.fromRel_adj, M.symmetric b a, or_self, ne_eq]

/-- **THE COMPONENTS OF THE COMPLEMENT OF `N`**: the sets `P 0, ..., P (r-1)` of nodes are the vertex sets of the connected components of the Coxeter graph on the nodes outside `N`: they
cover the complement of `N`, they are disjoint, nodes of different sets commute, and each `P j` carries a connected Coxeter graph. So `W_(I-N)` is the product of the irreducible standard
parabolic subgroups `W_(P j)`. -/
structure Comps (M : CoxeterMatrix B) (N : Finset B) {r : ℕ} (P : Fin r → Set B) : Prop where
  cover : ∀ i, i ∉ N ↔ ∃ j, i ∈ P j
  disj : ∀ j k, j ≠ k → Disjoint (P j) (P k)
  comm : ∀ j k, j ≠ k → ∀ a ∈ P j, ∀ b ∈ P k, M a b = 2
  irr : ∀ j, F16.IsIrreducible (F13.restrictMatrix M (P j))

omit [DecidableEq B] in
/-- each set `N` of nodes has such a list of components -/
theorem comps_exist (M : CoxeterMatrix B) (N : Finset B) : ∃ (r : ℕ) (P : Fin r → Set B), Comps M N P := by
  classical
  let G := (coxeterGraph M).induce {i | i ∉ N}
  let e := Finite.equivFin G.ConnectedComponent
  have hG : ∀ a b : {i | i ∉ N}, a.1 ≠ b.1 → G.connectedComponentMk a ≠ G.connectedComponentMk b → M a.1 b.1 = 2 := by
    intro a b hne h
    by_contra h2
    refine h (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_))
    exact (adj_iff (M := M)).2 ⟨hne, h2⟩
  refine ⟨_, fun j => {i | ∃ h : i ∉ N, e (G.connectedComponentMk ⟨i, h⟩) = j}, ⟨fun i => ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩, ?_, ?_, ?_⟩⟩
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro i ⟨h, h1⟩ ⟨h', h2⟩
    exact hjk (h1.symm.trans h2)
  · rintro j k hjk a ⟨ha, h1⟩ b ⟨hb, h2⟩
    refine hG ⟨a, ha⟩ ⟨b, hb⟩ ?_ ?_
    · rintro rfl; exact hjk (h1.symm.trans h2)
    · intro h; rw [h] at h1; exact hjk (h1.symm.trans h2)
  · intro j
    obtain ⟨⟨a, ha⟩, hj⟩ := (e.symm j).exists_rep
    have haj : e (G.connectedComponentMk ⟨a, ha⟩) = j := by
      have : G.connectedComponentMk ⟨a, ha⟩ = e.symm j := hj
      rw [this, Equiv.apply_symm_apply]
    refine ⟨⟨⟨a, ha, haj⟩⟩, ?_⟩
    rw [show F16.coxeterGraph (F13.restrictMatrix M {i | ∃ h : i ∉ N, e (G.connectedComponentMk ⟨i, h⟩) = j}) = (F16.coxeterGraph M).induce _ from F13.Glue.coxeterGraph_restrict M _]
    have hmem : a ∈ {i | ∃ h : i ∉ N, e (G.connectedComponentMk ⟨i, h⟩) = j} := ⟨ha, haj⟩
    apply SimpleGraph.induce_connected_of_patches a hmem
    rintro v ⟨hv, hvj⟩
    have hr : G.Reachable ⟨a, ha⟩ ⟨v, hv⟩ := SimpleGraph.ConnectedComponent.exact (e.injective (haj.trans hvj.symm))
    obtain ⟨p⟩ := hr
    let f : G →g coxeterGraph M := (SimpleGraph.Embedding.induce (G := coxeterGraph M) {i | i ∉ N}).toHom
    let q := p.map f
    refine ⟨{x | x ∈ q.support}, ?_, q.start_mem_support, q.end_mem_support, ?_⟩
    · intro x hx
      have hx' : x ∈ p.support.map f := by rw [← SimpleGraph.Walk.support_map]; exact hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
      exact ⟨y.2, by rw [← haj]; exact congrArg e (SimpleGraph.ConnectedComponent.sound (p.takeUntil y hy).reachable.symm)⟩
    · exact ((q.connected_induce_support).preconnected _ _)

namespace Comps

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "φ" => F16.CoxeterMatrix.geometricForm

include hP

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem off {j : Fin r} {i : B} (hi : i ∈ N) : i ∉ P j := fun h => (hP.cover i).2 ⟨j, h⟩ hi

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem orth {j k : Fin r} (hjk : j ≠ k) (x : P j →₀ ℝ) (y : P k →₀ ℝ) : φ M (em (P j) x) (em (P k) y) = 0 := by
  refine form_zero fun a b ha hb => simple_two (hP.comm j k hjk a ?_ b ?_)
  · by_contra h; exact ha (em_off x h)
  · by_contra h; exact hb (em_off y h)

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem orth_simple {j k : Fin r} (hjk : j ≠ k) {a : B} (ha : a ∈ P j) (y : P k →₀ ℝ) : φ M (simpleRoot a) (em (P k) y) = 0 := by
  have := hP.orth hjk (simpleRoot ⟨a, ha⟩) y
  rwa [em_simple] at this

omit [DecidableEq B] in
/-- a root with support outside `N` lies in one component -/
theorem one_comp {b : B →₀ ℝ} (hb : b ∈ roots cs) (hs : ∀ i ∈ N, b i = 0) : ∃ j, ∀ i, i ∉ P j → b i = 0 := by
  have hc := F73.Supp.root_support_connected cs b hb
  obtain ⟨⟨a, ha⟩⟩ := hc.nonempty
  have haN : a ∉ N := fun h => ha (hs a h)
  obtain ⟨j, hj⟩ := (hP.cover a).1 haN
  refine ⟨j, fun i hi => ?_⟩
  by_contra hne
  obtain ⟨p⟩ := hc.preconnected ⟨a, ha⟩ ⟨i, hne⟩
  have key : ∀ (u v : {i | b i ≠ 0}), ((coxeterGraph M).induce {i | b i ≠ 0}).Walk u v → u.1 ∈ P j → v.1 ∈ P j := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h q ih =>
      rename_i u w v
      refine fun hu => ih ?_
      obtain ⟨k, hk⟩ := (hP.cover w.1).1 fun hw => w.2 (hs _ hw)
      by_contra hw
      have hjk : j ≠ k := fun he => hw (he ▸ hk)
      exact ((adj_iff (M := M)).1 h).2 (hP.comm j k hjk _ hu _ hk)
  exact hi (key _ _ p hj)

omit [DecidableEq B] in
theorem apos_comp {b : B →₀ ℝ} (hb : b ∈ aPos cs) (hs : ∀ i ∈ N, b i = 0) : ∃ j, ∃ x ∈ aPos (pcs cs (P j)), em (P j) x = b := by
  rcases (F16.mem_aPos cs b).1 hb with h | ⟨i, rfl⟩
  · obtain ⟨j, hj⟩ := hP.one_comp h.1 hs
    exact ⟨j, apos_descend _ hb hj⟩
  · obtain ⟨j, hj⟩ := (hP.cover i).1 fun h => by have := hs i h; simp [simpleRoot] at this
    refine ⟨j, apos_descend _ hb fun k hk => ?_⟩
    have : i ≠ k := fun h => hk (h ▸ hj)
    simp [simpleRoot, Finsupp.single_apply, this]

end Comps

end Comps

end FUSSLINK

namespace FUSSLINK

open F1 F16 F18 P1OF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] setFin

section Inv

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem rep_inv (g : W) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation cs g v) = v :=
  F9.Glue.geometricRepresentation_inv_apply_apply cs g v

theorem rep_inv' (g : W) (v : B →₀ ℝ) : F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs g⁻¹ v) = v :=
  F9.Glue.geometricRepresentation_apply_inv_apply cs g v

end Inv

section F6

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the label `(b, k)` of `W_K` as a label of `W` -/
noncomputable abbrev lft (K : Set B) (a : (K →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ := (em K a.1, a.2)

omit [Fintype B] [DecidableEq B] [Group W] [Finite W] in
theorem lft_inj (K : Set B) : Function.Injective (lft K) := HXP1L43AAux.lift_injective Subtype.val_injective

omit [DecidableEq B] in
theorem lft_label {K : Set B} {m : ℕ} {a : (K →₀ ℝ) × ℕ} (ha : a.1 ∈ aPos (pcs cs K)) : lft K a ∈ FUSS.labelsM cs m ↔ a ∈ FUSS.labelsM (pcs cs K) m :=
  HXP1L43AAux.lift_label_iff cs (pcs cs K) Subtype.val Subtype.val_injective (fun _ _ => rfl) m a ha

theorem compat_par (χ : Bicolouring cs) (K : Set B) {m : ℕ} (hm : 1 ≤ m) {a b : (K →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM (pcs cs K) m) (hb : b ∈ FUSS.labelsM (pcs cs K) m) (hn : a ≠ b) :
    CompatP χ m (lft K a) (lft K b) ↔ CompatP (pchi χ K) m a b := by
  classical
  have h1 : HXP1L43AAux.liftLab Subtype.val a ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m a).1 ha).1).2 ha
  have h2 : HXP1L43AAux.liftLab Subtype.val b ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m b).1 hb).1).2 hb
  have hcol : ∀ k : K, (P1F1.swapC (pchi χ K)).colour k = (P1F1.swapC χ).colour k.1 := fun _ => rfl
  change CompatP χ m (HXP1L43AAux.liftLab Subtype.val a) (HXP1L43AAux.liftLab Subtype.val b) ↔ _
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_all cs (P1F1.swapC χ) m hm h1 h2 ((HXP1L43AAux.lift_injective Subtype.val_injective).ne hn),
    HXP1L43AAux.criterion_all (pcs cs K) (P1F1.swapC (pchi χ K)) m hm ha hb hn, HXP1L43AAux.encode_map _ _ _ Subtype.val_injective hcol,
    HXP1L43AAux.encode_map _ _ _ Subtype.val_injective hcol]
  exact HXP1L43AAux.related_map M _ _ _ _ Subtype.val_injective (fun _ _ => rfl) hcol _ _

omit [DecidableEq B] [Group W] [Finite W] in
theorem formE_zero (c : B → Bool) {a b : B →₀ ℝ} (h : ∀ j k, a j ≠ 0 → b k ≠ 0 → j ≠ k ∧ M j k = 2) : HXP1L43AAux.form M c a b = 0 := by
  classical
  unfold HXP1L43AAux.form
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : b k = 0
  · simp [hk]
  · have ha : a k = 0 := by
      by_contra hn
      exact (h k k hn hk).1 rfl
    have hg : F16.CoxeterMatrix.geometricForm M (simpleRoot k) a = 0 := by
      refine form_zero fun i j hi hj => ?_
      have : i = k := by
        by_contra hik
        exact hi (by simp [simpleRoot, Finsupp.single_apply, Ne.symm hik])
      subst this
      exact simple_two ((M.symmetric i j).trans ((h j i hj hk).2))
    simp [HXP1L43AAux.coefficient, ha, hg]

/-- labels of two different components are compatible -/
theorem compat_cross (χ : Bicolouring cs) {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P) {m : ℕ} (hm : 1 ≤ m) {j k : Fin r} (hjk : j ≠ k)
    {a : (P j →₀ ℝ) × ℕ} {b : (P k →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM (pcs cs (P j)) m) (hb : b ∈ FUSS.labelsM (pcs cs (P k)) m) : CompatP χ m (lft (P j) a) (lft (P k) b) := by
  classical
  have h1 : HXP1L43AAux.liftLab Subtype.val a ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m a).1 ha).1).2 ha
  have h2 : HXP1L43AAux.liftLab Subtype.val b ∈ FUSS.labelsM cs m := (lft_label (cs := cs) (m := m) ((HXP1L43AAux.label_iff _ m b).1 hb).1).2 hb
  have hsep : ∀ (x : P j →₀ ℝ) (y : P k →₀ ℝ) (u v : B), em (P j) x u ≠ 0 → em (P k) y v ≠ 0 → u ≠ v ∧ M u v = 2 := by
    intro x y u v hu hv
    have hu' : u ∈ P j := by by_contra h; exact hu (em_off x h)
    have hv' : v ∈ P k := by by_contra h; exact hv (em_off y h)
    exact ⟨fun he => Set.disjoint_left.1 (hP.disj j k hjk) hu' (he ▸ hv'), hP.comm j k hjk u hu' v hv'⟩
  have hne : HXP1L43AAux.liftLab Subtype.val a ≠ HXP1L43AAux.liftLab Subtype.val b := by
    intro he
    have h0 := F49.ProdApiAuxBlock.aPos_ne_zero' _ ((HXP1L43AAux.label_iff _ m a).1 ha).1
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h0
    have hi' : em (P j) a.1 i.1 ≠ 0 := by rw [em_at]; exact hi
    have he' : em (P j) a.1 = em (P k) b.1 := congrArg Prod.fst he
    exact (hsep a.1 b.1 i.1 i.1 hi' (he' ▸ hi')).1 rfl
  change CompatP χ m (HXP1L43AAux.liftLab Subtype.val a) (HXP1L43AAux.liftLab Subtype.val b)
  rw [HXP1L43AAux.compat_swap, HXP1L43AAux.criterion_all cs (P1F1.swapC χ) m hm h1 h2 hne,
    HXP1L43AAux.encode_map _ (P1F1.swapC (pchi χ (P j))).colour _ Subtype.val_injective (fun _ => rfl),
    HXP1L43AAux.encode_map _ (P1F1.swapC (pchi χ (P k))).colour _ Subtype.val_injective (fun _ => rfl)]
  have e1 : ∀ x : P j →₀ ℝ, ∀ y : P k →₀ ℝ, HXP1L43AAux.form M (P1F1.swapC χ).colour (Finsupp.mapDomain Subtype.val x) (Finsupp.mapDomain Subtype.val y) = 0 :=
    fun x y => formE_zero _ (hsep x y)
  have e2 : ∀ x : P j →₀ ℝ, ∀ y : P k →₀ ℝ, HXP1L43AAux.form M (P1F1.swapC χ).colour (Finsupp.mapDomain Subtype.val y) (Finsupp.mapDomain Subtype.val x) = 0 :=
    fun x y => formE_zero _ fun u v hu hv => ⟨(hsep x y v u hv hu).1.symm, (M.symmetric u v).trans (hsep x y v u hv hu).2⟩
  refine ⟨fun _ => e1 _ _, fun _ => e2 _ _, fun _ => ⟨(e1 _ _).ge, (e2 _ _).ge⟩⟩

/-- `-α_i` is compatible exactly with the labels of coordinate `0` at `i` -/
theorem compat_neg (hirr : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (i : B) {a : (B →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM cs m) (hn : a ≠ (-simpleRoot i, 1)) :
    CompatP χ m (-simpleRoot i, 1) a ↔ a.1 i = 0 := by
  rw [HXP1L43AAux.compat_swap]
  exact HXP1L43AAux.neg_criterion (CoxFactor.mk B M W cs (P1F1.swapC χ) hirr) m hm i ha hn

end F6

section Geo

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "φ" => F16.CoxeterMatrix.geometricForm

omit [DecidableEq B] in
theorem lam_at (x : B →₀ ℝ) (i : B) : φ M (simpleRoot i) (TWU.lamV χ x) = x i * TWU.epsCol χ i / 2 := by
  have := LD1Aux.lam_pair cs χ x i
  linarith

/-- **the correction vector** `t(x) = λ(x) - λ_K(x)` for `x` in the span of the simple roots of `K` -/
noncomputable def tt (K : Set B) (x : K →₀ ℝ) : B →₀ ℝ := TWU.lamV χ (em K x) - em K (TWU.lamV (pchi χ K) x)

omit [DecidableEq B] in
theorem lam_em (K : Set B) (x : K →₀ ℝ) : TWU.lamV χ (em K x) = em K (TWU.lamV (pchi χ K) x) + tt χ K x := by unfold tt; abel

variable {N : Finset B} (hN : ∀ i ∈ N, χ.colour i = true) {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P)

include hP

omit [DecidableEq B] in
/-- `t(x)` is orthogonal to the simple roots outside `N` -/
theorem tt_orth (j : Fin r) (x : P j →₀ ℝ) {i : B} (hi : i ∉ N) : φ M (simpleRoot i) (tt χ (P j) x) = 0 := by
  unfold tt
  rw [map_sub, lam_at]
  obtain ⟨k, hk⟩ := (hP.cover i).1 hi
  by_cases hjk : k = j
  · subst hjk
    have h2 := lam_at (pchi χ (P k)) x ⟨i, hk⟩
    rw [← em_form, em_simple] at h2
    rw [h2, show em (P k) x i = x ⟨i, hk⟩ from em_at x ⟨i, hk⟩]
    exact sub_self _
  · rw [em_off x fun h => Set.disjoint_left.1 (hP.disj k j hjk) hk h, hP.orth_simple hjk hk]; simp

include hN

omit hN in
omit [DecidableEq B] in
/-- each element of `W_(I-N)` acts on the span of each component as an element of the component group -/
theorem split_ex {v : W} (hv : v ∈ F16.parabolic cs {i | i ∉ N}) : ∃ u : ∀ j, F13.parabolic cs (P j), ∀ j x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x) := by
  have key : ∀ j, ∃ u : F13.parabolic cs (P j), ∀ x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) u x) := by
    intro j
    induction hv using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨i, hi, rfl⟩ := hs
      obtain ⟨k, hk⟩ := (hP.cover i).1 hi
      by_cases hkj : k = j
      · subst hkj
        exact ⟨(pcs cs (P k)).simple ⟨i, hk⟩, fun x => rep_simple ⟨i, hk⟩ x⟩
      · refine ⟨1, fun x => ?_⟩
        rw [F16.Glue.geometricRepresentation_simple_apply, hP.orth_simple hkj hk]; simp
    | one => exact ⟨1, fun x => by simp⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, hu⟩ := ha
      obtain ⟨u', hu'⟩ := hb
      exact ⟨u * u', fun x => by rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu', hu]⟩
    | inv a _ ha =>
      obtain ⟨u, hu⟩ := ha
      refine ⟨u⁻¹, fun x => ?_⟩
      have h := hu (ρ (pcs cs (P j)) u⁻¹ x)
      rw [rep_inv'] at h
      rw [← h, rep_inv]
  choose u hu using key
  exact ⟨u, hu⟩

omit hN in
omit [DecidableEq B] in
/-- elements of the component groups are the parts of one element of `W_(I-N)` -/
theorem glue_ex (u : ∀ j, F13.parabolic cs (P j)) : ∃ v ∈ F16.parabolic cs {i | i ∉ N}, ∀ j x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x) := by
  classical
  have key : ∀ S : Finset (Fin r), ∃ v ∈ F16.parabolic cs {i | i ∉ N}, (∀ j ∈ S, ∀ x, ρ cs v (em (P j) x) = em (P j) (ρ (pcs cs (P j)) (u j) x)) ∧
      ∀ j ∉ S, ∀ x, ρ cs v (em (P j) x) = em (P j) x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp, by simp⟩
    | insert k S hk ih =>
      obtain ⟨v, h1, h2, h3⟩ := ih
      have hfix : ∀ j, j ≠ k → ∀ y : P j →₀ ℝ, ρ cs (u k).1 (em (P j) y) = em (P j) y := fun j hj y =>
        (F49.stab_perp cs (P k) (u k).1).2 (u k).2 _ fun i hi => hP.orth_simple hj.symm hi y
      have hsub : F16.parabolic cs (P k) ≤ F16.parabolic cs {i | i ∉ N} := Subgroup.closure_mono (Set.image_mono fun i hi => (hP.cover i).2 ⟨k, hi⟩)
      refine ⟨(u k).1 * v, mul_mem (hsub (u k).2) h1, fun j hj x => ?_, fun j hj x => ?_⟩
      · rw [map_mul, Module.End.mul_apply]
        by_cases hjk : j = k
        · subst hjk; rw [h3 j hk, rep_em]
        · rw [h2 j ((Finset.mem_insert.1 hj).resolve_left hjk), hfix j hjk]
      · rw [Finset.mem_insert, not_or] at hj
        rw [map_mul, Module.End.mul_apply, h3 j hj.2, hfix j hj.1]
  obtain ⟨v, h1, h2, -⟩ := key Finset.univ
  exact ⟨v, h1, fun j x => h2 j (Finset.mem_univ j) x⟩

end Geo

end FUSSLINK
