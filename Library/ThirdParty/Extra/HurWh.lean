/-
Copyright (c) 2026 Google LLC (DeepMind formal papers, PaperLib). Released under Apache 2.0 license.
Trimmed copy of PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead (github.com/google-deepmind/formal-papers; only the declarations that this repository uses); toolchain v4.36.0-rc1.
-/
module

public import Library.ThirdParty.AlgebraicTopology.Homotopy.Whitehead
public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import Library.ThirdParty.Compat437
public import Library.ThirdParty.AlgebraicTopology.Singular.ModuleChains.Basic
public import Library.MilnorBase.ThirdParty.PathHomotopy
public import Library.ThirdParty.Algebra.Homology.ModuleCat.Basic
public import Library.ThirdParty.Algebra.Homology.ShortComplex.ModuleCat
public import Library.ThirdParty.Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex
public import Library.ThirdParty.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

public section

noncomputable section

open scoped Topology Topology.Homotopy ContinuousMap

open CategoryTheory Limits AlgebraicTopology MonoidalCategory

universe w v u

namespace TopologicalSpace

/-- A topological space $X$ is *$n$-connected* ($n \in \mathbb{N}$) if $X$ is nonempty and for
every $0 \le k \le n$ and every basepoint $x_0 \in X$, the homotopy set $\pi_k(X, x_0)$ is a
subsingleton. -/
def IsNConnected (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  Nonempty X ∧ ∀ k ≤ n, ∀ x₀ : X, Subsingleton (π_ k X x₀)

section Basic

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unfolding equivalence for `TopologicalSpace.IsNConnected`. -/
@[grind =]
theorem isNConnected_iff :
    IsNConnected n X ↔ Nonempty X ∧ ∀ k ≤ n, ∀ x₀ : X, Subsingleton (π_ k X x₀) :=
  (Iff.rfl)

/-- Every $n$-connected topological space is nonempty. -/
theorem IsNConnected.nonempty (h : IsNConnected n X) : Nonempty X :=
  h.1

/-- In an $n$-connected topological space $X$, every homotopy set $\pi_k(X, x_0)$ with $k \le n$
is a subsingleton. -/
theorem IsNConnected.subsingleton_homotopyGroup (h : IsNConnected n X) {k : ℕ} (hk : k ≤ n)
    (x₀ : X) : Subsingleton (π_ k X x₀) :=
  h.2 k hk x₀

/-- Monotonicity of $n$-connectedness: if $m \le n$ and $X$ is $n$-connected, then $X$ is
$m$-connected. -/
theorem IsNConnected.mono (h : IsNConnected n X) (hmn : m ≤ n) : IsNConnected m X :=
  ⟨h.1, fun k hk x₀ ↦ h.2 k (hk.trans hmn) x₀⟩

/-- A topological space is $0$-connected if and only if it is path-connected. -/
theorem isNConnected_zero_iff_pathConnectedSpace :
    IsNConnected 0 X ↔ PathConnectedSpace X := by
  constructor
  · rintro ⟨⟨x₀⟩, h⟩
    exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mpr (h 0 le_rfl x₀)
  · intro hX
    refine ⟨hX.nonempty, fun k hk x₀ ↦ ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mp hX

/-- Every $n$-connected topological space is path-connected. -/
theorem IsNConnected.pathConnectedSpace (h : IsNConnected n X) : PathConnectedSpace X :=
  isNConnected_zero_iff_pathConnectedSpace.mp (h.mono (Nat.zero_le n))

/-- A topological space is $1$-connected if and only if it is simply connected. -/
theorem isNConnected_one_iff_simplyConnectedSpace :
    IsNConnected 1 X ↔ SimplyConnectedSpace X := by
  rw [simply_connected_iff_loops_nullhomotopic]
  constructor
  · intro h
    have hpc : PathConnectedSpace X := h.pathConnectedSpace
    refine ⟨hpc, fun x γ ↦ ?_⟩
    have h1 : Subsingleton (π_ 1 X x) := h.subsingleton_homotopyGroup le_rfl x
    have hfg : Subsingleton (FundamentalGroup X x) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mp h1
    have heq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) :=
      hfg.elim _ _
    exact Quotient.exact (congrArg FundamentalGroup.toPath heq)
  · rintro ⟨hpc, hloops⟩
    have : SimplyConnectedSpace X := simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, hloops⟩
    refine ⟨hpc.nonempty, fun k hk x₀ ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x₀).mp hpc
    · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.mpr inferInstance

/-- For $1 \le n$, every $n$-connected topological space is simply connected. -/
theorem IsNConnected.simplyConnectedSpace (h : IsNConnected n X) (hn : 1 ≤ n) :
    SimplyConnectedSpace X :=
  isNConnected_one_iff_simplyConnectedSpace.mp (h.mono hn)

/-- Private universe-polymorphic helper: $X$ is $n$-connected if and only if the unique constant
map from $X$ to any one-point space $Z$ is $(n + 1)$-connected. -/
private theorem isNConnected_iff_const_unique_isNConnected {Z : Type*} [TopologicalSpace Z]
    [Unique Z] :
    IsNConnected n X ↔ (ContinuousMap.const X (default : Z)).IsNConnected (n + 1) := by
  let c : C(X, Z) := ContinuousMap.const X default
  constructor
  · rintro ⟨⟨x₀⟩, h⟩
    refine ⟨fun z ↦ ⟨x₀, Subsingleton.elim (c x₀) z ▸ Joined.refl (c x₀)⟩,
      fun k hk x ↦ ?_, fun k _ x b ↦ ?_⟩
    · have : Subsingleton (π_ k X x) := h k (Nat.lt_succ_iff.mp hk) x
      exact Function.injective_of_subsingleton _
    · exact ⟨⟦_root_.GenLoop.const⟧, Subsingleton.elim _ _⟩
  · intro hc
    obtain ⟨x₀, -⟩ := hc.exists_joined default
    refine ⟨⟨x₀⟩, fun k hk x ↦ ?_⟩
    exact (hc.injective k (Nat.lt_succ_of_le hk) x).subsingleton

end Basic

end TopologicalSpace

/-- Weak homotopy equivalences preserve and reflect $n$-connectedness of topological spaces. -/
theorem ContinuousMap.IsWeakHomotopyEquivalence.isNConnected_space_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) {n : ℕ} :
    TopologicalSpace.IsNConnected n X ↔ TopologicalSpace.IsNConnected n Y := by
  rw [TopologicalSpace.isNConnected_iff_const_unique_isNConnected (Z := PUnit.{1}),
    TopologicalSpace.isNConnected_iff_const_unique_isNConnected (Z := PUnit.{1})]
  have hcomp : (ContinuousMap.const Y (PUnit.unit : PUnit.{1})).comp f =
      ContinuousMap.const X (PUnit.unit : PUnit.{1}) := rfl
  rw [← hcomp]
  exact hf.isNConnected_comp_iff'

/-- Homotopy equivalences preserve and reflect $n$-connectedness of topological spaces. -/
theorem ContinuousMap.HomotopyEquiv.isNConnected_space_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) {n : ℕ} :
    TopologicalSpace.IsNConnected n X ↔ TopologicalSpace.IsNConnected n Y :=
  e.isWeakHomotopyEquivalence.isNConnected_space_iff

/-- Homeomorphisms preserve and reflect $n$-connectedness of topological spaces. -/
theorem Homeomorph.isNConnected_space_iff
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {n : ℕ} :
    TopologicalSpace.IsNConnected n X ↔ TopologicalSpace.IsNConnected n Y :=
  e.toHomotopyEquiv.isNConnected_space_iff

namespace TopologicalSpace

section HurewiczConnectivity

theorem isNConnected_iff_forall_isZero_singularHomology {X : Type} [TopologicalSpace X]
    (hX : IsNConnected 1 X) {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  constructor
  · intro h k hk₁ hk₂
    obtain ⟨x₀⟩ := h.1
    exact TauCeti.isZero_singularHomologyFunctor_of_subsingleton_homotopyGroup (X := TopCat.of X) (n := n + 1) (x := x₀)
      (fun j hj => h.2 j (by omega) x₀) ℤ (by omega) (by omega)
  · intro hHom
    have step : ∀ m : ℕ, m + 1 ≤ n → IsNConnected (m + 1) X := by
      intro m
      induction m with
      | zero =>
        intro _
        exact hX
      | succ m ih =>
        intro hm
        have hprev : IsNConnected (m + 1) X := ih (Nat.le_of_succ_le hm)
        refine ⟨hprev.nonempty, fun k hk x₀ ↦ ?_⟩
        rcases Nat.of_le_succ hk with hk' | rfl
        · exact hprev.subsingleton_homotopyGroup hk' x₀
        · have hlt : ∀ j < m + 2, Subsingleton (π_ j X x₀) := fun j hj ↦
            hprev.subsingleton_homotopyGroup (Nat.lt_succ_iff.mp hj) x₀
          have hSub : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 2)).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
            ModuleCat.isZero_iff_subsingleton.mp
              (hHom (m + 2) (Nat.le_add_left 2 m) hm)
          have hAdd : Subsingleton (Additive (π_ (m + 2) X x₀)) :=
            (HomotopyGroup.hurewiczAddEquiv hlt).subsingleton_congr.mpr hSub
          exact Additive.ofMul.subsingleton_congr.mp hAdd
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 m]
    exact step m (by omega)

/-- **Finite-range homological Hurewicz connectivity criterion for simply connected spaces**: a
simply connected space $X$ is $n$-connected ($n \ge 1$) if and only if $H_k(X; \mathbb{Z}) = 0$
for all $2 \le k \le n$. -/
theorem isNConnected_iff_forall_isZero_singularHomology_of_simplyConnectedSpace
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] {n : ℕ} (hn : 1 ≤ n) :
    IsNConnected n X ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        Limits.IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) :=
  isNConnected_iff_forall_isZero_singularHomology
    (isNConnected_one_iff_simplyConnectedSpace.mpr inferInstance) hn

end HurewiczConnectivity

end TopologicalSpace

end
