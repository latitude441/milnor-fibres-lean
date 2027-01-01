/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOneParts.Part1
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.OptApi
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.Opt
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step50.Faith
public import Library.ParkingComplex.Step50.Schur
public import Library.ParkingComplex.Step50.LemmaD
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step53.PresApi
public import Library.ParkingComplex.Step43.Shared
public import Library.ParkingComplex.Step43.Atom
public import Library.ParkingComplex.Step43.LinkOrbit
public import Library.ParkingComplex.Step18.JoinApi
public import Library.ParkingComplex.Step43.Transport
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step1.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Library.ParkingComplex.Step6.Main
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step5.CC
public import Library.ParkingComplex.Step5.Cone
public import Library.ParkingComplex.Step5.Defs
public import Library.ParkingComplex.Step1.Main
public import Mathlib.Tactic.Abel
public import Library.ParkingComplex.Step5.Cor
public import Library.ParkingComplex.Step58.MainOpt
public import Library.ParkingComplex.Step25.Dom
public import Library.ParkingComplex.Step25.PFD
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step32.Main
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Convex.Basic
public import Library.ParkingComplex.Step60.Rot
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Topology
public import Library.ParkingComplex.Step11.Main
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Tactic
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step26.Main
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step10.Glueing
public import Library.ParkingComplex.Step11.Iso
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Sum.Order
public import Library.ParkingComplex.Step6.Basic
public import Library.ParkingComplex.Step7.Basic
public import Library.ParkingComplex.Step10.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Library.ParkingComplex.Step6.LesMaps
public import Library.ParkingComplex.Step6.LesExact
public import Library.ParkingComplex.Step6.RelChain
public import Library.ParkingComplex.Step7.Defs
public import Library.ParkingComplex.Step2.CsContract
public import Library.ParkingComplex.Step10.Main
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step11.Basic
public import Library.ParkingComplex.Step2.Defs
public import Library.ParkingComplex.Step10.PureConn
public import Library.ParkingComplex.Step10.Stellar
public import Library.ParkingComplex.Step16.CpfApi
public import Library.ParkingComplex.Step16.OrbitApi
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step39.Shared
public import Library.ParkingComplex.Step39.SxSign
public import Library.ParkingComplex.Step24.Glue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.Coxeter.Inversion
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Library.MilnorBase.CoxeterGroups.GeometricRepresentation
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Bridge
public import Library.MilnorBase.RootSystem.PositiveDefinite

@[expose] public section
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22iAux

def SimpleTransport (Q : CoxFactor) (L T : Finset Q.B) (w : Q.G) : Prop :=
  ∃ f : L ≃ T, ∀ i, grp Q w (simpleRoot i.val) = simpleRoot (f i).val

def ConnectedOn (Q : CoxFactor) (M : Finset Q.B) : Prop :=
  ((coxeterGraph Q.M).induce (M : Set Q.B)).Connected

structure MoveData (Q : CoxFactor) (L T : Finset Q.B) where
  M : Finset Q.B
  s : Q.B
  t : Q.B
  hs : s ∉ L
  ht : t ∉ T
  hM : ConnectedOn Q M
  hsin : s ∈ M
  htin : t ∈ M
  carrier : insert s L = insert t T
  inside : M ⊆ insert s L
  orth : ∀ i ∈ M, ∀ j ∈ L, j ∉ M → Q.M i j = 2
  perm : M ≃ M
  target : (perm ⟨s,hsin⟩).val = t
  opp : ∀ i : M, grp Q (F16.longest Q.cs (M : Set Q.B)) (simpleRoot i.val) = -simpleRoot (perm i).val

def MoveChain (Q : CoxFactor) : (Finset Q.B × Q.G) → (Finset Q.B × Q.G) → Prop :=
  Relation.ReflTransGen (fun p q =>
    (p.1 = q.1 ∧ ∃ h ∈ parabolic Q.cs ↑p.1, q.2 = h * p.2 * h⁻¹) ∨
    (IsNF Q p.1 p.2 1 ∧ ∃ m : MoveData Q p.1 q.1,
      let w := F16.longest Q.cs (m.M : Set Q.B)
      q.2 = w * p.2 * w⁻¹))

def MoveDecomposition : Prop :=
  ∀ (Q : CoxFactor) (L T : Finset Q.B) (u g : Q.G), IsNF Q L u 1 → IsNF Q T (g*u*g⁻¹) 1 →
    (parabolic Q.cs (T : Set Q.B)) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj g).toMonoidHom →
    MoveChain Q (L,u) (T,g*u*g⁻¹)

def SameColour (Q : CoxFactor) {L T : Finset Q.B} (m : MoveData Q L T) : Prop :=
  ∀ i : m.M, Q.chi.colour (m.perm i).val = Q.chi.colour i.val

def MovePreserving : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L T : Finset Q.B) (u : Q.G) (m : MoveData Q L T),
    IsNF Q L u 1 → SameColour Q m →
    let w := F16.longest Q.cs (m.M : Set Q.B)
    rhoL Q F L u = rhoL Q F T (w*u*w⁻¹)

def MoveSwapping : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (L T : Finset Q.B) (u : Q.G) (m : MoveData Q L T),
    IsNF Q L u 1 → ¬ SameColour Q m →
    let w := F16.longest Q.cs (m.M : Set Q.B)
    rhoL Q F L u = rhoL Q F T (w*u*w⁻¹)

section

variable (Q : CoxFactor) (L : Finset Q.B)

theorem parabolic_fixes {y : Q.B →₀ ℝ} (hy : ∀ i ∈ L, grp Q (Q.cs.simple i) y = y)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g y = y := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact hy i hi
  | one => simp [grp]
  | mul a b _ _ ia ib =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs (a * b) y = y
    rw [map_mul]
    change grp Q a (grp Q b y) = y
    rw [ib, ia]
  | inv a _ ia =>
    calc
      grp Q a⁻¹ y = grp Q a⁻¹ (grp Q a y) := congrArg (grp Q a⁻¹) ia.symm
      _ = grp Q (a⁻¹ * a) y := by simp only [grp, map_mul] <;> rfl
      _ = y := by simp [grp]

theorem parabolic_vector :
    ∃ E : Q.B →₀ ℝ, E ∈ F8.closedChamber Q.M ∧
      ∀ g : Q.G, grp Q g E = E ↔ g ∈ parabolic Q.cs ↑L := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let E := ∑ i ∈ (Finset.univ \ L), ω i
  have hE (j : Q.B) : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) E = if j ∈ L then 0 else 1 := by
    dsimp only [E]
    rw [map_sum]
    simp only [hw]
    by_cases hj : j ∈ L <;> simp [hj]
  have hc : E ∈ F8.closedChamber Q.M := by
    intro j
    change 0 ≤ F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) E
    rw [hE]
    split <;> norm_num
  refine ⟨E,hc,fun g => ?_⟩
  have he : F9.wallIndices Q.M E = (↑L : Set Q.B) := by
    ext j
    change F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) E = 0 ↔ j ∈ L
    rw [hE]
    by_cases hj : j ∈ L <;> simp [hj]
  have hh := F9.Glue.fix_iff_mem_parabolic Q.cs hc g
  rwa [he] at hh

theorem dlin_one_apply (x : Q.B →₀ ℝ) : dlin Q 1 x = x := by
  change Finsupp.mapDomain id x = x
  exact Finsupp.mapDomain_id

theorem fixes_nf (u : Q.G) (hn : IsNF Q L u 1) (x : Q.B →₀ ℝ) :
    grp Q u x = x ↔ ∀ w ∈ parabolic Q.cs ↑L, grp Q w x = x := by
  constructor
  · intro hx w hw
    apply parabolic_fixes Q L _ hw
    apply ((hn.2.2 x).mp ?_).1
    change grp Q u (dlin Q 1 x) = x
    rwa [dlin_one_apply]
  · exact fun h => h u hn.2.1

theorem para_fixes_nf (u : Q.G) (hn : IsNF Q L u 1) (w : Q.G) :
    w ∈ parabolic Q.cs ↑L ↔ ∀ x, grp Q u x = x → grp Q w x = x := by
  refine ⟨fun hw x hx => (fixes_nf Q L u hn x).1 hx w hw, ?_⟩
  obtain ⟨x, _, hx⟩ := parabolic_vector Q L
  intro h
  exact (hx w).1 (h x ((hx u).2 hn.2.1))

theorem conj_fix (g v : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (g*v*g⁻¹) (grp Q g x) = grp Q g x ↔ grp Q v x = x := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs (g*v*g⁻¹)
    (F16.CoxeterSystem.geometricRepresentation Q.cs g x) = _ ↔ _
  rw [F16.Glue.geometricRepresentation_mul_apply,
    F16.Glue.geometricRepresentation_inv_apply_apply,
    F16.Glue.geometricRepresentation_mul_apply]
  exact (F16.Glue.geometricRepresentation_apply_injective Q.cs g).eq_iff

theorem para_map_of_nf {Q : CoxFactor} {L T : Finset Q.B} {u : Q.G} (g : Q.G)
    (hn : IsNF Q L u 1) (ht : IsNF Q T (g*u*g⁻¹) 1) :
    parabolic Q.cs (T : Set Q.B) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj g).toMonoidHom := by
  ext w
  constructor
  · intro hw
    let w' := g⁻¹*w*g
    have hww : g*w'*g⁻¹ = w := by dsimp [w']; group
    refine ⟨w', (para_fixes_nf Q L u hn w').2 ?_, hww⟩
    intro x hx
    apply (conj_fix Q g w' x).1
    rw [hww]
    exact (para_fixes_nf Q T _ ht w).1 hw _ ((conj_fix Q g u x).2 hx)
  · rintro ⟨w,hw,rfl⟩
    apply (para_fixes_nf Q T _ ht _).2
    intro y hy
    let x := grp Q g⁻¹ y
    have hx : grp Q g x = y := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs g y
    rw [← hx] at hy ⊢
    exact (conj_fix Q g w x).2 ((para_fixes_nf Q L u hn w).1 hw _ ((conj_fix Q g u x).1 hy))

theorem nf_of_para_map {Q : CoxFactor} {L T : Finset Q.B} {u : Q.G} (g : Q.G)
    (hn : IsNF Q L u 1)
    (hp : parabolic Q.cs (T : Set Q.B) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj g).toMonoidHom) :
    IsNF Q T (g*u*g⁻¹) 1 := by
  have hu : g*u*g⁻¹ ∈ parabolic Q.cs (T : Set Q.B) := hp ▸ ⟨u, hn.2.1, rfl⟩
  refine ⟨fun _ => Iff.rfl,hu,?_⟩
  intro y
  change grp Q (g*u*g⁻¹) (dlin Q 1 y) = y ↔ _
  rw [dlin_one_apply]
  constructor
  · intro hy
    refine ⟨?_,rfl⟩
    intro i hi
    have hsi : Q.cs.simple i ∈ parabolic Q.cs ↑T := F9.Glue.simple_mem_parabolic Q.cs hi
    rw [hp] at hsi
    obtain ⟨w,hw,hw'⟩ := hsi
    change g*w*g⁻¹ = Q.cs.simple i at hw'
    let x := grp Q g⁻¹ y
    have hx : grp Q g x = y := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs g y
    rw [← hx] at hy ⊢
    rw [← hw']
    exact (conj_fix Q g w x).2 ((fixes_nf Q L u hn _).1 ((conj_fix Q g u x).1 hy) w hw)
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q T hs hu

theorem nstar_inner_le (F : F16.Refl) (u h : Q.G) (hh : h ∈ parabolic Q.cs ↑L) :
    {n | ∃ g ∈ parabolic Q.cs ↑L, NL Q F L (g * (h*u*h⁻¹) * g⁻¹) = n} ⊆
      {n | ∃ g ∈ parabolic Q.cs ↑L, NL Q F L (g*u*g⁻¹) = n} := by
  rintro n ⟨g,hg,rfl⟩
  exact ⟨g*h,(parabolic Q.cs ↑L).mul_mem hg hh,congrArg (NL Q F L) (by group)⟩

theorem rho_inner (F : F16.Refl) (u h : Q.G) (hh : h ∈ parabolic Q.cs ↑L) :
    rhoL Q F L u = rhoL Q F L (h*u*h⁻¹) := by
  unfold rhoL NstarL
  congr 2
  apply Set.Subset.antisymm _ (nstar_inner_le Q L F u h hh)
  have H := nstar_inner_le Q L F (h*u*h⁻¹) h⁻¹ ((parabolic Q.cs ↑L).inv_mem hh)
  simpa only [inv_inv,inv_mul_cancel_left,mul_inv_cancel_right,
    show h⁻¹*(h*u*h⁻¹)*h = u from by group] using H

theorem assemble_inv (hd : MoveDecomposition) (hc : MovePreserving) (hs : MoveSwapping) : RhoInv := by
  intro Q F L T u g hn ht
  have chain := hd Q L T u g hn ht (para_map_of_nf g hn ht)
  let val (p : Finset Q.B × Q.G) := rhoL Q F p.1 p.2
  have aux {p q} (path : MoveChain Q p q) : val p = val q := by
    induction path with
    | refl => rfl
    | @tail a b h hab ih =>
      apply ih.trans
      rcases hab with ⟨he,h,hh,hb⟩ | ⟨hn,m,hb⟩
      · change rhoL Q F a.1 a.2 = rhoL Q F b.1 b.2
        rw [← he, hb]
        exact rho_inner Q a.1 F a.2 h hh
      · change rhoL Q F a.1 a.2 = rhoL Q F b.1 b.2
        rw [hb]
        by_cases hm : SameColour Q m
        · exact hc Q F a.1 b.1 a.2 m hn hm
        · exact hs Q F a.1 b.1 a.2 m hn hm
  exact aux chain

end

namespace Deodhar

noncomputable abbrev form (Q : CoxFactor) := F16.CoxeterMatrix.geometricForm Q.M

noncomputable abbrev vec (Q : CoxFactor) (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

/-- A positive root sent to the negative cone gives a strict length decrease
under right multiplication by its reflection. -/
theorem reflection_shortens (Q : CoxFactor) (z w : Q.G) (k : Q.B)
    (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k)))) :
    Q.cs.length (z * (w * Q.cs.simple k * w⁻¹)) < Q.cs.length z := by
  let α := grp Q w (simpleRoot k)
  let t := w * Q.cs.simple k * w⁻¹
  have hr : α ∈ roots Q.cs := ⟨w,k,rfl⟩
  have hT : F8.TitsFacts Q.cs :=
    ⟨fun w i h => F8.nonneg_of_length_lt Q.cs w i h,
      fun w i h => F8.nonpos_of_length_gt Q.cs w i h, F8.root_nonneg_or_nonpos Q.cs⟩
  suffices H : ∀ n v, Q.cs.length v = n → F8.IsNonpos (grp Q v α) →
      Q.cs.length (v*t) < Q.cs.length v by exact H _ z rfl hn
  intro n
  induction n with
  | zero =>
    intro v hv hnv
    obtain rfl := Q.cs.length_eq_zero_iff.mp hv
    have hα : F8.IsNonpos α := by simpa only [grp,map_one,Module.End.one_apply] using hnv
    exact False.elim ((F8.root_nonneg_or_nonpos Q.cs α hr).2 ⟨hp,hα⟩)
  | succ n ih =>
    intro v hv hnv
    obtain ⟨i,hi⟩ := Q.cs.exists_leftDescent_of_ne_one (show v ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hv; omega)
    let p := Q.cs.simple i * v
    have hpv : Q.cs.length p + 1 = Q.cs.length v := Q.cs.isLeftDescent_iff.mp hi
    have hvp : Q.cs.simple i * p = v := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_left]
    have hpr := F16.Glue.geometricRepresentation_mem_roots Q.cs p hr
    by_cases he : grp Q p α = simpleRoot i
    · have he' : F16.CoxeterSystem.geometricRepresentation Q.cs (p*w) (simpleRoot k) =
          F16.CoxeterSystem.geometricRepresentation Q.cs 1 (simpleRoot i) := by
        rw [F16.Glue.geometricRepresentation_mul_apply,map_one,Module.End.one_apply]
        exact he
      have het := F16.Glue.conj_eq_of_root_eq Q.cs he'
      have hcon : p*t*p⁻¹ = Q.cs.simple i := by simpa [t,mul_assoc] using het
      have heq : v*t = p := by
        calc v*t = Q.cs.simple i * (p*t*p⁻¹) * p := by rw [← hvp]; group
             _ = p := by rw [hcon,mul_assoc,Q.cs.simple_mul_simple_cancel_left]
      rw [heq]
      omega
    · have hnegp : F8.IsNonpos (grp Q p α) := by
        rcases (F8.root_nonneg_or_nonpos Q.cs _ hpr).1 with hnn | hh
        · have hh := (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i ⟨hpr,hnn⟩ he).1.2
          change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple i)
            (F16.CoxeterSystem.geometricRepresentation Q.cs p α)) at hh
          rw [← F16.Glue.geometricRepresentation_mul_apply,hvp] at hh
          exact False.elim ((F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs v hr)).2 ⟨hh,hnv⟩)
        · exact hh
      have hlt := ih p (by omega) hnegp
      have hle := Q.cs.length_mul_le (Q.cs.simple i) (p*t)
      rw [← mul_assoc,hvp,Q.cs.length_simple] at hle
      omega

theorem simple_of_supported_positive (Q : CoxFactor) (z : Q.G) (i : Q.B) (J : Set Q.B)
    (hpos : ∀ k ∈ J, F8.IsNonneg (vec Q z (simpleRoot k)))
    (hβ : F8.IsNonneg (vec Q z⁻¹ (simpleRoot i)))
    (hs : ∀ k, (vec Q z⁻¹ (simpleRoot i)) k ≠ 0 → k ∈ J) :
    ∃ k ∈ J, vec Q z (simpleRoot k) = simpleRoot i := by
  classical
  let β := vec Q z⁻¹ (simpleRoot i)
  have hzβ : vec Q z β = simpleRoot i := F16.Glue.geometricRepresentation_apply_inv_apply Q.cs z _
  have hne : β ≠ 0 := by
    intro h
    rw [h] at hzβ
    have hh := congrArg (fun v : Q.B →₀ ℝ => v i) hzβ
    simpa [vec,grp,simpleRoot] using hh
  obtain ⟨k,hk⟩ : ∃ k, β k ≠ 0 := by
    by_contra! H
    exact hne (Finsupp.ext fun k => H k)
  have hkJ := hs k hk
  have hkpos : 0 < β k := lt_of_le_of_ne (hβ k) (Ne.symm hk)
  have ex : vec Q z β = ∑ j ∈ β.support, β j • vec Q z (simpleRoot j) := by
    calc vec Q z β = grp Q z (β.sum fun j c => Finsupp.single j c) :=
           congrArg (grp Q z) (Finsupp.sum_single β).symm
         _ = _ := by
           unfold Finsupp.sum
           rw [map_sum]
           apply Finset.sum_congr rfl
           intro j _
           change grp Q z (Finsupp.single j (β j)) = _
           rw [← Finsupp.smul_single_one,map_smul]
           rfl
  have hrow (m : Q.B) : ∑ j ∈ β.support, β j * (vec Q z (simpleRoot j)) m = (simpleRoot i : Q.B →₀ ℝ) m := by
    have ht := congrArg (fun a : Q.B →₀ ℝ => a m) (ex.symm.trans hzβ)
    simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] using ht
  let α := vec Q z (simpleRoot k)
  have hz (m : Q.B) (hm : m ≠ i) : α m = 0 := by
    have hbound := Finset.single_le_sum (s := β.support) (f := fun j => β j * (vec Q z (simpleRoot j)) m)
      (fun j hj => mul_nonneg (hβ j) (hpos j (hs j (Finsupp.mem_support_iff.mp hj)) m))
      (Finsupp.mem_support_iff.mpr hk)
    rw [hrow] at hbound
    have him : (simpleRoot i : Q.B →₀ ℝ) m = 0 := by simp [simpleRoot,Ne.symm hm,hm]
    rw [him] at hbound
    exact le_antisymm (nonpos_of_mul_nonpos_right hbound hkpos) (hpos k hkJ m)
  have heq : α = (α i) • simpleRoot i := by
    ext m
    by_cases hm : m = i
    · subst m; simp [simpleRoot]
    · simp [simpleRoot,hz m hm,hm,Ne.symm hm]
  have hnorm : form Q α α = 1 :=
    (F16.Glue.geometricForm_geometricRepresentation Q.cs z (simpleRoot k) (simpleRoot k)).trans
      (F16.Glue.geometricForm_simpleRoot_self (M := Q.M) k)
  have H : form Q ((α i) • simpleRoot i) ((α i) • simpleRoot i) = 1 := by
    calc _ = form Q α α := congrArg₂ (fun a b => form Q a b) heq.symm heq.symm
         _ = 1 := hnorm
  unfold form at H
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,F16.Glue.geometricForm_simpleRoot_self,mul_one] at H
  have hc : α i = 1 := by nlinarith [hpos k hkJ i]
  exact ⟨k,hkJ,heq.trans (by rw [hc,one_smul])⟩

theorem positive_of_min_length (Q : CoxFactor) (z : Q.G) (k : Q.B) (h : Q.cs.length z ≤ Q.cs.length (z*Q.cs.simple k)) :
    F8.IsNonneg (vec Q z (simpleRoot k)) := by
  rcases (F8.root_nonneg_or_nonpos Q.cs _ ⟨z,k,rfl⟩).1 with hp | hn
  · exact hp
  · have hs := (F8.Inv.simpleRoot_mem_positiveRoots Q.cs k).2
    have hs' : F8.IsNonneg (grp Q 1 (simpleRoot k)) := by
      simp only [grp,map_one,Module.End.one_apply]; exact hs
    have hn' : F8.IsNonpos (grp Q z (grp Q 1 (simpleRoot k))) := by
      simp only [grp,map_one,Module.End.one_apply]; exact hn
    have hbad := reflection_shortens Q z 1 k hs' hn'
    exact False.elim ((not_lt_of_ge h) (by simpa using hbad))

theorem para_coord (Q : CoxFactor) (S : Finset Q.B) (k : Q.B) (hk : k ∉ S)
    (h : Q.G) (hh : h ∈ parabolic Q.cs ↑S) :
    ∀ x, (grp Q h x) k = x k := by
  change h ∈ Subgroup.closure (Q.cs.simple '' (↑S : Set Q.B)) at hh
  induction hh using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    intro x
    have hne : i ≠ k := fun hik => hk (hik ▸ hi)
    change (F16.CoxeterSystem.geometricRepresentation Q.cs _ x) k = _
    rw [F16.Glue.geometricRepresentation_simple_apply]
    simp [simpleRoot,hne]
  | one => simp [grp]
  | mul a b _ _ ha hb =>
    intro x
    exact (congrArg (fun y : Q.B →₀ ℝ => y k)
      (F16.Glue.geometricRepresentation_mul_apply Q.cs a b x)).trans ((ha _).trans (hb _))
  | inv a _ ha =>
    intro x
    simpa only [grp,F16.Glue.geometricRepresentation_apply_inv_apply] using
      (ha (grp Q a⁻¹ x)).symm

theorem root_support_of_conj_mem (Q : CoxFactor) (S : Finset Q.B) (g : Q.G) (i : Q.B)
    (h : g * Q.cs.simple i * g⁻¹ ∈ parabolic Q.cs ↑S) :
    ∀ k, (grp Q g (simpleRoot i)) k ≠ 0 → k ∈ S := by
  intro k hn
  by_contra hk
  let a := grp Q g (simpleRoot i)
  have he := para_coord Q S k hk _ h a
  have hr : grp Q (g * Q.cs.simple i * g⁻¹) a = -a := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _
      (F16.CoxeterSystem.geometricRepresentation Q.cs g (simpleRoot i)) = _
    rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply,
      F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,
      F16.Glue.geometricForm_simpleRoot_self]
    simp [a,grp,two_smul]
  rw [hr,Finsupp.neg_apply] at he
  exact hn (by change a k = 0; linarith)

theorem normalizes_iff {Q : CoxFactor} {S T : Finset Q.B} {g : Q.G}
    (h : parabolic Q.cs (T : Set Q.B) = (parabolic Q.cs (S : Set Q.B)).map (MulAut.conj g).toMonoidHom)
    (x : Q.G) :
    g*x*g⁻¹ ∈ parabolic Q.cs ↑T ↔ x ∈ parabolic Q.cs ↑S := by
  rw [h]
  constructor
  · rintro ⟨y,hy,hyx⟩
    exact (MulAut.conj g).injective (show (MulAut.conj g) y = (MulAut.conj g) x from hyx) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

theorem transport_of_minimal {Q : CoxFactor} (L T : Finset Q.B) (d : Q.G)
    (hd : ∀ x, d*x*d⁻¹ ∈ parabolic Q.cs ↑T ↔ x ∈ parabolic Q.cs ↑L)
    (hminR : ∀ i ∈ L, Q.cs.length d ≤ Q.cs.length (d * Q.cs.simple i))
    (hminL : ∀ j ∈ T, Q.cs.length d ≤ Q.cs.length (Q.cs.simple j * d)) :
    SimpleTransport Q L T d := by
  classical
  have hi (i : Q.B) (hi : i ∈ L) := positive_of_min_length Q d i (hminR i hi)
  have hj (j : Q.B) (hj : j ∈ T) : F8.IsNonneg (grp Q d⁻¹ (simpleRoot j)) := by
    apply positive_of_min_length
    have heq : (Q.cs.simple j * d)⁻¹ = d⁻¹ * Q.cs.simple j := by simp
    rw [← heq,Q.cs.length_inv,Q.cs.length_inv]
    exact hminL j hj
  have forth (i : L) : ∃ j : T, grp Q d (simpleRoot i.val) = simpleRoot j.val := by
    have hmem := (hd (Q.cs.simple i.val)).2 (Subgroup.subset_closure ⟨i.val,i.property,rfl⟩)
    have hs := root_support_of_conj_mem Q T d i.val hmem
    obtain ⟨j,hj',he⟩ := simple_of_supported_positive Q d⁻¹ i.val (↑T)
      hj (by simpa using hi i.val i.property) (by simpa using hs)
    refine ⟨⟨j,hj'⟩,?_⟩
    rw [← he]
    exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs d _
  have back (j : T) : ∃ i : L, grp Q d (simpleRoot i.val) = simpleRoot j.val := by
    have hmem : d⁻¹ * Q.cs.simple j.val * d ∈ parabolic Q.cs ↑L := (hd _).1 (by
      rw [show d*(d⁻¹*Q.cs.simple j.val*d)*d⁻¹ = Q.cs.simple j.val by group]
      exact Subgroup.subset_closure ⟨j.val,j.property,rfl⟩)
    have hs := root_support_of_conj_mem Q L d⁻¹ j.val (by simpa using hmem)
    obtain ⟨i,hi',he⟩ := simple_of_supported_positive Q d j.val (↑L) hi (hj _ j.property) hs
    exact ⟨⟨i,hi'⟩,he⟩
  choose f hf using forth
  have rinj (i j : Q.B) (h : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j := by
    by_contra hne
    have H := congrArg (fun x : Q.B →₀ ℝ => x j) h
    simp [simpleRoot,hne] at H
  have inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply rinj
    have he := (hf i).trans ((congrArg (fun k : T => simpleRoot k.val) hij).trans (hf j).symm)
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using congrArg (grp Q d⁻¹) he
  have surj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi'⟩ := back j
    exact ⟨i,Subtype.ext (rinj _ _ ((hf i).symm.trans hi'))⟩
  exact ⟨Equiv.ofBijective f ⟨inj,surj⟩,hf⟩

theorem minimal_transporter {Q : CoxFactor} {L T : Finset Q.B} (g : Q.G)
    (hg : parabolic Q.cs (T : Set Q.B) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj g).toMonoidHom) :
    ∃ d q : Q.G, q ∈ parabolic Q.cs ↑L ∧ g = d*q ∧ SimpleTransport Q L T d := by
  classical
  let P := parabolic Q.cs (L : Set Q.B)
  letI : Fintype Q.G := Fintype.ofFinite _
  let X := Finset.univ.filter (fun h : Q.G => h ∈ P)
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image X (fun h => Q.cs.length (g*h))
    (show X.Nonempty from ⟨1,by simpa [X] using P.one_mem⟩)
  have hpP : p ∈ P := by simpa [X] using hp
  let d := g*p
  have hd (x : Q.G) : d*x*d⁻¹ ∈ parabolic Q.cs ↑T ↔ x ∈ P := by
    rw [show d*x*d⁻¹ = g*(p*x*p⁻¹)*g⁻¹ by dsimp [d]; group,normalizes_iff hg]
    constructor
    · intro hh
      simpa [mul_assoc] using P.mul_mem (P.inv_mem hpP) (P.mul_mem hh hpP)
    · intro hx
      exact P.mul_mem (P.mul_mem hpP hx) (P.inv_mem hpP)
  refine ⟨d,p⁻¹,P.inv_mem hpP,by dsimp [d]; group,transport_of_minimal L T d hd ?_ ?_⟩
  · intro i hi
    have hp' : p*Q.cs.simple i ∈ P := P.mul_mem hpP (Subgroup.subset_closure ⟨i,hi,rfl⟩)
    simpa [d,mul_assoc] using hmin (p*Q.cs.simple i) (by simpa [X] using hp')
  · intro j hj
    let a := g⁻¹*Q.cs.simple j*g
    have ha : a ∈ P := (normalizes_iff hg _).1 (by
      rw [show g*a*g⁻¹ = Q.cs.simple j by dsimp [a]; group]
      exact Subgroup.subset_closure ⟨j,hj,rfl⟩)
    simpa [d,a,mul_assoc] using hmin (a*p) (by simpa [X] using P.mul_mem ha hpP)

theorem map_of_simpleTransport {Q : CoxFactor} {L T : Finset Q.B} {d : Q.G}
    (ht : SimpleTransport Q L T d) :
    parabolic Q.cs (T : Set Q.B) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj d).toMonoidHom := by
  obtain ⟨f,hf⟩ := ht
  have hc (i : L) : (MulAut.conj d) (Q.cs.simple i.val) = Q.cs.simple (f i).val := by
    have hh : F16.CoxeterSystem.geometricRepresentation Q.cs d (simpleRoot i.val) =
        F16.CoxeterSystem.geometricRepresentation Q.cs 1 (simpleRoot (f i).val) := by
      simpa [grp] using hf i
    simpa using F16.Glue.conj_eq_of_root_eq Q.cs hh
  unfold parabolic
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    let i := f.symm ⟨j,hj⟩
    exact ⟨_,⟨i.val,i.property,rfl⟩,by simpa [i] using hc i⟩
  · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
    exact ⟨(f ⟨i,hi⟩).val,(f ⟨i,hi⟩).property,(hc ⟨i,hi⟩).symm.trans h⟩

theorem inside_map {G : Type*} [Group G] (P : Subgroup G) (q : G) (hq : q ∈ P) :
    P = P.map (MulAut.conj q).toMonoidHom := by
  ext x
  constructor
  · intro hx
    refine ⟨q⁻¹*x*q,P.mul_mem (P.mul_mem (P.inv_mem hq) hx) hq,?_⟩
    change q*(q⁻¹*x*q)*q⁻¹ = x
    group
  · rintro ⟨y,hy,rfl⟩
    exact P.mul_mem (P.mul_mem hq hy) (P.inv_mem hq)

theorem transport_cancel {Q : CoxFactor} {L T U : Finset Q.B} {d e : Q.G}
    (hd : SimpleTransport Q L T d) (he : SimpleTransport Q L U e) :
    SimpleTransport Q U T (d*e⁻¹) := by
  obtain ⟨f,hf⟩ := hd
  obtain ⟨k,hk⟩ := he
  refine ⟨k.symm.trans f,fun i => ?_⟩
  have h := hk (k.symm i)
  rw [k.apply_symm_apply] at h
  rw [← h]
  change F16.CoxeterSystem.geometricRepresentation Q.cs _
    (F16.CoxeterSystem.geometricRepresentation Q.cs _ _) = _
  rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply]
  exact hf _

/-- The rank-one extension step of Deodhar's descent, with the internal
parabolic correction and the strictly shorter remaining transporter. -/
def ElementaryDescent : Prop :=
  ∀ (Q : CoxFactor) (L T : Finset Q.B) (d : Q.G), SimpleTransport Q L T d →
    ∀ s : Q.B, s ∉ L → Q.cs.length (d*Q.cs.simple s) < Q.cs.length d →
    ∃ (U : Finset Q.B) (m : MoveData Q L U) (q : Q.G), m.s = s ∧ q ∈ parabolic Q.cs ↑L ∧
      let e := F16.longest Q.cs (m.M : Set Q.B) * q
      SimpleTransport Q L U e ∧ Q.cs.length (d*e⁻¹) < Q.cs.length d

theorem simple_id {Q : CoxFactor} {L T : Finset Q.B} (h : SimpleTransport Q L T 1) : L = T := by
  obtain ⟨f,hf⟩ := h
  have hi (i : L) : i.val = (f i).val := by
    by_contra hn
    have H := congrArg (fun a : Q.B →₀ ℝ => a (f i).val) (hf i)
    simp [grp,simpleRoot,hn] at H
  ext i
  constructor
  · intro h
    have H : i = (f ⟨i,h⟩).val := hi ⟨i,h⟩
    exact H.symm ▸ (f ⟨i,h⟩).property
  · intro h
    have H := hi (f.symm ⟨i,h⟩)
    rw [f.apply_symm_apply] at H
    change (f.symm ⟨i,h⟩).val = i at H
    exact H ▸ (f.symm ⟨i,h⟩).property

theorem descent_outside {Q : CoxFactor} {L T : Finset Q.B} {d : Q.G}
    (hd : SimpleTransport Q L T d) {s : Q.B}
    (hs : Q.cs.length (d*Q.cs.simple s) < Q.cs.length d) : s ∉ L := by
  obtain ⟨f,hf⟩ := hd
  intro h
  have hh := F8.nonpos_of_length_gt Q.cs d s hs ((f ⟨s,h⟩).val)
  change (grp Q d (simpleRoot s)) (f ⟨s,h⟩).val ≤ 0 at hh
  rw [show grp Q d (simpleRoot s) = _ from hf ⟨s,h⟩,F16.Glue.simpleRoot_apply_self] at hh
  linarith

theorem decomposition_of_descent (step : ElementaryDescent)
    (nfmap : ∀ {Q : CoxFactor} {L T : Finset Q.B} {u : Q.G} (g : Q.G), IsNF Q L u 1 →
      parabolic Q.cs (T : Set Q.B) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj g).toMonoidHom →
      IsNF Q T (g*u*g⁻¹) 1) : MoveDecomposition := by
  intro Q L T u g hu _ hp
  have aux : ∀ n (d : Q.G), Q.cs.length d = n → ∀ (A B : Finset Q.B) (v : Q.G),
      SimpleTransport Q A B d → IsNF Q A v 1 → MoveChain Q (A,v) (B,d*v*d⁻¹) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro d hdn A B v hd hv
      by_cases h1 : d = 1
      · subst d
        obtain rfl := simple_id hd
        simp only [one_mul,inv_one,mul_one]
        exact Relation.ReflTransGen.refl
      obtain ⟨s,hs⟩ := Q.cs.exists_rightDescent_of_ne_one h1
      have hlt : Q.cs.length (d*Q.cs.simple s) < Q.cs.length d := by
        have := Q.cs.isRightDescent_iff.mp hs
        omega
      obtain ⟨U,m,q,_,hq,he,hshort⟩ := step Q A B d hd s (descent_outside hd hlt) hlt
      let w := F16.longest Q.cs (m.M : Set Q.B)
      let e := w*q
      let y := q*v*q⁻¹
      let z := e*v*e⁻¹
      have hy : IsNF Q A y 1 := nfmap q hv (inside_map _ q hq)
      have hz : IsNF Q U z 1 := nfmap e hv (map_of_simpleTransport he)
      have first : MoveChain Q (A,v) (A,y) :=
        Relation.ReflTransGen.single (Or.inl ⟨rfl,q,hq,rfl⟩)
      have second : MoveChain Q (A,y) (U,z) :=
        Relation.ReflTransGen.single (Or.inr ⟨hy,m,by change e*v*e⁻¹ = w*y*w⁻¹; dsimp [e,y]; group⟩)
      have last := ih _ (show Q.cs.length (d*e⁻¹) < n by simpa only [← hdn] using hshort)
        (d*e⁻¹) rfl U B z (transport_cancel hd he) hz
      have end_eq : (d*e⁻¹)*z*(d*e⁻¹)⁻¹ = d*v*d⁻¹ := by dsimp [z]; group
      rw [end_eq] at last
      exact (first.trans second).trans last
  obtain ⟨d,q,hq,hg,hd⟩ := minimal_transporter g hp
  have first : MoveChain Q (L,u) (L,q*u*q⁻¹) :=
    Relation.ReflTransGen.single (Or.inl ⟨rfl,q,hq,rfl⟩)
  have last := aux _ d rfl L T (q*u*q⁻¹) hd (nfmap q hu (inside_map _ q hq))
  have he : d*(q*u*q⁻¹)*d⁻¹ = g*u*g⁻¹ := by rw [hg]; group
  rw [he] at last
  exact first.trans last

theorem simple_self (Q : CoxFactor) (s : Q.B) :
    grp Q (Q.cs.simple s) (simpleRoot s) = -simpleRoot s := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_self]
  simp [two_smul]

theorem neg_desc (Q : CoxFactor) (g : Q.G) (s : Q.B)
    (h : F8.IsNonpos (grp Q g (simpleRoot s))) :
    Q.cs.length (g * Q.cs.simple s) < Q.cs.length g := by
  have ha : F8.IsNonneg (grp Q 1 (simpleRoot s)) := by
    simp only [grp,map_one,Module.End.one_apply]
    exact (F8.Inv.simpleRoot_mem_positiveRoots Q.cs s).2
  have hn : F8.IsNonpos (grp Q g (grp Q 1 (simpleRoot s))) := by simpa [grp] using h
  simpa using reflection_shortens Q g 1 s ha hn

theorem longest_spec (Q : CoxFactor) (S : Finset Q.B) :
    F16.longest Q.cs (S : Set Q.B) ∈ parabolic Q.cs ↑S ∧
    ∀ i ∈ S, Q.cs.length (F16.longest Q.cs (S : Set Q.B) * Q.cs.simple i) <
      Q.cs.length (F16.longest Q.cs (S : Set Q.B)) := by
  classical
  let P := parabolic Q.cs (S : Set Q.B)
  letI : Fintype Q.G := Fintype.ofFinite _
  let X := Finset.univ.filter (fun h : Q.G => h ∈ P)
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image X Q.cs.length
    (show X.Nonempty from ⟨1,by simpa [X] using P.one_mem⟩)
  have hpP : p ∈ P := by simpa [X] using hp
  apply Classical.epsilon_spec (p := fun u : Q.G => u ∈ parabolic Q.cs (S : Set Q.B) ∧
    ∀ i ∈ (S : Set Q.B), Q.cs.length (u * Q.cs.simple i) < Q.cs.length u)
  refine ⟨p,hpP,fun i hi => ?_⟩
  have hps : p*Q.cs.simple i ∈ P := P.mul_mem hpP (Subgroup.subset_closure ⟨i,hi,rfl⟩)
  have hmax' := hmax (p*Q.cs.simple i) (by simpa [X] using hps)
  by_contra! h
  have hnn := positive_of_min_length Q p i h
  have hneg : F8.IsNonpos (grp Q (p*Q.cs.simple i) (simpleRoot i)) := by
    intro k
    change (F16.CoxeterSystem.geometricRepresentation Q.cs _ _) k ≤ 0
    rw [F16.Glue.geometricRepresentation_mul_apply]
    change (grp Q p (grp Q (Q.cs.simple i) (simpleRoot i))) k ≤ 0
    rw [simple_self,map_neg,Finsupp.neg_apply]
    exact neg_nonpos.mpr (hnn k)
  have hh := neg_desc Q _ i hneg
  rw [Q.cs.simple_mul_simple_cancel_right] at hh
  omega

def InversionsLE (Q : CoxFactor) (e d : Q.G) : Prop :=
  ∀ a ∈ positiveRoots Q.cs, F8.IsNonpos (grp Q e a) → F8.IsNonpos (grp Q d a)

theorem length_of_inversions (Q : CoxFactor) (e d : Q.G) (H : InversionsLE Q e d) :
    Q.cs.length (d*e⁻¹) + Q.cs.length e = Q.cs.length d := by
  have T : F8.TitsFacts Q.cs :=
    ⟨fun w i h => F8.nonneg_of_length_lt Q.cs w i h,
      fun w i h => F8.nonpos_of_length_gt Q.cs w i h,F8.root_nonneg_or_nonpos Q.cs⟩
  suffices ∀ n (v : Q.G), Q.cs.length v = n → ∀ z : Q.G, InversionsLE Q v z →
      Q.cs.length (z*v⁻¹) + Q.cs.length v = Q.cs.length z by
    exact this _ e rfl d H
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv z h
    by_cases hv1 : v = 1
    · subst v; simp [Q.cs.length_one]
    obtain ⟨s,hs⟩ := Q.cs.exists_rightDescent_of_ne_one hv1
    have hv' := Q.cs.isRightDescent_iff.mp hs
    have hsv := F8.nonpos_of_length_gt Q.cs v s (show Q.cs.length (v*Q.cs.simple s) < Q.cs.length v by omega)
    have hsz := neg_desc Q z s (h _ (F8.Inv.simpleRoot_mem_positiveRoots Q.cs s) hsv)
    have hz' : Q.cs.length (z*Q.cs.simple s) + 1 = Q.cs.length z := Q.cs.isRightDescent_iff.mp hsz
    have hh : InversionsLE Q (v*Q.cs.simple s) (z*Q.cs.simple s) := by
      intro a ha hneg
      by_cases he : a = simpleRoot s
      · subst a
        have hp := F8.nonneg_of_length_lt Q.cs (v*Q.cs.simple s) s
          (show Q.cs.length (v*Q.cs.simple s) < Q.cs.length (v*Q.cs.simple s*Q.cs.simple s) by
            rw [Q.cs.simple_mul_simple_cancel_right]; omega)
        exact False.elim ((F8.root_nonneg_or_nonpos Q.cs _ ⟨v*Q.cs.simple s,s,rfl⟩).2 ⟨hp,hneg⟩)
      · have hb := (F8.Inv.simple_apply_mem_positiveRoots Q.cs T s ha he).1
        change F8.IsNonpos (F16.CoxeterSystem.geometricRepresentation Q.cs _ _) at hneg ⊢
        rw [F16.Glue.geometricRepresentation_mul_apply] at hneg ⊢
        exact h _ hb hneg
    have hsum := ih _ (show Q.cs.length (v*Q.cs.simple s) < n by omega) _ rfl _ hh
    rw [show z*Q.cs.simple s*(v*Q.cs.simple s)⁻¹ = z*v⁻¹ by simp [mul_assoc]] at hsum
    omega

theorem action_coord (Q : CoxFactor) (w : Q.G) (a : Q.B →₀ ℝ) (k : Q.B) :
    (grp Q w a) k = ∑ i ∈ a.support, a i * (grp Q w (simpleRoot i)) k := by
  have ex : grp Q w a = ∑ i ∈ a.support, a i • grp Q w (simpleRoot i) := by
    calc grp Q w a = grp Q w (a.sum fun j c => Finsupp.single j c) :=
           congrArg (grp Q w) (Finsupp.sum_single a).symm
         _ = _ := by
           unfold Finsupp.sum
           rw [map_sum]
           apply Finset.sum_congr rfl
           intro j _
           change grp Q w (Finsupp.single j (a j)) = _
           rw [← Finsupp.smul_single_one,map_smul]
           rfl
  simpa only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] using
    congrArg (fun x : Q.B →₀ ℝ => x k) ex

/-- All right descents outside a transported simple system have a negative
coordinate transverse to the target parabolic. -/
theorem transverse {Q : CoxFactor} {L T : Finset Q.B} {d : Q.G} {s : Q.B}
    (hd : SimpleTransport Q L T d) (hs : s ∉ L)
    (hn : F8.IsNonpos (grp Q d (simpleRoot s))) :
    ∃ k ∉ T, (grp Q d (simpleRoot s)) k < 0 := by
  obtain ⟨f,hf⟩ := hd
  let a := grp Q d (simpleRoot s)
  by_contra! hh
  have ht (k : Q.B) (hk : k ∈ a.support) : k ∈ T := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hk) (le_antisymm (hn k) (hh k h))
  have hz (i : T) : grp Q d⁻¹ (simpleRoot i.val) = simpleRoot (f.symm i).val := by
    have hh := hf (f.symm i)
    rw [f.apply_symm_apply] at hh
    rw [← hh]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs d _
  have h := action_coord Q d⁻¹ a s
  rw [show grp Q d⁻¹ a = simpleRoot s from F16.Glue.geometricRepresentation_inv_apply_apply Q.cs d _,
      F16.Glue.simpleRoot_apply_self] at h
  have hsum : (∑ i ∈ a.support, a i*(grp Q d⁻¹ (simpleRoot i)) s) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    let t : T := ⟨i,ht _ hi⟩
    have hne : (f.symm t).val ≠ s := fun he => hs (he ▸ (f.symm t).property)
    rw [show grp Q d⁻¹ (simpleRoot i) = _ from hz t]
    simp [simpleRoot,hne]
  linarith

/-- A nonidentity element of the rank-one extension which preserves its
positive simple subsystem removes a nonempty set of inversions from d. -/
theorem descent_in_extension {Q : CoxFactor} {L T U : Finset Q.B} {d e : Q.G} {s : Q.B}
    (hd : SimpleTransport Q L T d) (hs : s ∉ L)
    (hds : Q.cs.length (d*Q.cs.simple s) < Q.cs.length d)
    (hem : e ∈ parabolic Q.cs ↑(insert s L)) (he : SimpleTransport Q L U e) (hne : e ≠ 1) :
    Q.cs.length (d*e⁻¹) < Q.cs.length d := by
  have hdn := F8.nonpos_of_length_gt Q.cs d s hds
  obtain ⟨k,hk,hdk⟩ := transverse hd hs hdn
  obtain ⟨f,hf⟩ := hd
  obtain ⟨p,hp⟩ := he
  have H : InversionsLE Q e d := by
    intro a ha hneg
    have hsup (i : Q.B) (hi : i ∈ a.support) : i ∈ insert s L := by
      by_contra h
      have hc := para_coord Q (insert s L) i h e hem a
      exact (Finsupp.mem_support_iff.mp hi) (le_antisymm (hc ▸ hneg i) (ha.2 i))
    have has : s ∈ a.support := by
      by_contra h
      have hpos : F8.IsNonneg (grp Q e a) := by
        intro j
        rw [action_coord]
        apply Finset.sum_nonneg
        intro i hi
        have hiL : i ∈ L := (Finset.mem_insert.mp (hsup i hi)).resolve_left (fun his => h (his ▸ hi))
        have hx := (F8.Inv.simpleRoot_mem_positiveRoots Q.cs (p ⟨i,hiL⟩).val).2 j
        rw [show grp Q e (simpleRoot i) = _ from hp ⟨i,hiL⟩]
        exact mul_nonneg (ha.2 i) hx
      exact (F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs e ha.1)).2 ⟨hpos,hneg⟩
    have hc : (grp Q d a) k = a s * (grp Q d (simpleRoot s)) k := by
      rw [action_coord,Finset.sum_eq_single_of_mem s has]
      intro i hi his
      have hiL : i ∈ L := (Finset.mem_insert.mp (hsup i hi)).resolve_left his
      have hn : (f ⟨i,hiL⟩).val ≠ k := fun heq => hk (heq ▸ (f ⟨i,hiL⟩).property)
      rw [show grp Q d (simpleRoot i) = _ from hf ⟨i,hiL⟩]
      simp [simpleRoot,hn]
    rcases (F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs d ha.1)).1 with hpos | hh
    · have hstrict := mul_neg_of_pos_of_neg (lt_of_le_of_ne (ha.2 s) (Ne.symm (Finsupp.mem_support_iff.mp has))) hdk
      exact False.elim ((not_lt_of_ge (hpos k)) (hc ▸ hstrict))
    · exact hh
  have hlen := length_of_inversions Q e d H
  have hpos := Nat.pos_of_ne_zero (mt Q.cs.length_eq_zero_iff.mp hne)
  omega

theorem longest_opposition (Q : CoxFactor) (S : Finset Q.B) :
    ∃ f : S ≃ S, ∀ i : S, grp Q (F16.longest Q.cs (S : Set Q.B)) (simpleRoot i.val) =
        -simpleRoot (f i).val := by
  classical
  let p := F16.longest Q.cs (S : Set Q.B)
  have hspec := longest_spec Q S
  have hmem : p ∈ parabolic Q.cs ↑S := hspec.1
  have hsign (i : Q.B) (hi : i ∈ S) : F8.IsNonpos (grp Q p (simpleRoot i)) :=
    F8.nonpos_of_length_gt Q.cs p i (hspec.2 _ hi)
  let E : Set (Q.B →₀ ℝ) := {a | a ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → a i = 0}
  have hfin : E.Finite := (Set.finite_range (fun z : Q.G × Q.B => grp Q z.1 (simpleRoot z.2))).subset (by
    intro a ha
    obtain ⟨w,i,he⟩ := ha.1.1
    exact ⟨(w,i),he⟩)
  letI : Fintype E := hfin.fintype
  have simple_in (i : S) : simpleRoot i.val ∈ E :=
    ⟨F8.Inv.simpleRoot_mem_positiveRoots Q.cs _,fun k hk => by
      have hn : i.val ≠ k := fun he => hk (he ▸ i.property)
      simp [simpleRoot,hn]⟩
  let G (a : E) : E := ⟨-grp Q p a.val,by
    refine ⟨⟨(F8.neg_mem_roots_iff Q.cs _).2 (F16.Glue.geometricRepresentation_mem_roots Q.cs p a.property.1.1),?_⟩,?_⟩
    · intro k
      rw [Finsupp.neg_apply,neg_nonneg,action_coord]
      apply Finset.sum_nonpos
      intro j hj
      have hjS : j ∈ S := by
        by_contra hh
        exact (Finsupp.mem_support_iff.mp hj) (a.property.2 j hh)
      exact mul_nonpos_of_nonneg_of_nonpos (a.property.1.2 j) (hsign j hjS k)
    · intro k hk
      rw [Finsupp.neg_apply,para_coord Q S k hk p hmem,a.property.2 k hk,neg_zero]⟩
  have gi : Function.Injective G := by
    intro a b h
    have hv : -grp Q p a.val = -grp Q p b.val := congrArg Subtype.val h
    apply Subtype.ext
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using
      congrArg (grp Q p⁻¹) (neg_inj.mp hv)
  have gs := Finite.surjective_of_injective gi
  let v := F16.longest Q.cs Set.univ
  let k := F16.opp Q.cs Set.univ
  have hv (i : Q.B) : grp Q v (simpleRoot i) = -simpleRoot (k i) := F9.longest_simpleRoot Q.cs i
  have hvs (a : Q.B →₀ ℝ) (ha : F8.IsNonpos a) : F8.IsNonneg (grp Q v a) := by
    intro j
    rw [action_coord]
    apply Finset.sum_nonneg
    intro i _
    rw [hv,Finsupp.neg_apply]
    exact mul_nonneg_of_nonpos_of_nonpos (ha i) (neg_nonpos.mpr ((F8.Inv.simpleRoot_mem_positiveRoots Q.cs _).2 j))
  have pre (i : S) : ∃ j : S, grp Q p (simpleRoot j.val) = -simpleRoot i.val := by
    obtain ⟨a,ha⟩ := gs ⟨_,simple_in i⟩
    have hpa : -grp Q p a.val = simpleRoot i.val := congrArg Subtype.val ha
    have heq : grp Q (v*p) a.val = simpleRoot (k i.val) := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
      rw [F16.Glue.geometricRepresentation_mul_apply]
      change grp Q v (grp Q p a.val) = _
      rw [neg_eq_iff_eq_neg.mp hpa,map_neg,hv,neg_neg]
    have hi : grp Q (v*p)⁻¹ (simpleRoot (k i.val)) = a.val := by
      rw [← heq]
      exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs _ _
    obtain ⟨j,hj,h⟩ := simple_of_supported_positive Q (v*p) (k i.val) (S : Set Q.B)
      (fun j hj => by
        change F8.IsNonneg (F16.CoxeterSystem.geometricRepresentation Q.cs _ _)
        rw [F16.Glue.geometricRepresentation_mul_apply]
        exact hvs _ (hsign _ hj))
      (by change F8.IsNonneg (grp Q _ _); rw [hi]; exact a.property.1.2)
      (by intro j hj; by_contra hjs; exact hj ((congrArg (fun x : Q.B →₀ ℝ => x j) hi).trans (a.property.2 j hjs)))
    refine ⟨⟨j,hj⟩,?_⟩
    have he : grp Q v (grp Q p (simpleRoot j)) = grp Q v (-simpleRoot i.val) := by
      rw [map_neg,hv,neg_neg]
      exact (F16.Glue.geometricRepresentation_mul_apply Q.cs v p _).symm.trans h
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using congrArg (grp Q v⁻¹) he
  choose f hf using pre
  have inj : Function.Injective f := by
    intro i j h
    have he := (hf i).symm.trans ((congrArg (fun z : S => grp Q p (simpleRoot z.val)) h).trans (hf j))
    apply Subtype.ext
    by_contra hne
    have := congrArg (fun a : Q.B →₀ ℝ => a j.val) (neg_inj.mp he)
    simp [simpleRoot,hne] at this
  let g := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  refine ⟨g.symm,fun i => ?_⟩
  have hh := hf (g.symm i)
  change grp Q p (simpleRoot (g (g.symm i)).val) = _ at hh
  simpa using hh

theorem component_at (Q : CoxFactor) (K : Finset Q.B) (s : Q.B) (hs : s ∈ K) :
    ∃ M : Finset Q.B, s ∈ M ∧ M ⊆ K ∧ ConnectedOn Q M ∧
      ∀ i ∈ M, ∀ j ∈ K, j ∉ M → Q.M i j = 2 := by
  classical
  let G := (coxeterGraph Q.M).induce (K : Set Q.B)
  let r : K := ⟨s,hs⟩
  let M := K.filter fun i => ∃ h : i ∈ K, G.Reachable r ⟨i,h⟩
  have sub : M ⊆ K := Finset.filter_subset _ _
  have mem (b : K) : b.val ∈ M ↔ G.Reachable r b := by simp [M,b.property]
  have hsr : s ∈ M := (mem r).2 .rfl
  let H := (coxeterGraph Q.M).induce (M : Set Q.B)
  let embed (b : K) (hb : G.Reachable r b) : M := ⟨b.val,(mem b).2 hb⟩
  have liftW {b c : K} (p : G.Walk b c) : ∀ (hb : G.Reachable r b) (hc : G.Reachable r c),
      H.Reachable (embed b hb) (embed c hc) := by
    induction p with
    | nil => intro _ _; exact .rfl
    | cons h p ih =>
      intro hb hc
      have hj := hb.trans h.reachable
      exact (show H.Adj (embed _ hb) (embed _ hj) from h).reachable.trans (ih hj hc)
  have from_r (i : M) : H.Reachable ⟨s,hsr⟩ i := by
    let b : K := ⟨i.val,sub i.property⟩
    have hb := (mem b).1 i.property
    obtain ⟨p⟩ := hb
    exact liftW p .rfl ⟨p⟩
  letI : Nonempty M := ⟨⟨s,hsr⟩⟩
  refine ⟨M,hsr,sub,⟨fun a b => (from_r a).symm.trans (from_r b)⟩,?_⟩
  intro i hi j hj hjM
  by_contra hm
  have diff : i ≠ j := fun he => hjM (he ▸ hi)
  have adj : G.Adj ⟨i,sub hi⟩ ⟨j,hj⟩ := by
    change (coxeterGraph Q.M).Adj i j
    exact (SimpleGraph.fromRel_adj (fun x y => Q.M x y ≠ 2) i j).2 ⟨diff,Or.inl hm⟩
  exact hjM ((mem ⟨j,hj⟩).2 (((mem ⟨i,sub hi⟩).1 hi).trans adj.reachable))

theorem fix_orth (Q : CoxFactor) (S : Finset Q.B) (j : Q.B)
    (ho : ∀ i ∈ S, Q.M i j = 2) (w : Q.G) (hw : w ∈ parabolic Q.cs ↑S) :
    grp Q w (simpleRoot j) = simpleRoot j := by
  change w ∈ Subgroup.closure (Q.cs.simple '' (S : Set Q.B)) at hw
  induction hw using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_simpleRoot,ho _ hi]
    norm_num [Real.cos_pi_div_two]
  | one => simp [grp]
  | mul a b _ _ ha hb =>
    exact (F16.Glue.geometricRepresentation_mul_apply Q.cs a b _).trans ((congrArg (grp Q a) hb).trans ha)
  | inv a _ ha =>
    simpa only [grp,F16.Glue.geometricRepresentation_inv_apply_apply] using (congrArg (grp Q a⁻¹) ha).symm

theorem signed_conj (Q : CoxFactor) (w : Q.G) (i j : Q.B)
    (h : grp Q w (simpleRoot i) = simpleRoot j ∨ grp Q w (simpleRoot i) = -simpleRoot j) :
    (MulAut.conj w) (Q.cs.simple i) = Q.cs.simple j := by
  rcases h with hp|hn
  · have hh : grp Q w (simpleRoot i) = grp Q 1 (simpleRoot j) := by simpa [grp] using hp
    simpa using F16.Glue.conj_eq_of_root_eq Q.cs hh
  · have hh := hn.trans (simple_self Q j).symm
    simpa using F16.Glue.conj_eq_of_root_eq Q.cs hh

theorem parabolic_mono (Q : CoxFactor) {A B : Finset Q.B} (h : A ⊆ B) :
    parabolic Q.cs ↑A ≤ parabolic Q.cs ↑B :=
  Subgroup.closure_mono (Set.image_mono h)

theorem elementary_descent : ElementaryDescent := by
  classical
  intro Q L T d hd s hs hds
  let K := insert s L
  have hsk : s ∈ K := Finset.mem_insert_self _ _
  obtain ⟨M,hsm,sub,conn,orth⟩ := component_at Q K s hsk
  obtain ⟨p,hp⟩ := longest_opposition Q M
  let t := (p ⟨s,hsm⟩).val
  have htm : t ∈ M := (p ⟨s,hsm⟩).property
  have htk : t ∈ K := sub htm
  let U := K.erase t
  let w := F16.longest Q.cs (M : Set Q.B)
  have hw := (longest_spec Q M).1
  have LK : L ⊆ K := Finset.subset_insert _ _
  let m : MoveData Q L U :=
    { M := M, s := s, t := t, hs := hs, ht := Finset.notMem_erase _ _, hM := conn,
      hsin := hsm, htin := htm, carrier := (Finset.insert_erase htk).symm,
      inside := sub, orth := fun i hi j hj => orth i hi j (LK hj),
      perm := p, target := rfl, opp := hp }
  have hc (i : M) : (MulAut.conj w) (Q.cs.simple i.val) = Q.cs.simple (p i).val :=
    signed_conj Q w _ _ (Or.inr (hp i))
  have outside (i : Q.B) (hi : i ∈ K) (hiM : i ∉ M) :
      (MulAut.conj w) (Q.cs.simple i) = Q.cs.simple i :=
    signed_conj Q w _ _ (Or.inl (fix_orth Q M i (fun j hj => orth j hj i hi hiM) w hw))
  have wp : parabolic Q.cs (U : Set Q.B) = (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj w).toMonoidHom := by
    unfold parabolic
    rw [MonoidHom.map_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hjt,hjk⟩ := Finset.mem_erase.mp hj
      by_cases hjM : j ∈ M
      · let i := p.symm ⟨j,hjM⟩
        have hij : (p i).val = j := congrArg Subtype.val (p.apply_symm_apply _)
        have his : i.val ≠ s := fun h => hjt (hij.symm.trans (congrArg (fun a : M => (p a).val) (Subtype.ext h)))
        have hil := (Finset.mem_insert.mp (sub i.property)).resolve_left his
        exact ⟨_,⟨i.val,hil,rfl⟩,(hc i).trans (congrArg Q.cs.simple hij)⟩
      · have hjs : j ≠ s := fun h => hjM (h.symm ▸ hsm)
        exact ⟨_,⟨j,(Finset.mem_insert.mp hjk).resolve_left hjs,rfl⟩,outside j hjk hjM⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      by_cases hiM : i ∈ M
      · let j := p ⟨i,hiM⟩
        have hjt : j.val ≠ t := by
          intro h
          have his : (⟨i,hiM⟩ : M) = ⟨s,hsm⟩ := p.injective (Subtype.ext h)
          have his' : i = s := congrArg Subtype.val his
          exact hs (his' ▸ hi)
        exact ⟨j.val,Finset.mem_erase.mpr ⟨hjt,sub j.property⟩,(hc ⟨i,hiM⟩).symm⟩
      · exact ⟨i,Finset.mem_erase.mpr ⟨fun h => hiM (h.symm ▸ htm),LK hi⟩,(outside i (LK hi) hiM).symm⟩
  obtain ⟨e,r,hr,hwr,he⟩ := minimal_transporter w wp
  let q := r⁻¹
  have hq : q ∈ parabolic Q.cs ↑L := (parabolic Q.cs ↑L).inv_mem hr
  have hwe : w*q = e := by rw [hwr]; dsimp [q]; group
  have emem : e ∈ parabolic Q.cs ↑K := hwe ▸ (parabolic Q.cs ↑K).mul_mem (parabolic_mono Q sub hw) (parabolic_mono Q LK hq)
  have hne : e ≠ 1 := by
    intro h
    have hwin : w ∈ parabolic Q.cs ↑L := by simpa [hwr,h] using hr
    have hkeep := para_coord Q L s hs w hwin (simpleRoot s)
    rw [show grp Q w (simpleRoot s) = -simpleRoot t from hp ⟨s,hsm⟩,
      F16.Glue.simpleRoot_apply_self,Finsupp.neg_apply] at hkeep
    have hnn := (F8.Inv.simpleRoot_mem_positiveRoots Q.cs t).2 s
    change 0 ≤ (simpleRoot t : Q.B →₀ ℝ) s at hnn
    linarith
  refine ⟨U,m,q,rfl,hq,?_⟩
  change SimpleTransport Q L U (w*q) ∧ Q.cs.length (d*(w*q)⁻¹) < Q.cs.length d
  rw [hwe]
  exact ⟨he,descent_in_extension hd hs hds emem he hne⟩

end Deodhar

namespace SignedMove

open Classical

variable {Q : CoxFactor} {F : F16.Refl} {L T : Finset Q.B} {w : Q.G}

abbrev V (Q : CoxFactor) := Q.B →₀ ℝ

def PM {V : Type*} [Neg V] (a b : V) : Prop := a = b ∨ a = -b

theorem pm_symm {a b : V Q} (h : PM a b) : PM b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simp [h])

theorem pm_trans {a b c : V Q} (h : PM a b) (k : PM b c) : PM a c := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp [PM]

theorem pm_map (f : V Q →ₗ[ℝ] V Q) {a b : V Q} (h : PM a b) : PM (f a) (f b) := by
  rcases h with rfl | rfl <;> simp [PM]

theorem inv_act (x : V Q) : grp Q w⁻¹ (grp Q w x) = x :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs w x

theorem mul_act (g h : Q.G) (x : V Q) : grp Q (g*h) x = grp Q g (grp Q h x) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h x

structure Bare (Q : CoxFactor) (L T : Finset Q.B) (w : Q.G) where
  e : Equiv.Perm Q.B
  sets : ∀ i, i ∈ L ↔ e i ∈ T
  basis : ∀ i ∈ L, PM (grp Q w (simpleRoot i)) (simpleRoot (e i))

structure Chart (Q : CoxFactor) (F : F16.Refl) (L T : Finset Q.B) (w : Q.G) extends Bare Q L T w where
  colours : ∀ i, InJ Q F (e i) ↔ InJ Q F i

def Bare.rev (c : Bare Q L T w) : Bare Q T L w⁻¹ where
  e := c.e.symm
  sets j := by simpa using (c.sets (c.e.symm j)).symm
  basis j hj := by
    obtain ⟨i,rfl⟩ := c.e.surjective j
    rw [c.e.symm_apply_apply]
    have hh := pm_symm (pm_map (grp Q w⁻¹) (c.basis i ((c.sets i).2 hj)))
    rwa [inv_act] at hh

def Chart.rev (c : Chart Q F L T w) : Chart Q F T L w⁻¹ where
  toBare := c.toBare.rev
  colours j := by simpa [Bare.rev] using (c.colours (c.e.symm j)).symm

def supported (L : Finset Q.B) (a : V Q) := ∀ k, k ∉ L → a k = 0

noncomputable def proj (Q : CoxFactor) (F : F16.Refl) : V Q →ₗ[ℝ] V Q where
  toFun := partJ Q F
  map_add' x y := by
    classical
    ext k
    by_cases h : InJ Q F k <;> simp [partJ,Finsupp.filter_apply,h]
  map_smul' r x := by
    classical
    ext k
    by_cases h : InJ Q F k <;> simp [partJ,Finsupp.filter_apply,h]

theorem proj_basis (i : Q.B) : proj Q F (simpleRoot i) =
    if InJ Q F i then simpleRoot i else 0 := by
  classical
  ext k
  by_cases hk : k = i
  · subst k
    by_cases hi : InJ Q F i <;> simp [proj,partJ,Finsupp.filter_apply,hi]
  · by_cases hi : InJ Q F i <;> by_cases hj : InJ Q F k <;>
      simp [proj,partJ,Finsupp.filter_apply,hi,hj,simpleRoot,Finsupp.single_apply,Ne.symm hk]

theorem expand_supported {a : V Q} (ha : supported L a) :
    a = ∑ i ∈ L, a i • simpleRoot i := by
  classical
  ext k
  by_cases hk : k ∈ L <;>
    simp [Finsupp.finsetSum_apply,Finsupp.smul_apply,simpleRoot,Finsupp.single_apply,mul_ite,hk,
      smul_eq_mul, Finset.sum_ite_eq] <;> exact ha k hk

theorem map_supported (c : Chart Q F L T w) {a : V Q} (ha : supported L a) :
    supported T (grp Q w a) := by
  classical
  intro j hj
  conv_lhs => rw [expand_supported ha]
  rw [map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : c.e i ≠ j := fun he => hj (he ▸ (c.sets i).1 hi)
  rw [map_smul]
  rcases c.basis i hi with h | h <;> rw [h] <;>
    simp [simpleRoot,Finsupp.single_apply,Finsupp.smul_apply,hne]

theorem map_proj (c : Chart Q F L T w) {a : V Q} (ha : supported L a) :
    proj Q F (grp Q w a) = grp Q w (proj Q F a) := by
  classical
  rw [expand_supported ha]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun x : V Q => a i • x)
  rcases c.basis i hi with h | h <;> by_cases hJ : InJ Q F i <;>
    simp [h,proj_basis,c.colours,hJ]

def good (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (u : Q.G) (a : V Q) :=
  supported L a ∧ (∀ i ∈ L, ¬ InJ Q F i → F16.CoxeterMatrix.geometricForm Q.M a (simpleRoot i) = 0) ∧
    grp Q u (proj Q F a) = -proj Q F a

theorem good_neg {u : Q.G} {a : V Q} (h : good Q F L u a) : good Q F L u (-a) := by
  rcases h with ⟨hs,ho,he⟩
  refine ⟨fun i hi => by simp [hs i hi],fun i hi hj => ?_,?_⟩
  · simp [LinearMap.neg_apply,ho i hi hj]
  · simp only [map_neg,he]

theorem good_act (c : Chart Q F L T w) {u : Q.G} {a : V Q} (h : good Q F L u a) :
    good Q F T (w*u*w⁻¹) (grp Q w a) := by
  rcases h with ⟨hs,ho,he⟩
  refine ⟨map_supported c hs,?_,?_⟩
  · intro j hj hJ
    obtain ⟨i,rfl⟩ := c.e.surjective j
    have hi := (c.sets i).2 hj
    have hn := ho i hi (fun h => hJ ((c.colours i).2 h))
    have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs w a (simpleRoot i)
    change F16.CoxeterMatrix.geometricForm Q.M (grp Q w a) (grp Q w (simpleRoot i)) = _ at hh
    rcases c.basis i hi with hb | hb <;> simpa [hb,hn] using hh
  · rw [map_proj c hs,mul_act,mul_act,inv_act,he,map_neg]

def counted (Q : CoxFactor) (F : F16.Refl) (L : Finset Q.B) (u : Q.G) :=
  {a : V Q | a ∈ positiveRoots Q.cs ∧ good Q F L u a}

theorem orient_root {x : V Q} (hr : x ∈ roots Q.cs) :
    ∃ a ∈ positiveRoots Q.cs, PM x a := by
  rcases (F8.root_nonneg_or_nonpos Q.cs x hr).1 with h | h
  · exact ⟨x,⟨hr,h⟩,Or.inl rfl⟩
  · exact ⟨-x,⟨(F8.neg_mem_roots_iff Q.cs x).2 hr,fun j => neg_nonneg.mpr (h j)⟩,Or.inr (neg_neg _).symm⟩

theorem positive_unique {a b : V Q} (ha : a ∈ positiveRoots Q.cs)
    (hb : b ∈ positiveRoots Q.cs) (h : PM a b) : a = b := by
  rcases h with h | h
  · exact h
  · ext i
    have hn := congrArg (fun z : V Q => z i) h
    change a i = -(b i) at hn
    linarith [ha.2 i,hb.2 i]

theorem counted_image (c : Chart Q F L T w) {u : Q.G} (a : counted Q F L u) :
    ∃ b : counted Q F T (w*u*w⁻¹), PM (grp Q w a.val) b.val := by
  obtain ⟨b,hb,h⟩ := orient_root (F16.Glue.geometricRepresentation_mem_roots Q.cs w a.property.1.1)
  change PM (grp Q w a.val) b at h
  have hg := good_act c a.property.2
  refine ⟨⟨b,hb,?_⟩,h⟩
  rcases h with hh | hh
  · rwa [hh] at hg
  · simpa [hh] using good_neg hg

theorem count_eq (c : Chart Q F L T w) (u : Q.G) :
    NL Q F L u = NL Q F T (w*u*w⁻¹) := by
  classical
  let f (a : counted Q F L u) := (counted_image c a).choose
  have hf (a : counted Q F L u) : PM (grp Q w a.val) (f a).val := (counted_image c a).choose_spec
  have inj : Function.Injective f := by
    intro a b h
    have hp := pm_trans (hf a) (h ▸ pm_symm (hf b))
    have hh := pm_map (grp Q w⁻¹) hp
    simp only [inv_act] at hh
    exact Subtype.ext (positive_unique a.property.1 b.property.1 hh)
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := counted_image c.rev b
    have he : w⁻¹ * (w*u*w⁻¹) * (w⁻¹)⁻¹ = u := by group
    let x : counted Q F L u := ⟨a.val,(congrArg (fun v => a.val ∈ counted Q F L v) he).mp a.property⟩
    have hx : PM (grp Q w⁻¹ b.val) x.val := ha
    have hh := pm_map (grp Q w) hx
    rw [show grp Q w (grp Q w⁻¹ b.val) = b.val from F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w _] at hh
    exact ⟨x,Subtype.ext (positive_unique (f x).property.1 b.property.1
      (pm_symm (pm_trans hh (hf x))))⟩
  have changeCount (S : Finset Q.B) (v : Q.G) : NL Q F S v = Nat.card (counted Q F S v) := by
    unfold NL
    congr 1
    ext a
    change ((_ ∧ _ ∧ _) ∧ _) ↔ _ ∧ _ ∧ _ ∧ _
    tauto
  rw [changeCount,changeCount]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

theorem gen_conj (c : Bare Q L T w) {i : Q.B} (hi : i ∈ L) :
    w * Q.cs.simple i * w⁻¹ = Q.cs.simple (c.e i) := by
  let j := c.e i
  rcases c.basis i hi with h | h
  · have he : grp Q w (simpleRoot i) = grp Q 1 (simpleRoot j) := by simpa [grp,j] using h
    simpa using F16.Glue.conj_eq_of_root_eq Q.cs he
  · have hj : grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
      rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_self]
      simp only [mul_one,two_smul]
      abel
    have he : grp Q w (simpleRoot i) = grp Q (Q.cs.simple j) (simpleRoot j) := h.trans hj.symm
    simpa [j] using F16.Glue.conj_eq_of_root_eq Q.cs he

theorem par_move (c : Bare Q L T w) {v : Q.G} (hv : v ∈ parabolic Q.cs ↑L) :
    w*v*w⁻¹ ∈ parabolic Q.cs ↑T := by
  let H := (parabolic Q.cs (T : Set Q.B)).comap (MulAut.conj w).toMonoidHom
  change v ∈ H
  change v ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hv
  induction hv using Subgroup.closure_induction with
  | mem _ ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    change w*Q.cs.simple i*w⁻¹ ∈ parabolic Q.cs ↑T
    rw [gen_conj c hi]
    exact Subgroup.subset_closure ⟨_,(c.sets i).1 hi,rfl⟩
  | one => exact H.one_mem
  | mul x y _ _ hx hy => exact H.mul_mem hx hy
  | inv x _ hx => exact H.inv_mem hx

theorem nstar_eq (c : Chart Q F L T w) (u : Q.G) :
    NstarL Q F L u = NstarL Q F T (w*u*w⁻¹) := by
  unfold NstarL
  apply congrArg sSup
  ext n
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨w*g*w⁻¹,par_move c.toBare hg,?_⟩
    rw [count_eq c (g*u*g⁻¹)]
    congr 1 <;> group
  · rintro ⟨g,hg,rfl⟩
    refine ⟨w⁻¹*g*w,by simpa using par_move c.toBare.rev hg,?_⟩
    rw [count_eq c]
    congr 1 <;> group

theorem rho_eq (c : Chart Q F L T w) (u : Q.G) : rhoL Q F L u = rhoL Q F T (w*u*w⁻¹) := by
  classical
  unfold rhoL
  rw [nstar_eq c]
  congr 1
  apply Finset.card_bij (fun i _ => c.e i)
  · intro i hi
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,c.colours,← c.sets] using hi
  · intro i hi j hj h
    exact c.e.injective h
  · intro j hj
    obtain ⟨i,rfl⟩ := c.e.surjective j
    refine ⟨i,?_,rfl⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,c.colours,← c.sets] using hj

noncomputable def extend {M : Finset Q.B} (p : M ≃ M) (i : Q.B) : Q.B :=
  if h : i ∈ M then (p ⟨i,h⟩).val else i

theorem extend_in {M : Finset Q.B} (p : M ≃ M) {i : Q.B} (hi : i ∈ M) :
    extend p i = (p ⟨i,hi⟩).val := dif_pos hi

theorem extend_out {M : Finset Q.B} (p : M ≃ M) {i : Q.B} (hi : i ∉ M) :
    extend p i = i := dif_neg hi

theorem extend_leftInv {M : Finset Q.B} (p : M ≃ M) : Function.LeftInverse (extend p.symm) (extend p) := by
  intro i
  by_cases hi : i ∈ M
  · rw [extend_in p hi,extend_in p.symm (p ⟨i,hi⟩).property]
    simp
  · rw [extend_out p hi,extend_out p.symm hi]

noncomputable def extended {M : Finset Q.B} (p : M ≃ M) : Equiv.Perm Q.B where
  toFun := extend p
  invFun := extend p.symm
  left_inv := extend_leftInv p
  right_inv := extend_leftInv p.symm

theorem longest_mem_par (Q : CoxFactor) (M : Finset Q.B) :
    F16.longest Q.cs (M : Set Q.B) ∈ parabolic Q.cs ↑M := by
  classical
  let P := parabolic Q.cs (M : Set Q.B)
  letI : Fintype Q.G := Fintype.ofFinite _
  let E := Finset.univ.filter (· ∈ P)
  have hE (g : Q.G) : g ∈ E ↔ g ∈ P := by simp [E]
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image E Q.cs.length ⟨1,(hE 1).2 P.one_mem⟩
  have H : ∃ g : Q.G, g ∈ P ∧ ∀ i ∈ (M : Set Q.B), Q.cs.length (g*Q.cs.simple i) < Q.cs.length g := by
    refine ⟨g,(hE _).1 hg,fun i hi => ?_⟩
    have hsimple : Q.cs.simple i ∈ P := Subgroup.subset_closure ⟨i,hi,rfl⟩
    have hh := hm _ ((hE _).2 (P.mul_mem ((hE _).1 hg) hsimple))
    rcases Q.cs.length_mul_simple g i with he | he <;> omega
  exact (Classical.epsilon_spec H).1

theorem par_fixes (Q : CoxFactor) (M : Finset Q.B) (x : V Q)
    (hs : ∀ i ∈ M, grp Q (Q.cs.simple i) x = x) {g : Q.G} (hg : g ∈ parabolic Q.cs ↑M) :
    grp Q g x = x := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑M : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha => obtain ⟨i,hi,rfl⟩ := ha; exact hs i hi
  | one => simp [grp]
  | mul a b _ _ ia ib => rw [mul_act,ib,ia]
  | inv a _ ia =>
    calc
      grp Q a⁻¹ x = grp Q a⁻¹ (grp Q a x) := congrArg (grp Q a⁻¹) ia.symm
      _ = x := inv_act _

noncomputable def bare_move (m : MoveData Q L T) :
    Bare Q L T (F16.longest Q.cs ↑m.M) := by
  classical
  let p := extended m.perm
  have pin {i : Q.B} (hi : i ∈ m.M) : p i = (m.perm ⟨i,hi⟩).val := extend_in _ hi
  have pout {i : Q.B} (hi : i ∉ m.M) : p i = i := extend_out _ hi
  have pt : p m.s = m.t := (pin m.hsin).trans m.target
  have carrier (i : Q.B) : i ∈ insert m.s L ↔ p i ∈ insert m.t T := by
    rw [← m.carrier]
    by_cases hi : i ∈ m.M
    · exact iff_of_true (m.inside hi) (m.inside (by rw [pin hi]; exact (m.perm ⟨i,hi⟩).property))
    · rw [pout hi]
  refine ⟨p,?_,?_⟩
  · intro i
    have hh := carrier i
    simp only [Finset.mem_insert] at hh
    have he : i = m.s ↔ p i = m.t := by rw [← pt,p.injective.eq_iff]
    by_cases hi : i = m.s
    · subst i
      simp [pt,m.hs,m.ht]
    · simpa [hi,show p i ≠ m.t from fun h => hi (he.2 h)] using hh
  · intro i hi
    by_cases him : i ∈ m.M
    · exact Or.inr ((pin him).symm ▸ m.opp ⟨i,him⟩)
    · apply Or.inl
      rw [pout him]
      apply par_fixes Q m.M _ _ (longest_mem_par Q m.M)
      intro j hj
      change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
      rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_simpleRoot,m.orth j hj i hi him]
      norm_num [Real.cos_pi_div_two]

noncomputable def chart_move (m : MoveData Q L T) (hcol : SameColour Q m) :
    Chart Q F L T (F16.longest Q.cs ↑m.M) where
  toBare := bare_move m
  colours i := by
    change InJ Q F (extend m.perm i) ↔ InJ Q F i
    by_cases hi : i ∈ m.M
    · unfold InJ
      rw [extend_in m.perm hi,hcol ⟨i,hi⟩]
    · rw [extend_out m.perm hi]

end SignedMove

theorem move_para {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T) :
    parabolic Q.cs (T : Set Q.B) =
      (parabolic Q.cs (L : Set Q.B)).map (MulAut.conj (F16.longest Q.cs ↑m.M)).toMonoidHom := by
  classical
  let w := F16.longest Q.cs (m.M : Set Q.B)
  let c := SignedMove.bare_move m
  ext x
  constructor
  · intro hx
    refine ⟨w⁻¹*x*w,by simpa [w] using SignedMove.par_move c.rev hx,?_⟩
    change w*(w⁻¹*x*w)*w⁻¹ = x
    group
  · rintro ⟨t,ht,rfl⟩
    exact SignedMove.par_move c ht

theorem movePreserving : MovePreserving := by
  intro Q F L T u m _ hcol
  exact SignedMove.rho_eq (SignedMove.chart_move m hcol) u

open Classical

theorem swapOrbit (Q : CoxFactor) (S : Finset Q.B)
    (a : Q.B →₀ ℝ) (ha : a ∈ positiveRoots Q.cs) (hs : ∀ i, i ∉ S → a i = 0) :
    ∃ g ∈ parabolic Q.cs ↑S, ∃ i ∈ S, grp Q g (simpleRoot i) = a := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  let P := parabolic Q.cs ↑S
  let b (g : Q.G) := grp Q g a
  let E := Finset.univ.filter (fun g : Q.G =>
    g ∈ P ∧ b g ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → b g i = 0)
  have mem (g : Q.G) : g ∈ E ↔ g ∈ P ∧ b g ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → b g i = 0 := by
    simp [E]
  have h1 : (1 : Q.G) ∈ E := (mem _).2 ⟨P.one_mem, by simpa [b,grp] using ha, by simpa [b,grp] using hs⟩
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image E (fun g => ∑ i, b g i) ⟨1,h1⟩
  obtain ⟨hwP,hp,hsub⟩ := (mem _).1 hw
  have hpos := F8.geometricForm_pos Q.cs (b w) (F16.Glue.root_ne_zero Q.cs hp.1)
  rw [F8.CH.form_eq_sum] at hpos
  obtain ⟨i,hi,hform⟩ : ∃ i ∈ S, 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (b w) := by
    by_contra! h
    apply (not_lt_of_ge (Finset.sum_nonpos fun j _ => ?_)) hpos
    by_cases hjs : j ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hp.2 j) (h j hjs)
    · rw [hsub j hjs,zero_mul]
  by_cases he : b w = simpleRoot i
  · refine ⟨w⁻¹,P.inv_mem hwP,i,hi,?_⟩
    rw [← he]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs w a
  have ht : F8.TitsFacts Q.cs :=
    ⟨fun g j h => F8.nonneg_of_length_lt Q.cs g j h,
      fun g j h => F8.nonpos_of_length_gt Q.cs g j h,F8.root_nonneg_or_nonpos Q.cs⟩
  let w' := Q.cs.simple i * w
  have hstep : b w' = grp Q (Q.cs.simple i) (b w) := F16.Glue.geometricRepresentation_mul_apply _ _ _ _
  let c := 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (b w)
  have hb' : b w' = b w - c • simpleRoot i := hstep.trans (F16.Glue.geometricRepresentation_simple_apply _ _ _)
  have hsimple : Q.cs.simple i ∈ P := Subgroup.subset_closure ⟨i,hi,rfl⟩
  have hw' : w' ∈ E := (mem _).2 ⟨P.mul_mem hsimple hwP,
    hstep ▸ (F8.Inv.simple_apply_mem_positiveRoots Q.cs ht i hp he).1, by
      intro k hk
      have hki : i ≠ k := fun heq => hk (heq ▸ hi)
      simp [hb',Finsupp.sub_apply,Finsupp.smul_apply,simpleRoot,hki,hsub k hk]⟩
  have hh := hmin w' hw'
  change (∑ k, b w k) ≤ ∑ k, (b w' k) at hh
  simp only [hb',Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
    simpleRoot,Finsupp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hh
  dsimp only [c] at hh
  linarith

theorem swapMax (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (v : Q.G) :
    ∃ g ∈ parabolic Q.cs ↑S, NL Q F S (g * v * g⁻¹) = NstarL Q F S v ∧
      ∀ h ∈ parabolic Q.cs ↑S, NL Q F S (h * v * h⁻¹) ≤ NstarL Q F S v := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  let P := parabolic Q.cs ↑S
  let f (g : Q.G) := NL Q F S (g * v * g⁻¹)
  let E : Finset Q.G := Finset.univ.filter (· ∈ P)
  have hE (g : Q.G) : g ∈ E ↔ g ∈ P := by simp [E]
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image E f ⟨1,(hE 1).2 P.one_mem⟩
  let T : Set ℕ := {k | ∃ g ∈ P, f g = k}
  have hmem : f g ∈ T := ⟨g,(hE g).1 hg,rfl⟩
  have hub : ∀ k ∈ T, k ≤ f g := by
    rintro k ⟨w,hw,rfl⟩
    exact hm w ((hE w).2 hw)
  have he : sSup T = f g :=
    le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)
  refine ⟨g,(hE g).1 hg,he.symm,?_⟩
  intro h hh
  change f h ≤ sSup T
  rw [he]
  exact hm h ((hE h).2 hh)

def swapSupported (Q : CoxFactor) (S : Finset Q.B) (x : Q.B →₀ ℝ) : Prop :=
  ∀ i, i ∉ S → x i = 0

def swapAgree (Q : CoxFactor) (S : Finset Q.B) (g k : Q.G) : Prop :=
  ∀ x, swapSupported Q S x → grp Q g x = grp Q k x

def swapOrth (Q : CoxFactor) (A B : Finset Q.B) : Prop :=
  ∀ i ∈ A, ∀ j ∈ B, Q.M i j = 2

theorem swapOrth_symm {Q : CoxFactor} {A B : Finset Q.B} (h : swapOrth Q A B) :
    swapOrth Q B A := fun j hj i hi => (Q.M.symmetric j i).trans (h i hi j hj)

theorem swapVecMul (Q : CoxFactor) (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a*b) x = grp Q a (grp Q b x) := F16.Glue.geometricRepresentation_mul_apply _ _ _ _

theorem swapSimple (Q : CoxFactor) (S : Finset Q.B) (i : Q.B) (hi : i ∈ S) :
    Q.cs.simple i ∈ parabolic Q.cs ↑S := Subgroup.subset_closure ⟨i,hi,rfl⟩

theorem swapMono (Q : CoxFactor) {A B : Finset Q.B} (h : A ⊆ B) :
    parabolic Q.cs ↑A ≤ parabolic Q.cs ↑B :=
  Subgroup.closure_mono (Set.image_mono h)

theorem swapForm (Q : CoxFactor) {A B : Finset Q.B} (h : swapOrth Q A B)
    {x : Q.B →₀ ℝ} (hx : swapSupported Q A x) (j : Q.B) (hj : j ∈ B) :
    F16.CoxeterMatrix.geometricForm Q.M x (simpleRoot j) = 0 := by
  change F8.CoxeterMatrix.geometricForm Q.M x (simpleRoot j) = 0
  rw [F8.CH.form_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ A
  · change x i * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) = 0
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h i hi j hj]
    norm_num [Real.cos_pi_div_two]
  · rw [hx i hi,zero_mul]

theorem swapFix (Q : CoxFactor) {A B : Finset Q.B} (h : swapOrth Q A B)
    {g : Q.G} (hg : g ∈ parabolic Q.cs ↑B) {x : Q.B →₀ ℝ} (hx : swapSupported Q A x) :
    grp Q g x = x := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑B : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨j,hj,rfl⟩ := ha
    have hz := (F16.Glue.geometricForm_comm (simpleRoot j) x).trans (swapForm Q h hx j hj)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,hz]
    simp
  | one => simp [grp]
  | mul a b _ _ ha hb => rw [swapVecMul,hb,ha]
  | inv a _ ha =>
    calc grp Q a⁻¹ x = grp Q a⁻¹ (grp Q a x) := congrArg _ ha.symm
         _ = x := F16.Glue.geometricRepresentation_inv_apply_apply _ _ _

theorem swapPres (Q : CoxFactor) {A : Finset Q.B} {g : Q.G} (hg : g ∈ parabolic Q.cs ↑A) :
    ∀ x, swapSupported Q A x → swapSupported Q A (grp Q g x) := by
  let P (a : Q.G) := ∀ x, swapSupported Q A x → swapSupported Q A (grp Q a x)
  have pres {a : Q.G} (ha : a ∈ parabolic Q.cs ↑A) : P a ∧ P a⁻¹ := by
    change a ∈ Subgroup.closure (Q.cs.simple '' (↑A : Set Q.B)) at ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨j,hj,rfl⟩ := ha
      have hs : P (Q.cs.simple j) := by
        intro x hx i hi
        change (F16.CoxeterSystem.geometricRepresentation Q.cs _ x) i = _
        rw [F16.Glue.geometricRepresentation_simple_apply]
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        simp [Finsupp.sub_apply,Finsupp.smul_apply,simpleRoot,hne,hx i hi]
      simpa using And.intro hs hs
    | one =>
      have h1 : P 1 := by intro x hx; simpa [grp] using hx
      simpa using And.intro h1 h1
    | mul a b _ _ ha hb =>
      constructor
      · intro x hx; rw [swapVecMul]; exact ha.1 _ (hb.1 _ hx)
      · intro x hx; rw [mul_inv_rev,swapVecMul]; exact hb.2 _ (ha.2 _ hx)
    | inv a _ ha => simpa using And.intro ha.2 ha.1
  exact (pres hg).1

theorem swapAgree_mul (Q : CoxFactor) {A : Finset Q.B} {g h p q : Q.G}
    (h₁ : swapAgree Q A g p) (h₂ : swapAgree Q A h q) (hq : q ∈ parabolic Q.cs ↑A) :
    swapAgree Q A (g*h) (p*q) := by
  intro x hx
  rw [swapVecMul,swapVecMul,h₂ _ hx,h₁ _ (swapPres Q hq _ hx)]

theorem swapProject (Q : CoxFactor) {A B : Finset Q.B} (ho : swapOrth Q A B)
    {g : Q.G} (hg : g ∈ parabolic Q.cs ↑(A∪B)) :
    ∃ a ∈ parabolic Q.cs ↑A, swapAgree Q A g a ∧ swapAgree Q A g⁻¹ a⁻¹ := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑(A∪B : Finset Q.B) : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i,hi,rfl⟩ := hg
    rcases Finset.mem_union.mp hi with h|h
    · exact ⟨_,swapSimple Q A i h,fun _ _ => rfl,fun _ _ => rfl⟩
    · have hi' := swapSimple Q B i h
      refine ⟨1,(parabolic Q.cs ↑A).one_mem,?_,?_⟩
      · intro x hx; simpa [grp] using swapFix Q ho hi' hx
      · intro x hx; simpa [grp] using swapFix Q ho ((parabolic Q.cs ↑B).inv_mem hi') hx
  | one => exact ⟨1,(parabolic Q.cs ↑A).one_mem,fun _ _ => rfl,fun _ _ => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨a,ha,ha₁,ha₂⟩ := hg
    obtain ⟨b,hb,hb₁,hb₂⟩ := hh
    refine ⟨a*b,(parabolic Q.cs ↑A).mul_mem ha hb,swapAgree_mul Q ha₁ hb₁ hb,?_⟩
    rw [mul_inv_rev,mul_inv_rev]
    exact swapAgree_mul Q hb₂ ha₂ ((parabolic Q.cs ↑A).inv_mem ha)
  | inv g _ hg =>
    obtain ⟨a,ha,ha₁,ha₂⟩ := hg
    exact ⟨a⁻¹,(parabolic Q.cs ↑A).inv_mem ha,ha₂,by simpa using ha₁⟩

theorem swapRootSide (Q : CoxFactor) {A B : Finset Q.B} (h : swapOrth Q A B)
    {x} (hp : x ∈ positiveRoots Q.cs) (hx : swapSupported Q (A∪B) x) :
    swapSupported Q A x ∨ swapSupported Q B x := by
  obtain ⟨g,hg,i,hi,rfl⟩ := swapOrbit Q _ _ hp hx
  have side {S T : Finset Q.B} (ho : swapOrth Q S T) (hmem : g ∈ parabolic Q.cs ↑(S∪T))
      (hi : i ∈ S) : swapSupported Q S (grp Q g (simpleRoot i)) := by
    have hs : swapSupported Q S (simpleRoot i) := by
      intro j hj
      simp [simpleRoot,show i ≠ j from fun e => hj (e ▸ hi)]
    obtain ⟨a,ha,he,_⟩ := swapProject Q ho hmem
    rw [he _ hs]; exact swapPres Q ha _ hs
  rcases Finset.mem_union.mp hi with h₁|h₂
  · exact Or.inl (side h hg h₁)
  · exact Or.inr (side (swapOrth_symm h) (by simpa [Finset.union_comm] using hg) h₂)

def swapRootSet (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (g : Q.G) :
    Set (Q.B →₀ ℝ) := {x | x ∈ PhiKL Q F S ∧ grp Q g (partJ Q F x) = -partJ Q F x}

theorem swapRootSetFinite (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (g : Q.G) :
    (swapRootSet Q F S g).Finite := by
  apply (Set.finite_range (fun p : Q.G × Q.B => grp Q p.1 (simpleRoot p.2))).subset
  intro a ha
  obtain ⟨w,i,he⟩ := ha.1.1.1
  exact ⟨⟨w,i⟩,he⟩

theorem swapLocalCount (Q : CoxFactor) (F : F16.Refl) {S : Finset Q.B} {g k : Q.G}
    (h : swapAgree Q S g k) : NL Q F S g = NL Q F S k := by
  suffices he : swapRootSet Q F S g = swapRootSet Q F S k from congrArg Set.ncard he
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr_right
  intro hx
  have hs : swapSupported Q S (partJ Q F x) := by
    intro i hi
    classical
    simp [partJ,Finsupp.filter_apply,hx.2.1 i hi]
  rw [h _ hs]

theorem swapCountUnion (Q : CoxFactor) (F : F16.Refl) {A B : Finset Q.B}
    (ho : swapOrth Q A B) (hd : Disjoint A B) (g : Q.G) :
    NL Q F (A∪B) g = NL Q F A g + NL Q F B g := by
  have incl {S T : Finset Q.B} (h : swapOrth Q S T) :
      swapRootSet Q F S g ⊆ swapRootSet Q F (S∪T) g := by
    rintro x ⟨⟨hp,hs,he⟩,hx⟩
    refine ⟨⟨hp,fun i hi => hs i (fun h => hi (Finset.mem_union_left _ h)),?_⟩,hx⟩
    intro i hi hj
    rcases Finset.mem_union.mp hi with hi|hi
    · exact he i hi hj
    · exact swapForm Q h hs i hi
  have dis : Disjoint (swapRootSet Q F A g) (swapRootSet Q F B g) := by
    apply Set.disjoint_left.mpr
    intro x ha hb
    apply F16.Glue.root_ne_zero Q.cs ha.1.1.1
    ext i
    by_cases hi : i ∈ A
    · exact hb.1.2.1 i (Finset.disjoint_left.mp hd hi)
    · exact ha.1.2.1 i hi
  have he : swapRootSet Q F (A∪B) g = swapRootSet Q F A g ∪ swapRootSet Q F B g := by
    ext x
    constructor
    · rintro ⟨⟨hp,hs,horth⟩,hx⟩
      rcases swapRootSide Q ho hp hs with h|h
      · exact Or.inl ⟨⟨hp,h,fun i hi => horth i (Finset.mem_union_left _ hi)⟩,hx⟩
      · exact Or.inr ⟨⟨hp,h,fun i hi => horth i (Finset.mem_union_right _ hi)⟩,hx⟩
    · rintro (h|h)
      · exact incl ho h
      · simpa [Finset.union_comm] using incl (swapOrth_symm ho) h
  change (swapRootSet Q F (A∪B) g).ncard = _ + _
  rw [he,Set.ncard_union_eq dis (swapRootSetFinite Q F A g) (swapRootSetFinite Q F B g)]
  rfl

theorem swapConjAgree (Q : CoxFactor) {A : Finset Q.B} {g u p v : Q.G}
    (hg : swapAgree Q A g p) (hu : swapAgree Q A u v) (hi : swapAgree Q A g⁻¹ p⁻¹)
    (hp : p ∈ parabolic Q.cs ↑A) (hv : v ∈ parabolic Q.cs ↑A) :
    swapAgree Q A (g*u*g⁻¹) (p*v*p⁻¹) :=
  swapAgree_mul Q (swapAgree_mul Q hg hu hv) hi ((parabolic Q.cs ↑A).inv_mem hp)

theorem swapProductAgree (Q : CoxFactor) {A B : Finset Q.B} (ho : swapOrth Q A B)
    {p q : Q.G} (hp : p ∈ parabolic Q.cs ↑A) (hq : q ∈ parabolic Q.cs ↑B) :
    (swapAgree Q A (p*q) p ∧ swapAgree Q A (p*q)⁻¹ p⁻¹) ∧
    (swapAgree Q B (p*q) q ∧ swapAgree Q B (p*q)⁻¹ q⁻¹) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x hx; rw [swapVecMul,swapFix Q ho hq hx]
  · intro x hx
    rw [mul_inv_rev,swapVecMul,swapFix Q ho ((parabolic Q.cs ↑B).inv_mem hq)
      (swapPres Q ((parabolic Q.cs ↑A).inv_mem hp) _ hx)]
  · intro x hx
    rw [swapVecMul,swapFix Q (swapOrth_symm ho) hp (swapPres Q hq _ hx)]
  · intro x hx
    rw [mul_inv_rev,swapVecMul,swapFix Q (swapOrth_symm ho) ((parabolic Q.cs ↑A).inv_mem hp) hx]

theorem swapNstarAgree (Q : CoxFactor) (F : F16.Refl) {A : Finset Q.B} {u v : Q.G}
    (hv : v ∈ parabolic Q.cs ↑A) (he : swapAgree Q A u v) :
    NstarL Q F A u = NstarL Q F A v := by
  have h (g : Q.G) (hg : g ∈ parabolic Q.cs ↑A) :
      NL Q F A (g*u*g⁻¹) = NL Q F A (g*v*g⁻¹) :=
    swapLocalCount Q F (swapConjAgree Q (fun _ _ => rfl) he (fun _ _ => rfl) hg hv)
  obtain ⟨p,hp,ep,up⟩ := swapMax Q F A u
  obtain ⟨q,hq,eqn,uq⟩ := swapMax Q F A v
  apply le_antisymm
  · rw [← ep,h p hp]; exact uq p hp
  · rw [← eqn,← h q hq]; exact up q hq

theorem swapMaxUnion (Q : CoxFactor) (F : F16.Refl) {A B : Finset Q.B}
    (ho : swapOrth Q A B) (hd : Disjoint A B) {u : Q.G} (hu : u ∈ parabolic Q.cs ↑(A∪B)) :
    NstarL Q F (A∪B) u = NstarL Q F A u + NstarL Q F B u := by
  obtain ⟨a,ha,ea,_⟩ := swapProject Q ho hu
  have hu' : u ∈ parabolic Q.cs ↑(B∪A) := by simpa [Finset.union_comm] using hu
  obtain ⟨b,hb,eb,_⟩ := swapProject Q (swapOrth_symm ho) hu'
  rw [swapNstarAgree Q F ha ea,swapNstarAgree Q F hb eb]
  obtain ⟨p,hp,ep,up⟩ := swapMax Q F A a
  obtain ⟨q,hq,eqn,uq⟩ := swapMax Q F B b
  obtain ⟨z,hz,ez,uz⟩ := swapMax Q F (A∪B) u
  apply le_antisymm
  · obtain ⟨v,hv,ev,iv⟩ := swapProject Q ho hz
    have hz' : z ∈ parabolic Q.cs ↑(B∪A) := by simpa [Finset.union_comm] using hz
    obtain ⟨w,hw,ew,iw⟩ := swapProject Q (swapOrth_symm ho) hz'
    rw [← ez,swapCountUnion Q F ho hd,
      swapLocalCount Q F (swapConjAgree Q ev ea iv hv ha),
      swapLocalCount Q F (swapConjAgree Q ew eb iw hw hb)]
    exact Nat.add_le_add (up _ hv) (uq _ hw)
  · have hh := swapProductAgree Q ho hp hq
    have hmem : p*q ∈ parabolic Q.cs ↑(A∪B) := (parabolic Q.cs _).mul_mem
      (swapMono Q Finset.subset_union_left hp) (swapMono Q Finset.subset_union_right hq)
    have high := uz (p*q) hmem
    rw [swapCountUnion Q F ho hd,
      swapLocalCount Q F (swapConjAgree Q hh.1.1 ea hh.1.2 hp ha),
      swapLocalCount Q F (swapConjAgree Q hh.2.1 eb hh.2.2 hq hb),ep,eqn] at high
    exact high

theorem swapEllipticNF (Q : CoxFactor) {A S : Finset Q.B} (h : A ⊆ S)
    {u a : Q.G} (hn : IsNF Q S u 1) (he : swapAgree Q A u a) :
    ∀ x, swapSupported Q A x → grp Q a x = x → x = 0 := by
  intro x hx hf
  have hpx : pLin Q u 1 x = x := by
    change grp Q u (Finsupp.mapDomain id x) = x
    rw [Finsupp.mapDomain_id,he _ hx,hf]
  have all := ((hn.2.2 x).1 hpx).1
  by_contra hnz
  have hp := F8.geometricForm_pos Q.cs x hnz
  apply (ne_of_gt hp)
  rw [F8.CH.form_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ A
  · have hz := all i (h hi)
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ x = x at hz
    rw [F16.Glue.geometricRepresentation_simple_apply] at hz
    have hc := congrArg (fun v : Q.B →₀ ℝ => v i) hz
    simp [simpleRoot] at hc
    have hz' : F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0 := hc
    change x i * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0
    rw [hz',mul_zero]
  · rw [hx i hi,zero_mul]

theorem swapNstar_empty (Q : CoxFactor) (F : F16.Refl) {S : Finset Q.B} (u : Q.G)
    (he : PhiKL Q F S = ∅) : NstarL Q F S u = 0 := by
  obtain ⟨g,_,hg,_⟩ := swapMax Q F S u
  rw [← hg]
  simp [NL,he]

theorem swapNstar_one (Q : CoxFactor) (F : F16.Refl) {S : Finset Q.B} {u : Q.G}
    {x : Q.B →₀ ℝ} (he : PhiKL Q F S = {x})
    (hw : ∃ g ∈ parabolic Q.cs ↑S, grp Q (g*u*g⁻¹) (partJ Q F x) = -partJ Q F x) :
    NstarL Q F S u = 1 := by
  obtain ⟨g,hg,eqn,ub⟩ := swapMax Q F S u
  have count (a : Q.G) : NL Q F S a = if grp Q a (partJ Q F x) = -partJ Q F x then 1 else 0 := by
    classical
    by_cases ha : grp Q a (partJ Q F x) = -partJ Q F x
    · rw [if_pos ha]
      have hs : swapRootSet Q F S a = {x} := by
        ext z
        simp only [swapRootSet,he,Set.mem_setOf_eq,Set.mem_singleton_iff,and_iff_left_iff_imp]
        rintro rfl; exact ha
      change (swapRootSet Q F S a).ncard = 1
      simp [hs]
    · rw [if_neg ha]
      have hs : swapRootSet Q F S a = ∅ := by
        ext z
        simp only [swapRootSet,he,Set.mem_setOf_eq,Set.mem_singleton_iff,Set.mem_empty_iff_false,
          iff_false,not_and]
        rintro rfl; exact ha
      change (swapRootSet Q F S a).ncard = 0
      simp [hs]
  obtain ⟨p,hp,h₁⟩ := hw
  have h₂ := ub p hp
  rw [count,if_pos h₁] at h₂
  rw [count] at eqn
  split at eqn <;> omega

theorem swapSingletonGroup (Q : CoxFactor) {j : Q.B} {g : Q.G}
    (hg : g ∈ parabolic Q.cs ({j} : Finset Q.B)) : g = 1 ∨ g = Q.cs.simple j := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑({j} : Finset Q.B) : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,hi,rfl⟩ := ha
    exact Or.inr (congrArg _ (Finset.mem_singleton.mp hi))
  | one => exact Or.inl rfl
  | inv _ _ h => rcases h with rfl|rfl <;> simp
  | mul a b _ _ ha hb => rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp

theorem swapSimpleNeg (Q : CoxFactor) (j : Q.B) :
    grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_self]
  module

theorem swapSingletonRoot (Q : CoxFactor) (j : Q.B) {x : Q.B →₀ ℝ}
    (hp : x ∈ positiveRoots Q.cs) (hs : swapSupported Q {j} x) : x = simpleRoot j := by
  obtain ⟨g,hg,i,hi,rfl⟩ := swapOrbit Q {j} x hp hs
  obtain rfl := Finset.mem_singleton.mp hi
  rcases swapSingletonGroup Q hg with rfl|rfl
  · simp [grp]
  · rw [swapSimpleNeg] at hp
    have h := hp.2 i
    norm_num [simpleRoot] at h

theorem swapSingleton (Q : CoxFactor) (F : F16.Refl) (j : Q.B) {u : Q.G}
    (hu : u ∈ parabolic Q.cs ({j} : Finset Q.B))
    (hell : ∀ x, swapSupported Q {j} x → grp Q u x = x → x = 0) :
    NstarL Q F {j} u = (if InJ Q F j then 1 else 0) := by
  classical
  have hs : swapSupported Q {j} (simpleRoot j) := by
    intro i hi
    have hji : j ≠ i := fun e => hi (e ▸ Finset.mem_singleton_self _)
    simp [simpleRoot,hji]
  have hsimple := F8.Inv.simpleRoot_mem_positiveRoots Q.cs j
  have he := (swapSingletonGroup Q hu).resolve_left (by
    rintro rfl
    exact F16.Glue.root_ne_zero Q.cs hsimple.1 (hell _ hs (by simp [grp])))
  by_cases hj : InJ Q F j
  · rw [if_pos hj]
    apply swapNstar_one Q F (x := simpleRoot j)
    · ext x
      constructor
      · intro hx
        exact swapSingletonRoot Q j hx.1 hx.2.1
      · rintro rfl
        exact ⟨hsimple,hs,by
          intro k hk hn; obtain rfl := Finset.mem_singleton.mp hk; exact (hn hj).elim⟩
    · refine ⟨1,(parabolic Q.cs _).one_mem,?_⟩
      have hpart : partJ Q F (simpleRoot j) = simpleRoot j := by
        ext i
        by_cases hi : i=j
        · subst i; simp [partJ,Finsupp.filter_apply,hj]
        · simp [partJ,Finsupp.filter_apply,simpleRoot,Ne.symm hi]
      simpa [hpart,he] using swapSimpleNeg Q j
  · rw [if_neg hj]
    apply swapNstar_empty Q F
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := hx.2.2 j (Finset.mem_singleton_self _) hj
    rw [swapSingletonRoot Q j hx.1 hx.2.1,F16.Glue.geometricForm_simpleRoot_self] at h
    norm_num at h

def EvenAPath (Q : CoxFactor) (M : Finset Q.B) : Prop :=
  ∃ r : ℕ, ∃ e : Fin (2*r) ≃ M, ∀ i j, Q.M (e i).val (e j).val =
    (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)

def SwapDiagramCases : Prop :=
  ∀ (Q : CoxFactor) (L T : Finset Q.B) (m : MoveData Q L T), ¬ SameColour Q m →
    EvenAPath Q m.M ∨ m.M.card = 2

noncomputable def oddSegmentRoot {Q : CoxFactor} {M : Finset Q.B} {r : ℕ}
    (e : Fin (2*r) ≃ M) (k : Fin (2*r)) : Q.B →₀ ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2*r) => if Odd k.val then i < k else k < i),
    simpleRoot (e i).val

open Classical in
def PathPunctureRoots : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (M : Finset Q.B) (r : ℕ) (e : Fin (2*r) ≃ M),
    (∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)) →
    ∀ k, PhiKL Q F (M.erase (e k).val) =
      (if InJ Q F (e k).val then ∅ else {oddSegmentRoot e k})

def PathEllipticCycle : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (M : Finset Q.B) (r : ℕ) (e : Fin (2*r) ≃ M),
    (∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)) →
    ∀ k, ¬ InJ Q F (e k).val → ∀ u ∈ parabolic Q.cs (M.erase (e k).val : Finset Q.B),
    (∀ x : Q.B →₀ ℝ, (∀ i, i ∉ M.erase (e k).val → x i = 0) → grp Q u x = x → x = 0) →
    ∃ g ∈ parabolic Q.cs (M.erase (e k).val : Finset Q.B),
      grp Q (g*u*g⁻¹) (partJ Q F (oddSegmentRoot e k)) = -partJ Q F (oddSegmentRoot e k)

theorem swapPathLocal (hR : PathPunctureRoots) (hC : PathEllipticCycle)
    (Q : CoxFactor) (F : F16.Refl) (M : Finset Q.B) (hp : EvenAPath Q M)
    (s : Q.B) (hs : s ∈ M) (u : Q.G) (hu : u ∈ parabolic Q.cs (M.erase s : Finset Q.B))
    (hell : ∀ x, swapSupported Q (M.erase s) x → grp Q u x = x → x = 0) :
    (if InJ Q F s then 1 else 0) + NstarL Q F (M.erase s) u = 1 := by
  classical
  obtain ⟨r,e,hm⟩ := hp
  let k := e.symm ⟨s,hs⟩
  have he : (e k).val = s := congrArg Subtype.val (e.apply_symm_apply ⟨s,hs⟩)
  have hr := hR Q F M r e hm k
  rw [he] at hr
  by_cases h : InJ Q F s
  · rw [if_pos h] at hr; rw [if_pos h,swapNstar_empty Q F u hr]
  · rw [if_neg h] at hr
    have hc := hC Q F M r e hm k
    rw [he] at hc
    rw [if_neg h,swapNstar_one Q F hr (hc h u hu hell)]

theorem swapPairLocal {Q : CoxFactor} {L T : Finset Q.B} (F : F16.Refl) (m : MoveData Q L T)
    (hns : ¬ SameColour Q m) (hc : m.M.card = 2) (s : Q.B) (hs : s ∈ m.M)
    (u : Q.G) (hu : u ∈ parabolic Q.cs (m.M.erase s : Finset Q.B))
    (hell : ∀ x, swapSupported Q (m.M.erase s) x → grp Q u x = x → x = 0) :
    (if InJ Q F s then 1 else 0) + NstarL Q F (m.M.erase s) u = 1 := by
  classical
  have hcard : (m.M.erase s).card = 1 := by rw [Finset.card_erase_of_mem hs,hc]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hcard
  have hM : m.M = insert s {j} := by rw [← hj,Finset.insert_erase hs]
  have hne : Q.chi.colour s ≠ Q.chi.colour j := by
    intro heq
    have all (i : m.M) : Q.chi.colour i.val = Q.chi.colour s := by
      have hi : i.val ∈ insert s {j} := (Finset.ext_iff.mp hM i.val).mp i.property
      rcases Finset.mem_insert.mp hi with hi|hi
      · rw [hi]
      · rw [Finset.mem_singleton.mp hi,heq]
    exact hns (fun i => (all (m.perm i)).trans (all i).symm)
  rw [hj] at hu hell ⊢
  rw [swapSingleton Q F j hu hell]
  unfold InJ
  cases F <;> cases h₁ : Q.chi.colour s <;> cases h₂ : Q.chi.colour j <;> simp_all

theorem swapNodeCut (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (s : Q.B) (hs : s ∉ S) :
    (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ S)).card =
      (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ insert s S)).card +
        (if InJ Q F s then 1 else 0) := by
  classical
  let V := Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ insert s S)
  have hv : s ∉ V := by simp [V]
  by_cases h : InJ Q F s
  · have he : Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ S) = insert s V := by
      ext i
      by_cases hi : i=s
      · subst i; simp [h,hs]
      · simp [V,hi]
    rw [he,Finset.card_insert_of_notMem hv,if_pos h]
  · have he : Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ S) = V := by
      ext i
      by_cases hi : i=s
      · subst i; simp [V,h]
      · simp [V,hi]
    rw [he,if_neg h,Nat.add_zero]

theorem moveSwapping_of_path (hD : SwapDiagramCases) (hR : PathPunctureRoots) (hC : PathEllipticCycle)
    (hnfMove : ∀ (Q : CoxFactor) (L T : Finset Q.B) (u : Q.G) (m : MoveData Q L T),
      IsNF Q L u 1 → let w := F16.longest Q.cs (m.M : Set Q.B); IsNF Q T (w*u*w⁻¹) 1)
    (hlong : ∀ (Q : CoxFactor) (M : Finset Q.B), F16.longest Q.cs (M : Set Q.B) ∈ parabolic Q.cs ↑M) :
    MoveSwapping := by
  classical
  intro Q F L T u m hn hns
  let M := m.M
  let O := L \ M
  let w := F16.longest Q.cs (M : Set Q.B)
  let v := w*u*w⁻¹
  change rhoL Q F L u = rhoL Q F T v
  have hn' : IsNF Q T v 1 := hnfMove Q L T u m hn
  have hOM : swapOrth Q M O := fun i hi j hj =>
    m.orth i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have hK : T \ M = O := by
    ext i
    simp only [O,Finset.mem_sdiff]
    by_cases hi : i ∈ M
    · simp [hi]
    · have hs : i ≠ m.s := fun e => hi (e ▸ m.hsin)
      have ht : i ≠ m.t := fun e => hi (e ▸ m.htin)
      have he : i ∈ insert m.s L ↔ i ∈ insert m.t T := by rw [m.carrier]
      simpa [hs,ht,hi] using he.symm
  have decomp (S : Finset Q.B) (s : Q.B) (hs : s ∉ S) (hin : M ⊆ insert s S)
      (hO : S \ M = O) : M.erase s ∪ O = S := by
    rw [← hO]
    ext i
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff]
    constructor
    · rintro (⟨h,hi⟩|⟨hi,_⟩)
      · exact (Finset.mem_insert.mp (hin hi)).resolve_left h
      · exact hi
    · intro hi
      by_cases hm : i ∈ M
      · exact Or.inl ⟨fun e => hs (e ▸ hi),hm⟩
      · exact Or.inr ⟨hi,hm⟩
  have dL := decomp L m.s m.hs m.inside rfl
  have dT := decomp T m.t m.ht (m.carrier ▸ m.inside) hK
  have caseD := hD Q L T m hns
  have localRho (S : Finset Q.B) (s : Q.B) (hs : s ∉ S) (hsm : s ∈ M)
      (sd : M.erase s ∪ O = S) (x : Q.G) (nx : IsNF Q S x 1) :
      rhoL Q F S x =
        (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ insert s S)).card + 1 + NstarL Q F O x := by
    have ho : swapOrth Q (M.erase s) O :=
      fun i hi => hOM i (Finset.mem_erase.mp hi).2
    have dis : Disjoint (M.erase s) O := Finset.disjoint_left.mpr (by
      intro i hi hj
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_erase.mp hi).2)
    have hx : x ∈ parabolic Q.cs ↑(M.erase s ∪ O) := sd ▸ nx.2.1
    obtain ⟨a,ha,ea,_⟩ := swapProject Q ho hx
    have hel := swapEllipticNF Q (show M.erase s ⊆ S by rw [← sd]; exact Finset.subset_union_left) nx ea
    have hsum := swapMaxUnion Q F ho dis hx
    rw [sd,swapNstarAgree Q F ha ea] at hsum
    have hlocal : (if InJ Q F s then 1 else 0) + NstarL Q F (M.erase s) a = 1 := by
      rcases caseD with hp|hc
      · exact swapPathLocal hR hC Q F M hp s hsm a ha hel
      · exact swapPairLocal F m hns hc s hsm a ha hel
    unfold rhoL
    rw [swapNodeCut Q F S s hs,hsum]
    omega
  have hv := localRho T m.t m.ht m.htin dT v hn'
  have hu := localRho L m.s m.hs m.hsin dL u hn
  rw [hu,hv,m.carrier]
  congr 1
  have hu' : u ∈ parabolic Q.cs ↑(O ∪ M.erase m.s) := by rw [Finset.union_comm,dL]; exact hn.2.1
  have ho : swapOrth Q O (M.erase m.s) := fun i hi j hj =>
    swapOrth_symm hOM i hi j (Finset.mem_erase.mp hj).2
  obtain ⟨a,ha,ea,_⟩ := swapProject Q ho hu'
  have eav : swapAgree Q O v a := by
    intro x hx
    have hw := hlong Q M
    have hw' := (parabolic Q.cs (M : Set Q.B)).inv_mem hw
    dsimp only [v]
    rw [swapVecMul,swapVecMul,swapFix Q (swapOrth_symm hOM) hw' hx,ea _ hx,
      swapFix Q (swapOrth_symm hOM) hw (swapPres Q ha _ hx)]
  exact (swapNstarAgree Q F ha ea).trans (swapNstarAgree Q F ha eav).symm

noncomputable def swapIntervalRoot {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (a b : ℕ) : Q.B →₀ ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (2*r) => a ≤ i.val ∧ i.val < b), simpleRoot (e i).val

def PathCoordinateCriterion : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (M : Finset Q.B) (r : ℕ) (e : Fin (2*r) ≃ M),
    (∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)) →
    ∀ k (x : Q.B →₀ ℝ), x ∈ PhiKL Q F (M.erase (e k).val) ↔
      ∃ a b : ℕ, a < b ∧ b ≤ 2*r ∧ (b ≤ k.val ∨ k.val < a) ∧
        x = swapIntervalRoot e a b ∧
        ∀ i : Fin (2*r), i ≠ k → ¬ InJ Q F (e i).val →
          (a ≠ i.val ∧ a ≠ i.val+1) ∧ (b ≠ i.val ∧ b ≠ i.val+1)

theorem swapParityAvoid {n k a b : ℕ} {p : Prop} (he : n%2=0) (hk : k<n)
    (hab : a<b) (hb : b≤n) (hseg : b≤k ∨ k<a) :
    (∀ i : ℕ, i<n → i≠k → (i%2=k%2 ↔ ¬p) →
      (a≠i ∧ a≠i+1) ∧ (b≠i ∧ b≠i+1)) ↔
    (¬p ∧ (if k%2=1 then a=0 ∧ b=k else a=k+1 ∧ b=n)) := by
  classical
  constructor
  · intro h
    have boundary (v : ℕ) (hv : v ≤ n) (hvh : v=a ∨ v=b) :
        v=0 ∨ v=k ∨ v=k+1 ∨ v=n := by
      by_contra! hbad
      have h₁ := h v (by omega) (by omega)
      have h₂ := h (v-1) (by omega) (by omega)
      by_cases hp : p <;> by_cases hm : v%2=k%2 <;> simp [hp,hm] at h₁ h₂ <;> omega
    have hA := boundary a (by omega) (Or.inl rfl)
    have hB := boundary b hb (Or.inr rfl)
    have pair : (a=0 ∧ b=k) ∨ (a=k+1 ∧ b=n) := by omega
    rcases pair with ⟨ha',hb'⟩|⟨ha',hb'⟩
    · subst a; subst b
      have h₁ := h 0 (by omega) (by omega)
      have h₂ := h (k-1) (by omega) (by omega)
      by_cases hp : p <;> by_cases hm : k%2=1 <;> simp [hp,hm] at h₁ h₂ ⊢ <;> omega
    · subst a; subst b
      have h₁ := h (k+1) (by omega) (by omega)
      have h₂ := h (n-1) (by omega) (by omega)
      by_cases hp : p <;> by_cases hm : k%2=1 <;> simp [hp,hm] at h₁ h₂ ⊢ <;> omega
  · rintro ⟨hp,hh⟩ i hi hne hm
    have heq := hm.2 hp
    split at hh <;> omega

theorem swapPathBicolour {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)) (F : F16.Refl)
    (i k : Fin (2*r)) :
    (¬ InJ Q F (e i).val) ↔ (i.val%2=k.val%2 ↔ ¬ InJ Q F (e k).val) := by
  classical
  have adj (a b : Fin (2*r)) (hh : a.val+1=b.val) :
      Q.chi.colour (e a).val ≠ Q.chi.colour (e b).val := by
    have hn : a ≠ b := fun h => by subst b; omega
    have hv : (e a).val ≠ (e b).val := fun h => hn (e.injective (Subtype.ext h))
    have hM : Q.M (e a).val (e b).val = 3 := by rw [hm,if_neg hn,if_pos (Or.inl hh)]
    apply F16.Glue.colour_ne_of_adj Q.chi
    simp [coxeterGraph,SimpleGraph.fromRel_adj,hv,hM,Q.M.symmetric (e b).val (e a).val]
  have hir := i.isLt
  let start : Fin (2*r) := ⟨0,by omega⟩
  have step (j : ℕ) (hj : j < 2*r) :
      (InJ Q F (e ⟨j,hj⟩).val ↔ if j%2=0 then InJ Q F (e start).val else ¬InJ Q F (e start).val) := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have hj' : j<2*r := by omega
      have hi := ih hj'
      have hne := adj ⟨j,hj'⟩ ⟨j+1,hj⟩ rfl
      have hnot : InJ Q F (e ⟨j+1,hj⟩).val ↔ ¬ InJ Q F (e ⟨j,hj'⟩).val := by
        unfold InJ
        cases F <;> cases h₁ : Q.chi.colour (e ⟨j,hj'⟩).val <;>
          cases h₂ : Q.chi.colour (e ⟨j+1,hj⟩).val <;> simp_all
      rw [hnot,hi]
      by_cases h : j%2=0
      · simp [h,show (j+1)%2≠0 by omega]
      · simp [h,show (j+1)%2=0 by omega]
  have hi := step i.val i.isLt
  have hk := step k.val k.isLt
  rw [hi,hk]
  by_cases h₁ : i.val%2=0 <;> by_cases h₂ : k.val%2=0 <;>
    by_cases h₃ : InJ Q F (e start).val <;> simp [h₁,h₂,h₃] <;> omega

theorem pathPunctureRoots_of_coordinateCriterion (h : PathCoordinateCriterion) : PathPunctureRoots := by
  classical
  intro Q F M r e hm k
  let A : ℕ := if k.val%2=1 then 0 else k.val+1
  let B : ℕ := if k.val%2=1 then k.val else 2*r
  have hab : A<B := by dsimp [A,B]; split <;> omega
  have hb : B≤2*r := by dsimp [B]; split <;> omega
  have hseg : B≤k.val ∨ k.val<A := by dsimp [A,B]; split <;> omega
  have root : swapIntervalRoot e A B = oddSegmentRoot e k := by
    unfold swapIntervalRoot oddSegmentRoot
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.odd_iff]
    dsimp only [A,B]
    by_cases hh : k.val%2=1 <;> simp [hh] <;> change _ ↔ _ <;> omega
  have criterion (a b : ℕ) (hab : a<b) (hb : b≤2*r) (hs : b≤k.val ∨ k.val<a) :
      (∀ i : Fin (2*r), i ≠ k → ¬ InJ Q F (e i).val →
        (a≠i.val ∧ a≠i.val+1) ∧ (b≠i.val ∧ b≠i.val+1)) ↔
      (¬ InJ Q F (e k).val ∧ a=A ∧ b=B) := by
    rw [show (a=A ∧ b=B) = (if k.val%2=1 then a=0 ∧ b=k.val else a=k.val+1 ∧ b=2*r) by
      dsimp only [A,B]; split <;> rfl]
    rw [← swapParityAvoid (by omega : (2*r)%2=0) k.isLt hab hb hs]
    constructor
    · intro hg i hi hne hc
      exact hg ⟨i,hi⟩ (fun h => hne (congrArg Fin.val h)) ((swapPathBicolour e hm F _ _).2 hc)
    · intro hg i hne hc
      exact hg i.val i.isLt (fun h => hne (Fin.ext h)) ((swapPathBicolour e hm F _ _).1 hc)
  ext x
  rw [h Q F M r e hm k x]
  by_cases hj : InJ Q F (e k).val
  · simp only [hj,if_pos,Set.mem_empty_iff_false,iff_false]
    rintro ⟨a,b,hab,hb,hs,_,hh⟩
    exact ((criterion a b hab hb hs).1 hh).1 hj
  · simp only [hj,if_neg,Set.mem_singleton_iff]
    constructor
    · rintro ⟨a,b,hab,hb,hs,hx,hh⟩
      obtain ⟨_,rfl,rfl⟩ := (criterion a b hab hb hs).1 hh
      exact hx.trans root
    · rintro rfl
      exact ⟨A,B,hab,hb,hseg,root.symm,(criterion A B hab hb hseg).2 ⟨hj,rfl,rfl⟩⟩

theorem swapIntervalStep {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    {a b : ℕ} (hab : a≤b) (hb : b<2*r) :
    swapIntervalRoot e a (b+1) = swapIntervalRoot e a b + simpleRoot (e ⟨b,hb⟩).val := by
  classical
  let T (c : ℕ) := Finset.univ.filter (fun i : Fin (2*r) => a ≤ i.val ∧ i.val < c)
  let j : Fin (2*r) := ⟨b,hb⟩
  have hh : T (b+1) = insert j (T b) := by
    ext i
    simp only [T,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    have eqv : i=j ↔ i.val=b := Fin.ext_iff
    rw [eqv]; omega
  have hn : j ∉ T b := by simp [j,T]
  change ∑ i ∈ T (b+1), simpleRoot (e i).val = (∑ i ∈ T b, simpleRoot (e i).val) + _
  rw [hh,Finset.sum_insert hn,add_comm]

theorem swapIntervalBase {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (a : ℕ) : swapIntervalRoot e a a = 0 := by
  simp [swapIntervalRoot,show ∀ i : Fin (2*r), ¬(a ≤ i.val ∧ i.val < a) from fun _ h => h.2.not_ge h.1]

def swapEndpoint (j t : ℕ) : ℝ :=
  (if j=t then 1 else 0) - (if j+1=t then 1 else 0)

theorem swapIntervalForm {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2))
    (j : Fin (2*r)) (a b : ℕ) (hab : a≤b) (hb : b≤2*r) :
    2 * F16.CoxeterMatrix.geometricForm Q.M (swapIntervalRoot e a b) (simpleRoot (e j).val) =
      swapEndpoint j.val a - swapEndpoint j.val b := by
  have base (i : Fin (2*r)) :
      2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (e i).val) (simpleRoot (e j).val) =
        swapEndpoint j.val i.val - swapEndpoint j.val (i.val+1) := by
    by_cases hij : i=j
    · subst i
      rw [F16.Glue.geometricForm_simpleRoot_self]
      norm_num [swapEndpoint]
    · have hne : i.val≠j.val := fun h => hij (Fin.ext h)
      rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,hm,if_neg hij]
      by_cases h₁ : i.val+1=j.val
      · have h₂ : j.val+1 ≠ i.val := by omega
        rw [if_pos (Or.inl h₁)]
        norm_num [swapEndpoint,Ne.symm hne,hne,h₂,h₁.symm,Real.cos_pi_div_three,
          show i.val+1+1 ≠ i.val by omega]
      · by_cases h₂ : j.val+1=i.val
        · rw [if_pos (Or.inr h₂)]
          norm_num [swapEndpoint,Ne.symm hne,hne,h₂,Ne.symm h₁,Real.cos_pi_div_three]
        · rw [if_neg (by tauto)]
          norm_num [swapEndpoint,Ne.symm hne,hne,h₂,Ne.symm h₁,Real.cos_pi_div_two]
  induction b,hab using Nat.le_induction with
  | base =>
    rw [swapIntervalBase,map_zero,LinearMap.zero_apply,sub_self,mul_zero]
  | succ b h ih =>
    have hb' : b<2*r := by omega
    rw [swapIntervalStep e h hb',map_add,LinearMap.add_apply,mul_add,ih (by omega),base ⟨b,hb'⟩]
    dsimp; ring

theorem swapEvalSum {I B : Type} (S : Finset I) (f : I → (B →₀ ℝ)) (j : B) :
    (∑ i ∈ S, f i) j = ∑ i ∈ S, (f i) j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi,ih]

theorem swapIntervalSupport {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (a b : ℕ) (j : Fin (2*r)) :
    (swapIntervalRoot e a b) (e j).val = if a≤j.val ∧ j.val<b then 1 else 0 := by
  classical
  let T := Finset.univ.filter fun i : Fin (2*r) => a ≤ i.val ∧ i.val<b
  change ((∑ i ∈ T, simpleRoot (e i).val) : Q.B →₀ ℝ) (e j).val = _
  rw [swapEvalSum]
  have inj : Function.Injective (fun i : Fin (2*r) => (e i).val) := Subtype.val_injective.comp e.injective
  simp only [simpleRoot,Finsupp.single_apply,inj.eq_iff,Finset.sum_ite_eq',Finset.mem_filter,
    T,Finset.mem_univ,true_and]

theorem swapIntervalOutside {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (a b : ℕ) (j : Q.B) (hj : j ∉ M) : (swapIntervalRoot e a b) j = 0 := by
  classical
  unfold swapIntervalRoot
  rw [swapEvalSum]
  apply Finset.sum_eq_zero
  intro i hi
  simp [simpleRoot,show (e i).val ≠ j from fun h => hj (h ▸ (e i).property)]

def PathIntervalRoots : Prop :=
  ∀ (Q : CoxFactor) (M : Finset Q.B) (r : ℕ) (e : Fin (2*r) ≃ M),
    (∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)) →
    ∀ x : Q.B →₀ ℝ, (x ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ M → x i = 0) ↔
      ∃ a b : ℕ, a<b ∧ b≤2*r ∧ x = swapIntervalRoot e a b

theorem pathCoordinateCriterion_of_intervalRoots (hI : PathIntervalRoots) : PathCoordinateCriterion := by
  classical
  intro Q F M r e hm k x
  have orth (a b : ℕ) (hab : a<b) (hb : b≤2*r) (j : Fin (2*r)) :
      F16.CoxeterMatrix.geometricForm Q.M (swapIntervalRoot e a b) (simpleRoot (e j).val) = 0 ↔
      (a≠j.val ∧ a≠j.val+1) ∧ (b≠j.val ∧ b≠j.val+1) := by
    have H := swapIntervalForm e hm j a b hab.le hb
    unfold swapEndpoint at H
    by_cases h₁ : j.val=a <;> by_cases h₂ : j.val+1=a <;>
      by_cases h₃ : j.val=b <;> by_cases h₄ : j.val+1=b <;>
      simp_all [eq_comm] <;> first | omega | linarith
  constructor
  · rintro ⟨hp,hs,ho⟩
    obtain ⟨a,b,hab,hb,rfl⟩ := (hI Q M r e hm x).1
      ⟨hp,fun i hi => hs i (fun h => hi (Finset.mem_erase.mp h).2)⟩
    have hz := hs (e k).val (Finset.notMem_erase _ _)
    rw [swapIntervalSupport] at hz
    have hdel : b≤k.val ∨ k.val<a := by split at hz <;> (try norm_num at hz) <;> omega
    refine ⟨a,b,hab,hb,hdel,rfl,?_⟩
    intro i hne hc
    have he : (e i).val ≠ (e k).val := fun hh => hne (e.injective (Subtype.ext hh))
    exact (orth a b hab hb i).1 (ho _ (Finset.mem_erase.mpr ⟨he,(e i).property⟩) hc)
  · rintro ⟨a,b,hab,hb,hd,rfl,hh⟩
    have hp := ((hI Q M r e hm _).2 ⟨a,b,hab,hb,rfl⟩).1
    refine ⟨hp,?_,?_⟩
    · intro i hi
      by_cases hmem : i ∈ M
      · have h : i=(e k).val := by
          by_contra he; exact hi (Finset.mem_erase.mpr ⟨he,hmem⟩)
        rw [h,swapIntervalSupport,if_neg (by omega)]
      · exact swapIntervalOutside e a b i hmem
    · intro i hi hc
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
      let j := e.symm ⟨i,hmem⟩
      have he : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply _)
      have hjk : j≠k := fun h => hne (he.symm.trans (congrArg (fun z => (e z).val) h))
      rw [← he]
      exact (orth a b hab hb j).2 (hh j hjk (he ▸ hc))

noncomputable def swapPathDiff {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M) (a b : ℕ) :
    Q.B →₀ ℝ := swapIntervalRoot e 0 b - swapIntervalRoot e 0 a

theorem swapDiff_eq {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    {a b : ℕ} (hab : a≤b) (hb : b≤2*r) : swapPathDiff e a b = swapIntervalRoot e a b := by
  unfold swapPathDiff
  induction b,hab using Nat.le_induction with
  | base => rw [sub_self,swapIntervalBase]
  | succ b h ih =>
    have hb' : b<2*r := by omega
    rw [swapIntervalStep e (Nat.zero_le _) hb',swapIntervalStep e h hb',← ih (by omega)]
    abel

def swapEndpointTrans (j t : ℕ) : ℕ := if t=j then j+1 else if t=j+1 then j else t

theorem swapPrefixTrans {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (j : Fin (2*r)) (t : ℕ) :
    swapIntervalRoot e 0 (swapEndpointTrans j.val t) =
      swapIntervalRoot e 0 t + swapEndpoint j.val t • simpleRoot (e j).val := by
  classical
  have hstep := swapIntervalStep e (Nat.zero_le _) j.isLt
  by_cases h₁ : t=j.val
  · subst t; simpa [swapEndpoint,swapEndpointTrans] using hstep
  · by_cases h₂ : t=j.val+1
    · subst t; rw [hstep]; simp [swapEndpoint,swapEndpointTrans]
    · simp [swapEndpoint,swapEndpointTrans,h₁,h₂,Ne.symm h₁,Ne.symm h₂]

theorem swapDiffTrans {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2))
    (j : Fin (2*r)) (a b : ℕ) (ha : a≤2*r) (hb : b≤2*r) :
    grp Q (Q.cs.simple (e j).val) (swapPathDiff e a b) =
      swapPathDiff e (swapEndpointTrans j.val a) (swapEndpointTrans j.val b) := by
  have H : 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (e j).val) (swapPathDiff e a b) =
      swapEndpoint j.val a - swapEndpoint j.val b := by
    rw [F16.Glue.geometricForm_comm]
    unfold swapPathDiff
    rw [map_sub,LinearMap.sub_apply,mul_sub,swapIntervalForm e hm _ 0 b (Nat.zero_le _) hb,
      swapIntervalForm e hm _ 0 a (Nat.zero_le _) ha]
    ring
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
  rw [F16.Glue.geometricRepresentation_simple_apply,H]
  unfold swapPathDiff
  rw [swapPrefixTrans,swapPrefixTrans]
  module

theorem swapPathAction {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2))
    {g : Q.G} (hg : g ∈ parabolic Q.cs ↑M) :
    ∃ f : ℕ → ℕ, (∀ a, a≤2*r → f a≤2*r) ∧ ∀ a b, a≤2*r → b≤2*r →
      grp Q g (swapPathDiff e a b) = swapPathDiff e (f a) (f b) := by
  let P (z : Q.G) := ∃ f : ℕ → ℕ, (∀ a, a≤2*r → f a≤2*r) ∧ ∀ a b, a≤2*r → b≤2*r →
      grp Q z (swapPathDiff e a b) = swapPathDiff e (f a) (f b)
  have cm {u v : Q.G} (hu : P u) (hv : P v) : P (u*v) := by
    obtain ⟨f,hf,he⟩ := hu
    obtain ⟨k,hk,hk'⟩ := hv
    refine ⟨f ∘ k,fun a h => hf _ (hk _ h),?_⟩
    intro a b ha hb; rw [swapVecMul,hk' _ _ ha hb,he _ _ (hk _ ha) (hk _ hb)]; rfl
  have both : P g ∧ P g⁻¹ := by
    change g ∈ Subgroup.closure (Q.cs.simple '' (↑M : Set Q.B)) at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      let j := e.symm ⟨i,hi⟩
      have he : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply _)
      have h : P (Q.cs.simple (e j).val) := by
        refine ⟨swapEndpointTrans j.val,?_,swapDiffTrans e hm j⟩
        intro a ha
        unfold swapEndpointTrans
        split <;> (try split) <;> omega
      rw [he] at h
      simpa using And.intro h h
    | one =>
      have h1 : P 1 := ⟨id,fun _ h => h,fun _ _ _ _ => by simp [grp]⟩
      simpa using And.intro h1 h1
    | mul u v _ _ hu hv => exact ⟨cm hu.1 hv.1,by rw [mul_inv_rev]; exact cm hv.2 hu.2⟩
    | inv z _ hz => simpa using And.intro hz.2 hz.1
  exact both.1

theorem pathIntervalRoots_proof : PathIntervalRoots := by
  classical
  intro Q M r e hm x
  have single (j : Fin (2*r)) : swapPathDiff e j.val (j.val+1) = simpleRoot (e j).val := by
    rw [swapDiff_eq e (by omega) (by omega),swapIntervalStep e (le_refl _) j.isLt,swapIntervalBase,zero_add]
  constructor
  · rintro ⟨hp,hs⟩
    obtain ⟨g,hg,i,hi,he⟩ := swapOrbit Q M x hp hs
    let j := e.symm ⟨i,hi⟩
    have hj : (e j).val=i := congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨f,hf,ha⟩ := swapPathAction e hm hg
    have hd := ha j.val (j.val+1) (by omega) (by omega)
    rw [single,hj,he] at hd
    let A := f j.val
    let B := f (j.val+1)
    have hA : A≤2*r := hf _ (by omega)
    have hB : B≤2*r := hf _ (by omega)
    change x = swapPathDiff e A B at hd
    have hlt : A<B := by
      by_contra! hba
      by_cases hh : A=B
      · have hz : x=0 := by rw [hd,hh]; simp [swapPathDiff]
        exact F16.Glue.root_ne_zero Q.cs hp.1 hz
      · have hblt : B<2*r := by omega
        let k : Fin (2*r) := ⟨B,hblt⟩
        have hv : x = -swapIntervalRoot e B A := by rw [hd,← swapDiff_eq e hba hA]; simp [swapPathDiff]
        have hp' := hp.2 (e k).val
        rw [hv,Finsupp.neg_apply,swapIntervalSupport] at hp'
        have hm : B≤k.val ∧ k.val<A := by dsimp [k]; omega
        rw [if_pos hm] at hp'; norm_num at hp'
    exact ⟨A,B,hlt,hB,hd.trans (swapDiff_eq e hlt.le hB)⟩
  · rintro ⟨a,b,hab,hb,rfl⟩
    have hpos {k : Q.B} : 0 ≤ (swapIntervalRoot e a b) k := by
      by_cases h : k∈M
      · let j := e.symm ⟨k,h⟩
        have hj : (e j).val=k := congrArg Subtype.val (e.apply_symm_apply _)
        rw [← hj,swapIntervalSupport]; split <;> norm_num
      · rw [swapIntervalOutside e a b k h]
    refine ⟨⟨?_,fun _ => hpos⟩,swapIntervalOutside e a b⟩
    have ha : a<2*r := by omega
    let i : Fin (2*r) := ⟨a,ha⟩
    have H (t : ℕ) (hat : a+1≤t) (ht : t≤2*r) :
        ∃ g : Q.G, grp Q g (simpleRoot (e i).val) = swapPathDiff e a t := by
      induction t,hat using Nat.le_induction with
      | base => exact ⟨1,by rw [← single i]; simp [grp,i]⟩
      | succ t h ih =>
        obtain ⟨g,hg⟩ := ih (by omega)
        let j : Fin (2*r) := ⟨t,by omega⟩
        refine ⟨Q.cs.simple (e j).val * g,?_⟩
        rw [swapVecMul,hg,swapDiffTrans e hm j a t (by omega) (by omega)]
        simp [swapEndpointTrans,j,show a≠t by omega,show a≠t+1 by omega]
    obtain ⟨g,hg⟩ := H b (by omega) hb
    exact ⟨g,(e i).val,hg.trans (swapDiff_eq e hab.le hb)⟩

def pathOddStart (k : ℕ) : ℕ := if k%2=1 then 0 else k+1

def pathOddEnd (n k : ℕ) : ℕ := if k%2=1 then k else n

def segmentShift (a b t : ℕ) : ℕ := if t=b then a else t+1

def EllipticPathShift : Prop :=
  ∀ (Q : CoxFactor) (M : Finset Q.B) (r : ℕ) (e : Fin (2*r) ≃ M),
    (∀ i j, Q.M (e i).val (e j).val =
      (if i = j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2)) →
    ∀ (k : Fin (2*r)) (u : Q.G), u ∈ parabolic Q.cs (M.erase (e k).val : Finset Q.B) →
    (∀ x : Q.B →₀ ℝ, (∀ i, i ∉ M.erase (e k).val → x i = 0) → grp Q u x = x → x = 0) →
    let a := pathOddStart k.val
    let b := pathOddEnd (2*r) k.val
    ∃ g ∈ parabolic Q.cs (M.erase (e k).val : Finset Q.B),
      ∀ p q : ℕ, a≤p → p≤b → a≤q → q≤b →
        grp Q (g*u*g⁻¹) (swapPathDiff e p q) =
          swapPathDiff e (segmentShift a b p) (segmentShift a b q)

theorem pathEllipticCycle_of_shift (hS : EllipticPathShift) : PathEllipticCycle := by
  classical
  intro Q F M r e hm k hk u hu hell
  let A := pathOddStart k.val
  let B := pathOddEnd (2*r) k.val
  have hs : A < B ∧ B ≤ 2*r ∧ A%2 ≠ k.val%2 ∧ (B+1-A)%2=0 := by
    dsimp [A,B,pathOddStart,pathOddEnd]
    split <;> omega
  let m : ℕ := (B+1-A)/2
  have hlen : A+2*m=B+1 := by dsimp [m]; omega
  have hmpos : 0<m := by omega
  let start (i : Fin m) : ℕ := A+2*i.val
  let node (i : Fin m) : Fin (2*r) := ⟨start i,by dsimp [start]; omega⟩
  have evenNode (i : Fin m) : A≤start i ∧ start i<B ∧ (start i)%2=A%2 := by
    dsimp [start]; omega
  have root : oddSegmentRoot e k = swapIntervalRoot e A B := by
    unfold swapIntervalRoot oddSegmentRoot
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.odd_iff]
    dsimp only [A,B,pathOddStart,pathOddEnd]
    by_cases hh : k.val%2=1 <;> simp [hh] <;> change _ ↔ _ <;> omega
  have iffJ (t : Fin (2*r)) : InJ Q F (e t).val ↔ t.val%2=A%2 := by
    have H := swapPathBicolour e hm F t k
    by_cases ht : InJ Q F (e t).val <;> simp [hk,ht] at H ⊢ <;> omega
  have inject : Function.Injective node := by
    intro i j he
    have h := congrArg Fin.val he
    change A+2*i.val = A+2*j.val at h
    exact Fin.ext (by omega)
  have cover (t : Fin (2*r)) : (∃ i : Fin m, node i=t) ↔ (A≤t.val ∧ t.val<B ∧ InJ Q F (e t).val) := by
    rw [iffJ]
    constructor
    · rintro ⟨i,rfl⟩
      exact evenNode i
    · rintro ⟨h₁,h₂,h₃⟩
      let i : Fin m := ⟨(t.val-A)/2,by omega⟩
      exact ⟨i,Fin.ext (by dsimp [node,start,i]; omega)⟩
  have rep : partJ Q F (oddSegmentRoot e k) =
      ∑ i : Fin m, swapPathDiff e (start i) (start i+1) := by
    have single (i : Fin m) : swapPathDiff e (start i) (start i+1) = simpleRoot (e (node i)).val := by
      change swapPathDiff e (node i).val ((node i).val+1) = _
      rw [swapDiff_eq e (by omega) (by omega),swapIntervalStep e (le_refl _) (node i).isLt,swapIntervalBase,zero_add]
    simp_rw [single]
    ext v
    rw [root,swapEvalSum]
    by_cases hv : v ∈ M
    · let t := e.symm ⟨v,hv⟩
      have he : (e t).val=v := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← he]
      simp only [partJ,Finsupp.filter_apply,swapIntervalSupport,simpleRoot,Finsupp.single_apply]
      have hi (i j : Fin (2*r)) : (e i).val=(e j).val ↔ i=j :=
        (Subtype.val_injective.comp e.injective).eq_iff
      simp_rw [hi]
      by_cases hx : ∃ i, node i = t
      · obtain ⟨i,hi'⟩ := hx
        obtain ⟨h₁,h₂,h₃⟩ := (cover t).1 ⟨i,hi'⟩
        rw [if_pos h₃,if_pos ⟨h₁,h₂⟩,← hi']
        simp [inject.eq_iff]
      · have hn := fun (i : Fin m) (hh : node i=t) => hx ⟨i,hh⟩
        have hcov := (cover t).not.mp hx
        simp [hn]
        split <;> (try split) <;> simp_all
    · have hn (i : Fin m) : (e (node i)).val ≠ v := fun h => hv (h ▸ (e (node i)).property)
      simp [partJ,Finsupp.filter_apply,swapIntervalOutside e A B v hv,simpleRoot,hn]
  obtain ⟨g,hg,hdiff⟩ := hS Q M r e hm k u hu hell
  refine ⟨g,hg,?_⟩
  let next (i : Fin m) : Fin m := if h : i.val+1<m then ⟨i.val+1,h⟩ else ⟨0,hmpos⟩
  have hinj : Function.Injective next := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp [next] at h
    split at h <;> split at h <;> apply Fin.ext <;> dsimp at h <;> omega
  let rot : Fin m ≃ Fin m := Equiv.ofBijective next ((Finite.injective_iff_bijective).1 hinj)
  have H (i : Fin m) : grp Q (g*u*g⁻¹) (swapPathDiff e (start i) (start i+1)) =
      swapPathDiff e (start i+1) (start (rot i)) := by
    have h := evenNode i
    have first : segmentShift A B (start i) = start i+1 := if_neg (by omega)
    have second : segmentShift A B (start i+1) = start (rot i) := by
      change (if start i+1=B then A else start i+1+1) = start (next i)
      dsimp [start,next]
      split <;> split <;> dsimp <;> omega
    exact (hdiff _ _ h.1 (by omega) (by omega) (by omega)).trans (by rw [first,second])
  rw [rep,map_sum]
  simp_rw [H,swapPathDiff]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have cycleSum : (∑ i, swapIntervalRoot e 0 (start (rot i))) =
      ∑ i, swapIntervalRoot e 0 (start i) := Equiv.sum_comp rot (fun j => swapIntervalRoot e 0 (start j))
  rw [cycleSum]
  abel

def cycleActs {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (a d : ℕ) (g : Q.G) (σ : Equiv.Perm (Fin (d+1))) : Prop :=
  ∀ p q : Fin (d+1), grp Q g (swapPathDiff e (a+p.val) (a+q.val)) =
    swapPathDiff e (a+(σ p).val) (a+(σ q).val)

theorem cycleOne {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (a d : ℕ) : cycleActs e a d 1 1 := by
  intro p q; simp [grp]

theorem cycleMul {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} {e : Fin (2*r) ≃ M}
    {a d : ℕ} {g h : Q.G} {σ τ : Equiv.Perm (Fin (d+1))}
    (hg : cycleActs e a d g σ) (hh : cycleActs e a d h τ) :
    cycleActs e a d (g*h) (σ*τ) := by
  intro p q; rw [swapVecMul,hh,hg]; rfl

theorem cycleInv {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} {e : Fin (2*r) ≃ M}
    {a d : ℕ} {g : Q.G} {σ : Equiv.Perm (Fin (d+1))} (hg : cycleActs e a d g σ) :
    cycleActs e a d g⁻¹ σ⁻¹ := by
  intro p q
  have h := hg (σ⁻¹ p) (σ⁻¹ q)
  simp at h
  rw [← h]
  exact F16.Glue.geometricRepresentation_inv_apply_apply _ _ _

theorem cycleEdge {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i=j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2))
    {a d : ℕ} (hb : a+d ≤ 2*r) (i : Fin d) :
    cycleActs e a d (Q.cs.simple (e ⟨a+i.val,by omega⟩).val) (Equiv.swap i.castSucc i.succ) := by
  classical
  have hmap (t : Fin (d+1)) :
      swapEndpointTrans (a+i.val) (a+t.val) = a+((Equiv.swap i.castSucc i.succ) t).val := by
    by_cases h : t=i.castSucc
    · subst t; simp [swapEndpointTrans, Nat.add_assoc]
    by_cases h' : t=i.succ
    · subst t; simp [swapEndpointTrans, Nat.add_assoc]
    have hn : t.val ≠ i.val := fun he => h (Fin.ext he)
    have hn' : t.val ≠ i.val+1 := fun he => h' (Fin.ext he)
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    unfold swapEndpointTrans
    split <;> (try split) <;> omega
  intro p q
  exact (swapDiffTrans e hm _ _ _ (by omega) (by omega)).trans (by simp only [hmap])

theorem cyclePermOfMem {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i=j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2))
    (k : Fin (2*r)) {a d : ℕ} (hb : a+d ≤ 2*r)
    (hw : ∀ j : Fin (2*r), j ≠ k →
      (a ≤ j.val ∧ j.val < a+d) ∨ j.val+1 < a ∨ a+d < j.val)
    {u : Q.G} (hu : u ∈ parabolic Q.cs (M.erase (e k).val : Finset Q.B)) :
    ∃ σ, cycleActs e a d u σ := by
  classical
  change u ∈ Subgroup.closure (Q.cs.simple '' (↑(M.erase (e k).val) : Set Q.B)) at hu
  induction hu using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨l,hl,rfl⟩ := hz
    have h := Finset.mem_erase.mp hl
    let j := e.symm ⟨l,h.2⟩
    have hj : (e j).val = l := congrArg Subtype.val (e.apply_symm_apply _)
    have hjk : j ≠ k := fun he => h.1 (hj ▸ congrArg (fun t => (e t).val) he)
    rw [← hj]
    rcases hw j hjk with hi | ho
    · let i : Fin d := ⟨j.val-a,by omega⟩
      have hji : (⟨a+i.val,by omega⟩ : Fin (2*r)) = j := Fin.ext (by dsimp [i]; omega)
      exact ⟨_,hji ▸ cycleEdge e hm hb i⟩
    · refine ⟨1,?_⟩
      have fixed (p : Fin (d+1)) : swapEndpointTrans j.val (a+p.val) = a+p.val := by
        unfold swapEndpointTrans; split <;> (try split) <;> omega
      intro p q
      simpa only [fixed,Equiv.Perm.one_apply] using
        swapDiffTrans e hm j (a+p.val) (a+q.val) (by omega) (by omega)
  | one => exact ⟨1,cycleOne e a d⟩
  | mul g h _ _ hg hh =>
    obtain ⟨σ,hσ⟩ := hg
    obtain ⟨τ,hτ⟩ := hh
    exact ⟨_,cycleMul hσ hτ⟩
  | inv g _ hg =>
    obtain ⟨σ,hσ⟩ := hg
    exact ⟨_,cycleInv hσ⟩

theorem cycleDiffSupport {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (k : Fin (2*r)) {a d : ℕ} (hgap : a+d ≤ k.val ∨ k.val < a)
    (p q : Fin (d+1)) (j : Q.B) (hj : j ∉ M.erase (e k).val) :
    (swapPathDiff e (a+p.val) (a+q.val)) j = 0 := by
  classical
  unfold swapPathDiff
  rw [Finsupp.sub_apply,sub_eq_zero]
  by_cases h : j∈M
  · have he : j = (e k).val := by
      by_contra hn; exact hj (Finset.mem_erase.mpr ⟨hn,h⟩)
    rw [he,swapIntervalSupport,swapIntervalSupport]
    split <;> split <;> first | rfl | omega
  · rw [swapIntervalOutside e _ _ _ h,swapIntervalOutside e _ _ _ h]

theorem cycleTransitive {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (k : Fin (2*r)) {a d : ℕ} (ha : a<2*r) (hgap : a+d ≤ k.val ∨ k.val<a)
    {u : Q.G} {σ : Equiv.Perm (Fin (d+1))} (hu : cycleActs e a d u σ)
    (hell : ∀ x : Q.B →₀ ℝ, (∀ i, i ∉ M.erase (e k).val → x i = 0) → grp Q u x=x → x=0) :
    ∀ p : Fin (d+1), ∃ n : ℕ, (σ^n) p=0 := by
  classical
  intro p
  by_contra! hp
  let f (n : ℕ) := swapPathDiff e (a+((σ^n) (0 : Fin (d+1))).val) (a+((σ^n) p).val)
  let N := orderOf σ
  have hN : 0 < N := orderOf_pos σ
  have hN0 : f N = f 0 := by simp [f,N,pow_orderOf_eq_one]
  have hstep (n : ℕ) : grp Q u (f n) = f (n+1) := by
    dsimp only [f]; rw [hu,pow_succ']; rfl
  let y := ∑ n ∈ Finset.range N, f n
  have hy : grp Q u y=y := by
    dsimp only [y]; rw [map_sum]
    simp only [hstep]
    have heq : (∑ n ∈ Finset.range N, f (n+1)) + f 0 = (∑ n ∈ Finset.range N, f n) + f 0 := by
      rw [← Finset.sum_range_succ',Finset.sum_range_succ,hN0]
    exact add_right_cancel heq
  have hz : y=0 := hell y (by
    intro j hj
    dsimp only [y]; rw [swapEvalSum]
    exact Finset.sum_eq_zero (fun n _ => cycleDiffSupport e k hgap _ _ j hj)) hy
  let i : Fin (2*r) := ⟨a,ha⟩
  have hf (n : ℕ) : f n (e i).val = if ((σ^n) (0 : Fin (d+1)))=0 then 1 else 0 := by
    have hq : 0 < ((σ^n) p).val := Nat.pos_of_ne_zero (fun he => hp n (Fin.ext he))
    simp only [f,swapPathDiff,Finsupp.sub_apply,swapIntervalSupport,i,Nat.zero_le,true_and]
    by_cases h : (σ^n) (0 : Fin (d+1))=0
    · simp [h,show a<a+((σ^n) p).val by omega]
    · have h' : 0 < ((σ^n) (0 : Fin (d+1))).val :=
        Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
      simp [h,show a<a+((σ^n) p).val by omega,show a<a+((σ^n) (0 : Fin (d+1))).val by omega]
  have hle := Finset.single_le_sum (f := fun n => f n (e i).val)
    (s := Finset.range N) (fun n _ => by rw [hf]; split <;> norm_num) (Finset.mem_range.mpr hN)
  have hval := congrArg (fun v : Q.B →₀ ℝ => v (e i).val) hz
  change ((∑ n ∈ Finset.range N, f n) : Q.B →₀ ℝ) (e i).val = 0 at hval
  rw [swapEvalSum] at hval
  rw [hval,hf] at hle
  norm_num at hle

theorem cycleSwapConj {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (i j : α) :
    τ * Equiv.swap i j * τ⁻¹ = Equiv.swap (τ i) (τ j) := by
  ext p
  by_cases hi : p=τ i
  · subst p; simp
  by_cases hj : p=τ j
  · subst p; simp
  have hi' : τ⁻¹ p ≠ i := fun h => hi (by rw [← h]; simp)
  have hj' : τ⁻¹ p ≠ j := fun h => hj (by rw [← h]; simp)
  change τ ((Equiv.swap i j) (τ⁻¹ p))=(Equiv.swap (τ i) (τ j)) p
  rw [Equiv.swap_apply_of_ne_of_ne hi' hj',Equiv.swap_apply_of_ne_of_ne hi hj]
  simp

theorem cycleAllSwaps {d : ℕ} (H : Subgroup (Equiv.Perm (Fin (d+1))))
    (hadj : ∀ i : Fin d, Equiv.swap i.castSucc i.succ ∈ H) :
    ∀ i j : Fin (d+1), Equiv.swap i j ∈ H := by
  classical
  have aux : ∀ t : ℕ, ∀ ht : t < d+1, ∀ i : Fin (d+1), i.val ≤ t → Equiv.swap i ⟨t,ht⟩ ∈ H := by
    intro t; induction t with
    | zero =>
      intro ht i hi
      have he : i = ⟨0,ht⟩ := Fin.ext (show i.val=0 by omega)
      rw [he,Equiv.swap_self]
      exact H.one_mem
    | succ t ih =>
      intro ht i hi
      let v : Fin d := ⟨t,by omega⟩
      by_cases htop : i= v.succ
      · change Equiv.swap i v.succ ∈ H
        rw [htop,Equiv.swap_self]
        exact H.one_mem
      by_cases hprev : i=v.castSucc
      · simpa [hprev,v] using hadj v
      let τ := Equiv.swap v.castSucc v.succ
      have hτ : τ∈H := hadj v
      have ht' : i.val ≤ t := by
        by_contra! h
        exact htop (Fin.ext (by dsimp [v]; omega))
      have hpair : Equiv.swap i v.castSucc ∈ H := ih (by omega) i ht'
      have hcon := H.mul_mem (H.mul_mem hτ hpair) (H.inv_mem hτ)
      rw [cycleSwapConj] at hcon
      have hi' : τ i=i := Equiv.swap_apply_of_ne_of_ne hprev htop
      have hv' : τ v.castSucc=v.succ := by simp [τ]
      rw [hi',hv'] at hcon
      exact hcon
  intro i j
  rcases le_total i.val j.val with h|h
  · exact aux j.val j.isLt i h
  · rw [Equiv.swap_comm]; exact aux i.val i.isLt j h

theorem cycleLiftPerm {Q : CoxFactor} {M : Finset Q.B} {r : ℕ} (e : Fin (2*r) ≃ M)
    (hm : ∀ i j, Q.M (e i).val (e j).val =
      (if i=j then 1 else if i.val+1=j.val ∨ j.val+1=i.val then 3 else 2))
    (k : Fin (2*r)) {a d : ℕ} (hb : a+d ≤ 2*r) (hgap : a+d ≤ k.val ∨ k.val < a)
    (σ : Equiv.Perm (Fin (d+1))) :
    ∃ g ∈ parabolic Q.cs (M.erase (e k).val : Finset Q.B), cycleActs e a d g σ := by
  classical
  let P := parabolic Q.cs (M.erase (e k).val : Finset Q.B)
  let H : Subgroup (Equiv.Perm (Fin (d+1))) :=
    { carrier := {τ | ∃ g ∈ P, cycleActs e a d g τ}
      one_mem' := ⟨1,P.one_mem,cycleOne e a d⟩
      mul_mem' := by
        rintro τ π ⟨g,hg,ha⟩ ⟨l,hl,hb⟩
        exact ⟨g*l,P.mul_mem hg hl,cycleMul ha hb⟩
      inv_mem' := by
        rintro τ ⟨g,hg,ha⟩
        exact ⟨g⁻¹,P.inv_mem hg,cycleInv ha⟩ }
  have hadj (i : Fin d) : Equiv.swap i.castSucc i.succ ∈ H := by
    let j : Fin (2*r) := ⟨a+i.val,by omega⟩
    have hj : (e j).val ≠ (e k).val := by
      intro h
      have h' := congrArg Fin.val (e.injective (Subtype.ext h))
      dsimp [j] at h'; omega
    exact ⟨_,swapSimple Q _ _ (Finset.mem_erase.mpr ⟨hj,(e j).property⟩),cycleEdge e hm hb i⟩
  have hall := cycleAllSwaps H hadj
  change σ ∈ H
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact H.one_mem
  | swap_mul τ i j _ ih => exact H.mul_mem (hall i j) ih

theorem cycleConjugator {d : ℕ} (σ : Equiv.Perm (Fin (d+1)))
    (ht : ∀ p : Fin (d+1), ∃ m : ℕ, (σ^m) p=0) :
    ∃ τ : Equiv.Perm (Fin (d+1)), ∀ p : Fin (d+1),
      ((τ*σ*τ⁻¹) p).val = if p.val=d then 0 else p.val+1 := by
  classical
  let N := orderOf σ
  have hN : 0<N := orderOf_pos σ
  have hclose : σ^N=1 := pow_orderOf_eq_one σ
  have hc (i j : ℕ) (p : Fin (d+1)) : (σ^i) ((σ^j) p) = (σ^j) ((σ^i) p) := by
    change (σ^i*σ^j) p = (σ^j*σ^i) p
    rw [← pow_add,← pow_add,Nat.add_comm i j]
  have hfix (v : ℕ) (hv : (σ^v) (0 : Fin (d+1))=0) : σ^v=1 := by
    apply Equiv.ext
    intro p
    obtain ⟨m,hm⟩ := ht p
    apply (σ^m).injective
    change (σ^m) ((σ^v) p)=(σ^m) p
    rw [hc,hm,hv]
  let f (i : Fin N) : Fin (d+1) := (σ^i.val) 0
  have hfinj : Function.Injective f := by
    have haux (i j : Fin N) (hle : i.val ≤ j.val) (he : f i=f j) : i=j := by
      have hpow : σ^j.val=σ^i.val * σ^(j.val-i.val) := by
        rw [← pow_add,show i.val+(j.val-i.val)=j.val by omega]
      have hh : (σ^(j.val-i.val)) (0 : Fin (d+1))=0 := by
        apply (σ^i.val).injective
        simpa only [f,hpow,Equiv.Perm.mul_apply] using he.symm
      have hd : N ∣ j.val-i.val := orderOf_dvd_of_pow_eq_one (hfix _ hh)
      have hzero : j.val-i.val=0 := by
        by_contra! hn
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
        omega
      exact Fin.ext (by omega)
    intro i j he
    rcases le_total i.val j.val with hij|hji
    · exact haux i j hij he
    · exact (haux j i hji he.symm).symm
  have hfsurj : Function.Surjective f := by
    intro p
    obtain ⟨m,hm⟩ := ht p
    let s := m%N
    have hs : s<N := Nat.mod_lt _ hN
    have hmod : σ^s=σ^m := by
      calc σ^s = σ^(m%N) * (σ^N)^(m/N) := by simp [s,hclose]
           _ = σ^m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    have hmp : (σ^s) p=0 := by rwa [hmod]
    by_cases hz : s=0
    · have hp : p=0 := by simpa [hz] using hmp
      exact ⟨⟨0,hN⟩,by simp [f,hp]⟩
    let t : Fin N := ⟨N-s,by omega⟩
    refine ⟨t,(σ^s).injective ?_⟩
    rw [hmp]
    change (σ^s * σ^(N-s)) (0 : Fin (d+1))=0
    rw [← pow_add,show s+(N-s)=N by omega,hclose]; rfl
  let E := Equiv.ofBijective f ⟨hfinj,hfsurj⟩
  have hcard : N=d+1 := by simpa using Fintype.card_congr E
  let K : Fin (d+1) ≃ Fin N := finCongr hcard.symm
  let W := K.trans E
  have hW (p : Fin (d+1)) : W p=(σ^p.val) 0 := by rfl
  refine ⟨W.symm,?_⟩
  intro p
  let q : Fin (d+1) := ⟨if p.val=d then 0 else p.val+1, by split <;> omega⟩
  have hsucc : σ (W p)=W q := by
    rw [hW,hW]
    have hs : (σ^(p.val+1)) (0 : Fin (d+1))=σ ((σ^p.val) 0) := by rw [pow_succ']; rfl
    rw [← hs]
    by_cases hp : p.val=d
    · have hq : q.val=0 := by simp [q,hp]
      rw [hq,show p.val+1=N by omega,hclose,pow_zero]
    · have hq : q.val=p.val+1 := by simp [q,hp]
      rw [hq]
  change (W.symm (σ (W p))).val=q.val
  rw [hsucc,W.symm_apply_apply]

theorem ellipticPathShift_proof : EllipticPathShift := by
  classical
  intro Q M r e hm k u hu hell
  let a := pathOddStart k.val
  let b := pathOddEnd (2*r) k.val
  let d := b-a
  have bounds : a<b ∧ b ≤ 2*r ∧ (b ≤ k.val ∨ k.val<a) := by
    by_cases h : k.val%2=1 <;> simp [a,b,pathOddStart,pathOddEnd,h] <;> omega
  have hd : a+d=b := by dsimp [d]; omega
  have hb : a+d ≤ 2*r := by omega
  have hgap : a+d ≤ k.val ∨ k.val<a := by omega
  have hwin (j : Fin (2*r)) (hn : j≠k) :
      (a ≤ j.val ∧ j.val < a+d) ∨ j.val+1 < a ∨ a+d < j.val := by
    rw [hd]
    have hj : j.val ≠ k.val := fun h => hn (Fin.ext h)
    by_cases h : k.val%2=1 <;> simp [a,b,pathOddStart,pathOddEnd,h] <;> omega
  obtain ⟨σ,hσ⟩ := cyclePermOfMem e hm k hb hwin hu
  obtain ⟨τ,hτ⟩ := cycleConjugator σ (cycleTransitive e k (by omega) hgap hσ hell)
  obtain ⟨g,hg,ha⟩ := cycleLiftPerm e hm k hb hgap τ
  have hcon := cycleMul (cycleMul ha hσ) (cycleInv ha)
  have hshift (p : Fin (d+1)) :
      a+((τ*σ*τ⁻¹) p).val = segmentShift a b (a+p.val) := by
    rw [hτ]
    unfold segmentShift
    split <;> split <;> omega
  refine ⟨g,hg,?_⟩
  intro p q hap hpb haq hqb
  change a≤p at hap
  change p≤b at hpb
  change a≤q at haq
  change q≤b at hqb
  let P : Fin (d+1) := ⟨p-a,by omega⟩
  let T : Fin (d+1) := ⟨q-a,by omega⟩
  have hp : a+P.val=p := by dsimp [P]; omega
  have hq : a+T.val=q := by dsimp [T]; omega
  simpa only [hshift,hp,hq] using hcon P T

namespace Diagram

open Classical in
noncomputable def dgNbrs {V : Type} [Fintype V] (G : SimpleGraph V) (a : V) : Finset V :=
  Finset.univ.filter (G.Adj a)

theorem dgCount {V : Type} (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    by_cases h : p a <;> simp [h,ha,ih]

open Classical in
noncomputable def dgArcs {V : Type} [Fintype V] (G : SimpleGraph V) : Finset (V × V) :=
  Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)

theorem dgArcs_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    (dgArcs G).card = ∑ v, (dgNbrs G v).card := by
  classical
  simp only [dgArcs,dgNbrs,dgCount,Fintype.sum_prod_type]

theorem dgRootEdges {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (a : V) :
    ∃ E : Finset (V × V), E.card = Fintype.card V - 1 ∧
      (∀ p ∈ E, G.Adj p.1 p.2) ∧ ∀ p ∈ E, p.swap ∉ E := by
  classical
  let d (x : V) := sInf {n : ℕ | ∃ p : G.Walk x a, p.length = n}
  have hpred (x : V) (hx : x ≠ a) : ∃ y, G.Adj x y ∧ d y < d x := by
    obtain ⟨p⟩ := hc x a
    have hS : Set.Nonempty {n : ℕ | ∃ t : G.Walk x a, t.length = n} := ⟨_,p,rfl⟩
    obtain ⟨t,ht⟩ := Nat.sInf_mem hS
    change t.length = d x at ht
    cases t with
    | nil => exact (hx rfl).elim
    | cons h t =>
      refine ⟨_,h,?_⟩
      calc d _ ≤ t.length := Nat.sInf_le ⟨t,rfl⟩
           _ < _ := by rw [← ht]; simp
  let D := Finset.univ.erase a
  choose f hf using fun x : D => hpred x.val (Finset.mem_erase.mp x.property).1
  let edge (x : D) : V × V := (x.val,f x)
  let E := Finset.univ.image edge
  have hinj : Function.Injective edge := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  refine ⟨E,?_,?_,?_⟩
  · rw [show E.card = _ from Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    exact Finset.card_erase_of_mem (Finset.mem_univ a)
  · intro e he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    exact (hf x).1
  · intro e he hh
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨y,_,hxy⟩ := Finset.mem_image.mp hh
    have h₁ : y.val = f x := congrArg Prod.fst hxy
    have h₂ : f y = x.val := congrArg Prod.snd hxy
    have hlt := (hf y).2
    rw [h₁,h₂] at hlt
    exact hlt.asymm (hf x).2

theorem dgSumDegree {V : Type} [Fintype V] (G : SimpleGraph V) (hc : G.Preconnected)
    (a : V) :
    2 * (Fintype.card V-1) ≤ ∑ v, (dgNbrs G v).card := by
  classical
  obtain ⟨E,he,hG,hns⟩ := dgRootEdges G hc a
  let E' := E.image Prod.swap
  have hi : Function.Injective (@Prod.swap V V) := fun _ _ h => by simpa using congrArg Prod.swap h
  have dis : Disjoint E E' := Finset.disjoint_left.mpr (by
    intro p hp hh
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hh
    exact hns r hr hp)
  have incl : E ∪ E' ⊆ dgArcs G := by
    intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hp with h|h
    · exact hG p h
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (hG q hq).symm
  have h := Finset.card_le_card incl
  rw [Finset.card_union_of_disjoint dis,show E'.card = E.card from Finset.card_image_of_injective E hi,
    he,dgArcs_card] at h
  omega

theorem dgDegree_image {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hi : Function.Injective f) (he : ∀ {i j}, G.Adj i j → H.Adj (f i) (f j)) (x : V) :
    (dgNbrs G x).card ≤ (dgNbrs H (f x)).card := by
  classical
  rw [← Finset.card_image_of_injective (dgNbrs G x) hi]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he (Finset.mem_filter.mp hj).2⟩

open Classical in
theorem dgOffDiag (Q : CoxFactor) (i j : Q.B) (hij : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤
       (if (coxeterGraph Q.M).Adj i j then -(1/2:ℝ) else 0) := by
  classical
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases h2 : Q.M i j = 2
  · have hn : ¬ (coxeterGraph Q.M).Adj i j := by
      intro ha
      rcases (SimpleGraph.fromRel_adj _ i j).mp ha with ⟨_,h|h⟩
      · exact h h2
      · exact h (by rw [Q.M.symmetric]; exact h2)
    rw [if_neg hn,h2]
    norm_num [Real.cos_pi_div_two]
  · have ha : (coxeterGraph Q.M).Adj i j := (SimpleGraph.fromRel_adj _ i j).mpr ⟨hij,Or.inl h2⟩
    have h0 := F16.Glue.coxeterMatrix_ne_zero Q.cs i j
    have h1 := Q.M.off_diagonal i j hij
    have h3 : (3:ℝ) ≤ Q.M i j := by exact_mod_cast (show 3 ≤ Q.M i j by omega)
    have hpos : (0:ℝ) < Q.M i j := by linarith
    have hθ : Real.pi / (Q.M i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
    have hπ := Real.pi_pos
    have hcos := Real.strictAntiOn_cos.antitoneOn
      (show Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩)
      (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith⟩) hθ
    rw [Real.cos_pi_div_three] at hcos
    rw [if_pos ha]
    linarith

theorem dgGramPos (Q : CoxFactor) (x : Q.B → ℝ) (a : Q.B) (hxa : x a ≠ 0) :
    0 < ∑ i, ∑ j, x i * x j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) := by
  classical
  let w : Q.B →₀ ℝ := ∑ i, x i • simpleRoot i
  have hwa : w a = x a := by
    simp [w,simpleRoot,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply]
  have hn : w ≠ 0 := by intro h; apply hxa; rw [← hwa,h]; rfl
  have hp := F16.Glue.geometricForm_pos Q.cs w hn
  change 0 < F16.CoxeterMatrix.geometricForm Q.M w w at hp
  have hform : F16.CoxeterMatrix.geometricForm Q.M w w =
      ∑ i, ∑ j, x i*x j*F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) := by
    dsimp only [w]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [F16.Glue.geometricForm_comm (simpleRoot j) (simpleRoot i)]
    ring
  rwa [hform] at hp

theorem dgBranch_budget (Q : CoxFactor) {a b : Q.B}
    (ha : 3 ≤ (dgNbrs (coxeterGraph Q.M) a).card) (hb : 3 ≤ (dgNbrs (coxeterGraph Q.M) b).card)
    (hcoll : a = b → 4 ≤ (dgNbrs (coxeterGraph Q.M) a).card) : False := by
  classical
  let G := coxeterGraph Q.M
  let d (i : Q.B) := (dgNbrs G i).card
  let l (i : Q.B) : ℝ := if d i = 1 then 1 else 0
  let x (i : Q.B) : ℝ := 2-l i
  let e (i j : Q.B) : ℝ := if G.Adj i j then 1 else 0
  let A i j := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j)
  change 3 ≤ d a at ha
  change 3 ≤ d b at hb
  have hpre : G.Preconnected := Q.irr.2.preconnected
  have hdeg (i : Q.B) : 0 < d i := by
    by_cases h : i = a
    · subst i; omega
    obtain ⟨p⟩ := hpre i a
    cases p with
    | nil => exact (h rfl).elim
    | cons adj p => exact Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩⟩
  have hx (i : Q.B) : 0 < x i := by dsimp [x,l]; split <;> norm_num
  have hEL (i) : (∑ j, e i j) = (d i : ℝ) := by
    have hh := dgCount (Finset.univ : Finset Q.B) (G.Adj i)
    change (∑ j, if G.Adj i j then (1:ℝ) else 0) = _
    exact_mod_cast hh.symm
  have hsum := dgSumDegree G hpre a
  have hD : 2*(Fintype.card Q.B) ≤ (∑ i, d i)+2 := by
    change 2*(Fintype.card Q.B-1) ≤ ∑ i, d i at hsum
    omega
  have hD' : 2*(Fintype.card Q.B : ℝ) ≤ (∑ i, (d i : ℝ))+2 := by exact_mod_cast hD
  have h₁ (i : Q.B) :
      2-l i+(if i=a then (1:ℝ) else 0)+(if i=b then (1:ℝ) else 0) ≤ d i := by
    have hd1 := hdeg i
    by_cases hi : i = a
    · subst i
      by_cases heq : a = b
      · subst b
        have h4 := hcoll rfl
        change 4 ≤ d a at h4
        simp [l,show d a ≠ 1 by omega]; exact_mod_cast h4
      · simp [l,heq,show d a ≠ 1 by omega]; exact_mod_cast ha
    by_cases hj : i = b
    · subst i; simp [l,hi,show d b ≠ 1 by omega]; exact_mod_cast hb
    by_cases hd : d i = 1
    · simp [l,hi,hj,hd] <;> norm_num
    · simp [l,hi,hj,hd]; exact_mod_cast (show 2 ≤ d i by omega)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  have hentry (i j : Q.B) :
      2*(x i*x j*A i j) ≤ (if i=j then 8-6*l i else 0) - 4*e i j + 2*l i*e i j + 2*l j*e i j := by
    by_cases heq : i=j
    · subst j
      have hd := F16.Glue.geometricForm_simpleRoot_self (M := Q.M) i
      have hnn : ¬ G.Adj i i := fun h => G.ne_of_adj h rfl
      by_cases hx : d i=1 <;> simp [x,l,hx,A,hd,e,hnn] <;> norm_num
    · have hu := dgOffDiag Q i j heq
      change A i j ≤ (if G.Adj i j then -(1/2:ℝ) else 0) at hu
      by_cases hij : G.Adj i j <;> by_cases hi : d i = 1 <;> by_cases hj : d j = 1 <;>
        simp [e,hij,x,l,heq,hi,hj] at hu ⊢ <;> linarith
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hentry i j))
  have hdiag (i : Q.B) : (∑ j : Q.B, if i=j then 8-6*l i else 0) = 8-6*l i := by simp
  have hrow (i : Q.B) : (∑ j, 2*l i * e i j) = 2*l i := by
    rw [← Finset.mul_sum,hEL]
    by_cases hi : d i = 1 <;> simp [l,hi]
  have hcol : (∑ i, ∑ j, 2*l j * e i j) = ∑ i, 2*l i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    refine Eq.trans ?_ (hrow i)
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [e]
    rw [G.adj_comm j i]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hdiag,hrow] at hle
  rw [hcol] at hle
  simp only [← Finset.mul_sum,hEL, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hle
  have hpos := dgGramPos Q x a (hx a).ne'
  change 0 < ∑ i, ∑ j, x i*x j*A i j at hpos
  linarith

theorem dgBranch_unique (Q : CoxFactor) {a b : Q.B}
    (ha : 3 ≤ (dgNbrs (coxeterGraph Q.M) a).card) (hb : 3 ≤ (dgNbrs (coxeterGraph Q.M) b).card) : a = b := by
  by_contra hn
  exact dgBranch_budget Q ha hb (fun h => (hn h).elim)

theorem perm_matrix {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T) (i j : m.M) :
    Q.M (m.perm i).val (m.perm j).val = Q.M i.val j.val := by
  have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs
    (F16.longest Q.cs (m.M : Set Q.B)) (simpleRoot i.val) (simpleRoot j.val)
  change F16.CoxeterMatrix.geometricForm Q.M (grp Q _ _) (grp Q _ _) = _ at hh
  rw [m.opp,m.opp] at hh
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hh
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,F16.Glue.geometricForm_simpleRoot_simpleRoot,neg_inj] at hh
  have angle (i j : Q.B) : Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi := by
    have h : 1 ≤ Q.M i j := Nat.one_le_iff_ne_zero.mpr (F16.Glue.coxeterMatrix_ne_zero Q.cs i j)
    have hd : (1 : ℝ) ≤ Q.M i j := by exact_mod_cast h
    exact ⟨by positivity,div_le_self Real.pi_pos.le hd⟩
  have he := Real.strictAntiOn_cos.injOn (angle _ _) (angle _ _) hh
  have h₁ : (Q.M (m.perm i).val (m.perm j).val : ℝ) ≠ 0 := by exact_mod_cast F16.Glue.coxeterMatrix_ne_zero Q.cs _ _
  have h₂ : (Q.M i.val j.val : ℝ) ≠ 0 := by exact_mod_cast F16.Glue.coxeterMatrix_ne_zero Q.cs _ _
  have he' := (mul_left_cancel₀ Real.pi_ne_zero ((div_eq_div_iff h₁ h₂).mp he)).symm
  exact_mod_cast he'

theorem perm_adj {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T) {i j : m.M}
    (h : (coxeterGraph Q.M).Adj i.val j.val) :
    (coxeterGraph Q.M).Adj (m.perm i).val (m.perm j).val := by
  obtain ⟨hne,hb⟩ := (SimpleGraph.fromRel_adj _ _ _).mp h
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨fun he => hne (congrArg Subtype.val (m.perm.injective (Subtype.ext he))),?_⟩
  simpa only [perm_matrix m] using hb

theorem swap_every {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T) (hs : ¬ SameColour Q m)
    (i : m.M) : Q.chi.colour (m.perm i).val ≠ Q.chi.colour i.val := by
  let G := (coxeterGraph Q.M).induce (m.M : Set Q.B)
  let cf (j : m.M) := Q.chi.colour (m.perm j).val
  let cg (j : m.M) := Q.chi.colour j.val
  have edge {a b : m.M} (h : G.Adj a b) : cf a = cg a ↔ cf b = cg b := by
    have h₁ : cf a ≠ cf b := F16.Glue.colour_ne_of_adj Q.chi (perm_adj m h)
    have h₂ : cg a ≠ cg b := F16.Glue.colour_ne_of_adj Q.chi h
    cases ha : cf a <;> cases hb : cf b <;> cases h'a : cg a <;> cases h'b : cg b <;> simp_all
  have path {a b : m.M} (p : G.Walk a b) : cf a = cg a ↔ cf b = cg b := by
    induction p with
    | nil => rfl
    | cons adj _ ih => exact (edge adj).trans ih
  exact fun he => hs (fun j => (path (m.hM.preconnected i j).some).1 he)

theorem deg_two {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T) (hs : ¬ SameColour Q m)
    (i : m.M) : (dgNbrs ((coxeterGraph Q.M).induce (m.M : Set Q.B)) i).card ≤ 2 := by
  let G := (coxeterGraph Q.M).induce (m.M : Set Q.B)
  have h₁ := dgDegree_image G (coxeterGraph Q.M) (fun a : m.M => a.val) Subtype.val_injective (fun h => h) i
  have h₂ := dgDegree_image G (coxeterGraph Q.M) (fun a : m.M => (m.perm a).val) (Subtype.val_injective.comp m.perm.injective)
    (fun h => perm_adj m h) i
  by_contra! h
  change 2 < (dgNbrs G i).card at h
  have he : (m.perm i).val = i.val := dgBranch_unique Q (by omega) (by omega)
  exact swap_every m hs i (congrArg Q.chi.colour he)

theorem leaf_exists {Q : CoxFactor} (M : Finset Q.B) (a : M) :
    ∃ i : M, (dgNbrs ((coxeterGraph Q.M).induce (M : Set Q.B)) i).card ≤ 1 := by
  classical
  let G := (coxeterGraph Q.M).induce (M : Set Q.B)
  let A (i j : M) := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i.val) (simpleRoot j.val)
  let e (i j : M) : ℝ := if G.Adj i j then 1 else 0
  have hE (i : M) : (∑ j, e i j) = ((dgNbrs G i).card : ℝ) := by
    change (∑ j, if G.Adj i j then (1:ℝ) else 0) = _
    exact_mod_cast (dgCount (Finset.univ : Finset M) (G.Adj i)).symm
  have bound (i j : M) : 2*A i j ≤ (if i=j then 2 else 0) - e i j := by
    by_cases hij : i=j
    · subst j
      have hn : ¬G.Adj i i := fun h => G.ne_of_adj h rfl
      simp [A,e,F16.Glue.geometricForm_simpleRoot_self,hn]
    · have hh := dgOffDiag Q i.val j.val (fun he => hij (Subtype.ext he))
      change A i j ≤ (if G.Adj i j then _ else _) at hh
      by_cases hed : G.Adj i j <;> simp [hij,e,hed] at hh ⊢ <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound i j))
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hE,← Finset.mul_sum] at hsum
  let w := ∑ i : M, (simpleRoot i.val : Q.B →₀ ℝ)
  have hw : w a.val = 1 := by
    simp [w,simpleRoot,Finsupp.finsetSum_apply,Finsupp.single_apply,Subtype.coe_inj]
  have hp := F16.Glue.geometricForm_pos Q.cs w (by intro hz; rw [hz] at hw; norm_num at hw)
  change 0 < F16.CoxeterMatrix.geometricForm Q.M w w at hp
  simp only [w,map_sum,LinearMap.sum_apply] at hp
  by_contra! h
  have lo : (∑ _ : M, (2:ℝ)) ≤ ∑ i : M, ((dgNbrs G i).card : ℝ) :=
    Finset.sum_le_sum fun i _ => by exact_mod_cast (show 2 ≤ (dgNbrs G i).card from h i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
  dsimp only [A] at hsum
  rw [Finset.sum_comm] at hp
  linarith

theorem at_most_two {V : Type} [Fintype V] (G : SimpleGraph V) {a b c x : V}
    (hd : (dgNbrs G a).card ≤ 2) (hb : G.Adj a b) (hc : G.Adj a c) (hx : G.Adj a x)
    (hne : b ≠ c) : x = b ∨ x = c := by
  classical
  by_contra! hn
  have hs : ({x,b,c} : Finset V) ⊆ dgNbrs G a := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp_all [dgNbrs]
  have h := Finset.card_le_card hs
  simp [hn.1,hn.2,hne] at h
  omega

theorem at_most_one {V : Type} [Fintype V] (G : SimpleGraph V) {a b x : V}
    (hd : (dgNbrs G a).card ≤ 1) (hb : G.Adj a b) (hx : G.Adj a x) : x = b := by
  classical
  by_contra hn
  have hs : ({x,b} : Finset V) ⊆ dgNbrs G a := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp_all [dgNbrs]
  have h := Finset.card_le_card hs
  simp [hn] at h
  omega

def Enumeration {V : Type} (G : SimpleGraph V) (a : V) (n : ℕ) (f : Fin n → V) :=
  Function.Injective f ∧ (∀ i, i.val = 0 → f i = a) ∧ ∀ i j, i.val + 1 = j.val → G.Adj (f i) (f j)

theorem extend_enum {V : Type} {G : SimpleGraph V} {a b : V} {m : ℕ} {f : Fin (m+1) → V}
    (hf : Enumeration G a (m+1) f) (hb : G.Adj (f (Fin.last m)) b)
    (hn : b ∉ Set.range f) : ∃ g, Enumeration G a (m+2) g := by
  let g (i : Fin (m+2)) := if h : i.val < m+1 then f ⟨i.val,h⟩ else b
  have ne (i : Fin (m+1)) : f i ≠ b := fun h => hn ⟨i,h⟩
  refine ⟨g,?_,?_,?_⟩
  · intro i j hij
    by_cases hi : i.val < m+1 <;> by_cases hj : j.val < m+1 <;> simp only [g,hi,hj,dif_pos,dif_neg] at hij
    · exact Fin.ext (congrArg (fun a : Fin (m+1) => a.val) (hf.1 hij))
    · exact (ne _ hij).elim
    · exact (ne _ hij.symm).elim
    · exact Fin.ext (by omega)
  · intro i hi
    have hlt : i.val < m+1 := by omega
    exact (dif_pos hlt).trans (hf.2.1 _ hi)
  · intro i j hij
    have hi : i.val < m+1 := by omega
    by_cases hj : j.val < m+1
    · simpa only [g,dif_pos hi,dif_pos hj] using hf.2.2 ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    · have he : (⟨i.val,hi⟩ : Fin (m+1)) = Fin.last m := Fin.ext (by simp; omega)
      simpa only [g,dif_pos hi,dif_neg hj,he] using hb

theorem path_enum {V : Type} [Fintype V] (G : SimpleGraph V) (a : V)
    (hc : G.Preconnected) (hleaf : (dgNbrs G a).card ≤ 1) (hdeg : ∀ v, (dgNbrs G v).card ≤ 2) :
    ∃ n, ∃ f : Fin n ≃ V, ∀ i j, G.Adj (f i) (f j) ↔ i.val+1 = j.val ∨ j.val+1 = i.val := by
  classical
  let S := (Finset.range (Fintype.card V+1)).filter fun n => ∃ f, Enumeration G a n f
  have mem {n} {f : Fin n → V} (h : Enumeration G a n f) : n ∈ S := by
    have hn := Fintype.card_le_of_injective _ h.1
    rw [Fintype.card_fin] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),f,h⟩
  have ho : Enumeration G a 1 (fun _ => a) :=
    ⟨fun i j _ => Subsingleton.elim i j,fun _ _ => rfl,fun i j hij => by omega⟩
  obtain ⟨n,hm,htop⟩ := Finset.exists_max_image S id ⟨1,mem ho⟩
  obtain ⟨f,hf⟩ := (Finset.mem_filter.mp hm).2
  have hn : 1 ≤ n := htop _ (mem ho)
  obtain _ | m := n
  · omega
  let first : Fin (m+1) := 0
  have ha : f first = a := hf.2.1 first rfl
  have hnext {i : Fin (m+1)} (h : i.val < m) {x : V} (hx : G.Adj (f i) x) :
      x = f ⟨i.val+1,by omega⟩ ∨ ∃ j, x = f j ∧ j.val + 1 = i.val := by
    let k : Fin (m+1) := ⟨i.val+1,by omega⟩
    have hk := hf.2.2 i k rfl
    by_cases hi : i.val = 0
    · have hi' := hf.2.1 i hi
      exact Or.inl (at_most_one G (hi' ▸ hleaf) hk hx)
    · let j : Fin (m+1) := ⟨i.val-1,by omega⟩
      have hj : j.val + 1 = i.val := by dsimp [j]; omega
      have hj' := (hf.2.2 j i hj).symm
      have hne : f k ≠ f j := by
        intro h'
        have hh := congrArg Fin.val (hf.1 h')
        dsimp [k,j] at hh
        omega
      rcases at_most_two G (hdeg _) hk hj' hx hne with hh | hh
      · exact Or.inl hh
      · exact Or.inr ⟨j,hh,hj⟩
  have closed {i : Fin (m+1)} {x : V} (h : G.Adj (f i) x) : x ∈ Set.range f := by
    by_cases hi : i.val < m
    · rcases hnext hi h with rfl | ⟨j,rfl,_⟩ <;> exact ⟨_,rfl⟩
    · have he : i = Fin.last m := Fin.ext (by simp; omega)
      by_contra hn
      obtain ⟨g,hg⟩ := extend_enum hf (he ▸ h) hn
      have hh : m+2 ≤ m+1 := htop _ (mem hg)
      omega
  have all {u v : V} (p : G.Walk u v) (h : u ∈ Set.range f) : v ∈ Set.range f := by
    induction p with
    | nil => exact h
    | cons e _ ih => obtain ⟨i,rfl⟩ := h; exact ih (closed e)
  have sur (x : V) : x ∈ Set.range f := all (hc a x).some ⟨first,ha⟩
  let e := Equiv.ofBijective f ⟨hf.1,sur⟩
  refine ⟨m+1,e,?_⟩
  intro i j
  change G.Adj (f i) (f j) ↔ _
  have ord {i j : Fin (m+1)} (hij : i.val < j.val) (h : G.Adj (f i) (f j)) : i.val+1 = j.val := by
    rcases hnext (by omega : i.val < m) h with h' | ⟨k,h',hk⟩
    · exact (congrArg Fin.val (hf.1 h')).symm
    · have hh := congrArg Fin.val (hf.1 h')
      omega
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with hh | hh | hh
    · exact Or.inl (ord hh h)
    · exact (G.ne_of_adj h (congrArg f (Fin.ext hh))).elim
    · exact Or.inr (ord hh h.symm)
  · rintro (h | h)
    · exact hf.2.2 _ _ h
    · exact (hf.2.2 _ _ h).symm

/-- A connected swapping component has equally many nodes of the two colours. -/
theorem even_card {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T)
    (hs : ¬ SameColour Q m) : Even (Fintype.card m.M) := by
  classical
  let c (i : m.M) := Q.chi.colour i.val
  let S := Finset.univ.filter (fun i : m.M => c i = true)
  have hdiff (i : m.M) := swap_every m hs i
  have him : S.image m.perm = Finset.univ \ S := by
    ext i
    simp only [Finset.mem_image,Finset.mem_sdiff,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩ hh
      exact hdiff j (((Finset.mem_filter.mp hh).2).trans (Finset.mem_filter.mp hj).2.symm)
    · intro h
      refine ⟨m.perm.symm i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,m.perm.apply_symm_apply i⟩
      have hn : c i ≠ true := fun hi => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      have hp := hdiff (m.perm.symm i)
      change c (m.perm (m.perm.symm i)) ≠ c (m.perm.symm i) at hp
      rw [m.perm.apply_symm_apply] at hp
      cases hf : c i <;> cases hg : c (m.perm.symm i) <;> simp_all
  have hcard := congrArg Finset.card him
  rw [Finset.card_image_of_injective _ m.perm.injective] at hcard
  have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ] at ht
  exact ⟨S.card,by omega⟩

theorem weighted_path {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T)
    (hs : ¬ SameColour Q m) :
    ∃ r, ∃ e : Fin (2*r) ≃ m.M, ∀ i j, (coxeterGraph Q.M).Adj (e i).val (e j).val ↔
      i.val+1=j.val ∨ j.val+1=i.val := by
  classical
  let G := (coxeterGraph Q.M).induce (m.M : Set Q.B)
  obtain ⟨a,ha⟩ := leaf_exists m.M ⟨m.s,m.hsin⟩
  obtain ⟨n,f,hf⟩ := path_enum G a m.hM.preconnected ha (deg_two m hs)
  obtain ⟨r,hr⟩ := even_card m hs
  have hn := Fintype.card_congr f
  rw [Fintype.card_fin] at hn
  change n = Fintype.card m.M at hn
  change Fintype.card m.M = r+r at hr
  obtain rfl : n = 2*r := by omega
  exact ⟨r,f,hf⟩

theorem gram_nonpos {Q : CoxFactor} {i j : Q.B} (h : i ≠ j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤ 0 := by
  have hh := dgOffDiag Q i j h
  split at hh <;> linarith

theorem heavy_bound (Q : CoxFactor) (i j : Q.B) (h : 4 ≤ Q.M i j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤ -(Real.sqrt 2 / 2) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hh : (4:ℝ) ≤ Q.M i j := by exact_mod_cast h
  have hp : (0:ℝ) < Q.M i j := by linarith
  have ha : Real.pi / (Q.M i j : ℝ) ≤ Real.pi / 4 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩)
    (show Real.pi / 4 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩) ha
  rw [Real.cos_pi_div_four] at hc
  linarith

theorem very_heavy (Q : CoxFactor) (i j : Q.B) (h : 5 ≤ Q.M i j) :
    F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot j) ≤ -(3/4:ℝ) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hh : (5:ℝ) ≤ Q.M i j := by exact_mod_cast h
  have hp : (0:ℝ) < Q.M i j := by linarith
  have ha : Real.pi / (Q.M i j : ℝ) ≤ Real.pi / 5 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hh
  have hc := Real.strictAntiOn_cos.antitoneOn
    (show Real.pi / (Q.M i j : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩)
    (show Real.pi / 5 ∈ Set.Icc 0 Real.pi from ⟨by positivity,by linarith [Real.pi_pos]⟩) ha
  rw [Real.cos_pi_div_five] at hc
  have hb : (2:ℝ) ≤ Real.sqrt 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  linarith

theorem gram_obstruction {V : Type} [Fintype V] [DecidableEq V] (Q : CoxFactor)
    (f : V → Q.B) (hf : Function.Injective f) (c : V → ℝ) (hp : ∀ i, 0 < c i) (a : V)
    (hr : ∀ i, ∑ j, c j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j)) ≤ 0) :
    False := by
  classical
  let x := ∑ j, c j • simpleRoot (f j)
  have hx : x (f a) = c a := by
    simp [x,simpleRoot,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.single_apply,hf.eq_iff]
  have ha := hp a
  have hne : x ≠ 0 := by intro hh; rw [hh] at hx; change 0 = c a at hx; linarith
  have H := F16.Glue.geometricForm_pos Q.cs x hne
  change 0 < F16.CoxeterMatrix.geometricForm Q.M x x at H
  have h : F16.CoxeterMatrix.geometricForm Q.M x x ≤ 0 := by
    dsimp only [x]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_nonpos
    intro i _
    have hr' := hr i
    simp only [F16.Glue.geometricForm_comm (simpleRoot (f i))] at hr'
    exact mul_nonpos_of_nonneg_of_nonpos (hp i).le hr'
  linarith

theorem row_cut {V : Type} [Fintype V] [DecidableEq V] (Q : CoxFactor) (f : V → Q.B)
    (hf : Function.Injective f) (c : V → ℝ) (hc : ∀ j, 0 ≤ c j) (i : V) (S : Finset V) (hi : i ∈ S) :
    ∑ j, c j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j)) ≤
      ∑ j ∈ S, c j * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j)) := by
  apply Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
  intro j _ hj
  exact mul_nonpos_of_nonneg_of_nonpos (hc j) (gram_nonpos (hf.ne (fun he => hj (he ▸ hi))))

theorem no_two_heavy {Q : CoxFactor} (n : ℕ) (f : Fin (n+3) → Q.B) (hf : Function.Injective f)
    (hpath : ∀ i j, i.val+1=j.val → (coxeterGraph Q.M).Adj (f i) (f j))
    (hL : 4 ≤ Q.M (f 0) (f 1))
    (hR : 4 ≤ Q.M (f ⟨n+1,by omega⟩) (f (Fin.last (n+2)))) : False := by
  classical
  let N := n+2
  let c (i : Fin (n+3)) : ℝ := if i.val = 0 ∨ i.val = N then 1 else Real.sqrt 2
  let B (i j : Fin (n+3)) := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j))
  have cp (i) : 0 < c i := by dsimp [c]; split <;> positivity
  have hdiag (i) : B i i = 1 := F16.Glue.geometricForm_simpleRoot_self _
  have hs (i j) : B i j = B j i := F16.Glue.geometricForm_comm _ _
  have hl := heavy_bound Q _ _ hL
  have hr := heavy_bound Q _ _ hR
  let last : Fin (n+3) := Fin.last (n+2)
  let prev : Fin (n+3) := ⟨n+1,by omega⟩
  change B 0 1 ≤ _ at hl
  change B prev last ≤ _ at hr
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rootpos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)
  have hsmall {i j : Fin (n+3)} (hi : i.val+1=j.val) : B i j ≤ -(1/2:ℝ) := by
    have ha := hpath i j hi
    have h := dgOffDiag Q (f i) (f j) ((coxeterGraph Q.M).ne_of_adj ha)
    rwa [if_pos ha] at h
  apply gram_obstruction Q f hf c cp 0
  intro i
  change ∑ j, c j * B i j ≤ 0
  by_cases hi0 : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi0
    have h := row_cut Q f hf c (fun i => (cp i).le) 0 ({0,1} : Finset (Fin (n+3))) (by simp)
    change ∑ j, c j * B 0 j ≤ _ at h
    have hz : (0 : Fin (n+3)) ≠ 1 := by intro he; have hh := congrArg Fin.val he; simp at hh
    have c0 : c 0 = 1 := by simp [c]
    have c1 : c 1 = Real.sqrt 2 := by simp [c,N]
    apply h.trans
    change ∑ j ∈ ({0,1} : Finset (Fin (n+3))), c j * B 0 j ≤ 0
    simp only [Finset.sum_insert (by simp : (0 : Fin (n+3)) ∉ ({1} : Finset (Fin (n+3)))), Finset.sum_singleton,hdiag,c0,c1]
    nlinarith [mul_le_mul_of_nonneg_left hl rootpos.le]
  by_cases hiN : i.val = N
  · obtain rfl : i = last := Fin.ext hiN
    have hne : last ≠ prev := by intro he; have hh := congrArg Fin.val he; dsimp [prev,last] at hh; omega
    have h := row_cut Q f hf c (fun i => (cp i).le) last ({last,prev} : Finset _) (by simp)
    apply h.trans
    change ∑ j ∈ ({last,prev} : Finset _), c j * B last j ≤ 0
    have cN : c last = 1 := by simp [c,last,N]
    have cpv : c prev = Real.sqrt 2 := by simp [c,prev,N]
    simp only [Finset.sum_insert (by simpa using hne : last ∉ ({prev} : Finset _)),Finset.sum_singleton,hdiag,cN,cpv]
    rw [hs last prev]
    nlinarith [mul_le_mul_of_nonneg_left hr rootpos.le]
  · let j : Fin (n+3) := ⟨i.val-1,by omega⟩
    let k : Fin (n+3) := ⟨i.val+1,by dsimp [N] at hiN; omega⟩
    have hj : j.val+1=i.val := by dsimp [j]; omega
    have hk : i.val+1=k.val := rfl
    have cij : i ≠ j := fun he => by have hh := congrArg Fin.val he; omega
    have cik : i ≠ k := fun he => by have hh := congrArg Fin.val he; omega
    have cjk : j ≠ k := fun he => by have hh := congrArg Fin.val he; omega
    have ci : c i = Real.sqrt 2 := if_neg (not_or.mpr ⟨hi0,hiN⟩)
    have bleft : c j * B i j ≤ -(Real.sqrt 2/2) := by
      rw [hs i j]
      by_cases h0 : j.val = 0
      · have hj0 : j = (0 : Fin (n+3)) := Fin.ext h0
        have hi : i = 1 := Fin.ext (by rw [h0] at hj; simpa using hj.symm)
        rw [hj0,hi]; simpa [c] using hl
      · have hn : j.val ≠ N := by dsimp [N]; omega
        rw [show c j = Real.sqrt 2 from if_neg (not_or.mpr ⟨h0,hn⟩)]
        linarith [mul_le_mul_of_nonneg_left (hsmall hj) rootpos.le]
    have bright : c k * B i k ≤ -(Real.sqrt 2/2) := by
      by_cases hN : k.val = N
      · have hk2 : k = last := Fin.ext hN
        have hip : i = prev := Fin.ext (by dsimp [N] at hN; dsimp [prev]; omega)
        rw [hk2,hip]; simpa [c,last,N] using hr
      · have h0 : k.val ≠ 0 := by omega
        rw [show c k = Real.sqrt 2 from if_neg (not_or.mpr ⟨h0,hN⟩)]
        linarith [mul_le_mul_of_nonneg_left (hsmall hk) rootpos.le]
    have h := row_cut Q f hf c (fun i => (cp i).le) i ({i,j,k} : Finset _) (by simp)
    apply h.trans
    change ∑ a ∈ ({i,j,k} : Finset _), c a * B i a ≤ 0
    simp only [Finset.sum_insert (by simp [cij,cik] : i ∉ ({j,k} : Finset _)),
      Finset.sum_insert (by simp [cjk] : j ∉ ({k} : Finset _)),Finset.sum_singleton,ci,hdiag]
    linarith

theorem uniq_heavy {Q : CoxFactor} {n : ℕ} (f : Fin n → Q.B) (hf : Function.Injective f)
    (ha : ∀ i j, i.val+1=j.val → (coxeterGraph Q.M).Adj (f i) (f j))
    {i j k l : Fin n} (hij : i.val+1=j.val) (hkl : k.val+1=l.val)
    (h₁ : 4 ≤ Q.M (f i) (f j)) (h₂ : 4 ≤ Q.M (f k) (f l)) : i = k := by
  have ordered {i j k l : Fin n} (hi : i.val+1=j.val) (hk : k.val+1=l.val)
      (hm : i.val < k.val) (h₁ : 4 ≤ Q.M (f i) (f j)) (h₂ : 4 ≤ Q.M (f k) (f l)) : False := by
    let t := k.val-i.val-1
    have ht : i.val+t+1 = k.val := by dsimp [t]; omega
    let shift (p : Fin (t+3)) : Fin n := ⟨i.val + p.val,by omega⟩
    have inj : Function.Injective shift := by intro a b h; have he := congrArg Fin.val h; dsimp [shift] at he; omega
    have hi0 : shift 0 = i := Fin.ext (by simp [shift])
    have hi1 : shift 1 = j := Fin.ext (by simpa [shift] using hi)
    have hk1 : shift ⟨t+1,by omega⟩ = k := Fin.ext (by dsimp [shift]; omega)
    have hk2 : shift (Fin.last (t+2)) = l := Fin.ext (by dsimp [shift]; omega)
    apply no_two_heavy t (f ∘ shift) (hf.comp inj)
    · intro a b h
      apply ha
      change i.val + a.val + 1 = i.val + b.val
      omega
    · simpa only [Function.comp_apply,hi0,hi1] using h₁
    · simpa only [Function.comp_apply,hk1,hk2] using h₂
  apply Fin.ext
  rcases lt_trichotomy i.val k.val with h | h | h
  · exact (ordered hij hkl h h₁ h₂).elim
  · exact h
  · exact (ordered hkl hij h h₂ h₁).elim

theorem no_odd_heavy_internal {Q : CoxFactor} (f : Fin 4 → Q.B) (hf : Function.Injective f)
    (h₀ : (coxeterGraph Q.M).Adj (f 0) (f 1)) (h₁ : 5 ≤ Q.M (f 1) (f 2))
    (h₂ : (coxeterGraph Q.M).Adj (f 2) (f 3)) : False := by
  classical
  let c (i : Fin 4) : ℝ := if i = 1 ∨ i = 2 then 2 else 1
  let B (i j : Fin 4) := F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (f i)) (simpleRoot (f j))
  have diag (i : Fin 4) : B i i = 1 := F16.Glue.geometricForm_simpleRoot_self _
  have ns (i j : Fin 4) (h : i ≠ j) : B i j ≤ 0 := gram_nonpos (hf.ne h)
  have symm (i j : Fin 4) : B i j = B j i := F16.Glue.geometricForm_comm _ _
  have b01 := dgOffDiag Q _ _ ((coxeterGraph Q.M).ne_of_adj h₀)
  have b23 := dgOffDiag Q _ _ ((coxeterGraph Q.M).ne_of_adj h₂)
  rw [if_pos h₀] at b01
  rw [if_pos h₂] at b23
  change B 0 1 ≤ _ at b01
  change B 2 3 ≤ _ at b23
  have b12 : B 1 2 ≤ -(3/4:ℝ) := very_heavy Q _ _ h₁
  apply gram_obstruction Q f hf c (by intro i; unfold c; split <;> norm_num) 0
  intro i
  change ∑ j, c j * B i j ≤ 0
  fin_cases i <;> simp [Fin.sum_univ_four,c,diag] <;>
    linarith [ns 0 2 (by decide),ns 0 3 (by decide),ns 1 3 (by decide),
      symm 0 1,symm 2 0,symm 3 0,symm 2 1,symm 3 1,symm 3 2]

theorem no_cut_conj (Q : CoxFactor) (M : Finset Q.B) (c : M → Bool)
    (hc : ∀ i j : M, c i ≠ c j → Even (Q.M i.val j.val)) (w : Q.G) (hw : w ∈ parabolic Q.cs (M : Set Q.B))
    (a b : M) (he : w * Q.cs.simple a.val * w⁻¹ = Q.cs.simple b.val) : c a = c b := by
  classical
  obtain ⟨H,inst,N,cs,ι,hM,hgen,hinj⟩ := F53.EmbApi.restrict_embed Q.cs M
  letI : Group H := inst
  have hsub : parabolic Q.cs (M : Set Q.B) ≤ ι.range := by
    intro x hx
    change x ∈ Subgroup.closure (Q.cs.simple '' (M : Set Q.B)) at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i,hi,rfl⟩ := hx; exact ⟨cs.simple ⟨i,hi⟩,hgen _⟩
    | one => exact ι.range.one_mem
    | mul x y _ _ hx hy => exact ι.range.mul_mem hx hy
    | inv x _ hx => exact ι.range.inv_mem hx
  obtain ⟨v,rfl⟩ := hsub hw
  have eqv : v*cs.simple a*v⁻¹ = cs.simple b := by
    apply hinj
    simpa only [map_mul,map_inv,hgen] using he
  let sign (i : M) : ℤ := if c i then -1 else 1
  have hlift : N.IsLiftable sign := by
    intro i j
    by_cases h : c i = c j
    · cases hj : c j <;> simp [sign,h,hj]
    · have ev : Even (N i j) := hM i j ▸ hc i j h
      cases hi : c i <;> cases hj : c j <;> simp_all [sign,ev.neg_one_pow]
  let char := cs.lift ⟨sign,hlift⟩
  have hs (i : M) : char (cs.simple i) = sign i := cs.lift_apply_simple hlift i
  have eqs : sign a = sign b := by
    have hh := congrArg char eqv
    rw [map_mul,map_mul,hs,hs] at hh
    calc
      sign a = sign a * (char v * char v⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← hh]; ring
  by_contra h
  cases ha : c a <;> cases hb : c b <;> simp_all [sign]

theorem opposition_conjugate {Q : CoxFactor} {L T : Finset Q.B} (m : MoveData Q L T) (a : m.M) :
    let w := F16.longest Q.cs (m.M : Set Q.B)
    w * Q.cs.simple a.val * w⁻¹ = Q.cs.simple (m.perm a).val := by
  let j := (m.perm a).val
  have hj : grp Q (Q.cs.simple j) (simpleRoot j) = -simpleRoot j := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_simple_apply,F16.Glue.geometricForm_simpleRoot_self]
    simp [two_smul]
  have h := (m.opp a).trans hj.symm
  simpa [j] using F16.Glue.conj_eq_of_root_eq Q.cs h

theorem swapped_edge_interior {n : ℕ} (hnum : 2 < n) (p : Equiv.Perm (Fin n))
    (hp : ∀ i j, i.val+1=j.val → (p i).val+1=(p j).val ∨ (p j).val+1=(p i).val)
    (a b : Fin n) (hab : a.val+1=b.val) (hpa : p a = b) (hpb : p b = a) :
    0 < a.val ∧ b.val+1 < n := by
  constructor
  · by_contra! h
    let k : Fin n := ⟨b.val+1,by omega⟩
    have ha := hp b k rfl
    rw [hpb] at ha
    have he : p k = p a := by rw [hpa]; apply Fin.ext; omega
    have he' := congrArg Fin.val (p.injective he)
    dsimp [k] at he'
    omega
  · by_contra! h
    let k : Fin n := ⟨a.val-1,by omega⟩
    have ha := hp k a (by dsimp [k]; omega)
    rw [hpa] at ha
    have he : p k = p b := by rw [hpb]; apply Fin.ext; omega
    have he' := congrArg Fin.val (p.injective he)
    dsimp [k] at he'
    omega

theorem cut_even {Q : CoxFactor} {n : ℕ} {M : Finset Q.B} (e : Fin n ≃ M) (a b : Fin n)
    (hpath : ∀ i j, (coxeterGraph Q.M).Adj (e i).val (e j).val ↔
      i.val+1=j.val ∨ j.val+1=i.val) (hab : a.val+1=b.val) (hm : Even (Q.M (e a).val (e b).val)) :
    ∀ i j : M, decide ((e.symm i).val ≤ a.val) ≠ decide ((e.symm j).val ≤ a.val) →
      Even (Q.M i.val j.val) := by
  intro i j h
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [e.symm_apply_apply] at h
  by_cases h₂ : Q.M (e i).val (e j).val = 2
  · rw [h₂]; decide
  have hne : (e i).val ≠ (e j).val := fun he => h (e.injective (Subtype.ext he) ▸ rfl)
  have adj := (hpath i j).1 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne,Or.inl h₂⟩)
  by_cases hi : i.val ≤ a.val <;> by_cases hj : j.val ≤ a.val <;> simp only [hi,hj,decide_true,decide_false] at h
  · exact (h rfl).elim
  · obtain rfl : i = a := Fin.ext (by omega)
    obtain rfl : j = b := Fin.ext (by omega)
    exact hm
  · obtain rfl : i = b := Fin.ext (by omega)
    obtain rfl : j = a := Fin.ext (by omega)
    rwa [Q.M.symmetric]
  · exact (h rfl).elim

theorem diagram_cases (hlong : ∀ (Q : CoxFactor) (M : Finset Q.B),
    F16.longest Q.cs (M : Set Q.B) ∈ parabolic Q.cs (M : Set Q.B)) : SwapDiagramCases := by
  classical
  intro Q L T m hs
  by_cases htwo : m.M.card = 2
  · exact Or.inr htwo
  apply Or.inl
  obtain ⟨r,e,hpath⟩ := weighted_path m hs
  refine ⟨r,e,?_⟩
  let f (i : Fin (2*r)) := (e i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have step i j (hij : i.val+1=j.val) : (coxeterGraph Q.M).Adj (f i) (f j) := (hpath i j).2 (.inl hij)
  let p := e.trans (m.perm.trans e.symm)
  have hp (i) : e (p i) = m.perm (e i) := e.apply_symm_apply _
  have mat (i j) : Q.M (f (p i)) (f (p j)) = Q.M (f i) (f j) := by
    dsimp only [f]; rw [hp,hp,perm_matrix]
  have adj (i j : Fin (2*r)) (h : i.val+1=j.val) :
      (p i).val+1=(p j).val ∨ (p j).val+1=(p i).val := by
    apply (hpath _ _).1
    rw [hp,hp]
    exact perm_adj m (step i j h)
  have active (a b : Fin (2*r)) (hab : a.val+1=b.val) : Q.M (f a) (f b) = 3 := by
    by_contra h₃
    have non2 : Q.M (f a) (f b) ≠ 2 := by
      rcases (SimpleGraph.fromRel_adj _ _ _).1 (step a b hab) with ⟨_,h|h⟩
      · exact h
      · rwa [Q.M.symmetric] at h
    have n0 := F16.Glue.coxeterMatrix_ne_zero Q.cs (f a) (f b)
    have n1 := Q.M.off_diagonal (f a) (f b) ((coxeterGraph Q.M).ne_of_adj (step a b hab))
    have h₄ : 4 ≤ Q.M (f a) (f b) := by omega
    have hmove : p a ≠ a := fun he => swap_every m hs (e a)
      (congrArg (fun i : m.M => Q.chi.colour i.val) ((hp a).symm.trans (congrArg e he)))
    have hswap : p a = b ∧ p b = a := by
      rcases adj a b hab with hh | hh
      · exact (hmove (uniq_heavy f hf step hh hab (by rwa [mat]) h₄)).elim
      · have hpb := uniq_heavy f hf step hh hab (by rw [Q.M.symmetric,mat]; exact h₄) h₄
        exact ⟨Fin.ext (by rw [hpb] at hh; omega),hpb⟩
    have hnum : 2 < 2*r := by
      have hcard := Fintype.card_congr e
      rw [Fintype.card_fin,Fintype.card_coe] at hcard
      omega
    have hends := swapped_edge_interior hnum p adj a b hab hswap.1 hswap.2
    have hn5 : ¬ 5 ≤ Q.M (f a) (f b) := by
      intro h₅
      let idx (i : Fin 4) : Fin (2*r) := ⟨a.val-1+i.val,by omega⟩
      have inj : Function.Injective idx := by
        intro i j hij; have he := congrArg Fin.val hij; dsimp [idx] at he; exact Fin.ext (by omega)
      have hi : idx 1 = a := Fin.ext (by dsimp [idx]; omega)
      have hj : idx 2 = b := Fin.ext (by dsimp [idx]; omega)
      apply no_odd_heavy_internal (f ∘ idx) (hf.comp inj)
      · apply step <;> dsimp [idx] <;> omega
      · simpa only [Function.comp_apply,hi,hj] using h₅
      · apply step <;> dsimp [idx] <;> omega
    have h4 : Q.M (f a) (f b) = 4 := by omega
    have ev : Even (Q.M (e a).val (e b).val) := h4 ▸ (by decide : Even 4)
    let c (j : m.M) := decide ((e.symm j).val ≤ a.val)
    have hc := no_cut_conj Q m.M c (cut_even e a b hpath hab ev) _ (hlong Q m.M) (e a) (m.perm (e a))
      (opposition_conjugate m (e a))
    rw [← hp,hswap.1] at hc
    have hba : ¬ b.val ≤ a.val := by omega
    exact hba (by simpa [c] using hc)
  intro i j
  by_cases h : i = j
  · subst j; simp [Q.M.diagonal]
  · rw [if_neg h]
    split
    · rename_i ha
      rcases ha with h'|h'
      · exact active i j h'
      · rw [Q.M.symmetric]; exact active j i h'
    · rename_i hn
      by_contra h₂
      apply hn
      exact (hpath i j).1 ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hf.ne h,Or.inl h₂⟩)

end Diagram

end U22iAux

theorem unitProof_RhoInv : RhoInv := by
  apply U22iAux.assemble_inv
  · exact U22iAux.Deodhar.decomposition_of_descent U22iAux.Deodhar.elementary_descent U22iAux.nf_of_para_map
  · exact U22iAux.movePreserving
  · have hl (Q : CoxFactor) (M : Finset Q.B) := (U22iAux.Deodhar.longest_spec Q M).1
    apply U22iAux.moveSwapping_of_path (U22iAux.Diagram.diagram_cases hl)
      (U22iAux.pathPunctureRoots_of_coordinateCriterion
        (U22iAux.pathCoordinateCriterion_of_intervalRoots U22iAux.pathIntervalRoots_proof))
      (U22iAux.pathEllipticCycle_of_shift U22iAux.ellipticPathShift_proof) _ hl
    intro Q L T u m hn
    exact U22iAux.nf_of_para_map _ hn (U22iAux.move_para m)

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22lAux

structure Components (Q : CoxFactor) where
  r : ℕ
  C : Fin r → CoxFactor
  e : (j : Fin r) → (C j).B → Q.B
  inj : Function.Injective (fun p : Σ j, (C j).B => e p.1 p.2)
  mat : ∀ j i k, (C j).M i k = Q.M (e j i) (e j k)
  colour : ∀ j i, (C j).chi.colour i = Q.chi.colour (e j i)
  cross : ∀ j k, j ≠ k → ∀ i l, Q.M (e j i) (e k l) = 2
  incl : ((j : Fin r) → (C j).G) →* Q.G
  gen : ∀ j i, incl (Pi.mulSingle j ((C j).cs.simple i)) = Q.cs.simple (e j i)
  act : ∀ (v : (j : Fin r) → (C j).G) j (a : (C j).B →₀ ℝ),
    grp Q (incl v) (Finsupp.mapDomain (e j) a) = Finsupp.mapDomain (e j) (grp (C j) (v j) a)

namespace Components

noncomputable def support {Q : CoxFactor} (D : Components Q) (S : (j : Fin D.r) → Finset (D.C j).B) : Finset Q.B :=
  Finset.univ.biUnion fun j => (S j).image (D.e j)

theorem e_inj {Q : CoxFactor} (D : Components Q) (j : Fin D.r) : Function.Injective (D.e j) := by
  intro a b h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (D.inj (a₁ := ⟨j,a⟩) (a₂ := ⟨j,b⟩) h)).2

end Components

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

theorem piece_complex (δ : Equiv.Perm Q.B) : IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem parabolic_fixes {y : Q.B →₀ ℝ} (hy : ∀ i ∈ L, grp Q (Q.cs.simple i) y = y)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g y = y := by
  change g ∈ Subgroup.closure (Q.cs.simple '' (↑L : Set Q.B)) at hg
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    exact hy i hi
  | one => simp [grp]
  | mul a b _ _ ia ib =>
    change F16.CoxeterSystem.geometricRepresentation Q.cs (a * b) y = y
    rw [map_mul]
    change grp Q a (grp Q b y) = y
    rw [ib, ia]
  | inv a _ ia =>
    calc
      grp Q a⁻¹ y = grp Q a⁻¹ (grp Q a y) := congrArg (grp Q a⁻¹) ia.symm
      _ = grp Q (a⁻¹ * a) y := by simp only [grp, map_mul] <;> rfl
      _ = y := by simp [grp]

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M

noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem vec_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    vec Q (g*h) v = vec Q g (vec Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

theorem vec_inv (g : Q.G) (v : Q.B →₀ ℝ) : vec Q g⁻¹ (vec Q g v) = v :=
  F16.Glue.geometricRepresentation_inv_apply_apply Q.cs g v

theorem untwisted_twice {x : CPFVtx Q.B} (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 (pieceT Q (some F) u 1 x) = act Q.cs u (act Q.cs u x) := by
  have ht (y : CPFVtx Q.B) : pieceT Q (some F) u 1 y = Fx Q.chi F (act Q.cs u y) := by
    have he : dact (1 : Equiv.Perm Q.B) y = y := by cases y; simp [dact]
    change Fx Q.chi F (act Q.cs u _) = _
    rw [he]
  rw [ht,ht]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  rw [(F44.jvtgt Q F).2.1 u _ ((F44.jvtgt Q F).1.1.mapsTo hy), (F44.jvtgt Q F).2.2 _ hy]

theorem fixed_conj (g w : Q.G) (x : Q.B →₀ ℝ) :
    vec Q (w⁻¹*g*w) x = x ↔ vec Q g (vec Q w x) = vec Q w x := by
  rw [mul_assoc,vec_mul,vec_mul]
  constructor
  · intro h
    calc
      vec Q g (vec Q w x) = vec Q w (vec Q w⁻¹ (vec Q g (vec Q w x))) :=
        (F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w _).symm
      _ = vec Q w x := congrArg (vec Q w) h
  · intro h
    rw [h,vec_inv]

theorem normalize_at_vector (v : Q.G) (q : Q.B →₀ ℝ) (hv : vec Q v q = q)
    (hfix : ∀ x, vec Q v x = x → ∀ g : Q.G, vec Q g q = q → vec Q g x = x) :
    ∃ w : Q.G, ∃ S : Finset Q.B,
      IsNF Q S (w*v*w⁻¹) 1 ∧
      (∀ g : Q.G, g ∈ parabolic Q.cs ↑S ↔ vec Q (w⁻¹*g*w) q = q) := by
  classical
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs q
  let S := (F9.wallIndices Q.M (vec Q w q)).toFinset
  have hstab (g : Q.G) : g ∈ parabolic Q.cs ↑S ↔ vec Q g (vec Q w q) = vec Q w q := by
    have h := F9.Glue.fix_iff_mem_parabolic Q.cs hw g
    change g ∈ F9.parabolic Q.cs (↑S) ↔ _
    rw [show (↑S : Set Q.B) = F9.wallIndices Q.M (vec Q w q) by simp [S]]
    exact h.symm
  have hv' : w*v*w⁻¹ ∈ parabolic Q.cs ↑S := by
    apply (hstab _).2
    rw [mul_assoc,vec_mul,vec_mul,vec_inv,hv]
  refine ⟨w,S,⟨fun _ => Iff.rfl,hv',?_⟩,fun g => (hstab g).trans (fixed_conj Q g w q).symm⟩
  intro x
  have hd : dlin Q (1 : Equiv.Perm Q.B) x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  change vec Q (w*v*w⁻¹) (dlin Q 1 x) = x ↔ _
  rw [hd]
  constructor
  · intro h
    refine ⟨?_,rfl⟩
    have hx : vec Q v (vec Q w⁻¹ x) = vec Q w⁻¹ x :=
      (fixed_conj Q v w⁻¹ x).1 (by simpa only [inv_inv] using h)
    intro i hi
    let g := Q.cs.simple i
    have hg : g ∈ parabolic Q.cs ↑S :=
      Subgroup.subset_closure ⟨i,hi,rfl⟩
    have hh := hfix _ hx (w⁻¹*g*w) ((fixed_conj Q g w q).2 ((hstab g).1 hg))
    have hwx : vec Q w (vec Q w⁻¹ x) = x :=
      F16.Glue.geometricRepresentation_apply_inv_apply Q.cs w x
    simpa only [hwx] using (fixed_conj Q g w (vec Q w⁻¹ x)).1 hh
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q S hs hv'

theorem untwisted_T (x : CPFVtx Q.B) :
    pieceT Q (some F) u 1 x = Fx Q.chi F (act Q.cs u x) := by
  have he : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change Fx Q.chi F (act Q.cs u _) = _
  rw [he]

theorem untwisted_maps_face {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s.image (pieceT Q (some F) u 1) ∈ cpf Q.cs Q.chi := by
  have he : pieceT Q (some F) u 1 = Fx Q.chi F ∘ act Q.cs u := funext (untwisted_T Q F u)
  rw [he, ← Finset.image_image]
  exact (F18.isSimpAut_faces _ _ (F16.cpf_isComplex Q.cs Q.chi) (F44.jvtgt Q F).1).1 _ (F16.act_mem_cpf Q.cs Q.chi _ hs u)

theorem untwisted_injOn : Set.InjOn (pieceT Q (some F) u 1) (↑(verts (cpf Q.cs Q.chi))) := by
  intro x hx y hy he
  rw [untwisted_T,untwisted_T] at he
  have hxy := (F44.jvtgt Q F).1.1.injOn (F44.Vert.act_mem_verts Q.cs Q.chi _ hx)
    (F44.Vert.act_mem_verts Q.cs Q.chi _ hy) he
  have hr := congrArg CPFVtx.root hxy
  change x.root = y.root at hr
  have hp := F16.Glue.geometricRepresentation_apply_injective Q.cs u (congrArg CPFVtx.pt hxy)
  cases x; cases y
  exact congrArg₂ CPFVtx.mk hr hp

theorem link_complex {V : Type} [LinearOrder V] {X : Finset (Finset V)}
    (hX : IsComplex X) {t : Finset V} (ht : t ∈ X) : IsComplex (link X t) := by
  classical
  constructor
  · exact Finset.mem_filter.mpr ⟨hX.1, by simp, by simpa using ht⟩
  · intro s hs r hrs
    obtain ⟨hs,hd,hu⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hX.2 _ hs _ hrs,hd.mono_left hrs,
      hX.2 _ hu _ (Finset.union_subset_union hrs (Finset.Subset.refl _))⟩

noncomputable def factorActions {B G : Type} [Group G] (P : ParaPres B G) (F : F16.Refl)
    (v : ∀ j, (P.Q j).G) (x : PVtx P) : PVtx P :=
  toLex ⟨(ofLex x).1,pieceT (P.Q (ofLex x).1) (some F) (v (ofLex x).1) 1 (ofLex x).2⟩

theorem bij_on_finite {V : Type} [DecidableEq V] (A : Finset V) (f : V → V)
    (hm : Set.MapsTo f ↑A ↑A) (hi : Set.InjOn f ↑A) : Set.BijOn f ↑A ↑A := by
  classical
  have he : A.image f = A := Finset.eq_of_subset_of_card_le
    (fun _ h => by obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h; exact hm ha)
    (by rw [Finset.card_image_iff.mpr hi])
  refine ⟨hm,hi,fun y hy => ?_⟩
  exact Finset.mem_image.mp (he.symm ▸ hy : y ∈ A.image f)

theorem aut_of_injective_face_map {V : Type} [LinearOrder V]
    (X : Finset (Finset V)) (hX : IsComplex X) (T : V → V)
    (hf : ∀ s ∈ X, s.image T ∈ X) (hi : Set.InjOn T ↑(verts X)) : IsSimpAut X T := by
  classical
  have hm : Set.MapsTo T ↑(verts X) ↑(verts X) := by
    intro x hx
    have h := hf _ ((F11.Iso.mem_verts _ x).mp hx)
    rw [Finset.image_singleton] at h
    exact (F11.Iso.mem_verts _ _).mpr h
  have hin {s t : Finset V} (hs : s ⊆ verts X) (ht : t ⊆ verts X) (h : s.image T = t.image T) : s = t := by
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem T ha)
      exact hi (ht hb) (hs ha) hba ▸ hb
    · intro a ha
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem T ha)
      exact hi (hs hb) (ht ha) hba ▸ hb
  have hall := bij_on_finite X (Finset.image T) (fun _ hs => hf _ hs) (fun _ hs _ ht he =>
    hin (F18.JoinApi.face_subset_verts X hX _ hs) (F18.JoinApi.face_subset_verts X hX _ ht) he)
  refine ⟨bij_on_finite _ _ hm hi,fun s hs => ⟨hf s,?_⟩⟩
  intro ht
  obtain ⟨t,hti,he⟩ := hall.surjOn ht
  exact hin (F18.JoinApi.face_subset_verts X hX _ hti) hs he ▸ hti

theorem factor_slice {B G : Type} [Group G] (P : ParaPres B G)
    (v : ∀ j, (P.Q j).G) (σ : Finset (PVtx P)) (j : Fin P.r) (y : CPFVtx (P.Q j).B) :
    toLex (⟨j,y⟩ : Σ j, CPFVtx (P.Q j).B) ∈ σ.image (factorActions P F v) ↔
      ∃ x, toLex (⟨j,x⟩ : Σ j, CPFVtx (P.Q j).B) ∈ σ ∧ pieceT (P.Q j) (some F) (v j) 1 x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hy
    obtain ⟨i,x,rfl⟩ := F49.ProdApi.exists_toLex a
    have hij := congrArg (fun z : PVtx P => (ofLex z).1) he
    change i = j at hij
    subst i
    refine ⟨x,ha,?_⟩
    have hs := congrArg ofLex he
    exact Sigma.mk.inj_iff.mp hs |>.2 |> eq_of_heq
  · rintro ⟨x,hx,rfl⟩
    exact Finset.mem_image.mpr ⟨_,hx,rfl⟩

theorem factor_partition {B G : Type} [Group G] (P : ParaPres B G) (v : ∀ j, (P.Q j).G) :
    let T := factorActions P F v
    let K := memberK P T
    (∀ a ∈ atoms (cpfP P) T, ∃ j, fibIdx a ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∧
    (∀ s ⊆ verts K, s ∈ K ↔ ∀ j, s.filter (fun a => fibIdx a.val ⊆ {j, (1 : Equiv.Perm (Fin P.r)) j}) ∈
      orbPart P T 1 j) ∧
    ∀ j, SimpIso (orbPart P T 1 j) (piece (P.Q j) (some F) (v j) 1) := by
  classical
  let T := factorActions P F v
  have hf (s : Finset (PVtx P)) (hs : s ∈ cpfP P) : s.image T ∈ cpfP P := by
    apply (F18.mem_joinF_iff _ _).2
    intro j
    obtain ⟨t,ht,hh⟩ := (F18.mem_joinF_iff _ _).1 hs j
    refine ⟨t.image (pieceT (P.Q j) (some F) (v j) 1),untwisted_maps_face _ _ _ ht,fun y => ?_⟩
    rw [factor_slice,Finset.mem_image]
    exact exists_congr (fun x => and_congr_left (fun _ => hh x))
  have hi : Set.InjOn T (↑(verts (cpfP P))) := by
    intro a ha b hb he
    obtain ⟨j,x,rfl⟩ := F49.ProdApi.exists_toLex a
    obtain ⟨i,y,rfl⟩ := F49.ProdApi.exists_toLex b
    have hej := congrArg (fun z : PVtx P => (ofLex z).1) he
    change j = i at hej
    subst i
    have hs := congrArg ofLex he
    have hxy := untwisted_injOn (P.Q j) F (v j)
      ((F49.ProdApi.mem_verts_cpfP j x).1 ha) ((F49.ProdApi.mem_verts_cpfP j y).1 hb)
      (eq_of_heq (Sigma.mk.inj_iff.mp hs).2)
    rw [hxy]
  have hauto := aut_of_injective_face_map _ (F18.cpfP_isComplex P) T hf hi
  have h₀ (x : PVtx P) (_ : x ∈ verts (cpfP P)) : (ofLex (T x)).1 = (1 : Equiv.Perm (Fin P.r)) (ofLex x).1 := rfl
  have h₂ (x : PVtx P) (hx : x ∈ verts (cpfP P)) : T (T x) = pact P (fun j => v j * v j) x := by
    obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
    have ht := untwisted_twice (P.Q j) F (v j) ((F49.ProdApi.mem_verts_cpfP j y).1 hx)
    exact congrArg (fun a => toLex (⟨j,a⟩ : Σ j, CPFVtx (P.Q j).B))
      (ht.trans (F58.TransApi.act_act _ _ _ _))
  exact ⟨(F18.memberK_orbit_join P T 1 _ hauto h₀ h₂).1,(F18.memberK_orbit_join P T 1 _ hauto h₀ h₂).2,fun j =>
    (F18.orbPart_fixed P T 1 j rfl (some F) (v j) 1 (fun _ _ => rfl)).1⟩

theorem dim_joinFamily {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (hK : ∀ j, IsComplex (K j)) :
    dim (F18.joinF K) = (∑ j, (dim (K j) + 1)) - 1 := by
  classical
  have hsup : (F18.joinF K).sup Finset.card = ∑ j, (K j).sup Finset.card := by
    apply le_antisymm
    · apply Finset.sup_le
      intro s hs
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_map,Finset.card_sigma]
      exact Finset.sum_le_sum (fun j _ => Finset.le_sup (f := Finset.card) (Fintype.mem_piFinset.mp ht j))
    · have top (j : Fin r) : ∃ t ∈ K j, (K j).sup Finset.card = t.card := by
        obtain ⟨t,ht,hm⟩ := Finset.exists_max_image (K j) Finset.card ⟨∅,(hK j).1⟩
        exact ⟨t,ht,le_antisymm (Finset.sup_le hm) (Finset.le_sup ht)⟩
      choose t ht hcard using top
      have hm : (Finset.univ.sigma t).map toLex.toEmbedding ∈ F18.joinF K :=
        Finset.mem_image.mpr ⟨t,Fintype.mem_piFinset.mpr ht,rfl⟩
      have hh := Finset.le_sup (f := Finset.card) hm
      simpa only [Finset.card_map,Finset.card_sigma,hcard] using hh
  simp [dim,hsup]

section FactorChart

variable {D G : Type} [Group G] (P : ParaPres D G) (v : ∀ j, (P.Q j).G)

def familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) : Finset (Σₗ j, V j) := (Finset.univ.sigma s).map toLex.toEmbedding

theorem mem_familyPack {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (s : ∀ j, Finset (V j)) (j : Fin r) (x : V j) :
    toLex (⟨j,x⟩ : Σ j, V j) ∈ familyPack s ↔ x ∈ s j := by
  change toLex.toEmbedding ⟨j,x⟩ ∈ (Finset.univ.sigma s).map toLex.toEmbedding ↔ _
  rw [Finset.mem_map']
  simp

theorem familyPack_mem_iff {r : ℕ} {V : Fin r → Type} [∀ j, LinearOrder (V j)]
    (K : ∀ j, Finset (Finset (V j))) (s : ∀ j, Finset (V j)) :
    familyPack s ∈ joinF K ↔ ∀ j, s j ∈ K j := by
  rw [F18.mem_joinF_iff]
  constructor
  · intro h j
    obtain ⟨t,ht,hh⟩ := h j
    rwa [show s j = t from Finset.ext (fun x => (mem_familyPack s j x).symm.trans (hh x))]
  · exact fun h j => ⟨s j,h j,mem_familyPack s j⟩

noncomputable abbrev atomTag (x : Σₗ j, AtomOf (CPFVtx (P.Q j).B)) : AtomOf (PVtx P) :=
  ⟨(ofLex x).2.val.map (F18.PieceFix.pfib P (ofLex x).1)⟩

theorem tag_mem_verts (j : Fin P.r) (a : AtomOf (CPFVtx (P.Q j).B))
    (ha : a ∈ verts (piece (P.Q j) (some F) (v j) 1)) :
    atomTag P (toLex ⟨j,a⟩) ∈ verts (memberK P (factorActions P F v)) := by
  have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
  have hv := F18.JoinApi.face_subset_verts _ (F16.cpf_isComplex _ _) a.val (F16.atoms_spec _ _ _ hat).1
  exact (F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 ((F18.JoinApi.map_mem_atoms_iff _ _ _ _
    (F18.PieceFix.pfib P j) (F18.PieceFix.fib_face_iff P j) (fun _ _ => rfl) hv).2 hat)

theorem factor_tag_bij :
    let K := fun j => piece (P.Q j) (some F) (v j) 1
    let Y := memberK P (factorActions P F v)
    Set.BijOn (atomTag P) (↑(verts (joinF K))) (↑(verts Y)) := by
  classical
  intro K Y
  have hK (j) : IsComplex (K j) := piece_complex _ F _ 1
  constructor
  · rintro ⟨j,a⟩ h
    exact tag_mem_verts F P v j a ((F18.mem_verts_joinF K hK _ _).1 h)
  constructor
  · rintro ⟨j,a⟩ ha ⟨k,d⟩ hd heq
    obtain ⟨x,hx⟩ := (F16.atoms_spec _ _ _ ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).1
      ((F18.mem_verts_joinF K hK _ _).1 ha))).2.1
    have He : a.val.map (F18.PieceFix.pfib P j) = d.val.map (F18.PieceFix.pfib P k) := congrArg AtomOf.val heq
    have hx' := Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx
    rw [He] at hx'
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx'
    have hjk : k = j := congrArg (fun s : PVtx P => (ofLex s).1) he
    subst k
    obtain rfl : a = d := by cases a; cases d; exact congrArg AtomOf.mk (Finset.map_injective _ He)
    rfl
  · intro a ha
    have hat := (F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 ha
    obtain ⟨j,hj⟩ := (factor_partition F P v).1 _ hat
    let S := verts (cpf (P.Q j).cs (P.Q j).chi)
    let E := F18.PieceFix.pfib P j
    have hv := F18.JoinApi.face_subset_verts _ (F18.cpfP_isComplex P) a.val (F16.atoms_spec _ _ _ hat).1
    have hsub : a.val ⊆ S.map E := (F18.PieceFix.subset_map_iff_fibIdx P 1 j rfl _ hv).2 hj
    let s := a.val.preimage E E.injective.injOn
    have hm : s.map E = a.val := F18.JoinApi.map_preimage_of_subset E hsub
    have hs : s ⊆ S := by
      intro x hx
      exact (Finset.mem_map' E).1 (hsub (Finset.mem_preimage.mp hx))
    have hact : ∀ x ∈ S, factorActions P F v (E x) = E (pieceT (P.Q j) (some F) (v j) 1 x) :=
      fun _ _ => rfl
    have hs' := (F18.JoinApi.map_mem_atoms_iff _ _ _ _ E (F18.PieceFix.fib_face_iff P j) hact hs).1
      (by rw [hm]; exact hat)
    exact ⟨toLex ⟨j,⟨s⟩⟩,(F18.mem_verts_joinF K hK _ _).2 ((F18.JoinApi.mem_verts_orbitC_iff _ _ _).2 hs'),
      by cases a; exact congrArg AtomOf.mk hm⟩

theorem pack_union (t : ∀ j, Finset (AtomOf (CPFVtx (P.Q j).B))) :
    ((familyPack t).image (atomTag P)).biUnion AtomOf.val = familyPack (fun j => (t j).biUnion AtomOf.val) := by
  classical
  ext z
  obtain ⟨j,x,rfl⟩ := F49.ProdApi.exists_toLex z
  rw [mem_familyPack]
  constructor
  · intro hz
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨⟨k,c⟩,hc,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
    have hkj : k = j := congrArg (fun z : PVtx P => (ofLex z).1) he
    subst k
    have hyx : y = x := (F18.PieceFix.pfib P j).injective he
    exact Finset.mem_biUnion.mpr ⟨c,(mem_familyPack t j c).1 hc,hyx ▸ hy⟩
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (atomTag P) ((mem_familyPack t j a).2 ha),
      Finset.mem_map_of_mem (F18.PieceFix.pfib P j) hx⟩

theorem orbit_face_of_supported {V : Type} [LinearOrder V] {X : Finset (Finset V)} {T : V → V}
    {t : Finset (AtomOf V)} (ht : t ⊆ verts (orbitC X T)) :
    t ∈ orbitC X T ↔ t.biUnion AtomOf.val ∈ X := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun a ha => ?_),h⟩
    exact Finset.mem_map.mpr ⟨a.val,(F18.JoinApi.mem_verts_orbitC_iff _ _ _).1 (ht ha),by cases a; rfl⟩

theorem factor_tag_faces :
    let K := fun j => piece (P.Q j) (some F) (v j) 1
    let Y := memberK P (factorActions P F v)
    ∀ t ⊆ verts (joinF K), t ∈ joinF K ↔ t.image (atomTag P) ∈ Y := by
  classical
  intro K Y t ht
  let emb (j : Fin P.r) : AtomOf (CPFVtx (P.Q j).B) ↪ (Σₗ j, AtomOf (CPFVtx (P.Q j).B)) :=
    ⟨fun a => toLex ⟨j,a⟩,fun _ _ he => F18.JoinApi.toLex_mk_inj_same.mp he⟩
  let ts (j : Fin P.r) := t.preimage (emb j) (emb j).injective.injOn
  have hp : t = familyPack ts := by
    ext ⟨j,a⟩
    exact (Finset.mem_preimage (f := emb j)).symm.trans (mem_familyPack ts j a).symm
  have hs (j) : ts j ⊆ verts (K j) := fun a ha =>
    (F18.mem_verts_joinF K (fun k => piece_complex _ F _ 1) j a).1 (ht ((Finset.mem_preimage (f := emb j)).mp ha))
  have hm : t.image (atomTag P) ⊆ verts Y := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (factor_tag_bij F P v).mapsTo (ht hx)
  refine Iff.trans ?_ (orbit_face_of_supported hm).symm
  rw [hp,familyPack_mem_iff]
  have fac := forall_congr' (fun j => orbit_face_of_supported (hs j))
  refine fac.trans ((familyPack_mem_iff (fun j => cpf (P.Q j).cs (P.Q j).chi) _).symm.trans ?_)
  apply Iff.of_eq
  apply congrArg (fun q => q ∈ cpfP P)
  refine (pack_union P ts).symm.trans ?_
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_image]

end FactorChart

theorem factor_dim (F : F16.Refl) {B G : Type} [Group G] (P : ParaPres B G) (v : ∀ j, (P.Q j).G) :
    dim (memberK P (factorActions P F v)) + 1 = ∑ j, (dim (piece (P.Q j) (some F) (v j) 1) + 1) := by
  let K := fun j => piece (P.Q j) (some F) (v j) 1
  have hk (j) : IsComplex (K j) := piece_complex _ F _ 1
  have hi := F43.Shared.simpIso_of_vmap (joinF K) (memberK P (factorActions P F v))
    (F18.joinF_isComplex K hk) (F16.orbitC_isComplex _ _ (F18.cpfP_isComplex P)) _
    (factor_tag_bij F P v) (factor_tag_faces F P v)
  have he := (F11.simpIso_homIso _ _ hi).1
  rw [← he, dim_joinFamily K hk, sub_add_cancel]

namespace HalfTurn

section Orbit

variable {V : Type*} [LinearOrder V] {Y : Finset (Finset V)} {T T' : V → V}

theorem face_subset_verts (hY : IsComplex Y) {s : Finset V} (hs : s ∈ Y) :
    s ⊆ verts Y := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, hs, hx⟩,
    hY.2 s hs {x} (Finset.singleton_subset_iff.mpr hx)⟩

theorem mem_atoms_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset V} (hs : s ∈ atoms Y T) : s.image e ∈ atoms Y T' := by
  classical
  obtain ⟨hsY, hne, hinv, hmin⟩ := Finset.mem_filter.mp hs
  have image_eq (t : Finset V) (ht : t ∈ Y) :
      (t.image e).image T' = (t.image T).image e := by
    simp only [Finset.image_image]
    exact Finset.image_congr fun x hx => (hT x (face_subset_verts hY ht hx)).symm
  refine Finset.mem_filter.mpr ⟨(he s).2 hsY, hne.image e, (image_eq s hsY).trans ?_, ?_⟩
  · rw [hinv]
  · intro t htY hts htn htinv
    let v := t.image e.symm
    have hv : v.image e = t := by simp [v, Finset.image_image]
    have hvY : v ∈ Y := (he v).mp (by simpa only [hv] using htY)
    have hvs : v ⊆ s := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hts hy)
      simpa using hz
    have hvi : v.image T = v := by
      apply Finset.image_injective e.injective
      rw [← image_eq v hvY, hv, htinv]
    rw [← hv, hmin v hvY hvs (htn.image _) hvi]

noncomputable def onAtom (e : Equiv.Perm V) (a : AtomOf V) : AtomOf V :=
  ⟨a.val.image e⟩

theorem mem_orbit_image (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x))
    {s : Finset (AtomOf V)} (hs : s ∈ orbitC Y T) :
    s.image (onAtom e) ∈ orbitC Y T' := by
  classical
  obtain ⟨hsub, hunion⟩ := Finset.mem_filter.mp hs
  have hsub' := Finset.mem_powerset.mp hsub
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_powerset.mpr
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp (hsub' ha)
    exact Finset.mem_map.mpr ⟨_, mem_atoms_image hY e he hT ht, rfl⟩
  · have h : (s.image (onAtom e)).biUnion AtomOf.val = (s.biUnion AtomOf.val).image e := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxb
        exact Finset.mem_image.mpr ⟨y, Finset.mem_biUnion.mpr ⟨a, ha, hy⟩, rfl⟩
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨a, ha, hya⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_biUnion.mpr ⟨onAtom e a, Finset.mem_image_of_mem _ ha,
          Finset.mem_image_of_mem _ hya⟩
    rw [h]
    exact (he _).2 hunion

theorem orbit_complex (hY : IsComplex Y) (f : V → V) : IsComplex (orbitC Y f) := by
  classical
  refine ⟨Finset.mem_filter.mpr ⟨by simp, by simpa using hY.1⟩, ?_⟩
  intro s hs t hts
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hts.trans (Finset.mem_powerset.mp hs₁)),
    hY.2 _ hs₂ _ (by
      intro x hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨a, hts ha, hax⟩)⟩

theorem perm_iso {X Z : Finset (Finset V)} (hX : IsComplex X) (hZ : IsComplex Z)
    (p : Equiv.Perm V) (h : ∀ s : Finset V, s ∈ X ↔ s.image p ∈ Z) : SimpIso X Z := by
  classical
  have hv (x : V) : x ∈ verts X ↔ p x ∈ verts Z := by
    have sing (A : Finset (Finset V)) (a : V) : a ∈ verts A ↔ {a} ∈ A := by
      refine ⟨fun m => (Finset.mem_filter.mp m).2, fun m => Finset.mem_filter.mpr ⟨?_, m⟩⟩
      exact Finset.mem_biUnion.mpr ⟨{a}, m, Finset.mem_singleton_self a⟩
    simpa only [sing, Finset.image_singleton] using h {x}
  let e : verts X ≃ verts Z :=
    { toFun := fun x => ⟨p x, (hv x).mp x.property⟩
      invFun := fun y => ⟨p.symm y, (hv _).mpr (by simpa using y.property)⟩
      left_inv := by intro x; apply Subtype.ext; exact p.symm_apply_apply _
      right_inv := by intro y; apply Subtype.ext; exact p.apply_symm_apply _ }
  refine ⟨e, fun _ hs => face_subset_verts hX hs, fun _ hs => face_subset_verts hZ hs, ?_⟩
  intro s
  rw [h]
  have heq :
      (s.map (Function.Embedding.subtype (· ∈ verts X))).image p =
        (s.map e.toEmbedding).map (Function.Embedding.subtype (· ∈ verts Z)) := by
    simp only [Finset.map_eq_image, Finset.image_image] <;> rfl
  rw [heq]

theorem orbit_conjugacy (hY : IsComplex Y) (e : Equiv.Perm V)
    (he : ∀ s : Finset V, s.image e ∈ Y ↔ s ∈ Y)
    (hT : ∀ x ∈ verts Y, e (T x) = T' (e x)) :
    SimpIso (orbitC Y T) (orbitC Y T') := by
  classical
  have back (s : Finset V) : s.image e.symm ∈ Y ↔ s ∈ Y := by
    simpa [Finset.image_image] using (he (s.image e.symm)).symm
  have hback (x : V) (hx : x ∈ verts Y) : e.symm (T' x) = T (e.symm x) := by
    have hs : {x} ∈ Y := (Finset.mem_filter.mp hx).2
    have hs' : {e.symm x} ∈ Y := by simpa using (back _).2 hs
    have hv := face_subset_verts hY hs' (Finset.mem_singleton_self _)
    apply e.injective
    simpa using (hT _ hv).symm
  have inverse (q : Equiv.Perm V) (a : AtomOf V) : onAtom q.symm (onAtom q a) = a := by
    cases a
    simp [onAtom, Finset.image_image]
  let p : Equiv.Perm (AtomOf V) :=
    { toFun := onAtom e
      invFun := onAtom e.symm
      left_inv := inverse e
      right_inv := inverse e.symm }
  apply perm_iso (orbit_complex hY T) (orbit_complex hY T') p
  intro s
  refine ⟨mem_orbit_image hY e he hT, fun h => ?_⟩
  have hh := mem_orbit_image hY e.symm back hback h
  change (s.image p).image p.symm ∈ _ at hh
  simpa [Finset.image_image] using hh

end Orbit

abbrev V (Q : CoxFactor) := CPFVtx Q.B

theorem act_one_v (Q : CoxFactor) (x : V Q) : act Q.cs 1 x = x := by
  cases x
  simp [act]

theorem act_mul_v (Q : CoxFactor) (g h : Q.G) (x : V Q) :
    act Q.cs (g*h) x = act Q.cs g (act Q.cs h x) := by
  simp [act, map_mul]

noncomputable def actPerm (Q : CoxFactor) (g : Q.G) : Equiv.Perm (V Q) where
  toFun := act Q.cs g
  invFun := act Q.cs g⁻¹
  left_inv x := by rw [← act_mul_v, inv_mul_cancel, act_one_v]
  right_inv x := by rw [← act_mul_v, mul_inv_cancel, act_one_v]

theorem dact_one_v (Q : CoxFactor) (x : V Q) : dact (1 : Equiv.Perm Q.B) x = x := by
  cases x
  simp [dact]

end HalfTurn

theorem normalize_untwisted (v : Q.G) : ∃ g : Q.G, ∃ L, IsNF Q L (g*v*g⁻¹) 1 := by
  classical
  let U := LinearMap.ker (grp Q v - LinearMap.id)
  have hm (x : Q.B →₀ ℝ) : x∈U ↔ grp Q v x=x := by
    change (grp Q v - (LinearMap.id : Module.End ℝ (Q.B →₀ ℝ))) x=0 ↔ _
    simp only [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
  obtain ⟨q,hq,hqgen⟩ := F49.OptStab.exists_generic Q.cs U
  obtain ⟨g,S,hnf,_⟩ := normalize_at_vector Q v q ((hm q).1 hq) (by
    intro x hx w hw
    apply ((F49.stab_subspace Q.cs U w).2 ?_) x ((hm x).2 hx)
    let D : Submodule ℝ (Q.B →₀ ℝ) := Submodule.span ℝ {q}
    have hD := (F49.stab_subspace Q.cs D w).1 (fun x hx => by
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
      change grp Q w (c • q) = c • q
      rw [map_smul,show grp Q w q=q from hw])
    apply Subgroup.closure_mono ?_ hD
    rintro t ⟨ht,hf⟩
    exact ⟨ht,hqgen t ht (hf q (Submodule.subset_span (Set.mem_singleton q)))⟩)
  exact ⟨g,S,hnf⟩

theorem conjugate_piece (g : Q.G) : SimpIso (piece Q (some F) u 1) (piece Q (some F) (g*u*g⁻¹) 1) := by
  classical
  let e := HalfTurn.actPerm Q g
  apply HalfTurn.orbit_conjugacy (F16.cpf_isComplex Q.cs Q.chi) e
  · intro s
    have hface (v : Q.G) (s : Finset (CPFVtx Q.B)) (hs : s∈cpf Q.cs Q.chi) :
        s.image (HalfTurn.actPerm Q v) ∈ cpf Q.cs Q.chi := F16.act_mem_cpf Q.cs Q.chi _ hs v
    refine ⟨fun hs => ?_,hface g s⟩
    have hh := hface g⁻¹ _ hs
    have hcan (x : CPFVtx Q.B) : HalfTurn.actPerm Q g⁻¹ (e x) = x := by
      change act Q.cs g⁻¹ (act Q.cs g x)=x
      rw [← HalfTurn.act_mul_v,inv_mul_cancel,HalfTurn.act_one_v]
    simpa only [Finset.image_image,Function.comp_def,hcan,Finset.image_id'] using hh
  · intro x hx
    have ht (w : Q.G) (x : CPFVtx Q.B) : pieceT Q (some F) w 1 x = Fx Q.chi F (act Q.cs w x) := by
      change Fx Q.chi F (act Q.cs w (dact 1 x)) = _
      rw [HalfTurn.dact_one_v]
    rw [ht,ht]
    change act Q.cs g (Fx Q.chi F (act Q.cs u x)) = Fx Q.chi F (act Q.cs (g*u*g⁻¹) (act Q.cs g x))
    rw [← (F44.jvtgt Q F).2.1 g _ (F44.Vert.act_mem_verts Q.cs Q.chi u hx),← HalfTurn.act_mul_v,← HalfTurn.act_mul_v]
    rw [show (g*u*g⁻¹)*g=g*u from by group]

theorem neg_simple_ne_simple (i j : Q.B) : -simpleRoot i ≠ simpleRoot j := by
  intro h
  have hi := congrArg (fun a : Q.B →₀ ℝ => a i) h
  by_cases hij : i = j
  · subst j
    norm_num [simpleRoot] at hi
  · simp [simpleRoot, hij, Ne.symm hij] at hi

theorem fixed_N_label (k : Q.B) (hk : InJ Q F k) (x : CPFVtx Q.B) (hx : x.root = -simpleRoot k) :
    (pieceT Q (some F) u 1 x).root = x.root := by
  have hd : (dact (1 : Equiv.Perm Q.B) x).root = x.root := by
    change Finsupp.mapDomain id x.root = x.root
    simp
  cases F with
  | S =>
    change Sphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root = x.root
    rw [hd, hx, Sphi, if_pos ⟨k, hk, rfl⟩]
  | SR =>
    change Sphi Q.chi (Rphi Q.chi (dact (1 : Equiv.Perm Q.B) x).root) = x.root
    have h₁ : ¬ ∃ i, Q.chi.colour i = false ∧ -simpleRoot k = simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q k i hi
    have h₂ : ¬ ∃ i, Q.chi.colour i = false ∧ simpleRoot k = -simpleRoot i :=
      fun ⟨i, _, hi⟩ => neg_simple_ne_simple Q i k hi.symm
    rw [hd, hx, Rphi, if_neg h₁, if_pos ⟨k, hk, rfl⟩, neg_neg, Sphi, if_neg h₂,
      if_pos ⟨k, hk, Or.inl rfl⟩]

theorem N_point (A : AtomOf (CPFVtx Q.B)) (ha : A ∈ Ablk Q F u 1 L b) (x : CPFVtx Q.B) (hx : x ∈ A.val) :
    (pieceT Q (some F) u 1 x).pt = pLin Q u 1 x.pt := by
  classical
  obtain ⟨σ,hσ,hA⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  have hm := (Finset.mem_filter.mp hσ).1
  have hc : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hm).2
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hc (Finset.mem_biUnion.mpr ⟨A,hA,hx⟩)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  obtain ⟨k,hk,hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F A).2 x hx
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt =
    grp Q u (Finsupp.mapDomain id x.pt)
  rw [hid, Finsupp.mapDomain_id]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _
    rw [F44.sx_eq Q.cs Q.chi _ hy, if_pos ⟨k,hk,hr⟩] <;> rfl
  | SR =>
    change (SRx Q.chi _).pt = _
    rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_pos ⟨k,hk,hr⟩] <;> rfl

noncomputable def complementWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod false * Q.chi.prod true * Q.chi.prod false

theorem B_partner (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (hB : ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k) :
    let t := pieceT Q (some F) u 1 x
    t.pt = -grp Q u x.pt ∧ xv Q.chi t.root = -grp Q (complementWord Q F) (xv Q.chi x.root) := by
  classical
  have hid : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  change (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).pt = _ ∧
    xv Q.chi (Fx Q.chi F (act Q.cs u (dact (1 : Equiv.Perm Q.B) x))).root = _
  rw [hid]
  cases F with
  | S =>
    change (Sx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi x.root) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = false ∧ (act Q.cs u x).root = -simpleRoot i := hB
    have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
      rintro ⟨i,hi,he⟩
      exact hB ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi, he⟩
    constructor
    · rw [F44.sx_eq Q.cs Q.chi _ hy, if_neg h₀] <;> rfl
    · rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi, F32.tauC, if_neg hτ]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).1
  | SR =>
    change (SRx Q.chi _).pt = _ ∧ xv Q.chi (Sphi Q.chi (Rphi Q.chi x.root)) = _
    have h₀ : ¬ ∃ i, Q.chi.colour i = true ∧ (act Q.cs u x).root = -simpleRoot i := hB
    constructor
    · rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2, if_neg h₀] <;> rfl
    · rw [F44.Vert.srphi_other Q.cs Q.chi ha hB]
      exact (F44.Bridge.x_comm Q.cs Q.chi x.root).2

theorem fixed_N_of_vertex_formula
    (hN : ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val,
      (pieceT Q (some F) u 1 x).pt = pLin Q u 1 x.pt) :
    ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val, pLin Q u 1 x.pt = x.pt := by
  classical
  intro A ha x hx
  obtain ⟨σ, hσ, haσ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hK, g, hg, hsheet⟩ := Finset.mem_filter.mp hσ
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1 haσ
  obtain ⟨v, hv, hev⟩ := Finset.mem_map.mp has
  have heq : v = A.val := congrArg AtomOf.val hev
  have hinv : A.val.image (pieceT Q (some F) u 1) = A.val := by
    rw [← heq]
    exact (Finset.mem_filter.mp hv).2.2.1
  have hx' : pieceT Q (some F) u 1 x ∈ A.val := by
    rw [← hinv]
    exact Finset.mem_image_of_mem _ hx
  obtain ⟨k, hk, hroot⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F A).2 x hx
  have hr := fixed_N_label Q F u k hk x hroot
  have hy := hN A ha x hx
  rw [← hy, hsheet A haσ _ hx', hr, ← hsheet A haσ _ hx]

theorem common_sheet_of_fixed_N (hnf : IsNF Q L u 1)
    (hfix : ∀ A ∈ Ablk Q F u 1 L b, ∀ x ∈ A.val, pLin Q u 1 x.pt = x.pt) :
    InSheet Q b (Ablk Q F u 1 L b) := by
  classical
  intro A hA x hx
  obtain ⟨σ, hσ, haσ⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1
  obtain ⟨g, hg, hsheet⟩ := (Finset.mem_filter.mp hσ).2
  have hstab := (hnf.2.2 x.pt).mp (hfix A hA x hx)
  have hinv := parabolic_fixes Q L hstab.1 ((F16.parabolic Q.cs ↑L).inv_mem hg)
  calc
    x.pt = grp Q g⁻¹ x.pt := hinv.symm
    _ = grp Q g⁻¹ (grp Q (g * b) (xv Q.chi x.root)) :=
      congrArg (grp Q g⁻¹) (hsheet A haσ x hx)
    _ = grp Q (g⁻¹ * (g * b)) (xv Q.chi x.root) := by simp only [grp, map_mul] <;> rfl
    _ = grp Q b (xv Q.chi x.root) := by simp

noncomputable abbrev underlying (σ : Finset (AtomOf (CPFVtx Q.B))) := σ.biUnion AtomOf.val

theorem cpf_union {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1) :
    underlying Q σ ∈ cpf Q.cs Q.chi := by
  classical
  exact (Finset.mem_filter.mp hk).2

theorem neg_simple_inj {i j : Q.B} (h : -simpleRoot i = -simpleRoot j) : i = j := by
  by_contra hij
  have hh := congrArg (fun v : Q.B →₀ ℝ => v i) (neg_injective h)
  simp [simpleRoot, Ne.symm hij] at hh

theorem negative_singleton (hnf : IsNF Q L u 1) {a : AtomOf (CPFVtx Q.B)}
    (ha : a ∈ Ablk Q F u 1 L b) (x : CPFVtx Q.B) (hx : x ∈ a.val) : a.val = {x} := by
  classical
  obtain ⟨σ,hσ,hσa⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp hσ
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 hσa)
  have he' : t = a.val := congrArg AtomOf.val he
  obtain ⟨k,hk',hr⟩ := ((Finset.mem_filter.mp ha).2 : IsNAtom Q F a).2 x hx
  have hroot := fixed_N_label Q F u k hk' x hr
  have hpt := (N_point Q F u L b a ha x hx).trans
    (fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b) a ha x hx)
  have hfix : pieceT Q (some F) u 1 x = x := by
    cases h : pieceT Q (some F) u 1 x with
    | mk r p =>
      rw [h] at hroot hpt
      exact congrArg₂ CPFVtx.mk hroot hpt
  rw [← he'] at hx ⊢
  obtain ⟨hface,_,_,hmin⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.singleton_subset_iff.mpr hx
  exact (hmin {x} ((F16.cpf_isComplex Q.cs Q.chi).2 _ hface _ hsub) hsub
    (Finset.singleton_nonempty _) (by simp [hfix])).symm

noncomputable abbrev standardNegative (i : Q.B) : CPFVtx Q.B := ⟨-simpleRoot i,xv Q.chi (-simpleRoot i)⟩

theorem in_stab_negative {I : Finset Q.B} {h : Q.G} :
    h ∈ stabF Q.cs (I.image (standardNegative Q)) ↔
      ∀ i ∈ I, grp Q h (xv Q.chi (-simpleRoot i)) = xv Q.chi (-simpleRoot i) := by
  classical
  change (I.image (standardNegative Q)).image (act Q.cs h) = I.image (standardNegative Q) ↔ _
  constructor
  · intro he i hi
    have hx := Finset.mem_image_of_mem (act Q.cs h) (Finset.mem_image_of_mem (standardNegative Q) hi)
    rw [he] at hx
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hx
    have hji : j = i := neg_simple_inj Q (congrArg CPFVtx.root hij)
    subst j
    exact (congrArg CPFVtx.pt hij).symm
  · intro hf
    have hfix (x) (hx : x ∈ I.image (standardNegative Q)) : act Q.cs h x = x := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact congrArg (CPFVtx.mk (-simpleRoot i)) (hf i hi)
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      rwa [hfix _ hy]
    · intro hx
      exact Finset.mem_image.mpr ⟨x,hx,hfix x hx⟩

theorem negative_sheet (hnf : IsNF Q L u 1) {g : Q.G} (hg : g ∈ parabolic Q.cs ↑L) :
    InSheet Q (g*b) (Ablk Q F u 1 L b) := by
  have hfix := fixed_N_of_vertex_formula Q F u L b (N_point Q F u L b)
  have hbase := common_sheet_of_fixed_N Q F u L b hnf hfix
  intro A hA x hx
  have h := parabolic_fixes Q L ((hnf.2.2 x.pt).mp (hfix A hA x hx)).1 hg
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs (g*b) _
  rw [F16.Glue.geometricRepresentation_mul_apply]
  change x.pt = grp Q g (grp Q b (xv Q.chi x.root))
  rw [← hbase A hA x hx]
  exact h.symm

theorem restrict_types (I : Finset Q.B) :
    let C := Finset.univ \ I
    ∃ (G : Type) (_ : Group G) (M : CoxeterMatrix C) (cs : CoxeterSystem M G)
      (χ : Bicolouring cs) (ι : G →* Q.G),
      (∀ i j, M i j = Q.M i.val j.val) ∧ (∀ i, χ.colour i = Q.chi.colour i.val) ∧
      (∀ i, ι (cs.simple i) = Q.cs.simple i.val) ∧ Function.Injective ι ∧
      ι.range = parabolic Q.cs (↑I)ᶜ := by
  classical
  let C : Finset Q.B := Finset.univ \ I
  obtain ⟨G,inst,M,cs,ι,hM,hs,hinj⟩ := F53.EmbApi.restrict_embed Q.cs C
  let χ : Bicolouring cs :=
    { colour := fun i => Q.chi.colour i.val
      comm := fun i j h => by
        change cs.simple i * cs.simple j = cs.simple j * cs.simple i
        apply hinj
        rw [map_mul,map_mul,hs,hs]
        exact (Q.chi.comm i.val j.val h).eq }
  refine ⟨G,inst,M,cs,χ,ι,hM,fun _ => rfl,hs,hinj,?_⟩
  have he : ι '' Set.range cs.simple = Q.cs.simple '' (↑I : Set Q.B)ᶜ := by
    ext v
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i.val,(Finset.mem_sdiff.mp i.property).2,(hs i).symm⟩
    · rintro ⟨j,hj,rfl⟩
      let i : C := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
      exact ⟨_,⟨i,rfl⟩,hs i⟩
  change ι.range = Subgroup.closure _
  rw [← he,← MonoidHom.map_closure,cs.subgroup_closure_range_simple,MonoidHom.range_eq_map]

theorem component_presentation {B G : Type} [Fintype B] [DecidableEq B] [Group G] [Finite G]
    {D : CoxeterMatrix B} (cs : CoxeterSystem D G) (χ : Bicolouring cs) :
    ∃ P : ParaPres B G,
      F49.ProdApiAuxBlock.PD cs χ P ∧ Function.Bijective (pelt P) ∧
      rankP P = Fintype.card B ∧
      let f : PVtx P → CPFVtx B := fun x =>
        ⟨Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.root,
         Finsupp.mapDomain (P.e (ofLex x).1) (ofLex x).2.pt⟩
      Set.BijOn f ↑(verts (cpfP P)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP P), t ∈ cpfP P ↔ t.image f ∈ cpf cs χ) ∧
      (∀ g, ∀ x ∈ verts (cpfP P), f (pact P g x) = act cs (pelt P g) (f x)) := by
  classical
  have hh : stabF cs (∅ : Finset (CPFVtx B)) =
      (parabolic cs (↑(Finset.univ : Finset B))).map (MulAut.conj (1 : G)).toMonoidHom := by
    rw [Finset.coe_univ,F16.Glue.parabolic_univ]
    ext g
    constructor
    · intro _
      exact ⟨g,Subgroup.mem_top _,by simp⟩
    · intro _
      change Finset.image (act cs g) ∅ = ∅
      exact Finset.image_empty _
  obtain ⟨R,hR,hr⟩ := F53.PresApi.pres_core cs χ ∅ 1 Finset.univ hh
  obtain ⟨hg,hm,hc,hin,hcross,hι,_⟩ := hR
  let P : ParaPres B G :=
    { R with
      y := 1
      iota := fun j => (MulAut.conj R.y⁻¹).toMonoidHom.comp (R.iota j) }
  have hg' (j) (i : (P.Q j).B) : P.iota j ((P.Q j).cs.simple i) = cs.simple (P.e j i) := by
    change R.y⁻¹ * R.iota j ((R.Q j).cs.simple i) * (R.y⁻¹)⁻¹ = cs.simple (R.e j i)
    rw [hg]; group
  have hr' : rankP P = Fintype.card B := by simpa only [P,rankP,Finset.card_univ] using hr
  let f := fun p : Σ j, (P.Q j).B => P.e p.1 p.2
  have all : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injective _ (show Function.Injective f from hin),Finset.card_univ,
      Finset.card_univ,Fintype.card_sigma]
    exact hr'.ge
  have hsur (i : B) : ∃ p, f p = i := by
    have h : i ∈ Finset.univ.image f := all ▸ Finset.mem_univ _
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp h
    exact ⟨p,hp⟩
  have hcov (i : B) : ∃ j k, P.e j k = i := by
    obtain ⟨⟨j,k⟩,hh⟩ := hsur i
    exact ⟨j,k,hh⟩
  have hp : IsParaPres cs χ ∅ P := by
    refine ⟨?_,hm,hc,hin,hcross,?_,?_⟩
    · intro j i
      change P.iota j _ = (1 : G) * _ * 1⁻¹
      simpa only [one_mul,inv_one,mul_one] using hg' j i
    · intro j
      exact (MulAut.conj R.y⁻¹).injective.comp (hι j)
    · have heq : (⋃ j, Set.range (P.e j)) = Set.univ := by
        apply Set.eq_univ_of_forall
        intro i
        obtain ⟨j,k,hk⟩ := hcov i
        exact Set.mem_iUnion.mpr ⟨j,k,hk⟩
      rw [heq]
      simpa only [Finset.coe_univ] using hh
  have hsurG (g : G) : ∃ t, pelt P t = g := by
    change g ∈ Set.range (pelt P)
    rw [F53.Shared.range_pelt cs χ ∅ P hp]
    change Finset.image (act cs g) ∅ = ∅
    exact Finset.image_empty _
  exact ⟨P,⟨hg',hm,hc,hin,hcross,hcov⟩,⟨F53.Shared.pelt_injective cs χ ∅ P hp,hsurG⟩,hr',
    F49.prod_cpf cs χ P hg' hm hc hin hcross hcov⟩

def jColour (F : F16.Refl) : Bool := match F with | .S => false | .SR => true

def negLabel (a : Q.B →₀ ℝ) : Prop := ∃ i, InJ Q F i ∧ a = -simpleRoot i

open Classical in
theorem vertex_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    let T := pieceT Q (some F) u 1
    (T x).root = (if negLabel Q F x.root then x.root else vec Q (Q.chi.prod (!(jColour F))) x.root) ∧
    (T x).pt = (if negLabel Q F x.root then vec Q u x.pt else -(vec Q u x.pt)) := by
  classical
  have ha := ((F44.Vert.mem_verts_cpf Q.cs Q.chi x).mp hx).1
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hx
  have hd : dact (1 : Equiv.Perm Q.B) x = x := by cases x; simp [dact]
  by_cases hn : negLabel Q F x.root
  · obtain ⟨i,hi,hr⟩ := hn
    have hp : negLabel Q F x.root := ⟨i,hi,hr⟩
    simp only [if_pos hp]
    refine ⟨fixed_N_label Q F u i hi x hr,?_⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).pt = _
    rw [hd]
    cases F with
    | S => rw [Fx,F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨i,hi,hr⟩]; rfl
    | SR => rw [Fx,(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨i,hi,hr⟩]; rfl
  · simp only [if_neg hn]
    refine ⟨?_,(B_partner Q F u x hx hn).1⟩
    change (Fx Q.chi F (act Q.cs u (dact 1 x))).root = _
    rw [hd]
    cases F with
    | S =>
      change Sphi Q.chi x.root = _
      have hτ : ¬ ∃ i, (F44.Bridge.to32 Q.chi).colour i ≠ true ∧ x.root = -F32.simpleRoot i := by
        rintro ⟨i,hi,he⟩
        exact hn ⟨i, by change Q.chi.colour i = false; simpa [F44.Bridge.to32] using hi,he⟩
      rw [F44.Bridge.sphi_eq_tau Q.cs Q.chi,F32.tauC,if_neg hτ] <;> rfl
    | SR => exact F44.Vert.srphi_other Q.cs Q.chi ha hn

def colourNegative {B : Type} (c : B → Bool) (t : Bool) (a : B →₀ ℝ) : Prop :=
  ∃ i, c i = t ∧ a = -simpleRoot i

theorem colourNegative_map {B D : Type} (e : B → D) (he : Function.Injective e) (c : B → Bool)
    (c' : D → Bool) (hc : ∀ i, c i = c' (e i)) (t : Bool) (a : B →₀ ℝ) :
    colourNegative c' t (Finsupp.mapDomain e a) ↔ colourNegative c t a := by
  classical
  have hroot (i : B) : Finsupp.mapDomain e (-simpleRoot i) = -simpleRoot (e i) := by
    change Finsupp.lmapDomain ℝ ℝ e (-simpleRoot i) = _
    rw [map_neg]; exact congrArg Neg.neg (F58.XjApi.simpleRoot_mapDomain e i).symm
  constructor
  · rintro ⟨i,hi,ha⟩
    have hre : ∃ k, e k = i := by
      by_contra hn
      have hh := congrArg (fun x : D →₀ ℝ => x i) ha
      have hz : (Finsupp.mapDomain e a) i = 0 := Finsupp.mapDomain_of_notMem_range _ _ hn
      simp [hz,simpleRoot] at hh
    obtain ⟨k,rfl⟩ := hre
    exact ⟨k,(hc k).trans hi,Finsupp.mapDomain_injective he (ha.trans (hroot k).symm)⟩
  · rintro ⟨k,hk,rfl⟩
    exact ⟨e k,(hc k).symm.trans hk,hroot k⟩

open Classical in
noncomputable def restrictedAction {B G : Type} [Fintype B] [Group G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (v : G) (c : Bool) (x : CPFVtx B) : CPFVtx B :=
  if colourNegative χ.colour c x.root then ⟨x.root,F16.CoxeterSystem.geometricRepresentation cs v x.pt⟩
  else ⟨F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!c)) x.root,
    -F16.CoxeterSystem.geometricRepresentation cs v x.pt⟩

theorem action_formula (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi)) :
    pieceT Q (some F) u 1 x = restrictedAction Q.cs Q.chi u (jColour F) x := by
  classical
  obtain ⟨hr,hp⟩ := vertex_formula Q F u x hx
  have hn : negLabel Q F x.root ↔ colourNegative Q.chi.colour (jColour F) x.root := by
    cases F <;> rfl
  rw [hn] at hr hp
  unfold restrictedAction
  split <;> rename_i h <;> simp only [h,if_true,if_false] at hr hp <;> exact F58.ProjApi.cpfvtx_eq hr hp

theorem split_component_vmap {B G : Type} [Fintype B] [Group G] [Finite G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (P : ParaPres B G)
    (h : F49.ProdApiAuxBlock.PD cs χ P) (v : ∀ j, (P.Q j).G) :
    let X := memberK P (factorActions P F v)
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
    let f := F43.Shared.amap (F49.ProdApi.iotaMap P)
    Set.BijOn f (↑(verts X)) (↑(verts Y)) ∧
      (∀ t ⊆ verts X, t ∈ X ↔ t.image f ∈ Y) := by
  classical
  let m := F49.ProdApi.iotaMap P
  obtain ⟨hm,hfc,_⟩ := F49.prod_cpf cs χ P h.gen h.mat h.col h.inj h.cross h.cov
  let H := F43.Transport.vmap_orbitC (cpfP P) (cpf cs χ) (factorActions P F v)
    (restrictedAction cs χ (pelt P v) (jColour F)) m (F18.cpfP_isComplex P) (F16.cpf_isComplex cs χ)
    (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      have hy := (F49.ProdApi.mem_verts_cpfP j y).1 hx
      let C := P.Q j
      have hy' := untwisted_maps_face C F (v j) ((F11.Iso.mem_verts _ y).mp hy)
      rw [Finset.image_singleton] at hy'
      exact (F49.ProdApi.mem_verts_cpfP j _).2 ((F11.Iso.mem_verts _ _).mpr hy')
    ) hm hfc (by
      intro x hx
      obtain ⟨j,y,rfl⟩ := F49.ProdApi.exists_toLex x
      have hy := (F49.ProdApi.mem_verts_cpfP j y).1 hx
      let C := P.Q j
      let e := P.e j
      change CPFVtx.mk (Finsupp.mapDomain e (pieceT C (some F) (v j) 1 y).root)
          (Finsupp.mapDomain e (pieceT C (some F) (v j) 1 y).pt) =
        restrictedAction cs χ (pelt P v) (jColour F)
          ⟨Finsupp.mapDomain e y.root,Finsupp.mapDomain e y.pt⟩
      rw [action_formula C F (v j) y hy]
      unfold restrictedAction
      have hn := colourNegative_map e (h.e_inj j) C.chi.colour χ.colour (h.col j) (jColour F) y.root
      dsimp only
      rw [hn]
      split
      · rw [F49.ProdApiAuxBlock.pelt_act h]
      · rw [F49.ProdApiAuxBlock.prod_block h,F49.ProdApiAuxBlock.pelt_act h]
        apply congrArg (CPFVtx.mk _)
        exact map_neg (Finsupp.lmapDomain ℝ ℝ e) _)
  exact ⟨H.1,H.2.1⟩

theorem split_component_action {B G : Type} [Fintype B] [Group G] [Finite G] {D : CoxeterMatrix B}
    (cs : CoxeterSystem D G) (χ : Bicolouring cs) (P : ParaPres B G)
    (h : F49.ProdApiAuxBlock.PD cs χ P) (v : ∀ j, (P.Q j).G) :
    SimpIso (memberK P (factorActions P F v))
      (orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))) := by
  obtain ⟨hb,hf⟩ := split_component_vmap F cs χ P h v
  exact F43.Shared.simpIso_of_vmap _ _ (F16.orbitC_isComplex _ _ (F18.cpfP_isComplex P))
    (F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)) _ hb hf

theorem point_projection {D G : Type} [Fintype D] [Group G] [Finite G] {M : CoxeterMatrix D}
    (cs : CoxeterSystem M G) (e : D → Q.B) (he : Function.Injective e)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    ∃ P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ),
      (∀ g x, P (vec Q (ι g) x) = F16.CoxeterSystem.geometricRepresentation cs g (P x)) ∧
      ∀ (I : Finset Q.B) (c : Bool) (x : CPFVtx Q.B),
        (F58.psiJ0 Q.cs e I c x).pt = P (vec Q (if c then 1 else (I.toList.map Q.cs.simple).prod) x.pt) := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights cs
  let P : (Q.B →₀ ℝ) →ₗ[ℝ] (D →₀ ℝ) := ∑ i, (form Q (simpleRoot (e i))).smulRight (ω i)
  let E := Finsupp.lmapDomain ℝ ℝ e
  have hp (x : Q.B →₀ ℝ) (k : D) : F16.CoxeterMatrix.geometricForm M (simpleRoot k) (P x) =
      form Q (simpleRoot (e k)) x := by
    simp [P,LinearMap.sum_apply,LinearMap.smulRight_apply,map_sum,form,hw]
  have hid (v : D →₀ ℝ) : P (E v) = v := by
    apply sub_eq_zero.mp
    apply F58.BaseApi.form_eq_zero cs
    intro k
    rw [map_sub,hp]
    exact sub_eq_zero.mpr (F49.BaseApi.form_mapDomain e hM k v)
  refine ⟨P,?_,?_⟩
  · intro g x
    let n := x - E (P x)
    have ho (k : D) : form Q (simpleRoot (e k)) n = 0 := by
      dsimp only [n]; rw [map_sub]
      exact sub_eq_zero.mpr ((hp x k).symm.trans (F49.BaseApi.form_mapDomain e hM k (P x)).symm)
    have hf : vec Q (ι g) n = n := F49.BaseApi.transport_fix Q.cs cs e ι hi n ho g
    have hn : P n = 0 := by dsimp only [n]; rw [map_sub,hid,sub_self]
    have hh : E (P x) + n = x := by dsimp [n]; abel
    calc
      _ = P (grp Q (ι g) (E (P x) + n)) := congrArg (fun a => P (grp Q (ι g) a)) hh.symm
      _ = _ := by
        rw [map_add,show grp Q (ι g) n = n from hf,
          show grp Q (ι g) (E (P x)) = E (F16.CoxeterSystem.geometricRepresentation cs g (P x)) from
            F49.BaseApi.transport_apply Q.cs cs e hM ι hi g _,map_add,hid,hn,add_zero]
  · intro I c x
    apply F58.ProjApi.psi_pt Q.cs e he
    intro k
    rw [map_sub,F49.BaseApi.form_mapDomain e hM,hp]
    exact sub_self _

theorem nestedDomains {B C D : Type} (f : B → C) (g : C → D) (x : B →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f x) = Finsupp.mapDomain (g ∘ f) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add,ha,hb]
  | single i c => simp

section LinkN

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b : Q.G)

variable (A : Finset (AtomOf (CPFVtx Q.B)))

theorem link_find_sheet {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {δ : Equiv.Perm Q.B}
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hσ : σ ∈ piece Q (some F) u δ) :
    ∃ b, InSheet Q b σ := by
  classical
  have hc := (Finset.mem_filter.mp hσ).2
  obtain ⟨⟨f, b⟩, _, hfb⟩ := Finset.mem_image.mp hc
  refine ⟨b, ?_⟩
  intro A hA x hx
  have hx' : x ∈ σ.biUnion AtomOf.val := Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  rw [← hfb] at hx'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
  rfl

noncomputable def faceTypes : Finset Q.B := by
  classical
  exact Finset.univ.filter fun i => ∃ a ∈ A, HasType Q a i

theorem mem_faceTypes (i : Q.B) :
    i ∈ faceTypes Q A ↔ ∃ a ∈ A, HasType Q a i := by
  classical
  simp [faceTypes]

theorem faceTypes_colour (hn : IsNFace Q F A) {i : Q.B} (hi : i ∈ faceTypes Q A) :
    InJ Q F i := by
  obtain ⟨a,ha,x,hx,hr⟩ := (mem_faceTypes Q A i).1 hi
  obtain ⟨j,hj,he⟩ := (hn.2 a ha).2 x hx
  exact neg_simple_inj Q (he.symm.trans hr) ▸ hj

theorem faceTypes_card (hnf : IsNF Q L u 1) (hn : IsNFace Q F A)
    (hsub : A ⊆ Ablk Q F u 1 L b) (hs : InSheet Q b A) :
    (faceTypes Q A).card = A.card := by
  classical
  let I := faceTypes Q A
  have existsType (a : A) : ∃ i, HasType Q a.val i := by
    have hn : IsNAtom Q F a.val := hn.2 a a.property
    obtain ⟨x,hx⟩ := hn.1
    obtain ⟨i,_,hr⟩ := hn.2 x hx
    exact ⟨i,x,hx,hr⟩
  let f (a : A) : I := ⟨Classical.choose (existsType a), (mem_faceTypes Q A _).2
    ⟨a.val,a.property,Classical.choose_spec (existsType a)⟩⟩
  have hf (a : A) : HasType Q a.val (f a).val := Classical.choose_spec (existsType a)
  have hinj : Function.Injective f := by
    intro a a' he
    obtain ⟨x,hx,hr⟩ := hf a
    obtain ⟨y,hy,hr'⟩ := hf a'
    have hroot := hr.trans ((congrArg (fun i : I => -simpleRoot i.val) he).trans hr'.symm)
    have hpt := (hs a a.property x hx).trans ((congrArg (fun r => grp Q b (xv Q.chi r)) hroot).trans
      (hs a' a'.property y hy).symm)
    have hexy : x = y := by cases x; cases y; exact congrArg₂ CPFVtx.mk hroot hpt
    apply Subtype.ext
    apply congrArg AtomOf.mk
    rw [negative_singleton Q F u L b hnf (hsub a.property) x hx,
      negative_singleton Q F u L b hnf (hsub a'.property) y hy, hexy]
  have hsurj : Function.Surjective f := by
    intro i
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_faceTypes Q A i.val).1 i.property
    let v : A := ⟨a,ha⟩
    obtain ⟨y,hy,hr'⟩ := hf v
    change y ∈ a.val at hy
    rw [negative_singleton Q F u L b hnf (hsub ha) x hx, Finset.mem_singleton] at hy
    refine ⟨v,Subtype.ext (neg_simple_inj Q (hr'.symm.trans ?_))⟩
    rwa [hy]
  simpa [I] using (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).symm

theorem canonical_face (hn : IsNFace Q F A) {g : Q.G} (hs : InSheet Q g A) :
    underlying Q A = ((faceTypes Q A).image (standardNegative Q)).image (act Q.cs g) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,hi,hr⟩ := (hn.2 a ha).2 x hx
    have hm := (mem_faceTypes Q A i).2 ⟨a,ha,x,hx,hr⟩
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem (standardNegative Q) hm,?_⟩
    have hpt := hs a ha x hx
    rw [hr] at hpt
    cases x
    exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
  · intro hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha,x,hx,hr⟩ := (mem_faceTypes Q A i).1 hi
    have hpt := hs a ha x hx
    rw [hr] at hpt
    have he : act Q.cs g (standardNegative Q i) = x := by
      cases x
      exact congrArg₂ CPFVtx.mk hr.symm hpt.symm
    rw [he]
    exact Finset.mem_biUnion.mpr ⟨a,ha,hx⟩

theorem face_stab (hnf : IsNF Q L u 1) (hsub : A ⊆ Ablk Q F u 1 L b) (hs : InSheet Q b A) :
    b⁻¹*u*b ∈ stabF Q.cs ((faceTypes Q A).image (standardNegative Q)) := by
  rw [in_stab_negative]
  intro i hi
  obtain ⟨a,ha,x,hx,hr⟩ := (mem_faceTypes Q A i).1 hi
  have hb := hs a ha x hx
  have hb' := negative_sheet Q F u L b hnf hnf.2.1 a (hsub ha) x hx
  rw [hr] at hb hb'
  change vec Q (b⁻¹*u*b) _ = _
  rw [show b⁻¹*u*b = b⁻¹*(u*b) by group,vec_mul]
  change vec Q b⁻¹ (grp Q (u*b) _) = _
  rw [← hb',hb]
  exact vec_inv Q b _

theorem face_link_eq (ha : A ∈ piece Q (some F) u 1) :
    link (piece Q (some F) u 1) A =
    orbitC (link (cpf Q.cs Q.chi) (underlying Q A)) (pieceT Q (some F) u 1) :=
  F43.link_orbitC _ _ (F16.cpf_isComplex Q.cs Q.chi) _ ha

theorem face_link_maps (ha : A ∈ piece Q (some F) u 1) :
    let t := underlying Q A
    Set.MapsTo (pieceT Q (some F) u 1) (↑(verts (link (cpf Q.cs Q.chi) t))) (↑(verts (link (cpf Q.cs Q.chi) t))) := by
  classical
  dsimp only
  let t := underlying Q A
  let T := pieceT Q (some F) u 1
  have ht : t ∈ cpf Q.cs Q.chi := cpf_union Q F u ha
  have he : t.image T = t := by
    have him := Finset.mem_image_of_mem (fun a => a.biUnion AtomOf.val) ha
    unfold piece at him
    rw [(F16.orbitC_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)).1] at him
    exact (Finset.mem_filter.mp him).2
  intro x hx
  have hx' := (F11.Iso.mem_verts _ x).mp hx
  obtain ⟨hx₁,hd,hu⟩ := Finset.mem_filter.mp hx'
  have hv := F16.cpf_face_subset_verts Q.cs Q.chi _ hx₁ (Finset.mem_singleton_self x)
  apply (F11.Iso.mem_verts _ _).mpr
  apply Finset.mem_filter.mpr
  have h₁ := untwisted_maps_face Q F u hx₁
  have h₂ := untwisted_maps_face Q F u hu
  change ({x} : Finset _).image T ∈ _ at h₁
  change (({x} : Finset _) ∪ t).image T ∈ _ at h₂
  rw [Finset.image_singleton] at h₁
  rw [Finset.image_union,Finset.image_singleton,he] at h₂
  refine ⟨h₁,?_,h₂⟩
  apply Finset.disjoint_singleton_left.mpr
  intro hmem
  change T x ∈ t at hmem
  rw [← he] at hmem
  obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hmem
  have hy' := F16.cpf_face_subset_verts Q.cs Q.chi _ ht hy
  have heq := untwisted_injOn Q F u hy' hv hyx
  exact (Finset.disjoint_singleton_left.mp hd) (heq ▸ hy)

theorem face_action_link_data (hnf : IsNF Q L u 1) (ha : A ∈ piece Q (some F) u 1)
    (hn : IsNFace Q F A) (hs : InSheet Q b A) (hsub : A ⊆ Ablk Q F u 1 L b) {D G : Type} [Fintype D] [Group G] [Finite G]
    {M : CoxeterMatrix D} (cs : CoxeterSystem M G) (χ : Bicolouring cs) (e : D → Q.B)
    (he : Function.Injective e) (hr : ∀ i, i ∉ faceTypes Q A ↔ ∃ k, e k = i)
    (hM : ∀ i j, M i j = Q.M (e i) (e j)) (hc : ∀ i, χ.colour i = Q.chi.colour (e i))
    (ι : G →* Q.G) (hi : ∀ i, ι (cs.simple i) = Q.cs.simple (e i)) :
    let I := faceTypes Q A
    let c := jColour F
    let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
    let X := link (piece Q (some F) u 1) A
    ∃ v : G, (b⁻¹*u*b = (if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod) * ι v *
      (if c then (1 : Q.G) else (I.toList.map Q.cs.simple).prod)⁻¹) ∧ let Y := orbitC (cpf cs χ) (restrictedAction cs χ v c)
      Set.BijOn (F43.Shared.amap φ) (↑(verts X)) (↑(verts Y)) ∧
      (∀ τ ⊆ verts X, τ ∈ X ↔ τ.image (F43.Shared.amap φ) ∈ Y) := by
  classical
  let I := faceTypes Q A
  let c := jColour F
  let k : Q.G := if c then 1 else (I.toList.map Q.cs.simple).prod
  have hI (i) (h : i ∈ I) : Q.chi.colour i = c := faceTypes_colour Q F A hn h
  have hh := face_stab Q F u L b A hnf hsub hs
  obtain ⟨v,hv⟩ := (F58.BaseApi.stab_sigma_iff Q.cs Q.chi I c hI cs e hr ι hi _).1 hh
  change b⁻¹*u*b = k*ι v*k⁻¹ at hv
  have hkk : k*k = 1 := F58.ProjApi.z_mul_self Q.cs Q.chi I c hI
  have hki : k⁻¹ = k := inv_eq_of_mul_eq_one_left hkk
  let w := k*b⁻¹
  have heq : w*u = ι v*w := by
    calc w*u = k*(b⁻¹*u*b)*b⁻¹ := by dsimp [w]; group
         _ = (k*k)*(ι v*(k*b⁻¹)) := by rw [hv,hki]; group
         _ = ι v*w := by rw [hkk,one_mul]
  obtain ⟨P,hact,hpt⟩ := point_projection Q cs e he hM ι hi
  let φ := fun x => F58.psiJ0 Q.cs e I c (act Q.cs b⁻¹ x)
  let X := link (cpf Q.cs Q.chi) (underlying Q A)
  have H : Set.BijOn φ (↑(verts X)) (↑(verts (cpf cs χ))) ∧
      (∀ s ⊆ verts X, s ∈ X ↔ s.image φ ∈ cpf cs χ) ∧
      ∀ v ∈ verts X, Finsupp.mapDomain e (φ v).root = v.root := by
    dsimp only [X]
    rw [canonical_face Q F A hn hs]
    exact F58.psi_translate Q.cs Q.chi I c hI cs χ e he hr hM hc b
  have Hpt (x : CPFVtx Q.B) : (φ x).pt = P (vec Q w x.pt) := by
    change (F58.psiJ0 _ _ _ _ _).pt = _
    rw [hpt]; change P (vec Q k (vec Q b⁻¹ _)) = _
    rw [← vec_mul]
  have hp (a : D →₀ ℝ) : vec Q (Q.chi.prod (!c)) (Finsupp.mapDomain e a) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!c)) a) := by
    rw [show vec Q (Q.chi.prod (!c)) (Finsupp.mapDomain e a) = _ from
      F49.BaseApi.prod_mapDomain Q.cs Q.chi cs χ e he hM hc (!c) a]
    rw [Finset.sum_eq_zero,sub_zero]
    intro i h
    simp only [Finset.mem_filter] at h
    obtain ⟨_,hh,hi⟩ := h
    have hm : i ∈ I := by
      by_contra hn; obtain ⟨j,hj⟩ := (hr i).1 hn; exact hi j hj
    have hbad := (hI i hm).symm.trans hh
    cases hbc : c <;> simp [hbc] at hbad
  dsimp only
  refine ⟨v,hv,?_⟩
  rw [face_link_eq Q F u A ha]
  let T := pieceT Q (some F) u 1
  have ht := cpf_union Q F u ha
  have htr := F43.Transport.vmap_orbitC (link (cpf Q.cs Q.chi) (underlying Q A)) (cpf cs χ)
    T (restrictedAction cs χ v c) φ (link_complex (F16.cpf_isComplex Q.cs Q.chi) ht)
    (F16.cpf_isComplex cs χ) (face_link_maps Q F u A ha) H.1 H.2.1 (by
      intro x hx
      have hx' := (F11.Iso.mem_verts _ x).mp hx
      have hxv := F16.cpf_face_subset_verts Q.cs Q.chi _ (Finset.mem_filter.mp hx').1 (Finset.mem_singleton_self x)
      have hrx : Finsupp.mapDomain e (φ x).root = x.root := H.2.2 x hx
      have htx : Finsupp.mapDomain e (φ (T x)).root = (T x).root :=
        H.2.2 _ (face_link_maps Q F u A ha hx)
      have hn : colourNegative Q.chi.colour c x.root ↔ colourNegative χ.colour c (φ x).root := by
        rw [← hrx]; exact colourNegative_map e he _ _ hc c _
      have hlin : P (vec Q w (vec Q u x.pt)) = F16.CoxeterSystem.geometricRepresentation cs v (φ x).pt := by
        rw [Hpt,← vec_mul,heq,vec_mul,hact]
      have hT : T x = restrictedAction Q.cs Q.chi u c x := action_formula Q F u x hxv
      unfold restrictedAction at hT ⊢
      by_cases hy : colourNegative Q.chi.colour c x.root
      · rw [if_pos hy] at hT
        rw [if_pos (hn.mp hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          exact htx.trans ((congrArg CPFVtx.root hT).trans hrx.symm)
        · rw [Hpt]; exact (congrArg (fun a => P (vec Q w a)) (congrArg CPFVtx.pt hT)).trans hlin
      · rw [if_neg hy] at hT
        rw [if_neg (mt hn.mpr hy)]
        apply F58.ProjApi.cpfvtx_eq
        · apply Finsupp.mapDomain_injective he
          rw [htx,show (T x).root = vec Q (Q.chi.prod (!c)) x.root from congrArg CPFVtx.root hT,← hrx,hp]
        · rw [Hpt,show (T x).pt = -vec Q u x.pt from congrArg CPFVtx.pt hT]
          change P (grp Q w (-vec Q u x.pt)) = _
          rw [map_neg,map_neg]
          exact congrArg Neg.neg hlin)
  exact ⟨htr.1,htr.2.1⟩

end LinkN

theorem link_prod_one_except {G : Type} [Group G] {n : ℕ} (f : Fin n → G) (i : Fin n)
    (hf : ∀ j, j ≠ i → f j = 1) : (List.ofFn f).prod = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => f j.succ) = fun _ => 1 := funext fun j => hf _ j.succ_ne_zero
      simp [ht]
    | succ k =>
      rw [hf 0 (Ne.symm k.succ_ne_zero),one_mul]
      apply ih
      intro j hj
      exact hf _ (fun h => hj (Fin.succ_injective _ h))

def link_peltHom {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (χ : Bicolouring cs) (P : ParaPres B G)
    (hP : F49.ProdApiAuxBlock.PD cs χ P) : ((j : Fin P.r) → (P.Q j).G) →* G where
  toFun := pelt P
  map_one' := by classical simp [pelt]
  map_mul' f g := by
    classical
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← Finsupp.sum_single x]
    conv_rhs => rw [← Finsupp.sum_single x]
    unfold Finsupp.sum
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨j,k,rfl⟩ := hP.cov i
    rw [← Finsupp.mapDomain_single (f := P.e j)]
    rw [F16.Glue.geometricRepresentation_mul_apply cs,
      F49.ProdApiAuxBlock.pelt_act hP (f*g) j,
      F49.ProdApiAuxBlock.pelt_act hP g j,
      F49.ProdApiAuxBlock.pelt_act hP f j]
    exact congrArg (Finsupp.mapDomain (P.e j))
      (F16.Glue.geometricRepresentation_mul_apply (P.Q j).cs (f j) (g j) _)

theorem link_peltSingle {B G : Type} [Group G] (P : ParaPres B G)
    (j : Fin P.r) (a : (P.Q j).G) : pelt P (Pi.mulSingle j a) = P.iota j a := by
  classical
  unfold pelt
  rw [link_prod_one_except _ j]
  · simp
  · intro k hk
    simp [Pi.mulSingle, hk, Ne.symm hk]

theorem link_components {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {L : Finset Q.B}
    (hn : IsNF Q L u 1) {A : Finset (AtomOf (CPFVtx Q.B))}
    (ha : A ∈ piece Q (some F) u 1) (hN : IsNFace Q F A) :
    ∃ (D : Components Q) (I : Finset Q.B) (v : (j : Fin D.r) → (D.C j).G) (g : Q.G),
      I.card = A.card ∧ (∀ i ∈ I, InJ Q F i) ∧
      (∀ i, i ∉ I ↔ ∃ j k, D.e j k = i) ∧ g * u * g⁻¹ = D.incl v ∧
      dim (link (piece Q (some F) u 1) A) + 1 = ∑ j, (dim (piece (D.C j) (some F) (v j) 1) + 1) := by
  classical
  obtain ⟨b,hs⟩ := link_find_sheet ha
  have hb : A ∈ Ublk Q F u 1 L b := Finset.mem_filter.mpr
    ⟨ha,1,(parabolic Q.cs ↑L).one_mem,by simpa using hs⟩
  have hsub : A ⊆ Ablk Q F u 1 L b := fun a h => Finset.mem_filter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨A,hb,h⟩,hN.2 a h⟩
  let I := faceTypes Q A
  let J := Finset.univ \ I
  obtain ⟨G,inst,M,cs,χ,ι,hM,hc,hi,hin,_⟩ := restrict_types Q I
  letI : Group G := inst
  letI : Finite G := Finite.of_injective ι hin
  let e : J → Q.B := Subtype.val
  have hr (i) : i ∉ I ↔ ∃ j : J, e j = i := by
    constructor
    · intro hj; exact ⟨⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩,rfl⟩
    · rintro ⟨j,rfl⟩; exact (Finset.mem_sdiff.mp j.property).2
  obtain ⟨P,hP,hbij,_,_⟩ := component_presentation cs χ
  obtain ⟨q,hq,hV,hS⟩ := face_action_link_data Q F u L b A hn ha hN hs hsub cs χ e
    Subtype.val_injective hr hM hc ι hi
  obtain ⟨v,rfl⟩ := hbij.2 q
  let D : Components Q := {
    r := P.r, C := P.Q, e := fun j => e ∘ P.e j
    inj := Subtype.val_injective.comp hP.inj
    mat := fun j a b => (hP.mat j a b).trans (hM _ _)
    colour := fun j a => (hP.col j a).trans (hc _)
    cross := fun j k hjk a d => (hM _ _).symm.trans (hP.cross j k a d hjk)
    incl := ι.comp (link_peltHom cs χ P hP)
    gen := by
      intro j i
      change ι (pelt P (Pi.mulSingle j _)) = _
      rw [link_peltSingle,hP.gen,hi]
      rfl
    act := by
      intro t j a
      change grp Q (ι (pelt P t)) (Finsupp.mapDomain (e ∘ P.e j) a) =
        Finsupp.mapDomain (e ∘ P.e j) (grp (P.Q j) (t j) a)
      rw [← nestedDomains,← nestedDomains]
      exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi (pelt P t) _).trans
        (congrArg (Finsupp.mapDomain e) (F49.ProdApiAuxBlock.pelt_act hP t j a)) }
  let z : Q.G := if jColour F then 1 else (I.toList.map Q.cs.simple).prod
  refine ⟨D,I,v,(b*z)⁻¹,faceTypes_card Q F u L b A hn hN hsub hs,
    fun i hi => faceTypes_colour Q F A hN hi,?_,?_,?_⟩
  · intro i
    constructor
    · intro h
      obtain ⟨p,rfl⟩ := (hr i).1 h
      obtain ⟨j,k,hk⟩ := hP.cov p
      exact ⟨j,k,congrArg e hk⟩
    · rintro ⟨j,k,rfl⟩
      exact (hr _).2 ⟨P.e j k,rfl⟩
  · change (b*z)⁻¹*u*((b*z)⁻¹)⁻¹ = ι (pelt P v)
    change b⁻¹*u*b = z*ι (pelt P v)*z⁻¹ at hq
    calc _ = z⁻¹*(b⁻¹*u*b)*z := by group
         _ = _ := by rw [hq]; group
  · let X := link (piece Q (some F) u 1) A
    let Y := orbitC (cpf cs χ) (restrictedAction cs χ (pelt P v) (jColour F))
    have hX : IsComplex X := link_complex (piece_complex Q F u 1) ha
    have hY : IsComplex Y := F16.orbitC_isComplex _ _ (F16.cpf_isComplex cs χ)
    have hXY := F43.Shared.simpIso_of_vmap X Y hX hY _ hV hS
    have hXZ := F11.Iso.simpIso_trans hXY (F11.Iso.simpIso_symm _ _ (split_component_action F cs χ P hP v))
    change dim X + 1 = ∑ j, (dim (piece (P.Q j) (some F) (v j) 1) + 1)
    rw [(F11.simpIso_homIso _ _ hXZ).1]
    exact factor_dim F P v

namespace NormalTransfer

variable (Q : CoxFactor) (L : Finset Q.B)

theorem form_move (g : Q.G) (a b : Q.B →₀ ℝ) :
    form Q (vec Q g⁻¹ a) b = form Q a (vec Q g b) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs g (vec Q g⁻¹ a) b
  change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs g
    (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ a)) (vec Q g b) = _ at h
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

theorem eq_of_pairings (x y : Q.B →₀ ℝ) (h : ∀ a, form Q a x = form Q a y) : x = y := by
  by_contra hn
  have hp := F8.geometricForm_pos Q.cs (x-y) (sub_ne_zero.mpr hn)
  change 0 < form Q (x-y) (x-y) at hp
  rw [map_sub,h (x-y),sub_self] at hp
  exact (lt_irrefl _ hp)

/-- Represent restriction of the ambient transverse functional by a vector
in the geometric representation of the component. -/
theorem restricted_vector (C : CoxFactor) (j : (C.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ)) (E : Q.B →₀ ℝ) :
    ∃ q : C.B →₀ ℝ, ∀ a, form C a q = form Q (j a) E := by
  classical
  obtain ⟨ω,hw⟩ := F44.Bridge.exists_fundamentalWeights C.cs
  let q := ∑ i, form Q (j (simpleRoot i)) E • ω i
  have hq (k : C.B) : form C (simpleRoot k) q = form Q (j (simpleRoot k)) E := by
    dsimp only [q]
    rw [map_sum]
    simp [form,hw,smul_eq_mul]
  refine ⟨q,fun a => ?_⟩
  change F8.CoxeterMatrix.geometricForm C.M a q = _
  rw [F8.CH.form_eq_sum]
  conv_rhs => rw [← Finsupp.sum_single a]
  unfold Finsupp.sum
  rw [map_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change a k * form C (simpleRoot k) q = form Q (j (Finsupp.single k (a k))) E
  rw [hq,← Finsupp.smul_single_one,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem fixed_simple (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ form Q (simpleRoot i) x = 0 := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _ ↔ _
  rw [F16.Glue.geometricRepresentation_simple_apply,sub_eq_self]
  constructor
  · intro h
    have hr := F16.Glue.root_ne_zero Q.cs (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i).1
    have hc := (smul_eq_zero.mp h).resolve_right hr
    change 2 * form Q (simpleRoot i) x = 0 at hc
    linarith
  · intro h
    change (2 * form Q (simpleRoot i) x) • simpleRoot i = 0
    rw [h,mul_zero,zero_smul]

theorem dlin_id (x : Q.B →₀ ℝ) : dlin Q (1 : Equiv.Perm Q.B) x = x := by
  change Finsupp.mapDomain id x = x
  rw [Finsupp.mapDomain_id]

noncomputable def atIndex (D : Components Q) (j : Fin D.r) :
    (D.C j).G →* ((k : Fin D.r) → (D.C k).G) where
  toFun a := Function.update (1 : (k : Fin D.r) → (D.C k).G) j a
  map_one' := by
    funext k
    by_cases h : k = j
    · subst k; simp [Pi.mulSingle]
    · simp [Pi.mulSingle,h]
  map_mul' a b := by
    funext k
    by_cases h : k = j
    · subst k; simp [Pi.mulSingle]
    · simp [Pi.mulSingle,h]

end NormalTransfer

open NormalTransfer in
theorem parabolic_tuple {Q : CoxFactor} (D : Components Q) (S : (j : Fin D.r) → Finset (D.C j).B) (g : Q.G) :
    g ∈ parabolic Q.cs ↑(D.support S) ↔ ∃ v : (j : Fin D.r) → (D.C j).G,
      (∀ j, v j ∈ parabolic (D.C j).cs ↑(S j)) ∧ D.incl v = g := by
  classical
  let H := parabolic Q.cs ↑(D.support S)
  have hgen (j : Fin D.r) (i : (D.C j).B) (hi : i ∈ S j) : Q.cs.simple (D.e j i) ∈ H := by
    apply Subgroup.subset_closure
    exact ⟨D.e j i,Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩,rfl⟩
  constructor
  · intro hg
    change g ∈ Subgroup.closure (Q.cs.simple '' (↑(D.support S) : Set Q.B)) at hg
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨b,hb,rfl⟩ := ha
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      refine ⟨Pi.mulSingle j ((D.C j).cs.simple i),?_,D.gen j i⟩
      intro k
      by_cases h : k = j
      · subst k
        simp only [Pi.mulSingle,Function.update_self]
        exact Subgroup.subset_closure ⟨i,hi,rfl⟩
      · simpa [Pi.mulSingle,h] using (parabolic (D.C k).cs ↑(S k)).one_mem
    | one => exact ⟨1,fun j => (parabolic (D.C j).cs ↑(S j)).one_mem,map_one D.incl⟩
    | mul a b _ _ ia ib =>
      obtain ⟨x,hx,rfl⟩ := ia
      obtain ⟨y,hy,rfl⟩ := ib
      exact ⟨x*y,fun j => (parabolic (D.C j).cs ↑(S j)).mul_mem (hx j) (hy j),map_mul _ _ _⟩
    | inv a _ ia =>
      obtain ⟨x,hx,rfl⟩ := ia
      exact ⟨x⁻¹,fun j => (parabolic (D.C j).cs ↑(S j)).inv_mem (hx j),map_inv _ _⟩
  · rintro ⟨v,hv,rfl⟩
    have hsingle (j : Fin D.r) (w : (D.C j).G) (hw : w ∈ parabolic (D.C j).cs ↑(S j)) :
        D.incl (Pi.mulSingle j w) ∈ H := by
      let f := D.incl.comp (atIndex Q D j)
      change f w ∈ H
      change w ∈ Subgroup.closure ((D.C j).cs.simple '' (↑(S j) : Set (D.C j).B)) at hw
      induction hw using Subgroup.closure_induction with
      | mem a ha =>
        obtain ⟨i,hi,rfl⟩ := ha
        change D.incl (Pi.mulSingle j ((D.C j).cs.simple i)) ∈ H
        rw [D.gen]
        exact hgen j i hi
      | one => rw [map_one]; exact H.one_mem
      | inv a _ ih => rw [map_inv]; exact H.inv_mem ih
      | mul a b _ _ ia ib => rw [map_mul]; exact H.mul_mem ia ib
    let restrict (s : Finset (Fin D.r)) : (k : Fin D.r) → (D.C k).G :=
      fun k => if k ∈ s then v k else 1
    have hs (s : Finset (Fin D.r)) : D.incl (restrict s) ∈ H := by
      induction s using Finset.induction_on with
      | empty =>
        have he : restrict ∅ = 1 := by funext k; simp [restrict]
        rw [he,map_one]
        exact H.one_mem
      | insert j s hjs ih =>
        have he : restrict (insert j s) = Pi.mulSingle j (v j) * restrict s := by
          funext k
          by_cases h : k = j
          · subst k; simp [restrict,Pi.mulSingle,hjs]
          · simp [restrict,Pi.mulSingle,h]
        rw [he,map_mul]
        exact H.mul_mem (hsingle j (v j) (hv j)) ih
    have hall : restrict Finset.univ = v := by funext k; simp [restrict]
    simpa only [hall] using hs Finset.univ

open NormalTransfer in
theorem component_nf {Q : CoxFactor} (D : Components Q) (S : (j : Fin D.r) → Finset (D.C j).B)
    (v : (j : Fin D.r) → (D.C j).G) (hn : ∀ j, IsNF (D.C j) (S j) (v j) 1) :
    IsNF Q (D.support S) (D.incl v) 1 := by
  classical
  have hmem := (parabolic_tuple D S (D.incl v)).2 ⟨v,fun j => (hn j).2.1,rfl⟩
  refine ⟨fun _ => Iff.rfl,hmem,?_⟩
  intro x
  change grp Q (D.incl v) (dlin Q 1 x) = x ↔ _
  rw [dlin_id]
  constructor
  · intro hx
    refine ⟨?_,rfl⟩
    intro k hk
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    let E := Finsupp.lmapDomain ℝ ℝ (D.e j)
    obtain ⟨y,hy⟩ := restricted_vector Q (D.C j) E x
    have hf : grp (D.C j) (v j) y = y := by
      apply eq_of_pairings (D.C j)
      intro a
      calc
        form (D.C j) a (vec (D.C j) (v j) y) =
            form (D.C j) (vec (D.C j) (v j)⁻¹ a) y := (form_move (D.C j) _ _ _).symm
        _ = form Q (E (grp (D.C j) (v j)⁻¹ a)) x := hy _
        _ = form Q (grp Q (D.incl v) (E (grp (D.C j) (v j)⁻¹ a))) (grp Q (D.incl v) x) :=
          (F16.Glue.geometricForm_geometricRepresentation Q.cs _ _ _).symm
        _ = form (D.C j) a y := by
          rw [hx,hy]
          change form Q (grp Q (D.incl v) (Finsupp.mapDomain (D.e j) _)) _ = _
          rw [D.act,show grp (D.C j) (v j) (grp (D.C j) (v j)⁻¹ a) = a from
            F16.Glue.geometricRepresentation_apply_inv_apply (D.C j).cs (v j) a] <;> rfl
    have hpy : pLin (D.C j) (v j) 1 y = y := by
      change grp (D.C j) (v j) (dlin (D.C j) 1 y) = _
      rwa [dlin_id]
    have hzero := (fixed_simple (D.C j) i y).1 ((((hn j).2.2 y).1 hpy).1 i hi)
    apply (fixed_simple Q (D.e j i) x).2
    have he : E (simpleRoot i) = simpleRoot (D.e j i) := by
      change Finsupp.mapDomain (D.e j) (Finsupp.single i 1) = _
      rw [Finsupp.mapDomain_single] <;> rfl
    rw [← he,← hy,hzero]
  · rintro ⟨hs,_⟩
    exact parabolic_fixes Q (D.support S) hs hmem

theorem positive_supported_parabolic_orbit (Q : CoxFactor) (S : Finset Q.B)
    (a : Q.B →₀ ℝ) (ha : a ∈ positiveRoots Q.cs) (hs : ∀ i, i ∉ S → a i = 0) :
    ∃ g ∈ parabolic Q.cs ↑S, ∃ i ∈ S, grp Q g (simpleRoot i) = a := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  let P := parabolic Q.cs ↑S
  let b (g : Q.G) := grp Q g a
  let E := Finset.univ.filter (fun g : Q.G =>
    g ∈ P ∧ b g ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → b g i = 0)
  have mem (g : Q.G) : g ∈ E ↔ g ∈ P ∧ b g ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → b g i = 0 := by
    simp [E]
  have h1 : (1 : Q.G) ∈ E := (mem _).2 ⟨P.one_mem, by simpa [b,grp] using ha, by simpa [b,grp] using hs⟩
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image E (fun g => ∑ i, b g i) ⟨1,h1⟩
  obtain ⟨hwP,hp,hsub⟩ := (mem _).1 hw
  have hpos := F8.geometricForm_pos Q.cs (b w) (F16.Glue.root_ne_zero Q.cs hp.1)
  rw [F8.CH.form_eq_sum] at hpos
  obtain ⟨i,hi,hform⟩ : ∃ i ∈ S, 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (b w) := by
    by_contra! h
    apply (not_lt_of_ge (Finset.sum_nonpos fun j _ => ?_)) hpos
    by_cases hjs : j ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hp.2 j) (h j hjs)
    · rw [hsub j hjs,zero_mul]
  by_cases he : b w = simpleRoot i
  · refine ⟨w⁻¹,P.inv_mem hwP,i,hi,?_⟩
    rw [← he]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs w a
  have ht : F8.TitsFacts Q.cs :=
    ⟨fun g j h => F8.nonneg_of_length_lt Q.cs g j h,
      fun g j h => F8.nonpos_of_length_gt Q.cs g j h,F8.root_nonneg_or_nonpos Q.cs⟩
  let w' := Q.cs.simple i * w
  have hstep : b w' = grp Q (Q.cs.simple i) (b w) := F16.Glue.geometricRepresentation_mul_apply _ _ _ _
  let c := 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (b w)
  have hb' : b w' = b w - c • simpleRoot i := hstep.trans (F16.Glue.geometricRepresentation_simple_apply _ _ _)
  have hsimple : Q.cs.simple i ∈ P := Subgroup.subset_closure ⟨i,hi,rfl⟩
  have hw' : w' ∈ E := (mem _).2 ⟨P.mul_mem hsimple hwP,
    hstep ▸ (F8.Inv.simple_apply_mem_positiveRoots Q.cs ht i hp he).1, by
      intro k hk
      have hki : i ≠ k := fun heq => hk (heq ▸ hi)
      simp [hb',Finsupp.sub_apply,Finsupp.smul_apply,simpleRoot,hki,hsub k hk]⟩
  have hh := hmin w' hw'
  change (∑ k, b w k) ≤ ∑ k, (b w' k) at hh
  simp only [hb',Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
    simpleRoot,Finsupp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hh
  dsimp only [c] at hh
  linarith

def countedRoots (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (v : Q.G) : Set (Q.B →₀ ℝ) :=
  {a | a ∈ PhiKL Q F S ∧ grp Q v (partJ Q F a) = -partJ Q F a}

theorem countedRoots_finite (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (v : Q.G) :
    (countedRoots Q F S v).Finite := by
  apply (Set.finite_range (fun p : Q.G × Q.B => grp Q p.1 (simpleRoot p.2))).subset
  intro a ha
  obtain ⟨g,i,he⟩ := ha.1.1.1
  exact ⟨⟨g,i⟩,he⟩

section RootTransport

variable {Q : CoxFactor} (D : Components Q) (F : F16.Refl) (S : (j : Fin D.r) → Finset (D.C j).B)
  (v : (j : Fin D.r) → (D.C j).G)

theorem root_nodes_disjoint {j k : Fin D.r} (hne : j ≠ k) (i : (D.C j).B) (l : (D.C k).B) :
    D.e j i ≠ D.e k l := fun h => hne (congrArg Sigma.fst (D.inj (a₁ := ⟨j,i⟩) (a₂ := ⟨k,l⟩) h))

theorem root_mem_support (j : Fin D.r) (i : (D.C j).B) :
    D.e j i ∈ D.support S ↔ i ∈ S j := by
  classical
  constructor
  · intro hi
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hk
    obtain rfl : k = j := congrArg Sigma.fst (D.inj (a₁ := ⟨k,l⟩) (a₂ := ⟨j,i⟩) he)
    exact D.e_inj _ he ▸ hl
  · exact fun hi => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ hi⟩

theorem root_cross_form {j k : Fin D.r} (hne : j ≠ k) (r : (D.C j).B →₀ ℝ) (l : (D.C k).B) :
    F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain (D.e j) r) (simpleRoot (D.e k l)) = 0 := by
  classical
  change F8.CoxeterMatrix.geometricForm Q.M _ _ = 0
  rw [F8.CH.form_eq_sum]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p ∈ Set.range (D.e j)
  · obtain ⟨i,rfl⟩ := hp
    change (Finsupp.mapDomain (D.e j) r) (D.e j i) *
      F16.CoxeterMatrix.geometricForm Q.M (simpleRoot (D.e j i)) (simpleRoot (D.e k l)) = 0
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot,D.cross j k hne i l]
    norm_num [Real.cos_pi_div_two]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hp,zero_mul]

theorem root_same_form (j : Fin D.r) (r : (D.C j).B →₀ ℝ) (i : (D.C j).B) :
    F16.CoxeterMatrix.geometricForm Q.M (Finsupp.mapDomain (D.e j) r) (simpleRoot (D.e j i)) =
      F16.CoxeterMatrix.geometricForm (D.C j).M r (simpleRoot i) := by
  rw [F16.Glue.geometricForm_comm (Finsupp.mapDomain _ _),
    F49.BaseApi.form_mapDomain (D.e j) (D.mat j),F16.Glue.geometricForm_comm (simpleRoot i)]

theorem root_inJ (j : Fin D.r) (i : (D.C j).B) :
    InJ Q F (D.e j i) ↔ InJ (D.C j) F i := by
  unfold InJ
  rw [D.colour]

theorem root_part_embed (j : Fin D.r) (r : (D.C j).B →₀ ℝ) :
    partJ Q F (Finsupp.mapDomain (D.e j) r) = Finsupp.mapDomain (D.e j) (partJ (D.C j) F r) := by
  classical
  ext p
  by_cases hp : p ∈ Set.range (D.e j)
  · obtain ⟨i,rfl⟩ := hp
    simp only [partJ,Finsupp.filter_apply,Finsupp.mapDomain_apply_of_injective (D.e_inj j),root_inJ]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hp]
    simp [partJ,Finsupp.filter_apply,Finsupp.mapDomain_of_notMem_range _ _ hp]

theorem root_push (j : Fin D.r) (r : (D.C j).B →₀ ℝ) (hr : r ∈ roots (D.C j).cs) :
    Finsupp.mapDomain (D.e j) r ∈ roots Q.cs := by
  classical
  obtain ⟨g,i,rfl⟩ := hr
  refine ⟨D.incl (Pi.mulSingle j g),D.e j i,?_⟩
  have hh := D.act (Pi.mulSingle j g) j (simpleRoot i)
  simpa only [Pi.mulSingle_eq_same,F58.XjApi.simpleRoot_mapDomain,grp] using hh

theorem root_member_iff (j : Fin D.r) (r : (D.C j).B →₀ ℝ) (hr : r ∈ roots (D.C j).cs) :
    Finsupp.mapDomain (D.e j) r ∈ countedRoots Q F (D.support S) (D.incl v) ↔
      r ∈ countedRoots (D.C j) F (S j) (v j) := by
  classical
  have coord := Finsupp.mapDomain_apply_of_injective (D.e_inj j) r
  have eigen : grp Q (D.incl v) (partJ Q F (Finsupp.mapDomain (D.e j) r)) =
      -partJ Q F (Finsupp.mapDomain (D.e j) r) ↔ grp (D.C j) (v j) (partJ (D.C j) F r) = -partJ (D.C j) F r := by
    rw [root_part_embed,D.act]
    change Finsupp.lmapDomain ℝ ℝ (D.e j) _ = -Finsupp.lmapDomain ℝ ℝ (D.e j) _ ↔ _
    rw [← map_neg]
    exact (Finsupp.mapDomain_injective (D.e_inj j)).eq_iff
  constructor
  · rintro ⟨⟨hp,hs,ho⟩,he⟩
    refine ⟨⟨⟨hr,fun i => (coord i) ▸ hp.2 (D.e j i)⟩,?_,?_⟩,eigen.mp he⟩
    · intro i hi
      rw [← coord i]
      exact hs _ (fun h => hi ((root_mem_support D S _ _).mp h))
    · intro i hi hJ
      rw [← root_same_form D j]
      exact ho _ ((root_mem_support D S _ _).mpr hi) (fun h => hJ ((root_inJ D F _ _).mp h))
  · rintro ⟨⟨hp,hs,ho⟩,he⟩
    refine ⟨⟨⟨root_push D j r hr,?_⟩,?_,?_⟩,eigen.mpr he⟩
    · intro p
      by_cases h : p ∈ Set.range (D.e j)
      · obtain ⟨i,rfl⟩ := h
        rw [coord]
        exact hp.2 i
      · rw [Finsupp.mapDomain_of_notMem_range _ _ h]
    · intro p hpS
      by_cases h : p ∈ Set.range (D.e j)
      · obtain ⟨i,rfl⟩ := h
        rw [coord]
        exact hs _ (fun h => hpS ((root_mem_support D S _ _).mpr h))
      · exact Finsupp.mapDomain_of_notMem_range _ _ h
    · intro p hpS hpJ
      obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp hpS
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
      by_cases h : j = k
      · subst k
        rw [root_same_form]
        exact ho _ hi (fun hh => hpJ ((root_inJ D F _ _).mpr hh))
      · exact root_cross_form D h r i

theorem root_count_sum
    (hpara : ∀ g : Q.G, g ∈ parabolic Q.cs ↑(D.support S) ↔ ∃ t : (j : Fin D.r) → (D.C j).G,
      (∀ j, t j ∈ parabolic (D.C j).cs ↑(S j)) ∧ D.incl t = g) :
    NL Q F (D.support S) (D.incl v) = ∑ j, NL (D.C j) F (S j) (v j) := by
  classical
  let R (j : Fin D.r) := countedRoots (D.C j) F (S j) (v j)
  let T := countedRoots Q F (D.support S) (D.incl v)
  let f : (Σ j, R j) → T := fun ⟨j,r⟩ =>
    ⟨Finsupp.mapDomain (D.e j) r.val,(root_member_iff D F S v j r.val r.property.1.1.1).2 r.property⟩
  have inj : Function.Injective f := by
    rintro ⟨j,r⟩ ⟨k,s⟩ h
    have he : Finsupp.mapDomain (D.e j) r.val = Finsupp.mapDomain (D.e k) s.val := congrArg Subtype.val h
    by_cases hjk : j = k
    · subst k
      exact congrArg (Sigma.mk j) (Subtype.ext (Finsupp.mapDomain_injective (D.e_inj j) he))
    · exfalso
      apply F16.Glue.root_ne_zero (D.C j).cs r.property.1.1.1
      ext i
      rw [← Finsupp.mapDomain_apply_of_injective (D.e_inj j) r.val i,he]
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨l,hl⟩ => root_nodes_disjoint D hjk i l hl.symm)
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨g,hg,p,hp,he⟩ := positive_supported_parabolic_orbit Q (D.support S) a.val a.property.1.1 a.property.1.2.1
    obtain ⟨t,ht,rfl⟩ := (hpara g).mp hg
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    let r := grp (D.C j) (t j) (simpleRoot i)
    have hr : r ∈ roots (D.C j).cs := ⟨t j,i,rfl⟩
    have hmap : Finsupp.mapDomain (D.e j) r = a.val := by
      rw [← D.act,← F58.XjApi.simpleRoot_mapDomain]
      exact he
    have hrT : r ∈ R j := (root_member_iff D F S v j r hr).1 (hmap ▸ a.property)
    exact ⟨⟨j,⟨r,hrT⟩⟩,Subtype.ext hmap⟩
  letI (j : Fin D.r) : Fintype (R j) := (countedRoots_finite (D.C j) F (S j) (v j)).fintype
  letI : Fintype T := (countedRoots_finite Q F (D.support S) (D.incl v)).fintype
  change Nat.card T = ∑ j, Nat.card (R j)
  simp only [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm

end RootTransport

theorem rootMax_exists (Q : CoxFactor) (F : F16.Refl) (S : Finset Q.B) (v : Q.G) :
    ∃ g ∈ parabolic Q.cs ↑S, NL Q F S (g * v * g⁻¹) = NstarL Q F S v ∧
      ∀ h ∈ parabolic Q.cs ↑S, NL Q F S (h * v * h⁻¹) ≤ NstarL Q F S v := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  let P := parabolic Q.cs ↑S
  let f (g : Q.G) := NL Q F S (g * v * g⁻¹)
  let E : Finset Q.G := Finset.univ.filter (· ∈ P)
  have hE (g : Q.G) : g ∈ E ↔ g ∈ P := by simp [E]
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image E f ⟨1,(hE 1).2 P.one_mem⟩
  let T : Set ℕ := {k | ∃ g ∈ P, f g = k}
  have hmem : f g ∈ T := ⟨g,(hE g).1 hg,rfl⟩
  have hub : ∀ k ∈ T, k ≤ f g := by
    rintro k ⟨w,hw,rfl⟩
    exact hm w ((hE w).2 hw)
  have he : sSup T = f g :=
    le_antisymm (csSup_le ⟨_,hmem⟩ hub) (le_csSup ⟨_,hub⟩ hmem)
  refine ⟨g,(hE g).1 hg,he.symm,?_⟩
  intro h hh
  change f h ≤ sSup T
  rw [he]
  exact hm h ((hE h).2 hh)

theorem component_nstar_from_counts {Q : CoxFactor} (D : Components Q) (F : F16.Refl)
    (S : (j : Fin D.r) → Finset (D.C j).B) (v : (j : Fin D.r) → (D.C j).G)
    (hpara : ∀ g : Q.G, g ∈ parabolic Q.cs ↑(D.support S) ↔ ∃ t : (j : Fin D.r) → (D.C j).G,
      (∀ j, t j ∈ parabolic (D.C j).cs ↑(S j)) ∧ D.incl t = g)
    (hc : ∀ t : (j : Fin D.r) → (D.C j).G,
      NL Q F (D.support S) (D.incl t) = ∑ j, NL (D.C j) F (S j) (t j)) :
    NstarL Q F (D.support S) (D.incl v) = ∑ j, NstarL (D.C j) F (S j) (v j) := by
  classical
  choose g hg he hu using fun j => rootMax_exists (D.C j) F (S j) (v j)
  have hcount (t : (j : Fin D.r) → (D.C j).G) :
      NL Q F (D.support S) (D.incl t * D.incl v * (D.incl t)⁻¹) =
        ∑ j, NL (D.C j) F (S j) (t j * v j * (t j)⁻¹) := by
    simpa only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply] using hc (t * v * t⁻¹)
  obtain ⟨x,hx,hmax,hupper⟩ := rootMax_exists Q F (D.support S) (D.incl v)
  apply le_antisymm
  · obtain ⟨t,ht,rfl⟩ := (hpara x).1 hx
    rw [← hmax,hcount]
    exact Finset.sum_le_sum fun j _ => hu j _ (ht j)
  · rw [← Finset.sum_congr rfl (fun j _ => he j), ← hcount]
    exact hupper _ ((hpara _).2 ⟨g,hg,rfl⟩)

theorem component_nstar {Q : CoxFactor} (D : Components Q) (F : F16.Refl) (S : (j : Fin D.r) → Finset (D.C j).B)
    (v : (j : Fin D.r) → (D.C j).G) :
    NstarL Q F (D.support S) (D.incl v) = ∑ j, NstarL (D.C j) F (S j) (v j) :=
  component_nstar_from_counts D F S v (parabolic_tuple D S)
    (fun t => root_count_sum D F S t (parabolic_tuple D S))

open Classical in
theorem component_nodes {Q : CoxFactor} (D : Components Q) (F : F16.Refl) (I : Finset Q.B)
    (hJ : ∀ i ∈ I, InJ Q F i) (hI : ∀ i, i ∉ I ↔ ∃ j k, D.e j k = i)
    (S : (j : Fin D.r) → Finset (D.C j).B) :
    (Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ D.support S)).card =
      I.card + ∑ j, (Finset.univ.filter (fun i => InJ (D.C j) F i ∧ i ∉ S j)).card := by
  classical
  let f (p : Σ j, (D.C j).B) := D.e p.1 p.2
  let T (j : Fin D.r) := Finset.univ.filter (fun i => InJ (D.C j) F i ∧ i ∉ S j)
  let V := (Finset.univ.sigma T).image f
  have hc (j : Fin D.r) (i : (D.C j).B) : InJ (D.C j) F i ↔ InJ Q F (D.e j i) := by
    unfold InJ
    rw [D.colour]
  have ho (j : Fin D.r) (i : (D.C j).B) : D.e j i ∉ I := (hI _).2 ⟨j,i,rfl⟩
  have hd : Disjoint I V := by
    apply Finset.disjoint_left.mpr
    intro i hi hv
    obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp hv
    exact ho j k hi
  have he : Finset.univ.filter (fun i => InJ Q F i ∧ i ∉ D.support S) = I ∪ V := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
    constructor
    · rintro ⟨hj,hs⟩
      by_cases hi : i ∈ I
      · exact Or.inl hi
      · obtain ⟨j,k,rfl⟩ := (hI _).1 hi
        exact Or.inr (Finset.mem_image.mpr ⟨⟨j,k⟩,Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc j k).2 hj,
            fun hk => hs ((root_mem_support D S j k).2 hk)⟩⟩,rfl⟩)
    · rintro (hi | hv)
      · refine ⟨hJ _ hi, ?_⟩
        intro hs
        obtain ⟨j,_,ht⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ht
        exact ho j k hi
      · obtain ⟨⟨j,k⟩,hk,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨_,hj,hs⟩ := Finset.mem_filter.mp (Finset.mem_sigma.mp hk).2
        exact ⟨(hc j k).1 hj,fun h => hs ((root_mem_support D S j k).1 h)⟩
  rw [he,Finset.card_union_of_disjoint hd]
  dsimp only [V]
  rw [Finset.card_image_of_injective _ D.inj,Finset.card_sigma]

theorem component_rank {Q : CoxFactor} (D : Components Q) (I : Finset Q.B) (hn : I.Nonempty)
    (hI : ∀ i, i ∉ I ↔ ∃ j k, D.e j k = i) (j : Fin D.r) :
    Fintype.card (D.C j).B < Fintype.card Q.B := by
  classical
  let T := Finset.univ \ I
  let f (k : (D.C j).B) : T := ⟨D.e j k,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hI _).2 ⟨j,k,rfl⟩⟩⟩
  have h := Fintype.card_le_of_injective f (fun a b hab => D.e_inj j (congrArg Subtype.val hab))
  rw [Fintype.card_coe] at h
  have ht := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
  change T.card + I.card = _ at ht
  rw [Finset.card_univ] at ht
  have hpos := Finset.card_pos.mpr hn
  omega

end U22lAux

theorem unitProof_NLinkStep : NLinkStep := by
  classical
  intro inv n dimBelow Q F u L hr hn A ha hN
  obtain ⟨D,I,v,g,hcard,hJ,hI,hg,hlink⟩ := U22lAux.link_components hn ha hN
  have hne : I.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Finset.card_pos.mpr hN.1)
  choose w S hS using fun j => U22lAux.normalize_untwisted (D.C j) (v j)
  let v' : (j : Fin D.r) → (D.C j).G := w * v * w⁻¹
  have hn' : IsNF Q (D.support S) (D.incl v') 1 := U22lAux.component_nf D S v' hS
  have hconj : D.incl v' = (D.incl w * g) * u * (D.incl w * g)⁻¹ := by
    change D.incl (w * v * w⁻¹) = _
    rw [map_mul,map_mul,map_inv,← hg]
    group
  have he := inv Q F L (D.support S) u (D.incl w * g) hn (hconj ▸ hn')
  rw [← hconj] at he
  have dims (j : Fin D.r) :
      dim (piece (D.C j) (some F) (v j) 1) + 1 = (rhoL (D.C j) F (S j) (v' j) : ℤ) := by
    have hj := U22lAux.component_rank D I hne hI j
    have hh := (F11.simpIso_homIso _ _ (U22lAux.conjugate_piece (D.C j) F (v j) (w j))).1
    rw [hh]
    exact dimBelow _ F _ _ (by omega) (hS j)
  have sumdim : dim (link (piece Q (some F) u 1) A) + 1 =
      ((∑ j, rhoL (D.C j) F (S j) (v' j) : ℕ) : ℤ) := by
    rw [hlink,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => dims j)
  have hs := U22lAux.component_nstar D F S v'
  have hnodes := U22lAux.component_nodes D F I hJ hI S
  have hsum : rhoL Q F (D.support S) (D.incl v') = I.card + ∑ j, rhoL (D.C j) F (S j) (v' j) := by
    unfold rhoL
    rw [hs,hnodes,Finset.sum_add_distrib,Nat.add_assoc]
  rw [he,hsum,hcard,Nat.cast_add]
  omega

end HXRF

namespace HXRF

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U22sAux

theorem piece_complex (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) :
    IsComplex (piece Q (some F) u δ) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

section Sheets

variable (Q : CoxFactor)

theorem grp_mul (a b : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (a*b) x = grp Q a (grp Q b x) := by simp [grp, Module.End.mul_apply]

@[simp] theorem grp_one (x : Q.B →₀ ℝ) : grp Q 1 x = x := by simp [grp]

@[simp] theorem pLin_id (u : Q.G) (x : Q.B →₀ ℝ) : pLin Q u 1 x = grp Q u x := by
  change grp Q u (Finsupp.mapDomain id x) = grp Q u x
  simp

@[simp] theorem dact_id (x : CPFVtx Q.B) : dact 1 x = x := by
  cases x with
  | mk r p =>
    change CPFVtx.mk (Finsupp.mapDomain id r) (Finsupp.mapDomain id p) = _
    simp

theorem fx_fix_N (F : F16.Refl) (x : CPFVtx Q.B) (hx : x ∈ verts (cpf Q.cs Q.chi))
    (k : Q.B) (hk : InJ Q F k) (hr : x.root = -simpleRoot k) : Fx Q.chi F x = x := by
  classical
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    change Sx Q.chi x = x
    rw [F44.SLift.slift Q.cs Q.chi x hx, ite_eq_left ⟨k, hk, hr⟩]
    exact congrArg (fun a => CPFVtx.mk a x.pt)
      (by rw [hr, F44.Vert.sphi_white Q.chi hk] : Sphi Q.chi x.root = x.root)
  | SR =>
    change Q.chi.colour k = true at hk
    change SRx Q.chi x = x
    rw [(F44.RLift.rlift Q.cs Q.chi (F44.levels_L1 Q) x hx).2, ite_eq_left ⟨k, hk, hr⟩]
    exact congrArg (fun a => CPFVtx.mk a x.pt)
      (by rw [hr, F44.Vert.srphi_neg_black Q.chi hk] : Sphi Q.chi (Rphi Q.chi x.root) = x.root)

end Sheets

theorem frame_weight {Q : CoxFactor} (F : F16.Refl) {ω : Q.B → Q.B →₀ ℝ}
    (hω : ∀ i j, F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (ω i) = if j = i then 1 else 0)
    {k : Q.B} (hk : InJ Q F k) :
    ∃ c : ℝ, c ≠ 0 ∧ xv Q.chi (-simpleRoot k) = c • grp Q (cw Q) (ω k) := by
  cases F with
  | S =>
    change Q.chi.colour k = false at hk
    exact ⟨1/2, by norm_num, by
      change xv Q.chi (-simpleRoot k) = (1 / 2 : ℝ) •
        F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k)
      rw [F44.Orth.prod_weight_eq Q.cs Q.chi hω hk]
      exact F49.OptStab.xv_white Q.cs Q.chi ω hω k hk⟩
  | SR =>
    change Q.chi.colour k = true at hk
    refine ⟨-(1/2), by norm_num, ?_⟩
    change xv Q.chi (-simpleRoot k) = (-(1 / 2) : ℝ) •
      F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (ω k)
    rw [F44.Orth.prod_weight_ne Q.cs Q.chi hω (by rw [hk]; decide : Q.chi.colour k ≠ false)]
    exact F49.OptStab.xv_black Q.cs Q.chi ω hω k hk

theorem singleton_link_le {V : Type*} [LinearOrder V] {K : Finset (Finset V)} {v : V}
    (hv : {v} ∈ K) : dim (link K {v}) + 2 ≤ dim K + 1 := by
  have hpos := Finset.le_sup (f := Finset.card) hv
  rw [Finset.card_singleton] at hpos
  have hb : (link K {v}).sup Finset.card ≤ K.sup Finset.card - 1 := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨_, hd, hu⟩ := Finset.mem_filter.mp hs
    have h := Finset.le_sup (f := Finset.card) hu
    rw [Finset.card_union_of_disjoint hd, Finset.card_singleton] at h
    omega
  unfold dim
  omega

theorem singleton_isNFace {Q : CoxFactor} {F : F16.Refl} {v : AtomOf (CPFVtx Q.B)}
    (h : IsNAtom Q F v) : IsNFace Q F {v} :=
  ⟨Finset.singleton_nonempty _, fun _ ha => (Finset.mem_singleton.mp ha) ▸ h⟩

theorem exists_n_vertex {Q : CoxFactor} {F : F16.Refl} {u : Q.G} {L : Finset Q.B}
    (hn : IsNF Q L u 1) {k : Q.B} (hk : InJ Q F k) (hout : k ∉ L) :
    ∃ v : AtomOf (CPFVtx Q.B), {v} ∈ piece Q (some F) u 1 ∧ IsNAtom Q F v := by
  classical
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  obtain ⟨c, _, he⟩ := frame_weight F hω hk
  have hfix := (F20.Glue.fixer_fundamentalWeights Q.cs hω (L : Set Q.B)ᶜ u).mpr
    (by rw [compl_compl]; exact hn.2.1)
  have hωk : grp Q u (ω k) = ω k := hfix k hout
  let x : CPFVtx Q.B := ⟨-simpleRoot k, grp Q (cw Q) (xv Q.chi (-simpleRoot k))⟩
  have hpt : x.pt = c • ω k := by
    change grp Q (cw Q) (xv Q.chi (-simpleRoot k)) = _
    rw [he, map_smul, ← grp_mul, show cw Q * cw Q = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false, grp_one]
  have hact : act Q.cs u x = x := by
    change CPFVtx.mk x.root (grp Q u x.pt) = CPFVtx.mk x.root x.pt
    rw [hpt, map_smul, hωk]
  have hxV : x ∈ verts (cpf Q.cs Q.chi) :=
    (F44.Vert.mem_verts_cpf Q.cs Q.chi x).mpr
      ⟨(F16.mem_aPos Q.cs _).mpr (.inr ⟨k, rfl⟩), cw Q, rfl⟩
  have hcpf : {x} ∈ cpf Q.cs Q.chi := (Finset.mem_filter.mp hxV).2
  have hT : pieceT Q (some F) u 1 x = x := by
    change Fx Q.chi F (act Q.cs u (dact 1 x)) = x
    rw [dact_id, hact]
    exact fx_fix_N Q F x hxV k hk rfl
  have hat : {x} ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
    apply Finset.mem_filter.mpr
    refine ⟨hcpf, Finset.singleton_nonempty _, by simp [hT], ?_⟩
    intro s _ hs hne _
    exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun y hy => Finset.mem_singleton.mp (hs hy)⟩
  let v : AtomOf (CPFVtx Q.B) := ⟨{x}⟩
  refine ⟨v, ?_, Finset.singleton_nonempty _, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_map.mpr ⟨{x}, hat, rfl⟩)), ?_⟩
    simpa [v] using hcpf
  · intro y hy
    have hyx : y = x := Finset.mem_singleton.mp hy
    exact ⟨k, hk, congrArg CPFVtx.root hyx⟩

end U22sAux

end HXRF

