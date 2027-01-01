/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PureMinusOneParts.Part3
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

namespace U09b3Aux

variable (Q : CoxFactor)

theorem mul_apply (u v : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (u * v) x = grp Q u (grp Q v x) :=
  F16.Glue.geometricRepresentation_mul_apply _ _ _ _

theorem one_apply (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply _ _

noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

theorem prod_sq (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 :=
  F50.LemmaD.prod_mul_self_eq Q.chi d

theorem outside (d : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) :
    col Q d x i = x i :=
  F61.RankApi.IndepAux.prodX_coord_other Q.cs Q.chi d x hi

theorem xv_eqn (x : Q.B →₀ ℝ) :
    xv Q.chi x - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi x) = x :=
  (F16.one_sub_cox_bijective Q.cs Q.chi).2 x

theorem col_fix (d : Bool) (x : Q.B →₀ ℝ)
    (h : ∀ i, Q.chi.colour i = d → grp Q (Q.cs.simple i) x = x) : col Q d x = x := by
  apply Finset.noncommProd_induction _ _ _ (fun g => grp Q g x = x)
  · intro u v hu hv
    rw [mul_apply, hv, hu]
  · exact one_apply Q x
  · intro i hi
    exact h i (Finset.mem_filter.mp hi).2

theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : col Q d (col Q d x) = x := by
  rw [← mul_apply, prod_sq, one_apply]

/-- In the frame coordinates, the defining equation for the vertex point is a difference of colour actions. -/
theorem lam_equation (x : Q.B →₀ ℝ) :
    col Q false (lam Q x) - col Q true (lam Q x) = x := by
  unfold lam cw
  rw [col_col]
  simpa only [mul_apply] using xv_eqn Q x

theorem lam_unique (a y : Q.B →₀ ℝ) (h : col Q false y - col Q true y = a) :
    lam Q a = y := by
  have he := (lam_equation Q a).trans h.symm
  let d := lam Q a - y
  have hd : col Q false d = col Q true d := by
    dsimp [d]
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mp he |> fun e => by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm, add_left_comm, add_assoc] using e
  have hzero := F16.Glue.lemma0_fix Q.cs Q.chi d (by
    change grp Q (_ * _) d = d
    rw [mul_apply, hd, col_col])
  exact sub_eq_zero.mp hzero

theorem lam_cKb (F : Refl) (x : Q.B →₀ ℝ) :
    lam Q (cKb Q F x) = - col Q (match F with | .S => false | .SR => true) (lam Q x) := by
  apply lam_unique
  cases F <;> simp only [cKb, cK, map_neg]
  · change -(col Q false (col Q false _)) - -(col Q true (col Q false _)) = col Q true x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel
  · change -(col Q false (col Q true _)) - -(col Q true (col Q true _)) = col Q false x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel

/-- Taking one colour of simple-root coordinates in the frame equation computes the average weight. -/
theorem Mv_eq (F : Refl) (a : Q.B →₀ ℝ) : Mv Q F a = lamFix Q F a := by
  classical
  have he := lam_equation Q a
  unfold Mv lamFix
  rw [lam_cKb]
  ext i
  have ei := congrArg (fun v : Q.B →₀ ℝ => v i) he
  simp only [Finsupp.sub_apply] at ei
  cases hc : Q.chi.colour i with
  | false =>
    have hd := outside Q true i (by simp [hc]) (lam Q a)
    cases F <;> unfold partJ InJ epsJ <;> simp [hc, Finsupp.smul_apply, smul_eq_mul, hd] at ei ⊢
    linarith
  | true =>
    have hd := outside Q false i (by simp [hc]) (lam Q a)
    cases F <;> unfold partJ InJ epsJ <;> simp [hc, Finsupp.smul_apply, smul_eq_mul, hd] at ei ⊢
    linarith

def NLabel (F : Refl) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, InJ Q F i ∧ a = -simpleRoot i

theorem no_neg_simple (i j : Q.B) : simpleRoot i ≠ -simpleRoot j := by
  intro h
  have e := congrArg (fun x : Q.B →₀ ℝ => x j) h
  change (simpleRoot i) j = -((simpleRoot j) j) at e
  rw [F16.Glue.simpleRoot_apply_self] at e
  by_cases hij : i = j
  · subst i
    rw [F16.Glue.simpleRoot_apply_self] at e
    linarith
  · simp [simpleRoot, Ne.symm hij] at e

theorem s_root {a : Q.B →₀ ℝ} (hn : ¬ NLabel Q .S a) : Sphi Q.chi a = cKb Q .S a := by
  change ¬∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i at hn
  unfold Sphi
  rw [ite_eq_right hn]
  split
  · rename_i h
    obtain ⟨i, hi, h | h⟩ := h
    · subst a
      exact (F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi true hi).symm
    · subst a
      change - -simpleRoot i = col Q true (-simpleRoot i)
      rw [map_neg]
      exact congrArg Neg.neg (F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi true hi).symm
  · rfl

end U09b3Aux

end HXRF

namespace HXU06

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06sAux

/-- Root evaluation on the function space carrying the fan. -/
noncomputable def auxRootForm (Q : CoxFactor) (r : Q.B →₀ ℝ) : (Q.B → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((gf Q r).comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm.toLinearMap)

lemma auxRootForm_coe (Q : CoxFactor) (r a : Q.B →₀ ℝ) :
    auxRootForm Q r (⇑a) = gf Q r a := by
  change gf Q r ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).symm
    ((Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B) a)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma sigmaT_subset_ker (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    SigmaT Q r ⊆ {y | auxRootForm Q r y = 0} := by
  classical
  rintro y ⟨T, _, hT, c, _, rfl⟩
  change auxRootForm Q r _ = 0
  rw [auxRootForm_coe, map_sum]
  apply Finset.sum_eq_zero
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  simp [hT a ha]

lemma convex_component_empty (Q : CoxFactor) (y : Q.B → ℝ) :
    Convex ℝ (connectedComponentIn (ZN Q ∅)ᶜ y) := by
  have he : ZN Q ∅ = ∅ := by ext; simp [ZN]
  rw [he, Set.compl_empty]
  have hh : (Set.univ : Set (Q.B → ℝ)) ⊆ connectedComponentIn Set.univ y :=
    (convex_univ (𝕜 := ℝ)).isPreconnected.subset_connectedComponentIn (Set.mem_univ y) (by rfl)
  rw [Set.Subset.antisymm (Set.subset_univ _) hh]
  exact convex_univ

lemma grp_mul_apply (Q : CoxFactor) (u v : Q.G) (z : Q.B →₀ ℝ) :
    grp Q (u * v) z = grp Q u (grp Q v z) := by
  simp only [grp, map_mul, Module.End.mul_apply]

lemma color_prod_coord (Q : CoxFactor) (i : Q.B) (b : Bool) (z : Q.B →₀ ℝ) :
    grp Q (Q.chi.prod b) z i =
      if Q.chi.colour i = b then z i - 2 * gf Q (simpleRoot i) z else z i := by
  classical
  rw [grp, F50.LemmaD.prod_apply_eq, Finsupp.sub_apply, Finset.sum_apply']
  by_cases h : Q.chi.colour i = b <;> simp [F16.simpleRoot, Finsupp.single_apply, gf, h]

lemma lam_pair_simple (Q : CoxFactor) (a : Q.B →₀ ℝ) (i : Q.B) :
    2 * gf Q (simpleRoot i) (lam Q a) = if Q.chi.colour i then a i else -(a i) := by
  let x := xv Q.chi a
  let v := lam Q a
  have hwhite : grp Q (Q.chi.prod false) v = x := by
    change grp Q _ (grp Q (Q.chi.prod false) x) = x
    rw [← grp_mul_apply, F50.LemmaD.prod_mul_self_eq]
    simp [grp]
  have hdiff : grp Q (Q.chi.prod false) v - grp Q (Q.chi.prod true) v = a := by
    rw [hwhite]
    have h := (F16.one_sub_cox_bijective Q.cs Q.chi).2 a
    change x - grp Q (Q.chi.prod true * Q.chi.prod false) x = a at h
    rw [grp_mul_apply] at h
    exact h
  have hi := DFunLike.congr_fun hdiff i
  change grp Q (Q.chi.prod false) v i - grp Q (Q.chi.prod true) v i = a i at hi
  simp only [color_prod_coord] at hi
  change 2 * gf Q (simpleRoot i) v = _
  cases hb : Q.chi.colour i <;> simp [hb] at hi ⊢ <;> linarith

/-- Adding the shard at one root preserves convexity when every segment in its
hyperplane from the shard to its exterior meets the previously inserted shards. -/
lemma convex_component_insert (Q : CoxFactor) (N : Set (Q.B →₀ ℝ)) (r : Q.B →₀ ℝ)
    (hold : ∀ y ∉ ZN Q N, Convex ℝ (connectedComponentIn (ZN Q N)ᶜ y))
    (hcut : ∀ u ∈ SigmaT Q r, ∀ v : Q.B → ℝ, auxRootForm Q r v = 0 → v ∉ SigmaT Q r →
      ∃ z ∈ segment ℝ u v, z ∈ ZN Q N)
    (y : Q.B → ℝ) (hy : y ∉ ZN Q (insert r N)) :
    Convex ℝ (connectedComponentIn (ZN Q (insert r N))ᶜ y) := by
  classical
  let A := ZN Q N
  let B := SigmaT Q r
  let C := connectedComponentIn Aᶜ y
  let D := connectedComponentIn (ZN Q (insert r N))ᶜ y
  let f := auxRootForm Q r
  have hz : ZN Q (insert r N) = B ∪ A := by ext; simp [A, B, ZN]
  have hyA : y ∉ A := fun h => hy (hz ▸ Or.inr h)
  have hyC : y ∈ C := mem_connectedComponentIn hyA
  have hyD : y ∈ D := mem_connectedComponentIn hy
  have hCA : C ⊆ Aᶜ := connectedComponentIn_subset _ _
  have hDA : D ⊆ (ZN Q (insert r N))ᶜ := connectedComponentIn_subset _ _
  have hDC : D ⊆ C :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hyD
      (fun x hx ha => hDA hx (hz ▸ Or.inr ha))
  have hcv : Convex ℝ C := hold y hyA
  by_cases hit : (C ∩ B).Nonempty
  · obtain ⟨u, huC, huB⟩ := hit
    have hfull (v : Q.B → ℝ) (hv : v ∈ C) (hf : f v = 0) : v ∈ B := by
      by_contra he
      obtain ⟨z, hzseg, hzA⟩ := hcut u huB v hf he
      exact hCA (hcv.segment_subset huC hv hzseg) hzA
    have hnz (x : Q.B → ℝ) (hx : x ∈ D) : f x ≠ 0 :=
      fun h => hDA hx (hz ▸ Or.inl (hfull x (hDC hx) h))
    have hside : D ⊆ {x | f x < 0} ∨ D ⊆ {x | 0 < f x} :=
      IsPreconnected.subset_or_subset (isOpen_lt f.continuous continuous_const)
        (isOpen_lt continuous_const f.continuous)
        (Set.disjoint_left.mpr (fun {x} (hx : f x < 0) (hx' : 0 < f x) => lt_asymm hx hx'))
        (fun x hx => lt_or_gt_of_ne (hnz x hx)) isPreconnected_connectedComponentIn
    have hrestrict (S : Set (Q.B → ℝ)) (hS : Convex ℝ S) (hDS : D ⊆ S)
        (hsB : ∀ x ∈ S, f x ≠ 0) : Convex ℝ D := by
      have hCS : Convex ℝ (C ∩ S) := hcv.inter hS
      have hEq : D = C ∩ S := Set.Subset.antisymm (fun x hx => ⟨hDC hx, hDS hx⟩)
        (hCS.isPreconnected.subset_connectedComponentIn ⟨hyC, hDS hyD⟩ (by
          intro x hx hxZ
          rcases hz ▸ hxZ with hxB | hxA
          · exact hsB x hx.2 (sigmaT_subset_ker Q r hxB)
          · exact hCA hx.1 hxA))
      simpa only [hEq] using hCS
    rcases hside with hn | hp
    · exact hrestrict _ (convex_halfSpace_lt f.toLinearMap.isLinear 0) hn (fun _ h => ne_of_lt h)
    · exact hrestrict _ (convex_halfSpace_gt f.toLinearMap.isLinear 0) hp (fun _ h => ne_of_gt h)
  · have hCD : C ⊆ D := hcv.isPreconnected.subset_connectedComponentIn hyC (by
      intro x hx hxZ
      rcases hz ▸ hxZ with hxB | hxA
      · exact hit ⟨x, hx, hxB⟩
      · exact hCA hx hxA)
    change Convex ℝ D
    rwa [Set.Subset.antisymm hDC hCD]

def inversions (Q : CoxFactor) (w : Q.G) : Set (Q.B →₀ ℝ) :=
  {r | r ∈ positiveRoots Q.cs ∧ ¬ IsNonneg (grp Q w r)}

lemma grp_mem_roots (Q : CoxFactor) (w : Q.G) {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) :
    grp Q w r ∈ roots Q.cs := by
  obtain ⟨u, j, rfl⟩ := hr
  exact ⟨w * u, j, grp_mul_apply Q w u _⟩

lemma grp_injective (Q : CoxFactor) (w : Q.G) : Function.Injective (grp Q w) := by
  exact F8.Bridge.geometricRepresentation_apply_injective Q.cs w

lemma inversions_eq (Q : CoxFactor) (w : Q.G) : inversions Q w = F8.inversionRoots Q.cs w⁻¹ := by
  ext r
  change (_ ∧ ¬ IsNonneg (grp Q w r)) ↔ (_ ∧ F8.IsNonpos (grp Q (w⁻¹)⁻¹ r))
  rw [inv_inv]
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, ((F8.root_nonneg_or_nonpos Q.cs _ (grp_mem_roots Q w hr.1)).1).resolve_left h⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun hp => (F8.root_nonneg_or_nonpos Q.cs _ (grp_mem_roots Q w hr.1)).2 ⟨hp, h⟩⟩

lemma inversions_simple_mul (Q : CoxFactor) (w : Q.G) (i : Q.B)
    (hw : Q.cs.length w + 1 = Q.cs.length (Q.cs.simple i * w)) :
    inversions Q (Q.cs.simple i * w) =
      insert (grp Q w⁻¹ (simpleRoot i)) (inversions Q w) := by
  classical
  have hT : F8.TitsFacts Q.cs := ⟨F8.nonneg_of_length_lt _, F8.nonpos_of_length_gt _,
    F8.root_nonneg_or_nonpos _⟩
  have hcard (v : Q.G) : (inversions Q v).Finite ∧ (inversions Q v).ncard = Q.cs.length v := by
    rw [inversions_eq, ← Q.cs.length_inv v]
    exact F8.inversionRoots_finite_ncard Q.cs v⁻¹
  apply Set.eq_of_subset_of_ncard_le _ _ ((hcard w).1.insert _)
  · intro a ha
    by_cases hp : IsNonneg (grp Q w a)
    · left
      by_contra hne
      have hne' : grp Q w a ≠ simpleRoot i := by
        intro he
        apply hne
        apply grp_injective Q w
        rw [← grp_mul_apply, mul_inv_cancel]
        simpa [grp] using he
      have ha' : grp Q w a ∈ F8.positiveRoots Q.cs := ⟨grp_mem_roots Q w ha.1.1, hp⟩
      apply ha.2
      rw [grp_mul_apply]
      exact (F8.Inv.simple_apply_mem_positiveRoots Q.cs hT i ha' hne').1.2
    · exact Or.inr ⟨ha.1, hp⟩
  · rw [(hcard _).2, ← hw, ← (hcard w).2]
    exact Set.ncard_insert_le _ _

/-- If w carries a positive root to a simple root, a genuine positive split of
that root has at least one summand already inverted by w. -/
lemma prior_inversion_of_split (Q : CoxFactor) (w : Q.G) (i : Q.B)
    {r a b : Q.B →₀ ℝ} (hr : grp Q w r = simpleRoot i)
    (ha : a ∈ positiveRoots Q.cs) (hb : b ∈ positiveRoots Q.cs) (hne : a ≠ r)
    {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (he : r = c • a + d • b) :
    a ∈ inversions Q w ∨ b ∈ inversions Q w := by
  by_cases h : IsNonneg (grp Q w a)
  · right
    refine ⟨hb, fun h' => hne (grp_injective Q w ?_)⟩
    rw [hr]
    apply F8.Inv.eq_simpleRoot_of_support Q.cs (grp_mem_roots Q w ha.1) h
    intro j hj
    have hx := hr
    rw [he, map_add, map_smul, map_smul] at hx
    have hjx := DFunLike.congr_fun hx j
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, F16.simpleRoot,
      Finsupp.single_eq_of_ne hj] at hjx
    exact le_antisymm (le_of_not_gt fun hp => (ne_of_gt (add_pos_of_pos_of_nonneg
      (mul_pos hc hp) (mul_nonneg hd (h' j)))) hjx) (h j)
  · exact Or.inl ⟨ha, h⟩

/-- Geometric boundary property for a positive root. In a rank-two cut the
non-basic root is a positive combination of the two basic roots. -/
def ShardBoundary (Q : CoxFactor) : Prop :=
  ∀ r ∈ positiveRoots Q.cs, ∀ u ∈ SigmaT Q r, ∀ v : Q.B → ℝ,
    auxRootForm Q r v = 0 → v ∉ SigmaT Q r →
    ∃ z ∈ segment ℝ u v, ∃ a ∈ positiveRoots Q.cs, ∃ b ∈ positiveRoots Q.cs,
      a ≠ r ∧ (∃ c d : ℝ, 0 < c ∧ 0 ≤ d ∧ r = c • a + d • b) ∧
        z ∈ SigmaT Q a ∧ z ∈ SigmaT Q b

lemma convex_of_root_cuts (Q : CoxFactor)
    (hc : ∀ (w : Q.G) (i : Q.B), let r := grp Q w⁻¹ (simpleRoot i)
      r ∈ positiveRoots Q.cs → ∀ u ∈ SigmaT Q r, ∀ v : Q.B → ℝ,
      auxRootForm Q r v = 0 → v ∉ SigmaT Q r → ∃ z ∈ segment ℝ u v, z ∈ ZN Q (inversions Q w))
    (w : Q.G) :
    ∀ y ∉ ZN Q (inversions Q w), Convex ℝ (connectedComponentIn (ZN Q (inversions Q w))ᶜ y) := by
  classical
  induction w using (measure (fun u => Q.cs.length u)).wf.induction with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      have he : inversions Q 1 = ∅ := by
        ext a
        constructor
        · rintro ⟨ha, h⟩
          exact h (by simpa only [grp, map_one, Module.End.one_apply] using ha.2)
        · simp
      rw [he]
      exact fun y _ => convex_component_empty Q y
    · obtain ⟨i, hi⟩ := Q.cs.exists_leftDescent_of_ne_one hw
      let w' := Q.cs.simple i * w
      have hw' : Q.cs.length w' + 1 = Q.cs.length w := Q.cs.isLeftDescent_iff.mp hi
      have hback : Q.cs.simple i * w' = w := Q.cs.simple_mul_simple_cancel_left i
      let r := grp Q w'⁻¹ (simpleRoot i)
      have he : inversions Q w = insert r (inversions Q w') := by
        exact hback ▸ inversions_simple_mul Q w' i (by rwa [hback])
      have hpos : r ∈ positiveRoots Q.cs := (he ▸ Set.mem_insert r _ : r ∈ inversions Q w).1
      rw [he]
      apply convex_component_insert Q (inversions Q w') r (ih w' (by change Q.cs.length w' < Q.cs.length w; omega))
      exact hc w' i hpos

lemma convex_of_shardBoundary (Q : CoxFactor) (hB : ShardBoundary Q) (w : Q.G) :
    ∀ y ∉ ZN Q (inversions Q w), Convex ℝ (connectedComponentIn (ZN Q (inversions Q w))ᶜ y) := by
  apply convex_of_root_cuts Q _ w
  intro w' i r hpos u hu v hv hn
  have him : grp Q w' r = simpleRoot i := by
    change grp Q w' (grp Q w'⁻¹ _) = _
    rw [← grp_mul_apply, mul_inv_cancel]
    simp [grp]
  obtain ⟨z, hz, a, ha, b, hb, hne, ⟨c,d,hc,hd,hs⟩, hza, hzb⟩ := hB r hpos u hu v hv hn
  refine ⟨z, hz, ?_⟩
  rcases prior_inversion_of_split Q w' i him ha hb hne hc hd hs with hl | hr
  · exact ⟨a, hl, hza⟩
  · exact ⟨b, hr, hzb⟩

/-- A generator of a face in a root hyperplane belongs to the corresponding shard. -/
lemma generator_mem_sigma (Q : CoxFactor) {r : Q.B →₀ ℝ} {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (hker : ∀ a ∈ T, gf Q r (lam Q a) = 0)
    {a : Q.B →₀ ℝ} (ha : a ∈ T) : (⇑(lam Q a)) ∈ SigmaT Q r := by
  classical
  have hsub := (F16.gammaC_isComplex Q.cs Q.chi).2 T hT {a} (Finset.singleton_subset_iff.mpr ha)
  refine ⟨{a}, hsub, ?_, fun _ => 1, fun _ => zero_le_one, ?_⟩
  · simpa using hker a ha
  · simp

/-- Removing the zero coefficients leaves a subface with the same point. -/
lemma mem_sigma_of_support (Q : CoxFactor) {a : Q.B →₀ ℝ} {T : Finset (Q.B →₀ ℝ)}
    (hT : T ∈ gammaC Q.chi) (c : (Q.B →₀ ℝ) → ℝ) (hc : ∀ v, 0 ≤ c v)
    (hp : ∀ v ∈ T.image (lam Q), 0 < c v → gf Q a v = 0) :
    (⇑(∑ v ∈ T.image (lam Q), c v • v)) ∈ SigmaT Q a := by
  classical
  let S := T.filter (fun l => 0 < c (lam Q l))
  refine ⟨S, (F16.gammaC_isComplex Q.cs Q.chi).2 T hT _ (Finset.filter_subset _ _), ?_, c, hc, ?_⟩
  · intro l hl
    obtain ⟨ht, hpos⟩ := Finset.mem_filter.mp hl
    exact hp _ (Finset.mem_image_of_mem _ ht) hpos
  · have hsub : S.image (lam Q) ⊆ T.image (lam Q) :=
      Finset.image_mono _ (Finset.filter_subset _ _)
    apply congrArg DFunLike.coe
    symm
    apply Finset.sum_subset hsub
    intro v hv hn
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    have hle : ¬ 0 < c (lam Q l) := fun h => hn
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hl, h⟩))
    simp [le_antisymm (le_of_not_gt hle) (hc _)]

noncomputable def auxSignedForm (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) :
    (Q.B → ℝ) →L[ℝ] ℝ := if p.2 then auxRootForm Q p.1 else -(auxRootForm Q p.1)

lemma auxSignedForm_eq_zero (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) (y : Q.B → ℝ) :
    auxSignedForm Q p y = 0 ↔ auxRootForm Q p.1 y = 0 := by
  cases h : p.2 <;> simp [auxSignedForm, h]

/-- On the boundary of a supporting halfspace the positive generators all lie
in its kernel. The root relation places those generators in both cutting hyperplanes. -/
lemma mem_cutting_shards (Q : CoxFactor) {r b : Q.B →₀ ℝ} (p : (Q.B →₀ ℝ) × Bool)
    {k l : ℝ} (hl : 0 < l) (hr : r = k • p.1 + l • b)
    (hside : ∀ z ∈ SigmaT Q r, 0 ≤ auxSignedForm Q p z)
    {z : Q.B → ℝ} (hz : z ∈ SigmaT Q r) (hzp : auxSignedForm Q p z = 0) :
    z ∈ SigmaT Q p.1 ∧ z ∈ SigmaT Q b := by
  classical
  obtain ⟨T, hT, hker, c, hc, rfl⟩ := hz
  let S := T.image (lam Q)
  let f := (auxSignedForm Q p).toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap
  have hs (v) (hv : v ∈ S) : 0 ≤ f v := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact hside _ (generator_mem_sigma Q hT hker ha)
  have hsum : f (∑ v ∈ S, c v • v) = 0 := hzp
  rw [map_sum] at hsum
  simp only [map_smul, smul_eq_mul] at hsum
  have hterm (v) (hv : v ∈ S) (hp : 0 < c v) : gf Q p.1 v = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hc j) (hs j hj))).mp hsum v hv
    have hf : auxSignedForm Q p (⇑v) = 0 := (mul_eq_zero.mp h0).resolve_left hp.ne'
    simpa only [auxRootForm_coe] using (auxSignedForm_eq_zero Q p (⇑v)).mp hf
  refine ⟨mem_sigma_of_support Q hT c hc hterm, mem_sigma_of_support Q hT c hc ?_⟩
  intro v hv hp
  have ha := hterm v hv hp
  obtain ⟨a, hTa, rfl⟩ := Finset.mem_image.mp hv
  have h0 := hker a hTa
  rw [hr, map_add, map_smul, map_smul] at h0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha, mul_zero, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hl.ne'

/-- Halfspace description of one closed shard inside its root hyperplane.
Each supporting wall comes from a rank-two subsystem in which r is non-basic. -/
def IsRootShard (Q : CoxFactor) (r : Q.B →₀ ℝ) : Prop :=
  ∃ cuts : Finset ((Q.B →₀ ℝ) × Bool),
    (∀ p ∈ cuts, p.1 ∈ positiveRoots Q.cs ∧ p.1 ≠ r ∧
      ∃ b ∈ positiveRoots Q.cs, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • p.1 + l • b) ∧
    ∀ z, z ∈ SigmaT Q r ↔ auxRootForm Q r z = 0 ∧ ∀ p ∈ cuts, 0 ≤ auxSignedForm Q p z

lemma boundary_of_root_shards (Q : CoxFactor) (h : ∀ r ∈ positiveRoots Q.cs, IsRootShard Q r) :
    ShardBoundary Q := by
  classical
  intro r hpos u hu v hv hn
  obtain ⟨P, hp, hmem⟩ := h r hpos
  let G : Set (Q.B → ℝ) := ⋂ p ∈ P, {x | 0 < auxSignedForm Q p x}
  let B : Set (Q.B → ℝ) := ⋃ p ∈ P, {x | auxSignedForm Q p x < 0}
  have hGo : IsOpen G :=
    P.finite_toSet.isOpen_biInter fun p _ => isOpen_lt continuous_const (auxSignedForm Q p).continuous
  have hBo : IsOpen B := isOpen_iUnion fun p => isOpen_iUnion fun _ =>
    isOpen_lt (auxSignedForm Q p).continuous continuous_const
  have hdis : Disjoint G B := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hb
    obtain ⟨p, hp, hlt⟩ := Set.mem_iUnion₂.mp hb
    exact lt_asymm (show 0 < auxSignedForm Q p x from Set.mem_iInter₂.mp hx p hp)
      (show auxSignedForm Q p x < 0 from hlt)
  have hker : segment ℝ u v ⊆ {x | auxRootForm Q r x = 0} := by
    intro x hx
    obtain ⟨c, d, _, _, _, rfl⟩ := hx
    change auxRootForm Q r _ = 0
    simp only [map_add, map_smul, (hmem u).mp hu |>.1, hv, smul_zero, zero_add]
  have hex : ∃ z ∈ segment ℝ u v, z ∉ G ∪ B := by
    by_contra! hall
    have hcover : segment ℝ u v ⊆ G ∪ B := hall
    rcases IsPreconnected.subset_or_subset hGo hBo hdis hcover
        (convex_segment u v).isPreconnected with hg | hb
    · apply hn ((hmem v).mpr ⟨hv, fun p hp => le_of_lt
        (Set.mem_iInter₂.mp (hg (right_mem_segment ℝ u v)) p hp)⟩)
    · obtain ⟨p, hp, hneg⟩ := Set.mem_iUnion₂.mp (hb (left_mem_segment ℝ u v))
      exact (not_lt_of_ge ((hmem u).mp hu |>.2 p hp)) hneg
  obtain ⟨z, hz, hzb⟩ := hex
  have hnon (p) (hm : p ∈ P) : 0 ≤ auxSignedForm Q p z :=
    le_of_not_gt fun hn => hzb (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hm, hn⟩))
  have hactive : ∃ p ∈ P, auxSignedForm Q p z = 0 := by
    by_contra! hne
    exact hzb (Or.inl (Set.mem_iInter₂.mpr fun p hp => lt_of_le_of_ne (hnon p hp) (Ne.symm (hne p hp))))
  obtain ⟨p, hpm, hp0⟩ := hactive
  obtain ⟨hpos', hne, b, hb, k, l, hk, hl, he⟩ := hp p hpm
  have hcut := mem_cutting_shards Q p hl he (fun x hx => (hmem x).mp hx |>.2 p hpm)
    ((hmem z).mpr ⟨hker hz, hnon⟩) hp0
  exact ⟨z, hz, p.1, hpos', b, hb, hne, ⟨k, l, hk, hl.le, he⟩, hcut⟩

/-- In at most two dimensions the hyperplane of a nonzero form has at most
one dimension, so a nonzero vector in that hyperplane spans it. -/
lemma multiple_in_kernel (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2)
    {r : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs)
    {u v : Q.B → ℝ} (hu : auxRootForm Q r u = 0) (hv : auxRootForm Q r v = 0) (hu0 : u ≠ 0) :
    ∃ t : ℝ, t • u = v := by
  let f := (auxRootForm Q r).toLinearMap
  have hr0 : r ≠ 0 := by
    intro h
    apply (F8.root_nonneg_or_nonpos Q.cs r hr.1).2
    subst r
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  have hf : f.range ≠ ⊥ := by
    intro hb
    have hm : f (⇑r) ∈ f.range := ⟨_, rfl⟩
    rw [hb, Submodule.mem_bot] at hm
    change auxRootForm Q r (⇑r) = 0 at hm
    rw [auxRootForm_coe] at hm
    exact (F8.geometricForm_pos Q.cs r hr0).ne' hm
  have hd := f.finrank_range_add_finrank_ker
  have hfr : 0 < Module.finrank ℝ f.range := by
    by_contra! hz
    have hzero := Nat.eq_zero_of_le_zero hz
    apply hf
    exact Submodule.finrank_eq_zero.mp hzero
  have hdim : Module.finrank ℝ (Q.B → ℝ) = Fintype.card Q.B := by simp
  have hker : Module.finrank ℝ f.ker ≤ 1 := by omega
  have hspan : Submodule.span ℝ {u} = f.ker :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
      (by simpa only [finrank_span_singleton hu0] using hker)
  have hvm : v ∈ f.ker := hv
  rw [← hspan] at hvm
  exact Submodule.mem_span_singleton.mp hvm

lemma zero_mem_sigma (Q : CoxFactor) (r : Q.B →₀ ℝ) : 0 ∈ SigmaT Q r := by
  classical
  refine ⟨∅, (F16.gammaC_isComplex Q.cs Q.chi).1, by simp, fun _ => 0, fun _ => le_rfl, ?_⟩
  simp

lemma smul_mem_sigma (Q : CoxFactor) (r : Q.B →₀ ℝ) {u : Q.B → ℝ} (hu : u ∈ SigmaT Q r)
    {t : ℝ} (ht : 0 ≤ t) : t • u ∈ SigmaT Q r := by
  classical
  obtain ⟨T, hT, hker, c, hc, rfl⟩ := hu
  refine ⟨T, hT, hker, fun v => t * c v, fun v => mul_nonneg ht (hc v), ?_⟩
  change (⇑(t • ∑ v ∈ T.image (lam Q), c v • v)) = _
  rw [Finset.smul_sum]
  simp only [smul_smul]

lemma line_shard_cut (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2)
    {r : Q.B →₀ ℝ} (hr : r ∈ positiveRoots Q.cs)
    {u v : Q.B → ℝ} (hu : u ∈ SigmaT Q r) (hv : auxRootForm Q r v = 0)
    (hn : v ∉ SigmaT Q r) : (0 : Q.B → ℝ) ∈ segment ℝ u v := by
  by_cases hu0 : u = 0
  · rw [hu0]
    exact left_mem_segment _ _ _
  obtain ⟨t, rfl⟩ := multiple_in_kernel Q hQ hr (sigmaT_subset_ker Q r hu) hv hu0
  have ht : t < 0 := lt_of_not_ge (fun ht => hn (smul_mem_sigma Q r hu ht))
  have hp : 0 < 1 - t := by linarith
  refine ⟨-t / (1-t), 1 / (1-t), div_nonneg (by linarith) hp.le,
    div_nonneg zero_le_one hp.le, ?_, ?_⟩
  · field_simp
    ring
  · rw [smul_smul, ← add_smul]
    have he : -t / (1-t) + 1 / (1-t) * t = 0 := by field_simp; ring
    rw [he, zero_smul]

lemma lam_neg (Q : CoxFactor) (a : Q.B →₀ ℝ) : lam Q (-a) = -lam Q a := by
  let f := LinearMap.id - grp Q (Q.chi.prod true * Q.chi.prod false)
  have hx (v : Q.B →₀ ℝ) : f (xv Q.chi v) = v := (F16.one_sub_cox_bijective Q.cs Q.chi).2 v
  have hinj : Function.Injective f := (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
  have hn : xv Q.chi (-a) = -xv Q.chi a := hinj (by rw [hx, map_neg, hx])
  simp only [HXRF.lam, hn, map_neg]

lemma simple_kernel_in_rank_two (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2) (i : Q.B)
    (y : Q.B → ℝ) (hy : auxRootForm Q (simpleRoot i) y = 0) : y ∈ SigmaT Q (simpleRoot i) := by
  classical
  by_cases ex : ∃ j : Q.B, j ≠ i
  · obtain ⟨j, hj⟩ := ex
    have hvertex (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hz : a i = 0) :
        (⇑(lam Q a)) ∈ SigmaT Q (simpleRoot i) := by
      have hf : {a} ∈ gammaC Q.chi := by simp [gammaC, ha]
      have hev := lam_pair_simple Q a i
      rw [hz] at hev
      have hker : gf Q (simpleRoot i) (lam Q a) = 0 := by
        cases Q.chi.colour i <;> simp_all
      exact generator_mem_sigma Q hf (by simpa using hker) (Finset.mem_singleton_self _)
    have hj0 : (simpleRoot j : Q.B →₀ ℝ) i = 0 := Finsupp.single_eq_of_ne (Ne.symm hj)
    have hp := hvertex (simpleRoot j)
      ((F16.mem_aPos _ _).mpr (Or.inl (F8.Inv.simpleRoot_mem_positiveRoots Q.cs j))) hj0
    have hm := hvertex (-simpleRoot j) ((F16.mem_aPos _ _).mpr (Or.inr ⟨j,rfl⟩)) (by simp [hj0])
    have hu : (⇑(lam Q (simpleRoot j))) ≠ (0 : Q.B → ℝ) := by
      intro h
      have h0 : lam Q (simpleRoot j) = 0 := DFunLike.coe_injective h
      have hh := lam_pair_simple Q (simpleRoot j) j
      rw [h0, map_zero, mul_zero] at hh
      cases hcol : Q.chi.colour j <;> norm_num [hcol, simpleRoot] at hh
    obtain ⟨t, he⟩ := multiple_in_kernel Q hQ (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)
      (sigmaT_subset_ker Q _ hp) hy hu
    rw [← he]
    rcases le_total 0 t with ht | ht
    · exact smul_mem_sigma Q _ hp ht
    · have h := smul_mem_sigma Q _ hm (neg_nonneg.mpr ht)
      simpa only [lam_neg, Finsupp.coe_neg, neg_smul, smul_neg, neg_neg] using h
  · push Not at ex
    have he : y = y i • (⇑(simpleRoot i) : Q.B → ℝ) := by
      ext j
      rw [ex j]
      simp [simpleRoot]
    have hi := hy
    rw [he, map_smul, auxRootForm_coe] at hi
    have hdiag : gf Q (simpleRoot i) (simpleRoot i) = 1 := F8.Bridge.geometricForm_simpleRoot_self _
    simp only [hdiag, smul_eq_mul, mul_one] at hi
    rw [he, hi, zero_smul]
    exact zero_mem_sigma Q _

lemma convex_component_rank_two (Q : CoxFactor) (hQ : Fintype.card Q.B ≤ 2) (w : Q.G) :
    ∀ y ∉ ZN Q (inversions Q w), Convex ℝ (connectedComponentIn (ZN Q (inversions Q w))ᶜ y) := by
  apply convex_of_root_cuts Q _ w
  intro w i r hr u hu v hv hn
  by_cases hw : w = 1
  · subst w
    have hr1 : r = simpleRoot i := by
      change grp Q (1 : Q.G)⁻¹ (simpleRoot i) = simpleRoot i
      simp [grp]
    rw [hr1] at hv hn
    exact False.elim (hn (simple_kernel_in_rank_two Q hQ i v hv))
  · have hne : (inversions Q w).Nonempty := by
      by_contra hn
      have he := Set.not_nonempty_iff_eq_empty.mp hn
      have h := (F8.inversionRoots_finite_ncard Q.cs w⁻¹).2
      rw [← inversions_eq, he, Set.ncard_empty, Q.cs.length_inv] at h
      exact hw (Q.cs.length_eq_zero_iff.mp h.symm)
    obtain ⟨a, ha⟩ := hne
    exact ⟨0, line_shard_cut Q hQ hr hu hv hn, a, ha, zero_mem_sigma Q a⟩

/-- A potential cut can be checked on the individual almost-positive
root labels. The sign bit chooses its closed side. -/
def AuxSupportsShard (Q : CoxFactor) (r : Q.B →₀ ℝ) (p : (Q.B →₀ ℝ) × Bool) : Prop :=
  p.1 ∈ positiveRoots Q.cs ∧ p.1 ≠ r ∧
    (∃ b ∈ positiveRoots Q.cs, ∃ k l : ℝ, 0 < k ∧ 0 < l ∧ r = k • p.1 + l • b) ∧
    ∀ a ∈ aPos Q.cs, gf Q r (lam Q a) = 0 → 0 ≤ auxSignedForm Q p (⇑(lam Q a))

lemma nonneg_of_supportsShard (Q : CoxFactor) {r : Q.B →₀ ℝ} {p : (Q.B →₀ ℝ) × Bool}
    (hs : AuxSupportsShard Q r p) {z : Q.B → ℝ} (hz : z ∈ SigmaT Q r) :
    0 ≤ auxSignedForm Q p z := by
  classical
  obtain ⟨T, hT, hker, c, hc, rfl⟩ := hz
  let f := (auxSignedForm Q p).toLinearMap.comp (Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B).toLinearMap
  change 0 ≤ f (∑ v ∈ T.image (lam Q), c v • v)
  rw [map_sum]
  apply Finset.sum_nonneg
  intro v hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg (hc _)
  have hsub := ((F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT).1
  exact hs.2.2.2 a (hsub ha) (hker a ha)

lemma rootShard_iff_separation (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    IsRootShard Q r ↔ ∀ z, auxRootForm Q r z = 0 → z ∉ SigmaT Q r →
      ∃ p, AuxSupportsShard Q r p ∧ auxSignedForm Q p z < 0 := by
  classical
  constructor
  · rintro ⟨P, hP, hmem⟩ z hz hn
    have he : ¬ ∀ p ∈ P, 0 ≤ auxSignedForm Q p z := fun h => hn ((hmem z).mpr ⟨hz,h⟩)
    push Not at he
    obtain ⟨p, hp, hneg⟩ := he
    obtain ⟨ha, hne, hsplit⟩ := hP p hp
    refine ⟨p, ⟨ha, hne, hsplit, ?_⟩, hneg⟩
    intro v hv h0
    have hsingle : {v} ∈ gammaC Q.chi := by simp [gammaC, hv]
    have hker : ∀ a ∈ ({v} : Finset _), gf Q r (lam Q a) = 0 := by simpa using h0
    exact ((hmem _).mp (generator_mem_sigma Q hsingle hker (Finset.mem_singleton_self v))).2 p hp
  · intro h
    let P := ((aPos Q.cs) ×ˢ (Finset.univ : Finset Bool)).filter (AuxSupportsShard Q r)
    have hp (p) : p ∈ P ↔ AuxSupportsShard Q r p := by
      refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => Finset.mem_filter.mpr ⟨?_, hp⟩⟩
      exact Finset.mem_product.mpr ⟨(F16.mem_aPos _ _).mpr (Or.inl hp.1), Finset.mem_univ _⟩
    refine ⟨P, fun p hm => ⟨((hp p).mp hm).1, ((hp p).mp hm).2.1, ((hp p).mp hm).2.2.1⟩, ?_⟩
    intro z
    refine ⟨fun hz => ⟨sigmaT_subset_ker Q r hz, fun p hm => nonneg_of_supportsShard Q ((hp p).mp hm) hz⟩, ?_⟩
    rintro ⟨hz, hside⟩
    by_contra hn
    obtain ⟨p, hP, hneg⟩ := h z hz hn
    exact (not_lt_of_ge (hside p ((hp p).mpr hP))) hneg

lemma shardConv_of_separation
    (h : ∀ (Q : CoxFactor), 2 < Fintype.card Q.B → ∀ r ∈ positiveRoots Q.cs,
      ∀ z, auxRootForm Q r z = 0 → z ∉ SigmaT Q r →
        ∃ p, AuxSupportsShard Q r p ∧ auxSignedForm Q p z < 0) : ShardConv := by
  intro Q N hN
  obtain ⟨w, hw⟩ := hN
  have he : N = inversions Q w := Set.ext hw
  rw [he]
  by_cases hQ : Fintype.card Q.B ≤ 2
  · exact convex_component_rank_two Q hQ w
  · exact convex_of_shardBoundary Q (boundary_of_root_shards Q fun r hr =>
      (rootShard_iff_separation Q r).mpr (h Q (lt_of_not_ge hQ) r hr)) w

/-- The part of the root hyperplane satisfying every signed rank-two inequality
that holds on its orthogonal almost-positive generators. -/
def auxCutRegion (Q : CoxFactor) (r : Q.B →₀ ℝ) : Set (Q.B → ℝ) :=
  {z | auxRootForm Q r z = 0 ∧ ∀ p, AuxSupportsShard Q r p → 0 ≤ auxSignedForm Q p z}

/-- The reverse inclusion supplies exactly the geometric input for the finite
cut description. An exterior point in the hyperplane violates a supporting cut. -/
lemma rootShard_iff_cutRegion_subset (Q : CoxFactor) (r : Q.B →₀ ℝ) :
    IsRootShard Q r ↔ auxCutRegion Q r ⊆ SigmaT Q r := by
  rw [rootShard_iff_separation]
  constructor
  · intro hsep z hz
    by_contra hout
    obtain ⟨p, hp, hneg⟩ := hsep z hz.1 hout
    exact (not_lt_of_ge (hz.2 p hp)) hneg
  · intro hsub z hz hout
    have hfail : ¬ ∀ p, AuxSupportsShard Q r p → 0 ≤ auxSignedForm Q p z :=
      fun hall => hout (hsub ⟨hz, hall⟩)
    push Not at hfail
    exact hfail

end U06sAux

lemma cf91ctl_sf (Q : CoxFactor) (p : (Q.B →₀ ℝ) × Bool) (y : Q.B → ℝ) :
    U06sAux.auxSignedForm Q p y = signedForm Q p y := by
  rcases p with ⟨p, _ | _⟩ <;> rfl

lemma cf91ctl_cut (Q : CoxFactor) (r : Q.B →₀ ℝ) (z : Q.B → ℝ)
    (hz : z ∈ U06sAux.auxCutRegion Q r) : z ∈ rankTwoCutRegion Q r := by
  obtain ⟨h0, h1⟩ := hz
  refine ⟨h0, fun p hp => ?_⟩
  rw [← cf91ctl_sf]
  refine h1 p ⟨hp.1, hp.2.1, hp.2.2.1, fun a ha hr => ?_⟩
  rw [cf91ctl_sf]
  exact hp.2.2.2 a ha hr

end HXU06

namespace HXU06

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06dAux

open scoped BigOperators

open F16 F18 HXRF

variable (Q : CoxFactor)

local notation "V" => (Q.B →₀ ℝ)

/-- A compatible family of labels, with repetitions allowed. -/
def fits {ι : Type*} (a : ι → V) : Prop :=
  ∃ T ∈ gammaC Q.chi, ∀ i, a i ∈ T

theorem almost {ι : Type*} {a : ι → V} (h : fits Q a) (i : ι) : a i ∈ aPos Q.cs := by
  obtain ⟨T,hT,ht⟩ := h
  exact ((F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT).1 (ht i)

theorem coord_nonneg {a : V} (ha : a ∈ aPos Q.cs) (j : Q.B) (hne : a ≠ -simpleRoot j) :
    0 ≤ a j := by
  rcases (F16.mem_aPos Q.cs a).mp ha with h | ⟨k,rfl⟩
  · exact h.2 j
  · have hk : k ≠ j := fun e => hne (e ▸ rfl)
    simp [simpleRoot, Finsupp.single_apply, hk]

theorem coord_zero {ι : Type*} {a : ι → V} (h : fits Q a) {i k : ι} {j : Q.B}
    (hi : a i = -simpleRoot j) (hk : a k ≠ -simpleRoot j) : a k j = 0 := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨hsub,hcomp⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT
  exact (F49.C1Api.compat_neg_simple Q.cs Q.chi j _ (hsub (ht k))).mp
    (hi ▸ hcomp _ (ht i) _ (ht k) (by simpa [hi] using hk.symm))

variable {ι : Type*} [Fintype ι]

noncomputable def mix (a : ι → V) (t : ι → ℝ) : V := ∑ i, t i • a i

theorem mix_coord (a : ι → V) (t : ι → ℝ) (j : Q.B) :
    mix Q a t j = ∑ i, t i * a i j := by
  simp [mix]

/-- On a face the coefficient of the negative simple root is read off from the point. -/
theorem neg_mass {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (j : Q.B) :
    (∑ i, if a i = -simpleRoot j then t i else 0) = max (-(mix Q a t j)) 0 := by
  classical
  rw [mix_coord]
  by_cases h : ∃ i, a i = -simpleRoot j
  · obtain ⟨i,hi⟩ := h
    have he : ∀ k, t k * a k j = -(if a k = -simpleRoot j then t k else 0) := by
      intro k
      split_ifs with hk
      · simp [hk, simpleRoot]
      · simp [coord_zero Q hf hi hk]
    simp only [he, Finset.sum_neg_distrib, neg_neg]
    exact (max_eq_left (Finset.sum_nonneg (fun k _ => by split <;> simp [ht]))).symm
  · simp only [not_exists] at h
    simp only [if_neg (h _), Finset.sum_const_zero]
    exact (max_eq_right (neg_nonpos.mpr (Finset.sum_nonneg fun k _ =>
      mul_nonneg (ht k) (coord_nonneg Q (almost Q hf k) j (h k))))).symm

/-- For positive coefficients, the negative half-space detects the negative simple ray in the face. -/
theorem sign_iff {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 < t i) (j : Q.B) :
    mix Q a t j < 0 ↔ ∃ i, a i = -simpleRoot j := by
  classical
  have hmass := neg_mass Q hf t (fun i => (ht i).le) j
  constructor
  · intro hn
    by_contra! h
    simp [h, max_eq_left (neg_nonneg.mpr hn.le)] at hmass
    linarith
  · rintro ⟨i, hi⟩
    have hp : 0 < ∑ k, if a k = -simpleRoot j then t k else 0 :=
      Finset.sum_pos' (fun k _ => by split <;> simp [(ht k).le])
        ⟨i, Finset.mem_univ _, by simpa [hi] using ht i⟩
    rw [hmass, lt_max_iff] at hp
    simpa using hp

variable {κ : Type*} [Fintype κ]

/-- On the faces through a point the truncated colour reflection agrees with one linear map. -/
noncomputable def tauMap (b : Bool) (x : V) : V →ₗ[ℝ] V :=
  grp Q (Q.chi.prod b) +
    ∑ j ∈ Finset.univ.filter (fun j => x j < 0 ∧ Q.chi.colour j ≠ b),
      (Finsupp.lapply j).smulRight (simpleRoot j - grp Q (Q.chi.prod b) (simpleRoot j))

theorem tauMap_label {a : ι → V} (hf : fits Q a) (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (b : Bool) (i : ι) :
    tauMap Q b (mix Q a t) (a i) = F49.tauC Q.chi b (a i) := by
  classical
  let negs := Finset.univ.filter (fun j => mix Q a t j < 0 ∧ Q.chi.colour j ≠ b)
  unfold tauMap
  rw [LinearMap.add_apply, LinearMap.sum_apply]
  change grp Q _ (a i) + ∑ j ∈ negs, _ = _
  simp only [LinearMap.smulRight_apply, Finsupp.lapply_apply]
  unfold F49.tauC
  split_ifs with hex
  · obtain ⟨j,hb,hij⟩ := hex
    have hj : j ∈ negs := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (sign_iff Q hf t ht j).mpr ⟨i,hij⟩, hb⟩
    rw [Finset.sum_eq_single j, hij]
    · simp [simpleRoot, neg_smul] <;> abel
    · intro k hk hkj
      simp [hij, simpleRoot, Finsupp.single_apply, hkj.symm]
    · exact fun h => (h hj).elim
  · rw [Finset.sum_eq_zero, add_zero]
    · rfl
    intro j hj
    obtain ⟨_, hn, hc⟩ := Finset.mem_filter.mp hj
    obtain ⟨k,hk⟩ := (sign_iff Q hf t ht j).mp hn
    rw [coord_zero Q hf hk (fun hi => hex ⟨j,hc,hi⟩), zero_smul]

theorem fits_tau {a : ι → V} (hf : fits Q a) (b : Bool) :
    fits Q (fun i => F49.tauC Q.chi b (a i)) := by
  classical
  obtain ⟨T,hT,hf⟩ := hf
  refine ⟨T.image (F49.tauC Q.chi b), ?_, fun i => Finset.mem_image_of_mem _ (hf i)⟩
  obtain ⟨hsub,hcomp⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT
  apply (F16.CpfApi.mem_gammaC_iff _ _).mpr
  constructor
  · rintro _ hx
    obtain ⟨x,hxT,rfl⟩ := Finset.mem_image.mp hx
    exact (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1 b _ (hsub hxT)
  · intro _ hx _ hy hne
    obtain ⟨x,hxT,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,hyT,rfl⟩ := Finset.mem_image.mp hy
    have hxy : x ≠ y := fun h => hne (congrArg _ h)
    have hC := hcomp _ hxT _ hyT hxy
    have hTau := F49.BaseApi.tau_eq16 Q.cs Q.chi
    cases b
    · rw [← hTau.2.2.1 x (hsub hxT), ← hTau.2.2.1 y (hsub hyT)]
      exact (F44.Bridge.compat_srphi Q.cs Q.irr Q.chi (hsub hxT) (hsub hyT) hxy).mpr hC
    · rw [← hTau.1 x, ← hTau.1 y]
      exact (F44.Bridge.compat_sphi Q.cs Q.irr Q.chi (hsub hxT) (hsub hyT) hxy).mpr hC

theorem tau_mix_eq {a : ι → V} {a' : κ → V} (ha : fits Q a) (ha' : fits Q a')
    {t : ι → ℝ} {u : κ → ℝ} (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (he : mix Q a t = mix Q a' u) (b : Bool) :
    mix Q (fun i => F49.tauC Q.chi b (a i)) t = mix Q (fun i => F49.tauC Q.chi b (a' i)) u := by
  let L := tauMap Q b (mix Q a t)
  have h1 : ∀ i, L (a i) = F49.tauC Q.chi b (a i) := tauMap_label Q ha t ht b
  have h2 : ∀ i, L (a' i) = F49.tauC Q.chi b (a' i) := by
    dsimp [L]
    rw [he]
    exact tauMap_label Q ha' u hu b
  simpa only [mix, map_sum, map_smul, h1, h2] using congrArg L he

theorem rot_faces_eq {a : ι → V} {a' : κ → V} (ha : fits Q a) (ha' : fits Q a')
    {t : ι → ℝ} {u : κ → ℝ} (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (he : mix Q a t = mix Q a' u) (k : ℕ) :
    let r := (Rphi Q.chi)^[k]
    fits Q (fun i => r (a i)) ∧ fits Q (fun i => r (a' i)) ∧
      mix Q (fun i => r (a i)) t = mix Q (fun i => r (a' i)) u := by
  induction k with
  | zero => exact ⟨ha,ha',he⟩
  | succ k ih =>
    obtain ⟨hf,hg,heq⟩ := ih
    have hf' := fits_tau Q hf false
    have hg' := fits_tau Q hg false
    have heq' := tau_mix_eq Q hf hg ht hu heq false
    simpa only [Function.iterate_succ_apply', (F49.BaseApi.tau_eq16 Q.cs Q.chi).2.1] using
      And.intro (fits_tau Q hf' true) (And.intro (fits_tau Q hg' true) (tau_mix_eq Q hf' hg' ht hu heq' true))

/-- Two positive face decompositions of the same vector have the same carrier labels. -/
theorem carrier_subset {a : ι → V} {a' : κ → V} (ha : fits Q a) (ha' : fits Q a')
    {t : ι → ℝ} {u : κ → ℝ} (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (he : mix Q a t = mix Q a' u) (i : ι) : ∃ j, a' j = a i := by
  obtain ⟨k,j,hk⟩ := (F49.rot_neg Q.cs Q.chi).1 _ (almost Q ha i)
  obtain ⟨hf,hg,hh⟩ := rot_faces_eq Q ha ha' ht hu he k
  have hn := (sign_iff Q hf t ht j).mpr ⟨i,hk⟩
  rw [hh] at hn
  obtain ⟨l,hl⟩ := (sign_iff Q hg u hu j).mp hn
  exact ⟨l, F49.C1Api.iterate_injOn Q.cs Q.chi k (almost Q ha' l) (almost Q ha i) (hl.trans hk.symm)⟩

noncomputable def lamE : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective
    ({ toFun := lam Q
       map_add' := fun a b => by simp [HXRF.lam, F44.Orth.xv_add Q.cs]
       map_smul' := fun s a => by simp [HXRF.lam, F44.Orth.xv_smul Q.cs] } : V →ₗ[ℝ] V) (by
    constructor
    · intro a b h
      have he := F16.Glue.geometricRepresentation_apply_injective Q.cs (cw Q) h
      change xv Q.chi a = xv Q.chi b at he
      rw [← F44.Bridge.xv_sub Q.cs Q.chi a, he, F44.Bridge.xv_sub]
    · intro y
      let v := grp Q (cw Q)⁻¹ y
      refine ⟨v - grp Q (Q.chi.prod true * Q.chi.prod false) v, ?_⟩
      change grp Q (cw Q) (xv Q.chi _) = y
      have hv : xv Q.chi (v - grp Q (Q.chi.prod true * Q.chi.prod false) v) = v :=
        (F44.Bridge.xv_eq_iff Q.cs Q.chi _ v).mpr rfl
      rw [hv]
      exact F16.Glue.geometricRepresentation_apply_inv_apply Q.cs _ y)

noncomputable abbrev toPi := Finsupp.linearEquivFunOnFinite ℝ ℝ Q.B

noncomputable def lamHomeo : (Q.B → ℝ) ≃L[ℝ] (Q.B → ℝ) :=
  (((toPi Q).symm.trans (lamE Q)).trans (toPi Q)).toContinuousLinearEquiv

@[simp] theorem lamHomeo_coe (x : V) : lamHomeo Q (⇑x) = ⇑(lam Q x) := by
  change toPi Q (lamE Q ((toPi Q).symm (toPi Q x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem mix_subtype (T : Finset V) (t : V → ℝ) :
    mix Q (fun a : T => a.val) (fun a => t a.val) = ∑ a ∈ T, t a • a := by
  exact Finset.sum_attach T (fun a => t a • a)

theorem fits_subtype {T : Finset V} (hT : T ∈ gammaC Q.chi) :
    fits Q (fun a : T => a.val) := ⟨T,hT,Subtype.prop⟩

open Classical in
theorem sum_pos_filter (T : Finset V) (t : V → ℝ) (ht : ∀ a ∈ T, 0 ≤ t a) :
    ∑ a ∈ T.filter (fun a => 0 < t a), t a • a = ∑ a ∈ T, t a • a := by
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hn
  have h := ht a ha
  have he : t a = 0 := by
    by_contra! hne
    exact hn (Finset.mem_filter.mpr ⟨ha,lt_of_le_of_ne h hne.symm⟩)
  simp [he]

/-- An arrangement point written in label coordinates with its positive support. -/
def Bad (N : Set V) : Set (Q.B → ℝ) :=
  {x | ∃ r ∈ N, ∃ T ∈ gammaC Q.chi, (∀ a ∈ T, gf Q r (lam Q a) = 0) ∧
    ∃ t : T → ℝ, (∀ a, 0 < t a) ∧ x = ⇑(mix Q (fun a : T => a.val) t)}

theorem bad_iff (N : Set V) (x : Q.B → ℝ) :
    x ∈ Bad Q N ↔ lamHomeo Q x ∈ ZN Q N := by
  classical
  constructor
  · rintro ⟨r,hr,T,hT,hperp,t,ht,rfl⟩
    refine ⟨r,hr,T,hT,hperp,?_,?_,?_⟩
    · exact fun v => if h : (lamE Q).symm v ∈ T then t ⟨_,h⟩ else 0
    · intro v
      split <;> first | exact (ht _).le | rfl
    · rw [lamHomeo_coe]
      apply congrArg DFunLike.coe
      rw [Finset.sum_image (g := lam Q) (fun a _ b _ h => (lamE Q).injective h)]
      change lamE Q (∑ a : T, t a • a.val) = _
      rw [map_sum]
      simp only [map_smul]
      rw [← Finset.sum_attach T]
      apply Finset.sum_congr rfl
      intro a _
      have ha : (lamE Q).symm (lam Q a.val) = a.val := (lamE Q).symm_apply_apply _
      simp [ha, a.prop]
      rfl
  · rintro ⟨r,hr,T,hT,hperp,t,ht,he⟩
    let u := fun a => t (lam Q a)
    let S := T.filter (fun a => 0 < u a)
    have hsub : S ⊆ T := Finset.filter_subset _ _
    refine ⟨r,hr,S,(F16.gammaC_isComplex Q.cs Q.chi).2 T hT S hsub, fun a ha => hperp a (hsub ha),
      fun a => u a.val, fun a => (Finset.mem_filter.mp a.prop).2, ?_⟩
    apply (lamHomeo Q).injective
    rw [lamHomeo_coe, mix_subtype, sum_pos_filter Q T u (fun a _ => ht _)]
    rw [Finset.sum_image (g := lam Q) (fun a _ b _ h => (lamE Q).injective h)] at he
    rw [he]
    apply congrArg DFunLike.coe
    change _ = lamE Q _
    rw [map_sum]
    simp [u]
    rfl

/-- Weights in a compatible expansion are unique on each face. -/
theorem mix_inj {T : Finset V} (hT : T ∈ gammaC Q.chi) :
    Function.Injective (mix Q (fun a : T => a.val)) := by
  classical
  intro t u h
  let v := fun a => |t a| + |u a| + 1
  have ht : ∀ a, 0 < (t + v) a := fun a => by
    dsimp [v]; linarith [neg_abs_le (t a), abs_nonneg (u a)]
  have hu : ∀ a, 0 < (u + v) a := fun a => by
    dsimp [v]; linarith [neg_abs_le (u a), abs_nonneg (t a)]
  have hadd (w : T → ℝ) : mix Q (fun a : T => a.val) (w + v) =
      mix Q (fun a : T => a.val) w + mix Q (fun a : T => a.val) v := by
    simp [mix, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have he := (hadd t).trans ((congrArg (· + mix Q (fun a : T => a.val) v) h).trans (hadd u).symm)
  funext a
  obtain ⟨k,j,hk⟩ := (F49.rot_neg Q.cs Q.chi).1 a.val (almost Q (fits_subtype Q hT) a)
  obtain ⟨hf,_,he'⟩ := rot_faces_eq Q (fits_subtype Q hT) (fits_subtype Q hT) ht hu he k
  have h1 := neg_mass Q hf (t+v) (fun a => (ht a).le) j
  have h2 := neg_mass Q hf (u+v) (fun a => (hu a).le) j
  rw [he', ← h2] at h1
  have hiff (b : T) : (Rphi Q.chi)^[k] b.val = -simpleRoot j ↔ b = a := by
    rw [← hk]
    exact ⟨fun e => Subtype.ext (F49.C1Api.iterate_injOn Q.cs Q.chi k
      (almost Q (fits_subtype Q hT) b) (almost Q (fits_subtype Q hT) a) e), fun e => e ▸ rfl⟩
  simpa [hiff, Pi.add_apply] using h1

noncomputable def faceMap (T : Finset V) : (T → ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
  (toPi Q).toLinearMap.comp
    ({ toFun := mix Q (fun a : T => a.val)
       map_add' := fun t u => by simp [mix, Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun s t => by simp [mix, Pi.smul_apply, Finset.smul_sum, smul_smul] } : (T → ℝ) →ₗ[ℝ] V)

theorem closed_face {T : Finset V} (hT : T ∈ gammaC Q.chi) :
    IsClosed (faceMap Q T '' {t | ∀ a, 0 ≤ t a}) := by
  have hinj : Function.Injective (faceMap Q T) := (toPi Q).injective.comp (mix_inj Q hT)
  apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)).isClosedMap
  have horth : {t : T → ℝ | ∀ a, 0 ≤ t a} = ⋂ a : T, {t | 0 ≤ t a} := by ext; simp
  rw [horth]
  exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)

open Classical in
noncomputable def weight {T : Finset V} (u : T → ℝ) (a : V) : ℝ := if h : a ∈ T then u ⟨a,h⟩ else 0

@[simp] theorem weight_val {T : Finset V} (u : T → ℝ) (a : T) : weight Q u a.val = u a := by
  simp [weight, a.prop]

theorem expand {T : Finset V} (u : T → ℝ) :
    mix Q (fun a : T => a.val) u = ∑ a ∈ T, weight Q u a • a := by
  rw [← mix_subtype]
  simp

theorem mem_bad_of_sum {N : Set V} {r : V} (hr : r ∈ N) {T : Finset V}
    (hT : T ∈ gammaC Q.chi) (hp : ∀ a ∈ T, gf Q r (lam Q a) = 0)
    (t : V → ℝ) (ht : ∀ a ∈ T, 0 ≤ t a) :
    (⇑(∑ a ∈ T, t a • a) : Q.B → ℝ) ∈ Bad Q N := by
  classical
  let S := T.filter (fun a => 0 < t a)
  have hs : S ⊆ T := Finset.filter_subset _ _
  exact ⟨r,hr,S,(F16.gammaC_isComplex Q.cs Q.chi).2 _ hT _ hs,fun a ha => hp a (hs ha),
    fun a => t a.val,fun a => (Finset.mem_filter.mp a.prop).2,congrArg DFunLike.coe
      ((sum_pos_filter Q T t ht).symm.trans (mix_subtype Q S t).symm)⟩

theorem bad_closed (N : Set V) : IsClosed (Bad Q N) := by
  classical
  let S := (gammaC Q.chi).filter (fun T => ∃ r ∈ N, ∀ a ∈ T, gf Q r (lam Q a) = 0)
  have he : Bad Q N = ⋃ T ∈ S, faceMap Q T '' {t | ∀ a, 0 ≤ t a} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨r,hr,T,hT,hp,t,ht,rfl⟩
      exact ⟨T,Finset.mem_filter.mpr ⟨hT,r,hr,hp⟩,t,fun a => (ht a).le,rfl⟩
    · rintro ⟨T,hT,t,ht,rfl⟩
      obtain ⟨hface,r,hr,hp⟩ := Finset.mem_filter.mp hT
      change (⇑(mix Q (fun a : T => a.val) t) : Q.B → ℝ) ∈ Bad Q N
      rw [expand Q t]
      exact mem_bad_of_sum Q hr hface hp _ (fun a ha => by simpa [weight, ha] using ht ⟨a,ha⟩)
  rw [he]
  exact S.finite_toSet.isClosed_biUnion fun T hT => closed_face Q (Finset.mem_filter.mp hT).1

theorem root_image (w : Q.G) {r : V} (hr : r ∈ roots Q.cs) : grp Q w r ∈ roots Q.cs := by
  obtain ⟨u,i,rfl⟩ := hr
  exact ⟨w*u,i,F16.Glue.geometricRepresentation_mul_apply Q.cs w u _⟩

theorem inv_Nq (q : V) : IsInvSet Q (Nq Q q) := by
  classical
  obtain ⟨ω,hω⟩ := F44.Bridge.exists_fundamentalWeights Q.cs
  let d := ∑ i, ω i
  have hd (r : V) (hr : r ∈ positiveRoots Q.cs) : 0 < gf Q r d := by
    have hform : gf Q r d = ∑ i, r i := by simp only [d, gf, map_sum, F44.Orth.form_weight hω]
    rw [hform]
    apply Finset.sum_pos' (fun i _ => hr.2 i)
    have hsg := F8.root_nonneg_or_nonpos Q.cs r hr.1
    by_contra! hn
    apply hsg.2
    exact ⟨hr.2,fun i => hn i (Finset.mem_univ _)⟩
  let cost := fun r : V => max 0 (gf Q r d / (-gf Q r q))
  let m := 1 + ∑ r ∈ aPos Q.cs, cost r
  have hm : 0 < m := by
    have hsum : 0 ≤ ∑ r ∈ aPos Q.cs, cost r := Finset.sum_nonneg (fun r _ => le_max_left 0 _)
    dsimp only [m]; linarith
  let z := m • q + d
  have hneg (r : V) (hr : r ∈ positiveRoots Q.cs) (h : gf Q r q < 0) : gf Q r z < 0 := by
    have hmem := (F16.mem_aPos Q.cs r).mpr (Or.inl hr)
    have hlt : gf Q r d / (-gf Q r q) < m := by
      have hle := Finset.single_le_sum (f := cost) (fun a _ => le_max_left 0 _) hmem
      have hle' : gf Q r d / (-gf Q r q) ≤ cost r := le_max_right _ _
      dsimp only [m]; linarith
    have hprod := (div_lt_iff₀ (neg_pos.mpr h)).mp hlt
    simp only [z, map_add, map_smul, smul_eq_mul]
    linarith
  have hpos (r : V) (hr : r ∈ positiveRoots Q.cs) (h : 0 ≤ gf Q r q) : 0 < gf Q r z := by
    simp only [z, map_add, map_smul, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hm.le h) (hd r hr)
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs z
  refine ⟨w,fun r => ?_⟩
  change (r ∈ positiveRoots Q.cs ∧ gf Q r q < 0) ↔ _
  constructor
  · rintro ⟨hr,hn⟩
    refine ⟨hr,fun hplus => ?_⟩
    have hnegv : F8.IsNonpos (-grp Q w r) := fun i => by simpa using neg_nonpos.mpr (hplus i)
    have h := F8.CH.form_nonpos_of_isNonpos hnegv hw
    change gf Q (-grp Q w r) (grp Q w z) ≤ 0 at h
    rw [map_neg, LinearMap.neg_apply] at h
    have hi : gf Q (grp Q w r) (grp Q w z) = gf Q r z := F16.Glue.geometricForm_geometricRepresentation Q.cs w _ _
    rw [hi] at h
    linarith [hneg r hr hn]
  · rintro ⟨hr,hs⟩
    refine ⟨hr, lt_of_not_ge (fun h => ?_)⟩
    have hn := (F8.root_nonneg_or_nonpos Q.cs _ (root_image Q w hr.1)).1.resolve_left hs
    have hp := F8.CH.form_nonpos_of_isNonpos hn hw
    change gf Q (grp Q w r) (grp Q w z) ≤ 0 at hp
    have hi : gf Q (grp Q w r) (grp Q w z) = gf Q r z := F16.Glue.geometricForm_geometricRepresentation Q.cs w _ _
    rw [hi] at hp
    exact (hpos r hr h).not_ge hp

theorem colorJ (F : F16.Refl) (j : Q.B) : InJ Q F j ↔ Q.chi.colour j = jcol F := by
  cases F <;> rfl

noncomputable abbrev actCol (b : Bool) := grp Q (Q.chi.prod b)

theorem actCol_twice (b : Bool) (x : V) : actCol Q b (actCol Q b x) = x :=
  F20.TauApi.TauInt.prod_prod_apply Q.cs (F20.Glue.ofF16 Q.chi) b x

theorem actCol_coord (b : Bool) (x : V) (j : Q.B) (hj : Q.chi.colour j ≠ b) :
    actCol Q b x j = x j := by
  change (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod b) x) j = _
  rw [F44.Bridge.prod_apply]
  simp only [Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  rw [Finset.sum_eq_zero, sub_zero]
  intro k hk
  have hne : k ≠ j := fun e => hj (e ▸ (Finset.mem_filter.mp hk).2)
  simp [simpleRoot, hne]

theorem actCol_simple (j : Q.B) (b : Bool) (hj : Q.chi.colour j = b) :
    actCol Q b (simpleRoot j) = -simpleRoot j :=
  F20.TauApi.TauInt.prod_simpleRoot_self Q.cs (F20.Glue.ofF16 Q.chi) hj

theorem lam_actCol (b : Bool) (a : V) :
    lam Q (actCol Q (!b) a) = -actCol Q b (lam Q a) := by
  cases b
  · change grp Q _ (xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true) a)) = _
    rw [(F44.Bridge.x_comm Q.cs Q.chi a).1, map_neg]
    rfl
  · change grp Q _ (xv Q.chi (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) a)) = _
    rw [(F44.Bridge.x_comm Q.cs Q.chi a).2, map_neg]
    simp only [F16.Glue.geometricRepresentation_mul_apply]
    change -actCol Q false (actCol Q false _) = _
    rw [actCol_twice]
    rfl

/-- The signed geometric coordinate of a λ-vector is the label coordinate. -/
theorem pair_lam (a : V) (j : Q.B) :
    (if Q.chi.colour j then (2:ℝ) else -2) * gf Q (simpleRoot j) (lam Q a) = a j := by
  have hadj : gf Q (simpleRoot j) (lam Q a) =
      gf Q (actCol Q false (simpleRoot j)) (xv Q.chi a) :=
    (F44.Orth.form_selfAdj Q.cs (F44.Bridge.prod_mul_self Q.cs Q.chi false) _ _).symm
  rw [hadj]
  cases hj : Q.chi.colour j
  · rw [actCol_simple Q j false hj, map_neg, LinearMap.neg_apply]
    have h : gf Q (simpleRoot j) (xv Q.chi a) = a j / 2 := (F44.form_xv Q.cs Q.chi a).1 j hj
    simp [h]
    <;> ring
  · have h : gf Q (actCol Q false (simpleRoot j)) (xv Q.chi a) = a j / 2 :=
      (F44.form_xv Q.cs Q.chi a).2 j hj
    simp [h]
    <;> ring

variable (F : F16.Refl)

noncomputable abbrev kAct := actCol Q (!(jcol F))

theorem inJ_ne_k {j : Q.B} (h : InJ Q F j) : Q.chi.colour j ≠ !(jcol F) := by
  rw [(colorJ Q F j).mp h]
  cases jcol F <;> decide

theorem kcoord (x : V) (j : {j : Q.B // InJ Q F j}) : kAct Q F x j.val = x j.val :=
  actCol_coord Q _ x _ (inJ_ne_k Q F j.prop)

theorem notJ_col {j : Q.B} (h : ¬ InJ Q F j) : Q.chi.colour j = !(jcol F) := by
  rw [colorJ] at h
  cases hc : Q.chi.colour j <;> cases hb : jcol F <;> simp_all

noncomputable def sigmaL : (Q.B → ℝ) →ₗ[ℝ] (Q.B → ℝ) :=
  (toPi Q).toLinearMap.comp ((kAct Q F).comp (toPi Q).symm.toLinearMap)

theorem sigma_coe (x : V) : sigmaL Q F (⇑x) = ⇑(kAct Q F x) := by
  change toPi Q (kAct Q F ((toPi Q).symm (toPi Q x))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

def sector : Set (Q.B → ℝ) := {x | ∀ j, InJ Q F j → 0 ≤ x j}

theorem klabel {T : Finset V} (hT : T ∈ gammaC Q.chi) {t : T → ℝ}
    (ht : ∀ a, 0 < t a) (hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F) (a : T) :
    F49.tauC Q.chi (!(jcol F)) a.val = kAct Q F a.val := by
  classical
  unfold F49.tauC
  split_ifs with hex
  · obtain ⟨j,hcol,hj⟩ := hex
    have hj' : InJ Q F j := by
      by_contra hn
      exact hcol (notJ_col Q F hn)
    have hneg := (sign_iff Q (fits_subtype Q hT) t ht j).mpr ⟨a,hj⟩
    exact False.elim (hneg.not_ge (hR j hj'))
  · rfl

theorem rot_support {T : Finset V} (hT : T ∈ gammaC Q.chi) {t : T → ℝ} (ht : ∀ a, 0 < t a)
    (hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F) : T.image (kAct Q F) ∈ gammaC Q.chi := by
  obtain ⟨S,hS,hmem⟩ := fits_tau Q (fits_subtype Q hT) (!(jcol F))
  apply (F16.gammaC_isComplex Q.cs Q.chi).2 S hS
  intro v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  rw [← klabel Q F hT ht hR ⟨a,ha⟩]
  exact hmem ⟨a,ha⟩

theorem image_closed {T : Finset V} (h : T.image (kAct Q F) = T) {a : V} (ha : a ∈ T) :
    kAct Q F a ∈ T := h ▸ Finset.mem_image_of_mem _ ha

noncomputable def posL : V →ₗ[ℝ] EJ Q F where
  toFun := jpos Q F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem posL_apply (x : V) : posL Q F x = jpos Q F x := rfl

theorem fixed_face {T : Finset V} (hT : T ∈ gammaC Q.chi) {t : T → ℝ} (ht : ∀ a, 0 < t a)
    (hR : ⇑(mix Q (fun a : T => a.val) t) ∈ sector Q F)
    (hfix : kAct Q F (mix Q (fun a : T => a.val) t) = mix Q (fun a : T => a.val) t) :
    IsOmFace Q F T := by
  classical
  have hf := fits_subtype Q hT
  have hrot := rot_support Q F hT ht hR
  have hg : fits Q (fun a : T => kAct Q F a.val) :=
    ⟨_,hrot,fun i => Finset.mem_image_of_mem _ i.prop⟩
  have he : mix Q (fun a : T => kAct Q F a.val) t = mix Q (fun a : T => a.val) t := by
    simpa only [mix,map_sum,map_smul] using hfix
  have hc {a : V} (ha : a ∈ T) : kAct Q F a ∈ T := by
    obtain ⟨i,hi⟩ := carrier_subset Q hg hf ht ht he ⟨a,ha⟩
    exact hi ▸ i.prop
  have hneg {a : V} (ha : a ∈ T) (j : Q.B) : a ≠ -simpleRoot j := by
    intro hj
    by_cases hJ : InJ Q F j
    · have hh := (sign_iff Q hf t ht j).mpr ⟨⟨a,ha⟩,hj⟩
      exact hh.not_ge (hR j hJ)
    · subst a
      have hpos := hc ha
      rw [map_neg,actCol_simple Q j _ (notJ_col Q F hJ),neg_neg] at hpos
      have hne : (simpleRoot j : V) ≠ -simpleRoot j := by
        intro e
        have he := congrArg (fun a : V => a j) e
        norm_num [simpleRoot] at he
      have hz := coord_zero Q hf (i := ⟨_,ha⟩) (k := ⟨_,hpos⟩) rfl hne
      simpa [simpleRoot] using hz
  refine ⟨hT,?_,Finset.Subset.antisymm ?_ ?_⟩
  · intro a ha
    refine ⟨((F16.mem_aPos Q.cs a).mp (almost Q hf ⟨a,ha⟩)).resolve_right (by
      rintro ⟨k,hk⟩; exact hneg ha k hk),?_⟩
    intro k hk eq
    subst a
    have hbad := hc ha
    rw [actCol_simple Q k _ (notJ_col Q F hk)] at hbad
    exact hneg hbad k rfl
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact hc ha
  · intro a ha
    exact Finset.mem_image.mpr ⟨kAct Q F a,hc ha,actCol_twice Q _ _⟩

end U06dAux

end HXU06

namespace HXU06

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06rAux

theorem exists_pos_pairing (Q : CoxFactor) :
    ∃ ρ : Q.B →₀ ℝ, ∀ r ∈ positiveRoots Q.cs, 0 < gf Q r ρ := by
  classical
  obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights Q.cs
  unfold F8.IsFundamentalWeights at hω
  refine ⟨∑ i, ω i, ?_⟩
  intro r hr
  have hsimple (k : Q.B) : F8.CoxeterMatrix.geometricForm Q.M (F8.simpleRoot k) (∑ i, ω i) = 1 := by
    simp [map_sum, hω]
  change 0 < F8.CoxeterMatrix.geometricForm Q.M r _
  rw [F8.CH.form_eq_sum]
  simp only [hsimple, mul_one]
  have hn : r ≠ 0 := by
    have h := F8.Roots.form_self_of_mem_roots Q.cs hr.1
    rintro rfl
    simp at h
  exact Finset.sum_pos (fun i hi => lt_of_le_of_ne (hr.2 i)
    (Ne.symm (Finsupp.mem_support_iff.mp hi))) (Finsupp.support_nonempty_iff.mpr hn)

section RootCone

abbrev Label (Q : CoxFactor) := {a : Q.B →₀ ℝ // a ∈ aPos Q.cs}

noncomputable def tau (Q : CoxFactor) (b : Bool) : Equiv.Perm (Label Q) :=
  let f := fun a : Label Q => (⟨F49.tauC Q.chi b a.val,
    (F49.BaseApi.tau_aPos16 Q.cs Q.chi).1 b a.val a.prop⟩ : Label Q)
  let h : Function.Involutive f := fun a =>
    Subtype.ext ((F49.BaseApi.tau_eq16 Q.cs Q.chi).2.2.2 b a.val a.prop)
  ⟨f, f, h, h⟩

@[simp] theorem tau_twice (Q : CoxFactor) (b : Bool) (a : Label Q) :
    tau Q b (tau Q b a) = a := (tau Q b).left_inv a

theorem tau_compat (Q : CoxFactor) (e : Bool) (a b : Label Q) (h : Compat Q.chi a.val b.val) :
    Compat Q.chi (tau Q e a).val (tau Q e b).val := by
  let χ : F26.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩
  have iffC := F49.C1Api.compat_iff_fzDC Q.cs Q.chi χ rfl
  have hab := (iffC _ a.prop _ b.prop).mp h
  apply (iffC _ (tau Q e a).prop _ (tau Q e b).prop).mpr
  refine ⟨?_, fun he => hab.2 (congrArg Subtype.val ((tau Q e).injective (Subtype.ext he)))⟩
  exact ((F26.hfz_fzDC Q.cs χ).2.2 e _ a.prop _ b.prop).trans hab.1

end RootCone

section SectionMap

theorem inJ_iff (Q : CoxFactor) (F : F16.Refl) (j : Q.B) :
    InJ Q F j ↔ Q.chi.colour j = jcol F := by cases F <;> rfl

end SectionMap

end U06rAux

end HXU06

namespace HXU06

open F1 F16 F18 HXRF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U06oAux

section Orthant

variable (Q : CoxFactor) (F : F16.Refl)

theorem cK_squared : cK Q F * cK Q F = 1 := by
  let s := Finset.univ.filter (fun i => Q.chi.colour i = !(jcol F))
  have comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) := by
    intro i hi j hj _
    exact Q.chi.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  calc
    _ = s.noncommProd (Q.cs.simple * Q.cs.simple) _ :=
      (Finset.noncommProd_mul_distrib Q.cs.simple Q.cs.simple comm comm comm).symm
    _ = 1 := Finset.noncommProd_induction _ _ _ (· = 1)
      (by rintro a b rfl rfl; exact one_mul _) rfl (fun i _ => Q.cs.simple_mul_simple_self i)

theorem cK_involutive : Function.Involutive (grp Q (cK Q F)) := by
  intro a
  change ((F16.CoxeterSystem.geometricRepresentation Q.cs) (cK Q F) *
    (F16.CoxeterSystem.geometricRepresentation Q.cs) (cK Q F)) a = a
  rw [← map_mul, cK_squared, map_one]
  rfl

theorem atomOf_cK (a : Q.B →₀ ℝ) : atomOf Q F (grp Q (cK Q F) a) = atomOf Q F a := by
  unfold atomOf
  rw [cK_involutive Q F a, Finset.pair_comm]

end Orthant

section Blocks

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

theorem earlierBlock (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1) :
    tb (cw Q)⁻¹ < tb b := by
  have hzero : kap Q L (cw Q)⁻¹ = 0 := by
    apply Nat.le_zero.mp
    apply Nat.sInf_le
    refine ⟨1, Subgroup.one_mem _, ?_⟩
    simp
  apply ht.2
  rw [hzero, ← hz.2]
  exact Nat.pos_of_ne_zero (fun h => hne (Q.cs.length_eq_zero_iff.mp h))

theorem noNewEmpty (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1) :
    ∅ ∉ Ublk Q F u 1 L b \ Oblk Q F u 1 L tb b := by
  classical
  intro h
  obtain ⟨hU, hO⟩ := Finset.mem_sdiff.mp h
  apply hO
  refine Finset.mem_filter.mpr ⟨hU, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1, ?_⟩⟩
  exact ⟨(cw Q)⁻¹, earlierBlock Q L tb b z ht hz hne, 1, Subgroup.one_mem _, by simp [InSheet]⟩

end Blocks

section Sheets

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (tb : Q.G → ℕ) (b z : Q.G)

theorem memberComplex : IsComplex (piece Q (some F) u 1) :=
  F16.orbitC_isComplex _ _ (F16.cpf_isComplex Q.cs Q.chi)

theorem inSheet_down {w : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : InSheet Q w σ) (ht : τ ⊆ σ) : InSheet Q w τ :=
  fun A hA => hs A (ht hA)

theorem inBlock_down {y : Q.G} {σ τ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : InBlock Q L y σ) (ht : τ ⊆ σ) : InBlock Q L y τ := by
  obtain ⟨g, hg, h⟩ := hs
  exact ⟨g, hg, inSheet_down Q h ht⟩

theorem oldComplex (ht : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z) (hne : z ≠ 1) :
    IsComplex (Oblk Q F u 1 L tb b) := by
  classical
  have hK := memberComplex Q F u
  have emptyU : ∅ ∈ Ublk Q F u 1 L b :=
    Finset.mem_filter.mpr ⟨hK.1, 1, Subgroup.one_mem _, by simp [InSheet]⟩
  constructor
  · by_contra h
    exact noNewEmpty Q F u L tb b z ht hz hne (Finset.mem_sdiff.mpr ⟨emptyU, h⟩)
  · intro σ hσ τ h
    obtain ⟨hU, hB⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hKσ, hβ⟩ := Finset.mem_filter.mp hU
    obtain ⟨_, y, hy, hs⟩ := Finset.mem_filter.mp hB
    have hKτ := hK.2 σ hKσ τ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hKτ, inBlock_down Q L hβ h⟩,
      Finset.mem_filter.mpr ⟨hKτ, y, hy, inBlock_down Q L hs h⟩⟩

open Classical in
noncomputable def sheet (w : Q.G) : Finset (Finset (AtomOf (CPFVtx Q.B))) :=
  (piece Q (some F) u 1).filter (InSheet Q w)

end Sheets

section LabelMaps

variable (Q : CoxFactor)

open Classical in
noncomputable def labelAtom (A : AtomOf (CPFVtx Q.B)) : AtomOf (Q.B →₀ ℝ) :=
  ⟨A.val.image CPFVtx.root⟩

open Classical in
noncomputable def labels (X : Finset (Finset (AtomOf (CPFVtx Q.B)))) :
    Finset (Finset (AtomOf (Q.B →₀ ℝ))) := X.image (Finset.image (labelAtom Q))

end LabelMaps

section SignChanges

variable (Q : CoxFactor) (F : F16.Refl)

abbrev JIndex := {j : Q.B // InJ Q F j}

theorem j_colour (j : JIndex Q F) : Q.chi.colour j.1 = jcol F := by cases F <;> exact j.2

end SignChanges

section NormalForm

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (b z : Q.G)

theorem mul_act (g h : Q.G) (x : Q.B →₀ ℝ) : grp Q (g * h) x = grp Q g (grp Q h x) :=
  F8.Bridge.geometricRepresentation_mul_apply Q.cs g h x

theorem inv_act (g : Q.G) (x : Q.B →₀ ℝ) : grp Q g⁻¹ (grp Q g x) = x :=
  F8.Bridge.geometricRepresentation_inv_apply_apply Q.cs g x

end NormalForm

section OrbitProjection

variable {V W : Type} [LinearOrder V] [LinearOrder W]

theorem project_atom (C : Finset (Finset V)) (D : Finset (Finset W)) (g : V → V)
    (h : W → W) (f : V → W) (hg : ∀ x, f (g x) = h (f x)) (hC : IsComplex C)
    (A : Finset V) (hA : A ∈ atoms C g) (hD : A.image f ∈ D) : A.image f ∈ atoms D h := by
  classical
  obtain ⟨hAC, hne, hfix, hmin⟩ := Finset.mem_filter.mp hA
  have hga : Set.InjOn g (↑A) := Finset.card_image_iff.mp (congrArg Finset.card hfix)
  apply Finset.mem_filter.mpr
  refine ⟨hD, hne.image f, ?_, ?_⟩
  · calc
      _ = (A.image g).image f := by simp only [Finset.image_image, Function.comp_def, hg]
      _ = _ := by rw [hfix]
  · intro s _ hs hsne hst
    let R := A.filter (fun a => f a ∈ s)
    have hRA : R ⊆ A := Finset.filter_subset ..
    have hRne : R.Nonempty := by
      obtain ⟨b, hb⟩ := hsne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hs hb)
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hb⟩⟩
    have hRfix : R.image g = R := by
      apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_iff.mpr (hga.mono hRA)).ge
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_filter.mpr ⟨hfix ▸ Finset.mem_image_of_mem _ (hRA ha), ?_⟩
      rw [hg]
      exact hst ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).2
    have he := hmin R (hC.2 A hAC R hRA) hRA hRne hRfix
    apply Finset.Subset.antisymm hs
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp (show a ∈ R by rwa [he])).2

end OrbitProjection

section RootProjection

variable (Q : CoxFactor) (F : F16.Refl)

noncomputable def labelAction : (Q.B →₀ ℝ) → (Q.B →₀ ℝ) :=
  match F with
  | .S => Sphi Q.chi
  | .SR => fun a => Sphi Q.chi (Rphi Q.chi a)

@[reducible] noncomputable def rootOrder : LinearOrder (Q.B →₀ ℝ) :=
  let o : LinearOrder (Q.B →₀ ℝ) := IsWellOrder.linearOrder WellOrderingRel
  let d : DecidableEq (Q.B →₀ ℝ) := inferInstance
  { o with
    toDecidableEq := d
    compare_eq_compareOfLessAndEq := fun a b => by
      have he : o.toDecidableEq = d := Subsingleton.elim _ _
      exact he ▸ o.compare_eq_compareOfLessAndEq a b }

noncomputable def rootOrbit : Finset (Finset (AtomOf (Q.B →₀ ℝ))) :=
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  orbitC (gammaC Q.chi) (labelAction Q F)

theorem root_pieceT (u : Q.G) (v : CPFVtx Q.B) :
    (pieceT Q (some F) u 1 v).root = labelAction Q F v.root := by
  cases F <;> simp [pieceT, FxO, Fx, dact, act, Sx, SRx, Rx, labelAction]

theorem cpf_labels (s : Finset (CPFVtx Q.B)) (hs : s ∈ cpf Q.cs Q.chi) :
    s.image CPFVtx.root ∈ gammaC Q.chi := by
  classical
  obtain ⟨⟨T, w⟩, hp, rfl⟩ := Finset.mem_image.mp hs
  convert (Finset.mem_product.mp hp).1 using 1
  simp [Finset.image_image, Function.comp_def]

theorem project_face (u : Q.G) {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ piece Q (some F) u 1) :
    σ.image (labelAtom Q) ∈ rootOrbit Q F ∧
      (σ.image (labelAtom Q)).card = σ.card := by
  classical
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  obtain ⟨hσ, hU⟩ := Finset.mem_filter.mp hs
  have hface : σ.biUnion AtomOf.val ∈ cpf Q.cs Q.chi := hU
  have hatoms {A} (hA : A ∈ σ) : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
    obtain ⟨a, ha, he⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hσ hA)
    have hv : a = A.val := congrArg AtomOf.val he
    exact hv ▸ ha
  constructor
  · apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
      apply Finset.mem_map.mpr
      have h := hatoms hA
      exact ⟨_, project_atom _ _ _ _ CPFVtx.root (root_pieceT Q F u)
        (cpf_isComplex Q.cs Q.chi) A.val h (cpf_labels Q A.val (Finset.mem_filter.mp h).1), rfl⟩
    · have he : (σ.image (labelAtom Q)).biUnion AtomOf.val = (σ.biUnion AtomOf.val).image CPFVtx.root := by
        ext a
        simp [labelAtom]
        grind
      rw [he]
      exact cpf_labels Q _ hface
  · apply Finset.card_image_iff.mpr
    intro A hA B hB he
    have he' : A.val.image CPFVtx.root = B.val.image CPFVtx.root := congrArg AtomOf.val he
    have hu {A} (hA : A ∈ σ) {v} (hv : v ∈ A.val) : v ∈ σ.biUnion AtomOf.val :=
      Finset.mem_biUnion.mpr ⟨A, hA, hv⟩
    have sub {A B} (hA : A ∈ σ) (hB : B ∈ σ) (heq : A.val.image CPFVtx.root = B.val.image CPFVtx.root) :
        A.val ⊆ B.val := by
      intro v hv
      have hm := Finset.mem_image_of_mem CPFVtx.root hv
      rw [heq] at hm
      obtain ⟨v', hv', hroot⟩ := Finset.mem_image.mp hm
      exact (cpf_root_injOn Q.cs Q.chi _ hface v' (hu hB hv') v (hu hA hv) hroot) ▸ hv'
    cases A; cases B
    exact congrArg AtomOf.mk (Finset.Subset.antisymm (sub hA hB he') (sub hB hA he'.symm))

end RootProjection

section Stabilizers

variable (Q : CoxFactor)

/-- A point in the span of the given vectors with their common stabilizer. -/
theorem joint_fixer (S : Set (Q.B →₀ ℝ)) :
    ∃ y : Q.B →₀ ℝ, ∀ g : Q.G, grp Q g y = y ↔ ∀ x ∈ S, grp Q g x = x := by
  classical
  let V := Submodule.span ℝ S
  let G := {g : Q.G // ∃ x ∈ S, grp Q g x ≠ x}
  let p (g : G) : Submodule ℝ V := LinearMap.ker (((grp Q g.1) - LinearMap.id).comp V.subtype)
  have hp (g : G) : p g ≠ ⊤ := by
    obtain ⟨x, hx, hn⟩ := g.2
    let v : V := ⟨x, Submodule.subset_span hx⟩
    intro he
    have hv : v ∈ p g := he ▸ Submodule.mem_top
    exact hn (sub_eq_zero.mp (show grp Q g.1 x - x = 0 from hv))
  obtain ⟨y, hy⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (ι := G) (K := ℝ) (M := V) p hp
  refine ⟨y, fun g => ⟨?_, ?_⟩⟩
  · intro hg x hx
    by_contra h
    exact hy ⟨g, x, hx, h⟩ (show grp Q g y - y = 0 from sub_eq_zero.mpr hg)
  · intro h
    have hle : V ≤ LinearMap.ker (grp Q g - LinearMap.id) :=
      Submodule.span_le.mpr (fun x hx => sub_eq_zero.mpr (h x hx))
    exact sub_eq_zero.mp (show grp Q g y - y = 0 from hle y.2)

theorem dominant_fixer (y : Q.B →₀ ℝ) :
    ∃ (v : Q.G) (x : Q.B →₀ ℝ) (P : Finset Q.B), grp Q v x = y ∧
      (∀ t : Q.G, grp Q t x = x ↔ t ∈ parabolic Q.cs ↑P) ∧
      (∀ j ∈ P, IsNonneg (grp Q v (simpleRoot j))) := by
  classical
  let _ : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨w, hw⟩ := F8.exists_mem_closedChamber Q.cs y
  let x := grp Q w y
  let P : Finset Q.B := Finset.univ.filter (fun j => gf Q (simpleRoot j) x = 0)
  have hP : (↑P : Set Q.B) = F8.wallIndices Q.M x := by ext; simp [P, F8.wallIndices, gf, simpleRoot, F8.simpleRoot, F16.CoxeterMatrix.geometricForm, F8.CoxeterMatrix.geometricForm]
  have hfix (t : Q.G) : grp Q t x = x ↔ t ∈ parabolic Q.cs ↑P := by
    rw [hP]; exact F8.fix_iff_mem_parabolic Q.cs hw t
  let B := Finset.univ.filter (fun v : Q.G => grp Q v x = y)
  have hB : w⁻¹ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_act Q w y⟩
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image B Q.cs.length ⟨_, hB⟩
  have hvx : grp Q v x = y := (Finset.mem_filter.mp hv).2
  refine ⟨v, x, P, hvx, hfix, ?_⟩
  intro j hj
  have hs : grp Q (Q.cs.simple j) x = x := (hfix _).2 (Subgroup.subset_closure ⟨j, hj, rfl⟩)
  have mem : v * Q.cs.simple j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_act, hs, hvx]⟩
  exact F8.nonneg_of_length_lt Q.cs _ j (lt_of_le_of_ne (hmin _ mem) (Q.cs.length_mul_simple_ne v j).symm)

end Stabilizers

section RootCoordinates

variable (Q : CoxFactor)

abbrev colour9 : F9.Bicolouring Q.cs := ⟨Q.chi.colour, Q.chi.comm⟩

noncomputable def edgeWeight (i j : Q.B) := 2 * F9.cosMatrix Q.M i j

theorem edge_nonneg (i j : Q.B) : 0 ≤ edgeWeight Q i j :=
  mul_nonneg (by norm_num) (F9.Plane.cosMatrix_nonneg Q.cs i j)

theorem edge_same {i j : Q.B} (h : Q.chi.colour i = Q.chi.colour j) : edgeWeight Q i j = 0 := by
  simp [edgeWeight, F9.Plane.cosMatrix_eq_zero_of_colour_eq (colour9 Q) h]

theorem edge_symm (i j : Q.B) : edgeWeight Q i j = edgeWeight Q j i := by
  exact congrArg (2 * ·) (congrFun (congrFun (F9.Plane.cosMatrix_isSymm (M := Q.M)) j) i)

theorem prod_coordinate_form (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod c) x i =
      if Q.chi.colour i = c then x i - 2 * gf Q (simpleRoot i) x else x i := by
  classical
  change F9.CoxeterSystem.geometricRepresentation Q.cs ((colour9 Q).prod c) x i = _
  rw [F9.Bic.prod_apply', Finsupp.sub_apply, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, F9.simpleRoot, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  change x i - (if Q.chi.colour i = c then 2 * gf Q (simpleRoot i) x else 0) = _
  split_ifs <;> ring

theorem simple_form_expand (i : Q.B) (x : Q.B →₀ ℝ) :
    2 * gf Q (simpleRoot i) x = 2 * x i - ∑ j, edgeWeight Q i j * x j := by
  classical
  have hex (y : Q.B →₀ ℝ) : (∑ j : Q.B, y j • simpleRoot j) = y := by
    ext k
    simp [Finsupp.finsetSum_apply, simpleRoot, Finsupp.single_apply, mul_ite]
  conv_lhs => rw [← hex x]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  have h (j : Q.B) : 2 * (x j * gf Q (simpleRoot i) (simpleRoot j)) =
      (if j = i then 2 * x i else 0) - edgeWeight Q i j * x j := by
    by_cases hij : i = j
    · subst j
      have hd : gf Q (simpleRoot i) (simpleRoot i) = 1 := F8.Bridge.geometricForm_simpleRoot_self ..
      simp [hd, edge_same Q (i := i) rfl]
    · have hoff : gf Q (simpleRoot i) (simpleRoot j) = -F9.cosMatrix Q.M i j :=
        F9.Plane.form_simpleRoot_of_ne hij
      simp only [hoff, ite_eq_right (Ne.symm hij), zero_sub, edgeWeight]
      ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp

theorem prod_coordinate (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod c) x i = if Q.chi.colour i = c then
      -x i + ∑ j, edgeWeight Q i j * x j else x i := by
  rw [prod_coordinate_form, simple_form_expand]
  split_ifs <;> ring

noncomputable def tau (c : Bool) (x : Q.B →₀ ℝ) : Q.B →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => if Q.chi.colour i = c then
    -x i + ∑ j, edgeWeight Q i j * max (x j) 0 else x i

theorem tau_apply (c : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    tau Q c x i = if Q.chi.colour i = c then
      -x i + ∑ j, edgeWeight Q i j * max (x j) 0 else x i := rfl

theorem tau_invol (c : Bool) : Function.Involutive (tau Q c) := by
  intro x
  ext i
  by_cases hi : Q.chi.colour i = c
  · rw [tau_apply, ite_eq_left hi, tau_apply, ite_eq_left hi]
    have h (j : Q.B) : edgeWeight Q i j * max (tau Q c x j) 0 = edgeWeight Q i j * max (x j) 0 := by
      by_cases hj : Q.chi.colour j = c
      · simp [edge_same Q (hi.trans hj.symm)]
      · rw [tau_apply, ite_eq_right hj]
    simp_rw [h]
    ring
  · simp [tau_apply, hi]

theorem tau_pos (c : Bool) (x : Q.B →₀ ℝ) (hx : IsNonneg x) :
    tau Q c x = grp Q (Q.chi.prod c) x := by
  ext i
  simp [tau_apply, prod_coordinate, max_eq_left (hx _)]

theorem tau_neg_simple (c : Bool) (i : Q.B) :
    tau Q c (-simpleRoot i) = if Q.chi.colour i = c then simpleRoot i else -simpleRoot i := by
  ext j
  have hz (k : Q.B) : max ((-simpleRoot i : Q.B →₀ ℝ) k) 0 = 0 := by
    apply max_eq_right
    simp [simpleRoot, Finsupp.single_apply, apply_ite]
    split_ifs <;> norm_num
  rw [tau_apply]
  simp only [Finsupp.neg_apply] at hz
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero, Finsupp.neg_apply, neg_neg]
  by_cases hij : i = j
  · subst j
    split_ifs <;> rfl
  · split_ifs <;> simp [simpleRoot, Finsupp.single_apply, hij, Ne.symm hij]

theorem tau_simple_same (c : Bool) (i : Q.B) (hi : Q.chi.colour i = c) :
    tau Q c (simpleRoot i) = -simpleRoot i := by
  have h := tau_invol Q c (-simpleRoot i)
  rwa [tau_neg_simple, ite_eq_left hi] at h

theorem prod_positive (c : Bool) (x : Q.B →₀ ℝ) (hx : x ∈ positiveRoots Q.cs)
    (hns : ¬∃ i, Q.chi.colour i = c ∧ x = simpleRoot i) :
    grp Q (Q.chi.prod c) x ∈ positiveRoots Q.cs := by
  classical
  have hr := F8.Bridge.geometricRepresentation_mem_roots Q.cs (Q.chi.prod c) hx.1
  refine ⟨hr, ?_⟩
  rcases (F8.root_nonneg_or_nonpos Q.cs _ hr).1 with hp | hn
  · exact hp
  exfalso
  have ho (j : Q.B) (hj : Q.chi.colour j ≠ c) : x j = 0 := by
    have h := hn j
    change grp Q (Q.chi.prod c) x j ≤ 0 at h
    rw [prod_coordinate, ite_eq_right hj] at h
    exact le_antisymm h (hx.2 j)
  have hnz : ∃ i : Q.B, x i ≠ 0 := by
    by_contra! h
    exact F8.Bridge.root_ne_zero Q.cs hx.1 (Finsupp.ext fun i => h i)
  obtain ⟨i,hi⟩ := hnz
  have hc : Q.chi.colour i = c := by_contra fun h => hi (ho i h)
  have hs : ∑ j, edgeWeight Q i j * x j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : Q.chi.colour j = c
    · simp [edge_same Q (hc.trans hj.symm)]
    · simp [ho j hj]
  have hsi : grp Q (Q.cs.simple i) x i = -x i := by
    have he := F8.Bridge.geometricRepresentation_simple_apply Q.cs i x
    change grp Q (Q.cs.simple i) x = x - (2 * gf Q (simpleRoot i) x) • simpleRoot i at he
    rw [he, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, simple_form_expand, hs]
    simp [simpleRoot]
    <;> ring
  have hrs := F8.Bridge.geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hx.1
  have hn' := (F8.root_nonneg_or_nonpos Q.cs _ hrs).1.resolve_left (by
    intro h
    have hh := h i
    change 0 ≤ grp Q (Q.cs.simple i) x i at hh
    rw [hsi] at hh
    exact hi (le_antisymm (by linarith) (hx.2 i)))
  apply hns
  refine ⟨i,hc,F8.Inv.eq_simpleRoot_of_support Q.cs hx.1 hx.2 i ?_⟩
  intro j hj
  have h := hn' j
  rw [F8.Inv.simple_apply_apply_of_ne Q.cs i x hj] at h
  exact le_antisymm h (hx.2 j)

theorem tau_ap (c : Bool) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : tau Q c x ∈ aPos Q.cs := by
  rw [mem_aPos] at hx ⊢
  rcases hx with hp | ⟨i,rfl⟩
  · by_cases h : ∃ i, Q.chi.colour i = c ∧ x = simpleRoot i
    · obtain ⟨i, hi, rfl⟩ := h
      exact Or.inr ⟨i,tau_simple_same Q c i hi⟩
    · rw [tau_pos Q c x hp.2]
      exact Or.inl (prod_positive Q c x hp h)
  · rw [tau_neg_simple]
    split_ifs
    · left
      exact ⟨⟨1,i,by simp [F16.CoxeterSystem.geometricRepresentation]⟩, fun j => by
        simp [simpleRoot, Finsupp.single_apply, apply_ite]⟩
    · exact Or.inr ⟨_,rfl⟩

theorem rphi_tau {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    Rphi Q.chi x = tau Q true (tau Q false x) := by
  classical
  unfold Rphi
  split_ifs with hw hb
  · obtain ⟨i,hi,rfl⟩ := hw
    simp [tau_simple_same Q false i hi, tau_neg_simple, hi]
  · obtain ⟨i,hi,rfl⟩ := hb
    simp [tau_neg_simple, hi]
  · change grp Q (Q.chi.prod true * Q.chi.prod false) x = _
    rw [mul_act]
    rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
    · rw [tau_pos Q false x hp.2, tau_pos Q true _ (prod_positive Q false x hp hw).2]
    · have hi : Q.chi.colour i = false := by
        cases he : Q.chi.colour i with
        | false => rfl
        | true => exact (hb ⟨i,he,rfl⟩).elim
      have hp : IsNonneg (simpleRoot i : Q.B →₀ ℝ) := fun j => by
        simp [simpleRoot, Finsupp.single_apply, apply_ite]
      have hrep : grp Q (Q.chi.prod false) (simpleRoot i) = -simpleRoot i :=
        (tau_pos Q false _ hp).symm.trans (tau_simple_same Q false i hi)
      simp [tau_neg_simple, hi, tau_pos Q true _ hp, hrep]

theorem sphi_tau {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : Sphi Q.chi x = tau Q true x := by
  classical
  unfold Sphi
  split_ifs with hw hb
  · obtain ⟨i,hi,rfl⟩ := hw
    simp [tau_neg_simple, hi]
  · obtain ⟨i,hi,h | h⟩ := hb
    · subst x
      exact (tau_simple_same Q true i hi).symm
    · subst x
      simp [tau_neg_simple, hi]
  · rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
    · exact (tau_pos Q true x hp.2).symm
    · cases he : Q.chi.colour i
      · exact (hw ⟨i,he,rfl⟩).elim
      · exact (hb ⟨i,he,Or.inr rfl⟩).elim

theorem action_tau (F : F16.Refl) {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) :
    labelAction Q F x = tau Q (!(jcol F)) x := by
  cases F with
  | S => exact sphi_tau Q hx
  | SR =>
    change Sphi Q.chi (Rphi Q.chi x) = tau Q false x
    rw [rphi_tau Q hx, sphi_tau Q (tau_ap Q true (tau_ap Q false hx)), tau_invol]

noncomputable def signedDot (c : Bool) (x y : Q.B →₀ ℝ) :=
  ∑ i, if Q.chi.colour i = c then x i * y i else -(x i * y i)

theorem signedDot_comm (c : Bool) (x y : Q.B →₀ ℝ) : signedDot Q c x y = signedDot Q c y x := by
  simp only [signedDot, mul_comm]

def compatibleSign (c : Bool) (x y : Q.B →₀ ℝ) : Prop :=
  signedDot Q c x (tau Q c y) ≤ 0 ∧ signedDot Q c y (tau Q c x) ≤ 0

theorem sign_swap (c : Bool) (x y : Q.B →₀ ℝ) : compatibleSign Q c x y ↔ compatibleSign Q c y x :=
  and_comm

theorem sign_tau (c : Bool) (x y : Q.B →₀ ℝ) :
    compatibleSign Q c (tau Q c x) (tau Q c y) ↔ compatibleSign Q c x y := by
  unfold compatibleSign
  rw [tau_invol, tau_invol, signedDot_comm Q c (tau Q c x), signedDot_comm Q c (tau Q c y), and_comm]

theorem signedDot_simple (c : Bool) (i : Q.B) (y : Q.B →₀ ℝ) :
    signedDot Q c (simpleRoot i) y = if Q.chi.colour i = c then y i else -y i := by
  unfold signedDot
  rw [Finset.sum_eq_single i]
  · simp [simpleRoot]
  · intro j _ hj
    simp [simpleRoot, Finsupp.single_apply, Ne.symm hj]
  · simp

theorem signedDot_neg (c : Bool) (x y : Q.B →₀ ℝ) :
    signedDot Q c (-x) y = -signedDot Q c x y := by
  simp only [signedDot, Finsupp.neg_apply, neg_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem sign_negative (c : Bool) (i : Q.B) (y : Q.B →₀ ℝ) :
    compatibleSign Q c (-simpleRoot i) y ↔ y i ≤ 0 := by
  unfold compatibleSign
  rw [signedDot_neg, signedDot_simple, signedDot_comm Q c y, tau_neg_simple]
  by_cases hi : Q.chi.colour i = c
  · simp only [ite_eq_left hi, signedDot_simple, tau_apply]
    have h : 0 ≤ ∑ j, edgeWeight Q i j * max (y j) 0 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (edge_nonneg Q i j) (le_max_right _ _))
    constructor
    · exact And.right
    · intro hy
      exact ⟨by linarith,hy⟩
  · simp [hi, signedDot_neg, signedDot_simple, tau_apply]

noncomputable def directedWeight (c : Bool) (i j : Q.B) :=
  if Q.chi.colour i = c then edgeWeight Q i j else 0

theorem directed_transpose (c : Bool) (i j : Q.B) :
    directedWeight Q c i j = directedWeight Q (!c) j i := by
  by_cases he : Q.chi.colour i = Q.chi.colour j
  · simp [directedWeight, edge_same Q he, edge_same Q he.symm]
  · have hc : Q.chi.colour i = c ↔ Q.chi.colour j = !c := by
      cases h : Q.chi.colour i <;> cases h' : Q.chi.colour j <;> cases c <;> simp_all
    simp only [directedWeight, hc, edge_symm Q i j]

theorem dot_expand (c : Bool) (x y : Q.B →₀ ℝ) :
    signedDot Q c x (tau Q c y) =
      -(∑ i, x i * y i) + ∑ i, ∑ j, x i * directedWeight Q c i j * max (y j) 0 := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Q.chi.colour i = c
  · simp only [tau_apply, ite_eq_left hi, directedWeight, mul_add, Finset.mul_sum, mul_neg, mul_assoc]
  · simp [tau_apply, hi, directedWeight]

theorem dot_transpose (c : Bool) (x y : Q.B →₀ ℝ) (hx : IsNonneg x) (hy : IsNonneg y) :
    signedDot Q c x (tau Q c y) = signedDot Q (!c) y (tau Q (!c) x) := by
  rw [dot_expand, dot_expand, Finset.sum_comm (f := fun i j => y i * directedWeight Q (!c) i j * max (x j) 0)]
  simp_rw [max_eq_left (hx _), max_eq_left (hy _)]
  congr 1
  · simp only [mul_comm]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [directed_transpose Q c i j]
    ring

theorem sign_colour (c : Bool) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    compatibleSign Q c x y ↔ compatibleSign Q (!c) x y := by
  rcases (mem_aPos Q.cs x).1 hx with hp | ⟨i,rfl⟩
  · rcases (mem_aPos Q.cs y).1 hy with hq | ⟨j,rfl⟩
    · unfold compatibleSign
      rw [dot_transpose Q c x y hp.2 hq.2, dot_transpose Q c y x hq.2 hp.2, and_comm]
    · rw [sign_swap Q c, sign_swap Q (!c), sign_negative, sign_negative]
  · rw [sign_negative, sign_negative]

theorem sign_under_tau (c : Bool) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    compatibleSign Q true (tau Q c x) (tau Q c y) ↔ compatibleSign Q true x y := by
  cases c with
  | true => exact sign_tau Q true x y
  | false =>
    rw [sign_colour Q true (tau_ap Q false hx) (tau_ap Q false hy), sign_colour Q true hx hy]
    exact sign_tau Q false x y

theorem rotate_ap {x : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) : Rphi Q.chi x ∈ aPos Q.cs :=
  rphi_tau Q hx ▸ tau_ap Q true (tau_ap Q false hx)

theorem sign_rotate {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    compatibleSign Q true (Rphi Q.chi x) (Rphi Q.chi y) ↔ compatibleSign Q true x y := by
  rw [rphi_tau Q hx, rphi_tau Q hy, sign_under_tau Q true (tau_ap Q false hx) (tau_ap Q false hy),
    sign_under_tau Q false hx hy]

theorem rotate_facts (k : ℕ) {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs) :
    (Rphi Q.chi)^[k] x ∈ aPos Q.cs ∧ (Rphi Q.chi)^[k] y ∈ aPos Q.cs ∧
      (compatibleSign Q true ((Rphi Q.chi)^[k] x) ((Rphi Q.chi)^[k] y) ↔ compatibleSign Q true x y) := by
  induction k with
  | zero => exact ⟨hx,hy,Iff.rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨rotate_ap Q ih.1,rotate_ap Q ih.2.1,(sign_rotate Q ih.1 ih.2.1).trans ih.2.2⟩

theorem sign_of_compat {x y : Q.B →₀ ℝ} (hx : x ∈ aPos Q.cs) (hy : y ∈ aPos Q.cs)
    (h : Compat Q.chi x y) : compatibleSign Q true x y := by
  obtain ⟨k,i,hxk,hyk⟩ := h
  apply (rotate_facts Q k hx hy).2.2.mp
  rw [hxk, sign_negative, hyk]

end RootCoordinates

section OmegaFan

variable (Q : CoxFactor) (F : F16.Refl)

theorem omega_spec {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ Omega Q F) :
    IsOmFace Q F (σ.biUnion AtomOf.val) ∧
    ∀ A ∈ σ, A.val.Nonempty ∧ ∀ a ∈ A.val, atomOf Q F a = A := by
  classical
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hs
  have ht : IsOmFace Q F T := (Finset.mem_filter.mp hT).2
  have hin {a} (ha : a ∈ T) : grp Q (cK Q F) a ∈ T := ht.2.2 ▸ Finset.mem_image_of_mem _ ha
  have he : (T.image (atomOf Q F)).biUnion AtomOf.val = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hA
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact hb
      · exact Finset.mem_singleton.mp h ▸ hin hb
    · intro ha
      exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ ha,Finset.mem_insert_self ..⟩
  refine ⟨he.symm ▸ ht,?_⟩
  intro A hA
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hA
  refine ⟨⟨a,Finset.mem_insert_self ..⟩,?_⟩
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | h
  · rfl
  · exact Finset.mem_singleton.mp h ▸ atomOf_cK Q F a

theorem gamma_parts {T : Finset (Q.B →₀ ℝ)} : T ∈ gammaC Q.chi ↔
    T ⊆ aPos Q.cs ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Compat Q.chi a b := by
  simp only [gammaC,Finset.mem_filter,Finset.mem_powerset]

end OmegaFan

section RootLevels

variable (Q : CoxFactor)

abbrev colour20 : F20.Bicolouring Q.cs := ⟨Q.chi.colour,Q.chi.comm⟩

abbrev colour26 : F26.Bicolouring Q.cs := ⟨Q.chi.colour,Q.chi.comm⟩

noncomputable def aw (e : Bool) (k : ℕ) := Q.cs.wordProd (F20.awList (colour20 Q) e k)

theorem aw_left (e : Bool) (k : ℕ) : aw Q e (k+1) = Q.chi.prod e * aw Q (!e) k := by
  change Q.cs.wordProd (F20.classList (colour20 Q) e ++ F20.awList (colour20 Q) (!e) k) = _
  rw [CoxeterSystem.wordProd_append,F20.Glue.wordProd_classList]
  rfl

theorem aw_nonneg (e : Bool) (k : ℕ) (hk : k < Q.chi.order) (i : Q.B)
    (hi : (if k % 2 = 0 then e else !e) = Q.chi.colour i) :
    IsNonneg (grp Q (aw Q e k) (simpleRoot i)) := by
  apply F20.PathApi.prefix_nonneg_aux Q.cs (colour20 Q) _ i e k hk hi
  intro b
  have he (k : ℕ) (e : Bool) : F20.awList (colour20 Q) e k = F26.awList (colour26 Q) e k := by
    induction k generalizing e with
    | zero => rfl
    | succ k ih =>
      change F20.classList (colour20 Q) e ++ F20.awList (colour20 Q) (!e) k =
        F26.classList (colour26 Q) e ++ F26.awList (colour26 Q) (!e) k
      rw [ih]
      rfl
  rw [he]
  exact F26.hred Q.cs Q.irr (colour26 Q) b

end RootLevels

section SheetAction

open Classical

variable (Q : CoxFactor) (F : F16.Refl)

theorem pair_is_atom {V : Type} [LinearOrder V] (K : Finset (Finset V)) (f : V → V) (a b : V)
    (hf : {a,b} ∈ K) (ha : f a = b) (hb : f b = a) : {a,b} ∈ atoms K f := by
  classical
  apply F16.OrbitApi.mem_atoms_iff.mpr
  refine ⟨hf,⟨a,Finset.mem_insert_self ..⟩,by simp [ha,hb,Finset.pair_comm],?_⟩
  intro t _ hsub hn he
  apply Finset.Subset.antisymm hsub
  have hcl {x} (hx : x ∈ t) : f x ∈ t := he ▸ Finset.mem_image_of_mem _ hx
  obtain ⟨x,hx⟩ := hn
  have hboth : a ∈ t ∧ b ∈ t := by
    rcases Finset.mem_insert.mp (hsub hx) with h | h
    · subst x
      exact ⟨hx,ha ▸ hcl hx⟩
    · have h' := Finset.mem_singleton.mp h
      subst x
      exact ⟨hb ▸ hcl hx,hx⟩
  exact Finset.insert_subset hboth.1 (Finset.singleton_subset_iff.mpr hboth.2)

end SheetAction

section SheetLabelsFinal

open Classical

variable (Q : CoxFactor) (F : F16.Refl)

theorem orbit_pair_spec {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ rootOrbit Q F) :
    σ.biUnion AtomOf.val ∈ gammaC Q.chi ∧ ∀ A ∈ σ, A.val.Nonempty ∧
      ∀ r ∈ A.val, A.val = {r,labelAction Q F r} := by
  classical
  let _ : LinearOrder (Q.B →₀ ℝ) := rootOrder Q
  obtain ⟨hsub,hT⟩ := F16.OrbitApi.mem_orbitC_iff.mp hs
  refine ⟨hT,?_⟩
  intro A hA
  obtain ⟨s,hm,he⟩ := Finset.mem_map.mp (hsub hA)
  have ha : A.val ∈ atoms (gammaC Q.chi) (labelAction Q F) := (congrArg AtomOf.val he : s = A.val) ▸ hm
  obtain ⟨hf,hn,hfix,hmin⟩ := F16.OrbitApi.mem_atoms_iff.mp ha
  refine ⟨hn,?_⟩
  intro r hr
  let D := labelAction Q F
  have hD : D r ∈ A.val := F16.OrbitApi.mem_of_image_eq hfix hr
  have hap := (gamma_parts Q).1 hf |>.1 hr
  have hDa : D r ∈ aPos Q.cs := ((gamma_parts Q).1 hf).1 hD
  have hi : D (D r) = r := by
    change labelAction Q F (D r) = r
    rw [action_tau Q F hDa]
    change tau Q _ (labelAction Q F r) = _
    rw [action_tau Q F hap,tau_invol]
  have hle : {r,D r} ⊆ A.val := Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hD)
  exact (hmin _ ((gammaC_isComplex Q.cs Q.chi).2 A.val hf _ hle) hle ⟨r,Finset.mem_insert_self ..⟩ (by
    change Finset.image D {r,D r} = _
    simp [hi,Finset.pair_comm])).symm

theorem pos_of_orbit_no_N {σ : Finset (AtomOf (Q.B →₀ ℝ))} (hs : σ ∈ rootOrbit Q F)
    (hn : ∀ A ∈ σ, ∀ r ∈ A.val, ∀ j, InJ Q F j → r ≠ -simpleRoot j) :
    σ ∈ Omega Q F := by
  classical
  let T := σ.biUnion AtomOf.val
  obtain ⟨hΓ,hpair⟩ := orbit_pair_spec Q F hs
  obtain ⟨hap,hcompat⟩ := (gamma_parts Q).1 hΓ
  have hcj (j : Q.B) : ¬InJ Q F j → Q.chi.colour j = !(jcol F) := by
    intro h
    have hh : Q.chi.colour j ≠ jcol F := by cases F <;> exact h
    exact (show ∀ {a b : Bool}, a ≠ b → a = !b by decide) hh
  have closed (r) (hr : r ∈ T) : labelAction Q F r ∈ T := by
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hr
    apply Finset.mem_biUnion.mpr
    refine ⟨A,hA,?_⟩
    rw [(hpair A hA).2 r ha]
    simp
  have hp (r) (hr : r ∈ T) : r ∈ positiveRoots Q.cs := by
    rcases (mem_aPos Q.cs r).1 (hap hr) with h | ⟨j,hj⟩
    · exact h
    subst r
    obtain ⟨A,hA,ha⟩ := Finset.mem_biUnion.mp hr
    have hnj : ¬InJ Q F j := fun hh => hn A hA _ ha j hh rfl
    have h := closed _ hr
    rw [action_tau Q F (hap hr),tau_neg_simple,ite_eq_left (hcj j hnj)] at h
    have hne : (-simpleRoot j : Q.B →₀ ℝ) ≠ simpleRoot j := by
      intro he
      have he' := congrArg (fun r : Q.B →₀ ℝ => r j) he
      norm_num [simpleRoot] at he'
    have hc := sign_of_compat Q (hap hr) (hap h) (hcompat _ hr _ h hne)
    rw [sign_negative] at hc
    norm_num [simpleRoot] at hc
  have hD (r) (hr : r ∈ T) : labelAction Q F r = grp Q (cK Q F) r :=
    (action_tau Q F (hap hr)).trans (tau_pos Q _ _ (hp r hr).2)
  have hB (r) (hr : r ∈ T) (j : Q.B) (hj : ¬InJ Q F j) : r ≠ simpleRoot j := by
    rintro rfl
    have h := closed _ hr
    rw [action_tau Q F (hap hr),tau_simple_same Q _ j (hcj j hj)] at h
    have hh := (hp _ h).2 j
    norm_num [simpleRoot] at hh
  have heq : T.image (grp Q (cK Q F)) = T := by
    have hcl (r) (hr : r ∈ T) := hD r hr ▸ closed r hr
    ext r
    constructor
    · intro hr
      obtain ⟨s,h,rfl⟩ := Finset.mem_image.mp hr
      exact hcl s h
    · exact fun h => Finset.mem_image.mpr ⟨_,hcl r h,cK_involutive Q F _⟩
  refine Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hΓ,hΓ,fun r hr => ⟨hp r hr,hB r hr⟩,heq⟩,?_⟩
  have he (A) (hA : A ∈ σ) (r) (hr : r ∈ A.val) : atomOf Q F r = A := by
    have hh := (hpair A hA).2 r hr
    rw [hD r (Finset.mem_biUnion.mpr ⟨A,hA,hr⟩)] at hh
    exact congrArg AtomOf.mk hh.symm
  ext A
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨B,hB,hr⟩ := Finset.mem_biUnion.mp hr
    rwa [he B hB r hr]
  · intro h
    obtain ⟨r,hr⟩ := (hpair A h).1
    exact Finset.mem_image.mpr ⟨r,Finset.mem_biUnion.mpr ⟨A,h,hr⟩,he A h r hr⟩

set_option maxHeartbeats 1000000 in
theorem sheet_in_omega (u : Q.G) (L : Finset Q.B) (b w : Q.G) (hw : w*b⁻¹ ∈ parabolic Q.cs ↑L)
    (hn : Ablk Q F u 1 L b = ∅) :
    labels Q (sheet Q F u w) ⊆ Omega Q F := by
  classical
  intro σ hs
  obtain ⟨s,hSheet,heqσ⟩ := Finset.mem_image.mp hs
  subst σ
  change s ∈ sheet Q F u w at hSheet
  have hpiece : s ∈ piece Q (some F) u 1 := (Finset.mem_filter.mp hSheet).1
  have hsh : InSheet Q w s := (Finset.mem_filter.mp hSheet).2
  have hwb : w*b⁻¹*b = w := by group
  have hblk : s ∈ Ublk Q F u 1 L b := Finset.mem_filter.mpr ⟨hpiece,w*b⁻¹,hw,hwb.symm ▸ hsh⟩
  have hp : s.image (labelAtom Q) ∈ rootOrbit Q F := (project_face Q F u hpiece).1
  apply pos_of_orbit_no_N Q F hp
  intro B hB r hr j hj he
  obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨_,hpair⟩ := orbit_pair_spec Q F hp
  have hb := Finset.mem_image_of_mem (labelAtom Q) hA
  have hneg : labelAction Q F r = r := by
    subst r
    rw [action_tau Q F ((mem_aPos Q.cs _).2 (Or.inr ⟨j,rfl⟩)),tau_neg_simple,ite_eq_right]
    have hc := j_colour Q F ⟨j,hj⟩
    change Q.chi.colour j = jcol F at hc
    rw [hc]
    cases jcol F <;> decide
  have heq := (hpair _ hb).2 r hr
  rw [hneg,Finset.pair_eq_singleton] at heq
  have hN : IsNAtom Q F A := by
    obtain ⟨v,hv,_⟩ := Finset.mem_image.mp hr
    refine ⟨⟨v,hv⟩,?_⟩
    intro y hy
    have hr' : y.root ∈ (labelAtom Q A).val := Finset.mem_image_of_mem _ hy
    rw [heq,Finset.mem_singleton] at hr'
    exact ⟨j,hj,hr'.trans he⟩
  have hmem : A ∈ Ablk Q F u 1 L b := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s,hblk,hA⟩,hN⟩
  exact Finset.notMem_empty A (hn ▸ hmem)

end SheetLabelsFinal

end U06oAux

end HXU06

namespace HXRF.T6TWAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (δ : Equiv.Perm Q.B) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M

local instance boolPairOrder : LinearOrder (Bool × Bool) :=
  LinearOrder.lift' (fun x : Bool × Bool => (toLex x : Bool ×ₗ Bool)) toLex.injective

local instance boolTripleOrder : LinearOrder (Bool × (Bool × Bool)) :=
  LinearOrder.lift' (fun x : Bool × (Bool × Bool) => (toLex x : Bool ×ₗ (Bool × Bool))) toLex.injective

/-- An N-free block on an irreducible component fixed by the diagram involution. -/
structure StableBlock (F : F16.Refl) (n : ℕ) where
  C : CoxFactor
  v : C.G
  d : Equiv.Perm C.B
  J : Finset C.B
  t : C.G → ℕ
  a : C.G
  z : C.G
  rank_le : Fintype.card C.B ≤ n
  colour : IsColDiag C d
  involution : d * d = 1
  normal : IsNF C J v d
  order : IsBlockOrder C J t
  minimum : IsBlockMin C J a z
  nfree : Ablk C F v d J a = ∅

/-- The two possible component-orbit blocks in the link. -/
inductive OrbitBlock (F : F16.Refl) (n : ℕ) where
  | stable (B : StableBlock F n)
  | swapped (inJ : Bool) (t : Bool × Bool → ℕ) (s : Bool × Bool)
      (first : (¬ ∃ s', t s' < t s) → s.1 = s.2)
  | swappedEmpty

variable {F' : F16.Refl} {n : ℕ}

def orbitVertex : OrbitBlock F' n → Type
  | .stable B => AtomOf (CPFVtx B.C.B)
  | .swapped .. => Bool × Bool
  | .swappedEmpty => Bool × Bool

noncomputable instance orbitVertexOrder (B : OrbitBlock F' n) : LinearOrder (orbitVertex B) := by
  cases B <;> dsimp only [orbitVertex] <;> infer_instance

/-- For integral Cartan entries the coroot-integral weights keep every
simple-root coordinate modulo the root lattice under the Weyl group action. -/
theorem integral_weight_translate
    (hC : ∀ i k, ∃ a : ℤ, 2 * form Q (simpleRoot i) (simpleRoot k) = (a : ℝ))
    (x : Q.B →₀ ℝ) (hx : ∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) x = (a : ℝ)) (w : Q.G) :
    (∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) (grp Q w x) = (a : ℝ)) ∧
      ∀ i, ∃ a : ℤ, (grp Q w x) i = x i + (a : ℝ) := by
  induction w using CoxeterSystem.simple_induction_left Q.cs with
  | one =>
    rw [U03Aux.grp_one]
    exact ⟨hx,fun i => ⟨0,by simp⟩⟩
  | mul_simple_left w k ih =>
    obtain ⟨a,ha⟩ := ih.1 k
    rw [U03Aux.grp_mul]
    change (∀ i, ∃ a : ℤ, 2 * form Q (simpleRoot i) (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple k) _) = _) ∧ _
    have hs : grp Q (Q.cs.simple k) (grp Q w x) = grp Q w x - (a : ℝ) • simpleRoot k := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple k) _ = _
      rw [F16.Glue.geometricRepresentation_simple_apply]
      exact congrArg (fun c : ℝ => grp Q w x - c • simpleRoot k) ha
    constructor
    · intro i
      obtain ⟨b,hb⟩ := ih.1 i
      obtain ⟨d,hd⟩ := hC i k
      refine ⟨b-a*d,?_⟩
      change 2 * form Q (simpleRoot i) (grp Q (Q.cs.simple k) _) = _
      rw [hs]; unfold form at hb hd ⊢
      rw [map_sub,map_smul,smul_eq_mul,Int.cast_sub,Int.cast_mul]
      nlinarith [congrArg (fun v : ℝ => (a:ℝ)*v) hd]
    · intro i
      obtain ⟨b,hb⟩ := ih.2 i
      rw [hs,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul]
      by_cases hi : i = k
      · subst i; exact ⟨b-a,by simp [hb,simpleRoot,Finsupp.single_apply]; ring⟩
      · exact ⟨b,by simp [hi,Ne.symm hi,hb,simpleRoot,Finsupp.single_apply]⟩

end HXRF.T6TWAux

namespace LD1Aux

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Weights

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

theorem gram_symm (x y : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M x y = F16.CoxeterMatrix.geometricForm M y x := by
  exact F16.Glue.geometricForm_comm x y

theorem gram_diag (i : B) :
    F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (F16.simpleRoot i) = 1 := by
  simp [F16.CoxeterMatrix.geometricForm, F16.simpleRoot]

include cs in
open Classical in
theorem weight_spec (i j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWM.fundW M i) =
      if j = i then 1 else 0 := by
  have spec : ∃ x : B →₀ ℝ, ∀ k : B, TWM.corootPair M x k = if k = i then 1 else 0 := by
    obtain ⟨ω, hω⟩ := F24.Glue.exists_isFundamentalWeights cs
    refine ⟨(2 : ℝ)⁻¹ • ω i, fun k => ?_⟩
    unfold TWM.corootPair
    rw [gram_diag, div_one, gram_symm]
    have hk : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot k) (ω i) =
        if k = i then 1 else 0 := hω i k
    simp [hk]
  have hj := Classical.epsilon_spec spec j
  change TWM.corootPair M (TWM.fundW M i) j = _ at hj
  rw [TWM.corootPair, gram_diag, div_one, gram_symm] at hj
  exact hj

theorem simple_action (i : B) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x =
      x - (2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x) • F16.simpleRoot i := by
  unfold F16.CoxeterSystem.geometricRepresentation
  rw [cs.lift_apply_simple]
  simp [F16.CoxeterMatrix.geometricReflection, F16.simpleRoot, two_mul]

theorem lam_pair (x : B →₀ ℝ) (j : B) :
    2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot j) (TWU.lamV χ x) =
      x j * TWU.epsCol χ j := by
  classical
  rw [TWU.lamV, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  calc
    _ = ∑ i : B, (x i * TWU.epsCol χ i) * (2 * F16.CoxeterMatrix.geometricForm M
          (F16.simpleRoot j) (TWM.fundW M i)) := Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simp [weight_spec cs]

theorem parabolic_outside {L : Finset B} {z : W} (hz : z ∈ F16.parabolic cs ↑L) (h : B)
    (hh : h ∉ L) (x : B →₀ ℝ) : (F16.CoxeterSystem.geometricRepresentation cs z x) h = x h := by
  classical
  revert x
  induction hz using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, hi, rfl⟩ := hu
    intro x
    have hne : i ≠ h := fun e => hh (e ▸ hi)
    simp [simple_action, F16.simpleRoot, Finsupp.single_apply, hne, Ne.symm hne]
  | one => simp
  | mul u w _ _ hu hw =>
    intro x
    simpa [map_mul, Module.End.mul_apply] using (hu _).trans (hw x)
  | inv u _ hu =>
    intro x
    have hh' := hu (F16.CoxeterSystem.geometricRepresentation cs u⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hh'
    exact hh'.symm

theorem prod_mem (A : Finset B) (hc : (A : Set B).Pairwise (Function.onFun Commute cs.simple)) :
    A.noncommProd cs.simple hc ∈ F16.parabolic cs ↑A :=
  Finset.noncommProd_induction A _ hc _ (fun _ _ => Subgroup.mul_mem _) (Subgroup.one_mem _)
    fun i hi => Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem colour_action_coord (b : Bool) (x : B →₀ ℝ) (i : B) :
    (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x) i =
      x i - (if χ.colour i = b then
        2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x else 0) := by
  classical
  let A := Finset.univ.filter fun k => χ.colour k = b
  have hc : (A : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro j hj k hk _
    exact χ.comm j k ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hk).2.symm)
  change (F16.CoxeterSystem.geometricRepresentation cs (A.noncommProd cs.simple hc) x) i = _
  by_cases hi : χ.colour i = b
  · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hc' : (↑(A.erase i) : Set B).Pairwise (Function.onFun Commute cs.simple) :=
      hc.mono (Finset.erase_subset i A)
    rw [← A.noncommProd_erase_mul hiA cs.simple hc hc', map_mul, Module.End.mul_apply]
    trans (F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) x) i
    · exact parabolic_outside cs (prod_mem cs (A.erase i) hc') i (Finset.notMem_erase i A) _
    · simp [simple_action, F16.simpleRoot, hi]
  · rw [if_neg hi, sub_zero]
    exact parabolic_outside cs (prod_mem cs A hc) i (by simpa [A] using hi) x

include cs in
theorem gram_ext {x y : B →₀ ℝ}
    (h : ∀ i, F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) x =
      F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) y) : x = y := by
  apply sub_eq_zero.mp
  have hz (i : B) : F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (x-y) = 0 := by simp [h]
  have hall (z : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M z (x-y) = 0 := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single i t =>
      have he : Finsupp.single i t = t • F16.simpleRoot i := by simp [F16.simpleRoot]
      rw [he]; simp [hz]
  ext j
  have coords (z : B →₀ ℝ) :
      2 * F16.CoxeterMatrix.geometricForm M z (TWM.fundW M j) = z j := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simpa [mul_add, ha, hb]
    | single i t =>
      have he : Finsupp.single i t = t • F16.simpleRoot i := by simp [F16.simpleRoot]
      rw [he]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Finsupp.smul_apply]
      rw [mul_left_comm, weight_spec cs]
      by_cases hij : i = j <;> simp [F16.simpleRoot, hij, Ne.symm, *]
  have hc := coords (x-y)
  rw [gram_symm, hall, mul_zero] at hc
  simpa using hc.symm

theorem colour_sq (b : Bool) : χ.prod b * χ.prod b = 1 :=
  F39.SxSign.prod_mul_self cs χ b

theorem colour_twice (b : Bool) (x : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, colour_sq, map_one]
  rfl

theorem lam_eq_cw_xv (a : B →₀ ℝ) :
    TWU.lamV χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ a) := by
  apply gram_ext cs
  intro k
  have hl := lam_pair cs χ a k
  cases hk : χ.colour k with
  | true =>
    have h := congrArg (fun t : B →₀ ℝ => t k) (F39.SxSign.xv_spec cs χ a)
    simp only [Finsupp.sub_apply, map_mul, Module.End.mul_apply] at h
    rw [colour_action_coord, if_pos hk, F39.SxSign.cw_xv_black cs χ a k hk] at h
    simp [TWU.epsCol, hk] at hl
    linarith
  | false =>
    have h := congrArg (fun t : B →₀ ℝ => t k) (colour_twice cs χ false (F16.xv χ a))
    change (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false)
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (F16.xv χ a))) k = _ at h
    rw [colour_action_coord, if_pos hk, F39.SxSign.cw_xv_white cs χ a k hk] at h
    simp [TWU.epsCol, hk] at hl
    linarith

theorem xv_unique (a x : B →₀ ℝ)
    (hx : x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) x = a) :
    x = F16.xv χ a := by
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := LinearMap.id - ρ (χ.prod true * χ.prod false)
  have surj : Function.Surjective f := fun y => ⟨F16.xv χ y, F39.SxSign.xv_spec cs χ y⟩
  exact (LinearMap.injective_iff_surjective.mpr surj) (hx.trans (F39.SxSign.xv_spec cs χ a).symm)

theorem lam_colour (b : Bool) (a : B →₀ ℝ) :
    TWU.lamV χ (F16.CoxeterSystem.geometricRepresentation cs (χ.prod (!b)) a) =
      -F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (TWU.lamV χ a) := by
  let act := F16.CoxeterSystem.geometricRepresentation cs
  let x := F16.xv χ a
  have hx : a = x - act (χ.prod true) (act (χ.prod false) x) := by
    simpa [x, act, Module.End.mul_apply] using (F39.SxSign.xv_spec cs χ a).symm
  rw [lam_eq_cw_xv, lam_eq_cw_xv]
  cases b with
  | false =>
    have h : -act (χ.prod false) x = F16.xv χ (act (χ.prod true) a) := by
      apply xv_unique cs χ
      rw [hx]
      simp [act, Module.End.mul_apply, colour_twice, sub_eq_add_neg, add_comm]
    change act (χ.prod false) (F16.xv χ (act (χ.prod true) a)) = _
    rw [← h, map_neg]
  | true =>
    have h : -act (χ.prod false) (act (χ.prod true) (act (χ.prod false) x)) =
        F16.xv χ (act (χ.prod false) a) := by
      apply xv_unique cs χ
      rw [hx]
      simp [act, Module.End.mul_apply, colour_twice, sub_eq_add_neg, add_comm]
    change act (χ.prod false) (F16.xv χ (act (χ.prod false) a)) = _
    rw [← h, map_neg]
    simp [act, colour_twice, x]

end Weights

section Levels

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

noncomputable abbrev cox := χ.prod true * χ.prod false

end Levels

end LD1Aux

namespace LD2Aux

theorem DIMLE {V : Type} [LinearOrder V] (X : Finset (Finset V)) (n : ℕ)
    (h : ∀ s ∈ X, s.card ≤ n) : F1.dim X ≤ (n : ℤ) - 1 := by
  have hsup : X.sup Finset.card ≤ n := Finset.sup_le h
  unfold F1.dim
  omega

end LD2Aux

namespace HXRF.LD3AAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U09b2Aux

open F16.Glue

variable (Q : CoxFactor)

theorem pair_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  geometricForm_comm _ _

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

theorem pair_ext {x y : Q.B →₀ ℝ} (h : ∀ i, bf Q x (simpleRoot i) = bf Q y (simpleRoot i)) : x = y := by
  have e : F16.CoxeterMatrix.geometricForm Q.M x = F16.CoxeterMatrix.geometricForm Q.M y :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext h
  by_contra hn
  have hp := geometricForm_pos Q.cs (x - y) (sub_ne_zero.mpr hn)
  rw [show F16.CoxeterMatrix.geometricForm Q.M (x - y) = 0 by rw [map_sub, e, sub_self]] at hp
  exact lt_irrefl 0 hp

theorem omega_exists (m : Q.B) : ∃ x, IsOmega Q m x := by
  refine ⟨((if Q.chi.colour m = true then 2 else -2 : ℝ)) • lam Q (simpleRoot m), ?_⟩
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ * bf Q _ _ = _
  rw [lam_pair]
  by_cases hi : i = m
  · subst i; cases hc : Q.chi.colour m <;> simp [hc, simpleRoot] <;> norm_num
  · simp [simpleRoot, Finsupp.single_apply, hi, Ne.symm hi]

theorem omega_pair (i : Q.B) (x : Q.B →₀ ℝ) : bf Q x (omegaV Q i) = x i := by
  rw [pair_comm]
  have e : F16.CoxeterMatrix.geometricForm Q.M (omegaV Q i) = Finsupp.lapply (R := ℝ) i := by
    apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
    intro j
    change bf Q (omegaV Q i) (simpleRoot j) = (simpleRoot j : Q.B →₀ ℝ) i
    rw [omegaV_spec Q i (omega_exists Q i) j]
    simp [simpleRoot, Finsupp.single_apply]
  exact LinearMap.congr_fun e x

theorem simple_fix (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ bf Q x (simpleRoot i) = 0 := by
  rw [grp, geometricRepresentation_simple_apply, ← geometricForm_comm x (simpleRoot i)]
  simp [bf, simpleRoot_ne_zero, sub_eq_self]

theorem expand_pair (x y : Q.B →₀ ℝ) :
    bf Q x y = ∑ i, y i * bf Q x (simpleRoot i) := by
  have e : ∑ i, (y i) • (simpleRoot i : Q.B →₀ ℝ) = y := by
    exact (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr y
  conv_lhs => rw [← e]
  simp [bf, map_sum, smul_eq_mul]

theorem sign_root {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) :
    (∀ i, 0 ≤ γ i) ∨ (∀ i, γ i ≤ 0) := by
  obtain ⟨w,i,rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · left; apply nonneg_of_length_lt Q.cs w i; omega
  · right
    have hp := nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by
      rw [mul_assoc,Q.cs.simple_mul_simple_self,mul_one]; omega)
    rw [geometricRepresentation_mul_simple_simpleRoot] at hp
    intro j; simpa using hp j

theorem crossing (i : Q.B) {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) (hp : ∀ j, 0 ≤ γ j)
    (hn : ∀ j, grp Q (Q.cs.simple i) γ j ≤ 0) : γ = simpleRoot i := by
  have he : γ = γ i • simpleRoot i := by
    ext j; by_cases hij : i = j
    · subst j; simp [simpleRoot,Finsupp.smul_apply]
    · have h := hn j
      simp [grp,geometricRepresentation_simple_apply,simpleRoot,Finsupp.single_apply,hij,Finsupp.smul_apply] at h ⊢
      exact le_antisymm h (hp j)
  have norm : bf Q γ γ = 1 := by
    obtain ⟨w,k,hk⟩ := hr
    rw [← hk]; exact geometricForm_root_self Q.cs w k
  conv at norm => lhs; rw [he]
  have hn' : γ i * (γ i) = 1 := by
    simpa [bf,smul_eq_mul,geometricForm_simpleRoot_self] using norm
  have h := hp i
  have h1 : γ i = 1 := by nlinarith
  conv_lhs => rw [he,h1,one_smul]

theorem own_colour_neg (i : Q.B) : grp Q (Q.chi.prod (Q.chi.colour i)) (simpleRoot i) = -simpleRoot i := by
  ext j
  rw [colour_act]
  by_cases hj : i = j
  · subst j; simp [bf, geometricForm_simpleRoot_self,simpleRoot_apply_self] <;> norm_num
  · by_cases hc : Q.chi.colour j = Q.chi.colour i
    · rw [if_pos hc, show bf Q (simpleRoot i) (simpleRoot j) = 0 from geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hj hc.symm]
      simp [simpleRoot,hj]
    · simp [hc, simpleRoot,Finsupp.single_apply,hj]

def stepColour (n : ℕ) : Bool := decide (n % 2 = 1)

theorem colour_step (n : ℕ) : stepColour (n+1) = !(stepColour n) := by
  unfold stepColour
  by_cases h : n % 2 = 1
  · simp [h,show (n+1)%2 ≠ 1 by omega]
  · simp [h,show (n+1)%2 = 1 by omega]

structure Sweep (Q : CoxFactor) where
  v : ℕ → Q.B →₀ ℝ
  initial : ∀ i, 0 < bf Q (v 0) (simpleRoot i)
  advance : ∀ n, n < Q.chi.order → v (n+1) = grp Q (Q.chi.prod (stepColour n)) (v n)
  active : ∀ n, n < Q.chi.order → ∀ i, Q.chi.colour i = stepColour n → 0 < bf Q (v n) (simpleRoot i)
  last : v Q.chi.order = -v 0

theorem colour_off (d : Bool) (i : Q.B) (h : ∀ j, Q.chi.colour j ≠ d) :
    grp Q (Q.chi.prod d) (simpleRoot i) = simpleRoot i := by
  ext j; simp [colour_act,h]

theorem rank_one_sweep (i : Q.B) (hi : ∀ j : Q.B, j = i) (hh : Q.chi.order = 2) :
    Nonempty (Sweep Q) := by
  let x : Q.B →₀ ℝ := simpleRoot i
  let v (n : ℕ) := if n = 0 then x else if n = 1 then grp Q (Q.chi.prod false) x else -x
  have same : ∀ d j, Q.chi.colour i ≠ d → Q.chi.colour j ≠ d := fun d j e => hi j ▸ e
  have flip : grp Q (Q.chi.prod (Q.chi.colour i)) x = -x := own_colour_neg Q i
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · intro j; rw [hi j]; simp [v,x,bf,geometricForm_simpleRoot_self]
  · intro n hn
    rw [hh] at hn
    interval_cases n
    · simp [v,stepColour]
    · change -x = grp Q (Q.chi.prod true) (grp Q (Q.chi.prod false) x)
      cases hc : Q.chi.colour i with
      | false =>
        have he : grp Q (Q.chi.prod true) x = x := colour_off Q true i (fun j => same true j (by simp [hc]))
        rw [hc] at flip; rw [flip,map_neg,he]
      | true =>
        have he : grp Q (Q.chi.prod false) x = x := colour_off Q false i (fun j => same false j (by simp [hc]))
        rw [he,← hc,flip]
  · intro n hn j hj
    rw [hh] at hn
    rw [hi j] at hj ⊢
    interval_cases n
    · simp [v,x,bf,geometricForm_simpleRoot_self]
    · have hc : Q.chi.colour i = true := hj
      have he : grp Q (Q.chi.prod false) x = x := colour_off Q false i (fun j => same false j (by simp [hc]))
      simp [v,he,x,bf,geometricForm_simpleRoot_self]
  · simp [v,hh]

theorem plane_sweep (a b : Q.B →₀ ℝ) {p : ℕ} (hp : 2 ≤ p) (hh : Q.chi.order = p)
    (hP : F9.IsPlane Q.cs (F16.Glue.toF9 Q.chi) a b (Real.cos (Real.pi / p))) :
    Nonempty (Sweep Q) := by
  let θ := Real.pi / (p : ℝ)
  let μ := Real.cos θ
  have hpp : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hθ : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hscale : (p:ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
  have hθπ : θ < Real.pi := by nlinarith [mul_lt_mul_of_pos_right hpp hθ]
  let A (n : ℕ) := ((n:ℝ)+1/2)*θ
  let D (n : ℕ) := Real.cos (A n)
  let U (n : ℕ) := Real.cos (A n - θ)
  let v (n : ℕ) := if stepColour n then U n • a + D n • b else D n • a + U n • b
  have hc0 : 0 < Real.cos (θ/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hzero : v 0 = Real.cos (θ/2) • (a+b) := by
    have hA0 : A 0 = θ / 2 := by simp [A]; ring
    change D 0 • a + U 0 • b = _
    rw [show D 0 = Real.cos (θ/2) from congrArg Real.cos hA0,show U 0 = Real.cos (θ/2) by
      dsimp [U]; rw [hA0,show θ/2-θ = -(θ/2) by ring,Real.cos_neg],smul_add]
  have chamber : ∀ i, 0 < bf Q (a+b) (simpleRoot i) := fun i =>
    (pair_comm Q (simpleRoot i) (a+b)) ▸ (F9.Word.add_mem_openChamber Q.cs (toF9 Q.chi) hP i)
  have hA (n : ℕ) : A (n+1) = A n + θ := by simp [A]; ring
  have hU (n : ℕ) : U (n+1) = D n := by simp [U,D,hA]
  have hD (n : ℕ) : D (n+1) = 2*μ*D n - U n := by
    simp [D,U,hA,μ,Real.cos_add,Real.cos_sub]; ring
  have activeCoeff (n : ℕ) (hn : n < p) : 0 < U n - μ * D n := by
    have hn' : (n:ℝ)+1 ≤ p := by exact_mod_cast hn
    have hAng : A n < Real.pi := by dsimp [A]; nlinarith [mul_le_mul_of_nonneg_right hn' hθ.le]
    have pos : 0 < A n := by dsimp [A]; positivity
    simp [U,D,μ,Real.cos_sub]
    linarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi pos hAng) (Real.sin_pos_of_pos_of_lt_pi hθ hθπ)]
  have hwa : grp Q (Q.chi.prod false) a = a+(2*μ) • b := hP.white_a
  have hwb : grp Q (Q.chi.prod false) b = -b := hP.white_b
  have hba : grp Q (Q.chi.prod true) a = -a := hP.black_a
  have hbb : grp Q (Q.chi.prod true) b = b+(2*μ) • a := hP.black_b
  refine ⟨⟨v,?_,?_,?_,?_⟩⟩
  · intro i; rw [hzero]; simpa [bf,smul_eq_mul,mul_add] using mul_pos hc0 (chamber i)
  · intro n _
    cases h : stepColour n <;> simp only [v,colour_step,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,hD,hU,map_add,map_smul,hwa,hwb,hba,hbb] <;> module
  · intro n hn i hi
    have hneg : grp Q (Q.chi.prod (stepColour n)) (simpleRoot i) = -simpleRoot i := by
      rw [← hi]; exact own_colour_neg Q i
    have ch := chamber i
    change 0 < F16.CoxeterMatrix.geometricForm Q.M (a+b) (simpleRoot i) at ch
    simp only [map_add, LinearMap.add_apply] at ch
    have delta := activeCoeff n (hh ▸ hn)
    have hm : μ < 1 := hP.mu_lt_one
    cases h : stepColour n with
    | false =>
      have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod false) a (simpleRoot i)
      change bf Q (grp Q _ a) (grp Q _ _) = bf Q a _ at inv
      rw [h] at hneg
      rw [hwa,hneg] at inv
      simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv
      have e : bf Q a (simpleRoot i) = - μ * bf Q b (simpleRoot i) := by unfold bf; linarith
      have hpos : 0 < bf Q b (simpleRoot i) := by
        change 0 < bf Q a _ + bf Q b _ at ch; rw [e] at ch
        by_contra! hbad; nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) hbad]
      simp only [v,h,Bool.false_eq_true,ite_false,bf,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      change 0 < D n * bf Q a _ + U n * bf Q b _
      rw [e]; nlinarith [mul_pos delta hpos]
    | true =>
      have inv := geometricForm_geometricRepresentation Q.cs (Q.chi.prod true) b (simpleRoot i)
      change bf Q (grp Q _ b) (grp Q _ _) = bf Q b _ at inv
      rw [h] at hneg
      rw [hbb,hneg] at inv
      simp only [bf,map_neg,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at inv
      have e : bf Q b (simpleRoot i) = - μ * bf Q a (simpleRoot i) := by unfold bf; linarith
      have hpos : 0 < bf Q a (simpleRoot i) := by
        change 0 < bf Q a _ + bf Q b _ at ch; rw [e] at ch
        by_contra! hbad; nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm.le) hbad]
      simp only [v,h,ite_true,bf,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
      change 0 < U n * bf Q a _ + D n * bf Q b _
      rw [e]; nlinarith [mul_pos delta hpos]
  · have eD : D p = - Real.cos (θ/2) := by
      unfold D A
      rw [show ((p:ℝ)+1/2)*θ = Real.pi + θ/2 by linarith [show ((p:ℝ)+1/2)*θ = (p:ℝ)*θ + θ/2 by ring]]
      simp [Real.cos_add]
    have eU : U p = - Real.cos (θ/2) := by
      unfold U A
      rw [show ((p:ℝ)+1/2)*θ-θ = Real.pi - θ/2 by linarith [show ((p:ℝ)+1/2)*θ-θ = (p:ℝ)*θ - θ/2 by ring]]
      simp [Real.cos_sub]
    rw [hh,hzero]; cases h : stepColour p <;> simp [v,h,eD,eU,smul_add,add_comm]

theorem sweep_exists : Nonempty (Sweep Q) := by
  rcases F9.Plane.exists_plane' Q.cs Q.irr (toF9 Q.chi) with ⟨i,hi⟩ | ⟨a,b,μ,hP,_⟩
  · exact rank_one_sweep Q i hi (F9.Word.awWord_rank_one' Q.cs (toF9 Q.chi) ⟨i,hi⟩).2
  · obtain ⟨p,hp,he⟩ := F9.Angle.angle' Q.cs (toF9 Q.chi) hP
    subst μ
    exact plane_sweep Q a b hp (F9.Word.awWord_of_plane' Q.cs (toF9 Q.chi) hP).2 hP

theorem positive_pair (x : Q.B →₀ ℝ) (hx : ∀ i, 0 < bf Q x (simpleRoot i))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r) : 0 < bf Q x r := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! hz; exact root_ne_zero' Q hr.1 (Finsupp.ext hz)
  rw [expand_pair]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hr.2 j) (hx j).le)
    ⟨i,Finset.mem_univ _,mul_pos (lt_of_le_of_ne (hr.2 i) (Ne.symm hi)) (hx i)⟩

theorem product_cross (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (hc : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple))
    (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (s.noncommProd Q.cs.simple hc) r i) :
    ∃ i ∈ s, r = simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (hn (by simpa [grp] using hr.2))
  | @insert i s hi ih =>
    have hc' : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
      fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
    let w := s.noncommProd Q.cs.simple hc'
    have hs' := fun j (hj : j ∈ s) => hs j (Finset.mem_insert_of_mem hj)
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi,group_mul] at hn
    have hroot : grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr.1
    by_cases hpos : ∀ j, 0 ≤ grp Q w r j
    · have hneg := (sign_root Q (geometricRepresentation_mem_roots Q.cs (Q.cs.simple i) hroot)).resolve_left hn
      have eq := crossing Q i hroot hpos hneg
      have hfix : grp Q w (simpleRoot i) = simpleRoot i := by
        rw [show grp Q w (simpleRoot i) = _ from colour_sum Q d s hs' hc' _]
        have hz (j) (hj : j ∈ s) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun h => hi (h ▸ hj))
            ((hs i (Finset.mem_insert_self ..)).trans (hs' j hj).symm)
        simp [Finset.sum_eq_zero (fun j hj => show (2*bf Q (simpleRoot i) (simpleRoot j)) • simpleRoot j = 0 by rw [hz j hj]; simp)]
      exact ⟨i,Finset.mem_insert_self ..,geometricRepresentation_apply_injective Q.cs w (eq.trans hfix.symm)⟩
    · obtain ⟨j,hj,e⟩ := ih hs' hc' hpos
      exact ⟨j,Finset.mem_insert_of_mem hj,e⟩

theorem colour_cross (d : Bool) (r : Q.B →₀ ℝ) (hr : IsPosRoot Q r)
    (hn : ¬ ∀ i, 0 ≤ grp Q (Q.chi.prod d) r i) : ∃ i, Q.chi.colour i = d ∧ r = simpleRoot i := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  obtain ⟨i,hi,e⟩ := product_cross Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ r hr hn
  exact ⟨i,(Finset.mem_filter.mp hi).2,e⟩

theorem prod_inv (d : Bool) : (Q.chi.prod d)⁻¹ = Q.chi.prod d :=
  inv_eq_of_mul_eq_one_right (colour_invol Q d)

end U09b2Aux

namespace U09b3Aux

variable (Q : CoxFactor)

theorem one_apply (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply _ _

end U09b3Aux

open U09b2Aux U09b3Aux

variable (Q : CoxFactor)

open F16.Glue

theorem fixer_of_perpendicular (U : Submodule ℝ (Q.B →₀ ℝ)) (w : Q.G)
    (hw : ∀ x ∈ U, grp Q w x = x) (q : Q.B →₀ ℝ)
    (h : ∀ r, IsPosRoot Q r → (∀ x ∈ U, bf Q r x = 0) → bf Q r q = 0) :
    grp Q w q = q := by
  have hm := (F73.Bridge.fixer_subspace Q.cs U w).mp hw
  clear hw
  induction hm using Subgroup.closure_induction with
  | mem t ht =>
    obtain ⟨r,hr,⟨v,i,hei,het⟩,hx⟩ := ht
    have hz : bf Q r q = 0 := by
      rcases sign_root Q hr with hp | hn
      · exact h _ ⟨hr,hp⟩ hx
      · have hh := h (-r) ⟨(neg_mem_roots_iff _ _).mpr hr,fun j => neg_nonneg.mpr (hn j)⟩
          (fun x hmem => by simpa [bf] using hx x hmem)
        simpa [bf] using hh
    rw [het]
    change (F16.CoxeterSystem.geometricRepresentation Q.cs (v*Q.cs.simple i*v⁻¹)) q = q
    rw [geometricRepresentation_conj_apply,hei]
    simp [bf] at hz
    simp [hz]
  | one => exact one_apply Q q
  | mul v t _ _ hv ht => rw [group_mul,ht,hv]
  | inv v _ hv =>
    calc
      grp Q v⁻¹ q = grp Q v⁻¹ (grp Q v q) := congrArg (grp Q v⁻¹) hv.symm
      _ = q := geometricRepresentation_inv_apply_apply Q.cs v q

theorem generic_perp (U : Submodule ℝ (Q.B →₀ ℝ)) :
    ∃ x ∈ U, ∀ r ∈ roots Q.cs, bf Q r x = 0 → ∀ y ∈ U, bf Q r y = 0 := by
  obtain ⟨x,hx,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  refine ⟨x,hx,?_⟩
  intro r hr h0 y hy
  obtain ⟨w,j,he⟩ := hr
  let t := w * Q.cs.simple j * w⁻¹
  have ht (v : Q.B →₀ ℝ) : grp Q t v = v - (2*bf Q r v) • r := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple j*w⁻¹) v = _
    rw [geometricRepresentation_conj_apply,he]; rfl
  have hfix := hgen t ⟨w,j,rfl⟩ (by change grp Q t x = x; rw [ht,h0]; simp) y hy
  change grp Q t y = y at hfix
  rw [ht,sub_eq_self] at hfix
  have hm := (smul_eq_zero.mp hfix).resolve_right (root_ne_zero' Q ⟨w,j,he⟩)
  linarith

theorem pair_inv (g : Q.G) (x y : Q.B →₀ ℝ) :
    bf Q (grp Q g⁻¹ x) y = bf Q x (grp Q g y) := by
  have h := geometricForm_geometricRepresentation Q.cs g (grp Q g⁻¹ x) y
  change bf Q (grp Q g (grp Q g⁻¹ x)) (grp Q g y) = _ at h
  rw [grp_inv_apply] at h
  exact h.symm

theorem orient_stabilizer (l : Q.B →₀ ℝ) :
    ∃ g : Q.G, grp Q g l ∈ F8.closedChamber Q.M ∧
      ∀ i, bf Q (simpleRoot i) (grp Q g l) = 0 → IsPosRoot Q (grp Q g⁻¹ (simpleRoot i)) := by
  classical
  letI := Fintype.ofFinite Q.G
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs l
  obtain ⟨s⟩ := sweep_exists Q
  let p := s.v 0
  let P := Finset.univ.filter fun g : Q.G => grp Q g l = grp Q w l
  have hP : w ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨g,hg,hmax⟩ := Finset.exists_max_image P (fun g => bf Q p (grp Q g p)) ⟨w,hP⟩
  have hgl : grp Q g l = grp Q w l := (Finset.mem_filter.mp hg).2
  refine ⟨g,hgl.symm ▸ hw,?_⟩
  intro i hi
  have hs : grp Q (Q.cs.simple i) (grp Q g l) = grp Q g l :=
    (simple_fix Q i _).2 ((pair_comm Q _ _).trans hi)
  have hin : Q.cs.simple i * g ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [group_mul,hs,hgl]⟩
  have hle := hmax _ hin
  change bf Q p (grp Q (Q.cs.simple i*g) (s.v 0)) ≤ bf Q p (grp Q g (s.v 0)) at hle
  rw [group_mul,grp,geometricRepresentation_simple_apply] at hle
  change bf Q p (grp Q g p - (2*bf Q (simpleRoot i) (grp Q g p)) • simpleRoot i) ≤ bf Q p (grp Q g p) at hle
  simp only [bf,map_sub,map_smul,smul_eq_mul] at hle
  have hp : 0 < bf Q p (simpleRoot i) := s.initial i
  have hnn : 0 ≤ bf Q (simpleRoot i) (grp Q g p) := by
    unfold bf at hp ⊢
    by_contra! h
    linarith [mul_neg_of_neg_of_pos (show 2*((F16.CoxeterMatrix.geometricForm Q.M) (simpleRoot i)) (grp Q g p) < 0 by linarith) hp]
  let r := grp Q g⁻¹ (simpleRoot i)
  have hr : r ∈ roots Q.cs := ⟨g⁻¹,i,rfl⟩
  refine ⟨hr,(sign_root Q hr).resolve_right ?_⟩
  intro hn
  have hneg : IsPosRoot Q (-r) := ⟨(neg_mem_roots_iff _ _).mpr hr,fun j => neg_nonneg.mpr (hn j)⟩
  have hh := positive_pair Q p s.initial _ hneg
  rw [pair_comm] at hh
  have hh' : bf Q r p < 0 := by simpa [bf] using hh
  exact hnn.not_gt ((pair_inv Q g (simpleRoot i) p) ▸ hh')

theorem layer_support {l : Q.B →₀ ℝ} {g : Q.G} (hd : grp Q g l ∈ F8.closedChamber Q.M)
    {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) (ho : bf Q r l = 0)
    (i : Q.B) (hne : grp Q g r i ≠ 0) : bf Q (simpleRoot i) (grp Q g l) = 0 := by
  have he := geometricForm_geometricRepresentation Q.cs g l r
  change bf Q (grp Q g l) (grp Q g r) = bf Q l r at he
  rw [pair_comm Q l r,ho,expand_pair] at he
  have hp (j : Q.B) : 0 ≤ bf Q (grp Q g l) (simpleRoot j) := (pair_comm Q (simpleRoot j) _) ▸ hd j
  rcases sign_root Q (geometricRepresentation_mem_roots Q.cs g hr) with hpos|hneg
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hpos j) (hp j))).1 he
    rw [pair_comm]
    exact (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_left hne
  · have hall := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hneg j) (hp j))).1 he
    rw [pair_comm]
    exact (mul_eq_zero.mp (hall i (Finset.mem_univ _))).resolve_left hne

theorem expand_frame (g : Q.G) (r : Q.B →₀ ℝ) :
    r = ∑ i : Q.B, (grp Q g r i) • grp Q g⁻¹ (simpleRoot i) := by
  have e : ∑ i : Q.B, (grp Q g r i) • (simpleRoot i : Q.B →₀ ℝ) = grp Q g r :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr _
  simpa only [map_sum,map_smul,grp,geometricRepresentation_inv_apply_apply] using
    (congrArg (grp Q g⁻¹) e.symm)

theorem oriented_positive {g : Q.G} {l : Q.B →₀ ℝ} (hd : grp Q g l ∈ F8.closedChamber Q.M)
    (hb : ∀ i, bf Q (simpleRoot i) (grp Q g l) = 0 → IsPosRoot Q (grp Q g⁻¹ (simpleRoot i)))
    {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (ho : bf Q r l = 0) :
    IsPosRoot Q (grp Q g r) := by
  have hg := geometricRepresentation_mem_roots Q.cs g hr.1
  refine ⟨hg,(sign_root Q hg).resolve_right ?_⟩
  intro hneg
  apply root_ne_zero' Q hr.1
  ext j
  apply le_antisymm _ (hr.2 j)
  have e := congrArg (Finsupp.lapply (R := ℝ) j) (expand_frame Q g r)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  change r j = ∑ i : Q.B, grp Q g r i * grp Q g⁻¹ (simpleRoot i) j at e
  rw [e]
  apply Finset.sum_nonpos
  intro i _
  by_cases h : grp Q g r i = 0
  · simp [h]
  · exact mul_nonpos_of_nonpos_of_nonneg (hneg i) ((hb _ (layer_support Q hd hr.1 ho i h)).2 j)

theorem lam_negative_simple (i : Q.B) :
    lam Q (-simpleRoot i) = ((if Q.chi.colour i then -1 else 1 : ℝ)/2) • omegaV Q i := by
  apply pair_ext
  intro j
  rw [lam_pair]
  change _ = (F16.CoxeterMatrix.geometricForm Q.M (_ • _)) _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change _ = _ * bf Q (omegaV Q i) (simpleRoot j)
  rw [omegaV_spec Q i (omega_exists Q i) j]
  by_cases h : j=i
  · subst j; cases hc : Q.chi.colour i <;> norm_num [hc,simpleRoot]
  · simp [simpleRoot,Finsupp.single_apply,h,Ne.symm h]

end HXRF.LD3AAux

namespace HXRF.LD3BAux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U04Aux

variable (Q : CoxFactor)

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M

noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem form_nonneg {a x : Q.B →₀ ℝ} (ha : F8.IsNonneg a)
    (hx : x ∈ F8.closedChamber Q.M) : 0 ≤ form Q a x := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M a x
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hx k))

theorem chamber_le {x y : Q.B →₀ ℝ}
    (hx : x ∈ F8.closedChamber Q.M) (hy : y ∈ F8.closedChamber Q.M) (v : Q.G) :
    form Q (vec Q v y) x ≤ form Q y x := by
  suffices H : ∀ n w, Q.cs.length w = n → form Q (vec Q w y) x ≤ form Q y x by
    exact H _ v rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl := Q.cs.length_eq_zero_iff.mp hw
    simp [vec,grp]
  | succ n ih =>
    intro w hw
    obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one (show w ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hw; omega)
    let p := w * Q.cs.simple i
    have hp : Q.cs.length p + 1 = Q.cs.length w := Q.cs.isRightDescent_iff.mp hi
    have he : p * Q.cs.simple i = w := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_right]
    have hnn := F8.nonneg_of_length_lt Q.cs p i (show Q.cs.length p < Q.cs.length (p * Q.cs.simple i) by
      rw [he]; omega)
    have hco := form_nonneg Q hnn hx
    have hval := ih p (by omega)
    rw [← he]
    change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs (p * Q.cs.simple i) y) x ≤ _
    rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,map_sub,map_smul]
    unfold form
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hy i)) hco)).trans hval

end U04Aux

namespace U09b2Aux

open F16.Glue

variable (Q : CoxFactor)

theorem pair_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  geometricForm_comm _ _

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

theorem omega_exists (m : Q.B) : ∃ x, IsOmega Q m x := by
  refine ⟨((if Q.chi.colour m = true then 2 else -2 : ℝ)) • lam Q (simpleRoot m), ?_⟩
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ * bf Q _ _ = _
  rw [lam_pair]
  by_cases hi : i = m
  · subst i; cases hc : Q.chi.colour m <;> simp [hc, simpleRoot] <;> norm_num
  · simp [simpleRoot, Finsupp.single_apply, hi, Ne.symm hi]

theorem simple_fix (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ bf Q x (simpleRoot i) = 0 := by
  rw [grp, geometricRepresentation_simple_apply, ← geometricForm_comm x (simpleRoot i)]
  simp [bf, simpleRoot_ne_zero, sub_eq_self]

theorem sign_root {γ : Q.B →₀ ℝ} (hr : γ ∈ roots Q.cs) :
    (∀ i, 0 ≤ γ i) ∨ (∀ i, γ i ≤ 0) := by
  obtain ⟨w,i,rfl⟩ := hr
  rcases Q.cs.length_mul_simple w i with h | h
  · left; apply nonneg_of_length_lt Q.cs w i; omega
  · right
    have hp := nonneg_of_length_lt Q.cs (w * Q.cs.simple i) i (by
      rw [mul_assoc,Q.cs.simple_mul_simple_self,mul_one]; omega)
    rw [geometricRepresentation_mul_simple_simpleRoot] at hp
    intro j; simpa using hp j

theorem point_parabolic (L : Finset Q.B) {p : Q.B →₀ ℝ} (hp : p ∈ EL Q L)
    {g : Q.G} (hg : g ∈ F16.parabolic Q.cs ↑L) : grp Q g p = p := by
  let H : Subgroup Q.G := {
    carrier := {w | grp Q w p = p}
    one_mem' := by simp [grp]
    mul_mem' := fun {a b} ha hb => show grp Q (a*b) p = p by rw [group_mul,hb,ha]
    inv_mem' := fun {a} ha => by
      change grp Q a p = p at ha
      change grp Q a⁻¹ p = p
      conv_lhs => arg 2; rw [← ha]
      exact geometricRepresentation_inv_apply_apply Q.cs a p }
  have inc : F16.parabolic Q.cs ↑L ≤ H :=
    (parabolic_le_iff Q.cs).mpr (fun i hi => (mem_EL Q L p).mp hp i hi)
  exact inc hg

end U09b2Aux

namespace U09b3Aux

variable (Q : CoxFactor)

theorem mul_apply (u v : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (u * v) x = grp Q u (grp Q v x) :=
  F16.Glue.geometricRepresentation_mul_apply _ _ _ _

theorem one_apply (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply _ _

noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

theorem prod_sq (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 :=
  F50.LemmaD.prod_mul_self_eq Q.chi d

theorem outside (d : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) :
    col Q d x i = x i :=
  F61.RankApi.IndepAux.prodX_coord_other Q.cs Q.chi d x hi

theorem xv_eqn (x : Q.B →₀ ℝ) :
    xv Q.chi x - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi x) = x :=
  (F16.one_sub_cox_bijective Q.cs Q.chi).2 x

theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : col Q d (col Q d x) = x := by
  rw [← mul_apply, prod_sq, one_apply]

theorem lam_equation (x : Q.B →₀ ℝ) :
    col Q false (lam Q x) - col Q true (lam Q x) = x := by
  unfold lam cw
  rw [col_col]
  simpa only [mul_apply] using xv_eqn Q x

theorem lam_unique (a y : Q.B →₀ ℝ) (h : col Q false y - col Q true y = a) :
    lam Q a = y := by
  have he := (lam_equation Q a).trans h.symm
  let d := lam Q a - y
  have hd : col Q false d = col Q true d := by
    dsimp [d]
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mp he |> fun e => by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm, add_left_comm, add_assoc] using e
  have hzero := F16.Glue.lemma0_fix Q.cs Q.chi d (by
    change grp Q (_ * _) d = d
    rw [mul_apply, hd, col_col])
  exact sub_eq_zero.mp hzero

theorem lam_cKb (F : Refl) (x : Q.B →₀ ℝ) :
    lam Q (cKb Q F x) = - col Q (match F with | .S => false | .SR => true) (lam Q x) := by
  apply lam_unique
  cases F <;> simp only [cKb, cK, map_neg]
  · change -(col Q false (col Q false _)) - -(col Q true (col Q false _)) = col Q true x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel
  · change -(col Q false (col Q true _)) - -(col Q true (col Q true _)) = col Q false x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel

noncomputable def sheetV (w : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, grp Q w (xv Q.chi a)⟩

def NLabel (F : Refl) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, InJ Q F i ∧ a = -simpleRoot i

theorem dact_id (v : CPFVtx Q.B) : F18.dact 1 v = v := by
  cases v
  simp [F18.dact, Finsupp.mapDomain_id]

def BAction (F : Refl) : Prop :=
  ∀ (w : Q.G) (a : Q.B →₀ ℝ), a ∈ aPos Q.cs → ¬ NLabel Q F a →
    Fx Q.chi F (sheetV Q w a) = ⟨cKb Q F a, -(grp Q w (xv Q.chi a))⟩

theorem sheet_action {F : Refl} (hB : BAction Q F) (w u : Q.G) {v : CPFVtx Q.B}
    (hp : v.pt = grp Q w (xv Q.chi v.root)) (ha : v.root ∈ aPos Q.cs)
    (hn : ¬ NLabel Q F v.root) :
    pieceT Q (some F) u 1 v = ⟨cKb Q F v.root, -(grp Q u v.pt)⟩ := by
  unfold pieceT
  rw [Function.comp_apply, Function.comp_apply, dact_id]
  have e : act Q.cs u v = sheetV Q (u * w) v.root := by
    cases v
    simp_all [act, sheetV, grp]
  rw [e]
  change Fx Q.chi F _ = _
  rw [hB _ _ ha hn, mul_apply, ← hp]

theorem choose_on (w : Q.G) (a : Q.B →₀ ℝ) :
    grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a))) (xv Q.chi a) = grp Q w (xv Q.chi a) :=
  Classical.epsilon_spec (p := fun u : Q.G => grp Q u (xv Q.chi a) = grp Q w (xv Q.chi a)) ⟨w, rfl⟩

theorem s_lam_group (a : Q.B →₀ ℝ) (hn : ¬ NLabel Q .S a) :
    F16.lam Q.chi a = cw Q := by
  have h : a ∉ lev Q.chi 0 := by
    simpa [lev, NLabel, InJ] using hn
  simp [F16.lam, lvlFactor, h, cw]

theorem s_root {a : Q.B →₀ ℝ} (hn : ¬ NLabel Q .S a) : Sphi Q.chi a = cKb Q .S a := by
  change ¬∃ i, Q.chi.colour i = false ∧ a = -simpleRoot i at hn
  unfold Sphi
  rw [ite_eq_right hn]
  split
  · rename_i h
    obtain ⟨i, hi, h | h⟩ := h
    · subst a
      exact (F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi true hi).symm
    · subst a
      change - -simpleRoot i = col Q true (-simpleRoot i)
      rw [map_neg]
      exact congrArg Neg.neg (F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi true hi).symm
  · rfl

theorem actionS : BAction Q .S := by
  intro w a ha hn
  change (CPFVtx.mk (Sphi Q.chi a) (grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a)) * F16.lam Q.chi a)
    (xv Q.chi (Sphi Q.chi a)))) = _
  rw [s_root Q hn, s_lam_group Q a hn, mul_apply]
  have hl := lam_cKb Q .S a
  change grp Q (cw Q) (xv Q.chi (cKb Q .S a)) = -(col Q false (col Q false (xv Q.chi a))) at hl
  rw [col_col] at hl
  rw [hl, map_neg, choose_on]

theorem prod_at {G : Type*} [Group G] (t : G) (j : ℕ) (l : List ℕ) (hn : l.Nodup) :
    (l.map (fun i => if i = j then t else 1)).prod = if j ∈ l then t else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := List.nodup_cons.mp hn
    by_cases hi : i = j
    · subst i
      simp [ih h.2, h.1]
    · simp [hi, Ne.symm hi, ih h.2]

theorem kappa_at {a : Q.B →₀ ℝ} {j : ℕ} (hj : j < Q.chi.order) (ha : a ∈ lev Q.chi j)
    (hu : ∀ i < Q.chi.order, a ∈ lev Q.chi i → i = j) : kappa Q.chi a = rootRefl Q.cs a := by
  classical
  unfold kappa
  have e : (List.range Q.chi.order).map (lvlFactor Q.chi a) =
      (List.range Q.chi.order).map (fun i => if i = j then rootRefl Q.cs a else 1) := by
    apply List.map_congr_left
    intro i hi
    unfold lvlFactor
    by_cases e : i = j
    · simp [e, ha]
    · have hnot : a ∉ lev Q.chi i := fun hh => e (hu i (List.mem_range.mp hi) hh)
      simp [e, hnot]
  rw [e, prod_at _ _ _ List.nodup_range, ite_eq_left (List.mem_range.mpr hj)]

theorem refl_cox {a : Q.B →₀ ℝ} (ha : a ∈ roots Q.cs) :
    grp Q (rootRefl Q.cs a) (grp Q (Q.chi.prod true * cw Q) (xv Q.chi a)) = xv Q.chi a := by
  let x := xv Q.chi a
  let c := Q.chi.prod true * cw Q
  let y := grp Q c x
  have hxy : x - y = a := xv_eqn Q a
  obtain ⟨v, i, hv⟩ := ha
  have ht : IsRootReflection Q.cs a (rootRefl Q.cs a) :=
    Classical.epsilon_spec (p := IsRootReflection Q.cs a) ⟨_, v, i, hv, rfl⟩
  obtain ⟨w, j, hw, htw⟩ := ht
  have hunit : bf Q a a = 1 := hw ▸ F16.Glue.geometricForm_root_self Q.cs w j
  have hnorm : bf Q y y = bf Q x x := F16.Glue.geometricForm_geometricRepresentation Q.cs c x x
  have hsym : bf Q x y = bf Q y x := F16.Glue.geometricForm_comm _ _
  have hscale : 2 * bf Q a y = -1 := by
    rw [← hxy] at hunit ⊢
    unfold bf at *
    simp only [map_sub, LinearMap.sub_apply] at hunit ⊢
    linarith
  change grp Q (rootRefl Q.cs a) y = x
  rw [htw]
  change F16.CoxeterSystem.geometricRepresentation Q.cs (w * Q.cs.simple j * w⁻¹) y = x
  rw [F16.Glue.geometricRepresentation_conj_apply, hw]
  change y - (2 * bf Q a y) • a = x
  rw [hscale, neg_one_smul, ← hxy]
  abel

theorem xv_cox (a : Q.B →₀ ℝ) :
    xv Q.chi (grp Q (Q.chi.prod true * cw Q) a) =
      grp Q (Q.chi.prod true * cw Q) (xv Q.chi a) := by
  apply (F16.one_sub_cox_bijective Q.cs Q.chi).1.1
  change xv Q.chi _ - grp Q _ (xv Q.chi _) = grp Q _ (xv Q.chi _) - grp Q _ (grp Q _ (xv Q.chi _))
  unfold cw
  rw [xv_eqn, ← map_sub, xv_eqn]

theorem aPos_root {a : Q.B →₀ ℝ} (ha : a ∈ aPos Q.cs) : a ∈ roots Q.cs := by
  rcases (mem_aPos _ _).mp ha with hp | ⟨i, rfl⟩
  · exact hp.1
  · exact (F16.Glue.neg_mem_roots_iff _ _).mpr (F16.Glue.simpleRoot_mem_roots _ _)

def whiteSimple (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i

theorem s_on_N (w : Q.G) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hn : NLabel Q .S a) :
    Sx Q.chi (sheetV Q w a) = sheetV Q w a := by
  have hlev : a ∈ lev Q.chi 0 := by simpa [lev, NLabel, InJ] using hn
  have hroot : Sphi Q.chi a = a := ite_eq_left hn
  have hlam : F16.lam Q.chi a = rootRefl Q.cs a * cw Q := by simp [F16.lam, lvlFactor, cw, hlev]
  have eqw : col Q false (xv Q.chi a) = grp Q (Q.chi.prod true * cw Q) (xv Q.chi a) := by
    have e := xv_eqn Q a
    rw [mul_apply] at e
    obtain ⟨i, hi, hi'⟩ := hn
    change Q.chi.colour i = false at hi
    ext j
    by_cases h : Q.chi.colour j = true
    · have hij : i ≠ j := by rintro rfl; simp_all
      have ej := congrArg (fun v : Q.B →₀ ℝ => v j) e
      change (xv Q.chi a) j - (col Q true (col Q false (xv Q.chi a))) j = a j at ej
      rw [outside Q false j (by simp [h]) (xv Q.chi a), mul_apply]
      have hz : a j = 0 := by rw [hi']; simp [simpleRoot, Ne.symm hij]
      exact sub_eq_zero.mp (ej.trans hz)
    · rw [mul_apply]
      exact (outside Q true j h _).symm
  change CPFVtx.mk (Sphi Q.chi a) (grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a)) * F16.lam Q.chi a)
    (xv Q.chi (Sphi Q.chi a))) = _
  rw [hroot, hlam, mul_apply, mul_apply]
  change CPFVtx.mk a (grp Q _ (grp Q _ (col Q false (xv Q.chi a)))) = _
  rw [eqw, refl_cox Q (aPos_root Q ha), choose_on]
  rfl

open Classical in
theorem actionSR_of_kappa
    (hκ : ∀ a ∈ aPos Q.cs, ¬ NLabel Q .SR a →
      kappa Q.chi a = if _ : whiteSimple Q a then 1 else rootRefl Q.cs a) : BAction Q .SR := by
  classical
  intro w a ha hn
  let v := sheetV Q w a
  let p := chooseU Q.chi a v.pt * kappa Q.chi a
  have rx : Rx Q.chi v = sheetV Q p (Rphi Q.chi a) := rfl
  have ha' := F47.Shared.rphi_mem_aPos Q.cs Q.chi ha
  have sr := F47.Shared.sr_of_not_negBlack Q.cs Q.chi ha hn
  change Sx Q.chi (Rx Q.chi v) = _
  rw [rx]
  by_cases h : whiteSimple Q a
  · have hk : kappa Q.chi a = 1 := by simpa [h] using hκ a ha hn
    obtain ⟨i, hi, hia⟩ := h
    have hr : Rphi Q.chi a = -a := ite_eq_left ⟨i, hi, hia⟩
    have hn' : NLabel Q .S (Rphi Q.chi a) := ⟨i, hi, by rw [hr, hia]⟩
    rw [s_on_N Q p _ ha' hn']
    have e : Rphi Q.chi a = cKb Q .SR a := by
      rw [← show Sphi Q.chi (Rphi Q.chi a) = Rphi Q.chi a from ite_eq_left hn']
      exact sr
    change CPFVtx.mk (Rphi Q.chi a) (grp Q p (xv Q.chi (Rphi Q.chi a))) = _
    congr 1
    simp [p, hk, hr, F48.XApi.xv_neg, v, sheetV, choose_on]
  · have hk : kappa Q.chi a = rootRefl Q.cs a := by simpa [h] using hκ a ha hn
    have hr : Rphi Q.chi a = grp Q (Q.chi.prod true * cw Q) a := by
      change ¬∃ i, Q.chi.colour i = false ∧ a = simpleRoot i at h
      change ¬∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i at hn
      simp [Rphi, h, hn, grp, cw]
    have hn' : ¬ NLabel Q .S (Rphi Q.chi a) := by
      intro hneg
      have e : Sphi Q.chi (Rphi Q.chi a) = Rphi Q.chi a := ite_eq_left hneg
      obtain ⟨i, hi, hei⟩ := hneg
      have he : col Q false a = -simpleRoot i := sr.symm.trans (e.trans hei)
      apply h
      refine ⟨i, hi, ?_⟩
      have hh := congrArg (col Q false) he
      rw [col_col, map_neg] at hh
      have hs : col Q false (simpleRoot i) = -simpleRoot i :=
        F61.RankApi.IndepAux.prodX_simple_self Q.cs Q.chi false hi
      simpa [hs] using hh
    have hs := actionS Q p _ ha' hn'
    change Sx Q.chi _ = _ at hs
    rw [hs]
    have er : cKb Q .S (Rphi Q.chi a) = cKb Q .SR a := (s_root Q hn').symm.trans sr
    rw [er, hr, xv_cox, show p = chooseU Q.chi a v.pt * rootRefl Q.cs a by simp [p, hk], mul_apply,
      refl_cox Q (aPos_root Q ha)]
    change CPFVtx.mk _ (-grp Q (chooseU Q.chi a (grp Q w (xv Q.chi a))) (xv Q.chi a)) = _
    rw [choose_on]

def side (t : Q.B) (k : ℕ) : Bool :=
  if k % 2 = 0 then Q.chi.colour t else !(Q.chi.colour t)

theorem level_iff (a : Q.B →₀ ℝ) (k : ℕ) : a ∈ lev Q.chi k ↔
    ∃ t, side Q t k = false ∧ F20.qWalk (F44.Bridge.to20 Q.chi) t k = a :=
  F44.OptApi.l1_mem_lev_iff Q.cs Q.chi k a

theorem mirrorSide (t : Q.B) {k j : ℕ} (hk : k + j = Q.chi.order + 1) :
    side Q (opp Q.cs Set.univ t) j = !(side Q t k) := by
  unfold side
  rw [F44.OptApi.l1_colour_opp Q.cs Q.irr Q.chi t]
  split_ifs <;> cases Q.chi.colour t <;> simp_all <;> omega

theorem mirrorWalk (t : Q.B) {k j : ℕ} (hk : k + j = Q.chi.order + 1) :
    F20.qWalk (F44.Bridge.to20 Q.chi) t k =
      F20.qWalk (F44.Bridge.to20 Q.chi) (opp Q.cs Set.univ t) j :=
  (F44.OptApi.l1_walk_eq_iff Q.cs Q.irr Q.chi _ _ _ _ (by omega) (by omega)).mpr (.inr ⟨rfl, hk⟩)

open Classical in
theorem levels_kappa (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs) (hn : ¬ NLabel Q .SR a) :
    kappa Q.chi a = if _ : whiteSimple Q a then 1 else rootRefl Q.cs a := by
  classical
  have uniqueLevel {k j : ℕ} (hk : k ≤ Q.chi.order + 1) (hj : j ≤ Q.chi.order + 1)
      (h1 : a ∈ lev Q.chi k) (h2 : a ∈ lev Q.chi j) : k = j := by
    obtain ⟨t, ht, he⟩ := (level_iff Q a k).mp h1
    obtain ⟨t', ht', he'⟩ := (level_iff Q a j).mp h2
    rcases (F44.OptApi.l1_walk_eq_iff Q.cs Q.irr Q.chi t t' k j hk hj).mp (he.trans he'.symm) with
      ⟨_, h⟩ | ⟨rfl, h⟩
    · exact h
    · simp [mirrorSide Q t h, ht] at ht'
  by_cases hw : whiteSimple Q a
  · rw [dite_eq_left hw]
    obtain ⟨t, ht, he⟩ := hw
    have hsum : 1 + Q.chi.order = Q.chi.order + 1 := by omega
    have hlevel : a ∈ lev Q.chi Q.chi.order := by
      apply (level_iff Q a _).mpr
      refine ⟨opp Q.cs Set.univ t, ?_, ?_⟩
      · rw [mirrorSide Q t hsum]
        simp [side, ht]
      · rw [← mirrorWalk Q t hsum, F44.OptApi.l1_walk_one, he]
    unfold kappa
    have e : ∀ i ∈ List.range Q.chi.order, lvlFactor Q.chi a i = 1 := by
      intro i hi
      have hil := List.mem_range.mp hi
      have hnlev : a ∉ lev Q.chi i := fun hh => (Nat.ne_of_lt hil)
        (uniqueLevel (by omega) (by omega) hh hlevel)
      simp [lvlFactor, hnlev]
    apply List.prod_eq_one
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact e i hi
  · rw [dite_eq_right hw]
    obtain ⟨t, j, hj1, hj2, he⟩ := F44.OptApi.l1_walk_cover Q.cs Q.irr Q.chi a ha
    let k := j - 1
    have hk : k ≤ Q.chi.order + 1 := by dsimp [k]; omega
    have ht : ∃ n ≤ Q.chi.order + 1, a ∈ lev Q.chi n := by
      cases hs : side Q t k with
      | false => exact ⟨k, hk, (level_iff Q a k).mpr ⟨t, hs, he⟩⟩
      | true =>
        let n := Q.chi.order + 1 - k
        have hsum : k + n = Q.chi.order + 1 := by dsimp [n]; omega
        refine ⟨n, by dsimp [n]; omega, (level_iff Q a n).mpr ⟨opp Q.cs Set.univ t, ?_, ?_⟩⟩
        · simp [mirrorSide Q t hsum, hs]
        · exact (mirrorWalk Q t hsum).symm.trans he
    obtain ⟨n, hnB, hmem⟩ := ht
    have hnlo : n < Q.chi.order := by
      by_contra! h
      obtain ⟨i, hi, e⟩ := (level_iff Q a n).mp hmem
      rcases (by omega : n = Q.chi.order ∨ n = Q.chi.order + 1) with heq | heq
      · subst n
        have hsum : Q.chi.order + 1 = Q.chi.order + 1 := rfl
        have hp := (mirrorWalk Q i hsum).symm.trans e
        rw [F44.OptApi.l1_walk_one] at hp
        have hc' := (mirrorSide Q i hsum).trans (congrArg Bool.not hi)
        apply hw
        exact ⟨_, by simpa [side] using hc', hp.symm⟩
      · subst n
        have hsum : Q.chi.order + 1 + 0 = Q.chi.order + 1 := by omega
        have hp := (mirrorWalk Q i hsum).symm.trans e
        rw [F44.OptApi.l1_walk_zero] at hp
        have hc' := (mirrorSide Q i hsum).trans (congrArg Bool.not hi)
        apply hn
        exact ⟨_, by simpa [side, InJ] using hc', hp.symm⟩
    exact kappa_at Q hnlo hmem (fun i hi hh => uniqueLevel (by omega) hnB hh hmem)

end U09b3Aux

open U09b2Aux U09b3Aux F16.Glue

variable (Q : CoxFactor)

theorem el_fixed (L : Finset Q.B) : eL Q L ∈ EL Q L := by
  apply (mem_EL Q L _).mpr
  intro i hi
  apply (simple_fix Q i _).mpr
  simp [eL_pair Q L (omega_exists Q), hi]

theorem all_B_action (F : Refl) : BAction Q F := by
  cases F with
  | S => exact actionS Q
  | SR => exact actionSR_of_kappa Q (levels_kappa Q)

theorem axis_fixed {L : Finset Q.B} {u z : Q.G} (hn : IsNF Q L u 1) :
    grp Q (vpr Q u z) (qv Q L z) = qv Q L z := by
  have he := point_parabolic Q L (el_fixed Q L) hn.2.1
  simp only [vpr,group_mul,qv,grp_inv_apply,he]

theorem el_stabilizer (L : Finset Q.B) (w : Q.G) :
    grp Q w (eL Q L) = eL Q L ↔ w ∈ parabolic Q.cs ↑L := by
  have hc (i : Q.B) : bf Q (simpleRoot i) (eL Q L) = if i ∈ L then 0 else 1 := by
    rw [pair_comm,eL_pair Q L (omega_exists Q)]
  have hd : eL Q L ∈ F8.closedChamber Q.M := by
    intro i; change 0 ≤ bf Q (simpleRoot i) _
    rw [hc]; split <;> norm_num
  have he : F9.wallIndices Q.M (eL Q L) = (↑L : Set Q.B) := by
    ext i; change bf Q (simpleRoot i) _ = 0 ↔ i ∈ L
    rw [hc]; by_cases h : i ∈ L <;> simp [h]
  have hh := F9.Glue.fix_iff_mem_parabolic Q.cs hd w
  rw [he] at hh
  exact hh

theorem unit_root_norm {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : bf Q r r = 1 := by
  obtain ⟨v,l,e⟩ := hr
  rw [←e]; exact (geometricForm_geometricRepresentation Q.cs _ _ _).trans (geometricForm_simpleRoot_self _)

end HXRF.LD3BAux

namespace HXRF.LD4Aux

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace U04Aux

variable (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
  (tb : Q.G → ℕ) (b z : Q.G)

/-- A common label stabilizer producing a shorter frame places the whole face in an earlier block. -/
theorem old_of_shorter_frame {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (v : Q.G) (hlen : Q.cs.length (z * v) < Q.cs.length z)
    (hfix : ∀ A ∈ σ, ∀ x ∈ A.val,
      grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root) = xv Q.chi x.root) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  classical
  let b' := z * v * (cw Q)⁻¹
  have hle : kap Q L b' ≤ Q.cs.length (z * v) := by
    apply Nat.sInf_le
    exact ⟨1, (F16.parabolic Q.cs ↑L).one_mem, by simp [b', mul_assoc]⟩
  have ht : tb b' < tb b := ho.2 _ _ (hle.trans_lt (hlen.trans_eq hz.2))
  obtain ⟨hpiece, g, hg, hsheet⟩ := Finset.mem_filter.mp hs
  obtain ⟨g₀, hg₀, hz₀⟩ := hz.1
  refine Finset.mem_filter.mpr ⟨hpiece, b', ht, g * g₀⁻¹,
    (F16.parabolic Q.cs ↑L).mul_mem hg ((F16.parabolic Q.cs ↑L).inv_mem hg₀), ?_⟩
  have hword : g * g₀⁻¹ * b' = (g * b) * (cw Q * v * (cw Q)⁻¹) := by
    simp [b', hz₀, mul_assoc]
  intro A hA x hx
  rw [hword]
  change x.pt = F16.CoxeterSystem.geometricRepresentation Q.cs _ _
  rw [map_mul]
  change x.pt = grp Q (g * b) (grp Q (cw Q * v * (cw Q)⁻¹) (xv Q.chi x.root))
  rw [hfix A hA x hx]
  exact hsheet A hA x hx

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

noncomputable abbrev underlying (σ : Finset (AtomOf (CPFVtx Q.B))) := σ.biUnion AtomOf.val

theorem sheet_at {s : Q.G} {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : InSheet Q s σ)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : x.pt = grp Q s (xv Q.chi x.root) := by
  obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
  exact hs a ha _ hx

theorem cpf_union {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1) :
    underlying Q σ ∈ cpf Q.cs Q.chi := by
  classical
  exact (Finset.mem_filter.mp hk).2

theorem partner_mem {σ : Finset (AtomOf (CPFVtx Q.B))} (hk : σ ∈ piece Q (some F) u 1)
    {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) : pieceT Q (some F) u 1 x ∈ underlying Q σ := by
  classical
  have hs := Finset.mem_image_of_mem (fun T => T.biUnion AtomOf.val) hk
  unfold piece at hs
  rw [(F16.orbitC_faces _ _ (F16.cpf_isComplex Q.cs Q.chi)).1] at hs
  have h := (Finset.mem_filter.mp hs).2
  change (underlying Q σ).image (pieceT Q (some F) u 1) = underlying Q σ at h
  rw [← h]
  exact Finset.mem_image_of_mem _ hx

theorem nfree_excludes_N_label {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hσ : σ ∈ Mblk Q F u 1 L b) {x : CPFVtx Q.B} (hx : x ∈ underlying Q σ) :
    ¬ ∃ k, InJ Q F k ∧ x.root = -simpleRoot k := by
  classical
  rintro ⟨k,hj,hr⟩
  obtain ⟨A,hA,hxA⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hσ
  obtain ⟨hk,g,hg,hs⟩ := Finset.mem_filter.mp hu
  have has := Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1 hA
  obtain ⟨a,ha,hAtom⟩ := Finset.mem_map.mp has
  have he : a = A.val := congrArg AtomOf.val hAtom
  rw [← he] at hxA
  obtain ⟨haY,hane,hainv,hmin⟩ := Finset.mem_filter.mp ha
  have htx : pieceT Q (some F) u 1 x ∈ a := by
    rw [← hainv]
    exact Finset.mem_image_of_mem _ hxA
  have hfx := F16.cpf_root_injOn Q.cs Q.chi a haY _ htx x hxA (fixed_N_label Q F u k hj x hr)
  have hsing : ({x} : Finset (CPFVtx Q.B)) = a := hmin _ ((F16.cpf_isComplex Q.cs Q.chi).2 a haY _
        (Finset.singleton_subset_iff.mpr hxA)) (Finset.singleton_subset_iff.mpr hxA)
        (Finset.singleton_nonempty _) (by simp [hfx])
  apply hn A hA
  rw [IsNAtom, ← he, ← hsing]
  exact ⟨Finset.singleton_nonempty _,fun y hy => (Finset.mem_singleton.mp hy) ▸ ⟨k,hj,hr⟩⟩

noncomputable def jWord : F16.Refl → Q.G
  | .S => Q.chi.prod false
  | .SR => Q.chi.prod true

theorem frame_complement : cw Q * jWord Q F * (cw Q)⁻¹ = complementWord Q F := by
  have h := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hinv : (Q.chi.prod false)⁻¹ = Q.chi.prod false := inv_eq_of_mul_eq_one_left h
  cases F <;> simp [cw, jWord, complementWord, hinv, h]

noncomputable abbrev form := F16.CoxeterMatrix.geometricForm Q.M

noncomputable abbrev vec (g : Q.G) (x : Q.B →₀ ℝ) := grp Q g x

theorem form_nonneg {a x : Q.B →₀ ℝ} (ha : F8.IsNonneg a)
    (hx : x ∈ F8.closedChamber Q.M) : 0 ≤ form Q a x := by
  change 0 ≤ F8.CoxeterMatrix.geometricForm Q.M a x
  rw [F8.CH.form_eq_sum]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hx k))

theorem chamber_le {x y : Q.B →₀ ℝ}
    (hx : x ∈ F8.closedChamber Q.M) (hy : y ∈ F8.closedChamber Q.M) (v : Q.G) :
    form Q (vec Q v y) x ≤ form Q y x := by
  suffices H : ∀ n w, Q.cs.length w = n → form Q (vec Q w y) x ≤ form Q y x by
    exact H _ v rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl := Q.cs.length_eq_zero_iff.mp hw
    simp [vec,grp]
  | succ n ih =>
    intro w hw
    obtain ⟨i,hi⟩ := Q.cs.exists_rightDescent_of_ne_one (show w ≠ 1 by
      rintro rfl; rw [Q.cs.length_one] at hw; omega)
    let p := w * Q.cs.simple i
    have hp : Q.cs.length p + 1 = Q.cs.length w := Q.cs.isRightDescent_iff.mp hi
    have he : p * Q.cs.simple i = w := by dsimp [p]; rw [Q.cs.simple_mul_simple_cancel_right]
    have hnn := F8.nonneg_of_length_lt Q.cs p i (show Q.cs.length p < Q.cs.length (p * Q.cs.simple i) by
      rw [he]; omega)
    have hco := form_nonneg Q hnn hx
    have hval := ih p (by omega)
    rw [← he]
    change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs (p * Q.cs.simple i) y) x ≤ _
    rw [F16.Glue.geometricRepresentation_mul_apply,F16.Glue.geometricRepresentation_simple_apply,map_sub,map_smul]
    unfold form
    rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (hy i)) hco)).trans hval

theorem form_move (g : Q.G) (a b : Q.B →₀ ℝ) :
    form Q (vec Q g⁻¹ a) b = form Q a (vec Q g b) := by
  have h := F16.Glue.geometricForm_geometricRepresentation Q.cs g (vec Q g⁻¹ a) b
  change form Q (F16.CoxeterSystem.geometricRepresentation Q.cs g
    (F16.CoxeterSystem.geometricRepresentation Q.cs g⁻¹ a)) (vec Q g b) = _ at h
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h
  exact h.symm

/-- Two vectors on the same side of each reflecting hyperplane maximize their
pairing at the identity, including points on the hyperplanes. -/
theorem aligned_le {x y : Q.B →₀ ℝ}
    (h : ∀ a ∈ roots Q.cs, 0 ≤ form Q a x * form Q a y) (g : Q.G) :
    form Q (vec Q g y) x ≤ form Q y x := by
  obtain ⟨w,hw⟩ := F8.exists_mem_closedChamber Q.cs (x+y)
  have hboth (i : Q.B) : 0 ≤ form Q (simpleRoot i) (vec Q w x) ∧
      0 ≤ form Q (simpleRoot i) (vec Q w y) := by
    have hsum := hw i
    change 0 ≤ form Q (simpleRoot i) (grp Q w (x+y)) at hsum
    rw [map_add,map_add] at hsum
    have hs := h (vec Q w⁻¹ (simpleRoot i)) ⟨w⁻¹,i,rfl⟩
    rw [form_move,form_move] at hs
    rcases (mul_nonneg_iff.mp hs) with h | h
    · exact h
    · constructor <;> linarith [h.1,h.2]
  have hh := chamber_le Q (fun i => (hboth i).1) (fun i => (hboth i).2) (w*g*w⁻¹)
  have he : vec Q (w*g*w⁻¹) (vec Q w y) = vec Q w (vec Q g y) := by
    simp only [vec,grp,map_mul,Module.End.mul_apply,F16.Glue.geometricRepresentation_inv_apply_apply]
  rw [he] at hh
  simpa only [form,vec,grp,F16.Glue.geometricForm_geometricRepresentation] using hh

/-- Comparing two vectors under a point stabilizer only requires consistent
signs on the roots orthogonal to the fixed point. -/
theorem stabilizer_pairing_le (a x y : Q.B →₀ ℝ) (g : Q.G) (hg : vec Q g a = a)
    (h : ∀ r ∈ roots Q.cs, form Q r a = 0 → 0 ≤ form Q r x * form Q r y) :
    form Q (vec Q g y) x ≤ form Q y x := by
  classical
  letI := Fintype.ofFinite Q.G
  let root (p : Q.G × Q.B) := vec Q p.1 (simpleRoot p.2)
  let bound (r : Q.B →₀ ℝ) := (|form Q r x| + |form Q r y| + 1) / |form Q r a|
  let c : ℝ := 1 + ∑ p : Q.G × Q.B, bound (root p)
  have hb (p : Q.G × Q.B) : 0 ≤ bound (root p) := by dsimp [bound]; positivity
  have hc (p : Q.G × Q.B) : bound (root p) < c := by
    have hh := Finset.single_le_sum (f := fun j => bound (root j)) (fun j _ => hb j) (Finset.mem_univ p)
    dsimp only [c]
    linarith
  have halign : ∀ r ∈ roots Q.cs, 0 ≤ form Q r (c • a + x) * form Q r (c • a + y) := by
    intro r hr
    simp only [map_add,map_smul,smul_eq_mul]
    by_cases hzero : form Q r a = 0
    · simpa only [hzero,mul_zero,zero_add] using (h r hr hzero)
    obtain ⟨w,i,hw⟩ := hr
    have hh := hc (w,i)
    change bound (vec Q w (simpleRoot i)) < c at hh
    change vec Q w (simpleRoot i) = r at hw
    rw [hw] at hh
    have hs := (div_lt_iff₀ (abs_pos.mpr hzero)).mp hh
    rcases lt_or_gt_of_ne hzero with hneg | hpos
    · rw [abs_of_neg hneg] at hs
      apply mul_nonneg_of_nonpos_of_nonpos <;>
        linarith [le_abs_self (form Q r x),le_abs_self (form Q r y),abs_nonneg (form Q r x),abs_nonneg (form Q r y)]
    · rw [abs_of_pos hpos] at hs
      apply mul_nonneg <;>
        linarith [neg_abs_le (form Q r x),neg_abs_le (form Q r y),abs_nonneg (form Q r x),abs_nonneg (form Q r y)]
  have hh := aligned_le Q halign g
  have hx := F16.Glue.geometricForm_geometricRepresentation Q.cs g y a
  change form Q (vec Q g y) (vec Q g a) = form Q y a at hx
  rw [hg] at hx
  have hgy : vec Q g (c • a + y) = c • a + vec Q g y := by
    change grp Q g (c • a + y) = _
    rw [map_add,map_smul,show grp Q g a = a from hg]
  rw [hgy] at hh
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hh
  dsimp only [form] at hx
  change F16.CoxeterMatrix.geometricForm Q.M (vec Q g y) x ≤ _
  unfold form at hh
  rw [hx] at hh
  linarith

theorem vec_mul (g h : Q.G) (v : Q.B →₀ ℝ) :
    vec Q (g*h) v = vec Q g (vec Q h v) :=
  F16.Glue.geometricRepresentation_mul_apply Q.cs g h v

theorem reflection_shortens (w : Q.G) (k : Q.B)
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

theorem old_of_orthogonal_inversion {σ : Finset (AtomOf (CPFVtx Q.B))}
    (hs : σ ∈ Ublk Q F u 1 L b) (ho : IsBlockOrder Q L tb) (hz : IsBlockMin Q L b z)
    (w : Q.G) (k : Q.B) (hp : F8.IsNonneg (grp Q w (simpleRoot k)))
    (hn : F8.IsNonpos (grp Q z (grp Q w (simpleRoot k))))
    (hortho : ∀ a ∈ σ, ∀ x ∈ a.val,
      F16.CoxeterMatrix.geometricForm Q.M (grp Q w (simpleRoot k)) (lam Q x.root) = 0) :
    σ ∈ Kbefore Q F u 1 L tb b := by
  apply old_of_shorter_frame Q F u L tb b z hs ho hz (w * Q.cs.simple k * w⁻¹)
    (reflection_shortens Q z w k hp hn)
  intro a ha x hx
  have hc : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left (F44.Bridge.prod_mul_self Q.cs Q.chi false)
  have hf : grp Q (w * Q.cs.simple k * w⁻¹) (lam Q x.root) = lam Q x.root := by
    change F16.CoxeterSystem.geometricRepresentation Q.cs _ _ = _
    rw [F16.Glue.geometricRepresentation_conj_apply]
    have hh := hortho a ha x hx
    unfold grp at hh
    rw [hh]
    simp
  have hh := (F49.OptStab.fix_conj_iff Q.cs (cw Q) (w * Q.cs.simple k * w⁻¹) (xv Q.chi x.root)).2 hf
  simpa only [grp,hc] using hh

theorem frame_equations (hnf : IsNF Q L u 1) (hz : IsBlockMin Q L b z)
    {σ : Finset (AtomOf (CPFVtx Q.B))} (hs : σ ∈ Mblk Q F u 1 L b)
    (E : Q.B →₀ ℝ) (hE : ∀ g ∈ parabolic Q.cs ↑L, vec Q g E = E) :
    ∃ g ∈ parabolic Q.cs ↑L, let p := g*b*cw Q; let t := p⁻¹*u*p
      (∀ a ∈ σ, ∀ x ∈ a.val, vec Q t (lam Q x.root) = vec Q (jWord Q F) (lam Q x.root)) ∧
      vec Q t (vec Q z⁻¹ E) = vec Q z⁻¹ E := by
  classical
  obtain ⟨hk,g,hg,hsh⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hs).1
  obtain ⟨g₀,hg₀,hz₀⟩ := hz.1
  let s := g*b
  let p := s*cw Q
  let t := p⁻¹*u*p
  have hc : cw Q * cw Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi false
  have hci : (cw Q)⁻¹ = cw Q := inv_eq_of_mul_eq_one_left hc
  have hlam (a) : vec Q p (lam Q a) = vec Q s (xv Q.chi a) := by
    change vec Q (s*cw Q) (vec Q (cw Q) (xv Q.chi a)) = _
    rw [← vec_mul, mul_assoc,hc,mul_one]
  have hjlam (a) : vec Q p (vec Q (jWord Q F) (lam Q a)) =
        vec Q s (vec Q (complementWord Q F) (xv Q.chi a)) := by
    change vec Q (s*cw Q) (vec Q (jWord Q F) (vec Q (cw Q) _)) = _
    rw [← frame_complement Q F,hci,← vec_mul,← vec_mul,← vec_mul]
    simp only [mul_assoc]
  have ht (a) (ha : a ∈ σ) (x) (hx : x ∈ a.val) :
      vec Q t (lam Q x.root) = vec Q (jWord Q F) (lam Q x.root) := by
    have hx' : x ∈ underlying Q σ := Finset.mem_biUnion.mpr ⟨a,ha,hx⟩
    have hB := B_partner Q F u x (F16.cpf_face_subset_verts Q.cs Q.chi _ (cpf_union Q F u hk) hx')
      (nfree_excludes_N_label Q F u L b hs hx')
    have hp := sheet_at Q hsh (partner_mem Q F u hk hx')
    rw [hB.2,map_neg] at hp
    have he := neg_injective (hB.1.symm.trans hp)
    apply F16.Glue.geometricRepresentation_apply_injective Q.cs p
    change vec Q p (vec Q t _) = vec Q p (vec Q (jWord Q F) _)
    rw [← vec_mul,show p*t = u*p by dsimp [t]; group, vec_mul,hlam,hjlam]
    exact (congrArg (vec Q u) (hsh a ha x hx).symm).trans he
  have hpz : p = (g*g₀⁻¹)*z := by dsimp [p,s]; rw [hz₀]; group
  have hEq : vec Q z⁻¹ E = vec Q p⁻¹ E := by
    rw [hpz,mul_inv_rev,vec_mul]
    have hgg : (g*g₀⁻¹)⁻¹ ∈ parabolic Q.cs ↑L :=
      (parabolic Q.cs ↑L).inv_mem ((parabolic Q.cs ↑L).mul_mem hg ((parabolic Q.cs ↑L).inv_mem hg₀))
    rw [hE _ hgg]
  refine ⟨g,hg,ht,?_⟩
  change vec Q t (vec Q z⁻¹ E) = vec Q z⁻¹ E
  rw [hEq,← vec_mul,show t*p⁻¹ = p⁻¹*u by dsimp [t]; group,vec_mul,hE u hnf.2.1]

end U04Aux

namespace U09b2Aux

open F16.Glue

variable (Q : CoxFactor)

theorem pair_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x :=
  geometricForm_comm _ _

theorem group_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) :=
  geometricRepresentation_mul_apply Q.cs v w x

theorem colour_sum (d : Bool) (s : Finset Q.B) (hs : ∀ i ∈ s, Q.chi.colour i = d)
    (comm : (↑s : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) (x : Q.B →₀ ℝ) :
    grp Q (s.noncommProd Q.cs.simple comm) x =
    x - ∑ i ∈ s, (2 * bf Q x (simpleRoot i)) • simpleRoot i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [grp]
  | @insert j s hj ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hj, group_mul, ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))]
    rw [grp, geometricRepresentation_simple_apply, Finset.sum_insert hj]
    have horth (i : Q.B) (hi : i ∈ s) :
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 :=
      geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (fun e => hj (e ▸ hi))
        ((hs j (Finset.mem_insert_self ..)).trans (hs i (Finset.mem_insert_of_mem hi)).symm)
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, Finset.sum_congr rfl
      (fun i hi => show (2 * bf Q x (simpleRoot i)) *
        F16.CoxeterMatrix.geometricForm Q.M (simpleRoot j) (simpleRoot i) = 0 by rw [horth i hi, mul_zero]),
      Finset.sum_const_zero, sub_zero]
    rw [geometricForm_comm (simpleRoot j) x]
    unfold bf
    abel

theorem colour_act (d : Bool) (x : Q.B →₀ ℝ) (i : Q.B) :
    grp Q (Q.chi.prod d) x i =
      x i - (if Q.chi.colour i = d then 2 * bf Q x (simpleRoot i) else 0) := by
  classical
  let s := Finset.univ.filter (fun j : Q.B => Q.chi.colour j = d)
  have e : grp Q (Q.chi.prod d) x = x - ∑ j ∈ s, (2 * bf Q x (simpleRoot j)) • simpleRoot j :=
    colour_sum Q d s (fun j hj => (Finset.mem_filter.mp hj).2) _ x
  rw [e]
  dsimp [s]
  simp [simpleRoot, Finsupp.single_apply, Finsupp.smul_apply,
    Finset.sum_ite_eq', mul_ite]

theorem colour_invol (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  let s := Finset.univ.filter (fun i : Q.B => Q.chi.colour i = d)
  have gen (t : Finset Q.B) (hc : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple)) :
      t.noncommProd Q.cs.simple hc * t.noncommProd Q.cs.simple hc = 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have ht : (↑t : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
        fun a ha b hb => hc (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)
      have hc' : Commute (Q.cs.simple i) (t.noncommProd Q.cs.simple ht) := by
        apply Finset.noncommProd_induction
        · exact fun _ _ => Commute.mul_right
        · exact Commute.one_right _
        · exact fun j hj => hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun e => hi (e ▸ hj))
      calc
        _ = (Q.cs.simple i * Q.cs.simple i) * (t.noncommProd Q.cs.simple ht * t.noncommProd Q.cs.simple ht) := by
          rw [mul_assoc, ← mul_assoc (t.noncommProd _ ht), ← hc'.eq]; group
        _ = 1 := by rw [ih, Q.cs.simple_mul_simple_self, one_mul]
  exact gen s _

theorem lam_pair (a : Q.B →₀ ℝ) (i : Q.B) :
    bf Q (lam Q a) (simpleRoot i) = (if Q.chi.colour i = true then 1 else -1) * a i / 2 := by
  let y := lam Q a
  have hw : grp Q (Q.chi.prod false) y = xv Q.chi a := by
    change grp Q _ (grp Q _ _) = _
    rw [← group_mul, cw, colour_invol]; simp [grp]
  have h := congrArg (fun x : Q.B →₀ ℝ => x i) ((F16.one_sub_cox_bijective Q.cs Q.chi).2 a)
  change (xv Q.chi a) i - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi a) i = a i at h
  rw [group_mul] at h
  change (xv Q.chi a) i - grp Q (Q.chi.prod true) y i = a i at h
  rw [← hw, colour_act, colour_act] at h
  change bf Q y _ = _
  cases hi : Q.chi.colour i <;> simp [hi] at h ⊢ <;> linarith

theorem pair_ext {x y : Q.B →₀ ℝ} (h : ∀ i, bf Q x (simpleRoot i) = bf Q y (simpleRoot i)) : x = y := by
  have e : F16.CoxeterMatrix.geometricForm Q.M x = F16.CoxeterMatrix.geometricForm Q.M y :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext h
  by_contra hn
  have hp := geometricForm_pos Q.cs (x - y) (sub_ne_zero.mpr hn)
  rw [show F16.CoxeterMatrix.geometricForm Q.M (x - y) = 0 by rw [map_sub, e, sub_self]] at hp
  exact lt_irrefl 0 hp

theorem omega_exists (m : Q.B) : ∃ x, IsOmega Q m x := by
  refine ⟨((if Q.chi.colour m = true then 2 else -2 : ℝ)) • lam Q (simpleRoot m), ?_⟩
  intro i
  unfold bf
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ * bf Q _ _ = _
  rw [lam_pair]
  by_cases hi : i = m
  · subst i; cases hc : Q.chi.colour m <;> simp [hc, simpleRoot] <;> norm_num
  · simp [simpleRoot, Finsupp.single_apply, hi, Ne.symm hi]

theorem omega_pair (i : Q.B) (x : Q.B →₀ ℝ) : bf Q x (omegaV Q i) = x i := by
  rw [pair_comm]
  have e : F16.CoxeterMatrix.geometricForm Q.M (omegaV Q i) = Finsupp.lapply (R := ℝ) i := by
    apply (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).ext
    intro j
    change bf Q (omegaV Q i) (simpleRoot j) = (simpleRoot j : Q.B →₀ ℝ) i
    rw [omegaV_spec Q i (omega_exists Q i) j]
    simp [simpleRoot, Finsupp.single_apply]
  exact LinearMap.congr_fun e x

theorem simple_fix (i : Q.B) (x : Q.B →₀ ℝ) :
    grp Q (Q.cs.simple i) x = x ↔ bf Q x (simpleRoot i) = 0 := by
  rw [grp, geometricRepresentation_simple_apply, ← geometricForm_comm x (simpleRoot i)]
  simp [bf, simpleRoot_ne_zero, sub_eq_self]

theorem expand_pair (x y : Q.B →₀ ℝ) :
    bf Q x y = ∑ i, y i * bf Q x (simpleRoot i) := by
  have e : ∑ i, (y i) • (simpleRoot i : Q.B →₀ ℝ) = y := by
    exact (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr y
  conv_lhs => rw [← e]
  simp [bf, map_sum, smul_eq_mul]

end U09b2Aux

namespace U09b3Aux

variable (Q : CoxFactor)

theorem mul_apply (u v : Q.G) (x : Q.B →₀ ℝ) :
    grp Q (u * v) x = grp Q u (grp Q v x) :=
  F16.Glue.geometricRepresentation_mul_apply _ _ _ _

theorem one_apply (x : Q.B →₀ ℝ) : grp Q 1 x = x :=
  F16.Glue.geometricRepresentation_one_apply _ _

noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

theorem prod_sq (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 :=
  F50.LemmaD.prod_mul_self_eq Q.chi d

theorem outside (d : Bool) (i : Q.B) (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) :
    col Q d x i = x i :=
  F61.RankApi.IndepAux.prodX_coord_other Q.cs Q.chi d x hi

theorem xv_eqn (x : Q.B →₀ ℝ) :
    xv Q.chi x - grp Q (Q.chi.prod true * Q.chi.prod false) (xv Q.chi x) = x :=
  (F16.one_sub_cox_bijective Q.cs Q.chi).2 x

theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : col Q d (col Q d x) = x := by
  rw [← mul_apply, prod_sq, one_apply]

/-- In the frame coordinates, the defining equation for the vertex point is a difference of colour actions. -/
theorem lam_equation (x : Q.B →₀ ℝ) :
    col Q false (lam Q x) - col Q true (lam Q x) = x := by
  unfold lam cw
  rw [col_col]
  simpa only [mul_apply] using xv_eqn Q x

theorem lam_unique (a y : Q.B →₀ ℝ) (h : col Q false y - col Q true y = a) :
    lam Q a = y := by
  have he := (lam_equation Q a).trans h.symm
  let d := lam Q a - y
  have hd : col Q false d = col Q true d := by
    dsimp [d]
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_add_eq_add.mp he |> fun e => by
      apply sub_eq_sub_iff_add_eq_add.mpr
      simpa [add_comm, add_left_comm, add_assoc] using e
  have hzero := F16.Glue.lemma0_fix Q.cs Q.chi d (by
    change grp Q (_ * _) d = d
    rw [mul_apply, hd, col_col])
  exact sub_eq_zero.mp hzero

theorem lam_cKb (F : Refl) (x : Q.B →₀ ℝ) :
    lam Q (cKb Q F x) = - col Q (match F with | .S => false | .SR => true) (lam Q x) := by
  apply lam_unique
  cases F <;> simp only [cKb, cK, map_neg]
  · change -(col Q false (col Q false _)) - -(col Q true (col Q false _)) = col Q true x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel
  · change -(col Q false (col Q true _)) - -(col Q true (col Q true _)) = col Q false x
    conv_rhs => rw [← lam_equation Q x]
    simp only [map_sub, col_col]
    abel

/-- Taking one colour of simple-root coordinates in the frame equation computes the average weight. -/
theorem Mv_eq (F : Refl) (a : Q.B →₀ ℝ) : Mv Q F a = lamFix Q F a := by
  classical
  have he := lam_equation Q a
  unfold Mv lamFix
  rw [lam_cKb]
  ext i
  have ei := congrArg (fun v : Q.B →₀ ℝ => v i) he
  simp only [Finsupp.sub_apply] at ei
  cases hc : Q.chi.colour i with
  | false =>
    have hd := outside Q true i (by simp [hc]) (lam Q a)
    cases F <;> unfold partJ InJ epsJ <;> simp [hc, Finsupp.smul_apply, smul_eq_mul, hd] at ei ⊢
    linarith
  | true =>
    have hd := outside Q false i (by simp [hc]) (lam Q a)
    cases F <;> unfold partJ InJ epsJ <;> simp [hc, Finsupp.smul_apply, smul_eq_mul, hd] at ei ⊢
    linarith

noncomputable def sheetV (w : Q.G) (a : Q.B →₀ ℝ) : CPFVtx Q.B :=
  ⟨a, grp Q w (xv Q.chi a)⟩

def NLabel (F : Refl) (a : Q.B →₀ ℝ) : Prop :=
  ∃ i, InJ Q F i ∧ a = -simpleRoot i

theorem no_neg_simple (i j : Q.B) : simpleRoot i ≠ -simpleRoot j := by
  intro h
  have e := congrArg (fun x : Q.B →₀ ℝ => x j) h
  change (simpleRoot i) j = -((simpleRoot j) j) at e
  rw [F16.Glue.simpleRoot_apply_self] at e
  by_cases hij : i = j
  · subst i
    rw [F16.Glue.simpleRoot_apply_self] at e
    linarith
  · simp [simpleRoot, Ne.symm hij] at e

theorem dact_id (v : CPFVtx Q.B) : F18.dact 1 v = v := by
  cases v
  simp [F18.dact, Finsupp.mapDomain_id]

theorem root_N (F : Refl) (u : Q.G) (v : CPFVtx Q.B) (h : NLabel Q F v.root) :
    (pieceT Q (some F) u 1 v).root = v.root := by
  obtain ⟨i, hi, hv⟩ := h
  unfold pieceT
  rw [Function.comp_apply, Function.comp_apply, dact_id]
  cases F with
  | S =>
    change Sphi Q.chi v.root = _
    unfold Sphi
    exact ite_eq_left ⟨i, hi, hv⟩
  | SR =>
    change Sphi Q.chi (Rphi Q.chi v.root) = _
    have h₁ : ¬ ∃ j, Q.chi.colour j = false ∧ v.root = simpleRoot j := by
      rintro ⟨j, _, hj⟩
      exact no_neg_simple Q j i (hj.symm.trans hv)
    have hr : Rphi Q.chi v.root = simpleRoot i := by
      rw [Rphi, ite_eq_right h₁, ite_eq_left ⟨i, hi, hv⟩, hv, neg_neg]
    have h₂ : ¬ ∃ j, Q.chi.colour j = false ∧ simpleRoot i = -simpleRoot j := by
      rintro ⟨j, _, hj⟩
      exact no_neg_simple Q i j hj
    rw [hr, Sphi, ite_eq_right h₂, ite_eq_left ⟨i, hi, Or.inl rfl⟩, hv]

theorem atom_mem {F : Refl} {u b : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (h : {A} ∈ Ublk Q F u 1 L b) : A.val ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
  classical
  have hp := (Finset.mem_filter.mp h).1
  change {A} ∈ orbitC _ _ at hp
  have hm := Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1 (Finset.mem_singleton_self A)
  obtain ⟨s, hs, eq⟩ := Finset.mem_map.mp hm
  exact (congrArg AtomOf.val eq) ▸ hs

theorem stays {F : Refl} {u b : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (h : {A} ∈ Ublk Q F u 1 L b) {v : CPFVtx Q.B} (hv : v ∈ A.val) :
    pieceT Q (some F) u 1 v ∈ A.val := by
  classical
  exact (atoms_spec _ _ _ (atom_mem Q h)).2.2 ▸ Finset.mem_image_of_mem _ hv

/-- An N-labelled vertex in an atom forces the entire atom to be its singleton, excluded at a core block. -/
theorem off_N {F : Refl} {u b z : Q.G} {L : Finset Q.B} {A : AtomOf (CPFVtx Q.B)}
    (hcore : IsCoreBlock Q F u 1 L b z) (h : {A} ∈ Ublk Q F u 1 L b)
    {v : CPFVtx Q.B} (hv : v ∈ A.val) : ¬ NLabel Q F v.root := by
  classical
  intro hn
  let T := pieceT Q (some F) u 1
  let Y := cpf Q.cs Q.chi
  have hm := atom_mem Q h
  have hY := (atoms_spec _ _ _ hm).1
  have hfix : T v = v :=
    cpf_root_injOn _ _ _ hY _ (stays Q h hv) _ hv (root_N Q F u v hn)
  have hsing : ({v} : Finset _) = A.val :=
    (Finset.mem_filter.mp hm).2.2.2 {v}
      ((cpf_isComplex _ _).2 _ hY _ (Finset.singleton_subset_iff.mpr hv))
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)
      (by change Finset.image T {v} = {v}; simp [hfix])
  have ha : IsNAtom Q F A := by
    refine ⟨⟨v, hv⟩, ?_⟩
    intro x hx
    rw [← hsing, Finset.mem_singleton] at hx
    exact hx ▸ hn
  have hh : A ∈ Ablk Q F u 1 L b :=
    Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨{A}, h, Finset.mem_singleton_self _⟩, ha⟩
  simp [hcore.1] at hh

theorem singleton_build (F : Refl) (u b g : Q.G) (L : Finset Q.B)
    (hg : g ∈ parabolic Q.cs ↑L) (a : Q.B →₀ ℝ) (ha : a ∈ aPos Q.cs)
    (hT : pieceT Q (some F) u 1 (sheetV Q (g * b) a) = sheetV Q (g * b) a) :
    ∃ C, IsFFixed Q C ∧ HasRoot Q C a ∧ {C} ∈ Ublk Q F u 1 L b ∧ InSheet Q (g * b) {C} := by
  classical
  let v := sheetV Q (g * b) a
  let C : AtomOf (CPFVtx Q.B) := ⟨{v}⟩
  have hY : {v} ∈ cpf Q.cs Q.chi :=
    (singleton_mem_cpf _ _ _).mpr ⟨ha, g * b, rfl⟩
  have hm : {v} ∈ atoms (cpf Q.cs Q.chi) (pieceT Q (some F) u 1) := by
    apply Finset.mem_filter.mpr
    refine ⟨hY, Finset.singleton_nonempty _, ?_, ?_⟩
    · simpa only [Finset.image_singleton, Finset.singleton_inj] using hT
    · intro t _ ht hne _
      exact Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr (by
        obtain ⟨x, hx⟩ := hne
        exact (Finset.mem_singleton.mp (ht hx)) ▸ hx))
  have hsheet : InSheet Q (g * b) {C} := by
    intro A hA x hx
    obtain rfl := Finset.mem_singleton.mp hA
    obtain rfl := Finset.mem_singleton.mp hx
    rfl
  refine ⟨C, by simp [IsFFixed, C], ⟨v, Finset.mem_singleton_self _, rfl⟩, ?_, hsheet⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ?_), ?_⟩,
    g, hg, hsheet⟩
  · exact Finset.mem_map.mpr ⟨{v}, hm, rfl⟩
  · simpa [C] using hY

end U09b3Aux

open U09b2Aux

variable (Q : CoxFactor)

open U04Aux

theorem q_simple (L : Finset Q.B) (z : Q.G) (i : Q.B) :
    bf Q (qv Q L z) (simpleRoot i) =
      ∑ k, (grp Q z (simpleRoot i)) k * (if k ∈ L then 0 else 1) := by
  classical
  change bf Q (grp Q z⁻¹ (eL Q L)) _ = _
  rw [show bf Q (grp Q z⁻¹ (eL Q L)) (simpleRoot i) =
    bf Q (eL Q L) (grp Q z (simpleRoot i)) from form_move Q z _ _,
    expand_pair]
  simp_rw [eL_pair Q L (omega_exists Q)]

theorem no_descent_pos (z : Q.G) (i : Q.B) (h : ¬ DR Q z i) :
    F8.IsNonneg (grp Q z (simpleRoot i)) := by
  apply F8.nonneg_of_length_lt Q.cs
  unfold DR at h
  rcases Q.cs.length_mul_simple z i with e | e <;> omega

theorem minimum_left_pos (L : Finset Q.B) (b z : Q.G) (hz : IsBlockMin Q L b z)
    {k : Q.B} (hk : k ∈ L) : F8.IsNonneg (grp Q z⁻¹ (simpleRoot k)) := by
  apply no_descent_pos
  intro hd
  change Q.cs.length (z⁻¹ * Q.cs.simple k) < Q.cs.length z⁻¹ at hd
  have hh : Q.cs.length (Q.cs.simple k * z) < Q.cs.length z := by
    rw [← Q.cs.length_inv (Q.cs.simple k * z),mul_inv_rev,Q.cs.inv_simple,← Q.cs.length_inv z]
    exact hd
  obtain ⟨g,hg,hzg⟩ := hz.1
  have hle : kap Q L b ≤ Q.cs.length (Q.cs.simple k * z) := Nat.sInf_le
    ⟨Q.cs.simple k * g, Subgroup.mul_mem _ (F16.Glue.simple_mem_parabolic Q.cs hk) hg,
      by rw [hzg]; group⟩
  rw [← hz.2] at hle
  omega

open U09b3Aux

theorem core_excludes_fixed_weight (F : Refl) (u : Q.G) (L : Finset Q.B)
    (b z : Q.G) (hc : IsCoreBlock Q F u 1 L b z) {j : Q.B} (hj : InJ Q F j)
    (g : Q.G) (hg : g ∈ parabolic Q.cs ↑L) :
    let p := g*b*cw Q
    grp Q (p⁻¹*u*p) (omegaV Q j) ≠ omegaV Q j := by
  classical
  let a : Q.B →₀ ℝ := -simpleRoot j
  let s := g*b
  let p := s*cw Q
  let w := p⁻¹*u*p
  change grp Q w (omegaV Q j) ≠ omegaV Q j
  intro hw
  let c : ℝ := -(if Q.chi.colour j = true then 1 else -1) / 2
  have hl : lam Q a = c • omegaV Q j := by
    apply pair_ext Q
    intro i
    rw [lam_pair]
    unfold bf
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    change _ = c * bf Q (omegaV Q j) (simpleRoot i)
    rw [omegaV_spec Q j (omega_exists Q j) i]
    by_cases hi : i = j
    · subst i; simp [a,c,F16.Glue.simpleRoot_apply_self]
    · simp [a,c,simpleRoot,Finsupp.single_apply,hi,Ne.symm hi]
  have hw' : grp Q w (lam Q a) = lam Q a := by rw [hl,map_smul,hw]
  let v := sheetV Q s a
  have hpt : grp Q p (lam Q a) = v.pt := by
    change grp Q (s*cw Q) (grp Q (cw Q) (xv Q.chi a)) = grp Q s (xv Q.chi a)
    rw [← group_mul,mul_assoc,show cw Q*cw Q = 1 from F44.Bridge.prod_mul_self Q.cs Q.chi false,mul_one]
  have hu : grp Q u v.pt = v.pt := by
    rw [← hpt,← group_mul,show u*p = p*w by dsimp [w]; group,group_mul,hw']
  have ha : a ∈ aPos Q.cs := F44.Vert.neg_simpleRoot_mem_aPos Q.cs j
  have hv : v ∈ verts (cpf Q.cs Q.chi) := F16.cpf_face_subset_verts Q.cs Q.chi _
    ((singleton_mem_cpf _ _ _).2 ⟨ha,s,rfl⟩) (Finset.mem_singleton_self v)
  have hy := F44.Vert.act_mem_verts Q.cs Q.chi u hv
  have hr : (pieceT Q (some F) u 1 v).root = v.root := fixed_N_label Q F u j hj v rfl
  have hp : (pieceT Q (some F) u 1 v).pt = grp Q u v.pt := by
    change (Fx Q.chi F (act Q.cs u (dact 1 v))).pt = _
    rw [dact_id]
    cases F with
    | S =>
      change (Sx Q.chi _).pt = _
      rw [F44.sx_eq Q.cs Q.chi _ hy,if_pos ⟨j,hj,rfl⟩]; rfl
    | SR =>
      change (SRx Q.chi _).pt = _
      rw [(F44.rx_eq Q.cs Q.chi (F44.levels_L1 Q) _ hy).2,if_pos ⟨j,hj,rfl⟩]; rfl
  have he : pieceT Q (some F) u 1 v = v := by
    cases e : pieceT Q (some F) u 1 v with
    | mk r y =>
      rw [e] at hr hp
      exact congrArg₂ CPFVtx.mk hr (hp.trans hu)
  obtain ⟨A,_,⟨x,hx,hroot⟩,hA,_⟩ := singleton_build Q F u b g L hg a ha he
  exact off_N Q hc hA hx ⟨j,hj,hroot⟩

theorem fixer_of_root_condition (U : Submodule ℝ (Q.B →₀ ℝ)) (v : Q.B →₀ ℝ)
    (t : Q.G) (ht : ∀ y ∈ U, grp Q t y = y)
    (hr : ∀ r ∈ roots Q.cs, (∀ y ∈ U, bf Q r y = 0) → bf Q r v = 0) :
    grp Q t v = v := by
  obtain ⟨a,ha,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  have hz (r) (h : r ∈ roots Q.cs) (h0 : bf Q r a = 0) : bf Q r v = 0 := by
    apply hr r h
    obtain ⟨w,i,e⟩ := h
    let f := w*Q.cs.simple i*w⁻¹
    have hact (y : Q.B →₀ ℝ) : grp Q f y = y - (2 * bf Q r y) • r := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple i*w⁻¹) y = _
      rw [F16.Glue.geometricRepresentation_conj_apply,e]
      rfl
    have hh := hgen f ⟨w,i,rfl⟩ (by change grp Q f a = a; rw [hact,h0]; simp)
    intro y hy
    have he := hh y hy
    change grp Q f y = y at he
    rw [hact,sub_eq_self] at he
    have hmul := (smul_eq_zero.mp he).resolve_right (F16.Glue.root_ne_zero Q.cs ⟨w,i,e⟩)
    linarith
  have hle := stabilizer_pairing_le Q a (-v) v t (ht a ha) (by
    intro r h hh
    change 0 ≤ bf Q r (-v) * bf Q r v
    rw [hz r h hh,mul_zero])
  change bf Q (grp Q t v) (-v) ≤ bf Q v (-v) at hle
  have norm := F16.Glue.geometricForm_geometricRepresentation Q.cs t v v
  change bf Q (grp Q t v) (grp Q t v) = bf Q v v at norm
  by_contra hne
  have hpos := F16.Glue.geometricForm_pos Q.cs _ (sub_ne_zero.mpr hne)
  change 0 < bf Q (grp Q t v - v) (grp Q t v - v) at hpos
  have hc := pair_comm Q v (grp Q t v)
  unfold bf at hpos hle norm hc
  simp only [map_sub,LinearMap.sub_apply,map_neg] at hpos hle
  linarith

def FaceWall : Prop :=
  ∀ (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (j : Q.B) (q : Q.B →₀ ℝ),
    T ∈ gammaC Q.chi → (∀ a ∈ T, a j = 0) →
    (∀ r ∈ positiveRoots Q.cs, (∀ a ∈ T, bf Q r (lam Q a) = 0) → 0 ≤ bf Q r q) →
    0 < bf Q q (simpleRoot j) →
    ∀ r ∈ roots Q.cs, (∀ a ∈ T, bf Q r (lam Q a) = 0) → bf Q r q = 0 → r j = 0

def ClusterFlat : Prop :=
  ∀ (Q : CoxFactor) (T : Finset (Q.B →₀ ℝ)) (j : Q.B),
    T ∈ gammaC Q.chi → (∀ a ∈ T, a j = 0) →
    ∀ y : Q.B →₀ ℝ, (∀ a ∈ T, bf Q y (lam Q a) = 0) → y j = 0 →
      y ∈ Submodule.span ℝ {r | r ∈ roots Q.cs ∧ (∀ a ∈ T, bf Q r (lam Q a) = 0) ∧ r j = 0}

theorem negative_weight (j : Q.B) :
    lam Q (-simpleRoot j) = (-(if Q.chi.colour j = true then 1 else -1 : ℝ) / 2) • omegaV Q j := by
  apply pair_ext Q
  intro i
  rw [lam_pair]
  unfold bf
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change _ = _ * bf Q (omegaV Q j) (simpleRoot i)
  rw [omegaV_spec Q j (omega_exists Q j) i]
  by_cases hi : i = j
  · subst i; simp [F16.Glue.simpleRoot_apply_self]
  · simp [simpleRoot,Finsupp.single_apply,hi,Ne.symm hi]

theorem perp_negative (r : Q.B →₀ ℝ) (j : Q.B) :
    bf Q r (lam Q (-simpleRoot j)) = 0 ↔ r j = 0 := by
  rw [negative_weight]
  change F16.CoxeterMatrix.geometricForm Q.M r (_ • _) = 0 ↔ _
  rw [map_smul,smul_eq_mul]
  change _ * bf Q r (omegaV Q j) = 0 ↔ _
  rw [omega_pair]
  cases h : Q.chi.colour j <;> norm_num

theorem extend_negative (T : Finset (Q.B →₀ ℝ)) (j : Q.B) (hT : T ∈ gammaC Q.chi)
    (hzero : ∀ v ∈ T, v j = 0) : insert (-simpleRoot j) T ∈ gammaC Q.chi := by
  classical
  obtain ⟨hpos,hcompat⟩ := (F44.Bridge.mem_gammaC_iff _ _).mp hT
  have hneg := F44.Vert.neg_simpleRoot_mem_aPos Q.cs j
  have ap (x) (hx : x ∈ T) : x ∈ aPos Q.cs := ((F16.CpfApi.mem_gammaC_iff Q.chi T).mp hT).1 hx
  have hsimp (x) (hx : x ∈ T) : Compat Q.chi (-simpleRoot j) x :=
    ⟨0,j,rfl,by simpa using hzero x hx⟩
  apply (F44.Bridge.mem_gammaC_iff _ _).mpr
  constructor
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hneg
    · exact ap a ha
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with e | hb
      · exact (hab e.symm).elim
      · exact hsimp b hb
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (F44.Bridge.compat_symm Q.cs Q.irr Q.chi hneg (hpos ha) (Ne.symm hab)).mp (hsimp a ha)
      · exact hcompat a ha b hb hab

theorem cluster_fixed_span (T : Finset (Q.B →₀ ℝ)) (hT : T ∈ gammaC Q.chi) :
    ∃ w : Q.G, ∀ y, grp Q w y = y ↔ y ∈ Submodule.span ℝ (lam Q '' (↑T : Set (Q.B →₀ ℝ))) := by
  obtain ⟨w,hw⟩ := (F72.full_face_fix Q.cs Q.irr Q.chi T hT).2
  let c := cw Q
  let P := Submodule.span ℝ (xv Q.chi '' (↑T : Set (Q.B →₀ ℝ)))
  have hP (x) : x ∈ P ↔ grp Q w x = x := by
    dsimp only [P]
    rw [← hw]
    change grp Q w x - x = 0 ↔ _
    exact sub_eq_zero
  have hmap : P.map (grp Q c) = Submodule.span ℝ (lam Q '' (↑T : Set (Q.B →₀ ℝ))) := by
    rw [show P = Submodule.span ℝ (xv Q.chi '' (↑T : Set (Q.B →₀ ℝ))) from rfl,
      Submodule.map_span,Set.image_image]
    rfl
  refine ⟨c*w*c⁻¹,fun y => ?_⟩
  rw [← hmap]
  constructor
  · intro hy
    have e := congrArg (grp Q c⁻¹) hy
    change grp Q c⁻¹ (grp Q (c*w*c⁻¹) y) = grp Q c⁻¹ y at e
    rw [group_mul,group_mul,show ∀ x, grp Q c⁻¹ (grp Q c x) = x from
      F16.Glue.geometricRepresentation_inv_apply_apply Q.cs c] at e
    exact ⟨grp Q c⁻¹ y,(hP _).2 e,grp_inv_apply Q c y⟩
  · rintro ⟨x,hx,rfl⟩
    rw [group_mul,group_mul]
    change grp Q c (grp Q w (grp Q c⁻¹ (grp Q c x))) = _
    rw [show grp Q c⁻¹ (grp Q c x) = x from F16.Glue.geometricRepresentation_inv_apply_apply _ _ _,(hP _).1 hx]

theorem cluster_flat : ClusterFlat := by
  classical
  intro Q T j hT hTj y hy hyj
  let f := insert (-simpleRoot j) T
  let P := Submodule.span ℝ (lam Q '' (↑f : Set (Q.B →₀ ℝ)))
  let K := Submodule.span ℝ {r | r ∈ roots Q.cs ∧ (∀ v ∈ T, bf Q r (lam Q v) = 0) ∧ r j = 0}
  obtain ⟨w,hw⟩ := cluster_fixed_span Q f (extend_negative Q T j hT hTj)
  have hP (r : Q.B →₀ ℝ) :
      (∀ v ∈ P, bf Q r v = 0) ↔ (∀ v ∈ T, bf Q r (lam Q v) = 0) ∧ r j = 0 := by
    constructor
    · intro h
      constructor
      · intro v hv
        exact h _ (Submodule.subset_span ⟨v,Finset.mem_insert_of_mem hv,rfl⟩)
      · exact (perp_negative Q r j).1 (h _ (Submodule.subset_span ⟨_,Finset.mem_insert_self _ _,rfl⟩))
    · rintro ⟨h,hj⟩
      suffices P ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from fun v hv => this hv
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact (perp_negative Q r j).2 hj
      · exact h v hv
  have horth (v : Q.B →₀ ℝ) (hv : ∀ r ∈ K, bf Q r v = 0) : bf Q y v = 0 := by
    apply (hP y).2 ⟨hy,hyj⟩
    apply (hw _).1
    apply fixer_of_root_condition Q P v w (fun x hx => (hw x).2 hx)
    intro r hr hh
    exact hv r (Submodule.subset_span ⟨hr,(hP r).1 hh⟩)
  change y ∈ K
  rw [← F73.RootApi.orthogonal_orthogonal Q.cs K]
  exact fun v hv => (pair_comm Q v y).trans (horth v hv)

theorem generic_for_labels (T : Finset (Q.B →₀ ℝ)) :
    ∃ a : Q.B →₀ ℝ, ∀ r ∈ roots Q.cs, bf Q r a = 0 ↔ ∀ v ∈ T, bf Q r (lam Q v) = 0 := by
  let U := Submodule.span ℝ (lam Q '' (↑T : Set (Q.B →₀ ℝ)))
  obtain ⟨a,ha,hgen⟩ := F49.OptStab.exists_generic Q.cs U
  refine ⟨a,fun r hr => ⟨?_,?_⟩⟩
  · intro he v hv
    obtain ⟨w,i,hw⟩ := hr
    let t := w*Q.cs.simple i*w⁻¹
    have hact (x : Q.B →₀ ℝ) : grp Q t x = x - (2 * bf Q r x) • r := by
      change F16.CoxeterSystem.geometricRepresentation Q.cs (w*Q.cs.simple i*w⁻¹) _ = _
      rw [F16.Glue.geometricRepresentation_conj_apply,hw]
      rfl
    have hh := hgen t ⟨w,i,rfl⟩ (by change grp Q t a = a; rw [hact,he]; simp)
    have h := hh (lam Q v) (Submodule.subset_span ⟨v,hv,rfl⟩)
    change grp Q t _ = _ at h
    rw [hact,sub_eq_self] at h
    have hz := (smul_eq_zero.mp h).resolve_right (F16.Glue.root_ne_zero Q.cs ⟨w,i,hw⟩)
    linarith
  · intro h
    suffices U ≤ LinearMap.ker (F16.CoxeterMatrix.geometricForm Q.M r) from this ha
    exact Submodule.span_le.mpr (by rintro _ ⟨v,hv,rfl⟩; exact h v hv)

theorem chamber_min (a : Q.B →₀ ℝ) :
    ∃ w : Q.G, grp Q w a ∈ F8.closedChamber Q.M ∧
      ∀ i, bf Q (grp Q w a) (simpleRoot i) = 0 → F8.IsNonneg (grp Q w⁻¹ (simpleRoot i)) := by
  classical
  letI := Fintype.ofFinite Q.G
  let S := Finset.univ.filter (fun w : Q.G => grp Q w a ∈ F8.closedChamber Q.M)
  obtain ⟨v,hv⟩ := F8.exists_mem_closedChamber Q.cs a
  have hne : S.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  obtain ⟨w,hw,hwmin⟩ := Finset.exists_min_image S Q.cs.length hne
  have hc := (Finset.mem_filter.mp hw).2
  refine ⟨w,hc,fun i hi => no_descent_pos Q w⁻¹ i ?_⟩
  intro hd
  have hfix := (simple_fix Q i _).2 hi
  have hwin : Q.cs.simple i*w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [group_mul,hfix]; exact hc⟩
  have hle := hwmin _ hwin
  change Q.cs.length (w⁻¹ * Q.cs.simple i) < Q.cs.length w⁻¹ at hd
  rw [← Q.cs.length_inv (Q.cs.simple i * w),mul_inv_rev,Q.cs.inv_simple,← Q.cs.length_inv w] at hle
  omega

theorem coord_in_frame (w : Q.G) (r : Q.B →₀ ℝ) (l : Q.B) :
    r l = ∑ i, grp Q w r i * grp Q w⁻¹ (simpleRoot i) l := by
  have he : ∑ i, grp Q w r i • simpleRoot i = grp Q w r :=
    (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).sum_repr _
  have h := congrArg (fun y => grp Q w⁻¹ y l) he
  simpa [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
    show grp Q w⁻¹ (grp Q w r) = r from F16.Glue.geometricRepresentation_inv_apply_apply _ _ _] using h.symm

theorem signed_zero_summand {f g : Q.B → ℝ} (hf : (∀ i, 0 ≤ f i) ∨ (∀ i, f i ≤ 0))
    (hg : ∀ i, 0 ≤ g i) (hh : ∑ i, f i*g i = 0) (i : Q.B) : f i*g i = 0 := by
  rcases hf with hp | hn
  · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i) (hg i))).mp hh i (Finset.mem_univ i)
  · have hn' : ∑ i, -(f i*g i) = 0 := by rw [Finset.sum_neg_distrib,hh,neg_zero]
    exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hn i) (hg i)))).mp hn' i (Finset.mem_univ _))

theorem faceWall_of_clusterFlat (flat : ClusterFlat) : FaceWall := by
  classical
  intro Q T j q hT hTj hdom hqp
  obtain ⟨a,hgeneric⟩ := generic_for_labels Q T
  obtain ⟨w,hch,hwallpos⟩ := chamber_min Q a
  let β (i : Q.B) := grp Q w⁻¹ (simpleRoot i)
  let c (r : Q.B →₀ ℝ) (i : Q.B) := grp Q w r i
  let wall (i : Q.B) := bf Q (grp Q w a) (simpleRoot i) = 0
  have hrβ (i) : β i ∈ roots Q.cs := ⟨w⁻¹,i,rfl⟩
  have hβ (i) (hi : wall i) : bf Q (β i) a = 0 := by
    change bf Q (grp Q w⁻¹ _) _ = _
    rw [show bf Q (grp Q w⁻¹ (simpleRoot i)) a = bf Q (simpleRoot i) (grp Q w a) from form_move Q w _ _,pair_comm]; exact hi
  have hsign (r) (hr : r ∈ roots Q.cs) : (∀ i, 0 ≤ c r i) ∨ (∀ i, c r i ≤ 0) :=
    (F8.root_nonneg_or_nonpos Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs w hr)).1
  have hcoords (r) (k) : r k = ∑ i, c r i * β i k := coord_in_frame Q w r k
  have hsupport (r) (hr : r ∈ roots Q.cs) (h0 : bf Q r a = 0) (i) (hi : c r i ≠ 0) : wall i := by
    have hw := F16.Glue.geometricForm_geometricRepresentation Q.cs w a r
    change bf Q (grp Q w a) (grp Q w r) = bf Q a r at hw
    rw [expand_pair Q _ (grp Q w r),pair_comm Q a r,h0] at hw
    have hnon (k) : 0 ≤ bf Q (grp Q w a) (simpleRoot k) := by rw [pair_comm]; exact hch k
    exact (mul_eq_zero.mp (signed_zero_summand Q (hsign r hr) hnon hw i)).resolve_left hi
  have hpositive (r) (hr : r ∈ positiveRoots Q.cs) (h0 : bf Q r a = 0) : ∀ i, 0 ≤ c r i := by
    rcases hsign r hr.1 with h | h
    · exact h
    · exfalso
      apply F16.Glue.root_ne_zero Q.cs hr.1
      ext k
      apply le_antisymm _ (hr.2 k)
      rw [hcoords]
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : c r i = 0
      · rw [hi,zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (h i) (hwallpos i (hsupport r hr.1 h0 i hi) k)
  have term_nonneg (r) (hr : r ∈ positiveRoots Q.cs) (h0 : bf Q r a = 0) (k i) :
      0 ≤ c r i * β i k := by
    by_cases hi : c r i = 0
    · rw [hi,zero_mul]
    · exact mul_nonneg (hpositive r hr h0 i) (hwallpos i (hsupport r hr.1 h0 i hi) k)
  have zero_coord (r) (hr : r ∈ positiveRoots Q.cs) (h0 : bf Q r a = 0) (k) (hk : r k = 0) (i) :
      c r i * β i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => term_nonneg r hr h0 k i)).mp
      ((hcoords r k).symm.trans hk) i (Finset.mem_univ _)
  let α := (simpleRoot j : Q.B →₀ ℝ)
  have hαroot : α ∈ positiveRoots Q.cs := ⟨F16.Glue.simpleRoot_mem_roots Q.cs j,
    by intro i; by_cases he : j = i <;> simp [α,simpleRoot,Finsupp.single_apply,he]⟩
  have hαrow (v) (hv : v ∈ T) : bf Q α (lam Q v) = 0 := by
    rw [pair_comm,lam_pair,hTj v hv]; ring
  have hα := (hgeneric α hαroot.1).2 hαrow
  have hwall (i) (hi : wall i) (hij : β i j ≠ 0) : 0 < bf Q (β i) q := by
    let x := β i - β i j • α
    have hrow (v) (hv : v ∈ T) : bf Q x (lam Q v) = 0 := by
      have h1 := (hgeneric _ (hrβ i)).1 (hβ i hi) v hv
      have h2 := hαrow v hv
      simpa [x,bf,show F16.CoxeterMatrix.geometricForm Q.M (β i) _ = 0 from h1,
        show F16.CoxeterMatrix.geometricForm Q.M α _ = 0 from h2]
    have hx := flat Q T j hT hTj x hrow (by simp [x,α,simpleRoot,Finsupp.smul_apply])
    have hzero_pos (r) (hr : r ∈ positiveRoots Q.cs) (hrow : ∀ v ∈ T, bf Q r (lam Q v) = 0)
        (h0 : r j = 0) : c r i = 0 :=
      (mul_eq_zero.mp (zero_coord r hr ((hgeneric r hr.1).2 hrow) j h0 i)).resolve_right hij
    have hx0 : grp Q w x i = 0 := by
      let row : (Q.B →₀ ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (R := ℝ) i).comp (grp Q w)
      suffices Submodule.span ℝ {r | r ∈ roots Q.cs ∧ (∀ v ∈ T, bf Q r (lam Q v) = 0) ∧ r j = 0}
          ≤ LinearMap.ker row from this hx
      apply Submodule.span_le.mpr
      rintro r ⟨hr,hrow,hj⟩
      change c r i = 0
      rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
      · exact hzero_pos r ⟨hr,h⟩ hrow hj
      · have hn := hzero_pos (-r) ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr,fun k => neg_nonneg.mpr (h k)⟩
            (fun v hv => by simpa [bf] using congrArg Neg.neg (hrow v hv)) (by simp [hj])
        simpa [c] using hn
    have hc : c α i ≠ 0 := by
      intro he
      change grp Q w α i = 0 at he
      have hβ' : grp Q w (β i) = simpleRoot i := grp_inv_apply Q w _
      simpa [x,hβ',he,Finsupp.smul_apply,F16.Glue.simpleRoot_apply_self] using hx0
    have he : β i = β i j • α := by
      ext k
      by_cases hk : k = j
      · subst k; simp [α,simpleRoot,Finsupp.smul_apply]
      · have h0 : α k = 0 := by simp [α,simpleRoot,Finsupp.single_apply,hk,Ne.symm hk]
        have hk0 := (mul_eq_zero.mp (zero_coord α hαroot hα k h0 i)).resolve_left hc
        simp [Finsupp.smul_apply,h0,hk0]
    have hp : 0 < β i j := lt_of_le_of_ne (hwallpos i hi j) hij.symm
    calc 0 < β i j * bf Q q α := mul_pos hp hqp
         _ = bf Q (β i) q := by
           conv_rhs => rw [he,pair_comm]
           simp only [bf,map_smul,smul_eq_mul]
  have hfinish (r) (hr : r ∈ positiveRoots Q.cs) (hrow : ∀ v ∈ T, bf Q r (lam Q v) = 0)
      (hq0 : bf Q r q = 0) : r j = 0 := by
    have h0 := (hgeneric r hr.1).2 hrow
    have H (i) (hi : c r i ≠ 0) : 0 ≤ bf Q (β i) q := by
      have wi := hsupport r hr.1 h0 i hi
      exact hdom _ ⟨hrβ i,hwallpos i wi⟩ ((hgeneric _ (hrβ i)).1 (hβ i wi))
    have hsum : ∑ i, c r i * bf Q (β i) q = 0 := by
      have hh := F16.Glue.geometricForm_geometricRepresentation Q.cs w q r
      change bf Q (grp Q w q) (grp Q w r) = bf Q q r at hh
      rw [expand_pair Q _ (grp Q w r),pair_comm Q q r,hq0] at hh
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hh
      exact congrArg (fun y : ℝ => c r i * y) ((form_move Q w (simpleRoot i) q).trans (pair_comm Q _ _))
    have hnon (i) (_ : i ∈ (Finset.univ : Finset Q.B)) : 0 ≤ c r i * bf Q (β i) q := by
      by_cases e : c r i = 0
      · rw [e,zero_mul]
      · exact mul_nonneg (hpositive r hr h0 i) (H i e)
    rw [hcoords]
    apply Finset.sum_eq_zero
    intro i _
    by_cases e : c r i = 0
    · rw [e,zero_mul]
    by_cases f : β i j = 0
    · rw [f,mul_zero]
    exact False.elim ((hwall i (hsupport r hr.1 h0 i e) f).ne'
      ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnon).mp hsum i (Finset.mem_univ _))).resolve_left e))
  intro r hr hrow hq0
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
  · exact hfinish r ⟨hr,h⟩ hrow hq0
  · have hh := hfinish (-r) ⟨(F8.neg_mem_roots_iff Q.cs r).2 hr,fun k => neg_nonneg.mpr (h k)⟩
        (fun v hv => by simpa [bf] using congrArg Neg.neg (hrow v hv))
        (by simpa [bf] using congrArg Neg.neg hq0)
    simpa using hh

end HXRF.LD4Aux

