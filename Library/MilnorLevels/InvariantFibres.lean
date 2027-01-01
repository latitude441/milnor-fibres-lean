/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Third-party parts of this file (Section 4 (b) of the licence: they are changed copies, and only the declarations that are used are kept).

The proof of `sphere_not_contr` is a changed copy of the proof of `not_contractibleSpace_sphere` in the Tau Ceti project:
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. Authors: The Tau Ceti contributors.
Source: github.com/TauCetiProject/TauCeti, file TauCeti/AlgebraicTopology/Sphere/Contractible.lean, commit cebc9b6046b14d2bd8d1c1088707109cdbac3a77.
Changed: only the lowest universe level.
-/
module

public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorTools.SphereNotContr

@[expose] public section

/-!
# The common zero of the basic invariants (Section 7.5)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Section 7.5: the only common zero of the basic invariants `f_1, …, f_n` is `0`.

HAND PROOF of `basic_zero`. Let `f_i(x) = 0` for all `i`. Each `f_i` is homogeneous of a positive degree, so `f_i(0) = 0 = f_i(x)`. The `f_i` generate the algebra of the invariants of the finite group `W`, and the invariants separate the orbits of a finite group. So `x` and `0` are in one orbit: `wx = 0` for some `w ∈ W`. As `w` is invertible, `x = 0`.

FIDELITY STATEMENT. `W` is any finite subgroup of `GL_n(ℂ)`, `BasicInv W f d` says that the `f_i` are invariants, homogeneous of the degrees `d_i`, and generate the algebra of invariants; all `d_i` are positive.
Difference: the statement is for more groups than the printed one, which is for a finite real reflection group. The printed remark `d_i ≤ h` is not a part of it. The printed reason is another one: each linear form is a zero of a monic polynomial whose other coefficients are invariants of positive degree.
The reader's verdict is in CORRESPONDENCE.md at Section 7.5.
-/

section

open CategoryTheory Limits Metric Module

namespace CRGFIB

theorem sphere_not_contr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] :
    ¬ ContractibleSpace (sphere (0 : E) 1) := by
  intro h
  let := h
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (finrank_pos (R := ℝ) (M := E)).ne'
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let F := EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))
  have hEF : finrank ℝ E = finrank ℝ F := hn.trans (TauCeti.finrank_euclideanSpace_ulift_fin (n + 1)).symm
  let e := TauCeti.reducedSingularHomologySphereIsoOfFinrankEq R hEF n ≪≫
    TauCeti.reducedSingularHomologySphereIso R ((EuclideanSpace.basisFun (ULift.{0} (Fin (n + 1))) ℝ).reindex Equiv.ulift)
  have hz : IsZero R := (TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace R (TopCat.of (sphere (0 : E) 1)) n).of_iso e.symm
  have : Subsingleton (ULift.{0} ℤ) := ModuleCat.isZero_iff_subsingleton.mp hz
  exact zero_ne_one (Subsingleton.elim (0 : ULift.{0} ℤ) 1)

open PaperIV (UnitSphere SphereWedge wedgeRelation northPole isWedgePoint) in
/-- a wedge of at least one sphere is not contractible: one sphere is a retract of it -/
theorem wedge_not_contr {e m : ℕ} (hm : 0 < m) : ¬ ContractibleSpace (SphereWedge e m) := by
  intro h
  let i0 : Fin m := ⟨0, hm⟩
  let q0 : (Fin m × UnitSphere e) ⊕ Unit → UnitSphere e := Sum.elim (fun p => if p.1 = i0 then p.2 else northPole e) fun _ => northPole e
  have hq0 : Continuous q0 := by
    refine Continuous.sumElim ?_ continuous_const
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    by_cases hi : i = i0
    · simp only [hi, if_true]; exact continuous_id
    · simp only [hi, if_false]; exact continuous_const
  have hw : ∀ x, isWedgePoint x → q0 x = northPole e := by
    rintro (⟨i, x⟩ | u) hx
    · have hx : x = northPole e := hx
      simp [q0, hx]
    · rfl
  let q : SphereWedge e m → UnitSphere e := Quotient.lift q0 fun x y hxy => by
    rcases hxy with rfl | ⟨h1, h2⟩
    · rfl
    · rw [hw x h1, hw y h2]
  have hq : Continuous q := hq0.quotient_lift _
  let s : UnitSphere e → SphereWedge e m := fun x => Quotient.mk (wedgeRelation e m) (.inl (i0, x))
  have hs : Continuous s := continuous_quotient_mk'.comp (continuous_inl.comp (Continuous.prodMk_right i0))
  have hqs : ∀ x, q (s x) = x := fun x => by change q0 (.inl (i0, x)) = x; simp [q0]
  have h1 : ContractibleSpace (UnitSphere e) := by
    refine (contractible_iff_id_nullhomotopic _).mpr ?_
    obtain ⟨y, hy⟩ := id_nullhomotopic (SphereWedge e m)
    refine ⟨q y, ?_⟩
    have h2 := (ContinuousMap.Homotopic.refl (⟨q, hq⟩ : C(_, _))).comp (hy.comp (ContinuousMap.Homotopic.refl (⟨s, hs⟩ : C(_, _))))
    have h3 : (⟨q, hq⟩ : C(_, _)).comp ((ContinuousMap.id _).comp ⟨s, hs⟩) = ContinuousMap.id (UnitSphere e) := ContinuousMap.ext hqs
    rw [h3] at h2
    exact h2
  let φ : UnitSphere e ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (e + 1))) 1 :=
    { toFun := fun x => ⟨WithLp.toLp 2 x.1, by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
        simpa using x.2⟩
      invFun := fun x => ⟨WithLp.ofLp x.1, by
        have h2 := mem_sphere_zero_iff_norm.mp x.2
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
        simpa using h2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by refine Continuous.subtype_mk ?_ _; exact (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
      continuous_invFun := by refine Continuous.subtype_mk ?_ _; exact (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val }
  exact sphere_not_contr (E := EuclideanSpace ℝ (Fin (e + 1))) (φ.symm.contractibleSpace)

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent UnitSphere northPole wedgeRelation isWedgePoint)

open NCL.Dat (grad hom_eval)

/-- a space with a linear coordinate on it is contractible: a wedge of 0 spheres -/
theorem graph_contr {n : ℕ} {G : MvPolynomial (Fin n) ℂ} {c : ℂ} (hc : c ≠ 0) (i : Fin n)
    (hs : ∀ (x : Fin n → ℂ) (t : ℂ), eval (x + t • Pi.single i 1) G = eval x G + c * t) (e : ℕ) : HomotopyEquivalent (Fib G) (SphereWedge e 0) := by
  let r : (Fin n → ℂ) → Fib G := fun x => ⟨x + ((1 - eval x G) / c) • Pi.single i 1, by rw [hs, mul_div_cancel₀ _ hc]; ring⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_id.add (((continuous_const.sub (MvPolynomial.continuous_eval G)).div_const c).smul continuous_const)
  have hr1 : ∀ x : Fib G, r x.1 = x := fun x => Subtype.ext (by simp only [r]; rw [x.2, sub_self, zero_div, zero_smul, add_zero])
  let pt : SphereWedge e 0 := Quotient.mk (wedgeRelation e 0) (.inr ())
  have hpt : ∀ y : SphereWedge e 0, y = pt := by
    intro y
    induction y using Quotient.inductionOn with
    | h y =>
      rcases y with ⟨i, x⟩ | u
      · exact i.elim0
      · rfl
  refine ⟨ContinuousMap.const _ pt, ContinuousMap.const _ (r 0), ⟨⟨⟨fun p => r (((p.1 : ℝ) : ℂ) • p.2.1), ?_⟩, fun x => ?_, fun x => ?_⟩⟩, ?_⟩
  · exact hr.comp ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd))
  · simp
  · simp [hr1]
  · have : (ContinuousMap.const (Fib G) pt).comp (ContinuousMap.const _ (r 0)) = ContinuousMap.id (SphereWedge e 0) := by
      ext y; rw [hpt y]; rfl
    rw [this]

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent)

open NCL.Dat (grad hom_eval)

variable {n N : ℕ}

/-- a derivative that is not 0 at a point of a coordinate axis gives a monomial `X j ^ k * X i` -/
theorem axis_mono {G : MvPolynomial (Fin n) ℂ} {z : Fin n → ℂ} {j i : Fin n} (hz : ∀ l, l ≠ j → z l = 0) (h : grad G z i ≠ 0) :
    ∃ k : ℕ, (Finsupp.single j k + Finsupp.single i 1) ∈ G.support ∧ (z j = 0 → k = 0) := by
  classical
  have h1 : grad G z i = ∑ m ∈ G.support, eval z (monomial (m - Finsupp.single i 1) (G.coeff m * m i)) := by
    simp only [grad]
    conv_lhs => rw [G.as_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [pderiv_monomial]
  rw [h1] at h
  obtain ⟨m, hm, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [eval_monomial] at h2
  have h3 : (m i : ℂ) ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
  have h4 : m i ≠ 0 := fun h0 => h3 (by rw [h0, Nat.cast_zero])
  obtain ⟨q, hq⟩ : ∃ q : Fin n →₀ ℕ, q = m - Finsupp.single i 1 := ⟨_, rfl⟩
  rw [← hq] at h2
  have h5 : ∀ l, z l = 0 → q l = 0 := by
    intro l hl
    by_contra h6
    apply h2
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr h6) (by rw [hl, zero_pow h6]), mul_zero]
  have h6 : m = Finsupp.single j (q j) + Finsupp.single i 1 := by
    have h7 : q = Finsupp.single j (q j) := by
      ext l
      by_cases hl : l = j
      · subst hl; simp
      · rw [h5 l (hz l hl), Finsupp.single_eq_of_ne hl]
    rw [← h7, hq, tsub_add_cancel_of_le]
    rw [Finsupp.single_le_iff]; omega
  exact ⟨_, h6 ▸ hm, fun h0 => h5 j h0⟩

theorem axis_deg {d : Fin n → ℕ} {G : MvPolynomial (Fin n) ℂ} (hG : IsWeightedHomogeneous d G N) {k : ℕ} {j i : Fin n}
    (h : (Finsupp.single j k + Finsupp.single i 1) ∈ G.support) : N = k * d j + d i := by
  have h1 := hG (mem_support_iff.mp h)
  rw [map_add, Finsupp.weight_single, Finsupp.weight_single, one_smul, smul_eq_mul] at h1
  exact h1.symm

theorem shift_lin {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) {G : MvPolynomial (Fin n) ℂ} (hG : IsWeightedHomogeneous d G N) {i : Fin n} (hi : d i = N)
    (x : Fin n → ℂ) (t : ℂ) : eval (x + t • Pi.single i 1) G = eval x G + G.coeff (Finsupp.single i 1) * t := by
  classical
  have key : ∀ m ∈ G.support, G.coeff m * ∏ l, (x + t • Pi.single i 1 : Fin n → ℂ) l ^ m l = G.coeff m * ∏ l, x l ^ m l + if m = Finsupp.single i 1 then G.coeff m * t else 0 := by
    intro m hm
    by_cases h0 : m i = 0
    · rw [if_neg (fun h => by rw [h] at h0; simp at h0), add_zero]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, h0, pow_zero, pow_zero]
      · simp [Pi.single_eq_of_ne hl]
    · have h1 : m = Finsupp.single i 1 := by
        have h2 := hG (mem_support_iff.mp hm)
        have h3 : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
          rw [tsub_add_cancel_of_le]; rw [Finsupp.single_le_iff]; omega
        rw [h3, map_add, Finsupp.weight_single, one_smul, hi] at h2
        have h4 : Finsupp.weight d (m - Finsupp.single i 1) = 0 := by omega
        have h5 : m - Finsupp.single i 1 = 0 := by
          ext l
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intros; simp), Finset.sum_eq_zero_iff] at h4
          have h6 := h4 l (Finset.mem_univ _)
          rw [smul_eq_mul] at h6
          rcases Nat.mul_eq_zero.mp h6 with h7 | h7
          · exact h7
          · have := hd l; omega
        rw [h5, zero_add] at h3; exact h3
      rw [if_pos h1, h1]
      have h2 : ∀ y : Fin n → ℂ, ∏ l, y l ^ (Finsupp.single i 1 : Fin n →₀ ℕ) l = y i := by
        intro y
        rw [Finset.prod_eq_single i]
        · simp
        · intro l _ hl; rw [Finsupp.single_eq_of_ne hl, pow_zero]
        · simp
      rw [h2, h2]; simp; ring
  rw [eval_eq', eval_eq', Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, zero_mul]

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent)

open NCL.Dat (grad hom_eval)

variable {n N : ℕ}

/-- **clause (e), the core**: for each `j` a monomial `X j ^ k * X i` occurs in `G` -/
theorem exists_mono {G : MvPolynomial (Fin n) ℂ} (hc : ∀ z, grad G z = 0 → z = 0) (j : Fin n) :
    ∃ (k : ℕ) (i : Fin n), (Finsupp.single j k + Finsupp.single i 1) ∈ G.support := by
  have h1 : grad G (Pi.single j 1) ≠ 0 := fun h => by
    have := congrFun (hc _ h) j
    simp at this
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h1
  obtain ⟨k, hk, -⟩ := axis_mono (fun l hl => Pi.single_eq_of_ne hl 1) hi
  exact ⟨k, i, hk⟩

/-- **clause (b), the space `{G = 1}`** for a weighted homogeneous `G` with no critical point other than 0 -/
theorem base_wedge (hM : MilnorBouquet) (hMO : MilnorOrlik) (hn : 0 < n) {d : Fin n → ℕ} (hd : ∀ i, 0 < d i) {G : MvPolynomial (Fin n) ℂ}
    (hG : IsWeightedHomogeneous d G N) (hc : ∀ z, grad G z = 0 → z = 0) :
    ∃ μ : ℕ, (μ : ℚ) = ∏ i, ((N : ℚ) - d i) / d i ∧ HomotopyEquivalent (Fib G) (SphereWedge (n - 1) μ) ∧ (μ = 0 ↔ ∃ i, d i = N) := by
  by_cases hdeg : ∃ j, d j = N
  · obtain ⟨j, hj⟩ := hdeg
    obtain ⟨k, i, hk⟩ := exists_mono hc j
    have h1 := axis_deg hG hk
    have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · have h2 : d j ≤ k * d j := Nat.le_mul_of_pos_left _ h
        have := hd i; omega
    rw [hk0, zero_mul, zero_add] at h1
    rw [hk0, Finsupp.single_zero, zero_add] at hk
    refine ⟨0, ?_, graph_contr (mem_support_iff.mp hk) i (shift_lin hd hG h1.symm) _, fun _ => ⟨j, hj⟩, fun _ => rfl⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, sub_self, zero_div]), Nat.cast_zero]
  · push Not at hdeg
    have hc' : ∀ z, grad G z = 0 ↔ z = 0 := by
      refine fun z => ⟨hc z, ?_⟩
      rintro rfl
      by_contra h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      obtain ⟨k, hk, h0⟩ := axis_mono (j := i) (fun l _ => rfl) hi
      have h1 := axis_deg hG hk
      rw [h0 rfl, zero_mul, zero_add] at h1
      exact hdeg i h1.symm
    have hq : ∀ i, (d i : ℚ) ≠ 0 := fun i => by have := hd i; positivity
    have hprod : ∏ i, ((N : ℚ) - d i) / d i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      div_ne_zero (sub_ne_zero.mpr fun h => hdeg i (by exact_mod_cast h.symm)) (hq i)
    have hfin : ∀ μ : ℕ, (μ : ℚ) = ∏ i, ((N : ℚ) - d i) / d i → (μ = 0 ↔ ∃ i, d i = N) := fun μ hμ =>
      ⟨fun h => absurd (by rw [← hμ, h, Nat.cast_zero]) hprod, fun ⟨i, hi⟩ => absurd hi (hdeg i)⟩
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      obtain ⟨k, i, hk⟩ := exists_mono hc 0
      rw [Subsingleton.elim i 0, ← Finsupp.single_add] at hk
      have hN := hG (mem_support_iff.mp hk)
      rw [Finsupp.weight_single, smul_eq_mul] at hN
      have hG1 : G = monomial (Finsupp.single 0 (k + 1)) (G.coeff (Finsupp.single 0 (k + 1))) := by
        ext m
        rw [coeff_monomial]
        split_ifs with h
        · rw [h]
        · by_contra h3
          have h4 := hG h3
          apply h
          refine Finsupp.ext fun s => ?_
          rw [Subsingleton.elim s 0]
          have h5 : m = Finsupp.single 0 (m 0) := Finsupp.ext fun s => by rw [Subsingleton.elim s 0]; simp
          rw [h5, Finsupp.weight_single, smul_eq_mul, ← hN] at h4
          simpa using (Nat.eq_of_mul_eq_mul_right (hd 0) h4).symm
      have h3 : ∀ x : Fin 1 → ℂ, eval x G = G.coeff (Finsupp.single 0 (k + 1)) * x 0 ^ (k + 1) := by
        intro x
        conv_lhs => rw [hG1]
        rw [eval_monomial, Finsupp.prod_single_index (h := fun n e => x n ^ e) (pow_zero _)]
      have hk1 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, zero_add, one_mul] at hN; exact absurd hN (hdeg 0)
        · exact h
      have h4 : (k : ℚ) = ∏ i : Fin 1, ((N : ℚ) - d i) / d i := by
        rw [Fin.prod_univ_one, ← hN, eq_div_iff (hq 0)]; push_cast; ring
      refine ⟨k, h4, ?_, hfin k h4⟩
      exact one_var (mem_support_iff.mp hk) (Nat.succ_pos k) h3
    · have h3 : (milnorNumber G : ℚ) = ∏ i, ((N : ℚ) - d i) / d i := by
        rw [hMO n N d G h2 hd hG hc']
        exact Finset.prod_congr rfl fun i _ => by rw [sub_div, div_self (hq i)]
      exact ⟨milnorNumber G, h3, hM n N d G h2 hd hG hc', hfin _ h3⟩

theorem aeval_mono_hom {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (m : Fin n →₀ ℕ) (a : ℂ) :
    (aeval f (monomial m a)).IsHomogeneous (Finsupp.weight d m) := by
  rw [aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, algebraMap_eq]
  have h := (isHomogeneous_C (Fin n) a).mul (IsHomogeneous.prod m.support (fun i => f i ^ m i) (fun i => m i • d i) fun i _ => by
    have := (hf i).pow (m i); rwa [mul_comm] at this)
  rwa [zero_add] at h

theorem comp_aeval {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (N : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    aeval f (weightedHomogeneousComponent d N p) = homogeneousComponent N (aeval f p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    have h1 := aeval_mono_hom hf m a
    have h2 : IsWeightedHomogeneous d (monomial m a) (Finsupp.weight d m) := isWeightedHomogeneous_monomial _ _ _ rfl
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr h1)]
    split_ifs with h
    · rw [h, h2.weightedHomogeneousComponent_same]
    · rw [h2.weightedHomogeneousComponent_ne _ h, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

/-- an invariant form of degree `N` is a weighted homogeneous polynomial of degree `N` in the basic invariants -/
theorem exists_G {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) {F G0 : MvPolynomial (Fin n) ℂ}
    (hF : F.IsHomogeneous N) (h : F = aeval f G0) : ∃ G : MvPolynomial (Fin n) ℂ, IsWeightedHomogeneous d G N ∧ F = aeval f G := by
  refine ⟨weightedHomogeneousComponent d N G0, weightedHomogeneousComponent_isWeightedHomogeneous _ _, ?_⟩
  rw [comp_aeval hf, ← h, homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hF), if_pos rfl]

theorem grad_aeval (f : Fin n → MvPolynomial (Fin n) ℂ) (G : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (h : grad G (fun i => eval x (f i)) = 0) :
    grad (aeval f G) x = 0 := by
  funext s
  simp only [grad, NCBez.pderiv_aeval, map_sum, map_mul, NCL.eval_aeval, Pi.zero_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h1 : eval (fun i => eval x (f i)) (pderiv t G) = 0 := congrFun h t
  rw [h1, zero_mul]

/-- the map of the basic invariants is closed: `|f(x)| ≥ ε |x|` for `|x| ≥ 1` -/
theorem closed_P {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    (h0 : ∀ x, (∀ i, eval x (f i) = 0) → x = 0) : IsClosedMap fun (x : Fin n → ℂ) (i : Fin n) => eval x (f i) := by
  let P : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f i)
  have hP : Continuous P := continuous_pi fun i => MvPolynomial.continuous_eval (f i)
  have hb : ∃ ε > 0, ∀ x, 1 ≤ ‖x‖ → ε * ‖x‖ ≤ ‖P x‖ := by
    rcases (Metric.sphere (0 : Fin n → ℂ) 1).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      have hx0 : ‖x‖ ≠ 0 := by positivity
      have : (((‖x‖ : ℝ) : ℂ)⁻¹ • x) ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx0]
      rw [he] at this; exact this.elim
    · obtain ⟨y0, hy0, hmin⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn hne (hP.norm.continuousOn)
      have hy1 : ‖y0‖ = 1 := mem_sphere_zero_iff_norm.mp hy0
      refine ⟨‖P y0‖, norm_pos_iff.mpr fun h => ?_, fun x hx => ?_⟩
      · rw [h0 y0 (fun i => congrFun h i), norm_zero] at hy1; exact zero_ne_one hy1
      · have hx0 : ‖x‖ ≠ 0 := by positivity
        let y := ((‖x‖ : ℝ) : ℂ)⁻¹ • x
        have hy : y ∈ Metric.sphere (0 : Fin n → ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx0]
        have hxy : x = ((‖x‖ : ℝ) : ℂ) • y := by
          rw [smul_inv_smul₀]; exact_mod_cast hx0
        have h1 : ‖P y0‖ ≤ ‖P y‖ := hmin hy
        refine le_trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg x)) ?_
        have h2 : ∀ i, ‖P y i‖ * ‖x‖ ≤ ‖P x‖ := by
          intro i
          refine le_trans ?_ (norm_le_pi_norm (P x) i)
          have h3 : P x i = ((‖x‖ : ℝ) : ℂ) ^ d i * P y i := by
            change eval x (f i) = _
            conv_lhs => rw [hxy]
            exact hom_eval (hf i) _ _
          rw [h3, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ hx (hd i).ne') (norm_nonneg _)
        rw [← le_div_iff₀ (by positivity)]
        exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (le_div_iff₀ (by positivity)).mpr (h2 i)
  obtain ⟨ε, hε, hb⟩ := hb
  have hpr : IsProperMap P := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hP, fun {K} hK => ?_⟩
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hP) ?_
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := max 1 (R / ε))).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    rcases le_total ‖x‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hε, mul_comm]
      exact (hb x h).trans (hR _ hx)
  exact hpr.isClosedMap

/-- `{F = 1}` modulo the fibres of the map of the basic invariants is `{G = 1}` -/
theorem base_homeo {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : ∀ i, (f i).IsHomogeneous (d i)) (hd : ∀ i, 0 < d i)
    (h0 : ∀ x, (∀ i, eval x (f i) = 0) → x = 0) (hs : ∀ z : Fin n → ℂ, ∃ x, ∀ i, eval x (f i) = z i)
    {F G : MvPolynomial (Fin n) ℂ} (hFG : F = aeval f G) (r : Setoid (Fib F)) (hr : ∀ v v' : Fib F, r v v' ↔ ∀ i, eval v.1 (f i) = eval v'.1 (f i)) :
    Nonempty (Quotient r ≃ₜ Fib G) := by
  let P : (Fin n → ℂ) → Fin n → ℂ := fun x i => eval x (f i)
  have hP : Continuous P := continuous_pi fun i => MvPolynomial.continuous_eval (f i)
  have hFP : ∀ x, eval x F = eval (P x) G := fun x => by rw [hFG, NCL.eval_aeval]
  let φ : Fib F → Fib G := fun v => ⟨P v.1, by rw [← hFP]; exact v.2⟩
  have hφc : Continuous φ := Continuous.subtype_mk (hP.comp continuous_subtype_val) _
  have hφs : Function.Surjective φ := fun z => by
    obtain ⟨x, hx⟩ := hs z.1
    have hx' : P x = z.1 := funext hx
    exact ⟨⟨x, by rw [hFP, hx']; exact z.2⟩, Subtype.ext hx'⟩
  have hφcl : IsClosedMap φ := by
    intro K hK
    obtain ⟨K', hK', rfl⟩ := isClosed_induced_iff.mp hK
    have h1 : φ '' (Subtype.val ⁻¹' K') = Subtype.val ⁻¹' (P '' K') := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ⟨v.1, hv, rfl⟩
      · rintro ⟨x, hx, hxz⟩
        exact ⟨⟨x, by rw [hFP, hxz]; exact z.2⟩, hx, Subtype.ext hxz⟩
    rw [h1]
    exact (closed_P hf hd h0 K' hK').preimage continuous_subtype_val
  have hq : IsQuotientMap φ := hφcl.isQuotientMap hφc hφs
  have hker : r = Setoid.ker φ := by
    ext v v'
    rw [Setoid.ker_def]
    refine (hr v v').trans ⟨fun h => Subtype.ext (funext h), fun h i => congrFun (congrArg Subtype.val h) i⟩
  rw [hker]
  exact ⟨IsQuotientMap.homeomorph (f := (⟨φ, hφc⟩ : C(Fib F, Fib G))) hq⟩

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology Filter

namespace CRGFIB

open NCL (tr O eval_tr tr_mul pderiv_tr pow_mem_O pderiv_mem_O unit_mod_O not_mem_O_of_ne_zero eval_aeval)

open NCL.Dat (grad grad_sub' hom_eval)

open ComplexParking (mat mat_mulVec mat_ext IsRefl IsFinIrr IsCRG BasicInv IsDegrees Jac Jac_poly inj_near lf1 lf1_eval lf1_ne lf1_deg exists_reg orbit_inv closure_basic)

variable {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a polynomial that is invariant under the stabiliser of `y` is an invariant of `W` near `y`, to each order -/
theorem loc1 (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) (y : Fin n → ℂ) (M : ℕ) (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ w : W, mat w *ᵥ y = y → ∀ x, eval (mat w *ᵥ x) p = eval x p) : ∃ φ : MvPolynomial (Fin n) ℂ, tr y (aeval f φ) - p ∈ O (Fin n) M := by
  classical
  have := hfin
  have := Fintype.ofFinite W
  have hone : mat (1 : W) *ᵥ y = y := one_mulVec y
  obtain ⟨g, hg1, hg0⟩ := NCBez.interp (Finset.univ.image fun w : W => mat w *ᵥ y) y (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, hone⟩)
  let χ : MvPolynomial (Fin n) ℂ := 1 - (1 - g ^ M) ^ M
  let p' := χ * tr (-y) p
  let F := ∑ w : W, NCL.sub (mat w) p'
  obtain ⟨φ, hφ⟩ := hf.gen F (by
    intro u x
    simp only [F, map_sum, NCL.eval_sub]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, mat_mulVec])
  let S := Finset.univ.filter fun w : W => mat w *ᵥ y = y
  have hS : (S.card : ℂ) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hone⟩
    exact_mod_cast this.ne'
  have h1 : ∀ w : W, tr y (NCL.sub (mat w) p') - (if mat w *ᵥ y = y then p else 0) ∈ O (Fin n) M := by
    intro w
    have h2 : tr y (NCL.sub (mat w) p') = tr y (NCL.sub (mat w) χ) * NCL.sub (mat w) (tr (mat w *ᵥ y - y) p) := by
      refine MvPolynomial.funext fun x => ?_
      simp only [p', map_mul, eval_tr, NCL.eval_sub, mulVec_add]
      congr 2; ext i; simp; ring
    rw [h2]
    split_ifs with hw
    · have h3 : NCL.sub (mat w) (tr (mat w *ᵥ y - y) p) = p := by
        refine MvPolynomial.funext fun x => ?_
        rw [NCL.eval_sub, eval_tr, hw, sub_self, add_zero]; exact hp w hw x
      have h4 : tr y (NCL.sub (mat w) χ) = 1 - (tr y (NCL.sub (mat w) (1 - g ^ M))) ^ M := by
        simp only [χ, tr, NCL.sub, map_sub, map_one, map_pow]
      rw [h3, h4]
      have h5 : (tr y (NCL.sub (mat w) (1 - g ^ M))) ^ M ∈ O (Fin n) M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, NCL.eval_sub, hw]; simp [hg1]
      have := Ideal.mul_mem_left _ (-p) h5
      convert this using 1; ring
    · have h4 : tr y (NCL.sub (mat w) g) ^ M ∣ tr y (NCL.sub (mat w) χ) := by
        have : g ^ M ∣ χ := by
          have := sub_dvd_pow_sub_pow (1 : MvPolynomial (Fin n) ℂ) (1 - g ^ M) M
          simpa [χ] using this
        obtain ⟨q, hq⟩ := this
        exact ⟨tr y (NCL.sub (mat w) q), by rw [hq, NCL.sub_mul', tr_mul]; simp only [tr, NCL.sub, map_pow]⟩
      have h5 : (tr y (NCL.sub (mat w) g)) ^ M ∈ O (Fin n) M := by
        refine pow_mem_O ?_ M
        rw [eval_tr, zero_add, NCL.eval_sub]
        exact hg0 _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩) hw
      obtain ⟨q, hq⟩ := h4
      rw [sub_zero, hq, mul_assoc]
      exact Ideal.mul_mem_right _ _ h5
  refine ⟨C (S.card : ℂ)⁻¹ * φ, ?_⟩
  have h6 : tr y (aeval f (C (S.card : ℂ)⁻¹ * φ)) - p = C (S.card : ℂ)⁻¹ * ∑ w : W, (tr y (NCL.sub (mat w) p') - (if mat w *ᵥ y = y then p else 0)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, map_mul, ← hφ, tr_mul, mul_sub]
    congr 1
    · simp only [F, tr, map_sum, aeval_C, algebraMap_eq]
    · have : (C (S.card : ℂ)⁻¹ : MvPolynomial (Fin n) ℂ) * C (S.card : ℂ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hS, C_1]
      rw [nsmul_eq_mul, ← mul_assoc]
      have h7 : ((S.card : ℕ) : MvPolynomial (Fin n) ℂ) = C (S.card : ℂ) := by simp
      change p = C (S.card : ℂ)⁻¹ * ((S.card : ℕ) : MvPolynomial (Fin n) ℂ) * p
      rw [h7, this, one_mul]
  rw [h6]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun w _ => h1 w)

/-- if `φ(g)` is 0 to a high order at `y`, then the gradient of `φ` at `g(y)` is 0 -/
theorem loc2 {g : Fin n → MvPolynomial (Fin n) ℂ} (hJ : ∃ x, (Jac g x).det ≠ 0) (y : Fin n → ℂ) :
    ∃ N, ∀ φ : MvPolynomial (Fin n) ℂ, tr y (aeval g φ) ∈ O (Fin n) N → grad φ (fun i => eval y (g i)) = 0 := by
  classical
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) := Matrix.of fun j s => pderiv s (g j)
  have hdet : ∀ x, eval x A.det = (Jac g x).det := fun x => by rw [RingHom.map_det]; rfl
  have h1 : tr y A.det ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := hJ
    have := congrArg (eval (v - y)) h
    rw [eval_tr, sub_add_cancel, hdet, map_zero] at this
    exact hv this
  obtain ⟨N, hN⟩ := not_mem_O_of_ne_zero h1
  refine ⟨N + 1, fun φ hφ' => funext fun j => by_contra fun hj => hN ?_⟩
  refine unit_mod_O (u := tr y (aeval g (pderiv j φ))) ?_ ?_
  · rw [eval_tr, zero_add, eval_aeval]; exact hj
  · have h2 : A.det * aeval g (pderiv j φ) = ∑ s, A.adjugate s j * pderiv s (aeval g φ) := by
      have h3 : ∀ k, ∑ s, A.adjugate s j * A k s = if k = j then A.det else 0 := by
        intro k
        have := congrFun (congrFun A.mul_adjugate k) j
        rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
        rw [← Finset.sum_congr rfl fun s _ => mul_comm (A k s) (A.adjugate s j), this]
        split_ifs <;> simp
      simp only [NCBez.pderiv_aeval, Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ k, ∑ s, A.adjugate s j * (aeval g (pderiv k φ) * pderiv s (g k)) = (if k = j then A.det * aeval g (pderiv j φ) else 0) := by
        intro k
        calc _ = aeval g (pderiv k φ) * ∑ s, A.adjugate s j * A k s := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [A, of_apply]; ring
          _ = _ := by
              rw [h3]; split_ifs with hk
              · subst hk; rw [mul_comm]
              · simp
      simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← tr_mul, h2, tr, map_sum]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [map_mul]
    refine Ideal.mul_mem_left _ _ ?_
    have := pderiv_mem_O _ N hφ' s
    rwa [pderiv_tr] at this

/-- `R ≤ W` with basic invariants `g` and `f = φ(g)`: if `R` contains the stabiliser of `x` in `W`, then `φ` is étale at `g(x)` -/
theorem etale (hfin : Finite W) {R : Subgroup (GL (Fin n) ℂ)} {f g φ : Fin n → MvPolynomial (Fin n) ℂ} {d e : Fin n → ℕ} (hf : BasicInv W f d) (hg : BasicInv R g e)
    (hJ : ∃ x, (Jac g x).det ≠ 0) (hφ : ∀ i, f i = aeval g (φ i)) {x : Fin n → ℂ} (hx : ∀ w : W, mat w *ᵥ x = x → (w : GL (Fin n) ℂ) ∈ R) :
    (Jac φ (fun i => eval x (g i))).det ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := loc2 hJ x
  have h1 : ∀ i, ∃ ψ : MvPolynomial (Fin n) ℂ, tr x (aeval f ψ) - tr x (g i) ∈ O (Fin n) N := fun i =>
    loc1 hfin hf x N (tr x (g i)) fun w hw y => by
      rw [eval_tr, eval_tr]
      have h2 : mat w *ᵥ y + x = mat w *ᵥ (y + x) := by rw [mulVec_add, hw]
      rw [h2]; exact hg.inv i ⟨w.1, hx w hw⟩ (y + x)
  choose ψ hψ using h1
  set z0 : Fin n → ℂ := fun i => eval x (g i) with hz0
  have h3 : ∀ i, grad (aeval φ (ψ i) - X i) z0 = 0 := by
    intro i
    refine hN _ ?_
    have h4 : aeval f (ψ i) = aeval g (aeval φ (ψ i)) := by
      refine MvPolynomial.funext fun y => ?_
      rw [eval_aeval, eval_aeval, eval_aeval]
      congr 1; congr 1; funext t; rw [hφ t, eval_aeval]
    have h5 : tr x (aeval g (aeval φ (ψ i) - X i)) = tr x (aeval f (ψ i)) - tr x (g i) := by
      rw [map_sub, ← h4, aeval_X]; simp only [tr, map_sub]
    rw [h5]; exact hψ i
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i t => eval (fun t => eval z0 (φ t)) (pderiv t (ψ i))
  have h6 : A * Jac φ z0 = 1 := by
    ext i s
    have h7 := congrFun (h3 i) s
    rw [grad_sub', Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h7
    simp only [grad, NCBez.pderiv_aeval, map_sum, map_mul, eval_aeval] at h7
    rw [Matrix.mul_apply]
    refine Eq.trans h7 ?_
    rw [pderiv_X, Matrix.one_apply]
    by_cases h : i = s
    · subst h; simp
    · rw [if_neg h, Pi.single_eq_of_ne (fun h' => h h'), map_zero]
  exact Matrix.det_ne_zero_of_left_inverse h6

theorem basic_bot : BasicInv (⊥ : Subgroup (GL (Fin n) ℂ)) (fun i => X i) (fun _ => 1) where
  hom := fun i => isHomogeneous_X ℂ i
  inv := fun i w x => by
    have h : w = 1 := Subsingleton.elim _ _
    rw [h]; congr 1; congr 1; exact one_mulVec x
  gen := fun p _ => ⟨p, by rw [show (fun i => X i : Fin n → MvPolynomial (Fin n) ℂ) = X from rfl, aeval_X_left]; rfl⟩

/-- the Jacobian matrix of the basic invariants is invertible at a vector with a trivial stabiliser -/
theorem jac_reg (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) {x : Fin n → ℂ}
    (hx : ∀ w : W, mat w *ᵥ x = x → w = 1) : (Jac f x).det ≠ 0 := by
  classical
  have h := etale hfin hf basic_bot (φ := f) ⟨0, by
    have : Jac (fun i => X i : Fin n → MvPolynomial (Fin n) ℂ) 0 = 1 := by
      ext i s
      change eval 0 (pderiv s (X i)) = _
      rw [pderiv_X, Matrix.one_apply]
      by_cases h : i = s
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne (fun h' => h h'), map_zero]
    rw [this, det_one]; exact one_ne_zero⟩ (fun i => by
      rw [show (fun i => X i : Fin n → MvPolynomial (Fin n) ℂ) = X from rfl, aeval_X_left]; rfl) (x := x) fun w hw => by rw [hx w hw]; exact Subgroup.mem_bot.mpr rfl
  simpa using h

theorem deg_pos (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) (i : Fin n) : 0 < d i := by
  obtain ⟨x, hx⟩ := exists_reg hfin
  by_contra h
  apply jac_reg hfin hf hx
  have h2 := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((hf.hom i).totalDegree_le.trans (by omega : d i ≤ 0)))
  refine det_eq_zero_of_row_eq_zero i fun s => ?_
  change eval x (pderiv s (f i)) = 0
  rw [h2, pderiv_C, map_zero]

theorem integral (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) (x : MvPolynomial (Fin n) ℂ) :
    (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.IsIntegralElem x := by
  classical
  have := hfin
  have := Fintype.ofFinite W
  let Q : Polynomial (MvPolynomial (Fin n) ℂ) := ∏ w : W, (Polynomial.X - Polynomial.C (NCL.sub (mat w) x))
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _
  have hss : ∀ u w : W, NCL.sub (mat u) (NCL.sub (mat w) x) = NCL.sub (mat (w * u)) x := by
    intro u w; refine MvPolynomial.funext fun z => ?_
    rw [NCL.eval_sub, NCL.eval_sub, NCL.eval_sub, mat_mulVec]
  have hg : ∀ u : W, ∃ g : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ, ∀ f, g f = NCL.sub (mat u) f := fun u =>
    ⟨(aeval (fun i => ∑ j, C (mat u i j) * X j) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom, fun _ => rfl⟩
  have hQi : ∀ (u : W) (g : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ), (∀ f, g f = NCL.sub (mat u) f) → Q.map g = Q := by
    intro u g hg
    have key : ∀ w : W, (Polynomial.X - Polynomial.C (NCL.sub (mat w) x)).map g = Polynomial.X - Polynomial.C (NCL.sub (mat (w * u)) x) := by
      intro w
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hg, hss]
    simp only [Q, Polynomial.map_prod, key]
    exact Equiv.prod_comp (Equiv.mulRight u) (fun w : W => Polynomial.X - Polynomial.C (NCL.sub (mat w) x))
  have hl : Q ∈ Polynomial.lifts (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m
    obtain ⟨q, hq⟩ := hf.gen (Q.coeff m) (by
      intro u z
      obtain ⟨g, hg⟩ := hg u
      have h1 := congrArg (fun q => Polynomial.coeff q m) (hQi u g hg)
      simp only [Polynomial.coeff_map, hg] at h1
      rw [← NCL.eval_sub, h1])
    exact ⟨q, hq.symm⟩
  obtain ⟨q, hq1, -, hq2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQm
  refine ⟨q, hq2, ?_⟩
  rw [← Polynomial.eval_map, hq1, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (1 : W)) ?_
  have : NCL.sub (mat (1 : W)) x = x := MvPolynomial.funext fun z => by rw [NCL.eval_sub]; congr 1; congr 1; exact one_mulVec z
  simp [this]

theorem basic_indep (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) : AlgebraicIndependent ℂ f := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range f)) (MvPolynomial (Fin n) ℂ) := by
    refine ⟨fun x => ?_⟩
    have hr : ∀ p : MvPolynomial (Fin n) ℂ, aeval f p ∈ Algebra.adjoin ℂ (Set.range f) := fun p => by
      rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
    let ψ : MvPolynomial (Fin n) ℂ →+* Algebra.adjoin ℂ (Set.range f) := ((aeval f).codRestrict _ hr).toRingHom
    obtain ⟨q, hq, h0⟩ := integral hfin hf x
    have : IsIntegral (Algebra.adjoin ℂ (Set.range f)) x := by
      refine ⟨q.map ψ, hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]; exact h0
    exact this.isAlgebraic
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite ℂ f (by
    rw [MvPolynomial.trdeg_of_isDomain]; simp)
  exact this.1

/-- the map of the basic invariants is onto `ℂ^n` -/
theorem basic_surj (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) (q : Fin n → ℂ) : ∃ x, ∀ i, eval x (f i) = q i := by
  let φ := (aeval f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom
  have hI : (vanishingIdeal ℂ {q} : Ideal (MvPolynomial (Fin n) ℂ)).IsMaximal := inferInstance
  have hφ : φ.IsIntegral := integral hfin hf
  letI := φ.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin n) ℂ) (MvPolynomial (Fin n) ℂ) := ⟨fun x => hφ x⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := MvPolynomial (Fin n) ℂ)
    (vanishingIdeal ℂ {q} : Ideal (MvPolynomial (Fin n) ℂ)) (by
      intro x hx
      have : x = 0 := basic_indep hfin hf (by rw [map_zero]; exact hx)
      rw [this]; exact Ideal.zero_mem _)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hM
  refine ⟨x, fun j => ?_⟩
  have h1 : (X j - C (q j) : MvPolynomial (Fin n) ℂ) ∈ (vanishingIdeal ℂ {q} : Ideal (MvPolynomial (Fin n) ℂ)) :=
    (mem_vanishingIdeal_singleton_iff q _).mpr (by simp)
  rw [← hMc] at h1
  have h2 : φ (X j - C (q j)) ∈ M := h1
  rw [hx, mem_vanishingIdeal_singleton_iff] at h2
  have h3 : φ (X j - C (q j)) = f j - C (q j) := by simp [φ, algebraMap_eq]
  rw [h3] at h2
  simpa [sub_eq_zero] using h2

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent)

open NCL.Dat (grad grad_sub hom_eval)

open ComplexParking (mat mat_mulVec mat_ext IsRefl IsFinIrr IsCRG BasicInv IsDegrees)

variable {n N : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- `F` is invariant under `W` -/
def IsInvForm (W : Subgroup (GL (Fin n) ℂ)) (F : MvPolynomial (Fin n) ℂ) : Prop := ∀ (w : W) (x : Fin n → ℂ), eval (mat w *ᵥ x) F = eval x F

/-- the pairs `(w, u)` with `w v = u v` -/
def eqS (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) (v : Fin n → ℂ) : Subgroup (W × rootsOfUnity N ℂ) where
  carrier := {p | mat p.1 *ᵥ v = ((p.2 : ℂˣ) : ℂ) • v}
  mul_mem' := by
    intro p q hp hq
    change mat (p.1 * q.1) *ᵥ v = _
    rw [mat_mulVec, hq, mulVec_smul, hp, smul_smul]
    simp [mul_comm]
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v = _
    simp
  inv_mem' := by
    intro p hp
    change mat p.1⁻¹ *ᵥ v = _
    have hp : mat p.1 *ᵥ v = ((p.2 : ℂˣ) : ℂ) • v := hp
    have h1 : mat p.1⁻¹ *ᵥ (mat p.1 *ᵥ v) = v := by
      rw [← mat_mulVec, inv_mul_cancel]; exact one_mulVec v
    rw [hp, mulVec_smul] at h1
    have h2 : ((p.2 : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    rw [← h1, smul_smul, h1]
    simp [h2]

/-- the common eigenspace `V_H = {v : w v = u v for all (w, u) in H}` -/
def VH (H : Subgroup (W × rootsOfUnity N ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {v | ∀ p ∈ H, mat p.1 *ᵥ v = ((p.2 : ℂˣ) : ℂ) • v}
  add_mem' := fun ha hb p hp => by rw [mulVec_add, ha p hp, hb p hp, smul_add]
  zero_mem' := fun p _ => by rw [mulVec_zero, smul_zero]
  smul_mem' := fun c x hx p hp => by rw [mulVec_smul, hx p hp, smul_comm]

theorem dF_eig {F : MvPolynomial (Fin n) ℂ} (hF : F.IsHomogeneous N) (hinv : IsInvForm W F) {w : W} {u : ℂ} (hN : 0 < N) (hu : u ^ N = 1) {v : Fin n → ℂ}
    (hv : mat w *ᵥ v = u • v) (y : Fin n → ℂ) : (mat w *ᵥ y) ⬝ᵥ grad F v = u * (y ⬝ᵥ grad F v) := by
  have h1 : NCL.sub (mat w) F = F := MvPolynomial.funext fun x => by rw [NCL.eval_sub]; exact hinv w x
  have h2 := grad_sub (mat w) F v
  have h3 : grad F (u • v) = u ^ (N - 1) • grad F v := funext fun s => hom_eval (hF.pderiv (i := s)) u v
  rw [h1, hv, h3, mulVec_smul] at h2
  have h4 : y ⬝ᵥ grad F v = u ^ (N - 1) * ((mat w *ᵥ y) ⬝ᵥ grad F v) := by
    conv_lhs => rw [h2]
    rw [dotProduct_smul, smul_eq_mul, dotProduct_mulVec, vecMul_transpose]
  rw [h4, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, hu, one_mul]

/-- the differential `dF(v)` at a vector `v` of `V_H`, not 0, does not vanish on `V_H` (mean over `H`) -/
theorem dF_ne (hfin : Finite W) (hN : 0 < N) {F : MvPolynomial (Fin n) ℂ} (hF : F.IsHomogeneous N) (hinv : IsInvForm W F)
    (hcrit : ∀ v, grad F v = 0 → v = 0) (H : Subgroup (W × rootsOfUnity N ℂ)) : ∀ v ∈ VH H, v ≠ 0 → ∃ y ∈ VH H, y ⬝ᵥ grad F v ≠ 0 := by
  classical
  intro v hv hv0
  have : NeZero N := ⟨by omega⟩
  have := hfin
  have := Fintype.ofFinite H
  obtain ⟨y0, hy0⟩ : ∃ y0 : Fin n → ℂ, y0 ⬝ᵥ grad F v ≠ 0 := by
    by_contra h; push Not at h
    exact hv0 (hcrit v (dotProduct_eq_zero_iff.mp fun w => by rw [dotProduct_comm]; exact h w))
  let c : H → ℂ := fun p => ((p.1.2 : ℂˣ) : ℂ)
  have hc0 : ∀ p, c p ≠ 0 := fun p => Units.ne_zero _
  have hcN : ∀ p, c p ^ N = 1 := fun p => by
    have := (mem_rootsOfUnity' N _).mp p.1.2.2; exact this
  have hcm : ∀ p q, c (p * q) = c p * c q := fun p q => by simp [c]
  let y : Fin n → ℂ := ∑ p : H, (c p)⁻¹ • (mat p.1.1 *ᵥ y0)
  refine ⟨y, fun q hq => ?_, ?_⟩
  · let q' : H := ⟨q, hq⟩
    change mat q.1 *ᵥ y = c q' • y
    simp only [y]
    rw [mulVec_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft q') _ _ fun p => ?_
    rw [Equiv.coe_mulLeft, hcm, mulVec_smul, smul_smul, _root_.mul_inv_rev, mul_comm (c p)⁻¹, ← mul_assoc, mul_inv_cancel₀ (hc0 q'), one_mul]
    congr 1
    exact (mat_mulVec _ _ _).symm
  · have h1 : y ⬝ᵥ grad F v = Fintype.card H * (y0 ⬝ᵥ grad F v) := by
      simp only [y]
      rw [sum_dotProduct]
      have h2 : ∀ p : H, ((c p)⁻¹ • (mat p.1.1 *ᵥ y0)) ⬝ᵥ grad F v = y0 ⬝ᵥ grad F v := fun p => by
        rw [smul_dotProduct, dF_eig hF hinv (by omega) (hcN p) (hv p.1 p.2), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hc0 p), one_mul]
      simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h1]
    exact mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hy0

/-- the orbits of `W` on `{F = 1}` -/
def orb (W : Subgroup (GL (Fin n) ℂ)) (F : MvPolynomial (Fin n) ℂ) : Setoid (Fib F) where
  r v v' := ∃ w : W, mat w *ᵥ v.1 = v'.1
  iseqv := ⟨fun v => ⟨1, one_mulVec _⟩, fun {v v'} ⟨w, h⟩ => ⟨w⁻¹, by rw [← h, ← mat_mulVec, inv_mul_cancel]; exact one_mulVec _⟩,
    fun {v v' v''} ⟨w, h⟩ ⟨w', h'⟩ => ⟨w' * w, by rw [mat_mulVec, h, h']⟩⟩

theorem basic_zero (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d) (hd : ∀ i, 0 < d i) (x : Fin n → ℂ)
    (hx : ∀ i, eval x (f i) = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := ComplexParking.orbit_inv hfin hf (x := x) (x' := 0) fun i => by
    have h1 := hom_eval (hf.hom i) 0 0
    rw [zero_smul, zero_pow (hd i).ne', zero_mul] at h1
    rw [hx i, h1]
  have h2 : mat w⁻¹ *ᵥ (mat w *ᵥ x) = x := by rw [← mat_mulVec, inv_mul_cancel]; exact one_mulVec x
  rw [← h2, hw, mulVec_zero]

/-- the polynomial `G` with `F = G(f_1, .., f_n)` has no critical point other than 0 -/
theorem G_crit (hfin : Finite W) {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hf : BasicInv W f d)
    {F G : MvPolynomial (Fin n) ℂ} (hFG : F = aeval f G) (hcrit : ∀ v, grad F v = 0 → v = 0) (z : Fin n → ℂ) (hz : grad G z = 0) : z = 0 := by
  obtain ⟨x, hx⟩ := basic_surj hfin hf z
  have hx' : (fun i => eval x (f i)) = z := funext hx
  have h1 : x = 0 := hcrit x (by rw [hFG]; exact grad_aeval f G x (by rw [hx']; exact hz))
  rw [← hx']; funext i
  have h2 := hom_eval (hf.hom i) 0 0
  rw [zero_smul, zero_pow (deg_pos hfin hf i).ne', zero_mul] at h2
  rw [h1]; exact h2

theorem n_pos (hW : IsCRG W) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · obtain ⟨w, hw⟩ := hW.nontriv
    exact absurd (mat_ext fun x => Subsingleton.elim _ _) hw
  · exact h

/-- **clause (b)**: the orbit space of `{F = 1}` -/
theorem clause_b (hM : MilnorBouquet) (hMO : MilnorOrlik) (hn : 0 < n) (hfin : Finite W) {d : Fin n → ℕ} (hd : IsDegrees W d) {F : MvPolynomial (Fin n) ℂ} (hF : F.IsHomogeneous N)
    (hinv : IsInvForm W F) (hcrit : ∀ v, grad F v = 0 → v = 0) :
    ∃ μ : ℕ, (μ : ℚ) = ∏ i, ((N : ℚ) - d i) / d i ∧ HomotopyEquivalent (Quotient (orb W F)) (SphereWedge (n - 1) μ) ∧ (μ = 0 ↔ ∃ i, d i = N) := by
  obtain ⟨f, hf⟩ := hd
  have hd := deg_pos hfin hf
  obtain ⟨G0, hG0⟩ := hf.gen F hinv
  obtain ⟨G, hG, hFG⟩ := exists_G hf.hom hF hG0
  obtain ⟨μ, h1, h2, h3⟩ := base_wedge hM hMO hn hd hG (G_crit hfin hf hFG hcrit)
  obtain ⟨e⟩ := base_homeo hf.hom hd (basic_zero hfin hf hd) (basic_surj hfin hf) hFG (orb W F) fun v v' =>
    ⟨fun ⟨w, h⟩ i => by rw [← h, hf.inv], fun h => ComplexParking.orbit_inv hfin hf h⟩
  exact ⟨μ, h1, he_left e h2, h3⟩

end CRGFIB

end

section

open MvPolynomial Module Matrix Topology Filter

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent)

open NCL.Dat (grad hom_eval)

open ComplexParking (mat mat_mulVec mat_ext IsRefl IsFinIrr IsCRG BasicInv IsDegrees)

variable {n N : ℕ} {W : Subgroup (GL (Fin n) ℂ)}

/-- a finite group that is generated by complex reflections; it can be reducible or trivial -/
structure IsReflGroup (W : Subgroup (GL (Fin n) ℂ)) : Prop where
  finite : Finite W
  gen : Subgroup.closure {r : W | IsRefl r} = ⊤

/-- `F` is a `W`-invariant form of degree `N`, and `dF(v) = 0` only at `v = 0` -/
structure IsCritForm (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop where
  hom : F.IsHomogeneous N
  inv : IsInvForm W F
  crit : ∀ v, grad F v = 0 → v = 0

/-- `X` has the homotopy type of a wedge of `m` spheres of dimension `d - 1`; for `d = 0` it is empty (the sphere of dimension -1) -/
def IsWedge (X : Type) [TopologicalSpace X] (d m : ℕ) : Prop := (d = 0 → IsEmpty X) ∧ (0 < d → HomotopyEquivalent X (SphereWedge (d - 1) m))

/-- a space of the homotopy type of a wedge of 0 spheres is contractible -/
theorem contr_of_zero {X : Type} [TopologicalSpace X] {e : ℕ} (h : HomotopyEquivalent X (SphereWedge e 0)) : ContractibleSpace X := by
  have hpt : ∀ y : SphereWedge e 0, y = Quotient.mk (PaperIV.wedgeRelation e 0) (.inr ()) := by
    intro y
    induction y using Quotient.inductionOn with
    | h y =>
      rcases y with ⟨i, x⟩ | u
      · exact i.elim0
      · rfl
  let u : Unique (SphereWedge e 0) := ⟨⟨Quotient.mk (PaperIV.wedgeRelation e 0) (.inr ())⟩, hpt⟩
  obtain ⟨g⟩ := he_iff.mp h
  exact g.contractibleSpace

/-- **clause (b), for each finite reflection group**, relative to Milnor and Milnor-Orlik: the orbit space of `{F = 1}` -/
theorem fibre_base (hM : MilnorBouquet) (hMO : MilnorOrlik) (hn : 0 < n) (hW : IsReflGroup W) {d : Fin n → ℕ} (hd : IsDegrees W d) {F : MvPolynomial (Fin n) ℂ}
    (hF : IsCritForm W N F) :
    (∃ μ : ℕ, (μ : ℚ) = ∏ i, ((N : ℚ) - d i) / d i ∧ IsWedge (Quotient (orb W F)) n μ ∧ (μ = 0 ↔ ∃ i, d i = N)) ∧
    (ContractibleSpace (Quotient (orb W F)) ↔ ∃ i, d i = N) := by
  obtain ⟨μ, h1, h2, h3⟩ := clause_b hM hMO hn hW.finite hd hF.hom hF.inv hF.crit
  refine ⟨⟨μ, h1, ⟨fun h => absurd h hn.ne', fun _ => h2⟩, h3⟩, fun h => h3.mp ?_, fun h => contr_of_zero (h3.mpr h ▸ h2)⟩
  by_contra h0
  obtain ⟨g⟩ := he_iff.mp h2
  exact wedge_not_contr (Nat.pos_of_ne_zero h0) g.symm.contractibleSpace

end CRGFIB

end
