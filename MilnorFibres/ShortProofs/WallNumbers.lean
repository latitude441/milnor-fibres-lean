/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.WallTurns

/-!
# Lemma 3.2, step: the numbers of the half turns and the scaling along the tree

HAND PROOF. (1) `nums`. Let `j ≠ l`. Take `N` = all nodes but `j`, `l`, and `z = ∑_{k ∈ N} ω_k`, a point in the interior of the common face of `H_j` and `H_l`. If `j`, `l` are in different components, then `m_jl = 2` and the number is `0 = Γ_jl`.
If they are in one component, it is `{j, l}`, it is irreducible, so `m_jl ≥ 3`, and the rank-two result gives `ℓ'_j(p'_l) = ℓ'_l(p'_j) = i^m Γ_jl`. By the comparison `ℓ_j(p_l) = i^m Γ_jl β` and `ℓ_l(p_j) = i^m Γ_jl β^{-1}` with `β = A_l / A_j > 0`.
(2) `scale`. The Coxeter diagram is a tree. Going out from a root of the tree, choose for each child a positive factor `c` relative to its parent; then `c_l ℓ_j(p_l) = i^m Γ_jl c_j` on each edge, in both directions, as the two numbers `β` of an edge are inverse to each other. If `m_jl = 2`, both sides are `0`. QED

FIDELITY STATEMENT. A support file of Lemma 3.2. `Ga M j k = 2 cos (π/m_jk) = Γ_jk`. `a j k` is the number with `T_j p_k = p_k + a_jk p_j`. That the half turns have this form, and `1 + a_jj = (-1)^(m+1)`, is the general result `HREALM.numbers` of the library. No published theorem is a hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
namespace MilnorFibres.WallNumbers
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSLINK (em pcs pchi Comps)
open SOLM (IsSolm)
open HREALM (EBm IsTurnm)
open OBEDGE (tube re2c cCh oCh prR pr_re2c isOpen_tube convex_tube)
open CLRANK2
open MilnorFibres.WallLocal MilnorFibres.WallCompare MilnorFibres.WallTurns MilnorFibres.WallRankTwo
attribute [local instance] FUSSLINK.setFin
local notation "gf" => F16.CoxeterMatrix.geometricForm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `Γ_jl = 2 cos (π / m_jl)` -/
def Ga (M : CoxeterMatrix B) (j k : B) : ℝ := 2 * Real.cos (Real.pi / M j k)

theorem conj_num {c : ℂ} {t : ℝ} (h : (starRingEnd ℂ) c = (-Complex.I) ^ m * (t : ℂ)) : c = Complex.I ^ m * (t : ℂ) := by
  have := congrArg (starRingEnd ℂ) h
  simpa using this

/-- rank two: both numbers are `i^m Γ` -/
theorem two_nums {w b : B} (r : R2 χ w b) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) {a : B → B → ℂ}
    (ha : ∀ j k, IsTurnm cs χ m (-1) j (p k) fun z => p k z + (starRingEnd ℂ) (a j k) * p j z) (hd : ∀ j, 1 + a j j = (-1) ^ (m + 1)) :
    a w b = Complex.I ^ m * (Ga M w b : ℂ) ∧ a b w = Complex.I ^ m * (Ga M b w : ℂ) := by
  have hp : ORTHM.IsEdgeBasism cs χ m ω p := ⟨E.bv, E.edge cs hω⟩
  have hc : 1 + (starRingEnd ℂ) (a w w) = (-1) ^ (m + 1) := by
    have := congrArg (starRingEnd ℂ) (hd w)
    simpa using this
  have ho : χ.order = M w b := order_eq r
  have h1 := num_two r hm hω E (ha w b) (ha w w) hc
  have h2 := num_two r hm hω E (a := (starRingEnd ℂ) (a b w)) (HREALM.turn_congr cs χ m (NUMM.turn_sg r (ha b w)) (fun z hz => (RK2M.p_sg r hm hω hp (subset_closure hz)).symm) fun z hz => by
    rw [RK2M.p_sg r hm hω hp (subset_closure hz), RK2M.p_sg' r hm hω hp (subset_closure hz)]) (ha w w) hc
  rw [ho] at h1 h2
  refine ⟨conj_num h1, conj_num ?_⟩
  rw [h2]; unfold Ga; rw [M.symmetric b w]

/-- two different nodes of one colour commute -/
theorem two_of_col {j l : B} (hjl : j ≠ l) (h : χ.colour j = χ.colour l) : M j l = 2 := by
  have h1 := χ.comm j l h
  have h2 : (cs.simple j * cs.simple l) ^ 2 = 1 := by
    rw [pow_two, mul_assoc, ← mul_assoc (cs.simple l), ← h1.eq, mul_assoc (cs.simple j), cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
  have h3 : M j l ∣ 2 := by rw [← F16.Glue.orderOf_simple_mul_simple cs j l]; exact orderOf_dvd_of_pow_eq_one h2
  have h4 : M j l ≠ 1 := M.off_diagonal j l hjl
  exact ((Nat.dvd_prime Nat.prime_two).1 h3).resolve_left h4

theorem Ga_two {j l : B} (h : M j l = 2) : Ga M j l = 0 := by
  unfold Ga; rw [h]
  have : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by exact_mod_cast Real.cos_pi_div_two
  rw [this, mul_zero]

/-- **the numbers of the half turns**: `ℓ_j(p_l) = i^m μ`, `μ = Γ_jl β` with `β > 0`, and `ℓ_l(p_j) = i^m Γ_jl / β` -/
theorem nums (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) {a : B → B → ℂ}
    (ha : ∀ j k, IsTurnm cs χ m 1 j (p k) fun z => p k z + a j k * p j z) {j l : B} (hjl : j ≠ l) :
    ∃ β : ℝ, 0 < β ∧ a j l = Complex.I ^ m * ((Ga M j l * β : ℝ) : ℂ) ∧ a l j = Complex.I ^ m * ((Ga M j l * β⁻¹ : ℝ) : ℂ) := by
  classical
  obtain ⟨n, P, π, ω', p', q', T⟩ := st_ex hM χ hm hω E ((Finset.univ.erase j).erase l)
  have hj : j ∉ (Finset.univ.erase j).erase l := by simp
  have hl : l ∉ (Finset.univ.erase j).erase l := by simp
  have hN : ∀ i, i ∉ (Finset.univ.erase j).erase l → i = j ∨ i = l := fun i hi => by
    by_contra h; push Not at h; exact hi (by simp [h.1, h.2])
  obtain ⟨c, hjc⟩ := (T.hP.cover j).1 hj
  obtain ⟨d, hld⟩ := (T.hP.cover l).1 hl
  by_cases hcd : d = c
  · subst hcd
    obtain ⟨a', h1, h2, h3, -⟩ := HREALM.numbers (pcs cs (P d)) hm (T.hP.irr d) (T.hω' d) (T.E' d)
    have hall : ∀ i : P d, i = ⟨j, hjc⟩ ∨ i = ⟨l, hld⟩ := fun i => (hN i.1 ((T.hP.cover i.1).2 ⟨d, i.2⟩)).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
    have hM2 : M j l ≠ 2 := fun h => by
      have hne : (⟨j, hjc⟩ : P d) ≠ ⟨l, hld⟩ := fun h => hjl (congrArg Subtype.val h)
      obtain ⟨i, hi, hi'⟩ := CLHREAL.nbr (T.hP.irr d) (Fintype.one_lt_card_iff.2 ⟨_, _, hne⟩) ⟨j, hjc⟩
      have hil := (hall i).resolve_left hi
      subst hil
      exact hi' ((F73.RootApi.form_simpleRoot_eq_zero_iff (M := F13.restrictMatrix M (P d)) _ _ hi).2 (by show M l j = 2; rw [M.symmetric]; exact h))
    have hcol : χ.colour j ≠ χ.colour l := fun h => hM2 (two_of_col hjl h)
    have key : a' ⟨j, hjc⟩ ⟨l, hld⟩ = Complex.I ^ m * (Ga M j l : ℂ) ∧ a' ⟨l, hld⟩ ⟨j, hjc⟩ = Complex.I ^ m * (Ga M l j : ℂ) := by
      cases hcj : χ.colour j
      · have hcl : χ.colour l = true := by cases h : χ.colour l; exacts [absurd (hcj.trans h.symm) hcol, rfl]
        have r : R2 (pchi χ (P d)) ⟨j, hjc⟩ ⟨l, hld⟩ := ⟨T.hP.irr d, hcj, hcl, hall⟩
        exact two_nums r hm (T.hω' d) (T.E' d) h2 h3
      · have hcl : χ.colour l = false := by cases h : χ.colour l; exacts [rfl, absurd (hcj.trans h.symm) hcol]
        have r : R2 (pchi χ (P d)) ⟨l, hld⟩ ⟨j, hjc⟩ := ⟨T.hP.irr d, hcl, hcj, fun i => (hall i).symm⟩
        exact (two_nums r hm (T.hω' d) (T.E' d) h2 h3).symm
    obtain ⟨A, hA, hA1⟩ := T.loc d ⟨l, hld⟩
    obtain ⟨A', hA', hA2⟩ := T.loc d ⟨j, hjc⟩
    have e1 := num_same T ⟨j, hjc⟩ ⟨l, hld⟩ (Or.inl rfl) (ha j l) (h1 _ _) hA' hA1 hA2
    have e2 := num_same T ⟨l, hld⟩ ⟨j, hjc⟩ (Or.inl rfl) (ha l j) (h1 _ _) hA hA2 hA1
    have n1 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have n2 : (A' : ℂ) ≠ 0 := by exact_mod_cast hA'.ne'
    refine ⟨A / A', div_pos hA hA', ?_, ?_⟩
    · rw [key.1] at e1
      push_cast; field_simp; linear_combination e1
    · rw [key.2, show Ga M l j = Ga M j l from by unfold Ga; rw [M.symmetric]] at e2
      push_cast; field_simp; linear_combination e2
  · have h2 : M j l = 2 := T.hP.comm c d (Ne.symm hcd) j hjc l hld
    refine ⟨1, one_pos, ?_, ?_⟩
    · rw [Ga_two h2, num_diff T hcd ⟨j, hjc⟩ ⟨l, hld⟩ (Or.inl rfl) (ha j l)]; simp
    · rw [Ga_two h2, num_diff T (Ne.symm hcd) ⟨l, hld⟩ ⟨j, hjc⟩ (Or.inl rfl) (ha l j)]; simp

/-- **the scaling along the tree** -/
theorem scale (hM : IsIrreducible M) (hm : 1 ≤ m) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} (E : EBm cs χ m ω p q) {a : B → B → ℂ}
    (ha : ∀ j k, IsTurnm cs χ m 1 j (p k) fun z => p k z + a j k * p j z) :
    ∃ c : B → ℝ, (∀ j, 0 < c j) ∧ ∀ j k, j ≠ k → (c k : ℂ) * a j k = Complex.I ^ m * ((Ga M j k * c j : ℝ) : ℂ) := by
  classical
  have h1 : ∀ j k, ∃ β : ℝ, 0 < β ∧ (j ≠ k → a j k = Complex.I ^ m * ((Ga M j k * β : ℝ) : ℂ) ∧ a k j = Complex.I ^ m * ((Ga M j k * β⁻¹ : ℝ) : ℂ)) := fun j k => by
    by_cases h : j = k
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · obtain ⟨β, h2, h3⟩ := nums hM hm hω E ha h
      exact ⟨β, h2, fun _ => h3⟩
  choose β hβ hβ' using h1
  have hadj : ∀ j k, (F16.coxeterGraph M).Adj j k ↔ j ≠ k ∧ M j k ≠ 2 := fun j k => F13.Glue.coxeterGraph_adj_iff M j k
  have hGa : ∀ j k, j ≠ k → M j k ≠ 2 → 0 < Ga M j k := fun j k h h2 => by
    have h4 : M j k ≠ 1 := M.off_diagonal j k h
    have h5 : M j k ≠ 0 := by rw [← F16.Glue.orderOf_simple_mul_simple cs j k]; exact (orderOf_pos _).ne'
    have h6 : (3 : ℝ) ≤ M j k := by exact_mod_cast (by omega : 3 ≤ M j k)
    unfold Ga
    refine mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by have : 0 < Real.pi / M j k := div_pos Real.pi_pos (by linarith)
                                                        linarith [Real.pi_pos], ?_⟩)
    exact div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have hI : (Complex.I ^ m : ℂ) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  obtain ⟨c, hc, hst⟩ := CLNUM.tree_scale (F16.coxeterGraph M) (F24.Glue.coxeterGraph_isAcyclic cs) hM.2 χ.colour (fun u v h => F16.Glue.colour_ne_of_adj χ h) β (fun j k _ => hβ j k) fun j k h => by
    obtain ⟨h2, h3⟩ := (hadj j k).1 h
    have e1 := (hβ' j k h2).1
    have e2 := (hβ' k j (Ne.symm h2)).2
    rw [e1] at e2
    have e3 := mul_left_cancel₀ hI e2
    have e4 : Ga M j k * β j k = Ga M j k * (β k j)⁻¹ := by
      rw [show Ga M k j = Ga M j k from by unfold Ga; rw [M.symmetric]] at e3; exact_mod_cast e3
    rw [mul_left_cancel₀ (hGa j k h2 h3).ne' e4, inv_mul_cancel₀ (hβ k j).ne']
  refine ⟨c, hc, fun j k hjk => ?_⟩
  rw [(hβ' j k hjk).1]
  by_cases h : M j k = 2
  · rw [Ga_two h]; simp
  · rw [← hst j k ((hadj j k).2 ⟨hjk, h⟩)]; push_cast; ring
end MilnorFibres.WallNumbers
#print axioms MilnorFibres.WallNumbers.nums
#print axioms MilnorFibres.WallNumbers.scale
