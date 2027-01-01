/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step26.Glue
public import Library.MilnorBase.RootSystem.Main
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Branch nodes and arms of the diagram of a finite irreducible Coxeter group

HAND PROOF. The file proves `unitProof_D1`: the diagram is a tree; it has at most one branch node, and this node has degree 3; if there is a branch node, all labels are 3; at least one arm has one node, and at most one arm has three or more nodes.
(1) The form is positive definite. So for distinct nodes with weights w ≥ 0, not all 0, the sum Σ w_k² is larger than Σ c_e w w over chosen edges e, where c_e ≤ 2cos(π/m_e) (`test_pos`, `test_edges`). Here 2cos(π/m) is at least 1 for m ≥ 3 and at least √2 for m ≥ 4.
(2) These weights are against (1). Four neighbours: 2 at the node and 1, 1, 1, 1 (`no_four`). Three arms of length two: 3 at the node and 2, 1 on each arm (`no_three_arms`). Two arms of length three and one neighbour: 4 at the node, 3, 2, 1 on the two arms and 2 (`no_two_long_arms`). Two branch nodes: 2 on the path between them and 1 at two ends on each side (`two_branch`). A branch node and a label ≥ 4: 2 on the path, 1 at two ends on one side and √2 behind the edge with this label (`label_core`).
(3) The graph has no closed path, so the nodes in each test are distinct (`no_tri`, `no_c4`). In a long arm the nodes other than the branch node have degree at most 2, so it contains a chain of three nodes (`arm_chain`). With (2) this gives the clauses on the arms (`arms_b`, `arms_c`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace D1

open F26

def IsBranch {B : Type} (M : CoxeterMatrix B) (b : B) : Prop :=
  3 ≤ ((coxeterGraph M).neighborSet b).ncard

/-- Lines 1106-1107, "arm" of a node `b`: a connected component of the diagram with the node `b` deleted (the graph
induced on the other nodes); `A.supp` is its set of nodes. -/
abbrev Arm {B : Type} (M : CoxeterMatrix B) (b : B) : Type :=
  ((coxeterGraph M).induce ({b}ᶜ : Set B)).ConnectedComponent

def UNIT_D1 : Prop :=
  ∀ (B W : Type) [Fintype B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M →
    ((coxeterGraph M).IsTree ∧ (∀ b c : B, IsBranch M b → IsBranch M c → b = c) ∧
      (∀ b : B, IsBranch M b → ((coxeterGraph M).neighborSet b).ncard = 3) ∧
      (∀ b : B, IsBranch M b → ∀ i j : B, (coxeterGraph M).Adj i j → M i j = 3)) ∧
    (∀ b : B, IsBranch M b → ∃ A : Arm M b, A.supp.ncard = 1) ∧
    (∀ b : B, IsBranch M b → ∀ A A' : Arm M b, 3 ≤ A.supp.ncard → 3 ≤ A'.supp.ncard → A = A')

end D1

namespace D1Aux

open F26

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem gform_single (M : CoxeterMatrix B) (i j : B) (a b : ℝ) :
    F26.CoxeterMatrix.geometricForm M (Finsupp.single i a) (Finsupp.single j b) =
      a * b * (-Real.cos (Real.pi / ((M i j : ℕ) : ℝ))) := by
  simp [F26.CoxeterMatrix.geometricForm, Finsupp.linearCombination_single] <;> ring

theorem gform_sum {ι : Type} [Fintype ι] (M : CoxeterMatrix B) (v : ι → B) (w : ι → ℝ) :
    F26.CoxeterMatrix.geometricForm M (∑ k, Finsupp.single (v k) (w k)) (∑ k, Finsupp.single (v k) (w k)) =
      ∑ k, ∑ l, w k * w l * (-Real.cos (Real.pi / ((M (v k) (v l) : ℕ) : ℝ))) := by
  first
  | (simp only [map_sum, LinearMap.sum_apply, gform_single]; done)
  | (simp only [map_sum, LinearMap.sum_apply, gform_single]; exact Finset.sum_comm)

theorem test_pos {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (v : ι → B) (hv : Function.Injective v) (w : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : ∃ k, w k ≠ 0)
    (h : ι → ι → ℝ) (hh : ∀ k, h k k = 0)
    (hc : ∀ k l, k ≠ l → h k l + h l k ≤ 2 * Real.cos (Real.pi / ((M (v k) (v l) : ℕ) : ℝ))) :
    0 < ∑ k, w k ^ 2 - ∑ k, ∑ l, h k l * w k * w l := by
  classical
  have hxne : (∑ k, Finsupp.single (v k) (w k) : B →₀ ℝ) ≠ 0 := by
    obtain ⟨k, hk⟩ := hw
    intro h0
    have h1 : (∑ l, Finsupp.single (v l) (w l) : B →₀ ℝ) (v k) = w k := by
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        rw [Finsupp.single_apply, if_neg]
        intro e; exact hl (hv e)
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    rw [h0] at h1
    exact hk (by simpa using h1.symm)
  have hpos := F26.Glue.geometricForm_pos cs _ hxne
  rw [gform_sum] at hpos
  have key : ∀ k l, w k * w l * (-Real.cos (Real.pi / ((M (v k) (v l) : ℕ) : ℝ))) ≤
      (if k = l then w k ^ 2 else 0) - (h k l + h l k) / 2 * (w k * w l) := by
    intro k l
    by_cases e : k = l
    · subst e
      have h1 : ((M (v k) (v k) : ℕ) : ℝ) = 1 := by simp
      rw [h1, div_one, Real.cos_pi, if_pos rfl, hh]
      nlinarith
    · rw [if_neg e]
      have := hc k l e
      have hww := mul_nonneg (hw0 k) (hw0 l)
      nlinarith [mul_le_mul_of_nonneg_left this hww]
  have hsum : ∑ k, ∑ l, w k * w l * (-Real.cos (Real.pi / ((M (v k) (v l) : ℕ) : ℝ))) ≤
      ∑ k, ∑ l, ((if k = l then w k ^ 2 else 0) - (h k l + h l k) / 2 * (w k * w l)) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => key k l
  have hcomm : ∑ k, ∑ l, h l k * w k * w l = ∑ k, ∑ l, h k l * w k * w l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have e4 : ∑ k, ∑ l, (h k l + h l k) / 2 * (w k * w l) =
      (∑ k, ∑ l, h k l * w k * w l + ∑ k, ∑ l, h l k * w k * w l) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have e3 : ∑ k, ∑ l, (h k l + h l k) / 2 * (w k * w l) = ∑ k, ∑ l, h k l * w k * w l := by
    rw [e4, hcomm]; ring
  have e5 : ∑ k, ∑ l, (if k = l then w k ^ 2 else 0) = ∑ k, w k ^ 2 := by
    simp
  have e2 : ∑ k, ∑ l, ((if k = l then w k ^ 2 else 0) - (h k l + h l k) / 2 * (w k * w l)) =
      ∑ k, w k ^ 2 - ∑ k, ∑ l, h k l * w k * w l := by
    rw [show (∑ k, ∑ l, ((if k = l then w k ^ 2 else 0) - (h k l + h l k) / 2 * (w k * w l))) =
        ∑ k, ∑ l, (if k = l then w k ^ 2 else 0) - ∑ k, ∑ l, (h k l + h l k) / 2 * (w k * w l) by
          simp only [Finset.sum_sub_distrib]]
    rw [e3, e5]
  linarith [hpos, hsum, e2]

theorem cos_ge_half {m : ℕ} (hm : 3 ≤ m) : (1:ℝ)/2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm' : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h3 : (0:ℝ) < 3 := by norm_num
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · linarith [Real.pi_pos]
  · first
    | exact div_le_div_of_nonneg_left Real.pi_pos.le h3 hm'
    | gcongr

theorem cos_ge_sqrt {m : ℕ} (hm : 4 ≤ m) : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hm' : (4:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have h3 : (0:ℝ) < 4 := by norm_num
  rw [← Real.cos_pi_div_four]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · linarith [Real.pi_pos]
  · first
    | exact div_le_div_of_nonneg_left Real.pi_pos.le h3 hm'
    | gcongr

theorem cos_nonneg_of_ne_one {m : ℕ} (hm : m ≠ 1) : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 0 := by omega
    subst this; simp
  · have hm' : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast h
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    · have : 0 ≤ Real.pi / (m:ℝ) := by positivity
      linarith [Real.pi_pos]
    · have : Real.pi / (m:ℝ) ≤ Real.pi / 2 := by
        first
        | exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm'
        | gcongr
      exact this

theorem adj_iff (M : CoxeterMatrix B) (i j : B) :
    (coxeterGraph M).Adj i j ↔ i ≠ j ∧ M i j ≠ 2 := by
  simp [coxeterGraph, SimpleGraph.fromRel_adj, M.symmetric j i]

theorem three_le {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) : 3 ≤ M i j := by
  rw [adj_iff] at h
  have h0 := F26.Glue.coxeterMatrix_ne_zero cs i j
  have h1 := M.off_diagonal i j h.1
  have h2 := h.2
  omega

theorem E_one_le {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) {i j : B}
    (h : (coxeterGraph M).Adj i j) : (1:ℝ) ≤ 2 * Real.cos (Real.pi / ((M i j : ℕ) : ℝ)) := by
  have := cos_ge_half (three_le cs h)
  linarith

theorem test_edges {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ]
    (v : ι → B) (hv : Function.Injective v) (w : ι → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw : ∃ k, w k ≠ 0)
    (src dst : κ → ι) (c : κ → ℝ)
    (hsd : ∀ e, src e ≠ dst e)
    (hinj : ∀ e e', src e = src e' → dst e = dst e' → e = e')
    (hanti : ∀ e e', src e = dst e' → dst e = src e' → False)
    (hE : ∀ e, c e ≤ 2 * Real.cos (Real.pi / ((M (v (src e)) (v (dst e)) : ℕ) : ℝ))) :
    0 < ∑ k, w k ^ 2 - ∑ e, c e * w (src e) * w (dst e) := by
  have hsum : ∑ k, ∑ l, (∑ e, if src e = k ∧ dst e = l then c e else 0) * w k * w l =
      ∑ e, c e * w (src e) * w (dst e) := by
    have h1 : ∀ k l, (∑ e, if src e = k ∧ dst e = l then c e else 0) * w k * w l =
        ∑ e, if src e = k ∧ dst e = l then c e * w k * w l else 0 := by
      intro k l
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs <;> simp
    simp only [h1]
    have h2 : ∑ k, ∑ l, ∑ e, (if src e = k ∧ dst e = l then c e * w k * w l else 0) =
        ∑ e, ∑ k, ∑ l, (if src e = k ∧ dst e = l then c e * w k * w l else 0) := by
      calc ∑ k, ∑ l, ∑ e, (if src e = k ∧ dst e = l then c e * w k * w l else 0)
          = ∑ k, ∑ e, ∑ l, (if src e = k ∧ dst e = l then c e * w k * w l else 0) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ e, ∑ k, ∑ l, (if src e = k ∧ dst e = l then c e * w k * w l else 0) :=
            Finset.sum_comm
    rw [h2]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (src e)]
    · rw [Finset.sum_eq_single (dst e)]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; apply Finset.sum_eq_zero; intro l _; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have key := test_pos cs v hv w hw0 hw (fun k l => ∑ e, if src e = k ∧ dst e = l then c e else 0) ?_ ?_
  · rw [hsum] at key; exact key
  · intro k
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hsd e (h1.trans h2.symm)
  · intro k l hkl
    have hne : M (v k) (v l) ≠ 1 := M.off_diagonal _ _ (fun e => hkl (hv e))
    have hcos := cos_nonneg_of_ne_one hne
    by_cases h1 : ∃ e, src e = k ∧ dst e = l
    · obtain ⟨e, he1, he2⟩ := h1
      have e1 : (∑ e', if src e' = k ∧ dst e' = l then c e' else 0) = c e := by
        rw [Finset.sum_eq_single e]
        · simp [he1, he2]
        · intro e' _ hne'
          rw [if_neg]
          rintro ⟨a, b⟩
          exact hne' (hinj e' e (a.trans he1.symm) (b.trans he2.symm))
        · intro h; exact absurd (Finset.mem_univ _) h
      have e2 : (∑ e', if src e' = l ∧ dst e' = k then c e' else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro e' _
        rw [if_neg]
        rintro ⟨a, b⟩
        exact hanti e e' (he1.trans b.symm) (he2.trans a.symm)
      show (∑ e', if src e' = k ∧ dst e' = l then c e' else 0) +
        (∑ e', if src e' = l ∧ dst e' = k then c e' else 0) ≤ _
      rw [e1, e2]
      have := hE e
      rw [he1, he2] at this
      linarith
    · by_cases h2 : ∃ e, src e = l ∧ dst e = k
      · obtain ⟨e, he1, he2⟩ := h2
        have e1 : (∑ e', if src e' = l ∧ dst e' = k then c e' else 0) = c e := by
          rw [Finset.sum_eq_single e]
          · simp [he1, he2]
          · intro e' _ hne'
            rw [if_neg]
            rintro ⟨a, b⟩
            exact hne' (hinj e' e (a.trans he1.symm) (b.trans he2.symm))
          · intro h; exact absurd (Finset.mem_univ _) h
        have e2 : (∑ e', if src e' = k ∧ dst e' = l then c e' else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro e' _
          rw [if_neg]
          rintro ⟨a, b⟩
          exact hanti e e' (he1.trans b.symm) (he2.trans a.symm)
        show (∑ e', if src e' = k ∧ dst e' = l then c e' else 0) +
          (∑ e', if src e' = l ∧ dst e' = k then c e' else 0) ≤ _
        rw [e1, e2]
        have := hE e
        rw [he1, he2, M.symmetric (v l) (v k)] at this
        linarith
      · have e1 : (∑ e', if src e' = k ∧ dst e' = l then c e' else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro e' _
          rw [if_neg]
          rintro ⟨a, b⟩
          exact h1 ⟨e', a, b⟩
        have e2 : (∑ e', if src e' = l ∧ dst e' = k then c e' else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro e' _
          rw [if_neg]
          rintro ⟨a, b⟩
          exact h2 ⟨e', a, b⟩
        show (∑ e', if src e' = k ∧ dst e' = l then c e' else 0) +
          (∑ e', if src e' = l ∧ dst e' = k then c e' else 0) ≤ _
        rw [e1, e2]
        linarith

theorem inj_of_lt {N : ℕ} (v : Fin N → B) (h : ∀ i j : Fin N, i < j → v i ≠ v j) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact h i j hl hij
  · exact h j i hl hij.symm

theorem no_four {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (b : B) (f : Fin 4 → B)
    (hf : Function.Injective f) (hadj : ∀ i, (coxeterGraph M).Adj b (f i)) : False := by
  have hinj : Function.Injective (Fin.cons b f : Fin 5 → B) := by
    rw [Fin.cons_injective_iff]
    exact ⟨by rintro ⟨i, hi⟩; exact (hadj i).ne hi.symm, hf⟩
  have h := test_edges cs (Fin.cons b f : Fin 5 → B) hinj (![2,1,1,1,1] : Fin 5 → ℝ)
    (by intro k; fin_cases k <;> norm_num) ⟨0, by norm_num⟩
    (fun _ => (0 : Fin 5)) (fun i : Fin 4 => i.succ) (fun _ => (1:ℝ))
    (fun e => (Fin.succ_ne_zero e).symm)
    (fun e e' _ h => Fin.succ_injective _ h)
    (fun e e' h _ => Fin.succ_ne_zero e' h.symm)
    (fun e => by simpa using E_one_le cs (hadj e))
  simp [Fin.sum_univ_succ] at h
  norm_num at h

theorem no_three_arms {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (b : B)
    (u : Fin 3 → Fin 2 → B)
    (hnb : ∀ i, (coxeterGraph M).Adj b (u i 0)) (hna : ∀ i, (coxeterGraph M).Adj (u i 0) (u i 1))
    (huu : ∀ i t j s, u i t = u j s ↔ (i = j ∧ t = s)) (hub : ∀ i t, u i t ≠ b) : False := by
  have hv : Function.Injective (![b, u 0 0, u 1 0, u 2 0, u 0 1, u 1 1, u 2 1] : Fin 7 → B) := by
    apply inj_of_lt
    intro i j hij
    have h1 : ∀ i t, b ≠ u i t := fun i t => (hub i t).symm
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp [huu, hub, h1]
  have h := test_edges cs (![b, u 0 0, u 1 0, u 2 0, u 0 1, u 1 1, u 2 1] : Fin 7 → B) hv
    (![3,2,2,2,1,1,1] : Fin 7 → ℝ)
    (by intro k; fin_cases k <;> norm_num) ⟨0, by norm_num⟩
    (![0,0,0,1,2,3] : Fin 6 → Fin 7) (![1,2,3,4,5,6] : Fin 6 → Fin 7) (fun _ => (1:ℝ))
    (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · simpa using E_one_le cs (hnb 0)
      · simpa using E_one_le cs (hnb 1)
      · simpa using E_one_le cs (hnb 2)
      · simpa using E_one_le cs (hna 0)
      · simpa using E_one_le cs (hna 1)
      · simpa using E_one_le cs (hna 2))
  simp [Fin.sum_univ_succ] at h
  norm_num at h

theorem no_two_long_arms {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (b n3 : B)
    (u : Fin 2 → Fin 3 → B)
    (h0 : ∀ j, (coxeterGraph M).Adj b (u j 0)) (h1 : ∀ j, (coxeterGraph M).Adj (u j 0) (u j 1))
    (h2 : ∀ j, (coxeterGraph M).Adj (u j 1) (u j 2)) (h3 : (coxeterGraph M).Adj b n3)
    (huu : ∀ i t j s, u i t = u j s ↔ (i = j ∧ t = s)) (hub : ∀ i t, u i t ≠ b)
    (hun : ∀ i t, u i t ≠ n3) : False := by
  have hv : Function.Injective
      (![b, u 0 0, u 0 1, u 0 2, u 1 0, u 1 1, u 1 2, n3] : Fin 8 → B) := by
    apply inj_of_lt
    intro i j hij
    have e1 : ∀ i t, b ≠ u i t := fun i t => (hub i t).symm
    have e2 : ∀ i t, n3 ≠ u i t := fun i t => (hun i t).symm
    have e3 : b ≠ n3 := h3.ne
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hij; decide) | simp [huu, hub, hun, e1, e2, e3]
  have h := test_edges cs (![b, u 0 0, u 0 1, u 0 2, u 1 0, u 1 1, u 1 2, n3] : Fin 8 → B) hv
    (![4,3,2,1,3,2,1,2] : Fin 8 → ℝ)
    (by intro k; fin_cases k <;> norm_num) ⟨0, by norm_num⟩
    (![0,1,2,0,4,5,0] : Fin 7 → Fin 8) (![1,2,3,4,5,6,7] : Fin 7 → Fin 8) (fun _ => (1:ℝ))
    (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · simpa using E_one_le cs (h0 0)
      · simpa using E_one_le cs (h1 0)
      · simpa using E_one_le cs (h2 0)
      · simpa using E_one_le cs (h0 1)
      · simpa using E_one_le cs (h1 1)
      · simpa using E_one_le cs (h2 1)
      · simpa using E_one_le cs h3)
  simp [Fin.sum_univ_succ] at h
  norm_num at h

theorem path_pend {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (n : ℕ) (f : ℕ → B)
    (hf : ∀ s t, s ≤ n → t ≤ n → f s = f t → s = t)
    (hadj : ∀ t, t < n → (coxeterGraph M).Adj (f t) (f (t+1)))
    {m : ℕ} (u : Fin m → B) (wp cp : Fin m → ℝ) (pos : Fin m → Fin (n+1))
    (hu : Function.Injective u) (hout : ∀ k t, t ≤ n → u k ≠ f t) (hwp : ∀ k, 0 ≤ wp k)
    (hE : ∀ k, cp k ≤ 2 * Real.cos (Real.pi / ((M (f (pos k).val) (u k) : ℕ) : ℝ))) :
    0 < (4 * ((n:ℝ) + 1) + ∑ k, wp k ^ 2) - (4 * (n:ℝ) + ∑ k, cp k * 2 * wp k) := by
  have hv : Function.Injective
      (Sum.elim (fun s : Fin (n+1) => f s.val) u : Fin (n+1) ⊕ Fin m → B) := by
    apply Function.Injective.sumElim
    · intro s s' h
      exact Fin.ext (hf _ _ (Nat.le_of_lt_succ s.2) (Nat.le_of_lt_succ s'.2) h)
    · exact hu
    · intro s k h
      exact hout k s.val (Nat.le_of_lt_succ s.2) h.symm
  have h := test_edges cs _ hv
    (Sum.elim (fun _ : Fin (n+1) => (2:ℝ)) wp : Fin (n+1) ⊕ Fin m → ℝ)
    (by rintro (s | k) <;> simp [hwp]) ⟨Sum.inl 0, by simp⟩
    (Sum.elim (fun s : Fin n => (Sum.inl s.castSucc : Fin (n+1) ⊕ Fin m)) (fun k => Sum.inl (pos k)))
    (Sum.elim (fun s : Fin n => (Sum.inl s.succ : Fin (n+1) ⊕ Fin m)) (fun k => Sum.inr k))
    (Sum.elim (fun _ : Fin n => (1:ℝ)) cp)
    (by rintro (s | k) <;> simp [Fin.ext_iff])
    (by
      rintro (s | k) (s' | k') h1 h2 <;> simp [Fin.ext_iff] at h1 h2 ⊢ <;> omega)
    (by
      rintro (s | k) (s' | k') h1 h2 <;> simp [Fin.ext_iff] at h1 h2 ⊢ <;> omega)
    (by
      rintro (s | k)
      · simpa using E_one_le cs (hadj s.val s.2)
      · simpa using hE k)
  simp [Fintype.sum_sum_type] at h
  linarith

theorem exists_inj {S : Set B} {n : ℕ} (h : n ≤ S.ncard) :
    ∃ f : Fin n → B, Function.Injective f ∧ ∀ i, f i ∈ S := by
  classical
  have hc : Fintype.card S = S.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have : Nonempty (Fin n ↪ S) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, hc]; exact h
  obtain ⟨e⟩ := this
  exact ⟨fun i => (e i).1, fun a b hab => e.injective (Subtype.ext hab), fun i => (e i).2⟩

theorem ncard_erase_ge {S : Set B} {a : B} (ha : a ∈ S) {n : ℕ} (h : n + 1 ≤ S.ncard) :
    n ≤ (S \ {a}).ncard := by
  first
  | (have := Set.ncard_diff_singleton_of_mem ha; omega)
  | (have := Set.ncard_diff_singleton_add_one ha; omega)

theorem no_tri {G : SimpleGraph B} (hG : G.IsAcyclic) {x y z : B} (h1 : G.Adj x y) (h2 : G.Adj y z)
    (h3 : G.Adj x z) : False := by
  have p1 : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, h1.ne, h2.ne, h3.ne]
  have p2 : (SimpleGraph.Walk.cons h3 SimpleGraph.Walk.nil).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, h3.ne]
  have := (hG.subsingleton_path x z).elim ⟨_, p1⟩ ⟨_, p2⟩
  have h5 := congrArg (fun r : G.Path x z => r.1.length) this
  simp at h5

theorem no_c4 {G : SimpleGraph B} (hG : G.IsAcyclic) {x z y y' : B} (hxz : x ≠ z) (hyy : y ≠ y')
    (h1 : G.Adj x y) (h2 : G.Adj y z) (h3 : G.Adj x y') (h4 : G.Adj y' z) : False := by
  have p1 : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, h1.ne, h2.ne, hxz]
  have p2 : (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, h3.ne, h4.ne, hxz]
  have := (hG.subsingleton_path x z).elim ⟨_, p1⟩ ⟨_, p2⟩
  have h5 := congrArg (fun r : G.Path x z => r.1.support) this
  simp at h5
  exact hyy h5

theorem path_snd {G : SimpleGraph B} (hG : G.IsAcyclic) {b c y : B} (p : G.Walk b c)
    (hp : p.IsPath) (hbc : b ≠ c) (h1 : G.Adj b y) (h2 : G.Adj y c) : p.getVert 1 = y := by
  have q : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, h1.ne, h2.ne, hbc]
  have := (hG.subsingleton_path b c).elim ⟨p, hp⟩ ⟨_, q⟩
  have h5 := congrArg (fun r : G.Path b c => r.1.getVert 1) this
  first
  | exact h5
  | simpa [SimpleGraph.Walk.getVert] using h5

theorem path_data {G : SimpleGraph B} (hc : G.Connected) (b c : B) :
    ∃ p : G.Walk b c, p.IsPath ∧ p.length = G.dist b c ∧
      (∀ s t, s ≤ p.length → t ≤ p.length → p.getVert s = p.getVert t → s = t) ∧
      (∀ t, t < p.length → G.Adj (p.getVert t) (p.getVert (t+1))) ∧
      (∀ t, t ≤ p.length → G.dist b (p.getVert t) = t ∧ G.dist (p.getVert t) c = p.length - t) := by
  obtain ⟨p, hp, hlen⟩ := hc.exists_path_of_dist b c
  refine ⟨p, hp, hlen, fun s t hs ht h => hp.getVert_injOn hs ht h,
    fun t ht => p.adj_getVert_succ ht, ?_⟩
  intro t ht
  have h1 : G.dist b (p.getVert t) ≤ t := by
    have := SimpleGraph.dist_le (p.take t)
    rw [SimpleGraph.Walk.take_length, inf_eq_left.mpr ht] at this
    exact this
  have h2 : G.dist (p.getVert t) c ≤ p.length - t := by
    have := SimpleGraph.dist_le (p.drop t)
    rwa [SimpleGraph.Walk.drop_length] at this
  have h3 : G.dist b c ≤ G.dist b (p.getVert t) + G.dist (p.getVert t) c := hc.dist_triangle
  constructor <;> omega

theorem boundary {V : Type} (H : SimpleGraph V) {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∉ S)
    (hr : H.Reachable x y) : ∃ s ∈ S, ∃ t, t ∉ S ∧ H.Adj s t := by
  obtain ⟨p⟩ := hr
  obtain ⟨d, _, h1, h2⟩ := p.exists_boundary_dart S hx hy
  exact ⟨d.fst, h1, d.snd, h2, d.adj⟩

theorem arm_out {V : Type} [Finite V] (H : SimpleGraph V) (C : H.ConnectedComponent) (S : Set V)
    (hS : S ⊆ C.supp) (hlt : S.ncard < C.supp.ncard) {x : V} (hx : x ∈ S) :
    ∃ s ∈ S, ∃ t, t ∉ S ∧ t ∈ C.supp ∧ H.Adj s t := by
  have : ∃ y ∈ C.supp, y ∉ S := by
    by_contra hne
    push_neg at hne
    exact absurd (Set.ncard_le_ncard hne) (not_le.mpr hlt)
  obtain ⟨y, hy, hyS⟩ := this
  have hxC := hS hx
  have hr : H.Reachable x y := by
    have h1 : H.connectedComponentMk x = C := hxC
    have h2 : H.connectedComponentMk y = C := hy
    exact SimpleGraph.ConnectedComponent.eq.mp (h1.trans h2.symm)
  obtain ⟨s, hs, t, ht, hadj⟩ := boundary H hx hyS hr
  refine ⟨s, hs, t, ht, ?_, hadj⟩
  have hsC : H.connectedComponentMk s = C := hS hs
  show H.connectedComponentMk t = C
  rw [← hsC]
  exact SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable

abbrev Hb (M : CoxeterMatrix B) (b : B) : SimpleGraph ↥({b}ᶜ : Set B) :=
  (coxeterGraph M).induce ({b}ᶜ : Set B)

def InArm {M : CoxeterMatrix B} {b : B} (A : (Hb M b).ConnectedComponent) (x : B) : Prop :=
  ∃ h : x ∈ ({b}ᶜ : Set B), (Hb M b).connectedComponentMk ⟨x, h⟩ = A

theorem InArm.ne {M : CoxeterMatrix B} {b : B} {A : (Hb M b).ConnectedComponent} {x : B}
    (h : InArm A x) : x ≠ b := Set.mem_compl_singleton_iff.mp h.1

theorem inArm_of_adj {M : CoxeterMatrix B} {b : B} {A : (Hb M b).ConnectedComponent} {s t : B}
    (hs : InArm A s) (hadj : (coxeterGraph M).Adj s t) (ht : t ≠ b) : InArm A t := by
  obtain ⟨h, hmk⟩ := hs
  have ht' : t ∈ ({b}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr ht
  refine ⟨ht', ?_⟩
  rw [← hmk]
  exact SimpleGraph.ConnectedComponent.eq.mpr
    (show (Hb M b).Adj ⟨t, ht'⟩ ⟨s, h⟩ from hadj.symm).reachable

theorem arm_chain (hconn : (coxeterGraph M).Connected) (b : B)
    (hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b)
    (A : (Hb M b).ConnectedComponent) (hA : 3 ≤ A.supp.ncard) :
    ∃ c : Fin 3 → B, (coxeterGraph M).Adj b (c 0) ∧ (coxeterGraph M).Adj (c 0) (c 1) ∧
      (coxeterGraph M).Adj (c 1) (c 2) ∧ (∀ t, InArm A (c t)) ∧ Function.Injective c := by
  classical
  have hmem : ∀ (x : ↥({b}ᶜ : Set B)), x ∈ A.supp ↔ (Hb M b).connectedComponentMk x = A :=
    fun x => Iff.rfl
  obtain ⟨x, hxadj, hxA⟩ : ∃ x, (coxeterGraph M).Adj b x ∧ InArm A x := by
    obtain ⟨y0, hy0⟩ : A.supp.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨w⟩ := hconn.preconnected y0.1 b
    have hy0A : InArm A y0.1 := ⟨y0.2, (hmem y0).mp hy0⟩
    have hbA : ¬ InArm A b := fun h => h.ne rfl
    obtain ⟨s, hs, t, ht, hadj⟩ :=
      boundary (coxeterGraph M) (S := {z | InArm A z}) hy0A hbA ⟨w⟩
    have htb : t = b := by
      by_contra htb
      exact ht (inArm_of_adj hs hadj htb)
    rw [htb] at hadj
    exact ⟨s, hadj.symm, hs⟩
  have hxb : x ≠ b := hxA.ne
  let x' : ↥({b}ᶜ : Set B) := ⟨x, hxA.1⟩
  have hx'mem : x' ∈ A.supp := (hmem x').mpr hxA.2
  obtain ⟨s1, hs1, t, ht, htA, hadj1⟩ := arm_out (Hb M b) A {x'}
    (Set.singleton_subset_iff.mpr hx'mem) (by rw [Set.ncard_singleton]; omega)
    (Set.mem_singleton x')
  have hs1' : s1 = x' := hs1
  rw [hs1'] at hadj1
  have hxy : (coxeterGraph M).Adj x t.1 := hadj1
  have htx : t ≠ x' := fun e => ht (by rw [e]; exact Set.mem_singleton _)
  have hyx : t.1 ≠ x := fun e => htx (Subtype.ext e)
  have htb : t.1 ≠ b := Set.mem_compl_singleton_iff.mp t.2
  obtain ⟨s2, hs2, t', ht', ht'A, hadj2⟩ := arm_out (Hb M b) A {x', t}
    (Set.insert_subset_iff.mpr ⟨hx'mem, Set.singleton_subset_iff.mpr htA⟩)
    (by rw [Set.ncard_pair htx.symm]; omega) (Set.mem_insert _ _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht' hs2
  have ht'b : t'.1 ≠ b := Set.mem_compl_singleton_iff.mp t'.2
  have ht'x : t'.1 ≠ x := fun e => ht'.1 (Subtype.ext e)
  have ht't : t'.1 ≠ t.1 := fun e => ht'.2 (Subtype.ext e)
  rcases hs2 with hs2 | hs2
  · exfalso
    rw [hs2] at hadj2
    have hxt' : (coxeterGraph M).Adj x t'.1 := hadj2
    have hsub : ({b, t.1, t'.1} : Set B) ⊆ (coxeterGraph M).neighborSet x := by
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      show (coxeterGraph M).Adj x z
      rcases hz with h | h | h
      · rw [h]; exact hxadj.symm
      · rw [h]; exact hxy
      · rw [h]; exact hxt'
    have h3 : ({b, t.1, t'.1} : Set B).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨b, t.1, t'.1, htb.symm, ht'b.symm, ht't.symm, rfl⟩
    exact hxb (hbr x (h3 ▸ Set.ncard_le_ncard hsub))
  · rw [hs2] at hadj2
    have hyz : (coxeterGraph M).Adj t.1 t'.1 := hadj2
    have hxt : x ≠ t.1 := hyx.symm
    have hxt' : x ≠ t'.1 := ht'x.symm
    have hty : t.1 ≠ t'.1 := ht't.symm
    refine ⟨![x, t.1, t'.1], by simpa using hxadj, by simpa using hxy, by simpa using hyz, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hxA
      · exact ⟨t.2, (hmem t).mp htA⟩
      · exact ⟨t'.2, (hmem t').mp ht'A⟩
    · apply inj_of_lt
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; revert hij; decide) | simp [hxt, hxt', hty]

theorem two_branch {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hconn : (coxeterGraph M).Connected) (hacyc : (coxeterGraph M).IsAcyclic) (b c : B)
    (hbc : b ≠ c) (hb : 3 ≤ ((coxeterGraph M).neighborSet b).ncard)
    (hc : 3 ≤ ((coxeterGraph M).neighborSet c).ncard) : False := by
  obtain ⟨p, hp, hlen, hinj, hadj, hdist⟩ := path_data hconn b c
  have h0 : p.getVert 0 = b := p.getVert_zero
  have hnn : p.getVert p.length = c := p.getVert_length
  have hn1 : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exfalso
      exact hbc (h0.symm.trans ((congrArg p.getVert h.symm).trans hnn))
    · exact h
  have hb1 : (coxeterGraph M).Adj b (p.getVert 1) := by
    have := hadj 0 hn1
    rwa [h0] at this
  have hc1 : (coxeterGraph M).Adj c (p.getVert (p.length - 1)) := by
    have := hadj (p.length - 1) (by omega)
    rw [show p.length - 1 + 1 = p.length by omega, hnn] at this
    exact this.symm
  obtain ⟨u, hu, huS⟩ := exists_inj (S := (coxeterGraph M).neighborSet b \ {p.getVert 1}) (n := 2)
    (ncard_erase_ge hb1 (by omega))
  obtain ⟨u', hu', huS'⟩ := exists_inj
    (S := (coxeterGraph M).neighborSet c \ {p.getVert (p.length - 1)}) (n := 2)
    (ncard_erase_ge hc1 (by omega))
  have hub : ∀ k, (coxeterGraph M).Adj b (u k) := fun k => (huS k).1
  have hub1 : ∀ k, u k ≠ p.getVert 1 := fun k => (huS k).2
  have huc : ∀ k, (coxeterGraph M).Adj c (u' k) := fun k => (huS' k).1
  have huc1 : ∀ k, u' k ≠ p.getVert (p.length - 1) := fun k => (huS' k).2
  have hout_b : ∀ k t, t ≤ p.length → u k ≠ p.getVert t := by
    intro k t ht e
    have h1 : (coxeterGraph M).dist b (u k) = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hub k)
    have h2 := (hdist t ht).1
    rw [e] at h1
    have : t = 1 := by omega
    exact hub1 k (by rw [e, this])
  have hout_c : ∀ k t, t ≤ p.length → u' k ≠ p.getVert t := by
    intro k t ht e
    have h1 : (coxeterGraph M).dist (u' k) c = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (huc k).symm
    have h2 := (hdist t ht).2
    rw [e] at h1
    have : t = p.length - 1 := by omega
    exact huc1 k (by rw [e, this])
  have hcross : ∀ k k', u k ≠ u' k' := by
    intro k k' e
    have := path_snd hacyc p hp hbc (hub k) (by rw [e]; exact (huc k').symm)
    exact hub1 k this.symm
  have e01 : u 0 ≠ u 1 := fun h => absurd (hu h) (by decide)
  have e23 : u' 0 ≠ u' 1 := fun h => absurd (hu' h) (by decide)
  have hw4 : Function.Injective (![u 0, u 1, u' 0, u' 1] : Fin 4 → B) := by
    apply inj_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) | simp [e01, e23, hcross]
  have hE0 := E_one_le cs (hub 0)
  have hE1 := E_one_le cs (hub 1)
  have hE2 := E_one_le cs (huc 0).symm
  have hE3 := E_one_le cs (huc 1).symm
  have key := path_pend cs p.length (fun t => p.getVert t) hinj hadj
    (![u 0, u 1, u' 0, u' 1] : Fin 4 → B) (fun _ => 1) (fun _ => 1)
    (![0, 0, Fin.last p.length, Fin.last p.length] : Fin 4 → Fin (p.length + 1))
    hw4
    (by
      intro k t ht
      fin_cases k
      · exact hout_b 0 t ht
      · exact hout_b 1 t ht
      · exact hout_c 0 t ht
      · exact hout_c 1 t ht)
    (fun _ => zero_le_one)
    (by
      intro k
      fin_cases k
      · simpa [h0] using hE0
      · simpa [h0] using hE1
      · simpa [hnn, M.symmetric] using hE2
      · simpa [hnn, M.symmetric] using hE3)
  simp [Fin.sum_univ_succ] at key
  linarith

theorem not_four {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (b : B)
    (h4 : 4 ≤ ((coxeterGraph M).neighborSet b).ncard) : False := by
  obtain ⟨f, hf, hfS⟩ := exists_inj h4
  exact no_four cs b f hf (fun i => hfS i)

theorem label_core {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hconn : (coxeterGraph M).Connected) (hacyc : (coxeterGraph M).IsAcyclic) (b : B)
    (hb : 3 ≤ ((coxeterGraph M).neighborSet b).ncard) (i j : B)
    (hij : (coxeterGraph M).Adj i j) (h4 : 4 ≤ M i j)
    (hd : (coxeterGraph M).dist b i ≤ (coxeterGraph M).dist b j) : False := by
  obtain ⟨p, hp, hlen, hinj, hadj, hdist⟩ := path_data hconn b i
  have h0 : p.getVert 0 = b := p.getVert_zero
  have hnn : p.getVert p.length = i := p.getVert_length
  have hjout : ∀ t, t ≤ p.length → j ≠ p.getVert t := by
    intro t ht e
    have h1 : (coxeterGraph M).dist j i = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hij.symm
    have h2 := hdist t ht
    rw [e] at h1
    rw [e] at hd
    omega
  obtain ⟨u, hu, hub, hunj, hup⟩ : ∃ u : Fin 2 → B, Function.Injective u ∧
      (∀ k, (coxeterGraph M).Adj b (u k)) ∧ (∀ k, u k ≠ j) ∧
      (∀ k t, t ≤ p.length → u k ≠ p.getVert t) := by
    rcases Nat.eq_zero_or_pos p.length with hz | hz
    · have hbi : b = i := by
        exact h0.symm.trans ((congrArg p.getVert hz.symm).trans hnn)
      have hjb : (coxeterGraph M).Adj b j := by rw [hbi]; exact hij
      obtain ⟨u, hu, huS⟩ := exists_inj (S := (coxeterGraph M).neighborSet b \ {j}) (n := 2)
        (ncard_erase_ge hjb (by omega))
      refine ⟨u, hu, fun k => (huS k).1, fun k => (huS k).2, ?_⟩
      intro k t ht e
      have : t = 0 := by omega
      subst this
      rw [h0] at e
      exact (show (coxeterGraph M).Adj b (u k) from (huS k).1).ne e.symm
    · have hbi : b ≠ i := by
        intro e
        have := hinj 0 p.length (Nat.zero_le _) le_rfl (h0.trans (e.trans hnn.symm))
        omega
      have hb1 : (coxeterGraph M).Adj b (p.getVert 1) := by
        have := hadj 0 hz
        rwa [h0] at this
      have hnjb : ¬ (coxeterGraph M).Adj b j := by
        intro hbj
        have := path_snd hacyc p hp hbi hbj hij.symm
        exact hjout 1 hz this.symm
      obtain ⟨u, hu, huS⟩ := exists_inj (S := (coxeterGraph M).neighborSet b \ {p.getVert 1})
        (n := 2) (ncard_erase_ge hb1 (by omega))
      refine ⟨u, hu, fun k => (huS k).1, fun k e => hnjb (e ▸ (huS k).1), ?_⟩
      intro k t ht e
      have h1 : (coxeterGraph M).dist b (u k) = 1 :=
        SimpleGraph.dist_eq_one_iff_adj.mpr (huS k).1
      have h2 := (hdist t ht).1
      rw [e] at h1
      have : t = 1 := by omega
      exact (huS k).2 (by rw [e, this]; rfl)
  have e01 : u 0 ≠ u 1 := fun h => absurd (hu h) (by decide)
  have hw3 : Function.Injective (![u 0, u 1, j] : Fin 3 → B) := by
    apply inj_of_lt
    intro a c hac
    fin_cases a <;> fin_cases c <;>
      first | (exfalso; revert hac; decide) | simp [e01, hunj]
  have hE0 := E_one_le cs (hub 0)
  have hE1 := E_one_le cs (hub 1)
  have hcos := cos_ge_sqrt (m := M i j) h4
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key := path_pend cs p.length (fun t => p.getVert t) hinj hadj
    (![u 0, u 1, j] : Fin 3 → B) (![1, 1, Real.sqrt 2] : Fin 3 → ℝ)
    (![1, 1, Real.sqrt 2] : Fin 3 → ℝ)
    (![0, 0, Fin.last p.length] : Fin 3 → Fin (p.length + 1))
    hw3
    (by
      intro k t ht
      fin_cases k
      · exact hup 0 t ht
      · exact hup 1 t ht
      · exact hjout t ht)
    (by
      intro k
      fin_cases k <;> simp [Real.sqrt_nonneg])
    (by
      intro k
      fin_cases k
      · simpa [h0] using hE0
      · simpa [h0] using hE1
      · simp [hnn]
        linarith)
  simp [Fin.sum_univ_succ] at key
  nlinarith [hs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem chain_ne_n3 (hacyc : (coxeterGraph M).IsAcyclic) (b : B) (c : Fin 3 → B)
    (h0 : (coxeterGraph M).Adj b (c 0)) (h1 : (coxeterGraph M).Adj (c 0) (c 1))
    (h2 : (coxeterGraph M).Adj (c 1) (c 2)) (hinj : Function.Injective c) (hcb : ∀ t, c t ≠ b)
    (n3 : B) (h3 : (coxeterGraph M).Adj b n3) (hn0 : c 0 ≠ n3) : ∀ t, c t ≠ n3 := by
  intro t e
  fin_cases t
  · exact hn0 e
  · rw [← e] at h3
    exact no_tri hacyc h0 h1 h3
  · rw [← e] at h3
    have hy : c 1 ≠ b := hcb 1
    have hxz : b ≠ c 1 := hy.symm
    have hyy : c 0 ≠ c 2 := fun h => absurd (hinj h) (by decide)
    exact no_c4 hacyc hxz hyy h0 h1 h3 h2.symm

theorem arms_b {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hacyc : (coxeterGraph M).IsAcyclic) (b : B)
    (hb : 3 ≤ ((coxeterGraph M).neighborSet b).ncard)
    (hno : ∀ A : (Hb M b).ConnectedComponent, A.supp.ncard ≠ 1) : False := by
  obtain ⟨n, hn, hnS⟩ := exists_inj (S := (coxeterGraph M).neighborSet b) (n := 3) hb
  have hnb : ∀ i, (coxeterGraph M).Adj b (n i) := fun i => hnS i
  have hex : ∀ i, ∃ a, (coxeterGraph M).Adj (n i) a ∧ a ≠ b := by
    intro i
    have hmem : n i ∈ ({b}ᶜ : Set B) := Set.mem_compl_singleton_iff.mpr (hnb i).ne.symm
    let x : ↥({b}ᶜ : Set B) := ⟨n i, hmem⟩
    let A := (Hb M b).connectedComponentMk x
    have hxA : x ∈ A.supp := rfl
    have h1 : 0 < A.supp.ncard := Nat.pos_of_ne_zero (Set.ncard_ne_zero_of_mem hxA)
    have h2 := hno A
    obtain ⟨s, hs, t, ht, htA, hadj⟩ := arm_out (Hb M b) A {x} (Set.singleton_subset_iff.mpr hxA)
      (by rw [Set.ncard_singleton]; omega) (Set.mem_singleton x)
    have hs' : s = x := hs
    rw [hs'] at hadj
    exact ⟨t.1, hadj, Set.mem_compl_singleton_iff.mp t.2⟩
  choose a ha hab using hex
  have hna : ∀ i j, n i ≠ a j := by
    intro i j e
    by_cases hij : i = j
    · subst hij; exact (ha i).ne e
    · have h1 := ha j
      rw [← e] at h1
      exact no_tri hacyc (hnb i) h1.symm (hnb j)
  have hai : Function.Injective a := by
    intro i j e
    by_contra hij
    have hnij : n i ≠ n j := fun h => hij (hn h)
    exact no_c4 hacyc (hab i).symm hnij (hnb i) (ha i) (hnb j) (e ▸ ha j)
  refine no_three_arms cs b (fun i => ![n i, a i]) (fun i => by simpa using hnb i)
    (fun i => by simpa using ha i) ?_ ?_
  · intro i t j s
    fin_cases t <;> fin_cases s <;>
      simp [hn.eq_iff, hai.eq_iff, hna, fun x y => (hna y x).symm]
  · intro i t
    fin_cases t
    · exact (hnb i).ne.symm
    · exact hab i

theorem arms_c {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hconn : (coxeterGraph M).Connected) (hacyc : (coxeterGraph M).IsAcyclic) (b : B)
    (hb : 3 ≤ ((coxeterGraph M).neighborSet b).ncard)
    (hbr : ∀ c, 3 ≤ ((coxeterGraph M).neighborSet c).ncard → c = b)
    (A A' : (Hb M b).ConnectedComponent) (hA : 3 ≤ A.supp.ncard) (hA' : 3 ≤ A'.supp.ncard)
    (hne : A ≠ A') : False := by
  obtain ⟨c0, h00, h01, h02, hc0, hi0⟩ := arm_chain hconn b hbr A hA
  obtain ⟨c1, h10, h11, h12, hc1, hi1⟩ := arm_chain hconn b hbr A' hA'
  have hcross : ∀ t s, c0 t ≠ c1 s := by
    intro t s e
    obtain ⟨p1, q1⟩ := hc0 t
    obtain ⟨p2, q2⟩ := hc1 s
    apply hne
    rw [← q1, ← q2]
    congr 1
    exact Subtype.ext e
  obtain ⟨f, hf, hfS⟩ := exists_inj (S := (coxeterGraph M).neighborSet b) (n := 3) hb
  have hn3 : ∃ n3, (coxeterGraph M).Adj b n3 ∧ n3 ≠ c0 0 ∧ n3 ≠ c1 0 := by
    by_contra hno
    push_neg at hno
    have e : ∀ i, f i = c0 0 ∨ f i = c1 0 := fun i => by
      by_cases h : f i = c0 0
      · exact Or.inl h
      · exact Or.inr (hno (f i) (hfS i) h)
    have a0 := e 0
    have a1 := e 1
    have a2 := e 2
    rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;>
      first
      | exact absurd (hf (a0.trans a1.symm)) (by decide)
      | exact absurd (hf (a0.trans a2.symm)) (by decide)
      | exact absurd (hf (a1.trans a2.symm)) (by decide)
  obtain ⟨n3, h3, hn30, hn31⟩ := hn3
  have hb0 : ∀ t, c0 t ≠ b := fun t => (hc0 t).ne
  have hb1 : ∀ t, c1 t ≠ b := fun t => (hc1 t).ne
  have hu0 := chain_ne_n3 hacyc b c0 h00 h01 h02 hi0 hb0 n3 h3 hn30.symm
  have hu1 := chain_ne_n3 hacyc b c1 h10 h11 h12 hi1 hb1 n3 h3 hn31.symm
  refine no_two_long_arms cs b n3 ![c0, c1] ?_ ?_ ?_ h3 ?_ ?_ ?_
  · intro j; fin_cases j
    · simpa using h00
    · simpa using h10
  · intro j; fin_cases j
    · simpa using h01
    · simpa using h11
  · intro j; fin_cases j
    · simpa using h02
    · simpa using h12
  · intro i t j s
    constructor
    · intro h
      by_cases hij : i = j
      · subst hij
        refine ⟨rfl, ?_⟩
        fin_cases i
        · exact hi0 h
        · exact hi1 h
      · exfalso
        fin_cases i <;> fin_cases j <;> simp at hij
        · exact hcross t s h
        · exact hcross s t h.symm
    · rintro ⟨rfl, rfl⟩; rfl
  · intro i t; fin_cases i
    · exact hb0 t
    · exact hb1 t
  · intro i t; fin_cases i
    · exact fun e => hu0 t (by simpa using e)
    · exact fun e => hu1 t (by simpa using e)

end D1Aux

theorem D1.unitProof_D1 : D1.UNIT_D1 := by
  unfold D1.UNIT_D1
  intro B W iF M iG iFi cs hirr
  obtain ⟨hne, hconn⟩ := hirr
  have hacyc : (F26.coxeterGraph M).IsAcyclic := F8.coxeterGraph_isAcyclic cs
  have hdeg : ∀ b, D1.IsBranch M b → ((F26.coxeterGraph M).neighborSet b).ncard = 3 := by
    intro b hb
    have h3 : 3 ≤ ((F26.coxeterGraph M).neighborSet b).ncard := hb
    have h4 : ¬ 4 ≤ ((F26.coxeterGraph M).neighborSet b).ncard := fun h => D1Aux.not_four cs b h
    omega
  have huniq : ∀ b c, D1.IsBranch M b → D1.IsBranch M c → b = c := by
    intro b c hb hc
    by_contra hbc
    exact D1Aux.two_branch cs hconn hacyc b c hbc hb hc
  have hlab : ∀ b, D1.IsBranch M b → ∀ i j, (F26.coxeterGraph M).Adj i j → M i j = 3 := by
    intro b hb i j hij
    have h3 := D1Aux.three_le cs hij
    by_contra hne3
    have h4 : 4 ≤ M i j := by omega
    rcases le_total ((F26.coxeterGraph M).dist b i) ((F26.coxeterGraph M).dist b j) with hd | hd
    · exact D1Aux.label_core cs hconn hacyc b hb i j hij h4 hd
    · refine D1Aux.label_core cs hconn hacyc b hb j i hij.symm ?_ hd
      rw [M.symmetric j i]; exact h4
  refine ⟨⟨⟨hconn, hacyc⟩, huniq, hdeg, hlab⟩, ?_, ?_⟩
  · intro b hb
    by_contra hno
    push_neg at hno
    exact D1Aux.arms_b cs hacyc b hb hno
  · intro b hb A A' hA hA'
    by_contra hneq
    exact D1Aux.arms_c cs hconn hacyc b hb (fun c hc => huniq c b hc hb) A A' hA hA' hneq
