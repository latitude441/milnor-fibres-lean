/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.NotBranchOfPath
public import Library.MilnorTools.CosNonnegOfNeOne
public import Library.MilnorTools.KappaOneNobranch
public import Library.MilnorTools.TradeReflEqFpp

@[expose] public section

/-!
# The classification of the finite irreducible Coxeter systems

HAND PROOF. The form of a finite Coxeter system is positive definite. So a diagram is excluded as soon as a nonzero vector with form value `≤ 0` is written down on it (`test_edges`). The Coxeter graph is connected and has no circle.
1. No branch node (`exists_path`): a longest path lists each node once, and only consecutive nodes are joined.
2. `no_P2` to `no_P6` exclude, each by an explicit test vector, a label `≥ 6` next to an edge, two labels `≥ 4`, and the paths with labels 3, 3, 4, 3; 3, 5, 3; 5, 3, 3, 3 (also with larger labels in these places). So a path with at least two edges has labels `≤ 5` (`label_le_five`). A label 4 is at an end or in the middle of three edges; a label 5 is at an end, with at most three edges.
3. `typeA`, `typeB`, `typeI2`, `typeF4` and `typeH` compare the matrix entries with the listed types. `hasType_of_path` goes through the cases of the labels and uses the reversed path where the special label is at the other end. `unitProof_P4L7NC` is the result: there is no branch node if and only if the type is one of these.
4. A branch node (`exists_fork`): a theorem of another file shows that there is only one, with three arms, that all labels are 3, and that one arm has length one. `Fork.no_long` and `Fork.no_nine` bound the two other arms by test vectors. What remains is type `D` (`typeD`) and the types `E₆`, `E₇`, `E₈`, where the matrices are compared by a finite check (`fork_E6`, `fork_E7`, `fork_E8`).
5. `class_all` and `unitProof_CLASSNC` join the two cases.

FIDELITY. This is a support file. The classification is a standard theorem of the literature (Coxeter); the folder `MilnorFibres/` does not state it as a result. Here it is proved in full, with no hypothesis.
-/

namespace CLASSNC

def UNIT_CLASSNC : Prop := UCore.CLASS

end CLASSNC

namespace HXCLASSNCAux

namespace P4L7NC

open UCore F16

/-- Without the classification: a finite irreducible Coxeter system has no branch node iff it has a listed type. -/
def UNIT_P4L7NC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
    (_cs : CoxeterSystem M W), IsIrreducible M →
      ((∀ b : B, ¬ D1.IsBranch M b) ↔
        ∃ (T : TypeName) (e : B ≃ Fin T.rank), T.Valid ∧ HasEntries T (CoxeterMatrix.reindex e M) ∧ P4L7.Listed T)

end P4L7NC

namespace HXP4L7NCAux

open F26 D1Aux

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

theorem cos_mono {p m : ℕ} (hp : 1 ≤ p) (hm : p ≤ m) :
    Real.cos (Real.pi / (p : ℝ)) ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have hp' : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp
  have hm' : (p:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hp0 : (0:ℝ) < (p:ℝ) := by linarith
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · exact div_le_self Real.pi_pos.le hp'
  · exact div_le_div_of_nonneg_left Real.pi_pos.le hp0 hm'

theorem cos_ge_five {m : ℕ} (hm : 5 ≤ m) : (1 + Real.sqrt 5) / 4 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have h := cos_mono (p := 5) (by norm_num) hm
  have e : Real.cos (Real.pi / ((5 : ℕ) : ℝ)) = (1 + Real.sqrt 5) / 4 := by
    rw [← Real.cos_pi_div_five]; norm_num
  rwa [e] at h

theorem cos_ge_six {m : ℕ} (hm : 6 ≤ m) : Real.sqrt 3 / 2 ≤ Real.cos (Real.pi / (m : ℝ)) := by
  have h := cos_mono (p := 6) (by norm_num) hm
  have e : Real.cos (Real.pi / ((6 : ℕ) : ℝ)) = Real.sqrt 3 / 2 := by
    rw [← Real.cos_pi_div_six]; norm_num
  rwa [e] at h

/-- `f 0, ..., f n` lists every node once, consecutive nodes are joined, and no other two are joined. -/
structure PathData (M : CoxeterMatrix B) (n : ℕ) (f : ℕ → B) : Prop where
  inj : ∀ s t, s ≤ n → t ≤ n → f s = f t → s = t
  adj : ∀ t, t < n → (coxeterGraph M).Adj (f t) (f (t + 1))
  surj : ∀ b, ∃ t, t ≤ n ∧ f t = b
  far : ∀ s t, s ≤ n → t ≤ n → (coxeterGraph M).Adj (f s) (f t) → s + 1 = t ∨ t + 1 = s

omit [Fintype B] in
theorem PathData.rev {n : ℕ} {f : ℕ → B} (h : PathData M n f) : PathData M n (fun t => f (n - t)) where
  inj := by
    intro s t hs ht e
    have := h.inj _ _ (by omega) (by omega) e
    omega
  adj := by
    intro t ht
    have h1 := h.adj (n - t - 1) (by omega)
    rw [show n - t - 1 + 1 = n - t by omega] at h1
    show (coxeterGraph M).Adj (f (n - t)) (f (n - (t + 1)))
    rw [show n - (t + 1) = n - t - 1 by omega]
    exact h1.symm
  surj := by
    intro b
    obtain ⟨t, ht, e⟩ := h.surj b
    refine ⟨n - t, by omega, ?_⟩
    show f (n - (n - t)) = b
    rw [show n - (n - t) = t by omega]
    exact e
  far := by
    intro s t hs ht e
    have := h.far _ _ (by omega) (by omega) e
    omega

theorem exists_path (hconn : (coxeterGraph M).Connected) (hacyc : (coxeterGraph M).IsAcyclic)
    (hnb : ∀ b, ¬ D1.IsBranch M b) : ∃ (n : ℕ) (f : ℕ → B), PathData M n f := by
  classical
  have : Nonempty B := hconn.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length (coxeterGraph M)
  have h0 : p.getVert 0 = u := p.getVert_zero
  have hn : p.getVert p.length = v := p.getVert_length
  have hinj : ∀ s t, s ≤ p.length → t ≤ p.length → p.getVert s = p.getVert t → s = t :=
    fun s t hs ht h => hp.getVert_injOn hs ht h
  have hadj : ∀ t, t < p.length → (coxeterGraph M).Adj (p.getVert t) (p.getVert (t + 1)) :=
    fun t ht => p.adj_getVert_succ ht
  have hback : ∀ t, 0 < t → t ≤ p.length → (coxeterGraph M).Adj (p.getVert t) (p.getVert (t - 1)) := by
    intro t h1 h2
    have := hadj (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    exact this.symm
  have hclosed : ∀ s, s ≤ p.length → ∀ y, (coxeterGraph M).Adj (p.getVert s) y →
      ∃ t, t ≤ p.length ∧ p.getVert t = y := by
    intro s hs y hy
    by_contra hno
    have hys : y ∉ p.support := by
      intro hm
      obtain ⟨t, e, ht⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hm
      exact hno ⟨t, ht, e⟩
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · rw [hs0, h0] at hy
      have h1 := hmax _ _ (SimpleGraph.Walk.cons hy.symm p) (hp.cons hys)
      rw [SimpleGraph.Walk.length_cons] at h1
      omega
    · rcases Nat.lt_or_ge s p.length with hs1 | hs1
      · refine hnb (p.getVert s) (D8Aux.branch_of_three M (hback s hs0 hs) (hadj s hs1) hy ?_ ?_ ?_)
        · intro e; have := hinj _ _ (by omega) (by omega) e; omega
        · intro e; exact hno ⟨s + 1, by omega, e⟩
        · intro e; exact hno ⟨s - 1, by omega, e⟩
      · have e : s = p.length := by omega
        rw [e, hn] at hy
        have h1 := hmax _ _ (p.concat hy) (hp.concat hys hy)
        rw [SimpleGraph.Walk.length_concat] at h1
        omega
  have hfar : ∀ s t, s + 1 < t → t ≤ p.length → ¬ (coxeterGraph M).Adj (p.getVert s) (p.getVert t) := by
    intro s t hst ht ha
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · rcases Nat.lt_or_ge t p.length with ht1 | ht1
      · refine hnb (p.getVert t) (D8Aux.branch_of_three M (hback t (by omega) ht) (hadj t ht1) ha.symm ?_ ?_ ?_)
        · intro e; have := hinj _ _ (by omega) (by omega) e; omega
        · intro e; have := hinj _ _ (by omega) (by omega) e; omega
        · intro e; have := hinj _ _ (by omega) (by omega) e; omega
      · have e : t = p.length := by omega
        rw [hs0, e, h0, hn] at ha
        have p2 : (SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil).IsPath := by
          simp [SimpleGraph.Walk.cons_isPath_iff, ha.ne]
        have h1 := (hacyc.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, p2⟩
        have h2 := congrArg (fun r : (coxeterGraph M).Path u v => r.1.length) h1
        simp at h2
        omega
    · refine hnb (p.getVert s) (D8Aux.branch_of_three M (hback s hs0 (by omega)) (hadj s (by omega)) ha ?_ ?_ ?_)
      · intro e; have := hinj _ _ (by omega) (by omega) e; omega
      · intro e; have := hinj _ _ (by omega) (by omega) e; omega
      · intro e; have := hinj _ _ (by omega) (by omega) e; omega
  refine ⟨p.length, fun t => p.getVert t, hinj, hadj, ?_, ?_⟩
  · intro b
    by_contra hno
    obtain ⟨s, ⟨k, hk, e⟩, t, ht, ha⟩ := D1Aux.boundary (coxeterGraph M)
      (S := {x | ∃ t, t ≤ p.length ∧ p.getVert t = x}) (x := u) (y := b) ⟨0, Nat.zero_le _, h0⟩ hno
      (hconn.preconnected u b)
    rw [← e] at ha
    exact ht (hclosed k hk t ha)
  · intro s t hs ht ha
    by_contra hno
    rw [not_or] at hno
    rcases Nat.lt_trichotomy s t with h | h | h
    · exact hfar s t (by omega) ht ha
    · exact ha.ne (by rw [h])
    · exact hfar t s (by omega) hs ha.symm

/-- P2: a label at least 6 next to an edge. -/
theorem no_P2 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) {x y z : B}
    (hxy : (coxeterGraph M).Adj x y) (hyz : (coxeterGraph M).Adj y z) (hxz : x ≠ z) (h6 : 6 ≤ M x y) :
    False := by
  have hv : Function.Injective (![x, y, z] : Fin 3 → B) := by
    apply inj_of_lt
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) | simp [hxy.ne, hyz.ne, hxz]
  have h1 := cos_ge_six h6
  have h1' : Real.sqrt 3 ≤ 2 * Real.cos (Real.pi / ((M x y : ℕ) : ℝ)) := by linarith
  have h2 := E_one_le cs hyz
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h := test_edges cs (![x, y, z] : Fin 3 → B) hv (![Real.sqrt 3, 2, 1] : Fin 3 → ℝ)
    (by intro k; fin_cases k <;> simp) ⟨1, by simp⟩
    (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) (![Real.sqrt 3, 1] : Fin 2 → ℝ)
    (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · simpa using h1'
      · simpa using h2)
  simp [Fin.sum_univ_succ] at h
  nlinarith [hs]

/-- P3: two labels at least 4 on a path. -/
theorem no_P3 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) {n : ℕ} {f : ℕ → B}
    (h : PathData M n f) {k l : ℕ} (hkl : k < l) (hl : l < n) (h4 : 4 ≤ M (f k) (f (k + 1)))
    (h4' : 4 ≤ M (f l) (f (l + 1))) : False := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have c1 : Real.sqrt 2 ≤ 2 * Real.cos (Real.pi / ((M (f (k + 1)) (f k) : ℕ) : ℝ)) := by
    rw [M.symmetric (f (k + 1)) (f k)]
    linarith [cos_ge_sqrt h4]
  have c2 : Real.sqrt 2 ≤ 2 * Real.cos (Real.pi / ((M (f l) (f (l + 1)) : ℕ) : ℝ)) := by
    linarith [cos_ge_sqrt h4']
  have hne : f k ≠ f (l + 1) := fun e => by
    have := h.inj _ _ (by omega) (by omega) e; omega
  have key := path_pend cs (l - k - 1) (fun t => f (k + 1 + t))
    (by
      intro s t hs ht e
      have := h.inj _ _ (by omega) (by omega) e
      omega)
    (by
      intro t ht
      exact h.adj (k + 1 + t) (by omega))
    (![f k, f (l + 1)] : Fin 2 → B) (![Real.sqrt 2, Real.sqrt 2] : Fin 2 → ℝ)
    (![Real.sqrt 2, Real.sqrt 2] : Fin 2 → ℝ)
    (![0, Fin.last (l - k - 1)] : Fin 2 → Fin (l - k - 1 + 1))
    (by
      apply inj_of_lt
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | (exfalso; revert hij; decide) | simpa using hne)
    (by
      intro i t ht e
      fin_cases i
      · have := h.inj _ _ (by omega) (by omega) (show f k = f (k + 1 + t) from e); omega
      · have := h.inj _ _ (by omega) (by omega) (show f (l + 1) = f (k + 1 + t) from e); omega)
    (by intro i; fin_cases i <;> simp)
    (by
      intro i
      fin_cases i
      · simpa using c1
      · have e : k + 1 + (l - k - 1) = l := by omega
        simpa [e] using c2)
  simp [Fin.sum_univ_succ] at key
  nlinarith [hs]

/-- P4: labels at least 3, 3, 4, 3 in a row. -/
theorem no_P4 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (v : Fin 5 → B)
    (hv : Function.Injective v) (h0 : (coxeterGraph M).Adj (v 0) (v 1))
    (h1 : (coxeterGraph M).Adj (v 1) (v 2)) (h2 : 4 ≤ M (v 2) (v 3))
    (h3 : (coxeterGraph M).Adj (v 3) (v 4)) : False := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have c2 : Real.sqrt 2 ≤ 2 * Real.cos (Real.pi / ((M (v 2) (v 3) : ℕ) : ℝ)) := by
    linarith [cos_ge_sqrt h2]
  have h := test_edges cs v hv
    (![1, 2, 3, 2 * Real.sqrt 2, Real.sqrt 2] : Fin 5 → ℝ)
    (by intro k; fin_cases k <;> simp) ⟨0, by simp⟩
    (![0, 1, 2, 3] : Fin 4 → Fin 5) (![1, 2, 3, 4] : Fin 4 → Fin 5)
    (![1, 1, Real.sqrt 2, 1] : Fin 4 → ℝ) (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · simpa using E_one_le cs h0
      · simpa using E_one_le cs h1
      · simpa using c2
      · simpa using E_one_le cs h3)
  simp [Fin.sum_univ_succ] at h
  nlinarith [hs]

theorem sqrt_five_gt : (13:ℝ) / 6 < Real.sqrt 5 := by
  apply Real.lt_sqrt_of_sq_lt
  norm_num

/-- P5: labels at least 3, 5, 3 in a row. -/
theorem no_P5 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (v : Fin 4 → B)
    (hv : Function.Injective v) (h0 : (coxeterGraph M).Adj (v 0) (v 1))
    (h1 : 5 ≤ M (v 1) (v 2)) (h2 : (coxeterGraph M).Adj (v 2) (v 3)) : False := by
  have c1 : (1 + Real.sqrt 5) / 2 ≤ 2 * Real.cos (Real.pi / ((M (v 1) (v 2) : ℕ) : ℝ)) := by
    linarith [cos_ge_five h1]
  have h := test_edges cs v hv (![1, 2, 2, 1] : Fin 4 → ℝ)
    (by intro k; fin_cases k <;> simp) ⟨0, by simp⟩
    (![0, 1, 2] : Fin 3 → Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)
    (![1, (1 + Real.sqrt 5) / 2, 1] : Fin 3 → ℝ) (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · simpa using E_one_le cs h0
      · simpa using c1
      · simpa using E_one_le cs h2)
  simp [Fin.sum_univ_succ] at h
  linarith [sqrt_five_gt]

/-- P6: labels at least 5, 3, 3, 3 in a row. -/
theorem no_P6 {W : Type} [Group W] [Finite W] (cs : CoxeterSystem M W) (v : Fin 5 → B)
    (hv : Function.Injective v) (h0 : 5 ≤ M (v 0) (v 1)) (h1 : (coxeterGraph M).Adj (v 1) (v 2))
    (h2 : (coxeterGraph M).Adj (v 2) (v 3)) (h3 : (coxeterGraph M).Adj (v 3) (v 4)) : False := by
  have c1 : (1 + Real.sqrt 5) / 2 ≤ 2 * Real.cos (Real.pi / ((M (v 0) (v 1) : ℕ) : ℝ)) := by
    linarith [cos_ge_five h0]
  have h := test_edges cs v hv (![3, 4, 3, 2, 1] : Fin 5 → ℝ)
    (by intro k; fin_cases k <;> simp) ⟨0, by simp⟩
    (![0, 1, 2, 3] : Fin 4 → Fin 5) (![1, 2, 3, 4] : Fin 4 → Fin 5)
    (![(1 + Real.sqrt 5) / 2, 1, 1, 1] : Fin 4 → ℝ) (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · simpa using c1
      · simpa using E_one_le cs h1
      · simpa using E_one_le cs h2
      · simpa using E_one_le cs h3)
  simp [Fin.sum_univ_succ] at h
  linarith [sqrt_five_gt]

section OnPath

variable {W : Type} [Group W] [Finite W] {n : ℕ} {f : ℕ → B}

omit [Fintype B] in
theorem window_inj (h : PathData M n f) (a : ℕ) {m : ℕ} (ha : a + m ≤ n + 1) :
    Function.Injective (fun i : Fin m => f (a + i.val)) := by
  intro i j e
  have hi := i.isLt
  have hj := j.isLt
  have := h.inj _ _ (by omega) (by omega) e
  exact Fin.ext (by omega)

/-- Step 6: a label at least 4 on an edge with two edges before it and one after it. -/
theorem no_inner_four (cs : CoxeterSystem M W) (h : PathData M n f) {a : ℕ} (ha : a + 4 ≤ n)
    (h4 : 4 ≤ M (f (a + 2)) (f (a + 3))) : False :=
  no_P4 cs (fun i : Fin 5 => f (a + i.val)) (window_inj h a (by omega))
    (h.adj a (by omega)) (h.adj (a + 1) (by omega)) h4 (h.adj (a + 3) (by omega))

/-- Step 7: a label at least 5 on an inner edge. -/
theorem no_inner_five (cs : CoxeterSystem M W) (h : PathData M n f) {a : ℕ} (ha : a + 3 ≤ n)
    (h5 : 5 ≤ M (f (a + 1)) (f (a + 2))) : False :=
  no_P5 cs (fun i : Fin 4 => f (a + i.val)) (window_inj h a (by omega))
    (h.adj a (by omega)) h5 (h.adj (a + 2) (by omega))

/-- Step 7: a label at least 5 on the first edge of a path with four or more edges. -/
theorem no_end_five (cs : CoxeterSystem M W) (h : PathData M n f) (hn : 4 ≤ n)
    (h5 : 5 ≤ M (f 0) (f 1)) : False :=
  no_P6 cs (fun i : Fin 5 => f i.val)
    (by
      intro i j e
      have hi := i.isLt
      have hj := j.isLt
      exact Fin.ext (h.inj _ _ (by omega) (by omega) e))
    h5 (h.adj 1 (by omega)) (h.adj 2 (by omega)) (h.adj 3 (by omega))

/-- Step 3: on a path with two or more edges every label is at most 5. -/
theorem label_le_five (cs : CoxeterSystem M W) (h : PathData M n f) (hn : 2 ≤ n) {t : ℕ} (ht : t < n) :
    M (f t) (f (t + 1)) ≤ 5 := by
  by_contra hlt
  have h6 : 6 ≤ M (f t) (f (t + 1)) := by omega
  rcases Nat.lt_or_ge (t + 1) n with h1 | h1
  · refine no_P2 cs (h.adj t ht) (h.adj (t + 1) h1) ?_ h6
    intro e; have := h.inj _ _ (by omega) (by omega) e; omega
  · have h2 := h.adj (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at h2
    refine no_P2 cs (h.adj t ht).symm h2.symm ?_ (by rw [M.symmetric]; exact h6)
    intro e; have := h.inj _ _ (by omega) (by omega) e; omega

theorem entry_two (h : PathData M n f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) : M (f i) (f j) = 2 := by
  by_contra hne
  rcases h.far i j hi hj ((adj_iff M _ _).mpr ⟨fun e => hij (h.inj i j hi hj e), hne⟩) with h3 | h3 <;> omega

omit [Fintype B] in
theorem rev_label {t : ℕ} (ht : t < n) :
    M (f (n - t)) (f (n - (t + 1))) = M (f (n - 1 - t)) (f (n - 1 - t + 1)) := by
  rw [show n - (t + 1) = n - 1 - t by omega, show n - 1 - t + 1 = n - t by omega]
  exact M.symmetric _ _

def HasType (M : CoxeterMatrix B) : Prop :=
  ∃ (T : UCore.TypeName) (e : B ≃ Fin T.rank),
    T.Valid ∧ UCore.HasEntries T (CoxeterMatrix.reindex e M) ∧ P4L7.Listed T

omit [Fintype B] in
theorem finish (h : PathData M n f) (T : UCore.TypeName) (hr : T.rank = n + 1) (hv : T.Valid)
    (hl : P4L7.Listed T) (hE : ∀ i j : Fin T.rank, M (f i.val) (f j.val) = T.entry i j) : HasType M := by
  have hb : Function.Bijective (fun i : Fin T.rank => f i.val) := by
    constructor
    · intro i j e
      have hi := i.isLt
      have hj := j.isLt
      exact Fin.ext (h.inj _ _ (by omega) (by omega) e)
    · intro b
      obtain ⟨t, ht, e⟩ := h.surj b
      exact ⟨⟨t, by omega⟩, e⟩
  exact ⟨T, (Equiv.ofBijective _ hb).symm, hv, fun i j => hE i j, hl⟩

theorem typeA (h : PathData M n f) (h3 : ∀ t, t < n → M (f t) (f (t + 1)) = 3) : HasType M := by
  refine finish h (.A (n + 1)) rfl (Nat.succ_le_succ (Nat.zero_le n)) trivial ?_
  intro (i : Fin (n + 1)) (j : Fin (n + 1))
  show M (f i.val) (f j.val) = CoxeterMatrix.A (n + 1) i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [CoxeterMatrix.A, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [h1]; exact M.diagonal _
  · rcases h2 with h2 | h2
    · rw [← h2, M.symmetric]; exact h3 _ (by omega)
    · rw [← h2]; exact h3 _ (by omega)
  · exact entry_two h (by omega) (by omega) (fun e => h1 (Fin.ext e)) (by omega) (by omega)

theorem typeB (h : PathData M n f) (hn : 1 ≤ n) (h4 : M (f (n - 1)) (f (n - 1 + 1)) = 4)
    (h3 : ∀ t, t < n → t ≠ n - 1 → M (f t) (f (t + 1)) = 3) : HasType M := by
  refine finish h (.B (n + 1)) rfl (Nat.succ_le_succ hn) trivial ?_
  intro (i : Fin (n + 1)) (j : Fin (n + 1))
  show M (f i.val) (f j.val) = CoxeterMatrix.B (n + 1) i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [CoxeterMatrix.B, Matrix.of_apply]
  split_ifs with h1 h2 h2'
  · rw [h1]; exact M.diagonal _
  · rcases h2 with ⟨a, b⟩ | ⟨a, b⟩
    · rw [show i.val = n - 1 + 1 by omega, show j.val = n - 1 by omega, M.symmetric]; exact h4
    · rw [show j.val = n - 1 + 1 by omega, show i.val = n - 1 by omega]; exact h4
  · rcases h2' with h2' | h2'
    · rw [← h2', M.symmetric]; exact h3 _ (by omega) (by omega)
    · rw [← h2']; exact h3 _ (by omega) (by omega)
  · exact entry_two h (by omega) (by omega) (fun e => h1 (Fin.ext e)) (by omega) (by omega)

theorem typeI2 (cs : CoxeterSystem M W) (h : PathData M 1 f) : HasType M := by
  refine finish h (.I2 (M (f 0) (f 1))) rfl (three_le cs (h.adj 0 (by omega))) trivial ?_
  intro (i : Fin 2) (j : Fin 2)
  show M (f i.val) (f j.val) = UCore.i2Entry _ i j
  have hi := i.isLt
  have hj := j.isLt
  unfold UCore.i2Entry
  split_ifs with h1
  · rw [h1]; exact M.diagonal _
  · have hne : i.val ≠ j.val := fun e => h1 (Fin.ext e)
    rcases Nat.eq_zero_or_pos i.val with a | a
    · rw [a, show j.val = 1 by omega]
    · rw [show i.val = 1 by omega, show j.val = 0 by omega, M.symmetric]

/-- The three exceptional paths: four nodes. -/
theorem entries4 (h : PathData M 3 f) (T : CoxeterMatrix (Fin 4))
    (h01 : M (f 0) (f 1) = T 0 1) (h12 : M (f 1) (f 2) = T 1 2) (h23 : M (f 2) (f 3) = T 2 3)
    (t02 : T 0 2 = 2) (t03 : T 0 3 = 2) (t13 : T 1 3 = 2) (i j : Fin 4) : M (f i.val) (f j.val) = T i j := by
  have e02 : M (f 0) (f 2) = T 0 2 := (entry_two h (by omega) (by omega) (by omega) (by omega) (by omega)).trans t02.symm
  have e03 : M (f 0) (f 3) = T 0 3 := (entry_two h (by omega) (by omega) (by omega) (by omega) (by omega)).trans t03.symm
  have e13 : M (f 1) (f 3) = T 1 3 := (entry_two h (by omega) (by omega) (by omega) (by omega) (by omega)).trans t13.symm
  have sw : ∀ a b : Fin 4, M (f a.val) (f b.val) = T a b → M (f b.val) (f a.val) = T b a := by
    intro a b e
    rw [M.symmetric, T.symmetric b a]; exact e
  have dg : ∀ a : Fin 4, M (f a.val) (f a.val) = T a a := fun a => (M.diagonal _).trans (T.diagonal a).symm
  fin_cases i <;> fin_cases j
  · exact dg 0
  · exact h01
  · exact e02
  · exact e03
  · exact sw 0 1 h01
  · exact dg 1
  · exact h12
  · exact e13
  · exact sw 0 2 e02
  · exact sw 1 2 h12
  · exact dg 2
  · exact h23
  · exact sw 0 3 e03
  · exact sw 1 3 e13
  · exact sw 2 3 h23
  · exact dg 3

theorem entries3 (h : PathData M 2 f) (T : CoxeterMatrix (Fin 3))
    (h01 : M (f 0) (f 1) = T 0 1) (h12 : M (f 1) (f 2) = T 1 2)
    (t02 : T 0 2 = 2) (i j : Fin 3) : M (f i.val) (f j.val) = T i j := by
  have e02 : M (f 0) (f 2) = T 0 2 := (entry_two h (by omega) (by omega) (by omega) (by omega) (by omega)).trans t02.symm
  have sw : ∀ a b : Fin 3, M (f a.val) (f b.val) = T a b → M (f b.val) (f a.val) = T b a := by
    intro a b e
    rw [M.symmetric, T.symmetric b a]; exact e
  have dg : ∀ a : Fin 3, M (f a.val) (f a.val) = T a a := fun a => (M.diagonal _).trans (T.diagonal a).symm
  fin_cases i <;> fin_cases j
  · exact dg 0
  · exact h01
  · exact e02
  · exact sw 0 1 h01
  · exact dg 1
  · exact h12
  · exact sw 0 2 e02
  · exact sw 1 2 h12
  · exact dg 2

theorem typeF4 (h : PathData M 3 f) (h01 : M (f 0) (f 1) = 3) (h12 : M (f 1) (f 2) = 4)
    (h23 : M (f 2) (f 3) = 3) : HasType M :=
  finish h .F4 rfl trivial trivial
    (entries4 h CoxeterMatrix.F₄ (h01.trans (by decide)) (h12.trans (by decide)) (h23.trans (by decide))
      (by decide) (by decide) (by decide))

/-- Step 7, the last edge has label 5: `H_3` or `H_4`. -/
theorem typeH (cs : CoxeterSystem M W) (h : PathData M n f) (hn : 2 ≤ n)
    (h5 : M (f (n - 1)) (f (n - 1 + 1)) = 5)
    (h3 : ∀ t, t < n → t ≠ n - 1 → M (f t) (f (t + 1)) = 3) : HasType M := by
  have hn4 : n < 4 := by
    by_contra hge
    refine no_end_five cs h.rev (by omega) ?_
    have := rev_label (M := M) (f := f) (n := n) (t := 0) (by omega)
    show 5 ≤ M (f (n - 0)) (f (n - (0 + 1)))
    rw [this, show n - 1 - 0 = n - 1 by omega, h5]
  have hcase : n = 2 ∨ n = 3 := by omega
  rcases hcase with rfl | rfl
  · exact finish h .H3 rfl trivial trivial
      (entries3 h CoxeterMatrix.H₃ ((h3 0 (by omega) (by omega)).trans (by decide)) (h5.trans (by decide)) (by decide))
  · exact finish h .H4 rfl trivial trivial
      (entries4 h CoxeterMatrix.H₄ ((h3 0 (by omega) (by omega)).trans (by decide))
        ((h3 1 (by omega) (by omega)).trans (by decide)) (h5.trans (by decide)) (by decide) (by decide) (by decide))

/-- Steps 2 to 8 of the hand proof. -/
theorem hasType_of_path (cs : CoxeterSystem M W) (h : PathData M n f) : HasType M := by
  have hge : ∀ t, t < n → 3 ≤ M (f t) (f (t + 1)) := fun t ht => three_le cs (h.adj t ht)
  by_cases hall : ∀ t, t < n → M (f t) (f (t + 1)) = 3
  · exact typeA h hall
  by_cases hn1 : n = 1
  · subst hn1; exact typeI2 cs h
  obtain ⟨k, hk, hk3⟩ : ∃ k, k < n ∧ M (f k) (f (k + 1)) ≠ 3 := by
    by_contra hno
    exact hall fun t ht => by
      by_contra hne
      exact hno ⟨t, ht, hne⟩
  have hn2 : 2 ≤ n := by omega
  have hkge := hge k hk
  have hkle := label_le_five cs h hn2 hk
  have huniq : ∀ t, t < n → t ≠ k → M (f t) (f (t + 1)) = 3 := by
    intro t ht htk
    by_contra hne
    have h1 := hge t ht
    rcases Nat.lt_or_gt_of_ne htk with hlt | hlt
    · exact no_P3 cs h hlt hk (by omega) (by omega)
    · exact no_P3 cs h hlt ht (by omega) (by omega)
  have hrk : M (f (n - (n - 1 - k))) (f (n - (n - 1 - k + 1))) = M (f k) (f (k + 1)) := by
    rw [rev_label (by omega), show n - 1 - (n - 1 - k) = k by omega]
  have hr3 : ∀ t, t < n → t ≠ n - 1 - k → M (f (n - t)) (f (n - (t + 1))) = 3 := by
    intro t ht htk
    rw [rev_label ht]
    exact huniq _ (by omega) (by omega)
  have hcase : M (f k) (f (k + 1)) = 4 ∨ M (f k) (f (k + 1)) = 5 := by omega
  rcases hcase with h4 | h5
  · by_cases hlast : k = n - 1
    · subst hlast; exact typeB h (by omega) h4 huniq
    by_cases hfirst : k = 0
    · subst hfirst
      exact typeB h.rev (by omega) (hrk.trans h4) hr3
    have hk1 : k = 1 := by
      by_contra hne
      refine no_inner_four cs h (a := k - 2) (by omega) ?_
      rw [show k - 2 + 2 = k by omega, show k - 2 + 3 = k + 1 by omega, h4]
    have hn3 : n = 3 := by
      by_contra hne
      refine no_inner_four cs h.rev (a := n - 1 - k - 2) (by omega) ?_
      show 4 ≤ M (f (n - (n - 1 - k - 2 + 2))) (f (n - (n - 1 - k - 2 + 3)))
      rw [show n - 1 - k - 2 + 2 = n - 1 - k by omega, show n - 1 - k - 2 + 3 = n - 1 - k + 1 by omega, hrk, h4]
    subst hk1
    subst hn3
    exact typeF4 h (huniq 0 (by omega) (by omega)) h4 (huniq 2 (by omega) (by omega))
  · by_cases hlast : k = n - 1
    · subst hlast; exact typeH cs h hn2 h5 huniq
    by_cases hfirst : k = 0
    · subst hfirst
      exact typeH cs h.rev hn2 (hrk.trans h5) hr3
    exfalso
    refine no_inner_five cs h (a := k - 1) (by omega) ?_
    rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega, h5]

end OnPath

end HXP4L7NCAux

theorem P4L7NC.unitProof_P4L7NC : P4L7NC.UNIT_P4L7NC := by
  intro B W _ _ M _ _ cs hirr
  constructor
  · intro hnb
    have hconn : (F26.coxeterGraph M).Connected := hirr.2
    have hacyc : (F26.coxeterGraph M).IsAcyclic := F8.coxeterGraph_isAcyclic cs
    obtain ⟨n, f, h⟩ := HXP4L7NCAux.exists_path hconn hacyc hnb
    exact HXP4L7NCAux.hasType_of_path cs h
  · rintro ⟨T, e, _, hE, hL⟩ b hb
    exact HXP4L7Aux.listed_nobranch T hL _ hE (e b) ((HXP4L7Aux.isBranch_reindex_iff M e b).mpr hb)

namespace P53M

open F26 D1Aux HXP4L7NCAux

variable {B : Type} [Fintype B] {M : CoxeterMatrix B}

/-- A path `g 0, ..., g m` and one more node `l`, joined to `g k` only. All labels are 3. -/
structure Fork (M : CoxeterMatrix B) (m k : ℕ) (g : ℕ → B) (l : B) : Prop where
  inj : ∀ s t, s ≤ m → t ≤ m → g s = g t → s = t
  adj : ∀ t, t < m → (coxeterGraph M).Adj (g t) (g (t + 1))
  surj : ∀ x, x = l ∨ ∃ t, t ≤ m ∧ g t = x
  nel : ∀ t, t ≤ m → g t ≠ l
  far : ∀ s t, s ≤ m → t ≤ m → (coxeterGraph M).Adj (g s) (g t) → s + 1 = t ∨ t + 1 = s
  lk : ∀ t, t ≤ m → ((coxeterGraph M).Adj l (g t) ↔ t = k)
  hk : 0 < k ∧ k < m
  lab : ∀ i j, (coxeterGraph M).Adj i j → M i j = 3

theorem Fork.rev {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l) :
    Fork M m (m - k) (fun t => g (m - t)) l where
  inj s t hs ht e := by have := h.inj _ _ (by omega) (by omega) e; omega
  adj t ht := by
    have h1 := h.adj (m - t - 1) (by omega)
    rw [show m - t - 1 + 1 = m - t by omega] at h1
    show (coxeterGraph M).Adj (g (m - t)) (g (m - (t + 1)))
    rw [show m - (t + 1) = m - t - 1 by omega]
    exact h1.symm
  surj x := by
    rcases h.surj x with h1 | ⟨t,ht,e⟩
    · exact Or.inl h1
    · refine Or.inr ⟨m - t, by omega, ?_⟩
      show g (m - (m - t)) = x
      rw [show m - (m - t) = t by omega]; exact e
  nel t ht := h.nel _ (by omega)
  far s t hs ht e := by have := h.far _ _ (by omega) (by omega) e; omega
  lk t ht := by
    have := h.hk
    rw [h.lk _ (by omega)]; omega
  hk := by have := h.hk; omega
  lab := h.lab

theorem Fork.gg {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    M (g i) (g j) = if i = j then 1 else if i + 1 = j ∨ j + 1 = i then 3 else 2 := by
  split_ifs with h1 h2
  · rw [h1]; exact M.diagonal _
  · apply h.lab
    rcases h2 with h2 | h2
    · rw [← h2]; exact h.adj i (by omega)
    · rw [← h2]; exact (h.adj j (by omega)).symm
  · by_contra hne
    exact h2 (h.far i j hi hj ((adj_iff M _ _).mpr ⟨fun e => h1 (h.inj i j hi hj e), hne⟩))

theorem Fork.lg {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l) {j : ℕ} (hj : j ≤ m) :
    M l (g j) = if j = k then 3 else 2 := by
  split_ifs with h1
  · exact h.lab _ _ ((h.lk j hj).mpr h1)
  · by_contra hne
    exact h1 ((h.lk j hj).mp ((adj_iff M _ _).mpr ⟨(h.nel j hj).symm, hne⟩))

theorem Fork.gl {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l) {j : ℕ} (hj : j ≤ m) :
    M (g j) l = if j = k then 3 else 2 := by rw [M.symmetric]; exact h.lg hj

/-- The type of a diagram, as a relabelling. -/
def Typed (M : CoxeterMatrix B) (T : UCore.TypeName) : Prop :=
  T.Valid ∧ ∃ e : B ≃ Fin T.rank, UCore.HasEntries T (CoxeterMatrix.reindex e M)

def fe (k : ℕ) : Option ℕ → Option ℕ → ℕ
  | some a, some b => if a = b then 1 else if a + 1 = b ∨ b + 1 = a then 3 else 2
  | none, some b => if b = k then 3 else 2
  | some a, none => if a = k then 3 else 2
  | none, none => 1

theorem Fork.finish {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l) (T : UCore.TypeName) (hv : T.Valid)
    (p : Fin T.rank → Option ℕ) (hp : ∀ i t, p i = some t → t ≤ m) (hinj : Function.Injective p)
    (hn : ∃ i, p i = none) (hs : ∀ t, t ≤ m → ∃ i, p i = some t)
    (hE : ∀ i j, T.entry i j = fe k (p i) (p j)) : Typed M T := by
  let φ : Fin T.rank → B := fun i => match p i with | some t => g t | none => l
  have hφs (i t) (hi : p i = some t) : φ i = g t := by simp only [φ, hi]
  have hφn (i) (hi : p i = none) : φ i = l := by simp only [φ, hi]
  have hb : Function.Bijective φ := by
    constructor
    · intro i j e
      apply hinj
      cases hi : p i with
      | none =>
        cases hj : p j with
        | none => rfl
        | some b => rw [hφn i hi, hφs j b hj] at e; exact absurd e.symm (h.nel b (hp j b hj))
      | some a =>
        cases hj : p j with
        | none => rw [hφs i a hi, hφn j hj] at e; exact absurd e (h.nel a (hp i a hi))
        | some b =>
          rw [hφs i a hi, hφs j b hj] at e
          rw [h.inj a b (hp i a hi) (hp j b hj) e]
    · intro x
      rcases h.surj x with rfl | ⟨t,ht,rfl⟩
      · obtain ⟨i,hi⟩ := hn
        exact ⟨i,hφn i hi⟩
      · obtain ⟨i,hi⟩ := hs t ht
        exact ⟨i,hφs i t hi⟩
  refine ⟨hv,(Equiv.ofBijective φ hb).symm,fun i j => ?_⟩
  show M (φ i) (φ j) = T.entry i j
  rw [hE]
  cases hi : p i with
  | none =>
    cases hj : p j with
    | none => rw [hφn i hi, hφn j hj]; exact M.diagonal _
    | some b => rw [hφn i hi, hφs j b hj]; exact h.lg (hp j b hj)
  | some a =>
    cases hj : p j with
    | none => rw [hφs i a hi, hφn j hj]; exact h.gl (hp i a hi)
    | some b => rw [hφs i a hi, hφs j b hj]; exact h.gg (hp i a hi) (hp j b hj)

variable {W : Type} [Group W] [Finite W]

/-- Two arms of length three or more next to the extra node: excluded. -/
theorem Fork.no_long (cs : CoxeterSystem M W) {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l)
    (h1 : 3 ≤ k) (h2 : k + 3 ≤ m) : False := by
  have hv : Function.Injective (![l, g k, g (k-1), g (k-2), g (k-3), g (k+1), g (k+2), g (k+3)] : Fin 8 → B) := by
    apply inj_of_lt
    intro i j hij e
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hij; decide)
      | exact h.nel _ (by omega) e.symm
      | (have := h.inj _ _ (by omega) (by omega) e; omega)
  have back (t : ℕ) (h0 : 0 < t) (ht : t ≤ m) : (coxeterGraph M).Adj (g t) (g (t - 1)) := by
    have := h.adj (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega] at this
    exact this.symm
  have key := test_edges cs _ hv (![2, 4, 3, 2, 1, 3, 2, 1] : Fin 8 → ℝ)
    (by intro k; fin_cases k <;> simp) ⟨0, by simp⟩
    (![0, 1, 2, 3, 1, 5, 6] : Fin 7 → Fin 8) (![1, 2, 3, 4, 5, 6, 7] : Fin 7 → Fin 8)
    (fun _ => (1 : ℝ)) (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · exact E_one_le cs ((h.lk k (by omega)).mpr rfl)
      · exact E_one_le cs (back k (by omega) (by omega))
      · exact E_one_le cs (back (k-1) (by omega) (by omega))
      · exact E_one_le cs (back (k-2) (by omega) (by omega))
      · exact E_one_le cs (h.adj k (by omega))
      · exact E_one_le cs (h.adj (k+1) (by omega))
      · exact E_one_le cs (h.adj (k+2) (by omega)))
  simp [Fin.sum_univ_succ] at key
  norm_num at key

/-- Arms of lengths one, two and five or more: excluded. -/
theorem Fork.no_nine (cs : CoxeterSystem M W) {m : ℕ} {g : ℕ → B} {l : B} (h : Fork M m 2 g l)
    (h2 : 7 ≤ m) : False := by
  have hv : Function.Injective (![l, g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7] : Fin 9 → B) := by
    apply inj_of_lt
    intro i j hij e
    fin_cases i <;> fin_cases j <;>
      first
      | (exfalso; revert hij; decide)
      | exact h.nel _ (by omega) e.symm
      | (have := h.inj _ _ (by omega) (by omega) e; omega)
  have key := test_edges cs _ hv (![3, 2, 4, 6, 5, 4, 3, 2, 1] : Fin 9 → ℝ)
    (by intro k; fin_cases k <;> simp) ⟨0, by simp⟩
    (![0, 1, 2, 3, 4, 5, 6, 7] : Fin 8 → Fin 9) (![3, 2, 3, 4, 5, 6, 7, 8] : Fin 8 → Fin 9)
    (fun _ => (1 : ℝ)) (by decide) (by decide) (by decide)
    (by
      intro e
      fin_cases e
      · exact E_one_le cs ((h.lk 2 (by omega)).mpr rfl)
      · exact E_one_le cs (h.adj 0 (by omega))
      · exact E_one_le cs (h.adj 1 (by omega))
      · exact E_one_le cs (h.adj 2 (by omega))
      · exact E_one_le cs (h.adj 3 (by omega))
      · exact E_one_le cs (h.adj 4 (by omega))
      · exact E_one_le cs (h.adj 5 (by omega))
      · exact E_one_le cs (h.adj 6 (by omega)))
  simp [Fin.sum_univ_succ] at key
  norm_num at key

theorem Fork.typeD {m : ℕ} {g : ℕ → B} {l : B} (h : Fork M m (m - 1) g l) (hm : 2 ≤ m) :
    Typed M (.D (m + 2)) := by
  refine h.finish (.D (m + 2)) (by change 4 ≤ m + 2; omega)
    (fun i : Fin (m + 2) => if (i : ℕ) ≤ m then some (i : ℕ) else none) ?_ ?_ ?_ ?_ ?_
  · intro i t hi
    try simp only at hi
    split_ifs at hi with h1
    have := Option.some.inj hi; omega
  · intro i j hij
    have hi := i.2
    have hj := j.2
    try simp only at hij
    split_ifs at hij with h1 h2 h2
    · exact Fin.ext (Option.some.inj hij)
    · exact Fin.ext (by change (i : ℕ) < m + 2 at hi; change (j : ℕ) < m + 2 at hj; omega)
  · exact ⟨(⟨m + 1, by omega⟩ : Fin (m + 2)), by simp⟩
  · intro t ht
    exact ⟨(⟨t, by omega⟩ : Fin (m + 2)), by simp [ht]⟩
  · intro (i : Fin (m + 2)) (j : Fin (m + 2))
    have hi := i.2
    have hj := j.2
    show UCore.dEntry (m + 2) i j = _
    unfold UCore.dEntry
    simp only [Fin.ext_iff]
    by_cases h1 : (i : ℕ) ≤ m <;> by_cases h2 : (j : ℕ) ≤ m <;> simp only [h1, h2, if_true, if_false, fe] <;>
      split_ifs <;> first | rfl | (exfalso; omega)

end P53M

namespace P53N

open F26 D1Aux HXP4L7NCAux P53M

section graph

variable {B : Type} [Fintype B] {M : CoxeterMatrix B} {W : Type} [Group W] [Finite W]

/-- The Coxeter matrix with the node `l` removed. -/
def cutM (M : CoxeterMatrix B) (l : B) : CoxeterMatrix {x : B // x ≠ l} where
  M i j := M i j
  isSymm := by ext i j; exact M.symmetric _ _
  diagonal i := M.diagonal _
  off_diagonal i j h := M.off_diagonal _ _ (fun e => h (Subtype.ext e))

theorem exists_fork (cs : CoxeterSystem M W) (hirr : IsIrreducible M) {b : B} (hb : D1.IsBranch M b) :
    ∃ m k g l, Fork M m k g l := by
  classical
  obtain ⟨⟨hT,huniq,hdeg,hlab⟩,harm,-⟩ := D1.unitProof_D1 B W M cs hirr
  obtain ⟨A,hA⟩ := harm b hb
  obtain ⟨l,hl,hbl,hmk⟩ := D8Aux.arm_nbr M hirr.2 b A
  have hlb : l ≠ b := hl
  have honly : ∀ x, (coxeterGraph M).Adj l x → x = b := by
    intro x hx
    by_contra hxb
    have h1 : (⟨x,hxb⟩ : ({b}ᶜ : Set B)) ∈ A.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hmk]
      apply SimpleGraph.ConnectedComponent.sound
      exact (SimpleGraph.Adj.reachable (show ((coxeterGraph M).induce ({b}ᶜ : Set B)).Adj ⟨l,hl⟩ ⟨x,hxb⟩ from hx)).symm
    have h2 : (⟨l,hl⟩ : ({b}ᶜ : Set B)) ∈ A.supp := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff]; exact hmk
    obtain ⟨a,ha⟩ := Set.ncard_eq_one.mp hA
    rw [ha] at h1 h2
    have h3 : (⟨x,hxb⟩ : ({b}ᶜ : Set B)) = ⟨l,hl⟩ := h1.trans h2.symm
    exact hx.ne (congrArg Subtype.val h3).symm
  let M' := cutM M l
  have hadj' (x y : {x : B // x ≠ l}) : (coxeterGraph M').Adj x y ↔ (coxeterGraph M).Adj x y := by
    rw [adj_iff, adj_iff]
    exact and_congr (not_congr Subtype.ext_iff) Iff.rfl
  have hdl : (coxeterGraph M).degree l = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨b,hbl.symm,honly⟩
  have hcind := hirr.2.induce_compl_singleton_of_degree_eq_one hdl
  let f : ((coxeterGraph M).induce ({l}ᶜ : Set B)) ≃g coxeterGraph M' :=
    { toFun := fun x => ⟨x.1,x.2⟩
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro x y; exact hadj' _ _ }
  have hconn' : (coxeterGraph M').Connected := f.connected_iff.mp hcind
  have hacyc' : (coxeterGraph M').IsAcyclic :=
    SimpleGraph.IsAcyclic.comap (⟨Subtype.val, fun {x y} h => (hadj' x y).mp h⟩ : coxeterGraph M' →g coxeterGraph M)
      Subtype.val_injective hT.2
  have himg (x : {x : B // x ≠ l}) : Subtype.val '' ((coxeterGraph M').neighborSet x) ⊆
      (coxeterGraph M).neighborSet x := by
    rintro _ ⟨y,hy,rfl⟩; exact (hadj' x y).mp hy
  have hnb' : ∀ x, ¬ D1.IsBranch M' x := by
    intro x hx
    unfold D1.IsBranch at hx
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at hx
    have h1 := Set.ncard_le_ncard (himg x) (Set.toFinite _)
    have h2 : D1.IsBranch M x := hx.trans h1
    have h3 : (x : B) = b := huniq _ _ h2 hb
    have h4 : l ∈ (coxeterGraph M).neighborSet x := by rw [h3]; exact hbl
    have h5 : l ∉ Subtype.val '' ((coxeterGraph M').neighborSet x) := by
      rintro ⟨y,_,hy⟩; exact y.2 hy
    have h6 := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨himg x,fun h => h5 (h ▸ h4)⟩)
      (Set.toFinite _)
    have h7 := hdeg b hb
    rw [h3] at h6
    omega
  obtain ⟨m,f',hp⟩ := exists_path hconn' hacyc' hnb'
  obtain ⟨k,hkm,hk⟩ := hp.surj ⟨b,hlb.symm⟩
  have hkb : ((f' k : {x : B // x ≠ l}) : B) = b := by rw [hk]
  refine ⟨m,k,fun t => f' t,l,?_⟩
  have hlk : ∀ t, t ≤ m → ((coxeterGraph M).Adj l (f' t) ↔ t = k) := by
    intro t ht
    constructor
    · intro h
      have h1 := honly _ h
      exact hp.inj t k ht hkm (Subtype.ext (h1.trans hkb.symm))
    · rintro rfl
      rw [hkb]; exact hbl.symm
  have hends : 0 < k ∧ k < m := by
    by_contra hno
    have hall : ∀ x, (coxeterGraph M).Adj b x → x = l ∨
        ∃ t, t ≤ m ∧ (k + 1 = t ∨ t + 1 = k) ∧ (f' t : B) = x := by
      intro x hx
      by_cases hxl : x = l
      · exact Or.inl hxl
      · obtain ⟨t,ht,e⟩ := hp.surj ⟨x,hxl⟩
        refine Or.inr ⟨t,ht,?_,by rw [e]⟩
        apply hp.far k t hkm ht
        rw [hadj', hkb, e]; exact hx
    have hsub : ∃ y, (coxeterGraph M).neighborSet b ⊆ {l, y} := by
      by_cases h0 : k = 0
      · refine ⟨f' 1, fun x hx => ?_⟩
        rcases hall x hx with h1 | ⟨t,_,h1,h2⟩
        · exact Or.inl h1
        · right
          have : t = 1 := by omega
          rw [this] at h2; exact h2.symm
      · refine ⟨f' (k - 1), fun x hx => ?_⟩
        rcases hall x hx with h1 | ⟨t,ht,h1,h2⟩
        · exact Or.inl h1
        · right
          have : t = k - 1 := by omega
          rw [this] at h2; exact h2.symm
    obtain ⟨y,hy⟩ := hsub
    have h1 := Set.ncard_le_ncard hy (Set.toFinite _)
    have h2 := Set.ncard_insert_le l {y}
    rw [Set.ncard_singleton] at h2
    have h3 := hdeg b hb
    omega
  exact {
    inj := fun s t hs ht e => hp.inj s t hs ht (Subtype.ext e)
    adj := fun t ht => (hadj' _ _).mp (hp.adj t ht)
    surj := fun x => by
      by_cases hx : x = l
      · exact Or.inl hx
      · obtain ⟨t,ht,e⟩ := hp.surj ⟨x,hx⟩
        exact Or.inr ⟨t,ht,by rw [e]⟩
    nel := fun t _ => (f' t).2
    far := fun s t hs ht h => hp.far s t hs ht ((hadj' _ _).mpr h)
    lk := hlk
    hk := hends
    lab := hlab b hb }

theorem fork_E6 {g : ℕ → B} {l : B} (h : Fork M 4 2 g l) : Typed M .E6 := by
  refine h.finish .E6 trivial (![some 0, none, some 1, some 2, some 3, some 4] : Fin 6 → Option ℕ)
    ?_ ?_ ⟨(1 : Fin 6), rfl⟩ ?_ ?_
  · intro (i : Fin 6) t; revert t; fin_cases i <;> simp
  · show Function.Injective (![some 0, none, some 1, some 2, some 3, some 4] : Fin 6 → Option ℕ)
    decide
  · intro t ht
    show ∃ i : Fin 6, (![some 0, none, some 1, some 2, some 3, some 4] : Fin 6 → Option ℕ) i = some t
    interval_cases t <;> decide
  · intro (i : Fin 6) (j : Fin 6)
    fin_cases i <;> fin_cases j <;> rfl

theorem fork_E7 {g : ℕ → B} {l : B} (h : Fork M 5 2 g l) : Typed M .E7 := by
  refine h.finish .E7 trivial (![some 0, none, some 1, some 2, some 3, some 4, some 5] : Fin 7 → Option ℕ)
    ?_ ?_ ⟨(1 : Fin 7), rfl⟩ ?_ ?_
  · intro (i : Fin 7) t; revert t; fin_cases i <;> simp
  · show Function.Injective (![some 0, none, some 1, some 2, some 3, some 4, some 5] : Fin 7 → Option ℕ)
    decide
  · intro t ht
    show ∃ i : Fin 7, (![some 0, none, some 1, some 2, some 3, some 4, some 5] : Fin 7 → Option ℕ) i = some t
    interval_cases t <;> decide
  · intro (i : Fin 7) (j : Fin 7)
    fin_cases i <;> fin_cases j <;> rfl

theorem fork_E8 {g : ℕ → B} {l : B} (h : Fork M 6 2 g l) : Typed M .E8 := by
  refine h.finish .E8 trivial (![some 0, none, some 1, some 2, some 3, some 4, some 5, some 6] : Fin 8 → Option ℕ)
    ?_ ?_ ⟨(1 : Fin 8), rfl⟩ ?_ ?_
  · intro (i : Fin 8) t; revert t; fin_cases i <;> simp
  · show Function.Injective (![some 0, none, some 1, some 2, some 3, some 4, some 5, some 6] : Fin 8 → Option ℕ)
    decide
  · intro t ht
    show ∃ i : Fin 8, (![some 0, none, some 1, some 2, some 3, some 4, some 5, some 6] : Fin 8 → Option ℕ) i = some t
    interval_cases t <;> decide
  · intro (i : Fin 8) (j : Fin 8)
    fin_cases i <;> fin_cases j <;> rfl

theorem fork_typed (cs : CoxeterSystem M W) {m k : ℕ} {g : ℕ → B} {l : B} (h : Fork M m k g l) :
    ∃ T, Typed M T := by
  have key : ∀ {k : ℕ} {g : ℕ → B}, Fork M m k g l → k + k ≤ m → ∃ T, Typed M T := by
    intro k g h hk
    have hk0 := h.hk
    by_cases h1 : k = 1
    · subst h1
      have h2 := h.rev
      exact ⟨_,h2.typeD (by omega)⟩
    by_cases h2 : k = 2
    · subst h2
      by_cases h7 : 7 ≤ m
      · exact (h.no_nine cs h7).elim
      have hm : m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hm with rfl | rfl | rfl
      · exact ⟨_,fork_E6 h⟩
      · exact ⟨_,fork_E7 h⟩
      · exact ⟨_,fork_E8 h⟩
    · exact (h.no_long cs (by omega) (by omega)).elim
  by_cases hk : k + k ≤ m
  · exact key h hk
  · exact key h.rev (by omega)

end graph

/-- **The classification of the finite irreducible Coxeter systems**, the Prop `UCore.CLASS` of the library. -/
theorem class_all : UCore.CLASS := by
  intro B W _ _ M _ _ cs hirr
  by_cases hb : ∃ b, D1.IsBranch M b
  · obtain ⟨b,hb⟩ := hb
    obtain ⟨m,k,g,l,h⟩ := exists_fork cs hirr hb
    obtain ⟨T,hv,e,hE⟩ := fork_typed cs h
    exact ⟨T,e,hv,hE⟩
  · obtain ⟨T,e,hv,hE,_⟩ := (P4L7NC.unitProof_P4L7NC B W M cs hirr).mp (fun b h => hb ⟨b,h⟩)
    exact ⟨T,e,hv,hE⟩

end P53N

end HXCLASSNCAux

theorem CLASSNC.unitProof_CLASSNC : CLASSNC.UNIT_CLASSNC := HXCLASSNCAux.P53N.class_all
