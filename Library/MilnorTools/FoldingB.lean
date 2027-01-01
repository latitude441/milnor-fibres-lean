/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.InnerDvLast
public import Library.MilnorTools.GoodFormRestrictS

@[expose] public section

/-!
# Type `B_n` by folding the diagram of type `D_(n+1)`

HAND PROOF. The map `bl` sends the node `i` of `D_(n+1)` to `min(i, n-1)`, so the two end nodes of
the fork go to the last node of `B_n`. (1) `folding_B`: this is a folding: no two nodes of a block
are joined, and the number of the edges from a node of the block `j` to the block `l` depends only
on `j` and `l`; it is the number `Mb j l`, which is `2` from the block before the fork to the fork,
`1` for other neighbours, and `0` else. The proof is a check of cases on the indices. (2) `fold_B`:
the sums of the simple roots over the blocks are the simple roots of a folded root system, and the
angles are given by `Mb j l · Mb l j = 4 cos²(π/m_jl)`. The products are `2`, `1` and `0`, so `m_jl`
is `4` at the fork, `3` for other neighbours and `2` else: this is type `B_n`. (3) `posoddS_B`: for
odd `m` the positive form for `D_(n+1)` (`DNPOS.dnpos`) gives one for the folded system by the
general reduction (`REDS.reducesS`). `levelone_B` is the same statement for all `n ≥ 3`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The case is `n ≥ 3` and `m` odd.
-/

section partLB

set_option linter.unusedSectionVars false

open FOLDU THMRED Finset

open scoped InnerProductSpace

namespace L101LB

variable (n : ℕ) [hn : Fact (3 ≤ n)]

def bl : Fin (n + 1) → Fin n := fun i => ⟨min i.val (n - 1), by have := hn.out; omega⟩

/-- the numbers of edges from a node of one block to another block -/
def Mb : Fin n → Fin n → ℝ := fun j l => if j.val + 1 = l.val then (if l.val + 1 = n then 2 else 1) else if l.val + 1 = j.val then 1 else 0

instance : Fact (4 ≤ n + 1) := ⟨by have := hn.out; omega⟩

theorem D_ent (i k : Fin (n + 1)) : CartanMatrix.D (n + 1) i k = if i = k then 2 else if (i.val + 1 = k.val ∧ k.val < n) ∨ (k.val + 1 = i.val ∧ i.val < n) ∨ (i.val = n ∧ k.val + 2 = n) ∨ (k.val = n ∧ i.val + 2 = n) then -1 else 0 := by
  have h3 := hn.out
  have h1 := i.2; have h2 := k.2
  simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem folding_B {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {a : Fin (n + 1) → E} (ha : ∀ i j, ⟪a i, a j⟫_ℝ = (CartanMatrix.D (n + 1) i j : ℝ)) :
    IsFolding a (bl n) (fun _ => 1) (Mb n) := by
  have h3 := hn.out
  classical
  refine folding_of_adj (fun i k => (i.val + 1 = k.val ∧ k.val < n) ∨ (k.val + 1 = i.val ∧ i.val < n) ∨ (i.val = n ∧ k.val + 2 = n) ∨ (k.val = n ∧ i.val + 2 = n)) ?_ ?_ (fun _ => one_pos) ?_ ?_
  · intro i k
    rw [ha, D_ent]
    split_ifs <;> simp
  · intro j
    exact ⟨⟨j.val, by omega⟩, Fin.ext (by simp only [bl]; have := j.2; omega)⟩
  · intro i k hik h
    have h1 := i.2; have h2 := k.2
    simp only [bl, Fin.ext_iff] at h hik
    omega
  · intro i l hil
    have h1 := i.2; have h2 := l.2
    rw [Fin.sum_univ_castSucc, mul_one]
    have e1 : ∀ k : Fin n, bl n k.castSucc = k := fun k => Fin.ext (by simp only [bl, Fin.val_castSucc]; have := k.2; omega)
    have e2 : ∑ k : Fin n, (if bl n k.castSucc = l ∧ ((i.val + 1 = k.castSucc.val ∧ k.castSucc.val < n) ∨ (k.castSucc.val + 1 = i.val ∧ i.val < n) ∨ (i.val = n ∧ k.castSucc.val + 2 = n) ∨ (k.castSucc.val = n ∧ i.val + 2 = n)) then (1 : ℝ) else 0) =
        if ((i.val + 1 = l.val) ∨ (l.val + 1 = i.val ∧ i.val < n) ∨ (i.val = n ∧ l.val + 2 = n)) then 1 else 0 := by
      rw [sum_eq_single l]
      · rw [e1]
        congr 1
        simp only [Fin.val_castSucc, true_and, eq_iff_iff]
        omega
      · intro k _ hk
        rw [e1, ite_eq_right fun h => hk h.1]
      · exact fun h => absurd (mem_univ l) h
    rw [e2]
    have hil' : min i.val (n - 1) ≠ l.val := fun h => hil (Fin.ext h)
    have e3 : (bl n (Fin.last n) = l ∧ (i.val + 1 = (Fin.last n).val ∧ (Fin.last n).val < n ∨ (Fin.last n).val + 1 = i.val ∧ i.val < n ∨ i.val = n ∧ (Fin.last n).val + 2 = n ∨ (Fin.last n).val = n ∧ i.val + 2 = n)) ↔ (l.val + 1 = n ∧ i.val + 2 = n) := by
      have v1 : (Fin.last n).val = n := rfl
      have v2 : bl n (Fin.last n) = l ↔ min n (n - 1) = l.val := Fin.ext_iff
      rw [v2, v1]
      clear hil e2 e1
      omega
    have e4 : ∀ j k : ℕ, j = min i.val (n - 1) → k = l.val → (if j + 1 = k then (if k + 1 = n then (2 : ℝ) else 1) else if k + 1 = j then 1 else 0) = (if (i.val + 1 = l.val ∨ l.val + 1 = i.val ∧ i.val < n ∨ i.val = n ∧ l.val + 2 = n) then 1 else 0) + (if (l.val + 1 = n ∧ i.val + 2 = n) then 1 else 0) := by
      intro j k hj hk
      split_ifs <;> first | (exfalso; omega) | norm_num
    have e5 : Mb n (bl n i) l = _ := e4 (bl n i).val l.val rfl rfl
    rw [e5]
    congr 1
    simp only [e3]

theorem fold_B {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : Set E} {a : Fin (n + 1) → E} (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ))
    (ha : ∀ i j, ⟪a i, a j⟫_ℝ = (CartanMatrix.D (n + 1) i j : ℝ)) :
    HasType (foldSimple a (bl n) fun _ => 1) (CoxeterMatrix.B n) := by
  have h3 := hn.out
  obtain ⟨h1, h2⟩ := fold_u h hs hI (folding_B n ha)
  refine type_of_sq (fun j => h1.rootSystem.norm _ (h1.h4_simple.mem j)) h2 ?_
  intro j l hjl
  have a1 := j.2; have a2 := l.2
  have hjl' : j.val ≠ l.val := fun h => hjl (Fin.ext h)
  have e : (CoxeterMatrix.B n).M j l = if (j.val + 1 = n ∧ l.val + 2 = n) ∨ (l.val + 1 = n ∧ j.val + 2 = n) then 4 else if l.val + 1 = j.val ∨ j.val + 1 = l.val then 3 else 2 := by
    simp only [CoxeterMatrix.B, Matrix.of_apply, ite_eq_right hjl]
    congr 1
    rw [eq_iff_iff]
    constructor <;> intro h <;> zify at * <;> omega
  change 0 ≤ Real.cos (Real.pi / ((CoxeterMatrix.B n).M j l : ℝ)) ∧ 4 * Real.cos (Real.pi / ((CoxeterMatrix.B n).M j l : ℝ)) ^ 2 = _
  rw [e]
  have c4 : Real.cos (Real.pi / ((4 : ℕ) : ℝ)) = √2 / 2 := by push_cast; exact Real.cos_pi_div_four
  have c3 : Real.cos (Real.pi / ((3 : ℕ) : ℝ)) = 1 / 2 := by push_cast; exact Real.cos_pi_div_three
  have c2 : Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by push_cast; exact Real.cos_pi_div_two
  have s2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases b1 : (j.val + 1 = n ∧ l.val + 2 = n) ∨ (l.val + 1 = n ∧ j.val + 2 = n)
  · rw [ite_eq_left b1, c4]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, s2]
    unfold Mb
    rcases b1 with b1 | b1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; norm_num
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_right b1]
    by_cases b2 : l.val + 1 = j.val ∨ j.val + 1 = l.val
    · rw [ite_eq_left b2, c3]
      refine ⟨by norm_num, ?_⟩
      unfold Mb
      rcases b2 with b2 | b2
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; norm_num
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; norm_num
    · rw [ite_eq_right b2, c2]
      refine ⟨le_rfl, ?_⟩
      unfold Mb
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

/-- **Type `B_n`, `n ≥ 3`, every odd level**: a `W`-invariant form of degree `m h + 2` with positive real part on `SIG_1^(m)` without `0` -/
theorem posoddS_B.{v} (m : ℕ) (hm : Odd m) : REDS.POSODDS.{v} (gramOf (CoxeterMatrix.B n)) m := by
  have h3 := hn.out
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h := DNPOS.realizes_D (n + 1)
  exact REDS.reducesS h (folding_B n h.gram) (fold_B n h.root h.simple h.irred h.gram) m (DNPOS.dnpos (n + 1) m hm)

theorem levelone_B.{v} : ∀ n : ℕ, 3 ≤ n → ∀ m : ℕ, Odd m → REDS.POSODDS.{v} (gramOf (CoxeterMatrix.B n)) m := fun n h m hm => by
  have : Fact (3 ≤ n) := ⟨h⟩
  exact posoddS_B n m hm

end L101LB

end partLB
