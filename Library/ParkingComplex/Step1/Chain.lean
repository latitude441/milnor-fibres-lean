/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Sign rules and the double complex of a complex with marked vertices

HAND PROOF. `sign s v` is `(-1)` to the number of the elements of `s` below `v`. If `a` is added to
`s`, the sign of `b` changes exactly when `a < b`. So the two orders in which two different vertices
`v, w` are added (or removed) give opposite signs (`sign_swap`, `sign_erase_swap`), and a sum over
ordered pairs `v ≠ w` of an antisymmetric function is `0` (`sum_erase_antisymm`). This gives `gbd ∘
gbd = 0`, `gcobd ∘ gcobd = 0`, `idcU ∘ idcU = 0` and `idcH idcU + idcU idcH = 0`, thus `idcD ∘ idcD
= 0` for `idcD = idcH + idcU`.

Degrees and supports: a set `s ∪ v` has one element more than `s`, and a superset of a set that is
not a face is not a face. So the differentials lower the degree by one and stay in the chains of the
complex.

The slant `slant ζ σ` has the entry `theta σ ρ · ζ(σ ∪ ρ)` at `(σ, ρ)` for `ρ` disjoint from `σ`,
where `theta` is the sign of the shuffle. The identity `sign (ρ+v, v) theta σ (ρ+v) = theta σ ρ
(-1)^|σ| sign (σ∪ρ+v, v)` (`sign_theta_right`) gives `idcH (slant ζ σ) = ± gbd ζ (σ ∪ ρ)` at `(σ,
ρ)`, which is `0` for a cycle `ζ`. The product formula for `theta` gives `idcU B (slant ζ σ) = ∑_{v
∈ B ∖ σ} ± slant ζ (σ ∪ v)` (`slant_u`). `chainFacts` collects these statements.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Chain

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type*} [LinearOrder V] [Fintype V]

section NoFintype

omit [Fintype V]

theorem gcobd_apply (K : Finset (Finset V)) (c : Finset V → ℤ) (s : Finset V) :
    gcobd K c s = if s ∈ K then ∑ v ∈ s, sign s v * c (s.erase v) else 0 := rfl

theorem idcU_apply (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    idcU B c σ ρ = ∑ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * c (σ.erase v) (insert v ρ) := rfl

theorem slant_apply (ζ : Finset V → ℤ) (σ σ' ρ : Finset V) :
    slant ζ σ σ' ρ = if σ' = σ ∧ Disjoint σ ρ then theta σ ρ * ζ (σ ∪ ρ) else 0 := rfl

omit [LinearOrder V] in
theorem mem_gradeC {n : ℤ} {c : Finset V → ℤ} :
    c ∈ gradeC V n ↔ ∀ s : Finset V, (s.card : ℤ) ≠ n + 1 → c s = 0 := Iff.rfl

omit [LinearOrder V] in
theorem mem_supp {K : Finset (Finset V)} {c : Finset V → ℤ} :
    c ∈ supp K ↔ ∀ s, s ∉ K → c s = 0 := Iff.rfl

omit [LinearOrder V] in
theorem mem_gradeT {n : ℤ} {c : Finset V → Finset V → ℤ} :
    c ∈ gradeT V n ↔ ∀ σ ρ : Finset V, (ρ.card : ℤ) ≠ n → c σ ρ = 0 := Iff.rfl

theorem mem_cellsT {Δ : Finset (Finset V)} {B : Finset V} {c : Finset V → Finset V → ℤ} :
    c ∈ cellsT Δ B ↔ ∀ σ ρ : Finset V, ¬ (σ ⊆ B ∧ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ) → c σ ρ = 0 :=
  Iff.rfl

theorem sign_insert_self (s : Finset V) (v : V) : sign (insert v s) v = sign s v := by
  unfold F1.sign
  rw [Finset.filter_insert]
  simp

theorem sign_insert_of_lt (s : Finset V) {a b : V} (ha : a ∉ s) (hab : a < b) :
    sign (insert a s) b = -sign s b := by
  have hn : a ∉ s.filter (fun u => u < b) := fun h => ha (Finset.mem_filter.1 h).1
  have hf : (insert a s).filter (fun u => u < b) = insert a (s.filter (fun u => u < b)) := by
    rw [Finset.filter_insert]
    simp [hab]
  unfold F1.sign
  rw [hf, Finset.card_insert_of_notMem hn, pow_succ, mul_neg_one]

theorem sign_insert_of_not_lt (s : Finset V) {a b : V} (hab : ¬ a < b) :
    sign (insert a s) b = sign s b := by
  have hf : (insert a s).filter (fun u => u < b) = s.filter (fun u => u < b) := by
    rw [Finset.filter_insert]
    simp [hab]
  unfold F1.sign
  rw [hf]

theorem sign_erase_of_lt (s : Finset V) {a b : V} (ha : a ∈ s) (hab : a < b) :
    sign (s.erase a) b = -sign s b := by
  have h := sign_insert_of_lt (s.erase a) (Finset.notMem_erase a s) hab
  rw [Finset.insert_erase ha] at h
  rw [h, neg_neg]

theorem sign_erase_of_not_lt (s : Finset V) {a b : V} (ha : a ∈ s) (hab : ¬ a < b) :
    sign (s.erase a) b = sign s b := by
  have h := sign_insert_of_not_lt (s.erase a) hab
  rw [Finset.insert_erase ha] at h
  rw [h]

/-- (internal) The sign identity behind `gbd ∘ gbd = 0`, `idcU ∘ idcU = 0` and `idcH idcU + idcU idcH = 0`:
removing `w` then `v` and removing `v` then `w` carry opposite signs. -/
theorem sign_swap (s : Finset V) (v w : V) (hv : v ∉ s) (hw : w ∉ s) (hvw : v ≠ w) :
    sign (insert v s) v * sign (insert w (insert v s)) w =
      -(sign (insert w s) w * sign (insert v (insert w s)) v) := by
  rw [sign_insert_self s v, sign_insert_self (insert v s) w, sign_insert_self s w,
    sign_insert_self (insert w s) v]
  rcases lt_or_gt_of_ne hvw with h | h
  · rw [sign_insert_of_lt s hv h, sign_insert_of_not_lt s (not_lt.2 h.le)]
    ring
  · rw [sign_insert_of_not_lt s (not_lt.2 h.le), sign_insert_of_lt s hw h]
    ring

/-- (internal) The sign identity behind `gcobd ∘ gcobd = 0`. -/
theorem sign_erase_swap (s : Finset V) (v w : V) (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    sign s v * sign (s.erase v) w = -(sign s w * sign (s.erase w) v) := by
  rcases lt_or_gt_of_ne hvw with h | h
  · rw [sign_erase_of_lt s hv h, sign_erase_of_not_lt s hw (not_lt.2 h.le)]
    ring
  · rw [sign_erase_of_not_lt s hv (not_lt.2 h.le), sign_erase_of_lt s hw h]
    ring

theorem sign_union (s t : Finset V) (v : V) (h : Disjoint s t) :
    sign (s ∪ t) v = sign s v * sign t v := by
  unfold F1.sign
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h), pow_add]

theorem sign_mul_self (s : Finset V) (v : V) : sign s v * sign s v = 1 := by
  unfold F1.sign
  rw [← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- `(-1)^|σ| = sign σ v · (-1)^#{x ∈ σ : v < x}` for `v ∉ σ`. -/
theorem neg_one_pow_card_eq (σ : Finset V) (v : V) (hv : v ∉ σ) :
    (-1 : ℤ) ^ σ.card = sign σ v * (-1) ^ (σ.filter (fun x => v < x)).card := by
  have hf : σ.filter (fun x => ¬ x < v) = σ.filter (fun x => v < x) := by
    apply Finset.filter_congr
    intro x hx
    have hxv : x ≠ v := fun e => hv (e ▸ hx)
    constructor
    · intro h
      exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm hxv)
    · intro h
      exact not_lt.2 h.le
  have hc := Finset.card_filter_add_card_filter_not (s := σ) (fun x => x < v)
  rw [hf] at hc
  unfold F1.sign
  rw [← pow_add, hc]

theorem theta_eq_prod (σ ρ : Finset V) : theta σ ρ = ∏ x ∈ σ, sign ρ x := by
  unfold F1.theta F1.sign
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.card_filter]

theorem theta_insert_left (σ ρ : Finset V) (v : V) (hv : v ∉ σ) :
    theta (insert v σ) ρ = sign ρ v * theta σ ρ := by
  rw [theta_eq_prod, theta_eq_prod, Finset.prod_insert hv]

theorem theta_insert_right (σ ρ : Finset V) (v : V) (hv : v ∉ ρ) :
    theta σ (insert v ρ) = (-1) ^ (σ.filter (fun x => v < x)).card * theta σ ρ := by
  rw [theta_eq_prod, theta_eq_prod]
  have h : ∀ x ∈ σ, sign (insert v ρ) x = (if v < x then -1 else 1) * sign ρ x := by
    intro x _
    by_cases hx : v < x
    · rw [ite_eq_left hx, sign_insert_of_lt ρ hv hx, neg_one_mul]
    · rw [ite_eq_right hx, sign_insert_of_not_lt ρ hx, one_mul]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one,
    mul_one, Finset.prod_const]

/-- The slant sign identity (`slant_cycle`): for `v ∉ σ ∪ ρ`, `σ ∩ ρ = ∅`,
`sign (ρ+v, v) · theta σ (ρ+v) = theta σ ρ · (-1)^|σ| · sign (σ∪ρ+v, v)`. -/
theorem sign_theta_right (σ ρ : Finset V) (v : V) (hvσ : v ∉ σ) (hvρ : v ∉ ρ) (hd : Disjoint σ ρ) :
    sign (insert v ρ) v * theta σ (insert v ρ) =
      theta σ ρ * (-1) ^ σ.card * sign (insert v (σ ∪ ρ)) v := by
  rw [sign_insert_self, sign_insert_self, theta_insert_right σ ρ v hvρ, sign_union σ ρ v hd,
    neg_one_pow_card_eq σ v hvσ]
  have h := sign_mul_self σ v
  linear_combination
    (-(theta σ ρ * (-1) ^ (σ.filter (fun x => v < x)).card * sign ρ v)) * h

/-- A double sum over ordered pairs `v ≠ w` of `S` of an antisymmetric function vanishes. -/
theorem sum_erase_antisymm (S : Finset V) (f : V → V → ℤ)
    (h : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → f v w = -f w v) :
    ∑ v ∈ S, ∑ w ∈ S.erase v, f v w = 0 := by
  let g : V → V → ℤ := fun v w => if v = w then 0 else f v w
  have h1 : ∀ v ∈ S, ∑ w ∈ S.erase v, f v w = ∑ w ∈ S, g v w := by
    intro v hv
    rw [← Finset.add_sum_erase S (g v) hv]
    have hz : g v v = 0 := ite_eq_left rfl
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro w hw
    exact (ite_eq_right (Finset.ne_of_mem_erase hw).symm).symm
  have h2 : ∀ v ∈ S, ∀ w ∈ S, g v w = -g w v := by
    intro v hv w hw
    by_cases e : v = w
    · subst e
      simp [g]
    · show (if v = w then 0 else f v w) = -(if w = v then 0 else f w v)
      rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
      exact h v hv w hw e
  rw [Finset.sum_congr rfl h1]
  have h3 : ∑ v ∈ S, ∑ w ∈ S, g v w = -∑ v ∈ S, ∑ w ∈ S, g v w := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro w hw
    exact h2 w hw v hv
  linarith

end NoFintype

theorem gbd_apply (c : Finset V → ℤ) (t : Finset V) :
    gbd c t = ∑ v ∈ tᶜ, sign (insert v t) v * c (insert v t) := rfl

theorem idcH_apply (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    idcH c σ ρ = gbd (c σ) ρ := rfl

theorem idcD_apply (B : Finset V) (c : Finset V → Finset V → ℤ) (σ ρ : Finset V) :
    idcD B c σ ρ = idcH c σ ρ + idcU B c σ ρ := rfl

theorem idcD_eq (B : Finset V) (c : Finset V → Finset V → ℤ) : idcD B c = idcH c + idcU B c := rfl

theorem gbd_gbd (c : Finset V → ℤ) : gbd (gbd c) = 0 := by
  funext t
  rw [Pi.zero_apply, gbd_apply]
  have e : ∀ v ∈ tᶜ, sign (insert v t) v * gbd c (insert v t) =
      ∑ w ∈ tᶜ.erase v, sign (insert v t) v *
        (sign (insert w (insert v t)) w * c (insert w (insert v t))) := by
    intro v _
    rw [gbd_apply, Finset.compl_insert, Finset.mul_sum]
  rw [Finset.sum_congr rfl e]
  refine sum_erase_antisymm tᶜ (fun v w => sign (insert v t) v *
    (sign (insert w (insert v t)) w * c (insert w (insert v t)))) ?_
  intro v hv w hw hvw
  have hs := sign_swap t v w (Finset.mem_compl.1 hv) (Finset.mem_compl.1 hw) hvw
  rw [Finset.insert_comm v w t] at hs ⊢
  linear_combination c (insert w (insert v t)) * hs

theorem gbd_grade (n : ℤ) (c : Finset V → ℤ) (hc : c ∈ gradeC V (n + 1)) : gbd c ∈ gradeC V n := by
  rw [mem_gradeC] at hc ⊢
  intro t ht
  rw [gbd_apply]
  apply Finset.sum_eq_zero
  intro v hv
  have hcard : ((insert v t).card : ℤ) ≠ n + 1 + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hv)]
    push_cast
    omega
  rw [hc (insert v t) hcard, mul_zero]

theorem gbd_supp (K : Finset (Finset V)) (hK : IsComplex K) (c : Finset V → ℤ) (hc : c ∈ supp K) :
    gbd c ∈ supp K := by
  rw [mem_supp] at hc ⊢
  intro t ht
  rw [gbd_apply]
  apply Finset.sum_eq_zero
  intro v _
  have hn : insert v t ∉ K := fun h => ht (hK.2 _ h t (Finset.subset_insert v t))
  rw [hc (insert v t) hn, mul_zero]

omit [Fintype V] in
theorem gcobd_gcobd (K : Finset (Finset V)) (hK : IsComplex K) (c : Finset V → ℤ) :
    gcobd K (gcobd K c) = 0 := by
  funext s
  rw [Pi.zero_apply, gcobd_apply]
  by_cases hs : s ∈ K
  · rw [ite_eq_left hs]
    have e : ∀ v ∈ s, sign s v * gcobd K c (s.erase v) =
        ∑ w ∈ s.erase v, sign s v * (sign (s.erase v) w * c ((s.erase v).erase w)) := by
      intro v _
      rw [gcobd_apply, ite_eq_left (hK.2 s hs _ (Finset.erase_subset v s)), Finset.mul_sum]
    rw [Finset.sum_congr rfl e]
    refine sum_erase_antisymm s
      (fun v w => sign s v * (sign (s.erase v) w * c ((s.erase v).erase w))) ?_
    intro v hv w hw hvw
    have hs' := sign_erase_swap s v w hv hw hvw
    rw [Finset.erase_right_comm (s := s) (a := v) (b := w)]
    linear_combination c ((s.erase w).erase v) * hs'
  · rw [ite_eq_right hs]

omit [Fintype V] in
theorem gcobd_grade (K : Finset (Finset V)) (n : ℤ) (c : Finset V → ℤ) (hc : c ∈ gradeRev V (n + 1)) :
    gcobd K c ∈ gradeRev V n := by
  have hc' : ∀ s : Finset V, (s.card : ℤ) ≠ -(n + 1) + 1 → c s = 0 := hc
  show ∀ s : Finset V, (s.card : ℤ) ≠ -n + 1 → gcobd K c s = 0
  intro s hs
  rw [gcobd_apply]
  by_cases hK : s ∈ K
  · rw [ite_eq_left hK]
    apply Finset.sum_eq_zero
    intro v hv
    have h1 : 1 ≤ s.card := Finset.card_pos.2 ⟨v, hv⟩
    have hcard : ((s.erase v).card : ℤ) ≠ -(n + 1) + 1 := by
      rw [Finset.card_erase_of_mem hv]
      omega
    rw [hc' (s.erase v) hcard, mul_zero]
  · rw [ite_eq_right hK]

omit [Fintype V] in
theorem gcobd_supp (K : Finset (Finset V)) (c : Finset V → ℤ) : gcobd K c ∈ supp K := by
  rw [mem_supp]
  intro s hs
  rw [gcobd_apply, ite_eq_right hs]

theorem idcH_idcH (c : Finset V → Finset V → ℤ) : idcH (idcH c) = 0 := by
  funext σ
  exact gbd_gbd (c σ)

omit [Fintype V] in
theorem idcU_idcU (B : Finset V) (c : Finset V → Finset V → ℤ) : idcU B (idcU B c) = 0 := by
  funext σ ρ
  rw [Pi.zero_apply, Pi.zero_apply, idcU_apply]
  have hd : ∀ v ∈ (σ ∩ B) \ ρ, ((σ.erase v) ∩ B) \ (insert v ρ) = ((σ ∩ B) \ ρ).erase v := by
    intro v _
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
    tauto
  have e : ∀ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * idcU B c (σ.erase v) (insert v ρ) =
      ∑ w ∈ ((σ ∩ B) \ ρ).erase v, sign (insert v ρ) v * (sign (insert w (insert v ρ)) w *
        c ((σ.erase v).erase w) (insert w (insert v ρ))) := by
    intro v hv
    rw [idcU_apply, hd v hv, Finset.mul_sum]
  rw [Finset.sum_congr rfl e]
  refine sum_erase_antisymm _ (fun v w => sign (insert v ρ) v * (sign (insert w (insert v ρ)) w *
        c ((σ.erase v).erase w) (insert w (insert v ρ)))) ?_
  intro v hv w hw hvw
  have hv' : v ∉ ρ := (Finset.mem_sdiff.1 hv).2
  have hw' : w ∉ ρ := (Finset.mem_sdiff.1 hw).2
  have hs := sign_swap ρ v w hv' hw' hvw
  rw [Finset.insert_comm v w ρ] at hs ⊢
  rw [Finset.erase_right_comm (s := σ) (a := v) (b := w)]
  linear_combination c ((σ.erase w).erase v) (insert w (insert v ρ)) * hs

theorem idcH_idcU_add (B : Finset V) (c : Finset V → Finset V → ℤ) :
    idcH (idcU B c) + idcU B (idcH c) = 0 := by
  funext σ ρ
  simp only [Pi.add_apply, Pi.zero_apply]
  rw [idcH_apply, gbd_apply, idcU_apply]
  have e1 : ∀ x ∈ ρᶜ, sign (insert x ρ) x * idcU B c σ (insert x ρ) =
      ∑ v ∈ ((σ ∩ B) \ ρ).erase x, sign (insert x ρ) x * (sign (insert v (insert x ρ)) v *
        c (σ.erase v) (insert v (insert x ρ))) := by
    intro x _
    have hdom : (σ ∩ B) \ insert x ρ = ((σ ∩ B) \ ρ).erase x := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert]
      tauto
    rw [idcU_apply, hdom, Finset.mul_sum]
  have e2 : ∀ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * idcH c (σ.erase v) (insert v ρ) =
      ∑ x ∈ ρᶜ.erase v, sign (insert v ρ) v * (sign (insert x (insert v ρ)) x *
        c (σ.erase v) (insert x (insert v ρ))) := by
    intro v _
    rw [idcH_apply, gbd_apply, Finset.compl_insert, Finset.mul_sum]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  rw [Finset.sum_comm' (t' := (σ ∩ B) \ ρ) (s' := fun v => ρᶜ.erase v)]
  · rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro v hv
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x hx
    have hv' : v ∉ ρ := (Finset.mem_sdiff.1 hv).2
    have hx' : x ∉ ρ := Finset.mem_compl.1 (Finset.mem_of_mem_erase hx)
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx
    have hs := sign_swap ρ x v hx' hv' hxv
    rw [Finset.insert_comm v x ρ] at hs ⊢
    linear_combination c (σ.erase v) (insert x (insert v ρ)) * hs
  · intro x v
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hx, hvx, hv⟩
      exact ⟨⟨Ne.symm hvx, hx⟩, hv⟩
    · rintro ⟨⟨hxv, hx⟩, hv⟩
      exact ⟨hx, Ne.symm hxv, hv⟩

theorem idcD_idcD (B : Finset V) (c : Finset V → Finset V → ℤ) : idcD B (idcD B c) = 0 := by
  rw [idcD_eq B (idcD B c), idcD_eq B c, map_add, map_add, idcH_idcH, idcU_idcU, zero_add,
    add_zero]
  exact idcH_idcU_add B c

theorem idcD_grade (B : Finset V) (n : ℤ) (c : Finset V → Finset V → ℤ) (hc : c ∈ gradeT V (n + 1)) :
    idcD B c ∈ gradeT V n := by
  rw [mem_gradeT] at hc ⊢
  intro σ ρ hρ
  rw [idcD_apply, idcH_apply, gbd_apply, idcU_apply]
  have hcard : ∀ v, v ∉ ρ → ((insert v ρ).card : ℤ) ≠ n + 1 := by
    intro v hv
    rw [Finset.card_insert_of_notMem hv]
    push_cast
    omega
  have h1 : (∑ v ∈ ρᶜ, sign (insert v ρ) v * c σ (insert v ρ)) = 0 :=
    Finset.sum_eq_zero fun v hv => by rw [hc _ _ (hcard v (Finset.mem_compl.1 hv)), mul_zero]
  have h2 : (∑ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * c (σ.erase v) (insert v ρ)) = 0 :=
    Finset.sum_eq_zero fun v hv => by rw [hc _ _ (hcard v (Finset.mem_sdiff.1 hv).2), mul_zero]
  rw [h1, h2, add_zero]

theorem idcD_cells (Δ : Finset (Finset V)) (B : Finset V) (hΔ : IsComplex Δ)
    (c : Finset V → Finset V → ℤ) (hc : c ∈ cellsT Δ B) : idcD B c ∈ cellsT Δ B := by
  rw [mem_cellsT] at hc ⊢
  intro σ ρ hcell
  rw [idcD_apply, idcH_apply, gbd_apply, idcU_apply]
  have h1 : (∑ v ∈ ρᶜ, sign (insert v ρ) v * c σ (insert v ρ)) = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    have hn : ¬ (σ ⊆ B ∧ Disjoint σ (insert v ρ) ∧ σ ∪ insert v ρ ∈ Δ) := by
      rintro ⟨hσB, hdisj, hmem⟩
      apply hcell
      refine ⟨hσB, Finset.disjoint_of_subset_right (Finset.subset_insert v ρ) hdisj, ?_⟩
      exact hΔ.2 _ hmem _ (Finset.union_subset_union (Finset.Subset.refl σ) (Finset.subset_insert v ρ))
    rw [hc σ (insert v ρ) hn, mul_zero]
  have h2 : (∑ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * c (σ.erase v) (insert v ρ)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨hvσB, hvρ⟩ := Finset.mem_sdiff.1 hv
    obtain ⟨hvσ, hvB⟩ := Finset.mem_inter.1 hvσB
    have hn : ¬ (σ.erase v ⊆ B ∧ Disjoint (σ.erase v) (insert v ρ) ∧ σ.erase v ∪ insert v ρ ∈ Δ) := by
      rintro ⟨hσB, hdisj, hmem⟩
      apply hcell
      refine ⟨?_, ?_, ?_⟩
      · rw [← Finset.insert_erase hvσ]
        exact Finset.insert_subset hvB hσB
      · rw [← Finset.insert_erase hvσ, Finset.disjoint_insert_left]
        exact ⟨hvρ, Finset.disjoint_of_subset_right (Finset.subset_insert v ρ) hdisj⟩
      · have hu : σ ∪ ρ = σ.erase v ∪ insert v ρ := by
          rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase hvσ]
        rw [hu]
        exact hmem
    rw [hc (σ.erase v) (insert v ρ) hn, mul_zero]
  rw [h1, h2, add_zero]

omit [Fintype V] in
theorem slant_of_ne (ζ : Finset V → ℤ) {σ σ' : Finset V} (ρ : Finset V) (h : σ' ≠ σ) :
    slant ζ σ σ' ρ = 0 := by
  rw [slant_apply, ite_eq_right]
  exact fun hh => h hh.1

omit [Fintype V] in
theorem slant_of_not_disjoint (ζ : Finset V → ℤ) (σ σ' ρ : Finset V) (h : ¬ Disjoint σ ρ) :
    slant ζ σ σ' ρ = 0 := by
  rw [slant_apply, ite_eq_right]
  exact fun hh => h hh.2

omit [Fintype V] in
theorem slant_self (ζ : Finset V → ℤ) (σ ρ : Finset V) (h : Disjoint σ ρ) :
    slant ζ σ σ ρ = theta σ ρ * ζ (σ ∪ ρ) := by
  rw [slant_apply, ite_eq_left]
  exact ⟨rfl, h⟩

/-- EXACT: `(idcH (slant ζ σ)) σ ρ = theta σ ρ · (-1)^|σ| · (gbd ζ) (σ ∪ ρ)` for `σ ∩ ρ = ∅`. -/
theorem idcH_slant (ζ : Finset V → ℤ) (σ ρ : Finset V) (hd : Disjoint σ ρ) :
    idcH (slant ζ σ) σ ρ = theta σ ρ * (-1) ^ σ.card * gbd ζ (σ ∪ ρ) := by
  rw [idcH_apply, gbd_apply, gbd_apply, Finset.mul_sum]
  have hsub : (σ ∪ ρ)ᶜ ⊆ ρᶜ := Finset.compl_subset_compl.2 Finset.subset_union_right
  have hz : ∀ v ∈ ρᶜ, v ∉ (σ ∪ ρ)ᶜ → sign (insert v ρ) v * slant ζ σ σ (insert v ρ) = 0 := by
    intro v hv hv'
    have hvσ : v ∈ σ := by
      by_contra h
      exact hv' (Finset.mem_compl.2 (fun hu => (Finset.mem_union.1 hu).elim h (Finset.mem_compl.1 hv)))
    have hnd : ¬ Disjoint σ (insert v ρ) := fun h =>
      Finset.disjoint_left.1 h hvσ (Finset.mem_insert_self v ρ)
    rw [slant_of_not_disjoint ζ σ σ _ hnd, mul_zero]
  rw [← Finset.sum_subset hsub hz]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : v ∉ σ ∪ ρ := Finset.mem_compl.1 hv
  have hvσ : v ∉ σ := fun h => hv' (Finset.mem_union_left ρ h)
  have hvρ : v ∉ ρ := fun h => hv' (Finset.mem_union_right σ h)
  rw [slant_self ζ σ _ (Finset.disjoint_insert_right.2 ⟨hvσ, hd⟩), Finset.union_insert]
  have h := sign_theta_right σ ρ v hvσ hvρ hd
  linear_combination ζ (insert v (σ ∪ ρ)) * h

theorem slant_cycle (ζ : Finset V → ℤ) (σ : Finset V) (hζ : gbd ζ = 0) : idcH (slant ζ σ) = 0 := by
  funext σ' ρ
  rw [Pi.zero_apply, Pi.zero_apply]
  by_cases hσ : σ' = σ
  · rw [hσ]
    by_cases hd : Disjoint σ ρ
    · rw [idcH_slant ζ σ ρ hd, hζ, Pi.zero_apply, mul_zero]
    · rw [idcH_apply, gbd_apply]
      apply Finset.sum_eq_zero
      intro v _
      have hnd : ¬ Disjoint σ (insert v ρ) := fun h =>
        hd (Finset.disjoint_of_subset_right (Finset.subset_insert v ρ) h)
      rw [slant_of_not_disjoint ζ σ σ _ hnd, mul_zero]
  · rw [idcH_apply, gbd_apply]
    apply Finset.sum_eq_zero
    intro v _
    rw [slant_of_ne ζ _ hσ, mul_zero]

omit [Fintype V] in
theorem slant_u (B : Finset V) (ζ : Finset V → ℤ) (σ : Finset V) :
    idcU B (slant ζ σ) =
      ∑ v ∈ B \ σ, ((-1 : ℤ) ^ (σ.filter (fun x => v < x)).card) • slant ζ (insert v σ) := by
  funext σ' ρ'
  rw [idcU_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, slant_apply, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_congr
  · ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨⟨⟨hvσ', hvB⟩, hvρ'⟩, he, hd⟩
      have hvσ : v ∉ σ := by
        rw [← he]
        exact Finset.notMem_erase v σ'
      rw [Finset.disjoint_insert_right] at hd
      refine ⟨⟨hvB, hvσ⟩, ?_, ?_⟩
      · rw [← he, Finset.insert_erase hvσ']
      · rw [Finset.disjoint_insert_left]
        exact ⟨hvρ', hd.2⟩
    · rintro ⟨⟨hvB, hvσ⟩, he, hd⟩
      rw [Finset.disjoint_insert_left] at hd
      refine ⟨⟨⟨?_, hvB⟩, hd.1⟩, ?_, ?_⟩
      · rw [he]
        exact Finset.mem_insert_self v σ
      · rw [he, Finset.erase_insert hvσ]
      · rw [Finset.disjoint_insert_right]
        exact ⟨hvσ, hd.2⟩
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_sdiff] at hv
    obtain ⟨⟨_, hvσ⟩, _, hd⟩ := hv
    have hvρ' : v ∉ ρ' := (Finset.disjoint_insert_left.1 hd).1
    rw [Finset.union_insert, Finset.insert_union, sign_insert_self, theta_insert_right σ ρ' v hvρ',
      theta_insert_left σ ρ' v hvσ]
    ring

theorem chainFacts : ChainFacts V :=
  ⟨gbd_gbd, gbd_grade, fun K hK c hc => gbd_supp K hK c hc, fun K hK c => gcobd_gcobd K hK c,
    gcobd_grade, gcobd_supp, idcD_idcD, idcD_grade, fun Δ B hΔ c hc => idcD_cells Δ B hΔ c hc,
    slant_cycle, slant_u⟩

end F1.Chain
