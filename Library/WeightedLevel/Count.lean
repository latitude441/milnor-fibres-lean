/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Exist

@[expose] public section

/-!
# The dimension of `ℂ[z] / (∂_i g - u_i)` does not depend on `u`

`syz`: each relation `∑ h_i θ_i = 0` of a regular sequence is a combination of the relations `θ_j e_i - θ_i e_j`.
`fin_eq`: for a weighted homogeneous regular sequence `θ_i` of positive degrees `e_i`, `dim ℂ[z]/(θ_i - u_i) = dim ℂ[z]/(θ_i)`.

HAND PROOF. Choose monomials whose classes are a basis of `ℂ[z]/(θ)`; let `V` be their span. By induction on the weight, `V + (θ - u)` contains all polynomials. Let
`v = ∑ h_i (θ_i - u_i)` be in `V`. The part of the highest weight `M` of the sum `∑ h_i θ_i` is in `V ∩ (θ) = 0`. So the parts of highest weight of the `h_i` are a relation, and by
`syz` the `h_i` can be changed, without a change of the sum, such that the weight bound `M` decreases. After finitely many steps all `h_i` are 0, so `v = 0`.
-/

noncomputable section
open MvPolynomial

namespace WLevel

theorem syz {A : Type} [CommRing A] (θ : ℕ → A) (k : ℕ) (hr : ∀ j < k, ∀ x, x * θ j ∈ Ideal.span (θ '' Set.Iio j) → x ∈ Ideal.span (θ '' Set.Iio j)) :
    ∀ h : ℕ → A, ∑ i ∈ Finset.range k, h i * θ i = 0 → ∃ s : ℕ → ℕ → A, (∀ i j, s i j = -s j i) ∧ (∀ i, s i i = 0) ∧ ∀ i < k, h i = ∑ j ∈ Finset.range k, s i j * θ j := by
  have hsp : ∀ k x, x ∈ Ideal.span (θ '' Set.Iio k) → ∃ c : ℕ → A, x = ∑ i ∈ Finset.range k, c i * θ i := fun k x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨fun j => if j = i then 1 else 0, by rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_range.2 hi) h)]; simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, rfl⟩ := hx; obtain ⟨c', rfl⟩ := hy
      exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
      obtain ⟨c, rfl⟩ := hx
      exact ⟨fun i => a * c i, by simp [Finset.mul_sum, mul_assoc]⟩
  induction k with
  | zero => exact fun h _ => ⟨0, by simp, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro h hh
    rw [Finset.sum_range_succ] at hh
    have h1 : h k ∈ Ideal.span (θ '' Set.Iio k) := hr k (Nat.lt_succ_self k) _ (by
      rw [show h k * θ k = -∑ i ∈ Finset.range k, h i * θ i by linear_combination hh]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)))
    obtain ⟨c, hc⟩ := hsp k _ h1
    obtain ⟨s, s1, s0, s2⟩ := ih (fun j hj => hr j (Nat.lt_succ_of_lt hj)) (fun i => h i + c i * θ k) (by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← hh, hc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring)
    refine ⟨fun i j => if i = k then (if j = k then 0 else c j) else if j = k then -c i else s i j, fun i j => ?_, fun i => ?_, fun i hi => ?_⟩
    · by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2, s1 i j]
    · by_cases h1 : i = k <;> simp [h1, s0]
    · rw [Finset.sum_range_succ]
      by_cases h1 : i = k
      · subst h1
        simp only [ite_true, zero_mul, add_zero]
        rw [hc]
        exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.mem_range.1 hj).ne]
      · have h2 : i < k := by omega
        have h3 := s2 i h2
        simp only [ite_true]
        rw [ite_eq_right h1]
        rw [Finset.sum_congr rfl fun j hj => show (if i = k then (if j = k then 0 else c j) else if j = k then -c i else s i j) * θ j = s i j * θ j by
          rw [ite_eq_right h1, ite_eq_right (Finset.mem_range.1 hj).ne], ← h3]
        ring

variable {n : ℕ} {a : Fin n → ℕ}

local notation "P" n => MvPolynomial (Fin n) ℂ

/-- a change by skew coefficients does not change the sum -/
theorem skew_sum {A : Type} [CommRing A] {ι : Type} [Fintype ι] (s : ι → ι → A) (q : ι → A) (h1 : ∀ i j, s i j = -s j i) (h0 : ∀ i, s i i = 0) :
    ∑ i, (∑ j, s i j * q j) * q i = 0 := by
  classical
  simp only [Finset.sum_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.2, x.1)) (fun x _ => ?_) (fun x _ hx h => hx ?_) (fun _ _ => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ => rfl)
  · dsimp only; rw [h1 x.1 x.2]; ring
  · have h3 : x.2 = x.1 := congrArg Prod.fst h
    rw [h3, h0]; ring

/-- the step that lowers the weight bound -/
theorem low {θ : Fin n → P n} {e : Fin n → ℕ} (he : ∀ i, 0 < e i) (hθ : ∀ i, (θ i).IsWeightedHomogeneous a (e i)) (u : Fin n → ℂ)
    (hs : ∀ h : Fin n → P n, ∑ i, h i * θ i = 0 → ∃ s : Fin n → Fin n → P n, (∀ i j, s i j = -s j i) ∧ (∀ i, s i i = 0) ∧ ∀ i, h i = ∑ j, s i j * θ j)
    (V : Submodule ℂ (P n)) (hV : ∀ v ∈ V, ∀ m, weightedHomogeneousComponent a m v ∈ V) (hVI : ∀ v ∈ V, v ∈ Ideal.span (Set.range θ) → v = 0) :
    ∀ (M : ℕ) (h : Fin n → P n), (∀ i j, M < j + e i → weightedHomogeneousComponent a j (h i) = 0) → ∑ i, h i * (θ i - C (u i)) ∈ V → ∑ i, h i * (θ i - C (u i)) = 0 := by
  have ext0 : ∀ p : P n, (∀ j, weightedHomogeneousComponent a j p = 0) → p = 0 := fun p hp => by
    rw [← sum_weightedHomogeneousComponent (w := a) p]; simp [hp]
  intro M
  induction M with
  | zero =>
    intro h hh _
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ext0 (h i) fun j => hh i j (by have := he i; omega), zero_mul]
  | succ M ih =>
    intro h hh hv
    let t : Fin n → P n := fun i => if e i ≤ M + 1 then weightedHomogeneousComponent a (M + 1 - e i) (h i) else 0
    have ht : weightedHomogeneousComponent a (M + 1) (∑ i, h i * (θ i - C (u i))) = ∑ i, t i * θ i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, map_sub, (hθ i).weightedHomogeneousComponent_mul_right, mul_comm (h i) (C (u i)), weightedHomogeneousComponent_C_mul, hh i (M + 1) (by have := he i; omega), mul_zero, sub_zero]
      simp only [t]; split_ifs <;> simp
    have h0 : ∑ i, t i * θ i = 0 := hVI _ (ht ▸ hV _ hv _) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s, s1, s0, s2⟩ := hs t h0
    let s' : Fin n → Fin n → P n := fun i j => if e i + e j ≤ M + 1 then weightedHomogeneousComponent a (M + 1 - (e i + e j)) (s i j) else 0
    have s1' : ∀ i j, s' i j = -s' j i := fun i j => by
      simp only [s']; rw [add_comm (e j) (e i), s1 i j, map_neg]; split_ifs <;> simp
    have s0' : ∀ i, s' i i = 0 := fun i => by simp only [s']; rw [s0]; simp
    have hsum : ∑ i, (h i - ∑ j, s' i j * (θ j - C (u j))) * (θ i - C (u i)) = ∑ i, h i * (θ i - C (u i)) := by
      simp only [sub_mul (h _) (Finset.sum _ _), Finset.sum_sub_distrib]
      rw [skew_sum s' (fun i => θ i - C (u i)) s1' s0', sub_zero]
    rw [← hsum]
    refine ih _ (fun i j hij => ?_) (by rw [hsum]; exact hv)
    have c1 : ∀ j', weightedHomogeneousComponent a j (s' i j' * (θ j' - C (u j'))) = if j + e i = M + 1 then weightedHomogeneousComponent a j (s i j' * θ j') else 0 := fun j' => by
      have := he j'
      rw [mul_sub, map_sub, (hθ j').weightedHomogeneousComponent_mul_right, (hθ j').weightedHomogeneousComponent_mul_right, mul_comm _ (C (u j')), weightedHomogeneousComponent_C_mul]
      have c2 : ∀ r, weightedHomogeneousComponent a r (s' i j') = if r + (e i + e j') = M + 1 then weightedHomogeneousComponent a r (s i j') else 0 := fun r => by
        simp only [s']
        by_cases q1 : e i + e j' ≤ M + 1
        · rw [ite_eq_left q1, weightedHomogeneousComponent_of_mem (weightedHomogeneousComponent_mem a (s i j') _)]
          by_cases q2 : r + (e i + e j') = M + 1
          · rw [ite_eq_left q2, ite_eq_left (by omega), show M + 1 - (e i + e j') = r by omega]
          · rw [ite_eq_right q2, ite_eq_right (by omega)]
        · rw [ite_eq_right q1, map_zero, ite_eq_right (by omega)]
      rw [c2, c2, ite_eq_right (show ¬ j + (e i + e j') = M + 1 by omega), mul_zero, sub_zero]
      by_cases q3 : e j' ≤ j
      · rw [ite_eq_left q3, ite_eq_left q3]
        by_cases q4 : j + e i = M + 1
        · rw [ite_eq_left q4, ite_eq_left (by omega)]
        · rw [ite_eq_right q4, ite_eq_right (by omega), zero_mul]
      · rw [ite_eq_right q3, ite_eq_right q3]; simp
    rw [map_sub, map_sum, Finset.sum_congr rfl fun j' _ => c1 j']
    by_cases q : j + e i = M + 1
    · simp only [ite_eq_left q]
      rw [← map_sum, ← s2 i]
      simp only [t]
      rw [ite_eq_left (show e i ≤ M + 1 by omega), show M + 1 - e i = j by omega, weightedHomogeneousComponent_eq_self (weightedHomogeneousComponent_isWeightedHomogeneous _ _), sub_self]
    · simp only [ite_eq_right q]
      rw [hh i j (by omega)]; simp

/-- the monomials of a basis generate modulo the shifted ideal -/
theorem gen {θ : Fin n → P n} {e : Fin n → ℕ} (he : ∀ i, 0 < e i) (hθ : ∀ i, (θ i).IsWeightedHomogeneous a (e i)) (u : Fin n → ℂ)
    (V : Submodule ℂ (P n)) (hV : ∀ v ∈ V, ∀ m, weightedHomogeneousComponent a m v ∈ V) (hVI : ∀ f, ∃ v ∈ V, f - v ∈ Ideal.span (Set.range θ)) :
    ∀ (m : ℕ) (f : P n), f.IsWeightedHomogeneous a m → ∃ v ∈ V, f - v ∈ Ideal.span (Set.range fun i => θ i - C (u i)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro f hf
    obtain ⟨v, hv, hi⟩ := hVI f
    obtain ⟨h, hh⟩ := Ideal.mem_span_range_iff_exists_fun.1 hi
    let t : Fin n → P n := fun i => if e i ≤ m then weightedHomogeneousComponent a (m - e i) (h i) else 0
    have h1 : f - weightedHomogeneousComponent a m v = ∑ i, t i * θ i := by
      have h5 : f - weightedHomogeneousComponent a m v = weightedHomogeneousComponent a m (f - v) := by rw [map_sub, weightedHomogeneousComponent_eq_self hf]
      rw [h5, ← hh, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hθ i).weightedHomogeneousComponent_mul_right]
      simp only [t]; split_ifs <;> simp
    have h2 : ∀ i, ∃ v ∈ V, C (u i) * t i - v ∈ Ideal.span (Set.range fun i => θ i - C (u i)) := fun i => by
      by_cases q : e i ≤ m
      · refine ih (m - e i) (by have := he i; omega) _ ?_
        have : t i = weightedHomogeneousComponent a (m - e i) (h i) := by simp only [t]; rw [ite_eq_left q]
        rw [this, ← weightedHomogeneousComponent_C_mul]
        exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
      · refine ⟨0, V.zero_mem, ?_⟩
        have : t i = 0 := by simp only [t]; rw [ite_eq_right q]
        rw [this, mul_zero, sub_zero]; exact Ideal.zero_mem _
    choose w w1 w2 using h2
    refine ⟨weightedHomogeneousComponent a m v + ∑ i, w i, V.add_mem (hV v hv m) (V.sum_mem fun i _ => w1 i), ?_⟩
    have h3 : f - (weightedHomogeneousComponent a m v + ∑ i, w i) = ∑ i, t i * (θ i - C (u i)) + ∑ i, (C (u i) * t i - w i) := by
      rw [← sub_sub, h1, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3]
    exact Ideal.add_mem _ (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)) (Ideal.sum_mem _ fun i _ => w2 i)

theorem fin_eq {θ : Fin n → P n} {e : Fin n → ℕ} (he : ∀ i, 0 < e i) (hθ : ∀ i, (θ i).IsWeightedHomogeneous a (e i)) (u : Fin n → ℂ)
    (hs : ∀ h : Fin n → P n, ∑ i, h i * θ i = 0 → ∃ s : Fin n → Fin n → P n, (∀ i j, s i j = -s j i) ∧ (∀ i, s i i = 0) ∧ ∀ i, h i = ∑ j, s i j * θ j)
    [hf : Module.Finite ℂ ((P n) ⧸ Ideal.span (Set.range θ))] :
    Module.Finite ℂ ((P n) ⧸ Ideal.span (Set.range fun i => θ i - C (u i))) ∧
      Module.finrank ℂ ((P n) ⧸ Ideal.span (Set.range fun i => θ i - C (u i))) = Module.finrank ℂ ((P n) ⧸ Ideal.span (Set.range θ)) := by
  classical
  let I := Ideal.span (Set.range θ)
  let J := Ideal.span (Set.range fun i => θ i - C (u i))
  let πI : (P n) →ₗ[ℂ] (P n) ⧸ I := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  let πJ : (P n) →ₗ[ℂ] (P n) ⧸ J := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
  have kI : ∀ x, πI x = 0 ↔ x ∈ I := fun x => Ideal.Quotient.eq_zero_iff_mem
  have kJ : ∀ x, πJ x = 0 ↔ x ∈ J := fun x => Ideal.Quotient.eq_zero_iff_mem
  let b : (Fin n →₀ ℕ) → P n := fun m => monomial m 1
  have bspan : ∀ f : P n, f ∈ Submodule.span ℂ (Set.range b) := fun f => by
    have := (MvPolynomial.basisMonomials (Fin n) ℂ).mem_span f
    rwa [show (⇑(MvPolynomial.basisMonomials (Fin n) ℂ) : _ → P n) = b from funext fun m => by simp [b]] at this
  obtain ⟨T, -, -, T2, T3⟩ := exists_linearIndepOn_extension (K := ℂ) (v := fun m => πI (b m)) (linearIndepOn_empty ℂ _) (Set.empty_subset Set.univ)
  let b' : T → P n := fun m => b m.1
  let V := Submodule.span ℂ (Set.range b')
  have lI : LinearIndependent ℂ (πI ∘ b') := T3
  have hV : ∀ v ∈ V, ∀ m, weightedHomogeneousComponent a m v ∈ V := fun v hv m => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      have h1 : b' t ∈ weightedHomogeneousSubmodule ℂ a (Finsupp.weight a t.1) := isWeightedHomogeneous_monomial a t.1 1 rfl
      rw [weightedHomogeneousComponent_of_mem h1]
      split_ifs
      · exact Submodule.subset_span ⟨t, rfl⟩
      · exact V.zero_mem
    | zero => rw [map_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact V.smul_mem c hx
  have hV0 : ∀ v ∈ V, v ∈ I → v = 0 := fun v hv hi => by
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
    have h1 : Finsupp.linearCombination ℂ (πI ∘ b') c = 0 := by
      rw [← Finsupp.apply_linearCombination]; exact (kI _).2 hi
    rw [linearIndependent_iff.1 lI c h1]; simp
  have hV1 : ∀ f, ∃ v ∈ V, f - v ∈ I := fun f => by
    have h1 : πI f ∈ Submodule.map πI V := by
      have h2 := bspan f
      induction h2 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        have h3 := T2 ⟨m, Set.mem_univ _, rfl⟩
        refine Submodule.span_le.2 ?_ h3
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨b t, Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    obtain ⟨v, hv, h2⟩ := h1
    exact ⟨v, hv, (kI _).1 (by rw [map_sub, h2, sub_self])⟩
  have hJ1 : ∀ f, πJ f ∈ Submodule.map πJ V := fun f => by
    have h2 := bspan f
    induction h2 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨v, hv, h3⟩ := gen he hθ u V hV hV1 _ (b m) (isWeightedHomogeneous_monomial a m 1 rfl)
      exact ⟨v, hv, (sub_eq_zero.1 (by rw [← map_sub]; exact (kJ _).2 h3)).symm⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have hJ0 : ∀ v ∈ V, v ∈ J → v = 0 := fun v hv hi => by
    obtain ⟨h, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hi
    have key := low he hθ u hs V hV hV0 (∑ i : Fin n, (weightedTotalDegree a (h i) + e i)) h
    refine key (fun i j hij => ?_) hv
    apply weightedHomogeneousComponent_eq_zero'
    intro m hm
    have hle := le_weightedTotalDegree a hm
    have := Finset.single_le_sum (f := fun i : Fin n => weightedTotalDegree a (h i) + e i) (s := Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have lb : LinearIndependent ℂ b' := LinearIndependent.of_comp πI lI
  have lJ : LinearIndependent ℂ (πJ ∘ b') := by
    rw [linearIndependent_iff]
    intro c hc
    have e5 := Finsupp.apply_linearCombination ℂ πJ b' c
    rw [← e5] at hc
    have h1 : Finsupp.linearCombination ℂ b' c ∈ V := (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨c, rfl⟩
    have h2 : πJ (Finsupp.linearCombination ℂ b' c) = 0 := hc
    exact linearIndependent_iff.1 lb c (hJ0 _ h1 ((kJ _).1 h2))
  have sp : ∀ (Q : Type) [AddCommGroup Q] [Module ℂ Q] (π : (P n) →ₗ[ℂ] Q), Submodule.map π V = Submodule.span ℂ (Set.range (π ∘ b')) := fun Q _ _ π => by
    show Submodule.map π (Submodule.span ℂ (Set.range b')) = _
    rw [Submodule.map_span, ← Set.range_comp]
  let BI := Module.Basis.mk lI (by
    rintro x -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨v, hv, h2⟩ := hV1 f
    rw [← sp]
    exact ⟨v, hv, (sub_eq_zero.1 (show πI f - πI v = 0 by rw [← map_sub]; exact (kI _).2 h2)).symm⟩)
  let BJ := Module.Basis.mk lJ (by
    rintro x -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← sp]
    exact hJ1 f)
  have hT : Finite T := Module.Finite.finite_basis BI
  exact ⟨Module.Finite.of_basis BJ, by rw [Module.finrank_eq_nat_card_basis BJ, Module.finrank_eq_nat_card_basis BI]⟩

end WLevel
end
end
