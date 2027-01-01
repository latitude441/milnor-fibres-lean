/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ReflCommOfOrth
public import Library.MilnorTools.GoodFormRestrictS
public import Library.MilnorTools.RightForm

@[expose] public section

/-!
# Type `D_n`: the invariant form with positive real part from a cone of points with real periods

HAND PROOF. `ev_k` are the unit vectors of `ℝⁿ`, `n ≥ 4`, and the simple roots are `ev_i - ev_(i+1)` for `i < n` and `ev_(n-1) + ev_n`.
(1) The order of a Coxeter element is `2n - 2`. The first `n - 1` simple reflections exchange two neighbouring unit vectors; the last one sends `ev_(n-1)` to `-ev_n` and `ev_n` to `-ev_(n-1)` (`refl_ev_lt`, `refl_ev_last`). By an induction on the
length of the final part of the word (`suffix_action`), the product `s_1 ⋯ s_n` sends `ev_1 → ev_2 → ⋯ → ev_(n-1) → -ev_1` and `ev_n → -ev_n` (`cox_ev`). So its power `n - 1` is `-1` on the first `n - 1` unit vectors, the power `2n - 2` is `1`,
and no smaller positive power fixes `ev_1` (`cox_order`). The order does not depend on the order of the factors (`cox_order_indep`, `order_D`).
(2) Each simple reflection acts on `ℂⁿ` as a permutation of the coordinates with signs `± 1` (`refl_sact`). So a function that is invariant under all signed permutations is invariant under the reflection group; this goes over from the
generators to the group by an induction (`inv_of_sact`).
(3) `posodd_of_periods`. The hypothesis `RealPeriods` gives a number `e ≠ 0` and a closed cone `S` that contains the real locus, such that all periods are real at the points `x ≠ 0` of `S`. The theorem `core` gives a homogeneous form `g` of
degree `m(2n - 2) + 2` that is invariant under the signed permutations and has `Re g > 0` on `S ∖ {0}`. By (1) and (2) `z ↦ g(z)` is the required form for the standard root system, and `goodForm_transferS` carries it to each root system with
the same Gram matrix.

FIDELITY. This is a support file. It states no printed result. The hypothesis on the periods stays in the statement of `posodd_of_periods`.
-/

open scoped InnerProductSpace

open FOLDU THMRED REDS

namespace DNPOS

variable (n : ℕ) [hn : Fact (4 ≤ n)]

theorem refl_ev_lt {i : Fin n} (h : i.val + 1 < n) (k : Fin n) : refl (dv n i) (ev n k) =
    if k = i then ev n ⟨i.val + 1, h⟩ else if k = ⟨i.val + 1, h⟩ then ev n i else ev n k := by
  rw [refl_dv, dv_lt n h, inner_sub_left, inner_ev, inner_ev, ev_apply, ev_apply]
  by_cases h1 : k = i
  · subst h1
    have : (⟨k.val + 1, h⟩ : Fin n) ≠ k := by intro h0; have := congrArg Fin.val h0; simp at this
    simp [this]
  · by_cases h2 : k = ⟨i.val + 1, h⟩
    · subst h2
      have : i ≠ (⟨i.val + 1, h⟩ : Fin n) := by intro h0; have := congrArg Fin.val h0; simp at this
      simp [this, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem refl_ev_last {i : Fin n} (h : ¬ i.val + 1 < n) (k : Fin n) : refl (dv n i) (ev n k) =
    if k = ix n 2 (by omega) then -ev n (ix n 1 le_rfl) else if k = ix n 1 le_rfl then -ev n (ix n 2 (by omega)) else ev n k := by
  have h3 : ix n 2 (by omega) ≠ ix n 1 le_rfl := by
    have := hn.out; intro h0; have := congrArg Fin.val h0; simp only [ix] at this; omega
  rw [refl_dv, dv_last n h, inner_add_left, inner_ev, inner_ev, ev_apply, ev_apply]
  by_cases h1 : k = ix n 2 (by omega)
  · subst h1; simp [h3.symm]
  · by_cases h2 : k = ix n 1 le_rfl
    · subst h2; simp [h3, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- The Coxeter element `s_1 s_2 ⋯ s_n`. -/
noncomputable def cox : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := coxElt (dv n) (List.finRange n)

theorem cox_cons_apply (i : Fin n) (l : List (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : coxElt (dv n) (i :: l) x = refl (dv n i) (coxElt (dv n) l x) := by
  rw [coxElt_cons]; rfl

theorem cox_nil_apply (x : EuclideanSpace ℝ (Fin n)) : coxElt (dv n) [] x = x := rfl

set_option maxHeartbeats 1600000 in
theorem suffix_action (d : ℕ) : ∀ j, ∀ hj : j + 2 + d = n, ∀ k : Fin n, coxElt (dv n) ((List.finRange n).drop j) (ev n k) =
    if k.val < j then ev n k else if h : k.val + 2 < n then ev n ⟨k.val + 1, by omega⟩ else if k.val + 2 = n then -ev n ⟨j, by omega⟩ else -ev n k := by
  have hn := hn.out
  have hd : ∀ j (hj : j < n), (List.finRange n).drop j = ⟨j, hj⟩ :: (List.finRange n).drop (j + 1) := by
    intro j hj
    rw [List.drop_eq_getElem_cons (by simpa using hj)]; simp
  induction d with
  | zero =>
    intro j hj k
    have hk := k.2
    have h9 : (List.finRange n).drop (j + 1 + 1) = [] := List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega)
    rw [hd j (by omega), hd (j + 1) (by omega), h9, cox_cons_apply, cox_cons_apply, cox_nil_apply, refl_ev_last n (by simp only; omega)]
    by_cases h1 : k.val + 2 = n
    · have h2 : k = ix n 2 (by omega) := by ext; simp only [ix]; omega
      have h3 : ¬ k.val < j := by omega
      have h4 : ¬ k.val + 2 < n := by omega
      have h5 : ix n 1 le_rfl ≠ (⟨j, by omega⟩ : Fin n) := by intro h0; have := congrArg Fin.val h0; simp only [ix] at this; omega
      have h6 : ix n 1 le_rfl = (⟨j + 1, by omega⟩ : Fin n) := by ext; simp only [ix]; omega
      rw [ite_eq_left h2, ite_eq_right h3, dite_eq_right h4, ite_eq_left h1, map_neg, refl_ev_lt n (by simp only; omega), ite_eq_right h5, ite_eq_left h6]
    · have h2 : k ≠ ix n 2 (by omega) := by intro h0; have := congrArg Fin.val h0; simp only [ix] at this; omega
      by_cases h3 : k.val + 1 = n
      · have h4 : k = ix n 1 le_rfl := by ext; simp only [ix]; omega
        have h5 : ¬ k.val < j := by omega
        have h6 : ¬ k.val + 2 < n := by omega
        rw [ite_eq_right h2, ite_eq_left h4, ite_eq_right h5, dite_eq_right h6, ite_eq_right h1, map_neg, refl_ev_lt n (by simp only; omega)]
        have h7 : ix n 2 (by omega) = (⟨j, by omega⟩ : Fin n) := by ext; simp only [ix]; omega
        rw [ite_eq_left h7]
        congr 2; ext; simp only; omega
      · have h4 : k ≠ ix n 1 le_rfl := by intro h0; have := congrArg Fin.val h0; simp only [ix] at this; omega
        rw [ite_eq_right h2, ite_eq_right h4, refl_ev_lt n (by simp only; omega)]
        have h5 : k ≠ ⟨j, by omega⟩ := by intro h0; have := congrArg Fin.val h0; simp only at this; omega
        have h6 : k ≠ ⟨j + 1, by omega⟩ := by intro h0; have := congrArg Fin.val h0; simp only at this; omega
        rw [ite_eq_right h5, ite_eq_right h6, ite_eq_left (by omega)]
  | succ d ih =>
    intro j hj k
    have hk := k.2
    rw [hd j (by omega), cox_cons_apply, ih (j + 1) (by omega) k]
    have hne : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a ≠ b → (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun a b ha hb h h0 => h (congrArg Fin.val h0)
    by_cases h1 : k.val < j
    · rw [ite_eq_left (by omega), ite_eq_left h1, refl_ev_lt n (by simp only; omega), ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega),
        ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k.val = j
      · have h3 : k = ⟨j, by omega⟩ := by ext; exact h2
        rw [ite_eq_left (by omega), refl_ev_lt n (by simp only; omega), ite_eq_left h3, dite_eq_left (by omega)]
        congr 1; ext; simp only [h2]
      · rw [ite_eq_right (by omega)]
        by_cases h3 : k.val + 2 < n
        · rw [dite_eq_left h3, dite_eq_left h3, refl_ev_lt n (by simp only; omega), ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega), ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega)]
        · rw [dite_eq_right h3, dite_eq_right h3]
          by_cases h4 : k.val + 2 = n
          · rw [ite_eq_left h4, ite_eq_left h4, map_neg, refl_ev_lt n (by simp only; omega), ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega), ite_eq_left rfl]
          · rw [ite_eq_right h4, ite_eq_right h4, map_neg, refl_ev_lt n (by simp only; omega), ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega),
              ite_eq_right (fun h0 => by have := congrArg Fin.val h0; simp only at this; omega)]

theorem cox_ev (k : Fin n) : cox n (ev n k) = if h : k.val + 2 < n then ev n ⟨k.val + 1, by omega⟩ else
    if k.val + 2 = n then -ev n ⟨0, by have := hn.out; omega⟩ else -ev n k := by
  have h0 := hn.out
  have := suffix_action n (n - 2) 0 (by omega) k
  rw [List.drop_zero, ite_eq_right (by omega)] at this
  exact this

theorem ev_ext {g h : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} (H : ∀ k, g (ev n k) = h (ev n k)) : g = h := by
  ext1 x
  have h3 : x = ∑ k, x k • ev n k := by ext j; simp [ev_apply]
  rw [h3, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, map_smul, H]

theorem cox_pow (k : ℕ) (hk : k + 1 < n) : (cox n ^ k) (ev n ⟨0, by omega⟩) = ev n ⟨k, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    show cox n ((cox n ^ k) _) = _
    rw [ih (by omega), cox_ev, dite_eq_left (by simp only; omega)]

theorem cox_pow_N : (cox n ^ (n - 1)) (ev n ⟨0, by have := hn.out; omega⟩) = -ev n ⟨0, by have := hn.out; omega⟩ := by
  have h0 := hn.out
  obtain ⟨j, hj⟩ : ∃ j, n - 1 = j + 1 := ⟨n - 2, by omega⟩
  rw [hj, pow_succ']
  show cox n ((cox n ^ j) _) = _
  rw [cox_pow n j (by omega), cox_ev, dite_eq_right (by simp only; omega), ite_eq_left (by simp only; omega)]

theorem cox_order : orderOf (cox n) = 2 * n - 2 := by
  have h0 := hn.out
  have hne : ∀ (a b : ℕ) (ha : a < n) (hb : b < n), a ≠ b → (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun a b ha hb h h0 => h (congrArg Fin.val h0)
  have hN : ∀ k : Fin n, k.val + 1 < n → (cox n ^ (n - 1)) (ev n k) = -ev n k := by
    intro k hk
    have h1 : ev n k = (cox n ^ k.val) (ev n ⟨0, by omega⟩) := (cox_pow n k.val hk).symm
    rw [h1]
    calc (cox n ^ (n - 1)) ((cox n ^ k.val) (ev n ⟨0, by omega⟩)) = (cox n ^ (n - 1) * cox n ^ k.val) (ev n ⟨0, by omega⟩) := rfl
      _ = (cox n ^ k.val * cox n ^ (n - 1)) (ev n ⟨0, by omega⟩) := by rw [← pow_add, ← pow_add, add_comm]
      _ = (cox n ^ k.val) ((cox n ^ (n - 1)) (ev n ⟨0, by omega⟩)) := rfl
      _ = _ := by rw [cox_pow_N, map_neg]
  have hlast : ∀ k : Fin n, ¬ k.val + 1 < n → ∀ j : ℕ, (cox n ^ j) (ev n k) = (-1 : ℝ) ^ j • ev n k := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ']
      show cox n ((cox n ^ j) _) = _
      rw [ih, map_smul, cox_ev, dite_eq_right (by omega), ite_eq_right (by omega), pow_succ]; simp
  rw [orderOf_eq_iff (by omega)]
  constructor
  · refine ev_ext n fun k => ?_
    show _ = ev n k
    by_cases hk : k.val + 1 < n
    · rw [show 2 * n - 2 = (n - 1) + (n - 1) by omega, pow_add]
      show (cox n ^ (n - 1)) ((cox n ^ (n - 1)) (ev n k)) = _
      rw [hN k hk, map_neg, hN k hk, neg_neg]
    · rw [hlast k hk, show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul]; simp
  · intro j hj hj0 h1
    have h2 : (cox n ^ j) (ev n ⟨0, by omega⟩) = ev n ⟨0, by omega⟩ := by rw [h1]; rfl
    by_cases h3 : j + 1 < n
    · rw [cox_pow n j h3] at h2
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, by omega⟩) h2
      simp only [ev_apply] at this
      rw [ite_eq_right (hne _ _ _ _ (by omega))] at this
      simp at this
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + (n - 1) := ⟨j - (n - 1), by omega⟩
      rw [pow_add] at h2
      change (cox n ^ i) ((cox n ^ (n - 1)) _) = _ at h2
      rw [cox_pow_N, map_neg, cox_pow n i (by omega)] at h2
      have := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, by omega⟩) h2
      simp only [PiLp.neg_apply, ev_apply] at this
      split_ifs at this <;> norm_num at this

theorem order_D (l : List (Fin n)) (hl : IsOrder l) : orderOf (coxElt (dv n) l) = 2 * n - 2 := by
  rw [cox_order_indep n l (List.finRange n) hl ⟨List.nodup_finRange n, List.mem_finRange⟩]; exact cox_order n

/-- The point of `ℂⁿ` of a pair `(x, y)`. -/
noncomputable def toC (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Fin n → ℂ := fun k => ⟨z.1 k, z.2 k⟩

theorem refl_sact (i : Fin n) : ∃ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) ∧
    ∀ z, toC n (refl (dv n i) z.1, refl (dv n i) z.2) = sact τ s (toC n z) := by
  have h0 := hn.out
  by_cases h : i.val + 1 < n
  · refine ⟨Equiv.swap i ⟨i.val + 1, h⟩, fun _ => 1, fun _ => Or.inl rfl, fun z => ?_⟩
    have h2 : (⟨i.val + 1, h⟩ : Fin n) ≠ i := by intro h0; have := congrArg Fin.val h0; simp at this
    have key : ∀ (x : EuclideanSpace ℝ (Fin n)) k, refl (dv n i) x k = x (Equiv.swap i ⟨i.val + 1, h⟩ k) := by
      intro x k
      rw [refl_dv, dv_lt n h, inner_sub_left, inner_ev, inner_ev]
      simp only [PiLp.sub_apply, PiLp.smul_apply, ev_apply, smul_eq_mul]
      by_cases h1 : k = i
      · subst h1; simp [h2.symm]
      · by_cases h3 : k = ⟨i.val + 1, h⟩
        · subst h3; simp [h2]
        · simp [h1, h3, Equiv.swap_apply_of_ne_of_ne h1 h3]
    funext k
    simp only [toC, sact, key, one_mul]
  · have h2 : ix n 2 (by omega) ≠ ix n 1 le_rfl := by intro h0; have := congrArg Fin.val h0; simp only [ix] at this; omega
    refine ⟨Equiv.swap (ix n 2 (by omega)) (ix n 1 le_rfl), fun k => if k = ix n 2 (by omega) ∨ k = ix n 1 le_rfl then -1 else 1,
      fun k => by simp only; split_ifs <;> simp, fun z => ?_⟩
    have key : ∀ (x : EuclideanSpace ℝ (Fin n)) k, refl (dv n i) x k =
        (if k = ix n 2 (by omega) ∨ k = ix n 1 le_rfl then -1 else 1) * x (Equiv.swap (ix n 2 (by omega)) (ix n 1 le_rfl) k) := by
      intro x k
      rw [refl_dv, dv_last n h, inner_add_left, inner_ev, inner_ev]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, ev_apply, smul_eq_mul]
      by_cases h1 : k = ix n 2 (by omega)
      · subst h1; simp [h2]
      · by_cases h3 : k = ix n 1 le_rfl
        · subst h3; simp [h2.symm]
        · simp [h1, h3, Equiv.swap_apply_of_ne_of_ne h1 h3]
    funext k
    simp only [toC, sact, key]
    split_ifs <;> (apply Complex.ext <;> simp)

theorem inv_of_sact (g : (Fin n → ℂ) → ℂ) (hg : ∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ), (∀ k, s k = 1 ∨ s k = -1) → ∀ x, g (sact τ s x) = g x) :
    ∀ w ∈ reflGroup (Phi n), ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), g (toC n (w z.1, w z.2)) = g (toC n z) := by
  intro w hw
  rw [reflGroup_eq (realizes_D n).root (realizes_D n).simple] at hw
  unfold simpleGroup at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro z
    obtain ⟨τ, s, hs, h1⟩ := refl_sact n i
    rw [h1, hg τ s hs]
  | one => intro z; rfl
  | mul x y _ _ hx hy => intro z; exact (hx (y z.1, y z.2)).trans (hy z)
  | inv x _ hx =>
    intro z
    have := hx (x⁻¹ z.1, x⁻¹ z.2)
    simp only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply] at this ⊢
    exact this.symm

theorem isForm_of_isF {D : ℕ} {g : (Fin n → ℂ) → ℂ} (hg : IsF D g) :
    IsForm (E := EuclideanSpace ℝ (Fin n)) (⊤ : Subring ℂ) D fun z => g (toC n z) := by
  obtain ⟨P, h1, h2⟩ := hg
  refine ⟨n, ev n, P, h1, fun _ => Subring.mem_top _, fun z => ?_⟩
  show g (toC n z) = _
  rw [h2]
  congr 2
  funext k
  simp only [cval, inner_ev, toC]

/-- **What the period part has to give**: a number `e ≠ 0` and a closed cone `S` in `ℂⁿ` that contains `SIG_1^(m)`, such that at each point `x ≠ 0`
of `S` all periods of `e √φ_x dp` are real (in the form of the height function `HasHeight`). -/
def RealPeriods (χ : Fin n → Bool) (m : ℕ) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧ ∃ S : Set (Fin n → ℂ), IsClosed S ∧ (∀ x ∈ S, ∀ t : ℝ, 0 < t → t • x ∈ S) ∧ (∀ x ∈ S, x ≠ 0 → HasHeight m e x) ∧
    ∀ z ∈ SIG1S (Phi n) (dv n) χ m (2 * n - 2), toC n z ∈ S

/-- **DNPOS from the period part**: POSODD for the type `D_n`, for all reflection groups of this type. -/
theorem posodd_of_periods (m : ℕ) (hm : 1 ≤ m)
    (H : ∀ χ, IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ → RealPeriods n χ m) :
    POSODDS (fun i j : Fin n => (CartanMatrix.D n i j : ℝ)) m := by
  have h0 := hn.out
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro χ hχ E _ _ _ Φ a ha l hl
  refine goodForm_transferS (realizes_D n) ha ?_
  rw [order_D n l hl]
  obtain ⟨e, he, S, hS, hcone, hh, hsub⟩ := H χ hχ
  obtain ⟨g, g1, g2, g3⟩ := core (by omega) hm he S hS hcone hh
  refine ⟨fun z => g (toC n z), ?_, inv_of_sact n g g2, fun z hz hz0 => g3 _ (hsub z hz) fun h1 => hz0 ?_⟩
  · have := isForm_of_isF n g1
    rwa [show 2 * kap n m = m * (2 * n - 2) + 2 by
      unfold kap
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, Nat.add_sub_cancel]; ring] at this
  · refine Prod.ext (PiLp.ext fun k => ?_) (PiLp.ext fun k => ?_)
    · exact congrArg Complex.re (congrFun h1 k)
    · exact congrArg Complex.im (congrFun h1 k)

end DNPOS
