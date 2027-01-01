/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RegSmulIff
public import Library.MilnorTools.SVEqSpan

@[expose] public section

/-!
# The chart maps of the cluster fan and the mutation rule

`𝒯` is the set of the functions `φ ≥ 0` on the labels whose support is a set of pairwise compatible labels. For a cluster `C`, `q_C(φ)_a = ∑_b G_ab φ(b)`.

HAND PROOF.
1. `expand`, `coef_unique`, `isG_iff`. In a window of times the roots of the lifts of the labels of `C` are a basis. The root of a lift of a label `b` in the window is a combination of them, and the coefficients do not depend on the window. They are the numbers `G_ab`. The coefficient at a label whose lift has the last time of the window is zero.
2. `exch`, `exch'`. For a flip `a → a'` the sum of the old and of the new root is a combination of the roots of the lifts with a time strictly between them.
3. `replace`, `rule`. Put the exchange equation into the expansion of a label. The row of the exchanged label changes its sign (`col_neg`). Each other row changes by a multiple of the row of the exchanged label. The multiple is a coefficient of one of the two exchange equations, and the sign of the entry in the exchanged row selects the equation (`col_flip`).
4. `row_one`. On each cluster the entries of one row have one sign. So for `φ` in `𝒯`, whose support lies in one cluster (`TT_list`), the sum over `b` of the rules of step 3 is the mutation rule for `q_C` (`mutq`).
5. `homeo`. `q_C` is continuous and is a bijection from `𝒯` to the coordinate space, by the bijection theorem for the cluster fan. On each cone, which is closed, it is the restriction of an injective linear map (`qL_inj`), so it is a closed map. There is a finite number of cones (`lists_fin`), and they cover `𝒯`. So `q_C` is a closed map on `𝒯`, and thus a homeomorphism.

FIDELITY STATEMENT. This is a support file. The theorems `homeo` and `mutq` are the clauses (1) and (3) of a proposition on these charts. The paper does not print it.
-/

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The labels. -/
abbrev Lbl (cs : CoxeterSystem M W) : Type := {v : B →₀ ℝ // v ∈ aPos cs}

/-- The set `𝒯` of the functions `φ ≥ 0` on the set of labels whose support consists of pairwise compatible labels. It has the topology of a subspace of the space of all functions on the labels. -/
def TT (χ : Bicolouring cs) : Set (Lbl cs → ℝ) :=
  {φ | (∀ b, 0 ≤ φ b) ∧ ∀ b b' : Lbl cs, φ b ≠ 0 → φ b' ≠ 0 → b ≠ b' → Compat χ b.1 b'.1}

/-- The cone `𝒯_D` of the `φ` in `𝒯` with support in the cluster `D` with the list `d`. -/
def TTD (χ : Bicolouring cs) (d : B → B →₀ ℝ) : Set (Lbl cs → ℝ) := {φ | φ ∈ TT χ ∧ ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, d j = b.1}

/-- `G i b` is the number `G_ab` for the label `a = c i` of the cluster `C` with the list `c` and each label `b`: for each lift of `b` (lift number `m`, time `T`) and the lifts of the labels of `C` with a time in
`[T - h, T + 1]`, the root of the lift of `b` is the sum of `G_ab` times the roots of these lifts. -/
def IsG (χ : Bicolouring cs) (c : B → B →₀ ℝ) (G : B → Lbl cs → ℝ) : Prop :=
  ∀ (b : Lbl cs) (m : ℤ) (n : B → ℤ), (∀ i, time χ b.1 m - χ.order ≤ time χ (c i) (n i) ∧ time χ (c i) (n i) ≤ time χ b.1 m + 1) →
    lft χ m b.1 = ∑ i, G i b • lft χ (n i) (c i)

/-- The map `q_C`: `q_C(φ)_a = ∑_b G_ab φ(b)`, for `a = c i`. -/
noncomputable def qC (G : B → Lbl cs → ℝ) (φ : Lbl cs → ℝ) : B → ℝ := fun i => ∑ b, G i b * φ b

end Defs

end VIII10A

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section Lifts

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

local notation "γγ" => (χ.prod true * χ.prod false)

local notation "E" => L73W.eul cs χ

theorem lft_add (m n : ℤ) (v : B →₀ ℝ) : lft χ (m + n) v = lft χ m (lft χ n v) := by
  unfold lft
  rw [zpow_add₀ (by norm_num), zpow_add, F16.Glue.geometricRepresentation_mul_apply, map_smul, smul_smul]

/-- the lift as a linear map -/
noncomputable def Lf (m : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ((-1 : ℝ) ^ m) • σ (γγ ^ m)

theorem Lf_apply (m : ℤ) (v : B →₀ ℝ) : Lf cs χ m v = lft χ m v := rfl

theorem lft_one (v : B →₀ ℝ) : lft χ 1 v = -σ γγ v := by unfold lft; simp

theorem time_add (v : B →₀ ℝ) (m n : ℤ) : time χ v (m + n) = time χ v n + m * ((χ.order : ℤ) + 2) := by unfold time; ring

theorem time_succ (v : B →₀ ℝ) (n : ℤ) : time χ v (n + 1) = time χ v n + χ.order + 2 := by unfold time; ring

theorem sgn_sq (m : ℤ) : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
  rw [← mul_zpow]; norm_num

theorem eul_lft (m : ℤ) (u v : B →₀ ℝ) : E (lft χ m u) (lft χ m v) = E u v := by
  unfold lft
  rw [map_smul, map_smul, LinearMap.smul_apply, L73W.eul_cox_zpow, smul_eq_mul, smul_eq_mul, ← mul_assoc, sgn_sq, one_mul]

/-- two lifts of one label with times that differ by less than the period are equal -/
theorem lift_eq {v : B →₀ ℝ} {m n : ℤ} {s : ℤ} (h1 : s ≤ time χ v m) (h2 : time χ v m < s + χ.order + 2) (h3 : s ≤ time χ v n) (h4 : time χ v n < s + χ.order + 2) : m = n := by
  obtain ⟨u, -, hu⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ v) s (by positivity)
  unfold time at h1 h2 h3 h4
  exact (hu m ⟨h1, by linarith⟩).trans (hu n ⟨h3, by linarith⟩).symm

theorem lift_ex (v : B →₀ ℝ) (s : ℤ) : ∃ n, s ≤ time χ v n ∧ time χ v n ≤ s + χ.order + 1 := by
  obtain ⟨u, hu, -⟩ := FANTRANS.lift_unique ((χ.order : ℤ) + 2) (levIdx χ v) s (by positivity)
  exact ⟨u, by unfold time; exact ⟨hu.1, by linarith [hu.2]⟩⟩

include hM in
/-- the Euler form of an earlier lift against a later lift of a compatible label is zero -/
theorem orth {a : B → B →₀ ℝ} (ha : Lists χ a) {i j : B} (hij : i ≠ j) {n n' : ℤ} (h1 : time χ (a i) n ≤ time χ (a j) n') (h2 : time χ (a j) n' ≤ time χ (a i) n + χ.order + 1) :
    E (lft χ n (a i)) (lft χ n' (a j)) = 0 := by
  obtain ⟨hp, hxl⟩ := HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha i)
  obtain ⟨hq, hyl⟩ := HXT41.levIdx_spec cs hM χ (mem_ap cs χ ha j)
  have hE := isEnum cs χ ha
  obtain ⟨l, rfl⟩ : ∃ l, n' = n + l := ⟨n' - n, by ring⟩
  rw [lft_add, eul_lft]
  have h3 : time χ (a j) (n + l) = levIdx χ (a j) + l * ((χ.order : ℤ) + 2) + n * ((χ.order : ℤ) + 2) := by unfold time; ring
  have h4 : time χ (a i) n = levIdx χ (a i) + n * ((χ.order : ℤ) + 2) := rfl
  rw [h3, h4] at h1 h2
  have hl0 : -1 < l := by
    by_contra h
    have : l * ((χ.order : ℤ) + 2) ≤ (-1) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  have hl1 : l < 2 := by
    by_contra h
    have : 2 * ((χ.order : ℤ) + 2) ≤ l * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · rw [lft_zero]
    exact L73W.eul_compat cs χ hM _ _ _ _ hxl hyl (by omega) hq (fun h => hij (ha.1 h)) (hE.compat hij)
  · rw [lft_one]
    have h5 := L73W.eul_shift cs χ (a i) (a j)
    rw [show σ γγ (a j) = L73W.coxMap cs χ (a j) from rfl, h5]
    exact L73W.eul_compat cs χ hM _ _ _ _ hyl hxl (by omega) hp (fun h => hij (ha.1 h).symm) (hE.compat hij.symm)

include hM in
theorem self {v : B →₀ ℝ} (hv : v ∈ aPos cs) (n : ℤ) : E (lft χ n v) (lft χ n v) = 1 := by
  obtain ⟨hp, hxl⟩ := HXT41.levIdx_spec cs hM χ hv
  rw [eul_lft]
  exact (L73W.eulerFrame cs χ hM).self _ _ (L73W.lev_lifted cs χ hM _ _ hxl hp)

/-- each label is in a cluster -/
theorem lab_list {v : B →₀ ℝ} (hv : v ∈ aPos cs) : ∃ b j, Lists χ b ∧ b j = v := by
  have : ({v} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨by simpa using hv, fun x hx y hy hne => ?_⟩
    rw [Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  obtain ⟨b, hb, h⟩ := list_of_face cs χ this
  obtain ⟨j, hj⟩ := h v (Finset.mem_singleton_self v)
  exact ⟨b, j, hb, hj⟩

include hM in
/-- the expansion of each lift of a label in the window; the coefficient at the last time of the window is zero -/
theorem expand {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B →₀ ℝ} (hy : y ∈ aPos cs) (m : ℤ) (n : B → ℤ)
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) :
    lft χ m y = ∑ i, col cs χ a y i • lft χ (n i) (a i) ∧ ∀ i, col cs χ a y i ≠ 0 → time χ (a i) (n i) ≤ time χ y m := by
  obtain ⟨b, j, hb, rfl⟩ := lab_list cs χ hy
  obtain ⟨G, hG⟩ := CLCHART.window cs χ hM ha hb
  have hbj := lev_le cs χ hM hb j
  have hnum : ∀ i, n i = m + num χ (a i) (b j) := fun i => by
    have hai := lev_le cs χ hM ha i
    have h1 : (levIdx χ (b j) : ℤ) - χ.order ≤ time χ (a i) (num χ (a i) (b j)) ∧ time χ (a i) (num χ (a i) (b j)) ≤ levIdx χ (b j) + 1 := by
      unfold time num; split_ifs <;> constructor <;> omega
    have h2 : time χ (b j) m = levIdx χ (b j) + m * ((χ.order : ℤ) + 2) := rfl
    have h3 := time_add cs χ (a i) m (num χ (a i) (b j))
    have h4 := hn i
    exact lift_eq cs χ (s := time χ (b j) m - χ.order) h4.1 (by linarith [h4.2]) (by linarith [h1.1]) (by linarith [h1.2])
  constructor
  · conv_lhs => rw [hG j]
    rw [← Lf_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Lf_apply, ← lft_add, hnum, col_win cs χ hM ha hb hG]
  · intro i hi
    rw [← col_win cs χ hM ha hb hG] at hi
    have h1 := far cs χ hM ha hb hG hi
    have h2 := top cs χ hM ha hb hG hi
    have hai := lev_le cs χ hM ha i
    have h3 := time_add cs χ (a i) m (num χ (a i) (b j))
    have h4 : time χ (a i) (num χ (a i) (b j)) ≤ levIdx χ (b j) := by unfold time num; split_ifs <;> omega
    rw [hnum, h3]
    have h2 : time χ (b j) m = levIdx χ (b j) + m * ((χ.order : ℤ) + 2) := rfl
    linarith

/-- the lift numbers of a list in the window of `T` -/
theorem win_ex (a : B → B →₀ ℝ) (T : ℤ) : ∃ n : B → ℤ, ∀ i, T - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ T + 1 := by
  choose n hn using fun i => lift_ex cs χ (a i) (T - χ.order)
  exact ⟨n, fun i => ⟨(hn i).1, by linarith [(hn i).2]⟩⟩

include hM in
/-- the coefficients of an expansion in a window are the numbers `col` -/
theorem coef_unique {a : B → B →₀ ℝ} (ha : Lists χ a) {y : B →₀ ℝ} (hy : y ∈ aPos cs) (m : ℤ) (n : B → ℤ)
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) {g : B → ℝ} (h : lft χ m y = ∑ i, g i • lft χ (n i) (a i)) (i : B) : g i = col cs χ a y i := by
  have hli := FTCUT.win_lin cs χ hM ha (time χ y m - χ.order) n fun i => ⟨(hn i).1, by linarith [(hn i).2]⟩
  have h1 := (expand cs χ hM ha hy m n hn).1
  rw [h] at h1
  have h2 : ∑ i, (g i - col cs χ a y i) • lft χ (n i) (a i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h2 i)

include hM in
theorem isG_iff {a : B → B →₀ ℝ} (ha : Lists χ a) (G : B → Lbl cs → ℝ) : IsG χ a G ↔ G = fun i b => col cs χ a b.1 i := by
  constructor
  · intro h
    funext i b
    obtain ⟨n, hn⟩ := win_ex cs χ a (time χ b.1 0)
    exact coef_unique cs χ hM ha b.2 0 n hn (h b 0 n hn) i
  · rintro rfl b m n hn
    exact (expand cs χ hM ha b.2 m n hn).1

end Lifts

end VIII10A

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section Exchange

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

local notation "γγ" => (χ.prod true * χ.prod false)

local notation "E" => L73W.eul cs χ

include hM in
/-- the row of the exchanged label changes its sign -/
theorem col_neg {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : B →₀ ℝ} (hy : y ∈ aPos cs) : col cs χ a' y k = -col cs χ a y k := by
  obtain ⟨b, j, hb, rfl⟩ := lab_list cs χ hy
  obtain ⟨G, hG⟩ := CLCHART.window cs χ hM hf.1 hb
  obtain ⟨G', hG'⟩ := CLCHART.window cs χ hM hf.2.1 hb
  have := neg_row cs χ hM hf hb hG hG' j
  rwa [col_win cs χ hM hf.1 hb hG, col_win cs χ hM hf.2.1 hb hG'] at this

include hM in
/-- the coefficient of the old label in the expansion of the new label is `-1` -/
theorem col_old {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) : col cs χ a (a' k) k = -1 := by
  have h := col_neg cs χ hM hf (mem_ap cs χ hf.2.1 k)
  rw [col_self cs χ hM hf.2.1, ite_eq_left rfl] at h
  linarith

include hM in
/-- the exchange equation with open time range -/
theorem exch {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) :
    ∃ n : B → ℤ, (∀ i, i ≠ k → col cs χ a (a' k) i ≠ 0 → time χ (a k) p < time χ (a i) (n i) ∧ time χ (a i) (n i) < time χ (a' k) q) ∧
      lft χ p (a k) + lft χ q (a' k) = ∑ i ∈ Finset.univ.erase k, col cs χ a (a' k) i • lft χ (n i) (a i) := by
  obtain ⟨n, hn⟩ := win_ex cs χ a (time χ (a' k) q)
  obtain ⟨hx, hT⟩ := expand cs χ hM hf.1 (mem_ap cs χ hf.2.1 k) q n hn
  have hold := col_old cs χ hM hf
  have hTk := hT k (by rw [hold]; norm_num)
  have hnk : n k = p := lift_eq cs χ (s := time χ (a' k) q - χ.order - 1) (by linarith [(hn k).1]) (by linarith) (by linarith) (by linarith)
  have hsplit : ∀ u : B →₀ ℝ, (∑ i, E (col cs χ a (a' k) i • lft χ (n i) (a i)) u) = E (lft χ q (a' k)) u := fun u => by
    rw [hx, map_sum, LinearMap.sum_apply]
  have hsplit' : ∀ u : B →₀ ℝ, (∑ i, E u (col cs χ a (a' k) i • lft χ (n i) (a i))) = E u (lft χ q (a' k)) := fun u => by
    rw [hx, map_sum]
  refine ⟨n, fun i hik hi => ⟨?_, ?_⟩, ?_⟩
  · by_contra hlt
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => i ≠ k ∧ col cs χ a (a' k) i ≠ 0 ∧ time χ (a i) (n i) ≤ time χ (a k) p) (fun i => time χ (a i) (n i))
      ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hik, hi, not_lt.1 hlt⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
    obtain ⟨hjk, hj0, hjp⟩ := hj
    have e := hsplit' (lft χ (n j) (a j))
    have hr : E (lft χ (n j) (a j)) (lft χ q (a' k)) = 0 := by
      have := orth cs χ hM hf.2.1 hjk (n := n j) (n' := q) (by rw [hf.2.2.1 j hjk]; linarith) (by rw [hf.2.2.1 j hjk]; linarith [(hn j).1])
      rwa [hf.2.2.1 j hjk] at this
    rw [hr, Finset.sum_eq_single j, map_smul, self cs χ hM (mem_ap cs χ hf.1 j), smul_eq_mul, mul_one] at e
    · exact hj0 e
    · intro l _ hlj
      by_cases hl0 : col cs χ a (a' k) l = 0
      · rw [hl0, zero_smul, map_zero]
      rw [map_smul, orth cs χ hM hf.1 (Ne.symm hlj), smul_zero]
      · by_cases hlk : l = k
        · rw [hlk, hnk]; exact hjp
        · by_contra hc
          have := hmin l ⟨hlk, hl0, by linarith⟩
          linarith
      · linarith [hT l hl0, (hn j).1]
    · simp
  · by_contra hlt
    have hti : time χ (a i) (n i) = time χ (a' k) q := le_antisymm (hT i hi) (not_lt.1 hlt)
    have e := hsplit (lft χ (n i) (a i))
    have hr : E (lft χ q (a' k)) (lft χ (n i) (a i)) = 0 := by
      have := orth cs χ hM hf.2.1 (Ne.symm hik) (n := q) (n' := n i) (by rw [hf.2.2.1 i hik]; linarith) (by rw [hf.2.2.1 i hik]; linarith)
      rwa [hf.2.2.1 i hik] at this
    rw [hr, Finset.sum_eq_single i, map_smul, LinearMap.smul_apply, self cs χ hM (mem_ap cs χ hf.1 i), smul_eq_mul, mul_one] at e
    · exact hi e
    · intro l _ hli
      by_cases hl0 : col cs χ a (a' k) l = 0
      · rw [hl0, zero_smul, map_zero, LinearMap.zero_apply]
      rw [map_smul, LinearMap.smul_apply, orth cs χ hM hf.1 hli, smul_zero]
      · linarith [hT l hl0]
      · linarith [(hn l).1]
    · simp
  · conv_lhs => rw [hx]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hold, hnk]
    module

include hM in
/-- the second exchange equation, moved to the times before the lift `p` -/
theorem exch' {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2) :
    ∃ n : B → ℤ, (∀ i, i ≠ k → col cs χ a' (a k) i ≠ 0 → time χ (a' k) (q - 1) < time χ (a i) (n i) ∧ time χ (a i) (n i) < time χ (a k) p) ∧
      lft χ (q - 1) (a' k) + lft χ p (a k) = ∑ i ∈ Finset.univ.erase k, col cs χ a' (a k) i • lft χ (n i) (a i) := by
  have t1 := time_succ cs χ (a k) p
  have t2 := time_succ cs χ (a' k) (q - 1)
  rw [sub_add_cancel] at t2
  obtain ⟨n, hn, h⟩ := exch cs χ hM (flip_symm cs χ hf) (p := q - 1) (q := p) (by linarith) (by linarith)
  refine ⟨n, fun i hi h0 => ?_, h.trans (Finset.sum_congr rfl fun i hi => by rw [hf.2.2.1 i (Finset.ne_of_mem_erase hi)])⟩
  have := hn i hi h0
  rwa [hf.2.2.1 i hi] at this

include hM in
/-- replacement of the old label in an expansion -/
theorem replace {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : B →₀ ℝ} (hy : y ∈ aPos cs) {m : ℤ} {n : B → ℤ}
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) {q : ℤ} (hq : time χ y m - χ.order ≤ time χ (a' k) q ∧ time χ (a' k) q ≤ time χ y m + 1)
    {μ : B → ℝ} (h : col cs χ a y k • lft χ (n k) (a k) = -(col cs χ a y k • lft χ q (a' k)) + col cs χ a y k • ∑ i ∈ Finset.univ.erase k, μ i • lft χ (n i) (a i)) {i : B} (hi : i ≠ k) :
    col cs χ a' y i = col cs χ a y i + μ i * col cs χ a y k := by
  have hx := (expand cs χ hM hf.1 hy m n hn).1
  have key := coef_unique cs χ hM hf.2.1 hy m (fun i => if i = k then q else n i) (g := fun i => if i = k then -col cs χ a y k else col cs χ a y i + μ i * col cs χ a y k)
    (fun i => by
      by_cases hik : i = k
      · subst hik; rw [ite_eq_left rfl]; exact hq
      · rw [ite_eq_right hik, hf.2.2.1 i hik]; exact hn i) ?_ i
  · rw [ite_eq_right hi] at key; exact key.symm
  · rw [hx, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k), h, ite_eq_left rfl, ite_eq_left rfl, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib, neg_smul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.ne_of_mem_erase hi
    rw [ite_eq_right this, ite_eq_right this, hf.2.2.1 i this]
    module

/-- the part of an expansion with times before `s` -/
noncomputable def low (a : B → B →₀ ℝ) (g : B → ℝ) (n : B → ℤ) (s : ℤ) : B →₀ ℝ := ∑ i, g i • (if time χ (a i) (n i) < s then lft χ (n i) (a i) else 0)

include hM in
/-- the rule for the coefficients and for the parts before `t_x` under a flip, for one lift of a label -/
theorem rule {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {p q : ℤ} (h1 : time χ (a k) p < time χ (a' k) q) (h2 : time χ (a' k) q < time χ (a k) p + χ.order + 2)
    {y : B →₀ ℝ} (hy : y ∈ aPos cs) {m : ℤ} (hm1 : time χ (a k) p ≤ time χ y m) (hm2 : time χ y m ≤ time χ (a k) p + χ.order + 1) {n n' : B → ℤ}
    (hn : ∀ i, time χ y m - χ.order ≤ time χ (a i) (n i) ∧ time χ (a i) (n i) ≤ time χ y m + 1) (hn' : ∀ i, time χ y m - χ.order ≤ time χ (a' i) (n' i) ∧ time χ (a' i) (n' i) ≤ time χ y m + 1) :
    (0 ≤ col cs χ a y k → (∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a' (a k) i * col cs χ a y k) ∧
      low cs χ a' (col cs χ a' y) n' (time χ (a k) p) = low cs χ a (col cs χ a y) n (time χ (a k) p) + col cs χ a y k • lft χ p (a k)) ∧
    (col cs χ a y k ≤ 0 → (∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a (a' k) i * col cs χ a y k) ∧
      low cs χ a' (col cs χ a' y) n' (time χ (a k) p) = low cs χ a (col cs χ a y) n (time χ (a k) p)) ∧
    (col cs χ a y k ≠ 0 → n k = p) := by
  have hnn : ∀ i, i ≠ k → n' i = n i := fun i hi => by
    have h3 := hn' i
    rw [hf.2.2.1 i hi] at h3
    exact lift_eq cs χ (s := time χ y m - χ.order) h3.1 (by linarith [h3.2]) (hn i).1 (by linarith [(hn i).2])
  have hneg := col_neg cs χ hM hf hy
  have hne : ∀ l l' : ℤ, time χ (a k) l ≠ time χ (a' k) l' := fun l l' h => by
    have := lev_ne cs χ hM hf
    have e1 := lev_le cs χ hM hf.1 k
    have e2 := lev_le cs χ hM hf.2.1 k
    unfold time at h
    have h3 : (l' - l) * ((χ.order : ℤ) + 2) = levIdx χ (a k) - levIdx χ (a' k) := by linarith
    have h4 : l' - l < 1 := by
      by_contra hc
      have : 1 * ((χ.order : ℤ) + 2) ≤ (l' - l) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h5 : -1 < l' - l := by
      by_contra hc
      have : (l' - l) * ((χ.order : ℤ) + 2) ≤ (-1) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h6 : l' - l = 0 := by omega
    rw [h6] at h3; omega
  have hsp : ∀ (g : B → ℝ), low cs χ a' g n' (time χ (a k) p) = g k • (if time χ (a' k) (n' k) < time χ (a k) p then lft χ (n' k) (a' k) else 0) +
      ∑ i ∈ Finset.univ.erase k, g i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) := fun g => by
    unfold low
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hf.2.2.1 i (Finset.ne_of_mem_erase hi), hnn i (Finset.ne_of_mem_erase hi)]
  have hsp' : low cs χ a (col cs χ a y) n (time χ (a k) p) = col cs χ a y k • (if time χ (a k) (n k) < time χ (a k) p then lft χ (n k) (a k) else 0) +
      ∑ i ∈ Finset.univ.erase k, col cs χ a y i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) := by
    unfold low
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  rcases eq_or_ne (col cs χ a y k) 0 with h0 | h0
  · have hc : ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i := fun i hi => by
      have := replace cs χ hM hf hy hn (q := n' k) (hn' k) (μ := 0) (by rw [h0]; simp) hi
      rw [this]; simp
    have hl : low cs χ a' (col cs χ a' y) n' (time χ (a k) p) = low cs χ a (col cs χ a y) n (time χ (a k) p) := by
      rw [hsp, hsp', hneg, h0, neg_zero, zero_smul, zero_smul]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [hc i (Finset.ne_of_mem_erase hi)]
    refine ⟨fun _ => ⟨fun i hi => by rw [hc i hi, h0]; ring, by rw [hl, h0]; simp⟩, fun _ => ⟨fun i hi => by rw [hc i hi, h0]; ring, hl⟩, fun h => absurd h0 h⟩
  have hTk := (expand cs χ hM hf.1 hy m n hn).2 k h0
  have hTk' := (expand cs χ hM hf.2.1 hy m n' hn').2 k (by rw [hneg]; exact neg_ne_zero.2 h0)
  have hnk : n k = p := by
    rcases eq_or_lt_of_le hm2 with e | e
    · have h5 := time_succ cs χ (a k) p
      have h4 := lift_eq cs χ (v := a k) (m := n k) (n := p + 1) (s := time χ (a k) p + 1) (by linarith [(hn k).1]) (by linarith) (by linarith) (by linarith)
      rw [h4] at hTk
      exfalso; linarith
    · exact lift_eq cs χ (s := time χ y m - χ.order) (hn k).1 (by linarith) (by linarith) (by linarith)
  have hwk := hn k
  rw [hnk] at hwk
  have hside : (0 < col cs χ a y k ↔ time χ (a' k) (n' k) < time χ (a k) p) := by
    obtain ⟨b, j, hb, rfl⟩ := lab_list cs χ hy
    obtain ⟨G, hG⟩ := CLCHART.window cs χ hM hf.1 hb
    obtain ⟨G', hG'⟩ := CLCHART.window cs χ hM hf.2.1 hb
    have hp := (pivot cs χ hM hf hb hG hG' j (by rwa [col_win cs χ hM hf.1 hb hG])).1
    rw [col_win cs χ hM hf.1 hb hG] at hp
    have e : ∀ (v : B →₀ ℝ) (l : ℤ), levIdx χ v ≤ χ.order + 1 → time χ (b j) m - χ.order ≤ time χ v l → time χ v l ≤ time χ (b j) m + 1 → time χ v (num χ v (b j)) + m * ((χ.order : ℤ) + 2) = time χ v l := by
      intro v l hv h3 h4
      have hbj := lev_le cs χ hM hb j
      have h5 : (levIdx χ (b j) : ℤ) - χ.order ≤ time χ v (num χ v (b j)) ∧ time χ v (num χ v (b j)) ≤ levIdx χ (b j) + 1 := by
        unfold time num; split_ifs <;> constructor <;> omega
      have h6 : time χ (b j) m = levIdx χ (b j) + m * ((χ.order : ℤ) + 2) := rfl
      have h7 := time_add cs χ v m (num χ v (b j))
      rw [← h7, lift_eq cs χ (v := v) (m := m + num χ v (b j)) (n := l) (s := time χ (b j) m - χ.order) (by linarith [h5.1]) (by linarith [h5.2]) h3 (by linarith)]
    have e1 := e (a k) p (lev_le cs χ hM hf.1 k) hwk.1 hwk.2
    have e2 := e (a' k) (n' k) (lev_le cs χ hM hf.2.1 k) (hn' k).1 (hn' k).2
    rw [hp]; constructor <;> intro h <;> linarith
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  ·
    have h3 : time χ (a k) p < time χ (a' k) (n' k) := lt_of_le_of_ne (not_lt.1 fun h => absurd (hside.2 h) (not_lt.2 hlt.le)) (hne _ _)
    have hqq : n' k = q := lift_eq cs χ (s := time χ (a k) p) h3.le (by linarith) h1.le (by linarith)
    obtain ⟨ν, hν, hrel⟩ := exch cs χ hM hf h1 h2
    have hq' := hn' k
    rw [hqq] at hq' hTk'
    have hνn : ∀ i, i ≠ k → col cs χ a (a' k) i ≠ 0 → ν i = n i := fun i hi h => by
      have := hν i hi h
      exact lift_eq cs χ (s := time χ y m - χ.order) (by linarith [hwk.1]) (by linarith) (hn i).1 (by linarith [(hn i).2])
    have hrel' : lft χ p (a k) + lft χ q (a' k) = ∑ i ∈ Finset.univ.erase k, col cs χ a (a' k) i • lft χ (n i) (a i) := by
      rw [hrel]; refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : col cs χ a (a' k) i = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hνn i (Finset.ne_of_mem_erase hi) h]
    have hc : ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a (a' k) i * col cs χ a y k := fun i hi =>
      replace cs χ hM hf hy hn hq' (by rw [← hrel', hnk]; module) hi
    refine ⟨fun h => absurd h (not_le.2 hlt), fun _ => ⟨hc, ?_⟩, fun _ => hnk⟩
    rw [hsp, hsp', hnk, hqq, ite_eq_right (not_lt.2 h1.le), ite_eq_right (lt_irrefl _), smul_zero, smul_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.ne_of_mem_erase hi
    rw [hc i hik]
    by_cases h : col cs χ a (a' k) i = 0
    · rw [h]; simp
    · rw [ite_eq_right (by rw [← hνn i hik h]; exact not_lt.2 (hν i hik h).1.le), smul_zero, smul_zero]
  · have h3 := hside.1 hgt
    have t2 := time_succ cs χ (a' k) (q - 1)
    rw [sub_add_cancel] at t2
    have hqq : n' k = q - 1 := lift_eq cs χ (s := time χ (a k) p - χ.order - 1) (by linarith [(hn' k).1]) (by linarith) (by linarith) (by linarith)
    obtain ⟨ν, hν, hrel⟩ := exch' cs χ hM hf h1 h2
    have hq' := hn' k
    rw [hqq] at hq' hTk'
    have hνn : ∀ i, i ≠ k → col cs χ a' (a k) i ≠ 0 → ν i = n i := fun i hi h => by
      have := hν i hi h
      exact lift_eq cs χ (s := time χ y m - χ.order) (by linarith [hq'.1]) (by linarith) (hn i).1 (by linarith [(hn i).2])
    have hrel' : lft χ (q - 1) (a' k) + lft χ p (a k) = ∑ i ∈ Finset.univ.erase k, col cs χ a' (a k) i • lft χ (n i) (a i) := by
      rw [hrel]; refine Finset.sum_congr rfl fun i hi => ?_
      by_cases h : col cs χ a' (a k) i = 0
      · rw [h, zero_smul, zero_smul]
      · rw [hνn i (Finset.ne_of_mem_erase hi) h]
    have hc : ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a' (a k) i * col cs χ a y k := fun i hi =>
      replace cs χ hM hf hy hn hq' (by rw [← hrel', hnk]; module) hi
    refine ⟨fun _ => ⟨hc, ?_⟩, fun h => absurd h (not_le.2 hgt), fun _ => hnk⟩
    have hs : ∑ i ∈ Finset.univ.erase k, col cs χ a' y i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) =
        ∑ i ∈ Finset.univ.erase k, col cs χ a y i • (if time χ (a i) (n i) < time χ (a k) p then lft χ (n i) (a i) else 0) + col cs χ a y k • (lft χ (q - 1) (a' k) + lft χ p (a k)) := by
      rw [hrel', Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik := Finset.ne_of_mem_erase hi
      rw [hc i hik]
      by_cases h : col cs χ a' (a k) i = 0
      · rw [h]; simp
      · rw [ite_eq_left (by rw [← hνn i hik h]; exact (hν i hik h).2)]; module
    rw [hsp, hsp', hs, hnk, hqq, ite_eq_left (by linarith), ite_eq_right (lt_irrefl _), hneg]
    module

end Exchange

end VIII10A

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section Trans

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "β" => F16.CoxeterMatrix.geometricForm M

local notation "γγ" => (χ.prod true * χ.prod false)

local notation "E" => L73W.eul cs χ

include hM in
/-- the coefficients on the two sides of a flip -/
theorem col_flip {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {y : B →₀ ℝ} (hy : y ∈ aPos cs) :
    (0 ≤ col cs χ a y k → ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a' (a k) i * col cs χ a y k) ∧
    (col cs χ a y k ≤ 0 → ∀ i, i ≠ k → col cs χ a' y i = col cs χ a y i + col cs χ a (a' k) i * col cs χ a y k) := by
  obtain ⟨q, hq⟩ := lift_ex cs χ (a' k) (time χ (a k) 0)
  obtain ⟨m, hm⟩ := lift_ex cs χ y (time χ (a k) 0)
  obtain ⟨n, hn⟩ := win_ex cs χ a (time χ y m)
  obtain ⟨n', hn'⟩ := win_ex cs χ a' (time χ y m)
  have hne : time χ (a k) 0 ≠ time χ (a' k) q := fun h => by
    have h1 := lev_ne cs χ hM hf
    have e1 := lev_le cs χ hM hf.1 k
    have e2 := lev_le cs χ hM hf.2.1 k
    unfold time at h
    have h4 : -1 < q := by
      by_contra hc
      have : q * ((χ.order : ℤ) + 2) ≤ (-1) * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h5 : q < 1 := by
      by_contra hc
      have : 1 * ((χ.order : ℤ) + 2) ≤ q * ((χ.order : ℤ) + 2) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      omega
    have h6 : q = 0 := by omega
    rw [h6] at h; omega
  have hR := rule cs χ hM hf (lt_of_le_of_ne hq.1 hne) (by linarith [hq.2]) hy hm.1 hm.2 hn hn'
  exact ⟨fun h => (hR.1 h).1, fun h => (hR.2.1 h).1⟩

include hM in
/-- each row has one sign on each cluster -/
theorem row_one {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) (i : B) : (∀ j, 0 ≤ col cs χ a (d j) i) ∨ ∀ j, col cs χ a (d j) i ≤ 0 := by
  obtain ⟨a', hf⟩ := flip_exists cs χ hM ha i
  have h := row_sign cs χ hM hf hd
  rcases ep_cases cs χ (a i) (a' i) with e | e <;> rw [e] at h
  · simpa using h
  · rcases h with h | h
    · exact Or.inr fun j => by have := h j; linarith
    · exact Or.inl fun j => by have := h j; linarith

end Trans

section Exch

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- the numbers of the exchange equation -/
noncomputable def mu (a a' : B → B →₀ ℝ) (k : B) : B → ℝ := fun i => if i = k then 0 else col cs χ a (a' k) i

end Exch

end VIII10A

namespace VIII10A

open F1 F16 F74 CLJUMP CLSTAB

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section Top

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

/-- a function on the labels as a formal combination of labels -/
noncomputable def ofF (φ : Lbl cs → ℝ) : (B →₀ ℝ) →₀ ℝ := ∑ b : Lbl cs, Finsupp.single b.1 (φ b)

theorem ofF_apply (φ : Lbl cs → ℝ) (b : Lbl cs) : ofF cs φ b.1 = φ b := by
  unfold ofF
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
  · simp
  · intro c _ hc; rw [Finsupp.single_apply, ite_eq_right fun h => hc (Subtype.ext h)]
  · simp

theorem ofF_out (φ : Lbl cs → ℝ) {y : B →₀ ℝ} (hy : y ∉ aPos cs) : ofF cs φ y = 0 := by
  unfold ofF
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun b _ => by rw [Finsupp.single_apply, ite_eq_right fun h : b.1 = y => hy (h ▸ b.2)]

/-- the numbers `G_ab` -/
noncomputable def GG (a : B → B →₀ ℝ) : B → Lbl cs → ℝ := fun i b => col cs χ a b.1 i

theorem Q_ofF (a : B → B →₀ ℝ) (φ : Lbl cs → ℝ) : Q cs χ a (ofF cs φ) = qC (GG cs χ a) φ := by
  funext i
  unfold Q ofF qC GG
  rw [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- a point of `𝒯` has its support in a cluster -/
theorem TT_list {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) : ∃ d, Lists χ d ∧ φ ∈ TTD χ d := by
  classical
  have hf : ((Finset.univ.filter fun b : Lbl cs => φ b ≠ 0).image Subtype.val) ∈ gammaC χ := by
    refine (F16.CpfApi.mem_gammaC_iff χ _).2 ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx; exact b.2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
      exact hφ.2 b b' (Finset.mem_filter.1 hb).2 (Finset.mem_filter.1 hb').2 fun h => hne (congrArg _ h)
  obtain ⟨d, hd, h⟩ := list_of_face cs χ hf
  exact ⟨d, hd, hφ, fun b hb => h _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))⟩

theorem TTD_iff {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : Lbl cs → ℝ} : φ ∈ TTD χ d ↔ (∀ b, 0 ≤ φ b) ∧ ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, d j = b.1 := by
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun b b' hb hb' hne => ?_⟩, h.2⟩⟩
  obtain ⟨j, hj⟩ := h.2 b hb
  obtain ⟨j', hj'⟩ := h.2 b' hb'
  rw [← hj, ← hj']
  exact (isEnum cs χ hd).compat fun e => hne (Subtype.ext (by rw [← hj, ← hj', e]))

theorem trop_ofF {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : φ ∈ TTD χ d) : Trop cs χ (ofF cs φ) := by
  refine ⟨fun y => ?_, d, hd, fun y hy => ?_⟩
  · by_cases hy : y ∈ aPos cs
    · exact (ofF_apply cs φ ⟨y, hy⟩).symm ▸ hφ.1.1 ⟨y, hy⟩
    · rw [ofF_out cs φ hy]
  · by_cases hy' : y ∈ aPos cs
    · exact hφ.2 ⟨y, hy'⟩ (by rwa [← ofF_apply cs φ ⟨y, hy'⟩])
    · exact absurd (ofF_out cs φ hy') hy

/-- the map `q_C` on the space of all functions on the labels, as a linear map -/
noncomputable def qL (G : B → Lbl cs → ℝ) : (Lbl cs → ℝ) →ₗ[ℝ] (B → ℝ) where
  toFun := qC G
  map_add' φ ψ := by funext i; simp only [qC, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r φ := by funext i; simp only [qC, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring

/-- the functions with support in the list `d` -/
def Sd (d : B → B →₀ ℝ) : Submodule ℝ (Lbl cs → ℝ) where
  carrier := {φ | ∀ b : Lbl cs, (¬ ∃ j, d j = b.1) → φ b = 0}
  add_mem' h h' b hb := by rw [Pi.add_apply, h b hb, h' b hb, add_zero]
  zero_mem' b _ := rfl
  smul_mem' r φ h b hb := by rw [Pi.smul_apply, h b hb, smul_zero]

include hM in
theorem qC_inj {a : B → B →₀ ℝ} (ha : Lists χ a) {φ ψ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) (hψ : ψ ∈ TT χ) (h : qC (GG cs χ a) φ = qC (GG cs χ a) ψ) : φ = ψ := by
  obtain ⟨d, hd, h1⟩ := TT_list cs χ hφ
  obtain ⟨d', hd', h2⟩ := TT_list cs χ hψ
  have := (bij cs χ hM ha).1 _ _ (trop_ofF cs χ hd h1) (trop_ofF cs χ hd' h2) (by rw [Q_ofF, Q_ofF, h])
  funext b
  rw [← ofF_apply cs φ, this, ofF_apply]

include hM in
/-- the chart map is injective on the span of each cone -/
theorem qL_inj {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) : Function.Injective ((qL cs (GG cs χ a)).comp (Sd cs d).subtype) := by
  refine (injective_iff_map_eq_zero _).2 fun φ h => ?_
  have h0 : qL cs (GG cs χ a) φ.1 = 0 := h
  have hp : (fun b => max (φ.1 b) 0) ∈ TTD χ d := (TTD_iff cs χ hd).2 ⟨fun b => le_max_right _ _, fun b hb => by
    by_contra hc; exact hb (by simp only [φ.2 b hc, max_self])⟩
  have hn : (fun b => max (-φ.1 b) 0) ∈ TTD χ d := (TTD_iff cs χ hd).2 ⟨fun b => le_max_right _ _, fun b hb => by
    by_contra hc; exact hb (by simp only [φ.2 b hc, neg_zero, max_self])⟩
  have hsub : φ.1 = (fun b => max (φ.1 b) 0) - fun b => max (-φ.1 b) 0 := funext fun b => by
    rw [Pi.sub_apply]
    rcases le_total 0 (φ.1 b) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have e : (fun b => max (φ.1 b) 0) = fun b => max (-φ.1 b) 0 := by
    refine qC_inj cs χ hM ha hp.1 hn.1 (sub_eq_zero.1 ?_)
    rw [hsub, map_sub] at h0; exact h0
  refine Subtype.ext ?_
  rw [hsub, e, sub_self]; rfl

theorem TTD_closed {d : B → B →₀ ℝ} (hd : Lists χ d) : IsClosed (TTD χ d) := by
  have : TTD χ d = {φ | ∀ b, 0 ≤ φ b} ∩ (Sd cs d : Set (Lbl cs → ℝ)) := by
    ext φ
    rw [TTD_iff cs χ hd]
    exact and_congr_right fun _ => forall_congr' fun b => ⟨fun h hb => by by_contra hc; exact hb (h hc), fun h hb => by by_contra hc; exact hb (h hc)⟩
  rw [this]
  refine IsClosed.inter ?_ (Submodule.closed_of_finiteDimensional _)
  rw [Set.setOf_forall]
  exact isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)

theorem lists_fin : {d : B → B →₀ ℝ | Lists χ d}.Finite :=
  (Set.Finite.pi' fun _ : B => (aPos cs).finite_toSet).subset fun d hd i => mem_ap cs χ hd i

include hM in
/-- Proposition 10.2 (1) -/
theorem homeo {a : B → B →₀ ℝ} (ha : Lists χ a) : IsHomeomorph fun φ : TT χ => qC (GG cs χ a) φ.1 := by
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨(qL cs (GG cs χ a)).continuous_of_finiteDimensional.comp continuous_subtype_val, fun F hF => ?_, fun φ ψ h => Subtype.ext (qC_inj cs χ hM ha φ.2 ψ.2 h), fun t => ?_⟩
  · obtain ⟨F', hF', rfl⟩ := isClosed_induced_iff.1 hF
    have e : (fun φ : TT χ => qC (GG cs χ a) φ.1) '' (Subtype.val ⁻¹' F') = ⋃ d ∈ {d : B → B →₀ ℝ | Lists χ d}, ((qL cs (GG cs χ a)).comp (Sd cs d).subtype) '' (Subtype.val ⁻¹' (F' ∩ TTD χ d)) := by
      ext t
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        obtain ⟨d, hd, h⟩ := TT_list cs χ φ.2
        exact ⟨d, hd, ⟨φ.1, fun b hb => by by_contra hc; exact hb (h.2 b hc)⟩, ⟨hφ, h⟩, rfl⟩
      · rintro ⟨d, -, φ, hφ, rfl⟩
        exact ⟨⟨φ.1, hφ.2.1⟩, hφ.1, rfl⟩
    rw [e]
    refine (lists_fin cs χ).isClosed_biUnion fun d hd => ?_
    exact (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 (qL_inj cs χ hM ha hd))).isClosedMap _ ((hF'.inter (TTD_closed cs χ hd)).preimage continuous_subtype_val)
  · obtain ⟨ψ, hψ, h⟩ := (bij cs χ hM ha).2 t
    obtain ⟨h0, d, hd, hs⟩ := hψ
    have h1 : (fun b : Lbl cs => ψ b.1) ∈ TTD χ d := (TTD_iff cs χ hd).2 ⟨fun b => h0 _, fun b hb => hs _ hb⟩
    refine ⟨⟨_, h1.1⟩, ?_⟩
    rw [← h]
    show qC (GG cs χ a) (fun b : Lbl cs => ψ b.1) = _
    rw [← Q_ofF]
    congr 1
    ext y
    by_cases hy : y ∈ aPos cs
    · exact ofF_apply cs (fun b : Lbl cs => ψ b.1) ⟨y, hy⟩
    · rw [ofF_out cs _ hy]
      by_contra hc
      obtain ⟨j, hj⟩ := hs y (Ne.symm hc)
      exact hy (hj ▸ mem_ap cs χ hd j)

/-- a sum of nonnegative multiples of numbers of one sign that is `≥ 0` has only terms `≥ 0` -/
theorem sgn_term {ι : Type} [Fintype ι] {g φ : ι → ℝ} (h0 : ∀ b, 0 ≤ φ b) (h : (∀ b, φ b ≠ 0 → 0 ≤ g b) ∨ ∀ b, φ b ≠ 0 → g b ≤ 0) (hs : 0 ≤ ∑ b, g b * φ b) (b : ι) (hb : φ b ≠ 0) : 0 ≤ g b := by
  rcases h with h | h
  · exact h b hb
  · have h1 : ∀ c ∈ Finset.univ, g c * φ c ≤ 0 := fun c _ => by
      by_cases hc : φ c = 0
      · rw [hc, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (h c hc) (h0 c)
    have h2 := (Finset.sum_eq_zero_iff_of_nonpos h1).1 (le_antisymm (Finset.sum_nonpos h1) hs) b (Finset.mem_univ b)
    exact ((mul_eq_zero.1 h2).resolve_right hb).ge

include hM in
theorem row_supp {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : φ ∈ TTD χ d) (i : B) :
    (∀ b, φ b ≠ 0 → 0 ≤ GG cs χ a i b) ∨ ∀ b, φ b ≠ 0 → GG cs χ a i b ≤ 0 := by
  refine (row_one cs χ hM ha hd i).imp (fun h b hb => ?_) fun h b hb => ?_ <;>
  · obtain ⟨j, hj⟩ := hφ.2 b hb
    have := h j
    rwa [hj] at this

include hM in
/-- Proposition 10.2 (3), the mutation rule -/
theorem mutq {a a' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ a a' k) {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) :
    qC (GG cs χ a') φ k = -qC (GG cs χ a) φ k ∧ ∀ e, e ≠ k →
      (0 ≤ qC (GG cs χ a) φ k → qC (GG cs χ a') φ e = qC (GG cs χ a) φ e + mu cs χ a' a k e * qC (GG cs χ a) φ k) ∧
      (qC (GG cs χ a) φ k ≤ 0 → qC (GG cs χ a') φ e = qC (GG cs χ a) φ e + mu cs χ a a' k e * qC (GG cs χ a) φ k) := by
  obtain ⟨d, hd, hφd⟩ := TT_list cs χ hφ
  have hrow := row_supp cs χ hM hf.1 hd hφd k
  have hmu : ∀ (c c' : B → B →₀ ℝ) e, e ≠ k → mu cs χ c c' k e = col cs χ c (c' k) e := fun c c' e he => by unfold mu; rw [ite_eq_right he]
  refine ⟨?_, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold qC
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by
      have := col_neg cs χ hM hf b.2
      unfold GG; rw [this]; ring
  · have h1 := sgn_term hφ.1 hrow h
    unfold qC
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : φ b = 0
    · rw [hb]; ring
    · have := (col_flip cs χ hM hf b.2).1 (h1 b hb) e he
      rw [hmu _ _ e he]; unfold GG; rw [this]; ring
  · have h1 := sgn_term (g := fun b => -GG cs χ a k b) hφ.1 (hrow.symm.imp (fun h b hb => neg_nonneg.2 (h b hb)) fun h b hb => neg_nonpos.2 (h b hb)) (by
      simp only [neg_mul, Finset.sum_neg_distrib]; exact neg_nonneg.2 h)
    unfold qC
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : φ b = 0
    · rw [hb]; ring
    · have := (col_flip cs χ hM hf b.2).2 (neg_nonneg.1 (h1 b hb)) e he
      rw [hmu _ _ e he]; unfold GG; rw [this]; ring

include hM in
theorem isG_GG {a : B → B →₀ ℝ} (ha : Lists χ a) {G : B → Lbl cs → ℝ} : IsG χ a G ↔ G = GG cs χ a := isG_iff cs χ hM ha G

end Top

end VIII10A
