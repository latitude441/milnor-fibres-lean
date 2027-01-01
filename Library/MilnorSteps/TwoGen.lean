/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.JdApply

@[expose] public section

/-!
# A general point, sums of degrees, and the existence of forms with an `A₃` point

HAND PROOF. (1) `two_gen`: finitely many polynomials (a given `G`, the wronskians of the forms and the comparison forms, and certain minors of the gradients) have a common general point `x`: each of them that is 0 at `x` is 0. So `x` satisfies the conditions `Two`. (2) `num_cl`: let the numbers `δ_i ≤ M` have no common divisor and let one of them be `t`. Let `A_j` be the set of the residues modulo `t` of the sums of the `δ_i` that are at most `jM`. The sets `A_j` grow. If `A_j = A_(j+1)`, then `A_j` is stable under the addition of each `δ_i`, so under the group that they generate, which is the whole group of residues; so `A_j` has all residues. So this is true at the latest for `j = t - 1`. For `n ≥ (t-1)M` take a sum `v ≤ (t-1)M` with the residue of `n`; then `n = v + ct`. (3) `thm2`: choose for each `i` the smallest powers so that `p_i^(a_i)` and `p_1^(b_i)` have the same degree `e_i ≤ th`, and let `U_i` be `p_i^(a_i)` minus the multiple of `p_1^(b_i)` that makes `U_i(x) = 0`. The differentials of the `U_i` and of `p_1` span all differentials at the general point `x`, so one can choose `s - 1` of the `U_i` with independent differentials. The form `F1` needs cofactors of the degrees `D - 2e_i`, `D - e_i - 2e_j`, `D - 2e_l`. All these are at least `D - 3th`, so for `D ≥ (4t-1)h + 2` they are sums of degrees by (2), and there are monomials of these degrees that are not 0 at `x`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → PS s} {d : ι → ℕ}

/-- a general point for the data with `t = 2` -/
theorem two_gen {δ : ι → ℕ} {i1 io : ι} {g h : ℕ} (hs : 3 ≤ s) (hg : 0 < g) (hδ : ∀ i, d i = g * δ i) (h1 : δ i1 = 2) (h2 : ∀ i, 2 ≤ δ i) (ho : δ io % 2 = 1) (hio : ∀ j, δ j % 2 = 1 → δ io ≤ δ j)
    (hp : ∀ i, (p i).IsHomogeneous (d i)) (hle : ∀ i, d i ≤ h) (hne : ∀ i, p i ≠ 0) (G : PS s) (hG : G ≠ 0) :
    ∃ x, eval x G ≠ 0 ∧ Two p d δ i1 io g h x ∧
      (∀ v i a b c, eval x (mn (dP (p i1)) (dP (p v)) (dP (p i)) a b c) = 0 → mn (dP (p i1)) (dP (p v)) (dP (p i)) a b c = 0) ∧
      (∀ v j a b c, eval x (p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) a b c - p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) a b c) = 0 →
        p io * mn (dP (p i1)) (dP (p v)) (dP (p j)) a b c - p j * mn (dP (p i1)) (dP (p v)) (dP (p io)) a b c = 0) := by
  classical
  let T1 : Finset (PS s) := (Finset.univ : Finset (ι × Fin s)).image fun q => wr (Pn p io q.1) (Qn p δ i1 io q.1) q.2
  let T2 : Finset (PS s) := (Finset.univ : Finset (ι × ι × Fin s × Fin s × Fin s)).image fun q => mn (dP (p i1)) (dP (p q.1)) (dP (p q.2.1)) q.2.2.1 q.2.2.2.1 q.2.2.2.2
  let T3 : Finset (PS s) := (Finset.univ : Finset (ι × ι × Fin s × Fin s × Fin s)).image fun q =>
    p io * mn (dP (p i1)) (dP (p q.1)) (dP (p q.2.1)) q.2.2.1 q.2.2.2.1 q.2.2.2.2 - p q.2.1 * mn (dP (p i1)) (dP (p q.1)) (dP (p io)) q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hd : ∀ i, 0 < d i := fun i => by rw [hδ]; exact Nat.mul_pos hg (by have := h2 i; omega)
  obtain ⟨x, hx⟩ := gp_ex hd hp ({G} ∪ T1 ∪ T2 ∪ T3)
  refine ⟨x, fun e => hG (hx.tst G (by simp) e), ⟨hs, hg, hδ, h1, h2, ho, hio, hp, hle, fun i => hx.ne i (hne i), hx.spn, fun i l => hx.tst _ ?_⟩, fun v i a b c => hx.tst _ ?_, fun v j a b c => hx.tst _ ?_⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
    exact Finset.mem_image.2 ⟨(i, l), Finset.mem_univ _, rfl⟩
  · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    exact Finset.mem_image.2 ⟨(v, i, a, b, c), Finset.mem_univ _, rfl⟩
  · refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.2 ⟨(v, j, a, b, c), Finset.mem_univ _, rfl⟩

/-- each number that is at least `(t - 1) M` is a sum of the `δ i`, if they are at most `M`, one of them is `t`, and they have no common divisor -/
theorem num_cl {δ : ι → ℕ} {t M : ℕ} (i1 : ι) (h1 : δ i1 = t) (ht : 0 < t) (hM : ∀ i, δ i ≤ M) (hgcd : ∀ k, (∀ i, k ∣ δ i) → k = 1) {n : ℕ} (hn : (t - 1) * M ≤ n) : n ∈ AddSubmonoid.closure (Set.range δ) := by
  classical
  haveI : NeZero t := ⟨ht.ne'⟩
  let A : ℕ → Finset (ZMod t) := fun j => Finset.univ.filter fun r => ∃ v ∈ AddSubmonoid.closure (Set.range δ), v ≤ j * M ∧ (v : ZMod t) = r
  have mA : ∀ j r, r ∈ A j ↔ ∃ v ∈ AddSubmonoid.closure (Set.range δ), v ≤ j * M ∧ (v : ZMod t) = r := fun j r => by simp [A]
  have hmono : ∀ j, A j ⊆ A (j + 1) := fun j r hr => by
    obtain ⟨v, h2, h3, h4⟩ := (mA j r).1 hr
    exact (mA _ r).2 ⟨v, h2, h3.trans (Nat.mul_le_mul_right M (Nat.le_succ j)), h4⟩
  have hadd : ∀ j r i, r ∈ A j → r + (δ i : ZMod t) ∈ A (j + 1) := fun j r i hr => by
    obtain ⟨v, h2, h3, h4⟩ := (mA j r).1 hr
    refine (mA _ _).2 ⟨v + δ i, AddSubmonoid.add_mem _ h2 (AddSubmonoid.subset_closure ⟨i, rfl⟩), ?_, by push_cast; rw [h4]⟩
    have := hM i
    rw [add_mul, one_mul]; omega
  have h0 : ∀ j, (0 : ZMod t) ∈ A j := fun j => (mA j 0).2 ⟨0, AddSubmonoid.zero_mem _, Nat.zero_le _, by simp⟩
  have hstab : ∀ j, A j = A (j + 1) → A j = Finset.univ := by
    intro j hj
    let S : Set (ZMod t) := {b | ∀ r ∈ A j, r + b ∈ A j}
    have hS0 : ∀ i, (δ i : ZMod t) ∈ S := fun i r hr => by rw [hj]; exact hadd j r i hr
    let Sm : AddSubmonoid (ZMod t) := { carrier := S, add_mem' := fun {a b} ha hb r hr => by rw [← add_assoc]; exact hb _ (ha _ hr), zero_mem' := fun r hr => by rwa [add_zero] }
    have hneg : ∀ a ∈ Sm, -a ∈ Sm := by
      intro a ha
      have h6 : (t : ℕ) • a = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      have h7 : (t - 1) • a + a = 0 := by rw [← succ_nsmul, Nat.sub_add_cancel ht, h6]
      rw [← eq_neg_of_add_eq_zero_left h7]
      exact Sm.nsmul_mem ha _
    let Sg : AddSubgroup (ZMod t) := { Sm with neg_mem' := fun {a} ha => hneg a ha }
    have hSg : ∀ i, (δ i : ZMod t) ∈ Sg := hS0
    have hone : (1 : ZMod t) ∈ Sg := by
      let φ : ℤ →+ ZMod t := Int.castAddHom (ZMod t)
      obtain ⟨k, hk⟩ := Int.subgroup_cyclic (Sg.comap φ)
      have h5 : ∀ i, k.1 ∣ (δ i : ℤ) := fun i => by
        obtain ⟨c, hc⟩ := hk ⟨(δ i : ℤ), by change φ _ ∈ Sg; simpa [φ] using hSg i⟩
        have h6 : c • k.1 = (δ i : ℤ) := congrArg Subtype.val hc
        exact ⟨c, by rw [← h6, smul_eq_mul, mul_comm]⟩
      have h6 : k.1.natAbs = 1 := hgcd _ fun i => by
        have := Int.natAbs_dvd_natAbs.2 (h5 i)
        rwa [Int.natAbs_natCast] at this
      have h7 : (1 : ℤ) ∈ Sg.comap φ := by
        have h9 := k.2
        rcases Int.natAbs_eq k.1 with h8 | h8
        · rw [h6] at h8; rw [h8] at h9; exact h9
        · rw [h6] at h8; rw [h8] at h9; simpa using (Sg.comap φ).neg_mem h9
      have h8 : φ 1 ∈ Sg := h7
      simpa [φ] using h8
    refine Finset.eq_univ_iff_forall.2 fun r => ?_
    have h5 : r ∈ Sg := by
      have : r = r.val • (1 : ZMod t) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [this]; exact Sg.nsmul_mem hone _
    have h6 := h5 0 (h0 j)
    rwa [zero_add] at h6
  have hcard : ∀ j, j + 1 ≤ (A j).card ∨ A j = Finset.univ := by
    intro j
    induction j with
    | zero => exact Or.inl (Finset.card_pos.2 ⟨0, h0 0⟩)
    | succ j ih =>
      rcases ih with h2 | h2
      · by_cases h3 : A j = A (j + 1)
        · right; rw [← h3]; exact hstab j h3
        · left
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmono j, h3⟩)
          omega
      · right; rw [Finset.eq_univ_iff_forall] at h2 ⊢; exact fun r => hmono j (h2 r)
  have hall : A (t - 1) = Finset.univ := by
    rcases hcard (t - 1) with h2 | h2
    · apply Finset.eq_univ_of_card
      have := Finset.card_le_univ (A (t - 1))
      rw [ZMod.card] at this ⊢
      omega
    · exact h2
  obtain ⟨v, h2, h3, h4⟩ := (mA (t - 1) (n : ZMod t)).1 (by rw [hall]; exact Finset.mem_univ _)
  have h5 : v ≤ n := h3.trans hn
  have h6 : t ∣ n - v := (Nat.modEq_iff_dvd' h5).1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 h4)
  obtain ⟨c, hc⟩ := h6
  have h7 : n = v + c • δ i1 := by rw [h1, smul_eq_mul, mul_comm c t]; omega
  rw [h7]
  exact AddSubmonoid.add_mem _ h2 (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i1)) _)

theorem mo_mul {δ : ι → ℕ} {g n : ℕ} (hδ : ∀ i, d i = g * δ i) (h : n ∈ AddSubmonoid.closure (Set.range δ)) : MO d (g * n) := by
  induction h using AddSubmonoid.closure_induction with
  | mem n hn => obtain ⟨i, rfl⟩ := hn; rw [← hδ]; exact AddSubmonoid.subset_closure ⟨i, rfl⟩
  | zero => rw [mul_zero]; exact AddSubmonoid.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact AddSubmonoid.add_mem _ ha hb

/-- **Theorem 2** on the ring of polynomials: `D = g N ≥ (4t - 1) h + 2` -/
theorem thm2 {δ : ι → ℕ} {i1 : ι} {g h N t : ℕ} (hs : 3 ≤ s) (hg : 0 < g) (ht : 0 < t) (hδ : ∀ i, d i = g * δ i) (h1 : δ i1 = t) (h2 : ∀ i, 0 < δ i) (hgcd : ∀ k, (∀ i, k ∣ δ i) → k = 1)
    (hp : ∀ i, (p i).IsHomogeneous (d i)) (hle : ∀ i, d i ≤ h) (hne : ∀ i, p i ≠ 0) (hz : ZO p Finset.univ) (hD : (4 * t - 1) * h + 2 ≤ g * N) (G : PS s) (hG : G ≠ 0) :
    ∃ x, eval x G ≠ 0 ∧ A3Form (Rg p) (g * N) x := by
  classical
  have hd : ∀ i, 0 < d i := fun i => by rw [hδ]; exact Nat.mul_pos hg (h2 i)
  obtain ⟨x, hx⟩ := gp_ex hd hp {G}
  have hx0 : ∀ i, eval x (p i) ≠ 0 := fun i => hx.ne i (hne i)
  refine ⟨x, fun e => hG (hx.tst G (by simp) e), ?_⟩
  let a : ι → ℕ := fun i => t / Nat.gcd t (δ i)
  let b : ι → ℕ := fun i => δ i / Nat.gcd t (δ i)
  have hab : ∀ i, δ i * a i = t * b i := fun i => by
    simp only [a, b]
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), mul_comm]
  have ha1 : ∀ i, 0 < a i := fun i => Nat.div_pos (Nat.le_of_dvd ht (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ht)
  have hat : ∀ i, a i ≤ t := fun i => Nat.div_le_self _ _
  let e : ι → ℕ := fun i => d i * a i
  have he : ∀ i, e i = g * (δ i * a i) := fun i => by simp only [e]; rw [hδ, mul_assoc]
  have heh : ∀ i, e i ≤ t * h := fun i => by rw [mul_comm t h]; exact Nat.mul_le_mul (hle i) (hat i)
  let U : ι → PS s := fun i => p i ^ a i - C (eval x (p i ^ a i) / eval x (p i1 ^ b i)) * p i1 ^ b i
  have hUh : ∀ i, (U i).IsHomogeneous (e i) := fun i => by
    refine ((hp i).pow (a i)).sub (IsHomogeneous.C_mul ?_ _)
    have := (hp i1).pow (b i)
    rwa [show d i1 * b i = e i by rw [he, hab, hδ, h1, mul_assoc]] at this
  have hUR : ∀ i, U i ∈ Rg p := fun i => Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (pin i) _) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ (pin i1) _))
  have hU0 : ∀ i, eval x (U i) = 0 := fun i => by
    have : eval x (p i1 ^ b i) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (hx0 i1)
    simp only [U]
    rw [map_sub, map_mul, eval_C, div_mul_cancel₀ _ this, sub_self]
  have hw : gr (p i1) x ⬝ᵥ x ≠ 0 := by
    rw [euler (hp i1)]; exact mul_ne_zero (by exact_mod_cast (hd i1).ne') (hx0 i1)
  have hsp : ⊤ ≤ Submodule.span ℂ ((fun l => gr (U l) x) '' Set.univ ∪ {gr (p i1) x}) := by
    set W := Submodule.span ℂ ((fun l => gr (U l) x) '' Set.univ ∪ {gr (p i1) x})
    refine (hx.spn Finset.univ hz).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, -, rfl⟩
    change gr (p i) x ∈ W
    have h3 : gr (p i ^ a i) x = gr (U i) x + (eval x (p i ^ a i) / eval x (p i1 ^ b i)) • gr (p i1 ^ b i) x := by
      simp only [U]; rw [gr_sub, gr_Cmul, sub_add_cancel]
    rw [gr_pow, gr_pow] at h3
    have h4 : ((a i : ℂ) * eval x (p i) ^ (a i - 1)) ≠ 0 := mul_ne_zero (by exact_mod_cast (ha1 i).ne') (pow_ne_zero _ (hx0 i))
    rw [← W.smul_mem_iff h4, h3]
    exact W.add_mem (Submodule.subset_span (Or.inl ⟨i, Set.mem_univ i, rfl⟩)) (W.smul_mem _ (W.smul_mem _ (Submodule.subset_span (Or.inr rfl))))
  obtain ⟨τ, -, -, hli, hk⟩ := sel U Set.univ ∅ (fun l _ => by rw [euler (hUh l), hU0, mul_zero]) hw hsp (Set.empty_subset _) (linearIndepOn_empty _ _)
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (show 1 < τ.card by omega)
  have hδM : ∀ i, δ i ≤ h / g := fun i => (Nat.le_div_iff_mul_le hg).2 (by have := hle i; rwa [hδ, mul_comm] at this)
  have al : ∀ k κ, k = g * κ → k ≤ 3 * (t * h) → Al (MO d) (g * N) k := by
    intro k κ hk hk3
    have e1 : (4 * t - 1) * h = 3 * (t * h) + (t - 1) * h := by
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [show 4 * (t' + 1) - 1 = 4 * t' + 3 by omega, Nat.add_sub_cancel]; ring
    have h5 : g * (κ + (t - 1) * (h / g)) ≤ g * N := by
      rw [mul_add, ← hk]
      have h6 : g * ((t - 1) * (h / g)) ≤ (t - 1) * h := by
        rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le h g)
      omega
    have h7 := Nat.le_of_mul_le_mul_left h5 hg
    refine ⟨g * (N - κ), mo_mul hδ (num_cl i1 h1 ht hδM hgcd (by omega)), ?_⟩
    rw [hk, ← mul_add]; congr 1; omega
  refine F1 (Rg p) (MO d) (fun n hn => by obtain ⟨A, h3, h4, h5⟩ := mo_ex hp hn; exact ⟨A, h3, h4, h5 x hx0⟩) U e hUR hUh hU0 hli hk i j hi hj hij ?_ ?_ fun l _ _ _ => ?_
  · exact al _ (2 * (δ i * a i)) (by rw [he]; ring) (by have := heh i; omega)
  · exact al _ (δ i * a i + 2 * (δ j * a j)) (by rw [he, he]; ring) (by have := heh i; have := heh j; omega)
  · exact al _ (2 * (δ l * a l)) (by rw [he]; ring) (by have := heh l; omega)

end PLUF

end
