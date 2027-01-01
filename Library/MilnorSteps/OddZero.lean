/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SumPEval

@[expose] public section

/-!
# Degrees of the invariants on a fixed space that is not real

HAND PROOF. Let `H ⊆ W × μ_D` have the fixed space `E`, and let `e` be the order of the image of `H` in `μ_D`. (1) `gen`: the image is cyclic, so some `g ∈ H` has a primitive `e`-th root as its scalar. (2) `e_ge`: if `e ≤ 2` all scalars are real and `E` is stable under conjugation; so `e ≥ 3` if `E` is not real. (3) `e_dvd`: if `p_i` is not 0 on `E`, then `p_i(x) = z^(d_i) p_i(x)` with the scalar `z` of `g`, so `e ∣ d_i`. (4) `coord`: let `Y` be a finite set of vectors that `W` keeps and that
spans, and such that two members are equal, or opposite, or have a fixed inner product `c`. For `e ∣ b` (and `b` even if `Y` contains opposite vectors) the sum `∑_Y ⟨y, x⟩^b` is not 0 for some `x ∈ E`: take the mean over `H` of a vector `y₀` as `x`. Then the values `⟨y, x⟩` are 0 or have the same `b`-th power as `⟨y₀, x⟩ ≠ 0`. (5) `flips`, `odd_zero`: if `W` contains the sign changes of the members of `Y` outside `±y₁`, by induction a `w ∈ W` is `-1` on all vectors orthogonal
to `y₁`; so an invariant of odd degree is 0 there. (6) `arith`, `coords`: for the three types with coordinates (4) gives an invariant of degree at most `e` or `2e` that is not 0 on `E`; with (3) and `D = mh + 2` elementary divisibility gives the least degree in terms of the greatest common divisor of the degrees. The proof goes by the three cases. (7) `dim_le`: for `e ≥ 3`, `E` and its conjugate meet only in 0, because a common vector would have two different eigenvalues for one `w`. So
`2 dim E ≤ n`.

FIDELITY. The file is a support file for Proposition 7.13 on the degrees; the printed statement is in the folder `MilnorFibres/`. `Concl` writes the conclusion of the proposition for the set of the indices `i` with `p_i ≠ 0` on `E`.
-/

set_option autoImplicit false


noncomputable section

namespace DegC

open scoped RealInnerProductSpace

open Classical F1 F16 C86 DegR DegG DegM DegP

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (R : C86.Rlz cs (Fintype.card B))

local notation "VV" => EuclideanSpace ℝ (Fin (Fintype.card B))

local notation "XX" => B → ℂ

variable {D : ℕ} {H : Subgroup (MILROT.GG cs D)}

/-- the number of an element of `W × μ_D` -/
def zc (g : MILROT.GG cs D) : ℂ := ((g.2 : ℂˣ) : ℂ)

theorem zc_ne (g : MILROT.GG cs D) : zc g ≠ 0 := Units.ne_zero _

/-- a generator of the image of `H` -/
theorem gen (hD : 0 < D) : 0 < eH cs D H ∧ eH cs D H ∣ D ∧ (∀ g ∈ H, zc g ^ eH cs D H = 1) ∧ ∃ g ∈ H, IsPrimitiveRoot (zc g) (eH cs D H) := by
  haveI : NeZero D := ⟨hD.ne'⟩
  set K := H.map (MonoidHom.snd W (rootsOfUnity D ℂ) : W × rootsOfUnity D ℂ →* rootsOfUnity D ℂ) with hK
  have e0 : eH cs D H = Nat.card K := rfl
  have hc : 0 < Nat.card K := Nat.card_pos
  have hpow : ∀ g ∈ H, (g.2 : rootsOfUnity D ℂ) ^ Nat.card K = 1 := fun g hg => by
    have h1 : g.2 ∈ K := ⟨g, hg, rfl⟩
    have h2 := pow_card_eq_one' (G := K) (x := ⟨g.2, h1⟩)
    exact congrArg Subtype.val h2
  have hzz : ∀ g : MILROT.GG cs D, ∀ k : ℕ, zc (cs := cs) g ^ k = 1 ↔ g.2 ^ k = 1 := fun g k => by
    unfold zc
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← SubgroupClass.coe_pow, OneMemClass.coe_eq_one]
  obtain ⟨⟨k, hk⟩, hgen⟩ := IsCyclic.exists_generator (α := K)
  obtain ⟨g, hg, rfl⟩ := hk
  have ho : orderOf g.2 = Nat.card K := by
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hgen
    rw [← h1]; exact (Subgroup.orderOf_mk _ _).symm
  have hprim : IsPrimitiveRoot (zc (cs := cs) g) (Nat.card K) := by
    rw [IsPrimitiveRoot.iff_def]
    exact ⟨(hzz g _).2 (hpow g hg), fun l hl => by rw [← ho]; exact orderOf_dvd_of_pow_eq_one ((hzz g l).1 hl)⟩
  refine ⟨hc, ?_, fun g hg => by rw [e0, hzz]; exact hpow g hg, g, hg, hprim⟩
  rw [e0]
  refine hprim.dvd_of_pow_eq_one _ ((hzz g D).2 ?_)
  exact Subtype.ext g.2.2

/-- `e ≥ 3` for a space that is not real -/
theorem e_ge (hD : 0 < D) (hE : ∃ x ∈ FE cs D H, MILROT.cjv x ∉ FE cs D H) : 3 ≤ eH cs D H := by
  obtain ⟨h0, -, h1, -⟩ := gen (cs := cs) (H := H) hD
  by_contra hc
  obtain ⟨x, hx, hn⟩ := hE
  refine hn fun g hg => ?_
  have h2 : zc g ^ 2 = 1 := by
    have h3 := h1 g hg
    obtain h | h : eH cs D H = 1 ∨ eH cs D H = 2 := by omega
    · rw [h, pow_one] at h3; rw [h3]; norm_num
    · rwa [h] at h3
  have h3 : (starRingEnd ℂ) (zc g) = zc g := by
    have h4 : (zc g - 1) * (zc g + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h4 with h | h
    · rw [sub_eq_zero.1 h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  have h4 := congrArg MILROT.cjv (hx g hg)
  rw [MILROT.gg_smul, MILROT.cjv_smul, MILROT.cjv_W] at h4
  rw [MILROT.gg_smul]
  have h5 : (starRingEnd ℂ) ((g.2 : ℂˣ) : ℂ) = ((g.2 : ℂˣ) : ℂ) := h3
  rwa [h5] at h4

variable {p : Fin (Fintype.card B) → MvPolynomial B ℂ} {d : Fin (Fintype.card B) → ℕ}

theorem e_dvd (hD : 0 < D) (hp : BI cs p d) {i} (hi : i ∈ Iset (FE cs D H) p) : eH cs D H ∣ d i := by
  obtain ⟨-, -, -, g, hg, hz⟩ := gen (cs := cs) (H := H) hD
  obtain ⟨x, hx, h0⟩ := (Finset.mem_filter.1 hi).2
  refine hz.dvd_of_pow_eq_one _ ?_
  have h1 := congrArg (fun y => MvPolynomial.eval y (p i)) (mem_FE hx hg)
  rw [p_smul hp, inv_gC (hp.1 i).2.2] at h1
  exact mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)

/-- **an invariant sum of powers that is not zero on the fixed space** -/
theorem coord (hD : 0 < D) (h3 : 3 ≤ eH cs D H) (hE : ∃ x ∈ FE cs D H, x ≠ 0) {Y : Finset VV} (hY : Stab R Y) (s : Prop) (c : ℝ) (tri : ∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ (s ∧ y' = -y) ∨ ⟪y, y'⟫ = c)
    {b : ℕ} (hb : eH cs D H ∣ b) (hs : s → Even b) : ∃ x ∈ FE cs D H, ∑ y ∈ Y, T R y x ^ b ≠ 0 := by
  haveI : NeZero D := ⟨hD.ne'⟩
  haveI : Finite (MILROT.GG cs D) := inferInstanceAs (Finite (W × rootsOfUnity D ℂ))
  haveI : Fintype H := Fintype.ofFinite H
  obtain ⟨-, -, hz1, g0, hg0, hz0⟩ := gen (cs := cs) (H := H) hD
  let P : XX → XX := fun x => ∑ g : H, g.1 • x
  have PE : ∀ x, P x ∈ FE cs D H := fun x g hg => by
    show g • ∑ k : H, k.1 • x = _
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ fun k => ?_
    rw [smul_smul]; rfl
  have Pl : ∀ (c c' : ℂ) x x', P (c • x + c' • x') = c • P x + c' • P x' := fun c c' x x' => by
    simp only [P, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun g _ => (smul_comm _ _ _)
  obtain ⟨y0, hy0, hP⟩ : ∃ y0 ∈ Y, P (vec R y0) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : ∀ y : VV, P (vec R y) = 0 := fun y => by
      have hv : y ∈ Submodule.span ℝ (Y : Set VV) := hY.2 ▸ trivial
      have va : ∀ y y' : VV, vec R (y + y') = (1 : ℂ) • vec R y + (1 : ℂ) • vec R y' := fun y y' => by rw [one_smul, one_smul, vec, map_add, CLHREAL.cv_add]; rfl
      have vs : ∀ (t : ℝ) (y : VV), vec R (t • y) = (t : ℂ) • vec R y + (0 : ℂ) • vec R y := fun t y => by rw [zero_smul, add_zero, vec, map_smul, CLHREAL.cv_smul]; rfl
      induction hv using Submodule.span_induction with
      | mem y hy => exact hc y hy
      | zero => have := vs 0 0; rw [zero_smul] at this; rw [this, Pl]; simp
      | add a b _ _ ha hb => rw [va, Pl, ha, hb]; simp
      | smul t a _ ha => rw [vs, Pl, ha]; simp
    obtain ⟨x, hx, hx0⟩ := hE
    obtain ⟨a, b', rfl⟩ := x_dec R x
    have h2 := Pl 1 Complex.I (vec R a) (vec R b')
    rw [h1, h1, one_smul] at h2
    have h3 : P (vec R a + Complex.I • vec R b') = (Fintype.card H : ℂ) • (vec R a + Complex.I • vec R b') := by
      show ∑ g : H, g.1 • _ = _
      rw [Finset.sum_congr rfl fun g _ => hx g.1 g.2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [h3, smul_zero, smul_zero, add_zero] at h2
    exact hx0 ((smul_eq_zero.1 h2).resolve_left (by exact_mod_cast Fintype.card_ne_zero))
  set x := P (vec R y0) with hx
  have hxE : x ∈ FE cs D H := PE _
  have Tx : ∀ y, T R y x = ∑ g : H, zc g.1 * (⟪y, R.f g.1.1 y0⟫ : ℝ) := fun y => by
    show T R y (∑ g : H, g.1 • vec R y0) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MILROT.gg_smul, map_smul, gC_vec, T_vec]; rfl
  have S0 : ∑ g : H, zc g.1 = 0 := by
    have h1 : zc g0 * ∑ g : H, zc g.1 = ∑ g : H, zc g.1 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft (⟨g0, hg0⟩ : H)) _ _ fun k => ?_
      exact (rfl : zc g0 * zc k.1 = zc (g0 * k.1))
    have h2 : (zc g0 - 1) * ∑ g : H, zc g.1 = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (hz0.ne_one (by omega)))
  have ht : ∀ y ∈ Y, T R y x = 0 ∨ T R y x ^ b = T R y0 x ^ b := fun y hy => by
    by_cases h1 : ∃ g ∈ H, y = R.f g.1 y0
    · right
      obtain ⟨g, hg, rfl⟩ := h1
      have h4 : zc g ^ b = 1 := by obtain ⟨k, rfl⟩ := hb; rw [pow_mul, hz1 g hg, one_pow]
      rw [T_FE R hxE hg, mul_pow]; show zc g ^ b * _ = _; rw [h4, one_mul]
    · by_cases h2 : s ∧ ∃ g ∈ H, y = -R.f g.1 y0
      · right
        obtain ⟨hs1, g, hg, rfl⟩ := h2
        have h4 : zc g ^ b = 1 := by obtain ⟨k, rfl⟩ := hb; rw [pow_mul, hz1 g hg, one_pow]
        rw [T_neg, (hs hs1).neg_pow, T_FE R hxE hg, mul_pow]; show zc g ^ b * _ = _; rw [h4, one_mul]
      · left
        rw [Tx, Finset.sum_congr rfl fun g _ => show zc g.1 * ((⟪y, R.f g.1.1 y0⟫ : ℝ) : ℂ) = zc g.1 * (c : ℂ) from ?_, ← Finset.sum_mul, S0, zero_mul]
        rcases tri _ (hY.1 g.1.1 y0 hy0) y hy with h4 | h4 | h4
        · exact absurd ⟨g.1, g.2, h4⟩ h1
        · exact absurd ⟨h4.1, g.1, g.2, h4.2⟩ h2
        · rw [real_inner_comm, h4]
  have t0 : T R y0 x ≠ 0 := fun h0 => hP (T_span R hY.2 fun y hy => by
    rcases ht y hy with h | h
    · exact h
    · by_cases hb0 : b = 0
      ·
        by_contra hne
        by_cases h1 : ∃ g ∈ H, y = R.f g.1 y0
        · obtain ⟨g, hg, rfl⟩ := h1; rw [T_FE R hxE hg, h0, mul_zero] at hne; exact hne rfl
        · by_cases h2 : s ∧ ∃ g ∈ H, y = -R.f g.1 y0
          · obtain ⟨hs1, g, hg, rfl⟩ := h2; rw [T_neg, T_FE R hxE hg, h0, mul_zero, neg_zero] at hne; exact hne rfl
          · refine hne ?_
            rw [Tx, Finset.sum_congr rfl fun g _ => show zc g.1 * ((⟪y, R.f g.1.1 y0⟫ : ℝ) : ℂ) = zc g.1 * (c : ℂ) from ?_, ← Finset.sum_mul, S0, zero_mul]
            rcases tri _ (hY.1 g.1.1 y0 hy0) y hy with h4 | h4 | h4
            · exact absurd ⟨g.1, g.2, h4⟩ h1
            · exact absurd ⟨h4.1, g.1, g.2, h4.2⟩ h2
            · rw [real_inner_comm, h4]
      · rw [h0, zero_pow hb0] at h; exact pow_eq_zero_iff hb0 |>.1 h)
  refine ⟨x, hxE, ?_⟩
  by_cases hb0 : b = 0
  · rw [hb0]; simp; exact Finset.ne_empty_of_mem hy0
  have h5 : ∑ y ∈ Y, T R y x ^ b = ∑ y ∈ Y, if T R y x ≠ 0 then T R y0 x ^ b else 0 := Finset.sum_congr rfl fun y hy => by
    split_ifs with h
    · exact (ht y hy).resolve_left h
    · rw [not_not.1 h, zero_pow hb0]
  rw [h5, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_ne_zero ?_ (pow_ne_zero _ t0)
  exact_mod_cast (Finset.card_pos.2 ⟨y0, Finset.mem_filter.2 ⟨hy0, t0⟩⟩).ne'

theorem flips {Y : Finset VV} (hY : Sgn Y) (hst : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y) (y1 : VV) (hv : ∀ y ∈ Y, y ≠ y1 → y ≠ -y1 → ∃ v : W, R.f v y = -y ∧ ∀ z ∈ Y, z ≠ y → z ≠ -y → z ≠ y1 → z ≠ -y1 → R.f v z = z) :
    ∃ w : W, ∀ y ∈ Y, y ≠ y1 → y ≠ -y1 → R.f w y = -y := by
  have hne : ∀ y ∈ Y, y ≠ -y := fun y hy e => by
    have h2 := hY.1 y hy; have : ⟪y, y⟫ = -⟪y, y⟫ := by nth_rewrite 1 [e]; rw [inner_neg_left]
    linarith
  suffices h : ∀ S : Finset VV, S ⊆ Y.filter (fun y => y ≠ y1 ∧ y ≠ -y1) → ∃ w : W, (∀ y ∈ Y, y ≠ y1 → y ≠ -y1 → R.f w y = y ∨ R.f w y = -y) ∧ ∀ y ∈ S, R.f w y = -y by
    obtain ⟨w, -, hw⟩ := h _ subset_rfl
    exact ⟨w, fun y hy h1 h2 => hw y (Finset.mem_filter.2 ⟨hy, h1, h2⟩)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨1, fun y _ _ _ => Or.inl (f_one R y), fun y hy => absurd hy (Finset.notMem_empty y)⟩
  | insert y S hyS ih =>
    intro hS
    obtain ⟨w, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hS)
    obtain ⟨hy, k1, k2⟩ := Finset.mem_filter.1 (hS (Finset.mem_insert_self y S))
    rcases h1 y hy k1 k2 with h3 | h3
    · obtain ⟨v, hv1, hv2⟩ := hv y hy k1 k2
      have hnn : ∀ z : VV, z ≠ y1 → z ≠ -y1 → -z ≠ y1 ∧ -z ≠ -y1 := fun z a1 a2 => ⟨fun e => a2 (by rw [← e, neg_neg]), fun e => a1 (neg_injective e)⟩
      have key : ∀ z ∈ Y, z ≠ y1 → z ≠ -y1 → R.f (v * w) z = z ∨ R.f (v * w) z = -z := fun z hz a1 a2 => by
        rw [f_mul]
        by_cases e1 : z = y
        · right; rw [e1, h3, hv1]
        · by_cases e2 : z = -y
          · right; rw [e2, map_neg, h3, map_neg, hv1]
          · have h4 := hv2 z hz e1 e2 a1 a2
            rcases h1 z hz a1 a2 with h5 | h5
            · left; rw [h5, h4]
            · right; rw [h5, map_neg, h4]
      refine ⟨v * w, key, fun z hz => ?_⟩
      obtain ⟨hzY, a1, a2⟩ := Finset.mem_filter.1 (hS hz)
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [f_mul, h3, hv1]
      · have h5 := h2 z hz
        rw [f_mul, h5, map_neg, hv2 z hzY (fun e => hyS (e ▸ hz)) (fun e => ?_) a1 a2]
        rw [e, map_neg, h3, neg_neg] at h5
        exact hne y hy h5.symm
    · refine ⟨w, h1, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact h3
      · exact h2 z hz

/-- an invariant of odd degree vanishes at a point that is orthogonal to `y1` -/
theorem odd_zero (hp : BI cs p d) {Y : Finset VV} (hS : Stab R Y) (hY : Sgn Y) (y1 : VV) (hv : ∀ y ∈ Y, y ≠ y1 → y ≠ -y1 → ∃ v : W, R.f v y = -y ∧ ∀ z ∈ Y, z ≠ y → z ≠ -y → z ≠ y1 → z ≠ -y1 → R.f v z = z)
    {x : XX} (hx : T R y1 x = 0) {j} (hj : Odd (d j)) : MvPolynomial.eval x (p j) = 0 := by
  obtain ⟨w, hw⟩ := flips R hY hS.1 y1 hv
  have h1 : LINEZ.gC cs w x + x = 0 := T_span R hS.2 fun y hy => by
    rw [map_add]
    by_cases h2 : y = y1 ∨ y = -y1
    · have h3 : T R y x = 0 := by
        rcases h2 with rfl | rfl
        · exact hx
        · rw [T_neg, hx, neg_zero]
      rw [h3, add_zero]
      have h4 : R.f w (R.f w⁻¹ y) = y := f_inv R w y
      set u := R.f w⁻¹ y with hu
      have huY : u ∈ Y := hS.1 _ _ hy
      rw [← h4, T_gC]
      by_cases k1 : u = y1
      · rw [k1]; exact hx
      · by_cases k2 : u = -y1
        · rw [k2, T_neg, hx, neg_zero]
        · exfalso
          rw [hw u huY k1 k2] at h4
          have h5 : u = -y := by rw [← h4, neg_neg]
          rcases h2 with rfl | rfl
          · exact k2 h5
          · exact k1 (by rw [h5, neg_neg])
    · rw [not_or] at h2
      have h3 := T_gC R w y x
      rw [hw y hy h2.1 h2.2, T_neg] at h3
      rw [← h3]; ring
  have h2 : LINEZ.gC cs w x = (-1 : ℂ) • x := by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h1
  have h3 := inv_gC (hp.1 j).2.2 w x
  rw [h2, p_smul hp, hj.neg_one_pow] at h3
  linear_combination (-1 / 2) * h3

/-- the conclusion of the degree sentence for the set `I`, the degrees `d` and the numbers `e, m, n, h` -/
def Concl {ι : Type} (I : Finset ι) (d : ι → ℕ) (e m n h : ℕ) : Prop :=
  ∃ i₁ ∈ I, (∀ i ∈ I, d i₁ ≤ d i) ∧ (d i₁ = I.gcd d ∨ d i₁ = 2 * I.gcd d) ∧
    (d i₁ = 2 * I.gcd d → ((I.gcd d = e ∧ Odd e ∧ e ∣ m - 1) ∨ (n = 8 ∧ h = 30 ∧ e = 4 ∧ I.gcd d = 4)) ∧ (m = 3 → I.gcd d ∣ h + 2 ∧ Odd ((3 * h + 2) / I.gcd d)))

theorem arith {ι : Type} {I : Finset ι} {d : ι → ℕ} {e m n h : ℕ} (he : 3 ≤ e) (hd : ∀ i ∈ I, 0 < d i) (hI : ∀ i ∈ I, e ∣ d i) (hm : 3 ≤ m) {i} (hi : i ∈ I) (hle : d i ≤ e ∨ (Odd e ∧ d i ≤ 2 * e ∧ ((∃ j ∈ I, Odd (d j)) → e ∣ m - 1))) : Concl I d e m n h := by
  obtain ⟨i₁, h1, h2⟩ := Finset.exists_min_image I d ⟨i, hi⟩
  have hg : e ∣ I.gcd d := Finset.dvd_gcd hI
  have hg1 : I.gcd d ∣ d i₁ := Finset.gcd_dvd h1
  have hp1 := hd i₁ h1
  have hgp : 0 < I.gcd d := Nat.pos_of_dvd_of_pos hg1 hp1
  have hge : e ≤ I.gcd d := Nat.le_of_dvd hgp hg
  have hgl : I.gcd d ≤ d i₁ := Nat.le_of_dvd hp1 hg1
  have h3 := h2 i hi
  refine ⟨i₁, h1, h2, ?_⟩
  rcases hle with h4 | ⟨h4, h5, h6⟩
  · have : d i₁ = I.gcd d := by omega
    exact ⟨Or.inl this, fun h7 => by omega⟩
  · obtain ⟨a, ha⟩ := hI i₁ h1
    have ha2 : a = 1 ∨ a = 2 := by
      have : a ≤ 2 := by by_contra hc; push Not at hc; nlinarith
      have : a ≠ 0 := by rintro rfl; omega
      omega
    rcases ha2 with rfl | rfl
    · exact ⟨Or.inl (by omega), fun h7 => by omega⟩
    · obtain ⟨b, hb⟩ := hg
      have hb2 : b = 1 ∨ b = 2 := by
        have : b ≤ 2 := by by_contra hc; push Not at hc; nlinarith
        have : b ≠ 0 := by rintro rfl; omega
        omega
      rcases hb2 with rfl | rfl
      · have hge' : I.gcd d = e := by omega
        have h8 : ∃ j ∈ I, Odd (d j) := by
          by_contra hc
          push Not at hc
          have h9 : 2 * e ∣ I.gcd d := Finset.dvd_gcd fun j hj => Nat.Coprime.mul_dvd_of_dvd_of_dvd h4.coprime_two_left (even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 (hc j hj))) (hI j hj)
          have := Nat.le_of_dvd hgp h9; omega
        have h9 := h6 h8
        refine ⟨Or.inr (by omega), fun _ => ⟨Or.inl ⟨hge', h4, h9⟩, fun h10 => ?_⟩⟩
        rw [h10] at h9; have := Nat.le_of_dvd (by norm_num) h9; omega
      · exact ⟨Or.inl (by omega), fun h7 => by omega⟩

/-- **the degree sentence in the three coordinate cases** -/
theorem coords (hp : BI cs p d) {m h : ℕ} (hm : 3 ≤ m) (hDm : D = m * h + 2) (h3 : 3 ≤ eH cs D H) (hE : ∃ x ∈ FE cs D H, x ≠ 0) (hc : CA R ∨ CB R ∨ CD R h) (n : ℕ) :
    Concl (Iset (FE cs D H) p) d (eH cs D H) m n h := by
  have hD : 0 < D := by omega
  obtain ⟨e0, eD, hz1, g0, hg0, hz0⟩ := gen (cs := cs) (H := H) hD
  have hdp : ∀ i ∈ Iset (FE cs D H) p, 0 < d i := fun i _ => (hp.1 i).1
  have hed : ∀ i ∈ Iset (FE cs D H) p, eH cs D H ∣ d i := fun i hi => e_dvd hD hp hi
  have low : ∀ {Y : Finset VV}, Stab R Y → ∀ (s : Prop) (c : ℝ), (∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ (s ∧ y' = -y) ∨ ⟪y, y'⟫ = c) → ∀ {b : ℕ}, 0 < b → eH cs D H ∣ b → (s → Even b) → ∃ i ∈ Iset (FE cs D H) p, d i ≤ b := fun {Y} hY s c tri {b} hb0 hb hs => by
    obtain ⟨x, hx, hne⟩ := coord R hD h3 hE hY s c tri hb hs
    rw [← sumP_eval] at hne
    obtain ⟨i, h1, h2⟩ := low_deg hp (sumP_inv R hY.1 b) hb0 (sumP_hom R Y b) hne
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, h1⟩, h2⟩
  have sg : ∀ {Y : Finset VV}, Stab R Y → Sgn Y → ((Odd (eH cs D H)) → (∃ j ∈ Iset (FE cs D H) p, Odd (d j)) → eH cs D H ∣ m - 1) → Concl (Iset (FE cs D H) p) d (eH cs D H) m n h := fun {Y} hY hS hodd => by
    have tri : ∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ (True ∧ y' = -y) ∨ ⟪y, y'⟫ = 0 := fun y hy y' hy' => by
      rcases hS.2.2 y hy y' hy' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨trivial, h⟩)
      · exact Or.inr (Or.inr h)
    rcases Nat.even_or_odd (eH cs D H) with he | he
    · obtain ⟨i, hi, hle⟩ := low hY True 0 tri e0 dvd_rfl fun _ => he
      exact arith h3 hdp hed hm hi (Or.inl hle)
    · obtain ⟨i, hi, hle⟩ := low hY True 0 tri (b := 2 * eH cs D H) (by omega) (Dvd.intro_left _ rfl) fun _ => even_two_mul _
      exact arith h3 hdp hed hm hi (Or.inr ⟨he, hle, hodd he⟩)
  rcases hc with ⟨Y, c, hY, hc⟩ | ⟨Y, hY, hS, hv⟩ | ⟨Y, hY, hS, hv, hcard⟩
  · obtain ⟨i, hi, hle⟩ := low hY False c (fun y hy y' hy' => by
      by_cases h1 : y' = y
      · exact Or.inl h1
      · exact Or.inr (Or.inr (hc y hy y' hy' (Ne.symm h1)))) e0 dvd_rfl fun h => h.elim
    exact arith h3 hdp hed hm hi (Or.inl hle)
  · refine sg hY hS fun _ ⟨j, hj, hjo⟩ => ?_
    exfalso
    obtain ⟨x, hx, hne⟩ := (Finset.mem_filter.1 hj).2
    refine hne (odd_zero R hp hY hS 0 (fun y hy _ _ => ?_) (T_zero R x) hjo)
    obtain ⟨v, h1, h2⟩ := hv y hy
    exact ⟨v, h1, fun z hz a1 a2 _ _ => h2 z hz (((hS.2.2 y hy z hz).resolve_left a1).resolve_left a2)⟩
  · refine sg hY hS fun ho ⟨j, hj, hjo⟩ => ?_
    obtain ⟨x, hx, hne⟩ := (Finset.mem_filter.1 hj).2
    have hT : ∀ y1 ∈ Y, T R y1 x ≠ 0 := fun y1 hy1 h0 => hne (odd_zero R hp hY hS y1 (fun y hy b1 b2 => by
      obtain ⟨v, h1, h2, h4⟩ := hv y hy y1 hy1 (((hS.2.2 y1 hy1 y hy).resolve_left b1).resolve_left b2 |> fun h => by rw [real_inner_comm]; exact h)
      exact ⟨v, h1, fun z hz a1 a2 a3 a4 => h4 z hz (((hS.2.2 y hy z hz).resolve_left a1).resolve_left a2) (((hS.2.2 y1 hy1 z hz).resolve_left a3).resolve_left a4)⟩) h0 hjo)
    have h5 : ∏ y ∈ Y, T R (R.f g0.1 y) x = ∏ y ∈ Y, T R y x := Finset.prod_bij' (fun y _ => R.f g0.1 y) (fun y _ => R.f g0.1⁻¹ y) (fun y hy => hY.1 _ y hy) (fun y hy => hY.1 _ y hy) (fun y _ => f_inv' R _ y) (fun y _ => f_inv R _ y) fun y _ => rfl
    have h6 : ∏ y ∈ Y, T R (R.f g0.1 y) x = zc g0 ^ Y.card * ∏ y ∈ Y, T R y x := by
      rw [Finset.prod_congr rfl fun y _ => T_FE R hx hg0 y, Finset.prod_mul_distrib, Finset.prod_const]; rfl
    have h7 : zc g0 ^ Y.card = 1 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 hT) ((h6.symm.trans h5).trans (one_mul _).symm)
    have h8 := hz0.dvd_of_pow_eq_one _ h7
    rw [hcard] at h8
    have eD : eH cs D H ∣ m * h + 2 := by have := eD; exact this.trans (dvd_of_eq hDm)
    have h9 : eH cs D H ∣ 2 * (m - 1) := by
      have h10 : m * (h + 2) = (m * h + 2) + 2 * (m - 1) := by obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; simp; ring
      exact (Nat.dvd_add_right eD).1 (h10 ▸ h8.mul_left m)
    exact ho.coprime_two_right.dvd_of_dvd_mul_left h9

/-- `2 dim E ≤ n` for a space that is not real -/
theorem dim_le (hD : 0 < D) (h3 : 3 ≤ eH cs D H) : 2 * Module.finrank ℂ (FE cs D H) ≤ Fintype.card B := by
  obtain ⟨-, -, -, g, hg, hz⟩ := gen (cs := cs) (H := H) hD
  have hc : (starRingEnd ℂ) (zc g) ≠ zc g := fun h => by
    have h1 : zc g ^ 2 = 1 := by
      have h2 : ‖zc g‖ = 1 := hz.norm'_eq_one (by omega)
      have h4 := Complex.mul_conj (zc g)
      rw [h, Complex.normSq_eq_norm_sq, h2] at h4
      rw [sq, h4]; norm_num
    have := Nat.le_of_dvd (by norm_num) (hz.dvd_of_pow_eq_one _ h1); omega
  let E := FE cs D H
  let E' : Submodule ℂ XX :=
    { carrier := {x | MILROT.cjv x ∈ E}
      add_mem' := fun {a b} ha hb => by
        have : MILROT.cjv (a + b) = MILROT.cjv a + MILROT.cjv b := funext fun i => map_add _ _ _
        show MILROT.cjv (a + b) ∈ E; rw [this]; exact E.add_mem ha hb
      zero_mem' := by
        have : MILROT.cjv (0 : XX) = 0 := funext fun i => map_zero _
        show MILROT.cjv 0 ∈ E; rw [this]; exact E.zero_mem
      smul_mem' := fun c x hx => by show MILROT.cjv (c • x) ∈ E; rw [MILROT.cjv_smul]; exact E.smul_mem _ hx }
  let j : E ≃+ E' :=
    { toFun := fun x => ⟨MILROT.cjv x.1, by show MILROT.cjv (MILROT.cjv x.1) ∈ E; rw [MILROT.cjv_cjv]; exact x.2⟩
      invFun := fun x => ⟨MILROT.cjv x.1, x.2⟩
      left_inv := fun x => Subtype.ext (MILROT.cjv_cjv _)
      right_inv := fun x => Subtype.ext (MILROT.cjv_cjv _)
      map_add' := fun a b => Subtype.ext (funext fun i => map_add _ _ _) }
  have h1 : Module.finrank ℂ E = Module.finrank ℂ E' := by
    have := rank_eq_of_equiv_equiv (starRingEnd ℂ) j (starRingAut (R := ℂ)).bijective fun r x => Subtype.ext (MILROT.cjv_smul _ _)
    exact congrArg Cardinal.toNat this
  have h2 : Disjoint E E' := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have a1 := mem_FE hx hg
    have a2 := congrArg MILROT.cjv (mem_FE (x := MILROT.cjv x) hx' hg)
    rw [MILROT.cjv_smul, MILROT.cjv_W, MILROT.cjv_cjv] at a2
    have a3 : zc g • LINEZ.gC cs g.1 x = (starRingEnd ℂ) (zc g) • LINEZ.gC cs g.1 x := a1.trans a2.symm
    have a4 : (zc g - (starRingEnd ℂ) (zc g)) • LINEZ.gC cs g.1 x = 0 := by rw [sub_smul, a3, sub_self]
    have a5 := (smul_eq_zero.1 a4).resolve_left (sub_ne_zero.2 (Ne.symm hc))
    rw [a5, smul_zero] at a1; exact a1.symm
  have h4 := Submodule.finrank_add_finrank_le_of_disjoint h2
  rw [Module.finrank_pi, ← h1] at h4
  show 2 * Module.finrank ℂ E ≤ _
  omega

end DegC

end
