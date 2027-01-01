/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OddZero
public import Library.MilnorTools.GcdEqOneOfDvdTwo
public import Library.MilnorTools.ReflApp

@[expose] public section

/-!
# The degrees that occur on a stratum

HAND PROOF. Let `m ≥ 3` be odd, let `H` be a subgroup of `W × μ_(mh+2)` whose fixed space has dimension at least `3` and is not stable under conjugation, let `e` be the order of the group of the scalars of `H`, and let `I` be the set of the basic invariants that are not `0` on the fixed space. The claim (`degrees`) is that `e ≥ 3` divides the degrees in
`I`, that `I` has at least three elements, and that the least degree in `I` is the greatest common divisor `g` of these degrees or `2g`, with further conditions in the second case. (1) The first two statements are general facts on regular invariants, and the rank is at least `6`. (2) A dichotomy on the root system (imported) gives coordinates in which `W` acts by permutations or signed
permutations, or a radial case with `h(10 - n) = 6n + 12`. With coordinates the claim is checked on explicit invariants (`coords`). (3) In the radial case the laws on the degrees leave `(n, h) = (6, 12), (7, 18), (8, 30), (9, 66)`. All numbers prime to `h` are exponents (`units_occur`). With the bounds on the dimension this leaves only `n = 8`,
`h = 30`, `e = 4`, and the degrees are `2, 8, 12, 14, 18, 20, 24, 30` (`numbers`). (4) In that case an element of `W` has a full eigenspace for `±i`, so it acts as a complex structure `J` (`cplx`). A count of roots gives a root orthogonal to a given root and to its image (`two_perp`), so there is a point of the fixed space over a root (`point`). There the sum
of the eighth powers of the roots is not `0`: the values are `(u - μv)^8` with `u, v` in `{1, 0, -1}`, all real and not negative (`oct`). So an invariant of degree at most `8` is not `0` on the fixed space, and the degrees divisible by `4` finish the proof (`fin8`).

FIDELITY. This is a support file; it states no printed result by itself. The case `n = 8` comes out of the numerical laws; the classification of the finite reflection groups is not used.
-/

set_option autoImplicit false


noncomputable section

namespace DegF

open scoped RealInnerProductSpace

open Classical F1 F16 C86 DegR DegG DegM DegP DegC

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (R : C86.Rlz cs (Fintype.card B))

local notation "VV" => EuclideanSpace ℝ (Fin (Fintype.card B))

local notation "XX" => B → ℂ

section Num

open L101MS

variable {n h : ℕ} {d : Fin n → ℕ}

/-- all numbers prime to `h` are exponents -/
theorem units_occur (hh : 2 ≤ h) (h2 : ∀ i, 2 ≤ d i) (hle : ∀ i, d i ≤ h) {l : Fin n} (hl : d l = h) (hl' : ∀ j, j ≠ l → d j < h) {i2 : Fin n} (hi : d i2 = 2) (hi' : ∀ j, d j = 2 → j = i2) (LQ : LawQ d)
    {u : ℕ} (hu : u.Coprime h) (hlt : u < h) : ∃ i, d i = u + 1 := by
  have hA : aN d h = 1 := by
    rw [aN, Finset.card_eq_one]
    refine ⟨l, Finset.ext fun j => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hj => ?_, fun hj => ⟨Finset.mem_univ _, by rw [hj, hl]⟩⟩
    by_contra hne
    exact absurd (Nat.le_of_dvd (by have := h2 j; omega) hj.2) (not_le.2 (hl' j hne))
  have hB : bN d h = 1 := by
    rw [bN, Finset.card_eq_one]
    refine ⟨i2, Finset.ext fun j => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun hj => hi' j ?_, fun hj => ⟨Finset.mem_univ _, by rw [hj, hi]; simp⟩⟩
    have h3 := Nat.eq_zero_of_dvd_of_lt hj.2 (by have := hle j; have := h2 j; omega)
    have := h2 j; omega
  have h1 := LQ h hh (hA.trans hB.symm) (-ZMod.unitOfCoprime u hu) (-1)
  have e1 : ((-ZMod.unitOfCoprime u hu : (ZMod h)ˣ) : ZMod h) * (-1) = (u : ZMod h) := by
    rw [Units.val_neg, ZMod.coe_unitOfCoprime]; ring
  rw [e1] at h1
  have h3 : 0 < cN d h (-1) := Finset.card_pos.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [hl, Nat.cast_sub (by omega), ZMod.natCast_self]; simp⟩⟩
  rw [← h1] at h3
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h3
  have h4 := (Finset.mem_filter.1 hi).2
  rw [ZMod.natCast_eq_natCast_iff] at h4
  have := h2 i; have := hle i
  have := Nat.ModEq.eq_of_lt_of_lt h4 (by omega) hlt
  exact ⟨i, by omega⟩

/-- the numbers of the radial case -/
theorem numbers {e m s : ℕ} (hn : 6 ≤ n) (hh : (h : ℝ) * (10 - n) = 6 * n + 12) (hs : 3 ≤ s) (he : 3 ≤ e) (hse : s * e.totient ≤ n) (hem : e ∣ m * h + 2) (hm : Odd m)
    (h2 : ∀ i, 2 ≤ d i) (hle : ∀ i, d i ≤ h) {l : Fin n} (hl : d l = h) (hl' : ∀ j, j ≠ l → d j < h) {i2 : Fin n} (hi : d i2 = 2) (hi' : ∀ j, d j = 2 → j = i2) (LQ : LawQ d)
    (hdual : ∃ σ : Equiv.Perm (Fin n), ∀ i, d i + d (σ i) = h + 2) {I : Finset (Fin n)} (hI : ∀ i ∈ I, e ∣ d i) (hc : 3 ≤ I.card) :
    e = 4 ∧ n = 8 ∧ h = 30 ∧ Function.Injective d ∧ (Finset.univ.image d = {2, 8, 12, 14, 18, 20, 24, 30}) := by
  have hn9 : n ≤ 9 := by
    by_contra hc
    have h1 : (10 : ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
    have h3 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    nlinarith
  have hU := fun {u : ℕ} => units_occur (u := u) (by rw [← hl]; exact h2 l) h2 hle hl hl' hi hi' LQ
  have hcase : (n = 6 ∧ h = 12) ∨ (n = 7 ∧ h = 18) ∨ (n = 8 ∧ h = 30) ∨ (n = 9 ∧ h = 66) := by
    obtain rfl | rfl | rfl | rfl : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    · left; refine ⟨rfl, ?_⟩; have : (h : ℝ) = (12 : ℕ) := by push_cast at hh ⊢; linarith
      exact_mod_cast this
    · right; left; refine ⟨rfl, ?_⟩; have : (h : ℝ) = (18 : ℕ) := by push_cast at hh ⊢; linarith
      exact_mod_cast this
    · right; right; left; refine ⟨rfl, ?_⟩; have : (h : ℝ) = (30 : ℕ) := by push_cast at hh ⊢; linarith
      exact_mod_cast this
    · right; right; right; refine ⟨rfl, ?_⟩; have : (h : ℝ) = (66 : ℕ) := by push_cast at hh ⊢; linarith
      exact_mod_cast this
  have h3h : 3 ∣ h := by rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have h3e : ¬ 3 ∣ e := fun h3 => by
    have h5 : 3 ∣ m * h + 2 := h3.trans hem
    have h6 : 3 ∣ m * h := h3h.mul_left m
    omega
  have e4 : e = 4 := by
    by_contra hne
    have := L101EIG.tot4 he h3e hne
    nlinarith
  subst e4
  obtain ⟨k, rfl⟩ := hm
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · exfalso
    obtain ⟨a2, b2⟩ := hU (u := 1) (by norm_num) (by norm_num)
    obtain ⟨a6, b6⟩ := hU (u := 5) (by norm_num) (by norm_num)
    obtain ⟨a8, b8⟩ := hU (u := 7) (by norm_num) (by norm_num)
    obtain ⟨a12, b12⟩ := hU (u := 11) (by norm_num) (by norm_num)
    obtain ⟨a14, b14⟩ := hU (u := 13) (by norm_num) (by norm_num)
    obtain ⟨a18, b18⟩ := hU (u := 17) (by norm_num) (by norm_num)
    have ne : ∀ {a b : Fin 7}, d a ≠ d b → a ≠ b := fun h e => h (by rw [e])
    let S : Finset (Fin 7) := {a2, a6, a8, a12, a14, a18}
    have m1 : a2 ∉ ({a6, a8, a12, a14, a18} : Finset (Fin 7)) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne (by omega), ne (by omega), ne (by omega), ne (by omega), ne (by omega)⟩
    have m2 : a6 ∉ ({a8, a12, a14, a18} : Finset (Fin 7)) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne (by omega), ne (by omega), ne (by omega), ne (by omega)⟩
    have m3 : a8 ∉ ({a12, a14, a18} : Finset (Fin 7)) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne (by omega), ne (by omega), ne (by omega)⟩
    have m4 : a12 ∉ ({a14, a18} : Finset (Fin 7)) := by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ne (by omega), ne (by omega)⟩
    have m5 : a14 ∉ ({a18} : Finset (Fin 7)) := by simp only [Finset.mem_singleton]; exact ne (by omega)
    have cS : S.card = 6 := by
      simp only [S]
      rw [Finset.card_insert_of_notMem m1, Finset.card_insert_of_notMem m2, Finset.card_insert_of_notMem m3, Finset.card_insert_of_notMem m4, Finset.card_insert_of_notMem m5, Finset.card_singleton]
    have sS : ∑ i ∈ S, d i = 60 := by
      simp only [S]
      rw [Finset.sum_insert m1, Finset.sum_insert m2, Finset.sum_insert m3, Finset.sum_insert m4, Finset.sum_insert m5, Finset.sum_singleton]; omega
    have cC : Sᶜ.card = 1 := by rw [Finset.card_compl, cS]; rfl
    obtain ⟨k0, hk0⟩ := Finset.card_eq_one.1 cC
    obtain ⟨σ, hσ⟩ := hdual
    have t1 : ∑ i, d i + ∑ i, d (σ i) = 140 := by rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hσ i]; simp
    rw [Equiv.sum_comp σ d] at t1
    have t2 := Finset.sum_add_sum_compl S d
    rw [sS, hk0, Finset.sum_singleton] at t2
    have t3 : I ⊆ {a8, a12} := fun i hiI => by
      have h4 := hI i hiI
      by_cases hiS : i ∈ S
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS ⊢
        rcases hiS with rfl | rfl | rfl | rfl | rfl | rfl <;> first | (left; rfl) | (right; rfl) | (exfalso; omega)
      · have : i ∈ Sᶜ := Finset.mem_compl.2 hiS
        rw [hk0, Finset.mem_singleton] at this
        rw [this] at h4; omega
    have := (Finset.card_le_card t3).trans Finset.card_le_two
    omega
  · have hsub : ({2, 8, 12, 14, 18, 20, 24, 30} : Finset ℕ) ⊆ Finset.univ.image d := fun x hx => by
      have key : ∀ u : ℕ, u.Coprime 30 → u < 30 → u + 1 ∈ Finset.univ.image d := fun u h5 h6 => by
        obtain ⟨i, hi⟩ := hU h5 h6; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact key 1 (by norm_num) (by norm_num)
      · exact key 7 (by norm_num) (by norm_num)
      · exact key 11 (by norm_num) (by norm_num)
      · exact key 13 (by norm_num) (by norm_num)
      · exact key 17 (by norm_num) (by norm_num)
      · exact key 19 (by norm_num) (by norm_num)
      · exact key 23 (by norm_num) (by norm_num)
      · exact key 29 (by norm_num) (by norm_num)
    have c8 : ({2, 8, 12, 14, 18, 20, 24, 30} : Finset ℕ).card = 8 := by decide
    have hle8 : (Finset.univ.image d).card ≤ 8 := Finset.card_image_le.trans (by simp)
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [c8]; exact hle8)
    refine ⟨rfl, rfl, rfl, ?_, heq.symm⟩
    have h7 : (Finset.univ.image d).card = (Finset.univ : Finset (Fin 8)).card := by rw [← heq, c8]; simp
    have h8 := Finset.card_image_iff.1 h7
    exact fun a b hab => h8 (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  · exfalso
    have hsub : ((Finset.range 66).filter fun u => u.Coprime 66).image (· + 1) ⊆ Finset.univ.image d := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hu
      obtain ⟨i, hi⟩ := hU h6 (Finset.mem_range.1 h5)
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    have h7 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have h8 : (((Finset.range 66).filter fun u => u.Coprime 66).image (· + 1)).card = 20 := by decide +kernel
    rw [h8] at h7; simp at h7

/-- the conclusion at `n = 8`, `h = 30` -/
theorem fin8 {m : ℕ} {d : Fin n → ℕ} (hinj : Function.Injective d) (himg : Finset.univ.image d = {2, 8, 12, 14, 18, 20, 24, 30}) {I : Finset (Fin n)} (hI : ∀ i ∈ I, 4 ∣ d i) (hc : 3 ≤ I.card) {i} (hi : i ∈ I) (h8 : d i ≤ 8) : Concl I d 4 m 8 30 := by
  have hv : ∀ j ∈ I, d j = 8 ∨ d j = 12 ∨ d j = 20 ∨ d j = 24 := fun j hj => by
    have h1 : d j ∈ Finset.univ.image d := Finset.mem_image_of_mem d (Finset.mem_univ j)
    have h2 := hI j hj
    rw [himg] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
  have hi8 : d i = 8 := by have := hv i hi; omega
  have hex : ∃ j ∈ I, d j = 12 ∨ d j = 20 := by
    by_contra hcc
    push Not at hcc
    have h1 : I.image d ⊆ {8, 24} := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have := hv j hj; have := hcc j hj
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    rw [Finset.card_image_of_injective _ hinj] at h2; omega
  obtain ⟨j, hj, hj1⟩ := hex
  have hg1 : 4 ∣ I.gcd d := Finset.dvd_gcd hI
  have hg2 : I.gcd d ∣ 8 := hi8 ▸ Finset.gcd_dvd hi
  have hg3 : I.gcd d ∣ d j := Finset.gcd_dvd hj
  have hg4 : I.gcd d ∣ 4 := by
    rcases hj1 with h | h <;> rw [h] at hg3
    · have := Nat.dvd_gcd hg2 hg3; exact this
    · have := Nat.dvd_gcd hg2 hg3; exact this
  have hg : I.gcd d = 4 := Nat.dvd_antisymm hg4 hg1
  refine ⟨i, hi, fun k hk => by have := hv k hk; omega, Or.inr (by omega), fun _ => ⟨Or.inr ⟨rfl, rfl, rfl, hg⟩, fun _ => ?_⟩⟩
  rw [hg]; exact ⟨by norm_num, by decide⟩

end Num

theorem tot_le {Y : Finset VV} (hR : RS Y) (hY : ∀ i, Real.sqrt 2 • av R i ∈ Y) {μ : ℂ} {e : ℕ} (he : 0 < e) (hμ : IsPrimitiveRoot μ e) (w : W) : Module.finrank ℂ (Eg (cs := cs) μ w) * e.totient ≤ Fintype.card B := by
  have hvv : ∀ i j, ⟪Real.sqrt 2 • av R i, Real.sqrt 2 • av R j⟫ = 2 * ⟪av R i, av R j⟫ := fun i j => by
    simp only [inner_smul_left, inner_smul_right, conj_trivial]; rw [← mul_assoc, (Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2))]
  have h0 : ∀ i j, ∃ k : ℤ, (k : ℝ) = 2 * -Real.cos (Real.pi / M i j) := fun i j => by
    obtain ⟨k, hk⟩ := hR.int _ (hY i) _ (hY j)
    rw [hvv, av_inner] at hk; exact ⟨k, hk.symm⟩
  choose C hC using h0
  have hCart : L101EIG.IsCart M (Matrix.of C) := by
    refine ⟨?_, fun i => ?_, hC⟩
    · ext i j
      have : (C j i : ℝ) = C i j := by rw [hC, hC, M.symmetric]
      exact_mod_cast this
    · have : (C i i : ℝ) = (2 : ℤ) := by rw [hC, M.diagonal]; simp
      exact_mod_cast this
  obtain ⟨A, hA, -⟩ := L101EIG.int_mat cs hCart w
  have h1 : C86.mC cs w = A.map (Int.castRingHom ℂ) := by
    have : C86.mR cs w = A.map (Int.castRingHom ℝ) := hA
    rw [C86.mC, this]; ext i j; simp
  refine (L101EIG.tot_mul he hμ A ?_).2
  have h2 : Eg (cs := cs) μ w = Module.End.eigenspace (Matrix.toLin' (A.map (Int.castRingHom ℂ))) μ := by
    ext x
    rw [mem_Eg, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, ← h1, mC_gC]
  rw [h2]
  have h3 := LinearMap.finrank_eigenspace_le (Matrix.toLin' (A.map (Int.castRingHom ℂ))) μ
  rwa [Matrix.charpoly_toLin'] at h3

/-- the conjugate space -/
theorem conj_space (E : Submodule ℂ XX) : ∃ E' : Submodule ℂ XX, (∀ x, x ∈ E' ↔ MILROT.cjv x ∈ E) ∧ Module.finrank ℂ E' = Module.finrank ℂ E := by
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
  refine ⟨E', fun x => Iff.rfl, ?_⟩
  have := rank_eq_of_equiv_equiv (starRingEnd ℂ) j (starRingAut (R := ℂ)).bijective fun r x => Subtype.ext (MILROT.cjv_smul _ _)
  exact (congrArg Cardinal.toNat this).symm

theorem vec_inj {a b : VV} (h : vec R a = vec R b) : a = b := ext_inner_left ℝ fun y => by
  have := congrArg (T R y) h
  rw [T_vec, T_vec] at this; exact_mod_cast this

/-- an eigenspace of half the dimension for `±i` gives a complex structure -/
theorem cplx {μ : ℂ} (hμ : μ ^ 2 = -1) {J : W} (hJ : Fintype.card B ≤ 2 * Module.finrank ℂ (Eg (cs := cs) μ J)) (y : VV) : R.f J (R.f J y) = -y := by
  have hcμ : (starRingEnd ℂ) μ = -μ := by
    have h1 : (μ - Complex.I) * (μ + Complex.I) = 0 := by linear_combination hμ - Complex.I_sq
    rcases mul_eq_zero.1 h1 with h | h
    · rw [sub_eq_zero.1 h, Complex.conj_I]
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_I]
  have hμ0 : μ ≠ 0 := by rintro rfl; norm_num at hμ
  obtain ⟨E', h1, h2⟩ := conj_space (Eg (cs := cs) μ J)
  have h3 : ∀ x ∈ E', LINEZ.gC cs J x = (-μ) • x := fun x hx => by
    have h4 := congrArg MILROT.cjv (mem_Eg.1 ((h1 x).1 hx))
    rwa [MILROT.cjv_W, MILROT.cjv_smul, MILROT.cjv_cjv, hcμ] at h4
  have h4 : Disjoint (Eg (cs := cs) μ J) E' := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have h5 : (2 * μ) • x = 0 := by
      have := (mem_Eg.1 hx).symm.trans (h3 x hx')
      rw [neg_smul] at this
      rw [mul_smul, two_smul]; nth_rewrite 1 [this]; simp
    exact (smul_eq_zero.1 h5).resolve_left (mul_ne_zero two_ne_zero hμ0)
  have h5 : Eg (cs := cs) μ J ⊔ E' = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h6 := Submodule.finrank_sup_add_finrank_inf_eq (Eg (cs := cs) μ J) E'
    rw [h4.eq_bot, finrank_bot] at h6
    have h7 := Submodule.finrank_le (Eg (cs := cs) μ J ⊔ E')
    rw [Module.finrank_pi] at h7 ⊢
    omega
  have h6 : ∀ x : XX, LINEZ.gC cs J (LINEZ.gC cs J x) = -x := fun x => by
    have hx : x ∈ Eg (cs := cs) μ J ⊔ E' := h5 ▸ trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, map_add, mem_Eg.1 ha, h3 b hb, map_smul, map_smul, mem_Eg.1 ha, h3 b hb, smul_smul, smul_smul]
    have e1 : μ * μ = -1 := by rw [← sq]; exact hμ
    have e2 : -μ * -μ = -1 := by rw [neg_mul_neg]; exact e1
    rw [e1, e2]; module
  refine vec_inj R ?_
  rw [← gC_vec, ← gC_vec, h6, vec, vec, map_neg, CLHREAL.cv_neg]

/-- the point of the eigenspace over a root -/
def pt (μ : ℂ) (J : W) (a : VV) : XX := vec R a + (-μ) • vec R (R.f J a)

theorem T_pt (μ : ℂ) (J : W) (a y : VV) : T R y (pt R μ J a) = (⟪y, a⟫ : ℝ) - μ * (⟪y, R.f J a⟫ : ℝ) := by
  rw [pt, map_add, map_smul, T_vec, T_vec, smul_eq_mul]; ring

section Oct

theorem pt_mem {μ : ℂ} (hμ : μ ^ 2 = -1) {J : W} (hJ : ∀ y : VV, R.f J (R.f J y) = -y) (a : VV) : pt R μ J a ∈ Eg (cs := cs) μ J := by
  rw [mem_Eg, pt, map_add, map_smul, gC_vec, gC_vec, hJ, smul_add, smul_smul]
  have e1 : μ * -μ = 1 := by linear_combination -hμ
  have e2 : vec R (-a) = -vec R a := by rw [vec, vec, map_neg, CLHREAL.cv_neg]
  rw [e1, e2]; module

theorem J_perp {J : W} (hJ : ∀ y : VV, R.f J (R.f J y) = -y) (a : VV) : ⟪a, R.f J a⟫ = 0 := by
  have h1 := (R.f J).inner_map_map a (R.f J a)
  rw [hJ, inner_neg_right, real_inner_comm] at h1; linarith

/-- the sum of the eighth powers is positive at the points over the roots -/
theorem oct {μ : ℂ} (hμ : μ ^ 2 = -1) {J : W} (hJ : ∀ y : VV, R.f J (R.f J y) = -y) {Y : Finset VV} (hR : RS Y) (hst : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y) {a : VV} (ha : a ∈ Y) : ∑ y ∈ Y, T R y (pt R μ J a) ^ 8 ≠ 0 := by
  have h1 : ∀ y ∈ Y, ∃ r : ℝ, 0 ≤ r ∧ T R y (pt R μ J a) ^ 8 = (r : ℂ) := fun y hy => by
    rw [T_pt]
    have b0 := J_perp R hJ a
    have key : ∀ (u v : ℝ), (u = 1 ∨ u = 0 ∨ u = -1) → (v = 1 ∨ v = 0 ∨ v = -1) → ∃ r : ℝ, 0 ≤ r ∧ ((u : ℂ) - μ * (v : ℂ)) ^ 8 = (r : ℂ) := fun u v hu hv => by
      have m4 : μ ^ 4 = 1 := by linear_combination (μ ^ 2 - 1) * hμ
      have m8 : μ ^ 8 = 1 := by linear_combination (μ ^ 4 + 1) * m4
      have q1 : (1 - μ) ^ 8 = 16 := by
        have : (1 - μ) ^ 2 = -2 * μ := by linear_combination hμ
        calc (1 - μ) ^ 8 = ((1 - μ) ^ 2) ^ 4 := by ring
          _ = 16 := by rw [this]; linear_combination 16 * m4
      have q2 : (1 + μ) ^ 8 = 16 := by
        have : (1 + μ) ^ 2 = 2 * μ := by linear_combination hμ
        calc (1 + μ) ^ 8 = ((1 + μ) ^ 2) ^ 4 := by ring
          _ = 16 := by rw [this]; linear_combination 16 * m4
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> push_cast
      · exact ⟨16, by norm_num, by push_cast; linear_combination q1⟩
      · exact ⟨1, by norm_num, by push_cast; ring⟩
      · exact ⟨16, by norm_num, by push_cast; linear_combination q2⟩
      · exact ⟨1, by norm_num, by push_cast; linear_combination m8⟩
      · exact ⟨0, le_rfl, by push_cast; ring⟩
      · exact ⟨1, by norm_num, by push_cast; linear_combination m8⟩
      · exact ⟨16, by norm_num, by push_cast; linear_combination q2⟩
      · exact ⟨1, by norm_num, by push_cast; ring⟩
      · exact ⟨16, by norm_num, by push_cast; linear_combination q1⟩
    have hJa := hst J a ha
    rcases hR.val hy ha with ⟨h2, h3⟩ | ⟨h2, h3⟩ | h2
    · rw [h2, ← h3, b0]; exact ⟨256, by norm_num, by push_cast; ring⟩
    · have : y = -a := by rw [h3, neg_neg]
      rw [h2, this, inner_neg_left, b0]; exact ⟨256, by norm_num, by push_cast; ring⟩
    · rcases hR.val hy hJa with ⟨h4, h5⟩ | ⟨h4, h5⟩ | h4
      · have : ⟪y, a⟫ = 0 := by rw [← h5, real_inner_comm]; exact b0
        rw [this, h4]; refine ⟨256, by norm_num, ?_⟩
        have m4 : μ ^ 4 = 1 := by linear_combination (μ ^ 2 - 1) * hμ
        push_cast; linear_combination 256 * (μ ^ 4 + 1) * m4
      · have h6 : y = -R.f J a := by rw [h5, neg_neg]
        have : ⟪y, a⟫ = 0 := by rw [h6, inner_neg_left, real_inner_comm, b0, neg_zero]
        rw [this, h4]; refine ⟨256, by norm_num, ?_⟩
        have m4 : μ ^ 4 = 1 := by linear_combination (μ ^ 2 - 1) * hμ
        push_cast; linear_combination 256 * (μ ^ 4 + 1) * m4
      · exact key _ _ h2 h4
  choose! r hr1 hr2 using h1
  rw [Finset.sum_congr rfl hr2, ← Complex.ofReal_sum]
  have h2 : r a = 256 := by
    have h3 := hr2 a ha
    rw [T_pt, J_perp R hJ a, hR.two a ha] at h3
    have : ((256 : ℝ) : ℂ) = (r a : ℂ) := by rw [← h3]; push_cast; ring
    exact (Complex.ofReal_injective this).symm
  have h3 : 0 < ∑ y ∈ Y, r y := Finset.sum_pos' hr1 ⟨a, ha, by rw [h2]; norm_num⟩
  exact_mod_cast h3.ne'

/-- a root orthogonal to a root and to its image -/
theorem two_perp {J : W} (hJ : ∀ y : VV, R.f J (R.f J y) = -y) {Y : Finset VV} (hR : RS Y) (hst : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y) {h : ℕ} (hc : Y.card = 8 * h) (h2 : ∀ x, ∑ β ∈ Y, ⟪β, x⟫ ^ 2 = 2 * (h : ℝ) * ⟪x, x⟫) {a : VV} (ha : a ∈ Y) :
    ∃ b ∈ Y, ⟪a, b⟫ = 0 ∧ ⟪a, R.f J b⟫ = 0 := by
  by_contra hcon
  push Not at hcon
  have haa := hR.two a ha
  have hJaa : ⟪R.f J a, R.f J a⟫ = 2 := by rw [(R.f J).inner_map_map]; exact haa
  have h3 : ∑ β ∈ Y, (⟪β, a⟫ ^ 2 + ⟪β, R.f J a⟫ ^ 2) = 8 * h := by
    rw [Finset.sum_add_distrib, h2, h2, haa, hJaa]; ring
  have h4 : ∀ β ∈ Y, (1 : ℝ) + (if β = a then 3 else 0) ≤ ⟪β, a⟫ ^ 2 + ⟪β, R.f J a⟫ ^ 2 := fun β hβ => by
    split_ifs with h5
    · rw [h5, haa]; nlinarith [sq_nonneg ⟪a, R.f J a⟫]
    · rw [add_zero]
      obtain ⟨k, hk⟩ := hR.int β hβ a ha
      obtain ⟨l, hl⟩ := hR.int β hβ _ (hst J a ha)
      have h6 : k ≠ 0 ∨ l ≠ 0 := by
        by_contra h7
        rw [not_or, not_not, not_not] at h7
        refine hcon β hβ (by rw [real_inner_comm, hk, h7.1]; norm_num) ?_
        have h8 := (R.f J).inner_map_map a (R.f J β)
        rw [hJ, inner_neg_right, real_inner_comm, hl, h7.2] at h8
        rw [← h8]; norm_num
      rw [hk, hl]
      have h7 : 1 ≤ k ^ 2 + l ^ 2 := by
        rcases h6 with h6 | h6
        · have := Int.one_le_abs h6; nlinarith [sq_abs k, sq_nonneg l]
        · have := Int.one_le_abs h6; nlinarith [sq_abs l, sq_nonneg k]
      exact_mod_cast h7
  have h5 := Finset.sum_le_sum h4
  rw [h3, Finset.sum_add_distrib, Finset.sum_ite_eq' Y a, if_pos ha, Finset.sum_const, nsmul_eq_mul, hc] at h5
  push_cast at h5; linarith

end Oct

variable {D : ℕ} {H : Subgroup (MILROT.GG cs D)} {p : Fin (Fintype.card B) → MvPolynomial B ℂ} {d : Fin (Fintype.card B) → ℕ}

/-- a point over a root in the fixed space -/
theorem point {Y : Finset VV} (hR : RS Y) (hst : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y) (hYa : ∀ i, Real.sqrt 2 • av R i ∈ Y) {h : ℕ} (hc : Y.card = 8 * h) (h2 : ∀ x, ∑ β ∈ Y, ⟪β, x⟫ ^ 2 = 2 * (h : ℝ) * ⟪x, x⟫)
    (hD : 0 < D) (hn : Fintype.card B = 8) (he : eH cs D H = 4) (h3 : 3 ≤ Module.finrank ℂ (FE cs D H)) (hp : BI cs p d) (h4 : (Finset.univ.filter fun i => 4 ∣ d i).card = 4) :
    ∃ x ∈ FE cs D H, ∑ y ∈ Y, T R y x ^ 8 ≠ 0 := by
  obtain ⟨-, -, hz1, g0, hg0, hz0⟩ := gen (cs := cs) (H := H) hD
  rw [he] at hz0 hz1
  set μ : ℂ := (zc g0)⁻¹ with hμd
  have hprim : IsPrimitiveRoot μ 4 := hz0.inv
  have hμ : μ ^ 2 = -1 := by
    have h5 : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by linear_combination hprim.pow_eq_one
    rcases mul_eq_zero.1 h5 with h6 | h6
    · have := Nat.le_of_dvd (by norm_num) (hprim.dvd_of_pow_eq_one 2 (sub_eq_zero.1 h6)); omega
    · exact eq_neg_of_add_eq_zero_left h6
  have hEg : FE cs D H ≤ Eg (cs := cs) μ g0.1 := fun x hx => by
    have h5 := mem_FE hx hg0
    rw [mem_Eg, hμd]
    have h6 : (zc g0)⁻¹ • (zc g0 • LINEZ.gC cs g0.1 x) = (zc g0)⁻¹ • x := congrArg _ h5
    rwa [smul_smul, inv_mul_cancel₀ (zc_ne g0), one_smul] at h6
  obtain ⟨J, hJ1, hJ2⟩ := big hp μ g0.1
  have h5 : (Finset.univ.filter fun i => μ ^ d i = 1).card = 4 := by
    rw [← h4]; congr 1; ext i
    rw [Finset.mem_filter, Finset.mem_filter, hprim.pow_eq_one_iff_dvd]
  rw [h5] at hJ2
  have hJ := cplx R hμ (J := J) (by rw [hn]; omega)
  have hEM : FE cs D H ≤ Eg (cs := cs) μ J := hEg.trans hJ1
  by_cases hEq : Eg (cs := cs) μ J ≤ FE cs D H
  · obtain ⟨a, ha⟩ := hR.ne
    exact ⟨pt R μ J a, hEq (pt_mem R hμ hJ a), oct R hμ hJ hR hst ha⟩
  obtain ⟨u, hu1, hu⟩ : ∃ u : W, u ≠ 1 ∧ ∀ x ∈ FE cs D H, LINEZ.gC cs u x = x := by
    by_contra hcon
    push Not at hcon
    refine hEq fun x hx g hg => ?_
    have hJk : ∀ (k : ℕ) (x : XX), x ∈ Eg (cs := cs) μ J → LINEZ.gC cs (J ^ k) x = μ ^ k • x := fun k x hx => by
      induction k with
      | zero => rw [pow_zero, pow_zero, LINEZ.gC_one, one_smul]
      | succ k ih => rw [pow_succ', LINEZ.gC_mul, ih, map_smul, mem_Eg.1 hx, smul_smul, pow_succ]
    obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one (ξ := (zc g)⁻¹) (by rw [inv_pow, hz1 g hg, inv_one])
    have h6 : (J ^ k)⁻¹ * g.1 = 1 := by
      by_contra hne
      obtain ⟨y, hy, hy2⟩ := hcon _ hne
      refine hy2 ?_
      have h7 : LINEZ.gC cs g.1 y = (zc g)⁻¹ • y := by
        have h8 : (zc g)⁻¹ • (zc g • LINEZ.gC cs g.1 y) = (zc g)⁻¹ • y := congrArg _ (mem_FE hy hg)
        rwa [smul_smul, inv_mul_cancel₀ (zc_ne g), one_smul] at h8
      rw [LINEZ.gC_mul, h7, ← hk, ← hJk k y (hEM hy), LINEZ.gC_inv]
    have h7 : g.1 = J ^ k := by rw [← mul_one (J ^ k), ← h6, mul_inv_cancel_left]
    rw [MILROT.gg_smul, h7, hJk k x hx, hk, smul_smul]
    show (zc g * (zc g)⁻¹) • x = x
    rw [mul_inv_cancel₀ (zc_ne g), one_smul]
  obtain ⟨v, i, hv⟩ := fix_root R hu1
  set a := R.f v (Real.sqrt 2 • av R i) with ha
  have haY : a ∈ Y := hst v _ (hYa i)
  have hTa : ∀ x ∈ FE cs D H, T R a x = 0 := fun x hx => by
    rw [ha, map_smul, T_smul, hv x (hu x hx), mul_zero]
  let N : Submodule ℂ XX := Eg (cs := cs) μ J ⊓ LinearMap.ker (T R a).toLinearMap
  have hEN : FE cs D H ≤ N := le_inf hEM fun x hx => hTa x hx
  have hNM : N < Eg (cs := cs) μ J := by
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    have h6 : pt R μ J a ∈ N := e ▸ pt_mem R hμ hJ a
    have h7 : T R a (pt R μ J a) = 0 := h6.2
    rw [T_pt, J_perp R hJ a, hR.two a haY] at h7; norm_num at h7
  have hdM : Module.finrank ℂ (Eg (cs := cs) μ J) ≤ 4 := by
    have h6 := tot_le R hR hYa (by norm_num) hprim J
    have h7 : Nat.totient 4 = 2 := by decide
    rw [h7, hn] at h6; omega
  have h6 := Submodule.finrank_lt_finrank_of_lt hNM
  have h7 : FE cs D H = N := Submodule.eq_of_le_of_finrank_le hEN (by omega)
  obtain ⟨b, hb, h8, h9⟩ := two_perp R hJ hR hst hc h2 haY
  refine ⟨pt R μ J b, ?_, oct R hμ hJ hR hst hb⟩
  rw [h7]
  refine ⟨pt_mem R hμ hJ b, ?_⟩
  show T R a (pt R μ J b) = 0
  rw [T_pt, h8, h9]; simp

set_option maxHeartbeats 1600000 in
/-- **The degree sentence** for every finite irreducible Coxeter group -/
theorem degrees : DegM.DEGREES := by
  intro B W _ _ _ _ M cs hirr χ m hm hmo H hs hreal p d hp
  haveI := Fintype.ofFinite W
  obtain ⟨R⟩ := C86.exists_real cs
  have hD : 0 < m * χ.order + 2 := by omega
  have h3 := e_ge hD hreal
  have hI : 3 ≤ (Iset (FE cs _ H) p).card := hs.trans (card_Iset hp _)
  have hed : ∀ i ∈ Iset (FE cs _ H) p, eH cs _ H ∣ d i := fun i hi => e_dvd hD hp hi
  have hdim := dim_le hD h3
  have hn : 6 ≤ Fintype.card B := by omega
  have hE : ∃ x ∈ FE cs _ H, x ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [(Submodule.eq_bot_iff _).2 hc, finrank_bot] at hs; omega
  refine ⟨h3, hI, Finset.dvd_gcd hed, ?_⟩
  show Concl (Iset (FE cs _ H) p) d (eH cs _ H) m (Fintype.card B) χ.order
  have hcase := cases R hirr χ hn
  by_cases hE8 : CE R χ.order
  swap
  · exact coords R hp hm rfl h3 hE (by
      rcases hcase with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact absurd h hE8) _
  obtain ⟨Y, hY, hR, hYc, hY2, hYa, hnum⟩ := hE8
  have hdeg : SIGROWS.DegreesOf cs d := ⟨p, hp⟩
  have hdeg : @SIGROWS.DegreesOf B W _ (fun a b => Classical.propDecidable (a = b)) _ M cs d := by convert hdeg
  obtain ⟨d2, ⟨i2, hi2, hi2'⟩, -, -, LQ⟩ := L101MS.laws_W cs hirr hdeg
  obtain ⟨l, hl, hl'⟩ := L101MS.max_deg hirr χ hdeg
  have hdual := L101MS.duality hirr χ d hdeg
  obtain ⟨-, heD, -, g0, hg0, hz0⟩ := gen (cs := cs) (H := H) hD
  have hEg : FE cs _ H ≤ Eg (cs := cs) (zc g0)⁻¹ g0.1 := fun x hx => by
    have h5 := mem_FE hx hg0
    rw [mem_Eg]
    have h6 : (zc g0)⁻¹ • (zc g0 • LINEZ.gC cs g0.1 x) = (zc g0)⁻¹ • x := congrArg _ h5
    rwa [smul_smul, inv_mul_cancel₀ (zc_ne g0), one_smul] at h6
  have htot : Module.finrank ℂ (FE cs _ H) * (eH cs _ H).totient ≤ Fintype.card B :=
    (Nat.mul_le_mul_right _ (Submodule.finrank_mono hEg)).trans (tot_le R hR hYa (by omega) hz0.inv g0.1)
  have hle : ∀ i, d i ≤ χ.order := fun j => by
    by_cases hj : j = l
    · rw [hj, hl]
    · exact (hl' j hj).le
  obtain ⟨e4, n8, h30, hinj, himg⟩ := numbers hn hnum hs h3 htot heD hmo d2 hle hl hl' hi2 hi2' (LQ (by omega)) hdual hed hI
  have hed4 : ∀ i ∈ Iset (FE cs _ H) p, 4 ∣ d i := fun i hi => by have := hed i hi; rwa [e4] at this
  have h44 : (Finset.univ.filter fun i => 4 ∣ d i).card = 4 := by
    rw [← Finset.card_image_of_injective _ hinj]
    have : (Finset.univ.filter fun i => 4 ∣ d i).image d = (Finset.univ.image d).filter (4 ∣ ·) := by rw [Finset.filter_image]
    rw [this, himg]; decide
  obtain ⟨x, hx, hne⟩ := point R hR hY.1 hYa (h := χ.order) (by rw [hYc, n8]) hY2 hD n8 e4 hs hp h44
  rw [← sumP_eval] at hne
  obtain ⟨i, h1, h2⟩ := low_deg hp (sumP_inv R hY.1 8) (by norm_num) (sumP_hom R Y 8) hne
  have hfin := fin8 (m := m) hinj himg hed4 hI (i := i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, h1⟩) h2
  have key : ∀ e n h : ℕ, e = 4 → n = 8 → h = 30 → Concl (Iset (FE cs _ H) p) d e m n h := fun e n h h1 h2 h3 => by subst h1 h2 h3; exact hfin
  exact key _ _ _ e4 n8 h30

end DegF

end
