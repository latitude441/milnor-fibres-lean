/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.CompMul
public import Library.MilnorSteps.ToDApply

@[expose] public section

/-!
# Forms with an `A₃` point from invariants, and general points

HAND PROOF. (1) `sel`: let the differentials of the `U_l`, `l ∈ S`, at `x` be 0 on `x`, and let them span the dual space together with one covector `w` with `w(x) ≠ 0`. Extend a given independent part to a basis of their span. This span is the space of all covectors that are 0 on `x`, so the basis has `s - 1` members. (2) `F1`, `F2`: let `s - 1` of the forms `U_l`, all 0 at `x`, have independent differentials. The form `U_0² A + U_0 U_1² B + ∑ U_l² c_l`, or
`U_0 U_2 A + U_0 U_1² B + U_2 U_1² C + ∑ U_l² c_l`, with coefficients that are not 0 at `x`, has an `A₃` point at `x` (`form1`, `form2`). It is homogeneous of degree `D` if the coefficients have the right degrees, and such coefficients exist by hypothesis. (3) `gp_ex`: a general point `x` exists: finitely many polynomials that are not 0 have a common point where none is 0. Among them are, for each set of the `p_i` with 0 as the only common zero, a minor that shows that their differentials span.
(4) `mo_ex`: each number in the semigroup of the degrees is the degree of a monomial in the `p_i` that is not 0 at `x`. (5) `mono_span`: a form of degree `n` in `ℂ[p]` is a combination of monomials of degree `n`: take the homogeneous part of each term. (6) `dvd_deg`: an irreducible form has no divisor of another positive degree. (7) `prop_at`: if `P - cQ` and its differential are 0 at `x`, all wronskians `Q ∂P - P ∂Q` are 0 at `x`, so by the hypothesis on `x` they are 0 as polynomials, and `P` is a multiple of `Q`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open MvPolynomial Matrix

variable {s : ℕ}

/-- `R` contains a form of degree `D` with an `A₃` point at `ℂx` -/
def A3Form (R : Subalgebra ℂ (PS s)) (D : ℕ) (x : Fin s → ℂ) : Prop := ∃ F ∈ R, F.IsHomogeneous D ∧ IsA3At (fun y : Fin s → ℂ => eval y F) x

section sel

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

/-- selection of a basis of the covectors that vanish on the line -/
theorem sel (U : Λ → PS s) {x w : Fin s → ℂ} (S A : Set Λ) (hUx : ∀ l ∈ S, gr (U l) x ⬝ᵥ x = 0) (hw : w ⬝ᵥ x ≠ 0)
    (hsp : ⊤ ≤ Submodule.span ℂ ((fun l => gr (U l) x) '' S ∪ {w})) (hA : A ⊆ S) (hli : LinearIndepOn ℂ (fun l => gr (U l) x) A) :
    ∃ τ : Finset Λ, A ⊆ (τ : Set Λ) ∧ (τ : Set Λ) ⊆ S ∧ LinearIndepOn ℂ (fun l => gr (U l) x) (τ : Set Λ) ∧ τ.card + 1 = s := by
  classical
  obtain ⟨b, hbS, hAb, hspb, hlb⟩ := exists_linearIndepOn_extension hli hA
  have hx : x ≠ 0 := fun h => hw (by rw [h, dotProduct_zero])
  let φ : (Fin s → ℂ) →ₗ[ℂ] ℂ := LinearMap.flip (dotProductBilin ℂ ℂ) x
  have hφ : ∀ v, φ v = v ⬝ᵥ x := fun v => rfl
  have h1 : Submodule.span ℂ ((fun l => gr (U l) x) '' b) = LinearMap.ker φ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, hl, rfl⟩
      exact hUx l (hbS hl)
    · intro v hv
      have h2 : v ∈ Submodule.span ℂ ((fun l => gr (U l) x) '' S ∪ {w}) := hsp Submodule.mem_top
      rw [Submodule.span_union, Submodule.mem_sup] at h2
      obtain ⟨a, ha, c, hc, rfl⟩ := h2
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hc
      have h3 : a ∈ Submodule.span ℂ ((fun l => gr (U l) x) '' b) := (Submodule.span_le.2 hspb) ha
      have h4 : φ a = 0 := by
        have : Submodule.span ℂ ((fun l => gr (U l) x) '' b) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]
          rintro _ ⟨l, hl, rfl⟩
          exact hUx l (hbS hl)
        exact this h3
      have h5 : φ (a + r • w) = 0 := hv
      rw [map_add, h4, zero_add, map_smul, smul_eq_mul, hφ] at h5
      rw [(mul_eq_zero.1 h5).resolve_right hw, zero_smul, add_zero]
      exact h3
  have h2 : Module.finrank ℂ (LinearMap.ker φ) + 1 = s := by
    have h3 := LinearMap.finrank_range_add_finrank_ker φ
    have h4 : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective fun h => hw (by rw [← hφ, h]; rfl))
    rw [h4, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h3
    omega
  refine ⟨b.toFinset, by simpa using hAb, by simpa using hbS, by simpa using hlb, ?_⟩
  rw [← h2, ← h1]
  have h3 := finrank_span_set_eq_card (R := ℂ) (s := (fun l => gr (U l) x) '' b) hlb.id_image
  rw [h3, Set.toFinset_image, Finset.card_image_of_injOn]
  rw [Set.coe_toFinset]
  exact hlb.injOn

variable (R : Subalgebra ℂ (PS s)) (Mo : ℕ → Prop) {x : Fin s → ℂ} (hMo : ∀ n, Mo n → ∃ A ∈ R, A.IsHomogeneous n ∧ eval x A ≠ 0)

/-- `D - k` is an allowed degree -/
def Al (Mo : ℕ → Prop) (D k : ℕ) : Prop := ∃ n, Mo n ∧ n + k = D

include hMo in
theorem F1 {D : ℕ} (U : Λ → PS s) (e : Λ → ℕ) (hUR : ∀ l, U l ∈ R) (hUe : ∀ l, (U l).IsHomogeneous (e l)) (hU0 : ∀ l, eval x (U l) = 0) {τ : Finset Λ}
    (hli : LinearIndepOn ℂ (fun l => gr (U l) x) (τ : Set Λ)) (hk : τ.card + 1 = s) (i0 i1 : Λ) (h0 : i0 ∈ τ) (h1 : i1 ∈ τ) (h01 : i0 ≠ i1)
    (a0 : Al Mo D (2 * e i0)) (a1 : Al Mo D (e i0 + 2 * e i1)) (ac : ∀ l ∈ τ, l ≠ i0 → l ≠ i1 → Al Mo D (2 * e l)) : A3Form R D x := by
  classical
  obtain ⟨nA, hnA, eA⟩ := a0
  obtain ⟨nB, hnB, eB⟩ := a1
  obtain ⟨A, hAR, hAh, hAx⟩ := hMo _ hnA
  obtain ⟨B, hBR, hBh, hBx⟩ := hMo _ hnB
  have hc : ∀ l : τ, ∃ c ∈ R, (l : Λ) ≠ i0 → (l : Λ) ≠ i1 → eval x c ≠ 0 ∧ (U l ^ 2 * c).IsHomogeneous D := by
    intro l
    by_cases h : (l : Λ) ≠ i0 ∧ (l : Λ) ≠ i1
    · obtain ⟨n, hn, en⟩ := ac l l.2 h.1 h.2
      obtain ⟨c, hcR, hch, hcx⟩ := hMo _ hn
      refine ⟨c, hcR, fun _ _ => ⟨hcx, ?_⟩⟩
      have := ((hUe l).pow 2).mul hch
      rwa [show e l * 2 + n = D by omega] at this
    · exact ⟨0, R.zero_mem, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hcR hc using hc
  have := form1 (fun l : τ => U l) (by rw [Fintype.card_coe]; exact hk) (fun l => hU0 l) (fun l => by rw [euler (hUe l), hU0, mul_zero]) hli ⟨i0, h0⟩ ⟨i1, h1⟩ (fun h => h01 (congrArg Subtype.val h)) A B c hAx hBx
    (fun i h h' => (hc i (fun e => h (Subtype.ext e)) (fun e => h' (Subtype.ext e))).1)
  refine ⟨_, ?_, ?_, this⟩
  · refine R.add_mem (R.add_mem (R.mul_mem (R.pow_mem (hUR _) 2) hAR) (R.mul_mem (R.mul_mem (hUR _) (R.pow_mem (hUR _) 2)) hBR)) (R.sum_mem fun i _ => R.mul_mem (R.pow_mem (hUR _) 2) (hcR i))
  · refine IsHomogeneous.add (IsHomogeneous.add ?_ ?_) (IsHomogeneous.sum _ _ _ fun i hi => ?_)
    · have := ((hUe i0).pow 2).mul hAh
      rwa [show e i0 * 2 + nA = D by omega] at this
    · have := ((hUe i0).mul ((hUe i1).pow 2)).mul hBh
      rwa [show e i0 + e i1 * 2 + nB = D by omega] at this
    · have h2 := Finset.ne_of_mem_erase hi
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      exact (hc i (fun e => h2 (Subtype.ext e)) (fun e => h3 (Subtype.ext e))).2

include hMo in
theorem F2 {D : ℕ} (U : Λ → PS s) (e : Λ → ℕ) (hUR : ∀ l, U l ∈ R) (hUe : ∀ l, (U l).IsHomogeneous (e l)) (hU0 : ∀ l, eval x (U l) = 0) {τ : Finset Λ}
    (hli : LinearIndepOn ℂ (fun l => gr (U l) x) (τ : Set Λ)) (hk : τ.card + 1 = s) (i0 i1 i2 : Λ) (h0 : i0 ∈ τ) (h1 : i1 ∈ τ) (h2 : i2 ∈ τ) (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (a0 : Al Mo D (e i0 + e i2)) (a1 : Al Mo D (e i0 + 2 * e i1)) (a2 : Al Mo D (e i2 + 2 * e i1)) (ac : ∀ l ∈ τ, l ≠ i0 → l ≠ i1 → l ≠ i2 → Al Mo D (2 * e l)) : A3Form R D x := by
  classical
  obtain ⟨nA, hnA, eA⟩ := a0
  obtain ⟨nB, hnB, eB⟩ := a1
  obtain ⟨nC, hnC, eC⟩ := a2
  obtain ⟨A, hAR, hAh, hAx⟩ := hMo _ hnA
  obtain ⟨B, hBR, hBh, hBx⟩ := hMo _ hnB
  obtain ⟨E, hER, hEh, hEx⟩ := hMo _ hnC
  have hc : ∀ l : τ, ∃ c ∈ R, (l : Λ) ≠ i0 → (l : Λ) ≠ i1 → (l : Λ) ≠ i2 → eval x c ≠ 0 ∧ (U l ^ 2 * c).IsHomogeneous D := by
    intro l
    by_cases h : (l : Λ) ≠ i0 ∧ (l : Λ) ≠ i1 ∧ (l : Λ) ≠ i2
    · obtain ⟨n, hn, en⟩ := ac l l.2 h.1 h.2.1 h.2.2
      obtain ⟨c, hcR, hch, hcx⟩ := hMo _ hn
      refine ⟨c, hcR, fun _ _ _ => ⟨hcx, ?_⟩⟩
      have := ((hUe l).pow 2).mul hch
      rwa [show e l * 2 + n = D by omega] at this
    · exact ⟨0, R.zero_mem, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose c hcR hc using hc
  have := form2 (fun l : τ => U l) (by rw [Fintype.card_coe]; exact hk) (fun l => hU0 l) (fun l => by rw [euler (hUe l), hU0, mul_zero]) hli ⟨i0, h0⟩ ⟨i1, h1⟩ ⟨i2, h2⟩
    (fun h => h01 (congrArg Subtype.val h)) (fun h => h02 (congrArg Subtype.val h)) (fun h => h12 (congrArg Subtype.val h)) A B E c hAx hBx hEx
    (fun i h h' h'' => (hc i (fun e => h (Subtype.ext e)) (fun e => h' (Subtype.ext e)) (fun e => h'' (Subtype.ext e))).1)
  refine ⟨_, ?_, ?_, this⟩
  · refine R.add_mem (R.add_mem (R.add_mem (R.mul_mem (R.mul_mem (hUR _) (hUR _)) hAR) (R.mul_mem (R.mul_mem (hUR _) (R.pow_mem (hUR _) 2)) hBR)) (R.mul_mem (R.mul_mem (hUR _) (R.pow_mem (hUR _) 2)) hER))
      (R.sum_mem fun i _ => R.mul_mem (R.pow_mem (hUR _) 2) (hcR i))
  · refine IsHomogeneous.add (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) (IsHomogeneous.sum _ _ _ fun i hi => ?_)
    · have := ((hUe i0).mul (hUe i2)).mul hAh
      rwa [show e i0 + e i2 + nA = D by omega] at this
    · have := ((hUe i0).mul ((hUe i1).pow 2)).mul hBh
      rwa [show e i0 + e i1 * 2 + nB = D by omega] at this
    · have := ((hUe i2).mul ((hUe i1).pow 2)).mul hEh
      rwa [show e i2 + e i1 * 2 + nC = D by omega] at this
    · have h2 := Finset.ne_of_mem_erase hi
      have h3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have h4 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      exact (hc i (fun e => h3 (Subtype.ext e)) (fun e => h4 (Subtype.ext e)) (fun e => h2 (Subtype.ext e))).2

end sel

section dat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → PS s} {d : ι → ℕ} (hd : ∀ i, 0 < d i) (hp : ∀ i, (p i).IsHomogeneous (d i))

/-- the forms with the indices in `J` have only the common zero 0 -/
def ZO (p : ι → PS s) (J : Finset ι) : Prop := ∀ y : Fin s → ℂ, (∀ i ∈ J, eval y (p i) = 0) → y = 0

/-- a general point: the `p i` are not 0, no polynomial of the finite list `T` is 0 unless it is the zero polynomial, and the differentials of the `p i`, `i ∈ J`, span when they have only the common zero 0 -/
structure GP (p : ι → PS s) (T : Finset (PS s)) (x : Fin s → ℂ) : Prop where
  ne : ∀ i, p i ≠ 0 → eval x (p i) ≠ 0
  tst : ∀ G ∈ T, eval x G = 0 → G = 0
  spn : ∀ J : Finset ι, ZO p J → ⊤ ≤ Submodule.span ℂ ((fun i => gr (p i) x) '' (J : Set ι))

include hd hp in
/-- **Lemma 3.** general points exist -/
theorem gp_ex (T : Finset (PS s)) : ∃ x, GP p T x := by
  classical
  have h : ∀ J : Finset ι, ∃ G : PS s, G ≠ 0 ∧ ∀ x, eval x G ≠ 0 → ZO p J → ⊤ ≤ Submodule.span ℂ ((fun i => gr (p i) x) '' (J : Set ι)) := by
    intro J
    by_cases hJ : ZO p J
    · obtain ⟨G, h1, h2⟩ := span_gen (ι := J) (p := fun i => p i) (d := fun i => d i) (fun i => hd i) (fun i => hp i) (fun y hy => hJ y fun i hi => hy ⟨i, hi⟩)
      refine ⟨G, h1, fun x hx _ => ?_⟩
      rw [← h2 x hx]
      refine Submodule.span_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · exact ⟨1, one_ne_zero, fun x _ h => absurd h hJ⟩
  choose G hG1 hG2 using h
  obtain ⟨x, hx⟩ := gen (T ∪ Finset.univ.image p ∪ Finset.univ.image G)
  refine ⟨x, fun i hi => hx _ (by simp) hi, fun Q hQ h => ?_, fun J hJ => hG2 J x (hx _ (by simp) (hG1 J)) hJ⟩
  by_contra h0
  exact hx Q (by simp [hQ]) h0 h

include hp in
/-- the degrees of the monomials -/
theorem mo_ex {n : ℕ} (h : n ∈ AddSubmonoid.closure (Set.range d)) : ∃ A ∈ Algebra.adjoin ℂ (Set.range p), A.IsHomogeneous n ∧ ∀ x : Fin s → ℂ, (∀ i, eval x (p i) ≠ 0) → eval x A ≠ 0 := by
  induction h using AddSubmonoid.closure_induction with
  | mem n hn => obtain ⟨i, rfl⟩ := hn; exact ⟨p i, Algebra.subset_adjoin ⟨i, rfl⟩, hp i, fun x hx => hx i⟩
  | zero => exact ⟨1, Subalgebra.one_mem _, isHomogeneous_one _ _, fun x _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨A, h1, h2, h3⟩ := ha
    obtain ⟨B, h4, h5, h6⟩ := hb
    exact ⟨A * B, Subalgebra.mul_mem _ h1 h4, h2.mul h5, fun x hx => by rw [map_mul]; exact mul_ne_zero (h3 x hx) (h6 x hx)⟩

include hp in
/-- a form of degree `n` in `ℂ[p]` is a sum of monomials of degree `n` in the `p i` -/
theorem mono_span {f : PS s} (hf : f ∈ Algebra.adjoin ℂ (Set.range p)) {n : ℕ} (hn : f.IsHomogeneous n) : f ∈ Submodule.span ℂ {g : PS s | ∃ μ : ι →₀ ℕ, ∑ i, μ i * d i = n ∧ g = ∏ i, p i ^ μ i} := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨Φ, rfl⟩ := hf
  change aeval p Φ ∈ _
  have hn' : (aeval p Φ : PS s).IsHomogeneous n := hn
  rw [← homogeneousComponent_eq_self hn', Φ.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun μ _ => ?_
  have h1 : (∏ i, p i ^ μ i : PS s).IsHomogeneous (∑ i, d i * μ i) := IsHomogeneous.prod _ _ _ fun i _ => (hp i).pow _
  have h2 : aeval p (monomial μ (Φ.coeff μ)) = (C (Φ.coeff μ) * ∏ i, p i ^ μ i : PS s) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]; rfl
  rw [h2, homogeneousComponent_C_mul, homogeneousComponent_of_mem h1]
  split_ifs with h
  · rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, by rw [h]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _, rfl⟩)
  · rw [mul_zero]; exact Submodule.zero_mem _

/-- an irreducible form is not divisible by a form of another positive degree -/
theorem dvd_deg {f A : PS s} {n a : ℕ} (hf : Irreducible f) (hn : f.IsHomogeneous n) (hA : A.IsHomogeneous a) (ha : 0 < a) (h : A ∣ f) : a = n := by
  obtain ⟨B, hB⟩ := h
  have h0 : f ≠ 0 := hf.ne_zero
  have hA0 : A ≠ 0 := fun e => h0 (by rw [hB, e, zero_mul])
  have hB0 : B ≠ 0 := fun e => h0 (by rw [hB, e, mul_zero])
  have h1 : f.totalDegree = n := hn.totalDegree h0
  rw [hB, totalDegree_mul_of_isDomain hA0 hB0, hA.totalDegree hA0] at h1
  rcases hf.isUnit_or_isUnit hB with hu | hu
  · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 hu).2
    rw [hA.totalDegree hA0] at this
    omega
  · have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

/-- the wronskian of two polynomials in the direction `l` -/
def wr (P Q : PS s) (l : Fin s) : PS s := Q * pderiv l P - P * pderiv l Q

/-- at a point where the wronskians test the zero polynomial: if `P - cQ` is 0 at `x` with its differential then `P = c'Q` -/
theorem prop_at {P Q : PS s} {n : ℕ} (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n) {x : Fin s → ℂ} (hQx : eval x Q ≠ 0) (ht : ∀ l, eval x (wr P Q l) = 0 → wr P Q l = 0)
    (h : gr (P - C (eval x P / eval x Q) * Q) x = 0) : ∃ c, P = C c * Q := by
  refine prop_of hP hQ (fun e => hQx (by rw [e, map_zero])) fun l => ?_
  have h1 := congrFun h l
  rw [gr_sub, gr_Cmul] at h1
  have h2 := ht l (by
    simp only [Pi.sub_apply, Pi.smul_apply, gr, smul_eq_mul, Pi.zero_apply] at h1
    rw [wr, map_sub, map_mul, map_mul]
    field_simp at h1
    linear_combination h1)
  exact sub_eq_zero.1 h2

end dat

end PLUF

end
