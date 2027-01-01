/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OddPositiveSigma

@[expose] public section

/-!
# Lemma 8.6: the constant of part (2) depends only on the colouring

HAND PROOF

(2) Let `C = {x_1 > ... > x_N}` be the chamber, `r = N - 1`, and `F_i(x)` the integral of `P_x(t)^{m/2} dt` from `x_{i+1}` to `x_i`. On this interval exactly `i` of the factors `t - x_k` are negative, so `F_i(x)` lies in `± i^{im} ℝ_{>0}`. `F_i` is a flat function on `C` that vanishes on the wall `x_i = x_{i+1}`. By Lemma 3.2, `F_i = ± i^{im} r_i p_i` with `r_i > 0`. The real flat functions are the real span of `p_i` (`i ∈ I_0`) and `i^m p_i` (`i ∈ I_1`).

The diagram is a chain, so the nodes `i` with `i ≡ 1` modulo 2 have the colour of the node 1 and the others have the other colour. As `m` is odd, `i^m = ± i`, and `i^{im}` is `± 1` for even `i` and `± i` for odd `i`.

* If the node 1 is in `I_1`: for odd `i` the function `F_i` is a real multiple of `i p_i`, thus of `i^m p_i`; for even `i` it is a real multiple of `p_i`. So all `F_i` are real flat functions, and `c = 1`.
* If the node 1 is in `I_0`: for odd `i` the function `F_i` is a real multiple of `i p_i`; for even `i` it is a real multiple of `p_i = ± i (i^m p_i)`. So all `F_i` are in `i` times the real flat functions, and `c = i`.

The case is decided by the colour of the node 1. It does not depend on `m`, because only the parity of `m` was used. The plane retracts onto `[x_N, x_1]`, so each integral between two of the `x_k` is an integral combination of the `F_i`, and the statement goes to all points of `Σ(W)` by continuation, as in the proof of part (1).

In Lean the base point data (`baseE_colour`) are those of the library lemma `PLZ1A.baseE`, with the constant named before `m`. The continuation is `PLZ1A.point_of_baseE`, and the comparison of the two descriptions of `Σ(W)` is `PLZ1S.sig_eq`.

FIDELITY STATEMENT

Printed text (Lemma 8.6): "Let $m\ge3$ be odd. (1) For $W$ of type $D_n$, $n\ge4$, there is $\tau\in\C^*$, which depends only on $n$, $m$ and the colouring, with $\tau\,\Sig(W)\subset\Pi_{n,m}$. (2) For $W$ of type $A_{N-1}$, $N\ge2$, there is $c\in\{1,\ii\}$, which depends only on the colouring, such that for $x\in\Sig(W)$ the number $c^{-1}\int_\delta P_x(t)^{m/2}dt$ is real for all paths $\delta$ between two of the $x_k$, equal or not, that have none of the $x_k$ in their interior."

* `integral_phases` states both parts. In part (1) `τ` is chosen after `n`, `m` and the colouring `χ₀`. In part (2) `c` is chosen after `r = N - 1` and the colouring `χ₀` (a map on the `r` nodes, so `r` is part of the colouring) and before `m`, the group `W`, the space `R` of the real flat functions, the point `x` of `Σ(W)` and the path.
* `integral_phase` is part (2) with the value: `c = 1` if and only if the first node is in `I_1` (colour `true`).
* `m = 1` is allowed. The paths are piecewise continuously differentiable, with a continuous branch `g` of the square root of `P_x^m` along the path. `Sig` is the set `Σ(W)` of Definition 3.3 and `IsRl` says that `R` is the real structure of Lemma 3.2; `R` exists and is unique for `m ≥ 2` (`MilnorFibres.PeriodExistence.real_form`).

READER VERDICTS

* `integral_phase`: STRONGER than the printed statement 8.6: Part (2) only, with the value of c: c = 1 exactly if the first node is in I_1. It says nothing on part (1). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `integral_phases`: STRONGER than the printed statement 8.6: Both parts with the printed order of choices, for each R with IsRl and also for m = 1 (not printed; existence of R for m = 1 is not stated). For m >= 3 the form R exists by `real_form`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace MilnorFibres.IntegralPhase

open FOLDU THMRED Metric Set Filter Topology

open scoped InnerProductSpace

/-- the constant `c` of Lemma 8.6 (2): `1` if the first node has the colour `I₁` (`true`), and `i` otherwise. It is a function of the colouring alone. -/
noncomputable def cA0 {r : ℕ} (hr : 1 ≤ r) (χ : Fin r → Bool) : ℂ := if χ ⟨0, hr⟩ = true then 1 else Complex.I

theorem cA0_or {r : ℕ} (hr : 1 ≤ r) (χ : Fin r → Bool) : cA0 hr χ = 1 ∨ cA0 hr χ = Complex.I := by
  unfold cA0; split_ifs <;> simp

section base

open DNPOS ANPOS PLZ1A

variable {r : ℕ}

set_option maxHeartbeats 3200000 in
/-- the base data of the type `A` for the constant `cA0` (the proof is that of `PLZ1A.baseE`, with the constant named) -/
theorem baseE_colour (hr : 1 ≤ r) (m : ℕ) (hm : Odd m) (χ : Fin r → Bool) (hχ : IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ) : BaseE r χ m (cA0 hr χ) := by
  classical
  obtain ⟨W, H⟩ := WFA_ex (n := r + 1) hm
  have hz : v0 (r + 1) ∈ ChA (r + 1) := v0A_mem
  set z : UA r := prA r (v0 (r + 1)) with hzd
  have hzc : z ∈ chamber (aA (r := r)) := (mem_chA z).2 fun i j hij => by
    show (prA r _).1 j < (prA r _).1 i
    rw [prA_apply, prA_apply]; have := hz i j hij; linarith
  have hz' : coA z ∈ ChA (r + 1) := (mem_chA z).1 hzc
  obtain ⟨ℓ, d1⟩ := H.dual hm hz'
  have hla : ∀ x k, W (Fin.last r) x k = 1 := H.la (Fin.last r) rfl
  have hls : ∀ i : Fin r, ∑ k, ℓ i.castSucc k = 0 := fun i => by
    have h1 := d1 i.castSucc (Fin.last r)
    rw [ite_eq_right (Fin.castSucc_lt_last i).ne] at h1
    simpa [bpR, hla] using h1
  obtain ⟨R, hR, hSp⟩ := SpA_ex (n := r + 1) (z := Zc (coA z)) (fun j k hjk h => ChA_reg hz' j k hjk (by simp only [Zc] at h; exact_mod_cast h)) 3 (by norm_num)
  have hHV : ∀ i : Fin r, HVA m (Zc (coA z)) (th (i.val + 1) • Zc (ℓ i.castSucc)) := fun i => by
    refine dualA_HV hm H hz' hR hSp (i := i.castSucc) (fun h => ?_) fun j hj => by rw [d1, ite_eq_right fun h => hj h.symm]
    have := d1 i.castSucc i.castSucc; rw [h] at this; simp [bpR] at this
  have hIm : Complex.I ^ m = Complex.I ∨ Complex.I ^ m = -Complex.I := by
    have : (Complex.I ^ m) ^ 2 = Complex.I ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq, hm.neg_one_pow]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  obtain ⟨e, he, hph⟩ : ∃ e : ℂ, e = cA0 hr χ ∧ ∀ i : Fin r, e / phC χ m i = th (i.val + 1) ∨ e / phC χ m i = -th (i.val + 1) := by
    have hc := col_stepA hr hχ
    have i1 : (Complex.I)⁻¹ = -Complex.I := Complex.inv_I
    by_cases hb : ¬ χ ⟨0, hr⟩ = true
    · refine ⟨Complex.I, by rw [cA0, ite_eq_right hb], fun i => ?_⟩
      have h3 : χ i = true ↔ Even (i.val + 1) := by have := hc i; tauto
      unfold phC th
      by_cases h4 : χ i = true
      · rw [ite_eq_left h4, ite_eq_left (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · left; exact div_self Complex.I_ne_zero
        · right; rw [div_neg, div_self Complex.I_ne_zero]
      · rw [ite_eq_right h4, ite_eq_right fun h => h4 (h3.2 h)]; left; simp
    · refine ⟨1, by rw [cA0, ite_eq_left (not_not.1 hb)], fun i => ?_⟩
      have h3 : χ i = true ↔ ¬ Even (i.val + 1) := by have := hc i; tauto
      unfold phC th
      by_cases h4 : χ i = true
      · rw [ite_eq_left h4, ite_eq_right (h3.1 h4)]
        rcases hIm with h | h <;> rw [h]
        · right; rw [one_div, i1]
        · left; rw [one_div, inv_neg, i1, neg_neg]
      · rw [ite_eq_right h4, ite_eq_left (by by_contra h; exact h4 (h3.2 h))]; left; simp
  rw [← he]
  refine ⟨fun i => liftA (W i.castSucc), fun i => wallflatA hr hm H i, z, hzc, fun i => (e / phC χ m i) • Zc (ℓ i.castSucc), fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Zc]
    rw [← Complex.ofReal_sum, hls]; simp
  · rw [cA_co]
    have h3 : coA (liftA (W j.castSucc) z) = W j.castSucc (coA z) := co_pr (H.sum0 hm (by simp) _ hz')
    rw [h3]
    have h4 : bp ((e / phC χ m i) • Zc (ℓ i.castSucc)) (Zc (W j.castSucc (coA z))) = (e / phC χ m i) * bp (Zc (ℓ i.castSucc)) (Zc (W j.castSucc (coA z))) := by
      unfold bp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h4, bpR_eq, d1]
    simp only [Fin.castSucc_inj]
    split_ifs with h5
    · rw [h5]; simp
    · simp
  · rw [cA_co]
    show HVA m (Zc (coA z)) ((e / phC χ m i) • Zc (ℓ i.castSucc))
    rcases hph i with h | h <;> rw [h]
    · exact hHV i
    · rw [neg_smul]; exact HVA.neg (hHV i)

end base

section period

open Complex PLZ1

/-- part (2) for the set of the points that are reached by a path from the chamber, with the constant `cA0` -/
theorem per_colour {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : Odd m) (χ : Fin r → Bool) (hχ : THMRED.IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ) :
    ∀ z ∈ REDS.SIG1S (ANPOS.PhA r) ANPOS.aA χ m (r + 1), ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (fun t => ∏ l, (t - ANPOS.cA r z l) ^ m) ∅ δ g s t →
      (∃ k, δ s = ANPOS.cA r z k) → (∃ k, δ t = ANPOS.cA r z k) → ((cA0 hr χ)⁻¹ * val δ g s t).im = 0 := by
  have hm1 := hm.pos
  have he := cA0_or hr χ
  have H := PLZ1A.point_of_baseE hr hm (by rcases he with h | h <;> simp [h]) (baseE_colour hr m hm χ hχ)
  set e := cA0 hr χ with hedef
  have key : ∀ z ∈ REDS.SIG1S (ANPOS.PhA r) ANPOS.aA χ m (r + 1),
    ∀ (δ g : ℝ → ℂ) (s t : ℝ), IsPath (fun t => ∏ l, (t - ANPOS.cA r z l) ^ m) ∅ δ g s t →
      (∃ k, δ s = ANPOS.cA r z k) → (∃ k, δ t = ANPOS.cA r z k) → (e * val δ g s t).im = 0 := by
    intro z hz δ g s t P h1 h2
    have hdiff : ∀ p, p ∉ (∅ : Set ℂ) → DifferentiableAt ℂ (fun t => ∏ l, (t - ANPOS.cA r z l) ^ m) p := fun p _ => by fun_prop
    rcases H z hz with h0 | ⟨h, hh⟩
    · obtain ⟨k, hk⟩ := h1; obtain ⟨k', hk'⟩ := h2
      rw [h0] at hk hk'
      rw [val_zero_case (K := m * (r + 1)) isClosed_empty hdiff (fun p => by rw [h0]; simp [← pow_mul]) P hk hk']; simp
    · set κ : ℝ := m * (r + 1 : ℕ) / 2 + 1 with hκ
      have hκ0 : 0 < κ := by positivity
      have hkp : ANPOS.kpA (r + 1) m = (κ : ℂ) := by unfold ANPOS.kpA; rw [hκ]; push_cast; ring
      have he0 : e * ANPOS.kpA (r + 1) m ≠ 0 := by
        rw [hkp]; refine mul_ne_zero (by rcases he with h7 | h7 <;> simp [h7]) (by exact_mod_cast hκ0.ne')
      have P' : IsPath (fun t => (e * ANPOS.kpA (r + 1) m) ^ 2 * ∏ l, (t - ANPOS.cA r z l) ^ m) ∅ δ (fun τ => e * ANPOS.kpA (r + 1) m * g τ) s t :=
        ⟨P.le, P.cont, P.pw, continuousOn_const.mul P.gcont, fun τ hτ => by rw [← P.root τ hτ]; ring, P.pole, fun τ hτ => mul_ne_zero (pow_ne_zero _ he0) (P.free τ hτ)⟩
      have hzero : ∀ p, (∃ k, p = ANPOS.cA r z k) → (e * ANPOS.kpA (r + 1) m) ^ 2 * ∏ l, (p - ANPOS.cA r z l) ^ m = 0 := by
        rintro p ⟨k, rfl⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sub_self, zero_pow (by omega)]), mul_zero]
      have h3 := real_of_height isClosed_empty (fun p hp => (hdiff p hp).continuousAt.const_mul _) (by rw [compl_empty]; exact hh) P' (hzero _ h1) (hzero _ h2)
      have h4 : val δ (fun τ => e * ANPOS.kpA (r + 1) m * g τ) s t = κ * (e * val δ g s t) := by
        unfold val
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        congr 1; ext τ; rw [hkp]; ring
      rw [h4, Complex.im_ofReal_mul] at h3
      exact (mul_eq_zero.1 h3).resolve_left hκ0.ne'
  intro z hz δ g s t P h1 h2
  have h5 := key z hz δ g s t P h1 h2
  rcases he with h | h <;> rw [h] at h5 ⊢
  · simpa using h5
  · rw [Complex.inv_I, neg_mul, Complex.neg_im, h5, neg_zero]

end period

section print

open FOLDU SETCMP REDS THMRED F16 F18

open Z3Flat (Sig IsRl)

/-- **Lemma 8.6 (2), the printed form**: the constant `c ∈ {1, i}` is a function of the two-colouring alone; it is chosen before the level `m`, the group, the real flat functions, the point and the path. -/
theorem integral_phase {r : ℕ} (hr : 1 ≤ r) (χ₀ : Fin r → Bool) (hχ : THMRED.IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ₀) :
    ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧ (c = 1 ↔ χ₀ ⟨0, hr⟩ = true) ∧ ∀ m : ℕ, Odd m →
      ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin r)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (ANPOS.aA (r := r)) →
      ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∀ R, IsRl cs χ m R →
      ∀ x ∈ Sig cs χ m R, ∀ (δ g : ℝ → ℂ) (s t : ℝ), PLZ1.IsPath (fun t => ∏ l, (t - ANPOS.cA r (TC ANPOS.aA x) l) ^ m) ∅ δ g s t →
        (∃ k, δ s = ANPOS.cA r (TC ANPOS.aA x) k) → (∃ k, δ t = ANPOS.cA r (TC ANPOS.aA x) k) → (c⁻¹ * PLZ1.val δ g s t).im = 0 := by
  refine ⟨cA0 hr χ₀, cA0_or hr χ₀, ?_, fun m hm W _ _ M cs hM hG χ hc R hR x hx => per_colour hr hm χ₀ hχ _ ?_⟩
  · unfold cA0; split_ifs with h <;> simp [h, Complex.ext_iff]
  · have hr := ANPOS.realizes_A hr
    have : Nonempty (Fin r) := ⟨⟨0, ‹1 ≤ r›⟩⟩
    have hsp := THMRED.span_top hr.root hr.simple hr.irred
    obtain ⟨l, hl, hl'⟩ := order_ex hG hr.root hr.simple hsp χ
    have ho : χ.order = r + 1 := hl'.symm.trans (ANPOS.order_A ‹1 ≤ r› l hl)
    have h1 := (PLZ1S.sig_eq hM hm.pos hR hG hr.root hr.simple hsp x).1 hx
    rwa [hc, ho] at h1

/-- **Lemma 8.6**, both parts, with the dependence of the constants that the paper prints: `τ` on `n`, `m` and the colouring, `c` on the colouring alone. -/
theorem integral_phases :
    (∀ (n : ℕ) [Fact (4 ≤ n)] (m : ℕ), Odd m → ∀ χ₀ : Fin n → Bool, THMRED.IsCol (fun i j => (CartanMatrix.D n i j : ℝ)) χ₀ →
      ∃ τ : ℂ, τ ≠ 0 ∧ ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (DNPOS.dv n) →
        ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∀ R, IsRl cs χ m R →
        ∀ x ∈ Sig cs χ m R, (fun k => τ * DNPOS.toC n (TC (DNPOS.dv n) x) k) ∈ PLZ1.PiSet n m) ∧
    (∀ (r : ℕ), 1 ≤ r → ∀ χ₀ : Fin r → Bool, THMRED.IsCol (fun i j => (CartanMatrix.A r i j : ℝ)) χ₀ →
      ∃ c : ℂ, (c = 1 ∨ c = Complex.I) ∧ ∀ m : ℕ, Odd m →
        ∀ (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin r)) (cs : CoxeterSystem M W), IsIrreducible M → IsGram M (ANPOS.aA (r := r)) →
        ∀ χ : Bicolouring cs, χ.colour = χ₀ → ∀ R, IsRl cs χ m R →
        ∀ x ∈ Sig cs χ m R, ∀ (δ g : ℝ → ℂ) (s t : ℝ), PLZ1.IsPath (fun t => ∏ l, (t - ANPOS.cA r (TC ANPOS.aA x) l) ^ m) ∅ δ g s t →
          (∃ k, δ s = ANPOS.cA r (TC ANPOS.aA x) k) → (∃ k, δ t = ANPOS.cA r (TC ANPOS.aA x) k) → (c⁻¹ * PLZ1.val δ g s t).im = 0) := by
  refine ⟨PLZ1S.per_sig.1, fun r hr χ₀ hχ => ?_⟩
  obtain ⟨c, h1, -, h2⟩ := integral_phase hr χ₀ hχ
  exact ⟨c, h1, h2⟩

end print

end MilnorFibres.IntegralPhase
