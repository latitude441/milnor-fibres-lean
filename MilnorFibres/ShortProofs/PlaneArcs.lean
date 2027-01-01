/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# The arcs of a real plane curve

HAND PROOF

For real `c` let `F_c(φ) = 2 sin 3φ (c - 2 cos 6φ)`. The set of the angles `φ` between `-π` and `π` with `F_c(φ) > 0` is homeomorphic to three lines if `|c| > 2` (`angles_three`), and to nine lines if `|c| < 2` (`angles_nine`).
These sets are used in Remark 6.7.

**Proof.** `cos 6φ = 1 - 2 sin² 3φ`, so `F_c(φ) = 2 t (c - 2 + 4t²)` with `t = sin 3φ`. For `c > 2` this is positive if and only if `t > 0`; for `c < -2` it is positive if and only if `t < 0`. For `|c| < 2` let `a = √(2 - c)/2`, so `0 < a < 1`. Then it is positive if and
only if `t > a` or `-a < t < 0`. On one period of `sin` the first two conditions give one interval each and the last one gives three: `(α, π - α)`, `(-π, -π + α)` and `(-α, 0)` with `sin α = a`. There are three periods. An open interval is homeomorphic to the line, and a
disjoint union of open intervals of the line is homeomorphic to the sum.

FIDELITY STATEMENT

A support file of Remark 6.7. Its theorems are steps of the proof; the paper does not state them alone.
AI reader verdict: none, because no numbered statement of the paper is here.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MilnorFibres.PlaneArcs
open Set Topology Real

/-- an open interval is homeomorphic to the line -/
theorem ioo_line {a b : ℝ} (h : a < b) : Nonempty (Ioo a b ≃ₜ ℝ) := by
  have e1 : Ioo (-(π / 2)) (π / 2) ≃ₜ ℝ := Real.tanOrderIso.toHomeomorph
  have hk : (0 : ℝ) < π / (b - a) := div_pos pi_pos (sub_pos.2 h)
  have hba : b - a ≠ 0 := (sub_pos.2 h).ne'
  let k := π / (b - a)
  have e2 : Ioo a b ≃ₜ Ioo (-(π / 2)) (π / 2) :=
    { toFun := fun t => ⟨k * (t.1 - a) - π / 2, by
        have h1 : 0 < k * (t.1 - a) := mul_pos hk (sub_pos.2 t.2.1)
        have h2 : k * (t.1 - a) < π := by
          have : k * (t.1 - a) < k * (b - a) := mul_lt_mul_of_pos_left (by linarith [t.2.2]) hk
          rwa [show k * (b - a) = π from div_mul_cancel₀ _ hba] at this
        constructor <;> linarith⟩
      invFun := fun s => ⟨(s.1 + π / 2) / k + a, by
        have h1 : 0 < (s.1 + π / 2) / k := div_pos (by linarith [s.2.1]) hk
        have h2 : (s.1 + π / 2) / k < b - a := by
          rw [div_lt_iff₀ hk, mul_comm, show k * (b - a) = π from div_mul_cancel₀ _ hba]; linarith [s.2.2]
        constructor <;> linarith⟩
      left_inv := fun t => Subtype.ext (by change (k * (t.1 - a) - π / 2 + π / 2) / k + a = t.1; rw [sub_add_cancel, mul_div_cancel_left₀ _ hk.ne']; ring)
      right_inv := fun s => Subtype.ext (by change k * ((s.1 + π / 2) / k + a - a) - π / 2 = s.1; rw [add_sub_cancel_right, mul_div_cancel₀ _ hk.ne']; ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e2.trans e1⟩

/-- a finite union of disjoint open intervals -/
theorem union_lines {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] (l u : ι → ℝ) (hlu : ∀ k, l k < u k) (hd : ∀ k k' t, t ∈ Ioo (l k) (u k) → t ∈ Ioo (l k') (u k') → k = k')
    {A : Set ℝ} (hA : ∀ t, t ∈ A ↔ ∃ k, t ∈ Ioo (l k) (u k)) : Nonempty (A ≃ₜ ι × ℝ) := by
  let e := fun k => (ioo_line (hlu k)).some
  let f : (Σ k, Ioo (l k) (u k)) → A := fun p => ⟨p.2.1, (hA _).2 ⟨p.1, p.2.2⟩⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_sigma fun k => ?_) _
    exact continuous_subtype_val
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨k, t, ht⟩ ⟨k', t', ht'⟩ h
      have h1 : t = t' := congrArg Subtype.val h
      subst h1
      obtain rfl := hd k k' t ht ht'
      rfl
    · rintro ⟨t, ht⟩
      obtain ⟨k, hk⟩ := (hA t).1 ht
      exact ⟨⟨k, t, hk⟩, rfl⟩
  have ho : IsOpenMap f := by
    refine isOpenMap_sigma.2 fun k => ?_
    have h1 : IsOpenMap fun t : Ioo (l k) (u k) => (t : ℝ) := isOpen_Ioo.isOpenMap_subtype_val
    intro U hU
    refine ⟨(fun t : Ioo (l k) (u k) => (t : ℝ)) '' U, h1 U hU, ?_⟩
    ext t
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨s, hs, Subtype.ext h⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
  let E1 : (Σ k, Ioo (l k) (u k)) ≃ₜ A := (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf ho
  let E2 : (Σ k, Ioo (l k) (u k)) ≃ₜ Σ _ : ι, ℝ :=
    { toEquiv := Equiv.sigmaCongrRight fun k => (e k).toEquiv
      continuous_toFun := continuous_sigma fun k => continuous_sigmaMk.comp (e k).continuous
      continuous_invFun := continuous_sigma fun k => continuous_sigmaMk.comp (e k).symm.continuous }
  let E3 : (Σ _ : ι, ℝ) ≃ₜ ι × ℝ :=
    { toEquiv := Equiv.sigmaEquivProd ι ℝ
      continuous_toFun := continuous_sigma fun k => by exact continuous_const.prodMk continuous_id
      continuous_invFun := by
        rw [continuous_prod_of_discrete_left]
        intro k; exact continuous_sigmaMk (σ := fun _ : ι => ℝ) (i := k) }
  exact ⟨E1.symm.trans (E2.trans E3)⟩

/-- the angles `φ ∈ (-π, π)` with a condition on `sin 3φ` -/
theorem assemble {E : Type} [TopologicalSpace E] [DiscreteTopology E] (a b : E → ℝ) (hab : ∀ e, a e < b e) (h1 : ∀ e, -π ≤ a e ∧ b e ≤ π)
    (hd : ∀ e e' t, t ∈ Ioo (a e) (b e) → t ∈ Ioo (a e') (b e') → e = e') (G : ℝ → Prop) (hG : ∀ t, -π ≤ t → t < π → (G (sin t) ↔ ∃ e, t ∈ Ioo (a e) (b e))) :
    Nonempty ({φ : ℝ | φ ∈ Ioo (-π) π ∧ G (sin (3 * φ))} ≃ₜ (Fin 3 × E) × ℝ) := by
  have hp := pi_pos
  have hs : ∀ (k : Fin 3) (t : ℝ), sin (t + 2 * π * ((k : ℝ) - 1)) = sin t := fun k t => by
    have := Real.sin_add_int_mul_two_pi t ((k : ℤ) - 1)
    rw [← this]; congr 1; push_cast; ring
  refine union_lines (fun p => (a p.2 + 2 * π * ((p.1 : ℝ) - 1)) / 3) (fun p => (b p.2 + 2 * π * ((p.1 : ℝ) - 1)) / 3) (fun p => by have := hab p.2; linarith) ?_ ?_
  · rintro ⟨k, e⟩ ⟨k', e'⟩ t ⟨h2, h3⟩ ⟨h4, h5⟩
    simp only at h2 h3 h4 h5
    have h6 := h1 e; have h7 := h1 e'
    have hk : k = k' := by
      have x1 : (k : ℝ) < k' + 1 := by
        by_contra h
        nlinarith
      have x2 : (k' : ℝ) < k + 1 := by
        by_contra h
        nlinarith
      have y1 : (k : ℕ) < k' + 1 := by exact_mod_cast x1
      have y2 : (k' : ℕ) < k + 1 := by exact_mod_cast x2
      exact Fin.ext (by omega)
    subst hk
    obtain rfl := hd e e' (3 * t - 2 * π * ((k : ℝ) - 1)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rfl
  · intro φ
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      have hk : ∃ k : Fin 3, -π ≤ 3 * φ - 2 * π * ((k : ℝ) - 1) ∧ 3 * φ - 2 * π * ((k : ℝ) - 1) < π := by
        by_cases c1 : 3 * φ < -π
        · exact ⟨0, by simp; constructor <;> linarith⟩
        · by_cases c2 : 3 * φ < π
          · exact ⟨1, by simp; constructor <;> linarith⟩
          · exact ⟨2, by norm_num; constructor <;> linarith⟩
      obtain ⟨k, h5, h6⟩ := hk
      have h7 := hs k (3 * φ - 2 * π * ((k : ℝ) - 1))
      rw [sub_add_cancel] at h7
      rw [h7] at h4
      obtain ⟨e, h8, h9⟩ := (hG _ h5 h6).1 h4
      exact ⟨(k, e), by simp only; linarith, by simp only; linarith⟩
    · rintro ⟨⟨k, e⟩, h2, h3⟩
      simp only at h2 h3
      have h6 := h1 e
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have k2 : (k : ℝ) ≤ 2 := by have : (k : ℕ) ≤ 2 := by omega
                                  exact_mod_cast this
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      have h7 := hs k (3 * φ - 2 * π * ((k : ℝ) - 1))
      rw [sub_add_cancel] at h7
      rw [h7]
      exact (hG _ (by linarith) (by linarith)).2 ⟨e, by linarith, by linarith⟩

theorem sin_lt {t s : ℝ} (h1 : -(π / 2) ≤ t) (h2 : t ≤ π / 2) (h3 : -(π / 2) ≤ s) (h4 : s ≤ π / 2) : sin t < sin s ↔ t < s :=
  strictMonoOn_sin.lt_iff_lt ⟨h1, h2⟩ ⟨h3, h4⟩

/-- the signs of the sine on one period -/
theorem sin_signs {α : ℝ} (h0 : 0 < α) (h1 : α < π / 2) (t : ℝ) (h2 : -π ≤ t) (h3 : t < π) :
    (0 < sin t ↔ 0 < t) ∧ (sin t < 0 ↔ -π < t ∧ t < 0) ∧ (sin α < sin t ↔ α < t ∧ t < π - α) ∧
    ((-sin α < sin t ∧ sin t < 0) ↔ (-π < t ∧ t < -π + α) ∨ (-α < t ∧ t < 0)) := by
  have hp := pi_pos
  have h00 : sin 0 = 0 := sin_zero
  have key : ∀ s, -(π / 2) ≤ s → s ≤ π / 2 → (0 < sin s ↔ 0 < s) ∧ (sin s < 0 ↔ s < 0) ∧ (sin α < sin s ↔ α < s) ∧ (-sin α < sin s ↔ -α < s) := fun s h4 h5 => by
    refine ⟨?_, ?_, sin_lt (by linarith) h1.le h4 h5, ?_⟩
    · have := sin_lt (t := 0) (s := s) (by linarith) (by linarith) h4 h5
      rwa [h00] at this
    · have := sin_lt (t := s) (s := 0) h4 h5 (by linarith) (by linarith)
      rwa [h00] at this
    · rw [← sin_neg]; exact sin_lt (by linarith) (by linarith) h4 h5
  by_cases c1 : t < -(π / 2)
  · have e : sin t = sin (-π - t) := by rw [show -π - t = -(t + π) by ring, sin_neg, sin_add_pi, neg_neg]
    obtain ⟨k1, k2, k3, k4⟩ := key (-π - t) (by linarith) (by linarith)
    rw [e, k1, k2, k3, k4]
    refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩, ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩,
      ⟨fun h => Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩, ?_⟩⟩
    rintro (h | h)
    · exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · linarith [h.1]
  · by_cases c2 : t ≤ π / 2
    · obtain ⟨k1, k2, k3, k4⟩ := key t (by linarith) c2
      rw [k1, k2, k3, k4]
      refine ⟨Iff.rfl, ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩, ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩, ⟨fun h => Or.inr h, ?_⟩⟩
      rintro (h | h)
      · linarith [h.2]
      · exact h
    · have e : sin t = sin (π - t) := (sin_pi_sub t).symm
      obtain ⟨k1, k2, k3, k4⟩ := key (π - t) (by linarith) (by linarith)
      rw [e, k1, k2, k3, k4]
      refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith [h.2]⟩, ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
        ⟨fun h => by linarith [h.2], ?_⟩⟩
      rintro (h | h)
      · linarith [h.2]
      · linarith [h.2]

/-- `F(φ) = 2 sin 3φ (c - 2 cos 6φ)` -/
def F (c φ : ℝ) : ℝ := 2 * sin (3 * φ) * (c - 2 * cos (6 * φ))

theorem F_sin (c φ : ℝ) : F c φ = 2 * sin (3 * φ) * (c - 2 + 4 * sin (3 * φ) ^ 2) := by
  unfold F; rw [show 6 * φ = 2 * (3 * φ) by ring, cos_two_mul, cos_sq']; ring

/-- the angles with `F > 0`: three intervals for `|c| > 2` -/
theorem angles_three {c : ℝ} (hc : 2 < |c|) : Nonempty ({φ : ℝ | φ ∈ Ioo (-π) π ∧ 0 < F c φ} ≃ₜ Fin 3 × ℝ) := by
  have hp := pi_pos
  have fin : ∀ {A : Set ℝ}, Nonempty (A ≃ₜ (Fin 3 × Unit) × ℝ) → Nonempty (A ≃ₜ Fin 3 × ℝ) := fun ⟨e⟩ => ⟨e.trans ((Homeomorph.prodPUnit (Fin 3)).prodCongr (Homeomorph.refl ℝ))⟩
  refine fin ?_
  rcases lt_abs.1 hc with h | h
  · have h1 : ∀ φ, 0 < F c φ ↔ 0 < sin (3 * φ) := fun φ => by
      rw [F_sin]
      constructor
      · intro h2; by_contra h3; nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 h3)) (by positivity : 0 ≤ sin (3 * φ) ^ 2 * 4), sq_nonneg (sin (3 * φ))]
      · intro h2; have : 0 < c - 2 + 4 * sin (3 * φ) ^ 2 := by nlinarith [sq_nonneg (sin (3 * φ))]
        positivity
    rw [show {φ : ℝ | φ ∈ Ioo (-π) π ∧ 0 < F c φ} = {φ : ℝ | φ ∈ Ioo (-π) π ∧ 0 < sin (3 * φ)} from Set.ext fun φ => and_congr_right fun _ => h1 φ]
    refine assemble (E := Unit) (fun _ => 0) (fun _ => π) (fun _ => hp) (fun _ => ⟨by linarith, le_rfl⟩) (fun _ _ _ _ _ => rfl) (fun s => 0 < s) fun t h2 h3 => ?_
    rw [(sin_signs (α := π / 4) (by linarith) (by linarith) t h2 h3).1]
    exact ⟨fun h => ⟨(), h, h3⟩, fun ⟨_, h, _⟩ => h⟩
  · have h1 : ∀ φ, 0 < F c φ ↔ sin (3 * φ) < 0 := fun φ => by
      rw [F_sin]
      have h4 : c - 2 + 4 * sin (3 * φ) ^ 2 < 0 := by nlinarith [sin_sq_le_one (3 * φ)]
      constructor
      · intro h2; by_contra h3; nlinarith [mul_nonneg (not_lt.1 h3) (neg_pos.2 h4).le]
      · intro h2; nlinarith [mul_pos (neg_pos.2 h2) (neg_pos.2 h4)]
    rw [show {φ : ℝ | φ ∈ Ioo (-π) π ∧ 0 < F c φ} = {φ : ℝ | φ ∈ Ioo (-π) π ∧ sin (3 * φ) < 0} from Set.ext fun φ => and_congr_right fun _ => h1 φ]
    refine assemble (E := Unit) (fun _ => -π) (fun _ => 0) (fun _ => by linarith) (fun _ => ⟨le_rfl, by linarith⟩) (fun _ _ _ _ _ => rfl) (fun s => s < 0) fun t h2 h3 => ?_
    rw [(sin_signs (α := π / 4) (by linarith) (by linarith) t h2 h3).2.1]
    exact ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩

/-- nine intervals for `|c| < 2` -/
theorem angles_nine {c : ℝ} (hc : |c| < 2) : Nonempty ({φ : ℝ | φ ∈ Ioo (-π) π ∧ 0 < F c φ} ≃ₜ Fin 9 × ℝ) := by
  have hp := pi_pos
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  set a := √(2 - c) / 2 with ha
  have ha2 : 4 * a ^ 2 = 2 - c := by rw [ha, div_pow, sq_sqrt (by linarith)]; ring
  have ha0 : 0 < a := div_pos (sqrt_pos.2 (by linarith)) two_pos
  have ha1 : a < 1 := by nlinarith
  set α := arcsin a with hα
  have hs : sin α = a := sin_arcsin (by linarith) ha1.le
  have h0 : 0 < α := arcsin_pos.2 ha0
  have h1 : α < π / 2 := arcsin_lt_pi_div_two.2 ha1
  have h2 : ∀ φ, 0 < F c φ ↔ (sin α < sin (3 * φ) ∨ (-sin α < sin (3 * φ) ∧ sin (3 * φ) < 0)) := fun φ => by
    rw [F_sin, hs]
    set s := sin (3 * φ)
    rw [show 2 * s * (c - 2 + 4 * s ^ 2) = 8 * (s * ((s - a) * (s + a))) by linear_combination (2 * s) * ha2]
    constructor
    · intro h
      have h : 0 < s * ((s - a) * (s + a)) := by linarith
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨x, y⟩ | ⟨x, y⟩
      · left; by_contra h'; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h')) (by linarith : 0 ≤ s + a)]
      · right; refine ⟨?_, x⟩; by_contra h'; nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h')) (by linarith : 0 ≤ a - s)]
    · rintro (h | ⟨h, h'⟩)
      · have := mul_pos (by linarith : 0 < s) (mul_pos (sub_pos.2 h) (by linarith : 0 < s + a)); linarith
      · have := mul_pos (neg_pos.2 h') (mul_pos (by linarith : 0 < a - s) (by linarith : 0 < s + a)); nlinarith
  rw [show {φ : ℝ | φ ∈ Ioo (-π) π ∧ 0 < F c φ} = {φ : ℝ | φ ∈ Ioo (-π) π ∧ (sin α < sin (3 * φ) ∨ (-sin α < sin (3 * φ) ∧ sin (3 * φ) < 0))} from Set.ext fun φ => and_congr_right fun _ => h2 φ]
  have h3 := assemble (E := Fin 3) ![-π, -α, α] ![-π + α, 0, π - α] (fun e => by fin_cases e <;> simp <;> linarith) (fun e => by fin_cases e <;> simp <;> (try constructor) <;> linarith)
    (fun e e' t h h' => by
      fin_cases e <;> fin_cases e' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mem_Ioo] at h h' ⊢ <;> first | rfl | (exfalso; linarith [h.1, h.2, h'.1, h'.2]))
    (fun s => sin α < s ∨ (-sin α < s ∧ s < 0)) fun t h4 h5 => by
      obtain ⟨-, -, k3, k4⟩ := sin_signs h0 h1 t h4 h5
      rw [k3, k4]
      simp only [Fin.exists_fin_succ, Fin.exists_fin_zero_pi, mem_Ioo]
      simp
      tauto
  obtain ⟨e⟩ := h3
  exact ⟨e.trans ((Homeomorph.mk finProdFinEquiv continuous_of_discreteTopology continuous_of_discreteTopology).prodCongr (Homeomorph.refl ℝ))⟩

end MilnorFibres.PlaneArcs
end
