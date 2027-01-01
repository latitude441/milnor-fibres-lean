/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.SumNonposZero

@[expose] public section

/-!
# The charges of the simple objects are local coordinates on the space of stability conditions

HAND PROOF. `C` is a triangulated category, a stability condition `σ` has the charge `Z_σ` and the classes `P(φ)`, and `dst` is the supremum over the objects of the differences of the greatest phase, of the least phase and of the logarithm of the mass.
(1) `semi_bd`: let `dst(σ, τ) < δ` and `A` semistable of phase `φ` for `σ`. The factors of `A` for `τ` have phases within `δ` of `φ`, and the mass changes by a factor between `e^(-δ)` and `e^δ`. With `|e^(iπx) - e^(iπy)| ≤ π|x - y|` (`exp_diff`, `sum_near`) this gives `|Z_τ(A) - Z_σ(A)| ≤ |Z_σ(A)| (e^δ πδ + e^δ - 1)`. By induction on
the Harder-Narasimhan filtration, `Z_τ(E)` is continuous in `τ` for each `E` (`Z_near`, `cont_Z`).
(2) `rot_rot`, `dst_rotC`, `rotH`: the rotation of the phases by `α` keeps `dst` and has the rotation by `-α` as inverse; so it is a homeomorphism.
(3) `gap`: let the class of the objects with phases `≥ 0` be `Up X 0`, for a simple-minded collection `X`, and let the charges of the `X_i` be in the sector of the phases from `a` to `b`, `a < 1`, `0 ≤ b`. Then the phase of each semistable object is in `[a, b)` modulo `1`. Proof. Shift the object so that its phase is in `[0, 1)`. Then it is an iterated extension of the
`X_i`, so its charge is in the same convex sector (`hrt_nonneg`, `hrt_neg`).
(4) `Oset_open`: `Oset X` is the set of the `τ` with this class and with all `Im Z_τ(X_i) > 0`. By (3) no semistable object of `τ` has a phase in `[-β, β)` for a small `β > 0`. So the class of the phases `≥ 0` does not change for `dst < β`, and by (1) the second condition is open.
(5) `model`: the map `τ ↦ (Z_τ(X_i))_i` from `Oset X` to the product of the open upper half planes is a bijection by the hypothesis `S1`, it is continuous by (1), and its inverse is continuous by the metric estimate `S4b`. So it is a homeomorphism.
(6) `unitProof_S5p`, `unitProof_S5`: let `σ` have the class `Up X 0`; a charge `Z_σ(X_i)` can be real and positive. For a small `α`, `0 < α < 1/2`, the rotation by `-α` puts all these charges in the open upper half plane, and by (3) it does not change the class. So the rotated condition is in `Oset X`. The chart is the rotation, then the chart of (5), then the
multiplication of the charges by the phase that undoes the rotation.

FIDELITY. This is a support file. It states no printed result. `S1` (heart and charges give exactly one stability condition) and `S4b` (the metric estimate) are hypotheses of `model`, `unitProof_S5p` and `unitProof_S5`.
-/

open STABZ (add_zero' add_iso hn_mem hn_Z hn_nil bot_snoc top_snoc hn_bd bot_mem hn_one imr imr_sum imr_P dst_symm mass_pos dst_tri sin_neg' sin_pos' Bl bl_open bl_sub)

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD Topology Filter

namespace S5LOC

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {σ τ : Cond C}

theorem dst_lt {r : ℝ} (hd : dst σ τ < ENNReal.ofReal r) {E : C} (hE : ¬ IsZero E) {l l' : List (ℝ × C)} (h : HN σ.P E l) (h' : HN τ.P E l') :
    |top l - top l'| < r ∧ |bot l - bot l'| < r ∧ |Real.log (mass σ l / mass τ l')| < r := by
  have h1 : ENNReal.ofReal (max (max |top l - top l'| |bot l - bot l'|) |Real.log (mass σ l / mass τ l')|) ≤ dst σ τ :=
    le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le l (le_iSup_of_le l' (le_iSup_of_le h (le_iSup_of_le h' le_rfl)))))
  have h2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_of_le_right (abs_nonneg _))).1 (h1.trans_lt hd)
  rw [max_lt_iff, max_lt_iff] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

theorem ev_of {ε : ENNReal} (hε : 0 < ε) {p : Cond C → Prop} (h0 : p σ) (h : ∀ τ, dst σ τ < ε → p τ) : ∀ᶠ τ in 𝓝 σ, p τ := by
  filter_upwards [(bl_open σ hε).mem_nhds (Set.mem_insert _ _)] with τ hτ
  rcases hτ with rfl | hτ
  · exact h0
  · exact h τ hτ

theorem exp_nm (x : ℝ) : ‖Complex.exp ((Real.pi : ℂ) * x * Complex.I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

theorem Z_polar {φ : ℝ} {A : C} (hA : σ.P φ A) (h0 : ¬ IsZero A) : σ.Z A = (‖σ.Z A‖ : ℂ) * Complex.exp (Real.pi * φ * Complex.I) := by
  obtain ⟨m, hm, h⟩ := σ.charge hA h0
  have : ‖σ.Z A‖ = m := by rw [h, norm_mul, exp_nm, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
  rw [this, h]

theorem exp_diff (x y : ℝ) : ‖Complex.exp ((Real.pi : ℂ) * x * Complex.I) - Complex.exp (Real.pi * y * Complex.I)‖ ≤ Real.pi * |x - y| := by
  have h1 : Complex.exp ((Real.pi : ℂ) * x * Complex.I) - Complex.exp (Real.pi * y * Complex.I) =
      Complex.exp (Real.pi * y * Complex.I) * (Complex.exp (Complex.I * ((Real.pi * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [h1, norm_mul, exp_nm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]

theorem sum_near {δ φ : ℝ} (l : List (ℝ × C)) (h : ∀ p ∈ l, (τ.P p.1 p.2 ∧ ¬ IsZero p.2) ∧ |p.1 - φ| ≤ δ) :
    ‖(l.map fun p => τ.Z p.2).sum - (mass τ l : ℂ) * Complex.exp (Real.pi * φ * Complex.I)‖ ≤ mass τ l * (Real.pi * δ) := by
  induction l with
  | nil => simp [mass]
  | cons p l ih =>
    have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨⟨h2, h3⟩, h4⟩ := h p List.mem_cons_self
    have h5 : mass τ (p :: l) = ‖τ.Z p.2‖ + mass τ l := by simp [mass]
    have h6 : ‖τ.Z p.2 - (‖τ.Z p.2‖ : ℂ) * Complex.exp (Real.pi * φ * Complex.I)‖ ≤ ‖τ.Z p.2‖ * (Real.pi * δ) := by
      have h7 : τ.Z p.2 - (‖τ.Z p.2‖ : ℂ) * Complex.exp (Real.pi * φ * Complex.I) = (‖τ.Z p.2‖ : ℂ) * (Complex.exp (Real.pi * p.1 * Complex.I) - Complex.exp (Real.pi * φ * Complex.I)) := by
        rw [mul_sub, ← Z_polar h2 h3]
      rw [h7, norm_mul, Complex.norm_real, norm_norm]
      exact mul_le_mul_of_nonneg_left ((exp_diff _ _).trans (mul_le_mul_of_nonneg_left h4 Real.pi_pos.le)) (norm_nonneg _)
    rw [List.map_cons, List.sum_cons, h5]
    have h8 : τ.Z p.2 + (l.map fun p => τ.Z p.2).sum - ((‖τ.Z p.2‖ + mass τ l : ℝ) : ℂ) * Complex.exp (Real.pi * φ * Complex.I) =
        (τ.Z p.2 - (‖τ.Z p.2‖ : ℂ) * Complex.exp (Real.pi * φ * Complex.I)) + ((l.map fun p => τ.Z p.2).sum - (mass τ l : ℂ) * Complex.exp (Real.pi * φ * Complex.I)) := by
      push_cast; ring
    rw [h8, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h6 h1)

theorem semi_bd {δ : ℝ} (hd : dst σ τ < ENNReal.ofReal δ) {φ : ℝ} {A : C} (hA : σ.P φ A) (h0 : ¬ IsZero A) :
    ‖τ.Z A - σ.Z A‖ ≤ ‖σ.Z A‖ * (Real.exp δ * (Real.pi * δ) + (Real.exp δ - 1)) := by
  obtain ⟨l, hl⟩ := τ.hn A
  obtain ⟨a1, a2, a3⟩ := dst_lt hd h0 (hn_one hA h0) hl
  have e1 : top [(φ, A)] = φ := rfl
  have e2 : bot [(φ, A)] = φ := rfl
  have e3 : mass σ [(φ, A)] = ‖σ.Z A‖ := by simp [mass]
  have hM := mass_pos h0 (hn_one hA h0)
  have hM' := mass_pos h0 hl
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3 hM
  have hδ : 0 < δ := (abs_nonneg _).trans_lt a1
  have b1 := sum_near (τ := τ) (φ := φ) (δ := δ) l fun p hp => ⟨hn_mem hl p hp, by
    have h1 := hn_bd hl p hp
    have h2 := abs_lt.1 a1
    have h3 := abs_lt.1 a2
    exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  rw [← hn_Z hl] at b1
  have h5 := Z_polar hA h0
  set M := ‖σ.Z A‖ with hMd
  set M' := mass τ l with hMd'
  have c1 : 0 < M / M' := div_pos hM hM'
  have c2 := (Real.lt_log_iff_exp_lt c1).1 (abs_lt.1 a3).1
  have c3 := (Real.log_lt_iff_lt_exp c1).1 (abs_lt.1 a3).2
  rw [lt_div_iff₀ hM'] at c2
  rw [div_lt_iff₀ hM'] at c3
  have c4 : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have c5 : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
  have c6 : 0 < Real.exp (-δ) := Real.exp_pos _
  have d1 : M' ≤ M * Real.exp δ := by nlinarith
  have d2 : M * Real.exp (-δ) ≤ M' := by nlinarith
  have d3 : 2 ≤ Real.exp δ + Real.exp (-δ) := by nlinarith [sq_nonneg (Real.exp δ - 1)]
  have d4 : |M' - M| ≤ M * (Real.exp δ - 1) := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h6 : τ.Z A - σ.Z A = (τ.Z A - (M' : ℂ) * Complex.exp (Real.pi * φ * Complex.I)) + ((M' - M : ℝ) : ℂ) * Complex.exp (Real.pi * φ * Complex.I) := by
    conv_lhs => rw [h5]
    push_cast; ring
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, exp_nm, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_add]
  refine add_le_add (b1.trans ?_) d4
  rw [← mul_assoc M]
  exact mul_le_mul_of_nonneg_right d1 (mul_nonneg Real.pi_pos.le hδ.le)

/-- the central charge of a fixed object depends continuously on the stability condition -/
theorem Z_near (σ : Cond C) (E : C) : ∀ η : ℝ, 0 < η → ∃ ε : ENNReal, 0 < ε ∧ ∀ τ, dst σ τ < ε → ‖τ.Z E - σ.Z E‖ < η := by
  obtain ⟨l, hl⟩ := σ.hn E
  induction hl with
  | @nil E h => exact fun η hη => ⟨1, one_pos, fun τ _ => by rw [add_zero' τ.add h, add_zero' σ.add h, sub_zero, norm_zero]; exact hη⟩
  | @snoc E' E A l φ f g k _ H hA hA0 _ ih =>
    intro η hη
    obtain ⟨ε, h1, h2⟩ := ih (η / 2) (half_pos hη)
    have h3 : ∀ᶠ δ in 𝓝 (0:ℝ), ‖σ.Z A‖ * (Real.exp δ * (Real.pi * δ) + (Real.exp δ - 1)) < η / 2 := by
      have hc : Continuous fun δ : ℝ => ‖σ.Z A‖ * (Real.exp δ * (Real.pi * δ) + (Real.exp δ - 1)) := by fun_prop
      refine hc.continuousAt.eventually (gt_mem_nhds ?_)
      simpa using half_pos hη
    obtain ⟨δ, h4, h5⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
    refine ⟨min ε (ENNReal.ofReal δ), lt_min h1 (ENNReal.ofReal_pos.2 h5), fun τ hτ => ?_⟩
    have h6 := h2 τ (hτ.trans_le (min_le_left _ _))
    have h7 := (semi_bd (hτ.trans_le (min_le_right _ _)) hA hA0).trans_lt h4
    have h8 : τ.Z E = τ.Z E' + τ.Z A := τ.add _ H
    have h9 : σ.Z E = σ.Z E' + σ.Z A := σ.add _ H
    rw [h8, h9, add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith)

theorem cont_Z (E : C) : Continuous fun τ : Cond C => τ.Z E := by
  refine continuous_iff_continuousAt.2 fun σ => Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨ε, h1, h2⟩ := Z_near σ E η hη
  exact ev_of h1 (by rw [dist_self]; exact hη) fun τ hτ => by rw [dist_eq_norm]; exact h2 τ hτ

end Gen

end S5LOC

end

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD Topology Filter

namespace S5LOC

universe v u w

open CLCHART (Hhalf)

theorem imr_add (φ : ℝ) (z w : ℂ) : imr φ (z + w) = imr φ z + imr φ w := by unfold imr; rw [add_mul, Complex.add_im]

theorem imr_cont (z : ℂ) : Continuous fun φ : ℝ => imr φ z := by unfold imr; fun_prop

theorem imr_zero (z : ℂ) : imr 0 z = z.im := by simp [imr]

theorem imr_one_add (x : ℝ) (z : ℂ) : imr (1 + x) z = - imr x z := by
  unfold imr
  have : Complex.exp (-((Real.pi : ℂ) * ((1 + x : ℝ) : ℂ) * Complex.I)) = - Complex.exp (-(Real.pi * x * Complex.I)) := by
    rw [show -((Real.pi : ℂ) * ((1 + x : ℝ) : ℂ) * Complex.I) = -(Real.pi * x * Complex.I) - Real.pi * Complex.I by push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [this, mul_neg, Complex.neg_im]

/-- the open upper half plane is in `Hhalf` -/
theorem mem_Hhalf {z : ℂ} (h : 0 < z.im) : z ∈ CLCHART.Hhalf :=
  ⟨fun h0 => by rw [h0] at h; exact lt_irrefl _ h, Complex.arg_nonneg_iff.2 h.le, Complex.arg_lt_pi_iff.2 (Or.inr h.ne')⟩

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w} {X : B → C} {σ τ : Cond C}

/-- the class of the objects with all HN phases in `[a, a+1)`; `Hw σ 0` is `SMCD.Hc σ` -/
def Hw (σ : Cond C) (a : ℝ) (E : C) : Prop := ∃ l, HN σ.P E l ∧ ∀ p ∈ l, a ≤ p.1 ∧ p.1 < a + 1

theorem hw_zero (σ : Cond C) (E : C) : Hw σ 0 E ↔ Hc σ E := by unfold Hw Hc; simp

theorem hrt_nonneg {a : ℝ} (h : ∀ i, 0 ≤ imr a (τ.Z (X i))) {E : C} (hE : Hrt X E) : 0 ≤ imr a (τ.Z E) := by
  induction hE with
  | zero h0 => rw [add_zero' τ.add h0]; simp [imr]
  | base h0 => obtain ⟨i, ⟨e⟩⟩ := h0; rw [add_iso τ.add e]; exact h i
  | @step A E D f g k H _ _ h1 h2 =>
    have h3 : τ.Z E = τ.Z A + τ.Z D := τ.add _ H
    rw [h3, imr_add]; exact add_nonneg h1 h2

theorem hrt_neg {b : ℝ} (h : ∀ i, imr b (τ.Z (X i)) < 0) {E : C} (hE : Hrt X E) : IsZero E ∨ imr b (τ.Z E) < 0 := by
  induction hE with
  | zero h0 => exact Or.inl h0
  | base h0 => obtain ⟨i, ⟨e⟩⟩ := h0; rw [add_iso τ.add e]; exact Or.inr (h i)
  | @step A E D f g k H _ _ h1 h2 =>
    have h3 : τ.Z E = τ.Z A + τ.Z D := τ.add _ H
    have hz : imr b 0 = 0 := by simp [imr]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · have h4 : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ H).1 h1
      exact Or.inl (h2.of_iso (asIso g))
    · right; rw [h3, add_zero' τ.add h1, zero_add]; exact h2
    · right; rw [h3, add_zero' τ.add h2, add_zero]; exact h1
    · right; rw [h3, imr_add]; exact add_neg h1 h2

/-- the rotation is a bijection, with the inverse `rotC (-α)` -/
theorem cond_ext {σ τ : Cond C} (h : ∀ E, σ.Z E = τ.Z E) (h' : ∀ φ E, σ.P φ E ↔ τ.P φ E) : σ = τ := by
  have h1 : σ.Z = τ.Z := funext h
  have h2 : σ.P = τ.P := funext fun φ => funext fun E => propext (h' φ E)
  cases σ; cases τ
  cases h1; cases h2; rfl

theorem rot_rot {a b : ℝ} (h : a + b = 0) (σ : Cond C) : rotC a (rotC b σ) = σ := by
  refine cond_ext (fun E => ?_) fun φ E => ?_
  · change Complex.exp (-(Real.pi * a * Complex.I)) * (Complex.exp (-(Real.pi * b * Complex.I)) * σ.Z E) = σ.Z E
    have h1 : (a : ℂ) + b = 0 := by exact_mod_cast h
    rw [← mul_assoc, ← Complex.exp_add, show -((Real.pi : ℂ) * a * Complex.I) + -(Real.pi * b * Complex.I) = -(Real.pi * (a + b) * Complex.I) by ring, h1]
    simp
  · change σ.P (φ + a + b) E ↔ σ.P φ E
    rw [add_assoc, h, add_zero]

theorem dst_rotC (α : ℝ) (σ τ : Cond C) : dst (rotC α σ) (rotC α τ) = dst σ τ := by
  have h : ∀ (α : ℝ) (σ τ : Cond C), dst (rotC α σ) (rotC α τ) ≤ dst σ τ := fun α σ τ => dst_rot α (fun _ _ => id) (fun _ _ => id) (fun _ => nrm α _) fun _ => nrm α _
  refine le_antisymm (h α σ τ) ?_
  have := h (-α) (rotC α σ) (rotC α τ)
  rwa [rot_rot (neg_add_cancel α), rot_rot (neg_add_cancel α)] at this

theorem rot_cont (α : ℝ) : Continuous (rotC (C := C) α) := continuous_def.2 fun V hV σ hσ => by
  obtain ⟨ε, h1, h2⟩ := hV _ hσ
  exact ⟨ε, h1, fun τ hτ => h2 _ (by rw [dst_rotC]; exact hτ)⟩

/-- the rotation by `α`, as a homeomorphism -/
noncomputable def rotH (α : ℝ) : Cond C ≃ₜ Cond C where
  toFun := rotC α
  invFun := rotC (-α)
  left_inv := rot_rot (neg_add_cancel α)
  right_inv := rot_rot (add_neg_cancel α)
  continuous_toFun := rot_cont α
  continuous_invFun := rot_cont (-α)

variable [Linear ℂ C] [IsTriangulated C]

/-- **the gap**: if the charges of the simple objects of the heart lie in a sector, the phases of all semistable objects lie in this sector modulo 1 -/
theorem gap (hX : SMC X) (hU : ∀ E, Uc τ E ↔ Up X 0 E) {a b : ℝ} (ha1 : a < 1) (hb0 : 0 ≤ b) (h1 : ∀ i, 0 ≤ imr a (τ.Z (X i))) (h2 : ∀ i, imr b (τ.Z (X i)) < 0)
    {φ : ℝ} {A : C} (hA : τ.P φ A) (h0 : ¬ IsZero A) : ∃ n : ℤ, a ≤ φ - n ∧ φ - n < b := by
  have hf0 := Int.floor_le φ
  have hf1 := Int.lt_floor_add_one φ
  have hA' : τ.P (φ + ((-⌊φ⌋ : ℤ) : ℝ)) (A⟦(-⌊φ⌋ : ℤ)⟧) := (P_sh φ A _).2 hA
  have h0' : ¬ IsZero (A⟦(-⌊φ⌋ : ℤ)⟧) := fun h => h0 ((isZero_shift _).1 h)
  have e : φ + ((-⌊φ⌋ : ℤ) : ℝ) = φ - ⌊φ⌋ := by push_cast; ring
  rw [e] at hA'
  have hH : Hrt X (A⟦(-⌊φ⌋ : ℤ)⟧) := ((s2 τ).2.2.2 X hX hU _).2 ⟨_, hn_one hA' h0', fun p hp => by
    rw [List.mem_singleton.1 hp]; exact ⟨by linarith, by linarith⟩⟩
  refine ⟨⌊φ⌋, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨m, hm, h3⟩ := imr_P a hA' h0'
    have h4 := hrt_nonneg h1 hH
    rw [h3] at h4
    exact absurd h4 (not_le.2 (mul_neg_of_pos_of_neg hm (sin_neg' (by linarith) (by linarith))))
  · by_contra hc
    push Not at hc
    obtain ⟨m, hm, h3⟩ := imr_P b hA' h0'
    have h4 := (hrt_neg h2 hH).resolve_left h0'
    rw [h3] at h4
    refine absurd h4 (not_lt.2 (mul_nonneg hm.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith)) ?_)))
    nlinarith [Real.pi_pos]

/-- the source of the model chart: `Up X 0` is the class of the phases `≥ 0` and the charges of the `X i` are in the open upper half plane -/
def Oset (X : B → C) : Set (Cond C) := {τ | (∀ E, Uc τ E ↔ Up X 0 E) ∧ ∀ i, 0 < (τ.Z (X i)).im}

/-- the target of the model chart -/
def Hset (B : Type w) : Set (B → ℂ) := {z | ∀ i, 0 < (z i).im}

theorem Hset_open [Finite B] : IsOpen (Hset B) := isOpen_iff_mem_nhds.2 fun z hz => by
  have : ∀ᶠ w in 𝓝 z, ∀ i, 0 < (w i).im := eventually_all.2 fun i =>
    (Complex.continuous_im.comp (continuous_apply i)).continuousAt.eventually (lt_mem_nhds (hz i))
  exact this

theorem Oset_open [Finite B] (hX : SMC X) : IsOpen (Oset X) := isOpen_iff_mem_nhds.2 fun τ ⟨hU, hI⟩ => by
  have h1 : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i, 0 < imr x (τ.Z (X i)) ∧ 0 < imr (-x) (τ.Z (X i)) := eventually_all.2 fun i => by
    have c := imr_cont (τ.Z (X i))
    refine (c.continuousAt.eventually (lt_mem_nhds ?_)).and ((c.comp continuous_neg).continuousAt.eventually (lt_mem_nhds ?_))
    · change 0 < imr 0 _; rw [imr_zero]; exact hI i
    · change 0 < imr (-0) _; rw [neg_zero, imr_zero]; exact hI i
  obtain ⟨β, h2, h3, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num))).exists
  have hg : ∀ {φ : ℝ} {A : C}, τ.P φ A → ¬ IsZero A → -β ≤ φ → β ≤ φ := fun {φ A} hA h0 hφ => by
    obtain ⟨n, a1, a2⟩ := gap hX hU (a := β) (b := 1 + -β) (by linarith) (by linarith) (fun i => (h2 i).1.le) (fun i => by rw [imr_one_add]; exact neg_neg_of_pos (h2 i).2) hA h0
    have a3 : (-1 : ℝ) < n := by linarith
    have a4 : (0:ℝ) ≤ n := by have : (-1:ℤ) < n := by exact_mod_cast a3
                              exact_mod_cast (show (0:ℤ) ≤ n by omega)
    linarith
  have h5 : ∀ᶠ τ' in 𝓝 τ, ∀ E, Uc τ' E ↔ Up X 0 E := ev_of (ENNReal.ofReal_pos.2 h3) hU fun τ' hd E => by
    rw [← hU E]
    by_cases hE : IsZero E
    · exact ⟨fun _ => ⟨[], .nil hE, by simp⟩, fun _ => ⟨[], .nil hE, by simp⟩⟩
    constructor
    · rintro ⟨l', hl', b1⟩
      obtain ⟨l, hl⟩ := τ.hn E
      refine ⟨l, hl, fun p hp => ?_⟩
      have b2 := (abs_lt.1 (dst_lt hd hE hl hl').2.1).1
      obtain ⟨q, hq, b3⟩ : ∃ q ∈ l', q.1 = bot l' := bot_mem hl' (hn_ne hl' hE)
      have b4 := b1 q hq
      have b5 := (hn_bd hl p hp).1
      exact h3.le.trans (hg (hn_mem hl p hp).1 (hn_mem hl p hp).2 (by linarith))
    · rintro ⟨l, hl, b1⟩
      obtain ⟨l', hl'⟩ := τ'.hn E
      refine ⟨l', hl', fun p hp => ?_⟩
      have b2 := (abs_lt.1 (dst_lt hd hE hl hl').2.1).2
      obtain ⟨q, hq, b3⟩ : ∃ q ∈ l, q.1 = bot l := bot_mem hl (hn_ne hl hE)
      have b4 := hg (hn_mem hl q hq).1 (hn_mem hl q hq).2 (by linarith [b1 q hq])
      have b5 := (hn_bd hl' p hp).1
      linarith
  have h6 : ∀ᶠ τ' in 𝓝 τ, ∀ i, 0 < (τ'.Z (X i)).im := eventually_all.2 fun i =>
    (Complex.continuous_im.comp (cont_Z (X i))).continuousAt.eventually (lt_mem_nhds (hI i))
  exact h5.and h6

end Gen

section Nodes

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C] (B : Type w)

/-- **S1, heart and charges give one stability condition**: let `K_0(C)` be free of rank `|B|`, `X` a simple-minded collection, `z i ∈ ℍ` (the half-plane `0 ≤ arg z < π`). There is exactly one stability condition `σ` with `Z_σ(X i) = z i`
and `U_σ = Up X 0`. -/
def S1 : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∀ z : B → ℂ, (∀ i, z i ∈ Hhalf) → ∃! σ : Cond C, (∀ i, σ.Z (X i) = z i) ∧ ∀ E, Uc σ E ↔ Up X 0 E

/-- **S4 (b), the metric estimate**: let `X` be a simple-minded collection and let `Hrt X` be the class of the phases in `[a, a+1)` for `σ`. For each `ε > 0` there is `δ > 0`: each `σ'` for which `Hrt X` is also the class of the phases in `[a, a+1)`,
and with `|Z_σ'(X i) - Z_σ(X i)| < δ` for all `i`, has `dst σ σ' < ε`. (The plan has `a = -α`.) -/
def S4b : Prop := ∀ [Finite B] (X : B → C), SMC X → ∀ (a : ℝ) (σ : Cond C), (∀ E, Hrt X E ↔ Hw σ a E) → ∀ ε : ENNReal, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∀ σ' : Cond C, (∀ E, Hrt X E ↔ Hw σ' a E) → (∀ i, ‖σ'.Z (X i) - σ.Z (X i)‖ < δ) → dst σ σ' < ε

/-- **S5, the charges of the simple objects are local coordinates**: let `K_0(C)` be free of rank `|B|`, `X` a simple-minded collection, `U_σ = Up X 0`. There are `0 < α < 1` and a homeomorphism `e` from an open neighbourhood of `σ` to an open set of `ℂ^B`,
with `e τ = (Z_τ(X i))_i`, such that for each `τ` in this neighbourhood `Hrt X` is the class of the phases in `[-α, 1-α)`. (The section `s` of the plan is `e⁻¹`.) -/
def S5 : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∀ σ : Cond C, (∀ E, Uc σ E ↔ Up X 0 E) →
  ∃ (α : ℝ) (e : OpenPartialHomeomorph (Cond C) (B → ℂ)), 0 < α ∧ α < 1 ∧ σ ∈ e.source ∧ (∀ τ ∈ e.source, ∀ i, e τ i = τ.Z (X i)) ∧ ∀ τ ∈ e.source, ∀ E, Hrt X E ↔ Hw τ (-α) E

/-- S5 with more clauses for the users: `α ≤ 1/2`; the target is the set of all charges with phases in `(-α, 1-α)`; the source is given by the class; each `τ` in the source has its class in the interval of `X` -/
def S5p : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∀ σ : Cond C, (∀ E, Uc σ E ↔ Up X 0 E) →
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∃ h : OpenPartialHomeomorph (Cond C) (B → ℂ), σ ∈ h.source ∧ (∀ τ, h τ = fun i => τ.Z (X i)) ∧
    h.target = {z | ∀ i, 0 < (Complex.exp (Real.pi * α * Complex.I) * z i).im} ∧ ∀ τ ∈ h.source, (∀ E, Hrt X E ↔ Hw τ (-α) E) ∧ (∀ E, Up X 1 E → Uc τ E) ∧ ∀ E, Uc τ E → Up X 0 E

/-- the model chart: the charges are a homeomorphism from `Oset X` to the product of the open upper half planes -/
def Model : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → Nonempty (Cond C) →
  ∃ h : OpenPartialHomeomorph (Cond C) (B → ℂ), h.source = Oset X ∧ h.target = Hset B ∧ ∀ τ, h τ = fun i => τ.Z (X i)

variable {C B}

theorem model [IsTriangulated C] (h1 : S1 C B) (h4 : S4b C B) : Model C B := by
  intro _ b X hX ⟨σ₀⟩
  have ex : ∀ z : B → ℂ, ∃ σ : Cond C, z ∈ Hset B → (∀ i, σ.Z (X i) = z i) ∧ ∀ E, Uc σ E ↔ Up X 0 E := fun z => by
    by_cases hz : z ∈ Hset B
    · obtain ⟨σ, h, -⟩ := h1 b X hX z fun i => mem_Hhalf (hz i)
      exact ⟨σ, fun _ => h⟩
    · exact ⟨σ₀, fun h => absurd h hz⟩
  choose s hs using ex
  have hO : ∀ z ∈ Hset B, s z ∈ Oset X := fun z hz => ⟨(hs z hz).2, fun i => by rw [(hs z hz).1 i]; exact hz i⟩
  have hH : ∀ τ : Cond C, (∀ E, Uc τ E ↔ Up X 0 E) → ∀ E, Hrt X E ↔ Hw τ 0 E := fun τ hτ E => ((s2 τ).2.2.2 X hX hτ E).trans (hw_zero τ E).symm
  refine ⟨{ toFun := fun τ i => τ.Z (X i), invFun := s, source := Oset X, target := Hset B
            map_source' := fun τ hτ => hτ.2, map_target' := hO
            left_inv' := fun τ hτ => ?_, right_inv' := fun z hz => funext (hs z hz).1
            open_source := Oset_open hX, open_target := Hset_open
            continuousOn_toFun := (continuous_pi fun i => cont_Z (X i)).continuousOn
            continuousOn_invFun := fun z hz => ?_ }, rfl, rfl, fun _ => rfl⟩
  · have h5 : (fun i => τ.Z (X i)) ∈ Hset B := hτ.2
    exact (h1 b X hX _ fun i => mem_Hhalf (h5 i)).unique (hs _ h5) ⟨fun _ => rfl, hτ.1⟩
  · intro W hW
    obtain ⟨V, hVW, hV, hzV⟩ := mem_nhds_iff.1 hW
    obtain ⟨ε, h5, h6⟩ := hV _ hzV
    obtain ⟨δ, h7, h8⟩ := h4 X hX 0 (s z) (hH _ (hs z hz).2) ε h5
    have h9 : ∀ᶠ z' in 𝓝 z, ∀ i, ‖z' i - z i‖ < δ := eventually_all.2 fun i => by
      have hc : Continuous fun z' : B → ℂ => ‖z' i - z i‖ := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using h7))
    change s ⁻¹' W ∈ 𝓝[Hset B] z
    filter_upwards [h9.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z' h10 h11
    exact hVW (h6 _ (h8 _ (hH _ (hs z' h11).2) fun i => by rw [(hs z' h11).1 i, (hs z hz).1 i]; exact h10 i))

/-- the multiplication by a phase -/
noncomputable def scl (α : ℝ) : (B → ℂ) ≃ₜ (B → ℂ) where
  toFun z i := Complex.exp (-(Real.pi * α * Complex.I)) * z i
  invFun z i := Complex.exp (Real.pi * α * Complex.I) * z i
  left_inv z := funext fun i => by change _ * (_ * _) = _; rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  right_inv z := funext fun i => by change _ * (_ * _) = _; rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem rot_im (α : ℝ) (σ : Cond C) (E : C) : ((rotC (-α) σ).Z E).im = imr (-α) (σ.Z E) := by
  change (Complex.exp (-(Real.pi * ((-α : ℝ) : ℂ) * Complex.I)) * σ.Z E).im = _
  unfold imr; rw [mul_comm]

theorem unitProof_S5p [IsTriangulated C] (h1 : S1 C B) (h4 : S4b C B) : S5p C B := by
  intro _ b X hX σ hU
  have hH := (s2 σ).2.2.2 X hX hU
  have e0 : ∀ i, 0 ≤ imr 0 (σ.Z (X i)) ∧ ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < imr (-α) (σ.Z (X i)) := fun i => by
    obtain ⟨l, hl, a1⟩ := (hH (X i)).1 (hrt_gen X i)
    have hne := hn_ne hl (hX.nz i)
    have a2 : ∀ φ, imr φ (σ.Z (X i)) = (l.map fun p => imr φ (σ.Z p.2)).sum := fun φ => by rw [hn_Z hl, imr_sum, List.map_map]; rfl
    constructor
    · rw [a2]
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨m, hm, a3⟩ := imr_P 0 (hn_mem hl p hp).1 (hn_mem hl p hp).2
      have a4 := a1 p hp
      rw [a3, sub_zero]
      exact mul_nonneg hm.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le a4.1) (by nlinarith [Real.pi_pos]))
    · have a5 : ∀ᶠ α in 𝓝[>] (0:ℝ), ∀ p ∈ {p | p ∈ l}, 0 < α ∧ α < 1 - p.1 := (eventually_all_finite (List.finite_toSet l)).2 fun p hp => Ioo_mem_nhdsGT (by linarith [(a1 p hp).2])
      filter_upwards [a5] with α a6
      rw [a2]
      refine List.sum_pos _ (fun x hx => ?_) fun h => hne (List.map_eq_nil_iff.1 h)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨m, hm, a3⟩ := imr_P (-α) (hn_mem hl p hp).1 (hn_mem hl p hp).2
      have a4 := a1 p hp
      have a7 := a6 p hp
      rw [a3]
      exact mul_pos hm (sin_pos' (by linarith) (by linarith))
  obtain ⟨α, h5, h6, h7⟩ := ((eventually_all.2 fun i => (e0 i).2).and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨M, m1, m2, m3⟩ := model h1 h4 b X hX ⟨σ⟩
  have hρ : rotC (-α) σ ∈ Oset X := by
    refine ⟨fun E => ?_, fun i => by rw [rot_im]; exact h5 i⟩
    rw [← hU E]
    constructor
    · rintro ⟨l, hl, a1⟩
      have a2 := hn_rot (P' := σ.P) (-α) (fun _ _ h => h) hl
      refine ⟨_, a2, fun p hp => ?_⟩
      have a3 : -α ≤ p.1 := by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; have := a1 q hq; change -α ≤ q.1 + -α; linarith
      obtain ⟨n, a4, a5⟩ := gap hX hU (a := 0) (b := 1 + -α) one_pos (by linarith) (fun i => (e0 i).1) (fun i => by rw [imr_one_add]; exact neg_neg_of_pos (h5 i)) (hn_mem a2 p hp).1 (hn_mem a2 p hp).2
      have a6 : (-1 : ℝ) < n := by linarith
      have a7 : (0:ℝ) ≤ n := by have : (-1:ℤ) < n := by exact_mod_cast a6
                                exact_mod_cast (show (0:ℤ) ≤ n by omega)
      linarith
    · rintro ⟨l, hl, a1⟩
      refine ⟨_, hn_rot (P' := (rotC (-α) σ).P) α (fun φ E h => by change σ.P (φ + α + -α) E; rw [add_neg_cancel_right]; exact h) hl, fun p hp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := a1 q hq
      change 0 ≤ q.1 + α; linarith
  refine ⟨α, h6, h7.le, ((rotH (-α)).transOpenPartialHomeomorph M).transHomeomorph (scl α), ?_, fun τ => ?_, ?_, fun τ hτ => ?_⟩
  · change rotC (-α) σ ∈ M.source
    rw [m1]; exact hρ
  · change scl α (M (rotC (-α) τ)) = _
    rw [m3]
    funext i
    have := congrArg (fun ρ : Cond C => ρ.Z (X i)) (rot_rot (add_neg_cancel α) τ)
    exact this
  · change (scl α).symm ⁻¹' M.target = _
    rw [m2]; rfl
  · replace hτ : rotC (-α) τ ∈ Oset X := by rw [← m1]; exact hτ
    have a0 : ∀ E, Uc τ E → Uc (rotC (-α) τ) E := by
      rintro E ⟨l, hl, a1⟩
      refine ⟨_, hn_rot (P' := (rotC (-α) τ).P) α (fun φ E h => by change τ.P (φ + α + -α) E; rw [add_neg_cancel_right]; exact h) hl, fun p hp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := a1 q hq
      change 0 ≤ q.1 + α; linarith
    refine ⟨fun E => ((s2 _).2.2.2 X hX hτ.1 E).trans ⟨?_, ?_⟩, fun E hE => ?_, fun E hE => (hτ.1 E).1 (a0 E hE)⟩
    · rintro ⟨l, hl, a1⟩
      refine ⟨_, hn_rot (P' := τ.P) (-α) (fun _ _ h => h) hl, fun p hp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := a1 q hq
      change -α ≤ q.1 + -α ∧ q.1 + -α < -α + 1
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨l, hl, a1⟩
      refine ⟨_, hn_rot (P' := (rotC (-α) τ).P) α (fun φ E h => by change τ.P (φ + α + -α) E; rw [add_neg_cancel_right]; exact h) hl, fun p hp => ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := a1 q hq
      change 0 ≤ q.1 + α ∧ q.1 + α < 1
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨l, hl, a1⟩ := (hτ.1 _).2 ((up_shift (-1) (by norm_num : (1:ℤ) + -1 = 0)).2 hE)
      have a2 : Ph τ (Set.Ici (-α)) (E⟦(-1:ℤ)⟧) := hn_ph (hn_rot (P' := τ.P) (-α) (fun _ _ h => h) hl) fun p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have := a1 q hq
        change -α ≤ q.1 + -α; linarith
      have a3 : Ph τ (Set.Ici 0) (E⟦(-1:ℤ)⟧⟦(1:ℤ)⟧) := Ph.shift 1 (fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; push_cast; linarith) a2
      exact (uc_iff E).2 (ExtCl.iso a3 ((shiftEquiv C (1:ℤ)).counitIso.app E).symm)

theorem unitProof_S5 [IsTriangulated C] (h1 : S1 C B) (h4 : S4b C B) : S5 C B := by
  intro _ b X hX σ hU
  obtain ⟨α, h2, h2', h, h3, h5, -, h6⟩ := unitProof_S5p h1 h4 b X hX σ hU
  exact ⟨α, h, h2, h2'.trans_lt (by norm_num), h3, fun τ _ i => congrFun (h5 τ) i, fun τ hτ => (h6 τ hτ).1⟩

end Nodes

end S5LOC

end
