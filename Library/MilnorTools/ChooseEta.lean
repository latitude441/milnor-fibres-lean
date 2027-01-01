/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Mathlib
public import Library.MilnorTools.SumNonposZero

@[expose] public section

/-!
# Nearby charges on one heart give nearby stability conditions

HAND PROOF. The file proves `unitProof_METRIC`: the triangle inequality for masses implies that two stability conditions σ, τ on one heart with finitely many simple objects X_i are near when their charges are near.
(1) If the charges of the factors lie in a sector, the mass is bounded by a linear function of the charge (`mass_im`).
(2) There are finitely many X_i. So a small change of the charges of the X_i gives |Z_τ(E) − Z_σ(E)| ≤ η |Z_σ(E)| for all E in the heart (`near_of`). The proof is an induction over extensions, with a linear form that is positive on the X_i.
(3) Let ψ + e ≤ φ and η < sin(πe/2). Then each map from a σ-semistable object of phase φ to a τ-semistable object of phase ψ is 0 (`key0`, `key`). If not, its image I in the heart has σ-phases ≥ φ and τ-phases ≤ ψ, and the imaginary parts of the two charges in the middle direction are against the bound of (2). Shifts reduce the general case to one heart.
(4) So the top phases, and the bottom phases, for σ and τ differ by at most e (`top_le`, `bot_le`).
(5) By the triangle inequality and induction on the filtration, sin(π(1/2 − e)) · mass_τ ≤ (1 + η) · mass_σ (`mass_semi`, `mass_le`).
(6) So the distance is at most the maximum of e and log((1 + η) / sin(π(1/2 − e))) (`dst_le`). This is small for small e and η (`choose_eta`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

open STABZ (hn_mem hn_nil bot_snoc top_snoc hn_bd mass_pos)

namespace METR

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

universe v u w

section Stmt

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {C} in
/-- the class of the objects with all HN phases in `[a, a+1)` (the text of `SKEL.Hw`) -/
def Hw (σ : Cond C) (a : ℝ) (E : C) : Prop := ∃ l, HN σ.P E l ∧ ∀ p ∈ l, a ≤ p.1 ∧ p.1 < a + 1

def S4a : Prop := ∀ (σ : Cond C) (T : Triangle C), T ∈ distTriang C → ∀ lA lE lD : List (ℝ × C),
  HN σ.P T.obj₁ lA → HN σ.P T.obj₂ lE → HN σ.P T.obj₃ lD → mass σ lE ≤ mass σ lA + mass σ lD

/-- **S4 (b)** (the text of `SKEL.S4b`): let `Hrt X` be the class of the phases in `[a, a+1)` for `σ`. For each `ε > 0` there is `δ > 0` such that each `σ'` with the same class for the same window and with
`|σ'.Z (X i) - σ.Z (X i)| < δ` for all `i` has `dst σ σ' < ε`. -/
def S4b (B : Type w) [Linear ℂ C] : Prop := ∀ [Finite B] (X : B → C), SMC X → ∀ (a : ℝ) (σ : Cond C), (∀ E, Hrt X E ↔ Hw σ a E) → ∀ ε : ENNReal, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∀ σ' : Cond C, (∀ E, Hrt X E ↔ Hw σ' a E) → (∀ i, ‖σ'.Z (X i) - σ.Z (X i)‖ < δ) → dst σ σ' < ε

end Stmt

def UNIT_METRIC : Prop := ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [Linear ℂ C] (B : Type w), S4a C → S4b C B

end METR

namespace METR

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

universe v u w

/-- the imaginary part of `z e^(-iπχ)` -/
noncomputable def im (χ : ℝ) (z : ℂ) : ℝ := (z * Complex.exp (-(Real.pi * χ * Complex.I))).im

theorem im_add (χ : ℝ) (a b : ℂ) : im χ (a + b) = im χ a + im χ b := by unfold im; rw [add_mul, Complex.add_im]

theorem im_zero (χ : ℝ) : im χ 0 = 0 := by simp [im]

theorem im_sub (χ : ℝ) (a b : ℂ) : im χ (a - b) = im χ a - im χ b := by unfold im; rw [sub_mul, Complex.sub_im]

theorem im_le (χ : ℝ) (z : ℂ) : im χ z ≤ ‖z‖ := by
  refine (Complex.abs_im_le_norm _).trans' (le_abs_self _) |>.trans ?_
  have h : -(Real.pi * χ * Complex.I : ℂ) = ((-(Real.pi * χ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem im_exp (χ m ψ : ℝ) : im χ (m * Complex.exp (Real.pi * ψ * Complex.I)) = m * Real.sin (Real.pi * (ψ - χ)) := by
  unfold im
  have h2 : (m : ℂ) * Complex.exp (Real.pi * ψ * Complex.I) * Complex.exp (-(Real.pi * χ * Complex.I)) = (m : ℂ) * Complex.exp (((Real.pi * (ψ - χ) : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem sin_lb {a x : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ 1 - a) : Real.sin (Real.pi * a) ≤ Real.sin (Real.pi * x) := by
  have hp := Real.pi_pos
  rcases le_total x (1 / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  · rw [← Real.sin_pi_sub (Real.pi * x)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)

theorem fin_max {B : Type*} [Finite B] (f : B → ℝ) {M : ℝ} (h : ∀ i, f i < M) : ∃ θ < M, ∀ i, f i ≤ θ := by
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨M - 1, by linarith, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max f
    exact ⟨f i, h i, hi⟩

open scoped ZeroObject

set_option linter.unusedSectionVars false

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {P : ℝ → C → Prop} {σ τ : Cond C}

theorem tmk {A E D : C} {f : A ⟶ E} {g : E ⟶ D} {h : D ⟶ A⟦(1:ℤ)⟧} (H : Triangle.mk f g h ∈ distTriang C) : Tri A E D := ⟨f, g, h, H⟩

theorem hn_one {φ : ℝ} {E : C} (h : P φ E) (hE : ¬ IsZero E) : HN P E [(φ, E)] :=
  .snoc (l := []) (0 : (0 : C) ⟶ E) (𝟙 E) 0 (.nil (isZero_zero C)) (contractible_distinguished₁ E) h hE fun _ hp => absurd hp List.not_mem_nil

theorem hn_hzR {E Y : C} {l : List (ℝ × C)} (h : HN P E l) : (∀ p ∈ l, HZ Y p.2) → HZ Y E := by
  induction h with
  | nil h0 => exact fun _ => HZ.tgt h0
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    exact fun H => (tmk h2).hzR (ih fun p hp => H p (List.mem_append_left _ hp)) (H _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem hn_hzL {E Y : C} {l : List (ℝ × C)} (h : HN P E l) : (∀ p ∈ l, HZ p.2 Y) → HZ E Y := by
  induction h with
  | nil h0 => exact fun _ => HZ.src h0
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    exact fun H => (tmk h2).hzL (ih fun p hp => H p (List.mem_append_left _ hp)) (H _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- a non-zero map from a factor of the largest phase -/
theorem hom_top {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : l ≠ []) : ∃ p ∈ l, p.1 = top l ∧ ¬ HZ p.2 E := by
  induction h with
  | nil h0 => exact absurd rfl hl
  | @snoc E' E A l φ f g k h1 h2 h3 h4 h5 ih =>
    rw [top_snoc]
    split_ifs with h
    · subst h
      obtain ⟨e⟩ := (tmk h2).iso₂₃ (hn_nil h1)
      exact ⟨(φ, A), by simp, rfl, fun H => h4 (H.isoR e.symm).self⟩
    · obtain ⟨p, hp, hp1, hp2⟩ := ih h
      refine ⟨p, List.mem_append_left _ hp, hp1, fun H => hp2 ?_⟩
      refine (tmk h2).inv.hzR ?_ H
      refine (hz_shift 1).1 (HZ.isoR ?_ ((shc A (by norm_num : (-1:ℤ) + 1 = 0)).trans (sh0 A)))
      exact σ.hom ((h5 p hp).trans (lt_add_one _)) (σ.shift.2 (hn_mem h1 p hp).1) h3

/-- a non-zero map to the factor of the smallest phase -/
theorem hom_bot {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : l ≠ []) : ∃ p ∈ l, p.1 = bot l ∧ ¬ HZ E p.2 := by
  cases h with
  | nil h0 => exact absurd rfl hl
  | @snoc E' E A l φ f g k h1 h2 h3 h4 h5 =>
    refine ⟨(φ, A), by simp, (bot_snoc _ _).symm, fun H => h4 ((tmk h2).zero₃ H ?_)⟩
    rw [← hz_shift (-1)]
    refine HZ.isoL ?_ ((shc E' (by norm_num : (1:ℤ) + -1 = 0)).trans (sh0 E'))
    refine hn_hzL h1 fun p hp => (hz_shift 1).1 (HZ.isoR ?_ ((shc A (by norm_num : (-1:ℤ) + 1 = 0)).trans (sh0 A)))
    exact σ.hom ((h5 p hp).trans (lt_add_one _)) (σ.shift.2 (hn_mem h1 p hp).1) h3

theorem hn_zero {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hE : IsZero E) : l = [] := by
  by_contra hl
  obtain ⟨p, _, _, h2⟩ := hom_bot h hl
  exact h2 (HZ.src hE)

theorem P_up {φ : ℝ} {E : C} (h : σ.P φ E) (n : ℤ) : σ.P (φ + n) (E⟦n⟧) := by
  induction n using Int.induction_on with
  | zero => simpa using σ.iso h (sh0 E).symm
  | succ n ih =>
    have := σ.iso (σ.shift.2 ih) (shc E rfl)
    push_cast at this ⊢
    rwa [← add_assoc]
  | pred n ih =>
    refine σ.shift.1 (σ.iso ?_ (shc E (by ring : (-(n:ℤ) - 1) + 1 = -n)).symm)
    have h1 : φ + ((-(n:ℤ) - 1 : ℤ) : ℝ) + 1 = φ + ((-(n:ℤ) : ℤ) : ℝ) := by push_cast; ring
    rwa [h1]

section Zf

variable {f : C → ℂ} (hf : ∀ T ∈ distTriang C, f T.obj₂ = f T.obj₁ + f T.obj₃)

include hf

theorem Z_tri {A E D : C} (h : Tri A E D) : f E = f A + f D := by
  obtain ⟨a, b, c, h⟩ := h
  exact hf _ h

theorem Z_zero {E : C} (h : IsZero E) : f E = 0 := by
  have := Z_tri hf (tri_zero_right (Iso.refl E) h)
  simpa using this

theorem Z_iso {E F : C} (e : E ≅ F) : f E = f F := by
  have := Z_tri hf (tri_zero_right e (isZero_zero C))
  rw [Z_zero hf (isZero_zero C), add_zero] at this
  exact this.symm

theorem Z_one (E : C) : f (E⟦(1:ℤ)⟧) = -f E := by
  have h1 := Z_tri hf (tri_zero_right (Iso.refl E) (isZero_zero C)).rot
  have h2 := Z_tri hf (tri_zero_right (Iso.refl E) (isZero_zero C)).rot.rot
  have h3 := Z_zero hf (isZero_zero C)
  rw [h3] at h1
  linear_combination -h1

/-- one sign for all additive functions -/
theorem Z_sh (E : C) (n : ℤ) : f (E⟦n⟧) = (-1 : ℂ) ^ n * f E := by
  induction n using Int.induction_on with
  | zero => simpa using Z_iso hf (sh0 E)
  | succ n ih => rw [← Z_iso hf (shc E rfl), Z_one hf, ih, zpow_add₀ (by norm_num)]; ring
  | pred n ih =>
    have := Z_one hf (E⟦-(n:ℤ) - 1⟧)
    rw [Z_iso hf (shc E (by ring : (-(n:ℤ) - 1) + 1 = -n)), ih] at this
    rw [zpow_sub₀ (by norm_num)]
    linear_combination this

end Zf

theorem hn_Z {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) : ‖σ.Z E‖ ≤ mass σ l := by
  induction h with
  | nil h0 => simp [Z_zero σ.add h0, mass]
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    rw [Z_tri σ.add (tmk h2)]
    refine (norm_add_le _ _).trans ?_
    unfold mass at ih ⊢
    simpa using ih

/-- the factors in one sector: the mass is bounded by a linear function of the charge -/
theorem mass_im {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) {χ a : ℝ} (ha : 0 ≤ a) : (∀ p ∈ l, χ + a ≤ p.1 ∧ p.1 ≤ χ + 1 - a) → Real.sin (Real.pi * a) * mass σ l ≤ im χ (σ.Z E) := by
  induction h with
  | nil h0 => simp [Z_zero σ.add h0, mass, im_zero]
  | @snoc E' E A l φ f g k h1 h2 h3 h4 h5 ih =>
    intro H
    have e1 := ih fun p hp => H p (List.mem_append_left _ hp)
    obtain ⟨e2, e3⟩ := H (φ, A) (by simp)
    obtain ⟨m, hm, e4⟩ := σ.charge h3 h4
    have e5 : ‖σ.Z A‖ = m := by
      have e : (Real.pi * φ * Complex.I : ℂ) = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [e4, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have e6 : im χ (σ.Z A) = m * Real.sin (Real.pi * (φ - χ)) := by rw [e4, im_exp]
    have e7 := sin_lb (x := φ - χ) ha (by dsimp at e2; linarith) (by dsimp at e3; linarith)
    rw [Z_tri σ.add (tmk h2), im_add, e6]
    have e8 : mass σ (l ++ [(φ, A)]) = mass σ l + m := by simp [mass, e5]
    rw [e8, mul_add]
    nlinarith

theorem im_neg {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) {χ : ℝ} : (∀ p ∈ l, χ - 1 ≤ p.1 ∧ p.1 ≤ χ) → im χ (σ.Z E) ≤ 0 := by
  induction h with
  | nil h0 => simp [Z_zero σ.add h0, im_zero]
  | @snoc E' E A l φ f g k h1 h2 h3 h4 h5 ih =>
    intro H
    have e1 := ih fun p hp => H p (List.mem_append_left _ hp)
    obtain ⟨e2, e3⟩ := H (φ, A) (by simp)
    obtain ⟨m, hm, e4⟩ := σ.charge h3 h4
    have hp := Real.pi_pos
    have e7 : Real.sin (Real.pi * (φ - χ)) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by dsimp at e3; nlinarith) (by dsimp at e2; nlinarith)
    rw [Z_tri σ.add (tmk h2), im_add]
    rw [e4, im_exp]
    nlinarith

end Gen

end METR

namespace METR

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open scoped ZeroObject

universe v u w

set_option linter.unusedSectionVars false

section Near

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable [Linear ℂ C] {B : Type w}

/-- the class of the objects with all HN phases in `[-α, 1-α)`; it is `Hw σ (-α)` -/
def Hv (α : ℝ) (σ : Cond C) (E : C) : Prop := ∃ l, HN σ.P E l ∧ ∀ p ∈ l, -α ≤ p.1 ∧ p.1 < 1 - α

theorem hw_iff (a : ℝ) (σ : Cond C) (E : C) : Hw σ a E ↔ Hv (-a) σ E := by unfold Hw Hv; simp only [neg_neg, sub_neg_eq_add, add_comm (1:ℝ) a]

/-- the same heart `Hrt X` for the window `[-α, 1-α)`, and charges that differ on the heart by at most the part `η` -/
structure Near (X : B → C) (α η : ℝ) (σ τ : Cond C) : Prop where
  smc : SMC X
  hl : ∀ E, Hrt X E ↔ Hv α σ E
  hr : ∀ E, Hrt X E ↔ Hv α τ E
  zl : ∀ E, Hrt X E → ‖τ.Z E - σ.Z E‖ ≤ η * ‖σ.Z E‖
  zr : ∀ E, Hrt X E → ‖τ.Z E - σ.Z E‖ ≤ η * ‖τ.Z E‖

variable {X : B → C} {α η e : ℝ} {σ τ : Cond C}

theorem Near.symm (h : Near X α η σ τ) : Near X α η τ σ :=
  ⟨h.smc, h.hr, h.hl, fun E hE => by rw [norm_sub_rev]; exact h.zr E hE, fun E hE => by rw [norm_sub_rev]; exact h.zl E hE⟩

/-- a semistable object with its phase in the window is in the heart -/
theorem hrt_of (hl : ∀ E, Hrt X E ↔ Hv α σ E) {φ : ℝ} {E : C} (h : σ.P φ E) (h1 : -α ≤ φ) (h2 : φ < 1 - α) : Hrt X E := by
  by_cases hE : IsZero E
  · exact .zero hE
  · exact (hl E).2 ⟨_, hn_one h hE, by simpa using ⟨h1, h2⟩⟩

theorem win (α φ : ℝ) : ∃ n : ℤ, -α ≤ φ + n ∧ φ + n < 1 - α := by
  refine ⟨-⌊φ + α⌋, ?_, ?_⟩ <;> push_cast
  · linarith [Int.floor_le (φ + α)]
  · linarith [Int.lt_floor_add_one (φ + α)]

variable [IsTriangulated C]

theorem Near.key0 (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e ≤ 1) (hs : η < Real.sin (Real.pi * (e / 2))) {φ ψ : ℝ} {E G : C} (hψ : -α ≤ ψ) (hφ : φ < 1 - α) (hd : ψ + e ≤ φ)
    (hE : σ.P φ E) (hG : τ.P ψ G) : HZ E G := by
  intro f
  by_contra hf
  have hX := h.smc
  obtain ⟨K, I, Q, i, p, d, j, q, d', t1, t2, hc, hK, hI, hQ⟩ := m1c2 X hX E G f (hrt_of h.hl hE (by linarith) hφ) (hrt_of h.hr hG hψ (by linarith))
  have hI0 : ¬ IsZero I := fun hz => hf (by rw [← hc, hz.eq_of_tgt p 0, zero_comp])
  obtain ⟨l, hl, wl⟩ := (h.hl I).1 hI
  obtain ⟨m, hm, wm⟩ := (h.hr I).1 hI
  have nl : l ≠ [] := fun hz => hI0 (hn_nil (hz ▸ hl))
  have nm : m ≠ [] := fun hz => hI0 (hn_nil (hz ▸ hm))
  have a1 : φ ≤ bot l := by
    by_contra hb
    obtain ⟨r, hr, r1, r2⟩ := hom_bot hl nl
    refine r2 ((tmk t1).rot.hzL (σ.hom (by rw [r1]; exact not_le.1 hb) hE (hn_mem hl r hr).1) ?_)
    exact hX.hzUL (a := 1) (b := 1) le_rfl ((up_shift 1 (by norm_num)).2 (hX.hrt_iff'.1 hK).1) (hX.hrt_iff'.1 (hrt_of h.hl (hn_mem hl r hr).1 (wl r hr).1 (wl r hr).2)).2
  have a2 : top m ≤ ψ := by
    by_contra hb
    obtain ⟨r, hr, r1, r2⟩ := hom_top hm nm
    refine r2 ((tmk t2).inv.hzR ?_ (τ.hom (by rw [r1]; exact not_le.1 hb) (hn_mem hm r hr).1 hG))
    exact hX.hzUL (a := 0) (b := 0) le_rfl (hX.hrt_iff'.1 (hrt_of h.hr (hn_mem hm r hr).1 (wm r hr).1 (wm r hr).2)).1 ((lo_shift (-1) (by norm_num)).2 (hX.hrt_iff'.1 hQ).2)
  have b1 := mass_im hl (χ := (φ + ψ) / 2) (a := e / 2) (by linarith) fun p hp => ⟨by linarith [(hn_bd hl p hp).1], by linarith [(wl p hp).2]⟩
  have b2 := im_neg hm (χ := (φ + ψ) / 2) fun p hp => ⟨by linarith [(wm p hp).1], by linarith [(hn_bd hm p hp).2]⟩
  have b3 := im_le ((φ + ψ) / 2) (σ.Z I - τ.Z I)
  rw [im_sub, norm_sub_rev] at b3
  have b4 := h.zl I hI
  have b5 := hn_Z hl
  have b6 := mass_pos hI0 hl
  have b7 : 0 < Real.sin (Real.pi * (e / 2)) := Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by have := Real.pi_pos; nlinarith)
  have b8 := mul_le_mul_of_nonneg_left b5 b7.le
  have b9 : 0 < ‖σ.Z I‖ := by
    rcases (norm_nonneg (σ.Z I)).eq_or_lt with hz | hz
    · rw [← hz] at b4; nlinarith [mul_pos b7 b6]
    · exact hz
  nlinarith

/-- **no maps from `σ`-semistable to `τ`-semistable objects if the phase falls by `e` or more** -/
theorem Near.key (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e ≤ 1) (hs : η < Real.sin (Real.pi * (e / 2))) {φ ψ : ℝ} {E G : C} (hd : ψ + e ≤ φ) (hE : σ.P φ E) (hG : τ.P ψ G) : HZ E G := by
  obtain ⟨n, n1, n2⟩ := win α φ
  rw [← hz_shift n]
  have hE' := P_up hE n
  have hG' := P_up hG n
  by_cases hw : -α ≤ ψ + n
  · exact h.key0 h0 h1 hs hw n2 (by linarith) hE' hG'
  · obtain ⟨k, k1, k2⟩ := win α (ψ + n)
    have hk : 1 ≤ k := by
      by_contra hk
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      linarith
    have c1 := (h.smc.hrt_iff'.1 (hrt_of h.hr (P_up hG' k) k1 k2)).2
    have c2 : Lo X (1 - k) (G⟦n⟧) := (lo_shift k (by ring)).1 c1
    exact h.smc.hzUL (by omega : 1 - k ≤ 0) (h.smc.hrt_iff'.1 (hrt_of h.hl hE' n1 n2)).1 c2

theorem Near.bot_le (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e ≤ 1) (hs : η < Real.sin (Real.pi * (e / 2))) {E : C} (hE : ¬ IsZero E) {l m : List (ℝ × C)} (hl : HN σ.P E l) (hm : HN τ.P E m) :
    bot l ≤ bot m + e := by
  by_contra hb
  obtain ⟨r, hr, r1, r2⟩ := hom_bot hm fun hz => hE (hn_nil (hz ▸ hm))
  exact r2 (hn_hzL hl fun p hp => h.key h0 h1 hs (by rw [r1]; linarith [(hn_bd hl p hp).1]) (hn_mem hl p hp).1 (hn_mem hm r hr).1)

theorem Near.top_le (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e ≤ 1) (hs : η < Real.sin (Real.pi * (e / 2))) {E : C} (hE : ¬ IsZero E) {l m : List (ℝ × C)} (hl : HN σ.P E l) (hm : HN τ.P E m) :
    top l ≤ top m + e := by
  by_contra hb
  obtain ⟨r, hr, r1, r2⟩ := hom_top hl fun hz => hE (hn_nil (hz ▸ hl))
  exact r2 (hn_hzR hm fun p hp => h.key h0 h1 hs (by rw [r1]; linarith [(hn_bd hm p hp).2]) (hn_mem hl r hr).1 (hn_mem hm p hp).1)

/-- the mass of a `σ`-semistable object for `τ` -/
theorem Near.mass_semi (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e < 1 / 2) (hs : η < Real.sin (Real.pi * (e / 2))) {φ : ℝ} {A : C} (hA : σ.P φ A) (hA0 : ¬ IsZero A) {m : List (ℝ × C)} (hm : HN τ.P A m) :
    Real.sin (Real.pi * (1 / 2 - e)) * mass τ m ≤ (1 + η) * ‖σ.Z A‖ := by
  have hl := hn_one hA hA0
  have a1 := h.bot_le h0 (by linarith) hs hA0 hl hm
  have a2 := h.symm.top_le h0 (by linarith) hs hA0 hm hl
  have a3 : bot [(φ, A)] = φ := rfl
  have a4 : top [(φ, A)] = φ := rfl
  rw [a3] at a1; rw [a4] at a2
  have b1 := mass_im hm (χ := φ - 1 / 2) (a := 1 / 2 - e) (by linarith) fun p hp => ⟨by linarith [(hn_bd hm p hp).1], by linarith [(hn_bd hm p hp).2]⟩
  refine (b1.trans (im_le _ _)).trans ?_
  obtain ⟨n, n1, n2⟩ := win α φ
  have b2 := h.zl _ (hrt_of h.hl (P_up hA n) n1 n2)
  have b3 : ‖(-1 : ℂ) ^ n‖ = 1 := by rw [norm_zpow, norm_neg, norm_one, one_zpow]
  rw [Z_sh τ.add, Z_sh σ.add, ← mul_sub, norm_mul, norm_mul, b3, one_mul, one_mul] at b2
  have b4 := norm_add_le (τ.Z A - σ.Z A) (σ.Z A)
  rw [sub_add_cancel] at b4
  linarith

/-- the mass of each object for `τ`; here S4 (a) is used -/
theorem Near.mass_le (h4a : S4a C) (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e < 1 / 2) (hs : η < Real.sin (Real.pi * (e / 2))) {E : C} {l : List (ℝ × C)} (hl : HN σ.P E l) :
    ∀ m, HN τ.P E m → Real.sin (Real.pi * (1 / 2 - e)) * mass τ m ≤ (1 + η) * mass σ l := by
  induction hl with
  | nil hz => intro m hm; rw [hn_zero hm hz]; simp [mass]
  | @snoc E' E A l φ f g k a1 a2 a3 a4 a5 ih =>
    intro m hm
    obtain ⟨m', hm'⟩ := τ.hn E'
    obtain ⟨r, hr⟩ := τ.hn A
    have b1 := h4a τ _ a2 _ _ _ hm' hm hr
    have b2 := ih m' hm'
    have b3 := h.mass_semi h0 h1 hs a3 a4 hr
    have b4 : mass σ (l ++ [(φ, A)]) = mass σ l + ‖σ.Z A‖ := by simp [mass]
    have b5 : 0 ≤ Real.sin (Real.pi * (1 / 2 - e)) := Real.sin_nonneg_of_nonneg_of_le_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
    rw [b4]
    nlinarith [mul_le_mul_of_nonneg_left b1 b5]

/-- the distance of two near stability conditions -/
theorem Near.dst_le (h4a : S4a C) (h : Near X α η σ τ) (h0 : 0 < e) (h1 : e < 1 / 2) (hs : η < Real.sin (Real.pi * (e / 2))) (hη : 0 ≤ η) :
    dst σ τ ≤ ENNReal.ofReal (max e (Real.log ((1 + η) / Real.sin (Real.pi * (1 / 2 - e))))) := by
  refine iSup_le fun E => iSup_le fun hE => iSup_le fun l => iSup_le fun m => iSup_le fun hl => iSup_le fun hm => ENNReal.ofReal_le_ofReal ?_
  have c0 : 0 < Real.sin (Real.pi * (1 / 2 - e)) := Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; nlinarith) (by have := Real.pi_pos; nlinarith)
  have c1 := h.mass_le h4a h0 h1 hs hl m hm
  have c2 := h.symm.mass_le h4a h0 h1 hs hm l hl
  have c3 := mass_pos hE hl
  have c4 := mass_pos hE hm
  have c5 : 0 < (1 + η) / Real.sin (Real.pi * (1 / 2 - e)) := by positivity
  refine max_le (max_le ?_ ?_) ?_
  · refine le_max_of_le_left (abs_le.2 ⟨?_, ?_⟩)
    · linarith [h.symm.top_le h0 (by linarith) hs hE hm hl]
    · linarith [h.top_le h0 (by linarith) hs hE hl hm]
  · refine le_max_of_le_left (abs_le.2 ⟨?_, ?_⟩)
    · linarith [h.symm.bot_le h0 (by linarith) hs hE hm hl]
    · linarith [h.bot_le h0 (by linarith) hs hE hl hm]
  · refine le_max_of_le_right (abs_le.2 ⟨?_, ?_⟩)
    · rw [neg_le, ← Real.log_inv, inv_div]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ c3 c0]; linarith
    · refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ c4 c0]; linarith

/-- the step from the charges of the `X i` to the charges of the heart -/
theorem near_of [Finite B] (hX : SMC X) (hl : ∀ E, Hrt X E ↔ Hv α σ E) {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : Cond C, (∀ E, Hrt X E ↔ Hv α τ E) → (∀ i, ‖τ.Z (X i) - σ.Z (X i)‖ < δ) → Near X α η σ τ := by
  choose l hl1 hl2 using fun i => (hl (X i)).1 (hrt_gen X i)
  have nz : ∀ i, l i ≠ [] := fun i hz => hX.nz i (hn_nil (hz ▸ hl1 i))
  have t1 : ∀ i, top (l i) < 1 - α := fun i => by
    obtain ⟨p, hp, h2, _⟩ := hom_top (hl1 i) (nz i)
    rw [← h2]; exact (hl2 i p hp).2
  obtain ⟨θ, hθ, t2⟩ := fin_max _ t1
  set t := min ((1 - α - θ) / 2) (1 / 2) with ht
  have t3 : 0 < t := lt_min (by linarith) (by norm_num)
  have t4 : t ≤ (1 - α - θ) / 2 := min_le_left _ _
  have t5 : t ≤ 1 / 2 := min_le_right _ _
  have s0 : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by have := Real.pi_pos; nlinarith)
  have c1 : ∀ i, 0 < im (-α - t) (σ.Z (X i)) := fun i => by
    refine (mul_pos s0 (mass_pos (hX.nz i) (hl1 i))).trans_le (mass_im (hl1 i) t3.le fun p hp => ⟨by linarith [(hl2 i p hp).1], ?_⟩)
    linarith [(hn_bd (hl1 i) p hp).2, t2 i]
  obtain ⟨c, hc, c2⟩ := fin_max (fun i => -im (-α - t) (σ.Z (X i))) (M := 0) fun i => by linarith [c1 i]
  refine ⟨η / 2 * -c, by nlinarith, fun τ hτ hz => ?_⟩
  have key : ∀ E, Hrt X E → ‖τ.Z E - σ.Z E‖ ≤ η / 2 * im (-α - t) (σ.Z E) := fun E hE => by
    refine ExtCl.ind (R := fun E => ‖τ.Z E - σ.Z E‖ ≤ η / 2 * im (-α - t) (σ.Z E)) ?_ ?_ ?_ hE
    · intro E h; rw [Z_zero τ.add h, Z_zero σ.add h, im_zero]; simp
    · rintro E ⟨i, ⟨j⟩⟩
      rw [Z_iso τ.add j, Z_iso σ.add j]
      refine (hz i).le.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      linarith [c2 i]
    · intro A E D h a1 a2
      rw [Z_tri τ.add h, Z_tri σ.add h, im_add, add_sub_add_comm]
      exact (norm_add_le _ _).trans (by linarith)
  have k1 : ∀ E, Hrt X E → ‖τ.Z E - σ.Z E‖ ≤ η / 2 * ‖σ.Z E‖ := fun E hE => (key E hE).trans (mul_le_mul_of_nonneg_left (im_le _ _) (by linarith))
  refine ⟨hX, hl, hτ, fun E hE => (k1 E hE).trans (by nlinarith [norm_nonneg (σ.Z E)]), fun E hE => ?_⟩
  have k2 := k1 E hE
  have k3 := norm_sub_norm_le (σ.Z E) (τ.Z E)
  rw [norm_sub_rev] at k3
  have k4 : ‖σ.Z E‖ ≤ 2 * ‖τ.Z E‖ := by nlinarith [norm_nonneg (σ.Z E)]
  nlinarith

end Near

open Filter Topology in
/-- the choice of `e` and `η` -/
theorem choose_eta {ρ : ℝ} (hρ : 0 < ρ) : ∃ e η : ℝ, 0 < e ∧ e < 1 / 2 ∧ e < ρ ∧ 0 < η ∧ η ≤ 1 ∧ η < Real.sin (Real.pi * (e / 2)) ∧ Real.log ((1 + η) / Real.sin (Real.pi * (1 / 2 - e))) < ρ := by
  have hc : ContinuousAt (fun e : ℝ => Real.log ((1 + e) / Real.sin (Real.pi * (1 / 2 - e)))) 0 := by
    have h : Real.sin (Real.pi * (1 / 2 - 0)) = 1 := by rw [sub_zero, mul_one_div, Real.sin_pi_div_two]
    refine ContinuousAt.log (ContinuousAt.div (by fun_prop) (by fun_prop) (by rw [h]; norm_num)) (by rw [h]; norm_num)
  have h0 : Real.log ((1 + 0) / Real.sin (Real.pi * (1 / 2 - 0))) = 0 := by rw [sub_zero, mul_one_div, Real.sin_pi_div_two]; simp
  have h1 := hc.eventually (gt_mem_nhds (show _ < ρ by dsimp only; rw [h0]; exact hρ))
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hp := Real.pi_pos
  set e := min (r / 2) (min (ρ / 2) (1 / 4)) with he
  have e0 : 0 < e := by positivity
  have e1 : e ≤ r / 2 := min_le_left _ _
  have e2 : e ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : e ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have s0 : 0 < Real.sin (Real.pi * (e / 2)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have s1 : 0 < Real.sin (Real.pi * (1 / 2 - e)) := Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  refine ⟨e, min e (Real.sin (Real.pi * (e / 2)) / 2), e0, by linarith, by linarith, by positivity, (min_le_left _ _).trans (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  refine lt_of_le_of_lt (Real.log_le_log (by positivity) ?_) (h2 (y := e) (by rw [Real.dist_eq, sub_zero, abs_of_pos e0]; linarith))
  exact div_le_div_of_nonneg_right (by linarith [min_le_left e (Real.sin (Real.pi * (e / 2)) / 2)]) s1.le

theorem unitProof_METRIC : UNIT_METRIC.{v, u, w} := by
  intro C _ _ _ _ _ _ _ _ B h4a _ X hX a σ hσ ε hε
  obtain ⟨ρ, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hρ : 0 < ρ := ENNReal.ofReal_pos.1 h2.1
  obtain ⟨e, η, e0, e1, e2, n0, n1, n2, n3⟩ := choose_eta hρ
  obtain ⟨δ, hδ, h3⟩ := near_of hX (fun E => (hσ E).trans (hw_iff a σ E)) n0 n1
  refine ⟨δ, hδ, fun τ hτ hz => ((h3 τ (fun E => (hτ E).trans (hw_iff a τ E)) hz).dst_le h4a e0 e1 n2 n0.le).trans_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) h2.2)⟩
  exact max_le e2.le n3.le

end METR
