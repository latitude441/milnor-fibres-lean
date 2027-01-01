/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight

@[expose] public section

/-!
# The mass is subadditive on distinguished triangles

HAND PROOF. The category is triangulated and satisfies the octahedral axiom. The mass of a Harder-Narasimhan filtration is the sum of the numbers `|Z|` of its factors.
1. For a phase `s`, cut `E` into an upper part `T` with phases `≥ s` and a lower part `L` with phases `< s` (`cut_ex`, by the octahedral axiom). There is no nonzero map from phases `≥ s` to phases `< s`, also after a shift of the target by `-1`. So `T` is unique up to isomorphism (`cut_iso`), and `Im(e^(-iπs) Z(T))` does not depend on the filtration (`cut_val`). Call this number the cut value of `E` at `s`.
2. (`cutv_le`) Let `A → E → D` be a distinguished triangle. Cut `A` and `D` at `s`. The octahedral axiom gives a cut of `E` and an object with phases in `[s, s+1)`, whose value has imaginary part `≥ 0` after the rotation (`ph_nonneg`). So the cut value of `E` is at most the sum of the cut values of `A` and `D`.
3. (`cutv_int`) A factor of mass `m` and phase `φ` satisfies `π ∫_a^φ m sin π(φ-s) ds = m - m cos π(φ-a)`. So for `a` below and `b` above all phases, the mass of `E` is `Re(e^(-iπa) Z(E))` plus `π` times the integral of the cut value from `a` to `b`. The first term is additive on triangles, and the second is subadditive by step 2. This gives `m(E) ≤ m(A) + m(D)` for all choices of the filtrations. In particular the mass does not depend on the filtration (`mass_iso`).
4. (`massCmp`) If the `τ`-mass of each `σ`-semistable object `F` is at most `K |Z_σ(F)|`, then the `τ`-mass of each `E` is at most `K` times its `σ`-mass. The proof is by induction on the length of the `σ`-filtration, with step 3 for `τ`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace MASSINEQ

open SMCD CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab

universe v u

section

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **S4 (a)**, the mass inequality: `m_σ(E) ≤ m_σ(A) + m_σ(D)` for each distinguished triangle `A → E → D → A[1]`, whatever filtrations are taken. -/
def S4a : Prop := ∀ (σ : Cond C) (T : Triangle C), T ∈ distTriang C → ∀ lA lE lD : List (ℝ × C),
  HN σ.P T.obj₁ lA → HN σ.P T.obj₂ lE → HN σ.P T.obj₃ lD → mass σ lE ≤ mass σ lA + mass σ lD

/-- the comparison of two stability conditions that S4 (b) takes from S4 (a): if the `τ`-mass of each `σ`-semistable object `F` is at most `K |σ.Z F|`, then `m_τ(E) ≤ K m_σ(E)` for each `E`. -/
def MassCmp : Prop := ∀ (σ τ : Cond C) (K : ℝ), (∀ (φ : ℝ) (F : C), σ.P φ F → ∀ m, HN τ.P F m → mass τ m ≤ K * ‖σ.Z F‖) →
  ∀ (E : C) (l m : List (ℝ × C)), HN σ.P E l → HN τ.P E m → mass τ m ≤ K * mass σ l

end

def UNIT_MASS : Prop := ∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C], S4a C ∧ MassCmp C

end MASSINEQ

namespace MASSINEQ

open SMCD CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab MeasureTheory

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u

/-- the imaginary part of `z e^(-iπs)` -/
noncomputable def ims (s : ℝ) (z : ℂ) : ℝ := (z * Complex.exp (-(Real.pi * s * Complex.I))).im

/-- the real part of `z e^(-iπs)` -/
noncomputable def res (s : ℝ) (z : ℂ) : ℝ := (z * Complex.exp (-(Real.pi * s * Complex.I))).re

theorem ims_add (s : ℝ) (z w : ℂ) : ims s (z + w) = ims s z + ims s w := by unfold ims; rw [add_mul, Complex.add_im]

theorem res_add (s : ℝ) (z w : ℂ) : res s (z + w) = res s z + res s w := by unfold res; rw [add_mul, Complex.add_re]

theorem ims_zero (s : ℝ) : ims s 0 = 0 := by simp [ims]

theorem res_zero (s : ℝ) : res s 0 = 0 := by simp [res]

theorem polar (m φ s : ℝ) : (m : ℂ) * Complex.exp (Real.pi * φ * Complex.I) * Complex.exp (-(Real.pi * s * Complex.I)) = (m : ℂ) * Complex.exp (((Real.pi * (φ - s) : ℝ) : ℂ) * Complex.I) := by
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

theorem ims_polar (m φ s : ℝ) : ims s (m * Complex.exp (Real.pi * φ * Complex.I)) = m * Real.sin (Real.pi * (φ - s)) := by
  unfold ims; rw [polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem res_polar (m φ s : ℝ) : res s (m * Complex.exp (Real.pi * φ * Complex.I)) = m * Real.cos (Real.pi * (φ - s)) := by
  unfold res; rw [polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem norm_polar {m : ℝ} (hm : 0 < m) (φ : ℝ) : ‖(m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)‖ = m := by
  have : (Real.pi : ℂ) * φ * Complex.I = ((Real.pi * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le]

/-- the truncated function of one factor -/
theorem trunc_eq (m φ s : ℝ) : (if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0) = m * Real.sin (Real.pi * max (φ - s) 0) := by
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith), mul_zero, Real.sin_zero, mul_zero]

theorem trunc_cont (m φ : ℝ) : Continuous fun s : ℝ => if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0 := by
  simp only [trunc_eq]; fun_prop

theorem trunc_int (m : ℝ) {φ a b : ℝ} (ha : a ≤ φ) (hb : φ ≤ b) :
    Real.pi * ∫ s in a..b, (if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0) = m - m * Real.cos (Real.pi * (φ - a)) := by
  have hc := trunc_cont m φ
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable a φ) (hc.intervalIntegrable φ b)]
  have h2 : ∫ s in φ..b, (if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hb] at hs
    show (if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0) = 0
    split_ifs with h
    · rw [le_antisymm h hs.1, sub_self, mul_zero, Real.sin_zero, mul_zero]
    · rfl
  have h1 : ∫ s in a..φ, (if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0) = ∫ s in a..φ, m * Real.sin (Real.pi * (φ - s)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ha] at hs
    exact ite_eq_left hs.2
  have h3 : ∀ s ∈ Set.uIcc a φ, HasDerivAt (fun s => m * Real.cos (Real.pi * (φ - s)) / Real.pi) (m * Real.sin (Real.pi * (φ - s))) s := fun s _ => by
    have h := (((((hasDerivAt_id s).const_sub φ).const_mul Real.pi).cos).const_mul m).div_const Real.pi
    refine h.congr_deriv ?_
    have := Real.pi_ne_zero
    simp only [id]
    field_simp
  rw [h2, add_zero, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt h3 ((by fun_prop : Continuous fun s => m * Real.sin (Real.pi * (φ - s))).intervalIntegrable _ _)]
  have := Real.pi_ne_zero
  rw [sub_self, mul_zero, Real.cos_zero]
  field_simp

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {σ τ : Cond C}

theorem ims_addv (σ : Cond C) (s : ℝ) : Addv fun E => ims s (σ.Z E) := fun T hT => by
  show ims s (σ.Z T.obj₂) = _
  rw [σ.add T hT, ims_add]

theorem Z_addv (σ : Cond C) : Addv σ.Z := σ.add

/-- the value of a filtration `l` that is cut at the phase `s` -/
noncomputable def cutv (σ : Cond C) (s : ℝ) (l : List (ℝ × C)) : ℝ := (l.map fun p => if s ≤ p.1 then ims s (σ.Z p.2) else 0).sum

theorem ph_nonneg {s : ℝ} {Q : C} (h1 : Ph σ (Set.Ici s) Q) (h2 : Ph σ (Set.Iio (s + 1)) Q) : 0 ≤ ims s (σ.Z Q) := by
  obtain ⟨l, hl⟩ := σ.hn Q
  have h3 := hn_ge hl s fun F hF => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) h1 hF
  have h4 := hn_lt hl (s + 1) fun F hF => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) hF h2
  clear h1 h2
  induction hl with
  | nil h => rw [(Z_addv σ).zero h, ims_zero]
  | @snoc E' E A l φ f g h h1 H hA hA0 hl ih =>
    have h5 := (ims_addv σ s).tri ⟨f, g, h, H⟩
    rw [h5]
    refine add_nonneg (ih (fun p hp => h3 p (List.mem_append_left _ hp)) fun p hp => h4 p (List.mem_append_left _ hp)) ?_
    obtain ⟨m, hm, h6⟩ := σ.charge hA hA0
    have h7 := h3 (φ, A) (by simp)
    have h8 := h4 (φ, A) (by simp)
    simp only at h7 h8
    rw [h6, ims_polar]
    exact mul_nonneg hm.le (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith)) (by nlinarith [Real.pi_pos]))

/-- two cuts of one object at the same phase have isomorphic upper parts -/
theorem cut_iso {s : ℝ} {E T L T' L' : C} (h : Tri T E L) (h' : Tri T' E L') (hT : Ph σ (Set.Ici s) T) (hL : Ph σ (Set.Iio s) L) (hT' : Ph σ (Set.Ici s) T') (hL' : Ph σ (Set.Iio s) L') :
    Nonempty (T ≅ T') := by
  obtain ⟨f, g, k, H⟩ := h
  obtain ⟨f', g', k', H'⟩ := h'
  have z : ∀ {X Y : C}, Ph σ (Set.Ici s) X → Ph σ (Set.Iio s) Y → HZ X Y := fun hX hY => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) hX hY
  have z1 : ∀ {X Y : C}, Ph σ (Set.Ici s) X → Ph σ (Set.Iio s) Y → HZ X (Y⟦(-1:ℤ)⟧) := fun hX hY =>
    z hX (Ph.shift (I := Set.Iio s) (-1) (fun a ha => by have := Set.mem_Iio.1 ha; rw [Set.mem_Iio]; push_cast; linarith) hY)
  have mono : ∀ {X T L : C} {f : T ⟶ E} {g : E ⟶ L} {k : L ⟶ T⟦(1:ℤ)⟧}, Triangle.mk f g k ∈ distTriang C → Ph σ (Set.Ici s) X → Ph σ (Set.Iio s) L → ∀ u : X ⟶ T, u ≫ f = 0 → u = 0 := by
    intro X T L f g k H hX hL u hu
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ H) u hu
    have h0 : w = 0 := z1 hX hL w
    rw [hw, h0]; exact zero_comp
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ H' f (z hT hL' _)
  obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _ H f' (z hT' hL _)
  change T ⟶ T' at u
  change T' ⟶ T at w
  replace hu : f = u ≫ f' := hu
  replace hw : f' = w ≫ f := hw
  refine ⟨⟨u, w, ?_, ?_⟩⟩
  · exact sub_eq_zero.1 (mono H hT hL _ (by rw [Preadditive.sub_comp, Category.assoc, ← hw, ← hu, Category.id_comp, sub_self]))
  · exact sub_eq_zero.1 (mono H' hT' hL' _ (by rw [Preadditive.sub_comp, Category.assoc, ← hu, ← hw, Category.id_comp, sub_self]))

section Oct

variable [IsTriangulated C]

/-- each object has a cut at the phase `s`, and the charge of the upper part is the cut value of the filtration -/
theorem cut_ex (s : ℝ) {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) : ∃ T L, Tri T E L ∧ Ph σ (Set.Ici s) T ∧ Ph σ (Set.Iio s) L ∧ ims s (σ.Z T) = cutv σ s l := by
  induction h with
  | @nil E h => exact ⟨E, 0, tri_zero_right (Iso.refl E) (isZero_zero C), .zero h, .zero (isZero_zero C), by rw [(Z_addv σ).zero h, ims_zero]; rfl⟩
  | @snoc E' E A l φ f g h h1 H hA hA0 hl ih =>
    have t : Tri E' E A := ⟨f, g, h, H⟩
    rcases le_or_gt s φ with hs | hs
    · have h2 : ∀ p ∈ l ++ [(φ, A)], s ≤ p.1 := fun p hp => by
        rcases List.mem_append.1 hp with hp | hp
        · exact hs.trans (hl p hp).le
        · rw [List.mem_singleton.1 hp]; exact hs
      refine ⟨E, 0, tri_zero_right (Iso.refl E) (isZero_zero C), hn_ph (.snoc f g h h1 H hA hA0 hl) h2, .zero (isZero_zero C), ?_⟩
      have h3 : ∀ {F : C} {m : List (ℝ × C)}, HN σ.P F m → (∀ p ∈ m, s ≤ p.1) → ims s (σ.Z F) = cutv σ s m := fun hm => by
        induction hm with
        | nil h => intro _; rw [(Z_addv σ).zero h, ims_zero]; rfl
        | snoc f g h h1 H hA hA0 hl ih =>
          intro h4
          have h5 := (ims_addv σ s).tri ⟨f, g, h, H⟩
          have h6 := h4 _ (List.mem_append_right _ (List.mem_singleton_self _))
          rw [h5, ih fun p hp => h4 p (List.mem_append_left _ hp)]
          simp only [cutv, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [ite_eq_left h6]
      exact h3 (.snoc f g h h1 H hA hA0 hl) h2
    · obtain ⟨T, L, t1, hT, hL, h2⟩ := ih
      obtain ⟨L', t2, t3⟩ := t.assocR t1
      refine ⟨T, L', t2, hT, .tri t3 hL (.base ⟨φ, hs, hA⟩), ?_⟩
      rw [h2]
      simp only [cutv, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ite_eq_right (not_le.2 hs), add_zero]

/-- the charge of the upper part of any cut is the cut value of any filtration -/
theorem cut_val {s : ℝ} {E T L : C} {l : List (ℝ × C)} (h : HN σ.P E l) (t : Tri T E L) (hT : Ph σ (Set.Ici s) T) (hL : Ph σ (Set.Iio s) L) : ims s (σ.Z T) = cutv σ s l := by
  obtain ⟨T', L', t', hT', hL', h1⟩ := cut_ex s h
  obtain ⟨e⟩ := cut_iso t t' hT hL hT' hL'
  rw [← h1, (Z_addv σ).iso e]

/-- **the key step**: the cut value is subadditive on the distinguished triangles -/
theorem cutv_le (s : ℝ) {A E D : C} (t : Tri A E D) {lA lE lD : List (ℝ × C)} (hA : HN σ.P A lA) (hE : HN σ.P E lE) (hD : HN σ.P D lD) : cutv σ s lE ≤ cutv σ s lA + cutv σ s lD := by
  obtain ⟨TA, LA, a1, a2, a3, a4⟩ := cut_ex s hA
  obtain ⟨TD, LD, d1, d2, d3, d4⟩ := cut_ex s hD
  obtain ⟨M, e1, e2⟩ := t.assocR a1
  obtain ⟨N, e3, e4⟩ := e2.assocL d1
  obtain ⟨n, hn⟩ := σ.hn N
  obtain ⟨TN, LN, n1, n2, n3, -⟩ := cut_ex s hn
  obtain ⟨L, f1, f2⟩ := e4.assocR n1
  obtain ⟨T, g1, g2⟩ := e1.assocL f1
  obtain ⟨Q, q1, q2⟩ := e3.rot.assocR n1
  have up : ∀ {X : C}, Ph σ (Set.Ici s) X → Ph σ (Set.Ici s) (X⟦(1:ℤ)⟧) := fun h =>
    Ph.shift 1 (fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; push_cast; linarith) h
  have hQ1 : Ph σ (Set.Ici s) Q := .tri q1.rot d2 (up n2)
  have hQ2 : Ph σ (Set.Iio (s + 1)) Q := .tri q2 (Ph.mono (Set.Iio_subset_Iio (by linarith)) n3)
    (Ph.shift 1 (fun a ha => by have := Set.mem_Iio.1 ha; rw [Set.mem_Iio]; push_cast; linarith) a3)
  have h1 := cut_val hE g2 (.tri g1 a2 n2) (.tri f2 n3 d3)
  have h2 := (ims_addv σ s).tri g1
  have h3 := (ims_addv σ s).tri q1
  have h4 := ph_nonneg hQ1 hQ2
  linarith

theorem cutv_int {a b : ℝ} {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : ∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ b) :
    (Continuous fun s => cutv σ s l) ∧ mass σ l = res a (σ.Z E) + Real.pi * ∫ s in a..b, cutv σ s l := by
  induction h with
  | nil h => exact ⟨by simpa [cutv] using continuous_const, by rw [(Z_addv σ).zero h, res_zero]; simp [cutv, mass]⟩
  | @snoc E' E A l φ f g h h1 H hA hA0 hh ih =>
    obtain ⟨c1, c2⟩ := ih fun p hp => hl p (List.mem_append_left _ hp)
    obtain ⟨m, hm, h2⟩ := σ.charge hA hA0
    have h3 := hl (φ, A) (by simp)
    simp only at h3
    have h4 : (fun s => cutv σ s (l ++ [(φ, A)])) = fun s => cutv σ s l + if s ≤ φ then m * Real.sin (Real.pi * (φ - s)) else 0 := by
      funext s
      simp only [cutv, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h2, ims_polar]
    have h5 : mass σ (l ++ [(φ, A)]) = mass σ l + m := by
      simp only [mass, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h2, norm_polar hm]
    have h6 := (Z_addv σ).tri ⟨f, g, h, H⟩
    rw [h4, h5, c2, h6, res_add, intervalIntegral.integral_add (c1.intervalIntegrable _ _) ((trunc_cont m φ).intervalIntegrable _ _), mul_add, trunc_int m h3.1 h3.2]
    rw [h2, res_polar]
    exact ⟨c1.add (trunc_cont m φ), by ring⟩

theorem list_bd (l : List (ℝ × C)) : ∃ a b : ℝ, a ≤ b ∧ ∀ p ∈ l, a ≤ p.1 ∧ p.1 ≤ b := by
  induction l with
  | nil => exact ⟨0, 0, le_rfl, by simp⟩
  | cons q l ih =>
    obtain ⟨a, b, h, h1⟩ := ih
    refine ⟨min a q.1, max b q.1, (min_le_left _ _).trans (h.trans (le_max_left _ _)), fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h1 p hp).1, (h1 p hp).2.trans (le_max_left _ _)⟩

/-- **S4 (a)** for `Tri` -/
theorem mass_tri {A E D : C} (t : Tri A E D) {lA lE lD : List (ℝ × C)} (hA : HN σ.P A lA) (hE : HN σ.P E lE) (hD : HN σ.P D lD) : mass σ lE ≤ mass σ lA + mass σ lD := by
  obtain ⟨a, b, hab, h⟩ := list_bd (lA ++ lE ++ lD)
  obtain ⟨a1, a2⟩ := cutv_int hA fun p hp => h p (by simp [hp])
  obtain ⟨e1, e2⟩ := cutv_int hE fun p hp => h p (by simp [hp])
  obtain ⟨d1, d2⟩ := cutv_int hD fun p hp => h p (by simp [hp])
  have h1 : ∫ s in a..b, cutv σ s lE ≤ ∫ s in a..b, (cutv σ s lA + cutv σ s lD) :=
    intervalIntegral.integral_mono_on hab (e1.intervalIntegrable _ _) ((a1.add d1).intervalIntegrable _ _) fun s _ => cutv_le s t hA hE hD
  rw [intervalIntegral.integral_add (a1.intervalIntegrable _ _) (d1.intervalIntegrable _ _)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  rw [a2, e2, d2, (Z_addv σ).tri t, res_add]
  linarith

theorem s4a : S4a C := fun _ _ hT _ _ _ hA hE hD => mass_tri (Tri.of hT) hA hE hD

/-- the mass does not depend on the filtration, and isomorphic objects have the same mass -/
theorem mass_iso {E F : C} (e : E ≅ F) {l m : List (ℝ × C)} (hl : HN σ.P E l) (hm : HN σ.P F m) : mass σ l = mass σ m := by
  have h : ∀ {E F : C} (_ : E ≅ F) {l m : List (ℝ × C)}, HN σ.P E l → HN σ.P F m → mass σ m ≤ mass σ l := fun e _ _ hl hm => by
    have := mass_tri (tri_zero_right e (isZero_zero C)) hl hm (.nil (isZero_zero C))
    simpa [mass] using this
  exact le_antisymm (h e.symm hm hl) (h e hl hm)

theorem massCmp : MassCmp C := by
  intro σ τ K hK E l m hl
  induction hl generalizing m with
  | nil h =>
    intro hm
    rw [mass_iso (Iso.refl _) hm (.nil h)]
    simp [mass]
  | @snoc E' E A l φ f g h h1 H hA hA0 hl ih =>
    intro hm
    obtain ⟨m', hm'⟩ := τ.hn E'
    obtain ⟨n, hn⟩ := τ.hn A
    have h2 := mass_tri ⟨f, g, h, H⟩ hm' hm hn
    have h3 := ih m' hm'
    have h4 := hK φ A hA n hn
    have h5 : mass σ (l ++ [(φ, A)]) = mass σ l + ‖σ.Z A‖ := by simp [mass]
    rw [h5, mul_add]
    linarith

end Oct

end Gen

theorem unitProof_MASS : UNIT_MASS := fun _ => ⟨s4a, massCmp⟩

end MASSINEQ
