/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.RegSmulIff

@[expose] public section

/-!
# A stability condition from a simple-minded collection and its central charges

HAND PROOF. The phase functional is `lam t z = Im(e^(-iπt) z)`. For `z` in the half plane set (phase in `[0,1)`) it is positive, zero or negative as `t` is smaller than, equal to or larger than the phase of `z`.
(1) The semistable objects of phase `t` in the heart (`SS`) are closed under extensions (`ss_tri`), and there is no map from a larger phase to a smaller one (`ss_hz`).
(2) Each object `E` of the heart has a Harder-Narasimhan filtration (`hn_heart`). Use induction on the length of the class of `E`. The class of a quotient lies between 0 and the class of `E`, so there are finitely many such classes. Take a non-zero quotient `Q` with the least phase and, among these, with the largest length. Then `Q` is semistable. The kernel has a smaller length, and each of its quotients has a larger phase than `Q`; if not, there would be a longer quotient with the same phase. The induction hypothesis gives the filtration of the kernel, and `Q` is added at the end.
(3) For the whole category, use that each object lies in finitely many shifts of the heart, and glue the shifted filtrations (`hn_all`). The support property comes from a real linear functional that is positive on the finitely many charges of the simple objects (`supp_hrt`, `exists_lin`). This gives the stability condition `mkC`.
(4) The semistable objects are determined by the heart and the charge: compare the filtrations of a semistable object with the signs of `lam` (`P_eq`). So two such conditions with the same heart and charge are equal (`cond_ext`).
(5) `s1`: for a simple-minded collection whose classes are a basis of the Grothendieck group, and for one number in the half plane set for each member, there is exactly one stability condition with these charges and with the heart of the collection.

FIDELITY. This is a support file. It states no printed result of the paper. The construction is the known one of a stability condition from a heart of finite length; here it is stated for the category and the class of phases of this library only.
-/

namespace CONDONE

open Real

/-- `Im(e^(-iπt) z)` -/
noncomputable def lam (t : ℝ) (z : ℂ) : ℝ := z.im * cos (π * t) - z.re * sin (π * t)

/-- the phase in `[0,1)` of a number in `Hhalf` -/
noncomputable def ph (z : ℂ) : ℝ := Complex.arg z / π

theorem lam_add (t : ℝ) (z w : ℂ) : lam t (z + w) = lam t z + lam t w := by simp only [lam, Complex.add_im, Complex.add_re]; ring

theorem lam_zero (t : ℝ) : lam t 0 = 0 := by simp [lam]

theorem lam_polar (t m φ : ℝ) : lam t (m * Complex.exp (π * φ * Complex.I)) = m * sin (π * (φ - t)) := by
  have h : (π : ℂ) * φ * Complex.I = ((π * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, lam, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_sub, sin_sub]
  ring

theorem mem_hh (z : ℂ) : z ∈ CLCHART.Hhalf ↔ 0 < z.im ∨ z.im = 0 ∧ 0 < z.re := by
  have := CLCHART.mem_Hhalf z.re z.im
  rwa [Complex.re_add_im] at this

theorem hh_add {z w : ℂ} (hz : z ∈ CLCHART.Hhalf) (hw : w ∈ CLCHART.Hhalf) : z + w ∈ CLCHART.Hhalf := by
  rw [mem_hh] at *
  rw [Complex.add_im, Complex.add_re]
  rcases hz with h | ⟨h, h'⟩ <;> rcases hw with k | ⟨k, k'⟩
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inr ⟨by linarith, by linarith⟩

theorem ph_polar (z : ℂ) : z = (‖z‖ : ℂ) * Complex.exp (π * ph z * Complex.I) := by
  have h : (π : ℂ) * ph z = (Complex.arg z : ℂ) := by
    rw [ph]; push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast pi_ne_zero)
  rw [h, Complex.norm_mul_exp_arg_mul_I]

section Phase

variable {z : ℂ} (hz : z ∈ CLCHART.Hhalf)

include hz

theorem ph_nonneg : 0 ≤ ph z := div_nonneg hz.2.1 pi_pos.le

theorem ph_lt : ph z < 1 := (div_lt_one pi_pos).2 hz.2.2

theorem norm_pos' : 0 < ‖z‖ := norm_pos_iff.2 hz.1

end Phase

/-- the sign of `sin (π x)` for `-1 < x < 1` -/
theorem sin_sign {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : (0 < sin (π * x) ↔ 0 < x) ∧ (0 ≤ sin (π * x) ↔ 0 ≤ x) := by
  have hp := pi_pos
  rcases lt_trichotomy x 0 with h | h | h
  · have : sin (π * x) < 0 := sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hp h) (by nlinarith)
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · subst h; simp
  · have : 0 < sin (π * x) := sin_pos_of_pos_of_lt_pi (mul_pos hp h) (by nlinarith)
    exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun _ => h.le, fun _ => this.le⟩⟩

theorem lam_polar_nonneg {t m φ : ℝ} (hm : 0 < m) (h1 : -1 < φ - t) (h2 : φ - t < 1) : 0 ≤ lam t (m * Complex.exp (π * φ * Complex.I)) ↔ t ≤ φ := by
  rw [lam_polar, mul_nonneg_iff_of_pos_left hm, (sin_sign h1 h2).2, sub_nonneg]

theorem lam_polar_pos {t m φ : ℝ} (hm : 0 < m) (h1 : -1 < φ - t) (h2 : φ - t < 1) : 0 < lam t (m * Complex.exp (π * φ * Complex.I)) ↔ t < φ := by
  rw [lam_polar, mul_pos_iff_of_pos_left hm, (sin_sign h1 h2).1, sub_pos]

section Phase2

variable {z : ℂ} (hz : z ∈ CLCHART.Hhalf) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1)

include hz h0 h1

theorem lam_nonneg_iff : 0 ≤ lam t z ↔ t ≤ ph z := by
  conv_lhs => rw [ph_polar z]
  exact lam_polar_nonneg (norm_pos' hz) (by linarith [ph_nonneg hz]) (by linarith [ph_lt hz])

theorem lam_pos_iff : 0 < lam t z ↔ t < ph z := by
  conv_lhs => rw [ph_polar z]
  exact lam_polar_pos (norm_pos' hz) (by linarith [ph_nonneg hz]) (by linarith [ph_lt hz])

theorem lam_zero_iff : lam t z = 0 ↔ t = ph z := by
  have h2 := lam_nonneg_iff hz h0 h1
  have h3 := lam_pos_iff hz h0 h1
  constructor
  · intro h
    exact le_antisymm (h2.1 h.ge) (not_lt.1 fun h' => (h3.2 h').ne' h)
  · intro h
    exact le_antisymm (not_lt.1 fun h' => (h3.1 h').ne h) (h2.2 h.le)

end Phase2

/-- finitely many numbers in `Hhalf` lie in an open half plane -/
theorem exists_lin {B : Type*} [Finite B] {z : B → ℂ} (hz : ∀ i, z i ∈ CLCHART.Hhalf) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, 0 < ε * (z i).re + (z i).im := by
  have h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ ∀ i, 0 < ε * (z i).re + (z i).im := by
    refine Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.2 fun i => ?_)
    rcases (mem_hh _).1 (hz i) with h | ⟨h, h'⟩
    · have hc : Filter.Tendsto (fun ε : ℝ => ε * (z i).re + (z i).im) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (z i).re + (z i).im)) :=
        ((by fun_prop : Continuous fun ε : ℝ => ε * (z i).re + (z i).im).tendsto 0).mono_left nhdsWithin_le_nhds
      exact hc.eventually (lt_mem_nhds (by simpa using h))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [h, add_zero]
      exact mul_pos hε h'
  obtain ⟨ε, h1, h2⟩ := h.exists
  exact ⟨ε, h1, h2⟩

end CONDONE

namespace CONDONE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section HNgen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {P : ℝ → C → Prop}

theorem HN.iso' {E F : C} {l : List (ℝ × C)} (h : HN P E l) (e : F ≅ E) : HN P F l := by
  cases h with
  | nil h => exact .nil (h.of_iso e)
  | snoc f g h h1 H hA hA0 hl => exact .snoc _ _ _ h1 (tri_isoT H (Iso.refl _) e (Iso.refl _)) hA hA0 hl

theorem HN.snoc' {E' E A : C} {l : List (ℝ × C)} {φ : ℝ} (t : Tri E' E A) (h : HN P E' l) (hA : P φ A) (hA0 : ¬ IsZero A) (hl : ∀ p ∈ l, φ < p.1) : HN P E (l ++ [(φ, A)]) := by
  obtain ⟨f, g, d, H⟩ := t
  exact .snoc f g d h H hA hA0 hl

theorem HN.single {A : C} {φ : ℝ} (hA : P φ A) (hA0 : ¬ IsZero A) : HN P A [(φ, A)] :=
  HN.snoc' (l := []) (tri_zero_left (Iso.refl A) (isZero_zero C)) (.nil (isZero_zero C)) hA hA0 (by simp)

/-- the shift of a filtration -/
theorem HN.shift' (n : ℤ) (hP : ∀ φ E, P φ E → P (φ + n) (E⟦n⟧)) {E : C} {l : List (ℝ × C)} (h : HN P E l) : HN P (E⟦n⟧) (l.map fun p => (p.1 + n, p.2⟦n⟧)) := by
  induction h with
  | nil h => exact .nil ((isZero_shift n).2 h)
  | @snoc E' E A l φ f g d h H hA hA0 hl ih =>
    rw [List.map_append]
    refine HN.snoc' (Tri.shift ⟨f, g, d, H⟩ n) ih (hP _ _ hA) (fun h => hA0 ((isZero_shift n).1 h)) fun p hp => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact add_lt_add_left (hl q hq) _

/-- two filtrations join when the phases on the left are larger -/
theorem HN.glue [IsTriangulated C] {A D : C} {l l' : List (ℝ × C)} (hA : HN P A l) (hD : HN P D l') : ∀ {E : C}, Tri A E D → (∀ p ∈ l, ∀ q ∈ l', q.1 < p.1) → HN P E (l ++ l') := by
  induction hD with
  | nil h =>
    intro E t _
    obtain ⟨e⟩ := t.iso₁₂ h
    rw [List.append_nil]
    exact HN.iso' hA e.symm
  | @snoc D' D A₂ l' φ f g d h H hA₂ hA0 hl ih =>
    intro E t h1
    obtain ⟨G, t1, t2⟩ := t.assocL ⟨f, g, d, H⟩
    rw [← List.append_assoc]
    refine HN.snoc' t2 (ih t1 fun p hp q hq => h1 p hp q (List.mem_append_left _ hq)) hA₂ hA0 fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact h1 p hp (φ, A₂) (by simp)
    · exact hl p hp

end HNgen

section Heart

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

/-- the semistable objects of phase `t`, `0 ≤ t < 1`, of the heart `Hrt X` with the charge `Z`: `Im(e^(-iπt) Z)` is 0 on `E` and `≥ 0` on the quotients of `E` in the heart -/
def SS (X : B → C) (Z : C → ℂ) (t : ℝ) (E : C) : Prop := Hrt X E ∧ lam t (Z E) = 0 ∧ ∀ K Q, Hrt X K → Hrt X Q → Tri K E Q → 0 ≤ lam t (Z Q)

theorem SS.iso {X : B → C} {Z : C → ℂ} (hZ : Addv Z) {t : ℝ} {E F : C} (h : SS X Z t E) (e : F ≅ E) : SS X Z t F :=
  ⟨ExtCl.iso h.1 e, by rw [hZ.iso e]; exact h.2.1, fun K Q hK hQ T => h.2.2 K Q hK hQ (T.iso (Iso.refl _) e.symm (Iso.refl _))⟩

variable [Linear ℂ C] {X : B → C} (hX : SMC X)

include hX

theorem hz_hrt {E F : C} (hE : Hrt X E) (hF : Hrt X F) : HZ (E⟦(1:ℤ)⟧) F :=
  hX.hzW (I := {1}) (J := {0}) (by rintro a rfl b rfl; exact one_pos) (Wn.shift (I := {0}) 1 (by rintro a rfl; rfl) (hrt_iff.1 hE)) (hrt_iff.1 hF)

/-- the end of a short triangle that starts with a zero object -/
theorem zero_quot {K E Q : C} (hK : Hrt X K) (hQ : Hrt X Q) (t : Tri K E Q) (h : IsZero E) : IsZero Q := t.zero₃ (HZ.src h) (hz_hrt hX hK hQ)

/-- a map from a quotient that is zero on the object is zero -/
theorem quot_epi {K E Q : C} {k : K ⟶ E} {q : E ⟶ Q} {d : Q ⟶ K⟦(1:ℤ)⟧} (H : Triangle.mk k q d ∈ distTriang C) (hK : Hrt X K) {F : C} (hF : Hrt X F) (f : Q ⟶ F) (h : q ≫ f = 0) : f = 0 := by
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ H f h
  rw [hu, hz_hrt hX hK hF u, comp_zero]

section Z

variable {Z : C → ℂ} (hZ : Addv Z)

include hZ

theorem ss_zero {t : ℝ} {E : C} (h : IsZero E) : SS X Z t E :=
  ⟨.zero h, by rw [hZ.zero h, lam_zero], fun K Q hK hQ T => by rw [hZ.zero (zero_quot hX hK hQ T h), lam_zero]⟩

theorem lam_tri (t : ℝ) {A E D : C} (T : Tri A E D) : lam t (Z E) = lam t (Z A) + lam t (Z D) := by rw [hZ.tri T, lam_add]

theorem hh_hrt (hz : ∀ i, Z (X i) ∈ CLCHART.Hhalf) {E : C} (hE : Hrt X E) : IsZero E ∨ Z E ∈ CLCHART.Hhalf := by
  refine ExtCl.ind (R := fun E => IsZero E ∨ Z E ∈ CLCHART.Hhalf) (fun _ => .inl) (fun E ⟨i, ⟨e⟩⟩ => .inr (by rw [hZ.iso e]; exact hz i)) ?_ hE
  rintro A E D t (hA | hA) (hD | hD)
  · obtain ⟨e⟩ := t.iso₁₂ hD
    exact .inl (hA.of_iso e.symm)
  · exact .inr (by rw [hZ.tri t, hZ.zero hA, zero_add]; exact hD)
  · exact .inr (by rw [hZ.tri t, hZ.zero hD, add_zero]; exact hA)
  · exact .inr (by rw [hZ.tri t]; exact hh_add hA hD)

variable [IsTriangulated C]

/-- semistable objects of one phase are closed under extensions -/
theorem ss_tri {t : ℝ} {A E D : C} (T : Tri A E D) (hA : SS X Z t A) (hD : SS X Z t D) : SS X Z t E := by
  refine ⟨ExtCl.tri T hA.1 hD.1, by rw [lam_tri hX hZ t T, hA.2.1, hD.2.1, add_zero], ?_⟩
  rintro K Q hK hQ ⟨k, q, d, H⟩
  obtain ⟨a, b, δ, H'⟩ := T
  obtain ⟨K₁, I, C', i₁, p, d₁, j, r, d₂, H1, H2, hpj, hK₁, hI, hC'⟩ := m1c2 X hX A Q (a ≫ q) hA.1 hQ
  have h1 : 0 ≤ lam t (Z I) := hA.2.2 K₁ I hK₁ hI ⟨_, _, _, H1⟩
  have h2 : a ≫ (q ≫ r) = 0 := by
    have h3 : j ≫ r = 0 := comp_distTriang_mor_zero₁₂ _ H2
    rw [← Category.assoc, ← hpj, Category.assoc, h3, comp_zero]
  obtain ⟨s, hs⟩ := Triangle.yoneda_exact₂ _ H' (q ≫ r) h2
  dsimp at s hs
  obtain ⟨K₂, I₂, C₂, i₂, p₂, e₁, j₂, c, e₂, H3, H4, hpj₂, hK₂, hI₂, hC₂⟩ := m1c2 X hX D C' s hD.1 hC'
  have h4 : s ≫ c = 0 := by
    have h3 : j₂ ≫ c = 0 := comp_distTriang_mor_zero₁₂ _ H4
    rw [← hpj₂, Category.assoc, h3, comp_zero]
  have h5 : r ≫ c = 0 := quot_epi hX H hK hC₂ _ (by rw [← Category.assoc, hs, Category.assoc, h4, comp_zero])
  have h6 : c = 0 := quot_epi hX H2 hI hC₂ _ h5
  have h7 : IsZero C₂ := (IsZero.iff_id_eq_zero _).2 (quot_epi hX H4 hI₂ hC₂ _ (by rw [h6, zero_comp]))
  have h8 : 0 ≤ lam t (Z I₂) := hD.2.2 K₂ I₂ hK₂ hI₂ ⟨_, _, _, H3⟩
  have h9 : lam t (Z C') = lam t (Z I₂) := by rw [lam_tri hX hZ t ⟨_, _, _, H4⟩, hZ.zero h7, lam_zero, add_zero]
  rw [lam_tri hX hZ t ⟨_, _, _, H2⟩, h9]
  exact add_nonneg h1 h8

/-- no maps from a larger to a smaller phase, in the heart -/
theorem ss_hz (hz : ∀ i, Z (X i) ∈ CLCHART.Hhalf) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) {E F : C} (hE : SS X Z t E) (hF : SS X Z s F) : HZ E F := by
  intro f
  obtain ⟨K, I, Q, i, p, d, j, q, d', H1, H2, hpj, hK, hI, hQ⟩ := m1c2 X hX E F f hE.1 hF.1
  rcases hh_hrt hX hZ hz hI with h | h
  · rw [← hpj, h.eq_of_tgt p 0, zero_comp]
  · have h1 := (lam_nonneg_iff h (hs.trans hst.le) ht).1 (hE.2.2 K I hK hI ⟨_, _, _, H1⟩)
    have h2 := hF.2.2 I Q hI hQ ⟨_, _, _, H2⟩
    have h3 := lam_tri hX hZ s ⟨_, _, _, H2⟩
    rw [hF.2.1] at h3
    have h4 := (lam_pos_iff h hs (hst.trans ht)).2 (hst.trans_le h1)
    linarith

end Z

end Heart

end CONDONE

namespace CONDONE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Heart

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

/-- the semistable objects of phase `φ`: the shift by `-⌊φ⌋` is semistable in the heart, of phase `φ - ⌊φ⌋` -/
def PP (X : B → C) (Z : C → ℂ) (φ : ℝ) (E : C) : Prop := SS X Z (Int.fract φ) (E⟦-⌊φ⌋⟧)

theorem pp_iff {X : B → C} {Z : C → ℂ} (hZ : Addv Z) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) {E : C} : PP X Z t E ↔ SS X Z t E := by
  have h2 : ⌊t⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
  unfold PP
  rw [Int.fract_eq_self.2 ⟨h0, h1⟩, h2, neg_zero]
  exact ⟨fun h => h.iso hZ (sh0 E).symm, fun h => h.iso hZ (sh0 E)⟩

theorem pp_sh {X : B → C} {Z : C → ℂ} (hZ : Addv Z) (φ : ℝ) (E : C) (n : ℤ) : PP X Z (φ + n) (E⟦n⟧) ↔ PP X Z φ E := by
  unfold PP
  rw [Int.fract_add_intCast, Int.floor_add_intCast]
  have e : E⟦n⟧⟦-(⌊φ⌋ + n)⟧ ≅ E⟦-⌊φ⌋⟧ := shc E (by ring)
  exact ⟨fun h => h.iso hZ e.symm, fun h => h.iso hZ e⟩

theorem PP.iso {X : B → C} {Z : C → ℂ} (hZ : Addv Z) {φ : ℝ} {E F : C} (h : PP X Z φ E) (e : F ≅ E) : PP X Z φ F := SS.iso hZ h (shi _ e)

variable [Linear ℂ C] {X : B → C} (hX : SMC X)

include hX

/-- the class of an object of the heart is `≥ 0` -/
theorem g_nonneg {g : C → B →₀ ℤ} (hg : Addv g) (hgX : ∀ i, g (X i) = Finsupp.single i 1) {E : C} (hE : Hrt X E) : 0 ≤ g E := by
  refine ExtCl.ind (R := fun E => 0 ≤ g E) (fun E h => (hg.zero h).ge) (fun E ⟨i, ⟨e⟩⟩ => by rw [hg.iso e, hgX]; exact Finsupp.single_nonneg.2 zero_le_one) ?_ hE
  intro A E D t h1 h2
  rw [hg.tri t]
  exact add_nonneg h1 h2

/-- the length of a class -/
noncomputable def len (c : B →₀ ℤ) : ℤ := Finsupp.linearCombination ℤ (fun _ : B => (1:ℤ)) c

omit hX in
theorem len_add {g : C → B →₀ ℤ} (hg : Addv g) {A E D : C} (t : Tri A E D) : len (g E) = len (g A) + len (g D) := by rw [hg.tri t, len, map_add]; rfl

theorem len_pos {g : C → B →₀ ℤ} (hg : Addv g) (hgX : ∀ i, g (X i) = Finsupp.single i 1) {E : C} (hE : Hrt X E) (h0 : ¬ IsZero E) : 0 < len (g E) := by
  have h : Addv fun E => ((len (g E) : ℤ) : ℝ) := fun T hT => by
    show ((len (g T.obj₂) : ℤ) : ℝ) = (len (g T.obj₁) : ℤ) + (len (g T.obj₃) : ℤ)
    rw [len_add hg (Tri.of hT)]; push_cast; rfl
  have := (h.pos (X := X) (fun i => by show (0:ℝ) < ((len (g (X i)) : ℤ) : ℝ); rw [hgX, len, Finsupp.linearCombination_single]; norm_num) hE).resolve_left h0
  exact_mod_cast this

/-- the charge of a class -/
noncomputable def chg (z : B → ℂ) (c : B →₀ ℤ) : ℂ := Finsupp.linearCombination ℤ z c

variable [IsTriangulated C]

/-- **HN filtrations in the heart.** The last clause controls the phases from below. -/
theorem hn_heart {g : C → B →₀ ℤ} (hg : Addv g) (hgX : ∀ i, g (X i) = Finsupp.single i 1) {z : B → ℂ} (hz : ∀ i, z i ∈ CLCHART.Hhalf) {Z : C → ℂ} (hZ : Addv Z) (hZg : ∀ E, Z E = chg z (g E)) :
    ∀ (n : ℕ) (E : C), Hrt X E → len (g E) < n → ∃ l, HN (PP X Z) E l ∧ (∀ p ∈ l, 0 ≤ p.1 ∧ p.1 < 1) ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 → (∀ K Q, Hrt X K → Hrt X Q → Tri K E Q → ¬ IsZero Q → 0 < lam t (Z Q)) → ∀ p ∈ l, t < p.1 := by
  have hzX : ∀ i, Z (X i) ∈ CLCHART.Hhalf := fun i => by rw [hZg, hgX, chg, Finsupp.linearCombination_single, one_smul]; exact hz i
  intro n
  induction n with
  | zero =>
    intro E hE hn
    by_cases h0 : IsZero E
    · exact ⟨[], .nil h0, by simp, by simp⟩
    · have := len_pos hX hg hgX hE h0
      simp only [Nat.cast_zero] at hn
      omega
  | succ n ih =>
    intro E hE hn
    by_cases h0 : IsZero E
    · exact ⟨[], .nil h0, by simp, by simp⟩
    let S : Set (B →₀ ℤ) := {c | ∃ K Q, Hrt X K ∧ Hrt X Q ∧ Tri K E Q ∧ ¬ IsZero Q ∧ g Q = c}
    have hS : S.Finite := by
      classical
      refine (Set.finite_Icc 0 (g E)).subset ?_
      rintro c ⟨K, Q, hK, hQ, t, -, rfl⟩
      refine ⟨g_nonneg hX hg hgX hQ, ?_⟩
      rw [hg.tri t]
      exact le_add_of_nonneg_left (g_nonneg hX hg hgX hK)
    have hS0 : S.Nonempty := ⟨g E, 0, E, .zero (isZero_zero C), hE, tri_zero_left (Iso.refl E) (isZero_zero C), h0, rfl⟩
    obtain ⟨c, ⟨K, Q, hK, hQ, T, hQ0, rfl⟩, hmin⟩ := hS.exists_minimalFor (fun c => (toLex (ph (chg z c), -len c) : ℝ ×ₗ ℤ)) S hS0
    have hle : ∀ K' Q', Hrt X K' → Hrt X Q' → Tri K' E Q' → ¬ IsZero Q' → ph (Z Q) < ph (Z Q') ∨ ph (Z Q) = ph (Z Q') ∧ len (g Q') ≤ len (g Q) := by
      intro K' Q' hK' hQ' T' h0'
      have h1 := le_total (toLex (ph (chg z (g Q)), -len (g Q)) : ℝ ×ₗ ℤ) (toLex (ph (chg z (g Q')), -len (g Q')))
      have h2 := h1.elim id fun h => hmin ⟨K', Q', hK', hQ', T', h0', rfl⟩ h
      rw [Prod.Lex.toLex_le_toLex] at h2
      rw [hZg, hZg]
      rcases h2 with h | ⟨h, h'⟩
      · exact .inl h
      · exact .inr ⟨h, neg_le_neg_iff.1 h'⟩
    have hhQ : Z Q ∈ CLCHART.Hhalf := (hh_hrt hX hZ hzX hQ).resolve_left hQ0
    set φ := ph (Z Q) with hφ
    have hφ0 : 0 ≤ φ := ph_nonneg hhQ
    have hφ1 : φ < 1 := ph_lt hhQ
    have hlQ : lam φ (Z Q) = 0 := (lam_zero_iff hhQ hφ0 hφ1).2 rfl
    have hsQ : SS X Z φ Q := by
      refine ⟨hQ, hlQ, fun K' Q' hK' hQ' T' => ?_⟩
      by_cases h0' : IsZero Q'
      · rw [hZ.zero h0', lam_zero]
      · obtain ⟨G, t1, t2⟩ := T.assocL T'
        have h3 := hle G Q' (ExtCl.tri t1 hK hK') hQ' t2 h0'
        exact (lam_nonneg_iff ((hh_hrt hX hZ hzX hQ').resolve_left h0') hφ0 hφ1).2 (h3.elim le_of_lt fun h => h.1.le)
    have hlen := len_add hg T
    have hlQ' := len_pos hX hg hgX hQ hQ0
    obtain ⟨l, h1, h2, h3⟩ := ih K hK (by push_cast at hn; omega)
    have h4 : ∀ p ∈ l, φ < p.1 := by
      refine h3 φ hφ0 hφ1 fun K' Q' hK' hQ' T' h0' => ?_
      obtain ⟨F, t1, t2⟩ := T.assocR T'
      have hF : Hrt X F := ExtCl.tri t2 hQ' hQ
      have h5 := len_add hg t2
      have h6 := len_pos hX hg hgX hQ' h0'
      have hF0 : ¬ IsZero F := fun h => by
        have h7 : len (g F) = 0 := by rw [hg.zero h, len, map_zero]
        omega
      have h8 := (hle K' F hK' hF t1 hF0).resolve_right fun h => by have := h.2; omega
      have h9 := (lam_pos_iff ((hh_hrt hX hZ hzX hF).resolve_left hF0) hφ0 hφ1).2 h8
      rw [lam_tri hX hZ φ t2, hlQ, add_zero] at h9
      exact h9
    refine ⟨l ++ [(φ, Q)], HN.snoc' T h1 ((pp_iff hZ hφ0 hφ1).2 hsQ) hQ0 h4, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact h2 p hp
      · rw [List.mem_singleton.1 hp]; exact ⟨hφ0, hφ1⟩
    · intro t ht0 ht1 ht p hp
      have h5 : t < φ := (lam_pos_iff hhQ ht0 ht1).1 (ht K Q hK hQ T hQ0)
      rcases List.mem_append.1 hp with hp | hp
      · exact h5.trans (h4 p hp)
      · rw [List.mem_singleton.1 hp]; exact h5

/-- each object lies in a finite window -/
theorem window (E : C) : ∃ (a : ℤ) (n : ℕ), Wn X (Set.Ico a (a + n)) E := by
  obtain ⟨m, hm⟩ := hX.gen E
  have h : ∃ b, Lo X b E := by
    refine ExtCl.ind (R := fun E => ∃ b, Lo X b E) (fun E h => ⟨0, .zero h⟩) (fun E ⟨i, n, _, e⟩ => ⟨n + 1, .base ⟨i, n, by omega, e⟩⟩) ?_ hm
    rintro A E D t ⟨a, ha⟩ ⟨d, hd⟩
    exact ⟨max a d, ExtCl.tri t (ha.mono (le_max_left _ _)) (hd.mono (le_max_right _ _))⟩
  obtain ⟨b, hb⟩ := h
  refine ⟨m, (b - m).toNat, Wn.mono (I := Set.Ico m b) (J := Set.Ico m (m + ((b - m).toNat : ℤ))) (fun x hx => ?_) (hX.wn_inter hm hb)⟩
  have h1 := hx.1; have h2 := hx.2
  exact ⟨h1, by omega⟩

/-- **HN filtrations in the whole category** -/
theorem hn_all {g : C → B →₀ ℤ} (hg : Addv g) (hgX : ∀ i, g (X i) = Finsupp.single i 1) {z : B → ℂ} (hz : ∀ i, z i ∈ CLCHART.Hhalf) {Z : C → ℂ} (hZ : Addv Z) (hZg : ∀ E, Z E = chg z (g E)) :
    ∀ (n : ℕ) (a : ℤ) (E : C), Wn X (Set.Ico a (a + n)) E → ∃ l, HN (PP X Z) E l ∧ ∀ p ∈ l, (a : ℝ) ≤ p.1 ∧ p.1 < a + n := by
  intro n
  induction n with
  | zero =>
    intro a E hE
    exact ⟨[], .nil (hX.zeroUL (le_refl a) (up_iff.2 (Wn.mono (I := Set.Ico a (a + ((0:ℕ):ℤ))) (J := Set.Ici a) (fun x hx => hx.1) hE)) (lo_iff.2 (Wn.mono (I := Set.Ico a (a + ((0:ℕ):ℤ))) (J := Set.Iio a) (fun x hx => by have := hx.2; simpa using this) hE))), by simp⟩
  | succ n ih =>
    intro a E hE
    obtain ⟨E₁, E₂, t, h1, h2⟩ := hX.dec (a + 1) hE
    obtain ⟨l₁, h3, h4⟩ := ih (a + 1) E₁ (Wn.mono (I := Set.Ico a (a + ((n + 1 : ℕ) : ℤ)) ∩ Set.Ici (a + 1)) (J := Set.Ico (a + 1) (a + 1 + (n : ℤ))) (fun x hx => ⟨hx.2, by have := hx.1.2; push_cast at this; omega⟩) h1)
    have h5 : Hrt X (E₂⟦-a⟧) := hrt_iff.2 (Wn.shift (J := {0}) (-a) (fun x hx => by
      have h6 := hx.1.1; have h7 := Set.mem_Iio.1 hx.2
      exact Set.mem_singleton_iff.2 (by omega)) h2)
    obtain ⟨l₂, h6, h7, -⟩ := hn_heart hX hg hgX hz hZ hZg ((len (g (E₂⟦-a⟧))).toNat + 1) _ h5 (by push_cast; omega)
    have h8 := HN.iso' (HN.shift' a (fun φ E h => (pp_sh hZ φ E a).2 h) h6) (shiftNegShift E₂ a).symm
    refine ⟨_, HN.glue h3 h8 t ?_, ?_⟩
    · intro p hp q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have h9 := (h4 p hp).1; have h10 := (h7 r hr).2
      push_cast at h9
      show r.1 + a < p.1
      linarith
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · have h9 := h4 p hp
        push_cast at h9 ⊢
        exact ⟨by linarith [h9.1], by linarith [h9.2]⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
        have h10 := h7 r hr
        have h11 : (0:ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        exact ⟨by show (a:ℝ) ≤ r.1 + a; linarith [h10.1], by show r.1 + (a:ℝ) < a + (n + 1); linarith [h10.2]⟩

end Heart

end CONDONE

namespace CONDONE

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated VIII10C.CatStab SMCD

open scoped ZeroObject

set_option linter.unusedSectionVars false

universe v u w

section Ex

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

/-- the charge of a shift -/
theorem Z_sh {Z : C → ℂ} (hZ : Addv Z) (E : C) (n : ℤ) : Z (E⟦n⟧) = Complex.exp (Real.pi * n * Complex.I) * Z E := by
  have h : ∀ n : ℤ, Z (E⟦n + 1⟧) = -Z (E⟦n⟧) := fun n => by rw [← hZ.sh, hZ.iso (shc E rfl)]
  have h' : ∀ n : ℤ, Complex.exp (Real.pi * ((n + 1 : ℤ) : ℂ) * Complex.I) = -Complex.exp (Real.pi * n * Complex.I) := fun n => by
    rw [show (Real.pi : ℂ) * ((n + 1 : ℤ) : ℂ) * Complex.I = Real.pi * n * Complex.I + Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  induction n using Int.induction_on with
  | zero => rw [hZ.iso (sh0 E)]; simp
  | succ n ih => rw [h, h', ih, neg_mul]
  | pred n ih =>
    have h1 := h (-(n:ℤ) - 1)
    have h2 := h' (-(n:ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [← neg_eq_iff_eq_neg.2 h1, ih, h2, neg_mul, neg_neg]

theorem chg_add {z : B → ℂ} {g : C → B →₀ ℤ} (hg : Addv g) : Addv fun E => chg z (g E) := fun T hT => by
  show chg z (g T.obj₂) = chg z (g T.obj₁) + chg z (g T.obj₃)
  rw [hg T hT, chg, map_add]; rfl

variable [Linear ℂ C] {X : B → C} (hX : SMC X)

include hX

/-- the support property on the heart -/
theorem supp_hrt [Finite B] {Z : C → ℂ} (hZ : Addv Z) (hz : ∀ i, Z (X i) ∈ CLCHART.Hhalf) (f : C → ℝ) (hf : Addv f) : ∃ K : ℝ, ∀ E, Hrt X E → |f E| ≤ K * ‖Z E‖ := by
  obtain ⟨ε, hε, h1⟩ := exists_lin hz
  have := Fintype.ofFinite B
  let u : ℂ → ℝ := fun w => ε * w.re + w.im
  have hu : ∀ w, u w ≤ (ε + 1) * ‖w‖ := fun w => by
    have h2 := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) hε.le
    have h3 := Complex.im_le_norm w
    show ε * w.re + w.im ≤ _
    linarith
  let K : ℝ := ∑ i, |f (X i)| / u (Z (X i))
  have hK0 : ∀ i, 0 ≤ |f (X i)| / u (Z (X i)) := fun i => div_nonneg (abs_nonneg _) (h1 i).le
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hK0 i
  refine ⟨K * (ε + 1), fun E hE => ?_⟩
  have h2 : |f E| ≤ K * u (Z E) := by
    have hb : ∀ E, (∃ i, Nonempty (E ≅ X i)) → |f E| ≤ K * u (Z E) := by
      rintro E ⟨i, ⟨e⟩⟩
      rw [hf.iso e, hZ.iso e]
      have h3 : |f (X i)| / u (Z (X i)) ≤ K := Finset.single_le_sum (f := fun i => |f (X i)| / u (Z (X i))) (fun i _ => hK0 i) (Finset.mem_univ i)
      exact (div_le_iff₀ (h1 i)).1 h3
    have hs : ∀ A E D : C, Tri A E D → |f A| ≤ K * u (Z A) → |f D| ≤ K * u (Z D) → |f E| ≤ K * u (Z E) := by
      intro A E D t h3 h4
      have h5 : u (Z E) = u (Z A) + u (Z D) := by rw [hZ.tri t]; show ε * (Z A + Z D).re + (Z A + Z D).im = _; rw [Complex.add_re, Complex.add_im]; ring
      rw [hf.tri t, h5, mul_add]
      exact (abs_add_le _ _).trans (add_le_add h3 h4)
    exact ExtCl.ind (R := fun E => |f E| ≤ K * u (Z E)) (fun E h => by rw [hf.zero h, hZ.zero h]; simp [u]) hb hs hE
  refine h2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu _) hK

variable [IsTriangulated C]

/-- **the stability condition of a simple-minded collection and charges in `Hhalf`** -/
noncomputable def mkC [Finite B] {g : C → B →₀ ℤ} (hg : Addv g) (hgX : ∀ i, g (X i) = Finsupp.single i 1) {z : B → ℂ} (hz : ∀ i, z i ∈ CLCHART.Hhalf) : Cond C where
  Z E := chg z (g E)
  P := PP X fun E => chg z (g E)
  add := chg_add hg
  iso h e := PP.iso (chg_add hg) h e.symm
  zero h := ss_zero hX (chg_add hg) ((isZero_shift _).2 h)
  sum {φ E F} hE hF := ss_tri hX (chg_add hg) ((Tri.of (binaryBiproductTriangle_distinguished E F)).shift _) hE hF
  charge {φ E} hE h0 := by
    have hZ := chg_add (z := z) hg
    have hzX : ∀ i, chg z (g (X i)) ∈ CLCHART.Hhalf := fun i => by rw [hgX, chg, Finsupp.linearCombination_single, one_smul]; exact hz i
    have h1 := (hh_hrt hX hZ hzX hE.1).resolve_left fun h => h0 ((isZero_shift _).1 h)
    have h2 := (lam_zero_iff h1 (Int.fract_nonneg φ) (Int.fract_lt_one φ)).1 hE.2.1
    refine ⟨_, norm_pos' h1, ?_⟩
    have h3 := ph_polar (chg z (g (E⟦-⌊φ⌋⟧)))
    rw [← h2] at h3
    have h4 := hZ.iso (shiftNegShift E ⌊φ⌋)
    have h5 := Z_sh hZ (E⟦-⌊φ⌋⟧) ⌊φ⌋
    show chg z (g E) = _
    refine h4.symm.trans (h5.trans ?_)
    show _ * chg z (g (E⟦-⌊φ⌋⟧)) = _
    conv_lhs => rw [h3]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    have h6 : (φ : ℂ) = (⌊φ⌋ : ℂ) + ((Int.fract φ : ℝ) : ℂ) := by
      have := Int.floor_add_fract φ
      exact_mod_cast this.symm
    conv_rhs => rw [h6]
    ring
  shift {φ E} := by
    have h := pp_sh (X := X) (chg_add (z := z) hg) φ E 1
    push_cast at h
    exact h
  hom {φ ψ E F} hψ hE hF := by
    have hZ := chg_add (z := z) hg
    have hzX : ∀ i, chg z (g (X i)) ∈ CLCHART.Hhalf := fun i => by rw [hgX, chg, Finsupp.linearCombination_single, one_smul]; exact hz i
    rcases (Int.floor_mono hψ.le).lt_or_eq with h | h
    · have h1 : Up X ⌊φ⌋ E := (up_shift (a := ⌊φ⌋) (b := 0) (-⌊φ⌋) (by ring)).1 (hX.hrt_iff'.1 hE.1).1
      have h2 : Lo X (⌊ψ⌋ + 1) F := (lo_shift (a := ⌊ψ⌋ + 1) (b := 1) (-⌊ψ⌋) (by ring)).1 (hX.hrt_iff'.1 hF.1).2
      exact hX.hzUL (by omega) h1 h2
    · have hF' : SS X (fun E => chg z (g E)) (Int.fract ψ) (F⟦-⌊φ⌋⟧) := by rw [← h]; exact hF
      refine (hz_shift (-⌊φ⌋)).1 (ss_hz hX hZ hzX (Int.fract_nonneg ψ) ?_ (Int.fract_lt_one φ) hE hF')
      unfold Int.fract
      rw [h]; linarith
  hn E := by
    obtain ⟨a, n, h⟩ := window hX E
    obtain ⟨l, hl, -⟩ := hn_all hX hg hgX hz (chg_add hg) (fun _ => rfl) n a E h
    exact ⟨l, hl⟩
  supp f hf := by
    have hZ := chg_add (z := z) hg
    have hzX : ∀ i, chg z (g (X i)) ∈ CLCHART.Hhalf := fun i => by rw [hgX, chg, Finsupp.linearCombination_single, one_smul]; exact hz i
    obtain ⟨K, hK⟩ := supp_hrt hX hZ hzX f hf
    refine ⟨K, fun φ E hE => ?_⟩
    have h1 := hK _ hE.1
    have h2 : |f (E⟦-⌊φ⌋⟧)| = |f E| := by rcases Addv.sh' (ξ := f) hf E (-⌊φ⌋) with h | h <;> rw [h]; exact abs_neg _
    have h3 : ‖chg z (g (E⟦-⌊φ⌋⟧))‖ = ‖chg z (g E)‖ := by
      rcases Addv.sh' hZ E (-⌊φ⌋) with h | h <;> rw [show chg z (g (E⟦-⌊φ⌋⟧)) = _ from h]; exact norm_neg _
    rw [h2, h3] at h1
    exact h1

/-- the class of the constructed condition -/
theorem uc_mkC [Finite B] {g : C → B →₀ ℤ} (hg : Addv g) (hgX : ∀ i, g (X i) = Finsupp.single i 1) {z : B → ℂ} (hz : ∀ i, z i ∈ CLCHART.Hhalf) (E : C) : Uc (mkC hX hg hgX hz) E ↔ Up X 0 E := by
  rw [uc_iff]
  constructor
  · refine ExtCl.bind fun A ⟨φ, h0, hA⟩ => ?_
    have h1 : Up X ⌊φ⌋ A := (up_shift (a := ⌊φ⌋) (b := 0) (-⌊φ⌋) (by ring)).1 (hX.hrt_iff'.1 hA.1).1
    exact h1.mono (Int.floor_nonneg.2 h0)
  · refine (isExtCl_extCl _).up_le fun i n hn => ?_
    obtain ⟨l, h1, h2, -⟩ := hn_heart hX hg hgX hz (chg_add hg) (fun _ => rfl) ((len (g (X i))).toNat + 1) _ (hrt_gen X i) (by push_cast; omega)
    refine Ph.shift (σ := mkC hX hg hgX hz) (I := Set.Ici 0) n (fun a ha => ?_) (hn_ph (σ := mkC hX hg hgX hz) h1 fun p hp => (h2 p hp).1)
    have h3 : (0:ℝ) ≤ n := by exact_mod_cast hn
    exact add_nonneg ha h3

end Ex

section Uniq

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable {B : Type w}

theorem HN.of_nil {P : ℝ → C → Prop} {E : C} {l : List (ℝ × C)} (h : HN P E l) (hl : l = []) : IsZero E := by
  cases h with
  | nil h => exact h
  | snoc => simp at hl

theorem lam_hn {σ : Cond C} {t : ℝ} (h0 : 0 ≤ t) {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : ∀ p ∈ l, t ≤ p.1 ∧ p.1 < 1) : 0 ≤ lam t (σ.Z E) := by
  induction h with
  | nil h => rw [Addv.zero (ξ := σ.Z) σ.add h, lam_zero]
  | @snoc E' E A l φ f g d _ H hA hA0 _ ih =>
    obtain ⟨m, hm, h1⟩ := σ.charge hA hA0
    have h2 := hl (φ, A) (by simp)
    have h3 : 0 ≤ lam t (σ.Z A) := by rw [h1]; exact (lam_polar_nonneg hm (by linarith [h2.1]) (by linarith [h2.2])).2 h2.1
    rw [Addv.tri (ξ := σ.Z) σ.add ⟨f, g, d, H⟩, lam_add]
    exact add_nonneg (ih fun p hp => hl p (List.mem_append_left _ hp)) h3

theorem lam_hn_pos {σ : Cond C} {t : ℝ} (h0 : 0 ≤ t) {E : C} {l : List (ℝ × C)} (h : HN σ.P E l) (hl : ∀ p ∈ l, t < p.1 ∧ p.1 < 1) : l = [] ∨ 0 < lam t (σ.Z E) := by
  cases h with
  | nil h => exact .inl rfl
  | @snoc E' _ A l φ f g d h' H hA hA0 _ =>
    right
    obtain ⟨m, hm, h1⟩ := σ.charge hA hA0
    have h2 := hl (φ, A) (by simp)
    have h3 : 0 < lam t (σ.Z A) := by rw [h1]; exact (lam_polar_pos hm (by linarith [h2.1]) (by linarith [h2.2])).2 h2.1
    have h4 := lam_hn h0 h' fun p hp => ⟨(hl p (List.mem_append_left _ hp)).1.le, (hl p (List.mem_append_left _ hp)).2⟩
    rw [Addv.tri (ξ := σ.Z) σ.add ⟨f, g, d, H⟩, lam_add]
    exact add_pos_of_nonneg_of_pos h4 h3

variable [Linear ℂ C] [IsTriangulated C] {X : B → C} (hX : SMC X)

include hX

/-- the semistable objects of a condition with the class `Up X 0` are determined by `X` and `Z` -/
theorem P_eq {σ : Cond C} (hU : ∀ E, Uc σ E ↔ Up X 0 E) (φ : ℝ) (E : C) : σ.P φ E ↔ PP X σ.Z φ E := by
  have hZ : Addv σ.Z := σ.add
  have hH := (s2 (B := B) σ).2.2.2 X hX hU
  have main : ∀ t : ℝ, 0 ≤ t → t < 1 → ∀ E, σ.P t E ↔ SS X σ.Z t E := by
    intro t ht0 ht1 E
    constructor
    · intro hE
      have hPh : Ph σ {t} E := .base ⟨t, rfl, hE⟩
      refine ⟨(hH E).2 ?_, ?_, ?_⟩
      · obtain ⟨l, hl⟩ := σ.hn E
        have h1 := hn_ge hl 0 fun F hF => Ph.hz (by rintro a rfl b hb; exact lt_of_lt_of_le hb ht0) hPh hF
        have h2 := hn_lt hl 1 fun F hF => Ph.hz (by rintro a ha b rfl; exact lt_of_lt_of_le ht1 ha) hF hPh
        exact ⟨l, hl, fun p hp => ⟨h1 p hp, h2 p hp⟩⟩
      · by_cases h0 : IsZero E
        · rw [hZ.zero h0, lam_zero]
        · obtain ⟨m, -, h1⟩ := σ.charge hE h0
          rw [h1, lam_polar, sub_self, mul_zero, Real.sin_zero, mul_zero]
      · intro K Q hK hQ T
        obtain ⟨l, hl, h1⟩ := (hH Q).1 hQ
        obtain ⟨l', hl', h1'⟩ := (hH K).1 hK
        have h2 := hn_ge hl t fun F hF => T.rot.hzL (Ph.hz (by rintro a rfl b hb; exact hb) hPh hF)
          (Ph.hz (I := Set.Ici 1) (fun a ha b hb => (Set.mem_Iio.1 hb).trans (lt_of_lt_of_le ht1 ha))
            (Ph.shift (I := Set.Ici 0) 1 (fun a ha => by have := Set.mem_Ici.1 ha; rw [Set.mem_Ici]; push_cast; linarith) (hn_ph hl' fun p hp => (h1' p hp).1)) hF)
        exact lam_hn ht0 hl fun p hp => ⟨h2 p hp, (h1 p hp).2⟩
    · rintro ⟨hE, h0, hq⟩
      obtain ⟨l, hl, h1⟩ := (hH E).1 hE
      cases hl with
      | nil h => exact σ.zero h
      | @snoc E' _ A l φ f g d h' H hA hA0 hlt =>
        have hE' : Hrt X E' := (hH E').2 ⟨l, h', fun p hp => h1 p (List.mem_append_left _ hp)⟩
        have h2 := h1 (φ, A) (by simp)
        have hA' : Hrt X A := (hH A).2 ⟨_, HN.single hA hA0, fun p hp => by rw [List.mem_singleton.1 hp]; exact h2⟩
        have h3 := hq E' A hE' hA' ⟨f, g, d, H⟩
        obtain ⟨m, hm, h4⟩ := σ.charge hA hA0
        have h5 : t ≤ φ := by
          rw [h4] at h3
          exact (lam_polar_nonneg hm (by linarith [h2.1]) (by linarith [h2.2])).1 h3
        have h6 : lam t (σ.Z E) = lam t (σ.Z E') + lam t (σ.Z A) := by rw [hZ.tri ⟨f, g, d, H⟩, lam_add]
        have h7 := lam_hn_pos ht0 h' fun p hp => ⟨h5.trans_lt (hlt p hp), (h1 p (List.mem_append_left _ hp)).2⟩
        have h8 := lam_hn ht0 h' fun p hp => ⟨(h5.trans_lt (hlt p hp)).le, (h1 p (List.mem_append_left _ hp)).2⟩
        have h9 : l = [] := h7.resolve_right fun h => by linarith
        have h10 : IsZero E' := HN.of_nil h' h9
        subst h9
        have h11 : φ = t := by
          have h12 : ¬ 0 < lam t (σ.Z A) := by linarith
          rw [h4, lam_polar_pos hm (by linarith [h2.1]) (by linarith [h2.2])] at h12
          exact le_antisymm (not_lt.1 h12) h5
        obtain ⟨e⟩ := Tri.iso₂₃ ⟨f, g, d, H⟩ h10
        rw [← h11]
        exact σ.iso hA e.symm
  have h1 := P_sh (σ := σ) φ E (-⌊φ⌋)
  rw [← h1, show φ + ((-⌊φ⌋ : ℤ) : ℝ) = Int.fract φ by push_cast; rw [← sub_eq_add_neg]; rfl]
  exact main _ (Int.fract_nonneg φ) (Int.fract_lt_one φ) _

/-- additive functions that agree on the collection are equal -/
theorem add_ext {G : Type*} [AddCommGroup G] {ξ ζ : C → G} (hξ : Addv ξ) (hζ : Addv ζ) (h : ∀ i, ξ (X i) = ζ (X i)) (E : C) : ξ E = ζ E := by
  have hd : Addv fun E => ξ E - ζ E := fun T hT => by
    show ξ T.obj₂ - ζ T.obj₂ = (ξ T.obj₁ - ζ T.obj₁) + (ξ T.obj₃ - ζ T.obj₃)
    rw [hξ T hT, hζ T hT]; abel
  obtain ⟨m, hm⟩ := hX.gen E
  have hb : ∀ E, (∃ i, ∃ n ≥ m, Nonempty (E ≅ (X i)⟦n⟧)) → ξ E - ζ E = 0 := by
    rintro E ⟨i, n, -, ⟨e⟩⟩
    have h1 := hd.iso e
    have h2 : ξ (X i) - ζ (X i) = 0 := sub_eq_zero.2 (h i)
    rcases hd.sh' (X i) n with h3 | h3
    · exact h1.trans (h3.trans h2)
    · exact h1.trans (h3.trans (neg_eq_zero.2 h2))
  have hs : ∀ A E D : C, Tri A E D → ξ A - ζ A = 0 → ξ D - ζ D = 0 → ξ E - ζ E = 0 := fun A E D t h1 h2 =>
    (hd.tri t).trans (by show ξ A - ζ A + (ξ D - ζ D) = 0; rw [h1, h2, add_zero])
  exact sub_eq_zero.1 (ExtCl.ind (R := fun E => ξ E - ζ E = 0) (fun E h => hd.zero h) hb hs hm)

/-- a condition with the class `Up X 0` is fixed by its charges on `X` -/
theorem cond_ext {σ τ : Cond C} (hσ : ∀ E, Uc σ E ↔ Up X 0 E) (hτ : ∀ E, Uc τ E ↔ Up X 0 E) (h : ∀ i, σ.Z (X i) = τ.Z (X i)) : σ = τ := by
  have hZ : σ.Z = τ.Z := funext (add_ext hX σ.add τ.add h)
  have hP : σ.P = τ.P := by
    funext φ E
    rw [eq_iff_iff, P_eq hX hσ, P_eq hX hτ, hZ]
  cases σ; cases τ
  cases hZ; cases hP
  rfl

end Uniq

section Main

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable (B : Type w)

/-- S1: `K_0(C)` free with a basis indexed by `B`, `B` finite, `X` simple-minded, `z i ∈ Hhalf`: exactly one stability condition has the charges `z i` and the class `Up X 0` -/
def S1 : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∀ z : B → ℂ, (∀ i, z i ∈ CLCHART.Hhalf) →
  ∃! σ : Cond C, (∀ i, σ.Z (X i) = z i) ∧ ∀ E, Uc σ E ↔ Up X 0 E

/-- S1 with a class function in place of a basis of `K_0(C)` -/
def S1g : Prop := ∀ [Finite B] (X : B → C) (g : C → B →₀ ℤ), SMC X → Addv g → (∀ i, g (X i) = Finsupp.single i 1) → ∀ z : B → ℂ, (∀ i, z i ∈ CLCHART.Hhalf) →
  ∃! σ : Cond C, (∀ i, σ.Z (X i) = z i) ∧ ∀ E, Uc σ E ↔ Up X 0 E

variable {C B}

/-- the class function of a basis of `K_0(C)` -/
theorem cls_fun [Finite B] (b : Module.Basis B ℤ (K0 C)) {X : B → C} (hX : SMC X) : ∃ g : C → B →₀ ℤ, Addv g ∧ ∀ i, g (X i) = Finsupp.single i 1 := by
  obtain ⟨b', hb'⟩ := m1d b X hX
  refine ⟨fun E => b'.repr (cls E), fun T hT => ?_, fun i => by show b'.repr (cls (X i)) = _; rw [← hb', b'.repr_self]⟩
  show b'.repr _ = b'.repr _ + b'.repr _
  rw [cls_add T hT, map_add]

variable [IsTriangulated C]

theorem s1g : S1g C B := by
  intro _ X g hX hg hgX z hz
  refine ⟨mkC hX hg hgX hz, ⟨fun i => ?_, uc_mkC hX hg hgX hz⟩, fun τ hτ => cond_ext hX hτ.2 (uc_mkC hX hg hgX hz) fun i => ?_⟩
  · show chg z (g (X i)) = z i
    rw [hgX, chg, Finsupp.linearCombination_single, one_smul]
  · rw [hτ.1 i]
    show z i = chg z (g (X i))
    rw [hgX, chg, Finsupp.linearCombination_single, one_smul]

theorem s1 : S1 C B := by
  intro _ b X hX z hz
  obtain ⟨g, hg, hgX⟩ := cls_fun b hX
  exact s1g X g hX hg hgX z hz

end Main

end CONDONE
