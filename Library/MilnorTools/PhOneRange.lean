/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.WedgeFromShelling
public import Library.MilnorTools.SwMulSelf
public import Library.MilnorTools.PathConnOfHom
public import Library.ThirdParty.AlgebraicTopology.Singular.Sphere

@[expose] public section

/-!
# The join of cyclic sets and the Fermat hypersurface, and quotient models

`Y` is the join of `n` copies of the set of the `h`-th roots of unity, with `h = r k`. `F` is the hypersurface `∑ z_i^h = 1` in `ℂ^n`. The group is a group of monomial matrices with the entries in the `r`-th roots of unity.

HAND PROOF.
1. `fY`. Send a point of `Y` with the weight `t_i` at the label `ω^l` in the slot `i` to the point with `z_i = t_i^(1/h) ω^l`. This map is continuous and injective, and `Y` is compact, so it is an embedding. Its image is the set of the points of `F` with all `z_i^h` real and `≥ 0` (`fY_range`).
2. `ph`. Let `w_i = z_i^h`, `u_i = max(0, Re w_i)`, `b_i = (1 - s) w_i + s u_i` and `B = ∑ b_i`. The deformation sends `z_i` to `z_i (b_i/(B w_i))^(1/h)`. Here `B ≥ 1`, because `∑ Re w_i = 1` (`BB_ge`). The number `b_i/w_i` has a real part `≥ 0` and an absolute value `≤ 1`, so the principal root is defined.
3. The new powers are `b_i/B`, with the sum 1, so the deformation stays in `F` (`ph_mem`). It is continuous, also at `z_i = 0`, because the new coordinate is not larger than the old one (`ph_norm`, `ph_cont`). It is the identity at `s = 0` and on the image of `Y` (`ph_fix`). At `s = 1` it lies in the image of `Y`.
4. `equivYF`. All these maps depend only on the powers `z_i^h` and are linear in the direction of `z_i`. So they commute with the monomial matrices (`ph_rel`, `emb_rel`), and `Y` and `F` are equivariantly homotopy equivalent.
5. `Wd.dec`, `Wd.cone`. Let `v` be a vertex of a complex. If the deletion of `v` and the link of `v` are shellable of the right dimensions, then the complex is shellable: first the facets without `v`, then those with `v`. The numbers of spheres add. A cone is shellable with no sphere.
6. `SK`, `SKE`. By induction on the number of the vertices, the complex of the sets with at most `b_j` vertices in the class `A_j` is shellable, with `∏ C(|A_j| - 1, b_j)` spheres. The step uses the rule of Pascal. Each extra vertex over the boundary of a simplex adds one term. By `Wd.wedge` a shellable complex is a wedge of this number of spheres.
7. `Y_wedge`. With `n` classes of `h` vertices and `b_j = 1` this gives `(h - 1)^n` spheres of dimension `n - 1`.
8. `clauseAct`. The relations `y = g x` on `Y` and on `F` are actions of the group.

The definitions `VV`, `VT`, `MK` and `Seg` prepare the model of the quotient by a stabilizer: the blocks of the coordinates, and one cone vertex for each further sheet.

FIDELITY STATEMENT. This is a support file. The paper does not print its statements.
-/

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.deprecated false

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap

/-- the join of `n` copies of the discrete set `D = μ_h`, as a complex on the pairs (slot, label): at most one label in each slot -/
noncomputable def JK (n h : ℕ) [NeZero h] : Finset (Finset (Fin n × ZMod h)) := by
  classical exact Finset.univ.filter fun s => ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u = v

/-- the space `Y = D^{*n}` in coordinates: the coordinate `(i, l)` is the weight of the label `ω^l` in the slot `i` -/
abbrev Y (n h : ℕ) [NeZero h] : Type := R (JK n h)

/-- the Fermat hypersurface `∑ z_i^h = 1` in `ℂ^n` -/
abbrev Fer (n h : ℕ) : Type := {z : Fin n → ℂ // ∑ i, z i ^ h = 1}

/-- the action on the vertices: the slot moves with the permutation, the label is multiplied by the entry `ζ_r^a = ζ_h^(k a)`, `h = r k` -/
def av {r n : ℕ} (k : ℕ) [NeZero (r * k)] (g : Mon r n) (v : Fin n × ZMod (r * k)) : Fin n × ZMod (r * k) :=
  (g.s v.1, v.2 + ((g.a v.1).val * k : ℕ))

/-- `y = g x` in `Y` -/
def relY {r n k : ℕ} [NeZero (r * k)] (g : Mon r n) (x y : Y n (r * k)) : Prop := ∀ v, y.1 (av k g v) = x.1 v

/-- `y = g x` in the hypersurface: matrix multiplication -/
def relF {r n : ℕ} [NeZero r] {h : ℕ} (g : Mon r n) (x y : Fer n h) : Prop := y.1 = toMat g *ᵥ x.1

/-- a `W`-homotopy equivalence of two spaces with actions, given by the relations `y = g x`: maps and homotopies that commute with `W` -/
def WEquiv {G A B : Type} [TopologicalSpace A] [TopologicalSpace B] (W : Set G) (ra : G → A → A → Prop) (rb : G → B → B → Prop) : Prop :=
  ∃ (f : C(A, B)) (f' : C(B, A)) (H : ContinuousMap.Homotopy (f'.comp f) (ContinuousMap.id A)) (H' : ContinuousMap.Homotopy (f.comp f') (ContinuousMap.id B)),
    (∀ g ∈ W, ∀ x y, ra g x y → rb g (f x) (f y)) ∧ (∀ g ∈ W, ∀ x y, rb g x y → ra g (f' x) (f' y)) ∧
    (∀ t, ∀ g ∈ W, ∀ x y, ra g x y → ra g (H (t, x)) (H (t, y))) ∧ ∀ t, ∀ g ∈ W, ∀ x y, rb g x y → rb g (H' (t, x)) (H' (t, y))

section Join

variable {n h : ℕ} [NeZero h]

lemma mem_JK {s : Finset (Fin n × ZMod h)} : s ∈ JK n h ↔ ∀ u ∈ s, ∀ v ∈ s, u.1 = v.1 → u = v := by simp [JK]

lemma JK_cx : IsComplex (JK n h) := ⟨mem_JK.2 (by simp), fun s hs t hts => mem_JK.2 fun u hu v hv => mem_JK.1 hs u (hts hu) v (hts hv)⟩

/-- the points of `Y`: weights `≥ 0`, at most one label in each slot, total weight 1 -/
lemma mem_Y {x : Fin n × ZMod h → ℝ} : x ∈ HXP3T95HW.Coord (JK n h) ↔
    (∀ v, 0 ≤ x v) ∧ (∀ i l l', x (i, l) ≠ 0 → x (i, l') ≠ 0 → l = l') ∧ ∑ v, x v = 1 := by
  classical
  constructor
  · rintro ⟨h0, s, hs, hz, h1⟩
    refine ⟨h0, fun i l l' h h' => ?_, ?_⟩
    · have := mem_JK.1 hs (i, l) (by by_contra h2; exact h (hz _ h2)) (i, l') (by by_contra h2; exact h' (hz _ h2)) rfl
      exact congrArg Prod.snd this
    · rw [← h1]; exact (Finset.sum_subset (Finset.subset_univ s) fun a _ ha => hz a ha).symm
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, Finset.univ.filter fun v => x v ≠ 0, mem_JK.2 ?_, fun a ha => ?_, ?_⟩
    · rintro ⟨i, l⟩ hu ⟨j, l'⟩ hv (rfl : i = j)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      rw [h1 i l l' hu hv]
    · by_contra hne; exact ha (by simp [hne])
    · rw [Finset.sum_filter_ne_zero, h2]

/-- the weight of a slot -/
noncomputable def wt (x : Fin n × ZMod h → ℝ) (i : Fin n) : ℝ := ∑ l, x (i, l)

lemma wt_eq {x : Y n h} {i : Fin n} {l : ZMod h} (hl : x.1 (i, l) ≠ 0) : wt x.1 i = x.1 (i, l) :=
  Finset.sum_eq_single l (fun l' _ hne => by by_contra h'; exact hne ((mem_Y.1 x.2).2.1 i l' l h' hl)) (by simp)

lemma wt_nonneg (x : Y n h) (i : Fin n) : 0 ≤ wt x.1 i := Finset.sum_nonneg fun l _ => (mem_Y.1 x.2).1 _

lemma wt_sum (x : Y n h) : ∑ i, wt x.1 i = 1 := by rw [← (mem_Y.1 x.2).2.2, Fintype.sum_prod_type]; rfl

lemma wt_zero {x : Y n h} {i : Fin n} : wt x.1 i = 0 ↔ ∀ l, x.1 (i, l) = 0 := by
  unfold wt; rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => (mem_Y.1 x.2).1 _]; simp

/-- each slot has a label that carries its whole weight -/
lemma exists_lab (x : Y n h) (i : Fin n) : ∃ l, ∀ l', x.1 (i, l') = if l' = l then wt x.1 i else 0 := by
  classical
  by_cases h0 : ∃ l, x.1 (i, l) ≠ 0
  · obtain ⟨l, hl⟩ := h0
    refine ⟨l, fun l' => ?_⟩
    split_ifs with h'
    · rw [h', wt_eq hl]
    · by_contra hne; exact h' ((mem_Y.1 x.2).2.1 i l' l hne hl)
  · push_neg at h0
    exact ⟨0, fun l' => by rw [h0, wt_zero.2 h0, ite_self]⟩

end Join

section Roots

variable {h : ℕ} [NeZero h]

/-- the root of unity `ω^l` -/
noncomputable def om (l : ZMod h) : ℂ := ZMod.stdAddChar l

lemma om_add (a b : ZMod h) : om (a + b) = om a * om b := AddChar.map_add_eq_mul _ _ _

lemma om_ne (l : ZMod h) : om l ≠ 0 := by unfold om; rw [ZMod.stdAddChar_apply]; exact Circle.coe_ne_zero _

lemma om_inj : Function.Injective (om (h := h)) := ZMod.injective_stdAddChar

lemma om_pow (l : ZMod h) : om l ^ h = 1 := by
  unfold om; rw [← AddChar.map_nsmul_eq_pow]; simp

lemma om_z {r k : ℕ} [NeZero r] [NeZero (r * k)] (a : ZMod r) : om (((a.val * k : ℕ)) : ZMod (r * k)) = z a := by
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hk : (k : ℂ) ≠ 0 := by
    have := NeZero.ne (r * k); intro h'; apply this; rw [show k = 0 by exact_mod_cast h', mul_zero]
  unfold om z
  conv_rhs => rw [← ZMod.natCast_zmod_val a]
  have e1 := ZMod.stdAddChar_coe (N := r * k) ((a.val * k : ℕ) : ℤ)
  have e2 := ZMod.stdAddChar_coe (N := r) ((a.val : ℕ) : ℤ)
  rw [Int.cast_natCast] at e1 e2
  rw [e1, e2]
  congr 1
  push_cast
  field_simp

lemma root_is_om {u : ℂ} (hu : u ^ h = 1) : ∃ l : ZMod h, u = om l := by
  have hp : IsPrimitiveRoot (om (1 : ZMod h)) h := by
    have := Complex.isPrimitiveRoot_exp h (NeZero.ne h)
    convert this using 1
    have := ZMod.stdAddChar_coe (N := h) 1
    unfold om
    rw [Int.cast_one] at this
    rw [this]; congr 1; simp
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one hu
  refine ⟨(i : ZMod h), ?_⟩
  rw [← hi]; unfold om
  rw [← AddChar.map_nsmul_eq_pow]; simp

/-- the coordinate of the hypersurface from the weights in one slot -/
noncomputable def cr (p : ZMod h → ℝ) : ℂ := ∑ l, ((p l ^ ((h : ℝ)⁻¹) : ℝ) : ℂ) * om l

lemma hinv_ne : ((h : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast NeZero.ne h)

lemma cr_single {p : ZMod h → ℝ} {l : ZMod h} {t : ℝ} (hp : ∀ l', p l' = if l' = l then t else 0) : cr p = ((t ^ ((h : ℝ)⁻¹) : ℝ) : ℂ) * om l := by
  unfold cr
  rw [Finset.sum_eq_single l]
  · rw [hp, if_pos rfl]
  · intro b _ hb; rw [hp, if_neg hb, Real.zero_rpow hinv_ne]; simp
  · simp

lemma cr_pow {t : ℝ} (ht : 0 ≤ t) (l : ZMod h) : (((t ^ ((h : ℝ)⁻¹) : ℝ) : ℂ) * om l) ^ h = (t : ℂ) := by
  rw [mul_pow, om_pow, mul_one, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow ht (NeZero.ne h)]

lemma cr_inj {p q : ZMod h → ℝ} {l l' : ZMod h} {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') (hp : ∀ a, p a = if a = l then t else 0)
    (hq : ∀ a, q a = if a = l' then t' else 0) (he : cr p = cr q) : p = q := by
  rw [cr_single hp, cr_single hq] at he
  have e1 : (t : ℂ) = t' := by rw [← cr_pow ht l, ← cr_pow ht' l', he]
  have e2 : t = t' := by exact_mod_cast e1
  subst e2
  funext a
  rw [hp, hq]
  by_cases h0 : t = 0
  · simp [h0]
  · have : ((t ^ ((h : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 := by
      have := (Real.rpow_pos_of_pos (lt_of_le_of_ne ht (Ne.symm h0)) ((h : ℝ)⁻¹)).ne'
      exact_mod_cast this
    have := om_inj (mul_left_cancel₀ this he)
    rw [this]

end Roots

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap unitInterval

section Def

variable {n h : ℕ} [NeZero h]

/-- `u = max(0, Re w)` -/
noncomputable def up (w : ℂ) : ℝ := max 0 w.re

/-- `b_i / w_i`: the number `(1-s) + s u/w` -/
noncomputable def kap (s : ℝ) (w : ℂ) : ℂ := (1 - s : ℝ) + s * ((up w : ℂ) / w)

/-- `B = ∑ b_i = (1-s) + s ∑ u_i` -/
noncomputable def BB (s : ℝ) (x : Fin n → ℂ) (h : ℕ) : ℝ := (1 - s) + s * ∑ i, up (x i ^ h)

/-- the deformation of the print: `z_i ↦ z_i (b_i/(B w_i))^(1/h)` -/
noncomputable def ph (s : ℝ) (x : Fin n → ℂ) (h : ℕ) (i : Fin n) : ℂ :=
  x i * (kap s (x i ^ h) ^ ((h : ℂ)⁻¹) * (((BB s x h) ^ (-(h : ℝ)⁻¹) : ℝ) : ℂ))

lemma up_nonneg (w : ℂ) : 0 ≤ up w := le_max_left _ _

lemma up_cont : Continuous up := continuous_const.max Complex.continuous_re

lemma q_re (w : ℂ) : 0 ≤ ((up w : ℂ) / w).re := by
  rw [Complex.div_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div, add_zero]
  have : 0 ≤ up w * w.re := by
    unfold up; rcases le_total 0 w.re with h | h
    · rw [max_eq_right h]; positivity
    · rw [max_eq_left h, zero_mul]
  exact div_nonneg this (Complex.normSq_nonneg _)

lemma q_norm (w : ℂ) : ‖(up w : ℂ) / w‖ ≤ 1 := by
  rw [norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (up_nonneg w)]
  exact max_le (norm_nonneg _) (Complex.re_le_norm w)

lemma kap_re {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (w : ℂ) : 0 ≤ (kap s w).re := by
  unfold kap
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
  have := q_re w
  have := mul_nonneg h0 this
  linarith

lemma kap_norm {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (w : ℂ) : ‖kap s w‖ ≤ 1 := by
  unfold kap
  calc _ ≤ ‖((1 - s : ℝ) : ℂ)‖ + ‖(s : ℂ) * ((up w : ℂ) / w)‖ := norm_add_le _ _
    _ ≤ (1 - s) + s * 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      gcongr
      exact q_norm w
    _ = 1 := by ring

lemma BB_ge {s : ℝ} (h0 : 0 ≤ s) {x : Fin n → ℂ} (hx : ∑ i, x i ^ h = 1) : 1 ≤ BB s x h := by
  have e : (1 : ℝ) = ∑ i, (x i ^ h).re := by rw [← Complex.re_sum, hx, Complex.one_re]
  have : (1 : ℝ) ≤ ∑ i, up (x i ^ h) := by
    rw [e]; exact Finset.sum_le_sum fun i _ => le_max_right _ _
  unfold BB; nlinarith

lemma w_kap (s : ℝ) (w : ℂ) : w * kap s w = (1 - s : ℝ) * w + s * (up w : ℂ) := by
  unfold kap
  by_cases hw : w = 0
  · simp [hw, up]
  · field_simp

/-- the new `h`th powers -/
lemma ph_pow {s : ℝ} (h0 : 0 ≤ s) {x : Fin n → ℂ} (hx : ∑ i, x i ^ h = 1) (i : Fin n) :
    ph s x h i ^ h = ((1 - s : ℝ) * x i ^ h + s * (up (x i ^ h) : ℂ)) / (BB s x h : ℂ) := by
  have hB := BB_ge h0 hx
  unfold ph
  rw [mul_pow, mul_pow, Complex.cpow_nat_inv_pow _ (NeZero.ne h), ← mul_assoc, w_kap, ← Complex.ofReal_pow, Real.rpow_neg (by linarith), inv_pow,
    Real.rpow_inv_natCast_pow (by linarith) (NeZero.ne h), Complex.ofReal_inv, div_eq_mul_inv]

/-- the new `h`th powers sum to one -/
lemma ph_mem {s : ℝ} (h0 : 0 ≤ s) {x : Fin n → ℂ} (hx : ∑ i, x i ^ h = 1) : ∑ i, ph s x h i ^ h = 1 := by
  have hB := BB_ge h0 hx
  have hne : (BB s x h : ℂ) ≠ 0 := by exact_mod_cast (by linarith : BB s x h ≠ 0)
  rw [Finset.sum_congr rfl fun i _ => ph_pow h0 hx i, ← Finset.sum_div, div_eq_one_iff_eq hne, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx]
  unfold BB; push_cast; ring

lemma ph_norm {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {x : Fin n → ℂ} (hx : ∑ i, x i ^ h = 1) (i : Fin n) : ‖ph s x h i‖ ≤ ‖x i‖ := by
  have hB := BB_ge h0 hx
  unfold ph
  rw [norm_mul, norm_mul]
  have e1 : ‖kap s (x i ^ h) ^ ((h : ℂ)⁻¹)‖ ≤ 1 := by
    have : ((h : ℂ)⁻¹) = (((h : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_cpow_real]
    exact Real.rpow_le_one (norm_nonneg _) (kap_norm h0 h1 _) (by positivity)
  have e2 : ‖(((BB s x h) ^ (-(h : ℝ)⁻¹) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hB (by simp)
  calc _ ≤ ‖x i‖ * (1 * 1) := by gcongr
    _ = ‖x i‖ := by ring

/-- the deformation is continuous, also at the points with `z_i = 0` -/
lemma ph_cont : Continuous fun p : I × Fer n h => fun i => ph p.1.1 p.2.1 h i := by
  refine continuous_pi fun i => ?_
  have cx : Continuous fun p : I × Fer n h => p.2.1 i := (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have cs : Continuous fun p : I × Fer n h => p.1.1 := continuous_subtype_val.comp continuous_fst
  rw [continuous_iff_continuousAt]
  intro p
  by_cases h0 : p.2.1 i = 0
  · have e0 : ph p.1.1 p.2.1 h i = 0 := by unfold ph; rw [h0, zero_mul]
    unfold ContinuousAt
    beta_reduce
    rw [e0]
    have t1 : Filter.Tendsto (fun p : I × Fer n h => ‖p.2.1 i‖) (nhds p) (nhds 0) := by
      have := cx.norm.continuousAt (x := p); unfold ContinuousAt at this; beta_reduce at this; rwa [h0, norm_zero] at this
    exact squeeze_zero_norm (fun q => ph_norm q.1.2.1 q.1.2.2 q.2.2 i) t1
  · unfold ph
    refine cx.continuousAt.mul (ContinuousAt.mul ?_ ?_)
    · have hw : p.2.1 i ^ h ≠ 0 := pow_ne_zero _ h0
      have c1 : ContinuousAt (fun p : I × Fer n h => kap p.1.1 (p.2.1 i ^ h)) p := by
        unfold kap
        refine ContinuousAt.add ?_ (ContinuousAt.mul ?_ (ContinuousAt.div ?_ (cx.pow h).continuousAt hw))
        · exact (Complex.continuous_ofReal.comp (continuous_const.sub cs)).continuousAt
        · exact (Complex.continuous_ofReal.comp cs).continuousAt
        · exact (Complex.continuous_ofReal.comp (up_cont.comp (cx.pow h))).continuousAt
      have c2 : ContinuousAt (fun x : ℂ => x ^ ((h : ℂ)⁻¹)) (kap p.1.1 (p.2.1 i ^ h)) := by
        refine Complex.continuousAt_cpow_const_of_re_pos (Or.inl (kap_re p.1.2.1 p.1.2.2 _)) ?_
        have : ((h : ℂ)⁻¹) = (((h : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]
        exact inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne h))
      exact ContinuousAt.comp (f := fun p : I × Fer n h => kap p.1.1 (p.2.1 i ^ h)) c2 c1
    · have cB : Continuous fun p : I × Fer n h => BB p.1.1 p.2.1 h := by
        unfold BB
        refine (continuous_const.sub cs).add (cs.mul (continuous_finsetSum _ fun j _ => up_cont.comp (Continuous.pow ?_ h)))
        exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)
      refine Complex.continuous_ofReal.continuousAt.comp (cB.continuousAt.rpow_const (Or.inl ?_))
      have := BB_ge p.1.2.1 p.2.2
      linarith

lemma ph_zero (x : Fer n h) (i : Fin n) : ph 0 x.1 h i = x.1 i := by simp [ph, kap, BB]

/-- the deformation fixes each point with all `z_i^h` real and nonnegative -/
lemma ph_fix {s : ℝ} (x : Fer n h) (hr : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ x.1 i ^ h = t) (i : Fin n) : ph s x.1 h i = x.1 i := by
  have hu : ∀ i, (up (x.1 i ^ h) : ℂ) = x.1 i ^ h := fun i => by
    obtain ⟨t, h0, ht⟩ := hr i
    rw [ht]; simp [up, h0]
  have hB : BB s x.1 h = 1 := by
    have : ((∑ i, up (x.1 i ^ h) : ℝ) : ℂ) = 1 := (Complex.ofReal_sum _ _).trans ((Finset.sum_congr rfl fun i _ => hu i).trans x.2)
    have : ∑ i, up (x.1 i ^ h) = 1 := by exact_mod_cast this
    unfold BB; rw [this]; ring
  unfold ph
  rw [hB, Real.one_rpow]
  by_cases h0 : x.1 i = 0
  · rw [h0, zero_mul]
  · have : kap s (x.1 i ^ h) = 1 := by
      unfold kap; rw [hu, div_self (pow_ne_zero _ h0)]; push_cast; ring
    rw [this]; simp

end Def

section Maps

variable {n h : ℕ} [NeZero h]

/-- the map `Y → F`: the weight `t` at the label `ω^l` gives the coordinate `t^(1/h) ω^l` -/
noncomputable def emb (x : Y n h) (i : Fin n) : ℂ := cr fun l => x.1 (i, l)

lemma emb_eq (x : Y n h) (i : Fin n) : emb x i ^ h = (wt x.1 i : ℂ) := by
  obtain ⟨l, hl⟩ := exists_lab x i
  unfold emb; rw [cr_single hl, cr_pow (wt_nonneg x i)]

lemma emb_mem (x : Y n h) : ∑ i, emb x i ^ h = 1 := by
  simp_rw [emb_eq]; rw [← Complex.ofReal_sum, wt_sum, Complex.ofReal_one]

lemma emb_slot {x y : Y n h} {i j : Fin n} {e : ZMod h → ZMod h} (he : Function.Bijective e) (heq : emb x i = cr fun l => y.1 (j, e l)) (l : ZMod h) :
    x.1 (i, l) = y.1 (j, e l) := by
  obtain ⟨a, ha⟩ := exists_lab x i
  obtain ⟨b, hb⟩ := exists_lab y j
  obtain ⟨b', rfl⟩ := he.2 b
  exact congrFun (cr_inj (q := fun l => y.1 (j, e l)) (l' := b') (wt_nonneg x i) (wt_nonneg y j) ha (fun a => by rw [hb]; simp [he.1.eq_iff]) heq) l

lemma emb_cont : Continuous fun x : Y n h => emb x := by
  refine continuous_pi fun i => continuous_finsetSum _ fun l _ => Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const
  exact ((continuous_apply (i, l)).comp continuous_subtype_val).rpow_const fun _ => Or.inr (by positivity)

/-- the map `Y → F` -/
noncomputable def fY : C(Y n h, Fer n h) := ⟨fun x => ⟨emb x, emb_mem x⟩, emb_cont.subtype_mk _⟩

lemma fY_inj : Function.Injective (fY (n := n) (h := h)) := by
  intro x y hxy
  refine Subtype.ext (funext fun v => ?_)
  exact emb_slot (e := id) Function.bijective_id (congrFun (congrArg Subtype.val hxy) v.1) v.2

lemma fY_range {x : Fer n h} (hr : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ x.1 i ^ h = t) : ∃ y, fY y = x := by
  classical
  choose t h0 ht using hr
  have hl : ∀ i, ∃ l : ZMod h, x.1 i = ((t i ^ ((h : ℝ)⁻¹) : ℝ) : ℂ) * om l := fun i => by
    by_cases hz : t i = 0
    · refine ⟨0, ?_⟩
      have : x.1 i ^ h = 0 := by rw [ht, hz]; simp
      rw [pow_eq_zero_iff (NeZero.ne h)] at this
      rw [this, hz, Real.zero_rpow hinv_ne]; simp
    · have hp : ((t i ^ ((h : ℝ)⁻¹) : ℝ) : ℂ) ≠ 0 := by
        have := (Real.rpow_pos_of_pos (lt_of_le_of_ne (h0 i) (Ne.symm hz)) ((h : ℝ)⁻¹)).ne'
        exact_mod_cast this
      obtain ⟨l, hl⟩ := root_is_om (h := h) (u := x.1 i / ((t i ^ ((h : ℝ)⁻¹) : ℝ) : ℂ)) (by
        rw [div_pow, ht, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (h0 i) (NeZero.ne h), div_self (by exact_mod_cast hz)])
      exact ⟨l, by rw [← hl, mul_div_cancel₀ _ hp]⟩
  choose l hl using hl
  have hsum : ∑ i, t i = 1 := by
    have : ((∑ i, t i : ℝ) : ℂ) = 1 := (Complex.ofReal_sum _ _).trans ((Finset.sum_congr rfl fun i _ => (ht i).symm).trans x.2)
    exact_mod_cast this
  let y : Y n h := ⟨fun v => if v.2 = l v.1 then t v.1 else 0, mem_Y.2 ⟨fun v => by split_ifs; exacts [h0 _, le_rfl], fun i a b ha hb => by
    dsimp only at ha hb
    rw [ite_ne_right_iff] at ha hb; rw [ha.1, hb.1], by rw [Fintype.sum_prod_type, ← hsum]; simp⟩⟩
  refine ⟨y, Subtype.ext (funext fun i => ?_)⟩
  change cr (fun a => y.1 (i, a)) = _
  rw [cr_single (l := l i) (t := t i) fun a => rfl, hl]

lemma fY_emb : Topology.IsEmbedding (fY (n := n) (h := h)) := by
  have := R_compact (JK_cx (n := n) (h := h))
  exact (fY.continuous.isClosedEmbedding fY_inj).isEmbedding

/-- the deformation as a map of the hypersurface -/
noncomputable def phF (p : I × Fer n h) : Fer n h := ⟨fun i => ph p.1.1 p.2.1 h i, ph_mem p.1.2.1 p.2.2⟩

lemma phF_cont : Continuous (phF (n := n) (h := h)) := ph_cont.subtype_mk _

lemma ph_one_range (x : Fer n h) : phF (1, x) ∈ Set.range (fY (n := n) (h := h)) := by
  refine fY_range fun i => ⟨up (x.1 i ^ h) / BB 1 x.1 h, div_nonneg (up_nonneg _) (by have := BB_ge zero_le_one x.2; linarith), ?_⟩
  change ph 1 x.1 h i ^ h = _
  rw [ph_pow zero_le_one x.2]; push_cast; ring

/-- the map `F → Y`: the end of the deformation, read in `Y` -/
noncomputable def fF : C(Fer n h, Y n h) :=
  ⟨fun x => fY_emb.toHomeomorph.symm ⟨phF (1, x), ph_one_range x⟩, fY_emb.toHomeomorph.symm.continuous.comp ((phF_cont.comp (by fun_prop)).subtype_mk _)⟩

lemma fY_fF (x : Fer n h) : fY (fF x) = phF (1, x) :=
  congrArg Subtype.val (fY_emb.toHomeomorph.apply_symm_apply ⟨phF (1, x), ph_one_range x⟩)

lemma fY_real (y : Y n h) (i : Fin n) : ∃ t : ℝ, 0 ≤ t ∧ (fY y).1 i ^ h = t := ⟨_, wt_nonneg y i, emb_eq y i⟩

lemma fF_fY (y : Y n h) : fF (fY y) = y := by
  apply fY_inj
  rw [fY_fF]
  exact Subtype.ext (funext fun i => ph_fix _ (fY_real y) i)

end Maps

section Equiv

variable {r n k : ℕ} [NeZero r] [NeZero (r * k)]

lemma mulVec_s (g : Mon r n) (v : Fin n → ℂ) (i : Fin n) : (toMat g *ᵥ v) (g.s i) = z (g.a i) * v i := by
  simp only [Matrix.mulVec, dotProduct, toMat]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [ite_eq_right (fun h => hb (g.s.injective h.symm)), zero_mul]
  · simp

lemma relF_iff {g : Mon r n} {h : ℕ} {x y : Fer n h} : relF g x y ↔ ∀ i, y.1 (g.s i) = z (g.a i) * x.1 i := by
  constructor
  · intro h i; rw [show y.1 = _ from h, mulVec_s]
  · intro h; refine funext fun j => ?_
    obtain ⟨i, rfl⟩ := g.s.surjective j
    rw [h, mulVec_s]

lemma z_pow (a : ZMod r) : (z a : ℂ) ^ (r * k) = 1 := by rw [← om_z (k := k), om_pow]

lemma cr_shift (p : ZMod (r * k) → ℝ) (c : ZMod (r * k)) : cr p = om c * cr fun l => p (l + c) := by
  unfold cr
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight c)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Equiv.coe_addRight, om_add]; ring

lemma emb_rel {g : Mon r n} {x y : Y n (r * k)} : relY g x y ↔ relF g (fY x) (fY y) := by
  rw [relF_iff]
  have key : ∀ i, (fY y).1 (g.s i) = z (g.a i) * cr fun l => y.1 (g.s i, l + (((g.a i).val * k : ℕ) : ZMod (r * k))) := fun i => by
    rw [← om_z (k := k)]; exact cr_shift _ _
  have hz : ∀ i, (z (g.a i) : ℂ) ≠ 0 := fun i => by rw [← om_z (k := k)]; exact om_ne _
  constructor
  · intro h i
    rw [key]; congr 2
    exact funext fun l => h (i, l)
  · intro h v
    have h1 := h v.1
    rw [key] at h1
    exact (emb_slot (e := fun l => l + (((g.a v.1).val * k : ℕ) : ZMod (r * k))) (Equiv.addRight _).bijective (mul_left_cancel₀ (hz _) h1).symm v.2).symm

lemma ph_rel {g : Mon r n} {x y : Fer n (r * k)} (h : relF g x y) (t : I) : relF g (phF (t, x)) (phF (t, y)) := by
  rw [relF_iff] at h ⊢
  have hw : ∀ i, y.1 (g.s i) ^ (r * k) = x.1 i ^ (r * k) := fun i => by rw [h, mul_pow, z_pow, one_mul]
  have hB : BB t.1 y.1 (r * k) = BB t.1 x.1 (r * k) := by
    unfold BB; congr 2
    rw [← Equiv.sum_comp g.s]
    exact Finset.sum_congr rfl fun i _ => by rw [hw]
  intro i
  change ph t.1 y.1 (r * k) (g.s i) = _ * ph t.1 x.1 (r * k) i
  unfold ph
  rw [hw, hB, h]; ring

/-- **Theorem 1.2, second equivalence** -/
theorem equivYF : WEquiv (Set.univ : Set (Mon r n)) (relY (k := k)) (relF (h := r * k)) := by
  have e1 : (fF (n := n) (h := r * k)).comp fY = ContinuousMap.id _ := ContinuousMap.ext fF_fY
  refine ⟨fY, fF, (ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast e1.symm rfl,
    { toFun := fun p => phF (σ p.1, p.2)
      continuous_toFun := phF_cont.comp (by fun_prop)
      map_zero_left := fun x => by rw [unitInterval.symm_zero]; exact (fY_fF x).symm
      map_one_left := fun x => by
        rw [unitInterval.symm_one]
        exact Subtype.ext (funext fun i => ph_zero x i) }, fun g _ x y h => emb_rel.1 h, fun g _ x y h => ?_, fun t g _ x y h => h, fun t g _ x y h => ph_rel h _⟩
  rw [emb_rel, fY_fF, fY_fF]
  exact ph_rel h _

end Equiv

end N3FERM

namespace N3FERM

open F1 HXP3T95HT Finset

open scoped ContinuousMap

section Shell

variable {V : Type} [LinearOrder V]

/-- `K` is a shellable complex with facets of `m` vertices and reduced Euler characteristic `(-1)^(m-1) N` -/
def Wd (m N : ℕ) (K : Finset (Finset V)) : Prop :=
  SHL.Shellable K ∧ dim K = (m : ℤ) - 1 ∧ LCTRE.rchi K = -((-1 : ℤ) ^ m) * N

lemma shell_dim {K : Finset (Finset V)} {N : ℕ} {F : ℕ → Finset V} (h : SHL.IsShelling K N F) {m : ℕ} (hd : dim K = (m : ℤ) - 1) :
    ∀ i < N, (F i).card = m := fun i hi => by have := h.2.2.1 i hi; rw [hd] at this; omega

lemma rchi_split {K : Finset (Finset V)} (v : V) (hK : IsComplex K) :
    LCTRE.rchi K = LCTRE.rchi (K.filter fun s => v ∉ s) - LCTRE.rchi (K.filter fun s => v ∉ s ∧ insert v s ∈ K) := by
  unfold LCTRE.rchi
  rw [← Finset.sum_filter_add_sum_filter_not K (fun s => v ∉ s), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_nbij' (fun s => s.erase v) (fun s => insert v s) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, not_not] at hs ⊢
    exact ⟨hK.2 s hs.1 _ (erase_subset _ _), notMem_erase _ _, by rw [insert_erase hs.2]; exact hs.1⟩
  · intro s hs
    simp only [Finset.mem_filter, not_not] at hs ⊢
    exact ⟨hs.2.2, mem_insert_self _ _⟩
  · intro s hs
    simp only [Finset.mem_filter, not_not] at hs
    exact insert_erase hs.2
  · intro s hs
    simp only [Finset.mem_filter] at hs
    exact erase_insert hs.2.1
  · intro s hs
    simp only [Finset.mem_filter, not_not] at hs
    have := card_erase_add_one hs.2
    rw [← this, pow_succ]; ring

/-- adding a vertex: deletion and link shellable give the complex shellable, and the numbers of spheres add -/
lemma Wd.dec {K : Finset (Finset V)} (hK : IsComplex K) (v : V) {m N N' : ℕ} (h1 : Wd (m + 1) N (K.filter fun s => v ∉ s))
    (h2 : Wd m N' (K.filter fun s => v ∉ s ∧ insert v s ∈ K)) : Wd (m + 1) (N + N') K := by
  obtain ⟨⟨a, F, hF⟩, d1, e1⟩ := h1
  obtain ⟨⟨b, G, hG⟩, d2, e2⟩ := h2
  have cF := shell_dim hF d1
  have cG := shell_dim hG d2
  have mF : ∀ i < a, v ∉ F i ∧ F i ∈ K := fun i hi => by
    have := (hF.2.1 (F i)).2 ⟨i, hi, subset_rfl⟩; simp only [Finset.mem_filter] at this; exact this.symm
  have mG : ∀ i < b, v ∉ G i ∧ insert v (G i) ∈ K := fun i hi => by
    have := (hG.2.1 (G i)).2 ⟨i, hi, subset_rfl⟩; simp only [Finset.mem_filter] at this; exact this.2
  have GF : ∀ i < b, ∃ j < a, G i ⊆ F j := fun i hi => (hF.2.1 _).1 (by
    simp only [Finset.mem_filter]; exact ⟨hK.2 _ (mG i hi).2 _ (subset_insert _ _), (mG i hi).1⟩)
  let C : ℕ → Finset V := fun i => if i < a then F i else insert v (G (i - a))
  have C1 : ∀ i, i < a → C i = F i := fun i hi => by simp [C, hi]
  have C2 : ∀ i, C (a + i) = insert v (G i) := fun i => by simp [C]
  have hC : ∀ S, S ∈ K ↔ ∃ i < a + b, S ⊆ C i := fun S => by
    constructor
    · intro hS
      by_cases hv : v ∈ S
      · obtain ⟨i, hi, hs⟩ := (hG.2.1 (S.erase v)).1 (by
          simp only [Finset.mem_filter]
          exact ⟨hK.2 S hS _ (erase_subset _ _), notMem_erase _ _, by rw [insert_erase hv]; exact hS⟩)
        exact ⟨a + i, by omega, by rw [C2, ← insert_erase hv]; exact insert_subset_insert v hs⟩
      · obtain ⟨i, hi, hs⟩ := (hF.2.1 S).1 (by simp only [Finset.mem_filter]; exact ⟨hS, hv⟩)
        exact ⟨i, by omega, by rw [C1 i hi]; exact hs⟩
    · rintro ⟨i, hi, hs⟩
      by_cases h : i < a
      · rw [C1 i h] at hs; exact hK.2 _ (mF i h).2 _ hs
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        rw [C2] at hs; exact hK.2 _ (mG j (by omega)).2 _ hs
  have cC : ∀ i < a + b, (C i).card = m + 1 := fun i hi => by
    by_cases h : i < a
    · rw [C1 i h, cF i h]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [C2, card_insert_of_notMem (mG j (by omega)).1, cG j (by omega)]
  have hd : dim K = ((m + 1 : ℕ) : ℤ) - 1 := by
    have : K.sup Finset.card = m + 1 := le_antisymm (Finset.sup_le fun s hs => by
      obtain ⟨i, hi, h⟩ := (hC s).1 hs; exact (card_le_card h).trans (cC i hi).le)
      (by rw [← cC 0 (by have := hF.1; omega)]; exact Finset.le_sup (f := Finset.card) ((hC _).2 ⟨0, by have := hF.1; omega, subset_rfl⟩))
    unfold dim; rw [this]
  refine ⟨⟨a + b, C, by have := hF.1; omega, hC, fun i hi => by rw [cC i hi, hd]; ring, fun i j hij hj => ?_⟩, hd, ?_⟩
  · by_cases h : j < a
    · rw [C1 i (by omega), C1 j h]
      obtain ⟨h1, k, hk, h2⟩ := hF.2.2.2 i j hij h
      exact ⟨h1, k, hk, by rw [C1 k (by omega)]; exact h2⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      have hj' : j < b := by omega
      rw [C2]
      by_cases h' : i < a
      · rw [C1 i h']
        obtain ⟨k, hk, hs⟩ := GF j hj'
        refine ⟨fun he => (mF i h').1 (he ▸ mem_insert_self _ _), k, by omega, ?_, v, mem_insert_self _ _, ?_⟩
        · rw [C1 k hk]
          intro w hw
          rw [mem_inter, mem_insert] at hw
          rcases hw.2 with rfl | h
          · exact absurd hw.1 (mF i h').1
          · exact hs h
        · rw [C1 k hk, erase_insert (mG j hj').1, inter_insert_of_notMem (mF k hk).1]
          exact inter_eq_right.2 hs
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h')
        rw [C2]
        obtain ⟨h1, k, hk, h2, x, hx, h3⟩ := hG.2.2.2 i j (by omega) hj'
        refine ⟨fun he => h1 ?_, a + k, by omega, ?_, x, mem_insert_of_mem hx, ?_⟩
        · rw [← erase_insert (mG i (by omega)).1, he, erase_insert (mG j hj').1]
        · rw [C2, ← insert_inter_distrib]; exact insert_subset_insert v h2
        · rw [C2, ← insert_inter_distrib, h3, erase_insert_of_ne]
          rintro rfl; exact (mG j hj').1 hx
  · rw [rchi_split v hK, e1, e2, pow_succ]; push_cast; ring

/-- a cone over a shellable complex is shellable, with no sphere -/
lemma Wd.cone {K : Finset (Finset V)} (hK : IsComplex K) (v : V) {m N : ℕ} (hv : ∀ s ∈ K, insert v s ∈ K)
    (h2 : Wd m N (K.filter fun s => v ∉ s ∧ insert v s ∈ K)) : Wd (m + 1) 0 K := by
  obtain ⟨⟨b, G, hG⟩, d2, e2⟩ := h2
  have cG := shell_dim hG d2
  have mG : ∀ i < b, v ∉ G i ∧ insert v (G i) ∈ K := fun i hi => by
    have := (hG.2.1 (G i)).2 ⟨i, hi, subset_rfl⟩; simp only [Finset.mem_filter] at this; exact this.2
  have hC : ∀ S, S ∈ K ↔ ∃ i < b, S ⊆ insert v (G i) := fun S => by
    constructor
    · intro hS
      obtain ⟨i, hi, hs⟩ := (hG.2.1 (S.erase v)).1 (by
          simp only [Finset.mem_filter]
          have := hK.2 S hS _ (erase_subset v S)
          exact ⟨this, notMem_erase _ _, hv _ this⟩)
      exact ⟨i, hi, subset_insert_iff.2 hs⟩
    · rintro ⟨i, hi, hs⟩
      exact hK.2 _ (mG i hi).2 _ hs
  have cC : ∀ i < b, (insert v (G i)).card = m + 1 := fun i hi => by rw [card_insert_of_notMem (mG i hi).1, cG i hi]
  have hd : dim K = ((m + 1 : ℕ) : ℤ) - 1 := by
    have : K.sup Finset.card = m + 1 := le_antisymm (Finset.sup_le fun s hs => by
      obtain ⟨i, hi, h⟩ := (hC s).1 hs; exact (card_le_card h).trans (cC i hi).le)
      (by rw [← cC 0 hG.1]; exact Finset.le_sup (f := Finset.card) ((hC _).2 ⟨0, hG.1, subset_rfl⟩))
    unfold dim; rw [this]
  refine ⟨⟨b, fun i => insert v (G i), hG.1, hC, fun i hi => by rw [cC i hi, hd]; ring, fun i j hij hj' => ?_⟩, hd, ?_⟩
  · obtain ⟨h1, k, hk, h2, x, hx, h3⟩ := hG.2.2.2 i j (by omega) hj'
    refine ⟨fun he => h1 ?_, k, by omega, ?_, x, mem_insert_of_mem hx, ?_⟩
    · replace he : insert v (G i) = insert v (G j) := he
      rw [← erase_insert (mG i (by omega)).1, he, erase_insert (mG j hj').1]
    · rw [← insert_inter_distrib]; exact insert_subset_insert v h2
    · rw [← insert_inter_distrib, h3, erase_insert_of_ne]
      rintro rfl; exact (mG j hj').1 hx
  · have : (K.filter fun s => v ∉ s ∧ insert v s ∈ K) = K.filter fun s => v ∉ s :=
      Finset.filter_congr fun s hs => ⟨fun h => h.1, fun h => ⟨h, hv s hs⟩⟩
    rw [rchi_split v hK, this]; simp

lemma Wd.base {K : Finset (Finset V)} (h : ∀ s, s ∈ K ↔ s = ∅) : Wd 0 1 K := by
  have : K = {∅} := by ext s; rw [h, mem_singleton]
  subst this
  refine ⟨⟨1, fun _ => ∅, one_pos, fun S => ?_, fun i _ => by simp [dim], fun i j h1 h2 => by omega⟩, by simp [dim], by simp [LCTRE.rchi]⟩
  simp

/-- the homotopy type -/
lemma Wd.wedge {K : Finset (Finset V)} (hK : IsComplex K) {m N : ℕ} (h : Wd m N K) (hm : 1 ≤ m) : Nonempty (R K ≃ₕ P3T95H.SphereWedge ((m : ℤ) - 1) N) := by
  obtain ⟨⟨t, C, hS⟩, hd, he⟩ := h
  obtain ⟨hinj, hcard, hgen, hshel⟩ := HXLTJAux.tre_hyps _ t C hS
  have hT := LCTRE.unitProof_TRE V t (fun k : Fin t => C k) K (dim K) hS.1 hinj hcard hgen hshel
  have hN : LCTRE.Nsph (fun k : Fin t => C k) = N := by
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    rw [he, hd, show (((q + 1 : ℕ) : ℤ) - 1) = (q : ℤ) by push_cast; ring, zpow_natCast, pow_succ] at hT
    push_cast at hT
    have h2 : ((-1 : ℤ)) ^ q * (-1) ^ q = 1 := by rw [← mul_pow]; simp
    have h3 : (N : ℤ) = LCTRE.Nsph (fun k : Fin t => C k) := by
      have := congrArg (fun x => (-1 : ℤ) ^ q * x) hT
      linear_combination this + ((LCTRE.Nsph (fun k : Fin t => C k) : ℤ) - N) * h2
    exact_mod_cast h3.symm
  obtain ⟨e⟩ := HXP3T95HW.wedge_from_shelling K t C hS (by rw [hd]; omega)
  rw [hN, hd] at e
  exact ⟨(realHomeo hK).symm.toHomotopyEquiv.trans e⟩

/-- the join of skeleta: at most `b j` vertices from the set `A j` -/
lemma SK {J : Type} [Fintype J] [DecidableEq J] : ∀ (M : ℕ) (A : J → Finset V) (b : J → ℕ) (K : Finset (Finset V)), ∑ j, (A j).card = M →
    (∀ i j, i ≠ j → Disjoint (A i) (A j)) → (∀ j, b j ≤ (A j).card) →
    (∀ s, s ∈ K ↔ (∀ v ∈ s, ∃ j, v ∈ A j) ∧ ∀ j, (s ∩ A j).card ≤ b j) → Wd (∑ j, b j) (∏ j, ((A j).card - 1).choose (b j)) K := by
  intro M
  induction M with
  | zero =>
    intro A b K hM hd hb hK
    have h0 : ∀ j, (A j).card = 0 := by simpa using hM
    have hb0 : ∀ j, b j = 0 := fun j => by have := hb j; rw [h0] at this; omega
    simp only [hb0, Nat.choose_zero_right, Finset.prod_const_one, Finset.sum_const_zero]
    refine Wd.base fun s => ?_
    rw [hK]
    constructor
    · rintro ⟨h1, -⟩
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨j, hj⟩ := h1 v hv
      rw [Finset.card_eq_zero.1 (h0 j)] at hj; simp at hj
    · rintro rfl; simp
  | succ M ih =>
    intro A b K hM hd hb hK
    have hcx : IsComplex K := ⟨(hK _).2 (by simp), fun s hs t hts => (hK _).2 ⟨fun v hv => ((hK s).1 hs).1 v (hts hv), fun j =>
      (card_le_card (inter_subset_inter_right hts)).trans (((hK s).1 hs).2 j)⟩⟩
    by_cases hb0 : ∀ j, b j = 0
    · simp only [hb0, Nat.choose_zero_right, Finset.prod_const_one, Finset.sum_const_zero]
      refine Wd.base fun s => ?_
      rw [hK]
      constructor
      · rintro ⟨h1, h2⟩
        refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
        obtain ⟨j, hj⟩ := h1 v hv
        have := h2 j
        rw [hb0, Nat.le_zero, card_eq_zero] at this
        have h3 : v ∈ s ∩ A j := mem_inter.2 ⟨hv, hj⟩
        rw [this] at h3; simp at h3
      · rintro rfl; simp
    push Not at hb0
    obtain ⟨j, hj⟩ := hb0
    have hAj := hb j
    obtain ⟨v, hv⟩ := card_pos.1 (show 0 < (A j).card by omega)
    have hvi : ∀ i, i ≠ j → v ∉ A i := fun i hi h => (Finset.disjoint_left.1 (hd i j hi)) h hv
    let A' := Function.update A j ((A j).erase v)
    let b' := Function.update b j (b j - 1)
    have hA'j : A' j = (A j).erase v := Function.update_self ..
    have hA'i : ∀ i, i ≠ j → A' i = A i := fun i hi => Function.update_of_ne hi ..
    have hb'j : b' j = b j - 1 := Function.update_self ..
    have hb'i : ∀ i, i ≠ j → b' i = b i := fun i hi => Function.update_of_ne hi ..
    have cA'j : (A' j).card = (A j).card - 1 := by rw [hA'j, card_erase_of_mem hv]
    have sA' : ∑ i, (A' i).card = M := by
      rw [← Finset.add_sum_erase _ _ (mem_univ j)] at hM ⊢
      rw [cA'j, Finset.sum_congr rfl fun i hi => by rw [hA'i i (ne_of_mem_erase hi)]]
      omega
    have sb' : ∑ i, b' i + 1 = ∑ i, b i := by
      rw [← Finset.add_sum_erase _ b (mem_univ j), ← Finset.add_sum_erase _ b' (mem_univ j), hb'j, Finset.sum_congr rfl fun i hi => hb'i i (ne_of_mem_erase hi)]
      change _ + ∑ x ∈ univ.erase j, b x + 1 = _ + ∑ x ∈ univ.erase j, b x
      omega
    have dA' : ∀ i i', i ≠ i' → Disjoint (A' i) (A' i') := fun i i' hii => by
      have sub : ∀ i, A' i ⊆ A i := fun i => by
        by_cases h : i = j
        · subst h; rw [hA'j]; exact erase_subset _ _
        · rw [hA'i i h]
      exact Finset.disjoint_of_subset_left (sub i) (Finset.disjoint_of_subset_right (sub i') (hd i i' hii))
    have int' : ∀ s : Finset V, v ∉ s → ∀ i, s ∩ A' i = s ∩ A i := fun s hs i => by
      by_cases h : i = j
      · subst h; rw [hA'j]
        ext w; simp only [mem_inter, mem_erase]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun e => hs (e ▸ h.1), h.2⟩⟩
      · rw [hA'i i h]
    have mem' : ∀ s : Finset V, v ∉ s → ((∀ w ∈ s, ∃ i, w ∈ A' i) ↔ ∀ w ∈ s, ∃ i, w ∈ A i) := fun s hs => by
      refine forall₂_congr fun w hw => exists_congr fun i => ?_
      have := congrArg (w ∈ ·) (int' s hs i)
      simpa [hw] using this
    have L := ih A' b' (K.filter fun s => v ∉ s ∧ insert v s ∈ K) sA' dA' (fun i => by
      by_cases h : i = j
      · subst h; rw [hb'j, cA'j]; omega
      · rw [hA'i i h, hb'i i h]; exact hb i) (fun s => by
      rw [mem_filter]
      constructor
      · rintro ⟨-, h1, h2⟩
        rw [mem' s h1]
        refine ⟨fun w hw => ((hK _).1 h2).1 w (mem_insert_of_mem hw), fun i => ?_⟩
        rw [int' s h1]
        have := ((hK _).1 h2).2 i
        by_cases h : i = j
        · subst h
          rw [insert_inter_of_mem hv, card_insert_of_notMem (by simp [h1])] at this
          rw [hb'j]; omega
        · rw [insert_inter_of_notMem (hvi i h)] at this
          rwa [hb'i i h]
      · rintro ⟨h1, h2⟩
        have hvs : v ∉ s := fun hvs => by
          obtain ⟨i, hi⟩ := h1 v hvs
          by_cases h : i = j
          · subst h; rw [hA'j] at hi; simp at hi
          · rw [hA'i i h] at hi; exact hvi i h hi
        have h3 : insert v s ∈ K := (hK _).2 ⟨fun w hw => by
          rw [mem_insert] at hw
          rcases hw with rfl | hw
          · exact ⟨j, hv⟩
          · exact (mem' s hvs).1 h1 w hw, fun i => by
          have := h2 i
          rw [int' s hvs] at this
          by_cases h : i = j
          · subst h
            rw [insert_inter_of_mem hv, card_insert_of_notMem (by simp [hvs])]
            rw [hb'j] at this; omega
          · rw [insert_inter_of_notMem (hvi i h)]
            rwa [hb'i i h] at this⟩
        exact ⟨hcx.2 _ h3 _ (subset_insert _ _), hvs, h3⟩)
    have pL : ∏ i, ((A' i).card - 1).choose (b' i) = ((A j).card - 2).choose (b j - 1) * ∏ i ∈ univ.erase j, ((A i).card - 1).choose (b i) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ j), cA'j, hb'j, Finset.prod_congr rfl fun i hi => by rw [hA'i i (ne_of_mem_erase hi), hb'i i (ne_of_mem_erase hi)]]
      rfl
    rw [← sb', ← Finset.mul_prod_erase _ _ (mem_univ j)]
    rcases Nat.eq_or_lt_of_le hAj with he | hlt
    · rw [he, Nat.choose_eq_zero_of_lt (by omega), zero_mul]
      refine Wd.cone hcx v (fun s hs => (hK _).2 ⟨fun w hw => ?_, fun i => ?_⟩) L
      · rw [mem_insert] at hw
        rcases hw with rfl | hw
        · exact ⟨j, hv⟩
        · exact ((hK s).1 hs).1 w hw
      · by_cases h : i = j
        · subst h; rw [he]; exact card_le_card inter_subset_right
        · rw [insert_inter_of_notMem (hvi i h)]; exact ((hK s).1 hs).2 i
    · have D := ih A' b (K.filter fun s => v ∉ s) sA' dA' (fun i => by
        by_cases h : i = j
        · subst h; rw [cA'j]; omega
        · rw [hA'i i h]; exact hb i) (fun s => by
        rw [mem_filter, hK]
        constructor
        · rintro ⟨h1, h2⟩
          rw [mem' s h2]
          exact ⟨h1.1, fun i => by rw [int' s h2]; exact h1.2 i⟩
        · rintro ⟨h1, h2⟩
          have hvs : v ∉ s := fun hvs => by
            obtain ⟨i, hi⟩ := h1 v hvs
            by_cases h : i = j
            · subst h; rw [hA'j] at hi; simp at hi
            · rw [hA'i i h] at hi; exact hvi i h hi
          exact ⟨⟨(mem' s hvs).1 h1, fun i => by rw [← int' s hvs]; exact h2 i⟩, hvs⟩)
      have pD : ∏ i, ((A' i).card - 1).choose (b i) = ((A j).card - 2).choose (b j) * ∏ i ∈ univ.erase j, ((A i).card - 1).choose (b i) := by
        rw [← Finset.mul_prod_erase _ _ (mem_univ j), cA'j, Finset.prod_congr rfl fun i hi => by rw [hA'i i (ne_of_mem_erase hi)]]
        rfl
      rw [← sb'] at D
      have := Wd.dec hcx v D L
      rw [pD, pL, ← add_mul] at this
      obtain ⟨q, hq⟩ : ∃ q, (A j).card = q + 2 := ⟨(A j).card - 2, by omega⟩
      obtain ⟨u, hu⟩ : ∃ u, b j = u + 1 := ⟨b j - 1, by omega⟩
      rw [hq, hu] at this ⊢
      rwa [show q + 2 - 1 = q + 1 by omega, Nat.choose_succ_succ', add_comm (q.choose u)]

/-- the same with extra vertices `e ∈ E`: each `e` is a cone vertex over the boundary of the simplex `σ e` of the colour `j0` -/
lemma SKE {J : Type} [Fintype J] [DecidableEq J] (A : J → Finset V) (b : J → ℕ) (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (hb : ∀ j, b j ≤ (A j).card)
    (j0 : J) (h0 : 1 ≤ b j0) (σ : V → Finset V) (E : Finset V) : ∀ (K : Finset (Finset V)), (∀ e ∈ E, σ e ⊆ A j0 ∧ (σ e).card = b j0 ∧ ∀ j, e ∉ A j) →
    (∀ s, s ∈ K ↔ (∀ v ∈ s, v ∈ E ∨ ∃ j, v ∈ A j) ∧ (∀ j, (s ∩ A j).card ≤ b j) ∧ (s ∩ E).card ≤ 1 ∧ ∀ e ∈ s, e ∈ E → s ∩ A j0 ⊆ σ e ∧ s ∩ A j0 ≠ σ e) →
    IsComplex K ∧ Wd (∑ j, b j) (∏ j, ((A j).card - 1).choose (b j) + E.card * ∏ j ∈ univ.erase j0, ((A j).card - 1).choose (b j)) K := by
  induction E using Finset.induction with
  | empty =>
    intro K hE hK
    have hK' : ∀ s, s ∈ K ↔ (∀ v ∈ s, ∃ j, v ∈ A j) ∧ ∀ j, (s ∩ A j).card ≤ b j := fun s => by rw [hK]; simp
    refine ⟨⟨(hK' _).2 (by simp), fun s hs t hts => (hK' _).2 ⟨fun v hv => ((hK' s).1 hs).1 v (hts hv), fun j =>
      (card_le_card (inter_subset_inter_right hts)).trans (((hK' s).1 hs).2 j)⟩⟩, ?_⟩
    rw [card_empty, zero_mul, add_zero]
    exact SK _ A b K rfl hd hb hK'
  | insert e E he ih =>
    intro K hE hK
    have hcx : IsComplex K := by
      refine ⟨(hK _).2 (by simp), fun s hs t hts => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := (hK s).1 hs
      refine (hK _).2 ⟨fun v hv => h1 v (hts hv), fun j => (card_le_card (inter_subset_inter_right hts)).trans (h2 j), (card_le_card (inter_subset_inter_right hts)).trans h3, fun x hx hxE => ?_⟩
      obtain ⟨h5, h6⟩ := h4 x (hts hx) hxE
      have h7 : t ∩ A j0 ⊆ s ∩ A j0 := inter_subset_inter_right hts
      exact ⟨h7.trans h5, fun h8 => h6 (Subset.antisymm h5 (h8 ▸ h7))⟩
    refine ⟨hcx, ?_⟩
    obtain ⟨hσ, cσ, heA⟩ := hE e (mem_insert_self _ _)
    obtain ⟨-, D⟩ := ih (K.filter fun s => e ∉ s) (fun x hx => hE x (mem_insert_of_mem hx)) (fun s => by
      rw [mem_filter, hK]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨fun v hv => ?_, h2, (card_le_card (inter_subset_inter_left (subset_insert _ _))).trans h3, fun x hx hxE => h4 x hx (mem_insert_of_mem hxE)⟩
        rcases h1 v hv with h | h
        · rw [mem_insert] at h
          rcases h with rfl | h
          · exact absurd hv h5
          · exact Or.inl h
        · exact Or.inr h
      · rintro ⟨h1, h2, h3, h4⟩
        have h5 : e ∉ s := fun h => by
          rcases h1 e h with h | ⟨j, h⟩
          · exact he h
          · exact heA j h
        refine ⟨⟨fun v hv => (h1 v hv).imp_left mem_insert_of_mem, h2, ?_, fun x hx hxE => h4 x hx ?_⟩, h5⟩
        · rwa [inter_insert_of_notMem h5]
        · rw [mem_insert] at hxE
          rcases hxE with rfl | h
          · exact absurd hx h5
          · exact h)
    let A' := Function.update A j0 (σ e)
    let b' := Function.update b j0 (b j0 - 1)
    have hA'j : A' j0 = σ e := Function.update_self ..
    have hA'i : ∀ i, i ≠ j0 → A' i = A i := fun i hi => Function.update_of_ne hi ..
    have hb'j : b' j0 = b j0 - 1 := Function.update_self ..
    have hb'i : ∀ i, i ≠ j0 → b' i = b i := fun i hi => Function.update_of_ne hi ..
    have sub : ∀ i, A' i ⊆ A i := fun i => by
      by_cases h : i = j0
      · subst h; rw [hA'j]; exact hσ
      · rw [hA'i i h]
    have sb' : ∑ i, b' i + 1 = ∑ i, b i := by
      rw [← Finset.add_sum_erase _ b (mem_univ j0), ← Finset.add_sum_erase _ b' (mem_univ j0), hb'j, Finset.sum_congr rfl fun i hi => hb'i i (ne_of_mem_erase hi)]
      change _ + ∑ x ∈ univ.erase j0, b x + 1 = _ + ∑ x ∈ univ.erase j0, b x
      omega
    have L := SK _ A' b' (K.filter fun s => e ∉ s ∧ insert e s ∈ K) rfl (fun i i' hii =>
        Finset.disjoint_of_subset_left (sub i) (Finset.disjoint_of_subset_right (sub i') (hd i i' hii))) (fun i => by
      by_cases h : i = j0
      · subst h; rw [hb'j, hA'j, cσ]; omega
      · rw [hA'i i h, hb'i i h]; exact hb i) (fun s => by
      rw [mem_filter]
      constructor
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨k1, k2, k3, k4⟩ := (hK _).1 h2
        obtain ⟨k5, k6⟩ := k4 e (mem_insert_self _ _) (mem_insert_self _ _)
        rw [insert_inter_of_notMem (heA j0)] at k5 k6
        have h5 : s ∩ insert e E = ∅ := by
          rw [insert_inter_of_mem (mem_insert_self _ _), card_insert_of_notMem (by simp [h1])] at k3
          exact card_eq_zero.1 (by omega)
        have h6 : ∀ i, s ∩ A' i = s ∩ A i := fun i => by
          by_cases h : i = j0
          · subst h; rw [hA'j]
            exact Subset.antisymm (inter_subset_inter_left hσ) (fun w hw => mem_inter.2 ⟨(mem_inter.1 hw).1, k5 hw⟩)
          · rw [hA'i i h]
        refine ⟨fun w hw => ?_, fun i => ?_⟩
        · rcases k1 w (mem_insert_of_mem hw) with h | ⟨i, h⟩
          · have h7 : w ∈ s ∩ insert e E := mem_inter.2 ⟨hw, h⟩
            rw [h5] at h7; simp at h7
          · have h7 : w ∈ s ∩ A i := mem_inter.2 ⟨hw, h⟩
            rw [← h6] at h7
            exact ⟨i, (mem_inter.1 h7).2⟩
        · rw [h6]
          by_cases h : i = j0
          · subst h
            have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨k5, k6⟩)
            rw [cσ] at this
            rw [hb'j]; omega
          · have := k2 i
            rw [insert_inter_of_notMem (heA i)] at this
            rwa [hb'i i h]
      · rintro ⟨h1, h2⟩
        have hes : e ∉ s := fun h => by
          obtain ⟨i, hi⟩ := h1 e h
          exact heA i (sub i hi)
        have h5 : s ∩ insert e E = ∅ := by
          refine eq_empty_of_forall_notMem fun w hw => ?_
          rw [mem_inter] at hw
          obtain ⟨i, hi⟩ := h1 w hw.1
          exact (hE w hw.2).2.2 i (sub i hi)
        have h6 : s ∩ A j0 ⊆ σ e := fun w hw => by
          rw [mem_inter] at hw
          obtain ⟨i, hi⟩ := h1 w hw.1
          by_cases h : i = j0
          · subst h; rwa [hA'j] at hi
          · exact absurd hw.2 (Finset.disjoint_left.1 (hd i j0 h) (sub i hi))
        have h7 : s ∩ A j0 = s ∩ A' j0 := by
          rw [hA'j]; exact Subset.antisymm (fun w hw => mem_inter.2 ⟨(mem_inter.1 hw).1, h6 hw⟩) (inter_subset_inter_left hσ)
        have h8 := h2 j0
        rw [← h7, hb'j] at h8
        have h3 : insert e s ∈ K := by
          refine (hK _).2 ⟨fun w hw => ?_, fun i => ?_, ?_, fun x hx hxE => ?_⟩
          · rw [mem_insert] at hw
            rcases hw with rfl | hw
            · exact Or.inl (mem_insert_self _ _)
            · obtain ⟨i, hi⟩ := h1 w hw; exact Or.inr ⟨i, sub i hi⟩
          · rw [insert_inter_of_notMem (heA i)]
            by_cases h : i = j0
            · subst h; omega
            · have := h2 i; rwa [hA'i i h, hb'i i h] at this
          · rw [insert_inter_of_mem (mem_insert_self _ _), h5]; simp
          · rw [mem_insert] at hx
            rcases hx with rfl | hx
            · rw [insert_inter_of_notMem (heA j0)]
              exact ⟨h6, fun h => by rw [h, cσ] at h8; omega⟩
            · have h9 : x ∈ s ∩ insert e E := mem_inter.2 ⟨hx, hxE⟩
              rw [h5] at h9; simp at h9
        exact ⟨hcx.2 _ h3 _ (subset_insert _ _), hes, h3⟩)
    have pL : ∏ i, ((A' i).card - 1).choose (b' i) = ∏ i ∈ univ.erase j0, ((A i).card - 1).choose (b i) := by
      rw [← Finset.mul_prod_erase _ _ (mem_univ j0), hA'j, cσ, hb'j, Nat.choose_self, one_mul, Finset.prod_congr rfl fun i hi => by
        rw [hA'i i (ne_of_mem_erase hi), hb'i i (ne_of_mem_erase hi)]]
    rw [← sb'] at D ⊢
    have := Wd.dec hcx e D L
    rw [pL] at this
    rwa [card_insert_of_notMem he, add_mul, one_mul, ← add_assoc]

end Shell

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap

/-- the orbit relation of the pointwise stabilizer `P_A` of `A = Fix H` in `W = G(r,p,n)` -/
def orb {r n k : ℕ} [NeZero r] [NeZero (r * k)] (p : ℕ) (A : Submodule ℂ (Fin n → ℂ)) (x y : Y n (r * k)) : Prop := ∃ g ∈ Gp r p n, A ≤ X g ∧ relY g x y

section Vert

variable {r n k d : ℕ} [NeZero r] [NeZero (r * k)] [NeZero k]

/-- the vertices of the quotient model: (block, label) for the free blocks, classes of labels for the zero block -/
abbrev VV (d r k : ℕ) : Type := (Fin d × ZMod (r * k)) ⊕ ZMod k

/-- the block of a vertex -/
def col : VV d r k → Option (Fin d) := Sum.elim (fun v => some v.1) fun _ => none

variable (β : Fin n → Option (Fin d)) (ph : Fin n → ZMod r)

end Vert

section Orbit

variable {r n k d p : ℕ} [NeZero r] [NeZero (r * k)] [NeZero k]

lemma z_add (a b : ZMod r) : (z (a + b) : ℂ) = z a * z b := AddChar.map_add_eq_mul _ _ _

variable {β : Fin n → Option (Fin d)} {ph : Fin n → ZMod r} {A : Submodule ℂ (Fin n → ℂ)}

end Orbit

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap unitInterval

section Hom

variable {r n k d p : ℕ} [NeZero r] [NeZero (r * k)] [NeZero k]

variable (β : Fin n → Option (Fin d)) (ph : Fin n → ZMod r)

/-- the point with the label `f i` and the weight `w i` in the slot `i` -/
def pt (f : Fin n → ZMod (r * k)) (w : Fin n → ℝ) : Fin n × ZMod (r * k) → ℝ := fun v => if v.2 = f v.1 then w v.1 else 0

variable {β ph} {A : Submodule ℂ (Fin n → ℂ)}

end Hom

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap unitInterval

section Min

variable {n d : ℕ} (β : Fin n → Option (Fin d))

/-- the slots of the zero block -/
def zs : Finset (Fin n) := Finset.univ.filter fun i => β i = none

variable {β}

end Min

section Model

variable {r n k d p : ℕ} [NeZero r] [NeZero (r * k)] [NeZero k] [NeZero p]

/-- the vertices of the model complex: those of the blocks, and a cone vertex for each sheet `c ≠ 0` and each set of `z` classes -/
abbrev VT (d r k p : ℕ) : Type := VV d r k ⊕ (ZMod p × Finset (ZMod k))

variable (hp : p ∣ r) (β : Fin n → Option (Fin d)) (ph : Fin n → ZMod r)

open Classical in
/-- the model complex -/
noncomputable def MK : Finset (Finset (VT d r k p)) := Finset.univ.filter fun s =>
  (∀ c, (Finset.univ.filter fun v : VV d r k => Sum.inl v ∈ s ∧ col v = c).card ≤ (Finset.univ.filter fun i => β i = c).card) ∧
  (∀ e e', Sum.inr e ∈ s → Sum.inr e' ∈ s → e = e') ∧
  ∀ e, Sum.inr e ∈ s → e.1 ≠ 0 ∧ e.2.card = (zs β).card ∧ (∀ c, Sum.inl (Sum.inr c) ∈ s → c ∈ e.2) ∧ ∃ c ∈ e.2, Sum.inl (Sum.inr c) ∉ s

variable {hp : p ∣ r} {β ph}

lemma mem_MK {s : Finset (VT d r k p)} : s ∈ MK (r := r) (k := k) (p := p) β ↔
    (∀ c, (Finset.univ.filter fun v : VV d r k => Sum.inl v ∈ s ∧ col v = c).card ≤ (Finset.univ.filter fun i => β i = c).card) ∧
    (∀ e e', Sum.inr e ∈ s → Sum.inr e' ∈ s → e = e') ∧
    ∀ e, Sum.inr e ∈ s → e.1 ≠ 0 ∧ e.2.card = (zs β).card ∧ (∀ c, Sum.inl (Sum.inr c) ∈ s → c ∈ e.2) ∧ ∃ c ∈ e.2, Sum.inl (Sum.inr c) ∉ s := by
  classical
  unfold MK; rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

lemma MK_cx : IsComplex (MK (r := r) (k := k) (p := p) β) := by
  classical
  refine ⟨mem_MK.2 ⟨by simp, by simp, by simp⟩, fun s hs t hts => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_MK.1 hs
  refine mem_MK.2 ⟨fun c => (Finset.card_le_card fun v hv => ?_).trans (h1 c), fun e e' he he' => h2 e e' (hts he) (hts he'), fun e he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact ⟨hts hv.1, hv.2⟩
  · obtain ⟨h4, h5, h6, c, hc, h7⟩ := h3 e (hts he)
    exact ⟨h4, h5, fun c hc => h6 c (hts hc), c, hc, fun h => h7 (hts h)⟩

end Model

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap

section Count

variable {r n k d p : ℕ} [NeZero r] [NeZero (r * k)] [NeZero k] [NeZero p]

lemma col_inl (x : Fin d × ZMod (r * k)) : col (r := r) (k := k) (Sum.inl x) = some x.1 := rfl

lemma col_inr (c : ZMod k) : col (r := r) (d := d) (Sum.inr c) = none := rfl

/-- the vertices of a block -/
def Bl (c : Option (Fin d)) : Finset (VT d r k p) := (Finset.univ.filter fun v : VV d r k => col v = c).map ⟨Sum.inl, Sum.inl_injective⟩

lemma mem_Bl {c : Option (Fin d)} {a : VT d r k p} : a ∈ Bl c ↔ ∃ v, col v = c ∧ Sum.inl v = a := by simp [Bl]

lemma Bl_card_none : (Bl (r := r) (k := k) (p := p) (none : Option (Fin d))).card = k := by
  classical
  unfold Bl
  rw [Finset.card_map]
  have : (Finset.univ.filter fun v : VV d r k => col v = none) = (Finset.univ : Finset (ZMod k)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext v; rcases v with v | c <;> simp [col_inl, col_inr]
  rw [this, Finset.card_map, Finset.card_univ, ZMod.card]

lemma Bl_card_some (j : Fin d) : (Bl (r := r) (k := k) (p := p) (some j)).card = r * k := by
  classical
  unfold Bl
  rw [Finset.card_map]
  have : (Finset.univ.filter fun v : VV d r k => col v = some j) = (Finset.univ : Finset (ZMod (r * k))).map ⟨fun l => Sum.inl (j, l), fun a b h => (Prod.ext_iff.1 (Sum.inl.inj h)).2⟩ := by
    ext v; rcases v with ⟨j', l⟩ | c
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, col_inl, Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq]
      exact ⟨fun h => ⟨l, by rw [h]; rfl⟩, fun ⟨a, h⟩ => (Prod.ext_iff.1 (Sum.inl.inj h)).1.symm⟩
    · simp [col_inr]
  rw [this, Finset.card_map, Finset.card_univ, ZMod.card]

lemma Bl_disj (i j : Option (Fin d)) (h : i ≠ j) : Disjoint (Bl (r := r) (k := k) (p := p) i) (Bl j) := by
  rw [Finset.disjoint_left]
  rintro a h1 h2
  obtain ⟨v, rfl, rfl⟩ := mem_Bl.1 h1
  obtain ⟨w, rfl, hw⟩ := mem_Bl.1 h2
  exact h (by rw [Sum.inl_injective hw])

lemma Bl_inter [DecidableEq (VT d r k p)] (s : Finset (VT d r k p)) (c : Option (Fin d)) [DecidablePred fun v : VV d r k => Sum.inl v ∈ s ∧ col v = c] :
    (s ∩ Bl c).card = (Finset.univ.filter fun v : VV d r k => Sum.inl v ∈ s ∧ col v = c).card := by
  rw [← Finset.card_map ⟨(Sum.inl : VV d r k → VT d r k p), Sum.inl_injective⟩]
  congr 1
  ext a
  simp only [Finset.mem_inter, mem_Bl, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, v, h2, rfl⟩; exact ⟨v, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, v, h2, rfl⟩

lemma slots_sum (β : Fin n → Option (Fin d)) : ∑ c, (Finset.univ.filter fun i => β i = c).card = n := by
  rw [← Finset.card_eq_sum_card_fiberwise (f := β) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), Finset.card_univ, Fintype.card_fin]

end Count

end N3FERM

namespace N3FERM

namespace Cnt

open N3D Finset

section Sums

variable {r m : ℕ} [NeZero r] [Fact (1 < r)] [NeZero m]

local notation "W" => Gp r r (m+1)

local notation "nc" => NC (Gp r r (m+1)) (cox r m)

noncomputable instance fM (r n : ℕ) [NeZero r] : Fintype (Mon r n) := by
  classical
  refine Fintype.ofInjective (fun g : Mon r n => (g.s, g.a)) ?_
  intro g h e
  exact Mon.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

variable {R : Type} [CommRing R]

end Sums

end Cnt

end N3FERM

namespace N3FERM

namespace Cnt

open N3D Finset

section Seg

variable {r n : ℕ}

/-- `v` moves `a` through the list `l` to `b` -/
def Seg (v : Mon r n) : Fin n → List (Fin n) → Fin n → Prop
  | a, [], b => v.s a = b
  | a, c :: l, b => v.s a = c ∧ Seg v c l b

/-- the sum of the phases on a list -/
def Ph (v : Mon r n) (l : List (Fin n)) : ZMod r := (l.map v.a).sum

variable {v : Mon r n} {a c i j : Fin n} {l l1 l2 : List (Fin n)}

@[simp] lemma Ph_nil : Ph v [] = 0 := rfl

@[simp] lemma Ph_cons : Ph v (a :: l) = v.a a + Ph v l := by simp [Ph]

@[simp] lemma Ph_app : Ph v (l1 ++ l2) = Ph v l1 + Ph v l2 := by simp [Ph]

variable {b : ZMod r}

end Seg

end Cnt

end N3FERM

namespace N3FERM

open N3D

/-- the free blocks of `Fix u` as sets of coordinates -/
def blk {r n : ℕ} [NeZero r] (u : Mon r n) : Set (Set (Fin n)) :=
  {B | ∃ i, (∃ x ∈ X u, x i ≠ 0) ∧ B = {j | j = i ∨ ∃ b : ZMod r, ∀ x ∈ X u, x j = z b * x i}}

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix

open scoped ContinuousMap

section Act

variable {r n k : ℕ} [NeZero r] [NeZero (r * k)]

lemma av_add (a b : ZMod r) : (((a + b).val * k : ℕ) : ZMod (r * k)) = ((a.val * k : ℕ) : ZMod (r * k)) + ((b.val * k : ℕ) : ZMod (r * k)) := by
  apply om_inj; rw [om_add, om_z, om_z, om_z, z_add]

lemma av_mul (g g' : Mon r n) (v : Fin n × ZMod (r * k)) : av k (g * g') v = av k g (av k g' v) := by
  refine Prod.ext rfl ?_
  change v.2 + (((g'.a v.1 + g.a (g'.s v.1)).val * k : ℕ) : ZMod (r * k)) = v.2 + (((g'.a v.1).val * k : ℕ) : ZMod (r * k)) + (((g.a (g'.s v.1)).val * k : ℕ) : ZMod (r * k))
  rw [av_add, add_assoc]

lemma av_one (v : Fin n × ZMod (r * k)) : av k (1 : Mon r n) v = v := by
  refine Prod.ext rfl ?_
  change v.2 + (((0 : ZMod r).val * k : ℕ) : ZMod (r * k)) = v.2
  simp

/-- the action on the vertices as a permutation -/
def avE (k : ℕ) [NeZero (r * k)] (g : Mon r n) : (Fin n × ZMod (r * k)) ≃ (Fin n × ZMod (r * k)) where
  toFun := av k g
  invFun := av k g⁻¹
  left_inv v := by rw [← av_mul, inv_mul_cancel, av_one]
  right_inv v := by rw [← av_mul, mul_inv_cancel, av_one]

lemma relY_ex (g : Mon r n) (x : Y n (r * k)) : ∃! y : Y n (r * k), relY g x y := by
  have hx := mem_Y.1 x.2
  refine ⟨⟨fun v => x.1 ((avE k g).symm v), mem_Y.2 ⟨fun v => hx.1 _, fun i l l' h1 h2 => ?_, ?_⟩⟩, fun v => ?_, fun y hy => Subtype.ext ?_⟩
  · have e1 : ∀ l, (avE k g).symm (i, l) = ((g⁻¹).s i, l + ((((g⁻¹).a i).val * k : ℕ) : ZMod (r * k))) := fun l => rfl
    rw [e1] at h1 h2
    exact add_right_cancel (hx.2.1 _ _ _ h1 h2)
  · rw [Equiv.sum_comp (avE k g).symm x.1]; exact hx.2.2
  · exact congrArg x.1 ((avE k g).symm_apply_apply v)
  · funext v; rw [← hy, show av k g ((avE k g).symm v) = v from (avE k g).apply_symm_apply v]

lemma relF_ex (g : Mon r n) (x : Fer n (r * k)) : ∃! y : Fer n (r * k), relF g x y := by
  refine ⟨⟨toMat g *ᵥ x.1, ?_⟩, rfl, fun y hy => Subtype.ext hy⟩
  have e : ∑ i, (toMat g *ᵥ x.1) i ^ (r * k) = ∑ i, x.1 i ^ (r * k) := by
    rw [← Equiv.sum_comp g.s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toMat_apply, mul_pow, ← om_z (k := k), om_pow, one_mul]
  exact e.trans x.2

end Act

/-- the relations `y = g x` on `Y` and on the hypersurface are actions of the group -/
def ClauseAct : Prop := ∀ (r n k : ℕ) [NeZero r] [NeZero (r * k)],
  (∀ (g : Mon r n) (x : Y n (r * k)), ∃! y, relY g x y) ∧ (∀ x y : Y n (r * k), relY (1 : Mon r n) x y ↔ y = x) ∧
  (∀ (g g' : Mon r n) (x y w : Y n (r * k)), relY g' x y → relY g y w → relY (g * g') x w) ∧
  (∀ (g : Mon r n) (x : Fer n (r * k)), ∃! y, relF g x y) ∧ (∀ x y : Fer n (r * k), relF (1 : Mon r n) x y ↔ y = x) ∧
  (∀ (g g' : Mon r n) (x y w : Fer n (r * k)), relF g' x y → relF g y w → relF (g * g') x w)

theorem clauseAct : ClauseAct := by
  intro r n k _ _
  refine ⟨relY_ex, fun x y => ?_, fun g g' x y w h1 h2 v => ?_, relF_ex, fun x y => ?_, fun g g' x y w h1 h2 => ?_⟩
  · constructor
    · intro h; exact Subtype.ext (funext fun v => by rw [← h v, av_one])
    · rintro rfl v; rw [av_one]
  · rw [av_mul, h2, h1]
  · have e : toMat (1 : Mon r n) *ᵥ x.1 = x.1 := mem_X'.1 (by rw [X_one]; exact Submodule.mem_top)
    unfold relF; rw [e]; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · unfold relF at *; rw [h2, h1, toMat_mul, Matrix.mulVec_mulVec]

end N3FERM

namespace N3FERM

open N3D F1 HXP3T95HT Matrix Topology CategoryTheory CategoryTheory.Limits TauCeti SkelH

open scoped ContinuousMap unitInterval TensorProduct

attribute [-instance] instDecidableEqProd in
/-- the join of `n` sets of `h` points is a wedge of `(h-1)^n` spheres of dimension `n-1` -/
theorem Y_wedge (n h : ℕ) [NeZero h] (hn : 1 ≤ n) : Nonempty (Y n h ≃ₕ P3T95H.SphereWedge ((n : ℤ) - 1) ((h - 1) ^ n)) := by
  let _ : LinearOrder (Fin n × ZMod h) := @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)
  have hc : ∀ j : Fin n, (Finset.univ.filter fun v : Fin n × ZMod h => v.1 = j).card = h := fun j => by
    rw [show (Finset.univ.filter fun v : Fin n × ZMod h => v.1 = j) = (Finset.univ : Finset (ZMod h)).map ⟨fun l => (j, l), fun a b hab => (Prod.mk.inj hab).2⟩ by
      ext ⟨i, l⟩
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨-, h1⟩; exact ⟨l, Finset.mem_univ _, by change (j, l) = (i, l); rw [show i = j from h1]⟩
      · rintro ⟨a, -, h1⟩; exact ⟨Finset.mem_univ _, (Prod.mk.inj h1).1.symm⟩]
    rw [Finset.card_map, Finset.card_univ, ZMod.card]
  have W := SK _ (fun j : Fin n => Finset.univ.filter fun v : Fin n × ZMod h => v.1 = j) (fun _ => 1) (JK n h) rfl
    (fun i j hij => Finset.disjoint_left.2 fun v h1 h2 => hij (by simp only [Finset.mem_filter] at h1 h2; rw [← h1.2, ← h2.2]))
    (fun j => by rw [hc]; exact NeZero.one_le) (fun s => by
      rw [mem_JK]
      constructor
      · intro h1
        refine ⟨fun v _ => ⟨v.1, by simp⟩, fun j => Finset.card_le_one.2 fun u hu v hv => ?_⟩
        rw [Finset.mem_inter, Finset.mem_filter] at hu hv
        exact h1 u hu.1 v hv.1 (hu.2.2.trans hv.2.2.symm)
      · rintro ⟨-, h2⟩ u hu v hv huv
        exact Finset.card_le_one.1 (h2 u.1) u (by rw [Finset.mem_inter, Finset.mem_filter]; exact ⟨hu, Finset.mem_univ _, rfl⟩) v
          (by rw [Finset.mem_inter, Finset.mem_filter]; exact ⟨hv, Finset.mem_univ _, huv.symm⟩))
  simp only [hc, Nat.choose_one_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul, mul_one] at W
  exact W.wedge JK_cx hn

end N3FERM
