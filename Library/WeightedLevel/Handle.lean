/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Model
public import Library.WeightedLevel.Level

@[expose] public section

/-!
# Passing one critical point, and then all of them

`Nf f p c L ρ`: near `p` the function `f` is `c + |x|^2 - |y|^2` in the linear coordinates `(x, y) = L (z - p)`.
`handle`: if `p` is the only critical point with a value in `[c - δ, c + δ]`, then for small `e` the set `{f < c - e}` has one sphere more than `{f < c + 2e}`.
`pass`: if all critical points with values in `(a, b]` are of this kind, with different values, `m` in number, then `{f < a}` has `m` spheres more than `{f < b}`.

HAND PROOF. Put `f' = f - μ(|y|^2 + 2|x|^2)` near `p`. It agrees with `f` where `|y|^2 + 2|x|^2 ≥ 3e`; its only critical point near `p` is `p`, with the value `c - 9e/8`.
So `{f' < c + 2e} = {f < c + 2e}` and `{f' < c - e}` are homotopy equivalent, by the band. And `{f' < c - e}` is the union of `{f < c - e}` and the
contractible set `mV`, with the intersection `mA`. Use `step'`. Then use induction on the number of critical points, from the top.
-/

noncomputable section
open Set Topology ContinuousMap

namespace WLevel

set_option linter.unusedSectionVars false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- two sublevel sets with no critical value between them -/
theorem sub_eq {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') (hK : IsCompact {x | a' ≤ f x ∧ f x ≤ b'})
    (hr : ∀ x, a' ≤ f x → f x ≤ b' → fderiv ℝ f x ≠ 0) {S T : Set ℝ} (hS : IsLowerSet S) (hT : IsLowerSet T) (hST : S ⊆ T) (h1 : Iic a ⊆ S) (h2 : T ⊆ Iic b) :
    Nonempty ((f ⁻¹' T) ≃ₕ (f ⁻¹' S)) := by
  obtain ⟨H, Hc, H0, Hm, H1, -⟩ := band hf ha hb hK hr
  refine ⟨{
    toFun := ⟨fun x => ⟨H (1, x.1), h1 (H1 _ (h2 x.2))⟩, by fun_prop⟩
    invFun := ⟨fun x => ⟨x.1, hST x.2⟩, by fun_prop⟩
    left_inv := Homotopic.symm ⟨{
      toFun := fun q => ⟨H (q.1, q.2.1), hT (Hm _ _ q.1.2.1 q.1.2.2) q.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (H0 _)
      map_one_left := fun x => rfl }⟩
    right_inv := Homotopic.symm ⟨{
      toFun := fun q => ⟨H (q.1, q.2.1), hS (Hm _ _ q.1.2.1 q.1.2.2) q.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (H0 _)
      map_one_left := fun x => rfl }⟩ }⟩

/-- the size function of the chart -/
def nn {d : ℕ} (L : E ≃L[ℝ] WW d × WW d) (p z : E) : ℝ := ‖(L (z - p)).2‖ ^ 2 + 2 * ‖(L (z - p)).1‖ ^ 2

/-- the quadratic form of the chart -/
def qq {d : ℕ} (L : E ≃L[ℝ] WW d × WW d) (p z : E) : ℝ := ‖(L (z - p)).1‖ ^ 2 - ‖(L (z - p)).2‖ ^ 2

/-- the normal form at a critical point -/
structure Nf {d : ℕ} (f : E → ℝ) (p : E) (c : ℝ) (L : E ≃L[ℝ] WW d × WW d) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  eq : ∀ z, nn L p z < ρ → f z = c + qq L p z

theorem mu_cd {e : ℝ} : ContDiff ℝ 1 (mu e) := by
  have h : mu e = fun s => ph (3 * e - s + 1) / (8 * e) := funext fun s => by unfold mu ph; rw [add_sub_cancel_right]
  rw [h]
  exact (ph_cd.comp ((contDiff_const.sub contDiff_id).add contDiff_const)).div_const _

theorem nn_cd {d : ℕ} (L : E ≃L[ℝ] WW d × WW d) (p : E) : ContDiff ℝ 1 (nn L p) := by
  have h : ContDiff ℝ 1 fun z => L (z - p) := L.contDiff.comp (contDiff_id.sub contDiff_const)
  exact (h.snd.norm_sq ℝ).add (contDiff_const.mul (h.fst.norm_sq ℝ))

/-- the modified function -/
def fm {d : ℕ} (f : E → ℝ) (L : E ≃L[ℝ] WW d × WW d) (p : E) (e : ℝ) (z : E) : ℝ := f z - mu e (nn L p z)

theorem nn_nn {d : ℕ} (L : E ≃L[ℝ] WW d × WW d) (p z : E) : 0 ≤ nn L p z := by unfold nn; positivity

theorem nn_zero {d : ℕ} {L : E ≃L[ℝ] WW d × WW d} {p z : E} (h : nn L p z = 0) : z = p := by
  unfold nn at h
  have h1 : ‖(L (z - p)).2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(L (z - p)).2‖, sq_nonneg ‖(L (z - p)).1‖]
  have h2 : ‖(L (z - p)).1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(L (z - p)).2‖, sq_nonneg ‖(L (z - p)).1‖]
  have h3 : L (z - p) = 0 := Prod.ext (by simpa using h2) (by simpa using h1)
  exact sub_eq_zero.1 (L.map_eq_zero_iff.1 h3)

theorem grow {e c X Y t : ℝ} (he : 0 < e) (hX : 0 ≤ X) (hY : 0 ≤ Y) (ht0 : 0 < t) (ht2 : t < 1) :
    (X + Y) / 4 * t ≤ (c + ((1 + t) ^ 2 * X - (1 - t) ^ 2 * Y) - mu e ((1 - t) ^ 2 * Y + 2 * ((1 + t) ^ 2 * X))) -
      (c + ((1 + 0) ^ 2 * X - (1 - 0) ^ 2 * Y) - mu e ((1 - 0) ^ 2 * Y + 2 * ((1 + 0) ^ 2 * X))) := by
  have tX := mul_nonneg ht0.le hX
  have tY := mul_nonneg ht0.le hY
  have ttX := mul_nonneg ht0.le tX
  have ttY := mul_nonneg ht0.le tY
  have ttY' := mul_le_mul_of_nonneg_right ht2.le tY
  have s0 : 0 ≤ (1 - t) ^ 2 * Y + 2 * ((1 + t) ^ 2 * X) := by positivity
  rcases le_total ((1 - 0) ^ 2 * Y + 2 * ((1 + 0) ^ 2 * X)) ((1 - t) ^ 2 * Y + 2 * ((1 + t) ^ 2 * X)) with h2 | h2
  · have h3 := mu_anti he h2
    generalize mu e ((1 - t) ^ 2 * Y + 2 * ((1 + t) ^ 2 * X)) = m1 at h3 ⊢
    generalize mu e ((1 - 0) ^ 2 * Y + 2 * ((1 + 0) ^ 2 * X)) = m2 at h3 ⊢
    linarith
  · have h3 := mu_lip he s0 h2
    generalize mu e ((1 - t) ^ 2 * Y + 2 * ((1 + t) ^ 2 * X)) = m1 at h3 ⊢
    generalize mu e ((1 - 0) ^ 2 * Y + 2 * ((1 + 0) ^ 2 * X)) = m2 at h3 ⊢
    linarith

/-- the modified function has no critical point near `p` except `p` -/
theorem fm_crit {d : ℕ} {f : E → ℝ} (hf : ContDiff ℝ 1 f) {p : E} {c : ℝ} {L : E ≃L[ℝ] WW d × WW d} {ρ e : ℝ} (h : Nf f p c L ρ) (he : 0 < e) {z : E} (hz : nn L p z < ρ)
    (h0 : fderiv ℝ (fm f L p e) z = 0) : z = p := by
  -- along `z + t v`, `v = L⁻¹ (x, -y)`
  set x := (L (z - p)).1 with hx
  set y := (L (z - p)).2 with hy
  have hd : Differentiable ℝ (fm f L p e) := ((hf.sub (mu_cd.comp (nn_cd L p))).differentiable one_ne_zero)
  let v : E := L.symm (x, -y)
  let g : ℝ → ℝ := fun t => fm f L p e (z + t • v)
  have hg : HasDerivAt g 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have h2 : HasFDerivAt (fm f L p e) (0 : E →L[ℝ] ℝ) (z + (0 : ℝ) • v) := by rw [zero_smul, add_zero, ← h0]; exact (hd z).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    rw [ContinuousLinearMap.zero_apply] at h3
    exact h3
  have hL : ∀ t : ℝ, L (z + t • v - p) = ((1 + t) • x, (1 - t) • y) := fun t => by
    have : z + t • v - p = (z - p) + t • v := by abel
    rw [this, map_add, map_smul, L.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · show x + t • x = _; rw [add_smul, one_smul]
    · show y + t • (-y) = _; rw [sub_smul, one_smul, smul_neg, sub_eq_add_neg]
  have hn : ∀ t : ℝ, nn L p (z + t • v) = (1 - t) ^ 2 * ‖y‖ ^ 2 + 2 * ((1 + t) ^ 2 * ‖x‖ ^ 2) := fun t => by
    unfold nn; rw [hL]; simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hq : ∀ t : ℝ, qq L p (z + t • v) = (1 + t) ^ 2 * ‖x‖ ^ 2 - (1 - t) ^ 2 * ‖y‖ ^ 2 := fun t => by
    unfold qq; rw [hL]; simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- for small `t > 0` the function grows at least with the speed `(‖x‖² + ‖y‖²) / 4`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4 ≤ slope g 0 t := by
    have hc : ContinuousAt (fun t : ℝ => nn L p (z + t • v)) 0 := by
      have := (nn_cd L p).continuous
      fun_prop
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), nn L p (z + t • v) < ρ := hc.eventually_lt_const (by simpa using hz)
    filter_upwards [nhdsWithin_le_nhds h1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht ht1
    rw [slope_def_field, sub_zero, le_div_iff₀ ht1.1]
    show _ ≤ (f (z + t • v) - mu e (nn L p (z + t • v))) - (f (z + (0 : ℝ) • v) - mu e (nn L p (z + (0 : ℝ) • v)))
    have hz' : nn L p (z + (0 : ℝ) • v) < ρ := by simpa using hz
    rw [h.eq _ ht, h.eq _ hz', hq, hq, hn, hn]
    exact grow he (sq_nonneg _) (sq_nonneg _) ht1.1 ht1.2
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE 0)
  have h5 := ge_of_tendsto hlim hev
  refine nn_zero (L := L) ?_
  show ‖y‖ ^ 2 + 2 * ‖x‖ ^ 2 = 0
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

/-- one critical point -/
theorem handle {d : ℕ} (hd : 2 ≤ d) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {c δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {z | f z ≤ c + δ}) {p : E} {L : E ≃L[ℝ] WW d × WW d} {ρ : ℝ}
    (hN : Nf f p c L ρ) (hr : ∀ z, c - δ ≤ f z → f z ≤ c + δ → fderiv ℝ f z = 0 → z = p) :
    ∃ e0 > 0, ∀ e, 0 < e → e < e0 → ∀ s, Sph d s {z | f z < c + 2 * e} → Sph d (s + 1) {z | f z < c - e} := by
  refine ⟨min (δ / 4) (ρ / 4), lt_min (by linarith) (by linarith [hN.pos]), fun e he he0 s hs => ?_⟩
  have e1 : 4 * e < δ := by linarith [lt_of_lt_of_le he0 (min_le_left _ _)]
  have e2 : 4 * e < ρ := by linarith [lt_of_lt_of_le he0 (min_le_right _ _)]
  have hm0 : ∀ r, 0 ≤ mu e r := fun r => by unfold mu; positivity
  have hm1 : ∀ z, mu e (nn L p z) ≤ 9 / 8 * e := fun z => by rw [← mu_zero he]; exact mu_anti he (nn_nn L p z)
  have hfm : ContDiff ℝ 1 (fm f L p e) := hf.sub (mu_cd.comp (nn_cd L p))
  have hfar : ∀ z, 3 * e ≤ nn L p z → fm f L p e z = f z := fun z hz => by unfold fm; rw [mu_far hz, sub_zero]
  have hnear : ∀ z, nn L p z < ρ → f z ≤ c + nn L p z / 2 := fun z hz => by
    rw [hN.eq z hz]; unfold nn qq; nlinarith [sq_nonneg ‖(L (z - p)).2‖]
  have hp : fm f L p e p = c - 9 / 8 * e := by
    have h1 : nn L p p = 0 := by unfold nn; rw [sub_self, L.map_zero]; simp
    have h2 : qq L p p = 0 := by unfold qq; rw [sub_self, L.map_zero]; simp
    unfold fm
    rw [hN.eq p (by rw [h1]; exact hN.pos), h1, h2, mu_zero he]; ring
  -- the sets `{f < c + 2e}` and `{f' < c + 2e}` agree
  have hup : {z | fm f L p e z < c + 2 * e} = {z | f z < c + 2 * e} := by
    ext z
    rcases le_total (3 * e) (nn L p z) with h | h
    · show fm f L p e z < _ ↔ _; rw [hfar z h]; rfl
    · have h3 := hnear z (by linarith)
      have h4 := hm0 (nn L p z)
      refine iff_of_true ?_ ?_
      · show f z - mu e (nn L p z) < _; linarith
      · show f z < _; linarith
  -- the band
  have hcl : IsClosed {x | c - 17 / 16 * e ≤ fm f L p e x ∧ fm f L p e x ≤ c + 5 / 2 * e} :=
    (isClosed_le continuous_const hfm.continuous).inter (isClosed_le hfm.continuous continuous_const)
  have hKm : IsCompact {x | c - 17 / 16 * e ≤ fm f L p e x ∧ fm f L p e x ≤ c + 5 / 2 * e} :=
    hK.of_isClosed_subset hcl fun z hz => by
      have h1 := hz.2
      have h2 := hm1 z
      unfold fm at h1
      show f z ≤ _; linarith
  have hrm : ∀ z, c - 17 / 16 * e ≤ fm f L p e z → fm f L p e z ≤ c + 5 / 2 * e → fderiv ℝ (fm f L p e) z ≠ 0 := fun z h1 h2 h3 => by
    have hzp : z = p := by
      rcases lt_or_ge (nn L p z) ρ with h | h
      · exact fm_crit hf hN he h h3
      · have h4 : fm f L p e =ᶠ[𝓝 z] f := by
          filter_upwards [(nn_cd L p).continuous.continuousAt.eventually_const_lt (show 3 * e < nn L p z by linarith)] with w hw
          exact hfar w hw.le
        have h5 := hfar z (by linarith)
        rw [h5] at h1 h2
        exact hr z (by linarith) (by linarith) (h4.fderiv_eq.symm.trans h3)
    rw [hzp, hp] at h1
    linarith
  obtain ⟨E1⟩ := sub_eq hfm (a' := c - 17 / 16 * e) (a := c - 33 / 32 * e) (b := c + 2 * e) (b' := c + 5 / 2 * e) (by linarith) (by linarith) hKm hrm
    (IsLowerSet.Iio (c - e)) (IsLowerSet.Iio (c + 2 * e)) (Iio_subset_Iio (by linarith)) (fun r hr => lt_of_le_of_lt hr (by linarith)) Iio_subset_Iic_self
  have hs2 : Sph d s {z | fm f L p e z < c - e} := Sph.of_he (by rw [← hup] at hs; exact hs) E1
  -- the cover
  let φ : E ≃ₜ WW d × WW d := (Homeomorph.subRight p).trans L.toHomeomorph
  let B : Set E := φ ⁻¹' mV d e
  have hmV : IsOpen (mV d e) := by
    have hc : Continuous (mu e) := mu_cd.continuous
    have h1 : Continuous fun z : WW d × WW d => ‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2 := by fun_prop
    have h2 : Continuous fun z : WW d × WW d => ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - mu e (‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2) := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hB : ∀ z, z ∈ B ↔ nn L p z < 4 * e ∧ qq L p z - mu e (nn L p z) < -e := fun z => Iff.rfl
  have hcov : {z | f z < c - e} ∪ B = {z | fm f L p e z < c - e} := by
    ext z
    constructor
    · rintro (h | h)
      · have := hm0 (nn L p z); show f z - mu e (nn L p z) < _; have h' : f z < c - e := h; linarith
      · have h1 := (hB z).1 h
        show f z - mu e (nn L p z) < _
        rw [hN.eq z (by linarith [h1.1])]; linarith [h1.2]
    · intro h
      rcases lt_or_ge (nn L p z) (4 * e) with h1 | h1
      · refine Or.inr ((hB z).2 ⟨h1, ?_⟩)
        have h2 : f z - mu e (nn L p z) < c - e := h
        rw [hN.eq z (by linarith)] at h2; linarith
      · refine Or.inl ?_
        have h2 : fm f L p e z < c - e := h
        rwa [hfar z (by linarith)] at h2
  have hint : {z | f z < c - e} ∩ B = φ ⁻¹' mA d e := by
    ext z
    have hA : z ∈ φ ⁻¹' mA d e ↔ nn L p z < 4 * e ∧ qq L p z < -e := Iff.rfl
    rw [hA, mem_inter_iff, hB]
    constructor
    · rintro ⟨h1, h2, -⟩
      have h3 : f z < c - e := h1
      rw [hN.eq z (by linarith)] at h3
      exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, by linarith [hm0 (nn L p z)]⟩
      show f z < c - e
      rw [hN.eq z (by linarith)]; linarith
  have pre : ∀ T : Set (WW d × WW d), (φ ⁻¹' T) ≃ₜ T := fun T => φ.sets rfl
  refine step' (B := B) (isOpen_lt hf.continuous continuous_const) (hmV.preimage φ.continuous) ?_ hd ?_ ?_
  · have := model_contr d he
    exact (pre (mV d e)).contractibleSpace
  · rw [hint]; exact (model_sph hd he).of_he (pre (mA d e)).symm.toHomotopyEquiv
  · rw [hcov]; exact hs2

/-- no critical point between two levels -/
theorem regu {d s : ℕ} {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a b top : ℝ} (hK : IsCompact {z | f z ≤ top}) (hab : a < b) (hb : b < top)
    (hr : ∀ z, fderiv ℝ f z = 0 → a ≤ f z → f z ≤ b → False) (hs : Sph d s {z | f z < b}) : Sph d s {z | f z < a} := by
  have hZ : IsCompact (f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0})) :=
    (hK.inter_right (isClosed_eq (hf.continuous_fderiv one_ne_zero) continuous_const)).image hf.continuous
  have ho := hZ.isClosed.isOpen_compl
  have ha0 : a ∈ (f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0}))ᶜ := by rintro ⟨z, ⟨-, h1⟩, h2⟩; exact hr z h1 h2.ge (h2.le.trans hab.le)
  have hb0 : b ∈ (f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0}))ᶜ := by rintro ⟨z, ⟨-, h1⟩, h2⟩; exact hr z h1 (hab.le.trans h2.ge) h2.le
  obtain ⟨η1, h1, h1'⟩ := Metric.isOpen_iff.1 ho a ha0
  obtain ⟨η2, h2, h2'⟩ := Metric.isOpen_iff.1 ho b hb0
  have hb2 : b < min (b + η2) top := lt_min (by linarith) hb
  have hKm : IsCompact {x | a - η1 / 2 ≤ f x ∧ f x ≤ (b + min (b + η2) top) / 2} :=
    hK.of_isClosed_subset ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const)) fun z hz => by
      have h3 := hz.2
      have h4 := min_le_right (b + η2) top
      show f z ≤ top; linarith
  obtain ⟨E1⟩ := sub_eq hf (a' := a - η1 / 2) (a := a - η1 / 4) (b := b) (b' := (b + min (b + η2) top) / 2) (by linarith) (by linarith) hKm
    (fun z h3 h4 h5 => by
      have h6 := min_le_right (b + η2) top
      have h7 := min_le_left (b + η2) top
      have hz : f z ∈ f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0}) := ⟨z, ⟨by show f z ≤ top; linarith, h5⟩, rfl⟩
      by_cases h8 : a ≤ f z
      · by_cases h9 : f z ≤ b
        · exact hr z h5 h8 h9
        · refine h2' (Metric.mem_ball.2 ?_) hz
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · refine h1' (Metric.mem_ball.2 ?_) hz
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    (IsLowerSet.Iio a) (IsLowerSet.Iio b) (Iio_subset_Iio hab.le) (fun r hr => lt_of_le_of_lt hr (by linarith)) Iio_subset_Iic_self
  exact hs.of_he E1

/-- all critical points between two levels -/
theorem pass {d : ℕ} (hd : 2 ≤ d) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a top : ℝ} (hK : IsCompact {z | f z ≤ top}) (C : Finset E)
    (hN : ∀ p ∈ C, ∃ (L : E ≃L[ℝ] WW d × WW d) (ρ : ℝ), Nf f p (f p) L ρ) (hi : Set.InjOn f C) :
    ∀ (m : ℕ) (b : ℝ), a < b → b < top → (∀ z, fderiv ℝ f z = 0 → f z ≤ b → a ≤ f z → a < f z ∧ f z < b ∧ z ∈ C) → (C.filter fun p => f p < b ∧ a < f p).card = m →
      ∀ s, Sph d s {z | f z < b} → Sph d (s + m) {z | f z < a} := by
  classical
  intro m
  induction m with
  | zero =>
    intro b hab hb hr hm s hs
    refine regu hf hK hab hb (fun z h1 h2 h3 => ?_) hs
    obtain ⟨h4, h5, h6⟩ := hr z h1 h3 h2
    have : z ∈ C.filter fun p => f p < b ∧ a < f p := Finset.mem_filter.2 ⟨h6, h5, h4⟩
    rw [Finset.card_eq_zero.1 hm] at this
    exact absurd this (Finset.notMem_empty z)
  | succ m ih =>
    intro b hab hb hr hm s hs
    obtain ⟨p, hp, hmax⟩ := (C.filter fun p => f p < b ∧ a < f p).exists_max_image f (Finset.card_pos.1 (by omega))
    obtain ⟨hpC, hpb, hpa⟩ := Finset.mem_filter.1 hp
    obtain ⟨L, ρ, hL⟩ := hN p hpC
    have T : ∀ k r : ℝ, f p < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), f p + k * t < r := fun k r h => by
      have hc : Continuous fun t : ℝ => f p + k * t := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt_const (by simpa using h))
    have T' : ∀ r : ℝ, r < f p → ∀ᶠ t in 𝓝[>] (0 : ℝ), r < f p - t := fun r h => by
      have hc : Continuous fun t : ℝ => f p - t := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt (by simpa using h))
    have hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q ∈ C, f q < f p → f q < f p - t :=
      (Filter.eventually_all_finset C).2 fun q _ => by
        by_cases h : f q < f p
        · filter_upwards [T' _ h] with t ht _ using ht
        · exact Filter.Eventually.of_forall fun t h1 => absurd h1 h
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨δ, hδ, d1, d2, d3⟩ := (hpos.and ((T 1 b hpb).and ((T' a hpa).and hC))).exists
    rw [one_mul] at d1
    have uniq : ∀ z, f p - δ ≤ f z → f z ≤ b → fderiv ℝ f z = 0 → z = p := fun z h1 h2 h3 => by
      obtain ⟨h4, h5, h6⟩ := hr z h3 h2 (by linarith)
      have h7 := hmax z (Finset.mem_filter.2 ⟨h6, h5, h4⟩)
      rcases h7.lt_or_eq with h8 | h8
      · linarith [d3 z h6 h8]
      · exact hi h6 hpC h8
    obtain ⟨e0, he0, hh⟩ := handle hd hf hδ (hK.of_isClosed_subset (isClosed_le hf.continuous continuous_const) fun z (hz : f z ≤ f p + δ) => show f z ≤ top by linarith) hL
      fun z h1 h2 h3 => uniq z h1 (by linarith) h3
    obtain ⟨e, he, e1, e2, e3, e4⟩ := (hpos.and ((T 2 b hpb).and ((T' a hpa).and (hC.and (Iio_mem_nhds he0 |> nhdsWithin_le_nhds))))).exists
    have s1 : Sph d s {z | f z < f p + 2 * e} := regu hf hK e1 hb (fun z h1 h2 h3 => by
      have := uniq z (by linarith) h3 h1
      rw [this] at h2; linarith) hs
    have s2 := ih (f p - e) e2 (by linarith) (fun z h1 h2 h3 => by
      obtain ⟨h4, h5, h6⟩ := hr z h1 (by linarith) h3
      exact ⟨h4, e3 z h6 (by linarith), h6⟩) (by
      have : (C.filter fun q => f q < f p - e ∧ a < f q) = (C.filter fun q => f q < b ∧ a < f q).erase p := by
        ext q
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨fun h4 => by rw [h4] at h2; linarith, h1, by linarith, h3⟩
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h2, e3 q h2 (lt_of_le_of_ne (hmax q (Finset.mem_filter.2 ⟨h2, h3, h4⟩)) fun h => h1 (hi h2 hpC h)), h4⟩
      rw [this, Finset.card_erase_of_mem hp, hm]; rfl) (s + 1) (hh e he e4 s s1)
    rwa [show s + (m + 1) = s + 1 + m by omega]

end WLevel
end
end
