/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FermatFibBouquet

@[expose] public section

/-!
# From a cone to the level of a good function

HAND PROOF. Let `F` be a good function of degree `D`, `U = {Re F > 0}`, and `λ(z) = F(z)^(-1/D) z` with the main branch. Then `λ` maps `U` to the level `F = 1`. (1) `ex_real`, `lam_ray`: `F(cz) = c^D F(z)` for `c > 0`, so `λ` is constant on rays. (2) `lev_sdr`: let `K ⊂ U` be an invariant cone, closed together with `0`, such
that a unit scalar that keeps a point of `K` in `K` has the power `D` equal to `1`. Let `X` be the set of the points of `K` with `|F| = 1`; it is a continuous image of the part of `K` in the unit sphere, so it is compact. On `X` the map `λ` is injective: two points with one image differ by a unit scalar `u`, so `u^D = 1`, `F` has the same value at both, and they are
equal. So `λ(K) = λ(X)` is closed and `λ` is an embedding on `X`. A deformation of `U` into `K` that commutes with the group and fixes `K` gives, through `λ`, a deformation of the level onto `λ(K)`.

FIDELITY. This is a support file; it states no printed result by itself.
-/

noncomputable section

open N3REC MILROT Topology

open scoped unitInterval

namespace PLF5

theorem ex_exp {D : ℕ} {θ : ℝ} (h : |θ| < Real.pi) : ex D 0 (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (((-(θ / D) : ℝ) : ℂ) * Complex.I) := by
  unfold ex
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using (abs_lt.1 h).1) (by simpa using (abs_lt.1 h).2.le)]
  congr 1; push_cast; ring

theorem ex_real {D : ℕ} (hD : D ≠ 0) {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) : ex D 0 (((c ^ D : ℝ) : ℂ) * w) = ((c⁻¹ : ℝ) : ℂ) * ex D 0 w := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have h1 : ((c ^ D : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hc D).ne'
  unfold ex
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero h1 hw), Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul (pow_pos hc D) hw, add_mul, Complex.exp_add]
  congr 1
  rw [Real.log_pow, ← Real.exp_log (inv_pos.2 hc), Real.log_inv, Complex.ofReal_exp]
  congr 1; push_cast; field_simp; ring

section Lev

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z]

variable {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

/-- `λ` is constant on the rays -/
theorem lam_ray {x y : hF.U} {c : ℝ} (hc : 0 < c) (h : x.1 = c • y.1) : hF.lam x = hF.lam y := by
  refine Subtype.ext ?_
  show ex D 0 (F x.1) • x.1 = ex D 0 (F y.1) • y.1
  have hw : F y.1 ≠ 0 := fun h0 => by have := y.2; change 0 < (F y.1).re at this; rw [h0] at this; simp at this
  rw [h, hF.homR, ex_real hF.hD hc hw, ← algebraMap_smul ℂ c y.1, smul_smul]
  congr 1
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  show ((c⁻¹ : ℝ) : ℂ) * ex D 0 (F y.1) * (c : ℂ) = _
  push_cast; field_simp

theorem lev_sdr (K : SubMulAction G Z) (hK : ∀ z ∈ K, z ∈ hF.U) (hcl : IsClosed (insert 0 (K : Set Z))) (hsc : ∀ c : ℝ, 0 < c → ∀ z ∈ K, c • z ∈ K)
    (hcirc : ∀ z ∈ K, ∀ u : ℂ, ‖u‖ = 1 → u • z ∈ K → u ^ D = 1)
    (HU : C(I × hF.U, hF.U)) (u0 : ∀ x, HU (0, x) = x) (u1 : ∀ x, (HU (1, x)).1 ∈ K) (u2 : ∀ t x, x.1 ∈ K → HU (t, x) = x) (u3 : ∀ (g : G) t x, HU (t, g • x) = g • HU (t, x)) :
    IsClosed (Set.range fun x : K => hF.lam (inc hK x)) ∧
    ∃ H : C(I × hF.M, hF.M), (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) ∈ Set.range fun x : K => hF.lam (inc hK x)) ∧
      (∀ t, ∀ y ∈ Set.range (fun x : K => hF.lam (inc hK x)), H (t, y) = y) ∧ ∀ (g : G) t y, H (t, g • y) = g • H (t, y) := by
  classical
  letI := Fintype.ofFinite G
  have hD := hF.hD
  have hD0 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hFc : Continuous F := hF.dif.continuous
  have Fne : ∀ z ∈ hF.U, F z ≠ 0 := fun z hz h0 => by change 0 < (F z).re at hz; rw [h0] at hz; simp at hz
  have exn : ∀ z ∈ hF.U, ex D 0 (F z) ^ D * F z = 1 := fun z hz => by rw [ex_pow hD (Fne z hz)]; simp
  haveI : ProperSpace Z := FiniteDimensional.proper ℂ Z
  have nr : ∀ (c : ℝ), 0 < c → ∀ z, ‖F (c • z)‖ = c ^ D * ‖F z‖ := fun c hc z => by
    rw [hF.homR, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos hc D).le]
  let X : Set Z := {z | z ∈ K ∧ ‖F z‖ = 1}
  let T : Z → Z := fun z => (‖F z‖ ^ ((D : ℝ)⁻¹))⁻¹ • z
  have Tp : ∀ z ∈ K, 0 < (‖F z‖ ^ ((D : ℝ)⁻¹))⁻¹ := fun z hz => inv_pos.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (Fne z (hK z hz))) _)
  have TX : ∀ z ∈ K, T z ∈ X := fun z hz => ⟨hsc _ (Tp z hz) z hz, by
    show ‖F ((‖F z‖ ^ ((D : ℝ)⁻¹))⁻¹ • z)‖ = 1
    rw [nr _ (Tp z hz), inv_pow, Real.rpow_inv_natCast_pow (norm_nonneg _) hD, inv_mul_cancel₀ (norm_pos_iff.2 (Fne z (hK z hz))).ne']⟩
  have hXc : IsCompact X := by
    have hS : IsCompact (insert 0 (K : Set Z) ∩ Metric.sphere 0 1) := (isCompact_sphere (0 : Z) 1).inter_left hcl
    have hSK : ∀ z ∈ insert 0 (K : Set Z) ∩ Metric.sphere 0 1, z ∈ K := fun z hz => hz.1.resolve_left fun h => by have := hz.2; rw [h] at this; simp at this
    have hT : ContinuousOn T (insert 0 (K : Set Z) ∩ Metric.sphere 0 1) := by
      refine ContinuousOn.smul (ContinuousOn.inv₀ (hFc.norm.continuousOn.rpow_const fun z hz => Or.inr (inv_pos.2 hD0).le) fun z hz => ?_) continuousOn_id
      exact (Real.rpow_pos_of_pos (norm_pos_iff.2 (Fne z (hK z (hSK z hz)))) _).ne'
    have e : X = T '' (insert 0 (K : Set Z) ∩ Metric.sphere 0 1) := by
      ext z
      constructor
      · rintro ⟨hz, h1⟩
        have hz0 : z ≠ 0 := hF.U_ne (hK z hz)
        have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
        refine ⟨‖z‖⁻¹ • z, ⟨Or.inr (hsc _ (inv_pos.2 hn) z hz), by simp [norm_smul, hn.ne']⟩, ?_⟩
        show (‖F (‖z‖⁻¹ • z)‖ ^ ((D : ℝ)⁻¹))⁻¹ • ‖z‖⁻¹ • z = z
        rw [nr _ (inv_pos.2 hn), h1, mul_one, Real.pow_rpow_inv_natCast (inv_pos.2 hn).le hD, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      · rintro ⟨w, hw, rfl⟩
        exact TX w (hSK w hw)
    rw [e]; exact hS.image_of_continuousOn hT
  haveI : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  have hXU : ∀ x : X, x.1 ∈ hF.U := fun x => hK _ x.2.1
  let j : X → hF.M := fun x => hF.lam ⟨x.1, hXU x⟩
  have jc : Continuous j := hF.lam.continuous.comp (continuous_subtype_val.subtype_mk _)
  have exnorm : ∀ x : X, ‖ex D 0 (F x.1)‖ = 1 := fun x => by
    have h1 := congrArg norm (exn x.1 (hXU x))
    rw [norm_mul, norm_pow, x.2.2, mul_one, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hD).1 h1
  have ji : Function.Injective j := fun x y h => by
    have h1 : ex D 0 (F x.1) • x.1 = ex D 0 (F y.1) • y.1 := congrArg Subtype.val h
    have ne : ∀ x : X, ex D 0 (F x.1) ≠ 0 := fun x h => by have := exnorm x; rw [h] at this; simp at this
    have h2 : x.1 = ((ex D 0 (F x.1))⁻¹ * ex D 0 (F y.1)) • y.1 := by rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (ne x), one_smul]
    have h3 := hcirc y.1 y.2.1 ((ex D 0 (F x.1))⁻¹ * ex D 0 (F y.1)) (by rw [norm_mul, norm_inv, exnorm, exnorm]; simp) (h2 ▸ x.2.1)
    have h4 : F x.1 = F y.1 := by
      have := congrArg F h2
      rwa [hF.hom, h3, one_mul] at this
    rw [h4] at h1
    exact Subtype.ext (smul_right_injective Z (ne y) h1)
  have je : IsClosedEmbedding j := jc.isClosedEmbedding ji
  have rng : (Set.range fun x : K => hF.lam (inc hK x)) = Set.range j := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨T x.1, TX x.1 x.2⟩, lam_ray hF (x := ⟨T x.1, _⟩) (y := inc hK x) (Tp x.1 x.2) rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1, x.2.1⟩, rfl⟩
  let b : ℝ := Real.pi / 2 / D
  have hb : 0 < b := by positivity
  let ang : C(X, ℝ) := ⟨fun x => Complex.arg (F x.1) / D, by
    refine Continuous.div_const (continuous_iff_continuousAt.2 fun x => ?_) _
    exact ContinuousAt.comp (f := fun x : X => F x.1) (Complex.continuousAt_arg (Or.inl (hXU x))) (hFc.comp continuous_subtype_val).continuousAt⟩
  have ha : ∀ x, ang x ∈ Set.Ioo (-b) b := fun x => by
    have h1 : |Complex.arg (F x.1)| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hXU x))
    refine Set.mem_Ioo.2 (abs_lt.1 ?_)
    show |Complex.arg (F x.1) / D| < Real.pi / 2 / D
    rw [abs_div, abs_of_pos hD0]
    exact div_lt_div_of_pos_right h1 hD0
  obtain ⟨φ0, p1, p2⟩ := ang.exists_extension_forall_mem_of_isClosedEmbedding ha ⟨0, by constructor <;> linarith⟩ je
  let N : ℝ := Fintype.card G
  have hN : 0 < N := by show (0 : ℝ) < Fintype.card G; exact_mod_cast Fintype.card_pos
  let φ : hF.M → ℝ := fun y => (∑ g : G, φ0 (g • y)) / N
  have φc : Continuous φ := (continuous_finsetSum _ fun g _ => φ0.continuous.comp (continuous_const_smul g)).div_const _
  have φb : ∀ y, |φ y| < b := fun y => by
    show |(∑ g : G, φ0 (g • y)) / N| < b
    rw [abs_div, abs_of_pos hN, div_lt_iff₀ hN]
    calc |∑ g : G, φ0 (g • y)| ≤ ∑ g : G, |φ0 (g • y)| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _g : G, b := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ => abs_lt.2 (p1 _)
      _ = b * N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have φg : ∀ (h : G) y, φ (h • y) = φ y := fun h y => by
    show (∑ g : G, φ0 (g • h • y)) / N = (∑ g : G, φ0 (g • y)) / N
    congr 1
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight h) fun g => φ0 (g • y)
  have φj : ∀ x : X, φ (j x) = Complex.arg (F x.1) / D := fun x => by
    have h1 : ∀ g : G, φ0 (g • j x) = Complex.arg (F x.1) / D := fun g => by
      let gx : X := ⟨g • x.1, K.smul_mem g x.2.1, by rw [hF.inv]; exact x.2.2⟩
      have h2 : g • j x = j gx := (hF.lam_eqv g ⟨x.1, hXU x⟩).symm
      rw [h2]
      have h3 := congrFun p2 gx
      change φ0 (j gx) = Complex.arg (F (g • x.1)) / D at h3
      rw [h3, hF.inv]
    show (∑ g : G, φ0 (g • j x)) / N = _
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hN.ne'
  have φD : ∀ y, |D * φ y| < Real.pi / 2 := fun y => by
    rw [abs_mul, abs_of_pos hD0]
    calc (D : ℝ) * |φ y| < D * b := mul_lt_mul_of_pos_left (φb y) hD0
      _ = Real.pi / 2 := by show (D : ℝ) * (Real.pi / 2 / D) = _; field_simp
  have Fsg : ∀ y : hF.M, F (Complex.exp ((φ y : ℂ) * Complex.I) • y.1) = Complex.exp (((D * φ y : ℝ) : ℂ) * Complex.I) := fun y => by
    rw [hF.hom, show F y.1 = 1 from y.2, mul_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have sgm : ∀ y : hF.M, Complex.exp ((φ y : ℂ) * Complex.I) • y.1 ∈ hF.U := fun y => by
    show 0 < (F (Complex.exp ((φ y : ℂ) * Complex.I) • y.1)).re
    rw [Fsg, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo (abs_lt.1 (φD y))
  have sgc : Continuous fun y : hF.M => Complex.exp ((φ y : ℂ) * Complex.I) • y.1 :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp φc).mul continuous_const)).smul continuous_subtype_val
  let sg : C(hF.M, hF.U) := ⟨fun y => ⟨Complex.exp ((φ y : ℂ) * Complex.I) • y.1, sgm y⟩, sgc.subtype_mk sgm⟩
  have sgg : ∀ (g : G) y, sg (g • y) = g • sg y := fun g y => Subtype.ext (by
    show Complex.exp ((φ (g • y) : ℂ) * Complex.I) • (g • y.1) = g • (Complex.exp ((φ y : ℂ) * Complex.I) • y.1)
    rw [φg, smul_comm g])
  have lsg : ∀ y, hF.lam (sg y) = y := fun y => Subtype.ext (by
    show ex D 0 (F (Complex.exp ((φ y : ℂ) * Complex.I) • y.1)) • (Complex.exp ((φ y : ℂ) * Complex.I) • y.1) = y.1
    rw [Fsg, ex_exp ((φD y).trans (by linarith [Real.pi_pos])), smul_smul, ← Complex.exp_add, mul_div_cancel_left₀ _ hD0.ne']
    rw [show ((-(φ y) : ℝ) : ℂ) * Complex.I + (φ y : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul])
  have sgj : ∀ x : X, (sg (j x)).1 = x.1 := fun x => by
    show Complex.exp ((φ (j x) : ℂ) * Complex.I) • (ex D 0 (F x.1) • x.1) = x.1
    have h1 : F x.1 = Complex.exp ((Complex.arg (F x.1) : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (F x.1)
      rw [x.2.2, Complex.ofReal_one, one_mul] at this; exact this.symm
    have h2 : |Complex.arg (F x.1)| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hXU x))
    have h3 : ex D 0 (F x.1) = Complex.exp (((-(Complex.arg (F x.1) / D) : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [h1]
      exact ex_exp (h2.trans (by linarith [Real.pi_pos]))
    rw [h3, φj, smul_smul, ← Complex.exp_add]
    rw [show ((Complex.arg (F x.1) / D : ℝ) : ℂ) * Complex.I + ((-(Complex.arg (F x.1) / D) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero, one_smul]
  let H : C(I × hF.M, hF.M) := ⟨fun p => hF.lam (HU (p.1, sg p.2)), hF.lam.continuous.comp (HU.continuous.comp (continuous_fst.prodMk (sg.continuous.comp continuous_snd)))⟩
  have H0 : ∀ t y, H (t, y) = hF.lam (HU (t, sg y)) := fun _ _ => rfl
  refine ⟨rng ▸ je.isClosed_range, H, fun y => ?_, fun y => ?_, ?_, fun g t y => ?_⟩
  · rw [H0, u0, lsg]
  · have h9 : hF.lam (inc hK ⟨(HU (1, sg y)).1, u1 (sg y)⟩) = H (1, y) := rfl
    exact ⟨_, h9⟩
  · rw [rng]
    rintro t _ ⟨x, rfl⟩
    rw [H0, u2 t _ (by rw [sgj]; exact x.2.1), lsg]
  · rw [H0, H0, sgg, u3, hF.lam_eqv]

end Lev

end PLF5

end
