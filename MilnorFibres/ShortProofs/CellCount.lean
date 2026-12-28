/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.InverseBranches

/-!
# Section 11, item 7: the inverse images of the cells for `S_3` and `m = 2`

PRINTED TEXT (Section 11, item 7): "The mirrors cut `S(V)` into cells. ... Already for `r = 1` these inverse images are in general smaller than the faces of the complex: for `S_3` and `m = 2` they give 48 vertices and 96 edges on the graph `Z_1`, and `CPF^{(2)}(S_3)` has 24 and 72."

HAND PROOF. In the coordinates of Example 1.3, `V` is `z_2 = conj z_1`, the reflections are `(z_1, z_2) ↦ (ξ z_2, ξ⁻¹ z_1)`, `ξ³ = 1`, and `q = (z_1⁴ + 2z_1z_2³, z_2⁴ + 2z_1³z_2)`. The unit circle of `V` is the set of the `(u, conj u)` with `|u| = 1`. Such a point is on a mirror if and only if `u⁶ = 1`. So the cells are 6 points and 6 open arcs.
(Fibres) Let `v = u²`. If `q(z) = (u, conj u)`, then `z_2 ≠ 0`, and with `t = z_1/z_2` one has `t⁴ + 2t = v(2t³+1)` and `z_2⁴ = conj u/(2t³+1)`; conversely such `t` and `z_2` give a point of the fibre. Here `2t³+1 ≠ 0`. So the fibre has `4·N` points, where `N` is the number of the roots of `t⁴ - 2vt³ + 2t - v`. If `v³ = 1`, this is `(t-v)³(t+v)`, so `N = 2` and the fibre has 8 points. If `v³ ≠ 1`, there is no double root: a double root `t` has `2t³+1 = 3vt²` and `t³+2 = 3v²t`, so `3t³(t³+2) = (2t³+1)²`, `(t³-1)² = 0`, `v = t` and `v³ = 1`. So `N = 4` and the fibre has 16 points. The 6 points give `6·8 = 48` vertices.
(Edges) The Jacobian determinant of `q` is `8(z_1³-z_2³)²`, and where it is zero, `q_1³ = q_2³`. `q` is homogeneous of degree 4 and has only the zero `0`, so it is proper. So `q` is a covering over `{w_1³ ≠ w_2³}`, which contains the open arcs. An arc is simply connected, so its inverse image is a product of the arc with a fibre of 16 points. The 6 arcs give `6·16 = 96` edges.

FIDELITY. `q`, `V`, the reflections are those of Example 1.3; `RankTwoEven.even_picture` proves that they are the map `q` of Theorem 1.2 for `S_3` and `m = 2` in coordinates. `SV` is the unit sphere of `V` for the form for which `⟨w,w⟩ = w_1w_2`. `pt a` is the point with `u = exp(πia/3)`. `cells` says: the points on mirrors are `pt j`, `j = 0,…,5`; each other point of `SV` is in exactly one of the arcs `{pt (j+s) : 0 < s < 1}`; the inverse image of the points on mirrors has 48 points; the inverse image of each of the 6 arcs is homeomorphic over the arc to 16 copies of it, so there are 96 edges in all. The numbers 24 and 72 of the complex are Example 1.3; the module CountsForSThree has all four numbers in one theorem. This is a statement on one object. No cited theorem.

Reader verdicts:
- `cells`: WEAKER, Section 11, item (7): Given: 48 points and 6 x 16 = 96 open arcs over the cells of S(V). Missing: the second half of the printed count, 24 vertices and 72 edges of CPF^(2)(S_3); that the explicit q is the map of Theorem 1.2 is not stated.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.CellCount
open Topology Set Filter
open scoped ComplexConjugate

section sheets
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]

/-- the inverse image of a simply connected embedded set under a covering with a finite fibre is a product -/
theorem sheets {f : E → X} {S : Set X} (hcov : IsCoveringMapOn f S) (hf : Continuous f) (c : C(A, X)) (hc : ∀ a, c a ∈ S) (hemb : IsEmbedding c) (a0 : A) {N : ℕ} (hN : 0 < N)
    (hcard : {z | f z = c a0}.ncard = N) : ∃ φ : Fin N × A ≃ₜ {z | ∃ a, f z = c a}, ∀ p, f (φ p) = c p.2 := by
  have hfin : Finite {z | f z = c a0} := (Set.finite_of_ncard_pos (by omega)).to_subtype
  let ε : {z | f z = c a0} ≃ Fin N := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hcard])
  -- the lift through a point
  have L : ∀ (z : E) (a : A), f z = c a → ∃! F : C(A, E), F a = z ∧ f ∘ F = c := fun z a h => hcov.existsUnique_continuousMap_lifts c h hc
  choose G hG hu using L
  let r : {z | ∃ a, f z = c a} → A := fun z => z.2.choose
  have hr : ∀ z, f z.1 = c (r z) := fun z => z.2.choose_spec
  have hrc : Continuous r := by
    rw [hemb.continuous_iff]
    have : c ∘ r = fun z => f z.1 := funext fun z => (hr z).symm
    rw [this]; exact hf.comp continuous_subtype_val
  have uq : ∀ (F F' : C(A, E)) (a : A), f ∘ F = c → f ∘ F' = c → F a = F' a → F = F' := fun F F' a h h' e =>
    (hu (F a) a (congrFun h a) F ⟨rfl, h⟩).trans (hu (F a) a (congrFun h a) F' ⟨e.symm, h'⟩).symm
  have lift_at : ∀ z a h, f ∘ G z a h = c := fun z a h => (hG z a h).2
  let back : {z | ∃ a, f z = c a} → {z | f z = c a0} := fun z => ⟨G z.1 (r z) (hr z) a0, congrFun (lift_at _ _ _) a0⟩
  let tt : Fin N × A → {z | ∃ a, f z = c a} := fun p => ⟨G (ε.symm p.1).1 a0 (ε.symm p.1).2 p.2, p.2, congrFun (lift_at _ _ _) p.2⟩
  have hto : ∀ p, f (tt p) = c p.2 := fun p => congrFun (lift_at _ _ _) p.2
  have hrt : ∀ p, r (tt p) = p.2 := fun p => hemb.injective ((hr _).symm.trans (hto p))
  refine ⟨{ toFun := tt, invFun := fun z => (ε (back z), r z), left_inv := fun p => ?_, right_inv := fun z => ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, hto⟩
  · refine Prod.ext ?_ (hrt p)
    show ε (back (tt p)) = p.1
    rw [← ε.apply_symm_apply p.1]
    refine congrArg ε (Subtype.ext ?_)
    show G _ _ _ a0 = _
    have e := uq (G (tt p).1 (r (tt p)) (hr _)) (G (ε.symm p.1).1 a0 (ε.symm p.1).2) p.2 (lift_at _ _ _) (lift_at _ _ _) (by
      have h1 := (hG (tt p).1 (r (tt p)) (hr _)).1
      conv_lhs => rw [← hrt p]
      exact h1)
    rw [e]
    simpa using (hG (ε.symm p.1).1 a0 (ε.symm p.1).2).1
  · refine Subtype.ext ?_
    show G (ε.symm (ε (back z))).1 a0 (ε.symm (ε (back z))).2 (r z) = z.1
    have e := uq (G (ε.symm (ε (back z))).1 a0 (ε.symm (ε (back z))).2) (G z.1 (r z) (hr z)) a0 (lift_at _ _ _) (lift_at _ _ _) (by
      rw [(hG _ a0 _).1, ε.symm_apply_apply])
    rw [e]; exact (hG z.1 (r z) (hr z)).1
  · exact continuous_prod_of_discrete_left.2 fun i => Continuous.subtype_mk (G (ε.symm i).1 a0 (ε.symm i).2).continuous _
  · suffices hb : IsLocallyConstant fun z => ε (back z) from hb.continuous.prodMk hrc
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z0 => ?_
    obtain ⟨e, he, hfe⟩ := hcov.isLocalHomeomorphOn z0.1 (by rw [mem_preimage, hr z0]; exact hc _)
    let g := G z0.1 (r z0) (hr z0)
    have hg : g (r z0) = z0.1 := (hG _ _ _).1
    have h1 : ∀ᶠ z in 𝓝 z0, z.1 ∈ e.source := continuous_subtype_val.continuousAt.eventually_mem (e.open_source.mem_nhds he)
    have h2 : ∀ᶠ z in 𝓝 z0, g (r z) ∈ e.source := (g.continuous.comp hrc).continuousAt.eventually_mem (e.open_source.mem_nhds (by
      show g (r z0) ∈ _; rw [hg]; exact he))
    filter_upwards [h1, h2] with z k1 k2
    refine congrArg ε (Subtype.ext ?_)
    have h3 : g (r z) = z.1 := e.injOn k2 k1 (by rw [← hfe, hr z]; exact congrFun (lift_at _ _ _) (r z))
    show G z.1 (r z) (hr z) a0 = g a0
    rw [uq (G z.1 (r z) (hr z)) g (r z) (lift_at _ _ _) (lift_at _ _ _) (by rw [(hG z.1 (r z) (hr z)).1, h3])]
end sheets

/-- the map `q` of Example 1.3 -/
def q (z : ℂ × ℂ) : ℂ × ℂ := (z.1 ^ 4 + 2 * (z.1 * z.2 ^ 3), z.2 ^ 4 + 2 * (z.1 ^ 3 * z.2))

/-- the unit circle of `V` -/
def SV : Set (ℂ × ℂ) := {w | w.2 = conj w.1 ∧ w.1 * w.2 = 1}

/-- the point `w` is fixed by a reflection -/
def OnMirror (w : ℂ × ℂ) : Prop := ∃ ξ : ℂ, ξ ^ 3 = 1 ∧ (ξ * w.2, ξ⁻¹ * w.1) = w

/-- the point of the unit circle of `V` with `u = exp(πia/3)` -/
def pt (a : ℝ) : ℂ × ℂ := (Complex.exp ((Real.pi * a / 3 : ℝ) * Complex.I), Complex.exp (-((Real.pi * a / 3 : ℝ) * Complex.I)))

theorem pt_mul (a : ℝ) : (pt a).1 * (pt a).2 = 1 := by rw [pt, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
theorem pt_mem (a : ℝ) : pt a ∈ SV := ⟨by
  show Complex.exp _ = conj (Complex.exp _)
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg], pt_mul a⟩

theorem pt_inj {a b : ℝ} (h : pt a = pt b) (h1 : |a - b| < 6) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h)
  have h2 : (Real.pi * a / 3 : ℝ) = Real.pi * b / 3 + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h3 : a - b = 6 * n := by
    have := Real.pi_pos.ne'
    field_simp at h2; linarith
  have h4 : n = 0 := by
    rw [h3, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6)] at h1
    have : |(n : ℝ)| < 1 := by linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rw [h4] at h3; push_cast at h3; linarith

theorem pt_cont : Continuous pt := by unfold pt; fun_prop

theorem pt_pow (a : ℝ) : (pt a).1 ^ 6 = Complex.exp ((a : ℂ) * (2 * Real.pi * Complex.I)) := by
  rw [pt, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem pow_six {a : ℝ} : (pt a).1 ^ 6 = 1 ↔ ∃ n : ℤ, a = n := by
  rw [pt_pow, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have h1 := mul_right_cancel₀ Complex.two_pi_I_ne_zero h
  exact_mod_cast h1

theorem ex_pt {w : ℂ × ℂ} (hw : w ∈ SV) : ∃ a : ℝ, 0 ≤ a ∧ a < 6 ∧ w = pt a := by
  have h1 : ‖w.1‖ = 1 := by
    have h := hw.2
    rw [hw.1, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    have h' : ‖w.1‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg w.1]
  have h2 : ∀ a : ℝ, w.1 = (pt a).1 → w = pt a := fun a h => Prod.ext h (by rw [hw.1, h, (pt_mem a).1])
  have h3 : w.1 = Complex.exp ((Complex.arg w.1 : ℝ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I w.1
    rw [h1] at this; simpa using this.symm
  have hp := Real.pi_pos
  have h4 := Complex.neg_pi_lt_arg w.1
  have h5 := Complex.arg_le_pi w.1
  by_cases h0 : 0 ≤ Complex.arg w.1
  · refine ⟨3 * Complex.arg w.1 / Real.pi, by positivity, ?_, h2 _ ?_⟩
    · rw [div_lt_iff₀ hp]; linarith
    · rw [pt]; show _ = Complex.exp _
      rw [show Real.pi * (3 * Complex.arg w.1 / Real.pi) / 3 = Complex.arg w.1 by field_simp]; exact h3
  · refine ⟨3 * Complex.arg w.1 / Real.pi + 6, ?_, ?_, h2 _ ?_⟩
    · have : -3 < 3 * Complex.arg w.1 / Real.pi := by rw [lt_div_iff₀ hp]; linarith
      linarith
    · have : 3 * Complex.arg w.1 / Real.pi < 0 := div_neg_of_neg_of_pos (by linarith) hp
      linarith
    · rw [pt]; show _ = Complex.exp _
      rw [show Real.pi * (3 * Complex.arg w.1 / Real.pi + 6) / 3 = Complex.arg w.1 + 2 * Real.pi by field_simp; ring]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact h3

theorem mirror_iff {w : ℂ × ℂ} (hw : w ∈ SV) : OnMirror w ↔ w.1 ^ 6 = 1 := by
  have h2 := hw.2
  constructor
  · rintro ⟨ξ, h1, h⟩
    have h3 : ξ * w.2 = w.1 := congrArg Prod.fst h
    have h4 : w.1 ^ 2 = ξ := by linear_combination (-w.1) * h3 + ξ * h2
    rw [show w.1 ^ 6 = (w.1 ^ 2) ^ 3 by ring, h4, h1]
  · intro h
    have h0 : w.1 ≠ 0 := left_ne_zero_of_mul_eq_one h2
    refine ⟨w.1 ^ 2, by rw [← h]; ring, Prod.ext ?_ ?_⟩
    · show w.1 ^ 2 * w.2 = w.1; linear_combination w.1 * h2
    · show (w.1 ^ 2)⁻¹ * w.1 = w.2; field_simp; linear_combination -h2

/-- the number of the points of a fibre -/
theorem fibre {u c : ℂ} (huc : u * c = 1) {T : Finset ℂ} (hT : ∀ t, t ∈ T ↔ t ^ 4 + 2 * t = u ^ 2 * (2 * t ^ 3 + 1)) : {z | q z = (u, c)}.ncard = 4 * T.card := by
  classical
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huc
  have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one huc
  have ht0 : ∀ t ∈ T, 2 * t ^ 3 + 1 ≠ 0 := fun t ht h => by
    have h1 := (hT t).1 ht
    rw [h, mul_zero] at h1
    have h2 : t = 0 ∨ t ^ 3 + 2 = 0 := mul_eq_zero.1 (by linear_combination h1)
    rcases h2 with h2 | h2
    · rw [h2] at h; norm_num at h
    · have : (3 : ℂ) = 0 := by linear_combination 2 * h2 - h
      norm_num at this
  let R : ℂ → Finset ℂ := fun t => (Polynomial.nthRoots 4 (c / (2 * t ^ 3 + 1))).toFinset
  have hR : ∀ t y, y ∈ R t ↔ y ^ 4 = c / (2 * t ^ 3 + 1) := fun t y => by rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by norm_num)]
  have hRc : ∀ t ∈ T, (R t).card = 4 := fun t ht => by
    have hp := Complex.isPrimitiveRoot_exp 4 (by norm_num)
    have h1 : c / (2 * t ^ 3 + 1) ≠ 0 := div_ne_zero hc0 (ht0 t ht)
    rw [Multiset.toFinset_card_of_nodup (hp.nthRoots_nodup h1), hp.card_nthRoots, if_pos]
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (c / (2 * t ^ 3 + 1)) (n := 4) (by norm_num)
    exact ⟨y, hy⟩
  let g : (Σ _ : ℂ, ℂ) → ℂ × ℂ := fun p => (p.1 * p.2, p.2)
  have hset : {z | q z = (u, c)} = ((T.sigma R).image g : Finset (ℂ × ℂ)) := by
    ext z
    rw [mem_setOf_eq, Finset.mem_coe, Finset.mem_image]
    constructor
    · intro h
      have h1 : z.1 ^ 4 + 2 * (z.1 * z.2 ^ 3) = u := congrArg Prod.fst h
      have h2 : z.2 ^ 4 + 2 * (z.1 ^ 3 * z.2) = c := congrArg Prod.snd h
      have hz : z.2 ≠ 0 := fun h0 => hc0 (by rw [← h2, h0]; ring)
      have e1 : z.2 ^ 4 * ((z.1 / z.2) ^ 4 + 2 * (z.1 / z.2)) = u := by rw [← h1]; field_simp
      have e2 : z.2 ^ 4 * (2 * (z.1 / z.2) ^ 3 + 1) = c := by rw [← h2]; field_simp; ring
      have e3 : 2 * (z.1 / z.2) ^ 3 + 1 ≠ 0 := fun h0 => hc0 (by rw [← e2, h0, mul_zero])
      refine ⟨⟨z.1 / z.2, z.2⟩, Finset.mem_sigma.2 ⟨(hT _).2 (mul_left_cancel₀ (pow_ne_zero 4 hz) ?_), (hR _ _).2 (by rw [eq_div_iff e3, e2])⟩, Prod.ext (div_mul_cancel₀ _ hz) rfl⟩
      linear_combination e1 - u ^ 2 * e2 - u * huc
    · rintro ⟨⟨t, y⟩, h, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 h
      have h3 := (hT t).1 h1
      have h4 : y ^ 4 * (2 * t ^ 3 + 1) = c := by rw [(hR _ _).1 h2, div_mul_cancel₀ _ (ht0 t h1)]
      refine Prod.ext ?_ ?_
      · show (t * y) ^ 4 + 2 * (t * y * y ^ 3) = u
        linear_combination y ^ 4 * h3 + u ^ 2 * h4 + u * huc
      · show y ^ 4 + 2 * ((t * y) ^ 3 * y) = c
        linear_combination h4
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injOn, Finset.card_sigma, Finset.sum_congr rfl hRc, Finset.sum_const, smul_eq_mul, mul_comm]
  rintro ⟨t, y⟩ h ⟨t', y'⟩ h' e
  have hy : y ≠ 0 := fun h0 => by
    have h1 := Finset.mem_sigma.1 h
    have h2 := (hR _ _).1 h1.2
    rw [h0, zero_pow (by norm_num)] at h2
    exact div_ne_zero hc0 (ht0 t h1.1) h2.symm
  obtain rfl : y = y' := congrArg Prod.snd e
  obtain rfl : t = t' := mul_right_cancel₀ hy (congrArg Prod.fst e)
  rfl

theorem fibre_mirror {u c : ℂ} (huc : u * c = 1) (h6 : u ^ 6 = 1) : {z | q z = (u, c)}.ncard = 8 := by
  classical
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huc
  have h2 : u ^ 2 ≠ -u ^ 2 := fun h => pow_ne_zero 2 hu0 (by linear_combination h / 2)
  rw [fibre huc (T := {u ^ 2, -u ^ 2}) fun t => ?_, Finset.card_pair h2]
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · linear_combination (-u ^ 2) * h6
    · linear_combination (3 * u ^ 2) * h6
  · intro h
    have h3 : (t - u ^ 2) ^ 3 * (t + u ^ 2) = 0 := by linear_combination h + (2 * t - u ^ 2) * h6
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h4))
    · exact Or.inr (eq_neg_of_add_eq_zero_left h4)

theorem fibre_regular {u c : ℂ} (huc : u * c = 1) (h6 : u ^ 6 ≠ 1) : {z | q z = (u, c)}.ncard = 16 := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ 4 + (Polynomial.C (-2 * u ^ 2) * Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C (-u ^ 2))
  have hd : p.natDegree = 4 := by simp only [p]; compute_degree!
  have hp0 : p ≠ 0 := fun h => by rw [h] at hd; simp at hd
  have hev : ∀ t, p.eval t = t ^ 4 + 2 * t - u ^ 2 * (2 * t ^ 3 + 1) := fun t => by simp [p]; ring
  have hder : ∀ t, p.derivative.eval t = 4 * t ^ 3 - 6 * u ^ 2 * t ^ 2 + 2 := fun t => by simp [p, Polynomial.derivative_pow]; ring
  have hnd : p.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun t => by
    rw [Polynomial.count_roots]
    by_contra h
    obtain ⟨h1, h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).1 (not_le.1 h)
    rw [Polynomial.IsRoot.def, hev] at h1
    rw [Polynomial.IsRoot.def, hder] at h2
    have ht : t ≠ 0 := fun h0 => by rw [h0] at h2; norm_num at h2
    have e1 : 2 * t ^ 3 + 1 = 3 * u ^ 2 * t ^ 2 := by linear_combination h2 / 2
    have e2 : t ^ 3 + 2 = 3 * u ^ 4 * t := mul_left_cancel₀ ht (by linear_combination h1 + u ^ 2 * e1)
    have e3 : (t ^ 3 - 1) ^ 2 = 0 := by linear_combination (2 * t ^ 3 + 1 + 3 * u ^ 2 * t ^ 2) * e1 - 3 * t ^ 3 * e2
    have e4 : t ^ 3 = 1 := sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e3)
    have e5 : u ^ 2 * t ^ 2 = 1 := by linear_combination -e1 / 3 + 2 / 3 * e4
    have e6 : u ^ 2 = t := by linear_combination t * e5 - u ^ 2 * e4
    exact h6 (by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, e6, e4])
  have hc : p.roots.toFinset.card = 4 := by rw [Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd]
  rw [fibre huc (T := p.roots.toFinset) fun t => ?_, hc]
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, hev, sub_eq_zero]

theorem q_smooth : ContDiff ℂ 2 q := by unfold q; fun_prop

theorem q_der (z v : ℂ × ℂ) (h : fderiv ℂ q z v = 0) : 8 * (z.1 ^ 3 - z.2 ^ 3) ^ 2 * v.1 = 0 ∧ 8 * (z.1 ^ 3 - z.2 ^ 3) ^ 2 * v.2 = 0 := by
  have ha : HasFDerivAt (fun z : ℂ × ℂ => z.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) z := hasFDerivAt_fst
  have hb : HasFDerivAt (fun z : ℂ × ℂ => z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) z := hasFDerivAt_snd
  have h1 := ((ha.pow 4).add ((ha.mul (hb.pow 3)).const_mul 2)).prodMk ((hb.pow 4).add (((ha.pow 3).mul hb).const_mul 2))
  have h2 : fderiv ℂ q z = _ := h1.fderiv
  rw [h2] at h
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp at e1 e2
  constructor
  · linear_combination (4 * z.2 ^ 3 + 2 * z.1 ^ 3) * e1 - 6 * z.1 * z.2 ^ 2 * e2
  · linear_combination (4 * z.1 ^ 3 + 2 * z.2 ^ 3) * e2 - 6 * z.1 ^ 2 * z.2 * e1

theorem q_smul (c : ℂ) (z : ℂ × ℂ) : q (c • z) = c ^ 4 • q z := Prod.ext (by simp [q]; ring) (by simp [q]; ring)

theorem q_zero {z : ℂ × ℂ} (h : q z = 0) : z = 0 := by
  have h1 : z.1 ^ 4 + 2 * (z.1 * z.2 ^ 3) = 0 := congrArg Prod.fst h
  have h2 : z.2 ^ 4 + 2 * (z.1 ^ 3 * z.2) = 0 := congrArg Prod.snd h
  by_cases h3 : z.1 = 0
  · rw [h3] at h2
    exact Prod.ext h3 (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (by linear_combination h2))
  · by_cases h4 : z.2 = 0
    · rw [h4] at h1
      exact absurd (pow_eq_zero_iff (n := 4) (by norm_num) |>.1 (by linear_combination h1)) h3
    · have e1 : z.1 ^ 3 + 2 * z.2 ^ 3 = 0 := mul_left_cancel₀ h3 (by linear_combination h1)
      have e2 : z.2 ^ 3 + 2 * z.1 ^ 3 = 0 := mul_left_cancel₀ h4 (by linear_combination h2)
      exact absurd (pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linear_combination (2 * e2 - e1) / 3)) h3

theorem q_proper : IsProperMap q := by
  have hc : Continuous q := q_smooth.continuous
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).exists_isMinOn (NormedSpace.sphere_nonempty.2 zero_le_one) hc.norm.continuousOn
  have hδ : 0 < ‖q z0‖ := norm_pos_iff.2 fun h => by
    have := q_zero h
    rw [this] at hz0; simp at hz0
  have hb : ∀ z, ‖q z0‖ * ‖z‖ ^ 4 ≤ ‖q z‖ := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      have h1 : ((‖z‖⁻¹ : ℝ) : ℂ) • z ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h2 : ‖q z0‖ ≤ ‖q (((‖z‖⁻¹ : ℝ) : ℂ) • z)‖ := hmin h1
      rw [q_smul, norm_smul, norm_pow, Complex.norm_real, norm_inv, norm_norm, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h2
      exact h2
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨hc, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono hb ?_
  exact ((tendsto_pow_atTop (by norm_num)).comp tendsto_norm_cobounded_atTop).const_mul_atTop hδ

/-- the values where `q` is not regular -/
def Bad : Set (ℂ × ℂ) := {w | w.1 ^ 3 = w.2 ^ 3}

theorem q_cover : IsCoveringMapOn q Badᶜ := InverseBranches.covering q_smooth (fun z hz v hv => by
  have h0 : z.1 ^ 3 - z.2 ^ 3 ≠ 0 := fun h => hz (by
    show (z.1 ^ 4 + 2 * (z.1 * z.2 ^ 3)) ^ 3 = (z.2 ^ 4 + 2 * (z.1 ^ 3 * z.2)) ^ 3
    have h' : z.1 ^ 3 = z.2 ^ 3 := sub_eq_zero.1 h
    have e1 : z.1 ^ 4 + 2 * (z.1 * z.2 ^ 3) = 3 * z.1 ^ 3 * z.1 := by rw [← h']; ring
    have e2 : z.2 ^ 4 + 2 * (z.1 ^ 3 * z.2) = 3 * z.1 ^ 3 * z.2 := by rw [h']; ring
    rw [e1, e2, mul_pow (3 * z.1 ^ 3) z.1, mul_pow (3 * z.1 ^ 3) z.2, h'])
  have h8 : 8 * (z.1 ^ 3 - z.2 ^ 3) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 h0)
  obtain ⟨h1, h2⟩ := q_der z v hv
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_left h8) ((mul_eq_zero.1 h2).resolve_left h8)) q_proper

theorem not_bad {a : ℝ} (h : (pt a).1 ^ 6 ≠ 1) : pt a ∈ Badᶜ := fun h1 => h (by
  have h1' : (pt a).1 ^ 3 = (pt a).2 ^ 3 := h1
  have h2 := pt_mul a
  calc (pt a).1 ^ 6 = (pt a).1 ^ 3 * (pt a).1 ^ 3 := by ring
    _ = ((pt a).1 * (pt a).2) ^ 3 := by rw [mul_pow, ← h1']
    _ = 1 := by rw [h2, one_pow])

theorem arc_reg (j : Fin 6) (s : Ioo (0 : ℝ) 1) : (pt (j + s)).1 ^ 6 ≠ 1 := fun h => by
  obtain ⟨n, hn⟩ := pow_six.1 h
  have h1 := s.2.1; have h2 := s.2.2
  have h3 : ((j : ℕ) : ℝ) < n := by linarith
  have h4 : (n : ℝ) < (j : ℕ) + 1 := by linarith
  have h3' : ((j : ℕ) : ℤ) < n := by exact_mod_cast h3
  have h4' : n < ((j : ℕ) : ℤ) + 1 := by exact_mod_cast h4
  omega

/-- **Section 11, item 7.** The cells of the unit circle of `V`, 48 vertices over the 6 points on mirrors, and 16 edges over each of the 6 arcs. -/
theorem cells :
    -- the cells: 6 points on mirrors and 6 open arcs
    (∀ w ∈ SV, OnMirror w ↔ ∃ j : Fin 6, w = pt j) ∧ Function.Injective (fun j : Fin 6 => pt j) ∧
    (∀ w ∈ SV, ¬OnMirror w → ∃! p : Fin 6 × Ioo (0 : ℝ) 1, w = pt (p.1 + p.2)) ∧ (∀ (j : Fin 6) (s : Ioo (0 : ℝ) 1), pt (j + s) ∈ SV ∧ ¬OnMirror (pt (j + s))) ∧
    -- the vertices
    {z | q z ∈ SV ∧ OnMirror (q z)}.ncard = 48 ∧
    -- the edges
    ∀ j : Fin 6, ∃ φ : Fin 16 × Ioo (0 : ℝ) 1 ≃ₜ {z | ∃ s : Ioo (0 : ℝ) 1, q z = pt (j + s)}, ∀ p, q (φ p) = pt (j + p.2) := by
  classical
  have hjb : ∀ j : Fin 6, ((j : ℕ) : ℝ) ≤ 5 := fun j => by exact_mod_cast (by omega : (j : ℕ) ≤ 5)
  have hj0 : ∀ j : Fin 6, (0 : ℝ) ≤ ((j : ℕ) : ℝ) := fun j => Nat.cast_nonneg _
  have hA : ∀ w ∈ SV, OnMirror w ↔ ∃ j : Fin 6, w = pt j := fun w hw => by
    rw [mirror_iff hw]
    constructor
    · intro h
      obtain ⟨a, h0, h1, rfl⟩ := ex_pt hw
      obtain ⟨n, rfl⟩ := pow_six.1 h
      have h0' : 0 ≤ n := by exact_mod_cast h0
      have h1' : n < 6 := by exact_mod_cast h1
      refine ⟨⟨n.toNat, by omega⟩, congrArg pt ?_⟩
      show (n : ℝ) = ((n.toNat : ℕ) : ℝ)
      exact_mod_cast (Int.toNat_of_nonneg h0').symm
    · rintro ⟨j, rfl⟩
      exact pow_six.2 ⟨(j : ℕ), by push_cast; rfl⟩
  have hinj : Function.Injective (fun j : Fin 6 => pt j) := fun i j h => by
    have := pt_inj h (abs_lt.2 ⟨by linarith [hjb i, hjb j, hj0 i, hj0 j], by linarith [hjb i, hjb j, hj0 i, hj0 j]⟩)
    exact Fin.ext (by exact_mod_cast this)
  refine ⟨hA, hinj, fun w hw h => ?_, fun j s => ⟨pt_mem _, fun h => arc_reg j s ((mirror_iff (pt_mem _)).1 h)⟩, ?_, fun j => ?_⟩
  · obtain ⟨a, h0, h1, rfl⟩ := ex_pt hw
    rw [mirror_iff hw] at h
    have hfl : ⌊a⌋₊ < 6 := (Nat.floor_lt h0).2 (by exact_mod_cast h1)
    have h2 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le h0
    have h3 : (⌊a⌋₊ : ℝ) ≠ a := fun e => h (pow_six.2 ⟨(⌊a⌋₊ : ℤ), by rw [Int.cast_natCast]; exact e.symm⟩)
    have h4 := Nat.lt_floor_add_one a
    refine ⟨(⟨⌊a⌋₊, hfl⟩, ⟨a - ⌊a⌋₊, sub_pos.2 (lt_of_le_of_ne h2 h3), by linarith⟩), congrArg pt (by show a = (⌊a⌋₊ : ℝ) + (a - ⌊a⌋₊); ring), ?_⟩
    rintro ⟨j, s⟩ e
    have hs1 := s.2.1; have hs2 := s.2.2
    have e1 : a = (j : ℕ) + s.1 := pt_inj e (abs_lt.2 ⟨by linarith [hjb j, hj0 j], by linarith [hjb j, hj0 j]⟩)
    have e2 : ⌊a⌋₊ = (j : ℕ) := (Nat.floor_eq_iff h0).2 ⟨by linarith, by linarith⟩
    refine Prod.ext (Fin.ext e2.symm) (Subtype.ext ?_)
    show s.1 = a - ⌊a⌋₊
    rw [e2]; linarith
  · have hset : {z | q z ∈ SV ∧ OnMirror (q z)} = ⋃ j ∈ (Finset.univ : Finset (Fin 6)), {z | q z = pt j} := by
      ext z
      simp only [mem_setOf_eq, mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact (hA _ h1).1 h2
      · rintro ⟨j, h⟩; rw [h]; exact ⟨pt_mem _, (hA _ (pt_mem _)).2 ⟨j, rfl⟩⟩
    have h8 : ∀ j : Fin 6, {z | q z = pt j}.ncard = 8 := fun j => fibre_mirror (pt_mul j) (pow_six.2 ⟨(j : ℕ), by push_cast; rfl⟩)
    have hfin : ∀ j : Fin 6, {z | q z = pt j}.Finite := fun j => Set.finite_of_ncard_pos (by rw [h8 j]; norm_num)
    have hF : (⋃ j ∈ (Finset.univ : Finset (Fin 6)), {z | q z = pt j}) = ((Finset.univ.biUnion fun j => (hfin j).toFinset : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
      ext z; simp
    rw [hset, hF, Set.ncard_coe_finset, Finset.card_biUnion fun i _ j _ hij => Finset.disjoint_left.2 fun z h1 h2 => hij (hinj (by
      rw [Set.Finite.mem_toFinset] at h1 h2; exact h1.symm.trans h2))]
    rw [Finset.sum_congr rfl fun j _ => (Set.ncard_eq_toFinset_card _ (hfin j)).symm.trans (h8 j)]
    simp
  · haveI : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num⟩
    haveI : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
    let c : C(Ioo (0 : ℝ) 1, ℂ × ℂ) := ⟨fun s => pt (j + s), pt_cont.comp (continuous_const.add continuous_subtype_val)⟩
    have hemb : IsEmbedding c := by
      let c' : Icc (0 : ℝ) 1 → ℂ × ℂ := fun s => pt (j + s)
      have h1 : IsClosedEmbedding c' := (pt_cont.comp (continuous_const.add continuous_subtype_val) : Continuous c').isClosedEmbedding fun s t h => by
        have h2 := pt_inj h (abs_lt.2 ⟨by linarith [s.2.1, s.2.2, t.2.1, t.2.2], by linarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩)
        exact Subtype.ext (by linarith)
      exact h1.isEmbedding.comp (IsEmbedding.inclusion Ioo_subset_Icc_self)
    obtain ⟨φ, hφ⟩ := sheets (f := q) q_cover q_smooth.continuous c (fun s => not_bad (arc_reg j s)) hemb ⟨1 / 2, by norm_num⟩ (N := 16) (by norm_num)
      (fibre_regular (pt_mul _) (arc_reg j ⟨1 / 2, by norm_num⟩))
    exact ⟨φ, hφ⟩
end MilnorFibres.CellCount
end
#print axioms MilnorFibres.CellCount.cells
