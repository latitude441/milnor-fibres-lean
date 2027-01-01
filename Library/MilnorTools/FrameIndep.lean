/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ScalOfComm

@[expose] public section

/-!
# A real form of the solutions is unique up to a complex factor

HAND PROOF. A real form `F` gives at each regular point `e` the real span of a frame of solutions of
the system near `e`; it is locally constant along solutions, and it is invariant under `W`.

(1) `along`: if a function is a solution on a convex open set without mirrors and is in `F` at one
regular point of it, then it is in `F` at each other. Near each point `F` is the real span of one
frame, and a relation with real coefficients on a part of a convex box holds on all of it, by
analytic continuation. So membership is locally constant, and the set is connected. (2)
`frame_indep`: the functions of a frame are linearly independent near the point, because their
derivatives are.

(3) `lin`: let `S` be a real subspace of `ℂ^B` with `S ∩ i S = 0` and `S + i S = ℂ^B` that is kept
by the transvections `T_k(v) = v + i (∑_l d_kl v_l) e_k`, with `d_kl > 0` on the edges. Since `T_k v
- v` is in `S` and is a multiple of `e_k`, there is for each `k` a number `κ_k ≠ 0` with `κ_k e_k ∈
S`; it is unique up to a real factor, as `S ∩ i S = 0`. The transvection `T_j` on `κ_k e_k` shows
that `i d_jk κ_k` is a real multiple of `κ_j` for neighbours. So along the connected diagram the
`κ_k` are real multiples of `c u_k`, with one `c` and with `u_k = 1` or `i` by the colour. Hence `S`
is `c` times the real span of the vectors `u_k e_k`.

(4) `to_RF`: at a point of the tube each solution is one combination of the edge basis, so `F` is
there a subspace `S` as in (3); it is kept by the transvections, because the invariance under `W`
and (1) carry the solutions around a wall. By (3) it is `c` times the standard real form, first at
one point, then on the tube by (1), and everywhere by the invariance under `W` (`inv_iff`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. Part (4) needs `W` irreducible of rank at least `2`, and has the edge basis and its
transition numbers as hypotheses.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLRFUNIQ

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLHREAL

section Un

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs}

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "Tb" => OBEDGE.tube M

/-- a point that is on no mirror is a regular point -/
theorem reg_of {z : B → ℂ} (h : ∀ b ∈ PR cs, pr M b z ≠ 0) : ∃ e : Reg cs, vc cs e.1 = z := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  refine ⟨⟨toVC cs (x, y), fun t ht he => ?_⟩, ptt_vc cs x y⟩
  obtain ⟨w, i, rfl⟩ := ht
  rw [smul_toVC] at he
  have h1 := (toVC cs).injective he
  have key : ∀ v, σ (w * cs.simple i * w⁻¹) v = v → gf (σ w (simpleRoot i)) v = 0 := fun v hv => by
    rw [F16.Glue.geometricRepresentation_conj_apply] at hv
    have h3 : (2 * gf (σ w (simpleRoot i)) v) • σ w (simpleRoot i) = 0 := by
      have := sub_eq_self.1 hv; exact this
    rcases smul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd h4 (F16.Glue.root_ne_zero cs ⟨w, i, rfl⟩)
  have hx := key x (congrArg Prod.fst h1)
  have hy := key y (congrArg Prod.snd h1)
  have h2 : pr M (σ w (simpleRoot i)) (ptt x y) = 0 := by rw [pr_ptt, hx, hy]; simp
  refine h _ (pb_mem cs ⟨w, i, rfl⟩) ?_
  rcases pb_or (σ w (simpleRoot i)) with h3 | h3
  · rw [h3, h2]
  · rw [h3, pr_neg, h2, neg_zero]

variable {F : Reg cs → Set ((B → ℂ) → ℂ)}

theorem mem_congr (hF : CLMAXI.IsRealForm cs χ F) {e : Reg cs} {f g : (B → ℂ) → ℂ} (h : f =ᶠ[𝓝 (vc cs e.1)] g) (hf : f ∈ F e) : g ∈ F e := by
  obtain ⟨Q, -, hQ⟩ := hF.1 e
  obtain ⟨c, hc⟩ := (hQ.self_of_nhds f).1 hf
  exact (hQ.self_of_nhds g).2 ⟨c, by filter_upwards [h, hc] with z h1 h2; rw [← h1, h2]⟩

theorem mem_sol (hF : CLMAXI.IsRealForm cs χ F) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ F e) : IsSol cs χ f (vc cs e.1) := by
  obtain ⟨Q, ⟨h1, -⟩, hQ⟩ := hF.1 e
  obtain ⟨c, hc⟩ := (hQ.self_of_nhds f).1 hf
  exact CLSOL.isSol_congr cs χ (hc.mono fun z hz => hz.symm) (sol_sum cs χ Finset.univ h1 fun i => (c i : ℂ))

theorem vc_cont : Continuous fun e : Reg cs => vc cs e.1 := (vcH cs).continuous.comp continuous_subtype_val

theorem vc_nhds (e : Reg cs) {P : Reg cs → Prop} (h : ∀ᶠ e' in 𝓝 e, P e') : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ e' : Reg cs, vc cs e'.1 = z → P e' := by
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨V, hV, hVP⟩ := h
  have t3 : Tendsto (vcH cs).symm (𝓝 (vc cs e.1)) (𝓝 e.1) := by
    have := (vcH cs).symm.continuous.tendsto (vcH cs e.1)
    rwa [Homeomorph.symm_apply_apply] at this
  filter_upwards [t3 hV] with z hz e' he'
  refine hVP ?_
  show e'.1 ∈ V
  have : (vcH cs).symm z = e'.1 := by rw [← he', ← vcH_apply, Homeomorph.symm_apply_apply]
  rw [← this]; exact hz

/-- **a real form is constant along a solution on a convex set** -/
theorem along (hF : CLMAXI.IsRealForm cs χ F) {O : Set (B → ℂ)} (hO : IsOpen O) (hOc : Convex ℝ O) (hm : CLSOL.NoMirror cs O) {f : (B → ℂ) → ℂ} (hf : ∀ z ∈ O, IsSol cs χ f z) {e e' : Reg cs} (he : vc cs e.1 ∈ O) (he' : vc cs e'.1 ∈ O)
    (h : f ∈ F e) : f ∈ F e' := by
  let P : (B → ℂ) → Prop := fun z => ∀ e : Reg cs, vc cs e.1 = z → f ∈ F e
  have hloc : ∀ z ∈ O, ∀ᶠ z' in 𝓝 z, (P z' ↔ P z) := fun z hz => by
    obtain ⟨a, rfl⟩ := reg_of cs ((noM_iff cs).1 hm z hz)
    obtain ⟨Q, ⟨h1, -⟩, hQ⟩ := hF.1 a
    have h2 := vc_nhds cs a hQ
    have h3 : ∀ᶠ z in 𝓝 (vc cs a.1), ∀ i, IsSol cs χ (fun z => Q z i) z := eventually_all.2 fun i => by
      have h4 := (isSol_iff cs χ).1 (h1 i)
      filter_upwards [(h1 i).1.eventually_analyticAt, (h1 i).2.eventually_nhds] with z h5 h6 using ⟨h5, h6⟩
    obtain ⟨r, hr, hrs⟩ := ex_Bx (h2.and (h3.and (hO.eventually_mem hz)))
    have key : ∀ b b' : Reg cs, vc cs b.1 ∈ Bx (vc cs a.1) r → vc cs b'.1 ∈ Bx (vc cs a.1) r → f ∈ F b → f ∈ F b' := fun b b' hb hb' hfb => by
      obtain ⟨c, hc⟩ := ((hrs hb).1 b rfl f).1 hfb
      refine ((hrs hb').1 b' rfl f).2 ⟨c, ?_⟩
      have h5 := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Bx (vc cs a.1) r) (f := f) (g := fun z => ∑ i, (c i : ℂ) * Q z i) (fun z hz => (hf z (hrs hz).2.2).1)
        (fun z hz => (sol_sum cs χ Finset.univ (fun i => (hrs hz).2.1 i) fun i => (c i : ℂ)).1) (convex_Bx _ _).isPreconnected hb hc
      filter_upwards [(isOpen_Bx _ _).mem_nhds hb'] with z hz using h5 hz
    filter_upwards [(isOpen_Bx _ _).mem_nhds (mem_Bx (vc cs a.1) hr)] with z' hz'
    obtain ⟨b, rfl⟩ := reg_of cs ((noM_iff cs).1 hm z' (hrs hz').2.2)
    have hinj : ∀ b b' : Reg cs, vc cs b'.1 = vc cs b.1 → b' = b := fun b b' h => Subtype.ext (vc_inj cs h)
    constructor
    · intro hP a' ha'
      rw [hinj _ _ ha']; exact key b a hz' (mem_Bx _ hr) (hP b rfl)
    · intro hP b' hb'
      rw [hinj _ _ hb']; exact key a b (mem_Bx _ hr) hz' (hP a rfl)
  have hconst : ∀ z ∈ O, ∀ z' ∈ O, P z → P z' := fun z hz z' hz' hP => by
    by_contra hn
    have hU : IsOpen {z | z ∈ O ∧ P z} := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [hloc y hy.1, hO.mem_nhds hy.1] with w h1 h2 using ⟨h2, h1.2 hy.2⟩
    have hV : IsOpen {z | z ∈ O ∧ ¬P z} := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [hloc y hy.1, hO.mem_nhds hy.1] with w h1 h2 using ⟨h2, fun h => hy.2 (h1.1 h)⟩
    obtain ⟨y, -, h1, h2⟩ := hOc.isPreconnected _ _ hU hV (fun y hy => by by_cases h : P y; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩) ⟨z, hz, hz, hP⟩ ⟨z', hz', hz', hn⟩
    exact h2.2 h1.2
  exact hconst _ he _ he' (fun a ha => by rw [show a = e from Subtype.ext (vc_inj cs ha)]; exact h) e' rfl

/-- invariance under `W`, both directions -/
theorem inv_iff (hF : CLMAXI.IsRealForm cs χ F) (w : W) (e : Reg cs) (f : (B → ℂ) → ℂ) : f ∈ F (w • e) ↔ (fun z => f (wC cs w z)) ∈ F e := by
  constructor
  · intro h
    exact hF.2 w e f _ h (Eventually.of_forall fun e' => by rw [wC_vc])
  · intro h
    have h1 : (fun z => f (wC cs w z)) ∈ F (w⁻¹ • (w • e)) := by rwa [inv_smul_smul]
    exact hF.2 w⁻¹ (w • e) _ f h1 (Eventually.of_forall fun e' => by rw [← wC_vc, wC_inv'])

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ}

/-- a real subspace of `ℂ^B` with `F ∩ iF = 0` that spans, and is kept by the transvections `T_k = 1 + i d_k(·) e_k`: it is `c` times the real span of the vectors `u_j e_j` -/
theorem lin (hM : IsIrreducible M) (D : TD cs χ p d) (hpos : ∀ j k, 3 ≤ M j k → 0 < d j k) (h2 : 2 ≤ Fintype.card B) (S : Submodule ℝ (B → ℂ)) (h0 : ∀ v ∈ S, Complex.I • v ∈ S → v = 0)
    (hsp : ∀ v : B → ℂ, ∃ a ∈ S, ∃ b ∈ S, v = a + Complex.I • b) (hT : ∀ k, ∀ v ∈ S, Alg.Tr (ph d) k v ∈ S) : ∃ c : ℂ, c ≠ 0 ∧ ∀ v : B → ℂ, v ∈ S ↔ ∃ x : B → ℝ, v = fun i => c * (x i * CLHREAL.uu χ i) := by
  have hbond : ∀ j k, (coxeterGraph M).Adj j k → 3 ≤ M j k := fun j k h => by
    have h3 : j ≠ k ∧ M j k ≠ 2 := by
      have := h; unfold coxeterGraph at this; simpa [M.symmetric k j] using this
    have h4 := M.off_diagonal j k h3.1
    have h5 := F16.Glue.coxeterMatrix_ne_zero cs j k
    omega
  have h3 : ∀ j, ∃ κ : ℂ, κ ≠ 0 ∧ (Pi.single j κ : B → ℂ) ∈ S := fun j => by
    obtain ⟨i, hi, hi'⟩ := nbr hM h2 j
    have hd : d j i ≠ 0 := (hpos j i (by
      have h3 : M j i ≠ 2 := fun h => hi' ((F73.RootApi.form_simpleRoot_eq_zero_iff (M := M) i j hi).2 (by rw [M.symmetric]; exact h))
      have h4 := M.off_diagonal j i (Ne.symm hi)
      have h5 := F16.Glue.coxeterMatrix_ne_zero cs j i
      omega)).ne'
    have hv : ∃ v ∈ S, ∑ l, ph d j l * v l ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨a, ha, b, hb, hab⟩ := hsp (Pi.single i 1)
      have h4 : ∑ l, ph d j l * (Pi.single i 1 : B → ℂ) l = 0 := by
        rw [hab]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
        rw [hc a ha, zero_add]
        have : ∑ l, ph d j l * (Complex.I * b l) = Complex.I * ∑ l, ph d j l * b l := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
        rw [this, hc b hb, mul_zero]
      rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, mul_one] at h4
      exact hd (by simpa [ph] using h4)
    obtain ⟨v, hv, hv0⟩ := hv
    refine ⟨_, hv0, ?_⟩
    have h4 := S.sub_mem (hT j v hv) hv
    rw [Alg.Tr_apply, add_sub_cancel_left, ← Pi.single_smul, smul_eq_mul, mul_one] at h4
    exact h4
  have h4 : ∀ j (κ μ : ℂ), κ ≠ 0 → (Pi.single j κ : B → ℂ) ∈ S → (Pi.single j (μ * κ) : B → ℂ) ∈ S → μ.im = 0 := fun j κ μ hκ h5 h6 => by
    by_contra hμ
    have h7 : (Pi.single j (Complex.I * κ) : B → ℂ) ∈ S := by
      have h8 := S.smul_mem (μ.im)⁻¹ (S.sub_mem h6 (S.smul_mem μ.re h5))
      convert h8 using 1
      funext l
      by_cases hl : l = j
      · subst hl
        have h9 : (μ.im : ℂ) ≠ 0 := by exact_mod_cast hμ
        simp only [Pi.single_eq_same, Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
        push_cast
        field_simp
        nth_rewrite 2 [← Complex.re_add_im μ]; ring
      · simp [Pi.single_eq_of_ne hl]
    have h8 := h0 _ h5 (by rw [← Pi.single_smul, smul_eq_mul]; exact h7)
    exact hκ (by simpa using congrFun h8 j)
  choose κ hκ hκS using h3
  obtain ⟨⟨j₀⟩, hconn⟩ := hM
  have hu : ∀ i, CLHREAL.uu χ i ≠ 0 := CLHREAL.uu_ne cs
  set c : ℂ := κ j₀ / CLHREAL.uu χ j₀ with hc
  have hc0 : c ≠ 0 := div_ne_zero (hκ j₀) (hu j₀)
  have h5 : ∀ j, ∃ x : ℝ, x ≠ 0 ∧ κ j / CLHREAL.uu χ j = x * c := fun j => by
    obtain ⟨w⟩ := hconn.preconnected j₀ j
    have step : ∀ j k, (coxeterGraph M).Adj j k → ∃ x : ℝ, x ≠ 0 ∧ κ k / CLHREAL.uu χ k = x * (κ j / CLHREAL.uu χ j) := fun j k hjk => by
      have hd := (hpos j k (hbond j k hjk)).ne'
      have hne : χ.colour j ≠ χ.colour k := F16.Glue.colour_ne_of_adj χ hjk
      have hkj : k ≠ j := fun h => hne (by rw [h])
      have h6 := S.sub_mem (hT j _ (hκS k)) (hκS k)
      rw [Alg.Tr_apply, add_sub_cancel_left, Finset.sum_eq_single k (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero]) (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, ← Pi.single_smul, smul_eq_mul, mul_one] at h6
      have h7 := h4 j (κ j) (ph d j k * κ k / κ j) (hκ j) (hκS j) (by rw [div_mul_cancel₀ _ (hκ j)]; exact h6)
      have h8 : ph d j k * κ k / κ j = ((ph d j k * κ k / κ j).re : ℂ) := Complex.ext rfl (by rw [h7]; simp)
      set y := (ph d j k * κ k / κ j).re with hy
      have h9 : Complex.I * d j k * κ k = y * κ j := by
        have := (div_eq_iff (hκ j)).1 h8; exact this
      have hd' : (d j k : ℂ) ≠ 0 := by exact_mod_cast hd
      have hy0 : y ≠ 0 := fun h => by
        rw [h] at h9
        simp [hd', hκ k] at h9
      cases h10 : χ.colour j <;> cases h11 : χ.colour k
      · exact absurd (h10.trans h11.symm) hne
      · refine ⟨y / d j k, div_ne_zero hy0 hd, ?_⟩
        have e1 : CLHREAL.uu χ j = Complex.I := by simp [CLHREAL.uu, h10]
        have e2 : CLHREAL.uu χ k = 1 := by simp [CLHREAL.uu, h11]
        rw [e1, e2]; push_cast; field_simp
        linear_combination h9
      · refine ⟨-y / d j k, div_ne_zero (neg_ne_zero.2 hy0) hd, ?_⟩
        have e1 : CLHREAL.uu χ j = 1 := by simp [CLHREAL.uu, h10]
        have e2 : CLHREAL.uu χ k = Complex.I := by simp [CLHREAL.uu, h11]
        rw [e1, e2]; push_cast; field_simp
        linear_combination (-Complex.I) * h9 + (d j k : ℂ) * κ k * Complex.I_mul_I
      · exact absurd (h10.trans h11.symm) hne
    clear_value c
    have hgen : ∀ {a b : B} (w : (coxeterGraph M).Walk a b), ∃ x : ℝ, x ≠ 0 ∧ κ b / CLHREAL.uu χ b = x * (κ a / CLHREAL.uu χ a) := fun w => by
      induction w with
      | nil => exact ⟨1, one_ne_zero, by simp⟩
      | cons h _ ih =>
        obtain ⟨x, hx, h6⟩ := ih
        obtain ⟨y, hy, h7⟩ := step _ _ h
        exact ⟨x * y, mul_ne_zero hx hy, by rw [h6, h7]; push_cast; ring⟩
    obtain ⟨x, hx, h6⟩ := hgen w
    exact ⟨x, hx, by rw [h6, hc]⟩
  have h6 : ∀ (x : B → ℝ), (fun i => c * (x i * CLHREAL.uu χ i)) ∈ S := fun x => by
    have h7 : (fun i => c * (x i * CLHREAL.uu χ i)) = ∑ j, (Pi.single j (c * (x j * CLHREAL.uu χ j)) : B → ℂ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [h7]
    refine S.sum_mem fun j _ => ?_
    obtain ⟨y, hy, h8⟩ := h5 j
    have h9 : (Pi.single j (c * (x j * CLHREAL.uu χ j)) : B → ℂ) = (x j / y) • (Pi.single j (κ j) : B → ℂ) := by
      rw [← Pi.single_smul, Complex.real_smul]
      congr 1
      have h10 : κ j = y * c * CLHREAL.uu χ j := (div_eq_iff (hu j)).1 h8
      have h11 : (y : ℂ) ≠ 0 := by exact_mod_cast hy
      rw [h10]; push_cast; field_simp
    rw [h9]; exact S.smul_mem _ (hκS j)
  refine ⟨c, hc0, fun v => ⟨fun hv => ?_, fun ⟨x, hx⟩ => by rw [hx]; exact h6 x⟩⟩
  let z : B → ℂ := fun i => v i / (c * CLHREAL.uu χ i)
  have hz : ∀ i, v i = c * (((z i).re : ℂ) * CLHREAL.uu χ i) + Complex.I * (c * (((z i).im : ℂ) * CLHREAL.uu χ i)) := fun i => by
    have h7 : v i = z i * (c * CLHREAL.uu χ i) := (div_mul_cancel₀ _ (mul_ne_zero hc0 (hu i))).symm
    rw [h7]
    nth_rewrite 1 [← Complex.re_add_im (z i)]; ring
  have h7 : Complex.I • (fun i => c * (((z i).im : ℂ) * CLHREAL.uu χ i)) ∈ S := by
    have h8 := S.sub_mem hv (h6 fun i => (z i).re)
    convert h8 using 1
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hz i]; ring
  have h8 := h0 _ (h6 fun i => (z i).im) h7
  refine ⟨fun i => (z i).re, funext fun i => ?_⟩
  have h9 := congrFun h8 i
  simp only [Pi.zero_apply] at h9
  conv_lhs => rw [hz i, h9, mul_zero, add_zero]

theorem germ_lc (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {z : B → ℂ} (hz : z ∈ Tb) {f : (B → ℂ) → ℂ} (hf : IsSol cs χ f z) : ∃ v, lc p v =ᶠ[𝓝 z] f := by
  obtain ⟨G, ⟨h1, h2⟩, -⟩ := CLSOL.germ_ex cs χ hM isOpen_tube convex_tube (noMirror_tube cs) hz hf
  obtain ⟨v, hv⟩ := lc_ex cs hM hω E h1.1
  refine ⟨v, ?_⟩
  filter_upwards [h2, isOpen_tube.mem_nhds hz] with y h3 h4
  rw [← h3, hv y h4]

theorem near_inj (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {z : B → ℂ} (hz : z ∈ Tb) {v v' : B → ℂ} (h : lc p v =ᶠ[𝓝 z] lc p v') : v = v' :=
  lc_inj cs hM hω E (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun y hy => (lc_sol cs E v y hy).1) (fun y hy => (lc_sol cs E v' y hy).1) convex_tube.isPreconnected hz h)

theorem lc_add (v w : B → ℂ) (z : B → ℂ) : lc p (v + w) z = lc p v z + lc p w z := by
  simp only [lc, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem lc_smul (c : ℂ) (v : B → ℂ) (z : B → ℂ) : lc p (c • v) z = c * lc p v z := by
  simp only [lc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- the coordinates of the members of a real form at a point `e` of the tube -/
def SF (hF : CLMAXI.IsRealForm cs χ F) (p : B → (B → ℂ) → ℂ) (e : Reg cs) : Submodule ℝ (B → ℂ) where
  carrier := {v | lc p v ∈ F e}
  zero_mem' := by
    obtain ⟨Q, -, hQ⟩ := hF.1 e
    exact (hQ.self_of_nhds _).2 ⟨0, Eventually.of_forall fun z => by simp [lc]⟩
  add_mem' := fun {v w} hv hw => by
    obtain ⟨Q, -, hQ⟩ := hF.1 e
    obtain ⟨a, ha⟩ := (hQ.self_of_nhds _).1 hv
    obtain ⟨b, hb⟩ := (hQ.self_of_nhds _).1 hw
    refine (hQ.self_of_nhds _).2 ⟨a + b, ?_⟩
    filter_upwards [ha, hb] with z h1 h2
    rw [lc_add, h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  smul_mem' := fun r v hv => by
    obtain ⟨Q, -, hQ⟩ := hF.1 e
    obtain ⟨a, ha⟩ := (hQ.self_of_nhds _).1 hv
    refine (hQ.self_of_nhds _).2 ⟨r • a, ?_⟩
    filter_upwards [ha] with z h1
    have h2 : (r • v : B → ℂ) = (r : ℂ) • v := by funext i; simp
    rw [h2, lc_smul, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring

/-- the functions of a frame are independent near its point -/
theorem frame_indep {Q : (B → ℂ) → B → ℂ} {e : Reg cs} (hQ : CLMAXI.IsFrame cs χ Q e) {a : B → ℂ} (h : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ i, a i * Q z i = 0) : a = 0 := by
  obtain ⟨h1, ⟨L, hL⟩⟩ := hQ
  have h2 : HasFDerivAt (fun z => ∑ i, a i * Q z i) (∑ i, a i • fderiv ℂ (fun z => Q z i) (vc cs e.1)) (vc cs e.1) := HasFDerivAt.fun_sum fun i _ => (h1 i).1.differentiableAt.hasFDerivAt.const_mul (a i)
  have h3 : HasFDerivAt (fun z => ∑ i, a i * Q z i) (0 : (B → ℂ) →L[ℂ] ℂ) (vc cs e.1) := (hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq h
  have h4 := h2.unique h3
  funext j
  have h5 := DFunLike.congr_fun h4 (L.symm (Pi.single j 1))
  rw [sum_apply] at h5
  have h6 : ∀ i, fderiv ℂ (fun z => Q z i) (vc cs e.1) (L.symm (Pi.single j 1)) = (Pi.single j 1 : B → ℂ) i := fun i => by
    rw [← fd_coord (fun i => (h1 i).1.differentiableAt) _ i, ← hL]
    show L (L.symm _) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp only [smul_apply, h6, smul_eq_mul] at h5
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero]) (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, mul_one] at h5
  exact h5

theorem to_RF (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) (hpos : ∀ j k, 3 ≤ M j k → 0 < d j k) (hF : CLMAXI.IsRealForm cs χ F) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (e : Reg cs) (f : (B → ℂ) → ℂ), f ∈ F e ↔ (fun z => c * f z) ∈ RF cs χ p e := by
  obtain ⟨hR, hRt⟩ := real_form cs hM hω E D
  obtain ⟨r, hr⟩ := rho_ex cs
  have hm := noMirror_tube cs
  have hreg : ∀ z ∈ Tb, ∃ e : Reg cs, vc cs e.1 = z := fun z hz => reg_of cs ((noM_iff cs).1 hm z hz)
  obtain ⟨e₀, he₀⟩ := hreg _ (ptt_tube hr r)
  have h0 : vc cs e₀.1 ∈ Tb := by rw [he₀]; exact ptt_tube hr r
  set S := SF cs hF p e₀ with hS
  have hall : ∀ v, ∀ e : Reg cs, vc cs e.1 ∈ Tb → (lc p v ∈ F e ↔ v ∈ S) := fun v e he =>
    ⟨along cs hF isOpen_tube convex_tube hm (lc_sol cs E v) he h0, along cs hF isOpen_tube convex_tube hm (lc_sol cs E v) h0 he⟩
  obtain ⟨Q, hQf, hQ⟩ := hF.1 e₀
  have hQ0 := hQ.self_of_nhds
  have s0 : ∀ v ∈ S, Complex.I • v ∈ S → v = 0 := fun v hv hv' => by
    obtain ⟨a, ha⟩ := (hQ0 _).1 hv
    obtain ⟨b, hb⟩ := (hQ0 _).1 hv'
    have h3 : (fun i => Complex.I * (a i : ℂ) - (b i : ℂ)) = 0 := frame_indep cs hQf (by
      filter_upwards [ha, hb] with z h4 h5
      rw [lc_smul, h4, Finset.mul_sum] at h5
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← h5, sub_eq_zero]; exact Finset.sum_congr rfl fun i _ => by ring)
    have h4 : ∀ i, a i = 0 := fun i => by
      have h5 := congrArg Complex.im (congrFun h3 i)
      simpa using h5
    refine near_inj cs hM hω E h0 (v' := 0) ?_
    filter_upwards [ha] with z h5
    rw [h5]; simp [h4, lc]
  have ssp : ∀ v : B → ℂ, ∃ a ∈ S, ∃ b ∈ S, v = a + Complex.I • b := fun v => by
    obtain ⟨a, ha⟩ := sol_span cs χ (hm _ h0) (lc_sol cs E v _ h0) hQf.1 hQf.2
    have h3 : ∀ x : B → ℝ, ∃ w ∈ S, lc p w =ᶠ[𝓝 (vc cs e₀.1)] fun z => ∑ i, (x i : ℂ) * Q z i := fun x => by
      obtain ⟨w, hw⟩ := germ_lc cs hM hω E h0 (sol_sum cs χ Finset.univ hQf.1 fun i => (x i : ℂ))
      exact ⟨w, (hQ0 _).2 ⟨x, hw⟩, hw⟩
    obtain ⟨w, hw, hw'⟩ := h3 fun i => (a i).re
    obtain ⟨y, hy, hy'⟩ := h3 fun i => (a i).im
    refine ⟨w, hw, y, hy, near_inj cs hM hω E h0 ?_⟩
    filter_upwards [ha, hw', hy'] with z h4 h5 h6
    rw [h4, lc_add, lc_smul, h5, h6, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    nth_rewrite 1 [← Complex.re_add_im (a i)]; ring
  have sT : ∀ k, ∀ v ∈ S, Alg.Tr (ph d) k v ∈ S := fun k v hv => by
    have hone : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
    obtain ⟨G, g1, g2, g3⟩ := lc_turn cs D.turn k v
    have z1 := pt_Dj cs (j := k) hone hr
    have z1' : ptt r ((1 : ℝ) • r) ∈ Tb := ptt_tube hr _
    have z2 := pt_pre cs (j := k) hone hr
    have z2' : ptt r ((1 : ℝ) • σ (cs.simple k) r) ∈ Tb := ptt_tube hr _
    obtain ⟨e₁, he₁⟩ := hreg _ z1'
    obtain ⟨e₂, he₂⟩ := hreg _ z2'
    have k1 : lc p v ∈ F e₁ := (hall v e₁ (by rw [he₁]; exact z1')).2 hv
    have k2 : G ∈ F e₁ := mem_congr cs hF (by
      rw [he₁]
      filter_upwards [isOpen_tube.mem_nhds z1', (isOpen_Dj cs 1 k).mem_nhds z1] with z h4 h5 using (g2 z h4 h5).symm) k1
    have k3 : vc cs (cs.simple k • e₂ : Reg cs).1 ∈ Dj cs 1 k := by
      show vc cs (cs.simple k • e₂.1) ∈ _
      rw [← wC_vc, he₂]; exact z2
    have k4 : G ∈ F (cs.simple k • e₂) := along cs hF (isOpen_Dj cs 1 k) (convex_Dj cs 1 k) (noM_Dj cs 1 k) g1 (by rw [he₁]; exact z1) k3 k2
    have k5 := (inv_iff cs hF (cs.simple k) e₂ G).1 k4
    refine (hall _ e₂ (by rw [he₂]; exact z2')).1 (mem_congr cs hF ?_ k5)
    rw [he₂]
    filter_upwards [isOpen_tube.mem_nhds z2', (isOpen_pre cs (cs.simple k) (isOpen_Dj cs 1 k)).mem_nhds z2] with z h4 h5
    have h6 := g3 z h4 (by rw [wa_eq]; exact h5)
    rw [h6, wa_eq]
  obtain ⟨c, hc0, hc⟩ := lin cs hM D hpos h2 S s0 ssp sT
  have htube : ∀ e : Reg cs, vc cs e.1 ∈ Tb → ∀ f, IsSol cs χ f (vc cs e.1) → (f ∈ F e ↔ (fun z => c⁻¹ * f z) ∈ RF cs χ p e) := fun e he f hf => by
    obtain ⟨v, hv⟩ := germ_lc cs hM hω E he hf
    have h3 : f ∈ F e ↔ v ∈ S := ⟨fun h => (hall v e he).1 (mem_congr cs hF hv.symm h), fun h => mem_congr cs hF hv ((hall v e he).2 h)⟩
    rw [h3, hc, hRt e he]
    refine exists_congr fun x => ?_
    have h4 : ∀ z, c * rc χ p x z = lc p (fun i => c * (x i * CLHREAL.uu χ i)) z := fun z => by
      rw [rc_lc]; simp only [lc, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    constructor
    · intro h5
      filter_upwards [hv] with z h6
      rw [← h6, h5, ← h4, inv_mul_cancel_left₀ hc0]; rfl
    · intro h5
      refine near_inj cs hM hω E he ?_
      filter_upwards [hv, h5] with z h6 h7
      have h8 : c⁻¹ * f z = rc χ p x z := h7
      rw [h6, ← h4, ← h8, mul_inv_cancel_left₀ hc0]
  have hsm : ∀ {f : (B → ℂ) → ℂ} {z : B → ℂ} (a : ℂ), IsSol cs χ f z → IsSol cs χ (fun z => a * f z) z := fun {f z} a h =>
    CLSOL.isSol_congr cs χ (Eventually.of_forall fun y => by simp) (CLSOL.isSol_lin cs χ h h a 0).1
  refine ⟨c⁻¹, inv_ne_zero hc0, fun e f => ?_⟩
  have key : IsSol cs χ f (vc cs e.1) → (f ∈ F e ↔ (fun z => c⁻¹ * f z) ∈ RF cs χ p e) := fun hf => by
    obtain ⟨ρ, hρ, hρs⟩ := ex_Bx (reg_nhds cs e)
    have hO := isOpen_Bx (vc cs e.1) ρ
    have hOc := convex_Bx (vc cs e.1) ρ
    have hOm : CLSOL.NoMirror cs (Bx (vc cs e.1) ρ) := (noM_iff cs).2 fun z hz => hρs hz
    have heO : vc cs e.1 ∈ Bx (vc cs e.1) ρ := mem_Bx _ hρ
    obtain ⟨g, hg⟩ := ex_g cs (vc cs e.1)
    obtain ⟨z₁, h3, h4⟩ := (hg.and_eventually (hO.eventually_mem heO)).exists
    obtain ⟨e₁, rfl⟩ := reg_of cs (hρs h4)
    obtain ⟨G, ⟨hG, hGf⟩, -⟩ := CLSOL.germ_ex cs χ hM hO hOc hOm heO hf
    have hge : vc cs (g • e₁ : Reg cs).1 ∈ Tb := by
      show vc cs (g • e₁.1) ∈ _
      rw [← wC_vc]; exact h3
    have trans : ∀ {F : Reg cs → Set ((B → ℂ) → ℂ)}, CLMAXI.IsRealForm cs χ F → ∀ {G : (B → ℂ) → ℂ}, (∀ z ∈ Bx (vc cs e.1) ρ, IsSol cs χ G z) → (G ∈ F e ↔ (fun z => G (wC cs g⁻¹ z)) ∈ F (g • e₁)) := fun {F} hF {G} hG => by
      have h5 : G ∈ F e ↔ G ∈ F e₁ := ⟨along cs hF hO hOc hOm hG heO h4, along cs hF hO hOc hOm hG h4 heO⟩
      rw [h5, ← inv_iff cs hF g⁻¹ (g • e₁) G, inv_smul_smul]
    have h5 : f ∈ F e ↔ G ∈ F e := ⟨mem_congr cs hF hGf.symm, mem_congr cs hF hGf⟩
    have h6 : (fun z => c⁻¹ * f z) ∈ RF cs χ p e ↔ (fun z => c⁻¹ * G z) ∈ RF cs χ p e :=
      ⟨mem_congr cs hR (hGf.mono fun z hz => by show c⁻¹ * f z = c⁻¹ * G z; rw [hz]), mem_congr cs hR (hGf.mono fun z hz => by show c⁻¹ * G z = c⁻¹ * f z; rw [hz])⟩
    rw [h5, h6, trans hF hG.1, trans hR fun z hz => hsm c⁻¹ (hG.1 z hz)]
    refine htube _ hge _ (sol_act cs χ g⁻¹ ?_)
    have : wC cs g⁻¹ (vc cs (g • e₁ : Reg cs).1) = vc cs e₁.1 := by
      show wC cs g⁻¹ (vc cs (g • e₁.1)) = _
      rw [← wC_vc, wC_inv]
    rw [this]; exact hG.1 _ h4
  refine ⟨fun h => (key (mem_sol cs hF h)).1 h, fun h => (key ?_).2 h⟩
  refine CLSOL.isSol_congr cs χ (Eventually.of_forall fun z => ?_) (hsm c (mem_sol cs hR h))
  show c * (c⁻¹ * f z) = f z
  rw [mul_inv_cancel_left₀ hc0]

end Un

end CLRFUNIQ
