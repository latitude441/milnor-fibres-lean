/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanCloses

@[expose] public section

/-!
# Two half turns through one wall end in one cell

HAND PROOF. The file proves `flipkeep` and from it `unitProof_FLIPKEEP`, for even m.
(1) Let K be an open convex set that near one ray b_i is the open cone of a basis b. Then K is on the positive side of the wall opposite to b_k for each k ≠ i (`side`). Join a point of K to a point near b_i; the coordinate k is ≥ 0 by convexity, and it is > 0 because K is open.
(2) The points of a wall near which the cell is a half ball are a convex set (`wl_conv`). Near b_i the points of the open face are such points (`wl_near`).
(3) By the hypothesis that one wall has one neighbour, two half turns from one cell through such points of the same wall end in the same cell (`core`).
(4) Let A → A' be a flip at the index k. The vertices that stay give two bases e, e' that agree off k, and e_k + e'_k is in the span of the common face. So −e_k is on the positive side for e'. By (1) to (3), two labels that lie in the same cell at A lie in the same cell at A'. The converse uses the half turn in the other direction, which is the half turn in the complex conjugate cells (`half_back`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open SOLM (IsSolm)

section Cone

variable {B : Type} [Fintype B] [DecidableEq B]

/-- the open cone on `e` -/
def Co (e : B → B → ℝ) : Set (B → ℝ) := {u | ∃ c : B → ℝ, (∀ i, 0 < c i) ∧ u = fun j => ∑ i, c i * e i j}

variable (b : Module.Basis B ℝ (B → ℝ))

theorem sum_eq (c : B → ℝ) : (fun j => ∑ i, c i * b i j) = ∑ i, c i • b i := by
  ext j; simp [Finset.sum_apply]

theorem coord_sum (c : B → ℝ) (k : B) : b.coord k (fun j => ∑ i, c i * b i j) = c k := by
  rw [sum_eq, map_sum]; simp [Finsupp.single_apply]

theorem mem_co (u : B → ℝ) : u ∈ Co (fun i => b i) ↔ ∀ k, 0 < b.coord k u := by
  constructor
  · rintro ⟨c, hc, rfl⟩ k
    rw [coord_sum]; exact hc k
  · intro h
    refine ⟨fun k => b.coord k u, h, ?_⟩
    rw [sum_eq]; exact (b.sum_repr u).symm

theorem coord_cont (k : B) : Continuous (b.coord k) := LinearMap.continuous_of_finiteDimensional _

variable {b} {K : Set (B → ℝ)} (ho : IsOpen K) (hc : Convex ℝ K)

include ho hc in
/-- if `K` is open and convex and is the cone near one ray `b i`, it is on the positive side of the wall opposite to `b k`, `k ≠ i` -/
theorem side {i k : B} (hik : i ≠ k) (hn : ∃ ε > 0, ∀ u, ‖u - b i‖ < ε → (u ∈ K ↔ u ∈ Co (fun i => b i))) : ∀ u ∈ K, 0 < b.coord k u := by
  obtain ⟨ε, he, hn⟩ := hn
  have h1 : ∀ u ∈ K, 0 ≤ b.coord k u := by
    intro u hu
    by_contra h
    push Not at h
    let s : B → ℝ := ∑ j, b j
    have hs : ∀ j, b.coord j s = 1 := fun j => by simp only [s, map_sum]; simp [Finsupp.single_apply]
    have hcont : ContinuousAt (fun p : ℝ × ℝ => (1 - p.1) • (b i + p.2 • s) + p.1 • u) (0, 0) := by fun_prop
    have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ‖((1 - p.1) • (b i + p.2 • s) + p.1 • u) - b i‖ < ε := by
      have := hcont.eventually (Metric.ball_mem_nhds _ he)
      simpa [dist_eq_norm] using this
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr, hev⟩ := hev
    set t := min (r / 2) (1 / 2) with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ r / 2 := min_le_left _ _
    have t2 : t ≤ 1 / 2 := min_le_right _ _
    set d := min (r / 2) (t * (-b.coord k u) / 2) with hd
    have hneg : 0 < -b.coord k u := by linarith
    have d0 : 0 < d := lt_min (by positivity) (by positivity)
    have d1 : d ≤ r / 2 := min_le_left _ _
    have d2 : d ≤ t * (-b.coord k u) / 2 := min_le_right _ _
    have h2 := hev (y := (t, d)) (by
      rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_zero]
      rw [abs_of_pos t0, abs_of_pos d0]; exact max_lt (by linarith) (by linarith))
    have hq : b i + d • s ∈ K := by
      have h3 := hev (y := (0, d)) (by
        rw [Prod.dist_eq]; simp only [Real.dist_eq, sub_zero]
        rw [abs_of_pos d0]; simp; exact ⟨hr, by linarith⟩)
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h3
      refine (hn _ h3).2 ((mem_co b _).2 fun j => ?_)
      rw [map_add, map_smul, hs, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs <;> simp <;> linarith
    have h4 : (1 - t) • (b i + d • s) + t • u ∈ K := hc hq hu (by linarith) t0.le (by ring)
    have h5 := (mem_co b _).1 ((hn _ h2).1 h4) k
    rw [map_add, map_smul, map_smul, map_add, map_smul, hs, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg hik] at h5
    simp only [smul_eq_mul, mul_one, zero_add] at h5
    change 0 < (1 - t) * d + t * b.coord k u at h5
    nlinarith
  intro u hu
  refine lt_of_le_of_ne (h1 u hu) fun h => ?_
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 ho u hu
  have hcont : ContinuousAt (fun p : ℝ => u - p • b k) 0 := by fun_prop
  have hev : ∀ᶠ p in 𝓝 (0 : ℝ), u - p • b k ∈ Metric.ball u r := hcont.preimage_mem_nhds (by rw [zero_smul, sub_zero]; exact Metric.ball_mem_nhds u hr)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r', hr', hev⟩ := hev
  have h2 := h1 _ (hb (hev (y := r' / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)))
  rw [map_sub, map_smul, ← h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h2
  simp only [smul_eq_mul, mul_one, zero_sub] at h2
  linarith

/-- the points of the wall `l = 0` where `K` is a half ball -/
def Wl (K : Set (B → ℝ)) (l : (B → ℝ) →ₗ[ℝ] ℝ) : Set (B → ℝ) := {η | l η = 0 ∧ ∃ ε > 0, ∀ v, ‖v - η‖ < ε → (v ∈ K ↔ 0 < l v)}

include hc in
theorem wl_conv {l : (B → ℝ) →ₗ[ℝ] ℝ} (hl : ∀ u ∈ K, 0 < l u) : Convex ℝ (Wl K l) := by
  rintro η₁ ⟨h1, ε₁, e1, k1⟩ η₂ ⟨h2, ε₂, e2, k2⟩ a b' ha hb hab
  refine ⟨by rw [map_add, map_smul, map_smul, h1, h2]; simp, min ε₁ ε₂, lt_min e1 e2, fun v hv => ⟨hl v, fun hv' => ?_⟩⟩
  set w := v - (a • η₁ + b' • η₂) with hw
  have h0 : l w = l v := by rw [hw, map_sub, map_add, map_smul, map_smul, h1, h2]; simp
  have m1 : η₁ + w ∈ K := (k1 _ (by rw [add_sub_cancel_left]; exact hv.trans_le (min_le_left _ _))).2 (by rw [map_add, h1, zero_add, h0]; exact hv')
  have m2 : η₂ + w ∈ K := (k2 _ (by rw [add_sub_cancel_left]; exact hv.trans_le (min_le_right _ _))).2 (by rw [map_add, h2, zero_add, h0]; exact hv')
  have : v = a • (η₁ + w) + b' • (η₂ + w) := by
    have h3 : a • (η₁ + w) + b' • (η₂ + w) = a • η₁ + b' • η₂ + (a + b') • w := by rw [smul_add, smul_add, add_smul]; abel
    rw [h3, hab, one_smul, hw]; abel
  rw [this]; exact hc m1 m2 ha hb hab

include ho hc in
/-- near the ray `b i` the points of the open face opposite to `b k` are such points -/
theorem wl_near {i k : B} (hik : i ≠ k) (hn : ∃ ε > 0, ∀ u, ‖u - b i‖ < ε → (u ∈ K ↔ u ∈ Co (fun i => b i))) :
    ∃ ε > 0, ∀ c : B → ℝ, (∀ j, j ≠ k → 0 < c j) → c k = 0 → ‖(fun j => ∑ i, c i * b i j) - b i‖ < ε → (fun j => ∑ i, c i * b i j) ∈ Wl K (b.coord k) := by
  have hs := side ho hc hik hn
  obtain ⟨ε, he, hn⟩ := hn
  refine ⟨ε, he, fun c hc' hck h => ⟨by rw [coord_sum]; exact hck, ?_⟩⟩
  set η := (fun j => ∑ i, c i * b i j) with hη
  have ev1 : ∀ᶠ v in 𝓝 η, ‖v - b i‖ < ε := (by fun_prop : ContinuousAt (fun v : B → ℝ => ‖v - b i‖) η).eventually (Iio_mem_nhds h)
  have ev2 : ∀ᶠ v in 𝓝 η, ∀ j, j ≠ k → 0 < b.coord j v := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j = k
    · exact Filter.Eventually.of_forall fun v h => absurd hj h
    · have : 0 < b.coord j η := by rw [hη, coord_sum]; exact hc' j hj
      filter_upwards [(coord_cont b j).continuousAt.eventually (Ioi_mem_nhds this)] with v hv _ using hv
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  refine ⟨r, hr, fun v hv => ⟨hs v, fun hv' => ?_⟩⟩
  obtain ⟨a1, a2⟩ := h2 (y := v) (by rw [dist_eq_norm]; exact hv)
  exact (hn v a1).2 ((mem_co b v).2 fun j => by
    by_cases hj : j = k
    · rw [hj]; exact hv'
    · exact a2 j hj)

end Cone

section Conj

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ}

/-- the complex conjugation of `V_ℂ` -/
noncomputable def kj (B : Type) [Fintype B] : (B → ℂ) ≃ₜ (B → ℂ) where
  toFun z i := (starRingEnd ℂ) (z i)
  invFun z i := (starRingEnd ℂ) (z i)
  left_inv z := funext fun i => Complex.conj_conj _
  right_inv z := funext fun i => Complex.conj_conj _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem kj_ap (z : B → ℂ) : kj B z = fun i => (starRingEnd ℂ) (z i) := rfl

theorem kj_kj (z : B → ℂ) : kj B (kj B z) = z := (kj B).left_inv z

theorem kj_rc (v : B → ℝ) : kj B (rc v) = rc v := funext fun i => Complex.conj_ofReal _

theorem pr_kj (u : B →₀ ℝ) (z : B → ℂ) : pr M u (kj B z) = (starRingEnd ℂ) (pr M u z) := by
  unfold pr; simp [kj_ap]

theorem rg_kj (z : B → ℂ) : kj B z ∈ Rg cs ↔ z ∈ Rg cs := by
  unfold Rg; simp only [Set.mem_setOf_eq, pr_kj, ne_eq, map_eq_zero]

theorem xr_kj (hQ : IsQ cs χ m Q) (z : B → ℂ) : kj B z ∈ Xr cs Q ↔ z ∈ Xr cs Q := by
  change (kj B z ∈ Rg cs ∧ ∀ i, (Q (kj B z) i).im = 0) ↔ (z ∈ Rg cs ∧ ∀ i, (Q z i).im = 0)
  rw [rg_kj, kj_ap, hQ.real]; simp only [Complex.conj_im, neg_eq_zero]

theorem xr_im (hQ : IsQ cs χ m Q) : kj B '' Xr cs Q = Xr cs Q := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact (xr_kj hQ w).2 hw
  · intro hz; exact ⟨kj B z, (xr_kj hQ z).2 hz, kj_kj z⟩

theorem cell_kj (hQ : IsQ cs χ m Q) {Z : Set (B → ℂ)} (h : IsCell cs Q Z) : IsCell cs Q (kj B '' Z) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨kj B z, (xr_kj hQ z).2 hz, by rw [(kj B).image_connectedComponentIn hz, xr_im hQ]⟩

theorem kc_kj (hQ : IsQ cs χ m Q) (Z : Set (B → ℂ)) : Kc Q (kj B '' Z) = Kc Q Z := by
  have h : ∀ Z : Set (B → ℂ), Kc Q (kj B '' Z) ⊆ Kc Q Z := by
    rintro Z v ⟨_, ⟨z, hz, rfl⟩, h⟩
    refine ⟨z, hz, ?_⟩
    have := congrArg (kj B) h
    rw [kj_ap z, hQ.real, ← kj_ap, kj_kj, kj_rc] at this
    exact this
  refine Set.Subset.antisymm (h Z) ?_
  have h2 := h (kj B '' Z)
  rwa [Set.image_image, show (fun z => kj B (kj B z)) = id from funext kj_kj, Set.image_id] at h2

/-- the half turn backwards, seen in the conjugate cells -/
theorem half_back (hQ : IsQ cs χ m Q) {Z Z' : Set (B → ℂ)} {η y : B → ℝ} (h : Half cs Q Z Z' η y) : Half cs Q (kj B '' Z') (kj B '' Z) η (-y) := by
  obtain ⟨a₀, L, h0, hL, h⟩ := h
  refine ⟨a₀, fun a θ => kj B (L a (Real.pi - θ)), h0, ?_, fun a ha => ?_⟩
  · refine (kj B).continuous.comp_continuousOn (hL.comp (f := fun p : ℝ × ℝ => (p.1, Real.pi - p.2)) (by fun_prop) ?_)
    rintro ⟨a, θ⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    exact ⟨h1, by simp only [Set.mem_Icc]; constructor <;> linarith⟩
  · obtain ⟨h1, h2, h3⟩ := h a ha
    refine ⟨⟨_, by rw [sub_zero]; exact h2, rfl⟩, ⟨_, by rw [sub_self]; exact h1, rfl⟩, fun θ hθ => ?_⟩
    obtain ⟨h4, h5⟩ := h3 (Real.pi - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    refine ⟨(rg_kj _).2 h4, ?_⟩
    change Q (kj B (L a (Real.pi - θ))) = _
    rw [kj_ap, hQ.real, h5]
    ext i
    have e : Complex.exp (-((↑(Real.pi - θ) : ℂ) * Complex.I)) = -Complex.exp (θ * Complex.I) := by
      push_cast
      rw [show -(((Real.pi : ℂ) - θ) * Complex.I) = θ * Complex.I - Real.pi * Complex.I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rc, Pi.neg_apply, map_add, map_mul, Complex.conj_ofReal, e, map_neg, ← Complex.exp_conj, Complex.conj_I]
    push_cast; ring_nf

end Conj

section Main

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {C : Set (ℤ × B)} {A : Set (Vx B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B}

include hM hst in
/-- for even `m` the vector depends only on the label -/
theorem y_lab (he : Even m) (hA : Fct χ st m C y f A) {a a' : ℤ × B} (ha : a ∈ C) (h : SL χ st m a a') : y a' = y a := by
  obtain ⟨k, rfl⟩ := h
  rw [tw_all hM χ hst hA.clu.1 hA.tw ha]
  exact sgv_even ((by exact_mod_cast he : Even (m : ℤ)).mul_right k) _

include hM hm hst in
theorem bas_ex' (he : Even m) (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) : ∃ b : Module.Basis B ℝ (B → ℝ), ∀ i, b i = fun j => y (x i) j := by
  have h1 := enu_lif hM χ hst hA.clu.1 hx 0
  have h2 := y_li hM χ hm hst hA h1 fun i => lif_win hM χ (st := st) (m := m) 0 (x i)
  have h3 : (fun i => y (lif χ st m 0 (x i))) = fun i => y (x i) := funext fun i => y_lab hM χ hst he hA (hx.1 i) (lif_SL χ (st := st) (m := m) 0 (x i))
  rw [h3] at h2
  have h4 : LinearIndependent ℝ fun i => (fun j => y (x i) j : B → ℝ) :=
    h2.map' (Finsupp.lcoeFun : (B →₀ ℝ) →ₗ[ℝ] B → ℝ) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  have := hM.1
  refine ⟨basisOfLinearIndependentOfCardEqFinrank h4 (by simp), fun i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]⟩

variable {Q : (B → ℂ) → B → ℂ}

/-- **one cell, one wall, two points of the wall**: the two half turns end in one cell -/
theorem core (hC : CELLS cs Q) (hO : ONEWALL cs Q) (b : Module.Basis B ℝ (B → ℝ)) {Z Z₁ Z₂ : Set (B → ℂ)} (c0 : IsCell cs Q Z) (c1 : IsCell cs Q Z₁) (c2 : IsCell cs Q Z₂) {i i' k : B} (hik : i ≠ k) (hik' : i' ≠ k)
    (n1 : ∃ ε > 0, ∀ u, ‖u - b i‖ < ε → (u ∈ Kc Q Z ↔ u ∈ Co (fun i => b i))) (n2 : ∃ ε > 0, ∀ u, ‖u - b i'‖ < ε → (u ∈ Kc Q Z ↔ u ∈ Co (fun i => b i))) {w : B → ℝ} (hw : 0 < b.coord k w)
    (t1 : ∀ ε > 0, ∃ c : B → ℝ, (∀ j, j ≠ k → 0 < c j) ∧ c k = 0 ∧ ‖(fun j => ∑ i, c i * b i j) - b i‖ < ε ∧ Half cs Q Z Z₁ (fun j => ∑ i, c i * b i j) w)
    (t2 : ∀ ε > 0, ∃ c : B → ℝ, (∀ j, j ≠ k → 0 < c j) ∧ c k = 0 ∧ ‖(fun j => ∑ i, c i * b i j) - b i'‖ < ε ∧ Half cs Q Z Z₂ (fun j => ∑ i, c i * b i j) w) : Z₁ = Z₂ := by
  obtain ⟨ho, hc, -, -, -, -⟩ := hC Z c0
  obtain ⟨ε₁, e1, q1⟩ := wl_near ho hc hik n1
  obtain ⟨ε₂, e2, q2⟩ := wl_near ho hc hik' n2
  obtain ⟨c, h1, h2, h3, h4⟩ := t1 ε₁ e1
  obtain ⟨c', h1', h2', h3', h4'⟩ := t2 ε₂ e2
  exact (hO Z c0 (Wl (Kc Q Z) (b.coord k)) (b.coord k) w (wl_conv hc (side ho hc hik n1)) (fun η h => h.1) hw (fun η h => h.2)).2 _ (q1 c h1 h2 h3) _ (q2 c' h1' h2' h3') Z₁ Z₂ c1 c2 h4 h4'

include hM hm hst in
/-- **E6** -/
theorem flipkeep (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (hO : ONEWALL cs Q) {lam : Vx B → Set (Vx B) → Set (B → ℂ)} (hL : LABELS cs χ st m Q lam) : FLIPKEEP χ st m lam := by
  intro A A' v₀ v₀' c hw v hv v' hv' n n'
  obtain ⟨L1, -, L3, L4, -⟩ := hL
  have hw' := hw
  obtain ⟨C, C', b, b', c₀, y, y', f, f', h⟩ := TUBE.wd_of hM χ hm hst hw
  obtain ⟨w1, w2, w3, w4, w5⟩ := TUBE.wc_facts hM χ hm hst h.wc
  obtain ⟨s1, s2, s3, s4, s5⟩ := TUBE.wall1 hM χ hm hst hw
  have hLL := LL_ge hM χ hm
  have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨C, (TUBE.over_iff hM χ hm hst).2 ⟨y, f, h.fa⟩⟩
  have hF' : A' ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨C', (TUBE.over_iff hM χ hm hst).2 ⟨y', f', h.fa'⟩⟩
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h.fa.clu
  obtain ⟨k, hk, hku⟩ := hx.2 b h.wc.mem
  have hrem : ∀ j, j ≠ k → x j ∈ Rem χ st m C b := fun j hj => ⟨hx.1 j, fun e => hj (hku j (SL_symm hM χ hst e))⟩
  let x' : B → ℤ × B := Function.update x k b'
  have xk : x' k = b' := Function.update_self ..
  have xj : ∀ j, j ≠ k → x' j = x j := fun j hj => Function.update_of_ne hj ..
  have hx' : Enu χ st m C' x' := by
    have cls : ∀ a a' : ℤ × B, a ∈ Rem χ st m C b → SL χ st m a a' → a' ∈ Rem χ st m C b := fun a a' ha ⟨l, hl⟩ => hl ▸ (rem_pc hM χ hst h.fa.clu.1 b).sh a ha l
    refine ⟨fun j => ?_, fun a ha => ?_⟩
    · by_cases hj : j = k
      · rw [hj, xk]; exact w2
      · rw [xj j hj, h.wc.eq]; exact Or.inl (hrem j hj)
    · rw [h.wc.eq] at ha
      rcases ha with ha | ha
      · obtain ⟨j, hj, hju⟩ := hx.2 a ha.1
        have hjk : j ≠ k := fun e => ha.2 (SL_trans hM χ hst (SL_symm hM χ hst hk) (e ▸ hj))
        refine ⟨j, by dsimp only; rw [xj j hjk]; exact hj, fun i hi => ?_⟩
        dsimp only at hi
        by_cases hik : i = k
        · rw [hik, xk] at hi; exact absurd (cls a b' ha (SL_symm hM χ hst hi)) w5
        · rw [xj i hik] at hi; exact hju i hi
      · refine ⟨k, by dsimp only; rw [xk]; exact ha, fun i hi => ?_⟩
        dsimp only at hi
        by_contra hik
        rw [xj i hik] at hi
        exact w5 (cls _ _ (hrem i hik) (SL_trans hM χ hst hi (SL_symm hM χ hst ha)))
  obtain ⟨e, hbe⟩ := bas_ex' hM χ hm hst he h.fa hx
  obtain ⟨e', hbe'⟩ := bas_ex' hM χ hm hst he h.fa' hx'
  have eej : ∀ j, j ≠ k → e' j = e j := fun j hj => by rw [hbe, hbe', xj j hj, TUBE.wd_y hM χ hm hst h (hrem j hj)]
  have hpos : 0 < e'.coord k (-(e k)) := by
    have hyb : y (x k) = y b := (y_lab hM χ hst he h.fa (hx.1 k) hk).symm
    have g1 := h.fa.el b.1 b ((mem_Wn χ).2 ⟨h.wc.mem, by omega, by omega⟩)
    have g2 := h.fa'.el b.1 b' ((mem_Wn χ).2 ⟨w2, by have := h.wc.nx.lo; omega, by have := h.wc.nx.hi; omega⟩)
    have g3 : y b + y' b' = ∑ q ∈ Wn χ m (Rem χ st m C b) b.1, c₀ q • y q := by
      rw [g1, g2, h.el, ← map_add, h.wc.lr, map_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq' := (mem_Wn χ).1 hq
      rw [map_smul, h.fa.el b.1 q ((mem_Wn χ).2 ⟨hq'.1.1, hq'.2⟩)]
    have g4 : e k + e' k = ∑ q ∈ Wn χ m (Rem χ st m C b) b.1, c₀ q • (fun j => y q j : B → ℝ) := by
      rw [hbe, hbe', xk, hyb]
      have := congrArg (Finsupp.lcoeFun : (B →₀ ℝ) →ₗ[ℝ] B → ℝ) g3
      rw [map_add, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun q _ => map_smul _ _ _)
    have g5 : e'.coord k (e k + e' k) = 0 := by
      rw [g4, map_sum]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq' := ((mem_Wn χ).1 hq).1
      obtain ⟨j, hj, -⟩ := hx.2 q hq'.1
      have hjk : j ≠ k := fun h1 => hq'.2 (SL_trans hM χ hst (SL_symm hM χ hst hk) (h1 ▸ hj))
      have : (fun i => y q i : B → ℝ) = e' j := by rw [eej j hjk, hbe, y_lab hM χ hst he h.fa (hx.1 j) hj]
      rw [this, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg hjk, smul_zero]
    rw [map_add, show e'.coord k (e' k) = 1 by simp] at g5
    rw [map_neg]; linarith
  have hvx : ∀ v ∈ A, v ≠ v₀ → ∃ i, i ≠ k ∧ v = cl χ st m (x i) (y (x i)) ∧ v = cl χ st m (x' i) (y' (x' i)) := by
    intro v hv hn
    obtain ⟨a, ha, rfl⟩ := (h.fa.vec v).1 hv
    obtain ⟨i, hi, -⟩ := hx.2 a ha
    have e1 : cl χ st m a (y a) = cl χ st m (x i) (y (x i)) := ((TUBE.vtx_iff hM χ hst h.fa (hx.1 i)).2 hi).symm
    have hik : i ≠ k := fun e => hn (by rw [e1, e, h.hv]; exact (TUBE.vtx_iff hM χ hst h.fa (hx.1 k)).2 hk)
    exact ⟨i, hik, e1, by rw [e1, xj i hik, TUBE.wd_y hM χ hm hst h (hrem i hik)]⟩
  have hv0 : v₀ = cl χ st m (x k) (y (x k)) := by rw [h.hv]; exact ((TUBE.vtx_iff hM χ hst h.fa (hx.1 k)).2 hk).symm
  rw [hv0] at hw'
  have T : ∀ v ∈ A, v ≠ v₀ → ∃ i, i ≠ k ∧ IsCell cs Q (lam v A) ∧ IsCell cs Q (lam v A') ∧
      (∃ ε > 0, ∀ u, ‖u - e i‖ < ε → (u ∈ Kc Q (lam v A) ↔ u ∈ Co (fun i => e i))) ∧ (∃ ε > 0, ∀ u, ‖u - e' i‖ < ε → (u ∈ Kc Q (lam v A') ↔ u ∈ Co (fun i => e' i))) ∧
      ∀ ε > 0, ∃ c : B → ℝ, (∀ j, j ≠ k → 0 < c j) ∧ c k = 0 ∧ ‖(fun j => ∑ i, c i * e i j) - e i‖ < ε ∧ Half cs Q (lam v A) (lam v A') (fun j => ∑ i, c i * e i j) (e k) := by
    intro v hv hn
    obtain ⟨i, hik, e1, e2⟩ := hvx v hv hn
    refine ⟨i, hik, (L1 A hF v hv).1, (L1 A' hF' v ((s5 v).1 ⟨hv, hn⟩).1).1, ?_, ?_, ?_⟩
    · obtain ⟨ε, h1, h2⟩ := L3 C y f A x h.fa hx i
      have : (Co fun i => e i) = Cn y x := by unfold Co Cn; simp only [hbe]
      rw [this, hbe, e1]; exact ⟨ε, h1, h2⟩
    · obtain ⟨ε, h1, h2⟩ := L3 C' y' f' A' x' h.fa' hx' i
      have : (Co fun i => e' i) = Cn y' x' := by unfold Co Cn; simp only [hbe']
      rw [this, hbe', e2]; exact ⟨ε, h1, h2⟩
    · intro ε h1
      obtain ⟨η, ⟨c', a1, a2, rfl⟩, h3, h4⟩ := L4 C y f A x h.fa hx i k hik A' v₀' c hw' ε h1
      refine ⟨c', a1, a2, ?_, ?_⟩
      · simp only [hbe]; exact h3
      · rw [e1]; simp only [hbe]; exact h4
  obtain ⟨i, hik, c1, c2, n1, n2, t⟩ := T v hv n
  obtain ⟨i', hik', c1', c2', n1', n2', t'⟩ := T v' hv' n'
  constructor
  · intro heq
    rw [← heq] at n1' t'
    exact core hC hO e c1 c2 c2' hik hik' n1 n1' (by simp) t t'
  · intro heq
    rw [← heq] at n2' t'
    have se : ∀ c : B → ℝ, c k = 0 → (fun j => ∑ i, c i * e i j) = fun j => ∑ i, c i * e' i j := fun c hc => by
      ext j; refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i = k
      · rw [hi, hc, zero_mul, zero_mul]
      · rw [eej i hi]
    have back : ∀ {v : Vx B} {i : B}, i ≠ k → (∀ ε > 0, ∃ c : B → ℝ, (∀ j, j ≠ k → 0 < c j) ∧ c k = 0 ∧ ‖(fun j => ∑ i, c i * e i j) - e i‖ < ε ∧ Half cs Q (lam v A) (lam (v : Vx B) A') (fun j => ∑ i, c i * e i j) (e k)) →
        ∀ ε > 0, ∃ c : B → ℝ, (∀ j, j ≠ k → 0 < c j) ∧ c k = 0 ∧ ‖(fun j => ∑ i, c i * e' i j) - e' i‖ < ε ∧ Half cs Q (kj B '' lam v A') (kj B '' lam v A) (fun j => ∑ i, c i * e' i j) (-(e k)) := by
      intro v i hi h ε hε
      obtain ⟨c, h1, h2, h3, h4⟩ := h ε hε
      refine ⟨c, h1, h2, by rw [← se c h2, eej i hi]; exact h3, ?_⟩
      rw [← se c h2]; exact half_back hQ h4
    obtain ⟨i₂, hi₂, -, -, -, -, t₂⟩ := T v' hv' n'
    have key := core (Z₁ := kj B '' lam v A) (Z₂ := kj B '' lam v' A) hC hO e' (cell_kj hQ c2) (cell_kj hQ c1) (cell_kj hQ c1') hik hik'
      (by rw [kc_kj hQ]; exact n2) (by rw [kc_kj hQ]; exact n2') hpos (back hik t) (by
        have := back (v := v') (i := i') hik' (by intro ε hε; obtain ⟨c, q1, q2, q3, q4⟩ := t' ε hε; exact ⟨c, q1, q2, q3, by rw [← heq]; exact q4⟩)
        rw [← heq] at this; exact this)
    exact (Set.image_injective.2 (kj B).injective) key

end Main

theorem unitProof_FLIPKEEP : UNIT_FLIPKEEP := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst Q hQ hC hO lam hL
  exact flipkeep hM χ hm hst he hQ hC hO hL

end EVEN

end
