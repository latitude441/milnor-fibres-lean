/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.ThirdParty.Schoenflies.JordanSchoenflies
import Library.ThirdParty.Schoenflies.JordanClosed

/-!
# Section 7.2: discs in the plane that are cut by an arc

HAND PROOF. The theorem of Jordan and Schoenflies (`Library.ThirdParty.Schoenflies`, by Á. Begué) says: each homeomorphism between two Jordan curves of the plane extends to a homeomorphism of the plane.
`loop_homeo`: two closed curves `f, g` on `[0,1]` without double points give the homeomorphism `f(t) ↦ g(t)` of their images, so there is a homeomorphism `Φ` of the plane with `Φ(f(t)) = g(t)`.
`chord`: let `γ` be an arc in the closed unit disc `D` with the ends `e^(iα) ≠ e^(iβ)` on the circle and with all other points in the open disc, where `α < β < α + 2π`. Let `A_1, A_2` be the two arcs of the circle from `e^(iα)` to `e^(iβ)`. Take a homeomorphism `F` of the plane that takes `A_1 ∪ γ` to the upper half circle and its diameter, and `γ` to the diameter. Now `F(γ)` is a segment in the Jordan domain of `F(∂D)`, with only its ends on the curve. By the crosscut theorem the domain without `F(γ)` is the disjoint union of the domains of `F(A_1 ∪ γ)` and `F(A_2 ∪ γ)`. Apply the inverse of `F`, and take homeomorphisms `Φ_1, Φ_2` of the plane that take the unit circle to `A_1 ∪ γ` and to `A_2 ∪ γ`.

FIDELITY STATEMENT. Lemmas for `MilnorFibres.PlaneGraph.schoenflies_faces`. No cited hypothesis: the theorem of Schoenflies is proved in `Library.ThirdParty.Schoenflies`.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.DiscCuts
open Set Metric Topology

/-- a closed curve on `[0,1]` without double points -/
def Lp (f : ℝ → ℂ) : Prop := ContinuousOn f (Icc 0 1) ∧ f 0 = f 1 ∧ InjOn f (Ico 0 1)
/-- the unit circle, with angles -/
def ex (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
def κ : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph

theorem ex_cont : Continuous ex := Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
theorem ex_norm (θ : ℝ) : ‖ex θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
theorem ex_sphere (θ : ℝ) : ex θ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 (ex_norm θ)
theorem ex_ne (θ : ℝ) : ex θ ≠ 0 := Complex.exp_ne_zero _
theorem ex_add (θ θ' : ℝ) : ex (θ + θ') = ex θ * ex θ' := by unfold ex; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem ex_2pi (θ : ℝ) : ex (θ + 2 * Real.pi) = ex θ := by
  rw [ex_add]; unfold ex; push_cast; rw [Complex.exp_two_pi_mul_I, mul_one]
theorem ex_pi (θ : ℝ) : ex (θ + Real.pi) = -ex θ := by
  rw [ex_add]; unfold ex; rw [Complex.exp_pi_mul_I]; ring
theorem ex_sq (θ : ℝ) : ex θ ^ 2 = ex (2 * θ) := by rw [two_mul, ex_add, sq]
theorem ex_eq {θ θ' : ℝ} (h : ex θ = ex θ') (h1 : |θ - θ'| < 2 * Real.pi) : θ = θ' := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : θ = θ' + n * (2 * Real.pi) := by
    have : ((θ : ℂ) * Complex.I) = ((θ' + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this
  have h3 : |(n : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
    have : θ - θ' = n * (2 * Real.pi) := by rw [h2]; ring
    rw [this, abs_mul, abs_of_pos Real.two_pi_pos] at h1; linarith
  have h4 := lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
  have h5 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  rw [h2, h5]; simp
theorem ex_onto (α : ℝ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : ∃ θ ∈ Ico α (α + 2 * Real.pi), ex θ = z := by
  have h1 : ex z.arg = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz] at this; simpa [ex] using this
  refine ⟨toIcoMod Real.two_pi_pos α z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [← h1]
  have h2 : ∀ (n : ℤ) θ, ex (θ - n • (2 * Real.pi)) = ex θ := fun n θ => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    push_cast; rw [zsmul_eq_mul]; ring
  conv_lhs => rw [h1]
  rw [toIcoMod, h2, h1]

theorem lp_iff {f : ℝ → ℂ} : Lp f ↔ Schoenflies.IsLoop fun t => κ (f t) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨κ.continuous.comp_continuousOn h1, congrArg κ h2, fun s hs t ht h => h3 hs ht (κ.injective h)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, κ.injective h2, fun s hs t ht h => h3 hs ht (congrArg κ h)⟩
    have := κ.symm.continuous.comp_continuousOn h1
    refine this.congr fun t _ => (κ.symm_apply_apply _).symm

/-- the homeomorphism of the plane that takes one closed curve to another -/
theorem loop_homeo {f g : ℝ → ℂ} (hf : Lp f) (hg : Lp g) : ∃ F : ℂ ≃ₜ ℂ, ∀ t ∈ Icc (0 : ℝ) 1, F (f t) = g t := by
  have key : ∀ {f g : ℝ → ℂ}, Lp f → Lp g → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = f t → g s = g t := fun {f g} hf hg s hs t ht h => by
    rcases hs.2.eq_or_lt with h1 | h1 <;> rcases ht.2.eq_or_lt with h2 | h2
    · rw [h1, h2]
    · rw [h1, ← hf.2.1] at h
      have := hf.2.2 ⟨le_rfl, one_pos⟩ ⟨ht.1, h2⟩ h
      rw [h1, ← this, hg.2.1]
    · rw [h2, ← hf.2.1] at h
      have := hf.2.2 ⟨hs.1, h1⟩ ⟨le_rfl, one_pos⟩ h
      rw [h2, this, hg.2.1]
    · rw [hf.2.2 ⟨hs.1, h1⟩ ⟨ht.1, h2⟩ h]
  let p : ∀ f : ℝ → ℂ, Icc (0 : ℝ) 1 → (fun t => κ (f t)) '' Icc 0 1 := fun f t => ⟨κ (f t), t, t.2, rfl⟩
  have pc : ∀ {f}, Lp f → Continuous (p f) := fun {f} hf => (κ.continuous.comp (continuousOn_iff_continuous_restrict.1 hf.1)).subtype_mk _
  have ps : ∀ f, Function.Surjective (p f) := fun f => by rintro ⟨_, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have pq : ∀ {f}, Lp f → IsQuotientMap (p f) := fun {f} hf => (pc hf).isClosedMap.isQuotientMap (pc hf) (ps f)
  let φ : (fun t => κ (f t)) '' Icc 0 1 → (fun t => κ (g t)) '' Icc 0 1 := fun x => p g (Function.surjInv (ps f) x)
  have hφ : ∀ t, φ (p f t) = p g t := fun t => Subtype.ext (congrArg κ (key hf hg _ (Function.surjInv (ps f) (p f t)).2 _ t.2
    (κ.injective (congrArg Subtype.val (Function.surjInv_eq (ps f) (p f t))))))
  have φc : Continuous φ := (pq hf).continuous_iff.2 (by rw [show φ ∘ p f = p g from funext hφ]; exact pc hg)
  have φb : Function.Bijective φ := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨s, rfl⟩ := ps f x; obtain ⟨t, rfl⟩ := ps f y
      rw [hφ, hφ] at h
      exact Subtype.ext (congrArg κ (key hg hf _ s.2 _ t.2 (κ.injective (congrArg Subtype.val h))))
    · obtain ⟨t, rfl⟩ := ps g y; exact ⟨p f t, hφ t⟩
  haveI : CompactSpace ((fun t => κ (f t)) '' Icc 0 1) := (pq hf).surjective.compactSpace (pc hf)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ φb) φc
  obtain ⟨F, hF⟩ := Schoenflies.jordan_schoenflies_of_homeomorph (C := (fun t => κ (f t)) '' Icc 0 1) (C' := (fun t => κ (g t)) '' Icc 0 1) ⟨_, lp_iff.1 hf, rfl⟩ ⟨_, lp_iff.1 hg, rfl⟩ e
  refine ⟨(κ.trans F).trans κ.symm, fun t ht => ?_⟩
  show κ.symm (F (κ (f t))) = g t
  rw [hF (p f ⟨t, ht⟩)]
  show κ.symm (φ (p f ⟨t, ht⟩)).1 = g t
  rw [hφ]; exact κ.symm_apply_apply _

/-- the unit circle as a closed curve -/
def circ (t : ℝ) : ℂ := ex (2 * Real.pi * t)
theorem circ_lp : Lp circ := by
  refine ⟨(ex_cont.comp (by fun_prop)).continuousOn, ?_, fun s hs t ht h => ?_⟩
  · have := ex_2pi 0; unfold circ; rw [mul_zero, mul_one, ← this, zero_add]
  · have pp := Real.two_pi_pos
    have := ex_eq h (by rw [← mul_sub, abs_mul, abs_of_pos pp]; nth_rw 2 [← mul_one (2 * Real.pi)]; exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩) pp)
    exact mul_left_cancel₀ pp.ne' this
theorem circ_image : circ '' Icc 0 1 = sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (by rintro _ ⟨t, -, rfl⟩; exact ex_sphere _) fun z hz => ?_
  have pp := Real.two_pi_pos
  obtain ⟨θ, hθ, rfl⟩ := ex_onto 0 hz
  rw [zero_add] at hθ
  exact ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ.1 pp.le, (div_le_one pp).2 hθ.2.le⟩, by unfold circ; rw [mul_div_cancel₀ _ pp.ne']⟩

/-- a Jordan curve is the image of the circle under a homeomorphism of the plane -/
theorem loop_disc {f : ℝ → ℂ} (hf : Lp f) : ∃ F : ℂ ≃ₜ ℂ, F '' sphere 0 1 = f '' Icc 0 1 := by
  obtain ⟨F, hF⟩ := loop_homeo circ_lp hf
  refine ⟨F, ?_⟩
  rw [← circ_image, image_image]
  exact image_congr hF

theorem ext_conn : IsPreconnected {z : ℂ | 1 < ‖z‖} := by
  have : {z : ℂ | 1 < ‖z‖} = (fun p : ℝ × ℝ => (p.1 : ℂ) * ex p.2) '' (Ioi 1 ×ˢ univ) := by
    ext z; constructor
    · intro hz; exact ⟨(‖z‖, z.arg), ⟨hz, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      have hp : 1 < p.1 := hp
      show 1 < ‖(p.1 : ℂ) * ex p.2‖
      rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact hp
  rw [this]
  exact ((convex_Ioi _).prod convex_univ).isPreconnected.image _ (by unfold ex; fun_prop)

/-- the bounded domain of the image of the circle is the image of the disc -/
theorem inside_im (G : ℂ ≃ₜ Schoenflies.Plane) : Schoenflies.inside (G '' sphere 0 1) = G '' ball 0 1 := by
  have co : (G '' sphere (0 : ℂ) 1)ᶜ = G '' (sphere 0 1)ᶜ := (G.toEquiv.image_compl _).symm
  have cc : ∀ z ∈ (sphere (0 : ℂ) 1)ᶜ, connectedComponentIn (G '' sphere (0 : ℂ) 1)ᶜ (G z) = G '' connectedComponentIn (sphere 0 1)ᶜ z := fun z hz => by
    rw [co]; exact (G.image_connectedComponentIn hz).symm
  have sp : (sphere (0 : ℂ) 1)ᶜ ⊆ ball 0 1 ∪ {z | 1 < ‖z‖} := fun z hz => by
    rcases lt_or_gt_of_ne (show ‖z‖ ≠ 1 from fun h => hz (mem_sphere_zero_iff_norm.2 h)) with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · exact Or.inr h
  ext x
  obtain ⟨z, rfl⟩ := G.surjective x
  rw [G.injective.mem_set_image]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : z ∈ (sphere (0 : ℂ) 1)ᶜ := fun h => h1 ⟨z, h, rfl⟩
    refine (sp h1).resolve_right fun h3 => ?_
    rw [cc z h1] at h2
    have h4 : {w : ℂ | 1 < ‖w‖} ⊆ connectedComponentIn (sphere 0 1)ᶜ z := ext_conn.subset_connectedComponentIn h3 fun w hw h => by
      have hw : 1 < ‖w‖ := hw
      rw [mem_sphere_zero_iff_norm.1 h] at hw; exact lt_irrefl _ hw
    have h5 : Bornology.IsBounded (univ : Set Schoenflies.Plane) := by
      refine ((h2.subset (image_mono h4)).union ((isCompact_closedBall (0 : ℂ) 1).image G.continuous).isBounded).subset fun y _ => ?_
      obtain ⟨w, rfl⟩ := G.surjective y
      by_cases h : 1 < ‖w‖
      · exact Or.inl ⟨w, h, rfl⟩
      · exact Or.inr ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
    exact NormedSpace.unbounded_univ ℝ _ h5
  · intro h
    have h1 : z ∈ (sphere (0 : ℂ) 1)ᶜ := fun h' => by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 h'] at h; exact lt_irrefl _ h
    refine ⟨by rw [G.injective.mem_set_image]; exact h1, ?_⟩
    rw [cc z h1]
    refine ((isCompact_closedBall (0 : ℂ) 1).image G.continuous).isBounded.subset (image_mono ?_)
    refine Subset.trans ?_ ball_subset_closedBall
    refine IsPreconnected.subset_left_of_subset_union isOpen_ball (isOpen_lt continuous_const continuous_norm) ?_ ((connectedComponentIn_subset _ _).trans sp) ⟨z, mem_connectedComponentIn h1, h⟩ isPreconnected_connectedComponentIn
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    have hw' : 1 < ‖w‖ := hw'
    rw [mem_ball_zero_iff] at hw; linarith

/-- the arc of the circle from the angle `α` to the angle `β`, on `[0,1]` -/
def arc (α β : ℝ) (t : ℝ) : ℂ := ex (α + t * (β - α))
theorem arc_cont (α β : ℝ) : Continuous (arc α β) := ex_cont.comp (by fun_prop)
theorem arc_image {α β : ℝ} (h : α < β) : arc α β '' Icc 0 1 = ex '' Icc α β := by
  have h0 : 0 < β - α := by linarith
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨by nlinarith [mul_nonneg ht.1 h0.le], by nlinarith [mul_le_mul_of_nonneg_right ht.2 h0.le]⟩, rfl⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨(θ - α) / (β - α), ⟨div_nonneg (by linarith [hθ.1]) h0.le, (div_le_one h0).2 (by linarith [hθ.2])⟩, ?_⟩
    unfold arc; rw [div_mul_cancel₀ _ h0.ne']; congr 1; ring
theorem arc_inj {α β : ℝ} (h : α < β) (h' : β < α + 2 * Real.pi) : InjOn (arc α β) (Icc 0 1) := fun s hs t ht e => by
  have h0 : 0 < β - α := by linarith
  have := ex_eq e (by
    rw [show α + s * (β - α) - (α + t * (β - α)) = (s - t) * (β - α) by ring, abs_mul, abs_of_pos h0]
    have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
    nlinarith)
  have : (s - t) * (β - α) = 0 := by linarith
  linarith [(mul_eq_zero.1 this).resolve_right h0.ne']

/-- two arcs with common ends give a closed curve -/
theorem lp_cat {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hf' : InjOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hg' : InjOn g (Icc 0 1)) (h1 : f 1 = g 1) (h0 : g 0 = f 0)
    (hm : ∀ z ∈ f '' Icc 0 1, z ∈ g '' Icc 0 1 → z = f 0 ∨ z = f 1) : ∃ c : ℝ → ℂ, Lp c ∧ c '' Icc 0 1 = f '' Icc 0 1 ∪ g '' Icc 0 1 ∧ (∀ t ≤ 1 / 2, c t = f (2 * t)) := by
  have rv : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun {t} ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have im : (fun t => κ (g (1 - t))) '' Icc 0 1 = κ '' (g '' Icc 0 1) := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨_, rv ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨1 - t, rv ht, by simp⟩
  have im' : (fun t => κ (f t)) '' Icc 0 1 = κ '' (f '' Icc 0 1) := (image_image _ _ _).symm
  let F : ℝ → Schoenflies.Plane := fun t => κ (f t)
  let G : ℝ → Schoenflies.Plane := fun t => κ (g (1 - t))
  have mid : F 1 = G 0 := by show κ (f 1) = κ (g (1 - 0)); rw [sub_zero, h1]
  have L := Schoenflies.IsLoop.concatenate (f := F) (g := G) (κ.continuous.comp_continuousOn hf) (fun s hs t ht h => hf' hs ht (κ.injective h))
    (κ.continuous.comp_continuousOn (hg.comp (by fun_prop) fun t ht => rv ht)) (fun s hs t ht h => by have := hg' (rv hs) (rv ht) (κ.injective h); linarith) mid (by show κ (g (1 - 1)) = κ (f 0); rw [sub_self, h0])
    (fun z hz hz' => by
      replace hz : z ∈ κ '' (f '' Icc 0 1) := im' ▸ hz
      replace hz' : z ∈ κ '' (g '' Icc 0 1) := im ▸ hz'
      obtain ⟨w, hw, rfl⟩ := hz
      rw [κ.injective.mem_set_image] at hz'
      exact (hm w hw hz').imp (congrArg κ) (congrArg κ))
  have I := Schoenflies.image_concatenate (f := F) (g := G) mid
  refine ⟨fun t => κ.symm (Schoenflies.concatenate F G t), lp_iff.2 (by simpa using L), ?_, fun t ht => ?_⟩
  · rw [show (fun t => κ.symm (Schoenflies.concatenate F G t)) '' Icc 0 1 = κ.symm '' (Schoenflies.concatenate F G '' Icc 0 1) from (image_image _ _ _).symm]
    refine (congrArg (fun S => κ.symm '' S) I).trans ?_
    show κ.symm '' ((fun t => κ (f t)) '' Icc 0 1 ∪ (fun t => κ (g (1 - t))) '' Icc 0 1) = _
    have ks : ∀ S : Set ℂ, κ.symm '' (κ '' S) = S := fun S => by rw [image_image]; simp
    rw [im, im', image_union, ks, ks]
  · show κ.symm (Schoenflies.concatenate F G t) = _
    rw [Schoenflies.concatenate_of_le ht]; exact κ.symm_apply_apply _

/-- **an arc cuts the disc into two discs** -/
theorem chord {γ : ℝ → ℂ} {α β : ℝ} (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1)) (hb : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1) (h0 : γ 0 = ex α) (h1 : γ 1 = ex β) (hαβ : α < β) (hβ : β < α + 2 * Real.pi) :
    ∃ Φ₁ Φ₂ : ℂ ≃ₜ ℂ, Φ₁ '' sphere 0 1 = ex '' Icc α β ∪ γ '' Icc 0 1 ∧ Φ₂ '' sphere 0 1 = ex '' Icc β (α + 2 * Real.pi) ∪ γ '' Icc 0 1 ∧
      Φ₁ '' ball 0 1 ∪ Φ₂ '' ball 0 1 = ball 0 1 \ γ '' Icc 0 1 ∧ Disjoint (Φ₁ '' ball 0 1) (Φ₂ '' ball 0 1) := by
  have pp := Real.pi_pos
  -- the point of the arc on the circle
  have γs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sphere (0 : ℂ) 1 → t = 0 ∨ t = 1 := fun t ht h => by
    by_contra hn; push Not at hn
    have := hb t ⟨lt_of_le_of_ne ht.1 hn.1.symm, lt_of_le_of_ne ht.2 hn.2⟩
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 h] at this; exact lt_irrefl _ this
  have meet : ∀ α' β', ∀ z ∈ γ '' Icc 0 1, z ∈ arc α' β' '' Icc 0 1 → z = γ 0 ∨ z = γ 1 := by
    rintro α' β' _ ⟨t, ht, rfl⟩ ⟨s, -, hs⟩
    exact (γs t ht (by rw [← hs]; exact ex_sphere _)).imp (congrArg γ) (congrArg γ)
  have a0 : arc α β 0 = γ 0 := by rw [h0]; unfold arc; rw [zero_mul, add_zero]
  have a1 : arc α β 1 = γ 1 := by rw [h1]; unfold arc; congr 1; ring
  let g2 : ℝ → ℂ := fun t => arc β (α + 2 * Real.pi) (1 - t)
  have rv : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun {t} ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have g2i : g2 '' Icc 0 1 = ex '' Icc β (α + 2 * Real.pi) := by
    rw [← arc_image hβ]
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, rv ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, rv ht, by show arc _ _ (1 - (1 - t)) = _; rw [sub_sub_cancel]⟩
  have b0 : g2 0 = γ 0 := by rw [h0, ← ex_2pi]; show ex _ = _; congr 1; ring
  have b1 : g2 1 = γ 1 := by rw [h1]; show ex _ = _; congr 1; ring
  have g2n : InjOn g2 (Icc 0 1) := fun s hs t ht e => by have := arc_inj hβ (by linarith) (rv hs) (rv ht) e; linarith
  have g2c : Continuous g2 := (arc_cont _ _).comp (by fun_prop)
  have cover : ex '' Icc α β ∪ ex '' Icc β (α + 2 * Real.pi) = sphere 0 1 := by
    refine Subset.antisymm (union_subset (by rintro _ ⟨t, -, rfl⟩; exact ex_sphere _) (by rintro _ ⟨t, -, rfl⟩; exact ex_sphere _)) fun z hz => ?_
    obtain ⟨θ, hθ, rfl⟩ := ex_onto α hz
    rcases le_total θ β with h | h
    · exact Or.inl ⟨θ, ⟨hθ.1, h⟩, rfl⟩
    · exact Or.inr ⟨θ, ⟨h, hθ.2.le⟩, rfl⟩
  have inter : ex '' Icc α β ∩ ex '' Icc β (α + 2 * Real.pi) = {γ 0, γ 1} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, e⟩
      rcases eq_or_ne (t - s) (2 * Real.pi) with h | h
      · left; rw [h0]; congr 1; linarith [hs.1, ht.2]
      · right
        have := ex_eq e (abs_lt.2 ⟨by linarith [hs.2, ht.1], lt_of_le_of_ne (by linarith [hs.1, ht.2]) h⟩)
        show ex s = γ 1
        rw [h1]; congr 1; linarith [hs.2, ht.1]
    · rintro z (rfl | rfl)
      · exact ⟨⟨α, ⟨le_rfl, hαβ.le⟩, h0.symm⟩, α + 2 * Real.pi, ⟨hβ.le, le_rfl⟩, by rw [ex_2pi, h0]⟩
      · exact ⟨⟨β, ⟨hαβ.le, le_rfl⟩, h1.symm⟩, β, ⟨le_rfl, hβ.le⟩, h1.symm⟩
  obtain ⟨c1, L1, I1, H1⟩ := lp_cat hγ hi (arc_cont α β).continuousOn (arc_inj hαβ hβ) a1.symm a0 (meet α β)
  obtain ⟨c2, L2, I2, -⟩ := lp_cat hγ hi g2c.continuousOn g2n b1.symm b0 (fun z hz hz' => meet β (α + 2 * Real.pi) z hz (by rw [arc_image hβ, ← g2i]; exact hz'))
  rw [arc_image hαβ, union_comm] at I1
  rw [g2i, union_comm] at I2
  obtain ⟨Φ₁, P1⟩ := loop_disc L1
  obtain ⟨Φ₂, P2⟩ := loop_disc L2
  rw [I1] at P1; rw [I2] at P2
  -- the upper half circle and its diameter
  let s0 : ℝ → ℂ := fun t => ((-1 + 2 * t : ℝ) : ℂ)
  let s1 : ℝ → ℂ := arc Real.pi 0
  have s0c : Continuous s0 := Complex.continuous_ofReal.comp (by fun_prop)
  have s0i : InjOn s0 (Icc 0 1) := fun s _ t _ e => by have := Complex.ofReal_injective e; linarith
  have p1 : ex Real.pi = -1 := Complex.exp_pi_mul_I
  have p0 : ex 0 = 1 := by unfold ex; simp
  obtain ⟨c3, L3, -, H3⟩ := lp_cat (f := s0) (g := s1) s0c.continuousOn s0i (arc_cont _ _).continuousOn (fun s hs t ht e => by
      have := ex_eq e (by
        rw [show Real.pi + s * (0 - Real.pi) - (Real.pi + t * (0 - Real.pi)) = (t - s) * Real.pi by ring, abs_mul, abs_of_pos pp]
        have : |t - s| ≤ 1 := abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
        nlinarith)
      have : (t - s) * Real.pi = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_right pp.ne'])
    (by show ((-1 + 2 * 1 : ℝ) : ℂ) = ex (Real.pi + 1 * (0 - Real.pi)); rw [show Real.pi + 1 * (0 - Real.pi) = 0 by ring, p0]; norm_num)
    (by show ex (Real.pi + 0 * (0 - Real.pi)) = ((-1 + 2 * 0 : ℝ) : ℂ); rw [zero_mul, add_zero, p1]; norm_num)
    (by
      rintro _ ⟨t, ht, rfl⟩ ⟨s, -, hs⟩
      have h2 : ‖s0 t‖ = 1 := by rw [← hs]; exact ex_norm _
      rw [show s0 t = ((-1 + 2 * t : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_eq one_pos.le] at h2
      rcases h2 with h2 | h2
      · right; show ((_ : ℝ) : ℂ) = ((_ : ℝ) : ℂ); congr 1; linarith
      · left; show ((_ : ℝ) : ℂ) = ((_ : ℝ) : ℂ); congr 1; linarith)
  obtain ⟨F, hF⟩ := loop_homeo L1 L3
  have Fγ : ∀ t ∈ Icc (0 : ℝ) 1, F (γ t) = ((-1 + 2 * t : ℝ) : ℂ) := fun t ht => by
    have := hF (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [H1 _ (by linarith [ht.2]), H3 _ (by linarith [ht.2])] at this
    rw [show 2 * (t / 2) = t by ring] at this; exact this
  let G : ℂ ≃ₜ Schoenflies.Plane := F.trans κ
  have ends : (G '' (γ '' Icc 0 1)) \ {G (γ 0), G (γ 1)} ⊆ G '' ball 0 1 := by
    rintro _ ⟨⟨_, ⟨t, ht, rfl⟩, rfl⟩, hn⟩
    refine ⟨_, hb t ⟨lt_of_le_of_ne ht.1 fun h => hn (Or.inl (by rw [h])), lt_of_le_of_ne ht.2 fun h => hn (Or.inr (by rw [h]; rfl))⟩, rfl⟩
  have seg : G '' (γ '' Icc 0 1) = segment ℝ (κ (-1)) (κ 1) := by
    rw [segment_eq_image', image_image]
    refine image_congr fun t ht => ?_
    show κ (F (γ t)) = _
    rw [Fγ t ht]
    have k : ∀ z : ℂ, κ z = Complex.orthonormalBasisOneI.repr z := fun z => rfl
    rw [k, k, k, ← map_sub, ← map_smul, ← map_add]
    congr 1; rw [Complex.real_smul]; push_cast; ring
  have cr : Schoenflies.IsCrosscut (G '' sphere 0 1) (G '' (γ '' Icc 0 1)) (G (γ 0)) (G (γ 1)) :=
    { curve := ⟨fun t => G (circ t), ⟨G.continuous.comp_continuousOn circ_lp.1, congrArg G circ_lp.2.1, fun s hs t ht h => circ_lp.2.2 hs ht (G.injective h)⟩, by
        rw [← circ_image, image_image]⟩
      arc := ⟨fun t => G (γ t), G.continuous.comp_continuousOn hγ, fun s hs t ht h => hi hs ht (G.injective h), by rw [image_image], rfl, rfl⟩
      polygonal := by rw [seg]; exact Schoenflies.isPolygonal_segment _ _
      left_mem := ⟨_, by rw [h0]; exact ex_sphere _, rfl⟩
      right_mem := ⟨_, by rw [h1]; exact ex_sphere _, rfl⟩
      sdiff_subset := by rw [inside_im]; exact ends }
  have cu : Schoenflies.IsCutPair (G '' sphere 0 1) (G (γ 0)) (G (γ 1)) (G '' (ex '' Icc α β)) (G '' (ex '' Icc β (α + 2 * Real.pi))) :=
    { fst := ⟨fun t => G (arc α β t), G.continuous.comp_continuousOn (arc_cont _ _).continuousOn, fun s hs t ht h => arc_inj hαβ hβ hs ht (G.injective h), by rw [← arc_image hαβ, image_image], congrArg G a0, congrArg G a1⟩
      snd := ⟨fun t => G (g2 t), G.continuous.comp_continuousOn g2c.continuousOn, fun s hs t ht h => g2n hs ht (G.injective h), by rw [← g2i, image_image], congrArg G b0, congrArg G b1⟩
      union_eq := by rw [← image_union, cover]
      inter_eq := by rw [← image_inter G.injective, inter, image_pair] }
  obtain ⟨T1, T2, -⟩ := Schoenflies.crosscut_theorem cr cu
  have i1 : Schoenflies.inside (G '' (ex '' Icc α β) ∪ G '' (γ '' Icc 0 1)) = G '' (Φ₁ '' ball 0 1) := by
    rw [← image_union, ← P1, image_image, image_image]; exact inside_im (Φ₁.trans G)
  have i2 : Schoenflies.inside (G '' (ex '' Icc β (α + 2 * Real.pi)) ∪ G '' (γ '' Icc 0 1)) = G '' (Φ₂ '' ball 0 1) := by
    rw [← image_union, ← P2, image_image, image_image]; exact inside_im (Φ₂.trans G)
  rw [i1, i2, inside_im, ← image_diff G.injective, ← image_union] at T1
  rw [i1, i2, disjoint_image_iff G.injective] at T2
  exact ⟨Φ₁, Φ₂, P1, P2, (G.injective.image_injective T1).symm, T2⟩
end MilnorFibres.DiscCuts
end
#print axioms MilnorFibres.DiscCuts.chord
