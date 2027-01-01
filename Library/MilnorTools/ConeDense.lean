/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PeriodOdd
public import Library.MilnorTools.OmmNonneg
public import Library.MilnorTools.FrameSymm
public import Library.MilnorTools.InvarianceConv
public import Library.MilnorTools.GoodFormRestrictS

@[expose] public section

/-!
# The cone over the first copy lies in the set of real limits

HAND PROOF. The main theorem is `setcmp`, for m odd, m ≥ 2, and W irreducible. There is a period homeomorphism Φ' with all its clauses. Let K₁ be the set of the points that Φ' carries into the cone over the first copy. Then K₁ is a cone and has a regular point. In each root system with the Gram matrix of W, each point of K₁ is in the set `SIG1S`: the flat transport of the wall-flat fields along a path to the point has a real limit.
(1) The period map with its real form at each odd level m ≥ 3 comes from an earlier theorem (`pkg_odd`).
(2) The gradient of a solution is flat for the connection of level m (`sol_flat`). Flat gradients along a path off the mirrors are determined by their start, by uniqueness for linear differential equations (`flat_uniq`, `ode_eq`).
(3) Let u be regular and let x be in the closure of an open convex set of regular points. There is a path from u to x that is regular for t < 1, is in the set for t ≥ 1/2 and is a line at the end (`path_ex`). To find it, move the segment in the complex direction and avoid finitely many real parameters.
(4) A member of the real form stays a member along the path (`trans`).
(5) Assume that the members of the real form have real values at the regular points of a set T near x. Then the limit of the flat transport is real (`reach`). The transport is the gradient of one solution F on a sector. By the Euler identity the value of the gradient on the point is κF. F has a continuous extension to the closure and is real on T.
(6) T meets one sector with x in its closure (`sector`), because there are only finitely many sign patterns.
(7) The regular points are dense in K₁ (`cone_dense`). At a regular point of K₁ all members of the real form have real values, since the flat coordinates are real there and a real invertible matrix changes the frames (`real_reg`).
(8) A wall-flat field, times i^m for the nodes of one colour, starts as the gradient of a member of the real form (`wall_start`). The solution with this gradient is 0 on the wall and real at the weight, so it is a real multiple of one basis function.
(9) Steps (3) to (8) give the inclusion (`cone_sub`).
(10) The file also proves that the cone over the first copy is the zero set of the second coordinates (`cone_iff`), is closed (`cone_closed`), and is stable under W (`cone_W`) and under the square of the rotation (`cone_rot`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/


set_option autoImplicit false

namespace L101ODD

open ODDPLAN

theorem vertexP : UNIT_VERTEXP IsStd fun m => Odd m ∧ 2 ≤ m :=
  VTX.vertexP_of_units VTX.unitProof_SEC (LASTJ.regk_start MPO.start) LASTJ.ext_closed LASTJ.unit_asm MOVEU.unitProof_MOVE

/-- the package of the period theorem at every odd level `m ≥ 3`, in every rank -/
theorem pkg_odd : ∀ n m : ℕ, Odd m ∧ 2 ≤ m → PTP IsStd m n := pkg_odd_pair unit_one_std vertexP rank2P_std

end L101ODD

open Topology Filter Set

namespace SETCMP

section Ode

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem ode_eq {a b : ℝ} {A : ℝ → F →L[ℂ] F} (hA : ContinuousOn A (Icc a b)) {f g : ℝ → F} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ t ∈ Ioo a b, HasDerivAt f (A t (f t)) t) (hg' : ∀ t ∈ Ioo a b, HasDerivAt g (A t (g t)) t) {t₀ : ℝ} (ht : t₀ ∈ Ico a b) (h : f t₀ = g t₀) :
    EqOn f g (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hab : a < b := lt_of_le_of_lt ht.1 ht.2
  have hv : ∀ t ∈ Icc a b, LipschitzOnWith C.toNNReal (fun x => A t x) univ := fun t ht =>
    ((A t).lipschitz.weaken (by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hC t ht).trans (Real.le_coe_toNNReal C))).lipschitzOnWith
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0
    have key : ∀ f : ℝ → F, ContinuousOn f (Icc a b) → (∀ t ∈ Ioo a b, HasDerivAt f (A t (f t)) t) → ∀ t ∈ Ico a b, HasDerivWithinAt f (A t (f t)) (Ici t) t := fun f hf hf' t ht => by
      rcases eq_or_lt_of_le ht.1 with h1 | h1
      · subst h1
        refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo a b) (fun t ht => (hf' t ht).differentiableAt.differentiableWithinAt)
          ((hf a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hab) ?_
        have h2 : ContinuousWithinAt (fun t => A t (f t)) (Ioo a b) a := ((hA a ⟨le_rfl, hab.le⟩).clm_apply (hf a ⟨le_rfl, hab.le⟩)).mono Ioo_subset_Icc_self
        have h3 : 𝓝[>] a = 𝓝[Ioo a b] a := (nhdsWithin_Ioo_eq_nhdsGT hab).symm
        rw [h3]
        refine Tendsto.congr' ?_ h2
        filter_upwards [self_mem_nhdsWithin] with t ht using (hf' t ht).deriv.symm
      · exact (hf' t ⟨h1, ht.2⟩).hasDerivWithinAt
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => A t x) (s := fun _ => univ) (fun t ht => hv t ⟨ht.1, ht.2.le⟩) hf (key f hf hf') (fun _ _ => mem_univ _) hg (key g hg hg') (fun _ _ => mem_univ _) h
  · exact ODE_solution_unique_of_mem_Icc (v := fun t x => A t x) (s := fun _ => univ) (fun t ht => hv t ⟨ht.1.le, ht.2.le⟩) ⟨h0, ht.2⟩ hf hf' (fun _ _ => mem_univ _) hg hg' (fun _ _ => mem_univ _) h

end Ode

section Path

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

theorem path_ex {L : Set (Z →L[ℂ] ℂ)} (hL : L.Finite) {S : Set Z} (hS : IsOpen S) (hc : Convex ℝ S) (h0 : ∀ l ∈ L, ∀ z ∈ S, l z ≠ 0) {u x : Z} (hu : ∀ l ∈ L, l u ≠ 0)
    (hx : x ∈ closure S) (hne : S.Nonempty) :
    ∃ c : ℝ → Z, ContDiff ℝ 1 c ∧ c 0 = u ∧ c 1 = x ∧ (∀ t ∈ Ico (0 : ℝ) 1, ∀ l ∈ L, l (c t) ≠ 0) ∧ (∀ t ∈ Ico (1 / 2 : ℝ) 1, c t ∈ S) ∧
      ∃ v, ∀ t ∈ Icc (1 / 2 : ℝ) 1, c t = x + (1 - t) • v := by
  obtain ⟨y, hy⟩ := hne
  let z : ℝ → ℝ → ℂ := fun τ s => (s : ℂ) + ((τ * (s * (1 - s)) : ℝ) : ℂ) * Complex.I
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, ∀ l ∈ L, ∀ s ∈ Ioo (0 : ℝ) 1, l u + z τ s * l (y - u) ≠ 0 := by
    have hfin : (⋃ l ∈ L, {τ : ℝ | ∃ s ∈ Ioo (0 : ℝ) 1, l u + z τ s * l (y - u) = 0}).Finite := by
      refine hL.biUnion fun l hl => Set.Subsingleton.finite ?_
      rintro τ₁ ⟨s₁, h1, e1⟩ τ₂ ⟨s₂, h2, e2⟩
      have hd : l (y - u) ≠ 0 := fun h => hu l hl (by rw [h, mul_zero, add_zero] at e1; exact e1)
      have e3 : z τ₁ s₁ = z τ₂ s₂ := mul_right_cancel₀ hd (by linear_combination e1 - e2)
      have e4 : s₁ = s₂ := by
        have := congrArg Complex.re e3
        simpa only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using this
      have e5 : τ₁ * (s₁ * (1 - s₁)) = τ₂ * (s₂ * (1 - s₂)) := by
        have := congrArg Complex.im e3
        simpa only [z, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add, add_zero] using this
      rw [← e4] at e5
      exact mul_right_cancel₀ (mul_ne_zero h1.1.ne' (by linarith [h1.2])) e5
    obtain ⟨τ, h⟩ := hfin.infinite_compl.nonempty
    refine ⟨τ, fun l hl s hs he => h (mem_biUnion hl ⟨s, hs, he⟩)⟩
  let γ₁ : ℝ → Z := fun t => u + z τ (2 * t) • (y - u)
  let γ₂ : ℝ → Z := fun t => x + (1 - t) • (y - x)
  have hz : ContDiff ℝ 1 (z τ) := by
    refine Complex.ofRealCLM.contDiff.add (ContDiff.mul (Complex.ofRealCLM.contDiff.comp ?_) contDiff_const)
    exact contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have g1 : ContDiff ℝ 1 γ₁ := contDiff_const.add ((hz.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)
  have g2 : ContDiff ℝ 1 γ₂ := contDiff_const.add ((contDiff_const.sub contDiff_id).smul contDiff_const)
  have g3 : ∀ t ∈ Ico (0 : ℝ) 1, γ₂ t ∈ S := fun t ht => by
    have := hc.add_smul_sub_mem_interior' hx (by rwa [hS.interior_eq]) (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rwa [hS.interior_eq] at this
  have g4 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ l ∈ L, l (γ₁ t) ≠ 0 := fun t ht l hl => by
    have e : l (γ₁ t) = l u + z τ (2 * t) * l (y - u) := by simp only [γ₁, map_add, map_smul, smul_eq_mul]
    rw [e]
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa [z] using hu l hl
    rcases eq_or_lt_of_le ht.2 with h' | h'
    · rw [h']; have := h0 l hl y hy; simpa [z] using this
    · exact hτ l hl _ ⟨by linarith, by linarith⟩
  have g5 : γ₁ (1 / 2) = y := by simp [γ₁, z]
  obtain ⟨η, hη, g6⟩ : ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Icc (1 / 2 - η) (1 / 2), γ₁ t ∈ S := by
    have h1 : ∀ᶠ t in 𝓝 (1 / 2 : ℝ), γ₁ t ∈ S := g1.continuous.continuousAt.eventually (hS.mem_nhds (by rw [g5]; exact hy))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨min (δ / 2) (1 / 4), ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, fun t ht => h2 t ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1, min_le_left (δ / 2) (1 / 4)], by linarith [ht.2]⟩
  let φ : ℝ → ℝ := fun t => Real.smoothTransition ((t - (1 / 2 - η)) / η)
  have p1 : ContDiff ℝ 1 φ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have p2 : ∀ t, t ≤ 1 / 2 - η → φ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.1.le)
  have p3 : ∀ t, 1 / 2 ≤ t → φ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le ((one_le_div hη.1).2 (by linarith))
  have p4 : ∀ t, 0 ≤ φ t ∧ φ t ≤ 1 := fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let c : ℝ → Z := fun t => (1 - φ t) • γ₁ t + φ t • γ₂ t
  have q1 : ∀ t, 1 / 2 ≤ t → c t = γ₂ t := fun t ht => by simp [c, p3 t ht]
  have q2 : ∀ t, t ≤ 1 / 2 - η → c t = γ₁ t := fun t ht => by simp [c, p2 t ht]
  refine ⟨c, ((contDiff_const.sub p1).smul g1).add (p1.smul g2), ?_, ?_, fun t ht l hl => ?_, fun t ht => ?_, y - x, fun t ht => q1 t ht.1⟩
  · rw [q2 0 (by linarith [hη.2])]; simp [γ₁, z]
  · rw [q1 1 (by norm_num)]; simp [γ₂]
  · rcases le_total t (1 / 2 - η) with h | h
    · rw [q2 t h]; exact g4 t ⟨ht.1, by linarith [hη.1]⟩ l hl
    rcases le_total t (1 / 2) with h' | h'
    · exact h0 l hl _ (hc (g6 t ⟨h, h'⟩) (g3 t ht) (by linarith [(p4 t).2]) (p4 t).1 (by ring))
    · rw [q1 t h']; exact h0 l hl _ (g3 t ht)
  · rw [q1 t ht.1]; exact g3 t ⟨by linarith [ht.1], ht.2⟩

end Path

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (NoMirror)

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open BOUNDM (Goodm BVm)

section Flat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

local notation "Z" => (B → ℂ)

local notation "Z'" => ((B → ℂ) →L[ℂ] ℂ)

/-- the connection of level `m` on the gradients -/
noncomputable def Lam (cs : CoxeterSystem M W) (m : ℕ) (z ξ : Z) : Z' →L[ℂ] Z' :=
  ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then ((m : ℂ) * (pr M u.1 ξ / pr M u.1 z)) • (ContinuousLinearMap.apply ℂ ℂ (cv u.1)).smulRight (pr M u.1) else 0

theorem Lam_apply (z ξ η : Z) (l : Z') : Lam cs m z ξ l η = ∑ u : Lbl cs, open Classical in if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ / pr M u.1 z) * (l (cv u.1) * pr M u.1 η) else 0 := by
  unfold Lam
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

/-- `l` is flat along the path `c` on `[a, b]` -/
def FlatL (cs : CoxeterSystem M W) (m : ℕ) (c : ℝ → Z) (l : ℝ → Z') (a b : ℝ) : Prop :=
  ContinuousOn l (Icc a b) ∧ ∀ t ∈ Ioo a b, HasDerivAt l (Lam cs m (c t) (deriv c t) (l t)) t

theorem FlatL.mono {c : ℝ → Z} {l : ℝ → Z'} {a b a' b' : ℝ} (h : FlatL cs m c l a b) (h1 : a ≤ a') (h2 : b' ≤ b) : FlatL cs m c l a' b' :=
  ⟨h.1.mono (Icc_subset_Icc h1 h2), fun t ht => h.2 t ⟨h1.trans_lt ht.1, ht.2.trans_le h2⟩⟩

theorem sol_deriv {f : Z → ℂ} {z : Z} (hf : IsSolm cs χ m f z) : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) z) z ∧ ∀ ξ, fderiv ℂ (fderiv ℂ f) z ξ = Lam cs m z ξ (fderiv ℂ f z) := by
  have h1 : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) z) z := hf.1.fderiv.differentiableAt.hasFDerivAt
  refine ⟨h1, fun ξ => ContinuousLinearMap.ext fun η => ?_⟩
  have h2 : HasFDerivAt (fun w => fderiv ℂ f w η) ((ContinuousLinearMap.apply ℂ ℂ η).comp (fderiv ℂ (fderiv ℂ f) z)) z := (ContinuousLinearMap.apply ℂ ℂ η).hasFDerivAt.comp z h1
  have h3 := hf.2.self_of_nhds.1 ξ η
  rw [h2.fderiv] at h3
  rw [Lam_apply]
  refine Eq.trans ?_ (h3.trans (Finset.sum_congr rfl fun u _ => ?_))
  · rfl
  · split_ifs
    · ring
    · rfl

theorem sol_flat {c : ℝ → Z} (hc : ContDiff ℝ 1 c) {f : Z → ℂ} {a b : ℝ} (h : ∀ t ∈ Icc a b, IsSolm cs χ m f (c t)) : FlatL cs m c (fun t => fderiv ℂ f (c t)) a b := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · exact ((sol_deriv (h t ht)).1.continuousAt.comp hc.continuous.continuousAt).continuousWithinAt
  · obtain ⟨h1, h2⟩ := sol_deriv (h t ⟨ht.1.le, ht.2.le⟩)
    have h3 := (h1.restrictScalars ℝ).comp_hasDerivAt t (hc.differentiable one_ne_zero t).hasDerivAt
    rw [← h2]
    exact h3

theorem smul_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℝ → ℂ} {S : Set ℝ} (hg : ContinuousOn g S) (v : F) : ContinuousOn (fun t => g t • v) S := hg.smul continuousOn_const

theorem flat_uniq {c : ℝ → Z} (hc : ContDiff ℝ 1 c) {a b : ℝ} (hr : ∀ t ∈ Icc a b, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (c t) ≠ 0) {l l' : ℝ → Z'} (h : FlatL cs m c l a b) (h' : FlatL cs m c l' a b)
    {t₀ : ℝ} (ht : t₀ ∈ Ico a b) (h0 : l t₀ = l' t₀) : EqOn l l' (Icc a b) := by
  refine ode_eq (A := fun t => Lam cs m (c t) (deriv c t)) ?_ h.1 h'.1 h.2 h'.2 ht h0
  unfold Lam
  refine continuousOn_finsetSum _ fun u _ => ?_
  split_ifs with hu
  · have h1 : ContinuousOn (fun t => pr M u.1 (deriv c t)) (Icc a b) := ((pr M u.1).continuous.comp (hc.continuous_deriv le_rfl)).continuousOn
    have h2 : ContinuousOn (fun t => pr M u.1 (c t)) (Icc a b) := ((pr M u.1).continuous.comp hc.continuous).continuousOn
    have h3 : ContinuousOn (fun t => (m : ℂ) * (pr M u.1 (deriv c t) / pr M u.1 (c t))) (Icc a b) := continuousOn_const.mul (h1.div h2 fun t ht => hr t ht u hu)
    exact smul_cont (F := ((B → ℂ) →L[ℂ] ℂ) →L[ℂ] (B → ℂ) →L[ℂ] ℂ) h3 _
  · exact continuousOn_const

theorem solm_near {f : Z → ℂ} {z : Z} (h : IsSolm cs χ m f z) : ∀ᶠ z' in 𝓝 z, IsSolm cs χ m f z' :=
  (h.1.eventually_analyticAt.and h.2.eventually_nhds).mono fun _ h => ⟨h.1, h.2⟩

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem reg_iff' {z : Z} : (∃ e : Reg cs, vc cs e.1 = z) ↔ ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 z ≠ 0 := by
  constructor
  · rintro ⟨e, rfl⟩ u hu; exact CLMAXI.reg_ne e u hu
  · intro h
    obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
    refine ⟨⟨toVC cs v, (CLJOIN.prodF_reg cs (toVC cs v)).1 ?_⟩, rfl⟩
    exact (CLJOIN.prodF_iff cs _).2 h

/-- `l` is the gradient at `z` of a member of the real form -/
def GR (R : Reg cs → Set ((B → ℂ) → ℂ)) (z : Z) (l : Z') : Prop := ∃ e : Reg cs, vc cs e.1 = z ∧ ∃ f ∈ R e, fderiv ℂ f z = l

theorem sol_comb' {q : (B → ℂ) → B → ℂ} {z : B → ℂ} (hq : ∀ i, IsSolm cs χ m (fun z => q z i) z) (d : B → ℂ) : IsSolm cs χ m (fun z => ∑ i, d i * q z i) z := by
  have h := (SOLM.sol_comb cs χ m (SOLM.isSol_zero cs χ m z) hq fun i => -d i).1
  refine SOLM.isSol_congr cs χ m (Eventually.of_forall fun z => ?_) h
  simp

theorem trans {c : ℝ → Z} (hR : IsRealFormm cs χ m R) (hc : ContDiff ℝ 1 c) (hr : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (c t) ≠ 0) {l : ℝ → Z'}
    (hl : ∀ b < 1, FlatL cs m c l 0 b) (h0 : GR R (c 0) (l 0)) : ∀ t ∈ Ico (0 : ℝ) 1, GR R (c t) (l t) := by
  refine RAY.const_along isPreconnected_Ico (p := fun t => GR R (c t) (l t)) (fun t ht => ?_) ⟨le_rfl, one_pos⟩ h0
  obtain ⟨e, he⟩ := reg_iff'.2 (hr t ht)
  obtain ⟨q, hq, hq2⟩ := hR.1 e
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), (∀ i, IsSolm cs χ m (fun z => q z i) z) ∧ ∀ e' : Reg cs, vc cs e'.1 = z → ∀ f, f ∈ R e' ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e'.1), f z = ∑ i, (c i : ℂ) * q z i := by
    refine (eventually_all.2 fun i => solm_near (hq.1 i)).and ((CLMAXI.ev_iff (p := fun z => ∀ e' : Reg cs, vc cs e'.1 = z → ∀ f, f ∈ R e' ↔ ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e'.1), f z = ∑ i, (c i : ℂ) * q z i)).1 ?_)
    filter_upwards [hq2] with e' h e'' he''
    have : e'' = e' := CLMAXI.rv_emb.injective he''
    rw [this]; exact h
  rw [he] at h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuous.continuousAt.eventually h1)
  set a := max 0 (t - δ / 2) with ha
  set b := min ((t + 1) / 2) (t + δ / 2) with hb
  have a0 : 0 ≤ a := le_max_left _ _
  have at' : a ≤ t := max_le ht.1 (by linarith)
  have tb : t < b := lt_min (by linarith [ht.2]) (by linarith)
  have b1 : b < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith [ht.2])
  have h3 : ∀ s ∈ Icc a b, _ := fun s hs => h2 s (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hs.1, le_max_right 0 (t - δ / 2)], by linarith [hs.2, min_le_right ((t + 1) / 2) (t + δ / 2)]⟩)
  have key : ∀ s ∈ Ico a b, ∀ s' ∈ Ico a b, GR R (c s) (l s) → GR R (c s') (l s') := by
    rintro s hs s' hs' ⟨e₁, h4, f, h5, h6⟩
    obtain ⟨d, hd⟩ := ((h3 s ⟨hs.1, hs.2.le⟩).2 e₁ h4 f).1 h5
    have g1 : ∀ r ∈ Icc a b, IsSolm cs χ m (fun z => ∑ i, (d i : ℂ) * q z i) (c r) := fun r hr' => (sol_comb' (h3 r hr').1 fun i => (d i : ℂ))
    have g2 := flat_uniq hc (fun r hr' => hr r ⟨a0.trans hr'.1, hr'.2.trans_lt b1⟩) (sol_flat hc g1) ((hl b b1).mono a0 le_rfl) hs (by
      show fderiv ℂ (fun z => ∑ i, (d i : ℂ) * q z i) (c s) = l s
      rw [← h6, ← h4]; exact (Filter.EventuallyEq.fderiv_eq hd).symm)
    obtain ⟨e₂, h7⟩ := reg_iff'.2 (hr s' ⟨a0.trans hs'.1, hs'.2.trans b1⟩)
    exact ⟨e₂, h7, _, ((h3 s' ⟨hs'.1, hs'.2.le⟩).2 e₂ h7 _).2 ⟨d, Eventually.of_forall fun _ => rfl⟩, g2 ⟨hs'.1, hs'.2.le⟩⟩
  have h8 : Ico a b ∈ 𝓝[Ico 0 1] t := by
    refine mem_nhdsWithin.2 ⟨Ioo (t - δ / 2) b, isOpen_Ioo, ⟨by linarith, tb⟩, fun s hs => ⟨max_le hs.2.1 hs.1.1.le, hs.1.2⟩⟩
  filter_upwards [h8] with s hs using ⟨key t ⟨at', tb⟩ s hs, key s hs t ⟨at', tb⟩⟩

end Flat

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (NoMirror)

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open BOUNDM (Goodm BVm)

open CLBOUND (Zn)

section Reach

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the limit along the path is real -/
theorem reach (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {S T : Set (B → ℂ)} (hS : Goodm cs χ m S) (hTS : T ⊆ S) (hT : ∀ e : Reg cs, vc cs e.1 ∈ T → ∀ f ∈ R e, (f (vc cs e.1)).im = 0)
    {x : B → ℂ} (hx : x ∈ closure T) {c : ℝ → B → ℂ} {l : ℝ → ((B → ℂ) →L[ℂ] ℂ)} (hc : ContDiff ℝ 1 c) (hr : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (c t) ≠ 0)
    (hl : ∀ b < 1, FlatL cs m c l 0 b) (h0 : GR R (c 0) (l 0)) (hcS : ∀ t ∈ Ico (1 / 2 : ℝ) 1, c t ∈ S) (hc1 : c 1 = x) :
    ∃ y : ℝ, Tendsto (fun t => l t (c t) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) (𝓝[<] 1) (𝓝 (y : ℂ)) := by
  obtain ⟨hO, hC, hN, hB⟩ := hS
  obtain ⟨e, he, f, hf, hfl⟩ := trans hR hc hr hl h0 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 : c (1 / 2) ∈ S := hcS _ ⟨le_rfl, by norm_num⟩
  have hfs : IsSolm cs χ m f (c (1 / 2)) := by
    obtain ⟨q, hq, hq2⟩ := hR.1 e
    obtain ⟨d, hd⟩ := (hq2.self_of_nhds f).1 hf
    rw [← he]
    exact SOLM.isSol_congr cs χ m (Filter.EventuallyEq.symm (f := f) hd) (sol_comb' hq.1 fun i => (d i : ℂ))
  obtain ⟨F, ⟨hF, hFf⟩, -⟩ := SOLM.germ_ex cs χ m hM hO hC hN h2 hfs
  have hreg : ∀ z ∈ S, ∃ e : Reg cs, vc cs e.1 = z := fun z hz => reg_iff'.2 (hN z hz)
  have hFR : ∀ z ∈ S, ∀ e : Reg cs, vc cs e.1 = z → F ∈ R e := by
    refine RAYM.const_on hC.isPreconnected (p := fun z => ∀ e : Reg cs, vc cs e.1 = z → F ∈ R e) (fun z hz => ?_) h2 fun e' he' => ?_
    · obtain ⟨e₁, h1⟩ := hreg z hz
      have h3 := RAYM.real_const hR (e := e₁) (φ := F) (by rw [h1]; exact (hF.1 z hz).1)
      have h4 : ∀ᶠ z' in 𝓝 z, ∀ e' : Reg cs, vc cs e'.1 = z' → (F ∈ R e' ↔ F ∈ R e₁) := by
        rw [← h1]
        refine (CLMAXI.ev_iff (p := fun z' => ∀ e' : Reg cs, vc cs e'.1 = z' → (F ∈ R e' ↔ F ∈ R e₁))).1 ?_
        filter_upwards [h3] with e' h e'' he''
        have : e'' = e' := CLMAXI.rv_emb.injective he''
        rw [this]; exact h
      filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with z' h5 h6
      obtain ⟨e₂, h7⟩ := hreg z' h6
      constructor
      · intro h8 e₃ h9
        have : e₃ = e₁ := CLMAXI.rv_emb.injective (h9.trans h1.symm)
        rw [this]; exact (h5 e₂ h7).1 (h8 e₂ h7)
      · intro h8 e₃ h9; exact (h5 e₃ h9).2 (h8 e₁ h1)
    · have : e' = e := CLMAXI.rv_emb.injective (he'.trans he.symm)
      rw [this]
      exact RAYM.real_germ hR hf (by rw [he]; exact hFf.symm)
  have hgr : ∀ t ∈ Ico (1 / 2 : ℝ) 1, fderiv ℂ F (c t) = l t := fun t ht => by
    have h3 := flat_uniq hc (a := 1 / 2) (b := (t + 1) / 2) (fun s hs => hr s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
      (sol_flat hc fun s hs => hF.1 _ (hcS s ⟨hs.1, by linarith [hs.2, ht.2]⟩)) ((hl ((t + 1) / 2) (by linarith [ht.2])).mono (by norm_num) le_rfl) (t₀ := 1 / 2) ⟨le_rfl, by linarith [ht.1, ht.2]⟩
      (by show fderiv ℂ F (c (1 / 2)) = l (1 / 2); rw [hFf.fderiv_eq, hfl])
    exact h3 ⟨ht.1, by linarith [ht.2]⟩
  have hval : ∀ t ∈ Ico (1 / 2 : ℝ) 1, l t (c t) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = F (c t) := fun t ht => by
    rw [← hgr t ht, (hF.1 _ (hcS t ht)).2.self_of_nhds.2, mul_div_cancel_left₀ _ (SOLM.deg_ne χ m)]
  obtain ⟨-, -, G, hG, hGF⟩ := hB F hF.1
  have hxS : x ∈ closure S := closure_mono hTS hx
  have hG0 : (G x).im = 0 := by
    have h3 : Tendsto (fun z => (G z).im) (𝓝[T] x) (𝓝 (G x).im) := (Complex.continuous_im.tendsto _).comp ((hG x hxS).mono (hTS.trans subset_closure))
    have h4 : Tendsto (fun z => (G z).im) (𝓝[T] x) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨e₁, h1⟩ := hreg z (hTS hz)
      rw [hGF (hTS hz), ← h1]
      exact (hT e₁ (by rw [h1]; exact hz) F (hFR z (hTS hz) e₁ h1)).symm
    have : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    exact tendsto_nhds_unique h3 h4
  refine ⟨(G x).re, ?_⟩
  have h5 : ((G x).re : ℂ) = G x := Complex.ext rfl (by simp [hG0])
  rw [h5]
  have h6 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (1 / 2 : ℝ) 1 := Ico_mem_nhdsLT (by norm_num)
  have h7 : Tendsto c (𝓝[<] 1) (𝓝[closure S] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h6.mono fun t ht => subset_closure (hcS t ht)⟩
    rw [← hc1]; exact hc.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ((hG x hxS).tendsto.comp h7).congr' ?_
  filter_upwards [h6] with t ht
  rw [hval t ht]; exact hGF (hcS t ht)

/-- a set of regular points near `x` has a part in one sector with `x` in its closure -/
theorem sector (hM : IsIrreducible M) {T : Set (B → ℂ)} (hT : ∀ z ∈ T, ∃ e : Reg cs, vc cs e.1 = z) {x : B → ℂ} (hx : x ∈ closure T) :
    ∃ S T', Goodm cs χ m S ∧ T' ⊆ T ∧ T' ⊆ S ∧ x ∈ closure T' := by
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  have hfin := CLBOUND.roots_fin cs
  have h1 : ∀ n, ∀ b ∈ roots cs, pr M b (s n) ≠ 0 := fun n b hb => by
    obtain ⟨e, he⟩ := hT _ (hs n)
    rw [← he]; exact pr_ne cs hb e.2
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, ∀ n, ∀ b ∈ roots cs, (pr M b (s n)).re - τ * (pr M b (s n)).im ≠ 0 := by
    have hct : (⋃ n, ⋃ b ∈ roots cs, {τ : ℝ | (pr M b (s n)).re - τ * (pr M b (s n)).im = 0}).Countable := by
      refine countable_iUnion fun n => hfin.countable.biUnion fun b hb => Set.Subsingleton.countable ?_
      intro τ₁ e1 τ₂ e2
      simp only [mem_setOf_eq] at e1 e2
      have hi : (pr M b (s n)).im ≠ 0 := fun h => h1 n b hb (Complex.ext (by rw [h, mul_zero, sub_zero] at e1; exact e1) h)
      exact mul_right_cancel₀ hi (by linear_combination e2 - e1)
    obtain ⟨τ, h⟩ := (hct.dense_compl ℝ).nonempty
    exact ⟨τ, fun n b hb he => h (mem_iUnion.2 ⟨n, mem_biUnion hb he⟩)⟩
  set N : ℝ := ‖(1 + (τ : ℂ) * Complex.I : ℂ)‖ with hN
  have hw : (1 + (τ : ℂ) * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hNp : 0 < N := norm_pos_iff.2 hw
  set e : ℂ := ((N⁻¹ : ℝ) : ℂ) * (1 + (τ : ℂ) * Complex.I) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hNp.le), ← hN, inv_mul_cancel₀ hNp.ne']
  have hre : ∀ w : ℂ, (e * w).re = N⁻¹ * (w.re - τ * w.im) := fun w => by
    rw [he, mul_assoc, Complex.re_ofReal_mul]
    simp
  let I : Set (Set (B →₀ ℝ)) := {P | P ⊆ roots cs ∧ ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P}
  have hI : I.Finite := hfin.finite_subsets.subset fun P hP => hP.1
  have hcov : range s ⊆ ⋃ P ∈ I, range s ∩ Zn M e P ∅ := by
    rintro _ ⟨n, rfl⟩
    refine mem_biUnion (x := {b | b ∈ roots cs ∧ 0 < (e * pr M b (s n)).re}) ⟨fun b hb => hb.1, fun b hb => ?_⟩ ⟨⟨n, rfl⟩, fun b hb => hb.2, fun b hb => absurd hb (notMem_empty b)⟩
    have h2 : (e * pr M b (s n)).re ≠ 0 := by
      rw [hre]; exact mul_ne_zero (inv_ne_zero hNp.ne') (hτ n b hb)
    rcases lt_or_gt_of_ne h2 with h | h
    · refine Or.inr ⟨CLBOUND.neg_root cs hb, ?_⟩
      rw [CLSOL.pr_neg, mul_neg, Complex.neg_re]; linarith
    · exact Or.inl ⟨hb, h⟩
  have hx2 : x ∈ closure (range s) := mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨n, rfl⟩)
  have h3 := closure_mono hcov hx2
  rw [hI.closure_biUnion] at h3
  obtain ⟨P, hP, h4⟩ := mem_iUnion₂.1 h3
  refine ⟨Zn M e P ∅, _, BOUNDM.good_Zn cs χ m hM he1 hP.1 (empty_subset _) fun b hb => ?_, ?_, inter_subset_right, h4⟩
  · rcases hP.2 b hb with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rintro _ ⟨⟨n, rfl⟩, -⟩; exact hs n

end Reach

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open ODDPLAN (IsPkg IsSt)

section Cone

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

/-- **THE CONE OVER THE FIRST COPY** of `CPF^(m)(W)` in the space with the fan: the sums `∑ λ_a ρ_1(a)` over the vertices `a` of one facet `A`, all `λ_a ≥ 0`. -/
def Cone1 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (VC cs) :=
  {z | ∃ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m ∧ ∃ lam : Cl → ℝ, (∀ a, 0 ≤ lam a) ∧ z = toVC cs (∑ a ∈ A, lam a • VIII11M.rv χ m false a)}

/-- **`K_1`**: the points that the period map `Φ'` carries into the cone over the first copy. -/
def K1 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) : Set (VC cs) := {e | Φ' e ∈ Cone1 cs χ st m}

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem cone_crd {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {lam : Cl → ℝ} (hl : ∀ a, 0 ≤ lam a) :
    phiV χ st m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) = (fun _ => 0) ∧ ∀ a ∈ A, psiV χ st m (∑ a ∈ A, lam a • VIII11M.rv χ m false a) a = lam a := by
  have hm : 1 ≤ m := by omega
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  have h := (MP hM χ hm2 hst).uni ((MP hM χ hm2 hst).self hAF) (fun i => if i ∈ A then lam i else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
    (fun i hi => ite_eq_right hi) (fun _ _ => rfl) (∑ a ∈ A, lam a • VIII11M.rv χ m false a) (by
      rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero]
      exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
  refine ⟨h.2, fun a ha => ?_⟩
  have := congrFun h.1 a
  exact this.trans (ite_eq_left ha)

include hM hst hm2 in
/-- the regular points of `K_1` are dense in `K_1` -/
theorem cone_dense {Φ : Reg cs ≃ₜ Reg cs} {Φ' : VC cs ≃ₜ VC cs} (hP : ∀ e : Reg cs, Φ' e.1 = (Φ e).1) {e : VC cs} (he : e ∈ K1 cs χ st m Φ') :
    vc cs e ∈ closure {z | ∃ e' : Reg cs, vc cs e'.1 = z ∧ e'.1 ∈ K1 cs χ st m Φ'} := by
  obtain ⟨A, hA, lam, hl, h⟩ := he
  let g : ℝ → VC cs := fun ε => toVC cs (∑ a ∈ A, lam a • VIII11M.rv χ m false a) + ε • toVC cs (∑ a ∈ A, VIII11M.rv χ m false a)
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have g0 : g 0 = Φ' e := by simp only [g, zero_smul, add_zero]; exact h.symm
  have g1 : ∀ ε, g ε = toVC cs (∑ a ∈ A, (lam a + ε) • VIII11M.rv χ m false a) := fun ε => by
    simp only [g]
    rw [← map_smul, ← map_add, Finset.smul_sum, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun a _ => (add_smul _ _ _).symm
  let k : ℝ → B → ℂ := fun ε => vc cs (Φ'.symm (g ε))
  have hk : Continuous k := (vcH cs).continuous.comp (Φ'.symm.continuous.comp hg)
  have k0 : k 0 = vc cs e := by simp only [k, g0, Homeomorph.symm_apply_apply]
  rw [← k0]
  refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hl' : ∀ a, 0 ≤ lam a + ε := fun a => by linarith [hl a]
  have hr : g ε ∈ Reg cs := by
    rw [← ENDN.reg_mir (g ε), g1, LinearEquiv.symm_apply_apply]
    exact off_int hM χ hm2 hst hA fun a ha => by rw [(cone_crd hM χ hm2 hst hA hl').2 a ha]; linarith [hl a]
  have h1 : Φ'.symm (g ε) = (Φ.symm ⟨g ε, hr⟩).1 := by
    rw [Homeomorph.symm_apply_eq, hP, Homeomorph.apply_symm_apply]
  refine ⟨Φ.symm ⟨g ε, hr⟩, by simp only [k]; rw [h1], ⟨A, hA, fun a => lam a + ε, hl', ?_⟩⟩
  rw [hP, Homeomorph.apply_symm_apply]; exact g1 ε

variable {X : ODDPLAN.BProp} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {Φ : Reg cs ≃ₜ Reg cs}

include hM hst hm2 in
/-- at a regular point of `K_1` all members of the real form have real values -/
theorem real_reg (hk : IsPkg X cs χ st m R Hb Φ) {e : Reg cs} (he : (Φ e).1 ∈ Cone1 cs χ st m) : ∀ f ∈ R e, (f (vc cs e.1)).im = 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, h⟩ := he
  set z : V × V := ∑ a ∈ A, lam a • VIII11M.rv χ m false a with hz
  obtain ⟨h1, h2⟩ := cone_crd hM χ hm2 hst hA hl
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 hA
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hF.clu
  have hzS : z ∈ Stc χ st m A := by
    rw [Stc_eq hM χ hm2 hst]
    refine ⟨A, (MP hM χ hm2 hst).self hAF, fun i hi => ?_, fun i _ => congrFun h1 i⟩
    have h := (MP hM χ hm2 hst).uni ((MP hM χ hm2 hst).self hAF) (fun i => if i ∈ A then lam i else 0) (fun _ => 0) (fun i => by split_ifs; exacts [hl i, le_rfl]) (fun _ => le_rfl)
      (fun i hi => ite_eq_right hi) (fun _ _ => rfl) z (by
        rw [Finset.sum_eq_zero (s := A) (f := fun b => (0 : ℝ) • (MP hM χ hm2 hst).r2 b) fun b _ => zero_smul _ _, add_zero]
        exact Finset.sum_congr rfl fun a ha => by rw [ite_eq_left ha]; rfl)
    exact (congrFun h.1 i).trans (ite_eq_right hi)
  have hfl := ENDC.flatCo hM χ hm2 hst hF hx hzS
  rw [← h] at hfl
  obtain ⟨g, hg, hgR, hgv⟩ := hk.perR e C y f (A : Set Cl) x hF hx ⟨_, hfl⟩
  have hv := hgv.self_of_nhds _ hfl
  have hgi : ∀ i, (g (vc cs e.1) i).im = 0 := fun i => by
    rw [← congrFun hv i]
    show (QU χ st m A z _).im = 0
    unfold QU
    rw [h1]
    simp
  intro φ hφ
  obtain ⟨q, hq, hq2⟩ := hk.belts.real.1 e
  have hq3 := hq2.self_of_nhds
  obtain ⟨N, hN⟩ := CLMAXI.real_mat (q := q) fun i => (hq3 _).1 (hgR i)
  have hU := GLUEM.frame_unit hg hq hN
  obtain ⟨d, hd⟩ := (hq3 φ).1 hφ
  have h5 : N.mulVec (fun i => (q (vc cs e.1) i).im) = 0 := by
    funext i
    have h6 := hgi i
    rw [show g (vc cs e.1) i = _ from congrFun hN.self_of_nhds i] at h6
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using h6
  have h7 : (fun i => (q (vc cs e.1) i).im) = 0 := by
    have := Matrix.mulVec_injective_of_isUnit hU
    exact this (by rw [h5, Matrix.mulVec_zero])
  rw [hd.self_of_nhds, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Complex.im_ofReal_mul, congrFun h7 i]; simp

end Cone

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FOLDU

open scoped InnerProductSpace

section Bridge

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {a : B → E}

local notation "gf" => F16.CoxeterMatrix.geometricForm M

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

/-- the simple roots `a_i` of the root system have the Gram matrix `-2 cos(π / M_ij)` of `W` -/
def IsGram (M : CoxeterMatrix B) (a : B → E) : Prop := ∀ i j, ⟪a i, a j⟫_ℝ = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j)

/-- the vector with the coordinates `x` in the simple roots `a_i` -/
noncomputable def Tr (a : B → E) : (B → ℝ) →L[ℝ] E := ∑ i, (ContinuousLinearMap.proj i : (B → ℝ) →L[ℝ] ℝ).smulRight (a i)

theorem Tr_apply (x : B → ℝ) : Tr a x = ∑ i, x i • a i := by simp [Tr, ContinuousLinearMap.sum_apply]

/-- the point of `E × E` (that is `x + i y`) with the complex coordinates `z` in the simple roots `a_i` -/
noncomputable def TC (a : B → E) : (B → ℂ) →L[ℝ] (E × E) :=
  ((Tr a).comp (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i))).prod ((Tr a).comp (ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)))

theorem TC_apply (z : B → ℂ) : TC a z = (Tr a fun i => (z i).re, Tr a fun i => (z i).im) := rfl

theorem inner_Tr (hG : IsGram M a) (u : B →₀ ℝ) (x : B → ℝ) : ⟪Tr a u, Tr a x⟫_ℝ = 2 * OBEDGE.prR M u x := by
  rw [Tr_apply, Tr_apply, sum_inner, OBEDGE.prR_apply, Finset.mul_sum]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F16.Glue.geometricForm_comm, form_sum (simpleRoot j) u, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG i j, F16.Glue.geometricForm_comm (simpleRoot i) (simpleRoot j)]; ring

theorem Tr_simple (i : B) : Tr a (simpleRoot i : B →₀ ℝ) = a i := by
  rw [Tr_apply, Finset.sum_eq_single i]
  · simp [simpleRoot]
  · intro j _ h; simp [simpleRoot, Finsupp.single_apply, Ne.symm h]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem cval_TC (hG : IsGram M a) (u : B →₀ ℝ) (z : B → ℂ) : cval (Tr a u) (TC a z) = 2 * pr M u z := by
  have h1 : pr M u z = ((OBEDGE.prR M u fun i => (z i).re : ℝ) : ℂ) + ((OBEDGE.prR M u fun i => (z i).im : ℝ) : ℂ) * Complex.I := by
    rw [pr_apply, OBEDGE.prR_apply, OBEDGE.prR_apply]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Complex.re_add_im (z i)]
    ring
  rw [h1]
  unfold cval
  rw [TC_apply]
  simp only [inner_Tr hG]
  apply Complex.ext <;> simp

/-- the pairing of `w` with the points of `V_ℂ`, as a linear form -/
noncomputable def Lw (a : B → E) (w : E × E) : (B → ℂ) →L[ℂ] ℂ := ∑ i, cval (a i) w • (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ)

theorem Lw_apply (w : E × E) (z : B → ℂ) : Lw a w z = ∑ i, cval (a i) w * z i := by simp [Lw, ContinuousLinearMap.sum_apply]

theorem cdot_TC (w : E × E) (z : B → ℂ) : cdot (TC a z) w = Lw a w z := by
  rw [Lw_apply, TC_apply]
  unfold cdot cval
  simp only [Tr_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Complex.im_sum, Complex.mul_im, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem Lw_cv (w : E × E) (u : B →₀ ℝ) : Lw a w (cv u) = cval (Tr a u) w := by
  rw [Lw_apply]
  unfold cval cv
  simp only [Tr_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem cval_eq (b : E) (w : E × E) : cval b w = ((⟪b, w.1⟫_ℝ : ℝ) : ℂ) + ((⟪b, w.2⟫_ℝ : ℝ) : ℂ) * Complex.I := by
  unfold cval; apply Complex.ext <;> simp

/-- `w ↦ Lw w` as a continuous linear map -/
noncomputable def LL (a : B → E) : (E × E) →L[ℝ] ((B → ℂ) →L[ℂ] ℂ) :=
  ∑ i, (Complex.ofRealCLM.comp ((innerSL ℝ (a i)).comp (ContinuousLinearMap.fst ℝ E E)) + (Complex.I • Complex.ofRealCLM.comp ((innerSL ℝ (a i)).comp (ContinuousLinearMap.snd ℝ E E)))).smulRight (ContinuousLinearMap.proj i : (B → ℂ) →L[ℂ] ℂ)

theorem LL_apply (w : E × E) : LL a w = Lw a w := by
  unfold LL Lw
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, cval_eq]
  congr 1
  simp [mul_comm]

variable (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a)

include hG hΦ hs in
theorem refl_Tr (i : B) (u : B →₀ ℝ) : refl (a i) (Tr a u) = Tr a (σ (cs.simple i) u) := by
  rw [refl_apply2 (hΦ.norm _ (hs.mem i)), F16.Glue.geometricRepresentation_simple_apply]
  have h1 : (⟪a i, Tr a u⟫_ℝ : ℝ) = 2 * gf (simpleRoot i) u := by rw [← Tr_simple (a := a) i, inner_Tr hG, OBEDGE.prR_coe]
  rw [h1, Finsupp.coe_sub, map_sub, Finsupp.coe_smul, map_smul, Tr_simple]

include hG hΦ hs in
theorem root_mem {u : B →₀ ℝ} (hu : u ∈ roots cs) : Tr a u ∈ Φ := by
  obtain ⟨w, i, rfl⟩ := hu
  have key : ∀ w : W, ∀ v : B →₀ ℝ, Tr a v ∈ Φ → Tr a (σ w v) ∈ Φ := fun w => by
    refine cs.simple_induction_left (p := fun w => ∀ v : B →₀ ℝ, Tr a v ∈ Φ → Tr a (σ w v) ∈ Φ) w ?_ fun w i ih v hv => ?_
    · intro v hv; rw [map_one]; exact hv
    · rw [map_mul]
      show Tr a (σ (cs.simple i) (σ w v)) ∈ Φ
      rw [← refl_Tr hG hΦ hs]
      exact hΦ.stable _ (hs.mem i) _ (ih v hv)
  exact key w _ (by rw [Tr_simple]; exact hs.mem i)

include hG hΦ hs in
theorem root_ex {b : E} (hb : b ∈ Φ) : ∃ u ∈ roots cs, b = Tr a u := by
  obtain ⟨g, hg, i, rfl⟩ := exists_simple hΦ hs hb
  have key : ∀ g ∈ simpleGroup a, ∃ w : W, ∀ v : B →₀ ℝ, g (Tr a v) = Tr a (σ w v) := fun g hg => by
    unfold simpleGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨cs.simple i, fun v => refl_Tr hG hΦ hs i v⟩
    | one => exact ⟨1, fun v => by rw [map_one]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hy
      exact ⟨w * w', fun v => by rw [map_mul]; show x (y (Tr a v)) = _; rw [hw', hw]; rfl⟩
    | inv x _ hx =>
      obtain ⟨w, hw⟩ := hx
      refine ⟨w⁻¹, fun v => ?_⟩
      have h1 := hw (σ w⁻¹ v)
      have h2 : σ w (σ w⁻¹ v) = v := by rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, map_one]; rfl
      rw [h2] at h1
      rw [← h1]; exact x.symm_apply_apply _
  obtain ⟨w, hw⟩ := key g hg
  exact ⟨σ w (simpleRoot i), ⟨w, i, rfl⟩, by rw [← hw, Tr_simple]⟩

include hs in
theorem Tr_inj : Function.Injective (Tr a) := fun x y h => by
  rw [Tr_apply, Tr_apply] at h
  have h1 := Fintype.linearIndependent_iff.1 hs.indep (fun i => x i - y i) (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [h, sub_self])
  exact funext fun i => sub_eq_zero.1 (h1 i)

include hG hΦ hs in
theorem pos_eq : posRoots Φ a = (fun u : Lbl cs => Tr a u.1) '' {u | IsNonneg u.1} := by
  ext b
  constructor
  · rintro ⟨hb, n, hn, hp⟩
    obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs) hG hΦ hs hb
    have h1 : (u : B → ℝ) = n := Tr_inj hs (by rw [hn, Tr_apply])
    have h2 : IsNonneg u := fun i => by rw [h1]; exact hp i
    exact ⟨⟨u, (F16.CpfApi.mem_aPos cs u).2 (Or.inl ⟨hu, h2⟩)⟩, h2, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨root_mem hG hΦ hs (CLJOIN.lbl_root cs hu), u.1, Tr_apply _, hu⟩

include hG hΦ hs in
/-- the connection of the root system `Φ` is the connection `Lam` on the gradients -/
theorem Lw_omega (m : ℕ) (z ξ : B → ℂ) (w : E × E) : Lw a (omega Φ a m (TC a z) (TC a ξ) w) = Lam cs m z ξ (Lw a w) := by
  classical
  have h1 : ∑ᶠ b ∈ posRoots Φ a, cvec (cval b (TC a ξ) / cval b (TC a z) * (cval b w / 2)) b =
      ∑ u : Lbl cs, if IsNonneg u.1 then cvec (cval (Tr a u.1) (TC a ξ) / cval (Tr a u.1) (TC a z) * (cval (Tr a u.1) w / 2)) (Tr a u.1) else 0 := by
    rw [pos_eq (cs := cs) hG hΦ hs, finsum_mem_image fun u _ v _ h => Subtype.ext (DFunLike.coe_injective (Tr_inj hs h)), finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun u _ => finsum_eq_if
  unfold omega
  rw [h1, ← LL_apply, map_smul, map_sum]
  refine ContinuousLinearMap.ext fun η => ?_
  rw [Lam_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [LL_apply, ← cdot_TC, Lw_cv]
    have h2 : ∀ (p : E × E) (c : ℂ) (b : E), cdot p (cvec c b) = c * cval b p := fun p c b => by
      unfold cdot cvec cval
      simp only [inner_smul_right, real_inner_comm b]
      apply Complex.ext <;> simp <;> ring
    rw [h2, cval_TC hG, cval_TC hG, cval_TC hG, mul_div_mul_left _ _ (two_ne_zero' ℂ)]
    rw [Complex.real_smul]; push_cast; ring
  · rw [map_zero]; simp

end Bridge

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open BOUNDM (Goodm BVm)

open FOLDU

open scoped InnerProductSpace

section Start

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {a : B → E}

variable (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a)

theorem TC_re (x : B → ℝ) : TC a (OBEDGE.re2c x) = (Tr a x, 0) := by
  rw [TC_apply]
  refine Prod.ext rfl ?_
  show Tr a (fun i => ((x i : ℂ)).im) = 0
  simp [Tr_apply]

include hG in
theorem mem_ch {x : B → ℝ} : Tr a x ∈ chamber a ↔ x ∈ OBEDGE.oCh M := by
  refine forall_congr' fun i => ?_
  rw [← Tr_simple (a := a) i, inner_Tr hG]
  constructor <;> intro h <;> linarith

theorem tube_re {x : B → ℝ} (h : x ∈ OBEDGE.oCh M) : OBEDGE.re2c x ∈ OBEDGE.tube M := fun j => by
  rw [OBEDGE.pr_re2c, Complex.ofReal_re]; exact h j

theorem re2c_cont : Continuous (OBEDGE.re2c : (B → ℝ) → B → ℂ) := continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

include hG hΦ hs in
/-- the flat function of a wall-flat field is on the chamber the solution with the same gradient at one point -/
theorem wall_val (hM : IsIrreducible M) {w : E → E} (hw : ∀ x ∈ chamber a, DifferentiableAt ℝ w x ∧ ∀ u, (fderiv ℝ w x u, (0 : E)) = omega Φ a m (x, 0) (u, 0) (w x, 0))
    {F : (B → ℂ) → ℂ} (hF : ∀ z ∈ OBEDGE.tube M, IsSolm cs χ m F z) {x₀ : B → ℝ} (h0 : x₀ ∈ OBEDGE.oCh M) (hF0 : fderiv ℂ F (OBEDGE.re2c x₀) = Lw a (w (Tr a x₀), 0)) {x : B → ℝ} (hx : x ∈ OBEDGE.oCh M) :
    F (OBEDGE.re2c x) = ((⟪Tr a x, w (Tr a x)⟫_ℝ : ℝ) : ℂ) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2) := by
  let y : ℝ → B → ℝ := fun t => x₀ + t • (x - x₀)
  let c : ℝ → B → ℂ := fun t => OBEDGE.re2c x₀ + (t : ℂ) • OBEDGE.re2c (x - x₀)
  have hcy : ∀ t, c t = OBEDGE.re2c (y t) := fun t => by
    funext i; simp [c, y, OBEDGE.re2c]
  have hc : ContDiff ℝ 1 c := contDiff_const.add (Complex.ofRealCLM.contDiff.smul contDiff_const)
  have hd : ∀ t, deriv c t = OBEDGE.re2c (x - x₀) := fun t => by
    have h1 : HasDerivAt c ((1 : ℂ) • OBEDGE.re2c (x - x₀)) t := ((Complex.ofRealCLM.hasDerivAt (x := t)).smul_const (OBEDGE.re2c (x - x₀))).const_add _
    rw [h1.deriv, one_smul]
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ OBEDGE.oCh M := fun t ht j => by
    have e : OBEDGE.prR M (simpleRoot j) (y t) = (1 - t) * OBEDGE.prR M (simpleRoot j) x₀ + t * OBEDGE.prR M (simpleRoot j) x := by
      simp only [y, map_add, map_smul, map_sub, smul_eq_mul]; ring
    rw [e]
    have h1 := h0 j; have h2 := hx j
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simpa using h1
    · have := mul_pos h h2
      have := mul_nonneg (sub_nonneg.2 ht.2) h1.le
      linarith
  have hyd : ∀ t, HasDerivAt (fun t => Tr a (y t)) (Tr a (x - x₀)) t := fun t => by
    have h1 : HasDerivAt y ((1 : ℝ) • (x - x₀)) t := ((hasDerivAt_id t).smul_const (x - x₀)).const_add _
    rw [one_smul] at h1
    exact (Tr a).hasFDerivAt.comp_hasDerivAt t h1
  let l : ℝ → ((B → ℂ) →L[ℂ] ℂ) := fun t => Lw a (w (Tr a (y t)), 0)
  have hld : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt l (Lam cs m (c t) (deriv c t) (l t)) t := fun t ht => by
    obtain ⟨h1, h2⟩ := hw _ ((mem_ch hG).2 (hy t ht))
    have h3 : HasDerivAt (fun t => w (Tr a (y t))) (fderiv ℝ w (Tr a (y t)) (Tr a (x - x₀))) t := h1.hasFDerivAt.comp_hasDerivAt t (hyd t)
    have h4 : HasDerivAt (fun t => ((w (Tr a (y t)), (0 : E)) : E × E)) (fderiv ℝ w (Tr a (y t)) (Tr a (x - x₀)), 0) t := h3.prodMk (hasDerivAt_const t 0)
    have h5 := (LL a).hasFDerivAt.comp_hasDerivAt t h4
    rw [h2, LL_apply, ← TC_re, ← TC_re, Lw_omega (cs := cs) hG hΦ hs, ← hcy, ← hd t] at h5
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact (LL_apply _).symm
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ OBEDGE.tube M := fun t ht => by rw [hcy]; exact tube_re (hy t ht)
  have h1 := flat_uniq hc (fun t ht => (BOUNDM.good_tube cs χ m hM).2.2.1 _ (hr t ht)) (sol_flat hc fun t ht => hF _ (hr t ht))
    (⟨fun t ht => (hld t ht).continuousAt.continuousWithinAt, fun t ht => hld t ⟨ht.1.le, ht.2.le⟩⟩ : FlatL cs m c l 0 1) (t₀ := 0) ⟨le_rfl, one_pos⟩ (by
      show fderiv ℂ F (c 0) = l 0
      simp only [hcy, l, y, zero_smul, add_zero]; exact hF0)
  have h2 : fderiv ℂ F (c 1) = l 1 := h1 ⟨zero_le_one, le_rfl⟩
  have y1 : y 1 = x := by simp [y]
  simp only [hcy, l, y1] at h2
  have h3 := (hF _ (tube_re hx)).2.self_of_nhds.2
  rw [h2, ← cdot_TC, TC_re] at h3
  rw [eq_div_iff (SOLM.deg_ne χ m), mul_comm, ← h3]
  unfold cdot
  apply Complex.ext <;> simp

include hG hΦ hs in
/-- **the start of the path**: the gradient of a wall-flat field, with the phase of the node, is the gradient of a member of the real form -/
theorem wall_start (hM : IsIrreducible M) (hm : 1 ≤ m) {R : Reg cs → Set ((B → ℂ) → ℂ)} {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : ORTHM.IsEdgeBasism cs χ m ω p)
    (hsp : FLOWM.SpanOn cs (ODDPLAN.uS χ m) p R) {j : B} {w : E → E} (hw : IsWallFlat Φ a m j w) {x₀ : B → ℝ} (h0 : x₀ ∈ OBEDGE.oCh M) :
    GR R (OBEDGE.re2c x₀) ((if χ.colour j then Complex.I ^ m else 1) • Lw a (w (Tr a x₀), 0)) := by
  obtain ⟨p', b1, b2, b3, b4, b5, b6, b7, b8⟩ := (BOUNDM.unitProof_BOUNDM B W M cs hM χ m hm).2.2.2.2.2 ω hω
  obtain ⟨φ, hφ⟩ := OBEDGE.ex_model cs
  have hT := BOUNDM.good_tube cs χ m hM
  obtain ⟨hO, hC, hN, hB⟩ := hT
  have hpp : ∀ j, ∀ z ∈ closure (OBEDGE.tube M), p j z = p' j z := fun j z hz => by
    rw [b3 (p j) (hp.1 j) z hz, Finset.sum_eq_single j]
    · rw [hp.2 j j, ite_eq_left rfl, one_mul]
    · intro i _ hi; rw [hp.2 i j, ite_eq_right hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  obtain ⟨F, hF, hF0⟩ := SOLM.exist_sol cs χ m hM hO hC hN (tube_re h0) (Lw a (w (Tr a x₀), 0))
  obtain ⟨-, -, G, hGc, hGF⟩ := hB F hF
  have hGF' : ∀ z ∈ OBEDGE.tube M, F =ᶠ[𝓝 z] G := fun z hz => by
    filter_upwards [hO.mem_nhds hz] with y hy using (hGF hy).symm
  have hGB : BVm cs χ m (OBEDGE.tube M) G := ⟨fun z hz => SOLM.isSol_congr cs χ m (hGF' z hz) (hF z hz), hGc⟩
  set κ : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2 with hκ
  have hval : ∀ x ∈ OBEDGE.oCh M, G (OBEDGE.re2c x) = ((⟪Tr a x, w (Tr a x)⟫_ℝ : ℝ) : ℂ) / κ := fun x hx => by
    rw [hGF (tube_re hx)]; exact wall_val hG hΦ hs hM hw.1 hF h0 hF0 hx
  have hcl : ∀ y ∈ OBEDGE.cCh M, y ∈ closure (OBEDGE.oCh M) := fun y hy => by rw [OBEDGE.closure_oCh cs hφ hM hω χ]; exact hy
  have hlim : ∀ y ∈ OBEDGE.cCh M, Tendsto (fun x => G (OBEDGE.re2c x)) (𝓝[OBEDGE.oCh M] y) (𝓝 (G (OBEDGE.re2c y))) := fun y hy => by
    refine (hGc _ (map_mem_closure re2c_cont (hcl y hy) fun x hx => tube_re hx)).tendsto.comp ?_
    exact tendsto_nhdsWithin_iff.2 ⟨re2c_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using subset_closure (tube_re hx)⟩
  have hwall : ∀ y ∈ OBEDGE.cCh M, OBEDGE.prR M (simpleRoot j) y = 0 → G (OBEDGE.re2c y) = 0 := fun y hy hj => by
    have : (𝓝[OBEDGE.oCh M] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl y hy)
    refine tendsto_nhds_unique (hlim y hy) ?_
    have h1 : Tendsto (Tr a) (𝓝[OBEDGE.oCh M] y) (𝓝[chamber a] (Tr a y)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Tr a).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using (mem_ch hG).2 hx⟩
    have h2 := (hw.2 (Tr a y) (map_mem_closure (Tr a).continuous (hcl y hy) fun x hx => (mem_ch hG).2 hx) (by
      have h : (⟪Tr a (simpleRoot j : B →₀ ℝ), Tr a y⟫_ℝ : ℝ) = 0 := by rw [inner_Tr hG, hj, mul_zero]
      rwa [Tr_simple] at h)).comp h1
    have h3 := ((Complex.continuous_ofReal.tendsto 0).comp h2).div_const κ
    rw [Complex.ofReal_zero, zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hval x hx).symm
  have hκr : κ = ((((m : ℝ) * (χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by rw [hκ]; push_cast; rfl
  have hreal : (G (cv (ω j))).im = 0 := by
    have hc : ((ω j : B →₀ ℝ) : B → ℝ) ∈ OBEDGE.cCh M := CLBOUND.wt_cl hω j
    have : (𝓝[OBEDGE.oCh M] ((ω j : B →₀ ℝ) : B → ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl _ hc)
    refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (hlim _ hc)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    show 0 = (G (OBEDGE.re2c x)).im
    rw [hval x hx, hκr, ← Complex.ofReal_div, Complex.ofReal_im]
  have hG8 := b8 j G hGB hwall
  obtain ⟨e, he⟩ := reg_iff'.2 (hN _ (tube_re h0))
  refine ⟨e, he, fun z => ∑ i, (((if i = j then (G (cv (ω j))).re else 0 : ℝ)) : ℂ) * (ODDPLAN.uS χ m i * p i z), (hsp e (by rw [he]; exact tube_re h0) _).2 ⟨_, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  have h9 : (fun z => ∑ i, (((if i = j then (G (cv (ω j))).re else 0 : ℝ)) : ℂ) * (ODDPLAN.uS χ m i * p i z)) =ᶠ[𝓝 (OBEDGE.re2c x₀)] fun z => (if χ.colour j then Complex.I ^ m else 1 : ℂ) * F z := by
    filter_upwards [hO.mem_nhds (tube_re h0)] with z hz
    have hz' := subset_closure hz
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left rfl, ← hGF hz, hG8 z hz', hpp j z hz', show ((G (cv (ω j))).re : ℂ) = G (cv (ω j)) from Complex.ext rfl (by simp [hreal])]
      show _ * ((if χ.colour j = true then Complex.I ^ m else 1) * _) = _
      ring
    · intro i _ hi; rw [ite_eq_right hi]; simp
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [h9.fderiv_eq, fderiv_const_mul (hF _ (tube_re h0)).1.differentiableAt, hF0]

end Start

section Main

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ψ : Set E} {a : B → E}

variable {X : ODDPLAN.BProp} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {Φ : Reg cs ≃ₜ Reg cs} {Φ' : VC cs ≃ₜ VC cs}

/-- **`K_1 ⊆ SIG_1`** for a period map with its real form -/
theorem cone_sub (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : IsSt cs χ st) (hk : IsPkg X cs χ st m R Hb Φ) (hP : ∀ e : Reg cs, Φ' e.1 = (Φ e).1)
    (hG : IsGram M a) (hΨ : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ a) {e : VC cs} (he : e ∈ K1 cs χ st m Φ') : TC a (vc cs e) ∈ REDS.SIG1S Ψ a χ.colour m χ.order := by
  obtain ⟨S, T', hS, hT, hTS, hx⟩ := sector (χ := χ) (m := m) hM (T := {z | ∃ e' : Reg cs, vc cs e'.1 = z ∧ e'.1 ∈ K1 cs χ st m Φ'}) (fun z hz => hz.imp fun _ h => h.1) (cone_dense hM χ hm2 hst hP he)
  have hreal : ∀ e : Reg cs, vc cs e.1 ∈ T' → ∀ f ∈ R e, (f (vc cs e.1)).im = 0 := fun e he' => by
    obtain ⟨e₁, h1, h2⟩ := hT he'
    have : e₁ = e := CLMAXI.rv_emb.injective h1
    subst this
    refine real_reg hM χ hm2 hst hk ?_
    have h3 : Φ' e₁.1 ∈ Cone1 cs χ st m := h2
    rwa [hP] at h3
  obtain ⟨ω, p, cc, xx, hω, hp, -, hsp, -⟩ := hk.belts.anch
  obtain ⟨hO, hC, hN, -⟩ := id hS
  obtain ⟨φ, hφ⟩ := OBEDGE.ex_model cs
  obtain ⟨x₀, hx₀⟩ : (OBEDGE.oCh M).Nonempty := by
    have h1 : (0 : B → ℝ) ∈ OBEDGE.cCh M := fun j => by rw [map_zero]
    rw [← OBEDGE.closure_oCh cs hφ hM hω χ] at h1
    exact closure_nonempty_iff.1 ⟨_, h1⟩
  let L : Set ((B → ℂ) →L[ℂ] ℂ) := (fun u : Lbl cs => pr M u.1) '' {u | IsNonneg u.1}
  have hL : L.Finite := (Set.toFinite _).image _
  obtain ⟨c, c1, c2, c3, c4, c5, v, c6⟩ := path_ex hL hO hC (by rintro _ ⟨u, hu, rfl⟩ z hz; exact hN z hz u hu)
    (u := OBEDGE.re2c x₀) (by rintro _ ⟨u, hu, rfl⟩; exact (BOUNDM.good_tube cs χ m hM).2.2.1 _ (tube_re hx₀) u hu) (closure_mono hTS hx) (closure_nonempty_iff.1 ⟨_, closure_mono hTS hx⟩)
  have hr : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (c t) ≠ 0 := fun t ht u hu => c4 t ht _ ⟨u, hu, rfl⟩
  have hdiff : ∀ t, HasDerivAt (fun t => TC a (c t)) (TC a (deriv c t)) t := fun t => (TC a).hasFDerivAt.comp_hasDerivAt t (c1.differentiable one_ne_zero t).hasDerivAt
  refine ⟨fun t => TC a (c t), ⟨((TC a).continuous.comp c1.continuous).continuousOn, fun t _ => (hdiff t).differentiableAt, ?_, ?_, by simp only [c3], fun t ht b hb => ?_⟩,
    ⟨TC a v, 1 / 2, by norm_num, fun t ht => ?_⟩, fun j w hw Wf hWf hW0 => ?_⟩
  · simp only [c2, TC_re]
  · simp only [c2, TC_re]; exact (mem_ch hG).2 hx₀
  · obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs) hG hΨ hs hb
    obtain ⟨e₁, h1⟩ := reg_iff'.2 (hr t ht)
    rw [cval_TC hG, ← h1]
    exact mul_ne_zero two_ne_zero (pr_ne cs hu e₁.2)
  · show TC a (c t) = _
    rw [c6 t ⟨by linarith [ht.1], ht.2⟩, map_add, map_smul]
  · set ph : ℂ := if χ.colour j then Complex.I ^ m else 1 with hph
    have hfl : ∀ b < 1, FlatL cs m c (fun t => ph • Lw a (Wf t)) 0 b := fun b hb => by
      refine ⟨ContinuousOn.const_smul ?_ ph, fun t ht => ?_⟩
      · have h1 : ContinuousOn (fun t => LL a (Wf t)) (Icc 0 b) := (LL a).continuous.comp_continuousOn (hWf.1.mono fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩)
        exact h1.congr fun t _ => (LL_apply _).symm
      · have h1 := (LL a).hasFDerivAt.comp_hasDerivAt t (hWf.2 t ⟨ht.1, ht.2.trans hb⟩)
        rw [(hdiff t).deriv, LL_apply, Lw_omega (cs := cs) hG hΨ hs] at h1
        have h2 : HasDerivAt (fun t => Lw a (Wf t)) (Lam cs m (c t) (deriv c t) (Lw a (Wf t))) t := h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (LL_apply _).symm)
        rw [map_smul]; exact h2.const_smul ph
    have hst0 : GR R (c 0) (ph • Lw a (Wf 0)) := by
      have h1 := wall_start hG hΨ hs hM (by omega) hω hp hsp hw hx₀
      have h2 : Wf 0 = (w (Tr a x₀), 0) := by rw [hW0]; simp only [c2, TC_re]
      rw [c2, h2]; exact h1
    obtain ⟨y, hy⟩ := reach hM hk.belts.real hS hTS hreal hx c1 hr hfl hst0 c5 c3
    refine ⟨y, hy.congr fun t => ?_⟩
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, cdot_TC, mul_div_assoc]
    congr 2
    ring

end Main

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FOLDU

open scoped InnerProductSpace

section Order

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E} {a : B → E}

variable (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a)

theorem prod_list (χ : Bicolouring cs) (b : Bool) : χ.prod b = ((Finset.univ.filter fun i => χ.colour i = b).toList.map cs.simple).prod := by
  unfold Bicolouring.prod Finset.noncommProd
  have h : (Finset.univ.filter fun i => χ.colour i = b).val.map cs.simple = (((Finset.univ.filter fun i => χ.colour i = b).toList.map cs.simple : List W) : Multiset W) := by
    rw [← Multiset.map_coe, Finset.coe_toList]
  simp only [h]
  exact Multiset.noncommProd_coe _ _

include hG hΦ hs in
theorem coxElt_Tr (l : List B) (v : B →₀ ℝ) : coxElt a l (Tr a v) = Tr a (F16.CoxeterSystem.geometricRepresentation cs (l.map cs.simple).prod v) := by
  induction l with
  | nil => simp [coxElt]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul]
    have h : coxElt a (i :: l) = refl (a i) * coxElt a l := by unfold coxElt; rw [List.map_cons, List.prod_cons]
    rw [h]
    show refl (a i) (coxElt a l (Tr a v)) = _
    rw [ih, refl_Tr (cs := cs) hG hΦ hs]; rfl

/-- the order of the two-coloured Coxeter element of `cs` is the order of the product of the reflections in the `a_i`, first the nodes of the colour `true`, then the others -/
theorem order_ex (hG : IsGram M a) (hΦ : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) (χ : Bicolouring cs) :
    ∃ l : List B, IsOrder l ∧ orderOf (coxElt a l) = χ.order := by
  let l : List B := (Finset.univ.filter fun i => χ.colour i = true).toList ++ (Finset.univ.filter fun i => χ.colour i = false).toList
  refine ⟨l, ⟨?_, fun i => ?_⟩, ?_⟩
  · refine List.nodup_append.2 ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro i hi j hj e
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [e, hj] at hi; exact absurd hi (by simp)
  · simp only [l, List.mem_append, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    cases χ.colour i <;> simp
  · unfold Bicolouring.order
    have h1 : (l.map cs.simple).prod = χ.prod true * χ.prod false := by rw [prod_list, prod_list, ← List.prod_append, ← List.map_append]
    rw [← h1, orderOf_eq_orderOf_iff]
    intro n
    have key : ∀ (n : ℕ) (v : B →₀ ℝ), ((coxElt a l) ^ n) (Tr a v) = Tr a (F16.CoxeterSystem.geometricRepresentation cs ((l.map cs.simple).prod ^ n) v) := fun n => by
      induction n with
      | zero => intro v; simp
      | succ n ih =>
        intro v
        rw [pow_succ, pow_succ, map_mul]
        show ((coxElt a l) ^ n) (coxElt a l (Tr a v)) = _
        rw [coxElt_Tr (cs := cs) hG hΦ hs, ih]; rfl
    constructor
    · intro h
      refine F16.Glue.geometricRepresentation_injective cs ?_
      refine LinearMap.ext fun v => DFunLike.coe_injective (Tr_inj hs ?_)
      rw [← key n v, h, map_one]; rfl
    · intro h
      refine LinearIsometryEquiv.ext fun x => ?_
      have hx : x ∈ Submodule.span ℝ (Set.range a) := by rw [hsp]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [← Tr_simple (a := a) i, key n, h, map_one]; rfl
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]; rfl
      | smul c x _ hx => rw [map_smul, hx]; rfl

end Order

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

section Cone

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the cone over the first copy is the zero set of the second coordinate vector `φ` of the fan -/
theorem cone_iff (z : VC cs) : z ∈ Cone1 cs χ st m ↔ ∀ b, phiV χ st m ((toVC cs).symm z) b = 0 := by
  have hm : 1 ≤ m := by omega
  constructor
  · rintro ⟨A, hA, lam, hl, rfl⟩ b
    rw [LinearEquiv.symm_apply_apply, (cone_crd hM χ hm2 hst hA hl).1]
  · intro h
    obtain ⟨A, A', hz⟩ := (MP hM χ hm2 hst).at_ex ((toVC cs).symm z)
    refine ⟨A, hz.1.1, psiV χ st m ((toVC cs).symm z), (MP hM χ hm2 hst).psi0 _, ?_⟩
    rw [← LinearEquiv.symm_apply_eq]
    have h1 := hz.eq
    rw [Finset.sum_eq_zero (s := A') (f := fun b => (MP hM χ hm2 hst).phi ((toVC cs).symm z) b • (MP hM χ hm2 hst).r2 b) fun b _ => by rw [show (MP hM χ hm2 hst).phi ((toVC cs).symm z) b = 0 from h b, zero_smul], add_zero] at h1
    exact h1

include hM hst hm2 in
theorem cone_zero : (0 : VC cs) ∈ Cone1 cs χ st m := by
  obtain ⟨A, A', hz⟩ := (MP hM χ hm2 hst).at_ex 0
  exact ⟨A, hz.1.1, fun _ => 0, fun _ => le_rfl, by simp⟩

include hM hst hm2 in
theorem cone_closed : IsClosed (Cone1 cs χ st m) := by
  have h : Cone1 cs χ st m = ⋂ b, {z : VC cs | phiV χ st m ((toVC cs).symm z) b = 0} := by
    ext z; rw [cone_iff hM χ hm2 hst, mem_iInter]; rfl
  rw [h]
  refine isClosed_iInter fun b => isClosed_eq ?_ continuous_const
  exact ((crd_all hM χ hm2 hst).2.1 b).comp (tv cs).symm.continuous

include hM hst hm2 in
theorem cone_W (w : W) {z : VC cs} (hz : z ∈ Cone1 cs χ st m) : w • z ∈ Cone1 cs χ st m := by
  classical
  obtain ⟨A, hA, lam, hl, rfl⟩ := hz
  refine ⟨A.image (Wa cs w), by rw [Finset.coe_image]; exact fcs_W χ w hA, fun a => lam (Wa cs w⁻¹ a), fun a => hl _, ?_⟩
  rw [← LinearEquiv.symm_apply_eq, tv_smul, LinearEquiv.symm_apply_apply, map_sum, Finset.sum_image fun a _ a' _ e => CONFN.Wa_inj w e]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, W_rv χ w false (fcs_vtx χ hA ha)]
  congr 2
  have := FLATCHARTS.Wa_inv (cs := cs) w⁻¹ a
  rw [inv_inv] at this; exact this.symm

include hM hst hm2 in
theorem cone_rot {z : VC cs} (hz : z ∈ Cone1 cs χ st m) : zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) ∈ Cone1 cs χ st m := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨A, hA, lam, hl, rfl⟩ := hz
  refine ⟨A.image (Rm χ st), by rw [Finset.coe_image]; exact fcs_R hM χ hm hst hA, fun a => lam (Ri χ st a), fun a => hl _, ?_⟩
  have e : ∀ v : V × V, zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (toVC cs v) = toVC cs (ze χ m v) := fun v => by
    unfold zc; rw [LinearEquiv.symm_apply_apply]; rfl
  have hv : ∀ a ∈ A, a ∈ Vtx χ st m := fun a ha => fcs_vtx χ hA ha
  rw [e, e, map_sum, map_sum, Finset.sum_image fun a ha a' ha' h => by rw [← Ri_R hM χ hst (hv a ha), ← Ri_R hM χ hst (hv a' ha'), h]]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_smul, map_smul, ze_1 χ (hv a ha), ze_2 hM χ hst (hv a ha)]
  show _ = lam (Ri χ st (Rm χ st a)) • _
  rw [Ri_R hM χ hst (hv a ha)]

variable {X : ODDPLAN.BProp} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {Φ : Reg cs ≃ₜ Reg cs} {Φ' : VC cs ≃ₜ VC cs}

include hM hst hm2 in
/-- `K_1` is a cone -/
theorem K1_scale (hPer : EXTENDM.IsPerReg cs χ st m Φ) (hP : ∀ e : Reg cs, Φ' e.1 = (Φ e).1) (t : ℝ) {e : VC cs} (he : e ∈ K1 cs χ st m Φ') : mv cs (t : ℂ) e ∈ K1 cs χ st m Φ' := by
  have hD : Dense (Reg cs) := by
    have h := (EXTENDM.off_dense hM χ).preimage (tv cs).symm.isOpenMap
    have h2 : (tv cs).symm ⁻¹' {z : V × V | ¬ OnMir cs z} = Reg cs := Set.ext fun e => reg_mir e
    rwa [h2] at h
  have h1 : ∀ e : VC cs, Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e := by
    have hc : IsClosed {e : VC cs | Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e} :=
      isClosed_eq (Φ'.continuous.comp (EXTENDM.mvH cs (t : ℂ)).continuous) ((continuous_const_smul (Real.exp (EXTENDM.ka χ m * t))).comp Φ'.continuous)
    have h2 : Reg cs ⊆ {e : VC cs | Φ' (mv cs (t : ℂ) e) = Real.exp (EXTENDM.ka χ m * t) • Φ' e} := fun e he => by
      have h3 := EXTENDM.dil χ hM hm2 hst hPer ⟨e, he⟩ t
      have h4 : ∀ e : Reg cs, TT Φ 1 e = (toVC cs).symm (Φ' e.1) := fun e => by
        rw [hP]; unfold ENDN.TT; rw [one_smul]; rfl
      rw [h4, h4, ← map_smul] at h3
      exact (toVC cs).symm.injective h3
    intro e
    exact (hc.closure_subset_iff.2 h2) (hD e)
  obtain ⟨A, hA, lam, hl, h⟩ := he
  refine ⟨A, hA, fun a => Real.exp (EXTENDM.ka χ m * t) * lam a, fun a => mul_nonneg (Real.exp_pos _).le (hl a), ?_⟩
  rw [h1, h, ← map_smul, Finset.smul_sum]
  congr 1; exact Finset.sum_congr rfl fun a _ => smul_smul _ _ _

end Cone

end SETCMP

open Topology Filter Set

namespace SETCMP

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ODDPLAN (IsPkg IsSt)

open FOLDU

open scoped InnerProductSpace

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

theorem per_of {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ} {Φ : Reg cs ≃ₜ Reg cs} (h : ODDPLAN.IsPerReg cs χ st m Φ) : EXTENDM.IsPerReg cs χ st m Φ :=
  ⟨h.winv, fun e C y f A x hF hx hw => by
    obtain ⟨g, h1, h2, h3, h4⟩ := h.per e C y f A x hF hx hw
    exact ⟨g, h1, h2, h3, h4⟩⟩

/-- **SETCMP.** -/
theorem setcmp.{u} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) :
    ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ (∀ e ∈ K1 cs χ st m Φ', ∀ t : ℝ, mv cs (t : ℂ) e ∈ K1 cs χ st m Φ') ∧ (∃ e : Reg cs, e.1 ∈ K1 cs χ st m Φ') ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ψ : Set E) (a : B → E), IsGram M a → IsRootSystem Ψ → IsSimpleSystem Ψ a →
        ∀ e ∈ K1 cs χ st m Φ', TC a (vc cs e) ∈ REDS.SIG1S Ψ a χ.colour m χ.order := by
  obtain ⟨R, Hb, Φ, hk⟩ := L101ODD.pkg_odd (Fintype.card B + 1) m ⟨hm, hm2⟩ B W M cs hM (Nat.lt_succ_self _) χ st hst
  obtain ⟨Φ', hP, hH⟩ := hk.ext
  refine ⟨Φ', hH, fun e he t => K1_scale hM χ hm2 hst (per_of hk.per) hP t he, ?_, fun E _ _ Ψ a hG hΨ hs e he => cone_sub hM hm2 hst hk hP hG hΨ hs he⟩
  have h0 : (0 : VC cs) ∈ K1 cs χ st m Φ' := by
    show Φ' 0 ∈ Cone1 cs χ st m
    have h2 : Φ' (toVC cs 0) = toVC cs 0 := hH.1
    rw [map_zero] at h2
    rw [h2]; exact cone_zero hM χ hm2 hst
  obtain ⟨_, e', -, he'⟩ := closure_nonempty_iff.1 ⟨_, cone_dense hM χ hm2 hst hP h0⟩
  exact ⟨e', he'⟩

end Final

end SETCMP
