/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LiftTrueReal
public import Library.MilnorTools.CritChain
public import Library.MilnorTools.PerOfHol
public import Library.MilnorTools.SinSmall

@[expose] public section

/-!
# A chart at a vertex from its values at one point

HAND PROOF. Near the ray of a vertex `v` the facets with `v` belong to two belts, the clusters `J_s`
and `J_(s+1)` with `v` in both. For each belt the given solution is a flat map on the tube `{Re w >
0}` in the flat coordinates `w` of the facet. The theorem `vchart_of_seed`: let `Θ` be a local
homeomorphism near the ray that commutes with the stabilizer, respects regular points and is flat in
the coordinates of each facet. Assume a seed: in each neighbourhood of the ray one point, for one of
the two belts, near which the belt map equals the orbit of `Θ`. Then the equation holds for both
belts on a smaller neighbourhood, so `Θ` is a chart of the vertex.

(1) From one point to the star. In the coordinates of one facet the points near the vertex with `Re
w > 0` form a convex open set. Both sides are flat there. Two flat maps that agree near one point
agree on a connected set (`spread`, `seed_on`).

(2) From one belt to the other. If `Re w_k = 0` and `Im w_k < 0` at the places of the time `s`, the
same point is in a facet of the next belt, with the coordinates changed by `w_k ↦ -w_k`, `w_e ↦ w_e
+ ∑ κ_ek w_k`. This is proved by one exchange at a time (`flip1`, `flips_T`, `belt_next`). The two
belt maps fit at this wall (`belts_fit`). A point of the wall is in the closure of both tubes. A
flat germ there that equals the first map on one side equals the second on the other side
(`wall_near`, `second`). Near each point of the wall there is a regular point with the same real
parts (`reg_near`). There the expressions of `Θ` in the coordinates of the two facets are one flat
germ: two frames at a point are related by a real matrix, and it is enough to compare them at points
with the same real parts (`mat`, `two_loc`). So the equation holds for one belt exactly when it
holds for the other (`on_iff`).

(3) From one facet to all facets. The value of `Θ` at given coordinates does not depend on the facet
with the vertex (`ind`), because `W` and its stabilizer act. The coordinates of a point near the ray
are near those of the vertex, for all facets at once (`near`). The new domain is the intersection of
the images of a small neighbourhood under the finite stabilizer (`on_belt`, `vchart_of_seed`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

open Topology Filter

namespace VBELT

open RAY (FlatSys ActSys Tb rp ip)

open ODDEND (LinSys flS KS Fit hat roA RP UP hat_fl hat_eq flS_up flS_flS ident)

section Abs

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q : ℝ → X → X}

theorem flS_cont (A : Finset B) (c : B → B → ℝ) : Continuous (flS A c) := by
  refine continuous_pi fun j => ?_
  unfold flS
  by_cases hj : j ∈ A
  · simp only [hj, ite_true]; fun_prop
  · simp only [hj, ite_false]; fun_prop

/-- a point of the wall is in the closure of both tubes -/
theorem wall_near {A : Finset B} {c : B → B → ℝ} {w₀ : B → ℂ} (h1 : ∀ k ∈ A, (w₀ k).re = 0) (h2 : ∀ e, e ∉ A → 0 < (w₀ e).re) :
    (∃ᶠ w in 𝓝 w₀, w ∈ RP B) ∧ ∃ᶠ w in 𝓝 w₀, flS A c w ∈ RP B := by
  have key : ∀ s : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, e ∉ A → 0 < (w₀ e).re + s * t ∧ 0 < (w₀ e).re + s * t + ∑ k ∈ A, c e k * (s * t) := fun s => by
    refine nhdsWithin_le_nhds (eventually_all.2 fun e => ?_)
    by_cases he : e ∈ A
    · exact Eventually.of_forall fun t h => absurd he h
    · have c1 : Continuous fun t : ℝ => (w₀ e).re + s * t := by fun_prop
      have c2 : Continuous fun t : ℝ => (w₀ e).re + s * t + ∑ k ∈ A, c e k * (s * t) := by fun_prop
      have d1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < (w₀ e).re + s * t := (isOpen_lt continuous_const c1).mem_nhds (by simpa using h2 e he)
      have d2 : ∀ᶠ t : ℝ in 𝓝 0, 0 < (w₀ e).re + s * t + ∑ k ∈ A, c e k * (s * t) := (isOpen_lt continuous_const c2).mem_nhds (by simpa using h2 e he)
      exact (d1.and d2).mono fun t h _ => h
  have hc : ∀ s : ℝ, Tendsto (fun t : ℝ => fun j => w₀ j + ((s * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 w₀) := fun s => by
    have : Continuous fun t : ℝ => fun j => w₀ j + ((s * t : ℝ) : ℂ) := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, Complex.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  constructor
  · refine (hc 1).frequently (((key 1).and self_mem_nhdsWithin).frequently.mono fun t h j => ?_)
    have ht : (0 : ℝ) < t := h.2
    show 0 < (w₀ j + ((1 * t : ℝ) : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    by_cases hj : j ∈ A
    · rw [h1 j hj]; linarith
    · exact (h.1 j hj).1
  · refine (hc (-1)).frequently (((key (-1)).and self_mem_nhdsWithin).frequently.mono fun t h j => ?_)
    have ht : (0 : ℝ) < t := h.2
    by_cases hj : j ∈ A
    · simp only [flS, hj, ite_true, Complex.neg_re, Complex.add_re, Complex.ofReal_re]; rw [h1 j hj]; linarith
    · rw [ODDEND.flS_re A c _ hj]
      have e1 : ∑ k ∈ A, c j k * (w₀ k + ((-1 * t : ℝ) : ℂ)).re = ∑ k ∈ A, c j k * (-1 * t) := Finset.sum_congr rfl fun k hk => by
        rw [Complex.add_re, Complex.ofReal_re, h1 k hk, zero_add]
      show 0 < (w₀ j + ((-1 * t : ℝ) : ℂ)).re + ∑ k ∈ A, c j k * (w₀ k + ((-1 * t : ℝ) : ℂ)).re
      rw [e1, Complex.add_re, Complex.ofReal_re]; exact (h.1 j hj).2

/-- **ONE BELT GIVES THE OTHER.** `f₁`, `f₀` are flat on `{Re > 0}` and fit at the wall `A`; `w₀` is a point of the wall, `Γ` a flat germ at `w₀`. If one of the two tubes is `Γ` near `w₀`, the other is `Γ` near `w₀`. -/
theorem second (hF : FlatSys Fl) (hL : LinSys Fl) (hQ : ActSys Fl roA Q) {A : Finset B} {c : B → B → ℝ} {f₁ f₀ Γ : (B → ℂ) → X} (h₁ : ∀ w ∈ RP B, Fl f₁ w) (h₀ : ∀ w ∈ RP B, Fl f₀ w) (hfit : Fit Q 1 A c f₁ f₀)
    {w₀ : B → ℂ} (a1 : ∀ k ∈ A, (w₀ k).re = 0) (a2 : ∀ e, e ∉ A → 0 < (w₀ e).re) (a3 : ip w₀ ∈ KS 1 A c) (hΓ : Fl Γ w₀) :
    (∀ᶠ w in 𝓝 w₀, w ∈ RP B → f₁ w = Γ w) ↔ ∀ᶠ w in 𝓝 w₀, flS A c w ∈ RP B → f₀ (flS A c w) = Γ w := by
  have c1 := (flS_cont A c)
  have oU : IsOpen (UP B 1) := by
    have : UP B 1 = ⋂ j, {w : B → ℂ | 0 < 1 * (w j).im} := by ext; simp [UP]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  have oR : IsOpen (RP B) := by
    have : RP B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext; simp [RP]
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  have hK : ∀ᶠ w in 𝓝 w₀, ip w ∈ KS 1 A c := by
    have : ∀ w : B → ℂ, ip w ∈ KS 1 A c ↔ flS A c w ∈ UP B 1 := fun w => ⟨flS_up, fun h => ⟨fun k hk => by
        have := h k; simp only [flS, hk, ite_true, Complex.neg_im] at this; show 1 * (w k).im < 0; linarith, fun e he => by
        have := h e; rw [ODDEND.flS_im A c w he] at this; exact this⟩⟩
    simp only [this]
    exact c1.continuousAt.eventually (oU.mem_nhds ((this w₀).1 a3))
  set H : (B → ℂ) → X := fun w => hat Q 1 f₀ (flS A c w) with hH
  have b1 : ∀ᶠ w in 𝓝 w₀, Fl H w := hK.mono fun w hw => hL.flip (hat_fl hQ (Or.inl rfl) h₀ (flS_up hw))
  have b2 : ∀ᶠ w in 𝓝 w₀, w ∈ RP B → f₁ w = H w := hK.mono fun w hw h => hfit w ⟨fun j => h j, hw⟩
  have b3 : ∀ᶠ w in 𝓝 w₀, flS A c w ∈ RP B → f₀ (flS A c w) = H w := hK.mono fun w hw h => (hat_eq hQ (Or.inl rfl) h₀ h (flS_up hw)).symm
  obtain ⟨n1, n2⟩ := wall_near (c := c) a1 a2
  have key : ∀ S : Set (B → ℂ), IsOpen S → (∃ᶠ w in 𝓝 w₀, w ∈ S) → (∀ᶠ w in 𝓝 w₀, w ∈ S → Γ w = H w) → ∀ᶠ w in 𝓝 w₀, Γ w = H w := fun S hS hf he => by
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hF.ev _ _ hΓ).and (b1.and he))
    obtain ⟨w₁, k1, k2⟩ := (hf.and_eventually (Metric.ball_mem_nhds w₀ hε)).exists
    exact Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, ident hF (convex_ball w₀ ε) (fun w hw => (hb w hw).1) (fun w hw => (hb w hw).2.1) (hS.inter Metric.isOpen_ball) k2 ⟨k1, k2⟩ fun w hw => (hb w hw.2).2.2 hw.1⟩
  constructor
  · intro h
    have := key _ oR n1 ((h.and b2).mono fun w hw hr => (hw.1 hr).symm.trans (hw.2 hr))
    exact (this.and b3).mono fun w hw hr => (hw.2 hr).trans hw.1.symm
  · intro h
    have := key _ (oR.preimage c1) n2 ((h.and b3).mono fun w hw hr => (hw.1 hr).symm.trans (hw.2 hr))
    exact (this.and b2).mono fun w hw hr => (hw.2 hr).trans hw.1.symm

end Abs

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP

open HOLM (FlatCo)

open ODDEND (RP)

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {x : B → ℤ × B}

include hM hst hm2 in
theorem flatCo {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {z : V × V} (hz : z ∈ Stc χ st m A) :
    FlatCo cs χ st m C y (A : Set Cl) x (toVC cs z) fun i => QU χ st m A z (VIII11M.cl χ st m (x i) (y (x i))) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨A', hl, hzt⟩ := hz
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hl.2.1
  obtain ⟨x', hx'⟩ := enu_ex hM χ hm hst hB.clu
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  have h2 := flat2 hM χ hm2 hst
  obtain ⟨-, -, p3, p4, -⟩ := h2.2.2.1 A A' hl z hzt
  obtain ⟨A1, A1', -, q1, q2, -⟩ := (h2.1 z).1
  refine ⟨D, y', f', A', x', G, fun i => psiV χ st m z (VIII11M.cl χ st m (x i) (y (x i))), fun j => phiV χ st m z (VIII11M.cl χ st m (x' j) (y' (x' j))), hB, hl.2.2, hx', hG, fun _ => q1 _, fun _ => q2 _, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    refine p3.trans ?_
    rw [sum_A hM χ hst hA hx, sum_A hM χ hst hB hx']
    rfl
  · funext i
    have hi : VIII11M.cl χ st m (x i) (y (x i)) ∈ A := by
      have h3 := vert_rng hM χ hst hA hx
      exact Finset.mem_coe.1 (h3 ▸ Set.mem_range_self i)
    have hD : ∀ b ∈ D, FUSSPL.IsPl χ b := hB.clu.1.pl
    refine (p4 _ hi).trans ?_
    rw [sum_A hM χ hst hB hx']
    show _ = ((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I
    rw [mul_comm Complex.I, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gV_lif hM χ hm hst hA hG hD (hx.1 i) (hx'.1 j) (y' (x' j)), Complex.ofReal_mul]
    rfl

/-- the vertex of the label `x i` -/
def vt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (y : ℤ × B → (B →₀ ℝ)) (x : B → ℤ × B) (i : B) : Set ((ℤ × B) × (B →₀ ℝ)) := cl χ st m (x i) (y (x i))

/-- a function of the nodes as a function of the vertices -/
noncomputable def sp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (y : ℤ × B → (B →₀ ℝ)) (x : B → ℤ × B) (r : B → ℝ) : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ := fun a => ∑ i, if vt χ st m y x i = a then r i else 0

include hM hst in
theorem vt_inj {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) : Function.Injective (vt χ st m y x) := vert_inj hM χ hst hA hx

theorem vt_mem {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) (i : B) : vt χ st m y x i ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)

include hM hst in
theorem vt_sur {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {a : Cl} (ha : a ∈ A) : ∃ i, vt χ st m y x i = a := by
  have h3 := vert_rng hM χ hst hA hx
  exact (h3 ▸ Finset.mem_coe.2 ha : a ∈ Set.range _)

include hM hst in
theorem sp_vt {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) (r : B → ℝ) (i : B) : sp χ st m y x r (vt χ st m y x i) = r i := by
  unfold sp
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun h => hj (vt_inj hM χ hst hA hx h)) (fun h => absurd (Finset.mem_univ _) h)]
  exact ite_eq_left rfl

theorem sp_cont : Continuous (sp χ st m y x) := by
  refine continuous_pi fun a => ?_
  unfold sp
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases h : vt χ st m y x i = a
  · simp only [h, ite_true]; exact continuous_apply i
  · simp only [h, ite_false]; exact continuous_const

/-- **the point of the star of the facet `A` with the flat coordinates `w`** (used for `Re w ≥ 0`) -/
noncomputable def pA {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → (B →₀ ℝ)) (x : B → ℤ × B) (w : B → ℂ) : V × V :=
  GLUEM.ch hA (sp χ st m y x fun i => (w i).re) (sp χ st m y x fun i => (w i).im)

theorem pA_cont {A : Finset Cl} (hA : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → (B →₀ ℝ)) (x : B → ℤ × B) : Continuous (pA hM χ hm2 hst hA y x) := by
  have h1 := GLUEM.ch_cont (P := MP hM χ hm2 hst) hA
  have h2 : Continuous fun w : B → ℂ => (sp χ st m y x (fun i => (w i).re), sp χ st m y x fun i => (w i).im) :=
    (Continuous.comp (g := sp χ st m y x) (f := fun w : B → ℂ => fun i => (w i).re) (sp_cont χ) (by fun_prop)).prodMk (Continuous.comp (g := sp χ st m y x) (f := fun w : B → ℂ => fun i => (w i).im) (sp_cont χ) (by fun_prop))
  exact Continuous.comp (g := fun p : (Cl → ℝ) × (Cl → ℝ) => GLUEM.ch (P := MP hM χ hm2 hst) hA p.1 p.2) (f := fun w : B → ℂ => (sp χ st m y x (fun i => (w i).re), sp χ st m y x fun i => (w i).im)) h1 h2

/-- the point `pA w` -/
theorem pA_at {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {w : B → ℂ} (hw : ∀ i, 0 ≤ (w i).re) :
    ∃ D, (MP hM χ hm2 hst).At (pA hM χ hm2 hst hF y x w) A D ∧ (∀ i, (MP hM χ hm2 hst).psi (pA hM χ hm2 hst hF y x w) (vt χ st m y x i) = (w i).re) ∧
      ∀ i, (MP hM χ hm2 hst).im A (pA hM χ hm2 hst hF y x w) (vt χ st m y x i) = (w i).im := by
  obtain ⟨D, h1, h2, -, h4⟩ := GLUEM.ch_at hF (u := sp χ st m y x fun i => (w i).re) (sp χ st m y x fun i => (w i).im) fun a ha => by
    obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [sp_vt hM χ hst hA hx]; exact hw i
  refine ⟨D, h1, fun i => ?_, fun i => ?_⟩
  · refine (congrFun h2 _).trans ?_
    show (if _ then _ else _) = _
    rw [ite_eq_left (vt_mem χ hA hx i), sp_vt hM χ hst hA hx]
  · refine (h4 _ (vt_mem χ hA hx i)).trans ?_
    rw [sp_vt hM χ hst hA hx]

/-- the coordinate as a complex number -/
theorem QU_at (A : Finset Cl) (z : V × V) (a : Cl) : QU χ st m A z a = (((MP hM χ hm2 hst).psi z a : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A z a : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · unfold QU; simp; rfl
  · rw [QU_im hM χ hm2 hst]; simp

/-- a point of the star is given by its coordinates -/
theorem at_flat {A : Finset Cl} (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {z : V × V} {D : Finset Cl} (h : (MP hM χ hm2 hst).At z A D) {w : B → ℂ}
    (h1 : ∀ i, (MP hM χ hm2 hst).psi z (vt χ st m y x i) = (w i).re) (h2 : ∀ i, (MP hM χ hm2 hst).im A z (vt χ st m y x i) = (w i).im) : FlatCo cs χ st m C y (A : Set Cl) x (toVC cs z) w := by
  have h3 : z ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, h⟩
  have h4 := flatCo hM χ hm2 hst hA hx h3
  have : w = fun i => QU χ st m A z (VIII11M.cl χ st m (x i) (y (x i))) := funext fun i => by
    rw [QU_at hM χ hm2 hst]
    apply Complex.ext <;> simp
    · exact (h1 i).symm
    · exact (h2 i).symm
  rw [this]; exact h4

theorem pA_flat {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {w : B → ℂ} (hw : ∀ i, 0 ≤ (w i).re) :
    FlatCo cs χ st m C y (A : Set Cl) x (toVC cs (pA hM χ hm2 hst hF y x w)) w := by
  obtain ⟨D, h1, h2, h3⟩ := pA_at hM χ hm2 hst hF hA hx hw
  exact at_flat hM χ hm2 hst hA hx h1 h2 h3

/-- a point with the flat coordinates `w` is `pA w` -/
theorem pA_of {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : VIII11M.Fct χ st m C y f (A : Set Cl)) (hx : VIII11M.Enu χ st m C x) {e : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y (A : Set Cl) x e w) :
    toVC cs (pA hM χ hm2 hst hF y x w) = e ∧ ∃ D, (MP hM χ hm2 hst).At ((toVC cs).symm e) A D ∧ (∀ i, (MP hM χ hm2 hst).psi ((toVC cs).symm e) (vt χ st m y x i) = (w i).re) ∧
      ∀ i, (MP hM χ hm2 hst).im A ((toVC cs).symm e) (vt χ st m y x i) = (w i).im := by
  obtain ⟨D, h1, h2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx h
  have h3 : ∀ i, w i = (((MP hM χ hm2 hst).psi ((toVC cs).symm e) (vt χ st m y x i) : ℝ) : ℂ) + (((MP hM χ hm2 hst).im A ((toVC cs).symm e) (vt χ st m y x i) : ℝ) : ℂ) * Complex.I := fun i => (h2 i).trans (QU_at hM χ hm2 hst _ _ _)
  have h4 : ∀ i, (w i).re = (MP hM χ hm2 hst).psi ((toVC cs).symm e) (vt χ st m y x i) := fun i => by rw [h3 i]; simp
  have h5 : ∀ i, (w i).im = (MP hM χ hm2 hst).im A ((toVC cs).symm e) (vt χ st m y x i) := fun i => by rw [h3 i]; simp
  refine ⟨?_, D, h1, fun i => (h4 i).symm, fun i => (h5 i).symm⟩
  rw [← (toVC cs).apply_symm_apply e]
  congr 1
  refine GLUEM.ch_of hF h1 (fun a ha => ?_) fun a ha => ?_
  · obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [sp_vt hM χ hst hA hx]; exact h4 i
  · obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [sp_vt hM χ hst hA hx]; exact h5 i

end Fan

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open ODDEND (RP)

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {x : B → ℤ × B} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

/-- the coordinates after one flip at the label of `b`, at the points of the wall with `Im < 0` -/
def FlipAt (S S' : Finset Cl) (C : Set (ℤ × B)) (y y' : ℤ × B → V) (b b' : ℤ × B) (c₀ : ℤ × B → ℝ) : Prop :=
  ∀ z D, (MP hM χ hm2 hst).At z S D → (MP hM χ hm2 hst).psi z (cl χ st m b (y b)) = 0 → (MP hM χ hm2 hst).im S z (cl χ st m b (y b)) < 0 →
    (MP hM χ hm2 hst).At z S' D ∧ (MP hM χ hm2 hst).psi z (cl χ st m b' (y' b')) = 0 ∧ (MP hM χ hm2 hst).im S' z (cl χ st m b' (y' b')) = -(MP hM χ hm2 hst).im S z (cl χ st m b (y b)) ∧
      ∀ e ∈ FIVEFLIPS.Rem χ st m C b, (MP hM χ hm2 hst).im S' z (cl χ st m e (y e)) = (MP hM χ hm2 hst).im S z (cl χ st m e (y e)) + c₀ e * (MP hM χ hm2 hst).im S z (cl χ st m b (y b))

theorem flip1 {S : Finset Cl} (hA : Fct χ st m C y f (S : Set Cl)) (h : TUBE.WallC χ st m C C' b b' c₀) :
    ∃ (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl), Fct χ st m C' y' f' (S' : Set Cl) ∧ (∀ e ∈ FIVEFLIPS.Rem χ st m C b, y' e = y e) ∧ FlipAt hM χ hm2 hst S S' C y y' b b' c₀ := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hlo := h.nx.lo
  have hhi := h.nx.hi
  let g : (ℤ × B) →₀ ℝ := Finsupp.onFinset (Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1) (fun e => if e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 then c₀ e else 0) fun e he => by
    by_contra hn; exact he (if_neg hn)
  have g1 : ∀ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, g e = c₀ e := fun e he => if_pos he
  have g2 : g.support ⊆ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := Finsupp.support_onFinset_subset
  have gs : ∀ F : ℤ × B → V, (g.sum fun e r => r • F e) = ∑ e ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c₀ e • F e := fun F => by
    refine (Finsupp.sum_of_support_subset g g2 (fun e r => r • F e) fun i _ => zero_smul ℝ _).trans ?_
    exact Finset.sum_congr rfl fun e he => by rw [g1 e he]
  have hn : FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C b) b b' 1 g := by
    refine ⟨(FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl, h.nx.cl⟩, (FIVEFLIPS.cpl_iff hM χ hm hst _ _).2 ⟨h.nx.pl', h.nx.cl'⟩, hlo, hhi, one_pos, fun e he => ?_, ?_, by rw [h.nx.brk]; norm_num⟩
    · have h1 := g2 he
      refine ⟨((mem_Wn χ).1 h1).1, h.bt e h1 ?_⟩
      rw [← g1 e h1]; exact Finsupp.mem_support_iff.1 he
    · rw [gs, ← h.dr, one_smul]; abel
  obtain ⟨y₁, f₁, S₁, k1, k2, k3, k4⟩ := stp hM χ hm2 hst S hA h.mem hn
  rw [← h.eq] at k1
  have hce : ∀ a ∈ FIVEFLIPS.Rem χ st m C b, cfe χ st m y g (cl χ st m a (y a)) = c₀ a := fun a x3 => by
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) b.1 a
    have x4 : shk χ st m k a ∈ FIVEFLIPS.Rem χ st m C b := (FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b).sh a x3 k
    have x5 : shk χ st m k a ∈ Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1 := (mem_Wn χ).2 ⟨x4, hk⟩
    rw [← FIVEFLIPS.vtx_lift hM χ hst hA x3.1 k, cfe_win hM χ hst hA x4.1 hk.1 (by omega) fun x hx => ?_, g1 _ x5]
    · exact TUBE.lab_all hM χ hst (FIVEFLIPS.rem_pc hM χ hst hA.clu.1 b) h.sh x3 k
    · have x6 := (mem_Wn χ).1 (g2 hx)
      exact ⟨x6.1.1, x6.2.1, by omega⟩
  obtain ⟨t1, t2, t3, t4⟩ := k3
  refine ⟨y₁, f₁, S₁, k1, k2, fun z D hz h0 hi => ?_⟩
  have hr : ∀ d ∈ D, (MP hM χ hm2 hst).g S (cl χ st m b (y b)) d ≤ 0 := fun d hd => by
    have := row_sgn hz t1 (s := false) (by simp only [bsg]; simpa using hi) d hd
    simp only [bsg] at this; simpa using this
  obtain ⟨r1, r2⟩ := t4 D hz.1 hr
  rw [t3] at r1
  obtain ⟨q1, q2, q3, q4⟩ := PM.change hz t1 h0 t2 r1 r2
  rw [← t3] at q1 q3 q4
  refine ⟨q1, q2, q3, fun e he => ?_⟩
  have e1 : cl χ st m e (y e) ∈ S.erase (cl χ st m b (y b)) :=
    Finset.mem_erase.2 ⟨fun h9 => he.2 ((vx_iff hM χ hst hA h.mem).1 h9.symm), Finset.mem_coe.1 ((hA.vec _).2 ⟨e, he.1, rfl⟩)⟩
  rw [q4 _ e1, hce e he]

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis)

open FIVEFLIPS (Rem Add)

theorem pl_two (s : ℤ) (i : B) : IsPl χ (s + 2, i) ↔ IsPl χ (s, i) := by unfold IsPl; simp only; rw [show (s + 2) % 2 = s % 2 by omega]

theorem jp_lo {s : ℤ} {S : Set B} {i : B} (h : IsPl χ (s, i)) (hi : i ∉ S) : jp χ s S i = (s, i) := ((jp_iff χ s S (s, i)).1 ⟨h, Or.inr (Or.inl ⟨rfl, hi⟩)⟩).symm

theorem jp_hi {s : ℤ} {S : Set B} {i : B} (h : IsPl χ (s, i)) (hi : i ∈ S) : jp χ s S i = (s + 2, i) := ((jp_iff χ s S (s + 2, i)).1 ⟨(pl_two χ s i).2 h, Or.inr (Or.inr ⟨rfl, hi⟩)⟩).symm

theorem jp_mi {s : ℤ} {S : Set B} {i : B} (h : IsPl χ (s + 1, i)) : jp χ s S i = (s + 1, i) := ((jp_iff χ s S (s + 1, i)).1 ⟨h, Or.inl rfl⟩).symm

theorem pl_or (s : ℤ) (i : B) : IsPl χ (s, i) ∨ IsPl χ (s + 1, i) := by
  rcases jp_time χ (s := s) (S := ∅) i with h | h | h
  · exact Or.inr h.2
  · exact Or.inl h.2.1
  · exact absurd h.2.2 fun h => h

theorem jp_ne {s : ℤ} {S : Set B} {i j : B} (hj : j ≠ i) : jp χ s (insert i S) j = jp χ s S j := by
  rcases pl_or χ s j with h | h
  · by_cases h1 : j ∈ S
    · rw [jp_hi χ h h1, jp_hi χ h (Set.mem_insert_of_mem i h1)]
    · rw [jp_lo χ h h1, jp_lo χ h fun h2 => (Set.mem_insert_iff.1 h2).elim hj h1]
  · rw [jp_mi χ h, jp_mi χ h]

theorem mem_jt (s : ℤ) (S : Set B) (e : ℤ × B) : e ∈ Joint χ st m s S ↔ ∃ j, SL χ st m (jp χ s S j) e := by
  constructor
  · rintro ⟨u, h1, h2, h3⟩; exact ⟨u.2, by rw [← (jp_iff χ s S u).1 ⟨h1, h2⟩]; exact h3⟩
  · rintro ⟨j, hj⟩
    have h := (jp_iff χ s S (jp χ s S j)).2 (by rw [jp_snd])
    exact ⟨_, h.1, h.2, hj⟩

include hM hm2 hst in
/-- the next flip of a joint at a place of the time `s` -/
theorem wall_jt {s : ℤ} {S : Set B} {i : B} (hp : IsPl χ (s, i)) (hi : i ∉ S) : ∃ c₀, TUBE.WallC χ st m (Joint χ st m s S) (Joint χ st m s (insert i S)) (s, i) (s + 2, i) c₀ := by
  have hm : 1 ≤ m := by omega
  have hx := jp_enu hM χ hm hst (m := m) s S
  have e0 : jp χ s S i = (s, i) := jp_lo χ hp hi
  have hC := PERC.joint_cl hM χ hm hst (m := m) s S
  have hb : ((s, i) : ℤ × B) ∈ Joint χ st m s S := e0 ▸ hx.1 i
  have key : Add χ st m (Rem χ st m (Joint χ st m s S) (s, i)) (s + 2, i) = Joint χ st m s (insert i S) := by
    ext e
    rw [mem_jt]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · obtain ⟨j, hj, -⟩ := hx.2 e h1
        have hj' : SL χ st m (jp χ s S j) e := hj
        have hji : j ≠ i := fun h => h2 (by rw [h, e0] at hj'; exact hj')
        exact ⟨j, by rw [jp_ne χ hji]; exact hj'⟩
      · exact ⟨i, by rw [jp_hi χ hp (Set.mem_insert _ _)]; exact h⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · right; rw [hji, jp_hi χ hp (Set.mem_insert _ _)] at hj; exact hj
      · left
        rw [jp_ne χ hji] at hj
        have h1 : e ∈ Joint χ st m s S := (mem_jt χ s S e).2 ⟨j, hj⟩
        exact ⟨h1, fun h2 => hji ((hx.2 e h1).unique hj (by show SL χ st m (jp χ s S i) e; rw [e0]; exact h2))⟩
  obtain ⟨⟨b', hb', -⟩, -⟩ := PERC.flips hM χ hm hst hC hb
  have h1 := hb'.gap (s + 2, i) ((pl_two χ s i).2 hp) (by rw [key]; exact PERC.joint_cl hM χ hm hst s _) (by show s ≤ s + 2; omega) (by have := hb'.lo; exact this)
  rcases h1 with h1 | h1
  · have := congrArg Prod.fst h1; simp at this
  · rw [← h1] at hb'
    obtain ⟨c, hc⟩ := TUBE.wallC_ex hM χ hm hst hC hb hb'
    rw [key] at hc
    exact ⟨c, hc⟩

end Fan

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open ODDEND (RP)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis)

open FIVEFLIPS (Rem Add)

section Fan2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
/-- the numbers of the flip of one place of a joint are those of the belt -/
theorem wall_num {s : ℤ} {S : Set B} {i : B} (hp : IsPl χ (s, i)) (hi : i ∉ S) {κ : B → B → ℝ} (hκ : BC χ s κ) {c₀ : ℤ × B → ℝ} (h : TUBE.WallC χ st m (Joint χ st m s S) (Joint χ st m s (insert i S)) (s, i) (s + 2, i) c₀) :
    ∀ j, j ≠ i → jp χ s S j ∈ Rem χ st m (Joint χ st m s S) (s, i) ∧ c₀ (jp χ s S j) = κ j i := by
  have hm : 1 ≤ m := by omega
  have hL := PERC.LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hx := jp_enu hM χ hm hst (m := m) s S
  have e0 : jp χ s S i = (s, i) := jp_lo χ hp hi
  have hrem : ∀ j, j ≠ i → jp χ s S j ∈ Rem χ st m (Joint χ st m s S) (s, i) := fun j hj => ⟨hx.1 j, fun h2 => hj ((hx.2 _ (hx.1 j)).unique (ODDEND.sl_rfl hM χ hst _) (by show SL χ st m (jp χ s S i) _; rw [e0]; exact h2))⟩
  have hwn : ∀ j, j ≠ i → jp χ s S j ∈ Wn χ m (Rem χ st m (Joint χ st m s S) (s, i)) s := fun j hj => by
    obtain ⟨-, h1, h2⟩ := PERC.jp_cases χ s S j
    exact (mem_Wn χ).2 ⟨hrem j hj, h1, by omega⟩
  have hset : Wn χ m (Rem χ st m (Joint χ st m s S) (s, i)) s = (Finset.univ.erase i).image (jp χ s S) := by
    ext e
    rw [Finset.mem_image]
    constructor
    · intro he
      have h1 := (mem_Wn χ).1 he
      obtain ⟨j, hj, -⟩ := hx.2 e h1.1.1
      have hj : SL χ st m (jp χ s S j) e := hj
      obtain ⟨-, a1, a2⟩ := PERC.jp_cases χ s S j
      have h2 := win_ne hM χ (s := s) (m := m) ⟨a1, by omega⟩ h1.2 hj
      refine ⟨j, Finset.mem_erase.2 ⟨fun h3 => h1.1.2 ?_, Finset.mem_univ _⟩, h2⟩
      rw [h3, e0] at hj; exact hj
    · rintro ⟨j, hj, rfl⟩; exact hwn j (Finset.mem_erase.1 hj).1
  have hinj : Function.Injective (jp χ s S) := fun a b h => by have := congrArg Prod.snd h; rwa [jp_snd, jp_snd] at this
  have hz : ∀ j, j ≠ i → ¬ IsPl χ (s + 1, j) → c₀ (jp χ s S j) = 0 := fun j hj hn => by
    by_contra h0
    obtain ⟨h1, h2⟩ := h.bt _ (hwn j hj) h0
    rcases jp_time χ (s := s) (S := S) j with h3 | h3 | h3
    · exact hn h3.2
    · rw [h3.1] at h1; exact lt_irrefl _ h1
    · rw [h3.1] at h2; exact lt_irrefl _ h2
  have hdr := h.dr
  have hdr : dv χ (s, i) + dv χ (s + 2, i) = ∑ j ∈ Finset.univ.erase i, c₀ (jp χ s S j) • dv χ (jp χ s S j) := by
    refine hdr.trans ?_
    show ∑ e ∈ Wn χ m (Rem χ st m (Joint χ st m s S) (s, i)) s, _ = _
    rw [hset, Finset.sum_image fun a _ b _ h => hinj h]
  classical
  let κ' : B → B → ℝ := fun e k => if k = i then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k
  have hκ' : BC χ s κ' := by
    refine ⟨fun e k he => ?_, fun k hk => ?_⟩
    · show (if k = i then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k) = 0
      split_ifs
      · rfl
      · exact hκ.1 e k he
    · by_cases hki : k = i
      · subst hki
        rw [hdr]
        have : ∀ e, κ' e k • dv χ (s + 1, e) = if e ∈ Finset.univ.erase k then c₀ (jp χ s S e) • dv χ (jp χ s S e) else 0 := fun e => by
          show (if k = k then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k) • _ = _
          rw [if_pos rfl]
          by_cases he : IsPl χ (s + 1, e)
          · have hek : e ≠ k := fun h9 => pl_dis χ (h9 ▸ hk) he
            rw [if_pos he, if_pos (Finset.mem_erase.2 ⟨hek, Finset.mem_univ _⟩), jp_mi χ he]
          · rw [if_neg he, zero_smul]
            by_cases hek : e = k
            · rw [if_neg (by simp [hek])]
            · rw [if_pos (Finset.mem_erase.2 ⟨hek, Finset.mem_univ _⟩), hz e hek he, zero_smul]
        rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_ite_mem, Finset.univ_inter]
      · refine (hκ.2 k hk).trans (Finset.sum_congr rfl fun e _ => ?_)
        show _ = (if k = i then (if IsPl χ (s + 1, e) then c₀ (s + 1, e) else 0) else κ e k) • _
        rw [if_neg hki]
  intro j hj
  refine ⟨hrem j hj, ?_⟩
  by_cases hpj : IsPl χ (s + 1, j)
  · have h1 := (BELTM.bc_num hκ' hpj hp).trans (BELTM.bc_num hκ hpj hp).symm
    have h2 : κ' j i = c₀ (s + 1, j) := by
      show (if i = i then (if IsPl χ (s + 1, j) then c₀ (s + 1, j) else 0) else κ j i) = _
      rw [if_pos rfl, if_pos hpj]
    rw [jp_mi χ hpj, ← h2, h1]
  · rw [hz j hj hpj, hκ.1 j i hpj]

end Fan2

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open ODDEND (RP)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis)

open FIVEFLIPS (Rem Add)

section Fan2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the places of the time `s` -/
noncomputable def Zs (χ : Bicolouring cs) (s : ℤ) : Finset B := Fl0 χ s ∅ Set.univ

theorem zs_mem {s : ℤ} {i : B} : i ∈ Zs χ s ↔ IsPl χ (s, i) := by
  unfold Zs; rw [fl0_mem]; exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _, fun h => h⟩⟩

theorem flS_ins {s : ℤ} {κ : B → B → ℝ} (hκ : BC χ s κ) {T : Finset B} (hT : T ⊆ Zs χ s) {i : B} (hi : i ∈ Zs χ s) (hiT : i ∉ T) (w : B → ℂ) :
    flS T κ w i = w i ∧ flS (insert i T) κ w i = -w i ∧ ∀ j, j ≠ i → flS (insert i T) κ w j = flS T κ w j + (κ j i : ℂ) * w i := by
  have hz : ∀ j ∈ Zs χ s, ∀ k, κ j k = 0 := fun j hj k => hκ.1 j k fun h => pl_dis χ ((zs_mem χ).1 hj) h
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp only [flS, hiT, ite_false]
    rw [Finset.sum_eq_zero fun k _ => by rw [hz i hi k]; simp, add_zero]
  · simp only [flS, Finset.mem_insert_self, ite_true]
  · by_cases hjT : j ∈ T
    · simp only [flS, Finset.mem_insert_of_mem hjT, hjT, ite_true]; rw [hz j (hT hjT) i]; simp
    · have : j ∉ insert i T := fun h => (Finset.mem_insert.1 h).elim hj hjT
      simp only [flS, this, hjT, ite_false]
      rw [Finset.sum_insert hiT]; ring

include hM hm2 hst in
theorem flips_T {s : ℤ} {κ : B → B → ℝ} (hκ : BC χ s κ) {y : ℤ × B → V} {f : ℤ → W} {S : Finset Cl} (hA : Fct χ st m (Joint χ st m s ∅) y f (S : Set Cl)) (T : Finset B) :
    T ⊆ Zs χ s → ∃ (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl), Fct χ st m (Joint χ st m s T) y' f' (S' : Set Cl) ∧ (∀ e, IsPl χ (s + 1, e) → y' (s + 1, e) = y (s + 1, e)) ∧
      ∀ z D (w : B → ℂ), (MP hM χ hm2 hst).At z S D → (∀ j, (MP hM χ hm2 hst).psi z (vt χ st m y (jp χ s ∅) j) = (w j).re) → (∀ j, (MP hM χ hm2 hst).im S z (vt χ st m y (jp χ s ∅) j) = (w j).im) →
        (∀ k ∈ Zs χ s, (w k).re = 0 ∧ (w k).im < 0) → (MP hM χ hm2 hst).At z S' D ∧
          ∀ j, (MP hM χ hm2 hst).psi z (vt χ st m y' (jp χ s T) j) = (flS T κ w j).re ∧ (MP hM χ hm2 hst).im S' z (vt χ st m y' (jp χ s T) j) = (flS T κ w j).im := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨y, f, S, by rw [Finset.coe_empty]; exact hA, fun e _ => rfl, fun z D w h1 h2 h3 _ => ⟨h1, fun j => ?_⟩⟩
    have : flS ∅ κ w j = w j := by simp [flS]
    rw [this, Finset.coe_empty]; exact ⟨h2 j, h3 j⟩
  | @insert i T hiT ih =>
    intro hT
    have hi : i ∈ Zs χ s := hT (Finset.mem_insert_self _ _)
    have hT' : T ⊆ Zs χ s := fun k hk => hT (Finset.mem_insert_of_mem hk)
    have hp := (zs_mem χ).1 hi
    have hiT' : i ∉ (T : Set B) := fun h => hiT (Finset.mem_coe.1 h)
    obtain ⟨y', f', S', a1, a2, a3⟩ := ih hT'
    obtain ⟨c₀, hW⟩ := wall_jt hM χ hm2 hst (st := st) (m := m) hp hiT'
    have hnum := wall_num hM χ hm2 hst hp hiT' hκ hW
    obtain ⟨y'', f'', S'', b1, b2, b3⟩ := flip1 hM χ hm2 hst a1 hW
    have v1 : vt χ st m y' (jp χ s T) i = cl χ st m (s, i) (y' (s, i)) := by unfold vt; rw [jp_lo χ hp hiT']
    have v2 : vt χ st m y'' (jp χ s (insert i (T : Set B))) i = cl χ st m (s + 2, i) (y'' (s + 2, i)) := by unfold vt; rw [jp_hi χ hp (Set.mem_insert _ _)]
    have v3 : ∀ j, j ≠ i → vt χ st m y'' (jp χ s (insert i (T : Set B))) j = vt χ st m y' (jp χ s T) j := fun j hj => by
      unfold vt; rw [jp_ne χ hj, b2 _ (hnum j hj).1]
    refine ⟨y'', f'', S'', by rw [Finset.coe_insert]; exact b1, fun e he => ?_, fun z D w h1 h2 h3 h4 => ?_⟩
    · have hei : e ≠ i := fun h => pl_dis χ (h ▸ hp) he
      have := (hnum e hei).1
      rw [jp_mi χ he] at this
      rw [b2 _ this, a2 e he]
    · obtain ⟨c1, c2⟩ := a3 z D w h1 h2 h3 h4
      obtain ⟨d1, d2, d3⟩ := flS_ins χ hκ hT' hi hiT w
      have e1 := c2 i
      rw [v1, d1] at e1
      obtain ⟨g1, g2, g3, g4⟩ := b3 z D c1 (by rw [e1.1]; exact (h4 i hi).1) (by rw [e1.2]; exact (h4 i hi).2)
      refine ⟨g1, fun j => ?_⟩
      rw [Finset.coe_insert]
      by_cases hj : j = i
      · subst hj
        rw [v2, d2, g2, g3, e1.2]
        exact ⟨by rw [Complex.neg_re, (h4 j hi).1, neg_zero], by rw [Complex.neg_im]⟩
      · rw [v3 j hj, d3 j hj, (c2 j).1]
        refine ⟨by rw [Complex.add_re, Complex.re_ofReal_mul, (h4 i hi).1, mul_zero, add_zero], ?_⟩
        have := g4 _ (hnum j hj).1
        rw [(hnum j hj).2, e1.2] at this
        refine this.trans ?_
        rw [Complex.add_im, Complex.im_ofReal_mul]
        exact congrArg (· + _) (c2 j).2

theorem jp_zs (s : ℤ) : jp χ s (Zs χ s : Set B) = jp χ s Set.univ := funext fun i => by
  rcases pl_or χ s i with h | h
  · rw [jp_hi χ h (Finset.mem_coe.2 ((zs_mem χ).2 h)), jp_hi χ h (Set.mem_univ _)]
  · rw [jp_mi χ h, jp_mi χ h]

theorem jt_zs (s : ℤ) : Joint χ st m s (Zs χ s : Set B) = Joint χ st m (s + 1) ∅ := by
  rw [← ODDEND.joint_next]
  ext e; rw [mem_jt, mem_jt, jp_zs]

include hM hm2 hst in
/-- **THE NEXT BELT.** For each facet over `J_s` there is a facet over `J_(s+1)` with the same vectors at the places of the time `s + 1`, such that each point of the first facet with the coordinates `w`, `Re w_k = 0` and `Im w_k < 0` at the places `(s, k)`, is in the second facet with the coordinates `flS w`. -/
theorem belt_next {s : ℤ} {κ : B → B → ℝ} (hκ : BC χ s κ) {y : ℤ × B → V} {f : ℤ → W} {S : Finset Cl} (hA : Fct χ st m (Joint χ st m s ∅) y f (S : Set Cl)) :
    ∃ (y' : ℤ × B → V) (f' : ℤ → W) (S' : Finset Cl), Fct χ st m (Joint χ st m (s + 1) ∅) y' f' (S' : Set Cl) ∧ Enu χ st m (Joint χ st m (s + 1) ∅) (jp χ s Set.univ) ∧ (∀ e, IsPl χ (s + 1, e) → y' (s + 1, e) = y (s + 1, e)) ∧
      ∀ (e : VC cs) (w : B → ℂ), FlatCo cs χ st m (Joint χ st m s ∅) y (S : Set Cl) (jp χ s ∅) e w → (∀ k ∈ Zs χ s, (w k).re = 0 ∧ (w k).im < 0) →
        FlatCo cs χ st m (Joint χ st m (s + 1) ∅) y' (S' : Set Cl) (jp χ s Set.univ) e (flS (Zs χ s) κ w) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨y', f', S', a1, a2, a3⟩ := flips_T hM χ hm2 hst hκ hA (Zs χ s) (Finset.Subset.refl _)
  rw [jt_zs] at a1
  rw [jp_zs] at a3
  have hx := jp_enu hM χ hm hst (m := m) s Set.univ
  rw [ODDEND.joint_next] at hx
  refine ⟨y', f', S', a1, hx, a2, fun e w h h4 => ?_⟩
  have hF : S ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA)
  obtain ⟨-, D, b1, b2, b3⟩ := pA_of hM χ hm2 hst hF hA (jp_enu hM χ hm hst (m := m) s ∅) h
  obtain ⟨c1, c2⟩ := a3 _ D w b1 b2 b3 h4
  have := at_flat hM χ hm2 hst a1 hx c1 (fun i => (c2 i).1) fun i => (c2 i).2
  rwa [LinearEquiv.apply_symm_apply] at this

end Fan2

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem frame_an)

open RAYM (Flm)

section Germ

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the germ of the chart in the flat coordinates of one facet -/
theorem loc (hM : F16.IsIrreducible M) (hR : IsRealFormm cs χ m R) {st : B → B} {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x : B → ℤ × B}
    {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {e₀ : VC cs} (he : e₀ ∈ Θ.source) (h : Θ e₀ ∈ Reg cs) {w₀ : B → ℂ} (hw : FlatCo cs χ st m C y A x e₀ w₀) {g : (B → ℂ) → B → ℂ}
    (g1 : IsFramem cs χ m g ⟨Θ e₀, h⟩) (g2 : ∀ i, (fun z => g z i) ∈ R ⟨Θ e₀, h⟩) (g3 : ∀ᶠ e' in 𝓝 e₀, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e'))) :
    w₀ = g (vc cs (Θ e₀)) ∧ ∃ Γ, Flm cs χ m R Γ w₀ ∧ (∀ᶠ e' in 𝓝 (⟨Θ e₀, h⟩ : Reg cs), Γ (g (vc cs e'.1)) = oc cs e') ∧ ∀ᶠ e in 𝓝 e₀, ∀ w, FlatCo cs χ st m C y A x e w → ∀ h', Γ w = oc cs ⟨Θ e, h'⟩ := by
  have h0 := g3.self_of_nhds _ hw
  obtain ⟨Γ, b1, b2⟩ := RAYM.germ_ex hM hR g1 g2
  have b3 := (ORTHM.near_right b2 b1.cont).2
  refine ⟨h0, Γ, by rw [h0]; exact b1, b3, ?_⟩
  rw [nhds_subtype_eq_comap] at b3
  obtain ⟨U, hU, hUs⟩ := Filter.eventually_iff_exists_mem.1 b3
  obtain ⟨U', hU', hs⟩ := Filter.mem_comap.1 hU
  filter_upwards [g3, (Θ.continuousAt he).eventually hU'] with e k1 k2 w k3 h'
  rw [k1 w k3]
  exact hUs ⟨Θ e, h'⟩ (hs k2)

/-- **THE MATRIX BETWEEN TWO FRAMES.** Two frames of `R` at one point are related by a real matrix; so it is enough to know the relation at the points with the coordinates `w₀ + i δ`, `δ` real and small. -/
theorem mat (hR : IsRealFormm cs χ m R) {e₁ : Reg cs} {g g' : (B → ℂ) → B → ℂ} (g1 : IsFramem cs χ m g e₁) (g2 : ∀ i, (fun z => g z i) ∈ R e₁) (g1' : IsFramem cs χ m g' e₁) (g2' : ∀ i, (fun z => g' z i) ∈ R e₁)
    (T : Matrix B B ℝ) (w₀ : B → ℂ) (h : ∀ U ∈ 𝓝 (vc cs e₁.1), ∀ᶠ δ : B → ℝ in 𝓝 0, ∃ z ∈ U, g z = (fun i => w₀ i + Complex.I * (δ i : ℂ)) ∧ g' z = (T.map ((↑) : ℝ → ℂ)).mulVec fun i => w₀ i + Complex.I * (δ i : ℂ)) :
    ∀ᶠ z in 𝓝 (vc cs e₁.1), g' z = (T.map ((↑) : ℝ → ℂ)).mulVec (g z) := by
  obtain ⟨q, hq⟩ := GLUEM.rf_near hR e₁
  obtain ⟨q1, q2⟩ := hq.self_of_nhds
  obtain ⟨K, hK⟩ := CLMAXI.real_mat (q := q) fun i => (q2 _).1 (g2 i)
  obtain ⟨K', hK'⟩ := CLMAXI.real_mat (q := q) fun i => (q2 _).1 (g2' i)
  have hK : ∀ᶠ z in 𝓝 (vc cs e₁.1), g z = (K.map ((↑) : ℝ → ℂ)).mulVec (q z) := hK
  have hK' : ∀ᶠ z in 𝓝 (vc cs e₁.1), g' z = (K'.map ((↑) : ℝ → ℂ)).mulVec (q z) := hK'
  have hu := GLUEM.frame_unit g1 q1 hK
  have hdet := (Matrix.isUnit_iff_isUnit_det K).1 hu
  have hN : ∀ᶠ z in 𝓝 (vc cs e₁.1), g' z = ((K' * K⁻¹).map ((↑) : ℝ → ℂ)).mulVec (g z) := by
    filter_upwards [hK, hK'] with z a b
    have e1 : (K' * K⁻¹ * K).map ((↑) : ℝ → ℂ) = (K' * K⁻¹).map ((↑) : ℝ → ℂ) * K.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)
    rw [a, b, Matrix.mulVec_mulVec, ← e1, Matrix.mul_assoc, Matrix.nonsing_inv_mul K hdet, Matrix.mul_one]
  set N := K' * K⁻¹ with hNd
  have key : N = T := by
    have h1 : ∀ᶠ δ : B → ℝ in 𝓝 0, (N.map ((↑) : ℝ → ℂ)).mulVec (fun i => w₀ i + Complex.I * (δ i : ℂ)) = (T.map ((↑) : ℝ → ℂ)).mulVec fun i => w₀ i + Complex.I * (δ i : ℂ) :=
      (h _ hN).mono fun δ ⟨z, a, b, c⟩ => by
        have a : g' z = (N.map ((↑) : ℝ → ℂ)).mulVec (g z) := a
        rw [← c, a, b]
    have h2 := h1.self_of_nhds
    have h3 : ∀ᶠ δ : B → ℝ in 𝓝 0, N.mulVec δ = T.mulVec δ := h1.mono fun δ hδ => by
      have e1 : ∀ K : Matrix B B ℝ, (K.map ((↑) : ℝ → ℂ)).mulVec (fun i => w₀ i + Complex.I * (δ i : ℂ)) = (K.map ((↑) : ℝ → ℂ)).mulVec (fun i => w₀ i + Complex.I * (((0 : B → ℝ) i : ℝ) : ℂ)) + Complex.I • fun i => ((K.mulVec δ i : ℝ) : ℂ) := fun K => by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e1 N, e1 T, h2] at hδ
      have h4 := smul_right_injective _ Complex.I_ne_zero (add_left_cancel hδ)
      funext i
      exact_mod_cast congrFun h4 i
    have h5 : ∀ v : B → ℝ, N.mulVec v = T.mulVec v := fun v => by
      have c1 : Continuous fun t : ℝ => t • v := by fun_prop
      have c2 := c1.tendsto 0
      rw [zero_smul] at c2
      obtain ⟨t, ht, ht0⟩ := (((c2.eventually h3).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul] at ht
      exact smul_right_injective _ (ne_of_gt (show (0 : ℝ) < t from ht0)) ht
    exact Matrix.mulVec_injective (funext h5)
  rw [← key]; exact hN

/-- the coordinates of a frame are an open map near the point -/
theorem open_at {e₁ : Reg cs} {g : (B → ℂ) → B → ℂ} (g1 : IsFramem cs χ m g e₁) {p : (B → ℂ) → Prop} (h : ∀ᶠ e' in 𝓝 e₁, p (g (vc cs e'.1))) : ∀ᶠ w in 𝓝 (g (vc cs e₁.1)), p w := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs e₁.1), p (g z) := CLMAXI.ev_iff.1 h
  obtain ⟨H, k1, k2⟩ := ORTHM.frame_inv g1
  rw [← k2, ← H.map_nhds_eq k1, eventually_map]
  exact h1.mono fun z hz => by rw [k2]; exact hz

end Germ

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS CLCHART CLHALF CLFOLDOPP

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem frame_an)

open RAYM (Flm)

open RAY (FlatSys ActSys)

open PERC (Joint jp jp_snd jp_iff)

open TUBE (Lab RotM)

open ODDEND (BC Fl0 fl0_mem flS jp_enu jp_time pl_dis LinSys Fit hat roA RP roA_q flS_up ex ex_x ex_lab re_all tube_all joint_next)

open ODDPLAN (IsBelts)

section Belts

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}

open Classical in
include hM hm hst in
/-- the two belt tubes of the times `s`, `s + 1` in the lists of the joint, and their fit -/
theorem belts_fit (H : IsBelts cs χ st m R Hb) {s : ℤ} {κ : B → B → ℝ} (hκ : BC χ s κ) :
    ∃ (Q : ℝ → Orb cs → Orb cs) (f₁ f₀ : (B → ℂ) → Orb cs), ActSys (Flm cs χ m R) roA Q ∧ (∀ w ∈ RP B, Flm cs χ m R f₁ w) ∧ (∀ w ∈ RP B, Flm cs χ m R f₀ w) ∧
      (∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = f₁ fun i => p (jp χ s ∅ i)) ∧
      (∀ p, Lab χ st m (Joint χ st m (s + 1) ∅) p → (∀ a ∈ Joint χ st m (s + 1) ∅, 0 < (p a).re) → Hb (Joint χ st m (s + 1) ∅) p = f₀ fun i => p (jp χ s Set.univ i)) ∧ Fit Q 1 (Zs χ s) κ f₁ f₀ := by
  have hR := H.real
  obtain ⟨ω, p, c, x, hω, hp, -, hS, -⟩ := H.anch
  have hu : ∀ j, ODDPLAN.uS χ m j ≠ 0 := fun j => by unfold ODDPLAN.uS; split_ifs; exacts [pow_ne_zero _ Complex.I_ne_zero, one_ne_zero]
  obtain ⟨X, Φ, -, -, hΦ, hmv⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m hm ω hω p hp _ hu R hR hS
  obtain ⟨Q, hQ, hrot⟩ := ODDEND.act_rot hR hΦ hmv
  have cl := PERC.joint_cl hM χ hm hst (m := m)
  have hx := jp_enu hM χ hm hst (m := m)
  obtain ⟨f₁, a1, a2⟩ := H.tube s
  obtain ⟨g₀, b1, b2⟩ := H.tube (s + 1)
  have hxu : Enu χ st m (Joint χ st m (s + 1) ∅) (jp χ s Set.univ) := by rw [← joint_next]; exact hx s Set.univ
  obtain ⟨f₀, c1, c2⟩ := tube_all hM χ hst (ODDEND.lin_sys hR) (cl (s + 1) ∅).1 (hx (s + 1) ∅) b1 b2 (jp χ s Set.univ) hxu
  refine ⟨Q, f₁, f₀, hQ, a1, c1, a2, c2, fun w hw => ?_⟩
  have p1 := ex_lab hM χ hst (cl s ∅).1 (hx s ∅) w
  have p2 := ex_lab hM χ hst (cl (s + 1) ∅).1 hxu (flS (Zs χ s) κ w)
  have q1 := ex_x hM χ hst (hx s ∅) w
  have q2 := ex_x hM χ hst hxu (flS (Zs χ s) κ w)
  have w0 : ∀ i, IsPl χ (s, i) → jp χ s ∅ i = (s, i) ∧ jp χ s Set.univ i = (s + 2, i) ∧ i ∈ Zs χ s := fun i hi =>
    ⟨jp_lo χ hi fun h => h, jp_hi χ hi (Set.mem_univ _), (zs_mem χ).2 hi⟩
  have w1 : ∀ i, IsPl χ (s + 1, i) → jp χ s ∅ i = (s + 1, i) ∧ jp χ s Set.univ i = (s + 1, i) ∧ i ∉ Zs χ s := fun i hi =>
    ⟨jp_mi χ hi, jp_mi χ hi, fun h => pl_dis χ ((zs_mem χ).1 h) hi⟩
  set P := ex χ st m (jp χ s ∅) w with hP
  set P' := ex χ st m (jp χ s Set.univ) (flS (Zs χ s) κ w) with hP'
  have a1' : ∀ i, P (jp χ s ∅ i) = w i := fun i => congrFun q1 i
  have a2' : ∀ i, P' (jp χ s Set.univ i) = flS (Zs χ s) κ w i := fun i => congrFun q2 i
  have hsum : ∀ e, ∑ k, (if IsPl χ (s, k) then (κ e k : ℂ) * P (s, k) else 0) = ∑ k ∈ Zs χ s, (κ e k : ℂ) * w k := fun e => by
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (fun k => IsPl χ (s, k)) = Zs χ s := by ext k; rw [zs_mem]; simp
    rw [this]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← (w0 k ((zs_mem χ).1 hk)).1, a1']
  have hup := flS_up hw.2
  have hre : ∀ a ∈ Joint χ st m s ∅, 0 < (P a).re := (re_all hM χ hst (cl s ∅).1 (hx s ∅) p1).2 (by rw [q1]; exact hw.1)
  have e1 : Hb (Joint χ st m s ∅) P = Q (Real.pi / 2) (Hb (Joint χ st m (s + 1) ∅) fun a => -Complex.I * P' a) := (hrot _ _).1 (H.fit s κ hκ P P' p1 p2 (fun k hk => by
      have h5 := w0 k hk
      rw [← h5.2.1, a2', ← h5.1, a1']; simp [flS, h5.2.2]) (fun e he => by
      have h5 := w1 e he
      rw [hsum]
      have h6 : P' (s + 1, e) = flS (Zs χ s) κ w e := by rw [← a2' e, h5.2.1]
      have h7 : P (s + 1, e) = w e := by rw [← a1' e, h5.1]
      rw [h6, h7]; simp [flS, h5.2.2]) hre (fun k hk => by
      have h5 := w0 k hk
      rw [← h5.1, a1']; have := hw.2.1 k h5.2.2; simpa [RAY.ip] using this) fun e he => by
      have h5 := w1 e he
      have := hup e
      rw [← h5.2.1, a2']; simpa using this)
  rw [a2 P p1 hre, q1] at e1
  have h6 : Lab χ st m (Joint χ st m (s + 1) ∅) (fun a => -Complex.I * P' a) := fun a ha => by
    show _ * _ = _ * _; rw [p2 a ha]
  have h7 : (fun i => -Complex.I * P' (jp χ s Set.univ i)) ∈ RP B := fun i => by
    have := hup i; show 0 < (-Complex.I * P' (jp χ s Set.univ i)).re; rw [a2']; simpa using this
  rw [c2 _ h6 ((re_all hM χ hst (cl (s + 1) ∅).1 hxu h6).2 h7)] at e1
  rw [e1]; unfold hat
  rw [roA_q (Or.inl rfl), one_mul]
  congr 2
  funext i; rw [a2']; simp

end Belts

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open RAYM (Flm)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA)

open RAY (ActSys ip)

open COVERM (reg_off sm_TV)

open STARM (Th Th_of ek flm_of)

open ODDPLAN (vray)

/-- the clauses `src`, `inv`, `reg`, `flat` of a vertex chart, word for word -/
structure PreChart {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (v : ℤ × B) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) : Prop where
  src : vray cs χ st m v ∈ Θ.source
  inv : ∀ g : W, g • vray cs χ st m v = vray cs χ st m v → ∀ e ∈ Θ.source, g • e ∈ Θ.source ∧ Θ (g • e) = g • Θ e
  reg : ∀ e ∈ Θ.source, (Θ e ∈ Reg cs ↔ e ∈ Reg cs)
  flat : ∀ e ∈ Θ.source, ∀ h : Θ e ∈ Reg cs, ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x e w) →
    ∃ g, IsFramem cs χ m g ⟨Θ e, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e'))

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

/-- **near each point of a closed star there is a regular point with the same real parts** -/
theorem reg_near {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x)
    {w₀ : B → ℂ} (hw : ∀ i, 0 ≤ (w₀ i).re) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 w₀) : ∃ w ∈ U, (∀ i, (w i).re = (w₀ i).re) ∧ toVC cs (pA hM χ hm2 hst hF y x w) ∈ Reg cs := by
  set P := MP hM χ hm2 hst with hP
  obtain ⟨D, h1, h2, h3⟩ := pA_at hM χ hm2 hst hF hA hx hw
  set z := pA hM χ hm2 hst hF y x w₀ with hz
  obtain ⟨-, -, -, q1, q2, -, -, -⟩ := P.cov z
  set c : B → ℝ := fun i => ∑ b ∈ D, P.g A (vt χ st m y x i) b with hc
  have ht : Tendsto (fun ε : ℝ => fun i => w₀ i + ((ε * c i : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 w₀) := by
    have : Continuous fun ε : ℝ => fun i => w₀ i + ((ε * c i : ℝ) : ℂ) * Complex.I := by fun_prop
    have h := this.tendsto 0
    simp only [zero_mul, Complex.ofReal_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hp⟩ := ((ht.eventually hU).and self_mem_nhdsWithin).exists
  have hp : 0 < ε := hp
  set q : Cl → ℝ := fun b => P.phi z b + if b ∈ D then ε else 0 with hq
  have hq0 : ∀ b, 0 ≤ q b := fun b => add_nonneg (q2 b) (by split_ifs <;> linarith)
  have hq1 : ∀ b, b ∉ D → q b = 0 := fun b hb => by show P.phi z b + ite _ _ _ = 0; rw [h1.2.2 b hb, ite_eq_right hb, add_zero]
  obtain ⟨u1, u2⟩ := P.uni h1.1 (P.psi z) q q1 hq0 h1.2.1 hq1 _ rfl
  set z' := ∑ a ∈ A, P.psi z a • P.r1 a + ∑ b ∈ D, q b • P.r2 b with hz'
  have hat : P.At z' A D := ⟨h1.1, fun i hi => by rw [u1]; exact h1.2.1 i hi, fun i hi => by rw [u2]; exact hq1 i hi⟩
  have him : ∀ i, P.im A z' (vt χ st m y x i) = (w₀ i).im + ε * c i := fun i => by
    rw [PM.im_eq hat, u2, ← h3 i, PM.im_eq h1, hc]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    show _ * (P.phi z b + ite _ _ _) = _
    rw [ite_eq_left hb]; ring
  have hfl := at_flat hM χ hm2 hst hA hx hat (w := fun i => w₀ i + ((ε * c i : ℝ) : ℂ) * Complex.I) (fun i => by rw [u1, h2 i]; simp) fun i => by rw [him i]; simp
  refine ⟨_, hε, fun i => by simp, ?_⟩
  rw [(pA_of hM χ hm2 hst hF hA hx hfl).1, reg_off hM χ hm2 hst]
  refine off_dfull (offA_MP hM χ hm2 hst) hat fun b hb => ?_
  rw [u2]; show 0 < P.phi z b + ite _ _ _
  rw [ite_eq_left hb]; linarith [q2 b]

/-- the points of the wall that go to the vertex -/
noncomputable def wp (Z : Finset B) (k : B) (t : ℝ) : B → ℂ := fun i => if i ∈ Z then ((-(t ^ 2) : ℝ) : ℂ) * Complex.I else (if i = k then 1 else (t : ℂ)) + (t : ℂ) * Complex.I

theorem wp_Z {Z : Finset B} {k : B} {t : ℝ} {i : B} (h : i ∈ Z) : wp Z k t i = ((-(t ^ 2) : ℝ) : ℂ) * Complex.I := by unfold wp; rw [ite_eq_left h]

theorem wp_O {Z : Finset B} {k : B} {t : ℝ} {i : B} (h : i ∉ Z) : wp Z k t i = (((if i = k then 1 else t : ℝ)) : ℂ) + (t : ℂ) * Complex.I := by unfold wp; rw [ite_eq_right h]; split_ifs <;> simp

theorem cre (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

theorem cim (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

theorem cre' (b : ℝ) : ((b : ℂ) * Complex.I).re = 0 := by simp

theorem cim' (b : ℝ) : ((b : ℂ) * Complex.I).im = b := by simp

theorem wp_ev (Z : Finset B) {k : B} (hk : k ∉ Z) (κ : B → B → ℝ) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 (ek k)) :
    ∃ w ∈ U, (∀ i ∈ Z, (w i).re = 0) ∧ (∀ i, i ∉ Z → 0 < (w i).re) ∧ ip w ∈ KS 1 Z κ := by
  have h1 : Tendsto (wp Z k) (𝓝[>] 0) (𝓝 (ek k)) := by
    have hc : Continuous (wp Z k) := by
      refine continuous_pi fun i => ?_
      by_cases h : i ∈ Z
      · simp only [wp_Z h]; fun_prop
      · by_cases h' : i = k
        · simp only [wp_O h, ite_eq_left h']; fun_prop
        · simp only [wp_O h, ite_eq_right h']; fun_prop
    have h0 : wp Z k 0 = ek k := by
      funext i
      by_cases h : i ∈ Z
      · have : i ≠ k := fun e => hk (e ▸ h)
        rw [wp_Z h]; simp [ek, this]
      · rw [wp_O h]; by_cases h' : i = k <;> simp [ek, h']
    have := hc.tendsto 0; rw [h0] at this; exact this.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, 0 < 1 + ∑ k ∈ Z, κ e k * -t := nhdsWithin_le_nhds (eventually_all.2 fun e =>
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => 1 + ∑ k ∈ Z, κ e k * -t)).mem_nhds (by simp))
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (((h1.eventually hU).and h2).and self_mem_nhdsWithin).exists
  have t3 : 0 < t := t3
  refine ⟨_, t1, fun i hi => by rw [wp_Z hi, cre'], fun i hi => ?_, fun i hi => ?_, fun e he => ?_⟩
  · rw [wp_O hi, cre]; split_ifs; exacts [one_pos, t3]
  · show 1 * (wp Z k t i).im < 0
    rw [wp_Z hi, cim']; have := pow_pos t3 2; linarith
  · show 0 < 1 * ((wp Z k t e).im + ∑ k' ∈ Z, κ e k' * (wp Z k t k').im)
    have e2 : ∑ k' ∈ Z, κ e k' * (wp Z k t k').im = t * ∑ k' ∈ Z, κ e k' * -t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' hk' => ?_
      rw [wp_Z hk', cim']; ring
    rw [wp_O he, cim, e2]; have := mul_pos t3 (t2 e); linarith

end Two

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open RAYM (Flm)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA)

open RAY (ActSys ip)

open COVERM (reg_off sm_TV)

open STARM (Th Th_of ek flm_of)

open ODDPLAN (vray)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

theorem tpA_cont {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → V) (x : B → ℤ × B) : Continuous fun w => toVC cs (pA hM χ hm2 hst hF y x w) :=
  Continuous.comp (g := toVC cs) (f := pA hM χ hm2 hst hF y x) (COVERM.TV cs).continuous (pA_cont hM χ hm2 hst hF y x)

/-- near a point with a regular image `Th` is the orbit of the image -/
theorem th_ev {J : (B → ℂ) → V × V} (hJ : Continuous fun w => toVC cs (J w)) {w₀ : B → ℂ} (h1 : toVC cs (J w₀) ∈ Θ.source) (h2 : Θ (toVC cs (J w₀)) ∈ Reg cs) :
    ∀ᶠ w in 𝓝 w₀, ∃ h : Θ (toVC cs (J w)) ∈ Reg cs, Th Θ u₀ (J w) = oc cs ⟨_, h⟩ := by
  have c1 := hJ.continuousAt.eventually (Θ.open_source.mem_nhds h1)
  have c2 : ContinuousAt (fun w => Θ (toVC cs (J w))) w₀ := ContinuousAt.comp (g := Θ) (f := fun w => toVC cs (J w)) (Θ.continuousAt h1) hJ.continuousAt
  filter_upwards [c1, c2.eventually ((isOpen_reg cs).mem_nhds h2)] with w a b
  exact ⟨b, Th_of a b⟩

theorem two_loc (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {C₁ C₀ : Set (ℤ × B)} {y₁ y₀ : ℤ × B → V} {f₁ f₀ : ℤ → W} {x₁ x₀ : B → ℤ × B} {A₁ A₀ : Finset Cl}
    (hF₁ : A₁ ∈ (MP hM χ hm2 hst).F) (hA₁ : Fct χ st m C₁ y₁ f₁ (A₁ : Set Cl)) (hx₁ : Enu χ st m C₁ x₁) (hF₀ : A₀ ∈ (MP hM χ hm2 hst).F) (hA₀ : Fct χ st m C₀ y₀ f₀ (A₀ : Set Cl)) (hx₀ : Enu χ st m C₀ x₀)
    {Z : Finset B} {κ : B → B → ℝ} (hlk : ∀ (e : VC cs) (w : B → ℂ), FlatCo cs χ st m C₁ y₁ (A₁ : Set Cl) x₁ e w → (∀ k ∈ Z, (w k).re = 0 ∧ (w k).im < 0) → FlatCo cs χ st m C₀ y₀ (A₀ : Set Cl) x₀ e (flS Z κ w))
    {w₀ : B → ℂ} (a1 : ∀ k ∈ Z, (w₀ k).re = 0) (a2 : ∀ e, e ∉ Z → 0 < (w₀ e).re) (a3 : ip w₀ ∈ KS 1 Z κ)
    (s1 : toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) ∈ Θ.source) (r1 : toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) ∈ Reg cs) :
    ∃ Γ, Flm cs χ m R Γ w₀ ∧ (∀ᶠ w in 𝓝 w₀, w ∈ RP B → Th Θ u₀ (pA hM χ hm2 hst hF₁ y₁ x₁ w) = Γ w) ∧
      ∀ᶠ w in 𝓝 w₀, flS Z κ w ∈ RP B → Th Θ u₀ (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w)) = Γ w := by
  have hi : ∀ k ∈ Z, (w₀ k).im < 0 := fun k hk => by have := a3.1 k hk; rw [one_mul] at this; exact this
  have hre : ∀ i, 0 ≤ (w₀ i).re := fun i => by
    by_cases h : i ∈ Z
    · rw [a1 i h]
    · exact (a2 i h).le
  have p1 := tpA_cont hM χ hm2 hst hF₁ y₁ x₁
  have p0 := tpA_cont hM χ hm2 hst hF₀ y₀ x₀
  set e₀ := toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) with he₀
  have h : Θ e₀ ∈ Reg cs := (hV.reg _ s1).2 r1
  have F1 : FlatCo cs χ st m C₁ y₁ (A₁ : Set Cl) x₁ e₀ w₀ := pA_flat hM χ hm2 hst hF₁ hA₁ hx₁ hre
  have F0 := hlk _ _ F1 fun k hk => ⟨a1 k hk, hi k hk⟩
  have e0 : toVC cs (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w₀)) = e₀ := (pA_of hM χ hm2 hst hF₀ hA₀ hx₀ F0).1
  obtain ⟨g, g1, g2, g3⟩ := hV.flat _ s1 h _ _ _ _ _ hA₁ hx₁ ⟨_, F1⟩
  obtain ⟨g', g1', g2', g3'⟩ := hV.flat _ s1 h _ _ _ _ _ hA₀ hx₀ ⟨_, F0⟩
  obtain ⟨l1, Γ, l2, l3, l4⟩ := loc hM hR s1 h F1 g1 g2 g3
  obtain ⟨l1', Γ', l2', l3', l4'⟩ := loc hM hR s1 h F0 g1' g2' g3'
  have cS : Continuous (flS Z κ) := flS_cont Z κ
  have hmat := mat hR g1 g2 g1' g2' (flM Z κ) w₀ fun U hU => by
    have t1 : Tendsto (fun δ : B → ℝ => fun i => w₀ i + Complex.I * (δ i : ℂ)) (𝓝 0) (𝓝 w₀) := by
      have : Continuous fun δ : B → ℝ => fun i => w₀ i + Complex.I * (δ i : ℂ) := by fun_prop
      have h := this.tendsto 0
      simpa using h
    have c0 : ContinuousAt (fun w => vc cs (Θ (toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w)))) w₀ := by
      have c2 : ContinuousAt (fun w => Θ (toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w))) w₀ := ContinuousAt.comp (g := Θ) (f := fun w => toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w)) (Θ.continuousAt s1) p1.continuousAt
      exact ContinuousAt.comp (g := vc cs) (f := fun w => Θ (toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w))) STARM.vcC.continuousAt c2
    have im : ∀ᶠ w : B → ℂ in 𝓝 w₀, ∀ k, k ∈ Z → (w k).im < 0 := eventually_all.2 fun k => by
      by_cases hk : k ∈ Z
      · have hn : {w : B → ℂ | (w k).im < 0} ∈ 𝓝 w₀ := (isOpen_lt (by fun_prop : Continuous fun w : B → ℂ => (w k).im) continuous_const).mem_nhds (hi k hk)
        filter_upwards [hn] with w a _ using a
      · exact Eventually.of_forall fun w a => absurd a hk
    filter_upwards [t1.eventually (c0.eventually hU), t1.eventually (p1.continuousAt.eventually g3), t1.eventually (p1.continuousAt.eventually g3'), t1.eventually im] with δ b1 b2 b3 b4
    set w : B → ℂ := fun i => w₀ i + Complex.I * (δ i : ℂ) with hw
    have wr : ∀ i, (w i).re = (w₀ i).re := fun i => by simp [hw]
    have G1 := pA_flat hM χ hm2 hst hF₁ hA₁ hx₁ (w := w) fun i => by rw [wr]; exact hre i
    have G0 := hlk _ _ G1 fun k hk => ⟨by rw [wr]; exact a1 k hk, b4 k hk⟩
    refine ⟨_, b1, (b2 _ G1).symm, (b3 _ G0).symm.trans ?_⟩
    rw [← flM_ap]; rfl
  have hΓ : ∀ᶠ w in 𝓝 w₀, Γ' (flS Z κ w) = Γ w := by
    have k1 : ∀ᶠ e' in 𝓝 (⟨Θ e₀, h⟩ : Reg cs), g' (vc cs e'.1) = flS Z κ (g (vc cs e'.1)) := by
      refine (CLMAXI.ev_iff (p := fun z => g' z = flS Z κ (g z))).2 (hmat.mono fun z hz => hz.trans ?_)
      rw [← flM_ap]; rfl
    have k2 := open_at (p := fun w => Γ' (flS Z κ w) = Γ w) g1 (by
      filter_upwards [k1, l3, l3'] with e' c1 c2 c3
      rw [← c1, c2, c3])
    rwa [← l1] at k2
  refine ⟨Γ, l2, ?_, ?_⟩
  · filter_upwards [p1.continuousAt.eventually l4, th_ev (u₀ := u₀) p1 s1 h] with w c1 ⟨c2, c3⟩ hw
    rw [c3]
    exact (c1 w (pA_flat hM χ hm2 hst hF₁ hA₁ hx₁ fun i => (hw i).le) c2).symm
  · have q0 : ContinuousAt (fun w => toVC cs (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w))) w₀ := (p0.comp cS).continuousAt
    have q1 : Tendsto (fun w => toVC cs (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w))) (𝓝 w₀) (𝓝 e₀) := by have := q0.tendsto; rwa [e0] at this
    filter_upwards [q1.eventually l4', th_ev (u₀ := u₀) (J := fun w => pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w)) (p0.comp cS) (by rw [e0]; exact s1) (by rw [e0]; exact h), hΓ] with w c1 ⟨c2, c3⟩ c4 hw
    rw [c3, ← c4]
    exact (c1 _ (pA_flat hM χ hm2 hst hF₀ hA₀ hx₀ fun i => (hw i).le) c2).symm

end Two

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open RAYM (Flm)

open TUBE (Lab)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA)

open RAY (ActSys ip)

open COVERM (reg_off sm_TV)

open STARM (Th Th_of ek flm_of FA FA_ind SU SU_re SU_uniq SU_tr Lst Lst_W RelA rad_abs ek_pt)

open ODDPLAN (vray)

section Star

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
/-- one radius for the source (the proof of `STARM.radA`) -/
theorem rad (hV : PreChart cs χ st m R v Θ) : ∃ r > 0, ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨r, r0, hr⟩ := rad_abs (P := PP) c1 c2 (U := toVC cs ⁻¹' Θ.source) (Θ.open_source.preimage (COVERM.TV cs).continuous) (z₀ := STARM.zv χ st m v) hV.src (T := id) continuous_id
    (fun A a k => ∃ D x, FA χ st m v D x A a ∧ SL χ st m (x k) v) fun A a k ⟨D, x, h1, h2⟩ => ⟨h1.memF hM χ hm2 hst, h1.lst hM χ hst, ek_pt hM χ hm2 hst h1 h2⟩
  exact ⟨r, r0, fun D x A a k h1 h2 z w h3 h4 => hr A a k ⟨D, x, h1, h2⟩ z w h3 h4⟩

include hM hst hm2 in
/-- near the vertex the coordinates are near the vertex, for all facets at once -/
theorem near {r : ℝ} (hr : 0 < r) : ∀ᶠ z in 𝓝 (STARM.zv χ st m v), ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ w, SU PP A a z w → ‖w - ek k‖ < r := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  set z₀ := STARM.zv χ st m v with hz₀
  have ci : ∀ (A : Finset Cl) (u : Cl), Continuous fun z => (PP).im A z u := fun A u => by
    unfold PM.im; exact continuous_finsetSum _ fun b _ => continuous_const.mul (c2 b)
  have h1 : ∀ᶠ z in 𝓝 z₀, ∀ A ∈ (PP).F, ∀ u ∈ (PP).V, |(PP).psi z u - (PP).psi z₀ u| + |(PP).im A z u - (PP).im A z₀ u| < r := by
    refine (Finset.eventually_all _).2 fun A _ => (Finset.eventually_all _).2 fun u _ => ?_
    have hc : Continuous fun z => |(PP).psi z u - (PP).psi z₀ u| + |(PP).im A z u - (PP).im A z₀ u| := (((c1 u).sub continuous_const).abs).add (((ci A u).sub continuous_const).abs)
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [h1] with z hz D x A a k h h2 w hw
  have hA := h.memF hM χ hm2 hst
  have ha := h.lst hM χ hst
  have h3 := ek_pt hM χ hm2 hst h h2
  refine (pi_norm_lt_iff hr).2 fun i => ?_
  have h4 := hz A hA (a i) (PM.sub_V hA (ha.mem i))
  rw [(hw.2 i).1, (hw.2 i).2, (h3.2 i).1, (h3.2 i).2] at h4
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt h4

theorem Th_invP (hV : PreChart cs χ st m R v Θ) {w : W} (hw : w • vray cs χ st m v = vray cs χ st m v) (z : V × V) : Th Θ u₀ (FUSSRAY.wL cs w z) = Th Θ u₀ z := by
  classical
  have hw' : w⁻¹ • vray cs χ st m v = vray cs χ st m v := by conv_lhs => rw [← hw]
                                                             exact inv_smul_smul _ _
  by_cases h : toVC cs z ∈ Θ.source ∧ Θ (toVC cs z) ∈ Reg cs
  · obtain ⟨h1, h2⟩ := hV.inv w hw _ h.1
    rw [sm_TV] at h1 h2
    have h3 : Θ (toVC cs (FUSSRAY.wL cs w z)) ∈ Reg cs := by rw [h2]; exact reg_smul cs w h.2
    rw [Th_of h.1 h.2, Th_of h1 h3]
    exact (oc_eq cs).2 ⟨w, h2.symm⟩
  · have h' : ¬ (toVC cs (FUSSRAY.wL cs w z) ∈ Θ.source ∧ Θ (toVC cs (FUSSRAY.wL cs w z)) ∈ Reg cs) := fun h1 => h (by
      obtain ⟨h2, h3⟩ := hV.inv w⁻¹ hw' _ h1.1
      rw [← sm_TV, inv_smul_smul] at h2 h3
      refine ⟨h2, ?_⟩
      rw [h3]; exact reg_smul cs w⁻¹ (by rw [sm_TV]; exact h1.2))
    unfold STARM.Th; rw [dite_eq_right h, dite_eq_right h']

include hM hst hm2 in
/-- the value of the chart at given coordinates does not depend on the facet with the vertex (the proof of `STARM.RelA_ind`) -/
theorem ind (hV : PreChart cs χ st m R v Θ) {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {p : ℤ × B → ℂ} (hp : Lab χ st m D p) {z z' : V × V}
    (h : RelA hM χ hm2 hst v D p z) (h' : RelA hM χ hm2 hst v D p z') : Th Θ u₀ z' = Th Θ u₀ z := by
  obtain ⟨c1, c2, -⟩ := crd_all hM χ hm2 hst
  obtain ⟨x, A, a, h1, h2⟩ := h
  obtain ⟨x', A', a', h1', h2'⟩ := h'
  obtain ⟨w, w1, rfl, w3⟩ := FA_ind hM χ hm2 hst hv h1 h1'
  have ha := h1.lst hM χ hst
  have e : z' = FUSSRAY.wL cs w z := by
    refine SU_uniq (P := PP) c1 c2 (h1'.memF hM χ hm2 hst) (Lst_W w ha) (SU_re h2' fun i => ?_) (SU_tr hM χ hm2 hst w ha h2)
    obtain ⟨j, j1, j2⟩ := w3 i
    obtain ⟨y, f, u1, u2, -, -⟩ := h1
    exact ⟨j, j2, TUBE.lab_SL hM χ hst hD.1 hp (u2.1 i) j1⟩
  rw [e, Th_invP χ hV w1]

/-- the part of the star near the vertex -/
noncomputable def Om (k : B) (r : ℝ) : Set (B → ℂ) := RP B ∩ Metric.ball (ek k) r

theorem Om_open (k : B) (r : ℝ) : IsOpen (Om k r) := by
  refine IsOpen.inter ?_ Metric.isOpen_ball
  have : RP B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
  rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)

theorem Om_conv (k : B) (r : ℝ) : Convex ℝ (Om k r) := by
  refine Convex.inter ?_ (convex_ball _ _)
  intro a ha b hb s t hs ht hst j
  have e : ((s • a + t • b) j).re = s * (a j).re + t * (b j).re := by simp
  rw [e]
  rcases hs.eq_or_lt with rfl | hs
  · have : t = 1 := by linarith
    subst this; have := hb j; linarith
  · have := mul_pos hs (ha j); have := mul_nonneg ht (hb j).le; linarith

theorem su_pA {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) {w : B → ℂ} (hw : ∀ i, 0 ≤ (w i).re) : SU PP A (STARM.vt χ st m x y) (pA hM χ hm2 hst hF y x w) w := by
  obtain ⟨D, h1, h2, h3⟩ := pA_at hM χ hm2 hst hF hA hx hw
  exact ⟨⟨D, h1⟩, fun i => ⟨h2 i, h3 i⟩⟩

include hM hst hm2 in
/-- the chart in the coordinates of a star is flat -/
theorem flG {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source)
    (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v) :
    ∀ w ∈ Om k r, toVC cs (pA hM χ hm2 hst hF y x w) ∈ Θ.source ∧ Θ (toVC cs (pA hM χ hm2 hst hF y x w)) ∈ Reg cs ∧ Flm cs χ m R (fun w => Th Θ u₀ (pA hM χ hm2 hst hF y x w)) w := by
  have p1 := tpA_cont hM χ hm2 hst hF y x
  have h1 : ∀ w ∈ Om k r, toVC cs (pA hM χ hm2 hst hF y x w) ∈ Θ.source := fun w hw =>
    hr C x A _ k ⟨y, f, hA, hx, hy, rfl⟩ hk _ w (by rw [← dist_eq_norm]; exact hw.2) (su_pA hM χ hm2 hst hF hA hx fun i => (hw.1 i).le)
  have h2 : ∀ w ∈ Om k r, Θ (toVC cs (pA hM χ hm2 hst hF y x w)) ∈ Reg cs := fun w hw => by
    refine (hV.reg _ (h1 w hw)).2 ((reg_off hM χ hm2 hst _).2 (COVA.off_pos hF fun a ha => ?_))
    obtain ⟨D, -, h2, -⟩ := pA_at hM χ hm2 hst hF hA hx (w := w) fun i => (hw.1 i).le
    obtain ⟨i, rfl⟩ := vt_sur hM χ hst hA hx ha
    rw [h2]; exact hw.1 i
  intro w hw
  refine ⟨h1 w hw, h2 w hw, flm_of (Θ := Θ) (J := fun w => toVC cs (pA hM χ hm2 hst hF y x w)) hM hR (Om_open k r) p1 (fun w hw => ⟨h1 w hw, h2 w hw, ?_⟩) (fun w hw h => Th_of (h1 w hw) h) w hw⟩
  obtain ⟨g, g1, g2, g3⟩ := hV.flat _ (h1 w hw) (h2 w hw) _ _ _ _ _ hA hx ⟨w, pA_flat hM χ hm2 hst hF hA hx fun i => (hw.1 i).le⟩
  refine ⟨g, g1, g2, ?_⟩
  filter_upwards [p1.continuousAt.eventually g3, (Om_open k r).mem_nhds hw] with w' a b
  exact (a w' (pA_flat hM χ hm2 hst hF hA hx fun i => (b.1 i).le)).symm

/-- the tube `f` is the chart in the star of `A` near the vertex -/
noncomputable def On {A : Finset Cl} (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u₀ : Orb cs) (hF : A ∈ (MP hM χ hm2 hst).F) (y : ℤ × B → V) (x : B → ℤ × B) (k : B) (r : ℝ) (φ : (B → ℂ) → Orb cs) : Prop :=
  ∀ w ∈ Om k r, φ w = Th Θ u₀ (pA hM χ hm2 hst hF y x w)

include hM hst hm2 in
/-- **from one point to the star** -/
theorem spread {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source)
    (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v) {φ : (B → ℂ) → Orb cs} (hφ : ∀ w ∈ RP B, Flm cs χ m R φ w)
    {w₁ : B → ℂ} (h1 : w₁ ∈ Om k r) (h : ∀ᶠ w in 𝓝 w₁, φ w = Th Θ u₀ (pA hM χ hm2 hst hF y x w)) : On hM χ hm2 hst Θ u₀ hF y x k r φ := by
  obtain ⟨U, hU, hU2, hU3⟩ := eventually_nhds_iff.1 h
  exact ODDEND.ident (RAYM.flat_sys hM hR) (Om_conv k r) (fun w hw => hφ w hw.1) (fun w hw => (flG hM χ hm2 hst hR hV hr hF hA hx hy hk w hw).2.2) hU2 h1 hU3 hU

end Star

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open RAYM (Flm)

open TUBE (Lab)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC flS flS_flS flM flM_ap RP KS Fit roA ex ex_x ex_at ex_lab re_all)

open RAY (ActSys ip)

open COVERM (reg_off sm_TV)

open STARM (Th Th_of ek flm_of FA FA_ind SU SU_re SU_uniq SU_tr Lst Lst_W RelA rad_abs ek_pt)

open ODDPLAN (vray)

section Belt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} {u₀ : Orb cs}

local notation "PP" => MP hM χ hm2 hst

include hM hst in
/-- the distance to the vertex does not depend on the list of the labels -/
theorem near_lab {D : Set (ℤ × B)} (hD : IsCl χ st m D) (hv : v ∈ D) {x x' : B → ℤ × B} (hx : Enu χ st m D x) (hx' : Enu χ st m D x') {k k' : B} (hk : SL χ st m (x k) v) (hk' : SL χ st m (x' k') v) {p : ℤ × B → ℂ} (hp : Lab χ st m D p)
    {r : ℝ} (hr : 0 < r) (h : ‖(fun i => p (x' i)) - ek k'‖ < r) : ‖(fun i => p (x i)) - ek k‖ < r := by
  refine (pi_norm_lt_iff hr).2 fun i => ?_
  obtain ⟨j, hj, -⟩ := hx'.2 _ (hx.1 i)
  have e1 : p (x i) = p (x' j) := TUBE.lab_SL hM χ hst hD.1 hp (hx'.1 j) hj
  have e2 : (ek k i : ℂ) = ek k' j := by
    have : i = k ↔ j = k' := ⟨fun e => (hx'.2 v hv).unique (by subst e; exact SL_trans hM χ hst hj hk) hk', fun e => (hx.2 v hv).unique (SL_trans hM χ hst (SL_symm hM χ hst hj) (by subst e; exact hk')) hk⟩
    unfold ek; simp only [this]
  show ‖p (x i) - ek k i‖ < r
  rw [e1, e2]
  exact ((pi_norm_lt_iff hr).1 h) j

include hM hst hm2 in
/-- **from the star of one facet to the clause `belt`** -/
theorem on_belt (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source) (hr0 : 0 < r)
    {D : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hD : IsCl χ st m D) (hv : v ∈ D) (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m D y f (A : Set Cl)) (hx : Enu χ st m D x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v)
    {φ : (B → ℂ) → Orb cs} {H : (ℤ × B → ℂ) → Orb cs} (hH : ∀ p, Lab χ st m D p → (∀ a ∈ D, 0 < (p a).re) → H p = φ fun i => p (x i)) (hO : On hM χ hm2 hst Θ u₀ hF y x k r φ)
    {x' : B → ℤ × B} {A' : Finset Cl} {a' : B → Cl} (h' : FA χ st m v D x' A' a') {k' : B} (hk' : SL χ st m (x' k') v) {z : V × V} {w : B → ℂ} (hw : SU PP A' a' z w) (hn : ‖w - ek k'‖ < r) (hw0 : ∀ i, 0 < (w i).re)
    {p : ℤ × B → ℂ} (hp : Lab χ st m D p) (hpw : ∀ i, p (x' i) = w i) (h : Θ (toVC cs z) ∈ Reg cs) : H p = oc cs ⟨Θ (toVC cs z), h⟩ := by
  have hx' : Enu χ st m D x' := by obtain ⟨y', f', -, h2, -⟩ := h'; exact h2
  have e : w = fun i => p (x' i) := (funext hpw).symm
  have hpos := (re_all hM χ hst hD.1 hx' hp).2 (by rw [← e]; exact fun i => hw0 i)
  have hpos' := (re_all hM χ hst hD.1 hx hp).1 hpos
  have n1 : ‖(fun i => p (x i)) - ek k‖ < r := near_lab hM χ hst hD hv hx hx' hk hk' hp hr0 (by rw [← e]; exact hn)
  rw [hH p hp hpos, hO _ ⟨hpos', by rw [Metric.mem_ball, dist_eq_norm]; exact n1⟩, ← Th_of (u₀ := u₀) (hr _ _ _ _ _ h' hk' _ _ hn hw) h]
  refine ind hM χ hm2 hst hV hD hv hp ⟨x', A', a', h', ?_⟩ ⟨x, A, _, ⟨y, f, hA, hx, hy, rfl⟩, su_pA hM χ hm2 hst hF hA hx fun i => (hpos' i).le⟩
  rw [← e]; exact hw

/-- **THE SEED**: for ONE of the two belts at `v`, in each neighbourhood of the vertex ray, there is ONE point (with a facet over the belt cluster with the vertex `[v; l_v]`, the point in the open star) near which the equation of the clause `belt` holds. -/
def Seed (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (v : ℤ × B) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (s : ℤ) : Prop :=
  ∀ N ∈ 𝓝 (vray cs χ st m v), ∃ y f A x, Fct χ st m (Joint χ st m s ∅) y f A ∧ Enu χ st m (Joint χ st m s ∅) x ∧ y v = lv χ v ∧ ∃ e ∈ N ∩ Θ.source, (∃ w, FlatCo cs χ st m (Joint χ st m s ∅) y A x e w ∧ ∀ i, 0 < (w i).re) ∧
    ∀ᶠ e' in 𝓝 e, ∀ h : Θ e' ∈ Reg cs, ∀ w, FlatCo cs χ st m (Joint χ st m s ∅) y A x e' w → (∀ i, 0 < (w i).re) → ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ i, p (x i) = w i) → Hb (Joint χ st m s ∅) p = oc cs ⟨Θ e', h⟩

theorem vray_symm : (toVC cs).symm (vray cs χ st m v) = STARM.zv χ st m v := (toVC cs).symm_apply_apply _

include hM hst hm2 in
/-- **from the seed to the star of one facet** -/
theorem seed_on (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source) (hr0 : 0 < r) {s : ℤ}
    {y : ℤ × B → V} {f : ℤ → W} {x : B → ℤ × B} {A : Finset Cl} (hD : IsCl χ st m (Joint χ st m s ∅)) (hv : v ∈ Joint χ st m s ∅) (hF : A ∈ (MP hM χ hm2 hst).F) (hA : Fct χ st m (Joint χ st m s ∅) y f (A : Set Cl)) (hx : Enu χ st m (Joint χ st m s ∅) x) (hy : y v = lv χ v) {k : B} (hk : SL χ st m (x k) v)
    {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {φ : (B → ℂ) → Orb cs} (hφ : ∀ w ∈ RP B, Flm cs χ m R φ w) (hH : ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = φ fun i => p (x i))
    (hS : Seed cs χ st m Hb v Θ s) : On hM χ hm2 hst Θ u₀ hF y x k r φ := by
  have hm : 1 ≤ m := by omega
  have csy : Continuous (toVC cs).symm := (COVERM.TV cs).symm.continuous
  obtain ⟨y', f', A0, x', hA0, hx', hy', e, ⟨he, hes⟩, ⟨w, hw, hw0⟩, hev⟩ := hS _ (csy.continuousAt.eventually (by rw [vray_symm χ]; exact near hM χ hm2 hst hr0))
  obtain ⟨A', rfl⟩ : ∃ A' : Finset Cl, (A' : Set Cl) = A0 := ⟨(A_fin hM χ hst hA0).toFinset, by simp⟩
  have hF' : A' ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA0)
  obtain ⟨k', hk', -⟩ := hx'.2 v hv
  obtain ⟨u1, D, u2, u3, u4⟩ := pA_of hM χ hm2 hst hF' hA0 hx' hw
  have hn : ‖w - ek k'‖ < r := he _ x' A' _ k' ⟨y', f', hA0, hx', hy', rfl⟩ hk' w ⟨⟨D, u2⟩, fun i => ⟨u3 i, u4 i⟩⟩
  choose σ hσ hσ' using fun j => hx.2 _ (hx'.1 j)
  set p := ex χ st m x' w with hp
  have p1 : Lab χ st m (Joint χ st m s ∅) p := ex_lab hM χ hst hD.1 hx' w
  have p2 : (fun i => p (x' i)) = w := ex_x hM χ hst hx' w
  set w₁ : B → ℂ := fun i => p (x i) with hw₁
  have p3 : w₁ ∈ RP B := (re_all hM χ hst hD.1 hx p1).1 ((re_all hM χ hst hD.1 hx' p1).2 (by rw [p2]; exact fun i => hw0 i))
  have p4 : w₁ ∈ Om k r := ⟨p3, by rw [Metric.mem_ball, dist_eq_norm]; exact near_lab hM χ hst hD hv hx hx' hk hk' p1 hr0 (by rw [p2]; exact hn)⟩
  have c0 : Continuous fun (w : B → ℂ) (j : B) => w (σ j) := by fun_prop
  have c1 : (fun j => w₁ (σ j)) = w := by
    rw [← p2]; funext j; exact (TUBE.lab_SL hM χ hst hD.1 p1 (hx.1 _) (hσ j)).symm
  have hJ : Continuous fun w : B → ℂ => toVC cs (pA hM χ hm2 hst hF' y' x' fun j => w (σ j)) := (tpA_cont hM χ hm2 hst hF' y' x').comp c0
  have e1 : toVC cs (pA hM χ hm2 hst hF' y' x' fun j => w₁ (σ j)) = e := by rw [c1]; exact u1
  have q1 := flG (u₀ := u₀) hM χ hm2 hst hR hV hr hF' hA0 hx' hy' hk' w ⟨fun i => hw0 i, by rw [Metric.mem_ball, dist_eq_norm]; exact hn⟩
  have q2 : Tendsto (fun w : B → ℂ => toVC cs (pA hM χ hm2 hst hF' y' x' fun j => w (σ j))) (𝓝 w₁) (𝓝 e) := by have := hJ.tendsto w₁; rwa [e1] at this
  refine spread hM χ hm2 hst hR hV hr hF hA hx hy hk hφ p4 ?_
  filter_upwards [q2.eventually hev, th_ev (u₀ := u₀) hJ (by rw [e1]; exact hes) (by rw [e1, ← u1]; exact q1.2.1), (Om_open k r).mem_nhds p4] with w' b1 ⟨b2, b3⟩ b4
  set p' := ex χ st m x w' with hp'
  have r1 : Lab χ st m (Joint χ st m s ∅) p' := ex_lab hM χ hst hD.1 hx w'
  have r2 : (fun i => p' (x i)) = w' := ex_x hM χ hst hx w'
  have r3 : ∀ j, p' (x' j) = w' (σ j) := fun j => ex_at χ hx w' (hx'.1 j) (hσ j)
  have r4 := hH p' r1 ((re_all hM χ hst hD.1 hx r1).2 (by rw [r2]; exact b4.1))
  rw [r2] at r4
  have r5 : ∀ j, 0 < (w' (σ j)).re := fun j => b4.1 _
  rw [← r4, b1 b2 _ (pA_flat hM χ hm2 hst hF' hA0 hx' fun i => (r5 i).le) r5 p' r1 r3, ← b3]
  refine ind hM χ hm2 hst hV hD hv r1 ⟨x, A, _, ⟨y, f, hA, hx, hy, rfl⟩, ?_⟩ ⟨x', A', _, ⟨y', f', hA0, hx', hy', rfl⟩, ?_⟩
  · rw [r2]; exact su_pA hM χ hm2 hst hF hA hx fun i => (b4.1 i).le
  · rw [funext r3]; exact su_pA hM χ hm2 hst hF' hA0 hx' fun i => (r5 i).le

include hM hst hm2 in
/-- **ONE BELT GIVES THE OTHER, in the chart** -/
theorem on_iff (hR : IsRealFormm cs χ m R) (hV : PreChart cs χ st m R v Θ) {r : ℝ} (hr : ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ z w, ‖w - ek k‖ < r → SU PP A a z w → toVC cs z ∈ Θ.source) (hr0 : 0 < r)
    {C₁ C₀ : Set (ℤ × B)} {y₁ y₀ : ℤ × B → V} {f₁ f₀ : ℤ → W} {x₁ x₀ : B → ℤ × B} {A₁ A₀ : Finset Cl}
    (hF₁ : A₁ ∈ (MP hM χ hm2 hst).F) (hA₁ : Fct χ st m C₁ y₁ f₁ (A₁ : Set Cl)) (hx₁ : Enu χ st m C₁ x₁) (hF₀ : A₀ ∈ (MP hM χ hm2 hst).F) (hA₀ : Fct χ st m C₀ y₀ f₀ (A₀ : Set Cl)) (hx₀ : Enu χ st m C₀ x₀)
    (hy₁ : y₁ v = lv χ v) (hy₀ : y₀ v = lv χ v) {k : B} (hk₁ : SL χ st m (x₁ k) v) (hk₀ : SL χ st m (x₀ k) v)
    {Z : Finset B} (hkZ : k ∉ Z) {κ : B → B → ℝ} (hlk : ∀ (e : VC cs) (w : B → ℂ), FlatCo cs χ st m C₁ y₁ (A₁ : Set Cl) x₁ e w → (∀ k ∈ Z, (w k).re = 0 ∧ (w k).im < 0) → FlatCo cs χ st m C₀ y₀ (A₀ : Set Cl) x₀ e (flS Z κ w))
    {Q : ℝ → Orb cs → Orb cs} (hQ : ActSys (Flm cs χ m R) roA Q) {φ₁ φ₀ : (B → ℂ) → Orb cs} (h₁ : ∀ w ∈ RP B, Flm cs χ m R φ₁ w) (h₀ : ∀ w ∈ RP B, Flm cs χ m R φ₀ w) (hfit : Fit Q 1 Z κ φ₁ φ₀) :
    On hM χ hm2 hst Θ u₀ hF₁ y₁ x₁ k r φ₁ ↔ On hM χ hm2 hst Θ u₀ hF₀ y₀ x₀ k r φ₀ := by
  have cS : Continuous (flS Z κ) := flS_cont Z κ
  have ce : flS Z κ (ek k) = ek k := by
    funext j; unfold flS ek
    by_cases hj : j ∈ Z
    · have : j ≠ k := fun e => hkZ (e ▸ hj)
      simp [hj, this]
    · rw [ite_eq_right hj, Finset.sum_eq_zero fun k' hk' => ?_, add_zero]
      rw [ite_eq_right (fun e : k' = k => hkZ (e ▸ hk')), mul_zero]
  have hU : Metric.ball (ek k) r ∩ flS Z κ ⁻¹' Metric.ball (ek k) r ∈ 𝓝 (ek k : B → ℂ) := (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage cS)).mem_nhds ⟨Metric.mem_ball_self hr0, by rw [Set.mem_preimage, ce]; exact Metric.mem_ball_self hr0⟩
  obtain ⟨w', b1, b2, b3, b4⟩ := wp_ev Z hkZ κ (interior_mem_nhds.2 hU)
  have cip : Continuous (RAY.ip : (B → ℂ) → B → ℝ) := by unfold RAY.ip; fun_prop
  obtain ⟨w₀, ⟨d1, d2⟩, d3, d4⟩ := reg_near hM χ hm2 hst hF₁ hA₁ hx₁ (w₀ := w') (fun i => by by_cases h : i ∈ Z; exacts [(b2 i h).ge, (b3 i h).le])
    (Filter.inter_mem (isOpen_interior.mem_nhds b1) (((ODDEND.KS_open 1 Z κ).preimage cip).mem_nhds b4))
  have a1 : ∀ k ∈ Z, (w₀ k).re = 0 := fun k hk => by rw [d3, b2 k hk]
  have a2 : ∀ e, e ∉ Z → 0 < (w₀ e).re := fun e he => by rw [d3]; exact b3 e he
  have hre : ∀ i, 0 ≤ (w₀ i).re := fun i => by by_cases h : i ∈ Z; exacts [(a1 i h).ge, (a2 i h).le]
  have d1' := interior_subset d1
  have s1 : toVC cs (pA hM χ hm2 hst hF₁ y₁ x₁ w₀) ∈ Θ.source := hr C₁ x₁ A₁ _ k ⟨y₁, f₁, hA₁, hx₁, hy₁, rfl⟩ hk₁ _ w₀ (by rw [← dist_eq_norm]; exact d1'.1) (su_pA hM χ hm2 hst hF₁ hA₁ hx₁ hre)
  obtain ⟨Γ, g1, g2, g3⟩ := two_loc (u₀ := u₀) hM χ hm2 hst hR hV hF₁ hA₁ hx₁ hF₀ hA₀ hx₀ hlk a1 a2 d2 s1 d4
  have key := second (RAYM.flat_sys hM hR) (ODDEND.lin_sys hR) hQ h₁ h₀ hfit a1 a2 d2 g1
  obtain ⟨n1, n2⟩ := wall_near (c := κ) a1 a2
  have m1 : ∀ᶠ w in 𝓝 w₀, w ∈ Metric.ball (ek k) r ∧ flS Z κ w ∈ Metric.ball (ek k) r := by
    filter_upwards [isOpen_interior.mem_nhds d1] with w hw using interior_subset hw
  have oR : IsOpen (RP B) := by
    have : RP B = ⋂ j, {w : B → ℂ | 0 < (w j).re} := by ext w; exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)
  constructor
  · intro h
    have h3 := key.1 (by filter_upwards [g2, m1] with w c1 c2 c3; rw [h w ⟨c3, c2.1⟩, c1 c3])
    have h4 : ∀ᶠ w in 𝓝 w₀, flS Z κ w ∈ RP B → φ₀ (flS Z κ w) = Th Θ u₀ (pA hM χ hm2 hst hF₀ y₀ x₀ (flS Z κ w)) := by filter_upwards [h3, g3] with w c1 c2 c3; rw [c1 c3, c2 c3]
    obtain ⟨w₁, l1, l2, l3⟩ := (n2.and_eventually (h4.eventually_nhds.and m1)).exists
    refine spread hM χ hm2 hst hR hV hr hF₀ hA₀ hx₀ hy₀ hk₀ h₀ (w₁ := flS Z κ w₁) ⟨l1, l3.2⟩ ?_
    have t : Tendsto (flS Z κ) (𝓝 (flS Z κ w₁)) (𝓝 w₁) := by have := cS.tendsto (flS Z κ w₁); rwa [flS_flS] at this
    filter_upwards [t.eventually l2, oR.mem_nhds l1] with w c1 c2
    rw [flS_flS] at c1; exact c1 c2
  · intro h
    have h3 := key.2 (by filter_upwards [g3, m1] with w c1 c2 c3; rw [h _ ⟨c3, c2.2⟩, c1 c3])
    have h4 : ∀ᶠ w in 𝓝 w₀, w ∈ RP B → φ₁ w = Th Θ u₀ (pA hM χ hm2 hst hF₁ y₁ x₁ w) := by filter_upwards [h3, g2] with w c1 c2 c3; rw [c1 c3, c2 c3]
    obtain ⟨w₁, l1, l2, l3⟩ := (n1.and_eventually (h4.eventually_nhds.and m1)).exists
    refine spread hM χ hm2 hst hR hV hr hF₁ hA₁ hx₁ hy₁ hk₁ h₁ (w₁ := w₁) ⟨l1, l3.1⟩ ?_
    filter_upwards [l2, oR.mem_nhds l1] with w c1 c2 using c1 c2

end Belt

end VBELT

namespace VBELT

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP GLUEM

open HOLM (FlatCo)

open RAYM (Flm)

open TUBE (Lab)

open PERC (Joint jp jp_snd jp_iff)

open ODDEND (BC flS RP Fit roA)

open STARM (ek FA SU)

open ODDPLAN (vray VChart IsBelts IsSt)

section Fin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

theorem vchart_of_seed (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B} (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} (H : IsBelts cs χ st m R Hb) {v : ℤ × B} (hv : IsPl χ v) {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (hV : PreChart cs χ st m R v Θ)
    {s : ℤ} (hs : s = v.1 ∨ s = v.1 - 1) (hS : Seed cs χ st m Hb v Θ s) :
    ∃ Θ' : OpenPartialHomeomorph (VC cs) (VC cs), VChart cs χ st m R Hb v Θ' ∧ Θ'.source ⊆ Θ.source ∧ ∀ e, Θ' e = Θ e := by
  have hm : 1 ≤ m := by omega
  have hR := H.real
  let u₀ : Orb cs := Hb ∅ fun _ => 0
  obtain ⟨t, k⟩ := v
  obtain ⟨s₀, rfl⟩ : ∃ s₀, t = s₀ + 1 := ⟨t - 1, by ring⟩
  obtain ⟨κ, hκ⟩ := ODDEND.bc_ex hM χ hm s₀
  obtain ⟨Q, f₁, f₀, hQ, t1, t0, T1, T0, hfit⟩ := belts_fit hM χ hm hst H hκ
  have cl := PERC.joint_cl hM χ hm hst (m := m)
  have hx₁ : Enu χ st m (Joint χ st m s₀ ∅) (jp χ s₀ ∅) := ODDEND.jp_enu hM χ hm hst (m := m) s₀ ∅
  have j1 : jp χ s₀ ∅ k = (s₀ + 1, k) := jp_mi χ hv
  have j0 : jp χ s₀ Set.univ k = (s₀ + 1, k) := jp_mi χ hv
  have v1 : (s₀ + 1, k) ∈ Joint χ st m s₀ ∅ := j1 ▸ hx₁.1 k
  obtain ⟨-, y₁, -, g₁, -, A₁, -, hA₁, -, hy₁, -, -, -⟩ := STARM.two_ex hM χ hm2 hst (cl s₀ ∅) (cl s₀ ∅) v1 v1 0
  obtain ⟨y₀, g₀, A₀, hA₀, hx₀, hy₀, hlk⟩ := belt_next hM χ hm2 hst hκ hA₁
  have hy₀ : y₀ (s₀ + 1, k) = lv χ (s₀ + 1, k) := (hy₀ k hv).trans hy₁
  have v0 : (s₀ + 1, k) ∈ Joint χ st m (s₀ + 1) ∅ := j0 ▸ hx₀.1 k
  have hF : ∀ {C y f} {A : Finset Cl}, Fct χ st m C y f (A : Set Cl) → A ∈ (MP hM χ hm2 hst).F := fun h => (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst h)
  have k1 : SL χ st m (jp χ s₀ ∅ k) (s₀ + 1, k) := by rw [j1]; exact ODDEND.sl_rfl hM χ hst _
  have k0 : SL χ st m (jp χ s₀ Set.univ k) (s₀ + 1, k) := by rw [j0]; exact ODDEND.sl_rfl hM χ hst _
  have hkZ : k ∉ Zs χ s₀ := fun h => ODDEND.pl_dis χ ((zs_mem χ).1 h) hv
  obtain ⟨r, hr0, hr⟩ := rad hM χ hm2 hst hV
  have iff := on_iff (u₀ := u₀) hM χ hm2 hst hR hV hr hr0 (hF hA₁) hA₁ hx₁ (hF hA₀) hA₀ hx₀ hy₁ hy₀ k1 k0 hkZ hlk hQ t1 t0 hfit
  have both : On hM χ hm2 hst Θ u₀ (hF hA₁) y₁ (jp χ s₀ ∅) k r f₁ ∧ On hM χ hm2 hst Θ u₀ (hF hA₀) y₀ (jp χ s₀ Set.univ) k r f₀ := by
    rcases hs with rfl | hs
    · have := seed_on (u₀ := u₀) hM χ hm2 hst hR hV hr hr0 (cl (s₀ + 1) ∅) v0 (hF hA₀) hA₀ hx₀ hy₀ k0 t0 T0 hS
      exact ⟨iff.2 this, this⟩
    · have hs : s = s₀ := by rw [hs]; exact add_sub_cancel_right _ _
      subst hs
      have := seed_on (u₀ := u₀) hM χ hm2 hst hR hV hr hr0 (cl s ∅) v1 (hF hA₁) hA₁ hx₁ hy₁ k1 t1 T1 hS
      exact ⟨this, iff.1 this⟩
  set v : ℤ × B := (s₀ + 1, k) with hvd
  have csy : Continuous (toVC cs).symm := (COVERM.TV cs).symm.continuous
  set N : Set (VC cs) := {e | ∀ D x A a k, FA χ st m v D x A a → SL χ st m (x k) v → ∀ w, SU (MP hM χ hm2 hst) A a ((toVC cs).symm e) w → ‖w - ek k‖ < r} with hN
  have hN1 : N ∈ 𝓝 (vray cs χ st m v) := by
    have h0 : Tendsto (toVC cs).symm (𝓝 (vray cs χ st m v)) (𝓝 (STARM.zv χ st m v)) := by have := csy.tendsto (vray cs χ st m v); rwa [vray_symm χ] at this
    exact h0.eventually (near hM χ hm2 hst hr0)
  set O : Set (VC cs) := ⋂ g : {g : W // g • vray cs χ st m v = vray cs χ st m v}, (fun e => g.1 • e) ⁻¹' (interior N ∩ Θ.source) with hO
  have hOo : IsOpen O := isOpen_iInter_of_finite fun g => (isOpen_interior.inter Θ.open_source).preimage (cont_smul cs g.1)
  have hO1 : vray cs χ st m v ∈ O := Set.mem_iInter.2 fun g => by
    show g.1 • vray cs χ st m v ∈ interior N ∩ Θ.source
    rw [g.2]; exact ⟨mem_interior_iff_mem_nhds.2 hN1, hV.src⟩
  have hO2 : ∀ e ∈ O, e ∈ N := fun e he => by
    have := Set.mem_iInter.1 he ⟨1, one_smul _ _⟩
    have h2 : (1 : W) • e ∈ interior N ∩ Θ.source := this
    rw [one_smul] at h2; exact interior_subset h2.1
  have hO3 : ∀ g : W, g • vray cs χ st m v = vray cs χ st m v → ∀ e ∈ O, g • e ∈ O := fun g hg e he => Set.mem_iInter.2 fun g' => by
    have := Set.mem_iInter.1 he ⟨g'.1 * g, by rw [mul_smul, hg, g'.2]⟩
    have h2 : (g'.1 * g) • e ∈ interior N ∩ Θ.source := this
    rw [mul_smul] at h2; exact h2
  refine ⟨Θ.restrOpen O hOo, ⟨⟨hV.src, hO1⟩, fun g hg e he => ⟨⟨(hV.inv g hg e he.1).1, hO3 g hg e he.2⟩, (hV.inv g hg e he.1).2⟩, fun e he => hV.reg e he.1, fun e he h => hV.flat e he.1 h, ?_⟩, fun e he => he.1, fun e => rfl⟩
  intro s hs y f A0 x hA hx hy e he h w hw hw0 p hp hpw
  obtain ⟨z, rfl⟩ := (toVC cs).surjective e
  obtain ⟨A, rfl⟩ : ∃ A : Finset Cl, (A : Set Cl) = A0 := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  obtain ⟨-, D, u2, u3, u4⟩ := pA_of hM χ hm2 hst (hF hA) hA hx hw
  have hfa : FA χ st m v (Joint χ st m s ∅) x A (STARM.vt χ st m x y) := ⟨y, f, hA, hx, hy, rfl⟩
  have hsu : SU (MP hM χ hm2 hst) A (STARM.vt χ st m x y) ((toVC cs).symm (toVC cs z)) w := ⟨⟨D, u2⟩, fun i => ⟨u3 i, u4 i⟩⟩
  have hvs : v ∈ Joint χ st m s ∅ := by
    rcases hs with rfl | hs
    · exact v0
    · have hs : s = s₀ := by rw [hs]; exact add_sub_cancel_right _ _
      rw [hs]; exact v1
  obtain ⟨k', hk', -⟩ := hx.2 v hvs
  have hn := hO2 _ he.2 _ _ _ _ _ hfa hk' w hsu
  rw [LinearEquiv.symm_apply_apply] at hsu
  rcases hs with rfl | hs
  · exact on_belt hM χ hm2 hst hV hr hr0 (cl (s₀ + 1) ∅) v0 (hF hA₀) hA₀ hx₀ hy₀ k0 T0 both.2 hfa hk' hsu hn hw0 hp hpw h
  · have hs : s = s₀ := by rw [hs]; exact add_sub_cancel_right _ _
    subst hs
    exact on_belt hM χ hm2 hst hV hr hr0 (cl s ∅) v1 (hF hA₁) hA₁ hx₁ hy₁ k1 T1 both.1 hfa hk' hsu hn hw0 hp hpw h

end Fin

end VBELT
