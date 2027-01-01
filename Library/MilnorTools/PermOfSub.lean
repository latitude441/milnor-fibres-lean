/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LocOfDeriv

@[expose] public section

/-!
# The rotation of the cluster fan crosses one wall at a time

HAND PROOF.
1. The coordinates of `(x, y)` in the chart of a cluster `c` are the numbers `q_c(x) + i q_c(y)`. The tube of `c` is the open set where all imaginary parts are positive. Two clusters whose tubes have a common point have the same labels (`tube_perm`).
2. `rot_loc`. In one chart the rotation is the multiplication by `e^(iθ)`. This follows from the differential equation of the flow.
3. `rot_right`, `rot_wall`. If at `θ₀` each coordinate has a positive imaginary part or is a positive real, then the curve is in the tube of `c` just after `θ₀`. If exactly one coordinate `k` is a positive real and the others have a positive imaginary part, then just before `θ₀` the curve is in the tube of the cluster that is flipped at `k`.
4. `GD_dense`. A point is good if no two coordinates are real at one time. If two coordinates become real at one time, then a determinant in the point is `0` (`dt_zero`). In a quarter turn only a finite number of such determinants occur (`E0`), and each is nonzero on an open dense set. The rotation is periodic after a finite number of quarter turns. So the good points are dense.
5. `GD_cross`. For a good point, at each time the curve is inside one tube or crosses exactly one wall.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace ONECLUSTER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open FANCHAR (Lists)

open Topology

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The coordinates `q_c(x)_i + i q_c(y)_i` of the point `z = (x, y)` at the cluster with the list `c`. -/
noncomputable def wq (χ : Bicolouring cs) (c : B → B →₀ ℝ) (z : TT χ × TT χ) : B → ℂ := cx (q χ c z.1.1) (q χ c z.2.1)

/-- The open tube `T_c` of the cluster with the list `c`: all coordinates at `c` have a positive imaginary part. -/
def Tube (χ : Bicolouring cs) (c : B → B →₀ ℝ) : Set (TT χ × TT χ) := {z | ∀ i, 0 < (wq χ c z i).im}

/-- The point `act(iθ) s`: the point `s` rotated by the angle `θ`. -/
noncomputable def rot {χ : Bicolouring cs} (act : ℂ → CS χ → CS χ) (θ : ℝ) (s : CS χ) : CS χ := act ((θ : ℂ) * Complex.I) s

def AtOneWall (χ : Bicolouring cs) (c c' : B → B →₀ ℝ) (k : B) (z : TT χ × TT χ) : Prop :=
  IsFlipAt χ c c' k ∧ ((wq χ c z k).im = 0 ∧ (wq χ c z k).re < 0 ∧ ∀ i, i ≠ k → 0 < (wq χ c z i).im) ∧
    ((wq χ c' z k).im = 0 ∧ 0 < (wq χ c' z k).re ∧ ∀ i, i ≠ k → 0 < (wq χ c' z i).im) ∧
    wq χ c' z = ((Gm cs χ c c').map ((↑) : ℝ → ℂ)).mulVec (wq χ c z)

end Defs

end ONECLUSTER

namespace ONECLUSTER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open FANCHAR (Lists mem_ap)

open Topology Filter

section Plane

/-- the determinant of two complex numbers as real vectors -/
def dt (u v : ℂ) : ℝ := u.im * v.re - u.re * v.im

/-- if a rotation makes both numbers real, the determinant is zero -/
theorem dt_zero {u v : ℂ} (θ : ℝ) (hu : (Complex.exp (Complex.I * (θ : ℂ)) * u).im = 0) (hv : (Complex.exp (Complex.I * (θ : ℂ)) * v).im = 0) : dt u v = 0 := by
  have he : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he] at hu hv
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_self] at hu hv
  have h := Real.sin_sq_add_cos_sq θ
  unfold dt
  linear_combination (-(u.im * v.re - u.re * v.im)) * h + (Real.cos θ * v.re - Real.sin θ * v.im) * hu + (Real.sin θ * u.im - Real.cos θ * u.re) * hv

variable {B : Type} [Fintype B] [DecidableEq B]

theorem dt_open (i j : B) : IsOpen {w : B → ℂ | dt (w i) (w j) ≠ 0} := by
  refine isOpen_ne_fun ?_ continuous_const
  unfold dt
  exact ((Complex.continuous_im.comp (continuous_apply i)).mul (Complex.continuous_re.comp (continuous_apply j))).sub
    ((Complex.continuous_re.comp (continuous_apply i)).mul (Complex.continuous_im.comp (continuous_apply j)))

theorem dt_dense {i j : B} (hij : i ≠ j) : Dense {w : B → ℂ | dt (w i) (w j) ≠ 0} := by
  intro w
  rw [mem_closure_iff_nhds]
  intro U hU
  have hc : Continuous fun t : ℝ => w + (t : ℂ) • (Pi.single i Complex.I + Pi.single j 1 : B → ℂ) := by fun_prop
  have h0 : ∀ᶠ t : ℝ in 𝓝 0, w + (t : ℂ) • (Pi.single i Complex.I + Pi.single j 1 : B → ℂ) ∈ U := hc.continuousAt.eventually (by simpa using hU)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have hval : ∀ t : ℝ, dt ((w + (t : ℂ) • (Pi.single i Complex.I + Pi.single j 1 : B → ℂ)) i) ((w + (t : ℂ) • (Pi.single i Complex.I + Pi.single j 1 : B → ℂ)) j) =
      dt (w i) (w j) + t * ((w i).im + (w j).re) + t ^ 2 := fun t => by
    unfold dt
    simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm]
    ring
  by_contra hne
  have h1 : ∀ t : ℝ, |t| < δ → dt (w i) (w j) + t * ((w i).im + (w j).re) + t ^ 2 = 0 := fun t ht => by
    by_contra h
    refine hne ⟨_, hb t (by simpa using ht), ?_⟩
    show dt _ _ ≠ 0
    rw [hval]; exact h
  have a0 := h1 0 (by simpa using hδ)
  have a1 := h1 (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have a2 := h1 (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  nlinarith

/-- a finite intersection of open dense sets is dense -/
theorem dense_fin {X ι : Type} [TopologicalSpace X] [Finite ι] {U : ι → Set X} (ho : ∀ i, IsOpen (U i)) (hd : ∀ i, Dense (U i)) : Dense (⋂ i, U i) := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ s : Finset ι, Dense (⋂ i ∈ s, U i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hd a).inter_of_isOpen_left ih (ho a)
  simpa using h Finset.univ

end Plane

section Tub

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem wq_im (c : B → B →₀ ℝ) (z : TT χ × TT χ) (i : B) : (wq χ c z i).im = q χ c z.2.1 i := by simp [wq, cx]

theorem wq_re (c : B → B →₀ ℝ) (z : TT χ × TT χ) (i : B) : (wq χ c z i).re = q χ c z.1.1 i := by simp [wq, cx]

theorem mem_Tube {c : B → B →₀ ℝ} {z : TT χ × TT χ} : z ∈ Tube χ c ↔ ∀ i, 0 < q χ c z.2.1 i :=
  forall_congr' fun i => by rw [wq_im]

include hM in
theorem tube_cone {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} (h : z ∈ Tube χ c) : z.2.1 ∈ TTD χ c :=
  cone_of_nonneg cs χ hM hc fun i => ((mem_Tube cs χ).1 h i).le

include hM in
theorem qb_own {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : TT χ} (h : φ.1 ∈ TTD χ d) : q (QGFan.op χ) d φ.1 = fun j => φ.1 (lab hd j) := by
  have := chart_im cs χ hM hd hd h
  rw [Gm_self cs χ hM hd, Matrix.one_mulVec] at this
  rw [← this, q_own cs χ hM hd h]

include hM in
theorem qb_cone {c : B → B →₀ ℝ} (hc : Lists χ c) {φ : TT χ} (h : ∀ i, 0 ≤ q (QGFan.op χ) c φ.1 i) : φ.1 ∈ TTD χ c :=
  ⟨φ.2, (cone_of_nonneg cs (QGFan.op χ) hM ((lists_op cs χ).2 hc) (φ := ⟨φ.1, (TT_op cs χ).symm ▸ φ.2⟩) h).2⟩

include hM in
theorem tube_qb {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} : z ∈ Tube χ c ↔ ∀ i, 0 < q (QGFan.op χ) c z.2.1 i := by
  constructor
  · intro h
    have h1 := tube_cone cs χ hM hc h
    have h2 := (mem_Tube cs χ).1 h
    rw [qb_own cs χ hM hc h1]; rwa [q_own cs χ hM hc h1] at h2
  · intro h
    have h1 := qb_cone cs χ hM hc fun i => (h i).le
    rw [mem_Tube, q_own cs χ hM hc h1]; rwa [qb_own cs χ hM hc h1] at h

/-- two lists of clusters with the same labels are equal up to the order -/
theorem perm_of_sub {c d : B → B →₀ ℝ} (hc : Lists χ c) (h : ∀ i, ∃ j, d j = c i) : ∃ e : Equiv.Perm B, c = d ∘ e := by
  choose f hf using h
  have hfi : Function.Injective f := fun i j e => hc.1 (by rw [← hf, ← hf, e])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi), funext fun j => (hf j).symm⟩

include hM in
theorem tube_lab {c : B → B →₀ ℝ} (hc : Lists χ c) {z : TT χ × TT χ} : z ∈ Tube χ c ↔ ∀ i, 0 < z.2.1 (lab hc i) := by
  constructor
  · intro h
    have h1 := tube_cone cs χ hM hc h
    have h2 := (mem_Tube cs χ).1 h
    rwa [q_own cs χ hM hc h1] at h2
  · intro h
    obtain ⟨d, hd, hy⟩ := TT_list cs χ z.2.2
    obtain ⟨e, he⟩ := perm_of_sub cs χ hc fun i => hy.2 (lab hc i) (h i).ne'
    have h1 : z.2.1 ∈ TTD χ c := ⟨hy.1, fun b hb => by
      obtain ⟨j, hj⟩ := hy.2 b hb
      exact ⟨e.symm j, by rw [he, Function.comp, Equiv.apply_symm_apply, hj]⟩⟩
    rw [mem_Tube, q_own cs χ hM hc h1]; exact h

include hM in
theorem tube_perm {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) {z : TT χ × TT χ} (h : z ∈ Tube χ c) (h' : z ∈ Tube χ d) : ∃ e : Equiv.Perm B, d = c ∘ e :=
  perm_of_sub cs χ hd fun i => (tube_cone cs χ hM hc h).2 (lab hd i) ((tube_lab cs χ hM hd).1 h' i).ne'

theorem tube_open (c : B → B →₀ ℝ) : IsOpen (Tube χ c) := by
  have : Tube χ c = ⋂ i, {z | 0 < q χ c z.2.1 i} := by ext z; rw [mem_Tube, Set.mem_iInter]; rfl
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((continuous_apply i).comp ((q_cont cs χ χ c).comp continuous_snd))

theorem tube_CS {c : B → B →₀ ℝ} (hc : Lists χ c) : Tube χ c ⊆ CS χ := fun z hz =>
  ⟨c, hc, fun i => (mem_Hhalf _ _).2 (Or.inl ((mem_Tube cs χ).1 hz i))⟩

include hM in
theorem tube_Ut {c : B → B →₀ ℝ} (hc : Lists χ c) : Tube χ c = Ut χ (⟨c, hc⟩, Finset.univ) := by
  ext z
  rw [tube_lab cs χ hM hc]
  exact ⟨fun h => ⟨fun i _ => h i, fun i hi => absurd (Finset.mem_univ i) hi⟩, fun h i => h.1 i (Finset.mem_univ i)⟩

include hM in
theorem wm_cone {c : B → B →₀ ℝ} (hc : Lists χ c) (β : Finset B) {z : TT χ × TT χ} (h : z.2.1 ∈ TTD χ c) : wm χ (⟨c, hc⟩, β) z = wq χ c z := by
  show cx _ (q (QGFan.op χ) c z.2.1) = cx _ _
  rw [qb_own cs χ hM hc h, q_own cs χ hM hc h]

/-- the coordinates at `c` as a homeomorphism of the whole space -/
noncomputable def wqH {c : B → B →₀ ℝ} (hc : Lists χ c) : (TT χ × TT χ) ≃ₜ (B → ℂ) := ((hq cs χ hM hc).prodCongr (hq cs χ hM hc)).trans cxH

include hM in
/-- for `q_c(φ)_k ≤ 0` the chart change of the flip is the matrix `G(c, c')` -/
theorem flip_neg {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c c' k) {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) (h : q χ c φ k ≤ 0) : q χ c' φ = (Gm cs χ c c').mulVec (q χ c φ) := by
  obtain ⟨h1, h2⟩ := mutq cs χ hM hf hφ
  have hcol : ∀ e j, j ≠ k → Gm cs χ c c' e j = if e = j then 1 else 0 := fun e j hj => by
    show col cs χ c (c' j) e = _
    rw [hf.2.2.1 j hj, col_self cs χ hM hf.1]
  funext e
  show _ = ∑ j, Gm cs χ c c' e j * q χ c φ j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  by_cases he : e = k
  · subst he
    rw [Finset.sum_eq_zero fun j hj => by rw [hcol e j (Finset.mem_erase.1 hj).1, ite_eq_right (Finset.mem_erase.1 hj).1.symm, zero_mul], add_zero]
    have h3 : Gm cs χ c c' e e = -1 := by
      show col cs χ c (c' e) e = -1
      have h4 := col_neg cs χ hM (flip_symm cs χ hf) (mem_ap cs χ hf.2.1 e)
      rw [col_self cs χ hM hf.2.1, ite_eq_left rfl] at h4
      linarith
    rw [h3, neg_one_mul]; exact h1
  · rw [Finset.sum_eq_single e (fun j hj hje => by rw [hcol e j (Finset.mem_erase.1 hj).1, ite_eq_right (Ne.symm hje), zero_mul])
      (fun h => absurd (Finset.mem_erase.2 ⟨he, Finset.mem_univ e⟩) h), hcol e e he, ite_eq_left rfl, one_mul]
    have h3 := (h2 e he).2 h
    unfold mu at h3
    rw [ite_eq_right he] at h3
    show qC _ _ _ = _
    rw [h3, add_comm]; rfl

end Tub

end ONECLUSTER

namespace ONECLUSTER

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF

open FANCHAR (Lists mem_ap)

open Topology Filter

section Rot

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act)

include hF in
theorem rot_cont : Continuous fun p : ℝ × CS χ => rot act p.1 p.2 :=
  hF.cont.comp (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).prodMk continuous_snd)

include hF in
theorem rot_zero (s : CS χ) : rot act 0 s = s := by unfold rot; rw [Complex.ofReal_zero, zero_mul, hF.zero]

include hF in
theorem rot_add (θ η : ℝ) (s : CS χ) : rot act (θ + η) s = rot act θ (rot act η s) := by
  unfold rot; rw [← hF.add]; congr 1; push_cast; ring

/-- the rotation by one angle as a homeomorphism of `S` -/
noncomputable def rotH (θ : ℝ) : CS χ ≃ₜ CS χ where
  toFun := rot act θ
  invFun := rot act (-θ)
  left_inv s := by rw [← rot_add cs χ hF, neg_add_cancel, rot_zero cs χ hF]
  right_inv s := by rw [← rot_add cs χ hF, add_neg_cancel, rot_zero cs χ hF]
  continuous_toFun := (rot_cont cs χ hF).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (rot_cont cs χ hF).comp (continuous_const.prodMk continuous_id)

include hM hF in
/-- the rotation in one chart -/
theorem rot_loc (s : CS χ) (θ₀ : ℝ) {α : CLHALF.Idx χ} (hα : (rot act θ₀ s).1 ∈ Ut χ α) :
    ∀ᶠ θ in 𝓝 θ₀, wm χ α (rot act θ s).1 = Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) • wm χ α (rot act θ₀ s).1 := by
  have h3 : Continuous fun t : ℝ => rot act t s := (rot_cont cs χ hF).comp (continuous_id.prodMk continuous_const)
  have h2 : Loc (Ut χ) (wH cs χ hM) Complex.I Set.univ fun t : ℝ => (rot act t s).1 := by
    refine loc_of_deriv (Ut_open cs χ) (continuous_subtype_val.comp h3) (fun t => (CS_iff cs χ hM _).1 (rot act t s).2) fun t a ha => ?_
    have h4 := hF.deriv a ((t : ℂ) * Complex.I) s ha
    have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
      simpa using this
    exact h4.scomp t h5
  have h6 := loc_all (trans_eq cs χ hM) h2 (Set.mem_univ θ₀) hα
  rwa [nhdsWithin_univ] at h6

theorem im_exp (δ : ℝ) (a b : ℝ) : (Complex.exp (Complex.I * ((δ : ℝ) : ℂ)) * ((a : ℂ) + (b : ℂ) * Complex.I)).im = Real.sin δ * a + Real.cos δ * b := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_self]
  ring

include hM hF in
/-- the imaginary parts of the chart coordinates along the rotation, near a point with `y` in the cone of `c` -/
theorem rot_im (s : CS χ) (θ₀ : ℝ) {c : B → B →₀ ℝ} (hc : Lists χ c) {β : Finset B} (hα : (rot act θ₀ s).1 ∈ Ut χ (⟨c, hc⟩, β)) (hy : (rot act θ₀ s).1.2.1 ∈ TTD χ c) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ i, q (QGFan.op χ) c (rot act θ s).1.2.1 i =
      Real.sin (θ - θ₀) * q χ c (rot act θ₀ s).1.1.1 i + Real.cos (θ - θ₀) * q χ c (rot act θ₀ s).1.2.1 i := by
  filter_upwards [rot_loc cs χ hM hF s θ₀ hα] with θ h i
  have h1 := congrArg Complex.im (congrFun h i)
  rw [wm_cone cs χ hM hc β hy] at h1
  have h2 : (wm χ (⟨c, hc⟩, β) (rot act θ s).1 i).im = q (QGFan.op χ) c (rot act θ s).1.2.1 i := by simp [wm, cx]
  rw [h2] at h1
  rw [h1, Pi.smul_apply, smul_eq_mul]
  exact im_exp _ _ _

include hM hF in
/-- (B): just after a time where all coordinates at `c` are in the half-closed half-plane the curve is in the tube of `c` -/
theorem rot_right (s : CS χ) (θ₀ : ℝ) {c : B → B →₀ ℝ} (hc : Lists χ c)
    (h : ∀ i, 0 < q χ c (rot act θ₀ s).1.2.1 i ∨ q χ c (rot act θ₀ s).1.2.1 i = 0 ∧ 0 < q χ c (rot act θ₀ s).1.1.1 i) : ∀ᶠ θ in 𝓝[>] θ₀, (rot act θ s).1 ∈ Tube χ c := by
  have hy : (rot act θ₀ s).1.2.1 ∈ TTD χ c := cone_of_nonneg cs χ hM hc fun i => (h i).elim le_of_lt fun h => h.1.ge
  have hFp : Fp χ hc (rot act θ₀ s).1 := Fp_of_H cs χ hM hc fun i => (mem_Hhalf _ _).2 (h i)
  have h1 := rot_im cs χ hM hF s θ₀ hc (ix_mem cs χ hc hFp) hy
  have h2 : ∀ i, ∀ᶠ θ in 𝓝[>] θ₀, 0 < Real.sin (θ - θ₀) * q χ c (rot act θ₀ s).1.1.1 i + Real.cos (θ - θ₀) * q χ c (rot act θ₀ s).1.2.1 i := fun i => by
    rcases h i with h3 | ⟨h3, h4⟩
    · have hco : Continuous fun θ : ℝ => Real.sin (θ - θ₀) * q χ c (rot act θ₀ s).1.1.1 i + Real.cos (θ - θ₀) * q χ c (rot act θ₀ s).1.2.1 i := by fun_prop
      exact (hco.continuousAt.eventually (lt_mem_nhds (by simpa using h3))).filter_mono nhdsWithin_le_nhds
    · have h5 : ∀ᶠ θ in 𝓝[>] θ₀, θ < θ₀ + Real.pi := (gt_mem_nhds (by linarith [Real.pi_pos])).filter_mono nhdsWithin_le_nhds
      filter_upwards [h5, self_mem_nhdsWithin] with θ h6 h7
      have h7' : θ₀ < θ := h7
      rw [h3, mul_zero, add_zero]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) h4
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, eventually_all.2 h2] with θ h3 h4
  exact (tube_qb cs χ hM hc).2 fun i => by rw [h3 i]; exact h4 i

include hM hF in
/-- (C), the wall: exactly one coordinate at `c` is a positive real number -/
theorem rot_wall (s : CS χ) (θ₀ : ℝ) {c c' : B → B →₀ ℝ} {k : B} (hf : IsFlipAt χ c' c k) (h0 : q χ c (rot act θ₀ s).1.2.1 k = 0)
    (h1 : 0 < q χ c (rot act θ₀ s).1.1.1 k) (h2 : ∀ i, i ≠ k → 0 < q χ c (rot act θ₀ s).1.2.1 i) :
    AtOneWall χ c' c k (rot act θ₀ s).1 ∧ ∀ᶠ θ in 𝓝[<] θ₀, (rot act θ s).1 ∈ Tube χ c' := by
  have hc := hf.2.1
  have hc' := hf.1
  have h : ∀ i, 0 < q χ c (rot act θ₀ s).1.2.1 i ∨ q χ c (rot act θ₀ s).1.2.1 i = 0 ∧ 0 < q χ c (rot act θ₀ s).1.1.1 i := fun i => by
    by_cases hi : i = k
    · subst hi; exact Or.inr ⟨h0, h1⟩
    · exact Or.inl (h2 i hi)
  have hy : (rot act θ₀ s).1.2.1 ∈ TTD χ c := cone_of_nonneg cs χ hM hc fun i => (h i).elim le_of_lt fun h => h.1.ge
  have hFp : Fp χ hc (rot act θ₀ s).1 := Fp_of_H cs χ hM hc fun i => (mem_Hhalf _ _).2 (h i)
  have hx' : q χ c' (rot act θ₀ s).1.1.1 k = -q χ c (rot act θ₀ s).1.1.1 k := (mutq cs χ hM (flip_symm cs χ hf) (rot act θ₀ s).1.1.2).1
  have hy' : ∀ i, q χ c' (rot act θ₀ s).1.2.1 i = q χ c (rot act θ₀ s).1.2.1 i := fun i => by
    obtain ⟨e1, e2⟩ := mutq cs χ hM (flip_symm cs χ hf) (rot act θ₀ s).1.2.2
    by_cases hi : i = k
    · subst hi
      have e3 : q χ c' (rot act θ₀ s).1.2.1 i = -q χ c (rot act θ₀ s).1.2.1 i := e1
      rw [e3, h0, neg_zero]
    · have h0' : qC (GG cs χ c) (rot act θ₀ s).1.2.1 k = 0 := h0
      have e3 := (e2 i hi).1 h0'.ge
      rw [h0', mul_zero, add_zero] at e3
      exact e3
  have hcone' : (rot act θ₀ s).1.2.1 ∈ TTD χ c' := cone_of_nonneg cs χ hM hc' fun i => by
    rw [hy' i]; exact (h i).elim le_of_lt fun h => h.1.ge
  refine ⟨⟨hf, ⟨?_, ?_, fun i hi => ?_⟩, ⟨?_, ?_, fun i hi => ?_⟩, ?_⟩, ?_⟩
  · rw [wq_im, hy' k, h0]
  · rw [wq_re, hx']; linarith
  · rw [wq_im, hy' i]; exact h2 i hi
  · rw [wq_im, h0]
  · rw [wq_re]; exact h1
  · rw [wq_im]; exact h2 i hi
  · unfold wq
    rw [cx_mul, ← flip_neg cs χ hM hf (rot act θ₀ s).1.1.2 (by rw [hx']; linarith), ← flip_neg cs χ hM hf (rot act θ₀ s).1.2.2 (by rw [hy' k, h0])]
  · have e1 := rot_im cs χ hM hF s θ₀ hc (ix_mem cs χ hc hFp) hy
    have hk : ∀ᶠ θ in 𝓝[<] θ₀, 0 < q (QGFan.op χ) c' (rot act θ s).1.2.1 k := by
      have h5 : ∀ᶠ θ in 𝓝[<] θ₀, θ₀ - Real.pi < θ := (lt_mem_nhds (by linarith [Real.pi_pos])).filter_mono nhdsWithin_le_nhds
      filter_upwards [e1.filter_mono nhdsWithin_le_nhds, h5, self_mem_nhdsWithin] with θ h3 h6 h7
      have h7' : θ < θ₀ := h7
      have hf' : IsFlipAt (QGFan.op χ) c c' k := ⟨(lists_op cs χ).2 hc, (lists_op cs χ).2 hc', (flip_symm cs χ hf).2.2⟩
      have h8 : q (QGFan.op χ) c' (rot act θ s).1.2.1 k = -q (QGFan.op χ) c (rot act θ s).1.2.1 k := (mutq cs (QGFan.op χ) hM hf' ((TT_op cs χ).symm ▸ (rot act θ s).1.2.2)).1
      rw [h8, h3 k, h0, mul_zero, add_zero, ← neg_mul, ← Real.sin_neg]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) h1
    have hi : ∀ i, i ≠ k → ∀ᶠ θ in 𝓝[<] θ₀, 0 < q (QGFan.op χ) c' (rot act θ s).1.2.1 i := fun i hi => by
      have hco : Continuous fun θ : ℝ => q (QGFan.op χ) c' (rot act θ s).1.2.1 i :=
        (continuous_apply i).comp ((q_cont cs χ (QGFan.op χ) c').comp (continuous_snd.comp (continuous_subtype_val.comp ((rot_cont cs χ hF).comp (continuous_id.prodMk continuous_const)))))
      refine (hco.continuousAt.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
      show 0 < q (QGFan.op χ) c' (rot act θ₀ s).1.2.1 i
      have e3 : q (QGFan.op χ) c' (rot act θ₀ s).1.2.1 = q χ c' (rot act θ₀ s).1.2.1 := by rw [qb_own cs χ hM hc' hcone', q_own cs χ hM hc' hcone']
      rw [e3, hy' i]; exact h2 i hi
    have hall : ∀ᶠ θ in 𝓝[<] θ₀, ∀ i, 0 < q (QGFan.op χ) c' (rot act θ s).1.2.1 i := eventually_all.2 fun i => by
      by_cases h : i = k
      · rw [h]; exact hk
      · exact hi i h
    exact hall.mono fun θ hθ => (tube_qb cs χ hM hc').2 hθ

/-- at most one coordinate of `y` is zero at each cluster whose cone contains `y` -/
def AtMost (z : TT χ × TT χ) : Prop := ∀ c : B → B →₀ ℝ, Lists χ c → z.2.1 ∈ TTD χ c → ∀ i j, i ≠ j → q χ c z.2.1 i = 0 → q χ c z.2.1 j ≠ 0

/-- the good set: at no time are two coordinates zero -/
def GD (act : ℂ → CS χ → CS χ) : Set (CS χ) := {s | ∀ θ : ℝ, AtMost cs χ (rot act θ s).1}

include hM hF in
/-- the flow is periodic in the imaginary direction -/
theorem rot_quarter (s : CS χ) : (rot act (Real.pi / 2) s).1 = JH cs χ hM s.1 := by
  obtain ⟨act₀, h1, -, h3, -⟩ := flow_main cs χ hM (J_S cs χ hM)
  have : act = act₀ := flow_unique (w := wH cs χ hM) (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) hF h1
  subst this
  exact h3 s

include hM hF in
theorem rot_cur (s : CS χ) {a : B → B →₀ ℝ} (ha : Lists χ a) (h : Fp χ ha s.1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2)) : (rot act θ s).1 = cur cs χ hM ha s.1 θ := by
  obtain ⟨act₀, h1, -, -, h4⟩ := flow_main cs χ hM (J_S cs χ hM)
  have : act = act₀ := flow_unique (w := wH cs χ hM) (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) hF h1
  subst this
  exact h4 s a ha h θ hθ

include hM hF in
theorem rot_quarters (s : CS χ) (m : ℕ) : (rot act (m * (Real.pi / 2)) s).1 = ((JH cs χ hM).toEquiv ^ m : Equiv.Perm (TT χ × TT χ)) s.1 := by
  induction m with
  | zero => rw [Nat.cast_zero, zero_mul, rot_zero cs χ hF, pow_zero]; rfl
  | succ m ih =>
    have : ((m + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 + m * (Real.pi / 2) := by push_cast; ring
    rw [this, rot_add cs χ hF, rot_quarter cs χ hM hF, ih, pow_succ']; rfl

include hM hF in
theorem rot_period (s : CS χ) : rot act (((2 * (χ.order + 2) : ℕ) : ℝ) * (Real.pi / 2)) s = s := by
  refine Subtype.ext ?_
  rw [rot_quarters cs χ hM hF, J_2h cs χ hM]; rfl

/-- the finite set of quadratic forms for a quarter turn -/
def E0 : Set (TT χ × TT χ) := {z | ∀ (a d : {c : B → B →₀ ℝ // Lists χ c}) (p : {p : B × B // p.1 ≠ p.2}),
  dt (((Gm cs (QGFan.op χ) d.1 a.1).map ((↑) : ℝ → ℂ)).mulVec (wq χ a.1 z) p.1.1) (((Gm cs (QGFan.op χ) d.1 a.1).map ((↑) : ℝ → ℂ)).mulVec (wq χ a.1 z) p.1.2) ≠ 0}

include hM in
theorem E0_dense : IsOpen (E0 cs χ) ∧ Dense (E0 cs χ) := by
  have hfin : Finite {c : B → B →₀ ℝ // Lists χ c} := (lists_fin cs χ).to_subtype
  let H : {c : B → B →₀ ℝ // Lists χ c} × {c : B → B →₀ ℝ // Lists χ c} → (TT χ × TT χ) ≃ₜ (B → ℂ) := fun r =>
    (wqH cs χ hM r.1.2).trans (mEq (Gm_op' cs χ hM r.1.2 r.2.2) (Gm_op cs χ hM r.1.2 r.2.2)).toContinuousLinearEquiv.toHomeomorph
  let U : ({c : B → B →₀ ℝ // Lists χ c} × {c : B → B →₀ ℝ // Lists χ c}) × {p : B × B // p.1 ≠ p.2} → Set (TT χ × TT χ) := fun r => H r.1 ⁻¹' {w | dt (w r.2.1.1) (w r.2.1.2) ≠ 0}
  have hE : E0 cs χ = ⋂ r, U r := by
    ext z
    rw [Set.mem_iInter]
    exact ⟨fun h r => h r.1.1 r.1.2 r.2, fun h a d p => h ((a, d), p)⟩
  have hU : ∀ r, IsOpen (U r) := fun r => (dt_open _ _).preimage (H r.1).continuous
  have hd : ∀ r, Dense (U r) := fun r => (dt_dense r.2.2).preimage (H r.1).isOpenMap
  rw [hE]
  exact ⟨isOpen_iInter_of_finite hU, dense_fin hU hd⟩

include hM hF in
/-- on `E0` a quarter turn has at most one zero coordinate at each time -/
theorem E0_quarter {s : CS χ} (hs : s.1 ∈ E0 cs χ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2) : AtMost cs χ (rot act θ s).1 := by
  intro d hd hy i j hij hi hj
  obtain ⟨α, hα⟩ := (CS_iff cs χ hM _).1 s.2
  obtain ⟨a, ha, hFp⟩ := face cs χ hM hα
  have hr := rot_cur cs χ hM hF s ha hFp ⟨h0.le, h1⟩
  rw [hr] at hy hi hj
  have h5 := lem5 cs χ hM ha hd hFp.1 h0 h1 hy
  rw [cur_eq] at h5
  have h6 : wq χ d (cur cs χ hM ha s.1 θ) = Complex.exp (Complex.I * (θ : ℂ)) • ((Gm cs (QGFan.op χ) d a).map ((↑) : ℝ → ℂ)).mulVec (wq χ a s.1) := by
    refine mulc_inj (Gm_op' cs χ hM ha hd) ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mulc, Gm_op cs χ hM ha hd, map_onec, Matrix.one_mulVec]
    exact h5
  refine hs ⟨a, ha⟩ ⟨d, hd⟩ ⟨(i, j), hij⟩ (dt_zero θ ?_ ?_)
  · have h7 := congrArg Complex.im (congrFun h6 i)
    rw [wq_im, hi, Pi.smul_apply, smul_eq_mul] at h7
    exact h7.symm
  · have h7 := congrArg Complex.im (congrFun h6 j)
    rw [wq_im, hj, Pi.smul_apply, smul_eq_mul] at h7
    exact h7.symm

theorem CS_open (hM : IsIrreducible M) : IsOpen (CS χ) := by
  have : CS χ = ⋃ α, Ut χ α := by ext z; rw [Set.mem_iUnion]; exact CS_iff cs χ hM z
  rw [this]; exact isOpen_iUnion fun α => Ut_open cs χ α

include hM hF in
theorem GD_dense : Dense (GD cs χ act) := by
  let N := 2 * (χ.order + 2)
  have hN : 0 < N := by omega
  let V : Fin N → Set (CS χ) := fun m => rot act (m * (Real.pi / 2)) ⁻¹' (Subtype.val ⁻¹' E0 cs χ)
  have hV : ∀ m, IsOpen (V m) := fun m => ((E0_dense cs χ hM).1.preimage continuous_subtype_val).preimage (rotH cs χ hF (m * (Real.pi / 2))).continuous
  have hd : ∀ m, Dense (V m) := fun m => ((E0_dense cs χ hM).2.preimage (CS_open cs χ hM).isOpenMap_subtype_val).preimage (rotH cs χ hF (m * (Real.pi / 2))).isOpenMap
  refine (dense_fin hV hd).mono fun s hs θ => ?_
  rw [Set.mem_iInter] at hs
  have hq : (0 : ℝ) < Real.pi / 2 := by linarith [Real.pi_pos]
  let P : ℝ := (N : ℝ) * (Real.pi / 2)
  have hP : 0 < P := mul_pos (by exact_mod_cast hN) hq
  have per : ∀ (l : ℤ) (η : ℝ), rot act (η + l * P) s = rot act η s := by
    have p1 : ∀ η : ℝ, rot act (η + P) s = rot act η s := fun η => by rw [rot_add cs χ hF, rot_period cs χ hM hF]
    intro l
    induction l using Int.induction_on with
    | zero => intro η; simp
    | succ l ih => intro η; rw [← ih η, ← p1 (η + (l : ℤ) * P)]; congr 1; push_cast; ring
    | pred l ih => intro η; rw [← ih η, ← p1 (η + ((-(l : ℤ) - 1 : ℤ) : ℝ) * P)]; congr 1; push_cast; ring
  obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ioc hP θ 0
  rw [zero_add, zsmul_eq_mul] at hl
  rw [← per l θ]
  set η := θ + l * P
  have hc1 : 0 < ⌈η / (Real.pi / 2)⌉₊ := Nat.ceil_pos.2 (div_pos hl.1 hq)
  have hc2 : ⌈η / (Real.pi / 2)⌉₊ ≤ N := Nat.ceil_le.2 ((div_le_iff₀ hq).2 hl.2)
  have hc3 := Nat.le_ceil (η / (Real.pi / 2))
  have hc4 := Nat.ceil_lt_add_one (div_pos hl.1 hq).le
  obtain ⟨m, hm⟩ : ∃ m, ⌈η / (Real.pi / 2)⌉₊ = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc1).symm⟩
  rw [hm] at hc2 hc3 hc4
  push_cast at hc3 hc4
  have h1 : 0 < η - m * (Real.pi / 2) := by
    have : (m : ℝ) < η / (Real.pi / 2) := by linarith
    have := (lt_div_iff₀ hq).1 this
    linarith
  have h2 : η - m * (Real.pi / 2) ≤ Real.pi / 2 := by
    have := (div_le_iff₀ hq).1 hc3
    linarith
  have h3 := E0_quarter cs χ hM hF (s := rot act (m * (Real.pi / 2)) s) (hs ⟨m, by omega⟩) h1 h2
  rwa [← rot_add cs χ hF, sub_add_cancel] at h3

include hM hF in
theorem GD_cross {s : CS χ} (hs : s ∈ GD cs χ act) (θ₀ : ℝ) : (∃ c : B → B →₀ ℝ, Lists χ c ∧ ∀ᶠ θ in 𝓝 θ₀, (rot act θ s).1 ∈ Tube χ c) ∨
    ∃ (c c' : B → B →₀ ℝ) (k : B), AtOneWall χ c c' k (rot act θ₀ s).1 ∧ (∀ᶠ θ in 𝓝[<] θ₀, (rot act θ s).1 ∈ Tube χ c) ∧ ∀ᶠ θ in 𝓝[>] θ₀, (rot act θ s).1 ∈ Tube χ c' := by
  obtain ⟨c, hc, h⟩ := (rot act θ₀ s).2
  have h1 : ∀ i, 0 < q χ c (rot act θ₀ s).1.2.1 i ∨ q χ c (rot act θ₀ s).1.2.1 i = 0 ∧ 0 < q χ c (rot act θ₀ s).1.1.1 i := fun i => (mem_Hhalf _ _).1 (h i)
  have hy : (rot act θ₀ s).1.2.1 ∈ TTD χ c := cone_of_nonneg cs χ hM hc fun i => (h1 i).elim le_of_lt fun h => h.1.ge
  by_cases hk : ∃ k, q χ c (rot act θ₀ s).1.2.1 k = 0
  · obtain ⟨k, hk⟩ := hk
    obtain ⟨c', hf⟩ := flip_exists cs χ hM hc k
    have h3 := rot_wall cs χ hM hF s θ₀ (flip_symm cs χ hf) hk ((h1 k).resolve_left (by rw [hk]; exact lt_irrefl _)).2 fun i hi =>
      (h1 i).resolve_right fun h4 => hs θ₀ c hc hy k i hi.symm hk h4.1
    exact Or.inr ⟨c', c, k, h3.1, h3.2, rot_right cs χ hM hF s θ₀ hc h1⟩
  · push Not at hk
    have h3 : (rot act θ₀ s).1 ∈ Tube χ c := (mem_Tube cs χ).2 fun i => (h1 i).resolve_right fun h4 => hk i h4.1
    have hco : Continuous fun θ : ℝ => (rot act θ s).1 := continuous_subtype_val.comp ((rot_cont cs χ hF).comp (continuous_id.prodMk continuous_const))
    exact Or.inl ⟨c, hc, hco.continuousAt.eventually ((tube_open cs χ c).mem_nhds h3)⟩

end Rot

end ONECLUSTER
