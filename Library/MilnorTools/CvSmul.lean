/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConeOfCone
public import Library.MilnorTools.PlanCloses

@[expose] public section

/-!
# Values of an equivariant map at the vertices, for even level

HAND PROOF. (1) `nondeg`: a vector orthogonal to all simple roots is `0`, because the form is positive definite. (2) `q_om`: let `ω_j` be a fundamental weight.
The value `q(ω_j)` is real. For `i ≠ j` the reflection `s_i` fixes `ω_j`, so by equivariance `q(ω_j)` is orthogonal to `α_i`. Hence `q(ω_j) = c ω_j`. The sign
condition on the open chamber passes to the limit along `ω_j + δ ∑ ω_i` with `δ → 0`, so `c` has the prescribed weak sign; the growth bound gives `c ≠ 0`. (3)
`r1_cl`: the first part of a vertex at time `t` is `exp(π i m t / (m h + 2))` times its vector. (4) `rayq`: `q` is homogeneous of degree `(m/2) h + 1`, so the
factor of (3) becomes `(-1)^((m/2) t)`. This is the sign in (2), so the value of `q` is a positive multiple of the vector of the vertex. (5) `r1_inj`: if the
first parts of two vertices are positive multiples of one another, then the two rays of the fan are equal, and so are the vertices.

FIDELITY. Support file. It states no printed result of the paper.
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

section Ray

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable {Q : (B → ℂ) → B → ℂ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

theorem rc_cv (u : B →₀ ℝ) : rc (fun j => u j) = cv u := rfl

theorem cv_smul' (r : ℝ) (v : B →₀ ℝ) : cv (r • v) = (r : ℂ) • cv v := by funext i; simp [cv]

theorem cv_add' (u v : B →₀ ℝ) : cv (u + v) = cv u + cv v := by funext i; simp [cv]

theorem wC_cv (g : W) (v : B →₀ ℝ) : wC cs g (cv v) = cv (ρ cs g v) := by
  have h0 : v = ∑ i, v i • (simpleRoot i : B →₀ ℝ) := by ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
  have h : ρ cs g v = ∑ i, v i • ρ cs g (simpleRoot i) := by
    conv_lhs => rw [h0]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h]
  funext k
  simp only [wC, cv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_apply']
  push_cast
  exact Finset.sum_congr rfl fun i _ => by simp

theorem wC_smul (g : W) (c : ℂ) (z : B → ℂ) : wC cs g (c • z) = c • wC cs g z := by
  unfold wC; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_assoc]

include cs in
theorem ip_om (v : B →₀ ℝ) (j : B) : ip M v (ω j) = v j := by
  have h := HXE1Aux.weight_pair cs j v
  unfold E1.formP at h
  rw [ip_symm, ip_gf]; linarith

include cs in
theorem gf_om (i j : B) : F16.CoxeterMatrix.geometricForm M (simpleRoot i) (ω j) = if i = j then 1 / 2 else 0 := by
  have h := ip_om (cs := cs) (simpleRoot i) j
  rw [ip_gf, show (simpleRoot i : B →₀ ℝ) j = if i = j then 1 else 0 by simp [simpleRoot, Finsupp.single_apply]] at h
  split_ifs with hij
  · rw [if_pos hij] at h; linarith
  · rw [if_neg hij] at h; linarith

include cs in
/-- a vector that is orthogonal to all simple roots is zero -/
theorem nondeg {u : B →₀ ℝ} (h : ∀ i, F16.CoxeterMatrix.geometricForm M (simpleRoot i) u = 0) : u = 0 := by
  by_contra hu
  have h1 := ip_pos cs hu
  have h0 : u = ∑ i, u i • (simpleRoot i : B →₀ ℝ) := by ext j; rw [Finset.sum_apply']; simp [simpleRoot, Finsupp.single_apply]
  have key : ∀ w, ip M u w = ∑ i, u i * ip M (simpleRoot i) w := fun w => by
    conv_lhs => rw [h0]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have : ip M u u = 0 := by
    rw [key]
    exact Finset.sum_eq_zero fun i _ => by rw [ip_gf, h i]; simp
  linarith

include cs in
theorem om_ne (j : B) : ω j ≠ 0 := fun h => by
  have := gf_om (cs := cs) j j
  rw [h, map_zero, if_pos rfl] at this; norm_num at this

/-- **the value at the fundamental weight**: `Q(ω_j) = c ω_j` with `ε_j c > 0` -/
theorem q_om (hQ : IsQ cs χ m Q) (j : B) : ∃ c : ℝ, 0 < ep χ m j * c ∧ Q (cv (ω j)) = (c : ℂ) • cv (ω j) := by
  set z := cv (ω j) with hz
  obtain ⟨u, hu⟩ : ∃ u : B →₀ ℝ, Q z = cv u := by
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => (Q z i).re, funext fun i => ?_⟩
    have h1 := congrFun (hQ.real z) i
    rw [show (fun i => (starRingEnd ℂ) (z i)) = z from funext fun i => Complex.conj_ofReal _] at h1
    exact (Complex.conj_eq_iff_re.1 h1.symm).symm
  have h2 : ∀ i, i ≠ j → F16.CoxeterMatrix.geometricForm M (simpleRoot i) u = 0 := by
    intro i hij
    have h3 := hQ.equi (cs.simple i) z
    rw [hu, hz, wC_cv, wC_cv, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, gf_om (cs := cs), if_neg hij, mul_zero, zero_smul, sub_zero, ← hz, hu] at h3
    have h4 := congrArg (pr M (simpleRoot i)) h3
    rw [CLSOL.pr_cv, CLSOL.pr_cv, map_sub, map_smul, F16.Glue.geometricForm_simpleRoot_self] at h4
    have h5 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) u = F16.CoxeterMatrix.geometricForm M (simpleRoot i) u - (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) u) • 1 := by exact_mod_cast h4
    simp only [smul_eq_mul, mul_one] at h5; linarith
  set a := F16.CoxeterMatrix.geometricForm M (simpleRoot j) u with ha
  have h6 : u = (2 * a) • ω j := by
    rw [← sub_eq_zero]
    refine nondeg (cs := cs) fun i => ?_
    rw [map_sub, map_smul, gf_om (cs := cs)]
    split_ifs with h
    · rw [h, ← ha]; simp only [smul_eq_mul]; ring
    · rw [h2 i h]; simp
  have hQz : Q z = ((2 * a : ℝ) : ℂ) • z := by rw [hu, h6, cv_smul']
  refine ⟨2 * a, ?_, hQz⟩
  let s : B →₀ ℝ := ∑ i, ω i
  have h7 : ∀ δ : ℝ, 0 < δ → 0 < ep χ m j * (pr M (simpleRoot j) (Q (cv (ω j) + (δ : ℂ) • cv s))).re := by
    intro δ hδ
    refine hQ.chm _ ⟨fun i => (ω j + δ • s) i, by rw [rc_cv, cv_add', cv_smul'], fun i => ?_⟩ j
    rw [rc_cv, CLSOL.pr_cv, Complex.ofReal_re, map_add, map_smul]
    have h8 : F16.CoxeterMatrix.geometricForm M (simpleRoot i) s = 1 / 2 := by
      simp only [s, map_sum, gf_om (cs := cs)]; simp
    rw [h8, gf_om (cs := cs)]
    split_ifs <;> simp only [smul_eq_mul] <;> positivity
  have hc : Continuous Q := continuous_iff_continuousAt.2 fun z => (hQ.ana z).continuousAt
  have h9 : 0 ≤ ep χ m j * (pr M (simpleRoot j) (Q z)).re := by
    have hcont : Continuous fun δ : ℝ => ep χ m j * (pr M (simpleRoot j) (Q (cv (ω j) + (δ : ℂ) • cv s))).re :=
      continuous_const.mul (Complex.continuous_re.comp ((pr M (simpleRoot j)).continuous.comp (hc.comp (by fun_prop))))
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at ht
    exact ge_of_tendsto ht (by filter_upwards [self_mem_nhdsWithin] with δ hδ using (h7 δ hδ).le)
  rw [hu, CLSOL.pr_cv, Complex.ofReal_re, ← ha] at h9
  have hne : a ≠ 0 := by
    intro h0
    obtain ⟨δ, hδ, hg⟩ := hQ.grow
    have h10 := hg z
    rw [hQz, h0, mul_zero, Complex.ofReal_zero, zero_smul, norm_zero] at h10
    have hzn : 0 < ‖z‖ := by
      rw [norm_pos_iff]; intro h
      refine om_ne (cs := cs) j (Finsupp.ext fun i => ?_)
      have := congrFun h i
      simpa [hz, cv] using this
    have := mul_pos hδ (pow_pos hzn (deg χ m)); linarith
  have hep : ep χ m j ≠ 0 := by unfold ep; split_ifs <;> positivity
  have : 0 < ep χ m j * a := lt_of_le_of_ne h9 (mul_ne_zero hep hne).symm
  linarith

/-- `r_1([x; y]) = e^(πi m t/(mh + 2)) y` -/
theorem r1_cl (x : ℤ × B) (y : B →₀ ℝ) : r1 cs χ m (cl χ st m x y) = Complex.exp (((Real.pi * ((m : ℝ) * (x.1 : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) • cv y := by
  unfold r1
  rw [rv_cl]
  unfold rr ROTCM.rotL
  funext i
  change (((Real.cos _ * y i - Real.sin _ * (0 : B →₀ ℝ) i : ℝ)) : ℂ) + (((Real.sin _ * y i + Real.cos _ * (0 : B →₀ ℝ) i : ℝ)) : ℂ) * Complex.I = _
  rw [Pi.smul_apply, smul_eq_mul, Complex.exp_mul_I]
  simp only [cv, Finsupp.coe_zero, Pi.zero_apply, mul_zero, sub_zero, add_zero, Bool.false_eq_true, if_false]
  push_cast; ring

include hm in
/-- **THE VALUE AT A VERTEX**: `Q(r_1(v))` is a positive multiple of the vector of `v` -/
theorem rayq (he : Even m) (hQ : IsQ cs χ m Q) {x : ℤ × B} (hx : IsPl χ x) (g : W) : ∃ t : ℝ, 0 < t ∧ Q (r1 cs χ m (cl χ st m x (ρ cs g (lv χ x)))) = (t : ℂ) • cv (ρ cs g (lv χ x)) := by
  obtain ⟨c, hc, h⟩ := q_om χ hQ x.2
  refine ⟨_, hc, ?_⟩
  rw [r1_cl, hQ.hom]
  have h1 : Q (cv (ρ cs g (lv χ x))) = (c : ℂ) • cv (ρ cs g (lv χ x)) := by
    unfold lv
    rw [← wC_cv, ← wC_cv, hQ.equi, hQ.equi, h, wC_smul, wC_smul]
  rw [h1, smul_smul]
  congr 1
  rw [Complex.ofReal_mul]
  congr 1
  obtain ⟨p, rfl⟩ := he
  have h2 : deg χ (p + p) = p * χ.order + 1 := by unfold deg; congr 2; omega
  rw [h2, ← Complex.exp_nat_mul]
  have h3 : ((p * χ.order + 1 : ℕ) : ℂ) * (((Real.pi * (((p + p : ℕ) : ℝ) * (x.1 : ℝ)) / (((p + p : ℕ) : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) = ((p * x.1 : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    have : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
    push_cast
    rw [show ((p : ℂ) + p) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
    field_simp; ring
  rw [h3, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have h4 : (p + p) / 2 = p := by omega
  unfold ep; rw [h4, hx]
  by_cases h5 : x.1 % 2 = 1
  · rw [if_pos (by simpa using h5)]
    obtain ⟨q, hq⟩ : ∃ q, x.1 = 2 * q + 1 := ⟨x.1 / 2, by omega⟩
    rw [hq, show (p : ℤ) * (2 * q + 1) = 2 * (p * q) + p by ring, zpow_add₀ (by norm_num), zpow_mul]; simp
  · rw [if_neg (by simpa using h5)]
    obtain ⟨q, hq⟩ : ∃ q, x.1 = 2 * q := ⟨x.1 / 2, by omega⟩
    rw [hq, show (p : ℤ) * (2 * q) = 2 * (p * q) by ring, zpow_mul]; simp

include hM hm in
/-- **DIFFERENT VERTICES, DIFFERENT RAYS** -/
theorem r1_inj (he : Even m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {v v' : Vx B} (hv : v ∈ Vtx χ st m) (hv' : v' ∈ Vtx χ st m) {c : ℝ} (hc : 0 < c)
    (h : r1 cs χ m v = (c : ℂ) • r1 cs χ m v') : v = v' := by
  have hm2 : 2 ≤ m := by obtain ⟨p, rfl⟩ := he; omega
  obtain ⟨p, hp, -⟩ := ((VIII11M.unitProof_VIII11M cs hM χ m hm2).2 st hst).1.1
  have hp' : ∀ a ∈ FUSS.labelsM cs m, VIII11M.PlOf χ m a (p a) := fun a ha => (hp a ha).1
  obtain ⟨a, ha, rfl⟩ := (Th_bij hM χ hm hst hp').2.2 hv
  obtain ⟨a', ha', rfl⟩ := (Th_bij hM χ hm hst hp').2.2 hv'
  have h1 : rv χ m false (Th χ st m p a) = c • rv χ m false (Th χ st m p a') := by
    refine (toVC cs).injective ?_
    rw [map_smul]
    change _ = ((c • (toVC cs (rv χ m false (Th χ st m p a'))).1, c • (toVC cs (rv χ m false (Th χ st m p a'))).2) : (B → ℝ) × (B → ℝ))
    have h2 : ∀ i, vc cs (toVC cs (rv χ m false (Th χ st m p a))) i = (c : ℂ) * vc cs (toVC cs (rv χ m false (Th χ st m p a'))) i := fun i => congrFun h i
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h3 := congrArg Complex.re (h2 i); simp only [vc, cx, Complex.re_ofReal_mul] at h3; simpa using h3
    · have h3 := congrArg Complex.im (h2 i); simp only [vc, cx, Complex.im_ofReal_mul] at h3; simpa using h3
  rw [VIII11J.rv_Th hM χ hst hm hp' false ha, VIII11J.rv_Th hM χ hst hm hp' false ha', ← VIII11J.ray_rp hM χ hm2 false ha, ← VIII11J.ray_rp hM χ hm2 false ha'] at h1
  rw [(((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm).2.1 a ha false).2 a' ha' false c hc h1).2]

end Ray

end EVEN

end
