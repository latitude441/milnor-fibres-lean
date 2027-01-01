/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.SlackOne
public import Library.MilnorTools.DetOneSubSmul

@[expose] public section

/-!
# Clusters of level `m` as periodic sets of places: links, matrices, cones and symmetries

Setting. A place `x = (t, i)` has a root `d_x` and a weight `l_x`; `γ` is the Coxeter element, `L = mh + 2`, and `sh_m` moves a place by the time `L`, with the change `(-1)^m γ` of the vectors. An `m`-label is an orbit of `sh_m`. `⟨y | x⟩ = (d_y, l_x)`. A facet over a cluster `C` has vectors `y_a = f_s l_a` for the lifts `a` in the window at `s`. Two facets are linked if each pair of their vertices is linked.

HAND PROOF of `unitProof_VIII11M` (`m ≥ 2`).
1. (`dl`, `e1`, `e3`, `e4`, `bk_sh`) `d_x = l_x - γ l_x`, and the brackets do not change under `sh_m`, up to the sign when one place moves. So compatibility can be read in one window (`Cp_win`).
2. (`coef_hi`, `coef_lo`, `d_li`, `l_li`, `ext_Z`, `cl_card`; Lemma 11.3) The matrix of the brackets of compatible places in a window is triangular with `1` on the diagonal. So the `d_a` and the `l_a` are independent. Each compatible set extends to one of `n` places, and a cluster has `n` places in each window. The places in the first window are the `m`-labels (`lab_ex`, `pl_lab`, `lab_cpt`).
3. (`Cs_fix`, `Cs_step`, `fac_step`, `fct_ex`, `fct_uniq`, `Th_bij`, `Th_fct`; Lemma 11.4) The product `C_s` of the reflections of the places of `C` at the time `s` fixes the other weights of the window and undoes `γ` on those at `s`. So `f_(s+1) = f_s C_s` gives the same facet from the next window. The facet determines `C`, the vectors and the `f_s`. This identifies the complex with the complex of level `m`.
4. (`lk_ml1`, `ml2`, `lk_of`; Lemma 11.6) The facets are linked if and only if `⟨a | b⟩ = 0` for `h + 1 ≤ t_b - t_a ≤ L - 1` and `y'_b = f_s l_b` with `s = t_b - L + 1`. The equation holds because both sides have the same pairings with the basis `y_a`.
5. (`G_vec`, `K_inv`, `G_inv`, `tb_basis`, `GK_one`; Lemma 11.7) Write `d_b = ∑ G_ab d_a` in the window that ends at `b`, and `d_a = ∑ K_ba d_b` in the window that starts at `a`. The coefficients are `0` unless `0 ≤ t_b - t_a ≤ h`. So one relation put in the other stays in a window, where the places are independent. So `G` and `K` are inverse, also for the formal vectors `ã`. As `1 - γ` is injective, the same coefficients hold for the `l` and the `y`.
6. (`pr_ex`, `pr_un`, `det_idq`, `gallery_q`, `mchar`; Proposition 11.8) For each `s` the formal space is the direct sum of the span of the `b̃` before `s`, the cut space `𝒱_s` and the span of the `ã` from `s` on. `Up` and `Dn` are the projections to the next and the last cut space. In block matrices of the two bases, inverse to each other, the determinant of `(([E] + q[E - 1]) G)` becomes `det G` times the determinant of `μ + q - Up - Dn - q Up Dn` on the quotient of the cut spaces by the shift. The identity is proved for `μ = w + w⁻¹`, `0 < w < 1`, and it is one of polynomials in `μ`.
7. (`Gm_lcM`, `transp`; Theorem 11.16, Lemma 11.21, Proposition 11.23) In the first window the data are two lists and a linking element in the sense of three theorems on such lists, which other files prove. These theorems give the sign of the determinant of `(sin((m(E_ab - 1) + 1)π/L) G_ab)`, one sign in each row of `K`, and the statement on the real points of a cone. The change from the lifts to the first window multiplies by `(-1)^m`, and the sine changes by the same sign.
8. (`col_eq`, `rf_mat`, `det_sign`, `rf_basis`; Corollary 11.17) In the real basis `u_a`, `i u_a` of `V ⊗ ℂ`, with `u_a` the vectors of `A`, the vectors of the linked `A'` have the imaginary parts `sin((m(E_ab - 1) + 1)π/L) G_ab`. So the determinant of the `2n` vectors is, up to a constant that depends only on `A`, the determinant of step 7. So they are a basis, with the sign of `det G`.
9. (`faces`, `tau_simp`, `tau_faces`; 11.18) So the cone of a linked pair is simplicial, and its faces are the cones on subsets.
10. (`Rm_cl`, `S1_cl`, `S2_cl`, `lk_R`, `lk_S`, `lk_W`, `aut_gen`, `ze_tau`, `cj_tau`; Lemma 11.19) `R`, `S₁`, `S₂` move the places by `-h` or reverse the time. The brackets keep their values. So these maps are automorphisms and keep links, and the multiplication by `ζ`, the complex conjugation and `W` permute the cones.

FIDELITY. The numbers 11.3 to 11.23 only name the parts of the statement. `UNIT_VIII11M` states these results for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2`. A cluster is the set of all lifts of its labels, `V ⊗ ℂ` is `V × V`, and the entries of the matrices are taken for lifts with `0 ≤ t_b - t_a ≤ L - 1`. For the paper the file is a support file and states no numbered result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

namespace VIII11M

open F1 F16 FUSSPL

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The printed inner product `⟨u, v⟩`, with `⟨α, α⟩ = 2` for the roots. -/
noncomputable def ip (M : CoxeterMatrix B) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ := (2 : ℝ) • F16.CoxeterMatrix.geometricForm M

/-- The printed bracket `⟨y | x⟩ = ⟨d_y, l_x⟩` of two places. -/
noncomputable def bk (χ : Bicolouring cs) (y x : ℤ × B) : ℝ := ip M (dv χ y) (lv χ x)

/-- `L = mh + 2`. -/
noncomputable def Lp (χ : Bicolouring cs) (m : ℕ) : ℤ := (m : ℤ) * χ.order + 2

/-- `x` and `y` are lifts of one `m`-label: they are in one orbit of `sh_m`. -/
def SL (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x y : ℤ × B) : Prop := ∃ k : ℤ, y = shk χ st m k x

/-- The `m`-labels of `x` and `y` are compatible: `⟨y' | x'⟩ = 0` for the lifts `x'` of one and `y'` of the other with `0 ≤ t_x' - t_y' ≤ L - 1`. -/
def Cp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x y : ℤ × B) : Prop :=
  ∀ x' y', SL χ st m x x' → SL χ st m y y' → 0 ≤ x'.1 - y'.1 → x'.1 - y'.1 ≤ Lp χ m - 1 → bk χ y' x' = 0

/-- `C` is the set of all lifts of a set of pairwise compatible `m`-labels. -/
structure IsPC (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop where
  pl : ∀ x ∈ C, IsPl χ x
  sh : ∀ x ∈ C, ∀ k : ℤ, shk χ st m k x ∈ C
  cp : ∀ x ∈ C, ∀ y ∈ C, ¬ SL χ st m x y → Cp χ st m x y

/-- An `m`-CLUSTER (as the set of its lifts): a maximal set of pairwise compatible `m`-labels. -/
def IsCl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop := Maximal (IsPC χ st m) C

open Classical in
/-- The lifts of `C` in the window `[s, s + L - 1]`. -/
noncomputable def Wn (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (s : ℤ) : Finset (ℤ × B) :=
  (Finset.Icc s (s + Lp χ m - 1) ×ˢ (Finset.univ : Finset B)).filter fun x => x ∈ C

end Defs

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

section Basic

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

theorem ip_symm (u v : V) : ip M u v = ip M v u := by
  unfold ip; simp only [LinearMap.smul_apply]; rw [F16.Glue.geometricForm_comm]

theorem ip_gf (u v : V) : ip M u v = 2 * F16.CoxeterMatrix.geometricForm M u v := rfl

theorem ip_rho (w : W) (u v : V) : ip M (ρ cs w u) (ρ cs w v) = ip M u v := by
  rw [ip_gf, ip_gf, F16.Glue.geometricForm_geometricRepresentation]

theorem rho_mul (a b : W) (v : V) : ρ cs (a * b) v = ρ cs a (ρ cs b v) := F16.Glue.geometricRepresentation_mul_apply cs a b v

theorem rho_one (v : V) : ρ cs 1 v = v := F16.Glue.geometricRepresentation_one_apply cs v

theorem rho_inv (a : W) (v : V) : ρ cs a⁻¹ (ρ cs a v) = v := by rw [← rho_mul, inv_mul_cancel, rho_one]

theorem rho_inv' (a : W) (v : V) : ρ cs a (ρ cs a⁻¹ v) = v := by rw [← rho_mul, mul_inv_cancel, rho_one]

theorem rho_simple (i : B) (v : V) : ρ cs (cs.simple i) v = v - ip M (simpleRoot i) v • simpleRoot i := by
  rw [F16.Glue.geometricRepresentation_simple_apply, ip_gf]

include cs in
theorem ip_pos {v : V} (hv : v ≠ 0) : 0 < ip M v v := by
  rw [ip_gf]; exact mul_pos two_pos (F37.Glue.geometricForm_pos cs v hv)

include cs in
theorem ip_ext {u v : V} (h : ∀ w, ip M u w = ip M v w) : u = v := by
  by_contra hne
  have h1 := ip_pos cs (sub_ne_zero.2 hne)
  have h2 : ip M (u - v) (u - v) = 0 := by rw [map_sub (ip M) u v, LinearMap.sub_apply, h, sub_self]
  exact absurd h1 (by rw [h2]; exact lt_irrefl _)

variable {cs} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
  (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

include hM in
theorem ord_pos : 0 < χ.order := by
  have := P1MK.hh_pos (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM)
  rwa [FUSSRAY.hh_order (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl] at this

include hM in
theorem L_pos : 0 < LL := by unfold Lp; positivity

include hM hst in
theorem st_pe : st = HXR3EVENAux.pe (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) := by
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  have hχ : Q.chi = P1MKB.swapC χ := rfl
  funext i
  have h := FZ_h Q 0
  rw [zero_add, show FZ Q 0 = 1 by unfold FZ; simp, one_mul] at h
  have h2 := HXR3EVENAux.pe_spec Q i
  rw [HXR3EVENAux.eo_apply] at h2
  have h3 := hst i
  rw [Fw_eq Q (χ := χ) hχ, ← FUSSRAY.hh_order Q (χ := χ) hχ, h] at h3
  have h4 : simpleRoot (st i) = (simpleRoot (HXR3EVENAux.pe Q i) : V) := by
    have h5 := h3.symm.trans (neg_eq_iff_eq_neg.1 h2)
    exact neg_injective h5
  exact HXT190.simpleRoot_inj h4

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

include hM hst in
theorem shk_Q (k : ℤ) (x : ℤ × B) : shk χ st m k x = shQ QQ m k x := by
  rw [st_pe hM χ hst]; exact shk_eq QQ (χ := χ) rfl k x

include hM hst in
theorem sh_sh' (a b : ℤ) (x : ℤ × B) : shk χ st m a (shk χ st m b x) = shk χ st m (a + b) x := by
  simp only [shk_Q hM χ hst]; exact sh_sh QQ a b x

omit [DecidableEq B] [Finite W] in
theorem sh_zero' (x : ℤ × B) : shk χ st m 0 x = x := by unfold shk; exact Prod.ext (by simp) (by simp)

omit [DecidableEq B] [Finite W] in
theorem sh_fst' (k : ℤ) (x : ℤ × B) : (shk χ st m k x).1 = x.1 + k * LL := rfl

include hM hst in
theorem sh_pl' {x : ℤ × B} (hx : IsPl χ x) (k : ℤ) : IsPl χ (shk χ st m k x) := by
  rw [shk_Q hM χ hst]; exact (Pl_iff QQ (χ := χ) rfl _).2 (sh_pl QQ ((Pl_iff QQ (χ := χ) rfl _).1 hx) k)

include hM in
theorem gg_Q (k : ℤ) (y : V) : ρ cs (gg ^ k) y = HXRF.grp QQ (((QQ).chi.prod true * (QQ).chi.prod false) ^ k) y := by
  rw [pr_K QQ (χ := χ) rfl, pr_J QQ (χ := χ) rfl]; rfl

include hM hst hm in
theorem lv_sh (k : ℤ) (x : ℤ × B) : lv χ (shk χ st m k x) = sgv (m * k) (ρ cs (gg ^ k) (lv χ x)) := by
  rw [shk_Q hM χ hst, lv_eq QQ (χ := χ) rfl hm, lv_eq QQ (χ := χ) rfl hm, gg_Q hM χ]; exact sh_l QQ k x

include hM hst in
theorem dv_sh (k : ℤ) (x : ℤ × B) : dv χ (shk χ st m k x) = sgv (m * k) (ρ cs (gg ^ k) (dv χ x)) := by
  rw [shk_Q hM χ hst, dv_eq QQ (χ := χ) rfl, dv_eq QQ (χ := χ) rfl, gg_Q hM χ]; exact sh_d QQ k x

include hM in
theorem dl {x : ℤ × B} (hx : IsPl χ x) : dv χ x = lv χ x - ρ cs gg (lv χ x) := by
  have h := d_l QQ ((Pl_iff QQ (χ := χ) rfl _).1 hx)
  rw [l_gam] at h
  have h2 := gg_Q hM χ 1 (lv χ x)
  rw [zpow_one, zpow_one] at h2
  rw [h2, dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl]; exact h

include hM in
theorem e3 {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) : ip M (dv χ y) (ρ cs gg (lv χ x)) = -bk χ x y := by
  have h := pairQ QQ ((Pl_iff QQ (χ := χ) rfl _).1 hx) ((Pl_iff QQ (χ := χ) rfl _).1 hy)
  rw [l_gam] at h
  have h2 := gg_Q hM χ 1 (lv χ x)
  rw [zpow_one, zpow_one] at h2
  unfold bk
  rw [h2, dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl, dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl]
  rw [ip_gf, ip_gf, ← mul_neg]; exact congrArg _ h

include hM in
theorem e1 {x y : ℤ × B} (h : x.1 = y.1) : bk χ y x = if y = x then 1 else 0 := by
  unfold bk
  rw [dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl]
  obtain ⟨t, i⟩ := x
  obtain ⟨t', j⟩ := y
  obtain rfl : t = t' := h
  have h1 := (ip_rho cs (FZ QQ t) (simpleRoot j) (FUSSRAY.om QQ i))
  refine h1.trans ?_
  have h2 := FUSSRAY.bf_om QQ j i
  rw [ip_gf]
  refine (congrArg (fun z => 2 * z) h2).trans ?_
  by_cases hij : j = i
  · subst hij; simp
  · have h3 : ¬ ((t, j) = (t, i)) := fun h => hij (Prod.ext_iff.1 h).2
    rw [if_neg h3]
    have : (if j = i then (1 : ℝ) / 2 else 0) = 0 := if_neg hij
    simp only [this, mul_zero]

/-- the sign `(-1)^n` -/
noncomputable def sg (n : ℤ) : ℝ := if Even n then 1 else -1

theorem sg_sq (n : ℤ) : sg n * sg n = 1 := by unfold sg; split_ifs <;> norm_num

theorem sg_ne (n : ℤ) : sg n ≠ 0 := by unfold sg; split_ifs <;> norm_num

theorem sgv_sg {B : Type} (n : ℤ) (y : B →₀ ℝ) : sgv n y = sg n • y := by unfold sgv sg; split_ifs <;> simp

theorem sg_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  have := Int.even_add (m := a) (n := b)
  unfold sg; by_cases h : Even a <;> by_cases h' : Even b <;> simp [h, h', this]

omit [DecidableEq B] [Finite W] in
theorem SL_refl (x : ℤ × B) : SL χ st m x x := ⟨0, (sh_zero' χ x).symm⟩

include hM hst in
theorem SL_symm {x y : ℤ × B} (h : SL χ st m x y) : SL χ st m y x := by
  obtain ⟨k, rfl⟩ := h; exact ⟨-k, by rw [sh_sh' hM χ hst, neg_add_cancel, sh_zero']⟩

include hM hst in
theorem SL_trans {x y z : ℤ × B} (h : SL χ st m x y) (h' : SL χ st m y z) : SL χ st m x z := by
  obtain ⟨k, rfl⟩ := h; obtain ⟨j, rfl⟩ := h'; exact ⟨j + k, by rw [sh_sh' hM χ hst]⟩

include hM in
/-- two lifts of one `m`-label in one window are equal -/
theorem SL_win {x y : ℤ × B} (h : SL χ st m x y) (h1 : y.1 - x.1 < LL) (h2 : x.1 - y.1 < LL) : x = y := by
  obtain ⟨k, rfl⟩ := h
  have hL := L_pos hM χ (m := m)
  rw [sh_fst'] at h1 h2
  have h3 : k = 0 := by
    have a1 : k < 1 := by by_contra h; push_neg at h; nlinarith
    have a2 : -1 < k := by by_contra h; push_neg at h; nlinarith
    omega
  rw [h3, sh_zero']

include hM hst hm in
theorem bk_sh (k : ℤ) (x y : ℤ × B) : bk χ (shk χ st m k y) (shk χ st m k x) = bk χ y x := by
  unfold bk
  rw [lv_sh hM χ hm hst, dv_sh hM χ hst, sgv_sg, sgv_sg, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ip_rho, ← mul_assoc, sg_sq, one_mul]

include hM hst hm in
theorem e4 {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) : bk χ x (shk χ st m 1 y) = -(sg m * bk χ y x) := by
  unfold bk
  rw [lv_sh hM χ hm hst, sgv_sg, map_smul, smul_eq_mul, zpow_one, e3 hM χ hy hx, mul_one, mul_neg]; rfl

include hM hst hm in
theorem e4' {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) : bk χ x (shk χ st m 1 y) = 0 ↔ bk χ y x = 0 := by
  rw [e4 hM χ hm hst hx hy, neg_eq_zero, mul_eq_zero]; simp [sg_ne]

end Basic

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Clu

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem mem_Wn {C : Set (ℤ × B)} {s : ℤ} {a : ℤ × B} : a ∈ Wn χ m C s ↔ a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + LL - 1 := by
  unfold Wn; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; tauto

theorem Cmp_def {s : ℤ} {Z : Finset (ℤ × B)} : Cmp χ m s Z ↔ (∀ x ∈ Z, IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + LL - 1) ∧ ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → x.1 ≤ y.1 → bk χ x y = 0 := by
  have h1 : ∀ x : ℤ × B, x.1 ≤ s + (m : ℤ) * χ.order + 1 ↔ x.1 ≤ s + LL - 1 := fun x => by unfold Lp; omega
  have h2 : ∀ x y : ℤ × B, F16.CoxeterMatrix.geometricForm M (dv χ x) (lv χ y) = 0 ↔ bk χ x y = 0 := fun x y => by
    unfold bk; rw [ip_gf]; simp
  unfold Cmp; simp only [h1, h2]

include hM in
theorem win_ex (s : ℤ) (x : ℤ × B) : ∃ k : ℤ, s ≤ (shk χ st m k x).1 ∧ (shk χ st m k x).1 ≤ s + LL - 1 := by
  have hL := L_pos hM χ (m := m)
  refine ⟨-((x.1 - s) / LL), ?_, ?_⟩ <;> rw [sh_fst']
  · nlinarith [Int.emod_nonneg (x.1 - s) hL.ne', Int.emod_add_mul_ediv (x.1 - s) LL]
  · nlinarith [Int.emod_lt_of_pos (x.1 - s) hL, Int.emod_add_mul_ediv (x.1 - s) LL]

include hM in
theorem win_ne {s : ℤ} {x y : ℤ × B} (hx : s ≤ x.1 ∧ x.1 ≤ s + LL - 1) (hy : s ≤ y.1 ∧ y.1 ≤ s + LL - 1) (h : SL χ st m x y) : x = y :=
  SL_win hM χ h (by linarith [hx.1, hy.2]) (by linarith [hx.2, hy.1])

include hM in
theorem Wn_Cmp {C : Set (ℤ × B)} (hC : IsPC χ st m C) (s : ℤ) : Cmp χ m s (Wn χ m C s) := by
  refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
  · have h := (mem_Wn χ).1 hx; exact ⟨hC.pl x h.1, h.2⟩
  · have h := (mem_Wn χ).1 hx
    have h' := (mem_Wn χ).1 hy
    exact hC.cp y h'.1 x h.1 (fun e => hne (win_ne hM χ h'.2 h.2 e).symm) y x (SL_refl χ y) (SL_refl χ x) (by linarith) (by linarith [h.2.1, h'.2.2])

/-- all lifts of the labels of `Z` -/
def orb (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Z : Finset (ℤ × B)) : Set (ℤ × B) := {x | ∃ z ∈ Z, SL χ st m z x}

include hM hm hst in
theorem orb_PC {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) : IsPC χ st m (orb χ st m Z) := by
  have hZ := (Cmp_def χ).1 hZ
  have hL := L_pos hM χ (m := m)
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨z, hz, k, rfl⟩; exact sh_pl' hM χ hst (hZ.1 z hz).1 k
  · rintro x ⟨z, hz, h⟩ k; exact ⟨z, hz, SL_trans hM χ hst h ⟨k, rfl⟩⟩
  · rintro x ⟨z1, h1, hx⟩ y ⟨z2, h2, hy⟩ hne x' y' hx' hy' d0 d1
    obtain ⟨k, rfl⟩ := SL_trans hM χ hst hx hx'
    obtain ⟨j, rfl⟩ := SL_trans hM χ hst hy hy'
    have hzz : z1 ≠ z2 := by
      rintro rfl; exact hne (SL_trans hM χ hst (SL_symm hM χ hst hx) hy)
    have e : shk χ st m k z1 = shk χ st m j (shk χ st m (k - j) z1) := by rw [sh_sh' hM χ hst, add_sub_cancel]
    rw [e, bk_sh hM χ hm hst]
    rw [sh_fst', sh_fst'] at d0 d1
    have a1 := (hZ.1 z1 h1).2
    have a2 := (hZ.1 z2 h2).2
    have b1 : k - j < 2 := by by_contra h; push_neg at h; nlinarith [a1.1, a2.2]
    have b2 : -1 < k - j := by by_contra h; push_neg at h; nlinarith [a1.2, a2.1]
    have b3 : k - j = 0 ∨ k - j = 1 := by omega
    rcases b3 with b3 | b3
    · obtain rfl : k = j := by omega
      rw [sub_self, sh_zero']
      exact hZ.2 z2 h2 z1 h1 hzz.symm (by linarith)
    · obtain rfl : k = j + 1 := by omega
      rw [b3, e4' hM χ hm hst (hZ.1 z2 h2).1 (hZ.1 z1 h1).1]
      exact hZ.2 z1 h1 z2 h2 hzz (by nlinarith [a1.1, a2.2])

include hM hm hst in
theorem Wn_orb {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) : Wn χ m (orb χ st m Z) s = Z := by
  have hZ := (Cmp_def χ).1 hZ
  ext x
  rw [mem_Wn]
  constructor
  · rintro ⟨⟨z, hz, h⟩, h2⟩; rwa [← win_ne hM χ (hZ.1 z hz).2 h2 h]
  · exact fun hx => ⟨⟨x, hx, SL_refl χ x⟩, (hZ.1 x hx).2⟩

include hM hst in
theorem orb_Wn {C : Set (ℤ × B)} (hC : IsPC χ st m C) (s : ℤ) : orb χ st m (Wn χ m C s) = C := by
  ext x
  constructor
  · rintro ⟨z, hz, k, rfl⟩; exact hC.sh z ((mem_Wn χ).1 hz).1 k
  · intro hx
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
    exact ⟨_, (mem_Wn χ).2 ⟨hC.sh x hx k, hk⟩, SL_symm hM χ hst ⟨k, rfl⟩⟩

include hM in
theorem lv_plus (a : ℤ × B) : lv χ (a.1 + 2, a.2) = ρ cs gg (lv χ a) := by
  have h := l_gam QQ a
  have h2 := gg_Q hM χ 1 (lv χ a)
  rw [zpow_one, zpow_one] at h2
  rw [h2, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl]; exact h

include hM in
theorem coef_hi {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) (g : ℤ × B → ℝ) {a : ℤ × B} (ha : a ∈ Z) (h : ∀ z ∈ Z, a.1 < z.1 → g z = 0) :
    g a = ip M (∑ z ∈ Z, g z • dv χ z) (lv χ a) := by
  have hZ := (Cmp_def χ).1 hZ
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have := e1 hM χ (rfl : a.1 = a.1); unfold bk at this; rw [this, if_pos rfl, mul_one]
  · intro z hz hne
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rcases lt_or_ge a.1 z.1 with h1 | h1
    · rw [h z hz h1, zero_mul]
    · have := hZ.2 z hz a ha hne h1; unfold bk at this; rw [this, mul_zero]
  · exact fun h => absurd ha h

include hM in
theorem coef_lo {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) (g : ℤ × B → ℝ) {a : ℤ × B} (ha : a ∈ Z) (h : ∀ z ∈ Z, z.1 < a.1 → g z = 0) :
    g a = -ip M (∑ z ∈ Z, g z • dv χ z) (ρ cs gg (lv χ a)) := by
  have hZ := (Cmp_def χ).1 hZ
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single a]
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, e3 hM χ (hZ.1 a ha).1 (hZ.1 a ha).1, e1 hM χ rfl, if_pos rfl]; ring
  · intro z hz hne
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, e3 hM χ (hZ.1 a ha).1 (hZ.1 z hz).1]
    rcases lt_or_ge z.1 a.1 with h1 | h1
    · rw [h z hz h1, zero_mul]
    · rw [hZ.2 a ha z hz hne.symm h1, neg_zero, mul_zero]
  · exact fun h => absurd ha h

include hM in
theorem d_zero {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) (g : ℤ × B → ℝ) (h : ∑ z ∈ Z, g z • dv χ z = 0) : ∀ z ∈ Z, g z = 0 := by
  by_contra hne
  push_neg at hne
  obtain ⟨a, ha, hmax⟩ := (Z.filter fun z => g z ≠ 0).exists_max_image (fun z => z.1) (by obtain ⟨z, h1, h2⟩ := hne; exact ⟨z, by simp [h1, h2]⟩)
  rw [Finset.mem_filter] at ha
  refine ha.2 ?_
  rw [coef_hi hM χ hZ g ha.1 fun z hz h1 => by_contra fun h2 => absurd (hmax z (by simp [hz, h2])) (not_le.2 h1), h]; simp

include hM in
theorem l_zero {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) (g : ℤ × B → ℝ) (h : ∑ z ∈ Z, g z • lv χ z = 0) : ∀ z ∈ Z, g z = 0 := by
  refine d_zero hM χ hZ g ?_
  have hZ := (Cmp_def χ).1 hZ
  have : ∑ z ∈ Z, g z • dv χ z = (∑ z ∈ Z, g z • lv χ z) - ρ cs gg (∑ z ∈ Z, g z • lv χ z) := by
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z hz => by rw [dl hM χ (hZ.1 z hz).1, map_smul, smul_sub]
  rw [this, h, map_zero, sub_zero]

omit [Fintype B] [DecidableEq B] in
theorem li_of {ι E : Type} [AddCommGroup E] [Module ℝ E] {Z : Finset ι} {f : ι → E} (h : ∀ g : ι → ℝ, ∑ z ∈ Z, g z • f z = 0 → ∀ z ∈ Z, g z = 0) :
    LinearIndependent ℝ (fun z : Z => f z) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := h (fun z => if hz : z ∈ Z then g ⟨z, hz⟩ else 0) (by
    rw [← hg, ← Finset.sum_coe_sort Z]; exact Finset.sum_congr rfl fun z _ => by simp) i i.2
  simpa using h1

include hM in
theorem d_li {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) : LinearIndependent ℝ (fun z : Z => dv χ (z : ℤ × B)) := li_of (d_zero hM χ hZ)

include hM in
theorem l_li {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) : LinearIndependent ℝ (fun z : Z => lv χ (z : ℤ × B)) := li_of (l_zero hM χ hZ)

include hM in
theorem card_le {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) : Z.card ≤ Fintype.card B := by
  have := (d_li hM χ hZ).fintype_card_le_finrank
  simpa using this

include hM hm in
theorem ext_Z {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Cmp χ m s Z) : ∃ Z', Z ⊆ Z' ∧ Cmp χ m s Z' ∧ Z'.card = Fintype.card B := by
  have h1 := (Cmp_iff QQ (χ := χ) rfl hm s Z).1 hZ
  have h2 := (face_all QQ (χ := χ) rfl hm s _).2 ⟨Z, 1, h1, rfl⟩
  obtain ⟨f', hf', hs, hc⟩ := FUSSFAN.pure' QQ (χ := χ) rfl hm _ h2
  obtain ⟨Z', g, hZ', rfl⟩ := (face_all QQ (χ := χ) rfl hm s _).1 hf'
  have h3 := (Cmp_iff QQ (χ := χ) rfl hm s Z').2 hZ'
  refine ⟨Z', fun z hz => ?_, h3, le_antisymm (card_le hM χ h3) (by rw [← hc]; exact Finset.card_image_le)⟩
  obtain ⟨z', hz', e⟩ := Finset.mem_image.1 (hs (Finset.mem_image_of_mem _ hz))
  obtain ⟨k, e1, -⟩ := (VV_fib QQ (χ := χ) rfl hm (hZ'.1 z' hz').1 (h1.1 z hz).1 g 1).1 e
  have h4 := (Cmp_def χ).1 h3
  have h5 := (Cmp_def χ).1 hZ
  have : z' = z := win_ne (st := HXR3EVENAux.pe QQ) hM χ (h4.1 z' hz').2 (h5.1 z hz).2 ⟨k, by rw [e1]; exact (shk_eq QQ (χ := χ) rfl k z').symm⟩
  rw [← this]; exact hz'

include hM hm hst in
theorem cl_of_card {C : Set (ℤ × B)} (hC : IsPC χ st m C) (s : ℤ) (h : (Wn χ m C s).card = Fintype.card B) : IsCl χ st m C := by
  refine ⟨hC, fun D hD hCD => ?_⟩
  have h1 : Wn χ m C s ⊆ Wn χ m D s := fun x hx => (mem_Wn χ).2 ⟨hCD ((mem_Wn χ).1 hx).1, ((mem_Wn χ).1 hx).2⟩
  have h2 := Finset.eq_of_subset_of_card_le h1 (by rw [h]; exact card_le hM χ (Wn_Cmp hM χ hD s))
  rw [← orb_Wn hM χ hst hD s, ← h2, orb_Wn hM χ hst hC s]

include hM hm hst in
theorem cl_ext {C : Set (ℤ × B)} (hC : IsPC χ st m C) : ∃ D, C ⊆ D ∧ IsCl χ st m D := by
  obtain ⟨Z', h1, h2, h3⟩ := ext_Z hM χ hm (Wn_Cmp hM χ hC 0)
  refine ⟨orb χ st m Z', ?_, cl_of_card hM χ hm hst (orb_PC hM χ hm hst h2) 0 (by rw [Wn_orb hM χ hm hst h2]; exact h3)⟩
  rw [← orb_Wn hM χ hst hC 0]
  rintro x ⟨z, hz, h⟩; exact ⟨z, h1 hz, h⟩

include hM hm hst in
theorem cl_card {C : Set (ℤ × B)} (hC : IsCl χ st m C) (s : ℤ) : (Wn χ m C s).card = Fintype.card B := by
  obtain ⟨Z', h1, h2, h3⟩ := ext_Z hM χ hm (Wn_Cmp hM χ hC.1 s)
  have h4 : C ⊆ orb χ st m Z' := by
    rw [← orb_Wn hM χ hst hC.1 s]; rintro x ⟨z, hz, h⟩; exact ⟨z, h1 hz, h⟩
  have h5 := hC.2 (orb_PC hM χ hm hst h2) h4
  have h6 : C = orb χ st m Z' := Set.Subset.antisymm h4 h5
  rw [h6, Wn_orb hM χ hm hst h2]; exact h3

include hM hm hst in
/-- the roots `d_a` of the lifts in one window are a basis -/
theorem d_span {C : Set (ℤ × B)} (hC : IsCl χ st m C) (s : ℤ) (v : V) : ∃ c : ℤ × B → ℝ, v = ∑ a ∈ Wn χ m C s, c a • dv χ a := by
  have h1 := d_li hM χ (Wn_Cmp hM χ hC.1 s)
  have h2 := h1.span_eq_top_of_card_eq_finrank' (by simp [cl_card hM χ hm hst hC s])
  have h3 : v ∈ Submodule.span ℝ (Set.range fun z : Wn χ m C s => dv χ (z : ℤ × B)) := by rw [h2]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h3
  refine ⟨fun z => if hz : z ∈ Wn χ m C s then c ⟨z, hz⟩ else 0, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort (Wn χ m C s)]
  exact Finset.sum_congr rfl fun z _ => by simp

include hM hm hst in
theorem l_span {C : Set (ℤ × B)} (hC : IsCl χ st m C) (s : ℤ) (v : V) : ∃ c : ℤ × B → ℝ, v = ∑ a ∈ Wn χ m C s, c a • lv χ a := by
  have h1 := l_li hM χ (Wn_Cmp hM χ hC.1 s)
  have h2 := h1.span_eq_top_of_card_eq_finrank' (by simp [cl_card hM χ hm hst hC s])
  have h3 : v ∈ Submodule.span ℝ (Set.range fun z : Wn χ m C s => lv χ (z : ℤ × B)) := by rw [h2]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h3
  refine ⟨fun z => if hz : z ∈ Wn χ m C s then c ⟨z, hz⟩ else 0, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort (Wn χ m C s)]
  exact Finset.sum_congr rfl fun z _ => by simp

end Clu

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Defs2

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The class `[x; y]` of the pair `(x, y)` for the relation `[sh_m x; (-1)^m y] = [x; y]`, as the set of its pairs. -/
def cl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x : ℤ × B) (y : B →₀ ℝ) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  {p | ∃ k : ℤ, p = (shk χ st m k x, sgv ((m : ℤ) * k) y)}

/-- `[C, g]_s = {[a; g l_a] : a ∈ C a lift in [s, s + L - 1]}`. -/
def fac (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (g : W) (s : ℤ) : Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
  {v | ∃ a ∈ Wn χ m C s, v = cl χ st m a (F16.CoxeterSystem.geometricRepresentation cs g (lv χ a))}

open Classical in
/-- `C_s`: the product of the reflections `F_s s_i F_s⁻¹` in the roots `d_a`, `a = (s, i) ∈ C`. (They commute.) -/
noncomputable def Cs (χ : Bicolouring cs) (C : Set (ℤ × B)) (s : ℤ) : W :=
  ((Finset.univ.filter fun i : B => (s, i) ∈ C).toList.map fun i => Fw χ s * cs.simple i * (Fw χ s)⁻¹).prod

/-- `A` is a facet over the `m`-cluster `C` with the vectors `y_a` and the elements `f_s`. -/
structure Fct (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W)
    (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop where
  clu : IsCl χ st m C
  vec : ∀ v, v ∈ A ↔ ∃ a ∈ C, v = cl χ st m a (y a)
  tw : ∀ a ∈ C, y (shk χ st m 1 a) = sgv m (y a)
  el : ∀ s, ∀ a ∈ Wn χ m C s, y a = F16.CoxeterSystem.geometricRepresentation cs (f s) (lv χ a)

/-- Definition 11.5: the ordered pair `(v, v')` of vertices is LINKED. -/
def LkV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) : Prop :=
  ∃ (x x' : ℤ × B) (g : W), IsPl χ x ∧ IsPl χ x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ Lp χ m - 1 ∧
    v = cl χ st m x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) ∧
    v' = cl χ st m x' (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x')) ∧ (x'.1 - x.1 ≤ χ.order ∨ bk χ x x' = 0)

/-- The ordered pair `(A, A')` of facets is LINKED. -/
def Linked (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop := ∀ v ∈ A, ∀ v' ∈ A', LkV χ st m v v'

/-- Condition (ml1) of Lemma 11.6. -/
def Ml1 (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ D, χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → bk χ a b = 0

end Defs2

section Fac

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
theorem cl_sh (k : ℤ) (x : ℤ × B) (y : V) : cl χ st m (shk χ st m k x) (sgv ((m : ℤ) * k) y) = cl χ st m x y := by
  ext p
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j + k, by rw [sh_sh' hM χ hst, sgv_add]; congr 2; ring⟩
  · rintro ⟨j, rfl⟩
    refine ⟨j - k, ?_⟩
    rw [sh_sh' hM χ hst, sgv_add, sub_add_cancel]; congr 2; ring

theorem cl_self (x : ℤ × B) (y : V) : (x, y) ∈ cl χ st m x y := ⟨0, by rw [sh_zero', mul_zero, sgv_even (by simp)]⟩

include hM hst in
theorem cl_iff {x x' : ℤ × B} {y y' : V} : cl χ st m x y = cl χ st m x' y' ↔ ∃ k : ℤ, x' = shk χ st m k x ∧ y' = sgv ((m : ℤ) * k) y := by
  constructor
  · intro h
    have h1 := cl_self (m := m) (st := st) χ x' y'
    rw [← h] at h1
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, (Prod.ext_iff.1 hk).1, (Prod.ext_iff.1 hk).2⟩
  · rintro ⟨k, rfl, rfl⟩; exact (cl_sh hM χ hst k x y).symm

theorem refl_d (x : ℤ × B) (v : V) : ρ cs (Fw χ x.1 * cs.simple x.2 * (Fw χ x.1)⁻¹) v = v - ip M (dv χ x) v • dv χ x := by
  rw [rho_mul, rho_mul, rho_simple, map_sub, map_smul, rho_inv']
  have : ip M (simpleRoot x.2) (ρ cs (Fw χ x.1)⁻¹ v) = ip M (dv χ x) v := by
    unfold dv; rw [← ip_rho cs (Fw χ x.1), rho_inv']
  rw [this]; rfl

include hM in
theorem dd_orth {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : x.1 = y.1) (hne : x ≠ y) : ip M (dv χ x) (dv χ y) = 0 := by
  rw [dl hM χ hy, map_sub, e3 hM χ hy hx]
  have h1 := e1 hM χ h.symm
  have h2 := e1 hM χ h
  rw [if_neg hne] at h1
  rw [if_neg hne.symm] at h2
  rw [h2, neg_zero, sub_zero]; exact h1

include hM in
theorem Cs_list {C : Set (ℤ × B)} (hC : ∀ x ∈ C, IsPl χ x) (s : ℤ) (l : List B) : l.Nodup → (∀ i ∈ l, (s, i) ∈ C) → ∀ v : V,
    ρ cs ((l.map fun i => Fw χ s * cs.simple i * (Fw χ s)⁻¹).prod) v = v - (l.map fun i => ip M (dv χ (s, i)) v • dv χ (s, i)).sum := by
  induction l with
  | nil => intro _ _ v; simp
  | cons i l ih =>
    intro hn hl v
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, rho_mul, ih hn.2 fun j hj => hl j (List.mem_cons_of_mem _ hj)]
    have h1 := refl_d (cs := cs) χ (s, i)
    dsimp only at h1
    rw [map_sub, h1 v]
    have h2 : ρ cs (Fw χ s * cs.simple i * (Fw χ s)⁻¹) (l.map fun i => ip M (dv χ (s, i)) v • dv χ (s, i)).sum = (l.map fun i => ip M (dv χ (s, i)) v • dv χ (s, i)).sum := by
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hij : (s, i) ≠ (s, j) := fun h => hn.1 (by have := (Prod.ext_iff.1 h).2; dsimp only at this; rw [this]; exact hj)
      rw [Function.comp_apply, map_smul, h1, dd_orth hM χ (hC _ (hl i List.mem_cons_self)) (hC _ (hl j (List.mem_cons_of_mem _ hj))) rfl hij, zero_smul, sub_zero]
    rw [h2]; abel

include hM in
theorem Cs_apply {C : Set (ℤ × B)} (hC : ∀ x ∈ C, IsPl χ x) (s : ℤ) (v : V) :
    ρ cs (Cs χ C s) v = v - ∑ i ∈ Finset.univ.filter (fun i : B => (s, i) ∈ C), ip M (dv χ (s, i)) v • dv χ (s, i) := by
  unfold Cs
  rw [Cs_list hM χ hC s _ (Finset.nodup_toList _) fun i hi => by simpa using hi]
  congr 1
  exact Finset.sum_map_toList _ _

include hM in
/-- `C_s l_a = l_a` for `a ∈ C`, `s < t_a ≤ s + L - 1` -/
theorem Cs_fix {C : Set (ℤ × B)} (hC : IsPC χ st m C) {s : ℤ} {a : ℤ × B} (ha : a ∈ Wn χ m C s) (h : a.1 ≠ s) : ρ cs (Cs χ C s) (lv χ a) = lv χ a := by
  rw [Cs_apply hM χ hC.pl, Finset.sum_eq_zero, sub_zero]
  intro i hi
  have h1 := ((Cmp_def χ).1 (Wn_Cmp hM χ hC s)).2 (s, i) ((mem_Wn χ).2 ⟨by simpa using hi, le_rfl, by have := L_pos hM χ (m := m); dsimp only; omega⟩) a ha
    (fun e => h (by rw [← e])) ((mem_Wn χ).1 ha).2.1
  unfold bk at h1
  rw [h1, zero_smul]

include hM in
/-- `C_s γ l_a = l_a` for `a ∈ C`, `t_a = s` -/
theorem Cs_step {C : Set (ℤ × B)} (hC : IsPC χ st m C) {a : ℤ × B} (ha : a ∈ C) : ρ cs (Cs χ C a.1) (ρ cs gg (lv χ a)) = lv χ a := by
  have h0 : ρ cs gg (lv χ a) = lv χ a - dv χ a := by rw [dl hM χ (hC.pl a ha)]; abel
  rw [Cs_apply hM χ hC.pl, Finset.sum_eq_single a.2]
  · rw [show ((a.1, a.2) : ℤ × B) = a from rfl, e3 hM χ (hC.pl a ha) (hC.pl a ha), e1 hM χ rfl, if_pos rfl, h0]; module
  · intro i hi hne
    have hi : (a.1, i) ∈ C := by simpa using hi
    rw [e3 hM χ (hC.pl a ha) (hC.pl _ hi), e1 hM χ (show ((a.1, i) : ℤ × B).1 = a.1 from rfl), if_neg (fun e => hne (congrArg Prod.snd e).symm), neg_zero, zero_smul]
  · intro h; exact absurd ha (by simpa using h)

/-- twisted vectors -/
def Tws (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (y : ℤ × B → V) : Prop := ∀ a ∈ C, y (shk χ st m 1 a) = sgv m (y a)

include hM hst in
theorem tw_all {C : Set (ℤ × B)} (hC : IsPC χ st m C) {y : ℤ × B → V} (h : Tws χ st m C y) {a : ℤ × B} (ha : a ∈ C) (k : ℤ) : y (shk χ st m k a) = sgv ((m : ℤ) * k) (y a) := by
  induction k using Int.induction_on with
  | zero => rw [sh_zero', mul_zero, sgv_even (by simp)]
  | succ k ih =>
    rw [add_comm, ← sh_sh' hM χ hst, h _ (hC.sh a ha _), ih, sgv_add]; congr 1; ring
  | pred k ih =>
    have h1 := h _ (hC.sh a ha (-k - 1))
    rw [sh_sh' hM χ hst, show (1 : ℤ) + (-k - 1) = -k by ring, ih] at h1
    have h2 := congrArg (sgv (m : ℤ)) h1
    rw [sgv_sgv, sgv_add] at h2
    rw [← h2]
    exact sgv_congr (by rw [show (m : ℤ) + m * -k = m * (-k - 1) + 2 * m by ring]; simp [Int.even_add]) _

include hM hst hm in
theorem step_el {C : Set (ℤ × B)} (hC : IsPC χ st m C) {y : ℤ × B → V} (h : Tws χ st m C y) (s : ℤ) (u : W) :
    (∀ a ∈ Wn χ m C s, y a = ρ cs u (lv χ a)) ↔ ∀ a ∈ Wn χ m C (s + 1), y a = ρ cs (u * Cs χ C s) (lv χ a) := by
  have hL := L_pos hM χ (m := m)
  have key : ∀ a ∈ C, a.1 = s → (y (shk χ st m 1 a) = ρ cs (u * Cs χ C s) (lv χ (shk χ st m 1 a)) ↔ y a = ρ cs u (lv χ a)) := by
    rintro a ha rfl
    rw [h a ha, rho_mul, lv_sh hM χ hm hst, zpow_one, mul_one, sgv_map, Cs_step hM χ hC ha, sgv_map]
    exact ⟨fun e => by have := congrArg (sgv (m : ℤ)) e; rwa [sgv_sgv, sgv_sgv] at this, fun e => by rw [e]⟩
  constructor
  · intro h1 a ha
    have h2 := (mem_Wn χ).1 ha
    by_cases h3 : a.1 = s + LL
    · have h4 : a = shk χ st m 1 (shk χ st m (-1) a) := by rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
      have h5 : shk χ st m (-1) a ∈ C := hC.sh a h2.1 _
      have h6 : (shk χ st m (-1) a).1 = s := by rw [sh_fst', h3]; ring
      rw [h4]
      exact (key _ h5 h6).2 (h1 _ ((mem_Wn χ).2 ⟨h5, by omega, by omega⟩))
    · have h4 : a ∈ Wn χ m C s := (mem_Wn χ).2 ⟨h2.1, by omega, by omega⟩
      rw [rho_mul, Cs_fix hM χ hC h4 (by omega)]; exact h1 a h4
  · intro h1 a ha
    have h2 := (mem_Wn χ).1 ha
    by_cases h3 : a.1 = s
    · refine (key a h2.1 h3).1 (h1 _ ((mem_Wn χ).2 ⟨hC.sh a h2.1 _, ?_, ?_⟩)) <;> rw [sh_fst'] <;> omega
    · have h4 := h1 a ((mem_Wn χ).2 ⟨h2.1, by omega, by omega⟩)
      rwa [rho_mul, Cs_fix hM χ hC ha h3] at h4

include hM hst in
theorem fac_eq {C : Set (ℤ × B)} (hC : IsPC χ st m C) {y : ℤ × B → V} (h : Tws χ st m C y) {s : ℤ} {u : W}
    (h1 : ∀ a ∈ Wn χ m C s, y a = ρ cs u (lv χ a)) (v) : v ∈ fac χ st m C u s ↔ ∃ a ∈ C, v = cl χ st m a (y a) := by
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ((mem_Wn χ).1 ha).1, by rw [h1 a ha]⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s a
    have h2 : shk χ st m k a ∈ Wn χ m C s := (mem_Wn χ).2 ⟨hC.sh a ha k, hk⟩
    exact ⟨_, h2, by rw [← h1 _ h2, tw_all hM χ hst hC h ha, cl_sh hM χ hst]⟩

include hM hst hm in
/-- each `[C, g]_s` comes from twisted vectors -/
theorem vec_ex {C : Set (ℤ × B)} (hC : IsPC χ st m C) (g : W) (s : ℤ) : ∃ y : ℤ × B → V, Tws χ st m C y ∧ ∀ a ∈ Wn χ m C s, y a = ρ cs g (lv χ a) := by
  choose k hk using fun a => win_ex hM χ (st := st) (m := m) s a
  refine ⟨fun a => sgv ((m : ℤ) * k a) (ρ cs g (lv χ (shk χ st m (k a) a))), fun a ha => ?_, fun a ha => ?_⟩
  · dsimp only
    have h1 : shk χ st m (k (shk χ st m 1 a)) (shk χ st m 1 a) = shk χ st m (k a) a :=
      (win_ne hM χ (hk a) (hk _) (SL_trans hM χ hst (SL_symm hM χ hst ⟨k a, rfl⟩) (SL_trans hM χ hst ⟨1, rfl⟩ ⟨_, rfl⟩))).symm
    have h2 : k (shk χ st m 1 a) + 1 = k a := by
      have := congrArg Prod.fst h1
      rw [sh_fst', sh_fst', sh_fst'] at this
      have hL := L_pos hM χ (m := m)
      have h3 : (k (shk χ st m 1 a) + 1 - k a) * LL = 0 := by linear_combination this
      rcases mul_eq_zero.1 h3 with h3 | h3 <;> omega
    rw [h1, sgv_add]
    refine sgv_congr ?_ _
    rw [← h2, show (m : ℤ) + m * (k (shk χ st m 1 a) + 1) = m * k (shk χ st m 1 a) + 2 * m by ring]; simp [Int.even_add]
  · dsimp only
    have h1 := win_ne hM χ ((mem_Wn χ).1 ha).2 (hk a) ⟨k a, rfl⟩
    have h2 : k a = 0 := by
      have := congrArg Prod.fst h1
      rw [sh_fst'] at this
      have hL := L_pos hM χ (m := m)
      have h3 : k a * LL = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h3 | h3 <;> omega
    rw [h2, mul_zero, sh_zero', sgv_even (by simp)]

include hM hst hm in
/-- Lemma 11.4 (1) -/
theorem fac_step {C : Set (ℤ × B)} (hC : IsPC χ st m C) (g : W) (s : ℤ) : fac χ st m C g s = fac χ st m C (g * Cs χ C s) (s + 1) := by
  obtain ⟨y, h1, h2⟩ := vec_ex hM χ hm hst hC g s
  ext v
  rw [fac_eq hM χ hst hC h1 h2, fac_eq hM χ hst hC h1 ((step_el hM χ hm hst hC h1 s g).1 h2)]

theorem el_uniq {C : Set (ℤ × B)} (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsCl χ st m C) (s : ℤ) {u u' : W} (h : ∀ a ∈ Wn χ m C s, ρ cs u (lv χ a) = ρ cs u' (lv χ a)) : u = u' := by
  refine F16.Glue.geometricRepresentation_injective cs ?_
  refine LinearMap.ext fun v => ?_
  obtain ⟨c, rfl⟩ := l_span hM χ hm hst hC s v
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, map_smul, h a ha]

include hM hst hm in
/-- the vectors and the elements of the facet `[C, g]_s` -/
theorem fct_ex {C : Set (ℤ × B)} (hC : IsCl χ st m C) (g : W) (s : ℤ) : ∃ y f, Fct χ st m C y f (fac χ st m C g s) ∧ f s = g := by
  obtain ⟨y, h1, h2⟩ := vec_ex hM χ hm hst hC.1 g s
  have key : ∀ j : ℤ, ∃ u, ∀ a ∈ Wn χ m C (s + j), y a = ρ cs u (lv χ a) := by
    intro j
    induction j using Int.induction_on with
    | zero => exact ⟨g, by rwa [add_zero]⟩
    | succ k ih => obtain ⟨u, hu⟩ := ih; exact ⟨_, by rw [← add_assoc]; exact (step_el hM χ hm hst hC.1 h1 _ u).1 hu⟩
    | pred k ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨u * (Cs χ C (s + (-k - 1)))⁻¹, (step_el hM χ hm hst hC.1 h1 _ _).2 ?_⟩
      rw [inv_mul_cancel_right, show s + (-(k : ℤ) - 1) + 1 = s + -k by ring]; exact hu
  choose f hf using key
  refine ⟨y, fun t => f (t - s), ⟨hC, fun v => fac_eq hM χ hst hC.1 h1 h2 v, h1, fun t a ha => ?_⟩, ?_⟩
  · exact hf (t - s) a (by rwa [add_sub_cancel])
  · refine el_uniq χ hM hm hst hC s fun a ha => ?_
    rw [← h2 a ha, ← hf (s - s) a (by rwa [add_sub_cancel])]

include hM hst hm in
theorem fct_step {C : Set (ℤ × B)} {y f A} (h : Fct χ st m C y f A) (s : ℤ) : f (s + 1) = f s * Cs χ C s :=
  el_uniq χ hM hm hst h.clu (s + 1) fun a ha => by
    rw [← h.el (s + 1) a ha]; exact (step_el hM χ hm hst h.clu.1 h.tw s (f s)).1 (h.el s) a ha

include hM hst hm in
theorem fct_fac {C : Set (ℤ × B)} {y f A} (h : Fct χ st m C y f A) (s : ℤ) : A = fac χ st m C (f s) s := by
  ext v; rw [h.vec, fac_eq hM χ hst h.clu.1 h.tw (h.el s)]

include hM hst hm in
/-- the cluster, the vectors and the elements are determined by the facet -/
theorem fct_uniq {C C' : Set (ℤ × B)} {y y' f f' A} (h : Fct χ st m C y f A) (h' : Fct χ st m C' y' f' A) : C = C' ∧ (∀ a ∈ C, y a = y' a) ∧ f = f' := by
  have aux : ∀ {C C' : Set (ℤ × B)} {y y' f f'}, Fct χ st m C y f A → Fct χ st m C' y' f' A → ∀ a ∈ C, a ∈ C' ∧ y' a = y a := by
    intro C C' y y' f f' h h' a ha
    obtain ⟨b, hb, e⟩ := (h'.vec _).1 ((h.vec _).2 ⟨a, ha, rfl⟩)
    obtain ⟨k, rfl, e2⟩ := (cl_iff hM χ hst).1 e.symm
    exact ⟨h'.clu.1.sh b hb k, by rw [tw_all hM χ hst h'.clu.1 h'.tw hb, e2]⟩
  have e1 : C = C' := Set.Subset.antisymm (fun a ha => (aux h h' a ha).1) (fun a ha => (aux h' h a ha).1)
  subst e1
  refine ⟨rfl, fun a ha => (aux h h' a ha).2.symm, funext fun s => el_uniq χ hM hm hst h.clu s fun a ha => ?_⟩
  rw [← h.el s a ha, ← h'.el s a ha]; exact (aux h h' a ((mem_Wn χ).1 ha).1).2.symm

end Fac

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Lnk

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm in
/-- linking in terms of any two lifts in a common window -/
theorem LkV_iff {a b : ℤ × B} (ha : IsPl χ a) (hb : IsPl χ b) (h0 : 0 ≤ b.1 - a.1) (h1 : b.1 - a.1 ≤ LL - 1) (u v : V) :
    LkV χ st m (cl χ st m a u) (cl χ st m b v) ↔ ∃ g : W, u = ρ cs g (lv χ a) ∧ v = ρ cs g (lv χ b) ∧ (b.1 - a.1 ≤ χ.order ∨ bk χ a b = 0) := by
  constructor
  · rintro ⟨x, x', g, hx, hx', d0, d1, e1, e2, h⟩
    obtain ⟨k, rfl, e3⟩ := (cl_iff hM χ hst).1 e1
    obtain ⟨j, rfl, e4⟩ := (cl_iff hM χ hst).1 e2
    have hL := L_pos hM χ (m := m)
    rw [sh_fst', sh_fst'] at d0 d1
    have h3 : j = k := by
      have a1 : j - k < 1 := by by_contra h; push_neg at h; nlinarith
      have a2 : -1 < j - k := by by_contra h; push_neg at h; nlinarith
      omega
    subst h3
    refine ⟨g * gg ^ j, ?_, ?_, ?_⟩
    · have := congrArg (sgv ((m : ℤ) * j)) e3
      rw [sgv_sgv, lv_sh hM χ hm hst, sgv_map, sgv_sgv] at this
      rw [rho_mul]; exact this.symm
    · have := congrArg (sgv ((m : ℤ) * j)) e4
      rw [sgv_sgv, lv_sh hM χ hm hst, sgv_map, sgv_sgv] at this
      rw [rho_mul]; exact this.symm
    · rw [bk_sh hM χ hm hst, sh_fst', sh_fst'] at h
      rcases h with h | h
      · left; linarith
      · exact Or.inr h
  · rintro ⟨g, rfl, rfl, h⟩; exact ⟨a, b, g, ha, hb, h0, h1, rfl, rfl, h⟩

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hst hm in
theorem lk_pair (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D)
    (h0 : 0 ≤ b.1 - a.1) (h1 : b.1 - a.1 ≤ LL - 1) : ∃ g : W, y a = ρ cs g (lv χ a) ∧ y' b = ρ cs g (lv χ b) ∧ (b.1 - a.1 ≤ χ.order ∨ bk χ a b = 0) :=
  (LkV_iff hM χ hm hst (hA.clu.1.pl a ha) (hA'.clu.1.pl b hb) h0 h1 _ _).1 (h _ ((hA.vec _).2 ⟨a, ha, rfl⟩) _ ((hA'.vec _).2 ⟨b, hb, rfl⟩))

include hM hst hm in
theorem lk_ml1 (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') : Ml1 χ m C D := by
  intro a ha b hb h0 h1
  obtain ⟨g, -, -, h2⟩ := lk_pair hM χ hm hst hA hA' h ha hb (by omega) h1
  rcases h2 with h2 | h2
  · omega
  · exact h2

include hM hst hm in
theorem ml3 (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h : Ml1 χ m C D) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D) (h0 : 1 ≤ a.1 - b.1) (h1 : a.1 - b.1 ≤ LL - χ.order - 1) :
    bk χ b a = 0 := by
  rw [← e4' hM χ hm hst (hC.pl a ha) (hD.pl b hb)]
  refine h a ha _ (hD.sh b hb 1) ?_ ?_ <;> rw [sh_fst'] <;> omega

include hM hst hm in
theorem ml4 (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D)
    (h0 : 0 ≤ b.1 - a.1) (h1 : b.1 - a.1 ≤ LL - 1) : ip M (y a) (y' b) = ip M (lv χ a) (lv χ b) := by
  obtain ⟨g, e1, e2, -⟩ := lk_pair hM χ hm hst hA hA' h ha hb h0 h1
  rw [e1, e2, ip_rho]

theorem sg_cancel {n : ℤ} {a b : ℝ} (h : sg n * a = sg n * b) : a = b := mul_left_cancel₀ (sg_ne n) h

include hM hst hm in
theorem ml5 (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D)
    (h0 : 1 ≤ a.1 - b.1) (h1 : a.1 - b.1 ≤ LL) : ip M (y a) (y' b) = ip M (lv χ a) (lv χ b) - bk χ b a := by
  have h2 := ml4 hM χ hm hst hA hA' h ha (hA'.clu.1.sh b hb 1) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)
  rw [hA'.tw b hb, lv_sh hM χ hm hst, mul_one, zpow_one, sgv_sg, sgv_sg, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  have h3 : ρ cs gg (lv χ b) = lv χ b - dv χ b := by rw [dl hM χ (hA'.clu.1.pl b hb)]; abel
  rw [sg_cancel h2, h3, map_sub, ip_symm (lv χ a) (dv χ b)]; rfl

include hM hst hm in
theorem ml2 (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') {b : ℤ × B} (hb : b ∈ D) :
    y' b = ρ cs (f (b.1 - LL + 1)) (lv χ b) := by
  refine ip_ext cs fun w => ?_
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hA.clu (b.1 - LL + 1) (ρ cs (f (b.1 - LL + 1))⁻¹ w)
  have hw : w = ∑ a ∈ Wn χ m C (b.1 - LL + 1), c a • y a := by
    rw [← rho_inv' (cs := cs) (f (b.1 - LL + 1)) w, hc, map_sum]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hA.el _ a ha]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 := (mem_Wn χ).1 ha
  rw [map_smul, map_smul, ip_symm _ (y a), ml4 hM χ hm hst hA hA' h h1.1 hb (by omega) (by omega), ip_symm _ (y a), hA.el _ a ha, ip_rho]

include hM hst hm in
theorem lk_of (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h1 : Ml1 χ m C D) (h2 : ∀ b ∈ D, y' b = ρ cs (f (b.1 - LL + 1)) (lv χ b)) :
    Linked χ st m A A' := by
  intro v hv v' hv'
  obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 hv
  obtain ⟨b, hb, rfl⟩ := (hA'.vec _).1 hv'
  obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) a.1 b
  have hb' := hA'.clu.1.sh b hb k
  rw [← cl_sh hM χ hst k b, ← tw_all hM χ hst hA'.clu.1 hA'.tw hb]
  refine (LkV_iff hM χ hm hst (hA.clu.1.pl a ha) (hA'.clu.1.pl _ hb') (by omega) (by omega) _ _).2 ⟨_, hA.el _ a ((mem_Wn χ).2 ⟨ha, ?_, ?_⟩), h2 _ hb', ?_⟩
  · omega
  · omega
  · by_cases h : (shk χ st m k b).1 - a.1 ≤ χ.order
    · exact Or.inl h
    · exact Or.inr (h1 a ha _ hb' (by omega) (by omega))

/-- `d_b = Σ_{a ∈ C, 0 ≤ t_b - t_a ≤ L - 1} G_ab d_a` for all lifts `b` of `D`. -/
def IsG (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) : Prop :=
  ∀ b ∈ D, dv χ b = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • dv χ a

/-- `d_a = Σ_{b ∈ D, 0 ≤ t_b - t_a ≤ L - 1} K_ba d_b` for all lifts `a` of `C`. -/
def IsK (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (K : ℤ × B → ℤ × B → ℝ) : Prop :=
  ∀ a ∈ C, dv χ a = ∑ b ∈ Wn χ m D a.1, K b a • dv χ b

variable {G K : ℤ × B → ℤ × B → ℝ}

include hM hst hm in
theorem G_ex (hC : IsCl χ st m C) (D : Set (ℤ × B)) : ∃ G, IsG χ m C D G := by
  choose c hc using fun b : ℤ × B => d_span hM χ hm hst hC (b.1 - LL + 1) (dv χ b)
  exact ⟨fun a b => c b a, fun b _ => hc b⟩

include hM hst hm in
theorem K_ex (hD : IsCl χ st m D) (C : Set (ℤ × B)) : ∃ K, IsK χ m C D K := by
  choose c hc using fun a : ℤ × B => d_span hM χ hm hst hD a.1 (dv χ a)
  exact ⟨fun b a => c a b, fun a _ => hc a⟩

include hM in
theorem G_rng (hC : IsPC χ st m C) (h1 : Ml1 χ m C D) (hD : ∀ b ∈ D, IsPl χ b) (hG : IsG χ m C D G) {a b : ℤ × B} (hb : b ∈ D) (ha : a ∈ Wn χ m C (b.1 - LL + 1)) (h : G a b ≠ 0) :
    0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ χ.order := by
  have h2 := (mem_Wn χ).1 ha
  refine ⟨by omega, ?_⟩
  obtain ⟨c, hc, hmin⟩ := ((Wn χ m C (b.1 - LL + 1)).filter fun z => G z b ≠ 0).exists_min_image (fun z => z.1) ⟨a, by simp [ha, h]⟩
  have h3 := hmin a (by simp [ha, h])
  rw [Finset.mem_filter] at hc
  have h4 := (mem_Wn χ).1 hc.1
  by_contra h5
  refine hc.2 ?_
  rw [coef_lo hM χ (Wn_Cmp hM χ hC _) (fun z => G z b) hc.1 fun z hz h6 => by_contra fun h7 => absurd (hmin z (by simp [hz, h7])) (not_le.2 h6), ← hG b hb,
    e3 hM χ (hC.pl c h4.1) (hD b hb), neg_neg]
  exact h1 c h4.1 b hb (by omega) (by omega)

include hM in
theorem K_rng (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hK : IsK χ m C D K) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ Wn χ m D a.1) (h : K b a ≠ 0) :
    0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ χ.order := by
  have h2 := (mem_Wn χ).1 hb
  refine ⟨by omega, ?_⟩
  obtain ⟨c, hc, hmax⟩ := ((Wn χ m D a.1).filter fun z => K z a ≠ 0).exists_max_image (fun z => z.1) ⟨b, by simp [hb, h]⟩
  have h3 := hmax b (by simp [hb, h])
  rw [Finset.mem_filter] at hc
  have h4 := (mem_Wn χ).1 hc.1
  by_contra h5
  refine hc.2 ?_
  rw [coef_hi hM χ (Wn_Cmp hM χ hD _) (fun z => K z a) hc.1 fun z hz h6 => by_contra fun h7 => absurd (hmax z (by simp [hz, h7])) (not_le.2 h6), ← hK a ha]
  exact h1 a ha c h4.1 (by omega) (by omega)

include hM hst hm in
/-- `1 - γ` is injective -/
theorem gam_inj {u v : V} (h : u - ρ cs gg u = v - ρ cs gg v) : u = v := by
  obtain ⟨E, -, hE⟩ := cl_ext hM χ hm hst (C := (∅ : Set (ℤ × B))) ⟨by simp, by simp, by simp⟩
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hE 0 (u - v)
  have h1 : ∑ a ∈ Wn χ m E 0, c a • dv χ a = 0 := by
    have : ∑ a ∈ Wn χ m E 0, c a • dv χ a = (u - v) - ρ cs gg (u - v) := by
      rw [hc, map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a ha => by rw [dl hM χ (hE.1.pl a ((mem_Wn χ).1 ha).1), map_smul, smul_sub]
    rw [this, map_sub, sub_sub_sub_comm, h, sub_self]
  have h2 := d_zero hM χ (Wn_Cmp hM χ hE.1 0) c h1
  rw [← sub_eq_zero, hc]
  exact Finset.sum_eq_zero fun a ha => by rw [h2 a ha, zero_smul]

include hM hst hm in
theorem d_to_l {b : ℤ × B} (hb : IsPl χ b) {S : Finset (ℤ × B)} (hS : ∀ a ∈ S, IsPl χ a) (c : ℤ × B → ℝ) (h : dv χ b = ∑ a ∈ S, c a • dv χ a) :
    lv χ b = ∑ a ∈ S, c a • lv χ a := by
  refine gam_inj hM χ hm hst ?_
  rw [← dl hM χ hb, h, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a ha => by rw [dl hM χ (hS a ha), map_smul, smul_sub]

include hM hst hm in
/-- Lemma 11.7 (2) -/
theorem G_vec (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) {b : ℤ × B} (hb : b ∈ D) :
    y' b = ∑ a ∈ Wn χ m C (b.1 - LL + 1), G a b • y a := by
  rw [ml2 hM χ hm hst hA hA' h hb, d_to_l hM χ hm hst (hA'.clu.1.pl b hb) (fun a ha => hA.clu.1.pl a ((mem_Wn χ).1 ha).1) (fun a => G a b) (hG b hb), map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul, ← hA.el _ a ha]

/-- the lift of an identity between roots with near times -/
theorem lift_id (hM : IsIrreducible M) (hC : IsPC χ st m C) {a : ℤ × B} (S : Finset (ℤ × B)) (T : ℤ × B → Finset (ℤ × B)) (k : ℤ × B → ℝ) (g : ℤ × B → ℤ × B → ℝ) (s : ℤ)
    (ha : a ∈ Wn χ m C s) (h : dv χ a = ∑ b ∈ S, k b • ∑ x ∈ T b, g x b • dv χ x) (hT : ∀ b ∈ S, ∀ x ∈ T b, k b ≠ 0 → g x b ≠ 0 → x ∈ Wn χ m C s) :
    (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ S, k b • ∑ x ∈ T b, g x b • Finsupp.single x 1 := by
  let φ : (ℤ × B →₀ ℝ) →ₗ[ℝ] V := Finsupp.linearCombination ℝ (dv χ)
  have hφ : ∀ x, φ (Finsupp.single x 1) = dv χ x := fun x => by simp [φ]
  let w : ℤ × B →₀ ℝ := ∑ b ∈ S, k b • ∑ x ∈ T b, g x b • Finsupp.single x 1
  have h1 : φ w = dv χ a := by
    rw [h]; simp only [w, map_sum, map_smul, hφ]
  have h2 : ∀ z, z ∉ Wn χ m C s → w z = 0 := by
    intro z hz
    simp only [w, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    by_cases h3 : k b = 0
    · rw [h3, zero_mul]
    rw [Finset.sum_eq_zero, mul_zero]
    intro x hx
    by_cases h4 : g x b = 0
    · rw [h4, zero_mul]
    rw [Finsupp.single_apply, if_neg (fun e => hz (by rw [← e]; exact hT b hb x hx h3 h4)), mul_zero]
  have h5 : ∀ v : ℤ × B →₀ ℝ, (∀ z, z ∉ Wn χ m C s → v z = 0) → v = ∑ z ∈ Wn χ m C s, v z • Finsupp.single z 1 := by
    intro v hv
    ext z
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hz : z ∈ Wn χ m C s
    · rw [Finset.sum_ite_eq' , if_pos hz]
    · rw [hv z hz, Finset.sum_ite_eq', if_neg hz]
  have h6 : φ (w - Finsupp.single a 1) = 0 := by rw [map_sub, h1, hφ, sub_self]
  have h7 : ∀ z, z ∉ Wn χ m C s → (w - Finsupp.single a 1 : ℤ × B →₀ ℝ) z = 0 := by
    intro z hz
    rw [Finsupp.sub_apply, h2 z hz, Finsupp.single_apply, if_neg (fun e => hz (by rw [← e]; exact ha)), sub_zero]
  have h8 := h5 _ h7
  rw [h8, map_sum] at h6
  simp only [map_smul, hφ] at h6
  have h9 := d_zero hM χ (Wn_Cmp hM χ hC s) _ h6
  have h10 : w - Finsupp.single a 1 = 0 := by rw [h8]; exact Finset.sum_eq_zero fun z hz => by rw [h9 z hz, zero_smul]
  exact (sub_eq_zero.1 h10).symm

/-- `b̃ = Σ_a G_ab ã` in the space with the basis `ã`. -/
noncomputable def tb (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) : ℤ × B →₀ ℝ :=
  ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • Finsupp.single a 1

include hM in
theorem two_h (hm2 : 2 ≤ m) : 2 * (χ.order : ℤ) + 2 ≤ LL := by
  have := ord_pos hM χ
  have h : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  unfold Lp; nlinarith

/-- Lemma 11.7 (3), first part -/
theorem K_inv (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K) {a : ℤ × B} (ha : a ∈ C) :
    (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ Wn χ m D a.1, K b a • tb χ m C G b := by
  have hh := two_h hM χ hm2
  refine lift_id χ hM hC (Wn χ m D a.1) (fun b => Wn χ m C (b.1 - LL + 1)) (fun b => K b a) G (a.1 - χ.order) ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩) ?_ ?_
  · conv_lhs => rw [hK a ha]
    exact Finset.sum_congr rfl fun b hb => by rw [hG b ((mem_Wn χ).1 hb).1]
  · intro b hb x hx h3 h4
    have h5 := K_rng hM χ hD h1 hK ha hb h3
    have h6 := G_rng hM χ hC h1 hD.pl hG ((mem_Wn χ).1 hb).1 hx h4
    exact (mem_Wn χ).2 ⟨((mem_Wn χ).1 hx).1, by omega, by omega⟩

/-- the same identity from the side of `D` -/
theorem G_inv (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K) {b : ℤ × B} (hb : b ∈ D) :
    (Finsupp.single b 1 : ℤ × B →₀ ℝ) = ∑ a ∈ Wn χ m C (b.1 - LL + 1), G a b • ∑ b' ∈ Wn χ m D a.1, K b' a • Finsupp.single b' 1 := by
  have hh := two_h hM χ hm2
  refine lift_id χ hM hD (Wn χ m C (b.1 - LL + 1)) (fun a => Wn χ m D a.1) (fun a => G a b) K (b.1 - χ.order) ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩) ?_ ?_
  · conv_lhs => rw [hG b hb]
    exact Finset.sum_congr rfl fun a ha => by rw [hK a ((mem_Wn χ).1 ha).1]
  · intro a ha x hx h3 h4
    have h5 := G_rng hM χ hC h1 hD.pl hG hb ha h3
    have h6 := K_rng hM χ hD h1 hK ((mem_Wn χ).1 ha).1 hx h4
    exact (mem_Wn χ).2 ⟨((mem_Wn χ).1 hx).1, by omega, by omega⟩

/-- Lemma 11.7 (3), second part: the `b̃` are a basis of the space with the basis `ã` -/
theorem tb_basis (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K) :
    LinearIndependent ℝ (fun b : D => tb χ m C G b) ∧ Submodule.span ℝ (Set.range fun b : D => tb χ m C G b) = Finsupp.supported ℝ ℝ C := by
  constructor
  · let ψ : (ℤ × B →₀ ℝ) →ₗ[ℝ] (ℤ × B →₀ ℝ) := Finsupp.linearCombination ℝ fun a => ∑ b' ∈ Wn χ m D a.1, K b' a • Finsupp.single b' 1
    refine LinearIndependent.of_comp ψ ?_
    have : (ψ ∘ fun b : D => tb χ m C G b) = fun b : D => (Finsupp.single (b : ℤ × B) 1 : ℤ × B →₀ ℝ) := by
      funext b
      rw [G_inv χ hM hm2 hC hD h1 hG hK b.2]
      simp only [Function.comp_apply, tb, map_sum, map_smul, ψ, Finsupp.linearCombination_single, one_smul]
    rw [this]
    exact (Finsupp.linearIndependent_single_one ℝ (ℤ × B)).comp _ Subtype.val_injective
  · refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨b, rfl⟩
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℝ _ ((mem_Wn χ).1 ha).1)
    · rw [Finsupp.supported_eq_span_single]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, K_inv χ hM hm2 hC hD h1 hG hK ha]
      exact Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, ((mem_Wn χ).1 hb).1⟩, rfl⟩)

end Lnk

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

open Classical in
/-- The printed sign `ε(a)`: `ε(-α_i) = 1` for `i ∈ I_0`, `ε(-α_j) = (-1)^(m-1)` for `j ∈ I_1`, `ε(b^k) = (-1)^(k-1)`. (A label `-α_i` has the colour 1.) -/
noncomputable def eps {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : ℝ :=
  if ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j then (-1) ^ (m - 1) else (-1) ^ (a.2 - 1)

/-- `x = p a` is the place of the label `a`: `t_x = p(a)`, `l_x = ε(a) λ_a`. -/
def PlOf {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) (x : ℤ × B) : Prop :=
  IsPl χ x ∧ x.1 = (P1OF.pos χ m a : ℤ) ∧ lv χ x = eps χ m a • P1OF.lamL χ a

/-- `ρ₁ = ζ^(m t) y` (`b = false`) and `ρ₂ = ζ^(m t + 1) y` (`b = true`) for a pair `(x, y)`, `ζ = exp(πi/(mh + 2))`; `V ⊗ ℂ = V × V` (real part, imaginary part). -/
noncomputable def rr {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (b : Bool) (p : (ℤ × B) × (B →₀ ℝ)) :
    (B →₀ ℝ) × (B →₀ ℝ) :=
  ROTCM.rotL B (Real.pi * ((m : ℝ) * (p.1.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (p.2, 0)

/-- The set of all vertices `[x; y]`, `x` a place, `y ∈ W l_x`. -/
def Vtx {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
  {v | ∃ (x : ℤ × B) (g : W), IsPl χ x ∧ v = cl χ st m x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))}

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Lab

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm in
theorem Cp_symm {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (h : Cp χ st m x y) : Cp χ st m y x := by
  intro y' x' hy' hx' h0 h1
  have px : IsPl χ x' := by obtain ⟨k, rfl⟩ := hx'; exact sh_pl' hM χ hst hx k
  have py : IsPl χ y' := by obtain ⟨k, rfl⟩ := hy'; exact sh_pl' hM χ hst hy k
  by_cases h2 : y'.1 = x'.1
  · have h3 := h x' y' hx' hy' (by omega) (by omega)
    rw [e1 hM χ h2.symm] at h3
    rw [e1 hM χ h2, if_neg]
    rintro rfl; rw [if_pos rfl] at h3; exact one_ne_zero h3
  · rw [← e4' hM χ hm hst py px]
    exact h _ y' (SL_trans hM χ hst hx' ⟨1, rfl⟩) hy' (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)

include hM hst hm in
theorem Cp_win {s : ℤ} {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) (wx : s ≤ x.1 ∧ x.1 ≤ s + LL - 1) (wy : s ≤ y.1 ∧ y.1 ≤ s + LL - 1) (hne : x ≠ y) (hle : x.1 ≤ y.1) :
    Cp χ st m x y ↔ bk χ x y = 0 := by
  constructor
  · intro h; exact Cp_symm hM χ hm hst hx hy h y x (SL_refl χ y) (SL_refl χ x) (by omega) (by omega)
  · intro h
    have hZ : Cmp χ m s {x, y} := by
      refine (Cmp_def χ).2 ⟨?_, ?_⟩
      · intro z hz; rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl
        · exact ⟨hx, wx⟩
        · exact ⟨hy, wy⟩
      · intro z hz z' hz' hn hl
        have k1 : z = x ∨ z = y := by simpa using hz
        have k2 : z' = x ∨ z' = y := by simpa using hz'
        rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [k1, k2] at hn hl ⊢
        · exact absurd rfl hn
        · exact h
        · rw [e1 hM χ (by omega : x.1 = y.1), if_neg hne.symm]
        · exact absurd rfl hn
    exact (orb_PC hM χ hm hst hZ).cp x ⟨x, by simp, SL_refl χ x⟩ y ⟨y, by simp, SL_refl χ y⟩ fun e => hne (win_ne hM χ wx wy e)

include hM hm in
theorem lab_pc {a : V × ℕ} {x : ℤ × B} (ha : P1MK.Cod QQ m a (P1MK.code QQ m a)) (h : PC QQ m (P1MK.code QQ m a) x) :
    PlOf χ m a x ∧ (ρ cs (χ.prod false) (dv χ x) = a.1 ∨ ρ cs (χ.prod false) (dv χ x) = -a.1) := by
  have hho := FUSSRAY.hh_order QQ (χ := χ) rfl
  have hK : ∀ y : V, ρ cs (χ.prod false) y = P1MK.col QQ true y := fun y => by rw [pr_K QQ (χ := χ) rfl]; rfl
  obtain ⟨τ, h1, h2, h3⟩ := PC_tau QQ hm h
  have hi := P1MK.cod_icode QQ m ha
  have hph := FUSSRAY.phase_cv QQ (χ := χ) rfl hm h.1 0
  have hvec : P1OF.lamL χ a = sgv τ (lv χ x) := by
    rw [lv_eq QQ (χ := χ) rfl hm, ← h1]
    exact ((HXR3EVENAux.vec_code QQ (χ := χ) rfl hm h.1).trans (by rw [hi])).symm
  have hturn : (FUSSRAY.turns χ m (HXR3EVENAux.cv QQ m (P1MK.code QQ m a, 0)) : ℤ) = τ ∧ eps χ m a = sg τ := by
    have e : HXR3EVENAux.cv QQ m (P1MK.code QQ m a, 0) = ⟨a.1, a.2, 0⟩ := by unfold HXR3EVENAux.cv; dsimp only; rw [hi]
    rw [e]
    unfold FUSSRAY.turns eps
    dsimp only
    have hcol : ∀ i : B, (QQ).chi.colour i = !χ.colour i := HXR3EVENAux.qf_colour QQ (χ := χ) rfl
    have hpow : ∀ n : ℕ, (-1 : ℝ) ^ n = sg n := fun n => by
      unfold sg; rcases Nat.even_or_odd n with h | h
      · rw [h.neg_one_pow, if_pos (by exact_mod_cast h)]
      · rw [h.neg_one_pow, if_neg (by rw [Int.not_even_iff_odd]; exact_mod_cast h)]
    rcases ha with ⟨b1, b2, b3, b4⟩ | ⟨i, b1, b2, b3⟩ | ⟨j, b1, b2, b3⟩
    · have hn : ¬ ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j := by
        rintro ⟨j, -, hj⟩; exact P1MK.neg_not_pos QQ j (hj ▸ b1)
      rw [if_neg hn, if_neg hn, hpow]
      rw [b4] at h3
      have : τ = (a.2 : ℤ) - 1 := by
        rcases h3 with ⟨c1, -⟩ | ⟨-, -, c3, -⟩ | ⟨c1, -⟩
        · omega
        · exact c3
        · omega
      rw [this]; push_cast [Nat.cast_sub b2]; exact ⟨rfl, rfl⟩
    · have hc : χ.colour i = false := by have := hcol i; rw [b1] at this; simpa using this.symm
      have hn : ¬ ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j := by
        rintro ⟨j, hj, he⟩
        rw [b2] at he
        have h5 : (simpleRoot i : V) = simpleRoot j := neg_injective he
        rw [← HXT190.simpleRoot_inj h5, hc] at hj; exact absurd hj (by decide)
      rw [if_neg hn, if_neg hn, hpow]
      rw [b3] at h3
      have : τ = 0 := by
        rcases h3 with ⟨-, -, c1, -⟩ | ⟨c1, -⟩ | ⟨c1, -⟩
        · exact c1
        · dsimp only at c1; omega
        · dsimp only at c1; omega
      rw [this, b2]; simp
    · have hc : χ.colour j = true := by have := hcol j; by_contra h'; exact b1 (by rw [this]; simpa using h')
      have hn : ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j := ⟨j, hc, by rw [b2]⟩
      rw [if_pos hn, if_pos hn, hpow]
      rw [b3] at h3
      have : τ = (m : ℤ) - 1 := by
        rcases h3 with ⟨c1, -⟩ | ⟨-, c1, -⟩ | ⟨-, -, c1, -⟩
        · dsimp only at c1; omega
        · dsimp only at c1; omega
        · exact c1
      rw [this]; push_cast [Nat.cast_sub hm]; exact ⟨rfl, rfl⟩
  refine ⟨⟨(Pl_iff QQ (χ := χ) rfl x).2 h.2.1, ?_, ?_⟩, ?_⟩
  · have h4 : ((m : ℤ) * (P1OF.pos χ m a : ℤ) - ((m : ℤ) * (χ.order : ℤ) + 2) * τ) = m * x.1 - ((m : ℤ) * (P1MK.hh QQ : ℤ) + 2) * τ := by
      rw [← h2, ← hph]
      unfold FUSSRAY.phase
      rw [hturn.1]
      unfold HXR3EVENAux.cv
      dsimp only
      rw [show ((P1MK.icode QQ m (P1MK.code QQ m a)).1, (P1MK.icode QQ m (P1MK.code QQ m a)).2) = a from hi]
    rw [hho] at h4
    have hm0 : (m : ℤ) ≠ 0 := by positivity
    exact (mul_left_cancel₀ hm0 (by linarith)).symm
  · rw [hvec, hturn.2, sgv_sg, smul_smul, sg_sq, one_smul]
  · rw [hK, dv_eq QQ (χ := χ) rfl]
    have hs : ∀ (n : ℤ) (u v : V), u = sgv n v → v = u ∨ v = -u := fun n u v e => by
      rw [e]; unfold sgv; split_ifs
      · exact Or.inl rfl
      · right; rw [neg_neg]
    have hi1 : (P1MK.icode QQ m (P1MK.code QQ m a)).1 = a.1 := by rw [hi]
    unfold P1MK.icode at hi1
    rcases h3 with ⟨c1, -, -, c4⟩ | ⟨c1, c2, -, -, -, c4⟩ | ⟨c1, -, -, c4⟩
    · rw [if_neg (by omega)] at hi1; dsimp only at hi1; left; rw [← c4, hi1]
    · rw [if_pos ⟨c1, c2⟩] at hi1; rw [hi1] at c4; exact hs _ _ _ c4
    · rw [if_neg (by omega)] at hi1; dsimp only at hi1; rw [hi1] at c4; exact hs _ _ _ c4

include hM in
theorem pl_uniq {a : V × ℕ} {x x' : ℤ × B} (h : PlOf χ m a x) (h' : PlOf χ m a x') : x = x' := by
  have h1 : x.1 = x'.1 := h.2.1.trans h'.2.1.symm
  have h2 : lv χ x = lv χ x' := h.2.2.trans h'.2.2.symm
  have h3 := e1 hM χ (rfl : x.1 = x.1)
  rw [if_pos rfl] at h3
  have h4 : bk χ x x' = 1 := by rw [← h3]; unfold bk; rw [h2]
  rw [e1 hM χ h1.symm] at h4
  by_contra hne
  rw [if_neg hne] at h4
  exact zero_ne_one h4

include hM hm in
theorem lab_ex {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) : ∃ x, PC QQ m (P1MK.code QQ m a) x := by
  have h := (P1MK.mem_labels QQ m hm).1 ha
  exact PC_sur QQ (P1MK.cod_lab QQ m h)

include hM hm in
/-- a place in the first window is the place of a label -/
theorem pl_lab {x : ℤ × B} (hx : IsPl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ LL - 1) : ∃ a ∈ FUSS.labelsM cs m, PC QQ m (P1MK.code QQ m a) x ∧ PlOf χ m a x := by
  have hho := FUSSRAY.hh_order QQ (χ := χ) rfl
  obtain ⟨c, hc⟩ := PC_ex QQ (m := m) ((Pl_iff QQ (χ := χ) rfl x).1 hx) h0 (by rw [hho]; unfold Lp at h1; omega)
  have h2 := P1MK.icode_cod QQ m hc.1
  have h3 := P1MK.cod_code QQ m h2
  have h4 : P1MK.icode QQ m c ∈ FUSS.labelsM cs m := (P1MK.mem_labels QQ m hm).2 (by rw [h3]; exact h2)
  refine ⟨_, h4, by rw [h3]; exact hc, (lab_pc hM χ hm (by rw [h3]; exact h2) (by rw [h3]; exact hc)).1⟩

include hM hm in
theorem pl_win {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) {x : ℤ × B} (h : PlOf χ m a x) : 0 ≤ x.1 ∧ x.1 ≤ LL - 1 := by
  have hho := FUSSRAY.hh_order QQ (χ := χ) rfl
  obtain ⟨x', h'⟩ := lab_ex hM χ hm ha
  obtain rfl := pl_uniq hM χ h (lab_pc hM χ hm ((P1MK.mem_labels QQ m hm).1 ha) h').1
  have h2 := h'.2.2.1
  have h3 := P1MK.pos_le QQ m h'.1
  refine ⟨by omega, ?_⟩
  unfold Lp; rw [← hho, ← h2]
  have : (P1MK.pos QQ true (P1MK.code QQ m a) : ℤ) ≤ ((m * P1MK.hh QQ + 1 : ℕ) : ℤ) := by exact_mod_cast h3
  push_cast at this; linarith

include hM hm in
theorem pc_of {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) {x : ℤ × B} (h : PlOf χ m a x) : PC QQ m (P1MK.code QQ m a) x := by
  obtain ⟨x', h'⟩ := lab_ex hM χ hm ha
  obtain rfl := pl_uniq hM χ h (lab_pc hM χ hm ((P1MK.mem_labels QQ m hm).1 ha) h').1
  exact h'

include hM hm in
theorem pl_inj {a a' : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) (ha' : a' ∈ FUSS.labelsM cs m) {x : ℤ × B} (h : PlOf χ m a x) (h' : PlOf χ m a' x) : a = a' := by
  have h1 := PC_VV QQ (χ := χ) rfl hm (pc_of hM χ hm ha h) 1
  have h2 := PC_VV QQ (χ := χ) rfl hm (pc_of hM χ hm ha' h') 1
  rw [h1] at h2
  unfold HXR3EVENAux.cv at h2
  dsimp only at h2
  rw [P1MK.cod_icode QQ m ((P1MK.mem_labels QQ m hm).1 ha), P1MK.cod_icode QQ m ((P1MK.mem_labels QQ m hm).1 ha')] at h2
  obtain ⟨e1, e2, -⟩ := FUSS.FussVtx.mk.inj h2
  exact Prod.ext e1 e2

include hM hm hst in
theorem lab_cpt {a a' : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) (ha' : a' ∈ FUSS.labelsM cs m) (hne : a ≠ a') {x x' : ℤ × B} (h : PlOf χ m a x) (h' : PlOf χ m a' x') :
    P1OF.CompatP χ m a a' ↔ Cp χ st m x x' := by
  have hP : P1OF.CompatP χ m = FUSS.CompatM (P1MKB.swapC χ) m := by
    funext a b; unfold P1OF.CompatP FUSS.CompatM; rw [P1MKB.rotP_eq_rotM_swap]
  have c1 := (P1MK.mem_labels QQ m hm).1 ha
  have c2 := (P1MK.mem_labels QQ m hm).1 ha'
  have p1 := pc_of hM χ hm ha h
  have p2 := pc_of hM χ hm ha' h'
  have hne' : P1MK.code QQ m a ≠ P1MK.code QQ m a' := fun e => hne (P1MK.cod_inj QQ m c1 (by rw [e]; exact c2))
  have hxx : x ≠ x' := fun e => hne (pl_inj hM χ hm ha ha' h (e ▸ h'))
  have w1 := pl_win hM χ hm ha h
  have w2 := pl_win hM χ hm ha' h'
  have hbf : ∀ x y : ℤ × B, HXRF.bf QQ (dq QQ x) (lq QQ y) = 0 ↔ bk χ x y = 0 := fun x y => by
    unfold bk; rw [ip_gf, dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl hm]
    exact ⟨fun e => by rw [show F16.CoxeterMatrix.geometricForm M (dq QQ x) (lq QQ y) = 0 from e, mul_zero], fun e => (mul_eq_zero.1 e).resolve_left two_ne_zero⟩
  rw [hP]
  refine (P1MK.compat_rel QQ m hm c1 c2 hne).trans ?_
  rcases le_total x.1 x'.1 with hl | hl
  · rw [PC_rel QQ p1 p2 hne' hl, hbf, Cp_win (s := 0) hM χ hm hst h.1 h'.1 (by omega) (by omega) hxx hl]
  · rw [P1MK.rel_comm QQ, PC_rel QQ p2 p1 hne'.symm hl, hbf, ← Cp_win (s := 0) hM χ hm hst h'.1 h.1 (by omega) (by omega) hxx.symm hl]
    exact ⟨Cp_symm hM χ hm hst h'.1 h.1, Cp_symm hM χ hm hst h.1 h'.1⟩

end Lab

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Defs3

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- The vector `ρ_1(v)` (`b = false`) or `ρ_2(v)` (`b = true`) of a vertex `v = [x; y]`: it is computed from any pair `(x, y)` of the class. -/
noncomputable def rv (χ : Bicolouring cs) (m : ℕ) (b : Bool) (v : Set ((ℤ × B) × (B →₀ ℝ))) : (B →₀ ℝ) × (B →₀ ℝ) :=
  if h : v.Nonempty then rr χ m b h.some else 0

/-- `x[-1]`, at the time `t_x - h`. -/
noncomputable def dn (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 - χ.order, st x.2)

/-- `x̄ = (-t, i)`. -/
def br (x : ℤ × B) : ℤ × B := (-x.1, x.2)

/-- `R [x; y] = [x[-1]; -y]`, on classes: the image of the class. -/
noncomputable def Rm (χ : Bicolouring cs) (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) := (fun q => (dn χ st q.1, -q.2)) '' v

/-- `S_1 [x; y] = [x̄; y]`. -/
def S1 (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) := (fun q => (br q.1, q.2)) '' v

/-- `S_2 [x; y] = [x̄[1]; -y]`. -/
noncomputable def S2 (χ : Bicolouring cs) (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) := (fun q => (up χ st (br q.1), -q.2)) '' v

/-- `w [x; y] = [x; w y]`. -/
noncomputable def Wa (cs : CoxeterSystem M W) (w : W) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  (fun q => (q.1, F16.CoxeterSystem.geometricRepresentation cs w q.2)) '' v

/-- The facets of the complex, as sets of classes. -/
def Fcs (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (Set (Set ((ℤ × B) × (B →₀ ℝ)))) := {A | ∃ C g, IsCl χ st m C ∧ A = fac χ st m C g 0}

/-- `τ(A, A')`: the cone spanned by the vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`. -/
noncomputable def tau (χ : Bicolouring cs) (m : ℕ) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Submodule NNReal ((B →₀ ℝ) × (B →₀ ℝ)) :=
  Submodule.span NNReal (rv χ m false '' A ∪ rv χ m true '' A')

end Defs3

section Sym

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem rr_phv (b : Bool) (x : ℤ × B) (y : V) : rr χ m b (x, y) = ROTCM.phv (m * χ.order) ((m : ℤ) * x.1 + FUSSRAY.bt b) y := by
  unfold rr
  rw [ROTCM.rotL_apply]
  unfold ROTCM.phv
  dsimp only
  have e : (((m * x.1 + FUSSRAY.bt b : ℤ)) : ℝ) = (m : ℝ) * (x.1 : ℝ) + if b = true then 1 else 0 := by unfold FUSSRAY.bt; cases b <;> simp
  rw [e, smul_zero, smul_zero, sub_zero, _root_.add_zero]
  push_cast
  rfl

theorem rr_sh (b : Bool) (k : ℤ) (x : ℤ × B) (y : V) : rr χ m b (shk χ st m k x, sgv ((m : ℤ) * k) y) = rr χ m b (x, y) := by
  rw [rr_phv, rr_phv, sh_fst', ← phv_sg (m * χ.order) (m * x.1 + FUSSRAY.bt b) (m * k) y]
  congr 1
  unfold Lp; push_cast; ring

theorem rv_cl (b : Bool) (x : ℤ × B) (y : V) : rv χ m b (cl χ st m x y) = rr χ m b (x, y) := by
  have h : (cl χ st m x y).Nonempty := ⟨_, cl_self χ x y⟩
  unfold rv
  rw [dif_pos h]
  obtain ⟨k, hk⟩ := h.some_mem
  rw [hk]; exact rr_sh χ b k x y

include hM hst in
theorem st_st (i : B) : st (st i) = i := by rw [st_pe hM χ hst]; exact HXR3EVENAux.pe_pe QQ i

include hM hst in
theorem up_Q (x : ℤ × B) : up χ st x = (x.1 + P1MK.hh QQ, HXR3EVENAux.pe QQ x.2) := by rw [st_pe hM χ hst]; exact up_eq QQ (χ := χ) rfl x

include hM hst in
theorem up_pl' {x : ℤ × B} (hx : IsPl χ x) : IsPl χ (up χ st x) := by
  rw [up_Q hM χ hst]; exact (Pl_iff QQ (χ := χ) rfl _).2 (up_pl QQ ((Pl_iff QQ (χ := χ) rfl _).1 hx))

include hM hst in
theorem dv_up (x : ℤ × B) : dv χ (up χ st x) = -dv χ x := by
  rw [up_Q hM χ hst, dv_eq QQ (χ := χ) rfl, dv_eq QQ (χ := χ) rfl]; exact up_d QQ x

include hM hst in
theorem lv_up (x : ℤ × B) : lv χ (up χ st x) = -lv χ x := by
  rw [up_Q hM χ hst, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl]; exact up_l QQ x

include hM hst in
theorem up_dn (x : ℤ × B) : up χ st (dn χ st x) = x := Prod.ext (by unfold up dn; dsimp only; ring) (st_st hM χ hst x.2)

include hM hst in
theorem dn_up (x : ℤ × B) : dn χ st (up χ st x) = x := Prod.ext (by unfold up dn; dsimp only; ring) (st_st hM χ hst x.2)

include hM hst in
theorem dn_pl {x : ℤ × B} (hx : IsPl χ x) : IsPl χ (dn χ st x) := by
  have h := up_pl' hM χ hst hx
  unfold IsPl up at h
  unfold IsPl dn
  dsimp only at h ⊢
  rw [h, show (x.1 + (χ.order : ℤ)) % 2 = (x.1 - χ.order) % 2 by omega]

include hM hst in
theorem dv_dn (x : ℤ × B) : dv χ (dn χ st x) = -dv χ x := by
  have h := dv_up hM χ hst (dn χ st x); rw [up_dn hM χ hst] at h; rw [h, neg_neg]

include hM hst in
theorem lv_dn (x : ℤ × B) : lv χ (dn χ st x) = -lv χ x := by
  have h := lv_up hM χ hst (dn χ st x); rw [up_dn hM χ hst] at h; rw [h, neg_neg]

include hM hst in
theorem sh_up (k : ℤ) (x : ℤ × B) : shk χ st m k (up χ st x) = up χ st (shk χ st m k x) := by
  unfold shk up; dsimp only; refine Prod.ext (by dsimp only; ring) ?_
  dsimp only; split_ifs <;> rfl

include hM hst in
theorem sh_dn (k : ℤ) (x : ℤ × B) : shk χ st m k (dn χ st x) = dn χ st (shk χ st m k x) := by
  unfold shk dn; dsimp only; refine Prod.ext (by dsimp only; ring) ?_
  dsimp only; split_ifs <;> rfl

theorem br_br (x : ℤ × B) : br (br x) = x := Prod.ext (neg_neg _) rfl

theorem sh_br (k : ℤ) (x : ℤ × B) : shk χ st m k (br x) = br (shk χ st m (-k) x) := by
  unfold shk br; dsimp only; refine Prod.ext (by dsimp only; ring) ?_
  have : Even ((m : ℤ) * k) ↔ Even ((m : ℤ) * -k) := by rw [mul_neg, even_neg]
  dsimp only; by_cases h : Even ((m : ℤ) * k)
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun e => h (this.2 e))]

theorem br_pl {x : ℤ × B} (hx : IsPl χ x) : IsPl χ (br x) := by
  unfold IsPl br at *; rw [hx]; dsimp only; rw [show (-x.1) % 2 = x.1 % 2 by omega]

theorem col_sq (b : Bool) (v : V) : ρ cs (χ.prod b) (ρ cs (χ.prod b) v) = v := by rw [← rho_mul, HXT190.colour_prod_sq, rho_one]

include hM in
theorem lv_br {x : ℤ × B} (hx : IsPl χ x) : lv χ (br x) = ρ cs (χ.prod true) (lv χ x) := by
  rw [lv_eq QQ (χ := χ) rfl (m := 1) le_rfl, lv_eq QQ (χ := χ) rfl (m := 1) le_rfl, pr_J QQ (χ := χ) rfl]
  exact FUSSFAN.lq_neg QQ ((Pl_iff QQ (χ := χ) rfl _).1 hx)

include hM in
theorem bk_br {x y : ℤ × B} (hx : IsPl χ x) (hy : IsPl χ y) : bk χ (br x) (br y) = bk χ y x := by
  have h1 : ρ cs gg (ρ cs (χ.prod true) (lv χ x)) = ρ cs (χ.prod false) (lv χ x) := by rw [rho_mul, col_sq]
  have h2 : ip M (dv χ (br x)) (lv χ (br y)) = ip M (lv χ x) (lv χ y) - ip M (lv χ x) (ρ cs gg (lv χ y)) := by
    rw [dl hM χ (br_pl χ hx), lv_br hM χ hx, lv_br hM χ hy, h1, map_sub, LinearMap.sub_apply, ip_rho]
    congr 1
    rw [← ip_rho cs (χ.prod false), col_sq, rho_mul]
  have h3 := e3 hM χ hy hx
  rw [dl hM χ hx, map_sub, LinearMap.sub_apply, ip_rho] at h3
  have h4 : bk χ x y = ip M (lv χ x) (lv χ y) - ip M (ρ cs gg (lv χ x)) (lv χ y) := by unfold bk; rw [dl hM χ hx, map_sub, LinearMap.sub_apply]
  unfold bk at h3 ⊢
  rw [h2]; linarith

include hM hst in
theorem bk_up (x y : ℤ × B) : bk χ (up χ st x) (up χ st y) = bk χ x y := by
  unfold bk; rw [dv_up hM χ hst, lv_up hM χ hst]; simp

include hM hst in
theorem bk_dn (x y : ℤ × B) : bk χ (dn χ st x) (dn χ st y) = bk χ x y := by
  unfold bk; rw [dv_dn hM χ hst, lv_dn hM χ hst]; simp

theorem sgv_neg (n : ℤ) (y : V) : sgv n (-y) = -sgv n y := by unfold sgv; split_ifs <;> simp

theorem sgv_neg' (n : ℤ) (y : V) : sgv (-n) y = sgv n y := sgv_congr (by simp) y

include hM hst in
theorem Rm_cl (x : ℤ × B) (y : V) : Rm χ st (cl χ st m x y) = cl χ st m (dn χ st x) (-y) := by
  ext p; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by dsimp only; rw [sh_dn hM χ hst, sgv_neg]⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, by dsimp only; rw [sh_dn hM χ hst, sgv_neg]⟩

theorem S1_cl (x : ℤ × B) (y : V) : S1 (cl χ st m x y) = cl χ st m (br x) y := by
  ext p; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨-k, by dsimp only; rw [sh_br, neg_neg, mul_neg, sgv_neg']⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨-k, rfl⟩, by dsimp only; rw [sh_br, mul_neg, sgv_neg']⟩

include hM hst in
theorem S2_cl (x : ℤ × B) (y : V) : S2 χ st (cl χ st m x y) = cl χ st m (up χ st (br x)) (-y) := by
  ext p; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨-k, by dsimp only; rw [sh_up hM χ hst, sh_br, neg_neg, mul_neg, sgv_neg', sgv_neg]⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨-k, rfl⟩, by dsimp only; rw [sh_up hM χ hst, sh_br, mul_neg, sgv_neg', sgv_neg]⟩

theorem Wa_cl (w : W) (x : ℤ × B) (y : V) : Wa cs w (cl χ st m x y) = cl χ st m x (ρ cs w y) := by
  ext p; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by dsimp only; rw [sgv_map]⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, by dsimp only; rw [sgv_map]⟩

include hM hm in
theorem h_le : (χ.order : ℤ) + 1 ≤ LL - 1 := by
  have := ord_pos hM χ
  have h5 : (χ.order : ℤ) ≤ m * χ.order := by nlinarith [(by exact_mod_cast hm : (1 : ℤ) ≤ m)]
  unfold Lp; omega

include hM hm hst in
theorem flipL {a b : ℤ × B} (ha : IsPl χ a) (hb : IsPl χ b) (h : bk χ b a = 0) (g : W) (h0 : 0 ≤ b.1 + LL - a.1) (h1 : b.1 + LL - a.1 ≤ LL - 1) :
    LkV χ st m (cl χ st m a (ρ cs g (lv χ a))) (cl χ st m b (ρ cs g (lv χ b))) := by
  have hr := refl_d (cs := cs) χ b
  refine ⟨a, shk χ st m 1 b, g * (Fw χ b.1 * cs.simple b.2 * (Fw χ b.1)⁻¹), ha, sh_pl' hM χ hst hb 1, by rw [sh_fst']; omega, by rw [sh_fst']; omega, ?_, ?_,
    Or.inr ((e4' hM χ hm hst ha hb).2 h)⟩
  · rw [rho_mul, hr, show ip M (dv χ b) (lv χ a) = 0 from h, zero_smul, sub_zero]
  · rw [← cl_sh hM χ hst 1 b, lv_sh hM χ hm hst, zpow_one, sgv_map, rho_mul, hr, e3 hM χ hb hb, e1 hM χ rfl, if_pos rfl]
    congr 3
    rw [dl hM χ hb]; module

include hM hm hst in
theorem lk_R {v v' : Set ((ℤ × B) × V)} (h : LkV χ st m v v') : LkV χ st m (Rm χ st v') v := by
  obtain ⟨x, x', g, hx, hx', h0, h1, rfl, rfl, h2⟩ := h
  have e : Rm χ st (cl χ st m x' (ρ cs g (lv χ x'))) = cl χ st m (dn χ st x') (ρ cs g (lv χ (dn χ st x'))) := by
    rw [Rm_cl hM χ hst, lv_dn hM χ hst, map_neg]
  rw [e]
  have ht : (dn χ st x').1 = x'.1 - χ.order := rfl
  by_cases h3 : x'.1 - x.1 ≤ χ.order
  · exact ⟨dn χ st x', x, g, dn_pl hM χ hst hx', hx, by omega, by have := h_le hM χ hm; omega, rfl, rfl, Or.inl (by omega)⟩
  · refine flipL hM χ hm hst (dn_pl hM χ hst hx') hx ?_ g (by omega) (by omega)
    unfold bk; rw [lv_dn hM χ hst, map_neg]
    have := h2.resolve_left h3
    unfold bk at this; rw [this, neg_zero]

include hM hm hst in
theorem lk_S {v v' : Set ((ℤ × B) × V)} (h : LkV χ st m v v') : LkV χ st m (S1 v) (S2 χ st v') := by
  obtain ⟨x, x', g, hx, hx', h0, h1, rfl, rfl, h2⟩ := h
  have k1 : ∀ {z : ℤ × B}, IsPl χ z → ρ cs (g * χ.prod true) (lv χ (br z)) = ρ cs g (lv χ z) := fun hz => by rw [lv_br hM χ hz, rho_mul, col_sq]
  have e : S2 χ st (cl χ st m x' (ρ cs g (lv χ x'))) = cl χ st m (up χ st (br x')) (ρ cs (g * χ.prod true) (lv χ (up χ st (br x')))) := by
    rw [S2_cl hM χ hst, lv_up hM χ hst, map_neg, k1 hx']
  rw [e, S1_cl, ← k1 hx]
  have ht : (up χ st (br x')).1 = -x'.1 + χ.order := rfl
  have ht' : (br x).1 = -x.1 := rfl
  by_cases h3 : x'.1 - x.1 ≤ χ.order
  · exact ⟨br x, up χ st (br x'), _, br_pl χ hx, up_pl' hM χ hst (br_pl χ hx'), by omega, by have := h_le hM χ hm; omega, rfl, rfl, Or.inl (by omega)⟩
  · refine flipL hM χ hm hst (br_pl χ hx) (up_pl' hM χ hst (br_pl χ hx')) ?_ _ (by omega) (by omega)
    have := h2.resolve_left h3
    rw [← bk_br hM χ hx' hx] at this
    unfold bk at this ⊢; rw [dv_up hM χ hst, map_neg, LinearMap.neg_apply, this, neg_zero]

include hM hm hst in
theorem lk_W (w : W) {v v' : Set ((ℤ × B) × V)} (h : LkV χ st m v v') : LkV χ st m (Wa cs w v) (Wa cs w v') := by
  obtain ⟨x, x', g, hx, hx', h0, h1, rfl, rfl, h2⟩ := h
  exact ⟨x, x', w * g, hx, hx', h0, h1, by rw [Wa_cl, rho_mul], by rw [Wa_cl, rho_mul], h2⟩

end Sym

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Defs4

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The map of Lemma 11.4 (2): the vertex `(a, y)` goes to `[x; ε(a) y]`, `x = p a` the place of the label `a`. -/
noncomputable def Th (χ : Bicolouring cs) (st : B → B) (m : ℕ) (p : (B →₀ ℝ) × ℕ → ℤ × B) (v : FUSS.FussVtx B) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  cl χ st m (p (v.root, v.colour)) (eps χ m (v.root, v.colour) • v.pt)

/-- A facet of `CPF^(m)(W)`: a maximal face. -/
def IsFct [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (f : Finset (FUSS.FussVtx B)) : Prop :=
  f ∈ P1OF.cpfL cs χ m ∧ ∀ f' ∈ P1OF.cpfL cs χ m, f ⊆ f' → f' ⊆ f

/-- The set of the cones `τ(A, A')` of the linked pairs of facets. -/
def Cns (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
  {T | ∃ A ∈ Fcs χ st m, ∃ A' ∈ Fcs χ st m, Linked χ st m A A' ∧ T = (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ)))}

/-- `φ` is an automorphism of the complex on the classes: a bijection of the vertices such that a set of vertices is a facet if and only if its image is a facet. -/
def IsAut (χ : Bicolouring cs) (st : B → B) (m : ℕ) (φ : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ))) : Prop :=
  Set.BijOn φ (Vtx χ st m) (Vtx χ st m) ∧ ∀ A ⊆ Vtx χ st m, (A ∈ Fcs χ st m ↔ φ '' A ∈ Fcs χ st m)

end Defs4

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Sym2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm in
theorem Th_VV {p : V × ℕ → ℤ × B} (hp : ∀ a ∈ FUSS.labelsM cs m, PlOf χ m a (p a)) {x : ℤ × B} (hx : IsPl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ LL - 1) (g : W) :
    Th χ st m p (VV QQ χ m x (HXRF.grp QQ g (lq QQ x))) = cl χ st m x (ρ cs g (lv χ x)) := by
  obtain ⟨a, ha, hc, hpl⟩ := pl_lab hM χ hm hx h0 h1
  have hi := P1MK.cod_icode QQ m ((P1MK.mem_labels QQ m hm).1 ha)
  have hxp : p a = x := pl_uniq hM χ (hp a ha) hpl
  have hvec : P1MK.vec QQ m true (P1MK.code QQ m a) = P1OF.lamL χ a := (HXR3EVENAux.vec_code QQ (χ := χ) rfl hm hc.1).trans (by rw [hi])
  rw [PC_VV QQ (χ := χ) rfl hm hc g]
  unfold Th HXR3EVENAux.cv
  dsimp only
  rw [show ((P1MK.icode QQ m (P1MK.code QQ m a)).1, (P1MK.icode QQ m (P1MK.code QQ m a)).2) = a from hi, hxp, hvec, hpl.2.2, map_smul]
  rfl

include hM hst hm in
theorem cl_lift (x : ℤ × B) (g : W) (k : ℤ) : cl χ st m x (ρ cs g (lv χ x)) = cl χ st m (shk χ st m k x) (ρ cs (g * (gg ^ k)⁻¹) (lv χ (shk χ st m k x))) := by
  rw [← cl_sh hM χ hst k x, lv_sh hM χ hm hst, sgv_map, rho_mul, rho_inv]

include hM hm in
theorem vert_VV (v : FUSS.FussVtx B) : v ∈ F16.verts (P1OF.cpfL cs χ m) ↔ ∃ (x : ℤ × B) (g : W), IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ LL - 1 ∧ v = VV QQ χ m x (HXRF.grp QQ g (lq QQ x)) := by
  have hho := FUSSRAY.hh_order QQ (χ := χ) rfl
  constructor
  · intro hv
    obtain ⟨⟨c, y⟩, hc, ⟨g, hg⟩, rfl⟩ := (FUSSRAY.mem_verts QQ (χ := χ) rfl hm v).1 hv
    dsimp only at hc hg
    subst hg
    obtain ⟨x, hx⟩ := PC_sur QQ (m := m) hc
    have h3 := P1MK.pos_le QQ m hc
    have h4 := hx.2.2.1
    refine ⟨x, g, (Pl_iff QQ (χ := χ) rfl x).2 hx.2.1, by omega, ?_, (PC_VV QQ (χ := χ) rfl hm hx g).symm⟩
    unfold Lp; rw [← hho, ← h4]
    have : (P1MK.pos QQ true c : ℤ) ≤ ((m * P1MK.hh QQ + 1 : ℕ) : ℤ) := by exact_mod_cast h3
    push_cast at this; linarith
  · rintro ⟨x, g, hx, -, -, rfl⟩
    exact (VV_spec QQ (χ := χ) rfl hm ((Pl_iff QQ (χ := χ) rfl x).1 hx) g).1

include hM hst hm in
theorem Th_bij {p : V × ℕ → ℤ × B} (hp : ∀ a ∈ FUSS.labelsM cs m, PlOf χ m a (p a)) :
    Set.BijOn (Th χ st m p) (F16.verts (P1OF.cpfL cs χ m) : Set (FUSS.FussVtx B)) (Vtx χ st m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, g, hx, h0, h1, rfl⟩ := (vert_VV hM χ hm v).1 hv
    exact ⟨x, g, hx, Th_VV hM χ hm hst hp hx h0 h1 g⟩
  · intro v hv v' hv' h
    obtain ⟨x, g, hx, h0, h1, rfl⟩ := (vert_VV hM χ hm v).1 hv
    obtain ⟨x', g', hx', h0', h1', rfl⟩ := (vert_VV hM χ hm v').1 hv'
    rw [Th_VV hM χ hm hst hp hx h0 h1, Th_VV hM χ hm hst hp hx' h0' h1'] at h
    obtain ⟨k, e1, e2⟩ := (cl_iff hM χ hst).1 h
    refine (VV_fib QQ (χ := χ) rfl hm ((Pl_iff QQ (χ := χ) rfl x).1 hx) ((Pl_iff QQ (χ := χ) rfl x').1 hx') g g').2 ⟨k, by rw [e1, shk_Q hM χ hst], ?_⟩
    rw [← lv_eq QQ (χ := χ) rfl hm, ← lv_eq QQ (χ := χ) rfl hm]; exact e2
  · rintro v ⟨x, g, hx, rfl⟩
    obtain ⟨k, h0, h1⟩ := win_ex hM χ (st := st) (m := m) 0 x
    rw [cl_lift hM χ hm hst x g k]
    have hx' := sh_pl' hM χ hst hx (m := m) k
    exact ⟨_, (vert_VV hM χ hm _).2 ⟨_, _, hx', h0, by omega, rfl⟩, Th_VV hM χ hm hst hp hx' h0 (by omega) _⟩

include hM hm in
theorem face_card {f : Finset (FUSS.FussVtx B)} (hf : f ∈ P1OF.cpfL cs χ m) : f.card ≤ Fintype.card B := by
  obtain ⟨Z, g, hZ, rfl⟩ := (face_all QQ (χ := χ) rfl hm 0 f).1 hf
  exact Finset.card_image_le.trans (card_le hM χ ((Cmp_iff QQ (χ := χ) rfl hm 0 Z).2 hZ))

include hM hm in
theorem fct_card {f : Finset (FUSS.FussVtx B)} : IsFct cs χ m f ↔ f ∈ P1OF.cpfL cs χ m ∧ f.card = Fintype.card B := by
  constructor
  · rintro ⟨h, h2⟩
    obtain ⟨f', hf', hs, hc⟩ := FUSSFAN.pure' QQ (χ := χ) rfl hm _ h
    exact ⟨h, by rw [Finset.Subset.antisymm hs (h2 f' hf' hs)]; exact hc⟩
  · rintro ⟨h, h2⟩
    exact ⟨h, fun f' hf' hs => (Finset.eq_of_subset_of_card_le hs (by rw [h2]; exact face_card hM χ hm hf')).symm.subset⟩

include hM hst hm in
theorem Th_fct {p : V × ℕ → ℤ × B} (hp : ∀ a ∈ FUSS.labelsM cs m, PlOf χ m a (p a)) (F : Set (Set ((ℤ × B) × V))) :
    F ∈ Fcs χ st m ↔ ∃ f, IsFct cs χ m f ∧ F = Th χ st m p '' (f : Set (FUSS.FussVtx B)) := by
  have key : ∀ (Z : Finset (ℤ × B)) (g : W), Cmp χ m 0 Z → Th χ st m p '' ((Z.image fun x => VV QQ χ m x (HXRF.grp QQ g (lq QQ x)) : Finset (FUSS.FussVtx B)) : Set (FUSS.FussVtx B)) =
      {v | ∃ a ∈ Z, v = cl χ st m a (ρ cs g (lv χ a))} := by
    intro Z g hZ
    have hZ := (Cmp_def χ).1 hZ
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      exact ⟨x, hx, Th_VV hM χ hm hst hp (hZ.1 x hx).1 (hZ.1 x hx).2.1 (by have := (hZ.1 x hx).2.2; omega) g⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, rfl⟩), Th_VV hM χ hm hst hp (hZ.1 x hx).1 (hZ.1 x hx).2.1 (by have := (hZ.1 x hx).2.2; omega) g⟩
  constructor
  · rintro ⟨C, g, hC, rfl⟩
    have hZ := Wn_Cmp hM χ hC.1 0
    have hZ' := (Cmp_iff QQ (χ := χ) rfl hm 0 _).1 hZ
    refine ⟨_, (fct_card hM χ hm).2 ⟨(face_all QQ (χ := χ) rfl hm 0 _).2 ⟨_, g, hZ', rfl⟩, ?_⟩, (key _ g hZ).symm⟩
    rw [Finset.card_image_of_injOn fun x hx x' hx' h => face_inj QQ (χ := χ) rfl hm hZ' g (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hx') h]
    exact cl_card hM χ hm hst hC 0
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨h1, h2⟩ := (fct_card hM χ hm).1 hf
    obtain ⟨Z, g, hZ', rfl⟩ := (face_all QQ (χ := χ) rfl hm 0 f).1 h1
    have hZ := (Cmp_iff QQ (χ := χ) rfl hm 0 Z).2 hZ'
    have h3 := orb_PC hM χ hm hst hZ
    have h4 := Wn_orb hM χ hm hst hZ
    refine ⟨orb χ st m Z, g, cl_of_card hM χ hm hst h3 0 ?_, ?_⟩
    · rw [h4]; exact le_antisymm (card_le hM χ hZ) (by rw [← h2]; exact Finset.card_image_le)
    · rw [key Z g hZ]; unfold fac; rw [h4]

include hM hst hm in
theorem fac_mem {C : Set (ℤ × B)} (hC : IsCl χ st m C) (g : W) (s : ℤ) : fac χ st m C g s ∈ Fcs χ st m := by
  obtain ⟨y, f, h, -⟩ := fct_ex hM χ hm hst hC g s
  exact ⟨C, f 0, hC, fct_fac hM χ hm hst h 0⟩

include hM hst hm in
theorem fcs_ex {A : Set (Set ((ℤ × B) × V))} (hA : A ∈ Fcs χ st m) : ∃ C y f, Fct χ st m C y f A := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  obtain ⟨y, f, h, -⟩ := fct_ex hM χ hm hst hC g 0
  exact ⟨C, y, f, h⟩

theorem cl_map {φ ψ : ℤ × B → ℤ × B} (h1 : ∀ x, φ (ψ x) = x) (h2 : ∀ x, ψ (φ x) = x) (hφ : ∀ C, IsPC χ st m C → IsPC χ st m (φ '' C))
    (hψ : ∀ C, IsPC χ st m C → IsPC χ st m (ψ '' C)) {C : Set (ℤ × B)} (hC : IsCl χ st m C) : IsCl χ st m (φ '' C) := by
  refine ⟨hφ C hC.1, fun D hD hs => ?_⟩
  have h3 : C ⊆ ψ '' D := fun x hx => ⟨φ x, hs ⟨x, hx, rfl⟩, h2 x⟩
  have h4 := hC.2 (hψ D hD) h3
  intro z hz
  exact ⟨ψ z, h4 ⟨z, hz, rfl⟩, h1 z⟩

include hM hst in
theorem PC_up {C : Set (ℤ × B)} (hC : IsPC χ st m C) : IsPC χ st m (up χ st '' C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact up_pl' hM χ hst (hC.pl x hx)
  · rintro _ ⟨x, hx, rfl⟩ k; exact ⟨_, hC.sh x hx k, (sh_up hM χ hst k x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne x' y' ⟨k, rfl⟩ ⟨j, rfl⟩ h0 h1
    rw [sh_up hM χ hst, sh_up hM χ hst, bk_up hM χ hst]
    rw [sh_up hM χ hst, sh_up hM χ hst] at h0 h1
    refine hC.cp x hx y hy (fun ⟨i, e⟩ => hne ⟨i, by rw [sh_up hM χ hst, e]⟩) _ _ ⟨k, rfl⟩ ⟨j, rfl⟩ ?_ ?_ <;> unfold up at h0 h1 <;> dsimp only at h0 h1 <;> omega

include hM hst in
theorem PC_dn {C : Set (ℤ × B)} (hC : IsPC χ st m C) : IsPC χ st m (dn χ st '' C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact dn_pl hM χ hst (hC.pl x hx)
  · rintro _ ⟨x, hx, rfl⟩ k; exact ⟨_, hC.sh x hx k, (sh_dn hM χ hst k x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne x' y' ⟨k, rfl⟩ ⟨j, rfl⟩ h0 h1
    rw [sh_dn hM χ hst, sh_dn hM χ hst, bk_dn hM χ hst]
    rw [sh_dn hM χ hst, sh_dn hM χ hst] at h0 h1
    refine hC.cp x hx y hy (fun ⟨i, e⟩ => hne ⟨i, by rw [sh_dn hM χ hst, e]⟩) _ _ ⟨k, rfl⟩ ⟨j, rfl⟩ ?_ ?_ <;> unfold dn at h0 h1 <;> dsimp only at h0 h1 <;> omega

include hM hst hm in
theorem PC_br {C : Set (ℤ × B)} (hC : IsPC χ st m C) : IsPC χ st m (br '' C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact br_pl χ (hC.pl x hx)
  · rintro _ ⟨x, hx, rfl⟩ k; exact ⟨_, hC.sh x hx (-k), (sh_br χ k x).symm⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne x' y' ⟨k, rfl⟩ ⟨j, rfl⟩ h0 h1
    have px := hC.pl _ (hC.sh x hx (-k))
    have py := hC.pl _ (hC.sh y hy (-j))
    rw [sh_br, sh_br, bk_br hM χ py px]
    rw [sh_br, sh_br] at h0 h1
    refine Cp_symm hM χ hm hst (hC.pl x hx) (hC.pl y hy) (hC.cp x hx y hy (fun ⟨i, e⟩ => hne ⟨-i, by rw [sh_br, neg_neg, e]⟩)) _ _ ⟨-j, rfl⟩ ⟨-k, rfl⟩ ?_ ?_ <;>
      unfold br at h0 h1 <;> dsimp only at h0 h1 <;> omega

/-- `R⁻¹ [x; y] = [x[1]; -y]` -/
noncomputable def Ri (χ : Bicolouring cs) (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) := (fun q => (up χ st q.1, -q.2)) '' v

include hM hst in
theorem Ri_cl (x : ℤ × B) (y : V) : Ri χ st (cl χ st m x y) = cl χ st m (up χ st x) (-y) := by
  ext p; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, by dsimp only; rw [sh_up hM χ hst, sgv_neg]⟩
  · rintro ⟨k, rfl⟩; exact ⟨_, ⟨k, rfl⟩, by dsimp only; rw [sh_up hM χ hst, sgv_neg]⟩

include hM hst in
/-- `R [C, g]_s = [C[-1], g]_(s-h)` -/
theorem fac_dn (C : Set (ℤ × B)) (g : W) (s : ℤ) : Rm χ st '' fac χ st m C g s = fac χ st m (dn χ st '' C) g (s - χ.order) := by
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have h := (mem_Wn χ).1 ha
    refine ⟨dn χ st a, (mem_Wn χ).2 ⟨⟨a, h.1, rfl⟩, ?_, ?_⟩, by rw [Rm_cl hM χ hst, lv_dn hM χ hst, map_neg]⟩ <;> unfold dn <;> dsimp only <;> omega
  · rintro ⟨_, ha, rfl⟩
    obtain ⟨⟨a, h1, rfl⟩, h2, h3⟩ := (mem_Wn χ).1 ha
    unfold dn at h2 h3; dsimp only at h2 h3
    exact ⟨_, ⟨a, (mem_Wn χ).2 ⟨h1, by omega, by omega⟩, rfl⟩, by rw [Rm_cl hM χ hst, lv_dn hM χ hst, map_neg]⟩

include hM hst in
theorem fac_up (C : Set (ℤ × B)) (g : W) (s : ℤ) : Ri χ st '' fac χ st m C g s = fac χ st m (up χ st '' C) g (s + χ.order) := by
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have h := (mem_Wn χ).1 ha
    refine ⟨up χ st a, (mem_Wn χ).2 ⟨⟨a, h.1, rfl⟩, ?_, ?_⟩, by rw [Ri_cl hM χ hst, lv_up hM χ hst, map_neg]⟩ <;> unfold up <;> dsimp only <;> omega
  · rintro ⟨_, ha, rfl⟩
    obtain ⟨⟨a, h1, rfl⟩, h2, h3⟩ := (mem_Wn χ).1 ha
    unfold up at h2 h3; dsimp only at h2 h3
    exact ⟨_, ⟨a, (mem_Wn χ).2 ⟨h1, by omega, by omega⟩, rfl⟩, by rw [Ri_cl hM χ hst, lv_up hM χ hst, map_neg]⟩

include hM in
/-- `S_1 [C, g]_s = [C̄, g c_1]_(-s-L+1)` -/
theorem fac_br {C : Set (ℤ × B)} (hC : ∀ x ∈ C, IsPl χ x) (g : W) (s : ℤ) : S1 '' fac χ st m C g s = fac χ st m (br '' C) (g * χ.prod true) (-s - LL + 1) := by
  have k1 : ∀ {z : ℤ × B}, IsPl χ z → ρ cs (g * χ.prod true) (lv χ (br z)) = ρ cs g (lv χ z) := fun hz => by rw [lv_br hM χ hz, rho_mul, col_sq]
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have h := (mem_Wn χ).1 ha
    refine ⟨br a, (mem_Wn χ).2 ⟨⟨a, h.1, rfl⟩, ?_, ?_⟩, by rw [S1_cl, k1 (hC a h.1)]⟩ <;> unfold br <;> dsimp only <;> omega
  · rintro ⟨_, ha, rfl⟩
    obtain ⟨⟨a, h1, rfl⟩, h2, h3⟩ := (mem_Wn χ).1 ha
    unfold br at h2 h3; dsimp only at h2 h3
    exact ⟨_, ⟨a, (mem_Wn χ).2 ⟨h1, by omega, by omega⟩, rfl⟩, by rw [S1_cl, k1 (hC a h1)]⟩

theorem fac_W (C : Set (ℤ × B)) (w g : W) (s : ℤ) : Wa cs w '' fac χ st m C g s = fac χ st m C (w * g) s := by
  ext v; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by rw [Wa_cl, rho_mul]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, by rw [Wa_cl, rho_mul]⟩

include hM hst hm in
theorem fcs_R {A} (hA : A ∈ Fcs χ st m) : Rm χ st '' A ∈ Fcs χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  rw [fac_dn hM χ hst]
  exact fac_mem hM χ hm hst (cl_map χ (dn_up hM χ hst) (up_dn hM χ hst) (fun _ h => PC_dn hM χ hst h) (fun _ h => PC_up hM χ hst h) hC) _ _

include hM hst hm in
theorem fcs_Ri {A} (hA : A ∈ Fcs χ st m) : Ri χ st '' A ∈ Fcs χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  rw [fac_up hM χ hst]
  exact fac_mem hM χ hm hst (cl_map χ (up_dn hM χ hst) (dn_up hM χ hst) (fun _ h => PC_up hM χ hst h) (fun _ h => PC_dn hM χ hst h) hC) _ _

include hM hst hm in
theorem fcs_S1 {A} (hA : A ∈ Fcs χ st m) : S1 '' A ∈ Fcs χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  rw [fac_br hM χ hC.1.pl]
  exact fac_mem hM χ hm hst (cl_map χ br_br br_br (fun _ h => PC_br hM χ hm hst h) (fun _ h => PC_br hM χ hm hst h) hC) _ _

theorem S2_eq (v : Set ((ℤ × B) × V)) : S2 χ st v = Ri χ st (S1 v) := by
  unfold S2 Ri S1; rw [Set.image_image]

include hM hst hm in
theorem fcs_S2 {A} (hA : A ∈ Fcs χ st m) : S2 χ st '' A ∈ Fcs χ st m := by
  have : S2 χ st '' A = Ri χ st '' (S1 '' A) := by rw [Set.image_image]; exact Set.image_congr fun v _ => S2_eq χ v
  rw [this]; exact fcs_Ri hM χ hm hst (fcs_S1 hM χ hm hst hA)

theorem fcs_W (w : W) {A} (hA : A ∈ Fcs χ st m) : Wa cs w '' A ∈ Fcs χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  exact ⟨C, w * g, hC, fac_W χ C w g 0⟩

include hM hst in
theorem vR {v} (hv : v ∈ Vtx χ st m) : Rm χ st v ∈ Vtx χ st m := by
  obtain ⟨x, g, hx, rfl⟩ := hv; exact ⟨dn χ st x, g, dn_pl hM χ hst hx, by rw [Rm_cl hM χ hst, lv_dn hM χ hst, map_neg]⟩

include hM hst in
theorem vRi {v} (hv : v ∈ Vtx χ st m) : Ri χ st v ∈ Vtx χ st m := by
  obtain ⟨x, g, hx, rfl⟩ := hv; exact ⟨up χ st x, g, up_pl' hM χ hst hx, by rw [Ri_cl hM χ hst, lv_up hM χ hst, map_neg]⟩

include hM in
theorem vS1 {v} (hv : v ∈ Vtx χ st m) : S1 v ∈ Vtx χ st m := by
  obtain ⟨x, g, hx, rfl⟩ := hv; exact ⟨br x, g * χ.prod true, br_pl χ hx, by rw [S1_cl, lv_br hM χ hx, rho_mul, col_sq]⟩

include hM hst in
theorem R_Ri {v} (hv : v ∈ Vtx χ st m) : Rm χ st (Ri χ st v) = v := by
  obtain ⟨x, g, hx, rfl⟩ := hv; rw [Ri_cl hM χ hst, Rm_cl hM χ hst, dn_up hM χ hst, neg_neg]

include hM hst in
theorem Ri_R {v} (hv : v ∈ Vtx χ st m) : Ri χ st (Rm χ st v) = v := by
  obtain ⟨x, g, hx, rfl⟩ := hv; rw [Rm_cl hM χ hst, Ri_cl hM χ hst, up_dn hM χ hst, neg_neg]

theorem S1_S1 {v} (hv : v ∈ Vtx χ st m) : S1 (S1 v) = v := by
  obtain ⟨x, g, hx, rfl⟩ := hv; rw [S1_cl, S1_cl, br_br]

theorem br_dn (x : ℤ × B) : br (dn χ st x) = up χ st (br x) := by unfold br dn up; exact Prod.ext (by dsimp only; ring) rfl

theorem br_up (x : ℤ × B) : br (up χ st x) = dn χ st (br x) := by unfold br dn up; exact Prod.ext (by dsimp only; ring) rfl

include hM hst in
/-- `S_1 R S_1 = R⁻¹` -/
theorem S1RS1 {v} (hv : v ∈ Vtx χ st m) : S1 (Rm χ st (S1 v)) = Ri χ st v := by
  obtain ⟨x, g, hx, rfl⟩ := hv; rw [S1_cl, Rm_cl hM χ hst, S1_cl, Ri_cl hM χ hst, br_dn, br_br]

include hM hst in
theorem S2_S2 {v} (hv : v ∈ Vtx χ st m) : S2 χ st (S2 χ st v) = v := by
  obtain ⟨x, g, hx, rfl⟩ := hv; rw [S2_cl hM χ hst, S2_cl hM χ hst, br_up, br_br, up_dn hM χ hst, neg_neg]

theorem aut_gen {φ ψ : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ))} (h1 : ∀ v ∈ Vtx χ st m, φ v ∈ Vtx χ st m) (h2 : ∀ v ∈ Vtx χ st m, ψ v ∈ Vtx χ st m)
    (h3 : ∀ v ∈ Vtx χ st m, ψ (φ v) = v) (h4 : ∀ v ∈ Vtx χ st m, φ (ψ v) = v) (h5 : ∀ A ∈ Fcs χ st m, φ '' A ∈ Fcs χ st m) (h6 : ∀ A ∈ Fcs χ st m, ψ '' A ∈ Fcs χ st m) :
    IsAut χ st m φ := by
  refine ⟨⟨h1, fun v hv v' hv' e => by rw [← h3 v hv, ← h3 v' hv', e], fun v hv => ⟨ψ v, h2 v hv, h4 v hv⟩⟩, fun A hA => ⟨h5 A, fun h => ?_⟩⟩
  have := h6 _ h
  rwa [Set.image_image, Set.image_congr fun v hv => h3 v (hA hv), Set.image_id'] at this

include hM hst hm in
theorem aut_R : IsAut χ st m (Rm χ st) :=
  aut_gen χ (fun _ h => vR hM χ hst h) (fun _ h => vRi hM χ hst h) (fun _ h => Ri_R hM χ hst h) (fun _ h => R_Ri hM χ hst h) (fun _ h => fcs_R hM χ hm hst h) (fun _ h => fcs_Ri hM χ hm hst h)

include hM hst hm in
theorem aut_S1 : IsAut χ st m S1 :=
  aut_gen χ (fun _ h => vS1 hM χ h) (fun _ h => vS1 hM χ h) (fun _ h => S1_S1 χ h) (fun _ h => S1_S1 χ h) (fun _ h => fcs_S1 hM χ hm hst h) (fun _ h => fcs_S1 hM χ hm hst h)

include hM hst hm in
theorem aut_S2 : IsAut χ st m (S2 χ st) := by
  have hv : ∀ v ∈ Vtx χ st m, S2 χ st v ∈ Vtx χ st m := fun v h => by rw [S2_eq]; exact vRi hM χ hst (vS1 hM χ h)
  exact aut_gen χ hv hv (fun _ h => S2_S2 hM χ hst h) (fun _ h => S2_S2 hM χ hst h) (fun _ h => fcs_S2 hM χ hm hst h) (fun _ h => fcs_S2 hM χ hm hst h)

include hM hst in
theorem R_iter (n : ℕ) (x : ℤ × B) (y : V) : (Rm χ st)^[n] (cl χ st m x y) = cl χ st m (x.1 - n * χ.order, if Even (n : ℤ) then x.2 else st x.2) (sgv n y) := by
  induction n with
  | zero => simp [sgv_even]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Rm_cl hM χ hst]
    have hs := st_st hM χ hst
    congr 1
    · unfold dn; dsimp only
      refine Prod.ext (by dsimp only; push_cast; ring) ?_
      dsimp only
      by_cases h : Even n
      · have h' : ¬ Even (n + 1) := by rw [Nat.not_even_iff_odd]; exact h.add_one
        rw [if_pos (by exact_mod_cast h), if_neg (by exact_mod_cast h')]
      · have h' : Even (n + 1) := by rw [Nat.not_even_iff_odd] at h; exact h.add_one
        rw [if_neg (by exact_mod_cast h), if_pos (by exact_mod_cast h'), hs]
    · by_cases h : Even n
      · have h' : ¬ Even (n + 1) := by rw [Nat.not_even_iff_odd]; exact h.add_one
        rw [sgv_even (by exact_mod_cast h), sgv_odd (by exact_mod_cast h')]
      · have h' : Even (n + 1) := by rw [Nat.not_even_iff_odd] at h; exact h.add_one
        rw [sgv_odd (by exact_mod_cast h), sgv_even (by exact_mod_cast h'), neg_neg]

include hM hst in
theorem R_L {v} (hv : v ∈ Vtx χ st m) : (Rm χ st)^[m * χ.order + 2] v = v := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  rw [R_iter hM χ hst]
  have hp : Even (((m * χ.order + 2 : ℕ)) : ℤ) ↔ Even ((m : ℤ) * -(χ.order : ℤ)) := by push_cast; rw [mul_neg, even_neg]; simp [Int.even_add]
  have h := cl_sh hM χ hst (m := m) (-(χ.order : ℤ)) x (ρ cs g (lv χ x))
  rw [← h]
  congr 1
  · unfold shk; refine Prod.ext (by dsimp only; push_cast; ring) ?_
    dsimp only
    by_cases h1 : Even ((m : ℤ) * -(χ.order : ℤ))
    · rw [if_pos (hp.2 h1), if_pos h1]
    · rw [if_neg (fun e => h1 (hp.1 e)), if_neg h1]
  · exact sgv_congr hp _

end Sym2

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Defs5

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The lift of the `m`-label of `a` in the window `[s, s + L - 1]`. -/
noncomputable def lif (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (a : ℤ × B) : ℤ × B := shk χ st m (-((a.1 - s) / Lp χ m)) a

/-- `x` lists the `m`-labels of `C`, each once, each by one of its lifts. -/
def Enu (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (x : B → ℤ × B) : Prop := (∀ i, x i ∈ C) ∧ ∀ a ∈ C, ∃! i, SL χ st m (x i) a

/-- `E_ab = t_b + 1 - t_a`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`. -/
noncomputable def Eab (χ : Bicolouring cs) (st : B → B) (m : ℕ) (a b : ℤ × B) : ℤ := b.1 + 1 - (lif χ st m (b.1 - Lp χ m + 1) a).1

/-- The matrix `(G_ab)`, `a ∈ C`, `b ∈ D` `m`-labels, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`. -/
noncomputable def Gm (χ : Bicolouring cs) (st : B → B) (m : ℕ) (G : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) : Matrix B B ℝ :=
  Matrix.of fun i j => G (lif χ st m ((y j).1 - Lp χ m + 1) (x i)) (y j)

/-- The matrix `(K_ba)`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`. -/
noncomputable def Km (χ : Bicolouring cs) (st : B → B) (m : ℕ) (K : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) : Matrix B B ℝ :=
  Matrix.of fun j i => K (lif χ st m (x i).1 (y j)) (x i)

end Defs5

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Tra

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM in
theorem lif_win (s : ℤ) (a : ℤ × B) : s ≤ (lif χ st m s a).1 ∧ (lif χ st m s a).1 ≤ s + LL - 1 := by
  have hL := L_pos hM χ (m := m)
  unfold lif; rw [sh_fst']
  constructor
  · nlinarith [Int.emod_nonneg (a.1 - s) hL.ne', Int.emod_add_mul_ediv (a.1 - s) LL]
  · nlinarith [Int.emod_lt_of_pos (a.1 - s) hL, Int.emod_add_mul_ediv (a.1 - s) LL]

theorem lif_SL (s : ℤ) (a : ℤ × B) : SL χ st m a (lif χ st m s a) := ⟨_, rfl⟩

include hM hst in
theorem lif_eq {s : ℤ} {a a' : ℤ × B} (h : SL χ st m a a') (h1 : s ≤ a'.1 ∧ a'.1 ≤ s + LL - 1) : lif χ st m s a = a' :=
  win_ne hM χ (lif_win hM χ s a) h1 (SL_trans hM χ hst (SL_symm hM χ hst (lif_SL χ s a)) h)

include hM in
theorem lif_mem {C : Set (ℤ × B)} (hC : IsPC χ st m C) (s : ℤ) {a : ℤ × B} (ha : a ∈ C) : lif χ st m s a ∈ Wn χ m C s := (mem_Wn χ).2 ⟨hC.sh a ha _, lif_win hM χ s a⟩

variable {C D : Set (ℤ × B)} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

include hM hst in
theorem sum_Wn {E : Type} [AddCommMonoid E] (hC : IsPC χ st m C) (hx : Enu χ st m C x) (s : ℤ) (F : ℤ × B → E) :
    ∑ a ∈ Wn χ m C s, F a = ∑ i, F (lif χ st m s (x i)) := by
  symm
  refine Finset.sum_bij (fun i _ => lif χ st m s (x i)) (fun i _ => lif_mem hM χ hC s (hx.1 i)) ?_ ?_ fun _ _ => rfl
  · intro i _ j _ h
    obtain ⟨k, -, hk⟩ := hx.2 _ (hC.sh _ (hx.1 i) (-(((x i).1 - s) / LL)))
    rw [hk i (lif_SL χ s (x i)), hk j (by change SL χ st m (x j) (lif χ st m s (x i)); rw [h]; exact lif_SL χ s (x j))]
  · intro a ha
    have h := (mem_Wn χ).1 ha
    obtain ⟨i, hi, -⟩ := hx.2 a h.1
    exact ⟨i, Finset.mem_univ _, lif_eq hM χ hst hi h.2⟩

include hM hst in
theorem enu_inj (hC : IsPC χ st m C) (hx : Enu χ st m C x) (s : ℤ) : Function.Injective fun i => lif χ st m s (x i) := by
  intro i j h
  obtain ⟨k, -, hk⟩ := hx.2 _ (hC.sh _ (hx.1 i) (-(((x i).1 - s) / LL)))
  rw [hk i (lif_SL χ s (x i)), hk j (by dsimp only at h ⊢; change SL χ st m (x j) (lif χ st m s (x i)); rw [h]; exact lif_SL χ s (x j))]

include hM hst in
theorem enu_img (hC : IsPC χ st m C) (hx : Enu χ st m C x) (s : ℤ) : Finset.univ.image (fun i => lif χ st m s (x i)) = Wn χ m C s := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact lif_mem hM χ hC s (hx.1 i)
  · intro ha
    have h := (mem_Wn χ).1 ha
    obtain ⟨i, hi, -⟩ := hx.2 a h.1
    exact ⟨i, lif_eq hM χ hst hi h.2⟩

include hM hst in
theorem enu_lif (hC : IsPC χ st m C) (hx : Enu χ st m C x) (s : ℤ) : Enu χ st m C fun i => lif χ st m s (x i) := by
  refine ⟨fun i => hC.sh _ (hx.1 i) _, fun a ha => ?_⟩
  obtain ⟨i, hi, hu⟩ := hx.2 a ha
  exact ⟨i, SL_trans hM χ hst (SL_symm hM χ hst (lif_SL χ s (x i))) hi, fun j hj => hu j (SL_trans hM χ hst (lif_SL χ s (x j)) hj)⟩

include hM hst hm in
theorem enu_ex (hC : IsCl χ st m C) : ∃ x, Enu χ st m C x := by
  have h := cl_card hM χ hm hst hC 0
  let e : Wn χ m C 0 ≃ B := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨fun i => (e.symm i : ℤ × B), fun i => ((mem_Wn χ).1 (e.symm i).2).1, fun a ha => ?_⟩
  have h1 := lif_mem hM χ hC.1 0 ha
  refine ⟨e ⟨_, h1⟩, by dsimp only; rw [Equiv.symm_apply_apply]; exact SL_symm hM χ hst (lif_SL χ 0 a), fun j hj => ?_⟩
  rw [← Equiv.symm_apply_eq]
  exact Subtype.ext (lif_eq hM χ hst (SL_symm hM χ hst hj) ((mem_Wn χ).1 (e.symm j).2).2).symm

include hM hst hm in
/-- the numbers `G_ab` do not depend on the lifts -/
theorem G_sh (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hG : IsG χ m C D G) (k : ℤ) {a b : ℤ × B} (hb : b ∈ D) (ha : a ∈ Wn χ m C (b.1 - LL + 1)) :
    G (shk χ st m k a) (shk χ st m k b) = G a b := by
  have hb' := hD.sh b hb k
  have hbij : ∀ F : ℤ × B → V, ∑ a ∈ Wn χ m C ((shk χ st m k b).1 - LL + 1), F a = ∑ a ∈ Wn χ m C (b.1 - LL + 1), F (shk χ st m k a) := by
    intro F
    symm
    refine Finset.sum_bij (fun a _ => shk χ st m k a) ?_ ?_ ?_ fun _ _ => rfl
    · intro a ha
      have h := (mem_Wn χ).1 ha
      exact (mem_Wn χ).2 ⟨hC.sh a h.1 k, by rw [sh_fst', sh_fst']; linarith, by rw [sh_fst', sh_fst']; linarith⟩
    · intro a _ a' _ h
      have := congrArg (shk χ st m (-k)) h
      rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this
    · intro a ha
      have h := (mem_Wn χ).1 ha
      rw [sh_fst'] at h
      exact ⟨shk χ st m (-k) a, (mem_Wn χ).2 ⟨hC.sh a h.1 _, by rw [sh_fst']; linarith, by rw [sh_fst']; linarith⟩, by rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']⟩
  have h1 := hG _ hb'
  rw [hbij, dv_sh hM χ hst, hG b hb, map_sum, sgv_sg, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  have h2 := d_zero hM χ (Wn_Cmp hM χ hC (b.1 - LL + 1)) (fun a => sg ((m : ℤ) * k) * (G a b - G (shk χ st m k a) (shk χ st m k b))) (by
    have hinj : ∀ v : V, sg ((m : ℤ) * k) • sg ((m : ℤ) * k) • v = v := fun v => by rw [smul_smul, sg_sq, one_smul]
    have h3 : ρ cs (gg ^ k) (∑ a ∈ Wn χ m C (b.1 - LL + 1), (sg ((m : ℤ) * k) * (G a b - G (shk χ st m k a) (shk χ st m k b))) • dv χ a) = 0 := by
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dv_sh hM χ hst, sgv_sg, map_smul, map_smul]; module
    have h4 := congrArg (ρ cs (gg ^ k)⁻¹) h3
    rwa [rho_inv, map_zero] at h4) a ha
  have h5 := (mul_eq_zero.1 h2).resolve_left (sg_ne _)
  linarith

include hM hst hm in
theorem K_sh (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hK : IsK χ m C D K) (k : ℤ) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ Wn χ m D a.1) :
    K (shk χ st m k b) (shk χ st m k a) = K b a := by
  have ha' := hC.sh a ha k
  have hbij : ∀ F : ℤ × B → V, ∑ b ∈ Wn χ m D (shk χ st m k a).1, F b = ∑ b ∈ Wn χ m D a.1, F (shk χ st m k b) := by
    intro F
    symm
    refine Finset.sum_bij (fun a _ => shk χ st m k a) ?_ ?_ ?_ fun _ _ => rfl
    · intro a ha
      have h := (mem_Wn χ).1 ha
      exact (mem_Wn χ).2 ⟨hD.sh a h.1 k, by rw [sh_fst', sh_fst']; linarith, by rw [sh_fst', sh_fst']; linarith⟩
    · intro a _ a' _ h
      have := congrArg (shk χ st m (-k)) h
      rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this
    · intro a ha
      have h := (mem_Wn χ).1 ha
      rw [sh_fst'] at h
      exact ⟨shk χ st m (-k) a, (mem_Wn χ).2 ⟨hD.sh a h.1 _, by rw [sh_fst']; linarith, by rw [sh_fst']; linarith⟩, by rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']⟩
  have h1 := hK _ ha'
  rw [hbij, dv_sh hM χ hst, hK a ha, map_sum, sgv_sg, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  have h2 := d_zero hM χ (Wn_Cmp hM χ hD a.1) (fun b => sg ((m : ℤ) * k) * (K b a - K (shk χ st m k b) (shk χ st m k a))) (by
    have h3 : ρ cs (gg ^ k) (∑ b ∈ Wn χ m D a.1, (sg ((m : ℤ) * k) * (K b a - K (shk χ st m k b) (shk χ st m k a))) • dv χ b) = 0 := by
      rw [map_sum, ← h1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dv_sh hM χ hst, sgv_sg, map_smul, map_smul]; module
    have h4 := congrArg (ρ cs (gg ^ k)⁻¹) h3
    rwa [rho_inv, map_zero] at h4) b hb
  have h5 := (mul_eq_zero.1 h2).resolve_left (sg_ne _)
  linarith

include hM hst in
theorem lif_sh (k k' : ℤ) (s : ℤ) (a : ℤ × B) : lif χ st m (s + k * LL) (shk χ st m k' a) = shk χ st m k (lif χ st m s a) := by
  refine lif_eq hM χ hst (SL_trans hM χ hst (SL_symm hM χ hst ⟨k', rfl⟩) (SL_trans hM χ hst (lif_SL χ s a) ⟨k, rfl⟩)) ?_
  have := lif_win hM χ (st := st) (m := m) s a
  rw [sh_fst']; constructor <;> linarith [this.1, this.2]

include hM hst hm in
/-- the matrix `(G_ab)` does not depend on the lifts in the lists -/
theorem Gm_norm (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hG : IsG χ m C D G) (hx : Enu χ st m C x) (hz : Enu χ st m D z) :
    Gm χ st m G x z = Gm χ st m G (fun i => lif χ st m 0 (x i)) (fun j => lif χ st m 0 (z j)) := by
  ext i j
  unfold Gm
  rw [Matrix.of_apply, Matrix.of_apply]
  set k := -(((z j).1 - 0) / LL) with hk
  have e1 : lif χ st m 0 (z j) = shk χ st m k (z j) := rfl
  beta_reduce
  rw [e1, sh_fst', show (z j).1 + k * LL - LL + 1 = ((z j).1 - LL + 1) + k * LL by ring, show lif χ st m 0 (x i) = shk χ st m (-(((x i).1 - 0) / LL)) (x i) from rfl,
    lif_sh hM χ hst, G_sh hM χ hm hst hC hD hG k (hz.1 j) (lif_mem hM χ hC _ (hx.1 i))]

include hM hst in
theorem Eab_norm (a b : ℤ × B) : Eab χ st m a b = Eab χ st m (lif χ st m 0 a) (lif χ st m 0 b) := by
  unfold Eab
  set k := -((b.1 - 0) / LL) with hk
  have e1 : lif χ st m 0 b = shk χ st m k b := rfl
  rw [e1, sh_fst', show b.1 + k * LL - LL + 1 = (b.1 - LL + 1) + k * LL by ring]
  conv_rhs => rw [show lif χ st m 0 a = shk χ st m (-((a.1 - 0) / LL)) a from rfl, lif_sh hM χ hst, sh_fst']
  ring

/-- `(K_ba)` is the inverse matrix of `(G_ab)` -/
theorem GK_one (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hm2 : 2 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K)
    (hx : Enu χ st m C x) (hz : Enu χ st m D z) : Gm χ st m G x z * Km χ st m K x z = 1 := by
  have hm : 1 ≤ m := by omega
  let ix : ℤ × B → B → ℝ := fun a i => if SL χ st m (x i) a then 1 else 0
  let φ : (ℤ × B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := Finsupp.linearCombination ℝ ix
  have hφ : ∀ a, φ (Finsupp.single a 1) = ix a := fun a => by simp [φ]
  have hix : ∀ i s, ix (lif χ st m s (x i)) = fun j => if j = i then 1 else 0 := by
    intro i s; funext j
    simp only [ix]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact lif_SL χ s (x i)⟩ rfl rfl
    obtain ⟨k, -, hk⟩ := hx.2 _ (hx.1 i)
    rw [hk j (SL_trans hM χ hst h (SL_symm hM χ hst (lif_SL χ s (x i)))), hk i (SL_refl χ _)]
  have htb : ∀ j i, ∀ s, φ (tb χ m C G (lif χ st m s (z j))) i = Gm χ st m G x z i j := by
    intro j i s
    unfold tb
    rw [sum_Wn hM χ hst hC hx, map_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [map_smul, hφ, hix, Pi.smul_apply, if_pos rfl, smul_eq_mul, mul_one]
      unfold Gm
      rw [Matrix.of_apply]
      set k := -(((z j).1 - s) / LL) with hk
      have e1 : lif χ st m s (z j) = shk χ st m k (z j) := rfl
      rw [e1, sh_fst', show (z j).1 + k * LL - LL + 1 = ((z j).1 - LL + 1) + k * LL by ring]
      have e2 := lif_sh hM χ hst (m := m) k 0 ((z j).1 - LL + 1) (x i)
      rw [sh_zero'] at e2
      rw [e2, G_sh hM χ hm hst hC hD hG k (hz.1 j) (lif_mem hM χ hC _ (hx.1 i))]
    · intro i' _ hne
      rw [map_smul, hφ, hix, Pi.smul_apply, if_neg hne.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  ext i i'
  have h2 := congrFun (congrArg φ (K_inv χ hM hm2 hC hD h1 hG hK (hx.1 i'))) i
  rw [hφ, sum_Wn hM χ hst hD hz, map_sum, Finset.sum_apply] at h2
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h3 := congrFun (hix i' (x i').1) i
  rw [lif_eq hM χ hst (SL_refl χ _) ⟨le_rfl, by have := L_pos hM χ (m := m); omega⟩] at h3
  rw [h3] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, htb, smul_eq_mul, mul_comm]; rfl

end Tra

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Tr2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

noncomputable def pq (hM : IsIrreducible M) (χ : Bicolouring cs) (x : ℤ × B) : ℤ × (B →₀ ℝ) := FUSSFAN.pp (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) χ x

theorem pq_1 (x : ℤ × B) : (pq hM χ x).1 = x.1 := rfl

theorem lw_pq {x : ℤ × B} (hx : IsPl χ x) : FUSSP1.lw χ (pq hM χ x) = ρ cs (χ.prod false) (lv χ x) := by
  rw [lv_eq QQ (χ := χ) rfl (m := 1) le_rfl, pr_K QQ (χ := χ) rfl]
  exact FUSSFAN.lw_pp QQ (χ := χ) rfl ((Pl_iff QQ (χ := χ) rfl _).1 hx)

include hM hst hm in
theorem lst_pq (hC : IsCl χ st m C) (hx : Enu χ st m C x) (h0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) : FUSSP1.Lst cs χ m fun i => pq hM χ (x i) := by
  have e : ∀ i, lif χ st m 0 (x i) = x i := fun i => lif_eq hM χ hst (SL_refl χ _) (h0 i)
  refine (FUSSFAN.lst_iff QQ (χ := χ) rfl x).2 ⟨?_, ?_⟩
  · have := enu_inj hM χ hst hC.1 hx 0; simp only [e] at this; exact this
  · have h1 := enu_img hM χ hst hC.1 hx 0
    simp only [e] at h1
    have h2 := (Cmp_iff QQ (χ := χ) rfl hm 0 _).1 (Wn_Cmp hM χ hC.1 0)
    rw [← h1] at h2
    convert h2

include hM hst hm in
theorem lkd_pq (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') {a b : ℤ × B} (ha : a ∈ Wn χ m C 0) (hb : b ∈ Wn χ m D 0) :
    FUSSP1.Lkd cs χ m (pq hM χ a, FUSSP1.lw χ (pq hM χ a))
      (pq hM χ b, ρ cs (χ.prod false * (f 0)⁻¹ * f' 0 * χ.prod false) (FUSSP1.lw χ (pq hM χ b))) := by
  have hho := FUSSRAY.hh_order QQ (χ := χ) rfl
  have hV := FUSSFAN.mdl QQ (χ := χ) rfl hm
  have ha' := (mem_Wn χ).1 ha
  have hb' := (mem_Wn χ).1 hb
  have pa := hA.clu.1.pl a ha'.1
  have pb := hA'.clu.1.pl b hb'.1
  have hpl : ∀ {z : ℤ × B}, IsPl χ z → FUSSP1.IsPl cs χ (pq hM χ z) := fun hz => (FUSSFAN.pl_iff QQ (χ := χ) rfl _).2 ⟨_, (Pl_iff QQ (χ := χ) rfl _).1 hz, rfl⟩
  refine FUSSFAN.lkd_of cs χ hM hV hm (hpl pa) (hpl pb) ?_
  obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) a.1 b
  obtain ⟨g, e1, e2, e3⟩ := lk_pair hM χ hm hst hA hA' h ha'.1 (hA'.clu.1.sh b hb'.1 k) (by omega) (by omega)
  have p2 := sh_pl' hM χ hst pb (m := m) k
  have hshp : pq hM χ (shk χ st m k b) = FUSSP1.sh cs χ m k (pq hM χ b) := by
    rw [shk_Q hM χ hst]; exact (FUSSFAN.sh_pp QQ (χ := χ) rfl k b).symm
  have hper : FUSSP1.per χ m = LL := rfl
  refine ⟨pq hM χ a, pq hM χ (shk χ st m k b), χ.prod false * (f 0)⁻¹ * g * χ.prod false, hpl pa, hpl p2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pq_1, pq_1]; omega
  · rw [pq_1, pq_1, hper]; omega
  · rcases e3 with e3 | e3
    · left; rw [pq_1, pq_1]; exact e3
    · right
      have h1 := FUSSFAN.pair_pp QQ (χ := χ) rfl (x := a) ((Pl_iff QQ (χ := χ) rfl _).1 p2)
      refine h1.trans ?_
      unfold bk at e3
      rw [ip_gf, dv_eq QQ (χ := χ) rfl, lv_eq QQ (χ := χ) rfl hm] at e3
      exact (mul_eq_zero.1 e3).resolve_left two_ne_zero
  · congr 1
    rw [lw_pq hM χ pa, rho_mul, col_sq, rho_mul, ← e1, hA.el 0 a ha, rho_mul, rho_inv]
  · rw [FUSSFAN.vt_sh cs χ hM hV (hpl pb) _ (χ.prod false * (f 0)⁻¹ * g * χ.prod false) k ?_, hshp]
    have h2 : FUSSP1.lw χ (pq hM χ (shk χ st m k b)) = ρ cs (χ.prod false) (lv χ (shk χ st m k b)) := lw_pq hM χ p2
    rw [hshp, FUSSFAN.lw_sh cs χ hM] at h2
    have h3 : (((-1 : ℝ) ^ m) ^ k) • ρ cs (χ.prod false * (f 0)⁻¹ * g * χ.prod false) (ρ cs (SGINST.cox cs χ ^ k) (FUSSP1.lw χ (pq hM χ b))) =
        (((-1 : ℝ) ^ m) ^ k) • ρ cs (χ.prod false * (f 0)⁻¹ * f' 0 * χ.prod false) (FUSSP1.lw χ (pq hM χ b)) := by
      have k1 : ρ cs (χ.prod false * (f 0)⁻¹ * g * χ.prod false) (ρ cs (χ.prod false) (lv χ (shk χ st m k b))) = ρ cs (χ.prod false * (f 0)⁻¹) (y' (shk χ st m k b)) := by
        rw [rho_mul, col_sq, rho_mul, ← e2]
      have k2 : ρ cs (χ.prod false * (f 0)⁻¹ * f' 0 * χ.prod false) (FUSSP1.lw χ (pq hM χ b)) = ρ cs (χ.prod false * (f 0)⁻¹) (y' b) := by
        rw [lw_pq hM χ pb, rho_mul, col_sq, rho_mul, ← hA'.el 0 b hb]
      rw [← map_smul, h2, k1, k2, tw_all hM χ hst hA'.clu.1 hA'.tw hb'.1, sgv_map]
      exact (FUSSFAN.sgv_zp QQ m k _).symm
    exact smul_right_injective _ (zpow_ne_zero _ (pow_ne_zero _ (by norm_num))) h3

/-- the coordinates `P` of the vectors of `A'` in the vectors of `A` give the matrix `G` with the signs of the shift -/
theorem Gm_lcM (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) (P : Matrix B B ℝ)
    (hP : ∀ i j, P i j = (if (x i).1 ≤ (z j).1 then 1 else sg m) * Gm χ st m G x z i j) :
    Gm χ st m G x z = FUSSP1.lcM m (fun i => pq hM χ (x i)) (fun i => pq hM χ (z i)) P := by
  ext i j
  unfold FUSSP1.lcM
  rw [Matrix.of_apply, hP, pq_1, pq_1]
  have hpow : (-1 : ℝ) ^ m = sg m := by
    unfold sg; rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow, if_pos (by exact_mod_cast h)]
    · rw [h.neg_one_pow, if_neg (by rw [Int.not_even_iff_odd]; exact_mod_cast h)]
  by_cases h : (x i).1 ≤ (z j).1
  · rw [if_pos h, if_pos h, one_mul]
  · rw [if_neg h, if_neg h, hpow, ← mul_assoc, sg_sq, one_mul]

include hM hst in
/-- the lift of a label of the first window in the window that ends at a label of the first window -/
theorem lif_cases {a b : ℤ × B} (ha : 0 ≤ a.1 ∧ a.1 ≤ 0 + LL - 1) (hb : 0 ≤ b.1 ∧ b.1 ≤ 0 + LL - 1) :
    lif χ st m (b.1 - LL + 1) a = if a.1 ≤ b.1 then a else shk χ st m (-1) a := by
  split_ifs with h
  · exact lif_eq hM χ hst (SL_refl χ a) ⟨by omega, by omega⟩
  · exact lif_eq hM χ hst ⟨-1, rfl⟩ ⟨by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩

theorem GP (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) (hx : Enu χ st m C x) (hz : Enu χ st m D z)
    (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) (j : B) :
    y' (z j) = ∑ i, ((if (x i).1 ≤ (z j).1 then 1 else sg m) * Gm χ st m G x z i j) • y (x i) := by
  rw [G_vec hM χ hm hst hA hA' h hG (hz.1 j), sum_Wn hM χ hst hA.clu.1 hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Gm
  rw [Matrix.of_apply]
  have e := lif_cases hM χ hst (hx0 i) (hz0 j)
  by_cases h1 : (x i).1 ≤ (z j).1
  · rw [if_pos h1] at e; rw [if_pos h1, e, one_mul]
  · rw [if_neg h1] at e
    rw [if_neg h1, e, tw_all hM χ hst hA.clu.1 hA.tw (hx.1 i), sgv_sg, smul_smul]
    congr 1
    rw [mul_comm]; congr 1
    unfold sg; exact if_congr (by simp) rfl rfl

theorem transp (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) (hx : Enu χ st m C x) (hz : Enu χ st m D z)
    (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz0 : ∀ i, 0 ≤ (z i).1 ∧ (z i).1 ≤ 0 + LL - 1) :
    ((Matrix.of fun i j => Real.sin (((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) * Gm χ st m G x z i j).det ≠ 0 ∧
      SignType.sign (Matrix.of fun i j => Real.sin (((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) * Gm χ st m G x z i j).det =
        SignType.sign (Gm χ st m G x z).det) ∧
    ((Gm χ st m G x z)⁻¹ * Gm χ st m G x z = 1 ∧ ∀ j, (∀ i, 0 ≤ (Gm χ st m G x z)⁻¹ j i) ∨ ∀ i, (Gm χ st m G x z)⁻¹ j i ≤ 0) ∧
    ∀ p q : B → ℝ, (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
      (∑ i, (p i * Real.sin ((m : ℝ) * ((x i).1 : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2))) • y (x i)) +
        (∑ j, (q j * Real.sin (((m : ℝ) * ((z j).1 : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2))) • y' (z j)) = 0 →
      (∀ i, p i * Real.sin ((m : ℝ) * ((x i).1 : ℝ) * Real.pi / ((m : ℝ) * χ.order + 2)) = 0) ∧
      ∀ j, q j * Real.sin (((m : ℝ) * ((z j).1 : ℝ) + 1) * Real.pi / ((m : ℝ) * χ.order + 2)) = 0 := by
  have hm : 1 ≤ m := by omega
  have hX := lst_pq hM χ hm hst hA.clu hx hx0
  have hY := lst_pq hM χ hm hst hA'.clu hz hz0
  have wx : ∀ i, x i ∈ Wn χ m C 0 := fun i => (mem_Wn χ).2 ⟨hx.1 i, hx0 i⟩
  have wz : ∀ i, z i ∈ Wn χ m D 0 := fun i => (mem_Wn χ).2 ⟨hz.1 i, hz0 i⟩
  have hL := fun i j => lkd_pq hM χ hm hst hA hA' h (wx i) (wz j)
  set u := χ.prod false * (f 0)⁻¹ * f' 0 * χ.prod false with hu
  have ex : ∀ i, FUSSP1.lw χ (pq hM χ (x i)) = ρ cs (χ.prod false * (f 0)⁻¹) (y (x i)) := fun i => by
    rw [lw_pq hM χ (hA.clu.1.pl _ (hx.1 i)), hA.el 0 _ (wx i), rho_mul, rho_inv]
  have ez : ∀ i, ρ cs u (FUSSP1.lw χ (pq hM χ (z i))) = ρ cs (χ.prod false * (f 0)⁻¹) (y' (z i)) := fun i => by
    rw [lw_pq hM χ (hA'.clu.1.pl _ (hz.1 i)), hA'.el 0 _ (wz i), hu, rho_mul, col_sq]
    exact rho_mul cs (χ.prod false * (f 0)⁻¹) (f' 0) _
  let P : Matrix B B ℝ := Matrix.of fun i j => (if (x i).1 ≤ (z j).1 then 1 else sg m) * Gm χ st m G x z i j
  have hP : ∀ j, ρ cs u (FUSSP1.lw χ (pq hM χ (z j))) = ∑ i, P i j • FUSSP1.lw χ (pq hM χ (x i)) := by
    intro j
    rw [ez, GP χ hM hm hst hA hA' h hG hx hz hx0 hz0 j, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ex]; rfl
  have eG := Gm_lcM χ (G := G) hM hm hst hx0 hz0 P fun i j => rfl
  obtain ⟨-, a2, a3⟩ := FUSSP1.unitProof_FUSSP1 B W M cs hM χ m hm2 _ _ hX hY u hL P hP
  obtain ⟨b1, b2⟩ := FUSSP1.unitProof_FUSSCOH B W M cs hM χ m hm2 _ _ hX hY u hL P hP
  have hc := FUSSP1.unitProof_FUSSPT B W M cs hM χ m hm2 _ _ hX hY u hL
  rw [← eG] at a3 b1 b2
  have eF : (Matrix.of fun i j => Real.sin (((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) * Gm χ st m G x z i j) =
      FUSSP1.fsM χ m (fun i => pq hM χ (x i)) (fun i => pq hM χ (z i)) P := by
    ext i j
    unfold FUSSP1.fsM
    rw [Matrix.of_apply, Matrix.of_apply, pq_1, pq_1]
    change _ = (_ * Gm χ st m G x z i j) * _
    unfold Eab
    rw [lif_cases hM χ hst (hx0 i) (hz0 j)]
    have hd : ((m : ℝ) * χ.order + 2) ≠ 0 := by positivity
    by_cases h1 : (x i).1 ≤ (z j).1
    · rw [if_pos h1, if_pos h1, one_mul, mul_comm]
      congr 2; push_cast; ring
    · rw [if_neg h1, if_neg h1, sh_fst']
      have : ((m : ℝ) * ((((z j).1 + 1 - ((x i).1 + -1 * LL) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2)) =
          ((m : ℝ) * (((z j).1 : ℝ) - ((x i).1 : ℝ)) + 1) * Real.pi / ((m : ℝ) * χ.order + 2) + (m : ℕ) * Real.pi := by
        unfold Lp; push_cast; field_simp; ring
      rw [this, Real.sin_add_nat_mul_pi]
      have hpow : (-1 : ℝ) ^ m = sg m := by
        unfold sg; rcases Nat.even_or_odd m with h | h
        · rw [h.neg_one_pow, if_pos (by exact_mod_cast h)]
        · rw [h.neg_one_pow, if_neg (by rw [Int.not_even_iff_odd]; exact_mod_cast h)]
      rw [hpow]; ring
  refine ⟨by rw [eF]; exact ⟨a2, a3⟩, ⟨b1, b2⟩, fun p q hp hq h0 => ?_⟩
  refine hc p q hp hq ?_
  have h1 := congrArg (ρ cs (χ.prod false * (f 0)⁻¹)) h0
  rw [map_add, map_sum, map_sum, map_zero] at h1
  rw [← h1]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ex]; rfl
  · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ez]; rfl

end Tr2

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Defs6

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- Complex conjugation on `V ⊗ ℂ = V × V`. -/
noncomputable def cjL (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- Multiplication by `ζ = exp(πi/(mh + 2))` on `V ⊗ ℂ`. -/
noncomputable def ze (χ : Bicolouring cs) (m : ℕ) : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := ROTCM.rotL B (Real.pi / ((m : ℝ) * χ.order + 2))

/-- `F` is a face of the cone `T`: the zero set in `T` of a linear form that is `≥ 0` on `T`. -/
def IsFaceOf {E : Type} [AddCommGroup E] [Module ℝ E] (F T : Set E) : Prop := ∃ l : E →ₗ[ℝ] ℝ, (∀ z ∈ T, 0 ≤ l z) ∧ F = {z ∈ T | l z = 0}

/-- `T` is a simplicial cone of dimension `d`: it is spanned by `d` linearly independent vectors. -/
def IsSimp {E : Type} [AddCommGroup E] [Module ℝ E] (T : Set E) (d : ℕ) : Prop := ∃ w : Fin d → E, LinearIndependent ℝ w ∧ T = (Submodule.span NNReal (Set.range w) : Set E)

/-- The fan `Fan_m`: all cones `τ(A, A')` of the linked pairs of facets, and all their faces. -/
def Fanm (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) := {F | ∃ T ∈ Cns χ st m, IsFaceOf F T}

/-- The matrix `(sin((m(E_ab - 1) + 1) φ) G_ab)`, `φ = π/(mh + 2)`. -/
noncomputable def Sm (χ : Bicolouring cs) (st : B → B) (m : ℕ) (G : ℤ × B → ℤ × B → ℝ) (x z : B → ℤ × B) : Matrix B B ℝ :=
  Matrix.of fun i j => Real.sin (((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) * Gm χ st m G x z i j

end Defs6

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Cone

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem mem_cone {ι : Type} [Fintype ι] (w : ι → E) (z : E) : z ∈ (Submodule.span NNReal (Set.range w) : Set E) ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ z = ∑ i, c i • w i := by
  rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨fun i => (c i : ℝ), fun i => (c i).2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨fun i => ⟨c i, hc i⟩, rfl⟩

theorem img_cone (φ : E →ₗ[ℝ] E) (S : Set E) : φ '' (Submodule.span NNReal S : Set E) = (Submodule.span NNReal (φ '' S) : Set E) := by
  have h := Submodule.map_span (φ.restrictScalars NNReal) S
  have h2 := congrArg (fun T : Submodule NNReal E => (T : Set E)) h
  simpa using h2

/-- the faces of a simplicial cone are the cones over the subsets of the generators -/
theorem faces {ι : Type} [Fintype ι] (w : ι → E) (hw : LinearIndependent ℝ w) (F : Set E) :
    IsFaceOf F (Submodule.span NNReal (Set.range w) : Set E) ↔ ∃ S : Set ι, F = (Submodule.span NNReal (w '' S) : Set E) := by
  classical
  have key : ∀ (S : Set ι) (z : E), z ∈ (Submodule.span NNReal (w '' S) : Set E) ↔ ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, i ∉ S → c i = 0) ∧ z = ∑ i, c i • w i := by
    intro S z
    have e : w '' S = Set.range fun i : S => w i := by rw [Set.image_eq_range]
    rw [e, mem_cone]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨fun i => if h : i ∈ S then c ⟨i, h⟩ else 0, fun i => by dsimp only; split_ifs; exacts [hc _, le_rfl], fun i hi => by dsimp only; rw [dif_neg hi], ?_⟩
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => i ∈ S)) fun i _ hi => by beta_reduce; rw [dif_neg (by simpa using hi), zero_smul]]
      rw [Finset.sum_subtype (Finset.univ.filter fun i => i ∈ S) (p := fun i => i ∈ S) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by beta_reduce; rw [dif_pos i.2]
    · rintro ⟨c, hc, h0, rfl⟩
      refine ⟨fun i => c i, fun i => hc i, ?_⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i => i ∈ S)) fun i _ hi => by rw [h0 i (by simpa using hi), zero_smul]]
      rw [Finset.sum_subtype (Finset.univ.filter fun i => i ∈ S) (p := fun i => i ∈ S) (by simp)]
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hw0 : ∀ i, 0 ≤ l (w i) := fun i => hl _ (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨{i | l (w i) = 0}, ?_⟩
    ext z
    rw [key]
    constructor
    · rintro ⟨hz, h0⟩
      obtain ⟨c, hc, rfl⟩ := (mem_cone w z).1 hz
      rw [map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hc i) (hw0 i)).1 h0
      exact ⟨c, hc, fun i hi => (mul_eq_zero.1 (h1 i (Finset.mem_univ i))).resolve_right hi, rfl⟩
    · rintro ⟨c, hc, h0, rfl⟩
      refine ⟨(mem_cone w _).2 ⟨c, hc, rfl⟩, ?_⟩
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases h : l (w i) = 0
      · rw [h, mul_zero]
      · rw [h0 i h, zero_mul]
  · rintro ⟨S, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l : E →ₗ[ℝ] ℝ, ∀ i, l (w i) = if i ∈ S then 0 else 1 := by
      let b := Module.Basis.extend hw.linearIndepOn_id
      have hr : ∀ i, w i ∈ hw.linearIndepOn_id.extend (Set.subset_univ _) := fun i => hw.linearIndepOn_id.subset_extend (Set.subset_univ _) ⟨i, rfl⟩
      refine ⟨b.constr ℝ fun v => if ∃ i ∈ S, w i = v then 0 else 1, fun i => ?_⟩
      have h1 : w i = b ⟨w i, hr i⟩ := by simp [b]
      conv_lhs => rw [h1]
      rw [Module.Basis.constr_basis]
      refine if_congr ⟨?_, fun h => ⟨i, h, rfl⟩⟩ rfl rfl
      rintro ⟨j, hj, e⟩; rw [← hw.injective e]; exact hj
    refine ⟨l, ?_, ?_⟩
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := (mem_cone w z).1 hz
      rw [map_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [map_smul, smul_eq_mul, hl]; exact mul_nonneg (hc i) (by split_ifs <;> norm_num)
    · ext z
      rw [key]
      constructor
      · rintro ⟨c, hc, h0, rfl⟩
        refine ⟨(mem_cone w _).2 ⟨c, hc, rfl⟩, ?_⟩
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, smul_eq_mul, hl]
        by_cases h : i ∈ S
        · rw [if_pos h, mul_zero]
        · rw [h0 i h, zero_mul]
      · rintro ⟨hz, h0⟩
        obtain ⟨c, hc, rfl⟩ := (mem_cone w z).1 hz
        rw [map_sum] at h0
        simp only [map_smul, smul_eq_mul, hl] at h0
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hc i) (by split_ifs <;> norm_num)).1 h0
        refine ⟨c, hc, fun i hi => ?_, rfl⟩
        have := h1 i (Finset.mem_univ i)
        rwa [if_neg hi, mul_one] at this

end Cone

section Fin1

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

/-- Theorem 11.16 -/
theorem sign_law (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) (hx : Enu χ st m C x) (hz : Enu χ st m D z) :
    (Sm χ st m G x z).det ≠ 0 ∧ SignType.sign (Sm χ st m G x z).det = SignType.sign (Gm χ st m G x z).det := by
  have hm : 1 ≤ m := by omega
  have h1 := (transp χ hM hm2 hst hA hA' h hG (enu_lif hM χ hst hA.clu.1 hx 0) (enu_lif hM χ hst hA'.clu.1 hz 0) (fun i => lif_win hM χ 0 _) (fun i => lif_win hM χ 0 _)).1
  have e := Gm_norm hM χ hm hst hA.clu.1 hA'.clu.1 hG hx hz
  unfold Sm
  rw [e]
  simp only [fun i j => Eab_norm hM χ hst (m := m) (x i) (z j)]
  exact h1

/-- Lemma 11.21 -/
theorem K_row (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) {b : ℤ × B} (hb : b ∈ D) :
    (∀ a ∈ Wn χ m C (b.1 - LL + 1), 0 ≤ K b a) ∨ ∀ a ∈ Wn χ m C (b.1 - LL + 1), K b a ≤ 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨x0, hx0⟩ := enu_ex hM χ hm hst hA.clu
  obtain ⟨z0, hz0⟩ := enu_ex hM χ hm hst hA'.clu
  have hx := enu_lif hM χ hst hA.clu.1 hx0 0
  have hz := enu_lif hM χ hst hA'.clu.1 hz0 0
  have h1 := (transp χ hM hm2 hst hA hA' h hG hx hz (fun i => lif_win hM χ 0 _) (fun i => lif_win hM χ 0 _)).2.1
  have h2 := GK_one χ hM hst hm2 hA.clu.1 hA'.clu.1 (lk_ml1 hM χ hm hst hA hA' h) hG hK hx hz
  rw [Matrix.inv_eq_right_inv h2] at h1
  obtain ⟨j, hj, -⟩ := hz.2 b hb
  have key : ∀ a ∈ Wn χ m C (b.1 - LL + 1), ∃ i, K b a = Km χ st m K (fun i => lif χ st m 0 (x0 i)) (fun i => lif χ st m 0 (z0 i)) j i := by
    intro a ha
    have h3 := (mem_Wn χ).1 ha
    obtain ⟨i, ⟨k, hi⟩, -⟩ := hx.2 a h3.1
    refine ⟨i, ?_⟩
    unfold Km
    rw [Matrix.of_apply]
    have e1 := lif_sh hM χ hst (m := m) k 0 (lif χ st m 0 (x0 i)).1 (lif χ st m 0 (z0 j))
    rw [sh_zero'] at e1
    have e2 : a.1 = (lif χ st m 0 (x0 i)).1 + k * LL := by rw [hi, sh_fst']
    rw [← e2] at e1
    have e3 : lif χ st m a.1 (lif χ st m 0 (z0 j)) = b := lif_eq hM χ hst hj ⟨by omega, by omega⟩
    rw [e3] at e1
    rw [← K_sh hM χ hm hst hA.clu.1 hA'.clu.1 hK k (hx.1 i) (lif_mem hM χ hA'.clu.1 _ (hz.1 j)), ← e1, ← hi]
  rcases h1.2 j with h3 | h3
  · left; intro a ha; obtain ⟨i, hi⟩ := key a ha; rw [hi]; exact h3 i
  · right; intro a ha; obtain ⟨i, hi⟩ := key a ha; rw [hi]; exact h3 i

include hM hst in
theorem vert_inj (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) : Function.Injective fun i => cl χ st m (x i) (y (x i)) := by
  intro i j h
  obtain ⟨k, e1, -⟩ := (cl_iff hM χ hst).1 h
  obtain ⟨l, -, hl⟩ := hx.2 _ (hx.1 j)
  rw [hl i ⟨k, e1⟩, hl j (SL_refl χ _)]

include hM hst in
theorem vert_rng (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) : A = Set.range fun i => cl χ st m (x i) (y (x i)) := by
  ext v
  rw [hA.vec]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, ⟨k, rfl⟩, -⟩ := hx.2 a ha
    exact ⟨i, by dsimp only; rw [tw_all hM χ hst hA.clu.1 hA.tw (hx.1 i), cl_sh hM χ hst]⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, hx.1 i, rfl⟩

theorem rr_snd (b : Bool) (p : (ℤ × B) × V) : (rr χ m b p).2 = Real.sin (((m : ℝ) * (p.1.1 : ℝ) + if b then 1 else 0) * Real.pi / ((m : ℝ) * χ.order + 2)) • p.2 := by
  unfold rr; rw [ROTCM.rotL_apply]; dsimp only; rw [smul_zero, _root_.add_zero]; congr 2; ring

include hM hst hm in
theorem enu0_ex (hC : IsCl χ st m C) : ∃ x, Enu χ st m C x ∧ ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1 := by
  obtain ⟨x0, hx0⟩ := enu_ex hM χ hm hst hC
  exact ⟨_, enu_lif hM χ hst hC.1 hx0 0, fun i => lif_win hM χ 0 _⟩

/-- Proposition 11.23 -/
theorem real_pts (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) (hp : ∀ v ∈ A, 0 ≤ p v) (hq : ∀ v ∈ A', 0 ≤ q v)
    (h0 : ((∑ᶠ v ∈ A, p v • rv χ m false v) + ∑ᶠ v ∈ A', q v • rv χ m true v).2 = 0) :
    (∀ v ∈ A, 0 < p v → (rv χ m false v).2 = 0) ∧ ∀ v ∈ A', 0 < q v → (rv χ m true v).2 = 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨x, hx, hxw⟩ := enu0_ex hM χ hm hst hA.clu
  obtain ⟨z, hz, hzw⟩ := enu0_ex hM χ hm hst hA'.clu
  have h1 := (transp χ hM hm2 hst hA hA' h hG hx hz hxw hzw).2.2
  have r1 := vert_rng hM χ hst hA hx
  have r2 := vert_rng hM χ hst hA' hz
  have i1 := vert_inj hM χ hst hA hx
  have i2 := vert_inj hM χ hst hA' hz
  subst r1 r2
  rw [finsum_mem_range i1, finsum_mem_range i2, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Prod.snd_add, Prod.snd_sum, Prod.snd_sum] at h0
  simp only [rv_cl, Prod.smul_snd, rr_snd, smul_smul, if_true, Bool.false_eq_true, if_false, _root_.add_zero] at h0
  obtain ⟨h2, h3⟩ := h1 (fun i => p (cl χ st m (x i) (y (x i)))) (fun j => q (cl χ st m (z j) (y' (z j)))) (fun i => hp _ ⟨i, rfl⟩) (fun i => hq _ ⟨i, rfl⟩) h0
  constructor
  · rintro _ ⟨i, rfl⟩ hpos
    dsimp only at hpos ⊢
    have := (mul_eq_zero.1 (h2 i)).resolve_left hpos.ne'
    rw [rv_cl, rr_snd]; simp only [Bool.false_eq_true, if_false, _root_.add_zero]; rw [this, zero_smul]
  · rintro _ ⟨i, rfl⟩ hpos
    dsimp only at hpos ⊢
    have := (mul_eq_zero.1 (h3 i)).resolve_left hpos.ne'
    rw [rv_cl, rr_snd]; simp only [if_true]; rw [this, zero_smul]

end Fin1

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

section Defs7

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The `2n` vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`, in the order of the lists `x` of the labels of `A` and `z` of the labels of `A'`. -/
noncomputable def rf (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x z : B → ℤ × B) (y y' : ℤ × B → B →₀ ℝ) : B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ) :=
  Sum.elim (fun i => rv χ m false (cl χ st m (x i) (y (x i)))) (fun j => rv χ m true (cl χ st m (z j) (y' (z j))))

end Defs7

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Fin2

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

/-- the real basis `u_i, √-1 u_i` of `V ⊗ ℂ` -/
noncomputable def ub (χ : Bicolouring cs) (m : ℕ) (x : B → ℤ × B) (y : ℤ × B → B →₀ ℝ) : B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ) :=
  Sum.elim (fun i => rr χ m false (x i, y (x i))) (fun i => ROTCM.rotL B (Real.pi / 2) (rr χ m false (x i, y (x i))))

theorem rot_half (θ : ℝ) (u : V × V) : ROTCM.rotL B θ u = Real.cos θ • u + Real.sin θ • ROTCM.rotL B (Real.pi / 2) u := by
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst]; module
  · simp only [Prod.snd_add, Prod.smul_snd]; module

include hM hst hm in
theorem y_li (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) : LinearIndependent ℝ fun i => y (x i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have e : ∀ i, lif χ st m 0 (x i) = x i := fun i => lif_eq hM χ hst (SL_refl χ _) (hx0 i)
  have h1 : ∑ i, g i • lv χ (x i) = 0 := by
    have h2 := congrArg (ρ cs (f 0)⁻¹) hg
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hA.el 0 _ ((mem_Wn χ).2 ⟨hx.1 i, hx0 i⟩), rho_inv]
  let g' : ℤ × B → ℝ := fun a => ∑ i, if x i = a then g i else 0
  have hinj := enu_inj hM χ hst hA.clu.1 hx 0
  simp only [e] at hinj
  have hg' : ∀ i, g' (x i) = g i := fun i => by
    simp only [g']; rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e => hj (hinj e)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have h3 := l_zero hM χ (Wn_Cmp hM χ hA.clu.1 0) g' (by
    rw [sum_Wn hM χ hst hA.clu.1 hx]; simp only [e, hg']; exact h1) (x i) ((mem_Wn χ).2 ⟨hx.1 i, hx0 i⟩)
  rw [← hg' i]; exact h3

theorem fr2 : Module.finrank ℝ (V × V) = Fintype.card (B ⊕ B) := by
  rw [Module.finrank_prod, Fintype.card_sum]; simp

include hM hst hm in
theorem ub_li (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) : LinearIndependent ℝ (ub χ m x y) := by
  have hy := Fintype.linearIndependent_iff.1 (y_li hM χ hm hst hA hx hx0)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [ub, Sum.elim_inl, Sum.elim_inr] at hg
  let θ : B → ℝ := fun i => Real.pi * ((m : ℝ) * ((x i).1 : ℝ) + if false = true then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)
  have hr : ∀ i, rr χ m false (x i, y (x i)) = (Real.cos (θ i) • y (x i), Real.sin (θ i) • y (x i)) := fun i => by
    unfold rr; rw [ROTCM.rotL_apply]; dsimp only; rw [smul_zero, smul_zero, sub_zero, _root_.add_zero]
  have hr' : ∀ i, ROTCM.rotL B (Real.pi / 2) (rr χ m false (x i, y (x i))) = (-(Real.sin (θ i) • y (x i)), Real.cos (θ i) • y (x i)) := fun i => by
    rw [hr, ROTCM.rotL_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]; dsimp only
    refine Prod.ext ?_ ?_ <;> dsimp only <;> module
  simp only [hr'] at hg
  simp only [hr] at hg
  have h1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [← Finset.sum_add_distrib] at h1 h2
  have k1 := hy (fun i => g (Sum.inl i) * Real.cos (θ i) - g (Sum.inr i) * Real.sin (θ i)) (by
    rw [← h1]; exact Finset.sum_congr rfl fun i _ => by module)
  have k2 := hy (fun i => g (Sum.inl i) * Real.sin (θ i) + g (Sum.inr i) * Real.cos (θ i)) (by
    rw [← h2]; exact Finset.sum_congr rfl fun i _ => by module)
  have key : ∀ i, g (Sum.inl i) = 0 ∧ g (Sum.inr i) = 0 := by
    intro i
    have a1 := k1 i
    have a2 := k2 i
    have a3 := Real.sin_sq_add_cos_sq (θ i)
    constructor
    · linear_combination (-(g (Sum.inl i))) * a3 + Real.cos (θ i) * a1 + Real.sin (θ i) * a2
    · linear_combination (-(g (Sum.inr i))) * a3 - Real.sin (θ i) * a1 + Real.cos (θ i) * a2
  rintro (i | i)
  · exact (key i).1
  · exact (key i).2

include hM hst hm in
/-- `ρ_2(b) = Σ_a G_ab ζ^(m(E_ab - 1) + 1) u_a` -/
theorem col_eq (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) (hx : Enu χ st m C x) {b : ℤ × B} (hb : b ∈ D) :
    rr χ m true (b, y' b) = ∑ i, G (lif χ st m (b.1 - LL + 1) (x i)) b •
      ROTCM.rotL B (((m : ℝ) * (((Eab χ st m (x i) b : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) (rr χ m false (x i, y (x i))) := by
  have e0 : (y' b, (0 : V)) = ∑ i, G (lif χ st m (b.1 - LL + 1) (x i)) b • (y (lif χ st m (b.1 - LL + 1) (x i)), (0 : V)) := by
    rw [G_vec hM χ hm hst hA hA' h hG hb, sum_Wn hM χ hst hA.clu.1 hx]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; simp
  unfold rr
  dsimp only
  rw [e0, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  have h1 : rr χ m false (lif χ st m (b.1 - LL + 1) (x i), y (lif χ st m (b.1 - LL + 1) (x i))) = rr χ m false (x i, y (x i)) := by
    unfold lif; rw [tw_all hM χ hst hA.clu.1 hA.tw (hx.1 i), rr_sh]
  have h2 : ∀ p, ROTCM.rotL B (Real.pi * ((m : ℝ) * (p.1.1 : ℝ) + if false = true then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (p.2, 0) = rr χ m false p := fun p => rfl
  rw [h2 (x i, y (x i)), ← h1]
  unfold rr
  dsimp only
  rw [← ROTCM.rotL_add]
  congr 1
  unfold Eab
  simp only [Bool.false_eq_true, if_false, if_true]
  push_cast; ring_nf

include hM hst hm in
theorem rf_mat (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) (hx : Enu χ st m C x) (hz : Enu χ st m D z)
    (b : Module.Basis (B ⊕ B) ℝ (V × V)) (hb : ⇑b = ub χ m x y) :
    b.det (rf χ st m x z y y') = (Sm χ st m G x z).det := by
  rw [Module.Basis.det_apply]
  have hbl : ∀ i, b (Sum.inl i) = rr χ m false (x i, y (x i)) := fun i => by rw [hb]; rfl
  have hbr : ∀ i, b (Sum.inr i) = ROTCM.rotL B (Real.pi / 2) (rr χ m false (x i, y (x i))) := fun i => by rw [hb]; rfl
  let θ : B → B → ℝ := fun i j => ((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))
  let N : Matrix B B ℝ := Matrix.of fun i j => Real.cos (θ i j) * Gm χ st m G x z i j
  have e : b.toMatrix (rf χ st m x z y y') = Matrix.fromBlocks 1 N 0 (Sm χ st m G x z) := by
    have hcol : ∀ j, rf χ st m x z y y' (Sum.inr j) = ∑ i, (N i j • b (Sum.inl i) + Sm χ st m G x z i j • b (Sum.inr i)) := by
      intro j
      unfold rf
      rw [Sum.elim_inr, rv_cl, col_eq hM χ hm hst hA hA' h hG hx (hz.1 j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbl, hbr, rot_half, smul_add, smul_smul, smul_smul]
      congr 2
      · simp only [N, Matrix.of_apply]; rw [mul_comm]; rfl
      · unfold Sm; rw [Matrix.of_apply, mul_comm]; rfl
    ext i j
    rw [Module.Basis.toMatrix_apply]
    rcases j with j | j
    · have : rf χ st m x z y y' (Sum.inl j) = b (Sum.inl j) := by rw [hbl]; unfold rf; rw [Sum.elim_inl, rv_cl]
      rw [this, Module.Basis.repr_self, Finsupp.single_apply]
      rcases i with i | i
      · rw [Matrix.fromBlocks_apply₁₁, Matrix.one_apply]; exact if_congr ⟨fun h => (Sum.inl.inj h).symm, fun h => by rw [h]⟩ rfl rfl
      · rw [Matrix.fromBlocks_apply₂₁, if_neg (by simp)]; rfl
    · rw [hcol, map_sum]
      simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      rcases i with i | i
      · rw [Matrix.fromBlocks_apply₁₂]; simp
      · rw [Matrix.fromBlocks_apply₂₂]; simp
  rw [e, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Corollary 11.17, the sign: the constant depends only on `A`, on the order of its vertices and on the orientation -/
theorem det_sign (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (e : Module.Basis (B ⊕ B) ℝ (V × V)) :
    ∃ σ : SignType, σ ≠ 0 ∧ ∀ (D : Set (ℤ × B)) (y' : ℤ × B → V) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × V))) (z : B → ℤ × B) (G : ℤ × B → ℤ × B → ℝ),
      Fct χ st m D y' f' A' → Linked χ st m A A' → Enu χ st m D z → IsG χ m C D G →
        SignType.sign (e.det (rf χ st m x z y y')) = σ * SignType.sign (Gm χ st m G x z).det := by
  have hm : 1 ≤ m := by omega
  have hli := ub_li hM χ hm hst hA hx hx0
  haveI : Nonempty (B ⊕ B) := ⟨Sum.inl (Classical.choice hM.1)⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli fr2.symm
  have hb : ⇑b = ub χ m x y := coe_basisOfLinearIndependentOfCardEqFinrank hli fr2.symm
  refine ⟨SignType.sign (e.det b), ?_, ?_⟩
  · rw [Ne, sign_eq_zero_iff]; exact (e.isUnit_det b).ne_zero
  · intro D y' f' A' z G hA' h hz hG
    have h1 := sign_law χ hM hm2 hst hA hA' h hG hx hz
    have h2 : e.det (rf χ st m x z y y') = e.det b * b.det (rf χ st m x z y y') := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix]
    rw [h2, sign_mul, rf_mat hM χ hm hst hA hA' h hG hx hz b hb, h1.2]

/-- Corollary 11.17, the basis -/
theorem rf_basis (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hx : Enu χ st m C x) (hx0 : ∀ i, 0 ≤ (x i).1 ∧ (x i).1 ≤ 0 + LL - 1) (hz : Enu χ st m D z) :
    LinearIndependent ℝ (rf χ st m x z y y') ∧ Submodule.span ℝ (Set.range (rf χ st m x z y y')) = ⊤ := by
  have hm : 1 ≤ m := by omega
  have hli := ub_li hM χ hm hst hA hx hx0
  haveI : Nonempty (B ⊕ B) := ⟨Sum.inl (Classical.choice hM.1)⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli fr2.symm
  have hb : ⇑b = ub χ m x y := coe_basisOfLinearIndependentOfCardEqFinrank hli fr2.symm
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  rw [Module.Basis.is_basis_iff_det b, rf_mat hM χ hm hst hA hA' h hG hx hz b hb]
  exact isUnit_iff_ne_zero.2 (sign_law χ hM hm2 hst hA hA' h hG hx hz).1

include hM hst in
theorem tau_rng (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (hx : Enu χ st m C x) (hz : Enu χ st m D z) :
    tau χ m A A' = Submodule.span NNReal (Set.range (rf χ st m x z y y')) := by
  unfold tau rf
  rw [Set.Sum.elim_range, vert_rng hM χ hst hA hx, vert_rng hM χ hst hA' hz, ← Set.range_comp, ← Set.range_comp]; rfl

theorem tau_simp (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') : IsSimp (tau χ m A A' : Set (V × V)) (2 * Fintype.card B) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨x, hx, hxw⟩ := enu0_ex hM χ hm hst hA.clu
  obtain ⟨z, hz, hzw⟩ := enu0_ex hM χ hm hst hA'.clu
  have h1 := (rf_basis χ hM hm2 hst hA hA' h hx hxw hz).1
  let e : Fin (2 * Fintype.card B) ≃ B ⊕ B := (Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_sum]; ring))
  refine ⟨rf χ st m x z y y' ∘ e, h1.comp _ e.injective, ?_⟩
  rw [tau_rng hM χ hst hA hA' hx hz, e.surjective.range_comp]

/-- the faces of `τ(A, A')` are the cones over the subsets of the two sets of vertices -/
theorem tau_faces (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (F : Set (V × V)) :
    IsFaceOf F (tau χ m A A' : Set (V × V)) ↔ ∃ S ⊆ A, ∃ S' ⊆ A', F = (tau χ m S S' : Set (V × V)) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨x, hx, hxw⟩ := enu0_ex hM χ hm hst hA.clu
  obtain ⟨z, hz, hzw⟩ := enu0_ex hM χ hm hst hA'.clu
  have h1 := (rf_basis χ hM hm2 hst hA hA' h hx hxw hz).1
  rw [tau_rng hM χ hst hA hA' hx hz, faces _ h1]
  have r1 := vert_rng hM χ hst hA hx
  have r2 := vert_rng hM χ hst hA' hz
  have e : ∀ S : Set (B ⊕ B), rf χ st m x z y y' '' S = rv χ m false '' ((fun i => cl χ st m (x i) (y (x i))) '' (Sum.inl ⁻¹' S)) ∪ rv χ m true '' ((fun i => cl χ st m (z i) (y' (z i))) '' (Sum.inr ⁻¹' S)) := by
    intro S; ext v; constructor
    · rintro ⟨i | i, hi, rfl⟩
      · exact Or.inl ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl i, hi, rfl⟩
      · exact ⟨Sum.inr i, hi, rfl⟩
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨(fun i => cl χ st m (x i) (y (x i))) '' (Sum.inl ⁻¹' S), by rw [r1]; exact Set.image_subset_range _ _, (fun i => cl χ st m (z i) (y' (z i))) '' (Sum.inr ⁻¹' S), by rw [r2]; exact Set.image_subset_range _ _, by unfold tau; rw [e]⟩
  · rintro ⟨S, hS, S', hS', rfl⟩
    refine ⟨{s | Sum.elim (fun i => cl χ st m (x i) (y (x i)) ∈ S) (fun i => cl χ st m (z i) (y' (z i)) ∈ S') s}, ?_⟩
    unfold tau
    rw [e]
    have k1 : (fun i => cl χ st m (x i) (y (x i))) '' (Sum.inl ⁻¹' {s : B ⊕ B | Sum.elim (fun i => cl χ st m (x i) (y (x i)) ∈ S) (fun i => cl χ st m (z i) (y' (z i)) ∈ S') s}) = S := by
      ext v; constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have := hS hv; rw [r1] at this
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, hv, rfl⟩
    have k2 : (fun i => cl χ st m (z i) (y' (z i))) '' (Sum.inr ⁻¹' {s : B ⊕ B | Sum.elim (fun i => cl χ st m (x i) (y (x i)) ∈ S) (fun i => cl χ st m (z i) (y' (z i)) ∈ S') s}) = S' := by
      ext v; constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hv
        have := hS' hv; rw [r2] at this
        obtain ⟨i, rfl⟩ := this
        exact ⟨i, hv, rfl⟩
    rw [k1, k2]

theorem ze_phv (n : ℤ) (y : V) : ze χ m (ROTCM.phv (m * χ.order) n y) = ROTCM.phv (m * χ.order) (n + 1) y := by
  rw [← FUSSRAY.rotL_phv]; unfold ze; congr 2; push_cast; ring

theorem cj_phv' (n : ℤ) (y : V) : cjL B (ROTCM.phv (m * χ.order) n y) = ROTCM.phv (m * χ.order) (-n) y := by
  rw [← FUSSRAY.cj_phv]; rfl

theorem ze_1 {v} (hv : v ∈ Vtx χ st m) : ze χ m (rv χ m false v) = rv χ m true v := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  rw [rv_cl, rv_cl, rr_phv, rr_phv, ze_phv]; exact FUSSRAY.phv_same (by simp [FUSSRAY.bt]) _

include hM hst in
theorem ze_2 {v} (hv : v ∈ Vtx χ st m) : ze χ m (rv χ m true v) = rv χ m false (Rm χ st v) := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  rw [Rm_cl hM χ hst, rv_cl, rv_cl, rr_phv, rr_phv, ze_phv]
  exact (FUSSRAY.phv_neg (-1) (by unfold dn FUSSRAY.bt; dsimp only; push_cast; simp only [Bool.false_eq_true, if_false, if_true]; ring) _).symm

theorem cj_1 {v} (hv : v ∈ Vtx χ st m) : cjL B (rv χ m false v) = rv χ m false (S1 v) := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  rw [S1_cl, rv_cl, rv_cl, rr_phv, rr_phv, cj_phv']
  exact FUSSRAY.phv_same (by unfold br FUSSRAY.bt; dsimp only; simp) _

include hM hst in
theorem cj_2 {v} (hv : v ∈ Vtx χ st m) : cjL B (rv χ m true v) = rv χ m true (S2 χ st v) := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  rw [S2_cl hM χ hst, rv_cl, rv_cl, rr_phv, rr_phv, cj_phv']
  exact (FUSSRAY.phv_neg 0 (by unfold br up FUSSRAY.bt; dsimp only; push_cast; simp only [if_true]; ring) _).symm

theorem W_rv (w : W) (b : Bool) {v} (hv : v ∈ Vtx χ st m) : FUSSRAY.wL cs w (rv χ m b v) = rv χ m b (Wa cs w v) := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  rw [Wa_cl, rv_cl, rv_cl, rr_phv, rr_phv]; unfold FUSSRAY.wL ROTCM.phv
  rw [LinearMap.prodMap_apply]; dsimp only; rw [map_smul, map_smul]

theorem fcs_vtx {A} (hA : A ∈ Fcs χ st m) : A ⊆ Vtx χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  rintro v ⟨a, ha, rfl⟩; exact ⟨a, g, hC.1.pl a ((mem_Wn χ).1 ha).1, rfl⟩

include hM hst in
/-- `ζ τ(A, A') = τ(R A', A)` -/
theorem ze_tau {A A'} (hA : A ∈ Fcs χ st m) (hA' : A' ∈ Fcs χ st m) : ze χ m '' (tau χ m A A' : Set (V × V)) = (tau χ m (Rm χ st '' A') A : Set (V × V)) := by
  unfold tau
  rw [img_cone, Set.image_union, Set.image_image, Set.image_image, Set.image_image, Set.union_comm,
    Set.image_congr fun v hv => ze_1 χ (fcs_vtx χ hA hv), Set.image_congr fun v hv => ze_2 hM χ hst (fcs_vtx χ hA' hv)]

include hM hst in
theorem cj_tau {A A'} (hA : A ∈ Fcs χ st m) (hA' : A' ∈ Fcs χ st m) : cjL B '' (tau χ m A A' : Set (V × V)) = (tau χ m (S1 '' A) (S2 χ st '' A') : Set (V × V)) := by
  unfold tau
  rw [img_cone, Set.image_union, Set.image_image, Set.image_image, Set.image_image, Set.image_image,
    Set.image_congr fun v hv => cj_1 χ (fcs_vtx χ hA hv), Set.image_congr fun v hv => cj_2 hM χ hst (fcs_vtx χ hA' hv)]

theorem W_tau (w : W) {A A'} (hA : A ∈ Fcs χ st m) (hA' : A' ∈ Fcs χ st m) : FUSSRAY.wL cs w '' (tau χ m A A' : Set (V × V)) = (tau χ m (Wa cs w '' A) (Wa cs w '' A') : Set (V × V)) := by
  unfold tau
  rw [img_cone, Set.image_union, Set.image_image, Set.image_image, Set.image_image, Set.image_image,
    Set.image_congr fun v hv => W_rv χ w false (fcs_vtx χ hA hv), Set.image_congr fun v hv => W_rv χ w true (fcs_vtx χ hA' hv)]

/-- a map of finite order that keeps a set permutes it -/
theorem bij_of {α : Type} {s : Set α} {F : α → α} (h : ∀ t ∈ s, F t ∈ s) (n : ℕ) (hn : ∀ t ∈ s, F^[n + 1] t = t) : Set.BijOn F s s := by
  have hk : ∀ k, ∀ t ∈ s, F^[k] t ∈ s := fun k => by
    induction k with
    | zero => exact fun t ht => ht
    | succ k ih => exact fun t ht => by rw [Function.iterate_succ_apply']; exact h _ (ih t ht)
  refine ⟨h, fun t ht t' ht' e => ?_, fun t ht => ⟨F^[n] t, hk n t ht, (Function.iterate_succ_apply' F n t).symm.trans (hn t ht)⟩⟩
  rw [← hn t ht, ← hn t' ht', Function.iterate_succ_apply, Function.iterate_succ_apply, e]

theorem lk_img {A A' : Set (Set ((ℤ × B) × V))} {F F' : Set ((ℤ × B) × V) → Set ((ℤ × B) × V)} (h : ∀ v ∈ A, ∀ v' ∈ A', LkV χ st m (F v) (F' v')) : Linked χ st m (F '' A) (F' '' A') := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩; exact h v hv v' hv'

include hM hst hm in
theorem perm_ze : Set.BijOn (fun T => ze χ m '' T) (Cns χ st m) (Cns χ st m) := by
  refine bij_of ?_ (2 * (m * χ.order + 2) - 1) ?_
  · rintro _ ⟨A, hA, A', hA', h, rfl⟩
    refine ⟨_, fcs_R hM χ hm hst hA', A, hA, ?_, ze_tau hM χ hst hA hA'⟩
    rintro _ ⟨v', hv', rfl⟩ v hv; exact lk_R hM χ hm hst (h v hv v' hv')
  · intro T _
    rw [show 2 * (m * χ.order + 2) - 1 + 1 = 2 * (m * χ.order + 2) by omega]
    have h1 : ∀ n : ℕ, (fun T : Set (V × V) => ze χ m '' T)^[n] T = (fun p => ROTCM.rotL B (n * (Real.pi / ((m : ℝ) * χ.order + 2))) p) '' T := by
      intro n
      induction n with
      | zero =>
        simp only [Function.iterate_zero, id, Nat.cast_zero, zero_mul]
        have : ∀ p : V × V, ROTCM.rotL B 0 p = p := fun p => by rw [ROTCM.rotL_apply]; simp
        simp only [this]; exact (Set.image_id' T).symm
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Set.image_image]
        refine Set.image_congr fun p _ => ?_
        unfold ze; rw [← ROTCM.rotL_add]; congr 2; push_cast; ring
    rw [h1]
    have hd : ((m : ℝ) * χ.order + 2) ≠ 0 := by positivity
    have h2 : (((2 * (m * χ.order + 2) : ℕ)) : ℝ) * (Real.pi / ((m : ℝ) * χ.order + 2)) = 2 * Real.pi := by push_cast; field_simp
    have h3 : ∀ p : V × V, ROTCM.rotL B (2 * Real.pi) p = p := fun p => by rw [ROTCM.rotL_apply, Real.cos_two_pi, Real.sin_two_pi]; simp
    simp only [h2, h3]; exact Set.image_id' T

include hM hst hm in
theorem perm_cj : Set.BijOn (fun T => cjL B '' T) (Cns χ st m) (Cns χ st m) := by
  refine bij_of ?_ 1 ?_
  · rintro _ ⟨A, hA, A', hA', h, rfl⟩
    exact ⟨_, fcs_S1 hM χ hm hst hA, _, fcs_S2 hM χ hm hst hA', lk_img χ fun v hv v' hv' => lk_S hM χ hm hst (h v hv v' hv'), cj_tau hM χ hst hA hA'⟩
  · intro T _
    have h3 : ∀ p : V × V, cjL B (cjL B p) = p := fun p => by unfold cjL; simp
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, Set.image_image, h3]; exact Set.image_id' T

include hM hst hm in
theorem perm_W (w : W) : Set.BijOn (fun T => FUSSRAY.wL cs w '' T) (Cns χ st m) (Cns χ st m) := by
  have hmap : ∀ w : W, ∀ T ∈ Cns χ st m, FUSSRAY.wL cs w '' T ∈ Cns χ st m := by
    rintro w _ ⟨A, hA, A', hA', h, rfl⟩
    exact ⟨_, fcs_W χ w hA, _, fcs_W χ w hA', lk_img χ fun v hv v' hv' => lk_W hM χ hm hst w (h v hv v' hv'), W_tau χ w hA hA'⟩
  have hw : ∀ w w' : W, ∀ p : V × V, FUSSRAY.wL cs w (FUSSRAY.wL cs w' p) = FUSSRAY.wL cs (w * w') p := fun w w' p => by
    unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply]; rw [rho_mul, rho_mul]
  have h1 : ∀ p : V × V, FUSSRAY.wL cs (1 : W) p = p := fun p => by unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply]; rw [rho_one, rho_one]
  have hi : ∀ w w' : W, w * w' = 1 → ∀ T : Set (V × V), FUSSRAY.wL cs w '' (FUSSRAY.wL cs w' '' T) = T := fun w w' h T => by
    rw [Set.image_image]; simp only [hw, h, h1]; exact Set.image_id' T
  exact ⟨hmap w, fun T _ T' _ e => by rw [← hi w⁻¹ w (inv_mul_cancel w) T, ← hi w⁻¹ w (inv_mul_cancel w) T']; exact congrArg _ e,
    fun T hT => ⟨_, hmap w⁻¹ T hT, hi w w⁻¹ (mul_inv_cancel w) T⟩⟩

end Fin2

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

open Matrix FANGAL Module

/-- the weighted matrix `(([E]_x + q [E - 1]_x) G)` -/
noncomputable def Mq {ι : Type*} (G : Matrix ι ι ℝ) (E : ι → ι → ℤ) (q x : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (E i j - 1)).eval x + q * (Polynomial.Chebyshev.S ℝ (E i j - 1 - 1)).eval x) * G i j

section Id

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

variable {A B : Matrix κ κ ℝ} {a b : Matrix κ ι ℝ} {c d : Matrix ι κ ℝ} {g e : Matrix ι ι ℝ}

/-- the determinant step: `det (1 + y c R S b)` with `y = z (z + q)` -/
theorem core_q (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B) {w : ℝ} (hw : w ≠ 0) (q : ℝ) :
    (1 + (w * (w + q)) • (c * ((1 - w • A)⁻¹ * (1 - w • B)⁻¹) * b)).det = w ^ Fintype.card κ * ((w + w⁻¹ + q) • (1 : Matrix κ κ ℝ) - (A + B + q • (B * A))).det := by
  obtain ⟨-, h1, -, -, -⟩ := blocks hQ
  have hR : (1 - w • A) * (1 - w • A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hA]; exact isUnit_one)
  have hS : (1 - w • B) * (1 - w • B)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [det_one_sub_smul hB]; exact isUnit_one)
  set R := (1 - w • A)⁻¹ with hRd
  set S := (1 - w • B)⁻¹ with hSd
  set y := w * (w + q) with hy
  have e1 : (1 + y • (c * (R * S) * b)).det = (1 + (y • (S * b * c)) * R).det := by
    have : y • (c * (R * S) * b) = (c * R) * (y • (S * b)) := by simp only [Matrix.mul_smul, Matrix.mul_assoc]
    rw [this, Matrix.det_one_add_mul_comm]
    simp only [Matrix.smul_mul, Matrix.mul_assoc]
  have e2 : (1 - w • B) * (1 + (y • (S * b * c)) * R) * (1 - w • A) = w • ((w + w⁻¹ + q) • (1 : Matrix κ κ ℝ) - (A + B + q • (B * A))) := by
    have hR2 : R * (1 - w • A) = 1 := _root_.mul_eq_one_comm.mp hR
    have : (1 - w • B) * (1 + (y • (S * b * c)) * R) * (1 - w • A) =
        (1 - w • B) * (1 - w • A) + y • (((1 - w • B) * S) * (b * c) * (R * (1 - w • A))) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [this, hS, hR2, Matrix.one_mul, Matrix.mul_one]
    have hbc : b * c = 1 - B * A := by rw [← h1]; abel
    rw [hbc]
    have hww : w * (w + w⁻¹ + q) = 1 + y := by rw [hy]; field_simp; ring
    rw [smul_sub w, smul_smul w, hww]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [hy]
    module
  have e3 := congrArg Matrix.det e2
  rw [Matrix.det_mul, Matrix.det_mul, det_one_sub_smul hA, det_one_sub_smul hB, one_mul, mul_one, Matrix.det_smul] at e3
  rw [e1, e3]

/-- **The gallery determinant identity with the parameter `q`**, matrix form. -/
theorem gallery_q (hQ : fromBlocks A a c g * fromBlocks B b d e = 1) (hA : IsNilpotent A) (hB : IsNilpotent B)
    (G : Matrix ι ι ℝ) (E : ι → ι → ℤ)
    (hG : ∀ w : ℝ, w ≠ 0 → ∀ i j, T A a c g w i j = G i j * w ^ (E i j - 1)) (q x : ℝ) :
    (Mq G E q x).det = G.det * ((x + q) • (1 : Matrix κ κ ℝ) - (A + B + q • (B * A))).det := by
  have hG1 : T A a c g 1 = G := by ext i j; simp [hG 1 one_ne_zero i j]
  have main : ∀ w : ℝ, 0 < w → w < 1 → (Mq G E q (w + w⁻¹)).det = G.det * ((w + w⁻¹ + q) • (1 : Matrix κ κ ℝ) - (A + B + q • (B * A))).det := by
    intro w h0 h1
    have hw : w ≠ 0 := h0.ne'
    have hz : (w - w⁻¹) ≠ 0 := by
      have : w * (w - w⁻¹) = w ^ 2 - 1 := by field_simp
      intro h; rw [h, mul_zero] at this; nlinarith
    have m1 : (w - w⁻¹) • Mq G E q (w + w⁻¹) = (w + q) • T A a c g w - (w⁻¹ + q) • T A a c g w⁻¹ := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, hG _ (inv_ne_zero hw), hG _ hw]
      simp only [Mq, Matrix.of_apply, smul_eq_mul]
      have s := S_eval hw (E i j)
      have s' := S_eval hw (E i j - 1)
      have q1 : (w⁻¹) ^ (E i j - 1) = w ^ (-(E i j - 1)) := by rw [_root_.inv_zpow, ← _root_.zpow_neg]
      have q2 : w * w ^ (E i j - 1) = w ^ (E i j) := by rw [← zpow_one_add₀ hw]; congr 1; ring
      have q3 : w⁻¹ * w ^ (-(E i j - 1)) = w ^ (-(E i j)) := by
        rw [← _root_.zpow_neg_one, ← zpow_add₀ hw]; congr 1; ring
      rw [q1]
      linear_combination (G i j) * s + (q * G i j) * s' - G i j * q2 + G i j * q3
    have k1 : T A a c g w⁻¹ * T B b d e w = 1 := by
      rw [T_mul_T hQ hA hB, inv_mul_cancel₀ hw]; simp
    have k1' := _root_.mul_eq_one_comm.mp k1
    have k2 := T_mul_T hQ hA hB w w
    have m2 : Mq G E q (w + w⁻¹) = (1 + (w * (w + q)) • (c * ((1 - w • A)⁻¹ * (1 - w • B)⁻¹) * b)) * T A a c g w⁻¹ := by
      have h2 : (w - w⁻¹) • (Mq G E q (w + w⁻¹) * T B b d e w) = (w - w⁻¹) • (1 + (w * (w + q)) • (c * ((1 - w • A)⁻¹ * (1 - w • B)⁻¹) * b)) := by
        rw [← Matrix.smul_mul, m1, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, k1, k2, Matrix.mul_smul, Matrix.smul_mul]
        generalize c * ((1 - w • A)⁻¹ * (1 - w • B)⁻¹) * b = X
        rw [smul_sub, smul_smul, smul_add, smul_smul]
        have h3 : (w - w⁻¹) * (w * (w + q)) = -((w + q) * (1 - w * w)) := by field_simp; ring
        rw [h3]; module
      have h3 := smul_right_injective (Matrix ι ι ℝ) hz h2
      rw [← h3, Matrix.mul_assoc, k1', Matrix.mul_one]
    have m3 := det_T hQ hA hB one_ne_zero
    rw [hG1] at m3
    rw [m2, Matrix.det_mul, core_q hQ hA hB hw, det_T hQ hA hB (inv_ne_zero hw), m3]
    have : w ^ Fintype.card κ * (-w⁻¹) ^ Fintype.card κ = (-1) ^ Fintype.card κ := by
      rw [← mul_pow]; congr 1; field_simp
    linear_combination ((fromBlocks A a c g).det * ((w + w⁻¹ + q) • (1 : Matrix κ κ ℝ) - (A + B + q • (B * A))).det) * this
  let P : Polynomial ℝ := (Matrix.of fun i j => (Polynomial.Chebyshev.S ℝ (E i j - 1) + Polynomial.C q * Polynomial.Chebyshev.S ℝ (E i j - 1 - 1)) * Polynomial.C (G i j) : Matrix ι ι (Polynomial ℝ)).det
  have hP : ∀ y, P.eval y = (Mq G E q y).det := by
    intro y
    change Polynomial.evalRingHom y (Matrix.det _) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Mq]
  let Q : Polynomial ℝ := Polynomial.C G.det * (A + B + q • (B * A)).charpoly.comp (Polynomial.X + Polynomial.C q)
  have hQ' : ∀ y, Q.eval y = G.det * ((y + q) • (1 : Matrix κ κ ℝ) - (A + B + q • (B * A))).det := by
    intro y
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Matrix.eval_charpoly]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have hinf : Set.Infinite {y : ℝ | P.eval y = Q.eval y} := by
    have hinj : Set.InjOn (fun w : ℝ => w + w⁻¹) (Set.Ioo 0 1) := by
      intro u hu v hv huv
      have hu0 : u ≠ 0 := hu.1.ne'
      have hv0 : v ≠ 0 := hv.1.ne'
      have h2 : (u - v) * (u * v - 1) = 0 := by
        have : u + u⁻¹ = v + v⁻¹ := huv
        field_simp at this
        linarith
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · nlinarith [hu.1, hu.2, hv.1, hv.2, mul_pos hu.1 hv.1]
    refine ((Set.Ioo_infinite (zero_lt_one' ℝ)).image hinj).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    change P.eval _ = Q.eval _
    rw [hP, hQ']
    exact main w hw.1 hw.2
  have := Polynomial.eq_of_infinite_eval_eq _ _ hinf
  rw [← hP, this, hQ']

end Id

section Tr

open FANCHAR

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [AddCommGroup H] [Module ℝ H]

variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

variable {G : Matrix ι ι ℝ} {κ : ι → ι → ℤ}

include hd in
/-- the determinant identity with the parameter `q`, for periodic sequences of cut vectors -/
theorem det_idq (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) (q x : ℝ) :
    (Mq G (fun i j => β j + 1 - (α i + κ i j * ((h : ℤ) + 2))) q x).det =
      G.det * LinearMap.det ((x + q) • (LinearMap.id : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh) - (Dn hd + Up hd + q • (Up hd ∘ₗ Dn hd))) := by
  haveI := fin hd
  let bv := Module.finBasis ℝ (VV bA bB α β h sh)
  let bs := Pi.basisFun ℝ ι
  have hQ : Matrix.fromBlocks (LinearMap.toMatrix bv bv (Dn hd)) (LinearMap.toMatrix bs bv (aL hd)) (LinearMap.toMatrix bv bs cL) (LinearMap.toMatrix bs bs (gL bA bB α β h)) *
      Matrix.fromBlocks (LinearMap.toMatrix bv bv (Up hd)) (LinearMap.toMatrix bs bv (bL hd)) (LinearMap.toMatrix bv bs dL) (LinearMap.toMatrix bs bs (eL bA bB α β h)) = 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [← LinearMap.toMatrix_comp, ← map_add]
    congr 1
    · rw [show Dn hd ∘ₗ Up hd + aL hd ∘ₗ dL = LinearMap.id from LinearMap.ext (R1 hd), LinearMap.toMatrix_id]
    · rw [show Dn hd ∘ₗ bL hd + aL hd ∘ₗ eL bA bB α β h = 0 from LinearMap.ext (R2 hd), map_zero]
    · rw [show cL ∘ₗ Up hd + gL bA bB α β h ∘ₗ dL = 0 from LinearMap.ext (R3 hd), map_zero]
    · rw [show cL ∘ₗ bL hd + gL bA bB α β h ∘ₗ eL bA bB α β h = LinearMap.id from LinearMap.ext (R4 hd), LinearMap.toMatrix_id]
  have hnil : ∀ f : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh, IsNilpotent f → IsNilpotent (LinearMap.toMatrix bv bv f) := fun f hf => by
    obtain ⟨n, hn⟩ := hf
    exact ⟨n, by rw [LinearMap.toMatrix_pow, hn, map_zero]⟩
  have hA := hnil _ (Dn_nil hd)
  have key := gallery_q hQ hA (hnil _ (Up_nil hd)) G (fun i j => β j + 1 - (α i + κ i j * ((h : ℤ) + 2))) (fun w hw i j => ?_) q x
  · rw [key, ← LinearMap.det_toMatrix bv]
    congr 2
    symm
    have e : ∀ X Y : VV bA bB α β h sh →ₗ[ℝ] VV bA bB α β h sh, LinearMap.toMatrix bv bv (X - Y) = LinearMap.toMatrix bv bv X - LinearMap.toMatrix bv bv Y := fun X Y => by
      ext i j; rw [Matrix.sub_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, LinearMap.sub_apply, map_sub, Finsupp.sub_apply]
    rw [e]
    rw [map_add, map_add, map_smul, map_smul, LinearMap.toMatrix_id, LinearMap.toMatrix_comp bv bv bv]
  · let S : (ι → ℝ) →ₗ[ℝ] VV bA bB α β h sh := bs.constr ℝ fun j => ser hd w j
    have hS : (1 - w • LinearMap.toMatrix bv bv (Dn hd)) * LinearMap.toMatrix bs bv S = LinearMap.toMatrix bs bv (aL hd) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ← LinearMap.toMatrix_comp, ← map_smul, ← map_sub]
      congr 1
      refine bs.ext fun j => ?_
      have := ser_eq hd w j
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, S, Basis.constr_basis]
      rw [this, Pi.basisFun_apply]
    have hu : IsUnit (1 - w • LinearMap.toMatrix bv bv (Dn hd)).det := by rw [FANGAL.det_one_sub_smul hA]; exact isUnit_one
    have hS' : (1 - w • LinearMap.toMatrix bv bv (Dn hd))⁻¹ * LinearMap.toMatrix bs bv (aL hd) = LinearMap.toMatrix bs bv S := by
      rw [← hS, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    unfold FANGAL.T
    rw [Matrix.mul_assoc, hS', ← LinearMap.toMatrix_comp, Matrix.add_apply, Matrix.smul_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      Pi.basisFun_repr, Pi.basisFun_repr, LinearMap.comp_apply, smul_eq_mul]
    rw [show S (bs j) = ser hd w j from Basis.constr_basis _ _ _ _, show (bs j : ι → ℝ) = Pi.single j 1 from Pi.basisFun_apply _ _ _]
    exact coef hd hG hw i j

end Tr

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

open Module FANCHAR

section Quo

variable {K : Type} [AddCommGroup K] [Module ℝ K]

/-- The relations `[w at s] = [sh w at s + L]` in `⊕_s 𝒱_s`; their span is the image of `sh - 1`. -/
noncomputable def Rl (Cu : ℤ → Submodule ℝ K) (Sh : K →ₗ[ℝ] K) (L : ℤ) : Submodule ℝ (DirectSum ℤ fun s => Cu s) :=
  Submodule.span ℝ {r | ∃ (s : ℤ) (w : Cu s) (w' : Cu (s + L)), (w' : K) = Sh w ∧ r = DirectSum.lof ℝ ℤ (fun s => Cu s) (s + L) w' - DirectSum.lof ℝ ℤ (fun s => Cu s) s w}

/-- The quotient `𝒱` of `⊕_s 𝒱_s` by the image of `sh - 1`. -/
abbrev Qo (Cu : ℤ → Submodule ℝ K) (Sh : K →ₗ[ℝ] K) (L : ℤ) : Type := (DirectSum ℤ fun s => Cu s) ⧸ Rl Cu Sh L

/-- The class in `𝒱` of `w ∈ 𝒱_s`. -/
noncomputable def qc (Cu : ℤ → Submodule ℝ K) (Sh : K →ₗ[ℝ] K) (L s : ℤ) : Cu s →ₗ[ℝ] Qo Cu Sh L := (Rl Cu Sh L).mkQ ∘ₗ DirectSum.lof ℝ ℤ (fun s => Cu s) s

variable {Cu : ℤ → Submodule ℝ K} {Sh : K →ₗ[ℝ] K} {L : ℤ}

theorem qc_rel {s : ℤ} {w : Cu s} {w' : Cu (s + L)} (h : (w' : K) = Sh w) : qc Cu Sh L (s + L) w' = qc Cu Sh L s w := by
  unfold qc
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨s, w, w', h, rfl⟩

theorem qo_ext {X : Type} [AddCommGroup X] [Module ℝ X] {f g : Qo Cu Sh L →ₗ[ℝ] X} (h : ∀ s w, f (qc Cu Sh L s w) = g (qc Cu Sh L s w)) : f = g := by
  refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext ℝ fun s => LinearMap.ext fun w => ?_)
  exact h s w

end Quo

section Iso

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]

variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H} (hd : Dat bA bB α β h sh)

/-- the power `sh^k`, `k ∈ ℤ` -/
noncomputable def sig (b : Basis (ι × ℤ) ℝ H) (k : ℤ) : H →ₗ[ℝ] H := b.constr ℝ fun p => b (p.1, p.2 + k)

theorem sig_b (b : Basis (ι × ℤ) ℝ H) (k : ℤ) (i : ι) (n : ℤ) : sig b k (b (i, n)) = b (i, n + k) := by
  unfold sig; rw [Basis.constr_basis]

theorem sig_0 (b : Basis (ι × ℤ) ℝ H) (w : H) : sig b 0 w = w := by
  have : sig b 0 = LinearMap.id := b.ext fun p => by obtain ⟨i, n⟩ := p; rw [sig_b, add_zero]; rfl
  rw [this]; rfl

theorem sig_add (b : Basis (ι × ℤ) ℝ H) (k l : ℤ) (w : H) : sig b k (sig b l w) = sig b (l + k) w := by
  have : sig b k ∘ₗ sig b l = sig b (l + k) := b.ext fun p => by
    obtain ⟨i, n⟩ := p; rw [LinearMap.comp_apply, sig_b, sig_b, sig_b, add_assoc]
  rw [← this]; rfl

include hd in
theorem sig_1 (w : H) : sig bA 1 w = sh w := by
  have : sig bA 1 = sh := bA.ext fun p => by obtain ⟨i, n⟩ := p; rw [sig_b, hd.shA]
  rw [this]

include hd in
theorem sig_B (k : ℤ) (j : ι) (n : ℤ) : sig bA k (bB (j, n)) = bB (j, n + k) := by
  induction k using Int.induction_on with
  | zero => rw [sig_0, add_zero]
  | succ k ih => rw [← sig_add, ih, sig_1 hd, hd.shB, add_assoc]
  | pred k ih =>
    have h1 : sh (sig bA (-(k : ℤ) - 1) (bB (j, n)) - bB (j, n + (-(k : ℤ) - 1))) = 0 := by
      rw [map_sub, ← sig_1 hd, sig_add, sub_add_cancel, ih, hd.shB, add_assoc, sub_add_cancel, sub_self]
    exact sub_eq_zero.1 (sh_inj hd.shA h1)

theorem sup_sig {b : Basis (ι × ℤ) ℝ H} {γ : ι → ℤ} {L : ℤ} {σ : H →ₗ[ℝ] H} {k : ℤ} (hs : ∀ j n, σ (b (j, n)) = b (j, n + k)) {S S' : ℤ → Prop} {w : H}
    (hw : Sup b (tm γ L) S w) (h : ∀ t, S t → S' (t + k * L)) : Sup b (tm γ L) S' (σ w) := by
  have key : ∀ j n, b.repr (σ w) (j, n) = b.repr w (j, n - k) := by
    intro j n
    have : (Finsupp.lapply (j, n) ∘ₗ b.repr.toLinearMap ∘ₗ σ : H →ₗ[ℝ] ℝ) = Finsupp.lapply (j, n - k) ∘ₗ b.repr.toLinearMap := by
      refine b.ext fun q => ?_
      obtain ⟨i, l⟩ := q
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, hs, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq]
      exact if_congr ⟨fun h => ⟨h.1, by linarith [h.2]⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩ rfl rfl
    exact LinearMap.congr_fun this w
  rintro ⟨j, n⟩ hp
  rw [key] at hp
  have := h _ (hw _ hp)
  unfold tm at this ⊢; dsimp only at this ⊢
  rwa [show γ j + (n - k) * L + k * L = γ j + n * L by ring] at this

include hd in
theorem inv_sig {s : ℤ} {w : H} (hw : InV bA bB α β h s w) (k : ℤ) : InV bA bB α β h (s + k * ((h : ℤ) + 2)) (sig bA k w) :=
  ⟨sup_sig (fun j n => sig_b bA k j n) hw.1 fun t ht => by linarith, sup_sig (fun j n => sig_B hd k j n) hw.2 fun t ht => by linarith⟩

theorem inv_0 (s : ℤ) : InV bA bB α β h s 0 := ⟨Sup.zero, Sup.zero⟩

/-- periodic sequences -/
theorem per_sig (hd : Dat bA bB α β h sh) (v : VV bA bB α β h sh) (s k : ℤ) : v.1 (s + k * ((h : ℤ) + 2)) = sig bA k (v.1 s) := by
  have h2 := v.2.2
  induction k using Int.induction_on with
  | zero => rw [sig_0]; congr 1; ring
  | succ k ih => rw [← sig_add, ← ih, sig_1 hd, ← h2]; congr 1; ring
  | pred k ih =>
    have h1 : sh (v.1 (s + (-(k : ℤ) - 1) * ((h : ℤ) + 2)) - sig bA (-(k : ℤ) - 1) (v.1 s)) = 0 := by
      rw [map_sub, ← h2, ← sig_1 hd, sig_add, sub_add_cancel, ← ih, sub_eq_zero]; congr 1; ring
    exact sub_eq_zero.1 (sh_inj hd.shA h1)

open Classical in
/-- the periodic sequence of one vector `w ∈ 𝒱_s` -/
noncomputable def sq (hd : Dat bA bB α β h sh) (s : ℤ) (w : H) (hw : InV bA bB α β h s w) : VV bA bB α β h sh :=
  ⟨fun t => if ((h : ℤ) + 2) ∣ t - s then sig bA ((t - s) / ((h : ℤ) + 2)) w else 0, by
    have hL := FANCHAR.Lp h
    refine ⟨fun t => ?_, fun t => ?_⟩ <;> beta_reduce
    · split_ifs with h1
      · obtain ⟨k, hk⟩ := h1
        have := inv_sig hd hw k
        rw [hk, Int.mul_ediv_cancel_left _ hL.ne']
        rwa [show s + k * ((h : ℤ) + 2) = t by linarith [mul_comm ((h : ℤ) + 2) k]] at this
      · exact inv_0 t
    · by_cases h1 : ((h : ℤ) + 2) ∣ t - s
      · obtain ⟨k, hk⟩ := h1
        rw [if_pos ⟨k + 1, by linarith⟩, if_pos ⟨k, hk⟩, hk, show t + ((h : ℤ) + 2) - s = ((h : ℤ) + 2) * (k + 1) by linarith,
          Int.mul_ediv_cancel_left _ hL.ne', Int.mul_ediv_cancel_left _ hL.ne', ← sig_1 hd, sig_add]
      · rw [if_neg h1, if_neg, map_zero]
        intro h2; exact h1 (by have := dvd_sub h2 (dvd_refl ((h : ℤ) + 2)); rwa [show t + ((h : ℤ) + 2) - s - ((h : ℤ) + 2) = t - s by ring] at this)⟩

open Classical in
theorem sq_ap (s : ℤ) (w : H) (hw : InV bA bB α β h s w) (t : ℤ) : (sq hd s w hw).1 t = if ((h : ℤ) + 2) ∣ t - s then sig bA ((t - s) / ((h : ℤ) + 2)) w else 0 := rfl

theorem sq_eq {s : ℤ} {w : H} (hw : InV bA bB α β h s w) {v : VV bA bB α β h sh} (h1 : v.1 s = w) (h2 : ∀ t, ¬ ((h : ℤ) + 2) ∣ t - s → v.1 t = 0) : v = sq hd s w hw := by
  classical
  refine Subtype.ext (funext fun t => ?_)
  rw [sq_ap]
  split_ifs with h3
  · obtain ⟨k, hk⟩ := h3
    rw [hk, Int.mul_ediv_cancel_left _ (FANCHAR.Lp h).ne', ← h1, ← per_sig hd]
    exact congrArg v.1 (by linarith [mul_comm ((h : ℤ) + 2) k])
  · exact h2 t h3

theorem sq_self (s : ℤ) (w : H) (hw : InV bA bB α β h s w) : (sq hd s w hw).1 s = w := by
  classical
  rw [sq_ap, sub_self, if_pos (dvd_zero _), Int.zero_ediv, sig_0]

theorem sq_off {s t : ℤ} (w : H) (hw : InV bA bB α β h s w) (ht : ¬ ((h : ℤ) + 2) ∣ t - s) : (sq hd s w hw).1 t = 0 := by
  classical
  rw [sq_ap, if_neg ht]

/-- the up operator on one vector -/
theorem Up_sq {s : ℤ} {w w' : H} (hw : InV bA bB α β h s w) (hw' : InV bA bB α β h (s + 1) w') (e : tr bB (tm β ((h : ℤ) + 2)) (fun t => s + 1 ≤ t) w = w') :
    Up hd (sq hd s w hw) = sq hd (s + 1) w' hw' := by
  refine sq_eq hd hw' ?_ fun t ht => ?_
  · rw [Up_apply, add_sub_cancel_right, sq_self, e]
  · rw [Up_apply, sq_off hd _ _ (by rwa [show t - 1 - s = t - (s + 1) by ring]), map_zero]

theorem Dn_sq {s : ℤ} {w w' : H} (hw : InV bA bB α β h s w) (hw' : InV bA bB α β h (s - 1) w') (e : tr bA (tm α ((h : ℤ) + 2)) (fun t => t < s - 1) w = w') :
    Dn hd (sq hd s w hw) = sq hd (s - 1) w' hw' := by
  refine sq_eq hd hw' ?_ fun t ht => ?_
  · rw [Dn_apply, sub_add_cancel, sq_self, e]
  · rw [Dn_apply, sq_off hd _ _ (by rwa [show t + 1 - s = t - (s - 1) by ring]), map_zero]

variable {j : H →ₗ[ℝ] K} {p : K →ₗ[ℝ] H} (hp : ∀ w, p (j w) = w) {Cu : ℤ → Submodule ℝ K} (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w)
  (hr : ∀ s, ∀ k ∈ Cu s, j (p k) = k) {Sh : K →ₗ[ℝ] K} (hS : ∀ w, Sh (j w) = j (sh w))

include hc hr in
theorem cu_inv {s : ℤ} (w : Cu s) : InV bA bB α β h s (p w) := (hc s _).1 (by rw [hr s _ w.2]; exact w.2)

/-- the map from `⊕_s 𝒱_s` to the periodic sequences -/
noncomputable def f0 (hd : Dat bA bB α β h sh) (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w) (hr : ∀ s, ∀ k ∈ Cu s, j (p k) = k) :
    (DirectSum ℤ fun s => Cu s) →ₗ[ℝ] VV bA bB α β h sh :=
  DirectSum.toModule ℝ ℤ _ fun s =>
    { toFun := fun w => sq hd s (p w) (cu_inv hc hr w)
      map_add' := fun v w => by
        symm
        refine sq_eq hd _ ?_ fun t ht => ?_
        · rw [Submodule.coe_add, Submodule.coe_add, Pi.add_apply, sq_self, sq_self, map_add]
        · rw [Submodule.coe_add, Pi.add_apply, sq_off hd _ _ ht, sq_off hd _ _ ht, add_zero]
      map_smul' := fun r w => by
        symm
        refine sq_eq hd _ ?_ fun t ht => ?_
        · rw [RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, sq_self, map_smul]
        · rw [RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, sq_off hd _ _ ht, smul_zero] }

theorem f0_lof (s : ℤ) (w : Cu s) : f0 hd hc hr (DirectSum.lof ℝ ℤ (fun s => Cu s) s w) = sq hd s (p w) (cu_inv hc hr w) := by
  unfold f0; rw [DirectSum.toModule_lof]; rfl

include hp hS in
theorem f0_rl : Rl Cu Sh ((h : ℤ) + 2) ≤ LinearMap.ker (f0 hd hc hr) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s, w, w', e, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, f0_lof, f0_lof, sub_eq_zero]
  refine sq_eq hd _ ?_ fun t ht => ?_
  · have h1 := per_sig hd (sq hd (s + ((h : ℤ) + 2)) (p w') (cu_inv hc hr w')) s 1
    rw [one_mul, sq_self, sig_1 hd] at h1
    have h2 : p (Sh w) = sh (p w) := by
      conv_lhs => rw [← hr s _ w.2, hS, hp]
    replace h1 := h1.symm.trans ((congrArg p e).trans h2)
    have h3 : sh ((sq hd (s + ((h : ℤ) + 2)) (p w') (cu_inv hc hr w')).1 s - p w) = 0 := by rw [map_sub, h1, sub_self]
    exact sub_eq_zero.1 (sh_inj hd.shA h3)
  · refine sq_off hd _ _ fun h2 => ht ?_
    have := dvd_add h2 (dvd_refl ((h : ℤ) + 2)); rwa [show t - (s + ((h : ℤ) + 2)) + ((h : ℤ) + 2) = t - s by ring] at this

/-- from the quotient to the periodic sequences -/
noncomputable def f1 (hd : Dat bA bB α β h sh) (hp : ∀ w, p (j w) = w) (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w) (hr : ∀ s, ∀ k ∈ Cu s, j (p k) = k) (hS : ∀ w, Sh (j w) = j (sh w)) :
    Qo Cu Sh ((h : ℤ) + 2) →ₗ[ℝ] VV bA bB α β h sh := (Rl Cu Sh ((h : ℤ) + 2)).liftQ (f0 hd hc hr) (f0_rl hd hp hc hr hS)

theorem f1_qc (s : ℤ) (w : Cu s) : f1 hd hp hc hr hS (qc Cu Sh ((h : ℤ) + 2) s w) = sq hd s (p w) (cu_inv hc hr w) := f0_lof hd hc hr s w

/-- the class of `v s` for a periodic sequence `v` -/
noncomputable def g0 (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w) (Sh : K →ₗ[ℝ] K) (s : ℤ) : VV bA bB α β h sh →ₗ[ℝ] Qo Cu Sh ((h : ℤ) + 2) :=
  qc Cu Sh ((h : ℤ) + 2) s ∘ₗ
    { toFun := fun v => ⟨j (v.1 s), (hc s _).2 (v.2.1 s)⟩
      map_add' := fun v w => Subtype.ext (by simp)
      map_smul' := fun r w => Subtype.ext (by simp) }

noncomputable def g1 (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w) (Sh : K →ₗ[ℝ] K) : VV bA bB α β h sh →ₗ[ℝ] Qo Cu Sh ((h : ℤ) + 2) :=
  ∑ s ∈ Finset.Ico (0 : ℤ) ((h : ℤ) + 2), g0 hc Sh s

theorem g0_ap (s : ℤ) (v : VV bA bB α β h sh) : g0 hc Sh s v = qc Cu Sh ((h : ℤ) + 2) s ⟨j (v.1 s), (hc s _).2 (v.2.1 s)⟩ := rfl

include hd hS in
theorem g0_per (v : VV bA bB α β h sh) (s k : ℤ) : g0 hc Sh (s + k * ((h : ℤ) + 2)) v = g0 hc Sh s v := by
  have h1 : ∀ s, g0 hc Sh (s + ((h : ℤ) + 2)) v = g0 hc Sh s v := fun s => by
    rw [g0_ap, g0_ap]
    refine qc_rel ?_
    dsimp only; rw [hS, ← v.2.2]
  induction k using Int.induction_on with
  | zero => rw [zero_mul, add_zero]
  | succ k ih => rw [show s + ((k : ℤ) + 1) * ((h : ℤ) + 2) = s + k * ((h : ℤ) + 2) + ((h : ℤ) + 2) by ring, h1, ih]
  | pred k ih => rw [← h1 (s + (-(k : ℤ) - 1) * ((h : ℤ) + 2)), show s + (-(k : ℤ) - 1) * ((h : ℤ) + 2) + ((h : ℤ) + 2) = s + -(k : ℤ) * ((h : ℤ) + 2) by ring, ih]

theorem uniq_s (s : ℤ) : ∃ s0 ∈ Finset.Ico (0 : ℤ) ((h : ℤ) + 2), ∃ k, s = s0 + k * ((h : ℤ) + 2) ∧ ∀ s' ∈ Finset.Ico (0 : ℤ) ((h : ℤ) + 2), s' ≠ s0 → ¬ ((h : ℤ) + 2) ∣ s' - s := by
  have hL := FANCHAR.Lp h
  have h1 := Int.emod_nonneg s hL.ne'
  have h2 := Int.emod_lt_of_pos s hL
  have h3 := Int.mul_ediv_add_emod s ((h : ℤ) + 2)
  refine ⟨s % (h + 2), Finset.mem_Ico.2 ⟨h1, h2⟩, s / (h + 2), by linarith [mul_comm ((h : ℤ) + 2) (s / (h + 2))], fun s' hs' hne hdv => hne ?_⟩
  have h4 := Finset.mem_Ico.1 hs'
  have h5 := Int.emod_emod_of_dvd s' (dvd_refl ((h : ℤ) + 2))
  rw [← Int.emod_eq_of_lt h4.1 h4.2]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd hdv)

theorem f1_g1 (v : VV bA bB α β h sh) : f1 hd hp hc hr hS (g1 hc Sh v) = v := by
  unfold g1
  rw [LinearMap.sum_apply, map_sum]
  simp only [g0_ap, f1_qc, hp]
  refine Subtype.ext (funext fun t => ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  obtain ⟨s0, hs0, k, hk, hu⟩ := uniq_s (h := h) t
  rw [Finset.sum_eq_single s0 (fun s hs hne => sq_off hd _ _ fun h2 => hu s hs hne (by rw [← neg_sub]; exact (dvd_neg).2 h2)) (fun h => absurd hs0 h)]
  rw [hk, per_sig hd, sq_self, per_sig hd]

theorem g1_f1 (x : Qo Cu Sh ((h : ℤ) + 2)) : g1 hc Sh (f1 hd hp hc hr hS x) = x := by
  have : g1 hc Sh ∘ₗ f1 hd hp hc hr hS = LinearMap.id := by
    refine qo_ext fun s w => ?_
    rw [LinearMap.comp_apply, f1_qc, LinearMap.id_apply]
    unfold g1
    rw [LinearMap.sum_apply]
    obtain ⟨s0, hs0, k, hk, hu⟩ := uniq_s (h := h) s
    rw [Finset.sum_eq_single s0 (fun s' hs hne => ?_) (fun h => absurd hs0 h)]
    · rw [← g0_per hd hc hS _ s0 k, ← hk, g0_ap]
      congr 1; refine Subtype.ext ?_; dsimp only; rw [sq_self, hr s _ w.2]
    · rw [g0_ap]
      have : (⟨j ((sq hd s (p w) (cu_inv hc hr w)).1 s'), (hc s' _).2 ((sq hd s (p w) (cu_inv hc hr w)).2.1 s')⟩ : Cu s') = 0 := by
        refine Subtype.ext ?_; dsimp only; rw [sq_off hd _ _ (hu s' hs hne), map_zero]; rfl
      rw [this, map_zero]
  exact LinearMap.congr_fun this x

noncomputable def qe (hd : Dat bA bB α β h sh) (hp : ∀ w, p (j w) = w) (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w) (hr : ∀ s, ∀ k ∈ Cu s, j (p k) = k) (hS : ∀ w, Sh (j w) = j (sh w)) :
    Qo Cu Sh ((h : ℤ) + 2) ≃ₗ[ℝ] VV bA bB α β h sh :=
  LinearEquiv.ofLinear (f1 hd hp hc hr hS) (g1 hc Sh) (LinearMap.ext fun v => f1_g1 hd hp hc hr hS v) (LinearMap.ext fun x => g1_f1 hd hp hc hr hS x)

/-- a vector of `𝒱_s ` minus its projection -/
theorem pr_up (hd : Dat bA bB α β h sh) {s : ℤ} {w w' b a : H} (hw : InV bA bB α β h s w) (hw' : InV bA bB α β h (s + 1) w') (hb : Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s + 1) b)
    (ha : Sup bA (tm α ((h : ℤ) + 2)) (fun t => s + 1 ≤ t) a) (e : w - w' = b + a) : tr bB (tm β ((h : ℤ) + 2)) (fun t => s + 1 ≤ t) w = w' := by
  have h1 : a = 0 := by
    refine Sup.disj ha ?_
    have : a = w - w' - b := by rw [e]; abel
    rw [this]
    exact (((hw.1.mono fun t ht => by linarith).sub hw'.1).sub (B_lt hd hb)).mono fun t ht => by linarith
  have h2 : w = w' + b := by rw [h1, add_zero] at e; rw [← e]; abel
  rw [h2, map_add, tr_eq_self hw'.2, tr_eq_zero (hb.mono fun t ht => by linarith), add_zero]

theorem pr_dn (hd : Dat bA bB α β h sh) {s : ℤ} {w w' b a : H} (hw : InV bA bB α β h s w) (hw' : InV bA bB α β h (s - 1) w') (hb : Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s - 1) b)
    (ha : Sup bA (tm α ((h : ℤ) + 2)) (fun t => s - 1 ≤ t) a) (e : w - w' = b + a) : tr bA (tm α ((h : ℤ) + 2)) (fun t => t < s - 1) w = w' := by
  have h1 : b = 0 := by
    refine Sup.disj hb ?_
    have : b = w - w' - a := by rw [e]; abel
    rw [this]
    exact (((hw.2.mono fun t ht => by linarith).sub hw'.2).sub (A_ge hd ha)).mono fun t ht => by linarith
  have h2 : w = w' + a := by rw [h1, zero_add] at e; rw [← e]; abel
  rw [h2, map_add, tr_eq_self hw'.1, tr_eq_zero (ha.mono fun t ht => by linarith), add_zero]

theorem aux_sum {u v b x y : H} (e1 : u = v + b) (e2 : v = x + y) : u - x = b + y := by rw [e1, e2]; abel

/-- the direct sum `H = B_{<s} ⊕ 𝒱_s ⊕ A_{≥s}` -/
theorem pr_ex (hd : Dat bA bB α β h sh) (s : ℤ) (u : H) : ∃ w b a, InV bA bB α β h s w ∧ Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s) b ∧ Sup bA (tm α ((h : ℤ) + 2)) (fun t => s ≤ t) a ∧ u - w = b + a := by
  have e1 := tr_true bB (tm β ((h : ℤ) + 2)) (S := fun t => s ≤ t) u
  set v := tr bB (tm β ((h : ℤ) + 2)) (fun t => s ≤ t) u with hv
  have e2 := tr_true bA (tm α ((h : ℤ) + 2)) (S := fun t => t < s) v
  have ha : Sup bA (tm α ((h : ℤ) + 2)) (fun t => s ≤ t) (tr bA (tm α ((h : ℤ) + 2)) (fun t => ¬ t < s) v) := (sup_tr _ _ _ _).mono fun t ht => not_lt.1 ht
  refine ⟨tr bA (tm α ((h : ℤ) + 2)) (fun t => t < s) v, tr bB (tm β ((h : ℤ) + 2)) (fun t => ¬ s ≤ t) u, tr bA (tm α ((h : ℤ) + 2)) (fun t => ¬ t < s) v,
    ⟨sup_tr _ _ _ _, ?_⟩, (sup_tr _ _ _ _).mono fun t ht => not_le.1 ht, ha, ?_⟩
  · rw [eq_sub_of_add_eq e2.symm]
    exact (sup_tr _ _ _ _).sub (A_ge hd ha)
  · exact aux_sum e1 e2

theorem pr_un (hd : Dat bA bB α β h sh) {s : ℤ} {w w' b a b' a' u : H} (hw : InV bA bB α β h s w) (hw' : InV bA bB α β h s w') (hb : Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s) b)
    (ha : Sup bA (tm α ((h : ℤ) + 2)) (fun t => s ≤ t) a) (hb' : Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s) b')
    (ha' : Sup bA (tm α ((h : ℤ) + 2)) (fun t => s ≤ t) a') (e : u - w = b + a) (e' : u - w' = b' + a') : w = w' := by
  have h0 : w - w' = (b' - b) + (a' - a) := by
    have : w - w' = (u - w') - (u - w) := by abel
    rw [this, e, e']; abel
  have h1 : a' - a = 0 := by
    refine Sup.disj (ha'.sub ha) ?_
    have : a' - a = w - w' - (b' - b) := by rw [h0]; abel
    rw [this]; exact ((hw.1.sub hw'.1).sub (B_lt hd (hb'.sub hb))).mono fun t ht => by linarith
  rw [h1, add_zero] at h0
  exact sub_eq_zero.1 (Sup.disj (hw.2.sub hw'.2) (by rw [h0]; exact (hb'.sub hb).mono fun t ht => by linarith))

end Iso

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

open Module FANCHAR

section AbsChar

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K : Type} [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]

variable {bA bB : Basis (ι × ℤ) ℝ H} {α β : ι → ℤ} {h : ℕ} {sh : H →ₗ[ℝ] H}

theorem abs_char (hd : Dat bA bB α β h sh) {j : H →ₗ[ℝ] K} {p : K →ₗ[ℝ] H} (hp : ∀ w, p (j w) = w) {Cu BB AA : ℤ → Submodule ℝ K} (hc : ∀ s w, j w ∈ Cu s ↔ InV bA bB α β h s w)
    (hr : ∀ s, ∀ k ∈ Cu s, j (p k) = k) {Sh : K →ₗ[ℝ] K} (hS : ∀ w, Sh (j w) = j (sh w))
    (hB : ∀ s k, k ∈ BB s ↔ ∃ b, Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s) b ∧ j b = k) (hA : ∀ s k, k ∈ AA s ↔ ∃ b, Sup bA (tm α ((h : ℤ) + 2)) (fun t => s ≤ t) b ∧ j b = k)
    {L : ℤ} (hL : L = (h : ℤ) + 2) {G : Matrix ι ι ℝ} {κ : ι → ι → ℤ} (hG : ∀ i j m m', bA.repr (bB (j, m)) (i, m') = if m' = m + κ i j then G i j else 0) :
    (∀ s u, ∃! w, w ∈ Cu s ∧ j u - w ∈ BB s ⊔ AA s) ∧ Module.Finite ℝ (Qo Cu Sh L) ∧
    ∃ U D : Module.End ℝ (Qo Cu Sh L), (∀ s (w : Cu s) (w' : Cu (s + 1)), (w : K) - w' ∈ BB (s + 1) ⊔ AA (s + 1) → U (qc Cu Sh L s w) = qc Cu Sh L (s + 1) w') ∧
      (∀ s (w : Cu s) (w' : Cu (s - 1)), (w : K) - w' ∈ BB (s - 1) ⊔ AA (s - 1) → D (qc Cu Sh L s w) = qc Cu Sh L (s - 1) w') ∧
      ∀ q x : ℝ, (Mq G (fun i j => β j + 1 - (α i + κ i j * L)) q x).det = G.det * LinearMap.det ((x + q) • (1 : Module.End ℝ (Qo Cu Sh L)) - U - D - q • (U * D)) := by
  subst hL
  have hj : Function.Injective j := fun a b e => by rw [← hp a, e, hp]
  have hsup : ∀ s k, k ∈ BB s ⊔ AA s ↔ ∃ b a, Sup bB (tm β ((h : ℤ) + 2)) (fun t => t < s) b ∧ Sup bA (tm α ((h : ℤ) + 2)) (fun t => s ≤ t) a ∧ k = j (b + a) := by
    intro s k
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨_, hy, _, hz, rfl⟩
      obtain ⟨b, hb, rfl⟩ := (hB _ _).1 hy
      obtain ⟨a, ha, rfl⟩ := (hA _ _).1 hz
      exact ⟨b, a, hb, ha, (map_add _ _ _).symm⟩
    · rintro ⟨b, a, hb, ha, rfl⟩
      exact ⟨_, (hB _ _).2 ⟨b, hb, rfl⟩, _, (hA _ _).2 ⟨a, ha, rfl⟩, (map_add _ _ _).symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s u
    obtain ⟨w, b, a, hw, hb, ha, e⟩ := pr_ex hd s u
    refine ⟨j w, ⟨(hc _ _).2 hw, (hsup _ _).2 ⟨b, a, hb, ha, by rw [← e, map_sub]⟩⟩, ?_⟩
    rintro k ⟨hk, hk2⟩
    obtain ⟨b', a', hb', ha', e'⟩ := (hsup _ _).1 hk2
    have hw' : InV bA bB α β h s (p k) := (hc _ _).1 (by rw [hr s _ hk]; exact hk)
    rw [← hr s _ hk]; congr 1
    refine pr_un hd hw' hw hb' ha' hb ha (hj ?_) e
    rw [← e', map_sub, hr s _ hk]
  · haveI := fin hd
    exact Module.Finite.equiv (qe hd hp hc hr hS).symm
  · let e := qe hd hp hc hr hS
    have he : ∀ s w, e (qc Cu Sh ((h : ℤ) + 2) s w) = sq hd s (p w) (cu_inv hc hr w) := fun s w => f1_qc hd hp hc hr hS s w
    have hsub : ∀ {s s'} (w : Cu s) (w' : Cu s') {b a : H}, (w : K) - w' = j (b + a) → p (w : K) - p (w' : K) = b + a := fun {s s'} w w' {b a} e => by
      rw [← hp (b + a), ← e, map_sub]
    refine ⟨e.symm.toLinearMap ∘ₗ Up hd ∘ₗ e.toLinearMap, e.symm.toLinearMap ∘ₗ Dn hd ∘ₗ e.toLinearMap, ?_, ?_, ?_⟩
    · intro s w w' hh
      obtain ⟨b, a, hb, ha, e1⟩ := (hsup _ _).1 hh
      change e.symm (Up hd (e _)) = _
      rw [LinearEquiv.symm_apply_eq, he, he]
      exact Up_sq hd _ _ (pr_up hd (cu_inv hc hr w) (cu_inv hc hr w') hb ha (hsub w w' e1))
    · intro s w w' hh
      obtain ⟨b, a, hb, ha, e1⟩ := (hsup _ _).1 hh
      change e.symm (Dn hd (e _)) = _
      rw [LinearEquiv.symm_apply_eq, he, he]
      exact Dn_sq hd _ _ (pr_dn hd (cu_inv hc hr w) (cu_inv hc hr w') hb ha (hsub w w' e1))
    · intro q x
      rw [det_idq hd hG q x, ← LinearMap.det_conj _ e.symm]
      congr 2
      refine LinearMap.ext fun v => ?_
      change e.symm ((x + q) • e v - (Dn hd (e v) + Up hd (e v) + q • Up hd (Dn hd (e v)))) =
        (x + q) • v - e.symm (Up hd (e v)) - e.symm (Dn hd (e v)) - q • e.symm (Up hd (e (e.symm (Dn hd (e v)))))
      rw [map_sub, map_add, map_add, map_smul, map_smul, e.symm_apply_apply, e.apply_symm_apply]
      abel

end AbsChar

section Defs8

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The shift `sh_m` on the real vector space with a basis indexed by the places: `sh_m ã = (sh_m a)~`. -/
noncomputable def shH (χ : Bicolouring cs) (st : B → B) (m : ℕ) : (ℤ × B →₀ ℝ) →ₗ[ℝ] (ℤ × B →₀ ℝ) := Finsupp.lmapDomain ℝ ℝ (shk χ st m 1)

/-- The sum of the spaces `A_t`, `t ∈ S`: the span of the `ã` with `a ∈ C` and `t_a ∈ S`. -/
noncomputable def Asp (C : Set (ℤ × B)) (S : Set ℤ) : Submodule ℝ (ℤ × B →₀ ℝ) := Submodule.span ℝ {v | ∃ a ∈ C, a.1 ∈ S ∧ v = Finsupp.single a 1}

/-- The sum of the spaces `B_t`, `t ∈ S`: the span of the `b̃` with `b ∈ D` and `t_b ∈ S`. -/
noncomputable def Bsp (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (S : Set ℤ) : Submodule ℝ (ℤ × B →₀ ℝ) :=
  Submodule.span ℝ {v | ∃ b ∈ D, b.1 ∈ S ∧ v = tb χ m C G b}

/-- The cut space `𝒱_s = A_{<s} ∩ B_{≥s}`. -/
noncomputable def Cut (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) : Submodule ℝ (ℤ × B →₀ ℝ) := Asp C (Set.Iio s) ⊓ Bsp χ m C D G (Set.Ici s)

/-- The space `𝒱`: the quotient of `⊕_s 𝒱_s` by the image of `sh_m - 1`. -/
abbrev CutQ (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) : Type := Qo (Cut χ m C D G) (shH χ st m) (Lp χ m)

/-- The class in `𝒱` of a vector of `𝒱_s`. -/
noncomputable def cc (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) : Cut χ m C D G s →ₗ[ℝ] CutQ χ st m C D G := qc (Cut χ m C D G) (shH χ st m) (Lp χ m) s

/-- `w'` is the projection of `w` to `𝒱_s` along `B_{<s} ⊕ A_{≥s}`. -/
def IsPr (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (s : ℤ) (w w' : ℤ × B →₀ ℝ) : Prop :=
  w' ∈ Cut χ m C D G s ∧ w - w' ∈ Bsp χ m C D G (Set.Iio s) ⊔ Asp C (Set.Ici s)

/-- `U` is the map `Up` on `𝒱`: on `𝒱_s` it is the projection to `𝒱_{s+1}`. -/
def IsUpp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (U : Module.End ℝ (CutQ χ st m C D G)) : Prop :=
  ∀ s (w : Cut χ m C D G s) (w' : Cut χ m C D G (s + 1)), IsPr χ m C D G (s + 1) w w' → U (cc χ st m C D G s w) = cc χ st m C D G (s + 1) w'

/-- `D'` is the map `Dn` on `𝒱`: on `𝒱_s` it is the projection to `𝒱_{s-1}`. -/
def IsDnn (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) (D' : Module.End ℝ (CutQ χ st m C D G)) : Prop :=
  ∀ s (w : Cut χ m C D G s) (w' : Cut χ m C D G (s - 1)), IsPr χ m C D G (s - 1) w w' → D' (cc χ st m C D G s w) = cc χ st m C D G (s - 1) w'

end Defs8

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Cha

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D S : Set (ℤ × B)} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

/-- the lifts are indexed by a label and an integer -/
noncomputable def lev (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hC : IsPC χ st m S) (hx : Enu χ st m S x) : B × ℤ ≃ S :=
  Equiv.ofBijective (fun p => ⟨shk χ st m p.2 (x p.1), hC.sh _ (hx.1 p.1) p.2⟩) (by
    have hL := L_pos hM χ (m := m)
    constructor
    · rintro ⟨i, k⟩ ⟨j, l⟩ e
      have e' := congrArg Subtype.val e
      dsimp only at e'
      obtain ⟨r, -, hr⟩ := hx.2 _ (hC.sh _ (hx.1 i) k)
      have h1 : i = j := by rw [hr i ⟨k, rfl⟩, hr j ⟨l, e'⟩]
      subst h1
      have h2 := congrArg Prod.fst e'
      rw [sh_fst', sh_fst', add_right_inj] at h2
      rw [mul_right_cancel₀ hL.ne' h2]
    · rintro ⟨a, ha⟩
      obtain ⟨i, ⟨k, hk⟩, -⟩ := hx.2 a ha
      exact ⟨(i, k), Subtype.ext hk.symm⟩)

/-- a basis of `ℋ` that is indexed by the lifts, in the coordinates (label, integer) -/
theorem bas_ex (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hS : IsPC χ st m S) (hx : Enu χ st m S x) (v : ℤ × B → ℤ × B →₀ ℝ)
    (h1 : LinearIndependent ℝ fun a : S => v a) (h2 : Submodule.span ℝ (Set.range fun a : S => v a) = Finsupp.supported ℝ ℝ C) :
    ∃ b : Basis (B × ℤ) ℝ (Finsupp.supported ℝ ℝ C), ∀ i k, ((b (i, k) : Finsupp.supported ℝ ℝ C) : ℤ × B →₀ ℝ) = v (shk χ st m k (x i)) := by
  refine ⟨((Basis.span h1).map (LinearEquiv.ofEq _ _ h2)).reindex (lev χ hM hst hS hx).symm, fun i k => ?_⟩
  rw [Basis.reindex_apply, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  rfl

/-- the support condition as a span -/
theorem sup_sp (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hS : IsPC χ st m S) (hx : Enu χ st m S x) {v : ℤ × B → ℤ × B →₀ ℝ}
    {b : Basis (B × ℤ) ℝ (Finsupp.supported ℝ ℝ C)} (hb : ∀ i k, ((b (i, k) : Finsupp.supported ℝ ℝ C) : ℤ × B →₀ ℝ) = v (shk χ st m k (x i))) {L : ℤ} (hL : L = LL) (T : Set ℤ) (w : Finsupp.supported ℝ ℝ C) :
    Sup b (tm (fun i => (x i).1) L) (fun t => t ∈ T) w ↔ (w : ℤ × B →₀ ℝ) ∈ Submodule.span ℝ {u | ∃ a ∈ S, a.1 ∈ T ∧ u = v a} := by
  subst hL
  rw [← mem_sp]
  have e : {u | ∃ a ∈ S, a.1 ∈ T ∧ u = v a} = (Finsupp.supported ℝ ℝ C).subtype '' (b '' {p | tm (fun i => (x i).1) LL p ∈ T}) := by
    ext u; constructor
    · rintro ⟨a, ha, h1, rfl⟩
      obtain ⟨i, ⟨k, rfl⟩, -⟩ := hx.2 a ha
      exact ⟨_, ⟨(i, k), h1, rfl⟩, hb i k⟩
    · rintro ⟨_, ⟨⟨i, k⟩, h1, rfl⟩, rfl⟩
      exact ⟨_, hS.sh _ (hx.1 i) k, h1, hb i k⟩
  rw [e, ← Submodule.map_span]
  constructor
  · intro h; exact ⟨w, h, rfl⟩
  · rintro ⟨w', h, e⟩; rwa [← Subtype.ext e]

theorem shH_s (a : ℤ × B) : shH χ st m (Finsupp.single a 1) = Finsupp.single (shk χ st m 1 a) 1 := by
  unfold shH; rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem tb_sh (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hm2 : 2 ≤ m) (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hG : IsG χ m C D G) (hx : Enu χ st m C x) {b : ℤ × B} (hb : b ∈ D) (k : ℤ) :
    tb χ m C G (shk χ st m k b) = ∑ i, G (lif χ st m (b.1 - LL + 1) (x i)) b • Finsupp.single (shk χ st m k (lif χ st m (b.1 - LL + 1) (x i))) 1 := by
  have hm : 1 ≤ m := by omega
  unfold tb
  rw [sum_Wn hM χ hst hC hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (shk χ st m k b).1 - LL + 1 = (b.1 - LL + 1) + k * LL := by rw [sh_fst']; ring
  have e2 := lif_sh hM χ hst (m := m) k 0 (b.1 - LL + 1) (x i)
  rw [sh_zero'] at e2
  rw [e, e2, G_sh hM χ hm hst hC hD hG k hb (lif_mem hM χ hC _ (hx.1 i))]

/-- Proposition 11.8 -/
theorem mchar (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K) (hx0 : Enu χ st m C x) (hz0 : Enu χ st m D z) :
    (∀ s, ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w, IsPr χ m C D G s u w) ∧ Module.Finite ℝ (CutQ χ st m C D G) ∧
    ∃ U D' : Module.End ℝ (CutQ χ st m C D G), IsUpp χ st m C D G U ∧ IsDnn χ st m C D G D' ∧
      ∀ q μ : ℝ, (Mq (Gm χ st m G x z) (fun i j => Eab χ st m (x i) (z j)) q μ).det =
        (Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (CutQ χ st m C D G)) - U - D' - q • (U * D')) := by
  have hm : 1 ≤ m := by omega
  have hLp := L_pos hM χ (m := m)
  rw [Gm_norm hM χ hm hst hC hD hG hx0 hz0]
  simp only [fun i j => Eab_norm hM χ hst (m := m) (x i) (z j)]
  have hx := enu_lif hM χ hst hC hx0 0
  have hz := enu_lif hM χ hst hD hz0 0
  have hxw : ∀ i, 0 ≤ (lif χ st m 0 (x i)).1 ∧ (lif χ st m 0 (x i)).1 ≤ 0 + LL - 1 := fun i => lif_win hM χ 0 _
  generalize hx' : (fun i => lif χ st m 0 (x i)) = x' at hx
  generalize hz' : (fun j => lif χ st m 0 (z j)) = z' at hz
  have ex : ∀ i, lif χ st m 0 (x i) = x' i := fun i => congrFun hx' i
  have ez : ∀ i, lif χ st m 0 (z i) = z' i := fun i => congrFun hz' i
  simp only [ex, ez] at hxw ⊢
  clear hx' hz' ex ez hx0 hz0
  obtain ⟨li, sp⟩ := tb_basis χ hM hm2 hC hD h1 hG hK
  obtain ⟨bA, hA⟩ := bas_ex (C := C) χ hM hst hC hx (fun a => Finsupp.single a 1) ((Finsupp.linearIndependent_single_one ℝ (ℤ × B)).comp _ Subtype.val_injective)
    (by rw [Finsupp.supported_eq_span_single]; congr 1; ext v; simp)
  obtain ⟨bB, hB⟩ := bas_ex (C := C) χ hM hst hD hz (tb χ m C G) li sp
  have hL : ((m * χ.order : ℕ) : ℤ) + 2 = LL := by unfold Lp; push_cast; ring
  have sA := fun T w => sup_sp χ hM hst hC hx (v := fun a => Finsupp.single a 1) hA hL T w
  have sB := fun T w => sup_sp χ hM hst hD hz hB hL T w
  let j : ↥(Finsupp.supported ℝ ℝ C) →ₗ[ℝ] (ℤ × B →₀ ℝ) := (Finsupp.supported ℝ ℝ C).subtype
  let p : (ℤ × B →₀ ℝ) →ₗ[ℝ] ↥(Finsupp.supported ℝ ℝ C) := Finsupp.restrictDom ℝ ℝ C
  have hp : p ∘ₗ j = LinearMap.id := Finsupp.restrictDom_comp_subtype C
  have hp' : ∀ w, p (j w) = w := fun w => LinearMap.congr_fun hp w
  have hle : ∀ T, Asp C T ≤ Finsupp.supported ℝ ℝ C := fun T => Submodule.span_le.2 (by
    rintro _ ⟨a, ha, -, rfl⟩; exact Finsupp.single_mem_supported ℝ _ ha)
  have hleB : ∀ T, Bsp χ m C D G T ≤ Finsupp.supported ℝ ℝ C := fun T => Submodule.span_le.2 (by
    rintro _ ⟨b, hb, -, rfl⟩; rw [← sp]; exact Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
  have hback : ∀ k ∈ Finsupp.supported ℝ ℝ C, j (p k) = k := fun k hk => congrArg j (hp' ⟨k, hk⟩)
  have hShA : ∀ i k, shH χ st m (bA (i, k) : ℤ × B →₀ ℝ) = (bA (i, k + 1) : ℤ × B →₀ ℝ) := fun i k => by
    rw [hA, hA, shH_s, sh_sh' hM χ hst, add_comm 1 k]
  have hShB : ∀ i k, shH χ st m (bB (i, k) : ℤ × B →₀ ℝ) = (bB (i, k + 1) : ℤ × B →₀ ℝ) := fun i k => by
    rw [hB, hB, tb_sh χ hM hst hm2 hC hD hG hx (hz.1 i), tb_sh χ hM hst hm2 hC hD hG hx (hz.1 i), map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, shH_s, sh_sh' hM χ hst, add_comm 1 k]
  let sh : ↥(Finsupp.supported ℝ ℝ C) →ₗ[ℝ] ↥(Finsupp.supported ℝ ℝ C) := bA.constr ℝ fun q => bA (q.1, q.2 + 1)
  have hshb : ∀ i k, sh (bA (i, k)) = bA (i, k + 1) := fun i k => by simp only [sh]; rw [Basis.constr_basis]
  have hsh : ∀ w, shH χ st m (j w) = j (sh w) := by
    have : shH χ st m ∘ₗ j = j ∘ₗ sh := bA.ext fun q => by
      obtain ⟨i, k⟩ := q
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hshb]; exact hShA i k
    exact fun w => LinearMap.congr_fun this w
  let κ : B → B → ℤ := fun i l => -(((x' i).1 - ((z' l).1 - LL + 1)) / LL)
  have hlif : ∀ i l, lif χ st m ((z' l).1 - LL + 1) (x' i) = shk χ st m (κ i l) (x' i) := fun i l => rfl
  have hBA : ∀ l n, bB (l, n) = ∑ i, Gm χ st m G x' z' i l • bA (i, n + κ i l) := by
    intro l n
    apply Subtype.ext
    rw [hB, tb_sh χ hM hst hm2 hC hD hG hx (hz.1 l), Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, hA, hlif, sh_sh' hM χ hst]; rfl
  have hd : Dat (H := ↥(Finsupp.supported ℝ ℝ C)) bA bB (fun i => (x' i).1) (fun i => (z' i).1) (m * χ.order) sh := by
    refine ⟨hshb, fun i k => Subtype.ext ((hsh _).symm.trans (hShB i k)), fun i => (hxw i).1, fun i => ?_, ?_, ?_⟩
    · have := (hxw i).2; rw [hL]; omega
    · rintro ⟨l, n⟩
      have hb := hD.sh _ (hz.1 l) n
      refine (sA {t | t ≤ (shk χ st m n (z' l)).1 ∧ (shk χ st m n (z' l)).1 - (m * χ.order : ℕ) ≤ t} _).2 ?_ |>.mono fun t ht => ?_
      · rw [hB]
        refine Submodule.sum_mem _ fun a ha => ?_
        by_cases h0 : G a (shk χ st m n (z' l)) = 0
        · rw [h0, zero_smul]; exact zero_mem _
        · have h2 := G_rng hM χ hC h1 hD.pl hG hb ha h0
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ((mem_Wn χ).1 ha).1, ⟨by linarith [h2.1], ?_⟩, rfl⟩)
          have h3 : (χ.order : ℤ) ≤ ((m * χ.order : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hm
          linarith [h2.2]
      · rw [hL]; exact ht
    · rintro ⟨i, n⟩
      have ha := hC.sh _ (hx.1 i) n
      refine (sB {t | (shk χ st m n (x' i)).1 ≤ t ∧ t ≤ (shk χ st m n (x' i)).1 + (m * χ.order : ℕ)} _).2 ?_ |>.mono fun t ht => ?_
      · rw [hA, K_inv χ hM hm2 hC hD h1 hG hK ha]
        refine Submodule.sum_mem _ fun b hb => ?_
        by_cases h0 : K b (shk χ st m n (x' i)) = 0
        · rw [h0, zero_smul]; exact zero_mem _
        · have h2 := K_rng hM χ hD h1 hK ha hb h0
          refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ((mem_Wn χ).1 hb).1, ⟨by linarith [h2.1], ?_⟩, rfl⟩)
          have h3 : (χ.order : ℤ) ≤ ((m * χ.order : ℕ) : ℤ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hm
          linarith [h2.2]
      · rw [hL]; exact ht
  have hGr : ∀ i l n n', bA.repr (bB (l, n)) (i, n') = if n' = n + κ i l then Gm χ st m G x' z' i l else 0 := by
    intro i l n n'
    rw [hBA, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases h : n' = n + κ i l
      · rw [if_pos (by rw [h]), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (Prod.mk.inj h').2.symm), if_neg h, mul_zero]
    · intro i' _ hne
      rw [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg (fun h' => hne (Prod.mk.inj h').1), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  obtain ⟨r1, r0, U, D', r2, r3, r4⟩ := abs_char hd (j := j) hp' (Cu := Cut χ m C D G) (BB := fun s => Bsp χ m C D G (Set.Iio s)) (AA := fun s => Asp C (Set.Ici s))
    (fun s w => ⟨fun h => ⟨(sA (Set.Iio s) w).2 h.1, (sB (Set.Ici s) w).2 h.2⟩, fun h => ⟨(sA (Set.Iio s) w).1 h.1, (sB (Set.Ici s) w).1 h.2⟩⟩)
    (fun s k hk => hback k (hle _ hk.1)) (Sh := shH χ st m) hsh
    (fun s k => ⟨fun h => ⟨⟨k, hleB _ h⟩, (sB (Set.Iio s) _).2 h, rfl⟩, by rintro ⟨b, hb, rfl⟩; exact (sB (Set.Iio s) _).1 hb⟩)
    (fun s k => ⟨fun h => ⟨⟨k, hle _ h⟩, (sA (Set.Ici s) _).2 h, rfl⟩, by rintro ⟨b, hb, rfl⟩; exact (sA (Set.Ici s) _).1 hb⟩)
    hL.symm hGr
  refine ⟨fun s u hu => r1 s ⟨u, hu⟩, r0, U, D', fun s w w' h => r2 s w w' h.2, fun s w w' h => r3 s w w' h.2, fun q μ => ?_⟩
  rw [← r4 q μ]
  rfl

end Cha

end VIII11M

namespace VIII11M

open F1 F16 FUSSPL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Stmt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- Lemma 11.3 (lem:mlab). -/
def S113 : Prop :=
  (∃ p : (B →₀ ℝ) × ℕ → ℤ × B,
    (∀ a ∈ FUSS.labelsM cs m, PlOf χ m a (p a) ∧ (∀ x, PlOf χ m a x → x = p a) ∧
      (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ (p a)) = a.1 ∨ F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ (p a)) = -a.1)) ∧
    Set.BijOn p (FUSS.labelsM cs m : Set ((B →₀ ℝ) × ℕ)) {x | IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ (m : ℤ) * χ.order + 1} ∧
    (∀ x, IsPl χ x → ∃! a, a ∈ FUSS.labelsM cs m ∧ SL χ st m (p a) x) ∧
    ∀ a ∈ FUSS.labelsM cs m, ∀ a' ∈ FUSS.labelsM cs m, a ≠ a' → (P1OF.CompatP χ m a a' ↔ Cp χ st m (p a) (p a'))) ∧
  (∀ Z, IsPC χ st m Z → ∃ C, Z ⊆ C ∧ IsCl χ st m C) ∧
  (∀ C, IsCl χ st m C → ∃ x : B → ℤ × B, Enu χ st m C x) ∧
  (∀ x y, IsPl χ x → IsPl χ y → 0 ≤ y.1 → y.1 ≤ x.1 → x.1 ≤ (m : ℤ) * χ.order + 1 → bk χ y x = 0 → ∃ C, IsCl χ st m C ∧ x ∈ C ∧ y ∈ C) ∧
  ∀ (s : ℤ) (Z : Finset (ℤ × B)), (∀ z ∈ Z, IsPl χ z ∧ s ≤ z.1 ∧ z.1 ≤ s + Lp χ m - 1) → (∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Cp χ st m x y) →
    (∀ g : ℤ × B → ℝ, ∀ a ∈ Z,
      ((∀ z ∈ Z, a.1 < z.1 → g z = 0) → g a = ip M (∑ z ∈ Z, g z • dv χ z) (lv χ a)) ∧
      ((∀ z ∈ Z, z.1 < a.1 → g z = 0) → g a = -ip M (∑ z ∈ Z, g z • dv χ z) (lv χ (a.1 + 2, a.2)))) ∧
    LinearIndependent ℝ (fun z : Z => dv χ (z : ℤ × B)) ∧ LinearIndependent ℝ (fun z : Z => lv χ (z : ℤ × B))

open Classical in
/-- Lemma 11.4 (lem:mfac), with the statements on the vectors and the elements of a facet that follow it in the print. -/
def S114 : Prop :=
  (∀ x y, cl χ st m (shk χ st m 1 x) (sgv m y) = cl χ st m x y) ∧
  (∀ C, IsCl χ st m C → ∀ s v, F16.CoxeterSystem.geometricRepresentation cs (Cs χ C s) v =
    v - ∑ i ∈ Finset.univ.filter (fun i : B => (s, i) ∈ C), ip M (dv χ (s, i)) v • dv χ (s, i)) ∧
  (∀ C, IsCl χ st m C → ∀ (g : W) (s : ℤ), fac χ st m C g s = fac χ st m C (g * Cs χ C s) (s + 1)) ∧
  (∀ p : (B →₀ ℝ) × ℕ → ℤ × B, (∀ a ∈ FUSS.labelsM cs m, PlOf χ m a (p a)) →
    Set.BijOn (Th χ st m p) (F16.verts (P1OF.cpfL cs χ m) : Set (FUSS.FussVtx B)) (Vtx χ st m) ∧
    (∀ F, (∃ C g, IsCl χ st m C ∧ F = fac χ st m C g 0) ↔ ∃ f, IsFct cs χ m f ∧ F = Th χ st m p '' (f : Set (FUSS.FussVtx B))) ∧
    ∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
      rv χ m false (Th χ st m p v) = ROTCM.rotL B (Real.pi * ((m : ℝ) * (P1OF.pos χ m (v.root, v.colour) : ℝ)) / ((m : ℝ) * χ.order + 2)) (eps χ m (v.root, v.colour) • v.pt, 0) ∧
      rv χ m true (Th χ st m p v) = ze χ m (rv χ m false (Th χ st m p v))) ∧
  (∀ x y, rv χ m false (cl χ st m x y) = ROTCM.rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ)) / ((m : ℝ) * χ.order + 2)) (y, 0) ∧
    rv χ m true (cl χ st m x y) = ROTCM.rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ) + 1) / ((m : ℝ) * χ.order + 2)) (y, 0)) ∧
  (∀ C, IsCl χ st m C → ∀ (g : W) (s : ℤ), fac χ st m C g s ∈ Fcs χ st m) ∧
  (∀ A ∈ Fcs χ st m, ∃ C y f, Fct χ st m C y f A) ∧
  ∀ C y f A, Fct χ st m C y f A → A ∈ Fcs χ st m ∧ (∀ s, f (s + 1) = f s * Cs χ C s) ∧ (∀ s, A = fac χ st m C (f s) s) ∧
    ∀ C' y' f', Fct χ st m C' y' f' A → C = C' ∧ (∀ a ∈ C, y a = y' a) ∧ f = f'

/-- Lemma 11.6 (lem:mlink), with the remark that `(A, A)` is linked. -/
def S116 : Prop :=
  (∀ C y f A, Fct χ st m C y f A → Linked χ st m A A) ∧
  ∀ C y f A D y' f' A', Fct χ st m C y f A → Fct χ st m D y' f' A' →
    (Linked χ st m A A' ↔
      (∀ a ∈ C, ∀ b ∈ D, χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → bk χ a b = 0) ∧
      ∀ b ∈ D, y' b = F16.CoxeterSystem.geometricRepresentation cs (f (b.1 - Lp χ m + 1)) (lv χ b)) ∧
    (Linked χ st m A A' → ∀ a ∈ C, ∀ b ∈ D,
      (1 ≤ a.1 - b.1 → a.1 - b.1 ≤ Lp χ m - χ.order - 1 → bk χ b a = 0) ∧
      (0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → ip M (y a) (y' b) = ip M (lv χ a) (lv χ b)) ∧
      (1 ≤ a.1 - b.1 → a.1 - b.1 ≤ Lp χ m → ip M (y a) (y' b) = ip M (lv χ a) (lv χ b) - bk χ b a))

/-- Lemma 11.7 (lem:mGK), with the remarks on the matrices `(G_ab)` and `(K_ba)` that follow it in the print. -/
def S117 : Prop :=
  ∀ C y f A D y' f' A', Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' →
    (∃ G, IsG χ m C D G) ∧ (∃ K, IsK χ m C D K) ∧
    ∀ G K, IsG χ m C D G → IsK χ m C D K →
      (∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → G a b ≠ 0 ∨ K b a ≠ 0 → 0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ χ.order) ∧
      (∀ b ∈ D, y' b = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • y a) ∧
      (∀ a ∈ C, (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ Wn χ m D a.1, K b a • tb χ m C G b) ∧
      LinearIndependent ℝ (fun b : D => tb χ m C G b) ∧ Submodule.span ℝ (Set.range fun b : D => tb χ m C G b) = Finsupp.supported ℝ ℝ C ∧
      (∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → ∀ k : ℤ, G (shk χ st m k a) (shk χ st m k b) = G a b ∧ K (shk χ st m k b) (shk χ st m k a) = K b a) ∧
      ∀ x z, Enu χ st m C x → Enu χ st m D z →
        Gm χ st m G x z * Km χ st m K x z = 1 ∧ ∀ i j, Gm χ st m G x z i j ≠ 0 ∨ Km χ st m K x z j i ≠ 0 → 1 ≤ Eab χ st m (x i) (z j) ∧ Eab χ st m (x i) (z j) ≤ χ.order + 1

/-- Proposition 11.8 (prop:mchar). -/
def S118 : Prop :=
  (∀ (z : ℝ) (k : ℤ), z ≠ 0 → (Polynomial.Chebyshev.S ℝ (k - 1)).eval (z + z⁻¹) * (z - z⁻¹) = z ^ k - z ^ (-k)) ∧
  ∀ C y f A D y' f' A' G x z, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → IsG χ m C D G → Enu χ st m C x → Enu χ st m D z →
    (∀ s, ∀ u ∈ Finsupp.supported ℝ ℝ C, ∃! w, IsPr χ m C D G s u w) ∧ Module.Finite ℝ (CutQ χ st m C D G) ∧
    (∃! U, IsUpp χ st m C D G U) ∧ (∃! D', IsDnn χ st m C D G D') ∧
    ∀ U D', IsUpp χ st m C D G U → IsDnn χ st m C D G D' → ∀ q μ : ℝ,
      (Matrix.of fun i j => ((Polynomial.Chebyshev.S ℝ (Eab χ st m (x i) (z j) - 1)).eval μ + q * (Polynomial.Chebyshev.S ℝ (Eab χ st m (x i) (z j) - 1 - 1)).eval μ) * Gm χ st m G x z i j).det =
        (Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (CutQ χ st m C D G)) - U - D' - q • (U * D'))

/-- Theorem 11.16 (thm:msign). -/
def S1116 : Prop :=
  ∀ C y f A D y' f' A' G x z, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → IsG χ m C D G → Enu χ st m C x → Enu χ st m D z →
    (Matrix.of fun i j => Real.sin (((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) * Gm χ st m G x z i j).det ≠ 0 ∧
    SignType.sign (Matrix.of fun i j => Real.sin (((m : ℝ) * (((Eab χ st m (x i) (z j) : ℤ) : ℝ) - 1) + 1) * (Real.pi / ((m : ℝ) * χ.order + 2))) * Gm χ st m G x z i j).det =
      SignType.sign (Gm χ st m G x z).det

/-- Corollary 11.17 (cor:mdet). -/
def S1117 : Prop :=
  (∀ C y f A D y' f' A' x z, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → Enu χ st m C x → Enu χ st m D z →
    LinearIndependent ℝ (rf χ st m x z y y') ∧ Submodule.span ℝ (Set.range (rf χ st m x z y y')) = ⊤) ∧
  ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → ∀ e : Module.Basis (B ⊕ B) ℝ ((B →₀ ℝ) × (B →₀ ℝ)),
    ∃ σ : SignType, σ ≠ 0 ∧ ∀ D y' f' A' z G, Fct χ st m D y' f' A' → Linked χ st m A A' → Enu χ st m D z → IsG χ m C D G →
      SignType.sign (e.det (rf χ st m x z y y')) = σ * SignType.sign (Gm χ st m G x z).det

/-- Definition 11.18 (def:mfan): the cones `τ(A, A')` are simplicial of dimension `2n`, and `Fan_m` consists of these cones and of their faces. -/
def S1118 : Prop :=
  (∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, Linked χ st m A A' → IsSimp (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) (2 * Fintype.card B) ∧ (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) ∈ Fanm χ st m) ∧
  ∀ F, F ∈ Fanm χ st m ↔ ∃ A ∈ Fcs χ st m, ∃ A' ∈ Fcs χ st m, Linked χ st m A A' ∧ ∃ S ⊆ A, ∃ S' ⊆ A', F = (tau χ m S S' : Set ((B →₀ ℝ) × (B →₀ ℝ)))

/-- Lemma 11.19 (lem:mRS). -/
def S1119 : Prop :=
  (∀ x y, Rm χ st (cl χ st m x y) = cl χ st m (dn χ st x) (-y) ∧ S1 (cl χ st m x y) = cl χ st m (br x) y ∧ S2 χ st (cl χ st m x y) = cl χ st m (up χ st (br x)) (-y) ∧
    ∀ w, Wa cs w (cl χ st m x y) = cl χ st m x (F16.CoxeterSystem.geometricRepresentation cs w y)) ∧
  IsAut χ st m (Rm χ st) ∧ IsAut χ st m S1 ∧ IsAut χ st m (S2 χ st) ∧
  (∀ (w : W), ∀ v ∈ Vtx χ st m, Rm χ st (Wa cs w v) = Wa cs w (Rm χ st v) ∧ S1 (Wa cs w v) = Wa cs w (S1 v) ∧ S2 χ st (Wa cs w v) = Wa cs w (S2 χ st v)) ∧
  (∀ v ∈ Vtx χ st m, S1 (S1 v) = v ∧ Rm χ st (S2 χ st v) = S1 v ∧ Rm χ st (S1 (Rm χ st (S1 v))) = v ∧ (Rm χ st)^[m * χ.order + 2] v = v) ∧
  (∀ v ∈ Vtx χ st m, ze χ m (rv χ m false v) = rv χ m true v ∧ ze χ m (rv χ m true v) = rv χ m false (Rm χ st v) ∧
    cjL B (rv χ m false v) = rv χ m false (S1 v) ∧ cjL B (rv χ m true v) = rv χ m true (S2 χ st v)) ∧
  (∀ v v', LkV χ st m v v' → (∀ w : W, LkV χ st m (Wa cs w v) (Wa cs w v')) ∧ LkV χ st m (Rm χ st v') v ∧ LkV χ st m (S1 v) (S2 χ st v')) ∧
  (∀ w : W, Set.BijOn (fun T => FUSSRAY.wL cs w '' T) (Cns χ st m) (Cns χ st m)) ∧ Set.BijOn (fun T => ze χ m '' T) (Cns χ st m) (Cns χ st m) ∧
  Set.BijOn (fun T => cjL B '' T) (Cns χ st m) (Cns χ st m) ∧
  ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, Linked χ st m A A' →
    Rm χ st '' A' ∈ Fcs χ st m ∧ Linked χ st m (Rm χ st '' A') A ∧
    ze χ m '' (tau χ m A A' : Set ((B →₀ ℝ) × (B →₀ ℝ))) = (tau χ m (Rm χ st '' A') A : Set ((B →₀ ℝ) × (B →₀ ℝ)))

/-- Lemma 11.21 (lem:mrow). -/
def S1121 : Prop :=
  ∀ C y f A D y' f' A' K, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → IsK χ m C D K → ∀ b ∈ D,
    (∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → 0 ≤ K b a) ∨ ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → K b a ≤ 0

/-- Proposition 11.23 (prop:mreal). -/
def S1123 : Prop :=
  ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, Linked χ st m A A' → A.Finite ∧ A'.Finite ∧
    ∀ lam mu : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, (∀ v ∈ A, 0 ≤ lam v) → (∀ v ∈ A', 0 ≤ mu v) →
      ((∑ᶠ v ∈ A, lam v • rv χ m false v) + ∑ᶠ v ∈ A', mu v • rv χ m true v).2 = 0 →
        (∀ v ∈ A, 0 < lam v → (rv χ m false v).2 = 0) ∧ ∀ v ∈ A', 0 < mu v → (rv χ m true v).2 = 0

end Stmt

/-- The statements on the matrices: 11.3, 11.4, 11.6, 11.7, 11.8, 11.16, 11.17, 11.18, 11.19, 11.21 and 11.23 (11.5 is the definition `Linked`),
for each finite irreducible Coxeter system, each bicolouring of its diagram and each `m ≥ 2`. The map `st` is `i ↦ i*`, given by `F_h α_i = -α_{i*}`; it exists and is unique. -/
def UNIT_VIII11M : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      S113 cs χ st m ∧ S114 cs χ st m ∧ S116 cs χ st m ∧ S117 cs χ st m ∧ S118 cs χ st m ∧ S1116 cs χ st m ∧ S1117 cs χ st m ∧ S1118 cs χ st m ∧ S1119 cs χ st m ∧
      S1121 cs χ st m ∧ S1123 cs χ st m

section Fin3

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

include hM in
/-- the map `i ↦ i*` exists -/
theorem st_ex : ∃! st : B → B, ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i) := by
  refine ⟨HXR3EVENAux.pe QQ, fun i => ?_, fun st h => st_pe hM χ h⟩
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
  have hχ : Q.chi = P1MKB.swapC χ := rfl
  have h := FZ_h Q 0
  rw [zero_add, show FZ Q 0 = 1 by unfold FZ; simp, one_mul] at h
  have h2 := HXR3EVENAux.pe_spec Q i
  rw [HXR3EVENAux.eo_apply] at h2
  have h3 : ρ cs (Fw χ χ.order) (simpleRoot i) = HXRF.grp Q (Fw χ χ.order) (simpleRoot i) := rfl
  rw [h3, Fw_eq Q (χ := χ) hχ, ← FUSSRAY.hh_order Q (χ := χ) hχ, h]
  exact neg_eq_iff_eq_neg.1 h2

include hM hst hm in
theorem Cp_Cmp {s : ℤ} {Z : Finset (ℤ × B)} (h1 : ∀ z ∈ Z, IsPl χ z ∧ s ≤ z.1 ∧ z.1 ≤ s + LL - 1) (h2 : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → Cp χ st m x y) : Cmp χ m s Z :=
  (Cmp_def χ).2 ⟨h1, fun x hx y hy hne hle => (Cp_win hM χ hm hst (h1 x hx).1 (h1 y hy).1 (h1 x hx).2 (h1 y hy).2 hne hle).1 (h2 x hx y hy hne)⟩

include hM hst hm in
theorem lk_self (hA : Fct χ st m C y f A) : Linked χ st m A A := by
  have ho := ord_pos hM χ
  have hL := L_pos hM χ (m := m)
  refine lk_of hM χ hm hst hA hA (fun a ha b hb h0 h1 => ?_) fun b hb => hA.el _ b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)
  have hne : a ≠ b := fun e => by rw [e] at h0; omega
  have w1 : a.1 ≤ a.1 ∧ a.1 ≤ a.1 + LL - 1 := by omega
  have w2 : a.1 ≤ b.1 ∧ b.1 ≤ a.1 + LL - 1 := by omega
  exact (Cp_win hM χ hm hst (hA.clu.1.pl a ha) (hA.clu.1.pl b hb) w1 w2 hne w2.1).1 (hA.clu.1.cp a ha b hb fun h => hne (win_ne hM χ w1 w2 h))

theorem fct_mem (hM : IsIrreducible M) (hm : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hA : Fct χ st m C y f A) : A ∈ Fcs χ st m :=
  ⟨C, f 0, hA.clu, fct_fac hM χ hm hst hA 0⟩

include hM hst in
/-- the list of the generators does not depend on the lifts -/
theorem rf_lif (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (hx : Enu χ st m C x) (hz : Enu χ st m D z) :
    rf χ st m x z y y' = rf χ st m (fun i => lif χ st m 0 (x i)) (fun i => lif χ st m 0 (z i)) y y' := by
  funext i
  rcases i with i | i
  · unfold rf; rw [Sum.elim_inl, Sum.elim_inl]; unfold lif; rw [tw_all hM χ hst hA.clu.1 hA.tw (hx.1 i), cl_sh hM χ hst]
  · unfold rf; rw [Sum.elim_inr, Sum.elim_inr]; unfold lif; rw [tw_all hM χ hst hA'.clu.1 hA'.tw (hz.1 i), cl_sh hM χ hst]

theorem K_loc (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) (hK : IsK χ m C D K) (hx : Enu χ st m C x) (hz : Enu χ st m D z) :
    (∃! U, IsUpp χ st m C D G U) ∧ (∃! D', IsDnn χ st m C D G D') ∧
    ∀ U D', IsUpp χ st m C D G U → IsDnn χ st m C D G D' → ∀ q μ : ℝ,
      (Mq (Gm χ st m G x z) (fun i j => Eab χ st m (x i) (z j)) q μ).det =
        (Gm χ st m G x z).det * LinearMap.det ((μ + q) • (1 : Module.End ℝ (CutQ χ st m C D G)) - U - D' - q • (U * D')) := by
  obtain ⟨r1, -, U, D', r2, r3, r4⟩ := mchar χ hM hm2 hst hC hD h1 hG hK hx hz
  have hle : ∀ s, ∀ w : Cut χ m C D G s, (w : ℤ × B →₀ ℝ) ∈ Finsupp.supported ℝ ℝ C := fun s w => by
    have h : Asp C (Set.Iio s) ≤ Finsupp.supported ℝ ℝ C := Submodule.span_le.2 (by rintro _ ⟨a, ha, -, rfl⟩; exact Finsupp.single_mem_supported ℝ _ ha)
    exact h w.2.1
  have u1 : ∀ U', IsUpp χ st m C D G U' → U' = U := fun U' h => qo_ext fun s w => by
    obtain ⟨w', hw', -⟩ := r1 (s + 1) w (hle s w)
    exact (h s w ⟨w', hw'.1⟩ hw').trans (r2 s w ⟨w', hw'.1⟩ hw').symm
  have u2 : ∀ U', IsDnn χ st m C D G U' → U' = D' := fun U' h => qo_ext fun s w => by
    obtain ⟨w', hw', -⟩ := r1 (s - 1) w (hle s w)
    exact (h s w ⟨w', hw'.1⟩ hw').trans (r3 s w ⟨w', hw'.1⟩ hw').symm
  refine ⟨⟨U, r2, u1⟩, ⟨D', r3, u2⟩, fun U1 D1 h1 h2 => ?_⟩
  rw [u1 U1 h1, u2 D1 h2]; exact r4

include hM hm in
theorem plab_ex : ∃ p : V × ℕ → ℤ × B, ∀ a, a ∈ FUSS.labelsM cs m → PC QQ m (P1MK.code QQ m a) (p a) := by
  have h : ∀ a : V × ℕ, ∃ x : ℤ × B, a ∈ FUSS.labelsM cs m → PC QQ m (P1MK.code QQ m a) x := fun a => by
    by_cases h : a ∈ FUSS.labelsM cs m
    · exact (lab_ex hM χ hm h).imp fun x hx _ => hx
    · exact ⟨(0, Classical.choice hM.1), fun h' => absurd h' h⟩
  exact ⟨fun a => (h a).choose, fun a => (h a).choose_spec⟩

theorem p113 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S113 cs χ st m := by
  have hm : 1 ≤ m := by omega
  have hLL : (m : ℤ) * χ.order + 1 = LL - 1 := by unfold Lp; ring
  obtain ⟨p, hp⟩ := plab_ex hM χ hm
  have hp2 : ∀ a ∈ FUSS.labelsM cs m, PlOf χ m a (p a) ∧ (ρ cs (χ.prod false) (dv χ (p a)) = a.1 ∨ ρ cs (χ.prod false) (dv χ (p a)) = -a.1) := fun a ha =>
    lab_pc hM χ hm ((P1MK.mem_labels (F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) m hm).1 ha) (hp a ha)
  have hsurj : ∀ x, IsPl χ x → 0 ≤ x.1 → x.1 ≤ LL - 1 → ∃ a ∈ FUSS.labelsM cs m, p a = x := fun x hx h0 h1 => by
    obtain ⟨a, ha, -, h⟩ := pl_lab hM χ hm hx h0 h1
    exact ⟨a, ha, pl_uniq hM χ (hp2 a ha).1 h⟩
  refine ⟨⟨p, fun a ha => ⟨(hp2 a ha).1, fun x hx => pl_uniq hM χ hx (hp2 a ha).1, (hp2 a ha).2⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun Z hZ => cl_ext hM χ hm hst hZ,
    fun C hC => enu_ex hM χ hm hst hC, ?_, ?_⟩
  · intro a ha
    have := pl_win hM χ hm ha (hp2 a ha).1
    exact ⟨(hp2 a ha).1.1, this.1, by rw [hLL]; exact this.2⟩
  · intro a ha a' ha' e
    exact pl_inj hM χ hm ha ha' (hp2 a ha).1 (by rw [e]; exact (hp2 a' ha').1)
  · rintro x ⟨hx, h0, h1⟩
    obtain ⟨a, ha, h⟩ := hsurj x hx h0 (by rw [← hLL]; exact h1)
    exact ⟨a, ha, h⟩
  · intro x hx
    obtain ⟨k, hk0, hk1⟩ := win_ex hM χ (st := st) (m := m) 0 x
    obtain ⟨a, ha, h⟩ := hsurj _ (sh_pl' hM χ hst hx k) hk0 (by omega)
    refine ⟨a, ⟨ha, SL_symm hM χ hst ⟨k, h⟩⟩, ?_⟩
    rintro a' ⟨ha', h'⟩
    have w1 := pl_win hM χ hm ha (hp2 a ha).1
    have w2 := pl_win hM χ hm ha' (hp2 a' ha').1
    have e := win_ne hM χ (s := 0) (x := p a') (y := p a) ⟨w2.1, by omega⟩ ⟨w1.1, by omega⟩ (SL_trans hM χ hst h' ⟨k, h⟩)
    exact pl_inj hM χ hm ha' ha (hp2 a' ha').1 (by rw [e]; exact (hp2 a ha).1)
  · intro a ha a' ha' hne
    exact lab_cpt hM χ hm hst ha ha' hne (hp2 a ha).1 (hp2 a' ha').1
  · intro x y hx hy h0 h1 h2 h3
    have hZ : Cmp χ m 0 {x, y} := by
      rw [hLL] at h2
      refine (Cmp_def χ).2 ⟨?_, ?_⟩
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨hx, by omega, by omega⟩
        · rw [Finset.mem_singleton.1 hw]; exact ⟨hy, by omega, by omega⟩
      · intro u hu v hv hne hle
        have e2 : ∀ {a b : ℤ × B}, a.1 = b.1 → a ≠ b → bk χ a b = 0 := fun {a b} e h => by rw [e1 hM χ e.symm, if_neg h]
        rcases Finset.mem_insert.1 hu with rfl | hu' <;> rcases Finset.mem_insert.1 hv with rfl | hv'
        · exact absurd rfl hne
        · rw [Finset.mem_singleton.1 hv'] at hne hle ⊢; exact e2 (le_antisymm hle h1) hne
        · rw [Finset.mem_singleton.1 hu']; exact h3
        · exact absurd ((Finset.mem_singleton.1 hu').trans (Finset.mem_singleton.1 hv').symm) hne
    obtain ⟨C, hC, hC2⟩ := cl_ext hM χ hm hst (orb_PC hM χ hm hst hZ)
    exact ⟨C, hC2, hC ⟨x, by simp, SL_refl χ x⟩, hC ⟨y, by simp, SL_refl χ y⟩⟩
  · intro s Z h1 h2
    have hZ := Cp_Cmp hM χ hm hst h1 h2
    exact ⟨fun g a ha => ⟨coef_hi hM χ hZ g ha, fun h => by rw [lv_plus hM χ]; exact coef_lo hM χ hZ g ha h⟩, d_li hM χ hZ, l_li hM χ hZ⟩

include hM hm in
theorem vert_lab {v : FUSS.FussVtx B} (hv : v ∈ F16.verts (P1OF.cpfL cs χ m)) : (v.root, v.colour) ∈ FUSS.labelsM cs m := by
  obtain ⟨x, g, hx, h0, h1, rfl⟩ := (vert_VV hM χ hm v).1 hv
  obtain ⟨a, ha, hc, -⟩ := pl_lab hM χ hm hx h0 h1
  have hi := P1MK.cod_icode QQ m ((P1MK.mem_labels QQ m hm).1 ha)
  rw [PC_VV QQ (χ := χ) rfl hm hc g]
  unfold HXR3EVENAux.cv; dsimp only
  rw [show ((P1MK.icode QQ m (P1MK.code QQ m a)).1, (P1MK.icode QQ m (P1MK.code QQ m a)).2) = a from hi]; exact ha

theorem p114 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S114 cs χ st m := by
  have hm : 1 ≤ m := by omega
  refine ⟨fun x y => ?_, fun C hC s v => Cs_apply hM χ hC.1.pl s v, fun C hC g s => fac_step hM χ hm hst hC.1 g s, fun p hp => ⟨Th_bij hM χ hm hst hp, Th_fct hM χ hm hst hp, fun v hv => ?_⟩,
    fun x y => ⟨?_, ?_⟩, fun C hC g s => fac_mem hM χ hm hst hC g s, fun A hA => fcs_ex hM χ hm hst hA,
    fun C y f A hA => ⟨fct_mem χ hM hm hst hA, fct_step hM χ hm hst hA, fct_fac hM χ hm hst hA, fun C' y' f' h => fct_uniq hM χ hm hst hA h⟩⟩
  · have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  · have h1 := (Th_bij hM χ hm hst hp).1 (Finset.mem_coe.2 hv)
    refine ⟨?_, (ze_1 χ h1).symm⟩
    have h2 : (v.root, v.colour) ∈ FUSS.labelsM cs m := by
      exact vert_lab hM χ hm hv
    unfold Th; rw [rv_cl]; unfold rr; dsimp only
    rw [(hp _ h2).2.1]; simp
  · rw [rv_cl]; unfold rr; simp
  · rw [rv_cl]; unfold rr; simp

theorem p116 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S116 cs χ st m := by
  have hm : 1 ≤ m := by omega
  refine ⟨fun C y f A hA => lk_self hM χ hm hst hA, fun C y f A D y' f' A' hA hA' => ⟨⟨fun h => ⟨lk_ml1 hM χ hm hst hA hA' h, fun b hb => ml2 hM χ hm hst hA hA' h hb⟩,
    fun h => lk_of hM χ hm hst hA hA' h.1 h.2⟩, fun h a ha b hb => ⟨ml3 hM χ hm hst hA.clu.1 hA'.clu.1 (lk_ml1 hM χ hm hst hA hA' h) ha hb, ml4 hM χ hm hst hA hA' h ha hb, ml5 hM χ hm hst hA hA' h ha hb⟩⟩⟩

include hM hm hst in
theorem Km_rng (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hK : IsK χ m C D K) {i j : B} (hi : x i ∈ C) (hj : z j ∈ D) (h : Km χ st m K x z j i ≠ 0) :
    1 ≤ Eab χ st m (x i) (z j) ∧ Eab χ st m (x i) (z j) ≤ χ.order + 1 := by
  unfold Km at h; rw [Matrix.of_apply] at h
  have hb := lif_mem hM χ hD (x i).1 hj
  have hr := K_rng hM χ hD h1 hK hi hb h
  have ho := ord_pos hM χ
  have hL := L_pos hM χ (m := m)
  have hw := lif_win hM χ (st := st) (m := m) ((z j).1 - LL + 1) (x i)
  obtain ⟨k, hk⟩ : ∃ k, lif χ st m ((z j).1 - LL + 1) (x i) = shk χ st m k (x i) := ⟨_, rfl⟩
  have e1 : (shk χ st m k (x i)).1 = (x i).1 + k * LL := sh_fst' χ _ _
  have e2 : (shk χ st m k (lif χ st m (x i).1 (z j))).1 = (lif χ st m (x i).1 (z j)).1 + k * LL := sh_fst' χ _ _
  have hb2 := lif_win hM χ (st := st) (m := m) (x i).1 (z j)
  have e3 : z j = shk χ st m k (lif χ st m (x i).1 (z j)) := by
    refine win_ne hM χ (s := (lif χ st m ((z j).1 - LL + 1) (x i)).1) ⟨by omega, by omega⟩ ⟨?_, ?_⟩ (SL_trans hM χ hst ⟨_, rfl⟩ ⟨k, rfl⟩)
    · rw [hk, e1, e2]; omega
    · rw [hk, e1, e2]; omega
  unfold Eab
  have e4 := congrArg Prod.fst e3
  rw [e2] at e4; rw [hk, e1]
  constructor <;> linarith [hr.1, hr.2]

theorem p117 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S117 cs χ st m := by
  have hm : 1 ≤ m := by omega
  intro C y f A D y' f' A' hA hA' h
  have h1 := lk_ml1 hM χ hm hst hA hA' h
  refine ⟨G_ex hM χ hm hst hA.clu D, K_ex hM χ hm hst hA'.clu C, fun G K hG hK => ?_⟩
  obtain ⟨li, sp⟩ := tb_basis χ hM hm2 hA.clu.1 hA'.clu.1 h1 hG hK
  refine ⟨fun a ha b hb h0 h2 h3 => ?_, fun b hb => G_vec hM χ hm hst hA hA' h hG hb, fun a ha => K_inv χ hM hm2 hA.clu.1 hA'.clu.1 h1 hG hK ha, li, sp,
    fun a ha b hb h0 h2 k => ⟨G_sh hM χ hm hst hA.clu.1 hA'.clu.1 hG k hb ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩), K_sh hM χ hm hst hA.clu.1 hA'.clu.1 hK k ha ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)⟩,
    fun x z hx hz => ⟨GK_one χ hM hst hm2 hA.clu.1 hA'.clu.1 h1 hG hK hx hz, fun i j hne => ?_⟩⟩
  · rcases h3 with h3 | h3
    · exact G_rng hM χ hA.clu.1 h1 hA'.clu.1.pl hG hb ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩) h3
    · exact K_rng hM χ hA'.clu.1 h1 hK ha ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩) h3
  · rcases hne with hne | hne
    swap
    · exact Km_rng hM χ hm hst hA.clu.1 hA'.clu.1 h1 hK (hx.1 i) (hz.1 j) hne
    unfold Gm at hne; rw [Matrix.of_apply] at hne
    have := G_rng hM χ hA.clu.1 h1 hA'.clu.1.pl hG (hz.1 j) (lif_mem hM χ hA.clu.1 _ (hx.1 i)) hne
    unfold Eab; constructor <;> linarith [this.1, this.2]

theorem p118 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S118 cs χ st m := by
  have hm : 1 ≤ m := by omega
  refine ⟨fun z k hz => FANGAL.S_eval hz k, fun C y f A D y' f' A' G x z hA hA' h hG hx hz => ?_⟩
  have h1 := lk_ml1 hM χ hm hst hA hA' h
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  have r := mchar χ hM hm2 hst hA.clu.1 hA'.clu.1 h1 hG hK hx hz
  have r' := K_loc χ hM hm2 hst hA.clu.1 hA'.clu.1 h1 hG hK hx hz
  exact ⟨r.1, r.2.1, r'.1, r'.2.1, r'.2.2⟩

theorem p1117 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S1117 cs χ st m := by
  have hm : 1 ≤ m := by omega
  have hw : ∀ (x : B → ℤ × B) i, 0 ≤ (lif χ st m 0 (x i)).1 ∧ (lif χ st m 0 (x i)).1 ≤ 0 + LL - 1 := fun x i => lif_win hM χ 0 _
  have hll : ∀ a, lif χ st m 0 (lif χ st m 0 a) = lif χ st m 0 a := fun a => lif_eq hM χ hst (SL_refl χ _) (lif_win hM χ 0 _)
  refine ⟨fun C y f A D y' f' A' x z hA hA' h hx hz => ?_, fun C y f A x hA hx e => ?_⟩
  · rw [rf_lif hM χ hst hA hA' hx hz]
    exact rf_basis χ hM hm2 hst hA hA' h (enu_lif hM χ hst hA.clu.1 hx 0) (hw x) (enu_lif hM χ hst hA'.clu.1 hz 0)
  · obtain ⟨σ, h0, h1⟩ := det_sign χ hM hm2 hst hA (enu_lif hM χ hst hA.clu.1 hx 0) (hw x) e
    refine ⟨σ, h0, fun D y' f' A' z G hA' h hz hG => ?_⟩
    have h2 := h1 D y' f' A' _ G hA' h (enu_lif hM χ hst hA'.clu.1 hz 0) hG
    rw [rf_lif hM χ hst hA hA' hx hz, h2, Gm_norm hM χ hm hst hA.clu.1 hA'.clu.1 hG hx hz]

theorem p1118 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S1118 cs χ st m := by
  have hm : 1 ≤ m := by omega
  constructor
  · intro A hA A' hA' h
    obtain ⟨C, y, f, h1⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨D, y', f', h2⟩ := fcs_ex hM χ hm hst hA'
    exact ⟨tau_simp χ hM hm2 hst h1 h2 h, _, ⟨A, hA, A', hA', h, rfl⟩, (tau_faces χ hM hm2 hst h1 h2 h _).2 ⟨A, subset_rfl, A', subset_rfl, rfl⟩⟩
  · intro F
    constructor
    · rintro ⟨_, ⟨A, hA, A', hA', h, rfl⟩, hF⟩
      obtain ⟨C, y, f, h1⟩ := fcs_ex hM χ hm hst hA
      obtain ⟨D, y', f', h2⟩ := fcs_ex hM χ hm hst hA'
      exact ⟨A, hA, A', hA', h, (tau_faces χ hM hm2 hst h1 h2 h _).1 hF⟩
    · rintro ⟨A, hA, A', hA', h, hF⟩
      obtain ⟨C, y, f, h1⟩ := fcs_ex hM χ hm hst hA
      obtain ⟨D, y', f', h2⟩ := fcs_ex hM χ hm hst hA'
      exact ⟨_, ⟨A, hA, A', hA', h, rfl⟩, (tau_faces χ hM hm2 hst h1 h2 h _).2 hF⟩

theorem p1119 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S1119 cs χ st m := by
  have hm : 1 ≤ m := by omega
  refine ⟨fun x y => ⟨Rm_cl hM χ hst x y, S1_cl χ x y, S2_cl hM χ hst x y, fun w => Wa_cl χ w x y⟩, aut_R hM χ hm hst, aut_S1 hM χ hm hst, aut_S2 hM χ hm hst, ?_, ?_,
    fun v hv => ⟨ze_1 χ hv, ze_2 hM χ hst hv, cj_1 χ hv, cj_2 hM χ hst hv⟩, fun v v' h => ⟨fun w => lk_W hM χ hm hst w h, lk_R hM χ hm hst h, lk_S hM χ hm hst h⟩,
    perm_W hM χ hm hst, perm_ze hM χ hm hst, perm_cj hM χ hm hst, fun A hA A' hA' h => ⟨fcs_R hM χ hm hst hA', ?_, ze_tau hM χ hst hA hA'⟩⟩
  · rintro w _ ⟨x, g, hx, rfl⟩
    simp only [Rm_cl hM χ hst, S1_cl, S2_cl hM χ hst, Wa_cl, map_neg, and_self]
  · intro v hv
    refine ⟨S1_S1 χ hv, ?_, ?_, R_L hM χ hst hv⟩
    · rw [S2_eq]; exact R_Ri hM χ hst (vS1 hM χ hv)
    · rw [S1RS1 hM χ hst hv]; exact R_Ri hM χ hst hv
  · rintro _ ⟨v', hv', rfl⟩ v hv; exact lk_R hM χ hm hst (h v hv v' hv')

theorem p1123 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S1123 cs χ st m := by
  have hm : 1 ≤ m := by omega
  intro A hA A' hA' h
  obtain ⟨C, y, f, h1⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨D, y', f', h2⟩ := fcs_ex hM χ hm hst hA'
  have hfin : ∀ {C : Set (ℤ × B)} {y f A}, Fct χ st m C y f A → A.Finite := fun {C y f A} h => by
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h.clu
    rw [vert_rng hM χ hst h hx]; exact Set.finite_range _
  exact ⟨hfin h1, hfin h2, real_pts χ hM hm2 hst h1 h2 h⟩

end Fin3

/-- The final theorem. -/
theorem unitProof_VIII11M : UNIT_VIII11M := by
  intro B W _ _ _ _ M cs hM χ m hm2
  have hm : 1 ≤ m := by omega
  refine ⟨st_ex hM χ, fun st hst => ⟨p113 χ hM hm2 hst, p114 χ hM hm2 hst, p116 χ hM hm2 hst, p117 χ hM hm2 hst, p118 χ hM hm2 hst, ?_, p1117 χ hM hm2 hst, p1118 χ hM hm2 hst, p1119 χ hM hm2 hst,
    ?_, p1123 χ hM hm2 hst⟩⟩
  · intro C y f A D y' f' A' G x z hA hA' h hG hx hz
    exact sign_law χ hM hm2 hst hA hA' h hG hx hz
  · intro C y f A D y' f' A' K hA hA' h hK b hb
    rcases K_row χ hM hm2 hst hA hA' h hK hb with h1 | h1
    · left; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
    · right; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)

end VIII11M
