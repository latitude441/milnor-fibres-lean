/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.DvdDetOfComb
public import Library.MilnorTools.ExistsPreMem

@[expose] public section

/-!
# For even level the level set retracts onto its real points

HAND PROOF. Let `f` be a flat equivariant map whose Jacobian determinant is a constant times the product of the powers of the mirror forms, let `F` be the sum
of the squares of its coordinates, and let `M` be the level set of `F`. (1) `fix_only`: a point of a fixed space at which `dF` is `0` on the fixed space is the
origin. (2) `f` is proper with countable fibres (`val_proper`, `fib_countable`), and it is a covering over the points that are on no mirror (`val_cov`). (3)
`lift_exists`: for `x` in `M` the path `t ↦ Re f(x) + (1 - t) i Im f(x)` is lifted through `f` with start `x`. For `x` in a dense set the path stays off the
mirrors and the lift is that of the covering; the other points follow by properness and continuity. (4) `lift_uniq`: the lift is unique; so it commutes with the
group and with complex conjugation (`lift_equ`, `lift_real`). (5) Along the path the value of `F` is real and at least `1` (`nu_ge`). Division by a positive
root of it (`fac`) brings the point back to `M`, as `F` is homogeneous. This is the retraction: `retr_main` gives existence, `retr_uniq` uniqueness. (6) At `t =
1` the values of `f` are real, and points with real values do not move. (7) A fixed space is kept, because the retraction commutes with the group; so it
restricts to the fixed spaces, and it commutes with the normalizer (`norm_fix`). `unitProof_EVRETRACT` collects (1), (5), (6) and (7).

FIDELITY. Support file. It states no printed result of the paper.
-/

set_option autoImplicit false

set_option linter.style.haveILetI false

section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM

open scoped RealInnerProductSpace

namespace EVRETRACT

variable {n : ℕ}

/-- The fixed space `E` in `V_C = C^n` of a subgroup `G` of `W × μ_D`, `D = t + 1`: the pair `a = (g, ω)` acts by the matrix
`N3LAST.actM (NCL.matH W) a = ω g`. -/
noncomputable def fixMu {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {t : ℕ} (G : Subgroup (W × rootsOfUnity (t + 1) ℂ)) : Submodule ℂ (Fin n → ℂ) where
  carrier := {x | ∀ a ∈ G, N3LAST.actM (NCL.matH W) a *ᵥ x = x}
  add_mem' hx hy a ha := by rw [mulVec_add, hx a ha, hy a ha]
  zero_mem' _ _ := mulVec_zero _
  smul_mem' c x hx a ha := by rw [mulVec_smul, hx a ha]

/-- `Z`: the points `x` of the level `M_F = {F = 1}`, `F = ⟨f, f⟩`, with `f x` real. -/
def RealPts (f : Fin n → MvPolynomial (Fin n) ℂ) : Set (N3LAST.Lev (sqF f)) := {x | ∀ i, (eval x.1 (f i)).im = 0}

/-- The property (3.1) of a continuous map `H : [0,1] × M_F → M_F`: `H (0, x) = x`, and `f (H (t, x)) = r_t (f x)`, where `r_t (p + i q)`
is the positive multiple of `p + i (1 - t) q` (`p, q` real) with `⟨r_t, r_t⟩ = 1`; the last condition holds because `H (t, x)` is in `M_F`. -/
structure IsRetr (f : Fin n → MvPolynomial (Fin n) ℂ) (H : C(unitInterval × N3LAST.Lev (sqF f), N3LAST.Lev (sqF f))) : Prop where
  start : ∀ x, H (0, x) = x
  ray : ∀ (t : unitInterval) (x : N3LAST.Lev (sqF f)), ∃ ν : ℝ, 0 < ν ∧ ∀ i, eval (H (t, x)).1 (f i) =
    (ν : ℂ) * (((eval x.1 (f i)).re : ℂ) + (((1 - (t : ℝ)) * (eval x.1 (f i)).im : ℝ) : ℂ) * Complex.I)

/-- The map `H : [0,1] × X → X` restricts to a strong deformation retraction of the subspace `S` of `X` onto `A`. -/
structure DefRetr {X : Type} [TopologicalSpace X] (H : C(unitInterval × X, X)) (S A : Set X) : Prop where
  sub : A ⊆ S
  keep : ∀ t, ∀ x ∈ S, H (t, x) ∈ S
  start : ∀ x ∈ S, H (0, x) = x
  stop : ∀ x ∈ S, H (1, x) ∈ A
  fix : ∀ t, ∀ x ∈ A, H (t, x) = x

/-- `φ` maps the level `M_F` to itself, and `H (t, φ x) = φ (H (t, x))` for all `t` and `x`. -/
def Comm (f : Fin n → MvPolynomial (Fin n) ℂ) (H : C(unitInterval × N3LAST.Lev (sqF f), N3LAST.Lev (sqF f))) (φ : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∀ x : N3LAST.Lev (sqF f), ∃ h : φ x.1 ∈ N3LAST.Lev (sqF f), ∀ t, (H (t, ⟨φ x.1, h⟩)).1 = φ (H (t, x)).1

def OriginOnFixed : Prop :=
  ∀ (n : ℕ) (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W), IsFinIrrRefl W → IsCoxeterElt W c → ∀ (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ),
    Flat W (orderOf c) k f → DetF W k f → ∀ G : Subgroup (W × rootsOfUnity (2 * k * orderOf c + 1 + 1) ℂ),
      ∀ x ∈ fixMu G, (∀ y ∈ fixMu G, ∑ j, eval x (pderiv j (sqF f)) * y j = 0) → x = 0

/-- EVRETRACT. `W`, `h`, `k`, `D`, `f`, `F` as in `OriginOnFixed`, and `f` real on `V`. There is exactly one continuous `H : [0,1] × M_F → M_F` with (3.1).
It is a strong deformation retraction of `M_F` onto `Z`, and it commutes with each element of `W × μ_D` and with complex conjugation. -/
def LevelRetracts : Prop :=
  ∀ (n : ℕ) (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W), IsFinIrrRefl W → IsCoxeterElt W c → ∀ (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ),
    Flat W (orderOf c) k f → DetF W k f → RealOn f →
      (∃! H : C(unitInterval × N3LAST.Lev (sqF f), N3LAST.Lev (sqF f)), IsRetr f H) ∧
      ∀ H : C(unitInterval × N3LAST.Lev (sqF f), N3LAST.Lev (sqF f)), IsRetr f H → DefRetr H Set.univ (RealPts f) ∧
        (∀ a : W × rootsOfUnity (2 * k * orderOf c + 1 + 1) ℂ, Comm f H fun x => N3LAST.actM (NCL.matH W) a *ᵥ x) ∧ Comm f H star

/-- EVRETFIX (b). `W`, `h`, `k`, `D`, `f`, `F` as in `LevelRetracts`, `H` the retraction, `G` a subgroup of `W × μ_D` with the fixed space `E`. `H` restricts
to a strong deformation retraction of `E ∩ M_F` onto `E ∩ Z`; each element of the normaliser of `G` in `W × μ_D` maps `E` to `E` and commutes with `H`. -/
def FixedRetracts : Prop :=
  ∀ (n : ℕ) (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W), IsFinIrrRefl W → IsCoxeterElt W c → ∀ (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ),
    Flat W (orderOf c) k f → DetF W k f → RealOn f →
      ∀ H : C(unitInterval × N3LAST.Lev (sqF f), N3LAST.Lev (sqF f)), IsRetr f H → ∀ G : Subgroup (W × rootsOfUnity (2 * k * orderOf c + 1 + 1) ℂ),
        DefRetr H {x | x.1 ∈ fixMu G} {x | x.1 ∈ fixMu G ∧ x ∈ RealPts f} ∧
        ∀ a ∈ Subgroup.normalizer (G : Set (W × rootsOfUnity (2 * k * orderOf c + 1 + 1) ℂ)),
          (∀ x ∈ fixMu G, N3LAST.actM (NCL.matH W) a *ᵥ x ∈ fixMu G) ∧ Comm f H fun x => N3LAST.actM (NCL.matH W) a *ᵥ x

def UNIT_EVRETRACT : Prop := OriginOnFixed ∧ LevelRetracts ∧ FixedRetracts

end EVRETRACT

end

section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM

open N3LAST (Lev actM)

open scoped RealInnerProductSpace

attribute [local instance] FLATFORM.fin_refl

namespace EVRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

theorem star_self {v : Fin n → ℂ} (h : v ⬝ᵥ star v = 0) : v = 0 := by
  have h1 : ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) = 0 := by
    rw [← h, dotProduct, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.mul_conj (v i)).symm
  have h2 : ∑ i, Complex.normSq (v i) = 0 := by exact_mod_cast h1
  funext i
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).mp h2 i (Finset.mem_univ i))

theorem mulVec_inj [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {x v : Fin n → ℂ} (hv : v ∈ flatOf W x)
    (h0 : evJ f x *ᵥ v = 0) : v = 0 := by
  refine inj_on hf hd x hv (zero_mem _) ?_
  rw [map_zero]; exact h0

theorem deg_eq (k h : ℕ) : 2 * k * h + 1 + 1 = 2 * (k * h + 1) := by ring

theorem lvl_hom (hf : Flat W h k f) : (sqF f).IsHomogeneous (2 * (k * h + 1)) := deg_eq k h ▸ hom_sq hf

theorem cmat_orth (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) : (NCL.cmat g)ᵀ * NCL.cmat g = 1 := by
  have h1 : (NCL.mat g)ᵀ * NCL.mat g = 1 := by
    refine NCL.mext fun x => ?_
    rw [one_mulVec]
    refine dotProduct_eq _ _ fun y => ?_
    have h2 := g.inner_map_map x (WithLp.toLp 2 y)
    rw [NCL.inner_dot, NCL.inner_dot, ← NCL.mat_ofLp, ← NCL.mat_ofLp] at h2
    rw [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    exact h2
  rw [NCL.cmat, ← transpose_map, ← Matrix.map_mul, h1]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- the matrix of `(g, ω)` is `ω g` -/
theorem actM_eq {t : ℕ} (a : W × rootsOfUnity (t + 1) ℂ) : actM (NCL.matH W) a = ((a.2 : ℂˣ) : ℂ) • NCL.cmat a.1.1 := rfl

theorem root_pow (a : W × rootsOfUnity (2 * k * h + 1 + 1) ℂ) : (((a.2 : ℂˣ) : ℂ)) ^ (2 * (k * h + 1)) = 1 := by
  rw [← deg_eq]; exact (mem_rootsOfUnity' _ _).1 a.2.2

/-- `F` is invariant under `W × μ_D` -/
theorem lvl_act (hf : Flat W h k f) (a : W × rootsOfUnity (2 * k * h + 1 + 1) ℂ) (x : Fin n → ℂ) :
    eval (actM (NCL.matH W) a *ᵥ x) (sqF f) = eval x (sqF f) := by
  rw [actM_eq, smul_mulVec, NCL.Dat.hom_eval (lvl_hom hf), root_pow, one_mul]
  exact (inv_sq hf).eval_eq a.1 x

/-- EVRETFIX (a) for one flat map -/
theorem fix_only [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (G : Subgroup (W × rootsOfUnity (2 * k * h + 1 + 1) ℂ)) {x : Fin n → ℂ}
    (hx : x ∈ fixMu G) (h0 : ∀ y ∈ fixMu G, ∑ j, eval x (pderiv j (sqF f)) * y j = 0) : x = 0 := by
  set u : Fin n → ℂ := fun j => eval x (pderiv j (sqF f)) with hu
  have h1 : star u ∈ fixMu G := by
    intro a ha
    set A : Matrix (Fin n) (Fin n) ℂ := actM (NCL.matH W) a with hA
    have hAx : A *ᵥ x = x := hx a ha
    have h2 : NCL.sub A (sqF f) = sqF f := NCL.pext fun z => by rw [NCL.eval_sub, hA, lvl_act hf]
    have h3 : Aᵀ *ᵥ u = u := by
      have h4 := NCL.Dat.grad_sub A (sqF f) x
      rw [h2, hAx] at h4
      exact h4.symm
    have hn : ‖((a.2 : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (root_pow a) (by omega)
    have h5 : A * (Aᵀ.map star) = 1 := by
      have h6 : NCL.cmat a.1.1 * (NCL.cmat a.1.1)ᵀ = 1 := mul_eq_one_comm.mp (cmat_orth a.1.1)
      have h8 : Aᵀ.map star = star ((a.2 : ℂˣ) : ℂ) • (NCL.cmat a.1.1)ᵀ := by
        rw [hA, actM_eq]
        ext i j
        change star (((a.2 : ℂˣ) : ℂ) * NCL.cmat a.1.1 j i) = star ((a.2 : ℂˣ) : ℂ) * NCL.cmat a.1.1 j i
        rw [star_mul']; congr 1; exact Complex.conj_ofReal _
      rw [h8, hA, actM_eq, smul_mul_smul_comm, h6]
      have h9 : ((a.2 : ℂˣ) : ℂ) * star ((a.2 : ℂˣ) : ℂ) = 1 := by
        change ((a.2 : ℂˣ) : ℂ) * starRingEnd ℂ ((a.2 : ℂˣ) : ℂ) = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
      rw [h9, one_smul]
    have h10 : (Aᵀ.map star) *ᵥ star u = star u := by
      conv_rhs => rw [← h3]
      funext i
      simp only [mulVec, dotProduct, Pi.star_apply, Matrix.map_apply, star_sum, star_mul']
    conv_lhs => rw [← h10]
    rw [mulVec_mulVec, h5, one_mulVec]
  have h12 : u = 0 := star_self (h0 (star u) h1)
  exact crit_of hf hd x fun j => congrFun h12 j

end EVRETRACT

end

section

open Topology Filter Set MvPolynomial

namespace EVRETRACT

/-- (T1) Let `p` be a closed map, `y` a point with a compact countable fibre, `S` a map with `p ∘ S → y` along `l`, and let `l` have small
sets with a preconnected image under `S`. Then `S` has a limit along `l`, a point of the fibre. -/
theorem lift_lim {T E X : Type} [TopologicalSpace E] [T35Space E] [TopologicalSpace X] {p : E → X} (hp : IsClosedMap p) {y : X}
    (hK : IsCompact (p ⁻¹' {y})) (hc : (p ⁻¹' {y}).Countable) {l : Filter T} [l.NeBot] {S : T → E} (hS : Tendsto (fun t => p (S t)) l (𝓝 y))
    (hb : ∀ N ∈ l, ∃ B ∈ l, B ⊆ N ∧ IsPreconnected (S '' B)) : ∃ z, p z = y ∧ Tendsto S l (𝓝 z) := by
  have tube : ∀ V : Set E, IsOpen V → p ⁻¹' {y} ⊆ V → ∀ᶠ t in l, S t ∈ V := by
    intro V hV h
    have h1 : (p '' Vᶜ)ᶜ ∈ 𝓝 y := (hp _ hV.isClosed_compl).isOpen_compl.mem_nhds (by
      rintro ⟨x, hx, hxy⟩; exact hx (h hxy))
    filter_upwards [hS h1] with t ht
    by_contra hc'
    exact ht ⟨S t, hc', rfl⟩
  have hcl : ∃ z ∈ p ⁻¹' {y}, ¬ Disjoint (𝓝 z) (map S l) := by
    by_contra hno
    push Not at hno
    have h1 := (hK.disjoint_nhdsSet_left).mpr hno
    have h2 : map S l ≤ 𝓝ˢ (p ⁻¹' {y}) := by
      intro N hN
      obtain ⟨V, hV, hKV, hVN⟩ := mem_nhdsSet_iff_exists.mp hN
      exact mem_map.mpr ((tube V hV hKV).mono fun t ht => hVN ht)
    have h3 : Disjoint (map S l) (map S l) := h1.mono_left h2
    exact (map_neBot (f := l) (m := S)).ne (disjoint_self.mp h3)
  obtain ⟨z, hz, hzd⟩ := hcl
  refine ⟨z, hz, fun N hN => ?_⟩
  obtain ⟨V, hVN, hVo, hzV⟩ := mem_nhds_iff.mp hN
  have := hc.zeroDimensionalSpace
  obtain ⟨C, hC, hzC, hCV⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    ((hVo.preimage (continuous_subtype_val (p := fun x => x ∈ p ⁻¹' {y}))).mem_nhds (x := (⟨z, hz⟩ : p ⁻¹' {y})) hzV)
  have : CompactSpace (p ⁻¹' {y}) := isCompact_iff_compactSpace.mp hK
  have hC' : IsClopen C := hC
  have k1 : IsCompact (Subtype.val '' C) := hC'.isClosed.isCompact.image continuous_subtype_val
  have k2 : IsCompact (Subtype.val '' Cᶜ) := hC'.compl.isClosed.isCompact.image continuous_subtype_val
  have kd : Disjoint (Subtype.val '' C) (Subtype.val '' Cᶜ) := (disjoint_image_iff Subtype.val_injective).mpr disjoint_compl_right
  obtain ⟨U1, U2, o1, o2, s1, s2, d12⟩ := SeparatedNhds.of_isCompact_isCompact k1 k2 kd
  have hcov : p ⁻¹' {y} ⊆ (U1 ∩ V) ∪ U2 := by
    intro x hx
    by_cases h : (⟨x, hx⟩ : p ⁻¹' {y}) ∈ C
    · exact Or.inl ⟨s1 ⟨_, h, rfl⟩, hCV h⟩
    · exact Or.inr (s2 ⟨_, h, rfl⟩)
  obtain ⟨B, hB, hBN, hBc⟩ := hb _ (tube _ ((o1.inter hVo).union o2) hcov)
  have hm : ((S '' B) ∩ (U1 ∩ V)).Nonempty := by
    by_contra hne
    apply hzd
    rw [Filter.disjoint_iff]
    refine ⟨U1 ∩ V, (o1.inter hVo).mem_nhds ⟨s1 ⟨_, hzC, rfl⟩, hzV⟩, S '' B, image_mem_map hB, ?_⟩
    rw [Set.disjoint_iff_inter_eq_empty, inter_comm]
    exact not_nonempty_iff_eq_empty.mp hne
  have hsub := hBc.subset_left_of_subset_union (o1.inter hVo) o2 (d12.mono_left inter_subset_left)
    (by rintro _ ⟨t, ht, rfl⟩; exact hBN ht) hm
  exact mem_map.mpr (mem_of_superset hB fun t ht => hVN (hsub ⟨t, ht, rfl⟩).2)

variable {n : ℕ}

theorem eval_line (q : MvPolynomial (Fin n) ℂ) (u w : Fin n → ℂ) (z : ℂ) :
    (aeval (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (w i)) q : Polynomial ℂ).eval z = eval (u + z • w) q := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eval_C, Polynomial.algebraMap_apply, Polynomial.eval_C]; rfl
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]

/-- (T2) a ball of `C^n` minus the zero set of a polynomial is preconnected -/
theorem ball_diff (q : MvPolynomial (Fin n) ℂ) (x0 : Fin n → ℂ) (r : ℝ) : IsPreconnected (Metric.ball x0 r ∩ {x | eval x q ≠ 0}) := by
  refine isPreconnected_of_forall_pair ?_
  rintro u ⟨hu, hqu⟩ v ⟨hv, hqv⟩
  have hqu' : eval u q ≠ 0 := hqu
  have hqv' : eval v q ≠ 0 := hqv
  set Q : Polynomial ℂ := aeval (fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C ((v - u) i)) q with hQ
  have hQe : ∀ z : ℂ, Q.eval z = eval (u + z • (v - u)) q := fun z => eval_line q u (v - u) z
  have hQ0 : Q ≠ 0 := by
    intro h; apply hqu'; have h1 := hQe 0; rw [h, Polynomial.eval_zero, zero_smul, add_zero] at h1; exact h1.symm
  let c : ℝ → (Fin n → ℂ) := fun τ => u + ((1 / 2 : ℂ) + τ * Complex.I) • (v - u)
  have hc : Continuous c := by
    change Continuous fun τ : ℝ => u + ((1 / 2 : ℂ) + τ * Complex.I) • (v - u)
    fun_prop
  have hc0 : c 0 ∈ Metric.ball x0 r := by
    have h1 : c 0 = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
      funext i
      simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_zero]
      push_cast; ring
    rw [h1]; exact convex_ball x0 r hu hv (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hc0))
  let bad : Set ℝ := (fun z : ℂ => z.im / (2 * z.re)) '' {z | Q.IsRoot z} ∪ (fun z : ℂ => z.im / (2 * (1 - z.re))) '' {z | Q.IsRoot z}
  have hbad : bad.Finite := ((Polynomial.finite_setOf_isRoot hQ0).image _).union ((Polynomial.finite_setOf_isRoot hQ0).image _)
  obtain ⟨τ, hτ, hτb⟩ := ((Set.Ioo_infinite hε).diff hbad).nonempty
  have hτc : c τ ∈ Metric.ball x0 r := hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2)
  have s1 : segment ℝ u (c τ) ⊆ Metric.ball x0 r ∩ {x | eval x q ≠ 0} := by
    intro x hx
    refine ⟨(convex_ball x0 r).segment_subset hu hτc hx, fun h0 => ?_⟩
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have h1 : u + s • (c τ - u) = u + ((s : ℂ) * ((1 / 2 : ℂ) + τ * Complex.I)) • (v - u) := by
      funext i
      simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      ring
    have h0' : eval (u + s • (c τ - u)) q = 0 := h0
    have h2 : Q.IsRoot ((s : ℂ) * ((1 / 2 : ℂ) + τ * Complex.I)) := by
      rw [Polynomial.IsRoot, hQe, ← h1]; exact h0'
    have hs0 : s ≠ 0 := by
      rintro rfl; apply hqu'; rw [zero_smul, add_zero] at h0'; exact h0'
    apply hτb
    left
    refine ⟨_, h2, ?_⟩
    have e1 : ((s : ℂ) * ((1 / 2 : ℂ) + τ * Complex.I)).re = s / 2 := by simp; ring
    have e2 : ((s : ℂ) * ((1 / 2 : ℂ) + τ * Complex.I)).im = s * τ := by simp
    change _ / (2 * _) = τ
    rw [e1, e2]; field_simp
  have s2 : segment ℝ v (c τ) ⊆ Metric.ball x0 r ∩ {x | eval x q ≠ 0} := by
    intro x hx
    refine ⟨(convex_ball x0 r).segment_subset hv hτc hx, fun h0 => ?_⟩
    rw [segment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    have h1 : v + s • (c τ - v) = u + (1 - (s : ℂ) * ((1 / 2 : ℂ) - τ * Complex.I)) • (v - u) := by
      funext i
      simp only [c, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      ring
    have h0' : eval (v + s • (c τ - v)) q = 0 := h0
    have h2 : Q.IsRoot (1 - (s : ℂ) * ((1 / 2 : ℂ) - τ * Complex.I)) := by
      rw [Polynomial.IsRoot, hQe, ← h1]; exact h0'
    have hs0 : s ≠ 0 := by
      rintro rfl; apply hqv'; rw [zero_smul, add_zero] at h0'; exact h0'
    apply hτb
    right
    refine ⟨_, h2, ?_⟩
    have e1 : (1 - (s : ℂ) * ((1 / 2 : ℂ) - τ * Complex.I)).re = 1 - s / 2 := by simp; ring
    have e2 : (1 - (s : ℂ) * ((1 / 2 : ℂ) - τ * Complex.I)).im = s * τ := by simp
    change _ / (2 * (1 - _)) = τ
    rw [e1, e2, show (1 : ℝ) - (1 - s / 2) = s / 2 by ring]; field_simp
  refine ⟨segment ℝ u (c τ) ∪ segment ℝ v (c τ), union_subset s1 s2, Or.inl (left_mem_segment ℝ _ _), Or.inr (left_mem_segment ℝ _ _), ?_⟩
  exact IsPreconnected.union (c τ) (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected
    (convex_segment _ _).isPreconnected

/-- (T3) the complement of the zero set of a polynomial that is not 0 is dense -/
theorem dense_ne {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) : Dense {x : Fin n → ℂ | eval x q ≠ 0} := by
  intro x0
  by_contra h
  rw [mem_closure_iff_frequently, not_frequently] at h
  apply hq
  have h1 : (fun x => eval x q) =ᶠ[𝓝 x0] fun _ => (0 : ℂ) := h.mono fun x hx => not_not.mp hx
  have h2 := AnalyticOnNhd.eq_of_eventuallyEq (AnalyticOnNhd.eval_mvPolynomial (𝕜 := ℂ) q) analyticOnNhd_const h1
  exact MvPolynomial.funext fun x => by rw [map_zero]; exact congrFun h2 x

end EVRETRACT

end

section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM Topology Filter Set

open N3LAST (Lev)

open scoped RealInnerProductSpace

attribute [local instance] FLATFORM.fin_refl

namespace EVRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

/-- the polynomial map `V_C → V_C` of `f` -/
noncomputable def val (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : Fin n → ℂ := fun i => eval x (f i)

theorem val_cont (f : Fin n → MvPolynomial (Fin n) ℂ) : Continuous (val f) := continuous_pi fun i => MvPolynomial.continuous_eval _

theorem val_deriv (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    HasStrictFDerivAt (val f) (LinearMap.toContinuousLinearMap (evJ f x).mulVecLin) x := by
  rw [hasStrictFDerivAt_pi']
  intro j
  refine (NCL.hasStrictFDerivAt_eval (f j) x).congr_fderiv ?_
  ext v
  simp [mulVec, dotProduct, evJ, Jac, NCL.Dat.grad]

theorem val_smul (hf : Flat W h k f) (c : ℂ) (x : Fin n → ℂ) : val f (c • x) = c ^ (k * h + 1) • val f x := by
  funext i; exact NCL.Dat.hom_eval (hf.hom i) c x

theorem val_equ (hf : Flat W h k f) {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (x : Fin n → ℂ) :
    val f (NCL.cmat g *ᵥ x) = NCL.cmat g *ᵥ val f x := hf.equ g hg x

theorem val_bound [Finite W] (hf : Flat W h k f) (hd : DetF W k f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin n → ℂ, 1 ≤ ‖x‖ → δ * ‖x‖ ≤ ‖val f x‖ := by
  have hs : ∀ x : Fin n → ℂ, 1 ≤ ‖x‖ → ((‖x‖ : ℂ)⁻¹) • x ∈ Metric.sphere (0 : Fin n → ℂ) 1 := fun x hx => by
    have hx0 : ‖x‖ ≠ 0 := by linarith
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hx0]
  by_cases hne : (Metric.sphere (0 : Fin n → ℂ) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_isMinOn hne (val_cont f).norm.continuousOn
    have hu0 : 0 < ‖val f u‖ := by
      rw [norm_pos_iff]; intro h0
      have h1 : u = 0 := zero_of hf hd u fun i => congrFun h0 i
      rw [h1] at hu; simp at hu
    refine ⟨‖val f u‖, hu0, fun x hx => ?_⟩
    have hx0 : 0 < ‖x‖ := by linarith
    have h1 : ‖val f u‖ ≤ ‖val f (((‖x‖ : ℂ)⁻¹) • x)‖ := hmin (hs x hx)
    rw [val_smul hf, norm_smul, norm_pow, norm_inv, Complex.norm_real, norm_norm] at h1
    have h2 : (‖x‖⁻¹) ^ (k * h) ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx)
    calc ‖val f u‖ * ‖x‖ ≤ ((‖x‖⁻¹) ^ (k * h + 1) * ‖val f x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h1 hx0.le
      _ = (‖x‖⁻¹) ^ (k * h) * ‖val f x‖ := by rw [pow_succ]; field_simp
      _ ≤ 1 * ‖val f x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ = ‖val f x‖ := one_mul _
  · exact ⟨1, one_pos, fun x hx => (hne ⟨_, hs x hx⟩).elim⟩

theorem val_proper [Finite W] (hf : Flat W h k f) (hd : DetF W k f) : IsProperMap (val f) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨val_cont f, ?_⟩
  obtain ⟨δ, hδ, hb⟩ := val_bound hf hd
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine Filter.tendsto_atTop_mono' _ ?_ (Filter.Tendsto.const_mul_atTop hδ tendsto_norm_cobounded_atTop)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx using hb x hx

theorem fib_compact [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (y : Fin n → ℂ) : IsCompact (val f ⁻¹' {y}) :=
  (val_proper hf hd).isCompact_preimage isCompact_singleton

/-- near `x` no other point of the smallest flat of `x` has the same value -/
theorem val_isol [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (x : Fin n → ℂ) :
    ∀ᶠ z in 𝓝[≠] x, val f z = val f x → ¬ z ∈ flatOf W x := by
  classical
  letI := Fintype.ofFinite (Refl W)
  have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
  choose β hβ using hex
  let L : Matrix (Refl W) (Fin n) ℂ := Matrix.of fun s j => if NCL.cr (β s).ofLp ⬝ᵥ x = 0 then NCL.cr (β s).ofLp j else 0
  have hL : ∀ v s, (L *ᵥ v) s = if NCL.cr (β s).ofLp ⬝ᵥ x = 0 then NCL.cr (β s).ofLp ⬝ᵥ v else 0 := by
    intro v s
    by_cases h0 : NCL.cr (β s).ofLp ⬝ᵥ x = 0
    · have h1 : L s = NCL.cr (β s).ofLp := funext fun j => if_pos h0
      rw [if_pos h0]; change L s ⬝ᵥ v = _; rw [h1]
    · have h1 : L s = 0 := funext fun j => if_neg h0
      rw [if_neg h0]; change L s ⬝ᵥ v = _; rw [h1, zero_dotProduct]
  have hL0 : ∀ v, v ∈ flatOf W x ↔ L *ᵥ v = 0 := by
    intro v
    constructor
    · intro hv; funext s; rw [hL]; split_ifs with h0
      · exact hv _ _ s.2.1 (hβ s) h0
      · rfl
    · intro hv b g hg hb h0
      have h1 : NCL.cr (β ⟨g, hg, b, hb⟩).ofLp ⬝ᵥ x = 0 := (fix_iff (hβ ⟨g, hg, b, hb⟩) x).mp ((fix_iff hb x).mpr h0)
      have h2 := congrFun hv ⟨g, hg, b, hb⟩
      rw [hL, if_pos h1] at h2
      exact (fix_iff hb v).mp ((fix_iff (hβ ⟨g, hg, b, hb⟩) v).mpr h2)
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) × (Refl W → ℂ) := fun z => (val f z, L *ᵥ z)
  let Φ' : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) × (Refl W → ℂ) :=
    (LinearMap.toContinuousLinearMap (evJ f x).mulVecLin).prod (LinearMap.toContinuousLinearMap L.mulVecLin)
  have hΦ : HasFDerivAt Φ Φ' x :=
    (val_deriv f x).hasFDerivAt.prodMk (LinearMap.toContinuousLinearMap L.mulVecLin).hasFDerivAt
  have hker : LinearMap.ker (Φ' : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) × (Refl W → ℂ)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h1 : evJ f x *ᵥ v = 0 := congrArg Prod.fst hv
    have h2 : L *ᵥ v = 0 := congrArg Prod.snd hv
    exact mulVec_inj hf hd ((hL0 v).mpr h2) h1
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith (Φ' : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) × (Refl W → ℂ)) hker
  filter_upwards [hΦ.eventually_ne (c := Φ x) ⟨K, hK⟩] with z hz h1 h2
  exact hz (Prod.ext h1 (((hL0 z).mp h2).trans ((hL0 x).mp fun b g _ _ h0 => h0).symm))

theorem fib_countable [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (y : Fin n → ℂ) : (val f ⁻¹' {y}).Countable := by
  classical
  let T : (Fin n → ℂ) → Set (Refl W) := fun x => {s | NCL.cmat s.1 *ᵥ x = x}
  have hT : ∀ x v, T x = T v → v ∈ flatOf W x := fun x v hs b g hg hb h0 => by
    have h1 : (⟨g, hg, b, hb⟩ : Refl W) ∈ T x := (fix_iff hb x).mpr h0
    rw [hs] at h1
    exact (fix_iff hb v).mp h1
  have hsub : val f ⁻¹' {y} = ⋃ t : Set (Refl W), {x | val f x = y ∧ T x = t} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_setOf_eq]
    exact ⟨fun h1 => ⟨_, h1, rfl⟩, fun ⟨_, h1, _⟩ => h1⟩
  rw [hsub]
  refine Set.countable_iUnion fun t => ?_
  have hdisc : DiscreteTopology {x | val f x = y ∧ T x = t} := by
    rw [discreteTopology_subtype_iff]
    rintro x ⟨hx, hxt⟩
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [val_isol hf hd x] with z hz hzS
    exact hz (hzS.1.trans hx.symm) (hT x z (hxt.trans hzS.2.symm))
  exact countable_of_Lindelof_of_discrete

/-- the points on no mirror -/
def Reg (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) : Set (Fin n → ℂ) := {y | ∀ s : Refl W, NCL.cmat s.1 *ᵥ y ≠ y}

theorem reg_val (hf : Flat W h k f) {x : Fin n → ℂ} (hx : val f x ∈ Reg W) : x ∈ Reg W := fun s h0 => hx s (by
  rw [← val_equ hf s.2.1, h0])

theorem det_ne_reg [Finite W] (hd : DetF W k f) {x : Fin n → ℂ} (hx : x ∈ Reg W) : (evJ f x).det ≠ 0 := by
  classical
  letI := Fintype.ofFinite (Refl W)
  have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
  choose β hβ using hex
  obtain ⟨c, hc, hdet⟩ := hd β hβ
  rw [det_evJ, hdet, map_mul, eval_C, map_prod]
  refine mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun s _ => ?_)
  rw [map_pow, eval_lf]
  exact pow_ne_zero _ fun h0 => hx s ((fix_iff (hβ s) x).mpr h0)

theorem fib_finite [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {y : Fin n → ℂ} (hy : y ∈ Reg W) : (val f ⁻¹' {y}).Finite := by
  by_contra hinf
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (fib_compact hf hd y) subset_rfl
  have hx' : val f x = y := hx
  have h1 : 𝓝[≠] x ⊓ 𝓟 (val f ⁻¹' {y}) = ⊥ := by
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [val_isol hf hd x] with z hz hzS
    have hzS' : val f z = y := hzS
    exact hz (hzS'.trans hx'.symm) fun b g hg hb h0 => (reg_val hf (hx'.symm ▸ hy) ⟨g, hg, b, hb⟩ ((fix_iff hb x).mpr h0)).elim
  exact hacc.ne h1

theorem val_cov [Finite W] (hf : Flat W h k f) (hd : DetF W k f) : IsCoveringMapOn (val f) (Reg W) := by
  refine (val_proper hf hd).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun y hy => fib_finite hf hd hy) fun x hx => ?_
  have hx' : (LinearMap.toContinuousLinearMap (evJ f x).mulVecLin).det ≠ 0 := by
    have h1 := det_ne_reg hd (reg_val hf hx)
    simpa [ContinuousLinearMap.det, LinearMap.det_toLin', ← Matrix.toLin'_apply'] using h1
  have hs : HasStrictFDerivAt (val f)
      (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (LinearMap.toContinuousLinearMap (evJ f x).mulVecLin) hx' :
        (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) x := (val_deriv f x).congr_fderiv (by ext; rfl)
  exact ⟨hs.toOpenPartialHomeomorph (val f), hs.mem_toOpenPartialHomeomorph_source, rfl⟩

theorem reg_poly [Finite W] (hf : Flat W h k f) (hd : DetF W k f) :
    ∃ q : MvPolynomial (Fin n) ℂ, q ≠ 0 ∧ ∀ x, val f x ∈ Reg W ↔ eval x q ≠ 0 := by
  classical
  letI := Fintype.ofFinite (Refl W)
  have hex : ∀ s : Refl W, ∃ b, IsReflIn b s.1 := fun s => s.2.2
  choose β hβ using hex
  refine ⟨∏ s, pair (β s) f, Finset.prod_ne_zero_iff.mpr fun s _ h0 => ?_, fun x => ?_⟩
  · obtain ⟨c, hc, hdet⟩ := hd β hβ
    have hJ : (Jac f).det ≠ 0 := by
      rw [hdet]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (lf_irr (hβ s).1).ne_zero)
      rw [Ne, MvPolynomial.C_eq_zero]; exact hc
    apply hJ
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    refine ⟨fun i => C (((β s).ofLp i : ℝ) : ℂ), ?_, ?_⟩
    · obtain ⟨i0, hi0⟩ := exists_ne (hβ s).1
      intro h1
      have h2 := congrFun h1 i0
      rw [Pi.zero_apply, MvPolynomial.C_eq_zero] at h2
      exact hi0 (by exact_mod_cast h2)
    · funext j
      rw [vecMul, dotProduct, pair_jac, h0, map_zero]; rfl
  · rw [map_prod, Finset.prod_ne_zero_iff]
    constructor
    · intro hx s _ h0
      rw [eval_pair] at h0
      exact hx s ((fix_iff (hβ s) _).mpr h0)
    · intro hx s h0
      refine hx s (Finset.mem_univ s) ?_
      rw [eval_pair]
      exact (fix_iff (hβ s) _).mp h0

end EVRETRACT

end

section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM Topology Filter Set

open N3LAST (Lev)

open scoped RealInnerProductSpace

attribute [local instance] FLATFORM.fin_refl

namespace EVRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

/-- `a + i b ↦ a + i (1 - t) b` -/
noncomputable def sh (t : ℝ) (y : Fin n → ℂ) : Fin n → ℂ := fun i => ((y i).re : ℂ) + (((1 - t) * (y i).im : ℝ) : ℂ) * Complex.I

theorem sh_cont : Continuous fun p : ℝ × (Fin n → ℂ) => sh p.1 p.2 := by
  unfold sh; fun_prop

theorem sh_re (t : ℝ) (y : Fin n → ℂ) (i : Fin n) : (sh t y i).re = (y i).re := by simp [sh]

theorem sh_im (t : ℝ) (y : Fin n → ℂ) (i : Fin n) : (sh t y i).im = (1 - t) * (y i).im := by simp [sh]

theorem sh_zero (y : Fin n → ℂ) : sh 0 y = y := by
  funext i; apply Complex.ext
  · rw [sh_re]
  · rw [sh_im]; ring

theorem sh_real {y : Fin n → ℂ} (h0 : ∀ i, (y i).im = 0) (t : ℝ) : sh t y = y := by
  funext i; apply Complex.ext
  · rw [sh_re]
  · rw [sh_im, h0 i, mul_zero]

theorem sh_inj {t : ℝ} (ht : t ≠ 1) {y z : Fin n → ℂ} (h0 : sh t y = sh t z) : y = z := by
  funext i
  have h1 := congrFun h0 i
  apply Complex.ext
  · rw [← sh_re t y i, h1, sh_re]
  · have h2 := congrArg Complex.im h1
    rw [sh_im, sh_im] at h2
    exact mul_left_cancel₀ (sub_ne_zero.mpr ht.symm) h2

theorem cmat_re (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (y : Fin n → ℂ) (i : Fin n) :
    ((NCL.cmat g *ᵥ y) i).re = ∑ j, NCL.mat g i j * (y j).re := by
  rw [mulVec, dotProduct, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

theorem cmat_im (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (y : Fin n → ℂ) (i : Fin n) :
    ((NCL.cmat g *ᵥ y) i).im = ∑ j, NCL.mat g i j * (y j).im := by
  rw [mulVec, dotProduct, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

theorem sh_cmat (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (t : ℝ) (y : Fin n → ℂ) : sh t (NCL.cmat g *ᵥ y) = NCL.cmat g *ᵥ sh t y := by
  funext i; apply Complex.ext
  · rw [sh_re, cmat_re, cmat_re]; exact Finset.sum_congr rfl fun j _ => by rw [sh_re]
  · rw [sh_im, cmat_im, cmat_im, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [sh_im]; ring

theorem sh_reg {t : ℝ} (ht : t ≠ 1) {y : Fin n → ℂ} (hy : y ∈ Reg W) : sh t y ∈ Reg W := fun s h0 =>
  hy s (sh_inj ht (by rw [sh_cmat, h0]))

theorem mul_ne_one' (u : unitInterval) {t : unitInterval} (ht : t ≠ 1) : ((u : ℝ) * (t : ℝ)) ≠ 1 := by
  have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h0 => ht (Subtype.ext h0)
  have h2 := u.2.1
  have h3 := u.2.2
  have h4 := t.2.1
  nlinarith

theorem I_ball (t0 : unitInterval) (r : ℝ) : IsPreconnected (Metric.ball t0 r ∩ {t | t ≠ 1}) := by
  have e : Metric.ball t0 r ∩ {t | t ≠ 1} = (Set.projIcc (0 : ℝ) 1 zero_le_one) '' (Ioo ((t0 : ℝ) - r) (t0 + r) ∩ Ico 0 1) := by
    ext t; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨t, ⟨?_, t.2.1, lt_of_le_of_ne t.2.2 (fun h0 => h2 (Subtype.ext h0))⟩, projIcc_val _ t⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hs : projIcc (0 : ℝ) 1 zero_le_one s = ⟨s, hs2.1, hs2.2.le⟩ := projIcc_of_mem _ _
      rw [hs]
      refine ⟨?_, fun h0 => ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
      · have h1 : s = 1 := congrArg Subtype.val h0
        exact absurd h1 hs2.2.ne
  rw [e]
  exact (((convex_Ioo _ _).inter (convex_Ico _ _)).isPreconnected).image _ continuous_projIcc.continuousOn

theorem dense_A [Finite W] (hf : Flat W h k f) (hd : DetF W k f) : Dense (val f ⁻¹' Reg W) := by
  obtain ⟨q, hq, hqA⟩ := reg_poly hf hd
  exact (dense_ne hq).mono fun x hx => (hqA x).mpr hx

/-- the lift of `x ↦ sh t (f x)` through `f` on all of `V_C` -/
theorem lift_exists [Finite W] (hf : Flat W h k f) (hd : DetF W k f) :
    ∃ S : unitInterval × (Fin n → ℂ) → (Fin n → ℂ), Continuous S ∧ (∀ x, S (0, x) = x) ∧ ∀ (t : unitInterval) x, val f (S (t, x)) = sh t (val f x) := by
  classical
  obtain ⟨q, hq, hqA⟩ := reg_poly hf hd
  have cov := (val_cov hf hd).isCoveringMap_restrictPreimage
  let A : Set (Fin n → ℂ) := val f ⁻¹' Reg W
  let I1 : Set unitInterval := {t | t ≠ 1}
  have hφ : Continuous fun p : unitInterval × (Fin n → ℂ) => sh p.1 (val f p.2) :=
    sh_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk ((val_cont f).comp continuous_snd))
  let H : C(unitInterval × (I1 × A), Reg W (n := n)) :=
    ⟨fun p => ⟨sh ((p.1 : ℝ) * (p.2.1.1 : ℝ)) (val f p.2.2.1), sh_reg (mul_ne_one' p.1 p.2.1.2) p.2.2.2⟩,
      Continuous.subtype_mk (sh_cont.comp (Continuous.prodMk (by fun_prop) ((val_cont f).comp (by fun_prop)))) _⟩
  let j : C(I1 × A, A) := ⟨Prod.snd, continuous_snd⟩
  have hH0 : ∀ a, H (0, a) = (Reg W).restrictPreimage (val f) (j a) := fun a => Subtype.ext (by
    change sh (((0 : unitInterval) : ℝ) * (a.1.1 : ℝ)) (val f a.2.1) = val f a.2.1
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_mul, sh_zero])
  let Sl := cov.liftHomotopy H j hH0
  have hSl : ∀ p, val f (Sl p).1 = sh ((p.1 : ℝ) * (p.2.1.1 : ℝ)) (val f p.2.2.1) := fun p =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H j hH0) p)
  have hSl0 : ∀ a, (Sl (0, a)).1 = a.2.1 := fun a => congrArg Subtype.val (cov.liftHomotopy_zero H j hH0 a)
  let S0 : unitInterval × (Fin n → ℂ) → (Fin n → ℂ) := fun p =>
    if h0 : p.1 ≠ 1 ∧ p.2 ∈ A then (Sl (1, (⟨p.1, h0.1⟩, ⟨p.2, h0.2⟩))).1 else 0
  let Ω : Set (unitInterval × (Fin n → ℂ)) := {p | p.1 ≠ 1 ∧ p.2 ∈ A}
  have hS0 : ∀ p (h0 : p ∈ Ω), S0 p = (Sl (1, (⟨p.1, h0.1⟩, ⟨p.2, h0.2⟩))).1 := fun p h0 => dif_pos h0
  have hS0c : ContinuousOn S0 Ω := by
    rw [continuousOn_iff_continuous_restrict]
    have e : Ω.domRestrict S0 = fun p : Ω => (Sl (1, (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩))).1 := funext fun p => hS0 p.1 p.2
    rw [e]
    refine continuous_subtype_val.comp (Sl.continuous.comp ?_)
    exact continuous_const.prodMk (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hS0v : ∀ p ∈ Ω, val f (S0 p) = sh p.1 (val f p.2) := fun p h0 => by
    rw [hS0 p h0, hSl, show ((1 : unitInterval) : ℝ) = 1 from rfl, one_mul]
  have hA : Dense A := dense_A hf hd
  have hI : Dense {t : unitInterval | t ≠ 1} := dense_compl_singleton (1 : unitInterval)
  have hΩ : Dense Ω := Dense.mono (s₁ := {t : unitInterval | t ≠ 1} ×ˢ A) (fun p hp => ⟨hp.1, hp.2⟩) (hI.prod hA)
  have hlim : ∀ p, ∃ z, Tendsto S0 (𝓝[Ω] p) (𝓝 z) := by
    intro p
    haveI : (𝓝[Ω] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hΩ p)
    obtain ⟨z, -, hz⟩ := lift_lim (val_proper hf hd).isClosedMap (fib_compact hf hd (sh p.1 (val f p.2)))
      (fib_countable hf hd (sh p.1 (val f p.2))) (l := 𝓝[Ω] p) (S := S0) (by
        refine (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p' hp' using (hS0v p' hp').symm) (by
        intro N hN
        obtain ⟨r, hr, hrN⟩ := Metric.mem_nhdsWithin_iff.mp hN
        refine ⟨Metric.ball p r ∩ Ω, Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, subset_rfl⟩, hrN, ?_⟩
        have e : Metric.ball p r ∩ Ω = (Metric.ball p.1 r ∩ {t | t ≠ 1}) ×ˢ (Metric.ball p.2 r ∩ {x | eval x q ≠ 0}) := by
          ext p'
          rw [show Metric.ball p r = Metric.ball p.1 r ×ˢ Metric.ball p.2 r from (ball_prod_same p.1 p.2 r).symm]
          exact ⟨fun ⟨⟨a1, a2⟩, a3, a4⟩ => ⟨⟨a1, a3⟩, a2, (hqA _).mp a4⟩, fun ⟨⟨a1, a3⟩, a2, a4⟩ => ⟨⟨a1, a2⟩, a3, (hqA _).mpr a4⟩⟩
        have h1 : IsPreconnected (Metric.ball p r ∩ Ω) := by
          rw [e]; exact (I_ball p.1 r).prod (ball_diff q p.2 r)
        exact h1.image S0 (hS0c.mono inter_subset_right))
    exact ⟨z, hz⟩
  have hS : Continuous (extendFrom Ω S0) := continuous_extendFrom hΩ hlim
  have hSe : ∀ p ∈ Ω, extendFrom Ω S0 p = S0 p := extendFrom_extends hS0c
  refine ⟨extendFrom Ω S0, hS, ?_, ?_⟩
  · have h1 : (fun x => extendFrom Ω S0 (0, x)) = fun x => x := by
      refine Continuous.ext_on hA (hS.comp (by fun_prop)) continuous_id fun x hx => ?_
      have h0 : ((0, x) : unitInterval × (Fin n → ℂ)) ∈ Ω := ⟨zero_ne_one, hx⟩
      change extendFrom Ω S0 (0, x) = x
      rw [hSe _ h0, hS0 _ h0]
      have h2 := cov.const_of_comp (g := fun u : unitInterval => Sl (u, (⟨0, zero_ne_one⟩, ⟨x, hx⟩)))
        (Sl.continuous.comp (by fun_prop)) (fun u u' => Subtype.ext (by
          change val f (Sl (u, _)).1 = val f (Sl (u', _)).1
          rw [hSl, hSl]
          simp)) 1 0
      exact (congrArg Subtype.val h2).trans (hSl0 _)
    exact fun x => congrFun h1 x
  · have h1 : (fun p => val f (extendFrom Ω S0 p)) = fun p : unitInterval × (Fin n → ℂ) => sh p.1 (val f p.2) :=
      Continuous.ext_on hΩ ((val_cont f).comp hS) hφ fun p hp => by
        change val f (extendFrom Ω S0 p) = _
        rw [hSe p hp]; exact hS0v p hp
    exact fun t x => congrFun h1 (t, x)

/-- two lifts of one path with the same start -/
theorem lift_uniq [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {z : Fin n → ℂ} (hz : val f z ∈ Reg W)
    {c1 c2 : unitInterval → (Fin n → ℂ)} (h1 : Continuous c1) (h2 : Continuous c2) (e1 : ∀ t, val f (c1 t) = sh t (val f z))
    (e2 : ∀ t, val f (c2 t) = sh t (val f z)) (h0 : c1 0 = c2 0) : c1 = c2 := by
  refine Continuous.ext_on (dense_compl_singleton (1 : unitInterval)) h1 h2 fun t ht => ?_
  have cov := (val_cov hf hd).isCoveringMap_restrictPreimage
  let d1 : unitInterval → (val f ⁻¹' Reg W) := fun u => ⟨c1 (u * t), by
    rw [mem_preimage, e1]; exact sh_reg (mul_ne_one' u ht) hz⟩
  let d2 : unitInterval → (val f ⁻¹' Reg W) := fun u => ⟨c2 (u * t), by
    rw [mem_preimage, e2]; exact sh_reg (mul_ne_one' u ht) hz⟩
  have hm : Continuous fun u : unitInterval => u * t := by fun_prop
  have h3 := cov.eq_of_comp_eq (g₁ := d1) (g₂ := d2) ((h1.comp hm).subtype_mk _) ((h2.comp hm).subtype_mk _)
    (by funext u; exact Subtype.ext ((e1 _).trans (e2 _).symm)) 0 (Subtype.ext (by
      change c1 (0 * t) = c2 (0 * t); rw [zero_mul, h0]))
  have h4 : c1 (1 * t) = c2 (1 * t) := congrArg Subtype.val (congrFun h3 1)
  rwa [one_mul] at h4

theorem lift_equ [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {S : unitInterval × (Fin n → ℂ) → (Fin n → ℂ)} (hS : Continuous S)
    (hS0 : ∀ x, S (0, x) = x) (hSv : ∀ (t : unitInterval) x, val f (S (t, x)) = sh t (val f x)) {φ ψ : (Fin n → ℂ) → (Fin n → ℂ)}
    (hφ : Continuous φ) (h1 : ∀ x, val f (φ x) = ψ (val f x)) (h2 : ∀ (t : ℝ) y, sh t (ψ y) = ψ (sh t y)) (h3 : ∀ y ∈ Reg W, ψ y ∈ Reg W)
    (t : unitInterval) (x : Fin n → ℂ) : S (t, φ x) = φ (S (t, x)) := by
  have h4 : (fun x => S (t, φ x)) = fun x => φ (S (t, x)) := by
    refine Continuous.ext_on (dense_A hf hd) (hS.comp (by fun_prop)) (hφ.comp (hS.comp (by fun_prop))) fun x hx => ?_
    have h5 : (fun t => S (t, φ x)) = fun t => φ (S (t, x)) :=
      lift_uniq hf hd (z := φ x) (by rw [h1]; exact h3 _ hx) (hS.comp (by fun_prop)) (hφ.comp (hS.comp (by fun_prop)))
        (fun t => hSv t _) (fun t => by rw [h1, hSv, h1, h2]) (by simp only [hS0])
    exact congrFun h5 t
  exact congrFun h4 x

theorem lift_real [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {S : unitInterval × (Fin n → ℂ) → (Fin n → ℂ)} (hS : Continuous S)
    (hS0 : ∀ x, S (0, x) = x) (hSv : ∀ (t : unitInterval) x, val f (S (t, x)) = sh t (val f x)) {x : Fin n → ℂ}
    (hx : ∀ i, (val f x i).im = 0) (t : unitInterval) : S (t, x) = x := by
  have hc : Continuous fun t => S (t, x) := hS.comp (by fun_prop)
  have h1 : range (fun t => S (t, x)) ⊆ val f ⁻¹' {val f x} := by
    rintro _ ⟨t, rfl⟩
    change val f (S (t, x)) = val f x
    rw [hSv, sh_real hx]
  have h2 := (fib_countable hf hd (val f x)).isTotallyDisconnected _ h1 (isPreconnected_range hc) ⟨t, rfl⟩ ⟨0, rfl⟩
  exact h2.trans (hS0 x)

end EVRETRACT

end

section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM Topology Filter Set

open N3LAST (Lev)

open scoped RealInnerProductSpace

attribute [local instance] FLATFORM.fin_refl

namespace EVRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

theorem lvl_val (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) : eval x (sqF f) = val f x ⬝ᵥ val f x := by
  rw [sqF, map_sum, dotProduct]; exact Finset.sum_congr rfl fun i _ => by rw [map_pow, pow_two]; rfl

noncomputable def nu (t : ℝ) (y : Fin n → ℂ) : ℝ := ∑ i, ((y i).re ^ 2 - (1 - t) ^ 2 * (y i).im ^ 2)

theorem nu_cont {T : Type} [TopologicalSpace T] {a : T → ℝ} {b : T → Fin n → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => nu (a p) (b p) := by
  unfold nu; fun_prop

theorem sh_sq {y : Fin n → ℂ} (hy : y ⬝ᵥ y = 1) (t : ℝ) : sh t y ⬝ᵥ sh t y = ((nu t y : ℝ) : ℂ) := by
  have h1 : ∑ i, (y i).re * (y i).im = 0 := by
    have h2 := congrArg Complex.im hy
    rw [dotProduct, Complex.im_sum, Complex.one_im] at h2
    have h3 : ∑ i, (y i * y i).im = 2 * ∑ i, (y i).re * (y i).im := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Complex.mul_im]; ring
    rw [h3] at h2; linarith
  apply Complex.ext
  · rw [dotProduct, Complex.re_sum, Complex.ofReal_re, nu]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.mul_re, sh_re, sh_im]; ring
  · rw [dotProduct, Complex.im_sum, Complex.ofReal_im]
    have h2 : ∀ i, (sh t y i * sh t y i).im = (2 * (1 - t)) * ((y i).re * (y i).im) := fun i => by
      rw [Complex.mul_im, sh_re, sh_im]; ring
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum, h1, mul_zero]

theorem nu_zero {y : Fin n → ℂ} (hy : y ⬝ᵥ y = 1) : nu 0 y = 1 := by
  have h1 := sh_sq hy 0
  rw [sh_zero, hy] at h1
  exact_mod_cast h1.symm

theorem nu_real {y : Fin n → ℂ} (hy : y ⬝ᵥ y = 1) (h0 : ∀ i, (y i).im = 0) (t : ℝ) : nu t y = 1 := by
  have h1 := sh_sq hy t
  rw [sh_real h0, hy] at h1
  exact_mod_cast h1.symm

theorem nu_ge {y : Fin n → ℂ} (hy : y ⬝ᵥ y = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 ≤ nu t y := by
  rw [← nu_zero hy, nu, nu]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (y i).im)
  nlinarith

/-- the positive real factor -/
noncomputable def fac (N : ℕ) (t : ℝ) (y : Fin n → ℂ) : ℝ := (max 1 (nu t y)) ^ ((N : ℝ)⁻¹)

theorem fac_pos (N : ℕ) (t : ℝ) (y : Fin n → ℂ) : 0 < fac N t y := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _

theorem fac_cont (N : ℕ) {T : Type} [TopologicalSpace T] {a : T → ℝ} {b : T → Fin n → ℂ} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun p => fac N (a p) (b p) := by
  unfold fac
  exact (continuous_const.max (nu_cont ha hb)).rpow_const fun p => Or.inl (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem fac_pow {N : ℕ} (hN : N ≠ 0) {y : Fin n → ℂ} (hy : y ⬝ᵥ y = 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : fac N t y ^ N = nu t y := by
  rw [fac, Real.rpow_inv_natCast_pow (le_trans zero_le_one (le_max_left _ _)) hN, max_eq_right (nu_ge hy h0 h1)]

theorem fac_one (N : ℕ) {t : ℝ} {y : Fin n → ℂ} (h0 : nu t y = 1) : fac N t y = 1 := by
  rw [fac, h0, max_self, Real.one_rpow]

theorem mem_lev {x : Fin n → ℂ} : x ∈ Lev (sqF f) ↔ val f x ⬝ᵥ val f x = 1 := by
  rw [← lvl_val]; rfl

theorem reg_smul {c : ℂ} (hc : c ≠ 0) {y : Fin n → ℂ} (hy : y ∈ Reg W) : c • y ∈ Reg W := fun s h0 => hy s (by
  rw [mulVec_smul] at h0; exact smul_right_injective _ hc h0)

theorem reg_cmat {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) {y : Fin n → ℂ} (hy : y ∈ Reg W) : NCL.cmat g *ᵥ y ∈ Reg W := fun s h0 => by
  let g' : W := ⟨g, hg⟩
  let s' : W := ⟨s.1, s.2.1⟩
  refine hy (cj g' s) ?_
  have h1 : NCL.cmat (cj g' s).1 = NCL.cmat (g'⁻¹).1 * NCL.cmat s.1 * NCL.cmat g := by
    exact (NCL.cmat_mul (g'⁻¹ * s') g').trans (congrArg (· * NCL.cmat g'.1) (NCL.cmat_mul g'⁻¹ s'))
  have h3 : NCL.cmat (g'⁻¹).1 * NCL.cmat g = 1 := by
    have h2 := NCL.cmat_mul g'⁻¹ g'
    rw [inv_mul_cancel, NCL.cmat_one] at h2
    exact h2.symm
  rw [h1, ← mulVec_mulVec, ← mulVec_mulVec, h0, mulVec_mulVec, h3, one_mulVec]

theorem val_conj (hr : RealOn f) (x : Fin n → ℂ) : val f (star x) = star (val f x) := by
  funext i
  have h1 : cjm (f i) = f i := by
    refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal) (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun y hy => ?_
    choose r hr' using fun j => hy j (mem_univ j)
    have h2 : y = fun j => ((r j : ℝ) : ℂ) := funext fun j => (hr' j).symm
    rw [eval_cjm', h2]
    simp only [Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.mpr (hr r i)
  have h2 := eval_cjm (f i) x
  rw [h1] at h2
  exact h2

theorem star_cmat (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) (y : Fin n → ℂ) : NCL.cmat g *ᵥ star y = star (NCL.cmat g *ᵥ y) := (conj_cmat g y).symm

theorem reg_star {y : Fin n → ℂ} (hy : y ∈ Reg W) : star y ∈ Reg W := fun s h0 => hy s (by
  rw [star_cmat] at h0; exact star_injective h0)

theorem sh_star (t : ℝ) (y : Fin n → ℂ) : sh t (star y) = star (sh t y) := by
  funext i; apply Complex.ext
  · rw [sh_re]; exact (sh_re t y i).symm
  · rw [sh_im]
    change (1 - t) * (-(y i).im) = -((sh t y i).im)
    rw [sh_im]; ring

theorem nu_star (t : ℝ) (y : Fin n → ℂ) : nu t (star y) = nu t y := by
  rw [nu, nu]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (y i).re ^ 2 - (1 - t) ^ 2 * (-(y i).im) ^ 2 = _
  ring

theorem sh_smul_real (t r : ℝ) (y : Fin n → ℂ) : sh t ((r : ℂ) • y) = (r : ℂ) • sh t y := by
  funext i; apply Complex.ext
  · rw [sh_re, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, sh_re]
  · rw [sh_im, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, sh_im]; ring

theorem alg_one {c : ℝ} (hc : c ≠ 0) (m : ℕ) : c⁻¹ ^ m * (c⁻¹ ^ m * c ^ (2 * m)) = 1 := by
  have hd : c ^ m ≠ 0 := pow_ne_zero m hc
  rw [inv_pow, two_mul, pow_add, inv_mul_cancel_left₀ hd, inv_mul_cancel₀ hd]

theorem alg_two {c r : ℝ} (hc : c ≠ 0) (m : ℕ) (h : c ^ (2 * m) = r) {z : ℂ} {y : Fin n → ℂ} (hy : y ⬝ᵥ y = z) (hz : z = (r : ℂ)) :
    (((c⁻¹ ^ m : ℝ) : ℂ) • y) ⬝ᵥ (((c⁻¹ ^ m : ℝ) : ℂ) • y) = 1 := by
  rw [dotProduct_smul, smul_dotProduct, hy, hz, ← h, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, alg_one hc]
  exact Complex.ofReal_one

/-- `H_t x = S_t x / F (S_t x)^(1/N)` -/
noncomputable def HR (f : Fin n → MvPolynomial (Fin n) ℂ) (N : ℕ) (S : unitInterval × (Fin n → ℂ) → (Fin n → ℂ)) (t : unitInterval)
    (x : Fin n → ℂ) : Fin n → ℂ := (((fac N t (val f x))⁻¹ : ℝ) : ℂ) • S (t, x)

section

variable {S : unitInterval × (Fin n → ℂ) → (Fin n → ℂ)} (hS : Continuous S) (hS0 : ∀ x, S (0, x) = x)
  (hSv : ∀ (t : unitInterval) x, val f (S (t, x)) = sh t (val f x))

include hSv in
theorem HR_val (hf : Flat W h k f) (N : ℕ) (t : unitInterval) (x : Fin n → ℂ) :
    val f (HR f N S t x) = ((((fac N t (val f x))⁻¹ ^ (k * h + 1) : ℝ)) : ℂ) • sh t (val f x) := by
  rw [← hSv t x, Complex.ofReal_pow, HR, val_smul hf]

include hS in
theorem HR_cont (N : ℕ) : Continuous fun p : unitInterval × (Fin n → ℂ) => HR f N S p.1 p.2 := by
  have h1 : Continuous fun p : unitInterval × (Fin n → ℂ) => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : unitInterval × (Fin n → ℂ) => fac N (p.1 : ℝ) (val f p.2) := fac_cont N h1 ((val_cont f).comp continuous_snd)
  have h3 : Continuous fun p : unitInterval × (Fin n → ℂ) => (((fac N (p.1 : ℝ) (val f p.2))⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (h2.inv₀ fun p => (fac_pos _ _ _).ne')
  exact h3.smul hS

include hSv in
theorem HR_lev (hf : Flat W h k f) (t : unitInterval) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f)) : HR f (2 * (k * h + 1)) S t x ∈ Lev (sqF f) := by
  have hx' := mem_lev.mp hx
  have hN : 2 * (k * h + 1) ≠ 0 := by omega
  rw [mem_lev, HR_val hSv hf]
  exact alg_two (fac_pos _ _ _).ne' (k * h + 1) (fac_pow hN hx' t.2.1 t.2.2) (sh_sq hx' _) rfl

include hS0 in
theorem HR_start (N : ℕ) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f)) : HR f N S 0 x = x := by
  have h1 : fac N ((0 : unitInterval) : ℝ) (val f x) = 1 := fac_one _ (nu_zero (mem_lev.mp hx))
  rw [HR, h1, hS0, inv_one, Complex.ofReal_one, one_smul]

include hS hS0 hSv in
theorem HR_real [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (N : ℕ) (t : unitInterval) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f))
    (h0 : ∀ i, (eval x (f i)).im = 0) : HR f N S t x = x := by
  have h1 : fac N (t : ℝ) (val f x) = 1 := fac_one _ (nu_real (mem_lev.mp hx) h0 _)
  rw [HR, h1, lift_real hf hd hS hS0 hSv h0, inv_one, Complex.ofReal_one, one_smul]

include hS hS0 hSv in
theorem HR_equ [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (N : ℕ) {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) {w : ℂ}
    (hw : w ^ (2 * (k * h + 1)) = 1) (t : unitInterval) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f)) :
    HR f N S t (w • (NCL.cmat g *ᵥ x)) = w • (NCL.cmat g *ᵥ HR f N S t x) := by
  have hx' := mem_lev.mp hx
  obtain ⟨e, he, hwe⟩ : ∃ e : ℝ, e * e = 1 ∧ w ^ (k * h + 1) = (e : ℂ) := by
    have h1 : (w ^ (k * h + 1)) * (w ^ (k * h + 1)) = 1 := by rw [← pow_add, ← two_mul]; exact hw
    rcases mul_self_eq_one_iff.mp h1 with h2 | h2
    · exact ⟨1, by norm_num, by rw [h2, Complex.ofReal_one]⟩
    · exact ⟨-1, by norm_num, by rw [h2, Complex.ofReal_neg, Complex.ofReal_one]⟩
  have he0 : (e : ℂ) ≠ 0 := by
    intro h1; rw [Complex.ofReal_eq_zero] at h1; rw [h1] at he; norm_num at he
  have h1 : ∀ z, val f (w • (NCL.cmat g *ᵥ z)) = (e : ℂ) • (NCL.cmat g *ᵥ val f z) := fun z => by rw [val_smul hf, hwe, val_equ hf hg]
  have hc : Continuous fun z : Fin n → ℂ => w • (NCL.cmat g *ᵥ z) := (continuous_const.matrix_mulVec continuous_id).const_smul w
  have h2 : S (t, w • (NCL.cmat g *ᵥ x)) = w • (NCL.cmat g *ᵥ S (t, x)) :=
    lift_equ hf hd hS hS0 hSv (φ := fun z => w • (NCL.cmat g *ᵥ z)) (ψ := fun y => (e : ℂ) • (NCL.cmat g *ᵥ y))
      hc h1 (fun t y => by rw [sh_smul_real, sh_cmat]) (fun y hy => reg_smul he0 (reg_cmat hg hy)) t x
  have h3 : ∀ y : Fin n → ℂ, ((e : ℂ) • (NCL.cmat g *ᵥ y)) ⬝ᵥ ((e : ℂ) • (NCL.cmat g *ᵥ y)) = y ⬝ᵥ y := fun y => by
    rw [dotProduct_smul, smul_dotProduct, smul_smul, ← Complex.ofReal_mul, he, Complex.ofReal_one, one_smul, dotProduct_mulVec,
      vecMul_mulVec, cmat_orth, vecMul_one]
  have h4 : nu t (val f (w • (NCL.cmat g *ᵥ x))) = nu t (val f x) := by
    have h5 := sh_sq (y := val f (w • (NCL.cmat g *ᵥ x))) (by rw [h1, h3]; exact hx') t
    have h6 : sh t (val f (w • (NCL.cmat g *ᵥ x))) = (e : ℂ) • (NCL.cmat g *ᵥ sh t (val f x)) := by rw [h1, sh_smul_real, sh_cmat]
    rw [h6, h3, sh_sq hx'] at h5
    exact_mod_cast h5.symm
  rw [HR, HR, h2, fac, fac, h4, mulVec_smul, smul_comm w]

include hS hS0 hSv in
theorem HR_conj [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (hr : RealOn f) (N : ℕ) (t : unitInterval) (x : Fin n → ℂ) :
    HR f N S t (star x) = star (HR f N S t x) := by
  have h2 : S (t, star x) = star (S (t, x)) :=
    lift_equ hf hd hS hS0 hSv (φ := star) (ψ := star) continuous_star (val_conj hr) sh_star (fun y hy => reg_star hy) t x
  rw [HR, HR, h2, val_conj hr, fac, fac, nu_star, star_smul]
  congr 1
  exact (Complex.conj_ofReal _).symm

end

/-- the function form of `IsRetr`, for the proof: `H` is given on all of `V_C`, only its values on the level count -/
structure RetrFun (f : Fin n → MvPolynomial (Fin n) ℂ) (H : unitInterval → (Fin n → ℂ) → (Fin n → ℂ)) : Prop where
  cont : ContinuousOn (fun p : unitInterval × (Fin n → ℂ) => H p.1 p.2) {p | p.2 ∈ Lev (sqF f)}
  lev : ∀ t, ∀ x ∈ Lev (sqF f), H t x ∈ Lev (sqF f)
  start : ∀ x ∈ Lev (sqF f), H 0 x = x
  ray : ∀ t : unitInterval, ∀ x ∈ Lev (sqF f), ∃ ν : ℝ, 0 < ν ∧ ∀ i, eval (H t x) (f i) =
    (ν : ℂ) * (((eval x (f i)).re : ℂ) + (((1 - (t : ℝ)) * (eval x (f i)).im : ℝ) : ℂ) * Complex.I)

/-- the retraction of the level -/
theorem retr_main [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (hr : RealOn f) :
    ∃ H : unitInterval → (Fin n → ℂ) → (Fin n → ℂ), RetrFun f H ∧
      (∀ x ∈ Lev (sqF f), ∀ i, (eval (H 1 x) (f i)).im = 0) ∧
      (∀ x ∈ Lev (sqF f), (∀ i, (eval x (f i)).im = 0) → ∀ t, H t x = x) ∧
      (∀ g ∈ W, ∀ w : ℂ, w ^ (2 * (k * h + 1)) = 1 → ∀ t, ∀ x ∈ Lev (sqF f), H t (w • (NCL.cmat g *ᵥ x)) = w • (NCL.cmat g *ᵥ H t x)) ∧
      (∀ t, ∀ x ∈ Lev (sqF f), H t (star x) = star (H t x)) := by
  obtain ⟨S, hS, hS0, hSv⟩ := lift_exists hf hd
  have hray : ∀ (t : unitInterval) x i, eval (HR f (2 * (k * h + 1)) S t x) (f i) =
      (((fac (2 * (k * h + 1)) t (val f x))⁻¹ ^ (k * h + 1) : ℝ) : ℂ) *
      (((eval x (f i)).re : ℂ) + (((1 - (t : ℝ)) * (eval x (f i)).im : ℝ) : ℂ) * Complex.I) := fun t x i =>
    congrFun (HR_val hSv hf (2 * (k * h + 1)) t x) i
  refine ⟨HR f (2 * (k * h + 1)) S, ⟨(HR_cont hS _).continuousOn, fun t x hx => HR_lev hSv hf t hx, fun x hx => HR_start hS0 _ hx,
    fun t x _ => ⟨_, pow_pos (inv_pos.mpr (fac_pos _ _ _)) _, hray t x⟩⟩, ?_, fun x hx h0 t => HR_real hS hS0 hSv hf hd _ t hx h0,
    fun g hg w hw t x hx => HR_equ hS hS0 hSv hf hd _ hg hw t hx, fun t x _ => HR_conj hS hS0 hSv hf hd hr _ t x⟩
  intro x _ i
  rw [hray, Complex.im_ofReal_mul]
  simp

end EVRETRACT

end

section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM Topology Filter Set

open N3LAST (Lev actM)

open scoped RealInnerProductSpace

attribute [local instance] FLATFORM.fin_refl

namespace EVRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

/-- the points of the level with `f x` on no mirror are dense in the level -/
theorem dense_lev [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f)) :
    x ∈ closure (Lev (sqF f) ∩ val f ⁻¹' Reg W) := by
  have hN0 : 2 * (k * h + 1) ≠ 0 := by omega
  have hF := lvl_hom hf
  generalize 2 * (k * h + 1) = N at hN0 hF
  let r : (Fin n → ℂ) → ℂ := fun z => (eval z (sqF f)) ^ ((N : ℂ)⁻¹)
  have hFx : eval x (sqF f) = 1 := hx
  have hrx : r x = 1 := by change (eval x (sqF f)) ^ ((N : ℂ)⁻¹) = 1; rw [hFx, Complex.one_cpow]
  have hrc : ContinuousAt r x :=
    (MvPolynomial.continuous_eval (sqF f)).continuousAt.cpow continuousAt_const (by rw [hFx]; exact Complex.one_mem_slitPlane)
  have hr : ∀ z, r z ^ N = eval z (sqF f) := fun z => Complex.cpow_nat_inv_pow _ hN0
  have hρ : Tendsto (fun z => (r z)⁻¹ • z) (𝓝[val f ⁻¹' Reg W] x) (𝓝 x) := by
    have h1 : ContinuousAt (fun z => (r z)⁻¹ • z) x := (hrc.inv₀ (by rw [hrx]; exact one_ne_zero)).smul continuousAt_id
    have h2 : (r x)⁻¹ • x = x := by rw [hrx, inv_one, one_smul]
    have h3 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := val f ⁻¹' Reg W))
    rwa [h2] at h3
  haveI : (𝓝[val f ⁻¹' Reg W] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_A hf hd x)
  refine mem_closure_of_tendsto hρ ?_
  have h4 : ∀ᶠ z in 𝓝[val f ⁻¹' Reg W] x, eval z (sqF f) ≠ 0 :=
    ((MvPolynomial.continuous_eval (sqF f)).continuousAt.eventually_ne (by rw [hFx]; exact one_ne_zero)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h4, self_mem_nhdsWithin] with z hz hzA
  have hrz : r z ≠ 0 := fun h0 => hz (by rw [← hr z, h0, zero_pow hN0])
  refine ⟨?_, ?_⟩
  · change eval ((r z)⁻¹ • z) (sqF f) = 1
    rw [NCL.Dat.hom_eval hF, inv_pow, hr, inv_mul_cancel₀ hz]
  · change val f ((r z)⁻¹ • z) ∈ Reg W
    rw [val_smul hf]; exact reg_smul (pow_ne_zero _ (inv_ne_zero hrz)) hzA

theorem fac_mul {a ν u : ℝ} (ha : 0 < a) (hν : 0 < ν) (h1 : a * a = u) (h2 : ν * (ν * u) = 1) : a * ν = 1 := by
  have h3 : (a * ν) * (a * ν) = 1 := by rw [← h2, ← h1]; ring
  rcases mul_self_eq_one_iff.mp h3 with h4 | h4
  · exact h4
  · exact absurd h4 (by have := mul_pos ha hν; linarith)

theorem retr_uniq [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {H H' : unitInterval → (Fin n → ℂ) → (Fin n → ℂ)}
    (hH : RetrFun f H) (hH' : RetrFun f H') (t : unitInterval) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f)) : H' t x = H t x := by
  have key : ∀ {G : unitInterval → (Fin n → ℂ) → (Fin n → ℂ)}, RetrFun f G → ∀ {x : Fin n → ℂ}, x ∈ Lev (sqF f) →
      Continuous (fun t : unitInterval => ((fac (2 * (k * h + 1)) (t : ℝ) (val f x) : ℝ) : ℂ) • G t x) ∧
      (∀ t : unitInterval, val f (((fac (2 * (k * h + 1)) (t : ℝ) (val f x) : ℝ) : ℂ) • G t x) = sh t (val f x)) ∧
      ((fac (2 * (k * h + 1)) ((0 : unitInterval) : ℝ) (val f x) : ℝ) : ℂ) • G 0 x = x := by
    intro G hG x hx
    have hx' := mem_lev.mp hx
    refine ⟨?_, fun t => ?_, ?_⟩
    · have h1 : Continuous fun t : unitInterval => G t x :=
        hG.cont.comp_continuous (f := fun t : unitInterval => (t, x)) (by fun_prop) fun t => hx
      have h2 : Continuous fun t : unitInterval => fac (2 * (k * h + 1)) (t : ℝ) (val f x) :=
        fac_cont _ continuous_subtype_val continuous_const
      have h3 : Continuous fun t : unitInterval => ((fac (2 * (k * h + 1)) (t : ℝ) (val f x) : ℝ) : ℂ) := Complex.continuous_ofReal.comp h2
      exact h3.smul h1
    · obtain ⟨ν, hν, hray⟩ := hG.ray t x hx
      have h1 : val f (G t x) = (ν : ℂ) • sh t (val f x) := funext fun i => hray i
      have h2 := mem_lev.mp (hG.lev t x hx)
      have hN0 : 2 * (k * h + 1) ≠ 0 := by omega
      have h3 := fac_pow hN0 hx' t.2.1 t.2.2
      have h4 := fac_pos (2 * (k * h + 1)) (t : ℝ) (val f x)
      rw [h1, dotProduct_smul, smul_dotProduct, sh_sq hx', smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h2
      have h5 : ν * (ν * nu (t : ℝ) (val f x)) = 1 := by exact_mod_cast h2
      have h3' : fac (2 * (k * h + 1)) (t : ℝ) (val f x) ^ (k * h + 1) * fac (2 * (k * h + 1)) (t : ℝ) (val f x) ^ (k * h + 1) =
          nu (t : ℝ) (val f x) := by rw [← pow_add, ← two_mul]; exact h3
      have h6 := fac_mul (pow_pos h4 (k * h + 1)) hν h3' h5
      rw [val_smul hf, h1, smul_smul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, h6, Complex.ofReal_one, one_smul]
    · have h1 : fac (2 * (k * h + 1)) ((0 : unitInterval) : ℝ) (val f x) = 1 := fac_one _ (nu_zero hx')
      rw [h1, hG.start x hx, Complex.ofReal_one, one_smul]
  have h1 : EqOn (H' t) (H t) (Lev (sqF f) ∩ val f ⁻¹' Reg W) := by
    rintro z ⟨hz, hzA⟩
    obtain ⟨a1, a2, a3⟩ := key hH hz
    obtain ⟨b1, b2, b3⟩ := key hH' hz
    have h2 := congrFun (lift_uniq hf hd hzA b1 a1 b2 a2 (b3.trans a3.symm)) t
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (fac_pos _ _ _).ne') h2
  have hc : ∀ {G : unitInterval → (Fin n → ℂ) → (Fin n → ℂ)}, RetrFun f G → ContinuousOn (G t) (Lev (sqF f)) := fun hG =>
    hG.cont.comp (f := fun x : Fin n → ℂ => (t, x)) (by fun_prop) fun x hx => hx
  exact h1.of_subset_closure (hc hH') (hc hH) inter_subset_left (fun x hx => dense_lev hf hd hx) hx

/-- a function `G` on `[0,1] × V_C` with the properties on the level gives a continuous map of the level -/
def bund {G : unitInterval → (Fin n → ℂ) → (Fin n → ℂ)} (hG : RetrFun f G) : C(unitInterval × Lev (sqF f), Lev (sqF f)) :=
  ⟨fun p => ⟨G p.1 p.2.1, hG.lev p.1 p.2.1 p.2.2⟩, Continuous.subtype_mk
    (hG.cont.comp_continuous (f := fun p : unitInterval × Lev (sqF f) => (p.1, p.2.1)) (by fun_prop) fun p => p.2.2) _⟩

theorem bund_isRetr {G : unitInterval → (Fin n → ℂ) → (Fin n → ℂ)} (hG : RetrFun f G) : IsRetr f (bund hG) :=
  ⟨fun x => Subtype.ext (hG.start x.1 x.2), fun t x => hG.ray t x.1 x.2⟩

open Classical in
/-- the other direction: extend by `0` -/
noncomputable def ext0 (H : C(unitInterval × Lev (sqF f), Lev (sqF f))) (t : unitInterval) (x : Fin n → ℂ) : Fin n → ℂ :=
  if hx : x ∈ Lev (sqF f) then (H (t, ⟨x, hx⟩)).1 else 0

theorem ext0_eq (H : C(unitInterval × Lev (sqF f), Lev (sqF f))) (t : unitInterval) {x : Fin n → ℂ} (hx : x ∈ Lev (sqF f)) :
    ext0 H t x = (H (t, ⟨x, hx⟩)).1 := dif_pos hx

theorem ext0_retr {H : C(unitInterval × Lev (sqF f), Lev (sqF f))} (hH : IsRetr f H) : RetrFun f (ext0 H) where
  cont := by
    rw [continuousOn_iff_continuous_restrict]
    have e : Set.domRestrict {p : unitInterval × (Fin n → ℂ) | p.2 ∈ Lev (sqF f)} (fun p => ext0 H p.1 p.2) =
        fun p => (H (p.1.1, ⟨p.1.2, p.2⟩)).1 := funext fun p => ext0_eq H p.1.1 p.2
    rw [e]
    exact continuous_subtype_val.comp (H.continuous.comp (by fun_prop))
  lev t x hx := by rw [ext0_eq H t hx]; exact (H _).2
  start x hx := by rw [ext0_eq H 0 hx, hH.start]
  ray t x hx := by rw [ext0_eq H t hx]; exact hH.ray t ⟨x, hx⟩

theorem retr_unique [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {H H' : C(unitInterval × Lev (sqF f), Lev (sqF f))}
    (hH : IsRetr f H) (hH' : IsRetr f H') : H' = H := by
  refine ContinuousMap.ext fun p => Subtype.ext ?_
  obtain ⟨t, x, hx⟩ := p
  rw [← ext0_eq H' t hx, ← ext0_eq H t hx]
  exact retr_uniq hf hd (ext0_retr hH) (ext0_retr hH') t hx

/-- all properties for one flat map -/
theorem retr_all [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (hr : RealOn f) :
    ∃ H : C(unitInterval × Lev (sqF f), Lev (sqF f)), IsRetr f H ∧ DefRetr H Set.univ (RealPts f) ∧
      (∀ a : W × rootsOfUnity (2 * k * h + 1 + 1) ℂ, Comm f H fun x => actM (NCL.matH W) a *ᵥ x) ∧ Comm f H star := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := retr_main hf hd hr
  refine ⟨bund h1, bund_isRetr h1, ⟨Set.subset_univ _, fun _ _ _ => Set.mem_univ _, fun x _ => (bund_isRetr h1).start x, fun x _ => h2 x.1 x.2,
    fun t x hx => Subtype.ext (h3 x.1 x.2 hx t)⟩, fun a x => ?_, fun x => ?_⟩
  · refine ⟨(lvl_act hf a x.1).trans x.2, fun t => ?_⟩
    change G t (actM (NCL.matH W) a *ᵥ x.1) = actM (NCL.matH W) a *ᵥ G t x.1
    rw [actM_eq, smul_mulVec, smul_mulVec]
    exact h4 a.1.1 a.1.2 _ (root_pow a) t x.1 x.2
  · refine ⟨?_, fun t => h5 t x.1 x.2⟩
    have hx := mem_lev.mp x.2
    refine mem_lev.mpr ?_
    have h6 := congrArg star hx
    rw [star_one, dotProduct, star_sum] at h6
    rw [val_conj hr, ← h6]
    exact Finset.sum_congr rfl fun i _ => (star_mul' _ _).symm

/-- the normaliser of `G` maps the fixed space of `G` to itself -/
theorem norm_fix {t : ℕ} {G : Subgroup (W × rootsOfUnity (t + 1) ℂ)} {a : W × rootsOfUnity (t + 1) ℂ}
    (ha : a ∈ Subgroup.normalizer (G : Set (W × rootsOfUnity (t + 1) ℂ))) {x : Fin n → ℂ} (hx : x ∈ fixMu G) :
    actM (NCL.matH W) a *ᵥ x ∈ fixMu G := fun b hb => by
  have h1 : a⁻¹ * b * a ∈ G := by
    have h2 := (Subgroup.mem_normalizer_iff.mp (inv_mem ha) b).mp hb
    rwa [inv_inv] at h2
  have h3 := hx _ h1
  have h4 : b * a = a * (a⁻¹ * b * a) := by group
  rw [mulVec_mulVec, ← N3LAST.actM_mul, h4, N3LAST.actM_mul, ← mulVec_mulVec, h3]

theorem unitProof_EVRETRACT : UNIT_EVRETRACT := by
  refine ⟨fun n W c hW _ k f hf hd G x hx h0 => ?_, fun n W c hW _ k f hf hd hr => ?_, fun n W c hW _ k f hf hd hr H hH G => ?_⟩
  · haveI := hW.fin
    exact fix_only hf hd G hx h0
  · haveI := hW.fin
    obtain ⟨H, h1, h2⟩ := retr_all hf hd hr
    refine ⟨⟨H, h1, fun H' h' => retr_unique hf hd h1 h'⟩, fun H' h' => ?_⟩
    rw [retr_unique hf hd h1 h']; exact h2
  · haveI := hW.fin
    obtain ⟨H0, h1, h2, h3, -⟩ := retr_all hf hd hr
    obtain rfl : H = H0 := retr_unique hf hd h1 hH
    have hk : ∀ t, ∀ x ∈ {x : Lev (sqF f) | x.1 ∈ fixMu G}, H (t, x) ∈ {x : Lev (sqF f) | x.1 ∈ fixMu G} := fun t x hx a ha => by
      obtain ⟨h4, h5⟩ := h3 a x
      have h6 : (⟨actM (NCL.matH W) a *ᵥ x.1, h4⟩ : Lev (sqF f)) = x := Subtype.ext (hx a ha)
      have h7 := h5 t
      rw [h6] at h7
      exact h7.symm
    exact ⟨⟨fun x hx => hx.1, hk, fun x _ => h1.start x, fun x hx => ⟨hk 1 x hx, h2.stop x (Set.mem_univ _)⟩, fun t x hx => h2.fix t x hx.2⟩,
      fun a ha => ⟨fun x hx => norm_fix ha hx, h3 a⟩⟩

end EVRETRACT

end
