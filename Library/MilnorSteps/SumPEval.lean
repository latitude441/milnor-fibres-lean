/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.DegreeDefinitions
public import Library.MilnorSteps.StabOfSimple
public import Library.MilnorTools.ScalOfComm
public import Library.MilnorTools.InvOfInj
public import Library.MilnorTools.FixedIff
public import Library.MilnorTools.MovesOfPot

@[expose] public section

/-!
# Power sums over an invariant set, and eigenspaces and degrees

HAND PROOF. (1) `T y` is the complex linear form of the real vector `y`; the forms of a spanning set separate the points (`T_span`), and `T (w y)(w x) = T y (x)` (`T_gC`). (2) `sumP Y b = ∑_(y ∈ Y) (T y)^b` for a finite invariant set `Y` is homogeneous of degree `b` and invariant, because `w` permutes `Y`. (3) `low_deg`: if an invariant form `q` of degree `k > 0` is not 0 at `x`, then some basic invariant `p_i` of a degree `≤ k` is not 0 at `x`: restrict to the line through `x`; if all `p_i` of degree `≤ k` are 0 at `x`, each polynomial in the `p_i` has the coefficients 0 in the degrees `1, …, k` on this line. (4) `orb`: the
basic invariants separate the orbits, because they generate all invariants and the invariants separate the orbits of a finite group. So 0 is their only common zero (`zero_all`). (5) `card_Iset`: on a subspace `E` at least `dim E` of the `p_i` are not identically 0: these `p_i` and `codim E` linear forms have only the common zero 0, so there are at least `n` of them. (6) `big`: among the elements whose `μ`-eigenspace contains that of `w` take `g` with the largest one. The common zeros of the `p_i` with `μ^(d_i) ≠ 1` are the points `x` with `μ x` in the orbit of `x`, by (4), so they are the union of the `μ`-eigenspaces. A dimension
estimate for this union gives `dim ≥ #{i : μ^(d_i) = 1}` for the eigenspace of `g`. (7) `fix_root`: an element `w ≠ 1` has a root that is orthogonal to all its real fixed vectors, and so also to the complex ones.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


noncomputable section

namespace DegP

open scoped RealInnerProductSpace

open Classical F1 F16 C86 DegR DegG DegM

open CLFOLDOPP (cv)

variable {B W : Type} [Group W] [Fintype B] [DecidableEq B] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (R : C86.Rlz cs (Fintype.card B))

local notation "VV" => EuclideanSpace ℝ (Fin (Fintype.card B))

local notation "XX" => B → ℂ

/-- the product of a real vector and a complex vector -/
def T (y : VV) : XX →L[ℂ] ℂ := CLFOLDOPP.pr M (R.φ.symm y)

/-- a real vector as a complex vector -/
def vec (y : VV) : XX := cv (R.φ.symm y)

theorem T_vec (y y' : VV) : T R y (vec R y') = (⟪y, y'⟫ : ℝ) := by
  rw [T, vec, CLHREAL.pr_cv, ← R.inner, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem pr_ad (u v : B →₀ ℝ) (x : XX) : CLFOLDOPP.pr M (u + v) x = CLFOLDOPP.pr M u x + CLFOLDOPP.pr M v x := by
  obtain ⟨a, b, rfl⟩ := CLHREAL.ptt_surj x
  rw [CLHREAL.pr_ptt, CLHREAL.pr_ptt, CLHREAL.pr_ptt, map_add, LinearMap.add_apply, LinearMap.add_apply]; push_cast; ring

theorem pr_sm (t : ℝ) (v : B →₀ ℝ) (x : XX) : CLFOLDOPP.pr M (t • v) x = t * CLFOLDOPP.pr M v x := by
  obtain ⟨a, b, rfl⟩ := CLHREAL.ptt_surj x
  rw [CLHREAL.pr_ptt, CLHREAL.pr_ptt, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; push_cast; ring

theorem T_add (y y' : VV) (x : XX) : T R (y + y') x = T R y x + T R y' x := by rw [T, map_add, pr_ad]; rfl

theorem T_smul (t : ℝ) (y : VV) (x : XX) : T R (t • y) x = t * T R y x := by rw [T, map_smul, pr_sm]; rfl

theorem T_zero (x : XX) : T R 0 x = 0 := by have := T_smul R 0 0 x; rwa [zero_smul, Complex.ofReal_zero, zero_mul] at this

theorem T_neg (y : VV) (x : XX) : T R (-y) x = -T R y x := by have := T_smul R (-1) y x; rw [neg_one_smul] at this; rw [this]; push_cast; ring

theorem x_dec (x : XX) : ∃ a b : VV, x = vec R a + Complex.I • vec R b := by
  obtain ⟨a, b, rfl⟩ := CLHREAL.ptt_surj x
  exact ⟨R.φ a, R.φ b, by rw [vec, vec, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]; rfl⟩

theorem T_dec (y a b : VV) : T R y (vec R a + Complex.I • vec R b) = (⟪y, a⟫ : ℝ) + Complex.I * (⟪y, b⟫ : ℝ) := by
  rw [map_add, map_smul, T_vec, T_vec, smul_eq_mul]

/-- the product separates -/
theorem T_ext {x : XX} (h : ∀ y, T R y x = 0) : x = 0 := by
  obtain ⟨a, b, rfl⟩ := x_dec R x
  have h1 := h a; have h2 := h b
  rw [T_dec] at h1 h2
  have e1 := congrArg Complex.re h1
  have e2 := congrArg Complex.im h2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im] at e1 e2
  have a0 : a = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
  have b0 : b = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
  have c0 : cv (0 : B →₀ ℝ) = 0 := by funext i; simp [cv]
  rw [a0, b0, vec, map_zero, c0, smul_zero, add_zero]

theorem T_span {Y : Finset VV} (hY : Submodule.span ℝ (Y : Set VV) = ⊤) {x : XX} (h : ∀ y ∈ Y, T R y x = 0) : x = 0 := by
  refine T_ext R fun y => ?_
  have : y ∈ Submodule.span ℝ (Y : Set VV) := hY ▸ trivial
  induction this using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact T_zero R x
  | add a b _ _ ha hb => rw [T_add, ha, hb, add_zero]
  | smul t a _ ha => rw [T_smul, ha, mul_zero]

theorem T_gC (w : W) (y : VV) (x : XX) : T R (R.f w y) (LINEZ.gC cs w x) = T R y x := by
  obtain ⟨v, rfl⟩ := R.φ.surjective y
  have h1 : LINEZ.gC cs w x = CLHREAL.wC cs w x := by
    simp [LINEZ.gC, CLHREAL.wC]
  rw [T, T, h1, CLHREAL.pr_wC, R.apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply]

theorem gC_vec (w : W) (y : VV) : LINEZ.gC cs w (vec R y) = vec R (R.f w y) := by
  obtain ⟨v, rfl⟩ := R.φ.surjective y
  rw [vec, vec, R.apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, LINEZ.gC_cv]

theorem mC_gC (w : W) (x : XX) : (C86.mC cs w).mulVec x = LINEZ.gC cs w x := by
  haveI := Fintype.ofFinite W
  obtain ⟨a, b, rfl⟩ := CLHREAL.ptt_surj x
  have h : ∀ a : B →₀ ℝ, (C86.mC cs w).mulVec (cv a) = LINEZ.gC cs w (cv a) := fun a => (FUSSFACES.mC_real cs w a).trans (LINEZ.gC_cv cs w a).symm
  rw [CLHREAL.ptt, Matrix.mulVec_add, Matrix.mulVec_smul, h, h, map_add, map_smul]

theorem inv_gC {q : MvPolynomial B ℂ} (hq : SIGROWS.IsInv cs q) (w : W) (x : XX) : MvPolynomial.eval (LINEZ.gC cs w x) q = MvPolynomial.eval x q := by rw [← mC_gC]; exact hq w x

variable {D : ℕ} {H : Subgroup (MILROT.GG cs D)}

theorem mem_FE {x : XX} (hx : x ∈ FE cs D H) {g : MILROT.GG cs D} (hg : g ∈ H) : ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 x = x := hx g hg

theorem T_FE {x : XX} (hx : x ∈ FE cs D H) {g : MILROT.GG cs D} (hg : g ∈ H) (y : VV) : T R (R.f g.1 y) x = ((g.2 : ℂˣ) : ℂ) * T R y x := by
  conv_lhs => rw [← mem_FE hx hg]
  rw [map_smul, T_gC, smul_eq_mul]

/-- the sum over the invariant finite set, as a polynomial -/
def sumP (Y : Finset VV) (b : ℕ) : MvPolynomial B ℂ := ∑ y ∈ Y, (NFEXP.lf (T R y)) ^ b

theorem sumP_eval (Y : Finset VV) (b : ℕ) (x : XX) : MvPolynomial.eval x (sumP R Y b) = ∑ y ∈ Y, T R y x ^ b := by
  rw [sumP, map_sum]; exact Finset.sum_congr rfl fun y _ => by rw [map_pow, NFEXP.eval_lf]

theorem sumP_hom (Y : Finset VV) (b : ℕ) : (sumP R Y b).IsHomogeneous b := MvPolynomial.IsHomogeneous.sum _ _ _ fun y _ => by
  have hh : (NFEXP.lf (T R y)).IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  simpa using hh.pow b

theorem sumP_inv {Y : Finset VV} (hY : ∀ w, ∀ y ∈ Y, R.f w y ∈ Y) (b : ℕ) : SIGROWS.IsInv cs (sumP R Y b) := fun w x => by
  rw [mC_gC, sumP_eval, sumP_eval]
  symm
  refine Finset.sum_bij' (fun y _ => R.f w y) (fun y _ => R.f w⁻¹ y) (fun y hy => hY w y hy) (fun y hy => hY _ y hy) (fun y _ => f_inv' R w y) (fun y _ => f_inv R w y) fun y _ => ?_
  rw [T_gC]

/-- the restriction to a line through 0 -/
def ray (x : XX) : MvPolynomial B ℂ →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval fun b => Polynomial.C (x b) * Polynomial.X

theorem ray_hom {q : MvPolynomial B ℂ} {k : ℕ} (hq : q.IsHomogeneous k) (x : XX) : ray x q = Polynomial.C (MvPolynomial.eval x q) * Polynomial.X ^ k := by
  rw [ray, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = k := by
    have := hq (MvPolynomial.mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  rw [← h1, map_mul, map_prod, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, map_pow]

variable {p : Fin (Fintype.card B) → MvPolynomial B ℂ} {d : Fin (Fintype.card B) → ℕ}

theorem low_deg (hp : BI cs p d) {q : MvPolynomial B ℂ} (hq : SIGROWS.IsInv cs q) {k : ℕ} (hk : 0 < k) (hh : q.IsHomogeneous k) {x : XX} (hx : MvPolynomial.eval x q ≠ 0) : ∃ i, MvPolynomial.eval x (p i) ≠ 0 ∧ d i ≤ k := by
  by_contra hc
  push Not at hc
  let S : Subalgebra ℂ (Polynomial ℂ) :=
    { carrier := {g | ∀ j, 1 ≤ j → j ≤ k → g.coeff j = 0}
      mul_mem' := fun {a b} ha hb j h1 h2 => by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun u hu => ?_
        have h3 := Finset.HasAntidiagonal.mem_antidiagonal.1 hu
        rcases Nat.eq_zero_or_pos u.1 with h4 | h4
        · rw [hb u.2 (by omega) (by omega), mul_zero]
        · rw [ha u.1 h4 (by omega), zero_mul]
      add_mem' := fun {a b} ha hb j h1 h2 => by rw [Polynomial.coeff_add, ha j h1 h2, hb j h1 h2, add_zero]
      algebraMap_mem' := fun c j h1 h2 => by rw [Polynomial.algebraMap_apply, Polynomial.coeff_C, if_neg (by omega)] }
  have h1 : Algebra.adjoin ℂ (Set.range p) ≤ S.comap (ray x) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩ j h1 h2
    show (ray x (p i)).coeff j = 0
    rw [ray_hom (hp.1 i).2.1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h3 : MvPolynomial.eval x (p i) = 0
    · rw [h3, zero_mul]
    · have := hc i h3; rw [if_neg (by omega), mul_zero]
  have h2 : (ray x q).coeff k = 0 := h1 (hp.2.2 q hq) k hk le_rfl
  rw [ray_hom hh, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one] at h2
  exact hx h2

theorem p_smul (hp : BI cs p d) (i) (c : ℂ) (x : XX) : MvPolynomial.eval (c • x) (p i) = c ^ d i * MvPolynomial.eval x (p i) := by
  have h := (hp.1 i).2.1
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = d i := by
    have := h (MvPolynomial.mem_support_iff.1 hm)
    rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  rw [← h1, ← Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]; ring

/-- the basic invariants separate the orbits -/
theorem orb (hp : BI cs p d) {x x' : XX} (h : ∀ i, MvPolynomial.eval x (p i) = MvPolynomial.eval x' (p i)) : ∃ w, LINEZ.gC cs w x = x' := by
  haveI := Fintype.ofFinite W
  obtain ⟨f⟩ := HXA1SMX.Un.basic cs
  have hm : ∀ (x : XX) (q : MvPolynomial B ℝ), MvPolynomial.eval x (MvPolynomial.map (algebraMap ℝ ℂ) q) = MvPolynomial.aeval (R := ℝ) x q := fun x q => by
    rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have hf : ∀ i, SIGROWS.IsInv cs (MvPolynomial.map (algebraMap ℝ ℂ) (f.generators i)) := fun i w x => by
    rw [hm, hm]
    have h2 := FUSSFACES.Ac_inv cs (T11.gen_inv cs f i) w
    conv_rhs => rw [← h2]
    rw [← AlgHom.comp_apply]
    refine DFunLike.congr_fun ?_ (f.generators i)
    refine MvPolynomial.algHom_ext fun s => ?_
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, T11.lsub, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have : C86.mC cs w s j = ((C86.mR cs w s j : ℝ) : ℂ) := rfl
    change C86.mC cs w s j * x j = _
    rw [this, C86.mR_apply]; rfl
  have h3 : ∀ q, SIGROWS.IsInv cs q → MvPolynomial.eval x q = MvPolynomial.eval x' q := fun q hq => by
    have h4 : Algebra.adjoin ℂ (Set.range p) ≤ AlgHom.equalizer (MvPolynomial.aeval (R := ℂ) x) (MvPolynomial.aeval (R := ℂ) x') := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      show MvPolynomial.aeval (R := ℂ) x (p i) = MvPolynomial.aeval (R := ℂ) x' (p i)
      rw [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval]; exact h i
    have := h4 (hp.2.2 q hq)
    have h5 : MvPolynomial.aeval (R := ℂ) x q = MvPolynomial.aeval (R := ℂ) x' q := this
    rwa [MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_eq_eval] at h5
  obtain ⟨w, hw⟩ := FUSSFACES.sep cs f (x := x) (x' := x') fun i => by rw [← hm, ← hm]; exact h3 _ (hf i)
  exact ⟨w, by rw [← mC_gC]; exact hw⟩

theorem zero_all (hp : BI cs p d) {x : XX} (h : ∀ i, MvPolynomial.eval x (p i) = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := orb hp (x := x) (x' := 0) fun i => by
    rw [h i]; have := p_smul hp i 0 0
    rw [zero_smul, zero_pow (hp.1 i).1.ne', zero_mul] at this; exact this.symm
  rw [← LINEZ.gC_inv (cs := cs) w x, hw, map_zero]

/-- the number of the basic invariants that do not vanish on a subspace is at least its dimension -/
theorem card_Iset (hp : BI cs p d) (E : Submodule ℂ XX) : Module.finrank ℂ E ≤ (Iset E p).card := by
  obtain ⟨E', hE'⟩ := Submodule.exists_isCompl E
  let k := Module.finrank ℂ E'
  let b := Module.finBasis ℂ E'
  let pj : XX →ₗ[ℂ] E' := E'.linearProjOfIsCompl E hE'.symm
  let l : Fin k → XX →L[ℂ] ℂ := fun j => LinearMap.toContinuousLinearMap ((b.coord j).comp pj)
  have hl : ∀ x, (∀ j, l j x = 0) → x ∈ E := fun x hx => by
    have : pj x = 0 := b.ext_elem fun j => by rw [map_zero]; exact hx j
    exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hE'.symm).1 this
  let G : {i // i ∈ Iset E p} ⊕ Fin k → MvPolynomial B ℂ := Sum.elim (fun i => p i.1) fun j => NFEXP.lf (l j)
  have h := FUSSFACES.kr (σ := B) (⊥ : Submodule ℂ XX) G (fun _ : Unit => ⊥) (fun i z hz => ?_) (fun x hx => ⟨(), ?_⟩) fun _ _ => le_rfl
  · rw [finrank_bot, zero_add, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at h
    have h2 := Submodule.finrank_add_eq_of_isCompl hE'
    rw [Module.finrank_pi] at h2
    omega
  · rw [Submodule.mem_bot] at hz
    rw [hz, MvPolynomial.aeval_eq_eval]
    rcases i with i | j
    · have := p_smul hp i.1 0 0
      rw [zero_smul, zero_pow (hp.1 _).1.ne', zero_mul] at this; exact this
    · show MvPolynomial.eval 0 (NFEXP.lf (l j)) = 0
      rw [NFEXP.eval_lf, map_zero]
  · rw [Submodule.mem_bot]
    have hE : x ∈ E := hl x fun j => by
      have := hx (Sum.inr j); rw [MvPolynomial.aeval_eq_eval] at this
      rw [← NFEXP.eval_lf]; exact this
    refine zero_all hp fun i => ?_
    by_cases hi : i ∈ Iset E p
    · have := hx (Sum.inl ⟨i, hi⟩); rw [MvPolynomial.aeval_eq_eval] at this; exact this
    · by_contra h0
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hE, h0⟩)

/-- the eigenspace of `w` -/
def Eg (μ : ℂ) (w : W) : Submodule ℂ XX := LinearMap.ker ((LINEZ.gC cs w : XX →L[ℂ] XX).toLinearMap - μ • LinearMap.id)

theorem mem_Eg {μ : ℂ} {w : W} {x : XX} : x ∈ Eg (cs := cs) μ w ↔ LINEZ.gC cs w x = μ • x := by
  unfold Eg; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl

/-- each eigenspace is in an eigenspace of the dimension given by the degrees -/
theorem big (hp : BI cs p d) (μ : ℂ) (w : W) : ∃ g : W, Eg (cs := cs) μ w ≤ Eg (cs := cs) μ g ∧ (Finset.univ.filter fun i => μ ^ d i = 1).card ≤ Module.finrank ℂ (Eg (cs := cs) μ g) := by
  haveI := Fintype.ofFinite W
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun g : W => Eg (cs := cs) μ w ≤ Eg (cs := cs) μ g) (fun g => Module.finrank ℂ (Eg (cs := cs) μ g)) ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hg := (Finset.mem_filter.mp hg).2
  refine ⟨g, hg, ?_⟩
  have h := FUSSFACES.kr (σ := B) (Eg (cs := cs) μ g) (fun i : {i // ¬ μ ^ d i = 1} => p i.1) (fun u : W => Eg (cs := cs) μ u) (fun i z hz => ?_) (fun x hx => ?_) fun u hu => ?_
  · have h3 := Fintype.card_subtype_compl (fun i : Fin (Fintype.card B) => μ ^ d i = 1)
    rw [Fintype.card_fin, Fintype.card_subtype (fun i => μ ^ d i = 1)] at h3
    rw [h3] at h
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin (Fintype.card B))) fun i => μ ^ d i = 1
    rw [Finset.card_univ, Fintype.card_fin] at h4
    omega
  · rw [MvPolynomial.aeval_eq_eval]
    have h1 := inv_gC (hp.1 i.1).2.2 g z
    rw [mem_Eg.1 hz, p_smul hp] at h1
    have h2 : (μ ^ d i.1 - 1) * MvPolynomial.eval z (p i.1) = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 i.2)
  · obtain ⟨u, hu⟩ := orb hp (x := x) (x' := μ • x) fun i => by
      rw [p_smul hp]
      by_cases h1 : μ ^ d i = 1
      · rw [h1, one_mul]
      · have := hx ⟨i, h1⟩; rw [MvPolynomial.aeval_eq_eval] at this
        have h2 : MvPolynomial.eval x (p i) = 0 := this
        rw [h2, mul_zero]
    exact ⟨u, mem_Eg.2 hu⟩
  · have h1 := hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.trans hu⟩)
    exact (Submodule.eq_of_le_of_finrank_le hu h1).ge

/-- an element that is not 1 and fixes a complex point: a root is orthogonal to its fixed points -/
theorem fix_root {w : W} (hw : w ≠ 1) : ∃ (v : W) (i : B), ∀ x : XX, LINEZ.gC cs w x = x → T R (R.f v (av R i)) x = 0 := by
  obtain ⟨β, ⟨v, i, rfl⟩, hβ⟩ := F9.CarterRoot.exists_root_perp_fix' cs w hw
  refine ⟨v, i, fun x hx => ?_⟩
  obtain ⟨a, b, rfl⟩ := x_dec R x
  have h1 : R.f w a = a ∧ R.f w b = b := by
    rw [map_add, map_smul, gC_vec, gC_vec] at hx
    have h2 : ∀ y, ⟪y, R.f w a⟫ = ⟪y, a⟫ ∧ ⟪y, R.f w b⟫ = ⟪y, b⟫ := fun y => by
      have := congrArg (T R y) hx
      rw [T_dec, T_dec] at this
      have e1 := congrArg Complex.re this
      have e2 := congrArg Complex.im this
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at e1 e2
      exact ⟨by linarith, by linarith⟩
    exact ⟨ext_inner_left ℝ fun y => (h2 y).1, ext_inner_left ℝ fun y => (h2 y).2⟩
  have h3 : ∀ a : VV, R.f w a = a → ⟪R.f v (av R i), a⟫ = 0 := fun a ha => by
    obtain ⟨u, rfl⟩ := R.φ.surjective a
    rw [R.apply] at ha
    have := hβ u (R.φ.injective ha)
    rw [av, R.apply, R.inner]; first | exact this | (rw [F16.Glue.geometricForm_comm]; exact this)
  rw [T_dec, h3 a h1.1, h3 b h1.2]; simp

end DegP

end
