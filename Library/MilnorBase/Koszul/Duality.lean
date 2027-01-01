/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Regular sequences of forms of one degree

HAND PROOF. `P = ℂ[X_1, …, X_n]`, and `piece I d` is the image of the forms of degree `d` in `P/I`.
(1) Let `I` be homogeneous, `θ` a form of degree `D` and `I' = I + (θ)`. Taking homogeneous components, the kernel of
`piece I (d+D) → piece I' (d+D)` is the image of the multiplication by `θ`. So
`dim I_(d+D) + dim ker(θ on degree d) = dim I_d + dim I'_(d+D)`, where `I_d` stands for `piece I d`. In degrees less
than `D` the pieces of `I` and `I'` have the same dimension. The form `θ` is not a zero divisor modulo `I` if and only
if all these kernels are `0`.
(2) `reg_change`: let `f` and `g` be sequences of `n` forms of the same degree `D ≥ 1` that generate the same ideal, and
let `f` be regular. Then `g` is regular. By strong induction on `e`, the kernels for `g` in degree `e` are `0` at all
stages: below the degree `e + D` the dimensions of the pieces for `f` and `g` agree at all stages, and in degree `e + D`
the difference at the last stage is the sum of the dimensions of the kernels. It is `0`, because the last ideals agree.
(3) The variables, and their `D`-th powers, are a regular sequence; this is read off from monomials. Linear
combinations of a sequence with matrix coefficients (`comb`) compose as the matrices do.

FIDELITY. This is a support file and it states no printed result of the papers.
-/

namespace FCKOSZ

open MvPolynomial

section Graded

variable {V : Type} [Fintype V] {k : Type} [Field k]

/-- The degree `d` part of the quotient of the polynomial ring by the ideal `I`. -/
noncomputable def piece (I : Ideal (MvPolynomial V k)) (d : ℕ) : Submodule k (MvPolynomial V k ⧸ I) :=
  (homogeneousSubmodule V k d).map (Ideal.Quotient.mkₐ k I).toLinearMap

theorem mem_piece {I : Ideal (MvPolynomial V k)} {d : ℕ} {x : MvPolynomial V k ⧸ I} :
    x ∈ piece I d ↔ ∃ f, f.IsHomogeneous d ∧ Ideal.Quotient.mk I f = x := Iff.rfl

/-- The ideal of the first `i` members of the sequence. -/
noncomputable def Jc {n : ℕ} (f : Fin n → MvPolynomial V k) (i : ℕ) : Ideal (MvPolynomial V k) := Ideal.span {g | ∃ j : Fin n, j.val < i ∧ g = f j}

/-- `f` is a regular sequence: each member is not a zero divisor modulo the members before it. -/
def IsReg {n : ℕ} (f : Fin n → MvPolynomial V k) : Prop := ∀ i : Fin n, ∀ x, f i * x ∈ Jc f i.val → x ∈ Jc f i.val

end Graded

section Comb

variable {n : ℕ}

/-- The sequence `∑_j A i j f_j`. -/
noncomputable def comb (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) : MvPolynomial (Fin n) ℂ := ∑ j, C (A i j) * f j

/-- The substitution `X_i ↦ ∑_j M i j X_j`. -/
noncomputable def sub (M : Matrix (Fin n) (Fin n) ℂ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ := aeval (comb M X)

/-- The action of `g` on the polynomial functions on `ℂ^n`, for a real matrix representation `ρ`: `(g p)(v) = p(g⁻¹ v)`, so
`X_i ↦ ∑_j (ρ g⁻¹) i j X_j`. -/
noncomputable def pact {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (g : G) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  sub ((ρ g⁻¹).map (algebraMap ℝ ℂ))

end Comb

end FCKOSZ

namespace FCKOSZ

open MvPolynomial

section Graded

variable {V : Type} [Fintype V] {k : Type} [Field k]

instance (d : ℕ) : FiniteDimensional k (homogeneousSubmodule V k d) := by
  have : homogeneousSubmodule V k d ≤ restrictTotalDegree V k d := by
    intro f hf
    rw [mem_restrictTotalDegree]
    exact hf.totalDegree_le
  exact Submodule.finiteDimensional_of_le this

instance (I : Ideal (MvPolynomial V k)) (d : ℕ) : FiniteDimensional k (piece I d) := by
  unfold piece; infer_instance

/-- `I` contains the homogeneous components of its elements. -/
def Homog (I : Ideal (MvPolynomial V k)) : Prop := ∀ d : ℕ, ∀ f ∈ I, homogeneousComponent d f ∈ I

theorem comp_mul {D : ℕ} (θ q : MvPolynomial V k) (hθ : θ.IsHomogeneous D) (d : ℕ) :
    homogeneousComponent (d + D) (θ * q) = θ * homogeneousComponent d q := by
  classical
  have h := sum_homogeneousComponent q
  conv_lhs => rw [← h, Finset.mul_sum, map_sum]
  have h2 : ∀ i ∈ Finset.range (q.totalDegree + 1), homogeneousComponent (d + D) (θ * homogeneousComponent i q) =
      if i = d then θ * homogeneousComponent d q else 0 := by
    intro i _
    have h3 : (θ * homogeneousComponent i q).IsHomogeneous (i + D) := by
      rw [add_comm]; exact hθ.mul (homogeneousComponent_isHomogeneous i q)
    rw [homogeneousComponent_of_mem h3]
    by_cases hi : i = d
    · rw [if_pos (by omega), if_pos hi, hi]
    · rw [if_neg (by omega), if_neg hi]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
  by_cases hd : d ∈ Finset.range (q.totalDegree + 1)
  · rw [if_pos hd]
  · rw [if_neg hd, homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hd; omega), mul_zero]

theorem comp_mul_low {D : ℕ} (θ q : MvPolynomial V k) (hθ : θ.IsHomogeneous D) (e : ℕ) (he : e < D) :
    homogeneousComponent e (θ * q) = 0 := by
  have h := sum_homogeneousComponent q
  conv_lhs => rw [← h, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h3 : (θ * homogeneousComponent i q).IsHomogeneous (D + i) := hθ.mul (homogeneousComponent_isHomogeneous i q)
  rw [homogeneousComponent_of_mem h3, if_neg (by omega)]

section Step

variable {I I' : Ideal (MvPolynomial V k)} (hhom : Homog I) {D : ℕ} {θ : MvPolynomial V k} (hθ : θ.IsHomogeneous D)
  (hI' : I' = I ⊔ Ideal.span {θ})

/-- Multiplication by `θ` on the graded parts. -/
noncomputable def mulD (I : Ideal (MvPolynomial V k)) {D : ℕ} {θ : MvPolynomial V k} (hθ : θ.IsHomogeneous D) (d : ℕ) : piece I d →ₗ[k] piece I (d + D) :=
  (LinearMap.mulLeft k (Ideal.Quotient.mk I θ)).restrict (by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    refine mem_piece.2 ⟨θ * f, ?_, map_mul _ _ _⟩
    rw [add_comm]; exact hθ.mul hf)

/-- The projection on the graded parts. -/
noncomputable def proD {I I' : Ideal (MvPolynomial V k)} (hle : I ≤ I') (d : ℕ) : piece I d →ₗ[k] piece I' d :=
  ((Ideal.Quotient.factorₐ k hle).toLinearMap).restrict (by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    exact mem_piece.2 ⟨f, hf, rfl⟩)

theorem proD_surj (hle : I ≤ I') (d : ℕ) : Function.Surjective (proD hle d) := by
  rintro ⟨x, hx⟩
  obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
  exact ⟨⟨Ideal.Quotient.mk I f, mem_piece.2 ⟨f, hf, rfl⟩⟩, rfl⟩

include hhom hθ hI' in
theorem ker_proD (hle : I ≤ I') (d : ℕ) : LinearMap.ker (proD hle (d + D)) = LinearMap.range (mulD I hθ d) := by
  have hθI' : θ ∈ I' := by
    rw [hI']; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self θ)
  apply le_antisymm
  · rintro ⟨x, hx⟩ h0
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    have h1 : Ideal.Quotient.mk I' f = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 h0)
    rw [Ideal.Quotient.eq_zero_iff_mem, hI', Submodule.mem_sup] at h1
    obtain ⟨i, hi, q, hq, hiq⟩ := h1
    obtain ⟨q', rfl⟩ := Ideal.mem_span_singleton.1 hq
    have h2 : homogeneousComponent (d + D) f = f := by
      rw [homogeneousComponent_of_mem hf, if_pos rfl]
    have h3 := comp_mul θ q' hθ d
    have h4 : homogeneousComponent (d + D) i ∈ I := hhom (d + D) i hi
    rw [← hiq, map_add, h3] at h2
    refine ⟨⟨Ideal.Quotient.mk I (homogeneousComponent d q'), mem_piece.2 ⟨_, homogeneousComponent_isHomogeneous d q', rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change Ideal.Quotient.mk I θ * Ideal.Quotient.mk I (homogeneousComponent d q') = Ideal.Quotient.mk I f
    rw [← map_mul, ← hiq, ← h2, map_add, Ideal.Quotient.eq_zero_iff_mem.2 h4, zero_add]
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.mk I' (θ * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (I'.mul_mem_right _ hθI')

include hhom hθ hI' in
theorem proD_inj_low (hle : I ≤ I') (e : ℕ) (he : e < D) : Function.Injective (proD hle e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hx⟩ h0
  obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
  have h1 : Ideal.Quotient.mk I' f = 0 := congrArg Subtype.val h0
  rw [Ideal.Quotient.eq_zero_iff_mem, hI', Submodule.mem_sup] at h1
  obtain ⟨i, hi, q, hq, hiq⟩ := h1
  obtain ⟨q', rfl⟩ := Ideal.mem_span_singleton.1 hq
  have h2 : homogeneousComponent e f = f := by
    rw [homogeneousComponent_of_mem hf, if_pos rfl]
  have h3 := comp_mul_low θ q' hθ e he
  have h4 : homogeneousComponent e i ∈ I := hhom e i hi
  apply Subtype.ext
  change Ideal.Quotient.mk I f = 0
  rw [← h2, ← hiq, map_add, h3, add_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 h4

include hhom hθ hI' in
theorem dim_step (d : ℕ) : Module.finrank k (piece I (d + D)) + Module.finrank k (LinearMap.ker (mulD I hθ d)) =
    Module.finrank k (piece I d) + Module.finrank k (piece I' (d + D)) := by
  have hle : I ≤ I' := hI' ▸ le_sup_left
  have h1 := LinearMap.finrank_range_add_finrank_ker (mulD I hθ d)
  have h2 := LinearMap.finrank_range_add_finrank_ker (proD hle (d + D))
  rw [ker_proD hhom hθ hI' hle d, LinearMap.range_eq_top.2 (proD_surj hle _), finrank_top] at h2
  omega

include hhom hθ hI' in
theorem dim_low (e : ℕ) (he : e < D) : Module.finrank k (piece I e) = Module.finrank k (piece I' e) := by
  have hle : I ≤ I' := hI' ▸ le_sup_left
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ ⟨proD_inj_low hhom hθ hI' hle e he, proD_surj hle e⟩)

theorem ker_of_reg (hreg : ∀ f, θ * f ∈ I → f ∈ I) (d : ℕ) : Module.finrank k (LinearMap.ker (mulD I hθ d)) = 0 := by
  have : LinearMap.ker (mulD I hθ d) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    have h1 : Ideal.Quotient.mk I (θ * f) = 0 := by
      rw [map_mul]; exact congrArg Subtype.val h0
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (hreg f (Ideal.Quotient.eq_zero_iff_mem.1 h1)))
  rw [this, finrank_bot]

include hhom in
theorem reg_of_ker (hk : ∀ d, Module.finrank k (LinearMap.ker (mulD I hθ d)) = 0) : ∀ f, θ * f ∈ I → f ∈ I := by
  intro f hf
  rw [← sum_homogeneousComponent f]
  refine Ideal.sum_mem _ fun d _ => ?_
  have h1 : θ * homogeneousComponent d f ∈ I := by
    rw [← comp_mul θ f hθ d]; exact hhom _ _ hf
  have h2 : (⟨Ideal.Quotient.mk I (homogeneousComponent d f), mem_piece.2 ⟨_, homogeneousComponent_isHomogeneous d f, rfl⟩⟩ : piece I d) ∈
      LinearMap.ker (mulD I hθ d) := by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change Ideal.Quotient.mk I θ * Ideal.Quotient.mk I (homogeneousComponent d f) = 0
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [Submodule.finrank_eq_zero.1 (hk d), Submodule.mem_bot] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val h2)

end Step

variable {n : ℕ} {D : ℕ}

theorem Jc_zero (f : Fin n → MvPolynomial V k) : Jc f 0 = ⊥ := by
  unfold Jc
  rw [Ideal.span_eq_bot]
  rintro _ ⟨j, hj, -⟩; exact absurd hj (Nat.not_lt_zero _)

theorem Jc_succ (f : Fin n → MvPolynomial V k) (i : Fin n) : Jc f (i.val + 1) = Jc f i.val ⊔ Ideal.span {f i} := by
  unfold Jc
  rw [← Ideal.span_union]
  congr 1
  ext g
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact Or.inl ⟨j, h, rfl⟩
    · exact Or.inr (by rw [Fin.ext h]; rfl)
  · rintro (⟨j, hj, rfl⟩ | h)
    · exact ⟨j, by omega, rfl⟩
    · exact ⟨i, by omega, h⟩

theorem homog_sup {I I' : Ideal (MvPolynomial V k)} (h : Homog I) (h' : Homog I') : Homog (I ⊔ I') := by
  intro d f hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  exact Submodule.add_mem_sup (h d a ha) (h' d b hb)

theorem homog_span {θ : MvPolynomial V k} (hθ : θ.IsHomogeneous D) : Homog (Ideal.span {θ}) := by
  intro d f hf
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hf
  by_cases h : d < D
  · rw [comp_mul_low _ _ hθ d h]; exact Ideal.zero_mem _
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
    rw [comp_mul _ _ hθ]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem homog_Jc {f : Fin n → MvPolynomial V k} (hf : ∀ i, (f i).IsHomogeneous D) : ∀ i, i ≤ n → Homog (Jc f i) := by
  intro i
  induction i with
  | zero =>
    intro _ d x hx
    rw [Jc_zero, Ideal.mem_bot] at hx ⊢
    rw [hx, map_zero]
  | succ i ih =>
    intro hi
    rw [Jc_succ f ⟨i, hi⟩]
    exact homog_sup (ih (by omega)) (homog_span (hf _))

/-- A second sequence of forms of the same degree with the same ideal is also regular (Hilbert functions). -/
theorem reg_change (hD : 1 ≤ D) {f g : Fin n → MvPolynomial V k} (hf : ∀ i, (f i).IsHomogeneous D) (hg : ∀ i, (g i).IsHomogeneous D)
    (hfg : Jc f n = Jc g n) (hreg : IsReg f) : IsReg g := by
  let a : ℕ → ℕ → ℕ := fun i d => Module.finrank k (piece (Jc g i) d)
  let b : ℕ → ℕ → ℕ := fun i d => Module.finrank k (piece (Jc f i) d)
  let κ : ℕ → ℕ → ℕ := fun i d => if h : i < n then Module.finrank k (LinearMap.ker (mulD (Jc g i) (hg ⟨i, h⟩) d)) else 0
  have ha : ∀ i, i < n → ∀ d, a i (d + D) + κ i d = a i d + a (i + 1) (d + D) := by
    intro i hi d
    have h := dim_step (homog_Jc hg i hi.le) (hg ⟨i, hi⟩) (Jc_succ g ⟨i, hi⟩) d
    have hκ : κ i d = Module.finrank k (LinearMap.ker (mulD (Jc g i) (hg ⟨i, hi⟩) d)) := dif_pos hi
    rw [hκ]; exact h
  have hb : ∀ i, i < n → ∀ d, b i (d + D) = b i d + b (i + 1) (d + D) := by
    intro i hi d
    have h := dim_step (homog_Jc hf i hi.le) (hf ⟨i, hi⟩) (Jc_succ f ⟨i, hi⟩) d
    rw [ker_of_reg (hf ⟨i, hi⟩) (hreg ⟨i, hi⟩), add_zero] at h
    exact h
  have ha' : ∀ i, i < n → ∀ e, e < D → a i e = a (i + 1) e := fun i hi e he =>
    dim_low (homog_Jc hg i hi.le) (hg ⟨i, hi⟩) (Jc_succ g ⟨i, hi⟩) e he
  have hb' : ∀ i, i < n → ∀ e, e < D → b i e = b (i + 1) e := fun i hi e he =>
    dim_low (homog_Jc hf i hi.le) (hf ⟨i, hi⟩) (Jc_succ f ⟨i, hi⟩) e he
  have h0 : ∀ d, a 0 d = b 0 d := fun d => by
    change Module.finrank k (piece (Jc g 0) d) = Module.finrank k (piece (Jc f 0) d)
    rw [Jc_zero, Jc_zero]
  have hn : ∀ d, a n d = b n d := fun d => by
    change Module.finrank k (piece (Jc g n) d) = Module.finrank k (piece (Jc f n) d)
    rw [hfg]
  have key : ∀ e i, i < n → κ i e = 0 := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      have hA : ∀ i, i ≤ n → ∀ d, d < e + D → a i d = b i d := by
        intro i
        induction i with
        | zero => intro _ d _; exact h0 d
        | succ i ihi =>
          intro hi d hd
          by_cases hdD : d < D
          · rw [← ha' i hi d hdD, ← hb' i hi d hdD]; exact ihi (by omega) d hd
          · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hdD)
            have h1 := ha i hi c
            have h2 := hb i hi c
            have h3 := ih c (by omega) i hi
            have h4 := ihi (by omega) (c + D) hd
            have h5 := ihi (by omega) c (by omega)
            omega
      have hB : ∀ i, i ≤ n → a i (e + D) = b i (e + D) + ∑ j ∈ Finset.range i, κ j e := by
        intro i
        induction i with
        | zero => intro _; rw [Finset.sum_range_zero, add_zero]; exact h0 _
        | succ i ihi =>
          intro hi
          have h1 := ha i hi e
          have h2 := hb i hi e
          have h4 := ihi (by omega)
          have h5 := hA i (by omega) e (by omega)
          rw [Finset.sum_range_succ]
          omega
      have h1 := hB n le_rfl
      rw [hn] at h1
      have h2 : ∑ j ∈ Finset.range n, κ j e = 0 := by omega
      intro i hi
      exact Finset.sum_eq_zero_iff.1 h2 i (Finset.mem_range.2 hi)
  intro i
  refine reg_of_ker (homog_Jc hg i.val i.isLt.le) (hg i) fun d => ?_
  have := key d i.val i.isLt
  rw [show κ i.val d = Module.finrank k (LinearMap.ker (mulD (Jc g i.val) (hg ⟨i.val, i.isLt⟩) d)) from dif_pos i.isLt] at this
  exact this

/-- The coordinates are a regular sequence. -/
theorem reg_X : IsReg (fun i : Fin n => (X i : MvPolynomial (Fin n) k)) := by
  have hJ : ∀ i : ℕ, Jc (fun i : Fin n => (X i : MvPolynomial (Fin n) k)) i = Ideal.span (X '' {j : Fin n | j.val < i}) := by
    intro i
    unfold Jc
    congr 1
    ext g
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  intro i x hx
  rw [hJ, mem_ideal_span_X_image] at hx ⊢
  intro m hm
  have h1 : m + Finsupp.single i 1 ∈ (X i * x : MvPolynomial (Fin n) k).support := by
    rw [mem_support_iff, mul_comm, coeff_mul_X]; exact mem_support_iff.1 hm
  obtain ⟨j, hj, hj'⟩ := hx _ h1
  refine ⟨j, hj, ?_⟩
  have : i ≠ j := by rintro rfl; exact absurd hj (fun h : i.val < i.val => lt_irrefl _ h)
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm this), add_zero] at hj'

end Graded

end FCKOSZ

namespace FCKOSZ

open MvPolynomial

section Comb

variable {n : ℕ}

theorem comb_comb (A B : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) : comb A (comb B f) = comb (A * B) f := by
  funext i
  unfold comb
  simp only [Finset.mul_sum, Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, mul_assoc]

theorem comb_one (f : Fin n → MvPolynomial (Fin n) ℂ) : comb 1 f = f := by
  funext i
  unfold comb
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, C_1, one_mul]
  · intro j _ hj; rw [Matrix.one_apply_ne (Ne.symm hj), C_0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem Jc_range (f : Fin n → MvPolynomial (Fin n) ℂ) : Jc f n = Ideal.span (Set.range f) := by
  unfold Jc
  congr 1
  ext g
  constructor
  · rintro ⟨j, -, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, j.isLt, rfl⟩

end Comb

end FCKOSZ
