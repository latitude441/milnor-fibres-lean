/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.Koszul.Duality
public import Mathlib

@[expose] public section

/-!
# The graded trace of a finite group on a complete intersection

HAND PROOF. (1) A real matrix of finite order has a complex basis of eigenvectors. Its eigenvalues `μ_i` are roots of
unity, and their list is closed under the inverse, because the characteristic polynomial is real (`eigen_data`).
(2) A trace is additive on short exact sequences (`trace_ses`). So, if `f_1, …, f_n` is a regular sequence of forms of
degree `D` that are eigenvectors with the eigenvalues `μ_i`, the trace series of `P/(f)` is `∏ (1 - μ_i X^D)` times that
of the polynomial ring `P` (`gser_reg`). For the coordinates in place of `f` the quotient is `ℂ` and the series is `1`.
Together: `∏ (1 - μ_i X)` times the trace series of `P/(f)` is `∏ (1 - μ_i X^D)` (`molien`). The change to a basis of
eigenvectors keeps the sequence regular by `reg_change`.
(3) For the identity this gives the dimensions of the pieces of `P/(f)`; they are `0` above the degree `n(D - 1)`.
(4) Let `q^(D+1) = 1`, so `q^D = q⁻¹`. Cancel the factors with `μ_i⁻¹ = q`; each gives the value `D`. Each other factor
gives `-1/(q μ_i)` (`eval_lemma`). So `q^n det(g) ∑_d tr_d(g) q^d = (-1)^n (-D)^(dim ker(g - q))` (`koszulP`).

FIDELITY. This is a support file and it states no printed result of the papers. The group is any finite group with a real
representation, `D ≥ 1` is any degree, and it is a hypothesis that the `f_i` span a copy of the coordinate representation.
-/

namespace FCKOSZ

open MvPolynomial

section Graded

variable {V : Type} [Fintype V] {k : Type} [Field k]

/-- `φ` keeps the degree. -/
def Graded (φ : MvPolynomial V k →ₐ[k] MvPolynomial V k) : Prop := ∀ d f, f.IsHomogeneous d → (φ f).IsHomogeneous d

/-- The map that `φ` gives on the quotient by a stable ideal. -/
noncomputable def act (φ : MvPolynomial V k →ₐ[k] MvPolynomial V k) (I : Ideal (MvPolynomial V k)) (h : I ≤ I.comap φ) :
    (MvPolynomial V k ⧸ I) →ₐ[k] (MvPolynomial V k ⧸ I) := Ideal.quotientMapₐ I φ h

theorem act_piece {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} (hφ : Graded φ) (I : Ideal (MvPolynomial V k)) (h : I ≤ I.comap φ) (d : ℕ) :
    ∀ x ∈ piece I d, (act φ I h).toLinearMap x ∈ piece I d := by
  intro x hx
  obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
  exact mem_piece.2 ⟨φ f, hφ d f hf, rfl⟩

/-- The trace of `φ` on the degree `d` part of the quotient. -/
noncomputable def gtr {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} (hφ : Graded φ) (I : Ideal (MvPolynomial V k)) (h : I ≤ I.comap φ) (d : ℕ) : k :=
  LinearMap.trace k (piece I d) ((act φ I h).toLinearMap.restrict (act_piece hφ I h d))

end Graded

section Comb

variable {n : ℕ}

theorem comb_homog {D : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : ∀ i, (f i).IsHomogeneous D) (i : Fin n) :
    (comb A f i).IsHomogeneous D := by
  unfold comb
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  have := (isHomogeneous_C (Fin n) (A i j)).mul (hf j)
  rwa [zero_add] at this

theorem sub_graded (M : Matrix (Fin n) (Fin n) ℂ) : Graded (sub M) := by
  intro d f hf
  have := hf.aeval (comb M X) (comb_homog M fun i => isHomogeneous_X ℂ i)
  rwa [one_mul] at this

theorem pact_graded {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (g : G) : Graded (pact ρ g) := sub_graded _

/-- The forms `f_i` span a copy of the space of the coordinates `X_i`, as representations of `G`: some invertible combination `F_i = ∑_j S i j f_j`
transforms in the same way as `X_i`. -/
def IsDual {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ S : Matrix (Fin n) (Fin n) ℂ, IsUnit S.det ∧ ∀ g i, pact ρ g (comb S f i) = comb ((ρ g⁻¹).map (algebraMap ℝ ℂ)) (comb S f) i

end Comb

/-- The identity of Theorem 2.4, for every finite group `G` with a real representation `ρ` on `ℝ^n` and every degree `D ≥ 1`. The source has
a reflection group `W` and `D = m h + 1`, so `q^(m h + 2) = 1`. -/
def KOSZUL : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (D : ℕ), 1 ≤ D →
    ∀ f : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous D) → IsReg f → IsDual ρ f →
      (∀ d, n * (D - 1) < d → piece (Ideal.span (Set.range f)) d = ⊥) ∧
      ∃ h : ∀ g, Ideal.span (Set.range f) ≤ (Ideal.span (Set.range f)).comap (pact ρ g), ∀ g, ∀ q : ℂ, q ^ (D + 1) = 1 →
        q ^ n * ((ρ g).det : ℂ) * ∑ d ∈ Finset.range (n * (D - 1) + 1), gtr (pact_graded ρ g) _ (h g) d * q ^ d =
          (-1) ^ n * (-(D : ℂ)) ^ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' ((ρ g).map (algebraMap ℝ ℂ) - q • (1 : Matrix (Fin n) (Fin n) ℂ))))

end FCKOSZ

namespace FCKOSZ

open Matrix

theorem exists_eigenbasis {N : ℕ} (T : Module.End ℂ (Fin N → ℂ)) (m : ℕ) (hm : 0 < m) (hT : T ^ m = 1) :
    ∃ (b : Module.Basis (Fin N) ℂ (Fin N → ℂ)) (l : Fin N → ℂ), (∀ i, T (b i) = l i • b i) ∧ ∀ i, l i ^ m = 1 := by
  have hsq : Squarefree (Polynomial.X ^ m - 1 : Polynomial ℂ) := by
    apply Polynomial.Separable.squarefree
    have := Polynomial.separable_X_pow_sub_C (F := ℂ) (n := m) 1 (by exact_mod_cast hm.ne') one_ne_zero
    rwa [Polynomial.C_1] at this
  have hss : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq (by simp [hT])
  have htop : ⨆ μ : ℂ, T.eigenspace μ = ⊤ := by
    have h1 := Module.End.iSup_maxGenEigenspace_eq_top T
    rw [← h1]
    refine iSup_congr fun μ => ?_
    exact (hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace μ).symm
  have hspan : ⊤ ≤ Submodule.span ℂ {v : Fin N → ℂ | ∃ μ : ℂ, T v = μ • v} := by
    rw [← htop]
    refine iSup_le fun μ v hv => Submodule.subset_span ⟨μ, Module.End.mem_eigenspace_iff.1 hv⟩
  let b0 := Module.Basis.ofSpan hspan
  have hb0 : ∀ i, ∃ μ : ℂ, T (b0 i) = μ • b0 i := by
    intro i
    exact Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
  haveI : Fintype ((linearIndepOn_empty ℂ id).extend (Set.empty_subset {v : Fin N → ℂ | ∃ μ : ℂ, T v = μ • v})) :=
    FiniteDimensional.fintypeBasisIndex b0
  have hcard : Fintype.card ((linearIndepOn_empty ℂ id).extend (Set.empty_subset {v : Fin N → ℂ | ∃ μ : ℂ, T v = μ • v})) = N := by
    rw [← Module.finrank_eq_card_basis b0, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let b := b0.reindex (Fintype.equivFinOfCardEq hcard)
  have hb : ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
    intro i
    rw [Module.Basis.reindex_apply]
    exact hb0 _
  choose l hl using hb
  refine ⟨b, l, hl, fun i => ?_⟩
  have h1 : ∀ j : ℕ, (T ^ j) (b i) = l i ^ j • b i := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, one_smul]; rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hl, smul_smul, pow_succ]
  have h2 := h1 m
  rw [hT] at h2
  have h3 : (l i ^ m - 1) • b i = 0 := by rw [sub_smul, ← h2, one_smul]; exact sub_self _
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 (b.ne_zero i)

/-- A real matrix of finite order: a complex eigenbasis for the rows, and the symmetry of the eigenvalues. -/
theorem eigen_data {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) (hm : 0 < m) (hS : S ^ m = 1) :
    ∃ (Q : Matrix (Fin N) (Fin N) ℂ) (l : Fin N → ℂ), IsUnit Q.det ∧
      Q * S.map (algebraMap ℝ ℂ) = diagonal l * Q ∧ (∀ i, l i ^ m = 1) ∧
      (∀ z : ℂ, ∏ i, (z - (l i)⁻¹) = ∏ i, (z - l i)) ∧
      ((Finset.univ.filter fun i => l i = 1).card : ℂ) * m = ((∑ j ∈ Finset.range m, (S ^ j).trace : ℝ) : ℂ) := by
  set Sc := S.map (algebraMap ℝ ℂ) with hSc
  have hpow : ∀ j : ℕ, (S ^ j).map (algebraMap ℝ ℂ) = Sc ^ j := fun j => Matrix.map_pow S (algebraMap ℝ ℂ) j
  have hScm : Sc ^ m = 1 := by
    rw [← hpow, hS]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hT : (Matrix.toLinAlgEquiv' Scᵀ) ^ m = 1 := by
    rw [← map_pow, ← Matrix.transpose_pow, hScm, Matrix.transpose_one, map_one]
  obtain ⟨b, l, hb, hl⟩ := exists_eigenbasis (Matrix.toLinAlgEquiv' Scᵀ) m hm hT
  let Q : Matrix (Fin N) (Fin N) ℂ := fun i j => b i j
  have hQ : IsUnit Q.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.1 b.linearIndependent
  have hQS : Q * Sc = diagonal l * Q := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    have h1 := congrFun (hb i) j
    rw [Pi.smul_apply, smul_eq_mul] at h1
    change _ = l i * b i j
    rw [← h1]
    change _ = (Scᵀ *ᵥ (b i)) j
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hdet : ∀ z : ℂ, (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Sc).det = ∏ i, (z - l i) := by
    intro z
    have h1 : Q * (z • (1 : Matrix (Fin N) (Fin N) ℂ) - Sc) = diagonal (fun i => z - l i) * Q := by
      rw [mul_sub, hQS, mul_smul_comm, mul_one]
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, smul_eq_mul, sub_mul]
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h2
    exact mul_right_cancel₀ hQ.ne_zero h2
  refine ⟨Q, l, hQ, hQS, hl, fun z => ?_, ?_⟩
  · have hinv : ∀ i, (l i)⁻¹ = (starRingEnd ℂ) (l i) := by
      intro i
      exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one (hl i) hm.ne')
    have h1 := congrArg (starRingEnd ℂ) (hdet ((starRingEnd ℂ) z))
    rw [map_prod, RingHom.map_det] at h1
    simp only [map_sub, Complex.conj_conj] at h1
    simp only [hinv]
    rw [← h1, ← hdet z]
    congr 1
    ext i j
    change (starRingEnd ℂ) ((starRingEnd ℂ) z * (1 : Matrix (Fin N) (Fin N) ℂ) i j) - (starRingEnd ℂ) ((S i j : ℝ) : ℂ) =
      z * (1 : Matrix (Fin N) (Fin N) ℂ) i j - ((S i j : ℝ) : ℂ)
    rw [map_mul, Complex.conj_conj, Complex.conj_ofReal, Matrix.one_apply]
    congr 2
    split_ifs <;> simp
  · have htr : ∀ j : ℕ, (((S ^ j).trace : ℝ) : ℂ) = ∑ i, l i ^ j := by
      intro j
      have h1 : (((S ^ j).trace : ℝ) : ℂ) = (Sc ^ j).trace := by
        rw [← hpow, Matrix.trace, Matrix.trace, Complex.ofReal_sum]
        rfl
      have h2 : Q * Sc ^ j = diagonal (fun i => l i ^ j) * Q := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, ← mul_assoc, ih ?_, mul_assoc, hQS, ← mul_assoc, Matrix.diagonal_mul_diagonal]
          · simp only [pow_succ]
          · rw [← hpow, Matrix.trace, Matrix.trace, Complex.ofReal_sum]; rfl
      have h3 : Sc ^ j = Q⁻¹ * (diagonal (fun i => l i ^ j) * Q) := by
        rw [← h2, ← mul_assoc, Matrix.nonsing_inv_mul _ hQ, one_mul]
      rw [h1, h3, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hQ, mul_one, Matrix.trace_diagonal]
    rw [Complex.ofReal_sum]
    simp only [htr]
    rw [Finset.sum_comm, ← Finset.sum_boole, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l i = 1
    · rw [if_pos hi, hi]; simp
    · rw [if_neg hi, zero_mul]
      have := geom_sum_mul (l i) m
      rw [hl i, sub_self] at this
      exact ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hi)).symm

end FCKOSZ

namespace FCKOSZ

open MvPolynomial

/-- The trace is additive on a short exact sequence, with a scalar on the first map. -/
theorem trace_ses {k X Y Z : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [FiniteDimensional k X] [FiniteDimensional k Y] [FiniteDimensional k Z]
    (f : X →ₗ[k] Y) (p : Y →ₗ[k] Z) (hf : Function.Injective f) (hp : Function.Surjective p)
    (hfp : LinearMap.ker p = LinearMap.range f) (a : X →ₗ[k] X) (b : Y →ₗ[k] Y) (c : Z →ₗ[k] Z) (μ : k)
    (h1 : ∀ x, b (f x) = μ • f (a x)) (h2 : ∀ y, p (b y) = c (p y)) :
    LinearMap.trace k Y b = μ * LinearMap.trace k X a + LinearMap.trace k Z c := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hps : ∀ z, p (s z) = z := fun z => LinearMap.congr_fun hs z
  have hrf : ∀ x, r (f x) = x := fun x => LinearMap.congr_fun hr x
  have hpf : ∀ x, p (f x) = 0 := fun x => by
    rw [← LinearMap.mem_ker, hfp]; exact ⟨x, rfl⟩
  let r' : Y →ₗ[k] X := r ∘ₗ (LinearMap.id - s ∘ₗ p)
  have hr' : ∀ y, f (r' y) + s (p y) = y := by
    intro y
    have : y - s (p y) ∈ LinearMap.range f := by
      rw [← hfp, LinearMap.mem_ker, map_sub, hps, sub_self]
    obtain ⟨x, hx⟩ := this
    have : r' y = x := by
      change r (y - s (p y)) = x
      rw [← hx, hrf]
    rw [this, hx, sub_add_cancel]
  have hr'f : ∀ x, r' (f x) = x := by
    intro x
    change r (f x - s (p (f x))) = x
    rw [hpf, map_zero, sub_zero, hrf]
  have hb : b = (b ∘ₗ f) ∘ₗ r' + (b ∘ₗ s) ∘ₗ p := by
    ext y
    change b y = b (f (r' y)) + b (s (p y))
    rw [← map_add, hr']
  have e1 : LinearMap.trace k Y ((b ∘ₗ f) ∘ₗ r') = μ * LinearMap.trace k X a := by
    rw [LinearMap.trace_comp_comm' r' (b ∘ₗ f), ← smul_eq_mul, ← map_smul]
    congr 1
    ext x
    change r' (b (f x)) = μ • a x
    rw [h1, map_smul, hr'f]
  have e2 : LinearMap.trace k Y ((b ∘ₗ s) ∘ₗ p) = LinearMap.trace k Z c := by
    rw [LinearMap.trace_comp_comm' p (b ∘ₗ s)]
    congr 1
    ext z
    change p (b (s z)) = c z
    rw [h2, hps]
  rw [hb, map_add, e1, e2]

section Graded

variable {V : Type} [Fintype V] {k : Type} [Field k]

theorem smk (I : Ideal (MvPolynomial V k)) (a : k) (x : MvPolynomial V k ⧸ I) : a • x = Ideal.Quotient.mk I (C a) * x := Algebra.smul_def a x

section Step

variable {I I' : Ideal (MvPolynomial V k)} (hhom : Homog I) {D : ℕ} {θ : MvPolynomial V k} (hθ : θ.IsHomogeneous D)
  (hI' : I' = I ⊔ Ideal.span {θ})

include hhom hθ hI' in
theorem gtr_step {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} (hφ : Graded φ) (h : I ≤ I.comap φ) (h' : I' ≤ I'.comap φ) (μ : k)
    (hμ : φ θ = C μ * θ) (hreg : ∀ f, θ * f ∈ I → f ∈ I) (d : ℕ) :
    gtr hφ I h (d + D) = μ * gtr hφ I h d + gtr hφ I' h' (d + D) := by
  have hle : I ≤ I' := hI' ▸ le_sup_left
  refine trace_ses (mulD I hθ d) (proD hle (d + D)) ?_ (proD_surj hle _) (ker_proD hhom hθ hI' hle d) _ _ _ μ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h0
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    have h1 : Ideal.Quotient.mk I (θ * f) = 0 := by
      rw [map_mul]; exact congrArg Subtype.val h0
    exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 (hreg f (Ideal.Quotient.eq_zero_iff_mem.1 h1)))
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    apply Subtype.ext
    change Ideal.Quotient.mk I (φ (θ * f)) = μ • (Ideal.Quotient.mk I θ * Ideal.Quotient.mk I (φ f))
    rw [map_mul φ, hμ, mul_assoc, map_mul (Ideal.Quotient.mk I) (C μ), ← map_mul (Ideal.Quotient.mk I) θ]
    exact (Algebra.smul_def μ (Ideal.Quotient.mk I (θ * φ f))).symm
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
    rfl

include hhom hθ hI' in
theorem gtr_low {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} (hφ : Graded φ) (h : I ≤ I.comap φ) (h' : I' ≤ I'.comap φ)
    (e : ℕ) (he : e < D) : gtr hφ I h e = gtr hφ I' h' e := by
  have hle : I ≤ I' := hI' ▸ le_sup_left
  have hz := trace_ses (X := (⊥ : Submodule k (MvPolynomial V k ⧸ I))) (0 : _ →ₗ[k] piece I e) (proD hle e)
    (fun a b _ => Subsingleton.elim a b) (proD_surj hle e)
    (by rw [LinearMap.range_zero]; exact LinearMap.ker_eq_bot.2 (proD_inj_low hhom hθ hI' hle e he)) 0
    ((act φ I h).toLinearMap.restrict (act_piece hφ I h e)) ((act φ I' h').toLinearMap.restrict (act_piece hφ I' h' e)) 0
    (fun x => by rw [LinearMap.zero_apply, map_zero, zero_smul]) (by
      rintro ⟨x, hx⟩
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      rfl)
  unfold gtr
  rw [hz, zero_mul, zero_add]

end Step

variable {n : ℕ} {D : ℕ}

/-- The graded trace as a power series. -/
noncomputable def gser {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} (hφ : Graded φ) (I : Ideal (MvPolynomial V k)) (h : I ≤ I.comap φ) :
    PowerSeries k := PowerSeries.mk (gtr hφ I h)

theorem stable_Jc {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} {f : Fin n → MvPolynomial V k} {μ : Fin n → k}
    (hμ : ∀ i, φ (f i) = C (μ i) * f i) (i : ℕ) : Jc f i ≤ (Jc f i).comap φ := by
  conv_lhs => unfold Jc
  rw [Ideal.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, hμ]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)

/-- The series of traces of the quotient by a regular sequence of eigenvectors. -/
theorem gser_reg (hD : 1 ≤ D) {φ : MvPolynomial V k →ₐ[k] MvPolynomial V k} (hφ : Graded φ) {f : Fin n → MvPolynomial V k}
    (hf : ∀ i, (f i).IsHomogeneous D) (hreg : IsReg f) {μ : Fin n → k} (hμ : ∀ i, φ (f i) = C (μ i) * f i)
    (h0 : (⊥ : Ideal (MvPolynomial V k)) ≤ (⊥ : Ideal (MvPolynomial V k)).comap φ) (h : Jc f n ≤ (Jc f n).comap φ) :
    gser hφ (Jc f n) h = (∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ D)) * gser hφ ⊥ h0 := by
  have key : ∀ i (hi : i ≤ n), gser hφ (Jc f i) (stable_Jc hμ i) =
      (∏ j : Fin i, (1 - PowerSeries.C (μ (Fin.castLE hi j)) * PowerSeries.X ^ D)) * gser hφ ⊥ h0 := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Fin.prod_univ_zero, one_mul]
      have : ∀ I : Ideal (MvPolynomial V k), I = ⊥ → ∀ h1 : I ≤ I.comap φ, gser hφ I h1 = gser hφ ⊥ h0 := by
        rintro _ rfl _; rfl
      exact this _ (Jc_zero f) _
    | succ i ih =>
      intro hi
      rw [Fin.prod_univ_castSucc]
      have h1 := ih (by omega)
      have h2 : gser hφ (Jc f (i + 1)) (stable_Jc hμ (i + 1)) =
          (1 - PowerSeries.C (μ ⟨i, hi⟩) * PowerSeries.X ^ D) * gser hφ (Jc f i) (stable_Jc hμ i) := by
        ext d
        unfold gser
        rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
        by_cases hd : d < D
        · rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero, sub_zero]
          exact (gtr_low (homog_Jc hf i (by omega)) (hf ⟨i, hi⟩) (Jc_succ f ⟨i, hi⟩) hφ _ _ d hd).symm
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hd)
          rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk,
            gtr_step (homog_Jc hf i (by omega)) (hf ⟨i, hi⟩) (Jc_succ f ⟨i, hi⟩) hφ (stable_Jc hμ i) (stable_Jc hμ (i + 1)) (μ ⟨i, hi⟩)
              (hμ _) (hreg ⟨i, hi⟩) c]
          ring
      rw [h2, h1]
      have e : ∀ j : Fin i, Fin.castLE hi (Fin.castSucc j) = Fin.castLE (by omega : i ≤ n) j := fun j => rfl
      simp only [e]
      rw [show Fin.castLE hi (Fin.last i) = ⟨i, hi⟩ from rfl]
      ring
  exact key n le_rfl

end Graded

end FCKOSZ

namespace FCKOSZ

open MvPolynomial

theorem eval_lemma {n D : ℕ} (hD : 1 ≤ D) (μ : Fin n → ℂ) (h0 : ∀ i, μ i ≠ 0) (hsym : ∀ z : ℂ, ∏ i, (z - (μ i)⁻¹) = ∏ i, (z - μ i))
    (P : Polynomial ℂ)
    (hP : (∏ i, (1 - Polynomial.C (μ i) * Polynomial.X)) * P = ∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ D))
    (q : ℂ) (hq : q ^ (D + 1) = 1) :
    q ^ n * (∏ i, μ i) * P.eval q = (-1) ^ n * (-(D : ℂ)) ^ (Finset.univ.filter fun i => (μ i)⁻¹ = q).card := by
  classical
  have hq0 : q ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hq; exact zero_ne_one hq
  have hqD : q ^ D = q⁻¹ := by rw [pow_succ] at hq; exact eq_inv_of_mul_eq_one_left hq
  set S : Finset (Fin n) := Finset.univ.filter fun i => (μ i)⁻¹ = q with hS
  have hSi : ∀ i ∈ S, μ i = q⁻¹ := fun i hi => by rw [← (Finset.mem_filter.1 hi).2, inv_inv]
  let L : Polynomial ℂ := ∏ i ∈ S, (1 - Polynomial.C (μ i) * Polynomial.X)
  let A : Polynomial ℂ := ∏ i ∈ Sᶜ, (1 - Polynomial.C (μ i) * Polynomial.X)
  let B : Polynomial ℂ := ∏ i ∈ Sᶜ, (1 - Polynomial.C (μ i)⁻¹ * Polynomial.X ^ D)
  let G : Polynomial ℂ := ∏ i ∈ S, ∑ j ∈ Finset.range D, (Polynomial.C (μ i) * Polynomial.X) ^ j
  have hLG : L * G = ∏ i ∈ S, (1 - Polynomial.C (μ i)⁻¹ * Polynomial.X ^ D) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [mul_neg_geom_sum, mul_pow, ← Polynomial.C_pow]
    congr 3
    rw [hSi i hi, inv_pow, hqD]
  have hinv : (∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ D) : Polynomial ℂ) = ∏ i, (1 - Polynomial.C (μ i)⁻¹ * Polynomial.X ^ D) := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_prod, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases ht : t ^ D = 0
    · rw [ht]; simp
    · have h1 : ∀ x : ℂ, 1 - x * t ^ D = t ^ D * ((t ^ D)⁻¹ - x) := fun x => by rw [mul_sub, mul_inv_cancel₀ ht, mul_comm x]
      simp only [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hsym]
  have h1 : L * (A * P) = L * (G * B) := by
    have e1 : L * A = ∏ i, (1 - Polynomial.C (μ i) * Polynomial.X) := Finset.prod_mul_prod_compl _ _
    have e2 : L * G * B = ∏ i, (1 - Polynomial.C (μ i)⁻¹ * Polynomial.X ^ D) := by rw [hLG]; exact Finset.prod_mul_prod_compl _ _
    rw [← mul_assoc, e1, hP, hinv, ← e2, mul_assoc]
  have hL : L ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    rw [Polynomial.eval_prod] at this
    simp at this
  have h2 := congrArg (Polynomial.eval q) (mul_left_cancel₀ hL h1)
  rw [Polynomial.eval_mul, Polynomial.eval_mul] at h2
  have hG : G.eval q = (D : ℂ) ^ S.card := by
    rw [Polynomial.eval_prod, Finset.prod_congr rfl (g := fun _ => (D : ℂ)), Finset.prod_const]
    intro i hi
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hSi i hi, inv_mul_cancel₀ hq0]; simp
  have hne : ∀ i ∈ Sᶜ, 1 - μ i * q ≠ 0 := by
    intro i hi h
    rw [Finset.mem_compl] at hi
    apply hi
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, inv_eq_of_mul_eq_one_right (sub_eq_zero.1 h).symm⟩
  have hB : B.eval q * ∏ i ∈ Sᶜ, (q * μ i) = (-1) ^ Sᶜ.card * A.eval q := by
    rw [Polynomial.eval_prod, Polynomial.eval_prod, ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hqD]
    have := h0 i
    field_simp
    ring
  have hA : A.eval q ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact hne i hi
  have hall : q ^ n * ∏ i, μ i = ∏ i ∈ Sᶜ, (q * μ i) := by
    have e1 : q ^ n * ∏ i, μ i = ∏ i, (q * μ i) := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e1, ← Finset.prod_mul_prod_compl S, Finset.prod_eq_one (s := S), one_mul]
    intro i hi
    rw [hSi i hi, mul_inv_cancel₀ hq0]
  rw [hall]
  have h3 : A.eval q * ((∏ i ∈ Sᶜ, (q * μ i)) * P.eval q) = A.eval q * ((-1) ^ Sᶜ.card * (D : ℂ) ^ S.card) := by
    calc A.eval q * ((∏ i ∈ Sᶜ, (q * μ i)) * P.eval q) = (A.eval q * P.eval q) * ∏ i ∈ Sᶜ, (q * μ i) := by ring
      _ = (G.eval q * B.eval q) * ∏ i ∈ Sᶜ, (q * μ i) := by rw [h2]
      _ = G.eval q * (B.eval q * ∏ i ∈ Sᶜ, (q * μ i)) := by ring
      _ = _ := by rw [hB, hG]; ring
  rw [mul_left_cancel₀ hA h3]
  have hc : Sᶜ.card + S.card = n := by rw [Finset.card_compl_add_card, Fintype.card_fin]
  have h4 : ((-1 : ℂ)) ^ n = (-1) ^ Sᶜ.card * (-1) ^ S.card := by rw [← pow_add, hc]
  rw [h4, neg_pow (D : ℂ), mul_assoc, ← mul_assoc ((-1 : ℂ) ^ S.card), ← mul_pow]
  norm_num

section Comb

variable {n : ℕ}

theorem comb_diag (μ : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    comb (Matrix.diagonal μ * A) f i = C (μ i) * comb A f i := by
  unfold comb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diagonal_mul, map_mul, mul_assoc]

theorem map_comb (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    φ (comb A f i) = comb A (fun j => φ (f j)) i := by
  unfold comb
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul]
  congr 1
  exact φ.commutes _

theorem Jc_comb_le (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) : Jc (comb A f) n ≤ Jc f n := by
  rw [Jc_range, Jc_range, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem Jc_comb {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det) (f : Fin n → MvPolynomial (Fin n) ℂ) : Jc f n = Jc (comb A f) n := by
  apply le_antisymm _ (Jc_comb_le A f)
  have h : comb A⁻¹ (comb A f) = f := by rw [comb_comb, Matrix.nonsing_inv_mul _ hA, comb_one]
  conv_lhs => rw [← h]
  exact Jc_comb_le _ _

theorem stable_bot (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) : (⊥ : Ideal (MvPolynomial (Fin n) ℂ)) ≤ (⊥ : Ideal (MvPolynomial (Fin n) ℂ)).comap φ := bot_le

theorem mem_maxI {d : ℕ} (hd : 0 < d) {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous d) : f ∈ Jc (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ)) n := by
  have h : Jc (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ)) n = Ideal.span (X '' Set.univ) := by rw [Jc_range, Set.image_univ]
  rw [h, mem_ideal_span_X_image]
  intro m hm
  have h1 := hf (mem_support_iff.1 hm)
  by_contra h2
  push_neg at h2
  have : m = 0 := by ext i; exact h2 i trivial
  rw [this, map_zero] at h1
  omega

/-- The trace series of the residue field is 1. -/
theorem gser_max (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (hφ : Graded φ) (I : Ideal (MvPolynomial (Fin n) ℂ))
    (hI : I = Jc (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ)) n) (h : I ≤ I.comap φ) : gser hφ I h = 1 := by
  ext d
  unfold gser
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd
    rw [if_pos rfl]
    have h1 : (Ideal.Quotient.mk I) 1 ∈ piece I 0 := mem_piece.2 ⟨1, isHomogeneous_one _ _, rfl⟩
    let u : piece I 0 := ⟨_, h1⟩
    have hu : u ≠ 0 := by
      intro h2
      have h3 : (1 : MvPolynomial (Fin n) ℂ) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val h2)
      have h4 : I ≤ RingHom.ker (constantCoeff : MvPolynomial (Fin n) ℂ →+* ℂ) := by
        rw [hI, Jc_range, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact constantCoeff_X ℂ i
      have h5 := h4 h3
      rw [RingHom.mem_ker, map_one] at h5
      exact one_ne_zero h5
    have hall : ∀ x : piece I 0, ∃ a : ℂ, a • u = x := by
      rintro ⟨x, hx⟩
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      have h2 : f = C (f.coeff 0) := by
        have h3 := homogeneousComponent_of_mem (m := 0) hf
        rw [if_pos rfl, homogeneousComponent_zero] at h3
        exact h3.symm
      refine ⟨f.coeff 0, Subtype.ext ?_⟩
      have h3 : (f.coeff 0) • Ideal.Quotient.mk I 1 = Ideal.Quotient.mk I (C (f.coeff 0)) * Ideal.Quotient.mk I 1 := smk I _ _
      change (f.coeff 0) • Ideal.Quotient.mk I 1 = Ideal.Quotient.mk I f
      rw [h3, ← map_mul, mul_one, ← h2]
    have hfin : Module.finrank ℂ (piece I 0) = 1 := finrank_eq_one u hu hall
    have hid : (act φ I h).toLinearMap.restrict (act_piece hφ I h 0) = LinearMap.id := by
      ext x
      obtain ⟨a, rfl⟩ := hall x
      rw [map_smul]
      have : (act φ I h).toLinearMap.restrict (act_piece hφ I h 0) u = u := by
        apply Subtype.ext
        change act φ I h (Ideal.Quotient.mk _ 1) = Ideal.Quotient.mk _ 1
        rw [map_one, map_one]
      rw [this]; rfl
    unfold gtr
    rw [hid, LinearMap.trace_id, hfin, Nat.cast_one]
  · rw [if_neg hd]
    have h1 : (act φ I h).toLinearMap.restrict (act_piece hφ I h d) = 0 := by
      ext ⟨x, hx⟩
      obtain ⟨f, hf, rfl⟩ := mem_piece.1 hx
      change Ideal.Quotient.mk I (φ f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, hI]
      exact mem_maxI (Nat.pos_of_ne_zero hd) (hφ d f hf)
    unfold gtr
    rw [h1, map_zero]

theorem gser_congr {φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ} (hφ : Graded φ) {I I' : Ideal (MvPolynomial (Fin n) ℂ)} (e : I = I')
    (h : I ≤ I.comap φ) (h' : I' ≤ I'.comap φ) : gser hφ I h = gser hφ I' h' := by subst e; rfl

/-- The Molien form of the trace series. -/
theorem molien {D : ℕ} (hD : 1 ≤ D) (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (hφ : Graded φ) (M S Q : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hX : ∀ i, φ (X i) = comb M X i) (hQ : IsUnit Q.det) (hQM : Q * M = Matrix.diagonal μ * Q) (hS : IsUnit S.det) {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hf : ∀ i, (f i).IsHomogeneous D) (hreg : IsReg f) (hfS : ∀ i, φ (comb S f i) = comb M (comb S f) i)
    (h : Ideal.span (Set.range f) ≤ (Ideal.span (Set.range f)).comap φ) :
    (∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X)) * gser hφ _ h = ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ D) := by
  have hθ : ∀ i, φ (comb Q X i) = C (μ i) * comb Q X i := by
    intro i
    rw [map_comb, show (fun j => φ (X j)) = comb M X from funext hX, comb_comb, hQM, comb_diag]
  have hθhom : ∀ i, (comb Q (X : Fin n → MvPolynomial (Fin n) ℂ) i).IsHomogeneous 1 := comb_homog Q fun i => isHomogeneous_X ℂ i
  have hθreg : IsReg (comb Q (X : Fin n → MvPolynomial (Fin n) ℂ)) := reg_change le_rfl (fun i => isHomogeneous_X ℂ i) hθhom (Jc_comb hQ X) reg_X
  have h1 := gser_reg le_rfl hφ hθhom hθreg hθ (stable_bot φ) (stable_Jc hθ n)
  rw [gser_max φ hφ _ (Jc_comb hQ X).symm] at h1
  have hF : ∀ i, φ (comb Q (comb S f) i) = C (μ i) * comb Q (comb S f) i := by
    intro i
    rw [map_comb, show (fun j => φ (comb S f j)) = comb M (comb S f) from funext hfS, comb_comb Q M, hQM, comb_diag]
  have hFhom : ∀ i, (comb Q (comb S f) i).IsHomogeneous D := comb_homog Q (comb_homog S hf)
  have hFJ : Jc f n = Jc (comb Q (comb S f)) n := (Jc_comb hS f).trans (Jc_comb hQ _)
  have hFreg : IsReg (comb Q (comb S f)) := reg_change hD hf hFhom hFJ hreg
  have h2 := gser_reg hD hφ hFhom hFreg hF (stable_bot φ) (stable_Jc hF n)
  rw [gser_congr hφ ((Jc_range f).symm.trans hFJ) h (stable_Jc hF n), h2]
  simp only [pow_one] at h1
  rw [mul_left_comm, ← h1, mul_one]

end Comb

end FCKOSZ

namespace FCKOSZ

open MvPolynomial

section Main

variable {n : ℕ}

theorem pact_X {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (g : G) (i : Fin n) : pact ρ g (X i) = comb ((ρ g⁻¹).map (algebraMap ℝ ℂ)) X i :=
  aeval_X _ i

theorem reg_pow (D : ℕ) : IsReg (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ) ^ D) := by
  have hJ : ∀ i : ℕ, Jc (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ) ^ D) i =
      Ideal.span ((fun s => monomial s (1 : ℂ)) '' {s | ∃ j : Fin n, j.val < i ∧ s = Finsupp.single j D}) := by
    intro i
    unfold Jc
    congr 1
    ext g
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, (X_pow_eq_monomial).symm⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, (X_pow_eq_monomial).symm⟩
  intro i x hx
  rw [hJ, mem_ideal_span_monomial_image] at hx ⊢
  intro m hm
  have h1 : Finsupp.single i D + m ∈ (X i ^ D * x : MvPolynomial (Fin n) ℂ).support := by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]; exact mem_support_iff.1 hm
  obtain ⟨_, ⟨j, hj, rfl⟩, hj'⟩ := hx _ h1
  refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
  have hne : i ≠ j := by rintro rfl; exact absurd hj (fun h : i.val < i.val => lt_irrefl _ h)
  rw [Finsupp.single_le_iff] at hj' ⊢
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hne), zero_add] at hj'

theorem ker_dim (A Q : Matrix (Fin n) (Fin n) ℂ) (ν : Fin n → ℂ) (hQ : IsUnit Q.det) (h : Q * A = Matrix.diagonal ν * Q) (q : ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - q • (1 : Matrix (Fin n) (Fin n) ℂ)))) = (Finset.univ.filter fun i => ν i = q).card := by
  classical
  have h1 : Q * (A - q • (1 : Matrix (Fin n) (Fin n) ℂ)) = Matrix.diagonal (fun i => ν i - q) * Q := by
    have : Matrix.diagonal (fun i => ν i - q) = Matrix.diagonal ν - q • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
      congr 1; funext i; simp
    rw [this, Matrix.mul_sub, Matrix.sub_mul, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have h2 : (A - q • (1 : Matrix (Fin n) (Fin n) ℂ)).rank = Fintype.card {i // ν i - q ≠ 0} := by
    rw [← Matrix.rank_diagonal, ← Matrix.rank_mul_eq_right_of_isUnit_det Q _ hQ, h1, Matrix.rank_mul_eq_left_of_isUnit_det Q _ hQ]
  have h3 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (A - q • (1 : Matrix (Fin n) (Fin n) ℂ)))
  have h4 : Module.finrank ℂ (LinearMap.range (Matrix.toLin' (A - q • (1 : Matrix (Fin n) (Fin n) ℂ)))) = (A - q • (1 : Matrix (Fin n) (Fin n) ℂ)).rank := rfl
  rw [h4, h2, Fintype.card_subtype, Module.finrank_fin_fun] at h3
  have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => ν i = q)
  rw [Finset.card_univ, Fintype.card_fin] at h5
  have h6 : (Finset.univ.filter fun i => ν i - q ≠ 0) = Finset.univ.filter fun i => ¬ ν i = q := by
    ext i; simp only [Finset.mem_filter, sub_ne_zero, ne_eq]
  rw [h6] at h3
  omega

theorem piece_high {D : ℕ} (hD : 1 ≤ D) {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : ∀ i, (f i).IsHomogeneous D) (hreg : IsReg f) (d : ℕ)
    (hd : n * (D - 1) < d) : piece (Ideal.span (Set.range f)) d = ⊥ := by
  have hg : Graded (AlgHom.id ℂ (MvPolynomial (Fin n) ℂ)) := fun _ _ h => h
  have h1 := molien hD (AlgHom.id ℂ _) hg 1 1 1 (fun _ => 1) (fun i => by rw [comb_one]; rfl) (by rw [Matrix.det_one]; exact isUnit_one)
    (by rw [Matrix.diagonal_one]) (by rw [Matrix.det_one]; exact isUnit_one) hf hreg (fun i => by rw [comb_one, comb_one]; rfl) (fun _ h => h)
  simp only [map_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  let P : Polynomial ℂ := (∑ j ∈ Finset.range D, Polynomial.X ^ j) ^ n
  have hP : (1 - PowerSeries.X : PowerSeries ℂ) ^ n * (P : PowerSeries ℂ) = (1 - PowerSeries.X ^ D) ^ n := by
    have h2 : (1 - Polynomial.X : Polynomial ℂ) ^ n * P = (1 - Polynomial.X ^ D) ^ n := by rw [← mul_pow, mul_neg_geom_sum]
    have h3 := congrArg (fun p : Polynomial ℂ => (p : PowerSeries ℂ)) h2
    simpa using h3
  have hne : (1 - PowerSeries.X : PowerSeries ℂ) ^ n ≠ 0 := by
    apply pow_ne_zero
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp at this
  have h4 := mul_left_cancel₀ hne (h1.trans hP.symm)
  have h5 := congrArg (PowerSeries.coeff d) h4
  unfold gser at h5
  rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt] at h5
  · have h8 : gtr hg (Ideal.span (Set.range f)) (fun _ h => h) d = (Module.finrank ℂ (piece (Ideal.span (Set.range f)) d) : ℂ) := by
      unfold gtr
      rw [← LinearMap.trace_id ℂ (piece (Ideal.span (Set.range f)) d)]
      congr 1
      ext ⟨x, hx⟩
      obtain ⟨p, hp, rfl⟩ := mem_piece.1 hx
      rfl
    rw [h8, Nat.cast_eq_zero] at h5
    exact Submodule.finrank_eq_zero.1 h5
  · refine lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)) hd
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    rw [Polynomial.natDegree_X_pow]; have := Finset.mem_range.1 hj; omega

theorem core {D : ℕ} (hD : 1 ≤ D) (φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) (hφ : Graded φ) (M S Q : Matrix (Fin n) (Fin n) ℂ) (μ : Fin n → ℂ)
    (hX : ∀ i, φ (X i) = comb M X i) (hQ : IsUnit Q.det) (hQM : Q * M = Matrix.diagonal μ * Q) (hS : IsUnit S.det) {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hf : ∀ i, (f i).IsHomogeneous D) (hreg : IsReg f) (hfS : ∀ i, φ (comb S f i) = comb M (comb S f) i)
    (hμ0 : ∀ i, μ i ≠ 0) (hsym : ∀ z : ℂ, ∏ i, (z - (μ i)⁻¹) = ∏ i, (z - μ i))
    (h : Ideal.span (Set.range f) ≤ (Ideal.span (Set.range f)).comap φ) (q : ℂ) (hq : q ^ (D + 1) = 1) :
    q ^ n * (∏ i, μ i) * ∑ d ∈ Finset.range (n * (D - 1) + 1), gtr hφ _ h d * q ^ d =
      (-1) ^ n * (-(D : ℂ)) ^ (Finset.univ.filter fun i => (μ i)⁻¹ = q).card := by
  have h1 := molien hD φ hφ M S Q μ hX hQ hQM hS hf hreg hfS h
  have hz : ∀ d, n * (D - 1) < d → gtr hφ _ h d = 0 := by
    intro d hd
    have h2 := piece_high hD hf hreg d hd
    have h3 : ∀ x : piece (Ideal.span (Set.range f)) d, x = 0 := by
      rintro ⟨x, hx⟩
      have hx' := hx
      rw [h2, Submodule.mem_bot] at hx'
      exact Subtype.ext hx'
    unfold gtr
    rw [show (act φ _ h).toLinearMap.restrict (act_piece hφ _ h d) = 0 from LinearMap.ext fun x => h3 _, map_zero]
  generalize ht : gtr hφ _ h = t at hz ⊢
  unfold gser at h1
  rw [ht] at h1
  let P : Polynomial ℂ := ∑ d ∈ Finset.range (n * (D - 1) + 1), Polynomial.C (t d) * Polynomial.X ^ d
  have hP : (P : PowerSeries ℂ) = PowerSeries.mk t := by
    ext d
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mk, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hd
    · rfl
    · exact (hz d (by rw [Finset.mem_range] at hd; omega)).symm
  have h2 : (∏ i, (1 - Polynomial.C (μ i) * Polynomial.X)) * P = ∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ D) := by
    apply Polynomial.coe_injective ℂ
    have e1 : ∀ E : ℕ, ((∏ i, (1 - Polynomial.C (μ i) * Polynomial.X ^ E) : Polynomial ℂ) : PowerSeries ℂ) =
        ∏ i, (1 - PowerSeries.C (μ i) * PowerSeries.X ^ E) := by
      intro E
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    have e2 := e1 1
    simp only [pow_one] at e2
    rw [Polynomial.coe_mul, e2, e1, hP]
    exact h1
  have h3 := eval_lemma hD μ hμ0 hsym P h2 q hq
  have h4 : P.eval q = ∑ d ∈ Finset.range (n * (D - 1) + 1), t d * q ^ d := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h4]; exact h3

theorem stable_dual {φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ} {M S : Matrix (Fin n) (Fin n) ℂ} (hS : IsUnit S.det)
    {f : Fin n → MvPolynomial (Fin n) ℂ} (hfS : ∀ i, φ (comb S f i) = comb M (comb S f) i) :
    Ideal.span (Set.range f) ≤ (Ideal.span (Set.range f)).comap φ := by
  rw [← Jc_range, Jc_comb hS f]
  generalize comb S f = F at hfS
  conv_lhs => rw [Jc_range]
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, hfS i, Jc_range]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem det_inv {G : Type} [Group G] [Finite G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (g : G) : (ρ g).det = (ρ g⁻¹).det := by
  have hm0 : 0 < Nat.card G := Nat.card_pos
  have h7 : (ρ g).det * (ρ g⁻¹).det = 1 := by rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
  have h8 : (ρ g).det ^ Nat.card G = 1 := by rw [← Matrix.det_pow, ← map_pow, pow_card_eq_one', map_one, Matrix.det_one]
  have h9 : |(ρ g).det| = 1 := by
    have : |(ρ g).det| ^ Nat.card G = 1 := by rw [← abs_pow, h8, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hm0.ne').1 this
  rcases (abs_eq (zero_le_one)).1 h9 with h | h
  · rw [h, one_mul] at h7; rw [h, h7]
  · rw [h] at h7 ⊢; linarith

theorem inv_diag {M N Q : Matrix (Fin n) (Fin n) ℂ} {μ : Fin n → ℂ} (hμ0 : ∀ i, μ i ≠ 0) (hQM : Q * M = Matrix.diagonal μ * Q) (h8 : M * N = 1) :
    Q * N = Matrix.diagonal (fun i => (μ i)⁻¹) * Q := by
  have h9 : Matrix.diagonal (fun i => (μ i)⁻¹) * Matrix.diagonal μ = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hμ0 i)
  calc Q * N = (Matrix.diagonal (fun i => (μ i)⁻¹) * Matrix.diagonal μ) * Q * N := by rw [h9, Matrix.one_mul]
    _ = Matrix.diagonal (fun i => (μ i)⁻¹) * (Matrix.diagonal μ * Q) * N := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (μ i)⁻¹) * (Q * M) * N := by rw [hQM]
    _ = Matrix.diagonal (fun i => (μ i)⁻¹) * Q * (M * N) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h8, Matrix.mul_one]

theorem koszulP : KOSZUL := by
  intro G _ _ n ρ D hD f hf hreg ⟨S, hS, hfS⟩
  refine ⟨fun d hd => piece_high hD hf hreg d hd, fun g => stable_dual hS (hfS g), fun g q hq => ?_⟩
  have hm0 : 0 < Nat.card G := Nat.card_pos
  have hpow : ρ g⁻¹ ^ Nat.card G = 1 := by rw [← map_pow, pow_card_eq_one', map_one]
  obtain ⟨Q, μ, hQ, hQM, hμ, hsym, -⟩ := eigen_data (ρ g⁻¹) (Nat.card G) hm0 hpow
  have hμ0 : ∀ i, μ i ≠ 0 := by
    intro i h; have := hμ i; rw [h, zero_pow hm0.ne'] at this; exact zero_ne_one this
  have h1 := core hD (pact ρ g) (pact_graded ρ g) _ S Q μ (pact_X ρ g) hQ hQM hS hf hreg (hfS g) hμ0 hsym (stable_dual hS (hfS g)) q hq
  have h5 : (∏ i, μ i) = (((ρ g).det : ℝ) : ℂ) := by
    have h6 := congrArg Matrix.det hQM
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h6
    rw [det_inv]
    have h7 : ((ρ g⁻¹).map (algebraMap ℝ ℂ)).det = (((ρ g⁻¹).det : ℝ) : ℂ) := (RingHom.map_det (algebraMap ℝ ℂ) (ρ g⁻¹)).symm
    rw [← h7]
    exact (mul_right_cancel₀ hQ.ne_zero h6).symm
  have h8 : (ρ g⁻¹).map (algebraMap ℝ ℂ) * (ρ g).map (algebraMap ℝ ℂ) = 1 := by
    rw [← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one]; exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [ker_dim _ Q _ hQ (inv_diag hμ0 hQM h8) q, ← h5]
  exact h1

end Main

end FCKOSZ
