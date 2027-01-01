/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Root systems with one length: coordinates, or a radial fourth moment

HAND PROOF. `R` is a finite irreducible root system with all square lengths `2` and integral products, so the products of two roots are `2, 1, 0, -1, -2`. (1) `split_or`: let a symmetric operator on a subspace `K` have the roots in `K` as eigenvectors. Then it is a scalar on `K`, or `K` is an orthogonal sum `P ⊕ Q` with each root of `K` in `P` or
in `Q`. (2) `second`: `x ↦ ∑ ⟨β, x⟩ β` has each root as an eigenvector (`Op_eig`), so by irreducibility it is a scalar `c`. (3) `dich`: fix a root `a` and use (1) on `a^⊥` for the operator with the weights `⟨a, β⟩²`. Either it is a scalar on `a^⊥` for each `a`, or some `a^⊥` splits. Then two roots `b`, `c` with product `1` with `a` agree up to sign in
`P` or in `Q` (`Dec.share`), so all agree on one side. This side is a line (`Dec.line`), and the roots are the differences `y - y'` of vectors with equal products (`CoordA`), or the sums `y + y'` of orthogonal vectors of a set `Y = -Y` of unit vectors (`CoordD`). (4) `radial`: let the weighted moment be a scalar `κ` on each `a^⊥`. The fourth
moments follow from the second, because `⟨β, a⟩` is in `{1, 0, -1}` for `β ≠ ± a`: `∑ ⟨β, a⟩⁴ = 2c + 24`. For `⟨a, b⟩ = 1` this gives `∑ ⟨β, a⟩² ⟨β, b⟩² = c + 12` and `κ = c/3 + 4`. The trace gives `κ(n - 1) = 3c - 12`. So `c(10 - n) = 12n + 24`. (5) `second_card`: `cn = 2|R|`, by the trace, and `coordD_card` finds `c` in the second kind of
coordinates.

FIDELITY. This is a support file; it states no printed result. The classification of the root systems is not used.
-/

set_option autoImplicit false


noncomputable section

namespace DegR

open scoped RealInnerProductSpace

open Classical

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- a finite irreducible root system with all roots of square 2 and integral products -/
structure RS (R : Finset U) : Prop where
  two : ∀ a ∈ R, ⟪a, a⟫ = 2
  refl : ∀ a ∈ R, ∀ b ∈ R, b - ⟪a, b⟫ • a ∈ R
  int : ∀ a ∈ R, ∀ b ∈ R, ∃ k : ℤ, ⟪a, b⟫ = k
  irr : ∀ K : Submodule ℝ U, (∀ a ∈ R, a ∈ K ∨ a ∈ Kᗮ) → K = ⊥ ∨ K = ⊤
  ne : R.Nonempty

variable {R : Finset U}

theorem eq_of_two {a b : U} (ha : ⟪a, a⟫ = 2) (hb : ⟪b, b⟫ = 2) (h : ⟪a, b⟫ = 2) : b = a := by
  have : ⟪b - a, b - a⟫ = 0 := by rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b, ha, hb, h]; norm_num
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

theorem RS.neg (h : RS R) {a : U} (ha : a ∈ R) : -a ∈ R := by
  have := h.refl a ha a ha
  rw [h.two a ha] at this
  convert this using 1; module

theorem RS.val (h : RS R) {a b : U} (ha : a ∈ R) (hb : b ∈ R) : (⟪a, b⟫ = 2 ∧ b = a) ∨ (⟪a, b⟫ = -2 ∧ b = -a) ∨ ⟪a, b⟫ = 1 ∨ ⟪a, b⟫ = 0 ∨ ⟪a, b⟫ = -1 := by
  obtain ⟨k, hk⟩ := h.int a ha b hb
  have h1 : (0 : ℝ) ≤ ⟪b - a, b - a⟫ := real_inner_self_nonneg
  have h2 : (0 : ℝ) ≤ ⟪b + a, b + a⟫ := real_inner_self_nonneg
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a b, h.two a ha, h.two b hb, hk] at h1
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm a b, h.two a ha, h.two b hb, hk] at h2
  have h3 : k ≤ 2 := by have : (k : ℝ) ≤ 2 := by linarith
                        exact_mod_cast this
  have h4 : -2 ≤ k := by have : (-2 : ℝ) ≤ k := by linarith
                         exact_mod_cast this
  obtain h5 | h5 | h5 | h5 | h5 : k = 2 ∨ k = -2 ∨ k = 1 ∨ k = 0 ∨ k = -1 := by omega
  · subst h5; left; have h6 : ⟪a, b⟫ = 2 := by rw [hk]; norm_num
    exact ⟨h6, eq_of_two (h.two a ha) (h.two b hb) h6⟩
  · subst h5; right; left; have h6 : ⟪a, b⟫ = -2 := by rw [hk]; norm_num
    refine ⟨h6, eq_of_two (a := -a) (by rw [inner_neg_neg]; exact h.two a ha) (h.two b hb) (by rw [inner_neg_left, h6]; norm_num)⟩
  · subst h5; right; right; left; rw [hk]; norm_num
  · subst h5; right; right; right; left; rw [hk]; norm_num
  · subst h5; right; right; right; right; rw [hk]; norm_num

theorem RS.sub (h : RS R) {a b : U} (ha : a ∈ R) (hb : b ∈ R) (h1 : ⟪a, b⟫ = 1) : b - a ∈ R := by
  have := h.refl a ha b hb; rwa [h1, one_smul] at this

theorem RS.add (h : RS R) {a b : U} (ha : a ∈ R) (hb : b ∈ R) (h1 : ⟪a, b⟫ = -1) : b + a ∈ R := by
  have := h.refl a ha b hb; rw [h1] at this; convert this using 1; module

theorem RS.ne0 (h : RS R) {a : U} (ha : a ∈ R) : a ≠ 0 := by
  rintro rfl; have := h.two 0 ha; rw [inner_zero_left] at this; norm_num at this

variable [FiniteDimensional ℝ U]

/-- a symmetric operator with the roots of `K` as eigenvectors is a scalar on `K`, or `K` splits -/
theorem split_or (K : Submodule ℝ U) (A : U →ₗ[ℝ] U) (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hK : ∀ x ∈ K, A x ∈ K) (S : Finset U) (hS : ∀ s ∈ S, s ∈ K → ∃ c : ℝ, A s = c • s) :
    (∃ c : ℝ, ∀ x ∈ K, A x = c • x) ∨ ∃ P Q : Submodule ℝ U, P ≤ K ∧ Q ≤ K ∧ P ≠ ⊥ ∧ Q ≠ ⊥ ∧ (∀ x ∈ P, ∀ y ∈ Q, ⟪x, y⟫ = 0) ∧ (∀ x ∈ K, ∃ p ∈ P, ∃ q ∈ Q, x = p + q) ∧ ∀ s ∈ S, s ∈ K → s ∈ P ∨ s ∈ Q := by
  by_cases hK0 : K = ⊥
  · left; exact ⟨0, fun x hx => by rw [hK0, Submodule.mem_bot] at hx; rw [hx]; simp⟩
  haveI : Nontrivial K := Submodule.nontrivial_iff_ne_bot.2 hK0
  let T : K →ₗ[ℝ] K := A.restrict hK
  have hT : T.IsSymmetric := fun x y => hA x y
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, Module.End.HasEigenvalue T μ := ⟨_, hT.hasEigenvalue_iSup_of_finiteDimensional⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  let P : Submodule ℝ U := K ⊓ LinearMap.ker (A - μ • LinearMap.id)
  have hP : ∀ x, x ∈ P ↔ x ∈ K ∧ A x = μ • x := fun x => by
    simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  let Q : Submodule ℝ U := K ⊓ Pᗮ
  have hdec : ∀ x ∈ K, ∃ p ∈ P, ∃ q ∈ Q, x = p + q := fun x hx => by
    obtain ⟨p, hp, q, hq, e⟩ := P.exists_add_mem_mem_orthogonal x
    refine ⟨p, hp, q, ⟨?_, hq⟩, e⟩
    have : q = x - p := by rw [e]; abel
    rw [this]; exact K.sub_mem hx ((hP p).1 hp).1
  by_cases hQ : Q = ⊥
  · left; refine ⟨μ, fun x hx => ?_⟩
    obtain ⟨p, hp, q, hq, e⟩ := hdec x hx
    rw [hQ, Submodule.mem_bot] at hq
    rw [e, hq, add_zero]; exact ((hP p).1 hp).2
  · right
    refine ⟨P, Q, inf_le_left, inf_le_left, ?_, hQ, fun x hx y hy => (Submodule.mem_orthogonal P y).1 hy.2 x hx, hdec, fun s hs hsK => ?_⟩
    · intro h0
      have h1 : (v : U) ∈ P := (hP _).2 ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩
      rw [h0, Submodule.mem_bot] at h1
      exact hv.2 (Subtype.ext h1)
    · obtain ⟨c, hc⟩ := hS s hs hsK
      by_cases hcμ : c = μ
      · left; exact (hP s).2 ⟨hsK, hcμ ▸ hc⟩
      · right; refine ⟨hsK, (Submodule.mem_orthogonal P s).2 fun x hx => ?_⟩
        have h1 := hA x s
        rw [((hP x).1 hx).2, hc, inner_smul_left, inner_smul_right] at h1
        have h2 : (μ - c) * ⟪x, s⟫ = 0 := by simp only [conj_trivial] at h1; linarith
        exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hcμ))

/-- the operator `x ↦ ∑ w(β) ⟪β, x⟫ β` -/
def Op (R : Finset U) (w : U → ℝ) : U →ₗ[ℝ] U := ∑ β ∈ R, w β • ((innerₛₗ ℝ β).smulRight β)

theorem Op_apply (w : U → ℝ) (x : U) : Op R w x = ∑ β ∈ R, (w β * ⟪β, x⟫) • β := by
  simp only [Op, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply, smul_smul]

theorem Op_inner (w : U → ℝ) (x y : U) : ⟪Op R w x, y⟫ = ∑ β ∈ R, w β * ⟪β, x⟫ * ⟪β, y⟫ := by
  rw [Op_apply, sum_inner]; exact Finset.sum_congr rfl fun β _ => by rw [inner_smul_left]; simp

theorem Op_symm (w : U → ℝ) (x y : U) : ⟪Op R w x, y⟫ = ⟪x, Op R w y⟫ := by
  have h1 : ⟪x, Op R w y⟫ = ⟪Op R w y, x⟫ := real_inner_comm _ _
  rw [h1, Op_inner, Op_inner]; exact Finset.sum_congr rfl fun β _ => by ring

def sr (a x : U) : U := x - ⟪a, x⟫ • a

theorem sr_sr {a : U} (ha : ⟪a, a⟫ = 2) (x : U) : sr a (sr a x) = x := by
  simp only [sr, inner_sub_right, inner_smul_right, ha]; module

theorem sr_inner {a : U} (ha : ⟪a, a⟫ = 2) (x y : U) : ⟪sr a x, sr a y⟫ = ⟪x, y⟫ := by
  simp only [sr, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, ha, conj_trivial, real_inner_comm a x]; ring

theorem sr_inner' {a : U} (ha : ⟪a, a⟫ = 2) (x y : U) : ⟪sr a x, y⟫ = ⟪x, sr a y⟫ := by
  conv_lhs => rw [← sr_sr ha y]
  exact sr_inner ha _ _

theorem Op_eig (h : RS R) (w : U → ℝ) {a : U} (ha : a ∈ R) (hw : ∀ β ∈ R, w (sr a β) = w β) : ∃ c : ℝ, Op R w a = c • a := by
  have h2 := h.two a ha
  have h1 : Op R w (sr a a) = sr a (Op R w a) := by
    rw [Op_apply, Op_apply]
    have e : sr a (∑ β ∈ R, (w β * ⟪β, a⟫) • β) = ∑ β ∈ R, (w β * ⟪β, a⟫) • sr a β := by
      simp only [sr, inner_sum, inner_smul_right, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
    rw [e]
    refine Finset.sum_bij' (fun β _ => sr a β) (fun β _ => sr a β) (fun β hβ => h.refl a ha β hβ) (fun β hβ => h.refl a ha β hβ) (fun β _ => sr_sr h2 β) (fun β _ => sr_sr h2 β) fun β hβ => ?_
    rw [hw β hβ, sr_sr h2, sr_inner' h2]
  have h3 : sr a a = -a := by rw [sr, h2]; module
  rw [h3, map_neg, sr] at h1
  refine ⟨⟪a, Op R w a⟫ / 2, ?_⟩
  have h4 : (2 : ℝ) • Op R w a = ⟪a, Op R w a⟫ • a := by
    have : (2 : ℝ) • Op R w a = Op R w a - -Op R w a := by module
    rw [this, h1]; module
  rw [div_eq_inv_mul, mul_smul, ← h4, smul_smul]; norm_num

/-- the second moment -/
theorem second (h : RS R) : ∃ c : ℝ, ∀ x, ∑ β ∈ R, ⟪β, x⟫ ^ 2 = c * ⟪x, x⟫ := by
  rcases split_or ⊤ (Op R fun _ => 1) (Op_symm _) (fun _ _ => trivial) R (fun s hs _ => Op_eig h _ hs fun _ _ => rfl) with ⟨c, hc⟩ | ⟨P, Q, -, -, h1, h2, h3, -, h5⟩
  · refine ⟨c, fun x => ?_⟩
    have := Op_inner (R := R) (fun _ => 1) x x
    rw [hc x trivial, inner_smul_left] at this
    simp only [conj_trivial] at this
    rw [this]; exact Finset.sum_congr rfl fun β _ => by ring
  · exfalso
    rcases h.irr P fun a ha => (h5 a ha trivial).imp id fun hq => (Submodule.mem_orthogonal P a).2 fun u hu => h3 u hu a hq with h6 | h6
    · exact h1 h6
    · refine h2 ((Submodule.eq_bot_iff Q).2 fun y hy => ?_)
      exact inner_self_eq_zero.1 (h3 y (h6 ▸ trivial) y hy)

/-- the roots are the differences of a finite set of vectors with equal products -/
def CoordA (R : Finset U) : Prop := ∃ (Y : Finset U) (c : ℝ), (∀ y ∈ Y, ⟪y, y⟫ = c + 1) ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ⟪y, y'⟫ = c) ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y - y' ∈ R) ∧ ∀ ρ ∈ R, ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ρ = y - y'

def CoordD (R : Finset U) : Prop := ∃ Y : Finset U, (∀ y ∈ Y, ⟪y, y⟫ = 1) ∧ (∀ y ∈ Y, -y ∈ Y) ∧ (∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ y' = -y ∨ ⟪y, y'⟫ = 0) ∧ (∀ y ∈ Y, ∀ y' ∈ Y, ⟪y, y'⟫ = 0 → y + y' ∈ R) ∧
  ∀ ρ ∈ R, ∃ y ∈ Y, ∃ y' ∈ Y, ⟪y, y'⟫ = 0 ∧ ρ = y + y'

theorem tot {X : Type} (S : Set X) (r s : X → X → Prop) (r1 : ∀ x y, r x y → r y x) (r2 : ∀ x y z, r x y → r y z → r x z) (s1 : ∀ x y, s x y → s y x) (s2 : ∀ x y z, s x y → s y z → s x z)
    (h : ∀ x ∈ S, ∀ y ∈ S, r x y ∨ s x y) : (∀ x ∈ S, ∀ y ∈ S, r x y) ∨ ∀ x ∈ S, ∀ y ∈ S, s x y := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨x, hx, y, hy, h1⟩, ⟨u, hu, v, hv, h2⟩⟩ := hc
  have a1 := (h x hx y hy).resolve_left h1
  have a2 := (h u hu v hv).resolve_right h2
  have b1 : ¬ s u x := fun h3 => by
    have h4 : ¬ s v x := fun h => h2 (s2 _ _ _ h3 (s1 _ _ h))
    have h5 : ¬ s v y := fun h => h4 (s2 _ _ _ h (s1 _ _ a1))
    exact h1 (r2 _ _ _ (r1 _ _ ((h v hv x hx).resolve_right h4)) ((h v hv y hy).resolve_right h5))
  have b2 : ¬ s u y := fun h3 => b1 (s2 _ _ _ h3 (s1 _ _ a1))
  exact h1 (r2 _ _ _ (r1 _ _ ((h u hu x hx).resolve_right b1)) ((h u hu y hy).resolve_right b2))

/-- the data of a splitting of `α^⊥`, with the two projections -/
structure Dec (R : Finset U) (a : U) (P Q : Submodule ℝ U) (π σ : U →ₗ[ℝ] U) : Prop where
  aR : a ∈ R
  πP : ∀ x, π x ∈ P
  σQ : ∀ x, σ x ∈ Q
  πi : ∀ x ∈ P, π x = x
  σi : ∀ x ∈ Q, σ x = x
  πQ : ∀ x ∈ Q, π x = 0
  σP : ∀ x ∈ P, σ x = 0
  πa : π a = 0
  σa : σ a = 0
  aP : ∀ x ∈ P, ⟪a, x⟫ = 0
  aQ : ∀ x ∈ Q, ⟪a, x⟫ = 0
  PQ : ∀ x ∈ P, ∀ y ∈ Q, ⟪x, y⟫ = 0
  dec : ∀ x, x = (⟪a, x⟫ / 2) • a + π x + σ x
  rts : ∀ s ∈ R, ⟪a, s⟫ = 0 → s ∈ P ∨ s ∈ Q
  P0 : P ≠ ⊥
  Q0 : Q ≠ ⊥

theorem Dec.symm {a : U} {P Q : Submodule ℝ U} {π σ : U →ₗ[ℝ] U} (D : Dec R a P Q π σ) : Dec R a Q P σ π :=
  ⟨D.aR, D.σQ, D.πP, D.σi, D.πi, D.σP, D.πQ, D.σa, D.πa, D.aQ, D.aP, fun x hx y hy => by rw [real_inner_comm]; exact D.PQ y hy x hx, fun x => (D.dec x).trans (add_right_comm _ _ _), fun s hs h => (D.rts s hs h).symm, D.Q0, D.P0⟩

theorem dec_of (h : RS R) {a : U} (ha : a ∈ R) {P Q : Submodule ℝ U} (hP : P ≤ (Submodule.span ℝ {a})ᗮ) (hQ : Q ≤ (Submodule.span ℝ {a})ᗮ) (P0 : P ≠ ⊥) (Q0 : Q ≠ ⊥) (PQ : ∀ x ∈ P, ∀ y ∈ Q, ⟪x, y⟫ = 0)
    (hd : ∀ x ∈ (Submodule.span ℝ {a})ᗮ, ∃ p ∈ P, ∃ q ∈ Q, x = p + q) (hr : ∀ s ∈ R, s ∈ (Submodule.span ℝ {a})ᗮ → s ∈ P ∨ s ∈ Q) : ∃ π σ, Dec R a P Q π σ := by
  have mm : ∀ x, x ∈ (Submodule.span ℝ {a})ᗮ ↔ ⟪a, x⟫ = 0 := fun x => Submodule.mem_orthogonal_singleton_iff_inner_right
  have aP : ∀ x ∈ P, ⟪a, x⟫ = 0 := fun x hx => (mm x).1 (hP hx)
  have aQ : ∀ x ∈ Q, ⟪a, x⟫ = 0 := fun x hx => (mm x).1 (hQ hx)
  have i1 : ∀ x ∈ P, P.starProjection x = x := fun x hx => Submodule.starProjection_eq_self_iff.2 hx
  have i2 : ∀ x ∈ Q, Q.starProjection x = x := fun x hx => Submodule.starProjection_eq_self_iff.2 hx
  have z1 : ∀ x, (∀ y ∈ P, ⟪y, x⟫ = 0) → P.starProjection x = 0 := fun x hx => (Submodule.starProjection_apply_eq_zero_iff P).2 ((Submodule.mem_orthogonal P x).2 hx)
  have z2 : ∀ x, (∀ y ∈ Q, ⟪y, x⟫ = 0) → Q.starProjection x = 0 := fun x hx => (Submodule.starProjection_apply_eq_zero_iff Q).2 ((Submodule.mem_orthogonal Q x).2 hx)
  have pa : P.starProjection a = 0 := z1 a fun y hy => by rw [real_inner_comm]; exact aP y hy
  have qa : Q.starProjection a = 0 := z2 a fun y hy => by rw [real_inner_comm]; exact aQ y hy
  have pq : ∀ x ∈ Q, P.starProjection x = 0 := fun x hx => z1 x fun y hy => PQ y hy x hx
  have qp : ∀ x ∈ P, Q.starProjection x = 0 := fun x hx => z2 x fun y hy => by rw [real_inner_comm]; exact PQ x hx y hy
  refine ⟨P.starProjection.toLinearMap, Q.starProjection.toLinearMap, ha, fun x => P.starProjection_apply_mem x, fun x => Q.starProjection_apply_mem x, i1, i2, pq, qp, pa, qa, aP, aQ, PQ, fun x => ?_, fun s hs h0 => hr s hs ((mm s).2 h0), P0, Q0⟩
  obtain ⟨p, hp, q, hq, e⟩ := hd (x - (⟪a, x⟫ / 2) • a) ((mm _).2 (by rw [inner_sub_right, inner_smul_right, h.two a ha]; ring))
  have e' : x = (⟪a, x⟫ / 2) • a + (p + q) := by rw [← e]; abel
  have e1 : P.starProjection x = p := by
    conv_lhs => rw [e']
    rw [map_add, map_add, map_smul, pa, i1 p hp, pq q hq]; simp
  have e2 : Q.starProjection x = q := by
    conv_lhs => rw [e']
    rw [map_add, map_add, map_smul, qa, i2 q hq, qp p hp]; simp
  show x = _ + P.starProjection x + Q.starProjection x
  rw [e1, e2, add_assoc]; exact e'

section One

variable {a : U} {P Q : Submodule ℝ U} {π σ : U →ₗ[ℝ] U}

theorem Dec.inn (D : Dec R a P Q π σ) (h : RS R) (x y : U) : ⟪x, y⟫ = ⟪a, x⟫ * ⟪a, y⟫ / 2 + ⟪π x, π y⟫ + ⟪σ x, σ y⟫ := by
  have h1 : ∀ z, ⟪π z, a⟫ = 0 := fun z => by rw [real_inner_comm]; exact D.aP _ (D.πP z)
  have h2 : ∀ z, ⟪σ z, a⟫ = 0 := fun z => by rw [real_inner_comm]; exact D.aQ _ (D.σQ z)
  have h3 : ∀ z w, ⟪σ z, π w⟫ = 0 := fun z w => by rw [real_inner_comm]; exact D.PQ _ (D.πP w) _ (D.σQ z)
  conv_lhs => rw [D.dec x, D.dec y]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h.two a D.aR, D.aP _ (D.πP _), D.aQ _ (D.σQ _), D.PQ _ (D.πP _) _ (D.σQ _), h1, h2, h3, conj_trivial]
  ring

/-- two roots over `α` agree up to sign in `P` or in `Q` -/
theorem Dec.share (D : Dec R a P Q π σ) (h : RS R) {b c : U} (hb : b ∈ R) (hc : c ∈ R) (h1 : ⟪a, b⟫ = 1) (h2 : ⟪a, c⟫ = 1) : (π c = π b ∨ π c = -π b) ∨ (σ c = σ b ∨ σ c = -σ b) := by
  rcases h.val hb hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h3 | h3 | h3
  · left; left; rfl
  · rw [inner_neg_right, h1] at h2; norm_num at h2
  · rcases D.rts _ (h.sub hb hc h3) (by rw [inner_sub_right, h1, h2, sub_self]) with h4 | h4
    · right; left; have := D.σP _ h4; rw [map_sub] at this; exact sub_eq_zero.1 this
    · left; left; have := D.πQ _ h4; rw [map_sub] at this; exact sub_eq_zero.1 this
  · have h5 : a - c ∈ R := h.sub hc D.aR (by rw [real_inner_comm]; exact h2)
    have h6 : ⟪b, a - c⟫ = 1 := by rw [inner_sub_right, h3, real_inner_comm, h1, sub_zero]
    rcases D.rts _ (h.sub hb h5 h6) (by rw [inner_sub_right, inner_sub_right, h1, h2, h.two a D.aR]; norm_num) with h4 | h4
    · right; right; have := D.σP _ h4; rw [map_sub, map_sub, D.σa] at this
      have : -(σ c + σ b) = 0 := by rw [← this]; abel
      exact eq_neg_of_add_eq_zero_left (neg_eq_zero.1 this)
    · left; right; have := D.πQ _ h4; rw [map_sub, map_sub, D.πa] at this
      have : -(π c + π b) = 0 := by rw [← this]; abel
      exact eq_neg_of_add_eq_zero_left (neg_eq_zero.1 this)
  · have h5 := h.add hb hc h3
    have h6 : c + b = a := eq_of_two (h.two a D.aR) (h.two _ h5) (by rw [inner_add_right, h1, h2]; norm_num)
    left; right
    have : π c + π b = 0 := by rw [← map_add, h6, D.πa]
    exact eq_neg_of_add_eq_zero_left this

/-- `P` is the line of the common projection -/
theorem Dec.line (D : Dec R a P Q π σ) (h : RS R) {b : U} (hb : b ∈ R) (hab : ⟪a, b⟫ = 1) (hp : ∀ c ∈ R, ⟪a, c⟫ = 1 → π c = π b ∨ π c = -π b) :
    π b ≠ 0 ∧ ∀ x ∈ P, ∃ t : ℝ, x = t • π b := by
  let K : Submodule ℝ U := P ⊓ (Submodule.span ℝ {π b})ᗮ
  have hK : ∀ x, x ∈ K ↔ x ∈ P ∧ ⟪π b, x⟫ = 0 := fun x => by rw [Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hKo : ∀ y, (∀ x ∈ P, ⟪π b, x⟫ = 0 → ⟪x, y⟫ = 0) → y ∈ Kᗮ := fun y hy => (Submodule.mem_orthogonal K y).2 fun x hx => hy x ((hK x).1 hx).1 ((hK x).1 hx).2
  have hin : ∀ x ∈ P, ∀ y, ⟪x, y⟫ = ⟪x, π y⟫ := fun x hx y => by
    rw [D.inn h x y, D.aP x hx, D.πi x hx, D.σP x hx]; simp
  have o1 : ∀ c ∈ R, ⟪a, c⟫ = 1 → c ∈ Kᗮ := fun c hc h1 => hKo c fun x hx h2 => by
    rw [hin x hx, real_inner_comm]
    rcases hp c hc h1 with h3 | h3 <;> rw [h3]
    · exact h2
    · rw [inner_neg_left, h2, neg_zero]
  have hK0 : K = ⊥ := by
    refine (h.irr K fun c hc => ?_).resolve_right fun ht => ?_
    · rcases h.val D.aR hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h3 | h3 | h3
      · right; exact hKo _ fun x hx _ => by rw [real_inner_comm]; exact D.aP x hx
      · right; exact hKo _ fun x hx _ => by rw [inner_neg_right, real_inner_comm, D.aP x hx, neg_zero]
      · right; exact o1 c hc h3
      · rcases D.rts c hc h3 with h4 | h4
        · have h5 : ⟪π b, c⟫ = ⟪b, c⟫ := ((real_inner_comm _ _).trans (hin c h4 b).symm).trans (real_inner_comm _ _)
          have key : ∀ c ∈ R, c ∈ P → ⟪a, c⟫ = 0 → ⟪b, c⟫ = 1 → c ∈ Kᗮ := fun c hc h4 h3 h6 => by
            have h7 : ⟪c, b⟫ = 1 := by rw [real_inner_comm]; exact h6
            have h8 := hp _ (h.sub hc hb h7) (by rw [inner_sub_right, hab, h3, sub_zero])
            rw [map_sub, D.πi c h4] at h8
            rcases h8 with h8 | h8
            · exfalso; exact h.ne0 hc (by have := sub_eq_self.1 h8; exact this)
            · have h9 : c = (2 : ℝ) • π b := by rw [two_smul]; have := sub_eq_iff_eq_add.1 h8; rw [← sub_eq_zero] at this ⊢; rw [← neg_eq_zero, ← this]; abel
              refine hKo c fun x hx h2 => ?_
              rw [h9, inner_smul_right, real_inner_comm, h2, mul_zero]
          rcases h.val hb hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h6 | h6 | h6
          · rw [hab] at h3; norm_num at h3
          · rw [inner_neg_right, hab] at h3; norm_num at h3
          · right; exact key c hc h4 h3 h6
          · left; exact (hK c).2 ⟨h4, h5.trans h6⟩
          · right
            have := key (-c) (h.neg hc) (P.neg_mem h4) (by rw [inner_neg_right, h3, neg_zero]) (by rw [inner_neg_right, h6, neg_neg])
            have := Kᗮ.neg_mem this; rwa [neg_neg] at this
        · right; exact hKo _ fun x hx _ => D.PQ x hx c h4
      · right
        have := o1 (-c) (h.neg hc) (by rw [inner_neg_right, h3, neg_neg])
        have := Kᗮ.neg_mem this; rwa [neg_neg] at this
    · have : a ∈ K := ht ▸ trivial
      have := D.aP a ((hK a).1 this).1
      rw [h.two a D.aR] at this; norm_num at this
  have hb0 : π b ≠ 0 := fun h0 => D.P0 ((Submodule.eq_bot_iff P).2 fun x hx => by
    have : x ∈ K := (hK x).2 ⟨hx, by rw [h0, inner_zero_left]⟩
    rwa [hK0, Submodule.mem_bot] at this)
  refine ⟨hb0, fun x hx => ⟨⟪π b, x⟫ / ⟪π b, π b⟫, ?_⟩⟩
  have h1 : ⟪π b, π b⟫ ≠ 0 := fun h => hb0 (inner_self_eq_zero.1 h)
  have : x - (⟪π b, x⟫ / ⟪π b, π b⟫) • π b ∈ K := (hK _).2 ⟨P.sub_mem hx (P.smul_mem _ (D.πP b)), by rw [inner_sub_right, inner_smul_right]; field_simp; ring⟩
  rw [hK0, Submodule.mem_bot] at this
  exact sub_eq_zero.1 this

theorem Dec.coordA (D : Dec R a P Q π σ) (h : RS R) {b : U} (hb : b ∈ R) (hab : ⟪a, b⟫ = 1) (hp : ∀ c ∈ R, ⟪a, c⟫ = 1 → π c = π b ∨ π c = -π b) (hno : ∀ c ∈ R, c ∉ P) : CoordA R := by
  obtain ⟨hb0, hl⟩ := D.line h hb hab hp
  have hne : π b ≠ -π b := fun h1 => hb0 (by have : (2 : ℝ) • π b = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; simp
                                             exact (smul_eq_zero.1 this).resolve_left two_ne_zero)
  let S : Finset U := R.filter fun c => ⟪a, c⟫ = 1 ∧ π c = π b
  have mS : ∀ c, c ∈ S ↔ c ∈ R ∧ ⟪a, c⟫ = 1 ∧ π c = π b := fun c => Finset.mem_filter
  have ac : ∀ c ∈ R, ⟪a, c⟫ = 1 → c ∈ S ∨ a - c ∈ S := fun c hc h1 => by
    rcases hp c hc h1 with h2 | h2
    · left; exact (mS c).2 ⟨hc, h1, h2⟩
    · right; exact (mS _).2 ⟨h.sub hc D.aR (by rw [real_inner_comm]; exact h1), by rw [inner_sub_right, h1, h.two a D.aR]; norm_num, by rw [map_sub, D.πa, h2]; simp⟩
  have one : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ⟪c, c'⟫ = 1 := fun c hc c' hc' hcc => by
    obtain ⟨a1, a2, a3⟩ := (mS c).1 hc
    obtain ⟨b1, b2, b3⟩ := (mS c').1 hc'
    rcases h.val a1 b1 with ⟨-, h3⟩ | ⟨-, h3⟩ | h3 | h3 | h3
    · exact absurd h3.symm hcc
    · rw [h3, inner_neg_right, a2] at b2; norm_num at b2
    · exact h3
    · exfalso
      have h5 : a - c' ∈ R := h.sub b1 D.aR (by rw [real_inner_comm]; exact b2)
      have h6 := h.sub a1 h5 (by rw [inner_sub_right, h3, real_inner_comm, a2, sub_zero])
      have h7 : ⟪a, a - c' - c⟫ = 0 := by rw [inner_sub_right, inner_sub_right, a2, b2, h.two a D.aR]; norm_num
      rcases D.rts _ h6 h7 with h8 | h8
      · exact hno _ h6 h8
      · have := D.πQ _ h8
        rw [map_sub, map_sub, D.πa, a3, b3, zero_sub, sub_eq_zero] at this
        exact hne this.symm
    · exfalso
      have h5 := h.add a1 b1 h3
      have h6 : c' + c = a := eq_of_two (h.two a D.aR) (h.two _ h5) (by rw [inner_add_right, a2, b2]; norm_num)
      have : π c' + π c = 0 := by rw [← map_add, h6, D.πa]
      rw [a3, b3] at this
      exact hne (eq_neg_of_add_eq_zero_left this)
  let Z : Finset U := insert a S
  have mZ : ∀ c, c ∈ Z ↔ c = a ∨ c ∈ S := fun c => Finset.mem_insert
  have ZR : ∀ c ∈ Z, c ∈ R := fun c hc => by
    rcases (mZ c).1 hc with rfl | hc
    · exact D.aR
    · exact ((mS c).1 hc).1
  have Z1 : ∀ c ∈ Z, ∀ c' ∈ Z, c ≠ c' → ⟪c, c'⟫ = 1 := fun c hc c' hc' hcc => by
    rcases (mZ c).1 hc with rfl | hc <;> rcases (mZ c').1 hc' with rfl | hc'
    · exact absurd rfl hcc
    · exact ((mS c').1 hc').2.1
    · rw [real_inner_comm]; exact ((mS c).1 hc).2.1
    · exact one c hc c' hc' hcc
  let N : ℝ := Z.card + 1
  have hN : N ≠ 0 := by positivity
  let m : U := N⁻¹ • ∑ z ∈ Z, z
  have hm : ∀ z ∈ Z, ⟪z, m⟫ = 1 := fun z hz => by
    have h1 : ⟪z, ∑ w ∈ Z, w⟫ = N := by
      rw [inner_sum, Finset.sum_congr rfl fun w hw => show ⟪z, w⟫ = 1 + if w = z then 1 else 0 from ?_, Finset.sum_add_distrib, Finset.sum_ite_eq' Z z, ite_eq_left hz]
      · simp [N]
      · split_ifs with e
        · rw [e, h.two z (ZR z hz)]; norm_num
        · rw [Z1 z hz w hw (Ne.symm e), add_zero]
    rw [inner_smul_right, h1, inv_mul_cancel₀ hN]
  have Z0 : (0 : U) ∉ Z := fun h0 => h.ne0 (ZR 0 h0) rfl
  let Y : Finset U := (insert 0 Z).image fun z => z - m
  have mY : ∀ y, y ∈ Y ↔ y = 0 - m ∨ ∃ z ∈ Z, y = z - m := fun y => by
    simp only [Y, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨z, rfl | hz, rfl⟩
      · left; rfl
      · right; exact ⟨z, hz, rfl⟩
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨z, Or.inr hz, rfl⟩
  have mem0 : (0 : U) - m ∈ Y := (mY _).2 (Or.inl rfl)
  have memZ : ∀ z ∈ Z, z - m ∈ Y := fun z hz => (mY _).2 (Or.inr ⟨z, hz, rfl⟩)
  have hroot : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → y - y' ∈ R := fun y hy y' hy' hyy => by
    rcases (mY y).1 hy with rfl | ⟨z, hz, rfl⟩ <;> rcases (mY y').1 hy' with rfl | ⟨z', hz', rfl⟩
    · exact absurd rfl hyy
    · have : (0 : U) - m - (z' - m) = -z' := by abel
      rw [this]; exact h.neg (ZR _ hz')
    · have : z - m - (0 - m) = z := by abel
      rw [this]; exact ZR _ hz
    · have : z - m - (z' - m) = z - z' := by abel
      rw [this]; exact h.sub (ZR _ hz') (ZR _ hz) (Z1 _ hz' _ hz fun e => hyy (by rw [e]))
  let T : U → Prop := fun ρ => ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ρ = y - y'
  have Tn : ∀ ρ, T (-ρ) → T ρ := fun ρ ⟨y, hy, y', hy', h1, h2⟩ => ⟨y', hy', y, hy, h1.symm, by rw [← neg_neg ρ, h2]; abel⟩
  have TZ : ∀ z ∈ Z, T z := fun z hz => ⟨z - m, memZ z hz, 0 - m, mem0, fun e => Z0 (by have := sub_left_inj.1 e; rwa [← this]), by abel⟩
  have TZZ : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → T (z - z') := fun z hz z' hz' hh => ⟨z - m, memZ z hz, z' - m, memZ z' hz', fun e => hh (sub_left_inj.1 e), by abel⟩
  have T1 : ∀ c ∈ R, ⟪a, c⟫ = 1 → T c := fun c hc h1 => by
    rcases ac c hc h1 with h2 | h2
    · exact TZ c ((mZ c).2 (Or.inr h2))
    · have := TZZ a ((mZ a).2 (Or.inl rfl)) (a - c) ((mZ _).2 (Or.inr h2)) (fun e => h.ne0 hc (by have := sub_eq_self.1 e.symm; exact this))
      rwa [sub_sub_cancel] at this
  have T0 : ∀ ρ ∈ R, T ρ ∨ ∀ z ∈ Z, ⟪z, ρ⟫ = 0 := fun ρ hρ => by
    rcases h.val D.aR hρ with ⟨-, rfl⟩ | ⟨-, rfl⟩ | h3 | h3 | h3
    · left; exact TZ _ ((mZ _).2 (Or.inl rfl))
    · left; exact Tn _ (by rw [neg_neg]; exact TZ _ ((mZ _).2 (Or.inl rfl)))
    · left; exact T1 ρ hρ h3
    · have hQ : ρ ∈ Q := (D.rts ρ hρ h3).resolve_left (hno ρ hρ)
      by_cases hall : ∀ z ∈ Z, ⟪z, ρ⟫ = 0
      · right; exact hall
      · left
        push Not at hall
        obtain ⟨z, hz, hz0⟩ := hall
        have hzS : z ∈ S := by
          rcases (mZ z).1 hz with rfl | h4
          · exact absurd h3 hz0
          · exact h4
        obtain ⟨a1, a2, a3⟩ := (mS z).1 hzS
        rcases h.val hρ a1 with ⟨-, h5⟩ | ⟨-, h5⟩ | h5 | h5 | h5
        · rw [h5, h3] at a2; norm_num at a2
        · rw [h5, inner_neg_right, h3] at a2; norm_num at a2
        · have h6 : z - ρ ∈ S := (mS _).2 ⟨h.sub hρ a1 h5, by rw [inner_sub_right, a2, h3, sub_zero], by rw [map_sub, D.πQ ρ hQ, a3, sub_zero]⟩
          have := TZZ z hz _ ((mZ _).2 (Or.inr h6)) (fun e => h.ne0 hρ (by have := sub_eq_self.1 e.symm; exact this))
          rwa [sub_sub_cancel] at this
        · rw [real_inner_comm] at h5; exact absurd h5 hz0
        · have h6 : z + ρ ∈ S := (mS _).2 ⟨h.add hρ a1 h5, by rw [inner_add_right, a2, h3, add_zero], by rw [map_add, D.πQ ρ hQ, a3, add_zero]⟩
          have := TZZ _ ((mZ _).2 (Or.inr h6)) z hz (fun e => h.ne0 hρ (by have := add_eq_left.1 e; exact this))
          rwa [add_sub_cancel_left] at this
    · left; exact Tn _ (T1 _ (h.neg hρ) (by rw [inner_neg_right, h3, neg_neg]))
  have T2 : ∀ ρ ∈ R, T ρ := fun ρ hρ => by
    by_contra hbad
    let K : Submodule ℝ U := Submodule.span ℝ (Z : Set U)
    have hT : ∀ c, T c → c ∈ K := fun c ⟨y, hy, y', hy', _, e⟩ => by
      have h1 : ∀ y ∈ Y, y + m ∈ K := fun y hy => by
        rcases (mY y).1 hy with rfl | ⟨z, hz, rfl⟩
        · simp
        · rw [sub_add_cancel]; exact Submodule.subset_span hz
      have : c = (y + m) - (y' + m) := by rw [e]; abel
      rw [this]; exact K.sub_mem (h1 y hy) (h1 y' hy')
    have hO : ∀ c, (∀ z ∈ Z, ⟪z, c⟫ = 0) → c ∈ Kᗮ := fun c hc => (Submodule.mem_orthogonal K c).2 fun u hu => by
      induction hu using Submodule.span_induction with
      | mem x hx => exact hc x hx
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul t x _ hx => rw [inner_smul_left, hx, mul_zero]
    rcases h.irr K fun c hc => (T0 c hc).imp (hT c) (hO c) with h1 | h1
    · have : a ∈ K := Submodule.subset_span ((mZ a).2 (Or.inl rfl))
      rw [h1, Submodule.mem_bot] at this; exact h.ne0 D.aR this
    · have h2 := hO ρ ((T0 ρ hρ).resolve_left hbad)
      rw [h1, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h2; exact h.ne0 hρ h2
  refine ⟨Y, ⟪m, m⟫ - 1, fun y hy => ?_, fun y hy y' hy' hyy => ?_, hroot, T2⟩
  · rcases (mY y).1 hy with rfl | ⟨z, hz, rfl⟩
    · simp
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm z m, hm z hz, h.two z (ZR z hz)]; ring
  · rcases (mY y).1 hy with rfl | ⟨z, hz, rfl⟩ <;> rcases (mY y').1 hy' with rfl | ⟨z', hz', rfl⟩
    · exact absurd rfl hyy
    · rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_comm z' m, hm z' hz']; ring
    · rw [zero_sub, inner_neg_right, inner_sub_left, hm z hz]; ring
    · rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm z' m, hm z' hz', hm z hz, Z1 z hz z' hz' fun e => hyy (by rw [e])]; ring

omit [FiniteDimensional ℝ U] in
theorem nn (x y z w : U) : ⟪x + y, z + w⟫ = ⟪x, z⟫ + ⟪x, w⟫ + ⟪y, z⟫ + ⟪y, w⟫ := by rw [inner_add_left, inner_add_right, inner_add_right]; ring

theorem Dec.coordD (D : Dec R a P Q π σ) (h : RS R) {b : U} (hb : b ∈ R) (hab : ⟪a, b⟫ = 1) (hp : ∀ c ∈ R, ⟪a, c⟫ = 1 → π c = π b ∨ π c = -π b) {δ : U} (hδ : δ ∈ R) (hδP : δ ∈ P) : CoordD R := by
  obtain ⟨hb0, hl⟩ := D.line h hb hab hp
  set p := π b with hpdef
  have hpP : p ∈ P := D.πP b
  have hin : ∀ x ∈ P, ∀ y, ⟪x, y⟫ = ⟪x, π y⟫ := fun x hx y => by
    rw [D.inn h x y, D.aP x hx, D.πi x hx, D.σP x hx]; simp
  have hap : ⟪a, p⟫ = 0 := D.aP p hpP
  have h2p : (2 : ℝ) • p ∈ R := by
    obtain ⟨t, ht⟩ := hl δ hδP
    have h1 : ⟪δ, b⟫ = ⟪δ, p⟫ := hin δ hδP b
    have h2 := h.two δ hδ
    have h3 : t * ⟪δ, p⟫ = 2 := by
      nth_rewrite 2 [ht] at h2; rwa [inner_smul_right] at h2
    have h0 := D.aP δ hδP
    rcases h.val hδ hb with ⟨-, h5⟩ | ⟨-, h5⟩ | h5 | h5 | h5
    · rw [h5, h0] at hab; norm_num at hab
    · rw [h5, inner_neg_right, h0] at hab; norm_num at hab
    · rw [← h1, h5, mul_one] at h3; rw [← h3, ← ht]; exact hδ
    · rw [← h1, h5, mul_zero] at h3; norm_num at h3
    · have h6 : t = -2 := by rw [← h1, h5] at h3; linarith
      have : (2 : ℝ) • p = -δ := by rw [ht, h6]; module
      rw [this]; exact h.neg hδ
  have hpp : ⟪p, p⟫ = 1 / 2 := by
    have := h.two _ h2p; rw [inner_smul_left, inner_smul_right] at this; simp only [conj_trivial] at this; linarith
  let S : Finset U := R.filter fun c => ⟪a, c⟫ = 1 ∧ π c = p
  have mS : ∀ c, c ∈ S ↔ c ∈ R ∧ ⟪a, c⟫ = 1 ∧ π c = p := fun c => Finset.mem_filter
  have pc : ∀ c, ⟪p, c⟫ = ⟪p, π c⟫ := hin p hpP
  let f : U := (1 / 2 : ℝ) • a + p
  let g : U := (1 / 2 : ℝ) • a - p
  have haa := h.two a D.aR
  have ff : ⟪f, f⟫ = 1 := by
    simp only [f, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hap, hpp, real_inner_comm a p, conj_trivial]; norm_num
  have gg : ⟪g, g⟫ = 1 := by
    simp only [g, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, hap, hpp, real_inner_comm a p, conj_trivial]; norm_num
  have fg : ⟪f, g⟫ = 0 := by
    simp only [f, g, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, hap, hpp, real_inner_comm a p, conj_trivial]; norm_num
  let F : Finset U := S.image fun c => c - f
  have mF : ∀ q, q ∈ F ↔ f + q ∈ S := fun q => by
    simp only [F, Finset.mem_image]
    exact ⟨by rintro ⟨c, hc, rfl⟩; rwa [add_sub_cancel], fun hq => ⟨_, hq, by abel⟩⟩
  have Fa : ∀ q ∈ F, ⟪a, q⟫ = 0 := fun q hq => by
    have h1 := ((mS _).1 ((mF q).1 hq)).2.1
    rw [inner_add_right] at h1
    have : ⟪a, f⟫ = 1 := by simp only [f, inner_add_right, inner_smul_right, haa, hap]; norm_num
    linarith
  have Fp : ∀ q ∈ F, ⟪p, q⟫ = 0 := fun q hq => by
    have h1 := ((mS _).1 ((mF q).1 hq)).2.2
    have h2 := pc (f + q)
    rw [h1, inner_add_right] at h2
    have : ⟪p, f⟫ = 1 / 2 := by simp only [f, inner_add_right, inner_smul_right, hpp, real_inner_comm a p, hap]; norm_num
    rw [hpp] at h2; linarith
  have Ff : ∀ q ∈ F, ⟪f, q⟫ = 0 := fun q hq => by simp only [f, inner_add_left, inner_smul_left, Fa q hq, Fp q hq]; simp
  have Fg : ∀ q ∈ F, ⟪g, q⟫ = 0 := fun q hq => by simp only [g, inner_sub_left, inner_smul_left, Fa q hq, Fp q hq]; simp
  have FR : ∀ q ∈ F, f + q ∈ R := fun q hq => ((mS _).1 ((mF q).1 hq)).1
  have F1 : ∀ q ∈ F, ⟪q, q⟫ = 1 := fun q hq => by
    have := h.two _ (FR q hq)
    rw [nn f q f q, real_inner_comm f q, Ff q hq, ff] at this; linarith
  have fgp : ∀ q, f + q - (2 : ℝ) • p = g + q := fun q => by simp only [f, g]; module
  have FgR : ∀ q ∈ F, g + q ∈ R := fun q hq => by
    rw [← fgp]; refine h.sub h2p (FR q hq) ?_
    rw [inner_smul_left, pc, ((mS _).1 ((mF q).1 hq)).2.2, hpp]; norm_num
  have afg : f + g = a := by simp only [f, g]; module
  have Fn : ∀ q ∈ F, -q ∈ F := fun q hq => by
    have e : f + -q = a - (g + q) := by rw [← afg]; abel
    refine (mF _).2 ((mS _).2 ⟨?_, ?_, ?_⟩)
    · rw [e]; refine h.sub (FgR q hq) D.aR ?_
      rw [real_inner_comm, inner_add_right, Fa q hq, add_zero]; simp only [g, inner_sub_right, inner_smul_right, haa, hap]; norm_num
    · rw [inner_add_right, inner_neg_right, Fa q hq]; simp only [f, inner_add_right, inner_smul_right, haa, hap]; norm_num
    · have h1 := ((mS _).1 ((mF q).1 hq)).2.2
      have h2 : π f = p := by simp only [f, map_add, map_smul, D.πa, D.πi p hpP]; simp
      rw [map_add, h2] at h1 ⊢
      rw [map_neg, add_eq_left.1 h1]; simp
  have fqq : ∀ q ∈ F, ∀ q' ∈ F, ⟪f + q, f + q'⟫ = 1 + ⟪q, q'⟫ := fun q hq q' hq' => by
    rw [nn f q f q', real_inner_comm f q, Ff q hq, Ff q' hq', ff]; ring
  have FF : ∀ q ∈ F, ∀ q' ∈ F, q' = q ∨ q' = -q ∨ ⟪q, q'⟫ = 0 := fun q hq q' hq' => by
    have h0 := fqq q hq q' hq'
    have h9 : (0 : ℝ) ≤ ⟪q' + q, q' + q⟫ := real_inner_self_nonneg
    have h8 : ⟪q' + q, q' + q⟫ = 2 + 2 * ⟪q, q'⟫ := by rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm q q', F1 q hq, F1 q' hq']; ring
    rcases h.val (FR q hq) (FR q' hq') with ⟨-, h1⟩ | ⟨h1, -⟩ | h1 | h1 | h1
    · left; exact add_left_cancel h1
    · exfalso; rw [h8] at h9; linarith
    · right; right; linarith
    · right; left
      have : ⟪q' + q, q' + q⟫ = 0 := by rw [h8]; linarith
      exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 this)
    · exfalso; rw [h8] at h9; linarith
  let Y : Finset U := {f, -f, g, -g} ∪ F
  have mY : ∀ y, y ∈ Y ↔ (y = f ∨ y = -f ∨ y = g ∨ y = -g) ∨ y ∈ F := fun y => by simp only [Y, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have Yf : f ∈ Y := (mY _).2 (Or.inl (Or.inl rfl))
  have Yf' : -f ∈ Y := (mY _).2 (Or.inl (Or.inr (Or.inl rfl)))
  have Yg : g ∈ Y := (mY _).2 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have Yg' : -g ∈ Y := (mY _).2 (Or.inl (Or.inr (Or.inr (Or.inr rfl))))
  have YF : ∀ q ∈ F, q ∈ Y := fun q hq => (mY _).2 (Or.inr hq)
  have Yn : ∀ y ∈ Y, -y ∈ Y := fun y hy => by
    rcases (mY y).1 hy with (rfl | rfl | rfl | rfl) | hq
    · exact Yf'
    · rw [neg_neg]; exact Yf
    · exact Yg'
    · rw [neg_neg]; exact Yg
    · exact YF _ (Fn _ hq)
  have Y1 : ∀ y ∈ Y, ⟪y, y⟫ = 1 := fun y hy => by
    rcases (mY y).1 hy with (rfl | rfl | rfl | rfl) | hq
    · exact ff
    · rw [inner_neg_neg]; exact ff
    · exact gg
    · rw [inner_neg_neg]; exact gg
    · exact F1 _ hq
  have gf : ⟪g, f⟫ = 0 := by rw [real_inner_comm]; exact fg
  have qf : ∀ q ∈ F, ⟪q, f⟫ = 0 := fun q hq => by rw [real_inner_comm]; exact Ff q hq
  have qg : ∀ q ∈ F, ⟪q, g⟫ = 0 := fun q hq => by rw [real_inner_comm]; exact Fg q hq
  have YY : ∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ y' = -y ∨ ⟪y, y'⟫ = 0 := fun y hy y' hy' => by
    rcases (mY y).1 hy with (rfl | rfl | rfl | rfl) | hq <;> rcases (mY y').1 hy' with (rfl | rfl | rfl | rfl) | hq'
    all_goals first
      | (left; rfl)
      | (right; left; first | rfl | exact (neg_neg _).symm)
      | (right; right; simp only [inner_neg_left, inner_neg_right, fg, gf, neg_zero, Ff _ ‹_›, Fg _ ‹_›, qf _ ‹_›, qg _ ‹_›]; done)
      | (right; right; simp only [inner_neg_left, inner_neg_right, fg, gf, neg_zero]; done)
      | exact FF _ hq _ hq'
  have g2p : f - g = (2 : ℝ) • p := by simp only [f, g]; module
  have YR : ∀ y ∈ Y, ∀ y' ∈ Y, ⟪y, y'⟫ = 0 → y + y' ∈ R := by
    have sym : ∀ y y', y + y' ∈ R → -y + -y' ∈ R := fun y y' hh => by have := h.neg hh; rwa [neg_add] at this
    have c1 : f + g ∈ R := by rw [afg]; exact D.aR
    have c2 : f + -g ∈ R := by rw [← sub_eq_add_neg, g2p]; exact h2p
    have fpos : ∀ y' ∈ Y, ⟪f, y'⟫ = 0 → f + y' ∈ R := fun y' hy' h0 => by
      rcases (mY y').1 hy' with (rfl | rfl | rfl | rfl) | hq'
      · rw [ff] at h0; norm_num at h0
      · rw [inner_neg_right, ff] at h0; norm_num at h0
      · exact c1
      · exact c2
      · exact FR _ hq'
    have gpos : ∀ y' ∈ Y, ⟪g, y'⟫ = 0 → g + y' ∈ R := fun y' hy' h0 => by
      rcases (mY y').1 hy' with (rfl | rfl | rfl | rfl) | hq'
      · rw [add_comm]; exact c1
      · have := sym _ _ c2; rwa [neg_neg, add_comm] at this
      · rw [gg] at h0; norm_num at h0
      · rw [inner_neg_right, gg] at h0; norm_num at h0
      · exact FgR _ hq'
    intro y hy y' hy' h0
    rcases (mY y).1 hy with (rfl | rfl | rfl | rfl) | hq
    · exact fpos y' hy' h0
    · have := sym _ _ (fpos (-y') (Yn _ hy') (by rw [inner_neg_right]; rwa [inner_neg_left] at h0)); rwa [neg_neg] at this
    · exact gpos y' hy' h0
    · have := sym _ _ (gpos (-y') (Yn _ hy') (by rw [inner_neg_right]; rwa [inner_neg_left] at h0)); rwa [neg_neg] at this
    · rcases (mY y').1 hy' with (rfl | rfl | rfl | rfl) | hq'
      · rw [add_comm]; exact FR _ hq
      · have := sym _ _ (FR _ (Fn _ hq)); rwa [neg_neg, add_comm] at this
      · rw [add_comm]; exact FgR _ hq
      · have := sym _ _ (FgR _ (Fn _ hq)); rwa [neg_neg, add_comm] at this
      · have h5 := h.sub (FR _ (Fn _ hq')) (FR _ hq) (by rw [fqq _ (Fn _ hq') _ hq, inner_neg_left, real_inner_comm, h0]; norm_num)
        have e : f + y - (f + -y') = y + y' := by abel
        rwa [e] at h5
  let T : U → Prop := fun ρ => ∃ y ∈ Y, ∃ y' ∈ Y, ⟪y, y'⟫ = 0 ∧ ρ = y + y'
  have Tn : ∀ ρ, T (-ρ) → T ρ := fun ρ ⟨y, hy, y', hy', h1, h2⟩ => ⟨-y, Yn y hy, -y', Yn y' hy', by rw [inner_neg_neg]; exact h1, by rw [← neg_add, ← h2, neg_neg]⟩
  have T1 : ∀ c ∈ R, ⟪a, c⟫ = 1 → T c := fun c hc h1 => by
    rcases hp c hc h1 with h2 | h2
    · have : f + (c - f) ∈ S := by rw [add_sub_cancel]; exact (mS c).2 ⟨hc, h1, h2⟩
      have hq := (mF _).2 this
      exact ⟨f, Yf, c - f, YF _ hq, Ff _ hq, by abel⟩
    · have h3 : c + (2 : ℝ) • p ∈ S := (mS _).2 ⟨h.add h2p hc (by rw [inner_smul_left, pc, h2, inner_neg_right, hpp]; norm_num), by rw [inner_add_right, inner_smul_right, hap, h1]; norm_num, by
        rw [map_add, map_smul, D.πi p hpP, h2]; module⟩
      have hq : c - g ∈ F := (mF _).2 (by have : f + (c - g) = c + (f - g) := by abel
                                          rw [this, g2p]; exact h3)
      exact ⟨g, Yg, c - g, YF _ hq, Fg _ hq, by abel⟩
  have T0 : ∀ ρ ∈ R, T ρ ∨ ∀ y ∈ Y, ⟪y, ρ⟫ = 0 := fun ρ hρ => by
    rcases h.val D.aR hρ with ⟨-, h3⟩ | ⟨-, h3⟩ | h3 | h3 | h3
    · left; exact ⟨f, Yf, g, Yg, fg, by rw [h3, afg]⟩
    · left; exact ⟨-f, Yf', -g, Yg', by rw [inner_neg_neg]; exact fg, by rw [h3, ← neg_add, afg]⟩
    · left; exact T1 ρ hρ h3
    · rcases D.rts ρ hρ h3 with hρP | hQ
      · left
        obtain ⟨t, ht⟩ := hl ρ hρP
        have h4 := h.two ρ hρ
        rw [ht, inner_smul_left, inner_smul_right, hpp] at h4
        simp only [conj_trivial] at h4
        have h5 : (t - 2) * (t + 2) = 0 := by linarith
        rcases mul_eq_zero.1 h5 with h6 | h6
        · exact ⟨f, Yf, -g, Yg', by rw [inner_neg_right, fg, neg_zero], by rw [ht, ← sub_eq_add_neg, g2p, sub_eq_zero.1 h6]⟩
        · exact ⟨-f, Yf', g, Yg, by rw [inner_neg_left, fg, neg_zero], by rw [ht, eq_neg_of_add_eq_zero_left h6, neg_smul, ← g2p]; abel⟩
      · have hpρ : ⟪p, ρ⟫ = 0 := D.PQ p hpP ρ hQ
        have hfρ : ⟪f, ρ⟫ = 0 := by simp only [f, inner_add_left, inner_smul_left, h3, hpρ]; simp
        have hgρ : ⟪g, ρ⟫ = 0 := by simp only [g, inner_sub_left, inner_smul_left, h3, hpρ]; simp
        by_cases hall : ∀ q ∈ F, ⟪q, ρ⟫ = 0
        · right; intro y hy
          rcases (mY y).1 hy with (rfl | rfl | rfl | rfl) | hq
          · exact hfρ
          · rw [inner_neg_left, hfρ, neg_zero]
          · exact hgρ
          · rw [inner_neg_left, hgρ, neg_zero]
          · exact hall _ hq
        · left
          push Not at hall
          have key : ∀ q ∈ F, ⟪ρ, f + q⟫ = 1 → T ρ := fun q hq h5 => by
            obtain ⟨a1, a2, a3⟩ := (mS _).1 ((mF q).1 hq)
            have h6 : f + (q - ρ) ∈ S := by
              have e : f + (q - ρ) = f + q - ρ := by abel
              rw [e]; exact (mS _).2 ⟨h.sub hρ a1 h5, by rw [inner_sub_right, a2, h3, sub_zero], by rw [map_sub, D.πQ ρ hQ, a3, sub_zero]⟩
            have hq' := (mF _).2 h6
            have e2 : ρ = q + -(q - ρ) := by abel
            refine ⟨q, YF q hq, -(q - ρ), YF _ (Fn _ hq'), ?_, e2⟩
            have h7 : ⟪q, ρ⟫ = 1 := by rw [inner_add_right, real_inner_comm, hfρ, zero_add, real_inner_comm] at h5; exact h5
            rw [inner_neg_right, inner_sub_right, F1 q hq, h7]; norm_num
          obtain ⟨q, hq, hq0⟩ := hall
          have h8 : ⟪ρ, f + q⟫ = ⟪q, ρ⟫ := by rw [inner_add_right, real_inner_comm, hfρ, zero_add, real_inner_comm]
          have h9 : ⟪a, f + q⟫ = 1 := ((mS _).1 ((mF q).1 hq)).2.1
          rcases h.val hρ (FR q hq) with ⟨-, h5⟩ | ⟨-, h5⟩ | h5 | h5 | h5
          · rw [h5, h3] at h9; norm_num at h9
          · rw [h5, inner_neg_right, h3] at h9; norm_num at h9
          · exact key q hq h5
          · rw [h8] at h5; exact absurd h5 hq0
          · refine key (-q) (Fn q hq) ?_
            rw [h8] at h5
            rw [inner_add_right, real_inner_comm, hfρ, zero_add, inner_neg_right, real_inner_comm, h5, neg_neg]
    · left; exact Tn _ (T1 _ (h.neg hρ) (by rw [inner_neg_right, h3, neg_neg]))
  have T2 : ∀ ρ ∈ R, T ρ := fun ρ hρ => by
    by_contra hbad
    let K : Submodule ℝ U := Submodule.span ℝ (Y : Set U)
    have hT : ∀ c, T c → c ∈ K := fun c ⟨y, hy, y', hy', _, e⟩ => by
      rw [e]; exact K.add_mem (Submodule.subset_span hy) (Submodule.subset_span hy')
    have hO : ∀ c, (∀ z ∈ Y, ⟪z, c⟫ = 0) → c ∈ Kᗮ := fun c hc => (Submodule.mem_orthogonal K c).2 fun u hu => by
      induction hu using Submodule.span_induction with
      | mem x hx => exact hc x hx
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul t x _ hx => rw [inner_smul_left, hx, mul_zero]
    rcases h.irr K fun c hc => (T0 c hc).imp (hT c) (hO c) with h1 | h1
    · have : a ∈ K := hT a ⟨f, Yf, g, Yg, fg, afg.symm⟩
      rw [h1, Submodule.mem_bot] at this; exact h.ne0 D.aR this
    · have h2 := hO ρ ((T0 ρ hρ).resolve_left hbad)
      rw [h1, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h2; exact h.ne0 hρ h2
  exact ⟨Y, Y1, Yn, YY, YR, T2⟩

end One

/-- **the dichotomy**: permutation coordinates, signed permutation coordinates, or the weighted second moment of each root is a scalar on its orthogonal space -/
theorem dich (h : RS R) (hn : 2 ≤ Module.finrank ℝ U) : CoordA R ∨ CoordD R ∨ ∀ a ∈ R, ∃ κ : ℝ, ∀ x, ⟪a, x⟫ = 0 → ∑ β ∈ R, ⟪a, β⟫ ^ 2 * ⟪β, x⟫ ^ 2 = κ * ⟪x, x⟫ := by
  by_cases hall : ∀ a ∈ R, ∃ κ : ℝ, ∀ x, ⟪a, x⟫ = 0 → ∑ β ∈ R, ⟪a, β⟫ ^ 2 * ⟪β, x⟫ ^ 2 = κ * ⟪x, x⟫
  · right; right; exact hall
  push Not at hall
  obtain ⟨a, ha, hno⟩ := hall
  have h2 := h.two a ha
  let K : Submodule ℝ U := (Submodule.span ℝ {a})ᗮ
  have mm : ∀ x, x ∈ K ↔ ⟪a, x⟫ = 0 := fun x => Submodule.mem_orthogonal_singleton_iff_inner_right
  let w : U → ℝ := fun β => ⟪a, β⟫ ^ 2
  have hw : ∀ s ∈ R, (s = a ∨ ⟪a, s⟫ = 0) → ∀ β ∈ R, w (sr s β) = w β := fun s hs hsa β _ => by
    rcases hsa with rfl | hsa
    · simp only [w, sr, inner_sub_right, inner_smul_right, h2]; ring
    · simp only [w, sr, inner_sub_right, inner_smul_right, hsa]; ring
  have hKK : ∀ x ∈ K, Op R w x ∈ K := fun x hx => by
    obtain ⟨c, hc⟩ := Op_eig h w ha (hw a ha (Or.inl rfl))
    rw [mm, ← Op_symm, hc, inner_smul_left, (mm x).1 hx, mul_zero]
  rcases split_or K (Op R w) (Op_symm w) hKK R (fun s hs hsK => Op_eig h w hs (hw s hs (Or.inr ((mm s).1 hsK)))) with ⟨c, hc⟩ | ⟨P, Q, hP, hQ, P0, Q0, PQ, hd, hr⟩
  · exfalso
    obtain ⟨x, hx, hne⟩ := hno c
    refine hne ?_
    have := Op_inner (R := R) w x x
    rw [hc x ((mm x).2 hx), inner_smul_left] at this
    simp only [conj_trivial] at this
    rw [this]; exact Finset.sum_congr rfl fun β _ => by simp only [w]; ring
  obtain ⟨π, σ, D⟩ := dec_of h ha hP hQ P0 Q0 PQ hd hr
  have hb : ∃ b ∈ R, ⟪a, b⟫ = 1 := by
    by_contra hb
    push Not at hb
    have h0 : ∀ c ∈ R, c ∈ Submodule.span ℝ {a} ∨ c ∈ (Submodule.span ℝ {a})ᗮ := fun c hc => by
      rcases h.val ha hc with ⟨-, h3⟩ | ⟨-, h3⟩ | h3 | h3 | h3
      · left; rw [h3]; exact Submodule.mem_span_singleton_self _
      · left; rw [h3]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self a)
      · exact absurd h3 (hb c hc)
      · right; exact (mm c).2 h3
      · exact absurd (by rw [inner_neg_right, h3, neg_neg]) (hb _ (h.neg hc))
    rcases h.irr _ h0 with h1 | h1
    · have : a ∈ Submodule.span ℝ {a} := Submodule.mem_span_singleton_self a
      rw [h1, Submodule.mem_bot] at this; exact h.ne0 ha this
    · have h3 := finrank_span_singleton (K := ℝ) (h.ne0 ha)
      rw [h1, finrank_top] at h3; omega
  obtain ⟨b, hb, hab⟩ := hb
  have main : ∀ {P Q : Submodule ℝ U} {π σ : U →ₗ[ℝ] U}, Dec R a P Q π σ → (∀ c ∈ R, ⟪a, c⟫ = 1 → π c = π b ∨ π c = -π b) → CoordA R ∨ CoordD R := fun {P Q π σ} D hp => by
    by_cases hP : ∃ δ ∈ R, δ ∈ P
    · obtain ⟨δ, h1, h2⟩ := hP; right; exact D.coordD h hb hab hp h1 h2
    · push Not at hP; left; exact D.coordA h hb hab hp hP
  have hpm : ∀ (f : U →ₗ[ℝ] U), (∀ x y, (f y = f x ∨ f y = -f x) → (f x = f y ∨ f x = -f y)) ∧ ∀ x y z, (f y = f x ∨ f y = -f x) → (f z = f y ∨ f z = -f y) → (f z = f x ∨ f z = -f x) := fun f =>
    ⟨fun x y h => by rcases h with h | h <;> simp [h], fun x y z h h' => by rcases h with h | h <;> rcases h' with h' | h' <;> simp [h, h']⟩
  rcases tot {c | c ∈ R ∧ ⟪a, c⟫ = 1} (fun x y => π y = π x ∨ π y = -π x) (fun x y => σ y = σ x ∨ σ y = -σ x) (hpm π).1 (hpm π).2 (hpm σ).1 (hpm σ).2 (fun x hx y hy => D.share h hx.1 hy.1 hx.2 hy.2) with h3 | h3
  · exact (main D fun c hc h1 => h3 b ⟨hb, hab⟩ c ⟨hc, h1⟩).imp id Or.inl
  · exact (main D.symm fun c hc h1 => h3 b ⟨hb, hab⟩ c ⟨hc, h1⟩).imp id Or.inl

/-- the trace of the second moment -/
theorem second_card (h : RS R) {c : ℝ} (hc : ∀ x, ∑ β ∈ R, ⟪β, x⟫ ^ 2 = c * ⟪x, x⟫) : c * Module.finrank ℝ U = 2 * R.card := by
  let e := stdOrthonormalBasis ℝ U
  have h1 : ∑ i, ∑ β ∈ R, ⟪β, e i⟫ ^ 2 = c * Module.finrank ℝ U := by
    rw [Finset.sum_congr rfl fun i _ => hc (e i)]
    simp [e.orthonormal.1, real_inner_self_eq_norm_sq, mul_comm]
  rw [← h1, Finset.sum_comm, Finset.sum_congr rfl fun β hβ => show ∑ i, ⟪β, e i⟫ ^ 2 = 2 from ?_]
  · simp [mul_comm]
  · rw [e.sum_sq_inner_left, ← real_inner_self_eq_norm_sq, h.two β hβ]

/-- **the numbers of the radial case** -/
theorem radial (h : RS R) (hn : 2 ≤ Module.finrank ℝ U) {c : ℝ} (hc : ∀ x, ∑ β ∈ R, ⟪β, x⟫ ^ 2 = c * ⟪x, x⟫) (hk : ∀ a ∈ R, ∃ κ : ℝ, ∀ x, ⟪a, x⟫ = 0 → ∑ β ∈ R, ⟪a, β⟫ ^ 2 * ⟪β, x⟫ ^ 2 = κ * ⟪x, x⟫) :
    c * (10 - Module.finrank ℝ U) = 12 * Module.finrank ℝ U + 24 := by
  obtain ⟨a, ha⟩ := h.ne
  have hb : ∃ b ∈ R, ⟪a, b⟫ = 1 := by
    by_contra hb
    push Not at hb
    have h0 : ∀ c ∈ R, c ∈ Submodule.span ℝ {a} ∨ c ∈ (Submodule.span ℝ {a})ᗮ := fun c hc => by
      rcases h.val ha hc with ⟨-, h3⟩ | ⟨-, h3⟩ | h3 | h3 | h3
      · left; rw [h3]; exact Submodule.mem_span_singleton_self _
      · left; rw [h3]; exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self a)
      · exact absurd h3 (hb c hc)
      · right; exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 h3
      · exact absurd (by rw [inner_neg_right, h3, neg_neg]) (hb _ (h.neg hc))
    rcases h.irr _ h0 with h1 | h1
    · have : a ∈ Submodule.span ℝ {a} := Submodule.mem_span_singleton_self a
      rw [h1, Submodule.mem_bot] at this; exact h.ne0 ha this
    · have h3 := finrank_span_singleton (K := ℝ) (h.ne0 ha)
      rw [h1, finrank_top] at h3; omega
  obtain ⟨b, hb, hab⟩ := hb
  obtain ⟨κ, hκ⟩ := hk a ha
  have haa := h.two a ha
  have hbb := h.two b hb
  have mix : ∀ x y, ∑ β ∈ R, ⟪β, x⟫ * ⟪β, y⟫ = c * ⟪x, y⟫ := fun x y => by
    have h1 := hc (x + y)
    have h2 : ∀ β : U, ⟪β, x + y⟫ ^ 2 = ⟪β, x⟫ ^ 2 + 2 * (⟪β, x⟫ * ⟪β, y⟫) + ⟪β, y⟫ ^ 2 := fun β => by rw [inner_add_right]; ring
    simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, hc] at h1
    rw [nn, real_inner_comm x y] at h1; linarith
  have pm : ∀ s ∈ R, ∀ (u v : U → ℝ), (∀ β ∈ R, β ≠ s → β ≠ -s → u β = v β) → ∑ β ∈ R, u β = ∑ β ∈ R, v β + (u s - v s) + (u (-s) - v (-s)) := fun s hs u v huv => by
    have h1 : ∑ β ∈ R, (u β - v β) = ∑ β ∈ ({s, -s} : Finset U), (u β - v β) := by
      symm; refine Finset.sum_subset ?_ fun β hβ hn => ?_
      · intro β hβ
        rcases Finset.mem_insert.1 hβ with rfl | hβ
        · exact hs
        · rw [Finset.mem_singleton.1 hβ]; exact h.neg hs
      · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [huv β hβ hn.1 hn.2, sub_self]
    have hss : s ≠ -s := fun e => h.ne0 hs (by have : (2 : ℝ) • s = 0 := by rw [two_smul]; nth_rewrite 1 [e]; simp
                                               exact (smul_eq_zero.1 this).resolve_left two_ne_zero)
    rw [Finset.sum_sub_distrib, Finset.sum_pair hss] at h1
    linarith
  have small : ∀ s ∈ R, ∀ β ∈ R, β ≠ s → β ≠ -s → ⟪β, s⟫ = 1 ∨ ⟪β, s⟫ = 0 ∨ ⟪β, s⟫ = -1 := fun s hs β hβ h1 h2 => by
    rcases h.val hβ hs with ⟨-, h3⟩ | ⟨-, h3⟩ | h3
    · exact absurd h3.symm h1
    · exact absurd (by rw [h3, neg_neg]) h2
    · exact h3
  have S4 : ∀ s ∈ R, ∑ β ∈ R, ⟪β, s⟫ ^ 4 = 2 * c + 24 := fun s hs => by
    rw [pm s hs _ (fun β => ⟪β, s⟫ ^ 2) (fun β hβ h1 h2 => by rcases small s hs β hβ h1 h2 with h3 | h3 | h3 <;> rw [h3] <;> norm_num), hc s, inner_neg_left, h.two s hs]; norm_num; ring
  have S31 : ∀ s ∈ R, ∀ x, ∑ β ∈ R, ⟪β, s⟫ ^ 3 * ⟪β, x⟫ = c * ⟪s, x⟫ + 12 * ⟪s, x⟫ := fun s hs x => by
    rw [pm s hs _ (fun β => ⟪β, s⟫ * ⟪β, x⟫) (fun β hβ h1 h2 => by rcases small s hs β hβ h1 h2 with h3 | h3 | h3 <;> rw [h3] <;> norm_num), mix, inner_neg_left, inner_neg_left, h.two s hs]; ring
  have S22 : ∑ β ∈ R, ⟪β, a⟫ ^ 2 * ⟪β, b⟫ ^ 2 = c + 12 := by
    have h1 := S4 _ (h.sub ha hb hab)
    have h2 : ∀ β : U, ⟪β, b - a⟫ ^ 4 = ⟪β, b⟫ ^ 4 - 4 * (⟪β, b⟫ ^ 3 * ⟪β, a⟫) + 6 * (⟪β, a⟫ ^ 2 * ⟪β, b⟫ ^ 2) - 4 * (⟪β, a⟫ ^ 3 * ⟪β, b⟫) + ⟪β, a⟫ ^ 4 := fun β => by rw [inner_sub_right]; ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S4 a ha, S4 b hb, S31 a ha, S31 b hb] at h1
    rw [real_inner_comm a b, hab] at h1; linarith
  have K1 : κ = c / 3 + 4 := by
    have h1 := hκ (b - (1 / 2 : ℝ) • a) (by rw [inner_sub_right, inner_smul_right, hab, haa]; norm_num)
    have h2 : ∀ β : U, ⟪a, β⟫ ^ 2 * ⟪β, b - (1 / 2 : ℝ) • a⟫ ^ 2 = ⟪β, a⟫ ^ 2 * ⟪β, b⟫ ^ 2 - ⟪β, a⟫ ^ 3 * ⟪β, b⟫ + (1 / 4) * ⟪β, a⟫ ^ 4 := fun β => by rw [inner_sub_right, inner_smul_right, real_inner_comm β a]; ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S4 a ha, S31 a ha, S22, hab] at h1
    have h3 : ⟪b - (1 / 2 : ℝ) • a, b - (1 / 2 : ℝ) • a⟫ = 3 / 2 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, hbb, hab, real_inner_comm a b, conj_trivial]; norm_num
    rw [h3] at h1; linarith
  have K2 : κ * (Module.finrank ℝ U - 1) = 3 * c - 12 := by
    let e := stdOrthonormalBasis ℝ U
    have t1 : ∀ i, ∑ β ∈ R, ⟪a, β⟫ ^ 2 * ⟪β, e i - (⟪a, e i⟫ / 2) • a⟫ ^ 2 = κ * (1 - ⟪a, e i⟫ ^ 2 / 2) := fun i => by
      rw [hκ _ (by rw [inner_sub_right, inner_smul_right, haa]; ring)]
      have : ⟪e i, e i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i]; norm_num
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, this, real_inner_comm a (e i), conj_trivial]; ring
    have t2 : ∑ i, κ * (1 - ⟪a, e i⟫ ^ 2 / 2) = κ * (Module.finrank ℝ U - 1) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div, e.sum_sq_inner_left, ← real_inner_self_eq_norm_sq, haa]; simp
    rw [← t2, ← Finset.sum_congr rfl fun i _ => t1 i, Finset.sum_comm]
    have t3 : ∀ β ∈ R, ∑ i, ⟪a, β⟫ ^ 2 * ⟪β, e i - (⟪a, e i⟫ / 2) • a⟫ ^ 2 = 2 * ⟪β, a⟫ ^ 2 - (1 / 2) * ⟪β, a⟫ ^ 4 := fun β hβ => by
      have : ∀ i, ⟪β, e i - (⟪a, e i⟫ / 2) • a⟫ = ⟪β - (⟪a, β⟫ / 2) • a, e i⟫ := fun i => by
        rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, real_inner_comm β a]; simp; ring
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun i _ => by rw [this i], e.sum_sq_inner_left, ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, haa, h.two β hβ, real_inner_comm β a, conj_trivial]; ring
    rw [Finset.sum_congr rfl t3, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, S4 a ha, hc a, haa]; ring
  rw [K1] at K2; linarith

/-- the second moment in signed permutation coordinates -/
theorem coordD_card {Y : Finset U} {c : ℝ} (hc : ∀ x, ∑ β ∈ R, ⟪β, x⟫ ^ 2 = c * ⟪x, x⟫) (Y1 : ∀ y ∈ Y, ⟪y, y⟫ = 1) (Yn : ∀ y ∈ Y, -y ∈ Y) (YY : ∀ y ∈ Y, ∀ y' ∈ Y, y' = y ∨ y' = -y ∨ ⟪y, y'⟫ = 0)
    (YR : ∀ y ∈ Y, ∀ y' ∈ Y, ⟪y, y'⟫ = 0 → y + y' ∈ R) (RY : ∀ ρ ∈ R, ∃ y ∈ Y, ∃ y' ∈ Y, ⟪y, y'⟫ = 0 ∧ ρ = y + y') {y : U} (hy : y ∈ Y) : c + 4 = 2 * Y.card := by
  have h1 := hc y
  rw [Y1 y hy, mul_one] at h1
  have hyn : y ≠ -y := fun e => by
    have h2 := Y1 y hy; have : ⟪y, y⟫ = -⟪y, y⟫ := by nth_rewrite 1 [e]; rw [inner_neg_left]
    linarith
  let Z := (Y.erase y).erase (-y)
  have mZ : ∀ z, z ∈ Z ↔ z ≠ -y ∧ z ≠ y ∧ z ∈ Y := fun z => by rw [Finset.mem_erase, Finset.mem_erase]
  have Z0 : ∀ z ∈ Z, ⟪y, z⟫ = 0 := fun z hz => (((YY y hy z ((mZ z).1 hz).2.2).resolve_left ((mZ z).1 hz).2.1).resolve_left ((mZ z).1 hz).1)
  have Zi : ∀ z ∈ Y, ⟪y, z⟫ = 0 → z ∈ Z := fun z hz h0 => (mZ z).2 ⟨fun e => by rw [e, inner_neg_right, Y1 y hy] at h0; norm_num at h0, fun e => by rw [e, Y1 y hy] at h0; norm_num at h0, hz⟩
  have cZ : Z.card + 2 = Y.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hyn.symm, Yn y hy⟩), Finset.card_erase_of_mem hy]
    have : 1 < Y.card := Finset.one_lt_card.2 ⟨y, hy, -y, Yn y hy, hyn⟩
    omega
  have h2 : ∑ β ∈ R, ⟪β, y⟫ ^ 2 = ∑ β ∈ (Z.image fun z => y + z) ∪ (Z.image fun z => -y + z), ⟪β, y⟫ ^ 2 := by
    symm; refine Finset.sum_subset ?_ fun β hβ hn => ?_
    · intro β hβ
      rcases Finset.mem_union.1 hβ with hβ | hβ <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hβ
      · exact YR y hy z ((mZ z).1 hz).2.2 (Z0 z hz)
      · exact YR _ (Yn y hy) z ((mZ z).1 hz).2.2 (by rw [inner_neg_left, Z0 z hz, neg_zero])
    · obtain ⟨u, hu, v, hv, huv, rfl⟩ := RY β hβ
      rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image] at hn
      have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
      have k1 : ∀ u ∈ Y, ∀ v ∈ Y, ⟪u, v⟫ = 0 → (¬ ∃ z ∈ Z, y + z = u + v) → (¬ ∃ z ∈ Z, -y + z = u + v) → ⟪u, y⟫ = 0 := fun u hu v hv huv n1 n2 => by
        rcases YY y hy u hu with rfl | rfl | h3
        · exact absurd ⟨v, Zi v hv huv, rfl⟩ n1
        · exact absurd ⟨v, Zi v hv (by rw [inner_neg_left] at huv; linarith), rfl⟩ n2
        · rw [real_inner_comm]; exact h3
      rw [inner_add_left, k1 u hu v hv huv hn.1 hn.2, k1 v hv u hu hvu (by rw [add_comm v u]; exact hn.1) (by rw [add_comm v u]; exact hn.2)]; norm_num
  rw [h2, Finset.sum_union, Finset.sum_image fun _ _ _ _ e => add_left_cancel e, Finset.sum_image fun _ _ _ _ e => add_left_cancel e, Finset.sum_congr rfl fun z hz => show ⟪y + z, y⟫ ^ 2 = 1 from ?_, Finset.sum_congr rfl fun z hz => show ⟪-y + z, y⟫ ^ 2 = 1 from ?_] at h1
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [← h1, ← cZ]; push_cast; ring
  · rw [inner_add_left, inner_neg_left, Y1 y hy, real_inner_comm, Z0 z hz]; norm_num
  · rw [inner_add_left, Y1 y hy, real_inner_comm, Z0 z hz]; norm_num
  · rw [Finset.disjoint_left]
    intro β h3 h4
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h3
    obtain ⟨z', hz', e⟩ := Finset.mem_image.1 h4
    have := congrArg (fun v => ⟪y, v⟫) e
    simp only [inner_add_right, inner_neg_right, Y1 y hy, Z0 z hz, Z0 z' hz'] at this; norm_num at this

end DegR

end
