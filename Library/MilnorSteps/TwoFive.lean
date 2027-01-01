/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.PerpLine

@[expose] public section

/-!
# Commutators with an eigenvalue of order `D` or 10

HAND PROOF. (1) `two_five`: let a commutator have the eigenvalues `r` on `τ x` and `r⁻¹` on `x`, with `r` of order 2 and `τ x` orthogonal to `x`. Then `r = -1`, and `x`, `τ x` span the plane, so the commutator is `-1` on the whole plane. Multiply it with a commutator that has an eigenvalue `r'` of order 5. The product has the eigenvalue `-r'`, which has the order 10. (2) `comm_or'`: let the invariant form `f` of degree `D = 20` or `30` have only simple zeros. It has exactly `D` zero lines, and the group permutes them. An element that fixes all lines is a scalar, and each other element fixes exactly two lines. By hypothesis each zero line has a stabiliser that is not trivial, and the lines of `x` and `y` are two different orbits of such lines outside the zeros. So by the count `klein3` there are exactly these three orbits, and `kl3` gives the possible orders of the stabilisers. In the first cases the orbit of `x` or of `y` has two lines and a stabiliser of order `D`; then `fin_step` gives a commutator with an eigenvalue of order `D`. In the last case the orbits have different stabiliser orders, and 2 and 5 are among them. The line orthogonal to `v` has the same stabiliser as the line of `v`, so it is in the same orbit, and some `τ` maps `v` to a vector orthogonal to `v`. So `comm_step` gives commutators with eigenvalues of order 2 and 5, and (1) applies.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open Fr1G3 N3RATL

open scoped LinearAlgebra.Projectivization

section un

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : Type} [Group N] [Finite N] [DistribMulAction N E] [UA N E]

/-- the commutator `[u, v]` -/
abbrev cm (u v : N) : N := u * v * u⁻¹ * v⁻¹

/-- from a line with a stabiliser of order 2 and one with a stabiliser of order 5: a product of two commutators with an eigenvalue of order 10 -/
theorem two_five (h2 : Module.finrank ℂ E = 2) {t : ℕ}
    (hT : ∀ e, e = 2 ∨ e = 5 → ∃ x : E, x ≠ 0 ∧ ∃ τ u : N, inner ℂ x (τ • x) = 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r e ∧ (cm u τ) • (τ • x) = r • (τ • x) ∧ (cm u τ) • x = r⁻¹ • x) :
    ∃ u v u' v' : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r 10 ∧ (cm u v * cm u' v') • w = r • w := by
  obtain ⟨x, hx, τ, u, ho, r, hr, h1, h3⟩ := hT 2 (Or.inl rfl)
  obtain ⟨y, hy, τ', u', ho', r', hr', h1', h3'⟩ := hT 5 (Or.inr rfl)
  have hr1 : r = -1 := by
    have h4 := hr.pow_eq_one
    have h5 := hr.ne_one (by norm_num)
    have h6 : (r - 1) * (r + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.1 h6 with h | h
    · exact absurd (sub_eq_zero.1 h) h5
    · exact eq_neg_of_add_eq_zero_left h
  subst hr1
  have hm : ∀ v : E, cm u τ • v = -v := fun v => by
    have hτ : τ • x ≠ 0 := (smul_ne_zero_iff_ne τ).2 hx
    obtain ⟨c, hc⟩ : ∃ c : ℂ, v - (inner ℂ x v / inner ℂ x x) • x = c • τ • x := by
      refine perp_line h2 hx hτ ho ?_
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (fun h => hx (inner_self_eq_zero.1 h)), sub_self]
    have hv : v = (inner ℂ x v / inner ℂ x x) • x + c • τ • x := by rw [← hc]; abel
    rw [hv, smul_add, UA.comm, UA.comm, h1, h3]
    norm_num
    abel
  refine ⟨u, τ, u', τ', τ' • y, (smul_ne_zero_iff_ne τ').2 hy, -r', ?_, ?_⟩
  · have h4 : IsPrimitiveRoot (-1 : ℂ) 2 := hr
    have h5 : orderOf ((-1 : ℂ) * r') = 2 * 5 := by
      rw [(Commute.all (-1 : ℂ) r').orderOf_mul_eq_mul_orderOf_of_coprime (by rw [← h4.eq_orderOf, ← hr'.eq_orderOf]; norm_num), ← h4.eq_orderOf, ← hr'.eq_orderOf]
    have h6 := IsPrimitiveRoot.orderOf ((-1 : ℂ) * r')
    rw [h5, neg_one_mul] at h6
    exact h6
  · rw [mul_smul, h1', hm, neg_smul]

/-- **No free zero, two orbits of special lines and `D = 20` or `30`**: a commutator with an eigenvalue of order `D`, or a product of two commutators with an eigenvalue of order 10. -/
theorem comm_or' (h2 : Module.finrank ℂ E = 2) {D : ℕ} (hL : D = 20 ∨ D = 30) {f : E → ℂ} [Iv N f] (hf : PolF D f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0)
    (nf : ∀ x : E, x ≠ 0 → f x = 0 → ∃ g : N, (∃ c : ℂ, g • x = c • x) ∧ ¬ Sca E g) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (fx : f x ≠ 0) (fy : f y ≠ 0)
    (sx : ∃ g : N, (∃ c : ℂ, g • x = c • x) ∧ ¬ Sca E g) (sy : ∃ g : N, (∃ c : ℂ, g • y = c • y) ∧ ¬ Sca E g) (hxy : ¬ ∃ g : N, ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y) :
    (∃ u v : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r D ∧ cm u v • w = r • w) ∨
      ∃ u v u' v' : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r 10 ∧ (cm u v * cm u' v') • w = r • w := by
  classical
  have hD : 3 ≤ D := by omega
  obtain ⟨Z, hZc, hZ⟩ := zeros h2 hf nd hx fx
  have hsc : ∀ g : N, pm E g = 1 → Sca E g := fun g hg => by
    by_contra h
    obtain ⟨p, q, -, h3⟩ := two_lines h2 g h
    have : Z ⊆ {p, q} := fun z _ => by
      have h4 : g • z = z := congrArg (fun e : Equiv.Perm (ℙ ℂ E) => e z) hg
      simpa using (h3 z).1 h4
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  let Nb := (pm E (N := N)).range
  have fR : Finite Nb := Finite.of_surjective _ (pm E (N := N)).rangeRestrict_surjective
  have : Fintype Nb := Fintype.ofFinite _
  have wtp : ∀ (v : E) (hv : v ≠ 0), (∃ g : N, (∃ c : ℂ, g • v = c • v) ∧ ¬ Sca E g) → 1 ≤ Fr1G3.wt Nb (Projectivization.mk ℂ v hv) := fun v hv ⟨g, h3, h4⟩ => by
    refine Finset.card_pos.2 ⟨⟨pm E g, g, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h4 (hsc g (congrArg Subtype.val h)), ?_⟩⟩
    exact (fix_iff g hv).2 h3
  have orb : ∀ z : ℙ ℂ E, MulAction.orbit Nb z = MulAction.orbit N z := fun z => by
    ext t
    constructor
    · rintro ⟨⟨_, g, rfl⟩, h⟩; exact ⟨g, h⟩
    · rintro ⟨g, h⟩; exact ⟨⟨_, g, rfl⟩, h⟩
  obtain ⟨z, hz, hZz, hall, hcard⟩ := klein3 (N := Nb) (P := ℙ ℂ E) (fun g hg => by
      obtain ⟨⟨_, g, rfl⟩, rfl⟩ : ∃ g' : Nb, g' = g := ⟨g, rfl⟩
      exact two_lines h2 g fun h => hg (Subtype.ext (pm_sca h))) Z (fun g z hz => by
      obtain ⟨_, g, rfl⟩ := g
      induction z using Projectivization.ind with
      | _ v hv =>
        change g • Projectivization.mk ℂ v hv ∈ Z
        rw [Projectivization.smul_mk, hZ, iv_eq f g v]
        exact (hZ v hv).1 hz) (fun z hz => by
      induction z using Projectivization.ind with
      | _ v hv => exact wtp v hv (nf v hv ((hZ v hv).1 hz))) (Finset.card_pos.1 (by omega)) (wtp x hx sx) (wtp y hy sy) (fun h => fx ((hZ x hx).1 h)) (fun h => fy ((hZ y hy).1 h)) (fun h => by
      rw [mem_Ob, orb] at h
      obtain ⟨g, hg⟩ := h
      have hg : g • Projectivization.mk ℂ x hx = Projectivization.mk ℂ y hy := hg
      rw [Projectivization.smul_mk] at hg
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 hg
      exact hxy ⟨g, c, c.ne_zero, hc.symm⟩)
  have hz1 : 1 ≤ Fr1G3.wt Nb z := by
    induction z using Projectivization.ind with
    | _ v hv => exact wtp v hv (nf v hv ((hZ v hv).1 hz))
  have fin : ∀ (v : E) (hv : v ≠ 0), Fr1G3.wt Nb (Projectivization.mk ℂ v hv) + 1 = D ∧ (Ob Nb (Projectivization.mk ℂ v hv)).card = 2 → ∃ u v : N, ∃ w : E, w ≠ 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r D ∧ cm u v • w = r • w :=
    fun v hv h => fin_step hsc (by omega) hv (by rw [← orb, ← ob_card]; exact h.2) (by rw [← h.1]; exact st_card _) h2
  have wx := wtp x hx sx; have wy := wtp y hy sy
  have key := kl3 (by rw [← hZc, hZz]; exact ob_mul (N := Nb) z) (ob_mul (N := Nb) (Projectivization.mk ℂ x hx)) (ob_mul (N := Nb) (Projectivization.mk ℂ y hy)) (by omega) (by omega) (by omega)
    (by rw [← hZc, hZz]; exact hcard) hL
  rcases key with h | h | h
  · exact Or.inl (fin x hx h)
  · exact Or.inl (fin y hy h)
  right
  have perp : ∀ (v d : E) (hv : v ≠ 0) (hd : d ≠ 0), inner ℂ v d = 0 → Fr1G3.wt Nb (Projectivization.mk ℂ d hd) = Fr1G3.wt Nb (Projectivization.mk ℂ v hv) := fun v d hv hd ho => by
    unfold Fr1G3.wt
    congr 1
    ext g
    obtain ⟨_, g, rfl⟩ := g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ?_
    change g • Projectivization.mk ℂ d hd = _ ↔ g • Projectivization.mk ℂ v hv = _
    rw [fix_iff, fix_iff]
    constructor
    · rintro ⟨c, hc⟩; exact perp_eig h2 g hd hv (by rw [← inner_conj_symm, ho, map_zero]) hc
    · rintro ⟨c, hc⟩; exact perp_eig h2 g hv hd ho hc
  have swap : ∀ (v : E) (hv : v ≠ 0), 1 ≤ Fr1G3.wt Nb (Projectivization.mk ℂ v hv) → (∀ p : ℙ ℂ E, Fr1G3.wt Nb p = Fr1G3.wt Nb (Projectivization.mk ℂ v hv) → p ∈ Ob Nb (Projectivization.mk ℂ v hv)) →
      ∃ τ : N, inner ℂ v (τ • v) = 0 := fun v hv h1 h3 => by
    obtain ⟨d, li, -⟩ := snd_vec h2 hv
    let d' := d - (inner ℂ v d / inner ℂ v v) • v
    have hd0 : d' ≠ 0 := fun h0 => (LinearIndependent.pair_iff' hv).1 li _ (sub_eq_zero.1 h0).symm
    have ho : inner ℂ v d' = 0 := by
      change inner ℂ v (d - _) = 0
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ (fun h => hv (inner_self_eq_zero.1 h)), sub_self]
    have h4 := h3 _ (perp v d' hv hd0 ho)
    rw [mem_Ob, orb] at h4
    obtain ⟨τ, hτ⟩ := h4
    have hτ : τ • Projectivization.mk ℂ v hv = Projectivization.mk ℂ d' hd0 := hτ
    rw [Projectivization.smul_mk] at hτ
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 hτ
    exact ⟨τ, by rw [← hc, inner_smul_right, ho, mul_zero]⟩
  have wOb : ∀ p q : ℙ ℂ E, p ∈ Ob Nb q → Fr1G3.wt Nb p = Fr1G3.wt Nb q := fun p q h => by
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 h; exact wt_smul g q
  have get : ∀ (v : E) (hv : v ≠ 0) (e : ℕ), Fr1G3.wt Nb (Projectivization.mk ℂ v hv) + 1 = e → 1 ≤ Fr1G3.wt Nb (Projectivization.mk ℂ v hv) →
      (∀ p : ℙ ℂ E, Fr1G3.wt Nb p = Fr1G3.wt Nb (Projectivization.mk ℂ v hv) → p ∈ Ob Nb (Projectivization.mk ℂ v hv)) →
      ∃ x : E, x ≠ 0 ∧ ∃ τ u : N, inner ℂ x (τ • x) = 0 ∧ ∃ r : ℂ, IsPrimitiveRoot r e ∧ (cm u τ) • (τ • x) = r • (τ • x) ∧ (cm u τ) • x = r⁻¹ • x := fun v hv e he h1 h3 => by
    obtain ⟨τ, ho⟩ := swap v hv h1 h3
    obtain ⟨u, r, hr⟩ := comm_step (D := e) hsc hv τ ho ((st_card (N := Nb) (Projectivization.mk ℂ v hv)).trans he) h2
    exact ⟨v, hv, τ, u, ho, r, hr⟩
  have zv : ∃ (v : E) (hv : v ≠ 0), z = Projectivization.mk ℂ v hv := by
    induction z using Projectivization.ind with
    | _ v hv => exact ⟨v, hv, rfl⟩
  obtain ⟨v, hv, rfl⟩ := zv
  refine two_five h2 (t := 0) fun e he => ?_
  have hallw : ∀ p : ℙ ℂ E, 1 ≤ Fr1G3.wt Nb p → (p ∈ Ob Nb (Projectivization.mk ℂ x hx) ∧ Fr1G3.wt Nb p = Fr1G3.wt Nb (Projectivization.mk ℂ x hx)) ∨ (p ∈ Ob Nb (Projectivization.mk ℂ y hy) ∧ Fr1G3.wt Nb p = Fr1G3.wt Nb (Projectivization.mk ℂ y hy)) ∨
      (p ∈ Ob Nb (Projectivization.mk ℂ v hv) ∧ Fr1G3.wt Nb p = Fr1G3.wt Nb (Projectivization.mk ℂ v hv)) := fun p hp => by
    rcases hall p hp with h | h | h
    · exact Or.inl ⟨h, wOb _ _ h⟩
    · exact Or.inr (Or.inl ⟨h, wOb _ _ h⟩)
    · exact Or.inr (Or.inr ⟨h, wOb _ _ h⟩)
  have cx : Fr1G3.wt Nb (Projectivization.mk ℂ x hx) ≠ Fr1G3.wt Nb (Projectivization.mk ℂ y hy) ∧ Fr1G3.wt Nb (Projectivization.mk ℂ x hx) ≠ Fr1G3.wt Nb (Projectivization.mk ℂ v hv) ∧ Fr1G3.wt Nb (Projectivization.mk ℂ y hy) ≠ Fr1G3.wt Nb (Projectivization.mk ℂ v hv) := by
    omega
  have : Fr1G3.wt Nb (Projectivization.mk ℂ x hx) + 1 = e ∨ Fr1G3.wt Nb (Projectivization.mk ℂ y hy) + 1 = e ∨ Fr1G3.wt Nb (Projectivization.mk ℂ v hv) + 1 = e := by omega
  rcases this with h1 | h1 | h1
  · refine get x hx e h1 wx fun p hp => ?_
    rcases hallw p (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · omega
    · omega
  · refine get y hy e h1 wy fun p hp => ?_
    rcases hallw p (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · omega
    · exact h
    · omega
  · refine get v hv e h1 hz1 fun p hp => ?_
    rcases hallw p (by omega) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · omega
    · omega
    · exact h

end un

end PLUF

end
