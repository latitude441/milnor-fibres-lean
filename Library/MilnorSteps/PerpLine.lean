/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.ThreadedCycles
public import Library.MilnorTools.OvSimpleIff

@[expose] public section

/-!
# Special lines in a plane, and a commutator with a given eigenvalue

HAND PROOF. (1) `kl3`: the integer solutions of the equation for the lengths of three special orbits, with one length equal to 20 or 30, are found by cases on small values. (2) `klein3`: let a finite group act so that each element `≠ 1` fixes exactly two points. Count the pairs (element `≠ 1`, fixed point) in two ways. If an invariant set `Z` of points with a stabiliser `≠ 1` misses two different orbits of such points, there are exactly three orbits, `Z` is one of them, and the sum of the lengths of the three orbits is the order of the group plus 2. (3) `perp_line`, `perp_eig`: in a
complex plane with an invariant inner product the vectors orthogonal to `x ≠ 0` are one line, and an element that keeps the line of `x` keeps the orthogonal line. (4) `comm_step`: let `τ x` be orthogonal to `x`, and let the stabiliser of the line of `x` have the order `D` modulo scalars. An element `g` of the stabiliser has `g x = α x` and `g τ x = β τ x` by (3), and `α/β` depends only on `g` modulo scalars. The map `g ↦ α/β` is an injective homomorphism to the nonzero complex numbers. So the stabiliser is cyclic, and for a generator `u` the ratio is a primitive `D`-th root of
unity. The commutator `u τ u⁻¹ τ⁻¹` multiplies `τ x` by `r = β/α`, and it multiplies `x` by `r⁻¹`, because `τ` maps the orthogonal line back to the line of `x`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false


set_option maxHeartbeats 1000000

noncomputable section

namespace PLUF

open Finset Fr1G3

section arith

theorem kl3 {n D A B a b e : ℕ} (h1 : D * e = n) (h2 : A * a = n) (h3 : B * b = n) (ha : 2 ≤ a) (hb : 2 ≤ b) (he : 2 ≤ e) (h : D + A + B = n + 2) (hD : D = 20 ∨ D = 30) :
    (a = D ∧ A = 2) ∨ (b = D ∧ B = 2) ∨ (e = 3 ∧ a = 2 ∧ b = 5) ∨ (e = 3 ∧ a = 5 ∧ b = 2) ∨ (e = 2 ∧ a = 3 ∧ b = 5) ∨ (e = 2 ∧ a = 5 ∧ b = 3) := by
  have l : ∀ {x y k : ℕ}, x * y = n → k ≤ y → k * x ≤ n := fun {x y k} h hk => by rw [← h, mul_comm]; exact Nat.mul_le_mul_left _ hk
  have a2 := l h2 ha; have b2 := l h3 hb; have e2 := l h1 he
  by_cases ea : a = 2
  · subst ea
    by_cases eb : b = 2
    · subst eb; omega
    by_cases ee : e = 2
    · subst ee; right; left
      have : B = 2 := by omega
      subst this; omega
    have b3 := l (k := 3) h3 (by omega); have e3 := l (k := 3) h1 (by omega)
    have b6 : b ≤ 5 := by by_contra h'; have := l (k := 6) h3 (by omega); omega
    have e6 : e ≤ 5 := by by_contra h'; have := l (k := 6) h1 (by omega); omega
    interval_cases b <;> interval_cases e <;> omega
  · have a3 := l (k := 3) h2 (by omega)
    by_cases eb : b = 2
    · subst eb
      by_cases ee : e = 2
      · subst ee; left
        have : A = 2 := by omega
        subst this; omega
      have e3 := l (k := 3) h1 (by omega)
      have b6 : a ≤ 5 := by by_contra h'; have := l (k := 6) h2 (by omega); omega
      have e6 : e ≤ 5 := by by_contra h'; have := l (k := 6) h1 (by omega); omega
      interval_cases a <;> interval_cases e <;> omega
    · have b3 := l (k := 3) h3 (by omega)
      by_cases ee : e = 2
      · subst ee
        have b6 : a ≤ 5 := by by_contra h'; have := l (k := 6) h2 (by omega); omega
        have e6 : b ≤ 5 := by by_contra h'; have := l (k := 6) h3 (by omega); omega
        interval_cases a <;> interval_cases b <;> omega
      · have e3 := l (k := 3) h1 (by omega); omega

end arith

section kl

variable {N P : Type} [Group N] [Fintype N] [DecidableEq N] [MulAction N P] [DecidableEq P]

theorem klein3 (h2 : ∀ g : N, g ≠ 1 → ∃ p q : P, p ≠ q ∧ ∀ x, g • x = x ↔ x = p ∨ x = q) (Z : Finset P) (hZ : ∀ (g : N), ∀ x ∈ Z, g • x ∈ Z) (hZs : ∀ x ∈ Z, 1 ≤ wt N x) (hZ0 : Z.Nonempty)
    {a b : P} (ha : 1 ≤ wt N a) (hb : 1 ≤ wt N b) (haZ : a ∉ Z) (hbZ : b ∉ Z) (hab : b ∉ Ob N a) :
    ∃ z ∈ Z, Z = Ob N z ∧ (∀ x : P, 1 ≤ wt N x → x ∈ Ob N a ∨ x ∈ Ob N b ∨ x ∈ Ob N z) ∧ (Ob N z).card + (Ob N a).card + (Ob N b).card = Fintype.card N + 2 := by
  classical
  have : Nonempty P := ⟨a⟩
  choose! p q hpq hF using h2
  let Ex : Finset P := (univ.filter fun g : N => g ≠ 1).biUnion fun g => {p g, q g}
  have hEx : ∀ x : P, x ∈ Ex ↔ 1 ≤ wt N x := fun x => by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, wt, card_pos]
    simp only [Ex, mem_biUnion, mem_filter, mem_univ, true_and, Finset.Nonempty, mem_insert, mem_singleton]
    exact exists_congr fun g => and_congr_right fun h => (hF g h x).symm
  have hs : ∑ x ∈ Ex, wt N x + 2 = 2 * Fintype.card N := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ.filter fun g : N => g ≠ 1) (t := Ex) (r := fun g x => g • x = x)
    have h3 : ∀ x : P, ((univ.filter fun g : N => g ≠ 1).bipartiteBelow (fun g x => g • x = x) x).card = wt N x := fun x => by
      unfold bipartiteBelow wt; rw [filter_filter]
    have h4 : ∀ g ∈ (univ.filter fun g : N => g ≠ 1), (Ex.bipartiteAbove (fun g x => g • x = x) g).card = 2 := fun g hg => by
      have hg1 := (mem_filter.1 hg).2
      rw [← card_pair (hpq g hg1)]
      congr 1
      ext x
      simp only [bipartiteAbove, mem_filter, hF g hg1, mem_insert, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨mem_biUnion.2 ⟨g, hg, by simpa using h⟩, h⟩⟩
    rw [sum_congr rfl h4, sum_const, smul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ] at h1
    have h6 : (Fintype.card N - 1) * 2 = ∑ x ∈ Ex, wt N x := h1.trans (sum_congr rfl fun x _ => show _ = wt N x by unfold wt; congr 1; ext g; simp [bipartiteBelow])
    have := Fintype.card_pos (α := N)
    omega
  have sub : ∀ x : P, 1 ≤ wt N x → Ob N x ⊆ Ex := fun x hx y hy => by
    obtain ⟨g, -, rfl⟩ := mem_image.1 hy
    exact (hEx _).2 (by rw [wt_smul]; exact hx)
  have dj : ∀ x y : P, y ∉ Ob N x → Disjoint (Ob N x) (Ob N y) := fun x y h => disjoint_left.2 fun z h1 h3 => h (by
    rw [mem_Ob] at h1 h3 ⊢
    rw [← MulAction.orbit_eq_iff.2 h1]
    exact MulAction.mem_orbit_symm.1 h3)
  have zO : ∀ x ∈ Z, Ob N x ⊆ Z := fun x hx y hy => by obtain ⟨g, -, rfl⟩ := mem_image.1 hy; exact hZ g x hx
  have nO : ∀ x ∉ Z, ∀ z ∈ Z, z ∉ Ob N x := fun x hx z hz h => hx (zO z hz (mem_Ob.2 (MulAction.mem_orbit_symm.1 (mem_Ob.1 h))))
  obtain ⟨z, hz⟩ := hZ0
  have d1 := dj a b hab
  have d2 := dj a z (nO a haZ z hz)
  have d3 := dj b z (nO b hbZ z hz)
  have d4 : Disjoint (Ob N a ∪ Ob N b) (Ob N z) := disjoint_union_left.2 ⟨d2, d3⟩
  have s1 := ob_sum (N := N) a; have s2 := ob_sum (N := N) b; have s3 := ob_sum (N := N) z
  have k1 := ob_half ha; have k2 := ob_half hb; have k3 := ob_half (hZs z hz)
  have hT : (Ob N a ∪ Ob N b) ∪ Ob N z ⊆ Ex := union_subset (union_subset (sub a ha) (sub b hb)) (sub z (hZs z hz))
  have sT : ∑ x ∈ (Ob N a ∪ Ob N b) ∪ Ob N z, wt N x = ∑ x ∈ Ob N a, wt N x + ∑ x ∈ Ob N b, wt N x + ∑ x ∈ Ob N z, wt N x := by
    rw [sum_union d4, sum_union d1]
  have all : ∀ x ∈ Ex, x ∈ (Ob N a ∪ Ob N b) ∪ Ob N z := fun x hx => by
    by_contra h
    simp only [mem_union, not_or] at h
    have hx1 := (hEx x).1 hx
    have d5 : Disjoint ((Ob N a ∪ Ob N b) ∪ Ob N z) (Ob N x) := disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨dj a x h.1.1, dj b x h.1.2⟩, dj z x h.2⟩
    have := sum_le_sum_of_subset (f := wt N) (union_subset hT (sub x hx1))
    rw [sum_union d5, sT] at this
    have s4 := ob_sum (N := N) x; have k4 := ob_half hx1
    omega
  have eT := Finset.Subset.antisymm hT all
  rw [← eT, sT] at hs
  have eZ : Z = Ob N z := Finset.Subset.antisymm (fun x hx => by
    have h1 := all x ((hEx x).2 (hZs x hx))
    simp only [mem_union] at h1
    exact h1.resolve_left fun h => h.elim (nO a haZ x hx) (nO b hbZ x hx)) (zO z hz)
  refine ⟨z, hz, eZ, fun x hx => ?_, by omega⟩
  have h1 := all x ((hEx x).2 hx)
  simp only [mem_union] at h1
  tauto

end kl

open N3RATL

open scoped LinearAlgebra.Projectivization

section un

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {N : Type} [Group N] [DistribMulAction N E] [UA N E]

theorem inner_sm (g : N) (x y : E) : inner ℂ (g • x) (g • y) = inner ℂ x y := (lis (E := E) g).inner_map_map x y

/-- in a plane the vectors orthogonal to `x ≠ 0` are the multiples of one of them -/
theorem perp_line (h2 : Module.finrank ℂ E = 2) {x d y : E} (hx : x ≠ 0) (hd : d ≠ 0) (ho : inner ℂ x d = 0) (hy : inner ℂ x y = 0) : ∃ c : ℂ, y = c • d := by
  have h1 : Module.finrank ℂ (ℂ ∙ x)ᗮ = 1 := by
    have h3 := Submodule.finrank_add_finrank_orthogonal (𝕜 := ℂ) (ℂ ∙ x)
    rw [finrank_span_singleton hx] at h3; omega
  have hd' : (⟨d, Submodule.mem_orthogonal_singleton_iff_inner_right.2 ho⟩ : (ℂ ∙ x)ᗮ) ≠ 0 := fun h => hd (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hd').1 h1 ⟨y, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hy⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem eig_ne (g : N) {y : E} {c : ℂ} (hy : y ≠ 0) (h : g • y = c • y) : c ≠ 0 := fun h0 => (smul_ne_zero_iff_ne g).2 hy (by rw [h, h0, zero_smul])

/-- an element that keeps the line of `x` keeps the orthogonal line -/
theorem perp_eig (h2 : Module.finrank ℂ E = 2) (g : N) {x d : E} (hx : x ≠ 0) (hd : d ≠ 0) (ho : inner ℂ x d = 0) {α : ℂ} (h : g • x = α • x) : ∃ β : ℂ, g • d = β • d := by
  have h1 := inner_sm (E := E) g x d
  rw [h, inner_smul_left, ho] at h1
  exact perp_line h2 hx hd ho ((mul_eq_zero.1 h1).resolve_left (by simpa using eig_ne g hx h))

theorem comm_step [Finite N] (hsc : ∀ g : N, pm E g = 1 → Sca E g) {D : ℕ} {x : E} (hx : x ≠ 0) (τ : N) (ho : inner ℂ x (τ • x) = 0)
    (hS : Nat.card (MulAction.stabilizer (pm E (N := N)).range (Projectivization.mk ℂ x hx)) = D) (h2 : Module.finrank ℂ E = 2) :
    ∃ u : N, ∃ r : ℂ, IsPrimitiveRoot r D ∧ (u * τ * u⁻¹ * τ⁻¹) • (τ • x) = r • (τ • x) ∧ (u * τ * u⁻¹ * τ⁻¹) • x = r⁻¹ • x := by
  classical
  set a := Projectivization.mk ℂ x hx with ha
  have hba : ∀ c : ℂ, c • x ≠ τ • x := fun c hc => by
    rw [← hc, inner_smul_right] at ho
    rcases mul_eq_zero.1 ho with h | h
    · exact (smul_ne_zero_iff_ne τ).2 hx (by rw [← hc, h, zero_smul])
    · exact hx (inner_self_eq_zero.1 h)
  have hx' : τ • x ≠ 0 := (smul_ne_zero_iff_ne τ).2 hx
  have li : LinearIndependent ℂ ![x, τ • x] := by
    rw [LinearIndependent.pair_iff' hx]
    exact fun c hc => hba c hc
  have sp : ∀ y : E, ∃ s t : ℂ, y = s • x + t • τ • x := fun y => by
    have := li.span_eq_top_of_card_eq_finrank' (by simp [h2])
    have hy : y ∈ Submodule.span ℂ (Set.range ![x, τ • x]) := this ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union, Submodule.mem_span_pair] at hy
    obtain ⟨s, t, h⟩ := hy
    exact ⟨s, t, h.symm⟩
  have nz : ∀ (g : N) (y : E) (c : ℂ), y ≠ 0 → g • y = c • y → c ≠ 0 := fun g y c hy h h0 => (smul_ne_zero_iff_ne g).2 hy (by rw [h, h0, zero_smul])
  have eg : ∀ g : N, g • a = a → ∃ α β : ℂ, g • x = α • x ∧ g • τ • x = β • τ • x := fun g hg => by
    obtain ⟨α, h1⟩ := (fix_iff g hx).1 hg
    obtain ⟨β, h4⟩ := perp_eig h2 g hx hx' ho h1
    exact ⟨α, β, h1, h4⟩
  let St := MulAction.stabilizer (pm E (N := N)).range a
  have lift : ∀ s : St, ∃ g : N, pm E g = s.1.1 ∧ ∃ α β : ℂ, g • x = α • x ∧ g • τ • x = β • τ • x := fun s => by
    obtain ⟨g, hg⟩ := s.1.2
    refine ⟨g, hg, eg g ?_⟩
    have h1 : s.1.1 a = a := s.2
    rw [← hg] at h1; exact h1
  choose G hG al be hal hbe using lift
  have a0 : ∀ s, al s ≠ 0 := fun s => nz _ _ _ hx (hal s)
  have b0 : ∀ s, be s ≠ 0 := fun s => nz _ _ _ hx' (hbe s)
  have rat : ∀ (g g' : N) (α β α' β' : ℂ), pm E g = pm E g' → g • x = α • x → g • τ • x = β • τ • x → g' • x = α' • x → g' • τ • x = β' • τ • x → β ≠ 0 → β' ≠ 0 → α / β = α' / β' :=
    fun g g' α β α' β' hp h1 h3 h4 h5 hb1 hb2 => by
      obtain ⟨c, hc⟩ := hsc (g⁻¹ * g') (by rw [map_mul, map_inv, hp, inv_mul_cancel])
      have e : ∀ (y : E) (γ γ' : ℂ), y ≠ 0 → g • y = γ • y → g' • y = γ' • y → γ' = c * γ := fun y γ γ' hy k1 k2 => by
        have k3 : g' • y = g • (g⁻¹ * g') • y := by rw [smul_smul, mul_inv_cancel_left]
        rw [hc, UA.comm, k1, k2, smul_smul] at k3
        exact smul_left_injective ℂ hy k3
      rw [e x α α' hx h1 h4, e _ β β' hx' h3 h5]
      have c0 : c ≠ 0 := fun h => hb2 (by rw [e _ β β' hx' h3 h5, h, zero_mul])
      rw [mul_div_mul_left _ _ c0]
  let ψ : St →* ℂ := {
    toFun := fun s => al s / be s
    map_one' := by
      have := rat (G 1) 1 (al 1) (be 1) 1 1 (by rw [hG, map_one]; rfl) (hal 1) (hbe 1) (by rw [one_smul, one_smul]) (by rw [one_smul, one_smul]) (b0 1) one_ne_zero
      rw [this, div_one]
    map_mul' := fun s s' => by
      have := rat (G (s * s')) (G s * G s') (al (s * s')) (be (s * s')) (al s * al s') (be s * be s') (by rw [hG, map_mul, hG, hG]; rfl) (hal _) (hbe _)
        (by rw [mul_smul, hal, UA.comm, hal, smul_smul, mul_comm]) (by rw [mul_smul, hbe, UA.comm, hbe, smul_smul, mul_comm]) (b0 _) (mul_ne_zero (b0 _) (b0 _))
      rw [this, mul_div_mul_comm] }
  have hψ : Function.Injective ψ := fun s s' h => by
    have h : al s / be s = al s' / be s' := h
    rw [div_eq_div_iff (b0 _) (b0 _)] at h
    refine Subtype.ext (Subtype.ext ?_)
    rw [← hG, ← hG]
    refine Equiv.ext fun y => ?_
    induction y using Projectivization.ind with
    | _ v hv =>
      change G s • Projectivization.mk ℂ v hv = G s' • Projectivization.mk ℂ v hv
      rw [Projectivization.smul_mk, Projectivization.smul_mk]
      refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨be s / be s', ?_⟩
      obtain ⟨m, n, rfl⟩ := sp v
      have e1 : be s / be s' * al s' = al s := by rw [div_mul_eq_mul_div, div_eq_iff (b0 _), h, mul_comm]
      have e2 : be s / be s' * be s' = be s := div_mul_cancel₀ _ (b0 _)
      rw [smul_add (G s), smul_add (G s'), UA.comm (G s), UA.comm (G s), UA.comm (G s'), UA.comm (G s'), hal, hbe, hal, hbe, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2
      · rw [← e1]; ring
      · conv_rhs => rw [← e2]
        ring
  have fR : Finite (pm E (N := N)).range := Finite.of_surjective _ (pm E (N := N)).rangeRestrict_surjective
  have fN : Finite St := inferInstance
  have cy : IsCyclic St := isCyclic_of_injective_ringHom ψ hψ
  obtain ⟨s, hs⟩ := cy.exists_ofOrder_eq_natCard
  have hr : IsPrimitiveRoot (al s / be s) D := by
    have h1 : orderOf (ψ s) = D := by rw [orderOf_injective ψ hψ, hs]; exact hS
    rw [← h1]; exact IsPrimitiveRoot.orderOf _
  have h5 : (G s)⁻¹ • x = (al s)⁻¹ • x := by
    rw [inv_smul_eq_iff, UA.comm, hal, smul_smul, inv_mul_cancel₀ (a0 s), one_smul]
  have h6 : (G s)⁻¹ • τ • x = (be s)⁻¹ • τ • x := by
    rw [inv_smul_eq_iff, UA.comm, hbe, smul_smul, inv_mul_cancel₀ (b0 s), one_smul]
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, τ⁻¹ • x = γ • τ • x := by
    obtain ⟨c, hc⟩ : ∃ c : ℂ, τ • τ • x = c • x := by
      have h7 : inner ℂ (τ • x) (τ • τ • x) = 0 := (inner_sm τ x (τ • x)).trans ho
      exact perp_line h2 hx' hx (by rw [← inner_conj_symm, ho, map_zero]) h7
    have c0 : c ≠ 0 := fun h => (smul_ne_zero_iff_ne τ).2 hx' (by rw [hc, h, zero_smul])
    refine ⟨c⁻¹, ?_⟩
    rw [inv_smul_eq_iff, UA.comm, hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have h8 : τ • γ • τ • x = x := by rw [← hγ, smul_inv_smul]
  refine ⟨G s, _, hr.inv, ?_, ?_⟩
  · rw [mul_smul, inv_smul_smul, mul_smul, h5, mul_smul, UA.comm, UA.comm, hbe, smul_smul, inv_div, div_eq_mul_inv, mul_comm]
  · rw [mul_smul, hγ, mul_smul, UA.comm, h6, mul_smul, smul_comm γ, UA.comm, h8, UA.comm, hal, smul_smul, inv_inv, div_eq_mul_inv, mul_comm]

end un

end PLUF

end
