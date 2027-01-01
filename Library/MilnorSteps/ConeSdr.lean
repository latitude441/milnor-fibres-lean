/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FermatFibBouquet

@[expose] public section

noncomputable section

open N3REC MILROT Topology

open scoped unitInterval

namespace PLF5

/-- homotopic by an equivariant homotopy that is constant at the points of `S` -/
def GHoR (G : Type) [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] (S : Set X) (f f' : C(X, X)) : Prop :=
  ∃ H : f.Homotopy f', (∀ (g : G) t x, H (t, g • x) = g • H (t, x)) ∧ ∀ t, ∀ x ∈ S, H (t, x) = x

theorem GHoR.trans {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] {S : Set X} {f f' f'' : C(X, X)} (h : GHoR G S f f') (h' : GHoR G S f' f'') : GHoR G S f f'' := by
  obtain ⟨H, h1, h2⟩ := h
  obtain ⟨K, k1, k2⟩ := h'
  refine ⟨H.trans K, fun g t x => ?_, fun t x hx => ?_⟩
  · rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    dsimp only
    split_ifs
    · exact h1 g _ x
    · exact k1 g _ x
  · rw [ContinuousMap.Homotopy.trans_apply]
    dsimp only
    split_ifs
    · exact h2 _ x hx
    · exact k2 _ x hx

/-- the abstract step. Let r be an equivariant retraction of X onto a subset S = {r x = x}, K an equivariant homotopy from the identity to r, h an equivariant homotopy from the identity that fixes S, and s an invariant function to [0,1] with s = 0 on S and
h_1(x) in S when s(x) is not 1. Then S is a strong equivariant deformation retract.
HAND PROOF. Join three homotopies: K_(t s(x))(x), then K_(s(x))(h_t(x)), then K_(s(x)(1-t))(r h_1(x)). The second ends at K_s(h_1 x) and the third starts at K_s(r h_1 x). These agree: for s = 1 because K_1 = r and r r = r, and for s < 1 because h_1(x) is in S. The
end is r h_1(x), a point of S. On S we have s = 0, K_0 = id and h_t = id, so all three are constant. -/
theorem sdr_abs {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X] (r : C(X, X)) (hr : ∀ (g : G) x, r (g • x) = g • r x) (rr : ∀ x, r (r x) = r x)
    (K : (ContinuousMap.id X).Homotopy r) (hK : ∀ (g : G) t x, K (t, g • x) = g • K (t, x))
    (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hg : ∀ (g : G) t x, h (t, g • x) = g • h (t, x)) (hf : ∀ t x, r x = x → h (t, x) = x)
    (s : C(X, I)) (sg : ∀ (g : G) x, s (g • x) = s x) (s0 : ∀ x, r x = x → s x = 0) (s1 : ∀ x, s x ≠ 1 → r (h (1, x)) = h (1, x)) :
    ∃ H : C(I × X, X), (∀ x, H (0, x) = x) ∧ (∀ x, r (H (1, x)) = H (1, x)) ∧ (∀ t x, r x = x → H (t, x) = x) ∧ ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  have K0 : ∀ x, K (0, x) = x := fun x => K.apply_zero x
  have K1 : ∀ x, K (1, x) = r x := fun x => K.apply_one x
  let f1 : C(X, X) := ⟨fun x => K (s x, x), by fun_prop⟩
  let f2 : C(X, X) := ⟨fun x => K (s x, h (1, x)), by fun_prop⟩
  let f3 : C(X, X) := ⟨fun x => r (h (1, x)), by fun_prop⟩
  have a1 : GHoR G {x | r x = x} (ContinuousMap.id X) f1 := by
    refine ⟨{ toFun := fun p => K (p.1 * s p.2, p.2), continuous_toFun := by fun_prop, map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }, fun g t x => ?_, fun t x hx => ?_⟩
    · show K (0 * s x, x) = x
      rw [zero_mul, K0]
    · show K (1 * s x, x) = K (s x, x)
      rw [one_mul]
    · show K (t * s (g • x), g • x) = g • K (t * s x, x)
      rw [sg, hK]
    · show K (t * s x, x) = x
      rw [s0 x hx, mul_zero, K0]
  have a2 : GHoR G {x | r x = x} f1 f2 := by
    refine ⟨{ toFun := fun p => K (s p.2, h p), continuous_toFun := by fun_prop, map_zero_left := fun x => ?_, map_one_left := fun x => rfl }, fun g t x => ?_, fun t x hx => ?_⟩
    · show K (s x, h (0, x)) = K (s x, x)
      rw [h0]
    · show K (s (g • x), h (t, g • x)) = g • K (s x, h (t, x))
      rw [sg, hg, hK]
    · show K (s x, h (t, x)) = x
      rw [s0 x hx, hf t x hx, K0]
  have a3 : GHoR G {x | r x = x} f2 f3 := by
    refine ⟨{ toFun := fun p => K (s p.2 * unitInterval.symm p.1, r (h (1, p.2))), continuous_toFun := by fun_prop, map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }, fun g t x => ?_, fun t x hx => ?_⟩
    · show K (s x * unitInterval.symm 0, r (h (1, x))) = K (s x, h (1, x))
      rw [unitInterval.symm_zero, mul_one]
      by_cases e : s x = 1
      · rw [e, K1, K1, rr]
      · rw [s1 x e]
    · show K (s x * unitInterval.symm 1, r (h (1, x))) = r (h (1, x))
      rw [unitInterval.symm_one, mul_zero, K0]
    · show K (s (g • x) * unitInterval.symm t, r (h (1, g • x))) = g • K (s x * unitInterval.symm t, r (h (1, x)))
      rw [sg, hg, hr, hK]
    · show K (s x * unitInterval.symm t, r (h (1, x))) = x
      rw [s0 x hx, zero_mul, K0, hf 1 x hx, hx]
  obtain ⟨H, b1, b2⟩ := (a1.trans a2).trans a3
  refine ⟨H.toContinuousMap, fun x => H.apply_zero x, fun x => ?_, fun t x hx => b2 t x hx, b1⟩
  have e : H.toContinuousMap (1, x) = r (h (1, x)) := H.apply_one x
  rw [e, rr]

section Cone

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [FiniteDimensional ℂ Z]
  [DistribMulAction G Z] [SMulCommClass G ℝ Z] [SMulCommClass G ℂ Z] [ContinuousConstSMul G Z]

variable {D : ℕ} {F : Z → ℂ} (hF : GoodF G D F)

/-- SOURCE. A step of the claim on page 10 of FlagshipReview.pdf, in a changed form: the retraction is done first in U = {Re F > 0}, where the period cone K itself is the retract, so no extension theorem for a map into a vector space is needed.
STATEMENT. F is a good form, K an invariant subset of U, r : U -> K an equivariant retraction with (inclusion) r equivariantly homotopic to id_U. Then K is a strong equivariant deformation retract of U.
HAND PROOF. Let delta(y) be the minimum of Re F on the segment from y to r(y), a = max(delta, 0), g(y) an invariant norm of y - r(y), and theta = a/(a+g). The denominator is positive: g = 0 gives y in K and delta = Re F(y) > 0. theta is continuous and invariant, it is 1
on K. Put c = min(1, 2 theta), h_t(y) = (1 - tc) y + tc r(y) and s = min(1, 2(1 - theta)). If theta > 0 the segment is in U, and if theta = 0 then h_t(y) = y, so h_t maps U to U. If s < 1 then theta > 1/2, c = 1 and h_1(y) = r(y) is in K. Use `sdr_abs`.
FIDELITY. H is a map of [0,1] x U to U with H_0 = id, H_1 in K, H_t = id on K, equivariant at each time. -/
theorem cone_sdr (K : SubMulAction G Z) (hK : ∀ z ∈ K, z ∈ hF.U) (r : C(hF.U, K)) (hr : Eqv G r) (hrK : ∀ z : K, r ⟨z.1, hK z.1 z.2⟩ = z)
    (hi : GHo G ((inc hK).comp r) (ContinuousMap.id hF.U)) :
    ∃ H : C(I × hF.U, hF.U), (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x)).1 ∈ K) ∧ (∀ t x, x.1 ∈ K → H (t, x) = x) ∧ ∀ (g : G) t x, H (t, g • x) = g • H (t, x) := by
  have hFc : Continuous F := hF.dif.continuous
  let R : C(hF.U, hF.U) := (inc hK).comp r
  have R1 : ∀ x, (R x).1 = (r x).1 := fun x => rfl
  have RK : ∀ x, (R x).1 ∈ K := fun x => (r x).2
  have Rf : ∀ x : hF.U, x.1 ∈ K → R x = x := fun x hx => Subtype.ext (congrArg (fun z : K => (z : Z)) (hrK ⟨x.1, hx⟩))
  have Rg : ∀ (g : G) x, R (g • x) = g • R x := fun g x => Subtype.ext (congrArg (fun z : K => (z : Z)) (hr g x))
  let seg : hF.U → ℝ → Z := fun y t => (1 - t) • y.1 + t • (R y).1
  have segc : Continuous fun p : hF.U × ℝ => seg p.1 p.2 := by
    have c1 : Continuous fun p : hF.U × ℝ => p.1.1 := continuous_subtype_val.comp continuous_fst
    have c2 : Continuous fun p : hF.U × ℝ => (R p.1).1 := continuous_subtype_val.comp (R.continuous.comp continuous_fst)
    exact ((continuous_const.sub continuous_snd).smul c1).add (continuous_snd.smul c2)
  have segg : ∀ (g : G) y t, seg (g • y) t = g • seg y t := fun g y t => by
    show (1 - t) • (g • y.1) + t • (R (g • y)).1 = g • ((1 - t) • y.1 + t • (R y).1)
    rw [Rg, smul_add, smul_comm g, smul_comm g]; rfl
  let f : hF.U → I → ℝ := fun y t => (F (seg y t)).re
  have fc : Continuous ↿f := Complex.continuous_re.comp (hFc.comp (segc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  let δ : hF.U → ℝ := fun y => sInf (f y '' Set.univ)
  have δc : Continuous δ := isCompact_univ.continuous_sInf fc
  have δle : ∀ y t, δ y ≤ f y t := fun y t =>
    csInf_le ((isCompact_univ.image (fc.comp (continuous_const.prodMk continuous_id))).bddBelow) ⟨t, trivial, rfl⟩
  have δg : ∀ (g : G) y, δ (g • y) = δ y := fun g y => by
    show sInf (f (g • y) '' Set.univ) = sInf (f y '' Set.univ)
    congr 2; funext t
    show (F (seg (g • y) t)).re = (F (seg y t)).re
    rw [segg, hF.inv]
  have δK : ∀ y, R y = y → 0 < δ y := fun y hy => by
    have : f y '' Set.univ = {(F y.1).re} := by
      have : f y = fun _ => (F y.1).re := funext fun t => by
        show (F ((1 - (t : ℝ)) • y.1 + (t : ℝ) • (R y).1)).re = _
        rw [hy, ← add_smul, sub_add_cancel, one_smul]
      rw [this, Set.image_univ, Set.range_const]
    show 0 < sInf (f y '' Set.univ)
    rw [this, csInf_singleton]; exact y.2
  let gg : hF.U → ℝ := fun y => gau G (y.1 - (R y).1)
  have ggc : Continuous gg := gau_cont.comp (continuous_subtype_val.sub (continuous_subtype_val.comp R.continuous))
  have gg0 : ∀ y, 0 ≤ gg y := fun y => (norm_nonneg (y.1 - (R y).1)).trans (gau_ge (G := G) (y.1 - (R y).1))
  have ggz : ∀ y, gg y = 0 → R y = y := fun y h => by
    have h1 : ‖y.1 - (R y).1‖ ≤ 0 := h ▸ gau_ge (G := G) (y.1 - (R y).1)
    exact Subtype.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h1)).symm
  have ggK : ∀ y, R y = y → gg y = 0 := fun y h => by
    show gau G (y.1 - (R y).1) = 0
    rw [h, sub_self, gau_zero]
  have ggg : ∀ (g : G) y, gg (g • y) = gg y := fun g y => by
    show gau G ((g • y).1 - (R (g • y)).1) = _
    rw [Rg]
    show gau G (g • y.1 - g • (R y).1) = _
    rw [← smul_sub, gau_smul]
  let a : hF.U → ℝ := fun y => max (δ y) 0
  have ac : Continuous a := δc.max continuous_const
  have a0 : ∀ y, 0 ≤ a y := fun y => le_max_right _ _
  have ap : ∀ y, 0 < a y + gg y := fun y => by
    rcases (gg0 y).lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (a0 y) h
    · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left (δK y (ggz y h.symm))) (gg0 y)
  let θ : hF.U → ℝ := fun y => a y / (a y + gg y)
  have θc : Continuous θ := ac.div (ac.add ggc) fun y => (ap y).ne'
  have θ0 : ∀ y, 0 ≤ θ y := fun y => div_nonneg (a0 y) (ap y).le
  have θ1 : ∀ y, θ y ≤ 1 := fun y => (div_le_one (ap y)).2 (le_add_of_nonneg_right (gg0 y))
  have θK : ∀ y, R y = y → θ y = 1 := fun y h => by
    have h1 := ap y
    show a y / (a y + gg y) = 1
    rw [ggK y h, add_zero] at h1 ⊢; exact div_self h1.ne'
  have θg : ∀ (g : G) y, θ (g • y) = θ y := fun g y => by
    show max (δ (g • y)) 0 / (max (δ (g • y)) 0 + gg (g • y)) = _
    rw [δg, ggg]
  have θpos : ∀ y, θ y ≠ 0 → 0 < δ y := fun y h => by
    by_contra h1
    exact h (by show max (δ y) 0 / _ = 0; rw [max_eq_right (not_lt.1 h1), zero_div])
  let c : C(hF.U, I) := ⟨fun y => ⟨min 1 (2 * θ y), le_min zero_le_one (by have := θ0 y; positivity), min_le_left _ _⟩, (continuous_const.min (continuous_const.mul θc)).subtype_mk _⟩
  let s : C(hF.U, I) := ⟨fun y => ⟨min 1 (2 * (1 - θ y)), le_min zero_le_one (by have := θ1 y; linarith), min_le_left _ _⟩, (continuous_const.min (continuous_const.mul (continuous_const.sub θc))).subtype_mk _⟩
  have hmem : ∀ (t : I) y, seg y (t * c y) ∈ hF.U := fun t y => by
    by_cases h : θ y = 0
    · have h1 : ((c y : I) : ℝ) = 0 := by show min 1 (2 * θ y) = 0; rw [h, mul_zero]; exact min_eq_right zero_le_one
      show 0 < (F ((1 - (t : ℝ) * (c y : ℝ)) • y.1 + ((t : ℝ) * (c y : ℝ)) • (R y).1)).re
      rw [h1, mul_zero, sub_zero, one_smul, zero_smul, add_zero]; exact y.2
    · exact (θpos y h).trans_le (δle y (t * c y))
  let h : C(I × hF.U, hF.U) := ⟨fun p => ⟨seg p.2 (p.1 * c p.2), hmem p.1 p.2⟩,
    (segc.comp (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (c.continuous.comp continuous_snd))))).subtype_mk _⟩
  have rr : ∀ x, R (R x) = R x := fun x => Rf _ (RK x)
  obtain ⟨K0, hK0⟩ := hi.symm
  obtain ⟨H, b0, b1, b2, b3⟩ := sdr_abs (G := G) R Rg rr K0 hK0 h
    (fun x => Subtype.ext (by
      show (1 - ((0 : I) : ℝ) * (c x : ℝ)) • x.1 + (((0 : I) : ℝ) * (c x : ℝ)) • (R x).1 = x.1
      simp))
    (fun g t x => Subtype.ext (by
      have h1 : c (g • x) = c x := Subtype.ext (by show min 1 (2 * θ (g • x)) = min 1 (2 * θ x); rw [θg])
      show seg (g • x) (t * c (g • x)) = g • seg x (t * c x)
      rw [h1, segg]))
    (fun t x hx => Subtype.ext (by
      show (1 - (t : ℝ) * (c x : ℝ)) • x.1 + ((t : ℝ) * (c x : ℝ)) • (R x).1 = x.1
      rw [hx, ← add_smul, sub_add_cancel, one_smul]))
    s (fun g x => Subtype.ext (by show min 1 (2 * (1 - θ (g • x))) = min 1 (2 * (1 - θ x)); rw [θg]))
    (fun x hx => Subtype.ext (by show min 1 (2 * (1 - θ x)) = 0; rw [θK x hx]; simp))
    (fun x hx => by
      have h1 : 1 < 2 * θ x := by
        by_contra h2
        exact hx (Subtype.ext (by show min 1 (2 * (1 - θ x)) = 1; exact min_eq_left (by linarith)))
      have h2 : ((c x : I) : ℝ) = 1 := min_eq_left h1.le
      have h3 : h (1, x) = R x := Subtype.ext (by
        show (1 - ((1 : I) : ℝ) * (c x : ℝ)) • x.1 + (((1 : I) : ℝ) * (c x : ℝ)) • (R x).1 = (R x).1
        rw [h2]; simp)
      rw [h3, rr])
  exact ⟨H, b0, fun x => by have := RK (H (1, x)); rwa [b1] at this, fun t x hx => b2 t x (Rf x hx), b3⟩

end Cone

end PLF5

end
