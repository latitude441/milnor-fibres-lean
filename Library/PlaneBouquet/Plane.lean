/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PlaneBouquet.Hom
public import Library.PlaneBouquet.Defo
public import Library.PlaneBouquet.Alg
public import Library.WeightedLevel.Bridge
import all Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# The level of a weighted homogeneous polynomial in two variables is a bouquet of circles

STATEMENT (`planeBouquet : PlaneBouquet`). Let `g` be weighted homogeneous in two complex variables, with positive weights, and let 0 be the only critical point of `g`. Then `{g = 1} ⊂ ℂ²` is homotopy equivalent to the wedge of
`milnorNumber g` circles. With `milnorBouquet_of_plane` this gives the whole statement `CRGFIB.MilnorBouquet` (`milnorBouquet`), so no theorem of this repository needs it as a hypothesis. `weighted_level_all` has the number of the spheres also as the product of Milnor and Orlik.

HAND PROOF. `f = g - 1` has no critical point on `{f = 0}`, because the only critical point of `g` is 0 and `g(0) = 0`. By `family` there is a linear change of the coordinates after which `{f = 0}` is `{Q(x, z) = 0}` with `Q` monic in `z`
and `Q(x, ·)` separable for `x` outside a finite set `D ⊂ ℂ`. Take a rotation and scaling `w ∈ ℂ*` such that the points `w d`, `d ∈ D`, have different real parts, and a real polynomial `φ` with `φ(Re w d) = Im w d`. The homeomorphism
`Ψ(u) = w⁻¹ (u + i φ(Re u))` of `ℂ` takes the real points `Re w d` to the points `d`. So `{f = 0}` is homeomorphic to the zero set of the family `P u = Q(Ψ(u), ·)`, which has continuous coefficients and only real branch points.
By `hlevel` the level is path connected with `H_1` free of rank `milnorNumber g`. By `zz_bouquet` it is homotopy equivalent to a wedge of `β` circles. The rank of `H_1` gives `β = milnorNumber g`.
-/

noncomputable section
open MvPolynomial Topology CRGFIB Set
open PaperIV (SphereWedge HomotopyEquivalent)
open NCL.Dat (grad hom_eval)

namespace WLevel

/-- a line on which finitely many points have different projections -/
theorem rot (D : Finset ℂ) : ∃ w : ℂ, w ≠ 0 ∧ ∀ d ∈ D, ∀ d' ∈ D, (w * d).re = (w * d').re → d = d' := by
  classical
  let B : Set ℝ := ⋃ q ∈ (D ×ˢ D).filter (fun q => q.1 ≠ q.2), {t : ℝ | (q.1 - q.2).re - t * (q.1 - q.2).im = 0}
  have hB : B.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun q hq => ?_
    have hq' := (Finset.mem_filter.1 hq).2
    refine Set.Subsingleton.finite fun t ht s hs => ?_
    have h1 : (q.1 - q.2).re - t * (q.1 - q.2).im = 0 := ht
    have h2 : (q.1 - q.2).re - s * (q.1 - q.2).im = 0 := hs
    have h3 : (t - s) * (q.1 - q.2).im = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · rw [h, mul_zero, sub_zero] at h1
      exact absurd (sub_eq_zero.1 (Complex.ext h1 h)) hq'
  obtain ⟨t, ht⟩ := hB.infinite_compl.nonempty
  refine ⟨⟨1, t⟩, fun h => one_ne_zero (congrArg Complex.re h), fun d hd d' hd' h => ?_⟩
  by_contra hne
  refine ht (mem_iUnion₂.2 ⟨(d, d'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hd, hd'⟩, hne⟩, ?_⟩)
  simp only [Complex.mul_re] at h
  show (d - d').re - t * (d - d').im = 0
  rw [Complex.sub_re, Complex.sub_im]; linarith

/-- a homeomorphism of the plane that takes real points to the points of `D` -/
theorem straight (D : Finset ℂ) : ∃ (Ψ : ℂ ≃ₜ ℂ) (R : Finset ℝ), ∀ u, Ψ u ∈ D → ∃ r ∈ R, u = (r : ℂ) := by
  classical
  obtain ⟨w, hw, hD⟩ := rot D
  obtain ⟨φ, hc, hφ⟩ : ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ d ∈ D, φ (w * d).re = (w * d).im :=
    ⟨fun r => (Lagrange.interpolate D (fun d => (w * d).re) fun d => (w * d).im).eval r, Polynomial.continuous _, fun d hd =>
      Lagrange.eval_interpolate_at_node _ (fun a ha b hb h => hD a ha b hb h) hd⟩
  let Ψ : ℂ ≃ₜ ℂ :=
    { toFun := fun u => w⁻¹ * (u + (φ u.re : ℂ) * Complex.I)
      invFun := fun v => w * v - (φ (w * v).re : ℂ) * Complex.I
      left_inv := fun u => by
        show w * (w⁻¹ * (u + (φ u.re : ℂ) * Complex.I)) - _ = u
        rw [mul_inv_cancel_left₀ hw]
        have : (u + (φ u.re : ℂ) * Complex.I).re = u.re := by simp
        rw [this]; ring
      right_inv := fun v => by
        have : (w * v - (φ (w * v).re : ℂ) * Complex.I).re = (w * v).re := by simp
        show w⁻¹ * (_ + ((φ (w * v - (φ (w * v).re : ℂ) * Complex.I).re : ℝ) : ℂ) * Complex.I) = v
        rw [this, sub_add_cancel, inv_mul_cancel_left₀ hw]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨Ψ, D.image fun d => (w * d).re, fun u hu => ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩⟩
  have h1 : w * Ψ u = u + (φ u.re : ℂ) * Complex.I := mul_inv_cancel_left₀ hw _
  have h2 : (w * Ψ u).re = u.re := by rw [h1]; simp
  have h3 : (w * Ψ u).im = u.im + φ u.re := by rw [h1]; simp
  have h4 := hφ _ hu
  rw [h2, h3] at h4
  exact Complex.ext (by rw [Complex.ofReal_re, h2]) (by rw [Complex.ofReal_im]; linarith)

/-- the zero set of a smooth polynomial in two variables that is path connected -/
theorem curve_bouquet (f : MvPolynomial (Fin 2) ℂ) (hf : 0 < f.totalDegree) (hns : ∀ v : Fin 2 → ℂ, eval v f = 0 → ∃ i, eval v (pderiv i f) ≠ 0)
    (hp : PathConnectedSpace {v : Fin 2 → ℂ // eval v f = 0}) :
    ∃ β : ℕ, Nonempty (ContinuousMap.HomotopyEquiv {v : Fin 2 → ℂ // eval v f = 0} (P3T95H.SphereWedge (1 : ℤ) β)) := by
  obtain ⟨l, Q, D, hQ, hm, hz, hs⟩ := family f hf hns
  obtain ⟨Ψ, R, hR⟩ := straight D
  let P : ℂ → Polynomial ℂ := fun u => Q.map (Polynomial.evalRingHom (Ψ u))
  have hF : Fam Q.natDegree P := ⟨fun u => hQ.map _, fun u => hQ.natDegree_map _, fun i => by
    show Continuous fun u => (Q.map (Polynomial.evalRingHom (Ψ u))).coeff i
    simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom]
    exact (Q.coeff i).continuous.comp Ψ.continuous⟩
  let e : {v : Fin 2 → ℂ // eval v f = 0} ≃ₜ {q : ℂ × ℂ | (P q.1).eval q.2 = 0} :=
    { toFun := fun v => ⟨(Ψ.symm (v.1 0 - l * v.1 1), v.1 1), by
        show (Q.map (Polynomial.evalRingHom (Ψ (Ψ.symm (v.1 0 - l * v.1 1))))).eval (v.1 1) = 0
        rw [Ψ.apply_symm_apply, hz]
        have : ![v.1 0 - l * v.1 1 + l * v.1 1, v.1 1] = v.1 := by ext i; fin_cases i <;> simp
        rw [this]; exact v.2⟩
      invFun := fun q => ⟨![Ψ q.1.1 + l * q.1.2, q.1.2], (hz _ _).1 q.2⟩
      left_inv := fun v => Subtype.ext (by ext i; fin_cases i <;> simp)
      right_inv := fun q => Subtype.ext (Prod.ext (by simp) (by simp))
      continuous_toFun := by
        have c0 : ∀ i : Fin 2, Continuous fun v : {v : Fin 2 → ℂ // eval v f = 0} => v.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
        exact Continuous.subtype_mk (Continuous.prodMk (Ψ.symm.continuous.comp ((c0 0).sub (continuous_const.mul (c0 1)))) (c0 1)) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        fin_cases i
        · show Continuous fun q : {q : ℂ × ℂ | (P q.1).eval q.2 = 0} => Ψ q.1.1 + l * q.1.2
          fun_prop
        · show Continuous fun q : {q : ℂ × ℂ | (P q.1).eval q.2 = 0} => q.1.2
          fun_prop }
  have hc := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨β, ⟨h⟩⟩ := zz_bouquet hm hF R (fun u hu => hs _ fun hD => by
    obtain ⟨r, hr, h⟩ := hR u hD
    exact hu r hr h) hc
  exact ⟨β, ⟨e.toHomotopyEquiv.trans h⟩⟩

/-- the first homology of a wedge of circles -/
theorem rk_wedge (β : ℕ) : Module.finrank ℤ (HH 1 (P3T95H.SphereWedge (1 : ℤ) β)) = β := by
  have e : P3T95H.sphereWedgeTop (1 : ℤ) β = TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin β) => 1) := by
    unfold P3T95H.sphereWedgeTop
    rw [ite_eq_right (by norm_num)]; rfl
  have h1 : Module.finrank ℤ (((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin β) => 1)))) = β := by
    rw [TopCat.finrank_reducedSingularHomology_sphereWedge]; simp
  have h2 := ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 0).app (TopCat.sphereWedge.{0} (fun _ : ULift.{0} (Fin β) => 1))).toLinearEquiv.finrank_eq
  rw [← e] at h1 h2
  exact h2.symm.trans h1

/-- **The plane case**: the hypothesis `PlaneBouquet` holds. -/
theorem planeBouquet : PlaneBouquet := by
  intro N w g hw hg hc
  have hc' : ∀ x : Fin 2 → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0 := fun x => ⟨fun h => (hc x).1 (funext h), fun h i => congrFun ((hc x).2 h) i⟩
  have hl := MilnorOrlikCount.weight_lt hw hg hc'
  have hN : 2 ≤ N := by have := hl 0; have := hw 0; omega
  have hS : Sh 1 (milnorNumber g) (Fib g) := hlevel (⟨w, N, g, hw, hl, hN, hg, hc'⟩ : Dt (1 + 1)) le_rfl
  have g0 : eval (0 : Fin 2 → ℂ) g = 0 := by
    have h := hg.coeff_eq_zero (d := 0) (by simp; omega)
    rw [← constantCoeff_eq] at h
    rw [← h]; exact (congrFun (congrArg DFunLike.coe eval_zero) g)
  let f : MvPolynomial (Fin 2) ℂ := g - C 1
  have hfe : ∀ v, eval v f = 0 ↔ eval v g = 1 := fun v => by rw [map_sub, eval_C, sub_eq_zero]
  have hfd : ∀ i, pderiv i f = pderiv i g := fun i => by rw [map_sub, pderiv_C, sub_zero]
  have pc := hS.pc
  have hdeg : 0 < f.totalDegree := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    obtain ⟨⟨v, hv⟩⟩ := pc.nonempty
    have h1 := (hfe v).2 hv
    have h2 : eval (0 : Fin 2 → ℂ) f = 0 := by rw [h0, eval_C] at h1 ⊢; exact h1
    rw [hfe, g0] at h2
    exact zero_ne_one h2
  let E : Fib g ≃ₜ {v : Fin 2 → ℂ // eval v f = 0} := Homeomorph.subtype (Homeomorph.refl _) fun v => (hfe v).symm
  obtain ⟨β, ⟨h⟩⟩ := curve_bouquet f hdeg (fun v hv => by
    by_contra hcon
    push Not at hcon
    have h1 : v = 0 := (hc' v).1 fun i => by rw [← hfd]; exact hcon i
    rw [h1, hfe, g0] at hv
    exact zero_ne_one hv) (E.surjective.pathConnectedSpace E.continuous)
  have h' := E.toHomotopyEquiv.trans h
  have hβ : β = milnorNumber g := by
    rw [← rk_wedge β, ← hS.rk]
    exact (HH_iso 1 h').some.toLinearEquiv.finrank_eq.symm
  subst hβ
  obtain ⟨b⟩ := MILROT.wdg4 1 (milnorNumber g)
  refine he_iff.2 ⟨h'.trans (ContinuousMap.HomotopyEquiv.trans ?_ b.symm)⟩
  exact (TopCat.sphereWedgeIndexHomeomorph Equiv.ulift 1).toHomotopyEquiv

/-- **The theorem of Milnor for weighted homogeneous polynomials**: Milnor 1968, Theorem 6.5 with 7.2 and Lemma 9.4, for the level `{g = 1}`. It has no hypothesis from the literature. -/
theorem milnorBouquet : MilnorBouquet := milnorBouquet_of_plane planeBouquet

/-- **The weighted level in all numbers of variables `n ≥ 2`** -/
theorem weighted_level_all {n N : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) {g : MvPolynomial (Fin n) ℂ}
    (hg : IsWeightedHomogeneous a g N) (hc : ∀ x, grad g x = 0 ↔ x = 0) :
    ∃ μ : ℕ, 0 < μ ∧ (μ : ℚ) = ∏ i, ((N : ℚ) - a i) / a i ∧ HomotopyEquivalent (Fib g) (SphereWedge (n - 1) μ) := by
  have hc' : ∀ x : Fin n → ℂ, (∀ i, eval x (pderiv i g) = 0) ↔ x = 0 := fun x => ⟨fun h => (hc x).1 (funext h), fun h i => congrFun ((hc x).2 h) i⟩
  have hw := MilnorOrlikCount.weight_lt ha hg hc'
  have h1 : (milnorNumber g : ℚ) = ∏ i, ((N : ℚ) - a i) / a i := by
    rw [milnorOrlik n N a g hn ha hg hc]
    exact Finset.prod_congr rfl fun i _ => by rw [sub_div, div_self (by exact_mod_cast (ha i).ne')]
  refine ⟨milnorNumber g, Nat.pos_of_ne_zero fun h => ?_, h1, milnorBouquet n N a g hn ha hg hc⟩
  have h2 : (0 : ℚ) < ∏ i, ((N : ℚ) - a i) / a i :=
    Finset.prod_pos fun i _ => div_pos (sub_pos.2 (by exact_mod_cast hw i)) (by exact_mod_cast ha i)
  rw [← h1, h, Nat.cast_zero] at h2
  exact lt_irrefl _ h2

end WLevel
end
end
