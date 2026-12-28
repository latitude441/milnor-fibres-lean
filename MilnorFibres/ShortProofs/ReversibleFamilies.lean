/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.IterateRetraction

/-!
# Section 6.2, the text before Lemma 6.12: reversible families keep the regular points

PRINTED TEXT: "We call a continuous map `T : [0,1] × V_ℂ → V_ℂ`, `T_t = T(t,·)`, a reversible family if `T_0 = id`, all `T_t` commute with `W`, and for each `s < 1` there is a continuous map `T' : [0,1] × V_ℂ → V_ℂ` with `T'_0 = id`, `T'_u ∘ T_s = T_{(1-u)s}`, `T_s ∘ T'_1 = id`. For `u = 1` we get `T'_1 ∘ T_s = id`, so `T_s` is a bijection that commutes with `W`, and it maps `V^reg` onto itself. By (6.2) each `T'_u` also maps `V^reg` onto itself. The maps `σ_t` are a reversible family, where `T'_u` multiplies `b` by `(1-(1-u)s)/(1-s)`."

HAND PROOF. For `u = 1` the second relation is `T'_1 T_s = T_0 = id`, and with `T_s T'_1 = id` the map `T_s` is a bijection with the inverse `T'_1`. It commutes with `W`, so a point and its image have the same stabiliser in `W`, and `T_s` and its inverse map regular points to regular points. For `0 ≤ u ≤ 1` the relation gives `T'_u = T_{(1-u)s} ∘ T_s^{-1}`, and `(1-u)s < 1`, so `T'_u` is a composition of two bijections that map `V^reg` onto itself. For `T_t(a + ib) = a + i(1-t)b` and `T'_u(a + ib) = a + i b (1-(1-u)s)/(1-s)` the relations hold, since `(1-s)(1-(1-u)s)/(1-s) = 1-(1-u)s` and, for `u = 1`, the factor is `1/(1-s)`.

FIDELITY. `V_ℂ = ℂ^n`, `W` is a finite group of orthogonal matrices of `ℝ^n`, and `Fam W T` is the printed definition of a reversible family (`T'` is `R`, and `u ↦ (1-u)s` is `σ u * s`). `Reg W` is the set of the points that no reflection of `W` fixes; the statement is proved for it. `family_regular` has all clauses of the two sentences on `T_s` and `T'_u`, with "onto" as the equality of the image with `Reg W`. `sigma_family` is the last sentence, with the printed `T'`. No cited theorem.

Reader verdicts:
- `family_regular`: STRONGER, Section 6.2, the text before Lemma 6.12, T_s and T'_u: T_s is bijective, commutes with W and maps the regular points onto themselves; the same onto-statement for each reverse map; for every subgroup of the isometries of R^n.
- `sigma_family`: STRONGER, Section 6.2, the text before Lemma 6.12, sigma_t: sigma_t is a reversible family with the printed factor (1-(1-u)s)/(1-s), for every subgroup of the isometries of R^n.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.ReversibleFamilies
open ITRETRACT EVRETRACT
open scoped unitInterval
open Matrix
variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}

/-- a map with an inverse that commutes with `W` maps the regular points onto themselves -/
theorem onto_of_inverse {F G : (Fin n → ℂ) → (Fin n → ℂ)} (h1 : ∀ y, G (F y) = y) (h2 : ∀ y, F (G y) = y) (hF : ∀ y ∈ Reg W, F y ∈ Reg W) (hG : ∀ y ∈ Reg W, G y ∈ Reg W) :
    F '' Reg W = Reg W := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact hF x hx
  · intro hy; exact ⟨G y, hG y hy, h2 y⟩

/-- **The text before Lemma 6.12.** Let `T` be a reversible family, `s < 1`, and `T'` (here `R`) as in the definition. Then `T_s` is a bijection with the inverse `T'_1`, it commutes with `W` and maps the regular points onto themselves, and so does each `T'_u`. -/
theorem family_regular {T : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Fam W T) {s : I} (hs : s ≠ 1) :
    (Function.Bijective (fun y => T (s, y)) ∧ (∀ g ∈ W, ∀ y, T (s, NCL.cmat g *ᵥ y) = NCL.cmat g *ᵥ T (s, y)) ∧ (fun y => T (s, y)) '' Reg W = Reg W) ∧
    ∀ R : I × (Fin n → ℂ) → (Fin n → ℂ), Continuous R → (∀ y, R (0, y) = y) → (∀ u y, R (u, T (s, y)) = T (σ u * s, y)) → (∀ y, T (s, R (1, y)) = y) →
      (∀ y, R (1, T (s, y)) = y) ∧ ∀ u, Function.Bijective (fun y => R (u, y)) ∧ (fun y => R (u, y)) '' Reg W = Reg W := by
  have key : ∀ t : I, t ≠ 1 → ∃ G : (Fin n → ℂ) → (Fin n → ℂ), (∀ y, G (T (t, y)) = y) ∧ (∀ y, T (t, G y) = y) ∧ (∀ y ∈ Reg W, G y ∈ Reg W) := fun t ht => by
    obtain ⟨R, r1, r2, r3, r4⟩ := hT.rev t ht
    refine ⟨fun y => R (1, y), fun y => ?_, r4, fun y hy => hT.regR ht r3 r4 1 hy⟩
    have := r3 1 y
    rwa [unitInterval.symm_one, zero_mul, hT.zero] at this
  have bij : ∀ t : I, t ≠ 1 → Function.Bijective (fun y => T (t, y)) ∧ (fun y => T (t, y)) '' Reg W = Reg W := fun t ht => by
    obtain ⟨G, g1, g2, g3⟩ := key t ht
    exact ⟨⟨fun x y h => by rw [← g1 x, ← g1 y]; exact congrArg G h, fun y => ⟨G y, g2 y⟩⟩, onto_of_inverse g1 g2 (fun y hy => hT.reg ht hy) g3⟩
  refine ⟨⟨(bij s hs).1, fun g hg y => hT.equ g hg s y, (bij s hs).2⟩, fun R r1 r2 r3 r4 => ⟨fun y => ?_, fun u => ?_⟩⟩
  · have := r3 1 y
    rwa [unitInterval.symm_one, zero_mul, hT.zero] at this
  · have hu : σ u * s ≠ 1 := mul_ne hs
    have hc : (fun y => R (u, y)) ∘ (fun y => T (s, y)) = fun y => T (σ u * s, y) := funext fun y => r3 u y
    refine ⟨(Function.Bijective.of_comp_iff _ (bij s hs).1).1 (by rw [hc]; exact (bij _ hu).1), ?_⟩
    conv_lhs => rw [← (bij s hs).2, ← Set.image_comp, hc]
    exact (bij _ hu).2

/-- **The maps `σ_t` are a reversible family**, and `T'_u` multiplies the imaginary part by `(1-(1-u)s)/(1-s)`. -/
theorem sigma_family (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) :
    ∃ T : I × (Fin n → ℂ) → (Fin n → ℂ), Fam W T ∧ (∀ (t : I) (a b : Fin n → ℝ), T (t, fun j => (a j : ℂ) + (b j : ℂ) * Complex.I) = fun j => (a j : ℂ) + (((1 - (t : ℝ)) * b j : ℝ) : ℂ) * Complex.I) ∧
      ∀ s : I, s ≠ 1 → ∃ R : I × (Fin n → ℂ) → (Fin n → ℂ), Continuous R ∧ (∀ y, R (0, y) = y) ∧ (∀ u y, R (u, T (s, y)) = T (σ u * s, y)) ∧ (∀ y, T (s, R (1, y)) = y) ∧
        ∀ (u : I) (a b : Fin n → ℝ), R (u, fun j => (a j : ℂ) + (b j : ℂ) * Complex.I) = fun j => (a j : ℂ) + (((1 - (1 - (u : ℝ)) * s) / (1 - (s : ℝ)) * b j : ℝ) : ℂ) * Complex.I := by
  have sheq : ∀ (t : ℝ) (y : Fin n → ℂ), sh t y = fun j => ((y j).re : ℂ) + (((1 - t) * (y j).im : ℝ) : ℂ) * Complex.I := fun t y => by
    rfl
  refine ⟨fun p => sh p.1 p.2, sh_fam, fun t a b => ?_, fun s hs => ?_⟩
  · show sh _ _ = _
    rw [sheq]; funext j; simp
  · have h1 : (0 : ℝ) < 1 - s := by
      have := s.2.2
      rcases this.lt_or_eq with h | h
      · linarith
      · exact absurd (Subtype.ext h) hs
    refine ⟨fun p j => ((p.2 j).re : ℂ) + (((1 - (1 - (p.1 : ℝ)) * s) / (1 - (s : ℝ)) * (p.2 j).im : ℝ) : ℂ) * Complex.I, by fun_prop, fun y => ?_, fun u y => ?_, fun y => ?_, fun u a b => ?_⟩
    · funext j
      show ((y j).re : ℂ) + (((1 - (1 - (0 : ℝ)) * s) / (1 - (s : ℝ)) * (y j).im : ℝ) : ℂ) * Complex.I = y j
      rw [sub_zero, one_mul, div_self h1.ne', one_mul, Complex.re_add_im]
    · show (fun j => (((sh s y) j).re : ℂ) + (((1 - (1 - (u : ℝ)) * s) / (1 - (s : ℝ)) * ((sh s y) j).im : ℝ) : ℂ) * Complex.I) = sh ((σ u * s : I) : ℝ) y
      rw [sheq, sheq]; funext j
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, Set.Icc.coe_mul, unitInterval.coe_symm_eq]
      have h1c : (1 - ((s : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast h1.ne'
      congr 2; push_cast; field_simp
    · show sh _ _ = y
      rw [sheq]; funext j
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, Set.Icc.coe_one, sub_self]
      rw [show (1 - (s : ℝ)) * ((1 / (1 - (s : ℝ))) * (y j).im) = (y j).im by field_simp, Complex.re_add_im]
    · funext j; simp
end MilnorFibres.ReversibleFamilies
end
#print axioms MilnorFibres.ReversibleFamilies.family_regular
#print axioms MilnorFibres.ReversibleFamilies.sigma_family
