/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.IterateRetraction

/-!
# Lemma 6.12 with the uniqueness of the lift

PRINTED TEXT (Lemma 6.12). "Let $T$ be a reversible family. There is a continuous map $S\colon[0,1]\times\VC\to\VC$ with $S_0=\id$ and $q\circ S_t=T_t\circ q$ for all $t$, and $S$ is a reversible family." The proof uses "the uniqueness of lifts".

HAND PROOF. Existence and the three relations: `ITRETRACT.gen_lift` and `ITRETRACT.Fam.lift`. Uniqueness: let `S` and `S'` be two such maps, and let `q(x)` be regular. For `t < 1` the map `T_t` keeps the regular points regular. So `t ↦ S_t(x)` and `t ↦ S'_t(x)`, `t < 1`, are two lifts of the path `T_t(q(x))` through the covering `q` over the regular points, and both start at `x`. So they are equal for `t < 1`, and by continuity for `t = 1`. The `x` with `q(x)` regular are dense, so `S = S'`.

FIDELITY STATEMENT. `V = ℝⁿ`, `V_ℂ = Fin n → ℂ`, `W` is a finite subgroup of the linear isometries of `V`. `Flat W h k f` and `DetF W k f` are the properties of `q = f` in Proposition 6.1, `val f` is the map `q`. `Fam W T` is the printed "reversible family". The theorem: there is EXACTLY ONE continuous `S` with `S_0 = id` and `q(S_t(x)) = T_t(q(x))` for all `t` and `x`, and this `S` is a reversible family. The uniqueness is more than the printed lemma says. No cited theorem.
Reader verdicts:
- `ITRETRACT.family_lift_unique`: STRONGER, Lemma 6.12: The whole lemma, and also that S is unique; W is any finite orthogonal group. The hypotheses on q are its properties in Proposition 6.1.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ITRETRACT
open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM Topology Filter Set unitInterval
open EVRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

/-- **Lemma 6.12, with the uniqueness of the lift.** -/
theorem family_lift_unique [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {T : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Fam W T) :
    ∃ S : I × (Fin n → ℂ) → (Fin n → ℂ), (Continuous S ∧ (∀ x, S (0, x) = x) ∧ ∀ (t : I) x, val f (S (t, x)) = T (t, val f x)) ∧ Fam W S ∧
      ∀ S' : I × (Fin n → ℂ) → (Fin n → ℂ), Continuous S' → (∀ x, S' (0, x) = x) → (∀ (t : I) x, val f (S' (t, x)) = T (t, val f x)) → S' = S := by
  have hTr : ∀ t : I, t ≠ 1 → ∀ y ∈ Reg W, T (t, y) ∈ Reg W := fun t ht y hy => hT.reg ht hy
  obtain ⟨S, s1, s2, s3⟩ := gen_lift hf hd hT.cont hT.zero hTr
  refine ⟨S, ⟨s1, s2, s3⟩, Fam.lift hf hd hT s1 s2 s3, fun S' h1 h2 h3 => ?_⟩
  funext p
  obtain ⟨t, x⟩ := p
  have key : (fun x => S' (t, x)) = fun x => S (t, x) := by
    refine Continuous.ext_on (dense_A hf hd) (h1.comp (by fun_prop)) (s1.comp (by fun_prop)) fun x hx => ?_
    have h5 : (fun t => S' (t, x)) = fun t => S (t, x) :=
      uniq_start hf hd (γ := fun t => T (t, val f x)) (fun t ht => hTr t ht _ hx) (h1.comp (by fun_prop)) (s1.comp (by fun_prop))
        (fun t => h3 t x) (fun t => s3 t x) (by simp only [h2, s2])
    exact congrFun h5 t
  exact congrFun key x
end ITRETRACT
end
#print axioms ITRETRACT.family_lift_unique
