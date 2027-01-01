/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.NamelessIntro
public import Library.Polytopes.EveryRegularMapIsAFacetMap

@[expose] public section

/-!
# Regular functions on basic sets

HAND PROOF. A regular function on `S` is a quotient `p/q` of polynomials with rational coefficients with `q ≠ 0` on `S`. (1) It is continuous (`reg_cont`). (2) `reg_basicMap`: let a map `f` on a basic set `S` have regular coordinates `p_i/q_i`. Add the
coordinates `u_i = 1/q_i`. Then the set of the points `(y, u, f(y))` is given by `y ∈ S`, `u_i q_i(y) = 1` and `f_i = p_i(y) u_i`, so it is basic. (3) `actT_reg`: an automorphism of the configuration `q` permutes the points of a
realization. Let `Ψ` be a biregular chart onto `T` with the inverse `W`. The action on `T` is `t ↦ Ψ(σ W(t))`, a composition of regular maps, so it is regular.

FIDELITY. This is a support file; it states no printed result.
-/

noncomputable section

open Module MvPolynomial Set

open PT4.G (Cls Cls0 cl cl0 Reg Basic Biregular FaceAs coord cl_eq cl_surj)

open PU6 (IsPolytope)

open PT4.Syd (Ed IsMirror)

open PT4.Grp (combAut)

open PT4.Mp (RegMap IsRes)

namespace CONN

theorem reg_cont {ν : Type} [Finite ν] {S : Set (ν → ℝ)} {f : S → ℝ} (h : Reg (Subtype.val : S → ν → ℝ) f) : Continuous f := by
  obtain ⟨p, q, h⟩ := h
  have c : ∀ p : MvPolynomial ν ℚ, Continuous fun y : S => aeval y.1 p := fun p =>
    ((MvPolynomial.continuous_eval (p.map (algebraMap ℚ ℝ))).comp continuous_subtype_val).congr fun y => by simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  exact ((c p).div (c q) fun y => (h y).1).congr fun y => (h y).2.symm

/-- a map with regular coordinates on a basic set is a basic map -/
theorem reg_basicMap {ν μ : Type} [Finite ν] [Finite μ] {S : Set (ν → ℝ)} (hS : Basic S) {f : S → μ → ℝ} (hf : ∀ i, Reg (Subtype.val : S → ν → ℝ) fun y => f y i) : PT4.Equi.BasicMap (S := S) f := by
  have hc : Continuous f := continuous_pi fun i => reg_cont (hf i)
  choose p q h using hf
  have c : ∀ p : MvPolynomial ν ℚ, Continuous fun y : S => aeval y.1 p := fun p =>
    ((MvPolynomial.continuous_eval (p.map (algebraMap ℚ ℝ))).comp continuous_subtype_val).congr fun y => by simp [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  refine ⟨hc, μ, inferInstance, fun y i => (aeval y.1 (q i))⁻¹, continuous_pi fun i => (c (q i)).inv₀ fun y => (h i y).1, ?_⟩
  have b1 : Basic {z : ν ⊕ (μ ⊕ μ) → ℝ | (fun n => z (.inl n)) ∈ S} := PT4.Equi.Basic.pull hS _
  have b2 : Basic {z : ν ⊕ (μ ⊕ μ) → ℝ | ∀ i : μ, z ∈ {z : ν ⊕ (μ ⊕ μ) → ℝ | z (.inr (.inl i)) * aeval (fun m => z (.inl m)) (q i) = 1 ∧ z (.inr (.inr i)) = aeval (fun m => z (.inl m)) (p i) * z (.inr (.inl i))}} := PT4.Equi.Basic.iInter fun i => by
    classical
    refine ⟨{X (.inr (.inl i)) * rename Sum.inl (q i) - 1, X (.inr (.inr i)) - rename Sum.inl (p i) * X (.inr (.inl i))}, ∅, ?_⟩
    ext z; simp [sub_eq_zero, MvPolynomial.aeval_rename, Function.comp_def]
  have e : (Set.range fun y : S => (Sum.elim y.1 (Sum.elim (fun i => (aeval y.1 (q i))⁻¹) (f y)) : ν ⊕ (μ ⊕ μ) → ℝ)) = {z | (fun n => z (.inl n)) ∈ S} ∩ {z | ∀ i : μ, z ∈ {z : ν ⊕ (μ ⊕ μ) → ℝ | z (.inr (.inl i)) * aeval (fun m => z (.inl m)) (q i) = 1 ∧ z (.inr (.inr i)) = aeval (fun m => z (.inl m)) (p i) * z (.inr (.inl i))}} := by
    ext z; constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.2, fun i => ⟨inv_mul_cancel₀ (h i y).1, ?_⟩⟩
      show f y i = aeval y.1 (p i) * (aeval y.1 (q i))⁻¹
      exact ((h i y).2).trans (div_eq_mul_inv _ _)
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, h1⟩, funext fun k => ?_⟩
      have h3 : ∀ i, (aeval (fun m => z (.inl m)) (q i))⁻¹ = z (.inr (.inl i)) := fun i => (eq_inv_of_mul_eq_one_left (h2 i).1).symm
      rcases k with k | k | k
      · rfl
      · exact h3 k
      · show f ⟨_, h1⟩ k = _
        refine ((h k ⟨_, h1⟩).2.trans (div_eq_mul_inv _ _)).trans ?_
        rw [h3]; exact (h2 k).2.symm
  rw [e]; exact PT4.Equi.Basic.inter b1 b2

section Restr

variable {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {n : Type} {T : Set (n → ℝ)} (Ψ : Cls q ≃ₜ T)

/-- the action of the automorphisms on the coordinates T of the space of q -/
def actT (σ : combAut q) (t : T) : T := Ψ (σ • Ψ.symm t)

variable {Ψ}

theorem actT_reg (hΨ : Biregular Ψ.toEquiv) (σ : combAut q) : RegMap (actT Ψ σ) := by
  obtain ⟨h1, W, hW, hWr⟩ := hΨ
  intro k
  have a : (fun t : T => (actT Ψ σ t).1 k) = fun t => (Ψ (cl (PT4.Cor.rn σ (W t)))).1 k := funext fun t => by
    show (Ψ (σ • Ψ.symm t)).1 k = _
    have : Ψ.symm t = cl (W t) := (hW t).symm
    rw [this]; rfl
  show Reg _ fun t => (actT Ψ σ t).1 k
  rw [a]
  refine PT4.G.Reg.comp' (co' := coord (v := q)) (m := fun t => PT4.Cor.rn σ (W t)) (fun i => ?_) (h1 k)
  have b : (fun t => coord (v := q) (PT4.Cor.rn σ (W t)) i) = fun t => (W t).1 (σ.1.symm i.1) i.2 := funext fun t => congrFun (PT4.Cor.rn_apply' σ (W t) i.1) i.2
  rw [b]; exact hWr _ _

end Restr

end CONN

end
