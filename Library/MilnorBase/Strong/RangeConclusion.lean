/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorBase.Strong.Range
public import Library.MilnorBase.ComplexReflection.Groups
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength

@[expose] public section

/-!
# The range of the strong parking conjecture

HAND PROOF. `conclusion_of_simple`: let `θ` be a system of parameters of degree `D = kh + 1` with only simple fixed points. By the theorem of Bézout it has `D^n` fixed points (`NCBez.bez`). The Intermediate form
(`C86.unit_RHOINT`) gives one system with simple fixed points and with an equivariant bijection onto the noncrossing parking functions. The fixed sets of two such systems are in bijection, and the bijection commutes with `W` and with
`exp(2πi/(kh))` (`ComplexParking.good_iso`). The composite is the bijection for `θ`. `strong_iff`: the strong form contains the clause that all fixed points are simple, so it holds only in the range (`strong_only_if`). In the range all
fixed points of all systems are simple (`range_simple`), and `conclusion_of_simple` gives the other clauses.

FIDELITY. This is a support file. `strong_iff` is a form of the range theorem of the paper "The Strong Parking Conjecture for reflection groups", which this paper cites.
Here `k = m + 1`, `W` is a finite irreducible reflection group given by isometries of `ℝ^n`, and the strong form has three clauses: the number of the fixed points, their simplicity, and the bijection.
-/

noncomputable section

open MvPolynomial Module Matrix NCCount

open NCL (EV)

namespace PARKRANGE

variable {n : ℕ}

/-- `W` as a group of complex matrices -/
def crho (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) : W →* GL (Fin n) ℂ :=
  MonoidHom.toHomUnits { toFun := fun w => NCL.cmat w.1, map_one' := NCL.cmat_one, map_mul' := NCL.cmat_mul }

variable {W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)}

theorem crho_coe (w : W) : ((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = C86.cM W w := (C86.cM_eq w).symm

theorem VT_eq (θ : Fin n → MvPolynomial (Fin n) ℂ) : C86.VT θ = ComplexParking.VT θ := by
  ext x; simp [C86.VT, ComplexParking.VT, sub_eq_zero]

theorem good_of {c : W} {m : ℕ} {θ : Fin n → MvPolynomial (Fin n) ℂ} (h : PARKSTRONG.Choice W c m θ)
    (h2 : ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) :
    ComplexParking.IsGoodMap (crho W).range ((m + 1) * orderOf c + 1) θ where
  hom := h.hom
  zero := h.zero
  equiv := by
    rintro ⟨_, w, rfl⟩ x
    funext i
    change eval (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (θ i) = (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (θ s)) i
    rw [crho_coe, h.equiv]; rfl
  simple := fun x hx => h2 x (by rw [VT_eq]; exact hx)

/-- a system with only simple fixed points satisfies the conclusion of the conjecture -/
theorem conclusion_of_simple {c : W} {m : ℕ} (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) {θ : Fin n → MvPolynomial (Fin n) ℂ}
    (hθ : PARKSTRONG.Choice W c m θ) (hs : ∀ x ∈ C86.VT θ, (Matrix.of fun i j => eval x (pderiv j (θ i - X i))).det ≠ 0) :
    PARKSTRONG.Conclusion W c m θ := by
  have : Finite W := hW.fin
  have hh : 1 ≤ orderOf c := orderOf_pos c
  have hk : 1 ≤ m + 1 := by omega
  have hD := two_le_deg c m
  refine ⟨?_, hs, ?_⟩
  · have h1 := NCBez.bez θ ((m + 1) * orderOf c + 1) hD hθ.hom hθ.zero (fun x hx => hs x fun i => by rw [map_sub, eval_X, hx, sub_self])
    rw [Fintype.card_fin] at h1
    rw [← h1]; congr 1; ext x; simp [C86.VT, sub_eq_zero]
  · obtain ⟨θ0, a, z, f, e, -, s, Φ, h1, h2, h3⟩ := C86.unit_RHOINT _ W c m hW hc
    have hg0 := good_of (c := c) (m := m) ⟨a, z, f, e⟩ s
    have hg := good_of hθ hs
    obtain ⟨g, f1, f2, f3⟩ := ComplexParking.good_iso hk hh hg hg0
    rw [← VT_eq, ← VT_eq] at f1
    rw [← VT_eq] at f2 f3
    have eo : ComplexParking.om (m + 1) (orderOf c) = Complex.exp (2 * Real.pi * Complex.I / (((m + 1 : ℕ) : ℂ) * orderOf c)) := rfl
    have f2' : ∀ w : W, ∀ x ∈ C86.VT θ, g (C86.cM W w *ᵥ x) = C86.cM W w *ᵥ g x := fun w x hx => by
      have := f2 ⟨crho W w, w, rfl⟩ x hx
      change g (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) = ((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ g x at this
      rwa [crho_coe] at this
    have self : ∀ x ∈ C86.VT θ, (fun s => eval x (θ s)) = x := fun x hx => by rw [VT_eq] at hx; exact funext hx
    refine ⟨fun x => Φ (g x), h1.comp f1, fun w x hx => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
    · rw [VT_eq]; intro i
      have := congrFun (hg.equiv ⟨crho W w, w, rfl⟩ x) i
      change eval (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ x) (θ i) = (((crho W w : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *ᵥ fun s => eval x (θ s)) i at this
      rwa [crho_coe, self x hx] at this
    · simp only [f2' w x hx]; exact (h2 w _ (f1.1 hx)).2
    · rw [VT_eq, ← eo]; intro i
      have := congrFun (ComplexParking.good_equiv hk hh hg 1 1 x) i
      simp only [zpow_one, ComplexParking.mat_one, one_mulVec] at this
      rw [this, self x hx]
    · rw [← eo]; simp only [f3 x hx]; exact (h3 _ (f1.1 hx)).2

/-- **the strong version of the conjecture holds for `W`, `c` and `k = m + 1` if and only if** `n = 1`, or `n = 2` and `k = 1`, or `n = 2`,
`k = 2` and `h` is odd -/
theorem strong_iff (W : Subgroup (EV n ≃ₗᵢ[ℝ] EV n)) (c : W) (m : ℕ) (hW : IsFinIrrRefl W) (hc : IsCoxeterElt W c) :
    PARKSTRONG.Strong W c m ↔ InRange n (m + 1) (orderOf c) :=
  ⟨strong_only_if W c m hW hc, fun h θ hθ => conclusion_of_simple hW hc hθ ((range_simple W c m hW hc).mpr h θ hθ)⟩

end PARKRANGE

end
