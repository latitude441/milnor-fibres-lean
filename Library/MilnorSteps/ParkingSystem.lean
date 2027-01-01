/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootSign
public import Library.MilnorBase.Strong.Bijection
public import Library.MilnorTools.EvalZeroOfHom
public import Library.MilnorTools.RhoSimple
public import Library.MilnorSteps.ParkingSystemTools
public import Library.MilnorBase.ComplexReflection.GroupsForParking
public import Library.MilnorBase.Noncrossing.InvariantTheory
public import Mathlib
public import Library.MilnorBase.RootSystem.Fixer
public import Library.MilnorBase.RootSystem.Main
public import Library.MilnorBase.Noncrossing.ReflectionLength
public import Library.MilnorBase.Koszul.DeformationForParking
public import Library.MilnorBase.Koszul.DualityForParking

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Remark 6.4.

HAND PROOF

Remark 6.4. In the orthonormal coordinates of a realization of `W` the map `q` is a polynomial map `f` that is homogeneous of degree `kh+1` and commutes with `W`; `b^(2k+1)` divides `b o f` for each normal vector `b` of a reflection, and `det(df)` is a nonzero constant times the product of the `b^(2k)`.
The only zero of `f` is `0`: let `f(x) = 0`, and let `Y` be the space of the `v` with `b(v) = 0` for all roots `b` with `b(x) = 0`. By the divisibility and the determinant `df_x` maps `Y` onto `Y`, so it is injective on `Y`. By Euler `df_x(x) = (kh+1) f(x) = 0`, and `x` is in `Y`, so `x = 0`. So `f` is a system.
All Coxeter elements have the same order `h`. The surjective map with the multiplicities, and the bijection if all solutions are simple, are the theorems on systems. If there is a bijection, then `f` has `(kh+1)^n` fixed points. By Bezout the multiplicities have the sum `(kh+1)^n`, and each is at least `1`, so each is `1`.
Part (B) is Theorem 6.2.

FIDELITY STATEMENT

* `QLINK.unitProof_QLINK`, `QLINK.iso_iff_reduced` (Remark 6.4). `QLINK.unitProof_QLINK`, part (A): in orthonormal coordinates `q` is a system of degree `kh + 1`; there is an equivariant surjective map from the `k`-noncrossing parking functions to the solutions of `q(x) = x`, with as many elements over a point as its multiplicity; there is an equivariant bijection exactly if all solutions are simple, and this holds in the three small cases of the text. Part (B): `⟨q, q⟩` is a good form, and the points of `{P = 1}` with `q(x)` real are an equivariant strong deformation retract. `QLINK.iso_iff_reduced` is the equivalence for each system. `MilnorFibres.EvenLevels.two_sets` is the last part of the remark: the two sets are different, and so are the orders of the cyclic groups. In Lean `k = j + 1`. The results of the paper on the Strong Parking Conjecture that the remark cites are proved in `Library/`; none is a hypothesis. The sentence "We do not know whether it holds for all W and k" states nothing.
  AI reader verdict for `QLINK.unitProof_QLINK`: it contains the sentences of the remark on the system, the surjective map, the count, the bijection and the small cases. The Lean statement was read alone, and later it was compared with the printed text; at this comparison the reader knew the print.
  AI reader verdict for `QLINK.iso_iff_reduced`: the equivalence of the remark for each system, read and compared in the same way.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

noncomputable section

open MvPolynomial Module Matrix

namespace QLINK

section sys

variable {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))}

/-- a flat map of the level `2 k` (homogeneous of degree `k h + 1`, `W`-equivariant, `b^(2k+1)` divides `b ∘ f`, the Jacobian determinant is a nonzero constant times `∏ b^(2k)`) is a system of degree `k h + 1`:
the first two clauses are those of a system, and `f(x) = 0` only for `x = 0` is `FLATFORM.zero_of` -/
theorem flat_sys [Finite W] {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} (hf : FLATMAP.Flat W h k f) (hd : FLATMAP.DetF W k f) : PaperP.IsSys W (k * h + 1) f := by
  refine ⟨⟨hf.hom, fun w x i => ?_⟩, fun x hx => FLATFORM.zero_of hf hd x hx⟩
  have h1 := congrFun (hf.equ w.1 w.2 x) i
  rw [C86.cM_eq]
  exact h1

/-- the number of the parking functions -/
theorem park_card {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (j : ℕ) : (C86.RPark W c (j + 1)).ncard = ((j + 1) * orderOf c + 1) ^ n := by
  obtain ⟨θ0, a, z, f, e, -, s, Φ, h1, -⟩ := C86.unit_RHOINT _ W c j hW hc
  rw [← (PARKRANGE.conclusion_of_simple hW hc ⟨a, z, f, e⟩ s).1, ← h1.image_eq, h1.injOn.ncard_image]

/-- for ONE system: the equivariant bijection with `Park_c(k)` exists if and only if all fixed points are simple -/
theorem iso_iff_reduced {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (j : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : PaperP.IsSys W ((j + 1) * orderOf c + 1) T) : PaperP.IsoR c j T ↔ PaperP.Reduced T := by
  refine ⟨fun h => ?_, fun h => (PaperP.intro_main hW hc j).2.2.1 T hT h⟩
  have hD := PaperP.two_le (c := c) hW j
  obtain ⟨Φ, b, -⟩ := h
  have hcount : (ComplexParking.VT T).ncard = ((j + 1) * orderOf c + 1) ^ n := by
    rw [← park_card hW hc j, ← b.image_eq, b.injOn.ncard_image]
  intro x hx
  have := (PARKDEGEN.quot_finrank hD hT.1.1 hT.2).1
  exact (PARKDEGEN.mult_eq_one_iff hx).mp (PARKSTRONGBIJ.simple_of_count hD hT.1.1 hT.2 hcount x hx)

/-- what the first paper gives for one system `T` of degree `k h + 1`, `k = j + 1`: a surjective equivariant map from `Park_c(k)` to the fixed points with `mult(v)` elements over `v`;
a bijection exactly when all fixed points are simple; and this holds if `n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd -/
def ParkOf (c : W) (j : ℕ) (T : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  (∃ Φ : Set W × (Fin (j + 2) → W) → Fin n → ℂ, Set.MapsTo Φ (C86.RPark W c (j + 1)) (ComplexParking.VT T) ∧ Set.SurjOn Φ (C86.RPark W c (j + 1)) (ComplexParking.VT T) ∧
      (∀ w : W, ∀ a ∈ C86.RPark W c (j + 1), Φ (PaperP.lact w a) = C86.cM W w *ᵥ Φ a) ∧ (∀ a ∈ C86.RPark W c (j + 1), Φ (PaperP.rot c a) = PaperP.omR c j • Φ a) ∧
      ∀ v ∈ ComplexParking.VT T, {a | a ∈ C86.RPark W c (j + 1) ∧ Φ a = v}.ncard = PARKDEGEN.mult T v) ∧
  (PaperP.IsoR c j T ↔ PaperP.Reduced T) ∧
  (n = 1 ∨ (n = 2 ∧ j + 1 = 1) ∨ (n = 2 ∧ j + 1 = 2 ∧ Odd (orderOf c)) → PaperP.IsoR c j T)

theorem parkOf {c : W} (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (j : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
    (hT : PaperP.IsSys W ((j + 1) * orderOf c + 1) T) : ParkOf c j T :=
  ⟨(PaperP.intro_all hW hc j).2.1 T hT, iso_iff_reduced hW hc j hT, fun h => (PaperP.strongIso_iff hW hc j).mpr h T hT⟩

end sys

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open MvPolynomial (eval)

/-- **QLINK**: the flat map `q` of the even level `m = 2 k` (`k = j + 1`) is a system of degree `k h + 1` of the parking paper, and the points of `{⟨q, q⟩ = 1}` with `q` real are a strong deformation retract of `{⟨q, q⟩ = 1}`. -/
def UNIT_QLINK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (j : ℕ),
    (∃ q : B → MvPolynomial B ℂ, (∀ i, (q i).IsHomogeneous ((j + 1) * χ.order + 1)) ∧ EVEN.IsQ cs χ ((j + 1) + (j + 1)) (fun z i => eval z (q i))) ∧
    ∀ q : B → MvPolynomial B ℂ, (∀ i, (q i).IsHomogeneous ((j + 1) * χ.order + 1)) → EVEN.IsQ cs χ ((j + 1) + (j + 1)) (fun z i => eval z (q i)) →
      (Nonempty (C86.Rlz cs (Fintype.card B)) ∧ ∀ R : C86.Rlz cs (Fintype.card B), NCCount.IsFinIrrRefl R.G ∧ (∃ c : R.G, NCCount.IsCoxeterElt R.G c) ∧
        ∃ f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ, (∀ z, EVMIL.T R (fun i => eval z (q i)) = fun i => eval (EVMIL.T R z) (f i)) ∧
          ∀ c : R.G, NCCount.IsCoxeterElt R.G c → orderOf c = χ.order ∧ PaperP.IsSys R.G ((j + 1) * orderOf c + 1) f ∧ ParkOf c j f) ∧
      ∃ hP : MILROT.IsGood cs (((j + 1) + (j + 1)) * χ.order + 2) (EVMIL.sqQ M q),
        ∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ (∀ x i, (eval (H (1, x)).1 (q i)).im = 0) ∧ (∀ t (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → H (t, x) = x) ∧
          ∀ (g : MILROT.GG cs (((j + 1) + (j + 1)) * χ.order + 2)) t x, H (t, g • x) = g • H (t, x)

theorem unitProof_QLINK : UNIT_QLINK := by
  intro B W _ _ M _ _ cs hM χ j
  have e : ((j + 1) + (j + 1)) / 2 = j + 1 := by omega
  have hm2 : 2 ≤ (j + 1) + (j + 1) := by omega
  refine ⟨?_, fun q hq hQ => ⟨⟨C86.exists_real cs, fun R => ?_⟩, ?_⟩⟩
  · obtain ⟨st, hst, -⟩ := VIII11M.st_ex hM χ
    obtain ⟨-, -, h2⟩ := unitProof_EVENFREE B W M cs hM χ ((j + 1) + (j + 1)) ⟨j + 1, rfl⟩ hm2
    obtain ⟨-, -, q, hq, hQ, -⟩ := h2 hM hm2 st hst
    exact ⟨q, fun i => by have := hq i; rwa [e] at this, hQ⟩
  · obtain ⟨f, hf, hd, -, h⟩ := EVFREE.flat_ex hM χ R (by omega : 1 ≤ j + 1) hQ
    have hW := R.irr hM
    have : Finite R.G := hW.fin
    have hc0 := R.cox rfl χ
    refine ⟨hW, ⟨_, hc0⟩, f, h, fun c hc => ?_⟩
    have ho : orderOf c = χ.order := (VI97.order_eq hW hc hc0).trans (MulEquiv.orderOf_eq R.e _)
    have hs : PaperP.IsSys R.G ((j + 1) * orderOf c + 1) f := by rw [ho]; exact flat_sys hf hd
    exact ⟨ho, hs, parkOf hW hc j hs⟩
  · have hP := EVFREE.sq_good hM χ hm2 ⟨j + 1, rfl⟩ (fun i => by rw [e]; exact hq i) hQ
    exact ⟨hP, EVFREE.retr_ex hM χ hm2 ⟨j + 1, rfl⟩ hQ hP⟩

end QLINK

end
