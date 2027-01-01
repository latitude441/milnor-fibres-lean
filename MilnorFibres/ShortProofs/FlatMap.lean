/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.EvenPeriodRetraction
public import MilnorFibres.ShortProofs.EvenMap

@[expose] public section

/-!
# The clauses of the proposition on the flat map, for the period map of Theorem 3.5

A tool for Theorem 1.2. No statement of the paper has its Lean form in this file.

HAND PROOF. The proposition on the flat map gives, for even `m`, a polynomial map `q` with the properties `EVEN.IsQ` and with the clauses on degree, equivariance, real coefficients, divisibility, Jacobian determinant and zeros. Two clauses are for the pair `(R, Φ')` of Theorem 3.5. The period cone is the set of the points `x ≠ 0` with `q(x)` real: this is `kc_iff`.
The real structure `R` is the real span of the components of `q`: the components are a frame of the flat functions near each regular point, they are in `R`, and `R` is a real form, so the coefficients of a member of `R` in this frame are real. The inner product is not degenerate, so each real vector of coefficients is a vector `u`.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option autoImplicit false


noncomputable section

namespace Z3EvPer

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

open HOLM (FlatCo)

open MvPolynomial (eval pderiv C)

open Z3Flat Z3Per

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

/-- each real linear form on `V` is `x ↦ ⟨u, x⟩` for one vector `u` -/
theorem form_surj (cs : CoxeterSystem M W) (c : B → ℝ) : ∃ u : B →₀ ℝ, ∀ z : B → ℂ, pr M u z = ∑ i, (c i : ℂ) * z i := by
  let L : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := LinearMap.pi fun i => (F16.CoxeterMatrix.geometricForm M).flip (simpleRoot i)
  have hL : ∀ u i, L u i = F16.CoxeterMatrix.geometricForm M u (simpleRoot i) := fun u i => rfl
  have hi : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun u hu => ?_
    by_contra h0
    have h1 := F16.Glue.geometricForm_pos cs u h0
    have h2 : u = ∑ b, u b • (simpleRoot b : B →₀ ℝ) := by
      conv_lhs => rw [← Finsupp.univ_sum_single u]
      exact Finset.sum_congr rfl fun b _ => by simp [simpleRoot]
    have h3 : F16.CoxeterMatrix.geometricForm M u u = 0 := by
      conv_lhs => arg 2; rw [h2]
      rw [map_sum]
      exact Finset.sum_eq_zero fun b _ => by rw [map_smul, ← hL, hu]; simp
    exact h1.ne' h3
  have hs : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi
  obtain ⟨u, hu⟩ := hs c
  refine ⟨u, fun z => ?_⟩
  simp only [CLFOLDOPP.pr, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← hL, hu]

section Pair

variable (hM : IsIrreducible M) (χ) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (he : Even m)

include hM hm2 he in
/-- the real structure of Theorem 3.5 is the real span of the components of `Q` -/
theorem real_iff {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRl cs χ m R) {Q : (B → ℂ) → B → ℂ} (hQ : EVEN.IsQ cs χ m Q) (e : Reg cs) (f : (B → ℂ) → ℂ) :
    f ∈ R e ↔ ∃ u : B →₀ ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = pr M u (Q z) := by
  have hq := Z3Per.q_real hM (by omega) he hR hQ e
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := real_span hR.form (q_frame hQ e) hq hf
    obtain ⟨u, hu⟩ := form_surj (M := M) cs c
    exact ⟨u, hc.mono fun z hz => by rw [hz, hu]⟩
  · rintro ⟨u, hu⟩
    refine RAYM.real_germ hR.form (real_lin hR.form (f := fun i z => Q z i) hq fun i => F16.CoxeterMatrix.geometricForm M u (simpleRoot i)) (hu.mono fun z hz => ?_)
    have h1 : pr M u (Q z) = ∑ i, ((F16.CoxeterMatrix.geometricForm M u (simpleRoot i) : ℝ) : ℂ) * Q z i := by
      simp only [CLFOLDOPP.pr, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    first | exact (hz.trans h1).symm | exact hz.trans h1

/-- the clauses of the proposition on the flat map for the polynomial map `q`, the real structure `R` and the period map `Φ' = Ψ⁻¹` -/
def PropQ (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ' : VC cs ≃ₜ VC cs) (q : B → MvPolynomial B ℂ) : Prop :=
    (∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧
    (∀ (w : W) z, (fun i => eval (LINEZ.gC cs w z) (q i)) = LINEZ.gC cs w fun i => eval z (q i)) ∧
    (∀ (v : B → ℝ) i, (eval (fun j => (v j : ℂ)) (q i)).im = 0) ∧
    (∀ (e : Reg cs) (f : (B → ℂ) → ℂ), f ∈ R e ↔ ∃ u : B →₀ ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = pr M u fun i => eval z (q i)) ∧
    (∀ u ∈ roots cs, NFEXP.lf (pr M u) ^ (m + 1) ∣ ∑ i, C (pr M u (Pi.single i 1)) * q i) ∧
    (∃ c : ℂ, c ≠ 0 ∧ (Matrix.of fun i j => pderiv j (q i)).det = C c * ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (pr M u) ^ m) ∧
    (∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) ∧
    ∀ z : B → ℂ, (∀ i, eval z (q i) = 0) ↔ z = 0

include hM hst hm2 he in
/-- **the proposition on the flat map for the period map of Theorem 3.5**: for each pair `(R, Φ')` with `IsPR` -/
theorem propq_period {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') : ∃ q : B → MvPolynomial B ℂ, EVEN.IsQ cs χ m (fun z i => eval z (q i)) ∧ PropQ cs χ st m R Φ' q := by
  obtain ⟨-, q, -, h1, h2, h3, -, -, -, h4, h5, -, h6, hQ⟩ := MilnorFibres.EvenMap.qmap_new hM χ hm2 hst he
  exact ⟨q, hQ, h1, h2, h3, real_iff χ hM hm2 he hP.real hQ, h4, h5, kc_iff χ hM hm2 hst he hP hQ, h6⟩

end Pair

end Z3EvPer

end
