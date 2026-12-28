/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.EvenLevelsTheorem

/-!
# The text after Proposition 6.6: at even levels the map of 6.6(3) is a `W × Dih`-homotopy equivalence

PRINTED TEXT (after Proposition 6.6): "If `m` is even and `P` is the form of Theorem 6.2, then the map in (3) is a homeomorphism onto `Z` followed by the inclusion, so by Theorem 1.2 it is a `W × Dih`-homotopy equivalence."

HAND PROOF. The map in (3) is the composite of a `W × Dih`-homeomorphism of `|Δ|` with `S = 𝒦 ∩ {Re P = 1}` and of `x ↦ P(x)^{-1/D} x`. At an even level `𝒦 = {x ≠ 0 : q(x) ∈ V}` and `P = ⟨q, q⟩` is real and positive on `𝒦`. So `S = {x : q(x) ∈ V, P(x) = 1} = Z`, on `S` one has `P(x) = 1`, and `x ↦ P(x)^{-1/D} x` is the identity of `Z`. So the map is a homeomorphism onto `Z` followed by the inclusion. By Theorem 1.2(2) there is a homotopy `H` of `{P = 1}` that commutes with `W × Dih`, is constant on `Z` and ends in `Z`. So the inclusion of `Z` is a `W × Dih`-homotopy equivalence, with the inverse `H_1`.

FIDELITY. `q` is any map with the properties of Proposition 6.1 (`EVEN.IsQ`), `P = sqQ M q` is `⟨q, q⟩`. `𝒦 = KC cs χ st m Φ'` for the inverse `Φ'` of a period map with its real form (`Z3Per.IsPR`); such a map exists by Theorem 3.5. `σ` is any `W × Dih`-homeomorphism of the complex with `S`; one exists by the first part of the claim. The powers are the principal ones. `DG cs D` is `W × Dih` and acts on `V_ℂ` by `AC` (`IsCj`), on `{P = 1}` by the restriction `AY` and on the complex by the action with the sign `s`. No cited theorem.

Reader verdicts:
- `even_conj`: SAME, the text after Proposition 6.6, even m: The map of 6.6(3) is a homeomorphism onto Z followed by the inclusion and a W x Dih-homotopy equivalence. The map q (Proposition 6.1) and the dihedral action (2.1) are given data, as in the paper.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.EvenConj
open F1 F16 F18 F74 CLCHART CLHALF CLFOLDOPP FUSSPL
open N3REC HXP3T95HT MILROT PLDIH
open MvPolynomial (eval)
open MilnorFibres.EvenLevels (RealAt Properties)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- **The text after Proposition 6.6, even levels.** Hand proof and fidelity: the head of the file. -/
theorem even_conj (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (he : Even m) (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Ψ : VC cs ≃ₜ VC cs} (hPR : Z3Per.IsPR cs χ st m R Ψ.symm)
    {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) :
    -- on the cone `P` is real and positive, and `S = K ∩ {Re P = 1}` is `Z`
    (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re) ∧
    (∀ z : B → ℂ, (z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ (eval z (EVMIL.sqQ M q)).re = 1) ↔ (eval z (EVMIL.sqQ M q) = 1 ∧ RealAt q z)) ∧
    ∃ hP : IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q), ∃ AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ), IsCj cs (m * χ.order + 2) AC ∧
      ∃ AY : MulAction (DG cs (m * χ.order + 2)) hP.Lev, (∀ g (x : hP.Lev), (AY.smul g x).1 = AC.smul g x.1) ∧
        ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (VT χ m)) (h : IsDih χ m s a),
          letI := a; haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩; letI := AY
          -- the homeomorphism with `S` exists
          (∃ σ : HXP3T95HT.R (Kx χ m) ≃ₜ {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ (eval z (EVMIL.sqQ M q)).re = 1}, ∀ (g : DG cs (m * χ.order + 2)) t, (σ (g • t)).1 = AC.smul g (σ t).1) ∧
          -- and for each one the composite with `x ↦ P(x)^(-1/D) x` is a homeomorphism onto `Z` and a `W × Dih`-homotopy equivalence
          ∀ σ : HXP3T95HT.R (Kx χ m) ≃ₜ {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ (eval z (EVMIL.sqQ M q)).re = 1}, (∀ (g : DG cs (m * χ.order + 2)) t, (σ (g • t)).1 = AC.smul g (σ t).1) →
            ∃ f : C(HXP3T95HT.R (Kx χ m), hP.Lev), (∀ t, (f t).1 = (eval (σ t).1 (EVMIL.sqQ M q)) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (σ t).1) ∧
              (∃ e : HXP3T95HT.R (Kx χ m) ≃ₜ {x : hP.Lev // RealAt q x.1}, ∀ t, (e t).1 = f t) ∧ IsGHE (DG cs (m * χ.order + 2)) f := by
  have hK := fun z => Z3EvPer.kc_iff χ hM hm2 hst he hPR hQ z
  have hpos : ∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re := fun z hz => EVMIL.sq_pos hQ ((hK z).1 hz).1 ((hK z).1 hz).2
  obtain ⟨-, -, -, -, hP, AC, hAC, AY, hAY, hZst, ⟨H, H0, H1, H2, H3⟩, -, key⟩ := EvenLevels.properties_of hM χ he hm2 hQ
  have hS : ∀ z : B → ℂ, (z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ (eval z (EVMIL.sqQ M q)).re = 1) ↔ (eval z (EVMIL.sqQ M q) = 1 ∧ RealAt q z) := fun z => by
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Complex.ext h2 (hpos z h1).1, ((hK z).1 h1).2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(hK z).2 ⟨fun h0 => ?_, h2⟩, by rw [h1, Complex.one_re]⟩
      have h3 := ev_smul hP.hom 0 z
      rw [zero_smul, zero_pow (by omega), zero_mul, ← h0, h1] at h3
      exact one_ne_zero h3
  refine ⟨hpos, hS, hP, AC, hAC, AY, hAY, fun s a h => ?_⟩
  letI := a
  haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
  letI := AY
  obtain ⟨⟨e, he'⟩, -⟩ := key s a h
  -- `S` and `Z` are the same subspace
  let j : {x : hP.Lev // RealAt q x.1} ≃ₜ {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ (eval z (EVMIL.sqQ M q)).re = 1} :=
    { toFun := fun x => ⟨x.1.1, (hS _).2 ⟨x.1.2, x.2⟩⟩
      invFun := fun z => ⟨⟨z.1, ((hS _).1 z.2).1⟩, ((hS _).1 z.2).2⟩
      left_inv := fun x => rfl
      right_inv := fun z => rfl
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  refine ⟨⟨e.trans j, fun g t => ?_⟩, fun σ hσ => ?_⟩
  · show (e (g • t)).1.1 = AC.smul g (e t).1.1
    rw [he' g t, hAY]
  · let e₁ := σ.trans j.symm
    have h1 : ∀ t, (e₁ t).1.1 = (σ t).1 := fun t => rfl
    let f : C(HXP3T95HT.R (Kx χ m), hP.Lev) := ⟨fun t => (e₁ t).1, continuous_subtype_val.comp e₁.continuous⟩
    have hf : ∀ (g : DG cs (m * χ.order + 2)) t, f (g • t) = g • f t := fun g t => Subtype.ext ((hσ g t).trans (hAY g (f t)).symm)
    refine ⟨f, fun t => ?_, ⟨e₁, fun t => rfl⟩, hf, ?_⟩
    · have h2 : eval (σ t).1 (EVMIL.sqQ M q) = 1 := ((hS _).1 (σ t).2).1
      rw [h2, Complex.one_cpow, one_smul]; rfl
    · have H1' : ∀ x, RealAt q (H (1, x)).1 := H1
      let p : C(hP.Lev, HXP3T95HT.R (Kx χ m)) := ⟨fun x => e₁.symm ⟨H (1, x), H1' x⟩, e₁.symm.continuous.comp (Continuous.subtype_mk (H.continuous.comp (continuous_const.prodMk continuous_id)) _)⟩
      have hfp : ∀ x, f (p x) = H (1, x) := fun x => congrArg Subtype.val (e₁.apply_symm_apply ⟨H (1, x), H1' x⟩)
      have fi : Function.Injective f := fun x y hxy => e₁.injective (Subtype.ext hxy)
      refine ⟨p, fun g x => fi ?_, ?_, ?_⟩
      · rw [hf, hfp, hfp]; exact H3 g 1 x
      · have : p.comp f = ContinuousMap.id _ := ContinuousMap.ext fun t => fi (by
          show f (p (f t)) = f t
          rw [hfp]; exact H2 1 (f t) (e₁ t).2)
        rw [this]
        exact ⟨ContinuousMap.Homotopy.refl _, fun g u t => rfl⟩
      · refine GHo.symm ⟨⟨⟨fun u => H u, H.continuous⟩, fun x => H0 x, fun x => (hfp x).symm⟩, fun g u x => H3 g u x⟩
end MilnorFibres.EvenConj
end
#print axioms MilnorFibres.EvenConj.even_conj
