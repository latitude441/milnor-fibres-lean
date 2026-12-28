/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.IterateRetraction
import MilnorFibres.ShortProofs.PeriodicPoints
import Library.MilnorTools.RootSign
import Library.MilnorSteps.MainLevels

/-!
# The sentence after Theorem 6.13: the points with `q^r` real and the complex of the level `m'`

PRINTED TEXT (after Theorem 6.13). "As $m'\ge2$, part (2) and Theorem 1.1 show that the inverse image $Z_r$ of the unit sphere of $V$ under $q^r$ is $W\times\mu_{D'}$-homotopy equivalent to $|\CPF^{(m')}(W)|$."
From the theorem: $r\ge1$, $m'=2(\kappa^r-1)/h$, $D'=m'h+2=2\kappa^r$, $P_r(x)=\langle q^r(x),q^r(x)\rangle$, $Z_r=\{x\in\VC:q^r(x)\in V,\ P_r(x)=1\}$.

HAND PROOF. As `κ = kh + 1 ≥ 2` and `r ≥ 1`, `κ^r - 1` is a positive multiple of `h`, so `m' ≥ 2` and `m'` is even. By Theorem 6.13 (1) `P_r` is a good form of degree `D'`, and by (2) `Z_r` is a strong deformation retract of `{P_r = 1}` through maps that commute with `G = W × μ_{D'}`. A point `x` of `{P_r = 1}` is in `Z_r` if and only if the end map of the homotopy fixes it. So `Z_r` is stable under `G`, and the inclusion of `Z_r` is a `G`-homotopy equivalence. Theorem 1.1 for the level `m'` and the good form `P_r` says that `{P_r = 1}` is `G`-homotopy equivalent to the complex, where `e^{2πi/D'}` acts as the rotation or as its inverse. Compose the two.

FIDELITY STATEMENT. `cs` is a Coxeter system of the finite irreducible group `W`, `V_ℂ = B → ℂ` in the basis of the simple roots, `h = χ.order`, `m = k + k`, `k ≥ 1`. `q` is ANY map with the properties of Proposition 6.1 (`EVEN.IsQ`), and `pmap q` is the map. The theorem gives `m'` with `m' ≥ 2`, `m'` even and `m'h + 2 = 2(kh+1)^r`, and the form `P`, which is the Coxeter form of `q^r(z)` with itself, is good of degree `m'h + 2`, and has real coefficients in the sense `P(conj z) = conj P(z)`. `Z` is a set of `V_ℂ` that is stable under `W × μ_{D'}` and that consists exactly of the `z` with `q^r(z)` real and `P(z) = 1`. For both directions `s` of the rotation the complex `R (Kx χ m')` of the level `m'` is `W × μ_{D'}`-homotopy equivalent to `Z`. No cited theorem.
Reader verdicts:
- `MilnorFibres.IterateComplex.iterate_complex`: SAME, the sentence after Theorem 6.13: Z_r is the set of all points with q^r real and P_r = 1; both signs of the rotation. q enters by its properties, as in the paper after Proposition 6.1.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.IterateComplex
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MvPolynomial (eval pderiv)
open EVMIL (T T_add T_smul T_inj0 T_gC T_dot T_ker sb sb_eval sb_pd)
open EVFREE (S T_S S_T T_cont S_cont T_inj real_S)
open N3REC (Eqv GHo GEquiv GInv)
open MILROT Topology Matrix
open PeriodicPoints (pmap T_iter)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem real_T {n : ℕ} (R : C86.Rlz cs n) {u : B → ℂ} (h : ∀ i, (u i).im = 0) (i : Fin n) : (T R u i).im = 0 := by
  simp only [T, Complex.im_sum, Complex.im_mul_ofReal, h, zero_mul, Finset.sum_const_zero]

theorem T_star {n : ℕ} (R : C86.Rlz cs n) (z : B → ℂ) : T R (fun i => (starRingEnd ℂ) (z i)) = star (T R z) := by
  funext k
  show ∑ b, _ = (starRingEnd ℂ) (∑ b, _)
  rw [map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul, Complex.conj_ofReal]

/-- a stable set to which the level retracts through equivariant maps -/
theorem retract_equiv {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] {Z : Type} [TopologicalSpace Z] [MulAction G Z] (j : C(Z, Y)) (hj : Eqv G j) (r : C(Y, Z)) 
    (H : C(unitInterval × Y, Y)) (H0 : ∀ y, H (0, y) = y) (H1 : ∀ y, H (1, y) = j (r y)) (H2 : ∀ z, r (j z) = z) (hr : Eqv G r) (Hg : ∀ (g : G) t y, H (t, g • y) = g • H (t, y)) : GEquiv G Y Z := by
  refine ⟨r, j, hr, hj, ?_, ?_⟩
  · refine GHo.symm ⟨⟨H, fun y => H0 y, fun y => H1 y⟩, fun g t y => Hg g t y⟩
  · have k : r.comp j = ContinuousMap.id _ := ContinuousMap.ext H2
    rw [k]; exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩

/-- **The sentence after Theorem 6.13.** Hand proof and fidelity: the head of the file. -/
theorem iterate_complex (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {k : ℕ} (hk : 1 ≤ k) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) (pmap q)) {r : ℕ} (hr : 1 ≤ r) :
    ∃ m' : ℕ, 2 ≤ m' ∧ Even m' ∧ m' * χ.order + 2 = 2 * (k * χ.order + 1) ^ r ∧
      ∃ (P : MvPolynomial B ℂ) (hP : IsGood cs (m' * χ.order + 2) P),
        (∀ z, eval z P = ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * (pmap q)^[r] z i * (pmap q)^[r] z j) ∧
        (∀ z : B → ℂ, eval (fun i => (starRingEnd ℂ) (z i)) P = (starRingEnd ℂ) (eval z P)) ∧
        ∃ Z : SubMulAction (GG cs (m' * χ.order + 2)) (B → ℂ), (∀ z, z ∈ Z ↔ (∀ i, ((pmap q)^[r] z i).im = 0) ∧ eval z P = 1) ∧
          ∀ s : Bool, ∃ (a : MulAction (GG cs (m' * χ.order + 2)) (VT χ m')) (hr : IsRot χ m' s a),
            letI := a; haveI : GInv (GG cs (m' * χ.order + 2)) (Kx χ m') := ⟨hr.inv⟩
            GEquiv (GG cs (m' * χ.order + 2)) (HXP3T95HT.R (Kx χ m')) Z := by
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨f, hf, hd, hre, h⟩ := EVFREE.flat_ex hM χ R hk hQ
  haveI : Finite R.G := (R.irr hM).fin
  have ho : orderOf (R.e (χ.prod true * χ.prod false)) = χ.order := MulEquiv.orderOf_eq R.e _
  obtain ⟨l, P0, hl, hom, hval, hcj, hinv, hcrit, H, Hc, Hm, H0, H1, H2, Hg, -⟩ :=
    ITRETRACT.iterates _ R.G _ (R.irr hM) (R.cox rfl χ) k f (by rw [ho]; exact hf) hd hre r
  rw [ho] at hl hom
  have Hg' : ∀ g ∈ R.G, ∀ w : ℂ, w ^ (2 * l * χ.order + 2) = 1 → ∀ t x, eval x P0 = 1 → H t (w • (NCL.cmat g *ᵥ x)) = w • (NCL.cmat g *ᵥ H t x) := by
    rw [ho] at Hg; exact Hg
  have hh : 1 ≤ χ.order := show 0 < χ.order from orderOf_pos _
  have hκ : 1 ≤ k * χ.order := Nat.mul_pos hk hh
  have hκr : k * χ.order + 1 ≤ (k * χ.order + 1) ^ r := le_self_pow₀ (by omega) (by omega)
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0, zero_mul] at hl; omega
    · exact h0
  have it : ∀ z, T R ((pmap q)^[r] z) = (EVRETRACT.val f)^[r] (T R z) := fun z => T_iter h r z
  have rl : ∀ z, (∀ i, ((pmap q)^[r] z i).im = 0) ↔ ∀ i, ((EVRETRACT.val f)^[r] (T R z) i).im = 0 := fun z => by
    rw [← it]; exact ⟨fun h => real_T R h, fun h => real_S R h⟩
  have hD : 2 * l * χ.order + 2 = 2 * (k * χ.order + 1) ^ r := by
    have : 2 * l * χ.order = 2 * (l * χ.order) := by ring
    rw [this, hl]; omega
  have hP : IsGood cs (2 * l * χ.order + 2) (sb R P0) := by
    refine ⟨NCL.hom_of_eval fun y => ?_, fun w z => ?_, fun z hz => ?_⟩
    · rw [sb_eval, sb_eval, T_smul]; exact SETCMP.eval_smul hom (2 : ℂ) _
    · rw [sb_eval, sb_eval, T_gC]; exact hinv _ ⟨w, rfl⟩ _
    · refine T_inj0 R (hcrit _ fun i => ?_)
      refine congrFun (T_ker R (u := fun k => eval (T R z) (pderiv k P0)) fun b => ?_) i
      rw [← sb_pd]; exact hz b
  have m1 : ∀ x : hP.Lev, eval (T R x.1) P0 = 1 := fun x => (sb_eval R P0 x.1).symm.trans x.2
  have m2 : ∀ y, eval y P0 = 1 → S R y ∈ hP.Lev := fun y hy => by
    show eval (S R y) (sb R P0) = 1
    rw [sb_eval, T_S]; exact hy
  let HL : C(unitInterval × hP.Lev, hP.Lev) := ⟨fun p => ⟨S R (H p.1 (T R p.2.1)), m2 _ (Hm _ _ (m1 p.2))⟩,
    ((S_cont R).comp (Hc.comp (continuous_fst.prodMk ((T_cont R).comp (continuous_subtype_val.comp continuous_snd))))).subtype_mk _⟩
  have hHL : ∀ t x, T R (HL (t, x)).1 = H t (T R x.1) := fun t x => T_S R _
  have HL0 : ∀ x, HL (0, x) = x := fun x => Subtype.ext (T_inj R (by rw [hHL, H0 _ (m1 x)]))
  have HL1 : ∀ x i, ((pmap q)^[r] (HL (1, x)).1 i).im = 0 := fun x => (rl _).2 (by rw [hHL]; exact H1 _ (m1 x))
  have HL2 : ∀ x : hP.Lev, (∀ i, ((pmap q)^[r] x.1 i).im = 0) → HL (1, x) = x := fun x hx => Subtype.ext (T_inj R (by rw [hHL, H2 _ (m1 x) ((rl _).1 hx)]))
  have HLg : ∀ (g : GG cs (2 * l * χ.order + 2)) t x, HL (t, g • x) = g • HL (t, x) := fun g t x => by
    have hw : ((g.2 : ℂˣ) : ℂ) ^ (2 * l * χ.order + 2) = 1 := (mem_rootsOfUnity' _ _).1 g.2.2
    have e1 : ∀ y : B → ℂ, T R (g • y) = ((g.2 : ℂˣ) : ℂ) • (NCL.cmat (R.f g.1) *ᵥ T R y) := fun y => by rw [gg_smul, T_smul, T_gC]
    refine Subtype.ext (T_inj R ?_)
    rw [hHL]
    show H t (T R (g • x.1)) = T R (g • (HL (t, x)).1)
    rw [e1, e1, hHL]; exact Hg' _ ⟨g.1, rfl⟩ _ hw t _ (m1 x)
  let Z : SubMulAction (GG cs (2 * l * χ.order + 2)) (B → ℂ) := ⟨{z | (∀ i, ((pmap q)^[r] z i).im = 0) ∧ eval z (sb R P0) = 1}, fun g z hz => by
    have h1 : HL (1, g • (⟨z, hz.2⟩ : hP.Lev)) = g • (⟨z, hz.2⟩ : hP.Lev) := by rw [HLg, HL2 _ hz.1]
    refine ⟨?_, (g • (⟨z, hz.2⟩ : hP.Lev)).2⟩
    have h2 := HL1 (g • (⟨z, hz.2⟩ : hP.Lev))
    rw [h1] at h2; exact h2⟩
  refine ⟨2 * l, by omega, ⟨l, by ring⟩, hD, sb R P0, hP, fun z => ?_, fun z => ?_, Z, fun z => Iff.rfl, fun s => ?_⟩
  · rw [sb_eval, hval, ← T_dot R, it]
    exact Finset.sum_congr rfl fun i _ => pow_two _
  · rw [sb_eval, sb_eval, T_star]; exact hcj _
  · obtain ⟨-, hall⟩ := PLZ1M.main_thm B W M cs hM χ (2 * l) (by omega)
    obtain ⟨a, hr, he⟩ := hall (sb R P0) hP s
    refine ⟨a, hr, ?_⟩
    letI := a; haveI : GInv (GG cs (2 * l * χ.order + 2)) (Kx χ (2 * l)) := ⟨hr.inv⟩
    have he' : GEquiv (GG cs (2 * l * χ.order + 2)) (HXP3T95HT.R (Kx χ (2 * l))) hP.Lev := he
    refine he'.trans ?_
    let j : C(Z, hP.Lev) := ⟨fun z => ⟨z.1, z.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    let r' : C(hP.Lev, Z) := ⟨fun x => ⟨(HL (1, x)).1, HL1 x, (HL (1, x)).2⟩, (continuous_subtype_val.comp (HL.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
    exact retract_equiv j (fun g z => rfl) r' HL HL0 (fun y => rfl) (fun z => Subtype.ext (show ((HL (1, j z)).1 : B → ℂ) = z.1 from congrArg (fun x : hP.Lev => (x.1 : B → ℂ)) (HL2 (j z) z.2.1)))
      (fun g x => Subtype.ext (show ((HL (1, g • x)).1 : B → ℂ) = (g • HL (1, x)).1 from congrArg (fun x : hP.Lev => (x.1 : B → ℂ)) (HLg g 1 x))) HLg
end MilnorFibres.IterateComplex
end
#print axioms MilnorFibres.IterateComplex.iterate_complex
