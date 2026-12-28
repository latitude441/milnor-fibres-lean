/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.RealLevelSets
import MilnorFibres.ShortProofs.FlatMap
import Library.MilnorSteps.EvenRetraction

/-!
# Theorem 1.2: the complex as a deformation retract of a Milnor fibre at the even levels

From the paper on parking complexes and Milnor fibres of reflection groups. Let `W` be a finite irreducible real reflection group with a two-colouring of its diagram, let `m ≥ 2` be even and `D = mh + 2`. There is a `W`-equivariant polynomial map `q` of `V_ℂ`, homogeneous of degree `D/2`, real on `V` and zero only at `0`, with these
properties. (1) `P = ⟨q, q⟩` is a good form of degree `D`. (2) `Z = {q(x) ∈ V, P(x) = 1}` is a strong deformation retract of `{P = 1}` by a homotopy that commutes with `W × Dih`. (3) `Z` is `W × Dih`-homeomorphic to `|CPF^(m)(W)|`, where `exp(2πi/D)` acts as `R` and complex conjugation as `S_1`. So the complex and `{P = 1}` are
`W × Dih`-homotopy equivalent.

HAND PROOF.
1. The library has a flat map `q`: a `W`-equivariant polynomial map, homogeneous of degree `mh/2 + 1`, real on `V`, whose components in the basis of the simple roots span the flat functions near each regular point, whose differential is invertible exactly at the regular points, and for which the numbers `⟨α_j, q⟩` have the signs of
the colouring on the fundamental chamber. Growth gives `q(x) = 0` only for `x = 0`. The rest of the proof is for each such map (`properties_of`).
2. Let `K` be the period cone of Theorem 3.5. For `x ≠ 0` one has `x ∈ K` if and only if `q(x)` is real: the gluing of the coordinates of `q` over the fan gives a period map with this property, and two period maps with real flat coordinates have the same cone, because the regular points are dense in both and the cones are closed.
3. `P` is a good form. It is invariant and homogeneous of degree `D`. Let `dP = 0` at `x` and `u = q(x)`. A reflection that fixes `x` fixes `u`, and so it fixes the conjugate `u'` of `u`. The image under `dq_x` of the space of the vectors with all these symmetries is the space itself, so there is `y` with `dq_x(y) = u'`. Then
`0 = dP_x(y) = 2⟨u, u'⟩ = 2|u|²`, so `q(x) = 0` and `x = 0`. On `K` the vector `q(x)` is real and not `0`, so `P(x) > 0`.
4. The homotopy. Write `q(x) = a + ib` with `a`, `b` in `V` and `σ_t(a + ib) = a + i(1-t)b`. The map `q` is proper and is a finite covering over the regular points, so the path `σ_t(q(x))` has exactly one lift that begins at `x`; as `q` is finite, the lift extends continuously to all `(t, x)`. For `P(x) = 1` the number `P` of the lift is
`|a|² - (1-t)²|b|² ≥ 1`, and a positive factor brings the lift back to `P = 1`. The homotopy is constant for `b = 0`, and its end has `b = 0`. By the uniqueness of lifts it commutes with `W`, with the `D`-th roots of unity and with the conjugation.
5. The realization of the complex maps to `K ∩ {P = 1}`: the point `Σ t_v v` goes to the point of `P = 1` on the ray of the image of `Σ t_v ρ_1(v)` under the period map. This is a continuous bijection of a compact space onto a Hausdorff space. It commutes with the group, as the period map does and as `ρ_1(R^{±1} v) = e^{∓2πi/D}ρ_1(v)` and
`ρ_1(S_1 v)` is the conjugate of `ρ_1(v)`. For the other sign one composes with the conjugation.
6. (2) and (3) together give the equivariant homotopy equivalence.

FIDELITY. `W` is given as a finite irreducible Coxeter group with its simple generators, `V_ℂ = B → ℂ` in the coordinates of the simple roots, and `h = χ.order` is the order of the product of the two colour classes. `Dih` of the paper is the group of order `2D` that `e^{2πi/D}` and the conjugation generate; it is `DihedralGroup D`, where
`r 1` acts as `e^{2πi/D}` and `sr 0` as the conjugation (`PLDIH.IsCj`). On the complex (`PLDIH.IsDih`) `r 1` acts as the library rotation (`s = true`) or as its inverse (`s = false`), and `sr 0` as `S_1`, the automorphism with `conj ρ_1(v) = ρ_1(S_1 v)`. The library rotation is the inverse of the `R` of the paper, so `s = false` is the
clause of the paper, and the statement has both signs. The bilinear form `⟨ , ⟩` is that for which the roots have length 1; in the paper they have length `√2`, so the two forms `P` differ by the factor 2, and this changes no property. "For each action" is used where the paper says "the action", as an action with `IsDih` or `IsCj` is unique.
`HXP3T95HT.R (MILROT.Kx χ m)` is the geometric realization; `N3REC.GEquiv` is equivariant homotopy equivalence. There is no hypothesis and no cited theorem. No other difference from the paper.

READER VERDICTS

* `even_levels`: SAME as the printed statement 1.2: All printed properties of q, P and Z, with both group actions; roots have length 1, so q and P differ from the print by a positive scale only. The conjugation on the complex is given by a formula and not named S_1; a numeric check agrees with S_1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

NOTE ON THE MAP `S_1`. Section 2.2 of the paper prints `S_1[(t,i);y] = [(-t,i);y]`. The Lean conjugation on the complex is `R^(D-m) S` with the reflection automorphism `S` of the library. `FUSSPL.unitProof_FUSSPL` (`Library/MilnorTools/ColOmOther.lean`) has places `V x y` for the vertices `[x;y]`, with the printed vectors `ρ_1` and `ρ_2`, and one of its clauses is `R^(D-m) S (V (t,i) y) = V (-t,i) y`. This is the printed map.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.EvenLevels
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT MILROT PLDIH
open MvPolynomial (eval)
open Topology Function
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-- `q(z)` is in `V` -/
abbrev RealAt (q : B → MvPolynomial B ℂ) (z : B → ℂ) : Prop := ∀ i, (eval z (q i)).im = 0
/-- the properties of Theorem 1.2 for one polynomial map `q` -/
def Properties (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (q : B → MvPolynomial B ℂ) : Prop :=
      -- homogeneous of degree `D/2`, equivariant, real on `V`, zero only at `0`
      (∀ i, (q i).IsHomogeneous ((m * χ.order + 2) / 2)) ∧
      (∀ (w : W) (z : B → ℂ), (fun i => eval (LINEZ.gC cs w z) (q i)) = LINEZ.gC cs w fun i => eval z (q i)) ∧
      (∀ (v : B → ℝ) i, (eval (fun j => (v j : ℂ)) (q i)).im = 0) ∧
      (∀ z : B → ℂ, (∀ i, eval z (q i) = 0) ↔ z = 0) ∧
      -- (1) the form `P = ⟨q, q⟩` is good
      ∃ hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q),
        -- `W × D_{2D}` acts on `V_ℂ` (`IsCj`) and by restriction on `P = 1`
        ∃ AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ), IsCj cs (m * χ.order + 2) AC ∧
        ∃ AY : MulAction (DG cs (m * χ.order + 2)) hP.Lev, (∀ g (x : hP.Lev), (AY.smul g x).1 = AC.smul g x.1) ∧
          -- (2) `Z = {q real, P = 1}` is stable, and it is a strong deformation retract through `W × D_{2D}`-maps
          (∀ g (x : hP.Lev), RealAt q x.1 → RealAt q (AY.smul g x).1) ∧
          (∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = x) ∧ (∀ x, RealAt q (H (1, x)).1) ∧
            (∀ t (x : hP.Lev), RealAt q x.1 → H (t, x) = x) ∧ ∀ g t x, H (t, AY.smul g x) = AY.smul g (H (t, x))) ∧
          -- (3) for both signs the action on the complex exists; `Z` is `W × D_{2D}`-homeomorphic to the complex, and `P = 1` is `W × D_{2D}`-homotopy equivalent to it
          (∀ s : Bool, ∃ a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m), IsDih χ m s a) ∧
          ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : IsDih χ m s a),
            letI := a; haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
            (∃ e : HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ {x : hP.Lev // RealAt q x.1}, ∀ (g : DG cs (m * χ.order + 2)) t, (e (g • t)).1 = AY.smul g (e t).1) ∧
            (letI := AY; N3REC.GEquiv (DG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) hP.Lev)

/-- each equivariant flat map has the properties of Theorem 1.2 -/
theorem properties_of (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (he : Even m) (hm2 : 2 ≤ m) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ m fun z i => eval z (q i)) : Properties cs χ m q := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain ⟨st, hst, R, Ψ, -, hPR, -⟩ := Z3Per.thm_period (m := m) hM χ hm2
  have hq : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1) := by
    obtain ⟨q', h1, h2⟩ := EVMIL.q_ex hQ
    intro i
    rw [show q i = q' i from NCL.pext fun z => congrFun (congrFun h2 z) i]; exact h1 i
  have hK := fun z => Z3EvPer.kc_iff χ hM hm2 hst he hPR hQ z
  have hH := hPR.hol
  obtain ⟨hP, -⟩ := Z3EvPer.even_period χ hM hm2 hst he hPR hQ
  generalize Ψ.symm = Φ' at hPR hK hH
  obtain ⟨⟨H, ⟨h0, h1⟩, -⟩, h2⟩ := Z2EVEN.retraction hM χ hm2 he hQ hP
  obtain ⟨a1, a2, a3, a4⟩ := h2 H h0 h1
  have hd : m / 2 * χ.order + 1 = (m * χ.order + 2) / 2 := by
    obtain ⟨k, rfl⟩ := he
    rw [show (k + k) / 2 = k by omega, show (k + k) * χ.order = 2 * (k * χ.order) by ring]; omega
  have cjL : ∀ x : hP.Lev, cjv x.1 ∈ hP.Lev := fun x => by
    show eval (cjv x.1) (EVMIL.sqQ M q) = 1
    rw [PLZ1M.cj_sq χ hQ, show eval x.1 (EVMIL.sqQ M q) = 1 from x.2, map_one]
  let AY : MulAction (DG cs (m * χ.order + 2)) hP.Lev := dA hD inferInstance (fun x => ⟨cjv x.1, cjL x⟩) (fun x => Subtype.ext (cjv_cjv _)) fun g x => Subtype.ext (cj_g hD g x.1)
  have hAY : ∀ g (x : hP.Lev), (AY.smul g x).1 = (aC cs hD).smul g x.1 := fun g x => by
    obtain ⟨w, d⟩ := g; cases d <;> rfl
  -- the locus `Z`
  have hZ : ∀ z : B → ℂ, (z ∈ SETCMP.KC cs χ st m Φ' ∧ (eval z (EVMIL.sqQ M q)).re = 1) ↔ (eval z (EVMIL.sqQ M q) = 1 ∧ ∀ i, (eval z (q i)).im = 0) := fun z => by
    constructor
    · rintro ⟨k1, k2⟩
      have k3 := (hK z).1 k1
      exact ⟨Complex.ext k2 (EVMIL.sq_pos hQ k3.1 k3.2).1, k3.2⟩
    · rintro ⟨k1, k2⟩
      refine ⟨(hK z).2 ⟨fun h => ?_, k2⟩, by rw [k1]; rfl⟩
      have h3 := SETCMP.eval_smul hP.hom (0 : ℂ) z
      rw [zero_smul, ← h, k1, zero_pow hD, zero_mul] at h3
      exact one_ne_zero h3
  have hst' : ∀ g (x : hP.Lev), (∀ i, (eval x.1 (q i)).im = 0) → ∀ i, (eval (AY.smul g x).1 (q i)).im = 0 := fun g x hx => by
    have k1 := KC_dih hM χ hm2 hst hH g ((hZ x.1).2 ⟨x.2, hx⟩).1
    rw [hAY]; exact ((hK _).1 k1).2
  have Hg : ∀ g t x, H (t, AY.smul g x) = AY.smul g (H (t, x)) := fun g t x => by
    have k : ∀ y : hP.Lev, H (t, ⟨cjv y.1, cjL y⟩) = ⟨cjv (H (t, y)).1, cjL _⟩ := fun y => by
      obtain ⟨h, k⟩ := a4 y; exact Subtype.ext (k t)
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => exact a3 (ge cs hD w i) t x
    | sr i => exact (k (ge cs hD w i • x)).trans (Subtype.ext (congrArg (fun y : hP.Lev => cjv y.1) (a3 (ge cs hD w i) t x)))
  refine ⟨fun i => hd ▸ hq i, fun w z => ?_, fun v i => Z2EVEN.q_real hQ v i, fun z => ⟨fun h => GLU.Q_zero hQ (funext h), ?_⟩, hP, aC cs hD, aC_ok hD, AY, hAY, hst', ⟨H, h0, a1, a2, Hg⟩, fun s => ⟨_, aX_ok hM χ hm2 s⟩, fun s a h => ?_⟩
  · have := hQ.equi w z
    rwa [EVMIL.wC_gC, EVMIL.wC_gC] at this
  · rintro rfl i
    have := congrFun (hQ.hom 0 0) i
    rwa [zero_smul, zero_pow GLU.deg_ne, zero_smul] at this
  obtain rfl := aX_uq hM χ hm2 h
  letI := aX hM χ hm2 s
  haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
  have Ph : ∀ g z, eval ((aC cs hD).smul g z) (EVMIL.sqQ M q) = eval z (EVMIL.sqQ M q) ∨ eval ((aC cs hD).smul g z) (EVMIL.sqQ M q) = (starRingEnd ℂ) (eval z (EVMIL.sqQ M q)) := fun g z => by
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => exact Or.inl (hP.inv' (ge cs hD w i) z)
    | sr i => exact Or.inr ((PLZ1M.cj_sq χ hQ _).trans (congrArg _ (hP.inv' (ge cs hD w i) z)))
  obtain ⟨e0, he0⟩ := secD hM χ hm2 hst hH (N := fun z => (eval z (EVMIL.sqQ M q)).re) (Complex.continuous_re.comp (MvPolynomial.continuous_eval _))
    (fun r _ z => by
      rw [show r • z = (r : ℂ) • z from (algebraMap_smul ℂ r z).symm, SETCMP.eval_smul hP.hom, ← Complex.ofReal_pow, Complex.re_ofReal_mul])
    (fun z hz => (EVMIL.sq_pos hQ ((hK z).1 hz).1 ((hK z).1 hz).2).2) (fun g z => by
      rcases Ph g z with k | k <;> simp only [k, Complex.conj_re]) s
  let κ : {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ (eval z (EVMIL.sqQ M q)).re = 1} ≃ₜ {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0} :=
    { toFun := fun z => ⟨⟨z.1, ((hZ z.1).1 z.2).1⟩, ((hZ z.1).1 z.2).2⟩
      invFun := fun x => ⟨x.1.1, (hZ x.1.1).2 ⟨x.1.2, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let e := e0.trans κ
  have hee : ∀ (g : DG cs (m * χ.order + 2)) t, (e (g • t)).1 = AY.smul g (e t).1 := fun g t => Subtype.ext ((he0 g t).trans (hAY g (e t).1).symm)
  refine ⟨⟨e, hee⟩, ?_⟩
  · letI := AY
    have es : ∀ (g : DG cs (m * χ.order + 2)) (y y' : {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0}), y'.1 = AY.smul g y.1 → e.symm y' = g • e.symm y := fun g y y' h => e.injective (by
      rw [e.apply_symm_apply]; exact Subtype.ext (h.trans (by rw [hee, e.apply_symm_apply])))
    let H1 : C(hP.Lev, {x : hP.Lev // ∀ i, (eval x.1 (q i)).im = 0}) := ⟨fun x => ⟨H (1, x), a1 x⟩, (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    let f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev) := ⟨fun t => (e t).1, continuous_subtype_val.comp e.continuous⟩
    let f' : C(hP.Lev, HXP3T95HT.R (MILROT.Kx χ m)) := ⟨fun x => e.symm (H1 x), e.symm.continuous.comp H1.continuous⟩
    refine ⟨f, f', fun g t => hee g t, fun g x => es g _ _ (Hg g 1 x), ?_, ?_⟩
    · have k : f'.comp f = ContinuousMap.id _ := ContinuousMap.ext fun t => by
        change e.symm (H1 (e t).1) = t
        rw [show H1 (e t).1 = e t from Subtype.ext (a2 1 _ (e t).2), e.symm_apply_apply]
      rw [k]; exact GHo.refl _ fun _ _ => rfl
    · refine GHo.symm ⟨⟨H, fun x => h0 x, fun x => ?_⟩, fun g t x => Hg g t x⟩
      change H (1, x) = (e (e.symm (H1 x))).1
      rw [e.apply_symm_apply]; rfl

/-- **Theorem 1.2.** Hand proof and fidelity: the head of the file. -/
theorem even_levels (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (he : Even m) (hm : 2 ≤ m) : ∃ q : B → MvPolynomial B ℂ, Properties cs χ m q := by
  obtain ⟨st, hst, R, Ψ, -, hPR, -⟩ := Z3Per.thm_period (m := m) hM χ hm
  obtain ⟨q, hQ, -⟩ := Z3EvPer.propq_period χ hM hm hst he hPR
  exact ⟨q, properties_of hM χ he hm hQ⟩
end MilnorFibres.EvenLevels
end
#print axioms MilnorFibres.EvenLevels.even_levels
