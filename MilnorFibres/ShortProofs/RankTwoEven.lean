/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.EvenLevelsTheorem
import MilnorFibres.ShortProofs.RankTwoFlat
import MilnorFibres.ShortProofs.RankTwoGraph

/-!
# Example 1.3, last part: the printed map has the properties of Theorem 1.2, and the retraction in the quotient

From the paper on parking complexes and Milnor fibres of reflection groups. The claims for `W = S_3` and `m = 2`:

(a) The map `q = (z_1⁴ + 2z_1 z_2³, z_2⁴ + 2z_1³ z_2)` has the properties of Theorem 1.2, and `P = ⟨q, q⟩` is a positive multiple of the product of its two components.
(b) By Theorem 1.2 the graph (the complex) is a deformation retract of the surface `{P = 1}`.
(c) The quotient of the complex by `μ_8` is the set `|t⁴ + 2t| = |2t³ + 1|` in the sphere.
(d) The punctured sphere retracts by deformation onto the graph, and this deformation lifts to the surface.

HAND PROOF. (a) The proof of Theorem 1.2 gives its properties for each flat map (`EvenLevels.properties_of`). A flat map `Q` of the level 2 exists, and in the coordinates `(z_1, z_2)` it is `r q` with a real number `r ≠ 0` (`RankTwoFlat.flat_eq`). So `|r|⁻¹ Q = ±q` is a flat map. The properties of Theorem 1.2 do not change if `q` is replaced by
`-q`, because `⟨q, q⟩` and the condition `q(x) ∈ V` do not change. The simple roots of length 1 have the coordinates `(i, -i)` and `(iω, -iω²)`, so the bilinear form is `(z_1 w_2 + z_2 w_1)/2`, and `⟨q, q⟩` is the product of the two components.
(b) This is Theorem 1.2, (2) and (3), for this map: `Z` is a strong deformation retract of `{P = 1}`, and the complex is homeomorphic to `Z`.
(c) The homeomorphism of the complex with `Z` commutes with `μ_8`. The ratio `t = z_1/z_2` is a map of `{P = 1}` onto the sphere without the 8 zeros of `P`; it takes the same value at two points if and only if they are in one orbit of `μ_8`, and it carries `Z` onto the graph. So one has a continuous map of the complex onto the graph whose fibres are the orbits.
It is a quotient map, because the complex is compact and the graph is a Hausdorff space.
(d) The homotopy `H` of Theorem 1.2 commutes with `μ_8`. The map `t` is an open quotient map, so its product with the interval is a quotient map, and `H` goes down to a homotopy `K` of the punctured sphere with `t(H(s, z)) = K(s, t(z))`. `K` begins with the identity, is constant on the graph and ends in it.

FIDELITY. The statement is for each Coxeter system of type `A_2` (generators `a`, `b`, `m_ab = 3`) and each two-colouring. `E` are the coordinates `(z_1, z_2)` on `V_ℂ = B → ℂ`; the two simple reflections have the printed form with `ξ = 1` and with a third root of unity `ξ`, and they generate `W`. `p` is the polynomial map in the coordinates of the simple
roots that is the printed `q` in the coordinates `(z_1, z_2)`. `Properties` is the complete list of Theorem 1.2, with the group `W × Dih` and both signs of the rotation. The positive multiple is 1 for roots of length 1; for roots of length `√2`, as in the paper, it is 2. `Fib 1` is `{P = 1}` in the coordinates `(z_1, z_2)`, `Zerᶜ` is the sphere without the 8 zeros,
`tm` is the ratio `t`, and `OnGraph` is the condition `|t⁴ + 2t| = |2t³ + 1|`; the numbers and the shape of the graph are in the other files on this example. In (c) the quotient is stated as a quotient map whose fibres are the orbits of the cyclic group of order 8. `DihedralGroup.r i` acts on the complex as the power `i` of the rotation. No other difference from the paper.

READER VERDICTS

* `even_picture`: SAME as its part of the printed statement 1.3: coordinates with the printed reflections, q with the properties of 1.2, the retraction of the punctured sphere lifted to the fibre, and the quotient of the complex by the rotation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankTwoEven
open F1 F16 CLFOLDOPP
open RankTwoFlat RankTwoQuotient
open EvenLevels (Properties RealAt)
open PLDIH (DG IsCj IsDih)
open MvPolynomial (eval)
open Topology Function

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {a b : B}

/-- the form `⟨q, q⟩` in the coordinates `(z_1, z_2)` is the product of the two components -/
theorem sq_T (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (h3 : M a b = 3) (p : B → MvPolynomial B ℂ) (z : B → ℂ) :
    eval z (EVMIL.sqQ M p) = (T hB hab fun i => eval z (p i)).1 * (T hB hab fun i => eval z (p i)).2 := by
  have h4 : F16.CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot a) = -(1 / 2) := form_ab ((M.symmetric b a).trans h3)
  simp only [EVMIL.sqQ, sum_ab hB hab, form_self, form_ab h3, h4, map_add, map_mul, MvPolynomial.eval_C, T_eq]
  push_cast
  linear_combination (eval z (p a) ^ 2 + eval z (p a) * eval z (p b) * (om + om ^ 2) + eval z (p b) ^ 2 * om ^ 3) * Complex.I_sq + (-(eval z (p a) * eval z (p b))) * om_sum - eval z (p b) ^ 2 * om_cube

/-- the properties of Theorem 1.2 do not change if `q` is replaced by `-q` -/
theorem prop_neg {χ : Bicolouring cs} {m : ℕ} {p : B → MvPolynomial B ℂ} (h : Properties cs χ m fun i => -p i) : Properties cs χ m p := by
  have e1 : EVMIL.sqQ M (fun i => -p i) = EVMIL.sqQ M p := by simp only [EVMIL.sqQ, mul_neg, neg_mul, neg_neg]
  have e2 : RealAt (fun i => -p i) = RealAt p := by
    funext z; simp only [RealAt, map_neg, Complex.neg_im, neg_eq_zero]
  unfold Properties at h ⊢
  rw [e1, e2] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun i => by simpa using (h1 i).neg, fun w z => ?_, fun v i => by simpa using h3 v i, fun z => by simpa using h4 z, h5⟩
  have h6 := h2 w z
  have e : ∀ z : B → ℂ, (fun i => eval z (-p i)) = -fun i => eval z (p i) := fun z => by funext i; simp
  rw [e, e, map_neg] at h6
  exact neg_injective h6

/-- a homotopy that respects the fibres of an open quotient map goes down to the quotient -/
theorem descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsOpenQuotientMap f) (H : C(unitInterval × X, X))
    (h : ∀ t x x', f x = f x' → f (H (t, x)) = f (H (t, x'))) : ∃ K : C(unitInterval × Y, Y), ∀ t x, K (t, f x) = f (H (t, x)) := by
  have h1 : IsOpenQuotientMap (Prod.map id f : unitInterval × X → unitInterval × Y) := IsOpenQuotientMap.id.prodMap hf
  let g : C(unitInterval × X, Y) := ⟨fun p => f (H p), hf.continuous.comp H.continuous⟩
  let F : C(unitInterval × X, unitInterval × Y) := ⟨_, h1.continuous⟩
  have h2 : Function.FactorsThrough g F := fun p p' e => by
    obtain ⟨t, x⟩ := p; obtain ⟨t', x'⟩ := p'
    have e1 : t = t' := congrArg Prod.fst e
    subst e1
    exact h t x x' (congrArg Prod.snd e)
  refine ⟨IsQuotientMap.lift (f := F) h1.isQuotientMap g h2, fun t x => ?_⟩
  exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := F) h1.isQuotientMap g h2) (t, x)

/-- the graph `|t⁴ + 2t| = |2t³ + 1|` in the sphere without the zeros of `P` -/
def OnGraph (s : ↥(Zerᶜ)) : Prop := ∃ t ∈ RankTwoGraph.Gam, s.1 = (t : OnePoint ℂ)

theorem real_graph (z : Fib 1) : q z.1 ∈ V ↔ OnGraph (tm one_pos z) := by
  obtain ⟨h1, h2⟩ := mem_Z one_pos z
  rw [h1, h2]
  constructor
  · intro h; exact ⟨_, h, tm_val one_pos z⟩
  · rintro ⟨t, ht, h⟩
    rw [tm_val, OnePoint.coe_eq_coe] at h
    rw [h]; exact ht

theorem tm_iff (z z' : Fib 1) : tm one_pos z = tm one_pos z' ↔ ∃ w : ℂ, w ^ 8 = 1 ∧ z'.1 = w • z.1 := by
  have h := congrArg (fun s : Setoid (Fib 1) => s.r z z') (tm_rel one_pos)
  exact (iff_of_eq h).symm

theorem tm_surj : Function.Surjective (tm one_pos) := (tm_open one_pos).surjective

/-- a power of the scalar `exp(2πi/D)` -/
theorem cj_pow {D : ℕ} [NeZero D] {A : MulAction (DG cs D) (B → ℂ)} (hA : IsCj cs D A) (k : ℕ) (z : B → ℂ) :
    A.smul ((1 : W), DihedralGroup.r (k : ZMod D)) z = Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ k • z := by
  induction k with
  | zero => rw [Nat.cast_zero, pow_zero, one_smul]; exact A.one_smul z
  | succ k ih =>
    have e : ((1 : W), DihedralGroup.r ((k + 1 : ℕ) : ZMod D)) = ((1 : W), (DihedralGroup.r 1 : DihedralGroup D)) * ((1 : W), DihedralGroup.r (k : ZMod D)) := by
      rw [Prod.mk_mul_mk, one_mul, DihedralGroup.r_mul_r]; push_cast; rw [add_comm]
    rw [e]
    refine (A.mul_smul _ _ z).trans ?_
    refine (congrArg (A.smul ((1 : W), DihedralGroup.r 1)) ih).trans ?_
    refine (hA.R _).trans ?_
    rw [smul_smul, pow_succ']

/-- **Example 1.3**, the link with Theorem 1.2. Hand proof and fidelity: the head of the file. -/
theorem even_picture (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) :
    ∃ (E : (B → ℂ) ≃L[ℂ] V2) (p : B → MvPolynomial B ℂ) (ξ : ℂ),
      -- the coordinates `(z_1, z_2)`: `V` is `z_2 = conj z_1`, and the two simple reflections are `(z_1, z_2) ↦ (ξ z_2, ξ⁻¹ z_1)` with `ξ³ = 1`
      (∀ z, (∀ i, (z i).im = 0) ↔ E z ∈ V) ∧ (∀ z, E (LINEZ.gC cs (cs.simple a) z) = refl 1 (E z)) ∧ (ξ ^ 3 = 1 ∧ ∀ z, E (LINEZ.gC cs (cs.simple b) z) = refl ξ (E z)) ∧
      -- the polynomial map `p` is the printed map `q` in the coordinates, and `⟨p, p⟩` is the product of the two components
      (∀ z, E (fun i => eval z (p i)) = q (E z)) ∧ (∀ z, eval z (EVMIL.sqQ M p) = P 1 (E z)) ∧
      -- it has the properties of Theorem 1.2
      Properties cs χ 2 p ∧
      -- the retraction of the surface onto `Z` is the lift of a retraction of the sphere without the 8 zeros onto the graph
      (∃ (H : C(unitInterval × Fib 1, Fib 1)) (K : C(unitInterval × ↥(Zerᶜ), ↥(Zerᶜ))),
        ((∀ z, H (0, z) = z) ∧ (∀ z, q (H (1, z)).1 ∈ V) ∧ ∀ t z, q z.1 ∈ V → H (t, z) = z) ∧
        ((∀ s, K (0, s) = s) ∧ (∀ s, OnGraph (K (1, s))) ∧ ∀ t s, OnGraph s → K (t, s) = s) ∧
        ∀ t z, tm one_pos (H (t, z)) = K (t, tm one_pos z)) ∧
      -- the quotient of the complex by the group of order 8 is the graph
      ∀ (s : Bool) (α : MulAction (DG cs (2 * χ.order + 2)) (MILROT.VT χ 2)) (h : IsDih χ 2 s α),
        letI := α; haveI : N3REC.GInv (DG cs (2 * χ.order + 2)) (MILROT.Kx χ 2) := ⟨h.inv⟩
        ∃ f : C(HXP3T95HT.R (MILROT.Kx χ 2), {s : ↥(Zerᶜ) // OnGraph s}), IsQuotientMap f ∧
          ∀ x y, f x = f y ↔ ∃ i : ZMod (2 * χ.order + 2), y = ((1, DihedralGroup.r i) : DG cs (2 * χ.order + 2)) • x := by
  have hab : a ≠ b := by rintro rfl; rw [M.diagonal] at h3; omega
  have ho := RankTwoForm.a2_order cs χ hB h3
  have hM := RankTwoForm.a2_irr hB h3
  have hD8 : 2 * χ.order + 2 = 8 := by omega
  haveI : NeZero (2 * χ.order + 2) := ⟨by omega⟩
  -- the flat map
  obtain ⟨p, hp, hpr⟩ : ∃ p : B → MvPolynomial B ℂ, (∀ z, T hB hab (fun i => eval z (p i)) = q (T hB hab z)) ∧ Properties cs χ 2 p := by
    obtain ⟨st, hst, R, Ψ, -, hPR, -⟩ := Z3Per.thm_period (m := 2) hM χ le_rfl
    obtain ⟨p0, hQ, -⟩ := Z3EvPer.propq_period χ hM le_rfl hst even_two hPR
    obtain ⟨r, r0, hr⟩ := flat_eq hB hab h3 ho hQ
    have hs := scale hQ (inv_pos.2 (abs_pos.2 r0))
    have e : (fun z => ((|r|⁻¹ : ℝ) : ℂ) • fun i => eval z (p0 i)) = fun z i => eval z (MvPolynomial.C ((|r|⁻¹ : ℝ) : ℂ) * p0 i) := by
      funext z i; simp
    have h1 := EvenLevels.properties_of (q := fun i => MvPolynomial.C ((|r|⁻¹ : ℝ) : ℂ) * p0 i) hM χ even_two le_rfl (by rw [← e]; exact hs)
    refine ⟨fun i => MvPolynomial.C ((r⁻¹ : ℝ) : ℂ) * p0 i, fun z => ?_, ?_⟩
    · have e2 : (fun i => eval z (MvPolynomial.C ((r⁻¹ : ℝ) : ℂ) * p0 i)) = ((r⁻¹ : ℝ) : ℂ) • fun i => eval z (p0 i) := by funext i; simp
      rw [e2, map_smul, hr, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ r0, Complex.ofReal_one, one_smul]
    · rcases lt_or_gt_of_ne r0 with h | h
      · refine prop_neg ?_
        have e3 : (fun i => -(MvPolynomial.C ((r⁻¹ : ℝ) : ℂ) * p0 i)) = fun i => MvPolynomial.C ((|r|⁻¹ : ℝ) : ℂ) * p0 i := by
          funext i
          rw [abs_of_neg h, inv_neg, Complex.ofReal_neg, MvPolynomial.C_neg, neg_mul]
        rw [e3]; exact h1
      · rw [abs_of_pos h] at h1; exact h1
  have hP : ∀ z, eval z (EVMIL.sqQ M p) = P 1 (T hB hab z) := fun z => by
    rw [sq_T hB hab h3, hp]; simp [P]
  have hR : ∀ z, RealAt p z ↔ q (T hB hab z) ∈ V := fun z => by rw [← hp]; exact T_real hB hab _
  refine ⟨T hB hab, p, om ^ 2, T_real hB hab, T_sa hB hab cs h3, ⟨by linear_combination (om ^ 3 + 1) * om_cube, T_sb hB hab cs h3⟩, hp, hP, hpr, ?_, ?_⟩
  · obtain ⟨-, -, -, -, hG, AC, hAC, AY, hAY, -, ⟨H, H0, H1, H2, Hg⟩, -⟩ := hpr
    let Θ : hG.Lev ≃ₜ Fib 1 :=
      { toFun := fun x => ⟨T hB hab x.1, (hP x.1).symm.trans x.2⟩
        invFun := fun y => ⟨(T hB hab).symm y.1, (hP _).trans (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x => Subtype.ext ((T hB hab).symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext ((T hB hab).apply_symm_apply y.1)
        continuous_toFun := ((T hB hab).continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := ((T hB hab).symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hΘ : ∀ x, RealAt p x.1 ↔ q (Θ x).1 ∈ V := fun x => hR x.1
    let H' : C(unitInterval × Fib 1, Fib 1) := ⟨fun y => Θ (H (y.1, Θ.symm y.2)), Θ.continuous.comp (H.continuous.comp (continuous_fst.prodMk (Θ.symm.continuous.comp continuous_snd)))⟩
    have k0 : ∀ z, H' (0, z) = z := fun z => by show Θ (H (0, Θ.symm z)) = z; rw [H0, Θ.apply_symm_apply]
    have k1 : ∀ z, q (H' (1, z)).1 ∈ V := fun z => (hΘ _).1 (H1 _)
    have k2 : ∀ t z, q z.1 ∈ V → H' (t, z) = z := fun t z h => by
      show Θ (H (t, Θ.symm z)) = z
      rw [H2 t _ ((hΘ _).2 (by rw [Θ.apply_symm_apply]; exact h)), Θ.apply_symm_apply]
    have k3 : ∀ t z z', tm one_pos z = tm one_pos z' → tm one_pos (H' (t, z)) = tm one_pos (H' (t, z')) := fun t z z' h => by
      obtain ⟨w, hw, e⟩ := (tm_iff z z').1 h
      have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * χ.order + 2 : ℕ) : ℂ))) (2 * χ.order + 2) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
      obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one (ξ := w) (by rw [hD8]; exact hw)
      have e1 : Θ.symm z' = AY.smul ((1 : W), DihedralGroup.r (k : ZMod (2 * χ.order + 2))) (Θ.symm z) := Subtype.ext (by
        rw [hAY, cj_pow hAC, hk]
        show (T hB hab).symm z'.1 = w • (T hB hab).symm z.1
        rw [e, map_smul])
      refine (tm_iff _ _).2 ⟨w, hw, ?_⟩
      show T hB hab (H (t, Θ.symm z')).1 = w • T hB hab (H (t, Θ.symm z)).1
      rw [e1, Hg, hAY, cj_pow hAC, hk, map_smul]
    obtain ⟨K, hK⟩ := descend (tm_open one_pos) H' k3
    refine ⟨H', K, ⟨k0, k1, k2⟩, ⟨fun s => ?_, fun s => ?_, fun t s h => ?_⟩, fun t z => (hK t z).symm⟩
    · obtain ⟨z, rfl⟩ := tm_surj s; rw [hK, k0]
    · obtain ⟨z, rfl⟩ := tm_surj s; rw [hK]; exact (real_graph _).1 (k1 z)
    · obtain ⟨z, rfl⟩ := tm_surj s; rw [hK, k2 t z ((real_graph z).2 h)]
  · intro s α h
    obtain ⟨-, -, -, -, hG, AC, hAC, AY, hAY, -, -, -, h5⟩ := hpr
    obtain ⟨⟨e, he⟩, -⟩ := h5 s α h
    letI := α; haveI : N3REC.GInv (DG cs (2 * χ.order + 2)) (MILROT.Kx χ 2) := ⟨h.inv⟩
    let g : HXP3T95HT.R (MILROT.Kx χ 2) → Fib 1 := fun x => ⟨T hB hab (e x).1.1, (hP _).symm.trans (e x).1.2⟩
    have gc : Continuous g := ((T hB hab).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp e.continuous))).subtype_mk _
    have gr : ∀ x, OnGraph (tm one_pos (g x)) := fun x => (real_graph _).1 ((hR _).1 (e x).2)
    let f : C(HXP3T95HT.R (MILROT.Kx χ 2), {s : ↥(Zerᶜ) // OnGraph s}) := ⟨fun x => ⟨tm one_pos (g x), gr x⟩, ((tm_cont one_pos).comp gc).subtype_mk _⟩
    have fs : Function.Surjective f := fun y => by
      obtain ⟨z, hz⟩ := tm_surj y.1
      have h1 : q z.1 ∈ V := (real_graph z).2 (by rw [hz]; exact y.2)
      have h2 : RealAt p ((T hB hab).symm z.1) := (hR _).2 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact h1)
      refine ⟨e.symm ⟨⟨(T hB hab).symm z.1, (hP _).trans (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact z.2)⟩, h2⟩, Subtype.ext ?_⟩
      show tm one_pos (g _) = y.1
      rw [← hz]; congr 1
      refine Subtype.ext ?_
      show T hB hab (e (e.symm _)).1.1 = z.1
      rw [e.apply_symm_apply]; exact ContinuousLinearEquiv.apply_symm_apply _ _
    haveI : CompactSpace (HXP3T95HT.R (MILROT.Kx χ 2)) := MILROT.co_compact (L := MILROT.Kx χ 2)
    refine ⟨f, f.continuous.isClosedMap.isQuotientMap f.continuous fs, fun x y => ?_⟩
    have h6 : f x = f y ↔ tm one_pos (g x) = tm one_pos (g y) := Subtype.ext_iff
    rw [h6, tm_iff]
    have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * χ.order + 2 : ℕ) : ℂ))) (2 * χ.order + 2) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
    constructor
    · rintro ⟨w, hw, h7⟩
      obtain ⟨k, -, hk⟩ := hprim.eq_pow_of_pow_eq_one (ξ := w) (by rw [hD8]; exact hw)
      refine ⟨(k : ZMod (2 * χ.order + 2)), e.injective (Subtype.ext (Subtype.ext ?_))⟩
      rw [he, hAY, cj_pow hAC, hk]
      apply (T hB hab).injective
      rw [map_smul]; exact h7
    · rintro ⟨i, rfl⟩
      refine ⟨Complex.exp (2 * Real.pi * Complex.I / ((2 * χ.order + 2 : ℕ) : ℂ)) ^ i.val, ?_, ?_⟩
      · rw [← pow_mul, show i.val * 8 = (2 * χ.order + 2) * i.val from (mul_comm _ _).trans (congrArg (fun k => k * i.val) hD8.symm), pow_mul, hprim.pow_eq_one, one_pow]
      · show T hB hab (e _).1.1 = _ • T hB hab (e x).1.1
        rw [he, hAY, ← map_smul, ← cj_pow hAC, ZMod.natCast_zmod_val]
end MilnorFibres.RankTwoEven
end
#print axioms MilnorFibres.RankTwoEven.even_picture
