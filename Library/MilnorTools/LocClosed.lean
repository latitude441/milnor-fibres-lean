/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.StarsCover
public import Library.MilnorTools.GramLink
public import Library.MilnorTools.ExistsPreMem
public import Library.MilnorTools.DvdDetOfComb
public import Library.MilnorTools.InvOfInj
public import Library.MilnorTools.RankMapField

@[expose] public section

/-!
# The even levels: the cells, the homeomorphism and the period cone

HAND PROOF.
1. (`cells_all`) For `m` even, the statements on the cells of an equivariant flat map `Q` hold in each rank. The proof is by strong induction on the rank. Rank `1` is direct, rank `2` is `unitProof_RANK2`, and rank `≥ 3` uses the imported theorems on labels, flips and belts.
2. (`glue`) So for even `m ≥ 2` there is a homeomorphism `Φ` of `V_ℂ` with the properties of the period map (the value at `0`, the action of `W`, conjugation, rotation, chamber, permutation of the cells), and `Q(z) = D(Φ z)` for the developing map `D`.
3. (`phi_iff`, `cone_eq`) The second coordinate vector of a point is `0` if and only if its developing value is real. So the period cone is the set of the `z ≠ 0` with `Q(z)` real.
4. (`good_ex`) In orthonormal coordinates the sum of the squares of the components of a flat map is a homogeneous `W`-invariant form of degree `mh + 2` whose gradient is zero only at `0`.
5. (`unitProof_EVENCONE`) The components `q_i` of `Q` are homogeneous polynomials of degree `(m/2)h + 1`. So the form `∑ (α_i, α_j) q_i q_j` (`EVMIL.sqQ`) is homogeneous of degree `mh + 2`, and it is `W`-invariant. At a point of the period cone it is the square of the length of a real vector that is not `0`. So it is real and positive there. The cone is not empty, because `Q` takes a real value that is not `0`.

FIDELITY. This is a support file. It states no printed result of the paper. The definition `EVMIL.sqQ` of this file is the quadratic form that the comparison file uses in the wording of the statement for the even levels.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.deprecated false

noncomputable section

namespace EVMIL

open GLU Topology EVEN

open F1 F16 FUSSPL VIII11M FLATCHARTS

theorem cells_all (n : ℕ) : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = n → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
      ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → ∀ Q, IsQ cs χ m Q → CELLS cs Q ∧ CHAMBER cs χ m Q ∧ FACECELL cs χ st m Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ _ M _ _ cs hM hn χ m hm he st hst Q hQ
    obtain ⟨c1, c2, c3, c4⟩ := unitProof_CELLS B W M cs hM χ m hm he Q hQ
    refine ⟨c1, c3, ?_⟩
    obtain ⟨g1, g2⟩ := unitProof_FACECELL B W M cs hM χ m hm he st hst Q hQ
    rcases (show Fintype.card B = 0 ∨ Fintype.card B = 1 ∨ Fintype.card B = 2 ∨ 3 ≤ Fintype.card B by omega) with h | h | h | h
    · exact absurd h (haveI := hM.1; Fintype.card_ne_zero)
    · exact g1 h c1 c2 c3
    · obtain ⟨lam, hl⟩ := unitProof_LABELS B W M cs hM χ m hm he st hst (by omega) (fun B' W' _ _ M' _ _ cs' hM' hc χ' st' hst' Q' hQ' => (ih _ (by omega) B' W' M' cs' hM' rfl χ' m hm he st' hst' Q' hQ').2.2) Q hQ c1 c2 c3 c4
      exact g2 (by omega) c1 c2 c4 lam hl (RK2E.unitProof_RANK2 B W M cs hM χ m hm he st hst Q hQ c1 c2 c3 h lam hl)
    · obtain ⟨lam, hl⟩ := unitProof_LABELS B W M cs hM χ m hm he st hst (by omega) (fun B' W' _ _ M' _ _ cs' hM' hc χ' st' hst' Q' hQ' => (ih _ (by omega) B' W' M' cs' hM' rfl χ' m hm he st' hst' Q' hQ').2.2) Q hQ c1 c2 c3 c4
      refine g2 (by omega) c1 c2 c4 lam hl (unitProof_ALLAGREE B W M cs hM χ m hm st hst h (m / 2) (Nat.div_le_self m 2) _ lam (unitProof_FLIPKEEP B W M cs hM χ m hm he st hst Q hQ c1 c4 lam hl) (fun s A hA => ?_) (BLT.unitProof_BELT B W M cs hM χ m hm he st hst h Q hQ c1 c2 c3 lam hl))
      obtain ⟨g, c, -, h'⟩ := hl.2.2.2.2.1 s A hA
      exact fun v hv v' hv' => (h' v hv).trans (h' v' hv').symm

/-- the period map of the glued sections, with `Q (z) = D (Φ z)` (the proof of `EVEN.unitProof_GLUE`, with this clause kept) -/
theorem glue {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (he : Even m)
    (st : B → B) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (Q : (B → ℂ) → B → ℂ) (hQ : IsQ cs χ m Q) :
    ∃ Φ : CLCHART.VC cs ≃ₜ CLCHART.VC cs, EXTENDM.IsHolForm cs χ st m Φ ∧ ∀ x, Q (CLFOLDOPP.vc cs x) = DD χ st m ((CLCHART.toVC cs).symm (Φ x)) := by
  obtain ⟨hC, hCh, hF⟩ := cells_all _ B W M cs hM rfl χ m (by omega) he st hst Q hQ
  letI := vtop B
  haveI := vtop_grp B
  haveI := vtop_smul B
  haveI := vtop_t2 B
  obtain ⟨cel, Gs, H⟩ := cd_ex hM χ hm2 hst he hC hF
  obtain ⟨P, hP⟩ := psi_ex hM χ hm2 hst he hQ H
  have hh := P_homeo hM χ hm2 hst he hQ H hP hCh
  have hqp := QP hM χ hm2 hst he hQ H hP
  let e := hh.homeomorph
  let Φ : CLCHART.VC cs ≃ₜ CLCHART.VC cs := ((CLFOLDOPP.vcH cs).trans e.symm).trans (CLFOLDOPP.vcH cs).symm
  have eP : ∀ z, e (JJ z) = P z := fun z => by show P (JJ.symm (JJ z)) = _; rw [JJ.symm_apply_apply]
  have v1 : ∀ y : CLCHART.VC cs, CLFOLDOPP.vc cs y = JJ ((CLCHART.toVC cs).symm y) := fun y => by rw [JJ_vc (cs := cs), LinearEquiv.apply_symm_apply]
  have v2 : ∀ x, CLFOLDOPP.vc cs (Φ x) = e.symm (CLFOLDOPP.vc cs x) := fun x => (CLFOLDOPP.vcH cs).apply_symm_apply _
  have K : ∀ x, P ((CLCHART.toVC cs).symm (Φ x)) = CLFOLDOPP.vc cs x := fun x => by rw [← eP, ← v1, v2, e.apply_symm_apply]
  have K' : ∀ z x, P z = CLFOLDOPP.vc cs x → Φ x = CLCHART.toVC cs z := fun z x h => by
    apply CLFOLDOPP.vc_inj cs
    rw [v2, ← h, ← eP, e.symm_apply_apply, JJ_vc (cs := cs)]
  have hR : ∀ x, Q (CLFOLDOPP.vc cs x) = DD χ st m ((CLCHART.toVC cs).symm (Φ x)) := fun x => by rw [← hqp, K]
  refine ⟨Φ, ⟨K' _ _ ?_, fun g x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, perm_of hM χ hm2 hst he hQ Φ hR⟩, hR⟩
  · have h0 : JJ (0 : (B →₀ ℝ) × (B →₀ ℝ)) = 0 := by funext j; rw [JJ_apply]; simp
    rw [← JJ_vc (cs := cs), h0]
    refine Q_zero hQ ?_
    have := DD_smul hM χ hm2 hst he le_rfl (0 : (B →₀ ℝ) × (B →₀ ℝ))
    rw [Complex.ofReal_zero, zero_smul, zero_smul] at this
    rw [hqp, this]
  · rw [K' (FUSSRAY.wL cs g ((CLCHART.toVC cs).symm (Φ x))) (g • x) (by rw [P_W hM χ hm2 hst he hQ H hP, K, CLHREAL.wC_vc])]
    conv_rhs => rw [← (CLCHART.toVC cs).apply_symm_apply (Φ x), CLCHART.smul_toVC]
    rfl
  · rw [K' (cjL B ((CLCHART.toVC cs).symm (Φ x))) (CLHALF.cj cs x) (by
      rw [P_cj hM χ hm2 hst he hQ H hP, K, v1 (CLHALF.cj cs x), v1 x, ← JJ_cj]; unfold CLHALF.cj; rw [LinearEquiv.symm_apply_apply]; rfl)]
    rfl
  · rw [K' (ze χ m ((CLCHART.toVC cs).symm (Φ x))) _ (by
      rw [P_ze hM χ hm2 hst he hQ H hP hCh, K, v1 (CLHALF.zc cs _ x), v1 x, ← JJ_rot]; unfold CLHALF.zc; rw [LinearEquiv.symm_apply_apply])]
    rfl
  · have k1 : ∀ x : CLCHART.VC cs, (x.2 = 0 ∧ ∀ j, 0 < (CLFOLDOPP.pr M (simpleRoot j) (CLFOLDOPP.vc cs x)).re) ↔ CLFOLDOPP.vc cs x ∈ Cham M := fun x => by
      rw [Cham_iff]
      refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
      · funext i
        show (starRingEnd ℂ) ((x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I) = (x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I
        rw [h]; simp
      · funext i
        have h1 : (starRingEnd ℂ) ((x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I) = (x.1 i : ℂ) + (x.2 i : ℂ) * Complex.I := congrFun h i
        have h2 := Complex.conj_eq_iff_im.1 h1
        simpa using h2
    rw [k1, k1, v1 (Φ x), P_cham hM χ hm2 hst he hQ H hP hCh, K]

/-- the second coordinate vector of the fan is `0` exactly if the developing map has a real value -/
theorem phi_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (he : Even m)
    {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    (∀ v, phiV χ st m z v = 0) ↔ ∀ i, (DD χ st m z i).im = 0 := by
  constructor
  · intro h i
    have h1 := congrFun (Ip_DD (χ := χ) (st := st) (m := m) z) i
    refine h1.trans ?_
    simp only [h, zero_mul, finsum_zero]
  · intro h
    obtain ⟨A, hA, hz⟩ := Stc_cover hM χ hm2 hst z
    refine (phi0_of hM χ hm2 hst he hz (v₀ := Rp (DD χ st m z)) ?_).2
    refine ext_ri (Rp_rc _).symm ?_
    rw [Ip_rc]; exact funext h

end EVMIL

namespace EVMIL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVEN (IsQ)

theorem cone_eq {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (he : Even m)
    {st : B → B} (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {Q : (B → ℂ) → B → ℂ}
    {Φ : VC cs ≃ₜ VC cs} (h : ∀ x, Q (vc cs x) = GLU.DD χ st m ((toVC cs).symm (Φ x))) (z : B → ℂ) :
    z ∈ SETCMP.KC cs χ st m Φ ↔ z ≠ 0 ∧ ∀ i, (Q z i).im = 0 := by
  have key : ∀ e : VC cs, Φ e ∈ SETCMP.Cone1 cs χ st m ↔ ∀ i, (Q (vc cs e) i).im = 0 := fun e => by
    rw [SETCMP.cone_iff hM χ hm2 hst, h]; exact phi_iff hM χ hm2 he hst _
  constructor
  · rintro ⟨h0, e, h1, rfl⟩; exact ⟨h0, (key e).1 h1⟩
  · rintro ⟨h0, h1⟩
    obtain ⟨v, rfl⟩ := LINEZ.vc_surj cs z
    exact ⟨h0, _, (key _).2 h1, rfl⟩

end EVMIL

namespace EVMIL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open EVEN (IsQ)

open MvPolynomial (eval pderiv X C aeval)

open scoped RealInnerProductSpace Matrix

section Tr

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {n : ℕ} (R : C86.Rlz cs n)

/-- the coordinates of `z` in an orthonormal basis -/
def T (z : B → ℂ) : Fin n → ℂ := fun k => ∑ b, z b * (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ)

theorem T_add (y z : B → ℂ) : T R (y + z) = T R y + T R z := by
  funext k; simp only [T, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem T_smul (c : ℂ) (z : B → ℂ) : T R (c • z) = c • T R z := by
  funext k; simp only [T, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem T_sum {ι : Type} (s : Finset ι) (f : ι → B → ℂ) : T R (∑ i ∈ s, f i) = ∑ i ∈ s, T R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext k; simp [T]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, T_add, ih]

theorem T_cv (v : B →₀ ℝ) : T R (cv v) = NCL.cr (R.φ v).ofLp := by
  have h1 : R.φ v = ∑ b, v b • R.φ (simpleRoot b) := by
    have h2 : v = ∑ b, v b • (simpleRoot b : B →₀ ℝ) := by
      conv_lhs => rw [← Finsupp.univ_sum_single v]
      exact Finset.sum_congr rfl fun b _ => (Finsupp.smul_single_one b (v b)).symm
    conv_lhs => rw [h2]
    rw [map_sum]; exact Finset.sum_congr rfl fun b _ => map_smul _ _ _
  funext k
  show (∑ b, ((v b : ℝ) : ℂ) * _) = (((R.φ v).ofLp k : ℝ) : ℂ)
  rw [h1]; simp

theorem T_gC (w : W) (z : B → ℂ) : T R (LINEZ.gC cs w z) = NCL.cmat (R.f w) *ᵥ T R z := by
  have h1 : LINEZ.gC cs w z = ∑ i, z i • cv (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) := by
    simp [LINEZ.gC]
  have h2 : z = ∑ i, z i • cv (simpleRoot i : B →₀ ℝ) := by
    funext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [cv, simpleRoot]
    · intro c _ hc; simp [cv, simpleRoot, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [h2]
  rw [h1, T_sum, T_sum, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T_smul, T_smul, Matrix.mulVec_smul, T_cv, T_cv, NCL.cmat_cr, NCL.mat_ofLp, R.apply]

/-- the Coxeter form is the dot product -/
theorem T_dot (y z : B → ℂ) : T R y ⬝ᵥ T R z = ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * y i * z j := by
  have h1 : ∀ i j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) = ∑ k, (((R.φ (simpleRoot i)).ofLp k : ℝ) : ℂ) * (((R.φ (simpleRoot j)).ofLp k : ℝ) : ℂ) := fun i j => by
    rw [← R.inner, NCL.inner_dot]; simp [dotProduct]
  simp only [h1, dotProduct, T, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

theorem T_inj0 {z : B → ℂ} (h : T R z = 0) : z = 0 := by
  let vr : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun b => (z b).re
  let vi : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun b => (z b).im
  have hz : z = cv vr + Complex.I • cv vi := by
    funext b; show z b = ((z b).re : ℂ) + Complex.I * ((z b).im : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  have h1 : ∀ k, (R.φ vr).ofLp k = 0 ∧ (R.φ vi).ofLp k = 0 := fun k => by
    have h2 := congrFun h k
    rw [hz, T_add, T_smul, T_cv, T_cv] at h2
    have h3 : (((R.φ vr).ofLp k : ℝ) : ℂ) + Complex.I * (((R.φ vi).ofLp k : ℝ) : ℂ) = 0 := h2
    have h4 := congrArg Complex.re h3; have h5 := congrArg Complex.im h3
    simp at h4 h5; exact ⟨h4, h5⟩
  have h2 : vr = 0 := R.φ.injective (by rw [map_zero]; ext k; exact (h1 k).1)
  have h3 : vi = 0 := R.φ.injective (by rw [map_zero]; ext k; exact (h1 k).2)
  rw [hz, h2, h3]; funext b; simp [cv]

/-- a vector that is orthogonal to all simple roots is `0` -/
theorem T_ker {u : Fin n → ℂ} (h : ∀ b, ∑ k, u k * (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ) = 0) : u = 0 := by
  have h1 : ∀ v : B →₀ ℝ, ∑ k, u k * (((R.φ v).ofLp k : ℝ) : ℂ) = 0 := fun v => by
    have h2 : ∀ k, (((R.φ v).ofLp k : ℝ) : ℂ) = ∑ b, ((v b : ℝ) : ℂ) * (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ) := fun k => (congrFun (T_cv R v) k).symm
    simp only [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have h3 := congrArg (fun c => ((v b : ℝ) : ℂ) * c) (h b)
    simp only [Finset.mul_sum, mul_zero] at h3
    rw [← h3]; exact Finset.sum_congr rfl fun k _ => by ring
  funext k
  obtain ⟨v, hv⟩ := R.φ.surjective (EuclideanSpace.single k (1 : ℝ))
  have h2 := h1 v
  rw [hv, Finset.sum_eq_single k] at h2
  · simpa using h2
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- the substitution of the coordinates -/
def sb (p : MvPolynomial (Fin n) ℂ) : MvPolynomial B ℂ := aeval (fun k => ∑ b, C (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ) * X b) p

theorem sb_eval (p : MvPolynomial (Fin n) ℂ) (z : B → ℂ) : eval z (sb R p) = eval (T R z) p := by
  have h1 : (eval z).comp (aeval (fun k => ∑ b, C (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ) * X b) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial B ℂ).toRingHom = eval (T R z) := by
    ext s
    · simp
    · simp [T, mul_comm]
  exact congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* ℂ => φ p) h1

theorem sb_pd (p : MvPolynomial (Fin n) ℂ) (b : B) (z : B → ℂ) : eval z (pderiv b (sb R p)) = ∑ k, eval (T R z) (pderiv k p) * (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ) := by
  have hX : ∀ k, sb R (X k) = ∑ b, C (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ) * X b := fun k => MvPolynomial.aeval_X _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp [sb, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [show sb R (p + q) = sb R p + sb R q from map_add _ _ _, map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [map_add, map_add]; ring
  | mul_X p i hp =>
    have h1 : eval z (pderiv b (sb R (X i))) = (((R.φ (simpleRoot b)).ofLp i : ℝ) : ℂ) := by
      rw [hX, map_sum, map_sum, Finset.sum_eq_single b]
      · simp
      · intro c _ hc; simp [MvPolynomial.pderiv_X, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [show sb R (p * X i) = sb R p * sb R (X i) from map_mul _ _ _, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h1, hp, sb_eval, sb_eval, MvPolynomial.eval_X]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, MvPolynomial.pderiv_X]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

theorem good_ex (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (k : ℕ) : ∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (2 * k * χ.order + 1 + 1) P := by
  obtain ⟨R⟩ := C86.exists_real cs
  have hW := R.irr hM
  have hc := R.cox rfl χ
  have ho : orderOf (R.e (χ.prod true * χ.prod false)) = χ.order := MulEquiv.orderOf_eq R.e _
  haveI : Finite R.G := hW.fin
  obtain ⟨f, hf, hd, -⟩ := FLATMAP.unitProof_FLATGEN2 _ R.G _ hW hc k
  rw [ho] at hf
  refine ⟨sb R (FLATFORM.sqF f), NCL.hom_of_eval fun z => ?_, fun w z => ?_, fun z hz => ?_⟩
  · rw [sb_eval, sb_eval, T_smul, SETCMP.eval_smul (FLATFORM.hom_sq hf)]
  · have h2 : ∀ y : Fin (Fintype.card B) → ℂ, eval y (FLATFORM.sqF f) = (fun i => eval y (f i)) ⬝ᵥ fun i => eval y (f i) := fun y => by
      rw [FLATFORM.sqF, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_pow, pow_two]
    rw [sb_eval, sb_eval, T_gC, h2, h2, hf.equ (R.f w) ⟨w, rfl⟩]
    exact NCL.cmat_dot (⟨R.f w, ⟨w, rfl⟩⟩ : R.G) _ _
  · refine T_inj0 R (FLATFORM.crit_of hf hd _ fun i => ?_)
    refine congrFun (T_ker R (u := fun k => eval (T R z) (pderiv k (FLATFORM.sqF f))) fun b => ?_) i
    rw [← sb_pd]; exact hz b

end Tr

section Pos

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- `∑ (α_i, α_j) q_i q_j`, the Coxeter form of the polynomial map `q` -/
def sqQ (M : CoxeterMatrix B) (q : B → MvPolynomial B ℂ) : MvPolynomial B ℂ :=
  ∑ i, ∑ j, C ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * q i * q j

theorem wC_gC (w : W) (z : B → ℂ) : EVEN.wC cs w z = LINEZ.gC cs w z := by simp [LINEZ.gC, EVEN.wC]

theorem sqQ_eval {n : ℕ} (R : C86.Rlz cs n) (q : B → MvPolynomial B ℂ) (z : B → ℂ) : eval z (sqQ M q) = T R (fun i => eval z (q i)) ⬝ᵥ T R (fun i => eval z (q i)) := by
  rw [T_dot]; simp [sqQ]

/-- the coordinates of an equivariant flat map are homogeneous polynomials -/
theorem q_ex {Q : (B → ℂ) → B → ℂ} (hQ : IsQ cs χ m Q) : ∃ q : B → MvPolynomial B ℂ, (∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧ Q = fun z i => eval z (q i) := by
  have h : ∀ i, ∃ p : MvPolynomial B ℂ, ∀ z, Q z i = eval z p := fun i =>
    NFEXP.hom_poly (f := fun z => Q z i) (analyticAt_pi_iff.1 (hQ.ana 0) i) (d := EVEN.deg χ m) fun c z => by rw [hQ.hom]; rfl
  choose q hq using h
  refine ⟨q, fun i => NCL.hom_of_eval fun z => ?_, funext fun z => funext fun i => hq i z⟩
  rw [← hq, ← hq, hQ.hom]; rfl

theorem deg_two (he : Even m) : m / 2 * χ.order + 1 + (m / 2 * χ.order + 1) = m * χ.order + 2 := by
  obtain ⟨k, rfl⟩ := he
  rw [show (k + k) / 2 = k by omega]; ring

theorem sq_hom (he : Even m) {q : B → MvPolynomial B ℂ} (h : ∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) : (sqQ M q).IsHomogeneous (m * χ.order + 2) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  have h1 := ((MvPolynomial.isHomogeneous_C B ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ)).mul (h i)).mul (h j)
  rwa [zero_add, deg_two he] at h1

theorem sq_inv {q : B → MvPolynomial B ℂ} (hQ : IsQ cs χ m fun z i => eval z (q i)) (w : W) (z : B → ℂ) : eval (LINEZ.gC cs w z) (sqQ M q) = eval z (sqQ M q) := by
  obtain ⟨R⟩ := C86.exists_real cs
  have h := hQ.equi w z
  rw [wC_gC, wC_gC] at h
  rw [sqQ_eval R, sqQ_eval R, h, T_gC]
  exact NCL.cmat_dot (⟨R.f w, ⟨w, rfl⟩⟩ : R.G) _ _

/-- where the flat map is real and not `0` the form is real and positive -/
theorem sq_pos {q : B → MvPolynomial B ℂ} (hQ : IsQ cs χ m fun z i => eval z (q i)) {z : B → ℂ} (h0 : z ≠ 0) (h : ∀ i, (eval z (q i)).im = 0) : (eval z (sqQ M q)).im = 0 ∧ 0 < (eval z (sqQ M q)).re := by
  obtain ⟨R⟩ := C86.exists_real cs
  let v : B →₀ ℝ := Finsupp.equivFunOnFinite.symm fun i => (eval z (q i)).re
  have h1 : (fun i => eval z (q i)) = cv v := by
    funext i; exact Complex.ext rfl (by rw [h i]; exact (Complex.ofReal_im _).symm)
  have h2 : v ≠ 0 := fun hv => h0 (GLU.Q_zero hQ (z := z) (by rw [h1, hv]; funext i; simp [cv]))
  have h3 : eval z (sqQ M q) = ((inner ℝ (R.φ v) (R.φ v) : ℝ) : ℂ) := by
    rw [sqQ_eval R, h1, T_cv, NCL.inner_dot]; simp [dotProduct, NCL.cr]
  rw [h3]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact real_inner_self_pos.2 fun e => h2 (R.φ.injective (by rw [e, map_zero]))⟩

/-- the real locus of the flat map: scaling, closed, not empty -/
theorem loc_scale {Q : (B → ℂ) → B → ℂ} (hQ : IsQ cs χ m Q) {r : ℝ} (hr : 0 < r) {z : B → ℂ} (h : z ≠ 0 ∧ ∀ i, (Q z i).im = 0) : (r : ℂ) • z ≠ 0 ∧ ∀ i, (Q ((r : ℂ) • z) i).im = 0 := by
  refine ⟨smul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h.1, fun i => ?_⟩
  rw [hQ.hom, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_pow, Complex.im_ofReal_mul, h.2 i, mul_zero]

theorem loc_ne (hM : F16.IsIrreducible M) {Q : (B → ℂ) → B → ℂ} (hQ : IsQ cs χ m Q) : {z | z ≠ 0 ∧ ∀ i, (Q z i).im = 0}.Nonempty := by
  obtain ⟨b⟩ := hM.1
  refine ⟨Pi.single b 1, fun h => by simpa using congrFun h b, fun i => ?_⟩
  have h1 := congrFun (hQ.real (Pi.single b 1)) i
  have h2 : (fun i => (starRingEnd ℂ) ((Pi.single b 1 : B → ℂ) i)) = Pi.single b 1 := by
    funext j; by_cases h : j = b
    · subst h; simp
    · simp [h]
  rw [h2] at h1
  exact Complex.conj_eq_iff_im.1 h1.symm

end Pos

end EVMIL

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open MvPolynomial (eval)

/-- **EVENCONE**: at each even level the period cone is the real locus of a polynomial map, and an invariant form of degree `mh + 2` is real and positive on it. No hypothesis from the literature. -/
def UNIT_EVENCONE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), Even m → 2 ≤ m →
    (∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      ∃ (Φ' : VC cs ≃ₜ VC cs) (q : B → MvPolynomial B ℂ), EXTENDM.IsHolForm cs χ st m Φ' ∧
        (∀ i, (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧ EVEN.IsQ cs χ m (fun z i => eval z (q i)) ∧
        (∀ z : B → ℂ, z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ i, (eval z (q i)).im = 0) ∧ (SETCMP.KC cs χ st m Φ').Nonempty ∧
        (EVMIL.sqQ M q).IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) (EVMIL.sqQ M q) = eval z (EVMIL.sqQ M q)) ∧
        ∀ z ∈ SETCMP.KC cs χ st m Φ', (eval z (EVMIL.sqQ M q)).im = 0 ∧ 0 < (eval z (EVMIL.sqQ M q)).re

theorem unitProof_EVENCONE : UNIT_EVENCONE := by
  intro B W _ _ M _ _ cs hM χ m he hm2
  refine ⟨?_, fun st hst => ?_⟩
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨P, hP⟩ := EVMIL.good_ex hM χ k
    rw [show 2 * k * χ.order + 1 + 1 = (k + k) * χ.order + 2 by ring] at hP
    exact ⟨P, hP⟩
  · obtain ⟨Q, hQ⟩ := EV6Q.unitProof_QMAP B W M cs hM χ m (by omega) he
    obtain ⟨Φ', hH, hR⟩ := EVMIL.glue cs hM χ m hm2 he st hst Q hQ
    have hK := EVMIL.cone_eq hM χ hm2 he hst hR
    obtain ⟨q, hq, rfl⟩ := EVMIL.q_ex hQ
    refine ⟨Φ', q, hH, hq, hQ, hK, ?_, EVMIL.sq_hom he hq, EVMIL.sq_inv hQ, fun z hz => EVMIL.sq_pos hQ ((hK z).1 hz).1 ((hK z).1 hz).2⟩
    obtain ⟨z, hz⟩ := EVMIL.loc_ne hM hQ
    exact ⟨z, (hK z).2 hz⟩

end
