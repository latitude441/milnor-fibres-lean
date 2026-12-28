/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.IterateRetraction
import MilnorFibres.ShortProofs.StrongRetraction
import MilnorFibres.ShortProofs.OddUniform
import Library.MilnorTools.RootSign

/-!
# The text after Theorem 6.13: the inverse image of the unit sphere under an iterate of `q` and the complex

PRINTED TEXT (after Theorem 6.13): "As `m' ≥ 2`, part (2) and Theorem 1.1 show that the inverse image `Z_r` of the unit sphere of `V` under `q^r` is `W × μ_{D'}`-homotopy equivalent to `|CPF^{(m')}(W)|`." Here `r ≥ 1`, `κ = kh+1`, `m' = 2(κ^r - 1)/h`, `D' = m'h + 2 = 2κ^r`, `P_r(x) = ⟨q^r(x), q^r(x)⟩` and `Z_r = {x : q^r(x) ∈ V, P_r(x) = 1}`.

HAND PROOF. Let `T : V_ℂ → ℂ^n` be the coordinates of an orthonormal basis of `V`. In these coordinates `q` is a flat map `f` with the properties of Proposition 6.1 (`EVFREE.flat_ex`), so Theorem 6.13 (`ITRETRACT.iterates`) gives the form `P'` with `P'(y) = Σ (f^r(y))_i²` and the homotopy `H`. Put `P = P' ∘ T`. Then `P(z) = ⟨q^r(z), q^r(z)⟩`, `P` is `W`-invariant, homogeneous of degree `D'`, and its differential at `z` is that of `P'` at `T z` after `T`; as `T` is an isomorphism, only `0` is critical. So `P` is good. The maps `T^{-1} H_t T` are a strong deformation retraction of `{P = 1}` onto `Z_r` that commutes with `W × μ_{D'}`. So the inclusion of `Z_r` is a `W × μ_{D'}`-homotopy equivalence. By Theorem 1.1 for `m' ≥ 2` the complex is `W × μ_{D'}`-homotopy equivalent to `{P = 1}`.

FIDELITY. `q` is any polynomial map of level `m = 2k`, `k ≥ 1`, with the properties `EVEN.IsQ` (those of Proposition 6.1). `l h = κ^r - 1`, `m' = 2l`. `Z` is a `W × μ_{D'}`-stable subset of `V_ℂ` with its subspace topology. The equivalence holds for both signs `s` of the rotation on the complex (`IsRot χ (2l) s a`). The good form and the retraction (parts (1), (2) of Theorem 6.13) are given again here in the coordinates of the simple roots. No cited theorem.

Reader verdicts:
- `iterates_joint`: SAME, the text after Theorem 6.13, first sentence: Z_r is W x mu_D'-homotopy equivalent to the complex of level m' = 2(kappa^r-1)/h, for both signs. The map q and the rotation action are given data, as in the paper.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.IteratesJoint
open F1 F16 CLFOLDOPP
open EVFREE EVMIL
open N3REC HXP3T95HT MILROT MilnorFibres.StrongRetraction
open MvPolynomial (eval pderiv)
open Matrix
open scoped unitInterval
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem fd {ι : Type} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    HasFDerivAt (fun z => eval z p) (∑ k, eval z (pderiv k p) • (ContinuousLinearMap.proj k : (ι → ℂ) →L[ℂ] ℂ)) z := NFEXP.hasFD p z

theorem crit_iff {ι : Type} [Fintype ι] [DecidableEq ι] (p : MvPolynomial ι ℂ) (z : ι → ℂ) : (∀ k, eval z (pderiv k p) = 0) ↔ HasFDerivAt (fun z => eval z p) (0 : (ι → ℂ) →L[ℂ] ℂ) z := by
  constructor
  · intro h
    have e : (∑ k, eval z (pderiv k p) • (ContinuousLinearMap.proj k : (ι → ℂ) →L[ℂ] ℂ)) = 0 := Finset.sum_eq_zero fun k _ => by rw [h k]; ext v; simp
    exact e ▸ fd p z
  · intro h k
    have h1 := congrArg (fun A : (ι → ℂ) →L[ℂ] ℂ => A (Pi.single k 1)) ((fd p z).unique h)
    simpa [Pi.single_apply] using h1

section
variable {n : ℕ} (R : C86.Rlz cs n)

/-- `T` and its inverse as linear maps -/
def TL' : (B → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap { toFun := T R, map_add' := T_add R, map_smul' := T_smul R }

theorem S_smul (c : ℂ) (y : Fin n → ℂ) : S R (c • y) = c • S R y := T_inj R (by rw [T_S, T_smul, T_S])
theorem S_add (x y : Fin n → ℂ) : S R (x + y) = S R x + S R y := T_inj R (by rw [T_S, T_add, T_S, T_S])
def SL' : (Fin n → ℂ) →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap { toFun := S R, map_add' := S_add R, map_smul' := S_smul R }

theorem T_real {u : B → ℂ} : (∀ i, (T R u i).im = 0) ↔ ∀ b, (u b).im = 0 :=
  ⟨fun h b => real_S R h b, fun h i => by
    simp only [T, Complex.im_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [Complex.mul_im, h b, Complex.ofReal_im, mul_zero, zero_mul, add_zero]⟩

/-- the form in the coordinates of the simple roots -/
def pull (P : MvPolynomial (Fin n) ℂ) : MvPolynomial B ℂ :=
  MvPolynomial.aeval (fun k : Fin n => ∑ b, MvPolynomial.X b * MvPolynomial.C (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ)) P

theorem pull_eval (P : MvPolynomial (Fin n) ℂ) (z : B → ℂ) : eval z (pull R P) = eval (T R z) P := by
  rw [pull, MvPolynomial.aeval_def, ← MvPolynomial.coe_eval₂Hom]
  have : (MvPolynomial.eval z).comp (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial B ℂ)) fun k : Fin n => ∑ b, MvPolynomial.X b * MvPolynomial.C (((R.φ (simpleRoot b)).ofLp k : ℝ) : ℂ)) = MvPolynomial.eval (T R z) := by
    ext i
    · simp
    · simp [T]
  exact RingHom.congr_fun this P
end

/-- a strong retract is equivalent to the space -/
theorem sdr_equiv {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X] {Y Z : SubMulAction G X} (hZ : (Z : Set X) ⊆ Y) {sg : C(Y, Y)} (h1 : ∀ y, (sg y : X) ∈ Z)
    (h : IsSDR G {y : Y | (y : X) ∈ Z} sg) : GEquiv G Y Z := by
  obtain ⟨H, h0, h2, h3, h4⟩ := h
  have he : ∀ (g : G) y, sg (g • y) = g • sg y := fun g y => by rw [← h2, h4, h2]
  let p : C(Y, Z) := ⟨fun y => ⟨sg y, h1 y⟩, Continuous.subtype_mk (continuous_subtype_val.comp sg.continuous) _⟩
  let i : C(Z, Y) := ⟨fun z => ⟨z, hZ z.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  refine ⟨p, i, fun g y => Subtype.ext (by have := congrArg (fun y : Y => (y : X)) (he g y); exact this), fun g z => rfl, ?_, ?_⟩
  · refine GHo.symm ⟨⟨⟨fun q => H q, H.continuous⟩, fun y => h0 y, fun y => (h2 y).trans rfl⟩, fun g t y => h4 g t y⟩
  · have e : p.comp i = ContinuousMap.id Z := ContinuousMap.ext fun z => Subtype.ext (by
      have := (h2 (i z)).symm.trans (h3 1 (i z) z.2)
      have := congrArg (fun y : Y => (y : X)) this
      exact this)
    rw [e]
    exact ⟨ContinuousMap.Homotopy.refl _, fun g t z => rfl⟩

/-- **The text after Theorem 6.13.** `Z = Z_r` is a strong retract of the Milnor fibre of the good form `P = P_r` of degree `D' = 2l h + 2`, and it is `W × μ_{D'}`-homotopy equivalent to the complex of level `m' = 2l`, for both signs of the rotation. -/
theorem iterates_joint (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {k : ℕ} (hk : 1 ≤ k) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun z i => eval z (q i)) {r : ℕ} (hr : 1 ≤ r) :
    ∃ l : ℕ, l * χ.order = (k * χ.order + 1) ^ r - 1 ∧ 2 ≤ 2 * l ∧ 2 * l * χ.order + 2 = 2 * (k * χ.order + 1) ^ r ∧
      ∃ (P : MvPolynomial B ℂ) (hP : IsGood cs (2 * l * χ.order + 2) P) (Z : SubMulAction (GG cs (2 * l * χ.order + 2)) (B → ℂ)),
        (∀ z, eval z P = ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * (fun z i => eval z (q i))^[r] z i * (fun z i => eval z (q i))^[r] z j) ∧
        (Z : Set (B → ℂ)) = {z | (∀ i, ((fun z i => eval z (q i))^[r] z i).im = 0) ∧ eval z P = 1} ∧
        (∃ sg : C(hP.Lev, hP.Lev), (∀ y, (sg y : B → ℂ) ∈ Z) ∧ IsSDR (GG cs (2 * l * χ.order + 2)) {y : hP.Lev | (y : B → ℂ) ∈ Z} sg) ∧
        ∀ (s : Bool) (a : MulAction (GG cs (2 * l * χ.order + 2)) (VT χ (2 * l))) (h : IsRot χ (2 * l) s a), CpfEquiv χ (2 * l) a h.inv Z := by
  obtain ⟨R⟩ := C86.exists_real cs
  obtain ⟨f, hf, hd, hre, h⟩ := EVFREE.flat_ex hM χ R hk hQ
  have hW := R.irr hM
  haveI : Finite R.G := hW.fin
  have hc0 := R.cox rfl χ
  have ho : orderOf (R.e (χ.prod true * χ.prod false)) = χ.order := MulEquiv.orderOf_eq R.e _
  have key := ITRETRACT.iterates _ R.G _ hW hc0 k f (by rw [ho]; exact hf) hd hre r
  rw [ho] at key
  obtain ⟨l, P', hl, p1, p2, -, p4, p5, H, H0, H1, H2, H3, H4, H5, -⟩ := key
  have hh : 1 ≤ χ.order := show 0 < χ.order from orderOf_pos _
  set Q : (B → ℂ) → B → ℂ := fun z i => eval z (q i) with hQd
  have hT : ∀ z, T R (Q^[r] z) = (EVRETRACT.val f)^[r] (T R z) := fun z => by
    have hT' : ∀ s : ℕ, T R (Q^[s] z) = (EVRETRACT.val f)^[s] (T R z) := fun s => by
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; exact h _
    exact hT' r
  have hκ : 1 < (k * χ.order + 1) ^ r := Nat.one_lt_pow (by omega) (Nat.lt_succ_of_le (Nat.mul_pos hk hh))
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · rw [h0, zero_mul] at hl; omega
    · exact h0
  have hD : 2 * l * χ.order + 2 = 2 * (k * χ.order + 1) ^ r := by rw [mul_assoc, hl]; omega
  let P : MvPolynomial B ℂ := pull R P'
  have hPe : ∀ z, eval z P = eval (T R z) P' := pull_eval R P'
  have hP : IsGood cs (2 * l * χ.order + 2) P := by
    refine ⟨NCL.hom_of_eval fun z => ?_, fun w z => ?_, fun z hz => ?_⟩
    · rw [hPe, hPe, T_smul]; exact ev_smul p1 2 _
    · rw [hPe, hPe, T_gC]; exact p4 _ ⟨w, rfl⟩ _
    · have h1 := (crit_iff P z).1 hz
      have h2 : HasFDerivAt (fun y => eval y P') (0 : (Fin (Fintype.card B) → ℂ) →L[ℂ] ℂ) (T R z) := by
        have h3 : HasFDerivAt (S R) (SL' R) (T R z) := (SL' R).hasFDerivAt
        have h1' : HasFDerivAt (fun z => eval z P) (0 : (B → ℂ) →L[ℂ] ℂ) (S R (T R z)) := by rw [S_T]; exact h1
        have h4 := h1'.comp (T R z) h3
        rw [ContinuousLinearMap.zero_comp] at h4
        refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
        show eval y P' = eval (S R y) P
        rw [hPe, T_S]
      exact T_inj0 R (p5 _ ((crit_iff P' _).2 h2))
  have hreal : ∀ z, (∀ i, (Q^[r] z i).im = 0) ↔ ∀ i, ((EVRETRACT.val f)^[r] (T R z) i).im = 0 := fun z => by rw [← hT, T_real]
  -- the homotopy in the coordinates of the simple roots
  let K : I → (B → ℂ) → (B → ℂ) := fun t z => S R (H t (T R z))
  have hKc : Continuous fun p : I × (B → ℂ) => K p.1 p.2 := (S_cont R).comp (H0.comp (continuous_fst.prodMk ((T_cont R).comp continuous_snd)))
  have hKT : ∀ t z, T R (K t z) = H t (T R z) := fun t z => T_S R _
  have hKP : ∀ t z, eval z P = 1 → eval (K t z) P = 1 := fun t z hz => by rw [hPe, hKT]; exact H1 t _ (by rw [← hPe]; exact hz)
  have hKg : ∀ (g : GG cs (2 * l * χ.order + 2)) t z, eval z P = 1 → K t (g • z) = g • K t z := fun g t z hz => T_inj R (by
    rw [hKT, gg_smul, gg_smul, T_smul, T_smul, T_gC, T_gC, hKT]
    exact H5 _ ⟨g.1, rfl⟩ _ ((mem_rootsOfUnity' _ _).1 g.2.2) t _ (by rw [← hPe]; exact hz))
  -- the real points are stable
  have hQg : ∀ (g : GG cs (2 * l * χ.order + 2)) z, (∀ i, (Q^[r] z i).im = 0) → eval z P = 1 → ∀ i, (Q^[r] (g • z) i).im = 0 := fun g z hz h1 => by
    have e1 : K 1 (g • z) = g • z := by
      rw [hKg g 1 z h1]
      have : K 1 z = z := T_inj R (by rw [hKT]; exact H4 _ (by rw [← hPe]; exact h1) ((hreal z).1 hz) 1)
      rw [this]
    rw [hreal]
    have h2 := H3 (T R (g • z)) (by rw [← hPe, hP.inv']; exact h1)
    rw [← hKT, e1] at h2
    exact h2
  let Z : SubMulAction (GG cs (2 * l * χ.order + 2)) (B → ℂ) := ⟨{z | (∀ i, (Q^[r] z i).im = 0) ∧ eval z P = 1}, fun g z hz => ⟨hQg g z hz.1 hz.2, (hP.inv' g z).trans hz.2⟩⟩
  let HH : C(I × hP.Lev, hP.Lev) := ⟨fun p => ⟨K p.1 p.2, hKP _ _ p.2.2⟩, Continuous.subtype_mk (hKc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _⟩
  let sg : C(hP.Lev, hP.Lev) := ⟨fun y => HH (1, y), HH.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hsg : ∀ y, (sg y : B → ℂ) ∈ Z := fun y => ⟨(hreal _).2 (by
    show ∀ i, ((EVRETRACT.val f)^[r] (T R (K 1 y)) i).im = 0
    rw [hKT]; exact H3 _ (by rw [← hPe]; exact y.2)), (sg y).2⟩
  have hs : IsSDR (GG cs (2 * l * χ.order + 2)) {y : hP.Lev | (y : B → ℂ) ∈ Z} sg := by
    refine ⟨HH, fun y => Subtype.ext (T_inj R ?_), fun y => rfl, fun t y hy => Subtype.ext (T_inj R ?_), fun g t y => Subtype.ext (hKg g t y y.2)⟩
    · exact (hKT 0 y).trans (H2 _ (by rw [← hPe]; exact y.2))
    · exact (hKT t y).trans (H4 _ (by rw [← hPe]; exact y.2) ((hreal _).1 hy.1) t)
  refine ⟨l, hl, by omega, hD, P, hP, Z, fun z => ?_, rfl, ⟨sg, hsg, hs⟩, fun s a ha => ?_⟩
  · rw [hPe, p2, ← hT, ← T_dot R]; simp [dotProduct, sq]
  · letI := a
    haveI : GInv (GG cs (2 * l * χ.order + 2)) (Kx χ (2 * l)) := ⟨ha.inv⟩
    have h1 := (OddUniform.uniform cs hM χ (2 * l) (by omega)).2.2 P hP s a ha
    exact GEquiv.trans h1 (sdr_equiv (fun z hz => hz.2) hsg hs)
end MilnorFibres.IteratesJoint
end
#print axioms MilnorFibres.IteratesJoint.iterates_joint
