/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Final
import all Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# The homology of the weighted level in all dimensions `d ≥ 1`

HAND PROOF. The same descent as in the modules Step, Model, Handle and Assemble (changed copies of their texts), without the fundamental group: "path connected, with the integral homology of a wedge
of `s` spheres of dimension `d`" (`Sh d s`). One handle: `X = U ∪ V` with `V` contractible and `U ∩ V` homotopy equivalent to the sphere of dimension `d ≥ 1`. Excision and the long exact sequences of
`(V, U ∩ V)` and `(X, U)` give `0 → H_d(U ∩ V) → H_d(U) → H_d(X) → 0`. For `d = 1` the surjectivity uses `H_1(V, U ∩ V) = 0`, because `H_0(U ∩ V) → H_0(V)` is injective (`U ∩ V` is path connected).
-/

noncomputable section
open Set Topology ContinuousMap CategoryTheory Limits MvPolynomial

namespace WLevel

/-- path connected with the integral homology of a wedge of `s` spheres of dimension `d` -/
structure Sh (d s : ℕ) (X : Type) [TopologicalSpace X] : Prop where
  pc : PathConnectedSpace X
  zero : ∀ k, 1 ≤ k → k ≠ d → IsZero (HH k X)
  free : Module.Free ℤ (HH d X)
  fin : Module.Finite ℤ (HH d X)
  rk : Module.finrank ℤ (HH d X) = s

theorem Sh.of_he {d s : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (h : Sh d s X) (e : ContinuousMap.HomotopyEquiv X Y) : Sh d s Y := by
  have h1 := h.pc; have h2 := h.free; have h3 := h.fin
  obtain ⟨i⟩ := HH_iso d e
  exact ⟨e.pathConnectedSpace, fun k h1 h2 => (h.zero k h1 h2).of_iso (HH_iso k e).some.symm, Module.Free.of_equiv i.toLinearEquiv,
    Module.Finite.equiv i.toLinearEquiv, by rw [← h.rk]; exact i.toLinearEquiv.finrank_eq.symm⟩

theorem Sh.contr {d : ℕ} (hd : d ≠ 0) (X : Type) [TopologicalSpace X] [ContractibleSpace X] : Sh d 0 X := by
  have h := ModuleCat.subsingleton_of_isZero (HH_contr d hd X)
  exact ⟨inferInstance, fun k h1 _ => HH_contr k (by omega) X, inferInstance, inferInstance, Module.finrank_zero_of_subsingleton⟩

theorem hstep {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X] {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    [hVc : ContractibleSpace V] {d s : ℕ} (hd : 1 ≤ d) (hI : Sh d 1 (Subtype.val ⁻¹' U : Set V)) (hX : Sh d s X) : Sh d (s + 1) U := by
  let R := ModuleCat.of ℤ ℤ
  let P : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) U
  let Q : TopPair.{0} := TopPair.interPair (X := TopCat.of X) V U
  have ex : ∀ k, Nonempty (Q.singularHomology R k ≅ P.singularHomology R k) := fun k => by
    have := TopPair.isIso_singularHomologyMap_excisionMap R V U (by rw [hU.interior_eq, hV.interior_eq, union_comm]; exact hUV) k (X := TopCat.of X)
    exact ⟨asIso (TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) V U) R k)⟩
  have rel0 : ∀ k, 1 ≤ k → k ≠ d → IsZero (P.singularHomology R (k + 1)) := fun k h1 h2 => by
    have h3 := (Q.singularHomology_exact_relative R (k + 1) k).isZero_of_both_zeros
      ((HH_contr (k + 1) (by omega) V).eq_of_src _ _) ((hI.zero k h1 h2).eq_of_tgt _ _)
    exact IsZero.of_iso h3 (ex (k + 1)).some.symm
  have relT : Nonempty (P.singularHomology R (d + 1) ≅ HH d (Subtype.val ⁻¹' U : Set V)) := by
    have m : Mono (Q.singularHomologyδ R (d + 1) d) :=
      (Q.singularHomology_exact_relative R (d + 1) d).mono_g ((HH_contr (d + 1) (by omega) V).eq_of_src _ _)
    have e : Epi (Q.singularHomologyδ R (d + 1) d) :=
      (Q.singularHomology_exact_subspace R (d + 1) d).epi_f ((HH_contr d (by omega) V).eq_of_tgt _ _)
    have i : IsIso (Q.singularHomologyδ R (d + 1) d rfl) := isIso_of_mono_of_epi _
    exact ⟨(ex (d + 1)).some.symm ≪≫ @asIso _ _ _ _ (Q.singularHomologyδ R (d + 1) d rfl) i⟩
  have hz : ∀ k, 1 ≤ k → k ≠ d → IsZero (HH k U) := fun k h1 h2 =>
    (P.singularHomology_exact_subspace R (k + 1) k).isZero_of_both_zeros ((rel0 k h1 h2).eq_of_src _ _) ((hX.zero k h1 h2).eq_of_tgt _ _)
  have relZ : ∀ c, 1 ≤ c → c ≤ d → IsZero (P.singularHomology R c) := by
    intro c hc hcd
    obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have pI := hI.pc
      have : PathConnectedSpace Q.snd := pI
      have hm : Mono (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map Q.map) :=
        mono_of_mono_fac (TauCeti.singularHomologyMap_singularHomology₀ε R Q.map)
      have h3 : IsZero (Q.singularHomology R (0 + 1)) := by
        have e1 := Q.singularHomology_exact_relative R (0 + 1) 0
        have e2 : Q.singularHomologyδ R (0 + 1) 0 = 0 := by
          have e3 := Q.singularHomologyδ_comp R (0 + 1) 0
          exact hm.right_cancellation _ _ (e3.trans zero_comp.symm)
        exact e1.isZero_of_both_zeros ((HH_contr (0 + 1) (by omega) V).eq_of_src _ _) e2
      exact IsZero.of_iso h3 (ex (0 + 1)).some.symm
    · exact rel0 j hj (by omega)
  -- the degree `d`
  let S : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk _ _ (P.singularHomologyδ_comp R (d + 1) d)
  have hS : S.ShortExact := by
    have m : Mono S.f := (P.singularHomology_exact_relative R (d + 1) d).mono_g ((hX.zero (d + 1) (by omega) (by omega)).eq_of_src _ _)
    have e : Epi S.g := (P.singularHomology_exact_space R d).epi_f ((relZ d hd le_rfl).eq_of_tgt _ _)
    exact ⟨P.singularHomology_exact_subspace R (d + 1) d⟩
  obtain ⟨i⟩ := relT
  have a1 := hI.free; have a2 := hI.fin; have a3 := hX.free; have a4 := hX.fin
  have b1 : Module.Free ℤ S.X₁ := Module.Free.of_equiv i.symm.toLinearEquiv
  have b2 : Module.Finite ℤ S.X₁ := Module.Finite.equiv i.symm.toLinearEquiv
  have b3 : Module.Free ℤ S.X₃ := a3
  have b4 : Module.Finite ℤ S.X₃ := a4
  have c1 : Module.Free ℤ S.X₂ := ModuleCat.free_shortExact hS
  have r1 : Module.finrank ℤ S.X₁ = 1 := by rw [i.toLinearEquiv.finrank_eq]; exact hI.rk
  have c3 : Module.finrank ℤ S.X₂ = 1 + s := ModuleCat.free_shortExact_finrank_add hS r1 hX.rk
  have c2 : Module.Finite ℤ S.X₂ := Module.finite_of_finrank_pos (by omega)
  have pI := hI.pc; have pX := hX.pc
  have hJ : IsPathConnected (U ∩ V) := by
    have h1 : (Subtype.val '' (Subtype.val ⁻¹' U : Set V)) = U ∩ V := (Subtype.image_preimage_coe V U).trans (inter_comm _ _)
    rw [← h1]
    exact (isPathConnected_iff_pathConnectedSpace.2 pI).image continuous_subtype_val
  have hUc : IsPathConnected U := by
    refine hU.isConnected_iff_isPathConnected.1 ⟨hJ.nonempty.mono inter_subset_left, ?_⟩
    exact u_conn hU hV hUV hJ.isConnected.isPreconnected
  exact ⟨isPathConnected_iff_pathConnectedSpace.1 hUc, hz, c1, c2, by rw [add_comm]; exact c3⟩

theorem hstep' {E : Type} [TopologicalSpace E] [LocallyPathConnectedSpace E] {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (hc : ContractibleSpace B) {d s : ℕ}
    (hd : 1 ≤ d) (hI : Sh d 1 (A ∩ B : Set E)) (hX : Sh d s (A ∪ B : Set E)) : Sh d (s + 1) A := by
  let U : Set (A ∪ B : Set E) := Subtype.val ⁻¹' A
  let V : Set (A ∪ B : Set E) := Subtype.val ⁻¹' B
  have : LocallyPathConnectedSpace (A ∪ B : Set E) := (hA.union hB).locallyPathConnectedSpace
  let eU : U ≃ₜ A := ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eV : V ≃ₜ B := ⟨⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, Or.inr x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let eI : (A ∩ B : Set E) ≃ₜ (Subtype.val ⁻¹' U : Set V) :=
    ⟨⟨fun x => ⟨⟨⟨x.1, Or.inl x.2.1⟩, x.2.2⟩, x.2.1⟩, fun x => ⟨x.1.1.1, x.2, x.1.2⟩, fun _ => rfl, fun _ => rfl⟩,
    ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _,
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  have : ContractibleSpace V := eV.contractibleSpace
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => x.2
  exact (hstep (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val) hUV hd (hI.of_he eI.toHomotopyEquiv) hX).of_he eU.toHomotopyEquiv

theorem hsphere {d : ℕ} (hd : 1 ≤ d) : Sh d 1 (TopCat.sphere.{0} d) := by
  have f := fun q => ModuleCat.finrank_singularHomology_sphere (k := ℤ) (M := ModuleCat.of ℤ ℤ) d q
  have a : ∀ q, Module.Free ℤ (HH q (TopCat.sphere.{0} d)) := fun q => ModuleCat.free_singularHomology_sphere (k := ℤ) (M := ModuleCat.of ℤ ℤ) d q
  have b : ∀ q, Module.Finite ℤ (HH q (TopCat.sphere.{0} d)) := fun q => ModuleCat.finite_singularHomology_sphere (k := ℤ) (M := ModuleCat.of ℤ ℤ) d q
  refine ⟨?_, fun k h1 h2 => ?_, a d, b d, ?_⟩
  · have : Nonempty (TopCat.sphere.{0} d) := ⟨TopCat.sphereBasepoint.{0} d⟩
    have h := isPathConnected_sphere (E := EuclideanSpace ℝ (Fin (d + 1))) (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d + 1)) 0 zero_le_one
    have h2 : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := isPathConnected_iff_pathConnectedSpace.1 h
    exact (Homeomorph.ulift (X := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).symm.surjective.pathConnectedSpace (Homeomorph.ulift).symm.continuous
  · have h3 : Module.finrank ℤ (HH k (TopCat.sphere.{0} d)) = 0 := (f k).trans (by rw [ite_eq_right h2, ite_eq_right (by omega)])
    have := a k; have := b k
    have := Module.finrank_zero_iff.1 h3
    exact ModuleCat.isZero_of_subsingleton _
  · refine (f d).trans ?_
    rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
    exact Module.finrank_self ℤ

theorem hmodel {d : ℕ} (hd : 1 ≤ d) {e : ℝ} (he : 0 < e) : Sh d 1 (mA d e) := by
  have h := shrink (mA d e) fun x y t h0 h1 hz => by
    have h2 := sm_sq x h0 h1
    have h3 := hz.1
    have h4 := hz.2
    dsimp only at h3 h4
    exact ⟨by dsimp only; linarith, by dsimp only; linarith⟩
  have hs : (2 * √e) ^ 2 = 4 * e := by rw [mul_pow, Real.sq_sqrt he.le]; ring
  have hp := Real.sqrt_pos.2 he
  have h2 : {y : WW d | ((0 : WW d), y) ∈ mA d e} = {y | √e < ‖y‖ ∧ ‖y‖ < 2 * √e} := by
    ext y
    show (‖y‖ ^ 2 + 2 * ‖(0 : WW d)‖ ^ 2 < 4 * e ∧ ‖(0 : WW d)‖ ^ 2 - ‖y‖ ^ 2 < -e) ↔ (√e < ‖y‖ ∧ ‖y‖ < 2 * √e)
    rw [← sq_lt_sq₀ (norm_nonneg y) (by positivity), ← sq_lt_sq₀ hp.le (norm_nonneg y), hs, Real.sq_sqrt he.le]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h2] at h
  exact ((hsphere hd).of_he Homeomorph.ulift.toHomotopyEquiv).of_he ((shell (r := 3 / 2 * √e) hp.le (by linarith) (by linarith)).symm.trans h.symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- one critical point -/
theorem hhandle {d : ℕ} (hd : 1 ≤ d) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {c δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {z | f z ≤ c + δ}) {p : E} {L : E ≃L[ℝ] WW d × WW d} {ρ : ℝ}
    (hN : Nf f p c L ρ) (hr : ∀ z, c - δ ≤ f z → f z ≤ c + δ → fderiv ℝ f z = 0 → z = p) :
    ∃ e0 > 0, ∀ e, 0 < e → e < e0 → ∀ s, Sh d s {z | f z < c + 2 * e} → Sh d (s + 1) {z | f z < c - e} := by
  refine ⟨min (δ / 4) (ρ / 4), lt_min (by linarith) (by linarith [hN.pos]), fun e he he0 s hs => ?_⟩
  have e1 : 4 * e < δ := by linarith [lt_of_lt_of_le he0 (min_le_left _ _)]
  have e2 : 4 * e < ρ := by linarith [lt_of_lt_of_le he0 (min_le_right _ _)]
  have hm0 : ∀ r, 0 ≤ mu e r := fun r => by unfold mu; positivity
  have hm1 : ∀ z, mu e (nn L p z) ≤ 9 / 8 * e := fun z => by rw [← mu_zero he]; exact mu_anti he (nn_nn L p z)
  have hfm : ContDiff ℝ 1 (fm f L p e) := hf.sub (mu_cd.comp (nn_cd L p))
  have hfar : ∀ z, 3 * e ≤ nn L p z → fm f L p e z = f z := fun z hz => by unfold fm; rw [mu_far hz, sub_zero]
  have hnear : ∀ z, nn L p z < ρ → f z ≤ c + nn L p z / 2 := fun z hz => by
    rw [hN.eq z hz]; unfold nn qq; nlinarith [sq_nonneg ‖(L (z - p)).2‖]
  have hp : fm f L p e p = c - 9 / 8 * e := by
    have h1 : nn L p p = 0 := by unfold nn; rw [sub_self, L.map_zero]; simp
    have h2 : qq L p p = 0 := by unfold qq; rw [sub_self, L.map_zero]; simp
    unfold fm
    rw [hN.eq p (by rw [h1]; exact hN.pos), h1, h2, mu_zero he]; ring
  -- the sets `{f < c + 2e}` and `{f' < c + 2e}` agree
  have hup : {z | fm f L p e z < c + 2 * e} = {z | f z < c + 2 * e} := by
    ext z
    rcases le_total (3 * e) (nn L p z) with h | h
    · show fm f L p e z < _ ↔ _; rw [hfar z h]; rfl
    · have h3 := hnear z (by linarith)
      have h4 := hm0 (nn L p z)
      refine iff_of_true ?_ ?_
      · show f z - mu e (nn L p z) < _; linarith
      · show f z < _; linarith
  -- the band
  have hcl : IsClosed {x | c - 17 / 16 * e ≤ fm f L p e x ∧ fm f L p e x ≤ c + 5 / 2 * e} :=
    (isClosed_le continuous_const hfm.continuous).inter (isClosed_le hfm.continuous continuous_const)
  have hKm : IsCompact {x | c - 17 / 16 * e ≤ fm f L p e x ∧ fm f L p e x ≤ c + 5 / 2 * e} :=
    hK.of_isClosed_subset hcl fun z hz => by
      have h1 := hz.2
      have h2 := hm1 z
      unfold fm at h1
      show f z ≤ _; linarith
  have hrm : ∀ z, c - 17 / 16 * e ≤ fm f L p e z → fm f L p e z ≤ c + 5 / 2 * e → fderiv ℝ (fm f L p e) z ≠ 0 := fun z h1 h2 h3 => by
    have hzp : z = p := by
      rcases lt_or_ge (nn L p z) ρ with h | h
      · exact fm_crit hf hN he h h3
      · have h4 : fm f L p e =ᶠ[𝓝 z] f := by
          filter_upwards [(nn_cd L p).continuous.continuousAt.eventually_const_lt (show 3 * e < nn L p z by linarith)] with w hw
          exact hfar w hw.le
        have h5 := hfar z (by linarith)
        rw [h5] at h1 h2
        exact hr z (by linarith) (by linarith) (h4.fderiv_eq.symm.trans h3)
    rw [hzp, hp] at h1
    linarith
  obtain ⟨E1⟩ := sub_eq hfm (a' := c - 17 / 16 * e) (a := c - 33 / 32 * e) (b := c + 2 * e) (b' := c + 5 / 2 * e) (by linarith) (by linarith) hKm hrm
    (IsLowerSet.Iio (c - e)) (IsLowerSet.Iio (c + 2 * e)) (Iio_subset_Iio (by linarith)) (fun r hr => lt_of_le_of_lt hr (by linarith)) Iio_subset_Iic_self
  have hs2 : Sh d s {z | fm f L p e z < c - e} := Sh.of_he (by rw [← hup] at hs; exact hs) E1
  -- the cover
  let φ : E ≃ₜ WW d × WW d := (Homeomorph.subRight p).trans L.toHomeomorph
  let B : Set E := φ ⁻¹' mV d e
  have hmV : IsOpen (mV d e) := by
    have hc : Continuous (mu e) := mu_cd.continuous
    have h1 : Continuous fun z : WW d × WW d => ‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2 := by fun_prop
    have h2 : Continuous fun z : WW d × WW d => ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - mu e (‖z.2‖ ^ 2 + 2 * ‖z.1‖ ^ 2) := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)
  have hB : ∀ z, z ∈ B ↔ nn L p z < 4 * e ∧ qq L p z - mu e (nn L p z) < -e := fun z => Iff.rfl
  have hcov : {z | f z < c - e} ∪ B = {z | fm f L p e z < c - e} := by
    ext z
    constructor
    · rintro (h | h)
      · have := hm0 (nn L p z); show f z - mu e (nn L p z) < _; have h' : f z < c - e := h; linarith
      · have h1 := (hB z).1 h
        show f z - mu e (nn L p z) < _
        rw [hN.eq z (by linarith [h1.1])]; linarith [h1.2]
    · intro h
      rcases lt_or_ge (nn L p z) (4 * e) with h1 | h1
      · refine Or.inr ((hB z).2 ⟨h1, ?_⟩)
        have h2 : f z - mu e (nn L p z) < c - e := h
        rw [hN.eq z (by linarith)] at h2; linarith
      · refine Or.inl ?_
        have h2 : fm f L p e z < c - e := h
        rwa [hfar z (by linarith)] at h2
  have hint : {z | f z < c - e} ∩ B = φ ⁻¹' mA d e := by
    ext z
    have hA : z ∈ φ ⁻¹' mA d e ↔ nn L p z < 4 * e ∧ qq L p z < -e := Iff.rfl
    rw [hA, mem_inter_iff, hB]
    constructor
    · rintro ⟨h1, h2, -⟩
      have h3 : f z < c - e := h1
      rw [hN.eq z (by linarith)] at h3
      exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1, by linarith [hm0 (nn L p z)]⟩
      show f z < c - e
      rw [hN.eq z (by linarith)]; linarith
  have pre : ∀ T : Set (WW d × WW d), (φ ⁻¹' T) ≃ₜ T := fun T => φ.sets rfl
  refine hstep' (B := B) (isOpen_lt hf.continuous continuous_const) (hmV.preimage φ.continuous) ?_ hd ?_ ?_
  · have := model_contr d he
    exact (pre (mV d e)).contractibleSpace
  · rw [hint]; exact (hmodel hd he).of_he (pre (mA d e)).symm.toHomotopyEquiv
  · rw [hcov]; exact hs2

/-- no critical point between two levels -/
theorem hregu {d s : ℕ} {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a b top : ℝ} (hK : IsCompact {z | f z ≤ top}) (hab : a < b) (hb : b < top)
    (hr : ∀ z, fderiv ℝ f z = 0 → a ≤ f z → f z ≤ b → False) (hs : Sh d s {z | f z < b}) : Sh d s {z | f z < a} := by
  have hZ : IsCompact (f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0})) :=
    (hK.inter_right (isClosed_eq (hf.continuous_fderiv one_ne_zero) continuous_const)).image hf.continuous
  have ho := hZ.isClosed.isOpen_compl
  have ha0 : a ∈ (f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0}))ᶜ := by rintro ⟨z, ⟨-, h1⟩, h2⟩; exact hr z h1 h2.ge (h2.le.trans hab.le)
  have hb0 : b ∈ (f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0}))ᶜ := by rintro ⟨z, ⟨-, h1⟩, h2⟩; exact hr z h1 (hab.le.trans h2.ge) h2.le
  obtain ⟨η1, h1, h1'⟩ := Metric.isOpen_iff.1 ho a ha0
  obtain ⟨η2, h2, h2'⟩ := Metric.isOpen_iff.1 ho b hb0
  have hb2 : b < min (b + η2) top := lt_min (by linarith) hb
  have hKm : IsCompact {x | a - η1 / 2 ≤ f x ∧ f x ≤ (b + min (b + η2) top) / 2} :=
    hK.of_isClosed_subset ((isClosed_le continuous_const hf.continuous).inter (isClosed_le hf.continuous continuous_const)) fun z hz => by
      have h3 := hz.2
      have h4 := min_le_right (b + η2) top
      show f z ≤ top; linarith
  obtain ⟨E1⟩ := sub_eq hf (a' := a - η1 / 2) (a := a - η1 / 4) (b := b) (b' := (b + min (b + η2) top) / 2) (by linarith) (by linarith) hKm
    (fun z h3 h4 h5 => by
      have h6 := min_le_right (b + η2) top
      have h7 := min_le_left (b + η2) top
      have hz : f z ∈ f '' ({z | f z ≤ top} ∩ {z | fderiv ℝ f z = 0}) := ⟨z, ⟨by show f z ≤ top; linarith, h5⟩, rfl⟩
      by_cases h8 : a ≤ f z
      · by_cases h9 : f z ≤ b
        · exact hr z h5 h8 h9
        · refine h2' (Metric.mem_ball.2 ?_) hz
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · refine h1' (Metric.mem_ball.2 ?_) hz
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    (IsLowerSet.Iio a) (IsLowerSet.Iio b) (Iio_subset_Iio hab.le) (fun r hr => lt_of_le_of_lt hr (by linarith)) Iio_subset_Iic_self
  exact hs.of_he E1

/-- all critical points between two levels -/
theorem hpass {d : ℕ} (hd : 1 ≤ d) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {a top : ℝ} (hK : IsCompact {z | f z ≤ top}) (C : Finset E)
    (hN : ∀ p ∈ C, ∃ (L : E ≃L[ℝ] WW d × WW d) (ρ : ℝ), Nf f p (f p) L ρ) (hi : Set.InjOn f C) :
    ∀ (m : ℕ) (b : ℝ), a < b → b < top → (∀ z, fderiv ℝ f z = 0 → f z ≤ b → a ≤ f z → a < f z ∧ f z < b ∧ z ∈ C) → (C.filter fun p => f p < b ∧ a < f p).card = m →
      ∀ s, Sh d s {z | f z < b} → Sh d (s + m) {z | f z < a} := by
  classical
  intro m
  induction m with
  | zero =>
    intro b hab hb hr hm s hs
    refine hregu hf hK hab hb (fun z h1 h2 h3 => ?_) hs
    obtain ⟨h4, h5, h6⟩ := hr z h1 h3 h2
    have : z ∈ C.filter fun p => f p < b ∧ a < f p := Finset.mem_filter.2 ⟨h6, h5, h4⟩
    rw [Finset.card_eq_zero.1 hm] at this
    exact absurd this (Finset.notMem_empty z)
  | succ m ih =>
    intro b hab hb hr hm s hs
    obtain ⟨p, hp, hmax⟩ := (C.filter fun p => f p < b ∧ a < f p).exists_max_image f (Finset.card_pos.1 (by omega))
    obtain ⟨hpC, hpb, hpa⟩ := Finset.mem_filter.1 hp
    obtain ⟨L, ρ, hL⟩ := hN p hpC
    have T : ∀ k r : ℝ, f p < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), f p + k * t < r := fun k r h => by
      have hc : Continuous fun t : ℝ => f p + k * t := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt_const (by simpa using h))
    have T' : ∀ r : ℝ, r < f p → ∀ᶠ t in 𝓝[>] (0 : ℝ), r < f p - t := fun r h => by
      have hc : Continuous fun t : ℝ => f p - t := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_const_lt (by simpa using h))
    have hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q ∈ C, f q < f p → f q < f p - t :=
      (Filter.eventually_all_finset C).2 fun q _ => by
        by_cases h : f q < f p
        · filter_upwards [T' _ h] with t ht _ using ht
        · exact Filter.Eventually.of_forall fun t h1 => absurd h1 h
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨δ, hδ, d1, d2, d3⟩ := (hpos.and ((T 1 b hpb).and ((T' a hpa).and hC))).exists
    rw [one_mul] at d1
    have uniq : ∀ z, f p - δ ≤ f z → f z ≤ b → fderiv ℝ f z = 0 → z = p := fun z h1 h2 h3 => by
      obtain ⟨h4, h5, h6⟩ := hr z h3 h2 (by linarith)
      have h7 := hmax z (Finset.mem_filter.2 ⟨h6, h5, h4⟩)
      rcases h7.lt_or_eq with h8 | h8
      · linarith [d3 z h6 h8]
      · exact hi h6 hpC h8
    obtain ⟨e0, he0, hh⟩ := hhandle hd hf hδ (hK.of_isClosed_subset (isClosed_le hf.continuous continuous_const) fun z (hz : f z ≤ f p + δ) => show f z ≤ top by linarith) hL
      fun z h1 h2 h3 => uniq z h1 (by linarith) h3
    obtain ⟨e, he, e1, e2, e3, e4⟩ := (hpos.and ((T 2 b hpb).and ((T' a hpa).and (hC.and (Iio_mem_nhds he0 |> nhdsWithin_le_nhds))))).exists
    have s1 : Sh d s {z | f z < f p + 2 * e} := hregu hf hK e1 hb (fun z h1 h2 h3 => by
      have := uniq z (by linarith) h3 h1
      rw [this] at h2; linarith) hs
    have s2 := ih (f p - e) e2 (by linarith) (fun z h1 h2 h3 => by
      obtain ⟨h4, h5, h6⟩ := hr z h1 (by linarith) h3
      exact ⟨h4, e3 z h6 (by linarith), h6⟩) (by
      have : (C.filter fun q => f q < f p - e ∧ a < f q) = (C.filter fun q => f q < b ∧ a < f q).erase p := by
        ext q
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨fun h4 => by rw [h4] at h2; linarith, h1, by linarith, h3⟩
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨h2, e3 q h2 (lt_of_le_of_ne (hmax q (Finset.mem_filter.2 ⟨h2, h3, h4⟩)) fun h => h1 (hi h2 hpC h)), h4⟩
      rw [this, Finset.card_erase_of_mem hp, hm]; rfl) (s + 1) (hh e he e4 s s1)
    rwa [show s + (m + 1) = s + 1 + m by omega]

theorem hmod {n d : ℕ} (D : Dt n) (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (F0 : D.F 0 = 0) (hr : ∀ z, -(2 * ε) ≤ D.F z → D.F z ≤ 2 * ε → fderiv ℝ D.F z = 0 → z = 0)
    {f : (Fin n → ℂ) → ℝ} {C : Finset (Fin n → ℂ)} (M : Mod D ε d f C) :
    Sh d C.card {z : Fin n → ℂ // MvPolynomial.eval z D.g = 1} := by
  classical
  have cF := D.F_cd
  have hr0 : ∀ z, -(2 * ε) ≤ D.F z → D.F z ≤ 2 * ε → D.F z ≠ 0 → fderiv ℝ D.F z ≠ 0 := fun z h1 h2 h3 h4 => h3 (by rw [hr z h1 h2 h4, F0])
  have bd : ∀ u v : ℝ, IsCompact {x | u ≤ D.F x ∧ D.F x ≤ v} := fun u v =>
    (D.F_compact v).of_isClosed_subset ((isClosed_le continuous_const cF.continuous).inter (isClosed_le cF.continuous continuous_const)) fun z hz => hz.2
  have hup : {z | f z < ε} = {z | D.F z < ε} := by
    ext z
    by_cases h : f z = D.F z
    · show f z < ε ↔ _; rw [h]; rfl
    · exact iff_of_true (abs_lt.1 (M.out z h).2).2 (abs_lt.1 (M.out z h).1).2
  have hlo : {z | f z < -ε} = {z | D.F z < -ε} := by
    ext z
    by_cases h : f z = D.F z
    · show f z < -ε ↔ _; rw [h]; rfl
    · exact iff_of_false (fun h2 => by have h3 := (abs_lt.1 (M.out z h).2).1; have h2 : f z < -ε := h2; linarith)
        (fun h2 => by have h3 := (abs_lt.1 (M.out z h).1).1; have h2 : D.F z < -ε := h2; linarith)
  have hKf : IsCompact {z | f z ≤ 2 * ε} := (D.F_compact (2 * ε)).of_isClosed_subset (isClosed_le M.cd.continuous continuous_const) fun z (hz : f z ≤ 2 * ε) => by
    show D.F z ≤ 2 * ε
    by_cases h : f z = D.F z
    · rwa [← h]
    · linarith [(abs_lt.1 (M.out z h).1).2]
  have s0 : Sh d 0 {z | f z < ε} := by
    rw [hup]
    obtain ⟨E1⟩ := sub_eq cF (a' := ε / 4) (a := ε / 2) (b := ε) (b' := 2 * ε) (by linarith) (by linarith) (bd _ _) (fun z h1 h2 => hr0 z (by linarith) h2 (by linarith))
      (IsLowerSet.Iic (ε / 2)) (IsLowerSet.Iio ε) (fun r (hr : r ≤ ε / 2) => show r < ε by linarith) le_rfl Iio_subset_Iic_self
    have : ContractibleSpace (D.F ⁻¹' Iic (ε / 2)) := D.top_contr (by linarith)
    exact (Sh.contr (by omega) (D.F ⁻¹' Iic (ε / 2))).of_he E1.symm
  have hcard : (C.filter fun p => f p < ε ∧ -ε < f p) = C := Finset.filter_true_of_mem fun p hp => ⟨(abs_lt.1 (M.val p hp)).2, (abs_lt.1 (M.val p hp)).1⟩
  have s1 := hpass hd M.cd hKf C M.nf M.inj C.card ε (show -ε < ε by linarith) (by linarith) (fun z h1 h2 h3 => by
    obtain ⟨h4, h5⟩ := M.crit z h1 (abs_le.2 ⟨h3, h2⟩)
    exact ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2, h5⟩) (by rw [hcard]) 0 s0
  rw [hlo, zero_add] at s1
  obtain ⟨E2⟩ := sub_eq cF (a' := -(7 / 4 * ε)) (a := -(3 / 2 * ε)) (b := -ε) (b' := -(ε / 2)) (by linarith) (by linarith) (bd _ _) (fun z h1 h2 => hr0 z (by linarith) (by linarith) (by linarith))
      (IsLowerSet.Iio (-ε)) (IsLowerSet.Iic (-ε)) Iio_subset_Iic_self (fun r (hr : r ≤ -(3 / 2 * ε)) => show r < -ε by linarith) le_rfl
  have s2 : Sh d C.card {z | D.F z ≤ -ε} := Sh.of_he s1 E2.symm
  obtain ⟨E3⟩ := D.level_eq hε fun z h1 h2 => hr0 z h1 (by linarith) h2.ne
  exact s2.of_he E3

theorem hlevel {d : ℕ} (D : Dt (d + 1)) (hd : 1 ≤ d) :
    Sh d (Module.finrank ℂ (MvPolynomial (Fin (d + 1)) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i D.g))) {z : Fin (d + 1) → ℂ // eval z D.g = 1} := by
  have F0 : D.F 0 = 0 := by
    have hR : D.R 0 = 0 := by unfold Dt.R; simp [fun i => (D.k_pos i).ne']
    have h2 := eval_dl D.hg 0 (0 : Fin (d + 1) → ℂ)
    rw [dl_zero D.ha, zero_pow (by have := D.hN; omega), zero_mul] at h2
    rw [D.F_low (by rw [hR]; exact zero_le_one), h2]; rfl
  obtain ⟨ε0, e0, -, hr0⟩ := D.eps_ex
  have hr : ∀ z, -(2 * (ε0 / 2)) ≤ D.F z → D.F z ≤ 2 * (ε0 / 2) → fderiv ℝ D.F z = 0 → z = 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hr0
  obtain ⟨τ, hτ, hex⟩ := exist_mod D (half_pos e0) F0 hr
  obtain ⟨u, hu, hN⟩ := sard D.g hτ
  have hf : Module.Finite ℂ (MvPolynomial (Fin (d + 1)) ℂ ⧸ Ideal.span (Set.range fun i => pderiv i D.g)) := (RingTheory.hasFiniteMilnorNumber_iff_finite _ D.g).mp (hfin D)
  obtain ⟨f1, f2⟩ := fin_eq (a := D.a) (θ := fun i => pderiv i D.g) (e := fun i => D.N - D.a i) (fun i => by have := D.haN i; omega) (fun i => D.hg.pderiv_nat i) u (rels D)
  have hder : ∀ i j, pderiv j (pderiv i D.g - C (u i)) = pderiv j (pderiv i D.g) := fun i j => by rw [map_sub, pderiv_C, sub_zero]
  have hz : ∀ z i, eval z (pderiv i D.g - C (u i)) = 0 ↔ eval z (pderiv i D.g) = u i := fun z i => by rw [map_sub, eval_C, sub_eq_zero]
  obtain ⟨S, hS, hc⟩ := card_pts (fun i => pderiv i D.g - C (u i)) fun z h v hv => hN z (fun i => (hz z i).1 (h i)) v fun i => by simpa only [hder] using hv i
  have hS' : ∀ z, z ∈ S ↔ ∀ i, eval z (pderiv i D.g) = u i := fun z => (hS z).trans (forall_congr' fun i => hz z i)
  obtain ⟨f, M⟩ := hex u hu S hS' fun p hp => hN p ((hS' p).1 hp)
  have w := hmod D hd (half_pos e0) F0 hr M
  rwa [hc, f2] at w

end WLevel
end
end
