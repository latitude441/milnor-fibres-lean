/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.CardWXNeZero
public import Library.MilnorTools.FlatIffMemMeets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The characteristic polynomial at `-t` and the numbers of regions

HAND PROOF of `unitProof_HKZALL`: `(-1)^(dim Y) χ(A^Y, -t) = ∑_(X ⊆ Y) χ(A^X, t) r((A^Y)_X)` for each flat `Y` of the reflection arrangement and each integer `t`. Here `A^Y` is the arrangement on `Y`, `(A^Y)_X` the part of the hyperplanes that contain `X`, and `r` the number of regions.
1. (`flat_localization_iff`, `flat_restriction_iff`) The flats of the arrangement of the hyperplanes that contain `Y` are the flats that contain `Y`. The flats of the arrangement on `Y` are the flats in `Y`.
2. (`convolution`) Let `ζ` be the matrix of the order of the flats and `μ` the matrix of its Möbius function. The recursion of `μ` says `μζ = 1`, so `ζμ = 1` as the matrices are finite and square. Let `a_X = μ(U, X) s^(dim X)` and `b_X = t^(dim X)`. By step 1, `χ(K_Y, s) = (aζ)_Y` and `χ(K^Y, t) = (μb)_Y`. So `∑_Y χ(K_Y, s) χ(K^Y, t) = a ζ μ b = a b = χ(K, st)`. This is the identity of Kung.
3. (`localized_flat_iff`, `restricted_chi`, `region_count_eq`) The hyperplanes of the reflections are the kernels of the roots. So the flats, the Möbius function, the polynomials and the regions of the reflection arrangement are those of the abstract arrangement of the root forms.
4. (`compose`) Put `s = -1` in step 2. The theorem of Zaslavsky (`unitProof_ZASLP`) says `r(K) = (-1)^(dim) χ(K, -1)`. This gives the equation.

FIDELITY. This is a support file. It states no numbered result of the paper. The identity is known in the literature (Kung, Zaslavsky, Douvropoulos and Josuat-Vergès); here it is proved for each finite Coxeter system, with no cited hypothesis.
-/

namespace HKZC

def UNIT_HKZALL : Prop := P1FLM.HKZ

end HKZC

namespace HXHKZALLAux

section

open HKZC

open scoped Matrix

variable {E ι : Type} [AddCommGroup E] [Module ℝ E]
  {U X Y : Submodule ℝ E} {H : ι → Module.Dual ℝ E} {S : Set ι}

private theorem flat_le_ambient (h : IsFlatA U H S X) : X ≤ U := by
  obtain ⟨T, _, rfl⟩ := h
  exact inf_le_left

private theorem flat_localization_iff (hYU : Y ≤ U) :
    IsFlatA U H (S ∩ loc H Y) X ↔ IsFlatA U H S X ∧ Y ≤ X := by
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun i hi => (hT i hi).1, rfl⟩, le_inf hYU ?_⟩
    exact le_iInf₂_iff.mpr fun i hi => (hT i hi).2
  · rintro ⟨⟨T, hT, rfl⟩, hYX⟩
    refine ⟨T, fun i hi => ⟨hT i hi, ?_⟩, rfl⟩
    exact hYX.trans (inf_le_right.trans (iInf₂_le i hi))

private theorem flat_restriction_iff (hY : IsFlatA U H S Y) :
    IsFlatA Y H S X ↔ IsFlatA U H S X ∧ X ≤ Y := by
  classical
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, inf_le_left⟩
    obtain ⟨R, hR, rfl⟩ := hY
    refine ⟨R ∪ T, ?_, by rw [Finset.iInf_union, inf_assoc]⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (hR i) (hT i)
  · rintro ⟨⟨T, hT, rfl⟩, hXY⟩
    refine ⟨T, hT, le_antisymm (le_inf hXY inf_le_right) ?_⟩
    exact inf_le_inf (flat_le_ambient hY) le_rfl

private theorem finite_flats [Fintype ι] :
    {X : Submodule ℝ E | IsFlatA U H S X}.Finite := by
  classical
  refine (Set.finite_range (fun T : Finset ι => U ⊓ ⨅ i ∈ T, LinearMap.ker (H i))).subset ?_
  rintro X ⟨T, _, hX⟩
  exact ⟨T, hX.symm⟩

private theorem finsum_on_subtype {α : Type*} {p q : α → Prop}
    [Fintype (Subtype p)] [DecidablePred q] (f : α → ℤ) (h : ∀ x, q x → p x) :
    (∑ᶠ (x : α) (_ : q x), f x) = ∑ x : Subtype p, if q x.1 then f x.1 else 0 := by
  classical
  rw [← finsum_eq_sum_of_fintype,
    finsum_subtype_eq_finsum_cond (f := fun x => if q x then f x else 0) p]
  apply finsum_congr
  intro x
  simp only [finsum_eq_if]
  by_cases hx : q x
  · simp [hx, h x hx]
  · simp [hx]

/-- Kung's convolution from the finite matrices of the flat order and its Möbius function. -/
theorem convolution [Fintype ι]
    {μ : Submodule ℝ E → Submodule ℝ E → ℤ} (hμ : IsMobA U H S μ) (s t : ℤ) :
    chiA U H S μ (s * t) =
      ∑ᶠ (Y : Submodule ℝ E) (_ : IsFlatA U H S Y),
        chiA U H (S ∩ loc H Y) μ s * chiA Y H S μ t := by
  classical
  let Flats := {X : Submodule ℝ E // IsFlatA U H S X}
  let _ : Fintype Flats := (finite_flats (U := U) (H := H) (S := S)).fintype
  let zeta : Matrix Flats Flats ℤ := fun X Y => if Y.1 ≤ X.1 then 1 else 0
  let mobius : Matrix Flats Flats ℤ := fun X Y => if Y.1 ≤ X.1 then μ X.1 Y.1 else 0
  let a : Flats → ℤ := fun X => μ U X.1 * s ^ Module.finrank ℝ X.1
  let b : Flats → ℤ := fun X => t ^ Module.finrank ℝ X.1
  have hMZ : mobius * zeta = 1 := by
    apply Matrix.ext
    intro X Y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm (W : Flats) :
        mobius X W * zeta W Y =
          if IsFlatA U H S W.1 ∧ Y.1 ≤ W.1 ∧ W.1 ≤ X.1 then μ X.1 W.1 else 0 := by
      by_cases hWX : W ≤ X <;> by_cases hYW : Y ≤ W <;>
        simp [mobius, zeta, W.2, hWX, hYW]
    simp_rw [hterm]
    by_cases hXY : X = Y
    · subst Y
      have hdiag (W : Flats) :
          (IsFlatA U H S W.1 ∧ X.1 ≤ W.1 ∧ W.1 ≤ X.1) ↔ W = X := by
        constructor
        · exact fun h => Subtype.ext (le_antisymm h.2.2 h.2.1)
        · intro h
          subst W
          exact ⟨X.2, le_rfl, le_rfl⟩
      simp_rw [hdiag]
      simpa only [Fintype.sum_ite_eq', ite_true] using hμ.1 _ X.2
    · rw [ite_eq_right hXY]
      by_cases hYX : Y.1 ≤ X.1
      · have hne : Y.1 ≠ X.1 := fun h => hXY (Subtype.ext h.symm)
        have hrec := hμ.2 X.1 Y.1 X.2 Y.2 hYX hne
        rw [finsum_on_subtype (p := IsFlatA U H S)
          (q := fun W => IsFlatA U H S W ∧ Y.1 ≤ W ∧ W ≤ X.1) _ (fun _ h => h.1)] at hrec
        exact hrec
      · exact Finset.sum_eq_zero fun W _ => ite_eq_right fun h => hYX (h.2.1.trans h.2.2)
  have hZM : zeta * mobius = 1 := mul_eq_one_comm.mp hMZ
  have hloc (Y : Flats) : chiA U H (S ∩ loc H Y.1) μ s = (a ᵥ* zeta) Y := by
    unfold chiA
    have hY := flat_le_ambient Y.2
    rw [finsum_on_subtype (p := IsFlatA U H S) (q := IsFlatA U H (S ∩ loc H Y.1)) _
      (fun _ h => ((flat_localization_iff hY).mp h).1)]
    change (∑ W : Flats, if IsFlatA U H (S ∩ loc H Y.1) W.1 then a W else 0) =
      ∑ W : Flats, a W * zeta W Y
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [flat_localization_iff hY]
    by_cases h : Y ≤ W <;> simp [zeta, W.2, h]
  have hres (Y : Flats) : chiA Y.1 H S μ t = (mobius *ᵥ b) Y := by
    unfold chiA
    rw [finsum_on_subtype (p := IsFlatA U H S) (q := IsFlatA Y.1 H S) _
      (fun _ h => ((flat_restriction_iff Y.2).mp h).1)]
    change (∑ W : Flats, if IsFlatA Y.1 H S W.1 then μ Y.1 W.1 * b W else 0) =
      ∑ W : Flats, mobius Y W * b W
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [flat_restriction_iff Y.2]
    by_cases h : W ≤ Y <;> simp [mobius, W.2, h]
  calc
    chiA U H S μ (s * t) = a ⬝ᵥ b := by
      unfold chiA dotProduct
      rw [finsum_on_subtype (p := IsFlatA U H S) (q := IsFlatA U H S) _ (fun _ h => h)]
      refine Finset.sum_congr rfl fun W _ => ?_
      simp only [W.2, ite_true, a, b, mul_pow, mul_assoc]
    _ = (a ᵥ* zeta) ⬝ᵥ (mobius *ᵥ b) := by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hZM, Matrix.one_mulVec]
    _ = _ := by
      unfold dotProduct
      rw [finsum_on_subtype (p := IsFlatA U H S) (q := IsFlatA U H S) _ (fun _ h => h)]
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [ite_eq_left Y.2, hloc Y, hres Y]

end

theorem kung : HKZC.KUNG := by
  intro E ι _ _ _ _ U H S μ hμ s t
  exact HXHKZALLAux.convolution hμ s t

section

open HKZC

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

local notation "forms[" M ", " cs "]" =>
  (fun β : ↥(F16.roots cs) => F16.CoxeterMatrix.geometricForm M (Subtype.val β))

private theorem roots_finite [Finite B] [Finite W] (cs : CoxeterSystem M W) :
    (F16.roots cs).Finite := by
  have hrange : F16.roots cs = Set.range (fun p : W × B =>
      F16.CoxeterSystem.geometricRepresentation cs p.1 (F16.simpleRoot p.2)) := by
    ext β
    constructor
    · rintro ⟨w, i, hβ⟩
      exact ⟨(w, i), hβ⟩
    · rintro ⟨⟨w, i⟩, hβ⟩
      exact ⟨w, i, hβ⟩
  rw [hrange]
  exact Set.finite_range _

private theorem conj_fixed_eq_kernel (cs : CoxeterSystem M W) (w : W) (i : B) :
    PRINTBR.fixSp cs (w * cs.simple i * w⁻¹) =
      LinearMap.ker (F16.CoxeterMatrix.geometricForm M
        (F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i))) := by
  let β := F16.CoxeterSystem.geometricRepresentation cs w (F16.simpleRoot i)
  have hβ : β ≠ 0 := F16.Glue.root_ne_zero cs ⟨w, i, rfl⟩
  ext v
  simp only [PRINTBR.fixSp, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  rw [F16.Glue.geometricRepresentation_conj_apply]
  change v - (2 * F16.CoxeterMatrix.geometricForm M β v) • β = v ↔
    F16.CoxeterMatrix.geometricForm M β v = 0
  constructor
  · intro hv
    have hsmul : (2 * F16.CoxeterMatrix.geometricForm M β v) • β = 0 :=
      add_left_cancel ((sub_eq_iff_eq_add.mp hv).symm.trans (add_zero v).symm)
    exact (mul_eq_zero.mp ((smul_eq_zero_iff_left hβ).mp hsmul)).resolve_left (by norm_num)
  · intro hv
    simp [hv]

private theorem root_of_reflection (cs : CoxeterSystem M W) {w : W} (hw : cs.IsReflection w) :
    ∃ β : ↥(F16.roots cs), PRINTBR.fixSp cs w = LinearMap.ker (forms[M, cs] β) := by
  obtain ⟨u, i, rfl⟩ := hw
  exact ⟨⟨_, u, i, rfl⟩, conj_fixed_eq_kernel cs u i⟩

private theorem reflection_of_root (cs : CoxeterSystem M W) (β : ↥(F16.roots cs)) :
    ∃ w, cs.IsReflection w ∧ PRINTBR.fixSp cs w = LinearMap.ker (forms[M, cs] β) := by
  obtain ⟨β, hβ⟩ := β
  obtain ⟨w, i, rfl⟩ := hβ
  exact ⟨w * cs.simple i * w⁻¹, ⟨w, i, rfl⟩, conj_fixed_eq_kernel cs w i⟩

private theorem localized_flat_iff [Fintype W] (cs : CoxeterSystem M W)
    [Fintype ↥(F16.roots cs)] {L U Z : Submodule ℝ (B →₀ ℝ)}
    (hU : P2T1.IsFlat cs U) (hLU : L ≤ U) :
    IsFlatA U forms[M, cs] (loc forms[M, cs] L) Z ↔ P2T1.IsFlat cs Z ∧ Z ≤ U ∧ L ≤ Z := by
  classical
  constructor
  · rintro ⟨T, hT, hZ⟩
    have hZU : Z ≤ U := by
      rw [hZ]
      exact inf_le_left
    have hLZ : L ≤ Z := by
      rw [hZ]
      exact le_inf hLU (le_iInf fun β => le_iInf fun hβ => hT β hβ)
    obtain ⟨A, hA, hUeq⟩ := hU
    let D : Finset W := Finset.univ.filter fun w =>
      cs.IsReflection w ∧ ∃ β ∈ T, PRINTBR.fixSp cs w = LinearMap.ker (forms[M, cs] β)
    refine ⟨⟨A ∪ D, ?_, ?_⟩, hZU, hLZ⟩
    · intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hA w hw
      · exact (Finset.mem_filter.mp hw).2.1
    · rw [hZ, hUeq]
      ext v
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_union]
      constructor
      · rintro ⟨hvA, hvT⟩ w (hw | hw)
        · exact hvA w hw
        · obtain ⟨β, hβ, hker⟩ := (Finset.mem_filter.mp hw).2.2
          rw [hker]
          exact hvT β hβ
      · intro hv
        refine ⟨fun w hw => hv w (Or.inl hw), ?_⟩
        intro β hβ
        obtain ⟨w, hw, hker⟩ := reflection_of_root cs β
        rw [← hker]
        exact hv w (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, β, hβ, hker⟩))
  · rintro ⟨⟨A, hA, hZ⟩, hZU, hLZ⟩
    let T : Finset ↥(F16.roots cs) := Finset.univ.filter fun β =>
      Z ≤ LinearMap.ker (forms[M, cs] β)
    refine ⟨T, fun β hβ => hLZ.trans (Finset.mem_filter.mp hβ).2, ?_⟩
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_iInf]
    constructor
    · intro hv
      exact ⟨hZU hv, fun β hβ => (Finset.mem_filter.mp hβ).2 hv⟩
    · rintro ⟨_, hvT⟩
      rw [hZ]
      simp only [Submodule.mem_iInf]
      intro w hw
      obtain ⟨β, hker⟩ := root_of_reflection cs (hA w hw)
      have hZker : Z ≤ LinearMap.ker (forms[M, cs] β) := by
        rw [← hker, hZ]
        exact (iInf_le _ w).trans (iInf_le _ hw)
      rw [hker]
      exact hvT β (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZker⟩)

private theorem loc_bot (cs : CoxeterSystem M W) :
    loc forms[M, cs] (⊥ : Submodule ℝ (B →₀ ℝ)) = Set.univ := by
  ext β
  simp [loc]

private theorem restricted_flat_set_eq [Fintype W] (cs : CoxeterSystem M W)
    [Fintype ↥(F16.roots cs)] {U : Submodule ℝ (B →₀ ℝ)} (hU : P2T1.IsFlat cs U) :
    {Z | IsFlatA U forms[M, cs] Set.univ Z} = {Z | P2T1.IsFlat cs Z ∧ Z ≤ U} := by
  ext Z
  simpa only [Set.mem_ofPred_eq, loc_bot, bot_le, and_true] using
    (localized_flat_iff cs (Z := Z) hU (bot_le : (⊥ : Submodule ℝ (B →₀ ℝ)) ≤ U))

private theorem localized_mobius [Fintype W] (cs : CoxeterSystem M W) [Fintype ↥(F16.roots cs)]
    {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ}
    {L U : Submodule ℝ (B →₀ ℝ)} (hμ : P2T1.IsMobius cs μ) (hU : P2T1.IsFlat cs U)
    (hLU : L ≤ U) : IsMobA U forms[M, cs] (loc forms[M, cs] L) μ := by
  have hflat {Z} := localized_flat_iff cs (Z := Z) hU hLU
  refine ⟨fun X hX => hμ.1 X (hflat.mp hX).1, ?_⟩
  intro X Y hX hY hYX hne
  obtain ⟨hXflat, hXU, _⟩ := hflat.mp hX
  obtain ⟨hYflat, _, hLY⟩ := hflat.mp hY
  have hinterval :
      {Z | IsFlatA U forms[M, cs] (loc forms[M, cs] L) Z ∧ Y ≤ Z ∧ Z ≤ X} =
        {Z | P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X} := by
    ext Z
    simp only [Set.mem_ofPred_eq, hflat]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.2.trans hXU, hLY.trans h.2.1⟩, h.2⟩⟩
  exact (finsum_mem_congr hinterval (fun _ _ => rfl)).trans
    (hμ.2 X Y hXflat hYflat hYX hne)

private theorem restricted_chi [Fintype W] (cs : CoxeterSystem M W)
    [Fintype ↥(F16.roots cs)]
    (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    {U : Submodule ℝ (B →₀ ℝ)} (hU : P2T1.IsFlat cs U) (t : ℤ) :
    chiA U forms[M, cs] Set.univ μ t = P2T1.chiX cs μ U t := by
  unfold chiA P2T1.chiX
  exact finsum_mem_congr (restricted_flat_set_eq cs hU) (fun _ _ => rfl)

private theorem cuts_iff (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ))
    (β : ↥(F16.roots cs)) :
    CutsA Y forms[M, cs] (loc forms[M, cs] X) β ↔ P1FLM.CutsXY cs X Y β.val := by
  have hker (U : Submodule ℝ (B →₀ ℝ)) :
      U ≤ LinearMap.ker (forms[M, cs] β) ↔
        ∀ v ∈ U, F16.CoxeterMatrix.geometricForm M β.val v = 0 := by
    constructor
    · intro h v hv
      exact LinearMap.mem_ker.mp (h hv)
    · intro h v hv
      exact LinearMap.mem_ker.mpr (h v hv)
  change (X ≤ LinearMap.ker (forms[M, cs] β) ∧ ¬ Y ≤ LinearMap.ker (forms[M, cs] β)) ↔ _
  simp only [hker, P1FLM.CutsXY, β.property, true_and]

private theorem region_count_eq (cs : CoxeterSystem M W) (X Y : Submodule ℝ (B →₀ ℝ)) :
    rA Y forms[M, cs] (loc forms[M, cs] X) = P1FLM.rXY cs X Y := by
  classical
  unfold rA P1FLM.rXY
  symm
  refine Set.ncard_congr (fun σ _ β => σ β.val) ?_ ?_ ?_
  · rintro σ ⟨y, hy, hoff, hσ⟩
    refine ⟨y, hy, fun β hβ => hoff β.val ((cuts_iff cs X Y β).mp hβ), ?_⟩
    intro β
    simpa only [cuts_iff cs X Y β] using hσ β.val
  · intro σ τ hσ hτ heq
    obtain ⟨_, _, _, hσ⟩ := hσ
    obtain ⟨_, _, _, hτ⟩ := hτ
    funext β
    by_cases hβ : β ∈ F16.roots cs
    · exact congrFun heq ⟨β, hβ⟩
    · have hncut : ¬ P1FLM.CutsXY cs X Y β := fun h => hβ h.1
      simp only [hσ β, hτ β, hncut, ite_false]
  · rintro τ ⟨y, hy, hoff, hτ⟩
    let σ (β : B →₀ ℝ) : SignType :=
      if P1FLM.CutsXY cs X Y β then SignType.sign (F16.CoxeterMatrix.geometricForm M β y) else 0
    have hσ : σ ∈ P1FLM.regionSignsXY cs X Y := by
      refine ⟨y, hy, ?_, fun _ => rfl⟩
      intro β hβ
      exact hoff ⟨β, hβ.1⟩ ((cuts_iff cs X Y ⟨β, hβ.1⟩).mpr hβ)
    refine ⟨σ, hσ, ?_⟩
    funext β
    simpa only [σ, cuts_iff cs X Y β] using (hτ β).symm

end

theorem compose : HKZC.UNIT_HKZC := by
  classical
  intro hKung hZasl B W _ _ _ _ _ M cs μ hμ Y hY t
  let rootFintype : Fintype ↥(F16.roots cs) := (HXHKZALLAux.roots_finite cs).fintype
  let H : ↥(F16.roots cs) → Module.Dual ℝ (B →₀ ℝ) :=
    fun β => F16.CoxeterMatrix.geometricForm M β.val
  have hMY : HKZC.IsMobA Y H Set.univ μ := by
    simpa only [HXHKZALLAux.loc_bot] using
      (HXHKZALLAux.localized_mobius cs hμ hY (bot_le : (⊥ : Submodule ℝ (B →₀ ℝ)) ≤ Y))
  have hK := hKung (B →₀ ℝ) ↥(F16.roots cs) Y H Set.univ μ hMY (-1) t
  simp only [neg_one_mul, Set.univ_inter] at hK
  rw [← HXHKZALLAux.restricted_chi cs μ hY, hK]
  have hmul := mul_finsum_mem (s := {X | HKZC.IsFlatA Y H Set.univ X})
    (fun X => HKZC.chiA Y H (HKZC.loc H X) μ (-1) * HKZC.chiA X H Set.univ μ t)
    ((-1 : ℤ) ^ Module.finrank ℝ Y)
  refine hmul.trans (finsum_mem_congr (HXHKZALLAux.restricted_flat_set_eq cs hY) ?_)
  intro X hX
  have hZ := hZasl (B →₀ ℝ) ↥(F16.roots cs) Y H (HKZC.loc H X) μ
    (HXHKZALLAux.localized_mobius cs hμ hY hX.2)
  rw [HXHKZALLAux.restricted_chi cs μ hX.1, ← mul_assoc, ← hZ, HXHKZALLAux.region_count_eq cs X Y]
  exact mul_comm _ _

end HXHKZALLAux

theorem HKZC.unitProof_HKZALL : HKZC.UNIT_HKZALL := by
  exact HXHKZALLAux.compose HXHKZALLAux.kung HKZC.unitProof_ZASLP
