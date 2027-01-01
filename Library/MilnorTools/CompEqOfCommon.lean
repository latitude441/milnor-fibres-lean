/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The signed sum of the chain counts of the proper parabolic subgroups

HAND PROOF. The file proves `P2PS.unitProof_P2PS`, one step of an induction, for W finite and irreducible of rank at least 3 with Coxeter number h. A flat is an intersection of reflection hyperplanes. Let X be a flat of dimension k ≥ 2 and let a ≥ 1. For a set U of nodes let g_U be the Coxeter element with the nodes of U left out. Let K_U(a) be the sum of the entries (u, g_U) of the a-th power of the zeta matrix of the interval below g_U, over the u whose fixed space is a W-translate of X. The theorem says that the signed sum of K_U(a) over all nonempty U, times the order of the setwise stabilizer of X, is (−1)^k (χ_X(ah−1) − χ_X(ah+1)) times the order of the pointwise stabilizer of X. Here χ_X is the characteristic polynomial of the flats in X. The hypothesis is the first count formula, with χ_X(ah+1), for smaller rank, and for equal rank and smaller dimension.
(1) For a flat Y divide the reflections that fix Y into classes: the components of the relation "do not commute" (`comp_eq_of_common`). A component C has the number h_C = 2|C| / rank(C). The sum of (1 − t) over t in C is h_C times the identity on the span of the roots of C, since it is symmetric and commutes with the reflections (`component_laplacian`). Each flat X above Y is given by its parts for the components (`iInf_component_PC`, `PC_iInf_components`). Let d_C(X) be the dimension of the part for C.
(2) Let B_m(Y,X) be the product of (m h_C)^{d_C(X)} over the components C of Y, for Y ≤ X. Then the product of (q_C + m h_C)^{d_C(X)} is the sum over the flats Z between Y and X of the product of q_C^{d_C(Z)} times B_m(Z,X) (`projected_normals`). To prove it, take m as a variable. The derivative of each side is the same weighted sum over the reflections t that do not fix X, with X cut by the hyperplane of t (`polyEntry_derivative`). The values at 0 agree. Induction on the dimension of X gives equality (`polyEntry_convolution`).
(3) With Y = 0 and q = 1 or −1, (2) gives (ah−1)^{dim F} − (ah+1)^{dim F} as a sum of B_a(Y,F) over the flats Y ≤ F, with weights (−1)^{dim Y} − 1 (`signed_flat_column`). By Mobius inversion it is sufficient to prove the claim after a sum over all flats Z ≤ F, for each flat F ≤ X (`proper_sum_of_flat_incidence`).
(4) Let c_U(Y) be the number of faces of type U of the chambers that are in Y (`chamberIncidence_as_cosets`). The alternating sum of c_U(Y) over all U is (−1)^{dim Y} (`chamber_euler`). To prove it, move each face point a little in the direction of a general vector v of Y. Then c_U(Y) times the order of the pointwise stabilizer of Y is the number of the chambers for which U contains the negative coordinates of v and is contained in the set of the weights in Y (`perturbed_face_count`). The alternating sum over such U is 0 if the two sets are different (`boolean_interval_sign`). They are equal exactly for the chambers whose closure contains −v (`surviving_chambers`). The number of these chambers is the order of the pointwise stabilizer of Y (`count_dominant`), and for them the common set has dim Y elements (`surviving_dimension`).
(5) So it is sufficient to prove for each nonempty U and each F: the sum of the normalized K_U(a) over the flats Z ≤ F is the sum of c_U(Y) B_a(Y,F) over the flats Y ≤ F (`proper_sum_of_chamber_incidence`). If |U| ≥ dim F, only the top of the interval can contribute, and this is direct (`parabolic_incidence_at_dimension_bound`).
(6) Let |U| < dim F. By (2) the right side is a sum over g in W, divided by the order of the pointwise stabilizer of the fixed space of g_U, of the products of (1 + a h_C)^{d_C(F)} for the translate by g of this fixed space, when it is in F (`chamber_column_as_component_powers`). The interval below g_U is the interval below the Coxeter element of the standard parabolic subgroup without U, because reflection length is the same in both groups (`parabolic_reflection_length`, `parabolic_zeta_power`). So the left side is the same normalized sum of the first counts of this subgroup on the restricted flats (`parabolic_column_restriction`). The products restrict in the same way (`component_powers_restriction`).
(7) It remains to show that the first count of a group of smaller rank is the product of (1 + a h_C)^{d_C} (`all_smaller_counts`). For an irreducible group this is the induction hypothesis after a sum over the flats (`cumulative_first_count`). For a reducible group, both sides are multiplicative for a splitting of the diagram into two parts (`firstColumn_product`, `split_count_from_factors`), and induction on the rank applies.

FIDELITY. This is a support file. It states no printed result of the paper. The theorem is an induction step: the first count formula for the smaller cases is a hypothesis of its statement.
-/

namespace HXP2PSAux

namespace P2L1F

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

private def reflsOf (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) : Set W :=
  {t | cs.IsReflection t ∧ Y ≤ PRINTBR.fixSp cs t}

private def linked (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (t t' : W) : Prop :=
  t ∈ reflsOf cs Y ∧ t' ∈ reflsOf cs Y ∧ t * t' ≠ t' * t

private def IsComp (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W) : Prop :=
  ∃ t ∈ reflsOf cs Y, C = {t' | t' ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) t t'}

private noncomputable def interH (cs : CoxeterSystem M W) (A : Set W) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ (t : W) (_ : t ∈ A), PRINTBR.fixSp cs t

private noncomputable def rankC (cs : CoxeterSystem M W) (C : Set W) : ℕ :=
  Fintype.card B - Module.finrank ℝ (interH cs C)

private noncomputable def coxNumC (cs : CoxeterSystem M W) (C : Set W) : ℚ :=
  2 * (C.ncard : ℚ) / (rankC cs C : ℚ)

private noncomputable def PC (cs : CoxeterSystem M W) (C : Set W) (X : Submodule ℝ (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  interH cs {t | t ∈ C ∧ X ≤ PRINTBR.fixSp cs t}

private noncomputable def dimXC (cs : CoxeterSystem M W) (C : Set W) (X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  rankC cs C - (Fintype.card B - Module.finrank ℝ (PC cs C X))

private def IsCFlat (cs : CoxeterSystem M W) (C : Set W) (F : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∃ A : Finset W, (∀ t ∈ A, t ∈ C) ∧ F = ⨅ t ∈ A, PRINTBR.fixSp cs t

open Classical in
private noncomputable def Bm (cs : CoxeterSystem M W) (Y X : Submodule ℝ (B →₀ ℝ)) (m : ℤ) : ℚ :=
  if Y ≤ X then ∏ᶠ (C : Set W) (_ : IsComp cs Y C), ((m : ℚ) * coxNumC cs C) ^ dimXC cs C X else 0

end Defs

end P2L1F

open P2L1F F1

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem finite_flats [Fintype W] : {X | P2T1.IsFlat cs X}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro X ⟨A, _, hX⟩
  exact ⟨A, hX.symm⟩

private theorem interH_isCFlat [Fintype W] (C A : Set W) (hA : A ⊆ C) : IsCFlat cs C (interH cs A) := by
  classical
  refine ⟨(Set.toFinite A).toFinset, fun t ht => hA (by simpa using ht), ?_⟩
  simp [interH]

private theorem interH_le_cflat {C : Set W} {F : Submodule ℝ (B →₀ ℝ)}
    (hF : IsCFlat cs C F) : interH cs C ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hF
  exact le_iInf fun t => le_iInf fun ht => iInf₂_le t (hA t ht)

private theorem comp_subset {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : C ⊆ reflsOf cs Y := by
  obtain ⟨t, _, rfl⟩ := hC
  exact fun _ hr => hr.1

private theorem PC_at_base {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : PC cs C Y = interH cs C := by
  apply congrArg (interH cs)
  ext t
  exact ⟨And.left, fun ht => ⟨ht, (comp_subset cs hC ht).2⟩⟩

variable [Fintype B]

private theorem dimXC_at_base {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : dimXC cs C Y = 0 := by
  have hdim := congrArg (fun P : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ P) (PC_at_base cs hC)
  rw [dimXC, hdim, rankC, Nat.sub_self]

variable {μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ}
  {ν : Set W → Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ}

omit [Fintype B] in
private theorem PC_reflsOf {Y X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    PC cs (reflsOf cs Y) X = X := by
  obtain ⟨A, hA, hcut⟩ := hX
  apply le_antisymm
  · conv_rhs => rw [hcut]
    refine le_iInf fun t => le_iInf fun ht => iInf₂_le t ?_
    have hXt : X ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
    exact ⟨⟨hA t ht, hYX.trans hXt⟩, hXt⟩
  · exact le_iInf fun t => le_iInf fun ht => ht.2

private theorem interH_all_reflections [Finite W] (χ : F16.Bicolouring cs) :
    interH cs (reflsOf cs ⊥) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hs (i : B) : HXPRINTBR.sg cs (cs.simple i) v = v := by
    apply HXPRINTBR.mem_fix.mp
    exact (iInf₂_le (cs.simple i) (show cs.simple i ∈ reflsOf cs ⊥ from
      ⟨cs.isReflection_simple i, bot_le⟩) : interH cs (reflsOf cs ⊥) ≤ _) hv
  have hw (w : W) : HXPRINTBR.sg cs w v = v := by
    induction w using cs.simple_induction_left with
    | one => exact HXPRINTBR.sg_one cs v
    | mul_simple_left w i ih => rw [HXPRINTBR.sg_mul, ih, hs]
  rw [← HXPRINTBR.fix_c_bot cs χ]
  exact HXPRINTBR.mem_fix.mpr (hw _)

private theorem bot_isFlat [Fintype W] (χ : F16.Bicolouring cs) : P2T1.IsFlat cs ⊥ := by
  obtain ⟨A, hA, h⟩ := interH_isCFlat cs (reflsOf cs ⊥) (reflsOf cs ⊥) (fun _ ht => ht)
  exact ⟨A, fun t ht => (hA t ht).1, (interH_all_reflections cs χ).symm.trans h⟩

omit [Fintype B] in
private theorem isComp_bot_iff (hirr : F26.IsIrreducible M) (C : Set W) :
    IsComp cs ⊥ C ↔ C = reflsOf cs ⊥ := by
  obtain ⟨o⟩ := hirr.1
  let R := Relation.EqvGen (linked cs ⊥)
  have step {i j : B} (hij : (F26.coxeterGraph M).Adj i j) : R (cs.simple i) (cs.simple j) := by
    refine .rel _ _ ⟨⟨cs.isReflection_simple i, bot_le⟩, ⟨cs.isReflection_simple j, bot_le⟩, ?_⟩
    intro h
    have hpow : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      rw [(show Commute (cs.simple i) (cs.simple j) from h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [F16.Glue.orderOf_simple_mul_simple] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact M.off_diagonal i j hij.1 h1
    · rcases hij.2 with hn | hn
      · exact hn h2
      · exact hn ((M.symmetric j i).trans h2)
  have simples (i j : B) : R (cs.simple i) (cs.simple j) := by
    obtain ⟨p⟩ := hirr.2 i j
    induction p with
    | nil => exact .refl _
    | cons e _ ih => exact .trans _ _ _ (step e) ih
  have conjugate {s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t) : R t (s * t * s⁻¹) := by
    by_cases he : s * t = t * s
    · rw [he, mul_inv_cancel_right]
      exact .refl _
    · apply Relation.EqvGen.trans _ s _ (.rel _ _ ⟨⟨ht, bot_le⟩, ⟨hs, bot_le⟩, Ne.symm he⟩)
      refine .rel _ _ ⟨⟨hs, bot_le⟩, ⟨ht.conj s, bot_le⟩, ?_⟩
      intro h
      apply he
      calc
        s * t = s⁻¹ * (s * (s * t * s⁻¹)) * s := by group
        _ = s⁻¹ * ((s * t * s⁻¹) * s) * s := by rw [h]
        _ = t * s := by group
  have all (t : W) (ht : cs.IsReflection t) : R (cs.simple o) t := by
    obtain ⟨w, j, rfl⟩ := ht
    induction w using cs.simple_induction_left with
    | one => simpa using simples o j
    | mul_simple_left w i ih =>
      simpa [mul_assoc] using Relation.EqvGen.trans _ _ _ ih
        (conjugate (cs.isReflection_simple i) ((cs.isReflection_simple j).conj w))
  have whole {t : W} (ht : t ∈ reflsOf cs ⊥) :
      {r | r ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) t r} = reflsOf cs ⊥ := by
    ext r
    exact ⟨And.left, fun hr => ⟨hr, .trans _ _ _ (.symm _ _ (all t ht.1)) (all r hr.1)⟩⟩
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact whole ht
  · rintro rfl
    have hs : cs.simple o ∈ reflsOf cs ⊥ := ⟨cs.isReflection_simple o, bot_le⟩
    exact ⟨cs.simple o, hs, (whole hs).symm⟩

private theorem reflection_count [Fintype W] (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs) :
    2 * (reflsOf cs ⊥).ncard = Fintype.card B * P2L2.hC χ := by
  classical
  let c : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hbij := F16.Glue.rootReflection_bijective cs
  have hcard : (F26.positiveRoots cs).ncard = (reflsOf cs ⊥).ncard := by
    change (F16.positiveRoots cs).ncard = _
    let f := fun β (hβ : β ∈ F16.positiveRoots cs) => (hbij.1 β hβ).exists.choose
    have hf (β) (hβ : β ∈ F16.positiveRoots cs) : F16.IsRootReflection cs β (f β hβ) :=
      (hbij.1 β hβ).exists.choose_spec
    have hr (β) (hβ : β ∈ F16.positiveRoots cs) : f β hβ ∈ reflsOf cs ⊥ := by
      obtain ⟨w, i, _, ht⟩ := hf β hβ
      exact ⟨⟨w, i, ht⟩, bot_le⟩
    apply Set.ncard_congr f hr
    · intro β γ hβ hγ he
      exact (hbij.2 _ (hr β hβ).1).unique ⟨hβ, hf β hβ⟩ ⟨hγ, he ▸ hf γ hγ⟩
    · intro t ht
      obtain ⟨β, ⟨hβ, hrβ⟩, _⟩ := hbij.2 t ht.1
      exact ⟨β, hβ, (hbij.1 β hβ).unique (hf β hβ) hrβ⟩
  let w₀ := F26.longest cs Set.univ
  have hw₀ : cs.length w₀ = (F26.positiveRoots cs).ncard := by
    rw [← (F26.Glue.inversionSet_finite_ncard cs w₀).2]
    congr 1
    ext β
    refine ⟨And.left, fun hβ => ⟨hβ, ?_⟩⟩
    have hn := Set.mem_image_of_mem
      (fun v => F26.CoxeterSystem.geometricRepresentation cs (F26.longest cs Set.univ) v) hβ
    rw [(F26.Glue.longest_roots_univ cs).1] at hn
    simpa only [w₀, F26.Glue.longest_inv] using hn.2
  have hword (e : Bool) : (F26.awList c e c.order).length = cs.length w₀ := by
    have hw : cs.wordProd (F26.awList c e c.order) = w₀ := by
      rw [F26.Glue.wordProd_awList]
      cases e
      · exact (F26.Glue.altProd_order_eq_longest cs hirr c).2
      · exact (F26.Glue.altProd_order_eq_longest cs hirr c).1
    rw [← hw]
    exact (F26.hred cs hirr c e).eq.symm
  have hcol : (F26.classList c true).length + (F26.classList c false).length = Fintype.card B := by
    rw [F26.Glue.length_classList, F26.Glue.length_classList, ← Finset.card_univ]
    convert Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c.colour i = true) using 2
    congr 1
  have words (n : ℕ) : (F26.awList c true n).length + (F26.awList c false n).length = Fintype.card B * n := by
    induction n with
    | zero => simp [F26.Glue.awList_zero]
    | succ n ih =>
      simp only [F26.Glue.awList_succ, Bool.not_true, Bool.not_false, List.length_append, Nat.mul_succ]
      omega
  change 2 * (reflsOf cs ⊥).ncard = Fintype.card B * c.order
  rw [← words c.order, hword, hword, hw₀, hcard, two_mul]

private theorem rankC_all_reflections [Finite W] (χ : F16.Bicolouring cs) :
    rankC cs (reflsOf cs ⊥) = Fintype.card B := by
  rw [rankC, interH_all_reflections cs χ]
  simp

private theorem coxNumC_all_reflections [Fintype W] (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs) :
    coxNumC cs (reflsOf cs ⊥) = (P2L2.hC χ : ℚ) := by
  have : Nonempty B := hirr.1
  have hcard : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [coxNumC, rankC_all_reflections cs χ, div_eq_iff hcard, mul_comm (P2L2.hC χ : ℚ)]
  exact_mod_cast reflection_count cs hirr χ

private theorem dimXC_all_reflections [Finite W] (χ : F16.Bicolouring cs)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) :
    dimXC cs (reflsOf cs ⊥) X = Module.finrank ℝ X := by
  have hd := congrArg (fun P : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ P) (PC_reflsOf cs hX (bot_le : ⊥ ≤ X))
  rw [dimXC, hd, rankC_all_reflections cs χ]
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using X.finrank_le
  omega

section Components

open F16

local notation "V" => B →₀ ℝ

local notation "S" => Submodule ℝ (B →₀ ℝ)

local notation "G" => F16.CoxeterMatrix.geometricForm M

private abbrev CompIndex (Y : S) := {C : Set W // IsComp cs Y C}

private noncomputable abbrev rootSpan (A : Set W) : S :=
  Submodule.span ℝ {r | r ∈ roots cs ∧ rootRefl cs r ∈ A}

omit [Fintype B] in
private theorem root_fixed_of_commute {s : W} {r : V} (hs : cs.IsReflection s)
    (hr : r ∈ roots cs) (hne : s ≠ rootRefl cs r) (hc : Commute s (rootRefl cs r)) :
    r ∈ PRINTBR.fixSp cs s := by
  apply HXPRINTBR.mem_fix.mpr
  have hconj := F48.RootApi.rootRefl_conj cs hr s
  rw [hc.eq, mul_inv_cancel_right] at hconj
  rcases F48.RootApi.rootRefl_inj cs (F16.Glue.geometricRepresentation_mem_roots cs s hr) hr hconj with hf | hn
  · exact hf
  obtain ⟨p, hp, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs hs
  rw [F48.RootApi.rootRefl_apply cs hp] at hn
  have he : (2 : ℝ) • r = (2 * G p r) • p := by
    rw [two_smul]
    calc
      r + r = r - (-r) := by abel
      _ = r - (r - (2 * G p r) • p) := by rw [hn]
      _ = _ := by abel
  rw [mul_smul] at he
  have hline := smul_right_injective (V) (two_ne_zero : (2 : ℝ) ≠ 0) he
  let d := G p r
  have hline' : r = d • p := hline
  have hunit : d * d = 1 := by
    have h := F73.RootApi.form_root_self cs hr
    conv_lhs at h => rw [hline']
    simpa [map_smul, LinearMap.smul_apply, F73.RootApi.form_root_self cs hp] using h
  exfalso
  apply hne
  rcases mul_self_eq_one_iff.mp hunit with h | h
  · rw [h, one_smul] at hline'
    rw [hline']
  · rw [h, neg_one_smul] at hline'
    rw [hline', F48.RootApi.rootRefl_neg cs hp]

omit [Fintype B] in
private theorem interH_eq_orthogonal {A : Set W} (href : ∀ t ∈ A, cs.IsReflection t) :
    interH cs A = (G).orthogonal (rootSpan cs A) := by
  ext v
  simp only [interH, Submodule.mem_iInf]
  constructor
  · intro h u hu
    rw [F16.Glue.geometricForm_comm (M := M) u v]
    have hle : rootSpan cs A ≤ LinearMap.ker (G v) := by
      apply Submodule.span_le.mpr
      rintro r ⟨hr, ht⟩
      change G v r = 0
      rw [F16.Glue.geometricForm_comm (M := M) v r]
      exact (F73.RootApi.rootRefl_fix_iff cs hr v).mp (HXPRINTBR.mem_fix.mp (h _ ht))
    exact hle hu
  · intro h t ht
    obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (href t ht)
    apply HXPRINTBR.mem_fix.mpr
    exact (F73.RootApi.rootRefl_fix_iff cs hr v).mpr (h r (Submodule.subset_span ⟨hr, ht⟩))

omit [Fintype B] in
private theorem comp_of_refl {Y : S} {t : W} (ht : t ∈ reflsOf cs Y) :
    ∃ C : CompIndex cs Y, t ∈ C.1 := by
  let A := {r | r ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) t r}
  exact ⟨⟨A, t, ht, rfl⟩, ht, .refl _⟩

omit [Fintype B] in
private theorem comp_eq_of_common {Y : S} (C D : CompIndex cs Y) {t : W}
    (htC : t ∈ C.1) (htD : t ∈ D.1) : C = D := by
  obtain ⟨C, c, _, rfl⟩ := C
  obtain ⟨D, d, _, rfl⟩ := D
  apply Subtype.ext
  ext u
  change (_ ∧ Relation.EqvGen _ c u) ↔ (_ ∧ Relation.EqvGen _ d u)
  have hcd : Relation.EqvGen (linked cs Y) c d := .trans _ _ _ htC.2 (.symm _ _ htD.2)
  exact and_congr_right fun _ => ⟨fun h => .trans _ _ _ (.symm _ _ hcd) h, fun h => .trans _ _ _ hcd h⟩

omit [Fintype B] in
private theorem span_le_other {Y : S} (C : CompIndex cs Y) :
    rootSpan cs C.1 ≤ interH cs (reflsOf cs Y \ C.1) := by
  have hC := comp_subset cs C.2
  apply Submodule.span_le.mpr
  rintro r ⟨hr, ht⟩
  change r ∈ interH cs (reflsOf cs Y \ C.1)
  simp only [interH, Submodule.mem_iInf]
  intro s hs
  have hc : Commute s (rootRefl cs r) := by
    by_contra hn
    apply hs.2
    obtain ⟨c, _, he⟩ := C.2
    have hlinked : linked cs Y (rootRefl cs r) s := ⟨hC ht, hs.1, Ne.symm hn⟩
    rw [he] at ht ⊢
    exact ⟨hs.1, .trans _ _ _ ht.2 (.rel _ _ hlinked)⟩
  exact root_fixed_of_commute cs hs.1.1 hr (fun he => hs.2 (he ▸ ht)) hc

private theorem span_compl [Finite W] {Y : S} (C : CompIndex cs Y) :
    IsCompl (rootSpan cs C.1) (interH cs C.1) := by
  have hC := comp_subset cs C.2
  have hdis : Disjoint (rootSpan cs C.1) ((G).orthogonal (rootSpan cs C.1)) := by
    rw [Submodule.disjoint_def]
    intro v hv ho
    by_contra hn
    exact (F16.Glue.geometricForm_pos cs v hn).ne' (ho v hv)
  rw [interH_eq_orthogonal cs (fun s hs => (hC hs).1)]
  exact (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    (F73.RootApi.geometricForm_isRefl (M := M))).mpr hdis

private theorem component_sup_other [Finite W] {Y : S} (C : CompIndex cs Y) :
    interH cs C.1 ⊔ interH cs (reflsOf cs Y \ C.1) = ⊤ :=
  top_unique ((span_compl cs C).sup_eq_top.ge.trans
    (sup_le ((span_le_other cs C).trans le_sup_right) le_sup_left))

omit [Fintype B] in
private theorem le_PC (C : Set W) (X : S) : X ≤ PC cs C X :=
  le_iInf fun _ => le_iInf fun h => h.2

omit [Fintype B] in
private theorem PC_le_cflat {C : Set W} {X F : S} (hf : IsCFlat cs C F) (hx : X ≤ F) :
    PC cs C X ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hf
  exact le_iInf fun t => le_iInf fun ht => iInf₂_le t ⟨hA t ht, hx.trans (iInf₂_le t ht)⟩

omit [Fintype B] in
private theorem PC_isCFlat [Fintype W] (C : Set W) (X : S) : IsCFlat cs C (PC cs C X) :=
  interH_isCFlat cs C _ (fun _ h => h.1)

omit [Fintype B] in
private theorem iInf_component_PC {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    (⨅ C : CompIndex cs Y, PC cs C.1 X) = X := by
  apply le_antisymm _ (le_iInf fun _ => le_PC cs _ _)
  obtain ⟨A, hA, hcut⟩ := hX
  conv_rhs => rw [hcut]
  refine le_iInf fun t => le_iInf fun ht => ?_
  have hXt : X ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
  obtain ⟨C, hc⟩ := comp_of_refl cs (show t ∈ reflsOf cs Y from ⟨hA t ht, hYX.trans hXt⟩)
  exact (iInf_le _ C).trans (iInf₂_le t ⟨hc, hXt⟩ : PC cs C.1 X ≤ _)

private theorem PC_iInf_components [Fintype W] {Y : S} (F : CompIndex cs Y → S)
    (hF : ∀ C, IsCFlat cs C.1 (F C)) (C : CompIndex cs Y) :
    PC cs C.1 (⨅ D, F D) = F C := by
  apply le_antisymm (PC_le_cflat cs (hF C) (iInf_le F C))
  intro x hx
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show x ∈ interH cs C.1 ⊔ interH cs (reflsOf cs Y \ C.1) by rw [component_sup_other cs C]; trivial)
  have huF := interH_le_cflat cs (hF C) hu
  have hvF : v ∈ F C := by
    have hh := (F C).sub_mem hx huF
    rwa [← huv, add_sub_cancel_left] at hh
  have hvAll : v ∈ ⨅ D, F D := by
    apply (Submodule.mem_iInf _).mpr
    intro D
    by_cases hd : D = C
    · simpa [hd] using hvF
    · apply interH_le_cflat cs (hF D)
      apply (Submodule.mem_iInf _).mpr
      intro t
      apply (Submodule.mem_iInf _).mpr
      intro ht
      exact (iInf₂_le t (show t ∈ reflsOf cs Y \ C.1 from
        ⟨comp_subset cs D.2 ht, fun hc => hd (comp_eq_of_common cs D C ht hc)⟩) :
        interH cs (reflsOf cs Y \ C.1) ≤ PRINTBR.fixSp cs t) hv
  rw [← huv]
  exact Submodule.add_mem _ (interH_le_cflat cs (PC_isCFlat cs _ _) hu) (le_PC cs _ _ hvAll)

private noncomputable abbrev laplacian [Fintype W] (C : Set W) : V →ₗ[ℝ] V :=
  ∑ t ∈ (Set.toFinite C).toFinset, (LinearMap.id - HXPRINTBR.sg cs t)

omit [Fintype B] in
private theorem conjugate_mem_component {Y : S} {C : Set W} (hC : IsComp cs Y C) {s t : W}
    (hs : s ∈ reflsOf cs Y) (ht : t ∈ C) : s * t * s⁻¹ ∈ C := by
  by_cases h : s * t = t * s
  · rwa [h, mul_inv_cancel_right]
  have htY := comp_subset cs hC ht
  have hconj : s * t * s⁻¹ ∈ reflsOf cs Y := by
    refine ⟨htY.1.conj s, fun v hv => HXPRINTBR.mem_fix.mpr ?_⟩
    simp only [HXPRINTBR.sg_mul, hs.1.inv, HXPRINTBR.mem_fix.mp (hs.2 hv), HXPRINTBR.mem_fix.mp (htY.2 hv)]
  obtain ⟨o, _, rfl⟩ := hC
  refine ⟨hconj, .trans _ s _ (.trans _ _ _ ht.2 (.rel _ _ ⟨htY, hs, Ne.symm h⟩)) ?_⟩
  refine .rel _ _ ⟨hs, hconj, fun hh => h ?_⟩
  calc
    s * t = s⁻¹ * (s * (s * t * s⁻¹)) * s := by group
    _ = s⁻¹ * ((s * t * s⁻¹) * s) * s := by rw [hh]
    _ = t * s := by group

omit [Fintype B] in
private theorem laplacian_comm [Fintype W] {Y : S} {C : Set W} (hC : IsComp cs Y C)
    {s : W} (hs : s ∈ reflsOf cs Y) (v : V) :
    HXPRINTBR.sg cs s (laplacian cs C v) = laplacian cs C (HXPRINTBR.sg cs s v) := by
  have hsi : s⁻¹ ∈ reflsOf cs Y := by rwa [hs.1.inv]
  have hc (t : W) : t ∈ C ↔ (MulAut.conj s) t ∈ C := by
    refine ⟨conjugate_mem_component cs hC hs, fun ht => ?_⟩
    have hh := conjugate_mem_component cs hC hsi ht
    simpa [MulAut.conj_apply, mul_assoc] using hh
  simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_sub]
  apply Finset.sum_equiv (MulAut.conj s).toEquiv
  · intro t
    change t ∈ (Set.toFinite C).toFinset ↔ (MulAut.conj s) t ∈ (Set.toFinite C).toFinset
    simpa only [Set.Finite.mem_toFinset] using hc t
  · intro t _
    change _ = _ - HXPRINTBR.sg cs (s * t * s⁻¹) (HXPRINTBR.sg cs s v)
    simp only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg]

omit [Fintype B] in
private theorem laplacian_symmetric [Fintype W] {C : Set W} (hC : ∀ t ∈ C, cs.IsReflection t)
    (u v : V) : G (laplacian cs C u) v = G u (laplacian cs C v) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum,
    map_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have h := F16.Glue.geometricForm_geometricRepresentation cs t u (HXPRINTBR.sg cs t v)
  have hi := HXPRINTBR.sg_inv_sg cs t v
  rw [(hC t ((Set.toFinite C).mem_toFinset.mp ht)).inv] at hi
  change G (HXPRINTBR.sg cs t u) (HXPRINTBR.sg cs t (HXPRINTBR.sg cs t v)) = _ at h
  rw [hi] at h
  rw [h]

omit [Fintype B] in
private theorem laplacian_scalar_on_roots [Fintype W] {Y : S} {C : Set W}
    (hC : IsComp cs Y C) : ∃ a : ℝ, ∀ x ∈ rootSpan cs C, laplacian cs C x = a • x := by
  classical
  let r (t : W) : V := if h : cs.IsReflection t then
    (F48.RootApi.exists_root_of_isReflection cs h).choose else 0
  have hr {t : W} (ht : cs.IsReflection t) : r t ∈ roots cs ∧ rootRefl cs (r t) = t := by
    simpa only [r, dite_eq_left ht] using (F48.RootApi.exists_root_of_isReflection cs ht).choose_spec
  let a (t : W) := G (r t) (laplacian cs C (r t))
  have eig {t : W} (ht : t ∈ reflsOf cs Y) : laplacian cs C (r t) = a t • r t := by
    obtain ⟨hrt, he⟩ := hr ht.1
    have hs := F73.RootApi.rootRefl_self cs hrt
    rw [he] at hs
    have hn := laplacian_comm cs hC ht (r t)
    rw [show HXPRINTBR.sg cs t (r t) = -r t from hs, map_neg] at hn
    have hv := F48.RootApi.rootRefl_apply cs hrt (laplacian cs C (r t))
    rw [he] at hv
    change HXPRINTBR.sg cs t (laplacian cs C (r t)) = _ at hv
    rw [hn] at hv
    let v := laplacian cs C (r t)
    have hh : (2 : ℝ) • v = (2 * a t) • r t := by
      change -v = v - (2 * a t) • r t at hv
      rw [two_smul]
      calc
        v + v = v - (-v) := by abel
        _ = _ := by rw [hv]; abel
    rw [mul_smul] at hh
    exact smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) hh
  have along {s t : W} (h : linked cs Y s t) : a s = a t := by
    have hn : G (r s) (r t) ≠ 0 := by
      intro hz
      have hc := F48.RootApi.commute_rootRefl_of_orthogonal cs (hr h.1.1).1 (hr h.2.1.1).1 hz
      rw [(hr h.1.1).2, (hr h.2.1.1).2] at hc
      exact h.2.2 hc.eq
    have e := laplacian_symmetric cs (C := C) (fun s hs => (comp_subset cs hC hs).1) (r s) (r t)
    rw [eig h.1, eig h.2.1] at e
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    exact mul_right_cancel₀ hn e
  have connected {s t : W} (h : Relation.EqvGen (linked cs Y) s t) : a s = a t := by
    induction h with
    | rel _ _ h => exact along h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨o, _, hset⟩ := hC
  refine ⟨a o, ?_⟩
  have hle : rootSpan cs C ≤ (laplacian cs C - a o • LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨hv, ht⟩
    change laplacian cs C v - a o • v = 0
    apply sub_eq_zero.mpr
    rw [hset] at ht
    have er := eig ht.1
    rw [← connected ht.2] at er
    rcases F48.RootApi.rootRefl_inj cs hv (hr ht.1.1).1 (hr ht.1.1).2.symm with h | h
    · exact h ▸ er
    · calc
        laplacian cs C v = laplacian cs C (-r (rootRefl cs v)) := congrArg _ h
        _ = a o • (-r (rootRefl cs v)) := by rw [map_neg, er, smul_neg]
        _ = a o • v := congrArg _ h.symm
  exact fun x hx => sub_eq_zero.mp (hle hx)

private theorem component_laplacian [Fintype W] {Y : S} {C : Set W} (hC : IsComp cs Y C)
    (v : V) (hv : v ∈ (G).orthogonal (interH cs C)) :
    (∑ t ∈ (Set.toFinite C).toFinset, (v - HXPRINTBR.sg cs t v)) = (coxNumC cs C : ℝ) • v := by
  classical
  let U := rootSpan cs C
  have ht {t : W} (h : t ∈ C) := (comp_subset cs hC h).1
  have horth : interH cs C = (G).orthogonal U := interH_eq_orthogonal cs fun t h => ht h
  have hvU : v ∈ U := by
    rwa [horth, F73.RootApi.orthogonal_orthogonal cs] at hv
  have hdim : rankC cs C = Module.finrank ℝ U := by
    rw [rankC, horth, LinearMap.BilinForm.finrank_orthogonal (F73.RootApi.geometricForm_nondegenerate cs),
      Module.finrank_finsupp_self]
    have hle : Module.finrank ℝ U ≤ Fintype.card B := by simpa only [Module.finrank_finsupp_self] using U.finrank_le
    omega
  obtain ⟨a, ha⟩ := laplacian_scalar_on_roots cs hC
  have hrange (x : V) : laplacian cs C x ∈ U := by
    simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply Submodule.sum_mem
    intro t ht'
    have hmem := (Set.toFinite C).mem_toFinset.mp ht'
    obtain ⟨r, hr, he⟩ := F48.RootApi.exists_root_of_isReflection cs (ht hmem)
    have hs : r ∈ U := Submodule.subset_span ⟨hr, he ▸ hmem⟩
    rw [← he]
    change x - F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) x ∈ U
    rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
    exact U.smul_mem _ hs
  let L := (laplacian cs C).codRestrict U hrange
  have htr : LinearMap.trace ℝ V (laplacian cs C) = a * Module.finrank ℝ U := by
    have := Module.Free.of_divisionRing ℝ U
    change LinearMap.trace ℝ V (U.subtype ∘ₗ L) = _
    rw [LinearMap.trace_comp_comm' (R := ℝ) (M := V) (N := U) L U.subtype]
    have he : L ∘ₗ U.subtype = a • LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (ha x x.2)
    rw [he, map_smul, smul_eq_mul]
    exact congrArg (fun z : ℝ => a * z) (LinearMap.trace_id (R := ℝ) (M := U))
  have tr : LinearMap.trace ℝ V (laplacian cs C) = 2 * (C.ncard : ℝ) := by
    rw [laplacian, map_sum]
    calc
      _ = ∑ _t ∈ (Set.toFinite C).toFinset, (2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t hm
        obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (ht ((Set.toFinite C).mem_toFinset.mp hm))
        have he : LinearMap.id - HXPRINTBR.sg cs (rootRefl cs r) = (2 : ℝ) • (G r).smulRight r := by
          apply LinearMap.ext
          intro x
          change x - F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) x = _
          rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
          simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, mul_smul]
        rw [he, map_smul, LinearMap.trace_smulRight, F73.RootApi.form_root_self cs hr, smul_eq_mul, mul_one]
      _ = _ := by
        rw [Set.ncard_eq_toFinset_card C (Set.toFinite C), Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpos : C.Nonempty := by
    obtain ⟨t, hx, rfl⟩ := hC
    exact ⟨t, hx, .refl _⟩
  have hcpos : (0 : ℝ) < C.ncard := by exact_mod_cast ((Set.ncard_pos (Set.toFinite C)).mpr hpos)
  have hr0 : (Module.finrank ℝ U : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, tr] at htr
    linarith
  have he : (coxNumC cs C : ℝ) = a := by
    have e := tr.symm.trans htr
    rw [coxNumC, hdim]
    push_cast
    exact (div_eq_iff hr0).mpr e
  rw [he]
  simpa only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply] using ha v hvU

private theorem PC_component_split [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) : PC cs C.1 X = (X ⊓ rootSpan cs C.1) ⊔ interH cs C.1 := by
  apply le_antisymm _ (sup_le (inf_le_left.trans (le_PC cs _ _)) (interH_le_cflat cs (PC_isCFlat cs _ _)))
  intro x hx
  obtain ⟨u, hu, b, hb, he⟩ := Submodule.mem_sup.mp
    (show x ∈ rootSpan cs C.1 ⊔ interH cs C.1 by rw [(span_compl cs C).sup_eq_top]; trivial)
  refine Submodule.mem_sup.mpr ⟨u, ⟨?_, hu⟩, b, hb, he⟩
  change u ∈ X
  rw [← iInf_component_PC cs hX hYX]
  apply (Submodule.mem_iInf _).mpr
  intro D
  by_cases hd : D = C
  · subst D
    have hh := (PC cs C.1 X).sub_mem hx (interH_le_cflat cs (PC_isCFlat cs _ _) hb)
    rwa [← he, add_sub_cancel_right] at hh
  · apply interH_le_cflat cs (PC_isCFlat cs _ _)
    simp only [interH, Submodule.mem_iInf]
    intro t ht
    exact (iInf₂_le t (show t ∈ reflsOf cs Y \ C.1 from
      ⟨comp_subset cs D.2 ht, fun hc => hd (comp_eq_of_common cs D C ht hc)⟩) :
      interH cs (reflsOf cs Y \ C.1) ≤ PRINTBR.fixSp cs t) (span_le_other cs C hu)

private theorem dimXC_eq_finrank [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) : dimXC cs C.1 X = Module.finrank ℝ (X ⊓ rootSpan cs C.1 : S) := by
  have hl := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ rootSpan cs C.1) (interH cs C.1)
  have hd := (span_compl cs C).disjoint.mono_left (inf_le_right : X ⊓ rootSpan cs C.1 ≤ rootSpan cs C.1)
  rw [← PC_component_split cs hX hYX C, hd.eq_bot, finrank_bot, add_zero] at hl
  have he : Module.finrank ℝ (PC cs C.1 X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs C.1 X).finrank_le
  unfold dimXC rankC
  omega

private noncomputable abbrev retractTo (X : S) : V →ₗ[ℝ] X :=
  X.projectionOnto X.exists_isCompl.choose X.exists_isCompl.choose_spec

private noncomputable abbrev traceOn (X : S) (f : V →ₗ[ℝ] V) : ℝ :=
  LinearMap.trace ℝ X (retractTo X ∘ₗ f ∘ₗ X.subtype)

private noncomputable abbrev normalWeight (X : S) (t : W) : ℝ :=
  traceOn X (LinearMap.id - HXPRINTBR.sg cs t)

omit [Fintype B] in
private theorem normalWeight_zero (X : S) {t : W} (hx : X ≤ PRINTBR.fixSp cs t) :
    normalWeight cs X t = 0 := by
  have he : (LinearMap.id - HXPRINTBR.sg cs t) ∘ₗ X.subtype = 0 := by
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mpr (HXPRINTBR.mem_fix.mp (hx x.2)).symm
  simp only [normalWeight, traceOn, he, LinearMap.comp_zero, map_zero]

private theorem component_projected_trace [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    {A : Set W} (hA : IsComp cs Y A) :
    (∑ t ∈ (Set.toFinite A).toFinset, normalWeight cs X t) =
      (coxNumC cs A : ℝ) * dimXC cs A X := by
  classical
  let C : CompIndex cs Y := ⟨A, hA⟩
  let P := X ⊓ rootSpan cs A
  let a : ℝ := coxNumC cs A
  have hact {u : V} (hu : u ∈ rootSpan cs A) : laplacian cs A u = a • u := by
    have ho := interH_eq_orthogonal cs (A := A) (fun s hs => (comp_subset cs hA hs).1)
    have hx : u ∈ (G).orthogonal (interH cs A) := by rwa [ho, F73.RootApi.orthogonal_orthogonal cs]
    simpa only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply] using
      component_laplacian cs hA u hx
  have hfix {b : V} (hb : b ∈ interH cs A) : laplacian cs A b = 0 := by
    simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply Finset.sum_eq_zero
    intro t ht
    have hb' := (iInf₂_le t ((Set.toFinite A).mem_toFinset.mp ht) : interH cs A ≤ PRINTBR.fixSp cs t) hb
    rw [HXPRINTBR.mem_fix.mp hb', sub_self]
  have hmem (x : X) : laplacian cs A x ∈ P := by
    have hx := le_PC cs A X x.2
    rw [PC_component_split cs hX hYX C] at hx
    obtain ⟨u, hu, b, hb, he⟩ := Submodule.mem_sup.mp hx
    rw [← he, map_add, hfix hb, add_zero, hact hu.2]
    exact P.smul_mem _ hu
  let f := ((laplacian cs A).comp X.subtype).codRestrict P hmem
  let j : P →ₗ[ℝ] X := Submodule.inclusion inf_le_left
  have h₁ : retractTo X ∘ₗ laplacian cs A ∘ₗ X.subtype = j ∘ₗ f := by
    apply LinearMap.ext
    intro x
    exact X.projectionOnto_apply_of_mem_left _ (hmem x).1
  have h₂ : f ∘ₗ j = a • LinearMap.id := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (hact u.2.2)
  have := Module.Free.of_divisionRing ℝ X
  have := Module.Free.of_divisionRing ℝ P
  calc
    _ = traceOn X (laplacian cs A) := by
      unfold normalWeight traceOn
      rw [← map_sum]
      apply congrArg (LinearMap.trace ℝ X)
      ext x
      simp [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    _ = LinearMap.trace ℝ P (a • LinearMap.id) := by
      rw [traceOn, h₁, LinearMap.trace_comp_comm' (R := ℝ) (M := X) (N := P) f j, h₂]
    _ = a * Module.finrank ℝ P := by
      rw [map_smul, smul_eq_mul]
      exact congrArg (fun z : ℝ => a * z) (LinearMap.trace_id (R := ℝ) (M := P))
    _ = _ := by rw [dimXC_eq_finrank cs hX hYX C]

private theorem finrank_cut [Fintype W] {X : S} {t : W} (ht : cs.IsReflection t)
    (hn : ¬ X ≤ PRINTBR.fixSp cs t) :
    Module.finrank ℝ (X ⊓ PRINTBR.fixSp cs t : S) + 1 = Module.finrank ℝ X := by
  obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs ht
  let H := PRINTBR.fixSp cs (rootRefl cs r)
  have hmem (v : V) : v ∈ H ↔ G r v = 0 := HXPRINTBR.mem_fix.trans (F73.RootApi.rootRefl_fix_iff cs hr v)
  let f := (G r).comp X.subtype
  have hf : f ≠ 0 := by
    intro h
    apply hn
    intro v hv
    exact (hmem v).mpr (LinearMap.congr_fun h (⟨v,hv⟩ : X))
  have he : f.ker = (X ⊓ H).comap X.subtype := by
    ext u
    change G r u = 0 ↔ u.1 ∈ X ∧ u.1 ∈ H
    simp only [u.2, true_and, hmem]
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) (V₁ := X) (f := f) hf
  rw [he, (Submodule.comapSubtypeEquivOfLe (inf_le_left : X ⊓ H ≤ X)).finrank_eq] at h
  exact h

omit [Fintype B] in
private theorem cflat_cut {C : Set W} {F : S} {t : W} (hF : IsCFlat cs C F) (ht : t ∈ C) :
    IsCFlat cs C (F ⊓ PRINTBR.fixSp cs t) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hF
  refine ⟨insert t A, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_insert.mp hs).elim (fun he => he ▸ ht) (hA s)
  · rw [Finset.iInf_insert, inf_comm]

private theorem cut_coordinates [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) {t : W} (ht : t ∈ C.1) (D : CompIndex cs Y) :
    PC cs D.1 (X ⊓ PRINTBR.fixSp cs t) =
      @ite S (D = C) (Classical.propDecidable _) (PC cs D.1 X ⊓ PRINTBR.fixSp cs t) (PC cs D.1 X) := by
  classical
  let F (D : CompIndex cs Y) := if D = C then PC cs D.1 X ⊓ PRINTBR.fixSp cs t else PC cs D.1 X
  have hF (D : CompIndex cs Y) : IsCFlat cs D.1 (F D) := by
    by_cases h : D = C
    · subst D
      simpa [F] using cflat_cut cs (PC_isCFlat cs C.1 X) ht
    · simpa [F, h] using PC_isCFlat cs D.1 X
  have hi : (⨅ D, F D) = X ⊓ PRINTBR.fixSp cs t := by
    apply le_antisymm
    · apply le_inf
      · rw [← iInf_component_PC cs hX hYX]
        exact iInf_mono fun D => by by_cases hd : D = C <;> simp [F, hd]
      · exact (iInf_le F C).trans (by simp [F])
    · refine le_iInf fun D => ?_
      by_cases hd : D = C <;> simp [F, hd, inf_le_left.trans (le_PC cs _ X), inf_le_right]
  rw [← hi]
  by_cases hd : D = C <;> simpa only [F, hd, ite_true, ite_false] using PC_iInf_components cs F hF D

end Components

section FiniteIncidence

variable {A : Type*} [PartialOrder A] (p : A → Prop)

local notation "Points" => {x : A // p x}

private noncomputable abbrev intervalSum {R : Type*} [AddCommMonoid R] (Y X : A)
    (f : A → R) : R :=
  ∑ᶠ (Z) (_ : p Z ∧ Y ≤ Z ∧ Z ≤ X), f Z

open Classical in
private noncomputable abbrev flatMatrix (f : A → A → ℚ) :
    Matrix Points Points ℚ :=
  Matrix.of fun Y X => if Y.1 ≤ X.1 then f Y.1 X.1 else 0

open Classical in
omit [PartialOrder A] in
private theorem sum_subtype_filter [Fintype Points] {R : Type*} [AddCommMonoid R]
    (q : A → Prop) [DecidablePred q] (f : A → R) :
    (∑ᶠ (Z) (_ : p Z ∧ q Z), f Z) = ∑ Z : Points, if q Z.1 then f Z.1 else 0 := by
  classical
  let g := fun Z : A => if q Z then f Z else 0
  change _ = ∑ Z : Points, g Z.1
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond (f := g)]
  apply finsum_congr
  intro Z
  by_cases hz : p Z <;> by_cases h : q Z <;> simp [g, hz, h]

open Classical in
private theorem intervalSum_eq [Fintype Points] {R : Type*} [AddCommMonoid R]
    (Y X : A) (f : A → R) :
    intervalSum p Y X f = ∑ Z : Points, if Y ≤ Z.1 ∧ Z.1 ≤ X then f Z.1 else 0 :=
  sum_subtype_filter p (fun Z => Y ≤ Z ∧ Z ≤ X) f

private theorem flatMatrix_mul [Fintype Points] (f g : A → A → ℚ) :
    flatMatrix p f * flatMatrix p g =
      flatMatrix p (fun Y X => intervalSum p Y X fun Z => f Y Z * g Z X) := by
  classical
  ext Y X
  rw [Matrix.mul_apply]
  simp only [flatMatrix, Matrix.of_apply]
  by_cases hYX : Y.1 ≤ X.1
  · rw [ite_eq_left hYX, intervalSum_eq]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1 <;> by_cases h₂ : Z.1 ≤ X.1 <;> simp [h₁, h₂]
  · rw [ite_eq_right hYX]
    apply Finset.sum_eq_zero
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1
    · have h₂ : ¬ Z.1 ≤ X.1 := fun h => hYX (h₁.trans h)
      simp [h₂]
    · simp [h₁]

private theorem mobius_right_inverse [Fintype Points] [DecidableEq Points] {u : A → A → ℤ}
    (hμ : (∀ X, p X → u X X = 1) ∧
      ∀ X Y, p X → p Y → Y ≤ X → Y ≠ X → intervalSum p Y X (u X) = 0) :
    flatMatrix p (fun _ _ => 1) * flatMatrix p (fun Y X => (u X Y : ℚ)) = 1 := by
  classical
  rw [flatMatrix_mul]
  ext Y X
  simp only [flatMatrix, Matrix.of_apply, Matrix.one_apply, one_mul]
  by_cases he : Y = X
  · subst X
    have hsingle (Z : A) : (p Z ∧ Y.1 ≤ Z ∧ Z ≤ Y.1) ↔ Z = Y.1 :=
      ⟨fun h => le_antisymm h.2.2 h.2.1, fun h => by subst Z; exact ⟨Y.2, le_rfl, le_rfl⟩⟩
    simp only [le_refl, ite_true, intervalSum, hsingle, finsum_cond_eq_left, hμ.1 _ Y.2, Int.cast_one]
  · rw [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · rw [ite_eq_left hYX]
      have hn := hμ.2 X Y X.2 Y.2 hYX (fun h => he (Subtype.ext h))
      change intervalSum p Y X (u X) = 0 at hn
      rw [intervalSum_eq] at hn ⊢
      have hc := congrArg (fun k : ℤ => (k : ℚ)) hn
      push_cast at hc
      simpa only [apply_ite (fun k : ℤ => (k : ℚ)), Int.cast_zero] using hc
    · exact ite_eq_right hYX

private theorem vecMul_flatMatrix [Fintype Points] (v : A → ℚ) (k : A → A → ℚ) (X : Points) :
    Matrix.vecMul (fun Z : Points => v Z.1) (flatMatrix p k) X =
      ∑ᶠ (Z) (_ : p Z ∧ Z ≤ X.1), v Z * k Z X.1 := by
  classical
  rw [sum_subtype_filter, Matrix.vecMul, dotProduct]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z.1 ≤ X.1
  · simp only [flatMatrix, Matrix.of_apply, ite_eq_left h]
  · simp only [flatMatrix, Matrix.of_apply, ite_eq_right h, mul_zero]

private theorem accumulated_mobius [Fintype Points] {u : A → A → ℤ}
    (hμ : (∀ X, p X → u X X = 1) ∧
      ∀ X Y, p X → p Y → Y ≤ X → Y ≠ X → intervalSum p Y X (u X) = 0)
    (v : A → ℚ) {X : A} (hX : p X) :
    (∑ᶠ (F) (_ : p F ∧ F ≤ X), ∑ᶠ (Z) (_ : p Z ∧ Z ≤ F), (u F Z : ℚ) * v Z) = v X := by
  classical
  let k (F : A) := ∑ᶠ (Z) (_ : p Z ∧ Z ≤ F), (u F Z : ℚ) * v Z
  let U := flatMatrix p (fun Z F => (u F Z : ℚ))
  let E := flatMatrix p (fun _ _ => 1)
  have he : U * E = 1 := mul_eq_one_comm.mp (mobius_right_inverse p hμ)
  have hk : (fun Z : Points => k Z.1) = Matrix.vecMul (fun Z : Points => v Z.1) U := by
    funext Z
    simpa only [k, U, mul_comm] using (vecMul_flatMatrix p v (fun Z F => (u F Z : ℚ)) Z).symm
  calc
    _ = Matrix.vecMul (fun Z : Points => k Z.1) E ⟨X,hX⟩ := by
      simpa only [k, E, mul_one] using (vecMul_flatMatrix p k (fun _ _ => 1) ⟨X,hX⟩).symm
    _ = v X := by rw [hk, Matrix.vecMul_vecMul, he, Matrix.vecMul_one]

end FiniteIncidence

section Incidence

local notation "FlatSpace" => Submodule ℝ (B →₀ ℝ)

local notation "FlatIndex" => {X : FlatSpace // P2T1.IsFlat cs X}

omit [Fintype B] in
private theorem isCFlat_all_reflections (X : FlatSpace) :
    IsCFlat cs (reflsOf cs ⊥) X ↔ P2T1.IsFlat cs X := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, fun t ht => (hA t ht).1, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, fun t ht => ⟨hA t ht, bot_le⟩, rfl⟩

private noncomputable abbrev componentWeight (Y X : FlatSpace) (q : Set W → ℚ) : ℚ :=
  ∏ᶠ (C) (_ : IsComp cs Y C), q C ^ dimXC cs C X

end Incidence

section Translation

open Classical

open Polynomial

local notation "S" => Submodule ℝ (B →₀ ℝ)

local notation "Flats" => {X : S // P2T1.IsFlat cs X}

variable [Fintype W]

private noncomputable local instance componentIndexFintype (Y : S) : Fintype (CompIndex cs Y) :=
  Fintype.ofFinite _

private noncomputable local instance flatIndexFintype : Fintype Flats := (finite_flats cs).fintype

omit [Fintype W] in
private theorem component_rank_difference (A : Set W) (X : S) :
    dimXC cs A X = Module.finrank ℝ (PC cs A X) - Module.finrank ℝ (interH cs A) := by
  have hd : Module.finrank ℝ (PC cs A X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs A X).finrank_le
  unfold dimXC rankC
  omega

private theorem exists_positive_coordinate {Y X : S} (hY : P2T1.IsFlat cs Y)
    (hX : P2T1.IsFlat cs X) (hYX : Y < X) :
    ∃ D : CompIndex cs Y, 0 < dimXC cs D.1 X := by
  by_contra! hn
  apply hYX.ne
  rw [← iInf_component_PC cs hY (le_refl Y), ← iInf_component_PC cs hX hYX.le]
  apply iInf_congr
  intro D
  rw [PC_at_base cs D.2]
  apply Submodule.eq_of_le_of_finrank_le (interH_le_cflat cs (PC_isCFlat cs D.1 X))
  have hd := hn D
  rw [component_rank_difference] at hd
  omega

private theorem dimensions_after_cut {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (D : CompIndex cs Y) {t : W} (ht : t ∈ D.1) (hn : ¬ X ≤ PRINTBR.fixSp cs t) :
    dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) + 1 = dimXC cs D.1 X ∧
    ∀ A : CompIndex cs Y, A ≠ D → dimXC cs A.1 (X ⊓ PRINTBR.fixSp cs t) = dimXC cs A.1 X := by
  have he := cut_coordinates cs hX hYX D ht D
  rw [ite_eq_left rfl] at he
  have hb := Submodule.finrank_mono (interH_le_cflat cs (PC_isCFlat cs D.1 (X ⊓ PRINTBR.fixSp cs t)))
  have hf := finrank_cut cs (X := PC cs D.1 X) (comp_subset cs D.2 ht).1
    (fun h => hn ((le_PC cs _ _).trans h))
  have hh := congrArg (fun Z : S => Module.finrank ℝ Z) he
  constructor
  · rw [component_rank_difference, component_rank_difference]
    omega
  · intro A ha
    have h := cut_coordinates cs hX hYX D ht A
    rw [ite_eq_right ha] at h
    rw [component_rank_difference, component_rank_difference, h]

omit [Fintype B] in
private theorem sum_over_components {K : Type*} [AddCommMonoid K] (Y : S) (f : W → K) :
    (∑ D : CompIndex cs Y, ∑ t ∈ (Set.toFinite D.1).toFinset, f t) =
      ∑ t ∈ (Set.toFinite (reflsOf cs Y)).toFinset, f t := by
  let s := fun D : CompIndex cs Y => (Set.toFinite D.1).toFinset
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (CompIndex cs Y))) s := by
    intro D _ A _ hDA
    exact Finset.disjoint_left.mpr fun _ ht ha => hDA
      (comp_eq_of_common cs D A ((Set.toFinite D.1).mem_toFinset.mp ht) ((Set.toFinite A.1).mem_toFinset.mp ha))
  have he : Finset.univ.biUnion s = (Set.toFinite (reflsOf cs Y)).toFinset := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, s, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨D, ht⟩ => comp_subset cs D.2 ht, comp_of_refl cs⟩
  rw [← he, Finset.sum_biUnion hdis]

private noncomputable def linearFactor (q : Set W → ℝ) (A : Set W) : Polynomial ℝ :=
  Polynomial.C (q A) + Polynomial.X * Polynomial.C (coxNumC cs A : ℝ)

private noncomputable def polyEntry (q : Set W → ℝ) (Y X : S) : Polynomial ℝ :=
  if Y ≤ X then ∏ D : CompIndex cs Y, linearFactor cs q D.1 ^ dimXC cs D.1 X else 0

private theorem polyEntry_zero_eval (Y X : Flats) :
    (polyEntry cs (fun _ => 0) Y.1 X.1).eval 0 = if Y = X then 1 else 0 := by
  by_cases he : Y = X
  · subst X
    have hd (D : CompIndex cs Y.1) : dimXC cs D.1 Y.1 = 0 := dimXC_at_base cs D.2
    simp [polyEntry, hd]
  · rw [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · obtain ⟨D, hd⟩ := exists_positive_coordinate cs Y.2 X.2
        (lt_of_le_of_ne hYX (fun h => he (Subtype.ext h)))
      rw [polyEntry, ite_eq_left hYX, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ D)
      simp [linearFactor, zero_pow hd.ne']
    · simp [polyEntry, hYX]

private noncomputable def cutTerm (f : S → Polynomial ℝ) (X : S) (t : W) : Polynomial ℝ :=
  if cs.IsReflection t ∧ ¬ X ≤ PRINTBR.fixSp cs t then
    Polynomial.C (normalWeight cs X t) * f (X ⊓ PRINTBR.fixSp cs t) else 0

private theorem polyEntry_derivative (q : Set W → ℝ) (Y X : S) (hX : P2T1.IsFlat cs X) :
    derivative (polyEntry cs q Y X) = ∑ t : W, cutTerm cs (polyEntry cs q Y) X t := by
  by_cases hYX : Y ≤ X
  · let p := fun D : CompIndex cs Y => linearFactor cs q D.1
    let d := fun D : CompIndex cs Y => dimXC cs D.1 X
    let low := fun D : CompIndex cs Y =>
      (∏ A ∈ Finset.univ.erase D, p A ^ d A) * p D ^ (d D - 1)
    have dh (D : CompIndex cs Y) : derivative (p D) = Polynomial.C (coxNumC cs D.1 : ℝ) := by
      simp [p, linearFactor, Polynomial.derivative_mul]
    have cut (D : CompIndex cs Y) {t : W} (ht : t ∈ D.1) :
        Polynomial.C (normalWeight cs X t) * low D = cutTerm cs (polyEntry cs q Y) X t := by
      obtain ⟨hr, hYt⟩ := comp_subset cs D.2 ht
      by_cases hXt : X ≤ PRINTBR.fixSp cs t
      · simp [cutTerm, hXt, normalWeight_zero cs X hXt]
      · rw [cutTerm, ite_eq_left ⟨hr, hXt⟩, polyEntry, ite_eq_left (le_inf hYX hYt)]
        apply congrArg (fun v : Polynomial ℝ => Polynomial.C (normalWeight cs X t) * v)
        obtain ⟨hc, ho⟩ := dimensions_after_cut cs hX hYX D ht hXt
        have hd : d D - 1 = dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) := by dsimp [d]; omega
        calc
          low D = (∏ A ∈ Finset.univ.erase D, p A ^ dimXC cs A.1 (X ⊓ PRINTBR.fixSp cs t)) *
              p D ^ dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) := by
            dsimp only [low]
            rw [hd]
            congr 1
            apply Finset.prod_congr rfl
            intro A hA
            rw [ho A (Finset.mem_erase.mp hA).1]
          _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ D)
    calc
      derivative (polyEntry cs q Y X) =
          ∑ D : CompIndex cs Y, Polynomial.C ((coxNumC cs D.1 : ℝ) * (d D : ℝ)) * low D := by
        rw [polyEntry, ite_eq_left hYX, Polynomial.derivative_prod_finset]
        apply Finset.sum_congr rfl
        intro D _
        change (∏ A ∈ Finset.univ.erase D, p A ^ d A) * derivative (p D ^ d D) = _
        rw [Polynomial.derivative_pow, dh, map_mul]
        dsimp only [low]
        ring
      _ = ∑ D : CompIndex cs Y, ∑ t ∈ (Set.toFinite D.1).toFinset,
            cutTerm cs (polyEntry cs q Y) X t := by
        apply Finset.sum_congr rfl
        intro D _
        dsimp only [d]
        rw [← component_projected_trace cs hX hYX D.2, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t ht => cut D ((Set.toFinite D.1).mem_toFinset.mp ht)
      _ = _ := by
        rw [sum_over_components]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        by_cases h : cs.IsReflection t ∧ ¬ X ≤ PRINTBR.fixSp cs t
        · have hn : ¬ Y ≤ X ⊓ PRINTBR.fixSp cs t := fun hy => ht
            ((Set.toFinite (reflsOf cs Y)).mem_toFinset.mpr ⟨h.1, hy.trans inf_le_right⟩)
          simp [cutTerm, h, polyEntry, hn]
        · simp [cutTerm, h]
  · rw [polyEntry, ite_eq_right hYX, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have hn : ¬ Y ≤ X ⊓ PRINTBR.fixSp cs t := fun h => hYX (h.trans inf_le_left)
    simp [cutTerm, polyEntry, hn]

private theorem polyEntry_convolution (q : Set W → ℝ) (Y X : Flats) :
    polyEntry cs q Y.1 X.1 =
      ∑ Z : Flats, Polynomial.C ((polyEntry cs q Y.1 Z.1).eval 0) *
        polyEntry cs (fun _ => 0) Z.1 X.1 := by
  let v (Z : Flats) := (polyEntry cs q Y.1 Z.1).eval 0
  let rhs (U : S) := ∑ Z : Flats, Polynomial.C (v Z) * polyEntry cs (fun _ => 0) Z.1 U
  have hrhs (U : S) (hU : P2T1.IsFlat cs U) :
      derivative (rhs U) = ∑ t : W, cutTerm cs rhs U t := by
    calc
      _ = ∑ Z : Flats, Polynomial.C (v Z) * ∑ t : W, cutTerm cs (polyEntry cs (fun _ => 0) Z.1) U t := by
        rw [show derivative (rhs U) = _ from Polynomial.derivative_sum]
        apply Finset.sum_congr rfl
        intro Z _
        rw [Polynomial.derivative_C_mul, polyEntry_derivative cs _ Z.1 U hU]
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : cs.IsReflection t ∧ ¬ U ≤ PRINTBR.fixSp cs t
        · simp only [cutTerm, ite_eq_left ht, rhs, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro Z _
          ring
        · simp [cutTerm, ht]
  have hzero (U : Flats) : (rhs U.1).eval 0 = v U := by
    simp only [rhs, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, polyEntry_zero_eval]
    simp [mul_ite]
  suffices h : ∀ n (U : Flats), Module.finrank ℝ U.1 = n → polyEntry cs q Y.1 U.1 = rhs U.1 from
    h _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hdim
    have hd : derivative (polyEntry cs q Y.1 U.1) = derivative (rhs U.1) := by
      rw [polyEntry_derivative cs _ _ _ U.2, hrhs _ U.2]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : cs.IsReflection t ∧ ¬ U.1 ≤ PRINTBR.fixSp cs t
      · have hflat := (isCFlat_all_reflections cs (U.1 ⊓ PRINTBR.fixSp cs t)).mp
          (cflat_cut cs ((isCFlat_all_reflections cs U.1).mpr U.2) ⟨ht.1, bot_le⟩)
        let A : Flats := ⟨U.1 ⊓ PRINTBR.fixSp cs t, hflat⟩
        have hcut := finrank_cut cs ht.1 ht.2
        have hh : Module.finrank ℝ A.1 < n := by
          change Module.finrank ℝ (U.1 ⊓ PRINTBR.fixSp cs t : S) < n
          omega
        simp only [cutTerm, ite_eq_left ht]
        exact congrArg (fun w : Polynomial ℝ => Polynomial.C (normalWeight cs U.1 t) * w) (ih _ hh A rfl)
      · simp [cutTerm, ht]
    apply sub_eq_zero.mp
    have hc := Polynomial.eq_C_of_derivative_eq_zero (p := polyEntry cs q Y.1 U.1 - rhs U.1)
      (by rw [map_sub, hd, sub_self])
    rw [hc, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, hzero U]
    simp [v]

private theorem eval_polyEntry_rat (q : Set W → ℚ) (Y X : S) (m : ℤ) :
    (polyEntry cs (fun A => (q A : ℝ)) Y X).eval (m : ℝ) =
      if Y ≤ X then (componentWeight cs Y X (fun A => q A + (m : ℚ) * coxNumC cs A) : ℝ) else 0 := by
  by_cases hYX : Y ≤ X
  · rw [polyEntry, ite_eq_left hYX, ite_eq_left hYX, Polynomial.eval_prod, componentWeight,
      ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
    push_cast
    apply Finset.prod_congr rfl
    intro D _
    simp [linearFactor]
    rw [mul_comm (coxNumC cs D.1 : ℝ) (m : ℝ)]
  · simp [polyEntry, hYX]

private theorem projected_normals (Y X : S) (hY : P2T1.IsFlat cs Y) (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (q : Set W → ℚ) (m : ℤ) :
    (∏ᶠ (A) (_ : IsComp cs Y A), (q A + (m : ℚ) * coxNumC cs A) ^ dimXC cs A X) =
      ∑ᶠ (Z) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X),
        (∏ᶠ (A) (_ : IsComp cs Y A), q A ^ dimXC cs A Z) * Bm cs Z X m := by
  have ev0 (Z : Flats) :
      (polyEntry cs (fun A => (q A : ℝ)) Y Z.1).eval 0 =
        if Y ≤ Z.1 then (componentWeight cs Y Z.1 q : ℝ) else 0 := by
    simpa only [Int.cast_zero, zero_mul, add_zero] using eval_polyEntry_rat cs q Y Z.1 0
  have evB (Z : Flats) : (polyEntry cs (fun _ => 0) Z.1 X).eval (m : ℝ) = (Bm cs Z.1 X m : ℝ) := by
    by_cases hZX : Z.1 ≤ X <;>
      simpa [Bm, componentWeight, hZX] using eval_polyEntry_rat cs (fun _ => 0) Z.1 X m
  have h := congrArg (Polynomial.eval (m : ℝ))
    (polyEntry_convolution cs (fun A => (q A : ℝ)) ⟨Y, hY⟩ ⟨X, hX⟩)
  change (polyEntry cs (fun A => (q A : ℝ)) Y X).eval (m : ℝ) =
    (∑ Z : Flats, Polynomial.C ((polyEntry cs (fun A => (q A : ℝ)) Y Z.1).eval 0) *
      polyEntry cs (fun _ => 0) Z.1 X).eval (m : ℝ) at h
  rw [eval_polyEntry_rat, ite_eq_left hYX, Polynomial.eval_finsetSum] at h
  change componentWeight cs Y X _ = intervalSum (P2T1.IsFlat cs) Y X (fun Z => componentWeight cs Y Z q * Bm cs Z X m)
  rw [intervalSum_eq]
  apply Rat.cast_injective (α := ℝ)
  rw [h]
  push_cast
  apply Finset.sum_congr rfl
  intro Z _
  rw [Polynomial.eval_mul, Polynomial.eval_C, ev0, evB]
  by_cases hYZ : Y ≤ Z.1 <;> by_cases hZX : Z.1 ≤ X <;> simp [hYZ, hZX, Bm]

end Translation

section ProperSum

open Classical

local notation "Space" => Submodule ℝ (B →₀ ℝ)

variable [Fintype W] [DecidableEq W]

/-- Translate the column of the flat matrix from an arbitrary scalar origin. -/
theorem shifted_flat_column (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {X : Space} (hX : P2T1.IsFlat cs X) (q : ℚ) (a : ℕ) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ X),
      q ^ Module.finrank ℝ Z * Bm cs Z X (a : ℤ)) =
      (q + (a : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ X := by
  have h := projected_normals cs ⊥ X (bot_isFlat cs χ) hX bot_le (fun _ => q) (a : ℤ)
  simp only [bot_le, true_and, isComp_bot_iff cs hirr, finprod_cond_eq_left,
    coxNumC_all_reflections cs hirr χ, Int.cast_natCast,
    dimXC_all_reflections cs χ hX] at h
  rw [h]
  apply finsum_mem_congr (s := {Z : Space | P2T1.IsFlat cs Z ∧ Z ≤ X}) rfl
  intro Z hZ
  rw [dimXC_all_reflections cs χ hZ.1]

theorem signed_flat_column (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) :
    (∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F),
      ((-1 : ℚ) ^ Module.finrank ℝ Y - 1) * Bm cs Y F (a : ℤ)) =
      ((a : ℚ) * P2L2.hC χ - 1) ^ Module.finrank ℝ F -
      ((a : ℚ) * P2L2.hC χ + 1) ^ Module.finrank ℝ F := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  have hm := shifted_flat_column cs χ hirr hF (-1) a
  have hp := shifted_flat_column cs χ hirr hF 1 a
  rw [sum_subtype_filter] at hm hp ⊢
  rw [sub_eq_neg_add ((a : ℚ) * P2L2.hC χ) 1, ← hm, add_comm ((a : ℚ) * P2L2.hC χ) 1, ← hp,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  by_cases h : Y.1 ≤ F <;> simp [h, sub_mul]

private theorem recover_flat_count {μ} (hμ : P2T1.IsMobius cs μ)
    (f : Space → ℚ) {X : Space} (hX : P2T1.IsFlat cs X) :
    (∑ᶠ (F : Space) (_ : P2T1.IsFlat cs F ∧ F ≤ X),
      (μ X F : ℚ) * ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), f Z) = f X := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let M₀ := flatMatrix (P2T1.IsFlat cs) (fun Y F => (μ F Y : ℚ))
  let v (Z : {Z : Space // P2T1.IsFlat cs Z}) := f Z.1
  let s (F : Space) := ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), f Z
  have hv : (fun F : {Z : Space // P2T1.IsFlat cs Z} => s F.1) = Matrix.vecMul v E := by
    funext F
    simpa only [s, E, v, mul_one] using
      (vecMul_flatMatrix (P2T1.IsFlat cs) f (fun _ _ => 1) F).symm
  have hinv : E * M₀ = 1 := mobius_right_inverse (P2T1.IsFlat cs) hμ
  calc
    _ = Matrix.vecMul (fun F : {Z : Space // P2T1.IsFlat cs Z} => s F.1) M₀ ⟨X, hX⟩ := by
      simpa only [s, M₀, mul_comm] using
        (vecMul_flatMatrix (P2T1.IsFlat cs) s (fun Y F => (μ F Y : ℚ)) ⟨X, hX⟩).symm
    _ = _ := by rw [hv, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]

private theorem cast_chiX (μ : Space → Space → ℤ) (X : Space) (t : ℤ) :
    (P2T1.chiX cs μ X t : ℚ) =
      ∑ᶠ (F : Space) (_ : P2T1.IsFlat cs F ∧ F ≤ X),
        (μ X F : ℚ) * (t : ℚ) ^ Module.finrank ℝ F := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  rw [P2T1.chiX, sum_subtype_filter, sum_subtype_filter, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z.1 ≤ X <;> simp [h]

private noncomputable abbrev parabolicChains [DecidableEq B] (χ : F16.Bicolouring cs)
    (U : Finset B) (Z : Space) (a : ℕ) : ℤ :=
  ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
    if P2L2.SameType cs Z (PRINTBR.fixSp cs u.1) ∧ v.1 = P2L3.gU χ U
    then (P2L3.zetaU χ U ^ a) u v else 0

private noncomputable abbrev properCount [DecidableEq B] (χ : F16.Bicolouring cs)
    (Z : Space) (a : ℕ) : ℤ :=
  ∑ U ∈ Finset.univ.erase (∅ : Finset B), (-1) ^ U.card * parabolicChains cs χ U Z a

private noncomputable abbrev normalizedCount [DecidableEq B] (χ : F16.Bicolouring cs)
    (Z : Space) (a : ℕ) : ℚ :=
  (properCount cs χ Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)

private theorem pointwise_order_ne_zero (X : Space) : (P2T1.cardWX cs X : ℚ) ≠ 0 := by
  have ex : ({u : W | ∀ x ∈ X, F16.CoxeterSystem.geometricRepresentation cs u x = x} : Set W).Nonempty := by
    refine ⟨1, fun x _ => ?_⟩
    rw [map_one]
    rfl
  have pos := (Set.ncard_pos (Set.toFinite _)).2 ex
  unfold P2T1.cardWX
  exact_mod_cast pos.ne'

/-- Mobius inversion recovers the typed count from its sum on subflats.
    The needed column counts have no characteristic polynomials or Mobius coefficients. -/
theorem proper_sum_of_flat_incidence [DecidableEq B] (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) {μ} (hμ : P2T1.IsMobius cs μ)
    {X : Space} (hX : P2T1.IsFlat cs X) (a : ℕ)
    (hinc : ∀ F : Space, P2T1.IsFlat cs F → F ≤ X →
      (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedCount cs χ Z a) =
      ∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F),
        ((-1 : ℚ) ^ Module.finrank ℝ Y - 1) * Bm cs Y F (a : ℤ)) :
    (∑ U ∈ Finset.univ.erase (∅ : Finset B),
      P2L3.sU (Module.finrank ℝ X) U * parabolicChains cs χ U X a) * P2T1.cardN cs X =
    (-1) ^ Module.finrank ℝ X *
      (P2T1.chiX cs μ X ((a : ℤ) * P2L2.hC χ - 1) -
       P2T1.chiX cs μ X ((a : ℤ) * P2L2.hC χ + 1)) * P2T1.cardWX cs X := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  let t : ℤ := (a : ℤ) * P2L2.hC χ
  have hcard : normalizedCount cs χ X a =
      (P2T1.chiX cs μ X (t - 1) : ℚ) - (P2T1.chiX cs μ X (t + 1) : ℚ) := by
    rw [← recover_flat_count cs hμ (fun Z => normalizedCount cs χ Z a) hX,
      cast_chiX, cast_chiX, sum_subtype_filter, sum_subtype_filter, sum_subtype_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro F _
    by_cases hFX : F.1 ≤ X
    · simp only [ite_eq_left hFX, hinc F.1 F.2 hFX, signed_flat_column cs χ hirr F.2 a]
      push_cast [t]
      ring
    · simp [hFX]
  have hc : properCount cs χ X a * P2T1.cardN cs X =
      (P2T1.chiX cs μ X (t - 1) - P2T1.chiX cs μ X (t + 1)) * P2T1.cardWX cs X := by
    exact_mod_cast (div_eq_iff (pointwise_order_ne_zero cs X)).mp hcard
  have hs : (∑ U ∈ Finset.univ.erase (∅ : Finset B),
      P2L3.sU (Module.finrank ℝ X) U * parabolicChains cs χ U X a) =
      (-1) ^ Module.finrank ℝ X * properCount cs χ X a := by
    simp only [properCount, P2L3.sU, pow_add, Finset.mul_sum, mul_assoc]
  rw [hs, mul_assoc, hc, ← mul_assoc]

section ChamberFaces

open Classical PRINTBR

variable [DecidableEq B]

private theorem deleted_length {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (U : Finset B) :
    PRINTBR.reflLen cs (P2L3.gU χ U) + U.card = Fintype.card B := by
  classical
  let A (b : Bool) := Finset.univ.filter (fun i : B => χ.colour i=b ∧ i ∉ U)
  let l := (A true).toList ++ (A false).toList
  have disj : Disjoint (A true) (A false) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Bool.noConfusion ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
  have nodup : l.Nodup := List.nodup_append'.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,
    fun i hi hj => Finset.disjoint_left.mp disj (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj)⟩
  have root (j : Fin l.length) : F9.IsPosRootOf cs (cs.simple (l.get j)) (F9.simpleRoot (l.get j)) := by
    refine ⟨⟨⟨1,l.get j,by simp⟩,fun i => ?_⟩,⟨1,l.get j,by simp,by simp⟩⟩
    rw [F9.simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  have independent : LinearIndependent ℝ (fun j : Fin l.length => F9.simpleRoot (l.get j)) :=
    (Finsupp.linearIndependent_single_one ℝ B).comp _ (List.nodup_iff_injective_get.mp nodup)
  have len := (F9.carter_reduced_iff_linearIndependent cs _ _ root).mpr independent
  have word : (List.ofFn fun j : Fin l.length => cs.simple (l.get j)) = l.map cs.simple :=
    List.ofFn_getElem_eq_map l cs.simple
  rw [word] at len
  have prod : (l.map cs.simple).prod=P2L3.gU χ U := by simp [l,A,P2L3.gU,List.prod_append]
  have union : A true ∪ A false=Finset.univ \ U := by ext i; cases hc : χ.colour i <;> simp [A,hc]
  rw [prod] at len
  change PRINTBR.reflLen cs (P2L3.gU χ U)=l.length at len
  rw [len]
  change ((A true).toList++(A false).toList).length+U.card=Fintype.card B
  rw [List.length_append,Finset.length_toList,Finset.length_toList,← Finset.card_union_of_disjoint disj,
    union,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U),Finset.card_univ]

private theorem sameType_finrank {X Y : Submodule ℝ (B →₀ ℝ)} (h : P2L2.SameType cs X Y) :
    Module.finrank ℝ Y = Module.finrank ℝ X := by
  obtain ⟨w, rfl⟩ := h
  let e := LinearEquiv.ofBijective (HXPRINTBR.sg cs w)
    ⟨(show Function.LeftInverse (HXPRINTBR.sg cs w⁻¹) (HXPRINTBR.sg cs w) from
      HXPRINTBR.sg_inv_sg cs w).injective,
     fun y => ⟨HXPRINTBR.sg cs w⁻¹ y, HXPRINTBR.sg_sg_inv cs w y⟩⟩
  exact e.finrank_map_eq X

private theorem absOrd_self (u : W) : PRINTBR.absOrd cs u u := by
  have h : reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  simp [absOrd, h]

private theorem eq_of_absOrd_of_eq_length {u v : W} (huv : absOrd cs u v)
    (h : reflLen cs u = reflLen cs v) : u = v := by
  unfold absOrd at huv
  have hz : reflLen cs (u⁻¹ * v) = 0 := by omega
  obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cs (u⁻¹ * v)
  have he : l = [] := List.length_eq_zero_iff.mp (hl.trans hz)
  have one : u⁻¹ * v = 1 := by simpa [he] using hp.symm
  simpa [← mul_assoc] using (congrArg (u * ·) one).symm

theorem deleted_fixed_dimension (χ : F16.Bicolouring cs) (U : Finset B) :
    Module.finrank ℝ (fixSp cs (P2L3.gU χ U)) = U.card := by
  have len := deleted_length cs χ U
  have car : reflLen cs (P2L3.gU χ U) + Module.finrank ℝ (fixSp cs (P2L3.gU χ U)) =
      Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
  omega

private theorem fundamental_weights_independent {ω : B → B →₀ ℝ}
    (hω : F8.IsFundamentalWeights M ω) : LinearIndependent ℝ ω := by
  apply linearIndependent_iff'.mpr
  intro s f hs i hi
  have hj := congrArg (F8.CoxeterMatrix.geometricForm M (F8.simpleRoot i)) hs
  have dual (j : B) : F8.CoxeterMatrix.geometricForm M (F8.simpleRoot i) (ω j) =
      if i = j then 1 else 0 := hω j i
  simpa [map_sum, map_smul, dual, mul_ite, hi] using hj

/-- The fixed space of the deleted product is the span of the corresponding chamber face. -/
theorem deleted_fixed_space (χ : F16.Bicolouring cs) {ω : B → B →₀ ℝ}
    (hω : F8.IsFundamentalWeights M ω) (U : Finset B) :
    fixSp cs (P2L3.gU χ U) = Submodule.span ℝ (ω '' (U : Set B)) := by
  let H := F8.parabolic cs (U : Set B)ᶜ
  have piece (b : Bool) :
      ((Finset.univ.filter (fun j : B => χ.colour j = b ∧ j ∉ U)).toList.map cs.simple).prod ∈ H := by
    apply H.list_prod_mem
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact Subgroup.subset_closure (Set.mem_image_of_mem _ (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.2)
  have mem : P2L3.gU χ U ∈ H := H.mul_mem (piece true) (piece false)
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact HXPRINTBR.mem_fix.mpr (((F8.fixer_fundamentalWeights cs hω (U : Set B) _).mpr mem) i hi)
  · have hi := (fundamental_weights_independent hω).comp
        (fun i : U => (i : B)) Subtype.val_injective
    have hd := finrank_span_eq_card hi
    have hr : Set.range (fun i : U => ω i.val) = ω '' (U : Set B) := by
      ext v
      exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hv⟩ => ⟨⟨i, hi⟩, hv⟩⟩
    rw [deleted_fixed_dimension cs χ U]
    change Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : U => ω i.val)) = Fintype.card U at hd
    rw [hr, Fintype.card_coe] at hd
    exact hd.ge

/-- At the largest possible deleted rank the only potential first member is the top of the interval. -/
theorem parabolic_chains_at_dimension_bound (χ : F16.Bicolouring cs)
    (U : Finset B) (Z : Space) (a : ℕ) (hd : Module.finrank ℝ Z ≤ U.card) :
    parabolicChains cs χ U Z a =
      if P2L2.SameType cs Z (fixSp cs (P2L3.gU χ U)) then 1 else 0 := by
  let I := P2L3.NCU χ U
  let c : I := ⟨P2L3.gU χ U, absOrd_self cs _⟩
  let A := P2L3.zetaU χ U
  have only (u : I) (h : P2L2.SameType cs Z (fixSp cs u.val)) : u = c := by
    have hc : reflLen cs u.val + Module.finrank ℝ (fixSp cs u.val) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs u.val
    rw [sameType_finrank cs h] at hc
    have hle : reflLen cs u.val ≤ reflLen cs (P2L3.gU χ U) := Nat.le.intro u.property
    have len := deleted_length cs χ U
    exact Subtype.ext (eq_of_absOrd_of_eq_length cs u.property (by
      change reflLen cs u.val = reflLen cs (P2L3.gU χ U)
      omega))
  have row (v : I) : A c v = (1 : Matrix I I ℤ) c v := by
    by_cases hv : c = v
    · subst v
      simp [A, P2L3.zetaU, absOrd_self]
    · have no : ¬ absOrd cs c.val v.val := by
        intro h
        have h₁ : reflLen cs c.val ≤ reflLen cs v.val := Nat.le.intro h
        have h₂ : reflLen cs v.val ≤ reflLen cs c.val := Nat.le.intro v.property
        exact hv (Subtype.ext (eq_of_absOrd_of_eq_length cs h (le_antisymm h₁ h₂)))
      simp [A, P2L3.zetaU, no, hv]
  have power (j : ℕ) (v : I) : (A ^ j) c v = (1 : Matrix I I ℤ) c v := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [row]
      simpa only [← Matrix.mul_apply, one_mul] using
        (show ((1 : Matrix I I ℤ) * A ^ j) c v = _ from by rw [one_mul, ih])
  unfold parabolicChains
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c]
    · by_cases h : P2L2.SameType cs Z (fixSp cs c.val)
      · change (if _ then (A ^ a) c c else 0) = _
        rw [if_pos ⟨h, rfl⟩, power, Matrix.one_apply_eq]
        exact (if_pos h).symm
      · exact (if_neg (fun q => h q.1)).trans (if_neg h).symm
    · intro v _ hv
      exact if_neg fun h => hv (Subtype.ext h.2)
    · simp
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => if_neg fun h => hu (only u h.1)
  · simp

private noncomputable abbrev normalizedParabolic (χ : F16.Bicolouring cs)
    (U : Finset B) (Z : Space) (a : ℕ) : ℚ :=
  (parabolicChains cs χ U Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)

private noncomputable abbrev chamberIncidence (χ : F16.Bicolouring cs)
    (U : Finset B) (F : Space) : ℚ :=
  ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
    if P2L2.SameType cs Z (fixSp cs (P2L3.gU χ U))
    then (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ) else 0

private theorem chamberIncidence_zero_of_lt (χ : F16.Bicolouring cs) {U : Finset B}
    {Y : Space} (h : Module.finrank ℝ Y < U.card) : chamberIncidence cs χ U Y = 0 := by
  apply finsum_mem_eq_zero_of_forall_eq_zero (s := {Z : Space | P2T1.IsFlat cs Z ∧ Z ≤ Y})
  intro Z hZ
  apply if_neg
  intro ht
  have hd := (deleted_fixed_dimension cs χ U).symm.trans (sameType_finrank cs ht)
  exact (not_le_of_gt h) (hd.trans_le (Submodule.finrank_mono hZ.2))

/-- The per-parabolic incidence formula holds without induction at and above the dimension bound. -/
theorem parabolic_incidence_at_dimension_bound (χ : F16.Bicolouring cs) (U : Finset B)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) (hd : Module.finrank ℝ F ≤ U.card) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedParabolic cs χ U Z a) =
    ∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F), chamberIncidence cs χ U Y * Bm cs Y F (a : ℤ) := by
  have left :
      (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedParabolic cs χ U Z a) =
      chamberIncidence cs χ U F := by
    apply finsum_mem_congr (s := {Z : Space | P2T1.IsFlat cs Z ∧ Z ≤ F}) rfl
    intro Z hZ
    have hK := parabolic_chains_at_dimension_bound cs χ U Z a ((Submodule.finrank_mono hZ.2).trans hd)
    by_cases h : P2L2.SameType cs Z (fixSp cs (P2L3.gU χ U)) <;> simp [hK, h, normalizedParabolic]
  rw [left]
  symm
  have diag : Bm cs F F (a : ℤ) = 1 := by
    simp only [Bm, ite_eq_left le_rfl]
    apply finprod_mem_eq_one_of_forall_eq_one (s := {C : Set W | IsComp cs F C})
    intro C hC
    rw [dimXC_at_base cs hC, pow_zero]
  classical
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  rw [sum_subtype_filter, Finset.sum_eq_single (⟨F, hF⟩ : {Z : Space // P2T1.IsFlat cs Z})]
  · simp [diag]
  · intro Y _ ne
    by_cases h : Y.1 ≤ F
    · have lt : Y.1 < F := lt_of_le_of_ne h (fun e => ne (Subtype.ext e))
      have hi := chamberIncidence_zero_of_lt cs χ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le hd)
      simp [h, hi]
    · simp [h]
  · simp

/-- Reindexing the chamber faces and then inverting the sum over subflats.  Only proper
    deletions strictly below the dimension of the subflat require a parabolic count. -/
theorem proper_sum_of_chamber_incidence (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ} (hμ : P2T1.IsMobius cs μ) {X : Space} (hX : P2T1.IsFlat cs X) (a : ℕ)
    (parabolic : ∀ (U : Finset B), U ≠ ∅ → ∀ F : Space, P2T1.IsFlat cs F → F ≤ X →
      U.card < Module.finrank ℝ F →
      (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedParabolic cs χ U Z a) =
      ∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F), chamberIncidence cs χ U Y * Bm cs Y F (a : ℤ))
    (faces : ∀ Y : Space, P2T1.IsFlat cs Y → Y ≤ X →
      (∑ U ∈ Finset.univ.erase (∅ : Finset B), (-1 : ℚ) ^ U.card * chamberIncidence cs χ U Y) =
      (-1 : ℚ) ^ Module.finrank ℝ Y - 1) :
    (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU (Module.finrank ℝ X) U *
      parabolicChains cs χ U X a) * P2T1.cardN cs X =
    (-1) ^ Module.finrank ℝ X *
      (P2T1.chiX cs μ X ((a : ℤ) * P2L2.hC χ - 1) -
       P2T1.chiX cs μ X ((a : ℤ) * P2L2.hC χ + 1)) * P2T1.cardWX cs X := by
  apply proper_sum_of_flat_incidence cs χ hirr hμ hX a
  intro F hF hFX
  let D := Finset.univ.erase (∅ : Finset B)
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  let down := Finset.univ.filter (fun Z : {Z : Space // P2T1.IsFlat cs Z} => Z.1 ≤ F)
  have restricted (f : Space → ℚ) :
      (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), f Z) = ∑ Z ∈ down, f Z.1 := by
    rw [sum_subtype_filter, Finset.sum_filter]
  have expansion (Z : Space) :
      normalizedCount cs χ Z a = ∑ U ∈ D, (-1 : ℚ) ^ U.card * normalizedParabolic cs χ U Z a := by
    have alg (K : Finset B → ℤ) (n w : ℤ) :
        ((∑ U ∈ D, (-1 : ℤ) ^ U.card * K U : ℤ) : ℚ) * n / w =
        ∑ U ∈ D, (-1 : ℚ) ^ U.card * ((K U : ℚ) * n / w) := by
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro U _
      ring
    exact alg (fun U => parabolicChains cs χ U Z a) _ _
  rw [restricted, restricted]
  calc
    _ = ∑ U ∈ D, (-1 : ℚ) ^ U.card * ∑ Z ∈ down, normalizedParabolic cs χ U Z.1 a := by
      simp_rw [expansion, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ U ∈ D, (-1 : ℚ) ^ U.card * ∑ Z ∈ down, chamberIncidence cs χ U Z.1 * Bm cs Z.1 F (a : ℤ) := by
      apply Finset.sum_congr rfl
      intro U hU
      congr 1
      by_cases lt : U.card < Module.finrank ℝ F
      · simpa only [restricted] using parabolic U (Finset.mem_erase.mp hU).1 F hF hFX lt
      · simpa only [restricted] using parabolic_incidence_at_dimension_bound cs χ U hF a (le_of_not_gt lt)
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Z hZ
      rw [← faces Z.1 Z.2 ((Finset.mem_filter.mp hZ).2.trans hFX), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro U _
      ring

section Geometry

local notation "V" => B →₀ ℝ

local notation "σ" => HXPRINTBR.sg cs

local notation "φ" => fun i : B => F8.CoxeterMatrix.geometricForm M (F8.simpleRoot i)

private noncomputable abbrev translate (g : W) (F : Space) := F.map (σ g)

private theorem translate_mul (a b : W) (F : Space) :
    translate cs (a * b) F = translate cs a (translate cs b F) := by
  unfold translate
  rw [← Submodule.map_comp, HXPRINTBR.sg]
  rw [map_mul]
  rfl

private theorem translate_one (F : Space) : translate cs 1 F = F := by
  unfold translate HXPRINTBR.sg
  rw [map_one]
  exact Submodule.map_id _

private theorem mem_translate_iff (g : W) (z : V) (F : Space) :
    z ∈ translate cs g F ↔ σ g⁻¹ z ∈ F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change σ g⁻¹ (σ g v) ∈ F
    rw [HXPRINTBR.sg_inv_sg]
    exact hv
  · intro h
    exact ⟨_, h, HXPRINTBR.sg_sg_inv cs g z⟩

private theorem conj_fix_mem (g t : W) (z : V) :
    z ∈ fixSp cs (g*t*g⁻¹) ↔ σ g⁻¹ z ∈ fixSp cs t := by
  simp only [HXPRINTBR.mem_fix, HXPRINTBR.sg_mul]
  constructor
  · intro h
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) h
  · intro h
    rw [h, HXPRINTBR.sg_sg_inv]

private theorem translate_flat (g : W) {F : Space} (hF : P2T1.IsFlat cs F) :
    P2T1.IsFlat cs (translate cs g F) := by
  obtain ⟨A, hA, hF⟩ := hF
  refine ⟨A.image (fun t => g*t*g⁻¹), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact HXPRINTBR.isRefl_conj cs g (hA t ht)
  · ext z
    rw [mem_translate_iff, hF]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (conj_fix_mem cs g t z).2 (h t ht)
    · intro h t ht
      exact (conj_fix_mem cs g t z).1 (h _ (Finset.mem_image_of_mem _ ht))

private theorem regular_point (F : Space) :
    ∃ z ∈ F, ∀ g : W, z ∈ fixSp cs g → F ≤ fixSp cs g := by
  let I := {g : W // ¬ F ≤ fixSp cs g}
  let P (g : I) : Submodule ℝ F := (fixSp cs g.1).comap F.subtype
  have proper (g : I) : P g ≠ ⊤ := by
    intro he
    apply g.2
    intro z hz
    have : (⟨z,hz⟩ : F) ∈ P g := he ▸ Submodule.mem_top
    exact this
  have hex : ∃ z : F, ∀ g : I, z ∉ P g :=
    Submodule.exists_forall_notMem_of_forall_ne_top (K := ℝ) (M := ↥F) (ι := I) P proper
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, z.2, fun g hg => ?_⟩
  by_contra h
  exact hz ⟨g,h⟩ hg

private noncomputable abbrev facePoint (ω : B → V) (U : Finset B) : V := ∑ i ∈ U, ω i

private theorem weight_coordinates {ω : B → V} (hω : F8.IsFundamentalWeights M ω)
    (U : Finset B) (i : B) : φ i (facePoint ω U) = if i ∈ U then 1 else 0 := by
  have dual (j : B) : φ i (ω j) = if i = j then 1 else 0 := hω j i
  simp [facePoint, map_sum, dual]

private theorem weights_of_dominant_point {ω : B → V} (hω : F8.IsFundamentalWeights M ω)
    {F : Space} (hF : P2T1.IsFlat cs F) {z : V} (hz : z ∈ F)
    (dom : z ∈ F8.closedChamber M) {i : B} (hi : φ i z ≠ 0) : ω i ∈ F := by
  have incl : F8.parabolic cs (F8.wallIndices M z) ≤ F8.parabolic cs ({i} : Set B)ᶜ :=
    Subgroup.closure_mono (Set.image_mono (by
      intro j hj hij
      exact hi ((Set.mem_singleton_iff.mp hij) ▸ hj)))
  obtain ⟨A, _, rfl⟩ := hF
  simp only [Submodule.mem_iInf] at hz ⊢
  intro t ht
  have mem := (F8.fix_iff_mem_parabolic cs dom t).mp (HXPRINTBR.mem_fix.mp (hz t ht))
  exact HXPRINTBR.mem_fix.mpr (((F8.fixer_fundamentalWeights cs hω {i} t).mpr (incl mem)) i rfl)

private theorem facePoint_mem_iff {ω : B → V} (hω : F8.IsFundamentalWeights M ω)
    {F : Space} (hF : P2T1.IsFlat cs F) (U : Finset B) :
    facePoint ω U ∈ F ↔ ∀ i ∈ U, ω i ∈ F := by
  constructor
  · intro hz i hi
    have hc : facePoint ω U ∈ F8.closedChamber M := by
      intro j
      rw [weight_coordinates hω]
      split <;> norm_num
    exact weights_of_dominant_point cs hω hF hz hc (by rw [weight_coordinates hω, if_pos hi]; norm_num)
  · exact fun h => F.sum_mem h

private theorem fix_facePoint_iff {ω : B → V} (hω : F8.IsFundamentalWeights M ω)
    (U : Finset B) (g : W) :
    σ g (facePoint ω U) = facePoint ω U ↔ ∀ i ∈ U, σ g (ω i) = ω i := by
  have dom : facePoint ω U ∈ F8.closedChamber M := by
    intro i
    rw [weight_coordinates hω]
    split <;> norm_num
  have wall : F8.wallIndices M (facePoint ω U) = (U : Set B)ᶜ := by
    ext i
    change (φ i (facePoint ω U) = 0) ↔ i ∉ U
    rw [weight_coordinates hω]
    by_cases hi : i ∈ U <;> simp [hi]
  exact (F8.fix_iff_mem_parabolic cs dom g).trans (wall ▸ (F8.fixer_fundamentalWeights cs hω (U : Set B) g).symm)

include cs in
private theorem weights_expand {ω : B → V} (hω : F8.IsFundamentalWeights M ω) (z : V) :
    z = ∑ i : B, (φ i z) • ω i := by
  apply sub_eq_zero.mp
  apply F8.CH.eq_zero_of_form_simpleRoot_eq_zero (F8.geometricForm_pos cs)
  intro i
  have dual (j : B) : φ i (ω j) = if i = j then 1 else 0 := hω j i
  simp [map_sub, map_sum, map_smul, dual, mul_ite]

private theorem deleted_is_flat (χ : F16.Bicolouring cs) (U : Finset B) :
    P2T1.IsFlat cs (fixSp cs (P2L3.gU χ U)) := by
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  let S := Finset.univ \ U
  refine ⟨S.image cs.simple, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact cs.isReflection_simple i
  · apply le_antisymm
    · apply le_iInf fun t => le_iInf fun ht => ?_
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have hj' : j ∉ U := (Finset.mem_sdiff.mp hj).2
      rw [deleted_fixed_space cs χ hω U]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      apply HXPRINTBR.mem_fix.mpr
      apply ((F8.fixer_fundamentalWeights cs hω (U : Set B) _).mpr _) i hi
      exact Subgroup.subset_closure (Set.mem_image_of_mem cs.simple hj')
    · intro z hz
      simp only [Submodule.mem_iInf] at hz
      have fixed (l : List B) (h : ∀ j ∈ l, j ∉ U) : σ (l.map cs.simple).prod z = z := by
        induction l with
        | nil => exact HXPRINTBR.sg_one cs z
        | cons j l ih =>
          rw [List.map_cons, List.prod_cons, HXPRINTBR.sg_mul, ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
          exact HXPRINTBR.mem_fix.mp (hz _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ j, h j List.mem_cons_self⟩)))
      have piece (b : Bool) := fixed (Finset.univ.filter (fun j : B => χ.colour j = b ∧ j ∉ U)).toList
        (fun j hj => (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.2)
      exact HXPRINTBR.mem_fix.mpr (by rw [P2L3.gU, HXPRINTBR.sg_mul, piece false, piece true])

private theorem translate_le_iff (g : W) (A F : Space) :
    translate cs g A ≤ F ↔ A ≤ translate cs g⁻¹ F := by
  constructor
  · intro h z hz
    apply (mem_translate_iff cs _ _ _).mpr
    simpa only [inv_inv] using h (Submodule.mem_map_of_mem hz : σ g z ∈ translate cs g A)
  · intro h z hz
    obtain ⟨v, hv, rfl⟩ := hz
    simpa only [inv_inv] using (mem_translate_iff cs g⁻¹ v F).mp (h hv)

private theorem face_span_in_flat (χ : F16.Bicolouring cs) {ω : B → V}
    (hω : F8.IsFundamentalWeights M ω) (U : Finset B) (g : W) {F : Space} (hF : P2T1.IsFlat cs F) :
    translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F ↔ σ g (facePoint ω U) ∈ F := by
  rw [translate_le_iff, deleted_fixed_space cs χ hω, Submodule.span_le]
  have eqv : ω '' (U : Set B) ⊆ (translate cs g⁻¹ F : Set V) ↔
      ∀ i ∈ U, ω i ∈ translate cs g⁻¹ F := Set.image_subset_iff
  rw [eqv, ← facePoint_mem_iff cs hω (translate_flat cs _ hF), mem_translate_iff, inv_inv]

private theorem cardN_sum (F : Space) :
    (P2T1.cardN cs F : ℚ) = ∑ g : W, if translate cs g F = F then (1 : ℚ) else 0 := by
  let H := Finset.univ.filter (fun g : W => translate cs g F = F)
  have he : {g : W | translate cs g F = F} = (H : Set W) := by ext g; simp [H]
  unfold P2T1.cardN
  change ((({g : W | translate cs g F = F}).ncard : ℤ) : ℚ) = _
  rw [he, Set.ncard_coe_finset]
  simp [H]

private theorem cardWX_sum (F : Space) :
    (P2T1.cardWX cs F : ℚ) = ∑ g : W, if ∀ x ∈ F, σ g x = x then (1 : ℚ) else 0 := by
  let H := Finset.univ.filter (fun g : W => ∀ x ∈ F, σ g x = x)
  have he : {g : W | ∀ x ∈ F, σ g x = x} = (H : Set W) := by ext g; simp [H]
  unfold P2T1.cardWX
  change ((({g : W | ∀ x ∈ F, σ g x = x}).ncard : ℤ) : ℚ) = _
  rw [he, Set.ncard_coe_finset]
  simp [H]

private theorem cardWX_translate (g : W) (F : Space) :
    (P2T1.cardWX cs (translate cs g F) : ℚ) = (P2T1.cardWX cs F : ℚ) := by
  have hconj (t : W) : (∀ x ∈ translate cs g F, σ (g*t*g⁻¹) x = x) ↔ ∀ z ∈ F, σ t z = z := by
    constructor
    · intro h z hz
      have eq := h (σ g z) (Submodule.mem_map_of_mem hz)
      simpa only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) eq
    · rintro h _ ⟨z,hz,rfl⟩
      change σ (g*t*g⁻¹) (σ g z) = σ g z
      rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul, h z hz]
  rw [cardWX_sum, cardWX_sum]
  let f (t : W) : ℚ := if ∀ x ∈ translate cs g F, σ t x = x then 1 else 0
  calc
    _ = ∑ t : W, f ((MulAut.conj g) t) := ((MulAut.conj g).toEquiv.sum_comp f).symm
    _ = _ := by simp only [f, MulAut.conj_apply, hconj]

/-- Counting the group elements taking one subspace to another gives the setwise stabilizer
    whenever the two subspaces have the same type. -/
theorem transporter_count (A Z : Space) :
    (∑ g : W, if translate cs g A = Z then (1 : ℚ) else 0) =
      if P2L2.SameType cs Z A then (P2T1.cardN cs Z : ℚ) else 0 := by
  by_cases ht : P2L2.SameType cs Z A
  · rw [if_pos ht, cardN_sum]
    obtain ⟨b,rfl⟩ := ht
    let f (g : W) : ℚ := if translate cs g Z = Z then 1 else 0
    change (∑ g : W, if translate cs g (translate cs b Z) = Z then (1 : ℚ) else 0) = ∑ g, f g
    simp_rw [← translate_mul]
    exact Equiv.sum_comp (Equiv.mulRight b) f
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    intro e
    apply ht
    refine ⟨g⁻¹, ?_⟩
    change A = translate cs g⁻¹ Z
    rw [← e, ← translate_mul, inv_mul_cancel, translate_one]

private theorem orbit_sum_in_flat (A F : Space) (hA : P2T1.IsFlat cs A) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
      if P2L2.SameType cs Z A then (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ) else 0) =
      (∑ g : W, if translate cs g A ≤ F then (1 : ℚ) else 0) / (P2T1.cardWX cs A : ℚ) := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  have fiber (Z : Space) :
      (if P2L2.SameType cs Z A then (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ) else 0) =
      (∑ g : W, if translate cs g A = Z then (1 : ℚ) else 0) / (P2T1.cardWX cs A : ℚ) := by
    rw [transporter_count]
    by_cases h : P2L2.SameType cs Z A
    · simp only [if_pos h]
      obtain ⟨b,hb⟩ := h
      change A = translate cs b Z at hb
      rw [hb, cardWX_translate]
    · simp [h]
  rw [sum_subtype_filter]
  let down := Finset.univ.filter (fun Z : {Z : Space // P2T1.IsFlat cs Z} => Z.1 ≤ F)
  rw [← Finset.sum_filter]
  change (∑ Z ∈ down, if P2L2.SameType cs Z.1 A then _ else _) = _
  simp_rw [fiber]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  let Y : {Z : Space // P2T1.IsFlat cs Z} := ⟨translate cs g A, translate_flat cs g hA⟩
  have eq (Z : {Z : Space // P2T1.IsFlat cs Z}) : translate cs g A = Z.1 ↔ Y = Z :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  simp only [eq, Finset.sum_ite_eq]
  simp [down, Y]

theorem chamberIncidence_as_cosets (χ : F16.Bicolouring cs) (U : Finset B) (F : Space) :
    chamberIncidence cs χ U F =
      (∑ g : W, if translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F then (1 : ℚ) else 0) /
      (P2T1.cardWX cs (fixSp cs (P2L3.gU χ U)) : ℚ) :=
  orbit_sum_in_flat cs _ F (deleted_is_flat cs χ U)

private theorem small_parameter {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, a i ≠ 0 → |t * b i| < |a i| := by
  classical
  let S := ∑ i, |b i / a i|
  have hs : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hp : 0 < S + 1 := by linarith
  refine ⟨(S+1)⁻¹, inv_pos.mpr hp, ?_⟩
  intro i hi
  have hb : |b i / a i| ≤ S := Finset.single_le_sum (fun j _ => abs_nonneg (b j / a j)) (Finset.mem_univ i)
  rw [abs_div] at hb
  have h := (div_lt_iff₀ (abs_pos.mpr hi)).mp (lt_of_le_of_lt hb (lt_add_one S))
  rw [abs_mul, abs_of_pos (inv_pos.mpr hp), mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hp]
  linarith

private theorem perturb_sign {x b t : ℝ} (ht : 0 < t) (h : x ≠ 0 → |t*b| < |x|) :
    (0 ≤ x + t*b ↔ 0 ≤ x ∧ (x = 0 → 0 ≤ b)) ∧
    (x + t*b = 0 ↔ x = 0 ∧ b = 0) := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · have bnd := (abs_lt.mp (h hn.ne)).2
    rw [abs_of_neg hn] at bnd
    have neg : x + t*b < 0 := by linarith
    simp [not_le.mpr hn, not_le.mpr neg, neg.ne, hn.ne]
  · simp [ht.le, ht.ne', mul_nonneg_iff_of_pos_left ht]
  · have bnd := (abs_lt.mp (h hp.ne')).1
    rw [abs_of_pos hp] at bnd
    have pos : 0 < x + t*b := by linarith
    simp [hp.le, pos.le, hp.ne', pos.ne']

/-- A small displacement into the chambers meeting a face can be chosen simultaneously
    for all translates, preserving the pointwise stabilizer of its carrier flat. -/
private theorem perturb_in_flat {F : Space} {v y : V} (hv : v ∈ F) (hy : y ∈ F)
    (reg : ∀ g : W, v ∈ fixSp cs g → F ≤ fixSp cs g) :
    ∃ z ∈ F, (∀ g : W, z ∈ fixSp cs g → F ≤ fixSp cs g) ∧
      ∀ g : W, σ g z ∈ F8.closedChamber M ↔
        σ g y ∈ F8.closedChamber M ∧ ∀ i : B, φ i (σ g y) = 0 → 0 ≤ φ i (σ g v) := by
  let vals (x : V) : (W × B) ⊕ (W × B) → ℝ :=
    Sum.elim (fun gi => φ gi.2 (σ gi.1 x)) (fun gi => (σ gi.1 x) gi.2 - x gi.2)
  obtain ⟨t, ht, h⟩ := small_parameter (vals y) (vals v)
  let z := y + t • v
  refine ⟨z, F.add_mem hy (F.smul_mem _ hv), ?_, ?_⟩
  · intro g hg
    apply reg g
    apply HXPRINTBR.mem_fix.mpr
    ext i
    apply sub_eq_zero.mp
    have e := congrArg (fun x : V => x i) (HXPRINTBR.mem_fix.mp hg)
    change (σ g (y+t•v)) i = (y+t•v) i at e
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e
    have he : vals y (.inr (g,i)) + t * vals v (.inr (g,i)) = 0 := by
      dsimp [vals]
      linarith
    exact (((perturb_sign ht (h (.inr (g,i)))).2.mp he).2)
  · intro g
    have each (i : B) : (0 ≤ φ i (σ g z)) ↔
        0 ≤ φ i (σ g y) ∧ (φ i (σ g y) = 0 → 0 ≤ φ i (σ g v)) := by
      simpa only [vals, Sum.elim_inl, z, map_add, map_smul, smul_eq_mul] using
        (perturb_sign ht (h (.inl (g,i)))).1
    exact ⟨fun e => ⟨fun i => ((each i).mp (e i)).1, fun i => ((each i).mp (e i)).2⟩,
      fun ⟨e₁,e₂⟩ i => (each i).mpr ⟨e₁ i,e₂ i⟩⟩

private theorem only_dominant_translate {x : V} (hx : x ∈ F8.closedChamber M) (g : W) :
    σ g x ∈ F8.closedChamber M ↔ σ g x = x := by
  exact ⟨fun hg => F8.eq_of_mem_closedChamber cs hx hg, fun e => e.symm ▸ hx⟩

private theorem count_dominant {F : Space} {z : V} (hz : z ∈ F)
    (reg : ∀ g : W, z ∈ fixSp cs g → F ≤ fixSp cs g) :
    (∑ g : W, if σ g z ∈ F8.closedChamber M then (1 : ℚ) else 0) = (P2T1.cardWX cs F : ℚ) := by
  obtain ⟨a, ha⟩ := F8.exists_mem_closedChamber cs z
  have test (g : W) : σ (a*g) z ∈ F8.closedChamber M ↔ ∀ x ∈ F, σ g x = x := by
    have eq : σ (a*g*a⁻¹) (σ a z) = σ (a*g) z := by rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg]
    constructor
    · intro hg
      have hfix := (only_dominant_translate cs ha _).mp (eq.symm ▸ hg)
      have hg' : σ g z = z := by
        change σ (a*g*a⁻¹) (σ a z) = σ a z at hfix
        rw [eq, HXPRINTBR.sg_mul] at hfix
        simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ a⁻¹) hfix
      exact fun x hx => HXPRINTBR.mem_fix.mp (reg g (HXPRINTBR.mem_fix.mpr hg') hx)
    · intro hg
      rw [HXPRINTBR.sg_mul, hg z hz]
      exact ha
  let f (g : W) : ℚ := if σ g z ∈ F8.closedChamber M then 1 else 0
  calc
    _ = ∑ g : W, f (a*g) := (Equiv.sum_comp (Equiv.mulLeft a) f).symm
    _ = _ := by rw [cardWX_sum]; simp only [f, test]

private noncomputable abbrev weightsIn (ω : B → V) (F : Space) (g : W) : Finset B :=
  Finset.univ.filter (fun i => ω i ∈ translate cs g F)

private noncomputable abbrev negativeCoordinates (v : V) (g : W) : Finset B :=
  Finset.univ.filter (fun i : B => φ i (σ g v) < 0)

private theorem sum_by_image {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (q : β → Prop) [DecidablePred q] (wt : α → ℚ) :
    (∑ a, if q (f a) then wt a else 0) =
    ∑ y ∈ (Finset.univ.image f).filter q, ∑ a, if f a = y then wt a else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : q (f a) <;> simp [h]

private theorem face_point_stabilizer (χ : F16.Bicolouring cs) {ω : B → V}
    (hω : F8.IsFundamentalWeights M ω) (U : Finset B) :
    (∑ g : W, if σ g (facePoint ω U) = facePoint ω U then (1 : ℚ) else 0) =
      (P2T1.cardWX cs (fixSp cs (P2L3.gU χ U)) : ℚ) := by
  rw [cardWX_sum]
  apply Finset.sum_congr rfl
  intro g _
  have eq : (∀ z ∈ fixSp cs (P2L3.gU χ U), σ g z = z) ↔ fixSp cs (P2L3.gU χ U) ≤ fixSp cs g :=
    ⟨fun h z hz => HXPRINTBR.mem_fix.mpr (h z hz), fun h z hz => HXPRINTBR.mem_fix.mp (h hz)⟩
  have iff : ω '' (U : Set B) ⊆ (fixSp cs g : Set V) ↔ ∀ i ∈ U, σ g (ω i) = ω i :=
    ⟨fun h i hi => HXPRINTBR.mem_fix.mp (h (Set.mem_image_of_mem _ hi)),
      fun h _ ⟨i,hi,e⟩ => e ▸ HXPRINTBR.mem_fix.mpr (h i hi)⟩
  have rhs : (∀ z ∈ fixSp cs (P2L3.gU χ U), σ g z = z) ↔ ∀ i ∈ U, σ g (ω i) = ω i := by
    rw [eq, deleted_fixed_space cs χ hω, Submodule.span_le]
    exact iff
  simp only [rhs, fix_facePoint_iff cs hω]

private theorem negative_subset (v : V) (g : W) (U : Finset B) :
    negativeCoordinates cs v g ⊆ U ↔ ∀ i ∉ U, 0 ≤ φ i (σ g v) := by
  constructor
  · intro h i hi
    exact le_of_not_gt fun hn => hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  · intro h i hi
    by_contra hn
    exact (not_lt_of_ge (h i hn)) (Finset.mem_filter.mp hi).2

private theorem weights_subset (ω : B → V) (hω : F8.IsFundamentalWeights M ω)
    {F : Space} (hF : P2T1.IsFlat cs F) (g : W) (U : Finset B) :
    U ⊆ weightsIn cs ω F g ↔ σ g⁻¹ (facePoint ω U) ∈ F := by
  rw [← mem_translate_iff cs g, facePoint_mem_iff cs hω (translate_flat cs g hF)]
  exact ⟨fun h i hi => (Finset.mem_filter.mp (h hi)).2,
    fun h i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi⟩⟩

private theorem perturbed_face_count (χ : F16.Bicolouring cs) {ω : B → V}
    (hω : F8.IsFundamentalWeights M ω) {F : Space} (hF : P2T1.IsFlat cs F)
    {v : V} (hv : v ∈ F) (reg : ∀ g : W, v ∈ fixSp cs g → F ≤ fixSp cs g) (U : Finset B) :
    chamberIncidence cs χ U F * (P2T1.cardWX cs F : ℚ) =
      ∑ g : W, if negativeCoordinates cs v g ⊆ U ∧ U ⊆ weightsIn cs ω F g then (1 : ℚ) else 0 := by
  let p := facePoint ω U
  let f (g : W) := σ g⁻¹ p
  let O := (Finset.univ.image f).filter (fun y => y ∈ F)
  let A := fixSp cs (P2L3.gU χ U)
  let wt (g : W) : ℚ := if negativeCoordinates cs v g ⊆ U then 1 else 0
  have dom : p ∈ F8.closedChamber M := by
    intro i
    change 0 ≤ φ i (facePoint ω U)
    rw [weight_coordinates hω]
    split <;> norm_num
  have orbit (y : V) (hy : y ∈ O) : ∃ b : W, f b = y := by
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
    exact ⟨b, hb⟩
  have moves (g : W) (y : V) : f g = y ↔ σ g y = p := by
    constructor
    · rintro rfl
      exact HXPRINTBR.sg_sg_inv cs g p
    · intro h
      change σ g⁻¹ p = y
      rw [← h, HXPRINTBR.sg_inv_sg]
  have totals (y : V) (hy : y ∈ O) : (∑ g : W, if f g = y then (1 : ℚ) else 0) =
      (P2T1.cardWX cs A : ℚ) := by
    obtain ⟨b, hb⟩ := orbit y hy
    let test (g : W) : ℚ := if σ g p = p then 1 else 0
    calc
      _ = ∑ g : W, test (g*b⁻¹) := by
        apply Finset.sum_congr rfl
        intro g _
        simp only [moves, ← hb, f, test, HXPRINTBR.sg_mul]
      _ = ∑ g, test g := Equiv.sum_comp (Equiv.mulRight b⁻¹) test
      _ = _ := face_point_stabilizer cs χ hω U
  have owners (y : V) (hy : y ∈ O) : (∑ g : W, if f g = y then wt g else 0) =
      (P2T1.cardWX cs F : ℚ) := by
    obtain ⟨b, hb⟩ := orbit y hy
    obtain ⟨z, hz, regular, lex⟩ := perturb_in_flat cs hv (Finset.mem_filter.mp hy).2 reg
    rw [← count_dominant cs hz regular]
    apply Finset.sum_congr rfl
    intro g _
    have rep : σ (g*b⁻¹) p = σ g y := by rw [HXPRINTBR.sg_mul, ← hb]
    have d : σ g y ∈ F8.closedChamber M ↔ f g = y := by
      rw [moves, ← rep]
      exact only_dominant_translate cs dom _
    rw [lex, d]
    by_cases he : f g = y
    · have e := (moves g y).mp he
      simp only [he, if_true, true_and, e, p, weight_coordinates hω, wt, negative_subset]
      congr 1
      apply propext
      simp
    · simp [he]
  have n : (∑ g : W, if f g ∈ F then (1 : ℚ) else 0) = (O.card : ℚ) * (P2T1.cardWX cs A : ℚ) := by
    rw [sum_by_image f (fun y => y ∈ F) (fun _ => 1)]
    change (∑ y ∈ O, _) = _
    simp only [Finset.sum_congr rfl totals, Finset.sum_const, nsmul_eq_mul]
  have s : (∑ g : W, if f g ∈ F then wt g else 0) = (O.card : ℚ) * (P2T1.cardWX cs F : ℚ) := by
    rw [sum_by_image f (fun y => y ∈ F) wt]
    change (∑ y ∈ O, _) = _
    simp only [Finset.sum_congr rfl owners, Finset.sum_const, nsmul_eq_mul]
  have cosets := chamberIncidence_as_cosets cs χ U F
  have numerator :
      (∑ g : W, if translate cs g A ≤ F then (1 : ℚ) else 0) = ∑ g : W, if f g ∈ F then 1 else 0 := by
    simp_rw [show ∀ g : W, translate cs g A ≤ F ↔ σ g p ∈ F from
      fun g => face_span_in_flat cs χ hω U g hF]
    exact (Equiv.sum_comp (Equiv.inv W) (fun g : W => if σ g p ∈ F then (1 : ℚ) else 0)).symm
  change chamberIncidence cs χ U F = (∑ g : W, if translate cs g A ≤ F then (1 : ℚ) else 0) / _ at cosets
  rw [cosets, numerator, n, mul_div_cancel_right₀ _ (pointwise_order_ne_zero cs A), ← s]
  apply Finset.sum_congr rfl
  intro g _
  have hg : U ⊆ weightsIn cs ω F g ↔ f g ∈ F := weights_subset cs ω hω hF g U
  by_cases h₁ : f g ∈ F <;> by_cases h₂ : negativeCoordinates cs v g ⊆ U <;> simp [hg, h₁, h₂, wt]

private theorem boolean_interval_sign (L I : Finset B) :
    (∑ U : Finset B, if L ⊆ U ∧ U ⊆ I then (-1 : ℚ) ^ U.card else 0) =
      if L = I then (-1 : ℚ) ^ I.card else 0 := by
  classical
  by_cases same : L = I
  · subst I
    have h (U : Finset B) : L ⊆ U ∧ U ⊆ L ↔ L = U :=
      ⟨fun a => Finset.Subset.antisymm a.1 a.2, fun e => e ▸ ⟨le_rfl, le_rfl⟩⟩
    simp only [h, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [if_neg same]
  by_cases sub : L ⊆ I
  · have hn : ¬ I ⊆ L := fun h => same (Finset.Subset.antisymm sub h)
    obtain ⟨j,hj,out⟩ := Finset.not_subset.mp hn
    let S := Finset.univ.filter (fun U : Finset B => L ⊆ U ∧ U ⊆ I)
    let flip (U : Finset B) := if j ∈ U then U.erase j else insert j U
    rw [← Finset.sum_filter]
    change ∑ U ∈ S, (-1 : ℚ) ^ U.card = 0
    apply Finset.sum_involution (fun U _ => flip U)
    · intro U _
      by_cases hi : j ∈ U
      · rw [show flip U = U.erase j from if_pos hi, ← Finset.card_erase_add_one hi, pow_succ]
        ring
      · rw [show flip U = insert j U from if_neg hi, Finset.card_insert_of_notMem hi, pow_succ]
        ring
    · intro U _ _ he
      by_cases hi : j ∈ U
      · have : j ∉ flip U := by simp [flip, hi]
        exact this (he.symm ▸ hi)
      · have : j ∈ flip U := by simp [flip, hi]
        exact hi (he ▸ this)
    · intro U hu
      obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hu).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hi : j ∈ U
      · rw [show flip U = U.erase j from if_pos hi]
        exact ⟨fun i hit => Finset.mem_erase.mpr ⟨fun e => out (e ▸ hit), h₁ hit⟩,
          Finset.Subset.trans (Finset.erase_subset _ _) h₂⟩
      · rw [show flip U = insert j U from if_neg hi]
        exact ⟨Finset.Subset.trans h₁ (Finset.subset_insert _ _), Finset.insert_subset hj h₂⟩
    · intro U _
      by_cases hjU : j ∈ U <;> simp [flip, hjU]
  · apply Finset.sum_eq_zero
    intro U _
    exact if_neg fun ⟨h₁,h₂⟩ => sub (Finset.Subset.trans h₁ h₂)

private theorem simple_fixes_iff_coord_zero (i : B) (z : V) :
    σ (cs.simple i) z = z ↔ φ i z = 0 := by
  refine ⟨?_, F8.CH.simple_apply_of_form_eq_zero cs⟩
  intro h
  change F8.CoxeterSystem.geometricRepresentation cs (cs.simple i) z = z at h
  rw [F8.Bridge.geometricRepresentation_simple_apply, sub_eq_self] at h
  have he := (smul_eq_zero.mp h).resolve_right (F8.Bridge.simpleRoot_ne_zero i)
  linarith

private theorem regular_wall {F : Space} {v : V}
    (reg : ∀ g : W, v ∈ fixSp cs g → F ≤ fixSp cs g) (g : W) (i : B)
    (hi : φ i (σ g v) = 0) {z : V} (hz : z ∈ translate cs g F) : φ i z = 0 := by
  let t := g⁻¹ * cs.simple i * g
  have hv : v ∈ fixSp cs t := by
    apply HXPRINTBR.mem_fix.mpr
    change σ (g⁻¹ * cs.simple i * g) v = v
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, (simple_fixes_iff_coord_zero cs i _).mpr hi,
      HXPRINTBR.sg_inv_sg]
  obtain ⟨y,hy,rfl⟩ := hz
  have he := HXPRINTBR.mem_fix.mp (reg t hv hy)
  apply (simple_fixes_iff_coord_zero cs i _).mp
  change σ (cs.simple i) (σ g y) = σ g y
  simpa only [t, HXPRINTBR.sg_mul, HXPRINTBR.sg_sg_inv] using congrArg (σ g) he

private theorem inactive_coordinates {ω : B → V} (hω : F8.IsFundamentalWeights M ω)
    {F : Space} (hF : P2T1.IsFlat cs F) {v : V} (hv : v ∈ F) (g : W)
    (h : negativeCoordinates cs v g ⊆ weightsIn cs ω F g) :
    ∀ i ∉ weightsIn cs ω F g, φ i (σ g v) = 0 := by
  let I := weightsIn cs ω F g
  let z := σ g v - ∑ j ∈ I, (φ j (σ g v)) • ω j
  have hz : z ∈ translate cs g F := (translate cs g F).sub_mem (Submodule.mem_map_of_mem hv)
    ((translate cs g F).sum_mem fun j hj => (translate cs g F).smul_mem _ (Finset.mem_filter.mp hj).2)
  have coords (i : B) : φ i z = if i ∈ I then 0 else φ i (σ g v) := by
    have dual (j : B) : φ i (ω j) = if i = j then 1 else 0 := hω j i
    by_cases hi : i ∈ I <;> simp [z, map_sub, map_sum, map_smul, dual, mul_ite, hi]
  have dom : z ∈ F8.closedChamber M := by
    intro i
    rw [coords]
    split_ifs with hi
    · rfl
    · exact (negative_subset cs v g I).mp h i hi
  intro i hi
  by_contra ne
  have hn : φ i z ≠ 0 := by rwa [coords, if_neg hi]
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    weights_of_dominant_point cs hω (translate_flat cs g hF) hz dom hn⟩)

private theorem surviving_chambers {ω : B → V} (hω : F8.IsFundamentalWeights M ω)
    {F : Space} (hF : P2T1.IsFlat cs F) {v : V} (hv : v ∈ F)
    (reg : ∀ g : W, v ∈ fixSp cs g → F ≤ fixSp cs g) (g : W) :
    negativeCoordinates cs v g = weightsIn cs ω F g ↔ σ g (-v) ∈ F8.closedChamber M := by
  constructor
  · intro eq i
    change 0 ≤ φ i (σ g (-v))
    rw [map_neg, map_neg, neg_nonneg]
    by_cases hi : i ∈ weightsIn cs ω F g
    · exact ((Finset.mem_filter.mp (eq.symm ▸ hi : i ∈ negativeCoordinates cs v g)).2).le
    · exact (inactive_coordinates cs hω hF hv g eq.le i hi).le
  · intro dom
    ext i
    simp only [negativeCoordinates, weightsIn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hn
      apply weights_of_dominant_point cs hω (translate_flat cs g hF)
        (Submodule.mem_map_of_mem (F.neg_mem hv)) dom
      simpa only [map_neg, neg_ne_zero] using hn.ne
    · intro hi
      have hn := dom i
      change 0 ≤ φ i (σ g (-v)) at hn
      rw [map_neg, map_neg, neg_nonneg] at hn
      apply lt_of_le_of_ne hn
      intro e
      have hz := regular_wall cs reg g i e hi
      rw [show φ i (ω i) = 1 from (hω i i).trans (if_pos rfl)] at hz
      exact one_ne_zero hz

private theorem surviving_dimension (χ : F16.Bicolouring cs) {ω : B → V}
    (hω : F8.IsFundamentalWeights M ω) {F : Space} (hF : P2T1.IsFlat cs F) {v : V}
    (hv : v ∈ F) (reg : ∀ g : W, v ∈ fixSp cs g → F ≤ fixSp cs g) (g : W)
    (sub : negativeCoordinates cs v g ⊆ weightsIn cs ω F g) :
    (weightsIn cs ω F g).card = Module.finrank ℝ F := by
  let I := weightsIn cs ω F g
  have he : Submodule.span ℝ (ω '' (I : Set B)) = translate cs g F := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro z hz
      rw [weights_expand cs hω z]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i ∈ I
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi))
      · have zero := regular_wall cs reg g i (inactive_coordinates cs hω hF hv g sub i hi) hz
        simp [zero]
  rw [show weightsIn cs ω F g = I from rfl, ← deleted_fixed_dimension cs χ I,
    deleted_fixed_space cs χ hω, he]
  exact sameType_finrank cs ⟨g,rfl⟩

theorem chamber_euler (χ : F16.Bicolouring cs) {F : Space} (hF : P2T1.IsFlat cs F) :
    (∑ U : Finset B, (-1 : ℚ) ^ U.card * chamberIncidence cs χ U F) =
      (-1 : ℚ) ^ Module.finrank ℝ F := by
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  obtain ⟨v,hv,reg⟩ := regular_point cs F
  have regNeg (g : W) (hg : -v ∈ fixSp cs g) : F ≤ fixSp cs g := reg g (by simpa using (fixSp cs g).neg_mem hg)
  apply mul_right_cancel₀ (pointwise_order_ne_zero cs F)
  rw [Finset.sum_mul]
  simp_rw [mul_assoc, perturbed_face_count cs χ hω hF hv reg, Finset.mul_sum]
  rw [Finset.sum_comm, ← count_dominant cs (F.neg_mem hv) regNeg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp only [mul_ite, mul_one, mul_zero]
  rw [boolean_interval_sign]
  by_cases he : negativeCoordinates cs v g = weightsIn cs ω F g
  · rw [if_pos he, if_pos ((surviving_chambers cs hω hF hv reg g).mp he),
      surviving_dimension cs χ hω hF hv reg g he.le]
  · rw [if_neg he, if_neg (fun h => he ((surviving_chambers cs hω hF hv reg g).mpr h))]

private theorem chamberIncidence_empty (χ : F16.Bicolouring cs) (F : Space) :
    chamberIncidence cs χ ∅ F = 1 := by
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  have he : fixSp cs (P2L3.gU χ ∅) = ⊥ := by rw [deleted_fixed_space cs χ hω]; simp
  rw [chamberIncidence_as_cosets, he, cardWX_sum]
  simp [translate, Fintype.card_ne_zero]

theorem proper_chamber_euler (χ : F16.Bicolouring cs) {F : Space} (hF : P2T1.IsFlat cs F) :
    (∑ U ∈ Finset.univ.erase (∅ : Finset B), (-1 : ℚ) ^ U.card * chamberIncidence cs χ U F) =
      (-1 : ℚ) ^ Module.finrank ℝ F - 1 := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Finset B))
    (fun U => (-1 : ℚ) ^ U.card * chamberIncidence cs χ U F) (Finset.mem_univ ∅)
  rw [chamber_euler cs χ hF] at h
  simpa [chamberIncidence_empty] using (eq_sub_of_add_eq h)

private noncomputable abbrev component_powers (Y F : Space) (a : ℕ) : ℚ :=
  ∏ᶠ (C : Set W) (_ : IsComp cs Y C), (1 + (a : ℚ) * coxNumC cs C) ^ dimXC cs C F

private theorem component_column {Y F : Space} (hY : P2T1.IsFlat cs Y) (hF : P2T1.IsFlat cs F)
    (hle : Y ≤ F) (a : ℕ) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ F), Bm cs Z F (a : ℤ)) =
      component_powers cs Y F a := by
  simpa only [one_pow, finprod_one, one_mul, Int.cast_natCast, component_powers] using
    (projected_normals cs Y F hY hF hle (fun _ => (1 : ℚ)) (a : ℤ)).symm

theorem chamber_column_as_component_powers (χ : F16.Bicolouring cs) (U : Finset B)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) :
    (∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ F), chamberIncidence cs χ U Y * Bm cs Y F (a : ℤ)) =
    (∑ g : W, if translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F then
      component_powers cs (translate cs g (fixSp cs (P2L3.gU χ U))) F a else 0) /
      (P2T1.cardWX cs (fixSp cs (P2L3.gU χ U)) : ℚ) := by
  let A := fixSp cs (P2L3.gU χ U)
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  let down := Finset.univ.filter (fun Z : {Z : Space // P2T1.IsFlat cs Z} => Z.1 ≤ F)
  rw [sum_subtype_filter, ← Finset.sum_filter]
  change (∑ Y ∈ down, _) = _
  have inner (g : W) : (∑ Y ∈ down, if translate cs g A ≤ Y.1 then Bm cs Y.1 F (a : ℤ) else 0) =
      if translate cs g A ≤ F then component_powers cs (translate cs g A) F a else 0 := by
    by_cases le : translate cs g A ≤ F
    · rw [if_pos le, ← component_column cs (translate_flat cs g (deleted_is_flat cs χ U)) hF le a,
        sum_subtype_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Y _
      by_cases h₁ : translate cs g A ≤ Y.1 <;> by_cases h₂ : Y.1 ≤ F <;>
        simp only [A] at h₁ ⊢ <;> simp [h₁,h₂]
    · rw [if_neg le]
      apply Finset.sum_eq_zero
      intro Y hy
      exact if_neg fun h => le (h.trans (Finset.mem_filter.mp hy).2)
  calc
    _ = ∑ Y ∈ down, (∑ g : W, if translate cs g A ≤ Y.1 then Bm cs Y.1 F (a : ℤ) else 0) /
        (P2T1.cardWX cs A : ℚ) := by
      apply Finset.sum_congr rfl
      intro Y _
      rw [chamberIncidence_as_cosets, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : translate cs g A ≤ Y.1 <;> simp only [A] at h ⊢ <;> simp [h]
    _ = _ := by rw [← Finset.sum_div, Finset.sum_comm]; simp only [inner, A]

/-- Summing the induction hypothesis over the subflats of a component cancels its Mobius matrix. -/
theorem cumulative_first_count (χ : F16.Bicolouring cs) {μ} (hμ : P2T1.IsMobius cs μ)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ)
    (h : ∀ Z : Space, P2T1.IsFlat cs Z → Z ≤ F →
      P2T1.Kpos cs χ Z a * P2T1.cardN cs Z =
      P2T1.chiX cs μ Z ((a : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs Z) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
      (P2T1.Kpos cs χ Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)) =
      (1 + (a : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ F := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  let t : ℤ := (a : ℤ) * P2L2.hC χ + 1
  have norm (Z : Space) (hz : P2T1.IsFlat cs Z ∧ Z ≤ F) :
      (P2T1.Kpos cs χ Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ) =
        (P2T1.chiX cs μ Z t : ℚ) := by
    apply (div_eq_iff (pointwise_order_ne_zero cs Z)).mpr
    exact_mod_cast h Z hz.1 hz.2
  calc
    _ = ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
        ∑ᶠ (Y : Space) (_ : P2T1.IsFlat cs Y ∧ Y ≤ Z), (μ Z Y : ℚ) * (t : ℚ) ^ Module.finrank ℝ Y := by
      apply finsum_mem_congr (s := {Z : Space | P2T1.IsFlat cs Z ∧ Z ≤ F}) rfl
      intro Z hZ
      rw [norm Z hZ, cast_chiX]
    _ = (t : ℚ) ^ Module.finrank ℝ F :=
      accumulated_mobius (P2T1.IsFlat cs) hμ (fun Y => (t : ℚ) ^ Module.finrank ℝ Y) hF
    _ = _ := by simp [t, add_comm]

private theorem exists_flat_mobius : ∃ μ, P2T1.IsMobius cs μ := by
  classical
  let A := {Z : Space // P2T1.IsFlat cs Z}
  letI : Fintype A := (finite_flats cs).fintype
  letI : LocallyFiniteOrder A := Fintype.toLocallyFiniteOrder
  let u (X Y : Space) : ℤ := if hx : P2T1.IsFlat cs X then
    if hy : P2T1.IsFlat cs Y then IncidenceAlgebra.mu ℤ (⟨Y,hy⟩ : A) (⟨X,hx⟩ : A) else 0 else 0
  refine ⟨u, ?_, ?_⟩
  · intro X hx
    simp [u, hx]
  · intro X Y hx hy hle hne
    let x : A := ⟨X,hx⟩
    let y : A := ⟨Y,hy⟩
    have ne : y ≠ x := fun e => hne (congrArg Subtype.val e)
    have sm : (∑ z ∈ Finset.Icc y x, IncidenceAlgebra.mu ℤ z x) =
        if y = x then 1 else 0 := IncidenceAlgebra.sum_Icc_mu_left y x
    rw [if_neg ne] at sm
    rw [sum_subtype_filter, ← Finset.sum_filter]
    have eq : (Finset.univ.filter fun Z : A => Y ≤ Z.1 ∧ Z.1 ≤ X) = Finset.Icc y x := by
      ext Z
      simp [y,x]
      rfl
    rw [eq]
    simpa only [u, dif_pos hx, dif_pos (Subtype.property _), x] using sm

private theorem component_count_from_induction (χ : F16.Bicolouring cs)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ)
    (h : ∀ μ, P2T1.IsMobius cs μ → ∀ Z : Space, P2T1.IsFlat cs Z →
      P2T1.Kpos cs χ Z a * P2T1.cardN cs Z =
      P2T1.chiX cs μ Z ((a : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs Z) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
      (P2T1.Kpos cs χ Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)) =
      (1 + (a : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ F := by
  obtain ⟨μ, hμ⟩ := exists_flat_mobius cs
  exact cumulative_first_count cs χ hμ hF a (fun Z hZ _ => h μ hμ Z hZ)

/-- Absolute order reverses inclusion of fixed spaces. -/
theorem fixed_le_of_absOrd {u v : W} (h : absOrd cs u v) : fixSp cs v ≤ fixSp cs u := by
  let q := u⁻¹*v
  let P := fixSp cs u
  let Q := fixSp cs q
  have hmul : u*q = v := by simp [q]
  have inc : P ⊓ Q ≤ fixSp cs v := by
    intro z hz
    apply HXPRINTBR.mem_fix.mpr
    rw [← hmul, HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hz.2, HXPRINTBR.mem_fix.mp hz.1]
  have r₁ : reflLen cs u + Module.finrank ℝ P = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs u
  have r₂ : reflLen cs q + Module.finrank ℝ Q = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs q
  have r₃ : reflLen cs v + Module.finrank ℝ (fixSp cs v) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs v
  change reflLen cs u + reflLen cs q = reflLen cs v at h
  have dim := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have bound : Module.finrank ℝ (P ⊔ Q : Space) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (P ⊔ Q : Space).finrank_le
  have eq := Submodule.eq_of_le_of_finrank_le inc (by omega)
  exact eq ▸ (inf_le_left : P ⊓ Q ≤ P)

private theorem parabolic_iff_fixes_deleted_space (χ : F16.Bicolouring cs) (U : Finset B) (g : W) :
    g ∈ F8.parabolic cs (U : Set B)ᶜ ↔ fixSp cs (P2L3.gU χ U) ≤ fixSp cs g := by
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  rw [← F8.fixer_fundamentalWeights cs hω, deleted_fixed_space cs χ hω, Submodule.span_le]
  exact ⟨fun h _ ⟨i,hi,e⟩ => e ▸ HXPRINTBR.mem_fix.mpr (h i hi),
    fun h i hi => HXPRINTBR.mem_fix.mp (h (Set.mem_image_of_mem _ hi))⟩

theorem interval_in_standard_parabolic (χ : F16.Bicolouring cs) (U : Finset B)
    {u : W} (hu : absOrd cs u (P2L3.gU χ U)) : u ∈ F8.parabolic cs (U : Set B)ᶜ :=
  (parabolic_iff_fixes_deleted_space cs χ U u).mpr (fixed_le_of_absOrd cs hu)

private theorem fixed_space_flat (w : W) : P2T1.IsFlat cs (fixSp cs w) := by
  let F := fixSp cs w
  obtain ⟨v,hv,reg⟩ := regular_point cs F
  let S := Finset.univ.filter fun t : W => cs.IsReflection t ∧ v ∈ fixSp cs t
  refine ⟨S, fun t ht => (Finset.mem_filter.mp ht).2.1, le_antisymm ?_ ?_⟩
  · exact le_iInf fun t => le_iInf fun ht => reg t (Finset.mem_filter.mp ht).2.2
  · intro y hy
    simp only [Submodule.mem_iInf] at hy
    obtain ⟨a,ha⟩ := F8.exists_mem_closedChamber cs v
    have par : a*w*a⁻¹ ∈ F8.parabolic cs (F8.wallIndices M (σ a v)) := by
      apply (F8.fix_iff_mem_parabolic cs ha _).mp
      change σ (a*w*a⁻¹) (σ a v) = σ a v
      rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hv]
    have incl : F8.parabolic cs (F8.wallIndices M (σ a v)) ≤ F8.CH.fixSubgroup cs (σ a y) := by
      rw [F8.parabolic, Subgroup.closure_le]
      rintro _ ⟨i,hi,rfl⟩
      let t := a⁻¹*cs.simple i*(a⁻¹)⁻¹
      have href : cs.IsReflection t := HXPRINTBR.isRefl_conj cs a⁻¹ (cs.isReflection_simple i)
      have hvt : v ∈ fixSp cs t := by
        apply (conj_fix_mem cs a⁻¹ _ v).mpr
        rw [inv_inv]
        exact HXPRINTBR.mem_fix.mpr ((simple_fixes_iff_coord_zero cs i _).mpr hi)
      have hyt := (conj_fix_mem cs a⁻¹ (cs.simple i) y).mp
        (hy t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,href,hvt⟩))
      rw [inv_inv] at hyt
      exact HXPRINTBR.mem_fix.mp hyt
    have hyw : σ (a*w*a⁻¹) (σ a y) = σ a y := incl par
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul] at hyw
    exact HXPRINTBR.mem_fix.mpr (by simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ a⁻¹) hyw)

section Restriction

local notation "J[" U "]" => ((↑U : Set B)ᶜ)

local notation "sys[" S "]" => CoxeterMatrix.toCoxeterSystem (F13.restrictMatrix M S)

local notation "inc[" S "]" => F13.Para.psi cs S

local notation "emb[" S "]" => F13.Para.embed S

private theorem complement_card (U : Finset B) : Fintype.card ↥(J[U]) + U.card = Fintype.card B := by
  let e : ↥(J[U]) ≃ (Finset.univ \ U : Finset B) :=
    Equiv.subtypeEquivRight (fun i => by change (i ∉ U) ↔ i ∈ Finset.univ \ U; simp)
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ U), Finset.card_univ]

private theorem embed_action (S : Set B) (p : (F13.restrictMatrix M S).Group) (z : S →₀ ℝ) :
    σ (inc[S] p) (emb[S] z) = emb[S] (HXPRINTBR.sg sys[S] p z) :=
  F13.Para.psi_embed cs S p z

private theorem root_space_and_fixed_space (χ : F16.Bicolouring cs) (U : Finset B) :
    let E := LinearMap.range emb[J[U]]
    let A := fixSp cs (P2L3.gU χ U)
    E ⊓ A = ⊥ ∧ E ⊔ A = ⊤ := by
  let S := J[U]
  let E := LinearMap.range emb[S]
  let A := fixSp cs (P2L3.gU χ U)
  letI : Finite (F13.restrictMatrix M S).Group := Finite.of_injective _ (F13.Para.psi_injective cs S)
  have disj : E ⊓ A = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨z,hz⟩ := hx.1
    have zero : z = 0 := by
      apply F8.CH.eq_zero_of_form_simpleRoot_eq_zero (F8.geometricForm_pos sys[S])
      intro i
      have mem : cs.simple i.val ∈ F8.parabolic cs (↑U : Set B)ᶜ :=
        Subgroup.subset_closure (Set.mem_image_of_mem cs.simple i.property)
      have fixes := (parabolic_iff_fixes_deleted_space cs χ U (cs.simple i.val)).mp mem hx.2
      have hi := (simple_fixes_iff_coord_zero cs i.val x).mp (HXPRINTBR.mem_fix.mp fixes)
      have root : emb[S] (F13.simpleRoot i) = F13.simpleRoot i.val := F13.Para.embed_single S i 1
      change F13.CoxeterMatrix.geometricForm (F13.restrictMatrix M S) (F13.simpleRoot i) z = 0
      rw [← F13.Para.form_embed, root, hz]
      exact hi
    rw [zero, map_zero] at hz
    simp [← hz]
  have rankE : Module.finrank ℝ E = Fintype.card S := by
    rw [show E = LinearMap.range emb[S] from rfl, LinearMap.finrank_range_of_inj (F13.Para.embed_injective S),
      Module.finrank_finsupp_self]
  have rankA : Module.finrank ℝ A = U.card := deleted_fixed_dimension cs χ U
  have dim := Submodule.finrank_sup_add_finrank_inf_eq E A
  rw [disj, finrank_bot, add_zero, rankE, rankA, complement_card U] at dim
  refine ⟨disj, Submodule.eq_of_le_of_finrank_le le_top ?_⟩
  change Module.finrank ℝ (⊤ : Space) ≤ Module.finrank ℝ (E ⊔ A : Space)
  simp [dim]

private theorem parabolic_fix_decomposition (χ : F16.Bicolouring cs) (U : Finset B)
    (p : (F13.restrictMatrix M J[U]).Group) :
    fixSp cs (inc[J[U]] p) = (fixSp sys[J[U]] p).map emb[J[U]] ⊔ fixSp cs (P2L3.gU χ U) := by
  let S := J[U]
  let A := fixSp cs (P2L3.gU χ U)
  let E := LinearMap.range emb[S]
  have hp : inc[S] p ∈ F8.parabolic cs S := by
    change inc[S] p ∈ F13.parabolic cs S
    rw [← F13.Para.psi_range]; exact ⟨p,rfl⟩
  have ha : A ≤ fixSp cs (inc[S] p) := (parabolic_iff_fixes_deleted_space cs χ U _).mp hp
  apply le_antisymm
  · intro z hz
    have whole : z ∈ E ⊔ A := (root_space_and_fixed_space cs χ U).2 ▸ Submodule.mem_top
    obtain ⟨x,⟨b,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp whole
    have eq := HXPRINTBR.mem_fix.mp hz
    rw [map_add, embed_action, HXPRINTBR.mem_fix.mp (ha hy)] at eq
    have hb := (F13.Para.embed_injective S) (add_right_cancel eq)
    exact Submodule.add_mem_sup ⟨b, HXPRINTBR.mem_fix.mpr hb, rfl⟩ hy
  · apply sup_le _ ha
    rintro _ ⟨b,hb,rfl⟩
    exact HXPRINTBR.mem_fix.mpr ((embed_action cs S p b).trans (congrArg (emb[S]) (HXPRINTBR.mem_fix.mp hb)))

/-- Reflection length in a standard parabolic agrees with the ambient reflection length. -/
theorem parabolic_reflection_length (χ : F16.Bicolouring cs) (U : Finset B)
    (p : (F13.restrictMatrix M J[U]).Group) :
    reflLen cs (inc[J[U]] p) = reflLen sys[J[U]] p := by
  let S := J[U]
  let A := fixSp cs (P2L3.gU χ U)
  let P := fixSp sys[S] p
  let E := P.map emb[S]
  letI : Finite (F13.restrictMatrix M S).Group := Finite.of_injective _ (F13.Para.psi_injective cs S)
  have r₁ : reflLen sys[S] p + Module.finrank ℝ P = Fintype.card S :=
    F9.carter_reflLength_add_finrank_ker sys[S] p
  have r₂ : reflLen cs (inc[S] p) + Module.finrank ℝ (fixSp cs (inc[S] p)) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs (inc[S] p)
  have hd : E ⊓ A = ⊥ := by
    apply le_antisymm _ bot_le
    have le : E ≤ LinearMap.range emb[S] := fun _ ⟨z,_,hz⟩ => ⟨z,hz⟩
    exact (inf_le_inf_right A le).trans
      (root_space_and_fixed_space cs χ U).1.le
  have re : Module.finrank ℝ E = Module.finrank ℝ P :=
    (Submodule.equivMapOfInjective emb[S] (F13.Para.embed_injective S) P).finrank_eq.symm
  have dim := Submodule.finrank_sup_add_finrank_inf_eq E A
  rw [hd, finrank_bot, add_zero, re, show Module.finrank ℝ A = U.card from deleted_fixed_dimension cs χ U] at dim
  have c : Fintype.card S + U.card = Fintype.card B := complement_card U
  rw [parabolic_fix_decomposition cs χ U p] at r₂
  change reflLen cs (inc[S] p) + Module.finrank ℝ (E ⊔ A : Space) = _ at r₂
  change reflLen cs (inc[S] p) = reflLen sys[S] p
  omega

private theorem parabolic_absolute_order (χ : F16.Bicolouring cs) (U : Finset B)
    (p q : (F13.restrictMatrix M J[U]).Group) :
    absOrd cs (inc[J[U]] p) (inc[J[U]] q) ↔ absOrd sys[J[U]] p q := by
  simp only [absOrd, ← map_inv, ← map_mul, parabolic_reflection_length cs χ U]

private def induced_colouring (χ : F16.Bicolouring cs) (S : Set B) : F16.Bicolouring sys[S] where
  colour i := χ.colour i.1
  comm i j e := by
    change sys[S].simple i * sys[S].simple j = sys[S].simple j * sys[S].simple i
    apply F13.Para.psi_injective cs S
    rw [map_mul, map_mul, F13.Para.psi_simple, F13.Para.psi_simple]
    exact χ.comm _ _ e

private theorem induced_colour_product (χ : F16.Bicolouring cs) (U : Finset B) (b : Bool) :
    inc[J[U]] ((induced_colouring cs χ J[U]).prod b) =
      ((Finset.univ.filter (fun i : B => χ.colour i = b ∧ i ∉ U)).toList.map cs.simple).prod := by
  let S := J[U]
  let c := induced_colouring cs χ S
  let T := Finset.univ.filter (fun i : S => c.colour i = b)
  let R := Finset.univ.filter (fun i : B => χ.colour i = b ∧ i ∉ U)
  have asList : c.prod b = (T.toList.map sys[S].simple).prod := by
    unfold F16.Bicolouring.prod
    change T.noncommProd sys[S].simple _ = _
    have extract (d : Multiset (F13.restrictMatrix M S).Group) (l : List (F13.restrictMatrix M S).Group)
        (h : d = ↑l) (hc) : d.noncommProd hc = l.prod := by
      subst d
      exact Multiset.noncommProd_coe _ _
    unfold Finset.noncommProd
    exact extract _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _
  have lift (l : List S) : inc[S] (l.map sys[S].simple).prod =
      ((l.map Subtype.val).map cs.simple).prod := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons, map_mul, F13.Para.psi_simple, ih]
  have perm : (T.toList.map Subtype.val).Perm R.toList := by
    apply (List.perm_ext_iff_of_nodup (T.nodup_toList.map Subtype.val_injective) R.nodup_toList).mpr
    intro i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2, j.property⟩)
    · intro hi
      obtain ⟨hc,hj⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
      exact List.mem_map.mpr ⟨⟨i,hj⟩, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩), rfl⟩
  have comm : (R.toList.map cs.simple).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact χ.comm i j ((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2.1.trans
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.1.symm)
  rw [asList, lift]
  exact ((perm.symm.map cs.simple).prod_eq' comm).symm

private theorem induced_coxeter_product (χ : F16.Bicolouring cs) (U : Finset B) :
    inc[J[U]] (coxC (induced_colouring cs χ J[U])) = P2L3.gU χ U := by
  change inc[J[U]] (_ * _) = _
  rw [map_mul, induced_colour_product, induced_colour_product]
  rfl

private noncomputable def parabolicIntervalEquiv (χ : F16.Bicolouring cs) (U : Finset B) :
    P2L2.NCt (induced_colouring cs χ J[U]) ≃ P2L3.NCU χ U := by
  let S := J[U]
  let c := induced_colouring cs χ S
  let f (p : P2L2.NCt c) : P2L3.NCU χ U :=
    ⟨inc[S] p.1, (induced_coxeter_product cs χ U) ▸
      (parabolic_absolute_order cs χ U p.1 (coxC c)).mpr p.2⟩
  refine Equiv.ofBijective f ⟨fun p q e => Subtype.ext (F13.Para.psi_injective cs S (congrArg Subtype.val e)),
    fun u => ?_⟩
  have mem := interval_in_standard_parabolic cs χ U u.property
  change u.1 ∈ F13.parabolic cs S at mem
  rw [← F13.Para.psi_range] at mem
  obtain ⟨p,hp⟩ := mem
  have ord := u.2
  rw [← hp, ← induced_coxeter_product cs χ U] at ord
  exact ⟨⟨p, (parabolic_absolute_order cs χ U p (coxC c)).mp ord⟩, Subtype.ext hp⟩

/-- Reindexing the interval into the standard parabolic preserves every matrix chain count. -/
theorem parabolic_zeta_power (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group]
    (a : ℕ) (u v : P2L2.NCt (induced_colouring cs χ J[U])) :
    let e := parabolicIntervalEquiv cs χ U
    (P2L3.zetaU χ U ^ a) (e u) (e v) = (P2L2.zeta1 (induced_colouring cs χ J[U]) ^ a) u v := by
  let e := parabolicIntervalEquiv cs χ U
  let c := induced_colouring cs χ J[U]
  have entries (u v : P2L2.NCt c) : P2L3.zetaU χ U (e u) (e v) = P2L2.zeta1 c u v := by
    change (if absOrd cs (inc[J[U]] u.1) (inc[J[U]] v.1) then (1 : ℤ) else 0) = _
    simp only [parabolic_absolute_order cs χ U, P2L2.zeta1]
  change (P2L3.zetaU χ U ^ a) (e u) (e v) = (P2L2.zeta1 c ^ a) u v
  induction a generalizing u v with
  | zero => simp [Matrix.one_apply, e.injective.eq_iff]
  | succ a ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih, entries]

section OrbitSums

private theorem cumulative_orbit_weights {ι : Type*} [Fintype ι] (A : ι → Space)
    (flats : ∀ i, P2T1.IsFlat cs (A i)) (wt : ι → ℚ) (F : Space) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
      (∑ i, if P2L2.SameType cs Z (A i) then wt i else 0) *
        (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)) =
    ∑ g : W, ∑ i, if translate cs g (A i) ≤ F then wt i / (P2T1.cardWX cs (A i) : ℚ) else 0 := by
  letI : Fintype {Z : Space // P2T1.IsFlat cs Z} := (finite_flats cs).fintype
  let down := Finset.univ.filter (fun Z : {Z : Space // P2T1.IsFlat cs Z} => Z.1 ≤ F)
  let idx (Z : Space) := (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)
  have sumZ (i : ι) :
      (∑ Z ∈ down, if P2L2.SameType cs Z.1 (A i) then idx Z.1 else 0) =
      (∑ g : W, if translate cs g (A i) ≤ F then (1 : ℚ) else 0) / (P2T1.cardWX cs (A i) : ℚ) := by
    have h := orbit_sum_in_flat cs (A i) F (flats i)
    rwa [sum_subtype_filter, ← Finset.sum_filter] at h
  rw [sum_subtype_filter, ← Finset.sum_filter]
  calc
    _ = ∑ Z ∈ down, ∑ i, wt i * (if P2L2.SameType cs Z.1 (A i) then idx Z.1 else 0) := by
      apply Finset.sum_congr rfl
      intro Z _
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : P2L2.SameType cs Z.1 (A i) <;> simp [h, idx, mul_div_assoc]
    _ = ∑ i, wt i * ((∑ g : W, if translate cs g (A i) ≤ F then (1 : ℚ) else 0) /
        (P2T1.cardWX cs (A i) : ℚ)) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, sumZ]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : translate cs g (A i) ≤ F <;> simp [h]

private noncomputable abbrev parabolicTop (χ : F16.Bicolouring cs) (U : Finset B) : P2L3.NCU χ U :=
  ⟨P2L3.gU χ U, absOrd_self cs _⟩

private theorem parabolic_last_column (χ : F16.Bicolouring cs) (U : Finset B) (Z : Space) (a : ℕ) :
    (parabolicChains cs χ U Z a : ℚ) =
      ∑ u : P2L3.NCU χ U, if P2L2.SameType cs Z (fixSp cs u.1)
      then ((P2L3.zetaU χ U ^ a) u (parabolicTop cs χ U) : ℚ) else 0 := by
  unfold parabolicChains
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : P2L2.SameType cs Z (fixSp cs u.1)
  · rw [if_pos h, Finset.sum_eq_single (parabolicTop cs χ U)]
    · rw [if_pos ⟨h,rfl⟩]
    · exact fun v _ ne => if_neg fun p => ne (Subtype.ext p.2)
    · simp
  · simp [h]

private theorem parabolic_orbit_column (χ : F16.Bicolouring cs) (U : Finset B) (F : Space) (a : ℕ) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedParabolic cs χ U Z a) =
     ∑ g : W, ∑ u : P2L3.NCU χ U, if translate cs g (fixSp cs u.1) ≤ F then
       ((P2L3.zetaU χ U ^ a) u (parabolicTop cs χ U) : ℚ) / (P2T1.cardWX cs (fixSp cs u.1) : ℚ) else 0 := by
  simpa only [normalizedParabolic, parabolic_last_column] using
    cumulative_orbit_weights cs (fun u : P2L3.NCU χ U => fixSp cs u.1) (fun u => fixed_space_flat cs u.1)
      (fun u => ((P2L3.zetaU χ U ^ a) u (parabolicTop cs χ U) : ℚ)) F

private noncomputable abbrev fullTop (χ : F16.Bicolouring cs) : P2L2.NCt χ :=
  ⟨coxC χ, absOrd_self cs _⟩

private theorem full_orbit_column (χ : F16.Bicolouring cs) (F : Space) (a : ℕ) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
      (P2T1.Kpos cs χ Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)) =
     ∑ g : W, ∑ u : P2L2.NCt χ, if translate cs g (fixSp cs u.1) ≤ F then
       ((P2L2.zeta1 χ ^ a) u (fullTop cs χ) : ℚ) / (P2T1.cardWX cs (fixSp cs u.1) : ℚ) else 0 := by
  have last (Z : Space) : (P2T1.Kpos cs χ Z a : ℚ) = ∑ u : P2L2.NCt χ,
      if P2L2.SameType cs Z (fixSp cs u.1) then ((P2L2.zeta1 χ ^ a) u (fullTop cs χ) : ℚ) else 0 := by
    unfold P2T1.Kpos
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : P2L2.SameType cs Z (fixSp cs u.1)
    · rw [if_pos h, Finset.sum_eq_single (fullTop cs χ)]
      · rw [if_pos ⟨h,rfl⟩]
      · exact fun v _ ne => if_neg fun p => ne (Subtype.ext p.2)
      · simp
    · simp [h]
  simp_rw [last]
  exact cumulative_orbit_weights cs _ (fun u : P2L2.NCt χ => fixed_space_flat cs u.1) _ F

private theorem sum_over_parabolic (U : Finset B) [Fintype (F13.restrictMatrix M J[U]).Group]
    (f : W → ℚ) (h : ∀ g : W, g ∉ F13.parabolic cs J[U] → f g = 0) :
    ∑ g : W, f g = ∑ p : (F13.restrictMatrix M J[U]).Group, f (inc[J[U]] p) := by
  let T := Finset.univ.image inc[J[U]]
  have red : (∑ g : W, f g) = ∑ g ∈ T, f g := by
    symm
    apply Finset.sum_subset (Finset.subset_univ T)
    intro g _ hg
    apply h
    rw [← F13.Para.psi_range]
    exact fun ⟨p,hp⟩ => hg (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩)
  rw [red]
  exact Finset.sum_image (fun p _ q _ eq => F13.Para.psi_injective cs J[U] eq)

private theorem fixed_order_in_parabolic (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group] (r : (F13.restrictMatrix M J[U]).Group) :
    (P2T1.cardWX cs (fixSp cs (inc[J[U]] r)) : ℚ) =
    (P2T1.cardWX sys[J[U]] (fixSp sys[J[U]] r) : ℚ) := by
  let S := J[U]
  let A := fixSp cs (P2L3.gU χ U)
  let P := fixSp sys[S] r
  let F := fixSp cs (inc[S] r)
  have dec : F = P.map emb[S] ⊔ A := parabolic_fix_decomposition cs χ U r
  have base : A ≤ F := dec ▸ le_sup_right
  let f (g : W) : ℚ := if F ≤ fixSp cs g then 1 else 0
  have sumrep : (P2T1.cardWX cs F : ℚ) = ∑ g, f g := by
    rw [cardWX_sum]
    apply Finset.sum_congr rfl
    intro g _
    have eq : (∀ x ∈ F, σ g x = x) ↔ F ≤ fixSp cs g :=
      ⟨fun h x hx => HXPRINTBR.mem_fix.mpr (h x hx), fun h x hx => HXPRINTBR.mem_fix.mp (h hx)⟩
    simp only [f, eq]
  change (P2T1.cardWX cs F : ℚ) = _
  rw [sumrep, sum_over_parabolic cs U f (fun g hg => if_neg (fun le =>
    hg ((parabolic_iff_fixes_deleted_space cs χ U g).mpr (base.trans le)))), cardWX_sum]
  apply Finset.sum_congr rfl
  intro p _
  have ap : A ≤ fixSp cs (inc[S] p) := (parabolic_iff_fixes_deleted_space cs χ U _).mp (by
    change inc[S] p ∈ F13.parabolic cs S
    rw [← F13.Para.psi_range]; exact ⟨p,rfl⟩)
  have eq : F ≤ fixSp cs (inc[S] p) ↔ ∀ x ∈ P, HXPRINTBR.sg sys[S] p x = x := by
    rw [dec, sup_le_iff, and_iff_left ap]
    constructor
    · intro h x hx
      have hf := HXPRINTBR.mem_fix.mp (h (Submodule.mem_map_of_mem hx))
      apply F13.Para.embed_injective S
      exact (embed_action cs S p x).symm.trans hf
    · rintro h _ ⟨x,hx,rfl⟩
      exact HXPRINTBR.mem_fix.mpr ((embed_action cs S p x).trans (congrArg emb[S] (h x hx)))
  change (if F ≤ fixSp cs (inc[S] p) then (1 : ℚ) else 0) = _
  simp only [eq, P, S]

private theorem parabolic_order (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group] :
    (P2T1.cardWX cs (fixSp cs (P2L3.gU χ U)) : ℚ) =
    (Fintype.card (F13.restrictMatrix M J[U]).Group : ℚ) := by
  let c := induced_colouring cs χ J[U]
  rw [← induced_coxeter_product cs χ U, fixed_order_in_parabolic cs χ U, HXPRINTBR.fix_c_bot, cardWX_sum]
  simp

private theorem refl_iff_length_one {G I : Type} [Group G] {D : CoxeterMatrix I} (s : CoxeterSystem D G)
    (g : G) : s.IsReflection g ↔ reflLen s g = 1 := by
  constructor
  · intro h
    have hi := F9.Carter.reflLength_le_length s [g] (w := g) (fun t ht => (List.mem_singleton.mp ht) ▸ h) (by simp)
    have nz : g ≠ 1 := by rintro rfl; exact (h.length_mul_right_ne (1 : G)) (by simp)
    obtain ⟨l,hl,_,hp⟩ := F9.Carter.exists_list_reflLength s g
    change reflLen s g ≤ 1 at hi
    have lo : reflLen s g ≠ 0 := by
      intro he
      rw [List.length_eq_zero_iff.mp (hl.trans he), List.prod_nil] at hp
      exact nz hp.symm
    omega
  · intro h
    obtain ⟨l,hl,hr,hp⟩ := F9.Carter.exists_list_reflLength s g
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (hl.trans h)
    rw [List.prod_singleton] at hp
    exact hp ▸ hr x List.mem_cons_self

private theorem restrict_flat (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group] {F : Space} (hF : P2T1.IsFlat cs F)
    (hbase : fixSp cs (P2L3.gU χ U) ≤ F) :
    P2T1.IsFlat sys[J[U]] (F.comap emb[J[U]]) := by
  let S := J[U]
  obtain ⟨T,ht,eq⟩ := hF
  have lift (t : W) (h : t ∈ T) : t ∈ (inc[S]).range := by
    rw [F13.Para.psi_range]
    apply (parabolic_iff_fixes_deleted_space cs χ U t).mpr
    exact hbase.trans (eq ▸ iInf_le_of_le t (iInf_le _ h))
  have mem (p : (F13.restrictMatrix M S).Group) (x : S →₀ ℝ) :
      emb[S] x ∈ fixSp cs (inc[S] p) ↔ x ∈ fixSp sys[S] p := by
    rw [HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, embed_action]
    exact (F13.Para.embed_injective S).eq_iff
  let T' := Finset.univ.filter (fun p : (F13.restrictMatrix M S).Group => inc[S] p ∈ T)
  refine ⟨T', ?_, ?_⟩
  · intro p hp
    apply (refl_iff_length_one sys[S] p).mpr
    rw [← parabolic_reflection_length cs χ U p]
    exact (refl_iff_length_one cs _).mp (ht _ (Finset.mem_filter.mp hp).2)
  · ext x
    rw [Submodule.mem_comap, eq]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h p hp
      exact (mem p x).mp (h _ (Finset.mem_filter.mp hp).2)
    · intro h t ht
      obtain ⟨p,rfl⟩ := lift t ht
      exact (mem p x).mpr (h p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))

private theorem translate_parabolic_base (χ : F16.Bicolouring cs) (U : Finset B)
    (p : (F13.restrictMatrix M J[U]).Group) :
    translate cs (inc[J[U]] p) (fixSp cs (P2L3.gU χ U)) = fixSp cs (P2L3.gU χ U) := by
  have hp : inc[J[U]] p ∈ F8.parabolic cs J[U] := by
    change inc[J[U]] p ∈ F13.parabolic cs J[U]
    rw [← F13.Para.psi_range]; exact ⟨_,rfl⟩
  have eq := (parabolic_iff_fixes_deleted_space cs χ U _).mp hp
  apply le_antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact (HXPRINTBR.mem_fix.mp (eq hz)).symm ▸ hz
  · intro z hz
    exact ⟨z,hz,HXPRINTBR.mem_fix.mp (eq hz)⟩

private theorem translated_fix_le (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group]
    (g : W) (p r : (F13.restrictMatrix M J[U]).Group) (F : Space) :
    translate cs (g*inc[J[U]] p) (fixSp cs (inc[J[U]] r)) ≤ F ↔
      translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F ∧
      translate sys[J[U]] p (fixSp sys[J[U]] r) ≤ (translate cs g⁻¹ F).comap emb[J[U]] := by
  let S := J[U]
  let D := fixSp sys[S] r
  have intertwine : translate cs (inc[S] p) (D.map emb[S]) = (translate sys[S] p D).map emb[S] := by
    unfold translate
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    exact embed_action cs S p x
  rw [translate_mul, translate_le_iff, parabolic_fix_decomposition cs χ U]
  change ((D.map emb[S] ⊔ fixSp cs (P2L3.gU χ U)).map (σ (inc[S] p)) ≤ _) ↔ _
  rw [Submodule.map_sup]
  change (translate cs (inc[S] p) (D.map emb[S]) ⊔ translate cs (inc[S] p) (fixSp cs (P2L3.gU χ U)) ≤ _) ↔ _
  rw [intertwine, translate_parabolic_base, sup_le_iff, Submodule.map_le_iff_le_comap, translate_le_iff]
  rw [translate_le_iff cs g]
  exact and_comm

private noncomputable abbrev subsystemFlat (U : Finset B) (g : W) (F : Space) :=
  (translate cs g⁻¹ F).comap emb[J[U]]

private noncomputable abbrev firstColumn (χ : F16.Bicolouring cs) (F : Space) (a : ℕ) : ℚ :=
  ∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F),
    (P2T1.Kpos cs χ Z a : ℚ) * (P2T1.cardN cs Z : ℚ) / (P2T1.cardWX cs Z : ℚ)

/-- Orbit averaging identifies the ambient typed chain column with the cumulative chain
    counts of the actual standard subsystem on the restrictions of the translates of the flat. -/
theorem parabolic_column_restriction (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group] (F : Space) (a : ℕ) :
    (∑ᶠ (Z : Space) (_ : P2T1.IsFlat cs Z ∧ Z ≤ F), normalizedParabolic cs χ U Z a) *
      (P2T1.cardWX cs (fixSp cs (P2L3.gU χ U)) : ℚ) =
    ∑ g : W, if translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F then
      firstColumn sys[J[U]] (induced_colouring cs χ J[U]) (subsystemFlat cs U g F) a else 0 := by
  let S := J[U]
  let H := (F13.restrictMatrix M S).Group
  let c := induced_colouring cs χ S
  let e := parabolicIntervalEquiv cs χ U
  let A := fixSp cs (P2L3.gU χ U)
  let wt (r : P2L2.NCt c) : ℚ :=
    ((P2L2.zeta1 c ^ a) r (fullTop sys[S] c) : ℚ) / (P2T1.cardWX sys[S] (fixSp sys[S] r.1) : ℚ)
  let K (g : W) := ∑ r : P2L2.NCt c, if translate cs g (fixSp cs (inc[S] r.1)) ≤ F then wt r else 0
  have top : e (fullTop sys[S] c) = parabolicTop cs χ U := Subtype.ext (induced_coxeter_product cs χ U)
  have subsystemSum (g : W) :
      (∑ u : P2L3.NCU χ U, if translate cs g (fixSp cs u.1) ≤ F then
        ((P2L3.zetaU χ U ^ a) u (parabolicTop cs χ U) : ℚ) / (P2T1.cardWX cs (fixSp cs u.1) : ℚ)
        else 0) = K g := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro r _
    have pair := parabolic_zeta_power cs χ U a r (fullTop sys[S] c)
    change (P2L3.zetaU χ U ^ a) (e r) (e (fullTop sys[S] c)) = _ at pair
    rw [top] at pair
    have val : (e r).1 = inc[S] r.1 := rfl
    simp only [val, pair, wt]
    rw [fixed_order_in_parabolic cs χ U r.1]
  have averaged (g : W) :
      (if translate cs g A ≤ F then firstColumn sys[S] c (subsystemFlat cs U g F) a else 0) =
      ∑ p : H, K (g*inc[S] p) := by
    by_cases le : translate cs g A ≤ F
    · rw [if_pos le, firstColumn, full_orbit_column]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro r _
      have test := translated_fix_le cs χ U g p r.1 F
      have test' : (translate cs (g*inc[S] p) (fixSp cs (inc[S] r.1)) ≤ F) ↔
          (translate sys[S] p (fixSp sys[S] r.1) ≤ subsystemFlat cs U g F) :=
        ⟨fun h => (test.mp h).2, fun h => test.mpr ⟨le,h⟩⟩
      change (if _ then wt r else 0) = (if _ then wt r else 0)
      rw [test']
    · rw [if_neg le]
      symm
      apply Finset.sum_eq_zero
      intro p _
      apply Finset.sum_eq_zero
      intro r _
      exact if_neg fun h => le ((translated_fix_le cs χ U g p r.1 F).mp h).1
  rw [parabolic_orbit_column, parabolic_order cs χ U]
  simp_rw [subsystemSum]
  calc
    _ = ∑ p : H, ∑ g : W, K (g*inc[S] p) := by
      simp_rw [show ∀ p : H, (∑ g : W, K (g*inc[S] p)) = ∑ g, K g from
        fun p => Equiv.sum_comp (Equiv.mulRight (inc[S] p)) K]
      simp [H,S,mul_comm]
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun g _ => (averaged g).symm

private theorem eqvGen_image {I K : Type*} {R : I → I → Prop} {T : K → K → Prop}
    (f : I → K) (step : ∀ x y, R x y → T (f x) (f y)) {x y : I} (p : Relation.EqvGen R x y) :
    Relation.EqvGen T (f x) (f y) := by
  induction p with
  | rel x y h => exact .rel _ _ (step x y h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ h k => exact .trans _ _ _ h k

private noncomputable def reflectedComponentEquiv {I G : Type} [Group G] {D : CoxeterMatrix I}
    (ds : CoxeterSystem D G) (Y : Space) (f : G →* W) (inj : Function.Injective f)
    (sur : f '' reflsOf ds ⊥ = reflsOf cs Y) : CompIndex ds ⊥ ≃ CompIndex cs Y := by
  have mem (r : G) : f r ∈ reflsOf cs Y ↔ r ∈ reflsOf ds ⊥ := by
    rw [← sur]
    exact inj.mem_set_image
  let back := Function.invFun f
  have left (r : G) : back (f r) = r := Function.leftInverse_invFun inj r
  have forward (r s : G) (h : linked ds ⊥ r s) : linked cs Y (f r) (f s) := by
    refine ⟨(mem _).mpr h.1, (mem _).mpr h.2.1, fun eq => h.2.2 (inj ?_)⟩
    simpa only [map_mul] using eq
  have backward (r s : W) (h : linked cs Y r s) : linked ds ⊥ (back r) (back s) := by
    obtain ⟨u,hu,rfl⟩ := sur ▸ h.1
    obtain ⟨v,hv,rfl⟩ := sur ▸ h.2.1
    rw [left, left]
    exact ⟨hu,hv,fun eq => h.2.2 (by simpa only [map_mul] using congrArg f eq)⟩
  have klass (r : G) :
      f '' {s | s ∈ reflsOf ds ⊥ ∧ Relation.EqvGen (linked ds ⊥) r s} =
      {s | s ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) (f r) s} := by
    ext t
    constructor
    · rintro ⟨s,⟨hs,p⟩,rfl⟩
      exact ⟨(mem _).mpr hs,eqvGen_image f forward p⟩
    · rintro ⟨ht,p⟩
      obtain ⟨s,hs,rfl⟩ := sur ▸ ht
      refine ⟨s,⟨hs,?_⟩,rfl⟩
      simpa only [left] using eqvGen_image back backward p
  refine Equiv.ofBijective (fun C => ⟨f '' C.1,?_⟩) ⟨?_,?_⟩
  · obtain ⟨r,hr,eq⟩ := C.2
    exact ⟨f r,(mem _).mpr hr,eq ▸ klass r⟩
  · intro C D e
    exact Subtype.ext (Set.image_injective.mpr inj (congrArg Subtype.val e))
  · rintro ⟨A,t,ht,rfl⟩
    obtain ⟨r,hr,rfl⟩ := sur ▸ ht
    exact ⟨⟨_,r,hr,rfl⟩,Subtype.ext (klass r)⟩

private theorem restricted_dimension (χ : F16.Bicolouring cs) (U : Finset B) (g : W) (F : Space)
    (hg : translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F) :
    Module.finrank ℝ (subsystemFlat cs U g F) + U.card = Module.finrank ℝ F := by
  let S := J[U]
  let A := fixSp cs (P2L3.gU χ U)
  let P := translate cs g⁻¹ F
  let E := (P.comap emb[S]).map emb[S]
  have hA : A ≤ P := (translate_le_iff cs g A F).mp hg
  have whole : P = E ⊔ A := by
    apply le_antisymm _ (sup_le (Submodule.map_comap_le _ _) hA)
    intro z hz
    have split : z ∈ LinearMap.range emb[S] ⊔ A := (root_space_and_fixed_space cs χ U).2 ▸ Submodule.mem_top
    obtain ⟨_,⟨x,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp split
    have hx : emb[S] x ∈ P := (P.add_mem_iff_left (hA hv)).mp hz
    exact Submodule.add_mem_sup ⟨x,hx,rfl⟩ hv
  have disj : E ⊓ A = ⊥ := by
    apply le_antisymm _ bot_le
    have le : E ≤ LinearMap.range emb[S] := fun _ ⟨z,_,hz⟩ => ⟨z,hz⟩
    exact (inf_le_inf_right A le).trans (root_space_and_fixed_space cs χ U).1.le
  have dim := Submodule.finrank_sup_add_finrank_inf_eq E A
  rw [← whole, disj, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective emb[S] (F13.Para.embed_injective S) (P.comap emb[S])).finrank_eq,
    show Module.finrank ℝ A = U.card from deleted_fixed_dimension cs χ U] at dim
  exact dim.symm.trans (sameType_finrank cs ⟨g⁻¹,rfl⟩)

private noncomputable abbrev conjEmbed (U : Finset B) (g : W) :
    (F13.restrictMatrix M J[U]).Group →* W :=
  (MulAut.conj g).toMonoidHom.comp inc[J[U]]

private theorem conjEmbed_injective (U : Finset B) (g : W) : Function.Injective (conjEmbed cs U g) :=
  (MulAut.conj g).injective.comp (F13.Para.psi_injective cs J[U])

private theorem reflection_image (χ : F16.Bicolouring cs) (U : Finset B) (g : W) :
    conjEmbed cs U g '' reflsOf sys[J[U]] ⊥ =
      reflsOf cs (translate cs g (fixSp cs (P2L3.gU χ U))) := by
  let S := J[U]
  let A := fixSp cs (P2L3.gU χ U)
  have base (p : (F13.restrictMatrix M S).Group) : A ≤ fixSp cs (inc[S] p) := by
    rw [parabolic_fix_decomposition cs χ U p]; exact le_sup_right
  have refl (p : (F13.restrictMatrix M S).Group) : cs.IsReflection (inc[S] p) ↔ sys[S].IsReflection p := by
    rw [refl_iff_length_one cs, parabolic_reflection_length cs χ U, refl_iff_length_one sys[S]]
  ext t
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨((refl p).mpr hp.1).conj g, ?_⟩
    intro z hz
    exact (conj_fix_mem cs g _ z).mpr (base p ((mem_translate_iff cs g z A).mp hz))
  · rintro ⟨ht,ha⟩
    have fix : A ≤ fixSp cs (g⁻¹ * t * g) := by
      intro x hx
      have eq := conj_fix_mem cs g⁻¹ t x
      rw [inv_inv] at eq
      exact eq.mpr (ha (Submodule.mem_map_of_mem hx))
    have mem := (parabolic_iff_fixes_deleted_space cs χ U _).mpr fix
    change g⁻¹ * t * g ∈ F13.parabolic cs S at mem
    rw [← F13.Para.psi_range] at mem
    obtain ⟨p,hp⟩ := mem
    refine ⟨p,⟨(refl p).mp (hp ▸ ?_),bot_le⟩,?_⟩
    · simpa only [inv_inv] using ht.conj g⁻¹
    · change g * inc[S] p * g⁻¹ = t
      rw [hp]; group

private theorem component_intersection_restrict (χ : F16.Bicolouring cs) (U : Finset B) (g : W)
    (C : Set (F13.restrictMatrix M J[U]).Group) :
    translate cs g (fixSp cs (P2L3.gU χ U)) ≤ interH cs (conjEmbed cs U g '' C) ∧
    subsystemFlat cs U g (interH cs (conjEmbed cs U g '' C)) = interH sys[J[U]] C := by
  let S := J[U]
  let A := fixSp cs (P2L3.gU χ U)
  have cut (p : (F13.restrictMatrix M S).Group) (x : S →₀ ℝ) :
      σ g (emb[S] x) ∈ fixSp cs (conjEmbed cs U g p) ↔ x ∈ fixSp sys[S] p := by
    change (_ ∈ fixSp cs (g * inc[S] p * g⁻¹)) ↔ _
    rw [conj_fix_mem, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, embed_action]
    exact (F13.Para.embed_injective S).eq_iff
  constructor
  · apply le_iInf fun t => le_iInf fun ht => ?_
    obtain ⟨r,_,rfl⟩ := ht
    intro z hz
    apply (conj_fix_mem cs g _ z).mpr
    have inA := (mem_translate_iff cs g z A).mp hz
    rw [parabolic_fix_decomposition cs χ U r]
    exact Submodule.mem_sup_right inA
  · ext z
    change emb[S] z ∈ translate cs g⁻¹ _ ↔ _
    rw [mem_translate_iff, inv_inv]
    simp only [interH, Submodule.mem_iInf]
    constructor
    · intro h p hp
      exact (cut p z).mp (h _ ⟨p,hp,rfl⟩)
    · rintro h _ ⟨p,hp,rfl⟩
      exact (cut p z).mpr (h p hp)

private theorem field_restricts_fix (χ : F16.Bicolouring cs) (U : Finset B) (g : W)
    (F : Space) (hg : translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F)
    (r : (F13.restrictMatrix M J[U]).Group) :
    F ≤ fixSp cs (conjEmbed cs U g r) ↔ subsystemFlat cs U g F ≤ fixSp sys[J[U]] r := by
  let S := J[U]
  let P := translate cs g⁻¹ F
  let A := fixSp cs (P2L3.gU χ U)
  have hA : A ≤ P := (translate_le_iff cs g A F).mp hg
  have test (v : V) : v ∈ fixSp cs (conjEmbed cs U g r) ↔ σ g⁻¹ v ∈ fixSp cs (inc[S] r) :=
    conj_fix_mem cs g _ v
  have cut (x : S →₀ ℝ) : emb[S] x ∈ fixSp cs (inc[S] r) ↔ x ∈ fixSp sys[S] r := by
    rw [HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, embed_action]
    exact (F13.Para.embed_injective S).eq_iff
  constructor
  · intro h x hx
    have hf : σ g (emb[S] x) ∈ F := by simpa only [inv_inv] using (mem_translate_iff cs g⁻¹ _ F).mp hx
    have := (test _).mp (h hf)
    exact (cut x).mp (by simpa only [HXPRINTBR.sg_inv_sg] using this)
  · intro h z hz
    apply (test _).mpr
    have mem : σ g⁻¹ z ∈ P := Submodule.mem_map_of_mem hz
    have split : σ g⁻¹ z ∈ LinearMap.range emb[S] ⊔ A := (root_space_and_fixed_space cs χ U).2 ▸ Submodule.mem_top
    obtain ⟨_,⟨x,rfl⟩,v,hv,eq⟩ := Submodule.mem_sup.mp split
    rw [← eq] at mem ⊢
    have hx := (P.add_mem_iff_left (hA hv)).mp mem
    have fixA : A ≤ fixSp cs (inc[S] r) := (parabolic_fix_decomposition cs χ U r) ▸ le_sup_right
    exact Submodule.add_mem _ ((cut x).mpr (h hx)) (fixA hv)

theorem component_powers_restriction (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group] (g : W) (F : Space)
    (hg : translate cs g (fixSp cs (P2L3.gU χ U)) ≤ F) (a : ℕ) :
    component_powers cs (translate cs g (fixSp cs (P2L3.gU χ U))) F a =
    component_powers sys[J[U]] ⊥ (subsystemFlat cs U g F) a := by
  let S := J[U]
  let f := conjEmbed cs U g
  let A := translate cs g (fixSp cs (P2L3.gU χ U))
  let P := subsystemFlat cs U g F
  let e := reflectedComponentEquiv cs sys[S] A f (conjEmbed_injective cs U g) (reflection_image cs χ U g)
  have codim (C : Set (F13.restrictMatrix M S).Group) :
      Fintype.card B - Module.finrank ℝ (interH cs (f '' C)) =
        Fintype.card S - Module.finrank ℝ (interH sys[S] C) := by
    obtain ⟨le,pr⟩ := component_intersection_restrict cs χ U g C
    have d := restricted_dimension cs χ U g _ le
    rw [pr] at d
    have c : Fintype.card S + U.card = Fintype.card B := complement_card U
    change Module.finrank ℝ (interH sys[S] C) + U.card = Module.finrank ℝ (interH cs (f '' C)) at d
    omega
  have coeff (C : CompIndex sys[S] ⊥) :
      coxNumC cs (e C).1 = coxNumC sys[S] C.1 ∧
      dimXC cs (e C).1 F = dimXC sys[S] C.1 P := by
    have ec : (e C).1 = f '' C.1 := rfl
    have pc : {t | t ∈ f '' C.1 ∧ F ≤ fixSp cs t} = f '' {t | t ∈ C.1 ∧ P ≤ fixSp sys[S] t} := by
      ext t
      constructor
      · rintro ⟨⟨p,hp,rfl⟩,le⟩
        exact ⟨p,⟨hp,(field_restricts_fix cs χ U g F hg p).mp le⟩,rfl⟩
      · rintro ⟨p,⟨hp,le⟩,rfl⟩
        exact ⟨⟨p,hp,rfl⟩,(field_restricts_fix cs χ U g F hg p).mpr le⟩
    rw [ec]
    constructor
    · unfold coxNumC rankC
      rw [Set.ncard_image_of_injective _ (conjEmbed_injective cs U g), codim]
    · unfold dimXC PC rankC
      rw [pc, codim, codim]
  unfold component_powers
  rw [← finprod_subtype_eq_finprod_cond, ← finprod_subtype_eq_finprod_cond,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ← Equiv.prod_comp e]
  apply Finset.prod_congr rfl
  intro C _
  rw [(coeff C).1,(coeff C).2]

private theorem powers_in_irreducible (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) :
    component_powers cs ⊥ F a = (1 + (a : ℚ) * P2L2.hC χ) ^ Module.finrank ℝ F := by
  simp only [component_powers, isComp_bot_iff cs hirr, finprod_cond_eq_left,
    coxNumC_all_reflections cs hirr χ, dimXC_all_reflections cs χ hF]

private theorem powers_with_base (Y F : Space) (a : ℕ) :
    component_powers cs Y F a = component_powers cs Y (F ⊔ Y) a := by
  apply finprod_congr fun C => finprod_congr fun hC => ?_
  have eq : {r | r ∈ C ∧ (F ⊔ Y) ≤ fixSp cs r} = {r | r ∈ C ∧ F ≤ fixSp cs r} := by
    ext r
    exact and_congr_right fun hr => by rw [sup_le_iff, and_iff_left (comp_subset cs hC hr).2]
  unfold dimXC PC
  rw [eq]

private theorem partition_powers (Y Z F : Space) (a : ℕ)
    (cover : ∀ t ∈ reflsOf cs ⊥, t ∈ reflsOf cs Y ∨ t ∈ reflsOf cs Z)
    (disj : ∀ t ∈ reflsOf cs Y, t ∉ reflsOf cs Z)
    (comm : ∀ r ∈ reflsOf cs Y, ∀ s ∈ reflsOf cs Z, Commute r s) :
    component_powers cs ⊥ F a = component_powers cs Y F a * component_powers cs Z F a := by
  have liftClass (P Q : Space)
      (cov : ∀ t ∈ reflsOf cs ⊥, t ∈ reflsOf cs P ∨ t ∈ reflsOf cs Q)
      (hc : ∀ r ∈ reflsOf cs P, ∀ s ∈ reflsOf cs Q, Commute r s)
      (t : W) (hr : t ∈ reflsOf cs P) :
      {s | s ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) t s} =
      {s | s ∈ reflsOf cs P ∧ Relation.EqvGen (linked cs P) t s} := by
    have inside {s v : W} (h : linked cs ⊥ s v) : s ∈ reflsOf cs P ↔ v ∈ reflsOf cs P := by
      constructor
      · intro hs
        exact (cov v h.2.1).resolve_right (fun hv => h.2.2 (hc s hs v hv))
      · intro hv
        exact (cov s h.1).resolve_right (fun hs => h.2.2 (hc v hv s hs).symm)
    have path {s v : W} (p : Relation.EqvGen (linked cs ⊥) s v) :
        (s ∈ reflsOf cs P ↔ v ∈ reflsOf cs P) ∧
          (s ∈ reflsOf cs P → Relation.EqvGen (linked cs P) s v) := by
      induction p with
      | rel s v h => exact ⟨inside h, fun hs => .rel _ _ ⟨hs,(inside h).mp hs,h.2.2⟩⟩
      | refl s => exact ⟨Iff.rfl,fun _ => .refl _⟩
      | symm s v h ih => exact ⟨ih.1.symm,fun hv => .symm _ _ (ih.2 (ih.1.mpr hv))⟩
      | trans s v w h k ih ik => exact ⟨ih.1.trans ik.1,fun hs => .trans _ _ _ (ih.2 hs) (ik.2 (ih.1.mp hs))⟩
    ext v
    constructor
    · rintro ⟨_,p⟩
      exact ⟨(path p).1.mp hr,(path p).2 hr⟩
    · rintro ⟨hv,p⟩
      refine ⟨⟨hv.1,bot_le⟩,eqvGen_image id (T := linked cs ⊥) ?_ p⟩
      exact fun x y h => ⟨⟨h.1.1,bot_le⟩,⟨h.2.1.1,bot_le⟩,h.2.2⟩
  have yl := liftClass Y Z cover comm
  have zl := liftClass Z Y (fun t h => (cover t h).symm) (fun s hs r hr => (comm r hr s hs).symm)
  have eq (C : Set W) : IsComp cs ⊥ C ↔ IsComp cs Y C ∨ IsComp cs Z C := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      rcases cover t ht with hy | hz
      · exact Or.inl ⟨t,hy,yl t hy⟩
      · exact Or.inr ⟨t,hz,zl t hz⟩
    · rintro (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
      · exact ⟨t,⟨ht.1,bot_le⟩,(yl t ht).symm⟩
      · exact ⟨t,⟨ht.1,bot_le⟩,(zl t ht).symm⟩
  have separate (C : Set W) (h : IsComp cs Y C) : ¬ IsComp cs Z C := by
    intro k
    obtain ⟨t,ht,e⟩ := h
    have hc : t ∈ C := e ▸ ⟨ht,.refl _⟩
    exact disj t ht (comp_subset cs k hc)
  unfold component_powers
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro C _
  by_cases h : IsComp cs Y C
  · simp [h,separate C h,(eq C).mpr (Or.inl h)]
  · by_cases k : IsComp cs Z C
    · simp [h,k,(eq C).mpr (Or.inr k)]
    · simp [h,k, show ¬ IsComp cs ⊥ C from fun p => ((eq C).mp p).elim h k]

section Products

private structure ProductModel {I K G H : Type} [Group G] [Group H]
    {D : CoxeterMatrix I} {E : CoxeterMatrix K}
    (ds : CoxeterSystem D G) (es : CoxeterSystem E H) where
  groupEquiv : G × H ≃* W
  spaceEquiv : ((I →₀ ℝ) × (K →₀ ℝ)) ≃ₗ[ℝ] (B →₀ ℝ)
  action (t : G × H) (v : (I →₀ ℝ) × (K →₀ ℝ)) :
    HXPRINTBR.sg cs (groupEquiv t) (spaceEquiv v) =
      spaceEquiv (HXPRINTBR.sg ds t.1 v.1, HXPRINTBR.sg es t.2 v.2)

variable {I K G H : Type} [Fintype I] [Fintype K] [Group G] [Group H]
  [Fintype G] [Fintype H] [DecidableEq I] [DecidableEq K] [DecidableEq G] [DecidableEq H]
  {D : CoxeterMatrix I} {E : CoxeterMatrix K} {ds : CoxeterSystem D G} {es : CoxeterSystem E H}

variable {cs}

private noncomputable def ProductModel.flip (m : ProductModel cs ds es) : ProductModel cs es ds where
  groupEquiv := MulEquiv.prodComm.trans m.groupEquiv
  spaceEquiv := (LinearEquiv.prodComm ℝ (K →₀ ℝ) (I →₀ ℝ)).trans m.spaceEquiv
  action t v := m.action t.swap v.swap

private noncomputable abbrev ProductModel.subspace (m : ProductModel cs ds es)
    (P : Submodule ℝ (I →₀ ℝ)) (Q : Submodule ℝ (K →₀ ℝ)) : Space :=
  (P.prod Q).map m.spaceEquiv.toLinearMap

private theorem ProductModel.mem_subspace (m : ProductModel cs ds es)
    (P : Submodule ℝ (I →₀ ℝ)) (Q : Submodule ℝ (K →₀ ℝ)) (v : (I →₀ ℝ) × (K →₀ ℝ)) :
    m.spaceEquiv v ∈ m.subspace P Q ↔ v.1 ∈ P ∧ v.2 ∈ Q := by
  change m.spaceEquiv.toLinearMap v ∈ (P.prod Q).map _ ↔ _
  constructor
  · rintro ⟨w,hw,eq⟩
    exact m.spaceEquiv.injective eq ▸ hw
  · exact fun h => ⟨v,h,rfl⟩

private theorem ProductModel.fixed (m : ProductModel cs ds es) (t : G × H) :
    fixSp cs (m.groupEquiv t) = m.subspace (fixSp ds t.1) (fixSp es t.2) := by
  ext x
  obtain ⟨v,rfl⟩ := m.spaceEquiv.surjective x
  rw [m.mem_subspace, HXPRINTBR.mem_fix, m.action, m.spaceEquiv.injective.eq_iff, Prod.ext_iff,
    HXPRINTBR.mem_fix, HXPRINTBR.mem_fix]

private theorem ProductModel.length (m : ProductModel cs ds es) (t : G × H) :
    reflLen cs (m.groupEquiv t) = reflLen ds t.1 + reflLen es t.2 := by
  have dim (P : Submodule ℝ (I →₀ ℝ)) (Q : Submodule ℝ (K →₀ ℝ)) :
      Module.finrank ℝ (m.subspace P Q) = Module.finrank ℝ P + Module.finrank ℝ Q := by
    rw [ProductModel.subspace, m.spaceEquiv.finrank_map_eq]
    let e : (P × Q) ≃ₗ[ℝ] ↥(P.prod Q) :=
      { toFun := fun p => ⟨(p.1.1,p.2.1),p.1.2,p.2.2⟩
        invFun := fun p => (⟨p.val.1,p.property.1⟩,⟨p.val.2,p.property.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have := Module.Free.of_divisionRing ℝ P
    have := Module.Free.of_divisionRing ℝ Q
    rw [← e.finrank_eq, Module.finrank_prod]
  have total := m.spaceEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_finsupp_self, Module.finrank_finsupp_self,
    Module.finrank_finsupp_self] at total
  have f := F9.carter_reflLength_add_finrank_ker cs (m.groupEquiv t)
  have q := F9.carter_reflLength_add_finrank_ker ds t.1
  have r := F9.carter_reflLength_add_finrank_ker es t.2
  change reflLen cs (m.groupEquiv t) + Module.finrank ℝ (fixSp cs (m.groupEquiv t)) = _ at f
  change reflLen ds t.1 + Module.finrank ℝ (fixSp ds t.1) = _ at q
  change reflLen es t.2 + Module.finrank ℝ (fixSp es t.2) = _ at r
  rw [m.fixed, dim] at f
  omega

private theorem ProductModel.ord (m : ProductModel cs ds es) (u v : G × H) :
    absOrd cs (m.groupEquiv u) (m.groupEquiv v) ↔ absOrd ds u.1 v.1 ∧ absOrd es u.2 v.2 := by
  have tri {I G : Type} [Group G] {D : CoxeterMatrix I} (s : CoxeterSystem D G) (u v : G) :
      reflLen s v ≤ reflLen s u + reflLen s (u⁻¹*v) := by
    obtain ⟨l,hl,hr,hp⟩ := F9.Carter.exists_list_reflLength s u
    obtain ⟨k,hk,hs,hq⟩ := F9.Carter.exists_list_reflLength s (u⁻¹*v)
    have bound := F9.Carter.reflLength_le_length s (w := v) (l++k)
      (fun t ht => (List.mem_append.mp ht).elim (hr t) (hs t)) (by simp [hp,hq])
    rw [List.length_append,hl,hk] at bound
    exact bound
  have t₁ := tri ds u.1 v.1
  have t₂ := tri es u.2 v.2
  simp only [absOrd, ← map_inv, ← map_mul, m.length, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
  omega

private noncomputable def ProductModel.intervals (m : ProductModel cs ds es) (χ : F16.Bicolouring cs)
    (d : F16.Bicolouring ds) (e : F16.Bicolouring es) (hc : m.groupEquiv (coxC d,coxC e) = coxC χ) :
    (P2L2.NCt d × P2L2.NCt e) ≃ P2L2.NCt χ :=
  { toFun := fun x => ⟨m.groupEquiv (x.1.1,x.2.1), hc ▸ (m.ord _ _).mpr ⟨x.1.2,x.2.2⟩⟩
    invFun := fun x => by
      let p := m.groupEquiv.symm x.1
      have ord : absOrd cs (m.groupEquiv p) (m.groupEquiv (coxC d, coxC e)) := by
        rw [hc, m.groupEquiv.apply_symm_apply]; exact x.2
      exact (⟨p.1,((m.ord _ _).mp ord).1⟩,⟨p.2,((m.ord _ _).mp ord).2⟩)
    left_inv := fun x => Prod.ext (Subtype.ext (congrArg Prod.fst (m.groupEquiv.symm_apply_apply _)))
      (Subtype.ext (congrArg Prod.snd (m.groupEquiv.symm_apply_apply _)))
    right_inv := fun x => Subtype.ext (m.groupEquiv.apply_symm_apply x.1) }

private theorem ProductModel.zeta (m : ProductModel cs ds es) (χ : F16.Bicolouring cs)
    (d : F16.Bicolouring ds) (e : F16.Bicolouring es) (hc : m.groupEquiv (coxC d,coxC e) = coxC χ)
    (u v : P2L2.NCt d × P2L2.NCt e) (a : ℕ) :
    let i := m.intervals χ d e hc
    (P2L2.zeta1 χ ^ a) (i u) (i v) =
      (P2L2.zeta1 d ^ a) u.1 v.1 * (P2L2.zeta1 e ^ a) u.2 v.2 := by
  let i := m.intervals χ d e hc
  have one (x y : P2L2.NCt d × P2L2.NCt e) : P2L2.zeta1 χ (i x) (i y) =
      P2L2.zeta1 d x.1 y.1 * P2L2.zeta1 e x.2 y.2 := by
    let p : G × H := (x.1.1,x.2.1)
    let q : G × H := (y.1.1,y.2.1)
    change (if absOrd cs (m.groupEquiv p) (m.groupEquiv q) then (1 : ℤ) else 0) = _
    rw [m.ord]
    by_cases h : absOrd ds p.1 q.1 <;> by_cases k : absOrd es p.2 q.2 <;>
      simp only [P2L2.zeta1, p, q] at h k ⊢ <;> simp [h,k]
  change (P2L2.zeta1 χ ^ a) (i u) (i v) = _
  induction a generalizing u v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, i.injective.eq_iff]
    by_cases hu : u.1 = v.1 <;> by_cases hv : u.2 = v.2 <;> simp [Prod.ext_iff,hu,hv]
  | succ a ih =>
    rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp i, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [ih, one]
    ring

private noncomputable abbrev ProductModel.leftFlat (m : ProductModel cs ds es) (F : Space) :=
  F.comap (m.spaceEquiv.toLinearMap.comp (LinearMap.inl ℝ (I →₀ ℝ) (K →₀ ℝ)))

private theorem ProductModel.block_test (m : ProductModel cs ds es) (P : Submodule ℝ (I →₀ ℝ))
    (Q : Submodule ℝ (K →₀ ℝ)) (F : Space) :
    m.subspace P Q ≤ F ↔ P ≤ m.leftFlat F ∧ Q ≤ m.flip.leftFlat F := by
  constructor
  · intro h
    exact ⟨fun x hx => h (Submodule.mem_map_of_mem (show (x,0) ∈ P.prod Q from ⟨hx,Q.zero_mem⟩)),
      fun x hx => h (Submodule.mem_map_of_mem (show (0,x) ∈ P.prod Q from ⟨P.zero_mem,hx⟩))⟩
  · rintro ⟨hp,hq⟩ _ ⟨⟨x,y⟩,h,rfl⟩
    have add := F.add_mem (hp h.1) (hq h.2)
    change m.spaceEquiv (x,0) + m.spaceEquiv (0,y) ∈ F at add
    change m.spaceEquiv (x,y) ∈ F
    simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using add

private theorem ProductModel.translated (m : ProductModel cs ds es) (g : G × H)
    (P : Submodule ℝ (I →₀ ℝ)) (Q : Submodule ℝ (K →₀ ℝ)) :
    translate cs (m.groupEquiv g) (m.subspace P Q) =
      m.subspace (translate ds g.1 P) (translate es g.2 Q) := by
  ext z
  obtain ⟨v,rfl⟩ := m.spaceEquiv.surjective z
  rw [mem_translate_iff, ← map_inv, m.action, m.mem_subspace, m.mem_subspace,
    mem_translate_iff, mem_translate_iff]
  rfl

private theorem ProductModel.order_fixed (m : ProductModel cs ds es) (u : G × H) :
    (P2T1.cardWX cs (fixSp cs (m.groupEquiv u)) : ℚ) =
    (P2T1.cardWX ds (fixSp ds u.1) : ℚ) * (P2T1.cardWX es (fixSp es u.2) : ℚ) := by
  rw [cardWX_sum, cardWX_sum, cardWX_sum, ← Equiv.sum_comp m.groupEquiv.toEquiv,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have cond : (∀ v ∈ fixSp cs (m.groupEquiv u), σ (m.groupEquiv (p,q)) v = v) ↔
      (∀ x ∈ fixSp ds u.1, HXPRINTBR.sg ds p x = x) ∧ (∀ y ∈ fixSp es u.2, HXPRINTBR.sg es q y = y) := by
    rw [m.fixed]
    constructor
    · intro h
      constructor
      · intro x hx
        have eq := h _ ((m.mem_subspace _ _ (x,0)).mpr ⟨hx,Submodule.zero_mem _⟩)
        rw [m.action] at eq
        exact congrArg Prod.fst (m.spaceEquiv.injective eq)
      · intro y hy
        have eq := h _ ((m.mem_subspace _ _ (0,y)).mpr ⟨Submodule.zero_mem _,hy⟩)
        rw [m.action] at eq
        exact congrArg Prod.snd (m.spaceEquiv.injective eq)
    · rintro ⟨hp,hq⟩ v hv
      obtain ⟨v,rfl⟩ := m.spaceEquiv.surjective v
      obtain ⟨hx,hy⟩ := (m.mem_subspace _ _ _).mp hv
      rw [m.action, hp _ hx, hq _ hy]
  change (if ∀ v ∈ fixSp cs (m.groupEquiv u), σ (m.groupEquiv (p,q)) v = v then (1 : ℚ) else 0) = _
  rw [cond]
  split_ifs <;> simp_all

theorem firstColumn_product (m : ProductModel cs ds es) (χ : F16.Bicolouring cs)
    (d : F16.Bicolouring ds) (e : F16.Bicolouring es) (hc : m.groupEquiv (coxC d,coxC e) = coxC χ)
    (F : Space) (a : ℕ) :
    firstColumn cs χ F a =
    firstColumn ds d (m.leftFlat F) a * firstColumn es e (m.flip.leftFlat F) a := by
  let i := m.intervals χ d e hc
  have top : i (fullTop ds d,fullTop es e) = fullTop cs χ := Subtype.ext hc
  rw [firstColumn, full_orbit_column, firstColumn, full_orbit_column, firstColumn, full_orbit_column,
    ← Equiv.sum_comp m.groupEquiv.toEquiv, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Equiv.sum_comp i, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  let t : G × H := (x.1,y.1)
  have pair := m.zeta χ d e hc (x,y) (fullTop ds d,fullTop es e) a
  change (P2L2.zeta1 χ ^ a) (i (x,y)) (i (fullTop ds d,fullTop es e)) = _ at pair
  rw [top] at pair
  have v : (i (x,y)).1 = m.groupEquiv t := rfl
  simp only [v, pair, Int.cast_mul]
  rw [show m.groupEquiv.toEquiv (p,q) = m.groupEquiv (p,q) from rfl,
    m.order_fixed, m.fixed, m.translated, m.block_test]
  dsimp only [t,Prod.fst,Prod.snd]
  split_ifs <;> simp_all [div_mul_div_comm]

private noncomputable abbrev ProductModel.leftBase (m : ProductModel cs ds es) : Space :=
  m.subspace ⊥ ⊤

private theorem length_zero_eq {I G : Type} [Group G] {D : CoxeterMatrix I}
    (s : CoxeterSystem D G) (g : G) (z : reflLen s g = 0) : g = 1 := by
  obtain ⟨l,hl,_,hp⟩ := F9.Carter.exists_list_reflLength s g
  rw [List.length_eq_zero_iff.mp (hl.trans z),List.prod_nil] at hp
  exact hp.symm

private theorem ProductModel.reflections (m : ProductModel cs ds es) (t : G × H)
    (hr : cs.IsReflection (m.groupEquiv t)) :
    (ds.IsReflection t.1 ∧ t.2 = 1) ∨ (t.1 = 1 ∧ es.IsReflection t.2) := by
  have len := (refl_iff_length_one cs _).mp hr
  rw [m.length] at len
  by_cases hz : reflLen ds t.1 = 0
  · exact Or.inr ⟨length_zero_eq ds _ hz,(refl_iff_length_one es _).mpr (by omega)⟩
  · exact Or.inl ⟨(refl_iff_length_one ds _).mpr (by omega),length_zero_eq es _ (by omega)⟩

private theorem ProductModel.fixes_base (m : ProductModel cs ds es) (t : G × H) :
    m.leftBase ≤ fixSp cs (m.groupEquiv t) ↔ t.2 = 1 := by
  rw [m.fixed]
  constructor
  · intro h
    apply F13.Glue.geometricRepresentation_injective es
    apply LinearMap.ext
    intro y
    have hy := (m.mem_subspace _ _ (0,y)).mp (h ((m.mem_subspace ⊥ ⊤ (0,y)).mpr ⟨Submodule.zero_mem _,trivial⟩))
    change HXPRINTBR.sg es t.2 y = HXPRINTBR.sg es 1 y
    rw [HXPRINTBR.sg_one]; exact HXPRINTBR.mem_fix.mp hy.2
  · intro h v hv
    obtain ⟨v,rfl⟩ := m.spaceEquiv.surjective v
    have hy := (m.mem_subspace ⊥ ⊤ v).mp hv
    have h0 : v.1 = 0 := (Submodule.mem_bot _).mp hy.1
    apply (m.mem_subspace _ _ _).mpr
    rw [h0,h]
    exact ⟨Submodule.zero_mem _,HXPRINTBR.mem_fix.mpr (HXPRINTBR.sg_one es _)⟩

private theorem ProductModel.powers_partition (m : ProductModel cs ds es) (F : Space) (a : ℕ) :
    component_powers cs ⊥ F a = component_powers cs m.leftBase F a * component_powers cs m.flip.leftBase F a := by
  have left (t : G × H) : m.leftBase ≤ fixSp cs (m.groupEquiv t) ↔ t.2 = 1 := m.fixes_base t
  have right (t : G × H) : m.flip.leftBase ≤ fixSp cs (m.groupEquiv t) ↔ t.1 = 1 := m.flip.fixes_base t.swap
  apply partition_powers
  · intro t ht
    obtain ⟨p,rfl⟩ := m.groupEquiv.surjective t
    rcases m.reflections p ht.1 with h | h
    · exact Or.inl ⟨ht.1,(left p).mpr h.2⟩
    · exact Or.inr ⟨ht.1,(right p).mpr h.1⟩
  · rintro t ht hs
    obtain ⟨⟨p,q⟩,rfl⟩ := m.groupEquiv.surjective t
    obtain rfl : q = 1 := (left _).mp ht.2
    obtain rfl : p = 1 := (right _).mp hs.2
    have one : m.groupEquiv (1,1) = 1 := map_one m.groupEquiv
    exact (ht.1.length_mul_right_ne 1) (by rw [one,mul_one])
  · intro t ht s hs
    obtain ⟨⟨p,q⟩,rfl⟩ := m.groupEquiv.surjective t
    obtain ⟨⟨u,v⟩,rfl⟩ := m.groupEquiv.surjective s
    obtain rfl : q = 1 := (left _).mp ht.2
    obtain rfl : u = 1 := (right _).mp hs.2
    change m.groupEquiv (p,1) * m.groupEquiv (1,v) = _
    rw [← map_mul,← map_mul]
    simp

private theorem ProductModel.flat_left (m : ProductModel cs ds es) {F : Space} (hF : P2T1.IsFlat cs F) :
    P2T1.IsFlat ds (m.leftFlat F) := by
  obtain ⟨T,refl,eq⟩ := hF
  let T' := Finset.univ.filter (fun p : G => ds.IsReflection p ∧ m.groupEquiv (p,1) ∈ T)
  refine ⟨T',fun p hp => (Finset.mem_filter.mp hp).2.1,?_⟩
  ext x
  change m.spaceEquiv (x,0) ∈ F ↔ _
  rw [eq]
  simp only [Submodule.mem_iInf]
  constructor
  · intro h p hp
    have fix := h _ (Finset.mem_filter.mp hp).2.2
    rw [m.fixed, m.mem_subspace] at fix
    exact fix.1
  · intro h t ht
    obtain ⟨⟨p,q⟩,rfl⟩ := m.groupEquiv.surjective t
    have cases := m.reflections (p,q) (refl _ ht)
    rw [m.fixed, m.mem_subspace]
    rcases cases with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · change q = 1 at h₂
      subst q
      exact ⟨h p (Finset.mem_filter.mpr ⟨Finset.mem_univ p,h₁,ht⟩),Submodule.zero_mem _⟩
    · change p = 1 at h₁
      subst p
      exact ⟨HXPRINTBR.mem_fix.mpr (HXPRINTBR.sg_one ds x),Submodule.zero_mem _⟩

private theorem ProductModel.leftFlat_sup_base (m : ProductModel cs ds es) {F : Space}
    (hF : P2T1.IsFlat cs F) : m.leftFlat (F ⊔ m.leftBase) = m.leftFlat F := by
  have proj (v : (I →₀ ℝ) × (K →₀ ℝ)) (hv : m.spaceEquiv v ∈ F) : m.spaceEquiv (v.1,0) ∈ F := by
    obtain ⟨T,_,eq⟩ := hF
    rw [eq] at hv ⊢
    simp only [Submodule.mem_iInf] at hv ⊢
    intro t ht
    obtain ⟨p,rfl⟩ := m.groupEquiv.surjective t
    have mem := hv _ ht
    rw [m.fixed,m.mem_subspace] at mem ⊢
    exact ⟨mem.1,Submodule.zero_mem _⟩
  apply le_antisymm _ (Submodule.comap_mono le_sup_left)
  intro x hx
  obtain ⟨v,hv,w,hw,eq⟩ := Submodule.mem_sup.mp hx
  obtain ⟨v,rfl⟩ := m.spaceEquiv.surjective v
  obtain ⟨w,rfl⟩ := m.spaceEquiv.surjective w
  have hw0 := (Submodule.mem_bot _).mp ((m.mem_subspace ⊥ ⊤ w).mp hw).1
  change m.spaceEquiv v + m.spaceEquiv w = m.spaceEquiv (x,0) at eq
  rw [← map_add] at eq
  have hx0 := congrArg Prod.fst (m.spaceEquiv.injective eq)
  change v.1 + w.1 = x at hx0
  rw [hw0, add_zero] at hx0
  change m.spaceEquiv (x,0) ∈ F
  rw [← hx0]; exact proj v hv

end Products

private noncomputable def standardSplitSpace (S T : Set B) (part : ∀ i, i ∈ S ↔ i ∉ T) :
    ((S →₀ ℝ) × (T →₀ ℝ)) ≃ₗ[ℝ] (B →₀ ℝ) := by
  let L := (emb[S]).coprod emb[T]
  have own (C : Set B) (x : C →₀ ℝ) (i : C) : emb[C] x i.val = x i :=
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective x i
  have other (C : Set B) (x : C →₀ ℝ) (i : B) (h : i ∉ C) : emb[C] x i = 0 :=
    Finsupp.mapDomain_of_notMem_range x i (fun ⟨j,eq⟩ => h (eq ▸ j.property))
  have atS (v : (S →₀ ℝ) × (T →₀ ℝ)) (i : S) : L v i.val = v.1 i := by
    change emb[S] v.1 i.val + emb[T] v.2 i.val = _
    rw [own, other T _ _ ((part _).mp i.property), add_zero]
  have atT (v : (S →₀ ℝ) × (T →₀ ℝ)) (i : T) : L v i.val = v.2 i := by
    change emb[S] v.1 i.val + emb[T] v.2 i.val = _
    rw [other S _ _ (fun h => (part _).mp h i.property), own, zero_add]
  apply LinearEquiv.ofBijective L
  constructor
  · intro v w eq
    exact Prod.ext (Finsupp.ext fun i => (atS v i).symm.trans (eq ▸ atS w i))
      (Finsupp.ext fun i => (atT v i).symm.trans (eq ▸ atT w i))
  · intro z
    let v := (z.subtypeDomain (· ∈ S),z.subtypeDomain (· ∈ T))
    refine ⟨v,Finsupp.ext fun i => ?_⟩
    by_cases hs : i ∈ S
    · exact atS v ⟨i,hs⟩
    · exact atT v ⟨i,Classical.byContradiction (fun ht => hs ((part i).mpr ht))⟩

private theorem independent_action (S T : Set B) (cross : ∀ i : S, ∀ j : T, M i.val j.val = 2)
    (p : (F13.restrictMatrix M S).Group) (y : T →₀ ℝ) : σ (inc[S] p) (emb[T] y) = emb[T] y := by
  have zero (i : S) : φ i.val (emb[T] y) = 0 := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy,add_zero]
    | single j b =>
      rw [F13.Para.embed_single]
      change F8.CoxeterMatrix.geometricForm M (Finsupp.single i.val 1) (Finsupp.single j.val b) = 0
      rw [F8.Bridge.geometricForm_single_single, cross i j]
      simp [Real.cos_pi_div_two]
  induction p using sys[S].simple_induction_left with
  | one => rw [map_one, HXPRINTBR.sg_one]
  | mul_simple_left p i ih =>
    rw [map_mul,HXPRINTBR.sg_mul,ih,F13.Para.psi_simple]
    exact (simple_fixes_iff_coord_zero cs _ _).mpr (zero i)

private noncomputable def standardProductModel (S T : Set B) (part : ∀ i, i ∈ S ↔ i ∉ T)
    (cross : ∀ i : S, ∀ j : T, M i.val j.val = 2) :
    ProductModel cs sys[S] sys[T] := by
  let L := standardSplitSpace S T part
  have first (p : (F13.restrictMatrix M S).Group) (x : S →₀ ℝ) (y : T →₀ ℝ) :
      σ (inc[S] p) (L (x,y)) = L (HXPRINTBR.sg sys[S] p x,y) := by
    change σ (inc[S] p) (emb[S] x + emb[T] y) = emb[S] (HXPRINTBR.sg sys[S] p x) + emb[T] y
    rw [map_add, embed_action, independent_action cs S T cross]
  have last (q : (F13.restrictMatrix M T).Group) (x : S →₀ ℝ) (y : T →₀ ℝ) :
      σ (inc[T] q) (L (x,y)) = L (x,HXPRINTBR.sg sys[T] q y) := by
    change σ (inc[T] q) (emb[S] x + emb[T] y) = emb[S] x + emb[T] (HXPRINTBR.sg sys[T] q y)
    rw [map_add, embed_action, independent_action cs T S (fun j i => (M.symmetric _ _).trans (cross i j))]
  have comm (p : (F13.restrictMatrix M S).Group) (q : (F13.restrictMatrix M T).Group) :
      Commute (inc[S] p) (inc[T] q) := by
    apply F13.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro z
    obtain ⟨⟨x,y⟩,rfl⟩ := L.surjective z
    change σ (inc[S] p * inc[T] q) _ = σ (inc[T] q * inc[S] p) _
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul,last,first,first,last]
  let f : ((F13.restrictMatrix M S).Group × (F13.restrictMatrix M T).Group) →* W :=
    { toFun := fun t => inc[S] t.1 * inc[T] t.2
      map_one' := by simp
      map_mul' := fun u v => by
        change inc[S] (u.1*v.1) * inc[T] (u.2*v.2) = _
        rw [map_mul,map_mul]
        rw [mul_assoc, ← mul_assoc (inc[S] v.1), (comm v.1 u.2).eq]
        simp only [mul_assoc] }
  have act (t) (v) : σ (f t) (L v) = L (HXPRINTBR.sg sys[S] t.1 v.1, HXPRINTBR.sg sys[T] t.2 v.2) := by
    change σ (inc[S] t.1 * inc[T] t.2) (L (v.1,v.2)) = _
    rw [HXPRINTBR.sg_mul,last,first]
  have onto : Function.Surjective f := by
    intro w
    induction w using cs.simple_induction_left with
    | one => exact ⟨1,map_one f⟩
    | mul_simple_left w i ih =>
      obtain ⟨p,rfl⟩ := ih
      suffices h : ∃ z, f z = cs.simple i by
        obtain ⟨z,hz⟩ := h
        exact ⟨z*p,by rw [map_mul,hz]⟩
      by_cases hs : i ∈ S
      · refine ⟨(sys[S].simple ⟨i,hs⟩,1),?_⟩
        change inc[S] (sys[S].simple ⟨i,hs⟩) * inc[T] 1 = _
        rw [F13.Para.psi_simple,map_one,mul_one]
      · have ht : i ∈ T := by_contra fun h => hs ((part i).mpr h)
        refine ⟨(1,sys[T].simple ⟨i,ht⟩),?_⟩
        change inc[S] 1 * inc[T] (sys[T].simple ⟨i,ht⟩) = _
        rw [F13.Para.psi_simple,map_one,one_mul]
  have inj : Function.Injective f := by
    intro t u eq
    have applyEq (v) := L.injective ((act t v).symm.trans (eq ▸ act u v))
    apply Prod.ext
    · apply F13.Glue.geometricRepresentation_injective sys[S]
      exact LinearMap.ext fun x => congrArg Prod.fst (applyEq (x,0))
    · apply F13.Glue.geometricRepresentation_injective sys[T]
      exact LinearMap.ext fun y => congrArg Prod.snd (applyEq (0,y))
  exact ⟨MulEquiv.ofBijective f ⟨inj,onto⟩,L,act⟩

private theorem standard_factor_powers (χ : F16.Bicolouring cs) (U : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group]
    {K H : Type} [Group H] [Fintype K] [Fintype H] [DecidableEq K] [DecidableEq H]
    {E : CoxeterMatrix K} {es : CoxeterSystem E H} (m : ProductModel cs sys[J[U]] es)
    (product : m.groupEquiv (coxC (induced_colouring cs χ J[U]),1) = P2L3.gU χ U)
    (axis : ∀ x : ↥(J[U]) →₀ ℝ, m.spaceEquiv (x,0) = emb[J[U]] x)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ) :
    component_powers cs m.leftBase F a =
    component_powers sys[J[U]] ⊥ (m.leftFlat F) a := by
  let S := J[U]
  have one : fixSp es 1 = ⊤ := by
    apply top_unique
    intro x _
    exact HXPRINTBR.mem_fix.mpr (HXPRINTBR.sg_one es x)
  have base : fixSp cs (P2L3.gU χ U) = m.leftBase := by
    rw [← product, m.fixed, HXPRINTBR.fix_c_bot, one]
  have restriction (D : Space) : subsystemFlat cs U 1 D = m.leftFlat D := by
    ext x
    change emb[S] x ∈ translate cs (1 : W)⁻¹ D ↔ m.spaceEquiv (x,0) ∈ D
    rw [inv_one, translate_one, axis]
  have sub : translate cs 1 (fixSp cs (P2L3.gU χ U)) ≤ F ⊔ m.leftBase := by
    rw [translate_one,base]; exact le_sup_right
  have h := component_powers_restriction cs χ U 1 (F ⊔ m.leftBase) sub a
  rw [translate_one,base,restriction,m.leftFlat_sup_base hF] at h
  exact (powers_with_base cs m.leftBase F a).trans h

private theorem standard_product_cox (χ : F16.Bicolouring cs) (U V₀ : Finset B)
    (part : ∀ i, i ∈ J[U] ↔ i ∉ J[V₀])
    (cross : ∀ i : ↥(J[U]), ∀ j : ↥(J[V₀]), M i.val j.val = 2) :
    (standardProductModel cs J[U] J[V₀] part cross).groupEquiv
      (coxC (induced_colouring cs χ J[U]),coxC (induced_colouring cs χ J[V₀])) = coxC χ := by
  let S := J[U]
  let T := J[V₀]
  let d := induced_colouring cs χ S
  let e := induced_colouring cs χ T
  let m := standardProductModel cs S T part cross
  have colour (b : Bool) :
      m.groupEquiv (d.prod b,e.prod b) = χ.prod b := by
    change inc[S] (d.prod b) * inc[T] (e.prod b) = _
    rw [induced_colour_product cs χ U, induced_colour_product cs χ V₀]
    let A := Finset.univ.filter fun i : B => χ.colour i = b
    let L := Finset.univ.filter fun i : B => χ.colour i = b ∧ i ∉ U
    let R := Finset.univ.filter fun i : B => χ.colour i = b ∧ i ∉ V₀
    have list : χ.prod b = (A.toList.map cs.simple).prod := by
      unfold F16.Bicolouring.prod
      change A.noncommProd cs.simple _ = _
      have extract (v : Multiset W) (l : List W) (h : v = ↑l) (c) : v.noncommProd c = l.prod := by
        subst v; exact Multiset.noncommProd_coe _ _
      unfold Finset.noncommProd
      exact extract _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _
    have disj : List.Disjoint L.toList R.toList := by
      intro i hi hj
      exact (part i).mp (Finset.mem_filter.mp (L.mem_toList.mp hi)).2.2
        (Finset.mem_filter.mp (R.mem_toList.mp hj)).2.2
    have perm : (L.toList ++ R.toList).Perm A.toList := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
        ⟨L.nodup_toList,R.nodup_toList,fun x hx y hy eq => disj hx (eq ▸ hy)⟩) A.nodup_toList).mpr
      intro i
      simp only [List.mem_append,Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,L,R,A]
      constructor
      · rintro (h|h) <;> exact h.1
      · intro h
        by_cases hs : i ∈ S
        · exact Or.inl ⟨h,hs⟩
        · exact Or.inr ⟨h, Classical.byContradiction (fun ht => hs ((part i).mpr ht))⟩
    have comm : (A.toList.map cs.simple).Pairwise Commute := by
      apply List.pairwise_of_forall_mem_list
      rintro x hx y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact χ.comm i j ((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.symm)
    rw [list]
    simpa only [List.map_append,List.prod_append] using ((perm.symm.map cs.simple).prod_eq' comm).symm
  change m.groupEquiv (d.prod true*d.prod false,e.prod true*e.prod false) = χ.prod true*χ.prod false
  change m.groupEquiv ((d.prod true,e.prod true)*(d.prod false,e.prod false)) = _
  rw [map_mul,colour,colour]

private theorem split_count_from_factors (χ : F16.Bicolouring cs) (U V₀ : Finset B)
    [Fintype (F13.restrictMatrix M J[U]).Group] [Fintype (F13.restrictMatrix M J[V₀]).Group]
    (part : ∀ i, i ∈ J[U] ↔ i ∉ J[V₀])
    (cross : ∀ i : ↥(J[U]), ∀ j : ↥(J[V₀]), M i.val j.val = 2)
    {F : Space} (hF : P2T1.IsFlat cs F) (a : ℕ)
    (countU : ∀ P, P2T1.IsFlat sys[J[U]] P →
      firstColumn sys[J[U]] (induced_colouring cs χ J[U]) P a = component_powers sys[J[U]] ⊥ P a)
    (countV : ∀ P, P2T1.IsFlat sys[J[V₀]] P →
      firstColumn sys[J[V₀]] (induced_colouring cs χ J[V₀]) P a = component_powers sys[J[V₀]] ⊥ P a) :
    firstColumn cs χ F a = component_powers cs ⊥ F a := by
  let S := J[U]
  let T := J[V₀]
  let d := induced_colouring cs χ S
  let e := induced_colouring cs χ T
  let m := standardProductModel cs S T part cross
  have pS : m.groupEquiv (coxC d,1) = P2L3.gU χ U := by
    change inc[S] (coxC d) * inc[T] 1 = _
    rw [map_one,mul_one,induced_coxeter_product cs χ U]
  have pT : m.flip.groupEquiv (coxC e,1) = P2L3.gU χ V₀ := by
    change inc[S] 1 * inc[T] (coxC e) = _
    rw [map_one,one_mul,induced_coxeter_product cs χ V₀]
  have axisS (x : S →₀ ℝ) : m.spaceEquiv (x,0) = emb[S] x := by
    change emb[S] x + emb[T] 0 = _; rw [map_zero,add_zero]
  have axisT (y : T →₀ ℝ) : m.flip.spaceEquiv (y,0) = emb[T] y := by
    change emb[S] 0 + emb[T] y = _; rw [map_zero,zero_add]
  rw [firstColumn_product m χ d e (standard_product_cox cs χ U V₀ part cross), m.powers_partition,
    countU _ (m.flat_left hF), countV _ (m.flip.flat_left hF),
    standard_factor_powers cs χ U m pS axisS hF a, standard_factor_powers cs χ V₀ m.flip pT axisT hF a]

private theorem disconnected_partition (nonempty : Nonempty B) (disconnected : ¬ F26.IsIrreducible M) :
    ∃ U V₀ : Finset B, Nonempty ↥(J[U]) ∧ Nonempty ↥(J[V₀]) ∧
      Fintype.card ↥(J[U]) < Fintype.card B ∧ Fintype.card ↥(J[V₀]) < Fintype.card B ∧
      (∀ i, i ∈ J[U] ↔ i ∉ J[V₀]) ∧ (∀ i : ↥(J[U]), ∀ j : ↥(J[V₀]), M i.val j.val = 2) := by
  let G := F26.coxeterGraph M
  letI : Nonempty B := nonempty
  have ns : ¬ ∀ i j, G.Reachable i j := fun h => disconnected ⟨nonempty,⟨h⟩⟩
  obtain ⟨i,j,hn⟩ := by simpa only [not_forall] using ns
  let U := Finset.univ.filter (fun b : B => ¬ G.Reachable i b)
  let V₀ := Finset.univ.filter (fun b : B => G.Reachable i b)
  have uc (b : B) : b ∈ U ↔ ¬ G.Reachable i b := by simp [U]
  have vc (b : B) : b ∈ V₀ ↔ G.Reachable i b := by simp [V₀]
  have part (b : B) : b ∈ J[U] ↔ b ∉ J[V₀] := by
    change (b ∉ U) ↔ ¬ b ∉ V₀
    simp only [uc,vc,not_not]
  have hi : i ∈ V₀ := (vc i).mpr SimpleGraph.Reachable.rfl
  have hj : j ∈ U := (uc j).mpr hn
  have ub : 0 < U.card := Finset.card_pos.mpr ⟨j,hj⟩
  have vb : 0 < V₀.card := Finset.card_pos.mpr ⟨i,hi⟩
  have cu := complement_card U
  have cv := complement_card V₀
  refine ⟨U,V₀,⟨i,fun h => (uc i).mp h ((vc i).mp hi)⟩,⟨j,fun h => hn ((vc j).mp h)⟩,
    by omega,by omega,part,?_⟩
  intro x y
  by_contra h
  have hx : G.Reachable i x.val := Classical.byContradiction (fun h => x.2 ((uc _).mpr h))
  have ne : x.val ≠ y.val := fun eq => y.2 ((vc _).mpr (eq ▸ hx))
  have edge : G.Adj x.val y.val := ⟨ne,Or.inl h⟩
  exact y.2 ((vc _).mpr (hx.trans edge.reachable))

private theorem all_smaller_counts (n a : ℕ)
    (irrCount : ∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
      (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
      F26.IsIrreducible M' → Fintype.card B' < n → ∀ P, P2T1.IsFlat cs' P →
      firstColumn cs' χ' P a = (1 + (a : ℚ) * P2L2.hC χ') ^ Module.finrank ℝ P)
    (χ : F16.Bicolouring cs) (hn : Nonempty B) (hr : Fintype.card B < n)
    (F : Space) (hF : P2T1.IsFlat cs F) : firstColumn cs χ F a = component_powers cs ⊥ F a := by
  generalize hk : Fintype.card B = k at hr
  induction k using Nat.strong_induction_on generalizing B W with
  | h k ih =>
    by_cases irr : F26.IsIrreducible M
    · exact (irrCount B W M cs χ irr (hk ▸ hr) F hF).trans (powers_in_irreducible cs χ irr hF a).symm
    · obtain ⟨U,V₀,nu,nv,ku,kv,part,cross⟩ := disconnected_partition hn irr
      let S := (U : Set B)ᶜ
      let T := (V₀ : Set B)ᶜ
      letI : Finite (F13.restrictMatrix M S).Group := Finite.of_injective _ (F13.Para.psi_injective cs S)
      letI : Finite (F13.restrictMatrix M T).Group := Finite.of_injective _ (F13.Para.psi_injective cs T)
      letI : Fintype (F13.restrictMatrix M S).Group := Fintype.ofFinite _
      letI : Fintype (F13.restrictMatrix M T).Group := Fintype.ofFinite _
      have ltS : Fintype.card S < n := (ku.trans_eq hk).trans hr
      have ltT : Fintype.card T < n := (kv.trans_eq hk).trans hr
      apply split_count_from_factors cs χ U V₀ part cross hF
      · intro P hp
        apply ih (Fintype.card S) (ku.trans_eq hk)
        all_goals first | assumption | rfl | omega
      · intro P hp
        apply ih (Fintype.card T) (kv.trans_eq hk)
        all_goals first | assumption | rfl | omega

end OrbitSums

end Restriction

end Geometry

end ChamberFaces

end ProperSum

end HXP2PSAux

theorem P2PS.unitProof_P2PS : P2PS.UNIT_P2PS := by
  classical
  intro B W _ _ _ _ _ M cs χ hirr rank μ hμ X hX dim ih
  dsimp only
  intro a ha
  have component (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
      (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs')
      (irr : F26.IsIrreducible M') (smaller : Fintype.card B' < Fintype.card B)
      (F' : Submodule ℝ (B' →₀ ℝ)) (flat : P2T1.IsFlat cs' F') :
      (∑ᶠ (Z : Submodule ℝ (B' →₀ ℝ)) (_ : P2T1.IsFlat cs' Z ∧ Z ≤ F'),
        (P2T1.Kpos cs' χ' Z a : ℚ) * (P2T1.cardN cs' Z : ℚ) / (P2T1.cardWX cs' Z : ℚ)) =
        (1 + (a : ℚ) * P2L2.hC χ') ^ Module.finrank ℝ F' :=
    HXP2PSAux.component_count_from_induction cs' χ' flat a fun ν hν Z hZ =>
      ih B' W' M' cs' χ' irr ν hν Z hZ (Or.inl smaller) a ha
  apply HXP2PSAux.proper_sum_of_chamber_incidence cs χ hirr hμ hX a
  case faces => exact fun Y hY _ => HXP2PSAux.proper_chamber_euler cs χ hY
  case parabolic =>
    intro U hU F hF hFX hdim
    rw [HXP2PSAux.chamber_column_as_component_powers cs χ U hF a]
    let S : Set B := (U : Set B)ᶜ
    let H := (F13.restrictMatrix M S).Group
    letI : Finite H := Finite.of_injective _ (F13.Para.psi_injective cs S)
    letI : Fintype H := Fintype.ofFinite H
    apply (eq_div_iff (HXP2PSAux.pointwise_order_ne_zero cs _)).mpr
    rw [HXP2PSAux.parabolic_column_restriction cs χ U F a]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : HXP2PSAux.translate cs g (PRINTBR.fixSp cs (P2L3.gU χ U)) ≤ F
    · simp only [if_pos hg]
      have flat := HXP2PSAux.restrict_flat cs χ U (HXP2PSAux.translate_flat cs g⁻¹ hF)
        ((HXP2PSAux.translate_le_iff cs g _ _).mp hg)
      have smaller : Fintype.card S < Fintype.card B := by
        have card : Fintype.card S + U.card = Fintype.card B := HXP2PSAux.complement_card U
        have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
        omega
      rw [HXP2PSAux.component_powers_restriction cs χ U g F hg a]
      have nonempty : Nonempty S := by
        apply Fintype.card_pos_iff.mp
        have card : Fintype.card S + U.card = Fintype.card B := HXP2PSAux.complement_card U
        have upper : Module.finrank ℝ F ≤ Fintype.card B := by simpa only [Module.finrank_finsupp_self] using F.finrank_le
        omega
      exact HXP2PSAux.all_smaller_counts _ (Fintype.card B) a component _ nonempty smaller _ flat
    · simp only [if_neg hg]

namespace P2PSBridge

theorem bridge_Bm : @HXP2PSAux.P2L1F.Bm = @P2L1F.Bm := rfl

end P2PSBridge
