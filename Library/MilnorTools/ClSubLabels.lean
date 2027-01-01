/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootImage

@[expose] public section

/-!
# New faces and the lexicographic order

HAND PROOF. (1) If z makes a positive root r negative, then z s_r is shorter than z (`shorter`). The reflection s_r fixes each vector orthogonal to r (`refl_fix`).
(2) Let X be a set of vectors, and let z keep each positive root orthogonal to X positive. Then z is the unique shortest element among the elements that agree with z on X (`coset_min`). By (1) a shortest element has the same property, because s_r fixes X when r is orthogonal to X. Let u be a second element with this property. Then z⁻¹u fixes X and permutes the positive roots orthogonal to X. So it fixes the sum of the fundamental weights, and only the identity fixes this vector (`fix_v0`).
(3) The sentence `S51` (`s51_proved`): list the pairs (C_i, z_i) by length and then by the lexicographic order. A face f of C_i lies in no earlier facet if and only if C_i is the first cluster that contains f and z_i keeps the positive roots orthogonal to the vectors of f positive. For the first direction, if a condition fails, then the pair (C', z_i) with an earlier cluster C', or the pair (C_i, z_i s_r) with a shorter element, comes earlier and contains the face. For the other direction, let an earlier facet contain the face. By (2) it has the same element z_i. Then its cluster comes earlier in the lexicographic order, against the choice of C_i.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace P1MIN3

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Copied

variable (Q : CoxFactor)

theorem bf_grp (w : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q w x) (grp Q w y) = bf Q x y :=
  geometricForm_geometricRepresentation Q.cs w x y

theorem sign_root {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : IsPosRoot Q r ∨ IsPosRoot Q (-r) := by
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr, fun i => neg_nonneg.2 (h i)⟩

/-- `v_0`, the sum of the fundamental weights: positive on every positive root. -/
noncomputable def v0 : Q.B →₀ ℝ := ∑ i, omegaV Q i

theorem v0_pos {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) : 0 < bf Q r (v0 Q) := by
  classical
  unfold v0 bf
  rw [map_sum]
  have h (i : Q.B) : F16.CoxeterMatrix.geometricForm Q.M r (omegaV Q i) = r i := U09b2Aux.omega_pair Q i r
  simp only [h]
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hr.2 i)
  intro h0
  apply root_ne_zero Q.cs hr.1
  ext i
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hr.2 i)).1 h0.symm i (Finset.mem_univ i)

/-- The reflection of a positive root that `z` makes negative shortens `z`. -/
theorem shorter (z : Q.G) {r : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hz : ¬ IsPosRoot Q (grp Q z r)) :
    Q.cs.length (z * rootRefl Q.cs r) < Q.cs.length z := by
  obtain ⟨w, i, he, hw⟩ : ∃ w i, grp Q w (simpleRoot i) = r ∧ rootRefl Q.cs r = w * Q.cs.simple i * w⁻¹ := by
    obtain ⟨w₀, i₀, he₀⟩ := hr.1
    have hex : ∃ t : Q.G, IsRootReflection Q.cs r t := ⟨w₀ * Q.cs.simple i₀ * w₀⁻¹, w₀, i₀, he₀, rfl⟩
    obtain ⟨w, i, h1, h2⟩ := Classical.epsilon_spec hex
    exact ⟨w, i, h1, h2⟩
  have hroot := geometricRepresentation_mem_roots Q.cs z hr.1
  have hn : F8.IsNonpos (grp Q z r) :=
    ((F8.root_nonneg_or_nonpos Q.cs _ hroot).1).resolve_left fun h => hz ⟨hroot, h⟩
  rw [hw]
  exact LD4Aux.U04Aux.reflection_shortens Q z w i (he ▸ hr.2) (he ▸ hn)

theorem grp_mul (v w : Q.G) (x : Q.B →₀ ℝ) : grp Q (v * w) x = grp Q v (grp Q w x) := U09b2Aux.group_mul Q v w x

theorem refl_fix {r x : Q.B →₀ ℝ} (hr : IsPosRoot Q r) (hx : bf Q r x = 0) : grp Q (rootRefl Q.cs r) x = x := by
  have h := F44.Vert.rootRefl_apply Q.cs hr.1 x
  change grp Q _ x = x - (2 * bf Q r x) • r at h
  rw [h, hx]
  simp

/-- Only `1` fixes `v_0`. -/
theorem fix_v0 {g : Q.G} (h : grp Q g (v0 Q) = v0 Q) : g = 1 := by
  have hs (i : Q.B) : 0 < bf Q (simpleRoot i) (v0 Q) := v0_pos Q (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i)
  have hp := (F9.Glue.fix_iff_mem_parabolic Q.cs (fun i => (hs i).le) g).1 h
  have he : F9.wallIndices Q.M (v0 Q) = (∅ : Set Q.B) := by
    ext j
    change bf Q (simpleRoot j) (v0 Q) = 0 ↔ False
    exact ⟨fun h => (hs j).ne' h, False.elim⟩
  rw [he] at hp
  unfold F9.parabolic at hp
  rwa [Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hp

/-- Newness between the sheets: if `z` keeps the positive roots orthogonal to the set `X` positive, then `z` is the only element of least length among the `z'` that
agree with `z` on `X`. -/
theorem coset_min (X : Set (Q.B →₀ ℝ)) (z : Q.G) (hz : ∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q z r)) :
    ∀ z' : Q.G, (∀ x ∈ X, grp Q z' x = grp Q z x) → z' = z ∨ Q.cs.length z < Q.cs.length z' := by
  classical
  have uniq (u : Q.G) (hu : ∀ r ∈ RP Q X, IsPosRoot Q r → IsPosRoot Q (grp Q u r)) (huz : ∀ x ∈ X, grp Q u x = grp Q z x) : u = z := by
    have hg (x) (hx : x ∈ X) : grp Q (z⁻¹ * u) x = x := by
      rw [grp_mul, huz x hx]
      exact geometricRepresentation_inv_apply_apply Q.cs z x
    have hinv (x) (hx : x ∈ X) : grp Q (z⁻¹ * u)⁻¹ x = x := by
      conv_lhs => rw [← hg x hx]
      exact geometricRepresentation_inv_apply_apply Q.cs _ x
    have hzg (r) : grp Q z (grp Q (z⁻¹ * u) r) = grp Q u r := by
      rw [← grp_mul]
      simp
    have pres (r) (hr : r ∈ RP Q X) (hp : IsPosRoot Q r) : grp Q (z⁻¹ * u) r ∈ RP Q X ∧ IsPosRoot Q (grp Q (z⁻¹ * u) r) := by
      have hm : grp Q (z⁻¹ * u) r ∈ RP Q X := by
        refine ⟨geometricRepresentation_mem_roots Q.cs _ hr.1, fun x hx => ?_⟩
        rw [← hg x hx, bf_grp]
        exact hr.2 x hx
      refine ⟨hm, (sign_root Q hm.1).resolve_right fun hn => ?_⟩
      have hm' : -grp Q (z⁻¹ * u) r ∈ RP Q X := ⟨hn.1, fun x hx => by
        have := hm.2 x hx
        unfold bf at this ⊢
        rw [map_neg, LinearMap.neg_apply, this, neg_zero]⟩
      have h1 := (hz _ hm' hn).2
      rw [map_neg, hzg] at h1
      have h2 := hu r hr hp
      apply root_ne_zero Q.cs h2.1
      ext i
      exact le_antisymm (by simpa using h1 i) (h2.2 i)
    have hE := (DSYS.unitProof_DSYS.2.2.2.2 Q X 1 (z⁻¹ * u)⁻¹ hinv).1 (v0 Q) (fun a ha => ?_) (fun a ha => ?_)
    ·
      have hone := fix_v0 Q hE
      rw [inv_eq_one] at hone
      exact (inv_mul_eq_one.1 hone).symm
    · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
      exact (v0_pos Q hp).le
    · have hp : IsPosRoot Q a := by simpa only [inv_one, U09b3Aux.one_apply] using ha.1.2
      have h := (pres a ha.1.1 hp).2
      have hb : bf Q a (grp Q (z⁻¹ * u)⁻¹ (v0 Q)) = bf Q (grp Q (z⁻¹ * u) a) (v0 Q) := by
        rw [← LD3AAux.pair_inv, inv_inv]
      rw [hb]
      exact (v0_pos Q h).le
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image {u : Q.G | ∀ x ∈ X, grp Q u x = grp Q z x} (fun u => Q.cs.length u) (Set.toFinite _) ⟨z, fun _ _ => rfl⟩
  have keep {u : Q.G} (hu : ∀ x ∈ X, grp Q u x = grp Q z x) (hmin : ∀ u', (∀ x ∈ X, grp Q u' x = grp Q z x) → Q.cs.length u ≤ Q.cs.length u') :
      u = z := by
    refine uniq u (fun r hr hp => ?_) hu
    by_contra hn
    have h := hmin (u * rootRefl Q.cs r) (fun x hx => by rw [grp_mul, refl_fix Q hp (hr.2 x hx)]; exact hu x hx)
    exact absurd (shorter Q u hp hn) (not_lt.2 h)
  have hzu : u = z := keep hu hmin
  subst hzu
  intro z' hz'
  rcases (hmin z' hz').lt_or_eq with h | h
  · exact Or.inr h
  · exact Or.inl (keep hz' fun u' hu' => h ▸ hmin u' hu')

end Copied

end P1MIN3

namespace P1MIN3

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

section Own

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- Step (1): `[f, z] ⊆ [C, z']` iff `f ⊆ C` and `z'` agrees with `z` on `λ(f)`. -/
theorem pf_sub_iff2 {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f C : Finset ((B →₀ ℝ) × ℕ)) (z z' : W) :
    pf χ f z ⊆ pf χ C z' ↔ f ⊆ C ∧ ∀ a ∈ f, CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
      CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
  constructor
  · intro h
    have key : ∀ a ∈ f, a ∈ C ∧ CoxeterSystem.geometricRepresentation cs z' (lamL χ a) =
        CoxeterSystem.geometricRepresentation cs z (lamL χ a) := by
      intro a ha
      have hv : (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) ∈ pf χ C z' := by
        apply h
        unfold pf
        exact Finset.mem_image.2 ⟨a, ha, rfl⟩
      unfold pf at hv
      obtain ⟨b, hb, he⟩ := Finset.mem_image.1 hv
      simp only [FussVtx.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have hab : b = a := Prod.ext h1 h2
      subst hab
      exact ⟨hb, h3⟩
    exact ⟨fun a ha => (key a ha).1, fun a ha => (key a ha).2⟩
  · rintro ⟨hfC, hz⟩ v hv
    unfold pf at hv ⊢
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image.2 ⟨a, hfC ha, by rw [hz a ha]⟩

open Classical in
theorem lexLt_asymm (ρ : (B →₀ ℝ) × ℕ → ℕ) (C C' : Finset ((B →₀ ℝ) × ℕ)) (h : lexLt ρ C C') : ¬ lexLt ρ C' C := by
  unfold lexLt at h ⊢
  rw [List.lex_lt] at h ⊢
  exact lt_asymm h

open Classical in
theorem cl_sub_labels [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {C : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) : C ⊆ labelsM cs m := by
  have h := hC.1
  unfold gammaP at h
  exact Finset.mem_powerset.1 (Finset.mem_filter.1 h).1

open Classical in
theorem lexLt_total [Fintype B] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
    {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C C' : Finset ((B →₀ ℝ) × ℕ)}
    (hC : C ⊆ labelsM cs m) (hC' : C' ⊆ labelsM cs m) (hne : C ≠ C') : lexLt ρ C C' ∨ lexLt ρ C' C := by
  unfold lexLt
  rw [List.lex_lt, List.lex_lt]
  rcases lt_trichotomy ((C.image ρ).sort (· ≤ ·)) ((C'.image ρ).sort (· ≤ ·)) with h | h | h
  · exact Or.inl h
  · exfalso
    apply hne
    have himg : C.image ρ = C'.image ρ := by
      have := congrArg List.toFinset h
      rwa [Finset.sort_toFinset, Finset.sort_toFinset] at this
    ext x
    constructor
    · intro hx
      have : ρ x ∈ C'.image ρ := himg ▸ Finset.mem_image_of_mem ρ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [← hρ.1 (hC' hy) (hC hx) hyx]
    · intro hx
      have : ρ x ∈ C.image ρ := himg.symm ▸ Finset.mem_image_of_mem ρ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
      rwa [← hρ.1 (hC hy) (hC' hx) hyx]
  · exact Or.inr h

end Own

theorem s51_proved : P1F4R.S51 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  have hCl := hL.1 i hi
  constructor
  · intro hnew
    refine ⟨⟨hCl, hf, fun C' hC' hfC' hne => ?_⟩, fun r hr => ?_⟩
    · rcases lexLt_total hρ (cl_sub_labels hCl) (cl_sub_labels hC') (Ne.symm hne) with h | h
      · exact h
      · exfalso
        obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 C' (zs i) hC'
        rcases lt_trichotomy j i with hji | hji | hji
        · apply hnew j hji
          rw [pf_sub_iff2]
          exact ⟨hCj ▸ hfC', fun a _ => by rw [hzj]⟩
        · rw [hji] at hCj
          exact hne hCj.symm
        · have h2 := (hL.2.2.2 i j hji hj).2 hzj.symm
          rw [hCj] at h2
          exact lexLt_asymm ρ _ _ h2 h
    · by_contra hneg
      have hr' : HXRF.IsPosRoot Q r := hr.1
      have hneg' : ¬ HXRF.IsPosRoot Q (HXRF.grp Q (zs i) r) := hneg
      have hshort : cs.length (zs i * rootRefl cs r) < cs.length (zs i) := shorter Q (zs i) hr' hneg'
      obtain ⟨j, hj, hCj, hzj⟩ := hL.2.1 (Cs i) (zs i * rootRefl cs r) hCl
      rcases lt_trichotomy j i with hji | hji | hji
      · apply hnew j hji
        rw [pf_sub_iff2]
        refine ⟨hCj ▸ hf, fun a ha => ?_⟩
        rw [hzj]
        show HXRF.grp Q (zs i * rootRefl cs r) (lamL χ a) = HXRF.grp Q (zs i) (lamL χ a)
        rw [grp_mul Q, refl_fix Q hr' (hr.2 a ha)]
      · rw [hji] at hzj
        rw [← hzj] at hshort
        exact lt_irrefl _ hshort
      · have h2 := (hL.2.2.2 i j hji hj).1
        rw [hzj] at h2
        omega
  · rintro ⟨hfirst, hpos⟩ j hj hsub
    rw [pf_sub_iff2] at hsub
    obtain ⟨hfCj, hagree⟩ := hsub
    have hjN : j < N := hj.trans hi
    rcases coset_min Q ((fun a => lamL χ a) '' (↑f : Set ((B →₀ ℝ) × ℕ))) (zs i)
        (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩) (zs j)
        (by rintro x ⟨a, ha, rfl⟩; exact hagree a ha) with he | hlt
    · have hlex := (hL.2.2.2 j i hj hi).2 he
      by_cases hCe : Cs j = Cs i
      · exact absurd (hL.2.2.1 j hjN i hi hCe he) (ne_of_lt hj)
      · exact lexLt_asymm ρ _ _ (hfirst.2.2 (Cs j) (hL.1 j hjN) hfCj hCe) hlex
    · have h2 := (hL.2.2.2 j i hj hi).1
      have h3 : cs.length (zs i) < cs.length (zs j) := hlt
      omega

end P1MIN3
