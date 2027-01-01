/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.LexAsymmNat
public import Library.MilnorTools.SimpleSelf
public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.GammaPEqGammaMSwap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The half-step between the two colourings and the shelling of the positive part

HAND PROOF. A label is a pair (almost positive root, colour from `1` to `m`), with colour `1` for the negative simple roots. The half-step `H` goes from the labels of the bicolouring `χ` to the labels of the bicolouring with the two classes exchanged: on an ordinary positive root it is the product of one class of simple reflections, and on the simple roots of the classes it is the rule in the definition. `rotP` is the rotation of the labels.
(1) `H_rot`, `halfStep_twice`: `H` commutes with the rotations, and the two half-steps one after the other are `m` rotations. Both are checked by cases (ordinary positive root, simple root of one of the two classes, negative simple root; first colour or not).
(2) As the rotation is a permutation of a finite set, `H` is a bijection of the labels (`halfStep_onto`, `halfStep_injOn`).
(3) `halfStep_compat`: `H` keeps compatibility. Compatibility is defined by a rotation of one label to a negative simple root and a coefficient `0`. By (1) it is sufficient to treat the pair of a negative simple root and a label `b` with the coefficient `0`, and this is again by cases (`negative_transfer`). The converse uses `H` twice. So `H` maps faces to faces and clusters to clusters.
(4) `lamL (H a) = ± c λ(a)` for positive labels, with `c` the product of one class (`positive_halfStep`). So the inclusion of a face `[f, w]` in a facet `[C, v]` is the same as the inclusion of the images with `w c`, `v c` (`transported_subset`).
(5) `firstPositiveLift`: let `f` be a face of positive labels. The first cluster over `H(f)`, in lexicographic order, is the image of a cluster `D`. The first cluster has no label at the two last positions outside `H(f)` (`minimal_cluster_data`), and the images of the negative simple roots are at these positions. So `D` has only positive labels.
(6) `restriction_criterion`: for a cluster `C ⊇ f`, the wall roots at the labels outside `f` are positive roots orthogonal to `f`, and all such roots are non-negative combinations of them. So `C` is the first cluster over `f` and `z` keeps all positive roots orthogonal to `f` positive if and only if `f` contains the set of the labels that are descents of `(C, z)`.
(7) `positive_new_iff`: the facets `[C, w]` of the positive part are listed by the length of `w c`, and for one `w` by the lexicographic order on the images. A face `f` of the facet number `i` is in no earlier facet if and only if the image cluster is the first one over `H(f)` and `w c` keeps the orthogonal positive roots positive. If the first condition fails, the first cluster of (5) gives an earlier facet; if the second one fails, the reflection in the root `r` gives a shorter element and an earlier facet. The converse uses the minimal length in the coset and the order.

FIDELITY. This is a support file. It states no printed result of the paper.  The comments in the file give the numbers of the statements of the text on the `m`-cluster complex that these lemmas serve.
-/

namespace P1T51B

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

/-- The colouring `(K, J)`: the colours exchanged. -/
def swapC {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by simpa using h)

open Classical in
/-- The HALF-STEP `H` of Section 4.1, from the labels of `(J, K)` to those of `(K, J)`. -/
noncomputable def H {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i then a
  else if ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j then (-a.1, m)
  else if ∃ j, χ.colour j = true ∧ a.1 = simpleRoot j then (if a.2 = 1 then (-a.1, 1) else (a.1, a.2 - 1))
  else (CoxeterSystem.geometricRepresentation cs (χ.prod true) a.1, a.2)

open Classical in
/-- The POSITIVE PART `CPF^(m),+(W)` (Section 6.1): the faces `[f, w]` of Section 5.1 (`pf`) whose labels are positive,
`f` a face of the `m`-cluster complex, `w ∈ W`. -/
noncomputable def cpfPos {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) : Finset (Finset (FussVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  (((gammaP χ m).filter fun f => ∀ a ∈ f, a.1 ∈ positiveRoots cs) ×ˢ (Finset.univ : Finset W)).image
    fun p => pf χ p.1 p.2

/-- A LISTING of the facets `[C, w]` of the positive part in the order of Theorem 5.1 (B): for `i < N` the pairs
`(Cs i, ws i)` run through all pairs (an `m`-cluster of positive labels, an element of `W`), each once; listed by the length
of `z = w c_K`, and for equal `w` by LEX of the colouring `(K, J)` (label order `ρ'`) on the clusters `H C`. -/
def IsPosList {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (m : ℕ) (ρ' : (B →₀ ℝ) × ℕ → ℕ) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ))
    (ws : ℕ → W) : Prop :=
  (∀ i < N, IsCl χ m (Cs i) ∧ ∀ a ∈ Cs i, a.1 ∈ positiveRoots cs) ∧
  (∀ C w, IsCl χ m C → (∀ a ∈ C, a.1 ∈ positiveRoots cs) → ∃ i < N, Cs i = C ∧ ws i = w) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → ws i = ws j → i = j) ∧
  ∀ i j, i < j → j < N →
    cs.length (ws i * χ.prod false) ≤ cs.length (ws j * χ.prod false) ∧
    (ws i = ws j → lexLt ρ' ((Cs i).image (H χ m)) ((Cs j).image (H χ m)))

end P1T51B

namespace HXP1T51BAux

open F16 in
/-- The two final positions in a colouring. -/
def Late {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : Prop :=
  (∃ i, χ.colour i = true ∧ a = (-simpleRoot i, 1)) ∨
    ∃ i, χ.colour i = false ∧ a = (simpleRoot i, m)

namespace P1MIN4

open F1 F16 F18 HXRF DIMC FUSS P1OF

theorem lem43b_proved : P1FCP.LEM43B := by
  intro B W _ _ M _ _ cs hirr χ m hm f hf
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  rw [P1F1.gammaP_eq_gammaM_swap] at hf
  have hf' : f ∈ gammaM Q.chi m := hf
  obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 hf'
  obtain ⟨C', hC', hC'card, hsub⟩ := HXFUSS.pure Q m hm _ true _ hface rfl
  have hcod : ∀ x ∈ C', HXFUSS.Cod Q m (HXFUSS.icode Q m x) x := fun x hx => HXFUSS.icode_cod Q m (hC'.1 x hx)
  have hci : ∀ x ∈ C', HXFUSS.code Q m (HXFUSS.icode Q m x) = x := fun x hx => HXFUSS.cod_code Q m (hcod x hx)
  have hinj : Set.InjOn (HXFUSS.icode Q m) ↑C' := by
    intro x hx y hy he
    rw [← hci x hx, ← hci y hy, he]
  have himg : (C'.image (HXFUSS.icode Q m)).image (HXFUSS.code Q m) = C' := by
    rw [Finset.image_image]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [Function.comp_apply, hci y hy]
      exact hy
    · intro hx
      exact Finset.mem_image.2 ⟨x, hx, by rw [Function.comp_apply, hci x hx]⟩
  refine ⟨C'.image (HXFUSS.icode Q m), ⟨?_, ?_⟩, ?_⟩
  · rw [P1F1.gammaP_eq_gammaM_swap]
    show C'.image (HXFUSS.icode Q m) ∈ gammaM Q.chi m
    refine (HXFUSS.mem_gamma Q m hm).2 ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      refine (HXFUSS.mem_labels Q m hm).2 ?_
      rw [hci x hx]
      exact hcod x hx
    · rw [himg]
      exact hC'
  · rw [Finset.card_image_of_injOn hinj]
    exact hC'card
  · intro a ha
    have hca : HXFUSS.Cod Q m a (HXFUSS.code Q m a) := (HXFUSS.mem_labels Q m hm).1 (hlab a ha)
    have hx : HXFUSS.code Q m a ∈ C' := hsub (Finset.mem_image_of_mem _ ha)
    exact Finset.mem_image.2 ⟨_, hx, HXFUSS.cod_icode Q m hca⟩

end P1MIN4

namespace P1MIN5

open F1 F16 F18 HXRF DIMC FUSS P1OF

open Classical in
/-- Consequences of Lemma 4.5 for the positive part. Minimality over a face
    gives the first cluster, excludes the last two positions outside the face,
    and describes its orthogonal positive roots by the remaining wall roots. -/
theorem minimal_cluster_data {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hirr : IsIrreducible M) (χ : Bicolouring cs)
    {m : ℕ} (hm : 1 ≤ m) {ρ : (B →₀ ℝ) × ℕ → ℕ} (hρ : IsLabOrd cs χ m ρ)
    {C f : Finset ((B →₀ ℝ) × ℕ)} (hC : IsCl χ m C) (hfC : f ⊆ C)
    (hMin : P1F3R.MinOver χ m ρ C f) :
    IsFirst χ m ρ C f ∧ (∀ k ∈ C, k ∉ f → ¬ Late χ m k) ∧
    (∀ k ∈ C \ f, wallR cs (lamL χ) C k ∈ PhiP cs χ f) ∧
    ∀ r ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      r = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1F1.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, HXFUSS.Cod Q m a (HXFUSS.code Q m a) := fun a ha => (HXFUSS.mem_labels Q m hm).1 ha
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) ∧
      Set.InjOn (HXFUSS.code Q m) ↑D ∧ (D.image (HXFUSS.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [P1F1.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (HXFUSS.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (HXFUSS.code Q m) ↑D := by
      intro a ha b hb he
      exact HXFUSS.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      HXFUSS.Face Q m true (D.image (HXFUSS.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [P1F1.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (HXFUSS.mem_gamma Q m hm).2 ⟨hl, hF⟩
  have hord : Q.chi.order = χ.order := by
    show orderOf ((P1F1.swapC χ).prod true * (P1F1.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [P1F1.swapC_prod, P1F1.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : HXFUSS.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := P1F1.swapC_prod χ e
      rw [h1, h2, h3, ih, Bool.not_not]
  have halt' : ∀ k : ℕ, (RSIDE.alt Q false k : W) = altProd (χ.prod true) (χ.prod false) k := fun k => halt k false
  have hgrp : ∀ (s : ℕ) (i : B), HXRF.grp Q (RSIDE.uw Q F16.Refl.S (s - 1)) (simpleRoot i) =
      CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) := by
    intro s i
    show CoxeterSystem.geometricRepresentation cs (RSIDE.alt Q false (s - 1)) (simpleRoot i) = _
    rw [halt']
  have hslAux : ∀ (s : ℕ) (i : B) (b : B →₀ ℝ), 1 ≤ s → s ≤ χ.order →
      (RSIDE.InSlice Q F16.Refl.S s i b ↔ (χ.colour i = decide (s % 2 = 1) ∧
        CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b)) := by
    intro s i b h1 h2
    unfold RSIDE.InSlice
    constructor
    · rintro (⟨h0, -⟩ | ⟨-, -, hJ, hb⟩ | ⟨h0, -⟩)
      · omega
      · refine ⟨(P1MIN5.bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((P1MIN5.bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = HXFUSS.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := HXFUSS.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (HXFUSS.Fr true)).2.2.2.2
    have h2' : HXFUSS.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (HXFUSS.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {HXFUSS.slc Q true b} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → P1OF.pos χ m a = HXFUSS.pos Q true (HXFUSS.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => HXFUSS.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos HXFUSS.pos
      rw [ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi), ite_eq_right (by rintro ⟨i, -, hi⟩; exact hn i hi),
        ite_eq_right (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [ite_eq_left e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := HXFUSS.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos HXFUSS.pos
      dsimp only
      rw [ite_eq_right e1, ite_eq_left e2, ite_eq_right (by omega), HXFUSS.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  have hMinT : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f →
      ∀ x ∈ D.image (HXFUSS.code Q m), x ∉ f.image (HXFUSS.code Q m) → HXFUSS.Min Q m true (D.image (HXFUSS.code Q m)) x := by
    intro D hD hfD hMD x hx hxf l hl hlD hlt hF
    obtain ⟨hlabD, -, hinjD, -⟩ := hclD D hD
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have hkf : k ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
    obtain ⟨a, hcl⟩ : ∃ a, HXFUSS.Cod Q m a l := ⟨_, HXFUSS.icode_cod Q m hl⟩
    have hcl' : HXFUSS.code Q m a = l := HXFUSS.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (HXFUSS.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
    have hkL : k ∈ labelsM cs m := hlabD k hk
    have hpa := hposb a (by rw [hcl']; exact hcl)
    have hpk := hposb k (hcodL k hkL)
    have hρ' : ρ a < ρ k := hρ.2 a haL k hkL (by rw [hpa, hpk, hcl']; exact hlt)
    have haD : a ∉ D.erase k := fun h =>
      hlD (by rw [← hcl']; exact Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase h))
    have hmine : IsCl χ m (insert a (D.erase k)) := by
      refine hclI _ ?_ ?_ ?_
      · intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact haL
        · exact hlabD b (Finset.mem_of_mem_erase hb)
      · have heq : (insert a (D.erase k)).image (HXFUSS.code Q m) =
            insert l ((D.image (HXFUSS.code Q m)).erase (HXFUSS.code Q m k)) := by
          rw [Finset.image_insert, hcl']
          congr 1
          ext y
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbk, hb⟩, rfl⟩
            exact ⟨fun h => hbk (hinjD hb hk h), b, hb, rfl⟩
          · rintro ⟨hyk, b, hb, rfl⟩
            exact ⟨b, ⟨fun h => hyk (by rw [h]), hb⟩, rfl⟩
        rw [heq]
        convert hF using 2
      · have hpos : 0 < D.card := Finset.card_pos.2 ⟨k, hk⟩
        have hDc := hD.2
        rw [Finset.card_insert_of_notMem haD, Finset.card_erase_of_mem hk]
        omega
    apply hMD k hk hkf a haL hρ'
    convert hmine
  have hsame : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f → D = C := by
    intro D hD hfD hMD
    obtain ⟨hlD, hFD, hiD, hcD⟩ := hclD D hD
    obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
    have he := HXFUSS.uniq Q m hm (m * HXFUSS.hh Q + 2) true _ _ (f.image (HXFUSS.code Q m)) hFD hcD hFC hcC
      (Finset.image_subset_image hfD) (Finset.image_subset_image hfC) (hMinT D hD hfD hMD) (hMinT C hC hfC hMin)
      (fun y hy _ => by have := HXFUSS.pos_le Q m (hFD.1 y hy); omega)
    have hsub : ∀ (E E' : Finset ((B →₀ ℝ) × ℕ)), (∀ a ∈ E, a ∈ labelsM cs m) → (∀ a ∈ E', a ∈ labelsM cs m) →
        E.image (HXFUSS.code Q m) = E'.image (HXFUSS.code Q m) → E ⊆ E' := by
      intro E E' hE hE' hEE a ha
      have hm' : HXFUSS.code Q m a ∈ E'.image (HXFUSS.code Q m) := by
        rw [← hEE]
        exact Finset.mem_image_of_mem _ ha
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hm'
      have := HXFUSS.cod_inj Q m (hcodL a (hE a ha)) (by rw [← hab]; exact hcodL b (hE' b hb))
      rw [this]
      exact hb
    exact Finset.Subset.antisymm (hsub D C hlD hlC he) (hsub C D hlC hlD he.symm)
  let lk : Finset ((B →₀ ℝ) × ℕ) → List ℕ := fun D => (D.image ρ).sort (· ≤ ·)
  have hleast : ∀ D, IsCl χ m D → f ⊆ D → (∀ D', IsCl χ m D' → f ⊆ D' → lk D ≤ lk D') → D = C := by
    intro D hD hfD hle
    apply hsame D hD hfD
    apply P1F3R.minimal_of_D χ m ρ hρ D f hD
    intro k hkD
    by_contra hkf
    unfold P1OF.Dset at hkD
    obtain ⟨hk, C', hC', hsub, hlex⟩ := Finset.mem_filter.1 hkD
    have hfC' : f ⊆ C' := fun a ha => hsub (by convert (Finset.mem_erase.2 ⟨fun h => hkf (h ▸ ha), hfD ha⟩ : a ∈ D.erase k) using 2)
    have h1 := hle C' hC' hfC'
    have h2 : lk C' < lk D := List.lex_lt.1 (by unfold P1OF.lexLt at hlex; exact hlex)
    exact absurd h1 (not_le.2 h2)
  have hne : ((gammaP χ m).filter (fun D => D.card = Fintype.card B ∧ f ⊆ D)).Nonempty :=
    ⟨C, Finset.mem_filter.2 ⟨hC.1, hC.2, hfC⟩⟩
  obtain ⟨A, hA, hAmin⟩ := Finset.exists_min_image _ lk hne
  obtain ⟨hA1, hA2, hA3⟩ := Finset.mem_filter.1 hA
  have hAC : A = C := hleast A ⟨hA1, hA2⟩ hA3 fun D' hD' hfD' => hAmin D' (Finset.mem_filter.2 ⟨hD'.1, hD'.2, hfD'⟩)
  have hfirst : IsFirst χ m ρ C f := by
    refine ⟨hC, hfC, fun D hD hfD hDC => ?_⟩
    have hle : lk C ≤ lk D := by
      rw [← hAC]
      exact hAmin D (Finset.mem_filter.2 ⟨hD.1, hD.2, hfD⟩)
    rcases lt_or_eq_of_le hle with hlt | heq
    · unfold P1OF.lexLt
      exact List.lex_lt.2 hlt
    · exfalso
      apply hDC
      apply hleast D hD hfD
      intro D' hD' hfD'
      rw [← heq, ← hAC]
      exact hAmin D' (Finset.mem_filter.2 ⟨hD'.1, hD'.2, hfD'⟩)
  obtain ⟨hlC, hFC, hiC, hcC⟩ := hclD C hC
  have hlam : ∀ (r v : B →₀ ℝ), bf Q r (HXRF.lam Q v) = -bf Q r (TWU.lamV χ v) := by
    intro r v
    rw [HXFUSS.bf_expand Q r (HXRF.lam Q v), HXFUSS.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      apply LD1Aux.lam_pair
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [HXFUSS.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hperpL : ∀ a, HXFUSS.Cod Q m a (HXFUSS.code Q m a) → ∀ r : B →₀ ℝ,
      (bf Q r (HXFUSS.vec Q m true (HXFUSS.code Q m a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
    intro a hc r
    have hx1 : (HXFUSS.code Q m a).1 = a.1 ∨ (HXFUSS.code Q m a).1 = -a.1 := by
      rw [HXFUSS.cod_code Q m hc]
      rcases hc with ⟨_, _, _, hx⟩ | ⟨i, _, ha', hx⟩ | ⟨j, _, ha', hx⟩
      · left; rw [hx]
      · right; rw [hx, ha']; simp
      · right; rw [hx, ha']; simp
    rw [HXFUSS.vec_perp Q m r]
    have hL : bf Q r (HXFUSS.L Q true (HXFUSS.code Q m a).1) = 0 ↔ bf Q r (HXFUSS.L Q true a.1) = 0 := by
      rcases hx1 with h | h
      · rw [h]
      · rw [h, HXFUSS.L_neg Q true, HXFUSS.bf_neg Q, neg_eq_zero]
    rw [hL, HXFUSS.perp_L Q true r a.1, hlam r a.1, neg_eq_zero]
    rfl
  have hwall : ∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0 := by
    intro k hk
    obtain ⟨g, hgpos, hgo, _⟩ := HXFUSS.wall Q m hFC (Finset.mem_image_of_mem (HXFUSS.code Q m) hk)
    have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 :=
      ⟨g, hgpos, fun a ha hak => (hperpL a (hcodL a (hlC a ha)) g).1
        (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hk h))⟩
    have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
      Classical.epsilon_spec hex
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    have hz : wallR cs (lamL χ) C k = 0 := by
      refine HXFUSS.perp_full Q m hFC hcC fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
      by_cases hak : a = k
      · rw [hak]; exact h0
      · exact hspec.2 a ha hak
    exact F16.Glue.root_ne_zero cs hspec.1.1 hz
  have hwuniq : ∀ k ∈ C, ∀ v : B →₀ ℝ, v ∈ positiveRoots cs →
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M v (lamL χ a) = 0) → v = wallR cs (lamL χ) C k := by
    intro k hk v hv hvo
    obtain ⟨hwp, hwo, hwk⟩ := hwall k hk
    generalize hw : wallR cs (lamL χ) C k = w at hwp hwo hwk ⊢
    have hu : v - (F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k)) • w
        = 0 := by
      refine HXFUSS.perp_full Q m hFC hcC fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      refine (hperpL a (hcodL a (hlC a ha)) _).2 ?_
      show F16.CoxeterMatrix.geometricForm M _ (lamL χ a) = 0
      rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hak : a = k
      · rw [hak, div_mul_cancel₀ _ hwk, sub_self]
      · rw [hvo a ha hak, hwo a ha hak, mul_zero, sub_zero]
    generalize ht : F16.CoxeterMatrix.geometricForm M v (lamL χ k) / F16.CoxeterMatrix.geometricForm M w (lamL χ k) = t
      at hu
    have hvt : v = t • w := sub_eq_zero.1 hu
    have hn1 := F73.RootApi.form_root_self cs hv.1
    have hn2 := F73.RootApi.form_root_self cs hwp.1
    rw [hvt] at hn1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hn2, mul_one] at hn1
    rcases mul_self_eq_one_iff.1 hn1 with h | h
    · rw [hvt, h, one_smul]
    · exfalso
      rw [hvt, h, neg_one_smul] at hv
      exact HXFUSS.not_both Q hwp hv
  have hdec : ∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
    intro x hx
    obtain ⟨c, g, hcg, hxs⟩ := (HXFUSS.key_lemma Q m hm hFC hcC (Finset.image_subset_image hfC)
      (hMinT C hC hfC hMin)).2 x hx.1 (fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        exact (hperpL a (hcodL a (hlC a (hfC ha))) x).2 (hx.2 a ha))
    have hkf' : ∀ k ∈ C \ f, HXFUSS.code Q m k ∉ f.image (HXFUSS.code Q m) := by
      intro k hk h
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
      exact (Finset.mem_sdiff.1 hk).2 (hiC (hfC hb) (Finset.mem_sdiff.1 hk).1 hbe ▸ hb)
    have hgk : ∀ k ∈ C \ f, g (HXFUSS.code Q m k) = wallR cs (lamL χ) C k := by
      intro k hk
      obtain ⟨hkC, -⟩ := Finset.mem_sdiff.1 hk
      obtain ⟨-, hgp, hgo⟩ := hcg _ (Finset.mem_image_of_mem _ hkC) (hkf' k hk)
      refine hwuniq k hkC _ hgp fun a ha hak => ?_
      exact (hperpL a (hcodL a (hlC a ha)) _).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hkC h))
    have hS : (C.image (HXFUSS.code Q m)).filter (fun y => y ∉ f.image (HXFUSS.code Q m)) = (C \ f).image (HXFUSS.code Q m) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hy⟩
        exact ⟨k, ⟨hk, fun h => hy ⟨k, h, rfl⟩⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hkf⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rintro ⟨b, hb, hbe⟩
        exact hkf (hiC (hfC hb) hk hbe ▸ hb)
    refine ⟨fun k => c (HXFUSS.code Q m k), fun k hk =>
      (hcg _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hk).1) (hkf' k hk)).1, ?_⟩
    rw [hxs, hS, Finset.sum_image (hiC.mono fun z hz => (Finset.mem_sdiff.1 hz).1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hgk k hk]
  refine ⟨hfirst, ?_, ?_, hdec⟩
  · intro k hk hkf hlate
    have hx := Finset.mem_image_of_mem (HXFUSS.code Q m) hk
    have hxf : HXFUSS.code Q m k ∉ f.image (HXFUSS.code Q m) := by
      rintro hx'
      obtain ⟨a, ha, he⟩ := Finset.mem_image.1 hx'
      exact hkf (hiC (hfC ha) hk he ▸ ha)
    apply HXFUSS.min_good Q m hm hFC hx (hMinT C hC hfC hMin _ hx hxf)
    rcases hlate with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · have hc : HXFUSS.Cod Q m (-simpleRoot j, 1) (simpleRoot j, m+1) :=
        Or.inr (Or.inr ⟨j, by change (!χ.colour j) ≠ true; simp [hj], rfl, rfl⟩)
      rw [HXFUSS.cod_code Q m hc]
      exact Or.inl rfl
    · have hc : HXFUSS.Cod Q m (simpleRoot j, m) (simpleRoot j, m) :=
        Or.inl ⟨HXFUSS.simple_pos Q j, hm, le_rfl, rfl⟩
      rw [HXFUSS.cod_code Q m hc]
      exact Or.inr ⟨rfl, j, by change (!χ.colour j) = true; simp [hj], rfl⟩
  · intro k hk
    obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
    exact ⟨(hwall k hkC).1, fun a ha => (hwall k hkC).2.1 a (hfC ha) (fun he => hkf (he ▸ ha))⟩

end P1MIN5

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

end P1MIN3

namespace Half

open F16 FUSS P1OF P1T51B

variable {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

theorem label_iff [Fintype B] [Finite W] (m : ℕ) (x : B →₀ ℝ) (k : ℕ) :
    (x, k) ∈ labelsM cs m ↔ 1 ≤ k ∧ k ≤ m ∧
      (x ∈ positiveRoots cs ∨ (∃ i, x = -simpleRoot i) ∧ k = 1) := by
  classical
  let : Fintype W := Fintype.ofFinite W
  have hapos : x ∈ aPos cs ↔ x ∈ positiveRoots cs ∨ ∃ i, x = -simpleRoot i := by
    simp only [aPos, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists, positiveRoots, roots, Set.mem_ofPred_eq]
    aesop
  simp only [labelsM, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, hapos]
  tauto

private theorem isNonneg_simpleRoot (i : B) : IsNonneg (simpleRoot i) :=
  F8.Inv.isNonneg_simpleRoot i

private theorem not_isNonneg_neg_simpleRoot (i : B) : ¬ IsNonneg (-simpleRoot i) :=
  F8.Inv.not_isNonneg_neg_simpleRoot i

private theorem simpleRoot_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ positiveRoots cs :=
  F8.Inv.simpleRoot_mem_positiveRoots cs i

theorem prod_mem_positiveRoots [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (β : B →₀ ℝ) (hβ : β ∈ positiveRoots cs) (hne : ∀ i, χ.colour i = e → β ≠ simpleRoot i) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) β ∈ positiveRoots cs :=
  F20.TauApi.prod_mem_positiveRoots cs (F20.Glue.ofF16 χ) e β hβ hne

theorem halfStep_mem_labels [Fintype B] [Finite W] (χ : Bicolouring cs) (m : ℕ)
    (hm : 1 ≤ m) (a : (B →₀ ℝ) × ℕ) (ha : a ∈ labelsM cs m) :
    H χ m a ∈ labelsM cs m := by
  classical
  obtain ⟨x, k⟩ := a
  obtain ⟨hk, hkm, hx⟩ := (label_iff m x k).1 ha
  unfold H
  dsimp only
  split_ifs with hw hb hs h1
  · exact ha
  · obtain ⟨j, _, rfl⟩ := hb
    exact (label_iff m _ _).2 ⟨hm, le_rfl, Or.inl (by simpa using simpleRoot_mem_positiveRoots cs j)⟩
  · obtain ⟨j, _, rfl⟩ := hs
    exact (label_iff m _ _).2 ⟨le_rfl, hm, Or.inr ⟨⟨j, rfl⟩, rfl⟩⟩
  · obtain ⟨j, _, rfl⟩ := hs
    exact (label_iff m _ _).2 ⟨by omega, by omega, Or.inl (simpleRoot_mem_positiveRoots cs j)⟩
  · have hp : x ∈ positiveRoots cs := by
      rcases hx with hp | ⟨⟨j, hj⟩, _⟩
      · exact hp
      · cases hc : χ.colour j
        · exact (hw ⟨j, hc, hj⟩).elim
        · exact (hb ⟨j, hc, hj⟩).elim
    exact (label_iff m _ _).2 ⟨hk, hkm, Or.inl
      (prod_mem_positiveRoots cs χ true x hp fun i hi h => hs ⟨i, hi, h⟩)⟩

theorem prod_mul_self [Fintype B] (χ : Bicolouring cs) (e : Bool) : χ.prod e * χ.prod e = 1 :=
  F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) e

theorem prod_apply_of_colour_ne [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (e : Bool)
    (v : B →₀ ℝ) {j : B} (hj : χ.colour j ≠ e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) v j = v j :=
  F20.TauApi.TauInt.prod_apply_of_colour_ne cs (F20.Glue.ofF16 χ) e v hj

theorem prod_simpleRoot_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {e : Bool} {t : B}
    (ht : χ.colour t = e) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (simpleRoot t) = -simpleRoot t :=
  F20.TauApi.TauInt.prod_simpleRoot_self cs (F20.Glue.ofF16 χ) ht

section Positions

variable [Fintype B] (χ : Bicolouring cs)

theorem swap_prod (e : Bool) : (swapC χ).prod e = χ.prod (!e) := by
  classical
  unfold Bicolouring.prod
  have hs : (Finset.univ.filter fun i => (swapC χ).colour i = e) =
      (Finset.univ.filter fun i => χ.colour i = !e) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change ((!χ.colour i) = e) ↔ χ.colour i = !e
    cases χ.colour i <;> cases e <;> decide
  exact Finset.noncommProd_congr hs (fun _ _ => rfl) _

local notation "σ" => CoxeterSystem.geometricRepresentation cs

local notation "T" => fun e : Bool => σ (χ.prod e)

theorem cancel_class (e : Bool) (x : B →₀ ℝ) : T e (T e x) = x := by
  rw [← Glue.geometricRepresentation_mul_apply, prod_mul_self, Glue.geometricRepresentation_one_apply]

omit [Fintype B] in
theorem simple_inj {i j : B} (h : simpleRoot i = simpleRoot j) : i = j := by
  by_contra hij
  have hh := congrArg (fun x : B →₀ ℝ => x i) h
  simp [simpleRoot, Ne.symm hij] at hh

omit [Fintype B] in
theorem simple_test (i : B) (e : Bool) :
    (∃ j, χ.colour j = e ∧ simpleRoot i = simpleRoot j) ↔ χ.colour i = e := by
  constructor
  · rintro ⟨j,hj,h⟩; rwa [simple_inj h]
  · exact fun h => ⟨i,h,rfl⟩

omit [Fintype B] in
theorem neg_test (i : B) (e : Bool) :
    (∃ j, χ.colour j = e ∧ -simpleRoot i = -simpleRoot j) ↔ χ.colour i = e := by
  simpa using simple_test χ i e

omit [Fintype B] in
theorem nonneg_no_neg {x : B →₀ ℝ} (hx : IsNonneg x) (e : Bool) :
    ¬ ∃ j, χ.colour j = e ∧ x = -simpleRoot j := by
  rintro ⟨j, _, rfl⟩
  exact not_isNonneg_neg_simpleRoot j hx

theorem H_neg (m : ℕ) (i : B) (k : ℕ) :
    H χ m (-simpleRoot i,k) =
      (if χ.colour i = false then (-simpleRoot i,k) else (simpleRoot i,m)) := by
  classical
  simp only [H, neg_test]
  cases χ.colour i <;> simp

theorem H_simple (m : ℕ) (i : B) (hi : χ.colour i = true) (k : ℕ) :
    H χ m (simpleRoot i,k) =
      (if k=1 then (-simpleRoot i,1) else (simpleRoot i,k-1)) := by
  classical
  simp [H, nonneg_no_neg χ (isNonneg_simpleRoot i), simple_test, hi]

theorem H_ord (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (ho : ¬ ∃ j, χ.colour j = true ∧ x = simpleRoot j) (k : ℕ) :
    H χ m (x,k) = (T true x,k) := by
  classical
  simp [H, nonneg_no_neg χ hx.2, ho]

end Positions

section Compatibility

variable [Fintype B] (χ : Bicolouring cs)

local notation "σ" => CoxeterSystem.geometricRepresentation cs

local notation "T" => fun e : Bool => σ (χ.prod e)

def Ordinary (e : Bool) (x : B →₀ ℝ) : Prop := ¬ ∃ i, χ.colour i = e ∧ x = simpleRoot i

omit [Fintype B] in
theorem swap_ordinary (e : Bool) (x : B →₀ ℝ) :
    Ordinary (swapC χ) e x ↔ Ordinary χ (!e) x := by
  unfold Ordinary
  have hi (i : B) : (swapC χ).colour i = e ↔ χ.colour i = !e := by
    change ((!χ.colour i) = e) ↔ _
    cases χ.colour i <;> cases e <;> decide
  simp only [hi]

omit [Fintype B] in
@[simp] theorem swap_swap : swapC (swapC χ) = χ := by
  cases χ with
  | mk col h => simp [swapC]

theorem class_ordinary {e : Bool} {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (ho : Ordinary χ e x) : T e x ∈ positiveRoots cs ∧ Ordinary χ e (T e x) := by
  refine ⟨prod_mem_positiveRoots cs χ e _ hx (fun i hi h => ho ⟨i, hi, h⟩), ?_⟩
  rintro ⟨i, hi, h⟩
  have he := congrArg (T e) h
  rw [cancel_class, prod_simpleRoot_self cs χ hi] at he
  exact nonneg_no_neg χ hx.2 e ⟨i,hi,he⟩

theorem H_pos_one (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    H χ m (x,1) = (T true x,1) := by
  classical
  by_cases h : Ordinary χ true x
  · exact H_ord χ m hx h 1
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp h
    rw [H_simple χ m i hi, prod_simpleRoot_self cs χ hi]; simp

theorem RP_ord {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (ho : Ordinary χ true x) :
    RP χ x = T false (T true x) := by
  classical
  simp only [RP, ite_eq_right ho, ite_eq_right (nonneg_no_neg χ hx.2 false),
    Glue.geometricRepresentation_mul_apply]

theorem RP_black (i : B) (h : χ.colour i = true) : RP χ (simpleRoot i) = -simpleRoot i := by
  simp [RP, simple_test, h]

theorem RP_neg (i : B) : RP χ (-simpleRoot i) =
    if χ.colour i = false then simpleRoot i else T false (simpleRoot i) := by
  classical
  have hn : ¬ ∃ j, χ.colour j = true ∧ -simpleRoot i = simpleRoot j := by
    rintro ⟨j,_,he⟩
    exact not_isNonneg_neg_simpleRoot i (he ▸ isNonneg_simpleRoot j)
  simp only [RP, ite_eq_right hn, neg_test, neg_neg, Glue.geometricRepresentation_mul_apply, map_neg]
  cases hc : χ.colour i <;> simp [prod_simpleRoot_self cs χ hc]

theorem RP_neg_positive (i : B) : RP χ (-simpleRoot i) ∈ positiveRoots cs := by
  rw [RP_neg]
  split_ifs with h
  · exact simpleRoot_mem_positiveRoots cs i
  · exact (class_ordinary χ (simpleRoot_mem_positiveRoots cs i)
      (show Ordinary χ false (simpleRoot i) from fun hh => h ((simple_test χ i false).mp hh))).1

theorem rot_neg (m : ℕ) (i : B) : rotP χ m (-simpleRoot i,1) = (RP χ (-simpleRoot i),1) := by
  have hn : -simpleRoot i ∉ positiveRoots cs := fun h => not_isNonneg_neg_simpleRoot i h.2
  simp [rotP, hn]

theorem rot_mem [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : rotP χ m a ∈ labelsM cs m := by
  classical
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · by_cases hk' : k < m
    · simp only [rotP, hx, hk', and_self, ite_true]
      exact (label_iff m _ _).2 ⟨by omega,by omega,Or.inl hx⟩
    simp only [rotP,hk',and_false,ite_false]
    apply (label_iff m _ _).2
    refine ⟨le_rfl,hm,?_⟩
    by_cases ho : Ordinary χ true x
    · rw [RP_ord χ hx ho]
      have hy := (class_ordinary χ hx ho).1
      by_cases h' : Ordinary χ false (T true x)
      · exact Or.inl (class_ordinary χ hy h').1
      · obtain ⟨i,hi,he⟩ := Classical.not_not.mp h'
        exact Or.inr ⟨⟨i,by rw [he, prod_simpleRoot_self cs χ hi]⟩,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
      exact Or.inr ⟨⟨i,RP_black χ i hi⟩,rfl⟩
  · rw [rot_neg]
    exact (label_iff m _ _).2 ⟨le_rfl,hm,Or.inl (RP_neg_positive χ i)⟩

theorem rot_colours (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) (k t : ℕ) (ht : k+t ≤ m) :
    (rotP χ m)^[t] (x,k) = (x,k+t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [rotP, hx, show k+t < m by omega, Nat.add_assoc]

theorem rot_full_pos (m : ℕ) (hm : 1 ≤ m) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    (rotP χ m)^[m] (x,1) = (RP χ x,1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply', rot_colours χ _ hx 1 t (by omega)]
  simp [rotP, Nat.add_comm]

theorem rot_full_neg (m : ℕ) (hm : 1 ≤ m) (i : B) :
    (rotP χ m)^[m] (-simpleRoot i,1) = (RP χ (-simpleRoot i),m) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Function.iterate_succ_apply, rot_neg, rot_colours χ _ (RP_neg_positive χ i) 1 t (by omega)]
  simp [Nat.add_comm]

theorem H_string (m : ℕ) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs)
    (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    H χ m (x,k) = (rotP (swapC χ) m)^[k-1] (H χ m (x,1)) := by
  classical
  by_cases ho : Ordinary χ true x
  · rw [H_ord χ m hx ho, H_ord χ m hx ho, rot_colours _ _ (class_ordinary χ hx ho).1 1 _ (by omega)]
    congr 1; omega
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
    rw [H_simple χ m i hi, H_simple χ m i hi, ite_eq_left rfl]
    split_ifs with h
    · subst k; rfl
    have h' : k-1 = (k-2)+1 := by omega
    rw [h', Function.iterate_succ_apply, rot_neg, RP_neg]
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    rw [ite_eq_left hs, rot_colours _ _ (simpleRoot_mem_positiveRoots cs i) 1 _ (by omega)]
    congr 1; omega

theorem H_exit (m : ℕ) (hm : 1 ≤ m) {x : B →₀ ℝ} (hx : x ∈ positiveRoots cs) :
    H χ m (RP χ x,1) = (rotP (swapC χ) m)^[m] (H χ m (x,1)) := by
  classical
  by_cases ho : Ordinary χ true x
  · have hy := (class_ordinary χ hx ho).1
    rw [H_ord χ m hx ho, rot_full_pos _ m hm hy, RP_ord χ hx ho]
    by_cases hz : Ordinary χ false (T true x)
    · rw [H_pos_one χ m (class_ordinary χ hy hz).1,
        RP_ord (swapC χ) hy ((swap_ordinary χ true _).2 hz)]
      simp [swap_prod]
    · obtain ⟨i, hi, he⟩ := Classical.not_not.mp hz
      have hs : (swapC χ).colour i = true := by simp [swapC,hi]
      rw [he, prod_simpleRoot_self cs χ hi, H_neg, ite_eq_left hi, RP_black _ i hs]
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    rw [RP_black χ i hi, H_neg, H_simple χ m i hi, ite_eq_left rfl,
      rot_full_neg _ m hm, RP_neg, ite_eq_left hs]
    simp [hi]

theorem H_rot_neg (m : ℕ) (i : B) :
    H χ m (rotP χ m (-simpleRoot i,1)) = rotP (swapC χ) m (H χ m (-simpleRoot i,1)) := by
  classical
  rw [rot_neg, H_pos_one χ m (RP_neg_positive χ i), RP_neg, H_neg]
  cases hi : χ.colour i with
  | false =>
    have hs : (swapC χ).colour i = true := by simp [swapC,hi]
    simp [rot_neg, RP_neg, hs, swap_prod]
  | true =>
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    have ho : Ordinary (swapC χ) true (simpleRoot i) := by
      unfold Ordinary; simp [simple_test,hs]
    simp [rotP, RP_ord (swapC χ) (simpleRoot_mem_positiveRoots cs i) ho, swap_prod]

theorem H_rot [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : H χ m (rotP χ m a) = rotP (swapC χ) m (H χ m a) := by
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · by_cases h : k < m
    · rw [show rotP χ m (x,k) = (x,k+1) by simp [rotP,hx,h],
        H_string χ m hx (k+1) (by omega) (by omega), H_string χ m hx k hk hkm,
        ← Function.iterate_succ_apply' (rotP (swapC χ) m) (k-1)]
      congr 2
      omega
    · have he : k = m := by omega
      subst k
      rw [show rotP χ m (x,m) = (RP χ x,1) by simp [rotP],
        H_exit χ m hm hx, H_string χ m hx m hm le_rfl, ← Function.iterate_succ_apply' (rotP (swapC χ) m) (m-1)]
      congr 2
      omega
  · exact H_rot_neg χ m i

theorem H_rot_iter [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) (n : ℕ) :
    H χ m ((rotP χ m)^[n] a) = (rotP (swapC χ) m)^[n] (H χ m a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (rot_mem χ m hm ha), H_rot χ m hm ha]

theorem HH_base (m : ℕ) (x : B →₀ ℝ) (hx : x ∈ positiveRoots cs) :
    H (swapC χ) m (H χ m (x,1)) = (RP χ x,1) := by
  classical
  by_cases ho : Ordinary χ true x
  · rw [H_ord χ m hx ho, H_pos_one (swapC χ) m (class_ordinary χ hx ho).1, RP_ord χ hx ho]
    simp [swap_prod]
  · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    simp [H_simple χ m i hi, H_neg, hs, RP_black χ i hi]

theorem HH_neg (m : ℕ) (i : B) :
    H (swapC χ) m (H χ m (-simpleRoot i,1)) = (RP χ (-simpleRoot i),m) := by
  rw [H_neg, RP_neg]
  cases hi : χ.colour i with
  | false =>
    have hs : (swapC χ).colour i = true := by simp [swapC,hi]
    simp [H_neg, hs]
  | true =>
    have hs : (swapC χ).colour i = false := by simp [swapC,hi]
    have ho : Ordinary (swapC χ) true (simpleRoot i) := by
      unfold Ordinary; simp [simple_test,hs]
    simp [H_ord (swapC χ) m (simpleRoot_mem_positiveRoots cs i) ho, swap_prod]

theorem halfStep_twice [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) :
    H (swapC χ) m (H χ m a) = (rotP χ m)^[m] a := by
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · have h1 := (label_iff m x 1).2 ⟨le_rfl,hm,Or.inl hx⟩
    have hiter := H_rot_iter (swapC χ) m hm (halfStep_mem_labels χ m hm _ h1) (k-1)
    rw [swap_swap, HH_base χ m x hx, ← rot_full_pos χ m hm hx] at hiter
    rw [H_string χ m hx k hk hkm, hiter, ← Function.iterate_add_apply, Nat.add_comm,
      Function.iterate_add_apply, rot_colours χ m hx 1 _ (by omega), show 1+(k-1)=k by omega]
  · rw [HH_neg, rot_full_neg χ m hm]

theorem halfStep_onto [Finite W] (m : ℕ) (hm : 1 ≤ m) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : ∃ b ∈ labelsM cs m, H χ m b = a := by
  classical
  obtain ⟨x,k⟩ := a
  obtain ⟨hk,hkm,hx | ⟨⟨i,rfl⟩,rfl⟩⟩ := (label_iff m x k).1 ha
  · by_cases ho : Ordinary χ true x
    · obtain ⟨hy,hy'⟩ := class_ordinary χ hx ho
      exact ⟨(T true x,k), (label_iff m _ _).2 ⟨hk,hkm,Or.inl hy⟩,
        by rw [H_ord χ m hy hy', cancel_class]⟩
    · obtain ⟨i,hi,rfl⟩ := Classical.not_not.mp ho
      by_cases h : k = m
      · subst k
        exact ⟨(-simpleRoot i,1), (label_iff m _ _).2 ⟨le_rfl,hm,Or.inr ⟨⟨i,rfl⟩,rfl⟩⟩,
          by simp [H_neg,hi]⟩
      · exact ⟨(simpleRoot i,k+1), (label_iff m _ _).2 ⟨by omega,by omega,Or.inl hx⟩,
          by rw [H_simple χ m i hi, ite_eq_right (by omega)]; simp⟩
  · cases hi : χ.colour i with
    | false => exact ⟨_,ha,by simp [H_neg,hi]⟩
    | true => exact ⟨(simpleRoot i,1), (label_iff m _ _).2 ⟨le_rfl,hm,Or.inl (simpleRoot_mem_positiveRoots cs i)⟩,
        by simp [H_simple χ m i hi]⟩

/-- A common forward time undoes an m-fold rotation for every label. -/
theorem undo_full [Finite W] (m : ℕ) (hm : 1 ≤ m) : ∃ t, ∀ a ∈ labelsM cs m,
    (rotP χ m)^[t] ((rotP χ m)^[m] a) = a := by
  classical
  let L := ↥(labelsM cs m)
  let f : L → L := fun a => ⟨H (swapC χ) m (H χ m a.val),
    halfStep_mem_labels (swapC χ) m hm _ (halfStep_mem_labels χ m hm _ a.property)⟩
  have ho : Function.Surjective f := by
    intro a
    obtain ⟨u,hu,he⟩ := halfStep_onto (swapC χ) m hm a.property
    obtain ⟨v,hv,hv'⟩ := halfStep_onto χ m hm hu
    exact ⟨⟨v,hv⟩, Subtype.ext (by change H _ _ (H _ _ v) = a.val; rw [hv', he])⟩
  let p : Equiv.Perm L := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr ho,ho⟩
  have hsem : Function.Semiconj (fun a : L => a.val) p ((rotP χ m)^[m]) :=
    fun a => halfStep_twice χ m hm a.property
  let d := orderOf p
  have hd : 0 < d := orderOf_pos _
  refine ⟨m * (d-1), fun a ha => ?_⟩
  have hh := (hsem.iterate_right d) (⟨a,ha⟩ : L)
  change ((p ^ d) (⟨a,ha⟩ : L)).val = ((rotP χ m)^[m])^[d] a at hh
  rw [show p ^ d = 1 from pow_orderOf_eq_one _, Equiv.Perm.one_apply] at hh
  rw [← Function.iterate_add_apply, show m * (d-1) + m = m*d by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.mul_add]
    simp, Function.iterate_mul]
  exact hh.symm

theorem H_white_coeff (m : ℕ) (i : B) (hi : χ.colour i = false) (a : (B →₀ ℝ) × ℕ) :
    (H χ m a).1 i = 0 ↔ a.1 i = 0 := by
  classical
  unfold H
  split_ifs <;> simp [Finsupp.neg_apply, prod_apply_of_colour_ne cs χ true _ (by simp [hi] : χ.colour i ≠ true)]

theorem negative_transfer [Finite W] (m : ℕ) (hm : 1 ≤ m) (i : B) {b : (B →₀ ℝ) × ℕ}
    (hb : b ∈ labelsM cs m) (hz : b.1 i = 0) :
    CompatP (swapC χ) m (H χ m (-simpleRoot i,1)) (H χ m b) := by
  classical
  cases hi : χ.colour i with
  | false =>
    exact ⟨0,i,by simp [H_neg,hi],(H_white_coeff χ m i hi b).2 hz⟩
  | true =>
    have hs : (swapC χ).colour i = false := by simp [swapC, hi]
    obtain ⟨v,hv,he⟩ := halfStep_onto (swapC χ) m hm hb
    have hv0 := (H_white_coeff (swapC χ) m i hs v).1 (by simpa [he] using hz)
    have hneg : (-simpleRoot i,1) ∈ labelsM cs m := (label_iff _ _ _).2
      ⟨le_rfl,hm, Or.inr ⟨⟨i,rfl⟩,rfl⟩⟩
    have h1 := halfStep_twice (swapC χ) m hm hneg
    rw [swap_swap, H_neg, ite_eq_left hs] at h1
    have h2 := halfStep_twice (swapC χ) m hm hv
    rw [swap_swap, he] at h2
    obtain ⟨t,ht⟩ := undo_full (swapC χ) m hm
    exact ⟨t,i,by rw [h1, ht _ hneg], by rw [h2,ht _ hv]; exact hv0⟩

theorem rot_iter_mem [Finite W] (m : ℕ) (hm : 1 ≤ m) (n : ℕ) {a : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) : (rotP χ m)^[n] a ∈ labelsM cs m := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact rot_mem χ m hm ih

theorem compat_forward [Finite W] (m : ℕ) (hm : 1 ≤ m) {a b : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) (h : CompatP χ m a b) :
    CompatP (swapC χ) m (H χ m a) (H χ m b) := by
  obtain ⟨n,i,hn,hz⟩ := h
  have ht := negative_transfer χ m hm i (rot_iter_mem χ m hm n hb) hz
  rw [← hn, H_rot_iter χ m hm ha, H_rot_iter χ m hm hb] at ht
  obtain ⟨k,j,he,hj⟩ := ht
  exact ⟨k+n,j,by rwa [Function.iterate_add_apply], by rwa [Function.iterate_add_apply]⟩

theorem halfStep_compat [Finite W] (m : ℕ) (hm : 1 ≤ m) {a b : (B →₀ ℝ) × ℕ}
    (ha : a ∈ labelsM cs m) (hb : b ∈ labelsM cs m) :
    CompatP (swapC χ) m (H χ m a) (H χ m b) ↔ CompatP χ m a b := by
  refine ⟨?_, compat_forward χ m hm ha hb⟩
  intro h
  have ht := compat_forward (swapC χ) m hm (halfStep_mem_labels χ m hm _ ha)
    (halfStep_mem_labels χ m hm _ hb) h
  rw [swap_swap, halfStep_twice χ m hm ha, halfStep_twice χ m hm hb] at ht
  obtain ⟨k,j,he,hj⟩ := ht
  exact ⟨k+m,j,by rwa [Function.iterate_add_apply], by rwa [Function.iterate_add_apply]⟩

end Compatibility

end Half

open F1 F16 FUSS P1OF P1T51B

section Positive

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : Bicolouring cs)

local notation "Λ" => (B →₀ ℝ) × ℕ

local notation "σ" => CoxeterSystem.geometricRepresentation cs

omit [DecidableEq B] in
/-- On the finite label set the half-step has a left inverse. -/
theorem halfStep_injOn {m : ℕ} (hm : 1 ≤ m) :
    Set.InjOn (H χ m) (↑(labelsM cs m) : Set Λ) := by
  intro a ha b hb h
  obtain ⟨t, ht⟩ := Half.undo_full χ m hm
  rw [← ht a ha, ← ht b hb, ← Half.halfStep_twice χ m hm ha,
    ← Half.halfStep_twice χ m hm hb, h]

omit [DecidableEq B] in
theorem face_iff {m : ℕ} {f : Finset Λ} :
    f ∈ gammaP χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b := by
  classical
  unfold gammaP
  rw [P1FCP.mem_filter_any, Finset.mem_powerset]

theorem halfStep_image_subset {m : ℕ} (hm : 1 ≤ m) {f g : Finset Λ}
    (hf : f ⊆ labelsM cs m) (hg : g ⊆ labelsM cs m) :
    f.image (H χ m) ⊆ g.image (H χ m) ↔ f ⊆ g := by
  refine ⟨fun h a ha => ?_, Finset.image_subset_image⟩
  obtain ⟨b, hb, eq⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem _ ha))
  exact halfStep_injOn χ hm (hg hb) (hf ha) eq ▸ hb

theorem halfStep_face_iff {m : ℕ} (hm : 1 ≤ m) {f : Finset Λ} (hl : f ⊆ labelsM cs m) :
    f.image (H χ m) ∈ gammaP (swapC χ) m ↔ f ∈ gammaP χ m := by
  rw [face_iff, face_iff]
  constructor
  · rintro ⟨_, h⟩
    refine ⟨hl, fun a ha b hb hne => ?_⟩
    exact (Half.halfStep_compat χ m hm (hl ha) (hl hb)).1
      (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        (fun e => hne (halfStep_injOn χ hm (hl ha) (hl hb) e)))
  · rintro ⟨_, h⟩
    constructor
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Half.halfStep_mem_labels χ m hm a (hl ha)
    · intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact (Half.halfStep_compat χ m hm (hl ha) (hl hb)).2
        (h a ha b hb fun e => hne (congrArg _ e))

theorem halfStep_cluster_iff {m : ℕ} (hm : 1 ≤ m) {C : Finset Λ} (hC : C ⊆ labelsM cs m) :
    IsCl (swapC χ) m (C.image (H χ m)) ↔ IsCl χ m C := by
  unfold IsCl
  rw [halfStep_face_iff χ hm hC, Finset.card_image_of_injOn
    (fun _ ha _ hb eq => halfStep_injOn χ hm (hC ha) (hC hb) eq)]

/-- In the full swapped complex choose the first cluster over the given face. -/
theorem first_cluster (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs χ m ρ) {f : Finset Λ} (hf : f ∈ gammaP χ m) :
    ∃ C, IsFirst χ m ρ C f := by
  classical
  let family := (gammaP χ m).filter (fun D => D.card = Fintype.card B ∧ f ⊆ D)
  let key (D : Finset Λ) := (D.image ρ).sort (· ≤ ·)
  have mem (D : Finset Λ) : D ∈ family ↔ IsCl χ m D ∧ f ⊆ D := by
    simp only [family, Finset.mem_filter, IsCl, and_assoc]
  obtain ⟨A, hA, hfA⟩ := P1MIN4.lem43b_proved B W M cs hirr χ m hm f hf
  obtain ⟨C, hC, least⟩ := Finset.exists_min_image family key ⟨A, (mem A).2 ⟨hA, hfA⟩⟩
  obtain ⟨hc, hfc⟩ := (mem C).1 hC
  refine ⟨C, hc, hfc, fun D hD hfD hne => ?_⟩
  rcases P1MIN3.lexLt_total hρ (P1MIN3.cl_sub_labels hc) (P1MIN3.cl_sub_labels hD) hne.symm with h | h
  · exact h
  · exact (not_lt_of_ge (least D ((mem D).2 ⟨hD, hfD⟩)) (List.lex_lt.1 h)).elim

/-- The lexicographically first cluster over a transported positive face is
    itself the image of a positive cluster. -/
theorem firstPositiveLift (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m) {ρ : Λ → ℕ}
    (hρ : IsLabOrd cs (swapC χ) m ρ) {f : Finset Λ} (hf : f ∈ gammaP χ m)
    (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) :
    ∃ D, IsCl χ m D ∧ (∀ a ∈ D, a.1 ∈ positiveRoots cs) ∧ f ⊆ D ∧
      IsFirst (swapC χ) m ρ (D.image (H χ m)) (f.image (H χ m)) := by
  classical
  have hfL := ((face_iff χ).1 hf).1
  have hf' := (halfStep_face_iff χ hm hfL).2 hf
  obtain ⟨C, hC⟩ := first_cluster (swapC χ) hirr hm hρ hf'
  let D := (labelsM cs m).filter fun a => H χ m a ∈ C
  have hDL : D ⊆ labelsM cs m := Finset.filter_subset _ _
  have he : D.image (H χ m) = C := by
    ext x
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
      exact (Finset.mem_filter.1 ha).2
    · intro hx
      obtain ⟨a, ha, eq⟩ := Half.halfStep_onto χ m hm (P1MIN3.cl_sub_labels hC.1 hx)
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, eq ▸ hx⟩, eq⟩
  have hDc := (halfStep_cluster_iff χ hm hDL).1 (by rw [he]; exact hC.1)
  refine ⟨D, hDc, ?_, fun a ha => Finset.mem_filter.2
      ⟨hfL ha, hC.2.1 (Finset.mem_image_of_mem _ ha)⟩, by rw [he]; exact hC⟩
  have hDset := P1F3R.D_of_first (swapC χ) m ρ C _ hC.2.1 hC
  have hmin := P1F3R.minimal_of_D (swapC χ) m ρ hρ C _ hC.1 hDset
  have hgood := (P1MIN5.minimal_cluster_data hirr (swapC χ) hm hρ hC.1 hC.2.1 hmin).2.1
  intro a ha
  by_contra hn
  obtain ⟨⟨i, hi⟩, hk⟩ := ((Half.label_iff m a.1 a.2).1 (hDL ha)).2.2.resolve_left hn
  obtain rfl : a = (-simpleRoot i, 1) := Prod.ext hi hk
  have hxf : H χ m (-simpleRoot i, 1) ∉ f.image (H χ m) := by
    intro hx
    obtain ⟨b, hb, h⟩ := Finset.mem_image.1 hx
    have e := halfStep_injOn χ hm (hfL hb) (hDL ha) h
    exact hn (e ▸ hp b hb)
  apply hgood _ (Finset.mem_filter.1 ha).2 hxf
  cases hc : χ.colour i with
  | false => exact Or.inl ⟨i, by simp [swapC, hc], by simp [Half.H_neg, hc]⟩
  | true => exact Or.inr ⟨i, by simp [swapC, hc], by simp [Half.H_neg, hc]⟩

omit [Finite W] [DecidableEq B] in
private theorem lamSum (x : B →₀ ℝ) :
    TWU.lamV χ x = ∑ i, (x i * TWU.epsCol χ i) • TWM.fundW M i := by
  unfold TWU.lamV
  exact Finsupp.sum_fintype _ _ (by simp)

omit [Finite W] [DecidableEq B] in
private theorem swapLam (x : B →₀ ℝ) : TWU.lamV (swapC χ) x = -TWU.lamV χ x := by
  rw [lamSum, lamSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hi : χ.colour i <;> simp [TWU.epsCol, swapC, hi]

omit [Finite W] [DecidableEq B] in
private theorem negLam (x : B →₀ ℝ) : TWU.lamV χ (-x) = -TWU.lamV χ x := by
  rw [lamSum, lamSum, ← Finset.sum_neg_distrib]
  simp

omit [DecidableEq B] in
/-- Every product indexed by zero coordinates fixes the label vector. -/
private theorem fixedProduct (x : B →₀ ℝ) (s : Finset B)
    (hc : (s : Set B).Pairwise (Function.onFun Commute cs.simple))
    (hz : ∀ i ∈ s, x i = 0) :
    CoxeterSystem.geometricRepresentation cs (s.noncommProd cs.simple hc) (TWU.lamV χ x) =
      TWU.lamV χ x := by
  apply Finset.noncommProd_induction s cs.simple hc
    (fun g => CoxeterSystem.geometricRepresentation cs g (TWU.lamV χ x) = TWU.lamV χ x)
  · intro g k hg hk
    rw [Glue.geometricRepresentation_mul_apply, hk, hg]
  · exact Glue.geometricRepresentation_one_apply _ _
  · intro i hi
    rw [LD1Aux.simple_action, LD1Aux.lam_pair, hz i hi]
    simp

omit [DecidableEq B] in
/-- The vector identity of Lemma 4.1(c) on positive labels. -/
theorem positive_halfStep {m : ℕ} {a : Λ} (ha : a.1 ∈ positiveRoots cs) :
    lamL (swapC χ) (H χ m a) = σ (χ.prod false) (lamL χ a) ∨
      lamL (swapC χ) (H χ m a) = -σ (χ.prod false) (lamL χ a) := by
  classical
  have hfix (j : B) (hj : χ.colour j = true) (he : a.1 = simpleRoot j) :
      σ (χ.prod false) (TWU.lamV χ a.1) = TWU.lamV χ a.1 := by
    unfold Bicolouring.prod
    apply fixedProduct
    intro i hi
    have hji : j ≠ i := fun e => by
      have := (P1FCP.mem_filter_any.mp hi).2
      simp [← e, hj] at this
    simp [he, simpleRoot, hji]
  unfold lamL H
  rw [ite_eq_right (Half.nonneg_no_neg χ ha.2 false), ite_eq_right (Half.nonneg_no_neg χ ha.2 true)]
  split
  · rename_i hs
    obtain ⟨j, hj, h⟩ := hs
    rw [hfix j hj h]
    split
    · left
      dsimp only
      rw [swapLam, negLam, neg_neg]
    · right
      exact swapLam χ _
  · left
    dsimp only
    have he := LD1Aux.lam_colour cs χ false a.1
    simp only [Bool.not_false] at he
    rw [swapLam, he, neg_neg]

omit [DecidableEq B] in
theorem transported_agreement {m : ℕ} {a : Λ} (ha : a.1 ∈ positiveRoots cs) (v w : W) :
    σ (v * χ.prod false) (lamL (swapC χ) (H χ m a)) =
      σ (w * χ.prod false) (lamL (swapC χ) (H χ m a)) ↔
      σ v (lamL χ a) = σ w (lamL χ a) := by
  have cancel (u : W) (x : B →₀ ℝ) : σ (u * χ.prod false) (σ (χ.prod false) x) = σ u x := by
    rw [← Glue.geometricRepresentation_mul_apply, mul_assoc, Half.prod_mul_self, mul_one]
  rcases positive_halfStep χ (m := m) ha with h | h
  · rw [h, cancel, cancel]
  · rw [h, map_neg, map_neg, neg_inj, cancel, cancel]

theorem transported_subset {m : ℕ} (hm : 1 ≤ m) {f C : Finset Λ}
    (hf : f ⊆ labelsM cs m) (hC : C ⊆ labelsM cs m)
    (hp : ∀ a ∈ f, a.1 ∈ positiveRoots cs) (w v : W) :
    pf χ f w ⊆ pf χ C v ↔
      pf (swapC χ) (f.image (H χ m)) (w * χ.prod false) ⊆
        pf (swapC χ) (C.image (H χ m)) (v * χ.prod false) := by
  rw [P1MIN3.pf_sub_iff2, P1MIN3.pf_sub_iff2, halfStep_image_subset χ hm hf hC]
  constructor
  · rintro ⟨hs, he⟩
    refine ⟨hs, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact (transported_agreement χ (m := m) (hp a ha) v w).2 (he a ha)
  · rintro ⟨hs, he⟩
    exact ⟨hs, fun a ha => (transported_agreement χ (hp a ha) v w).1
      (he _ (Finset.mem_image_of_mem _ ha))⟩

/-- The walls at the omitted labels generate the orthogonal positive roots.
    Their signs in the given sheet give the restriction-face criterion. -/
theorem restriction_criterion (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs χ m ρ) {C f : Finset Λ} (hC : IsCl χ m C)
    (hf : f ⊆ C) (z : W) :
    (IsFirst χ m ρ C f ∧ ∀ r ∈ PhiP cs χ f, σ z r ∈ positiveRoots cs) ↔
      Tset cs χ m ρ C z ⊆ f := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hirr
  have minimal (hD : Dset χ m ρ C ⊆ f) :=
    P1MIN5.minimal_cluster_data hirr χ hm hρ hC hf (P1F3R.minimal_of_D χ m ρ hρ C f hC hD)
  constructor
  · rintro ⟨hfirst, hpos⟩ k hk
    have hD := P1F3R.D_of_first χ m ρ C f hf hfirst
    rcases (P1FCP.mem_Tset cs χ m ρ C z k).1 hk with h | ⟨hkC, hneg⟩
    · exact hD h
    · by_contra hkf
      have hr := (minimal hD).2.2.1 k (Finset.mem_sdiff.2 ⟨hkC, hkf⟩)
      exact HXFUSS.not_both Q (hpos _ hr) hneg
  · intro hT
    have hD : Dset χ m ρ C ⊆ f := fun k hk =>
      hT ((P1FCP.mem_Tset cs χ m ρ C z k).2 (Or.inl hk))
    obtain ⟨hfirst, _, hwall, hcone⟩ := minimal hD
    have keep (k : Λ) (hk : k ∈ C \ f) : σ z (wallR cs (lamL χ) C k) ∈ positiveRoots cs := by
      refine (HXFUSS.sign_root Q (Glue.geometricRepresentation_mem_roots cs z (hwall k hk).1.1)).resolve_right ?_
      intro hn
      exact (Finset.mem_sdiff.1 hk).2 (hT ((P1FCP.mem_Tset cs χ m ρ C z k).2
        (Or.inr ⟨(Finset.mem_sdiff.1 hk).1, hn⟩)))
    refine ⟨hfirst, fun r hr => ?_⟩
    obtain ⟨c, hc, he⟩ := hcone r hr
    refine ⟨Glue.geometricRepresentation_mem_roots cs z hr.1.1, fun j => ?_⟩
    rw [he, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun k hk => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (hc k hk) ((keep k hk).2 j)

/-- Statement (5.1) on the positive listing, in the swapped frame. -/
theorem positive_new_iff (hirr : IsIrreducible M) {m : ℕ} (hm : 1 ≤ m)
    {ρ : Λ → ℕ} (hρ : IsLabOrd cs (swapC χ) m ρ) {N : ℕ}
    {Cs : ℕ → Finset Λ} {ws : ℕ → W} (hL : IsPosList cs χ m ρ N Cs ws)
    {i : ℕ} (hi : i < N) {f : Finset Λ} (hf : f ⊆ Cs i) :
    (∀ j < i, ¬ pf χ f (ws i) ⊆ pf χ (Cs j) (ws j)) ↔
      IsFirst (swapC χ) m ρ ((Cs i).image (H χ m)) (f.image (H χ m)) ∧
        ∀ r ∈ PhiP cs (swapC χ) (f.image (H χ m)), σ (ws i * χ.prod false) r ∈ positiveRoots cs := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (swapC χ) hirr
  let G (j : ℕ) := (Cs j).image (H χ m)
  let F := f.image (H χ m)
  let z (j : ℕ) := ws j * χ.prod false
  have sheet_order (j k : ℕ) (hjk : j < k) (hk : k < N) (hw : ws j = ws k) :
      lexLt ρ (G j) (G k) := by
    dsimp only [G]
    convert (hL.2.2.2 j k hjk hk).2 hw using 2
  have cl (j : ℕ) (hj : j < N) : IsCl (swapC χ) m (G j) :=
    (halfStep_cluster_iff χ hm (P1MIN3.cl_sub_labels (hL.1 j hj).1)).2 (hL.1 j hj).1
  have hF : F ⊆ G i := Finset.image_subset_image hf
  have posf : ∀ a ∈ f, a.1 ∈ positiveRoots cs := fun a ha => (hL.1 i hi).2 a (hf ha)
  have sub (j : ℕ) (hj : j < N) : pf χ f (ws i) ⊆ pf χ (Cs j) (ws j) ↔
      pf (swapC χ) F (z i) ⊆ pf (swapC χ) (G j) (z j) :=
    transported_subset χ hm (hf.trans (P1MIN3.cl_sub_labels (hL.1 i hi).1))
      (P1MIN3.cl_sub_labels (hL.1 j hj).1) posf _ _
  change _ ↔ IsFirst (swapC χ) m ρ (G i) F ∧ ∀ r ∈ PhiP cs (swapC χ) F, σ (z i) r ∈ positiveRoots cs
  constructor
  · intro hnew
    constructor
    · obtain ⟨A, hA, hpA, hfA, hfirst⟩ := firstPositiveLift χ hirr hm hρ
        (P1FCP.gammaP_sub χ m (hL.1 i hi).1.1 hf) posf
      by_cases eq : A.image (H χ m) = G i
      · exact eq ▸ hfirst
      · exfalso
        have earlier := hfirst.2.2 (G i) (cl i hi) hF (Ne.symm eq)
        obtain ⟨j, hj, hCj, hwj⟩ := hL.2.1 A (ws i) hA hpA
        rcases lt_trichotomy j i with hji | eqji | hij
        · apply hnew j hji
          rw [hCj, hwj]
          exact (P1FCP.pf_sub_iff χ f A (ws i)).2 hfA
        · subst j
          exact eq (congrArg (fun D : Finset Λ => D.image (H χ m)) hCj.symm)
        · have hGA : G j = A.image (H χ m) := congrArg (fun D : Finset Λ => D.image (H χ m)) hCj
          exact P1MIN3.lexLt_asymm _ _ _ earlier (hGA ▸ sheet_order i j hij hj hwj.symm)
    · intro r hr
      by_contra hn
      let u := z i * rootRefl cs r
      obtain ⟨j, hj, hCj, hwj⟩ := hL.2.1 (Cs i) (u * (χ.prod false)⁻¹) (hL.1 i hi).1 (hL.1 i hi).2
      have hzj : z j = u := by simp [z, hwj, mul_assoc]
      have hshort : cs.length (z j) < cs.length (z i) := by
        rw [hzj]
        exact HXFUSS.shorter Q (z i) hr.1 hn
      have hji : j < i := by
        rcases lt_trichotomy j i with h | h | h
        · exact h
        · rw [h] at hshort
          exact (lt_irrefl _ hshort).elim
        · exact (not_le_of_gt hshort ((hL.2.2.2 i j h hj).1)).elim
      apply hnew j hji
      apply (sub j hj).2
      rw [P1MIN3.pf_sub_iff2]
      refine ⟨?_, fun a ha => ?_⟩
      · change F ⊆ (Cs j).image (H χ m)
        rw [hCj]
        exact hF
      · rw [hzj]
        change HXRF.grp Q (z i * rootRefl cs r) (lamL (swapC χ) a) =
          HXRF.grp Q (z i) (lamL (swapC χ) a)
        rw [HXFUSS.grp_mul Q, HXFUSS.refl_fix Q hr.1 (hr.2 a ha)]
  · rintro ⟨hfirst, hpos⟩ j hji hsub
    have hj := hji.trans hi
    obtain ⟨hfG, he⟩ := (P1MIN3.pf_sub_iff2 (swapC χ) F (G j) (z i) (z j)).1 ((sub j hj).1 hsub)
    rcases HXFUSS.coset_min Q ((fun a => lamL (swapC χ) a) '' (↑F : Set Λ)) (z i)
        (fun r hr hp => hpos r ⟨hp, fun a ha => hr.2 _ ⟨a, ha, rfl⟩⟩) (z j)
        (by rintro x ⟨a, ha, rfl⟩; exact he a ha) with h | h
    · have hw : ws j = ws i := mul_right_cancel h
      have hlex := sheet_order j i hji hi hw
      by_cases eq : G j = G i
      · rw [eq] at hlex
        exact P1MIN3.lexLt_asymm _ _ _ hlex hlex
      · exact P1MIN3.lexLt_asymm _ _ _ (hfirst.2.2 (G j) (cl j hj) hfG eq) hlex
    · exact not_le_of_gt h ((hL.2.2.2 j i hji hi).1)

omit [DecidableEq B] in
theorem mem_cpfPos_iff {m : ℕ} {S : Finset (FussVtx B)} :
    S ∈ cpfPos cs χ m ↔ ∃ f w, f ∈ gammaP χ m ∧ (∀ a ∈ f, a.1 ∈ positiveRoots cs) ∧ pf χ f w = S := by
  classical
  let : Fintype W := Fintype.ofFinite W
  unfold cpfPos
  rw [P1FCP.mem_image_any]
  constructor
  · rintro ⟨⟨f, w⟩, h, eq⟩
    obtain ⟨hf, hp⟩ := P1FCP.mem_filter_any.1 (Finset.mem_product.1 h).1
    exact ⟨f, w, hf, hp, eq⟩
  · rintro ⟨f, w, hf, hp, eq⟩
    exact ⟨(f, w), Finset.mem_product.2 ⟨P1FCP.mem_filter_any.2 ⟨hf, hp⟩, Finset.mem_univ w⟩, eq⟩

end Positive

end HXP1T51BAux
