/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.EGamGam
public import Library.MilnorTools.RootFixedOfCommute

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Coloured roots and positions in the word

HAND PROOF. A label is a root with a colour index, and `pos` gives its position in the word. The half rotation `H` moves a label back by one position and exchanges the two colour classes of the nodes. (1) Away from the position `0`, `H` acts on the root by the product of
the other colour class, up to sign (`halfStep_root`). So it conjugates the reflection (`halfStep_reflection`) and keeps the zeros of the pairing `E` (`halfStep_pairing_zero`). (2) `rel_iff_ordered_pairing`: let `x ≠ y` be labels with `pos x ≤ pos y`. They are compatible if and
only if `E(x, y) = 0`. Use induction on the position of `x`: at the position `0` the root is simple and both sides say that a coefficient of `y` is `0`; a later position goes down by `H`. (3) `mem_block_iff_label_position`: the same induction shows that
the reflections in the block `s` of the word are those of the labels at the position `s`. (4) `label_eq_of_position_reflection`: the position and the reflection give the root up to sign, then the sign, then the colour index.

FIDELITY. This is a support file; it states no printed result.
-/

namespace HXP2WFRAux

open F1 F16 F18 HXFUSS

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq
  CoxFactor.instGroup CoxFactor.instFinite

section Positions

variable (Q : CoxFactor) (m : ℕ)

/-- Away from position zero the half rotation acts on the root by the class
reflection, up to the sign of a simple root. -/
theorem halfStep_root {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : x.2 ≠ 0) :
    (H Q m d x).1 = col Q (!d) x.1 ∨ (H Q m d x).1 = -col Q (!d) x.1 := by
  classical
  obtain ⟨a, c⟩ := x
  change c ≠ 0 at hx
  by_cases hs : Fst Q d a
  · obtain ⟨j, hj, rfl⟩ := hs
    right
    rw [H_fst Q m hj (Nat.one_le_iff_ne_zero.mpr hx), col_simple Q (ne_iff.mp hj)]
    simp
  · left
    rw [H_ord Q m hs (Nat.one_le_iff_ne_zero.mpr hx)]

theorem halfStep_reflection {d : Bool} {x : (Q.B →₀ ℝ) × ℕ}
    (hx : Lab Q m d x) (hn : x.2 ≠ 0) :
    rootRefl Q.cs (H Q m d x).1 =
      MulAut.conj (Q.chi.prod (!d)) (rootRefl Q.cs x.1) := by
  have hr := (lab_pos Q m hx).1
  have hc : col Q (!d) x.1 ∈ roots Q.cs :=
    F16.Glue.geometricRepresentation_mem_roots Q.cs (Q.chi.prod (!d)) hr
  rcases halfStep_root Q m (d := d) hn with h | h
  · rw [h]
    exact F48.RootApi.rootRefl_conj Q.cs hr _
  · rw [h, F48.RootApi.rootRefl_neg Q.cs hc]
    exact F48.RootApi.rootRefl_conj Q.cs hr _

theorem halfStep_pairing_zero {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ}
    (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    E Q (!d) (H Q m d x).1 (H Q m d y).1 = 0 ↔ E Q d x.1 y.1 = 0 := by
  rcases halfStep_root Q m (d := d) hx with h | h <;>
    rcases halfStep_root Q m (d := d) hy with k | k <;>
    simp only [h, k, E_neg, neg_E, E_col, neg_eq_zero]

/-- Compatibility for labels in word order, including ties within a block. -/
theorem rel_iff_ordered_pairing {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ}
    (hx : Lab Q m d x) (hy : Lab Q m d y) (hne : x ≠ y)
    (hxy : pos Q d x ≤ pos Q d y) :
    Rel Q d x y ↔ E Q d x.1 y.1 = 0 := by
  generalize hn : pos Q d x = n
  induction n generalizing d x y with
  | zero =>
    have h0 := (pos_zero Q m hx).mp hn
    rcases hx with hp | ⟨_, i, hi, hr⟩ | hp
    · omega
    · have he : x = (simpleRoot i, 0) := Prod.ext hr h0
      subst x
      rw [rel_zero Q m hi hy hne.symm, E_second Q hi]
      simp
    · omega
  | succ n ih =>
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m hx).mpr h; omega
    have h1 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy).mpr h; omega
    have hx' := pos_H Q m hx h0
    have hy' := pos_H Q m hy h1
    rw [H_rel Q m hx hy hne, ← halfStep_pairing_zero Q m (d := d) h0 h1]
    apply ih (H_mem Q m hx) (H_mem Q m hy) (H_ne Q m hx hy hne) <;> omega

theorem eulerPairing_eq_geometric (a b : Q.B →₀ ℝ) :
    E Q true a b = F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi a) b := by
  change F16.CoxeterMatrix.geometricForm Q.M a
    (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod true)
      ((if true = true then (-1 : ℝ) else 1) •
        (F16.CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod false) (xv Q.chi b)))) = _
  simp only [ite_true, neg_one_smul, map_neg]
  rw [← F16.Glue.geometricRepresentation_mul_apply, F48.XApi.geometricForm_cox_xv, neg_neg]

end Positions

section Blocks

variable (Q : CoxFactor)

open Classical in
private noncomputable def framedBlocks : Bool → ℕ → List Q.G
  | d, 0 => (Finset.univ.filter (fun i => Q.chi.colour i = d)).toList.map Q.cs.simple
  | d, s + 1 => (framedBlocks (!d) s).map (MulAut.conj (Q.chi.prod (!d)))

private theorem framedBlocks_true (s : ℕ) :
    framedBlocks Q true s = P2L2.blk Q.chi s := by
  classical
  induction s using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    simp only [framedBlocks, Bool.not_true, P2L2.blk, List.map_map]
    apply List.map_congr_left
    intro i hi
    have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
    have hcomm : Commute (Q.cs.simple i) (Q.chi.prod false) := by
      apply Finset.noncommProd_commute
      intro j hj
      exact Q.chi.comm i j (hc.trans (Finset.mem_filter.mp hj).2.symm)
    change Q.chi.prod false * Q.cs.simple i * (Q.chi.prod false)⁻¹ = Q.cs.simple i
    rw [← hcomm.eq, mul_inv_cancel_right]
  | more s ih _ =>
    simp only [framedBlocks, Bool.not_true, Bool.not_false, P2L2.blk, List.map_map, ih]
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, MulAut.conj_apply, PRINTBR.coxC, mul_inv_rev,
      HXPRINTBR.prod_inv_self, mul_assoc]

private theorem pos_zero_data (m : ℕ) {d : Bool} {x : (Q.B →₀ ℝ) × ℕ}
    (hx : Lab Q m d x) (hp : pos Q d x = 0) :
    ∃ i, Q.chi.colour i = d ∧ x = (simpleRoot i, 0) := by
  have h := (pos_zero Q m hx).mp hp
  rcases hx with hpos | ⟨_, i, hi, hr⟩ | hlast
  · omega
  · exact ⟨i, hi, Prod.ext hr h⟩
  · omega

private theorem conjugate_twice (d : Bool) (t : Q.G) :
    MulAut.conj (Q.chi.prod d) (MulAut.conj (Q.chi.prod d) t) = t := by
  change (MulAut.conj (Q.chi.prod d) * MulAut.conj (Q.chi.prod d)) t = t
  have h : Q.chi.prod d * Q.chi.prod d = 1 :=
    F9.Bic.prod_mul_self' Q.cs (F16.Glue.toF9 Q.chi) d
  rw [← map_mul, h, map_one]
  rfl

variable (m : ℕ)

private theorem framedBlock_labels (d : Bool) (s : ℕ) (hs : s ≤ m * hh Q + 1) (t : Q.G) :
    t ∈ framedBlocks Q d s ↔ ∃ x, Lab Q m d x ∧ pos Q d x = s ∧ rootRefl Q.cs x.1 = t := by
  classical
  induction s generalizing d t with
  | zero =>
    simp only [framedBlocks, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(simpleRoot i, 0), zero_lab Q m hi,
        (pos_zero Q m (zero_lab Q m hi)).mpr rfl, F48.RootApi.rootRefl_simpleRoot Q.cs i⟩
    · rintro ⟨x, hx, hp, ht⟩
      obtain ⟨i, hi, rfl⟩ := pos_zero_data Q m hx hp
      exact ⟨i, hi, (F48.RootApi.rootRefl_simpleRoot Q.cs i).symm.trans ht⟩
  | succ s ih =>
    rw [framedBlocks, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, hy, hp, ht⟩ := (ih (!d) (by omega) u).mp hu
      obtain ⟨hx, hxy⟩ := Hi_spec Q m hy
      let x := Hi Q m d y
      have hn : x.2 ≠ 0 := by
        intro h
        have : (H Q m d x).2 = m + 1 := by simp [H, h]
        rw [show H Q m d x = y from hxy] at this
        have := pos_last Q m hy this
        omega
      have hpos := pos_H Q m hx hn
      rw [hxy, hp] at hpos
      have he := halfStep_reflection Q m hx hn
      rw [hxy, ht] at he
      exact ⟨x, hx, hpos.symm, (conjugate_twice Q (!d) _).symm.trans
        (congrArg (MulAut.conj (Q.chi.prod (!d))) he.symm)⟩
    · rintro ⟨x, hx, hp, rfl⟩
      have hn : x.2 ≠ 0 := fun h => by have := (pos_zero Q m hx).mpr h; omega
      have hpos := pos_H Q m hx hn
      have he := halfStep_reflection Q m hx hn
      refine ⟨_, (ih (!d) (by omega) _).mpr ⟨_, H_mem Q m hx, by omega, rfl⟩, ?_⟩
      rw [he, conjugate_twice]

/-- Each reflection in a word block occurs there at the position assigned
to its coloured label. -/
theorem mem_block_iff_label_position (s : ℕ) (hs : s ≤ m * P2L2.hC Q.chi + 1) (t : Q.G) :
    t ∈ P2L2.blk Q.chi s ↔
      ∃ x, Lab Q m true x ∧ pos Q true x = s ∧ rootRefl Q.cs x.1 = t := by
  rw [← framedBlocks_true]
  exact framedBlock_labels Q m true s hs t

/-- A block position and its reflection determine one coded label. -/
theorem label_eq_of_position_reflection {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ}
    (hx : Lab Q m d x) (hy : Lab Q m d y) (hp : pos Q d x = pos Q d y)
    (ht : rootRefl Q.cs x.1 = rootRefl Q.cs y.1) : x = y := by
  have ha := lab_pos Q m hx
  have hb := lab_pos Q m hy
  have hr : x.1 = y.1 := (F48.RootApi.rootRefl_inj Q.cs ha.1 hb.1 ht).resolve_right
    (fun he => not_both Q hb (he ▸ ha))
  apply Prod.ext hr
  by_cases h0 : x.2 = 0
  · exact h0.trans ((pos_zero Q m hy).mp (hp.symm.trans ((pos_zero Q m hx).mpr h0))).symm
  · have h1 : y.2 ≠ 0 := fun h => h0 ((pos_zero Q m hx).mp (hp.trans ((pos_zero Q m hy).mpr h)))
    simp only [pos, ite_eq_right h0, ite_eq_right h1, hr, Nat.add_left_cancel_iff] at hp
    have hsub := Nat.eq_of_mul_eq_mul_right (hh_pos Q) hp
    omega

end Blocks

section Vertices

variable (Q : CoxFactor) (m : ℕ)

theorem word_order_and_distinct :
    (P2L2.word Q.chi m).Pairwise (fun p q => p.1 ≤ q.1 ∧ p ≠ q) := by
  classical
  have hnd (d : Bool) (s : ℕ) : (framedBlocks Q d s).Nodup := by
    induction s generalizing d with
    | zero => exact (Finset.nodup_toList _).map (F2.CoxGeom.CoxeterSystem.simple_injective Q.cs)
    | succ s ih => exact (ih (!d)).map (MulAut.conj (Q.chi.prod (!d))).injective
  apply List.pairwise_flatMap.mpr
  constructor
  · intro s _
    rw [List.pairwise_map, ← framedBlocks_true]
    exact (hnd true s).imp fun h => ⟨le_rfl, fun he => h (congrArg Prod.snd he)⟩
  · apply List.pairwise_lt_range.imp
    intro i j hij p hp q hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨hij.le, fun h => hij.ne (congrArg Prod.fst h)⟩

theorem mem_word_iff_label (p : ℕ × Q.G) :
    p ∈ P2L2.word Q.chi m ↔
      ∃ x, Lab Q m true x ∧ (pos Q true x, rootRefl Q.cs x.1) = p := by
  classical
  obtain ⟨s, t⟩ := p
  have hw : (s, t) ∈ P2L2.word Q.chi m ↔
      s < m * hh Q + 2 ∧ t ∈ P2L2.blk Q.chi s := by
    change _ ↔ s < m * P2L2.hC Q.chi + 2 ∧ _
    simp [P2L2.word, List.mem_flatMap]
  rw [hw]
  constructor
  · rintro ⟨hs, ht⟩
    obtain ⟨x, hx, hp, hr⟩ := (mem_block_iff_label_position Q m s (by
      change s ≤ m * hh Q + 1; omega) t).mp ht
    exact ⟨x, hx, Prod.ext hp hr⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hs := pos_le Q m hx
    exact ⟨by omega, (mem_block_iff_label_position Q m _ hs _).mpr ⟨_, hx, rfl, rfl⟩⟩

/-- Bijection to the coded labels, keeping both the block and the reflection. -/
theorem word_vertex_codes :
    ∃ c : Fin (P2L2.word Q.chi m).length → (Q.B →₀ ℝ) × ℕ,
      (∀ k, Lab Q m true (c k) ∧
        (pos Q true (c k), rootRefl Q.cs (c k).1) = (P2L2.word Q.chi m).get k) ∧
      Function.Injective c ∧ ∀ x, Lab Q m true x → ∃ k, c k = x := by
  classical
  let w := P2L2.word Q.chi m
  have H (k : Fin w.length) := (mem_word_iff_label Q m (w.get k)).mp (w.get_mem k)
  choose c hc hsite using H
  refine ⟨c, fun k => ⟨hc k, hsite k⟩, ?_, ?_⟩
  · have hn : w.Nodup := (word_order_and_distinct Q m).imp fun h => h.2
    intro i j hij
    exact hn.get_inj_iff.mp (by rw [← hsite i, ← hsite j, hij])
  · intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((mem_word_iff_label Q m _).mpr ⟨x, hx, rfl⟩)
    have he := (hsite k).trans hk
    exact ⟨k, label_eq_of_position_reflection Q m (hc k) hx
      (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

theorem label_positive_iff_interior {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) :
    (icode Q m x).1 ∈ positiveRoots Q.cs ↔
      pos Q true x ≠ 0 ∧ pos Q true x ≠ m * hh Q + 1 := by
  classical
  rw [ne_eq, pos_zero Q m hx]
  rcases hx with hp | ⟨h0, i, hi, ha⟩ | ⟨hl, j, hj, ha⟩
  · have hx : Lab Q m true x := Or.inl hp
    have hb := pos_mid Q m hx hp.2.2
    rw [icode, ite_eq_left hp.2]
    exact iff_of_true hp.1 ⟨by omega, by omega⟩
  · have he : x = (simpleRoot i, 0) := Prod.ext ha h0
    subst x
    simpa [icode] using (show -simpleRoot i ∉ positiveRoots Q.cs from neg_not_pos Q i)
  · have hx : Lab Q m true x := Or.inr (Or.inr ⟨hl, j, hj, ha⟩)
    have he := pos_last Q m hx hl
    rw [icode, ite_eq_right (by omega), he, ha]
    simpa using (show -simpleRoot j ∉ positiveRoots Q.cs from neg_not_pos Q j)

end Vertices

section Faces

/-- The ordered root list is a reduced prefix in absolute order exactly when
every earlier root has zero pairing with each later root. -/
theorem reduced_prefix_iff_ordered_pairings {B W : Type} [Fintype B] [Group W] [Finite W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (rs : List (B →₀ ℝ)) (hr : ∀ a ∈ rs, a ∈ roots cs) :
    (PRINTBR.reflLen cs (rs.map (rootRefl cs)).prod = rs.length ∧
      PRINTBR.absOrd cs (rs.map (rootRefl cs)).prod (PRINTBR.coxC χ)) ↔
      rs.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0) := by
  constructor
  · rintro ⟨hred, hnc⟩
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b hsub
    have ha := hr a (hsub.subset (by simp))
    have hb := hr b (hsub.subset (by simp))
    let ts := rs.map (rootRefl cs)
    have ht : ∀ t ∈ ts, cs.IsReflection t := by
      rintro t ht
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp ht
      exact F48.RootApi.isReflection_rootRefl cs (hr r h)
    have hl : F48.reflLength cs ts.prod = ts.length := by
      change PRINTBR.reflLen cs _ = (rs.map _).length
      rwa [List.length_map]
    have hpair := F48.Subw.subword cs ts [rootRefl cs a, rootRefl cs b] ht hl
      (by simpa only [List.map_cons, List.map_nil] using hsub.map (rootRefl cs))
    simp only [List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil] at hpair
    have hne : rootRefl cs a ≠ rootRefl cs b := by
      intro h
      have bad := hpair.1
      rw [h, F48.RootApi.rootRefl_mul_self cs hb, F48.RlApi.reflLength_one] at bad
      contradiction
    apply (F48.Ec.ec cs χ b a hb ha
      (fun h => hne (congrArg (rootRefl cs) h.symm))
      (fun h => hne (by rw [h, F48.RootApi.rootRefl_neg cs ha]))).mp
    exact F48.RlApi.absLe_trans cs hpair.2 hnc
  · intro h
    exact (F48.Bw39.bw39 cs χ rs hr h).symm

variable (Q : CoxFactor) (m : ℕ)

/-- The word-face predicate, with the vertices expressed in the FUSS codes. -/
theorem word_face_iff_related
    (c : Fin (P2L2.word Q.chi m).length → (Q.B →₀ ℝ) × ℕ)
    (hc : ∀ k, Lab Q m true (c k) ∧
      (pos Q true (c k), rootRefl Q.cs (c k).1) = (P2L2.word Q.chi m).get k)
    (hinj : Function.Injective c) (f : Finset (Fin (P2L2.word Q.chi m).length)) :
    P2L2.IsFace Q.chi m f ↔ ∀ i ∈ f, ∀ j ∈ f, i ≠ j → Rel Q true (c i) (c j) := by
  classical
  let w := P2L2.word Q.chi m
  let ks := (List.finRange w.length).filter (fun k => decide (k ∈ f))
  let rs := ks.map (fun k => (c k).1)
  have hmem (k : Fin w.length) : k ∈ ks ↔ k ∈ f := by simp [ks]
  have hlt : ks.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have hlen : rs.length = f.card := by
    have he : ks.toFinset = f := by ext; simpa using hmem _
    rw [← he, List.toFinset_card_of_nodup (hlt.imp fun h => h.ne)]
    exact List.length_map _
  have hprod : (rs.map (rootRefl Q.cs)).prod = P2L2.prodL Q.chi m f := by
    change ((ks.map _).map _).prod = (ks.map _).prod
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact congrArg Prod.snd (hc k).2
  have hr : ∀ r ∈ rs, r ∈ roots Q.cs := by
    intro r h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
    exact (lab_pos Q m (hc k).1).1
  have hw : P2L2.IsFace Q.chi m f ↔ ks.Pairwise
      (fun i j => F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi (c i).1) (c j).1 = 0) := by
    unfold P2L2.IsFace
    rw [← hprod, ← hlen]
    exact (reduced_prefix_iff_ordered_pairings Q.cs Q.chi rs hr).trans List.pairwise_map
  have hrel {i j : Fin w.length} (hij : i < j) :
      Rel Q true (c i) (c j) ↔
        F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi (c i).1) (c j).1 = 0 := by
    have ho := (List.pairwise_iff_getElem.mp (word_order_and_distinct Q m)
      i.val j.val i.isLt j.isLt hij).1
    have hp : pos Q true (c i) ≤ pos Q true (c j) := by
      change (w.get i).1 ≤ (w.get j).1 at ho
      rwa [← (hc i).2, ← (hc j).2] at ho
    rw [rel_iff_ordered_pairing Q m (hc i).1 (hc j).1 (hinj.ne hij.ne) hp,
      eulerPairing_eq_geometric]
  rw [hw]
  constructor
  · intro h i hi j hj hij
    let : Std.Symm (fun i j : Fin w.length => Rel Q true (c i) (c j)) :=
      ⟨fun _ _ => rel_symm Q⟩
    have hp : ks.Pairwise (fun i j => Rel Q true (c i) (c j)) :=
      (hlt.and h).imp fun ⟨hlt', h⟩ => (hrel hlt').mpr h
    exact hp.forall ((hmem i).mpr hi) ((hmem j).mpr hj) hij
  · intro h
    exact hlt.imp_of_mem fun hi hj hij =>
      (hrel hij).mp (h _ ((hmem _).mp hi) _ ((hmem _).mp hj) hij.ne)

end Faces

end HXP2WFRAux
