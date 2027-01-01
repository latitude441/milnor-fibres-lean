/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OrdWord

@[expose] public section

/-! Root systems with a small diagram (Lemma 7.17), used for Lemma 7.16 and Proposition 7.13. -/
namespace MilnorFibres.Diagrams
open FOLDU SETCMP
open scoped RealInnerProductSpace

section Dia
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the facts on the simple roots that the comparison of the trees uses -/
structure Dia (a : ι → E) : Prop where
  ind : LinearIndependent ℝ a
  two : ∀ i, ⟪a i, a i⟫ = 2
  gram : ∀ i j, i ≠ j → ⟪a i, a j⟫ = 0 ∨ ⟪a i, a j⟫ ≤ -1
  conn : ∀ s : Set ι, (∀ i ∈ s, ∀ j ∉ s, ⟪a i, a j⟫ = 0) → s = ∅ ∨ s = Set.univ

variable {a : ι → E}

omit [Fintype ι] [DecidableEq ι] in
theorem cauchy_strict {x y : E} (h : ∀ c : ℝ, x ≠ c • y) (hy : y ≠ 0) : ⟪x, y⟫ ^ 2 < ⟪x, x⟫ * ⟪y, y⟫ := by
  have hy2 : 0 < ⟪y, y⟫ := real_inner_self_pos.2 hy
  have hz : ⟪y, y⟫ • x - ⟪x, y⟫ • y ≠ 0 := by
    intro h0
    refine h (⟪x, y⟫ / ⟪y, y⟫) ?_
    have h1 : ⟪y, y⟫ • x = ⟪x, y⟫ • y := sub_eq_zero.1 h0
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hy2.ne', one_smul]
  have h2 := real_inner_self_pos.2 hz
  have h3 : ⟪⟪y, y⟫ • x - ⟪x, y⟫ • y, ⟪y, y⟫ • x - ⟪x, y⟫ • y⟫ = ⟪y, y⟫ * (⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x y]; ring
  rw [h3] at h2
  linarith [(pos_iff_pos_of_mul_pos h2).1 hy2]

theorem Dia.le (D : Dia a) {i j : ι} (h : i ≠ j) : ⟪a i, a j⟫ ≤ 0 := by
  rcases D.gram i j h with h | h <;> linarith

variable (a) in
/-- a list of vertices, the root `i` last, each other vertex is joined to a later one (parents are listed after their children) -/
inductive RT (i : ι) : List ι → Prop
  | base : RT i [i]
  | step {l : List ι} {v w : ι} : RT i l → v ∉ l → w ∈ l → ⟪a v, a w⟫ ≤ -1 → RT i (v :: l)

variable (a) in
/-- the comparison vector: the coefficients `c, c+1, …` along the list -/
noncomputable def Y : ℝ → List ι → E
  | _, [] => 0
  | c, v :: l => c • a v + Y (c + 1) l

omit [Fintype ι] [DecidableEq ι] in
theorem RT.root_mem {i : ι} {l : List ι} (h : RT a i l) : i ∈ l := by
  induction h with
  | base => simp
  | step _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
omit [Fintype ι] [DecidableEq ι] in
theorem RT.nodup {i : ι} {l : List ι} (h : RT a i l) : l.Nodup := by
  induction h with
  | base => simp
  | step _ hv _ _ ih => exact List.nodup_cons.2 ⟨hv, ih⟩
omit [Fintype ι] [DecidableEq ι] in
theorem RT.length_pos {i : ι} {l : List ι} (h : RT a i l) : 1 ≤ l.length := List.length_pos_of_mem h.root_mem

theorem Y_le (D : Dia a) {v : ι} : ∀ (l : List ι) (c : ℝ), 0 ≤ c → v ∉ l → ⟪a v, Y a c l⟫ ≤ 0 := by
  intro l
  induction l with
  | nil => intro c _ _; simp [Y]
  | cons u l ih =>
    intro c hc hv
    rw [List.mem_cons, not_or] at hv
    rw [Y, inner_add_right, real_inner_smul_right]
    have := ih (c + 1) (by linarith) hv.2
    nlinarith [D.le hv.1]

theorem Y_le_one (D : Dia a) {v w : ι} (hw : ⟪a v, a w⟫ ≤ -1) : ∀ (l : List ι) (c : ℝ), 0 ≤ c → v ∉ l → w ∈ l → ⟪a v, Y a c l⟫ ≤ -c := by
  intro l
  induction l with
  | nil => intro c _ _ h; simp at h
  | cons u l ih =>
    intro c hc hv hwl
    rw [List.mem_cons, not_or] at hv
    rw [Y, inner_add_right, real_inner_smul_right]
    have h1 := Y_le D l (c + 1) (by linarith) hv.2
    rcases List.mem_cons.1 hwl with h | h
    · subst h; nlinarith
    · have := ih (c + 1) (by linarith) hv.2 h
      nlinarith [D.le hv.1]

/-- comparison with a path of unit weights -/
theorem norm_Y (D : Dia a) {i : ι} {l : List ι} (h : RT a i l) : ∀ c : ℝ, 0 ≤ c →
    ⟪Y a c l, Y a c l⟫ ≤ 2 * (c + l.length - 1) ^ 2 - (l.length - 1) * (2 * c + l.length - 2) := by
  induction h with
  | base =>
    intro c _
    simp only [Y, add_zero, real_inner_smul_left, real_inner_smul_right, D.two, List.length_singleton, Nat.cast_one]
    exact le_of_eq (by ring)
  | @step l v w hl hv hw hvw ih =>
    intro c hc
    have h1 := ih (c + 1) (by linarith)
    have h2 := Y_le_one D hvw l (c + 1) (by linarith) hv hw
    rw [Y]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, D.two, real_inner_comm (a v)]
    rw [List.length_cons]
    push_cast
    have h3 : c * ⟪a v, Y a (c + 1) l⟫ ≤ c * -(c + 1) := mul_le_mul_of_nonneg_left h2 hc
    nlinarith

theorem Y_root (D : Dia a) {j v : ι} {l : List ι} (h : RT a j l) : ∀ c : ℝ, 0 ≤ c → v ∉ l → ⟪a v, Y a c l⟫ ≤ (c + l.length - 1) * ⟪a v, a j⟫ := by
  induction h with
  | base => intro c _ _; simp [Y, real_inner_smul_right]
  | @step l u w hl hu hw huw ih =>
    intro c hc hv
    rw [List.mem_cons, not_or] at hv
    have h1 := ih (c + 1) (by linarith) hv.2
    rw [Y, inner_add_right, real_inner_smul_right, List.length_cons]
    push_cast
    nlinarith [D.le hv.1]

theorem Y_Y (D : Dia a) {i j : ι} {l l' : List ι} (h : RT a i l) (h' : RT a j l') (hd : List.Disjoint l l') : ∀ c c' : ℝ, 0 ≤ c → 0 ≤ c' →
    ⟪Y a c l, Y a c' l'⟫ ≤ (c + l.length - 1) * (c' + l'.length - 1) * ⟪a i, a j⟫ := by
  have hp := h'.length_pos
  have hp' : (1 : ℝ) ≤ l'.length := by exact_mod_cast hp
  induction h with
  | base =>
    intro c c' hc hc'
    have h1 := Y_root D (v := i) h' c' hc' (fun h => hd (List.mem_singleton_self i) h)
    simp only [Y, add_zero, real_inner_smul_left, List.length_singleton, Nat.cast_one]
    calc c * ⟪a i, Y a c' l'⟫ ≤ c * ((c' + l'.length - 1) * ⟪a i, a j⟫) := mul_le_mul_of_nonneg_left h1 hc
      _ = _ := by ring
  | @step l v w hl hv hw hvw ih =>
    intro c c' hc hc'
    have hd' := List.disjoint_cons_left.1 hd
    have h1 := ih hd'.2 (c + 1) c' (by linarith) hc'
    have h2 := Y_le D l' c' hc' hd'.1
    rw [Y, inner_add_left, real_inner_smul_left, List.length_cons]
    push_cast
    nlinarith

omit [Fintype ι] [DecidableEq ι] in
theorem Y_mem : ∀ (l : List ι) (c : ℝ), Y a c l ∈ Submodule.span ℝ (a '' {x | x ∈ l}) := by
  intro l
  induction l with
  | nil => intro c; exact Submodule.zero_mem _
  | cons v l ih =>
    intro c
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, by simp, rfl⟩)) ?_
    exact Submodule.span_mono (Set.image_mono fun x hx => List.mem_cons_of_mem _ hx) (ih (c + 1))

/-- cutting an edge: the two rooted trees -/
theorem cut (D : Dia a) {i j : ι} (hij : i ≠ j) : ∃ l l' : List ι, RT a i l ∧ RT a j l' ∧ List.Disjoint l l' ∧ ∀ x, x ∈ l ∨ x ∈ l' := by
  have key : ∀ n (l l' : List ι), RT a i l → RT a j l' → List.Disjoint l l' → l.length + l'.length + n = Fintype.card ι →
      ∃ l l' : List ι, RT a i l ∧ RT a j l' ∧ List.Disjoint l l' ∧ ∀ x, x ∈ l ∨ x ∈ l' := by
    intro n
    induction n with
    | zero =>
      intro l l' h h' hd hc
      refine ⟨l, l', h, h', hd, fun x => ?_⟩
      have hnd : (l ++ l').Nodup := List.nodup_append'.2 ⟨h.nodup, h'.nodup, hd⟩
      have : (l ++ l').toFinset = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, List.toFinset_card_of_nodup hnd, List.length_append]; omega
      have hx := Finset.mem_univ x
      rw [← this, List.mem_toFinset, List.mem_append] at hx
      exact hx
    | succ n ih =>
      intro l l' h h' hd hc
      by_contra hcon
      have hs : ¬ ({x | x ∈ l ∨ x ∈ l'} = (∅ : Set ι) ∨ {x | x ∈ l ∨ x ∈ l'} = (Set.univ : Set ι)) := by
        rintro (h1 | h1)
        · exact (h1 ▸ (Or.inl h.root_mem : i ∈ {x | x ∈ l ∨ x ∈ l'}) : i ∈ (∅ : Set ι))
        · exact hcon ⟨l, l', h, h', hd, fun x => (h1 ▸ Set.mem_univ x : x ∈ {x | x ∈ l ∨ x ∈ l'})⟩
      have h1 := mt (D.conn {x | x ∈ l ∨ x ∈ l'}) hs
      push Not at h1
      obtain ⟨w, hw, v, hv, hwv⟩ := h1
      have hv' : v ∉ l ∧ v ∉ l' := not_or.1 hv
      have hne : v ≠ w := fun h => hv (h ▸ hw)
      have h2 : ⟪a v, a w⟫ ≤ -1 := by
        rcases D.gram v w hne with h3 | h3
        · rw [real_inner_comm] at h3; exact absurd h3 hwv
        · exact h3
      rcases hw with hw | hw
      · exact hcon (ih (v :: l) l' (h.step hv'.1 hw h2) h' (List.disjoint_cons_left.2 ⟨hv'.2, hd⟩) (by rw [List.length_cons]; omega))
      · exact hcon (ih l (v :: l') h (h'.step hv'.2 hw h2) (List.disjoint_cons_right.2 ⟨hv'.1, hd⟩) (by rw [List.length_cons]; omega))
  have hc : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
  exact key (Fintype.card ι - 2) [i] [j] .base .base (by simpa using hij.symm) (by simp; omega)

/-- the estimate for the weight of a separating edge -/
theorem weight (D : Dia a) {i j : ι} {l l' : List ι} (h : RT a i l) (h' : RT a j l') (hd : List.Disjoint l l') (hij : i ≠ j) :
    (l.length * l'.length : ℝ) * ⟪a i, a j⟫ ^ 2 < (l.length + 1) * (l'.length + 1) := by
  have hp : (1 : ℝ) ≤ l.length := by exact_mod_cast h.length_pos
  have hp' : (1 : ℝ) ≤ l'.length := by exact_mod_cast h'.length_pos
  have h1 := norm_Y D h 1 zero_le_one
  have h2 := norm_Y D h' 1 zero_le_one
  have h3 := Y_Y D h h' hd 1 1 zero_le_one zero_le_one
  have h1' : ⟪Y a 1 l, Y a 1 l⟫ ≤ l.length * (l.length + 1) := by nlinarith
  have h2' : ⟪Y a 1 l', Y a 1 l'⟫ ≤ l'.length * (l'.length + 1) := by nlinarith
  have h3' : ⟪Y a 1 l, Y a 1 l'⟫ ≤ l.length * l'.length * ⟪a i, a j⟫ := by nlinarith
  have hij0 := D.le hij
  have hdj : Disjoint {x | x ∈ l} {x | x ∈ l'} := Set.disjoint_left.2 fun x hx hx' => hd hx hx'
  have hds := D.ind.disjoint_span_image hdj
  by_cases h0 : Y a 1 l' = 0
  · rw [h0, inner_zero_right] at h3'
    have h4 : ⟪a i, a j⟫ = 0 := by
      have : 0 < (l.length * l'.length : ℝ) := by positivity
      nlinarith
    rw [h4]; linarith [show (0:ℝ) < (l.length + 1) * (l'.length + 1) by positivity, show (l.length * l'.length : ℝ) * 0 ^ 2 = 0 by ring]
  by_cases h0' : Y a 1 l = 0
  · rw [h0', inner_zero_left] at h3'
    have h4 : ⟪a i, a j⟫ = 0 := by
      have : 0 < (l.length * l'.length : ℝ) := by positivity
      nlinarith
    rw [h4]; linarith [show (0:ℝ) < (l.length + 1) * (l'.length + 1) by positivity, show (l.length * l'.length : ℝ) * 0 ^ 2 = 0 by ring]
  have h5 := cauchy_strict (x := Y a 1 l) (y := Y a 1 l') (fun c hc => h0' (Submodule.disjoint_def.1 hds _ (Y_mem l 1) (hc ▸ Submodule.smul_mem _ _ (Y_mem l' 1)))) h0
  have h6 : (l.length * l'.length * ⟪a i, a j⟫) ^ 2 ≤ ⟪Y a 1 l, Y a 1 l'⟫ ^ 2 := by
    have : (l.length * l'.length : ℝ) * ⟪a i, a j⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hij0
    nlinarith
  have h7 : ⟪Y a 1 l, Y a 1 l⟫ * ⟪Y a 1 l', Y a 1 l'⟫ ≤ (l.length * (l.length + 1)) * (l'.length * (l'.length + 1)) :=
    mul_le_mul h1' h2' real_inner_self_nonneg (by positivity)
  have h8 : (l.length * l'.length : ℝ) * ((l.length * l'.length : ℝ) * ⟪a i, a j⟫ ^ 2) < (l.length * l'.length : ℝ) * ((l.length + 1) * (l'.length + 1)) := by nlinarith
  exact lt_of_mul_lt_mul_left h8 (by positivity)

/-- the sum along the path from `t` to the root -/
theorem chain (D : Dia a) {i : ι} {l : List ι} (h : RT a i l) : ∀ t ∈ l, ∃ z ∈ Submodule.span ℝ (a '' {x | x ∈ l}), ⟪z, z⟫ ≤ 2 ∧
    ∀ v ∉ l, ⟪a v, z⟫ ≤ ⟪a v, a t⟫ + if t = i then 0 else ⟪a v, a i⟫ := by
  induction h with
  | base =>
    intro t ht
    rw [List.mem_singleton] at ht; subst ht
    exact ⟨a t, Submodule.subset_span ⟨t, by simp, rfl⟩, (D.two t).le, fun v _ => by simp⟩
  | @step l u w hl hu hw huw ih =>
    have hmono : Submodule.span ℝ (a '' {x | x ∈ l}) ≤ Submodule.span ℝ (a '' {x | x ∈ u :: l}) := Submodule.span_mono (Set.image_mono fun x hx => List.mem_cons_of_mem _ hx)
    intro t ht
    rcases List.mem_cons.1 ht with ht | ht
    · subst ht
      obtain ⟨z, hz, hz2, hz3⟩ := ih w hw
      have hti : t ≠ i := fun h => hu (h ▸ hl.root_mem)
      have hle : ∀ v ∉ l, ⟪a v, z⟫ ≤ ⟪a v, a w⟫ ∧ ⟪a v, z⟫ ≤ ⟪a v, a i⟫ := by
        intro v hv
        have h1 := hz3 v hv
        have h2 : ⟪a v, a w⟫ ≤ 0 := D.le fun h => hv (h ▸ hw)
        have h3 : ⟪a v, a i⟫ ≤ 0 := D.le fun h => hv (h ▸ hl.root_mem)
        split_ifs at h1 with h4
        · subst h4; constructor <;> linarith
        · constructor <;> linarith
      refine ⟨a t + z, Submodule.add_mem _ (Submodule.subset_span ⟨t, by simp, rfl⟩) (hmono hz), ?_, fun v hv => ?_⟩
      · have h1 := (hle t hu).1
        rw [inner_add_left, inner_add_right, inner_add_right, D.two, real_inner_comm (a t) z]; linarith
      · rw [List.mem_cons, not_or] at hv
        rw [if_neg hti, inner_add_right]
        linarith [(hle v hv.2).2]
    · obtain ⟨z, hz, hz2, hz3⟩ := ih t ht
      exact ⟨z, hmono hz, hz2, fun v hv => hz3 v fun h => hv (List.mem_cons_of_mem _ h)⟩

theorem chain_le (D : Dia a) {i : ι} {l : List ι} (h : RT a i l) {t : ι} (ht : t ∈ l) : ∃ z ∈ Submodule.span ℝ (a '' {x | x ∈ l}), ⟪z, z⟫ ≤ 2 ∧
    ∀ v ∉ l, ⟪a v, z⟫ ≤ ⟪a v, a t⟫ ∧ ⟪a v, z⟫ ≤ ⟪a v, a i⟫ := by
  obtain ⟨z, hz, hz2, hz3⟩ := chain D h t ht
  refine ⟨z, hz, hz2, fun v hv => ?_⟩
  have h1 := hz3 v hv
  have h2 : ⟪a v, a t⟫ ≤ 0 := D.le fun h => hv (h ▸ ht)
  have h3 : ⟪a v, a i⟫ ≤ 0 := D.le fun h' => hv (h' ▸ h.root_mem)
  split_ifs at h1 with h4
  · subst h4; constructor <;> linarith
  · constructor <;> linarith

/-- the pivots: a further edge of weight at least `√2` gives a pivot at most `1` there, and this value propagates to the root -/
theorem pivot (D : Dia a) {i : ι} {l : List ι} (h : RT a i l) {x y : ι} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) (hh : ⟪a x, a y⟫ ≤ -√2) :
    ∃ z ∈ Submodule.span ℝ (a '' {x | x ∈ l}), ⟪z, z⟫ ≤ 1 ∧ ∀ v ∉ l, ⟪a v, z⟫ ≤ ⟪a v, a i⟫ := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  induction h with
  | base => rw [List.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy
  | @step l u w hl hu hw huw ih =>
    have hmono : Submodule.span ℝ (a '' {x | x ∈ l}) ≤ Submodule.span ℝ (a '' {x | x ∈ u :: l}) := Submodule.span_mono (Set.image_mono fun x hx => List.mem_cons_of_mem _ hx)
    have key : ∀ t ∈ l, ⟪a u, a t⟫ ≤ -√2 → ∃ z ∈ Submodule.span ℝ (a '' {x | x ∈ u :: l}), ⟪z, z⟫ ≤ 1 ∧ ∀ v ∉ u :: l, ⟪a v, z⟫ ≤ ⟪a v, a i⟫ := by
      intro t ht hut
      obtain ⟨z, hz, hz2, hz3⟩ := chain_le D hl ht
      refine ⟨z + (√2 / 2) • a u, Submodule.add_mem _ (hmono hz) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, by simp, rfl⟩)), ?_, fun v hv => ?_⟩
      · have h1 := (hz3 u hu).1
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, D.two, real_inner_comm (a u) z]
        have h2 : √2 / 2 * ⟪a u, z⟫ ≤ √2 / 2 * -√2 := mul_le_mul_of_nonneg_left (h1.trans hut) (by positivity)
        nlinarith
      · rw [List.mem_cons, not_or] at hv
        rw [inner_add_right, real_inner_smul_right]
        have h3 : √2 / 2 * ⟪a v, a u⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (D.le hv.1)
        linarith [(hz3 v hv.2).2]
    rcases List.mem_cons.1 hx with hx' | hx' <;> rcases List.mem_cons.1 hy with hy' | hy'
    · exact absurd (hx'.trans hy'.symm) hxy
    · subst hx'; exact key y hy' hh
    · subst hy'; exact key x hx' (by rwa [real_inner_comm] at hh)
    · obtain ⟨z, hz, hz2, hz3⟩ := ih hx' hy'
      exact ⟨z, hmono hz, hz2, fun v hv => hz3 v fun h => hv (List.mem_cons_of_mem _ h)⟩

theorem heavy_aux (D : Dia a) {i j : ι} (hij : i ≠ j) (hh : ⟪a i, a j⟫ ≤ -√2) {l : List ι} (h : RT a i l) (hj : j ∉ l) (hall : ∀ x, x ∈ l ∨ x = j) :
    (∀ t, t ≠ i → t ≠ j → ⟪a j, a t⟫ = 0) ∧ ∀ x y, x ≠ y → x ≠ j → y ≠ j → ¬ ⟪a x, a y⟫ ≤ -√2 := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  rw [real_inner_comm] at hh
  constructor
  · intro t ht htj
    by_contra h0
    have h1 : ⟪a j, a t⟫ ≤ -1 := (D.gram j t (Ne.symm htj)).resolve_left h0
    obtain ⟨z, hz, hz2, hz3⟩ := chain D h t ((hall t).resolve_right htj)
    have h2 := hz3 j hj
    rw [if_neg ht] at h2
    have h3 := real_inner_mul_inner_self_le (a j) z
    rw [D.two] at h3
    have h4 : ⟪a j, z⟫ ≤ -(1 + √2) := by linarith
    have h5 : (1 + √2) * (1 + √2) ≤ ⟪a j, z⟫ * ⟪a j, z⟫ := by nlinarith
    have h6 : 1 < √2 := by nlinarith
    nlinarith
  · intro x y hxy hxj hyj hxy2
    obtain ⟨z, hz, hz2, hz3⟩ := pivot D h ((hall x).resolve_right hxj) ((hall y).resolve_right hyj) hxy hxy2
    have h2 := (hz3 j hj).trans hh
    have hz0 : z ≠ 0 := by rintro rfl; rw [inner_zero_right] at h2; linarith
    have h3 := cauchy_strict (x := a j) (y := z) (fun c hc => by
      have h4 : a j ∈ Submodule.span ℝ (a '' {x | x ∈ l}) := hc ▸ Submodule.smul_mem _ _ hz
      exact D.ind.notMem_span_image (s := {x | x ∈ l}) (x := j) hj h4) hz0
    rw [D.two] at h3
    nlinarith

/-- an edge of weight at least `√2` in rank at least 6 -/
theorem heavy (D : Dia a) (hn : 6 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) (hh : ⟪a i, a j⟫ ≤ -√2) :
    ⟪a i, a j⟫ ^ 2 < 12 / 5 ∧ ∃ u w, ((u = j ∧ w = i) ∨ (u = i ∧ w = j)) ∧ (∀ t, t ≠ w → t ≠ u → ⟪a u, a t⟫ = 0) ∧
      ∀ x y, x ≠ y → x ≠ u → y ≠ u → ¬ ⟪a x, a y⟫ ≤ -√2 := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  obtain ⟨l, l', h, h', hd, hall⟩ := cut D hij
  have hw := weight D h h' hd hij
  have hlen : l.length + l'.length = Fintype.card ι := by
    have hnd : (l ++ l').Nodup := List.nodup_append'.2 ⟨h.nodup, h'.nodup, hd⟩
    have : (l ++ l').toFinset = Finset.univ := Finset.eq_univ_of_forall fun x => by rw [List.mem_toFinset, List.mem_append]; exact hall x
    rw [← List.length_append, ← List.toFinset_card_of_nodup hnd, this, Finset.card_univ]
  have h2 : 2 ≤ ⟪a i, a j⟫ ^ 2 := by nlinarith
  have hp : (1 : ℝ) ≤ l.length := by exact_mod_cast h.length_pos
  have hp' : (1 : ℝ) ≤ l'.length := by exact_mod_cast h'.length_pos
  have hprod : (l.length * l'.length : ℝ) < l.length + l'.length + 1 := by nlinarith [mul_pos (by linarith : (0:ℝ) < l.length) (by linarith : (0:ℝ) < l'.length)]
  have hprod' : l.length * l'.length < l.length + l'.length + 1 := by exact_mod_cast hprod
  have h1 : l.length = 1 ∨ l'.length = 1 := by
    by_contra hc
    rw [not_or] at hc
    obtain ⟨p, hp⟩ : ∃ p, l.length = p + 2 := ⟨l.length - 2, by have := h.length_pos; omega⟩
    obtain ⟨q, hq⟩ : ∃ q, l'.length = q + 2 := ⟨l'.length - 2, by have := h'.length_pos; omega⟩
    rw [hp, hq] at hprod' hlen
    nlinarith
  have hn' : (6 : ℝ) ≤ l.length + l'.length := by exact_mod_cast hlen ▸ hn
  rcases h1 with h1 | h1
  · have hl : l = [i] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h1
      have := h.root_mem; rw [hx, List.mem_singleton] at this; rw [hx, this]
    refine ⟨by rw [h1] at hw hn'; push_cast at hw hn'; nlinarith, i, j, Or.inr ⟨rfl, rfl⟩, ?_⟩
    exact heavy_aux D hij.symm (by rwa [real_inner_comm]) h' (fun hi => hd h.root_mem hi) fun x => (hall x).symm.imp id fun hx => by rw [hl, List.mem_singleton] at hx; exact hx
  · have hl : l' = [j] := by
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h1
      have := h'.root_mem; rw [hx, List.mem_singleton] at this; rw [hx, this]
    refine ⟨by rw [h1] at hw hn'; push_cast at hw hn'; nlinarith, j, i, Or.inl ⟨rfl, rfl⟩, ?_⟩
    exact heavy_aux D hij hh h (fun hj => hd hj h'.root_mem) fun x => (hall x).imp id fun hx => by rw [hl, List.mem_singleton] at hx; exact hx
end Dia

section Orbit
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Φ : Set E} {a : ι → E}

omit [FiniteDimensional ℝ E] in
theorem dia (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ)) : Dia a :=
  ⟨hs.indep, fun i => h.norm _ (hs.mem i), fun _ _ hij => simple_gram h hs hij, connected_of_irred h hs hI⟩

/-- the weights and the orders of the products `s_i s_j` -/
theorem weight_order (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤) {i j : ι} (hij : i ≠ j) :
    (orderOf (refl (a i) * refl (a j)) ≤ 3 → ⟪a i, a j⟫ = 0 ∨ ⟪a i, a j⟫ = -1) ∧ (4 ≤ orderOf (refl (a i) * refl (a j)) → ⟪a i, a j⟫ ≤ -√2) ∧
    (5 ≤ orderOf (refl (a i) * refl (a j)) → 12 / 5 < ⟪a i, a j⟫ ^ 2) ∧ (orderOf (refl (a i) * refl (a j)) = 4 → ⟪a i, a j⟫ = -√2) := by
  obtain ⟨h1, h2⟩ := PLZ1M.bond h hs hsp.ge hij
  rw [h2]
  set k := orderOf (refl (a i) * refl (a j))
  have mono : ∀ p : ℕ, 2 ≤ p → p ≤ k → Real.cos (Real.pi / p) ≤ Real.cos (Real.pi / k) := by
    intro p hp hpk
    have h3 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h4 : (p : ℝ) ≤ k := by exact_mod_cast hpk
    have hk : (0 : ℝ) < k := by linarith
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) h4)
    exact div_le_self Real.pi_pos.le (by linarith)
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hk => ?_⟩
  · have : k = 2 ∨ k = 3 := by omega
    rcases this with h3 | h3 <;> rw [h3]
    · left; push_cast; rw [Real.cos_pi_div_two]; ring
    · right; push_cast; rw [Real.cos_pi_div_three]; ring
  · have := mono 4 (by norm_num) hk
    push_cast at this; rw [Real.cos_pi_div_four] at this; linarith
  · have h3 := mono 5 (by norm_num) hk
    push_cast at h3; rw [Real.cos_pi_div_five] at h3
    have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
    have h6 : 2 < √5 := by
      have := Real.sqrt_nonneg 5
      nlinarith
    nlinarith
  · rw [hk]; push_cast; rw [Real.cos_pi_div_four]; ring

/-- the lattice of `β_u = α_u`, `β_i = √2 α_i` -/
noncomputable def bb (a : ι → E) (u i : ι) : E := if i = u then a u else √2 • a i

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem lattice_stable (h2 : ∀ i, ⟪a i, a i⟫ = 2) {u w : ι} (huw : u ≠ w) (hw : ⟪a u, a w⟫ = -√2) (h0 : ∀ t, t ≠ w → t ≠ u → ⟪a u, a t⟫ = 0)
    (h1 : ∀ x y, x ≠ y → x ≠ u → y ≠ u → ⟪a x, a y⟫ = 0 ∨ ⟪a x, a y⟫ = -1) (x : ι) :
    ∀ v ∈ AddSubgroup.closure (Set.range (bb a u)), refl (a x) v ∈ AddSubgroup.closure (Set.range (bb a u)) := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  intro v hv
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨y, rfl⟩ := hv
    have key : ∃ k : ℤ, ⟪a x, bb a u y⟫ • a x = k • bb a u x := by
      unfold bb
      by_cases hx : x = u
      · subst hx
        by_cases hy : y = x
        · subst hy; exact ⟨2, by rw [if_pos rfl, h2, two_smul ℝ, two_zsmul]⟩
        · by_cases hy' : y = w
          · subst hy'
            refine ⟨-2, ?_⟩
            rw [if_neg hy, if_pos rfl, real_inner_smul_right, hw, mul_neg, hs2, ← Int.cast_smul_eq_zsmul ℝ]; norm_num
          · exact ⟨0, by rw [if_neg hy, real_inner_smul_right, h0 y hy' hy]; simp⟩
      · by_cases hy : y = u
        · subst hy
          by_cases hx' : x = w
          · subst hx'
            refine ⟨-1, ?_⟩
            rw [if_pos rfl, if_neg hx, real_inner_comm, hw]; simp
          · exact ⟨0, by rw [if_pos rfl, real_inner_comm, h0 x hx' hx]; simp⟩
        · rw [if_neg hx, if_neg hy, real_inner_smul_right]
          by_cases hxy : x = y
          · subst hxy
            refine ⟨2, ?_⟩
            rw [h2, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]; congr 1; push_cast; ring
          · rcases h1 x y hxy hx hy with h3 | h3
            · exact ⟨0, by rw [h3]; simp⟩
            · refine ⟨-1, ?_⟩
              rw [h3]; simp
    obtain ⟨k, hk⟩ := key
    rw [refl_apply2 (h2 x), hk]
    exact sub_mem (AddSubgroup.subset_closure (Set.mem_range_self y)) (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self x)) k)
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ h3 h4 => rw [map_add]; exact add_mem h3 h4
  | neg v _ h3 => rw [map_neg]; exact neg_mem h3

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem lattice_even (h2 : ∀ i, ⟪a i, a i⟫ = 2) {u w : ι} (hw : ⟪a u, a w⟫ = -√2) (h0 : ∀ t, t ≠ w → t ≠ u → ⟪a u, a t⟫ = 0) :
    ∀ v ∈ AddSubgroup.closure (Set.range (bb a u)), ∃ k : ℤ, ⟪a u, v⟫ = 2 * k := by
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  intro v hv
  induction hv using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨y, rfl⟩ := hv
    unfold bb
    by_cases hy : y = u
    · exact ⟨1, by rw [if_pos hy, h2]; norm_num⟩
    · by_cases hy' : y = w
      · subst hy'; exact ⟨-1, by rw [if_neg hy, real_inner_smul_right, hw, mul_neg, hs2]; norm_num⟩
      · exact ⟨0, by rw [if_neg hy, real_inner_smul_right, h0 y hy' hy]; simp⟩
  | zero => exact ⟨0, by simp⟩
  | add v v' _ _ h3 h4 =>
    obtain ⟨k, hk⟩ := h3; obtain ⟨k', hk'⟩ := h4
    exact ⟨k + k', by rw [inner_add_right, hk, hk']; push_cast; ring⟩
  | neg v _ h3 => obtain ⟨k, hk⟩ := h3; exact ⟨-k, by rw [inner_neg_right, hk]; push_cast; ring⟩

omit [FiniteDimensional ℝ E] in
theorem even_pair {v v' : E} (hv : ⟪v, v⟫ = 2) (hv' : ⟪v', v'⟫ = 2) {k : ℤ} (hk : ⟪v, v'⟫ = 2 * k) : ⟪v, v'⟫ = 0 ∨ v = v' ∨ v = -v' := by
  have h1 : ⟪v - v', v - v'⟫ = 4 - 4 * k := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm v v', hv, hv', hk]; ring
  have h2 : ⟪v + v', v + v'⟫ = 4 + 4 * k := by
    simp only [inner_add_left, inner_add_right, real_inner_comm v v', hv, hv', hk]; ring
  have h3 : (k : ℝ) ≤ 1 := by have := real_inner_self_nonneg (x := v - v'); linarith
  have h4 : (-1 : ℝ) ≤ k := by have := real_inner_self_nonneg (x := v + v'); linarith
  have h3' : k ≤ 1 := by exact_mod_cast h3
  have h4' : -1 ≤ k := by exact_mod_cast h4
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  · right; right
    have : v + v' = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), h2]; norm_num
    exact eq_neg_of_add_eq_zero_left this
  · left; rw [hk]; norm_num
  · right; left
    have : v - v' = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), h1]; norm_num
    exact sub_eq_zero.1 this

/-- **Lemma 7.17**

HAND PROOF. For `i ≠ j` put `β_ij = -⟪α_i, α_j⟫ = 2 cos(π/m_ij)` (`weight_order`); it is `0` or at least `1`, and the diagram is connected. Cut an edge `ij` of weight `β ≥ √2`, if there is one, and root
the two parts at `i`, `j` (`cut`). (1) A pivot is the least squared length of a combination with root coefficient `1`; it is at most `2`, and a value at most `1` propagates to the parent. A further edge of
weight at least `√2` in one part gives such a value (`pivot`), against `p_i p_j > β² ≥ 2`. (2) Compare either part, of size `k`, with a path of unit weights: parents come before children, and the coefficients
`(k+1-r)/k` give a root pivot at most `1 + 1/k` (`norm_Y`). So `β² < 1 + (n+1)/(k₁k₂)` (`weight`). (3) `β² ≥ 2` gives `k₁k₂ < n + 1 ≤ 2(n-2)`, so one part is a single vertex `u`, and
`β² < 2n/(n-1) ≤ 12/5 < 4 cos²(π/5)`, so `m_ij = 4` (`heavy`). (4) Put `β_u = α_u`, `β_i = √2 α_i`. The numbers `2⟪β_i, β_j⟫/⟪β_i, β_i⟫` are integers, so the lattice is stable under `W` (`lattice_stable`), and the
products with `α_u` are even (`lattice_even`). So the products in the orbit `W α_u` are `0`, `±2`; the orbit spans by irreducibility and has both signs, so it is `{±√2 f_i}`. The reflections in the `f_i` are
conjugates of `s_u`, and their product is `-1`.

FIDELITY. `Φ` is the set of all roots, of squared length `2`, `a` the simple roots, `reflGroup Φ` is `W`, irreducible on `E = V`, `n = finrank ℝ E`. `m_ij` is the order of `s_i s_j` (`1` for `i = j`). The stability of
`{±f_i}` is: each `g ∈ W` maps each `f_i` to some `±f_j`. DIFFERENCES OF BOOKKEEPING: the parts of the cut are built by adding vertices one at a time, and the text's fact that the diagram is a tree is used only where it is
needed (the vertex `u` has one neighbour); it is proved there by the same negative square. The pivots enter as vectors that realize the bound. No theorem is cited. -/
theorem fourcases (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ)) (hn : 6 ≤ Module.finrank ℝ E) :
    (∀ i j, orderOf (refl (a i) * refl (a j)) ≤ 3) ∨
    ∃ f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E, (∀ g ∈ reflGroup Φ, ∀ i, ∃ j, g (f i) = f j ∨ g (f i) = -f j) ∧
      LinearIsometryEquiv.neg ℝ ∈ reflGroup Φ := by
  classical
  by_cases hall : ∀ i j, orderOf (refl (a i) * refl (a j)) ≤ 3
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨i, j, hij4⟩ := hall
  have hij : i ≠ j := by
    rintro rfl
    rw [refl_mul_self, orderOf_one] at hij4; omega
  have : Nonempty ι := ⟨i⟩
  have hsp := THMRED.span_top h hs hI
  have D := dia h hs hI
  have hcard : Module.finrank ℝ E = Fintype.card ι := Module.finrank_eq_card_basis (Module.Basis.mk hs.indep hsp.ge)
  rw [hcard] at hn
  obtain ⟨-, o2, o3, o4⟩ := weight_order h hs hsp hij
  obtain ⟨hlt, u, w, huw', hleaf, hlight⟩ := heavy D hn hij (o2 hij4)
  have hij4' : orderOf (refl (a i) * refl (a j)) = 4 := by
    by_contra hne
    have := o3 (by omega); linarith
  have hw0 := o4 hij4'
  obtain ⟨huw, hw⟩ : u ≠ w ∧ ⟪a u, a w⟫ = -√2 := by
    rcases huw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hij.symm, by rw [real_inner_comm]; exact hw0⟩
    · exact ⟨hij, hw0⟩
  have hlight' : ∀ x y, x ≠ y → x ≠ u → y ≠ u → ⟪a x, a y⟫ = 0 ∨ ⟪a x, a y⟫ = -1 := by
    intro x y hxy hx hy
    obtain ⟨p1, p2, -, -⟩ := weight_order h hs hsp hxy
    exact p1 (by by_contra hc; exact hlight x y hxy hx hy (p2 (by omega)))
  let Λ := AddSubgroup.closure (Set.range (bb a u))
  have hΛ : ∀ g ∈ reflGroup Φ, ∀ v ∈ Λ, g v ∈ Λ := by
    rw [reflGroup_eq h hs]
    intro g hg
    obtain ⟨l, rfl⟩ := exists_word hg
    clear hg
    induction l with
    | nil => intro v hv; simpa [coxElt] using hv
    | cons x l ih =>
      intro v hv
      rw [coxElt_cons]
      exact lattice_stable D.two huw hw hleaf hlight' x _ (ih v hv)
  have hu : a u ∈ Λ := AddSubgroup.subset_closure ⟨u, by simp [bb]⟩
  -- the orbit
  let O : Set E := {v | ∃ g ∈ reflGroup Φ, v = g (a u)}
  have hOΦ : ∀ v ∈ O, v ∈ Φ := by rintro v ⟨g, hg, rfl⟩; exact group_stable h hg _ (hs.mem u)
  have hOg : ∀ g ∈ reflGroup Φ, ∀ v ∈ O, g v ∈ O := by rintro g hg v ⟨g', hg', rfl⟩; exact ⟨g * g', mul_mem hg hg', rfl⟩
  have hOneg : ∀ v ∈ O, -v ∈ O := by
    rintro v ⟨g, hg, rfl⟩
    refine ⟨g * refl (a u), mul_mem hg (Subgroup.subset_closure ⟨a u, hs.mem u, rfl⟩), ?_⟩
    change _ = g (refl (a u) (a u)); rw [refl_self, map_neg]
  have hOpair : ∀ v ∈ O, ∀ v' ∈ O, ⟪v, v'⟫ = 0 ∨ v = v' ∨ v = -v' := by
    rintro v hv v' hv'
    obtain ⟨g, hg, rfl⟩ := hv; obtain ⟨g', hg', rfl⟩ := hv'
    obtain ⟨k, hk⟩ := lattice_even D.two hw hleaf _ (hΛ (g⁻¹ * g') (mul_mem (inv_mem hg) hg') _ hu)
    refine even_pair (h.norm _ (group_stable h hg _ (hs.mem u))) (h.norm _ (group_stable h hg' _ (hs.mem u))) (k := k) ?_
    rw [inner_inv]; exact hk
  have hau : a u ∈ O := ⟨1, one_mem _, rfl⟩
  have hOsp : Submodule.span ℝ O = ⊤ := by
    refine (hI.2 (Submodule.span ℝ O) fun g hg x hx => ?_).resolve_left fun h0 => ?_
    · induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span (hOg g hg x hx)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ h3 h4 => rw [map_add]; exact add_mem h3 h4
      | smul c x _ h3 => rw [map_smul]; exact Submodule.smul_mem _ _ h3
    · have h3 : a u ∈ Submodule.span ℝ O := Submodule.subset_span hau
      rw [h0, Submodule.mem_bot] at h3
      exact ne_zero_of_mem h (hs.mem u) h3
  -- one of each pair of opposite vectors
  let S : Set E := {v | v ∈ O ∧ v ∈ posRoots Φ a}
  have hSf : S.Finite := h.finite.subset fun v hv => hOΦ v hv.1
  have : Fintype S := hSf.fintype
  have hS : ∀ v ∈ O, v ∈ S ∨ -v ∈ S := fun v hv => (pos_or_neg h hs (hOΦ v hv)).imp (fun h3 => ⟨hv, h3⟩) fun h3 => ⟨hOneg v hv, h3⟩
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  let e : S → E := fun v => (√2)⁻¹ • (v : E)
  have hon : Orthonormal ℝ e := by
    refine ⟨fun v => ?_, fun v v' hvv => ?_⟩
    · have h3 : ⟪e v, e v⟫ = 1 := by
        simp only [e, real_inner_smul_left, real_inner_smul_right, h.norm _ (hOΦ _ v.2.1)]
        field_simp; rw [pow_two, hs2]
      rw [real_inner_self_eq_norm_sq] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    · simp only [e, real_inner_smul_left, real_inner_smul_right]
      rcases hOpair _ v.2.1 _ v'.2.1 with h3 | h3 | h3
      · rw [h3]; simp
      · exact absurd (Subtype.ext h3) hvv
      · exact absurd v.2.2 fun h4 => not_pos_neg h hs v'.2.2 (h3 ▸ h4)
  have hesp : ⊤ ≤ Submodule.span ℝ (Set.range e) := by
    rw [← hOsp, Submodule.span_le]
    have key : ∀ v ∈ S, v ∈ Submodule.span ℝ (Set.range e) := by
      intro v hv
      have h3 := Submodule.smul_mem (Submodule.span ℝ (Set.range e)) √2 (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
      simp only [e, smul_smul, mul_inv_cancel₀ hs0, one_smul] at h3
      exact h3
    intro v hv
    rcases hS v hv with h3 | h3
    · exact key v h3
    · have := Submodule.neg_mem _ (key _ h3); rwa [neg_neg] at this
  let f₀ := OrthonormalBasis.mk hon hesp
  have hf₀ : ∀ v : S, f₀ v = (√2)⁻¹ • (v : E) := fun v => by simp [f₀, e]
  let φ : S ≃ Fin (Module.finrank ℝ E) := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis f₀.toBasis).symm
  refine ⟨f₀.reindex φ, fun g hg k => ?_, ?_⟩
  · simp only [OrthonormalBasis.reindex_apply, hf₀, map_smul]
    rcases hS _ (hOg g hg _ (φ.symm k).2.1) with h3 | h3
    · exact ⟨φ ⟨_, h3⟩, Or.inl (by rw [Equiv.symm_apply_apply])⟩
    · exact ⟨φ ⟨_, h3⟩, Or.inr (by rw [Equiv.symm_apply_apply, smul_neg, neg_neg])⟩
  · have key : ∀ T : Finset S, ∃ g ∈ reflGroup Φ, ∀ v : S, g (v : E) = if v ∈ T then -(v : E) else v := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨1, one_mem _, fun v => by simp⟩
      | insert v₀ T hv₀ ih =>
        obtain ⟨g, hg, h3⟩ := ih
        have hv2 := h.norm _ (hOΦ _ v₀.2.1)
        refine ⟨refl (v₀ : E) * g, mul_mem (Subgroup.subset_closure ⟨_, hOΦ _ v₀.2.1, rfl⟩) hg, fun v => ?_⟩
        change refl (v₀ : E) (g v) = _
        rw [h3 v]
        by_cases hv : v = v₀
        · subst hv
          rw [if_neg hv₀, if_pos (Finset.mem_insert_self _ _), refl_self]
        · have h4 : ⟪(v₀ : E), (v : E)⟫ = 0 := by
            have h5 := hon.2 (Ne.symm hv)
            simp only [e, real_inner_smul_left, real_inner_smul_right] at h5
            simpa [hs0] using h5
          simp only [Finset.mem_insert, hv, false_or]
          split_ifs <;> simp [refl_apply2 hv2, h4]
    obtain ⟨g, hg, h3⟩ := key Finset.univ
    have : g = LinearIsometryEquiv.neg ℝ := by
      apply LinearIsometryEquiv.toLinearEquiv_injective
      refine LinearEquiv.toLinearMap_injective (f₀.toBasis.ext fun v => ?_)
      change g (f₀.toBasis v) = -(f₀.toBasis v)
      rw [OrthonormalBasis.coe_toBasis, hf₀, map_smul, h3 v, if_pos (Finset.mem_univ v), smul_neg]
    exact this ▸ hg
end Orbit
end MilnorFibres.Diagrams
