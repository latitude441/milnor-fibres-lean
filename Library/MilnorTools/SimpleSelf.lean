/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FormNonnegOfNonneg
public import Library.MilnorTools.LexAsymmNat

@[expose] public section

/-!
# The key lemma for the `m`-clusters over a face, and the shelling of the complex by its sheets

HAND PROOF. Code a label by a positive root and a level from `0` to `m + 1`: the negative simple roots of the second colour class have the level `0`, those of the first class the level `m + 1`.
(1) `compat_rel`: two labels are compatible exactly if a relation `Rel` holds, that is given by one bilinear form `E` and the order of the levels. The rotation of the labels keeps `Rel` (`rc_rel`, by cases), it carries each label to a negative simple root (`reach`), and there both relations say that a coordinate is `0` (`rel_zero`, `rel_last`).
(2) The half step `H` exchanges the two colour classes. It is a bijection of the codes that keeps `Rel` (`H_rel`) and lowers the position of each label of level `≠ 0` by one (`pos_H`). `turn`: for one face an element of order at most two of `W` carries the vectors of its labels to those of the image, up to sign, and keeps a positive root positive unless it is a simple root `α_i` of the second class
with `-α_i` not in the face. All the inductions below are on the position, with (2) as the step and a label of the position `0` as the start.
(3) `wall`: for each label of a face there is a positive root that is orthogonal to the vectors of the other labels and not to its own. So the vectors of a face are independent, and a vector orthogonal to a facet is `0` (`perp_full`). `pure`: each face is in a face with `n` labels.
(4) Call a label of `C ∖ f` minimal if no exchange for a label of smaller position gives a facet. `claim`: if all labels of `C ∖ f` are minimal and `α_i` of the second class is orthogonal to `f`, then `-α_i ∈ C`. `wall_pos`: then each positive root orthogonal to `f` is nonnegative on the vectors of `C`. `uniq`: there is only one such facet over `f`.
(5) `key_lemma`: so this facet has the least sum of positions among the facets over `f`, and each positive root orthogonal to `f` is a nonnegative combination of the wall roots of `C ∖ f`.
(6) `sheets`: a facet of the parking complex is a facet `C` with an element `z` of the group. Order by the length of `z` and then by the key of `C`. An element `z` that keeps the positive roots orthogonal to `f` positive is the shortest one that has its values on `f` (`coset_min`), so (5) and `shell_of_key` give a shelling. `whole_key` says that the `m`-cluster complex satisfies the
conditions.
(7) `lem45_proved`: (5) in the words of the other convention for the colours, which exchanges the two classes (`gammaP_eq_gammaM_swap`). Let `C ⊇ f` be a cluster that is minimal over `f` for an order of the labels by the position. By uniqueness it is the first cluster over `f`, and the wall roots of `C ∖ f` are the simple roots of the root system orthogonal to `f`: they are
orthogonal to `f`, each positive root there is a nonnegative combination of them, and a wall root is determined by its orthogonality to the other labels.

FIDELITY. This is a support file. It states no result that is printed in the paper. The group is finite and irreducible, and `m ≥ 1`.
-/

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Lin

variable (Q : CoxFactor)

/-- The sign of the frame `d`. -/
def sg (d : Bool) : ℝ := if d = true then -1 else 1

theorem sg_not (d : Bool) : sg (!d) = -sg d := by cases d <;> simp [sg]

/-- The product of the simple reflections of the colour `d`. -/
noncomputable abbrev col (d : Bool) := grp Q (Q.chi.prod d)

/-- The vector of the root `a` in the frame `d` (the second class has the colour `d`): `λ_a` up to the sign of the frame. -/
noncomputable def L (d : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := sg d • lam Q a

theorem bf_add (x y z : Q.B →₀ ℝ) : bf Q x (y + z) = bf Q x y + bf Q x z := by
  unfold bf; rw [map_add]

theorem bf_smul (c : ℝ) (x y : Q.B →₀ ℝ) : bf Q x (c • y) = c * bf Q x y := by
  unfold bf; rw [map_smul, smul_eq_mul]

theorem bf_neg (x y : Q.B →₀ ℝ) : bf Q x (-y) = -bf Q x y := by
  unfold bf; rw [map_neg]

theorem neg_bf (x y : Q.B →₀ ℝ) : bf Q (-x) y = -bf Q x y := by
  unfold bf; rw [map_neg, LinearMap.neg_apply]

theorem bf_comm (x y : Q.B →₀ ℝ) : bf Q x y = bf Q y x := U09b2Aux.pair_comm Q x y

theorem bf_grp (w : Q.G) (x y : Q.B →₀ ℝ) : bf Q (grp Q w x) (grp Q w y) = bf Q x y :=
  geometricForm_geometricRepresentation Q.cs w x y

theorem col_col (d : Bool) (x : Q.B →₀ ℝ) : col Q d (col Q d x) = x := U09b3Aux.col_col Q d x

theorem bf_col (d : Bool) (x y : Q.B →₀ ℝ) : bf Q (col Q d x) y = bf Q x (col Q d y) := by
  rw [← bf_grp Q (Q.chi.prod d) x, col_col]

theorem bf_sum {ι : Type*} (s : Finset ι) (f : ι → Q.B →₀ ℝ) (y : Q.B →₀ ℝ) : bf Q (∑ i ∈ s, f i) y = ∑ i ∈ s, bf Q (f i) y := by
  unfold bf; rw [map_sum, LinearMap.sum_apply]

theorem smul_bf (c : ℝ) (x y : Q.B →₀ ℝ) : bf Q (c • x) y = c * bf Q x y := by
  rw [bf_comm, bf_smul, bf_comm]

theorem bf_expand (x z : Q.B →₀ ℝ) : bf Q x z = ∑ i, x i * bf Q (simpleRoot i) z := by
  have hx : x = ∑ i, x i • simpleRoot i := by
    ext j
    simp [simpleRoot]
  conv_lhs => rw [hx]
  rw [bf_sum]
  exact Finset.sum_congr rfl fun i _ => smul_bf Q _ _ _

theorem L_not (d : Bool) (a : Q.B →₀ ℝ) : L Q (!d) a = -L Q d a := by
  unfold L; rw [sg_not, neg_smul]

theorem L_neg (d : Bool) (a : Q.B →₀ ℝ) : L Q d (-a) = -L Q d a := by
  have h := (HXU06.U06dAux.lamE Q).map_neg a
  change lam Q (-a) = -lam Q a at h
  unfold L
  rw [h, smul_neg]

theorem L_pair (d : Bool) (i : Q.B) (a : Q.B →₀ ℝ) :
    bf Q (simpleRoot i) (L Q d a) = if Q.chi.colour i = d then -(a i / 2) else a i / 2 := by
  unfold L
  rw [bf_smul, bf_comm, LD4Aux.U09b2Aux.lam_pair]
  cases d <;> cases Q.chi.colour i <;> simp [sg] <;> ring

theorem L_symm (d : Bool) (x y : Q.B →₀ ℝ) : bf Q x (L Q d y) = bf Q y (L Q d x) := by
  rw [bf_expand, bf_expand Q y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L_pair, L_pair]
  split <;> ring

theorem L_simple (d : Bool) (i : Q.B) (g : Q.B →₀ ℝ) :
    bf Q g (L Q d (simpleRoot i)) = if Q.chi.colour i = d then -(g i / 2) else g i / 2 := by
  rw [L_symm, L_pair]

theorem L_col (d : Bool) (a : Q.B →₀ ℝ) : L Q (!d) (col Q (!d) a) = col Q d (L Q d a) := by
  have h := HXDSORAux.lam_col Q (!d) a
  change lam Q (col Q (!d) a) = -(col Q (!!d) (lam Q a)) at h
  unfold L
  rw [h, sg_not, map_smul, Bool.not_not, smul_neg, neg_smul, neg_neg]

theorem col_other {d : Bool} {i : Q.B} (hi : Q.chi.colour i ≠ d) (x : Q.B →₀ ℝ) : col Q d x i = x i := by
  rw [U09b2Aux.colour_act, ite_eq_right hi, sub_zero]

theorem col_simple {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : col Q d (simpleRoot i) = -simpleRoot i := by
  ext k
  rw [U09b2Aux.colour_act]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left hi, show bf Q (simpleRoot k) (simpleRoot k) = 1 from geometricForm_simpleRoot_self _]
    simp [simpleRoot]
    norm_num
  · by_cases hkd : Q.chi.colour k = d
    · rw [ite_eq_left hkd, show bf Q (simpleRoot i) (simpleRoot k) = 0 from
        geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi (Ne.symm hk) (hi.trans hkd.symm)]
      simp [simpleRoot, Ne.symm hk]
    · rw [ite_eq_right hkd]
      simp [simpleRoot, Ne.symm hk]

/-- `E_d(a, b) = (a, c_K L_d(b))`, `K` the second class of the frame `d`. -/
noncomputable def E (d : Bool) (a b : Q.B →₀ ℝ) : ℝ := bf Q a (col Q d (L Q d b))

theorem E_neg (d : Bool) (a b : Q.B →₀ ℝ) : E Q d a (-b) = -E Q d a b := by
  unfold E; rw [L_neg, map_neg, bf_neg]

theorem neg_E (d : Bool) (a b : Q.B →₀ ℝ) : E Q d (-a) b = -E Q d a b := neg_bf Q _ _

theorem E_col (d : Bool) (a b : Q.B →₀ ℝ) : E Q (!d) (col Q (!d) a) (col Q (!d) b) = E Q d a b := by
  unfold E
  rw [bf_grp, L_col]

theorem E_first {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (b : Q.B →₀ ℝ) : E Q d b (simpleRoot j) = b j / 2 := by
  unfold E
  rw [← bf_col, L_simple, ite_eq_right hj, col_other Q hj]

theorem E_second {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (b : Q.B →₀ ℝ) : E Q d (simpleRoot i) b = b i / 2 := by
  unfold E
  rw [← bf_col, col_simple Q hi, neg_bf, L_pair, ite_eq_left hi, neg_neg]

theorem ne_iff {d e : Bool} : e ≠ d ↔ e = !d := by cases d <;> cases e <;> simp

theorem E_first' {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) (b : Q.B →₀ ℝ) : E Q d (simpleRoot j) b = -(col Q (!d) b j / 2) := by
  have hj' := ne_iff.1 hj
  rw [← E_col, col_simple Q hj', neg_E, E_second Q hj']

/-- `γ = c_K c_J`. -/
noncomputable def gam (d : Bool) (a : Q.B →₀ ℝ) : Q.B →₀ ℝ := col Q d (col Q (!d) a)

theorem E_gam (d : Bool) (a b : Q.B →₀ ℝ) : E Q d (gam Q d b) a = -E Q d a b := by
  unfold E gam
  rw [bf_grp, L_symm, ← neg_neg (L Q d (col Q (!d) b)), ← L_not, L_col, bf_neg]

theorem E_gam_gam (d : Bool) (a b : Q.B →₀ ℝ) : E Q d (gam Q d a) (gam Q d b) = E Q d a b := by
  rw [E_gam, E_gam, neg_neg]

theorem simple_pos (i : Q.B) : IsPosRoot Q (simpleRoot i) := F8.Inv.simpleRoot_mem_positiveRoots Q.cs i

theorem simple_inj {i j : Q.B} (h : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j :=
  Finsupp.single_left_injective one_ne_zero h

theorem simple_self (i : Q.B) : (simpleRoot i : Q.B →₀ ℝ) i = 1 := by simp [simpleRoot]

theorem simple_ne {i j : Q.B} (h : i ≠ j) : (simpleRoot i : Q.B →₀ ℝ) j = 0 := by simp [simpleRoot, h]

theorem not_both {r : Q.B →₀ ℝ} (h : IsPosRoot Q r) (h' : IsPosRoot Q (-r)) : False := by
  apply root_ne_zero Q.cs h.1
  ext i
  exact le_antisymm (by simpa using h'.2 i) (h.2 i)

theorem sign_root {r : Q.B →₀ ℝ} (hr : r ∈ roots Q.cs) : IsPosRoot Q r ∨ IsPosRoot Q (-r) := by
  rcases (F8.root_nonneg_or_nonpos Q.cs r hr).1 with h | h
  · exact Or.inl ⟨hr, h⟩
  · exact Or.inr ⟨(F8.neg_mem_roots_iff Q.cs _).2 hr, fun i => neg_nonneg.2 (h i)⟩

theorem root_grp {r : Q.B →₀ ℝ} (w : Q.G) (hr : r ∈ roots Q.cs) : grp Q w r ∈ roots Q.cs := geometricRepresentation_mem_roots Q.cs w hr

/-- `c_J` keeps a positive root positive unless it is a simple root of the class. -/
theorem col_pos {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ∀ j, Q.chi.colour j = d → b ≠ simpleRoot j) : IsPosRoot Q (col Q d b) := by
  refine ⟨root_grp Q _ hb.1, ?_⟩
  by_contra hn
  obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ b hb hn
  exact h i (Finset.mem_filter.1 hi).2 he

end Lin

end P1MK

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Lab

variable (Q : CoxFactor) (m : ℕ)

/-- `a` is a simple root of the first class of the frame `d`. -/
def Fst (d : Bool) (a : Q.B →₀ ℝ) : Prop := ∃ j, Q.chi.colour j ≠ d ∧ a = simpleRoot j

/-- The coded labels of the frame `d`: a positive root with a colour `1, ..., m`; `-α_i` of the second class is coded `(α_i, 0)`, `-α_j` of the first class `(α_j, m + 1)`. -/
def Lab (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : Prop :=
  (IsPosRoot Q x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ m) ∨ (x.2 = 0 ∧ ∃ i, Q.chi.colour i = d ∧ x.1 = simpleRoot i) ∨ (x.2 = m + 1 ∧ Fst Q d x.1)

/-- The compatibility relation, by the form `E`. -/
def Rel (d : Bool) (x y : (Q.B →₀ ℝ) × ℕ) : Prop :=
  (x.2 < y.2 → E Q d x.1 y.1 = 0) ∧ (y.2 < x.2 → E Q d y.1 x.1 = 0) ∧ (x.2 = y.2 → 0 ≤ E Q d x.1 y.1 ∧ 0 ≤ E Q d y.1 x.1)

open Classical in
/-- The half-step from the frame `d` to the frame `!d`. -/
noncomputable def H (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if x.2 = 0 then (x.1, m + 1) else if Fst Q d x.1 then (x.1, x.2 - 1) else (col Q (!d) x.1, x.2)

open Classical in
/-- The half-step back. -/
noncomputable def Hi (d : Bool) (y : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if y.2 = m + 1 then (y.1, 0) else if Fst Q d y.1 then (y.1, y.2 + 1) else (col Q (!d) y.1, y.2)

theorem rel_symm {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (h : Rel Q d x y) : Rel Q d y x :=
  ⟨h.2.1, h.1, fun he => (h.2.2 he.symm).symm⟩

theorem rel_comm {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} : Rel Q d x y ↔ Rel Q d y x := ⟨rel_symm Q, rel_symm Q⟩

theorem rel_signed {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (h1 : E Q d x.1 y.1 ≤ 0) (h2 : 0 ≤ E Q d y.1 x.1) :
    Rel Q d x y ↔ (x.2 ≤ y.2 → E Q d x.1 y.1 = 0) ∧ (y.2 < x.2 → E Q d y.1 x.1 = 0) := by
  unfold Rel
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun h => ?_, b⟩
    rcases h.lt_or_eq with h | h
    · exact a h
    · exact le_antisymm h1 (c h).1
  · rintro ⟨a, b⟩
    exact ⟨fun h => a h.le, b, fun h => ⟨(a h.le).ge, h2⟩⟩

theorem lab_pos {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m d x) : IsPosRoot Q x.1 := by
  rcases h with h | ⟨_, i, _, h⟩ | ⟨_, j, _, h⟩
  · exact h.1
  · rw [h]; exact simple_pos Q i
  · rw [h]; exact simple_pos Q j

theorem lab_le {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m d x) : x.2 ≤ m + 1 := by
  rcases h with h | h | h <;> omega

/-- The three kinds of labels. -/
theorem lab_cases {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m d x) :
    (∃ i, Q.chi.colour i = d ∧ x = (simpleRoot i, 0)) ∨
    (∃ j c, Q.chi.colour j ≠ d ∧ 1 ≤ c ∧ c ≤ m + 1 ∧ x = (simpleRoot j, c)) ∨
    (∃ b c, IsPosRoot Q b ∧ ¬ Fst Q d b ∧ 1 ≤ c ∧ c ≤ m ∧ x = (b, c)) := by
  obtain ⟨a, k⟩ := x
  rcases h with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, j, hj, h⟩ <;> dsimp only at *
  · by_cases hf : Fst Q d a
    · obtain ⟨j, hj, rfl⟩ := hf
      exact Or.inr (Or.inl ⟨j, k, hj, h1, by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, k, h, hf, h1, h2, rfl⟩)
  · subst h0 h
    exact Or.inl ⟨i, hi, rfl⟩
  · subst h0 h
    exact Or.inr (Or.inl ⟨j, _, hj, by omega, le_rfl, rfl⟩)

theorem H_zero (d : Bool) (a : Q.B →₀ ℝ) : H Q m d (a, 0) = (a, m + 1) := ite_eq_left rfl

theorem H_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c : ℕ} (hc : 1 ≤ c) : H Q m d (simpleRoot j, c) = (simpleRoot j, c - 1) := by
  unfold H
  rw [ite_eq_right (by dsimp only; omega), ite_eq_left ⟨j, hj, rfl⟩]

theorem H_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ Fst Q d b) {c : ℕ} (hc : 1 ≤ c) : H Q m d (b, c) = (col Q (!d) b, c) := by
  unfold H
  rw [ite_eq_right (by dsimp only; omega), ite_eq_right hb]

theorem ord_pos {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Fst Q d b) : IsPosRoot Q (col Q (!d) b) :=
  col_pos Q hb fun j hj he => h ⟨j, ne_iff.2 hj, he⟩

theorem ord_not {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) : ¬ Fst Q d (col Q (!d) b) := by
  rintro ⟨j, hj, he⟩
  have h : b = -simpleRoot j := by rw [← col_col Q (!d) b, he, col_simple Q (ne_iff.1 hj)]
  exact not_both Q (simple_pos Q j) (h ▸ hb)

theorem H_mem {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m d x) : Lab Q m (!d) (H Q m d x) := by
  rcases lab_cases Q m h with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [H_zero]
    exact Or.inr (Or.inr ⟨rfl, i, by cases d <;> simp [hi], rfl⟩)
  · rw [H_fst Q m hj h1]
    by_cases hc : c = 1
    · subst hc
      exact Or.inr (Or.inl ⟨rfl, j, ne_iff.1 hj, rfl⟩)
    · exact Or.inl ⟨simple_pos Q j, by dsimp only; omega, by dsimp only; omega⟩
  · rw [H_ord Q m hf h1]
    exact Or.inl ⟨ord_pos Q hb hf, h1, h2⟩

theorem Hi_H {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m d x) : Hi Q m d (H Q m d x) = x := by
  rcases lab_cases Q m h with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [H_zero]
    exact ite_eq_left rfl
  · rw [H_fst Q m hj h1]
    unfold Hi
    rw [ite_eq_right (by dsimp only; omega), ite_eq_left ⟨j, hj, rfl⟩]
    exact Prod.ext rfl (by dsimp only; omega)
  · rw [H_ord Q m hf h1]
    unfold Hi
    rw [ite_eq_right (by dsimp only; omega), ite_eq_right (ord_not Q hb), col_col]

theorem Hi_spec {d : Bool} {y : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m (!d) y) : Lab Q m d (Hi Q m d y) ∧ H Q m d (Hi Q m d y) = y := by
  obtain ⟨a, k⟩ := y
  have hp := lab_pos Q m h
  have hk := lab_le Q m h
  dsimp only at hp hk
  by_cases hm : k = m + 1
  · subst hm
    rcases h with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, h⟩ <;> dsimp only at h
    · omega
    · omega
    · subst h
      have : Hi Q m d (simpleRoot j, m + 1) = (simpleRoot j, 0) := ite_eq_left rfl
      rw [this]
      exact ⟨Or.inr (Or.inl ⟨rfl, j, by cases d <;> simpa using hj, rfl⟩), H_zero Q m _ _⟩
  · by_cases hf : Fst Q d a
    · have : Hi Q m d (a, k) = (a, k + 1) := by
        unfold Hi
        rw [ite_eq_right hm, ite_eq_left hf]
      rw [this]
      obtain ⟨j, hj, rfl⟩ := hf
      refine ⟨?_, (H_fst Q m hj (by omega)).trans (by simp)⟩
      by_cases hk' : k = m
      · exact Or.inr (Or.inr ⟨by dsimp only; omega, j, hj, rfl⟩)
      · exact Or.inl ⟨hp, by dsimp only; omega, by dsimp only; omega⟩
    · have : Hi Q m d (a, k) = (col Q (!d) a, k) := by
        unfold Hi
        rw [ite_eq_right hm, ite_eq_right hf]
      rw [this]
      rcases h with ⟨_, h1, h2⟩ | ⟨_, j, hj, h⟩ | ⟨h, _⟩ <;> dsimp only at *
      · refine ⟨Or.inl ⟨ord_pos Q hp hf, h1, h2⟩, ?_⟩
        rw [H_ord Q m (ord_not Q hp) h1, col_col]
      · exact (hf ⟨j, ne_iff.2 hj, h⟩).elim
      · exact (hm h).elim

theorem H_inj {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (hy : Lab Q m d y) (h : H Q m d x = H Q m d y) : x = y := by
  rw [← Hi_H Q m hx, h, Hi_H Q m hy]

/-- `-α_i` of the second class: compatible with the labels without `α_i`. -/
theorem rel_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lab Q m d y) (hne : y ≠ (simpleRoot i, 0)) :
    Rel Q d (simpleRoot i, 0) y ↔ y.1 i = 0 := by
  have e : E Q d (simpleRoot i) y.1 = y.1 i / 2 := E_second Q hi _
  by_cases h0 : y.2 = 0
  · rcases hy with ⟨_, h, _⟩ | ⟨_, k, hk, h⟩ | ⟨h, _⟩
    · omega
    · have hki : k ≠ i := fun he => hne (Prod.ext (by rw [h, he]) h0)
      have hz : y.1 i = 0 := by rw [h]; exact simple_ne Q hki
      refine ⟨fun _ => hz, fun _ => ⟨fun hl => ?_, fun hl => ?_, fun _ => ?_⟩⟩
      · simp [h0] at hl
      · simp [h0] at hl
      · dsimp only
        rw [e, hz, h, E_second Q hk, simple_ne Q hki.symm]
        simp
    · omega
  · refine ⟨fun h => ?_, fun h => ⟨fun _ => ?_, fun hl => ?_, fun hl => ?_⟩⟩
    · have := h.1 (by dsimp only; omega)
      dsimp only at this
      linarith
    · dsimp only
      rw [e, h, zero_div]
    · simp at hl
    · exact (h0 hl.symm).elim

/-- `-α_j` of the first class: compatible with the labels without `α_j`. -/
theorem rel_last {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lab Q m d y) (hne : y ≠ (simpleRoot j, m + 1)) :
    Rel Q d (simpleRoot j, m + 1) y ↔ y.1 j = 0 := by
  have e : E Q d y.1 (simpleRoot j) = y.1 j / 2 := E_first Q hj _
  have hle := lab_le Q m hy
  by_cases h0 : y.2 = m + 1
  · rcases hy with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, k, hk, h⟩
    · omega
    · omega
    · have hki : k ≠ j := fun he => hne (Prod.ext (by rw [h, he]) h0)
      have hz : y.1 j = 0 := by rw [h]; exact simple_ne Q hki
      refine ⟨fun _ => hz, fun _ => ⟨fun hl => ?_, fun hl => ?_, fun _ => ?_⟩⟩
      · simp [h0] at hl
      · simp [h0] at hl
      · dsimp only
        rw [e, hz, h, E_first Q hk, simple_ne Q hki.symm]
        simp
  · refine ⟨fun h => ?_, fun h => ⟨fun hl => ?_, fun _ => ?_, fun hl => ?_⟩⟩
    · have := h.2.1 (by dsimp only; omega)
      dsimp only at this
      linarith
    · dsimp only at hl
      omega
    · dsimp only
      rw [e, h, zero_div]
    · exact (h0 hl.symm).elim

theorem H_ne {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (hy : Lab Q m d y) (hne : x ≠ y) : H Q m d x ≠ H Q m d y :=
  fun h => hne (H_inj Q m hx hy h)

theorem H_coord {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (y : (Q.B →₀ ℝ) × ℕ) : (H Q m d y).1 i = y.1 i := by
  unfold H
  split
  · rfl
  · split
    · rfl
    · exact col_other Q (by rw [hi]; cases d <;> simp) _

theorem H_rel_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {y : (Q.B →₀ ℝ) × ℕ} (hy : Lab Q m d y) (hne : y ≠ (simpleRoot i, 0)) :
    Rel Q d (simpleRoot i, 0) y ↔ Rel Q (!d) (H Q m d (simpleRoot i, 0)) (H Q m d y) := by
  have hl : Lab Q m d (simpleRoot i, 0) := Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
  have h2 := H_ne Q m hy hl hne
  rw [H_zero] at h2 ⊢
  rw [rel_zero Q m hi hy hne, rel_last Q m (by rw [hi]; cases d <;> simp) (H_mem Q m hy) h2, H_coord Q m hi]

theorem H_rel_fst_ord {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c l : ℕ} {b : Q.B →₀ ℝ} (hc : 1 ≤ c) (hl : 1 ≤ l) (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b) :
    Rel Q d (simpleRoot j, c) (b, l) ↔ Rel Q (!d) (H Q m d (simpleRoot j, c)) (H Q m d (b, l)) := by
  have hj' := ne_iff.1 hj
  rw [H_fst Q m hj hc, H_ord Q m hf hl]
  have e1 : E Q d (simpleRoot j) b = -(col Q (!d) b j / 2) := E_first' Q hj b
  have e2 : E Q d b (simpleRoot j) = b j / 2 := E_first Q hj b
  have e3 : E Q (!d) (simpleRoot j) (col Q (!d) b) = col Q (!d) b j / 2 := E_second Q hj' _
  have e4 : E Q (!d) (col Q (!d) b) (simpleRoot j) = -(b j / 2) := by
    have h := E_col Q d b (simpleRoot j)
    rw [col_simple Q hj', E_neg, e2] at h
    linarith
  have p1 := hb.2 j
  have p2 := (ord_pos Q hb hf).2 j
  rw [rel_comm Q (d := !d), rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith), rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
  dsimp only
  rw [e1, e2, e3, e4]
  constructor
  · rintro ⟨u, v⟩
    exact ⟨fun h => by have := v (by omega); linarith, fun h => by have := u (by omega); linarith⟩
  · rintro ⟨u, v⟩
    exact ⟨fun h => by have := v (by omega); linarith, fun h => by have := u (by omega); linarith⟩

theorem H_rel {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (hy : Lab Q m d y) (hne : x ≠ y) :
    Rel Q d x y ↔ Rel Q (!d) (H Q m d x) (H Q m d y) := by
  rcases lab_cases Q m hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · exact H_rel_zero Q m hi hy hne.symm
  · rcases lab_cases Q m hy with ⟨i, hi, rfl⟩ | ⟨j', c', hj', h1', h2', rfl⟩ | ⟨b', c', hb', hf', h1', h2', rfl⟩
    · rw [rel_comm, rel_comm Q (d := !d)]
      exact H_rel_zero Q m hi hx hne
    · rw [H_fst Q m hj h1, H_fst Q m hj' h1']
      unfold Rel
      dsimp only
      rw [E_first Q hj', E_first Q hj, E_second Q (ne_iff.1 hj'), E_second Q (ne_iff.1 hj)]
      by_cases hjj : j = j'
      · subst hjj
        have hcc : c ≠ c' := fun h => hne (by rw [h])
        rw [simple_self]
        constructor <;> rintro ⟨u, v, _⟩ <;> exfalso
        · rcases lt_or_gt_of_ne hcc with h | h
          · have := u h; norm_num at this
          · have := v h; norm_num at this
        · rcases lt_or_gt_of_ne hcc with h | h
          · have := u (by omega); norm_num at this
          · have := v (by omega); norm_num at this
      · rw [simple_ne Q hjj, simple_ne Q (Ne.symm hjj)]
        simp
    · exact H_rel_fst_ord Q m hj h1 h1' hb' hf'
  · rcases lab_cases Q m hy with ⟨i, hi, rfl⟩ | ⟨j', c', hj', h1', h2', rfl⟩ | ⟨b', c', hb', hf', h1', h2', rfl⟩
    · rw [rel_comm, rel_comm Q (d := !d)]
      exact H_rel_zero Q m hi hx hne
    · rw [rel_comm, rel_comm Q (d := !d)]
      exact H_rel_fst_ord Q m hj' h1' h1 hb hf
    · rw [H_ord Q m hf h1, H_ord Q m hf' h1']
      unfold Rel
      dsimp only
      rw [E_col, E_col]

end Lab

section Pos

variable (Q : CoxFactor) (m : ℕ)

/-- The map `F` of the slices whose class `J` is the first class of the frame `d`. -/
def Fr (d : Bool) : F16.Refl := if d = true then F16.Refl.S else F16.Refl.SR

theorem jcol_Fr (d : Bool) : HXU06.jcol (Fr d) = !d := by cases d <;> rfl

theorem inJ_Fr (d : Bool) (i : Q.B) : InJ Q (Fr d) i ↔ Q.chi.colour i ≠ d := by
  cases d <;> unfold InJ Fr <;> simp

/-- The Coxeter number. -/
noncomputable abbrev hh : ℕ := Q.chi.order

open Classical in
/-- The slice of a positive root in the frame `d`. -/
noncomputable def slc (d : Bool) (b : Q.B →₀ ℝ) : ℕ :=
  if h : ∃ s i, 1 ≤ s ∧ s ≤ hh Q ∧ RSIDE.InSlice Q (Fr d) s i b then h.choose else 0

theorem slc_eq {d : Bool} {b : Q.B →₀ ℝ} {s : ℕ} {i : Q.B} (h1 : 1 ≤ s) (h2 : s ≤ hh Q) (h : RSIDE.InSlice Q (Fr d) s i b) : slc Q d b = s := by
  have hex : ∃ s i, 1 ≤ s ∧ s ≤ hh Q ∧ RSIDE.InSlice Q (Fr d) s i b := ⟨s, i, h1, h2, h⟩
  unfold slc
  rw [dite_eq_left hex]
  obtain ⟨k, _, _, hk⟩ := hex.choose_spec
  exact ((SLC.unitProof_SLC.1 Q (Fr d)).2.2.2.2 b _ _ _ _ hk h).1

theorem slc_spec {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (d : Bool) : 1 ≤ slc Q d b ∧ slc Q d b ≤ hh Q ∧ ∃ i, RSIDE.InSlice Q (Fr d) (slc Q d b) i b := by
  obtain ⟨s, i, h1, h2, h⟩ := ((SLC.unitProof_SLC.1 Q (Fr d)).2.2.2.1 b).1 hb
  rw [slc_eq Q h1 h2 h]
  exact ⟨h1, h2, i, h⟩

theorem hh_pos : 1 ≤ hh Q := by
  obtain ⟨i⟩ := Q.irr.1
  have := slc_spec Q (simple_pos Q i) true
  omega

theorem slc_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : slc Q d (simpleRoot j) = 1 := by
  refine slc_eq Q (i := j) le_rfl (hh_pos Q) (Or.inr (Or.inl ⟨le_rfl, hh_pos Q, by rw [inJ_Fr]; simp [hj], ?_⟩))
  change _ = grp Q (RSIDE.alt Q _ 0) _
  simp [RSIDE.alt, grp]

theorem slc_snd {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : slc Q d (simpleRoot i) = hh Q := by
  have h0 : RSIDE.InSlice Q (Fr d) 0 i (-simpleRoot i) := Or.inl ⟨rfl, by rw [inJ_Fr]; simp [hi], rfl⟩
  have h := (SLC.unitProof_SLC.2.2.1 Q (Fr d)).2.1 0 i _ (Nat.zero_le _) h0
  have he : HXRF.cKb Q (Fr d) (-simpleRoot i) = simpleRoot i := by
    have : HXRF.cKb Q (Fr d) (-simpleRoot i) = col Q d (-simpleRoot i) := by cases d <;> rfl
    rw [this, map_neg, col_simple Q hi, neg_neg]
  rw [he, Nat.sub_zero] at h
  exact slc_eq Q (hh_pos Q) le_rfl h

theorem slc_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b) : slc Q (!d) (col Q (!d) b) + 1 = slc Q d b := by
  obtain ⟨h1, h2, i, h⟩ := slc_spec Q hb d
  generalize slc Q d b = s at h1 h2 h ⊢
  have hh0 : hh Q = Q.chi.order := rfl
  rcases h with ⟨h, _⟩ | ⟨_, _, hi, h⟩ | ⟨h, _⟩
  · omega
  · rw [inJ_Fr] at hi
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rcases t with _ | t
    · exfalso
      refine hf ⟨i, hi.2 rfl, h.trans ?_⟩
      change grp Q (RSIDE.alt Q _ 0) _ = _
      simp [RSIDE.alt, grp]
    · have e : col Q (!d) b = grp Q (RSIDE.uw Q (Fr (!d)) t) (simpleRoot i) := by
        rw [h]
        change col Q (!d) (grp Q (RSIDE.alt Q (HXU06.jcol (Fr d)) (t + 1)) _) = grp Q (RSIDE.alt Q (HXU06.jcol (Fr (!d))) t) _
        rw [jcol_Fr, jcol_Fr, RSIDE.alt, U09b2Aux.group_mul, col_col]
      rw [slc_eq Q (s := t + 1) (i := i) (by omega) (by omega) (Or.inr (Or.inl ⟨by omega, by omega, ?_, by rw [Nat.add_sub_cancel]; exact e⟩))]
      rw [inJ_Fr]
      have : Q.chi.colour i ≠ !d ↔ ¬ Q.chi.colour i ≠ d := by cases d <;> cases Q.chi.colour i <;> simp
      rw [this, hi]
      omega
  · omega

/-- The position of a label. -/
noncomputable def pos (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : ℕ := if x.2 = 0 then 0 else slc Q d x.1 + (x.2 - 1) * hh Q

theorem pos_H {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (h0 : x.2 ≠ 0) : pos Q (!d) (H Q m d x) + 1 = pos Q d x := by
  rcases lab_cases Q m hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · exact (h0 rfl).elim
  · rw [H_fst Q m hj h1]
    unfold pos
    dsimp only
    rw [ite_eq_right (show ¬ c = 0 by omega), slc_fst Q hj]
    by_cases hc : c = 1
    · subst hc
      simp
    · rw [ite_eq_right (by omega), slc_snd Q (ne_iff.1 hj)]
      obtain ⟨t, rfl⟩ : ∃ t, c = t + 2 := ⟨c - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega]
      ring
  · rw [H_ord Q m hf h1]
    unfold pos
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ← slc_ord Q hb hf]
    ring

theorem pos_zero {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) : pos Q d x = 0 ↔ x.2 = 0 := by
  unfold pos
  split
  · simp [*]
  · have := (slc_spec Q (lab_pos Q m hx) d).1
    constructor <;> intro h <;> omega

theorem pos_last {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (h : x.2 = m + 1) : pos Q d x = m * hh Q + 1 := by
  rcases lab_cases Q m hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;> dsimp only at h
  · omega
  · subst h
    unfold pos
    dsimp only
    rw [ite_eq_right (by omega), slc_fst Q hj, Nat.add_sub_cancel]
    ring
  · omega

theorem pos_mid {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (h : x.2 ≤ m) : pos Q d x ≤ m * hh Q := by
  unfold pos
  split
  · omega
  · have := (slc_spec Q (lab_pos Q m hx) d).2.1
    obtain ⟨t, ht⟩ : ∃ t, m = x.2 + t := ⟨m - x.2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, x.2 = c + 1 := ⟨x.2 - 1, by omega⟩
    rw [ht, hc, Nat.add_sub_cancel]
    nlinarith [Nat.zero_le (t * hh Q)]

theorem pos_le {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) : pos Q d x ≤ m * hh Q + 1 := by
  rcases (lab_le Q m hx).lt_or_eq with h | h
  · exact (pos_mid Q m hx (by omega)).trans (by omega)
  · exact (pos_last Q m hx h).le

end Pos

end P1MK

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Key

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- A face of the coded complex in the frame `d`. -/
def Face (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Prop :=
  (∀ x ∈ f, Lab Q m d x) ∧ ∀ x ∈ f, ∀ y ∈ f, x ≠ y → Rel Q d x y

theorem face_sub {d : Bool} {f g : Finset ((Q.B →₀ ℝ) × ℕ)} (h : Face Q m d g) (hs : f ⊆ g) : Face Q m d f :=
  ⟨fun x hx => h.1 x (hs hx), fun x hx y hy hne => h.2 x (hs hx) y (hs hy) hne⟩

theorem face_insert {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {x : (Q.B →₀ ℝ) × ℕ} (h : Face Q m d f) (hx : Lab Q m d x)
    (hr : ∀ y ∈ f, y ≠ x → Rel Q d x y) : Face Q m d (insert x f) := by
  refine ⟨fun y hy => ?_, fun y hy z hz hne => ?_⟩
  · rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · exact h.1 y hy
  · rcases Finset.mem_insert.1 hy with rfl | hy' <;> rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact (hne rfl).elim
    · exact hr z hz' hne.symm
    · exact rel_symm Q (hr y hy' hne)
    · exact h.2 y hy' z hz' hne

theorem mem_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab Q m d x) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) :
    H Q m d x ∈ f.image (H Q m d) ↔ x ∈ f := by
  refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
  obtain ⟨y, hy, he⟩ := Finset.mem_image.1 h
  exact H_inj Q m (hf y hy) hx he ▸ hy

theorem face_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab Q m d x) : Face Q m d f ↔ Face Q m (!d) (f.image (H Q m d)) := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨fun y hy => ?_, fun x' hx' y' hy' hne => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact H_mem Q m (hf x hx)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have hne' : x ≠ y := fun he => hne (he ▸ rfl)
      exact (H_rel Q m (hf x hx) (hf y hy) hne').1 (h x hx y hy hne')
  · rintro ⟨_, h⟩
    refine ⟨hf, fun x hx y hy hne => ?_⟩
    exact (H_rel Q m (hf x hx) (hf y hy) hne).2 (h _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) (H_ne Q m (hf x hx) (hf y hy) hne))

theorem card_H {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab Q m d x) : (f.image (H Q m d)).card = f.card :=
  Finset.card_image_of_injOn fun x hx y hy h => H_inj Q m (hf x hx) (hf y hy) h

theorem image_H_inj {d : Bool} {f g : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ x ∈ f, Lab Q m d x) (hg : ∀ x ∈ g, Lab Q m d x)
    (h : f.image (H Q m d) = g.image (H Q m d)) : f = g := by
  ext x
  constructor
  · intro hx
    exact (mem_H Q m hg (hf x hx)).1 (h ▸ Finset.mem_image_of_mem _ hx)
  · intro hx
    exact (mem_H Q m hf (hg x hx)).1 (h ▸ Finset.mem_image_of_mem _ hx)

theorem erase_H {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : ∀ x ∈ C, Lab Q m d x) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) :
    (C.image (H Q m d)).erase (H Q m d x) = (C.erase x).image (H Q m d) := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, z, hz, rfl⟩
    exact ⟨z, ⟨fun h => hne (h ▸ rfl), hz⟩, rfl⟩
  · rintro ⟨z, ⟨hne, hz⟩, rfl⟩
    exact ⟨H_ne Q m (hC z hz) (hC x hx) hne, z, hz, rfl⟩

/-- The vector of a coded label. -/
noncomputable def vec (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : Q.B →₀ ℝ := if 1 ≤ x.2 ∧ x.2 ≤ m then L Q d x.1 else -L Q d x.1

theorem vec_perp {d : Bool} (r : Q.B →₀ ℝ) (x : (Q.B →₀ ℝ) × ℕ) : bf Q r (vec Q m d x) = 0 ↔ bf Q r (L Q d x.1) = 0 := by
  unfold vec
  split
  · rfl
  · rw [bf_neg, neg_eq_zero]

theorem simple_vec {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (x : (Q.B →₀ ℝ) × ℕ) : bf Q (simpleRoot i) (vec Q m d x) = 0 ↔ x.1 i = 0 := by
  rw [vec_perp, L_pair, ite_eq_left hi]
  constructor <;> intro h <;> linarith

theorem vec_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) (g : Q.B →₀ ℝ) : bf Q g (vec Q m d (simpleRoot i, 0)) = g i / 2 := by
  unfold vec
  rw [ite_eq_right (by simp), bf_neg, L_simple, ite_eq_left hi, neg_neg]

theorem vec_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ m) (g : Q.B →₀ ℝ) :
    bf Q g (vec Q m d (simpleRoot j, c)) = g j / 2 := by
  unfold vec
  rw [ite_eq_left ⟨h1, h2⟩, L_simple, ite_eq_right hj]

theorem zero_lab {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : Lab Q m d (simpleRoot i, 0) := Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)

/-- If `α_i` (second class) is orthogonal to a face, `-α_i` can be added. -/
theorem add_zero {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : Face Q m d f)
    (h : ∀ y ∈ f, bf Q (simpleRoot i) (vec Q m d y) = 0) : Face Q m d (insert (simpleRoot i, 0) f) :=
  face_insert Q m hf (zero_lab Q m hi) fun y hy hne => (rel_zero Q m hi (hf.1 y hy) hne).2 ((simple_vec Q m hi y).1 (h y hy))

theorem zero_perp {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (h : (simpleRoot i, 0) ∈ C)
    {y : (Q.B →₀ ℝ) × ℕ} (hy : y ∈ C) (hne : y ≠ (simpleRoot i, 0)) : bf Q (simpleRoot i) (vec Q m d y) = 0 :=
  (simple_vec Q m hi y).2 ((rel_zero Q m hi (hC.1 y hy) hne).1 (hC.2 _ h y hy hne.symm))

/-- **THE TURN**: one involution `w` of `W` carries the vectors of a face to those of its half-step, up to signs; it keeps a positive root positive unless it is a simple root `α_i` of the second
class with `-α_i` not in the face. -/
theorem turn {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) : ∃ w : Q.G, (∀ x, grp Q w (grp Q w x) = x) ∧
    (∀ r, IsPosRoot Q r → (∀ i, Q.chi.colour i = d → r = simpleRoot i → (simpleRoot i, 0) ∈ C) → IsPosRoot Q (grp Q w r)) ∧
    (∀ x ∈ C, vec Q m (!d) (H Q m d x) = grp Q w (vec Q m d x) ∨ vec Q m (!d) (H Q m d x) = -grp Q w (vec Q m d x)) ∧
    (1 ≤ m → ∀ x ∈ C, x.2 ≠ 0 → (x.2 = m + 1 ∨ ¬ Fst Q d x.1) → vec Q m (!d) (H Q m d x) = grp Q w (vec Q m d x)) := by
  let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ (simpleRoot i, 0) ∉ C
  have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
  have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
  let w := I.noncommProd Q.cs.simple comm
  have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d I hI comm x
  have orth (i j : Q.B) (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j) : bf Q (simpleRoot i) (simpleRoot j) = 0 :=
    geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij ((hI i hi).trans (hI j hj).symm)
  have flip (x : Q.B →₀ ℝ) (j : Q.B) (hj : j ∈ I) : bf Q (grp Q w x) (simpleRoot j) = -bf Q x (simpleRoot j) := by
    rw [act, sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm Q _ (∑ i ∈ I, _), bf_sum, Finset.sum_eq_single j]
    · rw [smul_bf, show bf Q (simpleRoot j) (simpleRoot j) = 1 from geometricForm_simpleRoot_self _]
      ring
    · intro i hi hij
      rw [smul_bf, orth i j hi hj hij, mul_zero]
    · exact fun h => (h hj).elim
  have invol (x : Q.B →₀ ℝ) : grp Q w (grp Q w x) = x := by
    rw [act (grp Q w x), Finset.sum_congr rfl (fun j hj => by rw [flip x j hj]), act x]
    simp
  have fixL (y : Q.B →₀ ℝ) (h : ∀ i ∈ I, y i = 0) : grp Q w (L Q d y) = L Q d y := by
    rw [act, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [bf_comm, L_pair, ite_eq_left (hI i hi), h i hi]
    simp
  have fixFst {j : Q.B} (hj : Q.chi.colour j ≠ d) : grp Q w (L Q d (simpleRoot j)) = L Q d (simpleRoot j) :=
    fixL _ fun i hi => simple_ne Q fun he => hj (he ▸ hI i hi)
  have full {b : Q.B →₀ ℝ} {c : ℕ} (hb : (b, c) ∈ C) (hc : 1 ≤ c) : col Q d (L Q d b) = grp Q w (L Q d b) := by
    have hp : grp Q (Q.chi.prod d) (L Q d b) = L Q d b -
        ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q (L Q d b) (simpleRoot i)) • simpleRoot i :=
      U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
    change grp Q (Q.chi.prod d) (L Q d b) = _
    rw [hp, act]
    congr 1
    symm
    apply Finset.sum_subset
    · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
    · intro i hi hiI
      have hid := (Finset.mem_filter.1 hi).2
      have hif : (simpleRoot i, 0) ∈ C := by
        by_contra hn
        exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
      have h0 := (vec_perp Q m _ _).1 (zero_perp Q m hid hC hif hb (fun he => by have := congrArg Prod.snd he; dsimp only at this; omega))
      rw [bf_comm, h0]
      simp
  refine ⟨w, invol, ?_, ?_, ?_⟩
  · intro r hr h
    refine ⟨root_grp Q w hr.1, ?_⟩
    by_contra hneg
    obtain ⟨i, hi, he⟩ := U09b2Aux.product_cross Q d I hI comm r hr hneg
    exact (Finset.mem_filter.1 hi).2.2 (h i (hI i hi) he)
  · intro x hx
    rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · rw [H_zero]
      have hfix : grp Q w (L Q d (simpleRoot i)) = L Q d (simpleRoot i) :=
        fixL _ fun l hl => simple_ne Q fun he => (Finset.mem_filter.1 hl).2.2 (he ▸ hx)
      right
      unfold vec
      rw [ite_eq_right (by simp), ite_eq_right (by simp), map_neg, hfix, L_not]
    · rw [H_fst Q m hj h1]
      unfold vec
      rw [L_not]
      split <;> split <;> simp [map_neg, fixFst hj]
    · left
      rw [H_ord Q m hf h1]
      unfold vec
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩, L_col, full hx h1]
  · intro hm x hx h0 hord
    rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · exact (h0 rfl).elim
    · rcases hord with h | h
      · dsimp only at h
        subst h
        rw [H_fst Q m hj h1]
        unfold vec
        rw [Nat.add_sub_cancel, ite_eq_left ⟨hm, le_rfl⟩, ite_eq_right (by simp), L_not, map_neg, fixFst hj]
      · exact (h ⟨j, hj, rfl⟩).elim
    · rw [H_ord Q m hf h1]
      unfold vec
      rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h2⟩, L_col, full hx h1]

theorem biorth (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Face Q m d C → x ∈ C → pos Q d x = N →
    ∃ g ∈ roots Q.cs, (∀ y ∈ C, y ≠ x → bf Q g (vec Q m d y) = 0) ∧ bf Q g (vec Q m d x) ≠ 0 := by
  induction N with
  | zero =>
    intro d C x hC hx h0
    have h2 := (pos_zero Q m (hC.1 x hx)).1 h0
    rcases hC.1 x hx with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
    · omega
    · have he : x = (simpleRoot i, 0) := Prod.ext h h2
      subst he
      refine ⟨simpleRoot i, simpleRoot_mem_roots Q.cs i, fun y hy hne => zero_perp Q m hi hC hx hy hne, ?_⟩
      rw [vec_zero Q m hi, simple_self]
      norm_num
    · omega
  | succ N ih =>
    intro d C x hC hx hN
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1 x hx)).2 h; omega
    obtain ⟨w, invol, _, hpm, _⟩ := turn Q m hC
    obtain ⟨g, hg, h1, h2⟩ := ih (!d) _ (H Q m d x) ((face_H Q m hC.1).1 hC) (Finset.mem_image_of_mem _ hx) (by
      have := pos_H Q m (hC.1 x hx) h0; omega)
    have key (y) (hy : y ∈ C) : bf Q (grp Q w g) (vec Q m d y) = 0 ↔ bf Q g (vec Q m (!d) (H Q m d y)) = 0 := by
      have e : bf Q (grp Q w g) (vec Q m d y) = bf Q g (grp Q w (vec Q m d y)) := by rw [← bf_grp Q w g, invol]
      rw [e]
      rcases hpm y hy with h | h
      · rw [h]
      · rw [h, bf_neg, neg_eq_zero]
    refine ⟨grp Q w g, root_grp Q w hg, fun y hy hne => ?_, fun h => h2 ((key x hx).1 h)⟩
    exact (key y hy).2 (h1 _ (Finset.mem_image_of_mem _ hy) (H_ne Q m (hC.1 y hy) (hC.1 x hx) hne))

theorem wall {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) :
    ∃ g, IsPosRoot Q g ∧ (∀ y ∈ C, y ≠ x → bf Q g (vec Q m d y) = 0) ∧ bf Q g (vec Q m d x) ≠ 0 := by
  obtain ⟨g, hg, h1, h2⟩ := biorth Q m _ d C x hC hx rfl
  rcases sign_root Q hg with h | h
  · exact ⟨g, h, h1, h2⟩
  · exact ⟨-g, h, fun y hy hne => by rw [neg_bf, h1 y hy hne, neg_zero], by rwa [neg_bf, neg_ne_zero]⟩

/-- The values on the vectors of a face, as a linear map: it is onto. -/
noncomputable def ev (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : (Q.B →₀ ℝ) →ₗ[ℝ] (C → ℝ) :=
  LinearMap.pi fun y => (F16.CoxeterMatrix.geometricForm Q.M).flip (vec Q m d y)

theorem ev_apply (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (v : Q.B →₀ ℝ) (y : C) : ev Q m d C v y = bf Q v (vec Q m d y) := rfl

theorem ev_onto {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) : Function.Surjective (ev Q m d C) := by
  choose g _ h1 h2 using fun x : C => wall Q m hC x.2
  intro t
  refine ⟨∑ x : C, (t x / bf Q (g x) (vec Q m d x)) • g x, ?_⟩
  funext y
  rw [ev_apply, bf_sum, Finset.sum_eq_single y]
  · rw [smul_bf, div_mul_cancel₀ _ (h2 y)]
  · intro x _ hne
    rw [smul_bf, h1 x y y.2 (fun h => hne (Subtype.ext h.symm)), mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- A vector orthogonal to the vectors of a face with `n` labels is zero. -/
theorem perp_full {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (hc : C.card = Fintype.card Q.B) {v : Q.B →₀ ℝ}
    (h : ∀ y ∈ C, bf Q v (vec Q m d y) = 0) : v = 0 := by
  have hi : Function.Injective (ev Q m d C) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hc])).2 (ev_onto Q m hC)
  apply hi
  rw [map_zero]
  funext y
  exact h y y.2

/-- Expansion in wall roots. -/
theorem expand {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (hc : C.card = Fintype.card Q.B) (g : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ))
    (hg : ∀ x ∈ C, (∀ y ∈ C, y ≠ x → bf Q (g x) (vec Q m d y) = 0) ∧ bf Q (g x) (vec Q m d x) ≠ 0) (v : Q.B →₀ ℝ) :
    v = ∑ x ∈ C, (bf Q v (vec Q m d x) / bf Q (g x) (vec Q m d x)) • g x := by
  rw [← sub_eq_zero]
  refine perp_full Q m hC hc fun y hy => ?_
  rw [sub_eq_add_neg, bf_comm, bf_add, bf_neg, bf_comm, bf_comm Q _ (∑ x ∈ C, _), bf_sum, Finset.sum_eq_single y]
  · rw [smul_bf, div_mul_cancel₀ _ (hg y hy).2, add_neg_cancel]
  · intro x hx hne
    rw [smul_bf, (hg x hx).1 y hy (Ne.symm hne), mul_zero]
  · exact fun h => (h hy).elim

/-- The label `x` of `C` cannot be exchanged for a label of a smaller position. -/
def Min (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) : Prop :=
  ∀ l, Lab Q m d l → l ∉ C → pos Q d l < pos Q d x → ¬ Face Q m d (insert l (C.erase x))

theorem min_H {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) (h0 : x.2 ≠ 0) (h : Min Q m d C x) :
    Min Q m (!d) (C.image (H Q m d)) (H Q m d x) := by
  intro l' hl' hn hp hF
  obtain ⟨hl, he⟩ := Hi_spec Q m hl'
  generalize Hi Q m d l' = l at hl he
  subst he
  have hxp := pos_H Q m (hC.1 x hx) h0
  have hxl := pos_le Q m (hC.1 x hx)
  have hl0 : l.2 ≠ 0 := by
    intro h0
    have h2 : (H Q m d l).2 = m + 1 := by unfold H; rw [ite_eq_left h0]
    have := pos_last Q m hl' h2
    omega
  have hlp := pos_H Q m hl hl0
  refine h l hl (fun h => hn (Finset.mem_image_of_mem _ h)) (by omega) ?_
  rw [face_H Q m, Finset.image_insert, ← erase_H Q m hC.1 hx]
  · exact hF
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hl
    · exact hC.1 y (Finset.mem_of_mem_erase hy)

theorem sign (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) (g : Q.B →₀ ℝ), Face Q m d C → x ∈ C → pos Q d x = N →
    Min Q m d C x → IsPosRoot Q g → (∀ y ∈ C, y ≠ x → bf Q g (vec Q m d y) = 0) → bf Q g (vec Q m d x) ≠ 0 → 0 < bf Q g (vec Q m d x) := by
  induction N with
  | zero =>
    intro d C x g hC hx hN _ hg _ hne
    have h2 := (pos_zero Q m (hC.1 x hx)).1 hN
    rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;> dsimp only at h2
    · rw [vec_zero Q m hi] at hne ⊢
      have := hg.2 i
      exact lt_of_le_of_ne (by linarith) hne.symm
    · omega
    · omega
  | succ N ih =>
    intro d C x g hC hx hN hmin hg hperp hne
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1 x hx)).2 h; omega
    by_cases hord : x.2 = m + 1 ∨ ¬ Fst Q d x.1
    · obtain ⟨w, invol, hpos, hpm, hplus⟩ := turn Q m hC
      have hv := hplus hm x hx h0 hord
      have hw : IsPosRoot Q (grp Q w g) := by
        refine hpos g hg fun i hi he => ?_
        by_contra hn
        refine hmin _ (zero_lab Q m hi) hn ?_ (add_zero Q m hi (face_sub Q m hC (Finset.erase_subset _ _)) fun y hy => ?_)
        · rw [(pos_zero Q m (zero_lab Q m hi)).2 rfl]
          omega
        · rw [← he]
          exact hperp y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
      have e : bf Q (grp Q w g) (vec Q m (!d) (H Q m d x)) = bf Q g (vec Q m d x) := by rw [hv, bf_grp]
      rw [← e]
      refine ih (!d) _ _ (grp Q w g) ((face_H Q m hC.1).1 hC) (Finset.mem_image_of_mem _ hx) (by have := pos_H Q m (hC.1 x hx) h0; omega)
        (min_H Q m hC hx h0 hmin) hw ?_ (by rw [e]; exact hne)
      intro y' hy' hne'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have hz := hperp y hy (fun h => hne' (h ▸ rfl))
      rcases hpm y hy with h | h
      · rw [h, bf_grp, hz]
      · rw [h, bf_neg, bf_grp, hz, neg_zero]
    · push Not at hord
      obtain ⟨hlt, hf⟩ := hord
      rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hnf, h1, h2, rfl⟩
      · exact (h0 rfl).elim
      · dsimp only at hlt
        rw [vec_fst Q m hj h1 (by omega)] at hne ⊢
        have := hg.2 j
        exact lt_of_le_of_ne (by linarith) hne.symm
      · exact (hnf hf).elim

/-- **THE CLAIM**: if no label of `C - f` can be exchanged for a smaller one and `α_i` (second class) is orthogonal to the face `f`, then `-α_i` is in `C`. -/
theorem claim (hm : 1 ≤ m) {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (hc : C.card = Fintype.card Q.B)
    (hmin : ∀ x ∈ C, x ∉ f → Min Q m d C x) {i : Q.B} (hi : Q.chi.colour i = d) (hp : ∀ y ∈ f, bf Q (simpleRoot i) (vec Q m d y) = 0) :
    (simpleRoot i, 0) ∈ C := by
  by_contra hn
  choose! g h0 h1 h2 using fun x (hx : x ∈ C) => wall Q m hC hx
  have he := congrArg (fun v : Q.B →₀ ℝ => v i) (expand Q m hC hc g (fun x hx => ⟨h1 x hx, h2 x hx⟩) (simpleRoot i))
  rw [simple_self, Finsupp.finsetSum_apply] at he
  have hle : ∑ x ∈ C, ((bf Q (simpleRoot i) (vec Q m d x) / bf Q (g x) (vec Q m d x)) • g x) i ≤ 0 := by
    refine Finset.sum_nonpos fun x hx => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ ((h0 x hx).2 i)
    by_cases hxf : x ∈ f
    · rw [hp x hxf, zero_div]
    · refine div_nonpos_of_nonpos_of_nonneg ?_ (sign Q m hm _ d C x (g x) hC hx rfl (hmin x hx hxf) (h0 x hx) (h1 x hx) (h2 x hx)).le
      have hxi := (lab_pos Q m (hC.1 x hx)).2 i
      by_cases hmid : 1 ≤ x.2 ∧ x.2 ≤ m
      · unfold vec
        rw [ite_eq_left hmid, L_pair, ite_eq_left hi]
        linarith
      · refine ((simple_vec Q m hi x).2 ?_).le
        rcases hC.1 x hx with ⟨_, h⟩ | ⟨h, k, hk, hx1⟩ | ⟨h, k, hk, hx1⟩
        · exact (hmid h).elim
        · rw [hx1]
          refine simple_ne Q fun hki => hn ?_
          rw [← hki, ← hx1, ← h]
          exact hx
        · rw [hx1]
          exact simple_ne Q fun hki => hk (hki ▸ hi)
  linarith

end Key

end P1MK

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Wall

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The simple roots of the positive roots orthogonal to the vectors of `f`. -/
noncomputable def Pif (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Set (Q.B →₀ ℝ) := Smp Q (PS Q 1 (RP Q (vec Q m d '' (↑f : Set _))))

theorem mem_ps {X : Set (Q.B →₀ ℝ)} {r : Q.B →₀ ℝ} : r ∈ PS Q 1 (RP Q X) ↔ IsPosRoot Q r ∧ ∀ x ∈ X, bf Q r x = 0 := by
  change (r ∈ roots Q.cs ∧ _) ∧ IsPosRoot Q (grp Q (1 : Q.G)⁻¹ r) ↔ _
  rw [inv_one, U09b3Aux.one_apply]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩

theorem pif_pos {d : Bool} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {s : Q.B →₀ ℝ} (h : s ∈ Pif Q m d f) : IsPosRoot Q s ∧ ∀ y ∈ f, bf Q s (vec Q m d y) = 0 := by
  have := (mem_ps Q).1 h.1
  exact ⟨this.1, fun y hy => this.2 _ ⟨y, hy, rfl⟩⟩

/-- The roots of `Pif` other than `α_i` have no `α_i`-coefficient when `-α_i` (position `0`) is a label of a facet over `f`, outside `f`. -/
theorem dzer {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C) {i : Q.B} (hi : Q.chi.colour i = d)
    (hv : (simpleRoot i, 0) ∈ C) (hvf : (simpleRoot i, 0) ∉ f) {s : Q.B →₀ ℝ} (hs : s ∈ Pif Q m d f) (hne : s ≠ simpleRoot i) : s i = 0 := by
  by_contra hsi
  set X := vec Q m d '' (↑f : Set ((Q.B →₀ ℝ) × ℕ)) with hX
  have hcut := DSYS.unitProof_DSYS.2.1 Q X 1 (vec Q m d (simpleRoot i, 0)) (fun a ha => by
    rw [vec_zero Q m hi]
    have := (pif_pos Q m (d := d) (f := f) ha).1.2 i
    linarith)
  have hai : simpleRoot i ∈ Pif Q m d f := by
    refine HXDZERAux.simple_mem DSYS.unitProof_DSYS.2.2.1 Q _ i ⟨simpleRoot_mem_roots Q.cs i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact zero_perp Q m hi hC hv (hf hy) (fun h => hvf (h ▸ hy))
  obtain ⟨u, _, hu⟩ := (DSYS.unitProof_DSYS.2.2.2.1 Q X 1).1 (fun z => if z = s then (1 : ℝ) else 0)
  have hu0 (a) (ha : a ∈ Pif Q m d f) (has : a ≠ s) : bf Q a u = 0 := by rw [hu a ha, ite_eq_right has]
  have hus : bf Q s u = 1 := by rw [hu s hs, ite_eq_left rfl]
  choose! g h0 h1 h2 using fun x (hx : x ∈ C) => wall Q m hC hx
  have hex := expand Q m hC hc (fun x => if x = (simpleRoot i, 0) then simpleRoot i else g x) (fun x hx => by
    by_cases hxv : x = (simpleRoot i, 0)
    · subst hxv
      rw [ite_eq_left rfl]
      refine ⟨fun y hy hy' => zero_perp Q m hi hC hv hy hy', ?_⟩
      rw [vec_zero Q m hi, simple_self]
      norm_num
    · rw [ite_eq_right hxv]
      exact ⟨h1 x hx, h2 x hx⟩) s
  have hz : bf Q s u = 0 := by
    rw [hex, bf_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [smul_bf]
    by_cases hxv : x = (simpleRoot i, 0)
    · rw [ite_eq_left hxv, hu0 _ hai hne.symm, mul_zero]
    rw [ite_eq_right hxv]
    by_cases hxf : x ∈ f
    · rw [(pif_pos Q m hs).2 x hxf, zero_div, zero_mul]
    · refine mul_eq_zero_of_right _ ?_
      obtain ⟨t, I0, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (insert (vec Q m d (simpleRoot i, 0)) X) 1
      obtain ⟨c, _, he⟩ := hexp (g x) ((mem_ps Q).2 ⟨h0 x hx, by
        rintro _ (rfl | ⟨y, hy, rfl⟩)
        · exact h1 x hx _ hv (Ne.symm hxv)
        · exact h1 x hx y (hf hy) (fun h => hxf (h ▸ hy))⟩)
      rw [he, bf_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [smul_bf]
      refine mul_eq_zero_of_right _ ?_
      have hk' : grp Q t (simpleRoot k) ∈ Smp Q (PS Q 1 (RP Q (insert (vec Q m d (simpleRoot i, 0)) X))) := by
        rw [hI]
        exact ⟨k, hk, rfl⟩
      rw [hcut] at hk'
      refine hu0 _ hk'.1 fun hks => hsi ?_
      have := hk'.2
      rw [hks, vec_zero Q m hi] at this
      linarith
  linarith

/-- **THE WALLS**: if no label of `C - f` can be exchanged for a smaller one, every positive root orthogonal to `f` is nonnegative on the vectors of `C`. -/
theorem wall_pos (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ) (r : Q.B →₀ ℝ), Face Q m d C → C.card = Fintype.card Q.B → f ⊆ C →
    (∀ y ∈ C, y ∉ f → Min Q m d C y) → x ∈ C → x ∉ f → pos Q d x = N → IsPosRoot Q r → (∀ y ∈ f, bf Q r (vec Q m d y) = 0) → 0 ≤ bf Q r (vec Q m d x) := by
  induction N with
  | zero =>
    intro d C f x r hC _ _ _ hx _ hN hr _
    have h2 := (pos_zero Q m (hC.1 x hx)).1 hN
    rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩ <;> dsimp only at h2
    · rw [vec_zero Q m hi]
      have := hr.2 i
      linarith
    · omega
    · omega
  | succ N ih =>
    intro d C f x r hC hc hf hmin hx hxf hN hr hperp
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m (hC.1 x hx)).2 h; omega
    by_cases hord : x.2 = m + 1 ∨ ¬ Fst Q d x.1
    · have key : ∀ s ∈ Pif Q m d f, 0 ≤ bf Q s (vec Q m d x) := by
        intro s hs
        obtain ⟨hsp, hsf⟩ := pif_pos Q m hs
        by_cases hex : ∃ i, Q.chi.colour i = d ∧ (simpleRoot i, 0) ∈ C ∧ (simpleRoot i, 0) ∉ f ∧ s i ≠ 0
        · obtain ⟨i, hi, hv, hvf, hsi⟩ := hex
          have hse : s = simpleRoot i := by
            by_contra hne
            exact hsi (dzer Q m hC hc hf hi hv hvf hs hne)
          rw [hse]
          exact (zero_perp Q m hi hC hv hx (fun h => h0 (h ▸ rfl))).ge
        · push Not at hex
          obtain ⟨w, invol, hpos, hpm, hplus⟩ := turn Q m hC
          set f1 := C.filter fun y => y ∈ f ∨ y.2 = 0 with hf1
          have hf1C : f1 ⊆ C := Finset.filter_subset _ _
          have hs1 : ∀ y ∈ f1, bf Q s (vec Q m d y) = 0 := by
            intro y hy
            obtain ⟨hyC, hy'⟩ := Finset.mem_filter.1 hy
            by_cases hyf : y ∈ f
            · exact hsf y hyf
            have hy0 := hy'.resolve_left hyf
            rcases hC.1 y hyC with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
            · omega
            · have he : y = (simpleRoot i, 0) := Prod.ext h hy0
              subst he
              rw [vec_zero Q m hi, hex i hi hyC hyf, zero_div]
            · omega
          have hw : IsPosRoot Q (grp Q w s) := by
            refine hpos s hsp fun i hi he => claim Q m hm hC hc hmin hi fun y hy => ?_
            rw [← he]
            exact hsf y hy
          have e : bf Q (grp Q w s) (vec Q m (!d) (H Q m d x)) = bf Q s (vec Q m d x) := by rw [hplus hm x hx h0 hord, bf_grp]
          rw [← e]
          have hf1l : ∀ y ∈ f1, Lab Q m d y := fun y hy => hC.1 y (hf1C hy)
          have hx1 : x ∉ f1 := fun h => by
            rcases (Finset.mem_filter.1 h).2 with h | h
            · exact hxf h
            · exact h0 h
          refine ih (!d) (C.image (H Q m d)) (f1.image (H Q m d)) _ _ ((face_H Q m hC.1).1 hC) ((card_H Q m hC.1).trans hc) (Finset.image_subset_image hf1C) ?_
            (Finset.mem_image_of_mem _ hx) (fun h => hx1 ((mem_H Q m hf1l (hC.1 x hx)).1 h)) (by have := pos_H Q m (hC.1 x hx) h0; omega) hw ?_
          · intro y' hy' hyf
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
            have hy1 : y ∉ f1 := fun h => hyf (Finset.mem_image_of_mem _ h)
            have hyn : ¬ (y ∈ f ∨ y.2 = 0) := fun h => hy1 (Finset.mem_filter.2 ⟨hy, h⟩)
            push Not at hyn
            exact min_H Q m hC hy hyn.2 (hmin y hy hyn.1)
          · intro y' hy'
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
            rcases hpm y (hf1C hy) with h | h
            · rw [h, bf_grp, hs1 y hy]
            · rw [h, bf_neg, bf_grp, hs1 y hy, neg_zero]
      obtain ⟨t, I0, hI, hexp⟩ := DSYS.unitProof_DSYS.1 Q (vec Q m d '' (↑f : Set _)) 1
      obtain ⟨c, hcn, he⟩ := hexp r ((mem_ps Q).2 ⟨hr, by rintro _ ⟨y, hy, rfl⟩; exact hperp y hy⟩)
      rw [he, bf_sum]
      refine Finset.sum_nonneg fun k hk => ?_
      rw [smul_bf]
      refine mul_nonneg (hcn k) (key _ ?_)
      change _ ∈ Smp Q _
      rw [hI]
      exact ⟨k, hk, rfl⟩
    · push Not at hord
      obtain ⟨hlt, hf'⟩ := hord
      rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hnf, h1, h2, rfl⟩
      · exact (h0 rfl).elim
      · dsimp only at hlt
        rw [vec_fst Q m hj h1 (by omega)]
        have := hr.2 j
        linarith
      · exact (hnf hf').elim

/-- Over a face there is only one facet in which no label outside the face can be exchanged for a smaller one. -/
theorem uniq (hm : 1 ≤ m) (N : ℕ) : ∀ (d : Bool) (C D f : Finset ((Q.B →₀ ℝ) × ℕ)), Face Q m d C → C.card = Fintype.card Q.B → Face Q m d D → D.card = Fintype.card Q.B →
    f ⊆ C → f ⊆ D → (∀ y ∈ C, y ∉ f → Min Q m d C y) → (∀ y ∈ D, y ∉ f → Min Q m d D y) → (∀ y ∈ C, y ∉ f → pos Q d y < N) → C = D := by
  induction N with
  | zero =>
    intro d C D f hC hc hD hd hfC hfD _ _ hN
    have hCf : C ⊆ f := fun y hy => by
      by_contra h
      exact absurd (hN y hy h) (Nat.not_lt_zero _)
    exact Finset.eq_of_subset_of_card_le (hCf.trans hfD) (by omega)
  | succ N ih =>
    intro d C D f hC hc hD hd hfC hfD hmC hmD hN
    have zero {A A' : Finset ((Q.B →₀ ℝ) × ℕ)} (hA : Face Q m d A) (hA' : Face Q m d A') (hc' : A'.card = Fintype.card Q.B) (hfA : f ⊆ A) (hfA' : f ⊆ A')
        (hm' : ∀ y ∈ A', y ∉ f → Min Q m d A' y) (y) (hy : y ∈ A) (hy0 : y.2 = 0) : y ∈ A' := by
      by_cases hyf : y ∈ f
      · exact hfA' hyf
      rcases hA.1 y hy with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
      · omega
      · have he : y = (simpleRoot i, 0) := Prod.ext h hy0
        subst he
        exact claim Q m hm hA' hc' hm' hi fun z hz => zero_perp Q m hi hA hy (hfA hz) fun h => hyf (h ▸ hz)
      · omega
    set f1 := C.filter fun y => y ∈ f ∨ y.2 = 0 with hf1
    have hf1C : f1 ⊆ C := Finset.filter_subset _ _
    have hf1D : f1 ⊆ D := by
      intro y hy
      obtain ⟨hyC, h | h⟩ := Finset.mem_filter.1 hy
      · exact hfD h
      · exact zero hC hD hd hfC hfD hmD y hyC h
    have step {A : Finset ((Q.B →₀ ℝ) × ℕ)} (hA : Face Q m d A) (hmA : ∀ y ∈ A, y ∉ f → Min Q m d A y) (hz : ∀ y ∈ A, y.2 = 0 → y ∈ f1) :
        ∀ y' ∈ A.image (H Q m d), y' ∉ f1.image (H Q m d) → ∃ y ∈ A, y ∉ f ∧ y.2 ≠ 0 ∧ y' = H Q m d y := by
      intro y' hy' hn
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      have hy1 : y ∉ f1 := fun h => hn (Finset.mem_image_of_mem _ h)
      exact ⟨y, hy, fun h => hy1 (Finset.mem_filter.2 ⟨hfC h, Or.inl h⟩), fun h => hy1 (hz y hy h), rfl⟩
    have hzC : ∀ y ∈ C, y.2 = 0 → y ∈ f1 := fun y hy h => Finset.mem_filter.2 ⟨hy, Or.inr h⟩
    have hzD : ∀ y ∈ D, y.2 = 0 → y ∈ f1 := fun y hy h => Finset.mem_filter.2 ⟨zero hD hC hc hfD hfC hmC y hy h, Or.inr h⟩
    refine image_H_inj Q m hC.1 hD.1 (ih (!d) _ _ (f1.image (H Q m d)) ((face_H Q m hC.1).1 hC) ((card_H Q m hC.1).trans hc) ((face_H Q m hD.1).1 hD)
      ((card_H Q m hD.1).trans hd) (Finset.image_subset_image hf1C) (Finset.image_subset_image hf1D) ?_ ?_ ?_)
    · intro y' hy' hn
      obtain ⟨y, hy, hyf, hy0, rfl⟩ := step hC hmC hzC y' hy' hn
      exact min_H Q m hC hy hy0 (hmC y hy hyf)
    · intro y' hy' hn
      obtain ⟨y, hy, hyf, hy0, rfl⟩ := step hD hmD hzD y' hy' hn
      exact min_H Q m hD hy hy0 (hmD y hy hyf)
    · intro y' hy' hn
      obtain ⟨y, hy, hyf, hy0, rfl⟩ := step hC hmC hzC y' hy' hn
      have h1 := pos_H Q m (hC.1 y hy) hy0
      have h2 := hN y hy hyf
      omega

/-- The key of a facet: the sum of the positions of its labels. -/
noncomputable def key (d : Bool) (C : Finset ((Q.B →₀ ℝ) × ℕ)) : ℕ := ∑ x ∈ C, pos Q d x

/-- An exchange for a smaller label gives a facet with a smaller key. -/
theorem exchange {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hc : C.card = Fintype.card Q.B) {x l : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C) (hl : l ∉ C) (hp : pos Q d l < pos Q d x) :
    (insert l (C.erase x)).card = Fintype.card Q.B ∧ key Q d (insert l (C.erase x)) < key Q d C := by
  have hn : l ∉ C.erase x := fun h => hl (Finset.mem_of_mem_erase h)
  refine ⟨?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hx, hc]
  · unfold key
    rw [Finset.sum_insert hn, ← Finset.add_sum_erase C _ hx]
    omega

theorem min_of_key {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hc : C.card = Fintype.card Q.B) {x : (Q.B →₀ ℝ) × ℕ} (hx : x ∈ C)
    (h : ∀ C', Face Q m d C' → C'.card = Fintype.card Q.B → C.erase x ⊆ C' → key Q d C ≤ key Q d C') : Min Q m d C x := by
  intro l _ hl hp hF
  obtain ⟨h1, h2⟩ := exchange Q hc hx hl hp
  exact absurd h2 (not_lt.2 (h _ hF h1 (Finset.subset_insert _ _)))

/-- A face that lies in a facet lies in a facet with the least key. -/
theorem least {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C) :
    ∃ D, Face Q m d D ∧ D.card = Fintype.card Q.B ∧ f ⊆ D ∧ (∀ D', Face Q m d D' → D'.card = Fintype.card Q.B → f ⊆ D' → key Q d D ≤ key Q d D') ∧
      ∀ x ∈ D, x ∉ f → Min Q m d D x := by
  have hex : ∃ n, ∃ D, Face Q m d D ∧ D.card = Fintype.card Q.B ∧ f ⊆ D ∧ key Q d D = n := ⟨_, C, hC, hc, hf, rfl⟩
  obtain ⟨D, h1, h2, h3, h4⟩ := Nat.find_spec hex
  have hle (D') (hD' : Face Q m d D') (hd' : D'.card = Fintype.card Q.B) (hf' : f ⊆ D') : key Q d D ≤ key Q d D' := by
    rw [h4]
    exact Nat.find_min' hex ⟨D', hD', hd', hf', rfl⟩
  refine ⟨D, h1, h2, h3, hle, fun x hx hxf => min_of_key Q m h2 hx fun C' hC' hc' hsub => hle C' hC' hc' fun y hy => ?_⟩
  exact hsub (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hy), h3 hy⟩)

/-- The negative simple roots are a facet. -/
theorem negs (d : Bool) : ∃ C, Face Q m d C ∧ C.card = Fintype.card Q.B := by
  refine ⟨Finset.univ.image fun i : Q.B => if Q.chi.colour i = d then ((simpleRoot i : Q.B →₀ ℝ), 0) else (simpleRoot i, m + 1), ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    by_cases hi : Q.chi.colour i = d
    · rw [ite_eq_left hi]
      exact zero_lab Q m hi
    · rw [ite_eq_right hi]
      exact Or.inr (Or.inr ⟨rfl, i, hi, rfl⟩)
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hy
    have hik : k ≠ i := fun h => hne (by rw [h])
    have hl : Lab Q m d (if Q.chi.colour k = d then ((simpleRoot k : Q.B →₀ ℝ), 0) else (simpleRoot k, m + 1)) := by
      split
      · exact zero_lab Q m ‹_›
      · exact Or.inr (Or.inr ⟨rfl, k, ‹_›, rfl⟩)
    have hz : (if Q.chi.colour k = d then ((simpleRoot k : Q.B →₀ ℝ), 0) else (simpleRoot k, m + 1)).1 i = 0 := by
      split <;> exact simple_ne Q hik
    by_cases hi : Q.chi.colour i = d
    · rw [ite_eq_left hi] at hne ⊢
      exact (rel_zero Q m hi hl hne.symm).2 hz
    · rw [ite_eq_right hi] at hne ⊢
      exact (rel_last Q m hi hl hne.symm).2 hz
  · rw [Finset.card_image_of_injective, Finset.card_univ]
    intro i k h
    have h1 := congrArg Prod.fst h
    dsimp only at h1
    split at h1 <;> split at h1 <;> exact simple_inj Q h1

/-- **PURITY**: every face lies in a face with `n` labels. -/
theorem pure (hm : 1 ≤ m) (k : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)), Face Q m d f → f.card = k → ∃ C, Face Q m d C ∧ C.card = Fintype.card Q.B ∧ f ⊆ C := by
  induction k with
  | zero =>
    intro d f _ hk
    obtain ⟨C, h1, h2⟩ := negs Q m d
    rw [Finset.card_eq_zero.1 hk]
    exact ⟨C, h1, h2, Finset.empty_subset _⟩
  | succ k ih =>
    have main (N : ℕ) : ∀ (d : Bool) (f : Finset ((Q.B →₀ ℝ) × ℕ)) (x : (Q.B →₀ ℝ) × ℕ), Face Q m d f → f.card = k + 1 → x ∈ f → pos Q d x = N →
        ∃ C, Face Q m d C ∧ C.card = Fintype.card Q.B ∧ f ⊆ C := by
      induction N with
      | zero =>
        intro d f x hf hk hx hN
        have h2 := (pos_zero Q m (hf.1 x hx)).1 hN
        have hcard : (f.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hk, Nat.add_sub_cancel]
        obtain ⟨C0, hC0, hc0, hs0⟩ := ih d (f.erase x) (face_sub Q m hf (Finset.erase_subset _ _)) hcard
        obtain ⟨C, hC, hc, hs, _, hmin⟩ := least Q m hC0 hc0 hs0
        refine ⟨C, hC, hc, ?_⟩
        have hxC : x ∈ C := by
          rcases hf.1 x hx with ⟨_, h, _⟩ | ⟨_, i, hi, h⟩ | ⟨h, _⟩
          · omega
          · have he : x = (simpleRoot i, 0) := Prod.ext h h2
            subst he
            exact claim Q m hm hC hc hmin hi fun y hy => zero_perp Q m hi hf hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
          · omega
        intro y hy
        by_cases hyx : y = x
        · exact hyx ▸ hxC
        · exact hs (Finset.mem_erase.2 ⟨hyx, hy⟩)
      | succ N ihN =>
        intro d f x hf hk hx hN
        have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m (hf.1 x hx)).2 h; omega
        obtain ⟨C, hC, hc, hs⟩ := ihN (!d) (f.image (H Q m d)) (H Q m d x) ((face_H Q m hf.1).1 hf) ((card_H Q m hf.1).trans hk) (Finset.mem_image_of_mem _ hx)
          (by have := pos_H Q m (hf.1 x hx) h0; omega)
        have hl : ∀ y ∈ C.image (Hi Q m d), Lab Q m d y := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
          exact (Hi_spec Q m (hC.1 z hz)).1
        have he : (C.image (Hi Q m d)).image (H Q m d) = C := by
          rw [Finset.image_image]
          conv_rhs => rw [← Finset.image_id (s := C)]
          exact Finset.image_congr fun z hz => (Hi_spec Q m (hC.1 z hz)).2
        refine ⟨C.image (Hi Q m d), (face_H Q m hl).2 (by rw [he]; exact hC), ?_, ?_⟩
        · rw [← card_H Q m hl, he, hc]
        · intro y hy
          exact Finset.mem_image.2 ⟨H Q m d y, hs (Finset.mem_image_of_mem _ hy), Hi_H Q m (hf.1 y hy)⟩
    intro d f hf hk
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < f.card by omega)
    exact main _ d f x hf hk hx rfl

/-- **THE KEY LEMMA**: a facet in which no label outside `f` can be exchanged for a smaller one has the strictly least key among the facets over `f`, and every positive root orthogonal to `f` is a
nonnegative combination of its wall roots outside `f`. -/
theorem key_lemma (hm : 1 ≤ m) {d : Bool} {C f : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) (hc : C.card = Fintype.card Q.B) (hf : f ⊆ C)
    (hmin : ∀ x ∈ C, x ∉ f → Min Q m d C x) :
    (∀ D, Face Q m d D → D.card = Fintype.card Q.B → f ⊆ D → D ≠ C → key Q d C < key Q d D) ∧
    ∀ r, IsPosRoot Q r → (∀ y ∈ f, bf Q r (vec Q m d y) = 0) → ∃ (c : (Q.B →₀ ℝ) × ℕ → ℝ) (g : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)),
      (∀ x ∈ C, x ∉ f → 0 ≤ c x ∧ IsPosRoot Q (g x) ∧ ∀ y ∈ C, y ≠ x → bf Q (g x) (vec Q m d y) = 0) ∧ r = ∑ x ∈ C.filter (fun x => x ∉ f), c x • g x := by
  refine ⟨fun D hD hd hfD hne => ?_, fun r hr hp => ?_⟩
  · obtain ⟨A, hA, ha, hfA, hle, hminA⟩ := least Q m hC hc hf
    have hAC : A = C := uniq Q m hm _ d A C f hA ha hC hc hfA hf hminA hmin (fun y hy _ => Nat.lt_succ_of_le (pos_le Q m (hA.1 y hy)))
    subst hAC
    refine lt_of_le_of_ne (hle D hD hd hfD) fun he => hne ?_
    refine uniq Q m hm _ d D A f hD hd hA ha hfD hfA (fun x hx hxf => min_of_key Q m hd hx fun C' hC' hc' hsub => ?_) hminA
      (fun y hy _ => Nat.lt_succ_of_le (pos_le Q m (hD.1 y hy)))
    rw [← he]
    exact hle C' hC' hc' fun y hy => hsub (Finset.mem_erase.2 ⟨fun h => hxf (h ▸ hy), hfD hy⟩)
  · choose! g h0 h1 h2 using fun x (hx : x ∈ C) => wall Q m hC hx
    refine ⟨fun x => bf Q r (vec Q m d x) / bf Q (g x) (vec Q m d x), g, fun x hx hxf => ⟨?_, h0 x hx, h1 x hx⟩, ?_⟩
    · exact div_nonneg (wall_pos Q m hm _ d C f x r hC hc hf hmin hx hxf rfl hr hp) (sign Q m hm _ d C x (g x) hC hx rfl (hmin x hx hxf) (h0 x hx) (h1 x hx) (h2 x hx)).le
    · refine (expand Q m hC hc g (fun x hx => ⟨h1 x hx, h2 x hx⟩) r).trans ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      split
      · rfl
      · rename_i h
        rw [hp x (not_not.1 h), zero_div, zero_smul]

end Wall

end P1MK

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Sheets

/-- A finite family of sets with `m` elements, with a key in a linear order and restriction sets, gives an interval shelling: (a) a subset that does not contain the restriction
set lies in a set with a smaller key; (b) a subset that contains it lies only in sets with a larger key. Equal keys may come in any order. -/
theorem shell_of_key {V : Type*} [LinearOrder V] {ι L : Type*} [Fintype ι] [LinearOrder L] (K : Finset (Finset V)) (hK : IsComplex K) (m : ℕ)
    (F R : ι → Finset V) (key : ι → L) (hm : ∀ i, (F i).card = m) (hF : ∀ i, F i ∈ K) (hR : ∀ i, R i ⊆ F i) (cov : ∀ s ∈ K, ∃ i, s ⊆ F i)
    (ha : ∀ i s, s ⊆ F i → ¬ R i ⊆ s → ∃ j, key j < key i ∧ s ⊆ F j)
    (hb : ∀ i s, s ⊆ F i → R i ⊆ s → ∀ j, s ⊆ F j → j = i ∨ key i < key j) : IvShell K m := by
  classical
  let e0 := (Fintype.equivFin ι).symm
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (key ∘ e0)).trans e0
  have mono : Monotone (key ∘ e) := Tuple.monotone_sort (key ∘ e0)
  refine ⟨Fintype.card ι, fun n => if h : n < Fintype.card ι then F (e ⟨n, h⟩) else ∅, fun n => if h : n < Fintype.card ι then R (e ⟨n, h⟩) else ∅, ?_, ?_⟩
  · intro n hn
    simp only [hn, dite_true]
    refine ⟨hm _, hR _, fun s hs => ⟨?_, ?_⟩⟩
    · rintro ⟨_, hnew⟩
      by_contra hr
      obtain ⟨j, hj, hsj⟩ := ha _ s hs hr
      have hlt : (e.symm j) < ⟨n, hn⟩ := by
        by_contra! hle
        have := mono hle
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
        exact absurd hj (not_lt.2 this)
      refine hnew (e.symm j).1 hlt ?_
      simp only [(e.symm j).2, dite_true, Fin.eta, Equiv.apply_symm_apply]
      exact hsj
    · intro hr
      refine ⟨hK.2 _ (hF _) _ hs, fun j hj hsj => ?_⟩
      have hjn := hj.trans hn
      simp only [hjn, dite_true] at hsj
      rcases hb _ s hs hr _ hsj with h | h
      · have := congrArg Fin.val (e.injective h)
        simp only at this
        omega
      · exact absurd h (not_lt.2 (mono (show (⟨j, hjn⟩ : Fin _) ≤ ⟨n, hn⟩ from hj.le)))
  · intro s hs
    obtain ⟨i, hi⟩ := cov s hs
    refine ⟨(e.symm i).1, (e.symm i).2, ?_⟩
    simp only [(e.symm i).2, dite_true, Fin.eta, Equiv.apply_symm_apply]
    exact hi

variable (Q : CoxFactor)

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

open Classical in
/-- The face `{(β, k, z y_(β, k)) : (β, k) ∈ f}`. -/
noncomputable def sheetFace (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (z : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : Finset (FussVtx Q.B) :=
  f.image fun a => ⟨a.1, a.2, grp Q z (y a)⟩

theorem mem_sheet {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {z : Q.G} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {v : FussVtx Q.B} :
    v ∈ sheetFace Q y z f ↔ (v.root, v.colour) ∈ f ∧ v.pt = grp Q z (y (v.root, v.colour)) := by
  classical
  unfold sheetFace
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, by cases v; simp_all⟩

theorem sheet_sub {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {z z' : Q.G} {f f' : Finset ((Q.B →₀ ℝ) × ℕ)} :
    sheetFace Q y z f ⊆ sheetFace Q y z' f' ↔ f ⊆ f' ∧ ∀ a ∈ f, grp Q z (y a) = grp Q z' (y a) := by
  constructor
  · intro h
    have h' (a) (ha : a ∈ f) := (mem_sheet Q).1 (h ((mem_sheet Q (v := ⟨a.1, a.2, grp Q z (y a)⟩)).2 ⟨ha, rfl⟩))
    exact ⟨fun a ha => (h' a ha).1, fun a ha => (h' a ha).2⟩
  · rintro ⟨h1, h2⟩ v hv
    rw [mem_sheet] at hv ⊢
    exact ⟨h1 hv.1, hv.2.trans (h2 _ hv.1)⟩

theorem sheet_card (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (z : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) : (sheetFace Q y z f).card = f.card := by
  classical
  exact Finset.card_image_of_injective _ fun a b h => Prod.ext (congrArg FussVtx.root h) (congrArg FussVtx.colour h)

/-- Every subset of a sheet face is the sheet face of its labels. -/
theorem sheet_of_sub {y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)} {z : Q.G} {f : Finset ((Q.B →₀ ℝ) × ℕ)} {s : Finset (FussVtx Q.B)} (h : s ⊆ sheetFace Q y z f) :
    ∃ t ⊆ f, s = sheetFace Q y z t := by
  classical
  refine ⟨s.image fun v => (v.root, v.colour), ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact ((mem_sheet Q).1 (h hv)).1
  · ext v
    rw [mem_sheet, Finset.mem_image]
    constructor
    · exact fun hv => ⟨⟨v, hv, rfl⟩, ((mem_sheet Q).1 (h hv)).2⟩
    · rintro ⟨⟨u, hu, he⟩, hp⟩
      have hu2 := ((mem_sheet Q).1 (h hu)).2
      have : u = v := by
        cases u; cases v
        simp_all
      exact this ▸ hu

open Classical in
/-- What the sheets need from a complex `G` of label sets with vectors `y`: `G` is a complex, its faces lie in faces with `n` labels, and a key on these such that a facet `C` whose ridges `C - x`,
`x ∉ f`, lie in no facet of smaller key has the strictly least key over `f`, and the positive roots orthogonal to `f` are nonnegative combinations of positive roots orthogonal to the `C - x`. -/
def KeySys (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) : Prop :=
  ∅ ∈ G ∧ (∀ s ∈ G, ∀ t, t ⊆ s → t ∈ G) ∧ (∀ f ∈ G, ∃ C ∈ G, C.card = Fintype.card Q.B ∧ f ⊆ C) ∧
    ∃ ky : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ, ∀ C ∈ G, C.card = Fintype.card Q.B → ∀ f, f ⊆ C →
      (∀ x ∈ C, x ∉ f → ∀ C' ∈ G, C'.card = Fintype.card Q.B → C.erase x ⊆ C' → ky C ≤ ky C') →
      (∀ D ∈ G, D.card = Fintype.card Q.B → f ⊆ D → D ≠ C → ky C < ky D) ∧
      ∀ r, IsPosRoot Q r → (∀ a ∈ f, bf Q r (y a) = 0) → ∃ (c : (Q.B →₀ ℝ) × ℕ → ℝ) (g : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)),
        (∀ x ∈ C, x ∉ f → 0 ≤ c x ∧ IsPosRoot Q (g x) ∧ ∀ a ∈ C, a ≠ x → bf Q (g x) (y a) = 0) ∧ r = ∑ x ∈ C.filter (fun x => x ∉ f), c x • g x

/-- **THE SHEETS**: the faces `{(β, k, z y_(β, k)) : (β, k) ∈ f}`, `f ∈ G`, `z ∈ W`, have an interval shelling by facets with `n` vertices: by the length of `z`, then by the key of `C`. -/
theorem sheets (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (hS : KeySys Q G y)
    (K : Finset (Finset (FussVtx Q.B))) (hK : ∀ s, s ∈ K ↔ ∃ f ∈ G, ∃ z, s = sheetFace Q y z f) :
    IsComplex K ∧ IvShell K (Fintype.card Q.B) := by
  classical
  let : Fintype Q.G := Fintype.ofFinite Q.G
  obtain ⟨hG0, hG, hpure, ky, hkey⟩ := hS
  have hcx : IsComplex K := by
    refine ⟨(hK _).2 ⟨∅, hG0, 1, by simp [sheetFace]⟩, fun s hs t hts => ?_⟩
    obtain ⟨f, hf, z, rfl⟩ := (hK s).1 hs
    obtain ⟨g, hg, rfl⟩ := sheet_of_sub Q hts
    exact (hK _).2 ⟨g, hG f hf g hg, z, rfl⟩
  refine ⟨hcx, ?_⟩
  let ι := {i : Finset ((Q.B →₀ ℝ) × ℕ) × Q.G // i.1 ∈ G ∧ i.1.card = Fintype.card Q.B}
  have : Finite ι := by
    have : Finite {C : Finset ((Q.B →₀ ℝ) × ℕ) // C ∈ G} := inferInstance
    refine Finite.of_injective (fun i : ι => ((⟨i.1.1, i.2.1⟩, i.1.2) : {C : Finset ((Q.B →₀ ℝ) × ℕ) // C ∈ G} × Q.G)) ?_
    rintro ⟨⟨C, z⟩, h⟩ ⟨⟨C', z'⟩, h'⟩ he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)
  let : Fintype ι := Fintype.ofFinite ι
  let F (i : ι) := sheetFace Q y i.1.2 i.1.1
  let kk (i : ι) : ℕ ×ₗ ℕ := toLex (Q.cs.length i.1.2, ky i.1.1)
  let R (i : ι) : Finset (FussVtx Q.B) := (F i).filter fun x => ∃ j, kk j < kk i ∧ (F i).erase x ⊆ F j
  have klen {i j : ι} (h : Q.cs.length j.1.2 < Q.cs.length i.1.2) : kk j < kk i := Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  have kval {i j : ι} (hz : j.1.2 = i.1.2) (h : ky j.1.1 < ky i.1.1) : kk j < kk i :=
    Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨by rw [hz], h⟩)
  refine shell_of_key K hcx _ F R kk (fun i => (sheet_card Q _ _ _).trans i.2.2) (fun i => (hK _).2 ⟨_, i.2.1, _, rfl⟩)
    (fun i => Finset.filter_subset _ _) ?_ ?_ ?_
  · intro s hs
    obtain ⟨f, hf, z, rfl⟩ := (hK s).1 hs
    obtain ⟨C, hC, hc, hfC⟩ := hpure f hf
    exact ⟨⟨(C, z), hC, hc⟩, (sheet_sub Q).2 ⟨hfC, fun _ _ => rfl⟩⟩
  · intro i s hs hr
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.1 hr
    obtain ⟨_, j, hj, hsub⟩ := Finset.mem_filter.1 hx
    exact ⟨j, hj, fun u hu => hsub (Finset.mem_erase.2 ⟨fun h => hxs (h ▸ hu), hs hu⟩)⟩
  · rintro ⟨⟨C, z⟩, hC, hCc⟩ s hs hr
    obtain ⟨f, hfC, rfl⟩ := sheet_of_sub Q hs
    have ridge (k) (hk : k ∈ C) (hkf : k ∉ f) (C' : Finset ((Q.B →₀ ℝ) × ℕ)) (z' : Q.G) (hC' : C' ∈ G) (hCc' : C'.card = Fintype.card Q.B)
        (hsub : C.erase k ⊆ C') (hz : ∀ a ∈ C.erase k, grp Q z (y a) = grp Q z' (y a)) :
        ¬ kk ⟨(C', z'), hC', hCc'⟩ < kk ⟨(C, z), hC, hCc⟩ := by
      intro hlt
      have hx : (⟨k.1, k.2, grp Q z (y k)⟩ : FussVtx Q.B) ∈ R ⟨(C, z), hC, hCc⟩ := by
        refine Finset.mem_filter.2 ⟨(mem_sheet Q).2 ⟨hk, rfl⟩, ⟨(C', z'), hC', hCc'⟩, hlt, ?_⟩
        intro u hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_erase.1 hu
        have hu3 := (mem_sheet Q).1 hu2
        have hue : (u.root, u.colour) ∈ C.erase k := Finset.mem_erase.2 ⟨fun h => hu1 (by
          subst h
          exact congrArg (FussVtx.mk u.root u.colour) hu3.2), hu3.1⟩
        exact (mem_sheet Q).2 ⟨hsub hue, hu3.2.trans (hz _ hue)⟩
      exact hkf ((mem_sheet Q).1 (hr hx)).1
    obtain ⟨hfirst, hwall⟩ := hkey C hC hCc f hfC (fun x hx hxf C' hC' hc' hsub => by
      by_contra! hlt
      exact ridge x hx hxf C' z hC' hc' hsub (fun _ _ => rfl) (kval rfl hlt))
    have hpos : ∀ r ∈ RP Q (y '' (↑f : Set ((Q.B →₀ ℝ) × ℕ))), IsPosRoot Q r → IsPosRoot Q (grp Q z r) := by
      intro r hr hp
      refine ⟨geometricRepresentation_mem_roots Q.cs z hp.1, ?_⟩
      obtain ⟨c, g, hg, he⟩ := hwall r hp fun a ha => hr.2 _ ⟨a, ha, rfl⟩
      intro i
      rw [he, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg fun x hx => ?_
      obtain ⟨hxC, hxf⟩ := Finset.mem_filter.1 hx
      obtain ⟨hc0, hgp, hgo⟩ := hg x hxC hxf
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      refine mul_nonneg hc0 ?_
      by_contra hn
      refine ridge x hxC hxf C (z * rootRefl Q.cs (g x)) hC hCc (Finset.erase_subset _ _) (fun a ha => ?_) (klen (shorter Q z hgp fun h => hn (h.2 i)))
      obtain ⟨hax, haC⟩ := Finset.mem_erase.1 ha
      rw [grp_mul, refl_fix Q hgp (hgo a haC hax)]
    rintro ⟨⟨C', z'⟩, hC', hCc'⟩ hs'
    obtain ⟨hfC', hz⟩ := (sheet_sub Q).1 hs'
    rcases coset_min Q _ z hpos z' (by rintro _ ⟨a, ha, rfl⟩; exact (hz a ha).symm) with rfl | hlen
    · by_cases hne : C' = C
      · subst hne
        exact Or.inl rfl
      · exact Or.inr (kval rfl (hfirst C' hC' hCc' hfC' hne))
    · exact Or.inr (klen hlen)

end Sheets

section Trans

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- Transport of the key lemma along a coding `φ` of the labels `Lset` by the coded labels with the property `P`; `P` goes down with the position and holds for the labels without a smaller exchange. -/
theorem transport (hm : 1 ≤ m) (d : Bool) (G : Finset (Finset ((Q.B →₀ ℝ) × ℕ))) (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (Lset : (Q.B →₀ ℝ) × ℕ → Prop)
    (P : (Q.B →₀ ℝ) × ℕ → Prop) (φ ψ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ) (hG : ∀ f, f ∈ G ↔ (∀ a ∈ f, Lset a) ∧ Face Q m d (f.image φ))
    (h1 : ∀ a, Lset a → P (φ a) ∧ ψ (φ a) = a) (h2 : ∀ x, Lab Q m d x → P x → Lset (ψ x) ∧ φ (ψ x) = x)
    (hP1 : ∀ x l, Lab Q m d x → Lab Q m d l → P x → pos Q d l < pos Q d x → P l)
    (hP2 : ∀ C, Face Q m d C → ∀ x ∈ C, Min Q m d C x → P x)
    (hy : ∀ a, Lset a → ∀ r, bf Q r (y a) = 0 ↔ bf Q r (vec Q m d (φ a)) = 0) : KeySys Q G y := by
  have inj {a b} (ha : Lset a) (hb : Lset b) (h : φ a = φ b) : a = b := by rw [← (h1 a ha).2, h, (h1 b hb).2]
  have card {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ a ∈ f, Lset a) : (f.image φ).card = f.card :=
    Finset.card_image_of_injOn fun a ha b hb h => inj (hf a ha) (hf b hb) h
  have back {f : Finset ((Q.B →₀ ℝ) × ℕ)} (hf : ∀ a ∈ f, Lset a) {a} (ha : Lset a) : φ a ∈ f.image φ ↔ a ∈ f := by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
    obtain ⟨b, hb, he⟩ := Finset.mem_image.1 h
    exact inj (hf b hb) ha he ▸ hb
  refine ⟨(hG _).2 ⟨by simp, by simp [Face]⟩, fun s hs t ht => ?_, fun f hf => ?_, fun C => key Q d (C.image φ), fun C hC hc f hfC hr => ?_⟩
  · obtain ⟨a, b⟩ := (hG s).1 hs
    exact (hG t).2 ⟨fun x hx => a x (ht hx), face_sub Q m b (Finset.image_subset_image ht)⟩
  · obtain ⟨hl, hF⟩ := (hG f).1 hf
    obtain ⟨C0, a1, a2, a3⟩ := pure Q m hm _ d _ hF rfl
    obtain ⟨D, hD, hd, hs, _, hmin⟩ := least Q m a1 a2 a3
    have hDP : ∀ x ∈ D, P x := by
      intro x hx
      by_cases hxf : x ∈ f.image φ
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxf
        exact (h1 a (hl a ha)).1
      · exact hP2 D hD x hx (hmin x hx hxf)
    have hl' : ∀ a ∈ D.image ψ, Lset a := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
      exact (h2 x (hD.1 x hx) (hDP x hx)).1
    have he : (D.image ψ).image φ = D := by
      rw [Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := D)]
      exact Finset.image_congr fun x hx => (h2 x (hD.1 x hx) (hDP x hx)).2
    refine ⟨D.image ψ, (hG _).2 ⟨hl', by rw [he]; exact hD⟩, ?_, fun a ha => ?_⟩
    · rw [← card hl', he, hd]
    · exact Finset.mem_image.2 ⟨φ a, hs (Finset.mem_image_of_mem _ ha), (h1 a (hl a ha)).2⟩
  · obtain ⟨hl, hF⟩ := (hG C).1 hC
    have hlf : ∀ a ∈ f, Lset a := fun a ha => hl a (hfC ha)
    have hcC := (card hl).trans hc
    have hmin : ∀ x ∈ C.image φ, x ∉ f.image φ → Min Q m d (C.image φ) x := by
      intro x' hx' hxf l hlab hlC hp hFl
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      have hxf' : x ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
      obtain ⟨hb, hbl⟩ := h2 l hlab (hP1 _ l (hF.1 _ hx') hlab (h1 x (hl x hx)).1 hp)
      generalize ψ l = b at hb hbl
      subst hbl
      have hbC : b ∉ C := fun h => hlC (Finset.mem_image_of_mem _ h)
      have he : (insert b (C.erase x)).image φ = insert (φ b) ((C.image φ).erase (φ x)) := by
        rw [Finset.image_insert]
        congr 1
        ext z
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
          exact ⟨fun h => hne (inj (hl w hw) (hl x hx) h), w, hw, rfl⟩
        · rintro ⟨hne, w, hw, rfl⟩
          exact ⟨w, ⟨fun h => hne (h ▸ rfl), hw⟩, rfl⟩
      have hl1 : ∀ a ∈ insert b (C.erase x), Lset a := by
        intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hb
        · exact hl a (Finset.mem_of_mem_erase ha)
      obtain ⟨e1, e2⟩ := exchange Q hcC hx' hlC hp
      have := hr x hx hxf' (insert b (C.erase x)) ((hG _).2 ⟨hl1, by rw [he]; exact hFl⟩) (by rw [← card hl1, he, e1]) (Finset.subset_insert _ _)
      dsimp only at this
      rw [he] at this
      omega
    obtain ⟨k1, k2⟩ := key_lemma Q m hm hF hcC (Finset.image_subset_image hfC) hmin
    refine ⟨fun D hD hd hfD hne => ?_, fun r hrp hperp => ?_⟩
    · obtain ⟨hlD, hFD⟩ := (hG D).1 hD
      refine k1 _ hFD ((card hlD).trans hd) (Finset.image_subset_image hfD) fun he => hne ?_
      ext a
      constructor
      · exact fun ha => (back hl (hlD a ha)).1 (he ▸ Finset.mem_image_of_mem _ ha)
      · exact fun ha => (back hlD (hl a ha)).1 (he ▸ Finset.mem_image_of_mem _ ha)
    · obtain ⟨c, g, hg, he⟩ := k2 r hrp (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        exact (hy a (hlf a ha) r).1 (hperp a ha))
      refine ⟨c ∘ φ, g ∘ φ, fun x hx hxf => ?_, ?_⟩
      · obtain ⟨g1, g2, g3⟩ := hg (φ x) (Finset.mem_image_of_mem _ hx) (fun h => hxf ((back hlf (hl x hx)).1 h))
        refine ⟨g1, g2, fun a ha hax => (hy a (hl a ha) _).2 (g3 (φ a) (Finset.mem_image_of_mem _ ha) fun h => hax (inj (hl a ha) (hl x hx) h))⟩
      · rw [he]
        have hfil : (C.image φ).filter (fun x => x ∉ f.image φ) = (C.filter fun x => x ∉ f).image φ := by
          ext z
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hz, hzf⟩
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ha, fun h => hzf (Finset.mem_image_of_mem _ h)⟩)
          · intro hz
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
            obtain ⟨haC, haf⟩ := Finset.mem_filter.1 ha
            exact ⟨Finset.mem_image_of_mem _ haC, fun h => haf ((back hlf (hl a haC)).1 h)⟩
        rw [hfil, Finset.sum_image fun a ha b hb h => inj (hl a (Finset.mem_filter.1 ha).1) (hl b (Finset.mem_filter.1 hb).1) h]
        rfl

end Trans

end P1MK

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue FUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Rot

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The rotation `R_m` on the coded labels of the frame `d`. -/
noncomputable def Rc (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1) then (x.1, x.2 + 1)
  else if x.2 = m + 1 then (-gam Q d x.1, 1)
  else if ∃ i, Q.chi.colour i = d ∧ gam Q d x.1 = -simpleRoot i then (-gam Q d x.1, 0)
  else (gam Q d x.1, 1)

theorem gam_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : -gam Q d (simpleRoot j) = col Q d (simpleRoot j) := by
  unfold gam
  rw [col_simple Q (ne_iff.1 hj), map_neg, neg_neg]

theorem gam_fst_pos {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) : IsPosRoot Q (-gam Q d (simpleRoot j)) := by
  rw [gam_fst Q hj]
  exact col_pos Q (simple_pos Q j) fun i hi h => hj (simple_inj Q h ▸ hi)

theorem gam_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b) :
    (∃ i, Q.chi.colour i = d ∧ gam Q d b = -simpleRoot i) ∨ IsPosRoot Q (gam Q d b) := by
  have hp := ord_pos Q hb hf
  by_cases h : ∃ i, Q.chi.colour i = d ∧ col Q (!d) b = simpleRoot i
  · obtain ⟨i, hi, he⟩ := h
    refine Or.inl ⟨i, hi, ?_⟩
    unfold gam
    rw [he, col_simple Q hi]
  · push Not at h
    exact Or.inr (col_pos Q hp h)

theorem gam_inj {d : Bool} {a b : Q.B →₀ ℝ} (h : gam Q d a = gam Q d b) : a = b := by
  unfold gam at h
  have h1 : col Q (!d) a = col Q (!d) b := by rw [← col_col Q d (col Q (!d) a), h, col_col]
  rw [← col_col Q (!d) a, h1, col_col]

/-- The kinds of labels for the rotation, with the rotated label. -/
theorem rc_cases {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) :
    ((x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1)) ∧ Rc Q m d x = (x.1, x.2 + 1)) ∨
    (∃ j, Q.chi.colour j ≠ d ∧ x = (simpleRoot j, m + 1) ∧ Rc Q m d x = (-gam Q d (simpleRoot j), 1)) ∨
    (∃ b, IsPosRoot Q b ∧ ¬ Fst Q d b ∧ x = (b, m) ∧ ((∃ i, Q.chi.colour i = d ∧ gam Q d b = -simpleRoot i ∧ Rc Q m d x = (simpleRoot i, 0)) ∨
      (IsPosRoot Q (gam Q d b) ∧ Rc Q m d x = (gam Q d b, 1)))) := by
  by_cases h : x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1)
  · exact Or.inl ⟨h, ite_eq_left h⟩
  right
  have hR : Rc Q m d x = if x.2 = m + 1 then (-gam Q d x.1, 1) else if ∃ i, Q.chi.colour i = d ∧ gam Q d x.1 = -simpleRoot i then (-gam Q d x.1, 0)
      else (gam Q d x.1, 1) := ite_eq_right h
  by_cases hm1 : x.2 = m + 1
  · left
    rcases hx with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, hj1⟩
    · omega
    · omega
    · refine ⟨j, hj, Prod.ext hj1 hm1, ?_⟩
      rw [hR, ite_eq_left hm1, hj1]
  · right
    push Not at h
    have hxm : x.2 = m := by have := lab_le Q m hx; omega
    have hb := lab_pos Q m hx
    have hf := h.2 hxm
    refine ⟨x.1, hb, hf, Prod.ext rfl hxm, ?_⟩
    rw [hR, ite_eq_right hm1]
    by_cases hi : ∃ i, Q.chi.colour i = d ∧ gam Q d x.1 = -simpleRoot i
    · left
      obtain ⟨i, hi', he⟩ := hi
      refine ⟨i, hi', he, ?_⟩
      rw [ite_eq_left ⟨i, hi', he⟩, he, neg_neg]
    · right
      refine ⟨(gam_ord Q hb hf).resolve_left hi, ite_eq_right hi⟩

theorem rc_shift_last {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} {j : Q.B} (hx : Lab Q m d x) (hj : Q.chi.colour j ≠ d) (hxs : x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1)) :
    Rel Q d (simpleRoot j, m + 1) x ↔ Rel Q d (-gam Q d (simpleRoot j), 1) (x.1, x.2 + 1) := by
  rw [rel_last Q m hj hx (fun h => by rw [h] at hxs; dsimp only at hxs; omega)]
  have e : E Q d (-gam Q d (simpleRoot j)) x.1 = x.1 j / 2 := by rw [neg_E, E_gam, neg_neg, E_first Q hj]
  by_cases h0 : x.2 = 0
  · rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, hxi⟩ | ⟨h, _⟩
    · omega
    · have hz : x.1 j = 0 := by rw [hxi]; exact simple_ne Q fun he => hj (he ▸ hi)
      refine ⟨fun _ => ⟨fun h => ?_, fun h => ?_, fun _ => ⟨?_, ?_⟩⟩, fun _ => hz⟩
      · dsimp only at h; omega
      · dsimp only at h; omega
      · dsimp only
        rw [e, hz, zero_div]
      · dsimp only
        rw [hxi, E_second Q hi]
        have := (gam_fst_pos Q hj).2 i
        linarith
    · omega
  · constructor
    · intro hz
      refine ⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩
      · dsimp only
        rw [e, hz, zero_div]
      · dsimp only at h; omega
      · dsimp only at h; omega
    · intro h
      have := h.1 (by dsimp only; omega)
      dsimp only at this
      linarith

theorem rc_shift_ord (hm : 1 ≤ m) {d : Bool} {x x' : (Q.B →₀ ℝ) × ℕ} {b : Q.B →₀ ℝ} (hx : Lab Q m d x) (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b)
    (hxs : x.2 < m ∨ (x.2 = m ∧ Fst Q d x.1))
    (hx' : (∃ i, Q.chi.colour i = d ∧ gam Q d b = -simpleRoot i ∧ x' = (simpleRoot i, 0)) ∨ (IsPosRoot Q (gam Q d b) ∧ x' = (gam Q d b, 1))) :
    Rel Q d x (b, m) ↔ Rel Q d (x.1, x.2 + 1) x' := by
  have hz : E Q d x'.1 x.1 = 0 ↔ E Q d x.1 b = 0 := by
    rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨_, rfl⟩
    · dsimp only
      rw [← neg_neg (simpleRoot i), ← he, neg_E, E_gam, neg_neg]
    · dsimp only
      rw [E_gam, neg_eq_zero]
  have hl1 : x'.2 ≤ 1 := by rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨_, rfl⟩ <;> simp
  by_cases hlt : x'.2 < x.2 + 1
  · have hnew : Rel Q d (x.1, x.2 + 1) x' ↔ E Q d x'.1 x.1 = 0 := by
      constructor
      · exact fun h => h.2.1 hlt
      · exact fun h => ⟨fun h' => by dsimp only at h'; omega, fun _ => h, fun h' => by dsimp only at h'; omega⟩
    rw [hnew, hz]
    rcases hxs with h | ⟨h, j, hj, hxj⟩
    · constructor
      · exact fun h' => h'.1 h
      · exact fun h' => ⟨fun _ => h', fun h'' => by dsimp only at h''; omega, fun h'' => by dsimp only at h''; omega⟩
    · have e1 : E Q d x.1 b = -(col Q (!d) b j / 2) := by rw [hxj]; exact E_first' Q hj b
      have e2 : E Q d b x.1 = b j / 2 := by rw [hxj]; exact E_first Q hj b
      have p1 := hb.2 j
      have p2 := (ord_pos Q hb hf).2 j
      rw [rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      exact ⟨fun h' => h'.1 h.le, fun h' => ⟨fun _ => h', fun h'' => by omega⟩⟩
  · have h0 : x.2 = 0 := by omega
    have h1 : x'.2 = 1 := by omega
    rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨hg, rfl⟩
    · simp at h1
    rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, hxi⟩ | ⟨h, _⟩
    · omega
    · have hxe : x = (simpleRoot i, 0) := Prod.ext hxi h0
      subst hxe
      have e1 : E Q d (simpleRoot i) b = b i / 2 := E_second Q hi b
      have e2 : E Q d (gam Q d b) (simpleRoot i) = -(b i / 2) := by rw [E_gam, e1]
      have e3 : E Q d (simpleRoot i) (gam Q d b) = gam Q d b i / 2 := E_second Q hi _
      have p1 := hb.2 i
      have p2 := hg.2 i
      rw [rel_zero Q m hi (Or.inl ⟨hb, hm, le_rfl⟩) (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega), rel_comm,
        rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      rw [e2]
      constructor
      · exact fun h => ⟨fun _ => by rw [h]; simp, fun h' => by omega⟩
      · intro h
        have := h.1 (by omega)
        linarith
    · omega

theorem rc_last_ord {d : Bool} {j : Q.B} {x' : (Q.B →₀ ℝ) × ℕ} {b : Q.B →₀ ℝ} (hm : 1 ≤ m) (hj : Q.chi.colour j ≠ d) (hb : IsPosRoot Q b) (hf : ¬ Fst Q d b)
    (hx' : (∃ i, Q.chi.colour i = d ∧ gam Q d b = -simpleRoot i ∧ x' = (simpleRoot i, 0)) ∨ (IsPosRoot Q (gam Q d b) ∧ x' = (gam Q d b, 1))) :
    Rel Q d (simpleRoot j, m + 1) (b, m) ↔ Rel Q d (-gam Q d (simpleRoot j), 1) x' := by
  rw [rel_last Q m hj (Or.inl ⟨hb, hm, le_rfl⟩) (fun h => by have := congrArg Prod.snd h; dsimp only at this; omega)]
  dsimp only
  have p1 := hb.2 j
  rcases hx' with ⟨i, hi, he, rfl⟩ | ⟨hg, rfl⟩
  · have e : E Q d (simpleRoot i) (-gam Q d (simpleRoot j)) = b j / 2 := by
      rw [← neg_neg (simpleRoot i), ← he, neg_E, E_neg, neg_neg, E_gam_gam, E_first Q hj]
    constructor
    · intro h
      refine ⟨fun h' => by dsimp only at h'; omega, fun _ => ?_, fun h' => by dsimp only at h'; omega⟩
      dsimp only
      rw [e, h, zero_div]
    · intro h
      have := h.2.1 (by dsimp only; omega)
      dsimp only at this
      linarith
  · have e1 : E Q d (-gam Q d (simpleRoot j)) (gam Q d b) = col Q (!d) b j / 2 := by
      rw [neg_E, E_gam_gam, E_first' Q hj, neg_neg]
    have e2 : E Q d (gam Q d b) (-gam Q d (simpleRoot j)) = -(b j / 2) := by
      rw [E_neg, E_gam_gam, E_first Q hj]
    have p2 := (ord_pos Q hb hf).2 j
    rw [rel_comm, rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
    dsimp only
    rw [e2]
    constructor
    · exact fun h => ⟨fun _ => by rw [h]; simp, fun h' => by omega⟩
    · intro h
      have := h.1 le_rfl
      linarith

/-- **THE ROTATION KEEPS THE RELATION.** -/
theorem rc_rel (hm : 1 ≤ m) {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (hy : Lab Q m d y) (hne : x ≠ y) :
    Rel Q d x y ↔ Rel Q d (Rc Q m d x) (Rc Q m d y) := by
  rcases rc_cases Q m hx with ⟨hxs, hxR⟩ | ⟨j, hj, hxe, hxR⟩ | ⟨b, hb, hf, hxe, hxR⟩ <;>
    rcases rc_cases Q m hy with ⟨hys, hyR⟩ | ⟨j', hj', hye, hyR⟩ | ⟨b', hb', hf', hye, hyR⟩
  · rw [hxR, hyR]
    unfold Rel
    simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  · rw [hxR, hyR, hye, rel_comm, rel_comm Q (y := (-gam Q d (simpleRoot j'), 1))]
    exact rc_shift_last Q m hx hj' hxs
  · rw [hxR, hye]
    rw [hye] at hyR
    exact rc_shift_ord Q m hm hx hb' hf' hxs (by simpa using hyR)
  · rw [hxR, hyR, hxe]
    exact rc_shift_last Q m hy hj hys
  · rw [hxR, hyR, hxe, hye]
    have hjj : j ≠ j' := fun h => hne (by rw [hxe, hye, h])
    unfold Rel
    simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
    rw [neg_E, neg_E, E_neg, E_neg, E_gam_gam, E_gam_gam, E_first Q hj', E_first Q hj]
    simp
  · rw [hxR, hxe, hye]
    rw [hye] at hyR
    exact rc_last_ord Q m hm hj hb' hf' (by simpa using hyR)
  · rw [hyR, hxe, rel_comm, rel_comm Q (y := (y.1, y.2 + 1))]
    rw [hxe] at hxR
    exact rc_shift_ord Q m hm hy hb hf hys (by simpa using hxR)
  · rw [hyR, hxe, hye, rel_comm, rel_comm Q (y := (-gam Q d (simpleRoot j'), 1))]
    rw [hxe] at hxR
    exact rc_last_ord Q m hm hj' hb hf (by simpa using hxR)
  · have hbb : b ≠ b' := fun h => hne (by rw [hxe, hye, h])
    have mixed {a c : Q.B →₀ ℝ} {i : Q.B} (hi : Q.chi.colour i = d) (ha : gam Q d a = -simpleRoot i) (hc : IsPosRoot Q c) (hg : IsPosRoot Q (gam Q d c)) :
        Rel Q d (a, m) (c, m) ↔ Rel Q d (simpleRoot i, 0) (gam Q d c, 1) := by
      have e1 : E Q d a c = -(gam Q d c i / 2) := by rw [← E_gam_gam, ha, neg_E, E_second Q hi]
      have e2 : E Q d c a = c i / 2 := by rw [← E_gam_gam, ha, E_neg, E_gam, neg_neg, E_second Q hi]
      have p1 := hc.2 i
      have p2 := hg.2 i
      rw [rel_signed Q (by dsimp only; linarith) (by dsimp only; linarith)]
      dsimp only
      rw [e1]
      constructor
      · intro h
        have := h.1 le_rfl
        refine ⟨fun _ => ?_, fun h' => by dsimp only at h'; omega, fun h' => by dsimp only at h'; omega⟩
        dsimp only
        rw [E_second Q hi]
        linarith
      · intro h
        have := h.1 (by dsimp only; omega)
        dsimp only at this
        rw [E_second Q hi] at this
        exact ⟨fun _ => by linarith, fun h' => by omega⟩
    rcases hxR with ⟨i, hi, he, hxR⟩ | ⟨hg, hxR⟩ <;> rcases hyR with ⟨i', hi', he', hyR⟩ | ⟨hg', hyR⟩ <;> rw [hxR, hyR, hxe, hye]
    · have hii : i ≠ i' := fun h => hbb (gam_inj Q (he.trans (by rw [he', h])))
      unfold Rel
      simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
      rw [← E_gam_gam Q d b b', ← E_gam_gam Q d b' b, he, he', neg_E, neg_E, E_neg, E_neg, neg_neg, neg_neg]
    · exact mixed hi he hb' hg'
    · rw [rel_comm, rel_comm Q (x := (gam Q d b, 1))]
      exact mixed hi' he' hb hg
    · unfold Rel
      simp only [lt_irrefl, false_imp_iff, true_imp_iff, true_and]
      rw [E_gam_gam, E_gam_gam]

end Rot

section Mem

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_gammaM [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (f : Finset ((B →₀ ℝ) × ℕ)) :
    f ∈ gammaM χ m ↔ f ⊆ labelsM cs m ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatM χ m a b := by
  unfold gammaM
  simp only [Finset.mem_filter, Finset.mem_powerset]

end Mem

section Code

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- `x` is the code of the label `a`. -/
def Cod (a x : (Q.B →₀ ℝ) × ℕ) : Prop :=
  (IsPosRoot Q a.1 ∧ 1 ≤ a.2 ∧ a.2 ≤ m ∧ x = a) ∨ (∃ i, Q.chi.colour i = true ∧ a = (-simpleRoot i, 1) ∧ x = (simpleRoot i, 0)) ∨
    (∃ j, Q.chi.colour j ≠ true ∧ a = (-simpleRoot j, 1) ∧ x = (simpleRoot j, m + 1))

theorem cod_lab {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) : Lab Q m true x := by
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, _, rfl⟩ | ⟨j, hj, _, rfl⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact zero_lab Q m hi
  · exact Or.inr (Or.inr ⟨rfl, j, hj, rfl⟩)

theorem neg_not_pos (i : Q.B) : ¬ IsPosRoot Q (-simpleRoot i) := fun h => not_both Q (simple_pos Q i) h

/-- The code. -/
noncomputable def code (a : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if ∃ i, Q.chi.colour i = true ∧ a.1 = -simpleRoot i then (-a.1, 0) else if ∃ i, a.1 = -simpleRoot i then (-a.1, m + 1) else a

/-- The label of a code. -/
noncomputable def icode (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ := if 1 ≤ x.2 ∧ x.2 ≤ m then x else (-x.1, 1)

theorem cod_code {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) : code Q m a = x := by
  unfold code
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · rw [ite_eq_right, ite_eq_right]
    · rintro ⟨i, hi⟩
      exact neg_not_pos Q i (hi ▸ h1)
    · rintro ⟨i, _, hi⟩
      exact neg_not_pos Q i (hi ▸ h1)
  · rw [ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
  · rw [ite_eq_right, ite_eq_left ⟨j, rfl⟩, neg_neg]
    rintro ⟨i, hi, he⟩
    exact hj (simple_inj Q (neg_injective he) ▸ hi)

theorem cod_icode {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) : icode Q m x = a := by
  unfold icode
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · exact ite_eq_left ⟨h2, h3⟩
  · exact ite_eq_right (by simp)
  · exact ite_eq_right (by simp)

theorem cod_inj {a b x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) (h' : Cod Q m b x) : a = b := by rw [← cod_icode Q m h, cod_icode Q m h']

theorem icode_cod {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) : Cod Q m (icode Q m x) x := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h0, i, hi, hx⟩ | ⟨h0, j, hj, hx⟩
  · unfold icode
    rw [ite_eq_left ⟨h2, h3⟩]
    exact Or.inl ⟨h1, h2, h3, rfl⟩
  · unfold icode
    rw [ite_eq_right (by omega)]
    exact Or.inr (Or.inl ⟨i, hi, by rw [hx], Prod.ext hx h0⟩)
  · unfold icode
    rw [ite_eq_right (by omega)]
    exact Or.inr (Or.inr ⟨j, hj, by rw [hx], Prod.ext hx h0⟩)

theorem mem_labels (hm : 1 ≤ m) {a : (Q.B →₀ ℝ) × ℕ} : a ∈ labelsM Q.cs m ↔ Cod Q m a (code Q m a) := by
  unfold labelsM
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_aPos]
  constructor
  · rintro ⟨⟨h | ⟨i, hi⟩, h1, h2⟩, h3⟩
    · have hc : Cod Q m a a := Or.inl ⟨h, h1, h2, rfl⟩
      rwa [cod_code Q m hc]
    · have hk : a.2 = 1 := h3.resolve_left fun h => neg_not_pos Q i (hi ▸ h)
      have ha : a = (-simpleRoot i, 1) := Prod.ext hi hk
      by_cases hc : Q.chi.colour i = true
      · have hc : Cod Q m a (simpleRoot i, 0) := Or.inr (Or.inl ⟨i, hc, ha, rfl⟩)
        rwa [cod_code Q m hc]
      · have hc : Cod Q m a (simpleRoot i, m + 1) := Or.inr (Or.inr ⟨i, hc, ha, rfl⟩)
        rwa [cod_code Q m hc]
  · rintro (⟨h1, h2, h3, _⟩ | ⟨i, hi, ha, _⟩ | ⟨j, hj, ha, _⟩)
    · exact ⟨⟨Or.inl h1, h2, h3⟩, Or.inl h1⟩
    · rw [ha]
      exact ⟨⟨Or.inr ⟨i, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩
    · rw [ha]
      exact ⟨⟨Or.inr ⟨j, rfl⟩, le_rfl, hm⟩, Or.inr rfl⟩

theorem rphi_gam (a : Q.B →₀ ℝ) (h1 : ¬ ∃ i, Q.chi.colour i = false ∧ a = simpleRoot i) (h2 : ¬ ∃ i, Q.chi.colour i = true ∧ a = -simpleRoot i) :
    Rphi Q.chi a = gam Q true a := by
  unfold Rphi
  rw [ite_eq_right h1, ite_eq_right h2]
  exact U09b2Aux.group_mul Q _ _ a

/-- The rotation of the statement is the rotation of the codes. -/
theorem cod_rot (hm : 1 ≤ m) {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) : Cod Q m (rotM Q.chi m a) (Rc Q m true x) := by
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · by_cases hlt : x.2 < m
    · have e1 : rotM Q.chi m x = (x.1, x.2 + 1) := ite_eq_left ⟨h1, hlt⟩
      have e2 : Rc Q m true x = (x.1, x.2 + 1) := ite_eq_left (Or.inl hlt)
      rw [e1, e2]
      exact Or.inl ⟨h1, by dsimp only; omega, by dsimp only; omega, rfl⟩
    · have e1 : rotM Q.chi m x = (Rphi Q.chi x.1, 1) := ite_eq_right fun h => hlt h.2
      have hxm : x.2 = m := by omega
      rw [e1]
      by_cases hf : Fst Q true x.1
      · have e2 : Rc Q m true x = (x.1, x.2 + 1) := ite_eq_left (Or.inr ⟨hxm, hf⟩)
        obtain ⟨j, hj, he⟩ := hf
        have e3 : Rphi Q.chi x.1 = -x.1 := ite_eq_left ⟨j, by simpa using hj, he⟩
        rw [e2, e3, hxm, he]
        exact Or.inr (Or.inr ⟨j, hj, rfl, rfl⟩)
      · have e3 : Rphi Q.chi x.1 = gam Q true x.1 := rphi_gam Q _ (by
          rintro ⟨i, hi, he⟩
          exact hf ⟨i, by simp [hi], he⟩) (by
          rintro ⟨i, _, he⟩
          exact neg_not_pos Q i (he ▸ h1))
        rw [e3]
        rcases rc_cases Q m (d := true) (x := x) (Or.inl ⟨h1, h2, h3⟩) with ⟨h, _⟩ | ⟨j, _, hxe, _⟩ | ⟨b, hb, _, hxe, ⟨i, hi, he, hR⟩ | ⟨hg, hR⟩⟩
        · rcases h with h | h
          · exact (hlt h).elim
          · exact (hf h.2).elim
        · rw [hxe] at hxm
          simp at hxm
        · rw [hR]
          rw [hxe]
          dsimp only
          rw [he]
          exact Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)
        · rw [hR]
          rw [hxe]
          exact Or.inl ⟨hg, le_rfl, hm, rfl⟩
  · have e1 : rotM Q.chi m (-simpleRoot i, 1) = (Rphi Q.chi (-simpleRoot i), 1) := ite_eq_right fun h => neg_not_pos Q i h.1
    have e2 : Rc Q m true (simpleRoot i, 0) = (simpleRoot i, 1) := ite_eq_left (Or.inl hm)
    have e3 : Rphi Q.chi (-simpleRoot i) = simpleRoot i := by
      unfold Rphi
      rw [ite_eq_right, ite_eq_left ⟨i, hi, rfl⟩, neg_neg]
      rintro ⟨k, _, he⟩
      exact neg_not_pos Q i (he ▸ simple_pos Q k)
    rw [e1, e2, e3]
    exact Or.inl ⟨simple_pos Q i, le_rfl, hm, rfl⟩
  · have e1 : rotM Q.chi m (-simpleRoot j, 1) = (Rphi Q.chi (-simpleRoot j), 1) := ite_eq_right fun h => neg_not_pos Q j h.1
    have e2 : Rc Q m true (simpleRoot j, m + 1) = (-gam Q true (simpleRoot j), 1) := by
      unfold Rc
      rw [ite_eq_right (by dsimp only; omega), ite_eq_left rfl]
    have e3 : Rphi Q.chi (-simpleRoot j) = -gam Q true (simpleRoot j) := by
      rw [rphi_gam]
      · unfold gam
        rw [map_neg, map_neg]
      · rintro ⟨k, _, he⟩
        exact neg_not_pos Q j (he ▸ simple_pos Q k)
      · rintro ⟨k, hk, he⟩
        exact hj (simple_inj Q (neg_injective he) ▸ hk)
    rw [e1, e2, e3]
    exact Or.inl ⟨gam_fst_pos Q hj, le_rfl, hm, rfl⟩

theorem cod_root {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) (i : Q.B) : a.1 i = 0 ↔ x.1 i = 0 := by
  rcases h with ⟨h1, h2, h3, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · rfl
  · simp
  · simp

theorem cod_neg {i : Q.B} {x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m (-simpleRoot i, 1) x) :
    (Q.chi.colour i = true ∧ x = (simpleRoot i, 0)) ∨ (Q.chi.colour i ≠ true ∧ x = (simpleRoot i, m + 1)) := by
  rcases h with ⟨h1, _⟩ | ⟨k, hk, he, rfl⟩ | ⟨k, hk, he, rfl⟩
  · exact (neg_not_pos Q i h1).elim
  · obtain rfl := simple_inj Q (neg_injective (congrArg Prod.fst he))
    exact Or.inl ⟨hk, rfl⟩
  · obtain rfl := simple_inj Q (neg_injective (congrArg Prod.fst he))
    exact Or.inr ⟨hk, rfl⟩

theorem cod_aPos {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) : a.1 ∈ aPos Q.cs := by
  rw [mem_aPos]
  rcases h with ⟨h1, _⟩ | ⟨i, _, rfl, _⟩ | ⟨j, _, rfl, _⟩
  · exact Or.inl h1
  · exact Or.inr ⟨i, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

theorem rot_inj {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : Cod Q m a x) (hb : Cod Q m b y) (h : rotM Q.chi m a = rotM Q.chi m b) : a = b := by
  have hinj := (F49.BaseApi.tau_aPos16 Q.cs Q.chi).2.injOn
  have col1 {a x : (Q.B →₀ ℝ) × ℕ} (ha : Cod Q m a x) (hn : ¬ (a.1 ∈ positiveRoots Q.cs ∧ a.2 < m)) : (IsPosRoot Q a.1 ∧ a.2 = m) ∨ (¬ IsPosRoot Q a.1 ∧ a.2 = 1) := by
    rcases ha with ⟨h1, h2, h3, _⟩ | ⟨i, _, rfl, _⟩ | ⟨j, _, rfl, _⟩
    · refine Or.inl ⟨h1, ?_⟩
      by_contra hne
      exact hn ⟨h1, by omega⟩
    · exact Or.inr ⟨neg_not_pos Q i, rfl⟩
    · exact Or.inr ⟨neg_not_pos Q j, rfl⟩
  have pos1 {a x : (Q.B →₀ ℝ) × ℕ} (ha : Cod Q m a x) (hn : a.1 ∈ positiveRoots Q.cs) : 1 ≤ a.2 := by
    rcases ha with ⟨h1, h2, h3, _⟩ | ⟨i, _, rfl, _⟩ | ⟨j, _, rfl, _⟩
    · exact h2
    · exact le_rfl
    · exact le_rfl
  unfold rotM at h
  split at h <;> split at h
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Prod.ext h1 (by omega)
  · rename_i hp _
    have h2 := congrArg Prod.snd h
    have := pos1 ha hp.1
    dsimp only at h2
    omega
  · rename_i hp
    have h2 := congrArg Prod.snd h
    have := pos1 hb hp.1
    dsimp only at h2
    omega
  · rename_i hna hnb
    have he : a.1 = b.1 := hinj (cod_aPos Q m ha) (cod_aPos Q m hb) (congrArg Prod.fst h)
    refine Prod.ext he ?_
    rcases col1 ha hna with ⟨u, v⟩ | ⟨u, v⟩ <;> rcases col1 hb hnb with ⟨u', v'⟩ | ⟨u', v'⟩
    · omega
    · exact (u' (he ▸ u)).elim
    · exact (u (he ▸ u')).elim
    · omega

/-- Every label is carried to a negative simple root by the rotation. -/
theorem reach (hm : 1 ≤ m) {a x : (Q.B →₀ ℝ) × ℕ} (h : Cod Q m a x) : ∃ n i, (rotM Q.chi m)^[n] a = (-simpleRoot i, 1) := by
  have main (k : ℕ) : ∀ a x, Cod Q m a x → ∀ i, (Rphi Q.chi)^[k] a.1 = -simpleRoot i → ∃ n i, (rotM Q.chi m)^[n] a = (-simpleRoot i, 1) := by
    induction k with
    | zero =>
      intro a x h i hi
      rcases h with ⟨h1, _⟩ | ⟨k, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
      · have hi' : a.1 = -simpleRoot i := hi
        exact (neg_not_pos Q i (hi' ▸ h1)).elim
      · exact ⟨0, k, rfl⟩
      · exact ⟨0, k, rfl⟩
    | succ k ih =>
      intro a x h i hi
      rw [Function.iterate_succ_apply] at hi
      have inner (t : ℕ) : ∀ a x, Cod Q m a x → IsPosRoot Q a.1 → a.2 + t = m → (Rphi Q.chi)^[k] (Rphi Q.chi a.1) = -simpleRoot i →
          ∃ n i, (rotM Q.chi m)^[n] a = (-simpleRoot i, 1) := by
        induction t with
        | zero =>
          intro a x h hp ht hi
          have e : rotM Q.chi m a = (Rphi Q.chi a.1, 1) := ite_eq_right fun h => by omega
          have hc := cod_rot Q m hm h
          obtain ⟨n, l, hn⟩ := ih _ _ hc i (by rw [e]; exact hi)
          exact ⟨n + 1, l, by rw [Function.iterate_succ_apply]; exact hn⟩
        | succ t iht =>
          intro a x h hp ht hi
          have e : rotM Q.chi m a = (a.1, a.2 + 1) := ite_eq_left ⟨hp, by omega⟩
          have hc := cod_rot Q m hm h
          obtain ⟨n, l, hn⟩ := iht _ _ hc (by rw [e]; exact hp) (by rw [e]; dsimp only; omega) (by rw [e]; exact hi)
          exact ⟨n + 1, l, by rw [Function.iterate_succ_apply]; exact hn⟩
      have h' := h
      rcases h with ⟨h1, h2, h3, _⟩ | ⟨k, _, rfl, _⟩ | ⟨k, _, rfl, _⟩
      · exact inner (m - a.2) a x h' h1 (by omega) hi
      · exact ⟨0, k, rfl⟩
      · exact ⟨0, k, rfl⟩
  obtain ⟨k, i, hi⟩ := (F49.rot_neg Q.cs Q.chi).1 a.1 (cod_aPos Q m h)
  exact main k a x h i hi

/-- **THE RELATION OF FOMIN AND READING IS THE RELATION BY THE FORM.** -/
theorem compat_rel (hm : 1 ≤ m) {a b x y : (Q.B →₀ ℝ) × ℕ} (ha : Cod Q m a x) (hb : Cod Q m b y) (hne : a ≠ b) : CompatM Q.chi m a b ↔ Rel Q true x y := by
  have it (n : ℕ) : Cod Q m ((rotM Q.chi m)^[n] a) ((Rc Q m true)^[n] x) ∧ Cod Q m ((rotM Q.chi m)^[n] b) ((Rc Q m true)^[n] y) ∧
      (rotM Q.chi m)^[n] a ≠ (rotM Q.chi m)^[n] b ∧ (Rel Q true x y ↔ Rel Q true ((Rc Q m true)^[n] x) ((Rc Q m true)^[n] y)) := by
    induction n with
    | zero => exact ⟨ha, hb, hne, Iff.rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [Function.iterate_succ_apply']
      refine ⟨cod_rot Q m hm h1, cod_rot Q m hm h2, fun h => h3 (rot_inj Q m h1 h2 h), h4.trans ?_⟩
      exact rc_rel Q m hm (cod_lab Q m h1) (cod_lab Q m h2) fun h => h3 (cod_inj Q m h1 (h ▸ h2))
  have crit (n : ℕ) (i : Q.B) (hn : (rotM Q.chi m)^[n] a = (-simpleRoot i, 1)) : Rel Q true x y ↔ ((rotM Q.chi m)^[n] b).1 i = 0 := by
    obtain ⟨h1, h2, h3, h4⟩ := it n
    rw [h4, cod_root Q m h2]
    have hd : (Rc Q m true)^[n] y ≠ (Rc Q m true)^[n] x := fun h => h3 (cod_inj Q m h1 (h ▸ h2))
    have h1' := h1
    rw [hn] at h1'
    rcases cod_neg Q m h1' with ⟨hi, he⟩ | ⟨hi, he⟩
    · rw [he] at hd ⊢
      exact rel_zero Q m hi (cod_lab Q m h2) hd
    · rw [he] at hd ⊢
      exact rel_last Q m hi (cod_lab Q m h2) hd
  constructor
  · rintro ⟨n, i, h1, h2⟩
    exact (crit n i h1).2 h2
  · intro h
    obtain ⟨n, i, hn⟩ := reach Q m hm ha
    exact ⟨n, i, hn, (crit n i hn).1 h⟩

/-- The faces of the `m`-cluster complex of the statement, coded. -/
theorem mem_gamma (hm : 1 ≤ m) {f : Finset ((Q.B →₀ ℝ) × ℕ)} :
    f ∈ gammaM Q.chi m ↔ (∀ a ∈ f, a ∈ labelsM Q.cs m) ∧ Face Q m true (f.image (code Q m)) := by
  rw [mem_gammaM]
  refine and_congr_right fun hl => ?_
  have hc (a) (ha : a ∈ f) := (mem_labels Q m hm).1 (hl ha)
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx y hy hne => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact cod_lab Q m (hc a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      have hab : a ≠ b := fun h => hne (h ▸ rfl)
      exact (compat_rel Q m hm (hc a ha) (hc b hb) hab).1 (h a ha b hb hab)
  · intro h a ha b hb hab
    exact (compat_rel Q m hm (hc a ha) (hc b hb) hab).2 (h.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      fun he => hab (cod_inj Q m (hc a ha) (he ▸ hc b hb)))

end Code

end P1MK

namespace P1MK

open F1 F16 F18 HXRF DIMC F16.Glue SHL FUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable (Q : CoxFactor) (m : ℕ)

theorem perp_L (d : Bool) (r a : Q.B →₀ ℝ) : bf Q r (L Q d a) = 0 ↔ bf Q r (lam Q a) = 0 := by
  unfold L
  rw [bf_smul]
  have : sg d ≠ 0 := by cases d <;> simp [sg]
  simp [this]

theorem sheet_coe (y : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ)) (z : Q.G) (f : Finset ((Q.B →₀ ℝ) × ℕ)) :
    (↑(sheetFace Q y z f) : Set (FussVtx Q.B)) = (f : Set ((Q.B →₀ ℝ) × ℕ)).image fun a => ⟨a.1, a.2, grp Q z (y a)⟩ := by
  ext v
  rw [Finset.mem_coe, mem_sheet]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, by cases v; simp_all⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨ha, rfl⟩

theorem whole_key (hm : 1 ≤ m) : KeySys Q (gammaM Q.chi m) fun a => lam Q a.1 := by
  refine transport Q m hm true _ _ (fun a => a ∈ labelsM Q.cs m) (fun _ => True) (code Q m) (icode Q m) (fun f => mem_gamma Q m hm) (fun a ha => ⟨trivial, ?_⟩)
    (fun x hx _ => ?_) (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun a ha r => ?_)
  · exact cod_icode Q m ((mem_labels Q m hm).1 ha)
  · have h := icode_cod Q m hx
    have he := cod_code Q m h
    exact ⟨(mem_labels Q m hm).2 (by rw [he]; exact h), he⟩
  · rw [vec_perp, perp_L]
    have h := (mem_labels Q m hm).1 ha
    generalize code Q m a = x at h
    have hn (i : Q.B) : lam Q (-simpleRoot i) = -lam Q (simpleRoot i) := (HXU06.U06dAux.lamE Q).map_neg (simpleRoot i)
    rcases h with ⟨_, _, _, rfl⟩ | ⟨i, _, rfl, rfl⟩ | ⟨i, _, rfl, rfl⟩
    · exact Iff.rfl
    · dsimp only
      rw [hn, bf_neg, neg_eq_zero]
    · dsimp only
      rw [hn, bf_neg, neg_eq_zero]

end P1MK

namespace P1MKB

open F1 F16 FUSS P1OF

section Bridge

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (filter membership, any decidability instance) -/
theorem mem_filter_any' {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p inst s ↔ x ∈ s ∧ p x := @Finset.mem_filter α p inst s x

/-- (the swapped colouring) the colouring with the two classes exchanged, the paper's `(K, J)`. -/
def swapC {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Bicolouring cs where
  colour i := !χ.colour i
  comm i j h := χ.comm i j (by cases hi : χ.colour i <;> cases hj : χ.colour j <;> simp_all)

/-- (the swapped colouring) its class products are those of the other colour. -/
theorem swapC_prod [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : Bool) :
    (swapC χ).prod b = χ.prod (!b) := by
  unfold Bicolouring.prod
  refine Finset.noncommProd_congr ?_ (fun _ _ => rfl) _
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapC]
  cases h : χ.colour i <;> cases b <;> simp [h]

open Classical in
theorem RP_eq_Rphi_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : RP χ = Rphi (swapC χ) := by
  funext x
  have h1 : (∃ i, (swapC χ).colour i = false ∧ x = simpleRoot i) ↔ (∃ j, χ.colour j = true ∧ x = simpleRoot j) := by
    simp [swapC]
  have h2 : (∃ i, (swapC χ).colour i = true ∧ x = -simpleRoot i) ↔ (∃ i, χ.colour i = false ∧ x = -simpleRoot i) := by
    simp [swapC]
  unfold RP Rphi
  rw [swapC_prod, swapC_prod]
  by_cases a : ∃ j, χ.colour j = true ∧ x = simpleRoot j
  · rw [if_pos a, if_pos (h1.2 a)]
  · rw [if_neg a, if_neg (fun h => a (h1.1 h))]
    by_cases b : ∃ i, χ.colour i = false ∧ x = -simpleRoot i
    · rw [if_pos b, if_pos (h2.2 b)]
    · rw [if_neg b, if_neg (fun h => b (h2.1 h))]
      rfl

/-- (BRIDGE, the rotation of the labels) the paper's `R` is `FUSS.rotM` of the swapped colouring. -/
theorem rotP_eq_rotM_swap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    rotP χ m = rotM (swapC χ) m := by
  funext a
  unfold rotP rotM
  rw [RP_eq_Rphi_swap]

theorem gammaP_eq_gammaM_swap [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    gammaP χ m = gammaM (swapC χ) m := by
  have h : CompatP χ m = CompatM (swapC χ) m := by
    funext a b
    unfold CompatP CompatM
    rw [rotP_eq_rotM_swap]
  ext f
  unfold gammaP gammaM
  rw [mem_filter_any', mem_filter_any', h]

end Bridge

end P1MKB

namespace P1MIN5

open F1 F16 F18 HXRF DIMC FUSS P1OF

theorem bool_aux (x : Bool) (P : Prop) [Decidable P] : ((!x) = false ↔ P) ↔ x = decide P := by
  cases x <;> by_cases h : P <;> simp [h]

theorem lem45_proved : P1F3R.LEM45 := by
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ C f hC hfC hMin
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  have hcodL : ∀ a ∈ labelsM cs m, P1MK.Cod Q m a (P1MK.code Q m a) := fun a ha => (P1MK.mem_labels Q m hm).1 ha
  have hclD : ∀ D, IsCl χ m D → (∀ a ∈ D, a ∈ labelsM cs m) ∧ P1MK.Face Q m true (D.image (P1MK.code Q m)) ∧
      Set.InjOn (P1MK.code Q m) ↑D ∧ (D.image (P1MK.code Q m)).card = Fintype.card Q.B := by
    intro D hD
    have h := hD.1
    rw [P1MKB.gammaP_eq_gammaM_swap] at h
    have h' : D ∈ gammaM Q.chi m := h
    obtain ⟨hlab, hface⟩ := (P1MK.mem_gamma Q m hm).1 h'
    have hinj : Set.InjOn (P1MK.code Q m) ↑D := by
      intro a ha b hb he
      exact P1MK.cod_inj Q m (hcodL a (hlab a ha)) (by rw [he]; exact hcodL b (hlab b hb))
    refine ⟨hlab, hface, hinj, ?_⟩
    rw [Finset.card_image_of_injOn hinj]
    exact hD.2
  have hclI : ∀ D : Finset ((B →₀ ℝ) × ℕ), (∀ a ∈ D, a ∈ labelsM cs m) →
      P1MK.Face Q m true (D.image (P1MK.code Q m)) → D.card = Fintype.card B → IsCl χ m D := by
    intro D hl hF hc
    refine ⟨?_, hc⟩
    rw [P1MKB.gammaP_eq_gammaM_swap]
    show D ∈ gammaM Q.chi m
    exact (P1MK.mem_gamma Q m hm).2 ⟨hl, hF⟩
  have hord : Q.chi.order = χ.order := by
    show orderOf ((P1MKB.swapC χ).prod true * (P1MKB.swapC χ).prod false) = orderOf (χ.prod true * χ.prod false)
    rw [P1MKB.swapC_prod, P1MKB.swapC_prod]
    simp only [Bool.not_true, Bool.not_false]
    exact SemiconjBy.orderOf_eq (χ.prod true) (by simp [SemiconjBy, mul_assoc])
  have hhh : P1MK.hh Q = χ.order := hord
  have halt : ∀ (k : ℕ) (e : Bool), (RSIDE.alt Q e k : W) = altProd (χ.prod (!e)) (χ.prod e) k := by
    intro k
    induction k with
    | zero => intro e; rfl
    | succ k ih =>
      intro e
      have h1 : RSIDE.alt Q e (k + 1) = Q.chi.prod e * RSIDE.alt Q (!e) k := rfl
      have h2 : (altProd (χ.prod (!e)) (χ.prod e) (k + 1) : W) = χ.prod (!e) * altProd (χ.prod e) (χ.prod (!e)) k := rfl
      have h3 : Q.chi.prod e = χ.prod (!e) := P1MKB.swapC_prod χ e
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
      · refine ⟨(bool_aux _ _).1 (hJ : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩
        rw [hb, hgrp]
      · rw [hord] at h0
        omega
    · rintro ⟨hc, hb⟩
      refine Or.inr (Or.inl ⟨h1, by rw [hord]; exact h2, ((bool_aux _ _).2 hc : ((!χ.colour i) = false ↔ s % 2 = 1)), ?_⟩)
      rw [← hb, hgrp]
  have hslice : ∀ b : B →₀ ℝ, b ∈ positiveRoots cs → sliceOf χ b = P1MK.slc Q true b := by
    intro b hb
    obtain ⟨h1, h2, i, hi⟩ := P1MK.slc_spec Q hb true
    have hU := (SLC.unitProof_SLC.1 Q (P1MK.Fr true)).2.2.2.2
    have h2' : P1MK.slc Q true b ≤ χ.order := by rw [← hhh]; exact h2
    have hmem : InSlice χ (P1MK.slc Q true b) b := ⟨h1, h2', i, (hslAux _ i b h1 h2').1 hi⟩
    have hset : {s | InSlice χ s b} = {P1MK.slc Q true b} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs1, hs2, j, hj⟩
        exact (hU b s j _ i ((hslAux s j b hs1 hs2).2 hj) hi).1
      · rintro rfl
        exact hmem
    unfold sliceOf
    rw [hset, csInf_singleton]
  have hposb : ∀ a, P1MK.Cod Q m a (P1MK.code Q m a) → P1OF.pos χ m a = P1MK.pos Q true (P1MK.code Q m a) := by
    intro a ha
    rcases ha with ⟨h1, h2, h3, hx⟩ | ⟨i, hi, rfl, hx⟩ | ⟨j, hj, rfl, hx⟩
    · rw [hx]
      have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i hi => P1MK.neg_not_pos Q i (by rw [← hi]; exact h1)
      unfold P1OF.pos P1MK.pos
      rw [if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi), if_neg (by rintro ⟨i, -, hi⟩; exact hn i hi),
        if_neg (by omega), hslice a.1 h1, hhh]
    · rw [hx]
      have hχ : χ.colour i = false := by
        have h : (!χ.colour i) = true := hi
        revert h
        cases χ.colour i <;> simp
      have e1 : ∃ i', χ.colour i' = false ∧ (-simpleRoot i : B →₀ ℝ) = -simpleRoot i' := ⟨i, hχ, rfl⟩
      unfold P1OF.pos P1MK.pos
      dsimp only
      rw [if_pos e1]
      simp
    · rw [hx]
      have hχ : χ.colour j = true := by
        have h : (!χ.colour j) ≠ true := hj
        revert h
        cases χ.colour j <;> simp
      have e1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot i' := by
        rintro ⟨i', hi', he⟩
        have hji := P1MK.simple_inj Q (neg_injective he)
        rw [hji] at hχ
        simp [hχ] at hi'
      have e2 : ∃ j', χ.colour j' = true ∧ (-simpleRoot j : B →₀ ℝ) = -simpleRoot j' := ⟨j, hχ, rfl⟩
      unfold P1OF.pos P1MK.pos
      dsimp only
      rw [if_neg e1, if_pos e2, if_neg (by omega), P1MK.slc_fst Q hj, hhh, Nat.add_sub_cancel]
      ring
  have hMinT : ∀ D, IsCl χ m D → f ⊆ D → P1F3R.MinOver χ m ρ D f →
      ∀ x ∈ D.image (P1MK.code Q m), x ∉ f.image (P1MK.code Q m) → P1MK.Min Q m true (D.image (P1MK.code Q m)) x := by
    intro D hD hfD hMD x hx hxf l hl hlD hlt hF
    obtain ⟨hlabD, -, hinjD, -⟩ := hclD D hD
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
    have hkf : k ∉ f := fun h => hxf (Finset.mem_image_of_mem _ h)
    obtain ⟨a, hcl⟩ : ∃ a, P1MK.Cod Q m a l := ⟨_, P1MK.icode_cod Q m hl⟩
    have hcl' : P1MK.code Q m a = l := P1MK.cod_code Q m hcl
    have haL : a ∈ labelsM cs m := (P1MK.mem_labels Q m hm).2 (by rw [hcl']; exact hcl)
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
      · have heq : (insert a (D.erase k)).image (P1MK.code Q m) =
            insert l ((D.image (P1MK.code Q m)).erase (P1MK.code Q m k)) := by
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
    have he := P1MK.uniq Q m hm (m * P1MK.hh Q + 2) true _ _ (f.image (P1MK.code Q m)) hFD hcD hFC hcC
      (Finset.image_subset_image hfD) (Finset.image_subset_image hfC) (hMinT D hD hfD hMD) (hMinT C hC hfC hMin)
      (fun y hy _ => by have := P1MK.pos_le Q m (hFD.1 y hy); omega)
    have hsub : ∀ (E E' : Finset ((B →₀ ℝ) × ℕ)), (∀ a ∈ E, a ∈ labelsM cs m) → (∀ a ∈ E', a ∈ labelsM cs m) →
        E.image (P1MK.code Q m) = E'.image (P1MK.code Q m) → E ⊆ E' := by
      intro E E' hE hE' hEE a ha
      have hm' : P1MK.code Q m a ∈ E'.image (P1MK.code Q m) := by
        rw [← hEE]
        exact Finset.mem_image_of_mem _ ha
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hm'
      have := P1MK.cod_inj Q m (hcodL a (hE a ha)) (by rw [← hab]; exact hcodL b (hE' b hb))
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
    rw [P1MK.bf_expand Q r (HXRF.lam Q v), P1MK.bf_expand Q r (TWU.lamV χ v), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := U09b2Aux.lam_pair Q v i
    have h2 : 2 * F16.CoxeterMatrix.geometricForm M (F16.simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i := by
      apply LD1Aux.lam_pair
    have h2' : bf Q (simpleRoot i) (TWU.lamV χ v) = v i * TWU.epsCol χ i / 2 := by
      change F16.CoxeterMatrix.geometricForm M (simpleRoot i) (TWU.lamV χ v) = _
      linarith
    rw [P1MK.bf_comm Q (simpleRoot i), h1, h2']
    have hc : Q.chi.colour i = !χ.colour i := rfl
    rw [hc]
    unfold TWU.epsCol
    cases χ.colour i <;> simp <;> ring
  have hperpL : ∀ a, P1MK.Cod Q m a (P1MK.code Q m a) → ∀ r : B →₀ ℝ,
      (bf Q r (P1MK.vec Q m true (P1MK.code Q m a)) = 0 ↔ bf Q r (lamL χ a) = 0) := by
    intro a hc r
    have hx1 : (P1MK.code Q m a).1 = a.1 ∨ (P1MK.code Q m a).1 = -a.1 := by
      rw [P1MK.cod_code Q m hc]
      rcases hc with ⟨_, _, _, hx⟩ | ⟨i, _, ha', hx⟩ | ⟨j, _, ha', hx⟩
      · left; rw [hx]
      · right; rw [hx, ha']; simp
      · right; rw [hx, ha']; simp
    rw [P1MK.vec_perp Q m r]
    have hL : bf Q r (P1MK.L Q true (P1MK.code Q m a).1) = 0 ↔ bf Q r (P1MK.L Q true a.1) = 0 := by
      rcases hx1 with h | h
      · rw [h]
      · rw [h, P1MK.L_neg Q true, P1MK.bf_neg Q, neg_eq_zero]
    rw [hL, P1MK.perp_L Q true r a.1, hlam r a.1, neg_eq_zero]
    rfl
  have hwall : ∀ k ∈ C, wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
      (∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0) ∧
      F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ k) ≠ 0 := by
    intro k hk
    obtain ⟨g, hgpos, hgo, _⟩ := P1MK.wall Q m hFC (Finset.mem_image_of_mem (P1MK.code Q m) hk)
    have hex : ∃ r : B →₀ ℝ, r ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0 :=
      ⟨g, hgpos, fun a ha hak => (hperpL a (hcodL a (hlC a ha)) g).1
        (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hk h))⟩
    have hspec : wallR cs (lamL χ) C k ∈ positiveRoots cs ∧
        ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M (wallR cs (lamL χ) C k) (lamL χ a) = 0 :=
      Classical.epsilon_spec hex
    refine ⟨hspec.1, hspec.2, fun h0 => ?_⟩
    have hz : wallR cs (lamL χ) C k = 0 := by
      refine P1MK.perp_full Q m hFC hcC fun y hy => ?_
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
      refine P1MK.perp_full Q m hFC hcC fun y hy => ?_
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
      exact P1MK.not_both Q hwp hv
  have hdec : ∀ x ∈ PhiP cs χ f, ∃ c : (B →₀ ℝ) × ℕ → ℝ, (∀ k ∈ C \ f, 0 ≤ c k) ∧
      x = ∑ k ∈ C \ f, c k • wallR cs (lamL χ) C k := by
    intro x hx
    obtain ⟨c, g, hcg, hxs⟩ := (P1MK.key_lemma Q m hm hFC hcC (Finset.image_subset_image hfC)
      (hMinT C hC hfC hMin)).2 x hx.1 (fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        exact (hperpL a (hcodL a (hlC a (hfC ha))) x).2 (hx.2 a ha))
    have hkf' : ∀ k ∈ C \ f, P1MK.code Q m k ∉ f.image (P1MK.code Q m) := by
      intro k hk h
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
      exact (Finset.mem_sdiff.1 hk).2 (hiC (hfC hb) (Finset.mem_sdiff.1 hk).1 hbe ▸ hb)
    have hgk : ∀ k ∈ C \ f, g (P1MK.code Q m k) = wallR cs (lamL χ) C k := by
      intro k hk
      obtain ⟨hkC, -⟩ := Finset.mem_sdiff.1 hk
      obtain ⟨-, hgp, hgo⟩ := hcg _ (Finset.mem_image_of_mem _ hkC) (hkf' k hk)
      refine hwuniq k hkC _ hgp fun a ha hak => ?_
      exact (hperpL a (hcodL a (hlC a ha)) _).1 (hgo _ (Finset.mem_image_of_mem _ ha) fun h => hak (hiC ha hkC h))
    have hS : (C.image (P1MK.code Q m)).filter (fun y => y ∉ f.image (P1MK.code Q m)) = (C \ f).image (P1MK.code Q m) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨k, hk, rfl⟩, hy⟩
        exact ⟨k, ⟨hk, fun h => hy ⟨k, h, rfl⟩⟩, rfl⟩
      · rintro ⟨k, ⟨hk, hkf⟩, rfl⟩
        refine ⟨⟨k, hk, rfl⟩, ?_⟩
        rintro ⟨b, hb, hbe⟩
        exact hkf (hiC (hfC hb) hk hbe ▸ hb)
    refine ⟨fun k => c (P1MK.code Q m k), fun k hk =>
      (hcg _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 hk).1) (hkf' k hk)).1, ?_⟩
    rw [hxs, hS, Finset.sum_image (hiC.mono fun z hz => (Finset.mem_sdiff.1 hz).1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hgk k hk]
  have hsign : ∀ x ∈ PhiP cs χ f, ∀ a ∈ C, a ∉ f →
      0 ≤ bf Q x (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a) := by
    intro x hx a ha haf
    obtain ⟨c, hc, hxs⟩ := hdec x hx
    have hval : bf Q x (lamL χ a) = c a * bf Q (wallR cs (lamL χ) C a) (lamL χ a) := by
      rw [hxs, P1MK.bf_sum Q, Finset.sum_eq_single_of_mem a (Finset.mem_sdiff.2 ⟨ha, haf⟩)]
      · rw [P1MK.smul_bf Q]
      · intro b hb hba
        rw [P1MK.smul_bf Q]
        have h0 : bf Q (wallR cs (lamL χ) C b) (lamL χ a) = 0 :=
          (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a ha (Ne.symm hba)
        rw [h0, mul_zero]
    rw [hval, mul_assoc]
    exact mul_nonneg (hc a (Finset.mem_sdiff.2 ⟨ha, haf⟩)) (mul_self_nonneg _)
  have hsub1 : (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) ⊆ PiF cs χ f := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
    obtain ⟨hwp, hwo, hwk⟩ := hwall k hkC
    have hPhi : wallR cs (lamL χ) C k ∈ PhiP cs χ f :=
      ⟨hwp, fun a ha => hwo a (hfC ha) fun h => hkf (h ▸ ha)⟩
    refine ⟨hPhi, ?_⟩
    rintro ⟨s, c, hs, hc, hsum⟩
    have hzero : ∀ x ∈ s, c x ≠ 0 → False := by
      intro x hx hcx
      obtain ⟨hxP, hxr⟩ := hs (Finset.mem_coe.2 hx)
      apply hxr
      rw [Set.mem_singleton_iff]
      refine hwuniq k hkC x hxP.1 fun a ha hak => ?_
      by_cases haf : a ∈ f
      · exact hxP.2 a haf
      · have h1 : bf Q (wallR cs (lamL χ) C k) (lamL χ a) = 0 := hwo a ha hak
        have hsum0 : ∑ y ∈ s, c y * (bf Q y (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a)) = 0 := by
          have h2 : bf Q (∑ y ∈ s, c y • y) (lamL χ a) * bf Q (wallR cs (lamL χ) C a) (lamL χ a) = 0 := by
            rw [← hsum, h1, zero_mul]
          rw [← h2, P1MK.bf_sum Q, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [P1MK.smul_bf Q]
          ring
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
          mul_nonneg (hc y hy) (hsign y (hs (Finset.mem_coe.2 hy)).1 a ha haf)).1 hsum0 x hx
        rcases mul_eq_zero.1 hterm with h | h
        · exact absurd h hcx
        · rcases mul_eq_zero.1 h with h | h
          · exact h
          · exact absurd h (hwall a ha).2.2
    have hz : wallR cs (lamL χ) C k = 0 := by
      rw [hsum]
      refine Finset.sum_eq_zero fun x hx => ?_
      by_cases hcx : c x = 0
      · rw [hcx, zero_smul]
      · exact (hzero x hx hcx).elim
    exact F16.Glue.root_ne_zero cs hwp.1 hz
  have hsub2 : PiF cs χ f ⊆ (↑((C \ f).image (wallR cs (lamL χ) C)) : Set (B →₀ ℝ)) := by
    intro r hr
    by_contra hni
    obtain ⟨c, hc, hrs⟩ := hdec r hr.1
    have hwinj : Set.InjOn (wallR cs (lamL χ) C) ↑(C \ f) := by
      intro a ha b hb he
      by_contra hab
      exact (hwall a (Finset.mem_sdiff.1 ha).1).2.2
        (by rw [he]; exact (hwall b (Finset.mem_sdiff.1 hb).1).2.1 a (Finset.mem_sdiff.1 ha).1 hab)
    apply hr.2
    refine ⟨(C \ f).image (wallR cs (lamL χ) C),
      fun v => ∑ k ∈ (C \ f).filter (fun k => wallR cs (lamL χ) C k = v), c k, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨hkC, hkf⟩ := Finset.mem_sdiff.1 hk
      refine ⟨⟨(hwall k hkC).1, fun a ha => (hwall k hkC).2.1 a (hfC ha) fun h => hkf (h ▸ ha)⟩, fun h => hni ?_⟩
      rw [Set.mem_singleton_iff] at h
      rw [← h]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)
    · intro v _
      exact Finset.sum_nonneg fun k hk => hc k (Finset.mem_filter.1 hk).1
    · rw [Finset.sum_image hwinj, hrs]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : ∑ k' ∈ (C \ f).filter (fun k' => wallR cs (lamL χ) C k' = wallR cs (lamL χ) C k), c k' = c k :=
        Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨hk, rfl⟩)
          fun b hb hbk => absurd (hwinj (Finset.mem_filter.1 hb).1 hk (Finset.mem_filter.1 hb).2) hbk
      beta_reduce
      rw [h1]
  exact ⟨hfirst, Set.Subset.antisymm hsub1 hsub2⟩

end P1MIN5
