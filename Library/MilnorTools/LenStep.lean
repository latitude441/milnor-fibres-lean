/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RootNotBoth

@[expose] public section

/-!
# The gallery of a cluster

HAND PROOF. A cluster `C` has `n` pairwise compatible places `(t, i)` with times from `0` to `h + 1`. Its gallery is `k_0 = 1`, `k_(t+1) = k_t c_t`, where `c_t` is the product of the simple reflections of the places of the time `t` that are not in `C` (the letters of `C`), and
`β_x = k_t α_i` for a place `x = (t, i)`. (1) `kk_uu` and `be_bc` identify `k_t` and `β_x` with the walk of a cluster of an earlier file. (2) `galb`: the walk gives that `β_a`, `a ∈ C`, is a root, that `(β_a)` is the dual basis of the vectors `(l_a)`, and that `k_t ω_i = l_a` for `a = (t, i)` in `C`.
(3) `bij`: the map from a letter to its root is onto the positive roots (`surj`). The two sets have the same number of elements: the roots of the places of the times `0` to `h - 1` are the positive roots,
the times `h` and `h + 1` have `n` places more, and `n` places of the window are in `C`. So the map is a bijection, and the root of each letter is positive.
`pos_at` and `neg_at`: this root is positive in each frame of the gallery up to its own time and negative after it. (4) `partner`: let `a'` replace `a` in `C`. The pairing of `β_a'` with `l_e` for `e ∈ C` is 0 for `e ≠ a`, by the compatibility of `a'` with the other places. So `β_a'` is a
multiple of `β_a`; both are roots, the times are different, and the sign is `+` if `t_a < t_a'` and `-` if `t_a' < t_a`. (5) `galc` puts (3) and (4) together: `β_a'` is positive, it is `β_a` or `-β_a`, and its pairing with `k_t ω_i` is `≥ 0` for `t ≤ t_a'` and `≤ 0` for `t > t_a'`. (6) `mm_flip`,
by induction on the time: the galleries of `C` and of `C - a + a'` agree up to the time `t_a`. After the letter at `a` they differ by the reflection `s` in `β_a`, and at the letter `a'` a second factor `s` cancels the first one. `gald` gives the consequences for the roots: `β'_a' = -β_a`, and `β'_e` is `s β_e`
if `t_a < t_e ≤ t_a'` and `β_e` if not.

FIDELITY. A support file. It states no numbered result of the paper; the numbers in the comments of the definitions only name parts of the argument. `W` is any finite irreducible Coxeter group with any two-colouring, and there is no other hypothesis.
-/


namespace DSHGAL

open F1 F16 F74

open FANPLACE (ip Fs Pl dd ll Fam)

open LASTLETTER (Qa mm)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `C` is a CLUSTER: `n` pairwise compatible places with times in `[0, h + 1]`. -/
def IsCl (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (C : Finset (ℤ × B)) : Prop := Fam χ ω 0 C ∧ C.card = Fintype.card B

/-- `C' = C - a + a'` is a FLIP of the cluster `C`; `a'` is the partner of `a`. -/
def IsFlip (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (C C' : Finset (ℤ × B)) (a a' : ℤ × B) : Prop :=
  IsCl χ ω C ∧ IsCl χ ω C' ∧ a ∈ C ∧ a' ∉ C ∧ C' = insert a' (C.erase a)

/-- `c^C_t`: the product of the (commuting) simple reflections `s_i` over the places `(t, i)` that are not in `C`. -/
noncomputable def cw (χ : Bicolouring cs) (C : Finset (ℤ × B)) (t : ℤ) : W :=
  (Qa cs χ C t).noncommProd cs.simple fun i hi j hj _ => χ.comm i j ((((LASTLETTER.mem_Qa cs χ).1 hi).1 : χ.colour i = decide (t % 2 = 1)).trans
    (((LASTLETTER.mem_Qa cs χ).1 hj).1 : χ.colour j = decide (t % 2 = 1)).symm)

/-- The GALLERY of `C`: `k_t = c^C_0 c^C_1 ⋯ c^C_{t-1}`. -/
noncomputable def kk (χ : Bicolouring cs) (C : Finset (ℤ × B)) : ℕ → W
  | 0 => 1
  | t + 1 => kk χ C t * cw χ C t

/-- `β^C_x = k_t α_i` for a place `x = (t, i)`. -/
noncomputable def be (χ : Bicolouring cs) (C : Finset (ℤ × B)) (x : ℤ × B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (kk χ C x.1.toNat) (simpleRoot x.2)

/-- The orthogonal reflection in a vector `β` of square length two: `v - ⟨β, v⟩ β`. -/
noncomputable def sr (M : CoxeterMatrix B) (β v : B →₀ ℝ) : B →₀ ℝ := v - ip M β v • β

end Defs

/-- LEMMA 2 (b). `(β_a)`, `a ∈ C`, are roots and the dual basis of `(l_a)`, `a ∈ C`; and `k_t ω_i = l_a` for `a = (t, i)` in `C`. -/
def GALB : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ C, IsCl χ ω C → ∀ a ∈ C, be χ C a ∈ roots cs ∧
      (∀ e ∈ C, ip M (be χ C a) (ll χ ω e) = if a = e then 1 else 0) ∧
      F16.CoxeterSystem.geometricRepresentation cs (kk χ C a.1.toNat) ((1 / 2 : ℝ) • ω a.2) = ll χ ω a

/-- LEMMA 2 (c). Let `a'` be the partner of `a`. Then `t_a ≠ t_a'`; the root `k_{t_a'} α_{i'}` of the letter `a'` is positive, and it is `β_a` if `t_a < t_a'` and `-β_a` if
`t_a' < t_a` (so it is `|β_a|`, and `β_a > 0` if and only if `t_a < t_a'`). For all `i` and all `t` with `0 ≤ t ≤ h+2`,
`⟨|β_a|, k_t ω_i⟩` is `≥ 0` if `t ≤ t_a'`, and `≤ 0` if `t > t_a'`. -/
def GALC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ C C' a a', IsFlip χ ω C C' a a' →
      a.1 ≠ a'.1 ∧ be χ C a' ∈ positiveRoots cs ∧ (a.1 < a'.1 → be χ C a' = be χ C a) ∧ (a'.1 < a.1 → be χ C a' = -be χ C a) ∧
      ∀ t : ℕ, t ≤ χ.order + 2 → ∀ i,
        ((t : ℤ) ≤ a'.1 → 0 ≤ ip M (be χ C a') (F16.CoxeterSystem.geometricRepresentation cs (kk χ C t) ((1 / 2 : ℝ) • ω i))) ∧
        (a'.1 < t → ip M (be χ C a') (F16.CoxeterSystem.geometricRepresentation cs (kk χ C t) ((1 / 2 : ℝ) • ω i)) ≤ 0)

/-- LEMMA 2 (d). Let `t_a < t_a'`, and let `s` be the reflection in `β_a`. Then `k'_t = s k_t` for `t_a < t ≤ t_a'`, and `k'_t = k_t` for the other `t`. Further
`β'_{a'} = -β_a`, and for `e ∈ C - a`: `β'_e = s β_e` if `t_a < t_e ≤ t_a'`, and `β'_e = β_e` otherwise. -/
def GALD : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ C C' a a', IsFlip χ ω C C' a a' → a.1 < a'.1 →
      (∀ (t : ℕ) (v : B →₀ ℝ), F16.CoxeterSystem.geometricRepresentation cs (kk χ C' t) v =
        if a.1 < t ∧ (t : ℤ) ≤ a'.1 then sr M (be χ C a) (F16.CoxeterSystem.geometricRepresentation cs (kk χ C t) v)
        else F16.CoxeterSystem.geometricRepresentation cs (kk χ C t) v) ∧
      be χ C' a' = -be χ C a ∧ ∀ e ∈ C.erase a, be χ C' e = if a.1 < e.1 ∧ e.1 ≤ a'.1 then sr M (be χ C a) (be χ C e) else be χ C e

end DSHGAL

namespace DSHGAL

open F1 F16 F74 FANPLACE LASTLETTER

section Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {s : ℤ} {C C' : Finset (ℤ × B)}

theorem uu_ap (k : ℕ) (v : B →₀ ℝ) : ρ (uu cs χ s C k ∅) v = ρ (mm cs χ s C k) (ρ (Fs χ (s + k)) v) := by
  unfold uu; rw [mulA, mulA, Re_ap cs χ (by simp), Rr_empty]

theorem bc_eq {k : ℕ} {x : ℤ × B} (h : s + k = x.1) : bc cs χ s C x = ρ (mm cs χ s C k) (dd χ x) := by
  unfold bc; rw [show (x.1 - s).toNat = k by omega]

/-- the root of a letter -/
theorem uu_root {k : ℕ} {Q : Finset B} (hQ : ∀ j ∈ Q, Pl χ (s + k, j)) {i : B} (hi : Pl χ (s + k, i)) (hiQ : i ∉ Q) :
    ρ (uu cs χ s C k Q) (simpleRoot i) = bc cs χ s C (s + k, i) := by
  rw [bc_eq cs χ (k := k) rfl]
  unfold uu
  rw [mulA, mulA, Re_ap cs χ hQ]
  congr 1
  unfold Rr
  rw [Finset.sum_eq_zero, sub_zero]; rfl
  intro j hj
  have := dd_orth cs χ (hQ j hj) hi
  rw [ite_eq_right (by rintro rfl; exact hiQ hj)] at this
  show ip M (dd χ (s + k, j)) (dd χ (s + k, i)) • _ = _
  rw [this, zero_smul]

section Clu

variable (hC : Fam χ ω s C) (hn : C.card = Fintype.card B)

/-- the letters of `C`: the places of the window that are not in `C` -/
def Lt (s : ℤ) (C : Finset (ℤ × B)) (x : ℤ × B) : Prop := Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1 ∧ x ∉ C

theorem lt_of {k : ℕ} (hk : k ≤ χ.order + 1) {i : B} (hi : i ∈ Qa cs χ C (s + k)) : Lt cs χ s C (s + k, i) :=
  ⟨((mem_Qa cs χ).1 hi).1, by simp, by simp only; omega, ((mem_Qa cs χ).1 hi).2⟩

include hM hω hC hn in
theorem surj {β : B →₀ ℝ} (hβ : β ∈ roots cs) (hp : Ps cs (Fs χ s) β) : ∃ x, Lt cs χ s C x ∧ bc cs χ s C x = β := by
  have key := walk_ind cs χ hM hω hC hn (P := fun _ u => Ps cs u β → ∃ x, Lt cs χ s C x ∧ bc cs χ s C x = β)
    (fun h => absurd (ps_not_both cs _ hβ h (ps_w0 cs hp)) id) (fun k u _ h => h) (fun k Q i hk hQ hi hiQ h hu => by
      by_cases he : β = ρ (uu cs χ s C k Q) (simpleRoot i)
      · exact ⟨(s + k, i), lt_of cs χ hk hi, by rw [he, uu_root cs χ (fun j hj => Qa_pl cs χ _ j (hQ hj)) (Qa_pl cs χ _ i hi) hiQ]⟩
      · exact h (ps_step cs hβ hu he))
  exact (key 0 (by omega)).1 (by rw [uu_zero]; exact hp)

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem pl_or [Fintype B] (t : ℤ) (j : B) : Pl χ (t, j) ∨ Pl χ (t + 1, j) := by
  unfold Pl; simp only
  by_cases h : t % 2 = 1
  · have h' : ¬ (t + 1) % 2 = 1 := by omega
    simp only [h, h', decide_true, decide_false]; cases χ.colour j <;> simp
  · have h' : (t + 1) % 2 = 1 := by omega
    simp only [h, h', decide_true, decide_false]; cases χ.colour j <;> simp

omit [Fintype B] [DecidableEq B] [Finite W] in
theorem pl_par [Fintype B] {t t' : ℤ} {j : B} (h : Pl χ (t, j)) (h' : Pl χ (t', j)) : t % 2 = 1 ↔ t' % 2 = 1 :=
  decide_eq_decide.1 ((h : χ.colour j = _).symm.trans h')

include hM hω hC hn in
/-- the letters of `C` and the positive roots of the frame `s` correspond to each other, by counting -/
theorem bij : (∀ x, Lt cs χ s C x → Ps cs (Fs χ s) (bc cs χ s C x)) ∧ ∀ x y, Lt cs χ s C x → Lt cs χ s C y → bc cs χ s C x = bc cs χ s C y → x = y := by
  classical
  let P0 : Finset (ℤ × B) := (Finset.Icc s (s + χ.order - 1) ×ˢ Finset.univ).filter (Pl χ)
  let P1 : Finset (ℤ × B) := (Finset.Icc (s + χ.order) (s + χ.order + 1) ×ˢ Finset.univ).filter (Pl χ)
  let PP : Finset (ℤ × B) := (Finset.Icc s (s + χ.order + 1) ×ˢ Finset.univ).filter (Pl χ)
  have m0 : ∀ x, x ∈ P0 ↔ (s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1) ∧ Pl χ x := fun x => by simp [P0, Finset.mem_product]
  have m1 : ∀ x, x ∈ P1 ↔ (s + χ.order ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) ∧ Pl χ x := fun x => by simp [P1, Finset.mem_product]
  have mP : ∀ x, x ∈ PP ↔ (s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) ∧ Pl χ x := fun x => by simp [PP, Finset.mem_product]
  obtain ⟨-, -, hF, hI⟩ := FANPLACE.frame B W M cs hM χ ω hω s
  have c1 : P1.card = Fintype.card B := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun x _ => x.2) (fun _ _ => Finset.mem_univ _) (fun x hx y hy e => ?_) fun j _ => ?_
    · obtain ⟨⟨a1, a2⟩, a3⟩ := (m1 x).1 hx
      obtain ⟨⟨b1, b2⟩, b3⟩ := (m1 y).1 hy
      obtain ⟨t, i⟩ := x; obtain ⟨t', i'⟩ := y
      simp only at e a1 a2 b1 b2; subst e
      have := pl_par cs χ a3 b3
      have : t = t' := by omega
      rw [this]
    · rcases pl_or cs χ (s + χ.order) j with h | h
      · exact ⟨_, (m1 _).2 ⟨⟨le_rfl, by simp⟩, h⟩, rfl⟩
      · exact ⟨_, (m1 _).2 ⟨⟨by simp, le_rfl⟩, h⟩, rfl⟩
  have c2 : PP.card = P0.card + P1.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun x h0 h1 => by have := ((m0 x).1 h0).1.2; have := ((m1 x).1 h1).1.1; omega)]
    congr 1; ext x
    rw [Finset.mem_union, m0, m1, mP]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      by_cases h : x.1 ≤ s + χ.order - 1
      · exact Or.inl ⟨⟨a1, h⟩, a3⟩
      · exact Or.inr ⟨⟨by omega, a2⟩, a3⟩
    · rintro (⟨⟨a1, a2⟩, a3⟩ | ⟨⟨a1, a2⟩, a3⟩)
      · exact ⟨⟨a1, by omega⟩, a3⟩
      · exact ⟨⟨by omega, a2⟩, a3⟩
  have hsub : C ⊆ PP := fun x hx => (mP x).2 ⟨(hC.1 x hx).2, (hC.1 x hx).1⟩
  have c3 : (PP \ C).card = P0.card := by rw [Finset.card_sdiff_of_subset hsub]; omega
  have mL : ∀ x, x ∈ PP \ C ↔ Lt cs χ s C x := fun x => by rw [Finset.mem_sdiff, mP]; unfold Lt; tauto
  have hpos : ∀ x ∈ P0, Ps cs (Fs χ s) (dd χ x) := fun x hx => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := (m0 x).1 hx
    obtain ⟨b, hb, e⟩ := (hF (dd χ x)).2 ⟨x, a3, a1, a2, rfl⟩
    unfold Ps; rw [e, inv_ap]; exact hb.2
  have h1 : P0.image (dd χ) ⊆ (PP \ C).image (bc cs χ s C) := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨y, hy, e⟩ := surj cs χ hM hω hC hn (dd_root cs χ x) (hpos x hx)
    exact Finset.mem_image.2 ⟨y, (mL y).2 hy, e⟩
  have h2 : (P0.image (dd χ)).card = P0.card := Finset.card_image_of_injOn fun x hx y hy e => by
    obtain ⟨⟨a1, a2⟩, a3⟩ := (m0 x).1 hx
    obtain ⟨⟨b1, b2⟩, b3⟩ := (m0 y).1 hy
    exact hI x y a3 b3 a1 a2 b1 b2 e
  have h3 := Finset.card_le_card h1
  have h4 : ((PP \ C).image (bc cs χ s C)).card ≤ (PP \ C).card := Finset.card_image_le
  have h5 := Finset.eq_of_subset_of_card_le h1 (by omega)
  have h6 : Set.InjOn (bc cs χ s C) (PP \ C : Finset (ℤ × B)) := Finset.card_image_iff.1 (by omega)
  refine ⟨fun x hx => ?_, fun x y hx hy e => h6 (Finset.mem_coe.2 ((mL x).2 hx)) (Finset.mem_coe.2 ((mL y).2 hy)) e⟩
  have h7 : bc cs χ s C x ∈ P0.image (dd χ) := by rw [h5]; exact Finset.mem_image_of_mem _ ((mL x).2 hx)
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 h7
  rw [← e]; exact hpos y hy

include hM hω hC hn in
theorem pos_at {x : ℤ × B} (hx : Lt cs χ s C x) : ∀ k : ℕ, s + k ≤ x.1 → ∀ T ⊆ Qa cs χ C (s + k), (s + k = x.1 → x.2 ∉ T) → Ps cs (uu cs χ s C k T) (bc cs χ s C x) := by
  have hβ := bc_root cs χ (s := s) C x
  have key : ∀ k : ℕ, s + k ≤ x.1 → Ps cs (uu cs χ s C k ∅) (bc cs χ s C x) → ∀ T ⊆ Qa cs χ C (s + k), (s + k = x.1 → x.2 ∉ T) → Ps cs (uu cs χ s C k T) (bc cs χ s C x) := by
    intro k hk h0 T
    induction T using Finset.induction_on with
    | empty => exact fun _ _ => h0
    | insert i T hi ih =>
      intro hT hxT
      rw [uu_insert cs χ k hi fun j hj => Qa_pl cs χ _ j (hT hj)]
      refine ps_step cs hβ (ih (fun j hj => hT (Finset.mem_insert_of_mem hj)) fun e h' => hxT e (Finset.mem_insert_of_mem h')) fun e => ?_
      rw [uu_root cs χ (fun j hj => Qa_pl cs χ _ j (hT (Finset.mem_insert_of_mem hj))) (Qa_pl cs χ _ i (hT (Finset.mem_insert_self _ _))) hi] at e
      have h1 := (bij cs χ hM hω hC hn).2 _ _ hx (lt_of cs χ (by have := hx.2.2.1; omega) (hT (Finset.mem_insert_self _ _))) e
      exact hxT (by rw [h1]) (by rw [h1]; exact Finset.mem_insert_self _ _)
  intro k
  induction k with
  | zero => intro hk; exact key 0 hk (by rw [uu_zero]; exact (bij cs χ hM hω hC hn).1 x hx)
  | succ k ih =>
    intro hk
    refine key (k + 1) hk ?_
    rw [← uu_next cs χ hC]
    exact ih (by push_cast at hk; omega) _ subset_rfl fun e => by push_cast at hk; omega

include hM hω hC hn in
theorem neg_at {x : ℤ × B} (hx : Lt cs χ s C x) (k : ℕ) (hk : k ≤ χ.order + 2) (h : x.1 < s + k) : Ps cs (uu cs χ s C k ∅) (-bc cs χ s C x) := by
  have hβ := bc_root cs χ (s := s) C x
  refine (walk_ind cs χ hM hω hC hn (P := fun k u => x.1 < s + k → Ps cs u (-bc cs χ s C x)) (fun _ => ps_w0 cs ((bij cs χ hM hω hC hn).1 x hx))
    (fun k u _ h hk => h (by push_cast; omega)) (fun k Q i hk hQ hi hiQ h hlt => ?_) k hk).1 h
  have h3 := h hlt
  have h4 : -bc cs χ s C x ≠ ρ (uu cs χ s C k Q * cs.simple i) (simpleRoot i) := fun e => by
    have e1 : ρ (cs.simple i) (simpleRoot i : B →₀ ℝ) = -simpleRoot i := by rw [simple_ap, ip_al cs]; module
    rw [mulA, e1, map_neg, neg_inj, uu_root cs χ (fun j hj => Qa_pl cs χ _ j (hQ hj)) (Qa_pl cs χ _ i hi) hiQ] at e
    have := (bij cs χ hM hω hC hn).2 _ _ hx (lt_of cs χ hk hi) e
    rw [this] at hlt; exact lt_irrefl _ hlt
  have h5 := ps_step cs (neg_root cs hβ) h3 h4
  rwa [mul_assoc, cs.simple_mul_simple_self, mul_one] at h5

include hω in
theorem ps_om {w : W} {β : B →₀ ℝ} (h : Ps cs w β) (i : B) : 0 ≤ ip M β (ρ w ((1 / 2 : ℝ) • ω i)) := by
  rw [← ip_adj, ip_om hω]; exact h i

include hM hω hC in
theorem bc_ll {x : ℤ × B} (hx : Pl χ x) (hs : s ≤ x.1) {e : ℤ × B} (he : e ∈ C) :
    (x.1 ≤ e.1 → ip M (bc cs χ s C x) (ll χ ω e) = ip M (dd χ x) (ll χ ω e)) ∧ (e.1 < x.1 → ip M (bc cs χ s C x) (ll χ ω e) = -ip M (dd χ e) (ll χ ω x)) := by
  have hk : (s + ((x.1 - s).toNat : ℤ)) = x.1 := by omega
  rw [bc_eq cs χ hk]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · conv_lhs => rw [← mm_late cs χ hC he (k := (x.1 - s).toNat) (by omega), ip_rep]
  · conv_lhs => rw [← mm_early cs χ hM hω hC he (x.1 - s).toNat (by omega), ip_rep, n4b cs χ hM hω hx (hC.1 e he).1]

include hM hω hC hn in
theorem partner {a a' : ℤ × B} (ha : a ∈ C) (ha' : a' ∉ C) (hC' : Fam χ ω s (insert a' (C.erase a))) :
    a.1 ≠ a'.1 ∧ (a.1 < a'.1 → bc cs χ s C a' = bc cs χ s C a) ∧ (a'.1 < a.1 → bc cs χ s C a' = -bc cs χ s C a) := by
  have hx := hC'.1 a' (Finset.mem_insert_self _ _)
  have hb : ∀ {e : ℤ × B}, e ∈ C → _ := fun {e} he => bc_ll cs χ hM hω hC hx.1 hx.2.1 (e := e) he
  have ho : ∀ e ∈ C, e ≠ a → ip M (bc cs χ s C a') (ll χ ω e) = 0 := fun e he hne => by
    have h1 : e ∈ insert a' (C.erase a) := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, he⟩)
    have h2 : a' ∈ insert a' (C.erase a) := Finset.mem_insert_self _ _
    have h3 : e ≠ a' := by rintro rfl; exact ha' he
    rcases le_or_gt a'.1 e.1 with h | h
    · rw [(hb he).1 h, hC'.2 e h1 a' h2 h3 h]
    · rw [(hb he).2 h, hC'.2 a' h2 e h1 h3.symm h.le, neg_zero]
  have h1 := exp_bc cs χ hM hω hC hn (bc cs χ s C a')
  rw [Finset.sum_eq_single a (fun c hc hne => by rw [ho c hc hne, zero_smul]) (fun h => absurd ha h)] at h1
  obtain ⟨r, hr⟩ : ∃ r, r = ip M (bc cs χ s C a') (ll χ ω a) := ⟨_, rfl⟩
  rw [← hr] at h1
  have h2 : r * r = 1 := by
    have h3 := ip_root cs (bc_root cs χ (s := s) C a')
    rw [h1, ip_smul, ip_smul_r, ip_root cs (bc_root cs χ (s := s) C a)] at h3
    linarith
  have hap := hC.1 a ha
  rcases lt_trichotomy a.1 a'.1 with h | h | h
  · have h3 : 0 ≤ r := by rw [hr, (hb ha).2 h]; linarith [n2 cs χ hM hω hap.1 hx.1 (by omega) (by omega)]
    have h4 : r = 1 := by nlinarith
    exact ⟨h.ne, fun _ => by rw [h1, h4, one_smul], fun h' => absurd h' (by omega)⟩
  · have h3 : r = 0 := by rw [hr, (hb ha).1 h.ge, n1e cs χ hM hω hx.1 hap.1 h.symm, ite_eq_right (by rintro rfl; exact ha' ha)]
    rw [h3] at h2; norm_num at h2
  · have h3 : r ≤ 0 := by rw [hr, (hb ha).1 h.le]; exact n2 cs χ hM hω hx.1 hap.1 (by omega) (by omega)
    have h4 : r = -1 := by nlinarith
    exact ⟨h.ne', fun h' => absurd h' (by omega), fun _ => by rw [h1, h4, neg_one_smul]⟩

end Clu

theorem sr_ap (g : W) (d v : B →₀ ℝ) : ρ g (sr M d v) = sr M (ρ g d) (ρ g v) := by unfold sr; rw [map_sub, map_smul, ip_rep]

omit [Group W] [Finite W] in
theorem sr_sr {β : B →₀ ℝ} (h : ip M β β = 2) (v : B →₀ ℝ) : sr M β (sr M β v) = v := by
  unfold sr; rw [ip_sub', ip_smul_r, h]; module

omit [Group W] [Finite W] in
theorem sr_neg (β v : B →₀ ℝ) : sr M (-β) v = sr M β v := by unfold sr; rw [ip_neg]; module

omit [Group W] [Finite W] in
theorem sr_self {β : B →₀ ℝ} (h : ip M β β = 2) : sr M β β = -β := by unfold sr; rw [h]; module

theorem Rr_sr {r : ℤ} {Q : Finset B} {i : B} (hi : i ∉ Q) (hQ : ∀ j ∈ insert i Q, Pl χ (r, j)) (v : B →₀ ℝ) :
    Rr cs χ r (insert i Q) v = sr M (dd χ (r, i)) (Rr cs χ r Q v) := by
  unfold sr
  rw [ip_Rr cs χ (fun j hj => hQ j (Finset.mem_insert_of_mem hj)) (hQ i (Finset.mem_insert_self _ _)), ite_eq_right hi]
  unfold Rr; rw [Finset.sum_insert hi]; abel

omit [DecidableEq B] in
theorem mem_Cn' [DecidableEq B] {r : ℤ} {i : B} : i ∈ Cn C r ↔ (r, i) ∈ C := by simp [Cn]

/-- one step of the walk with one letter more -/
theorem mm_step (hP : ∀ x ∈ C, Pl χ x) (k : ℕ) {Q : Finset B} {i : B} (hi : i ∉ Q) (e : Cn C (s + k) = insert i Q) (v : B →₀ ℝ) :
    ρ (mm cs χ s C (k + 1)) v = sr M (bc cs χ s C (s + k, i)) (ρ (mm cs χ s C k) (Rr cs χ (s + k) Q v)) := by
  have hp : ∀ j ∈ insert i Q, Pl χ (s + k, j) := fun j hj => hP _ (mem_Cn'.1 (e ▸ hj))
  show ρ (mm cs χ s C k * Re cs χ (s + k) (Cn C (s + k))) v = _
  rw [mulA, e, Re_ap cs χ hp, Rr_sr cs χ hi hp, sr_ap, ← bc_eq cs χ (k := k) rfl]

theorem mm_flip (hP : ∀ x ∈ C, Pl χ x) (hP' : ∀ x ∈ C', Pl χ x) (hs : ∀ x ∈ C, s ≤ x.1) {a a' : ℤ × B} (ha : a ∈ C) (ha' : a' ∉ C) (e : C' = insert a' (C.erase a)) (hlt : a.1 < a'.1)
    (hb : bc cs χ s C a' = bc cs χ s C a) : ∀ (k : ℕ) (v : B →₀ ℝ), ρ (mm cs χ s C' k) v =
      if a.1 < s + k ∧ s + k ≤ a'.1 then sr M (bc cs χ s C a) (ρ (mm cs χ s C k) v) else ρ (mm cs χ s C k) v := by
  have h2 := ip_root cs (bc_root cs χ (s := s) C a)
  have hC' : ∀ r i, (r, i) ∈ C' ↔ ((r, i) = a' ∨ ((r, i) ≠ a ∧ (r, i) ∈ C)) := fun r i => by rw [e, Finset.mem_insert, Finset.mem_erase]
  have hsame : ∀ r, r ≠ a.1 → r ≠ a'.1 → Cn C' r = Cn C r := fun r h1 h2 => by
    ext i; rw [mem_Cn', mem_Cn', hC']
    constructor
    · rintro (h | h)
      · exact absurd (congrArg Prod.fst h) h2
      · exact h.2
    · exact fun h => Or.inr ⟨fun h' => h1 (congrArg Prod.fst h'), h⟩
  have hS : ∀ (D : Finset (ℤ × B)) (hD : ∀ x ∈ D, Pl χ x) (k : ℕ) (v : B →₀ ℝ), ρ (mm cs χ s D (k + 1)) v = ρ (mm cs χ s D k) (Rr cs χ (s + k) (Cn D (s + k)) v) := fun D hD k v => by
    show ρ (mm cs χ s D k * Re cs χ (s + k) (Cn D (s + k))) v = _
    rw [mulA, Re_ap cs χ fun j hj => hD _ (mem_Cn'.1 hj)]
  intro k
  induction k with
  | zero => intro v; rw [ite_eq_right (by have := hs a ha; push_cast; omega)]; rfl
  | succ k ih =>
    intro v
    have hsa := hs a ha
    by_cases c1 : s + k = a.1
    · have hi : a.2 ∉ Cn C' (s + k) := fun h => by
        rcases (hC' _ _).1 (mem_Cn'.1 h) with h | h
        · have := congrArg Prod.fst h; simp only at this; omega
        · exact h.1 (Prod.ext c1 rfl)
      have hc : Cn C (s + k) = insert a.2 (Cn C' (s + k)) := by
        ext i; rw [Finset.mem_insert, mem_Cn', mem_Cn', hC']
        constructor
        · intro h
          by_cases h' : i = a.2
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨fun h'' => h' (congrArg Prod.snd h''), h⟩)
        · rintro (rfl | h | h)
          · rw [c1]; exact ha
          · have := congrArg Prod.fst h; simp only at this; omega
          · exact h.2
      rw [ite_eq_left (by push_cast; omega), mm_step cs χ hP k hi hc, show ((s + k : ℤ), a.2) = a from Prod.ext c1 rfl, sr_sr h2, hS C' hP', ih, ite_eq_right (by omega)]
    by_cases c2 : s + k = a'.1
    · have hi : a'.2 ∉ Cn C (s + k) := fun h => ha' (by have := mem_Cn'.1 h; rwa [show ((s + k : ℤ), a'.2) = a' from Prod.ext c2 rfl] at this)
      have hc : Cn C' (s + k) = insert a'.2 (Cn C (s + k)) := by
        ext i; rw [Finset.mem_insert, mem_Cn', mem_Cn', hC']
        constructor
        · rintro (h | h)
          · exact Or.inl (congrArg Prod.snd h)
          · exact Or.inr h.2
        · rintro (rfl | h)
          · exact Or.inl (Prod.ext c2 rfl)
          · exact Or.inr ⟨fun h' => c1 (congrArg Prod.fst h'), h⟩
      have hb' : bc cs χ s C' (s + k, a'.2) = -bc cs χ s C a := by
        rw [show ((s + k : ℤ), a'.2) = a' from Prod.ext c2 rfl, bc_eq cs χ c2, ih, ite_eq_left (by omega), ← bc_eq cs χ c2, hb, sr_self h2]
      rw [ite_eq_right (by push_cast; omega), mm_step cs χ hP' k hi hc, hb', sr_neg, ih, ite_eq_left (by omega), sr_sr h2, hS C hP]
    · rw [hS C' hP', hS C hP, hsame _ c1 c2, ih]
      by_cases h : a.1 < s + k ∧ s + k ≤ a'.1
      · rw [ite_eq_left h, ite_eq_left (by push_cast; omega)]
      · rw [ite_eq_right h, ite_eq_right (by push_cast; omega)]

end Gen

section Kk

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

variable {C C' : Finset (ℤ × B)}

theorem uu_prod (k : ℕ) (Q : Finset B) : (∀ j ∈ Q, Pl χ (0 + k, j)) → ∀ hc, uu cs χ 0 C k Q = uu cs χ 0 C k ∅ * Q.noncommProd cs.simple hc := by
  induction Q using Finset.induction_on with
  | empty => intro _ _; rw [Finset.noncommProd_empty, mul_one]
  | insert i Q hi ih => intro hQ hc; rw [Finset.noncommProd_insert_of_notMem' _ _ _ _ hi, ← mul_assoc, ← ih fun j hj => hQ j (Finset.mem_insert_of_mem hj)]; exact uu_insert cs χ k hi hQ

theorem kk_uu (hC : Fam χ ω 0 C) : ∀ k : ℕ, kk χ C k = uu cs χ 0 C k ∅ := by
  intro k
  induction k with
  | zero => rw [uu_zero, Fs_zero]; rfl
  | succ k ih =>
    have hc : ((Qa cs χ C (0 + k) : Finset B) : Set B).Pairwise (Function.onFun Commute cs.simple) := fun i hi j hj _ =>
      χ.comm i j (((mem_Qa cs χ).1 hi).1.trans ((mem_Qa cs χ).1 hj).1.symm)
    rw [← uu_next cs χ hC, uu_prod cs χ k _ (Qa_pl cs χ _) hc, ← ih]
    show _ * cw χ C k = _
    unfold cw; congr 2; simp

theorem be_bc (hC : Fam χ ω 0 C) {x : ℤ × B} (hx : Pl χ x) (h0 : 0 ≤ x.1) : be χ C x = bc cs χ 0 C x := by
  have h : (0 + (x.1.toNat : ℤ)) = x.1 := by omega
  unfold be; rw [kk_uu cs χ hC, uu_root cs χ (by simp) (by rw [h]; exact hx) (by simp), h]

theorem ps_one {β : B →₀ ℝ} : Ps cs (Fs χ 0) β ↔ IsNonneg β := by unfold Ps; rw [Fs_zero, inv_one, F16.Glue.geometricRepresentation_one_apply]

theorem galb : GALB := by
  intro B W _ _ M _ _ cs hM χ ω hω C ⟨hC, hn⟩ a ha
  have hp := hC.1 a ha
  rw [be_bc cs χ hC hp.1 hp.2.1]
  refine ⟨bc_root cs χ C a, fun e he => bc_dual cs χ hM hω hC ha he, ?_⟩
  have h : (0 + (a.1.toNat : ℤ)) = a.1 := by have := hp.2.1; omega
  rw [kk_uu cs χ hC, uu_ap, h]
  exact mm_late cs χ hC ha (by omega)

theorem galc : GALC := by
  rintro B W _ _ M _ _ cs hM χ ω hω C C' a a' ⟨⟨hC, hn⟩, ⟨hC', -⟩, ha, ha', rfl⟩
  have hx := hC'.1 a' (Finset.mem_insert_self _ _)
  have hp := hC.1 a ha
  have hL : Lt cs χ 0 C a' := ⟨hx.1, hx.2.1, hx.2.2, ha'⟩
  obtain ⟨h1, h2, h3⟩ := partner cs χ hM hω hC hn ha ha' hC'
  rw [be_bc cs χ hC hx.1 hx.2.1, be_bc cs χ hC hp.1 hp.2.1]
  refine ⟨h1, ⟨bc_root cs χ C a', (ps_one cs χ).1 ((bij cs χ hM hω hC hn).1 a' hL)⟩, h2, h3, fun t ht i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [kk_uu cs χ hC]
    exact ps_om cs hω (pos_at cs χ hM hω hC hn hL t (by omega) ∅ (Finset.empty_subset _) fun _ => Finset.notMem_empty _) i
  · rw [kk_uu cs χ hC]
    have := ps_om cs hω (neg_at cs χ hM hω hC hn hL t ht (by omega)) i
    rw [ip_neg] at this; linarith

theorem gald : GALD := by
  rintro B W _ _ M _ _ cs hM χ ω hω C C' a a' ⟨⟨hC, hn⟩, ⟨hC', -⟩, ha, ha', e⟩ hlt
  have hC2 := hC'
  rw [e] at hC2
  have hx := hC2.1 a' (Finset.mem_insert_self _ _)
  have hp := hC.1 a ha
  have hb := (partner cs χ hM hω hC hn ha ha' hC2).2.1 hlt
  have hf := mm_flip cs χ (s := 0) (fun x hx => (hC.1 x hx).1) (fun x hx => (hC'.1 x hx).1) (fun x hx => (hC.1 x hx).2.1) ha ha' e hlt hb
  have h2 := ip_root cs (bc_root cs χ (s := 0) C a)
  have hbc : ∀ x : ℤ × B, 0 ≤ x.1 → bc cs χ 0 C' x = if a.1 < x.1 ∧ x.1 ≤ a'.1 then sr M (bc cs χ 0 C a) (bc cs χ 0 C x) else bc cs χ 0 C x := fun x h0 => by
    have h : (0 + (x.1.toNat : ℤ)) = x.1 := by omega
    rw [bc_eq cs χ h, hf, h, ← bc_eq cs χ h]
  rw [be_bc cs χ hC hp.1 hp.2.1, be_bc cs χ hC' hx.1 hx.2.1]
  refine ⟨fun t v => ?_, ?_, fun f hf' => ?_⟩
  · rw [kk_uu cs χ hC, kk_uu cs χ hC', uu_ap, uu_ap, hf, zero_add]
  · rw [hbc _ hx.2.1, ite_eq_left ⟨hlt, le_rfl⟩, hb, sr_self h2]
  · have hq := hC.1 f (Finset.mem_of_mem_erase hf')
    rw [be_bc cs χ hC hq.1 hq.2.1, be_bc cs χ hC' hq.1 hq.2.1, hbc _ hq.2.1]

end Kk

end DSHGAL
