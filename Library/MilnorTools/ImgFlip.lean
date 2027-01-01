/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.AddComm

@[expose] public section

/-!
# Labels that flips keep agree at all facets

HAND PROOF. Let `lam v A` be a label for each facet `A` and each vertex `v` of `A`. The labels of `A` agree if they are equal at all vertices of `A` (`Agree`). `ALLAGREE` has three hypotheses: (a) a flip that replaces one vertex of `A` keeps the relation "equal label" between two other vertices (`FLIPKEEP`); (b) for one `p ≤ m`
the labels agree at the facets over the clusters `Far s p`, whose places are the places of the time `s` and those of the time `s - 1 - p h`; (c) at a facet over a belt cluster, if the labels agree among the vertices of each of the two times, then some vertex of the one time has the label of some vertex of the other time (`BELT`).
The claim is that the labels agree at every facet. The rank is at least `3` and `m ≥ 1`.
(1) `img_flip`: two clusters given by lists of places that differ in one node, with the new place at most `h` later and a negative bracket, are joined by a flip. `eq2_flip`: by (a) the relation "equal label at `a₁` and `a₂`" passes through a flip at a third place.
(2) `mx_eq`, `far_eq`, `time_eq`: move the places of the time `s - 1` back by steps of `h`, one node at a time (induction on the number of steps). Each step is a flip by (1), so two places of the time `s` have equal labels over `Far s k` for one `k` if and only if they have for each `k ≤ m`. By (b) they have for `k = p`, so they have for each `k`.
(3) `belt_eq`: `Far s m` and `Far (s+1) 0` are the belt cluster of the times `s`, `s + 1`. So by (2) the labels agree in each of the two times, and by (c) they agree at all vertices.
(4) `jt_step`, `jt_eq`, `jt_agree`: a joint is the belt cluster with the nodes of a set `J` moved from the time `s` to `s + 2`. By (1) each such move keeps the relation between two other places. By induction on `J`, starting from the belt of `s`, and on the complement of `J`, starting from the belt of `s + 1`, each place of the time `s` or `s + 2` has the label of a
place of the time `s + 1`. So the labels agree at all facets over the joints.
(5) `allagree`: by the induction principle `TUBE.percf` it is enough that the labels agree at `A` if they agree at the two facets `A₁`, `A₂` that come from `A` by flips at two different vertices `v_a`, `v_b`. As the rank is at least `3`, `A` has a vertex `v_c` different from both. By (a) and the flip at `v_a`, all vertices but `v_a` have the label of `v_c`; by the
flip at `v_b`, all vertices but `v_b` have it. So all have it.

FIDELITY. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace EVEN

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the `m`-cluster with the labels at the time `s` and the labels at the time `s - 1 - k h`, `0 ≤ k ≤ m`; `s = 0`: `TUBE.Pos`. For `k = 0`, `k = m` it is a belt cluster; for `k = m/2`, `m` even, its facets are the chambers. -/
def Far {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (k : ℕ) : Set (ℤ × B) := {x | ∃ y, IsPl χ y ∧ (y.1 = s ∨ y.1 = s - 1 - (k : ℤ) * χ.order) ∧ SL χ st m y x}

/-- **the labels of `A` agree**: `lam v A` is a "cell", given for each facet `A` and each vertex `v` of `A` -/
def Agree {Z : Type} (lam : Vx B → Set (Vx B) → Z) (A : Set (Vx B)) : Prop := ∀ v ∈ A, ∀ v' ∈ A, lam v A = lam v' A

/-- **FLIPS KEEP AGREEMENT**: `A'` is the next facet after `A`, `b` is the vertex of `A` that is replaced. Two other vertices `v, v'` of `A` have equal labels at `A` if and only if they have equal labels at `A'`. -/
def FLIPKEEP {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) {Z : Type} (lam : Vx B → Set (Vx B) → Z) : Prop :=
  ∀ A A' b b' c, WallF χ st m A A' b b' c → ∀ v ∈ A, ∀ v' ∈ A, v ≠ b → v' ≠ b → (lam v A = lam v' A ↔ lam v A' = lam v' A')

/-- **THE BELT STEP**: at a facet over a belt cluster, if the labels agree at the vertices of one time, and also at the vertices of the other time, then some vertex of the time `s` and some vertex of the time `s + 1` agree -/
def BELT {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) {Z : Type} (lam : Vx B → Set (Vx B) → Z) : Prop :=
  ∀ C y f A, Fct χ st m C y f A → ∀ s : ℤ, C = Joint χ st m s ∅ →
    (∀ a ∈ C, ∀ b ∈ C, a.1 = s → b.1 = s → lam (cl χ st m a (y a)) A = lam (cl χ st m b (y b)) A) →
    (∀ a ∈ C, ∀ b ∈ C, a.1 = s + 1 → b.1 = s + 1 → lam (cl χ st m a (y a)) A = lam (cl χ st m b (y b)) A) →
    ∃ a ∈ C, ∃ b ∈ C, a.1 = s ∧ b.1 = s + 1 ∧ lam (cl χ st m a (y a)) A = lam (cl χ st m b (y b)) A

/-- **ALL LABELS AGREE**: for any type `Z` of cells and any labels. If flips keep agreement, the labels agree at the facets over the clusters `Far s p`, and the belt step holds, then the labels agree at every facet. -/
def ALLAGREE {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m p : ℕ) : Prop :=
  ∀ (Z : Type) (lam : Vx B → Set (Vx B) → Z), FLIPKEEP χ st m lam → (∀ s A, Over χ st m A (Far χ st m s p) → Agree lam A) → BELT χ st m lam → ∀ A ∈ Fcs χ st m, Agree lam A

end Defs

def UNIT_ALLAGREE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → 3 ≤ Fintype.card B → ∀ p ≤ m, ALLAGREE χ st m p

end EVEN

end

section

namespace EVEN

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm hst in
/-- a cluster given by a list `u` of places in one window -/
theorem img_cl {s : ℤ} {u : B → ℤ × B} (hu : Function.Injective u) (hc : Cmp χ m s (Finset.univ.image u)) : IsCl χ st m (orb χ st m (Finset.univ.image u)) :=
  cl_of_card hM χ hm hst (orb_PC hM χ hm hst hc) s (by rw [Wn_orb hM χ hm hst hc, Finset.card_image_of_injective _ hu]; rfl)

theorem img_mem (u : B → ℤ × B) (i : B) : u i ∈ orb χ st m (Finset.univ.image u) := ⟨u i, Finset.mem_image_of_mem _ (Finset.mem_univ _), SL_refl χ _⟩

include hM hm hst in
/-- **one flip**: the lists `u` and `u'` are equal but for the node `j`; `u' j` is at most `h` after `u j`, with a negative bracket -/
theorem img_flip {s : ℤ} {u u' : B → ℤ × B} (hu : Function.Injective u) (hu' : Function.Injective u') (hc : Cmp χ m s (Finset.univ.image u)) (hc' : Cmp χ m s (Finset.univ.image u'))
    {j : B} (he : ∀ i, i ≠ j → u' i = u i) (h1 : (u j).1 < (u' j).1) (h2 : (u' j).1 ≤ (u j).1 + χ.order) (h3 : bk χ (u j) (u' j) < 0) :
    Add χ st m (Rem χ st m (orb χ st m (Finset.univ.image u)) (u j)) (u' j) = orb χ st m (Finset.univ.image u') ∧
      Nxt χ st m (Rem χ st m (orb χ st m (Finset.univ.image u)) (u j)) (u j) (u' j) := by
  have c1 := img_cl hM χ hm hst hu hc
  have c2 := img_cl hM χ hm hst hu' hc'
  have w1 : u j ∈ Wn χ m (orb χ st m (Finset.univ.image u)) s := by rw [Wn_orb hM χ hm hst hc]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have e : Add χ st m (Rem χ st m (orb χ st m (Finset.univ.image u)) (u j)) (u' j) = orb χ st m (Finset.univ.image u') := by
    rw [add_orb hM χ hst c1.1 w1]
    congr 1
    unfold Ex
    rw [Wn_orb hM χ hm hst hc]
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨h, i, rfl⟩)
      · exact ⟨j, rfl⟩
      · exact ⟨i, he i fun e => h (by rw [e])⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i = j
      · exact Or.inl (by rw [hi])
      · exact Or.inr ⟨by rw [he i hi]; exact fun e => hi (hu e), i, (he i hi).symm⟩
  refine ⟨e, CUT.edge hM χ hm hst (rem_pc hM χ hst c1.1 _) (fun h => h.2 (SL_refl χ _)) ?_ ?_ (by rw [e]; exact c2) h1 h2 h3⟩
  · exact nin hM χ hst c1.1 (img_mem χ u j) (by rw [e]; exact c2)
  · rw [add_rem χ c1.1 (img_mem χ u j)]; exact c1

/-- the labels at `a₁` and `a₂` agree at all facets over `C` -/
def Eq2 (χ : Bicolouring cs) (st : B → B) (m : ℕ) {Z : Type} (lam : Vx B → Set (Vx B) → Z) (C : Set (ℤ × B)) (a₁ a₂ : ℤ × B) : Prop :=
  ∀ y f A, Fct χ st m C y f A → lam (cl χ st m a₁ (y a₁)) A = lam (cl χ st m a₂ (y a₂)) A

variable {Z : Type} {lam : Vx B → Set (Vx B) → Z}

include hM hst hm in
/-- the vertex over a label that two facets with a common vertex share -/
theorem same_vtx {C C' : Set (ℤ × B)} {A A' : Set (Vx B)} {y y' f f'} (h : Fct χ st m C y f A) (h' : Fct χ st m C' y' f' A') {a : ℤ × B} (ha : a ∈ C) (hm' : cl χ st m a (y a) ∈ A') :
    cl χ st m a (y a) = cl χ st m a (y' a) := by
  obtain ⟨a', h1, h2⟩ := (h'.vec _).1 hm'
  obtain ⟨k, h3, h4⟩ := (VIII11M.cl_iff hM χ hst).1 h2
  have h5 : a = shk χ st m (-k) a' := by rw [h3, sh_sh' hM χ hst]; simp [sh_zero']
  rw [h2, h5, TUBE.vtx_sh hM χ hst h' h1]

include hM hst hm in
/-- agreement at two labels passes through a flip at a third label -/
theorem eq2_flip (hF : FLIPKEEP χ st m lam) {C C' : Set (ℤ × B)} {b b' a₁ a₂ : ℤ × B} (hC : IsCl χ st m C) (hb : b ∈ C) (h : Nxt χ st m (Rem χ st m C b) b b') (hC' : C' = Add χ st m (Rem χ st m C b) b')
    (h1 : a₁ ∈ Rem χ st m C b) (h2 : a₂ ∈ Rem χ st m C b) : Eq2 χ st m lam C a₁ a₂ ↔ Eq2 χ st m lam C' a₁ a₂ := by
  have key : ∀ y f A y' f' A' c, Fct χ st m C y f A → Fct χ st m C' y' f' A' → WallF χ st m A A' (cl χ st m b (y b)) (cl χ st m b' (y' b')) c →
      (lam (cl χ st m a₁ (y a₁)) A = lam (cl χ st m a₂ (y a₂)) A ↔ lam (cl χ st m a₁ (y' a₁)) A' = lam (cl χ st m a₂ (y' a₂)) A') := by
    intro y f A y' f' A' c k1 k2 k3
    obtain ⟨-, -, -, -, k4⟩ := TUBE.wall1 hM χ hm hst k3
    have k5 : ∀ a ∈ Rem χ st m C b, cl χ st m a (y a) ∈ A ∧ cl χ st m a (y a) ≠ cl χ st m b (y b) := fun a ha =>
      (TUBE.wd_oth hM χ hm hst k1 hb _).2 ⟨a, ha, rfl⟩
    have k6 : ∀ a ∈ Rem χ st m C b, cl χ st m a (y a) = cl χ st m a (y' a) := fun a ha => same_vtx hM χ hm hst k1 k2 ha.1 ((k4 _).1 (k5 a ha)).1
    rw [← k6 _ h1, ← k6 _ h2]
    exact hF A A' _ _ c k3 _ (k5 _ h1).1 _ (k5 _ h2).1 (k5 _ h1).2 (k5 _ h2).2
  have cC' : IsCl χ st m C' := by rw [hC']; exact h.cl'
  have nb' : b' ∉ Rem χ st m C b := nin hM χ hst hC.1 hb h.cl'
  have e' : Rem χ st m C' b' = Rem χ st m C b := by rw [hC']; exact TUBE.rem_add hM χ hst hC.1 nb'
  have mb' : b' ∈ C' := by rw [hC']; exact mem_add χ b'
  constructor
  · intro hE y' f' A' hA'
    obtain ⟨A₀, v₀, c, w, o⟩ := TUBE.prev_ex hM χ hm hst hA' mb' (by rw [e']; exact h)
    rw [e', add_rem χ hC.1 hb] at o
    obtain ⟨y, f, hA⟩ := (TUBE.over_iff hM χ hm hst).1 o
    have hv : v₀ = cl χ st m b (y b) := by
      obtain ⟨v1, v2, v3, v4, v5⟩ := TUBE.wall1 hM χ hm hst w
      by_contra hne
      have hbA : cl χ st m b (y b) ∈ A₀ := (hA.vec _).2 ⟨b, hb, rfl⟩
      have h6 := (v5 _).1 ⟨hbA, fun e => hne e.symm⟩
      obtain ⟨a, ha, h7⟩ := (TUBE.wd_oth hM χ hm hst hA' mb' _).1 h6
      rw [e'] at ha
      exact ha.2 ((TUBE.vtx_iff hM χ hst hA hb).1 (by rw [h7]; exact (same_vtx hM χ hm hst hA' hA (by rw [hC']; exact Or.inl ha) (h7 ▸ hbA))))
    exact (key y f A₀ y' f' A' c hA hA' (hv ▸ w)).1 (hE y f A₀ hA)
  · intro hE y f A hA
    obtain ⟨A₁, v₁, c, w, o⟩ := TUBE.next_ex hM χ hm hst hA hb h
    rw [← hC'] at o
    obtain ⟨y', f', hA'⟩ := (TUBE.over_iff hM χ hm hst).1 o
    have hv : v₁ = cl χ st m b' (y' b') := by
      obtain ⟨v1, v2, v3, v4, v5⟩ := TUBE.wall1 hM χ hm hst w
      by_contra hne
      have hbA : cl χ st m b' (y' b') ∈ A₁ := (hA'.vec _).2 ⟨b', mb', rfl⟩
      have h6 := (v5 _).2 ⟨hbA, fun e => hne e.symm⟩
      obtain ⟨a, ha, h7⟩ := (TUBE.wd_oth hM χ hm hst hA hb _).1 h6
      have h8 := (TUBE.vtx_iff (a' := a) hM χ hst hA' mb').1 (by rw [h7]; exact (same_vtx hM χ hm hst hA hA' ha.1 (h7 ▸ hbA)))
      exact (e' ▸ ha : a ∈ Rem χ st m C' b').2 h8
    exact (key y f A y' f' A₁ c hA hA' (hv ▸ w)).2 (hE y' f' A₁ hA')

theorem eq2_symm {C : Set (ℤ × B)} {a₁ a₂ : ℤ × B} (h : Eq2 χ st m lam C a₁ a₂) : Eq2 χ st m lam C a₂ a₁ := fun y f A hA => (h y f A hA).symm

/-- the place of the node `i`: `(s, i)`, or `(s - 1, i)` moved back `r i` times by `h` -/
noncomputable def mx (χ : Bicolouring cs) (st : B → B) (s : ℤ) (r : B → ℕ) (i : B) : ℤ × B := if IsPl χ (s, i) then (s, i) else (dn χ st)^[r i] (s - 1, i)

theorem pls_or (s : ℤ) (i : B) : IsPl χ (s, i) ∨ IsPl χ (s - 1, i) := by
  unfold IsPl; dsimp only
  rcases h : χ.colour i with _ | _ <;> rcases Int.emod_two_eq_zero_or_one s with h' | h'
  · left; rw [h']; rfl
  · right; rw [show (s - 1) % 2 = 0 by omega]; rfl
  · right; rw [show (s - 1) % 2 = 1 by omega]; rfl
  · left; rw [h']; rfl

theorem pls_not {s : ℤ} {i : B} (h : IsPl χ (s, i)) (t : ℤ) (ht : (t - s) % 2 = 1) : ¬ IsPl χ (t, i) := by
  unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h]
  rcases Int.emod_two_eq_zero_or_one s with h' | h'
  · rw [h', show t % 2 = 1 by omega]; simp
  · rw [h', show t % 2 = 0 by omega]; simp

theorem pls_two {s : ℤ} {i : B} (h : IsPl χ (s, i)) (t : ℤ) (ht : (t - s) % 2 = 0) : IsPl χ (t, i) := by
  unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h, show t % 2 = s % 2 by omega]

include hM hst in
theorem lv_it (k : ℕ) (x : ℤ × B) : ∃ e : ℝ, lv χ ((dn χ st)^[k] x) = e • lv χ x := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨e, h⟩ := ih
    exact ⟨-e, by rw [Function.iterate_succ_apply', lv_dn hM χ hst, h, neg_smul]⟩

include hM hst in
theorem mx_cases (s : ℤ) (r : B → ℕ) (i : B) : IsPl χ (s, i) ∧ mx χ st s r i = (s, i) ∨
    ¬ IsPl χ (s, i) ∧ IsPl χ (s - 1, i) ∧ mx χ st s r i = (dn χ st)^[r i] (s - 1, i) ∧ IsPl χ (mx χ st s r i) ∧ (mx χ st s r i).1 = s - 1 - (r i : ℤ) * χ.order := by
  by_cases h : IsPl χ (s, i)
  · exact Or.inl ⟨h, by unfold mx; rw [ite_eq_left h]⟩
  · have h1 := (pls_or χ s i).resolve_left h
    have e : mx χ st s r i = (dn χ st)^[r i] (s - 1, i) := by unfold mx; rw [ite_eq_right h]
    obtain ⟨h2, h3, -⟩ := TUBE.dn_it hM χ hst (r i) (s - 1, i)
    exact Or.inr ⟨h, h1, e, by rw [e]; exact h3 h1, by rw [e, h2]⟩

include hM hst in
theorem mx_inj (s : ℤ) (r : B → ℕ) : Function.Injective (mx χ st s r) := by
  intro i j h
  have hh := PERC.two_h hM χ
  rcases mx_cases hM χ hst s r i with ⟨h1, e1⟩ | ⟨h1, h2, e1, h3, h4⟩ <;> rcases mx_cases hM χ hst s r j with ⟨h1', e1'⟩ | ⟨h1', h2', e1', h3', h4'⟩
  · rw [e1, e1'] at h; exact congrArg Prod.snd h
  · rw [← h, e1] at h4'; dsimp only at h4'
    have : (0 : ℤ) ≤ (r j : ℤ) * χ.order := by positivity
    omega
  · rw [h, e1'] at h4; dsimp only at h4
    have : (0 : ℤ) ≤ (r i : ℤ) * χ.order := by positivity
    omega
  · have h5 : (r i : ℤ) * χ.order = (r j : ℤ) * χ.order := by rw [h, h4'] at h4; omega
    have h6 : r i = r j := by exact_mod_cast mul_right_cancel₀ (by omega : (χ.order : ℤ) ≠ 0) h5
    rw [e1, e1', h6] at h
    exact congrArg Prod.snd ((TUBE.dn_inj hM χ hst).iterate _ h)

include hM hst hm in
theorem mx_cmp (s : ℤ) {r : B → ℕ} (hr : ∀ i, r i ≤ m) : Cmp χ m (s - 1 - (m : ℤ) * χ.order) (Finset.univ.image (mx χ st s r)) := by
  have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
  have h0 : ∀ i, (0 : ℤ) ≤ (r i : ℤ) * χ.order := fun i => by positivity
  have h1 : ∀ i, (r i : ℤ) * χ.order ≤ (m : ℤ) * χ.order := fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast hr i) (by positivity)
  refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have := h0 i; have := h1 i
    rcases mx_cases hM χ hst s r i with ⟨k1, k2⟩ | ⟨-, -, -, k3, k4⟩
    · rw [k2]; exact ⟨k1, by dsimp only; omega, by dsimp only; omega⟩
    · exact ⟨k3, by omega, by omega⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    have a1 := h0 i; have a2 := h0 j
    by_cases he : (mx χ st s r i).1 = (mx χ st s r j).1
    · have := e1 hM χ (x := mx χ st s r j) (y := mx χ st s r i) he.symm
      rwa [ite_eq_right hne] at this
    · have hij : i ≠ j := fun e => hne (by rw [e])
      rcases mx_cases hM χ hst s r i with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4, k5⟩
      · rcases mx_cases hM χ hst s r j with ⟨k1', k2'⟩ | ⟨k1', k2', k3', k4', k5'⟩
        · exact absurd (by rw [k2, k2']) he
        · rw [k2, k5'] at hle; dsimp only at hle; omega
      · obtain ⟨-, -, e, h7⟩ := TUBE.dn_it hM χ hst (r i) (s - 1, i)
        rcases mx_cases hM χ hst s r j with ⟨k1', k2'⟩ | ⟨k1', k2', k3', k4', k5'⟩
        · have h8 := bk_step hM χ (x := (s - 1, i)) (y := (s, j)) k2 k1' (by dsimp only; ring)
          unfold bk at h8 ⊢
          rw [k3, k2', h7, map_smul, LinearMap.smul_apply, h8, smul_zero]
        · obtain ⟨e', h9⟩ := lv_it hM χ hst (r j) (s - 1, j)
          have h8 := e1 hM χ (x := (s - 1, j)) (y := (s - 1, i)) rfl
          rw [ite_eq_right fun h => hij (congrArg Prod.snd h)] at h8
          unfold bk at h8 ⊢
          rw [k3, k3', h7, h9, map_smul, map_smul, LinearMap.smul_apply, h8, smul_zero, smul_zero]

/-- the cluster of the list `mx` -/
noncomputable def Mx (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (r : B → ℕ) : Set (ℤ × B) := orb χ st m (Finset.univ.image (mx χ st s r))

include hM hst hm in
theorem mx_cl (s : ℤ) {r : B → ℕ} (hr : ∀ i, r i ≤ m) : IsCl χ st m (Mx χ st m s r) := img_cl hM χ hm hst (mx_inj hM χ hst s r) (mx_cmp hM χ hm hst s hr)

include hM hst hm in
/-- agreement of two labels at the time `s` does not depend on the other places -/
theorem mx_eq (hF : FLIPKEEP χ st m lam) (s : ℤ) {i₁ i₂ : B} (h1 : IsPl χ (s, i₁)) (h2 : IsPl χ (s, i₂)) :
    ∀ (n : ℕ) (r : B → ℕ), (∀ i, r i ≤ m) → ∑ i, r i = n → (Eq2 χ st m lam (Mx χ st m s r) (s, i₁) (s, i₂) ↔ Eq2 χ st m lam (Mx χ st m s fun _ => 0) (s, i₁) (s, i₂)) := by
  intro n
  have hh := PERC.two_h hM χ
  induction n with
  | zero =>
    intro r hr hs
    have : r = fun _ => 0 := funext fun i => by simpa using Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)
    rw [this]
  | succ n ih =>
    intro r hr hs
    obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun i _ => h i] at hs; omega
    let r' : B → ℕ := Function.update r j (r j - 1)
    have hr' : ∀ i, r' i ≤ m := fun i => by
      by_cases hi : i = j
      · subst hi; simp only [r', Function.update_self]; have := hr i; omega
      · simp only [r', Function.update_of_ne hi]; exact hr i
    have hs' : ∑ i, r' i = n := by
      have e1 := Finset.add_sum_erase Finset.univ r' (Finset.mem_univ j)
      have e2 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ j)
      have e3 : ∑ i ∈ Finset.univ.erase j, r' i = ∑ i ∈ Finset.univ.erase j, r i := Finset.sum_congr rfl fun i hi => by
        simp only [r', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have e4 : r' j = r j - 1 := by simp only [r', Function.update_self]
      omega
    rw [← ih r' hr' hs']
    have he : ∀ i, i ≠ j → mx χ st s r' i = mx χ st s r i := fun i hi => by unfold mx; simp only [r', Function.update_of_ne hi]
    by_cases hp : IsPl χ (s, j)
    · have : mx χ st s r' = mx χ st s r := funext fun i => by
        by_cases hi : i = j
        · subst hi; unfold mx; rw [ite_eq_left hp, ite_eq_left hp]
        · exact he i hi
      unfold Mx; rw [this]
    · have k1 : mx χ st s r j = (dn χ st)^[r j] (s - 1, j) := by unfold mx; rw [ite_eq_right hp]
      have k2 : mx χ st s r' j = (dn χ st)^[r j - 1] (s - 1, j) := by unfold mx; rw [ite_eq_right hp]; simp [r']
      have k3 : mx χ st s r j = dn χ st (mx χ st s r' j) := by
        rw [k1, k2, ← Function.iterate_succ_apply' (dn χ st)]; congr 2; omega
      have k4 : (mx χ st s r j).1 = (mx χ st s r' j).1 - χ.order := by rw [k3]; rfl
      have k5 : bk χ (mx χ st s r j) (mx χ st s r' j) < 0 := by
        have h8 := e1 hM χ (x := mx χ st s r' j) (y := mx χ st s r' j) rfl
        rw [ite_eq_left rfl] at h8
        rw [k3]; unfold bk at h8 ⊢
        rw [dv_dn hM χ hst, map_neg, LinearMap.neg_apply, h8]; norm_num
      obtain ⟨f1, f2⟩ := img_flip hM χ hm hst (mx_inj hM χ hst s r) (mx_inj hM χ hst s r') (mx_cmp hM χ hm hst s hr) (mx_cmp hM χ hm hst s hr') he (by omega) (by omega) k5
      have hmem : ∀ i, IsPl χ (s, i) → (s, i) ∈ Rem χ st m (Mx χ st m s r) (mx χ st s r j) := fun i hi => by
        have e : mx χ st s r i = (s, i) := by unfold mx; rw [ite_eq_left hi]
        refine ⟨e ▸ img_mem χ (mx χ st s r) i, fun h => ?_⟩
        have w := ((Cmp_def χ).1 (mx_cmp hM χ hm hst s hr)).1
        have w1 := (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2
        have w2 := (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2
        rw [← e] at h
        have := mx_inj hM χ hst s r (win_ne hM χ w1 w2 h)
        exact hp (this ▸ hi)
      exact eq2_flip hM χ hm hst hF (mx_cl hM χ hm hst s hr) (img_mem χ _ j) f2 f1.symm (hmem _ h1) (hmem _ h2)

include hM hst in
/-- the places at the time `s - 1 - k h` are the places at the time `s - 1`, moved back `k` times -/
theorem far_eq (s : ℤ) (k : ℕ) : Far χ st m s k = Mx χ st m s fun _ => k := by
  have key : ∀ (k : ℕ) (y : ℤ × B), IsPl χ y → ∃ x, IsPl χ x ∧ x.1 = y.1 + (k : ℤ) * χ.order ∧ (dn χ st)^[k] x = y := by
    intro k
    induction k with
    | zero => exact fun y hy => ⟨y, hy, by simp, rfl⟩
    | succ k ih =>
      intro y hy
      obtain ⟨x, x1, x2, x3⟩ := ih (up χ st y) (up_pl' hM χ hst hy)
      refine ⟨x, x1, ?_, by rw [Function.iterate_succ_apply', x3, dn_up hM χ hst]⟩
      rw [x2]; unfold up; push_cast; ring
  ext x
  constructor
  · rintro ⟨y, h1, h2 | h2, h3⟩
    · have e : y = (s, y.2) := Prod.ext h2 rfl
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ y.2), ?_⟩
      unfold mx; rw [ite_eq_left (e ▸ h1), ← e]; exact h3
    · obtain ⟨x', x1, x2, x3⟩ := key k y h1
      have e : x' = (s - 1, x'.2) := Prod.ext (by rw [x2, h2]; ring) rfl
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x'.2), ?_⟩
      unfold mx; rw [ite_eq_right (pls_not χ (e ▸ x1) s (by omega)), ← e, x3]; exact h3
  · rintro ⟨y, h1, h2⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    rcases mx_cases hM χ hst s (fun _ => k) i with ⟨k1, k2⟩ | ⟨-, -, -, k3, k4⟩
    · exact ⟨_, by rw [k2]; exact k1, Or.inl (by rw [k2]), h2⟩
    · exact ⟨_, k3, Or.inr k4, h2⟩

theorem far_zero (s : ℤ) : Far χ st m (s + 1) 0 = Joint χ st m s ∅ := by
  ext x
  constructor
  · rintro ⟨y, h1, h2 | h2, h3⟩
    · exact ⟨y, h1, Or.inl h2, h3⟩
    · exact ⟨y, h1, Or.inr (Or.inl ⟨by rw [h2]; push_cast; ring, by simp⟩), h3⟩
  · rintro ⟨y, h1, h2 | ⟨h2, -⟩ | ⟨-, h2⟩, h3⟩
    · exact ⟨y, h1, Or.inl h2, h3⟩
    · exact ⟨y, h1, Or.inr (by rw [h2]; push_cast; ring), h3⟩
    · exact absurd h2 (by simp)

include hM hst in
theorem far_top (s : ℤ) : Far χ st m s m = Joint χ st m s ∅ := by
  have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
  have shp : ∀ (k : ℤ) (y : ℤ × B), IsPl χ y → IsPl χ (shk χ st m k y) := fun k y hy => sh_pl' hM χ hst hy k
  ext x
  constructor
  · rintro ⟨y, h1, h2 | h2, h3⟩
    · exact ⟨y, h1, Or.inr (Or.inl ⟨h2, by simp⟩), h3⟩
    · exact ⟨shk χ st m 1 y, shp 1 y h1, Or.inl (by rw [sh_fst', h2]; omega), SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h3⟩
  · rintro ⟨y, h1, h2 | ⟨h2, -⟩ | ⟨-, h2⟩, h3⟩
    · exact ⟨shk χ st m (-1) y, shp (-1) y h1, Or.inr (by rw [sh_fst', h2]; omega), SL_trans hM χ hst (SL_symm hM χ hst ⟨-1, rfl⟩) h3⟩
    · exact ⟨y, h1, Or.inl h2, h3⟩
    · exact absurd h2 (by simp)

include hM hst hm in
/-- the labels at one time agree at the two belts -/
theorem time_eq (hF : FLIPKEEP χ st m lam) {p : ℕ} (hp : p ≤ m) (hO : ∀ s A, Over χ st m A (Far χ st m s p) → Agree lam A) (s : ℤ) {i₁ i₂ : B} (h1 : IsPl χ (s, i₁)) (h2 : IsPl χ (s, i₂)) :
    ∀ k ≤ m, Eq2 χ st m lam (Far χ st m s k) (s, i₁) (s, i₂) := by
  intro k hk
  have hz : Eq2 χ st m lam (Far χ st m s p) (s, i₁) (s, i₂) := fun y f A hA => by
    have c : ∀ i, IsPl χ (s, i) → cl χ st m (s, i) (y (s, i)) ∈ A := fun i hi => (hA.vec _).2 ⟨_, ⟨(s, i), hi, Or.inl rfl, SL_refl χ _⟩, rfl⟩
    exact hO s A ((TUBE.over_iff hM χ hm hst).2 ⟨y, f, hA⟩) _ (c _ h1) _ (c _ h2)
  rw [far_eq hM χ hst] at hz ⊢
  exact (mx_eq hM χ hm hst hF s h1 h2 _ _ (fun _ => hk) rfl).2 ((mx_eq hM χ hm hst hF s h1 h2 _ _ (fun _ => hp) rfl).1 hz)

include hM hst hm in
/-- a place of a belt cluster at the time `s` or `s + 1` -/
theorem jt_pl {s : ℤ} {J : Set B} {a : ℤ × B} (ha : a ∈ Joint χ st m s J) : IsPl χ a := (joint_cl hM χ hm hst s J).1.pl a ha

include hM hst hm in
/-- at a belt cluster the labels of the time `s` and of the time `s + 1` agree -/
theorem belt_eq (hF : FLIPKEEP χ st m lam) {p : ℕ} (hp : p ≤ m) (hO : ∀ s A, Over χ st m A (Far χ st m s p) → Agree lam A) (hB : BELT χ st m lam) (s : ℤ) {i k : B} (h1 : IsPl χ (s, i)) (h2 : IsPl χ (s + 1, k)) :
    Eq2 χ st m lam (Joint χ st m s ∅) (s, i) (s + 1, k) := by
  intro y f A hA
  have t0 : ∀ i₁ i₂, IsPl χ (s, i₁) → IsPl χ (s, i₂) → Eq2 χ st m lam (Joint χ st m s ∅) (s, i₁) (s, i₂) := fun i₁ i₂ k1 k2 => by
    rw [← far_top hM χ hst]; exact time_eq hM χ hm hst hF hp hO s k1 k2 m le_rfl
  have t1 : ∀ i₁ i₂, IsPl χ (s + 1, i₁) → IsPl χ (s + 1, i₂) → Eq2 χ st m lam (Joint χ st m s ∅) (s + 1, i₁) (s + 1, i₂) := fun i₁ i₂ k1 k2 => by
    rw [← far_zero χ]; exact time_eq hM χ hm hst hF hp hO (s + 1) k1 k2 0 (Nat.zero_le _)
  have pr : ∀ (a : ℤ × B) (t : ℤ), a.1 = t → a = (t, a.2) := fun a t h => Prod.ext h rfl
  obtain ⟨a, ha, b, hb, ta, tb, hab⟩ := hB _ y f A hA s rfl
    (fun a ha b hb ta tb => by
      have pa := jt_pl hM χ hm hst ha; have pb := jt_pl hM χ hm hst hb
      rw [pr a s ta] at pa ⊢; rw [pr b s tb] at pb ⊢
      exact t0 _ _ pa pb y f A hA)
    (fun a ha b hb ta tb => by
      have pa := jt_pl hM χ hm hst ha; have pb := jt_pl hM χ hm hst hb
      rw [pr a _ ta] at pa ⊢; rw [pr b _ tb] at pb ⊢
      exact t1 _ _ pa pb y f A hA)
  have pa := jt_pl hM χ hm hst ha; have pb := jt_pl hM χ hm hst hb
  rw [pr a s ta] at pa hab; rw [pr b _ tb] at pb hab
  exact (t0 _ _ h1 pa y f A hA).trans (hab.trans (t1 _ _ pb h2 y f A hA))

include hM hst hm in
theorem jp_inj (s : ℤ) (J : Set B) : Function.Injective (jp χ s J) := fun i j h => by have := congrArg Prod.snd h; rwa [jp_snd, jp_snd] at this

theorem jp_time (s : ℤ) (J : Set B) (i : B) : (IsPl χ (s + 1, i) → jp χ s J i = (s + 1, i)) ∧ (IsPl χ (s, i) → i ∉ J → jp χ s J i = (s, i)) ∧ (IsPl χ (s, i) → i ∈ J → jp χ s J i = (s + 2, i)) :=
  ⟨fun h => ((jp_iff χ s J (s + 1, i)).1 ⟨h, Or.inl rfl⟩).symm, fun h h' => ((jp_iff χ s J (s, i)).1 ⟨h, Or.inr (Or.inl ⟨rfl, h'⟩)⟩).symm,
    fun h h' => ((jp_iff χ s J (s + 2, i)).1 ⟨pls_two χ h _ (by omega), Or.inr (Or.inr ⟨rfl, h'⟩)⟩).symm⟩

include hM hst hm in
/-- moving one node `j` from the time `s` to the time `s + 2` keeps the agreement of two other labels -/
theorem jt_step (hF : FLIPKEEP χ st m lam) (s : ℤ) (J : Set B) {j : B} (hj : j ∉ J) {a₁ a₂ : ℤ × B} (h1 : a₁ ∈ Set.range (jp χ s J)) (h2 : a₂ ∈ Set.range (jp χ s J)) (n1 : a₁.2 ≠ j) (n2 : a₂.2 ≠ j) :
    Eq2 χ st m lam (Joint χ st m s J) a₁ a₂ ↔ Eq2 χ st m lam (Joint χ st m s (insert j J)) a₁ a₂ := by
  have hh := PERC.two_h hM χ
  have he : ∀ i, i ≠ j → jp χ s (insert j J) i = jp χ s J i := fun i hi => by unfold jp; simp [Set.mem_insert_iff, hi]
  by_cases hp : IsPl χ (s, j)
  · have k1 := (jp_time χ s J j).2.1 hp hj
    have k2 := (jp_time χ s (insert j J) j).2.2 hp (Set.mem_insert _ _)
    have k3 := pls_two χ hp (s + 2) (by omega)
    obtain ⟨f1, f2⟩ := img_flip hM χ hm hst (jp_inj hM χ hm hst s J) (jp_inj hM χ hm hst s (insert j J)) (joint_cmp hM χ hm s J) (joint_cmp hM χ hm s (insert j J)) he
      (by rw [k1, k2]; dsimp only; omega) (by rw [k1, k2]; dsimp only; omega) (by rw [k1, k2, bk_two hM χ hp k3 rfl, ite_eq_left rfl]; norm_num)
    rw [← joint_orb, ← joint_orb] at f1
    rw [← joint_orb] at f2
    have hmem : ∀ a ∈ Set.range (jp χ s J), a.2 ≠ j → a ∈ Rem χ st m (Joint χ st m s J) (jp χ s J j) := by
      rintro _ ⟨i, rfl⟩ hi
      rw [jp_snd] at hi
      refine ⟨by rw [joint_orb]; exact img_mem χ _ i, fun h => ?_⟩
      have w := ((Cmp_def χ).1 (joint_cmp hM χ hm s J)).1
      have w1 := (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).2
      have w2 := (w _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).2
      exact hi (jp_inj hM χ hm hst s J (win_ne hM χ w1 w2 h)).symm
    exact eq2_flip hM χ hm hst hF (joint_cl hM χ hm hst s J) (by rw [joint_orb]; exact img_mem χ _ j) f2 f1.symm (hmem _ h1 n1) (hmem _ h2 n2)
  · have hq : IsPl χ (s + 1, j) := pls_two χ ((pls_or χ s j).resolve_left hp) _ (by omega)
    have : jp χ s (insert j J) = jp χ s J := funext fun i => by
      by_cases hi : i = j
      · subst hi; rw [(jp_time χ s _ i).1 hq, (jp_time χ s _ i).1 hq]
      · exact he i hi
    rw [joint_orb, joint_orb, this]

include hM hst hm in
/-- at each joint a label of the time `s` or `s + 2` agrees with a label of the time `s + 1` -/
theorem jt_eq (hF : FLIPKEEP χ st m lam) {p : ℕ} (hp : p ≤ m) (hO : ∀ s A, Over χ st m A (Far χ st m s p) → Agree lam A) (hB : BELT χ st m lam) (s : ℤ) {k : B} (hk : IsPl χ (s + 1, k)) :
    (∀ (F : Finset B) (i : B), i ∉ F → IsPl χ (s, i) → Eq2 χ st m lam (Joint χ st m s (F : Set B)) (s, i) (s + 1, k)) ∧
    ∀ (F : Finset B) (i : B), i ∉ F → IsPl χ (s, i) → Eq2 χ st m lam (Joint χ st m s ((F : Set B)ᶜ)) (s + 2, i) (s + 1, k) := by
  constructor
  · intro F
    induction F using Finset.induction_on with
    | empty => intro i _ hi; rw [Finset.coe_empty]; exact belt_eq hM χ hm hst hF hp hO hB s hi hk
    | insert j F hj ih =>
      intro i hi hpi
      have hij : i ≠ j := fun e => hi (by rw [e]; exact Finset.mem_insert_self _ _)
      have hiF : i ∉ F := fun h => hi (Finset.mem_insert_of_mem h)
      rw [Finset.coe_insert]
      by_cases hkj : k = j
      ·
        have hq : IsPl χ (s + 1, j) := hkj ▸ hk
        have : jp χ s (insert j (F : Set B)) = jp χ s (F : Set B) := funext fun i' => by
          by_cases hi' : i' = j
          · subst hi'; rw [(jp_time χ s _ i').1 hq, (jp_time χ s _ i').1 hq]
          · unfold jp; simp [Set.mem_insert_iff, hi']
        rw [joint_orb, this, ← joint_orb]
        exact ih i hiF hpi
      · exact (jt_step hM χ hm hst hF s (F : Set B) (by simpa using hj) ⟨i, (jp_time χ s _ i).2.1 hpi (by simpa using hiF)⟩ ⟨k, (jp_time χ s _ k).1 hk⟩ hij hkj).1 (ih i hiF hpi)
  · intro F
    induction F using Finset.induction_on with
    | empty =>
      intro i _ hi
      have e : Joint χ st m s ((∅ : Finset B) : Set B)ᶜ = Joint χ st m (s + 1) ∅ := by
        ext x
        constructor
        · rintro ⟨y, h1, h2 | ⟨-, h2⟩ | ⟨h2, -⟩, h3⟩
          · exact ⟨y, h1, Or.inr (Or.inl ⟨h2, by simp⟩), h3⟩
          · exact absurd h2 (by simp)
          · exact ⟨y, h1, Or.inl (by rw [h2]; ring), h3⟩
        · rintro ⟨y, h1, h2 | ⟨h2, -⟩ | ⟨-, h2⟩, h3⟩
          · exact ⟨y, h1, Or.inr (Or.inr ⟨by rw [h2]; ring, by simp⟩), h3⟩
          · exact ⟨y, h1, Or.inl h2, h3⟩
          · exact absurd h2 (by simp)
      have h2 : IsPl χ (s + 1 + 1, i) := pls_two χ hi _ (by ring_nf; norm_num)
      have := belt_eq hM χ hm hst hF hp hO hB (s + 1) hk h2
      rw [e, show s + 2 = s + 1 + 1 by ring]
      exact eq2_symm χ this
    | insert j F hj ih =>
      intro i hi hpi
      have hij : i ≠ j := fun e => hi (by rw [e]; exact Finset.mem_insert_self _ _)
      have hiF : i ∉ F := fun h => hi (Finset.mem_insert_of_mem h)
      have hc : insert j (((insert j F : Finset B) : Set B)ᶜ) = ((F : Set B)ᶜ) := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_compl_iff, Finset.coe_insert, Finset.mem_coe]
        by_cases hx : x = j
        · subst hx; simp [hj]
        · simp [hx]
      have h0 := ih i hiF hpi
      have hjn : j ∉ (((insert j F : Finset B) : Set B)ᶜ) := by simp
      have hin : i ∈ (((insert j F : Finset B) : Set B)ᶜ) := by simpa using hi
      by_cases hkj : k = j
      · have hq : IsPl χ (s + 1, j) := hkj ▸ hk
        have : jp χ s (((insert j F : Finset B) : Set B)ᶜ) = jp χ s ((F : Set B)ᶜ) := funext fun i' => by
          by_cases hi' : i' = j
          · subst hi'; rw [(jp_time χ s _ i').1 hq, (jp_time χ s _ i').1 hq]
          · rw [← hc]; unfold jp; simp [Set.mem_insert_iff, hi']
        rw [joint_orb, this, ← joint_orb]; exact h0
      · rw [← hc] at h0
        exact (jt_step hM χ hm hst hF s _ hjn ⟨i, (jp_time χ s _ i).2.2 hpi hin⟩ ⟨k, (jp_time χ s _ k).1 hk⟩ hij hkj).2 h0

include hM in
theorem colours (h3 : 2 ≤ Fintype.card B) (s : ℤ) : (∃ i, IsPl χ (s, i)) ∧ ∃ k, IsPl χ (s + 1, k) := by
  have := hM.1
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨i⟩ := hM.1
  obtain ⟨j, hj⟩ := hM.2.preconnected.exists_adj_of_nontrivial i
  have hc := F16.Glue.colour_ne_of_adj χ hj
  have hc' : ∀ b : Bool, ∃ i, χ.colour i = b := fun b => by
    cases b <;> rcases h1 : χ.colour i with _ | _ <;> rcases h2 : χ.colour j with _ | _
    all_goals first | exact ⟨i, h1⟩ | exact ⟨j, h2⟩ | exact absurd (h1.trans h2.symm) hc
  exact ⟨hc' (decide (s % 2 = 1)), hc' (decide ((s + 1) % 2 = 1))⟩

include hM hst hm in
/-- **all labels agree at the facets over the belt clusters and the joints** -/
theorem jt_agree (hF : FLIPKEEP χ st m lam) {p : ℕ} (hp : p ≤ m) (hO : ∀ s A, Over χ st m A (Far χ st m s p) → Agree lam A) (hB : BELT χ st m lam) (h3 : 2 ≤ Fintype.card B) (s : ℤ) (J : Set B) (A : Set (Vx B))
    (hA : Over χ st m A (Joint χ st m s J)) : Agree lam A := by
  obtain ⟨y, f, hA⟩ := (TUBE.over_iff hM χ hm hst).1 hA
  obtain ⟨⟨i₀, hi₀⟩, ⟨k, hk⟩⟩ := colours hM χ h3 s
  have b1 : ∀ i k, IsPl χ (s, i) → IsPl χ (s + 1, k) → lam (cl χ st m (jp χ s J i) (y (jp χ s J i))) A = lam (cl χ st m (s + 1, k) (y (s + 1, k))) A := by
    intro i k hi hk
    by_cases h : i ∈ J
    · rw [(jp_time χ s J i).2.2 hi h]
      have := (jt_eq hM χ hm hst hF hp hO hB s hk).2 (Set.toFinset Jᶜ) i (by simpa using h) hi
      rw [Set.coe_toFinset, compl_compl] at this
      exact this y f A hA
    · rw [(jp_time χ s J i).2.1 hi h]
      have := (jt_eq hM χ hm hst hF hp hO hB s hk).1 (Set.toFinset J) i (by simpa using h) hi
      rw [Set.coe_toFinset] at this
      exact this y f A hA
  have b2 : ∀ i, lam (cl χ st m (jp χ s J i) (y (jp χ s J i))) A = lam (cl χ st m (s + 1, k) (y (s + 1, k))) A := by
    intro i
    rcases pls_or χ s i with h | h
    · exact b1 i k h hk
    · have h' := pls_two χ h (s + 1) (by omega)
      rw [(jp_time χ s J i).1 h']
      exact (b1 i₀ i hi₀ h').symm.trans (b1 i₀ k hi₀ hk)
  have b3 : ∀ v ∈ A, lam v A = lam (cl χ st m (s + 1, k) (y (s + 1, k))) A := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := (hA.vec v).1 hv
    rw [joint_orb] at ha
    obtain ⟨z, hz, h⟩ := ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    rw [← (TUBE.vtx_iff hM χ hst hA (by rw [joint_orb]; exact img_mem χ _ i)).2 h]
    exact b2 i
  exact fun v hv v' hv' => (b3 v hv).trans (b3 v' hv').symm

include hM hst hm in
theorem allagree (h3 : 3 ≤ Fintype.card B) {p : ℕ} (hp : p ≤ m) : ALLAGREE χ st m p := by
  intro Z lam hF hO hB
  refine TUBE.percf hM χ hm hst {A | Agree lam A} (fun s J A hA => jt_agree hM χ hm hst hF hp hO hB (by omega) s J A hA) ?_
  intro C y f A hA a ha b hb hab _ _ _ A₁ A₂ v₁ v₂ c₁ c₂ w₁ w₂ g₁ g₂
  obtain ⟨-, -, -, -, k1⟩ := TUBE.wall1 hM χ hm hst w₁
  obtain ⟨-, -, -, -, k2⟩ := TUBE.wall1 hM χ hm hst w₂
  set va := cl χ st m a (y a) with hva
  set vb := cl χ st m b (y b) with hvb
  have hne : va ≠ vb := fun e => hab ((TUBE.vtx_iff hM χ hst hA ha).1 e)
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
  obtain ⟨vc, hvc, hca, hcb⟩ : ∃ vc ∈ A, vc ≠ va ∧ vc ≠ vb := by
    have hinj := vert_inj hM χ hst hA hx
    have hcard : 3 ≤ (Finset.univ.image fun i => cl χ st m (x i) (y (x i))).card := by rw [Finset.card_image_of_injective _ hinj]; exact h3
    obtain ⟨v, hv, h4⟩ : ∃ v ∈ Finset.univ.image fun i => cl χ st m (x i) (y (x i)), v ∉ ({va, vb} : Finset (Vx B)) := by
      by_contra h
      push Not at h
      have := Finset.card_le_card (fun v hv => h v hv : (Finset.univ.image fun i => cl χ st m (x i) (y (x i))) ⊆ {va, vb})
      have := Finset.card_le_two (a := va) (b := vb)
      omega
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h4
    exact ⟨_, (hA.vec _).2 ⟨x i, hx.1 i, rfl⟩, h4.1, h4.2⟩
  have r1 : ∀ v ∈ A, v ≠ va → lam v A = lam vc A := fun v hv hv' =>
    (hF A A₁ _ _ _ w₁ v hv vc hvc hv' hca).2 (g₁ v ((k1 v).1 ⟨hv, hv'⟩).1 vc ((k1 vc).1 ⟨hvc, hca⟩).1)
  have r2 : ∀ v ∈ A, v ≠ vb → lam v A = lam vc A := fun v hv hv' => by
    have q1 := (k2 v).2 ⟨hv, hv'⟩
    have q2 := (k2 vc).2 ⟨hvc, hcb⟩
    exact (hF A₂ A _ _ _ w₂ v q1.1 vc q2.1 q1.2 q2.2).1 (g₂ v q1.1 vc q2.1)
  have r3 : ∀ v ∈ A, lam v A = lam vc A := fun v hv => by
    by_cases h : v = va
    · exact r2 v hv (by rw [h]; exact hne)
    · exact r1 v hv h
  exact fun v hv v' hv' => (r3 v hv).trans (r3 v' hv').symm

end A

theorem unitProof_ALLAGREE : UNIT_ALLAGREE := by
  intro B W _ _ M _ _ cs hM χ m hm st hst h3 p hp
  exact allagree hM χ hm hst h3 hp

end EVEN

end
