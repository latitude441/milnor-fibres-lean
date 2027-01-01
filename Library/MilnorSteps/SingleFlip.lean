/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FctCongr

@[expose] public section

/-!
# The facets at a point where only one coordinate can be zero

HAND PROOF. Let `O` be the base facet with the vertices `v_l`, and let `z` be a point with `ψ > 0` at all `v_l`, `l ≠ j`. (1) `ins`: each star that contains `z` belongs to a facet `O ∖ v_j + a`, because the `n - 1` vertices with `ψ > 0` are in the facet. (2) `sq_eq`: two such facets are joined by a chain of changes at `z`. A change replaces only vertices with `ψ = 0`, so it is a change of the vertex `a`, and there the new coordinate is the old one or its negative. So the square of the moving coordinate is the same in all these stars. (3) `mkflp`: two such facets with a common partner, with different vertices, are a flip of
each other. (4) `single_flip`: at a flip a form that has only the coefficient `s` at the place `j` goes to the form with only the coefficient `-s`. (5) `sq_germ`: at a regular `z` take the real flat function `g` that is the coordinate `j` of the chart of one star. Go to the other stars at `z` along a chain of linked pairs. By (3) and (4) the form of `g` in each star is `± 1` at the moving vertex and 0 at the others. The stars at the points near `z` are among the stars at `z`. So `g²` is the square of the moving coordinate in each star near `z`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

open STARM (Lst)

open Set (Icc)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- `O ∖ v_j` -/
noncomputable def Dj' (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (j : B) : Finset Cl := (OF cs χ st m).erase (vO cs χ st m j)

/-- the labels of the facet `D + a` -/
noncomputable def lab (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (j : B) (a : Cl) (l : B) : Cl := if l = j then a else vO cs χ st m l

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

include hM hst hm2 in
theorem mem_Dj {j : B} {v : Cl} : v ∈ Dj' cs χ st m j ↔ ∃ l, l ≠ j ∧ vO cs χ st m l = v := by
  unfold Dj' OF; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, l, rfl⟩; exact ⟨l, fun e => h (by rw [e]), rfl⟩
  · rintro ⟨l, h, rfl⟩; exact ⟨fun e => h ((of_fac hM χ hm2 hst).2 e), l, rfl⟩

include hM hst hm2 in
/-- a star at a point with `ψ > 0` on `O ∖ v_j` belongs to a facet `O ∖ v_j + a` -/
theorem ins {j : B} {z : V × V} (h1 : ∀ l, l ≠ j → 0 < psiV χ st m z (vO cs χ st m l)) {A : Finset Cl} (hA : z ∈ Stc χ st m A) : ∃ a, a ∉ Dj' cs χ st m j ∧ A = insert a (Dj' cs χ st m j) := by
  have h3 := hA
  rw [Stc_eq hM χ hm2 hst] at h3
  obtain ⟨A1, h3⟩ := h3
  have h2 : Dj' cs χ st m j ⊆ A := fun a ha => by
    obtain ⟨l, hl, rfl⟩ := (mem_Dj hM χ hm2 hst).1 ha
    by_contra hn; exact (h1 l hl).ne' (h3.2.1 _ hn)
  have c1 := card_eq hM χ hm2 hst (stc_fac hM χ hm2 hst hA) (of_fac hM χ hm2 hst).1
  have c2 : (Dj' cs χ st m j).card + 1 = (OF cs χ st m).card := Finset.card_erase_add_one (mem_OF χ j)
  obtain ⟨a, ha, e⟩ := (Finset.covBy_iff_exists_insert).1 (Finset.covBy_iff_card_sdiff_eq_one.2 ⟨h2, by rw [Finset.card_sdiff_of_subset h2]; omega⟩)
  exact ⟨a, ha, e.symm⟩

include hM hst hm2 in
theorem lst_lab {j : B} {a : Cl} (ha : a ∉ Dj' cs χ st m j) : Lst (insert a (Dj' cs χ st m j)) (lab cs χ st m j a) := by
  constructor
  · intro l l' h
    unfold lab at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · exact absurd ((mem_Dj hM χ hm2 hst).2 ⟨l', h2, h.symm⟩) ha
    · exact absurd ((mem_Dj hM χ hm2 hst).2 ⟨l, h1, h⟩) ha
    · exact (of_fac hM χ hm2 hst).2 h
  · intro v
    rw [Finset.mem_insert, mem_Dj hM χ hm2 hst]; unfold lab
    constructor
    · rintro (h | ⟨l, hl, h⟩)
      · exact ⟨j, by rw [ite_eq_left rfl, h]⟩
      · exact ⟨l, by rw [ite_eq_right hl, h]⟩
    · rintro ⟨l, h⟩
      split_ifs at h with h1
      · exact Or.inl h.symm
      · exact Or.inr ⟨l, h1, h⟩

include hM hst hm2 in
/-- the square of the moving coordinate does not depend on the star -/
theorem sq_eq {j : B} {z : V × V} (h1 : ∀ l, l ≠ j → 0 < psiV χ st m z (vO cs χ st m l)) {a a' : Cl} (ha : a ∉ Dj' cs χ st m j) (ha' : a' ∉ Dj' cs χ st m j)
    (hz : z ∈ Stc χ st m (insert a (Dj' cs χ st m j))) (hz' : z ∈ Stc χ st m (insert a' (Dj' cs χ st m j))) : QU χ st m (insert a' (Dj' cs χ st m j)) z a' ^ 2 = QU χ st m (insert a (Dj' cs χ st m j)) z a ^ 2 := by
  obtain ⟨-, c2, c3, -⟩ := flat3 hM χ hm2 hst
  set D := Dj' cs χ st m j with hD
  have hDp : ∀ v ∈ D, 0 < psiV χ st m z v := fun v hv => by
    obtain ⟨l, h3, rfl⟩ := (mem_Dj hM χ hm2 hst).1 hv; exact h1 l h3
  have key : ∀ S, Relation.ReflTransGen (fun S T => ∃ C y f a₀ q₀ c g, Chg χ st m z S C y f a₀ q₀ c g ∧ T = newF χ st m S y a₀ q₀ g) (insert a D) S → ∀ b, b ∉ D → S = insert b D → QU χ st m S z b ^ 2 = QU χ st m (insert a D) z a ^ 2 := by
    intro S hS
    induction hS with
    | refl =>
      intro b hb e
      have : b ∈ insert a D := by rw [e]; exact Finset.mem_insert_self _ _
      rw [(Finset.mem_insert.1 this).resolve_right hb]
    | @tail S T h0 hs ih =>
      intro b hb e
      obtain ⟨C, y, f, a₀, q₀, c, g, k1, rfl⟩ := hs
      obtain ⟨n1, n2, -, n4, -⟩ := c2 _ _ _ _ _ _ _ _ _ k1
      obtain ⟨a1, i1, i2⟩ := ins hM χ hm2 hst h1 k1.2.2.1
      rw [← hD] at i1 i2
      have m1 : cl χ st m a₀ (y a₀) ∈ insert a1 D := by rw [← i2]; exact Finset.mem_coe.1 ((k1.1.vec _).2 ⟨a₀, k1.2.1, rfl⟩)
      have m2 : cl χ st m a₀ (y a₀) = a1 := (Finset.mem_insert.1 m1).resolve_right fun h => (hDp _ h).ne' k1.2.2.2.1
      have m3 : nwv χ st m y a₀ q₀ g ∈ insert b D := by rw [← e]; unfold newF; simp
      have m4 : nwv χ st m y a₀ q₀ g = b := (Finset.mem_insert.1 m3).resolve_right fun h => n1 (by rw [i2]; exact Finset.mem_insert_of_mem h)
      rw [← m4, n4, m2, neg_sq]
      exact ih a1 i1 i2
  exact key _ (c3 z _ _ hz hz') a' ha' rfl

include hM hst hm2 in
/-- two facets at `z` that are linked with one `B'` and differ at one vertex are a flip of each other -/
theorem mkflp {D : Finset Cl} {a a' : Cl} (ha : a ∉ D) (ha' : a' ∉ D) (hne : a ≠ a') {z : V × V} {B' : Finset Cl} (h : (PP).At z (insert a D) B') (h' : (PP).At z (insert a' D) B') (s : Bool)
    (hs : 0 < bsg s * (PP).im (insert a D) z a) : ∃ c, FANVM.Flp PP s (insert a D) a a' (insert a' D) c := by
  have hF := ((PP).lkF h.1).1
  obtain ⟨q, c, H⟩ := (PP).flA hF a (Finset.mem_insert_self _ _) s
  have hph : ∀ i, 0 ≤ (PP).phi z i := by obtain ⟨_, _, _, _, k, _⟩ := (PP).cov z; exact k
  have hrow : ∀ b ∈ B', 0 ≤ bsg s * (PP).g (insert a D) a b := by
    rw [PM.im_eq h, Finset.mul_sum] at hs
    rcases (PP).rg h.1 a (Finset.mem_insert_self _ _) with k | k
    · cases s with
      | true => intro b hb; have := k b hb; simpa [bsg] using this
      | false =>
        exfalso; refine absurd hs (not_lt.2 (Finset.sum_nonpos fun b hb => ?_))
        have := mul_nonneg (k b hb) (hph b); simp only [bsg]; simp; linarith
    · cases s with
      | false => intro b hb; have := k b hb; simp [bsg]; linarith
      | true =>
        exfalso; refine absurd hs (not_lt.2 (Finset.sum_nonpos fun b hb => ?_))
        have := mul_nonneg_of_nonpos_of_nonpos (k b hb) (neg_nonpos.2 (hph b)); simp only [bsg]; simp; linarith
  have hee : ∀ q, insert q ((insert a D).erase a) = insert q D := fun q => by
    ext v; simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (h | ⟨h, h' | h'⟩)
      exacts [Or.inl h, absurd h' h, Or.inr h']
    · rintro (h | h)
      exacts [Or.inl h, Or.inr ⟨fun e => ha (e ▸ h), Or.inr h⟩]
  obtain ⟨k1, k2, k3, k4⟩ := H B' h.1 hrow
  have k5 := k4 (insert a' D) h'.1 (fun e => by
    have : a' ∈ insert a D := by rw [← e]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact hne h.symm
    · exact ha' h) (fun v hv => by
      have hv' := (Finset.mem_insert.1 (Finset.mem_of_mem_erase hv)).resolve_left (Finset.ne_of_mem_erase hv)
      exact Finset.mem_insert_of_mem hv')
  rw [hee] at k5
  have : q = a' := by
    have : q ∈ insert a' D := by rw [k5]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.1 this).resolve_right fun h => k1 (Finset.mem_insert_of_mem h)
  subst this
  exact ⟨c, k1, (hee _).symm, fun B2 l r => by obtain ⟨-, u2, u3, -⟩ := H B2 l r; exact ⟨by rw [← hee]; exact u2, u3⟩⟩

theorem single_flip (j : B) (s : ℝ) (c : B → ℝ) : (fun l => if l = j then ∑ e ∈ Finset.univ.erase j, (Pi.single j s : B → ℝ) e * c e - (Pi.single j s : B → ℝ) j else (Pi.single j s : B → ℝ) l) = Pi.single j (-s) := by
  funext l
  rw [Finset.sum_eq_zero fun e he => by rw [Pi.single_eq_of_ne (Finset.mem_erase.1 he).1, zero_mul]]
  split_ifs with h
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]

include hM hst hm2 in
/-- **near a regular point the square of the moving coordinate is the square of one real flat function** -/
theorem sq_germ {j : B} {z : V × V} (hz : ¬ OnMir cs z) (h1 : ∀ l, l ≠ j → 0 < psiV χ st m z (vO cs χ st m l)) {a : Cl} (ha : a ∉ Dj' cs χ st m j) (hzA : z ∈ Stc χ st m (insert a (Dj' cs χ st m j))) :
    ∃ g, Fl χ st m z g ∧ ∀ᶠ z' in 𝓝 z, ∀ b, b ∉ Dj' cs χ st m j → z' ∈ Stc χ st m (insert b (Dj' cs χ st m j)) → g z' ^ 2 = QU χ st m (insert b (Dj' cs χ st m j)) z' b ^ 2 := by
  classical
  set D := Dj' cs χ st m j with hD
  have hmF : ∀ {A}, z ∈ Stc χ st m A → A ∈ (PP).F := fun h => (mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst h)
  have hj : ∀ b, lab cs χ st m j b j = b := fun b => ite_eq_left rfl
  have hlb : ∀ b b' l, l ≠ j → lab cs χ st m j b' l = lab cs χ st m j b l := fun b b' l hl => by unfold lab; rw [ite_eq_right hl, ite_eq_right hl]
  have ime : ∀ A v, (PP).im A z v = (QU χ st m A z v).im := fun A v => by rw [QU_eq hM χ hm2 hst]; unfold PM.QA; simp
  have hL := lst_lab hM χ hm2 hst (j := j) ha
  rw [← hD] at hL
  have hvs := lst_vs hL
  obtain ⟨c, c1, c2, -⟩ := ch_exD hM χ hm2 hst hz hL.1 (by rw [← hvs]; exact hzA)
  let g : V × V → ℂ := fun z' => ∑ i, ((Pi.single j 1 : B → ℝ) i : ℂ) * c z' i
  have hg : Fl χ st m z g := ch_fl c1 c1.src _
  have g0 : RpC χ st m (insert a D) (lab cs χ st m j a) (Pi.single j 1) z g := by
    unfold RpC; filter_upwards [c.open_source.mem_nhds c1.src] with z' b1 b2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [c2 z' b1 (by rw [← hvs]; exact b2) l, ← hvs]
  have hreg : ∀ b, z ∈ Stc χ st m (insert b D) → psiV χ st m z b = 0 → (QU χ st m (insert b D) z b).im ≠ 0 := fun b hb h0 h =>
    hz (((flat3 hM χ hm2 hst).2.2.2.2.1 z).2 ⟨_, hb, b, Finset.mem_insert_self _ _, h0, h⟩)
  have key : ∀ A, z ∈ Stc χ st m A → ∀ b, b ∉ D → A = insert b D → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ RpC χ st m (insert b D) (lab cs χ st m j b) (Pi.single j s) z g := by
    intro A hA
    have hS0 := hzA
    have hA0 := hA
    rw [Stc_eq hM χ hm2 hst] at hS0 hA0
    obtain ⟨B0, h0⟩ := hS0
    obtain ⟨B1, h1'⟩ := hA0
    have ch := (PP).gal z h0.1 h0.2.1 h0.2.2 h1'.1 h1'.2.1 h1'.2.2
    suffices H : ∀ Q : Finset Cl × Finset Cl, Relation.ReflTransGen (fun P Q : Finset Cl × Finset Cl => ((PP).lk P.1 P.2 ∧ (∀ i, i ∉ P.1 → (PP).psi z i = 0) ∧ ∀ i, i ∉ P.2 → (PP).phi z i = 0) ∧
      ((PP).lk Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → (PP).psi z i = 0) ∧ ∀ i, i ∉ Q.2 → (PP).phi z i = 0) ∧
      ((P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card) ∨ (P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))) (insert a D, B0) Q → ∀ b, b ∉ D → Q.1 = insert b D → ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ RpC χ st m (insert b D) (lab cs χ st m j b) (Pi.single j s) z g from H _ ch
    intro Q hQ
    induction hQ with
    | refl =>
      intro b hb e
      have : b ∈ insert a D := by have e : insert a D = insert b D := e; rw [e]; exact Finset.mem_insert_self _ _
      rw [(Finset.mem_insert.1 this).resolve_right hb]; exact ⟨1, Or.inl rfl, g0⟩
    | @tail S T _ hs ih =>
      intro b hb e
      obtain ⟨hS, hT, h2⟩ := hs
      have aS : (PP).At z S.1 S.2 := hS
      have aT : (PP).At z T.1 T.2 := hT
      have sS : z ∈ Stc χ st m S.1 := by rw [Stc_eq hM χ hm2 hst]; exact ⟨_, aS⟩
      have sT : z ∈ Stc χ st m T.1 := by rw [Stc_eq hM χ hm2 hst]; exact ⟨_, aT⟩
      obtain ⟨b0, i1, i2⟩ := ins hM χ hm2 hst h1 sS
      rw [← hD] at i1 i2
      obtain ⟨s, s1, s2⟩ := ih b0 i1 i2
      by_cases hbb : b0 = b
      · subst hbb; exact ⟨s, s1, s2⟩
      have e2 : S.2 = T.2 := by
        rcases h2 with h2 | h2
        · exfalso; apply hbb
          have : b ∈ insert b0 D := by rw [← i2, h2.1, e]; exact Finset.mem_insert_self _ _
          exact ((Finset.mem_insert.1 this).resolve_right hb).symm
        · exact h2.1
      rw [i2] at aS sS; rw [e, ← e2] at aT; rw [e] at sT
      have p0 : psiV χ st m z b0 = 0 := aT.2.1 b0 fun h => (Finset.mem_insert.1 h).elim hbb i1
      have p1 : psiV χ st m z b = 0 := aS.2.1 b fun h => (Finset.mem_insert.1 h).elim (Ne.symm hbb) hb
      have L0 := lst_lab hM χ hm2 hst (j := j) i1
      have L1 := lst_lab hM χ hm2 hst (j := j) hb
      refine ⟨-s, by rcases s1 with h | h <;> rw [h] <;> simp, ?_⟩
      rcases lt_or_gt_of_ne (hreg b0 sS p0) with h3 | h3
      ·
        obtain ⟨c', f1⟩ := mkflp hM χ hm2 hst i1 hb hbb aS aT false (by rw [ime]; simp only [bsg]; simp; exact h3)
        obtain ⟨B3, -, -, f2, -⟩ := f1.at aS (Finset.mem_insert_self _ _) p0 (by rw [ime]; simp only [bsg]; simp; exact h3.le)
        have h4 : 0 < (QU χ st m (insert b D) z b).im := by rw [← ime, f2, ime]; linarith
        obtain ⟨c'', f3⟩ := mkflp hM χ hm2 hst hb i1 (Ne.symm hbb) aT aS true (by rw [ime]; simp only [bsg]; simpa using h4)
        obtain ⟨L, hL'⟩ := rp_ex hM χ hm2 hst (hmF sT) L1 hz sT hg
        have w := rp_wall hM χ hm2 hst (hmF sT) (hmF sS) L1 L0 (j := j) (fun l hl => hlb _ _ l hl) (by rw [hj, hj]; exact f3) hz sT (by rw [hj]; exact p1) (by rw [hj]; exact h4) hg hL'
        have u := rp_uniq hM χ hm2 hst (hmF sS) L0 hz sS hg w s2
        have uz : ∀ l, l ≠ j → L l = 0 := fun l hl => by have := congrFun u l; rwa [ite_eq_right hl, Pi.single_eq_of_ne hl] at this
        have uj : L j = -s := by
          have := congrFun u j
          rw [ite_eq_left rfl, Pi.single_eq_same, Finset.sum_eq_zero fun e he => by rw [uz e (Finset.mem_erase.1 he).1, zero_mul]] at this
          linarith
        have : L = Pi.single j (-s) := by
          funext l; by_cases hl : l = j
          · subst hl; rw [Pi.single_eq_same, uj]
          · rw [Pi.single_eq_of_ne hl, uz l hl]
        rwa [this] at hL'
      · obtain ⟨c', f1⟩ := mkflp hM χ hm2 hst i1 hb hbb aS aT true (by rw [ime]; simp only [bsg]; simpa using h3)
        have w := rp_wall hM χ hm2 hst (hmF sS) (hmF sT) L0 L1 (j := j) (fun l hl => hlb _ _ l hl) (by rw [hj, hj]; exact f1) hz sS (by rw [hj]; exact p0) (by rw [hj]; exact h3) hg s2
        rwa [single_flip j s fun e => c' (lab cs χ st m j b0 e)] at w
  refine ⟨g, hg, ?_⟩
  obtain ⟨T, hT⟩ := hg
  obtain ⟨T4, hT4, e, e0, e1, -⟩ := (flat4 hM χ hm2 hst hz).2 _ hzA
  filter_upwards [hT, e.open_source.mem_nhds e0] with z' a1 a2 b hb hzb
  have hzb' := (e1 z' a2).2 _ hzb
  obtain ⟨s, s1, s2⟩ := key _ hzb' b hb rfl
  have L1 := lst_lab hM χ hm2 hst (j := j) hb
  have hvb := lst_vs L1
  have e3 : ∀ z'', ∑ v ∈ insert b D, (T (insert b D) v : ℂ) * QU χ st m (insert b D) z'' v = ∑ l, ((fun l => T (insert b D) (lab cs χ st m j b l)) l : ℂ) * QU χ st m (insert b D) z'' (lab cs χ st m j b l) := fun z'' => by
    have := vs_sum L1.1 (fun v => (T (insert b D) v : ℂ) * QU χ st m (insert b D) z'' v)
    rwa [← hvb] at this
  have s3 : RpC χ st m (insert b D) (lab cs χ st m j b) (fun l => T (insert b D) (lab cs χ st m j b l)) z g := by
    unfold RpC; filter_upwards [hT] with z'' b1 b2; rw [b1 _ b2, e3]
  have u := rp_uniq hM χ hm2 hst (hmF hzb') L1 hz hzb' ⟨T, hT⟩ s3 s2
  rw [a1 _ hzb, e3 z']
  have u' : ∀ l, T (insert b D) (lab cs χ st m j b l) = (Pi.single j s : B → ℝ) l := fun l => congrFun u l
  simp only [u']
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl]; simp) fun h => absurd (Finset.mem_univ j) h, Pi.single_eq_same, hj]
  rcases s1 with h | h <;> rw [h] <;> push_cast <;> ring

end A

end PLZ5
