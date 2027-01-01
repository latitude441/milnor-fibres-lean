/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TauEx

@[expose] public section

/-!
# Linked facets at level one: complements, signs of the exchange matrix, and the flip

HAND PROOF. `m = 1`, and `A` is a facet over a cluster `C`.
(1) `next_ex1`: each label of a cluster has a complement (`PERC.flips`). `g_nonneg1`: the coefficients of the exchange relation of a flip are `≥ 0`; the expansion of a vector in a cluster is unique (`uniq_exp`), so they can be compared with those of the flip relation.
(2) `link_ex`: if the label `b` of `A` is replaced by its next complement `q`, the vectors at the other labels stay the same and the new vector is `y_q = ∑ g_e y_e - y_b`, then the result is a facet that is linked with `A`. `next_link1` and `prev_link1` apply this to a facet linked with `A`, when the row of `b` in the matrix is `≥ 0` or `≤ 0`.
(3) `two_cpl`: in the window that starts at the time of `b` only `b` and its next complement complete the other labels to a cluster; a third label would give a compatible set with `n + 1` labels.
(4) `same_fct`: a facet linked with `A` is determined by its cluster. `K_row1`: each row of the matrix of a linked pair has one sign.
(5) `flip2_1`: the two matrices of a linked pair are inverse (`GK_one1`). A row of one sign cannot be `0`, so exactly one of the two flips at each wall is linked with `A` again; `col_rule1` gives the new column of the matrix.

FIDELITY. This is a support file. It states no printed result of the paper. The statements (3) to (5) are for the level `m = 1`; `link_ex` is for each `m ≥ 1`.
-/

set_option linter.unusedVariables false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option linter.unusedFintypeInType false

namespace LVONEM

open F1 F16 FUSSPL VIII11M FIVEFLIPS

section

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "OM" => VIII11J.om M

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D D₁ : Set (ℤ × B)} {y y' y₁ : ℤ × B → B →₀ ℝ} {f f' f₁ : ℤ → W} {A A' E E' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K G₁ : ℤ × B → ℤ × B → ℝ}

variable {b b₀ b₁ q : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

include hM hst in
/-- the next and the previous complement exist at the level one -/
theorem next_ex1 (hC : IsCl χ st 1 C) (hb : b ∈ C) :
    (∃ b₁ c g, IsNext χ st 1 (Rem χ st 1 C b) b b₁ c g) ∧ ∃ b₀ c g, IsNext χ st 1 (Rem χ st 1 C b) b₀ b c g := by
  obtain ⟨⟨p, hp, -⟩, ⟨r, hr, -⟩⟩ := PERC.flips hM χ (m := 1) le_rfl hst hC hb
  have key : ∀ {u v : ℤ × B}, PERC.Nxt χ st 1 (Rem χ st 1 C b) u v → ∃ c g, IsNext χ st 1 (Rem χ st 1 C b) u v c g := fun {u v} h => by
    obtain ⟨κ, k1, k2, k3, -⟩ := h.rel
    exact ⟨1, κ, (cpl_iff hM χ le_rfl hst _ _).2 ⟨h.pl, h.cl⟩, (cpl_iff hM χ le_rfl hst _ _).2 ⟨h.pl', h.cl'⟩, h.lo, h.hi, one_pos, k1, by rw [one_smul, ← k3]; abel, by rw [h.brk]; norm_num⟩
  exact ⟨⟨p, key hp⟩, ⟨r, key hr⟩⟩

include hM hst in
/-- the numbers `c_e` are `≥ 0` at the level one -/
theorem g_nonneg1 (hC : IsCl χ st 1 C) (hb : b ∈ C) (hn : IsNext χ st 1 (Rem χ st 1 C b) b b₁ c g) : ∀ e, 0 ≤ g e := by
  have hL := L1 χ
  have hh := PERC.two_h hM χ
  obtain ⟨⟨p, h, -⟩, -⟩ := PERC.flips hM χ (m := 1) le_rfl hst hC hb
  have hlo := hn.lo; have hhi := hn.hi; have plo := h.lo; have phi := h.hi
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ le_rfl hst _ _).1 hn.cpl₁
  have e : b₁ = p := by
    rcases le_total b₁.1 p.1 with h1 | h1
    · exact (h.gap b₁ p1 hC₁ (by omega) h1).resolve_left fun e => by rw [e] at hlo; omega
    · exact ((no_other hM χ le_rfl hst hC hb hn ((cpl_iff hM χ le_rfl hst _ _).2 ⟨h.pl', h.cl'⟩) (by omega) h1).resolve_left fun e => by rw [e] at plo; omega).symm
  subst e
  obtain rfl := c_one hM χ le_rfl hst hC hb hn
  obtain ⟨κ, k1, k2, k3, -⟩ := h.rel
  have r1 : g.sum (fun e r => r • dv χ e) = κ.sum fun e r => r • dv χ e := by
    have := hn.rel; rw [one_smul] at this; rw [← k3, this]; abel
  have sum_eq : ∀ κ : (ℤ × B) →₀ ℝ, (∀ e ∈ κ.support, e ∈ Rem χ st 1 C b ∧ b.1 < e.1 ∧ e.1 < b₁.1) → κ.sum (fun e r => r • dv χ e) = ∑ e ∈ Wn χ 1 C b.1, κ e • dv χ e := fun κ hκ =>
    Finsupp.sum_of_support_subset κ (fun e he => by obtain ⟨e1, e2, e3⟩ := hκ e he; exact (mem_Wn χ).2 ⟨e1.1, by omega, by omega⟩) _ fun e _ => zero_smul ℝ _
  rw [sum_eq g hn.sup, sum_eq κ k1] at r1
  have r2 := uniq_exp hM χ hC.1 (u := fun e => g e) (v := fun e => κ e) r1
  intro e
  by_cases he : e ∈ g.support
  · obtain ⟨e1, e2, e3⟩ := hn.sup e he
    have := r2 e ((mem_Wn χ).2 ⟨e1.1, by omega, by omega⟩)
    rw [this]; exact k2 e
  · exact (Finsupp.notMem_support_iff.1 he).ge

include hM hst in
theorem flip1_1 : FLIP1 cs χ st 1 := by
  intro C hC b hb
  refine ⟨(next_ex1 hM χ hst hC hb).1, (next_ex1 hM χ hst hC hb).2, fun b₁ c g hn => ⟨fun q hq h0 h1 => no_other hM χ le_rfl hst hC hb hn hq h0 h1, ?_, g_nonneg1 hM χ hst hC hb hn⟩⟩
  obtain rfl := c_one hM χ le_rfl hst hC hb hn
  refine ⟨rfl, ?_⟩
  have := hn.rel; rw [one_smul] at this; rw [this]; abel

include hM hst hm in
/-- the linking lemma of FIVEFLIPS (1.1) at every level `m ≥ 1` -/
theorem link_ex (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) {b q : ℤ × B} (hb : b ∈ D)
    (hq : IsCl χ st m (Add χ st m (Rem χ st m D b) q)) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) {S : Finset (ℤ × B)} {g : ℤ × B → ℝ}
    (hS : ∀ e ∈ S, e ∈ Rem χ st m D b ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) (rel : lv χ b + lv χ q = ∑ e ∈ S, g e • lv χ e)
    (H1 : ∀ a ∈ C, χ.order + 1 ≤ q.1 - a.1 → q.1 - a.1 ≤ Lp χ m - 1 → bk χ a q = 0)
    (H2 : ∀ a ∈ C, 0 ≤ q.1 - a.1 → q.1 - a.1 ≤ Lp χ m - 1 → ∀ x ∈ Wn χ m D a.1, SL χ st m b x → K x a ≠ 0 → x = b) :
    ∃ y₁ f₁ A₁, Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ q = (∑ e ∈ S, g e • y' e) - y' b ∧
      Linked χ st m A A₁ := by
  have hL := PERC.LL_ge hM χ hm
  have ho := ord_pos hM χ
  have hD := hA'.clu.1
  have hN := rem_pc hM χ hst hD b
  set s := min b.1 q.1 with hs
  have hs1 : s ≤ b.1 ∧ s ≤ q.1 ∧ b.1 ≤ s + χ.order ∧ q.1 ≤ s + χ.order := by omega
  have hmx : max b.1 q.1 ≤ s + χ.order := by omega
  obtain ⟨y₁, f₁, hB, hf⟩ := fct_ex hM χ hm hst hq (f' s) s
  have hyN : ∀ e ∈ Rem χ st m D b, y₁ e = y' e := by
    refine vec_agree hM χ hst hq.1 hD hB.tw hA'.tw (fun x hx => Or.inl hx) (fun x hx => hx.1) (fun x hx k => hN.sh x hx k) s fun a ha h1 h2 => ?_
    rw [hB.el s a ((mem_Wn χ).2 ⟨Or.inl ha, h1, h2⟩), hf, hA'.el s a ((mem_Wn χ).2 ⟨ha.1, h1, h2⟩)]
  have hyq : y' b + y₁ q = ∑ e ∈ S, g e • y₁ e := by
    rw [hB.el s q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩), hf, hA'.el s b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩), ← map_add, rel, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨e1, e2, e3⟩ := hS e he
    rw [map_smul, hB.el s e ((mem_Wn χ).2 ⟨Or.inl e1, by omega, by omega⟩), hf]
  refine ⟨y₁, f₁, _, hB, hyN, ?_, ?_⟩
  · rw [eq_sub_iff_add_eq', hyq]
    exact Finset.sum_congr rfl fun e he => by rw [hyN e (hS e he).1]
  intro v hv v' hv'
  obtain ⟨x, hx, rfl⟩ := (hB.vec v').1 hv'
  rcases hx with hx | ⟨k, rfl⟩
  · rw [hyN x hx]; exact h v hv _ ((hA'.vec _).2 ⟨x, hx.1, rfl⟩)
  rw [vtx_lift hM χ hst hB (mem_add χ q)]
  obtain ⟨a₀, ha₀, rfl⟩ := (hA.vec v).1 hv
  obtain ⟨j, j1, j2⟩ := win_ex hM χ (st := st) (m := m) (q.1 - Lp χ m + 1) a₀
  have ha := hA.clu.1.sh a₀ ha₀ j
  rw [← vtx_lift hM χ hst hA ha₀ j]
  generalize shk χ st m j a₀ = a at ha j1 j2
  refine (LkV_iff hM χ hm hst (hA.clu.1.pl a ha) (hq.1.pl q (mem_add χ q)) (by omega) (by omega) _ _).2 ⟨f₁ a.1, ?_, ?_, ?_⟩
  · have e1 := d_to_l hM χ hm hst (hA.clu.1.pl a ha) (S := Wn χ m D a.1) (fun x hx => hD.pl x ((mem_Wn χ).1 hx).1) (fun x => K x a) (hK a ha)
    rw [K_vec hM χ hm hst hA hA' h hK ha, e1, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_smul]
    by_cases h0 : K x a = 0
    · rw [h0, zero_smul, zero_smul]
    congr 1
    obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 hx
    by_cases hxb : SL χ st m b x
    · obtain rfl := H2 a ha (by omega) (by omega) x hx hxb h0
      have e2 : lv χ x = (∑ e ∈ S, g e • lv χ e) - lv χ q := by rw [← rel]; abel
      have e3 : y' x = (∑ e ∈ S, g e • y₁ e) - y₁ q := by rw [← hyq]; abel
      rw [e2, e3, map_sub, map_sum, hB.el a.1 q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩)]
      congr 1
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨p1, p2, p3⟩ := hS e he
      rw [map_smul, hB.el a.1 e ((mem_Wn χ).2 ⟨Or.inl p1, by omega, by omega⟩)]
    · rw [← hyN x ⟨x1, hxb⟩, hB.el a.1 x ((mem_Wn χ).2 ⟨Or.inl ⟨x1, hxb⟩, x2, x3⟩)]
  · exact hB.el a.1 q ((mem_Wn χ).2 ⟨mem_add χ q, by omega, by omega⟩)
  · by_cases h2 : q.1 - a.1 ≤ χ.order
    · exact Or.inl h2
    · exact Or.inr (H1 a ha (by omega) (by omega))

include hM hst in
theorem bk_top {a q : ℤ × B} (ha : IsPl χ a) (hq : IsPl χ q) (h : q.1 - a.1 = χ.order + 1) : bk χ a q = 0 := by
  have := ord_pos hM χ
  exact le_antisymm (bk_np hM χ ha hq (by omega) (by omega)) (bk_nn hM χ hst ha hq (by omega) (by omega))

include hM hst in
/-- a lift of `b` at the distance one or zero -/
theorem SL_near {b x : ℤ × B} (h : SL χ st 1 b x) (h1 : -(2 * Lp χ 1) < x.1 - b.1) (h2 : x.1 - b.1 < 2 * Lp χ 1) : x = b ∨ x = shk χ st 1 1 b ∨ x = shk χ st 1 (-1) b := by
  have hL := L_pos hM χ (m := 1)
  obtain ⟨k, rfl⟩ := h
  rw [sh_fst'] at h1 h2
  have : k = 0 ∨ k = 1 ∨ k = -1 := by
    have a1 : k < 2 := by by_contra h; have h := not_lt.1 h; nlinarith
    have a2 : -2 < k := by by_contra h; have h := not_lt.1 h; nlinarith
    omega
  rcases this with rfl | rfl | rfl
  · exact Or.inl (sh_zero' χ b)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

include hM hst in
/-- if the row of `b` is `≥ 0`, the facet with the next complement is linked with `A`: level one -/
theorem next_link1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hK : IsK χ 1 C D K) (hb : b ∈ D)
    (hn : IsNext χ st 1 (Rem χ st 1 D b) b b₁ c g) (hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ 1 - 1 → 0 ≤ K b a) :
    ∃ y₁ f₁ A₁, Fct χ st 1 (Add χ st 1 (Rem χ st 1 D b) b₁) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st 1 D b, y₁ e = y' e) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y' e) - y' b ∧
      Linked χ st 1 A A₁ := by
  have hL := L1 χ
  have ho := ord_pos hM χ
  have hD := hA'.clu.1
  obtain rfl := c_one hM χ le_rfl hst hA'.clu hb hn
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ le_rfl hst _ _).1 hn.cpl₁
  have hlo := hn.lo
  have hhi := hn.hi
  have hml := lk_ml1 hM χ le_rfl hst hA hA' h
  refine link_ex hM χ le_rfl hst hA hA' h hK hb hC₁ hhi (by omega) (fun e he => ?_) (rel_l χ hM le_rfl hst (N := Rem χ st 1 D b) (fun x hx => hD.pl x hx.1) (hD.pl b hb) p1 hn)
    (fun a ha h1 h2 => bk_top hM χ hst (hA.clu.1.pl a ha) p1 (by omega)) fun a ha h1 h2 x hx hs h0 => ?_
  · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1, by omega, by omega⟩
  · have hrg := K_rng hM χ hD hml hK ha hx h0
    rcases SL_near hM χ hst hs (by omega) (by omega) with e | e | e
    · exact e
    · exfalso
      have e1 : x.1 = b.1 + 1 * Lp χ 1 := by rw [e, sh_fst']
      have ea : a = shk χ st 1 1 (shk χ st 1 (-1) a) := by rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
      have ha0 := hA.clu.1.sh a ha (-1)
      have e2 : (shk χ st 1 (-1) a).1 = a.1 + (-1) * Lp χ 1 := sh_fst' χ _ _
      have e3 := K_sh hM χ le_rfl hst hA.clu.1 hD hK 1 ha0 (b := b) ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)
      rw [← ea, ← e] at e3
      have e4 := ((K_sgn hM χ hst hA.clu hA'.clu hK hb hC₁ hlo hhi).1 _ ((mem_Wn χ).2 ⟨ha0, by omega, by omega⟩)).2 (by omega)
      have e5 := hr _ ha0 (by omega) (by omega)
      exact h0 (by rw [e3]; exact le_antisymm e4 e5)
    · exfalso
      have e1 : x.1 = b.1 + (-1) * Lp χ 1 := by rw [e, sh_fst']
      omega

include hM hst in
/-- if the row of `b` is `≤ 0`, the facet with the previous complement is linked with `A`: level one -/
theorem prev_link1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hK : IsK χ 1 C D K) (hb : b ∈ D)
    (hn : IsNext χ st 1 (Rem χ st 1 D b) b₀ b 1 g) (hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ 1 - 1 → K b a ≤ 0) :
    ∃ y₁ f₁ A₁, Fct χ st 1 (Add χ st 1 (Rem χ st 1 D b) b₀) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st 1 D b, y₁ e = y' e) ∧ y₁ b₀ = (∑ e ∈ g.support, g e • y' e) - y' b ∧
      Linked χ st 1 A A₁ := by
  have hL := L1 χ
  have ho := ord_pos hM χ
  have hD := hA'.clu.1
  obtain ⟨p0, hC₀⟩ := (cpl_iff hM χ le_rfl hst _ _).1 hn.cpl
  have hlo := hn.lo
  have hhi := hn.hi
  have hml := lk_ml1 hM χ le_rfl hst hA hA' h
  have rel := rel_l χ hM le_rfl hst (N := Rem χ st 1 D b) (fun x hx => hD.pl x hx.1) p0 (hD.pl b hb) hn
  rw [add_comm] at rel
  refine link_ex hM χ le_rfl hst hA hA' h hK hb hC₀ (by omega) hhi (fun e he => ?_) rel
    (fun a ha h1 h2 => bk_top hM χ hst (hA.clu.1.pl a ha) p0 (by omega)) fun a ha h1 h2 x hx hs h0 => ?_
  · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1, by omega, by omega⟩
  · have hrg := K_rng hM χ hD hml hK ha hx h0
    rcases SL_near hM χ hst hs (by omega) (by omega) with e | e | e
    · exact e
    · exfalso
      have e1 : x.1 = b.1 + 1 * Lp χ 1 := by rw [e, sh_fst']
      omega
    · exfalso
      have e1 : x.1 = b.1 + (-1) * Lp χ 1 := by rw [e, sh_fst']
      have eb : shk χ st 1 1 x = b := by rw [e, sh_sh' hM χ hst, add_neg_cancel, sh_zero']
      have ha0 := hA.clu.1.sh a ha 1
      have e2 : (shk χ st 1 1 a).1 = a.1 + 1 * Lp χ 1 := sh_fst' χ _ _
      have e6 : (shk χ st 1 1 b₀).1 = b₀.1 + 1 * Lp χ 1 := sh_fst' χ _ _
      have e3 := K_sh hM χ le_rfl hst hA.clu.1 hD hK 1 ha hx
      rw [eb] at e3
      have e4 := ((K_sgn hM χ hst hA.clu hA'.clu hK hb (q := shk χ st 1 1 b₀) (by rw [add_SL hM χ hst _ ⟨1, rfl⟩]; exact hC₀) (by omega) (by omega)).1 _ ((mem_Wn χ).2 ⟨ha0, by omega, by omega⟩)).1 (by omega)
      have e5 := hr _ ha0 (by omega) (by omega)
      exact h0 (by rw [← e3]; exact le_antisymm e5 e4)

include hM hst in
/-- **the complements of `D - b` at the level one**: in the window that starts at `t_b` there are only `b` and the next complement -/
theorem two_cpl (hD : IsCl χ st 1 D) (hb : b ∈ D) (hn : IsNext χ st 1 (Rem χ st 1 D b) b b₁ c g) (hq : IsCl χ st 1 (Add χ st 1 (Rem χ st 1 D b) q)) (h0 : b.1 ≤ q.1) (h1 : q.1 ≤ b.1 + χ.order + 1) :
    q = b ∨ q = b₁ := by
  have hL := L1 χ
  have ho := ord_pos hM χ
  have pq := hq.1.pl q (mem_add χ q)
  rcases le_or_gt q.1 b₁.1 with h | h
  · exact no_other hM χ le_rfl hst hD hb hn ((cpl_iff hM χ le_rfl hst _ _).2 ⟨pq, hq⟩) h0 h
  exfalso
  have hlo := hn.lo; have hhi := hn.hi
  have hqN := nin hM χ hst hD.1 hb hq
  obtain ⟨p1, hC₁⟩ := (cpl_iff hM χ le_rfl hst _ _).1 hn.cpl₁
  obtain rfl := c_one hM χ le_rfl hst hD hb hn
  have hbq : bk χ b q = 0 := by
    have r : dv χ b + dv χ b₁ = ∑ e ∈ g.support, g e • dv χ e := by have := hn.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel
    have r2 := congrArg (fun v => ip M v (lv χ q)) r
    have r3 : ip M (∑ e ∈ g.support, g e • dv χ e) (lv χ q) = 0 := by
      rw [ip_sum' χ]
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨e1, e2, e3⟩ := hn.sup e he
      rw [show ip M (dv χ e) (lv χ q) = 0 from cp0 hM χ hq.1 (mem_add χ q) (Or.inl e1) (fun e' => hqN (e' ▸ e1)) (by omega) (by omega), mul_zero]
    rw [r3, map_add, LinearMap.add_apply] at r2
    have n1 := bk_np hM χ (hD.1.pl b hb) pq (by omega) (by omega)
    have n2 := bk_np hM χ p1 pq (by omega) (by omega)
    unfold bk at n1 n2 ⊢; linarith
  have hqD : q ∉ D := fun h' => by
    have h4 : SL χ st 1 b q := by by_contra h5; exact hqN ⟨h', h5⟩
    have := congrArg Prod.fst (SL_win hM χ h4 (by omega) (by omega)); omega
  have hbW : b ∈ Wn χ 1 D b.1 := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
  have W0 := (Cmp_def χ).1 (Wn_Cmp hM χ hD.1 b.1)
  have hZ : Cmp χ 1 b.1 (insert q (Wn χ 1 D b.1)) := by
    refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨pq, by omega, by omega⟩
      · exact W0.1 x hx
    · rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact absurd rfl hne
      · have y1 := (mem_Wn χ).1 hy'
        by_cases e : y = b
        · subst e; omega
        · exact cp0 hM χ hq.1 (Or.inl ((PERC.rem_win hM χ hbW hy').2 e)) (mem_add χ x) hne.symm (by omega) (by omega)
      · have x1 := (mem_Wn χ).1 hx'
        by_cases e : x = b
        · subst e; exact hbq
        · exact cp0 hM χ hq.1 (mem_add χ y) (Or.inl ((PERC.rem_win hM χ hbW hx').2 e)) hne.symm (by omega) (by omega)
      · exact W0.2 x hx' y hy' hne hle
  have := card_le hM χ hZ
  rw [Finset.card_insert_of_notMem fun h' => hqD ((mem_Wn χ).1 h').1, cl_card hM χ le_rfl hst hD] at this
  omega

include hM hst hm in
/-- a facet that is linked with `A` is determined by its cluster -/
theorem same_fct (hA : Fct χ st m C y f A) (hE : Fct χ st m D y' f' E) (h : Linked χ st m A E) (hE' : Fct χ st m D y₁ f₁ E') (h' : Linked χ st m A E') : E = E' := by
  have e : ∀ b ∈ D, y' b = y₁ b := fun b hb => by rw [ml2 hM χ hm hst hA hE h hb, ml2 hM χ hm hst hA hE' h' hb]
  ext v; rw [hE.vec, hE'.vec]
  exact ⟨fun ⟨a, ha, hv⟩ => ⟨a, ha, by rw [← e a ha]; exact hv⟩, fun ⟨a, ha, hv⟩ => ⟨a, ha, by rw [e a ha]; exact hv⟩⟩

include hM hst in
/-- the cluster of the other facet at the wall of `b` -/
theorem wall_clu (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hb : b ∈ D) (hn : IsNext χ st 1 (Rem χ st 1 D b) b b₁ c g)
    (hE : Fct χ st 1 D₁ y₁ f₁ E) (h1 : Linked χ st 1 A E) (h2 : E ≠ A') (h3 : A' \ {cl χ st 1 b (y' b)} ⊆ E) : D₁ = Add χ st 1 (Rem χ st 1 D b) b₁ := by
  have hL := L1 χ
  have hD := hA'.clu
  have hN := rem_pc hM χ hst hD.1 b
  have sub : Rem χ st 1 D b ⊆ D₁ := fun x hx => by
    have hv : cl χ st 1 x (y' x) ∈ A' \ {cl χ st 1 b (y' b)} := ⟨(hA'.vec _).2 ⟨x, hx.1, rfl⟩, fun e => by
      obtain ⟨k, hk, -⟩ := (VIII11M.cl_iff hM χ hst).1 (Set.mem_singleton_iff.1 e).symm
      exact hx.2 ⟨k, hk⟩⟩
    obtain ⟨a, ha, e⟩ := (hE.vec _).1 (h3 hv)
    obtain ⟨k, hk, -⟩ := (VIII11M.cl_iff hM χ hst).1 e.symm
    rw [hk]; exact hE.clu.1.sh a ha k
  have hne : ¬ D₁ ⊆ D := fun h' => by
    obtain rfl : D₁ = D := Set.Subset.antisymm h' (hE.clu.2 hD.1 h')
    exact h2 (same_fct hM χ le_rfl hst hA hE h1 hA' h)
  obtain ⟨q₀, hq₀, hq₁⟩ := Set.not_subset.1 hne
  obtain ⟨k, k1, k2⟩ := win_ex hM χ (st := st) (m := 1) b.1 q₀
  set q := shk χ st 1 k q₀ with hq
  have hqE : q ∈ D₁ := hE.clu.1.sh _ hq₀ k
  have hqD : q ∉ D := fun h' => hq₁ (by
    have := hD.1.sh _ h' (-k); rw [hq, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this; exact this)
  have hbW : b ∈ Wn χ 1 D b.1 := (mem_Wn χ).2 ⟨hb, by omega, by have := ord_pos hM χ; omega⟩
  have asub : Add χ st 1 (Rem χ st 1 D b) q ⊆ D₁ := by
    rintro x (hx | ⟨j, rfl⟩)
    · exact sub hx
    · exact hE.clu.1.sh _ hqE j
  have pc : IsPC χ st 1 (Add χ st 1 (Rem χ st 1 D b) q) := by
    refine ⟨fun x hx => hE.clu.1.pl x (asub hx), ?_, fun x hx y hy => hE.clu.1.cp x (asub hx) y (asub hy)⟩
    rintro x (hx | hx) j
    · exact Or.inl (hN.sh x hx j)
    · exact Or.inr (SL_trans hM χ hst hx ⟨j, rfl⟩)
  have hcl : IsCl χ st 1 (Add χ st 1 (Rem χ st 1 D b) q) := by
    refine cl_of_card hM χ le_rfl hst pc b.1 ?_
    rw [PERC.wn_add hM χ hbW ⟨k1, k2⟩]
    unfold PERC.Ex
    rw [Finset.card_insert_of_notMem fun h' => hqD ((mem_Wn χ).1 (Finset.mem_erase.1 h').2).1, Finset.card_erase_add_one hbW, cl_card hM χ le_rfl hst hD]
  have e1 : D₁ = Add χ st 1 (Rem χ st 1 D b) q := Set.Subset.antisymm (hcl.2 hE.clu.1 asub) asub
  rcases two_cpl hM χ hst hD hb hn hcl (by omega) (by omega) with e | e
  · exact absurd (e ▸ hb) hqD
  · rw [e1, e]

include hM hst in
theorem K_row1 (hC : IsCl χ st 1 C) (hD : IsCl χ st 1 D) (hK : IsK χ 1 C D K) (hb : b ∈ D) :
    (∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), 0 ≤ K b a) ∨ ∀ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), K b a ≤ 0 := by
  obtain ⟨⟨b₁, c, g, hn⟩, -⟩ := next_ex1 hM χ hst hD hb
  exact (K_sgn hM χ hst hC hD hK hb ((cpl_iff hM χ le_rfl hst _ _).1 hn.cpl₁).2 hn.lo hn.hi).2

include hM hst in
theorem prev_one1 (hD : IsCl χ st 1 D) (hb : b ∈ D) (hn : IsNext χ st 1 (Rem χ st 1 D b) q b c g) : c = 1 := by
  obtain ⟨pq, hQ⟩ := (cpl_iff hM χ le_rfl hst _ _).1 hn.cpl
  rw [← rem_add χ hM hst hD hb hQ] at hn
  exact c_one hM χ le_rfl hst hQ (mem_add χ q) hn

include hM hst in
/-- the constructed facet is a second facet at the wall `A' - b` -/
theorem new_wall1 (hA' : Fct χ st 1 D y' f' A') (hb : b ∈ D) (hB : Fct χ st 1 (Add χ st 1 (Rem χ st 1 D b) q) y₁ f₁ E) (ho : ∀ e ∈ Rem χ st 1 D b, y₁ e = y' e)
    (t0 : b.1 ≠ q.1) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) : E ≠ A' ∧ A' \ {cl χ st 1 b (y' b)} ⊆ E := by
  have hL := L1 χ
  constructor
  · rintro rfl
    have e := (fct_uniq hM χ le_rfl hst hB hA').1
    have h1 : q ∈ D := e ▸ mem_add χ q
    have h2 := nin hM χ hst hA'.clu.1 hb hB.clu
    have h3 : SL χ st 1 b q := by by_contra h; exact h2 ⟨h1, h⟩
    exact t0 (congrArg Prod.fst (SL_win hM χ h3 (by omega) (by omega)))
  · rintro v ⟨hv, hne⟩
    obtain ⟨x, hx, rfl⟩ := (hA'.vec v).1 hv
    by_cases h : SL χ st 1 b x
    · obtain ⟨k, rfl⟩ := h
      exact absurd (vtx_lift hM χ hst hA' hb k) hne
    · exact (hB.vec _).2 ⟨x, Or.inl ⟨hx, h⟩, by rw [ho x ⟨hx, h⟩]⟩

include hM hst in
/-- **PART TWO OF THE FLIP SENTENCES AT THE LEVEL ONE** -/
theorem flip2_1 : FLIP2 cs χ st 1 := by
  intro C y f A D y' f' A' G K hA hA' h hG hK
  refine ⟨fun x z hx hz => Matrix.inv_eq_right_inv (GK_one1 hM χ hst hA hA' h hG hK hx hz), fun b hb => ?_⟩
  obtain ⟨⟨q₁, c₁, g₁, n1⟩, ⟨q₀, c₀, g₀, n0⟩⟩ := next_ex1 hM χ hst hA'.clu hb
  have hsg : RowNN χ 1 C K b ∨ RowNP χ 1 C K b := by
    rcases K_row1 hM χ hst hA.clu hA'.clu hK hb with h1 | h1
    · left; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
    · right; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
  have uni : ∀ {E E' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {D₁ D₂ y₁ y₂ f₁ f₂}, Fct χ st 1 D₁ y₁ f₁ E → Linked χ st 1 A E → E ≠ A' → A' \ {cl χ st 1 b (y' b)} ⊆ E →
      Fct χ st 1 D₂ y₂ f₂ E' → Linked χ st 1 A E' → E' ≠ A' → A' \ {cl χ st 1 b (y' b)} ⊆ E' → E = E' := fun a1 a2 a3 a4 b1 b2 b3 b4 => by
    obtain rfl := wall_clu hM χ hst hA hA' h hb n1 a1 a2 a3 a4
    obtain rfl := wall_clu hM χ hst hA hA' h hb n1 b1 b2 b3 b4
    exact same_fct hM χ le_rfl hst hA a1 a2 b1 b2
  have nx : ∀ q c g, RowNN χ 1 C K b → IsNext χ st 1 (Rem χ st 1 D b) b q c g → ∃ y₂ f₂ E₂, Fct χ st 1 (Add χ st 1 (Rem χ st 1 D b) q) y₂ f₂ E₂ ∧
      (∀ e ∈ Rem χ st 1 D b, y₂ e = y' e) ∧ y₂ q = (∑ e ∈ g.support, g e • y' e) - y' b ∧ Linked χ st 1 A E₂ ∧ E₂ ≠ A' ∧ A' \ {cl χ st 1 b (y' b)} ⊆ E₂ := fun q c g hr hn => by
    obtain ⟨y₂, f₂, E₂, h1, h2, h3, h4⟩ := next_link1 hM χ hst hA hA' h hK hb hn hr
    have := new_wall1 hM χ hst hA' hb h1 h2 (by have := hn.lo; omega) hn.hi (by have := hn.lo; omega)
    exact ⟨y₂, f₂, E₂, h1, h2, h3, h4, this⟩
  have pv : ∀ q c g, RowNP χ 1 C K b → IsNext χ st 1 (Rem χ st 1 D b) q b c g → ∃ y₂ f₂ E₂, Fct χ st 1 (Add χ st 1 (Rem χ st 1 D b) q) y₂ f₂ E₂ ∧
      (∀ e ∈ Rem χ st 1 D b, y₂ e = y' e) ∧ y₂ q = (∑ e ∈ g.support, g e • y' e) - y' b ∧ Linked χ st 1 A E₂ ∧ E₂ ≠ A' ∧ A' \ {cl χ st 1 b (y' b)} ⊆ E₂ := fun q c g hr hn => by
    obtain rfl := prev_one1 hM χ hst hA'.clu hb hn
    obtain ⟨y₂, f₂, E₂, h1, h2, h3, h4⟩ := prev_link1 hM χ hst hA hA' h hK hb hn hr
    have := new_wall1 hM χ hst hA' hb h1 h2 (by have := hn.lo; omega) (by have := hn.lo; omega) hn.hi
    exact ⟨y₂, f₂, E₂, h1, h2, h3, h4, this⟩
  refine ⟨?_, hsg, fun ⟨h1, h2⟩ => ?_, fun D₁ y₁ f₁ E G₁ hE hl hne hsub hG₁ => ?_⟩
  ·
    have hex : ∃ E, E ∈ Fcs χ st 1 ∧ Linked χ st 1 A E ∧ E ≠ A' ∧ A' \ {cl χ st 1 b (y' b)} ⊆ E := by
      rcases hsg with hr | hr
      · obtain ⟨y₂, f₂, E₂, h1, -, -, h4⟩ := nx _ _ _ hr n1; exact ⟨E₂, fct_mem χ hM le_rfl hst h1, h4⟩
      · obtain ⟨y₂, f₂, E₂, h1, -, -, h4⟩ := pv _ _ _ hr n0; exact ⟨E₂, fct_mem χ hM le_rfl hst h1, h4⟩
    obtain ⟨E, e1, e2, e3, e4⟩ := hex
    refine ⟨E, ⟨e1, e2, e3, e4⟩, fun E' ⟨e1', e2', e3', e4'⟩ => ?_⟩
    obtain ⟨_, _, _, hE⟩ := fcs_ex hM χ le_rfl hst e1
    obtain ⟨_, _, _, hE'⟩ := fcs_ex hM χ le_rfl hst e1'
    exact uni hE' e2' e3' e4' hE e2 e3 e4
  ·
    have e := congrArg (fun φ : ℤ × B →₀ ℝ => φ b) (G_inv1 hM χ hst hA hA' h hG hK hb)
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul] at e
    rw [Finset.sum_eq_zero] at e
    · norm_num at e
    · intro a ha
      obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
      rw [Finset.sum_eq_zero, mul_zero]
      intro x hx
      by_cases hxb : x = b
      · subst hxb
        rw [le_antisymm (h2 a a1 (by omega) (by omega)) (h1 a a1 (by omega) (by omega)), zero_mul]
      · rw [Finsupp.single_apply, if_neg hxb, mul_zero]
  ·
    have fin : ∀ (q : ℤ × B) (g : (ℤ × B) →₀ ℝ), (∃ y₂ f₂ E₂, Fct χ st 1 (Add χ st 1 (Rem χ st 1 D b) q) y₂ f₂ E₂ ∧
        (∀ e ∈ Rem χ st 1 D b, y₂ e = y' e) ∧ y₂ q = (∑ e ∈ g.support, g e • y' e) - y' b ∧ Linked χ st 1 A E₂ ∧ E₂ ≠ A' ∧ A' \ {cl χ st 1 b (y' b)} ⊆ E₂) →
        q.1 ≤ b.1 + χ.order → b.1 ≤ q.1 + χ.order → (∀ e ∈ g.support, e ∈ D ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) →
        dv χ b + dv χ q = ∑ e ∈ g.support, g e • dv χ e → Flip χ st 1 C D D₁ y' y₁ G G₁ b q g := by
      rintro q g ⟨y₂, f₂, E₂, h1, h2, h3, h4, h5, h6⟩ t1 t2 hS rel
      obtain rfl := uni hE hl hne hsub h1 h4 h5 h6
      obtain ⟨rfl, u2, -⟩ := fct_uniq hM χ le_rfl hst hE h1
      have uq : y₁ q = (∑ e ∈ g.support, g e • y' e) - y' b := by rw [u2 q (mem_add χ q), h3]
      refine ⟨rfl, fun e he => by rw [u2 e (Or.inl he), h2 e he], by rw [uq]; rfl, fun e he a ha => ?_, fun a ha => ?_⟩
      · refine uniq_exp hM χ hA.clu.1 (u := fun a => G₁ a e) (v := fun a => G a e) ?_ _ (lif_mem hM χ hA.clu.1 (e.1 - Lp χ 1 + 1) ha)
        rw [← hG₁ e (Or.inl he), ← hG e he.1]
      · exact col_rule1 hM χ hst hA hA' h hE hl hG hG₁ hb (mem_add χ q) t1 t2 hS rel uq ha
    refine ⟨fun hr q c g hn => ?_, fun hr q c g hn => ?_⟩
    · have h1 := hn.lo
      refine fin q g (nx q c g hr hn) hn.hi (by omega) (fun e he => ?_) ?_
      · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1.1, by omega, by omega⟩
      · obtain rfl := c_one hM χ le_rfl hst hA'.clu hb hn
        have := hn.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel
    · have h1 := hn.lo
      refine fin q g (pv q c g hr hn) (by omega) hn.hi (fun e he => ?_) ?_
      · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1.1, by omega, by omega⟩
      · obtain rfl := prev_one1 hM χ hst hA'.clu hb hn
        have := hn.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel

end

end LVONEM
