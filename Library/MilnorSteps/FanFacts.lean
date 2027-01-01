/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrevLink

@[expose] public section

/-! # The facts F2, F3 and F4 on the doubled cluster fan

The appendix of the paper on parking complexes and Milnor fibres takes these facts from its source on the doubled `m`-cluster fan. Here they are proved for each finite irreducible Coxeter group, without a hypothesis and without a cited theorem: `linked_matrices` (F2), `next_complement` (F3), `linked_flip` (F4). The relation "linked" is the one of fact F1 (`linked_fan` in the module on the linked pairs). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace PLZ5

open F1 F16 FUSSPL VIII11M FIVEFLIPS

section FactDefs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `q` is a complement of `N` (a set of lifts of `m`-labels): `N` and the `m`-label of `q` form an `m`-cluster. -/
def Compl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (q : ℤ × B) : Prop := IsPl χ q ∧ IsCl χ st m (Add χ st m N q)

/-- `b₁` is the next complement of `b`, and `b` is the previous complement of `b₁`: both are complements of `N`, `t_b < t_(b₁) ≤ t_b + h`, and no complement of `N` other than `b` has a time in `[t_b, t_(b₁))`. -/
structure NextCompl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b₁ : ℤ × B) : Prop where
  left : Compl χ st m N b
  right : Compl χ st m N b₁
  lo : b.1 < b₁.1
  hi : b₁.1 ≤ b.1 + χ.order
  none : ∀ q, Compl χ st m N q → b.1 ≤ q.1 → q.1 < b₁.1 → q = b

/-- The numbers `c_e` of the relation `d_b + d_(b₁) = ∑ c_e d_e`, `c_e ≥ 0`, where `e` runs through the lifts of `N` with `t_b < t_e < t_(b₁)`; `c` is `0` at all other `e`. -/
structure ExRel (χ : Bicolouring cs) (N : Set (ℤ × B)) (b b₁ : ℤ × B) (c : (ℤ × B) →₀ ℝ) : Prop where
  sup : ∀ e ∈ c.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1
  nonneg : ∀ e, 0 ≤ c e
  rel : dv χ b + dv χ b₁ = c.sum fun e r => r • dv χ e

open Classical in
/-- The lifts `x ∈ C` with `s ≤ t_x ≤ s + h`. -/
noncomputable def Hw (χ : Bicolouring cs) (C : Set (ℤ × B)) (s : ℤ) : Finset (ℤ × B) :=
  (Finset.Icc s (s + χ.order) ×ˢ (Finset.univ : Finset B)).filter fun x => x ∈ C

/-- `G` is the matrix `G^(A,B)`: `d_b = ∑_a G_ab d_a` over the lifts `a` with `t_b - h ≤ t_a ≤ t_b`. The entry of two labels with no such lift is `0`. -/
structure MatG (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) : Prop where
  root : ∀ b ∈ D, dv χ b = ∑ a ∈ Hw χ C (b.1 - χ.order), G a b • dv χ a
  zero : ∀ b ∈ D, ∀ a ∈ C, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → G a b = 0

/-- `H` is the matrix `H^(A,B)`: `d_a = ∑_b H_ba d_b` over the lifts `b` with `t_a ≤ t_b ≤ t_a + h`. The entry of two labels with no such lift is `0`. -/
structure MatH (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (H : ℤ × B → ℤ × B → ℝ) : Prop where
  root : ∀ a ∈ C, dv χ a = ∑ b ∈ Hw χ D a.1, H b a • dv χ b
  zero : ∀ a ∈ C, ∀ b ∈ D, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → H b a = 0

end FactDefs

section Aux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D N : Set (ℤ × B)} {y y' y₁ : ℤ × B → (B →₀ ℝ)} {f f' f₁ : ℤ → W} {A A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G H : ℤ × B → ℤ × B → ℝ} {b b₀ b₁ b₂ q : ℤ × B} {c : ℝ} {g g' : (ℤ × B) →₀ ℝ}

theorem mem_Hw {s : ℤ} {a : ℤ × B} : a ∈ Hw χ C s ↔ a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + χ.order := by
  unfold Hw; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; tauto

include hM hm2 in
theorem sum_G (hz : ∀ b ∈ D, ∀ a ∈ C, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → G a b = 0) (hb : b ∈ D) (F : ℤ × B → (B →₀ ℝ)) :
    ∑ a ∈ Hw χ C (b.1 - χ.order), G a b • F a = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • F a := by
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  refine Finset.sum_subset (fun a ha => ?_) fun a ha hn => ?_
  · obtain ⟨a1, a2, a3⟩ := (mem_Hw χ).1 ha
    exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    have : a.1 < b.1 - χ.order := by by_contra h; exact hn ((mem_Hw χ).2 ⟨a1, by omega, by omega⟩)
    rw [hz b hb a a1 (by omega) (by omega), zero_smul]

include hM hm2 in
theorem sum_H {a : ℤ × B} (hz : ∀ a ∈ C, ∀ b ∈ D, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → H b a = 0) (ha : a ∈ C) (F : ℤ × B → (B →₀ ℝ)) :
    ∑ b ∈ Hw χ D a.1, H b a • F b = ∑ b ∈ Wn χ m D a.1, H b a • F b := by
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  refine Finset.sum_subset (fun b hb => ?_) fun b hb hn => ?_
  · obtain ⟨a1, a2, a3⟩ := (mem_Hw χ).1 hb
    exact (mem_Wn χ).2 ⟨a1, by omega, by omega⟩
  · obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 hb
    have : a.1 + χ.order < b.1 := by by_contra h; exact hn ((mem_Hw χ).2 ⟨a1, by omega, by omega⟩)
    rw [hz a ha b a1 (by omega) (by omega), zero_smul]

include hM hm2 in
theorem MatG.isG (h : MatG χ m C D G) : IsG χ m C D G := fun b hb => (h.root b hb).trans (sum_G hM χ hm2 h.zero hb _)

include hM hm2 in
theorem MatH.isK (h : MatH χ m C D H) : IsK χ m C D H := fun a ha => (h.root a ha).trans (sum_H hM χ hm2 h.zero ha _)

include hM hm2 in
theorem matG_of (hC : IsPC χ st m C) (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hG : IsG χ m C D G) : MatG χ m C D G := by
  have hz : ∀ b ∈ D, ∀ a ∈ C, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → G a b = 0 := fun b hb a ha h2 h3 => by
    have ho := ord_pos hM χ
    by_contra h0
    have := G_rng hM χ hC h1 hD.pl hG hb ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩) h0
    omega
  exact ⟨fun b hb => (hG b hb).trans (sum_G hM χ hm2 hz hb _).symm, hz⟩

include hM hm2 in
theorem matH_of (hD : IsPC χ st m D) (h1 : Ml1 χ m C D) (hK : IsK χ m C D H) : MatH χ m C D H := by
  have hz : ∀ a ∈ C, ∀ b ∈ D, χ.order < b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → H b a = 0 := fun a ha b hb h2 h3 => by
    have ho := ord_pos hM χ
    by_contra h0
    have := K_rng hM χ hD h1 hK ha ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩) h0
    omega
  exact ⟨fun a ha => (hK a ha).trans (sum_H hM χ hm2 hz ha _).symm, hz⟩

include hM hm2 hst in
/-- the next complement of the library is the next complement as printed -/
theorem nc_next (hC : IsCl χ st m C) (hb : b ∈ C) (hn : IsNext χ st m (Rem χ st m C b) b b₁ c g) :
    NextCompl χ st m (Rem χ st m C b) b b₁ ∧ ExRel χ (Rem χ st m C b) b b₁ g := by
  have hm : 1 ≤ m := by omega
  have hlo := hn.lo
  refine ⟨⟨(cpl_iff hM χ hm hst _ _).1 hn.cpl, (cpl_iff hM χ hm hst _ _).1 hn.cpl₁, by omega, hn.hi, fun q hq h0 h1 => ?_⟩, hn.sup, g_nonneg χ hM hm2 hst hC hb hn, ?_⟩
  · rcases no_other hM χ hm hst hC hb hn ((cpl_iff hM χ hm hst _ _).2 hq) h0 h1.le with e | e
    · exact e
    · rw [e] at h1; omega
  · obtain rfl := c_one hM χ hm hst hC hb hn
    have := hn.rel; rw [one_smul] at this; rw [this]; abel

include hM hm2 hst in
/-- the same for the previous complement -/
theorem nc_prev (hC : IsCl χ st m C) (hb : b ∈ C) (hn : IsNext χ st m (Rem χ st m C b) q b c g) :
    NextCompl χ st m (Rem χ st m C b) q b ∧ ExRel χ (Rem χ st m C b) q b g := by
  have hm : 1 ≤ m := by omega
  obtain ⟨pq, hQ⟩ := (cpl_iff hM χ hm hst _ _).1 hn.cpl
  have e := rem_add χ hM hst hC hb hQ
  have h := nc_next hM χ hm2 hst hQ (mem_add χ q) (b₁ := b) (c := c) (g := g) (by rw [e]; exact hn)
  rwa [e] at h

include hM hm2 hst in
theorem nc_uniq (hC : IsCl χ st m C) (hb : b ∈ C) (hn : IsNext χ st m (Rem χ st m C b) b b₁ c g) (h : NextCompl χ st m (Rem χ st m C b) b b₂) : b₂ = b₁ := by
  have hm : 1 ≤ m := by omega
  have h1 := (nc_next hM χ hm2 hst hC hb hn).1
  have l1 := h1.lo
  have l2 := h.lo
  by_cases h2 : b₂.1 ≤ b₁.1
  · rcases no_other hM χ hm hst hC hb hn ((cpl_iff hM χ hm hst _ _).2 h.right) l2.le h2 with e | e
    · rw [e] at l2; omega
    · exact e
  · have e := h.none b₁ h1.right l1.le (by omega)
    rw [e] at l1; omega

omit [DecidableEq B] [Finite W] in
theorem np_uniq (h : NextCompl χ st m N b₁ b) (h' : NextCompl χ st m N b₂ b) : b₂ = b₁ := by
  rcases le_total b₁.1 b₂.1 with h1 | h1
  · exact h.none b₂ h'.left h1 h'.lo
  · exact (h'.none b₁ h.left h1 h.lo).symm

include hM hm2 in
theorem ex_uniq (hC : IsPC χ st m C) (hN : N ⊆ C) (hh : b₁.1 ≤ b.1 + χ.order) (h : ExRel χ N b b₁ g) (h' : ExRel χ N b b₁ g') : g' = g := by
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have key : ∀ u : (ℤ × B) →₀ ℝ, ExRel χ N b b₁ u → ∀ x ∈ u.support, x ∈ Wn χ m C b.1 := fun u hu x hx => by
    obtain ⟨x1, x2, x3⟩ := hu.sup x hx; exact (mem_Wn χ).2 ⟨hN x1, by omega, by omega⟩
  have e : ∀ u : (ℤ × B) →₀ ℝ, ExRel χ N b b₁ u → ∑ x ∈ Wn χ m C b.1, u x • dv χ x = dv χ b + dv χ b₁ := fun u hu => by
    rw [hu.rel, Finsupp.sum]
    exact (Finset.sum_subset (key u hu) fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]).symm
  have hu := uniq_exp hM χ hC ((e g' h').trans (e g h).symm)
  ext x
  by_cases hx : x ∈ Wn χ m C b.1
  · exact hu x hx
  · rw [Finsupp.notMem_support_iff.1 fun h1 => hx (key g' h' x h1), Finsupp.notMem_support_iff.1 fun h1 => hx (key g h x h1)]

include hM hst in
/-- two lifts of a facet give one vertex if and only if they are lifts of one label -/
theorem vtx_iff (hA : Fct χ st m C y f A) {a a' : ℤ × B} (ha : a ∈ C) : cl χ st m a (y a) = cl χ st m a' (y a') ↔ SL χ st m a a' := by
  constructor
  · intro h
    have h1 : ((a', y a') : (ℤ × B) × (B →₀ ℝ)) ∈ cl χ st m a (y a) := h ▸ ⟨0, by rw [sh_zero', mul_zero]; simp [sgv]⟩
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, congrArg Prod.fst hk⟩
  · rintro ⟨k, rfl⟩; exact (vtx_lift hM χ hst hA ha k).symm

include hM hst in
/-- the vertices of the facet after the exchange -/
theorem exch (hA : Fct χ st m C y f A) (hb : b ∈ C) (hE : Fct χ st m (Add χ st m (Rem χ st m C b) q) y₁ f₁ E) (ho : ∀ e ∈ Rem χ st m C b, y₁ e = y e) :
    E = (A \ {cl χ st m b (y b)}) ∪ {cl χ st m q (y₁ q)} := by
  ext v
  rw [hE.vec, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, h4 | h4, rfl⟩
    · refine Or.inl ⟨by rw [ho a h4]; exact (hA.vec _).2 ⟨a, h4.1, rfl⟩, fun h5 => h4.2 ?_⟩
      rw [ho a h4] at h5; exact (vtx_iff hM χ hst hA hb).1 h5.symm
    · exact Or.inr ((vtx_iff hM χ hst hE (mem_add χ q)).2 h4).symm
  · rintro (⟨h5, h4⟩ | rfl)
    · obtain ⟨a, ha, rfl⟩ := (hA.vec _).1 h5
      have h6 : a ∈ Rem χ st m C b := ⟨ha, fun h => h4 ((vtx_iff hM χ hst hA hb).2 h).symm⟩
      exact ⟨a, Or.inl h6, by rw [ho a h6]⟩
    · exact ⟨q, mem_add χ q, rfl⟩

end Aux

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **Fact F2.** PRINTED TEXT. "Let $(A,B)$ be linked, and let $y_v$ be the vector of a vertex $v$ for a chosen lift. For a lift $b$ of a vertex of $B$ we have $d_b=\sum_aG_{ab}d_a$ and $y_b=\sum_aG_{ab}y_a$ over the lifts $a$ of vertices of $A$ with $t_b-h\le t_a\le t_b$. The matrix $G=G^{(A,B)}$ is invertible. For $H=H^{(A,B)}=G^{-1}$ we have $d_a=\sum_bH_{ba}d_b$ and $y_a=\sum_bH_{ba}y_b$ over the lifts $b$ with $t_a\le t_b\le t_a+h$. Each row of $H$ has one sign."

HAND PROOF. (1) Let `A` be over the `m`-cluster `C` and `B` over `D`. The vectors `d_a` of the lifts of `C` in a window of `mh + 2` consecutive times are a basis of `V`. So `d_b = ∑_a G_ab d_a` over the lifts `a` with `0 ≤ t_b - t_a ≤ mh + 1`, with unique coefficients, and `d_a = ∑_b H_ba d_b` over the lifts `b` with `0 ≤ t_b - t_a ≤ mh + 1`.
(2) As `(A,B)` is linked, `⟨a|b⟩ = 0` for `a ∈ C`, `b ∈ D` with `h + 1 ≤ t_b - t_a ≤ mh + 1`. Let `c` be the first lift with `G_cb ≠ 0`. If `t_b - t_c > h`, the pairing of the expansion with `l_c` or `γ l_c` leaves only the term of `c`, by the compatibility of the labels of `C`, and it gives `G_cb = 0`, a contradiction (`G_rng`). So only lifts with `t_b - h ≤ t_a ≤ t_b` occur. In the same way only lifts with `t_a ≤ t_b ≤ t_a + h` occur in the second relation (`K_rng`).
(3) Linked facets have, for each lift `b` of `D`, one element `g` of `W` with `y_b = g l_b` and `y_a = g l_a` for all lifts `a` of `C` with `0 ≤ t_b - t_a ≤ mh + 1`. As `d_x = (1 - γ) l_x` and `1 - γ` is invertible, the relation for the `d` gives the same relation for the `l`. Now apply `g`: `y_b = ∑_a G_ab y_a` (`G_vec`). Put the first relations into the second one: `y_a = ∑_b H_ba y_b` (`K_vec`).
(4) Put one relation into the other. The coefficients are unique, so `H G = 1` and `G H = 1` for the matrices of the labels (`GK_one`). The shift multiplies all `d` by one sign, so the entry of two labels does not depend on the lifts (`G_sh`, `K_sh`).
(5) One sign in a row of `H` (`K_row`). Fix the lift `b` of `D`. The library gives the inverse of `G` in explicit form (`Hm_mul`): the entry for a lift `a` of `C` that is also a lift of `D` is `1` for `a = b` and `0` otherwise. For a lift `a` of `C` that is not one of `D`, with `t_a < t_b`, move `-d_a` through the times between `t_a` and `t_b`, and at each time project along the roots `d_e`, `e` a lift of `D`, so that the coordinate of `d_e` becomes `0`; the entry is the coordinate of the result at `b`. At the time `t_b` all these vectors, for all `a`, are in one cone that is spanned by the roots `d_r` of some places `r` with `t_b ≤ t_r < t_b + h` and `⟨r|r'⟩ = 0` for any two of them with `t_r < t_(r')` (`fam_run`). If `b` is one of these places, the coordinate at `b` is `≤ 0` on the cone, and `b` is no lift of `C`. If not, it is `≥ 0` on the cone by the sign rule for the brackets (`coh`). So the row has one sign. No list of types and no cited theorem is used.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`, and `m ≥ 2`, as in the whole appendix. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A label is given by its lifts, the places `(t, i)`; `shk k` is the `k`-th power of the shift by `D = mh + 2` (`Lp` is `D`), and `SL b x` says that `x` and `b` are lifts of one label. `C` and `D` in the Lean text are the sets of all lifts of the labels of `A` and of `B`. `Fct C y f A`: `A` is a facet over the `m`-cluster `C`; `y a` is the vector of the vertex `[a; y_a]` for the lift `a`, for all lifts at once. `Fcs` is the set of the facets. `Linked` is the relation of (F1); `linked_fan` proves that it is the relation "the cone is a maximal cone of the doubled fan". `dv` is `d`, `lv` is `l`. `Hw C s` is the set of the lifts `x ∈ C` with `s ≤ t_x ≤ s + h`. `MatG C D G` says that `G` is the matrix `G^(A,B)`: the printed relation for the `d` over the lifts `a` with `t_b - h ≤ t_a ≤ t_b`, and the entry `0` for two labels with no such lifts. `MatH` is the same for `H`, with `t_a ≤ t_b ≤ t_a + h`. The theorem: the vectors `y` exist for each linked pair, and for each choice of them: `G` and `H` exist; the four printed relations; for each list `x` of the labels of `A` and `z` of the labels of `B` the square matrices (`Gm`, `Km`) of the entries have the products `G H = 1` and `H G = 1`; each row of `H` is `≥ 0` (`RowNN`) or `≤ 0` (`RowNP`); the entries do not depend on the lifts of the two labels, and they are unique.
DIFFERENCE. The print does not say what the entry of two labels is if no lift is in the range; here it is `0`, the only reading for which the relations are matrix relations. The clauses on the lifts and on the uniqueness are more than the print. No theorem is cited.

AI reader verdict: SAME as the cited fact (F2) of Appendix A: For every linked pair of facets: G and H exist, both formulas for d and for y hold over the printed time windows, G and H are inverse on both sides, and each row of H has one sign; the uniqueness and shift invariance of the entries are also stated and are implicit in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. -/
theorem linked_matrices (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : A ∈ Fcs χ st m) (hA' : A' ∈ Fcs χ st m) (hl : Linked χ st m A A') :
    (∃ C y f, Fct χ st m C y f A) ∧ (∃ D y' f', Fct χ st m D y' f' A') ∧
    ∀ C y f D y' f', Fct χ st m C y f A → Fct χ st m D y' f' A' →
      (∃ G, MatG χ m C D G) ∧ (∃ H, MatH χ m C D H) ∧ (∃ x, Enu χ st m C x) ∧ (∃ z, Enu χ st m D z) ∧
      ∀ G H, MatG χ m C D G → MatH χ m C D H →
        (∀ b ∈ D, dv χ b = ∑ a ∈ Hw χ C (b.1 - χ.order), G a b • dv χ a ∧ y' b = ∑ a ∈ Hw χ C (b.1 - χ.order), G a b • y a) ∧
        (∀ x z, Enu χ st m C x → Enu χ st m D z → Gm χ st m G x z * Km χ st m H x z = 1 ∧ Km χ st m H x z * Gm χ st m G x z = 1) ∧
        (∀ a ∈ C, dv χ a = ∑ b ∈ Hw χ D a.1, H b a • dv χ b ∧ y a = ∑ b ∈ Hw χ D a.1, H b a • y' b) ∧
        (∀ b ∈ D, RowNN χ m C H b ∨ RowNP χ m C H b) ∧
        ∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 →
          (∀ k, G (shk χ st m k a) (shk χ st m k b) = G a b ∧ H (shk χ st m k b) (shk χ st m k a) = H b a) ∧
          (∀ G', MatG χ m C D G' → G' a b = G a b) ∧ ∀ H', MatH χ m C D H' → H' b a = H b a := by
  have hm : 1 ≤ m := by omega
  refine ⟨fcs_ex hM χ hm hst hA, fcs_ex hM χ hm hst hA', fun C y f D y' f' fA fA' => ?_⟩
  have hml := lk_ml1 hM χ hm hst fA fA' hl
  obtain ⟨G₀, hG₀⟩ := G_ex hM χ hm hst fA.clu D
  obtain ⟨K₀, hK₀⟩ := K_ex hM χ hm hst fA'.clu C
  refine ⟨⟨G₀, matG_of hM χ hm2 fA.clu.1 fA'.clu.1 hml hG₀⟩, ⟨K₀, matH_of hM χ hm2 fA'.clu.1 hml hK₀⟩, enu_ex hM χ hm hst fA.clu, enu_ex hM χ hm hst fA'.clu, fun G H hG hH => ?_⟩
  have iG := hG.isG hM χ hm2
  have iK := hH.isK hM χ hm2
  refine ⟨fun b hb => ⟨hG.root b hb, ?_⟩, fun x z hx hz => ?_, fun a ha => ⟨hH.root a ha, ?_⟩, fun b hb => ?_, fun a ha b hb h0 h1 => ?_⟩
  · rw [sum_G hM χ hm2 hG.zero hb]; exact G_vec hM χ hm hst fA fA' hl iG hb
  · have e := GK_one χ hM hst hm2 fA.clu.1 fA'.clu.1 hml iG iK hx hz
    exact ⟨e, mul_eq_one_comm.1 e⟩
  · rw [sum_H hM χ hm2 hH.zero ha]; exact K_vec χ hM hm2 hst fA fA' hl iK ha
  · rcases K_row χ hM hm2 hst fA fA' hl iK hb with h1 | h1
    · left; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
    · right; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
  · have wa : a ∈ Wn χ m C (b.1 - Lp χ m + 1) := (mem_Wn χ).2 ⟨ha, by omega, by omega⟩
    have wb : b ∈ Wn χ m D a.1 := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
    refine ⟨fun k => ⟨G_sh hM χ hm hst fA.clu.1 fA'.clu.1 iG k hb wa, K_sh hM χ hm hst fA.clu.1 fA'.clu.1 iK k ha wb⟩, fun G' hG' => ?_, fun H' hH' => ?_⟩
    · exact uniq_exp hM χ fA.clu.1 (u := fun a => G' a b) (v := fun a => G a b) ((hG'.isG hM χ hm2 b hb).symm.trans (iG b hb)) a wa
    · exact uniq_exp hM χ fA'.clu.1 (u := fun b => H' b a) (v := fun b => H b a) ((hH'.isK hM χ hm2 a ha).symm.trans (iK a ha)) b wb

/-- **Fact F3.** PRINTED TEXT. "Let $b$ be a lift of an $m$-label of an $m$-cluster $C$, and let $N$ be the set of the other $m$-labels of $C$. There is a \emph{next complement} $b_1$ of $N$ with $t_b<t_{b_1}\le t_b+h$ such that $N$ and $b_1$ form an $m$-cluster, no other complement of $N$ has a time in $[t_b,t_{b_1})$, and
\begin{equation}
d_b+d_{b_1}=\sum_ec_ed_e,\qquad c_e\ge0,
\end{equation}
where $e$ runs through the lifts of $N$ with $t_b<t_e<t_{b_1}$. We call $b$ the \emph{previous complement} of $b_1$. For a facet over $C$ the new vertex has the vector $\sum c_ey_e-y_b$."

HAND PROOF. (1) `N` has `n - 1` labels. Its complements, as places, have an order by the time, and the step from one complement `b` to the next one `b₁` has `t_b + 2 ≤ t_(b₁) ≤ t_b + h`, with a relation `c d_(b₁) = -d_b + ∑ g_e d_e`, `c > 0`, over lifts `e` of `N` strictly between them, and `⟨b|b₁⟩ = -1/c` (the library clause on the complements, `next_ex`). The step is a bijection of the complements, so there is also a previous one.
(2) Pair the relation with `l_(b₁)`. The label of `b₁` is compatible with `N`, so all terms of the sum vanish, `⟨b₁|b₁⟩ = 1`, and `c = 1/c`. So `c = 1` (`c_one`). This is the normalisation; the print compares products of reflections for it.
(3) No other complement `q` has a time in `[t_b, t_(b₁)]` (`no_other`). Let `S = -d_b + ∑_(t_e < t_q) g_e d_e`, which is `d_(b₁) - ∑_(t_e ≥ t_q) g_e d_e`. By compatibility `S` is orthogonal to `l_a` for each lift `a` of `N` in the window from `t_q`, so `S = s d_q` with `s = ⟨S, l_q⟩`. The first form and the sign rule give `s ≥ 0`, the second one, paired with `γ l_q`, gives `s ≤ 0`. So `S = 0`. But the pairing of the first form with `γ l_b` is `1`, a contradiction.
(4) `g_e ≥ 0` (`g_nonneg`): let `A` be a facet over `C` and `E` the facet over `N` and `b₁` with the same vectors at `N`. The pair `(A,E)` is linked. In its matrix `H` the row of `e` has the entry `1` at `e` and the entry `g_e` at `b`. The row has one sign (F2), so `g_e ≥ 0`.
(5) Uniqueness. A second next complement would be in the interval of the first one, or the first one in that of the second. The `d_e` of a cluster in a window are independent, so the `c_e` are unique.
(6) Let `A` be a facet over `C` and `u ∈ W` the element with `y_a = u l_a` for the lifts `a` of `C` in the window from `t_b`. The relation holds for the `l` in place of the `d`, because `d_x = (1 - γ) l_x`. The facet `E` of `u` over `N` and `b₁` in the same window has the vectors `y_e` at `N` and `u l_(b₁) = ∑ c_e u l_e - u l_b = ∑ c_e y_e - y_b` at `b₁` (`next_link`). It is linked with `A`. By the wall property of the doubled fan there is only one facet other than `A` that is linked with `A` and contains the other vertices of `A` (`wall_uniq`). So it is `E`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`, and `m ≥ 2`, as in the whole appendix. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A label is given by its lifts, the places `(t, i)`; `shk k` is the `k`-th power of the shift by `D = mh + 2` (`Lp` is `D`), and `SL b x` says that `x` and `b` are lifts of one label. `C` and `D` in the Lean text are the sets of all lifts of the labels of `A` and of `B`. `Fct C y f A`: `A` is a facet over the `m`-cluster `C`; `y a` is the vector of the vertex `[a; y_a]` for the lift `a`, for all lifts at once. `Fcs` is the set of the facets. `Linked` is the relation of (F1); `linked_fan` proves that it is the relation "the cone is a maximal cone of the doubled fan". `dv` is `d`, `lv` is `l`. `Rem C b` is `N`, the set of the lifts of the labels of `C` other than that of `b`. `Compl N q`: `q` is a place, and `N` with the label of `q` is an `m`-cluster. `NextCompl N b b₁` has the printed properties of the next complement: `t_b < t_(b₁) ≤ t_b + h`, both are complements, and each complement of `N` with a time in `[t_b, t_(b₁))` is `b`. `ExRel N b b₁ c` is the relation (eq:next): `c_e ≥ 0`, `d_b + d_(b₁) = ∑ c_e d_e`, and `c_e ≠ 0` only for `e ∈ N` with `t_b < t_e < t_(b₁)`. The theorem: there is exactly one next complement and exactly one previous complement of `b`; the numbers `c_e` exist and are unique; for each facet `A` over `C` there is a facet `E` over `N` and `b₁` with `E = (A ∖ {[b; y_b]}) ∪ {[b₁; ∑ c_e y_e - y_b]}`.
DIFFERENCE. The print says "the new vertex" and does not say which facet over the new cluster is meant. Two such facets contain the `n - 1` old vertices, in general, and a reflection exchanges them. Here the facet is fixed in two ways: it has the same element of `W` as `A` in the window from `t_b`, and it is the only facet other than `A` that contains the old vertices and is linked with `A`. The uniqueness of `b₁`, `b₀` and `c_e` is more than the print. No theorem is cited.

AI reader verdict: STRONGER than the cited fact (F3) of Appendix A: Next complement with the printed bound, no complement between, relation (next) with c >= 0 over the printed e, and the vector of the new vertex; it adds uniqueness of b_1 and of c, existence and uniqueness of the previous complement, and that the new facet is linked and unique. Condition: "a facet over C" is read as a set with a description Fct; that each facet has one is said in Section 2 of the paper and not in this theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. -/
theorem next_complement (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (C : Set (ℤ × B)) (hC : IsCl χ st m C) (b : ℤ × B) (hb : b ∈ C) :
    (∃! b₁, NextCompl χ st m (Rem χ st m C b) b b₁) ∧ (∃! b₀, NextCompl χ st m (Rem χ st m C b) b₀ b) ∧
    ∀ b₁, NextCompl χ st m (Rem χ st m C b) b b₁ → ∃ c, ExRel χ (Rem χ st m C b) b b₁ c ∧ (∀ c', ExRel χ (Rem χ st m C b) b b₁ c' → c' = c) ∧
      ∀ y f A, Fct χ st m C y f A → ∃ y₁ f₁ E, Fct χ st m (Add χ st m (Rem χ st m C b) b₁) y₁ f₁ E ∧
        (∀ e ∈ Rem χ st m C b, y₁ e = y e) ∧ y₁ b₁ = (c.sum fun e r => r • y e) - y b ∧
        (∀ a ∈ Wn χ m (Add χ st m (Rem χ st m C b) b₁) b.1, y₁ a = F16.CoxeterSystem.geometricRepresentation cs (f b.1) (lv χ a)) ∧
        E = (A \ {cl χ st m b (y b)}) ∪ {cl χ st m b₁ (y₁ b₁)} ∧ E ≠ A ∧ Linked χ st m A E ∧
        ∀ E' ∈ Fcs χ st m, Linked χ st m A E' → E' ≠ A → A \ {cl χ st m b (y b)} ⊆ E' → E' = E := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  obtain ⟨⟨q₁, c₁, g₁, n1⟩, ⟨q₀, c₀, g₀, n0⟩⟩ := next_ex χ hM hm2 hst hC hb
  obtain ⟨a1, a2⟩ := nc_next hM χ hm2 hst hC hb n1
  have a0 := (nc_prev hM χ hm2 hst hC hb n0).1
  refine ⟨⟨q₁, a1, fun q hq => nc_uniq hM χ hm2 hst hC hb n1 hq⟩, ⟨q₀, a0, fun q hq => np_uniq χ a0 hq⟩, fun b₁ h1 => ?_⟩
  obtain rfl := nc_uniq hM χ hm2 hst hC hb n1 h1
  obtain rfl := c_one hM χ hm hst hC hb n1
  refine ⟨g₁, a2, fun c' hc' => ex_uniq hM χ hm2 (N := Rem χ st m C b) hC.1 (fun x hx => hx.1) h1.hi a2 hc', fun y f A hA => ?_⟩
  have fA := fct_mem χ hM hm hst hA
  have hl := lk_self hM χ hm hst hA
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hC C
  have hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → 0 ≤ K b a := fun a ha h2 h3 => by
    rw [K_same χ hM hC.1 hK ha b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)]; split_ifs <;> norm_num
  obtain ⟨y₁, f₁, E, k1, k2, k3, k4⟩ := next_link χ hM hm2 hst hA hA hl hK hb n1 hr
  have hlo := h1.lo
  have hhi := h1.hi
  obtain ⟨w1, w2⟩ := new_wall χ hM hm2 hst hA hb k1 k2 (by omega) hhi (by omega)
  refine ⟨y₁, f₁, E, k1, k2, k3, fun a ha => ?_, exch hM χ hst hA hb k1 k2, w1, k4, fun E' e1 e2 e3 e4 =>
    wall_uniq χ hM hm2 hst fA fA hl ((hA.vec _).2 ⟨b, hb, rfl⟩) e1 e2 e3 e4 (fct_mem χ hM hm hst k1) k4 w1 w2⟩
  obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 ha
  rcases x1 with x1 | x1
  · rw [k2 a x1]; exact hA.el _ a ((mem_Wn χ).2 ⟨x1.1, x2, x3⟩)
  · obtain rfl := SL_win hM χ x1 (by omega) (by omega)
    have e := rel_l χ hM hm hst (N := Rem χ st m C b) (fun x hx => hC.1.pl x hx.1) (hC.1.pl b hb) h1.right.1 n1
    have e2 : lv χ b₁ = (∑ e ∈ g₁.support, g₁ e • lv χ e) - lv χ b := by rw [← e]; abel
    rw [k3, e2, map_sub, map_sum, hA.el b.1 b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨p1, p2, p3⟩ := n1.sup x hx
    rw [map_smul, hA.el b.1 x ((mem_Wn χ).2 ⟨p1.1, by omega, by omega⟩)]

/-- **Fact F4.** PRINTED TEXT. "Let $(A,B)$ be linked and $b\in B$. There is exactly one facet $B'=(B\setminus\{b\})\cup\{b^*\}$ with $B'\neq B$ that is linked with $A$. Here $b^*$ is the next complement of $b$ if the row $b$ of $H$ is $\ge0$, and the previous one if it is $\le0$. With the $c_e$ of  (A.4) for $b$ and $b^*$, the column $b^*$ of $G^{(A,B')}$ is the negative of the column $b$ of $G^{(A,B)}$ plus $\sum c_e$ times the column $e$."

HAND PROOF. Let `A` be over `C`, `B` over `D`, and `N` the set of the labels of `D` other than that of `b`. (1) By (F2) the row `b` of `H` has one sign. It is not `0`, because `H G = 1`. So exactly one of the two cases holds.
(2) Let the row be `≥ 0`, let `q` be the next complement of `b` and `c_e` the numbers of (F3). Let `E` be the facet over `N` and `q` with the vectors `y_e` at `N` and `∑ c_e y_e - y_b` at `q`. Claim: `E` is linked with `A` (`next_link`). For the old vertices this is clear. For `q` and `a ∈ C` with `h + 1 ≤ t_q - t_a ≤ mh + 1` the condition is `⟨a|q⟩ = 0`. Expand `d_a = ∑ H_xa d_x`. By compatibility all terms with `x ≠ b` have the pairing `0` with `l_q`, and `⟨b|q⟩ = -1`. So `⟨a|q⟩ = -H_ba ≤ 0`, if `b` occurs, and it is `0` otherwise. By the sign rule `⟨a|q⟩ ≥ 0` if `t_q - t_a ≤ 2h + 1`; if `t_q - t_a > 2h + 1`, then `t_b - t_a > h` and `b` does not occur. So `⟨a|q⟩ = 0`. The vectors at `q` and at `A` come from one element of `W`, by the relation for the `l`.
(3) Let the row be `≤ 0`, and let `q` be the previous complement. The same argument with `⟨q|a⟩ = ∑ H_xa ⟨q|x⟩` and `⟨q|b⟩ = -1` shows that the facet `E` with `∑ c_e y_e - y_b` at `q` is linked with `A` (`prev_link`).
(4) `E ≠ B`, because `q` is not a lift of a label of `D`, and `E` contains the vertices of `B` other than that of `b`. By the wall property of the doubled fan (each cone of `n - 1` vertices of `B` and the `n` of `A` is in exactly two maximal cones) `E` is the only such facet (`wall_uniq`).
(5) The columns. Expand `d_q = -d_b + ∑ c_e d_e` in the vectors `d_a`, `a ∈ C`, in one window that contains the lifts used for `b`, for `q` and for all `e`; such a window exists, because these times are in an interval of length `h`, each expansion goes at most `h` back, and `2h + 1 ≤ D - 1`. The coefficients are unique. So the column `q` is minus the column `b` plus `∑ c_e` times the column `e` (`col_rule`). The columns of the `e ∈ N` do not change, by uniqueness.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring `χ`, and `m ≥ 2`, as in the whole appendix. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A label is given by its lifts, the places `(t, i)`; `shk k` is the `k`-th power of the shift by `D = mh + 2` (`Lp` is `D`), and `SL b x` says that `x` and `b` are lifts of one label. `C` and `D` in the Lean text are the sets of all lifts of the labels of `A` and of `B`. `Fct C y f A`: `A` is a facet over the `m`-cluster `C`; `y a` is the vector of the vertex `[a; y_a]` for the lift `a`, for all lifts at once. `Fcs` is the set of the facets. `Linked` is the relation of (F1); `linked_fan` proves that it is the relation "the cone is a maximal cone of the doubled fan". `dv` is `d`, `lv` is `l`. `MatG C D G` and `MatH C D H` say that `G`, `H` are the matrices of (F2) (`linked_matrices`: they exist and are unique). `RowNN H b` and `RowNP H b`: the row of `b` is `≥ 0`, or `≤ 0`. `Rem D b` is the set `N` of the lifts of the labels of `B` other than that of `b`. `q` is `b*`, `E` is `B'`. `NextCompl` and `ExRel` are the next complement and the relation (eq:next) of (F3); in the second case `b*` is the previous complement of `b`, and the relation is the one for `b*` and `b`. The theorem: the row has exactly one of the two signs; `E = (B ∖ {b}) ∪ {b*}` is a facet, `E ≠ B`, `E` is linked with `A`; each facet other than `B` that is linked with `A` and contains `B ∖ {b}` is `E`; `b*` is the next complement of `b` if the row is `≥ 0` and the previous one if it is `≤ 0`; the vector of `b*` is `∑ c_e y_e - y_b`; for the matrix `G₁` of `(A,E)` the columns of `N` are those of `G`, and the column `b*` is minus the column `b` plus `∑ c_e` times the column `e`. The entry in the column of a lift `x` and the row of the label of `a` is read at the lift `lif (t_x - D + 1) a`, the lift of `a` with `t_x - D + 1 ≤ t_a ≤ t_x`.
DIFFERENCE. The columns that do not change, the vector of `b*` and "not both signs" are more than the print of this fact. No theorem is cited.

AI reader verdict: SAME as the cited fact (F4) of Appendix A: Exactly one other linked facet, next or previous complement by the sign of the row b of H, and the printed column rule for G; the descriptions and the matrices that it assumes, and the matrix of the new pair, come from `PLZ5.linked_matrices`, so the two theorems together give all of F4. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. -/
theorem linked_flip (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hl : Linked χ st m A A')
    (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (hA : Fct χ st m C y f A) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (hA' : Fct χ st m D y' f' A')
    (G H : ℤ × B → ℤ × B → ℝ) (hG : MatG χ m C D G) (hH : MatH χ m C D H) (b : ℤ × B) (hb : b ∈ D) :
    (RowNN χ m C H b ∨ RowNP χ m C H b) ∧ ¬ (RowNN χ m C H b ∧ RowNP χ m C H b) ∧
    ∃ (q : ℤ × B) (c : (ℤ × B) →₀ ℝ) (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
      (RowNN χ m C H b → NextCompl χ st m (Rem χ st m D b) b q ∧ ExRel χ (Rem χ st m D b) b q c) ∧
      (RowNP χ m C H b → NextCompl χ st m (Rem χ st m D b) q b ∧ ExRel χ (Rem χ st m D b) q b c) ∧
      Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ q = (c.sum fun e r => r • y' e) - y' b ∧
      E ∈ Fcs χ st m ∧ E = (A' \ {cl χ st m b (y' b)}) ∪ {cl χ st m q (y₁ q)} ∧ E ≠ A' ∧ Linked χ st m A E ∧
      (∀ E' ∈ Fcs χ st m, Linked χ st m A E' → E' ≠ A' → A' \ {cl χ st m b (y' b)} ⊆ E' → E' = E) ∧
      ∀ G₁, MatG χ m C (Add χ st m (Rem χ st m D b) q) G₁ →
        (∀ e ∈ Rem χ st m D b, ∀ a ∈ C, G₁ (lif χ st m (e.1 - Lp χ m + 1) a) e = G (lif χ st m (e.1 - Lp χ m + 1) a) e) ∧
        ∀ a ∈ C, G₁ (lif χ st m (q.1 - Lp χ m + 1) a) q = -G (lif χ st m (b.1 - Lp χ m + 1) a) b + c.sum fun e r => r * G (lif χ st m (e.1 - Lp χ m + 1) a) e := by
  have hm : 1 ≤ m := by omega
  have iG := hG.isG hM χ hm2
  have iK := hH.isK hM χ hm2
  obtain ⟨-, h2⟩ := flip2 χ hM hm2 hst C y f A D y' f' A' G H hA hA' hl iG iK
  obtain ⟨⟨E, ⟨e1, e2, e3, e4⟩, eu⟩, s1, s2, s3⟩ := h2 b hb
  refine ⟨s1, s2, ?_⟩
  obtain ⟨⟨q₁, c₁, g₁, n1⟩, ⟨q₀, c₀, g₀, n0⟩⟩ := next_ex χ hM hm2 hst hA'.clu hb
  obtain ⟨D₁, y₁, f₁, hE⟩ := fcs_ex hM χ hm hst e1
  obtain ⟨G₂, hG₂⟩ := G_ex hM χ hm hst hA.clu D₁
  have fin : ∀ q g, (∀ G₁, IsG χ m C D₁ G₁ → Flip χ st m C D D₁ y' y₁ G G₁ b q g) →
      Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ q = (g.sum fun e r => r • y' e) - y' b ∧
      E ∈ Fcs χ st m ∧ E = (A' \ {cl χ st m b (y' b)}) ∪ {cl χ st m q (y₁ q)} ∧ E ≠ A' ∧ Linked χ st m A E ∧
      (∀ E' ∈ Fcs χ st m, Linked χ st m A E' → E' ≠ A' → A' \ {cl χ st m b (y' b)} ⊆ E' → E' = E) ∧
      ∀ G₁, MatG χ m C (Add χ st m (Rem χ st m D b) q) G₁ →
        (∀ e ∈ Rem χ st m D b, ∀ a ∈ C, G₁ (lif χ st m (e.1 - Lp χ m + 1) a) e = G (lif χ st m (e.1 - Lp χ m + 1) a) e) ∧
        ∀ a ∈ C, G₁ (lif χ st m (q.1 - Lp χ m + 1) a) q = -G (lif χ st m (b.1 - Lp χ m + 1) a) b + g.sum fun e r => r * G (lif χ st m (e.1 - Lp χ m + 1) a) e := by
    intro q g hF
    have F := hF G₂ hG₂
    have hE' : Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E := by rw [← F.clu]; exact hE
    refine ⟨hE', F.old, F.new, e1, exch hM χ hst hA' hb hE' F.old, e3, e2, fun E' u1 u2 u3 u4 => eu E' ⟨u1, u2, u3, u4⟩, fun G₁ hG₁ => ?_⟩
    have F₁ := hF G₁ (by rw [F.clu]; exact hG₁.isG hM χ hm2)
    exact ⟨F₁.colN, F₁.col⟩
  rcases s1 with hr | hr
  · exact ⟨q₁, g₁, y₁, f₁, E, fun _ => nc_next hM χ hm2 hst hA'.clu hb n1, fun h => absurd ⟨hr, h⟩ s2,
      fin q₁ g₁ fun G₁ hG₁ => (s3 D₁ y₁ f₁ E G₁ hE e2 e3 e4 hG₁).1 hr q₁ c₁ g₁ n1⟩
  · exact ⟨q₀, g₀, y₁, f₁, E, fun h => absurd ⟨h, hr⟩ s2, fun _ => nc_prev hM χ hm2 hst hA'.clu hb n0,
      fin q₀ g₀ fun G₁ hG₁ => (s3 D₁ y₁ f₁ E G₁ hE e2 e3 e4 hG₁).2 hr q₀ c₀ g₀ n0⟩

end PLZ5
