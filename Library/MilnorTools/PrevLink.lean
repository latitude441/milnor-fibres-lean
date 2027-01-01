/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.VecAgree

@[expose] public section

/-!
# The flip in the second facet of a linked pair

HAND PROOF. `(A, A')` is a linked pair of facets over the `m`-clusters `C`, `D`, `m ≥ 2`; `G` is its matrix, `H = G⁻¹` has the entries `K_(ba)`, and `b ∈ D`. `D - b` is `D` without the lifts of `b`.
(1) `G H = 1` (`GK_one`), and the row of `b` in `H` has one sign, `≥ 0` or `≤ 0` (`K_row`). It cannot have both, because then the row is `0`, and this is not possible for a matrix with an inverse.
(2) `prev_link`. Let the row of `b` be `≤ 0`, and let `b₀` be the previous complement of `D - b`. So `l_b + l_(b₀) = ∑_e c_e l_e` over elements `e` of `D - b` with places between `b₀` and `b`. For `a ∈ C` with a place in the window after `b₀`, write
`l_a` in the elements `x` of `D` with the coefficients `K_(xa)`. The pairing of `d_(b₀)` with `l_x` is `0` for each `x ≠ b` that occurs, because `b₀` is compatible with `D - b`, and it is `-1` for `x = b`. So the pairing of `d_(b₀)` with `l_a` is `-K_(ba) ≥ 0`. In
this window it is also `≤ 0`, so it is `0`, and `K_(ba) = 0`. These two vanishing statements are the hypotheses of the linking lemma `link_ex`: it gives the facet over `(D - b) + b₀` with the old vectors at `D - b` and the new vector
`∑_e c_e y'_e - y'_b`, linked with `A`. The lemma `next_link` is the same statement for a row `≥ 0` and the next complement.
(3) The new facet is different from `A'` and contains the vertices of `A'` other than that of `b` (`new_wall`). There is at most one such facet, because a wall of the complex of the linked pairs is in exactly two maximal cells (`wall_uniq`). So there is exactly
one.
(4) `col_rule`. The columns of the matrix of the new pair are fixed by the expansions of `d_e` and `d_q` in the independent vectors `d_a`, `a ∈ C`, in a common window (`exp_win`, `uniq_exp`). The columns of `D - b` do not change, and `d_b + d_q = ∑_e c_e d_e` gives:
the new column is minus the column of `b` plus `∑_e c_e` times the column of `e`.
`flip2` puts the parts together. `unitProof_FIVEFLIPS2` adds that the map `i ↦ i*` with `F_h α_i = -α_(i*)` exists and is unique.

FIDELITY. This is a support file. The fact (F4) of the appendix of the paper on Milnor fibres is stated as `PLZ5.linked_flip` in `Library/MilnorSteps/FanFacts.lean`, and its proof uses `flip2`. Here the matrices are functions on the lifts of the labels
(`IsG`, `IsK`), and the matrix entries are those of the lifts with `0 ≤ t_x - t_a ≤ L - 1`.
-/

namespace FIVEFLIPS

open F1 F16 FUSSPL VIII11M

section Defs2

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The row of `b` of the matrix `H = (K_(ba))` is `≥ 0`; the entries are those of the lifts `a ∈ C` with `0 ≤ t_b - t_a ≤ L - 1`. -/
def RowNN (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (K : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) : Prop :=
  ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → 0 ≤ K b a

/-- The row of `b` of the matrix `H = (K_(ba))` is `≤ 0`. -/
def RowNP (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (K : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) : Prop :=
  ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → K b a ≤ 0

/-- The facet over `D₁` with the vectors `y₁` and the matrix `G₁` comes from the facet over `D` with the vectors `y'` and the matrix `G` by the flip that puts `q` in the place of `b`;
`g e` is `c_e`. The entry of a matrix for two `m`-labels is the entry of the lifts `a`, `x` with `0 ≤ t_x - t_a ≤ L - 1`: `lif χ st m (t_x - L + 1) a` is this lift of the label of `a`. -/
structure Flip (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C D D₁ : Set (ℤ × B)) (y' y₁ : ℤ × B → B →₀ ℝ) (G G₁ : ℤ × B → ℤ × B → ℝ) (b q : ℤ × B) (g : (ℤ × B) →₀ ℝ) : Prop where
  clu : D₁ = Add χ st m (Rem χ st m D b) q
  old : ∀ e ∈ Rem χ st m D b, y₁ e = y' e
  new : y₁ q = (g.sum fun e r => r • y' e) - y' b
  colN : ∀ e ∈ Rem χ st m D b, ∀ a ∈ C, G₁ (lif χ st m (e.1 - Lp χ m + 1) a) e = G (lif χ st m (e.1 - Lp χ m + 1) a) e
  col : ∀ a ∈ C, G₁ (lif χ st m (q.1 - Lp χ m + 1) a) q = -G (lif χ st m (b.1 - Lp χ m + 1) a) b + g.sum fun e r => r * G (lif χ st m (e.1 - Lp χ m + 1) a) e

end Defs2

section Stmt2

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- PART TWO. `(A, A')` is a linked pair of facets over the `m`-clusters `C`, `D`, `G` is its matrix, `K` is the matrix `H = G⁻¹`, `b ∈ D`. There is exactly one other facet `E` that contains the vertices
of `A'` different from `[b; y'_b]` and is linked with `A`. (iv) The row `b` of `H` is `≥ 0` or `≤ 0`, not both. If it is `≥ 0`, `E` is `A' - b` with the next complement of `D - b`;
if it is `≤ 0`, `E` is `A' - b` with the previous one; the vector of the new vertex is `∑ c_e y'_e - y'_b`. (v) The column of the new vertex is minus the column `b` plus `∑ c_e` times the column `e`. -/
def FLIP2 : Prop :=
  ∀ C y f A D y' f' A' G K, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → IsG χ m C D G → IsK χ m C D K →
    (∀ x z, Enu χ st m C x → Enu χ st m D z → (Gm χ st m G x z)⁻¹ = Km χ st m K x z) ∧
    ∀ b ∈ D,
      (∃! E, E ∈ Fcs χ st m ∧ Linked χ st m A E ∧ E ≠ A' ∧ A' \ {cl χ st m b (y' b)} ⊆ E) ∧
      (RowNN χ m C K b ∨ RowNP χ m C K b) ∧ ¬ (RowNN χ m C K b ∧ RowNP χ m C K b) ∧
      ∀ D₁ y₁ f₁ E G₁, Fct χ st m D₁ y₁ f₁ E → Linked χ st m A E → E ≠ A' → A' \ {cl χ st m b (y' b)} ⊆ E → IsG χ m C D₁ G₁ →
        (RowNN χ m C K b → ∀ q c g, IsNext χ st m (Rem χ st m D b) b q c g → Flip χ st m C D D₁ y' y₁ G G₁ b q g) ∧
        (RowNP χ m C K b → ∀ q c g, IsNext χ st m (Rem χ st m D b) q b c g → Flip χ st m C D D₁ y' y₁ G G₁ b q g)

end Stmt2

/-- PART TWO for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2`; `st` as in part one. -/
def UNIT_FIVEFLIPS2 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → FLIP2 cs χ st m

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Sides

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G K : ℤ × B → ℤ × B → ℝ}

variable {b b₀ b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

/-- If the row of `b` is `≤ 0`, the facet with the previous complement is linked with `A`. -/
theorem prev_link (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) (hb : b ∈ D)
    (hn : IsNext χ st m (Rem χ st m D b) b₀ b 1 g) (hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ LL - 1 → K b a ≤ 0) :
    ∃ y₁ f₁ A₁, Fct χ st m (Add χ st m (Rem χ st m D b) b₀) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ b₀ = (∑ e ∈ g.support, g e • y' e) - y' b ∧
      Linked χ st m A A₁ := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  have hD := hA'.clu.1
  obtain ⟨p0, hC₀⟩ := (cpl_iff hM χ hm hst _ _).1 hn.cpl
  have hnN := nin hM χ hst hD hb hC₀
  have hlo := hn.lo
  have hhi := hn.hi
  have hml := lk_ml1 hM χ hm hst hA hA' h
  have hbk : ip M (dv χ b₀) (lv χ b) = -1 := by have := hn.brk; rw [div_one] at this; exact this
  have Z : ∀ a ∈ C, b₀.1 < a.1 → a.1 ≤ b₀.1 + LL - χ.order - 1 → bk χ b₀ a = 0 ∧ (a.1 ≤ b.1 → K b a = 0) := fun a ha h1 h2 => by
    have ex : bk χ b₀ a = ∑ x ∈ Wn χ m D a.1, K x a * ip M (dv χ b₀) (lv χ x) := by
      unfold bk
      rw [d_to_l hM χ hm hst (hA.clu.1.pl a ha) (S := Wn χ m D a.1) (fun x hx => hD.pl x ((mem_Wn χ).1 hx).1) (fun x => K x a) (hK a ha), map_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul]
    have key : ∀ x ∈ Wn χ m D a.1, x ≠ b → K x a * ip M (dv χ b₀) (lv χ x) = 0 := fun x hx hne => by
      obtain ⟨x1, x2, x3⟩ := (mem_Wn χ).1 hx
      by_cases h0 : K x a = 0
      · rw [h0, zero_mul]
      have hr := K_rng hM χ hD hml hK ha hx h0
      by_cases hs : SL χ st m b x
      · exact absurd (SL_win hM χ hs (by omega) (by omega)).symm hne
      · rw [show ip M (dv χ b₀) (lv χ x) = 0 from cp0 hM χ hC₀.1 (Or.inl ⟨x1, hs⟩) (mem_add χ b₀) (fun e => hnN (e ▸ ⟨x1, hs⟩)) (by omega) (by omega), mul_zero]
    by_cases h3 : a.1 ≤ b.1
    · have e1 : bk χ b₀ a = -K b a := by
        rw [ex, Finset.sum_eq_single b key (fun h => absurd ((mem_Wn χ).2 ⟨hb, h3, by omega⟩) h), hbk]; ring
      have e2 := hr a ha (by omega) (by omega)
      have e3 := bk_np hM χ p0 (hA.clu.1.pl a ha) (by omega) (by omega)
      have e4 : K b a = 0 := by linarith
      exact ⟨by rw [e1, e4, neg_zero], fun _ => e4⟩
    · refine ⟨?_, fun h => absurd h h3⟩
      rw [ex]
      exact Finset.sum_eq_zero fun x hx => key x hx fun e => h3 (e ▸ ((mem_Wn χ).1 hx).2.1)
  have rel := rel_l χ hM hm hst (N := Rem χ st m D b) (fun x hx => hD.pl x hx.1) p0 (hD.pl b hb) hn
  rw [add_comm] at rel
  refine link_ex χ hM hm2 hst hA hA' h hK hb hC₀ (by omega) hhi (fun e he => ?_) rel (fun a ha h1 h2 => ?_) fun a ha h1 h2 x hx hs h0 => ?_
  · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1, by omega, by omega⟩
  · rw [← e4' hM χ hm hst p0 (hA.clu.1.pl a ha)]
    exact (Z _ (hA.clu.1.sh a ha 1) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)).1
  · have hrg := K_rng hM χ hD hml hK ha hx h0
    by_cases h3 : b.1 - x.1 < LL
    · exact (SL_win hM χ hs (by omega) (by omega)).symm
    · exfalso
      have e1 : b = shk χ st m 1 x := SL_win hM χ (SL_trans hM χ hst hs ⟨1, rfl⟩) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)
      have e2 := (Z _ (hA.clu.1.sh a ha 1) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)).2 (by have := congrArg Prod.fst e1; rw [sh_fst'] at this ⊢; omega)
      rw [e1, K_sh hM χ hm hst hA.clu.1 hD hK 1 ha hx] at e2
      exact h0 e2

end Sides

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "OM" => VIII11J.om M

variable {C D D₁ : Set (ℤ × B)} {y y' y₁ : ℤ × B → B →₀ ℝ} {f f' f₁ : ℤ → W} {A A' E E' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G G₁ K : ℤ × B → ℤ × B → ℝ}

variable {b q : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

/-- from the clause MWALLS: there is at most one other facet -/
theorem wall_uniq (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : A ∈ Fcs χ st m) (hA' : A' ∈ Fcs χ st m) (h : Linked χ st m A A') {v : Set ((ℤ × B) × (B →₀ ℝ))} (hv : v ∈ A')
    (hE : E ∈ Fcs χ st m) (h1 : Linked χ st m A E) (h2 : E ≠ A') (h3 : A' \ {v} ⊆ E) (hE' : E' ∈ Fcs χ st m) (h1' : Linked χ st m A E') (h2' : E' ≠ A') (h3' : A' \ {v} ⊆ E') : E = E' := by
  have hm : 1 ≤ m := by omega
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨-, -, -, -, -, -, hW, -⟩ := VIII11C.unitProof_VIII11C B W M cs hM χ OM (VIII11J.om_fw (cs := cs)) st hst' m hm2
  have lk := fun {X} (hX : X ∈ Fcs χ st m) (l : Linked χ st m A X) => (VIII11J.lkp_iff hM χ hst hm A X).2 ⟨hA, hX, l⟩
  obtain ⟨C₀, D₀, h0⟩ := lk hA' h
  obtain ⟨-, h4⟩ := hW C₀ D₀ A A' h0
  obtain ⟨C₁, D₁, F, F', e, -, -, -, h5, -⟩ := h4 (true, v) (Or.inr ⟨rfl, hv⟩)
  have key : ∀ X ∈ Fcs χ st m, Linked χ st m A X → X ≠ A' → A' \ {v} ⊆ X → X = F' := fun X hX l n s => by
    obtain ⟨C₂, D₂, h6⟩ := lk hX l
    have sub : VIII11C.Vs A A' \ {(true, v)} ⊆ VIII11C.Vs A X := fun x hx => by
      rcases hx.1 with h8 | h8
      · exact Or.inl h8
      · exact Or.inr ⟨h8.1, s ⟨h8.2, fun e => hx.2 (Prod.ext h8.1 e)⟩⟩
    exact (h5 C₂ D₂ A X h6 sub).elim (fun h7 => absurd h7.2 n) fun h7 => h7.2
  rw [key E hE h1 h2 h3, key E' hE' h1' h2' h3']

/-- the expansion of `d_p` in another window that contains the lifts with `0 ≤ t_p - t_a ≤ h` -/
theorem exp_win (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hC : IsPC χ st m C) (hD : IsPC χ st m D)
    (hml : Ml1 χ m C D) (hG : IsG χ m C D G) {p : ℤ × B} (hp : p ∈ D) {s : ℤ} (h1 : s ≤ p.1 - χ.order) (h2 : p.1 ≤ s + LL - 1) :
    dv χ p = ∑ a ∈ Wn χ m C s, G (lif χ st m (p.1 - LL + 1) a) p • dv χ a := by
  classical
  have hr : ∀ a ∈ Wn χ m C (p.1 - LL + 1), G a p ≠ 0 → a ∈ Wn χ m C s := fun a ha h0 => by
    have := G_rng hM χ hC hml hD.pl hG hp ha h0
    exact (mem_Wn χ).2 ⟨((mem_Wn χ).1 ha).1, by omega, by omega⟩
  have hl : ∀ a ∈ Wn χ m C (p.1 - LL + 1), lif χ st m (p.1 - LL + 1) a = a := fun a ha => by
    obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
    exact lif_eq hM χ hst (SL_refl χ a) ⟨a2, a3⟩
  have q1 : ∑ a ∈ Wn χ m C (p.1 - LL + 1) ∩ Wn χ m C s, G a p • dv χ a = ∑ a ∈ Wn χ m C (p.1 - LL + 1), G a p • dv χ a :=
    Finset.sum_subset Finset.inter_subset_left fun a ha hn => by
      by_cases h0 : G a p = 0
      · rw [h0, zero_smul]
      · exact absurd (Finset.mem_inter.2 ⟨ha, hr a ha h0⟩) hn
  have q2 : ∑ a ∈ Wn χ m C (p.1 - LL + 1) ∩ Wn χ m C s, G (lif χ st m (p.1 - LL + 1) a) p • dv χ a = ∑ a ∈ Wn χ m C s, G (lif χ st m (p.1 - LL + 1) a) p • dv χ a :=
    Finset.sum_subset Finset.inter_subset_right fun a ha hn => by
      by_cases h0 : G (lif χ st m (p.1 - LL + 1) a) p = 0
      · rw [h0, zero_smul]
      · exfalso
        obtain ⟨a1, a2, a3⟩ := (mem_Wn χ).1 ha
        have h3 := lif_mem hM χ hC (p.1 - LL + 1) a1
        obtain ⟨b1, b2, b3⟩ := (mem_Wn χ).1 (hr _ h3 h0)
        have e := win_ne hM χ ⟨a2, a3⟩ ⟨b2, b3⟩ (lif_SL χ (p.1 - LL + 1) a)
        exact hn (Finset.mem_inter.2 ⟨by rw [e]; exact h3, ha⟩)
  rw [hG p hp, ← q1, ← q2]
  exact Finset.sum_congr rfl fun a ha => by rw [hl a (Finset.mem_inter.1 ha).1]

/-- (v) -/
theorem col_rule (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hC : IsPC χ st m C) (hD : IsPC χ st m D) (hD₁ : IsPC χ st m D₁) (hml : Ml1 χ m C D) (hml₁ : Ml1 χ m C D₁) (hG : IsG χ m C D G) (hG₁ : IsG χ m C D₁ G₁)
    (hb : b ∈ D) (hq : q ∈ D₁) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) {S : Finset (ℤ × B)} {g : ℤ × B → ℝ}
    (hS : ∀ e ∈ S, e ∈ D ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) (rel : dv χ b + dv χ q = ∑ e ∈ S, g e • dv χ e) {a : ℤ × B} (ha : a ∈ C) :
    G₁ (lif χ st m (q.1 - LL + 1) a) q = -G (lif χ st m (b.1 - LL + 1) a) b + ∑ e ∈ S, g e * G (lif χ st m (e.1 - LL + 1) a) e := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have ho := ord_pos hM χ
  set s := max b.1 q.1 - LL + 1 with hs
  have hmm : max b.1 q.1 ≤ min b.1 q.1 + χ.order := by omega
  have hb1 : b.1 ≤ max b.1 q.1 ∧ q.1 ≤ max b.1 q.1 ∧ min b.1 q.1 ≤ b.1 ∧ min b.1 q.1 ≤ q.1 := by omega
  have e : ∑ a ∈ Wn χ m C s, G₁ (lif χ st m (q.1 - LL + 1) a) q • dv χ a =
      ∑ a ∈ Wn χ m C s, (-G (lif χ st m (b.1 - LL + 1) a) b + ∑ e ∈ S, g e * G (lif χ st m (e.1 - LL + 1) a) e) • dv χ a := by
    rw [← exp_win χ hM hst hC hD₁ hml₁ hG₁ hq (by omega) (by omega)]
    simp only [add_smul, Finset.sum_add_distrib, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, mul_smul]
    rw [← exp_win χ hM hst hC hD hml hG hb (by omega) (by omega), Finset.sum_comm, ← sub_eq_neg_add, eq_sub_iff_add_eq', rel]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨e1, e2, e3⟩ := hS e he
    rw [← Finset.smul_sum, ← exp_win χ hM hst hC hD hml hG e1 (by omega) (by omega)]
  have key := uniq_exp hM χ hC e
  have h3 := lif_mem hM χ hC s ha
  have hll : ∀ t : ℤ, lif χ st m t (lif χ st m s a) = lif χ st m t a := fun t =>
    lif_eq hM χ hst (SL_trans hM χ hst (SL_symm hM χ hst (lif_SL χ s a)) (lif_SL χ t a)) (lif_win hM χ t a)
  have := key _ h3
  simpa only [hll] using this

/-- `(N + q) - q = N` -/
theorem rem_add (hM : IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hD : IsCl χ st m D) (hb : b ∈ D)
    (hQ : IsCl χ st m (Add χ st m (Rem χ st m D b) q)) : Rem χ st m (Add χ st m (Rem χ st m D b) q) q = Rem χ st m D b := by
  have hqN := nin hM χ hst hD.1 hb hQ
  have hN := rem_pc hM χ hst hD.1 b
  ext x; constructor
  · rintro ⟨h | h, h'⟩; exacts [h, absurd h h']
  · intro h; exact ⟨Or.inl h, fun ⟨k, hk⟩ => hqN (by
      have h1 := hN.sh x h (-k); rw [hk, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at h1; exact h1)⟩

/-- the constant is `1` also for the step from the previous complement to `b` -/
theorem prev_one (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hD : IsCl χ st m D) (hb : b ∈ D) (hn : IsNext χ st m (Rem χ st m D b) q b c g) : c = 1 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨pq, hQ⟩ := (cpl_iff hM χ hm hst _ _).1 hn.cpl
  rw [← rem_add χ hM hst hD hb hQ] at hn
  exact c_one hM χ hm hst hQ (mem_add χ q) hn

/-- the constructed facet is a second facet at the wall `A' - b` -/
theorem new_wall (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA' : Fct χ st m D y' f' A') (hb : b ∈ D) (hB : Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E) (ho : ∀ e ∈ Rem χ st m D b, y₁ e = y' e)
    (t0 : b.1 ≠ q.1) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) : E ≠ A' ∧ A' \ {cl χ st m b (y' b)} ⊆ E := by
  have hm : 1 ≤ m := by omega
  have hL := two_h hM χ hm2
  have hop := ord_pos hM χ
  constructor
  · rintro rfl
    have e := (fct_uniq hM χ hm hst hB hA').1
    have h1 : q ∈ D := e ▸ mem_add χ q
    have h2 := nin hM χ hst hA'.clu.1 hb hB.clu
    have h3 : SL χ st m b q := by by_contra h; exact h2 ⟨h1, h⟩
    exact t0 (congrArg Prod.fst (SL_win hM χ h3 (by omega) (by omega)))
  · rintro v ⟨hv, hne⟩
    obtain ⟨x, hx, rfl⟩ := (hA'.vec v).1 hv
    by_cases h : SL χ st m b x
    · obtain ⟨k, rfl⟩ := h
      exact absurd (vtx_lift hM χ hst hA' hb k) hne
    · exact (hB.vec _).2 ⟨x, Or.inl ⟨hx, h⟩, by rw [ho x ⟨hx, h⟩]⟩

theorem flip2 (hM : IsIrreducible M) (hm2 : 2 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : FLIP2 cs χ st m := by
  have hm : 1 ≤ m := by omega
  intro C y f A D y' f' A' G K hA hA' h hG hK
  have hml := lk_ml1 hM χ hm hst hA hA' h
  refine ⟨fun x z hx hz => Matrix.inv_eq_right_inv (GK_one χ hM hst hm2 hA.clu.1 hA'.clu.1 hml hG hK hx hz), fun b hb => ?_⟩
  have fA := fct_mem χ hM hm hst hA
  have fA' := fct_mem χ hM hm hst hA'
  have hvb : cl χ st m b (y' b) ∈ A' := (hA'.vec _).2 ⟨b, hb, rfl⟩
  have hsg : RowNN χ m C K b ∨ RowNP χ m C K b := by
    rcases K_row χ hM hm2 hst hA hA' h hK hb with h1 | h1
    · left; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
    · right; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
  have nx : ∀ q c g, RowNN χ m C K b → IsNext χ st m (Rem χ st m D b) b q c g → ∃ y₂ f₂ E₂, Fct χ st m (Add χ st m (Rem χ st m D b) q) y₂ f₂ E₂ ∧
      (∀ e ∈ Rem χ st m D b, y₂ e = y' e) ∧ y₂ q = (∑ e ∈ g.support, g e • y' e) - y' b ∧ Linked χ st m A E₂ ∧ E₂ ≠ A' ∧ A' \ {cl χ st m b (y' b)} ⊆ E₂ := fun q c g hr hn => by
    obtain ⟨y₂, f₂, E₂, h1, h2, h3, h4⟩ := next_link χ hM hm2 hst hA hA' h hK hb hn hr
    have := new_wall χ hM hm2 hst hA' hb h1 h2 (by have := hn.lo; omega) hn.hi (by have := hn.lo; omega)
    exact ⟨y₂, f₂, E₂, h1, h2, h3, h4, this⟩
  have pv : ∀ q c g, RowNP χ m C K b → IsNext χ st m (Rem χ st m D b) q b c g → ∃ y₂ f₂ E₂, Fct χ st m (Add χ st m (Rem χ st m D b) q) y₂ f₂ E₂ ∧
      (∀ e ∈ Rem χ st m D b, y₂ e = y' e) ∧ y₂ q = (∑ e ∈ g.support, g e • y' e) - y' b ∧ Linked χ st m A E₂ ∧ E₂ ≠ A' ∧ A' \ {cl χ st m b (y' b)} ⊆ E₂ := fun q c g hr hn => by
    obtain rfl := prev_one χ hM hm2 hst hA'.clu hb hn
    obtain ⟨y₂, f₂, E₂, h1, h2, h3, h4⟩ := prev_link χ hM hm2 hst hA hA' h hK hb hn hr
    have := new_wall χ hM hm2 hst hA' hb h1 h2 (by have := hn.lo; omega) (by have := hn.lo; omega) hn.hi
    exact ⟨y₂, f₂, E₂, h1, h2, h3, h4, this⟩
  refine ⟨?_, hsg, fun ⟨h1, h2⟩ => ?_, fun D₁ y₁ f₁ E G₁ hE hl hne hsub hG₁ => ?_⟩
  ·
    obtain ⟨⟨q₁, c₁, g₁, n1⟩, ⟨q₀, c₀, g₀, n0⟩⟩ := next_ex χ hM hm2 hst hA'.clu hb
    have hex : ∃ E, E ∈ Fcs χ st m ∧ Linked χ st m A E ∧ E ≠ A' ∧ A' \ {cl χ st m b (y' b)} ⊆ E := by
      rcases hsg with hr | hr
      · obtain ⟨y₂, f₂, E₂, h1, -, -, h4⟩ := nx _ _ _ hr n1; exact ⟨E₂, fct_mem χ hM hm hst h1, h4⟩
      · obtain ⟨y₂, f₂, E₂, h1, -, -, h4⟩ := pv _ _ _ hr n0; exact ⟨E₂, fct_mem χ hM hm hst h1, h4⟩
    obtain ⟨E, e1, e2, e3, e4⟩ := hex
    exact ⟨E, ⟨e1, e2, e3, e4⟩, fun E' ⟨e1', e2', e3', e4'⟩ => wall_uniq χ hM hm2 hst fA fA' h hvb e1' e2' e3' e4' e1 e2 e3 e4⟩
  ·
    have e := congrArg (fun φ : ℤ × B →₀ ℝ => φ b) (G_inv χ hM hm2 hA.clu.1 hA'.clu.1 hml hG hK hb)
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
    have hml₁ := lk_ml1 hM χ hm hst hA hE hl
    have fin : ∀ (q : ℤ × B) (g : (ℤ × B) →₀ ℝ), (∃ y₂ f₂ E₂, Fct χ st m (Add χ st m (Rem χ st m D b) q) y₂ f₂ E₂ ∧
        (∀ e ∈ Rem χ st m D b, y₂ e = y' e) ∧ y₂ q = (∑ e ∈ g.support, g e • y' e) - y' b ∧ Linked χ st m A E₂ ∧ E₂ ≠ A' ∧ A' \ {cl χ st m b (y' b)} ⊆ E₂) →
        q.1 ≤ b.1 + χ.order → b.1 ≤ q.1 + χ.order → (∀ e ∈ g.support, e ∈ D ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) →
        dv χ b + dv χ q = ∑ e ∈ g.support, g e • dv χ e → Flip χ st m C D D₁ y' y₁ G G₁ b q g := by
      rintro q g ⟨y₂, f₂, E₂, h1, h2, h3, h4, h5, h6⟩ t1 t2 hS rel
      obtain rfl := wall_uniq χ hM hm2 hst fA fA' h hvb (fct_mem χ hM hm hst hE) hl hne hsub (fct_mem χ hM hm hst h1) h4 h5 h6
      obtain ⟨rfl, u2, -⟩ := fct_uniq hM χ hm hst hE h1
      refine ⟨rfl, fun e he => by rw [u2 e (Or.inl he), h2 e he], by rw [u2 q (mem_add χ q), h3]; rfl, fun e he a ha => ?_, fun a ha => ?_⟩
      · refine uniq_exp hM χ hA.clu.1 (u := fun a => G₁ a e) (v := fun a => G a e) ?_ _ (lif_mem hM χ hA.clu.1 (e.1 - LL + 1) ha)
        rw [← hG₁ e (Or.inl he), ← hG e he.1]
      · exact col_rule χ hM hm2 hst hA.clu.1 hA'.clu.1 hE.clu.1 hml hml₁ hG hG₁ hb (mem_add χ q) t1 t2 hS rel ha
    refine ⟨fun hr q c g hn => ?_, fun hr q c g hn => ?_⟩
    · have h1 := hn.lo
      refine fin q g (nx q c g hr hn) hn.hi (by omega) (fun e he => ?_) ?_
      · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1.1, by omega, by omega⟩
      · obtain rfl := c_one hM χ hm hst hA'.clu hb hn
        have := hn.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel
    · have h1 := hn.lo
      refine fin q g (pv q c g hr hn) (by omega) hn.hi (fun e he => ?_) ?_
      · obtain ⟨e1, e2, e3⟩ := hn.sup e he; exact ⟨e1.1, by omega, by omega⟩
      · obtain rfl := prev_one χ hM hm2 hst hA'.clu hb hn
        have := hn.rel; rw [one_smul] at this; rw [this, Finsupp.sum]; abel

end Two

theorem unitProof_FIVEFLIPS2 : UNIT_FIVEFLIPS2 := by
  intro B W _ _ _ _ M cs hM χ m hm2
  exact ⟨VIII11M.st_ex hM χ, fun st hst => flip2 χ hM hm2 hst⟩

end FIVEFLIPS
