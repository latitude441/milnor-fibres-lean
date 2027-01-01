/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrevLink
public import Library.MilnorTools.JointCard

@[expose] public section

/-!
# Two transition matrices at level one are inverse

HAND PROOF. (1) `yK`, `K_vec`: for linked facets `C` and `D`, each vector `y_a` of `C` is the combination `Σ_b K_ba y'_b` of the vectors of `D`. This is tested against a basis with the invariant form, which is not degenerate.
(2) `ker1`: let `w` be a combination of lifts in two consecutive windows with `Σ w_p d_p = 0` and `Σ w_p y_p = 0`. Then `w = 0`. Write the second window as the shift `σ` of the first. As `y(σp) = -y(p)` and the vectors of one facet are independent, `w_p = w_(σp)`.
As `d(σp) = -γ d(p)` and `1 - γ` is one to one, `Σ w_p d_p = 0` over the first window. The roots of a facet are independent, so `w = 0`.
(3) Let `tb(b)` be the column of `b`, a combination of the unit vectors of the lifts of `C`. The difference of the unit vector of `a` and `Σ_b K_ba tb(b)` satisfies the two equations of (2), so it is 0 (`K_inv1`, `G_inv1`).
(4) Add the coefficients over the lifts of one label (`lam`). This gives the matrix identity `G K = 1` (`GK_one1`). (5) `col_rule1`: after an exchange of `b` for `q`, the new column is the negative of the column of `b` plus a combination of the other columns. This also follows from (2).

FIDELITY. This is a support file. It states no printed result of the paper.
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

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D D₁ : Set (ℤ × B)} {y y' y₁ : ℤ × B → B →₀ ℝ} {f f' f₁ : ℤ → W} {A A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K G₁ : ℤ × B → ℤ × B → ℝ}

theorem L1 : Lp χ 1 = (χ.order : ℤ) + 2 := by unfold Lp; push_cast; ring

include hM hst hm in
/-- the vectors of `A` at the lifts of `C` by the elements of the linked facet over `D` -/
theorem yK (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') {a : ℤ × B} (ha : a ∈ C) : y a = ρ cs (f' a.1) (lv χ a) := by
  refine ip_ext cs fun w => ?_
  obtain ⟨c, hc⟩ := l_span hM χ hm hst hA'.clu a.1 (ρ cs (f' a.1)⁻¹ w)
  have hw : w = ∑ b ∈ Wn χ m D a.1, c b • y' b := by
    rw [← rho_inv' (cs := cs) (f' a.1) w, hc, map_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [map_smul, ← hA'.el _ b hb]
  rw [hw, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have h1 := (mem_Wn χ).1 hb
  rw [map_smul, map_smul, ml4 hM χ hm hst hA hA' h ha h1.1 (by omega) (by omega), hA'.el _ b hb, ip_rho]

include hM hst hm in
/-- Lemma 11.7 (3) for the vectors, every level -/
theorem K_vec (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) {a : ℤ × B} (ha : a ∈ C) :
    y a = ∑ b ∈ Wn χ m D a.1, K b a • y' b := by
  rw [yK hM χ hm hst hA hA' h ha, d_to_l hM χ hm hst (hA.clu.1.pl a ha) (S := Wn χ m D a.1) (fun x hx => hA'.clu.1.pl x ((mem_Wn χ).1 hx).1) (fun x => K x a) (hK a ha), map_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [map_smul, ← hA'.el _ b hb]

theorem sg1 (v : V) : sgv (((1 : ℕ) : ℤ)) v = -v := by rw [sgv_sg]; unfold sg; norm_num

include hM hst in
/-- **THE KERNEL LEMMA AT THE LEVEL ONE.** Two windows of a cluster: a combination of lifts with the roots and the vectors of a facet both zero is zero. -/
theorem ker1 (hA : Fct χ st 1 C y f A) {s : ℤ} (w : ℤ × B →₀ ℝ) (hs : ∀ p, w p ≠ 0 → p ∈ C ∧ s ≤ p.1 ∧ p.1 ≤ s + 2 * Lp χ 1 - 1)
    (h1 : Finsupp.linearCombination ℝ (dv χ) w = 0) (h2 : Finsupp.linearCombination ℝ y w = 0) : w = 0 := by
  have hC := hA.clu.1
  have hL := L_pos hM χ (m := 1)
  set Z := Wn χ 1 C s with hZ
  set σ : ℤ × B → ℤ × B := fun p => shk χ st 1 1 p with hσ
  have s1 : ∀ p, (σ p).1 = p.1 + Lp χ 1 := fun p => by rw [hσ]; dsimp only; rw [sh_fst']; ring
  have inj : Function.Injective σ := fun p q e => by
    have := congrArg (shk χ st 1 (-1)) e
    simp only [hσ] at this
    rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at this
  have dis : Disjoint Z (Z.image σ) := Finset.disjoint_left.2 fun p hp hq => by
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    have a1 := ((mem_Wn χ).1 hp).2
    have a2 := ((mem_Wn χ).1 hq').2
    rw [s1] at a1; omega
  have sup : w.support ⊆ Z ∪ Z.image σ := fun p hp => by
    obtain ⟨b1, b2, b3⟩ := hs p (Finsupp.mem_support_iff.1 hp)
    by_cases h : p.1 ≤ s + Lp χ 1 - 1
    · exact Finset.mem_union_left _ ((mem_Wn χ).2 ⟨b1, b2, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨shk χ st 1 (-1) p, (mem_Wn χ).2 ⟨hC.sh p b1 _, by rw [sh_fst']; omega, by rw [sh_fst']; omega⟩, ?_⟩)
      simp only [hσ]; rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
  have key : ∀ F : ℤ × B → V, Finsupp.linearCombination ℝ F w = ∑ p ∈ Z, (w p • F p + w (σ p) • F (σ p)) := fun F => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset w sup (fun p r => r • F p) (fun p _ => zero_smul ℝ _), Finset.sum_union dis, Finset.sum_image fun p _ q _ e => inj e,
      ← Finset.sum_add_distrib]
  have hcmp := Wn_Cmp hM χ hC s
  rw [key] at h1 h2
  have e1 : ∀ p ∈ Z, w p - w (σ p) = 0 := by
    refine l_zero hM χ hcmp (fun p => w p - w (σ p)) ?_
    have h3 : ρ cs (f s) (∑ p ∈ Z, (w p - w (σ p)) • lv χ p) = 0 := by
      rw [map_sum, ← h2]
      refine Finset.sum_congr rfl fun p hp => ?_
      have e : y (σ p) = -y p := by rw [← sg1 (y p)]; exact hA.tw p ((mem_Wn χ).1 hp).1
      rw [map_smul, ← hA.el s p hp, e, sub_smul, smul_neg, sub_eq_add_neg]
    have h4 := congrArg (ρ cs (f s)⁻¹) h3
    rwa [rho_inv, map_zero] at h4
  have e2 : ∑ p ∈ Z, w p • dv χ p = 0 := by
    refine gam_inj hM χ (m := 1) le_rfl hst (cs := cs) ?_
    rw [map_zero, sub_zero, ← h1, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have e : dv χ (σ p) = -ρ cs gg (dv χ p) := by
      simp only [hσ]; rw [dv_sh hM χ hst, mul_one, sg1, zpow_one]
    rw [e, map_smul, ← sub_eq_zero.1 (e1 p hp), smul_neg, sub_eq_add_neg]
  have e3 := d_zero hM χ hcmp (fun p => w p) e2
  ext p
  by_contra h
  rcases Finset.mem_union.1 (sup (Finsupp.mem_support_iff.2 h)) with hp | hp
  · exact h (e3 p hp)
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact h (by have := e1 q hq; rw [e3 q hq, zero_sub, neg_eq_zero] at this; exact this)

theorem lc_tb (F : ℤ × B → V) (b : ℤ × B) : Finsupp.linearCombination ℝ F (tb χ m C G b) = ∑ a ∈ Wn χ m C (b.1 - Lp χ m + 1), G a b • F a := by
  unfold tb; rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, Finsupp.linearCombination_single, one_smul]

theorem tb_supp {b p : ℤ × B} (h : tb χ m C G b p ≠ 0) : p ∈ Wn χ m C (b.1 - Lp χ m + 1) ∧ G p b ≠ 0 := by
  unfold tb at h
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨a, ha, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h1
  by_cases e : a = p
  · subst e; exact ⟨ha, fun h2 => h1 (by rw [h2, zero_mul])⟩
  · exact absurd (by rw [if_neg e, mul_zero]) h1

include hM hst in
/-- `K` is the inverse of `G`, level one, first form -/
theorem K_inv1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hG : IsG χ 1 C D G) (hK : IsK χ 1 C D K) {a : ℤ × B} (ha : a ∈ C) :
    (Finsupp.single a 1 : ℤ × B →₀ ℝ) = ∑ b ∈ Wn χ 1 D a.1, K b a • tb χ 1 C G b := by
  have hL := L1 χ
  have hh := ord_pos hM χ
  have h1 := lk_ml1 hM χ le_rfl hst hA hA' h
  symm; rw [← sub_eq_zero]
  refine ker1 hM χ hst hA (s := a.1 - χ.order) _ (fun p hp => ?_) ?_ ?_
  · by_cases e : p = a
    · subst e; exact ⟨ha, by omega, by omega⟩
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm e), sub_zero, Finsupp.finsetSum_apply] at hp
    obtain ⟨b, hb, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [Finsupp.smul_apply, smul_eq_mul] at h2
    obtain ⟨h3, h4⟩ := tb_supp χ (right_ne_zero_of_mul h2)
    have h5 := K_rng hM χ hA'.clu.1 h1 hK ha hb (left_ne_zero_of_mul h2)
    have h6 := G_rng hM χ hA.clu.1 h1 hA'.clu.1.pl hG ((mem_Wn χ).1 hb).1 h3 h4
    exact ⟨((mem_Wn χ).1 h3).1, by omega, by omega⟩
  · rw [map_sub, map_sum, Finsupp.linearCombination_single, one_smul, sub_eq_zero]
    conv_rhs => rw [hK a ha]
    exact Finset.sum_congr rfl fun b hb => by rw [map_smul, lc_tb, ← hG b ((mem_Wn χ).1 hb).1]
  · rw [map_sub, map_sum, Finsupp.linearCombination_single, one_smul, sub_eq_zero, K_vec hM χ le_rfl hst hA hA' h hK ha]
    exact Finset.sum_congr rfl fun b hb => by rw [map_smul, lc_tb, ← G_vec hM χ le_rfl hst hA hA' h hG ((mem_Wn χ).1 hb).1]

include hM hst in
/-- the same identity from the side of `D` -/
theorem G_inv1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hG : IsG χ 1 C D G) (hK : IsK χ 1 C D K) {b : ℤ × B} (hb : b ∈ D) :
    (Finsupp.single b 1 : ℤ × B →₀ ℝ) = ∑ a ∈ Wn χ 1 C (b.1 - Lp χ 1 + 1), G a b • ∑ b' ∈ Wn χ 1 D a.1, K b' a • Finsupp.single b' 1 := by
  have hL := L1 χ
  have hh := ord_pos hM χ
  have h1 := lk_ml1 hM χ le_rfl hst hA hA' h
  have lc : ∀ (F : ℤ × B → V) (a : ℤ × B), Finsupp.linearCombination ℝ F (∑ b' ∈ Wn χ 1 D a.1, K b' a • Finsupp.single b' 1) = ∑ b' ∈ Wn χ 1 D a.1, K b' a • F b' := fun F a => by
    rw [map_sum]; exact Finset.sum_congr rfl fun b' _ => by rw [map_smul, Finsupp.linearCombination_single, one_smul]
  symm; rw [← sub_eq_zero]
  refine ker1 hM χ hst hA' (s := b.1 - χ.order) _ (fun p hp => ?_) ?_ ?_
  · by_cases e : p = b
    · subst e; exact ⟨hb, by omega, by omega⟩
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm e), sub_zero, Finsupp.finsetSum_apply] at hp
    obtain ⟨a, ha, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply] at h2
    obtain ⟨b', hb', h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h2)
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at h3
    have e2 : b' = p := by by_contra e2; exact h3 (by rw [if_neg e2, mul_zero])
    subst e2
    have h5 := G_rng hM χ hA.clu.1 h1 hA'.clu.1.pl hG hb ha (left_ne_zero_of_mul h2)
    have h6 := K_rng hM χ hA'.clu.1 h1 hK ((mem_Wn χ).1 ha).1 hb' (left_ne_zero_of_mul h3)
    exact ⟨((mem_Wn χ).1 hb').1, by omega, by omega⟩
  · rw [map_sub, map_sum, Finsupp.linearCombination_single, one_smul, sub_eq_zero]
    conv_rhs => rw [hG b hb]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, lc, ← hK a ((mem_Wn χ).1 ha).1]
  · rw [map_sub, map_sum, Finsupp.linearCombination_single, one_smul, sub_eq_zero, G_vec hM χ le_rfl hst hA hA' h hG hb]
    exact Finset.sum_congr rfl fun a ha => by rw [map_smul, lc, ← K_vec hM χ le_rfl hst hA hA' h hK ((mem_Wn χ).1 ha).1]

/-- the sum of the coefficients at the lifts of one label -/
noncomputable def lam (st : B → B) (m : ℕ) (a : ℤ × B) : (ℤ × B →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun p => if SL χ st m a p then (1 : ℝ) else 0

include hM hst in
theorem lam_tb (hC : IsPC χ st m C) {a : ℤ × B} (ha : a ∈ C) (b : ℤ × B) : lam χ st m a (tb χ m C G b) = G (lif χ st m (b.1 - Lp χ m + 1) a) b := by
  unfold lam tb
  have h0 := lif_mem hM χ (st := st) hC (b.1 - Lp χ m + 1) ha
  rw [map_sum, Finset.sum_eq_single (lif χ st m (b.1 - Lp χ m + 1) a)]
  · rw [map_smul, Finsupp.linearCombination_single, if_pos (lif_SL χ _ a), smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  · intro p hp hne
    rw [map_smul, Finsupp.linearCombination_single, if_neg (fun h => hne (lif_eq hM χ hst h ((mem_Wn χ).1 hp).2).symm), smul_zero, smul_zero]
  · exact fun h => absurd h0 h

include hM hst in
/-- the matrix `(K_ba)` is the inverse of `(G_ab)`, level one -/
theorem GK_one1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hG : IsG χ 1 C D G) (hK : IsK χ 1 C D K)
    (hx : Enu χ st 1 C x) (hz : Enu χ st 1 D z) : Gm χ st 1 G x z * Km χ st 1 K x z = 1 := by
  have hC := hA.clu.1
  have hD := hA'.clu.1
  ext i i'
  have h2 := congrArg (lam χ st 1 (x i)) (K_inv1 hM χ hst hA hA' h hG hK (hx.1 i'))
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [sum_Wn hM χ hst hD hz, map_sum] at h2
  have h3 : lam χ st 1 (x i) (Finsupp.single (x i') 1) = if i = i' then 1 else 0 := by
    unfold lam; rw [Finsupp.linearCombination_single, one_smul]
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]; exact SL_refl χ _⟩ rfl rfl
    obtain ⟨k, -, hk⟩ := hx.2 _ (hx.1 i')
    rw [hk i h, hk i' (SL_refl χ _)]
  rw [h3] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, lam_tb hM χ hst hC (hx.1 i), smul_eq_mul, mul_comm]
  unfold Gm Km
  rw [Matrix.of_apply, Matrix.of_apply]
  congr 1
  set k := -(((z j).1 - (x i').1) / Lp χ 1) with hk
  have e1 : lif χ st 1 (x i').1 (z j) = shk χ st 1 k (z j) := rfl
  rw [e1, sh_fst', show (z j).1 + k * Lp χ 1 - Lp χ 1 + 1 = ((z j).1 - Lp χ 1 + 1) + k * Lp χ 1 by ring]
  have e2 := lif_sh hM χ hst (m := 1) k 0 ((z j).1 - Lp χ 1 + 1) (x i)
  rw [sh_zero'] at e2
  rw [e2, G_sh hM χ le_rfl hst hC hD hG k (hz.1 j) (lif_mem hM χ hC _ (hx.1 i))]

include hM hst in
/-- the column of the new vertex, level one -/
theorem col_rule1 (hA : Fct χ st 1 C y f A) (hA' : Fct χ st 1 D y' f' A') (h : Linked χ st 1 A A') (hE : Fct χ st 1 D₁ y₁ f₁ E) (h₁ : Linked χ st 1 A E)
    (hG : IsG χ 1 C D G) (hG₁ : IsG χ 1 C D₁ G₁) {b q : ℤ × B} (hb : b ∈ D) (hq : q ∈ D₁) (t1 : q.1 ≤ b.1 + χ.order) (t2 : b.1 ≤ q.1 + χ.order) {S : Finset (ℤ × B)} {g : ℤ × B → ℝ}
    (hS : ∀ e ∈ S, e ∈ D ∧ min b.1 q.1 ≤ e.1 ∧ e.1 ≤ max b.1 q.1) (rel : dv χ b + dv χ q = ∑ e ∈ S, g e • dv χ e) (vec : y₁ q = (∑ e ∈ S, g e • y' e) - y' b) {a : ℤ × B} (ha : a ∈ C) :
    G₁ (lif χ st 1 (q.1 - Lp χ 1 + 1) a) q = -G (lif χ st 1 (b.1 - Lp χ 1 + 1) a) b + ∑ e ∈ S, g e * G (lif χ st 1 (e.1 - Lp χ 1 + 1) a) e := by
  have hL := L1 χ
  have hh := ord_pos hM χ
  have h1 := lk_ml1 hM χ le_rfl hst hA hA' h
  have h2 := lk_ml1 hM χ le_rfl hst hA hE h₁
  have hC := hA.clu.1
  have mm : max b.1 q.1 ≤ min b.1 q.1 + χ.order := by omega
  have mb : b.1 ≤ max b.1 q.1 ∧ q.1 ≤ max b.1 q.1 ∧ min b.1 q.1 ≤ b.1 ∧ min b.1 q.1 ≤ q.1 := by omega
  have rng : ∀ {e p : ℤ × B}, e ∈ D → min b.1 q.1 ≤ e.1 → e.1 ≤ max b.1 q.1 → tb χ 1 C G e p ≠ 0 → p ∈ C ∧ max b.1 q.1 - 2 * Lp χ 1 + 1 ≤ p.1 ∧ p.1 ≤ max b.1 q.1 - 2 * Lp χ 1 + 1 + 2 * Lp χ 1 - 1 :=
    fun {e p} he e1 e2 h3 => by
      obtain ⟨h4, h5⟩ := tb_supp χ h3
      have := G_rng hM χ hC h1 hA'.clu.1.pl hG he h4 h5
      exact ⟨((mem_Wn χ).1 h4).1, by omega, by omega⟩
  have w0 : tb χ 1 C G₁ q + tb χ 1 C G b - ∑ e ∈ S, g e • tb χ 1 C G e = 0 := by
    refine ker1 hM χ hst hA (s := max b.1 q.1 - 2 * Lp χ 1 + 1) _ (fun p hp => ?_) ?_ ?_
    · by_cases c1 : tb χ 1 C G₁ q p = 0
      · by_cases c2 : tb χ 1 C G b p = 0
        · rw [Finsupp.sub_apply, Finsupp.add_apply, c1, c2, add_zero, zero_sub, Finsupp.finsetSum_apply] at hp
          obtain ⟨e, he, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 hp)
          rw [Finsupp.smul_apply, smul_eq_mul] at h3
          obtain ⟨e1, e2, e3⟩ := hS e he
          exact rng e1 e2 e3 (right_ne_zero_of_mul h3)
        · exact rng hb mb.2.2.1 mb.1 c2
      · obtain ⟨h4, h5⟩ := tb_supp χ c1
        have := G_rng hM χ hC h2 hE.clu.1.pl hG₁ hq h4 h5
        exact ⟨((mem_Wn χ).1 h4).1, by omega, by omega⟩
    · rw [map_sub, map_add, map_sum, lc_tb, lc_tb, ← hG₁ q hq, ← hG b hb, add_comm, rel, sub_eq_zero]
      exact Finset.sum_congr rfl fun e he => by rw [map_smul, lc_tb, ← hG e (hS e he).1]
    · rw [map_sub, map_add, map_sum, lc_tb, lc_tb, ← G_vec hM χ le_rfl hst hA hE h₁ hG₁ hq, ← G_vec hM χ le_rfl hst hA hA' h hG hb, vec, sub_add_cancel, sub_eq_zero]
      exact Finset.sum_congr rfl fun e he => by rw [map_smul, lc_tb, ← G_vec hM χ le_rfl hst hA hA' h hG (hS e he).1]
  have h3 := congrArg (lam χ st 1 a) w0
  rw [map_zero, map_sub, map_add, map_sum, lam_tb hM χ hst hC ha, lam_tb hM χ hst hC ha] at h3
  have h4 : ∑ e ∈ S, lam χ st 1 a (g e • tb χ 1 C G e) = ∑ e ∈ S, g e * G (lif χ st 1 (e.1 - Lp χ 1 + 1) a) e :=
    Finset.sum_congr rfl fun e _ => by rw [map_smul, lam_tb hM χ hst hC ha, smul_eq_mul]
  rw [h4] at h3; linarith

end

end LVONEM
