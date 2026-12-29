/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.FanFacts
import Library.MilnorTools.CopiesBridge

/-!
# Facts (F2) and (F3) of Appendix A for every level `m ≥ 1`

SOURCE. The paper on cluster parking complexes and Milnor fibres of reflection groups, Appendix A, facts (F2) and (F3). The printed text is in `CORRESPONDENCE.md` and in the comments of `PLZ5.linked_matrices` and `PLZ5.next_complement`, which are the same statements for `m ≥ 2`.

HAND PROOF. The proofs are those for `m ≥ 2`, with three changes. Let `h` be the Coxeter number and `L = mh + 2`.
1. For `m ≥ 2` the proofs use `2h + 2 ≤ L`. They need only `h + 2 ≤ L`, which holds for `m ≥ 1`: the windows in the relations have `h + 1` times.
2. (F2) `H G = 1` and the one sign in a row of `H`: for `m = 1` the library proves these from the vectors of the two facets, because the roots alone do not separate two lifts there (`LVONEM.GK_one1`, `LVONEM.K_row1`); `K1.VIII11M` joins the two cases. The vectors `y_a = ∑ H_ba y_b` come from `d_a = ∑ H_ba d_b`, since
`d_x = (1 - γ) l_x`, `1 - γ` is invertible, and all the vectors at the lifts in one window are images of the `l_x` by one element of `W` (`LVONEM.K_vec`, every `m ≥ 1`).
3. (F3) The next and the previous complement exist (`K1.FIVEFLIPS.next_ex`), the coefficients are `≥ 0` (`LVONEM.g_nonneg1` for `m = 1`), the new facet with the vectors `y_e` and `∑ c_e y_e - y_b` is linked with the old one (`K1.FIVEFLIPS.next_link`), and there is exactly one facet other than `A` that is linked with `A` and contains
the other vertices of `A` (first clause of `K1.FIVEFLIPS.flip2`). The uniqueness of the next complement and of the `c_e` is as for `m ≥ 2`.

FIDELITY. `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m ≥ 1`. The two conclusions are word for word those of `PLZ5.linked_matrices` and `PLZ5.next_complement`, with `1 ≤ m` in the place of `2 ≤ m`; the comments there explain each symbol. As there, the entry of two labels without a lift in the range is `0`, and the facet with the new vertex
is the one that is linked with `A`. No published theorem is assumed. What the theorems do not say: fact (F1), which is `LinkedFanAllLevels.linked_fan_all`.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.FanFactsAllLevels
open F1 F16 FUSSPL VIII11M FIVEFLIPS PLZ5

section Facts
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
theorem two_h (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) : (χ.order : ℤ) + 2 ≤ Lp χ m := K1.VIII11M.two_h hM χ hm

theorem g_nonneg (χ : Bicolouring cs) {m : ℕ} {st : B → B} {C : Set (ℤ × B)} {b b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ} (hM : IsIrreducible M) (hm : 1 ≤ m)
    (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hC : IsCl χ st m C) (hb : b ∈ C) (hn : IsNext χ st m (Rem χ st m C b) b b₁ c g) : ∀ e, 0 ≤ g e := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.g_nonneg1 hM χ hst hC hb hn
  · exact _root_.FIVEFLIPS.g_nonneg χ hM h2 hst hC hb hn

theorem new_wall (χ : Bicolouring cs) {m : ℕ} {st : B → B} (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {D : Set (ℤ × B)} {y' y₁ : ℤ × B → B →₀ ℝ} {f' f₁ : ℤ → W} {A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {b q : ℤ × B} (hA' : Fct χ st m D y' f' A') (hb : b ∈ D) (hB : Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E) (ho : ∀ e ∈ Rem χ st m D b, y₁ e = y' e)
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

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D N : Set (ℤ × B)} {y y' y₁ : ℤ × B → (B →₀ ℝ)} {f f' f₁ : ℤ → W} {A A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G H : ℤ × B → ℤ × B → ℝ} {b b₀ b₁ b₂ q : ℤ × B} {c : ℝ} {g g' : (ℤ × B) →₀ ℝ}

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
theorem matG_isG (h : MatG χ m C D G) : IsG χ m C D G := fun b hb => (h.root b hb).trans (sum_G hM χ hm2 h.zero hb _)

include hM hm2 in
theorem matH_isK (h : MatH χ m C D H) : IsK χ m C D H := fun a ha => (h.root a ha).trans (sum_H hM χ hm2 h.zero ha _)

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
end Facts

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- **Fact (F2), every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem linked_matrices_all (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
  have iG := matG_isG hM χ hm2 hG
  have iK := matH_isK hM χ hm2 hH
  refine ⟨fun b hb => ⟨hG.root b hb, ?_⟩, fun x z hx hz => ?_, fun a ha => ⟨hH.root a ha, ?_⟩, fun b hb => ?_, fun a ha b hb h0 h1 => ?_⟩
  · rw [sum_G hM χ hm2 hG.zero hb]; exact G_vec hM χ hm hst fA fA' hl iG hb
  · have e := K1.VIII11M.GK_one χ hM hst hm2 fA fA' hl iG iK hx hz
    exact ⟨e, mul_eq_one_comm.1 e⟩
  · rw [sum_H hM χ hm2 hH.zero ha]; exact LVONEM.K_vec hM χ hm2 hst fA fA' hl iK ha
  · rcases K1.VIII11M.K_row χ hM hm2 hst fA fA' hl iK hb with h1 | h1
    · left; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
    · right; intro a ha h2 h3; exact h1 a ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩)
  · have wa : a ∈ Wn χ m C (b.1 - Lp χ m + 1) := (mem_Wn χ).2 ⟨ha, by omega, by omega⟩
    have wb : b ∈ Wn χ m D a.1 := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
    refine ⟨fun k => ⟨G_sh hM χ hm hst fA.clu.1 fA'.clu.1 iG k hb wa, K_sh hM χ hm hst fA.clu.1 fA'.clu.1 iK k ha wb⟩, fun G' hG' => ?_, fun H' hH' => ?_⟩
    · exact uniq_exp hM χ fA.clu.1 (u := fun a => G' a b) (v := fun a => G a b) ((matG_isG hM χ hm2 hG' b hb).symm.trans (iG b hb)) a wa
    · exact uniq_exp hM χ fA'.clu.1 (u := fun b => H' b a) (v := fun b => H b a) ((matH_isK hM χ hm2 hH' a ha).symm.trans (iK a ha)) b wb

/-- **Fact (F3), every `m ≥ 1`.** Hand proof and fidelity: the head of the file. -/
theorem next_complement_all (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
  obtain ⟨⟨q₁, c₁, g₁, n1⟩, ⟨q₀, c₀, g₀, n0⟩⟩ := K1.FIVEFLIPS.next_ex χ hM hm2 hst hC hb
  obtain ⟨a1, a2⟩ := nc_next hM χ hm2 hst hC hb n1
  have a0 := (nc_prev hM χ hm2 hst hC hb n0).1
  refine ⟨⟨q₁, a1, fun q hq => nc_uniq hM χ hm2 hst hC hb n1 hq⟩, ⟨q₀, a0, fun q hq => np_uniq χ a0 hq⟩, fun b₁ h1 => ?_⟩
  obtain rfl := nc_uniq hM χ hm2 hst hC hb n1 h1
  obtain rfl := c_one hM χ hm hst hC hb n1
  refine ⟨g₁, a2, fun c' hc' => ex_uniq hM χ hm2 (N := Rem χ st m C b) hC.1 (fun x hx => hx.1) h1.hi a2 hc', fun y f A hA => ?_⟩
  have fA := fct_mem χ hM hm hst hA
  have hl := lk_self hM χ hm hst hA
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hC C
  obtain ⟨G₀, hG₀⟩ := G_ex hM χ hm hst hC C
  have hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 → 0 ≤ K b a := fun a ha h2 h3 => by
    rw [K_same χ hM hC.1 hK ha b ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩)]; split_ifs <;> norm_num
  obtain ⟨y₁, f₁, E, k1, k2, k3, k4⟩ := K1.FIVEFLIPS.next_link χ hM hm2 hst hA hA hl hK hb n1 hr
  have hlo := h1.lo
  have hhi := h1.hi
  obtain ⟨w1, w2⟩ := new_wall χ hM hm2 hst hA hb k1 k2 (by omega) hhi (by omega)
  refine ⟨y₁, f₁, E, k1, k2, k3, fun a ha => ?_, exch hM χ hst hA hb k1 k2, w1, k4, fun E' e1 e2 e3 e4 =>
    (((K1.FIVEFLIPS.flip2 χ hM hm2 hst C y f A C y f A G₀ K hA hA hl hG₀ hK).2 b hb).1).unique ⟨e1, e2, e3, e4⟩ ⟨fct_mem χ hM hm hst k1, k4, w1, w2⟩⟩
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
end MilnorFibres.FanFactsAllLevels
end
#print axioms MilnorFibres.FanFactsAllLevels.linked_matrices_all
#print axioms MilnorFibres.FanFactsAllLevels.next_complement_all
