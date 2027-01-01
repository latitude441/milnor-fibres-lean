/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.Imports

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

section

namespace PERC
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_iff p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
end Defs

section Stmt
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)
end Stmt
end PERC
end

section

namespace PERC
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_iff p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C : Set (ℤ × B)}

include hM hm hst in
theorem flips (hC : IsCl χ st m C) {b : ℤ × B} (hb : b ∈ C) : (∃! b', Nxt χ st m (Rem χ st m C b) b b') ∧ ∃! b₀, Nxt χ st m (Rem χ st m C b) b₀ b := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
  have F : ∀ s, b ∈ Wn χ m C s → _ := fun s hs => (unitProof_FIVEFLIPS1 cs hM χ (m + 1) (by omega)).2 st hst (Lf χ st m C s) (lf_cl hM χ hm hst hC s) b
    (((mem_Wn χ).1 (by rw [lf_wn hM χ hm hst hC s]; exact hs)).1)
  constructor
  · have hs : b ∈ Wn χ m C b.1 := (mem_Wn χ).2 ⟨hb, le_rfl, by omega⟩
    obtain ⟨⟨b₁, c, g, h⟩, -, h2⟩ := F b.1 hs
    obtain ⟨h3, h4, h5⟩ := h2 b₁ c g h
    have h6 := nxt_of hM χ hm hst hC hs le_rfl (by have := h.hi; omega) h h3 h4 h5
    refine ⟨b₁, h6, fun y hy => ?_⟩
    have a1 := h6.lo; have a2 := hy.lo
    rcases le_total y.1 b₁.1 with h7 | h7
    · exact (h6.gap y hy.pl' hy.cl' (by omega) h7).resolve_left fun e => by rw [e] at a2; omega
    · exact ((hy.gap b₁ h6.pl' h6.cl' (by omega) h7).resolve_left fun e => by rw [e] at a1; omega).symm
  · have hs : b ∈ Wn χ m C (b.1 - LL + 1) := (mem_Wn χ).2 ⟨hb, by omega, by omega⟩
    obtain ⟨-, ⟨b₀, c, g, h⟩, -⟩ := F _ hs
    -- the clause (i), (ii), (iii) for the previous complement: use it at the cluster of `b₀`
    have hK := lf_cl hM χ hm hst hC (b.1 - LL + 1)
    have hbK : b ∈ Lf χ st m C (b.1 - LL + 1) := ((mem_Wn χ).1 (by rw [lf_wn hM χ hm hst hC]; exact hs)).1
    have h0 := ((cpl_iff hM χ hm1 hst _ _).1 h.cpl).2
    have hn := nin hM χ hst hK.1 hbK h0
    have e : Rem χ st (m + 1) (Add χ st (m + 1) (Rem χ st (m + 1) (Lf χ st m C (b.1 - LL + 1)) b) b₀) b₀ = Rem χ st (m + 1) (Lf χ st m C (b.1 - LL + 1)) b := by
      ext x; constructor
      · rintro ⟨h1 | h1, h2⟩; exacts [h1, absurd h1 h2]
      · refine fun h1 => ⟨Or.inl h1, fun h2 => hn ?_⟩
        obtain ⟨k, rfl⟩ := SL_symm hM χ hst h2
        exact (rem_pc hM χ hst hK.1 b).sh x h1 k
    have h2 := ((unitProof_FIVEFLIPS1 cs hM χ (m + 1) (by omega)).2 st hst _ h0 b₀ (mem_add χ b₀)).2.2 b c g (by rw [e]; exact h)
    rw [e] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    have h6 := nxt_of hM χ hm hst hC hs (by have := h.hi; omega) (by omega) h h3 h4 h5
    refine ⟨b₀, h6, fun y hy => ?_⟩
    have a1 := h6.lo; have a2 := hy.lo
    rcases le_total y.1 b₀.1 with h7 | h7
    · exact ((hy.gap b₀ h6.pl h6.cl h7 (by omega)).resolve_right fun e => by rw [e] at a1; omega).symm
    · exact (h6.gap y hy.pl hy.cl h7 (by omega)).resolve_right fun e => by rw [e] at a2; omega

include hM hm hst in
theorem percs {K : Set (Set (ℤ × B))} (hJ : ∀ s J, Joint χ st m s J ∈ K)
    (hK : ∀ C, IsCl χ st m C → ∀ a ∈ C, ∀ b ∈ C, ∀ a' b', ¬ SL χ st m a b → a.1 + 3 ≤ b.1 → b.1 < a.1 + LL → InWin χ st m C a.1 b.1 →
      Nxt χ st m (Rem χ st m C a) a a' → Nxt χ st m (Rem χ st m C b) b' b → a.1 < a'.1 ∧ a'.1 < b.1 → a.1 < b'.1 ∧ b'.1 < b.1 →
      Add χ st m (Rem χ st m C a) a' ∈ K → Add χ st m (Rem χ st m C b) b' ∈ K → C ∈ K) :
    ∀ (d n : ℕ) (C : Set (ℤ × B)) (s : ℤ), IsCl χ st m C → (d : ℤ) < LL → (∀ x ∈ Wn χ m C s, x.1 ≤ s + d) → en χ m C s (s + d) = n → C ∈ K := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro C s hC hd hw hn
  by_cases h2 : d ≤ 2
  · obtain ⟨J, rfl⟩ := joint_of hM χ hm hst hC (s := s) (inwin_of hM χ hst hC.1 fun x hx => by have := hw x hx; omega)
    exact hJ s J
  by_cases hs : ∃ a ∈ Wn χ m C s, a.1 = s
  swap
  · push Not at hs
    exact ihd (d - 1) (by omega) _ C (s + 1) hC (by omega) (fun x hx => by have := win_shr hM χ hst hC.1 hw hs x hx; omega) rfl
  by_cases he : ∃ b ∈ Wn χ m C s, b.1 = s + d
  swap
  · push Not at he
    exact ihd (d - 1) (by omega) _ C s hC (by omega) (fun x hx => by have h3 := hw x hx; have h4 := he x hx; omega) rfl
  obtain ⟨a, ha, has⟩ := hs
  obtain ⟨b, hb, hbs⟩ := he
  have haC := (mem_Wn χ).1 ha
  have hbC := (mem_Wn χ).1 hb
  obtain ⟨a', h1, -⟩ := (flips hM χ hm hst hC haC.1).1
  obtain ⟨b', h3, -⟩ := (flips hM χ hm hst hC hbC.1).2
  have hin := inwin_of hM χ hst hC.1 hw
  obtain ⟨p1, p2⟩ := lemmaP hM χ hm hst hC (s := s) (e := s + d) (by omega) (by omega) hin
  have q1 := p1 a haC.1 has a' h1
  have q2 := p2 b hbC.1 hbs b' h3
  have go : ∀ c ∈ Wn χ m C s, ∀ q : ℤ × B, (c.1 = s ∨ c.1 = s + d) → s < q.1 ∧ q.1 < s + d → IsCl χ st m (Add χ st m (Rem χ st m C c) q) → Add χ st m (Rem χ st m C c) q ∈ K := by
    intro c hc q hce hq hcl
    refine ihn _ (by rw [← hn]; exact en_lt (st := st) hM χ hc hce hq (by omega)) _ s hcl hd (fun x hx => ?_) rfl
    rw [wn_add hM χ hc ⟨by omega, by omega⟩] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · omega
    · exact hw x (Finset.mem_erase.1 hx).2
  refine hK C hC a haC.1 b hbC.1 a' b' (fun h => ?_) (by omega) (by omega) (by rw [has, hbs]; exact hin) h1 h3 (by rw [has, hbs]; exact q1) (by rw [has, hbs]; exact q2)
    (go a ha a' (Or.inl has) q1 h1.cl') (go b hb b' (Or.inr hbs) q2 h3.cl)
  have := congrArg Prod.fst (win_ne hM χ haC.2 hbC.2 h)
  omega

include hM hm hst in
theorem percs_all : THMPS cs χ st m := by
  intro K hJ hK C hC
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = LL - 1 := ⟨(LL - 1).toNat, by omega⟩
  exact percs hM χ hm hst hJ hK d _ C 0 hC (by omega) (fun x hx => by have := ((mem_Wn χ).1 hx).2.2; omega) rfl

include hM hm hst in
theorem perc_all : THMP cs χ st m := by
  intro K hJ hK
  refine percs_all hM χ hm hst K hJ fun C hC a ha b hb a' b' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_
  refine hK C hC a ha b hb h1 _ h9 _ h10 h5.cl' h6.cl (add_ne hM χ hst hC.1 ha h5.cl' fun h => ?_) (add_ne hM χ hst hC.1 hb h6.cl fun h => ?_) Set.subset_union_left Set.subset_union_left
  · have := congrArg Prod.fst (SL_win hM χ h (by omega) (by omega)); omega
  · have := congrArg Prod.fst (SL_win hM χ h (by omega) (by omega)); omega
end A

/-- **The theorem on the periods along the clusters** -/
theorem unitProof_PERC : UNIT_PERC := by
  intro B W _ _ _ _ M cs hM χ m hm
  classical
  refine ⟨VIII11M.st_ex hM χ, fun st hst => ⟨fun C hC b hb => flips hM χ hm hst hC hb, ⟨joint_cl hM χ hm hst, fun C hC s h => joint_of hM χ hm hst hC h⟩,
    fun C hC s e h1 h2 h3 => lemmaP hM χ hm hst hC h1 h2 h3, percs_all hM χ hm hst, perc_all hM χ hm hst⟩⟩
end PERC
end
end K1
