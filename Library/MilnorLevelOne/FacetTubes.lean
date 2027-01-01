/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.ClusterPeriods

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

namespace TUBE
open _root_.TUBE hiding percf unitProof_TUBE walls
open Topology Filter
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC

section Defs
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {X : Type}
end Defs

section Conc
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
open F18 F74 CLJUMP CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSTAB hiding walls
end Conc

section Stmt
variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)
end Stmt
end TUBE
end

section

namespace TUBE
open _root_.TUBE hiding percf unitProof_TUBE walls
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C C' : Set (ℤ × B)} {A A' : Set (Vx B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

include hM hst hm in
theorem walls : WALLS cs χ st m := by
  refine ⟨fun A A' v v' c h => wall1 hM χ hm hst h, fun A hA v hv => ?_, fun A A' v v' c h w => wall_W χ h w, fun A A' v v' c C C' h h1 h2 => ?_, fun C C' b b' c₀ h => ⟨fun A hA => ?_, fun A' hA' => ?_⟩⟩
  · obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨b, hb, rfl⟩ := (hF.vec v).1 hv
    obtain ⟨⟨b', h1, -⟩, ⟨b₀, h2, -⟩⟩ := flips hM χ hm hst hF.clu hb
    obtain ⟨A₁, v₁, c₁, h3, -⟩ := next_ex hM χ hm hst hF hb h1
    obtain ⟨A₂, v₂, c₂, h4, -⟩ := prev_ex hM χ hm hst hF hb h2
    exact ⟨⟨A₁, ⟨v₁, c₁, h3⟩, fun D ⟨v', c', h5⟩ => next_uniq hM χ hm hst h3 h5⟩, ⟨A₂, ⟨v₂, c₂, h4⟩, fun D ⟨v', c', h5⟩ => prev_uniq hM χ hm hst h4 h5⟩⟩
  · obtain ⟨D, D', b, b', c₀, y, y', f, f', h⟩ := wd_of hM χ hm hst h
    obtain rfl := over_uniq hM χ hm hst ((over_iff hM χ hm hst).2 ⟨_, _, h.fa⟩) h1
    obtain rfl := over_uniq hM χ hm hst ((over_iff hM χ hm hst).2 ⟨_, _, h.fa'⟩) h2
    exact ⟨b, b', c₀, h.wc⟩
  · obtain ⟨y, f, hF⟩ := (over_iff hM χ hm hst).1 hA
    obtain ⟨y', f', h1, h2⟩ := fct_ex hM χ hm hst (wc_facts hM χ hm hst h).1 (f b.1) b.1
    obtain ⟨c, h3, -⟩ := wd_core hM χ hm hst h hF h1 h2
    exact ⟨_, _, _, c, (over_iff hM χ hm hst).2 ⟨_, _, h1⟩, h3⟩
  · obtain ⟨y', f', hF⟩ := (over_iff hM χ hm hst).1 hA'
    obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst h.clu (f' b.1) b.1
    obtain ⟨c, h3, -⟩ := wd_core hM χ hm hst h h1 hF h2.symm
    exact ⟨_, _, _, c, (over_iff hM χ hm hst).2 ⟨_, _, h1⟩, h3⟩

section Desc
variable {X : Type} {Rot : X → X → Prop} {Tb : ((B → ℂ) → X) → Prop} {K : Set (Set (ℤ × B))} {H : Set (ℤ × B) → (ℤ × B → ℂ) → X} {G : Set (Vx B) → (Vx B → ℂ) → X}
end Desc

include hM hst hm in
theorem percf : PERCF cs χ st m := by
  intro F h1 h2 A hA
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  refine percs_all hM χ hm hst {C | ∀ A, Over χ st m A C → A ∈ F} (fun s J A h => h1 s J A h) (fun C hC a ha b hb a' b' h3 h4 h5 h6 h7 h8 _ _ k1 k2 A hA => ?_) C hF.clu A ((over_iff hM χ hm hst).2 ⟨y, f, hF⟩)
  obtain ⟨y, f, hF⟩ := (over_iff hM χ hm hst).1 hA
  obtain ⟨A₁, v₁, c₁, w1, o1⟩ := next_ex hM χ hm hst hF ha h7
  obtain ⟨A₂, v₂, c₂, w2, o2⟩ := prev_ex hM χ hm hst hF hb h8
  exact h2 C y f A hF a ha b hb h3 h4 h5 h6 A₁ A₂ v₁ v₂ c₁ c₂ w1 w2 (k1 _ o1) (k2 _ o2)

section All
variable {X α : Type} [LinearOrder α] [WellFoundedLT α] {Rot : X → X → Prop} {Tb : ((B → ℂ) → X) → Prop} {o : Set (ℤ × B) → α} {K₀ : Set (Set (ℤ × B))} {H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X}
end All
end A

theorem unitProof_TUBE : UNIT_TUBE := by
  intro B W _ _ _ _ M cs hM χ m hm st hst
  exact ⟨data hM χ hm hst, walls hM χ hm hst, desc hM χ hm hst, percf hM χ hm hst, allf hM χ hm hst, allm hM χ hm hst⟩
end TUBE
end
end K1
