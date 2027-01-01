/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.FacetTubes

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps)
attribute [local instance] FUSSLINK.setFin

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable {r : ℕ} {P : Fin r → Set B}
end Defs

section Stmt
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B)
  {r : ℕ} (P : Fin r → Set B) (s' : ∀ c, P c → P c) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
end Stmt
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P)
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
local notation "κκ" => kap χ st m i P s'
local notation "ττ" => tau χ st m i P s'
local notation "χχ" => fun c => pchi χ (P c)
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))
variable {C' : ∀ c, Set (ℤ × P c)}
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))
variable {C' : ∀ c, Set (ℤ × P c)} {y' : ∀ c, ℤ × P c → P c →₀ ℝ} {f' : ∀ c, ℤ → F13.parabolic cs (P c)} {F : ∀ c, Set (Vx (P c))}
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section One
variable {C D D' : Set (ℤ × B)} {A A' A₁ A₂ : Set (Vx B)} {y y' z z' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}
end One
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section Uni
variable {C D : Set (ℤ × B)} {A A' : Set (Vx B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {N : Set (ℤ × B)} {b : ℤ × B}
end Uni

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))
variable {C' : ∀ c, Set (ℤ × P c)} {F : ∀ c, Set (Vx (P c))}

include hM hm hst hP hs hL hva in
/-- **the next flip in the component is the next flip in `W`** -/
theorem nxt_kap (hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) (c : Fin r) {b₁ b₂ : ℤ × P c} (hb : b₁ ∈ C' c) (h : Nxt (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) b₁ b₂) :
    Nxt χ st m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) (κ c b₁) (κ c b₂) := by
  have hCl := cs_cl hM χ hm hst hP hs hL hva hC
  have hbC : κ c b₁ ∈ CStar χ st m i κ C' := Or.inr ⟨c, b₁, hb, rfl⟩
  have pb := h.pl
  have pb2 := h.pl'
  obtain ⟨⟨q, hq, -⟩, -⟩ := PERC.flips hM χ hm hst hCl hbC
  have hLL := PERC.LL_ge hM χ hm
  have hn := nin hM χ hst hCl.1 hbC hq.cl'
  have hN := rem_pc hM χ hst hCl.1 (κ c b₁)
  have hvN : va χ i ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := ⟨Or.inl (SL_refl χ _), fun h' => hva c b₁ pb (SL_symm hM χ hst h')⟩
  have hvq : ¬ SL χ st m (va χ i) q := by rintro ⟨k, rfl⟩; exact hn (hN.sh _ hvN k)
  have mq : q ∈ Add χ st m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) q := Or.inr (SL_refl χ q)
  obtain ⟨d, z, hz, rfl⟩ := (hL.sur q hq.pl' hvq).1 (hq.cl'.1.cp _ (Or.inl hvN) _ mq hvq)
  have hcd : d = c := by
    by_contra hne
    have hzC : z ∈ C' d := cl_mem (hP.irr d) _ (hs d) hm (hC d) hz fun y hy => by
      have py := (hC d).1.pl y hy
      by_cases h1 : SL (pchi χ (P d)) (s' d) m z y
      · exact Or.inl h1
      · refine Or.inr ((hL.cp d z y hz py).1 (hq.cl'.1.cp _ mq _ (Or.inl ⟨Or.inr ⟨d, y, hy, rfl⟩, hL.dis c d b₁ y (Ne.symm hne) pb py⟩) fun h2 => h1 (hL.inj d z y hz py h2)))
    exact hn ⟨Or.inr ⟨d, z, hzC, rfl⟩, hL.dis c d b₁ z (Ne.symm hne) pb hz⟩
  subst hcd
  have hN' := rem_pc (hP.irr d) _ (hs d) (hC d).1 b₁
  -- `z` completes the wall in the component
  have hzc : IsCl (pchi χ (P d)) (s' d) m (Add (pchi χ (P d)) (s' d) m (Rem (pchi χ (P d)) (s' d) m (C' d) b₁) z) := by
    have h1 := cpart_cl hM χ hm hst hP hs hL hva hq.cl' (Or.inl hvN) d
    rwa [cpart_add hM χ hst hP hs hL hva (fun c => (hC c).1) d hb hz, Function.update_self] at h1
  have hpc : IsCl χ st m (Add χ st m (Rem χ st m (CStar χ st m i κ C') (κ d b₁)) (κ d b₂)) := by
    rw [← cs_upd hM χ hm hst hP hs hL hva hC d hb pb2 h.cl']
    refine cs_cl hM χ hm hst hP hs hL hva fun c => ?_
    by_cases hc : c = d
    · subst hc; rw [Function.update_self]; exact h.cl'
    · rw [Function.update_of_ne hc]; exact hC c
  have n2 := nin (hP.irr d) _ (hs d) (hC d).1 hb h.cl'
  have nz := nin (hP.irr d) _ (hs d) (hC d).1 hb hzc
  have l1 := h.lo; have l2 := h.hi; have l3 := hq.lo; have l4 := hq.hi
  have m1 := (hL.mono d b₁ b₂ pb pb2 (flip_nc (hP.irr d) _ hm (hs d) h.cl h.cl' n2)).1 (by omega)
  have m2 := (hL.mono d b₁ z pb hz (flip_nc (hP.irr d) _ hm (hs d) h.cl hzc nz)).2 (by omega)
  have m3 := hL.mono d z b₂ hz pb2 (flip_nc (hP.irr d) _ hm (hs d) hzc h.cl' n2)
  have m4 := hL.mono d b₂ z pb2 hz (flip_nc (hP.irr d) _ hm (hs d) h.cl' hzc nz)
  have e : z = b₂ := by
    rcases lt_or_ge b₂.1 z.1 with h1 | h1
    · have h2 := m4.1 h1
      rcases hq.gap _ (hL.pl d b₂ pb2) hpc (by omega) (by omega) with h3 | h3 <;> rw [h3] at h2 m1 <;> omega
    · rcases h.gap z hz hzc (by omega) h1 with h3 | h3
      · rw [h3] at m2; omega
      · exact h3
  rw [← e]; exact hq
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K
variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))
variable {F : ∀ c, Set (Vx (P c))}

include hM hm hst hP hs hL hva in
/-- a wall of a component gives a wall of `W` -/
theorem wall_fwd (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W) (c : Fin r) {G : Set (Vx (P c))} {v v' : Vx (P c)} {q : Vx (P c) → ℝ} (h : WallF (pchi χ (P c)) (s' c) m (F c) G v v' q) :
    ∃ q', WallF χ st m (Star χ st m i κ τ g F) (Star χ st m i κ τ g (Function.update F c G)) (ph cs i κ τ g c v) (ph cs i κ τ g c v') q' ∧
      (∀ e ∈ F c, e ≠ v → q' (ph cs i κ τ g c e) = q e) ∧ ∀ d, d ≠ c → ∀ e ∈ F d, q' (ph cs i κ τ g d e) = 0 := by
  obtain ⟨C', y', f', y, f, h1, h2, h3, h4⟩ := star_ex hM χ hm hst hP hs hL hva hF g
  obtain ⟨D, D', b₁, b₂, c₀, z, z', u, u', hW⟩ := TUBE.wd_of (hP.irr c) (pchi χ (P c)) hm (hs c) h
  obtain ⟨e0, e1, -⟩ := fct_uniq (hP.irr c) _ hm (hs c) (h1 c) hW.fa
  subst e0
  have hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c) := fun c => (h1 c).clu
  have hb := hW.wc.mem
  have pb := hW.wc.nx.pl
  have pb2 := hW.wc.nx.pl'
  obtain ⟨k1, k2, k3, k4, k5⟩ := TUBE.wc_facts (hP.irr c) _ hm (hs c) hW.wc
  have hNx := nxt_kap hM χ hm hst hP hs hL hva hC c hb hW.wc.nx
  have hbC : κ c b₁ ∈ CStar χ st m i κ C' := Or.inr ⟨c, b₁, hb, rfl⟩
  obtain ⟨c₂, hc₂⟩ := TUBE.wallC_ex hM χ hm hst h2.clu hbC hNx
  obtain ⟨y2, f2, hA2, he⟩ := fct_ex hM χ hm hst hNx.cl' (f (κ c b₁).1) (κ c b₁).1
  obtain ⟨q', hWF, hWD⟩ := TUBE.wd_core hM χ hm hst hc₂ h2 hA2 he
  have hN := rem_pc hM χ hst h2.clu.1 (κ c b₁)
  have hvN : va χ i ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := ⟨Or.inl (SL_refl χ _), fun h' => hva c b₁ pb (SL_symm hM χ hst h')⟩
  have ey : ∀ e ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁), y2 e = y e := fun e he => TUBE.wd_y hM χ hm hst hWD he
  have hvA := (hA2.vec (vt χ st m i g)).2 ⟨va χ i, Or.inl hvN, by rw [ey _ hvN, h3]; rfl⟩
  obtain ⟨F2, hF2, eF⟩ := star_sur hM χ hm hst hP hs hL hva (fac_mem hM χ hm hst hNx.cl' _ _) g hvA
  obtain ⟨C2, w', g', w, g2, j1, j2, j3, j4⟩ := star_ex hM χ hm hst hP hs hL hva hF2 g
  rw [eF] at j2
  obtain ⟨eC, ew, -⟩ := fct_uniq hM χ hm hst hA2 j2
  have eC2 : C2 = Function.update C' c (Add (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) b₂) := by
    rw [← part_cs hM χ hm hst hP hs hL hva (fun c => (j1 c).clu.1), ← eC, cpart_add hM χ hst hP hs hL hva (fun c => (hC c).1) c hb pb2]
  have inN : ∀ d, d ≠ c → ∀ x ∈ C' d, κ d x ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := fun d hd x hx => ⟨Or.inr ⟨d, x, hx, rfl⟩, hL.dis c d b₁ x (Ne.symm hd) pb ((hC d).1.pl x hx)⟩
  have inNc : ∀ x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, κ c x ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := fun x hx =>
    ⟨Or.inr ⟨c, x, hx.1, rfl⟩, fun h' => hx.2 (hL.inj c b₁ x pb ((hC c).1.pl x hx.1) h')⟩
  have key : ∀ d, ∀ x ∈ C' d, κ d x ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) → x ∈ C2 d → w' d x = y' d x := fun d x hx hN hx2 =>
    pv_inj g d x (by rw [← j4 d x hx2, ← h4 d x hx, ← ew _ (Or.inl hN), ey _ hN])
  have hFd : ∀ d, d ≠ c → F2 d = F d := by
    intro d hd
    have e : C2 d = C' d := by rw [eC2, Function.update_of_ne hd]
    have t := j1 d
    rw [e] at t
    exact fct_ext _ t (h1 d) fun a ha => key d a ha (inN d hd a ha) (by rw [e]; exact ha)
  have e : C2 c = D' := by rw [eC2, Function.update_self, hW.wc.eq]
  have t := j1 c
  rw [e] at t
  have mD : ∀ a ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, a ∈ D' := fun a ha => by rw [hW.wc.eq]; exact Or.inl ha
  have rem1 : ∀ a ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, w' c a = z' a := fun a ha => by
    rw [key c a ha.1 (inNc a ha) (by rw [e]; exact mD a ha), TUBE.wd_y (hP.irr c) _ hm (hs c) hW ha, e1 a ha.1]
  have remD : ∀ a ∈ D', ¬ SL (pchi χ (P c)) (s' c) m b₂ a → a ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁ := fun a ha hn => by rw [← k3]; exact ⟨ha, hn⟩
  have rW := wd_rel hM χ hm hst hWD
  have rC := wd_rel (hP.irr c) _ hm (hs c) hW
  have y2b : y2 (κ c b₂) = pv cs i τ g c b₂ (w' c b₂) := by rw [ew _ (Or.inr (SL_refl χ _)), j4 c b₂ (by rw [e]; exact k2)]
  have hFc : F2 c = G := by
    refine same_fct (hP.irr c) _ hm (hs c) hW.fa' t k2 (fun a ha hn => rem1 a (remD a ha hn)) ?_
    have r1 := congrArg (prj cs i g (P c)) rW
    rw [map_add, h4 c b₁ hb, y2b, prj_pv hP hM χ, prj_pv hP hM χ, e1 b₁ hb] at r1
    have r2 : w' c b₂ - z' b₂ = prj cs i g (P c) (∑ e ∈ Wn χ m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) (κ c b₁).1, c₂ e • y e) -
        ∑ e ∈ Wn (pchi χ (P c)) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) b₁.1, c₀ e • z e := by rw [← r1, ← rC]; abel
    have mem1 : ∀ x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, z' x ∈ Submodule.span ℝ {v | ∃ a ∈ D', ¬ SL (pchi χ (P c)) (s' c) m b₂ a ∧ v = z' a} := fun x hx =>
      Submodule.subset_span ⟨x, mD x hx, by rw [← k3] at hx; exact hx.2, rfl⟩
    rw [r2]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
    · rw [map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨⟨l, rfl⟩ | ⟨d, x, hx, rfl⟩, ha2⟩ := ((mem_Wn χ).1 ha).1
      · rw [tw_all hM χ hst h2.clu.1 h2.tw (Or.inl (SL_refl χ _)), h3, sgv_sg, map_smul, prj_om hM χ, smul_zero]; exact Submodule.zero_mem _
      · rw [h4 d x hx]
        by_cases hd : c = d
        · subst hd
          have hx' : x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁ := ⟨hx, fun h' => ha2 ((kap_SL hM χ hst hs hL c pb ((hC c).1.pl x hx)).2 h')⟩
          rw [prj_pv hP hM χ, e1 x hx, ← TUBE.wd_y (hP.irr c) _ hm (hs c) hW hx']; exact mem1 x hx'
        · rw [prj_pv' hP hM χ g hd]; exact Submodule.zero_mem _
    · have hx' := ((mem_Wn _).1 ha).1
      rw [← TUBE.wd_y (hP.irr c) _ hm (hs c) hW hx']; exact mem1 a hx'
  have eU : F2 = Function.update F c G := by
    funext d
    by_cases hd : d = c
    · subst hd; rw [Function.update_self, hFc]
    · rw [Function.update_of_ne hd, hFd d hd]
  have wz : w' c b₂ = z' b₂ := (fct_uniq (hP.irr c) _ hm (hs c) t (by rw [hFc]; exact hW.fa')).2.1 b₂ k2
  have pv1 : ph cs i κ τ g c v = cl χ st m (κ c b₁) (y (κ c b₁)) := by rw [hW.hv, ph_cl χ hL g c pb, h4 c b₁ hb, e1 b₁ hb]
  have pv2 : ph cs i κ τ g c v' = cl χ st m (κ c b₂) (y2 (κ c b₂)) := by rw [hW.hv', ph_cl χ hL g c pb2, y2b, wz]
  refine ⟨q', by rw [pv1, pv2, ← eU, eF]; exact hWF, fun e' he' hne => ?_, fun d hd e' he' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (TUBE.wd_oth (hP.irr c) _ hm (hs c) hW.fa hb e').1 ⟨he', by rw [← hW.hv]; exact hne⟩
    rw [hW.hc x hx, ph_cl χ hL g c ((hC c).1.pl x hx.1), ← e1 x hx.1, ← h4 c x hx.1, hWD.hc _ (inNc x hx)]
    obtain ⟨φ, p1, p2⟩ := dual_ex (hP.irr c) _ hm (hs c) hW.fa hx.1
    obtain ⟨ε, l1, l2⟩ := sum_prj hM χ hm hst hP hs hL hva g hC h2.tw h3 h4 hN (fun _ h => h.1) hc₂.sh c hx.1 (inNc x hx) φ (by rw [e1 x hx.1]; exact p1) (fun a ha hn => by rw [e1 a ha]; exact p2 a ha hn) (κ c b₁).1
    obtain ⟨ε', l1', l2'⟩ := sum_dual (hP.irr c) _ (hs c) (hC c).1 hW.fa.tw (rem_pc (hP.irr c) _ (hs c) (hC c).1 b₁) (fun _ h => h.1) hW.wc.sh hx b₁.1 φ p1 fun a ha hn => p2 a ha.1 hn
    refine pm_eq l1 l1' (hc₂.nn _ (inNc x hx)) (hW.wc.nn x hx) ?_
    rw [← l2, ← l2', ← rW, ← rC, map_add, h4 c b₁ hb, y2b, prj_pv hP hM χ, prj_pv hP hM χ, e1 b₁ hb, wz]
  · obtain ⟨x, hx, rfl⟩ := ((h1 d).vec e').1 he'
    rw [ph_cl χ hL g d ((hC d).1.pl x hx), ← h4 d x hx, hWD.hc _ (inN d hd x hx)]
    obtain ⟨φ, p1, p2⟩ := dual_ex (hP.irr d) _ hm (hs d) (h1 d) hx
    obtain ⟨ε, l1, l2⟩ := sum_prj hM χ hm hst hP hs hL hva g hC h2.tw h3 h4 hN (fun _ h => h.1) hc₂.sh d hx (inN d hd x hx) φ p1 p2 (κ c b₁).1
    rw [← rW, map_add, h4 c b₁ hb, y2b, prj_pv' hP hM χ g hd, prj_pv' hP hM χ g hd, add_zero, map_zero] at l2
    refine (mul_eq_zero.1 l2.symm).resolve_left ?_
    rcases l1 with rfl | rfl <;> norm_num

include hM hm hst hP hs hL hva in
theorem walls : WALLS cs χ st m i P s' κ τ := fun g F hF =>
  ⟨fun c G v v' q h => wall_fwd hM χ hm hst hP hs hL hva hF g c h, fun A' b b' q' h hb => by
    have w1 := TUBE.wall1 hM χ hm hst h
    rcases w1.1 with rfl | ⟨c, v, hv, rfl⟩
    · exact absurd rfl hb
    obtain ⟨C', y', f', h1⟩ := fam_ex hM χ hm hP hs hF
    obtain ⟨x, hx, hvx⟩ := ((h1 c).vec v).1 hv
    obtain ⟨⟨x', hx', -⟩, -⟩ := PERC.flips (hP.irr c) (pchi χ (P c)) hm (hs c) (h1 c).clu hx
    obtain ⟨G, v', q, hG, -⟩ := TUBE.next_ex (hP.irr c) _ hm (hs c) (h1 c) hx hx'
    rw [← hvx] at hG
    obtain ⟨q2, k1, k2, k3⟩ := wall_fwd hM χ hm hst hP hs hL hva hF g c hG
    obtain ⟨u1, u2, u3⟩ := wallF_uniq hM χ hm hst k1 h
    refine ⟨c, G, v, v', wallF_congr (hP.irr c) _ (hs c) hG fun e he hne => ?_, u1, rfl, u2, fun d hd e he => ?_⟩
    · rw [u3 _ (Or.inr ⟨c, e, he, rfl⟩) (ph_dif hM χ hm hst hP hs hL hva hF g hv he fun _ => hne), k2 e he hne]
    · rw [u3 _ (Or.inr ⟨d, e, he, rfl⟩) (ph_dif hM χ hm hst hP hs hL hva hF g hv he fun h => absurd h hd), k3 d hd e he]⟩
end K
end A
end LINKM
end
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false
set_option linter.deprecated false

section

namespace LINKM
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open F1 F16
open _root_.FUSSPL hiding labels
open _root_.VIII11M hiding GK_one G_inv K_inv K_row Rl fcs_vtx p114 sign_law tau tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE (Vx Over WallF)
open _root_.FUSSLINK (em pcs pchi Comps lft tt)
attribute [local instance] FUSSLINK.setFin

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
local notation "V" => (B →₀ ℝ)
local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)
local notation "LL" => Lp χ m
local notation "ω" => TWM.fundW M
local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section Ro
variable {C C' N : Set (ℤ × B)} {A A' : Set (Vx B)} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}
end Ro
end A

theorem unit_linkm : UNIT_LINKM := by
  intro B W _ _ M _ _ cs hM χ m hm st hst
  refine ⟨rot hM χ hm hst, fun i r P hP s' hs => ?_⟩
  have hL := labels hM χ hm hst hP hs
  have hva := kap_va hM χ hm hst hP hs
  exact ⟨_, _, hL, clusters hM χ hm hst hP hs hL hva, facets hM χ hm hst hP hs hL hva, walls hM χ hm hst hP hs hL hva⟩
end LINKM
end
end K1
