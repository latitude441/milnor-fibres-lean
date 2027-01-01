/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrevLink
public import Library.MilnorTools.FctFaBridge
public import Library.MilnorTools.CoxLftNegOne
public import Library.MilnorTools.CompatProps
public import Library.MilnorTools.ZpwImageZero
public import Library.MilnorTools.MemFacFalse
public import Library.ParkingComplex.Step60.Main
public import Library.ParkingComplex.Step74.Act
public import Mathlib
public import Library.MilnorTools.ConnectedGraph
public import Library.MilnorTools.PureMinusOne
public import Library.ParkingComplex.Step61.RankApi
public import Library.MilnorTools.FanPerron
public import Library.ParkingComplex.Step75.Basic
public import Library.ParkingComplex.Tool6.Main
public import Library.ParkingComplex.Tool8.Main
public import Library.ParkingComplex.Tool11.Main
public import Library.ParkingComplex.Tool12.Main
public import Library.ParkingComplex.Tool13.Main
public import Library.ParkingComplex.Tool14.Main
public import Library.ParkingComplex.Tool15.Main
public import Library.ParkingComplex.Step2.Main
public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step37.Glue
public import Library.ParkingComplex.Tool22.Main
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step18.RkPiece
public import Library.ParkingComplex.Step39.Basic
public import Library.ParkingComplex.Step56.Base
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step39.Main
public import Library.ParkingComplex.Step56.Rot
public import Library.ParkingComplex.Step59.Basic
public import Library.ParkingComplex.Step13.Main
public import Library.ParkingComplex.Step13.Glue
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt
public import Library.ParkingComplex.Step59.Orb
public import Library.ParkingComplex.Step59.BaseApi
public import Library.ParkingComplex.Step25.Main
public import Mathlib.LinearAlgebra.Trace
public import Library.ParkingComplex.Step59.OppAux
public import Library.ParkingComplex.Tool34.Main
public import Library.ParkingComplex.Step52.Shared
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step1.Sphere
public import Library.ParkingComplex.Step43.Main
public import Library.ParkingComplex.Step7.Main
public import Library.ParkingComplex.Step2.Basic
public import Library.ParkingComplex.Step26.MainOpt
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Matrix.Normed
public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step49.MainOpt
public import Library.ParkingComplex.Step58.Main
public import Library.ParkingComplex.Step53.Shared
public import Library.ParkingComplex.Step53.EmbApi
public import Library.ParkingComplex.Step53.PresApi
public import Library.MilnorBase.RootSystem.Main
public import Library.ParkingComplex.Step79.Base
public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.RootNotBoth
public import Library.MilnorTools.LateNonpos
public import Library.MilnorTools.SameFct

@[expose] public section

/-!
# The flip theorems for every level m ≥ 1

HAND PROOF. The file states the facts on the transition matrices and on flips for all m ≥ 1: `GK_one` (the product G K is the identity), `K_row` (each row of K has one sign), `next_link`, `next_ex`, `flip1` and `flip2`. In each proof the case m = 1 is the theorem of the level-one theory and the case m ≥ 2 is the earlier theorem for these levels. The two final theorems `unitProof_FIVEFLIPS1` and `unitProof_FIVEFLIPS2` also show that the map i ↦ i* of the nodes exists and is unique (`st_ex`). There is no new argument beyond this division into cases.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.ambiguousOpen false

namespace K1

namespace VIII11M

open _root_.VIII11M hiding two_h K_inv G_inv GK_one K_row p114 tb_basis transp sign_law

open F1 F16 FUSSPL

section

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {x z : B → ℤ × B} {G K : ℤ × B → ℤ × B → ℝ}

include hM in
theorem two_h (hm2 : 1 ≤ m) : (χ.order : ℤ) + 2 ≤ LL := by
  have := ord_pos hM χ
  have h : (1 : ℤ) ≤ m := by exact_mod_cast hm2
  unfold Lp; nlinarith

theorem GK_one (hM : IsIrreducible M) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hm2 : 1 ≤ m)
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hG : IsG χ m C D G) (hK : IsK χ m C D K)
    (hx : Enu χ st m C x) (hz : Enu χ st m D z) : Gm χ st m G x z * Km χ st m K x z = 1 := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.GK_one1 hM χ hst hA hA' h hG hK hx hz
  · exact _root_.VIII11M.GK_one χ hM hst h2 hA.clu.1 hA'.clu.1 (lk_ml1 hM χ hm2 hst hA hA' h) hG hK hx hz

theorem K_row (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) {b : ℤ × B} (hb : b ∈ D) :
    (∀ a ∈ Wn χ m C (b.1 - LL + 1), 0 ≤ K b a) ∨ ∀ a ∈ Wn χ m C (b.1 - LL + 1), K b a ≤ 0 := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.K_row1 hM χ hst hA.clu hA'.clu hK hb
  · exact _root_.VIII11M.K_row χ hM h2 hst hA hA' h hK hb

theorem p114 (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : S114 cs χ st m := by
  have hm : 1 ≤ m := by omega
  refine ⟨fun x y => ?_, fun C hC s v => Cs_apply hM χ hC.1.pl s v, fun C hC g s => fac_step hM χ hm hst hC.1 g s, fun p hp => ⟨Th_bij hM χ hm hst hp, Th_fct hM χ hm hst hp, fun v hv => ?_⟩,
    fun x y => ⟨?_, ?_⟩, fun C hC g s => fac_mem hM χ hm hst hC g s, fun A hA => fcs_ex hM χ hm hst hA,
    fun C y f A hA => ⟨fct_mem χ hM hm hst hA, fct_step hM χ hm hst hA, fct_fac hM χ hm hst hA, fun C' y' f' h => fct_uniq hM χ hm hst hA h⟩⟩
  · have := cl_sh hM χ hst (m := m) 1 x y; rwa [mul_one] at this
  · have h1 := (Th_bij hM χ hm hst hp).1 (Finset.mem_coe.2 hv)
    refine ⟨?_, (ze_1 χ h1).symm⟩
    have h2 : (v.root, v.colour) ∈ FUSS.labelsM cs m := by
      exact vert_lab hM χ hm hv
    unfold Th; rw [rv_cl]; unfold rr; dsimp only
    rw [(hp _ h2).2.1]; simp
  · rw [rv_cl]; unfold rr; simp
  · rw [rv_cl]; unfold rr; simp

end

end VIII11M

namespace FIVEFLIPS

open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1 UNIT_FIVEFLIPS2 col_rule flip2 new_wall prev_link prev_one unitProof_FIVEFLIPS2 wall_uniq

open F1 F16 FUSSPL

open _root_.VIII11M hiding two_h K_inv G_inv GK_one K_row p114 tb_basis transp sign_law

section

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "LL" => Lp χ m

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G K : ℤ × B → ℤ × B → ℝ}

variable {b b₀ b₁ : ℤ × B} {c : ℝ} {g : (ℤ × B) →₀ ℝ}

theorem next_link (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hK : IsK χ m C D K) (hb : b ∈ D)
    (hn : IsNext χ st m (Rem χ st m D b) b b₁ c g) (hr : ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ LL - 1 → 0 ≤ K b a) :
    ∃ y₁ f₁ A₁, Fct χ st m (Add χ st m (Rem χ st m D b) b₁) y₁ f₁ A₁ ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ b₁ = (∑ e ∈ g.support, g e • y' e) - y' b ∧
      Linked χ st m A A₁ := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.next_link1 hM χ hst hA hA' h hK hb hn hr
  · exact _root_.FIVEFLIPS.next_link χ hM h2 hst hA hA' h hK hb hn hr

theorem next_ex (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hC : IsCl χ st m C) (hb : b ∈ C) :
    (∃ b₁ c g, IsNext χ st m (Rem χ st m C b) b b₁ c g) ∧ ∃ b₀ c g, IsNext χ st m (Rem χ st m C b) b₀ b c g := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.next_ex1 hM χ hst hC hb
  · exact _root_.FIVEFLIPS.next_ex χ hM h2 hst hC hb

theorem flip1 (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : FLIP1 cs χ st m := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.flip1_1 hM χ hst
  · exact _root_.FIVEFLIPS.flip1 χ hM h2 hst

theorem flip2 (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : FLIP2 cs χ st m := by
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
  · exact LVONEM.flip2_1 hM χ hst
  · exact _root_.FIVEFLIPS.flip2 χ hM h2 hst

end

def UNIT_FIVEFLIPS1 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → FLIP1 cs χ st m

theorem unitProof_FIVEFLIPS1 : UNIT_FIVEFLIPS1 := by
  intro B W _ _ _ _ M cs hM χ m hm2
  exact ⟨VIII11M.st_ex hM χ, fun st hst => flip1 χ hM hm2 hst⟩

def UNIT_FIVEFLIPS2 : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    (∃! st : B → B, ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → FLIP2 cs χ st m

theorem unitProof_FIVEFLIPS2 : UNIT_FIVEFLIPS2 := by
  intro B W _ _ _ _ M cs hM χ m hm2
  exact ⟨VIII11M.st_ex hM χ, fun st hst => flip2 χ hM hm2 hst⟩

end FIVEFLIPS

end K1
