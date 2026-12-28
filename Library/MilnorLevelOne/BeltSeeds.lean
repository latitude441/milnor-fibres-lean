/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevelOne.VertexLabels
import Library.MilnorLevelOne.ScaledSections
import Library.MilnorLevelOne.BeltSections

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

section Part_SDA
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.OBEDGE (tube)
open _root_.VROT (lam)
open _root_.RSTART (kap)
open _root_.JOINM (LO Fr1)
open _root_.CLBASE (Sp)

section G
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j)
include hm hM hω hq hc
end G
end SEEDU
end Part_SDA

section Part_SDB
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh)
attribute [local instance] FUSSLINK.setFin

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDB

section Part_SDC
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh)
attribute [local instance] FUSSLINK.setFin

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDC

section Part_SDD
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
attribute [local instance] FUSSLINK.setFin

section G
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
end G

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDD

section Part_SDE
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDE

section Part_SDF
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDF

section Part_SDG
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
open _root_.RSTART (Good UNIT_END UNIT_KAP DV BD bs ang)

section Gd
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
end Gd

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
variable {st : B → B} {s' : ∀ a, P a → P a} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)} {Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))} {z : B → ℂ} {p : ∀ a, (B → ℂ) → P a → ℂ}
  {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {d : B → B → ℝ} {x : (B → ℝ) × ℂ → Reg cs} {Hb' : ∀ a, Set (ℤ × P a) → (ℤ × P a → ℂ) → Orb (pcs cs (P a))} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ} {d' : ∀ a, P a → P a → ℝ}
  {x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))} {C : ℂ} {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDG

section Part_SDH
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin
open _root_.CLMAXI (rv rv_emb ev_iff)

section Q
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable (hm : 1 ≤ m) (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j) {E : B → ℂ} (hE : ∀ l, E l ≠ 0)
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {f : (B → ℂ) → Orb cs} (hf : ∀ w ∈ ODDEND.RP B, RAYM.Flm cs χ m R f w)
include hm hM hω hq hc hE
include hf
end Q
end SEEDU
end Part_SDH

section Part_SDI
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V
end SEEDU
end Part_SDI

section Part_SDJ
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.CLMAXI (rv rv_emb ev_iff)
open _root_.PERC (Joint jp)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Lab)
open K1.VTX (tt)
open _root_.VTX (US fp URg)
open _root_.FUSSPL (IsPl Fw lv shk)
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section F
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

/-- **THE FLAT COORDINATES AT THE FACET OF THE HUB ARE `E_l c_l q_l`** near a point of the belt (one irreducible group) -/
theorem fl_near (hm2 : 1 ≤ m) (hM : IsIrreducible M) (hst : ODDPLAN.IsSt cs χ st) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {q : B → (B → ℂ) → ℂ} (hq : IsEdgeBasism cs χ m ω q) {c : B → ℝ} (hc : ∀ j, 0 < c j)
    {x : (B → ℝ) × ℂ → Reg cs} (hx : LO cs χ m (FamS χ) (Orth B ×ˢ Strip m) x) {σ : ℂ} (hσ : σ ∈ Strip m) {Φ : VC cs ≃ₜ VC cs} {J : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {xl : B → ℤ × B} (hA : Fct χ st m J y f A) (hE : Enu χ st m J xl)
    (flat : ∀ v ∈ Orth B, FlatCo cs χ st m J y A xl (Φ (x (v, σ)).1) fun l => (v l : ℂ))
    (per : ∀ e : Reg cs, (∃ w, FlatCo cs χ st m J y A xl (Φ e.1) w) → ∃ g, IsFramem cs χ m g e ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ w, FlatCo cs χ st m J y A xl (Φ e'.1) w → w = g (vc cs e'.1))
    {V : B → ℝ} (hV : V ∈ Orth B) (ht : vc cs (x (V, σ)).1 ∈ tube M) (hv : ∀ᶠ v in 𝓝 V, cq c q (vc cs (x (v, σ)).1) = FamS χ (v, σ)) :
    ∀ᶠ y₁ in 𝓝 (vc cs (x (V, σ)).1), ∃ w, FlatCo cs χ st m J y A xl (Φ ((vcH cs).symm y₁)) w ∧ (∀ l, 0 < (w l).re) ∧ ∀ l, w l = EE χ σ l * cq c q y₁ l := by
  have hm : 1 ≤ m := by omega
  have oS : IsOpen (Orth B ×ˢ Strip m) := RSTART.orth_open.prod (RSTART.strip_open m)
  have ax : ContinuousAt x (V, σ) := hx.at oS ⟨hV, hσ⟩
  have cp : ContinuousAt (fun v : B → ℝ => (v, σ)) V := by fun_prop
  have ax' : ContinuousAt (fun v : B → ℝ => x (v, σ)) V := ContinuousAt.comp (g := x) (f := fun v : B → ℝ => (v, σ)) ax cp
  obtain ⟨g, g1, g2⟩ := per (x (V, σ)) ⟨_, flat V hV⟩
  have h1 : ∀ᶠ v : B → ℝ in 𝓝 V, g (vc cs (x (v, σ)).1) = fun l => (v l : ℂ) := by
    filter_upwards [ax'.eventually g2, RSTART.orth_open.mem_nhds hV] with v a b
    exact (a _ (flat v b)).symm
  have gv : ∀ᶠ v in 𝓝 V, GG (EE χ σ) c q (vc cs (x (v, σ)).1) = fun l => (v l : ℂ) := by
    filter_upwards [hv] with v h
    funext l; unfold GG; rw [h]; exact EE_fam σ v l
  have sp : Sp (fun v : B → ℝ => fun l => (v l : ℂ)) V := by
    have := ENDSEC.sp_diag χ (D := fun _ : B => 1) (fun _ => one_ne_zero) V
    simpa using this
  have h2 := JOINM.fr_uniq (x := fun v : B → ℝ => x (v, σ)) (q := fun v : B → ℝ => fun l => (v l : ℂ)) (p := V) hM ax' sp ⟨g1, h1⟩ ⟨GG_frame hm hM hω hq hc (EE_ne (χ := χ) σ) ht, gv⟩
  have h3 := LIFTM.star_near hM χ hst hm2 hA hE (flat V hV) fun l => by rw [Complex.ofReal_re]; exact hV l
  have h4 : ∀ᶠ e' : Reg cs in 𝓝 (x (V, σ)), ∃ w', FlatCo cs χ st m J y A xl (Φ e'.1) w' ∧ ∀ l, 0 < (w' l).re := (Φ.continuous.comp continuous_subtype_val).continuousAt.eventually h3
  have h5 : ∀ᶠ e' : Reg cs in 𝓝 (x (V, σ)), g (rv cs e') = GG (EE χ σ) c q (rv cs e') := (ev_iff (p := fun z => g z = GG (EE χ σ) c q z)).2 h2
  refine (ev_iff (p := fun y₁ => ∃ w, FlatCo cs χ st m J y A xl (Φ ((vcH cs).symm y₁)) w ∧ (∀ l, 0 < (w l).re) ∧ ∀ l, w l = EE χ σ l * cq c q y₁ l)).1 ?_
  filter_upwards [h4, h5, g2] with e' ⟨w, a1, a2⟩ a3 a4
  refine ⟨w, by rw [show (vcH cs).symm (rv cs e') = e'.1 from VTX.symm_vc _]; exact a1, a2, fun l => ?_⟩
  rw [a4 w a1]; exact congrFun a3 l
end F

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {ω : B → B →₀ ℝ} {q : B → (B → ℂ) → ℂ} {c : B → ℝ} {ω' : ∀ a, P a → P a →₀ ℝ} {q' : ∀ a, P a → (P a → ℂ) → ℂ} {c' : ∀ a, P a → ℝ}
  {t₀ : Fin r → ℝ} {p₀ : ∀ a, (B → ℂ) → P a → ℂ}
end V

section Z
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B} {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

/-- `Φ(0) = 0` -/
theorem fp_zero (hP : Comps M {i} P) (hm2 : 1 ≤ m) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hS : VTX.Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) :
    fp cs Φ 0 = 0 := by
  have h1 : Tendsto (fun s : ℝ => fp cs Φ (TAUG.pw χ m P u s)) atBot (𝓝 (fp cs Φ 0)) := ((REGKSEAM.fp_cont hP).tendsto 0).comp (TAUG.pwL u)
  have h2 : Tendsto (fun s : ℝ => fp cs Φ (TAUG.pw χ m P u s)) atBot (𝓝 ((0 : ℝ) • fp cs Φ u)) := by
    refine (Real.tendsto_exp_atBot.smul_const (fp cs Φ u)).congr fun s => ?_
    exact (TAUG.pwF hP hm2 hs hS hur s).symm
  rw [zero_smul] at h2
  exact tendsto_nhds_unique h1 h2

/-- `t_A(Φ(u)) → 0` for `u → 0` -/
theorem tt_lim (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 1 ≤ m) (hst : ODDPLAN.IsSt cs χ st) (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ} (hF : LINKM.FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
    {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hS : VTX.Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) :
    Tendsto (fun u => tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u)) (𝓝 0) (𝓝 0) := by
  obtain ⟨-, -, -, -, h1, -⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
  obtain ⟨h2, h3⟩ := h1 A
  have h4 : Tendsto (fun u => tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u)) (𝓝 0) (𝓝 (tt hM χ hm2 hst hP hs κ τ A (fp cs Φ 0))) := (h2.comp (REGKSEAM.fp_cont hP)).tendsto 0
  rw [fp_zero hP hm2 hs hS hur] at h4
  rw [show tt hM χ hm2 hst hP hs κ τ A 0 = 0 from h3] at h4
  exact h4
end Z
end SEEDU
end Part_SDJ

section Part_SDK
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEEDU
open _root_.SEEDU hiding fl_near fp_zero seed_core tt_lim unitProof_SEED
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART CLFOLDOPP
open _root_.VIII10A hiding GG
open _root_.CLHALF hiding path
open _root_.SOLM (IsSolm)
open _root_.ORTHM (IsEdgeBasism IsFramem)
open _root_.CLORTH (PP)
open _root_.OBEDGE (tube)
open _root_.VROT (lam turn)
open _root_.RSTART (kap SecA KK ctr sgc)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.VEDGE (Dat Sec SecO IsLoc)
open _root_.CLSOL (RR)
open _root_.OBEDGE (re2c prR oCh cCh pr_re2c)
open _root_.ODDPLAN (Orth Strip FamS)
open _root_.JOINM (LO)
open _root_.CLBASE (Sp)
attribute [local instance] FUSSLINK.setFin
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.CLMAXI (rv rv_emb ev_iff)
open _root_.PERC (Joint jp)
open _root_.HOLM (FlatCo)
open _root_.TUBE (Lab)
open K1.VTX (tt)
open _root_.VTX (US fp URg)
open _root_.FUSSPL (IsPl Fw lv shk)
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
open K1.RSTART (IsG0 UNIT_SEED UNIT_LAB2)
open _root_.RSTART (Good UNIT_END UNIT_KAP DV BD bs ang UU HUB)
open _root_.VTX hiding AtL IxM KM PcM PcM_closed PcM_cov QA_aff QM RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_SC UNIT_TAUK cM chartM chart_one coM datM datX fan_chart fp_ub goal_odd_of_units lnk_F mirM rM small st_closed stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_EXT_of_SC unitProof_FEQ vertexP_of_units
open K1.VTX

section V
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
end V

/-- **The seed** from END, KAP, LAB2 and XI -/
theorem seed_core (hE : UNIT_END) (hK : UNIT_KAP) (hL2 : UNIT_LAB2) (hX : RSTART.UNIT_XI) : UNIT_SEED := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ k hk0
  obtain ⟨O, hO, hform⟩ := hk0
  have hm1 : 1 ≤ m := hm.pos
  have VH := vv_of D
  have hω := D.bd.wt
  have hq := D.bd.edge
  have hK0 := RSTART.KK_pos m
  -- the hub with the standard enumeration
  have hJE : Enu χ st m (Joint χ st m (bs (χ.colour i)) ∅) (jp χ (bs (χ.colour i)) ∅) := ODDEND.jp_enu hM χ hm1 hst _ _
  have hJi : jp χ (bs (χ.colour i)) ∅ i = LINKM.va χ i := by
    cases hc : χ.colour i
    · rw [RSTART.jp_f (χ := χ) _ hc]; unfold LINKM.va; simp [hc]
    · rw [RSTART.jp_t (χ := χ) _ hc]; unfold LINKM.va; simp [hc]
  have U' : HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A (jp χ (bs (χ.colour i)) ∅) i := ⟨U.fct', U.flat, U.star, U.fct, hJE, U.vec, hJi⟩
  have hLAB := hL2 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A _ i U'
  have hXI := hX B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ
  -- the good points
  choose v hv hgn using fun a => ex_good hE (hP.irr a) hm (hs a) (hS.real a) (D.bd' a)
  have hg : ∀ a (φ : ℝ), 0 ≤ φ → φ ≤ mx (pchi χ (P a)) m (χ.colour i) → Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) φ (q' a) (c' a) (x' a) (v a) := fun a => (hgn a).self_of_nhds
  have hvs : ∀ ρ a, vs χ m v ρ a ∈ Orth (P a) := fun ρ a l => mul_pos (Real.exp_pos _) (hv a l)
  have hgs : ∀ ρ a, ∀ᶠ w in 𝓝 (vs χ m v ρ a), ∀ φ : ℝ, 0 ≤ φ → φ ≤ mx (pchi χ (P a)) m (χ.colour i) → Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) φ (q' a) (c' a) (x' a) w := fun ρ a => good_smul (hP.irr a) hm1 (D.bd' a) (hgn a) _
  have hang : ∀ a, 0 ≤ ang χ m i (P a) ∧ ang χ m i (P a) ≤ mx (pchi χ (P a)) m (χ.colour i) := fun a => by
    have h1 : kap (pchi χ (P a)) m ≤ kap χ m := by
      have h2 : ((pchi χ (P a)).order : ℝ) ≤ χ.order := by exact_mod_cast hK B W M cs hM χ i r P hP a
      unfold RSTART.kap
      have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
    have k1 := kap_pos (pchi χ (P a)) m
    have k2 := kap_pos χ m
    have p0 := Real.pi_pos
    unfold RSTART.ang mx; split_ifs
    · have h3 : 1 / kap χ m ≤ 1 / kap (pchi χ (P a)) m := one_div_le_one_div_of_le k1 h1
      have h4 : 0 ≤ Real.pi * m / 2 := by positivity
      refine ⟨mul_nonneg h4 (by linarith), ?_⟩
      rw [div_eq_mul_one_div (Real.pi * m / 2) (kap (pchi χ (P a)) m)]
      exact mul_le_mul_of_nonneg_left (by have := (one_div_pos.2 k2).le; linarith) h4
    · exact ⟨le_rfl, le_rfl⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set b := χ.colour i with hbd
  set u₀ : US P := UU (cs := cs) m b x' v 1 with hu₀
  have hu0r : URg cs u₀ := SECTU.uu_reg m b x' v 1
  have hUs : ∀ {ρ : ℝ}, 0 < ρ → ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → UU (cs := cs) m b x' (vs χ m v ρ) s = (ρ : ℂ) • UU (cs := cs) m b x' v s := fun h1 _ h2 => UU_scale (st := st) hP hm1 D.bd' hv h1 h2
  have hσ : ((1 : ℝ) : ℂ) * sgc m b = sgc m b := by rw [Complex.ofReal_one, one_mul]
  -- the limits
  have lu : Tendsto (fun ρ : ℝ => ((ρ : ℝ) : ℂ) • u₀) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ρ : ℝ => ((ρ : ℝ) : ℂ) • u₀) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • u₀)) := (by fun_prop : Continuous fun ρ : ℝ => ((ρ : ℝ) : ℂ) • u₀).tendsto 0
    rw [Complex.ofReal_zero, zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
  have cξ : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have lξ : Tendsto (fun ρ : ℝ => ξ (((ρ : ℝ) : ℂ) • u₀)) (𝓝[>] 0) (𝓝 z) := cξ.comp lu
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hsec : ∀ ρ : ℝ, 0 < ρ → ∀ a, (((ρ : ℝ) : ℂ) • u₀) a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) ∧ Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) • (((ρ : ℝ) : ℂ) • u₀) a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) := fun ρ ρ0 a => by
    rw [hu₀, ← hUs ρ0 i1]
    obtain ⟨h1, h2, -⟩ := ((hgs ρ a).self_of_nhds _ (hang a).1 (hang a).2).2 1 i1
    exact ⟨h1, h2⟩
  have hT : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ξ (((ρ : ℝ) : ℂ) • u₀) ∈ tube M := by
    filter_upwards [lu.eventually hXI, hpos] with ρ h1 h2 using (h1 (hsec ρ h2)).1
  have g0E : ∀ y, RSTART.g0 m b (c i) (q i) y = GG (EE χ (sgc m b)) c q y i := fun y => by
    unfold RSTART.g0 GG EE cq
    cases hc : χ.colour i
    · have : b = false := by rw [hbd, hc]
      rw [this]; simp [RSTART.ctr]
    · have : b = true := by rw [hbd, hc]
      rw [this]; simp [RSTART.ctr, RSTART.sgc]
  have g0val : Tendsto (RSTART.g0 m b (c i) (q i)) (𝓝[tube M] z) (𝓝 1) := by
    have h1 := D.val.const_mul (Complex.exp (-RSTART.ctr m b))
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero] at h1; exact h1
  have g0ξ : Tendsto (fun ρ : ℝ => RSTART.g0 m b (c i) (q i) (ξ (((ρ : ℝ) : ℂ) • u₀))) (𝓝[>] 0) (𝓝 1) := g0val.comp (tendsto_nhdsWithin_iff.2 ⟨lξ, hT⟩)
  have hfm : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ u' in 𝓝 (((ρ : ℝ) : ℂ) • u₀), k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = RSTART.g0 m b (c i) (q i) (ξ u') := by
    filter_upwards [UU_small (cs := cs) (fun a => (D.bd' a).lift.1) hv b hO, hpos] with ρ h1 h2
    have h3 := hform (vs χ m v ρ) (fun a => (hgs ρ a).self_of_nhds _ (hang a).1 (hang a).2) fun s hs => by rw [hUs h2 hs]; exact h1 s hs
    rw [hUs h2 i1] at h3; exact h3
  refine ⟨⟨u₀, fun s h1 _ => SECTU.urg_smul hu0r (Complex.ofReal_ne_zero.2 h1.ne'), ?_⟩, fun N hN => ?_⟩
  · have h1 := ((Complex.continuous_ofReal.tendsto 0).comp ((tt_lim hM χ hm2 hst hP hs hF hW hS hu0r A).comp lu)).const_mul Complex.I
    have h2 := g0ξ.sub h1
    rw [Complex.ofReal_zero, mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hfm] with ρ h3
    rw [← h3.self_of_nhds]; simp only [Function.comp]; ring
  -- THE SEED
  · have hE0 := EE_ne (χ := χ) (sgc m b)
    have hC' : C = ((-Real.log (c i) : ℝ) : ℂ) + ctr m b := D.hC
    have hDC : Ds cs (c i) m b 1 = -C := by unfold Ds; rw [hC']; push_cast; ring
    let w₀ : ∀ a, P a → ℂ := fun a => lam (pchi χ (P a)) m (-C) • u₀ a
    have hu0t : ∀ a, u₀ a ∈ tube (F13.restrictMatrix M (P a)) := fun a l => (((hg a 0 le_rfl (mx_nn _ _ _)).2 1 i1).1 l).1
    have hw₀ : ∀ a, w₀ a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) := fun a => by
      obtain ⟨t', t0, ht⟩ := lam_dir (pchi χ (P a)) cs (c i) m b 1
      rw [hDC, one_mul] at ht
      obtain ⟨-, h2, -⟩ := (hg a _ (mx_nn (pchi χ (P a)) m b) le_rfl).2 1 i1
      show lam (pchi χ (P a)) m (-C) • u₀ a ∈ _
      rw [ht, mul_smul]; exact RSTART.secA_smul t0 h2
    let As : ∀ a, Set (P a → ℂ) := fun a => {w | lam (pchi χ (P a)) m C • w ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, 0 < (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l (lam (pchi χ (P a)) m C • w))).re}
    have hAs : ∀ a, As a ∈ 𝓝 (w₀ a) := fun a => by
      have e1 : lam (pchi χ (P a)) m C • w₀ a = u₀ a := VROT.lam_c _ _
      have c1 : ContinuousAt (fun w : P a → ℂ => lam (pchi χ (P a)) m C • w) (w₀ a) := (continuous_const_smul _).continuousAt
      have c2 : ∀ᶠ w in 𝓝 (u₀ a), w ∈ tube (F13.restrictMatrix M (P a)) ∧ ∀ l : P a, 0 < (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l w)).re := by
        refine Filter.Eventually.and (tube_open.mem_nhds (hu0t a)) (eventually_all.2 fun l => ?_)
        have h1 : ContinuousAt (fun w => (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l w)).re) (u₀ a) := Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (continuousAt_const.mul (((D.bd' a).edge.1 l).1 _ (hu0t a)).1.continuousAt))
        refine h1.eventually (lt_mem_nhds ?_)
        have h2 := ((hg a 0 le_rfl (mx_nn _ _ _)).2 1 i1).2.2 l
        show 0 < (EE χ (sgc m b) l.1 * ((c' a l : ℂ) * q' a l (vc (pcs cs (P a)) (x' a (v a, ((1 : ℝ) : ℂ) * sgc m b)).1))).re
        rw [h2, hσ]
        have h3 : EE χ (sgc m b) l.1 * FamS (pchi χ (P a)) (v a, sgc m b) l = (v a l : ℂ) := EE_fam (χ := pchi χ (P a)) (sgc m b) (v a) l
        rw [h3, Complex.ofReal_re]; exact hv a l
      have c3 := c1.tendsto
      rw [e1] at c3
      exact c3.eventually c2
    obtain ⟨ε₁, e1, hseg⟩ := seg_fib VH hK0.le hw₀ hAs
    -- the conditions near `ω_i`
    have hzl : Tendsto (fun η : B → ℂ => lam χ m C • η) (𝓝 (cv (ω i))) (𝓝 z) := by rw [D.hz]; exact (continuous_const_smul _).tendsto _
    have n1 : ∀ᶠ Y in 𝓝 z, Y ∈ tube M → 0 < (GG (EE χ (sgc m b)) c q Y i).re := by
      have h1 : ∀ᶠ Y in 𝓝[tube M] z, 0 < (RSTART.g0 m b (c i) (q i) Y).re := (Complex.continuous_re.continuousAt.tendsto.comp g0val).eventually (lt_mem_nhds (by simp))
      filter_upwards [eventually_nhdsWithin_iff.1 h1] with Y h2 h3
      rw [← g0E]; exact h2 h3
    have n2 := SECTU.tube_of D.dat D.hp D.hC D.hz hK0.le
    have n3 : ∀ᶠ Y in 𝓝 z, ∀ a, AnalyticAt ℂ (p a) Y := eventually_all.2 fun a => (hLo.loc a).an.eventually_analyticAt
    obtain ⟨ε₂, e2, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hzl.eventually (n1.and (n2.and n3))).and (VH.fr (KK m + 2)))
    have lη : Tendsto (fun ρ : ℝ => lam χ m (-C) • ξ (((ρ : ℝ) : ℂ) • u₀)) (𝓝[>] 0) (𝓝 (cv (ω i))) := by
      have h1 := lξ.const_smul (lam χ m (-C))
      rwa [D.hz, VROT.lam_c'] at h1
    -- the choice of `ρ`
    have r1 := path hK D hv hg (lt_min e1 e2)
    have r2 := lη.eventually (Metric.ball_mem_nhds _ (lt_min e1 e2))
    have r3 := lu.eventually hN
    have r4 := lu.eventually hξ.sec
    obtain ⟨ρ, ρ0, q1, q2, q3, q4, q5, q6⟩ := (hpos.and (r1.and (r2.and (r3.and (r4.and (hT.and hfm)))))).exists
    set u : US P := ((ρ : ℝ) : ℂ) • u₀ with hu
    have huU : ∀ a, u a = vc (pcs cs (P a)) (x' a (vs χ m v ρ a, sgc m b)).1 := fun a => by
      have h1 := congrFun (hUs ρ0 i1) a
      rw [hu, hu₀, ← h1]; show vc (pcs cs (P a)) (x' a (vs χ m v ρ a, ((1 : ℝ) : ℂ) * sgc m b)).1 = _; rw [hσ]
    obtain ⟨V, hVi, hVa⟩ := glue hP (vs χ m v ρ)
    have hV : V ∈ Orth B := glue_orth hP (hvs ρ) hVi hVa
    obtain ⟨s1, s2, s3⟩ := q1 V hVi hVa 1 i1
    rw [hσ] at s3
    set X₁ := vc cs (x (V, sgc m b)).1 with hX₁
    set η₁ := Yp χ m i c x V 1 with hη₁
    have hη1 : η₁ = lam χ m (-C) • X₁ := by rw [hη₁]; unfold Yp; rw [← hbd, hDC, hσ]
    have hXη : X₁ = lam χ m C • η₁ := by rw [hη1, VROT.lam_c]
    set X₂ := ξ u with hX₂
    set η₂ := lam χ m (-C) • X₂ with hη₂
    have hXη2 : X₂ = lam χ m C • η₂ := by rw [hη₂, VROT.lam_c]
    have s1' := lt_min_iff.1 s1
    have q2' := lt_min_iff.1 (mem_ball_iff_norm.1 q2)
    have pp : ∀ a η, p a (lam χ m C • η) = lam (pchi χ (P a)) m C • p₀ a η := fun a η => by
      rw [D.hp]; show lam (pchi χ (P a)) m C • p₀ a (lam χ m (-C) • lam χ m C • η) = _; rw [VROT.lam_c']
    have t1 : ∀ a, p₀ a η₁ = ((ρ : ℝ) : ℂ) • w₀ a := fun a => by
      rw [s2 a]; unfold Wp
      have h1 : (fun l : P a => V l.1) = vs χ m v ρ a := funext (hVa a)
      rw [h1, ← hbd, hDC, hσ, ← huU a, hu]; show lam (pchi χ (P a)) m (-C) • ((ρ : ℝ) : ℂ) • u₀ a = ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m (-C) • u₀ a; exact smul_comm _ _ _
    have t2 : ∀ a, p₀ a η₂ = ((ρ : ℝ) : ℂ) • w₀ a := fun a => by
      have h1 := q4 a
      rw [hXη2, pp a] at h1
      have h2 := congrArg (fun w => lam (pchi χ (P a)) m (-C) • w) h1
      rw [VROT.lam_c'] at h2
      rw [h2, hu]; show lam (pchi χ (P a)) m (-C) • ((ρ : ℝ) : ℂ) • u₀ a = ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m (-C) • u₀ a; exact smul_comm _ _ _
    have hseg' := hseg ρ ρ0 η₁ η₂ s1'.1 q2'.1 t1 t2
    have px1 : ∀ a, p a X₁ = u a := fun a => by
      rw [hXη, pp a, t1 a, smul_comm]; show ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m C • lam (pchi χ (P a)) m (-C) • u₀ a = _; rw [VROT.lam_c]; rfl
    have hX1t : X₁ ∈ tube M := by
      have h1 := ((hb η₁ (mem_ball_iff_norm.2 s1'.2)).1).2.1
      rw [← hXη] at h1
      refine h1 fun a l => ?_
      have h2 := (hsec ρ ρ0 a).2 l
      rw [px1 a]; rw [map_smul, smul_eq_mul] at h2; exact h2
    -- the segment
    have hin : ∀ η ∈ segment ℝ η₁ η₂, η ∈ Metric.ball (cv (ω i) : B → ℂ) ε₂ := fun η hη => (convex_ball _ _).segment_subset (mem_ball_iff_norm.2 s1'.2) (mem_ball_iff_norm.2 q2'.2) hη
    have hsc : ∀ {η : B → ℂ}, η ∈ Sec M i (KK m + 1) → η ∈ SecO M i (KK m + 2) := fun h l hl => ⟨(h l hl).1, by have h1 := (h l hl).1; have h2 := (h l hl).2; nlinarith⟩
    have hvalY : ∀ η ∈ segment ℝ η₁ η₂, lam χ m C • η ∈ tube M → ∀ a (l : P a), 0 < (GG (EE χ (sgc m b)) c q (lam χ m C • η) l.1).re := fun η hη ht a l => by
      obtain ⟨h1, h2⟩ := hseg' η hη
      obtain ⟨w, hw, h3⟩ := h2 a
      obtain ⟨h4, h5⟩ := (hb η (hin η hη)).2 (VEDGE.secO_sec (hsc h1))
      obtain ⟨h6, h7⟩ := h5 a
      have h8 : lam (pchi χ (P a)) m C • p₀ a η = ((ρ : ℝ) : ℂ) • lam (pchi χ (P a)) m C • w := by rw [h3]; exact smul_comm _ _ _
      have h9 := tw_val VH hC' h4 ht a h6 (by rw [h8]; exact tube_smul hw.1 ρ0) l (h7 l)
      have h10 := hom_pos (fun z hz => ((D.bd' a).edge.1 l).1 z hz) ρ0 hw.1
      show 0 < (EE χ (sgc m b) l.1 * ((c l.1 : ℂ) * q l.1 (lam χ m C • η))).re
      rw [h9, h8, h10, mul_left_comm (c' a l : ℂ), mul_left_comm, Complex.re_ofReal_mul]
      exact mul_pos (Real.exp_pos _) (hw.2 l)
    have hsegY : ∀ Y ∈ segment ℝ X₁ X₂, Y ∈ tube M ∧ GG (EE χ (sgc m b)) c q Y ∈ ODDEND.RP B := fun Y hY => by
      have hYt : Y ∈ tube M := OBEDGE.convex_tube.segment_subset hX1t q5 hY
      obtain ⟨s, s'', a1, a2, a3, rfl⟩ := hY
      have e : s • X₁ + s'' • X₂ = lam χ m C • (s • η₁ + s'' • η₂) := by
        rw [smul_add, smul_comm (lam χ m C) s, smul_comm (lam χ m C) s'', ← hXη, ← hXη2]
      have hη : s • η₁ + s'' • η₂ ∈ segment ℝ η₁ η₂ := ⟨s, s'', a1, a2, a3, rfl⟩
      refine ⟨hYt, fun l => ?_⟩
      rw [e] at hYt ⊢
      by_cases hl : l = i
      · rw [hl]; exact (hb _ (hin _ hη)).1.1 hYt
      · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
        exact hvalY _ hη hYt a ⟨l, ha⟩
    -- the belt map
    obtain ⟨ff, hff, hbelt⟩ := H.tube (bs b)
    have hfx : ∀ v ∈ Orth B, ff (fun l => (v l : ℂ)) = oc cs (x (v, sgc m b)) := fun v hv => by
      obtain ⟨w, w1, w2, w3⟩ := LIFTM.lab_of hM χ hst (PERC.joint_cl hM χ hm1 hst (bs b) ∅) hJE fun l => (v l : ℂ)
      have h1 := hbelt w w1 fun a ha => by
        obtain ⟨l, hl⟩ := w3 a ha
        rw [hl, Complex.ofReal_re]; exact hv l
      have h2 : (fun l => w (jp χ (bs b) ∅ l)) = fun l => (v l : ℂ) := funext w2
      rw [h2] at h1
      rw [← h1]
      refine D.bd.anc v hv w w1 (fun j hj => ?_) fun j hj => ?_
      · have := w2 j; rwa [RSTART.jp_f (χ := χ) _ hj] at this
      · have := w2 j; rwa [RSTART.jp_t (χ := χ) _ hj] at this
    have hσs : sgc m b ∈ Strip m := by have := sgc_strip m b i1; rwa [hσ] at this
    have Q1 : Ql cs ff (EE χ (sgc m b)) c q X₁ := ql_start hm1 hM hω hq D.bd.pos hE0 hff D.bd.lift hV hσs (EE_fam (sgc m b)) hX1t s3 hfx
    have Q2 : Ql cs ff (EE χ (sgc m b)) c q X₂ := ql_seg hm1 hM hω hq D.bd.pos hE0 hff hsegY Q1
    -- the values near `X₂`
    have hη2s : η₂ ∈ segment ℝ η₁ η₂ := right_mem_segment ℝ _ _
    have cp2 : ∀ a, ContinuousAt (p a) X₂ := fun a => by
      have := (hb η₂ (hin _ hη2s)).1.2.2 a
      rw [← hXη2] at this; exact this.continuousAt
    have hut : ∀ a, u a ∈ tube (F13.restrictMatrix M (P a)) := fun a l => ((hsec ρ ρ0 a).1 l).1
    have hval : ∀ᶠ X in 𝓝 X₂, ∀ a (l : P a), (c l.1 : ℂ) * q l.1 X = (c' a l : ℂ) * q' a l (p a X) := by
      have h1 : Tendsto (fun X => lam χ m (-C) • X) (𝓝 X₂) (𝓝 η₂) := (continuous_const_smul _).tendsto _
      have h2 : ∀ᶠ X in 𝓝 X₂, ∀ a, p a X ∈ tube (F13.restrictMatrix M (P a)) := eventually_all.2 fun a => (cp2 a).eventually (tube_open.mem_nhds (by rw [q4 a]; exact hut a))
      filter_upwards [h1.eventually (Metric.isOpen_ball.mem_nhds (hin _ hη2s)), h1.eventually ((VEDGE.secO_open _).mem_nhds (hsc (hseg' _ hη2s).1)), h2, tube_open.mem_nhds q5] with X a1 a2 a3 a4 a l
      obtain ⟨h4, h5⟩ := (hb _ a1).2 (VEDGE.secO_sec a2)
      obtain ⟨h6, h7⟩ := h5 a
      have e3 : lam χ m C • lam χ m (-C) • X = X := VROT.lam_c _ _
      have e4 : p a X = lam (pchi χ (P a)) m C • p₀ a (lam χ m (-C) • X) := by rw [← pp a, e3]
      have := tw_val VH hC' h4 (by rw [e3]; exact a4) a h6 (by rw [← e4]; exact a3 a) l (h7 l)
      rwa [e3, ← e4] at this
    -- the flat coordinates of the components near `X₂`
    have hflc : ∀ᶠ X in 𝓝 X₂, ∀ a, ∃ w' : P a → ℂ, FlatCo (pcs cs (P a)) (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs b) ∅) (y' a) (A' a) (jp (pchi χ (P a)) (bs b) ∅) (Φ a ((vcH (pcs cs (P a))).symm (p a X))) w' ∧ (∀ l, 0 < (w' l).re) ∧
        ∀ l, w' l = EE (pchi χ (P a)) (sgc m b) l * cq (c' a) (q' a) (p a X) l := eventually_all.2 fun a => by
      have h1 := fl_near hm2 (hP.irr a) (hs a) (D.bd' a).wt (D.bd' a).edge (D.bd' a).pos (D.bd' a).lift hσs (U.fct' a) (ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) hm1 (hs a) _ _) (U.flat a)
        (fun e he => by
          obtain ⟨g, g1, -, g2⟩ := hS.perR a e _ _ _ _ _ (U.fct' a) (ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) hm1 (hs a) _ _) he
          exact ⟨g, g1, g2⟩) (hvs ρ a) (by rw [← huU a]; exact hut a) (by
          filter_upwards [hgs ρ a] with w hw
          have := ((hw 0 le_rfl (mx_nn _ _ _)).2 1 i1).2.2
          rw [hσ] at this; exact funext this)
      rw [← huU a, ← q4 a] at h1
      exact (cp2 a).eventually h1
    obtain ⟨x₀, hx₀⟩ := reg_of_tube hM χ q5
    have hAtL := (hLAB u (fun a l => (vs χ m v ρ a l : ℂ)) (fun a => by rw [huU a, VTX.symm_vc]; exact U.flat a _ (hvs ρ a)) fun a l => by rw [Complex.ofReal_re]; exact hvs ρ a l).1
    have g0pos : ∀ᶠ X in 𝓝 X₂, 0 < (RSTART.g0 m b (c i) (q i) X).re := by
      have h1 : 0 < (GG (EE χ (sgc m b)) c q X₂ i).re := (hsegY X₂ (right_mem_segment ℝ _ _)).2 i
      have h2 : ContinuousAt (fun X => (GG (EE χ (sgc m b)) c q X i).re) X₂ := Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp (GG_an hm1 hM hω hq D.bd.pos hE0 q5).continuousAt)
      filter_upwards [h2.eventually (lt_mem_nhds h1)] with X h3
      rw [g0E]; exact h3
    refine ⟨u, q3, x₀, hx₀, y, f, A, jp χ (bs b) ∅, i, U.fct, hJE, U.vec, hJi, hAtL, RSTART.g0 m b (c i) (q i), SECTU.g0_mem D.bd hm (by rw [hx₀]; exact q5), q6, ?_⟩
    filter_upwards [Q2, hval, hflc, g0pos] with X a1 a2 a3 a4 e w hpz hw hwj
    choose w' b1 b2 b3 using a3
    have h1 := (hLAB (fun a => p a X) w' b1 b2).2 e w hpz hw (by rw [hwj]; exact a4)
    have hwG : ∀ l, w l = GG (EE χ (sgc m b)) c q X l := fun l => by
      by_cases hl : l = i
      · rw [hl, hwj, g0E]
      · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
        rw [show w l = w' a ⟨l, ha⟩ from h1 a ⟨l, ha⟩ l rfl, b3 a]
        show EE χ (sgc m b) l * ((c' a ⟨l, ha⟩ : ℂ) * q' a ⟨l, ha⟩ (p a X)) = EE χ (sgc m b) l * ((c l : ℂ) * q l X)
        rw [← a2 a ⟨l, ha⟩]
    have hwpos : ∀ l, 0 < (w l).re := fun l => by
      by_cases hl : l = i
      · rw [hl, hwj]; exact a4
      · obtain ⟨a, ha⟩ := (hP.cover l).1 (by simpa using hl)
        rw [show w l = w' a ⟨l, ha⟩ from h1 a ⟨l, ha⟩ l rfl]; exact b2 a _
    refine ⟨hwpos, fun Q hQ hQw h => ?_⟩
    have h2 := hbelt Q hQ fun a ha => by
      obtain ⟨l, hl, -⟩ := hJE.2 a ha
      rw [TUBE.lab_SL hM χ hst (PERC.joint_cl hM χ hm1 hst (bs b) ∅).1 hQ (hJE.1 l) hl, hQw]; exact hwpos l
    rw [h2]
    have h3 : (fun l => Q (jp χ (bs b) ∅ l)) = GG (EE χ (sgc m b)) c q X := funext fun l => by rw [hQw, hwG]
    rw [h3]
    exact a1 ⟨_, h⟩ ((vcH cs).apply_symm_apply X)
end SEEDU
end Part_SDK

/-- **The seed**: the value at the vertex and the seed of the belt `J_s`, all odd levels, all finite irreducible groups of rank at least 2 -/
theorem SEEDU.unitProof_SEED : RSTART.UNIT_SEED := SEEDU.seed_core ENDSEC.unitProof_END KAPU.unitProof_KAP RSTART.unitProof_LAB2 RSTART.unitProof_XI
end K1
