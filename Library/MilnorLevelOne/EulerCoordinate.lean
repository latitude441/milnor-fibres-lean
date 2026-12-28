/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevelOne.VertexChart

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1

section Part_TAU1
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAU
open _root_.TAU
open _root_.LF (RS Rg IsSl OP)
variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ}
variable {P : E → U} {l : E →L[ℂ] ℂ} {S : Set (U × ℂ)} {Y : U × ℂ → E}

section A
variable (D : YD a v h P l S Y)
include D
end A
end TAU
end Part_TAU1

section Part_TAU2
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAU
open _root_.TAU
open _root_.LF (RS Rg IsSl OP)

section T
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
end T
end TAU
end Part_TAU2

section Part_TAU3
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAU
open _root_.TAU
open _root_.LF (RS Rg IsSl OP)
variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {P : E → U} {l : E →L[ℂ] ℂ} {V : Set U} {Q : Set ℂ} {Y : U × ℂ → E} {Λ : U × ℂ → ℂ} {ξ : U → E}

section A
variable (X : TD a v h P l V Q Y Λ ξ)
include X
end A
end TAU
end Part_TAU3

section Part_TAU4
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAU
open _root_.TAU
open _root_.LF (RS Rg IsSl OP)
variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {P : E → U} {l : E →L[ℂ] ℂ} {V : Set U} {Q : Set ℂ} {Y : U × ℂ → E} {Λ : U × ℂ → ℂ} {ξ : U → E}
variable (X : TD a v h P l V Q Y Λ ξ)
include X
end TAU
end Part_TAU4

section Part_TAU5
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAU
open _root_.TAU
open _root_.LF (RS Rg IsSl OP)
variable {ι E U : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
variable {a : ι → E →L[ℂ] ℂ} {v : ι → E} {s : ι → ι → ι} {h : ℝ} {P : E → U} {l : E →L[ℂ] ℂ} {z : E} {ξ : U → E}
end TAU
end Part_TAU5

section Part_TAUV
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace TAUV
open _root_.TAUV
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSOL (RR mem_RR simple_RR)
open _root_.CLHREAL (wa wa_eq wC wC_cv pr_wC)
open _root_.FUSSLINK (pcs pchi Comps em)
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset

section A
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}
local notation "gf" => F16.CoxeterMatrix.geometricForm
local notation "σ" => F16.CoxeterSystem.geometricRepresentation
end A
end TAUV
end Part_TAUV

section Part_SEQ1
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter

namespace SEQU
open _root_.SEQU
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.CLSOL (RR mem_RR simple_RR one_RR)
open _root_.CLHREAL (wa wa_eq wC wC_cv pr_wC ptt ptt_surj wC_ptt)
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding nxt_kap unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}
local notation "gf" => F16.CoxeterMatrix.geometricForm
local notation "σ" => F16.CoxeterSystem.geometricRepresentation
end SEQU
end Part_SEQ1

section Part_TAU6
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAUG
open _root_.TAUG hiding Gm PD PD.d0 PD.dd PD.de PD.dn PD.ev PD.ks PD.op PD.rp PD.xc pd_ex ph pwF scale sclA unitProof_TAUK
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Gm
open _root_.CLFOLDOPP hiding vc_inj
open _root_.CLSOL (RR mem_RR simple_RR one_RR)
open _root_.CLHREAL (wa wa_eq wC wC_cv pr_wC ptt ptt_surj wC_ptt)
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.SOLM (IsSolm)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsFramem)
open _root_.LF (RS Rg IsSl)
open _root_.TAU
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding cl_mem nxt_kap ph unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
local notation "gf" => F16.CoxeterMatrix.geometricForm
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ}
end TAUG
end Part_TAU6

section Part_TAU7
set_option linter.all false
set_option maxHeartbeats 2000000
open Topology Filter Set

namespace TAUG
open _root_.TAUG hiding Gm PD PD.d0 PD.dd PD.de PD.dn PD.ev PD.ks PD.op PD.rp PD.xc pd_ex ph pwF scale sclA unitProof_TAUK
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Gm
open _root_.CLFOLDOPP hiding vc_inj
open _root_.CLSOL (RR mem_RR simple_RR one_RR)
open _root_.CLHREAL (wa wa_eq wC wC_cv pr_wC ptt ptt_surj wC_ptt)
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.SOLM (IsSolm)
open _root_.HREALM (IsRealFormm)
open _root_.LF (RS Rg IsSl)
open _root_.TAU
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding cl_mem nxt_kap ph unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ}
end TAUG
end Part_TAU7

section Part_TAUK1
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace TAUG
open _root_.TAUG hiding Gm PD PD.d0 PD.dd PD.de PD.dn PD.ev PD.ks PD.op PD.rp PD.xc pd_ex ph pwF scale sclA unitProof_TAUK
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Gm
open _root_.CLFOLDOPP hiding vc_inj
open _root_.CLSOL (RR mem_RR simple_RR one_RR)
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.SOLM (IsSolm)
open _root_.LF (RS Rg IsSl)
open _root_.TAU
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding cl_mem nxt_kap ph unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset

section Ode
end Ode
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
local notation "ka" => EXTENDM.ka

/-- **the scaling of a period map** -/
theorem scale {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (hM : IsIrreducible M) (hm2 : 1 ≤ m) {st : B → B} (hst : ODDPLAN.IsSt cs χ st) {Φ : VC cs ≃ₜ VC cs} (h : EXTENDM.IsHolForm cs χ st m Φ) (e : Reg cs) (s : ℝ) :
    (toVC cs).symm (Φ ((vcH cs).symm (((Real.exp (s / ka χ m) : ℝ) : ℂ) • vc cs e.1))) = Real.exp s • (toVC cs).symm (Φ e.1) := by
  obtain ⟨Φr, h1, h2, -⟩ := EXTENDM.restr h
  have h3 := EXTENDM.dil χ hM hm2 hst h2 e (s / ka χ m)
  rw [mul_div_cancel₀ _ (EXTENDM.ka_pos χ m).ne'] at h3
  have h4 : (vcH cs).symm (((Real.exp (s / ka χ m) : ℝ) : ℂ) • vc cs e.1) = (EXTENDM.ex ((s / ka χ m : ℝ) : ℂ) e).1 := by
    refine (vcH cs).injective ?_
    rw [Homeomorph.apply_symm_apply]
    have := EXTENDM.ex_rv ((s / ka χ m : ℝ) : ℂ) e
    rw [← Complex.ofReal_exp] at this
    exact this.symm
  have h5 : ∀ e : Reg cs, ENDN.TT Φr 1 e = (toVC cs).symm (Φ e.1) := fun e => by
    rw [h1]; unfold ENDN.TT; rw [one_smul]; rfl
  rw [h4, ← h5, ← h5]; exact h3
end TAUG
end Part_TAUK1

section Part_SCA
set_option linter.all false
set_option maxHeartbeats 1000000
open Topology Filter Set

namespace SCAL
open _root_.SCAL
end SCAL
end Part_SCA

section Part_TAUK2
set_option linter.all false
set_option maxHeartbeats 4000000
open Topology Filter Set

namespace TAUG
open _root_.TAUG hiding Gm PD PD.d0 PD.dd PD.de PD.dn PD.ev PD.ks PD.op PD.rp PD.xc pd_ex ph pwF scale sclA unitProof_TAUK
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Gm
open _root_.CLFOLDOPP hiding vc_inj
open _root_.CLSOL (RR mem_RR simple_RR one_RR)
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.SOLM (IsSolm)
open _root_.HREALM (IsRealFormm)
open _root_.LF (RS Rg IsSl)
open _root_.TAU
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding cl_mem nxt_kap ph unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance high] Finset.decidableDforallFinset
local notation "ka" => EXTENDM.ka

section Path
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {r : ℕ} {P : Fin r → Set B}
variable {χ : Bicolouring cs} {m : ℕ}

theorem pwF {st : B → B} {s' : ∀ c, P c → P c} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {i : B} (hP : Comps M {i} P) (hm2 : 1 ≤ m) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c))
    (hS : Small cs χ m st s' R' Φ) {u : US P} (hur : URg cs u) (s : ℝ) : fp cs Φ (pw χ m P u s) = Real.exp s • fp cs Φ u := funext fun c => by
  obtain ⟨e, he⟩ := reg_ex (cs := pcs cs (P c)) (hur c)
  have h1 := scale (hP.irr c) hm2 (hs c) (hS.hol c) e s
  have h2 : (vcH (pcs cs (P c))).symm (u c) = e.1 := by rw [← he]; exact (vcH (pcs cs (P c))).symm_apply_apply e.1
  show (toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (((Real.exp (s / kc χ m P c) : ℝ) : ℂ) • u c))) = Real.exp s • (toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))
  rw [h2, ← he]; exact h1
end Path
end TAUG
end Part_TAUK2

section Part_TAUK3
set_option linter.all false
set_option maxHeartbeats 4000000
open Topology Filter Set

namespace TAUG
open _root_.TAUG hiding Gm PD PD.d0 PD.dd PD.de PD.dn PD.ev PD.ks PD.op PD.rp PD.xc pd_ex ph pwF scale sclA unitProof_TAUK
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Gm
open _root_.CLFOLDOPP hiding vc_inj
open _root_.CLSOL (RR mem_RR simple_RR one_RR)
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.FUSSPL (Fw)
open _root_.VIII11M hiding GK_one G_inv Gm K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.SOLM (IsSolm)
open _root_.HREALM (IsRealFormm)
open _root_.LF (RS Rg IsSl)
open _root_.TAU
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding cl_mem nxt_kap ph unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
local notation "ka" => EXTENDM.ka

section Def
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρρ" => F16.CoxeterSystem.geometricRepresentation
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
variable (hst : ∀ i, ρρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- `g` is a germ of `k + i t_A` at `u` -/
def Gm (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) (u : US P) (A : Finset Cl) (g : (B → ℂ) → ℂ) : Prop :=
  ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g (ξ u')

/-- `k + i t_A` along the path of `u` -/
noncomputable def ph (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (k : US P → ℂ) (A : Finset Cl) (u : US P) (s : ℝ) : ℂ :=
  k (pw χ m P u s) + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ (pw χ m P u s))

/-- the data on the ball of radius `ρ` -/
structure PD (R : Reg cs → Set ((B → ℂ) → ℂ)) (p : ∀ c, (B → ℂ) → P c → ℂ) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) (T : (B → ℂ) → ℂ) (D : US P → ℂ) (O : Set (B → ℂ)) (ρ : ℝ) : Prop where
  rp : 0 < ρ
  d0 : D 0 ≠ 0
  dd : DifferentiableAt ℂ D 0
  dn : ∀ u ∈ Metric.ball (0 : US P) ρ, D u ≠ 0
  ev : ∀ u ∈ Metric.ball (0 : US P) ρ, URg cs u → ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∀ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A → AtL χ hm2 hP hs κ τ A (fp cs Φ u) → ∃ g ∈ R x, Gm hM χ hm2 hst hP hs κ τ Φ ξ k u A g
  ks : ∀ u ∈ Metric.ball (0 : US P) ρ, ∀ x : Reg cs, vc cs x.1 = ξ u → ∀ g ∈ R x, ∃ K, Eqq p ξ T g K u ∧ ∀ y ∈ O, (fun c => p c y) = u → ∀ e' : Reg cs, vc cs e'.1 = y → (fun y => K * T y + g (ξ fun c => p c y)) ∈ R e'
  op : ∀ u ∈ Metric.ball (0 : US P) ρ, ∀ x : Reg cs, vc cs x.1 = ξ u → ∀ g ∈ R x, ∀ᶠ u' in 𝓝 u, ∀ x' : Reg cs, vc cs x'.1 = ξ u' → g ∈ R x'
  xc : ∀ u ∈ Metric.ball (0 : US P) ρ, ContinuousAt ξ u
  de : ∀ u, URg cs u → ∀ A, AtL χ hm2 hP hs κ τ A (fp cs Φ u) → ∀ s, pw χ m P u s ∈ Metric.ball (0 : US P) ρ → ∀ x' : Reg cs, vc cs x'.1 = ξ (pw χ m P u s) → ∀ g ∈ R x', Gm hM χ hm2 hst hP hs κ τ Φ ξ k (pw χ m P u s) A g → ∀ K, Eqq p ξ T g K (pw χ m P u s) →
    ∀ᶠ s' in 𝓝 s, HasDerivAt (ph hM χ hm2 hst hP hs κ τ Φ k A u) (ph hM χ hm2 hst hP hs κ τ Φ k A u s' - K * ((ka χ m : ℝ) : ℂ)⁻¹ * D (pw χ m P u s')) s'
end Def

/-- the scaling of the facets and of `t_A` -/
theorem sclA {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B} (hst : ODDPLAN.IsSt cs χ st)
    {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (v : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) {s : ℝ} (h0 : 0 < s) (h : AtL χ hm2 hP hs κ τ A v) :
    AtL χ hm2 hP hs κ τ A (s • v) ∧ tt hM χ hm2 hst hP hs κ τ A (s • v) = s * tt hM χ hm2 hst hP hs κ τ A v := by
  obtain ⟨-, -, -, -, -, -, sc⟩ := unitProof_DATM B W M cs hM χ m hm2 st hst i r P hP s' hs κ τ
  let q : ∀ c, (P c → ℝ) × (P c → ℝ) := fun c => toVC (pcs cs (P c)) (v c)
  have hq : (fun c => (toVC (pcs cs (P c))).symm (q c)) = v := funext fun c => (toVC (pcs cs (P c))).symm_apply_apply _
  have hq2 : (fun c => (toVC (pcs cs (P c))).symm ((s • q) c)) = s • v := funext fun c => by
    show (toVC (pcs cs (P c))).symm (s • q c) = s • v c
    exact ((toVC (pcs cs (P c))).symm.map_smul s (q c)).trans (congrArg (s • ·) (congrFun hq c))
  have h1 : AtL χ hm2 hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm ((s • q) c)) ↔ AtL χ hm2 hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm (q c)) := (sc A q s h0).1
  have h2 : AtL χ hm2 hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm (q c)) → tt hM χ hm2 hst hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm ((s • q) c)) = s * tt hM χ hm2 hst hP hs κ τ A (fun c => (toVC (pcs cs (P c))).symm (q c)) := (sc A q s h0).2
  rw [hq2, hq] at h1 h2
  exact ⟨h1.2 h, h2 h⟩

theorem pd_ex {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B} (hst : ODDPLAN.IsSt cs χ st)
    {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R)
    {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (hP : Comps M {i} P) (hs : ∀ c, ODDPLAN.IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)
    {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} (hS : Small cs χ m st s' R' Φ) (hL : Loc cs χ m R R' i z t p)
    {ξ : US P → B → ℂ} (hξ : IsSec cs z p ξ) {k : US P → ℂ} (hk : RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k) :
    ∃ T D O ρ, (∀ᶠ u in 𝓝 (0 : US P), T (ξ u) = 0) ∧ (∃ L : (B → ℂ) ≃L[ℂ] US P × ℂ, HasStrictFDerivAt (fun x => ((fun c => p c x : US P), T x)) (L : (B → ℂ) →L[ℂ] US P × ℂ) z) ∧
      (∀ g : W, ac cs g z = z → ∀ᶠ x in 𝓝 z, T (ac cs g x) = T x) ∧ O ∈ 𝓝 z ∧ PD hM χ hm2 hst hP hs κ τ R p Φ ξ k T D O ρ := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨T, T1, T2, ⟨LL, T3⟩, T4, O, hO, T5⟩ := tau_ex hM hm hR hP hL hξ
  let D : US P → ℂ := fun u => fderiv ℂ T (ξ u) (ξ u)
  have hξc : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have hD0 : D 0 ≠ 0 := fun h => by
    have e1 : (LL z).2 = 0 := by
      have k1 : HasFDerivAt T ((ContinuousLinearMap.snd ℂ (US P) ℂ).comp (LL : (B → ℂ) →L[ℂ] US P × ℂ)) z := (ContinuousLinearMap.snd ℂ (US P) ℂ).hasFDerivAt.comp z T3.hasFDerivAt
      have k2 := congrArg (fun L : (B → ℂ) →L[ℂ] ℂ => L z) (k1.unique T1.differentiableAt.hasFDerivAt)
      have k3 : (LL z).2 = fderiv ℂ T z z := k2
      rw [k3]; have : fderiv ℂ T (ξ 0) (ξ 0) = 0 := h
      rwa [hξ.zero] at this
    have e2 : (LL z).1 = 0 := funext fun c => by
      have k1 : HasFDerivAt (fun x => (fun c => p c x : US P)) ((ContinuousLinearMap.fst ℂ (US P) ℂ).comp (LL : (B → ℂ) →L[ℂ] US P × ℂ)) z := (ContinuousLinearMap.fst ℂ (US P) ℂ).hasFDerivAt.comp z T3.hasFDerivAt
      have hd : HasFDerivAt (fun x => (fun c => p c x : US P)) (ContinuousLinearMap.pi fun c => (t c) • CXV.prL cs (P c)) z := hasFDerivAt_pi.2 fun c => (hL.loc c).der
      have k2 := congrFun (congrArg (fun L : (B → ℂ) →L[ℂ] US P => L z) (k1.unique hd)) c
      have k3 : (LL z).1 c = (t c) • CXV.prL cs (P c) z := k2
      rw [k3, pz0 hP hL.mir, smul_zero]; rfl
    have e3 : z = 0 := LL.injective (by rw [map_zero]; exact Prod.ext e2 e1)
    exact zi hP hL.mir (by rw [e3]; rfl)
  have hDd : DifferentiableAt ℂ D 0 := by
    have k1 : DifferentiableAt ℂ (fun u => fderiv ℂ T (ξ u)) 0 := DifferentiableAt.comp (g := fderiv ℂ T) (f := ξ) (0 : US P) (by rw [hξ.zero]; exact T1.fderiv.differentiableAt) hξ.an.differentiableAt
    exact k1.clm_apply hξ.an.differentiableAt
  have hκ : ((ka χ m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (EXTENDM.ka_pos χ m).ne'
  -- a ball in which all is good
  have hreg : ∀ᶠ x in 𝓝 z, x ∈ Rg (CXV.aF cs m) ↔ URg cs (fun c => p c x) := reg_near hP hL hm
  have hloc : ∀ᶠ x in 𝓝 z, ∀ c, AnalyticAt ℂ (p c) x ∧ ((∀ b ∈ RR cs, pr M b x ≠ 0) → ∀ f, IsSolm (pcs cs (P c)) (pchi χ (P c)) m f (p c x) → IsSolm cs χ m (fun y => f (p c y)) x) :=
    eventually_all.2 fun c => (hL.loc c).an.eventually_analyticAt.and (hL.loc c).sol
  obtain ⟨ρ, ρ0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hk.ev.and (T5.and ((hDd.continuousAt.eventually_ne hD0).and (hξ.an.eventually_analyticAt.and (hξ.sec.and (hξc.eventually (hreg.and hloc)))))))
  have hsl : ∀ u, ∀ x' : Reg cs, vc cs x'.1 = ξ u → ∀ g ∈ R x', IsSolm cs χ m g (ξ u) := fun u x' hx' g hg => by
    have := (rclass hm hR).sl (vc cs x'.1) ((rg_iff hm).2 fun b hb' => pr_ne cs ((mem_RR cs).1 hb') x'.2) g ⟨x', rfl, hg⟩
    rw [← hx']; exact (CXV.sm_iff cs m χ _ _).2 this
  refine ⟨T, D, O, ρ, T2, ⟨LL, T3⟩, T4, hO, ρ0, hD0, hDd, fun u hu => (hb u hu).2.2.1, fun u hu hur => ((hb u hu).1 hur).2, fun u hu x hx g hg => ?_, fun u hu x hx g hg => ?_, fun u hu => (hb u hu).2.2.2.1.continuousAt, ?_⟩
  · obtain ⟨K, h1, h2⟩ := (hb u hu).2.1.2 x hx g hg
    exact ⟨K, h1, fun y hy hyu e' he' => h2.self_of_nhds y hy (fun c => congrFun hyu c) e' he'⟩
  · have h1 := (rclass hm hR).opn (x := ξ u) (by rw [← hx]; exact (rg_iff hm).2 fun b hb' => pr_ne cs ((mem_RR cs).1 hb') x.2) (f := g) ⟨x, hx, hg⟩
    filter_upwards [(hb u hu).2.2.2.1.continuousAt.eventually h1] with u' h2 x' hx'
    rw [← hx'] at h2; exact cl_mem h2
  · intro u hur A hAu s hsb x' hx' g hg hgk K hK
    have hAw : ∀ s, AtL χ hm2 hP hs κ τ A (fp cs Φ (pw χ m P u s)) := fun s => by
      rw [pwF hP hm2 hs hS hur]; exact (sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hAu).1
    have hsol := hsl _ x' hx' g hg
    have cw : ContinuousAt (pw χ m P u) s := (pwD u s).continuousAt
    have cξ : ContinuousAt (fun s => ξ (pw χ m P u s)) s := ContinuousAt.comp (g := ξ) (f := pw χ m P u) (hb _ hsb).2.2.2.1.continuousAt cw
    have E1 : ∀ᶠ s' in 𝓝 s, ph hM χ hm2 hst hP hs κ τ Φ k A u s' = g (ξ (pw χ m P u s')) := (cw.eventually hgk).mono fun s' h => h (hAw s')
    filter_upwards [E1.eventually_nhds, cξ.eventually hK.eventually_nhds, cξ.eventually (sol_open hsol), cw.eventually (Metric.isOpen_ball.mem_nhds hsb)] with s' a1 a2 a3 a4
    obtain ⟨-, b2, -, b5, b6, b7, b8⟩ := hb _ a4
    set u₀ := pw χ m P u s' with hu₀
    set y₀ := ξ u₀ with hy₀
    have hpy : (fun c => p c y₀ : US P) = u₀ := funext b6
    have hyr : y₀ ∈ Rg (CXV.aF cs m) := b7.2 (by rw [hpy]; exact pwR hur s')
    have dgξ : DifferentiableAt ℂ (fun u => g (ξ u)) u₀ := (AnalyticAt.comp (g := g) (f := ξ) a3.1 b5).differentiableAt
    have dP : HasFDerivAt (fun y => (fun c => p c y : US P)) (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀) y₀ := hasFDerivAt_pi.2 fun c => (b8 c).1.differentiableAt.hasFDerivAt
    have d1 : HasFDerivAt g (K • fderiv ℂ T y₀ + (fderiv ℂ (fun u => g (ξ u)) u₀).comp (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀)) y₀ := by
      have k1 : HasFDerivAt (fun y => g (ξ fun c => p c y)) ((fderiv ℂ (fun u => g (ξ u)) u₀).comp (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀)) y₀ := by
        have k2 : HasFDerivAt (fun u => g (ξ u)) (fderiv ℂ (fun u => g (ξ u)) u₀) (fun c => p c y₀ : US P) := by rw [hpy]; exact dgξ.hasFDerivAt
        exact HasFDerivAt.comp (g := fun u => g (ξ u)) (f := fun y => (fun c => p c y : US P)) y₀ k2 dP
      exact ((b2.1.differentiableAt.hasFDerivAt.const_mul K).add k1).congr_of_eventuallyEq a2
    have e1 := euler a3
    rw [d1.fderiv] at e1
    have e2 : (ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀ : (B → ℂ) →L[ℂ] US P) y₀ = ((ka χ m : ℝ) : ℂ) • fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c := funext fun c => by
      show fderiv ℂ (p c) y₀ y₀ = ((ka χ m : ℝ) : ℂ) • ((((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c)
      rw [eulerP (hP.irr c) hm (b8 c).1 (by rw [b6 c]; exact pwR hur s' c) ((b8 c).2 ((rg_iff hm).1 hyr)), b6 c]
      refine Eq.trans ?_ (smul_smul ((ka χ m : ℝ) : ℂ) (((kc χ m P c)⁻¹ : ℝ) : ℂ) (u₀ c)).symm
      refine congrArg (fun a : ℂ => a • u₀ c) ?_
      show ((ka χ m / kc χ m P c : ℝ) : ℂ) = _
      push_cast; rw [div_eq_mul_inv]
    have e3 : K * D u₀ + ((ka χ m : ℝ) : ℂ) * fderiv ℂ (fun u => g (ξ u)) u₀ (fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c) = ((ka χ m : ℝ) : ℂ) * g y₀ := by
      rw [← e1]
      show _ = K * fderiv ℂ T y₀ y₀ + fderiv ℂ (fun u => g (ξ u)) u₀ ((ContinuousLinearMap.pi fun c => fderiv ℂ (p c) y₀ : (B → ℂ) →L[ℂ] US P) y₀)
      rw [e2, map_smul, smul_eq_mul]
    have d2 : HasDerivAt (fun s => g (ξ (pw χ m P u s))) (fderiv ℂ (fun u => g (ξ u)) u₀ (fun c => (((kc χ m P c)⁻¹ : ℝ) : ℂ) • u₀ c)) s' :=
      HasFDerivAt.comp_hasDerivAt (l := fun u => g (ξ u)) (l' := (fderiv ℂ (fun u => g (ξ u)) u₀).restrictScalars ℝ) (f := pw χ m P u) s' (dgξ.hasFDerivAt.restrictScalars ℝ) (pwD u s')
    refine (d2.congr_of_eventuallyEq a1).congr_deriv ?_
    rw [a1.self_of_nhds]
    exact alg (inv_mul_cancel₀ hκ) e3
end TAUG
end Part_TAUK3

section Part_TAUK4
set_option linter.all false
set_option maxHeartbeats 4000000
open Topology Filter Set

namespace TAUG
open _root_.TAUG hiding Gm PD PD.d0 PD.dd PD.de PD.dn PD.ev PD.ks PD.op PD.rp PD.xc pd_ex ph pwF scale sclA unitProof_TAUK
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Gm
open _root_.CLFOLDOPP hiding vc_inj
open _root_.FUSSLINK (pcs pchi Comps em)
open _root_.VIII11M hiding GK_one G_inv Gm K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.HREALM (IsRealFormm)
open _root_.TAU
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK UNIT_TAUK fan_chart fp_ub stab_iff star_ne tt tt_ray ub unitProof_ASM unitProof_DATM unitProof_FEQ
open K1.VTX
open _root_.LINKM hiding cl_mem nxt_kap ph unit_linkm wall_fwd walls
open K1.LINKM
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
local notation "ka" => EXTENDM.ka

theorem unitProof_TAUK : UNIT_TAUK := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hk hk'
  obtain ⟨N, hN, k', hk1, hk2, hk3⟩ := hk'
  obtain ⟨T, D, O, ρ, T2, T3, T4, hO, X⟩ := pd_ex hM χ hm2 hst hR hP hs κ τ hS hL hξ hk
  have hκ : ((ka χ m : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (EXTENDM.ka_pos χ m).ne')
  refine ⟨T, (((ka χ m : ℝ) : ℂ)⁻¹ * D 0)⁻¹, inv_ne_zero (mul_ne_zero hκ X.d0), T2, T3, T4, O, hO, ?_⟩
  have ρ0 := X.rp
  filter_upwards [Metric.ball_mem_nhds (0 : US P) (show (0 : ℝ) < ρ / 2 by linarith)] with u hu hur x hx A hA hvA hAu g hg hgk
  have hub : u ∈ Metric.ball (0 : US P) ρ := Metric.ball_subset_ball (by linarith) hu
  have wb : ∀ s < Real.log 2, pw χ m P u s ∈ Metric.ball (0 : US P) ρ := fun s hs' => by
    rw [mem_ball_zero_iff] at hu ⊢; linarith [pw2 (χ := χ) (m := m) u hs']
  have hAw : ∀ s, AtL χ hm2 hP hs κ τ A (fp cs Φ (pw χ m P u s)) := fun s => by
    rw [pwF hP hm2 hs hS hur]; exact (sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hAu).1
  have φl : Tendsto (ph hM χ hm2 hst hP hs κ τ Φ k A u) atBot (𝓝 1) := by
    have h1 : Tendsto (fun s => k (pw χ m P u s)) atBot (𝓝 1) := by
      have h2 : Tendsto (fun s => k' (pw χ m P u s)) atBot (𝓝 1) := by rw [← hk3]; exact (hk1.continuousAt hN).tendsto.comp (pwL u)
      exact h2.congr' (((pwL u).eventually hN).mono fun s h => hk2 _ h (pwR hur s))
    have h3 : Tendsto (fun s => Complex.I * ((tt hM χ hm2 hst hP hs κ τ A (fp cs Φ (pw χ m P u s)) : ℝ) : ℂ)) atBot (𝓝 0) := by
      have h4 : Tendsto (fun s => Complex.I * ((Real.exp s * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) : ℝ) : ℂ)) atBot (𝓝 (Complex.I * ((0 * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) : ℝ) : ℂ))) :=
        ((Complex.continuous_ofReal.tendsto _).comp (Real.tendsto_exp_atBot.mul_const _)).const_mul _
      rw [zero_mul, Complex.ofReal_zero, mul_zero] at h4
      exact h4.congr fun s => by rw [pwF hP hm2 hs hS hur, (sclA hM χ hm2 hst hP hs κ τ A _ (Real.exp_pos s) hAu).2]
    have h5 := h1.add h3
    rw [add_zero] at h5; exact h5
  have l2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK1, hK2⟩ := X.ks u hub x hx g hg
  have hKK : K = (((ka χ m : ℝ) : ℂ)⁻¹ * D 0)⁻¹ := by
    refine oneK (φ := ph hM χ hm2 hst hP hs κ τ Φ k A u) (D := fun s => D (pw χ m P u s)) hκ X.d0 (fun s hsl => X.dn _ (wb s hsl)) (X.dd.continuousAt.tendsto.comp (pwL u)) φl (fun s hsl => ?_) l2
      (X.de u hur A hAu 0 (wb 0 l2) x (by rw [pw0]; exact hx) g hg (by rw [pw0]; exact hgk) K (by rw [pw0]; exact hK1))
    obtain ⟨x', b1, b2⟩ := X.ev _ (wb s hsl) (pwR hur s)
    obtain ⟨g', b4, b5⟩ := b2 A hA hvA (hAw s)
    obtain ⟨K', b6, -⟩ := X.ks _ (wb s hsl) x' b1 g' b4
    exact ⟨K', X.de u hur A hAu s (wb s hsl) x' b1 g' b4 b5 K' b6⟩
  rw [← hKK]
  exact ⟨hK1, hK2⟩
end TAUG
end Part_TAUK4
end K1
