/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.VertexParts

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000

namespace REGKSEAM
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU regk_of
open Topology Filter
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Tube
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {r : ℕ} {P : Fin r → Set B}
end Tube

section Sec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- **`h` IS A SECTION AT `u`**: the clause `ev` of `VTX.RegK` for the germ of `h` at the one point `u`, with `h` continuous NEAR `u` -/
def Sc (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (u : US P) (h : US P → ℂ) : Prop :=
  (∀ᶠ u' in 𝓝 u, ContinuousAt h u') ∧ ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∀ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A → AtL χ hm2 hP hs κ τ A (fp cs Φ u) →
    ∃ g ∈ R x, ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → h u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g (ξ u')

/-- **(wall) AT THE SIMPLE REFLECTION `(c, b)`**, in each neighbourhood of `0`: on one connected open set `N` in the half-turn region there is a section `θ` with the germ of `h₀` at one point of the tube, and with the germ of `h₀ ∘ s_b` at one point `y₂` with `s_b y₂` in the tube -/
def WallU (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (h₀ : US P → ℂ) (c : Fin r) (b : P c) : Prop :=
  ∀ O ∈ 𝓝 (0 : US P), ∃ (N : Set (US P)) (θ : US P → ℂ), IsOpen N ∧ IsPreconnected N ∧ N ⊆ O ∩ OmU cs c b ∧ (∀ u ∈ N, Sc hM χ hm2 hst hP hs κ τ R Φ ξ u θ) ∧
    (∃ y₁ ∈ N, y₁ ∈ TU M P ∧ θ =ᶠ[𝓝 y₁] h₀) ∧ ∃ y₂ ∈ N, sU cs c b y₂ ∈ TU M P ∧ θ =ᶠ[𝓝 y₂] fun y => h₀ (sU cs c b y)
end Sec

/-- **(GENI) THE INSTANCE OF GEN AT THE VERTEX**. For ANY data `Small`, `Loc`, `IsSec`: a section `h₀` on the part of the tube near `0` with (wall) at each simple reflection of `Π W_c` is, on the tube near `0`, a function `k` with `VTX.RegK`. -/
def UNIT_GENI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ, FACETS cs χ st m i P s' κ τ → LINKM.WALLS cs χ st m i P s' κ τ →
    ∀ R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p → ∀ ξ, IsSec cs z p ξ →
    ∀ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) → (∀ c b, WallU hM χ hm2 hst hP hs κ τ R Φ ξ h₀ c b) →
      ∃ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k ∧ ∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → k u = h₀ u

/-- **(START) THE START VALUE ON THE TUBE, ITS WALLS, AND THE SEED**: the hypotheses of `VTX.UNIT_REGK`; the data `R'`, `Φ`, `z`, `t`, `p`; for each section `ξ` a section `h₀` on the tube near `0` with (wall) at each simple reflection,
such that EACH function `k` that is `h₀` on the tube near `0` has the value at the vertex and the seed -/
def UNIT_START : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M), 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 1 ≤ m) (st : B → B) (hst : IsSt cs χ st),
    PTP IsStd m (Fintype.card B) → ∀ R Hb, IsBelts cs χ st m R Hb → IsStd B W M cs χ st m R Hb →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ, LINKM.LABELS cs χ st m i P s' κ τ → LINKM.CLUSTERS cs χ st m i P s' κ → ∀ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ),
    ∃ R' Φ z t p, Small cs χ m st s' R' Φ ∧ Loc cs χ m R R' i z t p ∧ ∀ ξ, IsSec cs z p ξ →
      ∃ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) ∧ (∀ c b, WallU hM χ hm2 hst hP hs κ τ R Φ ξ h₀ c b) ∧
        ∀ k : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → k u = h₀ u) → NormK (cs := cs) k ∧ ∃ s, (s = (va χ i).1 ∨ s = (va χ i).1 - 1) ∧ SeedK hM χ hm2 hst hP hs κ τ hF hW R Hb p Φ ξ k s

/-- **THE JOIN OF THE TWO PARTS** -/
theorem regk_of (h1 : UNIT_START) (h2 : UNIT_GENI) : UNIT_REGK := fun B W _ _ M _ _ cs hM hB χ m hm hm2 st hst IH R Hb hH hX i r P hP s' hs κ τ hL hC hF hW => by
  obtain ⟨R', Φ, z, t, p, a1, a2, a3⟩ := h1 B W M cs hM hB χ m hm hm2 st hst IH R Hb hH hX i r P hP s' hs κ τ hL hC hF hW
  refine ⟨R', Φ, z, t, p, a1, a2, fun ξ hξ => ?_⟩
  obtain ⟨h₀, b1, b2, b3⟩ := a3 ξ hξ
  obtain ⟨k, c1, c2⟩ := h2 B W M cs hM χ m hm2 st hst R hH.real i r P hP s' hs κ τ hF hW R' Φ z t p a1 a2 ξ hξ h₀ b1 b2
  exact ⟨k, c1, b3 k c2⟩
end REGKSEAM
end K1
