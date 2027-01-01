/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevelOne.SeamParts

@[expose] public section

/-! Steps of the proof of the period theorem at every level `m ≥ 1`; `MilnorFibres/ShortProofs/PeriodAllLevels.lean` has the theorem and its hand proof.
The declarations are the forms for `m ≥ 1` of declarations that `Library/MilnorTools/` has for `m ≥ 2`. They have the same names in the namespace `K1`. -/

set_option linter.ambiguousOpen false
namespace K1
set_option maxHeartbeats 1000000

section
open Topology Filter Set

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.FUSSPL (IsPl Fw)
open _root_.VIII11M (Enu)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab)
open _root_.ORTHM (IsEdgeBasism)
open _root_.HREALM (IsRealFormm)
open _root_.ODDPLAN (IsBelts IsStd StdData IsLiftOn FamS uS Orth Strip centre IsSt)
open _root_.NUMM (ep)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {st : B → B} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
end RSTART
end

section
open Topology Filter

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_self g0 p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.PERC (Joint)
open _root_.TUBE (Lab)
open _root_.HOLM (FlatCo)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn S4At IsLocC)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section PfD
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
end PfD
end RSTART
end

section
open Topology Filter

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_self g0 p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.HREALM (IsRealFormm)
open _root_.CLSOL (RR)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab Vx)
open _root_.HOLM (FlatCo)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn S4At IsLocC)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU regk_of
open K1.REGKSEAM
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section Good
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
end Good

section Hub
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}
variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- **THE FORMULA OF THE START VALUE.** There is one neighbourhood `O` of `0`: for each family `v` of good points with the whole vertical segment in `O`, at its end `u = (x'_a(v_a, σ))`: `h₀ + i t_A(Φ) = g₀ ∘ ξ` near `u`, with ONE facet `A` and one function `g₀` -/
def IsG0 (Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))) (ξ : US P → B → ℂ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (q' : ∀ a, P a → (P a → ℂ) → ℂ) (c' : ∀ a, P a → ℝ) (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (h₀ : US P → ℂ) : Prop :=
  ∃ O ∈ 𝓝 (0 : US P), ∀ v : ∀ a, P a → ℝ, (∀ a, Good (pcs cs (P a)) (pchi χ (P a)) m (χ.colour i) (ang χ m i (P a)) (q' a) (c' a) (x' a) (v a)) → (∀ s ∈ Set.Icc (0 : ℝ) 1, UU m (χ.colour i) x' v s ∈ O) →
    ∀ᶠ u' in 𝓝 (UU m (χ.colour i) x' v 1), h₀ u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g0 m (χ.colour i) (c i) (q i) (ξ u')
end Hub

/-- the hypotheses of the parts below: `VTX.UNIT_REGK` and the data -/
def Under (X : ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs)
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ a, P a → P a) (hs : ∀ a, IsSt (pcs cs (P a)) (pchi χ (P a)) (s' a)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)
    (R' : ∀ a, Reg (pcs cs (P a)) → Set ((P a → ℂ) → ℂ)) (Φ : ∀ a, VC (pcs cs (P a)) ≃ₜ VC (pcs cs (P a))) (z : B → ℂ) (p : ∀ a, (B → ℂ) → P a → ℂ) (q : B → (B → ℂ) → ℂ) (c : B → ℝ) (q' : ∀ a, P a → (P a → ℂ) → ℂ) (c' : ∀ a, P a → ℝ) (x' : ∀ a, (P a → ℝ) × ℂ → Reg (pcs cs (P a))), Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M), 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 1 ≤ m) (st : B → B) (hst : IsSt cs χ st) R Hb, IsBelts cs χ st m R Hb →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ a, P a → P a) (hs : ∀ a, IsSt (pcs cs (P a)) (pchi χ (P a)) (s' a)) κ τ, LINKM.LABELS cs χ st m i P s' κ τ → LINKM.CLUSTERS cs χ st m i P s' κ → ∀ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ),
    ∀ R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p → ∀ ω q c d x Hb' ω' q' c' d' x' C t₀ p₀, DV cs χ st m R Hb i P s' R' Φ z p ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ →
      X B W M cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x'

/-- **(HUB) THE FACET** -/
def UNIT_HUB : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∃ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j

/-- **(SECT) THE START SECTION** on the tube near `0`, with its formula -/
def UNIT_SECT : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j → ∀ ξ, IsSec cs z p ξ →
  ∃ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) ∧ IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A h₀

/-- **(WALL) THE WALLS OF THE START SECTION** -/
def UNIT_WALL : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j → ∀ ξ, IsSec cs z p ξ →
  ∀ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) → IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A h₀ → ∀ a l, WallU hM χ hm2 hst hP hs κ τ R Φ ξ h₀ a l

/-- **(SEED) THE VALUE AT THE VERTEX AND THE SEED** -/
def UNIT_SEED : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j → ∀ ξ, IsSec cs z p ξ →
  ∀ k : US P → ℂ, IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A k → NormK (cs := cs) k ∧ SeedK hM χ hm2 hst hP hs κ τ hF hW R Hb p Φ ξ k (bs (χ.colour i))

/-- **THE JOIN**: `START` from the parts -/
theorem start_of (h1 : UNIT_HUB) (h2 : UNIT_SECT) (h3 : UNIT_WALL) (h4 : UNIT_SEED) : UNIT_START := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst IH R Hb H hX i r P hP s' hs κ τ hL hC hF hW
  obtain ⟨R', Φ, z, t, p, hS, hLo, ω, q, c, d, x, Hb', ω', q', c', d', x', C, t₀, p₀, D⟩ := unitProof_DATA B W M cs hM hB χ m hm st hst IH R Hb H hX i r P hP s' hs
  refine ⟨R', Φ, z, t, p, hS, hLo, fun ξ hξ => ?_⟩
  obtain ⟨y', f', A', y, f, A, xl, j, U⟩ := h1 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D
  obtain ⟨h₀, a1, a2⟩ := h2 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ
  refine ⟨h₀, a1, h3 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ h₀ a1 a2, fun k hk => ?_⟩
  have hk0 : IsG0 hM χ hm2 hst hP hs κ τ Φ ξ q c q' c' x' A k := by
    obtain ⟨O, hO, h⟩ := a2
    have oT : IsOpen (TU M P) := by
      have : TU M P = ⋂ a, ⋂ b : P a, {u : US P | 0 < (CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b) (u a)).re} := by ext u; simp [TU]
      rw [this]
      exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (Complex.continuous_re.comp ((CLFOLDOPP.pr (F13.restrictMatrix M (P a)) (simpleRoot b)).continuous.comp (continuous_apply a)))
    obtain ⟨O', hO', o', z'⟩ := mem_nhds_iff.1 hk
    refine ⟨O ∩ O', inter_mem hO (o'.mem_nhds z'), fun v hv he => ?_⟩
    have h1 := he 1 ⟨zero_le_one, le_rfl⟩
    have huT : UU m (χ.colour i) x' v 1 ∈ TU M P := fun a l => (((hv a).2 1 ⟨zero_le_one, le_rfl⟩).1 l).1
    filter_upwards [h v hv fun s hs => (he s hs).1, o'.mem_nhds h1.2, oT.mem_nhds huT] with u' b1 b2 b3
    rw [hO' b2 b3]; exact b1
  obtain ⟨n1, n2⟩ := h4 B W M cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U ξ hξ k hk0
  refine ⟨n1, bs (χ.colour i), Or.inl ?_, n2⟩
  unfold bs LINKM.va; split_ifs <;> rfl
end RSTART
end

section
open Topology Filter

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.FUSSPL (IsPl Fw lv shk sgv)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_self g0 p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph pm FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.PERC (Joint jp)
open _root_.TUBE (Lab Vx)
open _root_.HOLM (FlatCo)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU regk_of
open K1.REGKSEAM
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section One
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

/-- **THE FACET OF ONE COMPONENT** -/
theorem comp_flat (hM : IsIrreducible M) (hm2 : 1 ≤ m) (hst : IsSt cs χ st) (s : ℤ) {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs} {Φ : VC cs ≃ₜ VC cs} (inv : ∀ (g : W) e, Φ (g • e) = g • Φ e) {x : (B → ℝ) → Reg cs} (hc : ContinuousOn x (Orth B))
    (anc : ∀ v ∈ Orth B, ∀ w, Lab χ st m (Joint χ st m s ∅) w → (∀ j, w (jp χ s ∅ j) = v j) → Hb (Joint χ st m s ∅) w = oc cs (x v))
    (sees : ∀ y f A xl, Fct χ st m (Joint χ st m s ∅) y f A → Enu χ st m (Joint χ st m s ∅) xl → ∀ (e : Reg cs) w, FlatCo cs χ st m (Joint χ st m s ∅) y A xl (Φ e.1) w → (∀ l, 0 < (w l).re) → ∀ v, Lab χ st m (Joint χ st m s ∅) v → (∀ l, v (xl l) = w l) → Hb (Joint χ st m s ∅) v = oc cs e) :
    ∃ y f A, Fct χ st m (Joint χ st m s ∅) y f A ∧ ∀ v ∈ Orth B, FlatCo cs χ st m (Joint χ st m s ∅) y A (jp χ s ∅) (Φ (x v).1) fun l => (v l : ℂ) := by
  classical
  have hm : 1 ≤ m := by omega
  have hC := PERC.joint_cl hM χ hm hst s ∅
  have hE := ODDEND.jp_enu hM χ hm hst s ∅
  obtain ⟨y, f, hA0, -⟩ := fct_ex hM χ hm hst hC 1 0
  obtain ⟨A, hAe⟩ : ∃ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set _) = fac χ st m (Joint χ st m s ∅) 1 0 := ⟨(A_fin hM χ hst hA0).toFinset, by simp⟩
  rw [← hAe] at hA0
  have hF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ hm hst).2 (fct_mem χ hM hm hst hA0)
  let pt : (B → ℝ) → VC cs := fun v => toVC cs (VBELT.pA hM χ hm2 hst hF y (jp χ s ∅) fun l => (v l : ℂ))
  have pc : Continuous pt := (VBELT.tpA_cont hM χ hm2 hst hF y (jp χ s ∅)).comp (by fun_prop : Continuous fun v : B → ℝ => fun l => (v l : ℂ))
  have pf : ∀ v ∈ Orth B, FlatCo cs χ st m (Joint χ st m s ∅) y (A : Set _) (jp χ s ∅) (pt v) fun l => (v l : ℂ) := fun v hv => VBELT.pA_flat hM χ hm2 hst hF hA0 hE fun l => by simpa using (hv l).le
  have pr : ∀ v ∈ Orth B, pt v ∈ Reg cs := fun v hv => by
    obtain ⟨D, h1, h2, h3⟩ := VBELT.pA_at hM χ hm2 hst hF hA0 hE (w := fun l => (v l : ℂ)) fun l => by simpa using (hv l).le
    rw [GLUEM.reg_iff, LinearEquiv.symm_apply_apply]
    refine off_int hM χ hm2 hst ((mem_Fs hM χ hm hst).1 hF) fun a ha => ?_
    obtain ⟨l, rfl⟩ := VBELT.vt_sur hM χ hst hA0 hE ha
    refine lt_of_lt_of_eq ?_ (h2 l).symm
    simpa using hv l
  have ir : ∀ e, e ∈ Reg cs → Φ.symm e ∈ Reg cs := fun e he t ht h => he t ht (by
    have := congrArg Φ h; rwa [inv, Φ.apply_symm_apply] at this)
  let e₁ : (B → ℝ) → Reg cs := fun v => if h : pt v ∈ Reg cs then ⟨Φ.symm (pt v), ir _ h⟩ else x v
  have e1 : ∀ v ∈ Orth B, (e₁ v).1 = Φ.symm (pt v) := fun v hv => by simp only [e₁, dif_pos (pr v hv)]
  have ec : ContinuousOn e₁ (Orth B) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (Φ.symm.continuous.comp pc).continuousOn.congr fun v hv => e1 v hv
  obtain ⟨g, hg⟩ := one_g hM χ (S := Orth B) orth_conv.isPreconnected ⟨fun _ => 1, fun _ => one_pos⟩ ec hc fun v hv => by
    obtain ⟨w, w1, w2, -⟩ := LIFTM.lab_of hM χ hst hC hE fun l => (v l : ℂ)
    rw [← anc v hv w w1 w2]
    refine (sees y f A (jp χ s ∅) hA0 hE (e₁ v) (fun l => (v l : ℂ)) ?_ (fun l => by simpa using hv l) w w1 w2).symm
    rw [e1 v hv, Φ.apply_symm_apply]; exact pf v hv
  have key : ∀ v ∈ Orth B, Φ (x v).1 = g • pt v := fun v hv => by
    rw [hg v hv, show (g • e₁ v).1 = g • (e₁ v).1 from rfl, inv, e1 v hv, Φ.apply_symm_apply]
  have hA1 := FLATCHARTS.fct_W χ g hA0
  refine ⟨_, _, _, hA1, fun v hv => ?_⟩
  have h1 := (flat5 hM χ hm2 hst).1 g
  obtain ⟨D, a1, a2, a3⟩ := VBELT.pA_at hM χ hm2 hst hF hA0 hE (w := fun l => (v l : ℂ)) fun l => by simpa using (hv l).le
  have hz : VBELT.pA hM χ hm2 hst hF y (jp χ s ∅) (fun l => (v l : ℂ)) ∈ Stc χ st m A := by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, a1⟩
  obtain ⟨b1, b2⟩ := h1 _ A hz
  have hi : ((img (Wa cs g) A : Finset _) : Set (Set ((ℤ × B) × (B →₀ ℝ)))) = Wa cs g '' (A : Set _) := by rw [img_eq, Finset.coe_image]
  rw [← hi] at hA1 ⊢
  have h2 := VBELT.flatCo hM χ hm2 hst hA1 hE b1
  have h3 : toVC cs (FUSSRAY.wL cs g (VBELT.pA hM χ hm2 hst hF y (jp χ s ∅) fun l => (v l : ℂ))) = Φ (x v).1 := by
    rw [key v hv]
    apply (toVC cs).symm.injective
    rw [GLUEM.symm_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [h3] at h2
  convert h2 using 1
  funext l
  have h4 := b2 _ (VBELT.vt_mem χ hA0 hE l)
  have h5 : cl χ st m (jp χ s ∅ l) (F16.CoxeterSystem.geometricRepresentation cs g (y (jp χ s ∅ l))) = Wa cs g (VBELT.vt χ st m y (jp χ s ∅) l) := (Wa_cl χ g _ _).symm
  rw [h5, h4, VBELT.QU_at hM χ hm2 hst, a2 l, a3 l]; simp
end One

section Two
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}

theorem unitProof_HUB : UNIT_HUB := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D
  have hm1 : 1 ≤ m := hm.pos
  have hs1 : (if χ.colour i then (-1 : ℤ) else 0) = bs (χ.colour i) := rfl
  have hva : va χ i = (bs (χ.colour i), i) := by unfold LINKM.va bs; split_ifs <;> rfl
  have hstrip : sgc m (χ.colour i) ∈ Strip m := by
    have hh : ∀ k ≤ m, centre m k ∈ Strip m := fun k hk => by
      show |(centre m k).im| < _
      have h2 : (centre m k).im = ((k : ℝ) - (m : ℝ) / 2) * Real.pi := by unfold ODDPLAN.centre; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h3 : (k : ℝ) ≤ m := by exact_mod_cast hk
      have h4 : (0 : ℝ) ≤ k := k.cast_nonneg
      have p0 := Real.pi_pos
      rw [h2, abs_lt]; constructor <;> nlinarith
    exact hh _ (by split_ifs <;> omega)
  choose y' f' A' h1 h2 using fun a => comp_flat (hP.irr a) hm2 (hs a) (bs (χ.colour i)) (Hb := Hb' a) (Φ := Φ a) (hS.hol a).2.1 (x := fun v => x' a (v, sgc m (χ.colour i)))
    ((D.bd' a).lift.1.comp (by fun_prop) fun v hv => ⟨hv, hstrip⟩) (fun v hv w w1 w2 => (D.bd' a).anc v hv w w1 (fun j hj => by
      have := w2 j; rwa [jp_f _ hj] at this) fun j hj => by
      have := w2 j; rwa [jp_t _ hj] at this) (fun y f A xl a1 a2 e w a3 a4 v a5 a6 => D.sees a _ y f A xl a1 a2 e w a3 a4 v a5 a6)
  have hFc : ∀ a, A' a ∈ Fcs (pchi χ (P a)) (s' a) m := fun a => fct_mem _ (hP.irr a) hm1 (hs a) (h1 a)
  obtain ⟨k1, k2, k3⟩ := hF 1
  obtain ⟨b1, b2⟩ := k1.mapsTo hFc
  obtain ⟨C₀, y, f, hA⟩ := fcs_ex hM χ hm1 hst b1
  -- the cluster of the star
  have hJ' : ∀ a, IsCl (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) := fun a => (h1 a).clu
  have hCs : LINKM.CStar χ st m i κ (fun a => Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) = Joint χ st m (bs (χ.colour i)) ∅ := by
    have := hC.2 0 (Nat.zero_le _)
    rw [hva] at this
    simp only [joint_pg]
    exact this
  have hC0 : C₀ = Joint χ st m (bs (χ.colour i)) ∅ := by
    rw [← hCs]
    ext a; constructor
    · intro ha
      have h3 := (hA.vec _).2 ⟨a, ha, rfl⟩
      rcases h3 with h3 | ⟨e, w, he, h3⟩
      · left
        have h4 := cl_self hM χ hst (m := m) a (y a)
        rw [h3] at h4
        obtain ⟨k, h5, -⟩ := cl_sl h4
        exact ⟨k, h5⟩
      · right
        have h4 := cl_self hM χ hst (m := m) a (y a)
        rw [h3] at h4
        obtain ⟨⟨u, v⟩, h5, h6⟩ := h4
        obtain ⟨a₁, h7, rfl⟩ := ((h1 e).vec _).1 he
        obtain ⟨k, h8, -⟩ := cl_sl h5
        refine ⟨e, u, ?_, (congrArg Prod.fst h6).symm⟩
        rw [h8]; exact (h1 e).clu.1.sh _ h7 k
    · rintro (h3 | ⟨e, u, hu, rfl⟩)
      · obtain ⟨b, hb, h4⟩ := (hA.vec _).1 b2
        have h5 := cl_self hM χ hst (m := m) (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
        rw [show cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i)) = _ from h4] at h5
        obtain ⟨k, h6, -⟩ := cl_sl h5
        obtain ⟨k', rfl⟩ := h3
        rw [h6]; exact hA.clu.1.sh _ (hA.clu.1.sh _ hb k) k'
      · have h4 : ph cs i κ τ 1 e (cl (pchi χ (P e)) (s' e) m u (y' e u)) ∈ Star χ st m i κ τ 1 A' := Or.inr ⟨e, _, ((h1 e).vec _).2 ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨b, hb, h5⟩ := (hA.vec _).1 h4
        have h6 : pm cs i κ τ 1 e (u, y' e u) ∈ cl χ st m b (y b) := by rw [← h5]; exact ⟨_, cl_self (hP.irr e) _ (hs e) _ _, rfl⟩
        obtain ⟨k, h7, -⟩ := cl_sl h6
        show κ e u ∈ C₀
        rw [h7]; exact hA.clu.1.sh _ hb k
  subst hC0
  obtain ⟨A, hAe⟩ : ∃ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set _) = Star χ st m i κ τ 1 A' := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  have hji : jp χ (bs (χ.colour i)) ∅ i = va χ i := by
    rw [hva]; unfold PERC.jp bs; cases h : χ.colour i <;> simp
  refine ⟨y', f', A', y, f, A, jp χ (bs (χ.colour i)) ∅, i, h1, h2, hAe, by rw [hAe]; exact hA, ODDEND.jp_enu hM χ hm1 hst _ _, ?_, hji⟩
  obtain ⟨b, hb, h4⟩ := (hA.vec _).1 b2
  have h5 := cl_self hM χ hst (m := m) (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
  rw [show cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i)) = _ from h4] at h5
  obtain ⟨k, h6, h7⟩ := cl_sl h5
  rw [map_one] at h7
  have h8 := tw_all hM χ hst hA.clu.1 hA.tw hb (k := k)
  rw [h6, h8, ← h7]; rfl
end Two
end RSTART
end

section
open Topology Filter

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.VROT (lam)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU regk_of
open K1.REGKSEAM
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

section S
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {st : B → B}
end S
end RSTART
end

section
open Topology Filter

namespace RSTART
open _root_.RSTART hiding IsG0 UNIT_HUB UNIT_SECT UNIT_SEED UNIT_WALL UNIT_XI Under comp_flat start_of unitProof_HUB unitProof_XI
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLFOLDOPP
open _root_.CLHALF hiding Good
open _root_.FUSSPL (IsPl Fw lv shk)
open _root_.VIII11M hiding GK_one G_inv K_inv K_row cl_self g0 p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FLATCHARTS hiding GH_one LK_card MP QL_eq QL_re QU_at QU_eq QU_im RP Stc_eq Std_eq UNIT_FLATCH3 cf_S chg22 crd_all fac_Psi fan_Psi fct_S fixA fixB fix_iff' flat2 flat3 flat4 flat5 flipA flipA_ex flipB flipB_ex flip_rot fsum_V gV_S gV_W gV_row hV_row lk_RF lk_WF mem_Psi mono_eq off_ex off_int push1 push2 rf_nf rot12 tau_iff unitProof_FLATCH3 wallA wallB y_span
open K1.FLATCHARTS
open _root_.LINKM (Star ph FACETS va vt)
open _root_.FUSSLINK (em pcs pchi Comps)
open _root_.OBEDGE (tube)
open _root_.VEDGE (Dat Sec)
open _root_.VROT (lam turn)
open _root_.ODDPLAN hiding beltsP_std cover_ge_two family_of_clusters germ_ge_two goal_odd_pair goal_pkg plan_pkg
open K1.ODDPLAN
open _root_.VTX hiding AtL RegK RegK.ev RegK.inv SeedK UNIT_ASM UNIT_DATM UNIT_EXT UNIT_FEQ UNIT_MOVE UNIT_REGK tt
open K1.VTX
open _root_.REGKSEAM hiding Sc UNIT_GENI UNIT_START WallU regk_of
open K1.REGKSEAM
attribute [local instance] FUSSLINK.setFin
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- **(XI) `ξ` OF A GOOD POINT IS IN THE TUBE, WITH THE VALUES.** For all `u` near `0` such that, for each component, `u_a` and `e^(iφ_a) u_a` are in the sector `SecA (KK m)`: `ξ(u)` is in the chamber tube of `W`, and `c_l q_l(ξ u) = c'_l q'_l(u_a)` for each node `l` of `P_a` -/
def UNIT_XI : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ ξ, IsSec cs z p ξ →
  ∀ᶠ u in 𝓝 (0 : US P), (∀ a, u a ∈ SecA (F13.restrictMatrix M (P a)) (KK m) ∧ Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) • u a ∈ SecA (F13.restrictMatrix M (P a)) (KK m)) →
    ξ u ∈ tube M ∧ ∀ a, ∀ l : P a, (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a)

section N
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
end N

theorem unitProof_XI : UNIT_XI := by
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D ξ hξ
  have hm1 : 1 ≤ m := hm.pos
  set K : ℝ := KK m + 1 with hKd
  have hK : 0 < K := by have := KK_pos m; linarith
  obtain ⟨k, k0, hfr⟩ := D.frame
  -- the angles
  have hCi : C.im = if χ.colour i then -(Real.pi * m / 2) else 0 := by
    rw [D.hC, Complex.add_im, Complex.ofReal_im, zero_add]; exact ctr_im' _
  have p0 := Real.pi_pos
  have hCa : |C.im| ≤ Real.pi * m / 2 := by
    rw [hCi]; split_ifs
    · rw [abs_neg, abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  have hang : ∀ a, ang χ m i (P a) = C.im / kap χ m - C.im / kap (pchi χ (P a)) m := fun a => by
    unfold ang; rw [hCi]; split_ifs <;> ring
  -- the small number
  obtain ⟨μ, m0, m1, m2, m3⟩ : ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ μ * (1 + K) < 1 ∧ μ * (1 + k) < k := by
    refine ⟨min (1 / (2 * (1 + K))) (k / (2 * (1 + k))), lt_min (by positivity) (by positivity), ?_, ?_, ?_⟩
    · refine (min_le_left _ _).trans_lt ?_
      rw [div_lt_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  have ht : ∀ a, 0 < t₀ a := fun a => (D.dat.loc a).pos
  have hl0 : lam χ m C ≠ 0 := VROT.lam_ne _
  have hli : lam χ m (-C) * lam χ m C = 1 := by unfold VROT.lam; rw [← Complex.exp_add]; ring_nf; simp
  -- continuity at 0
  have c0 : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have w0 : Tendsto (fun u => lam χ m (-C) • ξ u) (𝓝 0) (𝓝 (cv (ω i))) := by
    have := c0.const_smul (lam χ m (-C))
    rwa [D.hz, smul_smul, hli, one_smul] at this
  have e1 := w0.eventually (eventually_all.2 fun a => (D.dat.loc a).ratio' (ε := t₀ a * μ / 2) (by have := ht a; positivity))
  have e2 := c0.eventually hfr
  have e3 := hξ.an.eventually_analyticAt
  have e4 : ∀ᶠ u in 𝓝 (0 : US P), 0 < (pr M (simpleRoot i) (ξ u)).re := by
    have h1 : 0 < (pr M (simpleRoot i) z).re := by
      rw [D.hz, map_smul, VEDGE.om_val D.bd.wt i, ite_eq_left rfl, smul_eq_mul, mul_one, lam_polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      exact mul_pos (Real.exp_pos _) (KK_ang (ang_le hM χ hCa)).1
    exact ((Complex.continuous_re.comp (pr M (simpleRoot i)).continuous).continuousAt.tendsto.comp c0).eventually (lt_mem_nhds h1)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and hξ.sec))))
  -- the factor between the root forms
  have hA : ∀ u ∈ Metric.ball (0 : US P) δ, ∀ a (l : P a), ‖(t₀ a : ℂ) * pr M (simpleRoot l.1) (lam χ m (-C) • ξ u) - (lam (pchi χ (P a)) m C)⁻¹ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ ≤ μ * ‖(lam (pchi χ (P a)) m C)⁻¹ * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)‖ := fun u hu a l => by
    obtain ⟨h1, -, -, -, h5⟩ := hδ u hu
    have h6 := h5 a
    rw [D.hp] at h6
    have h7 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a) = lam (pchi χ (P a)) m C * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (p₀ a (lam χ m (-C) • ξ u)) := by
      rw [← h6]; unfold VROT.turn; rw [map_smul, smul_eq_mul]
    rw [h7, inv_mul_cancel_left₀ (VROT.lam_ne _)]
    exact pert (ht a) m0 m1 (h1 a l)
  -- the open convex cone
  let F : (Σ a, P a) × Bool × Bool → US P → ℝ := fun n u =>
    K * ((if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1)).re + (if n.2.2 then 1 else -1) * ((if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1)).im
  have Fc : ∀ n, Continuous (F n) := fun n => by
    have h1 : Continuous fun u : US P => (if n.2.1 then Complex.exp ((ang χ m i (P n.1.1) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1) := continuous_const.mul ((pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2)).continuous.comp (continuous_apply _))
    exact (continuous_const.mul (Complex.continuous_re.comp h1)).add (continuous_const.mul (Complex.continuous_im.comp h1))
  have Fl : ∀ n (s s' : ℝ) (u u' : US P), F n (s • u + s' • u') = s * F n u + s' * F n u' := fun n s s' u u' => by
    have h1 : pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) ((s • u + s' • u') n.1.1) = (s : ℂ) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u n.1.1) + (s' : ℂ) * pr (F13.restrictMatrix M (P n.1.1)) (simpleRoot n.1.2) (u' n.1.1) := by
      have h2 : (s • u + s' • u') n.1.1 = (s : ℂ) • u n.1.1 + (s' : ℂ) • u' n.1.1 := by funext j; simp
      rw [h2, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [F]; rw [h1, mul_add, mul_left_comm, mul_left_comm _ (s' : ℂ), Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]; ring
  let G : Set (US P) := {u | ∀ n, 0 < F n u}
  have Go : IsOpen G := by
    have : G = ⋂ n, {u | 0 < F n u} := by ext u; simp [G]
    rw [this]; exact isOpen_iInter_of_finite fun n => isOpen_lt continuous_const (Fc n)
  have Gc : Convex ℝ G := fun u hu u' hu' s s' h0 h0' h1 n => by
    rw [Fl]
    rcases h0.eq_or_lt with h2 | h2
    · have : s' = 1 := by linarith
      rw [← h2, this, zero_mul, zero_add, one_mul]; exact hu' n
    · exact add_pos_of_pos_of_nonneg (mul_pos h2 (hu n)) (mul_nonneg h0' (hu' n).le)
  have Gi : ∀ u, u ∈ G ↔ ∀ a (l : P a) (b : Bool), 0 < ((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re ∧
      |((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).im| < K * ((if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * pr (F13.restrictMatrix M (P a)) (simpleRoot l) (u a)).re := fun u => by
    constructor
    · intro h a l b
      have h1 := h ⟨⟨a, l⟩, b, true⟩
      have h2 := h ⟨⟨a, l⟩, b, false⟩
      simp only [F, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h1 h2
      refine ⟨(mul_pos_iff_of_pos_left hK).1 (by linarith), abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · rintro h ⟨⟨a, l⟩, b, s⟩
      obtain ⟨h1, h2⟩ := h a l b
      obtain ⟨h3, h4⟩ := abs_lt.1 h2
      cases s
      · simp only [F, Bool.false_eq_true, ite_false, neg_one_mul]; linarith
      · simp only [F, ite_true, one_mul]; linarith
  -- the image is in the tube
  have hT : ∀ u ∈ G ∩ Metric.ball 0 δ, ξ u ∈ tube M := fun u hu j => by
    by_cases hj : j = i
    · subst hj; exact (hδ u hu.2).2.2.2.1
    · obtain ⟨a, ha⟩ := (hP.cover j).1 (by simpa using hj)
      have h1 := hA u hu.2 a ⟨j, ha⟩
      obtain ⟨h2, h3⟩ := (Gi u).1 hu.1 a ⟨j, ha⟩ true
      simp only [ite_true] at h2 h3
      set β := pr (F13.restrictMatrix M (P a)) (simpleRoot (⟨j, ha⟩ : P a)) (u a)
      set r₁ := Real.exp (C.re / kap (pchi χ (P a)) m) with hr₁
      set r₂ := Real.exp (C.re / kap χ m) with hr₂
      have r1 : 0 < r₁ := Real.exp_pos _
      have r2 : 0 < r₂ := Real.exp_pos _
      have h4 : Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) * β = (r₁ : ℂ) * (Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) * ((lam (pchi χ (P a)) m C)⁻¹ * β)) := by
        rw [lam_polar, hang, Complex.ofReal_sub, sub_mul, Complex.exp_sub, mul_inv]
        have : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 r1.ne'
        rw [← hr₁]; field_simp
      rw [h4, Complex.re_ofReal_mul] at h2 h3
      rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos r1] at h3
      have h5 := pert_re (v := Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I)) (ht a) hK (Complex.norm_exp_ofReal_mul_I _) m2 m0 h1 ((mul_pos_iff_of_pos_left r1).1 h2) (lt_of_mul_lt_mul_left (by linarith) r1.le)
      have h6 : pr M (simpleRoot j) (ξ u) = (r₂ : ℂ) * (Complex.exp (((C.im / kap χ m : ℝ) : ℂ) * Complex.I) * pr M (simpleRoot j) (lam χ m (-C) • ξ u)) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, ← lam_polar, ← mul_assoc, mul_comm (lam χ m C), hli, one_mul]
      show 0 < (pr M (simpleRoot j) (ξ u)).re
      rw [h6, Complex.re_ofReal_mul]; exact mul_pos r2 h5
  have hT' : ∀ u ∈ G, ∀ a, u a ∈ tube (F13.restrictMatrix M (P a)) := fun u hu a l => by
    have := ((Gi u).1 hu a l false).1
    simpa using this
  -- a point in the frame sector
  let y : US P := fun a => lam (pchi χ (P a)) m C • cv (VEDGE.rh (ω' a))
  have yv : ∀ a (l : P a) (s : ℝ), pr (F13.restrictMatrix M (P a)) (simpleRoot l) (((s : ℂ) • y) a) = (s : ℂ) * lam (pchi χ (P a)) m C := fun a l s => by
    show pr _ _ ((s : ℂ) • lam (pchi χ (P a)) m C • cv (VEDGE.rh (ω' a))) = _
    have h1 : pr (F13.restrictMatrix M (P a)) (simpleRoot l) (cv (VEDGE.rh (ω' a))) = 1 := by
      rw [CLHREAL.pr_cv, VEDGE.rh_val (D.bd' a).wt l, Complex.ofReal_one]
    rw [map_smul, map_smul, h1]; simp
  have yG : ∀ s : ℝ, 0 < s → (s : ℂ) • y ∈ G := fun s hs => (Gi _).2 fun a l b => by
    rw [yv, lam_polar]
    set r₁ := Real.exp (C.re / kap (pchi χ (P a)) m)
    have r1 : 0 < r₁ := Real.exp_pos _
    obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, |θ| ≤ Real.pi * m / (2 * ((m : ℝ) + 1)) ∧ (if b then Complex.exp ((ang χ m i (P a) : ℂ) * Complex.I) else 1) * ((s : ℂ) * ((r₁ : ℂ) * Complex.exp (((C.im / kap (pchi χ (P a)) m : ℝ) : ℂ) * Complex.I))) = ((s * r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      cases b
      · exact ⟨_, ang_le (hP.irr a) (pchi χ (P a)) hCa, by simp only [Bool.false_eq_true, ite_false, one_mul]; push_cast; ring⟩
      · refine ⟨_, ang_le hM χ hCa, ?_⟩
        simp only [ite_true]
        rw [hang, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        have := Complex.exp_ne_zero (((C.im / kap (pchi χ (P a)) m : ℝ) : ℂ) * Complex.I)
        rw [Complex.ofReal_mul]; field_simp
    obtain ⟨h3, h4⟩ := KK_ang h1
    rw [h2, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_mul, abs_of_pos (mul_pos hs r1)]
    refine ⟨mul_pos (mul_pos hs r1) h3, ?_⟩
    rw [mul_left_comm]; exact mul_lt_mul_of_pos_left (by rw [hKd]; linarith) (mul_pos hs r1)
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 < s ∧ (s : ℂ) • y ∈ Metric.ball (0 : US P) δ := by
    have h1 : Tendsto (fun s : ℝ => (s : ℂ) • y) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (s : ℂ) • y) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • y)) := (by fun_prop : Continuous fun s : ℝ => (s : ℂ) • y).tendsto 0
      rw [Complex.ofReal_zero, zero_smul] at this; exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h2, h3⟩ := ((h1.eventually (Metric.ball_mem_nhds _ δ0)).and self_mem_nhdsWithin).exists
    exact ⟨s, h3, h2⟩
  have hN : IsOpen (G ∩ Metric.ball 0 δ) := Go.inter Metric.isOpen_ball
  have hy : (s : ℂ) • y ∈ G ∩ Metric.ball 0 δ := ⟨yG s s0, hs⟩
  -- near this point the frame equality holds
  have hnear : ∀ᶠ u in 𝓝 ((s : ℂ) • y), ∀ a (l : P a), (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a) := by
    have h1 : ContinuousAt ξ ((s : ℂ) • y) := (hδ _ hs).2.2.1.continuousAt
    have h2 : ∀ j, j ≠ i → 0 < (pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).re ∧ |(pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).im| < k * (pr M (simpleRoot j) (lam χ m (-C) • ξ ((s : ℂ) • y))).re := fun j hj => by
      obtain ⟨a, ha⟩ := (hP.cover j).1 (by simpa using hj)
      have h3 := hA _ hs a ⟨j, ha⟩
      rw [yv, mul_comm (s : ℂ), inv_mul_cancel_left₀ (VROT.lam_ne _)] at h3
      exact pert_sec (ht a) k0 s0 m3 m1 m0 h3
    have h4 : ∀ᶠ u in 𝓝 ((s : ℂ) • y), ∀ j, j ≠ i → 0 < (pr M (simpleRoot j) (lam χ m (-C) • ξ u)).re ∧ |(pr M (simpleRoot j) (lam χ m (-C) • ξ u)).im| < k * (pr M (simpleRoot j) (lam χ m (-C) • ξ u)).re := by
      refine eventually_all.2 fun j => ?_
      by_cases hj : j = i
      · exact Eventually.of_forall fun u h => absurd hj h
      · have h5 : ContinuousAt (fun u => pr M (simpleRoot j) (lam χ m (-C) • ξ u)) ((s : ℂ) • y) := ((pr M (simpleRoot j)).continuous.comp (continuous_const_smul (lam χ m (-C)))).continuousAt.comp h1
        have h6 := (Complex.continuous_re.continuousAt.comp h5)
        have h7 := (Complex.continuous_im.continuousAt.comp h5).abs
        filter_upwards [h6.eventually (lt_mem_nhds (h2 j hj).1), h7.eventually_lt (h6.const_mul k) (h2 j hj).2] with u a1 a2 _
        exact ⟨a1, a2⟩
    filter_upwards [h4, Metric.isOpen_ball.mem_nhds hs] with u h5 h6 a l
    obtain ⟨-, h7, -, -, h8⟩ := hδ u h6
    have h9 := ((h7 fun j hj => ⟨(h5 j hj).1, (h5 j hj).2.le⟩).2 a).2 l
    rwa [h8 a] at h9
  -- the identity theorem
  have key : ∀ u ∈ G ∩ Metric.ball 0 δ, ∀ a (l : P a), (c l.1 : ℂ) * q l.1 (ξ u) = (c' a l : ℂ) * q' a l (u a) := fun u hu a l => by
    have a1 : AnalyticOnNhd ℂ (fun u : US P => (c l.1 : ℂ) * q l.1 (ξ u)) (G ∩ Metric.ball 0 δ) := fun u hu =>
      analyticAt_const.mul ((((D.bd.edge.1 l.1).1 _ (hT u hu)).1).comp (hδ u hu.2).2.2.1)
    have a2 : AnalyticOnNhd ℂ (fun u : US P => (c' a l : ℂ) * q' a l (u a)) (G ∩ Metric.ball 0 δ) := fun u hu =>
      analyticAt_const.mul (AnalyticAt.comp (g := q' a l) (f := fun u : US P => u a) ((((D.bd' a).edge.1 l).1 _ (hT' u hu.1 a)).1) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun a : Fin r => P a → ℂ) a).analyticAt u))
    exact a1.eqOn_of_preconnected_of_eventuallyEq a2 (Gc.inter (convex_ball _ _)).isPreconnected hy (hnear.mono fun u h => h a l) hu
  filter_upwards [Metric.ball_mem_nhds (0 : US P) δ0] with u hu h
  have hG : u ∈ G := (Gi u).2 fun a l b => by
    have hst : ∀ {w : ℂ}, 0 < w.re ∧ |w.im| ≤ KK m * w.re → 0 < w.re ∧ |w.im| < K * w.re := fun h => ⟨h.1, by rw [hKd]; nlinarith [h.1, h.2]⟩
    cases b
    · simp only [Bool.false_eq_true, ite_false, one_mul]; exact hst ((h a).1 l)
    · have := (h a).2 l
      rw [map_smul, smul_eq_mul] at this
      simp only [ite_true]; exact hst this
  exact ⟨hT u ⟨hG, hu⟩, key u ⟨hG, hu⟩⟩
end RSTART
end
end K1
