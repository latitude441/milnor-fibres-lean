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
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unusedFintypeInType false

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology

section Defs
variable {B : Type*} [Fintype B] [DecidableEq B]
end Defs

section Stars
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE walls
open K1.TUBE
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}
end Stars

section Level
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Good act_rot
open _root_.CLFOLDOPP hiding vc_inj
open _root_.FUSSPL (IsPl Fw dv)
open _root_.VIII11M (IsCl Fcs)
open _root_.FIVEFLIPS (Rem)
open _root_.PERC (Joint)
open _root_.TUBE (Lab FamC FamF InvF Same RotM FlatM)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsEdgeBasism)

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
end Defs
end Level
end ODDEND

section

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology RAY

section Core
variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*}
variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q C S : ℝ → X → X}
end Core
end ODDEND
end

section

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology RAY

section Core
variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q C S : ℝ → X → X}
variable {σ : ℝ} {k : B} {A : Finset B} {c : B → B → ℝ} {d : ℝ} {f f' g g' : (B → ℂ) → X}
end Core
end ODDEND
end

section

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology RAY
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE walls
open K1.TUBE

section Defs
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}
end Defs

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D D' : Set (ℤ × B)} {b b' v : ℤ × B} {x : B → ℤ × B} {c : ℤ × B → ℝ} {i k : B}
variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Γ : Set (ℤ × B) → (ℤ × B → ℂ) → X} {d : ℝ}
end A
end ODDEND
end

section

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology RAY
open F1 F16 FUSSPL
open _root_.VIII11M hiding GK_one G_inv K_inv K_row p114 sign_law tb_basis transp two_h
open K1.VIII11M
open _root_.FIVEFLIPS hiding K_vec UNIT_FIVEFLIPS1 flip1 g_nonneg link_ex next_ex next_link unitProof_FIVEFLIPS1
open K1.FIVEFLIPS
open _root_.PERC hiding flips perc_all percs percs_all unitProof_PERC
open K1.PERC
open _root_.TUBE hiding percf unitProof_TUBE walls
open K1.TUBE

section A
open Classical
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}
variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {C D D' : Set (ℤ × B)} {b b' v : ℤ × B} {x : B → ℤ × B} {c : ℤ × B → ℝ} {i k : B}
variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q CC SS : ℝ → X → X} {Γ : ℤ × B → Set (ℤ × B) → (ℤ × B → ℂ) → X} {d : ℤ × B → ℝ} {F : (ℤ × B → ℂ) → X}

include hM hm hst in
/-- **THE FULL TUBES OF ALL CLUSTERS**, rank at least three, every level `m`. Given: a flat system with the flow, the scaling and the rotation; a star at each label that sees the joints; the tubes of the belt clusters, seen by the stars. -/
theorem all_tubes (hB : 3 ≤ Fintype.card B) (hF : FlatSys Fl) (hL : LinSys Fl) (hC : ActSys Fl flA CC) (hSc : ActSys Fl scA SS) (hQ : ActSys Fl roA Q) (hS : ∀ v, IsPl χ v → Star χ st m Fl v (d v) (Γ v)) (hJ : ∀ v, IsPl χ v → StarJ χ st m v (d v) (Γ v))
    {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → X} (hb : Belt χ st m Fl (fun x y => y = Q (Real.pi / 2) x) d Γ Hb) :
    ∃ H, FamC χ st m (fun x y => y = Q (Real.pi / 2) x) (fun Φ => ∀ w ∈ RP B, Fl Φ w) {C | IsCl χ st m C} H ∧ (∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅)) ∧ ∀ C, IsCl χ st m C → Good χ st m Fl d Γ C (H C) := by
  have hgb := good_belt hM χ hm hst hF hL hQ hS hJ hb
  have hjall : ∀ s J, ∃ F, Good χ st m Fl d Γ (Joint χ st m s J) F := fun s J => by
    obtain ⟨c, hc⟩ := bc_ex hM χ hm s
    refine good_joint hM χ hm hst (by omega) hF hL hC hSc hQ hS hJ hc ?_ (fun s => ⟨_, hgb s⟩) J
    obtain ⟨i, hi⟩ := col_ex hM χ (by omega) (s + 1)
    exact ⟨i, fun h => pl_dis χ h hi⟩
  obtain ⟨-, hP⟩ := unitProof_PERC cs hM χ m hm
  obtain ⟨-, -, -, hP, -⟩ := hP st hst
  have hall : ∀ C, IsCl χ st m C → ∃ F, Good χ st m Fl d Γ C F := by
    refine hP {C | ∃ F, Good χ st m Fl d Γ C F} hjall ?_
    rintro C hCl a ha b hb a' b' hab - - - na nb - - ⟨F₁, h1⟩ ⟨F₂, h2⟩
    obtain ⟨c₁, w1⟩ := wallC_ex hM χ hm hst hCl ha na
    obtain ⟨c₂, w2⟩ := prev_wall hM χ hm hst hCl hb nb
    exact good_step hM χ hm hst hB hF hL hC hSc hQ hS w1 w2 hab h1 h2
  haveI : Nonempty X := ⟨Hb ∅ fun _ => 0⟩
  choose! F hF' using hall
  let H : Set (ℤ × B) → (ℤ × B → ℂ) → X := fun C => if ∃ s, C = Joint χ st m s ∅ then Hb C else F C
  have hH : ∀ C, IsCl χ st m C → Good χ st m Fl d Γ C (H C) := fun C hC => by
    by_cases h : ∃ s, C = Joint χ st m s ∅
    · have : H C = Hb C := by simp only [H, h, ite_true]
      rw [this]; obtain ⟨s, rfl⟩ := h; exact hgb s
    · have : H C = F C := by simp only [H, h, ite_false]
      rw [this]; exact hF' C hC
  refine ⟨H, ⟨fun C hC x hx => (hH C hC).1 x hx, ?_⟩, fun s => ?_, hH⟩
  · intro C hC C' hC' b b' c hw p p' hp hp' h1 h2 h3 h4 h5
    obtain ⟨x₀, hx₀⟩ := enu_ex hM χ hm hst hC
    obtain ⟨i, hi, -⟩ := hx₀.2 b hw.mem
    have hx := enu_lift hM χ hst hx₀ hw.mem hi
    have hxi : Function.update x₀ i b i = b := Function.update_self _ _ _
    set x := Function.update x₀ i b
    obtain ⟨f, f', a1, a2, a3, a4, a5⟩ := good_fit hM χ hm hst (by omega) hF hL hQ hS hw (hH C hC) (hH C' hC') hx hxi
    have hfl := (flp_iff hM χ hm hst hw hx hxi hp hp').1 ⟨h1, h2⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := wc_facts hM χ hm hst hw
    have him : ∀ a ∈ C', 0 < (p' a).im := fun a ha => by
      by_cases hba : SL χ st m b' a
      · rw [lab_SL hM χ hst hC'.1 hp' g2 hba, h1]; simpa using h4
      · exact h5 a (by rw [← g3]; exact ⟨ha, hba⟩)
    have e1 := a3 p hp h3
    have e2 := a4 (fun a => -Complex.I * p' a) (fun a ha => by show _ * _ = _ * _; rw [hp' a ha]) (fun a ha => by simpa using him a ha)
    have hwT : (fun j => p (x j)) ∈ Tb (Pos B) (KS 1 {i} fun j _ => c (x j)) := by
      refine ⟨fun j => h3 _ (hx.1 j), fun k hk => ?_, fun e he => ?_⟩
      · obtain rfl := Finset.mem_singleton.1 hk
        show 1 * (p (x k)).im < 0; rw [hxi]; linarith
      · have he : e ≠ i := by simpa using he
        have h7 : x e ∈ Rem χ st m C b := ⟨hx.1 e, fun h6 => he ((hx.2 _ (hx.1 e)).unique (sl_rfl hM χ hst _) (hxi ▸ h6))⟩
        have h8 := h5 _ h7
        rw [h2 _ h7] at h8
        show 0 < 1 * ((p (x e)).im + ∑ k ∈ {i}, c (x e) * (p (x k)).im)
        rw [Finset.sum_singleton, hxi, one_mul]; simpa using h8
    have e3 := a5 _ hwT
    rw [← hfl] at e3
    unfold hat at e3
    rw [roA_q (Or.inl rfl), one_mul] at e3
    show H C p = Q (Real.pi / 2) (H C' fun a => -Complex.I * p' a)
    rw [e1, e2, e3]
    congr 2
    funext j; simp
  · have : ∃ s', Joint χ st m s ∅ = Joint χ st m s' ∅ := ⟨s, rfl⟩
    simp only [H, this, ite_true]
end A
end ODDEND
end

section

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology RAY RAYM
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Good act_rot
open _root_.CLFOLDOPP hiding vc_inj
open _root_.ORTHM (IsFramem TFramem)
open _root_.HREALM (IsRealFormm)
open _root_.CLFLOW (gl)

section A
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}
end A
end ODDEND
end

section

namespace ODDEND
open _root_.ODDEND hiding all_tubes unitProof_ODDEND
open Set Filter Topology
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A
open _root_.CLHALF hiding Good act_rot
open _root_.CLFOLDOPP hiding vc_inj
open _root_.FUSSPL (IsPl Fw dv)
open _root_.VIII11M (IsCl Fcs)
open _root_.FIVEFLIPS (Rem)
open _root_.PERC (Joint)
open _root_.TUBE (Lab FamC FamF InvF Same RotM FlatM)
open _root_.HREALM (IsRealFormm)
open _root_.ORTHM (IsEdgeBasism)

theorem unitProof_ODDEND : UNIT_ODDEND := by
  intro B W _ _ M _ _ cs hM hB χ m hm st hst ω hω p hp u hu R hR hS d Γ Hb h1 h2
  obtain ⟨X, Φ, -, -, hΦ, hmv⟩ := FLOWM.unitProof_FLOWM B W M cs hM χ m hm ω hω p hp u hu R hR hS
  obtain ⟨C, hC⟩ := RAYM.act_flow hR hΦ hmv
  obtain ⟨S, hSc⟩ := RAYM.act_scale hR hΦ hmv
  obtain ⟨Q, hQ, hrot⟩ := act_rot hR hΦ hmv
  have hF := RAYM.flat_sys hM hR (χ := χ) (m := m)
  have hRQ : (fun x y => y = Q (Real.pi / 2) x) = RotM cs χ m := by funext x y; exact propext (hrot x y).symm
  have h2' : Belt χ st m (RAYM.Flm cs χ m R) (fun x y => y = Q (Real.pi / 2) x) d Γ Hb := by rw [hRQ]; exact h2
  obtain ⟨H, a1, a2, a3⟩ := all_tubes hM χ hm hst hB hF (lin_sys hR) hC hSc hQ (fun v hv => (h1 v hv).1) (fun v hv => (h1 v hv).2) h2'
  rw [hRQ] at a1
  have hfull : ∀ Φ : (B → ℂ) → Orb cs, (∀ w ∈ RP B, RAYM.Flm cs χ m R Φ w) → FullT cs χ m R Φ := fun Φ h => ⟨flatM_of h, fun w hw => (h w hw).cont.continuousWithinAt, fun w hw e he => (h w hw).fr he⟩
  have b1 : FamC χ st m (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} H := ⟨fun C hC x hx => by
    obtain ⟨Φ, c1, c2⟩ := a1.tube C hC x hx
    exact ⟨Φ, hfull Φ c1, c2⟩, a1.fit⟩
  obtain ⟨-, -, hD, -⟩ := TUBE.unitProof_TUBE cs hM χ m hm st hst
  obtain ⟨hD1, -⟩ := hD (Orb cs) (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} fun C hC => hC
  obtain ⟨G, c1, c2, c3⟩ := hD1 H b1
  have hUp : TUBE.Up χ st m {C | IsCl χ st m C} = Fcs χ st m := by
    ext A
    obtain ⟨hda, -⟩ := TUBE.unitProof_TUBE cs hM χ m hm st hst
    have := hda.2.2.2.2.2.1 A
    rw [← this]
    exact ⟨fun ⟨C, _, h⟩ => ⟨C, h⟩, fun ⟨C, h⟩ => ⟨C, h.1, h⟩⟩
  rw [hUp] at c1 c2
  refine ⟨⟨H, G, b1, a2, fun C hC v hv p hp hn => (a3 C hC).2 v hv p hp hn, c1, c2, c3⟩, fun h => h G c1 c2 ?_⟩
  rintro D ⟨s, rfl⟩ A y f hA p q hp hq
  rw [← a2 s]
  exact c3 _ (PERC.joint_cl hM χ hm hst s ∅) A y f hA p q hp hq
end ODDEND
end
end K1
