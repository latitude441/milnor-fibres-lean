/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SeedAt
public import Library.MilnorTools.GoalOddOfVertexP
public import Library.MilnorTools.InAApply

@[expose] public section

/-!
# A chart at each place from the charts in smaller rank

HAND PROOF.
1. `sec_ex`. Let `z` be a point that lies on the mirrors of the simple roots without `i` and on no other. For each component `P_c` of the diagram without `i` let `p_c` be a local form at `z`: holomorphic, `0` at `z`, with derivative `t_c` times the projection to the space of `P_c`, `t_c ≠ 0`. The map `u ↦ (p_c(z + u))_c` on the sum of these spaces has an invertible derivative at `0`. By the inverse function theorem it has a holomorphic inverse, and `ξ(u) = z +` this inverse is a section. An element `g` that fixes `z` keeps the sum of the spaces, so `gξ(u)` has the form `z + v`. The inverse is unique, so `ξ` commutes with `g`.
2. `unitProof_SEC` is step 1 in the notation of the vertex charts.
3. `vertexP_of_units`. For a node `i` take the components of the diagram without `i` with their period maps. The hypotheses `UNIT_REGK`, `UNIT_EXT`, `UNIT_ASM`, `UNIT_MOVE` give in turn: the local forms and one function `k` on the regular points near the vertex; the extension of `k` over the mirrors; the chart; its motion to the ray of the vertex. So there is a chart at the place `va(i)`. A place of time `0` or `1` is `va(i)` or its shift by one period (`place_va`), and the charts move with the shifts of the time (`unitProof_TIMES`). So each place has a chart.
4. `goal_odd_of_units` puts this into the reduction of the odd levels to the vertex charts (`goal_odd_of_vertexP`).

FIDELITY STATEMENT. This is a support file. It states no printed result. The last two theorems have the four named statements as hypotheses.
-/


set_option maxHeartbeats 1000000

open Topology Filter

namespace VSEC

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open CLSOL (RR mem_RR simple_RR)

open CLHREAL (wa wa_eq wC wC_cv pr_wC)

open FUSSLINK (pcs pchi Comps em)

attribute [local instance] FUSSLINK.setFin

attribute [local instance high] Finset.decidableDforallFinset

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}

local notation "gf" => F16.CoxeterMatrix.geometricForm

local notation "σ" => F16.CoxeterSystem.geometricRepresentation

export TAUV (inA inA_apply inA_at inA_i reA inA_reA prL_inA keep)

/-- **THE SECTION**: local forms at a point `z` that lies on the mirrors of the simple roots without `i`, and on no other, have a common holomorphic section that commutes with the stabilizer of `z` -/
theorem sec_ex (hP : Comps M {i} P) {χ : Bicolouring cs} {m : ℕ} {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0) {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} (hp : ∀ c, VROT.IsLocC cs χ m (P c) z (t c) (p c)) :
    ∃ ξ : (∀ c, P c → ℂ) → B → ℂ, AnalyticAt ℂ ξ 0 ∧ ξ 0 = z ∧ (∀ᶠ u in 𝓝 (0 : ∀ c, P c → ℂ), ∀ c, p c (ξ u) = u c) ∧
      ∀ g : W, wC cs g z = z → ∀ᶠ u in 𝓝 (0 : ∀ c, P c → ℂ), ξ (fun c => p c (wC cs g (ξ u))) = wC cs g (ξ u) := by
  let G : (∀ c, P c → ℂ) → ∀ c, P c → ℂ := fun u c => p c (z + inA P u)
  have e0 : z + inA P (0 : ∀ c, P c → ℂ) = z := by rw [map_zero, add_zero]
  have G0 : G 0 = 0 := funext fun c => by show p c (z + inA P 0) = 0; rw [e0]; exact (hp c).zero
  have Ga : AnalyticAt ℂ G 0 := by
    refine AnalyticAt.pi fun c => ?_
    have h1 : AnalyticAt ℂ (fun u : ∀ c, P c → ℂ => z + inA P u) 0 := analyticAt_const.add ((inA P).analyticAt 0)
    have h2 : AnalyticAt ℂ (p c) ((fun u : ∀ c, P c → ℂ => z + inA P u) 0) := by show AnalyticAt ℂ (p c) (z + inA P 0); rw [e0]; exact (hp c).an
    exact AnalyticAt.comp (g := p c) (f := fun u : ∀ c, P c → ℂ => z + inA P u) (x := 0) h2 h1
  have Gd : HasFDerivAt G (ContinuousLinearMap.pi fun c => ((t c : ℂ) • CXV.prL cs (P c)).comp (inA P)) 0 := by
    refine hasFDerivAt_pi.2 fun c => ?_
    have h1 : HasFDerivAt (fun u : ∀ c, P c → ℂ => z + inA P u) (inA P) 0 := (inA P).hasFDerivAt.const_add z
    exact HasFDerivAt.comp (g := p c) 0 (by rw [e0]; exact (hp c).der) h1
  have ht : ∀ c, (t c : ℂ) ≠ 0 := fun c => (hp c).ne
  have Gi : (fderiv ℂ G 0).IsInvertible := by
    rw [Gd.fderiv]
    refine ⟨ContinuousLinearEquiv.equivOfInverse (ContinuousLinearMap.pi fun c => ((t c : ℂ) • CXV.prL cs (P c)).comp (inA P)) (ContinuousLinearMap.pi fun c => ((t c : ℂ)⁻¹) • ContinuousLinearMap.proj c) (fun u => ?_) fun u => ?_, ContinuousLinearMap.ext fun _ => rfl⟩
    · funext c
      show (t c : ℂ)⁻¹ • ((t c : ℂ) • CXV.prL cs (P c) (inA P u)) = u c
      rw [prL_inA cs hP, inv_smul_smul₀ (ht c)]
    · funext c
      show (t c : ℂ) • CXV.prL cs (P c) (inA P fun c => (t c : ℂ)⁻¹ • u c) = u c
      rw [prL_inA cs hP, smul_inv_smul₀ (ht c)]
  obtain ⟨e, he, h0, hs⟩ := CLORTH.loc_inv Ga Gi
  rw [G0] at hs
  have hs0 : e.symm 0 = 0 := by have := e.left_inv h0; rw [he, G0] at this; exact this
  have ht0 : (0 : ∀ c, P c → ℂ) ∈ e.target := by have := e.map_source h0; rw [he, G0] at this; exact this
  have hev : ∀ v ∈ e.source, (fun c => p c (z + inA P v)) = e v := fun v _ => (he v).symm
  refine ⟨fun u => z + inA P (e.symm u), analyticAt_const.add (((inA P).analyticAt _).comp hs), by show z + inA P (e.symm 0) = z; rw [hs0, e0], ?_, fun g hg => ?_⟩
  · filter_upwards [e.open_target.mem_nhds ht0] with u hu c
    have := e.right_inv hu
    rw [he] at this
    exact congrFun this c
  · have k1 : ContinuousAt (fun u => reA P (wC cs g (inA P (e.symm u)))) 0 :=
      (reA P).continuous.continuousAt.comp ((wC cs g).continuous.continuousAt.comp ((inA P).continuous.continuousAt.comp hs.continuousAt))
    have k2 : reA P (wC cs g (inA P (e.symm 0))) ∈ e.source := by rw [hs0, map_zero, map_zero, map_zero]; exact h0
    filter_upwards [k1.eventually (e.open_source.mem_nhds k2)] with u hu
    have k3 : wC cs g (z + inA P (e.symm u)) = z + inA P (reA P (wC cs g (inA P (e.symm u)))) := by
      rw [map_add, hg, inA_reA hP (keep hz hg (inA_i hP _))]
    show z + inA P (e.symm fun c => p c (wC cs g (z + inA P (e.symm u)))) = wC cs g (z + inA P (e.symm u))
    rw [k3, hev _ hu, e.left_inv hu]

end A

end VSEC

namespace VTX

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open TUBE (WallF Vx Lab)

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open ODDPLAN

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

def UNIT_SEC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ))
    (i : B) (r : ℕ) (P : Fin r → Set B), Comps M {i} P → ∀ R' z t p, Loc cs χ m R R' i z t p → ∃ ξ : US P → B → ℂ, IsSec cs z p ξ

theorem ac_eq {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (g : W) (x : B → ℂ) : ac cs g x = CLHREAL.wC cs g x := CLHREAL.wa_eq cs g x

theorem unitProof_SEC : UNIT_SEC := fun B W _ _ M _ _ cs χ m R i r P hP R' z t p h => by
  obtain ⟨ξ, h1, h2, h3, h4⟩ := VSEC.sec_ex hP h.mir h.loc
  refine ⟨ξ, h1, h2, h3, fun g hg => ?_⟩
  simp only [ac_eq] at hg ⊢
  exact h4 g hg

/-- the places of the times `0` and `1` are the places `va χ i` and their shifts by one period -/
theorem place_va {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {v : ℤ × B} (hv : IsPl χ v) (h : v.1 = 0 ∨ v.1 = 1) : v = va χ v.2 ∨ v = TIMES.mv 1 (va χ v.2) := by
  obtain ⟨t, i⟩ := v
  have hv' : IsPl χ (t, i) := hv
  unfold va TIMES.mv
  cases hc : χ.colour i <;> simp only [hc] <;> simp [IsPl, hc] at hv' h ⊢ <;> omega

/-- **THE JOIN**: the section, REGK, EXT, ASM and MOVE give a chart at every place, for the constructed belts, from the package of the smaller ranks -/
theorem vertexP_of_units (h0 : UNIT_SEC) (h1 : UNIT_REGK) (h2 : UNIT_EXT) (h6 : UNIT_ASM) (h7 : UNIT_MOVE) : UNIT_VERTEXP IsStd fun m => Odd m ∧ 2 ≤ m := fun B W _ _ M _ _ cs hM hB χ m hm st hst IH R Hb hH hX => by
  have hm2 : 2 ≤ m := hm.2
  have hm1 : 1 ≤ m := by omega
  have key : ∀ i, ∃ Θ, VChart cs χ st m R Hb (va χ i) Θ := fun i => by
    obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M {i}
    have hs0 : ∀ c, ∃ s' : P c → P c, IsSt (pcs cs (P c)) (pchi χ (P c)) s' := fun c => (FLATCHARTS.unitProof_FLATCH3 (pcs cs (P c)) (hP.irr c) (pchi χ (P c)) 2 le_rfl).1.exists
    choose s' hs using hs0
    obtain ⟨κ, τ, hLa, hC, hF, hW⟩ := (LINKM.unit_linkm B W M cs hM χ m hm1 st hst).2 i r P hP s' hs
    obtain ⟨R', Φ, z, t, p, hS, hL, hk⟩ := h1 B W M cs hM hB χ m hm.1 hm2 st hst IH R Hb hH hX i r P hP s' hs κ τ hLa hC hF hW
    obtain ⟨ξ, hξ⟩ := h0 B W M cs χ m R i r P hP R' z t p hL
    obtain ⟨k, hR, hN, s, hsv, hse⟩ := hk ξ hξ
    have hE := h2 B W M cs hM χ m hm2 st hst R hH.real i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hR hN
    obtain ⟨Θ, hΘ, hsd⟩ := h6 B W M cs hM χ m hm2 st hst R Hb hH.real i r P hP s' hs κ τ hF hW R' Φ z t p hS hL ξ hξ k hR hE
    obtain ⟨Θ', hΘ', hse'⟩ := h7 B W M cs hM χ m hm2 st hst R Hb hH.real i Θ s hΘ (hsd s hse)
    obtain ⟨-, -, -, -, hpl⟩ := LINKM.va_rep hM χ hm1 hst i
    obtain ⟨Θ'', h, -⟩ := VBELT.vchart_of_seed hM χ hm2 hst hH hpl hΘ' hsv hse'
    exact ⟨Θ'', h⟩
  have hbs := TIMES.unitProof_STDSHIFT B W M cs hM hB χ m hm1 st hst R Hb hX
  refine TIMES.unitProof_TIMES B W M cs hM χ m hm1 st hst R Hb hH hbs fun v hv h => ?_
  obtain ⟨Θ, hΘ⟩ := key v.2
  rcases place_va χ hv h with e | e
  · rw [e]; exact ⟨Θ, hΘ⟩
  · rw [e]; exact ⟨_, TIMES.chart_mv χ hM hm1 hst hH (TIMES.bs_one hbs) hΘ⟩

theorem goal_odd_of_units (h1 : UNIT_REGK) (h2 : UNIT_EXT) (h6 : UNIT_ASM) (h7 : UNIT_MOVE) : GOAL fun m => Odd m ∧ 2 ≤ m := goal_odd_of_vertexP (vertexP_of_units unitProof_SEC h1 h2 h6 h7)

end VTX
