/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SeedAt
public import Library.MilnorTools.LinkedMv

@[expose] public section

/-!
# A group element moves a chart from one vertex to another

HAND PROOF. A chart `Θ` near a point `e₀` has four properties: `e₀` is in its domain; it commutes
with the stabilizer of `e₀`; it respects the regular points; and near each regular point the flat
coordinates of the facets are a frame of the given system of solutions, composed with `Θ`.

For `u ∈ W` let `Θ_u(e) = u Θ(u⁻¹ e)`. If the vertex `v` has the ray point `u e₀`, then `Θ_u` has
the four properties at `v` (`pre_u`). An element of the stabilizer of `u e₀` is `u g u⁻¹` with `g`
in the stabilizer of `e₀`, which gives the second property. The group `W` maps facets to facets and
keeps the flat coordinates (`Fct_u`, `flat_u`), and a frame at `Θ(u⁻¹ e)` continues to a frame at
the point `u Θ(u⁻¹ e)`, which has the same image in the space of the orbits. This gives the last
property. A seed, that is, one point near the vertex where the equation of the belt holds, moves in
the same way (`seed_u`).

The ray point of the place `(t, i)` is `F_t` times the ray point of the vertex with the fundamental
weight `ω_i` (`vray_va`). So with `u = F_t` a chart at the second vertex gives a chart at the first
(`unitProof_MOVE`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

open Topology Filter

namespace MOVEU

open F1 F16 FUSSPL VIII11M CLCHART CLHALF CLFOLDOPP TIMES

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open PERC (Joint)

open TUBE (Lab)

open LINKM (va vt)

open ODDPLAN (vray)

section Mv

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

variable (χ : Bicolouring cs) {m : ℕ} {st : B → B}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}

/-- the vectors of the facet `u A` -/
noncomputable def uY (cs : CoxeterSystem M W) (u : W) (y : ℤ × B → V) (a : ℤ × B) : V := ρ cs u (y a)

/-- the facet `u A` -/
def uA (χ : Bicolouring cs) (st : B → B) (m : ℕ) (u : W) (C : Set (ℤ × B)) (y : ℤ × B → V) : Set (Set ((ℤ × B) × V)) := {v | ∃ a ∈ C, v = cl χ st m a (uY cs u y a)}

theorem mvY_0 (u : W) (y : ℤ × B → V) : mvY cs u 0 y = uY cs u y := funext fun a => by unfold mvY uY; rw [neg_zero, mv_z]

theorem mvA_0 (u : W) (C : Set (ℤ × B)) (y : ℤ × B → V) : mvA χ st m u 0 C y = uA χ st m u C y := by unfold mvA uA; rw [mvS_z, mvY_0]

theorem ang_0 : ang χ m 0 = 0 := by unfold ang; push_cast; ring

theorem Fct_u {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} (h : Fct χ st m C y f A) (u : W) : ∃ f', Fct χ st m C (uY cs u y) f' (uA χ st m u C y) := by
  have := Fct_mv χ h u 0
  rw [mvS_z, mvY_0, mvA_0] at this; exact ⟨_, this⟩

theorem flat_u (hM : F16.IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} {x : B → ℤ × B} (hA : Fct χ st m C y f A) (u : W) {z : VC cs} {w : B → ℂ}
    (h : FlatCo cs χ st m C y A x z w) : FlatCo cs χ st m C (uY cs u y) (uA χ st m u C y) x (u • z) w := by
  have := flat_mv χ hM hst hA u 0 h
  rw [mvS_z, mvY_0, mvA_0, ang_0, zc_zero] at this
  simpa only [mv_z] using this

theorem uY_inv (u : W) (y : ℤ × B → V) : uY cs u⁻¹ (uY cs u y) = y := funext fun a => rho_inv u _

theorem uA_inv {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} {A : Set (Set ((ℤ × B) × V))} (h : Fct χ st m C y f A) (u : W) : uA χ st m u⁻¹ C (uY cs u y) = A := by
  ext v; rw [h.vec]; unfold uA; rw [uY_inv]; rfl

/-- `e ↦ u e` -/
noncomputable def tu (cs : CoxeterSystem M W) (u : W) : VC cs ≃ₜ VC cs where
  toFun e := u • e
  invFun e := u⁻¹ • e
  left_inv e := inv_smul_smul u e
  right_inv e := smul_inv_smul u e
  continuous_toFun := cont_smul cs u
  continuous_invFun := cont_smul cs u⁻¹

/-- the chart `u Θ u⁻¹` -/
noncomputable def cu (cs : CoxeterSystem M W) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (u : W) : OpenPartialHomeomorph (VC cs) (VC cs) := ((tu cs u).symm.transOpenPartialHomeomorph Θ).transHomeomorph (tu cs u)

theorem reg_u (u : W) (e : VC cs) : u • e ∈ Reg cs ↔ e ∈ Reg cs := ⟨fun h => by have := reg_smul cs u⁻¹ h; rwa [inv_smul_smul] at this, reg_smul cs u⟩

/-- the ray point of the place `va i` is `g` times the ray point of `[va i; ω_i]` -/
theorem vray_va (i : B) : vray cs χ st m (va χ i) = Fw χ (va χ i).1 • VTX.e0 cs χ st m i := by
  have h := rv_mv χ (m := m) (st := st) false (Fw χ (va χ i).1) 0 (va χ i) (TWM.fundW M i)
  rw [mv_z, ang_0] at h
  have h2 : ROTCM.rotL B 0 (rv χ m false (cl χ st m (va χ i) (TWM.fundW M i))) = rv χ m false (cl χ st m (va χ i) (TWM.fundW M i)) := by
    rw [ROTCM.rotL_apply]; simp
  have h3 : (va χ i).2 = i := by unfold LINKM.va; split_ifs <;> rfl
  rw [h2] at h
  unfold vray VTX.e0 LINKM.vt
  rw [smul_toVC, map_one]
  show _ = toVC cs (CLSTAB.act cs _ (rv χ m false (cl χ st m (va χ i) (TWM.fundW M i))))
  rw [← h]; unfold lv; rw [h3]

theorem pre_u (hM : F16.IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hR : IsRealFormm cs χ m R) {e₀ : VC cs} {v : ℤ × B} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (u : W) (hv : vray cs χ st m v = u • e₀)
    (hV : VTX.PreAt cs χ st m R e₀ Θ) : VBELT.PreChart cs χ st m R v (cu cs Θ u) := by
  refine ⟨?_, fun g hg e he0 => ?_, fun e he0 => ?_, fun e he0 h C y f A x hA hx hw => ?_⟩
  · show u⁻¹ • vray cs χ st m v ∈ Θ.source
    rw [hv, inv_smul_smul]; exact hV.src
  · have he : u⁻¹ • e ∈ Θ.source := he0
    have e1 : u⁻¹ • g • e = (u⁻¹ * g * u) • u⁻¹ • e := by rw [← mul_smul, ← mul_smul]; congr 1; group
    have h1 : (u⁻¹ * g * u) • e₀ = e₀ := by rw [mul_smul, mul_smul, ← hv, hg, hv, inv_smul_smul]
    obtain ⟨h2, h3⟩ := hV.inv _ h1 _ he
    refine ⟨by show u⁻¹ • g • e ∈ Θ.source; rw [e1]; exact h2, ?_⟩
    show u • Θ (u⁻¹ • g • e) = g • u • Θ (u⁻¹ • e)
    rw [e1, h3, ← mul_smul, ← mul_smul]; congr 1; group
  · have he : u⁻¹ • e ∈ Θ.source := he0
    exact (reg_u u _).trans ((hV.reg _ he).trans (reg_u u⁻¹ e))
  · have he : u⁻¹ • e ∈ Θ.source := he0
    obtain ⟨w₀, hw⟩ := hw
    have h' : Θ (u⁻¹ • e) ∈ Reg cs := (reg_u u _).1 h
    obtain ⟨f', hA'⟩ := Fct_u χ hA u⁻¹
    obtain ⟨g, g1, g2, g3⟩ := hV.flat _ he h' _ _ _ _ _ hA' hx ⟨w₀, flat_u χ hM hst hA u⁻¹ hw⟩
    have g4 : w₀ = g (vc cs (Θ (u⁻¹ • e))) := g3.self_of_nhds _ (flat_u χ hM hst hA u⁻¹ hw)
    obtain ⟨Γ, b1, b2⟩ := RAYM.germ_ex hM hR g1 g2
    obtain ⟨-, b3⟩ := ORTHM.near_right b2 b1.cont
    have key : ∀ (a : Reg cs) (ha : u • a.1 ∈ Reg cs), oc cs a = oc cs ⟨u • a.1, ha⟩ := fun a ha => ((oc_eq cs).2 ⟨u, rfl⟩).symm
    have hT1 : u • Θ (u⁻¹ • e) ∈ Reg cs := h
    obtain ⟨g', c1, c2⟩ := RAYM.Flm.fr b1 (e := ⟨_, hT1⟩) (by rw [b2.1]; exact key ⟨_, h'⟩ hT1)
    refine ⟨g', c1.2.1, c2, ?_⟩
    have cs1 : Continuous fun e' : VC cs => u⁻¹ • e' := cont_smul cs u⁻¹
    have cz : ContinuousAt (fun e' => Θ (u⁻¹ • e')) e := ContinuousAt.comp (g := Θ) (f := fun e' : VC cs => u⁻¹ • e') (Θ.continuousAt he) cs1.continuousAt
    have hreg : ∀ᶠ e' in 𝓝 e, Θ (u⁻¹ • e') ∈ Reg cs := cz.eventually ((isOpen_reg cs).mem_nhds h')
    have cg : ContinuousAt (fun e' => g (vc cs (Θ (u⁻¹ • e')))) e := ContinuousAt.comp (g := g) (f := fun e' => vc cs (Θ (u⁻¹ • e'))) (ORTHM.frame_an g1).continuousAt (ContinuousAt.comp (g := vc cs) (f := fun e' => Θ (u⁻¹ • e')) STARM.vcC.continuousAt cz)
    have cT : ContinuousAt (fun e' => u • Θ (u⁻¹ • e')) e := ContinuousAt.comp (g := fun a : VC cs => u • a) (f := fun e' => Θ (u⁻¹ • e')) (cont_smul cs u).continuousAt cz
    have d1 := c1.2.2
    rw [nhds_prod_eq, nhds_subtype_eq_comap] at d1
    obtain ⟨P1, hP1, P2, hP2, hP⟩ := Filter.eventually_prod_iff.1 d1
    obtain ⟨U2, hU2, hU2s⟩ := Filter.mem_comap.1 hP2
    rw [nhds_subtype_eq_comap] at b3
    obtain ⟨U3, hU3, hU3s⟩ := Filter.mem_comap.1 b3
    filter_upwards [hreg, cs1.continuousAt.eventually g3, cg.eventually hP1, cT.eventually hU2, cz.eventually hU3] with e' a1 a2 a3 a4 a5 w hw
    have a6 := a2 _ (flat_u χ hM hst hA u⁻¹ hw)
    have a7 : u • Θ (u⁻¹ • e') ∈ Reg cs := (reg_u u _).2 a1
    have a8 : Γ w = oc cs ⟨_, a1⟩ := by rw [a6]; exact hU3s (show (⟨_, a1⟩ : Reg cs).1 ∈ U3 from a5)
    exact (hP (x := w) (by rw [a6]; exact a3) (y := ⟨_, a7⟩) (hU2s (show (⟨_, a7⟩ : Reg cs).1 ∈ U2 from a4)) (by show Γ w = _; rw [a8]; exact key ⟨_, a1⟩ a7)).symm

theorem seed_u (hM : F16.IsIrreducible M) (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) {i : B} {e₀ : VC cs} {Θ : OpenPartialHomeomorph (VC cs) (VC cs)} (u : W) (hv : vray cs χ st m (va χ i) = u • e₀) (hl : lv χ (va χ i) = ρ cs u (TWM.fundW M i)) {s : ℤ}
    (hS : VTX.SeedAt cs χ st m Hb i e₀ Θ s) : VBELT.Seed cs χ st m Hb (va χ i) (cu cs Θ u) s := fun N hN => by
  have cu1 : Continuous fun e' : VC cs => u • e' := cont_smul cs u
  have cu2 : Continuous fun e' : VC cs => u⁻¹ • e' := cont_smul cs u⁻¹
  rw [hv] at hN
  obtain ⟨y, f, A, x, hA, hx, hy, e, ⟨he1, he2⟩, ⟨w, hw, hw0⟩, hE⟩ := hS _ (cu1.continuousAt.preimage_mem_nhds hN)
  obtain ⟨f', hA'⟩ := Fct_u χ hA u
  refine ⟨uY cs u y, f', _, x, hA', hx, by unfold uY; rw [hy, hl], u • e, ⟨he1, ?_⟩, ⟨w, flat_u χ hM hst hA u hw, hw0⟩, ?_⟩
  · show u⁻¹ • u • e ∈ Θ.source
    rw [inv_smul_smul]; exact he2
  · have hc : Tendsto (fun e' : VC cs => u⁻¹ • e') (𝓝 (u • e)) (𝓝 e) := by
      have := cu2.tendsto (u • e); rwa [inv_smul_smul] at this
    filter_upwards [hc.eventually hE] with e' h1 h w' h2 h3 p h4 h5
    have h' : Θ (u⁻¹ • e') ∈ Reg cs := (reg_u u _).1 h
    have h6 := flat_u χ hM hst hA' u⁻¹ h2
    rw [uY_inv, uA_inv χ hA] at h6
    rw [h1 h' w' h6 h3 p h4 h5]
    exact ((oc_eq cs).2 ⟨u, rfl⟩).symm

end Mv

/-- **MOVE.** -/
theorem unitProof_MOVE : VTX.UNIT_MOVE := fun B W _ _ M _ _ cs hM χ m hm st hst R Hb hR i Θ s hV hS =>
  ⟨cu cs Θ (Fw χ (va χ i).1), pre_u χ hM hst hR _ (vray_va χ i) hV, seed_u χ hM hst _ (vray_va χ i) (by
    have h3 : (va χ i).2 = i := by unfold LINKM.va; split_ifs <;> rfl
    unfold lv; rw [h3]) hS⟩

end MOVEU
