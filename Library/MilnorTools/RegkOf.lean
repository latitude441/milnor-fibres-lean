/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SeedAt

@[expose] public section

/-!
# The regular shear function, from two parts

HAND PROOF of `regk_of`. A vertex of the fan has the stabiliser `Π W_c`, a product of smaller reflection groups that acts on `U`.
1. The first hypothesis (`UNIT_START`) gives the period maps of the smaller groups, the local data at the vertex and, for each section `ξ`, a start function `h₀` on the part of the tube over the chamber near `0`. It has the wall condition `WallU` at each simple reflection. Each function that is equal to `h₀` on the tube near `0` has the right value at the vertex and the right seed.
2. The second hypothesis (`UNIT_GENI`) extends `h₀`, by the wall conditions, to a function `k` on the regular points near `0` that is regular in the sense of `RegK`, with `k = h₀` on the tube near `0`.
3. So `k` has all the properties in `UNIT_REGK`.

FIDELITY. This is a support file. It states no printed result. `UNIT_START` and `UNIT_GENI` are definitions of statements; here they are hypotheses, and other files prove them.
-/


set_option maxHeartbeats 1000000

namespace REGKSEAM

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open ODDPLAN VTX

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Tube

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {r : ℕ} {P : Fin r → Set B}

/-- the tube over the chamber of the group `Π W_c` in `U = Π V_c` -/
def TU (M : CoxeterMatrix B) (P : Fin r → Set B) : Set (US P) := {u | ∀ c, ∀ b : P c, 0 < (pr (F13.restrictMatrix M (P c)) (simpleRoot b) (u c)).re}

/-- the simple reflection `b` of `W_c` on `U` -/
noncomputable def sU (c : Fin r) (b : P c) (u : US P) : US P := Function.update u c (ac (pcs cs (P c)) ((pcs cs (P c)).simple b) (u c))

/-- the half-turn region of the wall `(c, b)`: the real parts of all other positive roots are positive, and the root `(c, b)` is not in `-i [0, ∞)` -/
def OmU (c : Fin r) (b : P c) : Set (US P) :=
  {u | (∀ c', ∀ a ∈ F16.positiveRoots (pcs cs (P c')), (∀ h : c' = c, a ≠ simpleRoot (h ▸ b)) → 0 < (pr (F13.restrictMatrix M (P c')) a (u c')).re) ∧
    ((pr (F13.restrictMatrix M (P c)) (simpleRoot b) (u c)).re ≠ 0 ∨ 0 < (pr (F13.restrictMatrix M (P c)) (simpleRoot b) (u c)).im)}

end Tube

section Sec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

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

/-- **(GENI) THE INSTANCE OF GEN AT THE VERTEX** (ob-lean-simply). For ANY data `Small`, `Loc`, `IsSec`: a section `h₀` on the part of the tube near `0` with (wall) at each simple reflection of `Π W_c` is, on the tube near `0`, a function `k` with `VTX.RegK`. -/
def UNIT_GENI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ, FACETS cs χ st m i P s' κ τ → LINKM.WALLS cs χ st m i P s' κ τ →
    ∀ R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p → ∀ ξ, IsSec cs z p ξ →
    ∀ h₀ : US P → ℂ, (∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ u h₀) → (∀ c b, WallU hM χ hm2 hst hP hs κ τ R Φ ξ h₀ c b) →
      ∃ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k ∧ ∀ᶠ u in 𝓝 (0 : US P), u ∈ TU M P → k u = h₀ u

/-- **(START) THE START VALUE ON THE TUBE, ITS WALLS, AND THE SEED**: the hypotheses of `VTX.UNIT_REGK`; the data `R'`, `Φ`, `z`, `t`, `p`; for each section `ξ` a section `h₀` on the tube near `0` with (wall) at each simple reflection,
such that EACH function `k` that is `h₀` on the tube near `0` has the value at the vertex and the seed -/
def UNIT_START : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M), 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st),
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
