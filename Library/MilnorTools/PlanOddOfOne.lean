/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.KSConvex

@[expose] public section

/-!
# The parts of the proof at the odd levels

Most of the file is definitions: the lift of a family of maps, the base region, the tubes of the belt clusters, the chart at a vertex, the flat covering, the period map on the regular part, the induction hypothesis, and the statements of the steps.

HAND PROOF.
1. `family_of_clusters`. Tubes on all clusters that fit at the walls give tubes on all facets that do not see the group element. This is the descent theorem `unitProof_TUBE`. Each facet lies over one cluster, and over the belt clusters the tubes are the given ones.
2. `ge_two_of`. An integer `m ≥ 2` is even or odd. So the goal for the even levels and the goal for the odd levels `m ≥ 3` give the goal for all `m ≥ 2`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.unusedFintypeInType false

namespace ODDPLAN

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl Fcs Fct Enu cl rv)

open PERC (Joint)

open TUBE (Vx Lab FamC FamF InvF Same RotM)

open ORTHM (IsEdgeBasism IsFramem)

open HREALM (IsRealFormm)

open HOLM (FlatCo HolFormm)

open SOLM (IsSolm)

section Base

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- `st` is the permutation `i ↦ i*`: `w₀ α_i = -α_(i*)` (the standing hypothesis of the goal). -/
def IsSt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) : Prop := ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)

/-- The family of values `P(v, σ) ∈ ℂ^n` of the edge basis: `v_j` at the black nodes, `e^σ v_j` at the white nodes; `v ∈ ℝ^n`, `σ ∈ ℂ`. -/
noncomputable def Fam {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = true then (a.1 j : ℂ) else Complex.exp a.2 * (a.1 j : ℂ)

/-- The open strip `|Im σ| < (m+1)π/2`. -/
def Strip (m : ℕ) : Set ℂ := {s | |s.im| < (m + 1) * Real.pi / 2}

/-- The open orthant `(0, ∞)^n`. -/
def Orth (B : Type) : Set (B → ℝ) := {v | ∀ j, 0 < v j}

/-- `x` is a LIFT of the family `q` of points of `ℂ^n` over the set `S` of parameters, at the level `m`: `x` is a continuous map of `S` into the regular points of `V_ℂ`, and near each parameter of `S` there is ONE frame `g` (`n` solutions of level `m` with an invertible derivative) with `g(x(a)) = q(a)`. -/
def IsLiftOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {P : Type*} [TopologicalSpace P] (q : P → B → ℂ) (S : Set P) (x : P → Reg cs) : Prop :=
  ContinuousOn x S ∧ ∀ a ∈ S, ∃ g, IsFramem cs χ m g (x a) ∧ ∀ᶠ a' in 𝓝 a, g (vc cs (x a').1) = q a'

/-- `e` is the point of the open chamber `C ⊆ V` at which the edge basis `p` has the values `P(v, s)`; `s` is real. -/
def IsChamberPt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (s : ℝ) (e : Reg cs) : Prop :=
  ∃ y ∈ OBEDGE.oCh M, vc cs e.1 = OBEDGE.re2c y ∧ ∀ j, p j (OBEDGE.re2c y) = Fam χ (v, (s : ℂ)) j

/-- The centre `σ_k = iπ(k - m/2)` of the facet number `k`, `k = 0, …, m`. -/
noncomputable def centre (m k : ℕ) : ℂ := ((((k : ℝ) - (m : ℝ) / 2) * Real.pi : ℝ) : ℂ) * Complex.I

/-- The FULL OPEN TUBE `U_k` of the facet number `k` of the base region: `Re w_j > 0` at the black nodes, `Re (e^(-σ_k) w_j) > 0` at the white nodes; no condition on the imaginary parts. -/
def FacetTube {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m k : ℕ) : Set (B → ℂ) := {w | ∀ j, 0 < ((if χ.colour j = true then 1 else Complex.exp (-centre m k)) * w j).re}

/-- **THE BASE REGION** at the level `m` for `W` with the colouring `χ`: the conclusion of `BASEM.UNIT_BASEM`, word for word. -/
def BaseC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
    (∃ ω p, F8.IsFundamentalWeights M ω ∧ IsEdgeBasism cs χ m ω p) ∧
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p, IsEdgeBasism cs χ m ω p → ∃ x : (B → ℝ) × ℂ → Reg cs,
      (IsLiftOn cs χ m (Fam χ) (Orth B ×ˢ Strip m) x ∧ (∀ v ∈ Orth B, ∀ s : ℝ, IsChamberPt cs χ p v s (x (v, (s : ℂ)))) ∧
        ∀ x', IsLiftOn cs χ m (Fam χ) (Orth B ×ˢ Strip m) x' → (∀ v ∈ Orth B, IsChamberPt cs χ p v 0 (x' (v, 0))) → ∀ a ∈ Orth B ×ˢ Strip m, x' a = x a) ∧
      ∀ k ≤ m, ∃ F : (B → ℂ) → Reg cs, IsLiftOn cs χ m (fun w => w) (FacetTube χ m k) F ∧ (∀ v ∈ Orth B, ∀ s : ℂ, |(s - centre m k).im| < Real.pi / 2 → F (Fam χ (v, s)) = x (v, s)) ∧
        ∀ F', IsLiftOn cs χ m (fun w => w) (FacetTube χ m k) F' → (∀ v ∈ Orth B, F' (Fam χ (v, centre m k)) = x (v, centre m k)) → ∀ w ∈ FacetTube χ m k, F' w = F w

end Base

section Letters

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The family of values on the side of the fan: `v_j` at the nodes of colour FALSE (the places at the even times), `e^σ v_j` at the nodes of colour TRUE (the places at the odd times). It is `Fam` for the opposite colouring. -/
noncomputable def FamS {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = true then Complex.exp a.2 * (a.1 j : ℂ) else (a.1 j : ℂ)

/-- The real form of the fan in the edge basis: on the tube `C + iV` it is the real span of `p_j` (colour FALSE) and `i^m p_j` (colour TRUE). -/
noncomputable def uS {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (j : B) : ℂ := if χ.colour j = true then Complex.I ^ m else 1

open Classical in
/-- **THE BELT TUBES**, all of them, with the anchor at the chamber. `R` is a real form of the solutions of level `m`; `Hb (J_s)`, `J_s = Joint χ st m s ∅` the belt cluster of the times `s`, `s + 1`, is a full tube `{Re p > 0} → V_ℂ^reg / W` for `R`:
(tube) in the list `jp χ s ∅` of the labels it is a flat map for `R` near each point of `{Re w > 0}`;
(fit) `J_s` and `J_(s+1)` fit at their common wall (all labels at the time `s` are flipped at once): for `Re p > 0`, `Im p_(s,k) < 0`, `Im p'_(s+1,e) > 0`: `Hb(J_s)(p) = ζ · Hb(J_(s+1))(-i p')`;
(anch) THE ANCHOR: there are the edge basis `p` of level `m`, numbers `c_j > 0` and a lift `x` of the family `FamS` over `(0,∞)^n × {|Im σ| < (m+1)π/2}` such that `x(v, s)`, `s` real, is the point of the open chamber with `c_j p_j = FamS(v, s)_j`,
and the tube of `J_0` at the real point `v` (`v_j` at the label `(0, j)` or `(1, j)` of the node `j`) is the orbit of `x(v, σ_m)`, `σ_m = iπm/2`; and `R` is on the tube over the chamber the real span of `uS_j p_j`. -/
structure IsBelts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) : Prop where
  real : IsRealFormm cs χ m R
  tube : ∀ s, ∃ f : (B → ℂ) → Orb cs, (∀ w ∈ ODDEND.RP B, RAYM.Flm cs χ m R f w) ∧ ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → Hb (Joint χ st m s ∅) p = f fun i => p (PERC.jp χ s ∅ i)
  fit : ∀ s c, ODDEND.BC χ s c → ∀ p p', Lab χ st m (Joint χ st m s ∅) p → Lab χ st m (Joint χ st m (s + 1) ∅) p' → (∀ k, IsPl χ (s, k) → p' (s + 2, k) = -p (s, k)) →
    (∀ e, IsPl χ (s + 1, e) → p' (s + 1, e) = p (s + 1, e) + ∑ k, if IsPl χ (s, k) then (c e k : ℂ) * p (s, k) else 0) → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → (∀ k, IsPl χ (s, k) → (p (s, k)).im < 0) →
    (∀ e, IsPl χ (s + 1, e) → 0 < (p' (s + 1, e)).im) → RotM cs χ m (Hb (Joint χ st m (s + 1) ∅) fun a => -Complex.I * p' a) (Hb (Joint χ st m s ∅) p)
  anch : ∃ (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (c : B → ℝ) (x : (B → ℝ) × ℂ → Reg cs), F8.IsFundamentalWeights M ω ∧ IsEdgeBasism cs χ m ω p ∧ (∀ j, 0 < c j) ∧ FLOWM.SpanOn cs (uS χ m) p R ∧
    IsLiftOn cs χ m (FamS χ) (Orth B ×ˢ Strip m) x ∧
    (∀ v ∈ Orth B, ∀ s : ℝ, ∃ y ∈ OBEDGE.oCh M, vc cs (x (v, (s : ℂ))).1 = OBEDGE.re2c y ∧ ∀ j, (c j : ℂ) * p j (OBEDGE.re2c y) = FamS χ (v, (s : ℂ)) j) ∧
    ∀ v ∈ Orth B, ∀ q, Lab χ st m (Joint χ st m 0 ∅) q → (∀ j, χ.colour j = false → q (0, j) = v j) → (∀ j, χ.colour j = true → q (1, j) = v j) → Hb (Joint χ st m 0 ∅) q = oc cs (x (v, centre m m))

/-- The ray of the vertex `[v; l_v]` of the place `v` in the space with the fan: `ρ_1 = ζ^(m t_v) l_v`. -/
noncomputable def vray (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) : VC cs := toVC cs (rv χ m false (cl χ st m v (lv χ v)))

/-- **A VERTEX CHART** at the place `v`: a homeomorphism `Θ` from an open set of the space with the fan, a neighbourhood of the point `ρ_1` on the vertex ray, onto an open set of the space with the system, that is near this ray the inverse of the period map:
(inv) the source is stable under the stabilizer `W_v` of the point `ρ_1`, and `Θ` commutes with `W_v`; (reg) `Θ` carries exactly the regular points to the regular points (so it carries mirrors to mirrors);
(flat) near each regular point of the source the flat coordinates `w` of the fan, at each facet `A` with the point in its star, are a frame `g ∈ R` of solutions of level `m` at the image;
(belt) THE ANCHOR: at the two belt clusters `J_s` with the label `v` (`s = t_v` and `s = t_v - 1`), at each facet with the vertex `[v; l_v]`, `Θ` is the given belt tube `Hb`. -/
structure VChart (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (v : ℤ × B) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) : Prop where
  src : vray cs χ st m v ∈ Θ.source
  inv : ∀ g : W, g • vray cs χ st m v = vray cs χ st m v → ∀ e ∈ Θ.source, g • e ∈ Θ.source ∧ Θ (g • e) = g • Θ e
  reg : ∀ e ∈ Θ.source, (Θ e ∈ Reg cs ↔ e ∈ Reg cs)
  flat : ∀ e ∈ Θ.source, ∀ h : Θ e ∈ Reg cs, ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x e w) →
    ∃ g, IsFramem cs χ m g ⟨Θ e, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e'))
  belt : ∀ s, (s = v.1 ∨ s = v.1 - 1) → ∀ y f A x, Fct χ st m (Joint χ st m s ∅) y f A → Enu χ st m (Joint χ st m s ∅) x → y v = lv χ v →
    ∀ e ∈ Θ.source, ∀ h : Θ e ∈ Reg cs, ∀ w, FlatCo cs χ st m (Joint χ st m s ∅) y A x e w → (∀ i, 0 < (w i).re) → ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ i, p (x i) = w i) →
      Hb (Joint χ st m s ∅) p = oc cs ⟨Θ e, h⟩

/-- **THE FLAT COVERING** given by a family `T` of tubes on all facets: `G` is a continuous map of the regular part (fan side) onto `V_ℂ^reg / W`, a covering map, that does not see `W`;
(flat) near each point `z`, for each `e` over `G z` and each facet with `z` in its star, the flat coordinates are a frame of `R` at `e`; (tube) on the open star of the facet `A` (all `Re w_i > 0`) it is the tube `T A` in the flat coordinates of `A`. -/
structure IsCov (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (T : Set (Vx B) → (Vx B → ℂ) → Orb cs) (G : Reg cs → Orb cs) : Prop where
  cov : IsCoveringMap G
  surj : Function.Surjective G
  winv : ∀ (g : W) (z : Reg cs), G (g • z) = G z
  flat : ∀ z e : Reg cs, G z = oc cs e → ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x z.1 w) →
    ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun u => g u i) ∈ R e) ∧ ∀ᶠ q : Reg cs × Reg cs in 𝓝 (z, e), G q.1 = oc cs q.2 → ∀ w, FlatCo cs χ st m C y A x q.1.1 w → w = g (vc cs q.2.1)
  tube : ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → ∀ (z : Reg cs) w, FlatCo cs χ st m C y A x z.1 w → (∀ i, 0 < (w i).re) → ∀ q : Vx B → ℂ, (∀ i, q (cl χ st m (x i) (y (x i))) = w i) → G z = T A q

/-- **A PERIOD MAP ON THE REGULAR PART** (from the space with the system to the space with the fan): a homeomorphism of `V_ℂ^reg` that commutes with `W`, whose flat coordinates are the solutions (the clause of `HOLM.IsPerm`), and that carries the open chamber to the open chamber. -/
structure IsPerReg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Φ : Reg cs ≃ₜ Reg cs) : Prop where
  winv : ∀ (g : W) (e : Reg cs), Φ (g • e) = g • Φ e
  per : ∀ (e : Reg cs) C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x (Φ e).1 w) →
    ∃ G : (B → ℂ) → B → ℂ, (∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x (Φ e').1 w → w = G (vc cs e'.1)) ∧ (∀ i, IsSolm cs χ m (fun z => G z i) (vc cs e.1)) ∧ (fderiv ℂ G (vc cs e.1)).IsInvertible ∧
      ∀ f, IsSolm cs χ m f (vc cs e.1) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, c i * G z i
  cham : ∀ e : Reg cs, (e.1.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e.1)).re) ↔ ((Φ e).1.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs (Φ e).1)).re)

/-- `Φ⁻¹` is the belt tube `Hb (J_s)` on the open star of each facet over the belt cluster `J_s`. -/
def SeesBelts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (Φ : Reg cs ≃ₜ Reg cs) : Prop :=
  ∀ s y f A x, Fct χ st m (Joint χ st m s ∅) y f A → Enu χ st m (Joint χ st m s ∅) x → ∀ (e : Reg cs) w, FlatCo cs χ st m (Joint χ st m s ∅) y A x (Φ e).1 w → (∀ i, 0 < (w i).re) →
    ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ i, p (x i) = w i) → Hb (Joint χ st m s ∅) p = oc cs e

def Germ (cs : CoxeterSystem M W) (Φ : Reg cs ≃ₜ Reg cs) : Prop :=
  ∀ j, ∃ T : OpenPartialHomeomorph (VC cs) (VC cs), toVC cs (TWM.fundW M j, 0) ∈ T.source ∧ ∀ e : Reg cs, (Φ e).1 ∈ T.source → T (Φ e).1 = e.1

end Letters

/-- **THE INDUCTION HYPOTHESIS**: the period theorem of level `m` (on all of `V_ℂ`, mirrors and `0` included) for all irreducible groups of rank `< n` and all their colourings. -/
def PTlt (m n : ℕ) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B < n → ∀ (χ : Bicolouring cs) (st : B → B), IsSt cs χ st → HolFormm cs χ st m

/-- **BASE.** The base region (the facets with the clusters `Pos k`, `k = 0, …, m`, of the time `0` and the time `-1 - kh`) at each level `m` in `E`. For `E = Odd` this is `BASEM.UNIT_BASEM`. -/
def UNIT_BASE (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m → BaseC cs χ m

def UNIT_STAR (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → PTlt m (Fintype.card B) → ∀ R Hb, IsBelts cs χ st m R Hb → (∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) →
      ∃ d Γ, ODDEND.STARm cs χ st m R d Γ ∧
        ∀ v, IsPl χ v → ∀ p, Lab χ st m (Joint χ st m v.1 ∅) p → ODDEND.NrA χ st m v (d v) (Joint χ st m v.1 ∅) p → Hb (Joint χ st m v.1 ∅) p = Γ v (Joint χ st m v.1 ∅) p

/-- **RANK2.** In rank 2 the base region and its rotations give full tubes on ALL `m`-clusters that fit at all walls and are the given belts over the belt clusters. -/
def UNIT_RANK2 (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → Fintype.card B = 2 → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → (∀ χ' : Bicolouring cs, BaseC cs χ' m) → ∀ R Hb, IsBelts cs χ st m R Hb →
      ∃ H, FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H ∧ ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅)

/-- **COVER** (GLUE and COVER). Full tubes on all facets, for a real form `R`, that fit at all walls and do not see the group element, are one flat covering of `V_ℂ^reg / W` by `V_ℂ^reg`. -/
def UNIT_COVER (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → ∀ R, IsRealFormm cs χ m R → ∀ T, FamF χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) (Fcs χ st m) T → InvF cs (Fcs χ st m) T → ∃ G : Reg cs → Orb cs, IsCov cs χ st m R T G

/-- **LIFT.** The flat covering that is the given belts over the belt clusters has one sheet over `V_ℂ^reg / W` and is the orbit map after a period map on the regular part. -/
def UNIT_LIFT (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → ∀ R Hb, IsBelts cs χ st m R Hb → (∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) →
      ∀ T G, IsCov cs χ st m R T G → Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T → ∃ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ ∧ (∀ e, G (Φ e) = oc cs e) ∧ SeesBelts cs χ st m Hb Φ

/-- **GERM.** A period map on the regular part that is the given belts over the belt clusters extends, with its inverse, over the mirrors near the `n` fundamental weights. (For `j` of colour FALSE the weight `ω_j` is on the ray of the place `(0, j)`; for `j` of colour TRUE it is, up to `W`,
on the ray of a place of the time `-1 - (m/2)h` if `m` is even, and on `ζ` times the ray of a place of the time `-1 - ((m-1)/2)h` if `m` is odd.) -/
def UNIT_GERM (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, IsSt cs χ st → ∀ R Hb, IsBelts cs χ st m R Hb → (∀ v, IsPl χ v → ∃ Θ, VChart cs χ st m R Hb v Θ) →
      ∀ Φ : Reg cs ≃ₜ Reg cs, IsPerReg cs χ st m Φ → SeesBelts cs χ st m Hb Φ → Germ cs Φ

/-- The goal for the levels in `E`. -/
def GOAL (E : ℕ → Prop) : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), E m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → HolFormm cs χ st m

section Close

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- tubes on all clusters give tubes on all facets that do not see the group element (`TUBE`, the part DESC) -/
theorem family_of_clusters (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B} (hst : IsSt cs χ st) {R : Reg cs → Set ((B → ℂ) → ℂ)} {Hb H : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs}
    (a1 : FamC χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} H) (a2 : ∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅)) :
    ∃ T, FamF χ st m (RotM cs χ m) (ODDEND.FullT cs χ m R) (Fcs χ st m) T ∧ InvF cs (Fcs χ st m) T ∧ Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb T := by
  obtain ⟨hda, -, hD, -⟩ := TUBE.unitProof_TUBE cs hM χ m hm st hst
  obtain ⟨hD1, -⟩ := hD (Orb cs) (RotM cs χ m) (ODDEND.FullT cs χ m R) {C | IsCl χ st m C} fun C hC => hC
  obtain ⟨G, c1, c2, c3⟩ := hD1 H a1
  have hUp : TUBE.Up χ st m {C | IsCl χ st m C} = Fcs χ st m := by
    ext A
    have := hda.2.2.2.2.2.1 A
    rw [← this]
    exact ⟨fun ⟨C, _, h⟩ => ⟨C, h⟩, fun ⟨C, h⟩ => ⟨C, h.1, h⟩⟩
  rw [hUp] at c1 c2
  refine ⟨G, c1, c2, ?_⟩
  rintro D ⟨s, rfl⟩ A y f hA p q hp hq
  rw [← a2 s]
  exact c3 _ (PERC.joint_cl hM χ hm hst s ∅) A y f hA p q hp hq

end Close

/-- the odd levels `m ≥ 3` and the even levels `m ≥ 2` together -/
theorem ge_two_of (h1 : GOAL fun m => Odd m ∧ 2 ≤ m) (h2 : GOAL fun m => Even m ∧ 2 ≤ m) : GOAL fun m => 2 ≤ m := by
  intro B W _ _ M _ _ cs hM χ m hm st hst
  rcases Nat.even_or_odd m with h | h
  · exact h2 B W M cs hM χ m ⟨h, hm⟩ st hst
  · exact h1 B W M cs hM χ m ⟨h, hm⟩ st hst

end ODDPLAN
