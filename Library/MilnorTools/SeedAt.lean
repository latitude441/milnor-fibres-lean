/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FlatOfCoord
public import Library.MilnorTools.TendsIff
public import Library.MilnorTools.GoalOddPair
public import Library.MilnorTools.ZeroIff
public import Library.MilnorTools.WallNear

@[expose] public section

namespace HOLM
end HOLM


set_option maxHeartbeats 1000000

open Topology Filter

namespace VTX

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open TUBE (WallF Vx Lab)

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open CLSOL (RR)

open HOLM (FlatCo)

open PERC (Joint)

open FANVM (lnk tA)

open ODDPLAN

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) {i : B} {r : ℕ} {P : Fin r → Set B}

/-- the space `U = Π_c V_c`, in the coordinates of the simple roots -/
abbrev US (P : Fin r → Set B) : Type := ∀ c, P c → ℂ

/-- the action of `W` on the coordinates -/
noncomputable def ac (g : W) (x : B → ℂ) : B → ℂ := vc cs (g • (vcH cs).symm x)

/-- the regular points of `U` -/
def URg (u : US P) : Prop := ∀ c, ∀ b ∈ RR (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (u c) ≠ 0

/-- the point `Φ_c(u_c)` of the fan space of `W_c` -/
noncomputable def fp (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (u : US P) (c : Fin r) : (P c →₀ ℝ) × (P c →₀ ℝ) := (toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))

/-- `ξ` is a holomorphic, equivariant section of the local forms `p` near the point `z` of the ray: `p (ξ u) = u`, `ξ 0 = z` -/
structure IsSec (z : B → ℂ) (p : ∀ c, (B → ℂ) → P c → ℂ) (ξ : US P → B → ℂ) : Prop where
  an : AnalyticAt ℂ ξ 0
  zero : ξ 0 = z
  sec : ∀ᶠ u in 𝓝 (0 : US P), ∀ c, p c (ξ u) = u c
  eqv : ∀ g : W, ac cs g z = z → ∀ᶠ u in 𝓝 (0 : US P), ξ (fun c => p c (ac cs g (ξ u))) = ac cs g (ξ u)

/-- the data of the smaller groups: ONE period map `Φ c` with all clauses (`hol`) for each component, whose flat coordinates are in the real form `R' c` (`perR`); from the package `PTP IsStd` -/
structure Small (st : B → B) (s' : ∀ c, P c → P c) (R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) : Prop where
  real : ∀ c, IsRealFormm (pcs cs (P c)) (pchi χ (P c)) m (R' c)
  hol : ∀ c, EXTENDM.IsHolForm (pcs cs (P c)) (pchi χ (P c)) (s' c) m (Φ c)
  perR : ∀ c (e : Reg (pcs cs (P c))) C y f A x, Fct (pchi χ (P c)) (s' c) m C y f A → Enu (pchi χ (P c)) (s' c) m C x → (∃ w, FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C y A x (Φ c e.1) w) →
    ∃ g, IsFramem (pcs cs (P c)) (pchi χ (P c)) m g e ∧ (∀ i, (fun z => g z i) ∈ R' c e) ∧ ∀ᶠ e' : Reg (pcs cs (P c)) in 𝓝 e, ∀ w, FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C y A x (Φ c e'.1) w → w = g (vc (pcs cs (P c)) e'.1)

/-- the point `z` of the ray on the system side, the local forms `p c` at `z`, and the real forms: the pull back of `R' c` is in `R` ((2) of S4) -/
structure Loc (R : Reg cs → Set ((B → ℂ) → ℂ)) (R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)) (i : B) (z : B → ℂ) (t : Fin r → ℂ) (p : ∀ c, (B → ℂ) → P c → ℂ) : Prop where
  mir : ∀ b ∈ RR cs, pr M b z = 0 ↔ b i = 0
  loc : ∀ c, VROT.IsLocC cs χ m (P c) z (t c) (p c)
  pull : ∀ᶠ x in 𝓝 z, ∀ e : Reg cs, vc cs e.1 = x → ∀ c, ∀ e' : Reg (pcs cs (P c)), vc (pcs cs (P c)) e'.1 = p c x → ∀ f ∈ R' c e', (fun y => f (p c y)) ∈ R e

end Def

section Reg

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- the facet `A` of the star of `u = v_i` belongs to the point `q` of the product of the smaller fans: `q_c` is in the closed star of `A'_c` for each `c` -/
def AtL (A : Finset Cl) (q : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) : Prop := ∀ c, ∃ B', (MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)).At (q c) (lnk χ hm2 hP hs i κ τ 1 c A) B'

/-- the number `t_A` of the fibre coordinate (`FANVM.fibre`): `Q^A_u = y + i t_A(p)` -/
noncomputable def tt (A : Finset Cl) (q : ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) : ℝ :=
  tA (X' := fun c => Vx (P c)) (E' := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (MP hM χ hm2 hst) (fun c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)) (vt χ st m i 1) (ph cs i κ τ 1) A q

/-- **ONE VALUE ON THE REGULAR PART.** `k` is one function on the regular points `u` of `U` near `0`: at each of them, for EACH facet `A` of the star of `v_i` that belongs to `Φ(u)`, `k + i t_A(Φ)` is, on the points near `u` that belong to `A`, a germ `g ∈ R` at `ξ(u)`, in the coordinate `u`;
`k` is invariant under the stabilizer of `z` -/
structure RegK (R : Reg cs → Set ((B → ℂ) → ℂ)) (z : B → ℂ) (p : ∀ c, (B → ℂ) → P c → ℂ) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) : Prop where
  ev : ∀ᶠ u in 𝓝 (0 : US P), URg cs u → ContinuousAt k u ∧ ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∀ A ∈ (MP hM χ hm2 hst).F, vt χ st m i 1 ∈ A → AtL χ hm2 hP hs κ τ A (fp cs Φ u) →
    ∃ g ∈ R x, ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g (ξ u')
  inv : ∀ g : W, ac cs g z = z → ∀ᶠ u in 𝓝 (0 : US P), URg cs u → k (fun c => p c (ac cs g (ξ u))) = k u

/-- the value at the vertex: `k` tends to `1` on one segment to `0` -/
def NormK (k : US P → ℂ) : Prop := ∃ u₀ : US P, (∀ s : ℝ, 0 < s → s ≤ 1 → URg cs ((s : ℂ) • u₀)) ∧ Tendsto (fun s : ℝ => k ((s : ℂ) • u₀)) (𝓝[>] 0) (𝓝 1)

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

/-- **THE SEED OF THE BELT `J_s`** (`s = t_v` or `t_v - 1`, `v = va χ i`): in each neighbourhood of `0` there are a regular point `u`, a facet `A` over `J_s` with the vertex `v_i`, `Φ(u)` in its closed star, and the germ `g ∈ R` of the coordinate `v`, `g = k + i t_A(Φ)`,
such that for `x'` near `x = ξ(u)`: if `e` is a point of the fan space with the base point `Φ(p(x'))` and with the flat coordinates `w` at `A`, `w_v = g(x')`, then `Re w > 0` and the belt tube of `J_s` at `w` is the orbit of `x'` -/
def SeedK (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (p : ∀ c, (B → ℂ) → P c → ℂ) (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (ξ : US P → B → ℂ) (k : US P → ℂ) (s : ℤ) : Prop :=
  ∀ N ∈ 𝓝 (0 : US P), ∃ u ∈ N, ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∃ (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Finset Cl) (xl : B → ℤ × B) (j : B), Fct χ st m (Joint χ st m s ∅) y f (A : Set Cl) ∧ Enu χ st m (Joint χ st m s ∅) xl ∧
    y (va χ i) = TWM.fundW M i ∧ xl j = va χ i ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u) ∧ ∃ g ∈ R x, (∀ᶠ u' in 𝓝 u, k u' + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u') = g (ξ u')) ∧
      ∀ᶠ x' in 𝓝 (ξ u), ∀ (e : VC cs) (w : B → ℂ), (∀ c, FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e) = fp cs Φ (fun c => p c x') c) → FlatCo cs χ st m (Joint χ st m s ∅) y (A : Set Cl) xl e w → w j = g x' →
        (∀ l, 0 < (w l).re) ∧ ∀ q, Lab χ st m (Joint χ st m s ∅) q → (∀ l, q (xl l) = w l) → ∀ h : (vcH cs).symm x' ∈ Reg cs, Hb (Joint χ st m s ∅) q = oc cs ⟨_, h⟩

end Reg

section Move

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the clauses `src`, `inv`, `reg`, `flat` of a vertex chart, at any point `e₀` in the place of the ray point (`VBELT.PreChart` is the case `e₀ = vray v`) -/
structure PreAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (e₀ : VC cs) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) : Prop where
  src : e₀ ∈ Θ.source
  inv : ∀ g : W, g • e₀ = e₀ → ∀ e ∈ Θ.source, g • e ∈ Θ.source ∧ Θ (g • e) = g • Θ e
  reg : ∀ e ∈ Θ.source, (Θ e ∈ Reg cs ↔ e ∈ Reg cs)
  flat : ∀ e ∈ Θ.source, ∀ h : Θ e ∈ Reg cs, ∀ C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x e w) →
    ∃ g, IsFramem cs χ m g ⟨Θ e, h⟩ ∧ (∀ i, (fun z => g z i) ∈ R ⟨Θ e, h⟩) ∧ ∀ᶠ e' in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x e' w → w = g (vc cs (Θ e'))

/-- the seed of the belt `J_s` at the vertex `v_i = [va i; ω_i]`, for a chart `Θ` at its ray point `e₀` (`VBELT.Seed`, with the condition `y v = ω_i` in the place of `y v = l_v`) -/
def SeedAt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (i : B) (e₀ : VC cs) (Θ : OpenPartialHomeomorph (VC cs) (VC cs)) (s : ℤ) : Prop :=
  ∀ N ∈ 𝓝 e₀, ∃ y f A x, Fct χ st m (Joint χ st m s ∅) y f A ∧ Enu χ st m (Joint χ st m s ∅) x ∧ y (va χ i) = TWM.fundW M i ∧ ∃ e ∈ N ∩ Θ.source, (∃ w, FlatCo cs χ st m (Joint χ st m s ∅) y A x e w ∧ ∀ l, 0 < (w l).re) ∧
    ∀ᶠ e' in 𝓝 e, ∀ h : Θ e' ∈ Reg cs, ∀ w, FlatCo cs χ st m (Joint χ st m s ∅) y A x e' w → (∀ l, 0 < (w l).re) → ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ l, p (x l) = w l) → Hb (Joint χ st m s ∅) p = oc cs ⟨Θ e', h⟩

/-- the ray point of the vertex `v_i = [va i; ω_i]` -/
noncomputable def e0 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) : VC cs := toVC cs (VIII11M.rv χ m false (vt χ st m i 1))

end Move

def UNIT_REGK : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M), 2 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ) (hm : Odd m) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st),
    PTP IsStd m (Fintype.card B) → ∀ R Hb, IsBelts cs χ st m R Hb → IsStd B W M cs χ st m R Hb →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ, LINKM.LABELS cs χ st m i P s' κ τ → LINKM.CLUSTERS cs χ st m i P s' κ → ∀ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ),
    ∃ R' Φ z t p, Small cs χ m st s' R' Φ ∧ Loc cs χ m R R' i z t p ∧ ∀ ξ, IsSec cs z p ξ →
      ∃ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k ∧ NormK (cs := cs) k ∧ ∃ s, (s = (va χ i).1 ∨ s = (va χ i).1 - 1) ∧ SeedK hM χ hm2 hst hP hs κ τ hF hW R Hb p Φ ξ k s

/-- **(2) EXT: `k` EXTENDS CONTINUOUSLY OVER THE MIRRORS AND TO `0`.** Way: STAIR.Dat.ext, HART.ext, the windows WINB (ob-lean-stein), Euler (`TAU`), DATM. -/
def UNIT_EXT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p →
    ∀ ξ, IsSec cs z p ξ → ∀ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k → NormK (cs := cs) k → ∃ N ∈ 𝓝 (0 : US P), ∃ k' : US P → ℂ, ContinuousOn k' N ∧ (∀ u ∈ N, URg cs u → k' u = k u) ∧ k' 0 = 1

/-- **(4) DATM: THE STAIRCASE DATA OF THE PRODUCT OF THE SMALLER FANS**: finitely many rays `rr`, coordinates `cc ≥ 0` (the numbers `ψ_v`, `φ_v` of the components); along the rays of the cone of a point the facets stay and `t_A` is linear -/
def UNIT_DATM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st)
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ),
    let EE := ∀ c, (P c → ℝ) × (P c → ℝ)
    let F : EE → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ) := fun q c => (toVC (pcs cs (P c))).symm (q c)
    ∃ (I : Type) (_ : Fintype I) (rr : I → EE) (cc : EE → I → ℝ), STAIR.Dat rr cc Set.univ {q : EE | ∀ c, (q c : VC (pcs cs (P c))) ∈ Reg (pcs cs (P c))} ∧
      (∀ A q l, 0 < cc q l → ∀ s, 0 ≤ s → s < cc q l → (AtL χ hm2 hP hs κ τ A (F (q - s • rr l)) ↔ AtL χ hm2 hP hs κ τ A (F q)) ∧
        (AtL χ hm2 hP hs κ τ A (F q) → tt hM χ hm2 hst hP hs κ τ A (F (q - s • rr l)) = tt hM χ hm2 hst hP hs κ τ A (F q) - s * tt hM χ hm2 hst hP hs κ τ A (F (rr l)))) ∧
      ∀ A q (l : ℝ), 0 < l → (AtL χ hm2 hP hs κ τ A (F (l • q)) ↔ AtL χ hm2 hP hs κ τ A (F q)) ∧ (AtL χ hm2 hP hs κ τ A (F q) → tt hM χ hm2 hst hP hs κ τ A (F (l • q)) = l * tt hM χ hm2 hst hP hs κ τ A (F q))

/-- **(5) FEQ: THE STABILIZER ACTS ON THE FIBRE CHART** of the star of `v_i`. The stabilizer of the ray point is `W_(I - i)`. If `g` in it acts on `V_(P c)` as `u c`, then the base points of `g e` are `u_c` times those of `e`, and the fibre coordinate `y = Q^A_v - i t_A` of `g e` is that of `e` -/
def UNIT_FEQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st)
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (g : W),
    (g • e0 cs χ st m i = e0 cs χ st m i ↔ g ∈ F16.parabolic cs {j | j ≠ i}) ∧
    (g ∈ F16.parabolic cs {j | j ≠ i} → ∀ u : ∀ c, F13.parabolic cs (P c), LINKM.Pts cs g u → ∀ e : VC cs, 0 < psiV χ st m ((toVC cs).symm e) (vt χ st m i 1) → 0 < psiV χ st m ((toVC cs).symm (g • e)) (vt χ st m i 1) ∧
      (∀ c, toVC (pcs cs (P c)) (FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm (g • e))) = u c • toVC (pcs cs (P c)) (FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e))) ∧
      ∀ A A' A1 A1', (MP hM χ hm2 hst).At ((toVC cs).symm e) A A' → (MP hM χ hm2 hst).At ((toVC cs).symm (g • e)) A1 A1' →
        (MP hM χ hm2 hst).QA A1 ((toVC cs).symm (g • e)) (vt χ st m i 1) - Complex.I * tt hM χ hm2 hst hP hs κ τ A1 (fun c => FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm (g • e))) =
          (MP hM χ hm2 hst).QA A ((toVC cs).symm e) (vt χ st m i 1) - Complex.I * tt hM χ hm2 hst hP hs κ τ A (fun c => FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e)))

/-- **(5') SEQ: the same on the system side** -/
def UNIT_SEQ : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)),
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B), Comps M {i} P → ∀ R' z t p, Loc cs χ m R R' i z t p → ∀ g : W, (ac cs g z = z ↔ g ∈ F16.parabolic cs {j | j ≠ i}) ∧
      (g ∈ F16.parabolic cs {j | j ≠ i} → ∃ u : ∀ c, F13.parabolic cs (P c), LINKM.Pts cs g u ∧ ∀ᶠ x in 𝓝 z, ∀ c, p c (ac cs g x) = ac (pcs cs (P c)) (u c) (p c x))

/-- **(6) ASM: THE CHART AT `v_i`.** Way: `(p, τ)`, the shear `(u, t) ↦ (u, K t + k'(u))`, `Φ × id`, and the inverse of `FANVM.fibre`, as open partial homeomorphisms; `flat` from `FANVM.flat_of_link`; `inv` from FEQ. -/
def UNIT_ASM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p →
    ∀ ξ, IsSec cs z p ξ → ∀ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k → (∃ N ∈ 𝓝 (0 : US P), ∃ k' : US P → ℂ, ContinuousOn k' N ∧ (∀ u ∈ N, URg cs u → k' u = k u) ∧ k' 0 = 1) →
      ∃ Θ, PreAt cs χ st m R (e0 cs χ st m i) Θ ∧ ∀ s, SeedK hM χ hm2 hst hP hs κ τ hF hW R Hb p Φ ξ k s → SeedAt cs χ st m Hb i (e0 cs χ st m i) Θ s

/-- **(7) MOVE: FROM `v_i = [va i; ω_i]` TO THE PLACE `va χ i`**: `l_(va i) = g ω_i`, `g = Fw χ (va i).1`; the chart `g ∘ Θ ∘ g⁻¹` -/
def UNIT_MOVE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ (st : B → B), IsSt cs χ st → ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs), IsRealFormm cs χ m R →
    ∀ (i : B) Θ s, PreAt cs χ st m R (e0 cs χ st m i) Θ → SeedAt cs χ st m Hb i (e0 cs χ st m i) Θ s → ∃ Θ', VBELT.PreChart cs χ st m R (va χ i) Θ' ∧ VBELT.Seed cs χ st m Hb (va χ i) Θ' s

end VTX
