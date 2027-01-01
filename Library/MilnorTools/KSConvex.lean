/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.InvarianceConv
public import Library.MilnorTools.HolFormm

@[expose] public section

/-!
# Full tubes over all clusters from the belts and the stars, rank at least three

HAND PROOF. A full tube of a cluster is a flat map on `{Re w_j > 0}`, in the coordinates of the labels. At a wall the labels in a set `A` are flipped: `p'_k = -p_k` for `k` in `A`, and `p'_e = p_e + ∑ c_ek p_k` for the others (`flS`). `KS` is the set of the imaginary parts for which the flipped point has all imaginary parts positive; it is an open convex cone. `hat` is the continuation of a tube by a quarter turn. Two tubes fit at a wall if one is the continuation of the other over the tube on this cone (`Fit`).
(1) Two flat maps on a convex set that agree near one point agree (`ident`). An explicit point near the ray of a label `k`, just before the wall (`pt_wall`), shows with this: if two tubes fit, and the first is the local map near the ray of `k`, then the second is so too (`transport`); and two tubes that are the local maps of one star fit (`wall_fit`).
(2) The step (`step_tube`). Let two flips of one cluster, at disjoint sets of labels, have full tubes, and let there be one more label `k`. The two continuations are flat on the tubes over the two cones, and both agree with the star near the ray of `k`. The closures of the cones contain the unit vectors (with sign) off the flipped sets. The extension theorem for flat maps on such tubes then gives one flat map on the full tube of the cluster, and it fits with both.
(3) A cluster is known if it has a full tube that is the map of the star near the ray of each of its labels (`Good`). The belt clusters are known (`good_belt`): the labels at the first time are given, and those at the next time come by (1) from the next belt. By (2) each joint between two belts is known (`good_joint`), and a cluster is known if a next flip and a previous flip, at two different labels, are known (`good_step`; here the rank is at least three). By the reachability theorem for clusters these two rules reach every cluster (`all_tubes`), and by (1) all walls fit.
(4) `unitProof_ODDEND` applies this to the tubes of a real form. The flow of the real form gives the actions by scaling and by rotation. The family over the clusters then gives a family over the facets of the fan that does not see the group element.

FIDELITY. This is a support file. It states no printed result of the paper. The main theorem takes the stars at the labels and the tubes over the belts as hypotheses, and its last part has the covering statement `COVLIFT` as one more hypothesis.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.unusedSimpArgs false

set_option linter.unusedFintypeInType false

namespace ODDEND

open Set Filter Topology

section Defs

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- `Re w > 0` -/
def RP (B : Type*) : Set (B → ℂ) := {w | ∀ j, 0 < (w j).re}

/-- **THE FLIP OF A SET `A` OF LABELS IN COORDINATES**: `p'_k = - p_k` for `k` in `A`, `p'_e = p_e + ∑_(k in A) c_ek p_k` for the other `e` -/
def flS (A : Finset B) (c : B → B → ℝ) (w : B → ℂ) : B → ℂ := fun j => if j ∈ A then -w j else w j + ∑ k ∈ A, (c j k : ℂ) * w k

end Defs

section Stars

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}

/-- **NEAR THE RAY OF THE LABEL `v`**, all other coordinates in the sector `|Im| < 2 Re` -/
def NrA (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) (d : ℝ) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) : Prop :=
  ‖p v - 1‖ < d ∧ ∀ e ∈ D, ¬ SL χ st m v e → ‖p e‖ < d ∧ |(p e).im| < 2 * (p e).re

/-- **NEAR THE RAY OF THE LABEL `v`**, all other coordinates in the sector `|Re| < 2 σ Im`, `σ = 1` or `-1` -/
def NrB (χ : Bicolouring cs) (st : B → B) (m : ℕ) (σ : ℝ) (v : ℤ × B) (d : ℝ) (D : Set (ℤ × B)) (p : ℤ × B → ℂ) : Prop :=
  ‖p v - 1‖ < d ∧ ∀ e ∈ D, ¬ SL χ st m v e → ‖p e‖ < d ∧ |(p e).re| < 2 * (σ * (p e).im)

/-- **A STAR AT THE LABEL `v`**: for each `m`-cluster `D` that contains `v` a map `Γ D`, defined near the ray of `v` in the three sectors. (flat) it is flat there; (next), (prev) at each wall between two clusters that contain `v` the maps agree in the coordinates of the fan. -/
structure Star (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Fl : ((B → ℂ) → X) → (B → ℂ) → Prop) (v : ℤ × B) (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → X) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  flat : ∀ D, IsCl χ st m D → v ∈ D → ∀ x : B → ℤ × B, Enu χ st m D x → ∃ G : (B → ℂ) → X, ∀ p, Lab χ st m D p → (NrA χ st m v d D p ∨ NrB χ st m 1 v d D p ∨ NrB χ st m (-1) v d D p) →
    Fl G (fun i => p (x i)) ∧ Γ D p = G fun i => p (x i)
  next : ∀ D D' b b' c, WallC χ st m D D' b b' c → v ∈ D → v ∈ D' → ∀ p p', Lab χ st m D p → Lab χ st m D' p' → p' b' = -p b → (∀ e ∈ Rem χ st m D b, p' e = p e + c e * p b) →
    NrA χ st m v d D p → NrB χ st m 1 v d D' p' → Γ D p = Γ D' p'
  prev : ∀ D D' b b' c, WallC χ st m D D' b b' c → v ∈ D → v ∈ D' → ∀ p p', Lab χ st m D p → Lab χ st m D' p' → p' b' = -p b → (∀ e ∈ Rem χ st m D b, p' e = p e + c e * p b) →
    NrB χ st m (-1) v d D p → NrA χ st m v d D' p' → Γ D p = Γ D' p'

/-- **THE NUMBERS OF THE BELT FLIPS** at the time `s`: `d_(s,k) + d_(s+2,k) = ∑_e c_ek d_(s+1,e)`, the sum over the places at the time `s + 1` -/
def BC (χ : Bicolouring cs) (s : ℤ) (c : B → B → ℝ) : Prop :=
  (∀ e k, ¬ IsPl χ (s + 1, e) → c e k = 0) ∧ ∀ k, IsPl χ (s, k) → dv χ (s, k) + dv χ (s + 2, k) = ∑ e, c e k • dv χ (s + 1, e)

open Classical in
/-- the nodes of the places at the time `s` with node in `S'` and not in `S` -/
noncomputable def Fl0 (χ : Bicolouring cs) (s : ℤ) (S S' : Set B) : Finset B := Finset.univ.filter fun i => IsPl χ (s, i) ∧ i ∈ S' ∧ i ∉ S

/-- **THE STAR AT `v` SEES THE JOINTS**: for `S ⊆ S'` the joint `J_s(S')` is the flip of the joint `J_s(S)` at the labels `(s, i)`, `i ∈ S' - S`, all at once: `p'_(s+2,i) = - p_(s,i)`, `p'_(s+1,e) = p_(s+1,e) + ∑_i c_ei p_(s,i)`, the other coordinates do not change. (`PERC.jp χ s S` is the list of the places of the joint.)
If `v` is a label of both, then the two maps of the star agree: before the wall `p` is near the ray of `v` in the sector round the positive reals and `p'` in the sector round `i`; after the wall `p` is in the sector round `-i` and `p'` in the sector round the positive reals. -/
def StarJ (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → X) : Prop :=
  ∀ s S S' c, S ⊆ S' → BC χ s c → v ∈ Joint χ st m s S → v ∈ Joint χ st m s S' → ∀ p p', Lab χ st m (Joint χ st m s S) p → Lab χ st m (Joint χ st m s S') p' →
    (fun i => p' (jp χ s S' i)) = flS (Fl0 χ s S S') c (fun i => p (jp χ s S i)) →
    (NrA χ st m v d (Joint χ st m s S) p → NrB χ st m 1 v d (Joint χ st m s S') p' → Γ (Joint χ st m s S) p = Γ (Joint χ st m s S') p') ∧
      (NrB χ st m (-1) v d (Joint χ st m s S) p → NrA χ st m v d (Joint χ st m s S') p' → Γ (Joint χ st m s S) p = Γ (Joint χ st m s S') p')

open Classical in
/-- **THE BELT IS GIVEN**: for each time `s` a full tube `H₀` on the belt cluster `J_s` (the times `s`, `s + 1`); (fit) `J_s` and `J_(s+1)` fit at their wall (all labels at the time `s` are flipped at once): for `Re p > 0`, `Im p_(s,k) < 0`, `Im p' > 0` on the time `s + 1`: `H₀(J_s)(p) = ζ · H₀(J_(s+1))(- i p')` (`Rot x y` says `y = ζ · x`);
(seen) near the ray of each place `v` the tube of the belt `J_(t_v)` is the map of the star at `v`. -/
structure Belt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Fl : ((B → ℂ) → X) → (B → ℂ) → Prop) (Rot : X → X → Prop) (d : ℤ × B → ℝ) (Γ : ℤ × B → Set (ℤ × B) → (ℤ × B → ℂ) → X) (H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X) : Prop where
  tube : ∀ s, ∃ f : (B → ℂ) → X, (∀ w ∈ RP B, Fl f w) ∧ ∀ p, Lab χ st m (Joint χ st m s ∅) p → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → H₀ (Joint χ st m s ∅) p = f fun i => p (jp χ s ∅ i)
  fit : ∀ s c, BC χ s c → ∀ p p', Lab χ st m (Joint χ st m s ∅) p → Lab χ st m (Joint χ st m (s + 1) ∅) p' → (∀ k, IsPl χ (s, k) → p' (s + 2, k) = -p (s, k)) →
    (∀ e, IsPl χ (s + 1, e) → p' (s + 1, e) = p (s + 1, e) + ∑ k, if IsPl χ (s, k) then (c e k : ℂ) * p (s, k) else 0) → (∀ a ∈ Joint χ st m s ∅, 0 < (p a).re) → (∀ k, IsPl χ (s, k) → (p (s, k)).im < 0) →
    (∀ e, IsPl χ (s + 1, e) → 0 < (p' (s + 1, e)).im) → Rot (H₀ (Joint χ st m (s + 1) ∅) fun a => -Complex.I * p' a) (H₀ (Joint χ st m s ∅) p)
  seen : ∀ v, IsPl χ v → ∀ p, Lab χ st m (Joint χ st m v.1 ∅) p → NrA χ st m v (d v) (Joint χ st m v.1 ∅) p → H₀ (Joint χ st m v.1 ∅) p = Γ v (Joint χ st m v.1 ∅) p

end Stars

section Level

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw dv)

open VIII11M (IsCl Fcs)

open FIVEFLIPS (Rem)

open PERC (Joint)

open TUBE (Lab FamC FamF InvF Same RotM FlatM)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

def STARm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (d : ℤ × B → ℝ) (Γ : ℤ × B → Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) : Prop :=
  ∀ v, IsPl χ v → Star χ st m (RAYM.Flm cs χ m R) v (d v) (Γ v) ∧ StarJ χ st m v (d v) (Γ v)

def BELTm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (d : ℤ × B → ℝ) (Γ : ℤ × B → Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) : Prop :=
  Belt χ st m (RAYM.Flm cs χ m R) (RotM cs χ m) d Γ Hb

/-- a full tube of level `m` for the real form `R`: flat in the sense of `TUBE.FlatM`, and a tube for `R` on `{Re w_j > 0}` -/
def FullT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ : (B → ℂ) → Orb cs) : Prop := FlatM cs χ m Φ ∧ RAYM.IsTubem cs χ m R Φ (RP B)

def PerReg (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∃ Φ : Reg cs ≃ₜ Reg cs, (∀ (g : W) (e : Reg cs), Φ (g • e) = g • Φ e) ∧
    ∀ (e : Reg cs) C y f A x, VIII11M.Fct χ st m C y f A → VIII11M.Enu χ st m C x → (∃ w, HOLM.FlatCo cs χ st m C y A x (Φ e).1 w) →
      ∃ G : (B → ℂ) → B → ℂ, (∀ᶠ e' in 𝓝 e, ∀ w, HOLM.FlatCo cs χ st m C y A x (Φ e').1 w → w = G (vc cs e'.1)) ∧
        (∀ i, SOLM.IsSolm cs χ m (fun z => G z i) (vc cs e.1)) ∧ (fderiv ℂ G (vc cs e.1)).IsInvertible ∧ ∀ f, SOLM.IsSolm cs χ m f (vc cs e.1) → ∃ c : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, c i * G z i

def COVLIFT (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Hb : Set (ℤ × B) → (ℤ × B → ℂ) → Orb cs) : Prop :=
  ∀ G, FamF χ st m (RotM cs χ m) (FullT cs χ m R) (Fcs χ st m) G → InvF cs (Fcs χ st m) G → Same χ st m {D | ∃ s, D = Joint χ st m s ∅} Hb G → PerReg cs χ st m

end Defs

/-- **ALL FULL TUBES FROM THE BELTS AND THE STARS**, every level `m ≥ 1` (odd and even), every finite irreducible `W` of rank at least three. `R` is a real form of the solutions of level `m` that is on the tube the real span of `u_j p_j`, `p` the edge basis (there is one at each level: `ODDREAL` for odd `m`, `HREALM` for even `m`).
(1) For each `m`-cluster `C` there is a full tube `H C`; these maps fit at EVERY wall between two `m`-clusters; over the belts they are the given maps; near the ray of each label `v` of `C`, in the sector round the positive reals, `H C` is the map of the star at `v`.
(2) The same maps are a family `G` of full tubes over all facets of the fan of level `m`, fitting at every wall between facets, that does not see the group element. (3) With `COVLIFT` for these belts the period theorem of level `m` holds on the regular part. -/
def UNIT_ODDEND : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 3 ≤ Fintype.card B → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
    ∀ ω : B → B →₀ ℝ, F8.IsFundamentalWeights M ω → ∀ p, IsEdgeBasism cs χ m ω p → ∀ u : B → ℂ, (∀ j, u j ≠ 0) → ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRealFormm cs χ m R → FLOWM.SpanOn cs u p R →
    ∀ d Γ Hb, STARm cs χ st m R d Γ → BELTm cs χ st m R d Γ Hb →
      (∃ H G,
        FamC χ st m (RotM cs χ m) (FullT cs χ m R) {C | IsCl χ st m C} H ∧ (∀ s, H (Joint χ st m s ∅) = Hb (Joint χ st m s ∅)) ∧
        (∀ C, IsCl χ st m C → ∀ v ∈ C, ∀ p, Lab χ st m C p → NrA χ st m v (d v) C p → H C p = Γ v C p) ∧
        FamF χ st m (RotM cs χ m) (FullT cs χ m R) (Fcs χ st m) G ∧ InvF cs (Fcs χ st m) G ∧ Same χ st m {C | IsCl χ st m C} H G) ∧
      (COVLIFT cs χ st m R Hb → PerReg cs χ st m)

end Level

end ODDEND

section

namespace ODDEND

open Set Filter Topology RAY

section Core

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*}

/-- THE ROTATION on `ℂ^B`: `w ↦ e^(it) w` -/
noncomputable def roA (t : ℝ) (w : B → ℂ) : B → ℂ := Complex.exp (t * Complex.I) • w

/-- flatness does not change under a real invertible linear change of the coordinates -/
def LinSys (Fl : ((B → ℂ) → X) → (B → ℂ) → Prop) : Prop :=
  ∀ T T' : Matrix B B ℝ, T * T' = 1 → ∀ f w, Fl f (fun i => ∑ j, (T i j : ℂ) * w j) → Fl (fun v => f fun i => ∑ j, (T i j : ℂ) * v j) w

theorem flS_flS (A : Finset B) (c : B → B → ℝ) (w : B → ℂ) : flS A c (flS A c w) = w := by
  funext j; by_cases h : j ∈ A
  · simp [flS, h]
  · have h1 : ∑ k ∈ A, (c j k : ℂ) * flS A c w k = -∑ k ∈ A, (c j k : ℂ) * w k := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k hk => by simp [flS, hk]
    have h2 : flS A c (flS A c w) j = flS A c w j + ∑ k ∈ A, (c j k : ℂ) * flS A c w k := by
      conv_lhs => unfold flS
      rw [ite_eq_right h]; rfl
    rw [h2, h1]; simp [flS, h]

theorem flS_cont (A : Finset B) (c : B → B → ℝ) : Continuous (flS A c) := by
  refine continuous_pi fun j => ?_
  by_cases h : j ∈ A <;> simp only [flS, h, ite_true, ite_false] <;> fun_prop

theorem flS_smul (A : Finset B) (c : B → B → ℝ) (z : ℂ) (w : B → ℂ) : flS A c (z • w) = z • flS A c w := by
  funext j; by_cases h : j ∈ A
  · simp [flS, h]
  · simp only [flS, h, ite_false, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring

/-- the matrix of the flip -/
def flM (A : Finset B) (c : B → B → ℝ) : Matrix B B ℝ := fun j k => if j ∈ A then (if k = j then -1 else 0) else (if k = j then 1 else 0) + (if k ∈ A then c j k else 0)

theorem flM_ap (A : Finset B) (c : B → B → ℝ) (w : B → ℂ) : (fun j => ∑ k, (flM A c j k : ℂ) * w k) = flS A c w := by
  funext j; by_cases h : j ∈ A
  · simp [flM, flS, h, apply_ite Complex.ofReal, ite_mul]
  · simp [flM, flS, h, add_mul, Finset.sum_add_distrib, apply_ite Complex.ofReal, ite_mul, Finset.sum_ite_mem]

theorem flM_sq (A : Finset B) (c : B → B → ℝ) : flM A c * flM A c = 1 := by
  have h : ∀ w : B → ℂ, (fun j => ∑ k, ((flM A c * flM A c) j k : ℂ) * w k) = w := fun w => by
    conv_rhs => rw [← flS_flS A c w, ← flM_ap A c, ← flM_ap A c]
    funext j
    simp only [Matrix.mul_apply, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  ext j k
  have h1 := congrFun (h (Pi.single k 1)) j
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [Matrix.one_apply]
  apply Complex.ofReal_injective
  rw [h1]; split_ifs <;> simp

/-- **THE CONE OF THE FLIP OF A SET**: `σ y_k < 0` for `k` in `A`, `σ (y_e + ∑ c_ek y_k) > 0` for the other `e` -/
def KS (σ : ℝ) (A : Finset B) (c : B → B → ℝ) : Set (B → ℝ) := {y | (∀ k ∈ A, σ * y k < 0) ∧ ∀ e, e ∉ A → 0 < σ * (y e + ∑ k ∈ A, c e k * y k)}

theorem KS_open (σ : ℝ) (A : Finset B) (c : B → B → ℝ) : IsOpen (KS σ A c) := by
  have h : KS σ A c = (⋂ k, {y : B → ℝ | k ∈ A → σ * y k < 0}) ∩ ⋂ e, {y : B → ℝ | e ∉ A → 0 < σ * (y e + ∑ k ∈ A, c e k * y k)} := by ext y; simp [KS]
  rw [h]
  refine (isOpen_iInter_of_finite fun k => ?_).inter (isOpen_iInter_of_finite fun e => ?_)
  · by_cases hk : k ∈ A
    · simpa [hk] using isOpen_lt (by fun_prop : Continuous fun y : B → ℝ => σ * y k) continuous_const
    · simp [hk]
  · by_cases he : e ∈ A
    · simp [he]
    · simpa [he] using isOpen_lt continuous_const (by fun_prop : Continuous fun y : B → ℝ => σ * (y e + ∑ k ∈ A, c e k * y k))

theorem KS_sum (A : Finset B) (c : B → B → ℝ) (e : B) (s t : ℝ) (x y : B → ℝ) : ∑ k ∈ A, c e k * (s * x k + t * y k) = s * ∑ k ∈ A, c e k * x k + t * ∑ k ∈ A, c e k * y k := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring

theorem KS_convex (σ : ℝ) (A : Finset B) (c : B → B → ℝ) : Convex ℝ (KS σ A c) := by
  refine convex_iff_forall_pos.2 fun x hx y hy s t hs ht _ => ⟨fun k hk => ?_, fun e he => ?_⟩
  · have h1 := mul_pos hs (neg_pos.2 (hx.1 k hk))
    have h2 := mul_pos ht (neg_pos.2 (hy.1 k hk))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith
  · have h1 := mul_pos hs (hx.2 e he)
    have h2 := mul_pos ht (hy.2 e he)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [KS_sum]; nlinarith

theorem KS_cone (σ : ℝ) (A : Finset B) (c : B → B → ℝ) : Cone (KS σ A c) := fun y hy s hs => by
  refine ⟨fun k hk => ?_, fun e he => ?_⟩
  · have := mul_pos hs (neg_pos.2 (hy.1 k hk))
    simp only [Pi.smul_apply, smul_eq_mul]; nlinarith
  · have h1 := mul_pos hs (hy.2 e he)
    have h2 := KS_sum A c e s 0 y y
    simp only [zero_mul, add_zero] at h2
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]; nlinarith

theorem KS_ne {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (A : Finset B) (c : B → B → ℝ) : (KS σ A c).Nonempty := by
  have h : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun e => if e ∈ A then -σ else σ * (1 + ∑ k ∈ A, c e k), fun k hk => ?_, fun e he => ?_⟩
  · simp only [hk, ite_true]; nlinarith
  · have h1 : ∑ k ∈ A, c e k * (if k ∈ A then -σ else σ * (1 + ∑ l ∈ A, c k l)) = -σ * ∑ k ∈ A, c e k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]; ring
    simp only [he, ite_false]; rw [h1]
    have : σ * (σ * (1 + ∑ k ∈ A, c e k) + -σ * ∑ k ∈ A, c e k) = σ * σ := by ring
    rw [this, h]; norm_num

/-- the closure of the cone contains the vectors `σ e_j`, `j` not in `A` -/
theorem KS_single {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (A : Finset B) (c : B → B → ℝ) {j : B} (hj : j ∉ A) : Pi.single j σ ∈ closure (KS σ A c) := by
  obtain ⟨z, hz⟩ := KS_ne hσ A c
  have h1 : Tendsto (fun t : ℝ => Pi.single j σ + t • z) (𝓝[>] 0) (𝓝 (Pi.single j σ)) := by
    have : Tendsto (fun t : ℝ => (Pi.single j σ : B → ℝ) + t • z) (𝓝 0) (𝓝 (Pi.single j σ + (0 : ℝ) • z)) := (by fun_prop : Continuous fun t : ℝ => (Pi.single j σ : B → ℝ) + t • z).tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  have h2 := KS_cone σ A c z hz t ht'
  have h : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h0 : ∀ k ∈ A, (Pi.single j σ : B → ℝ) k = 0 := fun k hk => Pi.single_eq_of_ne (fun h : k = j => hj (h ▸ hk)) _
  refine ⟨fun k hk => ?_, fun e he => ?_⟩
  · have := h2.1 k hk
    rw [Pi.add_apply, h0 k hk, zero_add]; exact this
  · have h3 := h2.2 e he
    have h4 : 0 ≤ σ * (Pi.single j σ : B → ℝ) e := by
      by_cases h5 : e = j
      · subst h5; rw [Pi.single_eq_same, h]; norm_num
      · rw [Pi.single_eq_of_ne h5, mul_zero]
    have h6 : ∑ k ∈ A, c e k * ((Pi.single j σ : B → ℝ) + t • z) k = ∑ k ∈ A, c e k * (t • z) k := Finset.sum_congr rfl fun k hk => by rw [Pi.add_apply, h0 k hk, zero_add]
    rw [h6, Pi.add_apply]; nlinarith

variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q C S : ℝ → X → X}

theorem LinSys.flip (hL : LinSys Fl) {f : (B → ℂ) → X} {A : Finset B} {c : B → B → ℝ} {w : B → ℂ} (h : Fl f (flS A c w)) : Fl (fun v => f (flS A c v)) w := by
  have := hL _ _ (flM_sq A c) f w (by rw [flM_ap]; exact h)
  simpa only [flM_ap] using this

/-- the continuation of a tube map by the quarter turn: `ζ^σ · f(- σ i w)` -/
noncomputable def hat (Q : ℝ → X → X) (σ : ℝ) (f : (B → ℂ) → X) (w : B → ℂ) : X := Q (σ * (Real.pi / 2)) (f (roA (-(σ * (Real.pi / 2))) w))

theorem roA_q {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : B → ℂ) : roA (-(σ * (Real.pi / 2))) w = (-(σ * Complex.I)) • w := by
  have h1 : Complex.exp (((-(σ * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = -(σ * Complex.I) := by
    rcases hσ with rfl | rfl
    · have : (((-(1 * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = -(Real.pi / 2 * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]; simp
    · have : (((-(-1 * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) = Real.pi / 2 * Complex.I := by push_cast; ring
      rw [this, Complex.exp_pi_div_two_mul_I]; simp
  unfold roA; rw [h1]

/-- `σ Im w > 0` -/
def UP (B : Type*) (σ : ℝ) : Set (B → ℂ) := {w | ∀ j, 0 < σ * (w j).im}

/-- **THE FIT OF TWO TUBES AT A WALL.** `σ = 1`: the second cluster is the NEXT flip of the first at the labels in `A`; `σ = -1`: the previous flip. -/
def Fit (Q : ℝ → X → X) (σ : ℝ) (A : Finset B) (c : B → B → ℝ) (f f' : (B → ℂ) → X) : Prop := ∀ w ∈ Tb (Pos B) (KS σ A c), f w = hat Q σ f' (flS A c w)

theorem flS_im (A : Finset B) (c : B → B → ℝ) (w : B → ℂ) {j : B} (hj : j ∉ A) : (flS A c w j).im = (w j).im + ∑ k ∈ A, c j k * (w k).im := by
  simp [flS, hj]

theorem flS_re (A : Finset B) (c : B → B → ℝ) (w : B → ℂ) {j : B} (hj : j ∉ A) : (flS A c w j).re = (w j).re + ∑ k ∈ A, c j k * (w k).re := by
  simp [flS, hj]

theorem flS_up {σ : ℝ} {A : Finset B} {c : B → B → ℝ} {w : B → ℂ} (h : ip w ∈ KS σ A c) : flS A c w ∈ UP B σ := fun j => by
  by_cases hj : j ∈ A
  · have := h.1 j hj; simp only [flS, hj, ite_true, Complex.neg_im]; unfold ip at this; linarith
  · rw [flS_im A c w hj]; exact h.2 j hj

/-- the point `w` is flat for the continuation -/
theorem hat_fl (hQ : ActSys Fl roA Q) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : (B → ℂ) → X} (hf : ∀ w ∈ RP B, Fl f w) {w : B → ℂ} (hw : w ∈ UP B σ) : Fl (hat Q σ f) w := by
  refine hQ.move f w _ (hf _ fun j => ?_)
  rw [roA_q hσ]; have := hw j; simpa using this

/-- **HOMOGENEITY**: the continuation is the map itself where both are defined -/
theorem hat_eq (hQ : ActSys Fl roA Q) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {f : (B → ℂ) → X} (hf : ∀ w ∈ RP B, Fl f w) {w : B → ℂ} (h1 : w ∈ RP B) (h2 : w ∈ UP B σ) : hat Q σ f w = f w := by
  refine hQ.along fun s hs => hf _ fun j => ?_
  have h3 : (roA (-s) w j).re = Real.cos s * (w j).re + Real.sin s * (w j).im := by
    have : Complex.exp (((-s : ℝ) : ℂ) * Complex.I) = ⟨Real.cos s, -Real.sin s⟩ := by
      rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [Complex.cos_ofReal_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_neg]
    simp only [roA, Pi.smul_apply, smul_eq_mul, this, Complex.mul_re]; ring
  rw [h3]
  have hr := h1 j
  have hi := h2 j
  have hp := Real.pi_pos
  rcases hσ with rfl | rfl
  · rw [uIcc_of_le (by linarith)] at hs
    have hc : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])
    have hq := Real.sin_sq_add_cos_sq s
    have h4 := mul_nonneg hc hr.le
    have h5 := mul_nonneg hsn (by linarith : 0 ≤ (w j).im)
    by_contra hn
    have h6 : Real.cos s * (w j).re = 0 := by linarith
    have h7 : Real.sin s * (w j).im = 0 := by linarith
    have h8 : Real.cos s = 0 := (mul_eq_zero.1 h6).resolve_right hr.ne'
    have h9 : Real.sin s = 0 := (mul_eq_zero.1 h7).resolve_right (by linarith)
    rw [h8, h9] at hq; norm_num at hq
  · rw [uIcc_of_ge (by linarith)] at hs
    have hc : 0 ≤ Real.cos s := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsn : 0 ≤ -Real.sin s := by rw [← Real.sin_neg]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [hs.1])
    have hq := Real.sin_sq_add_cos_sq s
    have h4 := mul_nonneg hc hr.le
    have h5 := mul_nonneg hsn (by linarith : 0 ≤ -(w j).im)
    by_contra hn
    have h6 : Real.cos s * (w j).re = 0 := by nlinarith
    have h7 : Real.sin s * (w j).im = 0 := by nlinarith
    have h8 : Real.cos s = 0 := (mul_eq_zero.1 h6).resolve_right hr.ne'
    have h9 : Real.sin s = 0 := (mul_eq_zero.1 h7).resolve_right (by linarith)
    rw [h8, h9] at hq; norm_num at hq

/-- the fit is symmetric -/
theorem Fit.symm (hQ : ActSys Fl roA Q) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A : Finset B} {c : B → B → ℝ} {f f' : (B → ℂ) → X} (h : Fit Q σ A c f f') : Fit Q (-σ) A c f' f := by
  intro w' hw'
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hu := flS_up hw'.2
  have him : ∀ z : ℂ, (((σ : ℂ) * Complex.I) * z).im = σ * z.re := fun z => by simp
  have hre : ∀ z : ℂ, (((σ : ℂ) * Complex.I) * z).re = -(σ * z.im) := fun z => by simp
  have h1 := h ((σ * Complex.I) • flS A c w') ⟨fun j => by
      have := hu j; simp only [rp, Pi.smul_apply, smul_eq_mul, hre]; linarith, fun k hk => ?_, fun e he => ?_⟩
  · unfold hat at h1 ⊢
    rw [roA_q hσ, flS_smul, flS_flS, smul_smul] at h1
    have h2 : -((σ : ℂ) * Complex.I) * (σ * Complex.I) = 1 := by
      have : -((σ : ℂ) * Complex.I) * (σ * Complex.I) = -((σ * σ : ℝ) : ℂ) * (Complex.I * Complex.I) := by push_cast; ring
      rw [this, hs]; simp
    rw [h2, one_smul] at h1
    rw [roA_q hσ']
    have h3 : -(((-σ : ℝ) : ℂ) * Complex.I) = σ * Complex.I := by push_cast; ring
    rw [h3, h1, ← hQ.Cadd]
    have h4 : -σ * (Real.pi / 2) + σ * (Real.pi / 2) = 0 := by ring
    rw [h4, hQ.C0]
  · have := hw'.1 k
    simp only [ip, Pi.smul_apply, smul_eq_mul, him, flS, hk, ite_true, Complex.neg_re]
    have h5 : σ * (σ * -(w' k).re) = -((σ * σ) * (w' k).re) := by ring
    rw [h5, hs]; unfold rp at this; linarith
  · have h5 := hw'.1 e
    have h6 : ∀ z : B → ℂ, z e + ∑ k ∈ A, (c e k : ℂ) * z k = flS A c z e := fun z => by simp [flS, he]
    have h7 : (ip ((σ * Complex.I) • flS A c w') e + ∑ k ∈ A, c e k * ip ((σ * Complex.I) • flS A c w') k) = σ * (w' e).re := by
      have h8 := flS_im A c ((σ * Complex.I) • flS A c w') he
      rw [flS_smul, flS_flS] at h8
      simp only [ip]; rw [← h8, Pi.smul_apply, smul_eq_mul, him]
    rw [h7, ← mul_assoc, hs, one_mul]; exact h5

end Core

end ODDEND

end

section

namespace ODDEND

open Set Filter Topology RAY

section Core

variable {B : Type} [Fintype B] [DecidableEq B] {X : Type*} {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q C S : ℝ → X → X}

/-- near the ray of the label `k`, all other coordinates in the sector `|Im| < 2 Re` -/
def NA (k : B) (d : ℝ) : Set (B → ℂ) := {w | ‖w k - 1‖ < d ∧ ∀ j, j ≠ k → ‖w j‖ < d ∧ |(w j).im| < 2 * (w j).re}

/-- near the ray of the label `k`, all other coordinates in the sector `|Re| < 2 σ Im` -/
def NB (σ : ℝ) (k : B) (d : ℝ) : Set (B → ℂ) := {w | ‖w k - 1‖ < d ∧ ∀ j, j ≠ k → ‖w j‖ < d ∧ |(w j).re| < 2 * (σ * (w j).im)}

theorem box_conv {S : B → Set ℂ} (h : ∀ j, Convex ℝ (S j)) : Convex ℝ {w : B → ℂ | ∀ j, w j ∈ S j} := fun x hx y hy a b ha hb hab j => h j (hx j) (hy j) ha hb hab

theorem box_open {S : B → Set ℂ} (h : ∀ j, IsOpen (S j)) : IsOpen {w : B → ℂ | ∀ j, w j ∈ S j} := by
  rw [setOf_forall]; exact isOpen_iInter_of_finite fun j => (h j).preimage (continuous_apply j)

theorem sec_conv (f g : ℂ →ₗ[ℝ] ℝ) : Convex ℝ {z : ℂ | |f z| < g z} := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ => ?_
  simp only [mem_setOf_eq, map_add, map_smul, smul_eq_mul, abs_lt] at hx hy ⊢
  constructor <;> nlinarith [mul_pos ha (sub_pos.2 hx.1), mul_pos ha (sub_pos.2 hx.2), mul_pos hb (sub_pos.2 hy.1), mul_pos hb (sub_pos.2 hy.2)]

theorem NA_box (k : B) (d : ℝ) : NA k d = {w | ∀ j, w j ∈ (if j = k then Metric.ball 1 d else Metric.ball 0 d ∩ {z : ℂ | |z.im| < 2 * z.re})} := by
  ext w; constructor
  · intro h j; by_cases hj : j = k
    · subst hj; simpa [dist_eq_norm] using h.1
    · simpa [hj] using h.2 j hj
  · intro h; exact ⟨by simpa [dist_eq_norm] using h k, fun j hj => by simpa [hj] using h j⟩

theorem NB_box (σ : ℝ) (k : B) (d : ℝ) : NB σ k d = {w | ∀ j, w j ∈ (if j = k then Metric.ball 1 d else Metric.ball 0 d ∩ {z : ℂ | |z.re| < 2 * (σ * z.im)})} := by
  ext w; constructor
  · intro h j; by_cases hj : j = k
    · subst hj; simpa [dist_eq_norm] using h.1
    · simpa [hj] using h.2 j hj
  · intro h; exact ⟨by simpa [dist_eq_norm] using h k, fun j hj => by simpa [hj] using h j⟩

theorem NA_conv (k : B) (d : ℝ) : Convex ℝ (NA k d) := by
  rw [NA_box]; refine box_conv fun j => ?_
  split_ifs
  · exact convex_ball _ _
  · exact (convex_ball _ _).inter (sec_conv Complex.imLm ((2 : ℝ) • Complex.reLm))

theorem NB_conv (σ : ℝ) (k : B) (d : ℝ) : Convex ℝ (NB σ k d) := by
  rw [NB_box]; refine box_conv fun j => ?_
  split_ifs
  · exact convex_ball _ _
  · exact (convex_ball _ _).inter (sec_conv Complex.reLm ((2 : ℝ) • σ • Complex.imLm))

theorem NA_open (k : B) (d : ℝ) : IsOpen (NA k d) := by
  rw [NA_box]; refine box_open fun j => ?_
  split_ifs
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem NB_open (σ : ℝ) (k : B) (d : ℝ) : IsOpen (NB σ k d) := by
  rw [NB_box]; refine box_open fun j => ?_
  split_ifs
  · exact Metric.isOpen_ball
  · exact Metric.isOpen_ball.inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem RP_open : IsOpen (RP B) := box_open (S := fun _ => {z : ℂ | 0 < z.re}) fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem UP_open (σ : ℝ) : IsOpen (UP B σ) := box_open (S := fun _ => {z : ℂ | 0 < σ * z.im}) fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem UP_conv (σ : ℝ) : Convex ℝ (UP B σ) := box_conv (S := fun _ => {z : ℂ | 0 < σ * z.im}) fun _ => by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ => ?_
  simp only [mem_setOf_eq, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
  nlinarith [mul_pos ha hx, mul_pos hb hy]

theorem Tb_conv {P K : Set (B → ℝ)} (hP : Convex ℝ P) (hK : Convex ℝ K) : Convex ℝ (Tb P K) := by
  intro x hx y hy a b ha hb hab
  have h1 : rp (a • x + b • y) = a • rp x + b • rp y := by funext j; simp [rp]
  have h2 : ip (a • x + b • y) = a • ip x + b • ip y := by funext j; simp [ip]
  exact ⟨by rw [h1]; exact hP hx.1 hy.1 ha hb hab, by rw [h2]; exact hK hx.2 hy.2 ha hb hab⟩

theorem Pos_conv : Convex ℝ (Pos B) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ j => ?_
  have h1 := mul_pos ha (hx j); have h2 := mul_pos hb (hy j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

theorem NA_rp {k : B} {d : ℝ} (hd : d ≤ 1) {w : B → ℂ} (h : w ∈ NA k d) : w ∈ RP B := fun j => by
  by_cases hj : j = k
  · subst hj
    have h1 := (Complex.abs_re_le_norm (w j - 1)).trans_lt h.1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h1; linarith [h1.1]
  · have := (h.2 j hj).2; have h1 := abs_nonneg (w j).im; linarith

/-- two flat maps on a convex set that agree on an open set that meets it agree on it -/
theorem ident (hF : FlatSys Fl) {f g : (B → ℂ) → X} {U V : Set (B → ℂ)} (hU : Convex ℝ U) (hf : ∀ w ∈ U, Fl f w) (hg : ∀ w ∈ U, Fl g w) (hV : IsOpen V) {w₀ : B → ℂ} (h0 : w₀ ∈ U) (h1 : w₀ ∈ V) (h : ∀ w ∈ V, f w = g w) : ∀ w ∈ U, f w = g w :=
  fun w hw => (hF.eqOn hU.isPreconnected hf hg h0 (by filter_upwards [hV.mem_nhds h1] with v hv using h v hv) w hw).self_of_nhds

/-- a point of both sectors -/
theorem pt_ab {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : B) {d : ℝ} (hd : 0 < d) : ∃ u : B → ℂ, u ∈ NA k d ∧ u ∈ NB σ k d ∧ u ∈ UP B σ ∧ u ∈ RP B := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hs0 : 0 < d / 4 := by linarith
  let u : B → ℂ := fun j => if j = k then ⟨1, d / 4 * σ⟩ else ⟨d / 4, d / 4 * σ⟩
  have hk : ‖u k - 1‖ < d := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [u, ite_true, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_self, abs_zero, sub_zero, abs_mul, ha, abs_of_pos hs0]; linarith
  have hj : ∀ j, j ≠ k → ‖u j‖ < d := fun j hj => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [u, hj, ite_false, abs_mul, ha, abs_of_pos hs0]; linarith
  have h4 : σ * (d / 4 * σ) = d / 4 := by rw [mul_comm, mul_assoc, hs, mul_one]
  refine ⟨u, ⟨hk, fun j h => ⟨hj j h, ?_⟩⟩, ⟨hk, fun j h => ⟨hj j h, ?_⟩⟩, fun j => ?_, fun j => ?_⟩
  · simp only [u, h, ite_false, abs_mul, ha, abs_of_pos hs0]; linarith
  · simp only [u, h, ite_false, h4, abs_of_pos hs0]; linarith
  · by_cases h : j = k <;> simp only [u, h, ite_true, ite_false, h4] <;> exact hs0
  · by_cases h : j = k <;> simp only [u, h, ite_true, ite_false] <;> linarith

/-- a point near the ray of `k` just before a wall -/
theorem pt_wall {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {k : B} {A : Finset B} (hik : k ∉ A) (c : B → B → ℝ) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ w : B → ℂ, w ∈ NA k d ∧ flS A c w ∈ NB σ k d ∧ w ∈ Tb (Pos B) (KS σ A c) := by
  have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let e : B → ℝ := fun j => ∑ l ∈ A, c j l
  have hM : ∀ j, |e j| ≤ ∑ l, |e l| := fun j => Finset.single_le_sum (f := fun l => |e l|) (fun l _ => abs_nonneg _) (Finset.mem_univ j)
  set M : ℝ := 1 + ∑ l, |e l| with hMd
  have hM1 : 1 ≤ M := by have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => abs_nonneg (e l); linarith
  set s : ℝ := d / 4 with hsd
  have hs0 : 0 < s := by positivity
  set t : ℝ := s / (4 * M) with htd
  have ht0 : 0 < t := by positivity
  have ht4 : t * M = s / 4 := by rw [htd]; field_simp
  have hts : t ≤ s / 4 := by nlinarith
  have hct : ∀ j, |e j * t| ≤ s / 4 := fun j => by
    rw [abs_mul, abs_of_pos ht0]; have := hM j; nlinarith
  let w : B → ℂ := fun j => if j ∈ A then ⟨t, -(t * σ)⟩ else if j = k then ⟨1, s * σ⟩ else ⟨s, s * σ⟩
  have hwi : ∀ i ∈ A, w i = ⟨t, -(t * σ)⟩ := fun i hi => by simp [w, hi]
  have hwk : w k = ⟨1, s * σ⟩ := by simp [w, hik]
  have hwj : ∀ j, j ∉ A → j ≠ k → w j = ⟨s, s * σ⟩ := fun j h1 h2 => by simp [w, h1, h2]
  have hss : ∀ r : ℝ, σ * (r * σ) = r := fun r => by rw [mul_comm, mul_assoc, hs, mul_one]
  have hsr : ∀ r : ℝ, |r * σ| = |r| := fun r => by rw [abs_mul, ha, mul_one]
  have hsum : ∀ j, ∑ l ∈ A, (c j l : ℂ) * w l = (⟨e j * t, -(e j * t * σ)⟩ : ℂ) := fun j => by
    rw [Finset.sum_congr rfl fun l hl => by rw [hwi l hl], ← Finset.sum_mul]
    apply Complex.ext <;> simp [e, ← Complex.ofReal_sum] <;> ring
  have hfi : ∀ i ∈ A, flS A c w i = ⟨-t, t * σ⟩ := fun i hi => by simp only [flS, hi, ite_true, hwi i hi]; apply Complex.ext <;> simp
  have hfk : flS A c w k = ⟨1 + e k * t, (s - e k * t) * σ⟩ := by
    simp only [flS, hik, ite_false, hsum, hwk]; apply Complex.ext <;> simp; ring
  have hfj : ∀ j, j ∉ A → j ≠ k → flS A c w j = ⟨s + e j * t, (s - e j * t) * σ⟩ := fun j h1 h2 => by
    simp only [flS, h1, ite_false, hsum, hwj j h1 h2]; apply Complex.ext <;> simp; ring
  have hN : ∀ x y e : ℝ, |x| + |y| < e → ‖(⟨x, y⟩ : ℂ)‖ < e := fun x y e h => (Complex.norm_le_abs_re_add_abs_im _).trans_lt h
  have hN1 : ∀ x y e : ℝ, |x| + |y| < e → ‖(⟨1 + x, y⟩ : ℂ) - 1‖ < e := fun x y e h => by
    have : (⟨1 + x, y⟩ : ℂ) - 1 = ⟨x, y⟩ := by apply Complex.ext <;> simp
    rw [this]; exact hN _ _ _ h
  have h4s : 4 * s = d := by rw [hsd]; ring
  refine ⟨w, ⟨?_, fun j hj => ?_⟩, ⟨?_, fun j hj => ?_⟩, fun j => ?_, fun i hi => ?_, fun l he => ?_⟩
  · have := hN1 0 (s * σ) d (by rw [abs_zero, hsr, abs_of_pos hs0]; linarith)
    rwa [add_zero, ← hwk] at this
  · by_cases h : j ∈ A
    · rw [hwi j h]
      exact ⟨hN _ _ _ (by rw [abs_neg, hsr, abs_of_pos ht0]; linarith), by simp only [abs_neg, hsr, abs_of_pos ht0]; linarith⟩
    · rw [hwj j h hj]
      exact ⟨hN _ _ _ (by rw [hsr, abs_of_pos hs0]; linarith), by simp only [hsr, abs_of_pos hs0]; linarith⟩
  · rw [hfk]; have h1 := abs_le.1 (hct k)
    exact hN1 _ _ _ (by rw [hsr, abs_of_pos (by linarith : 0 < s - e k * t)]; have := hct k; linarith)
  · by_cases h : j ∈ A
    · rw [hfi j h]
      exact ⟨hN _ _ _ (by rw [abs_neg, hsr, abs_of_pos ht0]; linarith), by simp only [abs_neg, hss, abs_of_pos ht0]; linarith⟩
    · rw [hfj j h hj]; have h1 := abs_le.1 (hct j)
      exact ⟨hN _ _ _ (by rw [hsr, abs_of_pos (by linarith : 0 < s - e j * t), abs_of_pos (by linarith : 0 < s + e j * t)]; linarith),
        by simp only [hss, abs_of_pos (by linarith : 0 < s + e j * t)]; linarith⟩
  · show 0 < (w j).re
    by_cases h : j ∈ A
    · rw [hwi j h]; exact ht0
    by_cases h2 : j = k
    · subst h2; rw [hwk]; exact one_pos
    · rw [hwj j h h2]; exact hs0
  · show σ * (w i).im < 0
    rw [hwi i hi]; simp only [mul_neg, hss]; linarith
  · show 0 < σ * ((w l).im + ∑ k ∈ A, c l k * (w k).im)
    have h1 := abs_le.1 (hct l)
    have h2 : (w l).im = s * σ := by
      by_cases h : l = k
      · rw [h, hwk]
      · rw [hwj l he h]
    have h3 : ∑ k ∈ A, c l k * (w k).im = -(e l * t * σ) := by
      have := congrArg Complex.im (hsum l)
      simpa using this
    rw [h3, h2]
    have : σ * (s * σ + -(e l * t * σ)) = (σ * σ) * (s - e l * t) := by ring
    rw [this, hs]; linarith

/-- **THE FIT OF TWO LOCAL MAPS** near the ray of `k` at a wall -/
def SFit (σ : ℝ) (k : B) (d : ℝ) (A : Finset B) (c : B → B → ℝ) (g g' : (B → ℂ) → X) : Prop := ∀ w ∈ NA k d, flS A c w ∈ NB σ k d → g w = g' (flS A c w)

variable {σ : ℝ} {k : B} {A : Finset B} {c : B → B → ℝ} {d : ℝ} {f f' g g' : (B → ℂ) → X}

/-- agreement in the first sector gives agreement of the continuation in the other sector -/
theorem hat_ag (hF : FlatSys Fl) (hQ : ActSys Fl roA Q) (hσ : σ = 1 ∨ σ = -1) (hd : 0 < d) (hf : ∀ w ∈ RP B, Fl f w) (hg : ∀ w ∈ NB σ k d, Fl g w) (h : ∀ w ∈ NA k d, f w = g w) :
    ∀ w ∈ NB σ k d ∩ UP B σ, hat Q σ f w = g w := by
  obtain ⟨u, h1, h2, h3, h4⟩ := pt_ab hσ k hd
  exact ident hF ((NB_conv σ k d).inter (UP_conv σ)) (fun w hw => hat_fl hQ hσ hf hw.2) (fun w hw => hg w hw.1) (((NA_open k d).inter (UP_open σ)).inter RP_open) ⟨h2, h3⟩ ⟨⟨h1, h3⟩, h4⟩
    fun w hw => (hat_eq hQ hσ hf hw.2 hw.1.2).trans (h w hw.1.1)

/-- **TRANSPORT.** Two tubes fit at a wall, two local maps fit at the same wall, and the first tube is the first local map. Then the second tube is the second local map. -/
theorem transport (hF : FlatSys Fl) (hQ : ActSys Fl roA Q) (hσ : σ = 1 ∨ σ = -1) (hik : k ∉ A) (hd : 0 < d) (hd1 : d ≤ 1) (hf' : ∀ w ∈ RP B, Fl f' w) (hga : ∀ w ∈ NA k d, Fl g' w) (hgb : ∀ w ∈ NB σ k d, Fl g' w)
    (hfit : Fit Q σ A c f f') (hs : SFit σ k d A c g g') (h : ∀ w ∈ NA k d, f w = g w) : ∀ w ∈ NA k d, f' w = g' w := by
  obtain ⟨w₀, h1, h2, h3⟩ := pt_wall hσ hik c hd hd1
  have hb : ∀ w ∈ NB σ k d ∩ UP B σ, hat Q σ f' w = g' w := by
    refine ident hF ((NB_conv σ k d).inter (UP_conv σ)) (fun w hw => hat_fl hQ hσ hf' hw.2) (fun w hw => hgb w hw.1)
      (V := (NB σ k d ∩ flS A c ⁻¹' NA k d) ∩ flS A c ⁻¹' Tb (Pos B) (KS σ A c)) (((NB_open σ k d).inter ((NA_open k d).preimage (flS_cont A c))).inter ((tb_open pos_open (KS_open σ A c)).preimage (flS_cont A c))) ⟨h2, flS_up h3.2⟩ ⟨⟨h2, mem_preimage.2 (by rw [flS_flS]; exact h1)⟩, mem_preimage.2 (by rw [flS_flS]; exact h3)⟩ fun w hw => ?_
    · have h4 := hs _ hw.1.2 (by rw [flS_flS]; exact hw.1.1)
      have h5 := hfit _ hw.2
      rw [flS_flS] at h4 h5
      rw [← h5, ← h4]; exact h _ hw.1.2
  obtain ⟨u, u1, u2, u3, u4⟩ := pt_ab hσ k hd
  exact ident hF (NA_conv k d) (fun w hw => hf' w (NA_rp hd1 hw)) hga (((NB_open σ k d).inter (UP_open σ)).inter RP_open) u1 ⟨⟨u2, u3⟩, u4⟩
    fun w hw => (hat_eq hQ hσ hf' hw.2 hw.1.2).symm.trans (hb w hw.1)

/-- **THE WALL LEMMA.** Two tubes that are the local maps of one family near one ray fit at their wall. -/
theorem wall_fit (hF : FlatSys Fl) (hL : LinSys Fl) (hQ : ActSys Fl roA Q) (hσ : σ = 1 ∨ σ = -1) (hik : k ∉ A) (hd : 0 < d) (hd1 : d ≤ 1) (hf : ∀ w ∈ RP B, Fl f w) (hf' : ∀ w ∈ RP B, Fl f' w) (hgb : ∀ w ∈ NB σ k d, Fl g' w)
    (hs : SFit σ k d A c g g') (h : ∀ w ∈ NA k d, f w = g w) (h' : ∀ w ∈ NA k d, f' w = g' w) : Fit Q σ A c f f' := by
  obtain ⟨w₀, h1, h2, h3⟩ := pt_wall hσ hik c hd hd1
  have hb := hat_ag hF hQ hσ hd hf' hgb h'
  exact ident hF (f := f) (g := fun w => hat Q σ f' (flS A c w)) (Tb_conv Pos_conv (KS_convex σ A c)) (fun w hw => hf w hw.1) (fun w hw => hL.flip (hat_fl hQ hσ hf' (flS_up hw.2)))
    (((NA_open k d).inter ((NB_open σ k d).preimage (flS_cont A c))).inter (tb_open pos_open (KS_open σ A c))) h3 ⟨⟨h1, h2⟩, h3⟩
    fun w hw => (h w hw.1.1).trans ((hs w hw.1.1 hw.1.2).trans (hb _ ⟨hw.1.2, flS_up hw.2.2⟩).symm)

/-- **THE STEP (from Lemma H).** `f₁`, `f₂` are the full tubes of the flips of a cluster at two disjoint sets of labels `A₁`, `A₂`; `g`, `g₁`, `g₂` are the local maps of one family near the ray of another label `k`; `f₁ = g₁`, `f₂ = g₂` there. Then the cluster has a full tube `f`; it fits with `f₁` and `f₂`, and `f = g` near the ray. -/
theorem step_tube (hF : FlatSys Fl) (hL : LinSys Fl) (hC : ActSys Fl flA C) (hS : ActSys Fl scA S) (hQ : ActSys Fl roA Q) {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) {A₁ A₂ : Finset B} {k : B} (hij : Disjoint A₁ A₂) (hik : k ∉ A₁) (hjk : k ∉ A₂)
    {c₁ c₂ : B → B → ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {f₁ f₂ g g₁ g₂ : (B → ℂ) → X} (hf₁ : ∀ w ∈ RP B, Fl f₁ w) (hf₂ : ∀ w ∈ RP B, Fl f₂ w) (hg : ∀ w ∈ NA k d, Fl g w) (hg₁ : ∀ w ∈ NB σ₁ k d, Fl g₁ w) (hg₂ : ∀ w ∈ NB σ₂ k d, Fl g₂ w)
    (hs₁ : SFit σ₁ k d A₁ c₁ g g₁) (hs₂ : SFit σ₂ k d A₂ c₂ g g₂) (h₁ : ∀ w ∈ NA k d, f₁ w = g₁ w) (h₂ : ∀ w ∈ NA k d, f₂ w = g₂ w) :
    ∃ f, (∀ w ∈ RP B, Fl f w) ∧ Fit Q σ₁ A₁ c₁ f f₁ ∧ Fit Q σ₂ A₂ c₂ f f₂ ∧ ∀ w ∈ NA k d, f w = g w := by
  have key : ∀ {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A : Finset B} (hik : k ∉ A) {c : B → B → ℝ} {f₁ g₁ : (B → ℂ) → X} (hf₁ : ∀ w ∈ RP B, Fl f₁ w) (hg₁ : ∀ w ∈ NB σ k d, Fl g₁ w) (hs₁ : SFit σ k d A c g g₁) (h₁ : ∀ w ∈ NA k d, f₁ w = g₁ w),
      ∀ w ∈ NA k d ∩ Tb (Pos B) (KS σ A c), g w = hat Q σ f₁ (flS A c w) := by
    intro σ hσ A hik c f₁ g₁ hf₁ hg₁ hs₁ h₁
    obtain ⟨w₀, h1, h2, h3⟩ := pt_wall hσ hik c hd hd1
    have hb := hat_ag hF hQ hσ hd hf₁ hg₁ h₁
    exact ident hF (f := g) (g := fun w => hat Q σ f₁ (flS A c w)) ((NA_conv k d).inter (Tb_conv Pos_conv (KS_convex σ A c))) (fun w hw => hg w hw.1) (fun w hw => hL.flip (hat_fl hQ hσ hf₁ (flS_up hw.2.2)))
      (((NA_open k d).inter ((NB_open σ k d).preimage (flS_cont A c))).inter (tb_open pos_open (KS_open σ A c))) ⟨h1, h3⟩ ⟨⟨h1, h2⟩, h3⟩
      fun w hw => (hs₁ w hw.1.1 hw.1.2).trans (hb _ ⟨hw.1.2, flS_up hw.2.2⟩).symm
  have k1 := key hσ₁ hik hf₁ hg₁ hs₁ h₁
  have k2 := key hσ₂ hjk hf₂ hg₂ hs₂ h₂
  let Φ : Bool → (B → ℂ) → X := fun b => cond b (fun w => hat Q σ₁ f₁ (flS A₁ c₁ w)) (fun w => hat Q σ₂ f₂ (flS A₂ c₂ w))
  let K : Bool → Set (B → ℝ) := fun b => cond b (KS σ₁ A₁ c₁) (KS σ₂ A₂ c₂)
  have hI : Input Fl Φ (Pos B) K := by
    refine ⟨pos_open, fun r hr s hs j => mul_pos hs (hr j), ?_, ?_, ?_, ?_, ?_⟩ <;> rintro (_ | _)
    · exact KS_open _ _ _
    · exact KS_open _ _ _
    · exact KS_cone _ _ _
    · exact KS_cone _ _ _
    · exact KS_ne hσ₂ _ _
    · exact KS_ne hσ₁ _ _
    · exact (KS_convex _ _ _).isPreconnected
    · exact (KS_convex _ _ _).isPreconnected
    · exact fun w hw => hL.flip (hat_fl hQ hσ₂ hf₂ (flS_up hw.2))
    · exact fun w hw => hL.flip (hat_fl hQ hσ₁ hf₁ (flS_up hw.2))
  let q : B → ℝ := fun l => if l ∈ A₁ ∨ l ∈ A₂ then 0 else if l = k then 1 else d / 2
  have hq : ∀ᶠ x in 𝓝 q, x ∈ Pos B → Known Fl Φ (Pos B) K x := by
    have hx : ∀ᶠ x in 𝓝 q, ∀ l, |x l - q l| < d / 2 := eventually_all.2 fun l => by
      have h1 : Tendsto (fun x : B → ℝ => |x l - q l|) (𝓝 q) (𝓝 |q l - q l|) := (by fun_prop : Continuous fun x : B → ℝ => |x l - q l|).tendsto q
      rw [sub_self, abs_zero] at h1; exact h1.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hx] with x hx hxP
    have hxN : pt x 0 ∈ NA k d := by
      have e : ∀ l, pt x 0 l = (x l : ℂ) := fun l => by simp [pt]
      refine ⟨?_, fun l hl => ?_⟩
      · have h1 := hx k
        have h2 : q k = 1 := by simp [q, hik, hjk]
        rw [h2] at h1
        rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
      · have h1 := hx l
        have h2 : 0 ≤ q l ∧ q l ≤ d / 2 := by
          simp only [q, hl, ite_false]; split_ifs <;> constructor <;> linarith
        have h3 := hxP l
        rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h3, Complex.ofReal_im, Complex.ofReal_re, abs_zero]
        exact ⟨by linarith [(abs_lt.1 h1).2, h2.2], by linarith⟩
    refine ⟨g, hg _ hxN, ?_⟩
    rintro (_ | _)
    · filter_upwards [(NA_open k d).mem_nhds hxN] with w hw hwT using k2 w ⟨hw, hwT⟩
    · filter_upwards [(NA_open k d).mem_nhds hxN] with w hw hwT using k1 w ⟨hw, hwT⟩
  have hk := all_known hF hC hS hI true false (J₁ := {l | l ∉ A₁}) (J₂ := {l | l ∉ A₂}) (by
      ext l; simp only [mem_union, mem_setOf_eq, mem_univ, iff_true]
      by_cases h : l ∈ A₁
      · exact Or.inr (Finset.disjoint_left.1 hij h)
      · exact Or.inl h) hσ₁ hσ₂ (fun l hl => KS_single hσ₁ A₁ c₁ hl) (fun l hl => KS_single hσ₂ A₂ c₂ hl) (q := q)
    (fun l hl => by
      have h1 : ¬ (l ∈ A₁ ∨ l ∈ A₂) := fun h => h.elim hl.1 hl.2
      show 0 < q l
      simp only [q, h1, ite_false]; split_ifs <;> linarith)
    (fun l hl => by
      have h1 : l ∈ A₁ ∨ l ∈ A₂ := by
        by_contra h; push Not at h
        exact hl ⟨h.1, h.2⟩
      simp only [q, h1, ite_true]) hq
  obtain ⟨Ψ, h1, h2⟩ := full_tube hF hC hI hk
  refine ⟨Ψ, h1, fun w hw => h2 true w hw, fun w hw => h2 false w hw, ?_⟩
  obtain ⟨w₀, p1, p2, p3⟩ := pt_wall hσ₁ hik c₁ hd hd1
  exact ident hF (NA_conv k d) (fun w hw => h1 w (NA_rp hd1 hw)) hg ((NA_open k d).inter (tb_open pos_open (KS_open σ₁ A₁ c₁))) p1 ⟨p1, p3⟩ fun w hw => (h2 true w hw.2).trans (k1 w hw).symm

end Core

end ODDEND

end

section

namespace ODDEND

open Set Filter Topology RAY

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}

/-- **A KNOWN CLUSTER**: `F` is a flat map on the full tube of `C`, and near the ray of each label `v` of `C` it is the map of the star at `v` -/
def Good (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Fl : ((B → ℂ) → X) → (B → ℂ) → Prop) (d : ℤ × B → ℝ) (Γ : ℤ × B → Set (ℤ × B) → (ℤ × B → ℂ) → X) (C : Set (ℤ × B)) (F : (ℤ × B → ℂ) → X) : Prop :=
  (∀ x : B → ℤ × B, Enu χ st m C x → ∃ Φ : (B → ℂ) → X, (∀ w ∈ RP B, Fl Φ w) ∧ ∀ p, Lab χ st m C p → (∀ a ∈ C, 0 < (p a).re) → F p = Φ fun i => p (x i)) ∧
  ∀ v ∈ C, ∀ p, Lab χ st m C p → NrA χ st m v (d v) C p → F p = Γ v C p

end Defs

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D D' : Set (ℤ × B)} {b b' v : ℤ × B} {x : B → ℤ × B} {c : ℤ × B → ℝ} {i k : B}

/-- the coordinate vector on the lifts with the values `w` in the list `x` -/
noncomputable def ex (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x : B → ℤ × B) (w : B → ℂ) : ℤ × B → ℂ := fun a => if h : ∃ i, SL χ st m (x i) a then w h.choose else 0

theorem ex_at (hx : Enu χ st m C x) (w : B → ℂ) {a : ℤ × B} (ha : a ∈ C) {i : B} (hi : SL χ st m (x i) a) : ex χ st m x w a = w i := by
  have h : ∃ i, SL χ st m (x i) a := ⟨i, hi⟩
  have h1 : h.choose = i := (hx.2 a ha).unique h.choose_spec hi
  simp only [ex, h, dite_true]; rw [h1]

include hM hst in
theorem sl_rfl (a : ℤ × B) : SL χ st m a a := ⟨0, (sh_zero' χ a).symm⟩

include hM hst in
theorem ex_x (hx : Enu χ st m C x) (w : B → ℂ) : (fun i => ex χ st m x w (x i)) = w := funext fun i => ex_at χ hx w (hx.1 i) (sl_rfl hM χ hst _)

include hM hst in
theorem ex_lab (hC : IsPC χ st m C) (hx : Enu χ st m C x) (w : B → ℂ) : Lab χ st m C (ex χ st m x w) := fun a ha => by
  obtain ⟨i, hi, -⟩ := hx.2 a ha
  rw [ex_at χ hx w ha hi, ex_at χ hx w (hC.sh a ha 1) (SL_trans hM χ hst hi ⟨1, rfl⟩)]

include hM hst in
theorem p_at (hC : IsPC χ st m C) (hx : Enu χ st m C x) {p : ℤ × B → ℂ} (hp : Lab χ st m C p) {a : ℤ × B} (h : SL χ st m (x i) a) : p a = p (x i) := lab_SL hM χ hst hC hp (hx.1 i) h

include hM hst in
theorem nrA_iff (hC : IsPC χ st m C) (hx : Enu χ st m C x) (hv : v ∈ C) (hk : SL χ st m (x k) v) {p : ℤ × B → ℂ} (hp : Lab χ st m C p) {d : ℝ} : NrA χ st m v d C p ↔ (fun i => p (x i)) ∈ NA k d := by
  have h0 := p_at hM χ hst hC hx hp hk
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by show ‖p (x k) - 1‖ < d; rw [← h0]; exact h1, fun j hj => h2 _ (hx.1 j) fun h => hj ?_⟩
    exact (hx.2 v hv).unique (SL_symm hM χ hst h) hk
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h0]; exact h1, fun e he hne => ?_⟩
    obtain ⟨j, hj, -⟩ := hx.2 e he
    rw [p_at hM χ hst hC hx hp hj]
    exact h2 j fun h => hne (SL_trans hM χ hst (SL_symm hM χ hst hk) (h ▸ hj))

include hM hst in
theorem nrB_iff (hC : IsPC χ st m C) (hx : Enu χ st m C x) (hv : v ∈ C) (hk : SL χ st m (x k) v) {p : ℤ × B → ℂ} (hp : Lab χ st m C p) {d σ : ℝ} : NrB χ st m σ v d C p ↔ (fun i => p (x i)) ∈ NB σ k d := by
  have h0 := p_at hM χ hst hC hx hp hk
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by show ‖p (x k) - 1‖ < d; rw [← h0]; exact h1, fun j hj => h2 _ (hx.1 j) fun h => hj ?_⟩
    exact (hx.2 v hv).unique (SL_symm hM χ hst h) hk
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h0]; exact h1, fun e he hne => ?_⟩
    obtain ⟨j, hj, -⟩ := hx.2 e he
    rw [p_at hM χ hst hC hx hp hj]
    exact h2 j fun h => hne (SL_trans hM χ hst (SL_symm hM χ hst hk) (h ▸ hj))

include hM hst in
/-- another lift of one label in the list -/
theorem enu_lift (hx : Enu χ st m C x) {a : ℤ × B} (ha : a ∈ C) (h : SL χ st m (x i) a) : Enu χ st m C (Function.update x i a) := by
  have h1 : ∀ j e, SL χ st m (Function.update x i a j) e ↔ SL χ st m (x j) e := fun j e => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact ⟨fun h2 => SL_trans hM χ hst h h2, fun h2 => SL_trans hM χ hst (SL_symm hM χ hst h) h2⟩
    · rw [Function.update_of_ne hj]
  refine ⟨fun j => ?_, fun e he => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact ha
    · rw [Function.update_of_ne hj]; exact hx.1 j
  · simp only [h1]; exact hx.2 e he

include hM hm hst in
/-- the list after a flip -/
theorem enu_flip (h : WallC χ st m D D' b b' c) (hx : Enu χ st m D x) (hi : x i = b) : Enu χ st m D' (Function.update x i b') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h
  have hrem : ∀ j, j ≠ i → x j ∈ Rem χ st m D b := fun j hj => ⟨hx.1 j, fun h6 => hj ((hx.2 _ (hx.1 j)).unique (sl_rfl hM χ hst _) (hi ▸ h6))⟩
  refine ⟨fun j => ?_, fun e he => ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact h2
    · rw [Function.update_of_ne hj]; have := hrem j hj; rw [← h3] at this; exact this.1
  · by_cases hb : SL χ st m b' e
    · refine ⟨i, by simpa using hb, fun j hj => ?_⟩
      by_contra hne
      simp only [Function.update_of_ne hne] at hj
      have h6 := hrem j hne; rw [← h3] at h6
      exact h6.2 (SL_trans hM χ hst hb (SL_symm hM χ hst hj))
    · have h6 : e ∈ Rem χ st m D b := by rw [← h3]; exact ⟨he, hb⟩
      obtain ⟨j, hj, hj'⟩ := hx.2 e h6.1
      have hji : j ≠ i := fun h7 => h6.2 (by rw [← hi, ← h7]; exact hj)
      refine ⟨j, by simpa [Function.update_of_ne hji] using hj, fun l hl => ?_⟩
      by_cases hli : l = i
      · subst hli; simp only [Function.update_self] at hl; exact absurd hl hb
      · simp only [Function.update_of_ne hli] at hl; exact hj' l hl

include hM hm hst in
/-- the rule of a wall is the flip of one label in the list -/
theorem flp_iff (h : WallC χ st m D D' b b' c) (hx : Enu χ st m D x) (hi : x i = b) {p p' : ℤ × B → ℂ} (hp : Lab χ st m D p) (hp' : Lab χ st m D' p') :
    (p' b' = -p b ∧ ∀ e ∈ Rem χ st m D b, p' e = p e + c e * p b) ↔ (fun j => p' (Function.update x i b' j)) = flS {i} (fun j _ => c (x j)) fun j => p (x j) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h
  have hrem : ∀ j, j ≠ i → x j ∈ Rem χ st m D b := fun j hj => ⟨hx.1 j, fun h6 => hj ((hx.2 _ (hx.1 j)).unique (sl_rfl hM χ hst _) (hi ▸ h6))⟩
  constructor
  · rintro ⟨r1, r2⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp [flS, r1, hi]
    · simp only [Function.update_of_ne hj, flS, Finset.mem_singleton, hj, ite_false, Finset.sum_singleton, hi]; exact r2 _ (hrem j hj)
  · intro r
    constructor
    · have := congrFun r i; simpa [flS, hi] using this
    · intro e he
      obtain ⟨j, hj, hj'⟩ := hx.2 e he.1
      have hji : j ≠ i := fun h7 => he.2 (by rw [← hi, ← h7]; exact hj)
      have he' : e ∈ D' := by have := he; rw [← h3] at this; exact this.1
      have hc : c e = c (x j) := lab_SL hM χ hst (rem_pc hM χ hst h.clu.1 b) h.sh (hrem j hji) hj
      have hxj' : x j ∈ D' := by have := hrem j hji; rw [← h3] at this; exact this.1
      have h7 := congrFun r j
      simp only [Function.update_of_ne hji, flS, Finset.mem_singleton, hji, ite_false, Finset.sum_singleton, hi] at h7
      rw [lab_SL hM χ hst h1.1 hp' hxj' hj, lab_SL hM χ hst h.clu.1 hp (hx.1 j) hj, hc, h7]

variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Γ : Set (ℤ × B) → (ℤ × B → ℂ) → X} {d : ℝ}

/-- `G` is the map of the star at `v` for the cluster `D`, in the list `x` -/
def Rep (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Fl : ((B → ℂ) → X) → (B → ℂ) → Prop) (v : ℤ × B) (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → X) (D : Set (ℤ × B)) (x : B → ℤ × B) (G : (B → ℂ) → X) : Prop :=
  ∀ p, Lab χ st m D p → (NrA χ st m v d D p ∨ NrB χ st m 1 v d D p ∨ NrB χ st m (-1) v d D p) → Fl G (fun i => p (x i)) ∧ Γ D p = G fun i => p (x i)

include hM hst in
theorem Rep.fa {G : (B → ℂ) → X} (h : Rep χ st m Fl v d Γ D x G) (hD : IsPC χ st m D) (hx : Enu χ st m D x) (hv : v ∈ D) (hk : SL χ st m (x k) v) : ∀ w ∈ NA k d, Fl G w := fun w hw => by
  have h1 := h _ (ex_lab hM χ hst hD hx w) (Or.inl ((nrA_iff hM χ hst hD hx hv hk (ex_lab hM χ hst hD hx w)).2 (by rw [ex_x hM χ hst hx]; exact hw)))
  rw [ex_x hM χ hst hx] at h1; exact h1.1

include hM hst in
theorem Rep.fb {G : (B → ℂ) → X} (h : Rep χ st m Fl v d Γ D x G) (hD : IsPC χ st m D) (hx : Enu χ st m D x) (hv : v ∈ D) (hk : SL χ st m (x k) v) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∀ w ∈ NB σ k d, Fl G w := fun w hw => by
  have h0 := (nrB_iff hM χ hst hD hx hv hk (ex_lab hM χ hst hD hx w)).2 (by rw [ex_x hM χ hst hx]; exact hw)
  have h1 := h _ (ex_lab hM χ hst hD hx w) (Or.inr (by rcases hσ with rfl | rfl; exacts [Or.inl h0, Or.inr h0]))
  rw [ex_x hM χ hst hx] at h1; exact h1.1

/-- **A WALL FOR THE MAPS `g` OF A STAR** at `v`, in the lists `x`, `x'` of the labels: the labels in `A` are flipped -/
def Rule (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : ℤ × B) (d : ℝ) (Γ : Set (ℤ × B) → (ℤ × B → ℂ) → X) (D D' : Set (ℤ × B)) (x x' : B → ℤ × B) (A : Finset B) (c : B → B → ℝ) : Prop :=
  ∀ p p', Lab χ st m D p → Lab χ st m D' p' → (fun i => p' (x' i)) = flS A c (fun i => p (x i)) →
    (NrA χ st m v d D p → NrB χ st m 1 v d D' p' → Γ D p = Γ D' p') ∧ (NrB χ st m (-1) v d D p → NrA χ st m v d D' p' → Γ D p = Γ D' p')

include hM hm hst in
theorem Star.rule (hS : Star χ st m Fl v d Γ) (h : WallC χ st m D D' b b' c) (hv : v ∈ D) (hv' : v ∈ D') (hx : Enu χ st m D x) (hi : x i = b) : Rule χ st m v d Γ D D' x (Function.update x i b') {i} fun j _ => c (x j) := by
  intro p p' hp hp' he
  obtain ⟨h1, h2⟩ := (flp_iff hM χ hm hst h hx hi hp hp').2 he
  exact ⟨hS.next D D' b b' c h hv hv' p p' hp hp' h1 h2, hS.prev D D' b b' c h hv hv' p p' hp hp' h1 h2⟩

include hM hm hst in
/-- the maps of a star fit at a wall, in coordinates, in both directions -/
theorem Rule.sfit {x' : B → ℤ × B} {A : Finset B} {c : B → B → ℝ} (h : Rule χ st m v d Γ D D' x x' A c) (hD : IsPC χ st m D) (hD' : IsPC χ st m D') (hv : v ∈ D) (hv' : v ∈ D') (hx : Enu χ st m D x) (hx' : Enu χ st m D' x')
    (hk : SL χ st m (x k) v) (hk' : SL χ st m (x' k) v) {G G' : (B → ℂ) → X} (hG : Rep χ st m Fl v d Γ D x G) (hG' : Rep χ st m Fl v d Γ D' x' G') : SFit 1 k d A c G G' ∧ SFit (-1) k d A c G' G := by
  constructor <;> intro w hw hw'
  · have p1 := ex_lab hM χ hst hD hx w
    have p2 := ex_lab hM χ hst hD' hx' (flS A c w)
    have a1 := (nrA_iff hM χ hst hD hx hv hk p1 (d := d)).2 (by rw [ex_x hM χ hst hx]; exact hw)
    have a2 := (nrB_iff hM χ hst hD' hx' hv' hk' p2 (d := d) (σ := 1)).2 (by rw [ex_x hM χ hst hx']; exact hw')
    have r1 := (hG _ p1 (Or.inl a1)).2
    have r2 := (hG' _ p2 (Or.inr (Or.inl a2))).2
    rw [ex_x hM χ hst hx] at r1; rw [ex_x hM χ hst hx'] at r2
    rw [← r1, ← r2]; exact (h _ _ p1 p2 (by rw [ex_x hM χ hst hx, ex_x hM χ hst hx'])).1 a1 a2
  · have p1 := ex_lab hM χ hst hD hx (flS A c w)
    have p2 := ex_lab hM χ hst hD' hx' w
    have a1 := (nrB_iff hM χ hst hD hx hv hk p1 (d := d) (σ := -1)).2 (by rw [ex_x hM χ hst hx]; exact hw')
    have a2 := (nrA_iff hM χ hst hD' hx' hv' hk' p2 (d := d)).2 (by rw [ex_x hM χ hst hx']; exact hw)
    have r1 := (hG _ p1 (Or.inr (Or.inr a1))).2
    have r2 := (hG' _ p2 (Or.inl a2)).2
    rw [ex_x hM χ hst hx] at r1; rw [ex_x hM χ hst hx'] at r2
    rw [← r1, ← r2]; exact ((h _ _ p1 p2 (by rw [ex_x hM χ hst hx, ex_x hM χ hst hx', flS_flS])).2 a1 a2).symm

end A

end ODDEND

end

section

namespace ODDEND

open Set Filter Topology RAY

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC TUBE

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {X : Type}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D D' : Set (ℤ × B)} {b b' v : ℤ × B} {x : B → ℤ × B} {c : ℤ × B → ℝ} {i k : B}

variable {Fl : ((B → ℂ) → X) → (B → ℂ) → Prop} {Q CC SS : ℝ → X → X} {Γ : ℤ × B → Set (ℤ × B) → (ℤ × B → ℂ) → X} {d : ℤ × B → ℝ} {F : (ℤ × B → ℂ) → X}

include hM hst in
theorem re_all (hC : IsPC χ st m C) (hx : Enu χ st m C x) {p : ℤ × B → ℂ} (hp : Lab χ st m C p) : (∀ a ∈ C, 0 < (p a).re) ↔ (fun i => p (x i)) ∈ RP B := by
  refine ⟨fun h i => h _ (hx.1 i), fun h a ha => ?_⟩
  obtain ⟨j, hj, -⟩ := hx.2 a ha
  rw [p_at hM χ hst hC hx hp hj]; exact h j

include hM hst in
/-- one list of the labels is enough -/
theorem tube_all (hL : LinSys Fl) (hC : IsPC χ st m C) (hx : Enu χ st m C x) {f : (B → ℂ) → X} (hf : ∀ w ∈ RP B, Fl f w) (h : ∀ p, Lab χ st m C p → (∀ a ∈ C, 0 < (p a).re) → F p = f fun i => p (x i)) :
    ∀ x' : B → ℤ × B, Enu χ st m C x' → ∃ Φ : (B → ℂ) → X, (∀ w ∈ RP B, Fl Φ w) ∧ ∀ p, Lab χ st m C p → (∀ a ∈ C, 0 < (p a).re) → F p = Φ fun i => p (x' i) := by
  intro x' hx'
  choose π hπ hπ' using fun i => hx'.2 (x i) (hx.1 i)
  have hinj : Function.Injective π := fun i j hij => by
    have h1 : SL χ st m (x i) (x j) := SL_trans hM χ hst (SL_symm hM χ hst (hπ i)) (hij ▸ hπ j)
    exact (hx.2 _ (hx.1 j)).unique h1 (sl_rfl hM χ hst _)
  let T : Matrix B B ℝ := fun i j => if j = π i then 1 else 0
  have hT : ∀ w : B → ℂ, (fun i => ∑ j, (T i j : ℂ) * w j) = fun i => w (π i) := fun w => by funext i; simp [T, apply_ite Complex.ofReal]
  have hT1 : T * T.transpose = 1 := by
    ext i j
    have h1 : (T * T.transpose) i j = if π i = π j then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (π i)]
      · rw [Matrix.transpose_apply]; simp [T]
      · intro l _ hl; simp [T, hl]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, Matrix.one_apply]; simp only [hinj.eq_iff]
  refine ⟨fun w => f fun i => w (π i), fun w hw => ?_, fun p hp h0 => ?_⟩
  · have := hL T T.transpose hT1 f w (by rw [hT]; exact hf _ fun i => hw _)
    simpa only [hT] using this
  · rw [h p hp h0]; exact congrArg f (funext fun i => p_at hM χ hst hC hx' hp (hπ i))

include hM hst in
/-- a known cluster in one list -/
theorem Good.rep (h : Good χ st m Fl d Γ C F) (hd1 : ∀ v ∈ C, d v ≤ 1) (hC : IsPC χ st m C) (hx : Enu χ st m C x) : ∃ f : (B → ℂ) → X, (∀ w ∈ RP B, Fl f w) ∧ (∀ p, Lab χ st m C p → (∀ a ∈ C, 0 < (p a).re) → F p = f fun i => p (x i)) ∧
    ∀ v ∈ C, ∀ k, SL χ st m (x k) v → ∀ G, Rep χ st m Fl v (d v) (Γ v) C x G → ∀ w ∈ NA k (d v), f w = G w := by
  obtain ⟨f, h1, h2⟩ := h.1 x hx
  refine ⟨f, h1, h2, fun v hv k hk G hG w hw => ?_⟩
  have p1 := ex_lab hM χ hst hC hx w
  have h3 := (nrA_iff hM χ hst hC hx hv hk p1).2 (by rw [ex_x hM χ hst hx]; exact hw)
  have h4 := h2 _ p1 ((re_all hM χ hst hC hx p1).2 (by rw [ex_x hM χ hst hx]; exact NA_rp (hd1 v hv) hw))
  have h5 := (hG _ p1 (Or.inl h3)).2
  rw [ex_x hM χ hst hx] at h4 h5
  rw [← h4, ← h5]; exact h.2 v hv _ p1 h3

include hM hm hst in
/-- **THE WALL OF TWO KNOWN CLUSTERS**: they fit (rank at least two) -/
theorem good_fit (hB : 2 ≤ Fintype.card B) (hF : FlatSys Fl) (hL : LinSys Fl) (hQ : ActSys Fl roA Q) (hS : ∀ v, IsPl χ v → Star χ st m Fl v (d v) (Γ v)) {F' : (ℤ × B → ℂ) → X} (h : WallC χ st m D D' b b' c)
    (hg : Good χ st m Fl d Γ D F) (hg' : Good χ st m Fl d Γ D' F') (hx : Enu χ st m D x) (hi : x i = b) : ∃ f f' : (B → ℂ) → X, (∀ w ∈ RP B, Fl f w) ∧ (∀ w ∈ RP B, Fl f' w) ∧
      (∀ p, Lab χ st m D p → (∀ a ∈ D, 0 < (p a).re) → F p = f fun i => p (x i)) ∧ (∀ p, Lab χ st m D' p → (∀ a ∈ D', 0 < (p a).re) → F' p = f' fun j => p (Function.update x i b' j)) ∧ Fit Q 1 {i} (fun j _ => c (x j)) f f' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h
  have hx' := enu_flip hM χ hm hst h hx hi
  haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨k, hki⟩ := exists_ne i
  have hv : x k ∈ D := hx.1 k
  have hv' : x k ∈ D' := by have := hx'.1 k; rwa [Function.update_of_ne hki] at this
  have hk := sl_rfl hM χ hst (m := m) (x k)
  have hk' : SL χ st m (Function.update x i b' k) (x k) := by rw [Function.update_of_ne hki]; exact hk
  have hs := hS _ (h.clu.1.pl _ hv)
  obtain ⟨f, a1, a2, a3⟩ := hg.rep hM χ hst (fun v hv => (hS v (h.clu.1.pl _ hv)).dle) h.clu.1 hx
  obtain ⟨f', b1, b2, b3⟩ := hg'.rep hM χ hst (fun v hv => (hS v (h1.1.pl _ hv)).dle) h1.1 hx'
  obtain ⟨G, hG⟩ := hs.flat D h.clu hv x hx
  obtain ⟨G', hG'⟩ := hs.flat D' h1 hv' _ hx'
  have hG : Rep χ st m Fl (x k) (d (x k)) (Γ (x k)) D x G := hG
  have hG' : Rep χ st m Fl (x k) (d (x k)) (Γ (x k)) D' (Function.update x i b') G' := hG'
  refine ⟨f, f', a1, b1, a2, b2, wall_fit hF hL hQ (Or.inl rfl) (by simpa using hki) hs.dpos hs.dle a1 b1 (hG'.fb hM χ hst h1.1 hx' hv' hk' (Or.inl rfl)) ((hs.rule hM χ hm hst h hv hv' hx hi).sfit hM χ hm hst h.clu.1 h1.1 hv hv' hx hx' hk hk' hG hG').1 (a3 _ hv k hk G hG) (b3 _ hv' k hk' G' hG')⟩

include hM hm hst in
/-- **THE INDUCTION STEP, general form.** `C₁` is the next flip of `C` at the labels in `A₁`, `C` is the next flip of `C₂` at the labels in `A₂`; `A₁`, `A₂` are disjoint sets of labels of `C`, and there is one more label. If `C₁` and `C₂` are known, then `C` is known. -/
theorem good_gen (hF : FlatSys Fl) (hL : LinSys Fl) (hC : ActSys Fl flA CC) (hSc : ActSys Fl scA SS) (hQ : ActSys Fl roA Q) (hS : ∀ v, IsPl χ v → Star χ st m Fl v (d v) (Γ v))
    {C C₁ C₂ : Set (ℤ × B)} (cC : IsCl χ st m C) (cC₁ : IsCl χ st m C₁) (cC₂ : IsCl χ st m C₂) {x x₁ x₂ : B → ℤ × B} (hx : Enu χ st m C x) (hx1 : Enu χ st m C₁ x₁) (hx2 : Enu χ st m C₂ x₂) {A₁ A₂ : Finset B} (hA : Disjoint A₁ A₂)
    (hk0 : ∃ k, k ∉ A₁ ∧ k ∉ A₂) (e₁ : ∀ k, k ∉ A₁ → x₁ k = x k) (e₂ : ∀ k, k ∉ A₂ → x₂ k = x k) {c₁ c₂ : B → B → ℝ}
    (r₁ : ∀ v ∈ C, v ∈ C₁ → Rule χ st m v (d v) (Γ v) C C₁ x x₁ A₁ c₁) (r₂ : ∀ v ∈ C, v ∈ C₂ → Rule χ st m v (d v) (Γ v) C₂ C x₂ x A₂ c₂) {F₁ F₂ : (ℤ × B → ℂ) → X}
    (hg₁ : Good χ st m Fl d Γ C₁ F₁) (hg₂ : Good χ st m Fl d Γ C₂ F₂) : ∃ F, Good χ st m Fl d Γ C F := by
  obtain ⟨f₁, a1, a2, a3⟩ := hg₁.rep hM χ hst (fun v hv => (hS v (cC₁.1.pl _ hv)).dle) cC₁.1 hx1
  obtain ⟨f₂, b1, b2, b3⟩ := hg₂.rep hM χ hst (fun v hv => (hS v (cC₂.1.pl _ hv)).dle) cC₂.1 hx2
  have loc₁ : ∀ v ∈ C, ∀ k, k ∉ A₁ → SL χ st m (x k) v → ∀ G, Rep χ st m Fl v (d v) (Γ v) C x G → ∃ G₁, (∀ w ∈ NB 1 k (d v), Fl G₁ w) ∧ SFit 1 k (d v) A₁ c₁ G G₁ ∧ SFit (-1) k (d v) A₁ c₁ G₁ G ∧ ∀ w ∈ NA k (d v), f₁ w = G₁ w := by
    intro v hv k hki hk G hG
    have hk' : SL χ st m (x₁ k) v := by rw [e₁ k hki]; exact hk
    have hv' : v ∈ C₁ := by obtain ⟨n, rfl⟩ := hk'; exact cC₁.1.sh _ (hx1.1 k) n
    have hs := hS v (cC.1.pl _ hv)
    obtain ⟨G₁, hG₁⟩ := hs.flat C₁ cC₁ hv' _ hx1
    have hG₁ : Rep χ st m Fl v (d v) (Γ v) C₁ x₁ G₁ := hG₁
    obtain ⟨u1, u2⟩ := (r₁ v hv hv').sfit hM χ hm hst cC.1 cC₁.1 hv hv' hx hx1 hk hk' hG hG₁
    exact ⟨G₁, hG₁.fb hM χ hst cC₁.1 hx1 hv' hk' (Or.inl rfl), u1, u2, a3 v hv' k hk' G₁ hG₁⟩
  have loc₂ : ∀ v ∈ C, ∀ k, k ∉ A₂ → SL χ st m (x k) v → ∀ G, Rep χ st m Fl v (d v) (Γ v) C x G → ∃ G₂, (∀ w ∈ NB (-1) k (d v), Fl G₂ w) ∧ SFit 1 k (d v) A₂ c₂ G₂ G ∧ SFit (-1) k (d v) A₂ c₂ G G₂ ∧ ∀ w ∈ NA k (d v), f₂ w = G₂ w := by
    intro v hv k hkj hk G hG
    have hk' : SL χ st m (x₂ k) v := by rw [e₂ k hkj]; exact hk
    have hv' : v ∈ C₂ := by obtain ⟨n, rfl⟩ := hk'; exact cC₂.1.sh _ (hx2.1 k) n
    have hs := hS v (cC.1.pl _ hv)
    obtain ⟨G₂, hG₂⟩ := hs.flat C₂ cC₂ hv' _ hx2
    have hG₂ : Rep χ st m Fl v (d v) (Γ v) C₂ x₂ G₂ := hG₂
    obtain ⟨u1, u2⟩ := (r₂ v hv hv').sfit hM χ hm hst cC₂.1 cC.1 hv' hv hx2 hx hk' hk hG₂ hG
    exact ⟨G₂, hG₂.fb hM χ hst cC₂.1 hx2 hv' hk' (Or.inr rfl), u1, u2, b3 v hv' k hk' G₂ hG₂⟩
  obtain ⟨k, hk1, hk2⟩ := hk0
  have hsk := hS _ (cC.1.pl _ (hx.1 k))
  obtain ⟨G, hG⟩ := hsk.flat C cC (hx.1 k) x hx
  have hG : Rep χ st m Fl (x k) (d (x k)) (Γ (x k)) C x G := hG
  have hkk := sl_rfl hM χ hst (m := m) (x k)
  obtain ⟨G₁, r1, r2, r3, r4⟩ := loc₁ _ (hx.1 k) k hk1 hkk G hG
  obtain ⟨G₂, s1, s2, s3, s4⟩ := loc₂ _ (hx.1 k) k hk2 hkk G hG
  obtain ⟨f, t1, t2, t3, t4⟩ := step_tube hF hL hC hSc hQ (Or.inl rfl) (Or.inr rfl) hA hk1 hk2 hsk.dpos hsk.dle a1 b1 (hG.fa hM χ hst cC.1 hx (hx.1 k) hkk) r1 s1 r2 s3 r4 s4
  refine ⟨fun p => f fun l => p (x l), tube_all hM χ hst hL cC.1 hx t1 fun p _ _ => rfl, fun v hv p hp hn => ?_⟩
  obtain ⟨l, hl, -⟩ := hx.2 v hv
  have hs := hS v (cC.1.pl _ hv)
  obtain ⟨G', hG'⟩ := hs.flat C cC hv x hx
  have hG' : Rep χ st m Fl v (d v) (Γ v) C x G' := hG'
  rw [(hG' p hp (Or.inl hn)).2]
  refine (?_ : ∀ w ∈ NA l (d v), f w = G' w) _ ((nrA_iff hM χ hst cC.1 hx hv hl hp).1 hn)
  by_cases hli : l ∈ A₁
  · have hlj : l ∉ A₂ := Finset.disjoint_left.1 hA hli
    obtain ⟨G₂', u1, u2, u3, u4⟩ := loc₂ v hv l hlj hl G' hG'
    exact transport hF hQ (Or.inl rfl) hlj hs.dpos hs.dle t1 (hG'.fa hM χ hst cC.1 hx hv hl) (hG'.fb hM χ hst cC.1 hx hv hl (Or.inl rfl)) (by have := t3.symm hQ (Or.inr rfl); rwa [neg_neg] at this) u2 u4
  · obtain ⟨G₁', u1, u2, u3, u4⟩ := loc₁ v hv l hli hl G' hG'
    exact transport hF hQ (Or.inr rfl) hli hs.dpos hs.dle t1 (hG'.fa hM χ hst cC.1 hx hv hl) (hG'.fb hM χ hst cC.1 hx hv hl (Or.inr rfl)) (t2.symm hQ (Or.inl rfl)) u3 u4

include hM hm hst in
/-- **THE INDUCTION STEP FOR CLUSTERS** (rank at least three). `C₁` is the next flip of `C` at `a`, `C` is the next flip of `C₂` at `b'` (so `C₂` is the previous flip of `C` at `b`), `a`, `b` are two labels of `C`. If `C₁` and `C₂` are known, then `C` is known. -/
theorem good_step (hB : 3 ≤ Fintype.card B) (hF : FlatSys Fl) (hL : LinSys Fl) (hC : ActSys Fl flA CC) (hSc : ActSys Fl scA SS) (hQ : ActSys Fl roA Q) (hS : ∀ v, IsPl χ v → Star χ st m Fl v (d v) (Γ v))
    {C C₁ C₂ : Set (ℤ × B)} {a a' b b' : ℤ × B} {c₁ c₂ : ℤ × B → ℝ} (hW₁ : WallC χ st m C C₁ a a' c₁) (hW₂ : WallC χ st m C₂ C b' b c₂) (hab : ¬ SL χ st m a b) {F₁ F₂ : (ℤ × B → ℂ) → X}
    (hg₁ : Good χ st m Fl d Γ C₁ F₁) (hg₂ : Good χ st m Fl d Γ C₂ F₂) : ∃ F, Good χ st m Fl d Γ C F := by
  have cC := hW₁.clu
  obtain ⟨p1, p2, p3, p4, p5⟩ := wc_facts hM χ hm hst hW₁
  obtain ⟨q1, q2, q3, q4, q5⟩ := wc_facts hM χ hm hst hW₂
  have cC₂ := hW₂.clu
  obtain ⟨x₀, hx₀⟩ := enu_ex hM χ hm hst cC
  obtain ⟨i, hi, -⟩ := hx₀.2 a hW₁.mem
  have hx₁ := enu_lift hM χ hst hx₀ hW₁.mem hi
  obtain ⟨j, hj, -⟩ := hx₁.2 b q2
  have hij : i ≠ j := fun h => hab (by rw [← h, Function.update_self] at hj; exact hj)
  have hx := enu_lift hM χ hst hx₁ q2 hj
  set x := Function.update (Function.update x₀ i a) j b with hxd
  have hxi : x i = a := by rw [hxd, Function.update_of_ne hij, Function.update_self]
  have hxj : x j = b := by rw [hxd, Function.update_self]
  have hx1 := enu_flip hM χ hm hst hW₁ hx hxi
  have hx2 : Enu χ st m C₂ (Function.update x j b') := by
    have hrem : ∀ l, l ≠ j → x l ∈ Rem χ st m C b := fun l hl => ⟨hx.1 l, fun h6 => hl ((hx.2 _ (hx.1 l)).unique (sl_rfl hM χ hst _) (hxj ▸ h6))⟩
    refine ⟨fun l => ?_, fun e he => ?_⟩
    · by_cases hl : l = j
      · subst hl; rw [Function.update_self]; exact hW₂.mem
      · rw [Function.update_of_ne hl]; have := hrem l hl; rw [q3] at this; exact this.1
    · by_cases hb : SL χ st m b' e
      · refine ⟨j, by simpa using hb, fun l hl => ?_⟩
        by_contra hne
        simp only [Function.update_of_ne hne] at hl
        have h6 := hrem l hne; rw [q3] at h6
        exact h6.2 (SL_trans hM χ hst hb (SL_symm hM χ hst hl))
      · have h6 : e ∈ Rem χ st m C b := by rw [q3]; exact ⟨he, hb⟩
        obtain ⟨l, hl, hl'⟩ := hx.2 e h6.1
        have hlj : l ≠ j := fun h7 => h6.2 (by rw [← hxj, ← h7]; exact hl)
        refine ⟨l, by simpa [Function.update_of_ne hlj] using hl, fun l' h8 => ?_⟩
        by_cases hli : l' = j
        · subst hli; simp only [Function.update_self] at h8; exact absurd h8 hb
        · simp only [Function.update_of_ne hli] at h8; exact hl' l' h8
  have hx2j : Function.update x j b' j = b' := Function.update_self _ _ _
  have hback : Function.update (Function.update x j b') j b = x := by rw [Function.update_idem, ← hxj, Function.update_eq_self]
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset B) := by
    by_contra hn; push Not at hn
    have h1 : (Finset.univ : Finset B) ⊆ {i, j} := fun l _ => hn l
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ] at h2; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  refine good_gen hM χ hm hst hF hL hC hSc hQ hS cC p1 cC₂ hx hx1 hx2 (A₁ := {i}) (A₂ := {j}) (by simpa using hij) ⟨k, by simpa using hk.1, by simpa using hk.2⟩ (fun l hl => Function.update_of_ne (by simpa using hl) _ _) (fun l hl => Function.update_of_ne (by simpa using hl) _ _) (c₂ := fun l _ => c₂ (Function.update x j b' l))
    (fun v hv hv' => (hS v (cC.1.pl _ hv)).rule hM χ hm hst hW₁ hv hv' hx hxi) (fun v hv hv' => ?_) hg₁ hg₂
  have := (hS v (cC.1.pl _ hv)).rule hM χ hm hst hW₂ hv' hv hx2 hx2j
  rwa [hback] at this

theorem fl0_mem {s : ℤ} {S S' : Set B} {i : B} : i ∈ Fl0 χ s S S' ↔ IsPl χ (s, i) ∧ i ∈ S' ∧ i ∉ S := by unfold Fl0; simp

theorem jp_off {s : ℤ} {S S' : Set B} (hS : S ⊆ S') {k : B} (hk : k ∉ Fl0 χ s S S') : jp χ s S' k = jp χ s S k := by
  have h1 := (jp_iff χ s S (jp χ s S k)).2 (by rw [jp_snd])
  have h2 := (jp_iff χ s S' (jp χ s S' k)).2 (by rw [jp_snd])
  rw [jp_snd] at h1 h2
  refine Prod.ext ?_ (by rw [jp_snd, jp_snd])
  have p1 : ∀ T : Set B, IsPl χ (jp χ s T k) → χ.colour k = decide ((jp χ s T k).1 % 2 = 1) := fun T h => by have := h; unfold IsPl at this; rwa [jp_snd] at this
  have q1 := p1 _ h1.1; have q2 := p1 _ h2.1
  rw [q1, decide_eq_decide] at q2
  have h3 : (jp χ s S k).1 = s → k ∈ S' → k ∉ S → False := fun h h4 h5 => hk ((fl0_mem χ).2 ⟨by unfold IsPl; dsimp only; rw [q1, h], h4, h5⟩)
  rcases h1.2 with a | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases h2.2 with b | ⟨b, b'⟩ | ⟨b, b'⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact absurd (h3 a b' a') id
  · omega
  · exact absurd (hS a') b'
  · omega

include hM hm hst in
/-- the places of a joint are a list of its labels -/
theorem jp_enu (s : ℤ) (S : Set B) : Enu χ st m (Joint χ st m s S) (jp χ s S) := by
  have hL := LL_ge hM χ hm
  have hh := PERC.two_h hM χ
  have h0 : ∀ i, jp χ s S i ∈ Joint χ st m s S := fun i => ⟨_, ((jp_iff χ s S (jp χ s S i)).2 (by rw [jp_snd])).1, ((jp_iff χ s S (jp χ s S i)).2 (by rw [jp_snd])).2, sl_rfl hM χ hst _⟩
  refine ⟨h0, fun a ha => ?_⟩
  rw [joint_orb] at ha
  obtain ⟨y, hy, hya⟩ := ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  refine ⟨i, hya, fun j hj => ?_⟩
  have h1 := SL_trans hM χ hst hj (SL_symm hM χ hst hya)
  obtain ⟨-, a1, a2⟩ := jp_cases χ s S i
  obtain ⟨-, b1, b2⟩ := jp_cases χ s S j
  have h2 := win_ne hM χ (s := s) (m := m) ⟨b1, by omega⟩ ⟨a1, by omega⟩ h1
  have := congrArg Prod.snd h2; rwa [jp_snd, jp_snd] at this

theorem joint_next (s : ℤ) : Joint χ st m s univ = Joint χ st m (s + 1) ∅ := by
  ext x; constructor <;> rintro ⟨y, h1, h2, h3⟩ <;> refine ⟨y, h1, ?_, h3⟩
  · rcases h2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inr (Or.inl ⟨h, fun h => h⟩)
    · exact absurd (mem_univ _) h'
    · exact Or.inl (by omega)
  · rcases h2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inr (Or.inr ⟨by omega, mem_univ _⟩)
    · exact Or.inl h
    · exact absurd h' (fun h => h)

include hM hm hst in
/-- **THE JOINTS FROM THE BELTS** (rank at least two): if the belts are known, each joint is known -/
theorem good_joint (hB : 2 ≤ Fintype.card B) (hF : FlatSys Fl) (hL : LinSys Fl) (hC : ActSys Fl flA CC) (hSc : ActSys Fl scA SS) (hQ : ActSys Fl roA Q) (hS : ∀ v, IsPl χ v → Star χ st m Fl v (d v) (Γ v))
    (hJ : ∀ v, IsPl χ v → StarJ χ st m v (d v) (Γ v)) {s : ℤ} {c : B → B → ℝ} (hc : BC χ s c) (hk0 : ∃ k, ¬ IsPl χ (s, k)) (h₀ : ∀ s, ∃ F, Good χ st m Fl d Γ (Joint χ st m s ∅) F) (S : Set B) : ∃ F, Good χ st m Fl d Γ (Joint χ st m s S) F := by
  obtain ⟨F₂, h2⟩ := h₀ s
  obtain ⟨F₁, h1⟩ := h₀ (s + 1)
  rw [← joint_next] at h1
  have cl := joint_cl hM χ hm hst s
  obtain ⟨k, hk⟩ := hk0
  exact good_gen hM χ hm hst hF hL hC hSc hQ hS (cl S) (cl univ) (cl ∅) (jp_enu hM χ hm hst s S) (jp_enu hM χ hm hst s univ) (jp_enu hM χ hm hst s ∅) (A₁ := Fl0 χ s S univ) (A₂ := Fl0 χ s ∅ S)
    (Finset.disjoint_left.2 fun i h3 h4 => ((fl0_mem χ).1 h3).2.2 ((fl0_mem χ).1 h4).2.1) ⟨k, fun h => hk ((fl0_mem χ).1 h).1, fun h => hk ((fl0_mem χ).1 h).1⟩
    (fun l hl => jp_off χ (subset_univ _) hl) (fun l hl => (jp_off χ (empty_subset _) hl).symm)
    (fun v hv hv' p p' hp hp' he => hJ v ((cl S).1.pl _ hv) s S univ c (subset_univ _) hc hv hv' p p' hp hp' he) (fun v hv hv' p p' hp hp' he => hJ v ((cl S).1.pl _ hv) s ∅ S c (empty_subset _) hc hv' hv p p' hp hp' he) h1 h2

theorem jp_time {s : ℤ} {S : Set B} (i : B) : jp χ s S i = (s + 1, i) ∧ IsPl χ (s + 1, i) ∨ jp χ s S i = (s, i) ∧ IsPl χ (s, i) ∧ i ∉ S ∨ jp χ s S i = (s + 2, i) ∧ IsPl χ (s, i) ∧ i ∈ S := by
  have h1 := (jp_iff χ s S (jp χ s S i)).2 (by rw [jp_snd])
  rw [jp_snd] at h1
  obtain ⟨h1, h2⟩ := h1
  have h3 : ∀ t, (jp χ s S i).1 = t → jp χ s S i = (t, i) := fun t h => Prod.ext h (jp_snd χ s S i)
  rcases h2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨h3 _ h, by rw [h3 _ h] at h1; exact h1⟩
  · exact Or.inr (Or.inl ⟨h3 _ h, by rw [h3 _ h] at h1; exact h1, h'⟩)
  · refine Or.inr (Or.inr ⟨h3 _ h, ?_, h'⟩)
    rw [h3 _ h] at h1; unfold IsPl at h1 ⊢; dsimp only at h1 ⊢; rw [h1]; congr 1; rw [show (s + 2) % 2 = s % 2 by omega]

theorem pl_dis {s : ℤ} {i : B} (h : IsPl χ (s, i)) (h' : IsPl χ (s + 1, i)) : False := by
  unfold IsPl at h h'; dsimp only at h h'; rw [h, decide_eq_decide] at h'; omega

include hM in
/-- both colours occur if there are at least two nodes: at each time there is a place -/
theorem col_ex (hB : 2 ≤ Fintype.card B) (s : ℤ) : ∃ i, IsPl χ (s, i) := by
  by_contra hn
  push Not at hn
  have h1 : ∀ i j, χ.colour i = χ.colour j := fun i j => by
    have a := hn i; have b := hn j
    unfold IsPl at a b; dsimp only at a b
    revert a b; cases χ.colour i <;> cases χ.colour j <;> cases decide (s % 2 = 1) <;> simp
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨i⟩ := hM.1
  obtain ⟨j, hj⟩ := hM.2.preconnected.exists_adj_of_nontrivial i
  have h2 : cs.simple i * cs.simple j = cs.simple j * cs.simple i := χ.comm i j (h1 i j)
  have hij : i ≠ j := hj.ne
  have h3 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
    rw [pow_two]; nth_rewrite 1 [h2]
    rw [mul_assoc, ← mul_assoc (cs.simple i) (cs.simple i), cs.simple_mul_simple_self, one_mul, cs.simple_mul_simple_self]
  have h4 := orderOf_dvd_of_pow_eq_one h3
  rw [F16.Glue.orderOf_simple_mul_simple] at h4
  have h5 : M i j = 2 := ((Nat.dvd_prime Nat.prime_two).1 h4).resolve_left (M.off_diagonal i j hij)
  have h6 : M j i = 2 := by rw [M.symmetric]; exact h5
  unfold F16.coxeterGraph at hj
  rw [SimpleGraph.fromRel_adj] at hj
  rcases hj.2 with h | h
  · exact h h5
  · exact h h6

include hM hm in
/-- the numbers of the belt flips exist -/
theorem bc_ex (s : ℤ) : ∃ c, BC χ s c := by
  have hZ := joint_cmp hM χ hm s ∅
  have h1 := d_li hM χ hZ
  let F : B → B →₀ ℝ := fun i => dv χ (jp χ s ∅ i)
  have hinj : Function.Injective (jp χ s ∅) := fun i j h => by have := congrArg Prod.snd h; rwa [jp_snd, jp_snd] at this
  have hF : LinearIndependent ℝ F := h1.comp (fun i => ⟨jp χ s ∅ i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) fun i j h => hinj (congrArg Subtype.val h)
  have hsp : Submodule.span ℝ (range F) = ⊤ := by
    have : Nonempty B := hM.1
    exact hF.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_finsupp_self])
  have hex : ∀ u : B →₀ ℝ, ∃ a : B → ℝ, ∑ i, a i • F i = u := fun u => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by rw [hsp]; trivial)
  choose a ha using hex
  let u : B → B →₀ ℝ := fun k => dv χ (s, k) + dv χ (s + 2, k)
  refine ⟨fun e k => if IsPl χ (s + 1, e) then a (u k) e else 0, fun e k h => ite_eq_right h, fun k hk => ?_⟩
  have hk2 : ∀ j, IsPl χ (s, j) → IsPl χ (s + 2, j) := fun j h => by unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h]; congr 1; rw [show (s + 2) % 2 = s % 2 by omega]
  have h0 : ∀ i, IsPl χ (s, i) → F i = dv χ (s, i) := fun i hi => by
    rcases jp_time χ (s := s) (S := ∅) i with h | h | h
    · exact absurd hi fun h5 => pl_dis χ h5 h.2
    · show dv χ _ = _; rw [h.1]
    · exact absurd h.2.2 fun h => h
  have h2 : ∀ i, IsPl χ (s + 1, i) → F i = dv χ (s + 1, i) := fun i hi => by
    show dv χ _ = _; rw [((jp_iff χ s ∅ (s + 1, i)).1 ⟨hi, Or.inl rfl⟩).symm]
  have h3 : ∀ i, IsPl χ (s + 1, i) ∨ IsPl χ (s, i) := fun i => by
    rcases jp_time χ (s := s) (S := ∅) i with h | h | h
    · exact Or.inl h.2
    · exact Or.inr h.2.1
    · exact Or.inr h.2.1
  have h4 : ∀ j, IsPl χ (s, j) → a (u k) j = 0 := fun j hj => by
    have h5 := congrArg (fun v => ip M v (lv χ (s + 2, j))) (ha (u k))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h5
    have h6 : ∀ i, ip M (F i) (lv χ (s + 2, j)) = if i = j then -1 else 0 := fun i => by
      rcases h3 i with hi | hi
      · rw [h2 i hi, ite_eq_right fun h : i = j => pl_dis χ hj (h ▸ hi)]
        exact bk_step hM χ hi (hk2 j hj) (by dsimp only; ring)
      · rw [h0 i hi]; exact bk_two hM χ hi (hk2 j hj) rfl
    have h7 : ip M (u k) (lv χ (s + 2, j)) = 0 := by
      show ip M (dv χ (s, k) + dv χ (s + 2, k)) _ = 0
      rw [map_add, LinearMap.add_apply]
      have b1 : ip M (dv χ (s, k)) (lv χ (s + 2, j)) = if k = j then -1 else 0 := bk_two hM χ hk (hk2 j hj) rfl
      have b2 : ip M (dv χ (s + 2, k)) (lv χ (s + 2, j)) = if ((s + 2, k) : ℤ × B) = (s + 2, j) then 1 else 0 := e1 hM χ rfl
      rw [b1, b2]; by_cases h : k = j <;> simp [h]
    simp only [h6, h7, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h5
    linarith
  show u k = _
  conv_lhs => rw [← ha (u k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : IsPl χ (s + 1, i)
  · dsimp only; rw [ite_eq_left hi, h2 i hi]
  · dsimp only; rw [ite_eq_right hi, h4 i ((h3 i).resolve_left hi), zero_smul, zero_smul]

include hM hm hst in
/-- the belt clusters are known -/
theorem good_belt (hF : FlatSys Fl) (hL : LinSys Fl) (hQ : ActSys Fl roA Q) (hS : ∀ v, IsPl χ v → Star χ st m Fl v (d v) (Γ v)) (hJ : ∀ v, IsPl χ v → StarJ χ st m v (d v) (Γ v))
    {H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X} (h₀ : Belt χ st m Fl (fun x y => y = Q (Real.pi / 2) x) d Γ H₀) (s : ℤ) : Good χ st m Fl d Γ (Joint χ st m s ∅) (H₀ (Joint χ st m s ∅)) := by
  have cl := joint_cl hM χ hm hst
  have hx := jp_enu hM χ hm hst
  obtain ⟨f, f1, f2⟩ := h₀.tube s
  refine ⟨tube_all hM χ hst hL (cl s ∅).1 (hx s ∅) f1 f2, fun v hv => ?_⟩
  have hpv := (cl s ∅).1.pl v hv
  have hsh : ∀ t k, Joint χ st m (t + k * Lp χ m) ∅ = Joint χ st m t ∅ := by
    have h1 : ∀ t k, Joint χ st m t ∅ ⊆ Joint χ st m (t + k * Lp χ m) ∅ := by
      rintro t k x ⟨y, y1, y2, y3⟩
      refine ⟨shk χ st m k y, (sh_pl' hM χ hst y1 k), ?_, SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) y3⟩
      rw [sh_fst']
      rcases y2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (by rw [h]; ring)
      · exact Or.inr (Or.inl ⟨by rw [h], fun h => h⟩)
      · exact absurd h' fun h => h
    intro t k
    refine Subset.antisymm ?_ (h1 t k)
    have := h1 (t + k * Lp χ m) (-k)
    rwa [show t + k * Lp χ m + -k * Lp χ m = t by ring] at this
  obtain ⟨y, y1, y2, k, y3⟩ := hv
  have hv1 : v.1 = y.1 + k * Lp χ m := by rw [y3, sh_fst']
  rcases y2 with h | ⟨h, -⟩ | ⟨h, h'⟩
  ·
    set t := s + k * Lp χ m with ht
    have hvt : v.1 = t + 1 := by rw [hv1, h, ht]; ring
    rw [← hsh s k]
    have hv0 : v ∈ Joint χ st m t ∅ := ⟨v, hpv, Or.inl hvt, sl_rfl hM χ hst v⟩
    have hv' : v ∈ Joint χ st m t univ := ⟨v, hpv, Or.inl hvt, sl_rfl hM χ hst v⟩
    obtain ⟨c, hc⟩ := bc_ex hM χ hm t
    have hs := hS v hpv
    have hvx : ∀ S, jp χ t S v.2 = v := fun S => by
      have := (jp_iff χ t S v).1 ⟨hpv, Or.inl hvt⟩; exact this.symm
    have hk : ∀ S, SL χ st m (jp χ t S v.2) v := fun S => by rw [hvx]; exact sl_rfl hM χ hst v
    have hkA : v.2 ∉ Fl0 χ t ∅ univ := fun h5 => pl_dis χ ((fl0_mem χ).1 h5).1 (by have := hpv; rw [show v = (v.1, v.2) from rfl, hvt] at this; exact this)
    obtain ⟨f, f1, f2⟩ := h₀.tube t
    obtain ⟨f', f1', f2'⟩ := h₀.tube (t + 1)
    have f3' := tube_all hM χ hst hL (cl (t + 1) ∅).1 (hx (t + 1) ∅) f1' f2' (jp χ t univ) (by rw [← joint_next]; exact hx t univ)
    obtain ⟨g', g1, g2⟩ := f3'
    obtain ⟨G, hG⟩ := hs.flat _ (cl t ∅) hv0 _ (hx t ∅)
    obtain ⟨G', hG'⟩ := hs.flat _ (cl t univ) hv' _ (hx t univ)
    have hG : Rep χ st m Fl v (d v) (Γ v) _ (jp χ t ∅) G := hG
    have hG' : Rep χ st m Fl v (d v) (Γ v) _ (jp χ t univ) G' := hG'
    have hr : Rule χ st m v (d v) (Γ v) (Joint χ st m t ∅) (Joint χ st m t univ) (jp χ t ∅) (jp χ t univ) (Fl0 χ t ∅ univ) c := fun p p' hp hp' he => hJ v hpv t ∅ univ c (empty_subset _) hc hv0 hv' p p' hp hp' he
    obtain ⟨u1, u2⟩ := hr.sfit hM χ hm hst (cl t ∅).1 (cl t univ).1 hv0 hv' (hx t ∅) (hx t univ) (hk _) (hk _) hG hG'
    have hfit : Fit Q 1 (Fl0 χ t ∅ univ) c f g' := by
      intro w hw
      have p1 := ex_lab hM χ hst (cl t ∅).1 (hx t ∅) w
      have p2 := ex_lab hM χ hst (cl t univ).1 (hx t univ) (flS (Fl0 χ t ∅ univ) c w)
      have q1 := ex_x hM χ hst (hx t ∅) w
      have q2 := ex_x hM χ hst (hx t univ) (flS (Fl0 χ t ∅ univ) c w)
      have w0 : ∀ i, IsPl χ (t, i) → jp χ t ∅ i = (t, i) ∧ jp χ t univ i = (t + 2, i) ∧ i ∈ Fl0 χ t ∅ univ := fun i hi => by
        refine ⟨?_, ?_, (fl0_mem χ).2 ⟨hi, mem_univ _, fun h => h⟩⟩
        · rcases jp_time χ (s := t) (S := ∅) i with h | h | h
          · exact absurd hi fun h5 => pl_dis χ h5 h.2
          · exact h.1
          · exact absurd h.2.2 fun h => h
        · rcases jp_time χ (s := t) (S := univ) i with h | h | h
          · exact absurd hi fun h5 => pl_dis χ h5 h.2
          · exact absurd (mem_univ _) h.2.2
          · exact h.1
      have w1 : ∀ i, IsPl χ (t + 1, i) → jp χ t ∅ i = (t + 1, i) ∧ jp χ t univ i = (t + 1, i) ∧ i ∉ Fl0 χ t ∅ univ := fun i hi => by
        refine ⟨((jp_iff χ t ∅ (t + 1, i)).1 ⟨hi, Or.inl rfl⟩).symm, ((jp_iff χ t univ (t + 1, i)).1 ⟨hi, Or.inl rfl⟩).symm, fun h => pl_dis χ ((fl0_mem χ).1 h).1 hi⟩
      set P := ex χ st m (jp χ t ∅) w with hP
      set P' := ex χ st m (jp χ t univ) (flS (Fl0 χ t ∅ univ) c w) with hP'
      have a1 : ∀ i, P (jp χ t ∅ i) = w i := fun i => congrFun q1 i
      have a2 : ∀ i, P' (jp χ t univ i) = flS (Fl0 χ t ∅ univ) c w i := fun i => congrFun q2 i
      have hsum : ∀ e, ∑ k, (if IsPl χ (t, k) then (c e k : ℂ) * P (t, k) else 0) = ∑ k ∈ Fl0 χ t ∅ univ, (c e k : ℂ) * w k := fun e => by
        rw [← Finset.sum_filter]
        have : Finset.univ.filter (fun k => IsPl χ (t, k)) = Fl0 χ t ∅ univ := by ext k; rw [fl0_mem]; simp
        rw [this]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← (w0 k ((fl0_mem χ).1 hk).1).1, a1]
      have hu := flS_up hw.2
      have e1 : H₀ (Joint χ st m t ∅) P = Q (Real.pi / 2) (H₀ (Joint χ st m (t + 1) ∅) fun a => -Complex.I * P' a) := h₀.fit t c hc P P' p1 (by rw [← joint_next]; exact p2) (fun k hk => ?_) (fun e he => ?_) ((re_all hM χ hst (cl t ∅).1 (hx t ∅) p1).2 (by rw [q1]; exact hw.1)) (fun k hk => ?_) (fun e he => ?_)
      · rw [f2 P p1 ((re_all hM χ hst (cl t ∅).1 (hx t ∅) p1).2 (by rw [q1]; exact hw.1)), q1] at e1
        have h6 : Lab χ st m (Joint χ st m (t + 1) ∅) (fun a => -Complex.I * P' a) := fun a ha => by
          rw [← joint_next] at ha; show _ * _ = _ * _; rw [p2 a ha]
        have h7 : (fun i => -Complex.I * P' (jp χ t univ i)) ∈ RP B := fun i => by
          have := hu i; show 0 < (-Complex.I * P' (jp χ t univ i)).re; rw [a2]; simpa using this
        rw [g2 _ h6 ((re_all hM χ hst (cl (t + 1) ∅).1 (by rw [← joint_next]; exact hx t univ) h6).2 h7)] at e1
        rw [e1]; unfold hat
        rw [roA_q (Or.inl rfl), one_mul]
        congr 2
        funext i; rw [a2]; simp
      · have h5 := w0 k hk
        rw [← h5.2.1, a2, ← h5.1, a1]; simp [flS, h5.2.2]
      · have h5 := w1 e he
        rw [hsum]
        conv_lhs => rw [← h5.2.1]
        conv_rhs => rw [← h5.1]
        rw [a2, a1]; simp [flS, h5.2.2]
      · have h5 := w0 k hk
        rw [← h5.1, a1]; have := hw.2.1 k h5.2.2; simpa [RAY.ip] using this
      · have h5 := w1 e he
        rw [← h5.2.1, a2]; simpa using hu e
    have hag : ∀ w ∈ NA v.2 (d v), g' w = G' w := fun w hw => by
      have p2 := ex_lab hM χ hst (cl t univ).1 (hx t univ) w
      have q2 := ex_x hM χ hst (hx t univ) w
      have n2 := (nrA_iff hM χ hst (cl t univ).1 (hx t univ) hv' (hk _) p2 (d := d v)).2 (by rw [q2]; exact hw)
      have h8 := (hG' _ p2 (Or.inl n2)).2
      have h9 := (re_all hM χ hst (cl t univ).1 (hx t univ) p2).2 (by rw [q2]; exact NA_rp hs.dle hw)
      rw [q2] at h8
      have p3 := p2; have n3 := n2; have h10 := h9
      rw [joint_next] at p3 n3 h10 h8
      have h11 := g2 _ p3 h10
      rw [q2] at h11
      rw [← h11, ← h8]
      have h12 := h₀.seen v hpv (ex χ st m (jp χ t univ) w)
      rw [hvt] at h12
      exact h12 p3 n3
    have h13 := transport hF hQ (Or.inr rfl) hkA hs.dpos hs.dle f1 (hG.fa hM χ hst (cl t ∅).1 (hx t ∅) hv0 (hk _)) (hG.fb hM χ hst (cl t ∅).1 (hx t ∅) hv0 (hk _) (Or.inr rfl)) (hfit.symm hQ (Or.inl rfl)) u2 hag
    intro p hp hn
    rw [(hG p hp (Or.inl hn)).2]
    have hm' := (nrA_iff hM χ hst (cl t ∅).1 (hx t ∅) hv0 (hk _) hp).1 hn
    rw [f2 p hp ((re_all hM χ hst (cl t ∅).1 (hx t ∅) hp).2 (NA_rp hs.dle hm'))]
    exact h13 _ hm'
  · have h5 := h₀.seen v hpv
    rw [hv1, h, hsh] at h5; exact h5
  · exact absurd h' fun h => h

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

open Set Filter Topology RAY RAYM

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open ORTHM (IsFramem TFramem)

open HREALM (IsRealFormm)

open CLFLOW (gl)

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

theorem vc_zc (θ : ℝ) (e : VC cs) : vc cs (zc cs θ e) = Complex.exp (θ * Complex.I) • vc cs e := by
  have hE : Complex.exp (θ * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩ := by
    rw [Complex.exp_mul_I]; apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  have h1 : zc cs θ e = toVC cs (Real.cos θ • ((toVC cs).symm e).1 - Real.sin θ • ((toVC cs).symm e).2, Real.sin θ • ((toVC cs).symm e).1 + Real.cos θ • ((toVC cs).symm e).2) := by
    unfold zc; rw [ROTCM.rotL_apply]
  have h2 : ∀ e : VC cs, ∀ b, vc cs e b = ⟨((toVC cs).symm e).1 b, ((toVC cs).symm e).2 b⟩ := fun e b => by
    unfold vc cx; apply Complex.ext <;> simp <;> rfl
  funext b
  rw [Pi.smul_apply, smul_eq_mul, h2, h2, h1, LinearEquiv.symm_apply_apply, hE]
  apply Complex.ext
  · simp
  · simp; ring

theorem vc_inj {e e' : VC cs} (h : vc cs e = vc cs e') : e = e' := by
  have h2 : ∀ e : VC cs, ∀ b, vc cs e b = ⟨((toVC cs).symm e).1 b, ((toVC cs).symm e).2 b⟩ := fun e b => by
    unfold vc cx; apply Complex.ext <;> simp <;> rfl
  apply (toVC cs).symm.injective
  have h3 : ∀ b, (⟨((toVC cs).symm e).1 b, ((toVC cs).symm e).2 b⟩ : ℂ) = ⟨((toVC cs).symm e').1 b, ((toVC cs).symm e').2 b⟩ := fun b => by rw [← h2, ← h2, h]
  refine Prod.ext (Finsupp.ext fun b => ?_) (Finsupp.ext fun b => ?_)
  · exact congrArg Complex.re (h3 b)
  · exact congrArg Complex.im (h3 b)

/-- a real form is a real vector space -/
theorem real_sum (hR : IsRealFormm cs χ m R) {e : Reg cs} {g : B → (B → ℂ) → ℂ} (hg : ∀ i, g i ∈ R e) (c : B → ℝ) : (fun z => ∑ i, (c i : ℂ) * g i z) ∈ R e := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  have hq := hq.self_of_nhds
  choose a ha using fun i => (hq _).1 (hg i)
  refine (hq _).2 ⟨fun k => ∑ i, c i * a i k, ?_⟩
  filter_upwards [eventually_all.2 ha] with z hz
  simp only [hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- a tube stays a tube under a real invertible change of the coordinates -/
theorem lin_sys (hR : IsRealFormm cs χ m R) : LinSys (Flm cs χ m R) := by
  intro T T' hT f w hf
  obtain ⟨N, hN, hwN, hc, hfr⟩ := hf
  let A : (B → ℂ) → B → ℂ := fun v i => ∑ j, (T i j : ℂ) * v j
  let A' : (B → ℂ) → B → ℂ := fun v i => ∑ j, (T' i j : ℂ) * v j
  have hT' : T' * T = 1 := mul_eq_one_comm.1 hT
  have key : ∀ P P' : Matrix B B ℝ, P * P' = 1 → ∀ v : B → ℂ, (fun i => ∑ j, (P i j : ℂ) * ∑ k, (P' j k : ℂ) * v k) = v := fun P P' h v => by
    funext i
    have h1 : ∀ k, ∑ j, (P i j : ℂ) * (P' j k : ℂ) = if i = k then 1 else 0 := fun k => by
      have := congrFun (congrFun h i) k
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      have h3 := congrArg (fun r : ℝ => (r : ℂ)) this
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h3
      rw [h3]; split_ifs <;> simp
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, h1]; simp
  have hAc : Continuous A := by unfold A; fun_prop
  refine ⟨A ⁻¹' N, hN.preimage hAc, hwN, hc.comp hAc.continuousOn fun v hv => hv, fun v hv e he => ?_⟩
  obtain ⟨g, ⟨g1, g2, g3⟩, hgR⟩ := hfr (A v) hv e he
  have hmem : ∀ i, (fun z => A' (g z) i) ∈ R e := fun i => real_sum hR (g := fun j z => g z j) hgR (T' i)
  refine ⟨fun z => A' (g z), ⟨he, FLOW1M.frame_of_indep hR hmem fun c hc0 => ?_, ?_⟩, hmem⟩
  · have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), ∑ j, ((∑ i, c i * T' i j : ℝ) : ℂ) * g z j = 0 := by
      filter_upwards [hc0] with z hz
      rw [← hz]; simp only [A', Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 := FLOW1M.frame_uniq g2 h1
    have h3 : Matrix.vecMul c T' = 0 := by
      funext j; exact Complex.ofReal_eq_zero.1 (congrFun h2 j)
    have h4 := congrArg (fun u => Matrix.vecMul u T) h3
    simpa [Matrix.vecMul_vecMul, hT'] using h4
  · have h1 : Tendsto (fun q : (B → ℂ) × Reg cs => (A q.1, q.2)) (𝓝 (v, e)) (𝓝 (A v, e)) := ((hAc.comp continuous_fst).prodMk continuous_snd).tendsto (v, e)
    filter_upwards [h1.eventually g3] with q hq hq'
    rw [hq hq']; exact key T' T hT' q.1

/-- **THE ROTATION ACTS ON THE TUBES**, over `w ↦ e^(it) w`; on `V_ℂ^reg / W` it is the multiplication by `e^(it/κ)`, `κ = (m h + 2)/2` -/
theorem act_rot (hR : IsRealFormm cs χ m R) {X : Reg cs → B → ℂ} {Φ : ℂ × ℂ → Reg cs → Reg cs} (hΦ : FLOWM.IsFlowm cs χ m X Φ) (hm : CLFLOW.Moves cs R Φ fun a => NormedSpace.exp (gl a)) :
    ∃ Q : ℝ → Orb cs → Orb cs, ActSys (Flm cs χ m R) roA Q ∧ ∀ x y, TUBE.RotM cs χ m x y ↔ y = Q (Real.pi / 2) x := by
  obtain ⟨D, h0, h⟩ := act_sys hR hΦ hm (Complex.I, 0) (A := roA) (fun t w i => by
    have h1 : t • (Complex.I, (0 : ℂ)) = ((t : ℂ) * Complex.I, (0 : ℂ)) := by ext <;> simp
    rw [h1, CLFLOW.exp_scal]; rfl) (by unfold roA; fun_prop)
  have hL : (0 : ℝ) < (m : ℝ) * χ.order + 2 := by positivity
  have hrot : ∀ (e : Reg cs) (t : ℝ), vc cs (Φ (t • (Complex.I, (0 : ℂ))) e).1 = Complex.exp (((2 * t / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • vc cs e.1 := fun e => by
    set a : ℂ := Complex.I / (((m : ℂ) * (χ.order : ℂ) + 2) / 2) with ha
    have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * a) • vc cs (Φ (t • (Complex.I, (0 : ℂ))) e).1) 0 t := fun t => by
      have h2 := hΦ.2.2.2.1 (Complex.I, 0) e t
      simp only [zero_smul, add_zero] at h2
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * a)) (Complex.exp (-(t : ℂ) * a) * (-a)) t := by
        have h4 : HasDerivAt (fun t : ℝ => -(t : ℂ) * a) (-a) t := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).neg.mul_const a)
        exact h4.cexp
      have h5 := h3.smul h2
      convert h5 using 1
      rw [← ha]; module
    intro t
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
    simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul, zero_smul] at h2
    have h3 : Φ ((0 : ℂ × ℂ)) e = e := hΦ.2.1 e
    rw [h3] at h2
    rw [← h2, smul_smul, ← Complex.exp_add]
    have h4 : (((2 * t / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) + -(t : ℂ) * a = 0 := by
      rw [ha]; push_cast
      have h5 : ((m : ℂ) * (χ.order : ℂ) + 2) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp; ring
    rw [h4, Complex.exp_zero, one_smul]
  have hp2 : 2 * (Real.pi / 2) / ((m : ℝ) * χ.order + 2) = Real.pi / ((m : ℝ) * χ.order + 2) := by ring
  have hpt : ∀ e : Reg cs, (Φ ((Real.pi / 2) • (Complex.I, (0 : ℂ))) e).1 = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e.1 := fun e => vc_inj (by rw [hrot, vc_zc, hp2])
  refine ⟨D, h, fun x y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨e, e', rfl, rfl, he⟩
    rw [h0]; congr 1; exact Subtype.ext (by rw [he, hpt])
  · obtain ⟨e, rfl⟩ := oc_surj cs x
    exact ⟨e, Φ ((Real.pi / 2) • (Complex.I, (0 : ℂ))) e, rfl, by rw [hy, h0], hpt e⟩

/-- a tube on `{Re w > 0}` is flat in the sense of `TUBE.FlatM` -/
theorem flatM_of {f : (B → ℂ) → Orb cs} (h : ∀ w ∈ RP B, Flm cs χ m R f w) : TUBE.FlatM cs χ m f := fun w hw => by
  obtain ⟨e, he⟩ := oc_surj cs (f w)
  have h1 := h w hw
  obtain ⟨g, hg, -⟩ := h1.fr he.symm
  exact ⟨e, g, he.symm, hg.2.1.1, hg.2.1.2, tframe_val hg, (ORTHM.near_right hg h1.cont).2⟩

end A

end ODDEND

end

section

namespace ODDEND

open Set Filter Topology

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw dv)

open VIII11M (IsCl Fcs)

open FIVEFLIPS (Rem)

open PERC (Joint)

open TUBE (Lab FamC FamF InvF Same RotM FlatM)

open HREALM (IsRealFormm)

open ORTHM (IsEdgeBasism)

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
