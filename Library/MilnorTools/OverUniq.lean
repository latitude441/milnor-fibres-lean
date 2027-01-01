/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.JointCard
public import Library.MilnorTools.NonnegOfRay

@[expose] public section

/-!
# A family of tubes on the clusters is a family of tubes on the facets

HAND PROOF of `unitProof_TUBE`. A facet of the fan of level `m` is `[C, g]`, with an `m`-cluster `C` and a group element `g` in a window of times.
1. `data`. The facet determines the cluster and the group element of a given window (`over_uniq`, `fct_uniq`). Two facets over one cluster differ by exactly one group element (`two_fct`). A shift of the window multiplies `g` by the group element of the first labels.
2. `walls`. A flip of the cluster at a label, with the same group element in the window that starts at this label, is a wall between two facets (`wd_core`). Each facet has one next and one previous neighbour at each vertex (`next_ex`, `next_uniq`, `prev_ex`, `prev_uniq`), because the flips of a cluster have this property. The walls move with `W` (`wall_W`).
3. `desc`. A coordinate vector on the labels of `C` is the same as a coordinate vector on the vertices of a facet over `C` (`vx_fun`, `enu_of`). So define the map of a facet as the map of its cluster (`desc1`). The other way, define the map of a cluster by any facet over it; this does not depend on the facet, because the family does not see the group element (`desc2`). By step 2 the conditions at the walls are the same.
4. `percf`. The percolation theorem for the clusters gives the statement for the facets: apply it to the set of the clusters all of whose facets are in the given set.
5. `allf`. Let the clusters have a well-order that starts with the clusters of `K₀`, and suppose that each family can be continued to one more cluster (`EXT`, a hypothesis). By Zorn's lemma there is a largest family over an initial part (`all_fam`). It has all clusters, because in the other case it could be continued to the first cluster that is left. Then use step 3.
6. `allm` is step 5 for the orbit space of the regular points, with the belt clusters and the joints as `K₀`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

section

namespace TUBE

open Topology Filter

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

/-- a vertex of the level-`m` complex: a class `[x; y]` (the type of `VIII11M.cl`) -/
abbrev Vx (B : Type) : Type := Set ((ℤ × B) × (B →₀ ℝ))

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The facet `A` is over the `m`-cluster `C`**: `A = [C, g]_s = {[a; g l_a] : a a lift of a label of C in the window [s, s + L - 1]}` for a group element `g` and a window start `s`. -/
def Over (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Set (Vx B)) (C : Set (ℤ × B)) : Prop := IsCl χ st m C ∧ ∃ g s, A = fac χ st m C g s

/-- **A WALL BETWEEN TWO `m`-CLUSTERS.** `C'` is the NEXT flip of `C` at the label of `b`: `C' = C - b + b'`, `b'` the next complement after `b` (`PERC.Nxt`). `c e`, for the lifts `e` of the other labels, are the coefficients of the flip: a function of
the label, `c e ≥ 0`, `c e = 0` if `e` has no lift strictly between `b` and `b'`, and `d_b + d_b' = ∑ c_e d_e`, `l_b + l_b' = ∑ c_e l_e`, the sums over the lifts in the window that starts at `b`. -/
structure WallC (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C C' : Set (ℤ × B)) (b b' : ℤ × B) (c : ℤ × B → ℝ) : Prop where
  clu : IsCl χ st m C
  mem : b ∈ C
  nx : Nxt χ st m (Rem χ st m C b) b b'
  eq : C' = Add χ st m (Rem χ st m C b) b'
  nn : ∀ e ∈ Rem χ st m C b, 0 ≤ c e
  sh : ∀ e ∈ Rem χ st m C b, c (shk χ st m 1 e) = c e
  bt : ∀ e ∈ Wn χ m (Rem χ st m C b) b.1, c e ≠ 0 → b.1 < e.1 ∧ e.1 < b'.1
  dr : dv χ b + dv χ b' = ∑ e ∈ Wn χ m (Rem χ st m C b) b.1, c e • dv χ e
  lr : lv χ b + lv χ b' = ∑ e ∈ Wn χ m (Rem χ st m C b) b.1, c e • lv χ e

/-- **A WALL BETWEEN TWO FACETS.** `A'` is the NEXT facet after `A` at the vertex `v`, `v'` is its new vertex, `c` the coefficients at the other vertices. In coordinates: `A = [C, g]`, `A' = [C', g]` with THE SAME `g` in the window that starts at the time of `b`,
`C'` the next flip of `C` at `b`, `v = [b; g l_b]`, `v' = [b'; g l_b']`. -/
def WallF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Set (Vx B)) (v v' : Vx B) (c : Vx B → ℝ) : Prop :=
  ∃ C C' b b' c₀ g, WallC χ st m C C' b b' c₀ ∧ A = fac χ st m C g b.1 ∧ A' = fac χ st m C' g b.1 ∧
    v = cl χ st m b (F16.CoxeterSystem.geometricRepresentation cs g (lv χ b)) ∧ v' = cl χ st m b' (F16.CoxeterSystem.geometricRepresentation cs g (lv χ b')) ∧
    ∀ e ∈ Wn χ m (Rem χ st m C b) b.1, c (cl χ st m e (F16.CoxeterSystem.geometricRepresentation cs g (lv χ e))) = c₀ e

/-- `p` is a function of the label on `C`: a coordinate vector `(p_a)`, `a` a label of `C` -/
def Lab (χ : Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (p : ℤ × B → ℂ) : Prop := ∀ a ∈ C, p (shk χ st m 1 a) = p a

variable {X : Type}

/-- **A FAMILY OF FULL TUBES OVER A SET `K` OF `m`-CLUSTERS.** For `C` in `K` a map `H C` from the tube `{Re p_a > 0 for all labels a of C}` to `X`:
`tube`: in each list `x` of the labels, `H C` is a map `Φ : ℂ^B → X` with the property `Tb` ("flat");
`fit`: at each wall inside `K` the maps fit the fan: `p'_b' = - p_b`, `p'_e = p_e + c_e p_b`, and for `Re p > 0`, `Im p_b < 0`, `Im p'_e > 0`: `H C (p) = ζ · H C' (- i p')`. `Rot x y` says `y = ζ · x`. -/
structure FamC (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Rot : X → X → Prop) (Tb : ((B → ℂ) → X) → Prop) (K : Set (Set (ℤ × B))) (H : Set (ℤ × B) → (ℤ × B → ℂ) → X) : Prop where
  tube : ∀ C ∈ K, ∀ x : B → ℤ × B, Enu χ st m C x → ∃ Φ, Tb Φ ∧ ∀ p, Lab χ st m C p → (∀ a ∈ C, 0 < (p a).re) → H C p = Φ fun i => p (x i)
  fit : ∀ C ∈ K, ∀ C' ∈ K, ∀ b b' c, WallC χ st m C C' b b' c → ∀ p p', Lab χ st m C p → Lab χ st m C' p' → p' b' = -p b → (∀ e ∈ Rem χ st m C b, p' e = p e + c e * p b) →
    (∀ a ∈ C, 0 < (p a).re) → (p b).im < 0 → (∀ e ∈ Rem χ st m C b, 0 < (p' e).im) → Rot (H C' fun a => -Complex.I * p' a) (H C p)

/-- **A FAMILY OF FULL TUBES OVER A SET `K` OF FACETS**: the same with facets `A` (a cluster AND a group element), their vertices, and the walls between facets. -/
structure FamF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Rot : X → X → Prop) (Tb : ((B → ℂ) → X) → Prop) (K : Set (Set (Vx B))) (G : Set (Vx B) → (Vx B → ℂ) → X) : Prop where
  tube : ∀ A ∈ K, ∀ v : B → Vx B, Function.Injective v → Set.range v = A → ∃ Φ, Tb Φ ∧ ∀ q, (∀ a ∈ A, 0 < (q a).re) → G A q = Φ fun i => q (v i)
  fit : ∀ A ∈ K, ∀ A' ∈ K, ∀ v v' c, WallF χ st m A A' v v' c → ∀ q q' : Vx B → ℂ, q' v' = -q v → (∀ e ∈ A, e ≠ v → q' e = q e + c e * q v) →
    (∀ a ∈ A, 0 < (q a).re) → (q v).im < 0 → (∀ e ∈ A, e ≠ v → 0 < (q' e).im) → Rot (G A' fun a => -Complex.I * q' a) (G A q)

/-- the maps do not see the group element: `G (w A) = G A` in the coordinates carried by `w` -/
def InvF (cs : CoxeterSystem M W) (K : Set (Set (Vx B))) (G : Set (Vx B) → (Vx B → ℂ) → X) : Prop :=
  ∀ A ∈ K, ∀ (w : W) q q', (∀ a ∈ A, 0 < (q a).re) → (∀ a ∈ A, q' (Wa cs w a) = q a) → G (Wa cs w '' A) q' = G A q

/-- `G` on the facets over `K` and `H` on `K` are the same maps: the coordinate at a label of `C` is the coordinate at the vertex of `A` over it -/
def Same (χ : Bicolouring cs) (st : B → B) (m : ℕ) (K : Set (Set (ℤ × B))) (H : Set (ℤ × B) → (ℤ × B → ℂ) → X) (G : Set (Vx B) → (Vx B → ℂ) → X) : Prop :=
  ∀ C ∈ K, ∀ A y f, Fct χ st m C y f A → ∀ p q, (∀ a ∈ C, 0 < (p a).re) → (∀ a ∈ C, q (cl χ st m a (y a)) = p a) → H C p = G A q

/-- the facets over the clusters of `K` -/
def Up (χ : Bicolouring cs) (st : B → B) (m : ℕ) (K : Set (Set (ℤ × B))) : Set (Set (Vx B)) := {A | ∃ C ∈ K, Over χ st m A C}

/-- **the cluster of the position `k`** (`0 ≤ k ≤ m`, [2.4.11] of PROOF-M-v4): the lifts of the places at the time `0` and of the places at the time `-1 - k h`. The facets of the base region are `[O_k, g]`. -/
def Pos (χ : Bicolouring cs) (st : B → B) (m : ℕ) (k : ℕ) : Set (ℤ × B) := {x | ∃ y, IsPl χ y ∧ (y.1 = 0 ∨ y.1 = -1 - (k : ℤ) * χ.order) ∧ SL χ st m y x}

end Defs

section Conc

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

open F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open Classical in
def IsSolm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) : Prop :=
  AnalyticAt ℂ f z₀ ∧ ∀ᶠ z in 𝓝 z₀,
    (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z ξ = ∑ u : Lbl cs, if IsNonneg u.1 then (m : ℂ) * (pr M u.1 ξ * pr M u.1 η / pr M u.1 z * fderiv ℂ f z (cv u.1)) else 0) ∧
    fderiv ℂ f z z = (((m : ℂ) * (χ.order : ℂ) + 2) / 2) * f z

/-- **"FLAT", CONCRETE.** `Φ : {Re w_j > 0} → V_ℂ^reg / W` is locally the inverse of `n` solutions of level `m`: for each `w` of the tube there are a regular point `e` over `Φ w` and solutions `P_j` near `e` with invertible derivative and `P(e) = w`, and `Φ (P(e')) = [e']` for `e'` near `e`.
The real structure is not in this definition: the walls (2.2) are real linear, so it goes from one facet to the next by `fit`; at the belt clusters it is a part of the given maps. -/
def FlatM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Φ : (B → ℂ) → Orb cs) : Prop :=
  ∀ w : B → ℂ, (∀ j, 0 < (w j).re) → ∃ (e : Reg cs) (P : (B → ℂ) → B → ℂ), Φ w = oc cs e ∧ (∀ j, IsSolm cs χ m (fun z => P z j) (vc cs e.1)) ∧ (fderiv ℂ P (vc cs e.1)).IsInvertible ∧
    P (vc cs e.1) = w ∧ ∀ᶠ e' in 𝓝 e, Φ (P (vc cs e'.1)) = oc cs e'

/-- `y = e^(π i / (m h + 2)) x` in `V_ℂ^reg / W`; `π / (m h + 2) = (π / 2) / κ`, `κ = 1 + m h / 2` -/
def RotM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (x y : Orb cs) : Prop := ∃ e e' : Reg cs, x = oc cs e ∧ y = oc cs e' ∧ e'.1 = CLHALF.zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) e.1

end Conc

section Stmt

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ)

/-- **WHICH DATA GIVE ONE FACET, AND WHICH FACETS BELONG TO ONE CLUSTER.** -/
def DATA : Prop :=
  (∀ C C', IsCl χ st m C → IsCl χ st m C' → ∀ (g g' : W) s, fac χ st m C g s = fac χ st m C' g' s ↔ C = C' ∧ g = g') ∧
  (∀ C, IsCl χ st m C → ∀ (g : W) s, fac χ st m C g s = fac χ st m C (g * Cs χ C s) (s + 1)) ∧
  (∀ C, IsCl χ st m C → ∀ (w g : W) s, Wa cs w '' fac χ st m C g s = fac χ st m C (w * g) s) ∧
  (∀ A C, Over χ st m A C → ∀ A', Over χ st m A' C ↔ ∃ w : W, A' = Wa cs w '' A) ∧ (∀ A C, Over χ st m A C → ∀ w w' : W, Wa cs w '' A = Wa cs w' '' A → w = w') ∧
  (∀ A, (∃ C, Over χ st m A C) ↔ A ∈ Fcs χ st m) ∧ (∀ A C C', Over χ st m A C → Over χ st m A C' → C = C') ∧
  (∀ C y f A, Fct χ st m C y f A → ∀ a ∈ C, ∀ a' ∈ C, cl χ st m a (y a) = cl χ st m a' (y a') ↔ SL χ st m a a') ∧
  (∀ k ≤ m, IsCl χ st m (Pos χ st m k)) ∧ Pos χ st m 0 = Joint χ st m (-1) ∅ ∧ Pos χ st m m = Joint χ st m 0 ∅

/-- **THE WALLS OF THE FACETS ARE THE WALLS OF THE CLUSTERS.** -/
def WALLS : Prop :=
  (∀ A A' v v' c, WallF χ st m A A' v v' c → v ∈ A ∧ v' ∈ A' ∧ v ∉ A' ∧ v' ∉ A ∧ ∀ e, e ∈ A ∧ e ≠ v ↔ e ∈ A' ∧ e ≠ v') ∧
  (∀ A ∈ Fcs χ st m, ∀ v ∈ A, (∃! A', ∃ v' c, WallF χ st m A A' v v' c) ∧ ∃! A₀, ∃ v₀ c, WallF χ st m A₀ A v₀ v c) ∧
  (∀ A A' v v' c, WallF χ st m A A' v v' c → ∀ w : W, WallF χ st m (Wa cs w '' A) (Wa cs w '' A') (Wa cs w v) (Wa cs w v') fun e => c (Wa cs w⁻¹ e)) ∧
  (∀ A A' v v' c C C', WallF χ st m A A' v v' c → Over χ st m A C → Over χ st m A' C' → ∃ b b' c₀, WallC χ st m C C' b b' c₀) ∧
  ∀ C C' b b' c₀, WallC χ st m C C' b b' c₀ → (∀ A, Over χ st m A C → ∃ A' v v' c, Over χ st m A' C' ∧ WallF χ st m A A' v v' c) ∧ ∀ A', Over χ st m A' C' → ∃ A v v' c, Over χ st m A C ∧ WallF χ st m A A' v v' c

/-- **THE FULL TUBE BELONGS TO THE CLUSTER.** For every target `X`, every relation `Rot` and every property `Tb` of maps `ℂ^B → X`, and every set `K` of `m`-clusters: the families over `K` and the families over the facets over `K` that do not see the group element are the same thing. -/
def DESC : Prop := ∀ (X : Type) (Rot : X → X → Prop) (Tb : ((B → ℂ) → X) → Prop) (K : Set (Set (ℤ × B))), (∀ C ∈ K, IsCl χ st m C) →
  (∀ H, FamC χ st m Rot Tb K H → ∃ G, FamF χ st m Rot Tb (Up χ st m K) G ∧ InvF cs (Up χ st m K) G ∧ Same χ st m K H G) ∧
  (∀ G, FamF χ st m Rot Tb (Up χ st m K) G → InvF cs (Up χ st m K) G → ∃ H, FamC χ st m Rot Tb K H ∧ Same χ st m K H G) ∧
  (∀ (H H' : Set (ℤ × B) → (ℤ × B → ℂ) → X) (G : Set (Vx B) → (Vx B → ℂ) → X), Same χ st m K H G → Same χ st m K H' G → ∀ C ∈ K, ∀ p, Lab χ st m C p → (∀ a ∈ C, 0 < (p a).re) → H C p = H' C p) ∧
  ∀ (H : Set (ℤ × B) → (ℤ × B → ℂ) → X) (G G' : Set (Vx B) → (Vx B → ℂ) → X), Same χ st m K H G → Same χ st m K H G' → ∀ A ∈ Up χ st m K, ∀ q, (∀ a ∈ A, 0 < (q a).re) → G A q = G' A q

/-- **PERCOLATION FOR FACETS**, with no hypothesis on the group element: a set `F` of facets that holds all facets over the belt clusters and the joints, and that holds a facet `A` as soon as the next facet at a vertex over the start and the previous facet at a vertex over the end of a window of `A` are in `F`, holds all facets. -/
def PERCF : Prop := ∀ F : Set (Set (Vx B)), (∀ s J A, Over χ st m A (Joint χ st m s J) → A ∈ F) →
  (∀ C y f A, Fct χ st m C y f A → ∀ a ∈ C, ∀ b ∈ C, ¬ SL χ st m a b → a.1 + 3 ≤ b.1 → b.1 < a.1 + Lp χ m → InWin χ st m C a.1 b.1 →
    ∀ A₁ A₂ v₁ v₂ c₁ c₂, WallF χ st m A A₁ (cl χ st m a (y a)) v₁ c₁ → WallF χ st m A₂ A v₂ (cl χ st m b (y b)) c₂ → A₁ ∈ F → A₂ ∈ F → A ∈ F) →
  ∀ A ∈ Fcs χ st m, A ∈ F

/-- **THE ONE LEMMA THAT IS LEFT, FOR A GIVEN ORDER `o` OF THE CLUSTERS** (a named hypothesis, not proved here). `H₀` = the maps at the clusters of `K₀` (belt clusters and joints). For each other cluster `C`: each family over the clusters before `C` that is `H₀` on `K₀` can be continued to `C`, so that it fits at all walls between `C` and the clusters before it. -/
def EXT {X α : Type} [LinearOrder α] (Rot : X → X → Prop) (Tb : ((B → ℂ) → X) → Prop) (o : Set (ℤ × B) → α) (K₀ : Set (Set (ℤ × B))) (H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X) : Prop :=
  ∀ C, IsCl χ st m C → C ∉ K₀ → ∀ H, FamC χ st m Rot Tb {D | IsCl χ st m D ∧ o D < o C} H → (∀ D ∈ K₀, H D = H₀ D) →
    ∃ H', FamC χ st m Rot Tb {D | IsCl χ st m D ∧ o D ≤ o C} H' ∧ ∀ D, D ≠ C → H' D = H D

/-- **ALL FACETS HAVE FULL TUBES, FROM `EXT`.** `o` is a well-order of the clusters in which the clusters of `K₀` come first. A family over `K₀` and `EXT` give a family over all clusters, and so a family over all facets that does not see the group element. -/
def ALLF : Prop := ∀ (X α : Type) [LinearOrder α] [WellFoundedLT α] (Rot : X → X → Prop) (Tb : ((B → ℂ) → X) → Prop) (o : Set (ℤ × B) → α) (K₀ : Set (Set (ℤ × B))) (H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X),
  (∀ C C', IsCl χ st m C → IsCl χ st m C' → o C = o C' → C = C') → (∀ D ∈ K₀, IsCl χ st m D) → (∀ D ∈ K₀, ∀ C, IsCl χ st m C → C ∉ K₀ → o D < o C) →
  FamC χ st m Rot Tb K₀ H₀ → EXT cs χ st m Rot Tb o K₀ H₀ →
  ∃ H G, FamC χ st m Rot Tb {C | IsCl χ st m C} H ∧ (∀ D ∈ K₀, H D = H₀ D) ∧ FamF χ st m Rot Tb (Fcs χ st m) G ∧ InvF cs (Fcs χ st m) G ∧ Same χ st m {C | IsCl χ st m C} H G

end Stmt

/-- **THE SAME FOR `V_ℂ^reg / W`** (`X = Orb cs`, `ζ = e^(π i/(m h + 2))`, "flat" = `FlatM`, with any further property `E` of the maps, for example the behaviour at the faces). `K₀` = the belt clusters and the joints. If their full tubes `H₀` are given and `EXT` holds,
then each facet of the level-`m` fan has a full tube `G A`, these maps fit at all walls, they do not see the group element, and over the belt clusters and the joints they are the given maps. -/
def ALLM {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  ∀ (α : Type) [LinearOrder α] [WellFoundedLT α] (E : ((B → ℂ) → CLFOLDOPP.Orb cs) → Prop) (o : Set (ℤ × B) → α) (H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → CLFOLDOPP.Orb cs),
    (∀ C C', IsCl χ st m C → IsCl χ st m C' → o C = o C' → C = C') →
    (∀ D ∈ {D | ∃ s J, D = Joint χ st m s J}, ∀ C, IsCl χ st m C → C ∉ {D | ∃ s J, D = Joint χ st m s J} → o D < o C) →
    FamC χ st m (RotM cs χ m) (fun Φ => FlatM cs χ m Φ ∧ E Φ) {D | ∃ s J, D = Joint χ st m s J} H₀ →
    EXT cs χ st m (RotM cs χ m) (fun Φ => FlatM cs χ m Φ ∧ E Φ) o {D | ∃ s J, D = Joint χ st m s J} H₀ →
    ∃ G, FamF χ st m (RotM cs χ m) (fun Φ => FlatM cs χ m Φ ∧ E Φ) (Fcs χ st m) G ∧ InvF cs (Fcs χ st m) G ∧
      ∀ s J, ∀ A y f, Fct χ st m (Joint χ st m s J) y f A → ∀ p q, (∀ a ∈ Joint χ st m s J, 0 < (p a).re) → (∀ a ∈ Joint χ st m s J, q (cl χ st m a (y a)) = p a) → H₀ (Joint χ st m s J) p = G A q

def UNIT_TUBE : Prop :=
  ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) →
      DATA cs χ st m ∧ WALLS cs χ st m ∧ DESC cs χ st m ∧ PERCF cs χ st m ∧ ALLF cs χ st m ∧ ALLM cs χ st m

end TUBE

end

section

namespace TUBE

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {A A' : Set (Vx B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

include hM hst in
/-- a function of the label -/
theorem lab_all {α : Type} (hC : IsPC χ st m C) {p : ℤ × B → α} (h : ∀ a ∈ C, p (shk χ st m 1 a) = p a) {a : ℤ × B} (ha : a ∈ C) (k : ℤ) : p (shk χ st m k a) = p a := by
  induction k using Int.induction_on with
  | zero => rw [sh_zero']
  | succ k ih => rw [add_comm, ← sh_sh' hM χ hst, h _ (hC.sh a ha _), ih]
  | pred k ih =>
    have h1 := h _ (hC.sh a ha (-k - 1))
    rw [sh_sh' hM χ hst, show (1 : ℤ) + (-k - 1) = -k by ring, ih] at h1
    exact h1.symm

include hM hst in
theorem lab_SL {α : Type} (hC : IsPC χ st m C) {p : ℤ × B → α} (h : ∀ a ∈ C, p (shk χ st m 1 a) = p a) {a a' : ℤ × B} (ha : a ∈ C) (h' : SL χ st m a a') : p a' = p a := by
  obtain ⟨k, rfl⟩ := h'; exact lab_all hM χ hst hC h ha k

include hM hst in
theorem vtx_sh (hA : Fct χ st m C y f A) {a : ℤ × B} (ha : a ∈ C) (k : ℤ) : cl χ st m (shk χ st m k a) (y (shk χ st m k a)) = cl χ st m a (y a) := by
  rw [tw_all hM χ hst hA.clu.1 hA.tw ha, cl_sh hM χ hst]

include hM hst in
theorem vtx_iff (hA : Fct χ st m C y f A) {a a' : ℤ × B} (ha : a ∈ C) : cl χ st m a (y a) = cl χ st m a' (y a') ↔ SL χ st m a a' := by
  constructor
  · intro h; obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h; exact ⟨k, h1⟩
  · rintro ⟨k, rfl⟩; exact (vtx_sh hM χ hst hA ha k).symm

include hM hst hm in
theorem over_iff : Over χ st m A C ↔ ∃ y f, Fct χ st m C y f A := by
  constructor
  · rintro ⟨hC, g, s, rfl⟩; obtain ⟨y, f, h, -⟩ := fct_ex hM χ hm hst hC g s; exact ⟨y, f, h⟩
  · rintro ⟨y, f, h⟩; exact ⟨h.clu, f 0, 0, fct_fac hM χ hm hst h 0⟩

include hM hst hm in
theorem over_uniq (h : Over χ st m A C) (h' : Over χ st m A C') : C = C' := by
  obtain ⟨y, f, h⟩ := (over_iff hM χ hm hst).1 h
  obtain ⟨y', f', h'⟩ := (over_iff hM χ hm hst).1 h'
  exact (fct_uniq hM χ hm hst h h').1

include hM hst hm in
theorem over_fcs : (∃ C, Over χ st m A C) ↔ A ∈ Fcs χ st m := by
  constructor
  · rintro ⟨C, hC, g, s, rfl⟩; exact fac_mem hM χ hm hst hC g s
  · intro h; obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst h; exact ⟨C, (over_iff hM χ hm hst).2 ⟨y, f, h⟩⟩

theorem fct_W (hA : Fct χ st m C y f A) (w : W) : Fct χ st m C (fun a => ρ cs w (y a)) (fun s => w * f s) (Wa cs w '' A) := by
  refine ⟨hA.clu, fun v => ?_, fun a ha => ?_, fun s a ha => ?_⟩
  · constructor
    · rintro ⟨u, hu, rfl⟩; obtain ⟨a, ha, rfl⟩ := (hA.vec u).1 hu; exact ⟨a, ha, Wa_cl χ w a (y a)⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, (hA.vec _).2 ⟨a, ha, rfl⟩, Wa_cl χ w a (y a)⟩
  · rw [hA.tw a ha, sgv_map]
  · rw [hA.el s a ha, rho_mul]

include hM hst hm in
/-- two facets over one cluster differ by one group element -/
theorem two_fct (hA : Fct χ st m C y f A) (hA' : Fct χ st m C y' f' A') : ∃ w : W, A' = Wa cs w '' A ∧ ∀ a ∈ C, y' a = ρ cs w (y a) := by
  have h : A' = Wa cs (f' 0 * (f 0)⁻¹) '' A := by
    rw [fct_fac hM χ hm hst hA' 0, fct_fac hM χ hm hst hA 0, fac_W, inv_mul_cancel_right]
  refine ⟨_, h, ?_⟩
  have h1 := fct_W χ hA (f' 0 * (f 0)⁻¹)
  rw [← h] at h1
  exact (fct_uniq hM χ hm hst hA' h1).2.1

include hM hst hm in
theorem fct_sh (hA : Fct χ st m C y f A) (s k : ℤ) : f (s + k * LL) = f s * (gg ^ k)⁻¹ := by
  refine el_uniq χ hM hm hst hA.clu (s + k * LL) fun a ha => ?_
  rw [← hA.el _ a ha]
  have h := (mem_Wn χ).1 ha
  have e : a = shk χ st m k (shk χ st m (-k) a) := by rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
  have h1 : shk χ st m (-k) a ∈ C := hA.clu.1.sh a h.1 _
  have h2 : shk χ st m (-k) a ∈ Wn χ m C s := (mem_Wn χ).2 ⟨h1, by rw [sh_fst']; linarith [h.2.1], by rw [sh_fst']; linarith [h.2.2]⟩
  conv_lhs => rw [e, tw_all hM χ hst hA.clu.1 hA.tw h1, hA.el s _ h2]
  conv_rhs => rw [e, lv_sh hM χ hm hst, rho_mul, sgv_map, rho_inv, sgv_map]

include hM hst in
theorem rem_add (hC : IsPC χ st m C) {q : ℤ × B} (hq : q ∉ Rem χ st m C b) : Rem χ st m (Add χ st m (Rem χ st m C b) q) q = Rem χ st m C b := by
  ext x; constructor
  · rintro ⟨h1 | h1, h2⟩; exacts [h1, absurd h1 h2]
  · refine fun h1 => ⟨Or.inl h1, fun h2 => hq ?_⟩
    obtain ⟨k, rfl⟩ := SL_symm hM χ hst h2
    exact (rem_pc hM χ hst hC b).sh x h1 k

include hM hm hst in
theorem wallC_ex (hC : IsCl χ st m C) (hb : b ∈ C) (h : Nxt χ st m (Rem χ st m C b) b b') : ∃ c, WallC χ st m C (Add χ st m (Rem χ st m C b) b') b b' c := by
  have hL := LL_ge hM χ hm
  have hN := rem_pc hM χ hst hC.1 b
  obtain ⟨κ, h1, h2, h3, h4⟩ := h.rel
  choose k hk using fun a => win_ex hM χ (st := st) (m := m) b.1 a
  have key : ∀ e ∈ Wn χ m (Rem χ st m C b) b.1, shk χ st m (k e) e = e := fun e he =>
    (win_ne hM χ ((mem_Wn χ).1 he).2 (hk e) ⟨k e, rfl⟩).symm
  have hs : κ.support ⊆ Wn χ m (Rem χ st m C b) b.1 := fun e he => by
    obtain ⟨x1, x2, x3⟩ := h1 e he
    exact (mem_Wn χ).2 ⟨x1, x2.le, by have := h.hi; omega⟩
  have hsum : ∀ F : ℤ × B → V, (κ.sum fun e r => r • F e) = ∑ e ∈ Wn χ m (Rem χ st m C b) b.1, κ (shk χ st m (k e) e) • F e := fun F => by
    refine (Finsupp.sum_of_support_subset κ hs (fun e r => r • F e) fun i _ => zero_smul ℝ _).trans ?_
    exact Finset.sum_congr rfl fun e he => by rw [key e he]
  refine ⟨fun e => κ (shk χ st m (k e) e), hC, hb, h, rfl, fun e _ => h2 _, fun e he => ?_, fun e he h0 => ?_, by rw [h3, hsum], by rw [h4, hsum]⟩
  · rw [win_ne hM χ (hk _) (hk e) (SL_trans hM χ hst (SL_symm hM χ hst ⟨_, rfl⟩) (SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) ⟨_, rfl⟩))]
  · rw [key e he] at h0
    exact (h1 e (Finsupp.mem_support_iff.2 h0)).2

include hM hst hm in
theorem wc_facts (h : WallC χ st m C C' b b' c₀) : IsCl χ st m C' ∧ b' ∈ C' ∧ Rem χ st m C' b' = Rem χ st m C b ∧ ¬ SL χ st m b b' ∧ b' ∉ Rem χ st m C b := by
  have hL := LL_ge hM χ hm
  have h1 := h.nx.lo
  have h2 := h.nx.hi
  have hn := nin hM χ hst h.clu.1 h.mem h.nx.cl'
  have e := h.eq
  refine ⟨by rw [e]; exact h.nx.cl', by rw [e]; exact mem_add χ b', by rw [e]; exact rem_add hM χ hst h.clu.1 hn, fun h3 => ?_, hn⟩
  have := win_ne hM χ (s := b.1) (m := m) ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ h3
  rw [← this] at h1; omega

/-- the data of a wall: the wall of the clusters, the vectors and the elements of the two facets, and the same element in the window that starts at `b` -/
structure WD (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Set (Vx B)) (v v' : Vx B) (c : Vx B → ℝ) (C C' : Set (ℤ × B)) (b b' : ℤ × B) (c₀ : ℤ × B → ℝ) (y y' : ℤ × B → B →₀ ℝ) (f f' : ℤ → W) : Prop where
  wc : WallC χ st m C C' b b' c₀
  fa : Fct χ st m C y f A
  fa' : Fct χ st m C' y' f' A'
  el : f' b.1 = f b.1
  hv : v = cl χ st m b (y b)
  hv' : v' = cl χ st m b' (y' b')
  hc : ∀ e ∈ Rem χ st m C b, c (cl χ st m e (y e)) = c₀ e

include hM hst hm in
theorem wd_y {v v' : Vx B} {c : Vx B → ℝ} (h : WD χ st m A A' v v' c C C' b b' c₀ y y' f f') {e : ℤ × B} (he : e ∈ Rem χ st m C b) : y' e = y e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h.wc
  have heC' : e ∈ C' := by rw [← h3] at he; exact he.1
  obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) b.1 e
  have a1 := h.fa.el b.1 _ ((mem_Wn χ).2 ⟨h.fa.clu.1.sh e he.1 k, hk⟩)
  have a2 := h.fa'.el b.1 _ ((mem_Wn χ).2 ⟨h1.1.sh e heC' k, hk⟩)
  rw [h.el, ← a1, tw_all hM χ hst h1.1 h.fa'.tw heC', tw_all hM χ hst h.fa.clu.1 h.fa.tw he.1] at a2
  have := congrArg (sgv ((m : ℤ) * k)) a2
  rwa [sgv_sgv, sgv_sgv] at this

include hM hst hm in
theorem wd_of {v v' : Vx B} {c : Vx B → ℝ} (h : WallF χ st m A A' v v' c) : ∃ C C' b b' c₀ y y' f f', WD χ st m A A' v v' c C C' b b' c₀ y y' f f' := by
  obtain ⟨C, C', b, b', c₀, g, h, rfl, rfl, rfl, rfl, hc⟩ := h
  have hL := LL_ge hM χ hm
  have a1 := h.nx.lo
  have a2 := h.nx.hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h
  obtain ⟨y, f, hA, hf⟩ := fct_ex hM χ hm hst h.clu g b.1
  obtain ⟨y', f', hA', hf'⟩ := fct_ex hM χ hm hst h1 g b.1
  refine ⟨C, C', b, b', c₀, y, y', f, f', h, hA, hA', by rw [hf, hf'], ?_, ?_, fun e he => ?_⟩
  · rw [hA.el b.1 b ((mem_Wn χ).2 ⟨h.mem, le_rfl, by omega⟩), hf]
  · rw [hA'.el b.1 b' ((mem_Wn χ).2 ⟨h2, by omega, by omega⟩), hf']
  · have hN := rem_pc hM χ hst h.clu.1 b
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) b.1 e
    have k1 : shk χ st m k e ∈ Wn χ m (Rem χ st m C b) b.1 := (mem_Wn χ).2 ⟨hN.sh e he k, hk⟩
    rw [← vtx_sh hM χ hst hA he.1 k, hA.el b.1 _ ((mem_Wn χ).2 ⟨h.clu.1.sh e he.1 k, hk⟩), hf, hc _ k1]
    exact lab_all hM χ hst hN h.sh he k

include hM hst hm in
/-- a function of the labels of a part of `C` is a function of the vertices -/
theorem vx_fun {α : Type} (d : α) (hA : Fct χ st m C y f A) {N : Set (ℤ × B)} (hN : IsPC χ st m N) (hs : N ⊆ C) {p : ℤ × B → α} (h : ∀ a ∈ N, p (shk χ st m 1 a) = p a) :
    ∃ q : Vx B → α, ∀ a ∈ N, q (cl χ st m a (y a)) = p a := by
  refine ⟨fun v => if h : ∃ a ∈ N, v = cl χ st m a (y a) then p h.choose else d, fun a ha => ?_⟩
  have h0 : ∃ a' ∈ N, cl χ st m a (y a) = cl χ st m a' (y a') := ⟨a, ha, rfl⟩
  try dsimp only
  rw [dite_eq_left h0]
  exact lab_SL hM χ hst hN h ha ((vtx_iff hM χ hst hA (hs ha)).1 h0.choose_spec.2)

include hM hst hm in
/-- the same group element in the window that starts at `b` makes a wall -/
theorem wd_core (h : WallC χ st m C C' b b' c₀) (hA : Fct χ st m C y f A) (hA' : Fct χ st m C' y' f' A') (he : f' b.1 = f b.1) :
    ∃ c, WallF χ st m A A' (cl χ st m b (y b)) (cl χ st m b' (y' b')) c ∧ WD χ st m A A' (cl χ st m b (y b)) (cl χ st m b' (y' b')) c C C' b b' c₀ y y' f f' := by
  have hL := LL_ge hM χ hm
  have a1 := h.nx.lo
  have a2 := h.nx.hi
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h
  have hN := rem_pc hM χ hst h.clu.1 b
  obtain ⟨c, hc⟩ := vx_fun hM χ hm hst (0 : ℝ) hA hN (fun x hx => hx.1) h.sh
  refine ⟨c, ⟨C, C', b, b', c₀, f b.1, h, fct_fac hM χ hm hst hA b.1, by rw [← he]; exact fct_fac hM χ hm hst hA' b.1, ?_, ?_, fun e he => ?_⟩, h, hA, hA', he, rfl, rfl, hc⟩
  · rw [hA.el b.1 b ((mem_Wn χ).2 ⟨h.mem, le_rfl, by omega⟩)]
  · rw [hA'.el b.1 b' ((mem_Wn χ).2 ⟨h2, by omega, by omega⟩), he]
  · have k1 := (mem_Wn χ).1 he
    rw [← hA.el b.1 e ((mem_Wn χ).2 ⟨k1.1.1, k1.2⟩)]; exact hc e k1.1

include hM hst hm in
/-- the next facet at a vertex -/
theorem next_ex (hA : Fct χ st m C y f A) (hb : b ∈ C) (h : Nxt χ st m (Rem χ st m C b) b b') : ∃ A₁ v₁ c, WallF χ st m A A₁ (cl χ st m b (y b)) v₁ c ∧ Over χ st m A₁ (Add χ st m (Rem χ st m C b) b') := by
  obtain ⟨c, hc⟩ := wallC_ex hM χ hm hst hA.clu hb h
  obtain ⟨y', f', h1, h2⟩ := fct_ex hM χ hm hst h.cl' (f b.1) b.1
  obtain ⟨c', h3, -⟩ := wd_core hM χ hm hst hc hA h1 h2
  exact ⟨_, _, c', h3, (over_iff hM χ hm hst).2 ⟨_, _, h1⟩⟩

include hM hst hm in
/-- a wall of clusters, seen from its second cluster -/
theorem prev_wall (hC : IsCl χ st m C') (hb : b' ∈ C') (h : Nxt χ st m (Rem χ st m C' b') b b') : ∃ c, WallC χ st m (Add χ st m (Rem χ st m C' b') b) C' b b' c := by
  have hn := nin hM χ hst hC.1 hb h.cl
  have e := rem_add hM χ hst hC.1 hn
  obtain ⟨c, hc⟩ := wallC_ex hM χ hm hst h.cl (mem_add χ b) (by rw [e]; exact h)
  rw [e, add_rem χ hC.1 hb] at hc
  exact ⟨c, hc⟩

include hM hst hm in
/-- the previous facet at a vertex -/
theorem prev_ex (hA : Fct χ st m C' y' f' A') (hb : b' ∈ C') (h : Nxt χ st m (Rem χ st m C' b') b b') : ∃ A₀ v₀ c, WallF χ st m A₀ A' v₀ (cl χ st m b' (y' b')) c ∧ Over χ st m A₀ (Add χ st m (Rem χ st m C' b') b) := by
  obtain ⟨c, hc⟩ := prev_wall hM χ hm hst hA.clu hb h
  obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst h.cl (f' b.1) b.1
  obtain ⟨c', h3, -⟩ := wd_core hM χ hm hst hc h1 hA h2.symm
  exact ⟨_, _, c', h3, (over_iff hM χ hm hst).2 ⟨_, _, h1⟩⟩

include hM hst hm in
/-- the vertices of `A` other than `v` -/
theorem wd_oth (hA : Fct χ st m C y f A) (hb : b ∈ C) (e : Vx B) : e ∈ A ∧ e ≠ cl χ st m b (y b) ↔ ∃ a ∈ Rem χ st m C b, e = cl χ st m a (y a) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (hA.vec e).1 h1
    exact ⟨a, ⟨ha, fun h => h2 ((vtx_iff hM χ hst hA hb).2 h).symm⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(hA.vec _).2 ⟨a, ha.1, rfl⟩, fun h => ha.2 ((vtx_iff hM χ hst hA hb).1 h.symm)⟩

include hM hst hm in
theorem wd_oth' {v v' : Vx B} {c : Vx B → ℝ} (h : WD χ st m A A' v v' c C C' b b' c₀ y y' f f') (e : Vx B) : e ∈ A' ∧ e ≠ v' ↔ ∃ a ∈ Rem χ st m C b, e = cl χ st m a (y a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h.wc
  rw [h.hv', wd_oth hM χ hm hst h.fa' h2, h3]
  exact exists_congr fun a => and_congr_right fun ha => by rw [wd_y hM χ hm hst h ha]

include hM hst hm in
theorem wall1 {v v' : Vx B} {c : Vx B → ℝ} (h : WallF χ st m A A' v v' c) : v ∈ A ∧ v' ∈ A' ∧ v ∉ A' ∧ v' ∉ A ∧ ∀ e, e ∈ A ∧ e ≠ v ↔ e ∈ A' ∧ e ≠ v' := by
  obtain ⟨C, C', b, b', c₀, y, y', f, f', h⟩ := wd_of hM χ hm hst h
  obtain ⟨h1, h2, h3, h4, h5⟩ := wc_facts hM χ hm hst h.wc
  have k1 := wd_oth hM χ hm hst h.fa h.wc.mem
  have k2 := wd_oth' hM χ hm hst h
  rw [← h.hv] at k1
  have hne : v ≠ v' := fun e => by
    rw [h.hv, h.hv'] at e
    obtain ⟨k, h6, -⟩ := (cl_iff hM χ hst).1 e
    exact h4 ⟨k, h6⟩
  have k3 : ∀ e, e ∈ A ∧ e ≠ v ↔ e ∈ A' ∧ e ≠ v' := fun e => (k1 e).trans (k2 e).symm
  refine ⟨by rw [h.hv]; exact (h.fa.vec _).2 ⟨b, h.wc.mem, rfl⟩, by rw [h.hv']; exact (h.fa'.vec _).2 ⟨b', h2, rfl⟩, fun h7 => ?_, fun h7 => ?_, k3⟩
  · exact ((k3 v).2 ⟨h7, hne⟩).2 rfl
  · exact ((k3 v').1 ⟨h7, hne.symm⟩).2 rfl

include hM hst in
theorem add_sh (N : Set (ℤ × B)) (k : ℤ) (q : ℤ × B) : Add χ st m N (shk χ st m k q) = Add χ st m N q := by
  ext x
  exact or_congr_right ⟨fun h => SL_trans hM χ hst ⟨k, rfl⟩ h, fun h => SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) h⟩

include hM hst in
/-- the flips of the shifted lift are the shifted flips -/
theorem nxt_sh {N : Set (ℤ × B)} {p q p' q' : ℤ × B} (h : Nxt χ st m N p q) (h' : Nxt χ st m N p' q') (k : ℤ) (hk : p' = shk χ st m k p ∨ q' = shk χ st m k q) :
    p' = shk χ st m k p ∧ q' = shk χ st m k q := by
  have a1 := h.lo; have a2 := h.hi; have b1 := h'.lo; have b2 := h'.hi
  have inv : ∀ x : ℤ × B, shk χ st m k (shk χ st m (-k) x) = x := fun x => by rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
  have f1 : ∀ x : ℤ × B, (shk χ st m k x).1 = x.1 + k * LL := fun x => rfl
  have f2 : ∀ x : ℤ × B, (shk χ st m (-k) x).1 = x.1 - k * LL := fun x => by rw [sh_fst']; ring
  rcases hk with hk | hk
  · refine ⟨hk, ?_⟩
    have e1 := congrArg Prod.fst hk
    rw [f1] at e1
    rcases le_total q'.1 (q.1 + k * LL) with h7 | h7
    · rcases h.gap (shk χ st m (-k) q') (sh_pl' hM χ hst h'.pl' _) (by rw [add_sh hM χ hst]; exact h'.cl') (by rw [f2]; linarith) (by rw [f2]; linarith) with h8 | h8
      · have := congrArg Prod.fst h8; rw [f2] at this; linarith
      · rw [← h8, inv]
    · rcases h'.gap (shk χ st m k q) (sh_pl' hM χ hst h.pl' _) (by rw [add_sh hM χ hst]; exact h.cl') (by rw [f1]; linarith) (by rw [f1]; linarith) with h8 | h8
      · have := congrArg Prod.fst h8; rw [f1] at this; linarith
      · exact h8.symm
  · refine ⟨?_, hk⟩
    have e1 := congrArg Prod.fst hk
    rw [f1] at e1
    rcases le_total (p.1 + k * LL) p'.1 with h7 | h7
    · rcases h.gap (shk χ st m (-k) p') (sh_pl' hM χ hst h'.pl _) (by rw [add_sh hM χ hst]; exact h'.cl) (by rw [f2]; linarith) (by rw [f2]; linarith) with h8 | h8
      · rw [← h8, inv]
      · have := congrArg Prod.fst h8; rw [f2] at this; linarith
    · rcases h'.gap (shk χ st m k p) (sh_pl' hM χ hst h.pl _) (by rw [add_sh hM χ hst]; exact h.cl) (by rw [f1]; linarith) (by rw [f1]; linarith) with h8 | h8
      · exact h8.symm
      · have := congrArg Prod.fst h8; rw [f1] at this; linarith

include hM hst in
theorem rem_SL {b₁ : ℤ × B} (h : SL χ st m b b₁) : Rem χ st m C b₁ = Rem χ st m C b := by
  ext x
  exact and_congr_right fun _ => not_congr ⟨fun h1 => SL_trans hM χ hst h h1, fun h1 => SL_trans hM χ hst (SL_symm hM χ hst h) h1⟩

include hM hst hm in
theorem next_uniq {v v₁ v₂ : Vx B} {c₁ c₂ : Vx B → ℝ} {A₁ A₂ : Set (Vx B)} (h : WallF χ st m A A₁ v v₁ c₁) (h' : WallF χ st m A A₂ v v₂ c₂) : A₂ = A₁ := by
  obtain ⟨C, C', b, b', c₀, y, y', f, f', h⟩ := wd_of hM χ hm hst h
  obtain ⟨D, D', d, d', c₀', z, z', g, g', h'⟩ := wd_of hM χ hm hst h'
  obtain ⟨rfl, e1, rfl⟩ := fct_uniq hM χ hm hst h.fa h'.fa
  have e2 : SL χ st m b d := (vtx_iff hM χ hst h.fa h.wc.mem).1 (by rw [← h.hv, h'.hv, e1 d h'.wc.mem])
  obtain ⟨k, hk⟩ := e2
  have hR := rem_SL (C := C) hM χ hst ⟨k, hk⟩
  have h1 := h'.wc.nx
  rw [hR] at h1
  obtain ⟨-, h2⟩ := nxt_sh hM χ hst h.wc.nx h1 k (Or.inl hk)
  have h3 : D' = C' := by rw [h.wc.eq, h'.wc.eq, hR, h2, add_sh hM χ hst]
  subst h3
  have h4 : g' d.1 = f' d.1 := by
    rw [h'.el, hk, sh_fst', fct_sh hM χ hm hst h.fa, fct_sh hM χ hm hst h.fa', h.el]
  rw [fct_fac hM χ hm hst h.fa' d.1, fct_fac hM χ hm hst h'.fa' d.1, h4]

include hM hst hm in
theorem prev_uniq {v v₁ v₂ : Vx B} {c₁ c₂ : Vx B → ℝ} {A₁ A₂ : Set (Vx B)} (h : WallF χ st m A₁ A v₁ v c₁) (h' : WallF χ st m A₂ A v₂ v c₂) : A₂ = A₁ := by
  obtain ⟨C, C', b, b', c₀, y, y', f, f', h⟩ := wd_of hM χ hm hst h
  obtain ⟨D, D', d, d', c₀', z, z', g, g', h'⟩ := wd_of hM χ hm hst h'
  obtain ⟨rfl, e1, rfl⟩ := fct_uniq hM χ hm hst h.fa' h'.fa'
  obtain ⟨-, x2, x3, -, -⟩ := wc_facts hM χ hm hst h.wc
  obtain ⟨-, y2, y3, -, -⟩ := wc_facts hM χ hm hst h'.wc
  have e2 : SL χ st m b' d' := (vtx_iff hM χ hst h.fa' x2).1 (by rw [← h.hv', h'.hv', e1 d' y2])
  obtain ⟨k, hk⟩ := e2
  have hR := rem_SL (C := C') hM χ hst ⟨k, hk⟩
  rw [x3, y3] at hR
  have h1 := h'.wc.nx
  rw [hR] at h1
  obtain ⟨h2, -⟩ := nxt_sh hM χ hst h.wc.nx h1 k (Or.inr hk)
  have h3 : D = C := by rw [← add_rem χ h.wc.clu.1 h.wc.mem, ← add_rem χ h'.wc.clu.1 h'.wc.mem, hR, h2, add_sh hM χ hst]
  subst h3
  have h4 : g d.1 = f d.1 := by
    rw [← h'.el, h2, sh_fst', fct_sh hM χ hm hst h.fa, fct_sh hM χ hm hst h.fa', h.el]
  rw [fct_fac hM χ hm hst h.fa d.1, fct_fac hM χ hm hst h'.fa d.1, h4]

theorem wall_W {v v' : Vx B} {c : Vx B → ℝ} (h : WallF χ st m A A' v v' c) (w : W) : WallF χ st m (Wa cs w '' A) (Wa cs w '' A') (Wa cs w v) (Wa cs w v') fun e => c (Wa cs w⁻¹ e) := by
  obtain ⟨C, C', b, b', c₀, g, h, rfl, rfl, rfl, rfl, hc⟩ := h
  refine ⟨C, C', b, b', c₀, w * g, h, fac_W χ C w g b.1, fac_W χ C' w g b.1, by rw [Wa_cl, rho_mul], by rw [Wa_cl, rho_mul], fun e he => ?_⟩
  try dsimp only
  rw [Wa_cl, rho_mul, rho_inv]; exact hc e he

include hM hst hm in
theorem walls : WALLS cs χ st m := by
  refine ⟨fun A A' v v' c h => wall1 hM χ hm hst h, fun A hA v hv => ?_, fun A A' v v' c h w => wall_W χ h w, fun A A' v v' c C C' h h1 h2 => ?_, fun C C' b b' c₀ h => ⟨fun A hA => ?_, fun A' hA' => ?_⟩⟩
  · obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨b, hb, rfl⟩ := (hF.vec v).1 hv
    obtain ⟨⟨b', h1, -⟩, ⟨b₀, h2, -⟩⟩ := flips hM χ hm hst hF.clu hb
    obtain ⟨A₁, v₁, c₁, h3, -⟩ := next_ex hM χ hm hst hF hb h1
    obtain ⟨A₂, v₂, c₂, h4, -⟩ := prev_ex hM χ hm hst hF hb h2
    exact ⟨⟨A₁, ⟨v₁, c₁, h3⟩, fun D ⟨v', c', h5⟩ => next_uniq hM χ hm hst h3 h5⟩, ⟨A₂, ⟨v₂, c₂, h4⟩, fun D ⟨v', c', h5⟩ => prev_uniq hM χ hm hst h4 h5⟩⟩
  · obtain ⟨D, D', b, b', c₀, y, y', f, f', h⟩ := wd_of hM χ hm hst h
    obtain rfl := over_uniq hM χ hm hst ((over_iff hM χ hm hst).2 ⟨_, _, h.fa⟩) h1
    obtain rfl := over_uniq hM χ hm hst ((over_iff hM χ hm hst).2 ⟨_, _, h.fa'⟩) h2
    exact ⟨b, b', c₀, h.wc⟩
  · obtain ⟨y, f, hF⟩ := (over_iff hM χ hm hst).1 hA
    obtain ⟨y', f', h1, h2⟩ := fct_ex hM χ hm hst (wc_facts hM χ hm hst h).1 (f b.1) b.1
    obtain ⟨c, h3, -⟩ := wd_core hM χ hm hst h hF h1 h2
    exact ⟨_, _, _, c, (over_iff hM χ hm hst).2 ⟨_, _, h1⟩, h3⟩
  · obtain ⟨y', f', hF⟩ := (over_iff hM χ hm hst).1 hA'
    obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst h.clu (f' b.1) b.1
    obtain ⟨c, h3, -⟩ := wd_core hM χ hm hst h h1 hF h2.symm
    exact ⟨_, _, _, c, (over_iff hM χ hm hst).2 ⟨_, _, h1⟩, h3⟩

section Desc

variable {X : Type} {Rot : X → X → Prop} {Tb : ((B → ℂ) → X) → Prop} {K : Set (Set (ℤ × B))} {H : Set (ℤ × B) → (ℤ × B → ℂ) → X} {G : Set (Vx B) → (Vx B → ℂ) → X}

include hM hst hm in
theorem up_fct (h : A ∈ Up χ st m K) : ∃ C ∈ K, ∃ y f, Fct χ st m C y f A := by
  obtain ⟨C, hC, h⟩ := h; exact ⟨C, hC, (over_iff hM χ hm hst).1 h⟩

include hM hst hm in
theorem up_of (hC : C ∈ K) (h : Fct χ st m C y f A) : A ∈ Up χ st m K := ⟨C, hC, (over_iff hM χ hm hst).2 ⟨y, f, h⟩⟩

include hM hst hm in
theorem up_mem (h : A ∈ Up χ st m K) (hA : Fct χ st m C y f A) : C ∈ K := by
  obtain ⟨D, hD, h⟩ := h
  rwa [over_uniq hM χ hm hst ((over_iff hM χ hm hst).2 ⟨_, _, hA⟩) h]

include hM hst hm in
/-- the map of a cluster depends only on the coordinates at the lifts of the cluster -/
theorem fam_dep (hK : ∀ C ∈ K, IsCl χ st m C) (h : FamC χ st m Rot Tb K H) (hC : C ∈ K) {p p' : ℤ × B → ℂ} (hp : Lab χ st m C p) (h0 : ∀ a ∈ C, 0 < (p a).re) (he : ∀ a ∈ C, p' a = p a) : H C p' = H C p := by
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst (hK C hC)
  obtain ⟨Φ, -, h1⟩ := h.tube C hC x hx
  rw [h1 p hp h0, h1 p' (fun a ha => by rw [he a ha, he _ ((hK C hC).1.sh a ha 1), hp a ha]) (fun a ha => by rw [he a ha]; exact h0 a ha)]
  exact congrArg Φ (funext fun i => he _ (hx.1 i))

include hM hst hm in
/-- a list of the vertices of a facet comes from a list of the labels of the cluster -/
theorem enu_of (hA : Fct χ st m C y f A) {v : B → Vx B} (hv : Function.Injective v) (hr : Set.range v = A) : ∃ x, Enu χ st m C x ∧ ∀ i, v i = cl χ st m (x i) (y (x i)) := by
  choose x hx hx' using fun i => (hA.vec (v i)).1 (by rw [← hr]; exact ⟨i, rfl⟩)
  refine ⟨x, ⟨hx, fun a ha => ?_⟩, hx'⟩
  have h1 : cl χ st m a (y a) ∈ Set.range v := by rw [hr]; exact (hA.vec _).2 ⟨a, ha, rfl⟩
  obtain ⟨i, hi⟩ := h1
  refine ⟨i, (vtx_iff hM χ hst hA (hx i)).1 (by rw [← hx', hi]), fun j hj => hv ?_⟩
  rw [hi, hx' j]; exact (vtx_iff hM χ hst hA (hx j)).2 hj

theorem im_mul (z : ℂ) : (-Complex.I * z).re = z.im := by simp

include hM hst hm in
theorem desc1 (hK : ∀ C ∈ K, IsCl χ st m C) (h : FamC χ st m Rot Tb K H) : ∃ G, FamF χ st m Rot Tb (Up χ st m K) G ∧ InvF cs (Up χ st m K) G ∧ Same χ st m K H G := by
  let G : Set (Vx B) → (Vx B → ℂ) → X := fun A q =>
    if h : ∃ p : Set (ℤ × B) × (ℤ × B → B →₀ ℝ) × (ℤ → W), Fct χ st m p.1 p.2.1 p.2.2 A then H h.choose.1 (fun a => q (cl χ st m a (h.choose.2.1 a))) else H ∅ 0
  have hS : Same χ st m K H G := by
    intro C hC A y f hA p q h0 hq
    have h1 : ∃ p : Set (ℤ × B) × (ℤ × B → B →₀ ℝ) × (ℤ → W), Fct χ st m p.1 p.2.1 p.2.2 A := ⟨(C, y, f), hA⟩
    have h2 : G A q = H h1.choose.1 (fun a => q (cl χ st m a (h1.choose.2.1 a))) := dite_eq_left h1
    obtain ⟨e1, e2, -⟩ := fct_uniq hM χ hm hst hA h1.choose_spec
    rw [h2, ← e1]
    refine (fam_dep hM χ hm hst hK h hC (fun a ha => ?_) h0 fun a ha => ?_).symm
    · rw [← hq a ha, ← hq _ (hA.clu.1.sh a ha 1), vtx_sh hM χ hst hA ha]
    · rw [← e2 a ha]; exact hq a ha
  have lab : ∀ {C y f A}, Fct χ st m C y f A → ∀ q : Vx B → ℂ, Lab χ st m C fun a => q (cl χ st m a (y a)) := fun hA q a ha => by
    dsimp only; rw [vtx_sh hM χ hst hA ha]
  refine ⟨G, ⟨fun A hA v hv hr => ?_, fun A hA A' hA' v v' c hW q q' q1 q2 q3 q4 q5 => ?_⟩, fun A hA w q q' h0 hq => ?_, hS⟩
  · obtain ⟨C, hC, y, f, hF⟩ := up_fct hM χ hm hst hA
    obtain ⟨x, hx, hx'⟩ := enu_of hM χ hm hst hF hv hr
    obtain ⟨Φ, h1, h2⟩ := h.tube C hC x hx
    refine ⟨Φ, h1, fun q h0 => ?_⟩
    have h3 : ∀ a ∈ C, 0 < (q (cl χ st m a (y a))).re := fun a ha => h0 _ ((hF.vec _).2 ⟨a, ha, rfl⟩)
    rw [← hS C hC A y f hF (fun a => q (cl χ st m a (y a))) q h3 (fun a _ => rfl), h2 _ (lab hF q) h3]
    exact congrArg Φ (funext fun i => by rw [hx'])
  · obtain ⟨C, C', b, b', c₀, y, y', f, f', hD⟩ := wd_of hM χ hm hst hW
    have k1 := up_mem hM χ hm hst hA hD.fa
    have k2 := up_mem hM χ hm hst hA' hD.fa'
    have o1 := wd_oth hM χ hm hst hD.fa hD.wc.mem
    have o2 := wd_oth' hM χ hm hst hD
    rw [← hD.hv] at o1
    have w1 := wall1 hM χ hm hst hW
    have r1 : ∀ a ∈ C, 0 < (q (cl χ st m a (y a))).re := fun a ha => q3 _ ((hD.fa.vec _).2 ⟨a, ha, rfl⟩)
    have i2 : ∀ e ∈ A', 0 < (q' e).im := fun e he => by
      by_cases h7 : e = v'
      · rw [h7, q1, Complex.neg_im]; linarith
      · obtain ⟨h8, h9⟩ := (w1.2.2.2.2 e).2 ⟨he, h7⟩
        exact q5 e h8 h9
    have r2 : ∀ a ∈ C', 0 < (-Complex.I * q' (cl χ st m a (y' a))).re := fun a ha => by
      rw [im_mul]; exact i2 _ ((hD.fa'.vec _).2 ⟨a, ha, rfl⟩)
    rw [← hS C k1 A y f hD.fa (fun a => q (cl χ st m a (y a))) q r1 fun a _ => rfl,
      ← hS C' k2 A' y' f' hD.fa' (fun a => -Complex.I * q' (cl χ st m a (y' a))) (fun a => -Complex.I * q' a) r2 fun a _ => rfl]
    refine h.fit C k1 C' k2 b b' c₀ hD.wc (fun a => q (cl χ st m a (y a))) (fun a => q' (cl χ st m a (y' a))) (lab hD.fa q) (lab hD.fa' q') ?_ (fun e he => ?_) r1 ?_ fun e he => ?_
    · rw [← hD.hv, ← hD.hv']; exact q1
    · try dsimp only
      obtain ⟨h8, h9⟩ := (o1 _).2 ⟨e, he, rfl⟩
      rw [wd_y hM χ hm hst hD he, q2 _ h8 h9, hD.hc e he, ← hD.hv]
    · rw [← hD.hv]; exact q4
    · exact i2 _ ((o2 _).2 ⟨e, he, by rw [wd_y hM χ hm hst hD he]⟩).1
  · obtain ⟨C, hC, y, f, hF⟩ := up_fct hM χ hm hst hA
    have r1 : ∀ a ∈ C, 0 < (q (cl χ st m a (y a))).re := fun a ha => h0 _ ((hF.vec _).2 ⟨a, ha, rfl⟩)
    rw [← hS C hC A y f hF (fun a => q (cl χ st m a (y a))) q r1 fun a _ => rfl]
    refine (hS C hC _ _ _ (fct_W χ hF w) (fun a => q (cl χ st m a (y a))) q' r1 fun a ha => ?_).symm
    rw [← hq _ ((hF.vec _).2 ⟨a, ha, rfl⟩), Wa_cl]

include hM hst hm in
theorem qex (hA : Fct χ st m C y f A) {p : ℤ × B → ℂ} (hp : Lab χ st m C p) : ∃ q : Vx B → ℂ, ∀ a ∈ C, q (cl χ st m a (y a)) = p a :=
  vx_fun hM χ hm hst 0 hA hA.clu.1 (fun _ h => h) hp

include hM hst hm in
theorem desc2 (hK : ∀ C ∈ K, IsCl χ st m C) (h : FamF χ st m Rot Tb (Up χ st m K) G) (hI : InvF cs (Up χ st m K) G) : ∃ H, FamC χ st m Rot Tb K H ∧ Same χ st m K H G := by
  let q0 : Set (ℤ × B) → (ℤ × B → B →₀ ℝ) → (ℤ × B → ℂ) → Vx B → ℂ := fun C y p => if h : ∃ q : Vx B → ℂ, ∀ a ∈ C, q (cl χ st m a (y a)) = p a then h.choose else 0
  let H : Set (ℤ × B) → (ℤ × B → ℂ) → X := fun C p =>
    if h : ∃ p : Set (Vx B) × (ℤ × B → B →₀ ℝ) × (ℤ → W), Fct χ st m C p.2.1 p.2.2 p.1 then G h.choose.1 (q0 C h.choose.2.1 p) else G ∅ 0
  have hS : Same χ st m K H G := by
    intro C hC A y f hA p q h0 hq
    have h1 : ∃ p : Set (Vx B) × (ℤ × B → B →₀ ℝ) × (ℤ → W), Fct χ st m C p.2.1 p.2.2 p.1 := ⟨(A, y, f), hA⟩
    have h2 : H C p = G h1.choose.1 (q0 C h1.choose.2.1 p) := dite_eq_left h1
    have hB := h1.choose_spec
    have hp : Lab χ st m C p := fun a ha => by rw [← hq a ha, ← hq _ (hA.clu.1.sh a ha 1), vtx_sh hM χ hst hA ha]
    have h3 := qex hM χ hm hst hB hp
    have h4 : ∀ a ∈ C, q0 C h1.choose.2.1 p (cl χ st m a (h1.choose.2.1 a)) = p a := by
      have : q0 C h1.choose.2.1 p = h3.choose := dite_eq_left h3
      rw [this]; exact h3.choose_spec
    obtain ⟨w, e1, e2⟩ := two_fct hM χ hm hst hB hA
    rw [h2, e1]
    refine (hI _ (up_of hM χ hm hst hC hB) w _ q (fun v hv => ?_) fun v hv => ?_).symm
    · obtain ⟨a, ha, rfl⟩ := (hB.vec v).1 hv; rw [h4 a ha]; exact h0 a ha
    · obtain ⟨a, ha, rfl⟩ := (hB.vec v).1 hv; rw [h4 a ha, Wa_cl, ← e2 a ha]; exact hq a ha
  refine ⟨H, ⟨fun C hC x hx => ?_, fun C hC C' hC' b b' c₀ hW p p' hp hp' p1 p2 p3 p4 p5 => ?_⟩, hS⟩
  · obtain ⟨y, f, hA, -⟩ := fct_ex hM χ hm hst (hK C hC) 1 0
    obtain ⟨Φ, h1, h2⟩ := h.tube _ (up_of hM χ hm hst hC hA) _ (vert_inj hM χ hst hA hx) (vert_rng hM χ hst hA hx).symm
    refine ⟨Φ, h1, fun p hp h0 => ?_⟩
    obtain ⟨q, hq⟩ := qex hM χ hm hst hA hp
    rw [hS C hC _ y f hA p q h0 hq, h2 q fun v hv => ?_]
    · exact congrArg Φ (funext fun i => hq _ (hx.1 i))
    · obtain ⟨a, ha, rfl⟩ := (hA.vec v).1 hv; rw [hq a ha]; exact h0 a ha
  · obtain ⟨k1, k2, k3, -, -⟩ := wc_facts hM χ hm hst hW
    obtain ⟨y, f, hA, hf⟩ := fct_ex hM χ hm hst hW.clu 1 b.1
    obtain ⟨y', f', hA', hf'⟩ := fct_ex hM χ hm hst k1 1 b.1
    obtain ⟨c, hWF, hD⟩ := wd_core hM χ hm hst hW hA hA' (by rw [hf, hf'])
    obtain ⟨q, hq⟩ := qex hM χ hm hst hA hp
    obtain ⟨q', hq'⟩ := qex hM χ hm hst hA' hp'
    have i2 : ∀ a ∈ C', 0 < (p' a).im := fun a ha => by
      by_cases h7 : SL χ st m b' a
      · rw [lab_SL hM χ hst k1.1 hp' k2 h7, p1, Complex.neg_im]; linarith
      · exact p5 a (by rw [← k3]; exact ⟨ha, h7⟩)
    have o1 := wd_oth hM χ hm hst hA hW.mem
    have mN : ∀ e ∈ Rem χ st m C b, e ∈ C' := fun e he => by rw [← k3] at he; exact he.1
    rw [hS C hC _ y f hA p q p3 hq, hS C' hC' _ y' f' hA' (fun a => -Complex.I * p' a) (fun a => -Complex.I * q' a) (fun a ha => by rw [im_mul]; exact i2 a ha) fun a ha => by rw [hq' a ha]]
    refine h.fit _ (up_of hM χ hm hst hC hA) _ (up_of hM χ hm hst hC' hA') _ _ c hWF q q' ?_ (fun e he hne => ?_) (fun v hv => ?_) ?_ fun e he hne => ?_
    · rw [hq b hW.mem, hq' b' k2]; exact p1
    · obtain ⟨a, ha, rfl⟩ := (o1 e).1 ⟨he, hne⟩
      rw [hq a ha.1, hq b hW.mem, hD.hc a ha, ← wd_y hM χ hm hst hD ha, hq' a (mN a ha)]; exact p2 a ha
    · obtain ⟨a, ha, rfl⟩ := (hA.vec v).1 hv; rw [hq a ha]; exact p3 a ha
    · rw [hq b hW.mem]; exact p4
    · obtain ⟨a, ha, rfl⟩ := (o1 e).1 ⟨he, hne⟩
      rw [← wd_y hM χ hm hst hD ha, hq' a (mN a ha)]; exact p5 a ha

end Desc

include hM hst hm in
theorem desc : DESC cs χ st m := by
  refine fun X Rot Tb K hK => ⟨fun H h => desc1 hM χ hm hst hK h, fun G h hI => desc2 hM χ hm hst hK h hI, fun H H' G h h' C hC p hp h0 => ?_, fun H G G' h h' A hA q h0 => ?_⟩
  · obtain ⟨y, f, hA, -⟩ := fct_ex hM χ hm hst (hK C hC) 1 0
    obtain ⟨q, hq⟩ := qex hM χ hm hst hA hp
    rw [h C hC _ y f hA p q h0 hq, h' C hC _ y f hA p q h0 hq]
  · obtain ⟨C, hC, y, f, hF⟩ := up_fct hM χ hm hst hA
    have r1 : ∀ a ∈ C, 0 < (q (cl χ st m a (y a))).re := fun a ha => h0 _ ((hF.vec _).2 ⟨a, ha, rfl⟩)
    rw [← h C hC A y f hF (fun a => q (cl χ st m a (y a))) q r1 fun a _ => rfl, ← h' C hC A y f hF (fun a => q (cl χ st m a (y a))) q r1 fun a _ => rfl]

include hM hst hm in
theorem percf : PERCF cs χ st m := by
  intro F h1 h2 A hA
  obtain ⟨C, y, f, hF⟩ := fcs_ex hM χ hm hst hA
  refine percs_all hM χ hm hst {C | ∀ A, Over χ st m A C → A ∈ F} (fun s J A h => h1 s J A h) (fun C hC a ha b hb a' b' h3 h4 h5 h6 h7 h8 _ _ k1 k2 A hA => ?_) C hF.clu A ((over_iff hM χ hm hst).2 ⟨y, f, hF⟩)
  obtain ⟨y, f, hF⟩ := (over_iff hM χ hm hst).1 hA
  obtain ⟨A₁, v₁, c₁, w1, o1⟩ := next_ex hM χ hm hst hF ha h7
  obtain ⟨A₂, v₂, c₂, w2, o2⟩ := prev_ex hM χ hm hst hF hb h8
  exact h2 C y f A hF a ha b hb h3 h4 h5 h6 A₁ A₂ v₁ v₂ c₁ c₂ w1 w2 (k1 _ o1) (k2 _ o2)

section All

variable {X α : Type} [LinearOrder α] [WellFoundedLT α] {Rot : X → X → Prop} {Tb : ((B → ℂ) → X) → Prop} {o : Set (ℤ × B) → α} {K₀ : Set (Set (ℤ × B))} {H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X}

/-- a family over an initial part of the clusters that is `H₀` on `K₀` -/
structure Init (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Rot : X → X → Prop) (Tb : ((B → ℂ) → X) → Prop) (o : Set (ℤ × B) → α) (K₀ : Set (Set (ℤ × B))) (H₀ : Set (ℤ × B) → (ℤ × B → ℂ) → X)
    (P : Set (Set (ℤ × B)) × (Set (ℤ × B) → (ℤ × B → ℂ) → X)) : Prop where
  cl : ∀ C ∈ P.1, IsCl χ st m C
  low : ∀ C ∈ P.1, ∀ D, IsCl χ st m D → o D < o C → D ∈ P.1
  sub : K₀ ⊆ P.1
  bas : ∀ D ∈ K₀, P.2 D = H₀ D
  fam : FamC χ st m Rot Tb P.1 P.2

theorem fam_congr {K : Set (Set (ℤ × B))} {H H' : Set (ℤ × B) → (ℤ × B → ℂ) → X} (h : FamC χ st m Rot Tb K H) (he : ∀ C ∈ K, H' C = H C) : FamC χ st m Rot Tb K H' :=
  ⟨fun C hC x hx => by rw [he C hC]; exact h.tube C hC x hx, fun C hC C' hC' => by rw [he C hC, he C' hC']; exact h.fit C hC C' hC'⟩

theorem all_fam (hinj : ∀ C C', IsCl χ st m C → IsCl χ st m C' → o C = o C' → C = C') (hK : ∀ D ∈ K₀, IsCl χ st m D) (hfst : ∀ D ∈ K₀, ∀ C, IsCl χ st m C → C ∉ K₀ → o D < o C)
    (h0 : FamC χ st m Rot Tb K₀ H₀) (hE : EXT cs χ st m Rot Tb o K₀ H₀) : ∃ H, FamC χ st m Rot Tb {C | IsCl χ st m C} H ∧ ∀ D ∈ K₀, H D = H₀ D := by
  let S := {P : Set (Set (ℤ × B)) × (Set (ℤ × B) → (ℤ × B → ℂ) → X) // Init χ st m Rot Tb o K₀ H₀ P}
  let r : S → S → Prop := fun P Q => P.1.1 ⊆ Q.1.1 ∧ ∀ C ∈ P.1.1, Q.1.2 C = P.1.2 C
  have hbase : Init χ st m Rot Tb o K₀ H₀ (K₀, H₀) := ⟨hK, fun C hC D hD hlt => by
    by_contra h; exact lt_asymm hlt (hfst C hC D hD h), subset_rfl, fun _ _ => rfl, h0⟩
  have htr : ∀ {P Q R : S}, r P Q → r Q R → r P R := fun h1 h2 => ⟨h1.1.trans h2.1, fun C hC => (h2.2 C (h1.1 hC)).trans (h1.2 C hC)⟩
  obtain ⟨P, hP⟩ := exists_maximal_of_chains_bounded (r := r) (fun c hc => by
    by_cases hne : c.Nonempty
    · let H : Set (ℤ × B) → (ℤ × B → ℂ) → X := fun C => if h : ∃ P ∈ c, C ∈ P.1.1 then h.choose.1.2 C else H₀ C
      have hH : ∀ P ∈ c, ∀ C ∈ P.1.1, H C = P.1.2 C := fun P hP C hC => by
        have h : ∃ P ∈ c, C ∈ P.1.1 := ⟨P, hP, hC⟩
        have e : H C = h.choose.1.2 C := dite_eq_left h
        rw [e]
        obtain ⟨h1, h2⟩ := h.choose_spec
        by_cases h3 : h.choose = P
        · rw [h3]
        · rcases hc h1 hP h3 with h4 | h4
          · exact (h4.2 C h2).symm
          · exact h4.2 C hC
      have hF : ∀ P ∈ c, FamC χ st m Rot Tb P.1.1 H := fun P hP => fam_congr χ P.2.fam (hH P hP)
      have hI : Init χ st m Rot Tb o K₀ H₀ ({C | ∃ P ∈ c, C ∈ P.1.1}, H) := by
        refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
        · rintro C ⟨P, hP, hC⟩; exact P.2.cl C hC
        · rintro C ⟨P, hP, hC⟩ D hD hlt; exact ⟨P, hP, P.2.low C hC D hD hlt⟩
        · intro D hD; obtain ⟨P, hP⟩ := hne; exact ⟨P, hP, P.2.sub hD⟩
        · intro D hD; obtain ⟨P, hP⟩ := hne; exact (hH P hP D (P.2.sub hD)).trans (P.2.bas D hD)
        · rintro C ⟨P, hP, hC⟩; exact (hF P hP).tube C hC
        · rintro C ⟨P, hP, hC⟩ C' ⟨Q, hQ, hC'⟩
          by_cases h3 : P = Q
          · subst h3; exact (hF P hP).fit C hC C' hC'
          · rcases hc hP hQ h3 with h4 | h4
            · exact (hF Q hQ).fit C (h4.1 hC) C' hC'
            · exact (hF P hP).fit C hC C' (h4.1 hC')
      exact ⟨⟨_, hI⟩, fun P hP => ⟨fun C hC => ⟨P, hP, hC⟩, fun C hC => hH P hP C hC⟩⟩
    · exact ⟨⟨_, hbase⟩, fun P hP => absurd ⟨P, hP⟩ hne⟩) htr
  have hall : ∀ C, IsCl χ st m C → C ∈ P.1.1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨C, ⟨hC, hCP⟩, hmin⟩ := (InvImage.wf o (wellFounded_lt (α := α))).has_min {C | IsCl χ st m C ∧ C ∉ P.1.1} (by obtain ⟨C, h1, h2⟩ := hcon; exact ⟨C, h1, h2⟩)
    have hlow : ∀ D, IsCl χ st m D → o D < o C → D ∈ P.1.1 := fun D hD hlt => by
      by_contra h; exact hmin D ⟨hD, h⟩ hlt
    have heq : ∀ D ∈ P.1.1, o D < o C := fun D hD => by
      rcases lt_trichotomy (o D) (o C) with h | h | h
      · exact h
      · exact absurd (hinj D C (P.2.cl D hD) hC h ▸ hD) hCP
      · exact absurd (P.2.low D hD C hC h) hCP
    have hset : {D | IsCl χ st m D ∧ o D < o C} = P.1.1 := Set.ext fun D => ⟨fun h => hlow D h.1 h.2, fun h => ⟨P.2.cl D h, heq D h⟩⟩
    obtain ⟨H', h1, h2⟩ := hE C hC (fun h => hCP (P.2.sub h)) P.1.2 (by rw [hset]; exact P.2.fam) P.2.bas
    have hne : ∀ D ∈ P.1.1, D ≠ C := fun D hD e => hCP (e ▸ hD)
    have hI : Init χ st m Rot Tb o K₀ H₀ ({D | IsCl χ st m D ∧ o D ≤ o C}, H') :=
      ⟨fun D h => h.1, fun D h E hE hlt => ⟨hE, hlt.le.trans h.2⟩, fun D hD => ⟨hK D hD, (heq D (P.2.sub hD)).le⟩, fun D hD => (h2 D (hne D (P.2.sub hD))).trans (P.2.bas D hD), h1⟩
    exact hCP ((hP ⟨_, hI⟩ ⟨fun D hD => ⟨P.2.cl D hD, (heq D hD).le⟩, fun D hD => h2 D (hne D hD)⟩).1 ⟨hC, le_rfl⟩)
  exact ⟨P.1.2, by have : {C | IsCl χ st m C} = P.1.1 := Set.ext fun C => ⟨hall C, P.2.cl C⟩
                   rw [this]; exact P.2.fam, P.2.bas⟩

end All

include hM hst hm in
theorem allf : ALLF cs χ st m := by
  intro X α _ _ Rot Tb o K₀ H₀ h1 h2 h3 h4 h5
  obtain ⟨H, h6, h7⟩ := all_fam χ h1 h2 h3 h4 h5
  obtain ⟨G, g1, g2, g3⟩ := desc1 hM χ hm hst (K := {C | IsCl χ st m C}) (fun C h => h) h6
  have e : Up χ st m {C | IsCl χ st m C} = Fcs χ st m := Set.ext fun A => ⟨fun ⟨C, _, h⟩ => (over_fcs hM χ hm hst).1 ⟨C, h⟩, fun h => by
    obtain ⟨C, h⟩ := (over_fcs hM χ hm hst).2 h; exact ⟨C, h.1, h⟩⟩
  rw [e] at g1 g2
  exact ⟨H, G, h6, h7, g1, g2, g3⟩

include hM hst hm in
theorem allm : ALLM cs χ st m := by
  intro α _ _ E o H₀ h1 h2 h3 h4
  have hK : ∀ D ∈ {D | ∃ s J, D = Joint χ st m s J}, IsCl χ st m D := by
    rintro D ⟨s, J, rfl⟩; exact joint_cl hM χ hm hst s J
  obtain ⟨H, G, h5, h6, h7, h8, h9⟩ := allf hM χ hm hst _ _ _ _ o {D | ∃ s J, D = Joint χ st m s J} H₀ h1 hK h2 h3 h4
  refine ⟨G, h7, h8, fun s J A y f hA p q hp hq => ?_⟩
  rw [← h6 _ ⟨s, J, rfl⟩]
  exact h9 _ (hK _ ⟨s, J, rfl⟩) A y f hA p q hp hq

include hM hst in
theorem dn_it (k : ℕ) (x : ℤ × B) : ((dn χ st)^[k] x).1 = x.1 - (k : ℤ) * χ.order ∧ (IsPl χ x → IsPl χ ((dn χ st)^[k] x)) ∧ ∃ e : ℝ, dv χ ((dn χ st)^[k] x) = e • dv χ x := by
  induction k with
  | zero => exact ⟨by simp, fun h => h, 1, by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, e, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun h => dn_pl hM χ hst (h2 h), -e, by rw [dv_dn hM χ hst, h3, neg_smul]⟩
    change ((dn χ st)^[k] x).1 - _ = _
    rw [h1]; push_cast; ring

include hM hst in
theorem dn_inj : Function.Injective (dn χ st) := Function.LeftInverse.injective (up_dn hM χ hst)

/-- the place over the node `i` in the list of the labels of the position `k` -/
noncomputable def pp (χ : Bicolouring cs) (st : B → B) (k : ℕ) (i : B) : ℤ × B := if IsPl χ (0, i) then (0, i) else (dn χ st)^[k] (-1, i)

theorem pl_or (i : B) : IsPl χ (0, i) ∨ IsPl χ (-1, i) := by
  unfold IsPl; dsimp only
  rcases h : χ.colour i with _ | _ <;> simp

theorem pl_not {i : B} (h : IsPl χ (0, i)) : ¬ IsPl χ (-1, i) := by
  unfold IsPl at h ⊢; dsimp only at h ⊢; rw [h]; simp

include hM hst in
theorem pp_iff (k : ℕ) (y : ℤ × B) : (IsPl χ y ∧ (y.1 = 0 ∨ y.1 = -1 - (k : ℤ) * χ.order)) ↔ ∃ i, y = pp χ st k i := by
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · refine ⟨y.2, ?_⟩
      have e : y = (0, y.2) := Prod.ext h2 rfl
      unfold pp; rw [ite_eq_left (by rw [← e]; exact h1)]; exact e
    ·
      have key : ∀ (k : ℕ) (y : ℤ × B), IsPl χ y → ∃ x, IsPl χ x ∧ x.1 = y.1 + (k : ℤ) * χ.order ∧ (dn χ st)^[k] x = y := by
        intro k
        induction k with
        | zero => exact fun y hy => ⟨y, hy, by simp, rfl⟩
        | succ k ih =>
          intro y hy
          obtain ⟨x, x1, x2, x3⟩ := ih (up χ st y) (up_pl' hM χ hst hy)
          refine ⟨x, x1, ?_, by rw [Function.iterate_succ_apply', x3, dn_up hM χ hst]⟩
          rw [x2]; unfold up; push_cast; ring
      obtain ⟨x, x1, x2, x3⟩ := key k y h1
      have e : x = (-1, x.2) := Prod.ext (by rw [x2, h2]; ring) rfl
      refine ⟨x.2, ?_⟩
      unfold pp
      rw [ite_eq_right (fun h => pl_not χ h (by rw [← e]; exact x1)), ← e, x3]
  · rintro ⟨i, rfl⟩
    unfold pp
    split_ifs with h
    · exact ⟨h, Or.inl rfl⟩
    · obtain ⟨h1, h2, -⟩ := dn_it hM χ hst k (-1, i)
      exact ⟨h2 ((pl_or χ i).resolve_left h), Or.inr h1⟩

include hM hst in
theorem pp_inj (k : ℕ) : Function.Injective (pp χ st k) := by
  intro i j h
  have h0 : (0 : ℤ) ≤ (k : ℤ) * χ.order := by positivity
  have t : ∀ i, ((dn χ st)^[k] (-1, i)).1 = -1 - (k : ℤ) * χ.order := fun i => (dn_it hM χ hst k (-1, i)).1
  unfold pp at h
  split_ifs at h with h1 h2 h2
  · exact congrArg Prod.snd h
  · have := congrArg Prod.fst h; rw [t] at this; dsimp only at this; omega
  · have := congrArg Prod.fst h; rw [t] at this; dsimp only at this; omega
  · exact congrArg Prod.snd ((dn_inj hM χ hst).iterate k h)

include hM hst in
theorem pos_orb (k : ℕ) : Pos χ st m k = orb χ st m (Finset.univ.image (pp χ st k)) := by
  ext x
  constructor
  · rintro ⟨y, h1, h2, h3⟩
    obtain ⟨i, rfl⟩ := (pp_iff hM χ hst k y).1 ⟨h1, h2⟩
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), h3⟩
  · rintro ⟨y, h1, h2⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨h3, h4⟩ := (pp_iff hM χ hst k _).2 ⟨i, rfl⟩
    exact ⟨_, h3, h4, h2⟩

include hM hst hm in
theorem pos_cl {k : ℕ} (hk : k ≤ m) : IsCl χ st m (Pos χ st m k) := by
  have h0 : (0 : ℤ) ≤ (k : ℤ) * χ.order := by positivity
  have h1 : (k : ℤ) * χ.order ≤ (m : ℤ) * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  have hz : Cmp χ m (-1 - (k : ℤ) * χ.order) (Finset.univ.image (pp χ st k)) := by
    refine (Cmp_def χ).2 ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨h3, h4⟩ := (pp_iff hM χ hst k _).2 ⟨i, rfl⟩
      have hLL : LL = (m : ℤ) * χ.order + 2 := rfl
      refine ⟨h3, ?_, ?_⟩ <;> rcases h4 with h4 | h4 <;> omega
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨h3, h4⟩ := (pp_iff hM χ hst k _).2 ⟨i, rfl⟩
      obtain ⟨h5, h6⟩ := (pp_iff hM χ hst k _).2 ⟨j, rfl⟩
      by_cases he : (pp χ st k i).1 = (pp χ st k j).1
      · have := e1 hM χ (x := pp χ st k j) (y := pp χ st k i) he.symm
        rwa [ite_eq_right hne] at this
      · have t1 : (pp χ st k i).1 = -1 - (k : ℤ) * χ.order := by rcases h4 with h4 | h4 <;> rcases h6 with h6 | h6 <;> omega
        have t2 : (pp χ st k j).1 = 0 := by rcases h6 with h6 | h6 <;> omega
        have n1 : ¬ IsPl χ (0, i) := fun h => by
          have : (pp χ st k i).1 = 0 := by unfold pp; rw [ite_eq_left h]
          omega
        obtain ⟨-, -, e, h7⟩ := dn_it hM χ hst k (-1, i)
        have e1' : pp χ st k i = (dn χ st)^[k] (-1, i) := by unfold pp; rw [ite_eq_right n1]
        have h8 := bk_step hM χ (x := (-1, i)) (y := pp χ st k j) ((pl_or χ i).resolve_left n1) h5 (by rw [t2]; norm_num)
        unfold bk at h8 ⊢
        rw [e1', h7, map_smul, LinearMap.smul_apply, h8, smul_zero]
  rw [pos_orb hM χ hst]
  refine cl_of_card hM χ hm hst (orb_PC hM χ hm hst hz) (-1 - (k : ℤ) * χ.order) ?_
  rw [Wn_orb hM χ hm hst hz, Finset.card_image_of_injective _ (pp_inj hM χ hst k)]; rfl

include hM hst hm in
theorem data : DATA cs χ st m := by
  refine ⟨fun C C' hC hC' g g' s => ⟨fun h => ?_, ?_⟩, fun C hC g s => fac_step hM χ hm hst hC.1 g s, fun C _ w g s => fac_W χ C w g s, fun A C h A' => ⟨fun h' => ?_, ?_⟩, fun A C h w w' e => ?_,
    fun A => over_fcs hM χ hm hst, fun A C C' h h' => over_uniq hM χ hm hst h h', fun C y f A hA a ha a' _ => vtx_iff hM χ hst hA ha, fun k hk => pos_cl hM χ hm hst hk, ?_, ?_⟩
  · obtain ⟨y, f, h1, h2⟩ := fct_ex hM χ hm hst hC g s
    obtain ⟨y', f', h1', h2'⟩ := fct_ex hM χ hm hst hC' g' s
    rw [← h] at h1'
    obtain ⟨e1, -, e2⟩ := fct_uniq hM χ hm hst h1 h1'
    exact ⟨e1, by rw [← h2, ← h2', e2]⟩
  · rintro ⟨rfl, rfl⟩; rfl
  · obtain ⟨y, f, h⟩ := (over_iff hM χ hm hst).1 h
    obtain ⟨y', f', h'⟩ := (over_iff hM χ hm hst).1 h'
    obtain ⟨w, e, -⟩ := two_fct hM χ hm hst h h'
    exact ⟨w, e⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨y, f, h⟩ := (over_iff hM χ hm hst).1 h
    exact (over_iff hM χ hm hst).2 ⟨_, _, fct_W χ h w⟩
  · obtain ⟨y, f, h⟩ := (over_iff hM χ hm hst).1 h
    have h1 := fct_W χ h w
    rw [e] at h1
    have := congrFun (fct_uniq hM χ hm hst h1 (fct_W χ h w')).2.2 0
    exact mul_right_cancel this
  · ext x
    refine exists_congr fun y => ?_
    simp only [Nat.cast_zero, zero_mul, sub_zero, Set.mem_empty_iff_false, not_false_eq_true, and_true, and_false, or_false]
    exact and_congr_right fun _ => and_congr_left fun _ => by norm_num
  · have f1 : ∀ (k : ℤ) (x : ℤ × B), (shk χ st m k x).1 = x.1 + k * LL := fun k x => rfl
    ext x
    constructor
    · rintro ⟨y, h1, h2 | h2, h3⟩
      · exact ⟨y, h1, Or.inr (Or.inl ⟨h2, by simp⟩), h3⟩
      · refine ⟨shk χ st m 1 y, sh_pl' hM χ hst h1 1, Or.inl ?_, SL_trans hM χ hst (SL_symm hM χ hst ⟨1, rfl⟩) h3⟩
        rw [f1, h2]; unfold Lp; ring
    · rintro ⟨y, h1, h2 | ⟨h2, -⟩ | ⟨-, h2⟩, h3⟩
      · refine ⟨shk χ st m (-1) y, sh_pl' hM χ hst h1 (-1), Or.inr ?_, SL_trans hM χ hst (SL_symm hM χ hst ⟨-1, rfl⟩) h3⟩
        rw [f1, h2]; unfold Lp; ring
      · exact ⟨y, h1, Or.inl h2, h3⟩
      · exact absurd h2 (by simp)

end A

theorem unitProof_TUBE : UNIT_TUBE := by
  intro B W _ _ _ _ M cs hM χ m hm st hst
  exact ⟨data hM χ hm hst, walls hM χ hm hst, desc hM χ hm hst, percf hM χ hm hst, allf hM χ hm hst, allm hM χ hm hst⟩

end TUBE

end
