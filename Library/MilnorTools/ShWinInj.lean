/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OverUniq
public import Library.MilnorTools.RootDescend

@[expose] public section

/-!
# The star of a vertex of the parking complex is the join of the complexes of the components

HAND PROOF. `W` is irreducible and `m ≥ 1`. The sets `P_c` are the components of the diagram without the node `i`, with the groups `W_c`. `v_i` is the vertex of the label `-α_i`. Each part of the theorem carries a structure of the `W_c` to the star of `g v_i`.
(1) Labels (`labels`). A label of `W_c` is a coloured root, and it is a label of `W` too. The two places of the label in the first window define a map `κ_c` of places, extended by the shift by a period (`rl_ex`, `rl_un`). The vector of the label in `W` is the vector in `W_c` plus a multiple `τ` of the weight `ω_i` (`win_lv`), and the numbers `⟨d, l⟩` of two labels of one
component do not change (`win_bk`). The map keeps and detects compatibility (`kap_cp`). Labels of two components are compatible (`kap_cr`). The labels compatible with `-α_i` are exactly those in the images (`kap_sur`). For two labels that are not compatible the order of the times is the same (`kap_mono`): in the first window the time of a positive root of the colour `k` is in the block
number `k` of length `h`, and inside a block the signs of the numbers `⟨d, l⟩` decide.
(2) Clusters (`clusters`). By (1) the images of a family of clusters, with the label of `v_i`, are a cluster (`cs_cl`), and each cluster with this label is of this form (`cs_part`). The clusters of two times correspond (`cs_Pg`).
(3) Facets (`facets`). The vectors `g(y + τ ω_i)` satisfy the conditions of a facet, because the elements of the parabolic subgroup without `i` are the products of elements of the `W_c` (`star_fct`). A facet that contains `g v_i` differs from such a facet by an element that fixes `ω_i`, so it is one too (`star_sur`). `star_iff` says which vertices are in it.
(4) Walls (`walls`). The next flip in `W_c` is the next flip in `W` (`nxt_kap`), because the times have the same order. The projection along `ω_i` to one component (`prj`) carries the relation of the wall in `W` to the relation in `W_c`, and to `0` for the other components. With a dual functional (`dual_ex`) this gives equal coefficients, and `0` at the other components (`wall_fwd`).
The next facet at a vertex is unique (`wallF_uniq`), so each wall is found.
(5) `rot`: the rotation by `-h` steps carries facets and walls to facets and walls, and a power of it carries each vertex to a vertex `g v_j`. `unitProof_LINKM` collects (1) to (5).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the place of the vertex `v_i`: `(0, i)` for a node of the colour `0` (`false`), `(-1, i)` for a node of the colour `1` (`true`). In both cases the label of the place in the list of the coloured roots is `-α_i`. -/
def va (χ : Bicolouring cs) (i : B) : ℤ × B := if χ.colour i then (-1, i) else (0, i)

/-- the vertex `g v_i = [va i; g ω_i]`; its stabiliser in `W` is `g W_(I - i) g⁻¹` -/
noncomputable def vt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (g : W) : Vx B :=
  cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs g (TWM.fundW M i))

variable {r : ℕ} {P : Fin r → Set B}

/-- the map on pairs `(place, vector)` of the component `W_c`: `(x', y') ↦ (κ x', g (y' + τ(x') ω_i))`. So the orthogonal projection of `g⁻¹ y` along `ω_i` is `y'`. -/
noncomputable def pm (cs : CoxeterSystem M W) (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (g : W) (c : Fin r) (q : (ℤ × P c) × (P c →₀ ℝ)) : (ℤ × B) × (B →₀ ℝ) :=
  (κ c q.1, F16.CoxeterSystem.geometricRepresentation cs g (em (P c) q.2 + τ c q.1 • TWM.fundW M i))

/-- **the vertex map** `φ_c`: a vertex `[x'; y']` of the complex of `W_c` goes to `[κ x'; g (y' + τ(x') ω_i)]` -/
noncomputable def ph (cs : CoxeterSystem M W) (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (g : W) (c : Fin r) (v : Vx (P c)) : Vx B := pm cs i κ τ g c '' v

/-- **the facet at `g v_i` of a family of facets of the components**: `g v_i` and the images of the vertices of all `F c` -/
noncomputable def Star (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (g : W) (F : ∀ c, Set (Vx (P c))) : Set (Vx B) :=
  insert (vt χ st m i g) {v | ∃ c, ∃ e ∈ F c, v = ph cs i κ τ g c e}

/-- the cluster at `v_i` of a family of clusters of the components -/
def CStar (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (C' : ∀ c, Set (ℤ × P c)) : Set (ℤ × B) :=
  {x | SL χ st m (va χ i) x ∨ ∃ c, ∃ x' ∈ C' c, x = κ c x'}

/-- the cluster of the places at the time `s` and of the places at the time `s + 1 + p h`; it is the cluster of the times `s` and `s - 1 - (m - p) h`, so `Pg 0 p = TUBE.Pos (m - p)`. The facet over `Pg 0 p` with the group element `1` in the
window `[0, L - 1]` is `{[(0,j); ω_j]} ∪ {[(1 + p h, k or k*); (-1)^p ω_k]}`; for `m = 2p` it is the real facet `O`. -/
def Pg (χ : Bicolouring cs) (st : B → B) (m : ℕ) (s : ℤ) (p : ℕ) : Set (ℤ × B) := {x | ∃ y, IsPl χ y ∧ (y.1 = s ∨ y.1 = s + 1 + (p : ℤ) * χ.order) ∧ SL χ st m y x}

/-- `u_c` are the parts of `w ∈ W_(I - i)` in the components -/
def Pts (cs : CoxeterSystem M W) (w : W) (u : ∀ c, F13.parabolic cs (P c)) : Prop :=
  ∀ c x, F16.CoxeterSystem.geometricRepresentation cs w (em (P c) x) = em (P c) (F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (u c) x)

end Defs

section Stmt

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B)
  {r : ℕ} (P : Fin r → Set B) (s' : ∀ c, P c → P c) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

/-- **THE LABELS** (Lemma 1.2 (a) to (d)). `κ_c` carries the places of `W_c` to places of `W`, lifts to lifts; -/
structure LABELS : Prop where
  pl : ∀ c x, IsPl (pchi χ (P c)) x → IsPl χ (κ c x)
  sh : ∀ c x, IsPl (pchi χ (P c)) x → ∀ k, κ c (shk (pchi χ (P c)) (s' c) m k x) = shk χ st m k (κ c x)
  /-- different labels go to different labels, also those of two components -/
  inj : ∀ c x z, IsPl (pchi χ (P c)) x → IsPl (pchi χ (P c)) z → SL χ st m (κ c x) (κ c z) → SL (pchi χ (P c)) (s' c) m x z
  dis : ∀ c d x z, c ≠ d → IsPl (pchi χ (P c)) x → IsPl (pchi χ (P d)) z → ¬ SL χ st m (κ c x) (κ d z)
  /-- among the places that are not lifts of the label of `v_i`, the images are those that are compatible with that label; the clause is silent on the lifts of the label of `v_i` itself -/
  sur : ∀ x, IsPl χ x → ¬ SL χ st m (va χ i) x → (Cp χ st m (va χ i) x ↔ ∃ c z, IsPl (pchi χ (P c)) z ∧ x = κ c z)
  /-- compatibility is the same; labels of two components are compatible -/
  cp : ∀ c x z, IsPl (pchi χ (P c)) x → IsPl (pchi χ (P c)) z → (Cp χ st m (κ c x) (κ c z) ↔ Cp (pchi χ (P c)) (s' c) m x z)
  cr : ∀ c d x z, c ≠ d → IsPl (pchi χ (P c)) x → IsPl (pchi χ (P d)) z → Cp χ st m (κ c x) (κ d z)
  /-- the blocks of times are kept, and the places `(0, k)`, `(1, k)`, `(-1, k)` and their shifts by `p h`, `p ≤ m`: the time `0`, the times `j h_c + 1, ..., (j + 1) h_c`, `j < m`, and the time `L_c - 1 = m h_c + 1` -/
  b0 : ∀ c (k : P c), χ.colour k = false → ∀ p ≤ m, κ c ((up (pchi χ (P c)) (s' c))^[p] (0, k)) = (up χ st)^[p] (0, k.1)
  b1 : ∀ c (k : P c), χ.colour k = true → κ c (-1, k) = (-1, k.1) ∧ ∀ p ≤ m, κ c ((up (pchi χ (P c)) (s' c))^[p] (1, k)) = (up χ st)^[p] (1, k.1)
  bl : ∀ c x, IsPl (pchi χ (P c)) x → ∀ j : ℕ, j < m → (j : ℤ) * (pchi χ (P c)).order < x.1 → x.1 ≤ ((j : ℤ) + 1) * (pchi χ (P c)).order → (j : ℤ) * χ.order < (κ c x).1 ∧ (κ c x).1 ≤ ((j : ℤ) + 1) * χ.order
  /-- the order of the times is kept for labels that are not compatible -/
  mono : ∀ c x z, IsPl (pchi χ (P c)) x → IsPl (pchi χ (P c)) z → ¬ Cp (pchi χ (P c)) (s' c) m x z → (x.1 < z.1 ↔ (κ c x).1 < (κ c z).1)
  /-- in the window `[0, L_c - 1]`: `l'` is the projection of `l` along `ω_i`, and the numbers `⟨d_x, l_z⟩` are the same -/
  lv : ∀ c x, IsPl (pchi χ (P c)) x → 0 ≤ x.1 → x.1 ≤ Lp (pchi χ (P c)) m - 1 → 0 ≤ (κ c x).1 ∧ (κ c x).1 ≤ Lp χ m - 1 ∧ lv χ (κ c x) = em (P c) (lv (pchi χ (P c)) x) + τ c x • TWM.fundW M i
  tw : ∀ c x, IsPl (pchi χ (P c)) x → ∀ k : ℤ, τ c (shk (pchi χ (P c)) (s' c) m k x) • TWM.fundW M i = sgv ((m : ℤ) * k) (τ c x • TWM.fundW M i)
  bk : ∀ c x z, IsPl (pchi χ (P c)) x → IsPl (pchi χ (P c)) z → 0 ≤ x.1 → x.1 ≤ Lp (pchi χ (P c)) m - 1 → 0 ≤ z.1 → z.1 ≤ Lp (pchi χ (P c)) m - 1 → bk χ (κ c x) (κ c z) = bk (pchi χ (P c)) x z

/-- **THE CLUSTERS**: the `m`-clusters that contain the label of `v_i` correspond one to one to the families of `m`-clusters of the components; the clusters `Pg s p`, `s` the time of `v_i`, correspond to each other -/
def CLUSTERS : Prop :=
  Set.BijOn (CStar χ st m i κ) {C' | ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)} {C | IsCl χ st m C ∧ va χ i ∈ C} ∧
  ∀ p ≤ m, CStar χ st m i κ (fun c => Pg (pchi χ (P c)) (s' c) m (va χ i).1 p) = Pg χ st m (va χ i).1 p

/-- **THE FACETS** (Lemma 1.2 (f)): for each `g` the facets that contain `g v_i` correspond one to one to the families of facets of the components; `φ_c v` is in the facet of `F` if and only if `v` is in `F c`, and it is not `g v_i` (that `φ_c` is one to one follows by hand from `sh`, `inj` and `tw`); the group element; the group `W_(I - i)` -/
def FACETS : Prop := ∀ g : W,
  Set.BijOn (Star χ st m i κ τ g) {F | ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m} {A | A ∈ Fcs χ st m ∧ vt χ st m i g ∈ A} ∧
  (∀ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → (∀ c, ∀ v ∈ Vtx (pchi χ (P c)) (s' c) m, ph cs i κ τ g c v ∈ Star χ st m i κ τ g F ↔ v ∈ F c) ∧ ∀ c, ∀ v ∈ F c, ph cs i κ τ g c v ≠ vt χ st m i g) ∧
  ∀ w u, w ∈ F16.parabolic cs {j | j ≠ i} → Pts cs w u →
    (∀ C', (∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) → Star χ st m i κ τ g (fun c => fac (pchi χ (P c)) (s' c) m (C' c) (u c) 0) = fac χ st m (CStar χ st m i κ C') (g * w) 0) ∧
    ∀ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → Star χ st m i κ τ (g * w) F = Star χ st m i κ τ g fun c => Wa (pcs cs (P c)) (u c) '' F c

open Classical in
/-- **THE WALLS** (Lemma 1.2 (e)): the walls of the facet at a vertex that is not `g v_i` are the walls of the facets of the components, next to next, with the same coefficients; the coefficients at the vertices of the other components are `0` -/
def WALLS : Prop := ∀ (g : W) F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) →
  (∀ c G v v' q, WallF (pchi χ (P c)) (s' c) m (F c) G v v' q →
    ∃ q', WallF χ st m (Star χ st m i κ τ g F) (Star χ st m i κ τ g (Function.update F c G)) (ph cs i κ τ g c v) (ph cs i κ τ g c v') q' ∧
      (∀ e ∈ F c, e ≠ v → q' (ph cs i κ τ g c e) = q e) ∧ ∀ d, d ≠ c → ∀ e ∈ F d, q' (ph cs i κ τ g d e) = 0) ∧
  ∀ A' b b' q', WallF χ st m (Star χ st m i κ τ g F) A' b b' q' → b ≠ vt χ st m i g →
    ∃ c G v v', WallF (pchi χ (P c)) (s' c) m (F c) G v v' (fun e => q' (ph cs i κ τ g c e)) ∧ A' = Star χ st m i κ τ g (Function.update F c G) ∧ b = ph cs i κ τ g c v ∧ b' = ph cs i κ τ g c v' ∧
      ∀ d, d ≠ c → ∀ e ∈ F d, q' (ph cs i κ τ g d e) = 0

/-- **EVERY VERTEX**: `R : [x; y] ↦ [x[-1]; -y]` carries facets to facets and walls to walls, with the same coefficients, and each vertex is `R^n (g v_j)`, `j` a node. So the star of each vertex is known, by hand: for this vertex the subgroup is `W_(I - j)`. -/
def ROT : Prop :=
  (∀ v ∈ Vtx χ st m, ∃ (n : ℕ) (j : B) (g : W), v = (Rm χ st)^[n] (vt χ st m j g)) ∧
  ∀ A A' v v' q, WallF χ st m A A' v v' q → ∃ q', WallF χ st m (Rm χ st '' A) (Rm χ st '' A') (Rm χ st v) (Rm χ st v') q' ∧ ∀ e ∈ A, e ≠ v → q' (Rm χ st e) = q e

end Stmt

def UNIT_LINKM : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m →
    ∀ st : B → B, (∀ j, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot j) = -simpleRoot (st j)) →
      ROT cs χ st m ∧
      ∀ (i : B) (r : ℕ) (P : Fin r → Set B), Comps M {i} P → ∀ s' : ∀ c, P c → P c,
        (∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) →
        ∃ κ τ, LABELS cs χ st m i P s' κ τ ∧ CLUSTERS cs χ st m i P s' κ ∧ FACETS cs χ st m i P s' κ τ ∧ WALLS cs χ st m i P s' κ τ

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM χ in
theorem ip_om (i j : B) : ip M (simpleRoot j) (ω i) = if j = i then 1 else 0 := by
  rw [ip_gf, show ω i = _ from fund_eq QQ (χ := χ) rfl (m := 1) le_rfl i]
  have h := FUSSRAY.bf_om QQ j i
  rw [show F16.CoxeterMatrix.geometricForm M (simpleRoot j) (FUSSRAY.om QQ i) = if j = i then 1 / 2 else 0 from h]
  split_ifs <;> norm_num

theorem ext_ip (cs : CoxeterSystem M W) {u v : V} (h : ∀ j, ip M (simpleRoot j) u = ip M (simpleRoot j) v) : u = v :=
  F59.BaseApi.eq_of_form_simpleRoot cs fun j => by have := h j; rw [ip_gf, ip_gf] at this; linarith

/-- `c_K λ(x) - c_J λ(x) = x` -/
theorem lam_diff (x : V) : ρ cs (χ.prod false) (TWU.lamV χ x) - ρ cs (χ.prod true) (TWU.lamV χ x) = x := by
  ext j
  rw [Finsupp.sub_apply, F59.OppAux.prod_coeff, F59.OppAux.prod_coeff, FUSSLINK.lam_at]
  unfold TWU.epsCol
  rcases h : χ.colour j <;> simp <;> ring

theorem ck_gg (v : V) : ρ cs (χ.prod false) (ρ cs gg v) = ρ cs (χ.prod true) v := by rw [rho_mul, col_sq]

include hM hm in
/-- the root of a label: `c_K d_x = ε(a) a` -/
theorem dv_lab {a : V × ℕ} {x : ℤ × B} (h : PlOf χ m a x) : ρ cs (χ.prod false) (dv χ x) = eps χ m a • a.1 := by
  rw [dl hM χ h.1, map_sub, ck_gg, h.2.2, map_smul, map_smul, ← smul_sub]
  congr 1; exact lam_diff χ a.1

theorem ip_x_om (hM : IsIrreducible M) (χ : Bicolouring cs) (x : V) (i : B) : ip M x (ω i) = x i := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, LinearMap.add_apply, hu, hv, Finsupp.add_apply]
  | single j r =>
    have : (Finsupp.single j r : V) = r • simpleRoot j := by simp [simpleRoot]
    rw [this, map_smul, LinearMap.smul_apply, ip_om hM χ, Finsupp.smul_apply]
    simp [simpleRoot, Finsupp.single_apply]

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P)

include hP in
theorem ni (c : Fin r) : i ∉ P c := hP.off (Finset.mem_singleton_self i)

include hM hP in
theorem tt_om (c : Fin r) (x : P c →₀ ℝ) : tt χ (P c) x = ip M (simpleRoot i) (tt χ (P c) x) • ω i := by
  refine ext_ip cs fun j => ?_
  rw [map_smul, ip_om hM χ, smul_eq_mul]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero, ip_gf, FUSSLINK.tt_orth χ hP c x (by simpa using h), mul_zero]

theorem eps_lft (K : Set B) (a : (K →₀ ℝ) × ℕ) : eps χ m (lft K a) = eps (pchi χ K) m a := by
  have : (∃ j, χ.colour j = true ∧ em K a.1 = -simpleRoot j) ↔ ∃ j, (pchi χ K).colour j = true ∧ a.1 = -simpleRoot j := by
    constructor
    · rintro ⟨j, hj, h⟩
      obtain ⟨k, rfl, hk⟩ := (F49.ProdApiAuxBlock.mapDomain_eq_neg_simpleRoot_iff Subtype.val_injective a.1 j).1 h
      exact ⟨k, hj, hk⟩
    · rintro ⟨j, hj, h⟩; exact ⟨j.1, hj, by rw [h, FUSSLINK.em_neg, FUSSLINK.em_simple]⟩
  unfold eps
  by_cases h : ∃ j, (pchi χ K).colour j = true ∧ a.1 = -simpleRoot j
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg fun h' => h (this.1 h')]

/-- the correction number of a label of the component -/
noncomputable def t0 (χ : Bicolouring cs) (m : ℕ) (i : B) (K : Set B) (a : (K →₀ ℝ) × ℕ) : ℝ := eps χ m (lft K a) * ip M (simpleRoot i) (tt χ K a.1)

include hM hP in
theorem win_lv (c : Fin r) {a : (P c →₀ ℝ) × ℕ} {z' : ℤ × P c} {z : ℤ × B} (h' : PlOf (pchi χ (P c)) m a z') (h : PlOf χ m (lft (P c) a) z) :
    lv χ z = em (P c) (lv (pchi χ (P c)) z') + t0 χ m i (P c) a • ω i := by
  rw [h.2.2, h'.2.2, FUSSLINK.em_smul, ← eps_lft χ (P c) a]
  unfold t0 P1OF.lamL
  rw [FUSSLINK.lam_em, smul_add, mul_smul, ← tt_om hM χ hP]

/-- `c_K` on the vector of a label -/
theorem ck_lam_em (K : Set B) (x : K →₀ ℝ) : ρ cs (χ.prod false) (TWU.lamV χ (em K x)) = em K (ρ (pcs cs K) ((pchi χ K).prod false) (TWU.lamV (pchi χ K) x)) + tt χ K x := by
  rw [← sub_eq_iff_eq_add]
  have e : tt χ K x = TWU.lamV χ (em K x) - em K (TWU.lamV (pchi χ K) x) := rfl
  ext j
  rw [e, Finsupp.sub_apply, F59.OppAux.prod_coeff, FUSSLINK.lam_at, Finsupp.sub_apply]
  by_cases hj : j ∈ K
  · rw [show ∀ y, em K y j = y ⟨j, hj⟩ from fun y => FUSSLINK.em_at y ⟨j, hj⟩, show ∀ y, em K y j = y ⟨j, hj⟩ from fun y => FUSSLINK.em_at y ⟨j, hj⟩,
      show ∀ y, em K y j = y ⟨j, hj⟩ from fun y => FUSSLINK.em_at y ⟨j, hj⟩, F59.OppAux.prod_coeff, FUSSLINK.lam_at]
    change _ - (if χ.colour j = false then 2 * (x ⟨j, hj⟩ * TWU.epsCol χ j / 2) else 0) - _ = _ - (if χ.colour j = false then 2 * (x ⟨j, hj⟩ * TWU.epsCol χ j / 2) else 0)
    ring
  · rw [FUSSLINK.em_off _ hj, FUSSLINK.em_off _ hj, FUSSLINK.em_off _ hj]; simp

theorem ip_em (K : Set B) (x y : K →₀ ℝ) : ip M (em K x) (em K y) = ip (F13.restrictMatrix M K) x y := by rw [ip_gf, ip_gf, FUSSLINK.em_form]

include hM hm hP in
/-- the numbers `⟨d_x, l_z⟩` in the window -/
theorem win_bk (c : Fin r) {a b : (P c →₀ ℝ) × ℕ} {z' w' : ℤ × P c} {z w : ℤ × B} (h' : PlOf (pchi χ (P c)) m a z') (h : PlOf χ m (lft (P c) a) z)
    (k' : PlOf (pchi χ (P c)) m b w') (k : PlOf χ m (lft (P c) b) w) : bk χ z w = bk (pchi χ (P c)) z' w' := by
  unfold bk
  rw [← ip_rho cs (χ.prod false), dv_lab hM χ hm h, k.2.2, ← ip_rho (pcs cs (P c)) ((pchi χ (P c)).prod false), dv_lab (hP.irr c) (pchi χ (P c)) hm h', k'.2.2, eps_lft, eps_lft]
  unfold P1OF.lamL
  dsimp only [lft]
  rw [map_smul, map_smul, ck_lam_em, tt_om hM χ hP]
  simp only [map_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  rw [ip_x_om hM χ, FUSSLINK.em_off _ (ni hP c), ip_em]; ring

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem neg_np (i : B) : -simpleRoot i ∉ positiveRoots cs := HXP1L43AAux.neg_not_positive cs i

theorem lab_or {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) : (a.1 ∈ positiveRoots cs ∧ 1 ≤ a.2 ∧ a.2 ≤ m) ∨ ∃ j, a = (-simpleRoot j, 1) := by
  obtain ⟨h1, h2, h3⟩ := (HXP1L43AAux.label_iff cs m a).1 ha
  by_cases hp : a.1 ∈ positiveRoots cs
  · exact Or.inl ⟨hp, h2⟩
  · rcases (F16.mem_aPos cs a.1).1 h1 with h | ⟨j, hj⟩
    · exact absurd h hp
    · exact Or.inr ⟨j, Prod.ext hj (h3.resolve_left hp)⟩

theorem sr_neg {i j : B} (h : (-simpleRoot i : V) = -simpleRoot j) : i = j := F59.OppAux.simpleRoot_inj (neg_injective h)

/-- the time of a negative simple root -/
theorem tm_neg {j : B} {x : ℤ × B} (h : PlOf χ m (-simpleRoot j, 1) x) : x.1 = if χ.colour j then (m : ℤ) * χ.order + 1 else 0 := by
  rw [h.2.1]; unfold P1OF.pos
  cases hc : χ.colour j
  · rw [if_pos ⟨j, hc, rfl⟩]; simp
  · rw [if_neg, if_pos ⟨j, hc, rfl⟩]
    · simp
    · rintro ⟨i, hi, h⟩; rw [sr_neg h] at hc; rw [hi] at hc; exact Bool.false_ne_true hc

include hM in
/-- the time of a positive root of the colour `k` is in the block `k - 1` -/
theorem tm_pos {a : V × ℕ} {x : ℤ × B} (hp : a.1 ∈ positiveRoots cs) (h1 : 1 ≤ a.2) (h : PlOf χ m a x) : ((a.2 : ℤ) - 1) * χ.order < x.1 ∧ x.1 ≤ (a.2 : ℤ) * χ.order := by
  have hn : ∀ i, a.1 ≠ -simpleRoot i := fun i e => neg_np i (e ▸ hp)
  rw [h.2.1]; unfold P1OF.pos
  rw [if_neg (fun ⟨i, _, e⟩ => hn i e), if_neg (fun ⟨i, _, e⟩ => hn i e), FUSSRAY.slice_eq QQ (χ := χ) rfl hp]
  obtain ⟨h2, h3, -⟩ := P1MK.slc_spec QQ (b := a.1) hp true
  rw [FUSSRAY.hh_order QQ (χ := χ) rfl] at h3
  push_cast [Nat.cast_sub h1]
  constructor <;> nlinarith [(Int.ofNat_le.2 h2 : ((1 : ℕ) : ℤ) ≤ _), (Int.ofNat_le.2 h3 : _ ≤ ((χ.order : ℕ) : ℤ))]

include hM hst in
theorem up_it (p : ℕ) (x : ℤ × B) : ((up χ st)^[p] x).1 = x.1 + p * χ.order ∧ (IsPl χ x → IsPl χ ((up χ st)^[p] x)) ∧ ((dv χ ((up χ st)^[p] x) = dv χ x) ∨ dv χ ((up χ st)^[p] x) = -dv χ x) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨?_, fun h => up_pl' hM χ hst (ih.2.1 h), ?_⟩
    · change ((up χ st)^[p] x).1 + (χ.order : ℤ) = _; rw [ih.1]; push_cast; ring
    · rw [dv_up hM χ hst]
      rcases ih.2.2 with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)

theorem dv0 (k : B) : dv χ (0, k) = simpleRoot k := by unfold dv Fw; simp

theorem dv1 (k : B) : dv χ (1, k) = ρ cs (χ.prod false) (simpleRoot k) := by unfold dv Fw; simp

theorem ck_false {k : B} (h : χ.colour k = false) : ρ cs (χ.prod false) (simpleRoot k) = -simpleRoot k := by
  exact F59.OppAux.prod_simpleRoot_same χ h

include hM hm in
/-- a label with `c_K d_x = ± α_k` -/
theorem lab_pm {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) {x : ℤ × B} (h : PlOf χ m a x) {k : B} (hd : ρ cs (χ.prod false) (dv χ x) = simpleRoot k ∨ ρ cs (χ.prod false) (dv χ x) = -simpleRoot k) :
    (a.1 = simpleRoot k ∧ 1 ≤ a.2 ∧ a.2 ≤ m ∧ ((a.2 : ℤ) - 1) * χ.order < x.1 ∧ x.1 ≤ (a.2 : ℤ) * χ.order) ∨ (a = (-simpleRoot k, 1) ∧ x.1 = if χ.colour k then (m : ℤ) * χ.order + 1 else 0) := by
  have h1 : a.1 = simpleRoot k ∨ a.1 = -simpleRoot k := by
    rw [dv_lab hM χ hm h] at hd
    have he : eps χ m a = 1 ∨ eps χ m a = -1 := by unfold eps; split_ifs <;> exact neg_one_pow_eq_or ℝ _
    rcases he with e | e <;> rw [e] at hd
    · simpa using hd
    · rcases hd with hd | hd
      · right; rw [← hd]; simp
      · left; simpa using hd
  rcases lab_or ha with ⟨h2, h3, h4⟩ | ⟨j, rfl⟩
  · rcases h1 with h1 | h1
    · exact Or.inl ⟨h1, h3, h4, tm_pos hM χ h2 h3 h⟩
    · exact absurd (h1 ▸ h2) (neg_np k)
  · rcases h1 with h1 | h1
    · exfalso
      have := DFunLike.congr_fun h1 k
      by_cases hj : j = k
      · subst hj; simp [simpleRoot] at this; norm_num at this
      · simp [simpleRoot, Finsupp.single_apply, hj] at this
    · obtain rfl := sr_neg h1
      exact Or.inr ⟨rfl, tm_neg χ h⟩

include hM hm hst in
/-- the label of `(1 + p h, k)` -/
theorem spec1 {k : B} (hk : χ.colour k = true) {p : ℕ} (hp : p ≤ m) {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) (h : PlOf χ m a ((up χ st)^[p] (1, k))) :
    a = if p = m then (-simpleRoot k, 1) else (simpleRoot k, p + 1) := by
  obtain ⟨u1, -, u3⟩ := up_it hM χ hst p (1, k)
  have h2 := PERC.two_h hM χ
  have hd : ρ cs (χ.prod false) (dv χ ((up χ st)^[p] (1, k))) = simpleRoot k ∨ ρ cs (χ.prod false) (dv χ ((up χ st)^[p] (1, k))) = -simpleRoot k := by
    rcases u3 with e | e <;> rw [e, dv1]
    · left; rw [col_sq]
    · right; rw [map_neg, col_sq]
  rcases lab_pm hM χ hm ha h hd with ⟨e, h3, h4, h5, h6⟩ | ⟨e, h3⟩
  · rw [u1] at h5 h6; dsimp only at h5 h6
    have k1 : p < a.2 := by by_contra hc; have : ((a.2 : ℕ) : ℤ) ≤ p := by exact_mod_cast not_lt.1 hc
                            nlinarith
    have k2 : a.2 ≤ p + 1 := by by_contra hc; have : (p : ℤ) + 2 ≤ ((a.2 : ℕ) : ℤ) := by exact_mod_cast not_le.1 hc
                                nlinarith
    rw [if_neg (by omega)]; exact Prod.ext e (by dsimp only; omega)
  · rw [u1, hk, if_pos rfl] at h3; dsimp only at h3
    have : p = m := by
      have : ((p : ℤ) - m) * χ.order = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> omega
    rw [if_pos this, e]

include hM hm hst in
/-- the label of `(p h, k)` -/
theorem spec0 {k : B} (hk : χ.colour k = false) {p : ℕ} (hp : p ≤ m) {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) (h : PlOf χ m a ((up χ st)^[p] (0, k))) :
    a = if p = 0 then (-simpleRoot k, 1) else (simpleRoot k, p) := by
  obtain ⟨u1, -, u3⟩ := up_it hM χ hst p (0, k)
  have h2 := PERC.two_h hM χ
  have hd : ρ cs (χ.prod false) (dv χ ((up χ st)^[p] (0, k))) = simpleRoot k ∨ ρ cs (χ.prod false) (dv χ ((up χ st)^[p] (0, k))) = -simpleRoot k := by
    rcases u3 with e | e <;> rw [e, dv0]
    · right; rw [ck_false χ hk]
    · left; rw [map_neg, ck_false χ hk, neg_neg]
  rcases lab_pm hM χ hm ha h hd with ⟨e, h3, h4, h5, h6⟩ | ⟨e, h3⟩
  · rw [u1] at h5 h6; dsimp only at h5 h6
    have k1 : p ≤ a.2 := by by_contra hc; have : ((a.2 : ℕ) : ℤ) + 1 ≤ p := by exact_mod_cast not_le.1 hc
                            nlinarith
    have k2 : a.2 ≤ p := by by_contra hc; have : (p : ℤ) + 1 ≤ ((a.2 : ℕ) : ℤ) := by exact_mod_cast not_le.1 hc
                            nlinarith
    rw [if_neg (by omega)]; exact Prod.ext e (by dsimp only; omega)
  · rw [u1, hk, if_neg (by decide)] at h3; dsimp only at h3
    have : p = 0 := by
      have : (p : ℤ) * χ.order = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> omega
    rw [if_pos this, e]

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm in
theorem plof_ex {a : V × ℕ} (ha : a ∈ FUSS.labelsM cs m) : ∃ x, PlOf χ m a x := by
  obtain ⟨x, h⟩ := lab_ex hM χ hm ha
  exact ⟨x, (lab_pc hM χ hm ((P1MK.mem_labels QQ m hm).1 ha) h).1⟩

include hM hst in
theorem cp_SL {x y x' y' : ℤ × B} (h : SL χ st m x x') (h' : SL χ st m y y') : Cp χ st m x y ↔ Cp χ st m x' y' :=
  ⟨fun H a b ha hb => H a b (SL_trans hM χ hst h ha) (SL_trans hM χ hst h' hb),
    fun H a b ha hb => H a b (SL_trans hM χ hst (SL_symm hM χ hst h) ha) (SL_trans hM χ hst (SL_symm hM χ hst h') hb)⟩

include hM hst in
/-- a label is not compatible with itself -/
theorem cp_self {x y : ℤ × B} (h : SL χ st m x y) : ¬ Cp χ st m x y := fun H => by
  have h1 := (cp_SL hM χ hst (SL_refl χ x) (SL_symm hM χ hst h)).1 H x x (SL_refl χ x) (SL_refl χ x) (by omega) (by have := L_pos hM χ (m := m); omega)
  rw [e1 hM χ rfl, if_pos rfl] at h1; exact one_ne_zero h1

include hM hst in
/-- lifts of places of the window -/
theorem sh_win_inj {k l : ℤ} {x y : ℤ × B} (hx : 0 ≤ x.1 ∧ x.1 ≤ LL - 1) (hy : 0 ≤ y.1 ∧ y.1 ≤ LL - 1) (h : shk χ st m k x = shk χ st m l y) : k = l ∧ x = y := by
  have e : x = y := win_ne hM χ (s := 0) (m := m) (by omega) (by omega) (SL_trans hM χ hst ⟨k, rfl⟩ (h ▸ SL_symm hM χ hst ⟨l, rfl⟩))
  subst e
  have h1 := congrArg Prod.fst h
  rw [sh_fst', sh_fst'] at h1
  have h2 : (k - l) * LL = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact ⟨by omega, rfl⟩
  · have := L_pos hM χ (m := m); omega

include hM in
/-- `⟨d_x, l_z⟩ ≥ 0` for `0 ≤ t_x - t_z ≤ h - 1` -/
theorem bk_ge {x z : ℤ × B} (hx : IsPl χ x) (hz : IsPl χ z) (h0 : 0 ≤ x.1 - z.1) (h1 : x.1 - z.1 ≤ χ.order - 1) : 0 ≤ bk χ x z := by
  have hw : IsPl χ ((z.1 - 2, z.2) : ℤ × B) := by unfold IsPl at hz ⊢; dsimp only; rw [hz]; exact decide_eq_decide.2 (by omega)
  have e : bk χ x z = -bk χ (z.1 - 2, z.2) x := by
    rw [← e3 hM χ hw hx, ← PERC.lv2 χ]; unfold bk; dsimp only; rw [sub_add_cancel]
  rw [e]
  have := bk_np hM χ hw hx (by dsimp only; omega) (by dsimp only; omega)
  linarith

/-- **the place map as a relation**: `x' = sh^k z'`, `x = sh^k z`, where `z'` and `z` are the places in the first window of a label `a` of `W_K` and of the same label in `W`; `t` is the correction number -/
def Rl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (K : Set B) (s' : K → K) (x' : ℤ × K) (x : ℤ × B) (t : ℝ) : Prop :=
  ∃ (k : ℤ) (z' : ℤ × K) (z : ℤ × B) (a : (K →₀ ℝ) × ℕ), a ∈ FUSS.labelsM (pcs cs K) m ∧ PlOf (pchi χ K) m a z' ∧ PlOf χ m (lft K a) z ∧
    x' = shk (pchi χ K) s' m k z' ∧ x = shk χ st m k z ∧ t = sg ((m : ℤ) * k) * t0 χ m i K a

theorem lft_mem {K : Set B} {a : (K →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM (pcs cs K) m) : lft K a ∈ FUSS.labelsM cs m :=
  (FUSSLINK.lft_label ((HXP1L43AAux.label_iff _ m a).1 ha).1).2 ha

include hM hm hst in
theorem sh_m1 {k : B} (hk : χ.colour k = true) : shk χ st m 1 (-1, k) = (up χ st)^[m] (1, k) := by
  obtain ⟨u1, -, -⟩ := up_it hM χ hst m (1, k)
  refine Prod.ext (by rw [u1, sh_fst']; unfold Lp; ring) ?_
  have key : ∀ n : ℕ, ((up χ st)^[n] ((1 : ℤ), k)).2 = if Even n then k else st k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change st ((up χ st)^[n] ((1 : ℤ), k)).2 = _
      rw [ih]
      by_cases hn : Even n
      · have h' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.2 hn
        rw [if_pos hn, if_neg h']
      · have h' : Even (n + 1) := by rw [Nat.even_add_one]; exact hn
        rw [if_neg hn, if_pos h', st_st hM χ hst]
  rw [key]; unfold shk; dsimp only
  by_cases hn : Even m
  · have h' : Even ((m : ℤ) * 1) := by rw [mul_one, Int.even_coe_nat]; exact hn
    rw [if_pos hn, if_pos h']
  · have h' : ¬ Even ((m : ℤ) * 1) := by rw [mul_one, Int.even_coe_nat]; exact hn
    rw [if_neg hn, if_neg h']

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

include hM hm hP hs in
theorem rl_ex (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') : ∃ q : (ℤ × B) × ℝ, Rl χ st m i (P c) (s' c) x' q.1 q.2 := by
  obtain ⟨k, hk⟩ := win_ex (hP.irr c) (pchi χ (P c)) (st := s' c) (m := m) 0 x'
  obtain ⟨a, ha, -, h2⟩ := pl_lab (hP.irr c) (pchi χ (P c)) hm (sh_pl' (hP.irr c) (pchi χ (P c)) (hs c) hx k) hk.1 (by linarith [hk.2])
  obtain ⟨z, hz⟩ := plof_ex hM χ hm (lft_mem ha)
  exact ⟨(shk χ st m (-k) z, _), -k, _, z, a, ha, h2, hz, by rw [sh_sh' (hP.irr c) (pchi χ (P c)) (hs c), neg_add_cancel, sh_zero'], rfl, rfl⟩

include hM hm hP hs in
theorem rl_un (c : Fin r) {x' : ℤ × P c} {x y : ℤ × B} {t u : ℝ} (h : Rl χ st m i (P c) (s' c) x' x t) (h' : Rl χ st m i (P c) (s' c) x' y u) : x = y ∧ t = u := by
  obtain ⟨k, z', z, a, ha, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨l, w', w, b, hb, k1, k2, k3, k4, k5⟩ := h'
  obtain ⟨rfl, rfl⟩ := sh_win_inj (hP.irr c) (pchi χ (P c)) (hs c) (pl_win (hP.irr c) _ hm ha h1) (pl_win (hP.irr c) _ hm hb k1) (h3.symm.trans k3)
  obtain rfl := pl_inj (hP.irr c) _ hm ha hb h1 k1
  obtain rfl := pl_uniq hM χ h2 k2
  exact ⟨h4.trans k4.symm, h5.trans k5.symm⟩

/-- the place map with the correction number -/
noncomputable def kp (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (P : Fin r → Set B) (s' : ∀ c, P c → P c) (c : Fin r) (x' : ℤ × P c) : (ℤ × B) × ℝ :=
  if h : ∃ q : (ℤ × B) × ℝ, Rl χ st m i (P c) (s' c) x' q.1 q.2 then h.choose else ((0, i), 0)

noncomputable def kap (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (P : Fin r → Set B) (s' : ∀ c, P c → P c) (c : Fin r) (x' : ℤ × P c) : ℤ × B := (kp χ st m i P s' c x').1

noncomputable def tau (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (P : Fin r → Set B) (s' : ∀ c, P c → P c) (c : Fin r) (x' : ℤ × P c) : ℝ := (kp χ st m i P s' c x').2

include hM hm hP hs in
theorem rl_kp (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') : Rl χ st m i (P c) (s' c) x' (kap χ st m i P s' c x') (tau χ st m i P s' c x') := by
  have h := rl_ex hM χ hm (st := st) hP hs c hx
  unfold kap tau kp; rw [dif_pos h]; exact h.choose_spec

include hM hm hP hs in
theorem kp_eq (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') {x : ℤ × B} {t : ℝ} (h : Rl χ st m i (P c) (s' c) x' x t) : kap χ st m i P s' c x' = x ∧ tau χ st m i P s' c x' = t :=
  rl_un hM χ hm hP hs c (rl_kp hM χ hm hP hs c hx) h

include hM hst hP hs in
theorem rl_sh (c : Fin r) {x' : ℤ × P c} {x : ℤ × B} {t : ℝ} (h : Rl χ st m i (P c) (s' c) x' x t) (l : ℤ) : Rl χ st m i (P c) (s' c) (shk (pchi χ (P c)) (s' c) m l x') (shk χ st m l x) (sg ((m : ℤ) * l) * t) := by
  obtain ⟨k, z', z, a, ha, h1, h2, rfl, rfl, rfl⟩ := h
  exact ⟨l + k, z', z, a, ha, h1, h2, sh_sh' (hP.irr c) _ (hs c) _ _ _, sh_sh' hM χ hst _ _ _, by rw [mul_add, sg_add, mul_assoc]⟩

include hM hm hst in
/-- the place of `-α_i` in the first window -/
theorem va_rep (i : B) : ∃ (k : ℤ) (v : ℤ × B), PlOf χ m (-simpleRoot i, 1) v ∧ va χ i = shk χ st m k v ∧ IsPl χ (va χ i) := by
  have h2 := PERC.two_h hM χ
  have hL := PERC.LL_ge hM χ hm
  cases hc : χ.colour i
  · have hp : IsPl χ ((0, i) : ℤ × B) := by unfold IsPl; dsimp only; rw [hc]; rfl
    obtain ⟨a, ha, -, h⟩ := pl_lab hM χ hm hp le_rfl (by dsimp only; omega)
    have := spec0 hM χ hm hst hc (Nat.zero_le m) ha h
    rw [if_pos rfl] at this; subst this
    exact ⟨0, _, h, by unfold va; rw [hc, sh_zero']; rfl, by unfold va; rw [hc]; exact hp⟩
  · have hp : IsPl χ ((-1, i) : ℤ × B) := by unfold IsPl; dsimp only; rw [hc]; rfl
    have hp1 : IsPl χ ((1, i) : ℤ × B) := by unfold IsPl; dsimp only; rw [hc]; rfl
    obtain ⟨u1, u2, -⟩ := up_it hM χ hst m (1, i)
    have e := sh_m1 hM χ hm hst hc
    obtain ⟨a, ha, -, h⟩ := pl_lab hM χ hm (m := m) (u2 hp1) (by rw [u1]; positivity) (by rw [u1]; unfold Lp; dsimp only; linarith)
    have := spec1 hM χ hm hst hc le_rfl ha h
    rw [if_pos rfl] at this; subst this
    exact ⟨-1, _, h, by rw [← e, sh_sh' hM χ hst]; unfold va; rw [hc]; simp [sh_zero'], by unfold va; rw [hc]; exact hp⟩

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm hst in
theorem lab0 {k : B} (hk : χ.colour k = false) {p : ℕ} (hp : p ≤ m) : PlOf χ m (if p = 0 then (-simpleRoot k, 1) else (simpleRoot k, p)) ((up χ st)^[p] (0, k)) ∧
    (if p = 0 then ((-simpleRoot k : V), 1) else (simpleRoot k, p)) ∈ FUSS.labelsM cs m := by
  obtain ⟨u1, u2, -⟩ := up_it hM χ hst p (0, k)
  have h2 := PERC.two_h hM χ
  have hp' : (p : ℤ) ≤ m := by exact_mod_cast hp
  have hq : IsPl χ ((0, k) : ℤ × B) := by unfold IsPl; dsimp only; rw [hk]; rfl
  obtain ⟨a, ha, -, h⟩ := pl_lab hM χ hm (m := m) (u2 hq) (by rw [u1]; positivity) (by rw [u1]; unfold Lp; dsimp only; nlinarith)
  rw [← spec0 hM χ hm hst hk hp ha h]; exact ⟨h, ha⟩

include hM hm hst in
theorem lab1 {k : B} (hk : χ.colour k = true) {p : ℕ} (hp : p ≤ m) : PlOf χ m (if p = m then (-simpleRoot k, 1) else (simpleRoot k, p + 1)) ((up χ st)^[p] (1, k)) ∧
    (if p = m then ((-simpleRoot k : V), 1) else (simpleRoot k, p + 1)) ∈ FUSS.labelsM cs m := by
  obtain ⟨u1, u2, -⟩ := up_it hM χ hst p (1, k)
  have h2 := PERC.two_h hM χ
  have hp' : (p : ℤ) ≤ m := by exact_mod_cast hp
  have hq : IsPl χ ((1, k) : ℤ × B) := by unfold IsPl; dsimp only; rw [hk]; rfl
  obtain ⟨a, ha, -, h⟩ := pl_lab hM χ hm (m := m) (u2 hq) (by rw [u1]; positivity) (by rw [u1]; unfold Lp; dsimp only; nlinarith)
  rw [← spec1 hM χ hm hst hk hp ha h]; exact ⟨h, ha⟩

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "κκ" => kap χ st m i P s'

local notation "ττ" => tau χ st m i P s'

local notation "χχ" => fun c => pchi χ (P c)

include hM hm hP hs in
/-- the place of a label in the first window -/
theorem kap_lab (c : Fin r) {a : (P c →₀ ℝ) × ℕ} (ha : a ∈ FUSS.labelsM (pcs cs (P c)) m) {x' : ℤ × P c} {x : ℤ × B} (h' : PlOf (pchi χ (P c)) m a x') (h : PlOf χ m (lft (P c) a) x) :
    κκ c x' = x ∧ ττ c x' = t0 χ m i (P c) a :=
  kp_eq hM χ hm hP hs c h'.1 ⟨0, x', x, a, ha, h', h, (sh_zero' _ _).symm, (sh_zero' _ _).symm, by unfold sg; simp⟩

include hM hm hP hs in
/-- the label of a place of the first window -/
theorem win_lab (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') (h0 : 0 ≤ x'.1) (h1 : x'.1 ≤ Lp (pchi χ (P c)) m - 1) :
    ∃ a ∈ FUSS.labelsM (pcs cs (P c)) m, PlOf (pchi χ (P c)) m a x' ∧ PlOf χ m (lft (P c) a) (κκ c x') ∧ ττ c x' = t0 χ m i (P c) a := by
  obtain ⟨a, ha, -, h⟩ := pl_lab (hP.irr c) (pchi χ (P c)) hm hx h0 h1
  obtain ⟨z, hz⟩ := plof_ex hM χ hm (lft_mem ha)
  obtain ⟨e1, e2⟩ := kap_lab hM χ hm hP hs c ha h hz
  exact ⟨a, ha, h, e1 ▸ hz, e2⟩

include hM hm hst hP hs in
theorem kap_sh (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') (k : ℤ) :
    κκ c (shk (pchi χ (P c)) (s' c) m k x') = shk χ st m k (κκ c x') ∧ ττ c (shk (pchi χ (P c)) (s' c) m k x') = sg ((m : ℤ) * k) * ττ c x' :=
  kp_eq hM χ hm hP hs c (sh_pl' (hP.irr c) _ (hs c) hx k) (rl_sh hM χ hst hP hs c (rl_kp hM χ hm hP hs c hx) k)

include hM hm hst hP hs in
theorem kap_pl (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') : IsPl χ (κκ c x') := by
  obtain ⟨k, z', z, a, ha, h1, h2, h3, h4, h5⟩ := rl_kp hM χ hm (st := st) hP hs c hx
  rw [h4]; exact sh_pl' hM χ hst h2.1 k

theorem lft_i (c : Fin r) (hP : Comps M {i} P) (a : (P c →₀ ℝ) × ℕ) : (lft (P c) a).1 i = 0 := FUSSLINK.em_off _ (ni hP c)

theorem lft_ne (c : Fin r) (hP : Comps M {i} P) (a : (P c →₀ ℝ) × ℕ) : lft (P c) a ≠ (-simpleRoot i, 1) := fun h => by
  have h1 := lft_i c hP a
  rw [h] at h1; simp [simpleRoot] at h1

include hM hm hst hP hs in
theorem kap_cp (c : Fin r) {x z : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z) : Cp χ st m (κκ c x) (κκ c z) ↔ Cp (pchi χ (P c)) (s' c) m x z := by
  obtain ⟨k, x1, x2, a, ha, h1, h2, h3, h4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hx
  obtain ⟨l, z1, z2, b, hb, k1, k2, k3, k4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hz
  rw [h4, k4, ← cp_SL hM χ hst ⟨k, rfl⟩ ⟨l, rfl⟩]
  conv_rhs => rw [h3, k3, ← cp_SL (hP.irr c) (pchi χ (P c)) (hs c) ⟨k, rfl⟩ ⟨l, rfl⟩]
  by_cases hab : a = b
  · subst hab
    obtain rfl := pl_uniq hM χ h2 k2
    obtain rfl := pl_uniq (hP.irr c) _ h1 k1
    exact ⟨fun h => absurd h (cp_self hM χ hst (SL_refl χ _)), fun h => absurd h (cp_self (hP.irr c) _ (hs c) (SL_refl _ _))⟩
  · rw [← lab_cpt hM χ hm hst (lft_mem ha) (lft_mem hb) (fun h => hab (FUSSLINK.lft_inj _ h)) h2 k2, ← lab_cpt (hP.irr c) _ hm (hs c) ha hb hab h1 k1]
    exact FUSSLINK.compat_par χ (P c) hm ha hb hab

include hM hm hst hP hs in
theorem kap_cr {c d : Fin r} (hcd : c ≠ d) {x : ℤ × P c} {z : ℤ × P d} (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P d)) z) : Cp χ st m (κκ c x) (κκ d z) := by
  obtain ⟨k, x1, x2, a, ha, h1, h2, h3, h4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hx
  obtain ⟨l, z1, z2, b, hb, k1, k2, k3, k4, -⟩ := rl_kp hM χ hm (st := st) hP hs d hz
  rw [h4, k4, ← cp_SL hM χ hst ⟨k, rfl⟩ ⟨l, rfl⟩]
  refine (lab_cpt hM χ hm hst (lft_mem ha) (lft_mem hb) (fun h => ?_) h2 k2).1 (FUSSLINK.compat_cross χ hP hm hcd ha hb)
  have h0 : a.1 = 0 := by
    ext u
    have h5 : em (P c) a.1 u.1 = em (P d) b.1 u.1 := congrArg (fun q : V × ℕ => q.1 u.1) h
    rw [FUSSLINK.em_at, FUSSLINK.em_off _ fun hu => Set.disjoint_left.1 (hP.disj c d hcd) u.2 hu] at h5
    exact h5
  have h6 := lab_or ha
  rcases h6 with ⟨h6, -⟩ | ⟨j, h6⟩
  · obtain ⟨w, j, hw⟩ := h6.1
    have h7 : ρ (pcs cs (P c)) w (simpleRoot j) = 0 := by exact hw.trans h0
    have h8 := congrArg (ρ (pcs cs (P c)) w⁻¹) h7
    rw [← rho_mul, inv_mul_cancel, rho_one, map_zero] at h8
    have := DFunLike.congr_fun h8 j; simp [simpleRoot] at this
  · rw [h6] at h0; have := DFunLike.congr_fun h0 j; simp [simpleRoot] at this

include hM hm hst hP hs in
theorem kap_sur {x : ℤ × B} (hx : IsPl χ x) (hn : ¬ SL χ st m (va χ i) x) : Cp χ st m (va χ i) x ↔ ∃ c z, IsPl (pchi χ (P c)) z ∧ x = κκ c z := by
  obtain ⟨k0, v, hv, h0, -⟩ := va_rep hM χ hm hst i
  have hvl : ((-simpleRoot i : V), 1) ∈ FUSS.labelsM cs m := (HXP1L43AAux.label_iff cs m _).2 ⟨(F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩), ⟨le_rfl, hm⟩, Or.inr rfl⟩
  have hvv : SL χ st m v (va χ i) := ⟨k0, h0⟩
  constructor
  · intro H
    obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) 0 x
    obtain ⟨a, ha, -, h⟩ := pl_lab hM χ hm (sh_pl' hM χ hst hx k) hk.1 (by linarith [hk.2])
    have hne : ((-simpleRoot i : V), 1) ≠ a := by
      rintro rfl
      rw [pl_uniq hM χ hv h] at hvv
      exact hn (SL_symm hM χ hst (SL_trans hM χ hst ⟨k, rfl⟩ hvv))
    have h1 := (lab_cpt hM χ hm hst hvl ha hne hv h).2 ((cp_SL hM χ hst (SL_symm hM χ hst hvv) ⟨k, rfl⟩).1 H)
    have h2 := (FUSSLINK.compat_neg hM χ hm i ha hne.symm).1 h1
    obtain ⟨h3, h4, h5⟩ := (HXP1L43AAux.label_iff cs m a).1 ha
    obtain ⟨c, b, hb, hb'⟩ := hP.apos_comp h3 (fun j hj => by rw [Finset.mem_singleton.1 hj]; exact h2)
    have e : lft (P c) (b, a.2) = a := Prod.ext hb' rfl
    have hl : (b, a.2) ∈ FUSS.labelsM (pcs cs (P c)) m := (FUSSLINK.lft_label (cs := cs) hb).1 (e ▸ ha)
    obtain ⟨z, hz⟩ := plof_ex (hP.irr c) (pchi χ (P c)) hm hl
    have e2 := (kap_lab hM χ hm hP hs (st := st) c hl hz (e.symm ▸ h)).1
    refine ⟨c, shk _ (s' c) m (-k) z, sh_pl' (hP.irr c) _ (hs c) hz.1 _, ?_⟩
    rw [(kap_sh hM χ hm hst hP hs c hz.1 (-k)).1, e2, sh_sh' hM χ hst, neg_add_cancel, sh_zero']
  · rintro ⟨c, z, hz, rfl⟩
    obtain ⟨k, x1, x2, a, ha, h1, h2, h3, h4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hz
    rw [h4, ← cp_SL hM χ hst hvv ⟨k, rfl⟩]
    exact (lab_cpt hM χ hm hst hvl (lft_mem ha) (lft_ne c hP a).symm hv h2).1 ((FUSSLINK.compat_neg hM χ hm i (lft_mem ha) (lft_ne c hP a)).2 (lft_i c hP a))

include hM hm hP hs in
/-- the blocks of times -/
theorem kap_bl (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') (h0 : 0 ≤ x'.1) (h1 : x'.1 ≤ Lp (pchi χ (P c)) m - 1) :
    (x'.1 = 0 ∧ (κκ c x').1 = 0) ∨ (x'.1 = (m : ℤ) * (pchi χ (P c)).order + 1 ∧ (κκ c x').1 = (m : ℤ) * χ.order + 1) ∨
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ m ∧ (((n : ℤ) - 1) * (pchi χ (P c)).order < x'.1 ∧ x'.1 ≤ (n : ℤ) * (pchi χ (P c)).order) ∧ ((n : ℤ) - 1) * χ.order < (κκ c x').1 ∧ (κκ c x').1 ≤ (n : ℤ) * χ.order := by
  obtain ⟨a, ha, h, hk, -⟩ := win_lab hM χ hm hP hs (st := st) c hx h0 h1
  rcases lab_or ha with ⟨h2, h3, h4⟩ | ⟨j, rfl⟩
  · have hp : (lft (P c) a).1 ∈ positiveRoots cs := (HXP1L43AAux.pos_map_iff cs (pcs cs (P c)) Subtype.val Subtype.val_injective (fun _ _ => rfl) ((F16.mem_aPos _ _).2 (Or.inl h2))).2 h2
    exact Or.inr (Or.inr ⟨a.2, h3, h4, tm_pos (hP.irr c) _ h2 h3 h, tm_pos hM χ (a := lft (P c) a) hp h3 hk⟩)
  · have e : lft (P c) (-simpleRoot j, 1) = (-simpleRoot j.1, 1) := Prod.ext (by dsimp only [lft]; rw [FUSSLINK.em_neg, FUSSLINK.em_simple]) rfl
    rw [e] at hk
    have t1 := tm_neg _ h
    have t2 := tm_neg _ hk
    change _ = if χ.colour j.1 then _ else _ at t1
    cases hc : χ.colour j.1 <;> rw [hc] at t1 t2
    · exact Or.inl ⟨by simpa using t1, by simpa using t2⟩
    · exact Or.inr (Or.inl ⟨by simpa using t1, by simpa using t2⟩)

include hM hm hP hs in
theorem kap_win (c : Fin r) {x' : ℤ × P c} (hx : IsPl (pchi χ (P c)) x') (h0 : 0 ≤ x'.1) (h1 : x'.1 ≤ Lp (pchi χ (P c)) m - 1) : 0 ≤ (κκ c x').1 ∧ (κκ c x').1 ≤ LL - 1 := by
  obtain ⟨a, ha, h, hk, -⟩ := win_lab hM χ hm hP hs (st := st) c hx h0 h1
  exact pl_win hM χ hm (lft_mem ha) hk

include hM hm hP hs in
theorem kap_bk (c : Fin r) {x z : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ Lp (pchi χ (P c)) m - 1)
    (k0 : 0 ≤ z.1) (k1 : z.1 ≤ Lp (pchi χ (P c)) m - 1) : bk χ (κκ c x) (κκ c z) = bk (pchi χ (P c)) x z := by
  obtain ⟨a, ha, h, hk, -⟩ := win_lab hM χ hm hP hs (st := st) c hx h0 h1
  obtain ⟨b, hb, g, gk, -⟩ := win_lab hM χ hm hP hs (st := st) c hz k0 k1
  exact win_bk hM χ hm hP c h hk g gk

/-- two times in the blocks -/
theorem blk_lt {n n' : ℕ} {h t t' : ℤ} (hh : 0 ≤ h) (h1 : ((n : ℤ) - 1) * h < t) (h2 : t' ≤ (n' : ℤ) * h) (h3 : t ≤ t') : n ≤ n' := by
  by_contra hc
  have : (n' : ℤ) + 1 ≤ n := by exact_mod_cast not_le.1 hc
  nlinarith

include hM hm hst hP hs in
/-- the order in the first window -/
theorem mono0 (c : Fin r) {x z : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ Lp (pchi χ (P c)) m - 1)
    (k0 : 0 ≤ z.1) (k1 : z.1 ≤ Lp (pchi χ (P c)) m - 1) (hn : ¬ Cp (pchi χ (P c)) (s' c) m x z) (hne : x ≠ z) : (x.1 < z.1 ↔ (κκ c x).1 < (κκ c z).1) := by
  have q := kap_bk hM χ hm hP hs (st := st) c hx hz h0 h1 k0 k1
  have px := kap_pl hM χ hm hst hP hs c hx
  have pz := kap_pl hM χ hm hst hP hs c hz
  have wx := kap_win hM χ hm hP hs (st := st) c hx h0 h1
  have wz := kap_win hM χ hm hP hs (st := st) c hz k0 k1
  have hne' : κκ c x ≠ κκ c z := by
    intro e
    have hc := kap_cp hM χ hm hst hP hs c hx hz
    obtain ⟨a, ha, h, hk, -⟩ := win_lab hM χ hm hP hs (st := st) c hx h0 h1
    obtain ⟨b, hb, g, gk, -⟩ := win_lab hM χ hm hP hs (st := st) c hz k0 k1
    rw [← e] at gk
    have := FUSSLINK.lft_inj _ (pl_inj hM χ hm (lft_mem ha) (lft_mem hb) hk gk)
    subst this; exact hne (pl_uniq (hP.irr c) _ h g)
  have h2 := PERC.two_h hM χ
  have h2' := PERC.two_h (hP.irr c) (pchi χ (P c))
  have bx := kap_bl hM χ hm hP hs (st := st) c hx h0 h1
  have bz := kap_bl hM χ hm hP hs (st := st) c hz k0 k1
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have H1 : x.1 < z.1 → (κκ c x).1 < (κκ c z).1 := by
    intro hlt
    by_contra hge
    rcases bx with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨n, n1, n2, ⟨n3, n4⟩, n5, n6⟩ <;> rcases bz with ⟨f, f'⟩ | ⟨f, f'⟩ | ⟨l, l1, l2, ⟨l3, l4⟩, l5, l6⟩
    · omega
    · have := mul_nonneg (by omega : (0 : ℤ) ≤ m) (by omega : (0 : ℤ) ≤ (χ.order : ℤ)); omega
    · have : (0 : ℤ) ≤ ((l : ℤ) - 1) * χ.order := mul_nonneg (by omega) (by omega); omega
    · have := mul_nonneg (by omega : (0 : ℤ) ≤ m) (by omega : (0 : ℤ) ≤ ((pchi χ (P c)).order : ℤ)); omega
    · omega
    · have : (l : ℤ) * (pchi χ (P c)).order ≤ (m : ℤ) * (pchi χ (P c)).order := mul_le_mul_of_nonneg_right (by exact_mod_cast l2) (by omega); omega
    · have : (0 : ℤ) ≤ ((n : ℤ) - 1) * (pchi χ (P c)).order := mul_nonneg (by omega) (by omega); omega
    · have : (n : ℤ) * χ.order ≤ (m : ℤ) * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast n2) (by omega); omega
    · have a1 := blk_lt (by omega) n3 l4 hlt.le
      have a2 := blk_lt (by omega) l5 n6 (not_lt.1 hge)
      obtain rfl : n = l := le_antisymm a1 a2
      rw [sub_mul, one_mul] at n3 l3 n5 l5
      have b1 := bk_np (hP.irr c) (pchi χ (P c)) hx hz (by omega) (by omega)
      have b2 := bk_ge hM χ px pz (by omega) (by omega)
      exact hn ((Cp_win (hP.irr c) _ hm (hs c) (s := 0) hx hz (by omega) (by omega) hne hlt.le).2 (by rw [q] at b2; linarith))
  refine ⟨H1, fun hlt => ?_⟩
  by_contra hge
  rcases bx with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨n, n1, n2, ⟨n3, n4⟩, n5, n6⟩ <;> rcases bz with ⟨f, f'⟩ | ⟨f, f'⟩ | ⟨l, l1, l2, ⟨l3, l4⟩, l5, l6⟩
  · omega
  · have := mul_nonneg (by omega : (0 : ℤ) ≤ m) (by omega : (0 : ℤ) ≤ ((pchi χ (P c)).order : ℤ)); omega
  · have : (0 : ℤ) ≤ ((l : ℤ) - 1) * (pchi χ (P c)).order := mul_nonneg (by omega) (by omega); omega
  · have := mul_nonneg (by omega : (0 : ℤ) ≤ m) (by omega : (0 : ℤ) ≤ (χ.order : ℤ)); omega
  · omega
  · have : (l : ℤ) * χ.order ≤ (m : ℤ) * χ.order := mul_le_mul_of_nonneg_right (by exact_mod_cast l2) (by omega); omega
  · have : (0 : ℤ) ≤ ((n : ℤ) - 1) * χ.order := mul_nonneg (by omega) (by omega); omega
  · have : (n : ℤ) * (pchi χ (P c)).order ≤ (m : ℤ) * (pchi χ (P c)).order := mul_le_mul_of_nonneg_right (by exact_mod_cast n2) (by omega); omega
  · have a1 := blk_lt (by omega) n5 l6 hlt.le
    have a2 := blk_lt (by omega) l3 n4 (not_lt.1 hge)
    obtain rfl : n = l := le_antisymm a1 a2
    rw [sub_mul, one_mul] at n3 l3 n5 l5
    have b1 := bk_np hM χ px pz (by omega) (by omega)
    have b2 := bk_ge (hP.irr c) (pchi χ (P c)) hx hz (by omega) (by omega)
    exact hn ((kap_cp hM χ hm hst hP hs c hx hz).1 ((Cp_win hM χ hm hst (s := 0) px pz (by omega) (by omega) hne' hlt.le).2 (by rw [← q] at b2; linarith)))

include hM hm hst hP hs in
theorem kap_mono (c : Fin r) {x z : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z) (hn : ¬ Cp (pchi χ (P c)) (s' c) m x z) : (x.1 < z.1 ↔ (κκ c x).1 < (κκ c z).1) := by
  obtain ⟨k, hk⟩ := win_ex (hP.irr c) (pchi χ (P c)) (st := s' c) (m := m) 0 x
  obtain ⟨l, hl⟩ := win_ex (hP.irr c) (pchi χ (P c)) (st := s' c) (m := m) 0 z
  have px := sh_pl' (hP.irr c) _ (hs c) hx (m := m) k
  have pz := sh_pl' (hP.irr c) _ (hs c) hz (m := m) l
  have wx := kap_win hM χ hm hP hs (st := st) c px hk.1 (by linarith [hk.2])
  have wz := kap_win hM χ hm hP hs (st := st) c pz hl.1 (by linarith [hl.2])
  rw [(kap_sh hM χ hm hst hP hs c hx k).1, sh_fst'] at wx
  rw [(kap_sh hM χ hm hst hP hs c hz l).1, sh_fst'] at wz
  rw [sh_fst'] at hk hl
  have L1 := L_pos hM χ (m := m)
  have L2 := L_pos (hP.irr c) (pchi χ (P c)) (m := m)
  rcases lt_trichotomy k l with h | h | h
  · have e1 : (k + 1) * LL ≤ l * LL := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have e2 : (k + 1) * Lp (pchi χ (P c)) m ≤ l * Lp (pchi χ (P c)) m := mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [add_mul, one_mul] at e1 e2
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · subst h
    by_cases e : x = z
    · subst e; simp
    have h3 := mono0 hM χ hm hst hP hs c px pz (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega) (by rw [sh_fst']; omega)
      (fun h => hn ((cp_SL (hP.irr c) _ (hs c) ⟨k, rfl⟩ ⟨k, rfl⟩).2 h))
      (fun h => e (by have := congrArg (shk (pchi χ (P c)) (s' c) m (-k)) h; rwa [sh_sh' (hP.irr c) _ (hs c), sh_sh' (hP.irr c) _ (hs c), neg_add_cancel, sh_zero', sh_zero'] at this))
    rw [(kap_sh hM χ hm hst hP hs c hx k).1, (kap_sh hM χ hm hst hP hs c hz k).1, sh_fst', sh_fst', sh_fst', sh_fst'] at h3
    constructor <;> intro h4
    · have := h3.1 (by omega); omega
    · have := h3.2 (by omega); omega
  · have e1 : (l + 1) * LL ≤ k * LL := mul_le_mul_of_nonneg_right (by omega) (by omega)
    have e2 : (l + 1) * Lp (pchi χ (P c)) m ≤ k * Lp (pchi χ (P c)) m := mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [add_mul, one_mul] at e1 e2
    exact ⟨fun _ => by omega, fun _ => by omega⟩

include hM hm hst hP hs in
theorem labels : LABELS cs χ st m i P s' κκ ττ where
  pl c x hx := kap_pl hM χ hm hst hP hs c hx
  sh c x hx k := (kap_sh hM χ hm hst hP hs c hx k).1
  inj c x z hx hz h := by
    obtain ⟨k, x1, x2, a, ha, h1, h2, h3, h4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hx
    obtain ⟨l, z1, z2, b, hb, k1, k2, k3, k4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hz
    rw [h4, k4] at h
    obtain ⟨n, hn⟩ := SL_trans hM χ hst (SL_trans hM χ hst ⟨k, rfl⟩ h) (SL_symm hM χ hst ⟨l, rfl⟩)
    rw [← sh_zero' (χ := χ) (st := st) (m := m) z2] at hn
    obtain ⟨-, rfl⟩ := sh_win_inj hM χ hst (pl_win hM χ hm (lft_mem hb) k2) (pl_win hM χ hm (lft_mem ha) h2) hn
    obtain rfl := FUSSLINK.lft_inj _ (pl_inj hM χ hm (lft_mem ha) (lft_mem hb) h2 k2)
    obtain rfl := pl_uniq (hP.irr c) _ h1 k1
    rw [h3, k3]
    exact SL_trans (hP.irr c) _ (hs c) (SL_symm (hP.irr c) _ (hs c) ⟨k, rfl⟩) ⟨l, rfl⟩
  dis c d x z hcd hx hz h := cp_self hM χ hst h (kap_cr hM χ hm hst hP hs hcd hx hz)
  sur x hx hn := kap_sur hM χ hm hst hP hs hx hn
  cp c x z hx hz := kap_cp hM χ hm hst hP hs c hx hz
  cr c d x z hcd hx hz := kap_cr hM χ hm hst hP hs hcd hx hz
  b0 c k hk p hp := by
    obtain ⟨a1, a2⟩ := lab0 (hP.irr c) (pchi χ (P c)) hm (hs c) (k := k) hk hp
    obtain ⟨b1, -⟩ := lab0 hM χ hm hst (k := k.1) hk hp
    refine (kap_lab hM χ hm hP hs c a2 a1 ?_).1
    convert b1 using 1
    split_ifs
    · exact Prod.ext (by dsimp only [lft]; rw [FUSSLINK.em_neg, FUSSLINK.em_simple]) rfl
    · exact Prod.ext (by dsimp only [lft]; rw [FUSSLINK.em_simple]) rfl
  b1 c k hk := by
    have key : ∀ p ≤ m, κκ c ((up (pchi χ (P c)) (s' c))^[p] (1, k)) = (up χ st)^[p] (1, k.1) := by
      intro p hp
      obtain ⟨a1, a2⟩ := lab1 (hP.irr c) (pchi χ (P c)) hm (hs c) (k := k) hk hp
      obtain ⟨b1, -⟩ := lab1 hM χ hm hst (k := k.1) hk hp
      refine (kap_lab hM χ hm hP hs c a2 a1 ?_).1
      convert b1 using 1
      split_ifs
      · exact Prod.ext (by dsimp only [lft]; rw [FUSSLINK.em_neg, FUSSLINK.em_simple]) rfl
      · exact Prod.ext (by dsimp only [lft]; rw [FUSSLINK.em_simple]) rfl
    refine ⟨?_, key⟩
    have hp : IsPl (pchi χ (P c)) ((-1, k) : ℤ × P c) := by unfold IsPl; dsimp only; rw [show (pchi χ (P c)).colour k = true from hk]; rfl
    have h1 := key m le_rfl
    rw [← sh_m1 (hP.irr c) _ hm (hs c) (k := k) hk, ← sh_m1 hM χ hm hst (k := k.1) hk, (kap_sh hM χ hm hst hP hs c hp 1).1] at h1
    have h2 := congrArg (shk χ st m (-1)) h1
    rwa [sh_sh' hM χ hst, sh_sh' hM χ hst, neg_add_cancel, sh_zero', sh_zero'] at h2
  bl c x hx j hj h1 h2 := by
    have q := PERC.two_h (hP.irr c) (pchi χ (P c))
    have q' : (0 : ℤ) ≤ (j : ℤ) * (pchi χ (P c)).order := by positivity
    have q2 : ((j : ℤ) + 1) * (pchi χ (P c)).order ≤ (m : ℤ) * (pchi χ (P c)).order := mul_le_mul_of_nonneg_right (by omega) (by omega)
    rcases kap_bl hM χ hm hP hs (st := st) c hx (by omega) (by unfold Lp; omega) with ⟨e, -⟩ | ⟨e, -⟩ | ⟨n, n1, n2, ⟨n3, n4⟩, n5, n6⟩
    · omega
    · omega
    · have a1 := blk_lt (n := n) (n' := j + 1) (t := x.1) (t' := x.1) (by omega) n3 (by push_cast; exact h2) le_rfl
      have a2 := blk_lt (n := j + 1) (n' := n) (t := x.1) (t' := x.1) (by omega) (by push_cast; rw [add_sub_cancel_right]; exact h1) n4 le_rfl
      obtain rfl : n = j + 1 := le_antisymm a1 a2
      push_cast at n5 n6; rw [add_sub_cancel_right] at n5; exact ⟨n5, n6⟩
  mono c x z hx hz hn := kap_mono hM χ hm hst hP hs c hx hz hn
  lv c x hx h0 h1 := by
    obtain ⟨a, ha, h, hk, ht⟩ := win_lab hM χ hm hP hs (st := st) c hx h0 h1
    exact ⟨(pl_win hM χ hm (lft_mem ha) hk).1, (pl_win hM χ hm (lft_mem ha) hk).2, by rw [ht]; exact win_lv hM χ hP c h hk⟩
  tw c x hx k := by rw [(kap_sh hM χ hm hst hP hs c hx k).2, sgv_sg, mul_smul]
  bk c x z hx hz h0 h1 k0 k1 := kap_bk hM χ hm hP hs c hx hz h0 h1 k0 k1

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
/-- a place that is compatible with each other label of a cluster is in the cluster -/
theorem cl_mem {C : Set (ℤ × B)} (hm : 1 ≤ m) (hC : IsCl χ st m C) {x : ℤ × B} (hx : IsPl χ x) (h : ∀ y ∈ C, SL χ st m x y ∨ Cp χ st m x y) : x ∈ C := by
  have hD : IsPC χ st m (Add χ st m C x) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro y (hy | ⟨k, rfl⟩); exacts [hC.1.pl y hy, sh_pl' hM χ hst hx k]
    · rintro y (hy | hy) k; exacts [Or.inl (hC.1.sh y hy k), Or.inr (SL_trans hM χ hst hy ⟨k, rfl⟩)]
    · rintro y (hy | hy) z (hz | hz) hn
      · exact hC.1.cp y hy z hz hn
      · rcases h y hy with h1 | h1
        · exact absurd (SL_trans hM χ hst (SL_symm hM χ hst h1) hz) hn
        · exact (cp_SL hM χ hst (SL_refl χ y) hz).1 (Cp_symm hM χ hm hst hx (hC.1.pl y hy) h1)
      · rcases h z hz with h1 | h1
        · exact absurd (SL_trans hM χ hst (SL_symm hM χ hst hy) h1) hn
        · exact (cp_SL hM χ hst hy (SL_refl χ z)).1 h1
      · exact absurd (SL_trans hM χ hst (SL_symm hM χ hst hy) hz) hn
  exact hC.2 hD Set.subset_union_left (Or.inr (SL_refl χ x))

include hM hst in
theorem tm_up {t : ℤ} {x : ℤ × B} (p : ℕ) (hx : IsPl χ x) (h : x.1 = t + p * χ.order) : ∃ k, x = (up χ st)^[p] (t, k) ∧ IsPl χ (t, k) := by
  induction p generalizing x with
  | zero => obtain ⟨a, k⟩ := x; dsimp only at h; rw [Nat.cast_zero, zero_mul, add_zero] at h; subst h; exact ⟨k, rfl, hx⟩
  | succ p ih =>
    obtain ⟨k, h1, h2⟩ := ih (dn_pl hM χ hst hx) (by change x.1 - (χ.order : ℤ) = _; rw [h]; push_cast; ring)
    exact ⟨k, by rw [Function.iterate_succ_apply', ← h1, up_dn hM χ hst], h2⟩

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))

include hM hm hst hP hs in
theorem kap_va (c : Fin r) (x : ℤ × P c) (hx : IsPl (pchi χ (P c)) x) : ¬ SL χ st m (va χ i) (kap χ st m i P s' c x) := fun h => by
  obtain ⟨k0, v, hv, h0, -⟩ := va_rep hM χ hm hst i
  obtain ⟨k, x1, x2, a, ha, h1, h2, h3, h4, -⟩ := rl_kp hM χ hm (st := st) hP hs c hx
  have hvl : ((-simpleRoot i : V), 1) ∈ FUSS.labelsM cs m := (HXP1L43AAux.label_iff cs m _).2 ⟨(F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩), ⟨le_rfl, hm⟩, Or.inr rfl⟩
  rw [h0, h4] at h
  have h5 : SL χ st m v x2 := SL_trans hM χ hst (SL_trans hM χ hst ⟨k0, rfl⟩ h) (SL_symm hM χ hst ⟨k, rfl⟩)
  have w1 := pl_win hM χ hm hvl hv
  have w2 := pl_win hM χ hm (lft_mem ha) h2
  have h6 := win_ne hM χ (s := 0) (m := m) (by omega) (by omega) h5
  subst h6
  exact lft_ne c hP a (pl_inj hM χ hm (lft_mem ha) hvl h2 hv)

include hM hst hs hL in
theorem kap_SL (c : Fin r) {x z : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (hz : IsPl (pchi χ (P c)) z) : SL χ st m (κ c x) (κ c z) ↔ SL (pchi χ (P c)) (s' c) m x z :=
  ⟨hL.inj c x z hx hz, fun ⟨k, h⟩ => ⟨k, by rw [h, hL.sh c x hx]⟩⟩

variable {C' : ∀ c, Set (ℤ × P c)}

include hM hst hP hs hL hva in
/-- `κ x'` is in the cluster at `v_i` if and only if `x'` is in the cluster of the component -/
theorem cs_iff (hC : ∀ c, IsPC (pchi χ (P c)) (s' c) m (C' c)) (c : Fin r) {x : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) : κ c x ∈ CStar χ st m i κ C' ↔ x ∈ C' c := by
  constructor
  · rintro (h | ⟨d, z, hz, h⟩)
    · exact absurd h (hva c x hx)
    · have pz := (hC d).pl z hz
      by_cases hcd : c = d
      · subst hcd
        obtain ⟨k, rfl⟩ := hL.inj c z x pz hx (by rw [h]; exact SL_refl χ _)
        exact (hC c).sh z hz k
      · exact absurd (by rw [h]; exact SL_refl χ _) (hL.dis c d x z hcd hx pz)
  · exact fun h => Or.inr ⟨c, x, h, rfl⟩

include hM hm hst hP hs hL hva in
theorem cs_pc (hC : ∀ c, IsPC (pchi χ (P c)) (s' c) m (C' c)) : IsPC χ st m (CStar χ st m i κ C') := by
  obtain ⟨k0, v, hv, h0, hvp⟩ := va_rep hM χ hm hst i
  have vc : ∀ c, ∀ x ∈ C' c, Cp χ st m (va χ i) (κ c x) := fun c x hx => (hL.sur _ (hL.pl c x ((hC c).pl x hx)) (hva c x ((hC c).pl x hx))).2 ⟨c, x, (hC c).pl x hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro x (⟨k, rfl⟩ | ⟨c, z, hz, rfl⟩); exacts [sh_pl' hM χ hst hvp k, hL.pl c z ((hC c).pl z hz)]
  · rintro x (h | ⟨c, z, hz, rfl⟩) k
    · exact Or.inl (SL_trans hM χ hst h ⟨k, rfl⟩)
    · exact Or.inr ⟨c, _, (hC c).sh z hz k, (hL.sh c z ((hC c).pl z hz) k).symm⟩
  · rintro x (h | ⟨c, z, hz, rfl⟩) y (h' | ⟨d, w, hw, rfl⟩) hn
    · exact absurd (SL_trans hM χ hst (SL_symm hM χ hst h) h') hn
    · exact (cp_SL hM χ hst h (SL_refl χ _)).1 (vc d w hw)
    · exact (cp_SL hM χ hst (SL_refl χ _) h').1 (Cp_symm hM χ hm hst hvp (hL.pl c z ((hC c).pl z hz)) (vc c z hz))
    · have pz := (hC c).pl z hz
      have pw := (hC d).pl w hw
      by_cases hcd : c = d
      · subst hcd
        exact (hL.cp c z w pz pw).2 ((hC c).cp z hz w hw fun h => hn ((kap_SL hM χ hst hs hL c pz pw).2 h))
      · exact hL.cr c d z w hcd pz pw

include hM hm hst hP hs hL hva in
theorem cs_cl (hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) : IsCl χ st m (CStar χ st m i κ C') := by
  refine ⟨cs_pc hM χ hm hst hP hs hL hva fun c => (hC c).1, fun D hD hs' x hx => ?_⟩
  by_cases h : SL χ st m (va χ i) x
  · exact Or.inl h
  · have px := hD.pl x hx
    obtain ⟨c, z, hz, rfl⟩ := (hL.sur x px h).1 (hD.cp _ (hs' (Or.inl (SL_refl χ _))) x hx h)
    refine Or.inr ⟨c, z, cl_mem (hP.irr c) _ (hs c) hm (hC c) hz fun y hy => ?_, rfl⟩
    have py := (hC c).1.pl y hy
    by_cases h1 : SL (pchi χ (P c)) (s' c) m z y
    · exact Or.inl h1
    · exact Or.inr ((hL.cp c z y hz py).1 (hD.cp _ hx _ (hs' (Or.inr ⟨c, y, hy, rfl⟩)) fun h2 => h1 (hL.inj c z y hz py h2)))

/-- the part of a cluster in the component `c` -/
def cpart (χ : Bicolouring cs) (κ : ∀ c, ℤ × P c → ℤ × B) (C : Set (ℤ × B)) (c : Fin r) : Set (ℤ × P c) := {z | IsPl (pchi χ (P c)) z ∧ κ c z ∈ C}

include hM hm hst hP hs hL hva in
theorem cpart_cl {C : Set (ℤ × B)} (hC : IsCl χ st m C) (hv : va χ i ∈ C) (c : Fin r) : IsCl (pchi χ (P c)) (s' c) m (cpart χ κ C c) := by
  refine ⟨⟨fun x hx => hx.1, fun x hx k => ⟨sh_pl' (hP.irr c) _ (hs c) hx.1 k, by rw [hL.sh c x hx.1]; exact hC.1.sh _ hx.2 k⟩,
    fun x hx y hy hn => (hL.cp c x y hx.1 hy.1).1 (hC.1.cp _ hx.2 _ hy.2 fun h => hn (hL.inj c x y hx.1 hy.1 h))⟩, fun D hD hsub z hz => ?_⟩
  have pz := hD.pl z hz
  refine ⟨pz, cl_mem hM χ hst hm hC (hL.pl c z pz) fun y hy => ?_⟩
  have py := hC.1.pl y hy
  by_cases h : SL χ st m (va χ i) y
  · obtain ⟨-, -, -, -, hvp⟩ := va_rep hM χ hm hst i
    exact Or.inr ((cp_SL hM χ hst (SL_refl χ _) h).1 (Cp_symm hM χ hm hst hvp (hL.pl c z pz) ((hL.sur _ (hL.pl c z pz) (hva c z pz)).2 ⟨c, z, pz, rfl⟩)))
  · obtain ⟨d, w, hw, rfl⟩ := (hL.sur y py h).1 (hC.1.cp _ hv y hy h)
    by_cases hcd : c = d
    · subst hcd
      by_cases h1 : SL (pchi χ (P c)) (s' c) m z w
      · exact Or.inl ((kap_SL hM χ hst hs hL c pz hw).2 h1)
      · exact Or.inr ((hL.cp c z w pz hw).2 (hD.cp z hz w (hsub ⟨hw, hy⟩) h1))
    · exact Or.inr (hL.cr c d z w hcd pz hw)

include hM hm hst hP hs hL hva in
theorem cs_part {C : Set (ℤ × B)} (hC : IsCl χ st m C) (hv : va χ i ∈ C) : CStar χ st m i κ (cpart χ κ C) = C := by
  ext x; constructor
  · rintro (⟨k, rfl⟩ | ⟨c, z, hz, rfl⟩); exacts [hC.1.sh _ hv k, hz.2]
  · intro hx
    by_cases h : SL χ st m (va χ i) x
    · exact Or.inl h
    · obtain ⟨c, z, hz, rfl⟩ := (hL.sur x (hC.1.pl x hx) h).1 (hC.1.cp _ hv x hx h)
      exact Or.inr ⟨c, z, ⟨hz, hx⟩, rfl⟩

include hM hm hst hP hs hL hva in
theorem part_cs (hC : ∀ c, IsPC (pchi χ (P c)) (s' c) m (C' c)) : cpart χ κ (CStar χ st m i κ C') = C' := by
  funext c; ext x
  exact ⟨fun h => (cs_iff hM χ hst hP hs hL hva hC c h.1).1 h.2, fun h => ⟨(hC c).pl x h, (cs_iff hM χ hst hP hs hL hva hC c ((hC c).pl x h)).2 h⟩⟩

include hM hm hst hP hs hL in
/-- the clusters of two times correspond -/
theorem cs_Pg {p : ℕ} (hp : p ≤ m) : CStar χ st m i κ (fun c => Pg (pchi χ (P c)) (s' c) m (va χ i).1 p) = Pg χ st m (va χ i).1 p := by
  obtain ⟨-, -, -, -, hvp⟩ := va_rep hM χ hm hst i
  have hva2 : (va χ i).2 = i := by unfold va; split_ifs <;> rfl
  have key : ∀ c (k : P c), (IsPl χ ((va χ i).1, k.1) → κ c ((va χ i).1, k) = ((va χ i).1, k.1)) ∧
      (IsPl χ ((va χ i).1 + 1, k.1) → κ c ((up (pchi χ (P c)) (s' c))^[p] ((va χ i).1 + 1, k)) = (up χ st)^[p] ((va χ i).1 + 1, k.1)) := by
    intro c k
    cases hc : χ.colour i
    · have e : (va χ i).1 = 0 := by unfold va; rw [hc]; rfl
      rw [e]
      exact ⟨fun h => hL.b0 c k (by unfold IsPl at h; dsimp only at h; rw [h]; rfl) 0 (Nat.zero_le m), fun h => (hL.b1 c k (by unfold IsPl at h; dsimp only at h; rw [h]; rfl)).2 p hp⟩
    · have e : (va χ i).1 = -1 := by unfold va; rw [hc]; rfl
      rw [e]
      exact ⟨fun h => (hL.b1 c k (by unfold IsPl at h; dsimp only at h; rw [h]; rfl)).1, fun h => hL.b0 c k (by unfold IsPl at h; dsimp only at h; rw [h]; rfl) p hp⟩
  have col : ∀ {j : B}, IsPl χ ((va χ i).1 + 1, j) → j ≠ i := by
    rintro j hj rfl
    unfold IsPl at hj hvp; dsimp only at hj; rw [hva2] at hvp; rw [hj] at hvp
    have := decide_eq_decide.1 hvp; omega
  have cov : ∀ {j : B}, j ≠ i → ∃ c, j ∈ P c := fun hj => (hP.cover _).1 (by simpa using hj)
  ext x; constructor
  · rintro (h | ⟨c, z, ⟨y, py, hy, k, rfl⟩, rfl⟩)
    · exact ⟨_, hvp, Or.inl rfl, h⟩
    · rw [hL.sh c y py]
      rcases hy with hy | hy
      · obtain ⟨t, k'⟩ := y; dsimp only at hy; subst hy
        rw [(key c k').1 py]
        exact ⟨((va χ i).1, k'.1), py, Or.inl rfl, k, rfl⟩
      · obtain ⟨k', rfl, h2⟩ := tm_up (hP.irr c) (pchi χ (P c)) (hs c) p py hy
        rw [(key c k').2 h2]
        obtain ⟨u1, u2, -⟩ := up_it hM χ hst p ((va χ i).1 + 1, k'.1)
        exact ⟨_, u2 h2, Or.inr u1, k, rfl⟩
  · rintro ⟨y, py, hy, k, rfl⟩
    rcases hy with hy | hy
    · obtain ⟨t, j⟩ := y; dsimp only at hy; subst hy
      by_cases hj : j = i
      · subst hj; left; exact ⟨k, by rw [show ((va χ j).1, j) = va χ j from Prod.ext rfl hva2.symm]⟩
      · obtain ⟨c, hc⟩ := cov hj
        have py' : IsPl (pchi χ (P c)) ((va χ i).1, (⟨j, hc⟩ : P c)) := py
        refine Or.inr ⟨c, shk _ (s' c) m k ((va χ i).1, ⟨j, hc⟩), ⟨((va χ i).1, ⟨j, hc⟩), py', Or.inl rfl, k, rfl⟩, ?_⟩
        rw [hL.sh c _ py', (key c ⟨j, hc⟩).1 py]
    · obtain ⟨j, rfl, h2⟩ := tm_up hM χ hst p py hy
      obtain ⟨c, hc⟩ := cov (col h2)
      obtain ⟨u1, u2, -⟩ := up_it (hP.irr c) (pchi χ (P c)) (hs c) p ((va χ i).1 + 1, ⟨j, hc⟩)
      refine Or.inr ⟨c, shk _ (s' c) m k _, ⟨_, u2 h2, Or.inr u1, k, rfl⟩, ?_⟩
      rw [hL.sh c _ (u2 h2), (key c ⟨j, hc⟩).2 h2]

include hM hm hst hP hs hL hva in
theorem clusters : CLUSTERS cs χ st m i P s' κ := by
  refine ⟨⟨fun C' hC => ⟨cs_cl hM χ hm hst hP hs hL hva hC, Or.inl (SL_refl χ _)⟩, fun C' hC D hD h => ?_, fun C hC => ?_⟩, fun p hp => cs_Pg hM χ hm hst hP hs hL hp⟩
  · rw [← part_cs hM χ hm hst hP hs hL hva fun c => (hC c).1, h, part_cs hM χ hm hst hP hs hL hva fun c => (hD c).1]
  · exact ⟨cpart χ κ C, fun c => cpart_cl hM χ hm hst hP hs hL hva hC.1 hC.2 c, cs_part hM χ hm hst hP hs hL hva hC.1 hC.2⟩

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem fix_om (hM : IsIrreducible M) (χ : Bicolouring cs) (i : B) (w : W) : ρ cs w (ω i) = ω i ↔ w ∈ F16.parabolic cs {j | j ≠ i} := by
  rw [← F49.StabApi.stab_perp cs {j | j ≠ i} w]
  constructor
  · intro h x hx
    have e : x = ip M (simpleRoot i) x • ω i := by
      refine ext_ip cs fun j => ?_
      rw [map_smul, ip_om hM χ, smul_eq_mul]
      by_cases hj : j = i
      · rw [hj, if_pos rfl, mul_one]
      · rw [if_neg hj, mul_zero, ip_gf, hx j hj, mul_zero]
    rw [e, map_smul, h]
  · intro h
    refine h _ fun j hj => ?_
    have h1 := ip_om hM χ i j
    rw [if_neg hj, ip_gf] at h1
    linarith

theorem lv0 (k : B) : lv χ (0, k) = ω k := by unfold lv Fw; simp

theorem lv1 (k : B) : lv χ (1, k) = ρ cs (χ.prod false) (ω k) := by unfold lv Fw; simp

include hM hst in
theorem lv_it (p : ℕ) (x : ℤ × B) : lv χ ((up χ st)^[p] x) = sgv p (lv χ x) := by
  induction p with
  | zero => simp [sgv]
  | succ p ih =>
    rw [Function.iterate_succ_apply', lv_up hM χ hst, ih, sgv_sg, sgv_sg, ← neg_smul]
    congr 1
    have h := Int.even_add_one (n := (p : ℤ))
    unfold sg; push_cast
    by_cases hp : Even (p : ℤ)
    · rw [if_pos hp, if_neg fun h' => h.1 h' hp]
    · rw [if_neg hp, if_pos (h.2 hp), neg_neg]

include hM hm hst in
/-- the vector of the label of `v_i` in the first window -/
theorem lv_va (i : B) : ∃ k : ℤ, 0 ≤ (shk χ st m k (va χ i)).1 ∧ (shk χ st m k (va χ i)).1 ≤ LL - 1 ∧ lv χ (shk χ st m k (va χ i)) = sgv ((m : ℤ) * k) (ω i) := by
  have hL := PERC.LL_ge hM χ hm
  have h2 := PERC.two_h hM χ
  cases hc : χ.colour i
  · refine ⟨0, ?_, ?_, ?_⟩ <;> rw [sh_zero', show va χ i = (0, i) by unfold va; rw [hc]; rfl]
    · dsimp only; omega
    · rw [lv0, mul_zero]; simp [sgv]
  · have e := sh_m1 hM χ hm hst hc
    obtain ⟨u1, -, -⟩ := up_it hM χ hst m (1, i)
    refine ⟨1, ?_, ?_, ?_⟩ <;> rw [show va χ i = (-1, i) by unfold va; rw [hc]; rfl, e]
    · rw [u1]; positivity
    · rw [u1]; unfold Lp; dsimp only; linarith
    · rw [lv_it hM χ hst, mul_one, lv1]
      congr 1
      ext j
      rw [F59.OppAux.prod_coeff]
      have h3 : 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0 := by rw [← ip_om hM χ i j, ip_gf]
      split_ifs with h4
      · rw [h3, if_neg (by rintro rfl; rw [hc] at h4; exact Bool.noConfusion h4), sub_zero]
      · rw [sub_zero]

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))

/-- the vector of a vertex of the component, moved to `W` -/
noncomputable def pv (cs : CoxeterSystem M W) (i : B) (τ : ∀ c, ℤ × P c → ℝ) (g : W) (c : Fin r) (x : ℤ × P c) (y : P c →₀ ℝ) : V := ρ cs g (em (P c) y + τ c x • ω i)

theorem em_sgv (K : Set B) (n : ℤ) (y : K →₀ ℝ) : em K (sgv n y) = sgv n (em K y) := by unfold sgv; split_ifs <;> simp [FUSSLINK.em_neg]

include hL in
theorem pv_sh (g : W) (c : Fin r) {x : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (k : ℤ) (y : P c →₀ ℝ) :
    pv cs i τ g c (shk (pchi χ (P c)) (s' c) m k x) (sgv ((m : ℤ) * k) y) = sgv ((m : ℤ) * k) (pv cs i τ g c x y) := by
  unfold pv
  rw [hL.tw c x hx, em_sgv, sgv_sg, sgv_sg, sgv_sg, ← smul_add, map_smul]

include hL in
/-- the image of a vertex -/
theorem ph_cl (g : W) (c : Fin r) {x : ℤ × P c} (hx : IsPl (pchi χ (P c)) x) (y : P c →₀ ℝ) :
    ph cs i κ τ g c (cl (pchi χ (P c)) (s' c) m x y) = cl χ st m (κ c x) (pv cs i τ g c x y) := by
  ext q; constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, Prod.ext (hL.sh c x hx k) (pv_sh χ hL g c hx k y)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, Prod.ext (hL.sh c x hx k) (pv_sh χ hL g c hx k y)⟩

variable {C' : ∀ c, Set (ℤ × P c)} {y' : ∀ c, ℤ × P c → P c →₀ ℝ} {f' : ∀ c, ℤ → F13.parabolic cs (P c)} {F : ∀ c, Set (Vx (P c))}

include hM hm hst hP hs hL hva in
/-- **the facet at `g v_i` with its vectors** -/
theorem star_fct (hF : ∀ c, Fct (pchi χ (P c)) (s' c) m (C' c) (y' c) (f' c) (F c)) (g : W) {w : W} (hw : w ∈ F16.parabolic cs {j | j ≠ i}) (hu : Pts cs w fun c => f' c 0) :
    ∃ y f, Fct χ st m (CStar χ st m i κ C') y f (Star χ st m i κ τ g F) ∧ f 0 = g * w ∧ y (va χ i) = ρ cs g (ω i) ∧ ∀ c, ∀ x ∈ C' c, y (κ c x) = pv cs i τ g c x (y' c x) := by
  have hC := cs_cl hM χ hm hst hP hs hL hva fun c => (hF c).clu
  obtain ⟨y, f, h, h0⟩ := fct_ex hM χ hm hst hC (g * w) 0
  have fw := (fix_om hM χ i w).2 hw
  have hvC : va χ i ∈ CStar χ st m i κ C' := Or.inl (SL_refl χ _)
  have e1 : y (va χ i) = ρ cs g (ω i) := by
    obtain ⟨k, k1, k2, k3⟩ := lv_va hM χ hm hst i
    have h1 := h.el 0 _ ((mem_Wn χ).2 ⟨hC.1.sh _ hvC k, k1, by rw [zero_add]; exact k2⟩)
    rw [k3, h0, tw_all hM χ hst hC.1 h.tw hvC, sgv_sg, sgv_sg, map_smul, rho_mul, fw] at h1
    exact smul_right_injective _ (sg_ne _) h1
  have e2 : ∀ c, ∀ x ∈ C' c, y (κ c x) = pv cs i τ g c x (y' c x) := by
    intro c x hx
    have px := (hF c).clu.1.pl x hx
    obtain ⟨k, k1, k2⟩ := win_ex (hP.irr c) (pchi χ (P c)) (st := s' c) (m := m) 0 x
    have hx' := (hF c).clu.1.sh x hx k
    have px' := (hF c).clu.1.pl _ hx'
    obtain ⟨l1, l2, l3⟩ := hL.lv c _ px' k1 (by linarith)
    have h1 := h.el 0 (κ c (shk (pchi χ (P c)) (s' c) m k x)) ((mem_Wn χ).2 ⟨Or.inr ⟨c, _, hx', rfl⟩, l1, by rw [zero_add]; exact l2⟩)
    have h2 := (hF c).el 0 _ ((mem_Wn _).2 ⟨hx', k1, k2⟩)
    rw [l3, h0, rho_mul, map_add, map_smul, fw, hu c, ← h2, hL.sh c x px, tw_all hM χ hst hC.1 h.tw (Or.inr ⟨c, x, hx, rfl⟩), tw_all (hP.irr c) _ (hs c) (hF c).clu.1 (hF c).tw hx] at h1
    change _ = pv cs i τ g c _ _ at h1
    rw [pv_sh χ hL g c px k, sgv_sg, sgv_sg] at h1
    exact smul_right_injective _ (sg_ne _) h1
  refine ⟨y, f, ⟨h.clu, fun v => ?_, h.tw, h.el⟩, h0, e1, e2⟩
  constructor
  · rintro (rfl | ⟨c, e, he, rfl⟩)
    · exact ⟨_, hvC, by rw [e1]; rfl⟩
    · obtain ⟨x, hx, rfl⟩ := ((hF c).vec e).1 he
      exact ⟨κ c x, Or.inr ⟨c, x, hx, rfl⟩, by rw [ph_cl χ hL g c ((hF c).clu.1.pl x hx), e2 c x hx]⟩
  · rintro ⟨a, ⟨k, rfl⟩ | ⟨c, x, hx, rfl⟩, rfl⟩
    · left; rw [tw_all hM χ hst hC.1 h.tw hvC, cl_sh hM χ hst, e1]; rfl
    · exact Or.inr ⟨c, _, ((hF c).vec _).2 ⟨x, hx, rfl⟩, by rw [ph_cl χ hL g c ((hF c).clu.1.pl x hx), e2 c x hx]⟩

include hM hm hP hs in
theorem fam_ex (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) : ∃ (C' : ∀ c, Set (ℤ × P c)) (y' : ∀ c, ℤ × P c → P c →₀ ℝ) (f' : ∀ c, ℤ → F13.parabolic cs (P c)),
    ∀ c, Fct (pchi χ (P c)) (s' c) m (C' c) (y' c) (f' c) (F c) := by
  have : ∀ c, ∃ (C : Set (ℤ × P c)) (y : ℤ × P c → P c →₀ ℝ) (f : ℤ → F13.parabolic cs (P c)), Fct (pchi χ (P c)) (s' c) m C y f (F c) := fun c => by
    obtain ⟨C, g, hC, h⟩ := hF c
    obtain ⟨y, f, h1, -⟩ := fct_ex (hP.irr c) _ hm (hs c) hC g 0
    exact ⟨C, y, f, h ▸ h1⟩
  choose C' y' f' h using this
  exact ⟨C', y', f', h⟩

include hP in
theorem glue_ex' (u : ∀ c, F13.parabolic cs (P c)) : ∃ w ∈ F16.parabolic cs {j | j ≠ i}, Pts cs w u := by
  obtain ⟨w, h1, h2⟩ := FUSSLINK.glue_ex hP u
  exact ⟨w, by rwa [show {j : B | j ∉ ({i} : Finset B)} = {j | j ≠ i} by ext j; simp] at h1, h2⟩

include hP in
theorem split_ex' {w : W} (hw : w ∈ F16.parabolic cs {j | j ≠ i}) : ∃ u : ∀ c, F13.parabolic cs (P c), Pts cs w u :=
  FUSSLINK.split_ex hP (by rwa [show {j : B | j ∉ ({i} : Finset B)} = {j | j ≠ i} by ext j; simp])

include hM hm hst hP hs hL hva in
/-- the facet of a family of facets, with all data -/
theorem star_ex (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W) : ∃ (C' : ∀ c, Set (ℤ × P c)) (y' : ∀ c, ℤ × P c → P c →₀ ℝ) (f' : ∀ c, ℤ → F13.parabolic cs (P c)) (y : ℤ × B → V) (f : ℤ → W), (∀ c, Fct (pchi χ (P c)) (s' c) m (C' c) (y' c) (f' c) (F c)) ∧
    Fct χ st m (CStar χ st m i κ C') y f (Star χ st m i κ τ g F) ∧ y (va χ i) = ρ cs g (ω i) ∧ ∀ c, ∀ x ∈ C' c, y (κ c x) = pv cs i τ g c x (y' c x) := by
  obtain ⟨C', y', f', h⟩ := fam_ex hM χ hm hP hs hF
  obtain ⟨w, hw, hu⟩ := glue_ex' hP fun c => f' c 0
  obtain ⟨y, f, h1, -, h2, h3⟩ := star_fct hM χ hm hst hP hs hL hva h g hw hu
  exact ⟨C', y', f', y, f, h, h1, h2, h3⟩

theorem em_inj (K : Set B) {x y : K →₀ ℝ} (h : em K x = em K y) : x = y := by ext j; rw [← FUSSLINK.em_at, ← FUSSLINK.em_at, h]

theorem pv_inj (g : W) (c : Fin r) (x : ℤ × P c) {y z : P c →₀ ℝ} (h : pv cs i τ g c x y = pv cs i τ g c x z) : y = z := by
  have h1 := congrArg (ρ cs g⁻¹) h
  unfold pv at h1
  rw [← rho_mul, ← rho_mul, inv_mul_cancel, rho_one, rho_one] at h1
  exact em_inj _ (add_right_cancel h1)

include hM hm hst hP hs hL hva in
theorem star_iff (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W) (c : Fin r) {v : Vx (P c)} (hv : v ∈ Vtx (pchi χ (P c)) (s' c) m) : ph cs i κ τ g c v ∈ Star χ st m i κ τ g F ↔ v ∈ F c := by
  refine ⟨fun h => ?_, fun h => Or.inr ⟨c, v, h, rfl⟩⟩
  obtain ⟨C', y', f', y, f, h1, h2, h3, h4⟩ := star_ex hM χ hm hst hP hs hL hva hF g
  obtain ⟨x, u, px, rfl⟩ := hv
  rw [ph_cl χ hL g c px] at h
  obtain ⟨a, ha, e⟩ := (h2.vec _).1 h
  obtain ⟨k, rfl, e2⟩ := (cl_iff hM χ hst).1 e
  have hx : κ c x ∈ CStar χ st m i κ C' := by have := h2.clu.1.sh _ ha (-k); rwa [sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
  have hx' := (cs_iff hM χ hst hP hs hL hva (fun c => (h1 c).clu.1) c px).1 hx
  rw [tw_all hM χ hst h2.clu.1 h2.tw hx, h4 c x hx', sgv_sg, sgv_sg] at e2
  have e3 := pv_inj g c x (smul_right_injective _ (sg_ne _) e2)
  exact ((h1 c).vec _).2 ⟨x, hx', by rw [e3]⟩

theorem fcs_vtx {A : Set (Vx B)} (hA : A ∈ Fcs χ st m) {v : Vx B} (hv : v ∈ A) : v ∈ Vtx χ st m := by
  obtain ⟨C, g, hC, rfl⟩ := hA
  obtain ⟨a, ha, rfl⟩ := hv
  exact ⟨a, g, hC.1.pl a ((mem_Wn χ).1 ha).1, rfl⟩

include hL hst hM in
theorem ph_ne (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x)) (g : W) (c : Fin r) {v : Vx (P c)} (hv : v ∈ Vtx (pchi χ (P c)) (s' c) m) : ph cs i κ τ g c v ≠ vt χ st m i g := by
  obtain ⟨x, u, px, rfl⟩ := hv
  rw [ph_cl χ hL g c px]
  intro h
  obtain ⟨k, hk, -⟩ := (cl_iff hM χ hst).1 h.symm
  exact hva c x px ⟨k, hk⟩

include hM hm hst hP hs hL hva in
theorem star_mem (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W) : Star χ st m i κ τ g F ∈ Fcs χ st m ∧ vt χ st m i g ∈ Star χ st m i κ τ g F := by
  obtain ⟨C', y', f', y, f, h1, h2, h3, h4⟩ := star_ex hM χ hm hst hP hs hL hva hF g
  exact ⟨⟨_, _, h2.clu, fct_fac hM χ hm hst h2 0⟩, Or.inl rfl⟩

include hM hm hst hP hs hL hva in
theorem star_inj {F₁ F₂ : ∀ c, Set (Vx (P c))} (h1 : ∀ c, F₁ c ∈ Fcs (pchi χ (P c)) (s' c) m) (h2 : ∀ c, F₂ c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W)
    (h : Star χ st m i κ τ g F₁ = Star χ st m i κ τ g F₂) : F₁ = F₂ := by
  funext c; ext v
  constructor
  · intro hv
    have := fcs_vtx _ (h1 c) hv
    exact (star_iff hM χ hm hst hP hs hL hva h2 g c this).1 (h ▸ (star_iff hM χ hm hst hP hs hL hva h1 g c this).2 hv)
  · intro hv
    have := fcs_vtx _ (h2 c) hv
    exact (star_iff hM χ hm hst hP hs hL hva h1 g c this).1 (h ▸ (star_iff hM χ hm hst hP hs hL hva h2 g c this).2 hv)

include hM hm hst hP hs hL hva in
theorem star_fac {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hw : w ∈ F16.parabolic cs {j | j ≠ i}) (hu : Pts cs w u) (g : W) (hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) :
    Star χ st m i κ τ g (fun c => fac (pchi χ (P c)) (s' c) m (C' c) (u c) 0) = fac χ st m (CStar χ st m i κ C') (g * w) 0 := by
  have : ∀ c, ∃ y f, Fct (pchi χ (P c)) (s' c) m (C' c) y f (fac (pchi χ (P c)) (s' c) m (C' c) (u c) 0) ∧ f 0 = u c := fun c => fct_ex (hP.irr c) _ hm (hs c) (hC c) (u c) 0
  choose y' f' h h' using this
  obtain ⟨y, f, h1, h2, -⟩ := star_fct hM χ hm hst hP hs hL hva h g hw (by rw [show (fun c => f' c 0) = u from funext h']; exact hu)
  rw [fct_fac hM χ hm hst h1 0, h2]

include hM hm hst hP hs hL hva in
theorem star_sur {A : Set (Vx B)} (hA : A ∈ Fcs χ st m) (g : W) (hv : vt χ st m i g ∈ A) : ∃ F, (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ Star χ st m i κ τ g F = A := by
  obtain ⟨C, g0, hC, rfl⟩ := hA
  obtain ⟨y, f, h, h0⟩ := fct_ex hM χ hm hst hC g0 0
  obtain ⟨a, ha, e⟩ := (h.vec _).1 hv
  obtain ⟨k, hk, e2⟩ := (cl_iff hM χ hst).1 e.symm
  have hvC : va χ i ∈ C := by rw [hk]; exact hC.1.sh a ha k
  have hy : y (va χ i) = ρ cs g (ω i) := by rw [hk, tw_all hM χ hst hC.1 h.tw ha, ← e2]
  obtain ⟨l, l1, l2, l3⟩ := lv_va hM χ hm hst i
  have h1 := h.el 0 _ ((mem_Wn χ).2 ⟨hC.1.sh _ hvC l, l1, by rw [zero_add]; exact l2⟩)
  rw [l3, h0, tw_all hM χ hst hC.1 h.tw hvC, hy, sgv_sg, sgv_sg, map_smul] at h1
  have h2 := smul_right_injective _ (sg_ne _) h1
  have hw : g⁻¹ * g0 ∈ F16.parabolic cs {j | j ≠ i} := (fix_om hM χ i _).1 (by rw [rho_mul, ← h2, ← rho_mul, inv_mul_cancel, rho_one])
  obtain ⟨u, hu⟩ := split_ex' hP hw
  have hC' := fun c => cpart_cl hM χ hm hst hP hs hL hva hC hvC c
  refine ⟨fun c => fac (pchi χ (P c)) (s' c) m (cpart χ κ C c) (u c) 0, fun c => ⟨_, _, hC' c, rfl⟩, ?_⟩
  rw [star_fac hM χ hm hst hP hs hL hva hw hu g hC', cs_part hM χ hm hst hP hs hL hva hC hvC, mul_inv_cancel_left]

theorem ph_W {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (ω i) = ω i) (hu : Pts cs w u) (g : W) (c : Fin r) (v : Vx (P c)) :
    ph cs i κ τ (g * w) c v = ph cs i κ τ g c (Wa (pcs cs (P c)) (u c) v) := by
  unfold ph Wa
  rw [Set.image_image]
  refine Set.image_congr fun q _ => ?_
  unfold pm; dsimp only
  rw [rho_mul, map_add, map_smul, hfix, hu c]

theorem star_W (hM : IsIrreducible M) {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hw : w ∈ F16.parabolic cs {j | j ≠ i}) (hu : Pts cs w u) (g : W) (F : ∀ c, Set (Vx (P c))) :
    Star χ st m i κ τ (g * w) F = Star χ st m i κ τ g fun c => Wa (pcs cs (P c)) (u c) '' F c := by
  have hfix := (fix_om hM χ i w).2 hw
  unfold Star
  congr 1
  · unfold vt; rw [rho_mul, hfix]
  · ext v; constructor
    · rintro ⟨c, e, he, rfl⟩; exact ⟨c, _, ⟨e, he, rfl⟩, ph_W hfix hu g c e⟩
    · rintro ⟨c, _, ⟨e, he, rfl⟩, rfl⟩; exact ⟨c, e, he, (ph_W hfix hu g c e).symm⟩

include hM hm hst hP hs hL hva in
theorem facets : FACETS cs χ st m i P s' κ τ := fun g =>
  ⟨⟨fun F hF => star_mem hM χ hm hst hP hs hL hva hF g, fun F₁ h1 F₂ h2 h => star_inj hM χ hm hst hP hs hL hva h1 h2 g h, fun A hA => star_sur hM χ hm hst hP hs hL hva hA.1 g hA.2⟩,
    fun F hF => ⟨fun c v hv => star_iff hM χ hm hst hP hs hL hva hF g c hv, fun c v hv => ph_ne hM χ hst hL hva g c (fcs_vtx _ (hF c) hv)⟩,
    fun w u hw hu => ⟨fun C' hC => star_fac hM χ hm hst hP hs hL hva hw hu g hC, fun F _ => star_W χ hM hw hu g F⟩⟩

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section One

variable {C D D' : Set (ℤ × B)} {A A' A₁ A₂ : Set (Vx B)} {y y' z z' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

theorem fct_ext (h : Fct χ st m C y f A) (h' : Fct χ st m C y' f' A') (e : ∀ a ∈ C, y a = y' a) : A = A' := by
  ext v; rw [h.vec, h'.vec]
  exact exists_congr fun a => and_congr_right fun ha => by rw [e a ha]

include hM hm hst in
/-- the functional that is `1` at the vector of the label `x` and `0` at the vectors of the other labels of the facet -/
theorem dual_ex (h : Fct χ st m C y f A) {x : ℤ × B} (hx : x ∈ C) : ∃ φ : V →ₗ[ℝ] ℝ, φ (y x) = 1 ∧ ∀ a ∈ C, ¬ SL χ st m x a → φ (y a) = 0 := by
  have hLp := L_pos hM χ (m := m)
  have hxW : x ∈ Wn χ m C x.1 := (mem_Wn χ).2 ⟨hx, le_rfl, by omega⟩
  have h1 := l_li hM χ (Wn_Cmp hM χ h.clu.1 x.1)
  haveI : Nonempty (Wn χ m C x.1) := ⟨⟨x, hxW⟩⟩
  let bs := basisOfLinearIndependentOfCardEqFinrank h1 (by simp [cl_card hM χ hm hst h.clu x.1])
  have hb : ∀ a : Wn χ m C x.1, bs a = lv χ (a : ℤ × B) := fun a => by simp [bs]
  refine ⟨(bs.coord ⟨x, hxW⟩).comp (ρ cs (f x.1)⁻¹), ?_, fun a ha hn => ?_⟩
  · rw [LinearMap.comp_apply, h.el x.1 x hxW, rho_inv, ← hb ⟨x, hxW⟩, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  · obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) x.1 a
    have ha' : shk χ st m k a ∈ Wn χ m C x.1 := (mem_Wn χ).2 ⟨h.clu.1.sh a ha k, hk⟩
    have hne : (⟨shk χ st m k a, ha'⟩ : Wn χ m C x.1) ≠ ⟨x, hxW⟩ := fun e => hn (SL_symm hM χ hst ⟨k, (congrArg Subtype.val e).symm⟩)
    have e1 : ((bs.coord ⟨x, hxW⟩).comp (ρ cs (f x.1)⁻¹)) (y (shk χ st m k a)) = 0 := by
      rw [LinearMap.comp_apply, h.el x.1 _ ha', rho_inv, ← hb ⟨_, ha'⟩, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hne]
    rw [tw_all hM χ hst h.clu.1 h.tw ha, sgv_sg, map_smul, smul_eq_mul] at e1
    exact (mul_eq_zero.1 e1).resolve_left (sg_ne _)

theorem sg_pm (n : ℤ) : sg n = 1 ∨ sg n = -1 := by unfold sg; split_ifs <;> simp

include hM hst in
/-- the value of a functional on a sum over the labels, when it sees only the label of `x` -/
theorem sum_dual (hC : IsPC χ st m C) (hy : Tws χ st m C y) {N : Set (ℤ × B)} (hN : IsPC χ st m N) (hNC : N ⊆ C) (hc : ∀ e ∈ N, c₀ (shk χ st m 1 e) = c₀ e) {x : ℤ × B} (hx : x ∈ N) (s : ℤ)
    (φ : V →ₗ[ℝ] ℝ) (h1 : φ (y x) = 1) (h2 : ∀ a ∈ N, ¬ SL χ st m x a → φ (y a) = 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ φ (∑ e ∈ Wn χ m N s, c₀ e • y e) = ε * c₀ x := by
  obtain ⟨k, hk⟩ := win_ex hM χ (st := st) (m := m) s x
  have hk' : shk χ st m k x ∈ Wn χ m N s := (mem_Wn χ).2 ⟨hN.sh x hx k, hk⟩
  refine ⟨_, sg_pm ((m : ℤ) * k), ?_⟩
  rw [map_sum, Finset.sum_eq_single_of_mem _ hk']
  · rw [map_smul, tw_all hM χ hst hC hy (hNC hx), sgv_sg, map_smul, h1, TUBE.lab_all hM χ hst hN hc hx k]; simp only [smul_eq_mul]; ring
  · intro e he hne
    have he' := (mem_Wn χ).1 he
    rw [map_smul, h2 e he'.1 fun h => hne (win_ne hM χ he'.2 hk (SL_trans hM χ hst (SL_symm hM χ hst h) ⟨k, rfl⟩)), smul_zero]

include hM hm hst in
/-- the relation of a wall in the vectors of the facets -/
theorem wd_rel {v v' : Vx B} {c : Vx B → ℝ} (h : TUBE.WD χ st m A A' v v' c C D b b' c₀ y y' f f') : y b + y' b' = ∑ e ∈ Wn χ m (Rem χ st m C b) b.1, c₀ e • y e := by
  have hLL := PERC.LL_ge hM χ hm
  obtain ⟨h1, h2, h3, h4, h5⟩ := TUBE.wc_facts hM χ hm hst h.wc
  have a1 := h.wc.nx.lo
  have a2 := h.wc.nx.hi
  rw [h.fa.el b.1 b ((mem_Wn χ).2 ⟨h.wc.mem, le_rfl, by omega⟩), h.fa'.el b.1 b' ((mem_Wn χ).2 ⟨h2, by omega, by omega⟩), h.el, ← map_add, h.wc.lr, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (mem_Wn χ).1 he
  rw [map_smul, h.fa.el b.1 e ((mem_Wn χ).2 ⟨he'.1.1, he'.2⟩)]

theorem pm_eq {ε ε' a a' : ℝ} (h : ε = 1 ∨ ε = -1) (h' : ε' = 1 ∨ ε' = -1) (ha : 0 ≤ a) (ha' : 0 ≤ a') (e : ε * a = ε' * a') : a = a' := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> linarith

include hM hm hst in
/-- the next facet at a vertex, its new vertex and the coefficients are determined -/
theorem wallF_uniq {v v₁ v₂ : Vx B} {c₁ c₂ : Vx B → ℝ} (h : WallF χ st m A A₁ v v₁ c₁) (h' : WallF χ st m A A₂ v v₂ c₂) : A₂ = A₁ ∧ v₂ = v₁ ∧ ∀ e ∈ A, e ≠ v → c₂ e = c₁ e := by
  obtain rfl := TUBE.next_uniq hM χ hm hst h h'
  have w1 := TUBE.wall1 hM χ hm hst h
  have w2 := TUBE.wall1 hM χ hm hst h'
  have hv : v₂ = v₁ := by
    by_contra hne
    exact w2.2.2.2.1 ((w1.2.2.2.2 v₂).2 ⟨w2.2.1, hne⟩).1
  subst hv
  refine ⟨rfl, rfl, fun e he hne => ?_⟩
  obtain ⟨C, C', b, b', c₀, y, y', f, f', h⟩ := TUBE.wd_of hM χ hm hst h
  obtain ⟨D, D', d, d', c₀', z, z', g, g', h'⟩ := TUBE.wd_of hM χ hm hst h'
  obtain ⟨rfl, e1, rfl⟩ := fct_uniq hM χ hm hst h.fa h'.fa
  obtain ⟨rfl, e2, rfl⟩ := fct_uniq hM χ hm hst h.fa' h'.fa'
  have hbd : SL χ st m b d := (TUBE.vtx_iff hM χ hst h.fa h.wc.mem).1 (by rw [← h.hv, h'.hv, e1 d h'.wc.mem])
  have hR := TUBE.rem_SL (C := C) hM χ hst hbd
  have F := TUBE.wc_facts hM χ hm hst h.wc
  have hbd' : SL χ st m b' d' := (TUBE.vtx_iff hM χ hst h.fa' F.2.1).1 (by rw [← h.hv', h'.hv', e2 d' (TUBE.wc_facts hM χ hm hst h'.wc).2.1])
  obtain ⟨l, hl⟩ := hbd'
  obtain ⟨x, hx, rfl⟩ := (TUBE.wd_oth hM χ hm hst h.fa h.wc.mem e).1 ⟨he, by rw [← h.hv]; exact hne⟩
  have hx' : x ∈ Rem χ st m C d := by rw [hR]; exact hx
  rw [h.hc x hx, e1 x hx.1, h'.hc x hx']
  obtain ⟨φ, p1, p2⟩ := dual_ex hM χ hm hst h.fa hx.1
  have hN := rem_pc hM χ hst h.fa.clu.1 b
  have hN' := rem_pc hM χ hst h.fa.clu.1 d
  have r1 := congrArg φ (wd_rel hM χ hm hst h)
  have r2 := congrArg φ (wd_rel hM χ hm hst h')
  obtain ⟨ε, k1, k2⟩ := sum_dual hM χ hst h.fa.clu.1 h.fa.tw hN (fun _ h => h.1) h.wc.sh hx b.1 φ p1 fun a ha hn => p2 a ha.1 hn
  obtain ⟨ε', k1', k2'⟩ := sum_dual hM χ hst h.fa.clu.1 h'.fa.tw hN' (fun _ h => h.1) h'.wc.sh hx' d.1 φ (by rw [← e1 x hx.1]; exact p1) fun a ha hn => by rw [← e1 a ha.1]; exact p2 a ha.1 hn
  have s1 : φ (y b) = 0 := p2 b h.wc.mem fun q => hx.2 (SL_symm hM χ hst q)
  have s2 : φ (z d) = 0 := by rw [← e1 d h'.wc.mem]; exact p2 d h'.wc.mem fun q => hx'.2 (SL_symm hM χ hst q)
  have s3 : φ (z' d') = sg ((m : ℤ) * l) * φ (y' b') := by
    rw [← e2 d' (TUBE.wc_facts hM χ hm hst h'.wc).2.1, hl, tw_all hM χ hst F.1.1 h.fa'.tw F.2.1, sgv_sg, map_smul, smul_eq_mul]
  rw [k2, map_add, s1, zero_add] at r1
  rw [k2', map_add, s2, zero_add, s3, r1, ← mul_assoc] at r2
  refine (pm_eq (ε := sg ((m : ℤ) * l) * ε) (ε' := ε') ?_ k1' (h.wc.nn x hx) (h'.wc.nn x hx') r2).symm
  rcases sg_pm ((m : ℤ) * l) with q | q <;> rcases k1 with rfl | rfl <;> rw [q] <;> norm_num

end One

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem om_ne (hM : IsIrreducible M) (χ : Bicolouring cs) (i : B) : ω i i ≠ 0 := by
  have h0 : ω i ≠ 0 := fun h => by have := ip_om hM χ i i; rw [h, map_zero, if_pos rfl] at this; exact zero_ne_one this
  have := VIII11M.ip_pos (cs := cs) h0
  rw [ip_x_om hM χ] at this; exact this.ne'

/-- `v ↦` the part of `g⁻¹ v` in the span of the simple roots of `K`, along `ω_i` -/
noncomputable def prj (cs : CoxeterSystem M W) (i : B) (g : W) (K : Set B) : V →ₗ[ℝ] (K →₀ ℝ) :=
  (Finsupp.lsubtypeDomain K).comp ((LinearMap.id - (Finsupp.lapply i : V →ₗ[ℝ] ℝ).smulRight ((ω i i)⁻¹ • ω i)).comp (ρ cs g⁻¹))

theorem prj_at (i : B) (g : W) (K : Set B) (v : V) (j : K) : prj cs i g K v j = ρ cs g⁻¹ v j.1 - ρ cs g⁻¹ v i * ((ω i i)⁻¹ * ω i j.1) := by
  simp [prj, Finsupp.lsubtypeDomain]

theorem prj_om (hM : IsIrreducible M) (χ : Bicolouring cs) (i : B) (g : W) (K : Set B) : prj cs i g K (ρ cs g (ω i)) = 0 := by
  ext j; rw [prj_at, rho_inv, ← mul_assoc, mul_inv_cancel₀ (om_ne hM χ i)]; simp

section Uni

variable {C D : Set (ℤ × B)} {A A' : Set (Vx B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {N : Set (ℤ × B)} {b : ℤ × B}

include hM hm hst in
/-- two facets over one cluster `D` with the same vectors at the labels other than `b`, and with vectors at `b` that differ by an element of their span, are equal -/
theorem same_fct (h : Fct χ st m D y f A) (h' : Fct χ st m D y' f' A') (hb : b ∈ D) (hN : ∀ a ∈ D, ¬ SL χ st m b a → y' a = y a)
    (hd : y' b - y b ∈ Submodule.span ℝ {v | ∃ a ∈ D, ¬ SL χ st m b a ∧ v = y a}) : A' = A := by
  obtain ⟨w, -, hw⟩ := TUBE.two_fct hM χ hm hst h h'
  have h1 : ∀ v ∈ Submodule.span ℝ {v | ∃ a ∈ D, ¬ SL χ st m b a ∧ v = y a}, ρ cs w v = v := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨a, ha, hn, rfl⟩ := hv; rw [← hw a ha, hN a ha hn]
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv]
    | smul r v _ hv => rw [map_smul, hv]
  have h2 : y' b - y b = 0 := by
    by_contra hne
    have h3 := VIII11M.ip_pos (cs := cs) hne
    have h4 : ip M (y' b) (y' b - y b) = ip M (y b) (y' b - y b) := by
      calc ip M (y' b) (y' b - y b) = ip M (ρ cs w (y b)) (ρ cs w (y' b - y b)) := by rw [h1 _ hd, ← hw b hb]
        _ = _ := by rw [ip_rho]
    have h5 : ip M (y' b - y b) (y' b - y b) = ip M (y' b) (y' b - y b) - ip M (y b) (y' b - y b) := by rw [← LinearMap.sub_apply, ← map_sub]
    rw [h5, h4, sub_self] at h3
    exact lt_irrefl _ h3
  refine fct_ext χ h' h fun a ha => ?_
  by_cases hn : SL χ st m b a
  · obtain ⟨k, rfl⟩ := hn
    rw [tw_all hM χ hst h.clu.1 h'.tw hb, tw_all hM χ hst h.clu.1 h.tw hb, sub_eq_zero.1 h2]
  · exact hN a ha hn

include hM hm hst in
/-- two labels that complete `N` to a cluster are not compatible -/
theorem flip_nc {p q : ℤ × B} (hp : IsCl χ st m (Add χ st m N p)) (hq : IsCl χ st m (Add χ st m N q)) (hn : q ∉ N) : ¬ Cp χ st m p q := by
  intro H
  have mp : p ∈ Add χ st m N p := Or.inr (SL_refl χ p)
  have mq : q ∈ Add χ st m N q := Or.inr (SL_refl χ q)
  have pp := hp.1.pl p mp
  have pq := hq.1.pl q mq
  have H' := Cp_symm hM χ hm hst pp pq H
  rcases cl_mem hM χ hst hm hp pq (fun a ha => by
    rcases ha with ha | ha
    · by_cases h : SL χ st m q a
      · exact Or.inl h
      · exact Or.inr (hq.1.cp q mq a (Or.inl ha) h)
    · exact Or.inr ((cp_SL hM χ hst (SL_refl χ q) ha).1 H')) with h | h
  · exact hn h
  · exact cp_self hM χ hst h H

include hM hst in
theorem wallF_congr {v v' : Vx B} {c c' : Vx B → ℝ} (h : WallF χ st m A A' v v' c) (e : ∀ a ∈ A, a ≠ v → c' a = c a) : WallF χ st m A A' v v' c' := by
  obtain ⟨C, C', b, b', c₀, g, h, rfl, rfl, rfl, rfl, hc⟩ := h
  refine ⟨C, C', b, b', c₀, g, h, rfl, rfl, rfl, rfl, fun a ha => ?_⟩
  have h1 := (mem_Wn χ).1 ha
  rw [← hc a ha]
  refine e _ ⟨a, (mem_Wn χ).2 ⟨h1.1.1, h1.2⟩, rfl⟩ fun h2 => ?_
  obtain ⟨k, hk, -⟩ := (cl_iff hM χ hst).1 h2.symm
  exact h1.1.2 ⟨k, hk⟩

end Uni

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))

variable {C' : ∀ c, Set (ℤ × P c)} {F : ∀ c, Set (Vx (P c))}

include hP in
theorem prj_pv (hM : IsIrreducible M) (χ : Bicolouring cs) (g : W) (c : Fin r) (x : ℤ × P c) (y : P c →₀ ℝ) : prj cs i g (P c) (pv cs i τ g c x y) = y := by
  unfold pv
  rw [map_add, map_smul, map_add, map_smul, prj_om hM χ, smul_zero, add_zero]
  ext j; rw [prj_at, rho_inv, FUSSLINK.em_at, FUSSLINK.em_off _ (ni hP c), zero_mul, sub_zero]

include hP in
theorem prj_pv' (hM : IsIrreducible M) (χ : Bicolouring cs) (g : W) {c d : Fin r} (hcd : c ≠ d) (x : ℤ × P d) (y : P d →₀ ℝ) : prj cs i g (P c) (pv cs i τ g d x y) = 0 := by
  unfold pv
  rw [map_add, map_smul, map_add, map_smul, prj_om hM χ, smul_zero, add_zero]
  ext j; rw [prj_at, rho_inv, FUSSLINK.em_off _ (ni hP d), FUSSLINK.em_off _ fun h => Set.disjoint_left.1 (hP.disj c d hcd) j.2 h]; simp

include hM hst hP hs hL hva in
/-- the component `c` of a flip place of the component `c` -/
theorem cpart_add (hC : ∀ c, IsPC (pchi χ (P c)) (s' c) m (C' c)) (c : Fin r) {b₁ : ℤ × P c} (hb : b₁ ∈ C' c) {z : ℤ × P c} (hz : IsPl (pchi χ (P c)) z) :
    cpart χ κ (Add χ st m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) (κ c z)) = Function.update C' c (Add (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) z) := by
  have pb := (hC c).pl _ hb
  funext d; ext x
  by_cases hd : d = c
  · subst hd
    rw [Function.update_self]
    constructor
    · rintro ⟨px, ⟨h1, h2⟩ | h⟩
      · exact Or.inl ⟨(cs_iff hM χ hst hP hs hL hva hC d px).1 h1, fun h => h2 ((kap_SL hM χ hst hs hL d pb px).2 h)⟩
      · exact Or.inr ((kap_SL hM χ hst hs hL d hz px).1 h)
    · rintro (⟨h1, h2⟩ | h)
      · have px := (hC d).pl _ h1
        exact ⟨px, Or.inl ⟨(cs_iff hM χ hst hP hs hL hva hC d px).2 h1, fun h => h2 ((kap_SL hM χ hst hs hL d pb px).1 h)⟩⟩
      · have px : IsPl (pchi χ (P d)) x := by obtain ⟨k, rfl⟩ := h; exact sh_pl' (hP.irr d) _ (hs d) hz k
        exact ⟨px, Or.inr ((kap_SL hM χ hst hs hL d hz px).2 h)⟩
  · rw [Function.update_of_ne hd]
    constructor
    · rintro ⟨px, ⟨h1, -⟩ | h⟩
      · exact (cs_iff hM χ hst hP hs hL hva hC d px).1 h1
      · exact absurd h (hL.dis c d z x (Ne.symm hd) hz px)
    · intro h1
      have px := (hC d).pl _ h1
      exact ⟨px, Or.inl ⟨(cs_iff hM χ hst hP hs hL hva hC d px).2 h1, hL.dis c d b₁ x (Ne.symm hd) pb px⟩⟩

include hM hm hst hP hs hL hva in
theorem cs_upd (hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) (c : Fin r) {b₁ : ℤ × P c} (hb : b₁ ∈ C' c) {z : ℤ × P c} (hz : IsPl (pchi χ (P c)) z)
    (hD : IsCl (pchi χ (P c)) (s' c) m (Add (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) z)) :
    CStar χ st m i κ (Function.update C' c (Add (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) z)) = Add χ st m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) (κ c z) := by
  have pb := (hC c).1.pl _ hb
  have e := cpart_add hM χ hst hP hs hL hva (fun c => (hC c).1) c hb hz
  ext x; constructor
  · rintro (h | ⟨d, w, hw, rfl⟩)
    · exact Or.inl ⟨Or.inl h, fun h' => hva c b₁ pb (SL_trans hM χ hst h (SL_symm hM χ hst h'))⟩
    · rw [← e] at hw; exact hw.2
  · rintro (⟨h | ⟨d, w, hw, rfl⟩, h2⟩ | ⟨k, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨d, w, ?_, rfl⟩
      rw [← e]; exact ⟨(hC d).1.pl w hw, Or.inl ⟨Or.inr ⟨d, w, hw, rfl⟩, h2⟩⟩
    · refine Or.inr ⟨c, shk _ (s' c) m k z, ?_, (hL.sh c z hz k).symm⟩
      rw [Function.update_self]; exact Or.inr ⟨k, rfl⟩

include hM hm hst hP hs hL hva in
/-- **the next flip in the component is the next flip in `W`** -/
theorem nxt_kap (hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) (c : Fin r) {b₁ b₂ : ℤ × P c} (hb : b₁ ∈ C' c) (h : Nxt (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) b₁ b₂) :
    Nxt χ st m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) (κ c b₁) (κ c b₂) := by
  have hCl := cs_cl hM χ hm hst hP hs hL hva hC
  have hbC : κ c b₁ ∈ CStar χ st m i κ C' := Or.inr ⟨c, b₁, hb, rfl⟩
  have pb := h.pl
  have pb2 := h.pl'
  obtain ⟨⟨q, hq, -⟩, -⟩ := PERC.flips hM χ hm hst hCl hbC
  have hLL := PERC.LL_ge hM χ hm
  have hn := nin hM χ hst hCl.1 hbC hq.cl'
  have hN := rem_pc hM χ hst hCl.1 (κ c b₁)
  have hvN : va χ i ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := ⟨Or.inl (SL_refl χ _), fun h' => hva c b₁ pb (SL_symm hM χ hst h')⟩
  have hvq : ¬ SL χ st m (va χ i) q := by rintro ⟨k, rfl⟩; exact hn (hN.sh _ hvN k)
  have mq : q ∈ Add χ st m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) q := Or.inr (SL_refl χ q)
  obtain ⟨d, z, hz, rfl⟩ := (hL.sur q hq.pl' hvq).1 (hq.cl'.1.cp _ (Or.inl hvN) _ mq hvq)
  have hcd : d = c := by
    by_contra hne
    have hzC : z ∈ C' d := cl_mem (hP.irr d) _ (hs d) hm (hC d) hz fun y hy => by
      have py := (hC d).1.pl y hy
      by_cases h1 : SL (pchi χ (P d)) (s' d) m z y
      · exact Or.inl h1
      · refine Or.inr ((hL.cp d z y hz py).1 (hq.cl'.1.cp _ mq _ (Or.inl ⟨Or.inr ⟨d, y, hy, rfl⟩, hL.dis c d b₁ y (Ne.symm hne) pb py⟩) fun h2 => h1 (hL.inj d z y hz py h2)))
    exact hn ⟨Or.inr ⟨d, z, hzC, rfl⟩, hL.dis c d b₁ z (Ne.symm hne) pb hz⟩
  subst hcd
  have hN' := rem_pc (hP.irr d) _ (hs d) (hC d).1 b₁
  have hzc : IsCl (pchi χ (P d)) (s' d) m (Add (pchi χ (P d)) (s' d) m (Rem (pchi χ (P d)) (s' d) m (C' d) b₁) z) := by
    have h1 := cpart_cl hM χ hm hst hP hs hL hva hq.cl' (Or.inl hvN) d
    rwa [cpart_add hM χ hst hP hs hL hva (fun c => (hC c).1) d hb hz, Function.update_self] at h1
  have hpc : IsCl χ st m (Add χ st m (Rem χ st m (CStar χ st m i κ C') (κ d b₁)) (κ d b₂)) := by
    rw [← cs_upd hM χ hm hst hP hs hL hva hC d hb pb2 h.cl']
    refine cs_cl hM χ hm hst hP hs hL hva fun c => ?_
    by_cases hc : c = d
    · subst hc; rw [Function.update_self]; exact h.cl'
    · rw [Function.update_of_ne hc]; exact hC c
  have n2 := nin (hP.irr d) _ (hs d) (hC d).1 hb h.cl'
  have nz := nin (hP.irr d) _ (hs d) (hC d).1 hb hzc
  have l1 := h.lo; have l2 := h.hi; have l3 := hq.lo; have l4 := hq.hi
  have m1 := (hL.mono d b₁ b₂ pb pb2 (flip_nc (hP.irr d) _ hm (hs d) h.cl h.cl' n2)).1 (by omega)
  have m2 := (hL.mono d b₁ z pb hz (flip_nc (hP.irr d) _ hm (hs d) h.cl hzc nz)).2 (by omega)
  have m3 := hL.mono d z b₂ hz pb2 (flip_nc (hP.irr d) _ hm (hs d) hzc h.cl' n2)
  have m4 := hL.mono d b₂ z pb2 hz (flip_nc (hP.irr d) _ hm (hs d) h.cl' hzc nz)
  have e : z = b₂ := by
    rcases lt_or_ge b₂.1 z.1 with h1 | h1
    · have h2 := m4.1 h1
      rcases hq.gap _ (hL.pl d b₂ pb2) hpc (by omega) (by omega) with h3 | h3 <;> rw [h3] at h2 m1 <;> omega
    · rcases h.gap z hz hzc (by omega) h1 with h3 | h3
      · rw [h3] at m2; omega
      · exact h3
  rw [← e]; exact hq

include hM hm hst hP hs hL hva in
/-- the part of a relation of a wall in the component `d`, seen by the dual functional of a label -/
theorem sum_prj (g : W) {y : ℤ × B → V} {y' : ∀ c, ℤ × P c → P c →₀ ℝ} (hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) (hy : Tws χ st m (CStar χ st m i κ C') y)
    (h1 : y (va χ i) = ρ cs g (ω i)) (h2 : ∀ c, ∀ x ∈ C' c, y (κ c x) = pv cs i τ g c x (y' c x)) {N : Set (ℤ × B)} (hN : IsPC χ st m N) (hNC : N ⊆ CStar χ st m i κ C') {c₀ : ℤ × B → ℝ}
    (hc : ∀ e ∈ N, c₀ (shk χ st m 1 e) = c₀ e) (d : Fin r) {x : ℤ × P d} (hx : x ∈ C' d) (hxN : κ d x ∈ N) (φ : (P d →₀ ℝ) →ₗ[ℝ] ℝ) (p1 : φ (y' d x) = 1)
    (p2 : ∀ a ∈ C' d, ¬ SL (pchi χ (P d)) (s' d) m x a → φ (y' d a) = 0) (s : ℤ) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ φ (prj cs i g (P d) (∑ e ∈ Wn χ m N s, c₀ e • y e)) = ε * c₀ (κ d x) := by
  have hCl := cs_cl hM χ hm hst hP hs hL hva hC
  refine sum_dual hM χ hst hCl.1 hy hN hNC hc hxN s (φ.comp (prj cs i g (P d))) ?_ fun a ha hn => ?_
  · rw [LinearMap.comp_apply, h2 d x hx, prj_pv hP hM χ, p1]
  · rw [LinearMap.comp_apply]
    rcases hNC ha with ⟨k, rfl⟩ | ⟨c, z, hz, rfl⟩
    · rw [tw_all hM χ hst hCl.1 hy (Or.inl (SL_refl χ _)), h1, sgv_sg, map_smul, prj_om hM χ, smul_zero, map_zero]
    · rw [h2 c z hz]
      by_cases hcd : d = c
      · subst hcd
        rw [prj_pv hP hM χ]
        exact p2 z hz fun h => hn ((kap_SL hM χ hst hs hL d ((hC d).1.pl x hx) ((hC d).1.pl z hz)).2 h)
      · rw [prj_pv' hP hM χ g hcd, map_zero]

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section K

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c}
  (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))
  {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}
  (hL : LABELS cs χ st m i P s' κ τ) (hva : ∀ c x, IsPl (pchi χ (P c)) x → ¬ SL χ st m (va χ i) (κ c x))

variable {F : ∀ c, Set (Vx (P c))}

include hM hm hst hP hs hL hva in
/-- a wall of a component gives a wall of `W` -/
theorem wall_fwd (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W) (c : Fin r) {G : Set (Vx (P c))} {v v' : Vx (P c)} {q : Vx (P c) → ℝ} (h : WallF (pchi χ (P c)) (s' c) m (F c) G v v' q) :
    ∃ q', WallF χ st m (Star χ st m i κ τ g F) (Star χ st m i κ τ g (Function.update F c G)) (ph cs i κ τ g c v) (ph cs i κ τ g c v') q' ∧
      (∀ e ∈ F c, e ≠ v → q' (ph cs i κ τ g c e) = q e) ∧ ∀ d, d ≠ c → ∀ e ∈ F d, q' (ph cs i κ τ g d e) = 0 := by
  obtain ⟨C', y', f', y, f, h1, h2, h3, h4⟩ := star_ex hM χ hm hst hP hs hL hva hF g
  obtain ⟨D, D', b₁, b₂, c₀, z, z', u, u', hW⟩ := TUBE.wd_of (hP.irr c) (pchi χ (P c)) hm (hs c) h
  obtain ⟨e0, e1, -⟩ := fct_uniq (hP.irr c) _ hm (hs c) (h1 c) hW.fa
  subst e0
  have hC : ∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c) := fun c => (h1 c).clu
  have hb := hW.wc.mem
  have pb := hW.wc.nx.pl
  have pb2 := hW.wc.nx.pl'
  obtain ⟨k1, k2, k3, k4, k5⟩ := TUBE.wc_facts (hP.irr c) _ hm (hs c) hW.wc
  have hNx := nxt_kap hM χ hm hst hP hs hL hva hC c hb hW.wc.nx
  have hbC : κ c b₁ ∈ CStar χ st m i κ C' := Or.inr ⟨c, b₁, hb, rfl⟩
  obtain ⟨c₂, hc₂⟩ := TUBE.wallC_ex hM χ hm hst h2.clu hbC hNx
  obtain ⟨y2, f2, hA2, he⟩ := fct_ex hM χ hm hst hNx.cl' (f (κ c b₁).1) (κ c b₁).1
  obtain ⟨q', hWF, hWD⟩ := TUBE.wd_core hM χ hm hst hc₂ h2 hA2 he
  have hN := rem_pc hM χ hst h2.clu.1 (κ c b₁)
  have hvN : va χ i ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := ⟨Or.inl (SL_refl χ _), fun h' => hva c b₁ pb (SL_symm hM χ hst h')⟩
  have ey : ∀ e ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁), y2 e = y e := fun e he => TUBE.wd_y hM χ hm hst hWD he
  have hvA := (hA2.vec (vt χ st m i g)).2 ⟨va χ i, Or.inl hvN, by rw [ey _ hvN, h3]; rfl⟩
  obtain ⟨F2, hF2, eF⟩ := star_sur hM χ hm hst hP hs hL hva (fac_mem hM χ hm hst hNx.cl' _ _) g hvA
  obtain ⟨C2, w', g', w, g2, j1, j2, j3, j4⟩ := star_ex hM χ hm hst hP hs hL hva hF2 g
  rw [eF] at j2
  obtain ⟨eC, ew, -⟩ := fct_uniq hM χ hm hst hA2 j2
  have eC2 : C2 = Function.update C' c (Add (pchi χ (P c)) (s' c) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) b₂) := by
    rw [← part_cs hM χ hm hst hP hs hL hva (fun c => (j1 c).clu.1), ← eC, cpart_add hM χ hst hP hs hL hva (fun c => (hC c).1) c hb pb2]
  have inN : ∀ d, d ≠ c → ∀ x ∈ C' d, κ d x ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := fun d hd x hx => ⟨Or.inr ⟨d, x, hx, rfl⟩, hL.dis c d b₁ x (Ne.symm hd) pb ((hC d).1.pl x hx)⟩
  have inNc : ∀ x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, κ c x ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) := fun x hx =>
    ⟨Or.inr ⟨c, x, hx.1, rfl⟩, fun h' => hx.2 (hL.inj c b₁ x pb ((hC c).1.pl x hx.1) h')⟩
  have key : ∀ d, ∀ x ∈ C' d, κ d x ∈ Rem χ st m (CStar χ st m i κ C') (κ c b₁) → x ∈ C2 d → w' d x = y' d x := fun d x hx hN hx2 =>
    pv_inj g d x (by rw [← j4 d x hx2, ← h4 d x hx, ← ew _ (Or.inl hN), ey _ hN])
  have hFd : ∀ d, d ≠ c → F2 d = F d := by
    intro d hd
    have e : C2 d = C' d := by rw [eC2, Function.update_of_ne hd]
    have t := j1 d
    rw [e] at t
    exact fct_ext _ t (h1 d) fun a ha => key d a ha (inN d hd a ha) (by rw [e]; exact ha)
  have e : C2 c = D' := by rw [eC2, Function.update_self, hW.wc.eq]
  have t := j1 c
  rw [e] at t
  have mD : ∀ a ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, a ∈ D' := fun a ha => by rw [hW.wc.eq]; exact Or.inl ha
  have rem1 : ∀ a ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, w' c a = z' a := fun a ha => by
    rw [key c a ha.1 (inNc a ha) (by rw [e]; exact mD a ha), TUBE.wd_y (hP.irr c) _ hm (hs c) hW ha, e1 a ha.1]
  have remD : ∀ a ∈ D', ¬ SL (pchi χ (P c)) (s' c) m b₂ a → a ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁ := fun a ha hn => by rw [← k3]; exact ⟨ha, hn⟩
  have rW := wd_rel hM χ hm hst hWD
  have rC := wd_rel (hP.irr c) _ hm (hs c) hW
  have y2b : y2 (κ c b₂) = pv cs i τ g c b₂ (w' c b₂) := by rw [ew _ (Or.inr (SL_refl χ _)), j4 c b₂ (by rw [e]; exact k2)]
  have hFc : F2 c = G := by
    refine same_fct (hP.irr c) _ hm (hs c) hW.fa' t k2 (fun a ha hn => rem1 a (remD a ha hn)) ?_
    have r1 := congrArg (prj cs i g (P c)) rW
    rw [map_add, h4 c b₁ hb, y2b, prj_pv hP hM χ, prj_pv hP hM χ, e1 b₁ hb] at r1
    have r2 : w' c b₂ - z' b₂ = prj cs i g (P c) (∑ e ∈ Wn χ m (Rem χ st m (CStar χ st m i κ C') (κ c b₁)) (κ c b₁).1, c₂ e • y e) -
        ∑ e ∈ Wn (pchi χ (P c)) m (Rem (pchi χ (P c)) (s' c) m (C' c) b₁) b₁.1, c₀ e • z e := by rw [← r1, ← rC]; abel
    have mem1 : ∀ x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁, z' x ∈ Submodule.span ℝ {v | ∃ a ∈ D', ¬ SL (pchi χ (P c)) (s' c) m b₂ a ∧ v = z' a} := fun x hx =>
      Submodule.subset_span ⟨x, mD x hx, by rw [← k3] at hx; exact hx.2, rfl⟩
    rw [r2]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_)
    · rw [map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨⟨l, rfl⟩ | ⟨d, x, hx, rfl⟩, ha2⟩ := ((mem_Wn χ).1 ha).1
      · rw [tw_all hM χ hst h2.clu.1 h2.tw (Or.inl (SL_refl χ _)), h3, sgv_sg, map_smul, prj_om hM χ, smul_zero]; exact Submodule.zero_mem _
      · rw [h4 d x hx]
        by_cases hd : c = d
        · subst hd
          have hx' : x ∈ Rem (pchi χ (P c)) (s' c) m (C' c) b₁ := ⟨hx, fun h' => ha2 ((kap_SL hM χ hst hs hL c pb ((hC c).1.pl x hx)).2 h')⟩
          rw [prj_pv hP hM χ, e1 x hx, ← TUBE.wd_y (hP.irr c) _ hm (hs c) hW hx']; exact mem1 x hx'
        · rw [prj_pv' hP hM χ g hd]; exact Submodule.zero_mem _
    · have hx' := ((mem_Wn _).1 ha).1
      rw [← TUBE.wd_y (hP.irr c) _ hm (hs c) hW hx']; exact mem1 a hx'
  have eU : F2 = Function.update F c G := by
    funext d
    by_cases hd : d = c
    · subst hd; rw [Function.update_self, hFc]
    · rw [Function.update_of_ne hd, hFd d hd]
  have wz : w' c b₂ = z' b₂ := (fct_uniq (hP.irr c) _ hm (hs c) t (by rw [hFc]; exact hW.fa')).2.1 b₂ k2
  have pv1 : ph cs i κ τ g c v = cl χ st m (κ c b₁) (y (κ c b₁)) := by rw [hW.hv, ph_cl χ hL g c pb, h4 c b₁ hb, e1 b₁ hb]
  have pv2 : ph cs i κ τ g c v' = cl χ st m (κ c b₂) (y2 (κ c b₂)) := by rw [hW.hv', ph_cl χ hL g c pb2, y2b, wz]
  refine ⟨q', by rw [pv1, pv2, ← eU, eF]; exact hWF, fun e' he' hne => ?_, fun d hd e' he' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (TUBE.wd_oth (hP.irr c) _ hm (hs c) hW.fa hb e').1 ⟨he', by rw [← hW.hv]; exact hne⟩
    rw [hW.hc x hx, ph_cl χ hL g c ((hC c).1.pl x hx.1), ← e1 x hx.1, ← h4 c x hx.1, hWD.hc _ (inNc x hx)]
    obtain ⟨φ, p1, p2⟩ := dual_ex (hP.irr c) _ hm (hs c) hW.fa hx.1
    obtain ⟨ε, l1, l2⟩ := sum_prj hM χ hm hst hP hs hL hva g hC h2.tw h3 h4 hN (fun _ h => h.1) hc₂.sh c hx.1 (inNc x hx) φ (by rw [e1 x hx.1]; exact p1) (fun a ha hn => by rw [e1 a ha]; exact p2 a ha hn) (κ c b₁).1
    obtain ⟨ε', l1', l2'⟩ := sum_dual (hP.irr c) _ (hs c) (hC c).1 hW.fa.tw (rem_pc (hP.irr c) _ (hs c) (hC c).1 b₁) (fun _ h => h.1) hW.wc.sh hx b₁.1 φ p1 fun a ha hn => p2 a ha.1 hn
    refine pm_eq l1 l1' (hc₂.nn _ (inNc x hx)) (hW.wc.nn x hx) ?_
    rw [← l2, ← l2', ← rW, ← rC, map_add, h4 c b₁ hb, y2b, prj_pv hP hM χ, prj_pv hP hM χ, e1 b₁ hb, wz]
  · obtain ⟨x, hx, rfl⟩ := ((h1 d).vec e').1 he'
    rw [ph_cl χ hL g d ((hC d).1.pl x hx), ← h4 d x hx, hWD.hc _ (inN d hd x hx)]
    obtain ⟨φ, p1, p2⟩ := dual_ex (hP.irr d) _ hm (hs d) (h1 d) hx
    obtain ⟨ε, l1, l2⟩ := sum_prj hM χ hm hst hP hs hL hva g hC h2.tw h3 h4 hN (fun _ h => h.1) hc₂.sh d hx (inN d hd x hx) φ p1 p2 (κ c b₁).1
    rw [← rW, map_add, h4 c b₁ hb, y2b, prj_pv' hP hM χ g hd, prj_pv' hP hM χ g hd, add_zero, map_zero] at l2
    refine (mul_eq_zero.1 l2.symm).resolve_left ?_
    rcases l1 with rfl | rfl <;> norm_num

include hM hm hst hP hs hL hva in
/-- the images of different vertices are different -/
theorem ph_dif (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (g : W) {c d : Fin r} {v : Vx (P c)} (hv : v ∈ F c) {e : Vx (P d)} (he : e ∈ F d) (hne : ∀ h : d = c, h ▸ e ≠ v) :
    ph cs i κ τ g d e ≠ ph cs i κ τ g c v := by
  obtain ⟨C', y', f', h1⟩ := fam_ex hM χ hm hP hs hF
  obtain ⟨x, hx, rfl⟩ := ((h1 c).vec v).1 hv
  obtain ⟨z, hz, rfl⟩ := ((h1 d).vec e).1 he
  have px := (h1 c).clu.1.pl x hx
  have pz := (h1 d).clu.1.pl z hz
  rw [ph_cl χ hL g c px, ph_cl χ hL g d pz]
  intro h
  obtain ⟨k, hk, -⟩ := (cl_iff hM χ hst).1 h
  by_cases hcd : d = c
  · subst hcd
    exact hne rfl ((TUBE.vtx_iff (hP.irr d) _ (hs d) (h1 d) hz).2 (hL.inj d z x pz px ⟨k, hk⟩))
  · exact hL.dis d c z x hcd pz px ⟨k, hk⟩

include hM hm hst hP hs hL hva in
theorem walls : WALLS cs χ st m i P s' κ τ := fun g F hF =>
  ⟨fun c G v v' q h => wall_fwd hM χ hm hst hP hs hL hva hF g c h, fun A' b b' q' h hb => by
    have w1 := TUBE.wall1 hM χ hm hst h
    rcases w1.1 with rfl | ⟨c, v, hv, rfl⟩
    · exact absurd rfl hb
    obtain ⟨C', y', f', h1⟩ := fam_ex hM χ hm hP hs hF
    obtain ⟨x, hx, hvx⟩ := ((h1 c).vec v).1 hv
    obtain ⟨⟨x', hx', -⟩, -⟩ := PERC.flips (hP.irr c) (pchi χ (P c)) hm (hs c) (h1 c).clu hx
    obtain ⟨G, v', q, hG, -⟩ := TUBE.next_ex (hP.irr c) _ hm (hs c) (h1 c) hx hx'
    rw [← hvx] at hG
    obtain ⟨q2, k1, k2, k3⟩ := wall_fwd hM χ hm hst hP hs hL hva hF g c hG
    obtain ⟨u1, u2, u3⟩ := wallF_uniq hM χ hm hst k1 h
    refine ⟨c, G, v, v', wallF_congr (hP.irr c) _ (hs c) hG fun e he hne => ?_, u1, rfl, u2, fun d hd e he => ?_⟩
    · rw [u3 _ (Or.inr ⟨c, e, he, rfl⟩) (ph_dif hM χ hm hst hP hs hL hva hF g hv he fun _ => hne), k2 e he hne]
    · rw [u3 _ (Or.inr ⟨d, e, he, rfl⟩) (ph_dif hM χ hm hst hP hs hL hva hF g hv he fun h => absurd h hd), k3 d hd e he]⟩

end K

end A

end LINKM

end

set_option linter.unusedSectionVars false

set_option linter.unusedTactic false

set_option linter.unusedSimpArgs false

set_option linter.style.haveILetI false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace LINKM

open F1 F16 FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open FUSSLINK (em pcs pchi Comps lft tt)

attribute [local instance] FUSSLINK.setFin

section A

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "ω" => TWM.fundW M

local notation "QQ" => F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hM

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

section Ro

variable {C C' N : Set (ℤ × B)} {A A' : Set (Vx B)} {b b' : ℤ × B} {c₀ : ℤ × B → ℝ}

theorem dn_fst (x : ℤ × B) : (dn χ st x).1 = x.1 - χ.order := rfl

theorem up_fst (x : ℤ × B) : (up χ st x).1 = x.1 + χ.order := rfl

include hM hst in
theorem SL_dn {x y : ℤ × B} : SL χ st m (dn χ st x) (dn χ st y) ↔ SL χ st m x y := by
  constructor
  · rintro ⟨k, h⟩
    rw [sh_dn hM χ hst] at h
    exact ⟨k, by have := congrArg (up χ st) h; rwa [up_dn hM χ hst, up_dn hM χ hst] at this⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, (sh_dn hM χ hst k x).symm⟩

include hM hst in
theorem mem_dn {x : ℤ × B} : x ∈ dn χ st '' N ↔ up χ st x ∈ N := by
  constructor
  · rintro ⟨a, ha, rfl⟩; rwa [up_dn hM χ hst]
  · exact fun h => ⟨_, h, dn_up hM χ hst x⟩

include hM hst in
theorem SL_up {x y : ℤ × B} : SL χ st m (dn χ st x) y ↔ SL χ st m x (up χ st y) := by
  rw [← SL_dn hM χ hst (x := x), dn_up hM χ hst]

include hM hst in
theorem Add_dn : Add χ st m (dn χ st '' N) (dn χ st b) = dn χ st '' Add χ st m N b := by
  ext x; rw [mem_dn hM χ hst]
  exact or_congr (mem_dn hM χ hst) (SL_up hM χ hst)

include hM hst in
theorem Rem_dn : Rem χ st m (dn χ st '' C) (dn χ st b) = dn χ st '' Rem χ st m C b := by
  ext x; rw [mem_dn hM χ hst]
  exact and_congr (mem_dn hM χ hst) (not_congr (SL_up hM χ hst))

include hM hst in
theorem cl_dn (hC : IsCl χ st m C) : IsCl χ st m (dn χ st '' C) :=
  cl_map χ (dn_up hM χ hst) (up_dn hM χ hst) (fun _ h => PC_dn hM χ hst h) (fun _ h => PC_up hM χ hst h) hC

include hM hst in
theorem cl_up (hC : IsCl χ st m C) : IsCl χ st m (up χ st '' C) :=
  cl_map χ (up_dn hM χ hst) (dn_up hM χ hst) (fun _ h => PC_up hM χ hst h) (fun _ h => PC_dn hM χ hst h) hC

include hM hst in
theorem up_im : up χ st '' (dn χ st '' N) = N := by
  rw [Set.image_image]; simp only [up_dn hM χ hst, Set.image_id']

include hM hst in
theorem Nxt_dn (h : Nxt χ st m N b b') : Nxt χ st m (dn χ st '' N) (dn χ st b) (dn χ st b') where
  pl := dn_pl hM χ hst h.pl
  pl' := dn_pl hM χ hst h.pl'
  cl := by rw [Add_dn hM χ hst]; exact cl_dn hM χ hst h.cl
  cl' := by rw [Add_dn hM χ hst]; exact cl_dn hM χ hst h.cl'
  lo := by have := h.lo; rw [dn_fst, dn_fst]; omega
  hi := by have := h.hi; rw [dn_fst, dn_fst]; omega
  brk := by
    have := h.brk
    unfold bk at this ⊢
    rw [dv_dn hM χ hst, lv_dn hM χ hst, map_neg, map_neg, LinearMap.neg_apply, neg_neg]; exact this
  gap q hq hc h1 h2 := by
    have e : dn χ st (up χ st q) = q := dn_up hM χ hst q
    rw [← e, Add_dn hM χ hst] at hc
    have hc' := cl_up hM χ hst hc
    rw [up_im hM χ hst] at hc'
    rw [dn_fst] at h1 h2
    rcases h.gap (up χ st q) (up_pl' hM χ hst hq) hc' (by rw [up_fst]; omega) (by rw [up_fst]; omega) with h3 | h3
    · left; rw [← h3, e]
    · right; rw [← h3, e]
  rel := by
    obtain ⟨κ, h1, h2, h3, h4⟩ := h.rel
    let e : (ℤ × B) ≃ (ℤ × B) := ⟨dn χ st, up χ st, up_dn hM χ hst, dn_up hM χ hst⟩
    refine ⟨Finsupp.equivMapDomain e κ, fun x hx => ?_, fun x => h2 _, ?_, ?_⟩
    · obtain ⟨k1, k2, k3⟩ := h1 (up χ st x) (by rw [Finsupp.mem_support_iff] at hx ⊢; exact hx)
      rw [up_fst] at k2 k3
      exact ⟨(mem_dn hM χ hst).2 k1, by rw [dn_fst]; omega, by rw [dn_fst]; omega⟩
    · rw [Finsupp.sum_equivMapDomain, dv_dn hM χ hst, dv_dn hM χ hst, ← neg_add, h3, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by change _ = _ • dv χ (dn χ st a); rw [dv_dn hM χ hst, smul_neg]
    · rw [Finsupp.sum_equivMapDomain, lv_dn hM χ hst, lv_dn hM χ hst, ← neg_add, h4, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by change _ = _ • lv χ (dn χ st a); rw [lv_dn hM χ hst, smul_neg]

include hM hst in
theorem sum_dn (s : ℤ) (g : ℤ × B → V) : ∑ e ∈ Wn χ m (dn χ st '' N) (s - χ.order), g e = ∑ e ∈ Wn χ m N s, g (dn χ st e) := by
  refine Finset.sum_nbij' (up χ st) (dn χ st) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => dn_up hM χ hst a) (fun a _ => up_dn hM χ hst a) (fun a _ => by rw [dn_up hM χ hst])
  · obtain ⟨h1, h2, h3⟩ := (mem_Wn χ).1 ha
    exact (mem_Wn χ).2 ⟨(mem_dn hM χ hst).1 h1, by rw [up_fst]; omega, by rw [up_fst]; omega⟩
  · obtain ⟨h1, h2, h3⟩ := (mem_Wn χ).1 ha
    exact (mem_Wn χ).2 ⟨⟨a, h1, rfl⟩, by rw [dn_fst]; omega, by rw [dn_fst]; omega⟩

include hM hst in
theorem WallC_dn (h : TUBE.WallC χ st m C C' b b' c₀) : TUBE.WallC χ st m (dn χ st '' C) (dn χ st '' C') (dn χ st b) (dn χ st b') (fun e => c₀ (up χ st e)) where
  clu := cl_dn hM χ hst h.clu
  mem := ⟨b, h.mem, rfl⟩
  nx := by rw [Rem_dn hM χ hst]; exact Nxt_dn hM χ hst h.nx
  eq := by rw [Rem_dn hM χ hst, Add_dn hM χ hst, ← h.eq]
  nn e he := by rw [Rem_dn hM χ hst, mem_dn hM χ hst] at he; exact h.nn _ he
  sh e he := by rw [Rem_dn hM χ hst, mem_dn hM χ hst] at he; rw [← sh_up hM χ hst]; exact h.sh _ he
  bt e he hne := by
    rw [Rem_dn hM χ hst] at he
    obtain ⟨h1, h2, h3⟩ := (mem_Wn χ).1 he
    rw [dn_fst] at h2 h3
    have := h.bt (up χ st e) ((mem_Wn χ).2 ⟨(mem_dn hM χ hst).1 h1, by rw [up_fst]; omega, by rw [up_fst]; omega⟩) hne
    rw [up_fst] at this; rw [dn_fst, dn_fst]; omega
  dr := by
    rw [Rem_dn hM χ hst, dn_fst, sum_dn hM χ hst, dv_dn hM χ hst, dv_dn hM χ hst, ← neg_add, h.dr, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [dv_dn hM χ hst, up_dn hM χ hst, smul_neg]
  lr := by
    rw [Rem_dn hM χ hst, dn_fst, sum_dn hM χ hst, lv_dn hM χ hst, lv_dn hM χ hst, ← neg_add, h.lr, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [lv_dn hM χ hst, up_dn hM χ hst, smul_neg]

include hM hst in
theorem Rm_v (x : ℤ × B) (g : W) : Rm χ st (cl χ st m x (ρ cs g (lv χ x))) = cl χ st m (dn χ st x) (ρ cs g (lv χ (dn χ st x))) := by
  rw [Rm_cl hM χ hst, lv_dn hM χ hst, map_neg]

include hM hst in
theorem Rm_inj : Function.Injective (Rm χ st) := by
  refine Set.image_injective.2 fun p q h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  exact Prod.ext (by rw [← up_dn hM χ hst p.1, h1, up_dn hM χ hst]) (neg_injective h2)

include hM hst in
theorem WallF_dn {v v' : Vx B} {q : Vx B → ℝ} (h : WallF χ st m A A' v v' q) : ∃ q', WallF χ st m (Rm χ st '' A) (Rm χ st '' A') (Rm χ st v) (Rm χ st v') q' ∧ ∀ e ∈ A, e ≠ v → q' (Rm χ st e) = q e := by
  obtain ⟨C, C', b, b', c₀, g, h, rfl, rfl, rfl, rfl, hc⟩ := h
  have hq : ∀ e, (fun u => if hu : ∃ e, u = Rm χ st e then q hu.choose else 0) (Rm χ st e) = q e := fun e => by
    have hu : ∃ e', Rm χ st e = Rm χ st e' := ⟨e, rfl⟩
    dsimp only; rw [dif_pos hu, ← Rm_inj hM χ hst hu.choose_spec]
  refine ⟨fun u => if hu : ∃ e, u = Rm χ st e then q hu.choose else 0, ⟨dn χ st '' C, dn χ st '' C', dn χ st b, dn χ st b', fun e => c₀ (up χ st e), g, WallC_dn hM χ hst h, fac_dn hM χ hst C g b.1, fac_dn hM χ hst C' g b.1, Rm_v hM χ hst b g, Rm_v hM χ hst b' g, fun e he => ?_⟩, fun e _ _ => hq e⟩
  rw [Rem_dn hM χ hst] at he
  obtain ⟨h1, h2, h3⟩ := (mem_Wn χ).1 he
  rw [dn_fst] at h2 h3
  have h4 := hc (up χ st e) ((mem_Wn χ).2 ⟨(mem_dn hM χ hst).1 h1, by rw [up_fst]; omega, by rw [up_fst]; omega⟩)
  have h5 := Rm_v hM χ hst (m := m) (up χ st e) g
  rw [dn_up hM χ hst] at h5
  rw [← h5]; exact (hq _).trans h4

end Ro

/-- `v` is a rotation of a vertex `g v_j` -/
def IsR (χ : Bicolouring cs) (st : B → B) (m : ℕ) (v : Vx B) : Prop := ∃ (n : ℕ) (j : B) (g : W), v = (Rm χ st)^[n] (vt χ st m j g)

include hM hst in
theorem isR_back {v : Vx B} (hv : v ∈ Vtx χ st m) (n : ℕ) (h : IsR χ st m ((Rm χ st)^[n] v)) : IsR χ st m v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ih ?_
    rw [Function.iterate_succ_apply'] at h
    have hw : (Rm χ st)^[n] v ∈ Vtx χ st m := by
      clear h ih
      induction n with
      | zero => exact hv
      | succ n ih => rw [Function.iterate_succ_apply']; exact vR hM χ hst ih
    obtain ⟨k, j, g, e⟩ := h
    refine ⟨m * χ.order + 1 + k, j, g, ?_⟩
    rw [Function.iterate_add_apply, ← e, ← Function.iterate_succ_apply, R_L hM χ hst hw]

include hM hst in
theorem Rm_it (n : ℕ) (x : ℤ × B) (g : W) : ∃ x', (IsPl χ x → IsPl χ x') ∧ x'.1 = x.1 - n * χ.order ∧ (Rm χ st)^[n] (cl χ st m x (ρ cs g (lv χ x))) = cl χ st m x' (ρ cs g (lv χ x')) := by
  induction n with
  | zero => exact ⟨x, id, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨x', h1, h2, h3⟩ := ih
    exact ⟨dn χ st x', fun h => dn_pl hM χ hst (h1 h), by rw [dn_fst, h2]; push_cast; ring, by rw [Function.iterate_succ_apply', h3, Rm_v hM χ hst]⟩

include hM hm hst in
/-- a vertex at the place `x` is a vertex at the place `sh^k x` -/
theorem vtx_shift (k : ℤ) (x : ℤ × B) (g : W) : ∃ g', cl χ st m x (ρ cs g (lv χ x)) = cl χ st m (shk χ st m k x) (ρ cs g' (lv χ (shk χ st m k x))) := by
  refine ⟨g * (gg ^ k)⁻¹, ?_⟩
  rw [lv_sh hM χ hm hst, sgv_sg, map_smul, rho_mul, rho_inv, ← sgv_sg, cl_sh hM χ hst]

include hM hm hst in
theorem isR_all {v : Vx B} (hv : v ∈ Vtx χ st m) : IsR χ st m v := by
  let Q : ℤ → Prop := fun t => ∀ (x : ℤ × B) (g : W), IsPl χ x → x.1 = t → IsR χ st m (cl χ st m x (ρ cs g (lv χ x)))
  have vm : ∀ (x : ℤ × B) (g : W), IsPl χ x → cl χ st m x (ρ cs g (lv χ x)) ∈ Vtx χ st m := fun x g hx => ⟨x, g, hx, rfl⟩
  have base : ∀ j, IsPl χ (va χ j) → ∀ g : W, IsR χ st m (cl χ st m (va χ j) (ρ cs g (lv χ (va χ j)))) := fun j _ g =>
    ⟨0, j, g * Fw χ (va χ j).1, by
      have e : lv χ (va χ j) = ρ cs (Fw χ (va χ j).1) (ω j) := by unfold lv; rw [show (va χ j).2 = j by unfold va; split_ifs <;> rfl]
      rw [e, ← rho_mul]; rfl⟩
  have q0 : Q 0 := fun x g hx h => by
    obtain ⟨t, j⟩ := x; dsimp only at h; subst h
    have hc : χ.colour j = false := by unfold IsPl at hx; dsimp only at hx; rw [hx]; rfl
    have e : va χ j = (0, j) := by unfold va; rw [hc]; rfl
    rw [← e] at hx ⊢; exact base j hx g
  have q1 : Q (-1) := fun x g hx h => by
    obtain ⟨t, j⟩ := x; dsimp only at h; subst h
    have hc : χ.colour j = true := by unfold IsPl at hx; dsimp only at hx; rw [hx]; rfl
    have e : va χ j = (-1, j) := by unfold va; rw [hc]; rfl
    rw [← e] at hx ⊢; exact base j hx g
  have down : ∀ t, Q (t + 2) → Q t := fun t ht x g hx h => by
    obtain ⟨g', e⟩ := vtx_shift hM χ hm hst 1 x g
    have px := sh_pl' hM χ hst hx (m := m) 1
    rw [e]
    refine isR_back hM χ hst (vm _ g' px) m ?_
    obtain ⟨x', h1, h2, h3⟩ := Rm_it hM χ hst (m := m) m (shk χ st m 1 x) g'
    rw [h3]
    exact ht x' g' (h1 px) (by rw [h2, sh_fst', h]; unfold Lp; ring)
  have upw : ∀ t, Q t → Q (t + 2) := fun t ht x g hx h => by
    obtain ⟨g', e⟩ := vtx_shift hM χ hm hst (-1) x g
    have px := sh_pl' hM χ hst hx (m := m) (-1)
    rw [e]
    obtain ⟨u1, u2, -⟩ := up_it hM χ hst m (shk χ st m (-1) x)
    have hz := ht _ g' (u2 px) (by rw [u1, sh_fst', h]; unfold Lp; ring)
    obtain ⟨n, j, g2, e2⟩ := hz
    have key : ∀ (n : ℕ) (z : ℤ × B), (Rm χ st)^[n] (cl χ st m ((up χ st)^[n] z) (ρ cs g' (lv χ ((up χ st)^[n] z)))) = cl χ st m z (ρ cs g' (lv χ z)) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih => intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Rm_v hM χ hst, dn_up hM χ hst]
    exact ⟨m + n, j, g2, by rw [Function.iterate_add_apply, ← e2, key]⟩
  have all : ∀ k : ℤ, Q (2 * k) ∧ Q (2 * k - 1) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨q0, q1⟩
    | succ k ih => exact ⟨by have := upw _ ih.1; rwa [show 2 * (k : ℤ) + 2 = 2 * (k + 1) by ring] at this, by have := upw _ ih.2; rwa [show 2 * (k : ℤ) - 1 + 2 = 2 * (k + 1) - 1 by ring] at this⟩
    | pred k ih => exact ⟨down _ (by rw [show 2 * (-(k : ℤ) - 1) + 2 = 2 * -(k : ℤ) by ring]; exact ih.1), down _ (by rw [show 2 * (-(k : ℤ) - 1) - 1 + 2 = 2 * -(k : ℤ) - 1 by ring]; exact ih.2)⟩
  obtain ⟨x, g, hx, rfl⟩ := hv
  rcases Int.even_or_odd' x.1 with ⟨k, h | h⟩
  · exact (all k).1 x g hx h
  · exact (all (k + 1)).2 x g hx (by rw [h]; ring)

include hM hm hst in
theorem rot : ROT cs χ st m := ⟨fun v hv => isR_all hM χ hm hst hv, fun A A' v v' q h => WallF_dn hM χ hst h⟩

end A

theorem unit_linkm : UNIT_LINKM := by
  intro B W _ _ M _ _ cs hM χ m hm st hst
  refine ⟨rot hM χ hm hst, fun i r P hP s' hs => ?_⟩
  have hL := labels hM χ hm hst hP hs
  have hva := kap_va hM χ hm hst hP hs
  exact ⟨_, _, hL, clusters hM χ hm hst hP hs hL hva, facets hM χ hm hst hP hs hL hva, walls hM χ hm hst hP hs hL hva⟩

end LINKM

end

theorem LINKM.unitProof_LINKM : LINKM.UNIT_LINKM := LINKM.unit_linkm
