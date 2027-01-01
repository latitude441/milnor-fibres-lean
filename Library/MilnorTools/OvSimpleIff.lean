/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemClTube
public import Library.MilnorTools.LiftEqOfPreconnected

@[expose] public section

/-!
# The slice to the Coxeter plane

HAND PROOF. `W` has at least two simple reflections, `h` is its Coxeter number, and `ρ` is a positive eigenvector of the diagram matrix with the eigenvalue `cos(π/h)`, with the square sum 1 on each colour (`pv_ex`, from the theorem of Perron and Frobenius). `L` is the map from the plane of `I_2(h)` with `(L v)_j = ρ_j v_(colour of j)`.
1. `form_L`. By the eigenvalue equation `(α_j, L v) = ρ_j (α'_c, v)` with `c` the colour of `j`.
2. `equi`. The product of the reflections of one colour induces on the plane the reflection of `I_2(h)` of this colour. So each element of `I_2(h)` is induced by an element of `W`.
3. `ov_ex`, `ov_uniq`. Each root `u` of `W` is on the plane a nonzero multiple of a root `u'` of `I_2(h)`, and `u'` is unique up to the sign. For the existence take a point of the plane where `u` vanishes and move it into the closed chamber by step 2. Then `u` has its support in one colour class (`van`), so it is a simple root up to the sign (`supp_one`).
4. `fib_simple`, `fib_all`. The sum of `(u, L u') u` over the roots `u` over `u'` is `2 L u'`. For a simple root `u'` this is direct, and step 2 carries it to all roots.
5. `sum_L`, `sol_L`. So the sum over the roots of `W` in the differential system restricts to the sum over the roots of `I_2(h)`. A solution of the system of `W` restricts on the plane to a solution of the system of `I_2(h)`.
6. `base_L`. The edge basis of `W` restricts to the edge basis of `I_2(h)`, up to positive factors: compare the values at the two edges.
7. `path_ex`, `slice_all`. In rank two the inverse of the base pair is an explicit map with a continuous logarithm on the slit plane. By `lift_of` its image under `L`, scaled by this logarithm, is a flat lift of the path `λ ↦ Q(v, λ)` over the slit plane. By homogeneity the scaled frames agree near each point (`gs_ev`). At `λ = i` the lift is the chamber point with `p_j = v_j`.
8. `i2_fin`. The group of `I_2(h)` is finite, because each element is `(ab)^i` or `(ab)^i a`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE CLORTH

open CLMAXI (IsFrame)

section DefPlane

/-- the node of the colour `c` of a system with two nodes: `b` (black) for `true`, `w` (white) for `false` -/
def nd {B' : Type} (w b : B') (c : Bool) : B' := if c = true then b else w

/-- a positive eigenvector of the diagram matrix with the eigenvalue `cos(π/h)`, with the sum of squares `1` on each colour -/
structure IsPv {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (ρ : B → ℝ) : Prop where
  pos : ∀ j, 0 < ρ j
  eig : ∀ j, ∑ i, (if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * ρ i = Real.cos (Real.pi / (χ.order : ℝ)) * ρ j
  norm : ∀ c, ∑ j, (if χ.colour j = c then ρ j ^ 2 else 0) = 1

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {B' : Type}

/-- the embedding of the real plane: `v ↦ ∑_j ρ_j v_(colour of j) α_j` -/
noncomputable def Lr (χ : Bicolouring cs) (ρ : B → ℝ) (w b : B') : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) where
  toFun v := Finsupp.equivFunOnFinite.symm fun j => ρ j * v (nd w b (χ.colour j))
  map_add' u v := by ext j; simp [mul_add]
  map_smul' r v := by ext j; simp; ring

/-- the embedding of the complex plane: `z ↦ (ρ_j z_(colour of j))_j` -/
noncomputable def Lc (χ : Bicolouring cs) (ρ : B → ℝ) (w b : B') : (B' → ℂ) →L[ℂ] (B → ℂ) :=
  ContinuousLinearMap.pi fun j => (ρ j : ℂ) • ContinuousLinearMap.proj (nd w b (χ.colour j))

end DefPlane

section DefLift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

open Classical in
noncomputable def Conx (cs : CoxeterSystem M W) (z ξ η : B → ℂ) : B → ℂ := ∑ u : Lbl cs, if IsNonneg u.1 then (pr M u.1 ξ * pr M u.1 η / pr M u.1 z) • cv u.1 else 0

/-- (the text of `CLJOIN.IsRLift`) `(x, N)` is a flat lift of `Q : P → ℂ^n` on `S`, with values in the regular points `V_ℂ^reg`. Near each `p ∈ S` one frame `g` at `x(p)` (`n` solutions with independent gradients, `CLMAXI.IsFrame`) has
`g(x(p')) = Q(p')` and `Dg(x(p')) = N(p')` for all `p' ∈ S` near `p`. -/
def IsRLift (cs : CoxeterSystem M W) (χ : Bicolouring cs) {P : Type*} [TopologicalSpace P] (Q : P → B → ℂ) (S : Set P) (x : P → Reg cs) (N : P → (B → ℂ) →L[ℂ] (B → ℂ)) : Prop :=
  ∀ p ∈ S, ContinuousWithinAt x S p ∧ ∃ g, IsFrame cs χ g (x p) ∧ ∀ᶠ p' in 𝓝[S] p, g (vc cs (x p').1) = Q p' ∧ fderiv ℂ g (vc cs (x p').1) = N p'

/-- (the text of `CLJOIN.Qb`) The family of BASE: `Q_v(λ) = (v_j` for black `j`, `λ v_j` for white `j)`. -/
def Qb {cs : CoxeterSystem M W} (χ : Bicolouring cs) (p : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = true then (p.1 j : ℂ) else p.2 * (p.1 j : ℂ)

/-- (the text of `CLBASE.TQ`) The three quarter plane `-π/2 < arg λ < π`. -/
def TQ : Set ℂ := {l | 0 < l.re ∨ 0 < l.im}

/-- (the text of `CLBASE.AtCh`) `e` is the point of the open real chamber with the values `p_j = v_j` (black) and `p_j = σ v_j` (white). -/
def AtCh (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (σ : ℝ) (e : Reg cs) : Prop :=
  ∃ y ∈ oCh M, vc cs e.1 = re2c y ∧ ∀ j, PP p y j = if χ.colour j = true then v j else σ * v j

/-- (the text of `CLBASE.Slice`) for ONE `v > 0` the path `λ ↦ Qb χ (v, λ)` has a flat lift `x` over the whole region `TQ`, with the frames `N` as data, that starts at `λ = i` at the chamber point `y` with `p_j(y) = v_j` for ALL `j`, with the frame `N(i) = dQ(y)`. -/
def Slice (cs : CoxeterSystem M W) (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) : Prop :=
  ∃ (v : B → ℝ) (x : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLift cs χ (fun l => Qb χ (v, l)) TQ x N ∧
    AtCh cs χ p v 1 (x Complex.I) ∧ N Complex.I = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (x Complex.I).1)

end DefLift

/-- **THE SLICE TO THE COXETER PLANE.** `W` is any finite irreducible Coxeter group with at least two simple reflections, `χ` a two-colouring, `h = χ.order` the order of the product of the two colour classes.
(1) The data exist: `h ≥ 3`, a normalized positive eigenvector `ρ`, and a finite Coxeter group of type `I_2(h)` with one white and one black node.
(2) For EACH such `ρ` and EACH finite system `W'` of type `I_2(h)` with the white node `w` and the black node `b`, the map `L = Lc χ ρ w b` is an isometry onto a plane. There each element of `W'` is the restriction of an element of `W`, each root of `W` is a nonzero multiple of a root of `W'`, the connection and the local solutions of `W` restrict to those of `W'`, and the base frame restricts with positive factors. (A reflection of `W` does not map the plane into itself in general.)
(3) For EACH edge basis `p` there is one vector `v > 0` such that the path `λ ↦ Q(v, λ)` has a flat lift into `V_ℂ^reg` over the whole slit plane, which is the chamber point with `p_j = v_j` (black), `p_j = σ v_j` (white) at `λ = iσ`, for each `σ > 0`, with the frame `dQ`. So `Slice` is true. -/
def UNIT_CLSLICE2 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
  (3 ≤ χ.order ∧ (∃ ρ, IsPv χ ρ) ∧
    ∃ M' : CoxeterMatrix Bool, M' false true = χ.order ∧ Finite M'.Group ∧ ∃ χ' : Bicolouring M'.toCoxeterSystem, χ'.colour false = false ∧ χ'.colour true = true) ∧
  (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] (M' : CoxeterMatrix B') [Group W'] [Finite W'] (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (w b : B'),
    χ'.colour w = false → χ'.colour b = true → (∀ i, i = w ∨ i = b) → M' w b = χ.order → ∀ ρ : B → ℝ, IsPv χ ρ →
    χ'.order = χ.order ∧
    (∀ u v, F16.CoxeterMatrix.geometricForm M (Lr χ ρ w b u) (Lr χ ρ w b v) = F16.CoxeterMatrix.geometricForm M' u v) ∧
    (∀ v, Lc χ ρ w b (cv v) = cv (Lr χ ρ w b v)) ∧
    (∀ j z, pr M (simpleRoot j) (Lc χ ρ w b z) = (ρ j : ℂ) * pr M' (simpleRoot (nd w b (χ.colour j))) z) ∧
    (∀ g' : W', ∃ g : W, ∀ v, Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' v) = F16.CoxeterSystem.geometricRepresentation cs g (Lr χ ρ w b v)) ∧
    (∀ u ∈ roots cs, ∃ u' ∈ roots cs', ∃ t : ℝ, t ≠ 0 ∧ ∀ z, pr M u (Lc χ ρ w b z) = (t : ℂ) * pr M' u' z) ∧
    (∀ z ξ η, Conx cs (Lc χ ρ w b z) (Lc χ ρ w b ξ) (Lc χ ρ w b η) = Lc χ ρ w b (Conx cs' z ξ η)) ∧
    (∀ z ξ η, (∀ v, pr M (Lr χ ρ w b v) η = 0) → ∀ v, pr M (Lr χ ρ w b v) (Conx cs (Lc χ ρ w b z) (Lc χ ρ w b ξ) η) = 0) ∧
    (∀ (f : (B → ℂ) → ℂ) (z₀ : B' → ℂ), IsSol cs χ f (Lc χ ρ w b z₀) → IsSol cs' χ' (fun z => f (Lc χ ρ w b z)) z₀) ∧
    (∀ z ∈ tube M', Lc χ ρ w b z ∈ tube M) ∧
    ∀ (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) (ω' : B' → B' →₀ ℝ) (p' : B' → (B' → ℂ) → ℂ), F8.IsFundamentalWeights M ω → IsEdgeBasis cs χ ω p → F8.IsFundamentalWeights M' ω' → IsEdgeBasis cs' χ' ω' p' →
      ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ z ∈ closure (tube M'), ∀ j, p j (Lc χ ρ w b z) = (s j : ℂ) * p' (nd w b (χ.colour j)) z) ∧
  ∀ (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ), F8.IsFundamentalWeights M ω → IsEdgeBasis cs χ ω p →
    (∃ (v : B → ℝ) (x : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLift cs χ (fun l => Qb χ (v, l)) Complex.slitPlane x N ∧
      ∀ σ : ℝ, 0 < σ → AtCh cs χ p v σ (x ((σ : ℂ) * Complex.I)) ∧ N ((σ : ℂ) * Complex.I) = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (x ((σ : ℂ) * Complex.I)).1)) ∧
    Slice cs χ p

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2

open CLSOL (RR mem_RR one_RR refl_RR neg_RR simple_RR)

local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem nd_t {B' : Type} (w b : B') : nd w b true = b := rfl

theorem nd_f {B' : Type} (w b : B') : nd w b false = w := rfl

section Real

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

theorem Lr_apply (ρ : B → ℝ) (v : B' →₀ ℝ) (j : B) : Lr χ ρ w b v j = ρ j * v (nd w b (χ.colour j)) := rfl

variable (r : R2 χ' w b)

include r

theorem wb_ne : w ≠ b := fun h => by have h1 := r.hw; rw [h, r.hb] at h1; exact Bool.noConfusion h1

theorem col_nd (c : Bool) : χ'.colour (nd w b c) = c := by cases c; exacts [r.hw, r.hb]

theorem nd_col (i : B') : nd w b (χ'.colour i) = i := by
  rcases r.all i with h | h <;> rw [h]
  · rw [r.hw]; rfl
  · rw [r.hb]; rfl

theorem two_exp (v : B' →₀ ℝ) : v = v b • simpleRoot b + v w • simpleRoot w := by
  have h := wb_ne r
  ext i
  rcases r.all i with rfl | rfl <;> simp [simpleRoot, h, h.symm]

theorem gf_bw : gf M' (simpleRoot w) (simpleRoot b) = -Real.cos (Real.pi / (M' w b : ℝ)) := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]

/-- the form of a simple root of `I_2` -/
theorem gf_nd (c : Bool) (v : B' →₀ ℝ) : gf M' (simpleRoot (nd w b c)) v = v (nd w b c) - Real.cos (Real.pi / (M' w b : ℝ)) * v (nd w b (!c)) := by
  conv_lhs => rw [two_exp r v]
  have h1 := gf_bw r
  have h2 : gf M' (simpleRoot b) (simpleRoot w) = -Real.cos (Real.pi / (M' w b : ℝ)) := by rw [F16.Glue.geometricForm_comm, h1]
  cases c <;> simp only [Bool.not_true, Bool.not_false, nd_t, nd_f, map_add, map_smul, smul_eq_mul, h1, h2, F16.Glue.geometricForm_simpleRoot_self] <;> ring

variable (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include hh P

/-- **the key formula**: `(α_j, L v) = ρ_j (α'_(colour of j), v)` -/
theorem form_L (j : B) (v : B' →₀ ℝ) : gf M (simpleRoot j) (Lr χ ρ w b v) = ρ j * gf M' (simpleRoot (nd w b (χ.colour j))) v := by
  have h1 : ∀ i, gf M (simpleRoot j) (simpleRoot i) * Lr χ ρ w b v i = (if i = j then ρ j * v (nd w b (χ.colour j)) else 0) - v (nd w b (!χ.colour j)) * ((if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * ρ i) := fun i => by
    rw [Lr_apply]
    by_cases h : i = j
    · subst h; rw [F16.Glue.geometricForm_simpleRoot_self]; simp
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases hc : χ.colour i = χ.colour j
      · have h2 := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ (Ne.symm h) hc.symm
        have h3 := h2
        rw [F16.Glue.geometricForm_simpleRoot_simpleRoot] at h3
        rw [h2, neg_eq_zero.1 h3]; ring
      · have h2 : χ.colour i = !χ.colour j := by cases h3 : χ.colour i <;> cases h4 : χ.colour j <;> simp_all
        rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, h2]; ring
  rw [form_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, ite_eq_left (Finset.mem_univ j), ← Finset.mul_sum, P.eig, gf_nd r, hh]
  ring

/-- **the reflections of `I_2(h)` are the products of the reflections of one colour**: each element of `I_2(h)` is induced by an element of `W` -/
theorem equi (g' : W') : ∃ g : W, ∀ v, Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' v) = F16.CoxeterSystem.geometricRepresentation cs g (Lr χ ρ w b v) := by
  induction g' using cs'.simple_induction with
  | simple i =>
    refine ⟨χ.prod (χ'.colour i), fun v => ?_⟩
    have h1 : F16.CoxeterSystem.geometricRepresentation cs (χ.prod (χ'.colour i)) (Lr χ ρ w b v) = Lr χ ρ w b v - ∑ j ∈ Finset.univ.filter (fun j => χ.colour j = χ'.colour i), (2 * gf M (simpleRoot j) (Lr χ ρ w b v)) • simpleRoot j :=
      F47.ResApi.prod_apply16 cs χ _ _
    rw [h1, F16.Glue.geometricRepresentation_simple_apply, map_sub, map_smul]
    congr 1
    rw [Finset.sum_congr rfl fun j hj => by rw [form_L r hh P, (Finset.mem_filter.1 hj).2, nd_col r]]
    ext k
    rw [Finsupp.smul_apply, Lr_apply, Finset.sum_apply', Finset.sum_filter]
    have h2 : ∀ j, (if χ.colour j = χ'.colour i then ((2 * (ρ j * gf M' (simpleRoot i) v)) • (simpleRoot j : B →₀ ℝ)) k else 0) = if j = k then (if χ.colour k = χ'.colour i then 2 * (ρ k * gf M' (simpleRoot i) v) else 0) else 0 := fun j => by
      by_cases hjk : j = k
      · subst hjk; simp [simpleRoot]
      · simp [simpleRoot, hjk]
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_ite_eq' Finset.univ k]
    rw [ite_eq_left (Finset.mem_univ k)]
    by_cases hc : χ.colour k = χ'.colour i
    · rw [ite_eq_left hc, hc, nd_col r]; simp [simpleRoot]; ring
    · rw [ite_eq_right hc]
      have : nd w b (χ.colour k) ≠ i := fun h => hc (by rw [← h, col_nd r])
      simp [simpleRoot, this.symm]
  | one => exact ⟨1, fun v => by simp only [F16.Glue.geometricRepresentation_one_apply]⟩
  | mul g h h1 h2 =>
    obtain ⟨g', h1⟩ := h1; obtain ⟨h', h2⟩ := h2
    exact ⟨g' * h', fun v => by simp only [F16.Glue.geometricRepresentation_mul_apply, h1, h2]⟩

end Real

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2

open CLSOL (RR mem_RR one_RR refl_RR neg_RR simple_RR)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Real

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

/-- a root with its support in one colour class is a simple root or its negative -/
theorem supp_one {u : B →₀ ℝ} (hu : u ∈ RR cs) {c : Bool} (h : ∀ i, χ.colour i ≠ c → u i = 0) : ∃ j, χ.colour j = c ∧ (u = simpleRoot j ∨ u = -simpleRoot j) := by
  have key : ∀ u ∈ RR cs, IsNonneg u → (∀ i, χ.colour i ≠ c → u i = 0) → ∃ j, χ.colour j = c ∧ u = simpleRoot j := fun u hu hn h => by
    have hu0 : u ≠ 0 := fun h0 => by have := one_RR cs hu; rw [h0] at this; simp at this
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hu0
    rw [Finsupp.zero_apply] at hj
    have hjc : χ.colour j = c := by by_contra hc; exact hj (h j hc)
    have hjp : 0 < u j := lt_of_le_of_ne (hn j) hj.symm
    have h1 : gf M (simpleRoot j) u = u j := by
      rw [form_sum, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h, F16.Glue.geometricForm_simpleRoot_self, one_mul]
      by_cases hc : χ.colour i = c
      · rw [F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hi.symm (hjc.trans hc.symm), zero_mul]
      · rw [h i hc, mul_zero]
    have h2 := refl_RR cs (simple_RR cs j) hu
    rw [h1] at h2
    have h3 : (u - (2 * u j) • (simpleRoot j : B →₀ ℝ)) j = -u j := by simp [simpleRoot]; ring
    have h4 := (F9.Glue.root_nonneg_or_nonpos cs _ ((mem_RR cs).1 h2)).1.resolve_left fun h5 => by have := h5 j; rw [h3] at this; linarith
    have h5 : u = u j • simpleRoot j := by
      ext i
      by_cases hi : i = j
      · subst hi; simp [simpleRoot]
      · have h6 := h4 i
        have h7 : (u - (2 * u j) • (simpleRoot j : B →₀ ℝ)) i = u i := by simp [simpleRoot, Ne.symm hi]
        rw [h7] at h6
        rw [le_antisymm h6 (hn i)]; simp [simpleRoot, Ne.symm hi]
    have h6 := one_RR cs hu
    rw [h5, map_smul, map_smul, LinearMap.smul_apply, F16.Glue.geometricForm_simpleRoot_self] at h6
    have h7 : u j = 1 := by
      have : (u j - 1) * (u j + 1) = 0 := by simp only [smul_eq_mul, mul_one] at h6; linear_combination h6
      rcases mul_eq_zero.1 this with h | h <;> linarith
    exact ⟨j, hjc, by rw [h5, h7, one_smul]⟩
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ ((mem_RR cs).1 hu)).1 with h1 | h1
  · obtain ⟨j, h2, h3⟩ := key u hu h1 h; exact ⟨j, h2, Or.inl h3⟩
  · obtain ⟨j, h2, h3⟩ := key (-u) (neg_RR cs hu) (fun i => by simpa using h1 i) fun i hi => by simp [h i hi]
    exact ⟨j, h2, Or.inr (by rw [← h3, neg_neg])⟩

/-- `u` lies over `u'`: on the plane the linear form of `u` is a multiple of the linear form of `u'` -/
def Ov (χ : Bicolouring cs) (M' : CoxeterMatrix B') (ρ : B → ℝ) (w b : B') (u' : B' →₀ ℝ) (u : B →₀ ℝ) : Prop :=
  ∀ v, gf M u (Lr χ ρ w b v) = gf M u (Lr χ ρ w b u') * gf M' u' v

variable (r : R2 χ' w b)

include r

variable (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include hh P

/-- a root that vanishes at a point of the closed chamber of the plane has no coordinate at the nodes whose form is positive there -/
theorem van {u : B →₀ ℝ} (hu : u ∈ RR cs) {v : B' →₀ ℝ} (hv : ∀ i, 0 ≤ gf M' (simpleRoot i) v) (h : gf M u (Lr χ ρ w b v) = 0) {j : B} (hj : 0 < gf M' (simpleRoot (nd w b (χ.colour j))) v) : u j = 0 := by
  have h1 : ∑ i, u i * (ρ i * gf M' (simpleRoot (nd w b (χ.colour i))) v) = 0 := by
    rw [← h, F16.Glue.geometricForm_comm, form_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [F16.Glue.geometricForm_comm (Lr χ ρ w b v), form_L r hh P, mul_comm]
  have hp : ∀ i, 0 ≤ ρ i * gf M' (simpleRoot (nd w b (χ.colour i))) v := fun i => mul_nonneg (P.pos i).le (hv _)
  have hj' : ρ j * gf M' (simpleRoot (nd w b (χ.colour j))) v ≠ 0 := (mul_pos (P.pos j) hj).ne'
  rcases (F9.Glue.root_nonneg_or_nonpos cs _ ((mem_RR cs).1 hu)).1 with h2 | h2
  · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (h2 i) (hp i)).1 h1 j (Finset.mem_univ j))).resolve_right hj'
  · exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (h2 i) (hp i)).1 h1 j (Finset.mem_univ j))).resolve_right hj'

omit hh P in
theorem gf_zero {v : B' →₀ ℝ} (h1 : gf M' (simpleRoot b) v = 0) (h2 : gf M' (simpleRoot w) v = 0) : v = 0 := by
  have h3 : gf M' v v = 0 := by
    have h4 : gf M' (v b • simpleRoot b + v w • simpleRoot w) v = 0 := by
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, h1, h2]; simp
    rwa [← two_exp r v] at h4
  by_contra h
  exact (F16.Glue.geometricForm_pos cs' _ h).ne' h3

theorem ov_simple (j : B) : Ov χ M' ρ w b (simpleRoot (nd w b (χ.colour j))) (simpleRoot j) ∧ gf M (simpleRoot j) (Lr χ ρ w b (simpleRoot (nd w b (χ.colour j)))) = ρ j := by
  have h : gf M (simpleRoot j) (Lr χ ρ w b (simpleRoot (nd w b (χ.colour j)))) = ρ j := by rw [form_L r hh P, F16.Glue.geometricForm_simpleRoot_self, mul_one]
  exact ⟨fun v => by rw [h, form_L r hh P], h⟩

omit r hh P in
theorem ov_neg {u' : B' →₀ ℝ} {u : B →₀ ℝ} (h : Ov χ M' ρ w b u' u) : Ov χ M' ρ w b u' (-u) ∧ Ov χ M' ρ w b (-u') u :=
  ⟨fun v => by have := h v; simp only [map_neg, LinearMap.neg_apply]; rw [this]; ring, fun v => by have := h v; simp only [map_neg, LinearMap.neg_apply]; rw [this]; ring⟩

omit r hh P in
/-- transport by an element of `I_2(h)` -/
theorem ov_act {g' : W'} {g : W} (hg : ∀ v, Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' v) = F16.CoxeterSystem.geometricRepresentation cs g (Lr χ ρ w b v)) {u' : B' →₀ ℝ} {u : B →₀ ℝ} (h : Ov χ M' ρ w b u' u) :
    Ov χ M' ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' u') (F16.CoxeterSystem.geometricRepresentation cs g u) ∧
      gf M (F16.CoxeterSystem.geometricRepresentation cs g u) (Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' u')) = gf M u (Lr χ ρ w b u') := by
  have h1 : gf M (F16.CoxeterSystem.geometricRepresentation cs g u) (Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' u')) = gf M u (Lr χ ρ w b u') := by
    rw [hg, F16.Glue.geometricForm_geometricRepresentation]
  refine ⟨fun v => ?_, h1⟩
  have h2 : v = F16.CoxeterSystem.geometricRepresentation cs' g' (F16.CoxeterSystem.geometricRepresentation cs' g'⁻¹ v) := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  rw [h1, h2, hg, F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_geometricRepresentation, h]

omit r hh P in
theorem equi_inv {g' : W'} {g : W} (hg : ∀ v, Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' v) = F16.CoxeterSystem.geometricRepresentation cs g (Lr χ ρ w b v)) (v : B' →₀ ℝ) :
    Lr χ ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g'⁻¹ v) = F16.CoxeterSystem.geometricRepresentation cs g⁻¹ (Lr χ ρ w b v) := by
  have h := hg (F16.CoxeterSystem.geometricRepresentation cs' g'⁻¹ v)
  rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply] at h
  rw [h, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]

/-- **each root of `W` lies over a root of `I_2(h)`**, and its form is not zero on the plane -/
theorem ov_ex {u : B →₀ ℝ} (hu : u ∈ RR cs) : ∃ u' ∈ RR cs', Ov χ M' ρ w b u' u ∧ gf M u (Lr χ ρ w b u') ≠ 0 := by
  obtain ⟨v₀, hv0, hv⟩ : ∃ v₀ : B' →₀ ℝ, v₀ ≠ 0 ∧ gf M u (Lr χ ρ w b v₀) = 0 := by
    by_cases h : gf M u (Lr χ ρ w b (simpleRoot b)) = 0
    · exact ⟨simpleRoot b, fun h0 => by have := DFunLike.congr_fun h0 b; simp [simpleRoot] at this, h⟩
    · refine ⟨gf M u (Lr χ ρ w b (simpleRoot b)) • simpleRoot w - gf M u (Lr χ ρ w b (simpleRoot w)) • simpleRoot b, fun h0 => h ?_, by simp only [map_sub, map_smul, smul_eq_mul]; ring⟩
      have := DFunLike.congr_fun h0 w
      simpa [simpleRoot, (wb_ne r).symm] using this
  obtain ⟨g', hg'⟩ := F9.Glue.exists_mem_closedChamber cs' v₀
  obtain ⟨g, hg⟩ := equi r hh P g'
  have hu1 : F16.CoxeterSystem.geometricRepresentation cs g u ∈ RR cs := (mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((mem_RR cs).1 hu))
  set x := F16.CoxeterSystem.geometricRepresentation cs' g' v₀ with hx
  have hx0 : x ≠ 0 := fun h => hv0 (by
    have := congrArg (F16.CoxeterSystem.geometricRepresentation cs' g'⁻¹) h
    rwa [hx, ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply, map_zero] at this)
  have hxc : ∀ i, 0 ≤ gf M' (simpleRoot i) x := fun i => hg' i
  have h1 : gf M (F16.CoxeterSystem.geometricRepresentation cs g u) (Lr χ ρ w b x) = 0 := by rw [hx, hg, F16.Glue.geometricForm_geometricRepresentation, hv]
  have hne : F16.CoxeterSystem.geometricRepresentation cs g u ≠ 0 := fun h0 => by have := one_RR cs hu1; rw [h0] at this; simp at this
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hne
  rw [Finsupp.zero_apply] at hj
  have h2 : ∀ i, gf M' (simpleRoot (nd w b (χ.colour i))) x ≠ 0 → (F16.CoxeterSystem.geometricRepresentation cs g u) i = 0 := fun i hi => van r hh P hu1 hxc h1 (lt_of_le_of_ne (hxc _) hi.symm)
  have h3 : gf M' (simpleRoot (nd w b (χ.colour j))) x = 0 := by by_contra h; exact hj (h2 j h)
  obtain ⟨k, hk, hk'⟩ := supp_one (χ := χ) hu1 (c := χ.colour j) fun i hi => h2 i fun h4 => hx0 (by
    have h5 : χ.colour i = !χ.colour j := by cases h6 : χ.colour i <;> cases h7 : χ.colour j <;> simp_all
    rw [h5] at h4
    cases h6 : χ.colour j <;> rw [h6] at h3 h4
    · exact gf_zero r h4 h3
    · exact gf_zero r h3 h4)
  obtain ⟨o1, o2⟩ := ov_simple r hh P k
  have hgi := equi_inv hg
  have h4 : F16.CoxeterSystem.geometricRepresentation cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation cs g u) = u := by
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
  refine ⟨F16.CoxeterSystem.geometricRepresentation cs' g'⁻¹ (simpleRoot (nd w b (χ.colour k))), (mem_RR cs').2 (F16.Glue.geometricRepresentation_mem_roots cs' _ (F16.Glue.simpleRoot_mem_roots cs' _)), ?_⟩
  rcases hk' with e | e
  · obtain ⟨a1, a2⟩ := ov_act hgi o1
    rw [← e, h4] at a1 a2
    exact ⟨a1, by rw [a2, e, o2]; exact (P.pos k).ne'⟩
  · obtain ⟨a1, a2⟩ := ov_act hgi (ov_neg o1).1
    rw [← e, h4] at a1 a2
    exact ⟨a1, by rw [a2, e, map_neg, LinearMap.neg_apply, o2]; exact neg_ne_zero.2 (P.pos k).ne'⟩

/-- the root of `I_2(h)` under a root is unique up to the sign -/
theorem ov_uniq {u : B →₀ ℝ} (hu : u ∈ RR cs) {u' u'' : B' →₀ ℝ} (h' : u' ∈ RR cs') (h'' : u'' ∈ RR cs') (o' : Ov χ M' ρ w b u' u) (o'' : Ov χ M' ρ w b u'' u) : gf M u (Lr χ ρ w b u') ≠ 0 ∧ (u'' = u' ∨ u'' = -u') := by
  obtain ⟨u₀, -, -, h0⟩ := ov_ex r hh P hu
  have h1 : gf M u (Lr χ ρ w b u') ≠ 0 := fun h => h0 (by rw [o' u₀, h, zero_mul])
  have h2 : gf M u (Lr χ ρ w b u'') = gf M u (Lr χ ρ w b u') * gf M' u' u'' := o' u''
  have h3 : gf M u (Lr χ ρ w b u') = gf M u (Lr χ ρ w b u'') * gf M' u'' u' := o'' u'
  rw [F16.Glue.geometricForm_comm u'' u'] at h3
  set t := gf M' u' u'' with ht
  have h4 : t * t = 1 := mul_left_cancel₀ h1 (by rw [mul_one]; nth_rewrite 2 [h3]; rw [h2]; ring)
  refine ⟨h1, ?_⟩
  have h5 : u'' = t • u' := by
    have h6 : gf M' (u'' - t • u') (u'' - t • u') = 0 := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, one_RR cs' h', one_RR cs' h'', F16.Glue.geometricForm_comm u'' u', ← ht]
      linear_combination -h4
    by_contra h
    exact (F16.Glue.geometricForm_pos cs' _ (sub_ne_zero.2 h)).ne' h6
  have h6 : (t - 1) * (t + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h6 with h | h
  · left; rw [h5, sub_eq_zero.1 h, one_smul]
  · right; rw [h5, eq_neg_of_add_eq_zero_left h, neg_one_smul]

end Real

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2

open CLSOL (RR mem_RR one_RR refl_RR neg_RR simple_RR)

open CLHREAL (ptt ptt_surj pr_ptt cv_add cv_smul)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Sum

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

theorem Lc_apply (ρ : B → ℝ) (z : B' → ℂ) (j : B) : Lc χ ρ w b z j = (ρ j : ℂ) * z (nd w b (χ.colour j)) := rfl

theorem Lc_cv (ρ : B → ℝ) (v : B' →₀ ℝ) : Lc χ ρ w b (cv v) = cv (Lr χ ρ w b v) := by
  funext j; rw [Lc_apply]; unfold cv; rw [Lr_apply]; push_cast; rfl

theorem pr_L {ρ : B → ℝ} {u' : B' →₀ ℝ} {u : B →₀ ℝ} {t : ℝ} (h : ∀ v, gf M u (Lr χ ρ w b v) = t * gf M' u' v) (z : B' → ℂ) : pr M u (Lc χ ρ w b z) = (t : ℂ) * pr M' u' z := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  have : Lc χ ρ w b (ptt x y) = ptt (Lr χ ρ w b x) (Lr χ ρ w b y) := by rw [ptt, map_add, map_smul, Lc_cv, Lc_cv, ptt]
  rw [this, pr_ptt, pr_ptt, h, h]; push_cast; ring

variable (r : R2 χ' w b)

include r

variable (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include hh P

/-- the roots over a simple root of `I_2(h)` are the simple roots of one colour and their negatives -/
theorem ov_simple_iff (i : B') {u : B →₀ ℝ} (hu : u ∈ RR cs) : Ov χ M' ρ w b (simpleRoot i) u ↔ ∃ j, χ.colour j = χ'.colour i ∧ (u = simpleRoot j ∨ u = -simpleRoot j) := by
  constructor
  · intro h
    obtain ⟨ω, hω⟩ := F8.exists_isFundamentalWeights cs'
    set k := nd w b (!χ'.colour i) with hk
    have hki : i ≠ k := fun e => by have := congrArg χ'.colour e; rw [hk, col_nd r] at this; cases h1 : χ'.colour i <;> rw [h1] at this <;> exact Bool.noConfusion this
    have h1 : ∀ l, gf M' (simpleRoot l) (ω k) = if l = k then 1 else 0 := fun l => hω k l
    refine supp_one (χ := χ) hu fun j hj => van r hh P hu (v := ω k) (fun l => by rw [h1]; split_ifs <;> norm_num) ?_ ?_
    · rw [h (ω k), h1, ite_eq_right hki, mul_zero]
    · have h2 : χ.colour j = !χ'.colour i := by cases h3 : χ.colour j <;> cases h4 : χ'.colour i <;> simp_all
      rw [h2, ← hk, h1, ite_eq_left rfl]; exact one_pos
  · rintro ⟨j, hj, rfl | rfl⟩
    · have := (ov_simple r hh P j).1; rwa [hj, nd_col r] at this
    · have := (ov_neg (ov_simple r hh P j).1).1; rwa [hj, nd_col r] at this

open Classical in
/-- **the roots over one root**: `∑_(u over u') (u, L u') u = 2 L u'` -/
theorem fib_simple (i : B') : ∑ u ∈ RR cs, (if Ov χ M' ρ w b (simpleRoot i) u then gf M u (Lr χ ρ w b (simpleRoot i)) • u else 0) = (2 : ℝ) • Lr χ ρ w b (simpleRoot i) := by
  have hs : ∀ j k : B, (simpleRoot j : B →₀ ℝ) ≠ -simpleRoot k := fun j k h => by
    have := DFunLike.congr_fun h j
    by_cases e : k = j
    · subst e; simp [simpleRoot] at this; linarith
    · simp [simpleRoot, e] at this
  have hinj : Function.Injective fun j : B => (simpleRoot j : B →₀ ℝ) := fun j k h => by
    by_contra e
    have := DFunLike.congr_fun h j
    simp [simpleRoot, Ne.symm e] at this
  set S := Finset.univ.filter fun j => χ.colour j = χ'.colour i with hS
  have h1 : (RR cs).filter (fun u => Ov χ M' ρ w b (simpleRoot i) u) = S.image (fun j => (simpleRoot j : B →₀ ℝ)) ∪ S.image (fun j => -(simpleRoot j : B →₀ ℝ)) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, h3, h4 | h4⟩ := (ov_simple_iff r hh P i h1).1 h2
      · exact Or.inl ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, h4.symm⟩
      · exact Or.inr ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, h4.symm⟩
    · rintro (⟨j, h3, rfl⟩ | ⟨j, h3, rfl⟩)
      · exact ⟨simple_RR cs j, (ov_simple_iff r hh P i (simple_RR cs j)).2 ⟨j, (Finset.mem_filter.1 h3).2, Or.inl rfl⟩⟩
      · exact ⟨neg_RR cs (simple_RR cs j), (ov_simple_iff r hh P i (neg_RR cs (simple_RR cs j))).2 ⟨j, (Finset.mem_filter.1 h3).2, Or.inr rfl⟩⟩
  have h2 : Disjoint (S.image (fun j => (simpleRoot j : B →₀ ℝ))) (S.image (fun j => -(simpleRoot j : B →₀ ℝ))) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 hu'
    exact hs j k h.symm
  have h3 : ∀ j ∈ S, gf M (simpleRoot j) (Lr χ ρ w b (simpleRoot i)) = ρ j := fun j hj => by
    have := (ov_simple r hh P j).2; rwa [(Finset.mem_filter.1 hj).2, nd_col r] at this
  rw [← Finset.sum_filter, h1, Finset.sum_union h2, Finset.sum_image fun j _ k _ h => hinj h, Finset.sum_image fun j _ k _ h => hinj (neg_injective h), ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j hj => (by rw [map_neg, LinearMap.neg_apply, h3 j hj]; module : _ = (2 * ρ j) • (simpleRoot j : B →₀ ℝ))]
  ext k
  rw [Finset.sum_apply', hS, Finset.sum_filter, Finsupp.smul_apply, Lr_apply]
  have h4 : ∀ j, (if χ.colour j = χ'.colour i then ((2 * ρ j) • (simpleRoot j : B →₀ ℝ)) k else 0) = if j = k then (if χ.colour k = χ'.colour i then 2 * ρ k else 0) else 0 := fun j => by
    by_cases hjk : j = k
    · subst hjk; simp [simpleRoot]
    · simp [simpleRoot, hjk]
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_ite_eq' Finset.univ k, ite_eq_left (Finset.mem_univ k)]
  by_cases hc : χ.colour k = χ'.colour i
  · rw [ite_eq_left hc, hc, nd_col r]; simp [simpleRoot]
  · rw [ite_eq_right hc]
    have : nd w b (χ.colour k) ≠ i := fun h => hc (by rw [← h, col_nd r])
    simp [simpleRoot, this.symm]

open Classical in
theorem fib_all {u' : B' →₀ ℝ} (hu' : u' ∈ RR cs') : ∑ u ∈ RR cs, (if Ov χ M' ρ w b u' u then gf M u (Lr χ ρ w b u') • u else 0) = (2 : ℝ) • Lr χ ρ w b u' := by
  obtain ⟨g', i, rfl⟩ := (mem_RR cs').1 hu'
  obtain ⟨g, hg⟩ := equi r hh P g'
  have hgi := equi_inv hg
  have hm : ∀ g : W, ∀ u ∈ RR cs, F16.CoxeterSystem.geometricRepresentation cs g u ∈ RR cs := fun g u hu => (mem_RR cs).2 (F16.Glue.geometricRepresentation_mem_roots cs g ((mem_RR cs).1 hu))
  have e1 : ∀ u, F16.CoxeterSystem.geometricRepresentation cs g (F16.CoxeterSystem.geometricRepresentation cs g⁻¹ u) = u := fun u => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel, F16.Glue.geometricRepresentation_one_apply]
  have e2 : ∀ u, F16.CoxeterSystem.geometricRepresentation cs g⁻¹ (F16.CoxeterSystem.geometricRepresentation cs g u) = u := fun u => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
  have e3 : ∀ u, F16.CoxeterSystem.geometricRepresentation cs' g'⁻¹ (F16.CoxeterSystem.geometricRepresentation cs' g' u) = u := fun u => by
    rw [← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
  have h1 := congrArg (F16.CoxeterSystem.geometricRepresentation cs g) (fib_simple r hh P i)
  rw [map_smul, ← hg, map_sum] at h1
  refine Eq.trans (Eq.symm ?_) h1
  refine Finset.sum_nbij' (F16.CoxeterSystem.geometricRepresentation cs g) (F16.CoxeterSystem.geometricRepresentation cs g⁻¹) (hm g) (hm g⁻¹) (fun u _ => e2 u) (fun u _ => e1 u) fun u _ => ?_
  have h2 : Ov χ M' ρ w b (F16.CoxeterSystem.geometricRepresentation cs' g' (simpleRoot i)) (F16.CoxeterSystem.geometricRepresentation cs g u) ↔ Ov χ M' ρ w b (simpleRoot i) u := by
    constructor
    · intro h; have := (ov_act hgi h).1; rwa [e2, e3] at this
    · intro h; exact (ov_act hg h).1
  by_cases h : Ov χ M' ρ w b (simpleRoot i) u
  · rw [ite_eq_left h, ite_eq_left (h2.2 h), map_smul, (ov_act hg h).2]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h2.1 h'), map_zero]

/-- **the sum over the roots of `W` restricts to the sum over the roots of `I_2(h)`** -/
theorem sum_L (A : (B →₀ ℝ) →ₗ[ℝ] ℂ) (ξ η z : B' → ℂ) :
    ∑ u ∈ RR cs, pr M u (Lc χ ρ w b ξ) * pr M u (Lc χ ρ w b η) / pr M u (Lc χ ρ w b z) * A u = ∑ u' ∈ RR cs', pr M' u' ξ * pr M' u' η / pr M' u' z * A (Lr χ ρ w b u') := by
  classical
  let G : (B' →₀ ℝ) → ℂ := fun u' => pr M' u' ξ * pr M' u' η / pr M' u' z
  have hG : ∀ u', G (-u') = -G u' := fun u' => by simp only [G, CLSOL.pr_neg]; rw [neg_mul_neg, div_neg]
  have h1 : ∀ u' ∈ RR cs', G u' * A (Lr χ ρ w b u') = (1 / 2 : ℂ) * ∑ u ∈ RR cs, (if Ov χ M' ρ w b u' u then G u' * ((gf M u (Lr χ ρ w b u') : ℝ) : ℂ) * A u else 0) := fun u' hu' => by
    have h2 := congrArg A (fib_all r hh P hu')
    rw [map_smul, map_sum, Complex.real_smul] at h2
    have h3 : ∑ u ∈ RR cs, (if Ov χ M' ρ w b u' u then G u' * ((gf M u (Lr χ ρ w b u') : ℝ) : ℂ) * A u else 0) = G u' * ∑ u ∈ RR cs, A (if Ov χ M' ρ w b u' u then gf M u (Lr χ ρ w b u') • u else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : Ov χ M' ρ w b u' u
      · rw [ite_eq_left h, ite_eq_left h, map_smul, Complex.real_smul]; ring
      · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero]
    rw [h3, h2]; push_cast; ring
  rw [Finset.sum_congr rfl fun u' hu' => (h1 u' hu' : pr M' u' ξ * pr M' u' η / pr M' u' z * A (Lr χ ρ w b u') = _), ← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨u₀, h0, ho, hne⟩ := ov_ex r hh P hu
  have hn0 : u₀ ≠ -u₀ := fun h => by
    have h2 : (2 : ℝ) • u₀ = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel _
    have h3 := one_RR cs' h0
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero] at h3; simp at h3
  have h2 : ∑ u' ∈ RR cs', (if Ov χ M' ρ w b u' u then G u' * ((gf M u (Lr χ ρ w b u') : ℝ) : ℂ) * A u else 0) = ∑ u' ∈ ({u₀, -u₀} : Finset (B' →₀ ℝ)), (if Ov χ M' ρ w b u' u then G u' * ((gf M u (Lr χ ρ w b u') : ℝ) : ℂ) * A u else 0) := by
    refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => ?_).symm
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact h0
      · rw [Finset.mem_singleton.1 hx]; exact neg_RR cs' h0
    · refine ite_eq_right fun h => hx' ?_
      rcases (ov_uniq r hh P hu h0 hx ho h).2 with rfl | rfl <;> simp
  rw [h2, Finset.sum_pair hn0, ite_eq_left ho, ite_eq_left (ov_neg ho).2, hG, map_neg, map_neg]
  have hc : ((gf M u (Lr χ ρ w b u₀) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  rw [pr_L ho ξ, pr_L ho η, pr_L ho z]
  show _ = 1 / 2 * (pr M' u₀ ξ * pr M' u₀ η / pr M' u₀ z * _ * A u + _)
  push_cast
  by_cases hz : pr M' u₀ z = 0
  · simp only [G, hz]; simp
  · simp only [G]; field_simp; ring

/-- **a solution of `W` restricts on the plane to a solution of `I_2(h)`**, at each point of the plane -/
theorem sol_L (ho : χ'.order = χ.order) {f : (B → ℂ) → ℂ} {z₀ : B' → ℂ} (hf : IsSol cs χ f (Lc χ ρ w b z₀)) : IsSol cs' χ' (fun z => f (Lc χ ρ w b z)) z₀ := by
  classical
  set L := Lc χ ρ w b with hLd
  have hL : Tendsto L (𝓝 z₀) (𝓝 (L z₀)) := L.continuous.tendsto _
  refine ⟨hf.1.comp (L.analyticAt z₀), ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₀, fderiv ℂ (fun z => f (L z)) z = (fderiv ℂ f (L z)).comp L := by
    filter_upwards [hL.eventually hf.1.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasFDerivAt.comp z L.hasFDerivAt).fderiv
  filter_upwards [h1.eventually_nhds, hL.eventually hf.1.eventually_analyticAt, hL.eventually hf.2] with z h2 h3 h4
  constructor
  · intro ξ η
    have h5 : (fun w => fderiv ℂ (fun z => f (L z)) w η) =ᶠ[𝓝 z] fun w => fderiv ℂ f (L w) (L η) := by
      filter_upwards [h2] with w hw
      rw [hw]; rfl
    have h6 : DifferentiableAt ℂ (fun w => fderiv ℂ f w (L η)) (L z) := (h3.fderiv.differentiableAt).clm_apply (differentiableAt_const _)
    have h7 : fderiv ℂ (fun w => fderiv ℂ f (L w) (L η)) z = (fderiv ℂ (fun w => fderiv ℂ f w (L η)) (L z)).comp L := (h6.hasFDerivAt.comp z L.hasFDerivAt).fderiv
    rw [h5.fderiv_eq, h7, ContinuousLinearMap.comp_apply, h4.1, h2.self_of_nhds]
    let A : (B →₀ ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun v => fderiv ℂ f (L z) (cv v)
        map_add' := fun v w => by rw [← map_add, cv_add]
        map_smul' := fun r v => by rw [cv_smul, map_smul]; simp }
    have k1 := CLSOL.pos_sum cs (fun u => pr M u (L ξ) * pr M u (L η) / pr M u (L z) * fderiv ℂ f (L z) (cv u)) fun u => by
      simp only [CLSOL.pr_neg, CLSOL.cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]
    have k2 := CLSOL.pos_sum cs' (fun u => pr M' u ξ * pr M' u η / pr M' u z * ((fderiv ℂ f (L z)).comp L) (cv u)) fun u => by
      simp only [CLSOL.pr_neg, CLSOL.cv_neg, map_neg]; rw [neg_mul_neg, div_neg, neg_mul_neg]
    refine k1.trans (Eq.trans ?_ k2.symm)
    congr 1
    refine (sum_L r hh P A ξ η z).trans (Finset.sum_congr rfl fun u' _ => ?_)
    rw [ContinuousLinearMap.comp_apply, hLd, Lc_cv]; rfl
  · rw [h2.self_of_nhds, ContinuousLinearMap.comp_apply, h4.2, ho]

end Sum

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 OBEDGE CLORTH

open CLBOUND (BV good_tube closure_tube expand)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Base

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

theorem pr_Ls (j : B) (z : B' → ℂ) : pr M (simpleRoot j) (Lc χ ρ w b z) = (ρ j : ℂ) * pr M' (simpleRoot (nd w b (χ.colour j))) z :=
  pr_L (form_L r hh P j) z

theorem tube_L {z : B' → ℂ} (hz : z ∈ tube M') : Lc χ ρ w b z ∈ tube M := fun j => by
  rw [pr_Ls r hh P, Complex.re_ofReal_mul]; exact mul_pos (P.pos j) (hz _)

theorem ctube_L (hM : IsIrreducible M) {z : B' → ℂ} (hz : z ∈ closure (tube M')) : Lc χ ρ w b z ∈ closure (tube M) := by
  rw [closure_tube cs' χ' r.irr] at hz
  rw [closure_tube cs χ hM]
  intro j
  rw [pr_Ls r hh P, Complex.re_ofReal_mul]; exact mul_nonneg (P.pos j).le (hz _)

theorem bv_L (hM : IsIrreducible M) (ho : χ'.order = χ.order) {F : (B → ℂ) → ℂ} (h : BV cs χ (tube M) F) : BV cs' χ' (tube M') fun z => F (Lc χ ρ w b z) :=
  ⟨fun z hz => sol_L r hh P ho (h.1 _ (tube_L r hh P hz)), h.2.comp (Lc χ ρ w b).continuous.continuousOn fun z hz => ctube_L r hh P hM hz⟩

/-- **the base frame of `W` on the plane is the base pair of `I_2(h)`**, with positive factors -/
theorem base_L (hM : IsIrreducible M) (ho : χ'.order = χ.order) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)
    {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasis cs' χ' ω' p') :
    ∃ s : B → ℝ, (∀ j, 0 < s j) ∧ ∀ z ∈ closure (tube M'), ∀ j, p j (Lc χ ρ w b z) = (s j : ℂ) * p' (nd w b (χ.colour j)) z := by
  have e1 : ∀ i, Lc χ ρ w b (cv (ω' i)) = re2c fun j => Lr χ ρ w b (ω' i) j := fun i => by rw [Lc_cv]; rfl
  have e2 : ∀ i k, prR M (simpleRoot k) (fun j => Lr χ ρ w b (ω' i) j) = if nd w b (χ.colour k) = i then ρ k else 0 := fun i k => by
    have h : gf M' (simpleRoot (nd w b (χ.colour k))) (ω' i) = if nd w b (χ.colour k) = i then 1 else 0 := hω' i _
    rw [prR_coe, form_L r hh P, h]; split_ifs <;> simp
  have e3 : ∀ i, (fun j => Lr χ ρ w b (ω' i) j) ∈ cCh M := fun i k => by rw [e2]; split_ifs; exacts [(P.pos k).le, le_rfl]
  refine ⟨fun j => PP p (fun k => Lr χ ρ w b (ω' (nd w b (χ.colour j))) k) j, fun j => ?_, fun z hz j => ?_⟩
  · have h1 := PP_sign cs hM hω hp (e3 (nd w b (χ.colour j))) j
    refine lt_of_le_of_ne h1.1 fun h => ?_
    have h2 := h1.2.1 h.symm
    rw [e2, ite_eq_left rfl] at h2
    exact (P.pos j).ne' h2
  · rw [expand cs' χ' r.irr hω' hp'.1 hp'.2 (bv_L r hh P hM ho (hp.1 j)) z hz, Finset.sum_eq_single (nd w b (χ.colour j)) (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [e1, edge_real cs hM hω hp (e3 _)]
    · have h1 : PP p (fun k => Lr χ ρ w b (ω' i) k) j = 0 := (PP_sign cs hM hω hp (e3 i) j).2.2 (by rw [e2, ite_eq_right (Ne.symm hi)])
      show p j (Lc χ ρ w b (cv (ω' i))) * _ = 0
      rw [e1, edge_real cs hM hω hp (e3 _), h1]; simp

end Base

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH CLRK2HOL

open CLBOUND (BV good_tube closure_tube)

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {w b : B}

local notation "η" => eta (Bicolouring.order χ)

local notation "δ" => dd (Bicolouring.order χ)

local notation "ϑ" => th (Bicolouring.order χ)

variable (r : R2 χ w b)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)

variable {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include r hω hp

/-- the theorem `CLRK2HOL.nmap_ex` with one more conclusion: `n(iy)` is a point of the open real chamber for `y > 0`. The proof is a copy of the proof there; the part `REAL` is new. -/
theorem nmap_real : ∃ n xi A, NMap χ w b ω p n xi A ∧ ∀ y : ℝ, 0 < y → ∃ x ∈ oCh M, n (Complex.I * y) = re2c x := by
  classical
  obtain ⟨C₀, C₁, u, v, T⟩ := dat_ex r hω hp
  obtain ⟨xi, xc, hx⟩ := xi_ex T.H T.S
  have hη0 := mul_inv_cancel₀ (eta_ne χ.order)
  have hs := sin_pos (hm3 r)
  have K : ∀ z ∈ Omc, xi z ∈ Kd χ.order := fun z hz => by
    by_cases h : z ∈ Om
    · exact ball_Kd ((hx z hz).2.2.2.2.1 h)
    · obtain ⟨φ, h1, h2, -⟩ := (hx z hz).2.2.2.2.2 h
      rw [h2]; exact bp_Kd r hω h1
  have TR : ∀ z ∈ Omc, p b (Nn χ w b ω (xi z)) = Complex.exp (kap χ * lg χ.order (xi z)) * qB χ.order C₀ C₁ (xi z) ∧
      Complex.I * p w (Nn χ w b ω (xi z)) = Complex.exp (kap χ * lg χ.order (xi z)) * qW χ.order C₀ C₁ (xi z) := fun z hz => by
    by_cases h : z ∈ Om
    · exact tr_disc r hω hp T ((hx z hz).2.2.2.2.1 h)
    · obtain ⟨φ, h1, h2, -⟩ := (hx z hz).2.2.2.2.2 h
      rw [h2]; exact tr_arc r hω hp T h1
  have TB : ∀ z ∈ Omc, Nn χ w b ω (xi z) ∈ OBEDGE.tube M := fun z hz => by
    by_cases h : z ∈ Om
    · exact Nn_tube r hω ((hx z hz).2.2.2.2.1 h)
    · obtain ⟨φ, h1, h2, -⟩ := (hx z hz).2.2.2.2.2 h
      obtain ⟨P, Q, hP, hQ, -, hN⟩ := Nn_arc r hω h1
      rw [h2, hN, mem_tube r, X_vec r hω, Y_vec r hω]; exact ⟨by simpa using hP, by simpa using hQ⟩
  have RT : ∀ z ∈ Omc, p b (Nn χ w b ω (xi z)) ≠ 0 ∧ Complex.I * p w (Nn χ w b ω (xi z)) = z * p b (Nn χ w b ω (xi z)) := fun z hz => by
    obtain ⟨t1, t2⟩ := TR z hz
    refine ⟨by rw [t1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hx z hz).2.2.1, ?_⟩
    rw [t2, t1, (hx z hz).2.1]; ring
  have AG : ∀ z : ℂ, z.re = 0 → 0 < z.im → sg w b (Nn χ w b ω (xi (-1 / z))) = Nn χ w b ω (xi z) := fun z h1 h2 => by
    have h0 : z ≠ 0 := fun h => by rw [h] at h2; exact lt_irrefl _ h2
    have hz : z ∈ Omc := ⟨h0, Or.inl h1.ge⟩
    have hz' : -1 / z ∈ Omc := Q2c_inv ⟨h1.le, h2⟩
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 h0
    have n1 : z ∉ Om := fun h => by rcases h with h | h <;> linarith
    have n2 : -1 / z ∉ Om := fun h => by
      rcases h with h | h
      · rw [neg_inv_re, h1] at h; simp at h
      · rw [neg_inv_im] at h; exact absurd (div_pos h2 hns) (not_lt.2 h.le)
    obtain ⟨φ, a1, a2, -⟩ := (hx z hz).2.2.2.2.2 n1
    obtain ⟨φ', b1, b2, -⟩ := (hx _ hz').2.2.2.2.2 n2
    obtain ⟨P, Q, c1, c2, c3, c4⟩ := Nn_arc r hω a1
    obtain ⟨P', Q', d1, d2, d3, d4⟩ := Nn_arc r hω b1
    have e1 := (RT z hz).2
    have e2 := (RT _ hz').2
    rw [a2, c4] at e1
    rw [b2, d4] at e2
    rw [a2, b2, c4, d4, sg_vec r hω]
    have hzi : z = Complex.I * (z.im : ℂ) := by rw [mul_comm]; exact Complex.ext (by simp [h1]) (by simp)
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hcl : vec w b ω P' Q' ∈ closure (OBEDGE.tube M) := subset_closure ((mem_tube r).2 (by rw [X_vec r hω, Y_vec r hω]; exact ⟨by simpa using d1, by simpa using d2⟩))
    have s1 := p_sg r hω hp hcl
    have s2 := p_sg' r hω hp hcl
    rw [sg_vec r hω] at s1 s2
    have g1 : p w (vec w b ω P Q) = (z.im : ℂ) * p b (vec w b ω P Q) := by
      apply mul_left_cancel₀ Complex.I_ne_zero; rw [e1]; nth_rewrite 1 [hzi]; ring
    have g2 : p w (vec w b ω Q' P') = (z.im : ℂ) * p b (vec w b ω Q' P') := by
      rw [s1, s2]
      have hz2 : z * (-1 / z) = -1 := mul_div_cancel₀ _ h0
      have : z * (Complex.I * p w (vec w b ω P' Q')) = -p b (vec w b ω P' Q') := by rw [e2, ← mul_assoc, hz2]; ring
      rw [hzi] at this
      linear_combination this - ((z.im : ℂ) * p w (vec w b ω P' Q')) * hI
    obtain ⟨f1, f2⟩ := real_uniq r hω hp T d2 d1 c1 c2 (by rw [mul_comm, d3, c3]) g2 g1
    rw [f1, f2]
  let n : ℂ → B → ℂ := fun z => if z ∈ Omc then Nn χ w b ω (xi z) else sg w b (Nn χ w b ω (xi (-1 / z)))
  have nA : ∀ z ∈ Omc, n z = Nn χ w b ω (xi z) := fun z hz => ite_eq_left hz
  have nB : ∀ z ∈ Q2c, n z = sg w b (Nn χ w b ω (xi (-1 / z))) := fun z hz => by
    by_cases h : z ∈ Omc
    · rw [nA z h]
      have h1 : z.re = 0 := le_antisymm hz.1 (h.2.resolve_right (not_lt.2 hz.2.le))
      exact (AG z h1 hz.2).symm
    · exact ite_eq_right h
  have cN : ContinuousOn (fun z => Nn χ w b ω (xi z)) Omc := (br_contN (χ := χ) (w := w) (b := b) (ω := ω)).comp xc K
  have cA : ContinuousOn n Omc := cN.congr nA
  have cB : ContinuousOn n Q2c := by
    have h1 : ContinuousOn (fun z : ℂ => -1 / z) Q2c := continuousOn_const.div continuousOn_id fun z hz h => by rw [h] at hz; exact lt_irrefl _ hz.2
    exact ((sg w b).continuous.comp_continuousOn (cN.comp h1 fun z hz => Q2c_inv hz)).congr nB
  have clA : IsClosed ({z : ℂ | 0 ≤ z.re} ∪ {z | z.im ≤ 0}) := (isClosed_le continuous_const Complex.continuous_re).union (isClosed_le Complex.continuous_im continuous_const)
  have clB : IsClosed ({z : ℂ | z.re ≤ 0} ∩ {z | 0 ≤ z.im}) := (isClosed_le Complex.continuous_re continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)
  have hcont : ContinuousOn n Complex.slitPlane := by
    intro z hz
    refine ContinuousWithinAt.mono ?_ slit_cover
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : z ∈ Omc
      · exact cA z h
      · refine continuousWithinAt_of_notMem_closure fun h1 => h ?_
        have h2 := closure_minimal (fun y (hy : y ∈ Omc) => (hy.2.imp id le_of_lt : y ∈ {z : ℂ | 0 ≤ z.re} ∪ {z | z.im ≤ 0})) clA h1
        refine ⟨Complex.slitPlane_ne_zero hz, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · rcases hz with h3 | h3
          · exact Or.inl h3.le
          · exact Or.inr (lt_of_le_of_ne h2 h3)
    · by_cases h : z ∈ Q2c
      · exact cB z h
      · refine continuousWithinAt_of_notMem_closure fun h1 => h ?_
        have h2 := closure_minimal (fun y (hy : y ∈ Q2c) => (⟨hy.1, hy.2.le⟩ : y ∈ {z : ℂ | z.re ≤ 0} ∩ {z | 0 ≤ z.im})) clB h1
        refine ⟨h2.1, lt_of_le_of_ne h2.2 fun h3 => ?_⟩
        rcases hz with h4 | h4
        · exact absurd h2.1 (not_le.2 h4)
        · exact h4 h3.symm
  have lowOm : ∀ z : ℂ, z.im < 0 → z ∈ Om ∧ z ∈ Omc := fun z hz => ⟨Or.inr hz, Om_sub (Or.inr hz)⟩
  have hrat : ∀ z ∈ Complex.slitPlane, p b (n z) ≠ 0 ∧ Complex.I * p w (n z) = z * p b (n z) := fun z hz => by
    rcases slit_cover hz with h | h
    · rw [nA z h]; exact RT z h
    · rw [nB z h]
      have h0 := Complex.slitPlane_ne_zero hz
      have h1 := Q2c_inv h
      obtain ⟨a1, a2⟩ := RT _ h1
      have hcl := subset_closure (TB _ h1)
      rw [p_sg r hω hp hcl, p_sg' r hω hp hcl]
      have hz2 : z * (-1 / z) = -1 := mul_div_cancel₀ _ h0
      constructor
      · intro h2; rw [h2, mul_zero] at a2
        exact (mul_ne_zero h1.1 a1) a2.symm
      · have a3 : z * (Complex.I * p w (Nn χ w b ω (xi (-1 / z)))) = -p b (Nn χ w b ω (xi (-1 / z))) := by rw [a2, ← mul_assoc, hz2]; ring
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination Complex.I * a3 - (z * p w (Nn χ w b ω (xi (-1 / z)))) * hI
  have hC : ∀ z ∈ Omc, xi z = 0 → z = -η := fun z hz h => by
    have a := hx z hz
    rw [h] at a
    have h1 := C1_q (C₀ := C₀) (C₁ := C₁) (hm3 r) 0
    rw [T.H.z1, a.2.1] at h1
    have h2 : (1 + η⁻¹ * z) * qB χ.order C₀ C₁ 0 = 0 := by linear_combination -h1
    have h3 := (mul_eq_zero.1 h2).resolve_right a.2.2.1
    linear_combination η * h3 - z * hη0
  have REAL : ∀ y : ℝ, 0 < y → ∃ x ∈ oCh M, n (Complex.I * y) = re2c x := fun y hy => by
    have h1 : Complex.I * (y : ℂ) ∈ Omc := ⟨mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy.ne'), Or.inl (by simp)⟩
    have h2 : Complex.I * (y : ℂ) ∉ Om := fun h => by
      rcases h with h | h
      · simp at h
      · simp at h; linarith
    obtain ⟨φ, a1, a2, -⟩ := (hx _ h1).2.2.2.2.2 h2
    obtain ⟨P, Q, c1, c2, c3, c4⟩ := Nn_arc r hω a1
    have h3 : n (Complex.I * y) = re2c fun j => P * ω b j + Q * ω w j := by
      rw [nA _ h1, a2, c4]; funext j; simp [CLRK2HOL.vec, re2c, cv]
    exact ⟨_, re2c_tube.1 (by rw [← h3, nA _ h1]; exact TB _ h1), h3⟩
  refine ⟨n, xi, fun z => qB χ.order C₀ C₁ (xi z), ⟨hcont, fun z hz => ?_, hrat, fun z hz => ?_, fun y hy => ?_, xc.mono fun z hz => (lowOm z hz).2, fun z hz => ?_, ?_, fun z hz h => ?_⟩, REAL⟩
  · rcases slit_cover hz with h | h
    · rw [nA z h]; exact TB z h
    · rw [nB z h]; exact (sg_tube r).2 (TB _ (Q2c_inv h))
  ·
    have h0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ hz
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.2 h0
    rcases le_total z.re 0 with h | h
    · rw [nB z ⟨h, hz⟩, sg_sg, nA _ (Q2c_inv ⟨h, hz⟩)]
    · have h1 : -1 / z ∈ Q2c := ⟨by rw [neg_inv_re]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) hns.le, by rw [neg_inv_im]; exact div_pos hz hns⟩
      rw [nB _ h1, nA z ⟨h0, Or.inl h⟩]
      congr 3
      field_simp
  ·
    have h1 : Complex.I * (y : ℂ) ∈ Omc := ⟨mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hy.ne'), Or.inl (by simp)⟩
    have h2 : Complex.I * (y : ℂ) ∉ Om := fun h => by
      rcases h with h | h
      · simp at h
      · simp at h; linarith
    obtain ⟨φ, a1, a2, -⟩ := (hx _ h1).2.2.2.2.2 h2
    obtain ⟨P, Q, c1, c2, c3, c4⟩ := Nn_arc r hω a1
    obtain ⟨U, V, b1, b2, -, -, b5, -⟩ := p_real r hω hp c1.le c2.le
    exact ⟨U, b5 c1, by rw [nA _ h1, a2, c4, b1]⟩
  ·
    obtain ⟨h1, h2⟩ := lowOm z hz
    have hcc : ((cc χ.order : ℝ) : ℂ) = η + η⁻¹ := eta_cc _
    have him : (z + cc χ.order).im = z.im := by simp
    have hne : z + cc χ.order ≠ 0 := fun h => by rw [h] at him; simp at him; linarith
    have hg : (-1 / (z + cc χ.order)).im < 0 := by rw [neg_inv_im, him]; exact div_neg_of_neg_of_pos hz (Complex.normSq_pos.2 hne)
    obtain ⟨g1, g2⟩ := lowOm _ hg
    obtain ⟨k1, k2, -⟩ := hx _ g2
    set x' := xi (-1 / (z + cc χ.order)) with hx'
    have R0 := T.H.r0 x' k1
    have R1 := T.H.r1 x' k1
    have hd := dd_ne (hm3 r)
    have q1 : qB χ.order C₀ C₁ (η⁻¹ ^ 2 * x') = -η⁻¹ * qW χ.order C₀ C₁ x' := by
      unfold qB qW; rw [R0, R1, div_eq_iff hd, ← mul_div_assoc, div_mul_cancel₀ _ hd]
      linear_combination (η⁻¹ * C₁ x') * hη0
    have q2 : qW χ.order C₀ C₁ (η⁻¹ ^ 2 * x') = η⁻¹ * (qB χ.order C₀ C₁ x' + cc χ.order * qW χ.order C₀ C₁ x') := by
      unfold qB qW; rw [R0, R1, hcc, div_eq_iff hd, ← mul_div_assoc, ← add_div, ← mul_div_assoc, div_mul_cancel₀ _ hd]
      linear_combination (-(C₀ x')) * hη0
    have e1 : xi z = η⁻¹ ^ 2 * x' := by
      refine ((hx z h2).2.2.2.1 _ (by rw [norm_mul, q_norm, one_mul]; exact k1) ?_).symm
      rw [q1, q2, k2]
      field_simp
      ring
    refine ⟨(hx z h2).2.2.2.2.1 h1, nA z h2, by rw [nA z h2]; exact (TR z h2).1, e1, ?_⟩
    show qB χ.order C₀ C₁ (xi z) = _
    rw [e1, q1, k2]
  ·
    have h1 : (-η).im < 0 := by rw [Complex.neg_im, eta_imm]; linarith
    refine ((hx _ (lowOm _ h1).2).2.2.2.1 0 (by simp) ?_).symm
    have h2 := C1_q (C₀ := C₀) (C₁ := C₁) (hm3 r) 0
    rw [T.H.z1] at h2
    linear_combination (-η) * h2 - (qW χ.order C₀ C₁ 0) * hη0
  ·
    have key : ∀ x, zpL χ w b (Nn χ w b ω x) * zmL χ w b (Nn χ w b ω x) = 0 → x = 0 := fun x h => by
      unfold Nn at h
      rw [map_smul, map_smul, br, zp_pq r hω, zm_pq r hω, smul_eq_mul, smul_eq_mul, mul_one] at h
      have h3 := Complex.exp_ne_zero (lg χ.order x)
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h3)).resolve_left h3
    rcases slit_cover hz with h1 | h1
    · rw [nA z h1] at h; exact hC z h1 (key _ h)
    · exfalso
      rw [nB z h1] at h
      have h2 : ∀ y : B → ℂ, zpL χ w b (sg w b y) * zmL χ w b (sg w b y) = zpL χ w b y * zmL χ w b y := fun y => by
        rw [zp_app, zm_app, zp_app, zm_app, X_sg r, Y_sg r]
        linear_combination (Xc M b y ^ 2 - Xc M w y ^ 2) * hη0
      rw [h2] at h
      have h3 := hC _ (Q2c_inv h1) (key _ h)
      have h4 := congrArg Complex.im h3
      rw [neg_inv_im, Complex.neg_im, eta_imm] at h4
      have h0 := Complex.slitPlane_ne_zero hz
      have := div_pos h1.2 (Complex.normSq_pos.2 h0)
      linarith

end Two

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 CLHREAL OBEDGE CLORTH CLRK2HOL

open CLBOUND (BV good_tube closure_tube)

open CLMAXI (IsFrame)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

theorem IsRLift.mono {cs : CoxeterSystem M W} {χ : Bicolouring cs} {P : Type*} [TopologicalSpace P] {Q : P → B → ℂ} {S T : Set P} {x : P → Reg cs} {N : P → (B → ℂ) →L[ℂ] (B → ℂ)} (h : IsRLift cs χ Q S x N) (hT : T ⊆ S) : IsRLift cs χ Q T x N :=
  fun p hp => ⟨(h p (hT hp)).1.mono hT, (h p (hT hp)).2.imp fun _ hg => ⟨hg.1, hg.2.filter_mono (nhdsWithin_mono p hT)⟩⟩

theorem TQ_slit : TQ ⊆ Complex.slitPlane := fun l h => by
  rw [Complex.mem_slitPlane_iff]; exact h.imp id fun h => h.ne'

end Def

section Scale

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

include hp in
/-- homogeneity of the frame `Q` in the tube -/
theorem QQ_hom {z : B → ℂ} {s : ℂ} (hz : z ∈ tube M) (hz' : Complex.exp s • z ∈ tube M) (hs : |s.im| < Real.pi) :
    QQ χ (fun _ => 1) p (Complex.exp s • z) = Complex.exp (kap χ * s) • QQ χ (fun _ => 1) p z := by
  funext j
  show kc χ j * (_ * p j (Complex.exp s • z)) = Complex.exp (kap χ * s) * (kc χ j * (_ * p j z))
  rw [hom_tube (hp.1 j).1 hz hz' hs]; ring

/-- the frame `Q`, transported by the scaling `e^(a/κ)` -/
noncomputable def gs (χ : Bicolouring cs) (p : B → (B → ℂ) → ℂ) (a : ℂ) (z : B → ℂ) : B → ℂ := Complex.exp (-a) • QQ χ (fun _ => 1) p (Complex.exp (a / kap χ) • z)

include hp in
/-- two transported frames with near scalings are equal near each point -/
theorem gs_ev {a a' : ℂ} {z : B → ℂ} (h1 : Complex.exp (a / kap χ) • z ∈ tube M) (h2 : Complex.exp (a' / kap χ) • z ∈ tube M) (hs : |((a' - a) / kap χ).im| < Real.pi) : gs χ p a' =ᶠ[𝓝 z] gs χ p a := by
  have hc : ∀ c : ℂ, Tendsto (fun y : B → ℂ => Complex.exp c • y) (𝓝 z) (𝓝 (Complex.exp c • z)) := fun c => (continuous_const_smul (Complex.exp c)).tendsto z
  filter_upwards [(hc _).eventually ((isOpen_tube (M := M)).mem_nhds h1), (hc _).eventually ((isOpen_tube (M := M)).mem_nhds h2)] with y k1 k2
  have hk := kap_ne (χ := χ)
  have e1 : Complex.exp (a' / kap χ) • y = Complex.exp ((a' - a) / kap χ) • (Complex.exp (a / kap χ) • y) := by
    rw [smul_smul, ← Complex.exp_add]; congr 2; ring
  unfold gs
  rw [e1] at k2 ⊢
  rw [QQ_hom hp k1 k2 hs, smul_smul, ← Complex.exp_add]
  congr 2
  rw [mul_div_cancel₀ _ hk]; ring

variable (hM : IsIrreducible M) (hω : F8.IsFundamentalWeights M ω)

include hp hM hω

/-- the transported frame is a frame -/
theorem gs_frame (e₀ : Reg cs) {a : ℂ} {z : B → ℂ} (hz : z ∈ LINEZ.RegC cs) (h1 : Complex.exp (a / kap χ) • z ∈ tube M) : IsFrame cs χ (gs χ p a) (lif cs e₀ z) := by
  have h3 : Fr cs χ (QQ χ (fun _ => 1) p) (Complex.exp (a / kap χ) • z) := QQ_frame cs hM hω hp (s := fun _ => 1) (fun _ => one_pos) h1
  exact REDUCE.frame_scale (g := QQ χ (fun _ => 1) p) (e := lif cs e₀ z) (e₁ := lif cs e₀ (Complex.exp (a / kap χ) • z)) (s := a / kap χ)
    (by rw [lif_vc cs e₀ hz, lif_vc cs e₀ (tube_reg cs hM χ h1)]) ((fr_lif e₀ (tube_reg cs hM χ h1)).2 h3) (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (Complex.exp (-a)) (Complex.exp_ne_zero _))

/-- **a lift from a path in the tube with a continuous logarithm**: if `m(λ)` is in the tube and `Q(m(λ)) = e^(a(λ)) q(λ)` with a continuous `a`, then `e^(-a/κ) m` is a flat lift of `q` -/
theorem lift_of (e₀ : Reg cs) {S : Set ℂ} (hS : IsOpen S) {m : ℂ → B → ℂ} {a : ℂ → ℂ} {q : ℂ → B → ℂ} (hm : ContinuousOn m S) (ha : ContinuousOn a S) (ht : ∀ l ∈ S, m l ∈ tube M)
    (hq : ∀ l ∈ S, QQ χ (fun _ => 1) p (m l) = Complex.exp (a l) • q l) :
    IsRLift cs χ q S (fun l => lif cs e₀ (Complex.exp (-(a l / kap χ)) • m l)) fun l => fderiv ℂ (gs χ p (a l)) (Complex.exp (-(a l / kap χ)) • m l) := by
  have hk := kap_ne (χ := χ)
  have hr : ∀ l ∈ S, Complex.exp (-(a l / kap χ)) • m l ∈ LINEZ.RegC cs := fun l hl => reg_smul (Complex.exp_ne_zero _) (tube_reg cs hM χ (ht l hl))
  have hb : ∀ l, Complex.exp (a l / kap χ) • Complex.exp (-(a l / kap χ)) • m l = m l := fun l => by
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  intro l₀ h0
  have cm := hm.continuousAt (hS.mem_nhds h0)
  have ca := ha.continuousAt (hS.mem_nhds h0)
  have cx : ContinuousAt (fun l => Complex.exp (-(a l / kap χ)) • m l) l₀ := (Complex.continuous_exp.continuousAt.comp (ca.div_const _).neg).smul cm
  refine ⟨(ContinuousAt.comp (f := fun l => Complex.exp (-(a l / kap χ)) • m l) (g := lif cs e₀) (lif_contR e₀ (hr l₀ h0)) cx).continuousWithinAt, gs χ p (a l₀),
    gs_frame hp hM hω e₀ (hr l₀ h0) (by rw [hb]; exact ht l₀ h0), ?_⟩
  have e4 : ∀ᶠ l in 𝓝 l₀, Complex.exp (a l₀ / kap χ) • Complex.exp (-(a l / kap χ)) • m l ∈ tube M := by
    have h1 : ContinuousAt (fun l => Complex.exp (a l₀ / kap χ) • Complex.exp (-(a l / kap χ)) • m l) l₀ :=
      ContinuousAt.comp (g := fun y : B → ℂ => Complex.exp (a l₀ / kap χ) • y) (f := fun l => Complex.exp (-(a l / kap χ)) • m l) (continuous_const_smul _).continuousAt cx
    refine h1.eventually ((isOpen_tube (M := M)).mem_nhds ?_)
    show Complex.exp (a l₀ / kap χ) • Complex.exp (-(a l₀ / kap χ)) • m l₀ ∈ _
    rw [hb]; exact ht l₀ h0
  have e3 : ∀ᶠ l in 𝓝 l₀, |((a l₀ - a l) / kap χ).im| < Real.pi := by
    have h1 : ContinuousAt (fun l => |((a l₀ - a l) / kap χ).im|) l₀ := (Complex.continuous_im.continuousAt.comp ((continuousAt_const.sub ca).div_const _)).abs
    refine h1.eventually (gt_mem_nhds ?_)
    show |((a l₀ - a l₀) / kap χ).im| < Real.pi
    rw [sub_self, zero_div]; simpa using Real.pi_pos
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hS.mem_nhds h0), mem_nhdsWithin_of_mem_nhds e3, mem_nhdsWithin_of_mem_nhds e4] with l hl k3 k4
  have hev := gs_ev hp (z := Complex.exp (-(a l / kap χ)) • m l) (a := a l) (a' := a l₀) (by rw [hb]; exact ht l hl) k4 k3
  rw [lif_vc cs e₀ (hr l hl)]
  refine ⟨?_, hev.fderiv_eq⟩
  rw [hev.self_of_nhds]
  unfold gs
  rw [hb, hq l hl, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

/-- at a real scaling of a real chamber point the frame of the lift is `dQ` -/
theorem gs_real {a : ℂ} (ha : a.im = 0) {z : B → ℂ} (hz : z ∈ tube M) : Complex.exp (-(a / kap χ)) • z ∈ tube M ∧ fderiv ℂ (gs χ p a) (Complex.exp (-(a / kap χ)) • z) = fderiv ℂ (QQ χ (fun _ => 1) p) (Complex.exp (-(a / kap χ)) • z) := by
  have hk : kap χ = ((((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by unfold kap; push_cast; rfl
  have h1 : a = ((a.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using ha)
  have h2 : ∃ t : ℝ, -(a / kap χ) = (t : ℂ) := ⟨-(a.re / (((χ.order : ℝ) + 2) / 2)), by rw [hk, h1]; push_cast; simp⟩
  obtain ⟨t, ht⟩ := h2
  have h3 : Complex.exp (-(a / kap χ)) • z ∈ tube M := fun j => by
    rw [ht, ← Complex.ofReal_exp, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos t) (hz j)
  refine ⟨h3, ?_⟩
  have h4 := gs_ev hp (z := Complex.exp (-(a / kap χ)) • z) (a := 0) (a' := a) (by rw [zero_div, Complex.exp_zero, one_smul]; exact h3)
    (by rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]; exact hz) (by
      rw [sub_zero, show a / kap χ = ((-t : ℝ) : ℂ) by push_cast; rw [← ht, neg_neg], Complex.ofReal_im, abs_zero]; exact Real.pi_pos)
  rw [h4.fderiv_eq]
  congr 1
  funext y
  unfold gs
  rw [neg_zero, zero_div, Complex.exp_zero, one_smul, one_smul]

end Scale

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2

section Perron

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- an irreducible system with at least two nodes has `h ≥ 3` -/
theorem three_le (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : 3 ≤ χ.order := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card B)
  obtain ⟨q⟩ := hM.2.preconnected i j
  cases q with
  | nil => exact absurd rfl hij
  | cons hadj _ => exact F59.OppAux.three_le_order χ hadj

theorem pv_ex (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) : ∃ ρ, IsPv χ ρ := by
  obtain ⟨z, hz, he, -⟩ := F9.lemmaAW_perron cs hM (F16.Glue.toF9 χ)
  have ho : (F16.Glue.toF9 χ).order = χ.order := rfl
  rw [ho] at he
  set μ := Real.cos (Real.pi / (χ.order : ℝ)) with hμ
  have h3 := three_le cs χ hM h2
  have hμ0 : 0 < μ := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 < Real.pi / (χ.order : ℝ) := by positivity
      linarith [Real.pi_pos]
    · have h4 : (3 : ℝ) ≤ χ.order := by exact_mod_cast h3
      rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
  have e1 : ∀ j, ∑ i, (if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * z i = μ * z j := fun j => by
    have := congrFun he j
    rw [F9.Plane.mulVec_apply', Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [F9.Plane.cosMatrix_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  let S : Bool → ℝ := fun c => ∑ j, if χ.colour j = c then z j ^ 2 else 0
  let T : Bool → ℝ := fun c => ∑ j, ∑ i, if χ.colour j = c then z j * ((if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * z i) else 0
  have e2 : ∀ c, μ * S c = T c := fun c => by
    show μ * ∑ j, _ = ∑ j, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : χ.colour j = c
    · simp only [h, ite_true]; rw [← Finset.mul_sum, e1]; ring
    · simp only [h, ite_false]; simp
  have e3 : T true = T false := by
    show ∑ j, ∑ i, _ = ∑ j, ∑ i, _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hc : χ.colour i = χ.colour j → Real.cos (Real.pi / (M j i : ℝ)) = 0 := fun h => by
        rw [F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ (Ne.symm hij) h.symm]; exact_mod_cast Real.cos_pi_div_two
      have hs : M j i = M i j := M.symmetric j i
      rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), hs]
      rw [hs] at hc
      cases h1 : χ.colour i <;> cases h2 : χ.colour j <;> simp only [h1, h2, forall_const, reduceCtorEq, ite_true, ite_false] at hc ⊢
      · rw [hc]; ring
      · ring
      · rw [hc]; ring
  have e4 : S true = S false := mul_left_cancel₀ hμ0.ne' (by rw [e2, e2, e3])
  have e5 : ∀ c, S c = S true := fun c => by cases c; exacts [e4.symm, rfl]
  have hpos : 0 < S true := by
    have hne : Nonempty B := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := hne
    rw [← e5 (χ.colour j)]
    exact Finset.sum_pos' (fun i _ => by split_ifs <;> positivity) ⟨j, Finset.mem_univ j, by rw [ite_eq_left rfl]; exact pow_pos (hz j) 2⟩
  set t := (Real.sqrt (S true))⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hpos)
  have ht2 : t ^ 2 * S true = 1 := by rw [ht, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨fun j => t * z j, fun j => mul_pos ht0 (hz j), fun j => ?_, fun c => ?_⟩
  · have := e1 j
    calc _ = t * ∑ i, (if i = j then 0 else Real.cos (Real.pi / (M j i : ℝ))) * z i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [this]; ring
  · rw [← ht2, ← e5 c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

end Perron

section Dihedral

/-- the Coxeter matrix of `I_2(h)` on the two nodes `false`, `true` -/
def i2 (h : ℕ) (h1 : h ≠ 1) : CoxeterMatrix Bool where
  M := Matrix.of fun i j => if i = j then 1 else h
  isSymm := by ext i j; simp [Matrix.transpose_apply, eq_comm]
  diagonal i := by simp
  off_diagonal i j hij := by simpa [hij] using h1

theorem i2_wb (h : ℕ) (h1 : h ≠ 1) : i2 h h1 false true = h := by
  show (if (false : Bool) = true then 1 else h) = h
  simp

/-- the group of `I_2(h)` is finite: each element is `(ab)^i` or `(ab)^i a` -/
theorem i2_fin (h : ℕ) (h1 : h ≠ 1) (h0 : h ≠ 0) : Finite (i2 h h1).Group := by
  let cs := (i2 h h1).toCoxeterSystem
  set a := cs.simple true with ha
  set c := cs.simple false with hc
  have ha2 : a * a = 1 := cs.simple_mul_simple_self true
  have hc2 : c * c = 1 := cs.simple_mul_simple_self false
  have hr : (a * c) ^ h = 1 := by
    have := cs.simple_mul_simple_pow true false
    have h2 : i2 h h1 true false = h := by rw [(i2 h h1).symmetric, i2_wb]
    rwa [h2] at this
  have hrf : Finite (Subgroup.zpowers (a * c)) := finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨h, Nat.pos_of_ne_zero h0, hr⟩)
  let f : Subgroup.zpowers (a * c) × Bool → (i2 h h1).Group := fun q => q.1.1 * if q.2 = true then a else 1
  refine Finite.of_surjective f fun x => ?_
  have inv : ∀ y ∈ Subgroup.zpowers (a * c), a * y * a ∈ Subgroup.zpowers (a * c) := fun y hy => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
    have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc2
    have e : a * (a * c) ^ k * a = (a * c) ^ (-k) := by
      have h3 := conj_zpow (i := k) (a := a) (b := a * c)
      rw [hai] at h3
      rw [← h3, ← mul_assoc, ha2, one_mul, zpow_neg, ← inv_zpow, mul_inv_rev, hai, hci]
    rw [e]; exact Subgroup.zpow_mem_zpowers _ _
  have la : ∀ y, y ∈ Set.range f → a * y ∈ Set.range f := by
    rintro _ ⟨⟨⟨y, hy⟩, e⟩, rfl⟩
    cases e
    · refine ⟨⟨⟨a * y * a, inv y hy⟩, true⟩, ?_⟩
      show a * y * a * a = a * (y * 1)
      rw [mul_assoc, ha2, mul_one, mul_one]
    · refine ⟨⟨⟨a * y * a, inv y hy⟩, false⟩, ?_⟩
      show a * y * a * 1 = a * (y * a)
      rw [mul_one, mul_assoc]
  have lr : ∀ y, y ∈ Set.range f → (a * c) * y ∈ Set.range f := by
    rintro _ ⟨⟨⟨y, hy⟩, e⟩, rfl⟩
    refine ⟨⟨⟨(a * c) * y, Subgroup.mul_mem _ (Subgroup.mem_zpowers _) hy⟩, e⟩, ?_⟩
    exact mul_assoc _ _ _
  have lc : ∀ y, y ∈ Set.range f → c * y ∈ Set.range f := fun y hy => by
    have h3 := la _ (lr y hy)
    rwa [← mul_assoc, ← mul_assoc, ha2, one_mul] at h3
  have key : ∀ x, x ∈ Set.range f := fun x => by
    induction x using cs.simple_induction_left with
    | one => exact ⟨⟨1, false⟩, by show (1 : (i2 h h1).Group) * 1 = 1; rw [mul_one]⟩
    | mul_simple_left x i ih => cases i; exacts [lc x ih, la x ih]
  exact key x

/-- the colouring of `I_2(h)`: `false` is white, `true` is black -/
def i2c (h : ℕ) (h1 : h ≠ 1) : Bicolouring (i2 h h1).toCoxeterSystem := ⟨id, fun i j e => by obtain rfl : i = j := e; exact Commute.refl _⟩

theorem i2_R2 (h : ℕ) (h3 : 3 ≤ h) : R2 (i2c h (by omega)) false true where
  irr := CLRK2HOL.irr_two (a := false) (b := true) Bool.false_ne_true (fun i => by cases i <;> simp) (by rw [i2_wb]; exact h3)
  hw := rfl
  hb := rfl
  all i := by cases i <;> simp

end Dihedral

end CLSLICE

end

section

open Topology Filter

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 OBEDGE CLORTH CLRK2HOL

open CLBOUND (BV good_tube closure_tube)

open CLMAXI (IsFrame)

open CLHREAL (cv_add cv_smul)

local notation "gf" => F16.CoxeterMatrix.geometricForm

section Two

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs}

variable {B' W' : Type} [Fintype B'] [DecidableEq B'] {M' : CoxeterMatrix B'} [Group W'] [Finite W'] {cs' : CoxeterSystem M' W'} {χ' : Bicolouring cs'} {w b : B'}

variable (r : R2 χ' w b) (hh : M' w b = χ.order) {ρ : B → ℝ} (P : IsPv χ ρ)

include r hh P

variable (hM : IsIrreducible M)

variable {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) {p : B → (B → ℂ) → ℂ} (hp : IsEdgeBasis cs χ ω p)

variable {ω' : B' → B' →₀ ℝ} (hω' : F8.IsFundamentalWeights M' ω') {p' : B' → (B' → ℂ) → ℂ} (hp' : IsEdgeBasis cs' χ' ω' p')

include hM hω hp hω' hp'

/-- **the lift of the base path**: for the positive vector `v` of the plane, `λ ↦ Q(v, λ)` has a flat lift over the whole slit plane, and at `λ = σ i`, `σ > 0`, it is the chamber point with `p_j = v_j` (black) and `p_j = σ v_j` (white), with the frame `dQ` -/
theorem path_ex : ∃ (v : B → ℝ) (x : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLift cs χ (fun l => Qb χ (v, l)) Complex.slitPlane x N ∧
    ∀ σ : ℝ, 0 < σ → AtCh cs χ p v σ (x ((σ : ℂ) * Complex.I)) ∧ N ((σ : ℂ) * Complex.I) = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (x ((σ : ℂ) * Complex.I)).1) := by
  have ho : χ'.order = χ.order := by rw [order_eq r]; exact hh
  obtain ⟨v, hv, hb⟩ := base_L r hh P hM ho hω hp hω' hp'
  obtain ⟨n, xi, A, N, hreal⟩ := nmap_real r hω' hp'
  obtain ⟨La, L⟩ := logn_ex r hω' hp' N
  have hk := kap_ne (χ := χ)
  have ht : ∀ l ∈ Complex.slitPlane, Lc χ ρ w b (n l) ∈ tube M := fun l hl => tube_L r hh P (N.tube l hl)
  have hq : ∀ l ∈ Complex.slitPlane, QQ χ (fun _ => 1) p (Lc χ ρ w b (n l)) = Complex.exp (La l) • Qb χ (v, l) := fun l hl => by
    funext j
    have h1 := hb (n l) (subset_closure (N.tube l hl)) j
    have h2 := (N.ratio l hl).2
    rw [L.exp l hl]
    show kc χ j * (((1 : ℝ) : ℂ) * p j (Lc χ ρ w b (n l))) = p' b (n l) * Qb χ (v, l) j
    rw [h1]
    unfold kc Qb
    cases hc : χ.colour j
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, nd_f]
      push_cast
      linear_combination (v j : ℂ) * h2
    · rw [ite_eq_left rfl, ite_eq_left rfl, nd_t]; push_cast; ring
  have h1s : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  let e₀ : Reg cs := ⟨(vcH cs).symm (Lc χ ρ w b (n 1)), (LINEZ.regC_iff cs _).1 (by
    have h2 : vc cs ((vcH cs).symm (Lc χ ρ w b (n 1))) = Lc χ ρ w b (n 1) := (vcH cs).apply_symm_apply _
    rw [h2]; exact tube_reg cs hM χ (ht 1 h1s))⟩
  refine ⟨v, _, _, hv, lift_of hp hM hω e₀ Complex.isOpen_slitPlane (m := fun l => Lc χ ρ w b (n l)) (a := La) ((Lc χ ρ w b).continuous.comp_continuousOn N.cont) L.cont ht hq, fun σ hσ => ?_⟩
  have hs : ∀ y : ℝ, 0 < y → Complex.I * (y : ℂ) ∈ Complex.slitPlane := fun y hy => Or.inr (by simpa using hy.ne')
  have hLr : ∀ y : ℝ, 0 < y → (La (Complex.I * y)).im = 0 := by
    have c1 : ContinuousOn (fun y : ℝ => La (Complex.I * y)) (Set.Ioi 0) := L.cont.comp (by fun_prop) fun y hy => hs y hy
    have h2 : Set.EqOn (fun y : ℝ => La (Complex.I * y)) (fun y : ℝ => (((La (Complex.I * y)).re : ℝ) : ℂ)) (Set.Ioi 0) :=
      log_uniq (convex_Ioi (0 : ℝ)).isPreconnected c1 (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn c1)) (fun y hy => by
        obtain ⟨U, hU, hU'⟩ := N.real y hy
        have h3 := L.exp _ (hs y hy)
        rw [hU'] at h3
        have h4 : ‖Complex.exp (La (Complex.I * y))‖ = U := by rw [h3, Complex.norm_real, Real.norm_of_nonneg hU.le]
        rw [Complex.norm_exp] at h4
        show Complex.exp (La (Complex.I * y)) = Complex.exp (((La (Complex.I * y)).re : ℝ) : ℂ)
        rw [h3, ← Complex.ofReal_exp, h4]) (a := 1) (Set.mem_Ioi.2 one_pos) (by
          show La (Complex.I * ((1 : ℝ) : ℂ)) = _
          have h3 : Complex.I * ((1 : ℝ) : ℂ) = Complex.I := by simp
          simp only [h3]
          exact Complex.ext rfl (by rw [L.real, Complex.ofReal_im]))
    intro y hy
    have h3 := congrArg Complex.im (h2 (Set.mem_Ioi.2 hy))
    exact h3.trans (Complex.ofReal_im _)
  have hcm : (σ : ℂ) * Complex.I = Complex.I * σ := mul_comm _ _
  have hl := hs σ hσ
  rw [hcm]
  obtain ⟨k1, k2⟩ := gs_real hp hM hω (hLr σ hσ) (ht _ hl)
  set l := Complex.I * (σ : ℂ) with hld
  show AtCh cs χ p v σ (lif cs e₀ (Complex.exp (-(La l / kap χ)) • Lc χ ρ w b (n l))) ∧ fderiv ℂ (gs χ p (La l)) (Complex.exp (-(La l / kap χ)) • Lc χ ρ w b (n l)) = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (lif cs e₀ (Complex.exp (-(La l / kap χ)) • Lc χ ρ w b (n l))).1)
  rw [lif_vc cs e₀ (tube_reg cs hM χ k1)]
  refine ⟨?_, k2⟩
  unfold AtCh
  rw [lif_vc cs e₀ (tube_reg cs hM χ k1)]
  obtain ⟨x', -, hx'⟩ := hreal σ hσ
  have hka : kap χ = ((((χ.order : ℝ) + 2) / 2 : ℝ) : ℂ) := by unfold kap; push_cast; rfl
  have hLre : La l = (((La l).re : ℝ) : ℂ) := Complex.ext rfl (by rw [hLr σ hσ, Complex.ofReal_im])
  obtain ⟨t, ht'⟩ : ∃ t : ℝ, -(La l / kap χ) = (t : ℂ) := ⟨-((La l).re / (((χ.order : ℝ) + 2) / 2)), by rw [hka, hLre]; push_cast; simp⟩
  have hy : Complex.exp (-(La l / kap χ)) • Lc χ ρ w b (n l) = re2c fun j => Real.exp t * (ρ j * x' (nd w b (χ.colour j))) := by
    rw [ht', hld, hx']
    funext j
    show Complex.exp (t : ℂ) * ((ρ j : ℂ) * (x' (nd w b (χ.colour j)) : ℂ)) = ((Real.exp t * (ρ j * x' (nd w b (χ.colour j))) : ℝ) : ℂ)
    push_cast; ring
  refine ⟨_, re2c_tube.1 (hy ▸ k1), hy, fun j => ?_⟩
  have h5 : QQ χ (fun _ => 1) p (Complex.exp (-(La l / kap χ)) • Lc χ ρ w b (n l)) = Qb χ (v, l) := by
    rw [QQ_hom hp (ht _ hl) k1 (by rw [ht', Complex.ofReal_im, abs_zero]; exact Real.pi_pos), hq l hl, smul_smul, ← Complex.exp_add]
    rw [show kap χ * -(La l / kap χ) + La l = 0 by rw [mul_neg, mul_div_cancel₀ _ hk, neg_add_cancel], Complex.exp_zero, one_smul]
  have h6 := congrFun h5 j
  rw [hy] at h6
  unfold CLORTH.PP
  unfold QQ kc Qb at h6
  cases hc : χ.colour j
  · rw [hc, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true] at h6
    rw [ite_eq_right Bool.false_ne_true]
    have h7 : p j (re2c fun j => Real.exp t * (ρ j * x' (nd w b (χ.colour j)))) = ((σ * v j : ℝ) : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hld] at h6
      push_cast at h6 ⊢
      linear_combination h6
    rw [h7, Complex.ofReal_re]
  · rw [hc, ite_eq_left rfl, ite_eq_left rfl] at h6
    rw [ite_eq_left rfl]
    have h7 : p j (re2c fun j => Real.exp t * (ρ j * x' (nd w b (χ.colour j)))) = ((v j : ℝ) : ℂ) := by
      push_cast at h6 ⊢
      linear_combination h6
    rw [h7, Complex.ofReal_re]

end Two

/-- **SLICE(W)**, for each edge basis `p`: the form that the base assembly takes -/
theorem slice_of {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {p : B → (B → ℂ) → ℂ}
    (h : ∃ (v : B → ℝ) (x : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLift cs χ (fun l => Qb χ (v, l)) Complex.slitPlane x N ∧
      ∀ σ : ℝ, 0 < σ → AtCh cs χ p v σ (x ((σ : ℂ) * Complex.I)) ∧ N ((σ : ℂ) * Complex.I) = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (x ((σ : ℂ) * Complex.I)).1)) : Slice cs χ p := by
  obtain ⟨v, x, N, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := h3 1 one_pos
  rw [Complex.ofReal_one, one_mul] at h4 h5
  exact ⟨v, x, N, h1, h2.mono TQ_slit, h4, h5⟩

end CLSLICE

end

section

namespace CLSLICE

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP CLRANK2 OBEDGE CLORTH

/-- clause (3), without the vector `ρ` and the system `I_2(h)` in the statement -/
theorem path_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) :
    ∃ (v : B → ℝ) (x : ℂ → Reg cs) (N : ℂ → (B → ℂ) →L[ℂ] (B → ℂ)), (∀ j, 0 < v j) ∧ IsRLift cs χ (fun l => Qb χ (v, l)) Complex.slitPlane x N ∧
      ∀ σ : ℝ, 0 < σ → AtCh cs χ p v σ (x ((σ : ℂ) * Complex.I)) ∧ N ((σ : ℂ) * Complex.I) = fderiv ℂ (QQ χ (fun _ => 1) p) (vc cs (x ((σ : ℂ) * Complex.I)).1) := by
  have h3 := three_le cs χ hM h2
  have h1 : χ.order ≠ 1 := by omega
  obtain ⟨ρ, P⟩ := pv_ex cs χ hM h2
  have hf := i2_fin χ.order h1 (by omega)
  obtain ⟨ω', hω'⟩ := F8.exists_isFundamentalWeights (i2 χ.order h1).toCoxeterSystem
  have r : R2 (i2c χ.order h1) false true := i2_R2 χ.order h3
  obtain ⟨-, -, -, -, -, hB⟩ := CLBOUND.unitProof_CLBOUND Bool _ (i2 χ.order h1) (i2 χ.order h1).toCoxeterSystem r.irr (i2c χ.order h1)
  obtain ⟨p', hp', hd', -⟩ := hB ω' hω'
  exact path_ex r (i2_wb _ _) P hM hω hp hω' ⟨hp', hd'⟩

/-- **SLICE(W)** for each finite irreducible `W` with at least two simple reflections, each two-colouring and each edge basis -/
theorem slice_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} (hω : F8.IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) : Slice cs χ p :=
  slice_of (path_all hM h2 χ hω hp)

end CLSLICE

end
