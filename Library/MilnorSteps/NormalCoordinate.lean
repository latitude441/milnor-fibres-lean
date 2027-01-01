/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.SimpleRR
public import Library.MilnorTools.RootDescend

@[expose] public section

/-!
# Lemma A.1: the normal form of the system near a flat

PRINTED TEXT. The situation: `Y ≠ V` is a flat, `z ∈ Y_ℂ` a point on no mirror that does not contain `Y`, `W' = W_Y`, `V' = Y^⊥ = ⊕ V_c`. An admissible coordinate at `z` is a `W'`-equivariant holomorphic map `P : B → V'_ℂ` on a neighbourhood `B` of `z` with `P = 0` on `Y_ℂ` and
`b(P(x)) = b(x) u_b(x)` for the roots `b` that vanish on `Y`, where `u_b` has no zeros. The lemma: "In the situation above there is an admissible coordinate `P = (P_c)` at `z` whose differential at `z` is `pr_(V')` and such that `f' ↦ f' ∘ P` is an isomorphism from the local
system of the flat functions of `W'` onto the flat functions of `W` near `z` that vanish on `Y_ℂ`. The isomorphism commutes with `Br(W')`."

HAND PROOF.
(1) THE MAP. The local form of the system (`CXV.form_ex` in the library) gives for each component `c` a holomorphic `p c` with `p c (z) = 0`, differential the projection, `b(p c (x)) = 0` exactly if `b(x) = 0` for the roots `b` of `W_c`, equivariant, and such that `f ∘ p c` is a flat
function of `W` for each flat function `f` of `W_c`.
(2) THE FACTORS (`div_lin`, `fac_ex`). A holomorphic `g` that vanishes on the hyperplane `l = 0` is `l u`: with `l(v) = 1` and `q_r(x) = x - (1 - r) l(x) v` take `u(x) = ∫_0^1 dg(q_r(x))(v) dr`. This is holomorphic in `x`, and `g(x) = g(q_1(x)) - g(q_0(x)) = l(x) u(x)`. For
`g = b ∘ p c`, `v = b` we get `u_b(z) = dg(z)(b) = b(pr b) = 1`.
(3) `P = 0` ON `Y_ℂ`. All roots of `W_c` vanish at `p c (y)`, and they span.
(4) SUMS. At a regular `x` near `z` the germs `∑_c f'_c ∘ p c` are flat functions of `W`. `dP` is onto near `z`, because `dP(z)` is onto. So the gradient of the sum determines each `df'_c`, and a flat function is determined by its gradient at a point: the map is injective (`cp_inj`).
(5) THE SUMS VANISH ON `Y_ℂ` (`cp_van`). Let `F` be flat on the sector `S` and a sum near one point `x`. The property "sum near the point" moves along the connected set `S ∩ ball`. Let `y ∈ Y_ℂ` near `z` and `x_s = y + s (x - y)`. Then `s⁻¹ p c (x_s)` has the limit
`v_c = dp_c(y)(x - y)`, and `b(v_c) = b(x) u_b(y) ≠ 0`, so `v_c` is regular. So for small `s` the points `p c (x_s)` are in one convex cone of regular points round `v_c`, and there `f'_c(s w) = s^(κ_c) f'_c(w)`. So `F(x_s) → 0`. `F` has a limit at `y` along `S` by the lemma on sectors, so
this limit is `0`.
(6) ONTO (`cp_surj`). `dim Y + ∑_c |P c| = n`. By (4) and (5) the gradients at `x` of the sums are a space of dimension `∑_c |P c|` in the space of the gradients of the flat functions that vanish on `Y_ℂ` near `z`. This space has the dimension `codim Y` by the lemma on sectors. So the
two are equal.
(7) CONTINUATION. If `G'_c(t)` are the germs of a continuation along `t ↦ p c (γ(t))`, then `∑_c G'_c(t) ∘ p c` is a continuation along `γ`.
(8) EACH POINT (`conj_std`). The points `Re z + t Im z` are for all but finitely many real `t` on the same mirrors as `z`. Take such a `t` and `g ∈ W` that carries the point to the closed chamber. The roots that vanish there are those with support in the set of the `i` with `α_i = 0`
there. So the mirrors of `g z` are those of a standard parabolic subgroup, and (1) to (7) give the lemma at `g z` (`normal`).
(9) BACK TO `z` (`normal_back`). `g` is an automorphism of `V_ℂ`, of the arrangement and of the system: `f ∘ g` is flat if `f` is flat. A sector at `z` through `x` goes near `z` to the sector at `g z` with the same `e` through `g x` (`sect_act`): both are given by the signs of
`Re(e b)` for the roots that vanish at the point, and `(g b)(g x) = b(x)`. So the limits at the points of the flat correspond (`Zr_back`, `Zr_forth`). A flat function near `x` continues to the whole sector in one way. So all clauses at `g z` for `P` are clauses at `z` for `P ∘ g`.
The steps (1), (5) and (6) are not those of the paper: the paper constructs `P_c` with evaluation maps and the theorem of Hartogs.

FIDELITY.
- `W` is a finite irreducible Coxeter group of any rank, `m ≥ 1` (the paper: `m ≥ 2`), with any two-colouring; the two-colouring is a part of the definition of a flat function in the library and does not matter. No cited theorem.
- `z` is any point of `V_ℂ`; `Y` is the smallest flat with `z ∈ Y_ℂ`, and `YC z` is `Y_ℂ`. "On no mirror that does not contain `Y`" says the same. The paper excludes `Y = V`; here it is allowed and trivial.
- `normal_pt` is the lemma at `z`. `g` and `P` name the group: `W_Y = g⁻¹ (∏_c W_(P c)) g`, where the `P c` are the irreducible components of the diagram without `N`. `V_c` is written with the coordinates of the simple roots `g⁻¹ α_i`, `i ∈ P c`, of `W_c`, so a map to `V'_ℂ` is a family of
  maps to `ℂ^(P c)`. `x ↦ prL (P c) (g x)` is the orthogonal projection to `V_c` in these coordinates. `normal` is the same lemma at `g z`, where `W_Y` is standard.
- "Near `z`" is one ball of radius `R`, but the clauses on the equivariance and on `u_b` hold in some neighbourhood of `z`. The equivariance is for all `w` with `w z = z`, that is for `W_Y`; `u c` is the part of `g w g⁻¹` in `W_(P c)`.
- A flat function of the product group `W'` is a sum of flat functions `f'_c` of the components; the paper uses it in the same way.
- The isomorphism of the local systems is stated for the stalk at each point `x` of each sector `S` at `z`, near `z`: the image is in the flat functions, the unique flat function on `S` with this germ vanishes on `Y_ℂ` near `z` (`Zr`: its limits along `S` at the points of `Y_ℂ` near `z` are
  `0`), the map is injective, and it is onto. Each regular point near `z` is in a sector (`Z3Sec.sec_at` in the library).
- "Commutes with `Br(W')`": it commutes with the continuation along each path of regular points in the ball (last clause), and with the action of `W'` by the equivariance; a loop of `Br(W')` is such a path from `x` to `w x`.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

set_option autoImplicit false

set_option maxHeartbeats 1000000

namespace PLZ5

open Topology Filter Set

/-! ## The setting: `z` on the flat of the standard parabolic subgroup of `I - N` -/

section Nf

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSLINK (em pcs pchi Comps)

open SOLM (IsSolm)

open CLSOL (NoMirror RR mem_RR)

open CLHREAL (wC)

open Z3Flat

open Z3Sec (YC Zr Kz Nr)

open LINKM (Pts)

attribute [local instance] FUSSLINK.setFin

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)

variable {N : Finset B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M N P) {z : B → ℂ} (hz : ∀ b ∈ RR cs, pr M b z = 0 ↔ ∀ i ∈ N, b i = 0)

variable {p : ∀ c, (B → ℂ) → P c → ℂ}

/-- **each point of `V_ℂ` is in the orbit of a point of the kind of `normal_std`** -/
theorem conj_std (hM : IsIrreducible M) (χ : Bicolouring cs) (z : B → ℂ) : ∃ (g : W) (N : Finset B), ∀ b ∈ RR cs, pr M b (wC cs g z) = 0 ↔ ∀ i ∈ N, b i = 0 := by
  classical
  let x : B → ℂ := fun i => ((z i).re : ℂ)
  let y : B → ℂ := fun i => ((z i).im : ℂ)
  let l : ℂ → B → ℂ := fun ζ => x + ζ • y
  have hrx : ∀ b, pr M b x = ((pr M b z).re : ℂ) := fun b => by
    rw [pr_apply, pr_apply, Complex.re_sum, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_ofReal_mul]; push_cast; rfl
  have hry : ∀ b, pr M b y = ((pr M b z).im : ℂ) := fun b => by
    rw [pr_apply, pr_apply, Complex.im_sum, Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Complex.im_ofReal_mul]; push_cast; rfl
  have hlb : ∀ b ζ, pr M b (l ζ) = (pr M b z).re + ζ * (pr M b z).im := fun b ζ => by
    show pr M b (x + ζ • y) = _
    rw [map_add, map_smul, hrx, hry, smul_eq_mul]
  let T : Set ℂ := {ζ | ∃ b ∈ roots cs, pr M b z ≠ 0 ∧ pr M b (l ζ) = 0}
  have hT : T.Finite := by
    have : T = ⋃ b ∈ roots cs, {ζ | pr M b z ≠ 0 ∧ pr M b (l ζ) = 0} := by ext ζ; simp only [T, mem_setOf_eq, mem_iUnion, exists_prop]
    rw [this]
    refine (CLBOUND.roots_fin cs).biUnion fun b hb => Set.Subsingleton.finite ?_
    rintro ζ ⟨h0, h1⟩ ζ' ⟨-, h2⟩
    rw [hlb] at h1 h2
    by_contra hne
    have h3 : (ζ - ζ') * ((pr M b z).im : ℂ) = 0 := by linear_combination h1 - h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hne)
    rw [h4, mul_zero, add_zero] at h1
    exact h0 (Complex.ext (Complex.ofReal_eq_zero.1 h1) (Complex.ofReal_eq_zero.1 h4))
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : ℂ) ∈ Tᶜ := by
    have : ((fun t : ℝ => (t : ℂ)) ⁻¹' T).Finite := hT.preimage Complex.ofReal_injective.injOn
    exact this.infinite_compl.nonempty
  have hzl : ∀ b ∈ roots cs, pr M b z = 0 ↔ pr M b (l t) = 0 := fun b hb => ⟨fun h => by rw [hlb, h]; simp, fun h => by by_contra h'; exact ht ⟨b, hb, h', h⟩⟩
  obtain ⟨g, hg⟩ := CLHREAL.ex_g cs (l t)
  have h2 : wC cs g (l t) ∈ closure (OBEDGE.tube M) :=
    mem_closure_iff_frequently.2 (((wC cs g).continuous.tendsto (l t)).frequently hg)
  have h3 : ∀ j, (pr M (simpleRoot j) (wC cs g (l t))).im = 0 ∧ 0 ≤ (pr M (simpleRoot j) (wC cs g (l t))).re := fun j => by
    refine ⟨?_, by rw [CLBOUND.closure_tube cs χ hM] at h2; exact h2 j⟩
    rw [CLHREAL.pr_wC, hlb]; simp
  refine ⟨g, Finset.univ.filter fun i => pr M (simpleRoot i) (wC cs g (l t)) ≠ 0, fun b hb => ?_⟩
  have hb1 := (mem_RR cs).1 hb
  have k1 : pr M b (wC cs g z) = 0 ↔ pr M b (wC cs g (l t)) = 0 := by
    rw [CLHREAL.pr_wC, CLHREAL.pr_wC]
    refine hzl _ ?_
    obtain ⟨w, k, hk⟩ := hb1
    exact ⟨g⁻¹ * w, k, by rw [F16.Glue.geometricRepresentation_mul_apply, hk]⟩
  rw [k1, Z3Sec.root_sum hb1 h3]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

/-! ## From the point `g z` to the point `z` -/

/-- **the statement of Lemma A.1 at the point `z`** itself. `g` is an element of `W` such that the group of `g z` is the standard parabolic subgroup with the components `P c`. So the group `W_Y` of `z` is `g⁻¹ (∏ W_(P c)) g`, its roots are the `g⁻¹ b` with
`b` a root of a component, and `x ↦ prL (P c) (g x)` is the orthogonal projection to the space `V_c = g⁻¹ ℂ^(P c)` of the component `c` of `W_Y`, in the coordinates of the simple roots `g⁻¹ α_i`, `i ∈ P c`. The clauses are those of `NormalAt`. -/
def NormalPt (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (g : W) (P : Fin r → Set B) (z : B → ℂ) : Prop :=
  ∃ (p : ∀ c, (B → ℂ) → P c → ℂ) (R : ℝ), 0 < R ∧
    -- `p` is holomorphic at `z`, `p(z) = 0`, its differential at `z` is the projection to `V'_ℂ`
    (∀ c, AnalyticAt ℂ (p c) z ∧ p c z = 0 ∧ HasFDerivAt (p c) ((CXV.prL cs (P c)).comp (wC cs g)) z) ∧
    -- it commutes with the group of `z`
    (∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), wC cs w z = z → Pts cs (g * w * g⁻¹) u → ∀ᶠ x in 𝓝 z, ∀ c, p c (wC cs w x) = wC (pcs cs (P c)) (u c) (p c x)) ∧
    -- `p = 0` on `Y_ℂ`; `b(p(x)) = b(x) u_b(x)` with `u_b(z) = 1`
    (∀ y ∈ Metric.ball z R, y ∈ YC cs z → ∀ c, p c y = 0) ∧
    (∀ c, ∀ b ∈ RR (pcs cs (P c)), ∃ u : (B → ℂ) → ℂ, AnalyticAt ℂ u z ∧ u z = 1 ∧ ∀ᶠ x in 𝓝 z, u x ≠ 0 ∧
      pr (F13.restrictMatrix M (P c)) b (p c x) = pr M (F16.CoxeterSystem.geometricRepresentation cs g⁻¹ (em (P c) b)) x * u x) ∧
    -- `f' ↦ f' ∘ p` is an isomorphism onto the flat functions that vanish on `Y_ℂ`: into, one to one, onto
    (∀ S, IsSector cs z S → ∀ x ∈ S, x ∈ Metric.ball z R →
      (∀ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) →
        ∃ F, (∀ x ∈ S, IsSolm cs χ m F x) ∧ (F =ᶠ[𝓝 x] fun y => ∑ c, f' c (p c y)) ∧ Zr cs z S F) ∧
      (∀ f' g' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) → (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (g' c) (p c x)) →
        ((fun y => ∑ c, f' c (p c y)) =ᶠ[𝓝 x] fun y => ∑ c, g' c (p c y)) → ∀ c, f' c =ᶠ[𝓝 (p c x)] g' c) ∧
      ∀ F, (∀ x ∈ S, IsSolm cs χ m F x) → Zr cs z S F → ∃ f' : ∀ c, (P c → ℂ) → ℂ, (∀ c, IsSolm (pcs cs (P c)) (pchi χ (P c)) m (f' c) (p c x)) ∧ F =ᶠ[𝓝 x] fun y => ∑ c, f' c (p c y)) ∧
    -- it commutes with the continuation along each path of regular points near `z`
    ∀ γ : ℝ → B → ℂ, ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball z R ∧ ∀ b ∈ roots cs, pr M b (γ t) ≠ 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ b ∈ roots (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (p c (γ t)) ≠ 0) ∧
      ∀ G' : ∀ c, ℝ → (P c → ℂ) → ℂ, (∀ c, IsCont (pcs cs (P c)) (pchi χ (P c)) m (fun t => p c (γ t)) (G' c)) → IsCont cs χ m γ fun t y => ∑ c, G' c t (p c y)

omit [Finite W] in
theorem root_act (g : W) {b : B →₀ ℝ} (hb : b ∈ roots cs) : F16.CoxeterSystem.geometricRepresentation cs g b ∈ roots cs := by
  obtain ⟨w, k, hk⟩ := hb
  exact ⟨g * w, k, by rw [F16.Glue.geometricRepresentation_mul_apply, hk]⟩

theorem pr_act (g : W) (b : B →₀ ℝ) (x : B → ℂ) : pr M (F16.CoxeterSystem.geometricRepresentation cs g b) (wC cs g x) = pr M b x := by
  rw [CLHREAL.pr_wC, F16.Glue.geometricRepresentation_inv_apply_apply]

theorem YC_act (g : W) {y z : B → ℂ} (h : y ∈ YC cs z) : wC cs g y ∈ YC cs (wC cs g z) := fun b hb h0 => by
  rw [CLHREAL.pr_wC] at h0 ⊢; exact h _ (root_act g⁻¹ hb) h0

/-- a sector at `z` goes near `z` to a sector at `g z` -/
theorem sect_act (g : W) {z x : B → ℂ} {S : Set (B → ℂ)} (hS : IsSector cs z S) (hx : x ∈ S) {r₀ : ℝ} (hr₀ : 0 < r₀) (hs₀ : ∀ y ∈ Metric.ball (wC cs g z) r₀, ∀ b ∈ roots cs, pr M b (wC cs g z) ≠ 0 → pr M b y ≠ 0)
    (hx₀ : wC cs g x ∈ Metric.ball (wC cs g z) r₀) : ∃ S', IsSector cs (wC cs g z) S' ∧ wC cs g x ∈ S' ∧ ∀ᶠ y in 𝓝 z, (y ∈ S ↔ wC cs g y ∈ S') := by
  obtain ⟨e, r, x₀, he, hr, hs, h0, rfl⟩ := hS
  have h1 : wC cs g x ∈ {y | y ∈ Metric.ball (wC cs g z) r₀ ∧ ∀ b ∈ roots cs, pr M b (wC cs g z) = 0 → (e * pr M b y).re ≠ 0} := ⟨hx₀, fun b hb hb0 => by
    rw [CLHREAL.pr_wC] at hb0 ⊢; exact (connectedComponentIn_subset _ _ hx).2 _ (root_act g⁻¹ hb) hb0⟩
  refine ⟨_, ⟨e, r₀, wC cs g x, he, hr₀, hs₀, h1, rfl⟩, mem_connectedComponentIn h1, ?_⟩
  rw [comp_eq cs h1]
  rw [comp_eq cs h0] at hx ⊢
  filter_upwards [Metric.ball_mem_nhds z hr, (wC cs g).continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr₀)] with y hy hy'
  have key : ∀ b ∈ roots cs, pr M b z = 0 → (0 < (e * pr M b x₀).re * (e * pr M b y).re ↔ 0 < (e * pr M b x).re * (e * pr M b y).re) := fun b hb hb0 => by
    have a1 := hx.2 b hb hb0
    have a2 : (e * pr M b x).re ≠ 0 := fun h => by rw [h, mul_zero] at a1; exact lt_irrefl _ a1
    have a3 : (e * pr M b x₀).re ≠ 0 := fun h => by rw [h, zero_mul] at a1; exact lt_irrefl _ a1
    constructor <;> intro h
    · refine (mul_pos_iff_of_pos_right (mul_self_pos.2 a3)).1 ?_
      have := mul_pos a1 h; linarith [this, show (e * pr M b x₀).re * (e * pr M b x).re * ((e * pr M b x₀).re * (e * pr M b y).re) = (e * pr M b x).re * (e * pr M b y).re * ((e * pr M b x₀).re * (e * pr M b x₀).re) by ring]
    · refine (mul_pos_iff_of_pos_right (mul_self_pos.2 a2)).1 ?_
      have := mul_pos a1 h; linarith [this, show (e * pr M b x₀).re * (e * pr M b x).re * ((e * pr M b x).re * (e * pr M b y).re) = (e * pr M b x₀).re * (e * pr M b y).re * ((e * pr M b x).re * (e * pr M b x).re) by ring]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hy', fun b hb hb0 => ?_⟩
    rw [CLHREAL.pr_wC] at hb0
    rw [CLHREAL.pr_wC, CLHREAL.pr_wC]
    exact (key _ (root_act g⁻¹ hb) hb0).1 (h _ (root_act g⁻¹ hb) hb0)
  · rintro ⟨-, h⟩
    refine ⟨hy, fun b hb hb0 => (key b hb hb0).2 ?_⟩
    have := h _ (root_act g hb) (by rw [pr_act]; exact hb0)
    rwa [pr_act, pr_act] at this

theorem wC_tend_inv (g : W) (z : B → ℂ) : Tendsto (wC cs g⁻¹) (𝓝 (wC cs g z)) (𝓝 z) := by
  have := (wC cs g⁻¹).continuous.tendsto (wC cs g z); rwa [CLHREAL.wC_inv] at this

/-- the limits at the flat, from `g z` to `z` -/
theorem Zr_back (g : W) {z : B → ℂ} {S S' : Set (B → ℂ)} {F F' : (B → ℂ) → ℂ} (hc : ∀ᶠ y in 𝓝 z, (y ∈ S ↔ wC cs g y ∈ S')) (hE : ∀ y ∈ S, wC cs g y ∈ S' → F y = F' (wC cs g y)) (h : Zr cs (wC cs g z) S' F') : Zr cs z S F := by
  filter_upwards [hc.eventually_nhds, (wC cs g).continuous.continuousAt.eventually h] with y h1 h2 hy
  have h3 : Tendsto (wC cs g) (𝓝[S] y) (𝓝[S'] (wC cs g y)) := tendsto_nhdsWithin_iff.2 ⟨((wC cs g).continuous.tendsto y).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w a1 a2 using a2.1 a1⟩
  refine ((h2 (YC_act g hy)).comp h3).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with w a1 a2 using (hE w a1 (a2.1 a1)).symm

/-- the limits at the flat, from `z` to `g z` -/
theorem Zr_forth (g : W) {z : B → ℂ} {S S' : Set (B → ℂ)} {F F' : (B → ℂ) → ℂ} (hc : ∀ᶠ y in 𝓝 z, (y ∈ S ↔ wC cs g y ∈ S')) (hE : ∀ y ∈ S, wC cs g y ∈ S' → F y = F' (wC cs g y)) (h : Zr cs z S F) : Zr cs (wC cs g z) S' F' := by
  have h' : Zr cs (wC cs g⁻¹ (wC cs g z)) S F := by rwa [CLHREAL.wC_inv]
  refine Zr_back g⁻¹ (S := S') (S' := S) ?_ (fun y hy hy' => ?_) h'
  · filter_upwards [(wC_tend_inv g z).eventually hc] with y hy
    rw [hy, CLHREAL.wC_inv']
  · have := hE _ hy' (by rwa [CLHREAL.wC_inv'])
    rw [this, CLHREAL.wC_inv']

include hM in
/-- the lemma at `g z` gives the lemma at `z` -/
theorem normal_back (g : W) (h : NormalAt cs χ m P (wC cs g z)) : NormalPt cs χ m g P z := by
  obtain ⟨p, R, hR, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨r₁, hr₁, hs₁⟩ := small_ex cs (wC cs g z)
  have hr₀ : 0 < min R r₁ := lt_min hR hr₁
  obtain ⟨R', hR', hb⟩ := Metric.mem_nhds_iff.1 ((wC cs g).continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (wC cs g z) hr₀))
  have hbR : ∀ x ∈ Metric.ball z R', wC cs g x ∈ Metric.ball (wC cs g z) R := fun x hx => Metric.ball_subset_ball (min_le_left _ _) (hb hx)
  have hLt : ∀ x, Tendsto (wC cs g) (𝓝 x) (𝓝 (wC cs g x)) := fun x => (wC cs g).continuous.tendsto x
  refine ⟨fun c x => p c (wC cs g x), R', hR', fun c => ⟨(h1 c).1.comp ((wC cs g).analyticAt z), (h1 c).2.1, (h1 c).2.2.comp z (wC cs g).hasFDerivAt⟩, fun w u hw hu => ?_, fun y hy hy0 => h3 _ (hbR y hy) (YC_act g hy0), fun c b hb' => ?_, fun S hS x hx hxR => ?_, fun γ hγ hγR => ?_⟩
  · have k1 : wC cs (g * w * g⁻¹) (wC cs g z) = wC cs g z := by rw [CLHREAL.wC_mul, CLHREAL.wC_inv, CLHREAL.wC_mul, hw]
    filter_upwards [(hLt z).eventually (h2 _ u k1 hu)] with x hx c
    have := hx c
    rwa [CLHREAL.wC_mul, CLHREAL.wC_inv, CLHREAL.wC_mul] at this
  · obtain ⟨u, u1, u2, u3⟩ := h4 c b hb'
    refine ⟨fun x => u (wC cs g x), u1.comp ((wC cs g).analyticAt z), u2, ?_⟩
    filter_upwards [(hLt z).eventually u3] with x hx
    exact ⟨hx.1, by rw [hx.2, CLHREAL.pr_wC]⟩
  · have hN := Nr.of_sector hS
    obtain ⟨S', hS', hx', hc⟩ := sect_act g hS hx hr₀ (fun y hy => hs₁ y (Metric.ball_subset_ball (min_le_right _ _) hy)) (hb hxR)
    have hN' := Nr.of_sector hS'
    obtain ⟨k1, k2, k3⟩ := h5 S' hS' _ hx' (hbR x hxR)
    -- two flat functions that correspond near `x` correspond on the whole
    have hE : ∀ {F F' : (B → ℂ) → ℂ}, (∀ y ∈ S, IsSolm cs χ m F y) → (∀ y ∈ S', IsSolm cs χ m F' y) → (F =ᶠ[𝓝 x] fun y => F' (wC cs g y)) → ∀ y ∈ S, wC cs g y ∈ S' → F y = F' (wC cs g y) := fun {F F'} a1 a2 a3 y hy hy' =>
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := S ∩ CLHREAL.pre cs g S') (fun y hy => (a1 y hy.1).1) (fun y hy => (HREALM.sol_act cs χ m g (a2 _ hy.2)).1) (hN.nice.2.1.inter (CLHREAL.convex_pre cs g hN'.nice.2.1)).isPreconnected ⟨hx, hx'⟩ a3 ⟨hy, hy'⟩
    refine ⟨fun f' hf => ?_, fun f' g' hf hg he => k2 f' g' hf hg ?_, fun F hF h0 => ?_⟩
    · obtain ⟨F', a1, a2, a3⟩ := k1 f' hf
      obtain ⟨F, a4, a5⟩ := (SOLM.germ_ex cs χ m hM hN.nice.1 hN.nice.2.1 hN.nice.2.2 hx (HREALM.sol_act cs χ m g (a1 _ hx'))).exists
      refine ⟨F, a4.1, a5.trans ((hLt x).eventually a2), Zr_back g hc (hE a4.1 a1 a5) a3⟩
    · have := (wC_tend_inv (cs := cs) g x).eventually he
      filter_upwards [this] with y hy
      simpa only [CLHREAL.wC_inv'] using hy
    · have b1 : IsSolm cs χ m (fun y => F (wC cs g⁻¹ y)) (wC cs g x) := HREALM.sol_act cs χ m g⁻¹ (by rw [CLHREAL.wC_inv]; exact hF x hx)
      obtain ⟨F', a4, a5⟩ := (SOLM.germ_ex cs χ m hM hN'.nice.1 hN'.nice.2.1 hN'.nice.2.2 hx' b1).exists
      have a6 : F =ᶠ[𝓝 x] fun y => F' (wC cs g y) := by
        filter_upwards [(hLt x).eventually a5] with y hy
        rw [hy, CLHREAL.wC_inv]
      obtain ⟨f', c1, c2⟩ := k3 F' a4.1 (Zr_forth g hc (hE hF a4.1 a6) h0)
      exact ⟨f', c1, a6.trans ((hLt x).eventually c2)⟩
  · obtain ⟨k1, k2⟩ := h6 (fun t => wC cs g (γ t)) ((wC cs g).continuous.comp_continuousOn hγ) fun t ht => ⟨hbR _ (hγR t ht).1, fun b hb' => by rw [CLHREAL.pr_wC]; exact (hγR t ht).2 _ (root_act g⁻¹ hb')⟩
    refine ⟨k1, fun G' hG' t ht => ?_⟩
    obtain ⟨a1, a2⟩ := k2 G' hG' t ht
    refine ⟨HREALM.sol_act cs χ m g a1, a2.mono fun t' h' => (hLt (γ t')).eventually h'⟩

/-- **Lemma A.1**, for the point `g z` of the orbit of `z` -/
theorem normal {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (z : B → ℂ) :
    ∃ (g : W) (N : Finset B) (r : ℕ) (P : Fin r → Set B), Comps M N P ∧ (∀ b ∈ RR cs, pr M b (wC cs g z) = 0 ↔ ∀ i ∈ N, b i = 0) ∧ NormalAt cs χ m P (wC cs g z) := by
  obtain ⟨g, N, h⟩ := conj_std hM χ z
  obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M N
  exact ⟨g, N, r, P, hP, h, normal_std hM χ hm hP h⟩

/-- **Lemma A.1**, at the point `z`. Hand proof and fidelity: head of the file. -/
theorem normal_pt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (z : B → ℂ) :
    ∃ (g : W) (N : Finset B) (r : ℕ) (P : Fin r → Set B), Comps M N P ∧ (∀ b ∈ RR cs, pr M b (wC cs g z) = 0 ↔ ∀ i ∈ N, b i = 0) ∧ NormalPt cs χ m g P z := by
  obtain ⟨g, N, r, P, hP, h, k⟩ := normal cs hM χ m hm z
  exact ⟨g, N, r, P, hP, h, normal_back hM χ g k⟩

end Nf

end PLZ5
