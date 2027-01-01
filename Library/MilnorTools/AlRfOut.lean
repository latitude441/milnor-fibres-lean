/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameIndep
public import Library.MilnorTools.OrthConvex
public import Library.MilnorTools.LiftEqOfPreconnected
public import Library.MilnorTools.TubeOfFlat

@[expose] public section

/-!
# The edge basis near an open face of the chamber, and the ends of a family of flat lifts

HAND PROOF. Let `p` be the edge basis of solutions, `c` a colour, `α_k` the simple roots of the
colour `c` (their mirrors commute), and `d_jk` the numbers of the half turns: the half turn of `p_k`
through the wall `j` is `p_k ± i d_jk p_j` (`HalfNum`). The theorem `unitProof_CLENDS` gives four
things: a normal form of `p` on the star `U_c` (`Star`), local coordinates `Φ` at each point of the
open face, a continuous lift with frames near the face (`Joint`), and the flat lifts of the family
`Qb` for small and for large `|λ|` (`End0`, `EndInf`).

(1) Extension. `extend`: let `Z` be closed and let each complex line in one direction `w` meet `Z`
in a finite set. A holomorphic function on `O \ Z` that is locally bounded in `O` extends to `O`.
The extension is the mean over a small circle in the direction `w`; it is holomorphic in the centre
(`mean_diff`), and it is the value of the function by the removable singularity theorem in one
variable (`remove`) and the Cauchy formula. The local extensions glue (`glue`). `divide` divides a
function that is 0 on a hyperplane by its linear form.

(2) Invariant extension (`inv_ext`). Let `f` be holomorphic in the tube, let the half turns of `f`
through each wall `k` of the colour `c` agree with the reflection `s_k`, and let `f` be locally
bounded at the points of the star. Put `F(z) = f(r z)`, where `r` is the product of the `s_k` with
`Re α_k(z) < 0`. Off the set where some `α_k` is 0 or two real parts are 0, `F` is locally the
restriction of one holomorphic function. That set is met by the lines in the direction `∑ (1 + n_k
i) α_k`, with different `n_k`, in finite sets. So `F` extends to the star by (1), and it is
invariant under the `s_k` by the identity theorem.

(3) Normal form (`nf_ex`). For `k` of the colour `c` the function `p_k` satisfies (2), and its
extension is 0 on the mirror of `α_k` (`ext_zero`). So it is `α_k v`. By the invariance `v` changes
its sign under `s_k`, so `v` is 0 on the mirror also, and `p_k = α_k² u_k` (`ext_u`). For the other
nodes `H_i = p_i - ∑_k (d_ki / π) p_k log α_k` satisfies (2), because the half turn adds `± iπ` to
the logarithm and this cancels the term `± i d_ki p_k` (`ext_h`). So `p_i = H_i + ∑_k (d_ki / π) p_k
log α_k`.

(4) Jacobian (`jac`). In the tube the Jacobian matrix of `p` is a triangular factor of determinant
`∏_k α_k` times a matrix `Lm` that is holomorphic on the star (`nf_mat`). The Jacobian of `p` is a
nonzero constant times the product of the positive roots. Hence `det Lm` is that constant times the
product of the positive roots that are not simple roots of the colour `c`, and it is not 0 on the
star.

(5) Coordinates (`coord`). `Φ_k = α_k u_k^(1/2)` for the colour `c`, and `Φ_i = H_i - ∑_k (d_ki /
2π) α_k² u_k log u_k` for the other nodes (`Ph`). At a point of the open face `u_k > 0` (`face_Gd`),
and the derivative of `Φ` is invertible by (4) (`ph_inv`). The reflection `s_k` changes the sign of
`Φ_k` only (`ph_sj`). The functions `Φ_k²` and `Φ_i + ∑_k (d_ki / 2π) Φ_k² log Φ_k²` are solutions
near each regular point: off the real walls they are combinations of the functions `p_j` moved by
`r`, with a locally constant branch of the logarithm (`fg_sol`), and the solutions are closed under
limits from a dense set (`sol_dense`). They are a frame (`fg_frame`).

(6) Lift near the face (`lift_ex`, `joint_nf`). For parameters `t` with `Re t_k` very small and `Im
t_k` bounded, let `ψ(t)` have the entries `e^(t_k/2)` and `t_i - ∑_k (d_ki / 2π) e^(t_k) t_k`. These
are near the values of `Φ` at the point of the face with the given values. So `Z(t) = Φ⁻¹(ψ(t))` is
defined and holomorphic, the frame of (5) has the values `e^(t_k)`, `t_i` at `Z(t)`, and `Z(t)` is
regular because `Φ_k ≠ 0`. For real `t` the point `Z(t)` is in the open chamber. A turn of `t_k` by
`2πi` changes the sign of `ψ_k` and moves `Z(t)` by `s_k`.

(7) The ends. For `λ → 0` take in (6) the white nodes with `t_k = log(λ/i) + log v_k` (`end0`). For
`λ → ∞` take the black nodes with `t_k = -log(λ/i) + log v_k` and multiply the point by a complex
scalar; the homogeneity of the solutions turns this into a factor `λ/i` on all values (`endInf`).
The numbers `d` exist by the theorem on half turns (`half_p`), and they are unique because the half
turn has one continuation and `p_j` is not 0 in the open chamber (`num_uniq`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLORTH (IsEdgeBasis PP)

open CLHREAL (IsTurn wa)

open CLMAXI (IsFrame)

open CLJOIN (Qb)

section Def

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

section Ends

variable (cs : CoxeterSystem M W) (χ : Bicolouring cs)

/-- The three quarter plane `-π/2 < arg λ < π`. -/
def TQ : Set ℂ := {l | 0 < l.re ∨ 0 < l.im}

/-- `x` is a flat lift of the family `Qb` on `S`: a continuous map to the regular points with, near each `q ∈ S`, a frame `g` of solutions such that `g(x(q')) = Qb(q')` for all `q'` near `q`. `Qb χ (v, λ)` has the entries `v_j` (black) and `λ v_j` (white). -/
def LiftOn (S : Set ((B → ℝ) × ℂ)) (x : (B → ℝ) × ℂ → Reg cs) : Prop :=
  ContinuousOn x S ∧ ∀ q ∈ S, ∃ g, IsFrame cs χ g (x q) ∧ ∀ᶠ q' in 𝓝 q, g (vc cs (x q').1) = Qb χ q'

/-- `e` is the point `y` of the open chamber with `p_j(y) = v_j` (black), `p_j(y) = σ v_j` (white). -/
def AtCh (p : B → (B → ℂ) → ℂ) (v : B → ℝ) (σ : ℝ) (e : Reg cs) : Prop :=
  ∃ y ∈ oCh M, vc cs e.1 = re2c y ∧ ∀ j, PP p y j = if χ.colour j = true then v j else σ * v j

/-- **ENDS, small `|λ|`**: near each `v₁ > 0` there is a flat lift of `Qb` over `V × {λ ∈ TQ, |λ| < a}` that is the chamber point at `λ = iσ`. -/
def End0 (p : B → (B → ℂ) → ℂ) : Prop :=
  ∀ v₁ : B → ℝ, (∀ j, 0 < v₁ j) → ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ ∃ a : ℝ, 0 < a ∧ ∃ x : (B → ℝ) × ℂ → Reg cs,
    LiftOn cs χ (V ×ˢ {l | l ∈ TQ ∧ ‖l‖ < a}) x ∧ ∀ v ∈ V, ∀ σ : ℝ, 0 < σ → σ < a → AtCh cs χ p v σ (x (v, (σ : ℂ) * Complex.I))

/-- **ENDS, large `|λ|`**: the same over `V × {λ ∈ TQ, |λ| > b}`. -/
def EndInf (p : B → (B → ℂ) → ℂ) : Prop :=
  ∀ v₁ : B → ℝ, (∀ j, 0 < v₁ j) → ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ ∃ b : ℝ, 0 < b ∧ ∃ x : (B → ℝ) × ℂ → Reg cs,
    LiftOn cs χ (V ×ˢ {l | l ∈ TQ ∧ b < ‖l‖}) x ∧ ∀ v ∈ V, ∀ σ : ℝ, b < σ → AtCh cs χ p v σ (x (v, (σ : ℂ) * Complex.I))

/-- `d` = the numbers of the half turns: the half turn of `p_k` through `D_j^±` is `p_k ± i d_jk p_j`. -/
def HalfNum (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop :=
  (∀ j, d j j = 0) ∧ ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ j k, CLHREAL.IsTurn cs χ s j (p k) (fun z => p k z + s * Complex.I * d j k * p j z)

/-- the values that belong to the parameter `t`: `e^(t_k)` at the nodes `k` of the colour `c`, `t_i` at the other nodes -/
noncomputable def Vt {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (t : B → ℂ) : B → ℂ := fun j => if χ.colour j = c then Complex.exp (t j) else t j

/-- the parameters near a face: `Re t_k < m` and `|Im t_k| < A` at the nodes of the colour `c`, `t_i` near the real number `v_i` at the other nodes -/
def JDom {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (v : B → ℝ) (m A δ : ℝ) : Set (B → ℂ) := {t | ∀ j, if χ.colour j = c then (t j).re < m ∧ |(t j).im| < A else ‖t j - v j‖ < δ}

/-- **JOINT** at the open face of the chamber where the mirrors of the nodes of the colour `c` meet. For all positive values `v_i` of the other nodes and each bound `A` of the arguments there is a continuous lift `X` on `JDom`, with a frame near each parameter, such that
(b) at a real parameter `t` the lift is a point `x` of the open chamber, and `p(X(t')) = V(t')` for all complex `t'` near `t`;
(d) if one `t_k`, `k` of the colour `c`, grows by `2πi` and at the same time each other `t_i` grows by `i d_ki e^(t_k)`, the point of `Orb` does not change. -/
def Joint (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop :=
  ∀ (c : Bool) (v : B → ℝ), (∀ j, 0 < v j) → ∀ A : ℝ, 0 < A → ∃ (m δ : ℝ) (X : (B → ℂ) → Reg cs), 0 < δ ∧ ContinuousOn X (JDom χ c v m A δ) ∧
    (∀ t ∈ JDom χ c v m A δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') ∧
    (∀ t ∈ JDom χ c v m A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) ∧
    ∀ t ∈ JDom χ c v m A δ, ∀ k, χ.colour k = c →
      (fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) ∈ JDom χ c v m A δ →
      oc cs (X fun j => if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)) = oc cs (X t)

end Ends

/-- The nodes of the colour `c`. Their mirrors commute. -/
def Kc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) : Finset B := Finset.univ.filter fun k => χ.colour k = c

/-- The open face of the chamber for the colour `c`: the real points `x` of the closed chamber with `(α_j, x) = 0` exactly for the nodes `j` of the colour `c`. -/
def Face {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) : Set (B → ℝ) := {x | x ∈ cCh M ∧ ∀ j, prR M (simpleRoot j) x = 0 ↔ χ.colour j = c}

/-- `U_c`: the points `z` of `V_ℂ` with `Re (b, z) > 0` for each positive root `b` that is not a simple root of the colour `c`. There is no condition on `(α_k, z)`, `k` of the colour `c`. The set is open and convex and contains the tube `C + iV` and the open face; of the mirrors only `H_k`, `k` of the colour `c`, meet it. -/
def Star (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) : Set (B → ℂ) := {z | ∀ u : Lbl cs, IsNonneg u.1 → (∀ k ∈ Kc χ c, u.1 ≠ simpleRoot k) → 0 < (pr M u.1 z).re}

/-- The frame in the coordinates `Φ`, with the logarithms `τ_k` of `Φ_k²` at a point: `g_k = Φ_k²` for the nodes `k` of the colour `c`, and `g_i = Φ_i + ∑_k (d_ki / 2π) Φ_k² log Φ_k²` for the other nodes, where `log Φ_k²` is the branch near the point with the value `τ_k` there. -/
noncomputable def Frm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (Φ : (B → ℂ) → B → ℂ) (τ : B → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if χ.colour j = c then Φ z j ^ 2 else Φ z j + ∑ k ∈ Kc χ c, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Φ z k ^ 2 * (τ k + Complex.log (Φ z k ^ 2 / Complex.exp (τ k))))

/-- **THE NORMAL FORM** on the convex set `U_c` (`Star`): `p_k = α_k² u_k` for the nodes `k` of the colour `c`, `p_i = H_i + ∑_k (d_ki / π) p_k log α_k` for the other nodes, with `u_k`, `H_i` holomorphic on `U_c` and invariant under the reflections `s_l`, `l` of the colour `c`. -/
def Normal (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) : Prop :=
  ∃ u H : B → (B → ℂ) → ℂ, (∀ k ∈ Kc χ c, AnalyticOnNhd ℂ (u k) (Star cs χ c) ∧ ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, u k (wa cs (cs.simple l) z) = u k z) ∧
    (∀ i, i ∉ Kc χ c → AnalyticOnNhd ℂ (H i) (Star cs χ c) ∧ ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, H i (wa cs (cs.simple l) z) = H i z) ∧
    (∀ k ∈ Kc χ c, ∀ z ∈ tube M, p k z = pr M (simpleRoot k) z ^ 2 * u k z) ∧
    ∀ i, i ∉ Kc χ c → ∀ z ∈ tube M, p i z = H i z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (pr M (simpleRoot k) z))

/-- **THE LOCAL COORDINATES** at the point `x₀` of the open face: a holomorphic map `Φ` with holomorphic inverse on a neighbourhood `N` of `x₀` in `V_ℂ` that contains the mirrors `H_k`, `k` of the colour `c`, near `x₀`. -/
def Coord (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) (x₀ : B → ℝ) : Prop :=
  ∃ (N : Set (B → ℂ)) (Φ : (B → ℂ) → B → ℂ), IsOpen N ∧ re2c x₀ ∈ N ∧ N ⊆ Star cs χ c ∧ (∀ k ∈ Kc χ c, ∀ z ∈ N, wa cs (cs.simple k) z ∈ N) ∧
    AnalyticOnNhd ℂ Φ N ∧ Set.InjOn Φ N ∧ (∀ z ∈ N, (fderiv ℂ Φ z).IsInvertible) ∧ (∀ j, Φ (re2c x₀) j = p j (re2c x₀)) ∧ (∀ x : B → ℝ, re2c x ∈ N → ∀ j, (Φ (re2c x) j).im = 0) ∧
    (∀ k ∈ Kc χ c, ∀ z ∈ N, Φ (wa cs (cs.simple k) z) = Function.update (Φ z) k (-Φ z k)) ∧ (∀ k ∈ Kc χ c, ∀ z ∈ N, Φ z k = 0 ↔ pr M (simpleRoot k) z = 0) ∧
    (∀ z ∈ N, z ∈ tube M → (∀ k ∈ Kc χ c, p k z = Φ z k ^ 2) ∧ ∀ i, i ∉ Kc χ c → p i z = Φ z i + ∑ k ∈ Kc χ c, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Φ z k ^ 2 * (2 * Complex.log (Φ z k)))) ∧
    (∀ e : Reg cs, vc cs e.1 ∈ N → ∀ τ : B → ℂ, (∀ k ∈ Kc χ c, Complex.exp (τ k) = Φ (vc cs e.1) k ^ 2) → IsFrame cs χ (Frm χ c d Φ τ) e) ∧
    ∀ z ∈ N, ∀ z' ∈ N, (∀ k ∈ Kc χ c, Φ z' k ^ 2 = Φ z k ^ 2) → (∀ i, i ∉ Kc χ c → Φ z' i = Φ z i) → ∃ g ∈ Subgroup.closure {g : W | ∃ k ∈ Kc χ c, g = cs.simple k}, z' = wa cs g z

end Def

def UNIT_CLENDS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ p, IsEdgeBasis cs χ ω p →
      End0 cs χ p ∧
      EndInf cs χ p ∧
      (∃ d, HalfNum cs χ p d ∧ ∀ j k, 3 ≤ M j k → 0 < d j k) ∧
      ∀ d, HalfNum cs χ p d →
        Joint cs χ p d ∧
        (∀ c, Normal cs χ c p d) ∧
        ∀ c, ∀ x₀ ∈ Face χ c, Coord cs χ c p d x₀

end CLENDS

section

open Topology Filter Metric Set

namespace CLENDS

section Ext

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- local extensions from a dense set `R` glue -/
theorem glue {R O : Set E} (hO : IsOpen O) {f : E → ℂ} (hR : ∀ z ∈ O, (𝓝[R] z).NeBot) (h : ∀ z ∈ O, ∃ g : E → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ y in 𝓝[R] z, f y = g y) :
    ∃ F : E → ℂ, AnalyticOnNhd ℂ F O ∧ ∀ z ∈ O, ∀ g : E → ℂ, AnalyticAt ℂ g z → (∀ᶠ y in 𝓝[R] z, f y = g y) → ∀ᶠ y in 𝓝 z, F y = g y := by
  have key : ∀ z ∈ O, ∀ g : E → ℂ, AnalyticAt ℂ g z → (∀ᶠ y in 𝓝[R] z, f y = g y) → ∀ᶠ y in 𝓝 z, limUnder (𝓝[R] y) f = g y := fun z hz g hg he => by
    filter_upwards [hO.mem_nhds hz, hg.eventually_analyticAt, (eventually_nhdsWithin_iff.1 he).eventually_nhds] with y h1 h2 h3'
    have h3 : ∀ᶠ y' in 𝓝[R] y, f y' = g y' := eventually_nhdsWithin_iff.2 h3'
    haveI := hR y h1
    exact Tendsto.limUnder_eq ((h2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (h3.mono fun _ h => h.symm))
  refine ⟨fun z => limUnder (𝓝[R] z) f, fun z hz => ?_, key⟩
  obtain ⟨g, h1, h2⟩ := h z hz
  exact h1.congr ((key z hz g h1 h2).mono fun _ h => h.symm)

/-- one variable: finitely many bounded singular points are removable -/
theorem remove {S O : Set ℂ} (hS : S.Finite) (hO : IsOpen O) {φ : ℂ → ℂ} (h : ∀ z ∈ O, z ∉ S → AnalyticAt ℂ φ z) (hb : ∀ z ∈ O, ∃ C, ∀ᶠ y in 𝓝 z, y ∉ S → ‖φ y‖ ≤ C) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F O ∧ ∀ z ∈ O, z ∉ S → F z = φ z := by
  have hne : ∀ z : ℂ, ∀ᶠ y in 𝓝[≠] z, y ∉ S := fun z => by
    have h1 : (S \ {z})ᶜ ∈ 𝓝 z := (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y h2 h3 h4
    exact h2 ⟨h4, h3⟩
  have hR : ∀ z ∈ O, (𝓝[Sᶜ] z).NeBot := fun z _ => by
    have : 𝓝[≠] z ≤ 𝓝[Sᶜ] z := le_inf nhdsWithin_le_nhds (le_principal_iff.2 (hne z))
    exact NeBot.mono inferInstance this
  obtain ⟨F, h1, h2⟩ := glue (f := φ) hO hR fun z hz => by
    by_cases hzS : z ∈ S
    · obtain ⟨C, hC⟩ := hb z hz
      obtain ⟨s, hs, hso, hzs⟩ := _root_.eventually_nhds_iff.1 (((hO.eventually_mem hz).and hC).and (eventually_nhdsWithin_iff.1 (hne z)))
      have hd : DifferentiableOn ℂ φ (s \ {z}) := fun y hy => (h y (hs y hy.1).1.1 ((hs y hy.1).2 hy.2)).differentiableAt.differentiableWithinAt
      have hbd : BddAbove (norm ∘ φ '' (s \ {z})) := ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact (hs y hy.1).1.2 ((hs y hy.1).2 hy.2)⟩
      have h3 := Complex.differentiableOn_update_limUnder_of_bddAbove (hso.mem_nhds hzs) hd hbd
      refine ⟨_, h3.analyticAt (hso.mem_nhds hzs), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Function.update_of_ne]
      rintro rfl; exact hy hzS
    · exact ⟨φ, h z hz hzS, Eventually.of_forall fun _ => rfl⟩
  refine ⟨F, h1, fun z hz hzS => ?_⟩
  exact (h2 z hz φ (h z hz hzS) (Eventually.of_forall fun _ => rfl)).self_of_nhds

variable [FiniteDimensional ℂ E]

theorem line_cont (w : E) : Continuous fun p : E × ℂ => p.1 + p.2 • w := by fun_prop

theorem compl_neBot {Z : Set E} {w : E} (hfin : ∀ z, {ζ : ℂ | z + ζ • w ∈ Z}.Finite) (z : E) : (𝓝[Zᶜ] z).NeBot := by
  have h1 : ({ζ : ℂ | z + ζ • w ∈ Z} \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := ((hfin z).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have h2 : Tendsto (fun ζ : ℂ => z + ζ • w) (𝓝[≠] 0) (𝓝[Zᶜ] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ζ : ℂ => z + ζ • w := by fun_prop
      have h3 := this.tendsto 0
      simp only [zero_smul, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with ζ h3 h4 h5
      exact h3 ⟨h5, h4⟩
  exact h2.neBot

theorem circ_cont {X : Type*} [NormedAddCommGroup X] {ρ : ℝ} (hρ : 0 < ρ) (G : ℂ → X) (hG : ContinuousOn G (sphere 0 ρ)) : Continuous fun θ : ℝ => G (circleMap 0 ρ θ) :=
  hG.comp_continuous (continuous_circleMap 0 ρ) fun θ => circleMap_mem_sphere 0 hρ.le θ

/-- a circle mean of a holomorphic function is holomorphic in the centre -/
theorem mean_diff {w : E} {ρ : ℝ} (hρ : 0 < ρ) {h : E → ℂ} {z₀ : E} (hh : ∀ ζ ∈ sphere (0 : ℂ) ρ, AnalyticAt ℂ h (z₀ + ζ • w)) :
    DifferentiableAt ℂ (fun z => ∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • h (z + ζ • w)) z₀ := by
  have hK : IsCompact (sphere (0 : ℂ) ρ) := isCompact_sphere _ _
  have hct : ∀ ζ, Tendsto (fun p : E × ℂ => p.1 + p.2 • w) (𝓝 (z₀, ζ)) (𝓝 (z₀ + ζ • w)) := fun ζ => (line_cont w).tendsto (z₀, ζ)
  have e1 : ∀ᶠ z in 𝓝 z₀, ∀ ζ ∈ sphere (0 : ℂ) ρ, AnalyticAt ℂ h (z + ζ • w) :=
    hK.eventually_forall_of_forall_eventually fun ζ hζ => (hct ζ).eventually (hh ζ hζ).eventually_analyticAt
  have hc1 : ContinuousOn (fun ζ : ℂ => fderiv ℂ h (z₀ + ζ • w)) (sphere 0 ρ) := fun ζ hζ => by
    have h1 : ContinuousAt (fun ζ : ℂ => fderiv ℂ h (z₀ + ζ • w)) ζ :=
      ContinuousAt.comp (f := fun ζ : ℂ => z₀ + ζ • w) (hh ζ hζ).fderiv.continuousAt (by fun_prop)
    exact h1.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc1
  have e2 : ∀ᶠ z in 𝓝 z₀, ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖fderiv ℂ h (z + ζ • w)‖ < C + 1 :=
    hK.eventually_forall_of_forall_eventually fun ζ hζ => (hct ζ).eventually ((hh ζ hζ).fderiv.continuousAt.norm.eventually (gt_mem_nhds (by linarith [hC ζ hζ])))
  have hinv : ContinuousOn (fun ζ : ℂ => (ζ - 0)⁻¹) (sphere 0 ρ) := fun ζ hζ => by
    have : ζ - 0 ≠ 0 := by rw [sub_zero]; rintro rfl; simp at hζ; exact hρ.ne hζ
    exact ((continuousAt_id.sub continuousAt_const).inv₀ this).continuousWithinAt
  have hcF : ∀ z, (∀ ζ ∈ sphere (0 : ℂ) ρ, AnalyticAt ℂ h (z + ζ • w)) → ContinuousOn (fun ζ : ℂ => (ζ - 0)⁻¹ • h (z + ζ • w)) (sphere 0 ρ) := fun z hz => by
    refine hinv.smul fun ζ hζ => ?_
    have h1 : ContinuousAt (fun ζ : ℂ => h (z + ζ • w)) ζ := ContinuousAt.comp (f := fun ζ : ℂ => z + ζ • w) (hz ζ hζ).continuousAt (by fun_prop)
    exact h1.continuousWithinAt
  refine (hasFDerivAt_circleIntegral_of_dominated_of_fderiv_le (𝕜 := ℂ) (F := fun z ζ => (ζ - 0)⁻¹ • h (z + ζ • w)) (F' := fun z ζ => (ζ - 0)⁻¹ • fderiv ℂ h (z + ζ • w))
    (bound := fun ζ => ‖(ζ - 0)⁻¹‖ * (C + 1)) (s := {z | (∀ ζ ∈ sphere (0 : ℂ) ρ, AnalyticAt ℂ h (z + ζ • w)) ∧ ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖fderiv ℂ h (z + ζ • w)‖ < C + 1})
    (e1.and e2) ?_ ?_ ?_ ?_ ?_ ?_).differentiableAt
  · filter_upwards [e1] with z hz
    exact (circ_cont hρ _ (hcF z hz)).aestronglyMeasurable
  · exact (hcF z₀ hh).circleIntegrable hρ.le
  · exact (circ_cont hρ _ (hinv.smul hc1)).aestronglyMeasurable
  · intro ζ hζ z hz
    rw [abs_of_pos hρ] at hζ
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hz.2 ζ hζ).le (norm_nonneg _)
  · exact (hinv.norm.mul continuousOn_const).circleIntegrable hρ.le
  · intro ζ hζ z hz
    rw [abs_of_pos hρ] at hζ
    have h1 : HasFDerivAt (fun z : E => z + ζ • w) (ContinuousLinearMap.id ℂ E) z := (hasFDerivAt_id z).add_const _
    have h2 : HasFDerivAt (fun x => h (x + ζ • w)) (fderiv ℂ h (z + ζ • w)) z := (hz.1 ζ hζ).differentiableAt.hasFDerivAt.comp z h1
    exact h2.const_smul ((ζ - 0)⁻¹)

/-- **extension**: `Z` is closed, each complex line in the direction `w` meets `Z` in a finite set; a holomorphic function on `O \ Z` that is locally bounded in `O` extends to `O` -/
theorem extend {O Z : Set E} (hO : IsOpen O) (hZ : IsClosed Z) {w : E} (hfin : ∀ z, {ζ : ℂ | z + ζ • w ∈ Z}.Finite) {h : E → ℂ} (hh : ∀ z ∈ O, z ∉ Z → AnalyticAt ℂ h z)
    (hb : ∀ c ∈ O, ∃ C, ∀ᶠ z in 𝓝 c, z ∉ Z → ‖h z‖ ≤ C) : ∃ F : E → ℂ, AnalyticOnNhd ℂ F O ∧ ∀ z ∈ O, z ∉ Z → F z = h z := by
  obtain ⟨F, h1, h2⟩ := glue (f := h) (R := Zᶜ) hO (fun z _ => compl_neBot hfin z) fun c hc => by
    have hlc : ∀ z : E, Continuous fun ζ : ℂ => z + ζ • w := fun z => by fun_prop
    have hOc : {ζ : ℂ | c + ζ • w ∈ O} ∈ 𝓝 (0 : ℂ) := (hO.preimage (hlc c)).mem_nhds (by simpa using hc)
    have hS : ({ζ : ℂ | c + ζ • w ∈ Z} \ {0})ᶜ ∈ 𝓝 (0 : ℂ) := ((hfin c).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hOc hS)
    set ρ := r / 2 with hρd
    have hρ : 0 < ρ := by positivity
    have hKr : closedBall (0 : ℂ) ρ ⊆ ball 0 r := closedBall_subset_ball (by rw [hρd]; linarith)
    have hct : ∀ ζ, Tendsto (fun p : E × ℂ => p.1 + p.2 • w) (𝓝 (c, ζ)) (𝓝 (c + ζ • w)) := fun ζ => (line_cont w).tendsto (c, ζ)
    have e1 : ∀ᶠ z in 𝓝 c, ∀ ζ ∈ closedBall (0 : ℂ) ρ, z + ζ • w ∈ O :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun ζ hζ => (hct ζ).eventually (hO.mem_nhds (hrs (hKr hζ)).1)
    have e2 : ∀ᶠ z in 𝓝 c, ∀ ζ ∈ sphere (0 : ℂ) ρ, z + ζ • w ∉ Z :=
      (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun ζ hζ => (hct ζ).eventually (hZ.isOpen_compl.mem_nhds fun h => (hrs (hKr (sphere_subset_closedBall hζ))).2
        ⟨h, by rintro rfl; simp at hζ; exact hρ.ne hζ⟩)
    refine ⟨fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • h (z + ζ • w), ?_, ?_⟩
    · obtain ⟨s, hs, hso, hcs⟩ := _root_.eventually_nhds_iff.1 (e1.and e2)
      have hd : DifferentiableOn ℂ (fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • h (z + ζ • w)) s := fun z hz =>
        ((mean_diff hρ fun ζ hζ => hh _ ((hs z hz).1 ζ (sphere_subset_closedBall hζ)) ((hs z hz).2 ζ hζ)).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableWithinAt
      exact CLSOL.AN.analyticOnNhd_fd hd hso c hcs
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (e1.and e2), self_mem_nhdsWithin] with z hz hzZ
      obtain ⟨φ, g1, g2⟩ := remove (hfin z) (hO.preimage (hlc z)) (φ := fun ζ => h (z + ζ • w)) (fun ζ hζ hζS => AnalyticAt.comp (g := h) (f := fun ζ : ℂ => z + ζ • w) (hh _ hζ hζS) (by fun_prop)) fun ζ hζ => by
        obtain ⟨C, hC⟩ := hb _ hζ
        exact ⟨C, ((hlc z).tendsto ζ).eventually hC⟩
      have h3 : (∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • h (z + ζ • w)) = ∮ ζ in C(0, ρ), (ζ - 0)⁻¹ • φ ζ :=
        circleIntegral.integral_congr hρ.le fun ζ hζ => by
          change (ζ - 0)⁻¹ • h (z + ζ • w) = (ζ - 0)⁻¹ • φ ζ
          rw [g2 ζ (hz.1 ζ (sphere_subset_closedBall hζ)) (hz.2 ζ hζ)]
      have h4 : DifferentiableOn ℂ φ (closedBall 0 ρ) := fun ζ hζ => (g1 ζ (hz.1 ζ hζ)).differentiableAt.differentiableWithinAt
      rw [h3, h4.circleIntegral_sub_inv_smul (mem_ball_self hρ), smul_smul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_smul,
        g2 0 (by simpa using (hz.1 0 (mem_closedBall_self hρ.le))) (by simpa using hzZ)]
      simp
  refine ⟨F, h1, fun z hz hzZ => ?_⟩
  exact (h2 z hz h (hh z hz hzZ) (Eventually.of_forall fun _ => rfl)).self_of_nhds

/-- division by a linear form: a function that is 0 on the hyperplane `a = 0` of `O` is `a` times a holomorphic function -/
theorem divide {O : Set E} (hO : IsOpen O) {a : E →L[ℂ] ℂ} {e : E} (he : a e = 1) {F : E → ℂ} (hF : AnalyticOnNhd ℂ F O) (h0 : ∀ z ∈ O, a z = 0 → F z = 0) :
    ∃ u : E → ℂ, AnalyticOnNhd ℂ u O ∧ ∀ z ∈ O, F z = a z * u z := by
  obtain ⟨u, h1, h2⟩ := extend (Z := {z | a z = 0}) (w := e) hO (isClosed_eq a.continuous continuous_const) (h := fun z => (a z)⁻¹ * F z) (fun z => by
      refine (finite_singleton (-a z)).subset fun ζ hζ => ?_
      have : a (z + ζ • e) = 0 := hζ
      rw [map_add, map_smul, he, smul_eq_mul, mul_one] at this
      exact (eq_neg_of_add_eq_zero_right this)) (fun z hz hza => ((a.analyticAt z).inv hza).mul (hF z hz)) fun c hc => by
    by_cases hac : a c = 0
    · obtain ⟨K, t, ht, hK⟩ := ((hF c hc).contDiffAt (n := 1)).exists_lipschitzOnWith
      have hπ : Tendsto (fun z => z - a z • e) (𝓝 c) (𝓝 c) := by
        have h3 : Continuous fun z => z - a z • e := by fun_prop
        have h4 := h3.tendsto c
        rwa [hac, zero_smul, sub_zero] at h4
      refine ⟨K * ‖e‖, ?_⟩
      filter_upwards [ht, hπ.eventually ht, hπ.eventually (hO.mem_nhds hc)] with z h3 h4 h5 h6
      have h7 : F (z - a z • e) = 0 := h0 _ h5 (by rw [map_sub, map_smul, he, smul_eq_mul, mul_one, sub_self])
      have h8 := hK.dist_le_mul z h3 _ h4
      rw [h7, dist_zero_right, dist_eq_norm, sub_sub_cancel, norm_smul] at h8
      have h9 : 0 < ‖a z‖ := norm_pos_iff.2 h6
      rw [norm_mul, norm_inv, inv_mul_le_iff₀ h9]
      linarith [mul_comm (K : ℝ) (‖a z‖ * ‖e‖), mul_assoc ‖a z‖ ‖e‖ (K : ℝ), mul_comm ‖e‖ (K : ℝ), mul_left_comm (K : ℝ) ‖a z‖ ‖e‖]
    · have h3 : ContinuousAt (fun z => (a z)⁻¹ * F z) c := (((a.analyticAt c).inv hac).mul (hF c hc)).continuousAt
      refine ⟨‖(a c)⁻¹ * F c‖ + 1, ?_⟩
      filter_upwards [h3.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz _
      exact hz.le
  refine ⟨u, h1, fun z hz => ?_⟩
  by_cases hza : a z = 0
  · rw [h0 z hz hza, hza, zero_mul]
  · rw [h2 z hz hza, mul_inv_cancel_left₀ hza]

end Ext

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLHREAL (PR mem_PR wC wC_ptt wC_mul wC_one wC_sj ptt ptt_surj pr_ptt pr_cv pr_sj pr_sj_self sj_PR simple_PR re_pos mem_Dj Dj wa_eq pr_sum gf_sum)

section Rfl

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

/-- the linear form of the simple root `α_k` -/
noncomputable abbrev al (M : CoxeterMatrix B) (k : B) : (B → ℂ) →L[ℂ] ℂ := pr M (simpleRoot k)

theorem mem_Kc {k : B} : k ∈ Kc χ c ↔ χ.colour k = c := by simp [Kc]

theorem gf_K {k l : B} (hk : k ∈ Kc χ c) (hl : l ∈ Kc χ c) (h : k ≠ l) : gf (simpleRoot k) (simpleRoot l) = 0 :=
  F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ h (((mem_Kc cs χ c).1 hk).trans ((mem_Kc cs χ c).1 hl).symm)

theorem al_self (k : B) : al M k (cv (simpleRoot k)) = 1 := by rw [al, pr_cv, F16.Glue.geometricForm_simpleRoot_self]; simp

theorem al_K {k l : B} (hk : k ∈ Kc χ c) (hl : l ∈ Kc χ c) (h : k ≠ l) : al M k (cv (simpleRoot l)) = 0 := by rw [al, pr_cv, gf_K cs χ c hk hl h]; simp

theorem wC_simple (k : B) (z : B → ℂ) : wC cs (cs.simple k) z = z - (2 * al M k z) • cv (simpleRoot k) := by
  obtain ⟨x, y, rfl⟩ := ptt_surj z
  rw [wC_ptt, F16.Glue.geometricRepresentation_simple_apply, F16.Glue.geometricRepresentation_simple_apply, al, pr_ptt, ptt, ptt, CLSOL.cv_sub, CLSOL.cv_sub]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem al_sj {k l : B} (hk : k ∈ Kc χ c) (hl : l ∈ Kc χ c) (h : l ≠ k) (z : B → ℂ) : al M l (wC cs (cs.simple k) z) = al M l z := by
  rw [wC_simple, map_sub, map_smul, al_K cs χ c hl hk h, smul_zero, sub_zero]

/-- the product of the reflections `s_k`, `k ∈ J` -/
noncomputable def rf (M : CoxeterMatrix B) (J : Finset B) : (B → ℂ) →L[ℂ] (B → ℂ) := ContinuousLinearMap.id ℂ _ - ∑ k ∈ J, ((2 : ℂ) • al M k).smulRight (cv (simpleRoot k))

theorem rf_apply (J : Finset B) (z : B → ℂ) : rf M J z = z - ∑ k ∈ J, (2 * al M k z) • cv (simpleRoot k) := by
  simp [rf, ContinuousLinearMap.sum_apply]

theorem rf_empty (z : B → ℂ) : rf M ∅ z = z := by simp [rf_apply]

theorem al_rf_in {J : Finset B} (hJ : J ⊆ Kc χ c) {k : B} (hk : k ∈ J) (z : B → ℂ) : al M k (rf M J z) = -al M k z := by
  rw [rf_apply, map_sub, map_sum, Finset.sum_eq_single_of_mem k hk fun l hl hlk => by rw [map_smul, al_K cs χ c (hJ hk) (hJ hl) hlk.symm, smul_zero], map_smul, al_self]
  simp only [smul_eq_mul]; ring

theorem al_rf_out {J : Finset B} (hJ : J ⊆ Kc χ c) {k : B} (hk : k ∈ Kc χ c) (hkJ : k ∉ J) (z : B → ℂ) : al M k (rf M J z) = al M k z := by
  rw [rf_apply, map_sub, map_sum, Finset.sum_eq_zero fun l hl => by rw [map_smul, al_K cs χ c hk (hJ hl) fun h => hkJ (h ▸ hl), smul_zero], sub_zero]

theorem rf_insert {J : Finset B} (hJ : J ⊆ Kc χ c) {k : B} (hk : k ∈ Kc χ c) (hkJ : k ∉ J) (z : B → ℂ) : rf M (insert k J) z = wC cs (cs.simple k) (rf M J z) := by
  rw [wC_simple, al_rf_out cs χ c hJ hk hkJ, rf_apply, rf_apply, Finset.sum_insert hkJ]
  abel

theorem rf_sj_out {J : Finset B} (hJ : J ⊆ Kc χ c) {k : B} (hk : k ∈ Kc χ c) (hkJ : k ∉ J) (z : B → ℂ) : rf M J (wC cs (cs.simple k) z) = rf M (insert k J) z := by
  rw [rf_apply, rf_apply, Finset.sum_insert hkJ, Finset.sum_congr rfl fun l hl => by rw [al_sj cs χ c hk (hJ hl) fun h => hkJ (h ▸ hl)], wC_simple]
  abel

theorem rf_sj_in {J : Finset B} (hJ : J ⊆ Kc χ c) {k : B} (hkJ : k ∈ J) (z : B → ℂ) : rf M J (wC cs (cs.simple k) z) = rf M (J.erase k) z := by
  have h := rf_sj_out cs χ c ((Finset.erase_subset k J).trans hJ) (hJ hkJ) (Finset.notMem_erase k J) (wC cs (cs.simple k) z)
  rw [Finset.insert_erase hkJ, wC_sj] at h
  exact h.symm

/-- induction over the products of the reflections -/
theorem rf_ind {P : (B → ℂ) → Prop} (hP : ∀ k ∈ Kc χ c, ∀ z, P z → P (wC cs (cs.simple k) z)) {J : Finset B} (hJ : J ⊆ Kc χ c) : ∀ z, P z → P (rf M J z) := by
  induction J using Finset.induction_on with
  | empty => intro z hz; rwa [rf_empty]
  | insert k J hk ih =>
    intro z hz
    have hJ' := (Finset.insert_subset_iff.1 hJ)
    rw [rf_insert cs χ c hJ'.2 hJ'.1 hk]
    exact hP k hJ'.1 _ (ih hJ'.2 z hz)

theorem rf_mem {J : Finset B} (hJ : J ⊆ Kc χ c) : ∃ g ∈ Subgroup.closure {g : W | ∃ k ∈ Kc χ c, g = cs.simple k}, ∀ z, rf M J z = wC cs g z := by
  induction J using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, fun z => by rw [rf_empty, wC_one]⟩
  | insert k J hk ih =>
    have hJ' := (Finset.insert_subset_iff.1 hJ)
    obtain ⟨g, h1, h2⟩ := ih hJ'.2
    exact ⟨cs.simple k * g, Subgroup.mul_mem _ (Subgroup.subset_closure ⟨k, hJ'.1, rfl⟩) h1, fun z => by rw [rf_insert cs χ c hJ'.2 hJ'.1 hk, h2, wC_mul]⟩

theorem mem_Star {z : B → ℂ} : z ∈ Star cs χ c ↔ ∀ b ∈ PR cs, (∀ k ∈ Kc χ c, b ≠ simpleRoot k) → 0 < (pr M b z).re := by
  classical
  refine ⟨fun h b hb => ?_, fun h u hu => ?_⟩
  · exact h ⟨b, (Finset.mem_filter.1 hb).1⟩ (Finset.mem_filter.1 hb).2
  · exact h u.1 (Finset.mem_filter.2 ⟨u.2, hu⟩)

theorem Star_eq : Star cs χ c = ⋂ b : {b // b ∈ PR cs ∧ ∀ k ∈ Kc χ c, b ≠ simpleRoot k}, {z : B → ℂ | 0 < 1 * (pr M b.1 z).re} := by
  ext z
  rw [mem_Star]
  simp

theorem isOpen_Star : IsOpen (Star cs χ c) := by
  rw [Star_eq]
  have : Finite {b // b ∈ PR cs ∧ ∀ k ∈ Kc χ c, b ≠ simpleRoot k} := Finite.of_injective (β := {b // b ∈ PR cs}) (fun b => ⟨b.1, b.2.1⟩) fun a b h => Subtype.ext (by simpa using h)
  exact isOpen_iInter_of_finite fun b => isOpen_lt continuous_const (continuous_const.mul (Complex.continuous_re.comp (pr M b.1).continuous))

theorem convex_Star : Convex ℝ (Star cs χ c) := by rw [Star_eq]; exact convex_iInter fun b => CLHREAL.convex_re _ _

theorem Star_sj {k : B} (hk : k ∈ Kc χ c) {z : B → ℂ} (hz : z ∈ Star cs χ c) : wC cs (cs.simple k) z ∈ Star cs χ c := by
  rw [mem_Star] at hz ⊢
  intro b hb hbk
  rw [pr_sj]
  refine hz _ (sj_PR cs k hb (hbk k hk)) fun l hl h => ?_
  have h1 : b = σ (cs.simple k) (simpleRoot l) := by
    rw [← h, ← F16.Glue.geometricRepresentation_mul_apply, cs.simple_mul_simple_self, F16.Glue.geometricRepresentation_one_apply]
  by_cases hlk : l = k
  · subst hlk
    rw [F16.Glue.geometricRepresentation_simple_simpleRoot] at h1
    have h2 := ((mem_PR cs).1 hb).2 l
    rw [h1, Finsupp.neg_apply, F16.Glue.simpleRoot_apply_self] at h2
    linarith
  · rw [F16.Glue.geometricRepresentation_simple_apply, gf_K cs χ c hk hl (Ne.symm hlk), mul_zero, zero_smul, sub_zero] at h1
    exact hbk l hl h1

theorem Star_rf {J : Finset B} (hJ : J ⊆ Kc χ c) {z : B → ℂ} (hz : z ∈ Star cs χ c) : rf M J z ∈ Star cs χ c :=
  rf_ind cs χ c (P := fun z => z ∈ Star cs χ c) (fun k hk z hz => Star_sj cs χ c hk hz) hJ z hz

theorem tube_Star : tube M ⊆ Star cs χ c := fun z hz => (mem_Star cs χ c).2 fun b hb _ => re_pos cs hb hz

theorem out_K {i : B} (hi : i ∉ Kc χ c) : ∀ k ∈ Kc χ c, (simpleRoot i : B →₀ ℝ) ≠ simpleRoot k := fun k hk h => hi (by
  have h1 : (simpleRoot i : B →₀ ℝ) i = simpleRoot k i := by rw [h]
  rw [F16.Glue.simpleRoot_apply_self] at h1
  by_cases hik : k = i
  · exact hik ▸ hk
  · unfold simpleRoot at h1; rw [Finsupp.single_apply, ite_eq_right hik] at h1; norm_num at h1)

theorem Star_out {z : B → ℂ} (hz : z ∈ Star cs χ c) {i : B} (hi : i ∉ Kc χ c) : 0 < (al M i z).re := (mem_Star cs χ c).1 hz _ (simple_PR cs i) (out_K cs χ c hi)

theorem tube_iff {z : B → ℂ} (hz : z ∈ Star cs χ c) : z ∈ tube M ↔ ∀ k ∈ Kc χ c, 0 < (al M k z).re :=
  ⟨fun h k _ => h k, fun h j => if hj : j ∈ Kc χ c then h j hj else Star_out cs χ c hz hj⟩

theorem Dj_of {z : B → ℂ} (hz : z ∈ Star cs χ c) {k : B} (hk : k ∈ Kc χ c) {s : ℝ} (h1 : ∀ l ∈ Kc χ c, l ≠ k → 0 < (al M l z).re) (h2 : 0 < s * (al M k z).im) : z ∈ Dj cs s k := by
  refine (mem_Dj cs).2 ⟨fun b hb hbk => ?_, h2⟩
  by_cases h : ∀ l ∈ Kc χ c, b ≠ simpleRoot l
  · exact (mem_Star cs χ c).1 hz b hb h
  · push Not at h
    obtain ⟨l, hl, rfl⟩ := h
    exact h1 l hl fun h => hbk (h ▸ rfl)

theorem Dj_al {z : B → ℂ} {k : B} {s : ℝ} (hz : z ∈ Dj cs s k) : (∀ l, l ≠ k → 0 < (al M l z).re) ∧ 0 < s * (al M k z).im := by
  have h := (mem_Dj cs).1 hz
  refine ⟨fun l hl => h.1 _ (simple_PR cs l) fun he => hl ?_, h.2⟩
  have h1 : (simpleRoot l : B →₀ ℝ) l = simpleRoot k l := by rw [he]
  rw [F16.Glue.simpleRoot_apply_self] at h1
  by_contra hlk
  unfold simpleRoot at h1; rw [Finsupp.single_apply, ite_eq_right (Ne.symm hlk)] at h1; norm_num at h1

/-- a positive root that is not a simple root of the colour has a positive coordinate at a node of the other colour -/
theorem ex_out {b : B →₀ ℝ} (hb : b ∈ PR cs) (hbk : ∀ k ∈ Kc χ c, b ≠ simpleRoot k) : ∃ i, i ∉ Kc χ c ∧ 0 < b i := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := (mem_PR cs).1 hb
  have h0 : ∀ i, i ∉ Kc χ c → b i = 0 := fun i hi => le_antisymm (hc i hi) (h2 i)
  have h3 : ∀ k ∈ Kc χ c, b k = 0 := fun k hk => by
    have h4 : gf (simpleRoot k) b = b k := by
      rw [show gf (simpleRoot k) b = gf b (simpleRoot k) from F16.Glue.geometricForm_comm _ _, gf_sum, Finset.sum_eq_single k]
      · rw [F16.Glue.geometricForm_simpleRoot_self, mul_one]
      · intro l _ hl
        by_cases hlK : l ∈ Kc χ c
        · rw [gf_K cs χ c hlK hk hl, mul_zero]
        · rw [h0 l hlK, zero_mul]
      · intro h; exact absurd (Finset.mem_univ k) h
    have h5 := ((mem_PR cs).1 (sj_PR cs k hb (hbk k hk))).2 k
    rw [F16.Glue.geometricRepresentation_simple_apply, Finsupp.sub_apply, Finsupp.smul_apply, F16.Glue.simpleRoot_apply_self, h4, smul_eq_mul, mul_one] at h5
    linarith [h2 k]
  refine CLHREAL.ne_PR cs hb ?_
  ext i
  by_cases hi : i ∈ Kc χ c
  · exact h3 i hi
  · exact h0 i hi

theorem Face_Star {x : B → ℝ} (hx : x ∈ Face χ c) : re2c x ∈ Star cs χ c := by
  refine (mem_Star cs χ c).2 fun b hb hbk => ?_
  obtain ⟨i, hi, h1⟩ := ex_out cs χ c hb hbk
  have h2 : ∀ j, (pr M (simpleRoot j) (re2c x)).re = prR M (simpleRoot j) x := fun j => by rw [pr_re2c, Complex.ofReal_re]
  rw [pr_sum, Complex.re_sum]
  simp only [Complex.re_ofReal_mul, h2]
  exact Finset.sum_pos' (fun l _ => mul_nonneg (((mem_PR cs).1 hb).2 l) (hx.1 l)) ⟨i, Finset.mem_univ i, mul_pos h1 (lt_of_le_of_ne (hx.1 i) fun h => hi ((mem_Kc cs χ c).2 ((hx.2 i).1 h.symm)))⟩

theorem Face_al {x : B → ℝ} (hx : x ∈ Face χ c) {k : B} (hk : k ∈ Kc χ c) : al M k (re2c x) = 0 := by rw [al, pr_re2c, (hx.2 k).2 ((mem_Kc cs χ c).1 hk), Complex.ofReal_zero]

end Rfl

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLHREAL (PR mem_PR wC wC_ptt wC_mul wC_one wC_sj ptt ptt_surj pr_ptt pr_cv pr_sj pr_sj_self sj_PR simple_PR re_pos mem_Dj Dj wa_eq pr_sum gf_sum isOpen_Dj)

section Inv

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

/-- the points off the real walls `Re (α_k, z) = 0` -/
def RK {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) : Set (B → ℂ) := {z | ∀ k ∈ Kc χ c, (al M k z).re ≠ 0}

/-- the points on a mirror or on two real walls -/
def ZK {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) : Set (B → ℂ) := {z | (∃ k ∈ Kc χ c, al M k z = 0) ∨ ∃ k ∈ Kc χ c, ∃ l ∈ Kc χ c, k ≠ l ∧ (al M k z).re = 0 ∧ (al M l z).re = 0}

open Classical in
/-- the nodes with a negative real part -/
noncomputable def Jn {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (z : B → ℂ) : Finset B := (Kc χ c).filter fun k => (al M k z).re < 0

theorem mem_Jn {z : B → ℂ} {k : B} : k ∈ Jn χ c z ↔ k ∈ Kc χ c ∧ (al M k z).re < 0 := by classical exact Finset.mem_filter

theorem Jn_sub (z : B → ℂ) : Jn χ c z ⊆ Kc χ c := by classical exact Finset.filter_subset _ _

theorem al_re_cont (k : B) : Continuous fun z : B → ℂ => (al M k z).re := Complex.continuous_re.comp (al M k).continuous

theorem isClosed_ZK : IsClosed (ZK χ c) := by
  have h : ZK χ c = (⋃ k ∈ Kc χ c, {z | al M k z = 0}) ∪ ⋃ k ∈ Kc χ c, ⋃ l ∈ Kc χ c, ({z | k ≠ l} ∩ ({z | (al M k z).re = 0} ∩ {z | (al M l z).re = 0})) := by
    ext z; simp only [ZK, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, exists_prop]
  rw [h]
  refine IsClosed.union (isClosed_biUnion_finset fun k _ => isClosed_eq (al M k).continuous continuous_const) (isClosed_biUnion_finset fun k _ => isClosed_biUnion_finset fun l _ => ?_)
  exact isClosed_const.inter ((isClosed_eq (al_re_cont k) continuous_const).inter (isClosed_eq (al_re_cont l) continuous_const))

theorem tube_RK {z : B → ℂ} (hz : z ∈ tube M) : z ∈ RK χ c := fun k _ => (hz k).ne'

theorem RK_ZK {z : B → ℂ} (hz : z ∈ RK χ c) : z ∉ ZK χ c := by
  rintro (⟨k, hk, h⟩ | ⟨k, hk, l, hl, _, h, _⟩)
  · exact hz k hk (by rw [h]; rfl)
  · exact hz k hk h

theorem al_sumK {k : B} (hk : k ∈ Kc χ c) (a : B → ℂ) : al M k (∑ l ∈ Kc χ c, a l • cv (simpleRoot l)) = a k := by
  rw [map_sum, Finset.sum_eq_single_of_mem k hk fun l hl hlk => by rw [map_smul, al_K cs χ c hk hl hlk.symm, smul_zero], map_smul, al_self, smul_eq_mul, mul_one]

theorem RK_neBot (z : B → ℂ) : (𝓝[RK χ c] z).NeBot := by
  set w : B → ℂ := ∑ l ∈ Kc χ c, (1 : ℂ) • cv (simpleRoot l) with hw
  have h2 : Tendsto (fun t : ℝ => z + (t : ℂ) • w) (𝓝[>] 0) (𝓝[RK χ c] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Continuous fun t : ℝ => z + (t : ℂ) • w := by fun_prop
      have h4 := h3.tendsto 0
      simp only [Complex.ofReal_zero, zero_smul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    · refine (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_
      have h5 : ∀ t : ℝ, (al M k (z + (t : ℂ) • w)).re = (al M k z).re + t := fun t => by
        rw [map_add, map_smul, hw, al_sumK cs χ c hk (fun _ => 1)]; simp
      simp only [h5]
      by_cases h0 : (al M k z).re = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h0, zero_add]; exact (Set.mem_Ioi.1 ht).ne'
      · have h6 : Continuous fun t : ℝ => (al M k z).re + t := by fun_prop
        have h7 : ∀ᶠ t : ℝ in 𝓝 0, (al M k z).re + t ≠ 0 := h6.continuousAt.eventually_ne (by simpa using h0)
        exact mem_nhdsWithin_of_mem_nhds h7
  exact h2.neBot

theorem rf_tube {z : B → ℂ} (hz : z ∈ Star cs χ c) (h : z ∈ RK χ c) : rf M (Jn χ c z) z ∈ tube M := by
  refine (tube_iff cs χ c (Star_rf cs χ c (Jn_sub cs χ c z) hz)).2 fun k hk => ?_
  by_cases hJ : k ∈ Jn χ c z
  · rw [al_rf_in cs χ c (Jn_sub cs χ c z) hJ, Complex.neg_re]
    linarith [((mem_Jn cs χ c).1 hJ).2]
  · rw [al_rf_out cs χ c (Jn_sub cs χ c z) hk hJ]
    exact lt_of_le_of_ne (not_lt.1 fun h' => hJ ((mem_Jn cs χ c).2 ⟨hk, h'⟩)) (h k hk).symm

include cs in
theorem tube_ne : ∃ z, z ∈ tube M := by
  obtain ⟨r, hr⟩ := CLHREAL.rho_ex cs
  exact ⟨_, CLHREAL.ptt_tube hr 0⟩

theorem star_eqOn {F G : (B → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F (Star cs χ c)) (hG : AnalyticOnNhd ℂ G (Star cs χ c)) (h : ∀ z ∈ tube M, F z = G z) : ∀ z ∈ Star cs χ c, F z = G z := by
  obtain ⟨z₀, h0⟩ := tube_ne cs
  exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_Star cs χ c).isPreconnected (tube_Star cs χ c h0) (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds h0] with z hz; exact h z hz)

variable {f : (B → ℂ) → ℂ}

theorem inv_ext (hf : ∀ z ∈ tube M, AnalyticAt ℂ f z)
    (hT : ∀ k ∈ Kc χ c, ∀ s : ℝ, s = 1 ∨ s = -1 → ∃ g : (B → ℂ) → ℂ, (∀ z ∈ Dj cs s k, AnalyticAt ℂ g z) ∧ (∀ z ∈ tube M, z ∈ Dj cs s k → g z = f z) ∧
      ∀ z ∈ tube M, wC cs (cs.simple k) z ∈ Dj cs s k → g (wC cs (cs.simple k) z) = f z)
    (hb : ∀ z₀ ∈ closure (tube M), z₀ ∈ Star cs χ c → ∃ C, ∀ᶠ z in 𝓝 z₀, z ∈ tube M → ‖f z‖ ≤ C) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ c) ∧ (∀ z ∈ tube M, F z = f z) ∧ ∀ k ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple k) z) = F z := by
  have hO : IsOpen (Star cs χ c \ ZK χ c) := (isOpen_Star cs χ c).sdiff (isClosed_ZK cs χ c)
  have hloc : ∀ z ∈ Star cs χ c \ ZK χ c, ∃ g : (B → ℂ) → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ y in 𝓝[RK χ c] z, f (rf M (Jn χ c y) y) = g y := by
    rintro z ⟨hz, hzZ⟩
    set J := Jn χ c z with hJd
    have hJ := Jn_sub cs χ c z
    have hcr : Tendsto (rf M J) (𝓝 z) (𝓝 (rf M J z)) := (rf M J).continuous.tendsto z
    have hsg : ∀ k ∈ Kc χ c, (al M k z).re ≠ 0 → ∀ᶠ y in 𝓝 z, ((al M k y).re < 0 ↔ (al M k z).re < 0) := fun k _ h0 => by
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · filter_upwards [(al_re_cont k).continuousAt.eventually (gt_mem_nhds h1)] with y hy; exact ⟨fun _ => h1, fun _ => hy⟩
      · filter_upwards [(al_re_cont k).continuousAt.eventually (lt_mem_nhds h1)] with y hy; exact ⟨fun h => absurd h (not_lt.2 hy.le), fun h => absurd h (not_lt.2 h1.le)⟩
    by_cases hR : ∀ k ∈ Kc χ c, (al M k z).re ≠ 0
    · refine ⟨fun y => f (rf M J y), (hf _ (rf_tube cs χ c hz hR)).comp ((rf M J).analyticAt z), mem_nhdsWithin_of_mem_nhds ?_⟩
      filter_upwards [(Filter.eventually_all_finset (Kc χ c)).2 fun k hk => hsg k hk (hR k hk)] with y hy
      have : Jn χ c y = J := by
        ext k; rw [hJd, mem_Jn, mem_Jn]
        exact and_congr_right fun hk => hy k hk
      change f (rf M (Jn χ c y) y) = f (rf M J y)
      rw [this]
    · push Not at hR
      obtain ⟨k₀, hk₀, h0⟩ := hR
      have hne : ∀ l ∈ Kc χ c, l ≠ k₀ → (al M l z).re ≠ 0 := fun l hl hlk h1 => hzZ (Or.inr ⟨l, hl, k₀, hk₀, hlk, h1, h0⟩)
      have him : (al M k₀ z).im ≠ 0 := fun h1 => hzZ (Or.inl ⟨k₀, hk₀, Complex.ext h0 h1⟩)
      have hkJ : k₀ ∉ J := fun h => by have := ((mem_Jn cs χ c).1 h).2; rw [h0] at this; exact lt_irrefl _ this
      obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (al M k₀ z).im := by
        rcases lt_or_gt_of_ne him with h1 | h1
        · exact ⟨-1, Or.inr rfl, by linarith⟩
        · exact ⟨1, Or.inl rfl, by linarith⟩
      have hD : rf M J z ∈ Dj cs s k₀ := Dj_of cs χ c (Star_rf cs χ c hJ hz) hk₀ (fun l hl hlk => by
        by_cases hlJ : l ∈ J
        · rw [al_rf_in cs χ c hJ hlJ, Complex.neg_re]; linarith [((mem_Jn cs χ c).1 hlJ).2]
        · rw [al_rf_out cs χ c hJ hl hlJ]
          exact lt_of_le_of_ne (not_lt.1 fun h' => hlJ ((mem_Jn cs χ c).2 ⟨hl, h'⟩)) (hne l hl hlk).symm) (by rw [al_rf_out cs χ c hJ hk₀ hkJ]; exact hs0)
      obtain ⟨g, g1, g2, g3⟩ := hT k₀ hk₀ s hs
      refine ⟨fun y => g (rf M J y), (g1 _ hD).comp ((rf M J).analyticAt z), ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((Filter.eventually_all_finset ((Kc χ c).erase k₀)).2 fun k hk => hsg k (Finset.mem_of_mem_erase hk) (hne k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))),
        mem_nhdsWithin_of_mem_nhds (hcr.eventually ((isOpen_Dj cs s k₀).mem_nhds hD)), mem_nhdsWithin_of_mem_nhds ((isOpen_Star cs χ c).mem_nhds hz), self_mem_nhdsWithin] with y hy hyD hyS hyR
      have ht := rf_tube cs χ c hyS hyR
      rcases lt_or_gt_of_ne (hyR k₀ hk₀) with h1 | h1
      · have hJy : Jn χ c y = insert k₀ J := by
          ext k; rw [Finset.mem_insert, hJd, mem_Jn, mem_Jn]
          by_cases hk : k = k₀
          · subst hk; simp [hk₀, h1]
          · simp only [hk, false_or]
            exact and_congr_right fun hk' => hy k (Finset.mem_erase.2 ⟨hk, hk'⟩)
        rw [hJy, rf_insert cs χ c hJ hk₀ hkJ] at ht ⊢
        have h2 := g3 _ ht
        rw [wC_sj] at h2
        exact (h2 hyD).symm
      · have hJy : Jn χ c y = J := by
          ext k; rw [hJd, mem_Jn, mem_Jn]
          by_cases hk : k = k₀
          · subst hk; simp [h0, not_lt.2 h1.le]
          · exact and_congr_right fun hk' => hy k (Finset.mem_erase.2 ⟨hk, hk'⟩)
        rw [hJy] at ht ⊢
        exact (g2 _ ht hyD).symm
  obtain ⟨F₁, a1, a2⟩ := glue (f := fun y => f (rf M (Jn χ c y) y)) hO (fun z _ => RK_neBot cs χ c z) hloc
  have a3 : ∀ z ∈ Star cs χ c, z ∈ RK χ c → F₁ z = f (rf M (Jn χ c z) z) := fun z hz hzR => by
    have hzO : z ∈ Star cs χ c \ ZK χ c := ⟨hz, RK_ZK cs χ c hzR⟩
    obtain ⟨g, g1, g2⟩ := hloc z hzO
    exact ((a2 z hzO g g1 g2).self_of_nhds).trans (g2.self_of_nhdsWithin hzR).symm
  set nn : B → ℕ := fun k => (Fintype.equivFin B k).val with hnn
  have hni : ∀ k l, nn k = nn l → k = l := fun k l h => (Fintype.equivFin B).injective (Fin.ext h)
  set w : B → ℂ := ∑ l ∈ Kc χ c, ((1 : ℂ) + (nn l : ℂ) * Complex.I) • cv (simpleRoot l) with hw
  have hal : ∀ k ∈ Kc χ c, ∀ z ζ, al M k (z + ζ • w) = al M k z + ζ * (1 + (nn k : ℂ) * Complex.I) := fun k hk z ζ => by
    rw [map_add, map_smul, hw, al_sumK cs χ c hk (fun l => (1 : ℂ) + (nn l : ℂ) * Complex.I), smul_eq_mul]
  have hfin : ∀ z, {ζ : ℂ | z + ζ • w ∈ ZK χ c}.Finite := fun z => by
    have h1 : ∀ k ∈ Kc χ c, {ζ : ℂ | al M k (z + ζ • w) = 0}.Finite := fun k hk => Set.Subsingleton.finite fun ζ hζ ζ' hζ' => by
      simp only [Set.mem_setOf_eq, hal k hk] at hζ hζ'
      have h2 : (1 + (nn k : ℂ) * Complex.I) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this
      exact mul_right_cancel₀ h2 (add_left_cancel (hζ.trans hζ'.symm))
    have h2 : ∀ k ∈ Kc χ c, ∀ l ∈ Kc χ c, {ζ : ℂ | k ≠ l ∧ (al M k (z + ζ • w)).re = 0 ∧ (al M l (z + ζ • w)).re = 0}.Finite := fun k hk l hl => Set.Subsingleton.finite fun ζ hζ ζ' hζ' => by
      obtain ⟨hkl, e1, e2⟩ := hζ
      obtain ⟨-, e3, e4⟩ := hζ'
      rw [hal k hk] at e1 e3
      rw [hal l hl] at e2 e4
      simp at e1 e2 e3 e4
      have h3 : ((nn k : ℝ) - nn l) ≠ 0 := sub_ne_zero.2 fun h => hkl (hni k l (by exact_mod_cast h))
      have h4 : ζ.im = ζ'.im := by
        refine mul_left_cancel₀ h3 ?_
        linarith [mul_comm ζ.im (nn k : ℝ), mul_comm ζ.im (nn l : ℝ), mul_comm ζ'.im (nn k : ℝ), mul_comm ζ'.im (nn l : ℝ)]
      refine Complex.ext ?_ h4
      rw [h4] at e1
      linarith
    refine ((Set.Finite.biUnion (Finset.finite_toSet (Kc χ c)) h1).union (Set.Finite.biUnion (Finset.finite_toSet (Kc χ c)) fun k hk => Set.Finite.biUnion (Finset.finite_toSet (Kc χ c)) (h2 k hk))).subset ?_
    rintro ζ (⟨k, hk, h⟩ | ⟨k, hk, l, hl, hkl, h, h'⟩)
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨k, hk, h⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨k, hk, Set.mem_iUnion₂.2 ⟨l, hl, hkl, h, h'⟩⟩)
  have hbd : ∀ z₀ ∈ Star cs χ c, ∃ C, ∀ᶠ z in 𝓝 z₀, z ∉ ZK χ c → ‖F₁ z‖ ≤ C := fun z₀ hz₀ => by
    have h1 : ∀ J ∈ (Kc χ c).powerset, ∃ C, ∀ᶠ z in 𝓝 z₀, rf M J z ∈ tube M → ‖f (rf M J z)‖ ≤ C := fun J hJ => by
      have hJ' := Finset.mem_powerset.1 hJ
      have hcr : Tendsto (rf M J) (𝓝 z₀) (𝓝 (rf M J z₀)) := (rf M J).continuous.tendsto z₀
      by_cases h2 : rf M J z₀ ∈ closure (tube M)
      · obtain ⟨C, hC⟩ := hb _ h2 (Star_rf cs χ c hJ' hz₀)
        exact ⟨C, hcr.eventually hC⟩
      · refine ⟨0, ?_⟩
        filter_upwards [hcr.eventually (isClosed_closure.isOpen_compl.mem_nhds h2)] with z hz hz'
        exact absurd (subset_closure hz') hz
    choose! C hC using h1
    refine ⟨∑ J ∈ (Kc χ c).powerset, |C J|, ?_⟩
    filter_upwards [((Filter.eventually_all_finset _).2 hC).eventually_nhds, (isOpen_Star cs χ c).mem_nhds hz₀] with z hz hzS hzZ
    have h3 : Tendsto (fun y => ‖F₁ y‖) (𝓝[RK χ c] z) (𝓝 ‖F₁ z‖) := (a1 z ⟨hzS, hzZ⟩).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    haveI := RK_neBot cs χ c z
    refine le_of_tendsto h3 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hz, mem_nhdsWithin_of_mem_nhds ((isOpen_Star cs χ c).mem_nhds hzS), self_mem_nhdsWithin] with y h4 h5 h6
    rw [a3 y h5 h6]
    have h7 : Jn χ c y ∈ (Kc χ c).powerset := Finset.mem_powerset.2 (Jn_sub cs χ c y)
    exact ((h4 _ h7 (rf_tube cs χ c h5 h6)).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun J => |C J|) (fun _ _ => abs_nonneg _) h7)
  obtain ⟨F, b1, b2⟩ := extend (isOpen_Star cs χ c) (isClosed_ZK cs χ c) hfin (h := F₁) (fun z hz hzZ => a1 z ⟨hz, hzZ⟩) hbd
  have b3 : ∀ z ∈ Star cs χ c, z ∈ RK χ c → F z = f (rf M (Jn χ c z) z) := fun z hz hzR => (b2 z hz (RK_ZK cs χ c hzR)).trans (a3 z hz hzR)
  have b4 : ∀ z ∈ tube M, F z = f z := fun z hz => by
    rw [b3 z (tube_Star cs χ c hz) (tube_RK cs χ c hz)]
    have : Jn χ c z = ∅ := by
      ext k; rw [mem_Jn]; simp only [Finset.notMem_empty, iff_false, not_and, not_lt]; exact fun _ => (hz k).le
    rw [this, rf_empty]
  refine ⟨F, b1, b4, fun k hk => star_eqOn cs χ c (F := fun z => F (wC cs (cs.simple k) z)) (fun z hz => (b1 _ (Star_sj cs χ c hk hz)).comp ((wC cs (cs.simple k)).analyticAt z)) b1 fun z hz => ?_⟩
  have hsk : ∀ l ∈ Kc χ c, al M l (wC cs (cs.simple k) z) = if l = k then -al M k z else al M l z := fun l hl => by
    split_ifs with h
    · rw [h]; exact pr_sj_self cs k z
    · exact al_sj cs χ c hk hl h z
  have hJ1 : Jn χ c (wC cs (cs.simple k) z) = {k} := by
    ext l; rw [mem_Jn, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h
      rw [hsk l h1, ite_eq_right h] at h2
      exact absurd h2 (not_lt.2 (hz l).le)
    · rintro rfl
      refine ⟨hk, ?_⟩
      rw [hsk l hk, ite_eq_left rfl, Complex.neg_re]; linarith [hz l]
  change F (wC cs (cs.simple k) z) = F z
  rw [b3 _ (Star_sj cs χ c hk (tube_Star cs χ c hz)) (fun l hl => ?_), hJ1, rf_sj_in cs χ c (Finset.singleton_subset_iff.2 hk) (Finset.mem_singleton_self k), Finset.erase_singleton, rf_empty, b4 z hz]
  rw [hsk l hl]
  split_ifs with h
  · rw [Complex.neg_re]; exact neg_ne_zero.2 (hz k).ne'
  · exact (hz l).ne'

end Inv

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self mem_Dj Dj wa_eq IsTurn EB TD)

open CLORTH (IsEdgeBasis)

section Nfm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ}

/-- the numbers of the half turns for each edge basis -/
theorem half_p (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p) :
    ∃ q d, EB cs χ ω p q ∧ TD cs χ p d ∧ ∀ k i, 3 ≤ M k i → 0 < d k i := by
  obtain ⟨p', q, d, E, D, hd, -⟩ := CLHREAL.half_all cs hM h2 χ hω
  have he : ∀ j, ∀ z ∈ closure (tube M), p j z = p' j z := fun j z hz => by
    rw [CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) (hp.1 j) z hz, Finset.sum_eq_single j]
    · rw [hp.2 j j, ite_eq_left rfl, one_mul]
    · intro i _ hi; rw [hp.2 i j, ite_eq_right hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hc : ∀ x ∈ cCh M, re2c x ∈ closure (tube M) := fun x hx => CLBOUND.re2c_cl cs χ hM hx
  refine ⟨q, d, ⟨hp.1, E.rs, E.val, fun j x hx => by rw [he j _ (hc x hx), E.re j x hx], E.wall, E.pos⟩, ⟨fun s hs j k => ?_, D.diag, D.two⟩, hd⟩
  exact CLHREAL.turn_congr cs χ (D.turn s hs j k) (fun z hz => he k z (subset_closure hz)) fun z hz => by rw [he k z (subset_closure hz), he j z (subset_closure hz)]

theorem bd_of_cont {f : (B → ℂ) → ℂ} {S : Set (B → ℂ)} (g : (B → ℂ) → ℝ) {z₀ : B → ℂ} (hg : ContinuousWithinAt g S z₀) (h : ∀ z ∈ S, ‖f z‖ ≤ g z) : ∃ C, ∀ᶠ z in 𝓝 z₀, z ∈ S → ‖f z‖ ≤ C :=
  ⟨g z₀ + 1, eventually_nhdsWithin_iff.1 ((hg.eventually (gt_mem_nhds (lt_add_one _))).and self_mem_nhdsWithin |>.mono fun z hz => (h z hz.2).trans hz.1.le)⟩

/-- `p_k` extends to the star, and it is invariant -/
theorem ext_k (E : EB cs χ ω p q) (D : TD cs χ p d) {k : B} (hk : k ∈ Kc χ c) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ c) ∧ (∀ z ∈ tube M, F z = p k z) ∧ ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z := by
  refine inv_ext cs χ c (fun z hz => ((E.bv k).1 z hz).1) (fun l hl s hs => ?_) fun z₀ hz₀ _ => ?_
  · obtain ⟨F, h1, h2, h3⟩ := D.turn s hs l k
    refine ⟨F, fun z hz => (h1 z hz).1, h2, fun z hz hz' => ?_⟩
    rw [← wa_eq] at hz' ⊢
    rw [← h3 z hz hz', D.col cs (((mem_Kc cs χ c).1 hl).trans ((mem_Kc cs χ c).1 hk).symm)]
    simp
  · exact bd_of_cont (fun z => ‖p k z‖) (((E.bv k).2 z₀ hz₀).norm.mono subset_closure) fun z _ => le_rfl

theorem cl_eq {F G : (B → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F (Star cs χ c)) (hG : ContinuousOn G (closure (tube M))) (h : ∀ z ∈ tube M, F z = G z) {z : B → ℂ} (hz : z ∈ Star cs χ c) (hz' : z ∈ closure (tube M)) : F z = G z := by
  haveI : (𝓝[tube M] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz'
  have h1 : Tendsto F (𝓝[tube M] z) (𝓝 (F z)) := (hF z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto G (𝓝[tube M] z) (𝓝 (G z)) := (hG z hz').mono_left (nhdsWithin_mono _ subset_closure)
  exact tendsto_nhds_unique (h1.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact h y hy)) h2

theorem inv_rf {F : (B → ℂ) → ℂ} (h : ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z) {J : Finset B} (hJ : J ⊆ Kc χ c) {z : B → ℂ} (hz : z ∈ Star cs χ c) : F (rf M J z) = F z :=
  (rf_ind cs χ c (P := fun y => y ∈ Star cs χ c ∧ F y = F z) (fun k hk y hy => ⟨Star_sj cs χ c hk hy.1, (h k hk y hy.1).trans hy.2⟩) hJ z ⟨hz, rfl⟩).2

/-- the extension of `p_k` is zero on the mirror `H_k` -/
theorem ext_zero (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {k : B} (hk : k ∈ Kc χ c) {F : (B → ℂ) → ℂ} (h1 : AnalyticOnNhd ℂ F (Star cs χ c)) (h2 : ∀ z ∈ tube M, F z = p k z)
    (h3 : ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z) {z : B → ℂ} (hz : z ∈ Star cs χ c) (h0 : al M k z = 0) : F z = 0 := by
  have hJ := Jn_sub cs χ c z
  have hy := Star_rf cs χ c hJ hz
  have hcl : rf M (Jn χ c z) z ∈ closure (tube M) := by
    rw [CLBOUND.closure_tube cs χ hM]
    intro j
    by_cases hj : j ∈ Kc χ c
    · by_cases hJ' : j ∈ Jn χ c z
      · have := al_rf_in cs χ c hJ hJ' z
        change 0 ≤ (al M j _).re
        rw [this, Complex.neg_re]; linarith [((mem_Jn cs χ c).1 hJ').2]
      · have := al_rf_out cs χ c hJ hj hJ' z
        change 0 ≤ (al M j _).re
        rw [this]; exact not_lt.1 fun h' => hJ' ((mem_Jn cs χ c).2 ⟨hj, h'⟩)
    · exact (Star_out cs χ c hy hj).le
  have h4 : al M k (rf M (Jn χ c z) z) = 0 := by
    by_cases hJ' : k ∈ Jn χ c z
    · rw [al_rf_in cs χ c hJ hJ', h0, neg_zero]
    · rw [al_rf_out cs χ c hJ hk hJ', h0]
  rw [← inv_rf cs χ c h3 hJ hz, cl_eq cs χ c h1 (E.bv k).2 h2 hy hcl]
  exact CLBOUND.wall_zero cs χ hM hω (E.bv k) (fun x hx hx0 => by rw [E.re k x hx, E.wall k x hx hx0, Complex.ofReal_zero]) _ hcl h4

theorem al_ne {z : B → ℂ} (hz : z ∈ tube M) (k : B) : al M k z ≠ 0 := fun h => by have := hz k; rw [show pr M (simpleRoot k) z = al M k z from rfl, h] at this; exact lt_irrefl _ this

/-- `p_k = (α_k, z)² u_k` -/
theorem ext_u (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) {k : B} (hk : k ∈ Kc χ c) :
    ∃ u : (B → ℂ) → ℂ, AnalyticOnNhd ℂ u (Star cs χ c) ∧ (∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, u (wC cs (cs.simple l) z) = u z) ∧ ∀ z ∈ tube M, p k z = al M k z ^ 2 * u z := by
  obtain ⟨F, h1, h2, h3⟩ := ext_k cs χ c E D hk
  obtain ⟨v, v1, v2⟩ := divide (isOpen_Star cs χ c) (al_self (M := M) k) h1 fun z hz h0 => ext_zero cs χ c hM hω E hk h1 h2 h3 hz h0
  have v3 : ∀ z ∈ Star cs χ c, v (wC cs (cs.simple k) z) = -v z := star_eqOn cs χ c (F := fun z => v (wC cs (cs.simple k) z)) (G := fun z => -v z) (fun z hz => (v1 _ (Star_sj cs χ c hk hz)).comp ((wC cs (cs.simple k)).analyticAt z)) (fun z hz => (v1 z hz).neg) fun z hz => by
      have hzS := tube_Star cs χ c hz
      have h4 := h3 k hk z hzS
      rw [v2 _ (Star_sj cs χ c hk hzS), v2 z hzS, show al M k (wC cs (cs.simple k) z) = -al M k z from pr_sj_self cs k z] at h4
      exact mul_left_cancel₀ (al_ne hz k) (by linear_combination -h4)
  obtain ⟨u, u1, u2⟩ := divide (isOpen_Star cs χ c) (al_self (M := M) k) v1 fun z hz h0 => by
    have h4 := v3 z hz
    rw [wC_simple, h0, mul_zero, zero_smul, sub_zero] at h4
    exact self_eq_neg.1 h4
  have u3 : ∀ z ∈ tube M, p k z = al M k z ^ 2 * u z := fun z hz => by
    have hzS := tube_Star cs χ c hz
    rw [← h2 z hz, v2 z hzS, u2 z hzS]; ring
  refine ⟨u, u1, fun l hl => star_eqOn cs χ c (F := fun z => u (wC cs (cs.simple l) z)) (fun z hz => (u1 _ (Star_sj cs χ c hl hz)).comp ((wC cs (cs.simple l)).analyticAt z)) u1 fun z hz => ?_, u3⟩
  have hzS := tube_Star cs χ c hz
  have h4 := h3 l hl z hzS
  have hzl := Star_sj cs χ c hl hzS
  rw [v2 _ hzl, u2 _ hzl, v2 z hzS, u2 z hzS] at h4
  have h5 : al M k (wC cs (cs.simple l) z) * al M k (wC cs (cs.simple l) z) = al M k z * al M k z := by
    by_cases h : k = l
    · subst h; rw [show al M k (wC cs (cs.simple k) z) = -al M k z from pr_sj_self cs k z]; ring
    · rw [al_sj cs χ c hl hk h]
  rw [← mul_assoc, ← mul_assoc, h5] at h4
  exact mul_left_cancel₀ (mul_ne_zero (al_ne hz k) (al_ne hz k)) h4

theorem log_neg {a : ℂ} {s : ℝ} (hs : s = 1 ∨ s = -1) (h : 0 < s * (-a).im) : Complex.log (-a) = Complex.log a + s * Real.pi * Complex.I := by
  rcases hs with rfl | rfl
  · have h1 : a.im < 0 := by simpa using h
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h1]; push_cast; ring
  · have h1 : 0 < a.im := by simpa using h
    rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1]; push_cast; ring

theorem sq_log_bound (a : ℂ) : ‖a ^ 2 * Complex.log a‖ ≤ ‖a‖ ^ 3 + ‖a‖ + Real.pi * ‖a‖ ^ 2 := by
  by_cases h0 : a = 0
  · subst h0; simp
  have ha : 0 < ‖a‖ := norm_pos_iff.2 h0
  have h1 : ‖Complex.log a‖ ≤ |Real.log ‖a‖| + Real.pi := by
    have h2 : Complex.log a = ((Real.log ‖a‖ : ℝ) : ℂ) + ((Complex.arg a : ℝ) : ℂ) * Complex.I := rfl
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add (by rw [Complex.norm_real, Real.norm_eq_abs]) ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact Complex.abs_arg_le_pi a
  have h3 : |Real.log ‖a‖| ≤ ‖a‖ + ‖a‖⁻¹ := by
    have h4 := Real.log_le_sub_one_of_pos ha
    have h5 := Real.log_le_sub_one_of_pos (inv_pos.2 ha)
    rw [Real.log_inv] at h5
    exact abs_le.2 ⟨by linarith, by linarith [inv_pos.2 ha]⟩
  rw [norm_mul, norm_pow]
  calc ‖a‖ ^ 2 * ‖Complex.log a‖ ≤ ‖a‖ ^ 2 * (‖a‖ + ‖a‖⁻¹ + Real.pi) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ‖a‖ ^ 3 + ‖a‖ + Real.pi * ‖a‖ ^ 2 := by field_simp

/-- **the normal form** -/
structure NF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (p : B → (B → ℂ) → ℂ) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) : Prop where
  ua : ∀ k ∈ Kc χ c, AnalyticOnNhd ℂ (u k) (Star cs χ c)
  ui : ∀ k ∈ Kc χ c, ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, u k (wC cs (cs.simple l) z) = u k z
  ha : ∀ i, i ∉ Kc χ c → AnalyticOnNhd ℂ (H i) (Star cs χ c)
  hi : ∀ i, i ∉ Kc χ c → ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, H i (wC cs (cs.simple l) z) = H i z
  pk : ∀ k ∈ Kc χ c, ∀ z ∈ tube M, p k z = pr M (simpleRoot k) z ^ 2 * u k z
  pi : ∀ i, i ∉ Kc χ c → ∀ z ∈ tube M, p i z = H i z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (pr M (simpleRoot k) z))

theorem ext_h (E : EB cs χ ω p q) (D : TD cs χ p d) {u : B → (B → ℂ) → ℂ} (hu : ∀ k ∈ Kc χ c, AnalyticOnNhd ℂ (u k) (Star cs χ c)) (hpu : ∀ k ∈ Kc χ c, ∀ z ∈ tube M, p k z = al M k z ^ 2 * u k z) (i : B) :
    ∃ F : (B → ℂ) → ℂ, AnalyticOnNhd ℂ F (Star cs χ c) ∧ (∀ z ∈ tube M, F z = p i z - ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z))) ∧ ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z := by
  have hlog : ∀ k, ∀ z, al M k z ∈ Complex.slitPlane → AnalyticAt ℂ (fun z => Complex.log (al M k z)) z := fun k z hz => ((al M k).analyticAt z).clog hz
  refine inv_ext cs χ c (fun z hz => ?_) (fun l hl s hs => ?_) fun z₀ hz₀ hz₀S => ?_
  · refine ((E.bv i).1 z hz).1.sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((E.bv k).1 z hz).1.mul (hlog k z (Or.inl (hz k)))))
  · choose F h1 h2 h3 using fun j => D.turn s hs l j
    refine ⟨fun z => F i z - ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (F k z * Complex.log (al M k z)), fun z hz => ?_, fun z hz hzD => ?_, fun z hz hzD => ?_⟩
    · obtain ⟨h4, h5⟩ := Dj_al cs hz
      refine (h1 i z hz).1.sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((h1 k z hz).1.mul (hlog k z ?_)))
      by_cases hkl : k = l
      · subst hkl; exact Or.inr fun h => by rw [h, mul_zero] at h5; exact lt_irrefl _ h5
      · exact Or.inl (h4 k hkl)
    · simp only [h2 _ z hz hzD]
    · have h4 : ∀ j, F j (wC cs (cs.simple l) z) = p j z + s * Complex.I * d l j * p l z := fun j => by
        rw [← wa_eq] at hzD ⊢; exact (h3 j z hz hzD).symm
      have h5 : al M l (wC cs (cs.simple l) z) = -al M l z := pr_sj_self cs l z
      have h6 := (Dj_al cs hzD).2
      rw [h5] at h6
      have h7 : ∀ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (F k (wC cs (cs.simple l) z) * Complex.log (al M k (wC cs (cs.simple l) z))) =
          ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z)) + if k = l then s * Complex.I * d l i * p l z else 0 := fun k hk => by
        rw [h4 k, D.col cs (((mem_Kc cs χ c).1 hl).trans ((mem_Kc cs χ c).1 hk).symm)]
        split_ifs with hkl
        · subst hkl
          rw [h5, log_neg hs h6]
          have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
          push_cast; field_simp; ring
        · rw [al_sj cs χ c hl hk hkl]; push_cast; ring
      simp only []
      rw [Finset.sum_congr rfl h7, Finset.sum_add_distrib, Finset.sum_ite_eq' (Kc χ c) l, ite_eq_left hl, h4 i]
      ring
  · refine bd_of_cont (fun z => ‖p i z‖ + ∑ k ∈ Kc χ c, |d k i / Real.pi| * (‖u k z‖ * (‖al M k z‖ ^ 3 + ‖al M k z‖ + Real.pi * ‖al M k z‖ ^ 2))) ?_ fun z hz => ?_
    · refine (((E.bv i).2 z₀ hz₀).norm.mono subset_closure).add (ContinuousAt.continuousWithinAt ?_)
      refine tendsto_finsetSum _ fun k hk => ?_
      have h1 := (hu k hk z₀ hz₀S).continuousAt.norm
      have h2 : Continuous fun z => ‖al M k z‖ ^ 3 + ‖al M k z‖ + Real.pi * ‖al M k z‖ ^ 2 := by fun_prop
      exact (h1.mul h2.continuousAt).const_mul _
    · refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hpu k hk z hz, show al M k z ^ 2 * u k z * Complex.log (al M k z) = u k z * (al M k z ^ 2 * Complex.log (al M k z)) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sq_log_bound _) (norm_nonneg _)) (abs_nonneg _)

theorem nf_ex (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (D : TD cs χ p d) : ∃ u H, NF cs χ c p d u H := by
  choose! u u1 u2 u3 using fun k (hk : k ∈ Kc χ c) => ext_u cs χ c hM hω E D hk
  choose H h1 h2 h3 using ext_h cs χ c E D u1 u3
  exact ⟨u, H, ⟨u1, u2, fun i _ => h1 i, fun i _ => h3 i, u3, fun i _ z hz => by rw [h2 i z hz]; exact (sub_add_cancel _ _).symm⟩⟩

end Nfm

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLHREAL (PR mem_PR EB TD simple_PR)

section Jac

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

theorem lin_sum (φ : (B → ℂ) →L[ℂ] ℂ) (v : B → ℂ) : φ v = ∑ m, φ (Pi.single m 1) * v m := by
  have h := LinearMap.pi_apply_eq_sum_univ φ.toLinearMap v
  have h1 : ∀ m : B, (fun j => if m = j then (1 : ℂ) else 0) = Pi.single m 1 := fun m => by funext j; simp [Pi.single_apply, eq_comm]
  simp only [h1] at h
  refine h.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [smul_eq_mul, mul_comm]; rfl

theorem inv_of_ker {L : (B → ℂ) →L[ℂ] (B → ℂ)} (h : ∀ v, L v = 0 → v = 0) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero L.toLinearMap).2 h
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv, by ext v; rfl⟩

/-- the reduced Jacobian matrix -/
noncomputable def Lm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (z : B → ℂ) : Matrix B B ℂ := Matrix.of fun j m =>
  if j ∈ Kc χ c then 2 * u j z * al M j (Pi.single m 1) + al M j z * fderiv ℂ (u j) z (Pi.single m 1)
  else fderiv ℂ (H j) z (Pi.single m 1) + ∑ k ∈ Kc χ c, ((d k j / Real.pi : ℝ) : ℂ) * (al M k z * u k z * al M k (Pi.single m 1))

/-- the triangular factor -/
noncomputable def Tm {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (z : B → ℂ) : Matrix B B ℂ := Matrix.of fun i j =>
  if i ∈ Kc χ c then (if i = j then al M i z else 0) else (if i = j then 1 else 0) + if j ∈ Kc χ c then ((d j i / Real.pi : ℝ) : ℂ) * (al M j z * Complex.log (al M j z)) else 0

theorem det_Tm (z : B → ℂ) : (Tm χ c d z).det = ∏ k ∈ Kc χ c, al M k z := by
  rw [Matrix.twoBlockTriangular_det' (Tm χ c d z) (fun i => χ.colour i = c) fun i hi j hj => by
    simp only [Tm, Matrix.of_apply, ite_eq_left ((mem_Kc cs χ c).2 hi)]; exact ite_eq_right (fun h : i = j => hj (h ▸ hi))]
  have h1 : (Tm χ c d z).toSquareBlockProp (fun i => χ.colour i = c) = Matrix.diagonal fun i => al M i.1 z := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.diagonal_apply]
    simp only [Tm, Matrix.of_apply, ite_eq_left ((mem_Kc cs χ c).2 i.2), Subtype.ext_iff]
  have h2 : (Tm χ c d z).toSquareBlockProp (fun i => ¬ χ.colour i = c) = 1 := by
    ext i j
    rw [Matrix.toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply]
    simp only [Tm, Matrix.of_apply, ite_eq_right fun h => i.2 ((mem_Kc cs χ c).1 h), ite_eq_right fun h => j.2 ((mem_Kc cs χ c).1 h), add_zero, Subtype.ext_iff]
  rw [h1, h2, Matrix.det_one, mul_one, Matrix.det_diagonal]
  exact (Finset.prod_subtype (Kc χ c) (fun _ => mem_Kc cs χ c) fun k => al M k z).symm

theorem nf_mat (N : NF cs χ c p d u H) {z : B → ℂ} (hz : z ∈ tube M) : CLSOL.Jm p z = Tm χ c d z * Lm χ c d u H z := by
  have hzS := tube_Star cs χ c hz
  have hal : ∀ k, HasFDerivAt (fun z => al M k z) (al M k) z := fun k => (al M k).hasFDerivAt
  have hK : ∀ k ∈ Kc χ c, HasFDerivAt (p k) (al M k z ^ 2 • fderiv ℂ (u k) z + u k z • ((2 * al M k z) • al M k)) z := fun k hk => by
    have h1 : HasFDerivAt (fun z => al M k z ^ 2 * u k z) (al M k z ^ 2 • fderiv ℂ (u k) z + u k z • ((2 * al M k z) • al M k)) z := by
      have h2 := (hal k).pow 2
      have h3 := h2.mul (N.ua k hk z hzS).differentiableAt.hasFDerivAt
      refine h3.congr_fderiv ?_
      ext v; simp
    exact h1.congr_of_eventuallyEq (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy; exact N.pk k hk y hy)
  ext i m
  rw [Matrix.mul_apply]
  simp only [CLSOL.Jm, Matrix.of_apply]
  by_cases hi : i ∈ Kc χ c
  · rw [(hK i hi).fderiv, Finset.sum_eq_single i (fun j _ hj => by simp [Tm, hi, hj.symm]) fun h => absurd (Finset.mem_univ i) h]
    simp only [Tm, Lm, Matrix.of_apply, ite_eq_left hi, ↓reduceIte]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  · have h1 : HasFDerivAt (fun z => H i z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) * (p k z * Complex.log (al M k z)))
        (fderiv ℂ (H i) z + ∑ k ∈ Kc χ c, ((d k i / Real.pi : ℝ) : ℂ) • (p k z • ((al M k z)⁻¹ • al M k) + Complex.log (al M k z) • (al M k z ^ 2 • fderiv ℂ (u k) z + u k z • ((2 * al M k z) • al M k)))) z :=
      (N.ha i hi z hzS).differentiableAt.hasFDerivAt.add (HasFDerivAt.fun_sum fun k hk => ((hK k hk).mul ((hal k).clog (Or.inl (hz k)))).const_mul _)
    have h2 := h1.congr_of_eventuallyEq (f₁ := p i) (by filter_upwards [(OBEDGE.isOpen_tube).mem_nhds hz] with y hy; exact N.pi i hi y hy)
    rw [h2.fderiv]
    have h3 : ∀ j, Tm χ c d z i j * Lm χ c d u H z j m = (if i = j then Lm χ c d u H z j m else 0) + if j ∈ Kc χ c then ((d j i / Real.pi : ℝ) : ℂ) * (al M j z * Complex.log (al M j z)) * Lm χ c d u H z j m else 0 := fun j => by
      simp only [Tm, Matrix.of_apply, ite_eq_right hi, add_mul, ite_mul, one_mul, zero_mul]
    simp only [h3]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Lm, Matrix.of_apply, ite_eq_right hi]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left hk]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [N.pk k hk z hz]
    have h4 : al M k z ≠ 0 := al_ne hz k
    change ((d k i / Real.pi : ℝ) : ℂ) * (al M k z ^ 2 * u k z * ((al M k z)⁻¹ * _) + _) = _
    field_simp
    ring

theorem prod_PR (F : (B →₀ ℝ) → ℂ) : (∏ u : Lbl cs, open Classical in if IsNonneg u.1 then F u.1 else 1) = ∏ b ∈ PR cs, F b := by
  classical
  have h := CLHREAL.sum_PR cs (X := Additive ℂ) (fun b => Additive.ofMul (F b))
  have h1 : Additive.ofMul (∏ u : Lbl cs, if IsNonneg u.1 then F u.1 else 1) = ∑ u : Lbl cs, if IsNonneg u.1 then Additive.ofMul (F u.1) else 0 := by
    rw [ofMul_prod]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> rfl
  have h2 : Additive.ofMul (∏ b ∈ PR cs, F b) = ∑ b ∈ PR cs, Additive.ofMul (F b) := ofMul_prod _ _
  refine Additive.ofMul.injective ?_
  rw [h2, ← h]
  convert h1

open Classical in
/-- the product of the positive roots that are not simple roots of the colour -/
noncomputable def Rp (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (z : B → ℂ) : ℂ := ∏ b ∈ PR cs \ (Kc χ c).image (fun k => simpleRoot k), pr M b z

theorem simple_inj : Function.Injective fun k : B => (simpleRoot k : B →₀ ℝ) := fun k l h => by
  have h1 : (simpleRoot k : B →₀ ℝ) k = simpleRoot l k := by rw [show (simpleRoot k : B →₀ ℝ) = simpleRoot l from h]
  rw [F16.Glue.simpleRoot_apply_self] at h1
  by_contra hlk
  unfold simpleRoot at h1; rw [Finsupp.single_apply, ite_eq_right (Ne.symm hlk)] at h1; norm_num at h1

theorem prodF_split (z : B → ℂ) : CLSOL.prodF cs z = (∏ k ∈ Kc χ c, al M k z) * Rp cs χ c z := by
  classical
  have h1 : CLSOL.prodF cs z = ∏ b ∈ PR cs, pr M b z := prod_PR cs fun b => pr M b z
  have h2 : (Kc χ c).image (fun k => (simpleRoot k : B →₀ ℝ)) ⊆ PR cs := fun b hb => by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hb; exact simple_PR cs k
  rw [h1, ← Finset.prod_sdiff h2, Finset.prod_image fun a _ b _ h => simple_inj h, mul_comm]
  unfold Rp
  congr!

theorem Rp_ne {z : B → ℂ} (hz : z ∈ Star cs χ c) : Rp cs χ c z ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.2 fun b hb h => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
  have h3 := (mem_Star cs χ c).1 hz b h1 fun k hk he => h2 (Finset.mem_image.2 ⟨k, hk, he.symm⟩)
  rw [h] at h3; exact lt_irrefl _ h3

theorem fd_an {f : (B → ℂ) → ℂ} {z : B → ℂ} (h : AnalyticAt ℂ f z) (v : B → ℂ) : AnalyticAt ℂ (fun z => fderiv ℂ f z v) z :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv

theorem jac (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) (N : NF cs χ c p d u H) {z : B → ℂ} (hz : z ∈ Star cs χ c) : (Lm χ c d u H z).det ≠ 0 := by
  obtain ⟨C, hC⟩ := CLSOL.det_const cs χ (OBEDGE.isOpen_tube) (OBEDGE.convex_tube) (OBEDGE.noMirror_tube cs) (p := p) fun i z hz => (E.bv i).1 z hz
  have h1 : ∀ z ∈ tube M, (Lm χ c d u H z).det = C * Rp cs χ c z := fun z hz => by
    have h2 := hC z hz
    rw [nf_mat cs χ c N hz, Matrix.det_mul, det_Tm, prodF_split cs χ c] at h2
    have h3 : (∏ k ∈ Kc χ c, al M k z) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => al_ne hz k
    exact mul_left_cancel₀ h3 (by linear_combination h2)
  have h2 : AnalyticOnNhd ℂ (fun z => (Lm χ c d u H z).det) (Star cs χ c) := fun z hz => by
    simp only [Matrix.det_apply]
    refine Finset.analyticAt_fun_sum _ fun τ _ => AnalyticAt.const_smul (Finset.analyticAt_fun_prod _ fun m _ => ?_)
    simp only [Lm, Matrix.of_apply]
    split_ifs with h
    · exact ((analyticAt_const.mul (N.ua _ h z hz)).mul analyticAt_const).add (((al M _).analyticAt z).mul (fd_an (N.ua _ h z hz) _))
    · exact (fd_an (N.ha _ h z hz) _).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((((al M k).analyticAt z).mul (N.ua k hk z hz)).mul analyticAt_const))
  have h3 : AnalyticOnNhd ℂ (fun z => C * Rp cs χ c z) (Star cs χ c) := fun z hz => analyticAt_const.mul (by
    classical exact Finset.analyticAt_fun_prod _ fun b _ => (pr M b).analyticAt z)
  have hC0 : C ≠ 0 := by
    rintro rfl
    obtain ⟨z₀, h0⟩ := tube_ne cs
    have h4 := hC z₀ h0
    rw [zero_mul] at h4
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h4
    have hda : DifferentiableAt ℂ (fun z i => p i z) z₀ := differentiableAt_pi.2 fun i => ((E.bv i).1 z₀ h0).1.differentiableAt
    obtain ⟨e, he⟩ := CLBOUND.frame_tube cs χ hM E.bv (fun F hF => ⟨fun i => F (cv (ω i)), CLBOUND.expand cs χ hM hω E.bv (E.edge cs hω) hF⟩) h0
    refine hv ((e : (B → ℂ) ≃ₗ[ℂ] (B → ℂ)).map_eq_zero_iff.1 ?_)
    change (e : (B → ℂ) →L[ℂ] (B → ℂ)) v = 0
    rw [he]
    funext i
    have h5 := congrFun hv0 i
    rw [fderiv_pi fun i => ((E.bv i).1 z₀ h0).1.differentiableAt]
    simp only [ContinuousLinearMap.pi_apply]
    rw [lin_sum]
    exact h5
  rw [star_eqOn cs χ c h2 h3 h1 z hz]
  exact mul_ne_zero hC0 (Rp_ne cs χ c hz)

end Jac

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self EB TD simple_PR)

section Phi

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the coordinates -/
noncomputable def Ph {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then al M j z * Complex.exp (1 / 2 * Complex.log (u j z)) else H j z - ∑ k ∈ Kc χ c, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (u k z))

/-- the points of the star at which all `u_k` have a positive real part -/
def Gd (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool) (u : B → (B → ℂ) → ℂ) : Set (B → ℂ) := {z | z ∈ Star cs χ c ∧ ∀ k ∈ Kc χ c, 0 < (u k z).re}

theorem ph_in {z : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : Ph χ c d u H z k = al M k z * Complex.exp (1 / 2 * Complex.log (u k z)) := ite_eq_left hk

theorem ph_out {z : B → ℂ} {i : B} (hi : i ∉ Kc χ c) : Ph χ c d u H z i = H i z - ∑ k ∈ Kc χ c, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (u k z)) := ite_eq_right hi

variable (N : NF cs χ c p d u H)

include N

theorem isOpen_Gd : IsOpen (Gd cs χ c u) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  filter_upwards [(isOpen_Star cs χ c).mem_nhds hz.1, (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => (Complex.continuous_re.continuousAt.comp (N.ua k hk z hz.1).continuousAt).eventually (lt_mem_nhds (hz.2 k hk))] with y h1 h2
  exact ⟨h1, h2⟩

theorem Gd_sj {k : B} (hk : k ∈ Kc χ c) {z : B → ℂ} (hz : z ∈ Gd cs χ c u) : wC cs (cs.simple k) z ∈ Gd cs χ c u :=
  ⟨Star_sj cs χ c hk hz.1, fun l hl => by rw [N.ui l hl k hk z hz.1]; exact hz.2 l hl⟩

theorem u_ne {z : B → ℂ} (hz : z ∈ Gd cs χ c u) {k : B} (hk : k ∈ Kc χ c) : u k z ≠ 0 := fun h => by have := hz.2 k hk; rw [h] at this; exact lt_irrefl _ this

theorem ph_an {z : B → ℂ} (hz : z ∈ Gd cs χ c u) : AnalyticAt ℂ (Ph χ c d u H) z := by
  have hl : ∀ k ∈ Kc χ c, AnalyticAt ℂ (fun z => Complex.log (u k z)) z := fun k hk => (N.ua k hk z hz.1).clog (Or.inl (hz.2 k hk))
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold Ph
  split_ifs with hj
  · exact ((al M j).analyticAt z).mul (analyticAt_const.mul (hl j hj)).cexp
  · exact (N.ha j hj z hz.1).sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((((al M k).analyticAt z).pow 2).mul (N.ua k hk z hz.1)).mul (hl k hk)))

theorem ph_sq {z : B → ℂ} (hz : z ∈ Gd cs χ c u) {k : B} (hk : k ∈ Kc χ c) : Ph χ c d u H z k ^ 2 = al M k z ^ 2 * u k z := by
  rw [ph_in cs χ c hk, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  rw [show ((2 : ℕ) : ℂ) * (1 / 2 * Complex.log (u k z)) = Complex.log (u k z) by push_cast; ring, Complex.exp_log (u_ne cs χ c N hz hk)]

theorem al_sq_sj {k l : B} (hk : k ∈ Kc χ c) (hl : l ∈ Kc χ c) (z : B → ℂ) : al M l (wC cs (cs.simple k) z) ^ 2 = al M l z ^ 2 := by
  by_cases h : l = k
  · subst h; rw [show al M l (wC cs (cs.simple l) z) = -al M l z from pr_sj_self cs l z]; ring
  · rw [al_sj cs χ c hk hl h]

theorem ph_sj {k : B} (hk : k ∈ Kc χ c) {z : B → ℂ} (hz : z ∈ Gd cs χ c u) : Ph χ c d u H (wC cs (cs.simple k) z) = Function.update (Ph χ c d u H z) k (-Ph χ c d u H z k) := by
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ph_in cs χ c hj, N.ui j hj k hk z hz.1]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, ph_in cs χ c hj, show al M j (wC cs (cs.simple j) z) = -al M j z from pr_sj_self cs j z]; ring
    · rw [Function.update_of_ne hjk, ph_in cs χ c hj, al_sj cs χ c hk hj hjk]
  · rw [Function.update_of_ne (fun h : j = k => hj (h ▸ hk)), ph_out cs χ c hj, ph_out cs χ c hj, N.hi j hj k hk z hz.1]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [al_sq_sj cs χ c N hk hl, N.ui l hl k hk z hz.1]

theorem ph_zero {z : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : Ph χ c d u H z k = 0 ↔ al M k z = 0 := by
  rw [ph_in cs χ c hk, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

theorem ph_log {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (hzt : z ∈ tube M) {k : B} (hk : k ∈ Kc χ c) : 2 * Complex.log (Ph χ c d u H z k) = 2 * Complex.log (al M k z) + Complex.log (u k z) := by
  have ha : al M k z ≠ 0 := al_ne hzt k
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hzt k : 0 < (al M k z).re))
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hz.2 k hk))
  have h3 : Ph χ c d u H z k = Complex.exp (Complex.log (al M k z) + 1 / 2 * Complex.log (u k z)) := by rw [ph_in cs χ c hk, Complex.exp_add, Complex.exp_log ha]
  have h4 : (Complex.log (al M k z) + 1 / 2 * Complex.log (u k z)).im = Complex.arg (al M k z) + Complex.arg (u k z) / 2 := by
    rw [Complex.add_im, Complex.log_im, show (1 / 2 : ℂ) * Complex.log (u k z) = ((1 / 2 : ℝ) : ℂ) * Complex.log (u k z) by push_cast; ring, Complex.im_ofReal_mul, Complex.log_im]; ring
  rw [abs_lt] at h1 h2
  rw [h3, Complex.log_exp (by rw [h4]; linarith [Real.pi_pos]) (by rw [h4]; linarith [Real.pi_pos])]
  ring

theorem ph_pi {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (hzt : z ∈ tube M) {i : B} (hi : i ∉ Kc χ c) :
    p i z = Ph χ c d u H z i + ∑ k ∈ Kc χ c, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (p k z * (2 * Complex.log (al M k z) + Complex.log (u k z))) := by
  rw [N.pi i hi z hzt, ph_out cs χ c hi, sub_add, ← Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [N.pk k hk z hzt]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp; ring

omit N in
theorem rf_real (J : Finset B) (x : B → ℝ) : ∃ y : B → ℝ, rf M J (re2c x) = re2c y := by
  refine ⟨x - ∑ k ∈ J, (2 * prR M (simpleRoot k) x) • (simpleRoot k : B → ℝ), ?_⟩
  rw [rf_apply]
  funext i
  simp only [re2c, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, al, cv]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pr_re2c]

omit N in
/-- an invariant holomorphic function on the star that is real on the chamber is real at all real points -/
theorem real_ext {F : (B → ℂ) → ℂ} (h1 : AnalyticOnNhd ℂ F (Star cs χ c)) (h3 : ∀ l ∈ Kc χ c, ∀ z ∈ Star cs χ c, F (wC cs (cs.simple l) z) = F z) (h : ∀ x ∈ oCh M, (F (re2c x)).im = 0)
    {x : B → ℝ} (hx : re2c x ∈ Star cs χ c) : (F (re2c x)).im = 0 := by
  set w : B → ℝ := ∑ l ∈ Kc χ c, (simpleRoot l : B → ℝ) with hw
  have hwc : re2c w = ∑ l ∈ Kc χ c, (1 : ℂ) • cv (simpleRoot l) := by
    funext i; simp [re2c, cv, hw, Finset.sum_apply]
  have h4 : ∀ t : ℝ, re2c (x + t • w) = re2c x + (t : ℂ) • re2c w := fun t => by funext i; simp [re2c]
  have h5 : Tendsto (fun t : ℝ => re2c (x + t • w)) (𝓝[>] 0) (𝓝 (re2c x)) := by
    simp only [h4]
    have h6 : Continuous fun t : ℝ => re2c x + (t : ℂ) • re2c w := by fun_prop
    have h7 := h6.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  have h6 : ∀ᶠ t : ℝ in 𝓝[>] 0, re2c (x + t • w) ∈ RK χ c := by
    refine (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_
    have h5 : ∀ t : ℝ, (al M k (re2c (x + t • w))).re = (al M k (re2c x)).re + t := fun t => by
      rw [h4, map_add, map_smul, hwc, al_sumK cs χ c hk (fun _ => 1)]; simp
    simp only [h5]
    by_cases h0 : (al M k (re2c x)).re = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h0, zero_add]; exact (Set.mem_Ioi.1 ht).ne'
    · have h6 : Continuous fun t : ℝ => (al M k (re2c x)).re + t := by fun_prop
      exact mem_nhdsWithin_of_mem_nhds (h6.continuousAt.eventually_ne (by simpa using h0))
  have h7 : ∀ᶠ t : ℝ in 𝓝[>] 0, (F (re2c (x + t • w))).im = 0 := by
    filter_upwards [h6, h5.eventually ((isOpen_Star cs χ c).mem_nhds hx)] with t ht htS
    obtain ⟨y, hy⟩ := rf_real (M := M) (Jn χ c (re2c (x + t • w))) (x + t • w)
    have h8 := rf_tube cs χ c htS ht
    rw [← inv_rf cs χ c h3 (Jn_sub cs χ c (re2c (x + t • w))) htS, hy]
    rw [hy] at h8
    exact h y (re2c_tube.1 h8)
  have h8 : Tendsto (fun t : ℝ => (F (re2c (x + t • w))).im) (𝓝[>] 0) (𝓝 (F (re2c x)).im) := (Complex.continuous_im.continuousAt.comp (h1 _ hx).continuousAt).tendsto.comp h5
  exact tendsto_nhds_unique (h8.congr' h7) tendsto_const_nhds

theorem u_chamber (E : EB cs χ ω p q) {k : B} (hk : k ∈ Kc χ c) {x : B → ℝ} (hx : x ∈ oCh M) : ∃ r : ℝ, 0 < r ∧ u k (re2c x) = r := by
  have h1 := N.pk k hk (re2c x) (re2c_tube.2 hx)
  have hx' : x ∈ cCh M := fun j => (hx j).le
  rw [E.re k x hx', pr_re2c] at h1
  have h2 := hx k
  refine ⟨q k x / prR M (simpleRoot k) x ^ 2, div_pos (E.pos k x hx' h2.ne') (by positivity), ?_⟩
  have h3 : ((prR M (simpleRoot k) x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  push_cast
  rw [h1]; field_simp

theorem u_real (E : EB cs χ ω p q) {k : B} (hk : k ∈ Kc χ c) {x : B → ℝ} (hx : re2c x ∈ Star cs χ c) : (u k (re2c x)).im = 0 :=
  real_ext cs χ c (N.ua k hk) (fun l hl => N.ui k hk l hl) (fun y hy => by obtain ⟨r, _, h⟩ := u_chamber cs χ c N E hk hy; rw [h, Complex.ofReal_im]) hx

theorem h_real (E : EB cs χ ω p q) {i : B} (hi : i ∉ Kc χ c) {x : B → ℝ} (hx : re2c x ∈ Star cs χ c) : (H i (re2c x)).im = 0 := by
  refine real_ext cs χ c (N.ha i hi) (fun l hl => N.hi i hi l hl) (fun y hy => ?_) hx
  have h1 := N.pi i hi (re2c y) (re2c_tube.2 hy)
  have hy' : y ∈ cCh M := fun j => (hy j).le
  have h2 : H i (re2c y) = ((q i y - ∑ k ∈ Kc χ c, d k i / Real.pi * (q k y * Real.log (prR M (simpleRoot k) y)) : ℝ) : ℂ) := by
    rw [E.re i y hy'] at h1
    push_cast
    rw [h1, eq_sub_iff_add_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [E.re k y hy', pr_re2c, Complex.ofReal_log (hy k).le]; push_cast; ring
  rw [h2, Complex.ofReal_im]

/-- at a point of the open face `u_k > 0` -/
theorem face_Gd (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : re2c x₀ ∈ Gd cs χ c u := by
  have hS := Face_Star cs χ c hx
  refine ⟨hS, fun k hk => ?_⟩
  have h0 : u k (re2c x₀) ≠ 0 := fun h => by
    refine jac cs χ c hM hω E N hS (Matrix.det_eq_zero_of_row_eq_zero k fun m => ?_)
    simp only [Lm, Matrix.of_apply, ite_eq_left hk]
    rw [h, Face_al cs χ c hx hk]; ring
  have h1 : 0 ≤ (u k (re2c x₀)).re := by
    have h2 : x₀ ∈ closure (oCh M) := by
      obtain ⟨φ, hφ⟩ := ex_model cs
      rw [closure_oCh cs hφ hM hω χ]; exact hx.1
    haveI : (𝓝[oCh M] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
    have h3 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
    have h4 : Tendsto (fun x => (u k (re2c x)).re) (𝓝[oCh M] x₀) (𝓝 (u k (re2c x₀)).re) :=
      ((Complex.continuous_re.continuousAt.comp (N.ua k hk _ hS).continuousAt).tendsto.comp h3.continuousAt).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h4 ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨r, hr, h⟩ := u_chamber cs χ c N E hk hy
    rw [h, Complex.ofReal_re]; exact hr.le
  exact lt_of_le_of_ne h1 fun h => h0 (Complex.ext h.symm (u_real cs χ c N E hk hS))

/-- at a point of the open face the derivative of `Φ` is invertible -/
theorem ph_inv (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (E : EB cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : (fderiv ℂ (Ph χ c d u H) (re2c x₀)).IsInvertible := by
  have hG := face_Gd cs χ c N hM hω E hx
  have hda : ∀ j, DifferentiableAt ℂ (fun z => Ph χ c d u H z j) (re2c x₀) := fun j => (analyticAt_pi_iff.1 (ph_an cs χ c N hG) j).differentiableAt
  have hal : ∀ k, HasFDerivAt (fun z => al M k z) (al M k) (re2c x₀) := fun k => (al M k).hasFDerivAt
  refine inv_of_ker fun v hv => ?_
  have hv' : ∀ j, fderiv ℂ (fun z => Ph χ c d u H z j) (re2c x₀) v = 0 := fun j => by
    have h1 := congrFun hv j
    rw [show Ph χ c d u H = fun z j => Ph χ c d u H z j from rfl, fderiv_pi hda] at h1
    exact h1
  have hk0 : ∀ k ∈ Kc χ c, al M k v = 0 := fun k hk => by
    have h1 := hv' k
    simp only [ph_in cs χ c hk] at h1
    have h2 : DifferentiableAt ℂ (fun z => Complex.exp (1 / 2 * Complex.log (u k z))) (re2c x₀) := (analyticAt_const.mul ((N.ua k hk _ hG.1).clog (Or.inl (hG.2 k hk)))).cexp.differentiableAt
    rw [((hal k).fun_mul h2.hasFDerivAt).fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul, Face_al cs χ c hx hk, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Complex.exp_ne_zero _)
  have hi0 : ∀ i, i ∉ Kc χ c → fderiv ℂ (H i) (re2c x₀) v = 0 := fun i hi => by
    have h1 := hv' i
    simp only [ph_out cs χ c hi] at h1
    have h2 : ∀ k ∈ Kc χ c, HasFDerivAt (fun z => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (al M k z ^ 2 * u k z * Complex.log (u k z))) (0 : (B → ℂ) →L[ℂ] ℂ) (re2c x₀) := fun k hk => by
      have h3 : DifferentiableAt ℂ (fun z => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (al M k z * (u k z * Complex.log (u k z)))) (re2c x₀) :=
        (analyticAt_const.mul (((al M k).analyticAt _).mul ((N.ua k hk _ hG.1).mul ((N.ua k hk _ hG.1).clog (Or.inl (hG.2 k hk)))))).differentiableAt
      have h4 := (hal k).mul h3.hasFDerivAt
      have h5 := h4.congr_fderiv (g' := (0 : (B → ℂ) →L[ℂ] ℂ)) (by ext v; simp [Face_al cs χ c hx hk])
      exact h5.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    have h3 := (N.ha i hi _ hG.1).differentiableAt.hasFDerivAt.sub (HasFDerivAt.fun_sum h2)
    rw [Finset.sum_const_zero, sub_zero] at h3
    rw [← h3.fderiv]; exact h1
  by_contra hne
  refine jac cs χ c hM hω E N hG.1 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hne, ?_⟩)
  funext j
  change ∑ m, Lm χ c d u H (re2c x₀) j m * v m = 0
  by_cases hj : j ∈ Kc χ c
  · have h1 := hk0 j hj
    rw [lin_sum] at h1
    simp only [Lm, Matrix.of_apply, ite_eq_left hj, Face_al cs χ c hx hj, zero_mul, add_zero, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, h1, mul_zero, mul_zero]
  · have h1 := hi0 j hj
    rw [lin_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Lm, Matrix.of_apply, ite_eq_right hj]
    rw [Finset.sum_eq_zero fun k hk => by rw [Face_al cs χ c hx hk]; ring, add_zero]

end Phi

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self EB TD simple_PR)

section Frm

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- a function that is holomorphic at a regular point and a solution on a dense set is a solution -/
theorem sol_dense {f : (B → ℂ) → ℂ} {z₁ : B → ℂ} (hf : AnalyticAt ℂ f z₁) (hr : ∀ b ∈ PR cs, pr M b z₁ ≠ 0) {S : Set (B → ℂ)} (hS : ∀ z, (𝓝[S] z).NeBot) (h : ∀ᶠ z in 𝓝 z₁, z ∈ S → IsSol cs χ f z) : IsSol cs χ f z₁ := by
  rw [CLHREAL.isSol_iff]
  refine ⟨hf, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 z₁, ∀ b ∈ PR cs, pr M b z ≠ 0 := (Filter.eventually_all_finset (PR cs)).2 fun b hb => (pr M b).continuous.continuousAt.eventually_ne (hr b hb)
  filter_upwards [h1, hf.eventually_analyticAt, h.eventually_nhds] with z h2 h3 h4
  haveI := hS z
  have h5 : ∀ᶠ z' in 𝓝[S] z, (∀ ξ η, fderiv ℂ (fun w => fderiv ℂ f w η) z' ξ = ∑ b ∈ PR cs, pr M b ξ * pr M b η / pr M b z' * fderiv ℂ f z' (cv b)) ∧ fderiv ℂ f z' z' = (((χ.order : ℂ) + 2) / 2) * f z' := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds h4, self_mem_nhdsWithin] with z' h6 h7
    exact ((CLHREAL.isSol_iff cs χ).1 (h6 h7)).2.self_of_nhds
  have hfd : AnalyticAt ℂ (fderiv ℂ f) z := h3.fderiv
  constructor
  · intro ξ η
    have a1 : AnalyticAt ℂ (fun w => fderiv ℂ f w η) z := ((ContinuousLinearMap.apply ℂ ℂ η).analyticAt _).comp hfd
    have a2 : ContinuousAt (fun z' => fderiv ℂ (fun w => fderiv ℂ f w η) z' ξ) z := a1.fderiv.continuousAt.clm_apply continuousAt_const
    have a3 : ContinuousAt (fun z' => ∑ b ∈ PR cs, pr M b ξ * pr M b η / pr M b z' * fderiv ℂ f z' (cv b)) z :=
      tendsto_finsetSum _ fun b hb => ((continuousAt_const.div (pr M b).continuous.continuousAt (h2 b hb)).mul (hfd.continuousAt.clm_apply continuousAt_const))
    exact tendsto_nhds_unique_of_eventuallyEq (a2.tendsto.mono_left nhdsWithin_le_nhds) (a3.tendsto.mono_left nhdsWithin_le_nhds) (h5.mono fun z' h => h.1 ξ η)
  · have a2 : ContinuousAt (fun z' => fderiv ℂ f z' z') z := hfd.continuousAt.clm_apply continuousAt_id
    have a3 : ContinuousAt (fun z' => (((χ.order : ℂ) + 2) / 2) * f z') z := (analyticAt_const.mul h3).continuousAt
    exact tendsto_nhds_unique_of_eventuallyEq (a2.tendsto.mono_left nhdsWithin_le_nhds) (a3.tendsto.mono_left nhdsWithin_le_nhds) (h5.mono fun z' h => h.2)

/-- a continuous logarithm of 1 is locally constant -/
theorem log_const {E : Type*} [TopologicalSpace E] {L : E → ℂ} {z : E} (hL : ContinuousAt L z) (h : ∀ᶠ w in 𝓝 z, Complex.exp (L w) = 1) : ∀ᶠ w in 𝓝 z, L w = L z := by
  have h1 : ∀ᶠ w in 𝓝 z, ‖L w - L z‖ < 2 * Real.pi := by
    have h2 : ContinuousAt (fun w => ‖L w - L z‖) z := (hL.sub continuousAt_const).norm
    have h3 : ‖L z - L z‖ < 2 * Real.pi := by rw [sub_self, norm_zero]; exact Real.two_pi_pos
    exact h2.eventually_lt continuousAt_const h3
  filter_upwards [h, h1] with w h2 h3
  have h4 : Complex.exp (L w - L z) = 1 := by rw [Complex.exp_sub, h2, h.self_of_nhds, div_one]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h4
  have h5 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [hn, norm_mul, h5, Complex.norm_intCast] at h3
  have h6 : |(n : ℝ)| < 1 := by
    by_contra h7
    have := mul_le_mul_of_nonneg_right (not_lt.1 h7) Real.two_pi_pos.le
    linarith
  have h7 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.1 this
  rw [h7] at hn
  simpa [sub_eq_zero] using hn

/-- the frame with the logarithms `t_k` of `Φ_k²` at the point -/
noncomputable def Fg {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (u H : B → (B → ℂ) → ℂ) (t : B → ℂ) (z : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then Ph χ c d u H z j ^ 2 else Ph χ c d u H z j + ∑ k ∈ Kc χ c, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ c d u H z k ^ 2 * (t k + Complex.log (Ph χ c d u H z k ^ 2 / Complex.exp (t k))))

theorem fg_in {t z : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : Fg χ c d u H t z k = Ph χ c d u H z k ^ 2 := ite_eq_left hk

theorem fg_out {t z : B → ℂ} {i : B} (hi : i ∉ Kc χ c) : Fg χ c d u H t z i = Ph χ c d u H z i + ∑ k ∈ Kc χ c, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ c d u H z k ^ 2 * (t k + Complex.log (Ph χ c d u H z k ^ 2 / Complex.exp (t k)))) := ite_eq_right hi

variable (N : NF cs χ c p d u H)

include N

/-- `Φ_k²` near the point is in the right half plane, relative to its value at the point -/
theorem ph_near {t z₁ : B → ℂ} (hz : z₁ ∈ Gd cs χ c u) (ht : ∀ k ∈ Kc χ c, Ph χ c d u H z₁ k ^ 2 = Complex.exp (t k)) : ∀ᶠ z in 𝓝 z₁, z ∈ Gd cs χ c u ∧ ∀ k ∈ Kc χ c, Ph χ c d u H z k ^ 2 / Complex.exp (t k) ∈ Complex.slitPlane := by
  refine Filter.Eventually.and ((isOpen_Gd cs χ c N).mem_nhds hz) ((Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_)
  have h1 : ContinuousAt (fun z => Ph χ c d u H z k ^ 2 / Complex.exp (t k)) z₁ := (((analyticAt_pi_iff.1 (ph_an cs χ c N hz) k).pow 2).continuousAt).div_const _
  refine h1.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
  show Ph χ c d u H z₁ k ^ 2 / Complex.exp (t k) ∈ Complex.slitPlane
  rw [ht k hk, div_self (Complex.exp_ne_zero _)]; exact Complex.one_mem_slitPlane

theorem fg_an {t z : B → ℂ} (hz : z ∈ Gd cs χ c u) (h : ∀ k ∈ Kc χ c, Ph χ c d u H z k ^ 2 / Complex.exp (t k) ∈ Complex.slitPlane) : AnalyticAt ℂ (Fg χ c d u H t) z := by
  have hp := analyticAt_pi_iff.1 (ph_an cs χ c N hz)
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold Fg
  split_ifs with hj
  · exact (hp j).pow 2
  · exact (hp j).add (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul (((hp k).pow 2).mul (analyticAt_const.add ((((hp k).pow 2).div analyticAt_const (Complex.exp_ne_zero _)).clog (h k hk)))))

/-- **the functions `g_j` are solutions** -/
theorem fg_sol (E : EB cs χ ω p q) {t z₁ : B → ℂ} (hz : z₁ ∈ Gd cs χ c u) (ht : ∀ k ∈ Kc χ c, Ph χ c d u H z₁ k ^ 2 = Complex.exp (t k)) (j : B) : IsSol cs χ (fun z => Fg χ c d u H t z j) z₁ := by
  have hne : ∀ k ∈ Kc χ c, al M k z₁ ≠ 0 := fun k hk h => by
    have h1 := ht k hk
    rw [(ph_zero cs χ c N hk).2 h] at h1
    exact Complex.exp_ne_zero _ (by rw [← h1]; ring)
  have hreg : ∀ b ∈ PR cs, pr M b z₁ ≠ 0 := fun b hb => by
    by_cases h : ∃ k ∈ Kc χ c, b = simpleRoot k
    · obtain ⟨k, hk, rfl⟩ := h; exact hne k hk
    · push_neg at h
      intro h0
      have := (mem_Star cs χ c).1 hz.1 b hb h
      rw [h0] at this; exact lt_irrefl _ this
  have hN := ph_near cs χ c N hz ht
  have hNe : ∀ᶠ z in 𝓝 z₁, ∀ k ∈ Kc χ c, al M k z ≠ 0 := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => (al M k).continuous.continuousAt.eventually_ne (hne k hk)
  refine sol_dense cs χ (analyticAt_pi_iff.1 (fg_an cs χ c N hz hN.self_of_nhds.2) j) hreg (S := RK χ c) (RK_neBot cs χ c) ?_
  filter_upwards [hN.eventually_nhds, hNe] with z hzN hzne hzR
  have hzG : z ∈ Gd cs χ c u := hzN.self_of_nhds.1
  set J := Jn χ c z with hJ
  have hJK : J ⊆ Kc χ c := Jn_sub cs χ c z
  obtain ⟨g, -, hg⟩ := rf_mem cs χ c hJK
  have hzt : rf M J z ∈ tube M := rf_tube cs χ c hzG.1 hzR
  have hwt : ∀ᶠ w in 𝓝 z, rf M J w ∈ tube M := (rf M J).continuous.continuousAt.eventually ((isOpen_tube).mem_nhds hzt)
  have hps : ∀ i, IsSol cs χ (fun w => p i (rf M J w)) z := fun i => by
    have h1 := CLHREAL.sol_act cs χ g (f := p i) (z₀ := z) (by rw [← hg]; exact (E.bv i).1 _ hzt)
    simpa only [hg] using h1
  have hGr : ∀ {w}, w ∈ Gd cs χ c u → rf M J w ∈ Gd cs χ c u := fun {w} hw => rf_ind cs χ c (P := fun w => w ∈ Gd cs χ c u) (fun k hk z hz => Gd_sj cs χ c N hk hz) hJK w hw
  have hur : ∀ k ∈ Kc χ c, ∀ w ∈ Star cs χ c, u k (rf M J w) = u k w := fun k hk w hw => inv_rf cs χ c (N.ui k hk) hJK hw
  have hasq : ∀ k ∈ Kc χ c, ∀ w, al M k (rf M J w) ^ 2 = al M k w ^ 2 := fun k hk w => by
    by_cases h : k ∈ J
    · rw [al_rf_in cs χ c hJK h]; ring
    · rw [al_rf_out cs χ c hJK hk h]
  have hpk : ∀ k ∈ Kc χ c, ∀ᶠ w in 𝓝 z, Ph χ c d u H w k ^ 2 = p k (rf M J w) := fun k hk => by
    filter_upwards [hwt, hzN] with w h1 h2
    rw [ph_sq cs χ c N h2.1 hk, N.pk k hk _ h1, hur k hk w h2.1.1]
    show _ = al M k (rf M J w) ^ 2 * _
    rw [hasq k hk]
  by_cases hj : j ∈ Kc χ c
  · refine CLSOL.isSol_congr cs χ ?_ (hps j)
    filter_upwards [hpk j hj] with w h1
    rw [fg_in cs χ c hj, h1]
  ·
    let L : B → (B → ℂ) → ℂ := fun k w => t k + Complex.log (Ph χ c d u H w k ^ 2 / Complex.exp (t k)) - (2 * Complex.log (al M k (rf M J w)) + Complex.log (u k w))
    have hL : ∀ k ∈ Kc χ c, ∀ᶠ w in 𝓝 z, L k w = L k z := fun k hk => by
      refine log_const ?_ ?_
      · have a1 : ContinuousAt (fun w => Complex.log (Ph χ c d u H w k ^ 2 / Complex.exp (t k))) z :=
          ((((analyticAt_pi_iff.1 (ph_an cs χ c N hzG) k).pow 2).div analyticAt_const (Complex.exp_ne_zero _)).clog (hzN.self_of_nhds.2 k hk)).continuousAt
        have a2 : ContinuousAt (fun w => Complex.log (al M k (rf M J w))) z :=
          (((al M k).analyticAt _).comp ((rf M J).analyticAt z)).clog (Or.inl (hzt k)) |>.continuousAt
        have a3 : ContinuousAt (fun w => Complex.log (u k w)) z := ((N.ua k hk z hzG.1).clog (Or.inl (hzG.2 k hk))).continuousAt
        exact (continuousAt_const.add a1).sub ((continuousAt_const.mul a2).add a3)
      · filter_upwards [hwt, hzN, hNe.self_of_nhds |> fun _ => (al M k).continuous.continuousAt.eventually_ne (hzne k hk)] with w h1 h2 h3
        have h4 : al M k (rf M J w) ≠ 0 := al_ne h1 k
        have h5 := u_ne cs χ c N h2.1 hk
        have h6 : Ph χ c d u H w k ^ 2 ≠ 0 := by rw [ph_sq cs χ c N h2.1 hk]; exact mul_ne_zero (pow_ne_zero _ h3) h5
        have h7 : Complex.exp (2 * Complex.log (al M k (rf M J w))) = al M k (rf M J w) ^ 2 := by
          rw [show (2 : ℂ) * Complex.log (al M k (rf M J w)) = ((2 : ℕ) : ℂ) * Complex.log (al M k (rf M J w)) by norm_num, Complex.exp_nat_mul, Complex.exp_log h4]
        show Complex.exp (t k + Complex.log (Ph χ c d u H w k ^ 2 / Complex.exp (t k)) - (2 * Complex.log (al M k (rf M J w)) + Complex.log (u k w))) = 1
        rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log (div_ne_zero h6 (Complex.exp_ne_zero _)), Complex.exp_log h5, mul_div_cancel₀ _ (Complex.exp_ne_zero _), h7, hasq k hk, ph_sq cs χ c N h2.1 hk]
        exact div_self (mul_ne_zero (pow_ne_zero _ h3) h5)
    have hpi : ∀ᶠ w in 𝓝 z, p j (rf M J w) + 1 * ∑ k ∈ Kc χ c, (((d k j / (2 * Real.pi) : ℝ) : ℂ) * L k z) * p k (rf M J w) = Fg χ c d u H t w j := by
      filter_upwards [hwt, hzN, (Filter.eventually_all_finset (Kc χ c)).2 hL, (Filter.eventually_all_finset (Kc χ c)).2 hpk] with w h1 h2 h3 h4
      rw [fg_out cs χ c hj, ph_pi cs χ c N (hGr h2.1) h1 hj]
      have h5 : Ph χ c d u H (rf M J w) j = Ph χ c d u H w j := by
        rw [ph_out cs χ c hj, ph_out cs χ c hj, inv_rf cs χ c (N.hi j hj) hJK h2.1.1]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hasq k hk, hur k hk w h2.1.1]
      rw [h5, one_mul, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← h3 k hk, h4 k hk, hur k hk w h2.1.1]
      show _ + _ * (t k + Complex.log (Ph χ c d u H w k ^ 2 / Complex.exp (t k)) - (2 * Complex.log (al M k (rf M J w)) + Complex.log (u k w))) * _ = _
      rw [h4 k hk]; ring
    refine CLSOL.isSol_congr cs χ (hpi.mono fun w h => ?_) (CLSOL.isSol_lin cs χ (hps j) (CLHREAL.sol_sum cs χ (Kc χ c) hps fun k => ((d k j / (2 * Real.pi) : ℝ) : ℂ) * L k z) 1 1).1
    show 1 * p j (rf M J w) + 1 * _ = _
    rw [one_mul]; exact h

end Frm

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLORTH (IsEdgeBasis PP)

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self EB TD simple_PR)

/-- the small terms -/
theorem exp_small (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ m : ℝ, ∀ τ : ℂ, τ.re < m → |τ.im| < A → ‖Complex.exp (1 / 2 * τ)‖ < ε ∧ ‖Complex.exp τ * τ‖ < ε ∧ Real.exp τ.re < ε := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (1 / 2 * x)) atBot (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2))
  have h2 : Tendsto (fun x : ℝ => (-x) ^ 1 * Real.exp (-(-x))) atBot (𝓝 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_neg_atBot_atTop
  have h3 : Tendsto (fun x : ℝ => (-x) ^ 1 * Real.exp (-(-x)) + A * Real.exp x) atBot (𝓝 0) := by
    have := h2.add (Real.tendsto_exp_atBot.const_mul A)
    simpa using this
  have h4 := ((h1.eventually (gt_mem_nhds hε)).and ((h3.eventually (gt_mem_nhds hε)).and ((Real.tendsto_exp_atBot.eventually (gt_mem_nhds hε)).and (eventually_lt_atBot (0 : ℝ)))))
  obtain ⟨m, hm⟩ := eventually_atBot.1 h4
  refine ⟨m, fun τ h5 h6 => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hm τ.re h5.le
  refine ⟨?_, ?_, a3⟩
  · rw [Complex.norm_exp, show (1 / 2 : ℂ) * τ = ((1 / 2 : ℝ) : ℂ) * τ by push_cast; ring, Complex.re_ofReal_mul]; exact a1
  · rw [norm_mul, Complex.norm_exp]
    refine lt_of_le_of_lt ?_ a2
    have h7 := Complex.norm_le_abs_re_add_abs_im τ
    rw [abs_of_neg a4] at h7
    have h8 := Real.exp_pos τ.re
    rw [neg_neg, pow_one]
    nlinarith

section Lift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

/-- the turn of the parameter by `2πi` at the node `k` -/
noncomputable def sh {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (k : B) (t : B → ℂ) : B → ℂ := fun j =>
  if j = k then t k + 2 * Real.pi * Complex.I else if χ.colour j = c then t j else t j + Complex.I * d k j * Complex.exp (t k)

/-- the value of the coordinates `Φ` for the parameter `t` -/
noncomputable def ps {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (d : B → B → ℝ) (t : B → ℂ) : B → ℂ := fun j =>
  if j ∈ Kc χ c then Complex.exp (1 / 2 * t j) else t j - ∑ k ∈ Kc χ c, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k)

theorem ps_in {t : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : ps χ c d t k = Complex.exp (1 / 2 * t k) := ite_eq_left hk

theorem ps_out {t : B → ℂ} {i : B} (hi : i ∉ Kc χ c) : ps χ c d t i = t i - ∑ k ∈ Kc χ c, ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k) := ite_eq_right hi

theorem ps_sq {t : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : ps χ c d t k ^ 2 = Complex.exp (t k) := by
  rw [ps_in cs χ c hk, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem ps_an (t : B → ℂ) : AnalyticAt ℂ (ps χ c d) t := by
  have hp : ∀ j : B, AnalyticAt ℂ (fun t : B → ℂ => t j) t := fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j).analyticAt t
  refine analyticAt_pi_iff.2 fun j => ?_
  unfold ps
  split_ifs with hj
  · exact (analyticAt_const.mul (hp j)).cexp
  · exact (hp j).sub (Finset.analyticAt_fun_sum _ fun k hk => analyticAt_const.mul ((hp k).cexp.mul (hp k)))

theorem ps_sh {t : B → ℂ} {k : B} (hk : k ∈ Kc χ c) : ps χ c d (sh χ c d k t) = Function.update (ps χ c d t) k (-ps χ c d t k) := by
  have h1 : ∀ l ∈ Kc χ c, l ≠ k → sh χ c d k t l = t l := fun l hl hlk => by
    unfold sh; rw [ite_eq_right hlk, ite_eq_left ((mem_Kc cs χ c).1 hl)]
  have h2 : sh χ c d k t k = t k + 2 * Real.pi * Complex.I := by unfold sh; rw [ite_eq_left rfl]
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ps_in cs χ c hj]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self, ps_in cs χ c hj, h2, show (1 / 2 : ℂ) * (t j + 2 * Real.pi * Complex.I) = 1 / 2 * t j + Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · rw [Function.update_of_ne hjk, ps_in cs χ c hj, h1 j hj hjk]
  · have hjk : j ≠ k := fun h => hj (h ▸ hk)
    have h3 : sh χ c d k t j = t j + Complex.I * d k j * Complex.exp (t k) := by
      unfold sh; rw [ite_eq_right hjk, ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)]
    rw [Function.update_of_ne hjk, ps_out cs χ c hj, ps_out cs χ c hj, h3]
    rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ (fun k => ((d k j / (2 * Real.pi) : ℝ) : ℂ) * (Complex.exp (t k) * t k)) hk, h2, Complex.exp_add, Complex.exp_two_pi_mul_I]
    rw [Finset.sum_congr rfl fun l hl => by rw [h1 l (Finset.mem_of_mem_erase hl) (Finset.ne_of_mem_erase hl)]]
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp; ring

theorem isOpen_JD (v : B → ℝ) (m A δ : ℝ) : IsOpen (JDom χ c v m A δ) := by
  have : JDom χ c v m A δ = ⋂ j, {t : B → ℂ | if χ.colour j = c then (t j).re < m ∧ |(t j).im| < A else ‖t j - v j‖ < δ} := by ext t; simp [JDom]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  have h0 : Continuous fun t : B → ℂ => t j := continuous_apply j
  by_cases hj : χ.colour j = c
  · simp only [hj, ite_true]
    exact (isOpen_lt (Complex.continuous_re.comp h0) continuous_const).inter (isOpen_lt (Complex.continuous_im.comp h0).abs continuous_const)
  · simp only [hj, ite_false]
    exact isOpen_lt (h0.sub continuous_const).norm continuous_const

/-- `Φ(z) = ψ(t')` gives the values `V(t')`, for `t'` near `t` -/
theorem fg_ps {t t' z : B → ℂ} (h : Ph χ c d u H z = ps χ c d t') (hn : ∀ k ∈ Kc χ c, |(t' k - t k).im| < Real.pi) : Fg χ c d u H t z = Vt χ c t' := by
  funext j
  have h1 : ∀ k ∈ Kc χ c, Complex.log (Complex.exp (t' k) / Complex.exp (t k)) = t' k - t k := fun k hk => by
    have h2 := abs_lt.1 (hn k hk)
    rw [← Complex.exp_sub, Complex.log_exp h2.1 h2.2.le]
  by_cases hj : j ∈ Kc χ c
  · rw [fg_in cs χ c hj, h, ps_sq cs χ c hj]; exact (ite_eq_left ((mem_Kc cs χ c).1 hj)).symm
  · rw [fg_out cs χ c hj, h, ps_out cs χ c hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
    · exact (ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)).symm
    · rw [ps_sq cs χ c hk, h1 k hk]; ring

/-- the derivative of the values is one to one -/
theorem vc_ker {t v : B → ℂ} : DifferentiableAt ℂ (Vt χ c) t ∧ (fderiv ℂ (Vt χ c) t v = 0 → v = 0) := by
  have hp : ∀ j : B, HasFDerivAt (fun t : B → ℂ => t j) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) t := fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j).hasFDerivAt
  have h1 : ∀ j, HasFDerivAt (fun t => Vt χ c t j) ((if χ.colour j = c then Complex.exp (t j) else 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) t := fun j => by
    unfold Vt
    split_ifs with hj
    · exact (hp j).cexp
    · rw [one_smul]; exact hp j
  have h2 : HasFDerivAt (Vt χ c) (ContinuousLinearMap.pi fun j => (if χ.colour j = c then Complex.exp (t j) else 1) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : B => ℂ) j) t := hasFDerivAt_pi.2 h1
  refine ⟨h2.differentiableAt, fun h => ?_⟩
  rw [h2.fderiv] at h
  funext j
  have h3 : (if χ.colour j = c then Complex.exp (t j) else 1) * v j = 0 := congrFun h j
  refine (mul_eq_zero.1 h3).resolve_left ?_
  split_ifs
  · exact Complex.exp_ne_zero _
  · exact one_ne_zero

variable (N : NF cs χ c p d u H)

section Real

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p)

include hM hω hp

/-- a point of the closed chamber with values near those of `x₀` is near `x₀` -/
theorem PP_near {x₀ : B → ℝ} (hx : x₀ ∈ cCh M) {U : Set (B → ℝ)} (hU : U ∈ 𝓝 x₀) : ∃ ε > 0, ∀ x ∈ cCh M, (∀ j, |PP p x j - PP p x₀ j| < ε) → x ∈ U := by
  obtain ⟨F, hF⟩ := CLORTH.PP_homeo cs hM hω hp
  have h1 : ContinuousAt (fun y => (F.symm y).1) (F ⟨x₀, hx⟩) := (continuous_subtype_val.comp F.symm.continuous).continuousAt
  have h2 : ∀ᶠ y in 𝓝 (F ⟨x₀, hx⟩), (F.symm y).1 ∈ U := h1.eventually (by simpa using hU)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε, hε, fun x hxc h => ?_⟩
  have h4 := @h3 (F ⟨x, hxc⟩) (by
    rw [Subtype.dist_eq, hF, hF, dist_pi_lt_iff hε]
    intro j; rw [Real.dist_eq]; exact h j)
  simpa using h4

/-- the point of the open face with given values at the nodes of the other colour -/
theorem face_ex {v : B → ℝ} (hv : ∀ j, 0 < v j) : ∃ x₀ ∈ Face χ c, ∀ j, PP p x₀ j = if j ∈ Kc χ c then 0 else v j := by
  obtain ⟨x, hx, h⟩ := CLORTH.PP_onto cs hM hω hp (y := fun j => if j ∈ Kc χ c then 0 else v j) (fun j => by split_ifs; exacts [le_rfl, (hv j).le])
  refine ⟨x, ⟨hx, fun j => ?_⟩, congrFun h⟩
  rw [← (CLORTH.PP_sign cs hM hω hp hx j).2, h, ← mem_Kc cs χ c]
  by_cases hj : j ∈ Kc χ c
  · simp [hj]
  · simp [hj, (hv j).ne']

include N

/-- the coordinates `Φ` at a point of the open chamber -/
theorem ph_ch (E : EB cs χ ω p q) {x : B → ℝ} (hx : x ∈ oCh M) (hG : re2c x ∈ Gd cs χ c u) :
    Ph χ c d u H (re2c x) = ps χ c d fun j => if j ∈ Kc χ c then ((Real.log (PP p x j) : ℝ) : ℂ) else ((PP p x j : ℝ) : ℂ) := by
  have hxc : x ∈ cCh M := fun j => (hx j).le
  have hzt : re2c x ∈ tube M := re2c_tube.2 hx
  have hP : ∀ j, 0 < PP p x j := (CLORTH.PP_open cs hM hω hp hxc).1 hx
  have hr : ∀ j, p j (re2c x) = ((PP p x j : ℝ) : ℂ) := fun j => CLORTH.edge_real cs hM hω hp hxc j
  have hl : ∀ k ∈ Kc χ c, 2 * Complex.log (al M k (re2c x)) + Complex.log (u k (re2c x)) = ((Real.log (PP p x k) : ℝ) : ℂ) := fun k hk => by
    obtain ⟨r, hr0, hur⟩ := u_chamber cs χ c N E hk hx
    have h1 := N.pk k hk (re2c x) hzt
    rw [hr, pr_re2c, hur] at h1
    have h2 : PP p x k = prR M (simpleRoot k) x ^ 2 * r := by exact_mod_cast h1
    rw [show al M k (re2c x) = ((prR M (simpleRoot k) x : ℝ) : ℂ) from pr_re2c _ _, hur, ← Complex.ofReal_log (hx k).le, ← Complex.ofReal_log hr0.le, h2, Real.log_mul (pow_ne_zero _ (hx k).ne') hr0.ne', Real.log_pow]
    push_cast; ring
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [ps_in cs χ c hj, ite_eq_left hj, ← hl j hj, ph_in cs χ c hj, mul_add, Complex.exp_add]
    congr 1
    rw [show (1 / 2 : ℂ) * (2 * Complex.log (al M j (re2c x))) = Complex.log (al M j (re2c x)) by ring, Complex.exp_log (al_ne hzt j)]
  · rw [ps_out cs χ c hj, ite_eq_right hj, ← hr j, ph_pi cs χ c N hG hzt hj, add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, add_zero]
    rw [ite_eq_left hk, hl k hk, hr k, ← Complex.ofReal_exp, Real.exp_log (hP k)]; ring

/-- the coordinates `Φ` at a point of the open face -/
theorem ph_face (E : EB cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : Ph χ c d u H (re2c x₀) = fun j => ((PP p x₀ j : ℝ) : ℂ) := by
  have hG := face_Gd cs χ c N hM hω E hx
  have hP0 : ∀ k ∈ Kc χ c, PP p x₀ k = 0 := fun k hk => (CLORTH.PP_sign cs hM hω hp hx.1 k).2.2 ((hx.2 k).2 ((mem_Kc cs χ c).1 hk))
  have h2 : x₀ ∈ closure (oCh M) := by
    obtain ⟨φ, hφ⟩ := ex_model cs
    rw [closure_oCh cs hφ hM hω χ]; exact hx.1
  haveI : (𝓝[oCh M] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h2
  have h3 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  have h4 : Tendsto re2c (𝓝[oCh M] x₀) (𝓝 (re2c x₀)) := h3.continuousAt.mono_left nhdsWithin_le_nhds
  have h5 : ∀ j, Tendsto (fun x => PP p x j) (𝓝[oCh M] x₀) (𝓝 (PP p x₀ j)) := fun j => (((continuousOn_pi.1 (CLORTH.PP_cont cs hM hω hp) j) x₀ hx.1).mono fun x hx j => (hx j).le)
  funext j
  by_cases hj : j ∈ Kc χ c
  · rw [(ph_zero cs χ c N hj).2 (Face_al cs χ c hx hj), hP0 j hj, Complex.ofReal_zero]
  · have h6 : Tendsto (fun x => Ph χ c d u H (re2c x) j) (𝓝[oCh M] x₀) (𝓝 (Ph χ c d u H (re2c x₀) j)) := (analyticAt_pi_iff.1 (ph_an cs χ c N hG) j).continuousAt.tendsto.comp h4
    have h7 : Tendsto (fun x => ((PP p x j - ∑ k ∈ Kc χ c, d k j / (2 * Real.pi) * (PP p x k * Real.log (PP p x k)) : ℝ) : ℂ)) (𝓝[oCh M] x₀) (𝓝 ((PP p x₀ j - ∑ k ∈ Kc χ c, d k j / (2 * Real.pi) * (PP p x₀ k * Real.log (PP p x₀ k)) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((h5 j).sub (tendsto_finsetSum _ fun k _ => ((Real.continuous_mul_log.tendsto _).comp (h5 k)).const_mul _))
    have h8 : (fun x => Ph χ c d u H (re2c x) j) =ᶠ[𝓝[oCh M] x₀] fun x => ((PP p x j - ∑ k ∈ Kc χ c, d k j / (2 * Real.pi) * (PP p x k * Real.log (PP p x k)) : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin, h4.eventually ((isOpen_Gd cs χ c N).mem_nhds hG)] with x h9 h10
      have hP : ∀ j, 0 < PP p x j := (CLORTH.PP_open cs hM hω hp fun j => (h9 j).le).1 h9
      rw [ph_ch cs χ c N hM hω hp E h9 h10, ps_out cs χ c hj, ite_eq_right hj]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ite_eq_left hk, ← Complex.ofReal_exp, Real.exp_log (hP k)]
    rw [tendsto_nhds_unique_of_eventuallyEq h6 h7 h8, Finset.sum_eq_zero fun k hk => by rw [hP0 k hk]; simp, sub_zero]

end Real

end Lift

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLORTH (IsEdgeBasis PP)

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self EB TD simple_PR)

open CLMAXI (IsFrame)

section Jnt

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

variable (N : NF cs χ c p d u H) (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p)

include N hM hω hp

/-- **the lift in `V_ℂ`**: a holomorphic map `Z` on the parameters with `Φ(Z(t)) = ψ(t)` -/
theorem lift_ex (E : EB cs χ ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (m δ : ℝ) (Z : (B → ℂ) → B → ℂ), 0 < δ ∧
    (∀ t ∈ JDom χ c v m A δ, Z t ∈ Gd cs χ c u ∧ AnalyticAt ℂ Z t ∧ Ph χ c d u H (Z t) = ps χ c d t) ∧
    (∀ t ∈ JDom χ c v m A δ, (∀ j, (t j).im = 0) → ∃ x ∈ oCh M, Z t = re2c x) ∧
    ∀ t ∈ JDom χ c v m A δ, ∀ k ∈ Kc χ c, sh χ c d k t ∈ JDom χ c v m A δ → Z (sh χ c d k t) = wC cs (cs.simple k) (Z t) := by
  obtain ⟨x₀, hx, hPx⟩ := face_ex cs χ c hM hω hp hv
  have hG := face_Gd cs χ c N hM hω E hx
  obtain ⟨e, he, hs, ha⟩ := CLORTH.loc_inv (ph_an cs χ c N hG) (ph_inv cs χ c N hM hω E hx)
  have hsy : e.symm (Ph χ c d u H (re2c x₀)) = re2c x₀ := by rw [← he]; exact e.left_inv hs
  have hGn := (isOpen_Gd cs χ c N).mem_nhds hG
  have hO : ∀ᶠ y in 𝓝 (Ph χ c d u H (re2c x₀)), y ∈ e.target ∧ AnalyticAt ℂ e.symm y ∧ e.symm y ∈ Gd cs χ c u ∧ ∀ k ∈ Kc χ c, wC cs (cs.simple k) (e.symm y) ∈ e.source := by
    refine Filter.Eventually.and (e.open_target.mem_nhds (by rw [← he]; exact e.map_source hs)) (ha.eventually_analyticAt.and (Filter.Eventually.and (ha.continuousAt.eventually (by rw [hsy]; exact hGn)) ((Filter.eventually_all_finset (Kc χ c)).2 fun k hk => ?_)))
    have h1 : ContinuousAt (fun y => wC cs (cs.simple k) (e.symm y)) (Ph χ c d u H (re2c x₀)) := (wC cs (cs.simple k)).continuous.continuousAt.comp ha.continuousAt
    refine h1.eventually (e.open_source.mem_nhds ?_)
    show wC cs (cs.simple k) (e.symm (Ph χ c d u H (re2c x₀))) ∈ e.source
    rw [hsy, wC_simple, Face_al cs χ c hx hk, mul_zero, zero_smul, sub_zero]; exact hs
  let Ps : (B → ℂ) × (B → ℂ) → B → ℂ := fun a j => if j ∈ Kc χ c then a.1 j else a.1 j - ∑ k ∈ Kc χ c, ((d k j / (2 * Real.pi) : ℝ) : ℂ) * a.2 k
  have hPs : Continuous Ps := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ Kc χ c
    · simp only [Ps, hj, ite_true]; fun_prop
    · simp only [Ps, hj, ite_false]; fun_prop
  have hP0 : Ps (fun j => if j ∈ Kc χ c then 0 else (v j : ℂ), 0) = Ph χ c d u H (re2c x₀) := by
    rw [ph_face cs χ c N hM hω hp E hx]
    funext j
    simp only [Ps, hPx j]
    by_cases hj : j ∈ Kc χ c
    · simp [hj]
    · simp [hj]
  have hPc : Tendsto Ps (𝓝 (fun j => if j ∈ Kc χ c then 0 else (v j : ℂ), 0)) (𝓝 (Ph χ c d u H (re2c x₀))) := by rw [← hP0]; exact hPs.tendsto _
  have h1 := hPc.eventually hO
  obtain ⟨ε₁, hε₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : Continuous (re2c : (B → ℝ) → B → ℂ) := by unfold re2c; fun_prop
  obtain ⟨ε₂, hε₂, h3⟩ := PP_near cs χ hM hω hp hx.1 (h2.continuousAt.preimage_mem_nhds (Filter.inter_mem hGn (e.open_source.mem_nhds hs)))
  obtain ⟨m, hm⟩ := exp_small A (lt_min hε₁ hε₂)
  have hvm : ∃ r > 0, ∀ j, r ≤ v j := by
    by_cases hB : Nonempty B
    · obtain ⟨j, hj⟩ := Finite.exists_min v
      exact ⟨v j, hv j, hj⟩
    · exact ⟨1, one_pos, fun j => (hB ⟨j⟩).elim⟩
  obtain ⟨r, hr, hrv⟩ := hvm
  refine ⟨m, min r (min ε₁ ε₂), fun t => e.symm (ps χ c d t), lt_min hr (lt_min hε₁ hε₂), ?_⟩
  have hK : ∀ t ∈ JDom χ c v m A (min r (min ε₁ ε₂)), ∀ k ∈ Kc χ c, ‖Complex.exp (1 / 2 * t k)‖ < min ε₁ ε₂ ∧ ‖Complex.exp (t k) * t k‖ < min ε₁ ε₂ ∧ Real.exp (t k).re < min ε₁ ε₂ := fun t ht k hk => by
    have h4 := ht k
    rw [ite_eq_left ((mem_Kc cs χ c).1 hk)] at h4
    exact hm _ h4.1 h4.2
  have hI : ∀ t ∈ JDom χ c v m A (min r (min ε₁ ε₂)), ∀ i, i ∉ Kc χ c → ‖t i - v i‖ < min r (min ε₁ ε₂) := fun t ht i hi => by
    have h4 := ht i
    rwa [ite_eq_right fun h => hi ((mem_Kc cs χ c).2 h)] at h4
  have hgood : ∀ t ∈ JDom χ c v m A (min r (min ε₁ ε₂)), ps χ c d t ∈ e.target ∧ AnalyticAt ℂ e.symm (ps χ c d t) ∧ e.symm (ps χ c d t) ∈ Gd cs χ c u ∧ ∀ k ∈ Kc χ c, wC cs (cs.simple k) (e.symm (ps χ c d t)) ∈ e.source := fun t ht => by
    have h4 : ps χ c d t = Ps (fun j => if j ∈ Kc χ c then Complex.exp (1 / 2 * t j) else t j, fun k => if k ∈ Kc χ c then Complex.exp (t k) * t k else 0) := by
      funext j
      by_cases hj : j ∈ Kc χ c
      · simp only [Ps, ps, hj, ite_true]
      · simp only [Ps, ps, hj, ite_false]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk]
    rw [h4]
    refine h1 ?_
    rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε₁, dist_pi_lt_iff hε₁]
    refine ⟨fun j => ?_, fun k => ?_⟩
    · by_cases hj : j ∈ Kc χ c
      · simp only [hj, ite_true, dist_zero_right]; exact (hK t ht j hj).1.trans_le (min_le_left _ _)
      · simp only [hj, ite_false, dist_eq_norm]; exact (hI t ht j hj).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · by_cases hk : k ∈ Kc χ c
      · simp only [hk, ite_true, Pi.zero_apply, dist_zero_right]; exact (hK t ht k hk).2.1.trans_le (min_le_left _ _)
      · simp only [hk, ite_false, Pi.zero_apply, dist_self]; exact hε₁
  have hPhi : ∀ t ∈ JDom χ c v m A (min r (min ε₁ ε₂)), Ph χ c d u H (e.symm (ps χ c d t)) = ps χ c d t := fun t ht => by rw [← he]; exact e.right_inv (hgood t ht).1
  refine ⟨fun t ht => ⟨(hgood t ht).2.2.1, (hgood t ht).2.1.comp (ps_an cs χ c t), hPhi t ht⟩, fun t ht hre => ?_, fun t ht k hk hsh => ?_⟩
  ·
    have hre' : ∀ j, t j = (((t j).re : ℝ) : ℂ) := fun j => Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact hre j)
    have hpos : ∀ i, i ∉ Kc χ c → 0 < (t i).re := fun i hi => by
      have h4 := (Complex.abs_re_le_norm _).trans_lt ((hI t ht i hi).trans_le (min_le_left _ _))
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h4
      linarith [hrv i, h4.1]
    obtain ⟨x, hxc, hxP⟩ := CLORTH.PP_onto cs hM hω hp (y := fun j => if j ∈ Kc χ c then Real.exp (t j).re else (t j).re) (fun j => by split_ifs with h; exacts [(Real.exp_pos _).le, (hpos j h).le])
    have hxP' := congrFun hxP
    have hxo : x ∈ oCh M := (CLORTH.PP_open cs hM hω hp hxc).2 fun j => by rw [hxP']; split_ifs with h; exacts [Real.exp_pos _, hpos j h]
    have h4 := h3 x hxc fun j => by
      rw [hxP', hPx]
      by_cases hj : j ∈ Kc χ c
      · simp only [hj, ite_true, sub_zero, abs_of_pos (Real.exp_pos _)]; exact (hK t ht j hj).2.2.trans_le (min_le_right _ _)
      · simp only [hj, ite_false]
        have h5 := (Complex.abs_re_le_norm _).trans_lt ((hI t ht j hj).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        rwa [Complex.sub_re, Complex.ofReal_re] at h5
    refine ⟨x, hxo, ?_⟩
    have h5 : ps χ c d t = e (re2c x) := by
      rw [he, ph_ch cs χ c N hM hω hp E hxo h4.1]
      congr 1
      funext j
      rw [hxP']
      by_cases hj : j ∈ Kc χ c
      · simp only [hj, ite_true, Real.log_exp]; exact hre' j
      · simp only [hj, ite_false]; exact hre' j
    show e.symm (ps χ c d t) = _
    rw [h5]; exact e.left_inv h4.2
  ·
    show e.symm (ps χ c d (sh χ c d k t)) = _
    have h4 : e (wC cs (cs.simple k) (e.symm (ps χ c d t))) = ps χ c d (sh χ c d k t) := by
      rw [he, ph_sj cs χ c N hk (hgood t ht).2.2.1, hPhi t ht, ps_sh cs χ c hk]
    rw [← h4]; exact e.left_inv ((hgood t ht).2.2.2 k hk)

omit hM hω hp in
/-- a point `z` with `Φ_k(z) ≠ 0`, `k` of the colour `c`, is regular -/
theorem gd_reg {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (h : ∀ k ∈ Kc χ c, Ph χ c d u H z k ≠ 0) : ∀ b ∈ PR cs, pr M b z ≠ 0 := fun b hb => by
  by_cases h1 : ∃ k ∈ Kc χ c, b = simpleRoot k
  · obtain ⟨k, hk, rfl⟩ := h1; exact fun h0 => h k hk ((ph_zero cs χ c N hk).2 h0)
  · push_neg at h1
    intro h0
    have := (mem_Star cs χ c).1 hz.1 b hb h1
    rw [h0] at this; exact lt_irrefl _ this

/-- **JOINT, with the number `d` of the normal form** -/
theorem joint_nf (E : EB cs χ ω p q) {v : B → ℝ} (hv : ∀ j, 0 < v j) (A : ℝ) : ∃ (m δ : ℝ) (X : (B → ℂ) → Reg cs), 0 < δ ∧ ContinuousOn X (JDom χ c v m A δ) ∧
    (∀ t ∈ JDom χ c v m A δ, ∃ g, IsFrame cs χ g (X t) ∧ ∀ᶠ t' in 𝓝 t, g (vc cs (X t').1) = Vt χ c t') ∧
    (∀ t ∈ JDom χ c v m A δ, (∀ j, (t j).im = 0) → (∃ x ∈ oCh M, vc cs (X t).1 = re2c x) ∧ ∀ᶠ t' in 𝓝 t, ∀ j, p j (vc cs (X t').1) = Vt χ c t' j) ∧
    ∀ t ∈ JDom χ c v m A δ, ∀ k, χ.colour k = c → sh χ c d k t ∈ JDom χ c v m A δ → oc cs (X (sh χ c d k t)) = oc cs (X t) := by
  classical
  obtain ⟨m, δ, Z, hδ, h1, h2, h3⟩ := lift_ex cs χ c N hM hω hp E hv A
  have hpsn : ∀ (t : B → ℂ), ∀ k ∈ Kc χ c, ps χ c d t k ≠ 0 := fun t k hk => by rw [ps_in cs χ c hk]; exact Complex.exp_ne_zero _
  have hX : ∀ t ∈ JDom χ c v m A δ, ∃ e : Reg cs, vc cs e.1 = Z t := fun t ht => CLRFUNIQ.reg_of cs (gd_reg cs χ c N (h1 t ht).1 fun k hk => by rw [(h1 t ht).2.2]; exact hpsn t k hk)
  obtain ⟨e₀⟩ : Nonempty (Reg cs) := by
    obtain ⟨φ, hφ⟩ := ex_model cs
    obtain ⟨x, hx⟩ := ex_point cs hφ hM hω χ
    obtain ⟨e, -⟩ := CLRFUNIQ.reg_of cs (z := re2c x) fun b hb h0 => by
      have := CLHREAL.re_pos cs hb (re2c_tube.2 hx); rw [h0] at this; exact lt_irrefl _ this
    exact ⟨e⟩
  let X : (B → ℂ) → Reg cs := fun t => if ht : t ∈ JDom χ c v m A δ then (hX t ht).choose else e₀
  have hXv : ∀ t ∈ JDom χ c v m A δ, vc cs (X t).1 = Z t := fun t ht => by
    show vc cs (dite _ _ _ : Reg cs).1 = _
    rw [dite_eq_left ht]; exact (hX t ht).choose_spec
  have hop := isOpen_JD cs χ c v m A δ
  refine ⟨m, δ, X, hδ, fun t ht => ?_, fun t ht => ?_, fun t ht hre => ⟨?_, ?_⟩, fun t ht k hk hsh => ?_⟩
  · refine (CLJOIN.vc_emb cs).continuousWithinAt_iff.2 ?_
    exact ((h1 t ht).2.1.continuousAt.continuousWithinAt).congr (fun t' ht' => hXv t' ht') (hXv t ht)
  · have hsq : ∀ k ∈ Kc χ c, Ph χ c d u H (Z t) k ^ 2 = Complex.exp (t k) := fun k hk => by rw [(h1 t ht).2.2, ps_sq cs χ c hk]
    have hev : ∀ᶠ t' in 𝓝 t, Fg χ c d u H t (Z t') = Vt χ c t' := by
      have h4 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ c, |(t' k - t k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => by
        have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k - t k).im|) t := (Complex.continuous_im.comp ((continuous_apply k).sub continuous_const)).abs.continuousAt
        exact h5.eventually_lt continuousAt_const (by simp [Real.pi_pos])
      filter_upwards [h4, hop.mem_nhds ht] with t' h5 h6
      exact fg_ps cs χ c (h1 t' h6).2.2 h5
    refine ⟨Fg χ c d u H t, ⟨fun i => ?_, ?_⟩, ?_⟩
    · rw [hXv t ht]; exact fg_sol cs χ c N E (h1 t ht).1 hsq i
    · rw [hXv t ht]
      have hfa : AnalyticAt ℂ (Fg χ c d u H t) (Z t) := by
        have h4 := (ph_near cs χ c N (h1 t ht).1 hsq).self_of_nhds
        exact fg_an cs χ c N h4.1 h4.2
      have h4 : (fderiv ℂ (Fg χ c d u H t) (Z t)).comp (fderiv ℂ Z t) = fderiv ℂ (Vt χ c) t := by
        rw [← fderiv_comp t hfa.differentiableAt (h1 t ht).2.1.differentiableAt]
        exact Filter.EventuallyEq.fderiv_eq hev
      obtain ⟨L, hL⟩ := inv_of_ker (L := fderiv ℂ Z t) fun w hw => (vc_ker cs χ c (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, hw, map_zero])
      refine inv_of_ker fun w hw => ?_
      have h5 : fderiv ℂ Z t (L.symm w) = w := by rw [← hL]; exact L.apply_symm_apply w
      have h6 : L.symm w = 0 := (vc_ker cs χ c (t := t)).2 (by rw [← h4, ContinuousLinearMap.comp_apply, h5, hw])
      rw [← h5, h6, map_zero]
    · filter_upwards [hev, hop.mem_nhds ht] with t' h5 h6
      rw [hXv t' h6]; exact h5
  · obtain ⟨x, hx, h4⟩ := h2 t ht hre
    exact ⟨x, hx, by rw [hXv t ht, h4]⟩
  · obtain ⟨x, hx, h4⟩ := h2 t ht hre
    have h5 : ∀ᶠ t' in 𝓝 t, Z t' ∈ tube M := (h1 t ht).2.1.continuousAt.eventually (isOpen_tube.mem_nhds (by rw [h4]; exact re2c_tube.2 hx))
    have h6 : ∀ᶠ t' in 𝓝 t, ∀ k ∈ Kc χ c, |(t' k).im| < Real.pi := (Filter.eventually_all_finset (Kc χ c)).2 fun k hk => by
      have h5 : ContinuousAt (fun t' : B → ℂ => |(t' k).im|) t := (Complex.continuous_im.comp (continuous_apply k)).abs.continuousAt
      exact h5.eventually_lt continuousAt_const (by rw [hre k]; simp [Real.pi_pos])
    filter_upwards [h5, h6, hop.mem_nhds ht] with t' h7 h8 h9
    obtain ⟨a1, -, a3⟩ := h1 t' h9
    have h10 : ∀ k ∈ Kc χ c, p k (Z t') = Complex.exp (t' k) := fun k hk => by rw [N.pk k hk _ h7, ← ps_sq cs χ c (d := d) hk, ← a3, ph_sq cs χ c N a1 hk]
    intro j
    rw [hXv t' h9]
    by_cases hj : j ∈ Kc χ c
    · rw [h10 j hj]; exact (ite_eq_left ((mem_Kc cs χ c).1 hj)).symm
    · rw [ph_pi cs χ c N a1 h7 hj, a3, ps_out cs χ c hj, sub_add, ← Finset.sum_sub_distrib, Finset.sum_eq_zero fun k hk => ?_, sub_zero]
      · exact (ite_eq_right fun h => hj ((mem_Kc cs χ c).2 h)).symm
      · have h11 := abs_lt.1 (h8 k hk)
        have h12 : ((1 / 2 : ℂ) * t' k).im = (t' k).im / 2 := by
          rw [show (1 / 2 : ℂ) * t' k = ((1 / 2 : ℝ) : ℂ) * t' k by push_cast; ring, Complex.im_ofReal_mul]; ring
        rw [← ph_log cs χ c N a1 h7 hk, a3, ps_in cs χ c hk, Complex.log_exp (by rw [h12]; linarith [Real.pi_pos]) (by rw [h12]; linarith [Real.pi_pos]), h10 k hk]; ring
  · have hk' := (mem_Kc cs χ c).2 hk
    have h4 : X (sh χ c d k t) = cs.simple k • X t := CLJOIN.vc_inj cs (by
      rw [hXv _ hsh, h3 t ht k hk' hsh, ← hXv t ht]; exact CLHREAL.wC_vc cs _ _)
    rw [h4]; exact (oc_eq cs).2 ⟨_, rfl⟩

end Jnt

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLORTH (IsEdgeBasis PP kc)

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self EB TD simple_PR)

open CLMAXI (IsFrame)

open CLJOIN (Qb)

section End

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {d : B → B → ℝ}

variable (hM : IsIrreducible M) (h2 : 2 ≤ Fintype.card B) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p)

include hM h2 hω hp

/-- the numbers of the half turns are unique -/
theorem num_uniq {q : B → (B → ℝ) → ℝ} {d' : B → B → ℝ} (E : EB cs χ ω p q) (D : TD cs χ p d) (h : HalfNum cs χ p d') : d' = d := by
  obtain ⟨φ, hφ⟩ := ex_model cs
  obtain ⟨x, hx⟩ := ex_point cs hφ hM hω χ
  have hs : ∀ j, ∀ z ∈ tube M, IsSol cs χ (p j) z := fun j => (E.bv j).1
  have hsol : ∀ (a : ℝ) (j k : B), ∀ z ∈ tube M, IsSol cs χ (fun z => p k z + ((1 : ℝ) : ℂ) * Complex.I * a * p j z) z := fun a j k z hz =>
    CLSOL.isSol_congr cs χ (Eventually.of_forall fun z => by show 1 * p k z + _ = _; rw [one_mul]) (CLSOL.isSol_lin cs χ (hs k z hz) (hs j z hz) 1 (((1 : ℝ) : ℂ) * Complex.I * a)).1
  funext j k
  have h1 := CLHREAL.turn_uniq' cs χ (Or.inl rfl) (hsol (d' j k) j k) (hsol (d j k) j k) (h.2 1 (Or.inl rfl) j k) (D.turn 1 (Or.inl rfl) j k) (re2c x) (re2c_tube.2 hx)
  have h3 : p j (re2c x) ≠ 0 := by
    rw [CLORTH.edge_real cs hM hω hp (fun j => (hx j).le) j]
    exact_mod_cast ((CLORTH.PP_open cs hM hω hp fun j => (hx j).le).1 hx j).ne'
  have h4 := mul_right_cancel₀ h3 (add_left_cancel h1)
  have h5 := mul_left_cancel₀ (by simp : ((1 : ℝ) : ℂ) * Complex.I ≠ 0) h4
  exact_mod_cast h5

/-- **JOINT holds** -/
theorem joint (h : HalfNum cs χ p d) : Joint cs χ p d := by
  obtain ⟨q, d₀, E, D, -⟩ := half_p cs χ hM h2 hω hp
  obtain rfl := num_uniq cs χ hM h2 hω hp E D h
  intro c v hv A _
  obtain ⟨u, H, N⟩ := nf_ex cs χ c hM hω E D
  exact joint_nf cs χ c N hM hω hp E hv A

/-- the numbers exist -/
theorem num_ex : ∃ d, HalfNum cs χ p d := by
  obtain ⟨q, d₀, E, D, -⟩ := half_p cs χ hM h2 hω hp
  exact ⟨d₀, D.diag, D.turn⟩

omit [Finite W] h2 hω hp hM in
theorem tq_slit {l : ℂ} (h : l ∈ TQ) : l ∈ Complex.slitPlane := h.elim Or.inl fun h => Or.inr h.ne'

omit h2 hω hp hM in
/-- a real neighbourhood of `v₁` -/
theorem nbhd_v {v₁ : B → ℝ} (hv : ∀ j, 0 < v₁ j) {δ : ℝ} (hδ : 0 < δ) : ∃ V : Set (B → ℝ), IsOpen V ∧ v₁ ∈ V ∧ ∃ S : ℝ, 0 < S ∧ ∀ v ∈ V, ∀ j, 0 < v j ∧ v j ≤ S ∧ ‖(v j : ℂ) - v₁ j‖ < δ := by
  refine ⟨⋂ j, {v | 0 < v j ∧ v j < v₁ j + 1 ∧ |v j - v₁ j| < δ}, isOpen_iInter_of_finite fun j => ?_, Set.mem_iInter.2 fun j => ⟨hv j, by linarith, by simpa using hδ⟩, 1 + ∑ j, (v₁ j + 1), ?_, fun v hvV j => ?_⟩
  · have h0 : Continuous fun v : B → ℝ => v j := continuous_apply j
    exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter (isOpen_lt (h0.sub continuous_const).abs continuous_const))
  · have : 0 ≤ ∑ j, (v₁ j + 1) := Finset.sum_nonneg fun j _ => by linarith [hv j]
    linarith
  · obtain ⟨h1, h3, h4⟩ := Set.mem_iInter.1 hvV j
    refine ⟨h1, ?_, by rw [← Complex.ofReal_sub, Complex.norm_real]; exact h4⟩
    have h5 := Finset.single_le_sum (f := fun j => v₁ j + 1) (fun j _ => by linarith [hv j]) (Finset.mem_univ j)
    have h6 : v₁ j + 1 ≤ ∑ j, (v₁ j + 1) := h5
    linarith

omit h2 hω hp hM in
/-- the scaled point -/
theorem sc_ex (s : ℂ) (e : Reg cs) : ∃ e' : Reg cs, vc cs e'.1 = Complex.exp s • vc cs e.1 := by
  refine CLRFUNIQ.reg_of cs fun b hb h => ?_
  rw [map_smul, smul_eq_mul] at h
  exact (mem_of_mem_nhds (CLHREAL.reg_nhds cs e) : ∀ b ∈ PR cs, pr M b (vc cs e.1) ≠ 0) b hb ((mul_eq_zero.1 h).resolve_left (Complex.exp_ne_zero _))

omit h2 hω hp hM in
/-- the homogeneity of a frame, for small complex exponents, uniform near the point -/
theorem hom_ev {g : (B → ℂ) → B → ℂ} {e : Reg cs} (h : IsFrame cs χ g e) :
    ∀ᶠ r : ℂ × (B → ℂ) in 𝓝 (0, vc cs e.1), g (Complex.exp (2 / ((χ.order : ℂ) + 2) * r.1) • r.2) = Complex.exp r.1 • g r.2 := by
  have h1 : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ i, IsSol cs χ (fun z => g z i) z := eventually_all.2 fun i => CLMAXI.sol_ev (h.1 i)
  have hF : Continuous fun r : ℂ × (B → ℂ) => Complex.exp (2 / ((χ.order : ℂ) + 2) * r.1) • r.2 := by fun_prop
  have h3 : ∀ᶠ r : ℂ × (B → ℂ) in 𝓝 (0, vc cs e.1), ∀ i, IsSol cs χ (fun z => g z i) (Complex.exp (2 / ((χ.order : ℂ) + 2) * r.1) • r.2) := by
    have h5 : Tendsto (fun r : ℂ × (B → ℂ) => Complex.exp (2 / ((χ.order : ℂ) + 2) * r.1) • r.2) (𝓝 (0, vc cs e.1)) (𝓝 (vc cs e.1)) := by
      have := hF.tendsto (0, vc cs e.1)
      simpa using this
    exact h5.eventually h1
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  rw [← ball_prod_same] at h4
  filter_upwards [ball_prod_same (0 : ℂ) (vc cs e.1) ρ ▸ Metric.ball_mem_nhds ((0 : ℂ), vc cs e.1) hρ] with r hr
  funext i
  have hd : ∀ ε ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt (fun ε : ℂ => Complex.exp (-ε) * g (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) i) 0 ε := fun ε hε => by
    have hs := h4 (ε, r.2) ⟨hε, hr.2⟩ i
    have a2 : HasDerivAt (fun ε : ℂ => Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) ((2 / ((χ.order : ℂ) + 2)) • Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) ε := by
      have : HasDerivAt (fun ε : ℂ => Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) _ ε := (((hasDerivAt_id ε).const_mul (2 / ((χ.order : ℂ) + 2))).cexp.smul_const r.2)
      convert this using 1
      show _ • (_ • _) = _
      rw [smul_smul, mul_one, mul_comm]; rfl
    have a4 : HasDerivAt (fun ε : ℂ => g (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) i) (g (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) i) ε := by
      have b1 : HasFDerivAt (fun z => g z i) (fderiv ℂ (fun z => g z i) (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2)) (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) := hs.1.differentiableAt.hasFDerivAt
      have b2 := HasFDerivAt.comp_hasDerivAt ε b1 a2
      have b3 : fderiv ℂ (fun z => g z i) (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) ((2 / ((χ.order : ℂ) + 2)) • Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) = g (Complex.exp (2 / ((χ.order : ℂ) + 2) * ε) • r.2) i := by
        rw [map_smul, hs.2.self_of_nhds.2, smul_eq_mul]
        have := CLBOUND.hh2 cs χ
        field_simp
      rw [b3] at b2
      exact b2
    have a5 : HasDerivAt (fun ε : ℂ => Complex.exp (-ε)) (Complex.exp (-ε) * -1) ε := (hasDerivAt_neg ε).cexp
    have a6 := a5.fun_mul a4
    convert a6 using 1
    ring
  have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) ρ).isPreconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hr.1 (Metric.mem_ball_self hρ)
  simp only [neg_zero, Complex.exp_zero, one_mul, mul_zero, one_smul] at h5
  show _ = Complex.exp r.1 * g r.2 i
  rw [← h5, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- the logarithm of the factor, 0 at `λ = i` -/
noncomputable def lg (l : ℂ) : ℂ := Complex.log l - Real.pi / 2 * Complex.I

/-- the parameter of the family: `ε ℓ(λ) + log v_k` at the nodes of the colour `c`, `v_i` at the other nodes -/
noncomputable def Tc {cs : CoxeterSystem M W} (χ : Bicolouring cs) (c : Bool) (ε : ℝ) (q : (B → ℝ) × ℂ) : B → ℂ := fun j => if χ.colour j = c then ε * lg q.2 + (Real.log (q.1 j) : ℂ) else (q.1 j : ℂ)

omit [Fintype B] [DecidableEq B] [Finite W] h2 hω hp hM in
theorem exp_lg {l : ℂ} (hl : l ≠ 0) : Complex.exp (lg l) = -Complex.I * l := by
  have h1 : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by rw [Complex.exp_mul_I]; norm_num [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [lg, Complex.exp_sub, Complex.exp_log hl, h1, Complex.div_I]; ring

omit [Fintype B] [DecidableEq B] [Finite W] h2 hω hp hM in
theorem lg_I {σ : ℝ} (hσ : 0 < σ) : lg ((σ : ℂ) * Complex.I) = ((Real.log σ : ℝ) : ℂ) := by
  rw [lg, Complex.log_ofReal_mul hσ Complex.I_ne_zero, Complex.log_I]; ring

omit [Fintype B] [DecidableEq B] [Finite W] h2 hω hp hM in
theorem tq_ne {l : ℂ} (h : l ∈ TQ) : l ≠ 0 := by
  rintro rfl; rcases h with h | h <;> simp at h

omit h2 hω hp hM in
theorem Tc_cont (c : Bool) (ε : ℝ) {q : (B → ℝ) × ℂ} (hq : ∀ j, 0 < q.1 j) (hl : q.2 ∈ TQ) : ContinuousAt (Tc χ c ε) q := by
  refine continuousAt_pi.2 fun j => ?_
  have h0 : ContinuousAt (fun q : (B → ℝ) × ℂ => q.1 j) q := ((continuous_apply j).comp continuous_fst).continuousAt
  by_cases hj : χ.colour j = c
  · simp only [Tc, hj, ite_true, lg]
    have h1 : ContinuousAt (fun q : (B → ℝ) × ℂ => Complex.log q.2) q := continuousAt_snd.clog (tq_slit hl)
    exact (continuousAt_const.mul (h1.sub continuousAt_const)).add (Complex.continuous_ofReal.continuousAt.comp (h0.log (hq j).ne'))
  · simp only [Tc, hj, ite_false]
    exact Complex.continuous_ofReal.continuousAt.comp h0

omit h2 hω hp hM in
theorem Tc_mem (c : Bool) {ε : ℝ} (hε : |ε| = 1) {q : (B → ℝ) × ℂ} {v₁ : B → ℝ} {S m δ : ℝ} (hq : ∀ j, 0 < q.1 j ∧ q.1 j ≤ S ∧ ‖(q.1 j : ℂ) - v₁ j‖ < δ) (hl : q.2 ∈ TQ) (hm : ε * Real.log ‖q.2‖ + Real.log S < m) :
    Tc χ c ε q ∈ JDom χ c v₁ m (2 * Real.pi) δ := fun j => by
  by_cases hj : χ.colour j = c
  · simp only [Tc, hj, ite_true]
    obtain ⟨h1, h3, -⟩ := hq j
    have h4 := Real.log_le_log h1 h3
    have h5 := Complex.neg_pi_lt_arg q.2
    have h6 := Complex.arg_le_pi q.2
    have h7 : (lg q.2).re = Real.log ‖q.2‖ := by simp [lg, Complex.log_re]
    have h8 : (lg q.2).im = Complex.arg q.2 - Real.pi / 2 := by
      rw [lg, Complex.sub_im, Complex.log_im, show (Real.pi : ℂ) / 2 * Complex.I = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    constructor
    · rw [Complex.add_re, Complex.re_ofReal_mul, h7, Complex.ofReal_re]; linarith
    · rw [Complex.add_im, Complex.im_ofReal_mul, h8, Complex.ofReal_im, add_zero, abs_mul, hε, one_mul, abs_lt]
      constructor <;> linarith [Real.pi_pos]
  · simp only [Tc, hj, ite_false]; exact (hq j).2.2

/-- a diagonal scaling -/
noncomputable def dg (κ : B → ℂ) (h : ∀ j, κ j ≠ 0) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) := LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfNeZero ℂ ℂ (κ j) (h j)

omit [Fintype B] [DecidableEq B] [Finite W] h2 hω hp hM in
theorem dg_apply (κ : B → ℂ) (h : ∀ j, κ j ≠ 0) (x : B → ℂ) (j : B) : dg κ h x j = κ j * x j := rfl

/-- **the end `λ → 0`** -/
theorem end0 : End0 cs χ p := by
  intro v₁ hv₁
  obtain ⟨d, hd⟩ := num_ex cs χ hM h2 hω hp
  obtain ⟨m, δ, X, hδ, h1, h3, h4, -⟩ := joint cs χ hM h2 hω hp hd false v₁ hv₁ (2 * Real.pi) Real.two_pi_pos
  obtain ⟨V, hV, hvV, S, hS, hVS⟩ := nbhd_v hv₁ hδ
  have hT : ∀ q : (B → ℝ) × ℂ, q.1 ∈ V → q.2 ∈ TQ → ‖q.2‖ < Real.exp (m - Real.log S) → Tc χ false 1 q ∈ JDom χ false v₁ m (2 * Real.pi) δ := fun q h5 h6 h7 =>
    Tc_mem cs χ false (by norm_num) (hVS _ h5) h6 (by
      have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (tq_ne h6))).2 h7
      linarith)
  refine ⟨V, hV, hvV, Real.exp (m - Real.log S), Real.exp_pos _, fun q => X (Tc χ false 1 q), ⟨fun q hq => ?_, fun q hq => ?_⟩, fun v hv σ hσ hσa => ?_⟩
  · exact (((h1 _ (hT q hq.1 hq.2.1 hq.2.2)).continuousAt ((isOpen_JD cs χ false v₁ m (2 * Real.pi) δ).mem_nhds (hT q hq.1 hq.2.1 hq.2.2))).comp (Tc_cont cs χ false 1 (fun j => (hVS _ hq.1 j).1) hq.2.1)).continuousWithinAt
  · obtain ⟨g, hg, hev⟩ := h3 _ (hT q hq.1 hq.2.1 hq.2.2)
    have hκ : ∀ j, kc χ j ≠ 0 := fun j => by unfold kc; split_ifs; exacts [one_ne_zero, Complex.I_ne_zero]
    refine ⟨fun z => dg (kc χ) hκ (g (Complex.exp 0 • z)), REDUCE.frame_scale (by rw [Complex.exp_zero, one_smul]) hg _, ?_⟩
    have h5 : ∀ᶠ q' : (B → ℝ) × ℂ in 𝓝 q, q'.1 ∈ V ∧ q'.2 ≠ 0 := (continuousAt_fst.eventually (hV.mem_nhds hq.1)).and (continuousAt_snd.eventually_ne (tq_ne hq.2.1))
    filter_upwards [(Tc_cont cs χ false 1 (fun j => (hVS _ hq.1 j).1) hq.2.1).eventually hev, h5] with q' h6 h7
    rw [Complex.exp_zero, one_smul, h6]
    funext j
    rw [dg_apply]
    unfold kc Qb Vt Tc
    by_cases hj : χ.colour j = true
    · simp [hj]
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [hj', ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_one, one_mul]
      rw [Complex.exp_add, exp_lg h7.2, ← Complex.ofReal_exp, Real.exp_log (hVS _ h7.1 j).1]
      linear_combination (-(q'.2 * (q'.1 j : ℂ))) * Complex.I_mul_I
  · have h5 := hT (v, (σ : ℂ) * Complex.I) hv (Or.inr (by simpa using hσ)) (by simpa [abs_of_pos hσ] using hσa)
    have hTr : Tc χ false 1 (v, (σ : ℂ) * Complex.I) = fun j => if χ.colour j = false then ((Real.log σ + Real.log (v j) : ℝ) : ℂ) else (v j : ℂ) := by
      funext j
      simp only [Tc, lg_I hσ]
      split_ifs <;> push_cast <;> ring
    obtain ⟨⟨y, hy, hy'⟩, h6⟩ := h4 _ h5 (fun j => by rw [hTr]; dsimp only; split_ifs <;> exact Complex.ofReal_im _)
    refine ⟨y, hy, hy', fun j => ?_⟩
    have h7 := h6.self_of_nhds j
    rw [hy', CLORTH.edge_real cs hM hω hp (fun j => (hy j).le) j, hTr] at h7
    unfold Vt at h7
    have hvj := (hVS _ hv j).1
    by_cases hj : χ.colour j = true
    · simp only [hj, Bool.true_eq_false, ite_false] at h7
      rw [ite_eq_left hj]; exact_mod_cast h7
    · have hj' : χ.colour j = false := by simpa using hj
      simp only [hj', ite_true] at h7
      rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hσ, Real.exp_log hvj] at h7
      rw [ite_eq_right hj]; exact_mod_cast h7

/-- **the end `λ → ∞`** -/
theorem endInf : EndInf cs χ p := by
  intro v₁ hv₁
  obtain ⟨d, hd⟩ := num_ex cs χ hM h2 hω hp
  obtain ⟨m, δ, X, hδ, h1, h3, h4, -⟩ := joint cs χ hM h2 hω hp hd true v₁ hv₁ (2 * Real.pi) Real.two_pi_pos
  obtain ⟨V, hV, hvV, S, hS, hVS⟩ := nbhd_v hv₁ hδ
  have hT : ∀ q : (B → ℝ) × ℂ, q.1 ∈ V → q.2 ∈ TQ → Real.exp (Real.log S - m) < ‖q.2‖ → Tc χ true (-1) q ∈ JDom χ true v₁ m (2 * Real.pi) δ := fun q h5 h6 h7 =>
    Tc_mem cs χ true (by norm_num) (hVS _ h5) h6 (by
      have := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 (tq_ne h6))).2 h7
      linarith)
  choose sc hsc using sc_ex cs
  let r : ℂ := 2 / ((χ.order : ℂ) + 2)
  let x : (B → ℝ) × ℂ → Reg cs := fun q => sc (r * lg q.2) (X (Tc χ true (-1) q))
  have hx : ∀ q, vc cs (x q).1 = Complex.exp (r * lg q.2) • vc cs (X (Tc χ true (-1) q)).1 := fun q => hsc _ _
  have hlg : ∀ {l : ℂ}, l ∈ TQ → ContinuousAt lg l := fun {l} hl => (continuousAt_clog (tq_slit hl)).sub continuousAt_const
  have hXc : ∀ q : (B → ℝ) × ℂ, q.1 ∈ V → q.2 ∈ TQ → Real.exp (Real.log S - m) < ‖q.2‖ → ContinuousAt (fun q => X (Tc χ true (-1) q)) q := fun q h5 h6 h7 =>
    ((h1 _ (hT q h5 h6 h7)).continuousAt ((isOpen_JD cs χ true v₁ m (2 * Real.pi) δ).mem_nhds (hT q h5 h6 h7))).comp (Tc_cont cs χ true (-1) (fun j => (hVS _ h5 j).1) h6)
  have hvc : Continuous fun e : Reg cs => vc cs e.1 := (CLJOIN.vc_emb cs).continuous
  refine ⟨V, hV, hvV, Real.exp (Real.log S - m), Real.exp_pos _, x, ⟨fun q hq => ?_, fun q hq => ?_⟩, fun v hv σ hσb => ?_⟩
  · refine (CLJOIN.vc_emb cs).continuousWithinAt_iff.2 (ContinuousAt.continuousWithinAt ?_)
    show ContinuousAt (fun q => vc cs (x q).1) q
    simp only [hx]
    exact (continuousAt_const.mul ((hlg hq.2.1).comp continuousAt_snd)).cexp.smul (hvc.continuousAt.comp (hXc q hq.1 hq.2.1 hq.2.2))
  · obtain ⟨g, hg, hev⟩ := h3 _ (hT q hq.1 hq.2.1 hq.2.2)
    let κ : B → ℂ := fun j => kc χ j * Complex.exp (lg q.2)
    have hκ : ∀ j, κ j ≠ 0 := fun j => mul_ne_zero (by unfold kc; split_ifs; exacts [one_ne_zero, Complex.I_ne_zero]) (Complex.exp_ne_zero _)
    refine ⟨fun z => dg κ hκ (g (Complex.exp (-(r * lg q.2)) • z)), REDUCE.frame_scale (by rw [hx, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]) hg _, ?_⟩
    have h5 : ∀ᶠ q' : (B → ℝ) × ℂ in 𝓝 q, q'.1 ∈ V ∧ q'.2 ≠ 0 := (continuousAt_fst.eventually (hV.mem_nhds hq.1)).and (continuousAt_snd.eventually_ne (tq_ne hq.2.1))
    have h8 : Tendsto (fun q' : (B → ℝ) × ℂ => (lg q'.2 - lg q.2, vc cs (X (Tc χ true (-1) q')).1)) (𝓝 q) (𝓝 (0, vc cs (X (Tc χ true (-1) q)).1)) := by
      have a1 : ContinuousAt (fun q' : (B → ℝ) × ℂ => lg q'.2 - lg q.2) q := ((hlg hq.2.1).comp continuousAt_snd).sub continuousAt_const
      have a2 := a1.prodMk (hvc.continuousAt.comp (hXc q hq.1 hq.2.1 hq.2.2))
      have a3 : Tendsto (fun q' : (B → ℝ) × ℂ => (lg q'.2 - lg q.2, vc cs (X (Tc χ true (-1) q')).1)) (𝓝 q) (𝓝 (lg q.2 - lg q.2, vc cs (X (Tc χ true (-1) q)).1)) := a2
      rwa [sub_self] at a3
    filter_upwards [(Tc_cont cs χ true (-1) (fun j => (hVS _ hq.1 j).1) hq.2.1).eventually hev, h5, h8.eventually (hom_ev cs χ hg)] with q' h6 h7 h9
    rw [hx, smul_smul, ← Complex.exp_add, show -(r * lg q.2) + r * lg q'.2 = 2 / ((χ.order : ℂ) + 2) * (lg q'.2 - lg q.2) by show -(2 / ((χ.order : ℂ) + 2) * lg q.2) + 2 / ((χ.order : ℂ) + 2) * lg q'.2 = _; ring]
    rw [h9, h6]
    funext j
    rw [dg_apply, Pi.smul_apply, smul_eq_mul]
    show kc χ j * Complex.exp (lg q.2) * _ = _
    have h10 : Complex.exp (lg q.2) * Complex.exp (lg q'.2 - lg q.2) = Complex.exp (lg q'.2) := by rw [← Complex.exp_add]; congr 1; ring
    unfold kc Qb Vt Tc
    by_cases hj : χ.colour j = true
    · simp only [hj, ite_true, one_mul]
      rw [← mul_assoc, h10, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hVS _ h7.1 j).1, ← mul_assoc, ← Complex.exp_add]
      rw [show lg q'.2 + ((-1 : ℝ) : ℂ) * lg q'.2 = 0 by push_cast; ring, Complex.exp_zero, one_mul]
    · simp only [hj, Bool.false_eq_true, ite_false]
      rw [mul_assoc, ← mul_assoc (Complex.exp _), h10, exp_lg h7.2]
      linear_combination (-(q'.2 * (q'.1 j : ℂ))) * Complex.I_mul_I
  · have hσ : 0 < σ := (Real.exp_pos _).trans hσb
    have h5 := hT (v, (σ : ℂ) * Complex.I) hv (Or.inr (by simpa using hσ)) (by simpa [abs_of_pos hσ] using hσb)
    have hTr : Tc χ true (-1) (v, (σ : ℂ) * Complex.I) = fun j => if χ.colour j = true then ((-Real.log σ + Real.log (v j) : ℝ) : ℂ) else (v j : ℂ) := by
      funext j
      simp only [Tc, lg_I hσ]
      split_ifs <;> push_cast <;> ring
    obtain ⟨⟨y, hy, hy'⟩, h6⟩ := h4 _ h5 (fun j => by rw [hTr]; dsimp only; split_ifs <;> exact Complex.ofReal_im _)
    have hρ := Real.exp_pos (2 / ((χ.order : ℝ) + 2) * Real.log σ)
    refine ⟨Real.exp (2 / ((χ.order : ℝ) + 2) * Real.log σ) • y, fun j => by rw [map_smul]; exact mul_pos hρ (hy j), ?_, fun j => ?_⟩
    · rw [hx, hy', lg_I hσ]
      funext i
      show Complex.exp (2 / ((χ.order : ℂ) + 2) * ((Real.log σ : ℝ) : ℂ)) * ((y i : ℝ) : ℂ) = ((Real.exp (2 / ((χ.order : ℝ) + 2) * Real.log σ) * y i : ℝ) : ℂ)
      push_cast; rfl
    · have hyc : y ∈ cCh M := fun j => (hy j).le
      have h7 := h6.self_of_nhds j
      rw [hy', CLORTH.edge_real cs hM hω hp hyc j, hTr] at h7
      unfold Vt at h7
      have hvj := (hVS _ hv j).1
      rw [CLORTH.PP_hom cs hM hω hp hyc hρ, ← Real.exp_mul, show 2 / ((χ.order : ℝ) + 2) * Real.log σ * (((χ.order : ℝ) + 2) / 2) = Real.log σ by field_simp, Real.exp_log hσ, Pi.smul_apply, smul_eq_mul]
      by_cases hj : χ.colour j = true
      · simp only [hj, ite_true] at h7
        rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_neg, Real.exp_log hσ, Real.exp_log hvj] at h7
        rw [ite_eq_left hj, show PP p y j = σ⁻¹ * v j by exact_mod_cast h7]; field_simp
      · simp only [hj, Bool.false_eq_true, ite_false] at h7
        rw [ite_eq_right hj, show PP p y j = v j by exact_mod_cast h7]

end End

end CLENDS

end

section

open Topology Filter

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLORTH (IsEdgeBasis PP)

open CLHREAL (PR mem_PR wC wC_sj pr_sj_self EB TD simple_PR wa wa_eq IsTurn)

open CLMAXI (IsFrame)

section Cor

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (c : Bool)

variable {ω : B → B →₀ ℝ} {p : B → (B → ℂ) → ℂ} {q : B → (B → ℝ) → ℝ} {d : B → B → ℝ} {u H : B → (B → ℂ) → ℂ}

theorem normal (N : NF cs χ c p d u H) : Normal cs χ c p d :=
  ⟨u, H, fun k hk => ⟨N.ua k hk, fun l hl z hz => by rw [wa_eq]; exact N.ui k hk l hl z hz⟩, fun i hi => ⟨N.ha i hi, fun l hl z hz => by rw [wa_eq]; exact N.hi i hi l hl z hz⟩, N.pk, N.pi⟩

variable (N : NF cs χ c p d u H)

include N

theorem ph_real (E : EB cs χ ω p q) {x : B → ℝ} (hx : re2c x ∈ Gd cs χ c u) (j : B) : (Ph χ c d u H (re2c x) j).im = 0 := by
  have hu : ∀ k ∈ Kc χ c, ∃ r : ℝ, u k (re2c x) = r ∧ Complex.log (u k (re2c x)) = ((Real.log r : ℝ) : ℂ) := fun k hk => by
    have h1 := hx.2 k hk
    have h2 : u k (re2c x) = (((u k (re2c x)).re : ℝ) : ℂ) := Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact u_real cs χ c N E hk hx.1)
    exact ⟨_, h2, by rw [Complex.ofReal_log h1.le, ← h2]⟩
  have ha : ∀ k, al M k (re2c x) = ((prR M (simpleRoot k) x : ℝ) : ℂ) := fun k => pr_re2c _ _
  by_cases hj : j ∈ Kc χ c
  · obtain ⟨r, -, h2⟩ := hu j hj
    rw [ph_in cs χ c hj, h2, ha, show (1 / 2 : ℂ) * ((Real.log r : ℝ) : ℂ) = ((1 / 2 * Real.log r : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [ph_out cs χ c hj, Complex.sub_im, h_real cs χ c N E hj hx.1, Complex.im_sum, Finset.sum_eq_zero, sub_zero]
    intro k hk
    obtain ⟨r, h1, h2⟩ := hu k hk
    rw [h2, h1, ha, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem ph_rf {J : Finset B} (hJ : J ⊆ Kc χ c) {z : B → ℂ} (hz : z ∈ Gd cs χ c u) (j : B) : Ph χ c d u H (rf M J z) j = if j ∈ J then -Ph χ c d u H z j else Ph χ c d u H z j := by
  have hur : ∀ k ∈ Kc χ c, u k (rf M J z) = u k z := fun k hk => inv_rf cs χ c (N.ui k hk) hJ hz.1
  have hasq : ∀ k ∈ Kc χ c, al M k (rf M J z) ^ 2 = al M k z ^ 2 := fun k hk => by
    by_cases h : k ∈ J
    · rw [al_rf_in cs χ c hJ h]; ring
    · rw [al_rf_out cs χ c hJ hk h]
  by_cases hj : j ∈ Kc χ c
  · rw [ph_in cs χ c hj, ph_in cs χ c hj, hur j hj]
    by_cases h : j ∈ J
    · rw [ite_eq_left h, al_rf_in cs χ c hJ h]; ring
    · rw [ite_eq_right h, al_rf_out cs χ c hJ hj h]
  · rw [ite_eq_right fun h => hj (hJ h), ph_out cs χ c hj, ph_out cs χ c hj, inv_rf cs χ c (N.hi j hj) hJ hz.1]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [hasq k hk, hur k hk]

omit N in
theorem comp_fd {F : ℂ → ℂ} {f : (B → ℂ) → ℂ} {z : B → ℂ} (hF : DifferentiableAt ℂ F (f z)) (hf : DifferentiableAt ℂ f z) : HasFDerivAt (fun z => F (f z)) (deriv F (f z) • fderiv ℂ f z) z :=
  hF.hasDerivAt.comp_hasFDerivAt z hf.hasFDerivAt

/-- **the solutions `g_j` are a frame** -/
theorem fg_frame (E : EB cs χ ω p q) {t : B → ℂ} {e : Reg cs} (hz : vc cs e.1 ∈ Gd cs χ c u) (ht : ∀ k ∈ Kc χ c, Ph χ c d u H (vc cs e.1) k ^ 2 = Complex.exp (t k)) (hi : (fderiv ℂ (Ph χ c d u H) (vc cs e.1)).IsInvertible) :
    IsFrame cs χ (Fg χ c d u H t) e := by
  refine ⟨fun j => fg_sol cs χ c N E hz ht j, inv_of_ker fun v hv => ?_⟩
  set z := vc cs e.1
  have hn := (ph_near cs χ c N hz ht).self_of_nhds
  have hda := fun j => (analyticAt_pi_iff.1 (ph_an cs χ c N hz) j).differentiableAt
  have hdg := fun j => (analyticAt_pi_iff.1 (fg_an cs χ c N hz hn.2) j).differentiableAt
  have hv' : ∀ j, fderiv ℂ (fun z => Fg χ c d u H t z j) z v = 0 := fun j => by
    have h1 := congrFun hv j
    rw [show Fg χ c d u H t = fun z j => Fg χ c d u H t z j from rfl, fderiv_pi hdg] at h1
    exact h1
  have hk0 : ∀ k ∈ Kc χ c, fderiv ℂ (fun z => Ph χ c d u H z k) z v = 0 := fun k hk => by
    have h1 := hv' k
    simp only [fg_in cs χ c hk] at h1
    have h2 : HasFDerivAt (fun z => Ph χ c d u H z k ^ 2) ((2 * Ph χ c d u H z k) • fderiv ℂ (fun z => Ph χ c d u H z k) z) z := by
      have h3 := comp_fd (F := fun w => w ^ 2) (f := fun z => Ph χ c d u H z k) (differentiableAt_id.pow 2) (hda k)
      have h4 : deriv (fun w : ℂ => w ^ 2) (Ph χ c d u H z k) = 2 * Ph χ c d u H z k := by simp
      rw [h4] at h3; exact h3
    rw [h2.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero fun h => Complex.exp_ne_zero (t k) ?_)
    rw [← ht k hk, h]; ring
  have h0 : fderiv ℂ (Ph χ c d u H) z v = 0 := by
    rw [show Ph χ c d u H = fun z j => Ph χ c d u H z j from rfl, fderiv_pi hda]
    funext i
    show fderiv ℂ (fun z => Ph χ c d u H z i) z v = 0
    by_cases hi : i ∈ Kc χ c
    · exact hk0 i hi
    · have h1 := hv' i
      simp only [fg_out cs χ c hi] at h1
      have h2 : ∀ k ∈ Kc χ c, ∃ a : ℂ, HasFDerivAt (fun z => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (Ph χ c d u H z k ^ 2 * (t k + Complex.log (Ph χ c d u H z k ^ 2 / Complex.exp (t k))))) (a • fderiv ℂ (fun z => Ph χ c d u H z k) z) z := fun k hk => by
        have h3 : DifferentiableAt ℂ (fun w : ℂ => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (w ^ 2 * (t k + Complex.log (w ^ 2 / Complex.exp (t k))))) (Ph χ c d u H z k) := by
          have h4 : DifferentiableAt ℂ (fun w : ℂ => Complex.log (w ^ 2 / Complex.exp (t k))) (Ph χ c d u H z k) := ((differentiableAt_id.pow 2).div_const _).clog (hn.2 k hk)
          exact ((differentiableAt_id.pow 2).mul (h4.const_add _)).const_mul _
        exact ⟨_, comp_fd (F := fun w : ℂ => ((d k i / (2 * Real.pi) : ℝ) : ℂ) * (w ^ 2 * (t k + Complex.log (w ^ 2 / Complex.exp (t k))))) (f := fun z => Ph χ c d u H z k) h3 (hda k)⟩
      choose! a ha using h2
      have h3 := (hda i).hasFDerivAt.add (HasFDerivAt.fun_sum ha)
      have h4 : (fderiv ℂ (fun z => Ph χ c d u H z i) z + ∑ k ∈ Kc χ c, a k • fderiv ℂ (fun z => Ph χ c d u H z k) z) v = 0 := by rw [← h3.fderiv]; exact h1
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, Finset.sum_eq_zero fun k hk => by rw [ContinuousLinearMap.smul_apply, hk0 k hk, smul_zero], add_zero] at h4
      exact h4
  obtain ⟨L, hL⟩ := hi
  exact L.injective (by rw [map_zero, ← h0, ← hL]; rfl)

variable (hM : IsIrreducible M) (hω : IsFundamentalWeights M ω) (hp : IsEdgeBasis cs χ ω p)

include hM hω hp

/-- **the local coordinates** -/
theorem coord (E : EB cs χ ω p q) {x₀ : B → ℝ} (hx : x₀ ∈ Face χ c) : Coord cs χ c p d x₀ := by
  classical
  have hG := face_Gd cs χ c N hM hω E hx
  obtain ⟨e, he, hs, ha⟩ := CLORTH.loc_inv (ph_an cs χ c N hG) (ph_inv cs χ c N hM hω E hx)
  have h1 : ∀ᶠ z in 𝓝 (re2c x₀), z ∈ Gd cs χ c u ∧ z ∈ e.source ∧ AnalyticAt ℂ e.symm (Ph χ c d u H z) :=
    Filter.Eventually.and ((isOpen_Gd cs χ c N).mem_nhds hG) (Filter.Eventually.and (e.open_source.mem_nhds hs) ((ph_an cs χ c N hG).continuousAt.eventually ha.eventually_analyticAt))
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 h1
  have hrx : ∀ J : Finset B, J ⊆ Kc χ c → rf M J (re2c x₀) = re2c x₀ := fun J hJ => by
    rw [rf_apply, Finset.sum_eq_zero fun k hk => by rw [Face_al cs χ c hx (hJ hk), mul_zero, zero_smul], sub_zero]
  let U : Set (B → ℂ) := {z | ∀ J ∈ (Kc χ c).powerset, rf M J z ∈ O}
  have hU : IsOpen U := by
    have : U = ⋂ J ∈ (Kc χ c).powerset, rf M J ⁻¹' O := by ext z; simp only [U, Set.mem_iInter]; rfl
    rw [this]; exact isOpen_biInter_finset fun J _ => hOo.preimage (rf M J).continuous
  have hUO : ∀ z ∈ U, z ∈ O := fun z hz => by have := hz ∅ (Finset.empty_mem_powerset _); rwa [rf_empty] at this
  have hUJ : ∀ J, J ⊆ Kc χ c → ∀ z ∈ U, rf M J z ∈ U := fun J hJ z hz => rf_ind cs χ c (P := fun z => z ∈ U) (fun k hk z hz J' hJ' => by
    have hJ'' := Finset.mem_powerset.1 hJ'
    by_cases h : k ∈ J'
    · rw [rf_sj_in cs χ c hJ'' h]; exact hz _ (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hJ''))
    · rw [rf_sj_out cs χ c hJ'' hk h]; exact hz _ (Finset.mem_powerset.2 (Finset.insert_subset hk hJ''))) hJ z hz
  have hUs : ∀ k ∈ Kc χ c, ∀ z ∈ U, wC cs (cs.simple k) z ∈ U := fun k hk z hz => by
    have h2 : rf M (insert k ∅) z = wC cs (cs.simple k) z := by rw [rf_insert cs χ c (Finset.empty_subset _) hk (Finset.notMem_empty k), rf_empty]
    rw [← h2]; exact hUJ _ (Finset.insert_subset hk (Finset.empty_subset _)) z hz
  have hinj : Set.InjOn (Ph χ c d u H) U := fun z hz z' hz' h => e.injOn (hO z (hUO z hz)).2.1 (hO z' (hUO z' hz')).2.1 (by rw [he, he, h])
  have hinv : ∀ z ∈ U, (fderiv ℂ (Ph χ c d u H) z).IsInvertible := fun z hz => by
    obtain ⟨g1, g2, g3⟩ := hO z (hUO z hz)
    refine inv_of_ker fun v hv => ?_
    have h2 : (e.symm ∘ Ph χ c d u H) =ᶠ[𝓝 z] id := by
      filter_upwards [e.open_source.mem_nhds g2] with w hw
      show e.symm (Ph χ c d u H w) = w
      rw [← he]; exact e.left_inv hw
    have h3 := h2.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp z g3.differentiableAt (ph_an cs χ c N g1).differentiableAt, fderiv_id] at h3
    have h4 : fderiv ℂ e.symm (Ph χ c d u H z) (fderiv ℂ (Ph χ c d u H) z v) = v := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L v) h3
    rw [← h4, hv, map_zero]
  refine ⟨U, Ph χ c d u H, hU, fun J hJ => by rw [hrx J (Finset.mem_powerset.1 hJ)]; exact hxO, fun z hz => (hO z (hUO z hz)).1.1, fun k hk z hz => by rw [wa_eq]; exact hUs k hk z hz,
    fun z hz => ph_an cs χ c N (hO z (hUO z hz)).1, hinj, hinv, fun j => ?_, fun x hxU j => ph_real cs χ c N E (hO _ (hUO _ hxU)).1 j, fun k hk z hz => by rw [wa_eq]; exact ph_sj cs χ c N hk (hO z (hUO z hz)).1,
    fun k hk z hz => ph_zero cs χ c N hk, fun z hz hzt => ?_, fun e' hz τ hτ => ?_, fun z hz z' hz' h2 h3 => ?_⟩
  · rw [ph_face cs χ c N hM hω hp E hx, CLORTH.edge_real cs hM hω hp hx.1 j]
  · have hzG := (hO z (hUO z hz)).1
    have h2 : ∀ k ∈ Kc χ c, p k z = Ph χ c d u H z k ^ 2 := fun k hk => by rw [ph_sq cs χ c N hzG hk, N.pk k hk z hzt]
    refine ⟨h2, fun i hi => ?_⟩
    rw [ph_pi cs χ c N hzG hzt hi]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by rw [h2 k hk, ph_log cs χ c N hzG hzt hk]
  · have h2 : Frm χ c d (Ph χ c d u H) τ = Fg χ c d u H τ := by
      funext z j; unfold Frm Fg; simp only [mem_Kc cs χ c]
    rw [h2]
    exact fg_frame cs χ c N E (hO _ (hUO _ hz)).1 (fun k hk => (hτ k hk).symm) (hinv _ hz)
  · let J := (Kc χ c).filter fun k => Ph χ c d u H z' k ≠ Ph χ c d u H z k
    have hJ : J ⊆ Kc χ c := Finset.filter_subset _ _
    obtain ⟨g, hg, hgr⟩ := rf_mem cs χ c hJ
    refine ⟨g, hg, ?_⟩
    rw [wa_eq, ← hgr]
    refine hinj hz' (hUJ J hJ z hz) (funext fun j => ?_)
    rw [ph_rf cs χ c N hJ (hO z (hUO z hz)).1 j]
    by_cases hj : j ∈ Kc χ c
    · by_cases h4 : Ph χ c d u H z' j = Ph χ c d u H z j
      · rw [ite_eq_right (fun h : j ∈ J => (Finset.mem_filter.1 h).2 h4), h4]
      · rw [ite_eq_left (Finset.mem_filter.2 ⟨hj, h4⟩)]
        exact (sq_eq_sq_iff_eq_or_eq_neg.1 (h2 j hj)).resolve_left h4
    · rw [ite_eq_right fun h => hj (hJ h)]; exact h3 j hj

end Cor

end CLENDS

end

section

namespace CLENDS

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP OBEDGE

open CLORTH (IsEdgeBasis)

theorem unitProof_CLENDS : UNIT_CLENDS := by
  intro B W _ _ M _ _ cs hM h2 χ ω hω p hp
  obtain ⟨q, d₀, E, D, hd₀⟩ := half_p cs χ hM h2 hω hp
  refine ⟨end0 cs χ hM h2 hω hp, endInf cs χ hM h2 hω hp, ⟨d₀, ⟨D.diag, D.turn⟩, hd₀⟩, fun d hd => ?_⟩
  refine ⟨joint cs χ hM h2 hω hp hd, fun c => ?_, fun c x₀ hx => ?_⟩
  · obtain rfl := num_uniq cs χ hM h2 hω hp E D hd
    obtain ⟨u, H, N⟩ := nf_ex cs χ c hM hω E D
    exact normal cs χ c N
  · obtain rfl := num_uniq cs χ hM h2 hω hp E D hd
    obtain ⟨u, H, N⟩ := nf_ex cs χ c hM hω E D
    exact coord cs χ c N hM hω hp E hx

end CLENDS

end
