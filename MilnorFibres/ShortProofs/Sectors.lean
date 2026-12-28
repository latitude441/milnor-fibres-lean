/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.FlatYUniq
import Library.MilnorSteps.RelNear
import Library.MilnorTools.HopfGeTwo

/-!
# Definition 2.4, Lemma 2.6, Lemma 3.1 and Definition 3.3

From the paper on parking complexes and Milnor fibres of reflection groups.

`good_form` (Definition 2.4). A good form for `(W, m)` is a homogeneous `W`-invariant polynomial on `V_ℂ` of degree `D = mh + 2` whose only critical point is `0`.
`pencil` (Lemma 2.6). Let `Γ` be a finite group of unitary maps of `ℂ^N`, and let `P` and `Q` be `Γ`-invariant homogeneous polynomials of degree `D ≥ 2` whose only critical point is `0`. Then `P + z(Q - P)` has this property for all but finitely many `z`, and `{P = 1}` and `{Q = 1}` are `Γ`-equivariantly diffeomorphic.
`sector` (Lemma 3.1). Let `Y` be the smallest flat with `z ∈ Y_ℂ`. Each flat function on a sector at `z` extends continuously to the closure of the sector. Its values on `Y_ℂ` near `z` do not change if we continue it along a path near `z` in `V^reg` to the same sector or to another one. The restrictions of the flat functions to
`Y_ℂ` are the functions `⟨x, w(x)⟩/κ` for the solutions `w` of the system `dw = m Σ_{b|_Y ≠ 0} dlog(b|_Y) π_b w` with values in `Y_ℂ`, which is stable under this sum, and the flat functions that vanish on `Y_ℂ` near `z` form a space of dimension `codim Y`.
`sig_sector` (Definition 3.3). `Σ^(m)(W)` is the set of the points `x` such that, for one sector at `x`, all real flat functions on this sector have a real limit at `x`. By Lemma 3.1 the condition does not depend on the sector.

HAND PROOF.
2.4. By the chain rule the differential of `P` at `x` is `y ↦ Σ_i y_i ∂_i P(x)`, so it is `0` if and only if all partial derivatives are `0`. At `x = 0` they are `0`, as their degree is `D - 1 ≥ 1`.
2.6. Let `F_z = P + z(Q - P)`. The set of the `z` for which the partial derivatives of `F_z` have a common zero in the projective space is closed (elimination), and it does not contain `0`. So it is finite. Join `0` and `1` by a path that avoids it. Near each value `z_0` of the path the forms `F_z` are joined by the flow of a vector
field `-(dF/dz) · grad F / |grad F|²`, which is `Γ`-equivariant, real-analytic off `0` and homogeneous of degree one. So the flow exists for all times and fixes `0`. The composition of finitely many such flows is a homeomorphism `φ` with `Q ∘ φ = P`, and it maps `{P = 1}` onto `{Q = 1}`.
3.1. (a) On a sector the gradient of `f` satisfies a linear system with a regular singular point along `Y_ℂ`; its exponents `m l_i`, with `l_i ≥ 0` the eigenvalues of `Σ_{b(z) = 0} (b, ·) b`, are not negative. So `f` is Lipschitz near `z`, and the gradient at `y + tv` has for `t → 0` a limit `w(y) ∈ Y_ℂ`, uniformly in `y`. (b) The limit
`w` satisfies the restricted system, and the Euler equation `df_x(x) = κ f(x)` gives `f(y) = ⟨y, w(y)⟩/κ`. (c) A solution of the restricted system on a convex set is determined by one value. So `f` vanishes on `Y_ℂ` near `z` if and only if `w(z) = 0`. (d) There are `dim Y` flat functions with independent restrictions: for a real point `z` of
the closed chamber take the edge functions `p_i` with `α_i(z) ≠ 0`, which are not `0` at the weight `ω_i` and `0` at the others. The claim is locally constant along the points `Re z + u Im z` on the same mirrors, so it holds for each `z`. (e) So `f ↦ w(z)` is onto `Y_ℂ`, its kernel has dimension `n - dim Y`, each solution `w` occurs, and `Y_ℂ`
is stable. (f) The continuation along a path in a small ball does not change the values at the points of `Y_ℂ`: two flat functions with the same germ at a point of two sectors have the same limit, as the limit along each sector is that of one Lipschitz function on an overlap, and finitely many overlaps cover the path.
3.3. Real flat functions are continued to real flat functions. By 3.1 the values at `x` do not change when we go from one sector at `x` to another one. So the condition for one sector gives the condition for each.

FIDELITY.
2.4. `V_ℂ` has the coordinates at the simple roots; `χ.order` is the Coxeter number `h`; `LINEZ.gC cs w` is the action of `w ∈ W`. `MILROT.IsGood` is the definition that all files use; its condition says that the partial derivatives vanish together only at `0`, and `good_form` says that this is the condition on the differential.
2.6. `Γ` is a finite group of linear isometries of `ℂ^N`. "Diffeomorphic": `φ` is a homeomorphism of `ℂ^N` with `φ(0) = 0`, real-analytic in both directions off `0`, that commutes with `Γ` and maps `{P = 1}` onto `{Q = 1}`. The two sets are closed submanifolds that do not contain `0`, so `φ` restricts to a diffeomorphism. The
statement has more than the paper: `φ` is a map of the whole space and `Q ∘ φ = P`.
3.1. The statement is for `m ≥ 1`, as in the paper. `IsSector cs z S`: `S` is a component of the points `x` of a small ball around `z` with `Re(e b(x)) ≠ 0` for the roots `b` with `b(z) = 0`, where `|e| = 1`. `YC cs z` is `Y_ℂ`, the points on all mirrors that contain `z`. "Near `z`" is a ball; its radius `ρ` does not depend on
`f`. In the clause on paths `γ` is a path in the regular points of the ball, `G t` are the germs along it, and `f`, `f'` are flat on `S`, `S'` with the first and the last germ; then both have the same limit at each `y ∈ Y_ℂ` in the ball. `IsFlatY cs m z w N`: `w` has values in `Y_ℂ` and has on `N` the derivative of the system. The roots
have length `1`, so `π_b w = (b, w) b`; `bil` is half the form of the paper, which changes each `f` by one constant factor and not the set of the functions. `2/(m h + 2)` is `1/κ`. `Kz` is the space of the flat functions on `S` with limit `0` on `Y_ℂ` near `z`; the last clause is `dim Kz + dim Y = n`. "Which is stable under this sum" is the
clause before the last three. The reason in the text (the sum commutes with `W_Y`) is not a part of the statement.
3.3. `Sig cs χ m R` is `Σ^(m)(W)`; `R` is the real structure: `R e` is the set of the real flat functions near the regular point `e`, and `Z3Flat.real_ex` shows that it exists. `RLim cs χ m R x S`: all real flat functions on the sector `S` have a real limit at `x`.
All statements are for each finite irreducible `W`, with no theorem of a paper as a hypothesis. No other difference from the paper.

READER VERDICTS

* `good_form`: SAME as the printed statement 2.4: The definition used is homogeneous of degree D, W-invariant, critical point exactly 0; it is stated for each finite Coxeter group. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `pencil`: STRONGER than the printed statement 2.6: Finite exceptional set, and an equivariant homeomorphism of C^N, real-analytic both ways off 0, with Q(phi(x)) = P(x); this gives the printed diffeomorphism. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `sector`: STRONGER than the printed statement 3.1: Extension to the closure, no change under continuation to any sector, the restricted system both ways with its stability, and dimension codim Y; for m >= 1 (print: m >= 2). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `sig_sector`: SAME as the printed statement 3.3: The set has the printed definition; it is also stated that a sector exists and that the choice does not matter, as the text after the definition says. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.Sectors
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open SOLM (IsSolm)
open HREALM (IsRealFormm)
open LOC6Z (bil)
open Z3Flat Z3Sec
open scoped ContDiff
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

/-- **Definition 2.4** -/
theorem good_form (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (P : MvPolynomial B ℂ) :
    MILROT.IsGood cs (m * χ.order + 2) P ↔ P.IsHomogeneous (m * χ.order + 2) ∧ (∀ (w : W) x, MvPolynomial.eval (LINEZ.gC cs w x) P = MvPolynomial.eval x P) ∧
      ∀ x : B → ℂ, fderiv ℂ (fun y => MvPolynomial.eval y P) x = 0 ↔ x = 0 := by
  have h1 : ∀ x : B → ℂ, fderiv ℂ (fun y => MvPolynomial.eval y P) x = 0 ↔ ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i P) = 0 := fun x => by
    constructor
    · intro h i
      have h2 := MILROT.fd_grad P x (Pi.single i 1)
      rw [h] at h2
      simpa [Pi.single_apply] using h2.symm
    · intro h
      refine ContinuousLinearMap.ext fun y => ?_
      rw [MILROT.fd_grad]
      exact Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]
  constructor
  · intro h
    refine ⟨h.hom, h.inv, fun x => ⟨fun k => h.crit x ((h1 x).1 k), ?_⟩⟩
    rintro rfl
    refine (h1 0).2 fun i => ?_
    have h2 : (MvPolynomial.pderiv i P).IsHomogeneous (m * χ.order + 1) := h.hom.pderiv
    have h3 := MILROT.ev_smul h2 (0 : ℂ) (0 : B → ℂ)
    rwa [zero_smul, zero_pow (by omega), zero_mul] at h3
  · rintro ⟨a, b, c⟩
    exact ⟨a, b, fun x k => (c x).1 ((h1 x).2 k)⟩

/-- **Lemma 2.6** -/
theorem pencil {N D : ℕ} (hD : 2 ≤ D) (Γ : Subgroup (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))) [Finite Γ] {P Q : MvPolynomial (Fin N) ℂ}
    (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous D) (iP : ∀ g ∈ Γ, ∀ x : EuclideanSpace ℂ (Fin N), MvPolynomial.eval (g x).ofLp P = MvPolynomial.eval x.ofLp P)
    (iQ : ∀ g ∈ Γ, ∀ x : EuclideanSpace ℂ (Fin N), MvPolynomial.eval (g x).ofLp Q = MvPolynomial.eval x.ofLp Q)
    (cP : ∀ x : EuclideanSpace ℂ (Fin N), fderiv ℂ (fun y : EuclideanSpace ℂ (Fin N) => MvPolynomial.eval y.ofLp P) x = 0 ↔ x = 0)
    (cQ : ∀ x : EuclideanSpace ℂ (Fin N), fderiv ℂ (fun y : EuclideanSpace ℂ (Fin N) => MvPolynomial.eval y.ofLp Q) x = 0 ↔ x = 0) :
    {z : ℂ | ¬ ∀ x : EuclideanSpace ℂ (Fin N), fderiv ℂ (fun y : EuclideanSpace ℂ (Fin N) => MvPolynomial.eval y.ofLp (P + MvPolynomial.C z * (Q - P))) x = 0 ↔ x = 0}.Finite ∧
      ∃ φ : EuclideanSpace ℂ (Fin N) ≃ₜ EuclideanSpace ℂ (Fin N), φ 0 = 0 ∧ ContDiffOn ℝ ω φ {0}ᶜ ∧ ContDiffOn ℝ ω φ.symm {0}ᶜ ∧ (∀ g ∈ Γ, ∀ x, φ (g x) = g (φ x)) ∧
        (∀ x, MvPolynomial.eval (φ x).ofLp Q = MvPolynomial.eval x.ofLp P) ∧ φ '' {x | MvPolynomial.eval x.ofLp P = 1} = {x | MvPolynomial.eval x.ofLp Q = 1} :=
  Z2PENCIL.pencil hD Γ hP hQ iP iQ cP cQ

/-- **Lemma 3.1** -/
theorem sector (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) {z : B → ℂ} {S : Set (B → ℂ)} (hS : IsSector cs z S) :
    -- the continuous extension
    (∀ f, (∀ x ∈ S, IsSolm cs χ m f x) → ∃ F, ContinuousOn F (closure S) ∧ EqOn F f S) ∧
    ∃ ρ > 0, (∀ y ∈ YC cs z, y ∈ Metric.ball z ρ → y ∈ closure S) ∧
      -- the continuation along a path near `z`
      (∀ S', IsSector cs z S' → ∃ r > 0, ∀ (γ : ℝ → B → ℂ) (G : ℝ → (B → ℂ) → ℂ), ContinuousOn γ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball z r ∧ ∀ b ∈ roots cs, pr M b (γ t) ≠ 0) → IsCont cs χ m γ G →
        γ 0 ∈ S → γ 1 ∈ S' → ∀ f f', (∀ x ∈ S, IsSolm cs χ m f x) → (∀ x ∈ S', IsSolm cs χ m f' x) → f =ᶠ[𝓝 (γ 0)] G 0 → f' =ᶠ[𝓝 (γ 1)] G 1 →
          ∀ y ∈ YC cs z, y ∈ Metric.ball z r → ∃ c, Tendsto f (𝓝[S] y) (𝓝 c) ∧ Tendsto f' (𝓝[S'] y) (𝓝 c)) ∧
      -- `Y_ℂ` is stable under the sum
      (∀ y ∈ YC cs z, (∀ b ∈ roots cs, pr M b z ≠ 0 → pr M b y ≠ 0) → ∀ x ∈ YC cs z, ∀ ξ ∈ YC cs z, ∑ b ∈ Nz cs z, ((m : ℂ) * (pr M b x / pr M b y)) • pr M b ξ • cv b ∈ YC cs z) ∧
      -- the restrictions are the functions `⟨x, w(x)⟩/κ`
      (∀ f, (∀ x ∈ S, IsSolm cs χ m f x) → ∃ w, IsFlatY cs m z w (BY cs z ρ) ∧ ∀ y ∈ BY cs z ρ, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)))) ∧
      (∀ r, 0 < r → r ≤ ρ → ∀ w, IsFlatY cs m z w (BY cs z r) → ∃ f, (∀ x ∈ S, IsSolm cs χ m f x) ∧ ∀ y ∈ BY cs z r, Tendsto f (𝓝[S] y.1) (𝓝 (2 / ((m : ℂ) * χ.order + 2) * bil M y.1 (w y)))) ∧
      -- the dimension of the kernel is `codim Y`
      Module.finrank ℂ (Kz cs χ m z S) + Module.finrank ℂ (YC cs z) = Fintype.card B :=
  lem_sector hM χ hm hS

/-- **Definition 3.3**, and the condition does not depend on the sector -/
theorem sig_sector (hM : IsIrreducible M) {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) (x : B → ℂ) :
    (x ∈ Sig cs χ m R ↔ ∃ S, IsSector cs x S ∧ ∀ f, ((∀ z ∈ S, IsSolm cs χ m f z) ∧ ∀ e : Reg cs, vc cs e.1 ∈ S → f ∈ R e) → ∃ y : ℝ, Tendsto f (𝓝[S] x) (𝓝 (y : ℂ))) ∧
      (∃ S, IsSector cs x S) ∧ ∀ S, IsSector cs x S → (x ∈ Sig cs χ m R ↔ RLim cs χ m R x S) :=
  ⟨Iff.rfl, sector_ex hM χ x, fun S hS => sig_iff hM hR (sector_nice hS).1 (sector_nice hS).2.2.1⟩
end MilnorFibres.Sectors
end
#print axioms MilnorFibres.Sectors.good_form
#print axioms MilnorFibres.Sectors.pencil
#print axioms MilnorFibres.Sectors.sector
#print axioms MilnorFibres.Sectors.sig_sector
