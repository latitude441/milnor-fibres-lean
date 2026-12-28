/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FixedSetLine

/-!
# Section 7.1, the case `s = 1`: `Γ = μ_D`, and `X_E` and `Y_E` are free transitive `Γ`-sets

PRINTED TEXT (Section 7.1): "Fix a good form $f$ and let $Y=\{f=1\}$. [...] For closed $H$ put $E=E_H$, $s=\dim_\C E$, $\Gamma=N_G(H)/H$, $X_E=|\Delta|^H$, $Y_E=Y\cap E$. [...] If $s=1$, then $X'_E=\emptyset$, and $\Gamma$ acts on $E$ by scalars. So $\Gamma=\mu_D$, and $X_E$ and $Y_E$ are free transitive $\Gamma$-sets. This is the case $s=1$ of the condition."

HAND PROOF. Let `s = 1`, `H` closed, and let `N` be the normalizer of `H`. An element `g` of `N` maps the line `E` to itself, so it acts on `E` as a number `u(g)`, and `u(g)^D = 1` (theorem `line` of the module FixedLine). `u` is a homomorphism of `N` to `μ_D`. Its kernel is the set of the `g` in `N` that are the identity on `E`; this is `H`, as `H` is closed. It is onto, since `(1, u)` is central in `G` and acts as `u`. So `Γ = N/H = μ_D`.
`X_E`: theorem `fixed_line` of the module FixedSetLine. `Y_E`: `f` is `G`-invariant, so `N` keeps `Y_E`. A good form is not `0` on `E` outside `0`, so `f(cv) = c^D f(v) = 1` has a solution, and `Y_E` is not empty. Two points `z`, `z'` of `Y_E` differ by exactly one number `u` with `u^D = 1` (theorem `line`), and `u = u(g)` for some `g` in `N`. If `g z = z`, then `u(g) = 1` and `g` is in `H`. So the stabilisers in `Γ` are trivial, also `X'_E` and `Y'_E` are empty.

FIDELITY. `G = GG cs D = W × μ_D`, `D = mh + 2`, acts on `V_ℂ = B → ℂ`. `Fixd H` is `E_H`, `FixD H` is `|Δ|^H`, `Subgroup.normalizer H` is `N_G(H)`. `hE` says `s = 1`; `hc` says that `H` is closed: each `g` in `G` that is the identity on `E_H` is in `H`. `f` is any good form (`IsGood`: homogeneous of degree `D`, `W`-invariant, no critical point outside `0`).
`line_stage`: (1) a homomorphism `u` of `N_G(H)` onto `μ_D` with the kernel `H`, such that `g` acts on `E` as the number `u(g)`: this is `Γ = μ_D`, acting on `E` by scalars; (2) and (3), for `X_E` and for `Y_E`: the set is not empty, `N_G(H)` keeps it, it is transitive, and an element of `N_G(H)` that fixes one point is in `H`. As `H` acts trivially on both sets, this says that they are free transitive `Γ`-sets, and that no point has a nontrivial stabiliser in `Γ` (`X'_E = ∅`, `Y'_E = ∅`). `W` finite irreducible, `m ≥ 2`. No cited theorem.

Reader verdicts:
- `MilnorFibres.LineFibre.line_stage`: STRONGER, Section 7.1, the case s = 1: N(H)/H = mu_D acting by scalars, X_E and Y_E not empty, free and transitive (so X'_E is empty); all m >= 2, the paper has odd m >= 3. The good form f is fixed in Section 7.1 also.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.LineFibre
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT MILROT Z3Flat Z3Per MilnorFibres.RealLocus MilnorFibres.PeriodCone MilnorFibres.FixedSetLine
open MilnorFibres.FixedLine (Fixd mem_Fixd norm_keeps line)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}
variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hst in
/-- **the case `s = 1`** -/
theorem line_stage (H : Subgroup (GG cs (m * χ.order + 2))) (hE : Module.finrank ℂ (Fixd H) = 1) (hc : ∀ g : GG cs (m * χ.order + 2), (∀ z ∈ Fixd H, g • z = z) → g ∈ H)
    {f : MvPolynomial B ℂ} (hf : IsGood cs (m * χ.order + 2) f) : letI := actD χ hM hm2
    (∃ u : Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))) →* rootsOfUnity (m * χ.order + 2) ℂ, Function.Surjective u ∧ u.ker = H.subgroupOf _ ∧ ∀ g, ∀ z ∈ Fixd H, g.1 • z = ((u g : ℂˣ) : ℂ) • z) ∧
    ((FixD χ hM hm2 H).Nonempty ∧ ∀ x ∈ FixD χ hM hm2 H,
      (∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x ∈ FixD χ hM hm2 H) ∧
      (∀ y ∈ FixD χ hM hm2 H, ∃ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x = y) ∧
      ∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x = x → g ∈ H) ∧
    ({z | z ∈ Fixd H ∧ MvPolynomial.eval z f = 1}.Nonempty ∧ ∀ x ∈ {z | z ∈ Fixd H ∧ MvPolynomial.eval z f = 1},
      (∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x ∈ {z | z ∈ Fixd H ∧ MvPolynomial.eval z f = 1}) ∧
      (∀ y ∈ {z | z ∈ Fixd H ∧ MvPolynomial.eval z f = 1}, ∃ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x = y) ∧
      ∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x = x → g ∈ H) := by
  letI := actD χ hM hm2
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨x1, x2, -, x4, x5⟩ := fixed_line χ hM hm2 hst H hE
  obtain ⟨R', Ψ, -, hH, -⟩ := MilnorFibres.PeriodExistence.period_map (m := m) hM χ hm2 hst
  obtain ⟨-, -, l3⟩ := line hM χ hm2 hst hH H hE
  obtain ⟨y1, y2⟩ := l3 f hf
  obtain ⟨z₀, hz₀, hz1⟩ := y1
  have z0 : z₀ ≠ 0 := fun h => by
    rw [h] at hz1
    have h2 := ev_smul hf.hom 0 (0 : B → ℂ)
    rw [smul_zero, hz1, zero_pow (by omega), zero_mul] at h2
    exact one_ne_zero h2
  have us : ∀ (u : rootsOfUnity (m * χ.order + 2) ℂ) (z : B → ℂ), (scal u : GG cs (m * χ.order + 2)) • z = ((u : ℂˣ) : ℂ) • z := fun u z => by
    change ((u : ℂˣ) : ℂ) • LINEZ.gC cs 1 z = _
    rw [LINEZ.gC_one]
  have ce : ∀ u : rootsOfUnity (m * χ.order + 2) ℂ, (scal u : GG cs (m * χ.order + 2)) ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))) := fun u =>
    Subgroup.center_le_normalizer _ (Subgroup.mem_center_iff.2 fun g => Prod.ext ((mul_one g.1).trans (one_mul g.1).symm) (mul_comm _ _))
  have ue : ∀ u v : rootsOfUnity (m * χ.order + 2) ℂ, ((u : ℂˣ) : ℂ) • z₀ = ((v : ℂˣ) : ℂ) • z₀ → u = v := fun u v h => Subtype.ext (Units.ext (smul_left_injective ℂ z0 h))
  have hu : ∀ g : Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), ∃ u : rootsOfUnity (m * χ.order + 2) ℂ, ∀ z ∈ Fixd H, g.1 • z = ((u : ℂˣ) : ℂ) • z := fun g => by
    obtain ⟨u, h, -⟩ := x4 g.1 g.2; exact ⟨u, h⟩
  choose u hu using hu
  let U : Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))) →* rootsOfUnity (m * χ.order + 2) ℂ := MonoidHom.mk' u fun g g' => ue _ _ (by
    rw [← hu _ z₀ hz₀]
    change (g.1 * g'.1) • z₀ = _
    rw [mul_smul, hu g' z₀ hz₀, smul_comm, hu g z₀ hz₀, smul_smul, mul_comm]; rfl)
  have k1 : ∀ g : Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), u g = 1 → g.1 ∈ H := fun g h => hc g.1 fun z hz => by
    rw [hu g z hz, h]; simp
  refine ⟨⟨U, fun v => ⟨⟨scal v, ce v⟩, ue _ _ ?_⟩, ?_, hu⟩, ⟨x1, fun x hx => ⟨fun g hg => x2 g hg x hx, x5 hc x hx⟩⟩, ⟨z₀, hz₀, hz1⟩, fun x hx => ⟨fun g hg => ⟨norm_keeps hg hx.1, (hf.inv' g x).trans hx.2⟩, fun y hy => ?_, fun g hg h => ?_⟩⟩
  · change ((u ⟨scal v, ce v⟩ : ℂˣ) : ℂ) • z₀ = _
    rw [← hu _ z₀ hz₀]; exact us v z₀
  · ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    exact ⟨fun h => k1 g h, fun h => ue _ _ (by
      change ((u g : ℂˣ) : ℂ) • z₀ = _
      rw [← hu g z₀ hz₀, hz₀ g.1 h]; simp)⟩
  · obtain ⟨v, ⟨hv, h1⟩, -⟩ := y2 x hx.1 hx.2 y hy.1 hy.2
    refine ⟨_, ce (rootsOfUnity.mkOfPowEq v hv), ?_⟩
    rw [us, h1]; rfl
  · obtain ⟨v, -, h2⟩ := y2 x hx.1 hx.2 x hx.1 hx.2
    have h3 := h2 ((u ⟨g, hg⟩ : ℂˣ) : ℂ) ⟨by have := (u ⟨g, hg⟩).2; rw [mem_rootsOfUnity] at this; simpa using congrArg Units.val this, by rw [← hu ⟨g, hg⟩ x hx.1]; exact h.symm⟩
    have h4 := h2 1 ⟨one_pow _, (one_smul _ _).symm⟩
    exact k1 ⟨g, hg⟩ (Subtype.ext (Units.ext (h3.trans h4.symm)))
end MilnorFibres.LineFibre
end
#print axioms MilnorFibres.LineFibre.line_stage
