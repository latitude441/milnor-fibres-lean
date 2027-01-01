/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OddLevelAll
public import Library.MilnorTools.SpringerEigen
public import Library.MilnorSteps.FixedPlanes

@[expose] public section

/-!
# Lemma 7.7: the condition of Lemma 7.6

HAND PROOF

**Statement.** Let `m ≥ 3`. For each closed `H` with `s = dim E_H = 2` and each good form `f`, the form `f|_E` has a zero in `P(E)` that is not special, or the special lines in `𝒳` form at most one orbit of `N_G(H)`.

**Proof.** As `n ≥ 2`, we have `h ≥ 3` and `D = mh + 2 ≥ 11`. Suppose that all zeros of `f|_E` are special and that there are two different orbits of special lines in `𝒳`. These lines contain no zeros of `f`. So the image of `N_G(H)` in `PGL(E)` is a finite group with at least three
orbits of special lines. The orbit equation of a finite group on the projective line leaves two cases for `D ≥ 11`, because `mh = 10` has no solution with `m, h ≥ 3`: the image is dihedral of order `2D`, or `D` is `20` or `30` and the image has the order `60`.
The group `μ_D` is central in `G`. So a commutator of two elements of `N_G(H)` acts on `E` as an element of `W`. The order of an eigenvalue of an element of `W` divides a degree of `W`, so it is at most `h`.
In the dihedral case let `τ` keep the lines of `x` and `νx` with the eigenvalues `α, β`, such that `α/β` has the order `D`. Then `τντ⁻¹ν⁻¹(νx) = (β/α) νx`. So `D ≤ h`, a contradiction.
In the other case a product of commutators has an eigenvalue of order `10`: the eigenvalues of an element with an image of order `5` have the order `5` or `10`, and the square of an element with an image of order `2` is `-1`. So `h ≥ 10` and `D ≥ 32`, a contradiction.

FIDELITY STATEMENT

**The Lean statement and the text.** `E` is any unitary model of `V_ℂ` with the action of `G = W × μ_D` (`IsVC L`), `EH E H` is the fixed space of `H`, `Closed E H` says that `H` is the group of all elements that fix it, and `dm E H` is its dimension. `f` is a `G`-invariant form of degree `D = mh + 2` whose only
critical point is `0`. `SpL H x` says that the line of `x` is special, and `InX` that it is in `𝒳`, that is, it meets the period cone; `Φ'` is any period map. "At most one orbit" is: each two such lines are in one orbit of `N_G(H)`.
The lemma of the text says that the condition of Lemma 7.6 holds; this condition is the conclusion here.

READER VERDICTS

* `plane_orbits` (Lemma 7.7)
  AI reader verdict: SAME as the printed Lemma 7.7: the printed condition of 7.6 is itself an "or": a zero that is not special, or at most one orbit of special lines that meet the period cone; m >= 3, each closed H with s = 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
noncomputable section
namespace MilnorFibres.PlaneOrbits
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Fr1M Fr1Q Z3Stage Z3Planes
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}

/-- **Lemma 7.7.** -/
theorem plane_orbits (hI : F16.IsIrreducible M) (hm : 3 ≤ m) (hL : IsVC (χ := χ) (m := m) L) {f : E → ℂ} [Iv (GD χ m) f]
    (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) {H : Subgroup (GD χ m)} (cl : Closed E H) (hd : dm E H = 2) {st : B → B} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hH : EXTENDM.IsHolForm cs χ st m Φ') :
    (∃ x ∈ EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬ SpL H x) ∨
      ∀ x y : E, SpL H x → InX cs χ st m Φ' L x → SpL H y → InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer (H : Set (GD χ m)), ∃ c : ℂ, c ≠ 0 ∧ g • x = c • y := by
  rcases PLUF.o1_all hI hm hL hf nd H ((dm_eq hL H).symm.trans hd) with ⟨x, h1, h2, h3, h4⟩ | h
  · exact Or.inl ⟨x, h1, h2, h3, fun ⟨_, _, g, hg, hk, hn⟩ => hn (h4 g hg hk)⟩
  · exact Or.inr fun x y a1 a2 b1 b2 => h x y ((special_iff hI (by omega) hL cl hd hst hH x).2 ⟨a1, a2⟩) ((special_iff hI (by omega) hL cl hd hst hH y).2 ⟨b1, b2⟩)

end MilnorFibres.PlaneOrbits
end
