/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.MainTheorem

/-!
# The equivalences of the fixed sets after Theorem 1.1

PRINTED TEXT (Section 1.1, after Theorem 1.1): "In particular the equivalence restricts to a homotopy equivalence between the fixed sets of each subgroup of $W\times\mu_D$, and these restrictions are compatible with the inclusions of the fixed sets. So one map from the complex to the Milnor fibre gives all these equivalences, and this is what the theorem adds."

HAND PROOF. Let `f : A → B` be a `G`-homotopy equivalence with inverse `f'`. For a subgroup `H` the map `f` takes a point fixed by `H` to such a point, since `h f(x) = f(h x) = f(x)`; the same holds for `f'`. The two homotopies are through equivariant maps, so they also keep the points fixed by `H`. Hence the restrictions `f^H` and `f'^H`
are inverse to each other up to homotopy. For `K ≤ H` the maps `f^K` and `f^H` are restrictions of the one map `f`, so the square with the inclusions `A^H ⊂ A^K` and `B^H ⊂ B^K` commutes. Apply this to the equivalence of Theorem 1.1.

FIDELITY. `fixed_sets` is the general statement: `Fx H A` is the set of the points of `A` fixed by all elements of `H`, `fxm f hf H` is the restriction of `f` to `Fx H A → Fx H B`, and `incl` is the inclusion of the fixed set of the larger group in that of the smaller group. `main_fixed` is the printed sentence: for each finite irreducible `W`, each two-colouring, `m ≥ 2`,
each good form `Q` and both signs of the rotation there is one continuous map `f` from the geometric realization of the complex to `{Q = 1}` that commutes with `W × μ_D`, such that for every subgroup `H` of `W × μ_D` its restriction to the fixed sets is (the map of) a homotopy equivalence, and the squares commute. Empty fixed sets are allowed. There is no hypothesis beyond those of Theorem 1.1 and no cited theorem.

Reader verdicts:
- `MilnorFibres.FixedSetMaps.fixed_sets`: STRONGER, Section 1.1, after Theorem 1.1 (the general statement): Any group and any two G-homotopy equivalent spaces.
- `MilnorFibres.FixedSetMaps.main_fixed`: SAME, Section 1.1, after Theorem 1.1: One equivariant map |Delta| -> {Q=1}, for R and for its inverse, restricts to a homotopy equivalence on the fixed sets of each subgroup, compatible with the inclusions.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FixedSetMaps
open F1 F16 MILROT N3REC

section Gen
variable {G A B : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]

/-- the inclusion of the fixed set of `H` in the fixed set of a smaller group `K` -/
def incl (A : Type) [MulAction G A] {K H : Subgroup G} (h : K ≤ H) (x : Fx H A) : Fx K A := ⟨x.1, fun g hg => x.2 g (h hg)⟩

/-- **one equivariant equivalence gives the equivalences of all fixed sets**, compatible with the inclusions -/
theorem fixed_sets (h : GEquiv G A B) : ∃ (f : C(A, B)) (hf : Eqv G f),
    (∀ H : Subgroup G, ∃ e : ContinuousMap.HomotopyEquiv (Fx H A) (Fx H B), e.toFun = fxm f hf H) ∧
    ∀ (K H : Subgroup G) (hKH : K ≤ H) (x : Fx H A), fxm f hf K (incl A hKH x) = incl B hKH (fxm f hf H x) := by
  obtain ⟨f, f', hf, hf', h1, h2⟩ := h
  refine ⟨f, hf, fun H => ⟨⟨fxm f hf H, fxm f' hf' H, ?_, ?_⟩, rfl⟩, fun K H hKH x => rfl⟩
  · exact GHo.fx h1 (fun g x => by change f' (f (g • x)) = g • f' (f x); rw [hf, hf']) (fun g x => rfl) H
  · exact GHo.fx h2 (fun g x => by change f (f' (g • x)) = g • f (f' x); rw [hf', hf]) (fun g x => rfl) H
end Gen

/-- **the text after Theorem 1.1**: one map gives the homotopy equivalences of the fixed sets of all subgroups of `W × μ_D`, and they are compatible with the inclusions -/
theorem main_fixed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m)
    (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a) :
    letI := a; haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
    ∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), hQ.Lev)) (hf : Eqv (MILROT.GG cs (m * χ.order + 2)) f),
      (∀ H : Subgroup (MILROT.GG cs (m * χ.order + 2)), ∃ e : ContinuousMap.HomotopyEquiv (Fx H (HXP3T95HT.R (MILROT.Kx χ m))) (Fx H hQ.Lev), e.toFun = fxm f hf H) ∧
      ∀ (K H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hKH : K ≤ H) (x : Fx H (HXP3T95HT.R (MILROT.Kx χ m))), fxm f hf K (incl _ hKH x) = incl hQ.Lev hKH (fxm f hf H x) := by
  letI := a
  haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
  exact fixed_sets ((MilnorFibres.MainTheorem.main cs hM χ m hm).2.2 Q hQ s a h)
end MilnorFibres.FixedSetMaps
end
#print axioms MilnorFibres.FixedSetMaps.fixed_sets
#print axioms MilnorFibres.FixedSetMaps.main_fixed
