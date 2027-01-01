/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step49.StabApi
public import Library.ParkingComplex.Step49.ProdApi
public import Library.ParkingComplex.Step49.ParaApi
public import Library.ParkingComplex.Step49.CoconnApi
public import Library.ParkingComplex.Step49.RotApi
public import Library.ParkingComplex.Step49.LinkApi
public import Library.ParkingComplex.Step16.Main

@[expose] public section

/-!
# Compatibility, stabilisers, products and links: collected statements

HAND PROOF. This file collects results of the files of this folder; each proof is one reference. `compat_c1`: compatibility is symmetric and may be
tested with any power of the rotation `R` that reaches a negative simple root. `stab_perp`: an element fixes each vector orthogonal to the `α_j`, `j ∈
J`, exactly when it is in the parabolic subgroup `W_J`. `prod_cpf`: for a system that is a product of blocks, the parking complex of the blocks is
isomorphic to that of the system, with the group action. `rot_neg`: each orbit of `R` meets the negative simple roots; in the irreducible case an
orbit of the two half rotations contains exactly `-α_i` and `-α_(i*)` for one `i`, with `*` the opposition, and only one negative simple root if the
longest element is `-1`. `link_neg_restrict`, `link_neg`: the link of `-α_i` is the cluster complex for the nodes different from `i`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section CORE1

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem compat_c1 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ a b ↔ Compat χ b a) ∧
      ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ (k : ℕ) (i : B),
        (Rphi χ)^[k] a = -simpleRoot i → (Compat χ a b ↔ ((Rphi χ)^[k] b) i = 0) := by
  exact C1Api.compat_c1 cs χ

theorem stab_perp [Finite W] (cs : CoxeterSystem M W) (J : Set B) (w : W) :
    (∀ x : B →₀ ℝ, (∀ j ∈ J, F16.CoxeterMatrix.geometricForm M (simpleRoot j) x = 0) →
        F16.CoxeterSystem.geometricRepresentation cs w x = x) ↔ w ∈ parabolic cs J := by
  exact StabApi.stab_perp cs J w

theorem prod_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (pres : ParaPres B W)
    (hgen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = cs.simple (pres.e j i))
    (hmat : ∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i'))
    (hcol : ∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i))
    (hinj : Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2))
    (hcross : ∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2)
    (hcov : ∀ b, ∃ j i, pres.e j i = b) :
    let ι : PVtx pres → CPFVtx B := fun x =>
      ⟨Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.root,
        Finsupp.mapDomain (pres.e (ofLex x).1) (ofLex x).2.pt⟩
    Set.BijOn ι ↑(verts (cpfP pres)) ↑(verts (cpf cs χ)) ∧
      (∀ t ⊆ verts (cpfP pres), t ∈ cpfP pres ↔ t.image ι ∈ cpf cs χ) ∧
      ∀ (g : ∀ j, (pres.Q j).G), ∀ x ∈ verts (cpfP pres), ι (pact pres g x) = act cs (pelt pres g) (ι x) := by
  exact ProdApi.prod_cpf cs χ pres hgen hmat hcol hinj hcross hcov

end CORE1

section CORE2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem rot_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a ∈ aPos cs, ∃ (k : ℕ) (i : B), (Rphi χ)^[k] a = -simpleRoot i) ∧
      (IsIrreducible M → ∀ a ∈ aPos cs, ∃ i, -simpleRoot i ∈ tauOrbit χ a ∧
        ∀ j, -simpleRoot j ∈ tauOrbit χ a ↔ (j = i ∨ j = opp cs Set.univ i)) ∧
      (IsIrreducible M → (∀ v, CoxeterSystem.geometricRepresentation cs (longest cs Set.univ) v = -v) →
        ∀ a ∈ aPos cs, ∃! i, -simpleRoot i ∈ tauOrbit χ a) := by
  exact ⟨C1Api.iterate_neg cs χ, RotApi.rot_neg_orbit cs χ, RotApi.rot_neg_unique cs χ⟩

theorem link_neg_restrict [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B)
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W')
    (χ' : Bicolouring cs') (e : B' → B) (he : Function.Injective e) (hrange : ∀ k, k ≠ i ↔ ∃ k', e k' = k)
    (hM : ∀ k l, M' k l = M (e k) (e l)) (hc : ∀ k, χ'.colour k = χ.colour (e k)) :
    (∀ b ∈ aPos cs, b i = 0 ↔ ∃ b' ∈ aPos cs', Finsupp.mapDomain e b' = b) ∧
      (∀ a' ∈ aPos cs', Finsupp.mapDomain e a' ∈ aPos cs) ∧
      ∀ a' ∈ aPos cs', ∀ b' ∈ aPos cs',
        Compat χ (Finsupp.mapDomain e a') (Finsupp.mapDomain e b') ↔ Compat χ' a' b' := by
  exact LinkApi.link_neg_restrict cs χ i cs' χ' e he hrange hM hc

theorem link_neg [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : LinkNegC5 χ := by
  exact LinkApi.link_neg cs χ

end CORE2

end F49
