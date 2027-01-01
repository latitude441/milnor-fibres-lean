/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step13.Glue

@[expose] public section

/-!
# The bicolouring and the longest element of a parabolic subgroup

HAND PROOF. Let `K` be a set of simple reflections. The parabolic subgroup `W_K` is a Coxeter system
with the generators `s_i`, `i ∈ K`. A bicolouring of `W` restricts to `W_K`, because the generators
of one colour commute already in `W`. The product of the generators of one colour in `W_K` is the
same product over `K` in `W` (`restrictBic_prod`; the products are taken over the same commuting
elements), so the bipartite Coxeter element of `W_K` has the same order in `W_K` and in `W`
(`restrictBic_order`).

`longest_parabolic_eq`: the longest element of `W_K` as a Coxeter group is an element `u` of `W_K`
with `ℓ(u s) < ℓ(u)` for all `s ∈ K`, because the length in `W_K` is the length in `W`. There is
exactly one such element of `W`, namely `w₀(K)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F13.CC

attribute [local instance high] Finset.decidableDforallFinset

open Real

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Reindexing a `noncommProd` over the subtype of a finset onto a filter of the finset. -/
theorem noncommProd_subtype_filter {β : Type*} [Monoid β] (K0 : Finset B) [Fintype (K0 : Set B)]
    (p : B → Prop) [DecidablePred p] (f : B → β)
    (comm1 : (((Finset.univ : Finset (K0 : Set B)).filter (fun i : (K0 : Set B) => p (i : B))) :
      Set (K0 : Set B)).Pairwise (Function.onFun Commute (fun i : (K0 : Set B) => f (i : B))))
    (comm2 : ((K0.filter p : Finset B) : Set B).Pairwise (Function.onFun Commute f)) :
    ((Finset.univ : Finset (K0 : Set B)).filter (fun i : (K0 : Set B) => p (i : B))).noncommProd
        (fun i : (K0 : Set B) => f (i : B)) comm1 =
      (K0.filter p).noncommProd f comm2 := by
  have hset : ((Finset.univ : Finset (K0 : Set B)).filter (fun i : (K0 : Set B) => p (i : B))).map
      (Function.Embedding.subtype (· ∈ (K0 : Set B))) = K0.filter p := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨⟨y, hy⟩, hp, rfl⟩
      exact ⟨hy, hp⟩
    · rintro ⟨hx, hp⟩
      exact ⟨⟨x, hx⟩, hp, rfl⟩
  unfold Finset.noncommProd
  congr 1
  rw [← hset, Finset.map_val, Multiset.map_map]
  rfl

/-- The restricted bicolouring of the parabolic Coxeter system `cs'`. -/
def restrictBic (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K : Set B)
    (cs' : CoxeterSystem (restrictMatrix M K) (parabolic cs K))
    (hsimple : ∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B)) :
    Bicolouring cs' where
  colour i := χ.colour i
  comm i j h := by
    have hc := χ.comm i j h
    show cs'.simple i * cs'.simple j = cs'.simple j * cs'.simple i
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hsimple]
    exact hc

/-- The class products of the restricted bicolouring are the restricted class products. -/
theorem restrictBic_prod (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (cs' : CoxeterSystem (restrictMatrix M (K0 : Set B)) (parabolic cs (K0 : Set B)))
    (hsimple : ∀ i : (K0 : Set B), ((cs'.simple i : parabolic cs (K0 : Set B)) : W) = cs.simple (i : B))
    [Fintype (K0 : Set B)] (b : Bool) :
    (((restrictBic cs χ (K0 : Set B) cs' hsimple).prod b : parabolic cs (K0 : Set B)) : W) =
      χ.prodOn K0 b := by
  unfold Bicolouring.prod Bicolouring.prodOn
  refine (Finset.map_noncommProd _ _ _ (parabolic cs (K0 : Set B)).subtype).trans ?_
  refine (Finset.noncommProd_congr rfl (fun i _ => hsimple i) _).trans ?_
  exact noncommProd_subtype_filter K0 (fun i => χ.colour i = b) cs.simple _ _

/-- `h(K0)` is the order of the bipartite product of the restricted bicolouring. -/
theorem restrictBic_order (cs : CoxeterSystem M W) (χ : Bicolouring cs) (K0 : Finset B)
    (cs' : CoxeterSystem (restrictMatrix M (K0 : Set B)) (parabolic cs (K0 : Set B)))
    (hsimple : ∀ i : (K0 : Set B), ((cs'.simple i : parabolic cs (K0 : Set B)) : W) = cs.simple (i : B))
    [Fintype (K0 : Set B)] :
    (restrictBic cs χ (K0 : Set B) cs' hsimple).order = χ.orderOn K0 := by
  unfold Bicolouring.order Bicolouring.orderOn
  rw [← Subgroup.orderOf_coe, Subgroup.coe_mul, restrictBic_prod, restrictBic_prod]

/-- The longest element of `cs'` is `w₀(K0)`. -/
theorem longest_parabolic_eq [Finite W] (cs : CoxeterSystem M W) (K : Set B)
    (cs' : CoxeterSystem (restrictMatrix M K) (parabolic cs K))
    (hsimple : ∀ i : K, ((cs'.simple i : parabolic cs K) : W) = cs.simple (i : B))
    (hlen : ∀ w : parabolic cs K, cs'.length w = cs.length (w : W)) :
    ((longest cs' Set.univ : parabolic cs K) : W) = longest cs K := by
  have : Finite (parabolic cs K) := Glue.finite_parabolic cs K
  have h1 := Glue.isLongest_longest cs' Set.univ (Glue.finite_parabolic cs' Set.univ)
  have h2 : IsLongest cs K ((longest cs' Set.univ : parabolic cs K) : W) := by
    refine ⟨(longest cs' Set.univ).2, ?_⟩
    intro s hs
    have h := h1.2 ⟨s, hs⟩ (Set.mem_univ _)
    rw [hlen, hlen, Subgroup.coe_mul, hsimple] at h
    exact h
  have h3 := Glue.isLongest_longest cs K (Glue.finite_parabolic cs K)
  exact (Glue.existsUnique_isLongest cs K).unique h2 h3

end F13.CC
