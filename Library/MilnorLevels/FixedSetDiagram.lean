/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.DiagramNodes

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 10.2 (`CONN.nodes`).

HAND PROOF

Theorem 10.2. Induction on `|K|` for the subgroups `K ≠ 1` of `Aut(P)` that fix a class. Each shape space has a model by a basic set with regular maps in both directions, and restriction maps and automorphisms are regular in the models. Let `T` be the model of `M(P)` and `T_H` that of `M(P_H)`. The arrows of `K` are the elements `g` of `Aut(P)`, for `P` itself, and the pairs `(H, g)` with `gHg⁻¹` a proper subgroup of `K`.
For a class `y` fixed by `K` and an arrow there is exactly one point of `T_H` that `ρ_H` takes to `g⁻¹y`, and it is continuous in `y`. The set of the points `(y, (t_j)_j)` with `hy = y` for `h ∈ K` and `ρ_H(t_j) = g⁻¹y` is a basic set, its projection to `y` is a homeomorphism onto the fixed set, and the normalizer `N(K)` acts on it by regular maps that permute the coordinates `t_j`. Its points give realizations of the `P_H` with regular coordinates. `N(K)` acts freely on the arrows.
The theorem on group actions with marked faces, which is proved in this library, gives in the dimension `d_0 + |K| - 1` the polytope `P_K`, the isomorphism `s_K` and the marked faces with disjoint vertex lists. The map `ρ_K` is the restriction map of the arrow `g = 1`, so it is regular, and the induction goes on.

FIDELITY STATEMENT

* `CONN.nodes` (Theorem 10.2). `q` is the polytope `P`, `r = d_0` its dimension; here `r ≥ 3` is enough. `Sb q` is the set of the subgroups `K ≠ 1` of `Aut(P)` that fix a class. `Nod N K` is a polytope `P_K` of dimension `r + |K| - 1` with more than `N` vertices, the isomorphism `s : N(K) → Aut(P_K)`, and the closed embedding `res` with the image `M(P)^K` and `res(s(g)c) = g res(c)`: this is part (1).
`Fcs` has the parts (2) to (4): the marked faces `e0 g` of the type of `P` with the restriction maps `c ↦ g⁻¹ res(c)`; the marked faces `e H a` of the type of `P_H` with `res_H ∘ ρ = a⁻¹ res_K`; all these vertex lists are pairwise disjoint, and `s(n)` carries the face of `g` to that of `ng`.
`CONN.nodes` has as hypothesis that `Aut(P)` is a group of isometries without reflections in each dimension above `r`. `CONN.subgroup_diagram` (`KeptFacets.lean`) has the printed hypothesis that `Aut(P)` is isomorphic to a subgroup of `O(d_0)`. No published theorem is a hypothesis.
  AI reader verdict: WEAKER than the printed statement 10.2: as `CONN.subgroup_diagram`, with another hypothesis on the group: the dimension d_0 + l(H) is missing. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open Module Set

open PT4.G (Cls Cls0 cl cl0)

open PU6 (IsPolytope)

open PT4.Syd (Ed IsMirror)

open PT4.Grp (combAut)

open PT4.Mp (IsRes)

namespace CONN

section Diagram

variable {I : Type} {r : ℕ} (q : I → Fin r → ℝ)

/-- the subgroups K ≠ 1 of Aut(q) that fix a class -/
abbrev Sb : Type := {K : Subgroup (combAut q) // K ≠ ⊥ ∧ ∃ c : Cls q, ∀ h ∈ K, h • c = c}

variable {q}

/-- the normalizer -/
abbrev Nm (K : Sb q) : Subgroup (combAut q) := Subgroup.normalizer (K.1 : Set (combAut q))

/-- the arrows from H to K: the automorphisms g with g H g⁻¹ < K -/
abbrev Arr (H K : Sb q) : Type := {g : combAut q // Nat.card H.1 < Nat.card K.1 ∧ ∀ h ∈ H.1, g * h * g⁻¹ ∈ K.1}

instance arrA (H K : Sb q) : MulAction (Nm K) (Arr H K) where
  smul n a := ⟨n.1 * a.1, a.2.1, fun h hh => by
    have h1 := (Subgroup.mem_normalizer_iff.1 n.2 _).1 (a.2.2 h hh)
    simpa [mul_assoc] using h1⟩
  one_smul a := Subtype.ext (one_mul _)
  mul_smul n n' a := Subtype.ext (mul_assoc _ _ _)

/-- the dimension of the polytope of K -/
abbrev dm (K : Sb q) : ℕ := r + (Nat.card K.1 - 1)

variable (N : ℕ)

/-- a polytope for K: its space is M(q)^K and its group is N(K) -/
structure Nod (K : Sb q) : Type 1 where
  V : Type
  fin : Fintype V
  v : V → Fin (dm K) → ℝ
  s : Nm K ≃* combAut v
  res : Cls v → Cls q
  big : N < Fintype.card V
  poly : IsPolytope v
  ce : Topology.IsClosedEmbedding res
  rng : Set.range res = {c | ∀ h ∈ K.1, h • c = c}
  eqv : ∀ (g : Nm K) c, res (s g • c) = g.1 • res c
  reg : RegRes res

/-- the marked faces of the polytope y of K: of the type q for each automorphism of q, and of the types of the polytopes x of the smaller subgroups for the arrows -/
structure Fcs (K : Sb q) (x : ∀ H : Sb q, Nat.card H.1 < Nat.card K.1 → Nod N H) (y : Nod N K) : Type where
  e0 : combAut q → I → y.V
  e : ∀ (H : Sb q) (a : Arr H K), (x H a.2.1).V → y.V
  ρ : ∀ (H : Sb q) (a : Arr H K), Cls y.v → Cls (x H a.2.1).v
  r0 : ∀ g, IsRes q y.v (e0 g) fun c => g⁻¹ • y.res c
  r1 : ∀ H a, IsRes (x H a.2.1).v y.v (e H a) (ρ H a)
  c1 : ∀ H a c, (x H a.2.1).res (ρ H a c) = a.1⁻¹ • y.res c
  d0 : ∀ g g', g ≠ g' → Disjoint (Set.range (e0 g)) (Set.range (e0 g'))
  d1 : ∀ g H a, Disjoint (Set.range (e0 g)) (Set.range (e H a))
  d2 : ∀ (i j : Σ H, Arr H K), i ≠ j → Disjoint (Set.range (e i.1 i.2)) (Set.range (e j.1 j.2))
  m0 : ∀ (n : Nm K) g i, e0 (n.1 * g) i = (y.s n : Equiv.Perm y.V) (e0 g i)
  m1 : ∀ (n : Nm K) H a i, e H (n • a) i = (y.s n : Equiv.Perm y.V) (e H a i)

/-- the kinds of the marked faces for K -/
abbrev Kd (K : Sb q) : Type := Option {H : Sb q // Nat.card H.1 < Nat.card K.1}

theorem step [Finite I] (hr : 3 ≤ r) (hq : IsPolytope q) (emb : ∀ d, r < d → ∃ ρ : combAut q →* (Ed d ≃ₗᵢ[ℝ] Ed d), Function.Injective ρ ∧ ∀ g, ¬ IsMirror (ρ g)) (K : Sb q) (x : ∀ H : Sb q, Nat.card H.1 < Nat.card K.1 → Nod N H) :
    ∃ y : Nod N K, Nonempty (Fcs N K x y) := by
  classical
  haveI : Finite (combAut q) := inferInstance
  haveI : Finite (Subgroup (combAut q)) := inferInstance
  have hK1 : 1 < Nat.card K.1 := by
    haveI : Nontrivial K.1 := (Subgroup.nontrivial_iff_ne_bot _).2 K.2.1
    exact Finite.one_lt_card
  have hd : r < dm K := by show r < r + (Nat.card K.1 - 1); omega
  obtain ⟨ρ, hρ, hm⟩ := emb (dm K) hd
  let Ik : Kd K → Type := fun k => Option.elim k I fun H => (x H.1 H.2).V
  let rk : Kd K → ℕ := fun k => Option.elim k r fun H => dm H.1
  let p : ∀ k : Kd K, Ik k → Fin (rk k) → ℝ := fun k => match k with
    | none => q
    | some H => (x H.1 H.2).v
  let R : ∀ k : Kd K, Cls (p k) → Cls q := fun k => match k with
    | none => id
    | some H => (x H.1 H.2).res
  let A : Kd K → Type := fun k => Option.elim k (combAut q) fun H => Arr H.1 K
  haveI fI : ∀ k, Finite (Ik k) := fun k => match k with
    | none => (inferInstance : Finite I)
    | some H => @Finite.of_fintype _ (x H.1 H.2).fin
  haveI fA : ∀ k, Finite (A k) := fun k => match k with
    | none => (inferInstance : Finite (combAut q))
    | some H => (inferInstance : Finite (Arr H.1 K))
  letI mA : ∀ k, MulAction (Nm K) (A k) := fun k => match k with
    | none => MulAction.compHom (combAut q) (Nm K).subtype
    | some H => arrA H.1 K
  let t : ∀ k, A k → combAut q := fun k => match k with
    | none => id
    | some H => Subtype.val
  obtain ⟨V, fV, v, s, e, ρ', res, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := node hq K.1 K.2.2 (d := dm K) (by omega) (Nm K) (Nm K).subtype (fun g h hh => by
      have h2 := (Subgroup.mem_normalizer_iff.1 ((Nm K).inv_mem g.2) h).1 hh
      simpa using h2) (ρ.comp (Nm K).subtype) (hρ.comp Subtype.val_injective) (fun g hg => absurd hg (hm g))
    (Kd K) Ik rk (fun k => match k with
      | none => hd
      | some H => by show r + (Nat.card H.1.1 - 1) < r + (Nat.card K.1 - 1); have := H.2; have : 0 < Nat.card H.1.1 := Nat.card_pos; omega) p (fun k => match k with
      | none => hq
      | some H => (x H.1 H.2).poly) R (fun k => match k with
      | none => Topology.IsClosedEmbedding.id
      | some H => (x H.1 H.2).ce) (fun k => match k with
      | none => regRes_id
      | some H => (x H.1 H.2).reg) A (fun k g a h => match k, a, h with
      | none, a, h => Subtype.ext (mul_eq_right.1 (@id (@HMul.hMul (combAut q) (combAut q) _ _ g.1 a = a) h))
      | some H, a, h => Subtype.ext (mul_eq_right.1 (congrArg Subtype.val h : g.1 * a.1 = a.1))) t (fun k g a => match k, a with
      | none, a => rfl
      | some H, a => rfl) (fun k a c hc => match k, a with
      | none, a => ⟨_, rfl⟩
      | some H, a => by
        show a.1⁻¹ • c ∈ Set.range (x H.1 H.2).res
        rw [(x H.1 H.2).rng]
        intro h hh
        have h1 := hc _ (a.2.2 h hh)
        rw [mul_smul, mul_smul] at h1
        exact (eq_inv_smul_iff.2 h1 : h • a.1⁻¹ • c = a.1⁻¹ • c)) N
  have hreg : RegRes res := by
    have h1 : res = ρ' none (1 : combAut q) := funext fun c => by
      have h2 := a6 none (1 : combAut q) c
      have h3 : ρ' none (1 : combAut q) c = (1 : combAut q)⁻¹ • res c := h2
      rw [h3, inv_one, one_smul]
    rw [h1]
    exact regRes_res hq a2 (a5 none (1 : combAut q))
  refine ⟨⟨V, fV, v, s, res, a1, a2, a7, a8, a9, hreg⟩, ⟨⟨fun g => e none g, fun H a => e (some ⟨H, a.2.1⟩) a, fun H a => ρ' (some ⟨H, a.2.1⟩) a, fun g => ?_, fun H a => a5 (some ⟨H, a.2.1⟩) a, fun H a c => a6 (some ⟨H, a.2.1⟩) a c, fun g g' h => ?_, fun g H a => ?_, fun i j h => ?_, fun n g i => a4 none n g i, fun n H a i => a4 (some ⟨H, a.2.1⟩) n a i⟩⟩⟩
  · have h1 : ρ' none g = fun c => g⁻¹ • res c := funext fun c => a6 none g c
    have h2 := a5 none g
    rw [h1] at h2; exact h2
  · exact a3 ⟨none, g⟩ ⟨none, g'⟩ fun h1 => h (eq_of_heq (Sigma.mk.inj h1).2)
  · exact a3 ⟨none, g⟩ ⟨some ⟨H, a.2.1⟩, a⟩ fun h1 => by cases (Sigma.mk.inj h1).1
  · refine a3 ⟨some ⟨i.1, i.2.2.1⟩, i.2⟩ ⟨some ⟨j.1, j.2.2.1⟩, j.2⟩ fun h1 => h ?_
    obtain ⟨H, a⟩ := i
    obtain ⟨H', a'⟩ := j
    have h2 := (Sigma.mk.inj h1).1
    have h3 : H = H' := congrArg Subtype.val (Option.some.inj h2)
    subst h3
    exact congrArg _ (eq_of_heq (Sigma.mk.inj h1).2)

/-- Theorem 10.2.
HAND PROOF. Induction on |K|. For K take as kinds q itself with all g ∈ Aut(q), and the polytopes of the smaller subgroups H with the g for which gHg⁻¹ < K. N(K) acts on these arrows freely by left multiplication. g⁻¹ takes the classes fixed by K to classes fixed by H. Apply `node` in the dimension r + |K| - 1.
FIDELITY. `Sb q`: the subgroups K ≠ 1 of Aut(q) that fix a class. `Nod N K`: a polytope of dimension r + |K| - 1 with more than N vertices, the isomorphism s : N(K) → Aut, and the closed embedding `res` onto M(q)^K with res(s(g)c) = g res(c). `Fcs`: the marked faces e0 g of the type q with the restriction maps g⁻¹ res, the marked faces e H a of the type of the polytope of H with res_H ∘ ρ = a⁻¹ res_K, all vertex lists pairwise disjoint (d0, d1, d2), and s(n) carries the face of g to the face of ng (m0, m1). -/
theorem nodes [Finite I] (hr : 3 ≤ r) (hq : IsPolytope q) (emb : ∀ d, r < d → ∃ ρ : combAut q →* (Ed d ≃ₗᵢ[ℝ] Ed d), Function.Injective ρ ∧ ∀ g, ¬ IsMirror (ρ g)) :
    ∃ x : ∀ K : Sb q, Nod N K, ∀ K, Nonempty (Fcs N K (fun H _ => x H) (x K)) := by
  classical
  choose y hy using step N hr hq emb
  let wf : WellFounded fun H K : Sb q => Nat.card H.1 < Nat.card K.1 := (measure fun K : Sb q => Nat.card K.1).wf
  let x : ∀ K : Sb q, Nod N K := wf.fix fun K z => y K z
  refine ⟨x, fun K => ?_⟩
  have h1 : x K = y K fun H _ => x H := wf.fix_eq _ K
  have h2 := hy K fun H _ => x H
  rw [← h1] at h2; exact h2

end Diagram

end CONN

end
