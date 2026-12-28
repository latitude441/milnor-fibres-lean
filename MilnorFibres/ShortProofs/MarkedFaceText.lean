/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.KeptFacets
import Library.FaceShapes.Face

/-!
# Two remarks on marked faces: the text after Theorem 10.2 and the text after Proposition 10.5

PRINTED TEXT 1 (after Theorem 10.2): "If $K\ne1$ is a proper subgroup of $H$, then $P_H$ has a marked face of the type of $P_K$, and $P_K$ has one of the type of $P$. This gives a face of $P_H$ of the type of $P$, but by (4) it is not one of the faces in (2), although for a suitable $g$ the restriction maps are the same."

PRINTED TEXT 2 (after Proposition 10.5): "Let $K$ be the subgroup of $N_G(H)$ that acts trivially on $\M(P)^H$. Suppose that a polytope has the shape space $\M(P)^H$ with the group $N_G(H)/K$, and that this group keeps a marked facet of the type of $P$ whose restriction map is the inclusion into $\M(P)$. Then $\beta$ takes each element of $N_G(H)/K$ to an element of $G$
that acts on $\M(P)^H$ in the same way, so the action of $N_G(H)/K$ must lift to a homomorphism to $G$."

HAND PROOF 1. Let `e₁` be the marked face of `P_H` of the type of `P_K` for the arrow `a` (`a = 1` in the text), and `e₀` that of `P_K` of the type of `P` for `g`. A face of a face is a face, so `e₁ ∘ e₀` marks a face of `P_H`, in each realization, and it is projectively the realization of `P` that `e₀` gives. So its restriction map is the composite
`c ↦ g⁻¹ ρ_K(ρ(c)) = g⁻¹ a⁻¹ ρ_H(c) = (a g)⁻¹ ρ_H(c)`. This is the restriction map of the marked face of `P_H` in (2) for the element `a g`. The vertices of `e₁ ∘ e₀` are vertices of `e₁`, and by (4) the vertex lists of the faces in (2) are disjoint from that of `e₁`. `P` has a vertex, so the vertex sets are different, for every element.
HAND PROOF 2. By Proposition 10.5 for the whole group there is an injective homomorphism `β` with `res(a c) = β(a) res(c)`. The restriction map is the inclusion of the fixed set, so `β(n)` acts on the point `x` of the fixed set as `n` does.

FIDELITY 1. `Sb q`, `Nod`, `Fcs` are the data of Theorem 10.2 (`CONN.nodes`, `CONN.subgroup_diagram`): `Fcs N H (fun H _ => x H) (x H)` holds the marked faces of the polytope of `H`. In Lean `K` is the smaller subgroup and `a` an automorphism with `a K a⁻¹ ≤ H`; the text is the case `a = 1` (`second_face_one`, for each proper subgroup `K ≠ 1` of `H`).
`second_face`: the composite list is a marked face of the type of `P` with a restriction map; the map is equal to that of the face `e0 (a g)` of (2); and its vertex set is not that of any face `e0 g'` of (2), and is even disjoint from it. Hypotheses: `P` is a polytope with a finite vertex list.
FIDELITY 2. `v` is a polytope of dimension `r + 1`, so the marked face `e` of the type of the `r`-polytope `q` is a facet. `N` is any group (in the text `N_G(H)/K`) that acts on the fixed set `F` of `H` in `M(q)`, `s : N ≃* Aut(v)` and `θ` is a homeomorphism of the shape space `M(v)` with `F` that is equivariant. `kept` says that each automorphism keeps the vertex set of `e`.
"Whose restriction map is the inclusion": `res c` is the point `θ c` of `M(q)`. The conclusion is a homomorphism `β : N → Aut(q)` with `β(n) x = n x` for each `x` in `F`; it is also injective. `lift_quotient` is the printed case `N = N_G(H)/K`, with the action on `F` induced from `N_G(H)`: there is a homomorphism `β` with `β(class of n) x = n x` for each `n` in `N_G(H)` and `x` in `F`.

Reader verdicts:
- `MilnorFibres.MarkedFaceText.lift_quotient`: SAME, the text after Proposition 10.5: A polytope with shape space Fix(H), group N(H)/K and a kept facet gives a homomorphism N(H)/K -> G that acts on Fix(H) in the same way; the data are hypotheses in the text too.
- `MilnorFibres.MarkedFaceText.second_face`: STRONGER, the text after Theorem 10.2: For every pair (K,a) and every g, not one face; same restriction map as a listed face and disjoint from all listed faces; the polytopes of Theorem 10.2 are the hypothesis, as in the text.
- `MilnorFibres.MarkedFaceText.lift_action`: STRONGER, the text after Proposition 10.5 (the general statement): Any group N' and any set of classes; also gives the formula on the vertices.
- `MilnorFibres.MarkedFaceText.res_comp`: WEAKER, the text after Theorem 10.2 (one step): One step only: a face of a face has the composite restriction map. Missing: the comparison with the listed faces, which `second_face` and `second_face_one` give.
- `MilnorFibres.MarkedFaceText.second_face_one`: SAME, the text after Theorem 10.2: For K < H the face of the type of P through P_K is none of the faces in (2), and one of those has the same restriction map; the polytopes of Theorem 10.2 are the hypothesis.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
open PT4.G (Cls Cls0 cl cl0 FaceAs)
open PU6 (IsPolytope)
open PT4.Grp (combAut)
open PT4.Mp (IsRes)
namespace MilnorFibres.MarkedFaceText
open CONN

/-- the restriction map to a face of a face is the composite of the two restriction maps -/
theorem res_comp {I J V : Type} [Finite V] {r s d : ℕ} {q : I → Fin r → ℝ} {p : J → Fin s → ℝ} {v : V → Fin d → ℝ} {ε : I → J} {e : J → V} {ρ : Cls p → Cls q} {ρ' : Cls v → Cls p}
    (h : IsRes q p ε ρ) (h' : IsRes p v e ρ') : IsRes q v (fun i => e (ε i)) fun c => ρ (ρ' c) := by
  refine PT4.Mp.res_of _ fun w => ?_
  obtain ⟨⟨G', hG'⟩, k'⟩ := h' w
  obtain ⟨⟨G, hG⟩, k⟩ := h G'
  exact ⟨G, PT4.Fd.FaceAs.trans hG hG', by rw [k' G' hG', k G hG]⟩

variable {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ}

/-- **the second face of the type of `P`** for an arrow `a` and an element `g` -/
theorem second_face [Finite I] [Nonempty I] (x : ∀ K : Sb q, Nod N K) (F : ∀ K, Fcs N K (fun H _ => x H) (x K)) (K H : Sb q) (a : Arr K H) (g : combAut q) :
    IsRes q (x H).v (fun i => (F H).e K a ((F K).e0 g i)) (fun c => (a.1 * g)⁻¹ • (x H).res c) ∧
    IsRes q (x H).v ((F H).e0 (a.1 * g)) (fun c => (a.1 * g)⁻¹ • (x H).res c) ∧
    ∀ g' : combAut q, Disjoint (Set.range ((F H).e0 g')) (Set.range fun i => (F H).e K a ((F K).e0 g i)) ∧
      Set.range (fun i => (F H).e K a ((F K).e0 g i)) ≠ Set.range ((F H).e0 g') := by
  haveI : Finite (x H).V := @Finite.of_fintype _ (x H).fin
  have h1 := res_comp ((F K).r0 g) ((F H).r1 K a)
  have h2 : (fun c => g⁻¹ • (x K).res ((F H).ρ K a c)) = fun c => (a.1 * g)⁻¹ • (x H).res c := funext fun c => by
    rw [(F H).c1 K a c, smul_smul, mul_inv_rev]
  rw [h2] at h1
  have h3 : ∀ g' : combAut q, Disjoint (Set.range ((F H).e0 g')) (Set.range fun i => (F H).e K a ((F K).e0 g i)) := fun g' =>
    ((F H).d1 g' K a).mono_right (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  refine ⟨h1, (F H).r0 _, fun g' => ⟨h3 g', fun h => ?_⟩⟩
  have h4 := h3 g'
  rw [h, disjoint_self] at h4
  exact (Set.range_nonempty ((F H).e0 g')).ne_empty h4

/-- **the text after Theorem 10.2**: `K ≠ 1` a proper subgroup of `H` -/
theorem second_face_one [Finite I] [Nonempty I] (x : ∀ K : Sb q, Nod N K) (F : ∀ K, Fcs N K (fun H _ => x H) (x K)) (K H : Sb q) (hKH : K.1 < H.1) :
    ∃ ε : I → (x H).V, (∃ (e₁ : (x K).V → (x H).V) (e₀ : I → (x K).V) (ρ₁ : Cls (x H).v → Cls (x K).v), IsRes (x K).v (x H).v e₁ ρ₁ ∧ IsRes q (x K).v e₀ (x K).res ∧ ε = e₁ ∘ e₀) ∧
      IsRes q (x H).v ε (x H).res ∧ (∀ g, Set.range ε ≠ Set.range ((F H).e0 g)) ∧ ∃ g, IsRes q (x H).v ((F H).e0 g) (x H).res := by
  have hc : Nat.card K.1 < Nat.card H.1 := by
    haveI : Finite H.1 := inferInstance
    exact Set.ncard_lt_ncard (s := (K.1 : Set (combAut q))) (t := H.1) hKH (Set.toFinite _)
  let a : Arr K H := ⟨1, hc, fun h hh => by simpa using hKH.le hh⟩
  obtain ⟨h1, h2, h3⟩ := second_face x F K H a 1
  have e : (fun c => (a.1 * 1)⁻¹ • (x H).res c) = (x H).res := funext fun c => by
    change ((1 : combAut q) * 1)⁻¹ • _ = _
    rw [mul_one, inv_one, one_smul]
  rw [e] at h1 h2
  have k := (F K).r0 1
  rw [show (fun c => (1 : combAut q)⁻¹ • (x K).res c) = (x K).res from funext fun c => by rw [inv_one, one_smul]] at k
  exact ⟨_, ⟨_, _, _, (F H).r1 K a, k, rfl⟩, h1, fun g => (h3 g).2, _, h2⟩

/-- **a kept facet with the inclusion as restriction map gives a lift of the action** -/
theorem lift_action {V N' : Type} [Finite I] [Finite V] [Group N'] {F : Set (Cls q)} [MulAction N' F] {v : V → Fin (r + 1) → ℝ} {e : I → V} (hv : IsPolytope v)
    (s : N' ≃* combAut v) (θ : Cls v ≃ₜ F) (hθ : ∀ n c, θ (s n • c) = n • θ c) (h : IsRes q v e fun c => (θ c).1) (hk : ∀ (a : combAut v) i, ∃ j, (a : Equiv.Perm V) (e i) = e j) :
    ∃ β : N' →* combAut q, Function.Injective β ∧ (∀ n i, (s n : Equiv.Perm V) (e i) = e ((β n : Equiv.Perm I) i)) ∧ ∀ (n : N') (y : F), β n • y.1 = (n • y).1 := by
  obtain ⟨β, h1, h2, h3⟩ := kept hv h ⊤ fun a _ i => hk a i
  let t : N' →* (⊤ : Subgroup (combAut v)) := (Subgroup.topEquiv.symm.toMonoidHom).comp s.toMonoidHom
  have ht : ∀ n, ((t n : (⊤ : Subgroup (combAut v))) : combAut v) = s n := fun n => rfl
  refine ⟨β.comp t, h1.comp fun n n' hn => s.injective (congrArg Subtype.val hn), fun n i => h2 (t n) i, fun n y => ?_⟩
  obtain ⟨c, rfl⟩ := θ.surjective y
  exact (h3 (t n) c).symm.trans (congrArg Subtype.val (hθ n c))

/-- the fixed set `M(P)^H` -/
def FixS (H : Subgroup (combAut q)) : Set (Cls q) := {c | ∀ h ∈ H, h • c = c}

/-- the normalizer acts on the fixed set -/
instance actN (H : Subgroup (combAut q)) : MulAction (Subgroup.normalizer (H : Set (combAut q))) (FixS H) where
  smul n c := ⟨n.1 • c.1, fun h hh => by
    have h2 := (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (H : Set (combAut q))).inv_mem n.2) h).1 hh
    have h3 := c.2 _ h2
    simp only [Subgroup.coe_inv, inv_inv] at h3
    calc h • n.1 • c.1 = n.1 • (n.1⁻¹ * h * n.1) • c.1 := by simp only [smul_smul]; congr 1; group
      _ = n.1 • c.1 := congrArg _ (by simpa using h3)⟩
  one_smul c := Subtype.ext (one_smul _ _)
  mul_smul n n' c := Subtype.ext (mul_smul _ _ _)

/-- **the text after Proposition 10.5**: `K` is the kernel of the action of `N_G(H)` on `M(P)^H` -/
theorem lift_quotient {V : Type} [Finite I] [Finite V] (H : Subgroup (combAut q)) (K : Subgroup (Subgroup.normalizer (H : Set (combAut q)))) [K.Normal] (hK : ∀ n, n ∈ K ↔ ∀ y : FixS H, n • y = y)
    {v : V → Fin (r + 1) → ℝ} {e : I → V} (hv : IsPolytope v) (s : (Subgroup.normalizer (H : Set (combAut q)) ⧸ K) ≃* combAut v) (θ : Cls v ≃ₜ FixS H)
    (hθ : ∀ (n : Subgroup.normalizer (H : Set (combAut q))) c, θ (s (QuotientGroup.mk n) • c) = n • θ c) (h : IsRes q v e fun c => (θ c).1) (hk : ∀ (a : combAut v) i, ∃ j, (a : Equiv.Perm V) (e i) = e j) :
    ∃ β : (Subgroup.normalizer (H : Set (combAut q)) ⧸ K) →* combAut q, Function.Injective β ∧ ∀ (n : Subgroup.normalizer (H : Set (combAut q))) (y : FixS H), β (QuotientGroup.mk n) • y.1 = n.1 • y.1 := by
  obtain ⟨β, h1, h2, h3⟩ := kept hv h ⊤ fun a _ i => hk a i
  let t : (Subgroup.normalizer (H : Set (combAut q)) ⧸ K) →* (⊤ : Subgroup (combAut v)) := (Subgroup.topEquiv.symm.toMonoidHom).comp s.toMonoidHom
  refine ⟨β.comp t, h1.comp fun n n' hn => s.injective (congrArg Subtype.val hn), fun n y => ?_⟩
  obtain ⟨c, rfl⟩ := θ.surjective y
  exact (h3 (t (QuotientGroup.mk n)) c).symm.trans (congrArg Subtype.val (hθ n c))
end MilnorFibres.MarkedFaceText
end
#print axioms MilnorFibres.MarkedFaceText.res_comp
#print axioms MilnorFibres.MarkedFaceText.second_face
#print axioms MilnorFibres.MarkedFaceText.second_face_one
#print axioms MilnorFibres.MarkedFaceText.lift_action
#print axioms MilnorFibres.MarkedFaceText.lift_quotient
