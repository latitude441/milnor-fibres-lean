/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FaceUp
public import Library.MilnorLevels.FixedSetDiagram
public import Library.MilnorLevels.KeptFacetSteps
public import Library.MilnorLevels.ShapeFibres

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 10.1 (1) (`CONN.all_levels`), Theorem 10.2 (`CONN.subgroup_diagram`), Proposition 10.5 (`CONN.kept`).

HAND PROOF

Theorem 10.1 (1). Good forms of degree `mh + 2` exist for each `m ≥ 1` (Theorem 5.1). The proof of part (1) of Theorem 10.1 in `ShapeFibres.lean` needs only a good form of the degree `D`.

Theorem 10.2. For an embedding `σ` of a finite group in `O(k)` the map `g ↦ diag(σ(g), det σ(g))` embeds it in `O(k+1)`, and no value is a reflection. Repeat this for each dimension above `d_0`, and apply `CONN.nodes` (`FixedSetDiagram.lean`), where the main part of the proof is.

Proposition 10.5. An element `a` that keeps the set of the vertices of the facet `e` permutes its names by `β(a)`. If a realization `w` has the shape `x` at `e`, then the renamed realization has the shape `β(a)x` at `e`. So `β(a)` is an automorphism of the type `F`, and `res(ac) = β(a)res(c)`. If `β(a) = 1`, then `a` fixes all vertices of a facet, so it keeps all faces of a complete flag, and `a = 1`.

FIDELITY STATEMENT

* `CONN.all_levels` (Theorem 10.1 (1)). As in `ShapeFibres.lean`, for each `m ≥ 1`.
  AI reader verdict: WEAKER than the printed statement 10.1: Part (1) complete for m >= 1. Missing: part (2). The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
* `CONN.subgroup_diagram` (Theorem 10.2). The hypothesis is the printed one: `Aut(P)` is isomorphic to a subgroup of `O(r)`, `r = d_0`; `r ≥ 3` is enough. The conclusion is that of `CONN.nodes` and is explained in `FixedSetDiagram.lean`.
  AI reader verdict: WEAKER than the printed statement 10.2: parts (1) to (4), also for a polytope of dimension 3, but the dimension of P_H is d_0 + |H| - 1 and not the printed d_0 + l(H), and the two numbers differ in general. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
* `CONN.kept` (Proposition 10.5). `v` is a polytope of dimension `r + 1` and `q` is the type `F` of dimension `r`, so the marked face is a facet. `IsRes q v e res`: in each realization of `v` the list `e` is the list of the vertices of a face that is projectively a realization of `q`, and `res` takes the class of the realization to the class of this face. `A` is a subgroup of `Aut(P)` that carries each vertex of `e` to a vertex of `e`.
  AI reader verdict: SAME as the printed statement 10.5: The injective homomorphism with both formulas; facet = one dimension less. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open F1 F16

open Module

open PT4.G (Cls Cls0 cl cl0 FaceAs)

open PU6 (IsPolytope IsCombIso IsFace)

open PT4.Syd (Ed IsMirror)

open PT4.Grp (combAut)

open PT4.Mp (IsRes)

namespace CONN

/-- a finite group of isometries of R^r is a group of isometries without a reflection of R^d for each d > r -/
theorem lift_iso {G : Type} [Group G] {r : ℕ} (h : ∃ ρ : G →* (Ed r ≃ₗᵢ[ℝ] Ed r), Function.Injective ρ) : ∀ d, r < d → ∃ ρ : G →* (Ed d ≃ₗᵢ[ℝ] Ed d), Function.Injective ρ ∧ ∀ g, ¬ IsMirror (ρ g) := by
  have key : ∀ k, ∃ ρ : G →* (Ed (r + k) ≃ₗᵢ[ℝ] Ed (r + k)), Function.Injective ρ := fun k => by
    induction k with
    | zero => exact h
    | succ k ih => obtain ⟨ρ, hρ⟩ := ih; exact ⟨(PT4.Cor.ext1 (r + k)).comp ρ, (PT4.Cor.ext1_inj (r + k)).comp hρ⟩
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = r + k + 1 := ⟨d - r - 1, by omega⟩
  obtain ⟨ρ, hρ⟩ := key k
  exact ⟨(PT4.Cor.ext1 (r + k)).comp ρ, (PT4.Cor.ext1_inj (r + k)).comp hρ, fun g => PT4.Cor.ext1_not (ρ g)⟩

/-- Theorem 10.2 with its hypothesis (Aut(P) is isomorphic to a subgroup of O(d₀)).
HAND PROOF. For a finite group ρ : G → O(k) the map g ↦ diag(ρ(g), det ρ(g)) is injective and has no reflection among its values; iterate; then `nodes`.
FIDELITY. as `nodes`. -/
theorem subgroup_diagram {I : Type} [Finite I] {r : ℕ} {q : I → Fin r → ℝ} (hr : 3 ≤ r) (hq : IsPolytope q) (h : ∃ ρ : combAut q →* (Ed r ≃ₗᵢ[ℝ] Ed r), Function.Injective ρ) (N : ℕ) :
    ∃ x : ∀ K : Sb q, Nod N K, ∀ K, Nonempty (Fcs N K (fun H _ => x H) (x K)) := nodes N hr hq (lift_iso h)

theorem face_dn {I V : Type} {r d : ℕ} {F : I → Fin r → ℝ} {w : V → Fin d → ℝ} {e : I → V} (h : FaceAs F w e) {Z : Set I} (hZ : IsFace w (e '' Z)) : IsFace F Z := by
  obtain ⟨he, -, φ, c, -, hφ⟩ := h
  obtain ⟨b, a, h1, h2⟩ := hZ
  let L : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight b + (Fintype.linearCombination ℝ a).comp (LinearMap.snd ℝ ℝ (Fin d → ℝ))
  have hL : ∀ x : Fin d → ℝ, L (1, x) = b + ∑ k, a k * x k := fun x => by
    simp [L, Fintype.linearCombination_apply, mul_comm]
  let K := L.comp φ
  have hK : ∀ y : Fin r → ℝ, K (1, y) = K (1, 0) + ∑ k, K (0, Pi.single k 1) * y k := fun y => by
    have e1 : ((1, y) : ℝ × (Fin r → ℝ)) = (1, 0) + ∑ k, y k • ((0, Pi.single k 1) : ℝ × (Fin r → ℝ)) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e1, map_add, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm])
  have hv : ∀ i, K (1, 0) + ∑ k, K (0, Pi.single k 1) * F i k = c i * (b + ∑ k, a k * w (e i) k) := fun i => by
    rw [← hK]
    show L (φ (1, F i)) = _
    rw [(hφ i).2, map_smul, hL, smul_eq_mul]
  refine ⟨K (1, 0), fun k => K (0, Pi.single k 1), fun i => ?_, ?_⟩
  · rw [hv]; exact mul_nonneg (hφ i).1.le (h1 _)
  · ext i
    show i ∈ Z ↔ K (1, 0) + ∑ k, K (0, Pi.single k 1) * F i k = 0
    rw [hv, mul_eq_zero, or_iff_right (hφ i).1.ne']
    have h3 : e i ∈ e '' Z ↔ b + ∑ k, a k * w (e i) k = 0 := by rw [h2]; rfl
    rw [← h3, he.mem_set_image]

/-- Proposition 10.5.
HAND PROOF. An element a that keeps the set of the vertices of the facet e permutes its names by β(a). For a realization w with the shape G at e, the renamed realization has the shape β(a)G at e; so β(a) is an automorphism of the type q and res(ac) = β(a)res(c). If β(a) = 1, then a fixes all vertices of a facet, so a complete flag, so a = 1.
FIDELITY. v is a polytope of dimension r + 1 and q has dimension r: the marked face is a facet. A is a subgroup of Aut(P) that keeps the set of the vertices of e. -/
theorem kept {I V : Type} [Finite I] [Finite V] {r : ℕ} {q : I → Fin r → ℝ} {v : V → Fin (r + 1) → ℝ} {e : I → V} (hv : IsPolytope v) {res : Cls v → Cls q} (h : IsRes q v e res)
    (A : Subgroup (combAut v)) (hA : ∀ a ∈ A, ∀ i, ∃ j, (a : Equiv.Perm V) (e i) = e j) :
    ∃ β : A →* combAut q, Function.Injective β ∧ (∀ (a : A) i, ((a : combAut v) : Equiv.Perm V) (e i) = e ((β a : Equiv.Perm I) i)) ∧ ∀ (a : A) c, res ((a : combAut v) • c) = β a • res c := by
  have w0 : PT4.G.Real v := PT4.G.base hv
  obtain ⟨⟨G0, hG0⟩, -⟩ := h w0
  have he := hG0.1
  choose f hf using fun (a : A) i => hA a.1 a.2 i
  have finj : ∀ a, Function.Injective (f a) := fun a i j hij => he ((a.1 : Equiv.Perm V).injective (by rw [hf, hf, hij]))
  let b : A → Equiv.Perm I := fun a => Equiv.ofBijective (f a) (Finite.injective_iff_bijective.1 (finj a))
  have hb : ∀ (a : A) i, ((a : combAut v) : Equiv.Perm V) (e i) = e (b a i) := fun a i => hf a i
  have hbs : ∀ (a : A) i, ((a : combAut v) : Equiv.Perm V).symm (e i) = e ((b a).symm i) := fun a i => by
    rw [Equiv.symm_apply_eq, hb, Equiv.apply_symm_apply]
  have key : ∀ (a : A) (w : PT4.G.Real v) (G : PT4.G.Real q), FaceAs G.1 w.1 e → FaceAs (fun i => G.1 ((b a).symm i)) (PT4.Cor.rn a.1 w).1 e := fun a w G hG => by
    obtain ⟨⟨G', hG'⟩, -⟩ := h (PT4.Cor.rn a.1 w)
    obtain ⟨-, -, φ, c, hφi, hφ⟩ := hG
    refine ⟨he, hG'.2.1, φ, fun i => c ((b a).symm i), hφi, fun i => ⟨(hφ _).1, ?_⟩⟩
    rw [(hφ _).2, PT4.Cor.rn_apply', hbs]
  have hmem : ∀ a, b a ∈ combAut q := fun a => by
    obtain ⟨⟨G, hG⟩, -⟩ := h w0
    obtain ⟨⟨G', hG'⟩, -⟩ := h (PT4.Cor.rn a.1 w0)
    have h1 := key a w0 G hG
    show IsCombIso q q (b a)
    intro Z
    have cG : ∀ Z, IsFace q Z ↔ IsFace G.1 Z := fun Z => by simpa using G.2.2 Z
    have cG' : ∀ Z, IsFace q Z ↔ IsFace G'.1 Z := fun Z => by simpa using G'.2.2 Z
    have c1 : ∀ Z, IsFace (fun i => G.1 ((b a).symm i)) Z ↔ IsFace G'.1 Z := fun Z => ⟨fun h2 => face_dn hG' (PT4.GConv.face_up h1 h2), fun h2 => face_dn h1 (PT4.GConv.face_up hG' h2)⟩
    have c2 : IsFace G.1 Z ↔ IsFace (fun i => G.1 ((b a).symm i)) (b a '' Z) := by
      constructor
      · rintro ⟨x, y, p1, p2⟩
        refine ⟨x, y, fun i => p1 _, ?_⟩
        ext i; rw [Equiv.image_eq_preimage_symm, Set.mem_preimage, p2]; rfl
      · rintro ⟨x, y, p1, p2⟩
        refine ⟨x, y, fun i => by simpa using p1 (b a i), ?_⟩
        ext i
        have : b a i ∈ b a '' Z ↔ i ∈ Z := (b a).injective.mem_set_image
        rw [← this, p2]; simp
    rw [cG, c2, c1, ← cG']
  let β : A →* combAut q :=
    { toFun := fun a => ⟨b a, hmem a⟩
      map_one' := Subtype.ext (Equiv.ext fun i => he (by rw [← hb]; rfl))
      map_mul' := fun a a' => Subtype.ext (Equiv.ext fun i => he (by
        show e (b (a * a') i) = e (b a (b a' i))
        rw [← hb, ← hb, ← hb]; rfl)) }
  refine ⟨β, fun a a' haa => Subtype.ext (kept_facet hv (h (PT4.G.base hv)).1 a.1 a'.1 (b a) (fun i => hb a i) fun i => ?_), fun a i => hb a i, fun a c => ?_⟩
  · have : b a = b a' := congrArg Subtype.val haa
    rw [this]; exact hb a' i
  · obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
    obtain ⟨⟨G, hG⟩, h2⟩ := h w
    rw [h2 G hG]
    refine (h (PT4.Cor.rn a.1 w)).2 (PT4.Cor.rn (β a) G) ?_
    have e1 : (PT4.Cor.rn (β a) G).1 = fun i => G.1 ((b a).symm i) := funext fun i => PT4.Cor.rn_apply' (β a) G i
    rw [e1]; exact key a w G hG

theorem all_levels (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {d : ℕ} (hd : 4 ≤ d) (hdim : DimOK cs d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : MILROT.GG cs (m * χ.order + 2) ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), ∃ (Θ : Cls v ≃ₜ hQ.Lev) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb (MILROT.GG cs (m * χ.order + 2)) hQ.Lev),
        (∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w)) := by
  haveI : Nonempty B := hM.1
  exact fibre_shapes cs (m * χ.order + 2) (by omega) (OddJoin.good_ex χ m hM hm) hd hdim N

end CONN

end
