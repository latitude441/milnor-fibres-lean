/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step16.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step32.Main

@[expose] public section

/-!
# The two half rotations, and the change of the index set

HAND PROOF. The first statements repeat known facts about the maps `τ_+`, `τ_-` on the almost positive roots (involutions; the rotation `R` is their
product and a bijection), about the colour products and about `x_a`; they are used from earlier files, or hold by definition. The other statements are
about an injective map `e` of the nodes of a second Coxeter system into the nodes of the first one that keeps the Coxeter matrix. The two forms agree
along `e`, because they agree on simple roots. So a simple reflection commutes with the linear map `e_*`, and by induction on words so does each
element: `φ(g) e_*(v) = e_*(g v)`, where `φ` is the homomorphism `s_k ↦ s_(e k)`. A vector orthogonal to all the roots `α_(e k)` is fixed by the image
of `φ`. So `e_*` sends almost positive roots to almost positive roots. For the product of one colour, `prod_mapDomain` splits the sum over the nodes
of this colour into the nodes in the image of `e` and the other nodes.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace BaseApi

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem tauOrbit_eq32 [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    tauOrbit χ = F32.tauOrbit (⟨χ.colour, χ.comm⟩ : F32.Bicolouring cs) := by
  rfl

theorem tau_eq16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ a, Sphi χ a = tauC χ true a) ∧
      (∀ a, Rphi χ a = tauC χ true (tauC χ false a)) ∧
      (∀ a ∈ aPos cs, Sphi χ (Rphi χ a) = tauC χ false a) ∧
      ∀ e, ∀ a ∈ aPos cs, tauC χ e (tauC χ e a) = a := by
  exact F20.tau_eq cs (F20.Glue.ofF16 χ)

theorem tau_aPos16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ e, ∀ a ∈ aPos cs, tauC χ e a ∈ aPos cs) ∧
      Set.BijOn (Rphi χ) (aPos cs : Set (B →₀ ℝ)) (aPos cs : Set (B →₀ ℝ)) := by
  exact F32.tau_aPos cs ⟨χ.colour, χ.comm⟩

theorem prod_apply16 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v =
      v - ∑ i ∈ Finset.univ.filter (fun i => χ.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) v) • simpleRoot i := by
  exact F20.Glue.prod_apply cs (F20.Glue.ofF16 χ) b v

theorem prod_mul_self16 [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    χ.prod b * χ.prod b = 1 := by
  exact F20.Glue.prod_mul_self cs (F20.Glue.ofF16 χ) b

theorem xv_eq_iff16 [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a y : B →₀ ℝ) :
    xv χ a = y ↔ y - F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) y = a := by
  exact F20.Glue.xv_eq_iff cs (F20.Glue.ofF16 χ) a y

theorem form_mapDomain {B' : Type} {M' : CoxeterMatrix B'} (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l))
    (k : B') (v : B' →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (e k)) (Finsupp.mapDomain e v) =
      F16.CoxeterMatrix.geometricForm M' (simpleRoot k) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single j a =>
    rw [Finsupp.mapDomain_single]
    unfold simpleRoot
    rw [F16.Glue.geometricForm_single_single, F16.Glue.geometricForm_single_single, hM k j]

theorem transport_simple {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) (k : B') (v : B' →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple (e k)) (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (cs'.simple k) v) := by
  rw [F16.Glue.geometricRepresentation_simple_apply cs, F16.Glue.geometricRepresentation_simple_apply cs',
    Finsupp.mapDomain_sub, Finsupp.mapDomain_smul, form_mapDomain e hM k v]
  congr 2
  unfold simpleRoot
  rw [Finsupp.mapDomain_single]

theorem transport_apply {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) (φ : W' →* W)
    (hφ : ∀ k, φ (cs'.simple k) = cs.simple (e k)) (g : W') (v : B' →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (φ g) (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' g v) := by
  induction g using CoxeterSystem.simple_induction_left cs' with
  | one => simp [F16.Glue.geometricRepresentation_one_apply]
  | mul_simple_left g k ih =>
    rw [map_mul, hφ, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_mul_apply,
      ih, transport_simple cs cs' e hM]

theorem transport_fix {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (e : B' → B) (φ : W' →* W) (hφ : ∀ k, φ (cs'.simple k) = cs.simple (e k))
    (x : B →₀ ℝ) (hx : ∀ k, F16.CoxeterMatrix.geometricForm M (simpleRoot (e k)) x = 0) (g : W') :
    F16.CoxeterSystem.geometricRepresentation cs (φ g) x = x := by
  induction g using CoxeterSystem.simple_induction_left cs' with
  | one => simp [F16.Glue.geometricRepresentation_one_apply]
  | mul_simple_left g k ih =>
    rw [map_mul, hφ, F16.Glue.geometricRepresentation_mul_apply, ih,
      F16.Glue.geometricRepresentation_simple_apply, hx k]
    simp

theorem exists_lift {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') (e : B' → B) (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∃ φ : W' →* W, ∀ k, φ (cs'.simple k) = cs.simple (e k) := by
  have hl : M'.IsLiftable (fun k => cs.simple (e k)) := by
    intro k l
    rw [hM]
    exact cs.simple_mul_simple_pow _ _
  exact ⟨cs'.lift ⟨fun k => cs.simple (e k), hl⟩, fun k => by simp⟩

theorem mapDomain_mem_aPos [Fintype B] [Finite W] {B' W' : Type} [Fintype B'] [Group W'] [Finite W']
    {M' : CoxeterMatrix B'} (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') (e : B' → B)
    (hM : ∀ k l, M' k l = M (e k) (e l)) :
    ∀ a' ∈ aPos cs', Finsupp.mapDomain e a' ∈ aPos cs := by
  intro a' ha'
  obtain ⟨φ, hφ⟩ := exists_lift cs cs' e hM
  rw [F16.mem_aPos] at ha' ⊢
  have hs : ∀ k, (simpleRoot (e k) : B →₀ ℝ) = Finsupp.mapDomain e (simpleRoot k) := by
    intro k
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  rcases ha' with ⟨⟨g, k, hgk⟩, hnn⟩ | ⟨k, hk⟩
  · left
    have hmd : Finsupp.mapDomain e a' = CoxeterSystem.geometricRepresentation cs (φ g) (simpleRoot (e k)) := by
      rw [hs, transport_apply cs cs' e hM φ hφ, hgk]
    refine ⟨⟨φ g, e k, hmd.symm⟩, ?_⟩
    intro i
    have hnn' : ∀ a, 0 ≤ a' a := hnn
    unfold Finsupp.mapDomain
    rw [Finsupp.sum_apply]
    refine Finset.sum_nonneg (fun a _ => ?_)
    classical
    dsimp only
    rw [Finsupp.single_apply]
    split_ifs
    · exact hnn' a
    · exact le_rfl
  · right
    refine ⟨e k, ?_⟩
    have := (Finsupp.lmapDomain ℝ ℝ e).map_neg (simpleRoot k)
    simp only [Finsupp.lmapDomain_apply] at this
    rw [hk, this, hs]

open Classical in
theorem prod_mapDomain [Fintype B] {B' W' : Type} [Fintype B'] [Group W'] {M' : CoxeterMatrix B'}
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs')
    (e : B' → B) (he : Function.Injective e) (hM : ∀ k l, M' k l = M (e k) (e l))
    (hc : ∀ k, χ'.colour k = χ.colour (e k)) (b : Bool) (v : B' →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (Finsupp.mapDomain e v) =
      Finsupp.mapDomain e (F16.CoxeterSystem.geometricRepresentation cs' (χ'.prod b) v) -
        ∑ l ∈ Finset.univ.filter (fun l => χ.colour l = b ∧ ∀ k, e k ≠ l),
          (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (Finsupp.mapDomain e v)) • simpleRoot l := by
  have hs : ∀ k, (simpleRoot (e k) : B →₀ ℝ) = Finsupp.mapDomain e (simpleRoot k) := by
    intro k
    unfold simpleRoot
    rw [Finsupp.mapDomain_single]
  rw [prod_apply16 cs χ b, prod_apply16 cs' χ' b, Finsupp.mapDomain_sub]
  have hsum : Finsupp.mapDomain e (∑ i ∈ Finset.univ.filter (fun i => χ'.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M' (simpleRoot i) v) • simpleRoot i) =
      ∑ i ∈ Finset.univ.filter (fun i => χ'.colour i = b),
        (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot (e i)) (Finsupp.mapDomain e v)) •
          simpleRoot (e i) := by
    have := map_sum (Finsupp.lmapDomain ℝ ℝ e)
      (fun i => (2 * F16.CoxeterMatrix.geometricForm M' (simpleRoot i) v) • (simpleRoot i : B' →₀ ℝ))
      (Finset.univ.filter (fun i => χ'.colour i = b))
    simp only [Finsupp.lmapDomain_apply] at this
    rw [this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finsupp.mapDomain_smul, form_mapDomain e hM k v, hs k]
  rw [hsum]
  set f : B → (B →₀ ℝ) := fun l =>
    (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot l) (Finsupp.mapDomain e v)) • simpleRoot l with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun l => χ.colour l = b))
    (fun l => ∃ k, e k = l) f
  have h1 : (Finset.univ.filter (fun l => χ.colour l = b)).filter (fun l => ∃ k, e k = l) =
      (Finset.univ.filter (fun i => χ'.colour i = b)).image e := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hl, k, rfl⟩
      exact ⟨k, by rw [hc k]; exact hl, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by rw [← hc k]; exact hk, k, rfl⟩
  have h2 : (Finset.univ.filter (fun l => χ.colour l = b)).filter (fun l => ¬ ∃ k, e k = l) =
      Finset.univ.filter (fun l => χ.colour l = b ∧ ∀ k, e k ≠ l) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
  rw [h1, h2, Finset.sum_image (fun x _ y _ h => he h)] at hsplit
  rw [← hsplit]
  abel

end Exports

end BaseApi

end F49
