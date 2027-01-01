/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorBase.RootSystem.FormBBridge

@[expose] public section

/-!
# Faces and vertices of the cluster parking function complex

HAND PROOF. The cluster complex `Γ` has the faces `f`: sets of almost positive roots whose different
elements are pairwise compatible. The complex `CPF(W)` has the vertices `(a, u x_a)`, where `a` is
an almost positive root, `u ∈ W`, and `x_a` is the vector with `(1 - c) x_a = a`. Its faces are the
sets `{(a, u x_a) : a ∈ f}` for a face `f` of `Γ` and one element `u`.

All statements follow from this description. A subset of a face of `Γ` is a face of `Γ`. A subset of
a face of `CPF(W)` belongs to the subset of `f` of the roots that occur, with the same `u`
(`cpf_isComplex`). A single vertex is a face with `f = {a}` (`singleton_mem_cpf`). In a face two
vertices with the same root have the same `u` and are thus equal (`cpf_root_injOn`). An element `u'`
of `W` carries the face of `(f, u)` to the face of `(f, u' u)` (`act_mem_cpf`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F16

namespace CpfApi

attribute [local instance high] Finset.decidableDforallFinset

open F1

attribute [local instance] CPFVtx.linearOrder

attribute [local instance] AtomOf.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Membership in the cluster complex `Γ` (D4): a subset of `Φ_{≥-1}` whose distinct elements are pairwise
compatible. -/
theorem mem_gammaC_iff [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  unfold gammaC
  simp only [Finset.mem_filter, Finset.mem_powerset]

/-- Membership in `X = CPF(W)` (D7): `s` is a face iff for some `f ∈ Γ` and ONE `u ∈ W` the vertices of `s`
are exactly the `(a, σ(u) x_a)`, `a ∈ f`. -/
theorem mem_cpf_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W, ∀ v : CPFVtx B,
      v ∈ s ↔ ∃ a ∈ f, (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) = v := by
  let : Fintype W := Fintype.ofFinite W
  unfold cpf
  constructor
  · intro hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨p.1, (Finset.mem_product.1 hp).1, p.2, fun v => Finset.mem_image⟩
  · rintro ⟨f, hf, u, h⟩
    refine Finset.mem_image.2 ⟨(f, u), Finset.mem_product.2 ⟨hf, Finset.mem_univ _⟩, ?_⟩
    ext v
    rw [Finset.mem_image, h v]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (a : B →₀ ℝ) :
    a ∈ aPos cs ↔ a ∈ positiveRoots cs ∨ ∃ i, a = -simpleRoot i := by
  unfold aPos positiveRoots roots
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨⟨w, i, rfl⟩, hn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hn⟩
    · exact Or.inr ⟨i, rfl⟩
  · rintro (⟨⟨w, i, rfl⟩, hn⟩ | ⟨i, rfl⟩)
    · exact Or.inl ⟨⟨w, i, rfl⟩, hn⟩
    · exact Or.inr ⟨i, rfl⟩

theorem gammaC_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∅ ∈ gammaC χ ∧ ∀ s ∈ gammaC χ, ∀ t, t ⊆ s → t ∈ gammaC χ := by
  refine ⟨?_, ?_⟩
  · rw [mem_gammaC_iff]
    refine ⟨Finset.empty_subset _, fun a ha => ?_⟩
    simp at ha
  · intro s hs t hts
    rw [mem_gammaC_iff] at hs ⊢
    exact ⟨hts.trans hs.1, fun a ha b hb hab => hs.2 a (hts ha) b (hts hb) hab⟩

theorem cpf_isComplex [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    IsComplex (cpf cs χ) := by
  classical
  unfold IsComplex
  refine ⟨?_, ?_⟩
  · rw [mem_cpf_iff]
    refine ⟨∅, (gammaC_isComplex cs χ).1, 1, fun v => ?_⟩
    simp
  · intro s hs t hts
    rw [mem_cpf_iff] at hs ⊢
    obtain ⟨f, hf, u, hs⟩ := hs
    refine ⟨f.filter fun a =>
        (⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) ∈ t,
      (gammaC_isComplex cs χ).2 f hf _ (Finset.filter_subset _ _), u, fun v => ?_⟩
    constructor
    · intro hv
      obtain ⟨a, ha, rfl⟩ := (hs v).1 (hts hv)
      exact ⟨a, Finset.mem_filter.2 ⟨ha, hv⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact (Finset.mem_filter.1 ha).2

theorem singleton_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (v : CPFVtx B) :
    {v} ∈ cpf cs χ ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by
  rw [mem_cpf_iff]
  constructor
  · rintro ⟨f, hf, u, h⟩
    obtain ⟨a, ha, hav⟩ := (h v).1 (Finset.mem_singleton_self v)
    rw [mem_gammaC_iff] at hf
    subst hav
    exact ⟨hf.1 ha, u, rfl⟩
  · rintro ⟨hr, u, hu⟩
    have hv : (⟨v.root, CoxeterSystem.geometricRepresentation cs u (xv χ v.root)⟩ : CPFVtx B) = v := by
      rw [← hu]
    refine ⟨{v.root}, ?_, u, fun x => ?_⟩
    · rw [mem_gammaC_iff]
      refine ⟨Finset.singleton_subset_iff.2 hr, fun a ha b hb hab => ?_⟩
      rw [Finset.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    · rw [Finset.mem_singleton]
      constructor
      · intro hx
        rw [hx]
        exact ⟨v.root, Finset.mem_singleton_self _, hv⟩
      · rintro ⟨a, ha, rfl⟩
        rw [Finset.mem_singleton] at ha
        subst ha
        exact hv

theorem cpf_root_injOn [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, ∀ v ∈ s, ∀ v' ∈ s, v.root = v'.root → v = v' := by
  intro s hs v hv v' hv' hr
  rw [mem_cpf_iff] at hs
  obtain ⟨f, -, u, h⟩ := hs
  obtain ⟨a, -, rfl⟩ := (h v).1 hv
  obtain ⟨a', -, rfl⟩ := (h v').1 hv'
  have haa : a = a' := hr
  subst haa
  rfl

theorem act_mem_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ s ∈ cpf cs χ, ∀ u : W, s.image (act cs u) ∈ cpf cs χ := by
  intro s hs u
  rw [mem_cpf_iff] at hs ⊢
  obtain ⟨f, hf, w, h⟩ := hs
  refine ⟨f, hf, u * w, fun v => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (h x).1 hx
    refine ⟨a, ha, ?_⟩
    simp only [act, Glue.geometricRepresentation_mul_apply]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, CoxeterSystem.geometricRepresentation cs w (xv χ a)⟩, (h _).2 ⟨a, ha, rfl⟩, ?_⟩
    simp only [act, Glue.geometricRepresentation_mul_apply]

end Exports

end CpfApi

end F16
