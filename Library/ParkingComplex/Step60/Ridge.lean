/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step60.Stab

@[expose] public section

/-!
# Each ridge of the parking complex is in four facets

HAND PROOF. The faces of the parking complex are the sets `F(f, u) = {(a, u x_a) : a ∈ f}` with `f` a face of the cluster complex and `u` a group
element. (1) `F(f, u) ⊆ F(f', u')` means that `f ⊆ f'` and `u x_a = u' x_a` for `a ∈ f`. So `f` is determined by the face, and the facets are the
`F(f, u)` with `|f| = n`, because the cluster complex is pure. (2) For `|f| = n` only the identity fixes all `x_a`, so different `u` give different
facets. If `g = f \ {a}`, then `F(g, w) ⊆ F(f, u)` exactly when `w⁻¹ u` fixes the `x_b`, `b ∈ g`, that is, when `u = w` or `u = w t` for one
reflection `t` (`per_f`, from `cluster_stab`). (3) A set `g` with `n - 1` elements lies in exactly two facets `f` of the cluster complex
(`gamma_ridge2`). So `F(g, w)` lies in `2 · 2 = 4` facets.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace Ridge

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Internal: the face `F(f, u) = {(a, σ(u) x_a) : a ∈ f}` of `CPF(W)`. -/
noncomputable def FF [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (u : W) : Finset (CPFVtx B) :=
  f.image fun a => (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B)

theorem mem_FF [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (u : W) (v : CPFVtx B) :
    v ∈ FF cs χ f u ↔ ∃ a ∈ f, (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) = v := by
  unfold FF
  rw [Finset.mem_image]

theorem mem_cpf' [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) :
    s ∈ cpf cs χ ↔ ∃ f ∈ gammaC χ, ∃ u : W, s = FF cs χ f u := by
  rw [F16.CpfApi.mem_cpf_iff]
  constructor
  · rintro ⟨f, hf, u, h⟩
    exact ⟨f, hf, u, Finset.ext fun v => (h v).trans (mem_FF cs χ f u v).symm⟩
  · rintro ⟨f, hf, u, rfl⟩
    exact ⟨f, hf, u, fun v => mem_FF cs χ f u v⟩

theorem card_FF [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) (u : W) : (FF cs χ f u).card = f.card := by
  unfold FF
  refine Finset.card_image_of_injective _ ?_
  intro a a' h
  exact congrArg CPFVtx.root h

theorem FF_subset_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (f f' : Finset (B →₀ ℝ)) (u u' : W) :
    FF cs χ f u ⊆ FF cs χ f' u' ↔ ∀ a ∈ f, a ∈ f' ∧
      F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) =
        F16.CoxeterSystem.geometricRepresentation cs u' (xv χ a) := by
  constructor
  · intro h a ha
    have h1 := h ((mem_FF cs χ f u _).2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := (mem_FF cs χ f' u' _).1 h1
    obtain ⟨h2, h3⟩ := CPFVtx.mk.inj he
    subst h2
    exact ⟨ha', h3.symm⟩
  · intro h v hv
    obtain ⟨a, ha, rfl⟩ := (mem_FF cs χ f u v).1 hv
    obtain ⟨h1, h2⟩ := h a ha
    exact (mem_FF cs χ f' u' _).2 ⟨a, h1, by rw [h2]⟩

theorem FF_inj_f [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f f' : Finset (B →₀ ℝ)} {u u' : W} (h : FF cs χ f u = FF cs χ f' u') : f = f' := by
  apply Finset.Subset.antisymm
  · intro a ha
    exact ((FF_subset_iff cs χ f f' u u').1 h.subset a ha).1
  · intro a ha
    exact ((FF_subset_iff cs χ f' f u' u).1 h.symm.subset a ha).1

theorem FF_inj_u [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f : Finset (B →₀ ℝ)}
    (h1 : ∀ u : W, (∀ a ∈ f, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = xv χ a) → u = 1)
    {u u' : W} (h : FF cs χ f u = FF cs χ f u') : u = u' := by
  have h2 := (FF_subset_iff cs χ f f u u').1 h.subset
  have : u⁻¹ * u' = 1 := by
    apply h1
    intro a ha
    rw [F16.Glue.geometricRepresentation_mul_apply, ← (h2 a ha).2, ← F16.Glue.geometricRepresentation_mul_apply,
      inv_mul_cancel, F16.Glue.geometricRepresentation_one_apply]
  exact (inv_mul_eq_one.1 this)

theorem facet_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (s : Finset (CPFVtx B)) :
    s ∈ facets (cpf cs χ) ↔ ∃ f ∈ gammaC χ, f.card = Fintype.card B ∧ ∃ u : W, s = FF cs χ f u := by
  constructor
  · intro hs
    rw [facets, Finset.mem_filter] at hs
    obtain ⟨hs1, hmax⟩ := hs
    obtain ⟨f, hf, u, rfl⟩ := (mem_cpf' cs χ s).1 hs1
    obtain ⟨-, g, hg, hfg, hgc⟩ := Gamma.gamma_pure cs χ f hf
    have hsub : FF cs χ f u ⊆ FF cs χ g u :=
      (FF_subset_iff cs χ f g u u).2 fun a ha => ⟨hfg ha, rfl⟩
    have heq := hmax _ ((mem_cpf' cs χ _).2 ⟨g, hg, u, rfl⟩) hsub
    refine ⟨f, hf, ?_, u, rfl⟩
    have := congrArg Finset.card heq
    rw [card_FF, card_FF] at this
    rw [this, hgc]
  · rintro ⟨f, hf, hc, u, rfl⟩
    rw [facets, Finset.mem_filter]
    refine ⟨(mem_cpf' cs χ _).2 ⟨f, hf, u, rfl⟩, fun t ht hsub => ?_⟩
    obtain ⟨f', hf', u', rfl⟩ := (mem_cpf' cs χ t).1 ht
    have hle := (Gamma.gamma_pure cs χ f' hf').1
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_FF, card_FF, hc]
    exact hle

open Classical in
theorem per_f [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (g f : Finset (B →₀ ℝ)) (w : W) (hf : f ∈ gammaC χ) (hc : f.card = Fintype.card B)
    (hgf : g ⊆ f) (hgc : g.card + 1 = Fintype.card B) :
    (∀ u u' : W, FF cs χ f u = FF cs χ f u' → u = u') ∧
      ∃ t : W, t ≠ 1 ∧ ∀ u : W, (FF cs χ g w ⊆ FF cs χ f u ↔ (u = w ∨ u = w * t)) := by
  obtain ⟨hst1, hst2⟩ := Stab.cluster_stab cs χ f hf hc
  refine ⟨fun u u' h => FF_inj_u cs χ hst1 h, ?_⟩
  have hsd : (f \ g).card = 1 := by rw [Finset.card_sdiff_of_subset hgf]; omega
  obtain ⟨c, hcd⟩ := Finset.card_eq_one.1 hsd
  have hcm : c ∈ f \ g := by rw [hcd]; exact Finset.mem_singleton_self c
  obtain ⟨hcf, hcg⟩ := Finset.mem_sdiff.1 hcm
  have herase : f.erase c = g := by
    ext b
    rw [Finset.mem_erase]
    constructor
    · rintro ⟨hbc, hbf⟩
      by_contra hbg
      have : b ∈ f \ g := Finset.mem_sdiff.2 ⟨hbf, hbg⟩
      rw [hcd, Finset.mem_singleton] at this
      exact hbc this
    · intro hb
      exact ⟨fun h => hcg (h ▸ hb), hgf hb⟩
  obtain ⟨t, ht, hiff⟩ := hst2 c hcf
  rw [herase] at hiff
  refine ⟨t, ?_, fun u => ?_⟩
  · intro h
    have := ht.length_mul_left_ne 1
    rw [h] at this
    exact this (by rw [mul_one])
  · rw [FF_subset_iff]
    have key : (∀ a ∈ g, a ∈ f ∧ F16.CoxeterSystem.geometricRepresentation cs w (xv χ a) =
        F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)) ↔
        (∀ b ∈ g, F16.CoxeterSystem.geometricRepresentation cs (w⁻¹ * u) (xv χ b) = xv χ b) := by
      constructor
      · intro h b hb
        rw [F16.Glue.geometricRepresentation_mul_apply, ← (h b hb).2,
          ← F16.Glue.geometricRepresentation_mul_apply, inv_mul_cancel,
          F16.Glue.geometricRepresentation_one_apply]
      · intro h a ha
        refine ⟨hgf ha, ?_⟩
        have h1 := h a ha
        rw [F16.Glue.geometricRepresentation_mul_apply] at h1
        have h2 := congrArg (F16.CoxeterSystem.geometricRepresentation cs w) h1
        rw [← F16.Glue.geometricRepresentation_mul_apply, mul_inv_cancel,
          F16.Glue.geometricRepresentation_one_apply] at h2
        exact h2.symm
    rw [key, hiff (w⁻¹ * u)]
    constructor
    · rintro (h | h)
      · exact Or.inl (inv_mul_eq_one.1 h).symm
      · exact Or.inr (inv_mul_eq_iff_eq_mul.1 h)
    · rintro (h | h)
      · exact Or.inl (inv_mul_eq_one.2 h.symm)
      · exact Or.inr (inv_mul_eq_iff_eq_mul.2 h)

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem ridge_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (∀ s ∈ facets (cpf cs χ), s.card = Fintype.card B) ∧
      ∀ r ∈ cpf cs χ, r.card + 1 = Fintype.card B → ((facets (cpf cs χ)).filter (fun s => r ⊆ s)).card = 4 := by
  refine ⟨fun s hs => ?_, fun r hr hrc => ?_⟩
  · obtain ⟨f, hf, hc, u, rfl⟩ := (facet_iff cs χ s).1 hs
    rw [card_FF, hc]
  · obtain ⟨g, hg, w, rfl⟩ := (mem_cpf' cs χ r).1 hr
    rw [card_FF] at hrc
    obtain ⟨x, y, hxy, hFs⟩ := Finset.card_eq_two.1 (Gamma.gamma_ridge2 cs χ g hg hrc)
    have hxm : x ∈ (gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B) := by
      rw [hFs]; simp
    have hym : y ∈ (gammaC χ).filter (fun f => g ⊆ f ∧ f.card = Fintype.card B) := by
      rw [hFs]; simp
    obtain ⟨hx1, hx2, hx3⟩ := Finset.mem_filter.1 hxm
    obtain ⟨hy1, hy2, hy3⟩ := Finset.mem_filter.1 hym
    obtain ⟨hinjx, tx, htx, hix⟩ := per_f cs χ g x w hx1 hx3 hx2 hrc
    obtain ⟨hinjy, ty, hty, hiy⟩ := per_f cs χ g y w hy1 hy3 hy2 hrc
    have hT : (facets (cpf cs χ)).filter (fun s => FF cs χ g w ⊆ s) =
        {FF cs χ x w, FF cs χ x (w * tx), FF cs χ y w, FF cs χ y (w * ty)} := by
      ext s
      rw [Finset.mem_filter]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hrs⟩
        obtain ⟨f, hf, hc, u, rfl⟩ := (facet_iff cs χ s).1 hs
        have hgf : g ⊆ f := fun a ha => ((FF_subset_iff cs χ g f w u).1 hrs a ha).1
        have hfm : f ∈ ({x, y} : Finset (Finset (B →₀ ℝ))) := by
          rw [← hFs]; exact Finset.mem_filter.2 ⟨hf, hgf, hc⟩
        rcases Finset.mem_insert.1 hfm with h | hfm'
        · subst h
          rcases (hix u).1 hrs with h | h
          · subst h; exact Or.inl rfl
          · subst h; exact Or.inr (Or.inl rfl)
        · rw [Finset.mem_singleton] at hfm'
          subst hfm'
          rcases (hiy u).1 hrs with h | h
          · subst h; exact Or.inr (Or.inr (Or.inl rfl))
          · subst h; exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨(facet_iff cs χ _).2 ⟨x, hx1, hx3, w, rfl⟩, (hix w).2 (Or.inl rfl)⟩
        · exact ⟨(facet_iff cs χ _).2 ⟨x, hx1, hx3, w * tx, rfl⟩, (hix _).2 (Or.inr rfl)⟩
        · exact ⟨(facet_iff cs χ _).2 ⟨y, hy1, hy3, w, rfl⟩, (hiy w).2 (Or.inl rfl)⟩
        · exact ⟨(facet_iff cs χ _).2 ⟨y, hy1, hy3, w * ty, rfl⟩, (hiy _).2 (Or.inr rfl)⟩
    rw [hT]
    have hwx : FF cs χ x w ≠ FF cs χ x (w * tx) := fun h =>
      htx (mul_left_cancel (a := w) (by rw [mul_one]; exact (hinjx _ _ h).symm))
    have hwy : FF cs χ y w ≠ FF cs χ y (w * ty) := fun h =>
      hty (mul_left_cancel (a := w) (by rw [mul_one]; exact (hinjy _ _ h).symm))
    have hxy' : ∀ u u' : W, FF cs χ x u ≠ FF cs χ y u' := fun u u' h => hxy (FF_inj_f cs χ h)
    have h_a : FF cs χ x w ∉ ({FF cs χ x (w * tx), FF cs χ y w, FF cs χ y (w * ty)} :
        Finset (Finset (CPFVtx B))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hwx, hxy' _ _, hxy' _ _⟩
    have h_b : FF cs χ x (w * tx) ∉ ({FF cs χ y w, FF cs χ y (w * ty)} :
        Finset (Finset (CPFVtx B))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hxy' _ _, hxy' _ _⟩
    have h_c : FF cs χ y w ∉ ({FF cs χ y (w * ty)} : Finset (Finset (CPFVtx B))) := by
      simp only [Finset.mem_singleton]
      exact hwy
    rw [Finset.card_insert_of_notMem h_a, Finset.card_insert_of_notMem h_b,
      Finset.card_insert_of_notMem h_c, Finset.card_singleton]

end Exports

end Ridge

end F60
