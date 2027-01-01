/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step20.Basic
public import Library.ParkingComplex.Step20.Glue

@[expose] public section

/-!
# A diagram automorphism acts on the roots and on `CPF(W)`

HAND PROOF. Let `θ` be a permutation of the simple roots that keeps the matrix `M` and the colours.
It acts on the space by `θ α_i = α_(θ i)` and respects the form `B`, by linearity from the simple
roots. So `θ s_i = s_(θ i) θ`, and `θ` commutes with the products `c_b` and `c_w` of the two colour
classes and with `c = c_b c_w` (the sum formula for `c_e`, with the index changed by `θ`). As `x_a`
is the only solution of `x - c x = a`, it follows that `θ x_a = x_(θ a)`.

`θ` maps roots to roots and keeps the property that all coordinates are `≥ 0`. So it maps the
positive roots, the negative simple roots of each colour and the almost positive roots to
themselves. The maps `τ_e`, `R` and `S` are defined by cases on these sets and by `c_e`, so `θ`
commutes with them. Compatibility is defined by `R` and the coordinates, so `θ` keeps it, and `θ`
maps faces of the cluster complex to faces.

A vertex `(a, u x_a)` goes to `(θ a, θ u x_a) = (θ a, u' x_(θ a))`, where `u'` comes from a word for
`u` with the letters changed by `θ`. So `θ` maps faces of `CPF(W)` to faces. The converse uses
`θ⁻¹`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F20

namespace L0Api

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] CPFVtx.linearOrder

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `θ (a α_i) = a α_{θ i}`. -/
theorem thetaV_single (θ : Equiv.Perm B) (i : B) (a : ℝ) :
    thetaV θ (Finsupp.single i a) = Finsupp.single (θ i) a := by
  unfold thetaV
  exact Finsupp.domLCongr_single θ i a

/-- `θ⁻¹` acts on `V` as the inverse of `θ`. -/
theorem thetaV_symm (θ : Equiv.Perm B) : thetaV θ.symm = (thetaV θ).symm := by
  unfold thetaV
  rw [Finsupp.domLCongr_symm]

theorem thetaV_symm_apply_apply (θ : Equiv.Perm B) (v : B →₀ ℝ) : thetaV θ.symm (thetaV θ v) = v := by
  rw [thetaV_symm]
  exact (thetaV θ).symm_apply_apply v

theorem thetaV_apply_symm_apply (θ : Equiv.Perm B) (v : B →₀ ℝ) : thetaV θ (thetaV θ.symm v) = v := by
  rw [thetaV_symm]
  exact (thetaV θ).apply_symm_apply v

/-- `θ⁻¹` is a diagram automorphism too. -/
theorem perm_symm_M (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) :
    ∀ i j, M (θ.symm i) (θ.symm j) = M i j := by
  intro i j
  have h := hM (θ.symm i) (θ.symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h.symm

/-- `θ⁻¹` preserves the colours too. -/
theorem perm_symm_colour {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hχ : ∀ i, χ.colour (θ i) = χ.colour i) : ∀ i, χ.colour (θ.symm i) = χ.colour i := by
  intro i
  have h := hχ (θ.symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- (L1) `B(θ u, θ v) = B(u, v)`. -/
theorem form_thetaV (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (u v : B →₀ ℝ) :
    CoxeterMatrix.geometricForm M (thetaV θ u) (thetaV θ v) = CoxeterMatrix.geometricForm M u v := by
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
  | single i a =>
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single j b =>
      rw [thetaV_single, thetaV_single, Glue.geometricForm_single_single,
        Glue.geometricForm_single_single, hM]

/-- (L2) `θ σ(s_i) = σ(s_{θ i}) θ` on `V`. -/
theorem thetaV_simple (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (i : B) (v : B →₀ ℝ) :
    thetaV θ (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) =
      CoxeterSystem.geometricRepresentation cs (cs.simple (θ i)) (thetaV θ v) := by
  rw [Glue.geometricRepresentation_simple_apply, Glue.geometricRepresentation_simple_apply, map_sub,
    map_smul, ← Glue.thetaV_simpleRoot θ i, form_thetaV θ hM]

/-- (L3) `θ σ(wordProd l) = σ(wordProd (l.map θ)) θ` on `V`. -/
theorem thetaV_word (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    (l : List B) (v : B →₀ ℝ) :
    thetaV θ (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) v) =
      CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.map θ)) (thetaV θ v) := by
  induction l generalizing v with
  | nil =>
    rw [List.map_nil, CoxeterSystem.wordProd_nil, Glue.geometricRepresentation_one_apply,
      Glue.geometricRepresentation_one_apply]
  | cons i l ih =>
    rw [List.map_cons, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
      Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, thetaV_simple cs θ hM, ih]

/-- `θ` commutes with each class product `σ(c_e)` (the class formula, reindexed by `θ`). -/
theorem thetaV_prod [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (e : Bool)
    (v : B →₀ ℝ) :
    thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) =
      CoxeterSystem.geometricRepresentation cs (χ.prod e) (thetaV θ v) := by
  rw [Glue.prod_apply, Glue.prod_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_equiv θ (fun i => ?_) (fun i _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hχ]
  · rw [map_smul, ← Glue.thetaV_simpleRoot θ i, form_thetaV θ hM]

/-- `θ` commutes with `σ(c)`, `c = c_b c_w`. -/
theorem thetaV_cox [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (v : B →₀ ℝ) :
    thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (thetaV θ v) := by
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
    thetaV_prod cs χ θ hM hχ, thetaV_prod cs χ θ hM hχ]

/-- `θ x_a = x_{θ a}` (`x_a` is THE solution of `x - c x = a`, `Glue.xv_eq_iff`). -/
theorem thetaV_xv [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (a : B →₀ ℝ) :
    thetaV θ (xv χ a) = xv χ (thetaV θ a) := by
  symm
  rw [Glue.xv_eq_iff, ← thetaV_cox cs χ θ hM hχ, ← map_sub (thetaV θ), Glue.xv_sub]

/-- A condition `∃ i, Q i a` transports along `θ` when `Q` does. -/
theorem exists_transport (θ : Equiv.Perm B) (Q : B → (B →₀ ℝ) → Prop)
    (hQ : ∀ i v, Q (θ i) (thetaV θ v) ↔ Q i v) (a : B →₀ ℝ) :
    (∃ i, Q i (thetaV θ a)) ↔ ∃ i, Q i a := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨θ.symm i, (hQ (θ.symm i) a).1 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hi
  · rintro ⟨i, hi⟩
    exact ⟨θ i, (hQ i a).2 hi⟩

theorem thetaV_eq_simpleRoot_iff (θ : Equiv.Perm B) (v : B →₀ ℝ) (i : B) :
    thetaV θ v = simpleRoot (θ i) ↔ v = simpleRoot i := by
  rw [← Glue.thetaV_simpleRoot θ i]
  exact (thetaV θ).injective.eq_iff

theorem thetaV_eq_neg_simpleRoot_iff (θ : Equiv.Perm B) (v : B →₀ ℝ) (i : B) :
    thetaV θ v = -simpleRoot (θ i) ↔ v = -simpleRoot i := by
  rw [← Glue.thetaV_simpleRoot θ i, ← map_neg (thetaV θ)]
  exact (thetaV θ).injective.eq_iff

/-- `θ` commutes with `τ_e`. -/
theorem thetaV_tauC [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (e : Bool)
    (a : B →₀ ℝ) :
    thetaV θ (tauC χ e a) = tauC χ e (thetaV θ a) := by
  have c1 : (∃ i, χ.colour i ≠ e ∧ thetaV θ a = -simpleRoot i) ↔
      (∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i) :=
    exists_transport θ (fun i v => χ.colour i ≠ e ∧ v = -simpleRoot i)
      (fun i v => by simp only [hχ, thetaV_eq_neg_simpleRoot_iff]) a
  unfold tauC
  by_cases h1 : ∃ i, χ.colour i ≠ e ∧ a = -simpleRoot i
  · rw [ite_eq_left h1, ite_eq_left (c1.2 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt c1.1 h1), thetaV_prod cs χ θ hM hχ]

/-- `θ` commutes with `R`. -/
theorem thetaV_Rphi [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (a : B →₀ ℝ) :
    thetaV θ (Rphi χ a) = Rphi χ (thetaV θ a) := by
  have c1 : (∃ i, χ.colour i = false ∧ thetaV θ a = simpleRoot i) ↔
      (∃ i, χ.colour i = false ∧ a = simpleRoot i) :=
    exists_transport θ (fun i v => χ.colour i = false ∧ v = simpleRoot i)
      (fun i v => by simp only [hχ, thetaV_eq_simpleRoot_iff]) a
  have c2 : (∃ i, χ.colour i = true ∧ thetaV θ a = -simpleRoot i) ↔
      (∃ i, χ.colour i = true ∧ a = -simpleRoot i) :=
    exists_transport θ (fun i v => χ.colour i = true ∧ v = -simpleRoot i)
      (fun i v => by simp only [hχ, thetaV_eq_neg_simpleRoot_iff]) a
  unfold Rphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = simpleRoot i
  · rw [ite_eq_left h1, ite_eq_left (c1.2 h1), map_neg]
  · rw [ite_eq_right h1, ite_eq_right (mt c1.1 h1)]
    by_cases h2 : ∃ i, χ.colour i = true ∧ a = -simpleRoot i
    · rw [ite_eq_left h2, ite_eq_left (c2.2 h2), map_neg]
    · rw [ite_eq_right h2, ite_eq_right (mt c2.1 h2), thetaV_cox cs χ θ hM hχ]

/-- `θ` commutes with `S`. -/
theorem thetaV_Sphi [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (a : B →₀ ℝ) :
    thetaV θ (Sphi χ a) = Sphi χ (thetaV θ a) := by
  have c1 : (∃ i, χ.colour i = false ∧ thetaV θ a = -simpleRoot i) ↔
      (∃ i, χ.colour i = false ∧ a = -simpleRoot i) :=
    exists_transport θ (fun i v => χ.colour i = false ∧ v = -simpleRoot i)
      (fun i v => by simp only [hχ, thetaV_eq_neg_simpleRoot_iff]) a
  have c2 : (∃ i, χ.colour i = true ∧ (thetaV θ a = simpleRoot i ∨ thetaV θ a = -simpleRoot i)) ↔
      (∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)) :=
    exists_transport θ (fun i v => χ.colour i = true ∧ (v = simpleRoot i ∨ v = -simpleRoot i))
      (fun i v => by simp only [hχ, thetaV_eq_simpleRoot_iff, thetaV_eq_neg_simpleRoot_iff]) a
  unfold Sphi
  by_cases h1 : ∃ i, χ.colour i = false ∧ a = -simpleRoot i
  · rw [ite_eq_left h1, ite_eq_left (c1.2 h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt c1.1 h1)]
    by_cases h2 : ∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)
    · rw [ite_eq_left h2, ite_eq_left (c2.2 h2), map_neg]
    · rw [ite_eq_right h2, ite_eq_right (mt c2.1 h2), thetaV_prod cs χ θ hM hχ]

/-- `θ v` is nonnegative iff `v` is. -/
theorem isNonneg_thetaV_iff (θ : Equiv.Perm B) (v : B →₀ ℝ) : IsNonneg (thetaV θ v) ↔ IsNonneg v := by
  unfold IsNonneg
  constructor
  · intro h i
    have h1 := h (θ i)
    rwa [Glue.thetaV_apply] at h1
  · intro h j
    have h1 := h (θ.symm j)
    rwa [← Glue.thetaV_apply θ v (θ.symm j), Equiv.apply_symm_apply] at h1

/-- `θ` maps roots to roots. -/
theorem thetaV_mem_roots (cs : CoxeterSystem M W) (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j)
    {β : B →₀ ℝ} (hβ : β ∈ roots cs) : thetaV θ β ∈ roots cs := by
  obtain ⟨w, i, rfl⟩ := hβ
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective w
  exact ⟨cs.wordProd (l.map θ), θ i, by rw [thetaV_word cs θ hM, Glue.thetaV_simpleRoot]⟩

/-- `θ` maps positive roots to positive roots. -/
theorem thetaV_mem_positiveRoots (cs : CoxeterSystem M W) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) {β : B →₀ ℝ} (hβ : β ∈ positiveRoots cs) :
    thetaV θ β ∈ positiveRoots cs :=
  ⟨thetaV_mem_roots cs θ hM hβ.1, (isNonneg_thetaV_iff θ β).2 hβ.2⟩

/-- `θ` maps `Φ_{≥-1}` to itself. -/
theorem thetaV_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) {x : B →₀ ℝ} (hx : x ∈ aPos cs) : thetaV θ x ∈ aPos cs := by
  rw [Glue.mem_aPos] at hx ⊢
  rcases hx with hx | ⟨i, rfl⟩
  · exact Or.inl (thetaV_mem_positiveRoots cs θ hM hx)
  · exact Or.inr ⟨θ i, by rw [map_neg, Glue.thetaV_simpleRoot]⟩

/-- An image equality from the two inclusions (for `θ` and `θ⁻¹`). -/
theorem image_thetaV_eq (θ : Equiv.Perm B) (S : Set (B →₀ ℝ)) (h1 : ∀ v ∈ S, thetaV θ v ∈ S)
    (h2 : ∀ v ∈ S, thetaV θ.symm v ∈ S) : thetaV θ '' S = S := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact h1 u hu
  · intro hv
    exact ⟨thetaV θ.symm v, h2 v hv, thetaV_apply_symm_apply θ v⟩

/-- `θ` preserves compatibility (both arguments moved). -/
theorem compat_thetaV [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) (a b : B →₀ ℝ) :
    Compat χ (thetaV θ a) (thetaV θ b) ↔ Compat χ a b := by
  have hc : ∀ (k : ℕ) (x : B →₀ ℝ), (Rphi χ)^[k] (thetaV θ x) = thetaV θ ((Rphi χ)^[k] x) := by
    intro k x
    exact ((Function.Commute.iterate_right (f := thetaV θ) (g := Rphi χ)
      (fun v => thetaV_Rphi cs χ θ hM hχ v) k) x).symm
  unfold Compat
  constructor
  · rintro ⟨k, i, h1, h2⟩
    rw [hc] at h1 h2
    refine ⟨k, θ.symm i, ?_, ?_⟩
    · rw [← thetaV_eq_neg_simpleRoot_iff θ, Equiv.apply_symm_apply]
      exact h1
    · rw [← Glue.thetaV_apply θ ((Rphi χ)^[k] b) (θ.symm i), Equiv.apply_symm_apply]
      exact h2
  · rintro ⟨k, i, h1, h2⟩
    refine ⟨k, θ i, ?_, ?_⟩
    · rw [hc, h1, map_neg, Glue.thetaV_simpleRoot]
    · rw [hc, Glue.thetaV_apply]
      exact h2

theorem mem_gammaC_iff [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (f : Finset (B →₀ ℝ)) :
    f ∈ gammaC χ ↔ f ⊆ aPos cs ∧ ∀ a ∈ f, ∀ b ∈ f, a ≠ b → Compat χ a b := by
  unfold gammaC
  simp only [Finset.mem_filter, Finset.mem_powerset]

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

/-- `θ` maps faces of `Γ` to faces of `Γ` (`g` is the image of `f`, given by its membership). -/
theorem gammaC_image [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (f g : Finset (B →₀ ℝ)) (hg : ∀ b, b ∈ g ↔ ∃ a ∈ f, thetaV θ a = b) :
    f ∈ gammaC χ → g ∈ gammaC χ := by
  rw [mem_gammaC_iff, mem_gammaC_iff]
  rintro ⟨hsub, hcomp⟩
  refine ⟨fun b hb => ?_, fun a ha b hb hab => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (hg b).1 hb
    exact thetaV_mem_aPos cs θ hM (hsub ha)
  · obtain ⟨a', ha', rfl⟩ := (hg a).1 ha
    obtain ⟨b', hb', rfl⟩ := (hg b).1 hb
    rw [compat_thetaV cs χ θ hM hχ]
    exact hcomp a' ha' b' hb' (fun h => hab (by rw [h]))

/-- `D_θ` maps faces of `CPF` to faces of `CPF` (`t` is the image of `s`, given by its membership). -/
theorem cpf_image [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i)
    (s t : Finset (CPFVtx B)) (ht : ∀ v, v ∈ t ↔ ∃ w ∈ s, Dtheta θ w = v) :
    s ∈ cpf cs χ → t ∈ cpf cs χ := by
  classical
  rw [mem_cpf_iff, mem_cpf_iff]
  rintro ⟨f, hf, u, hs⟩
  obtain ⟨l, rfl⟩ := cs.wordProd_surjective u
  have key : ∀ a : B →₀ ℝ,
      Dtheta θ ⟨a, CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (xv χ a)⟩ =
        ⟨thetaV θ a, CoxeterSystem.geometricRepresentation cs (cs.wordProd (l.map θ)) (xv χ (thetaV θ a))⟩ := by
    intro a
    show (⟨thetaV θ a, thetaV θ (CoxeterSystem.geometricRepresentation cs (cs.wordProd l) (xv χ a))⟩ :
      CPFVtx B) = _
    rw [thetaV_word cs θ hM, thetaV_xv cs χ θ hM hχ]
  refine ⟨f.image (thetaV θ), gammaC_image cs χ θ hM hχ f _ (fun b => Finset.mem_image) hf,
    cs.wordProd (l.map θ), fun v => ?_⟩
  rw [ht v]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (hs w).1 hw
    exact ⟨thetaV θ a, Finset.mem_image_of_mem _ ha, (key a).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨_, (hs _).2 ⟨a, ha, rfl⟩, key a⟩

theorem Dtheta_symm_apply (θ : Equiv.Perm B) (v : CPFVtx B) : Dtheta θ.symm (Dtheta θ v) = v := by
  cases v with
  | mk r p =>
    show (⟨thetaV θ.symm (thetaV θ r), thetaV θ.symm (thetaV θ p)⟩ : CPFVtx B) = ⟨r, p⟩
    rw [thetaV_symm_apply_apply, thetaV_symm_apply_apply]

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem lemma0_comm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    (∀ e v, thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod e) v) =
        CoxeterSystem.geometricRepresentation cs (χ.prod e) (thetaV θ v)) ∧
      (∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v) =
        CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (thetaV θ v)) ∧
      (∀ i v, thetaV θ (CoxeterSystem.geometricRepresentation cs (cs.simple i) v) =
        CoxeterSystem.geometricRepresentation cs (cs.simple (θ i)) (thetaV θ v)) ∧
      ∀ a, thetaV θ (xv χ a) = xv χ (thetaV θ a) := by
  exact ⟨fun e v => thetaV_prod cs χ θ hM hχ e v, fun v => thetaV_cox cs χ θ hM hχ v,
    fun i v => thetaV_simple cs θ hM i v, fun a => thetaV_xv cs χ θ hM hχ a⟩

theorem lemma0_stable [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (θ : Equiv.Perm B) (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    thetaV θ '' (aPos cs : Set (B →₀ ℝ)) = (aPos cs : Set (B →₀ ℝ)) ∧
      thetaV θ '' positiveRoots cs = positiveRoots cs ∧
      (∀ e, thetaV θ '' {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i} =
        {a | ∃ i, χ.colour i = e ∧ a = -simpleRoot i}) ∧
      ∀ a, thetaV θ (Sphi χ a) = Sphi χ (thetaV θ a) ∧ thetaV θ (Rphi χ a) = Rphi χ (thetaV θ a) ∧
        ∀ e, thetaV θ (tauC χ e a) = tauC χ e (thetaV θ a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply image_thetaV_eq
    · intro v hv
      exact Finset.mem_coe.2 (thetaV_mem_aPos cs θ hM (Finset.mem_coe.1 hv))
    · intro v hv
      exact Finset.mem_coe.2 (thetaV_mem_aPos cs θ.symm (perm_symm_M θ hM) (Finset.mem_coe.1 hv))
  · apply image_thetaV_eq
    · intro v hv
      exact thetaV_mem_positiveRoots cs θ hM hv
    · intro v hv
      exact thetaV_mem_positiveRoots cs θ.symm (perm_symm_M θ hM) hv
  · intro e
    apply image_thetaV_eq
    · rintro v ⟨i, hi, rfl⟩
      exact ⟨θ i, (hχ i).trans hi, by rw [map_neg, Glue.thetaV_simpleRoot]⟩
    · rintro v ⟨i, hi, rfl⟩
      exact ⟨θ.symm i, (perm_symm_colour χ θ hχ i).trans hi, by rw [map_neg, Glue.thetaV_simpleRoot]⟩
  · intro a
    exact ⟨thetaV_Sphi cs χ θ hM hχ a, thetaV_Rphi cs χ θ hM hχ a,
      fun e => thetaV_tauC cs χ θ hM hχ e a⟩

open Classical in
theorem lemma0_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (θ : Equiv.Perm B)
    (hM : ∀ i j, M (θ i) (θ j) = M i j) (hχ : ∀ i, χ.colour (θ i) = χ.colour i) :
    (∀ a b, Compat χ (thetaV θ a) (thetaV θ b) ↔ Compat χ a b) ∧
      (∀ f, f ∈ gammaC χ ↔ f.image (thetaV θ) ∈ gammaC χ) ∧
      (∀ z : W, ∃ z' : W, ∀ v, thetaV θ (CoxeterSystem.geometricRepresentation cs z v) =
        CoxeterSystem.geometricRepresentation cs z' (thetaV θ v)) ∧
      ∀ f, f ∈ cpf cs χ ↔ f.image (Dtheta θ) ∈ cpf cs χ := by
  refine ⟨fun a b => compat_thetaV cs χ θ hM hχ a b, fun f => ?_, fun z => ?_, fun f => ?_⟩
  · constructor
    · refine gammaC_image cs χ θ hM hχ f _ ?_
      intro b
      exact Finset.mem_image
    · intro h
      refine gammaC_image cs χ θ.symm (perm_symm_M θ hM) (perm_symm_colour χ θ hχ) _ f (fun b => ?_) h
      constructor
      · intro hb
        exact ⟨thetaV θ b, Finset.mem_image_of_mem _ hb, thetaV_symm_apply_apply θ b⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
        rw [thetaV_symm_apply_apply]
        exact hc
  · obtain ⟨l, rfl⟩ := cs.wordProd_surjective z
    exact ⟨cs.wordProd (l.map θ), thetaV_word cs θ hM l⟩
  · constructor
    · refine cpf_image cs χ θ hM hχ f _ ?_
      intro v
      exact Finset.mem_image
    · intro h
      refine cpf_image cs χ θ.symm (perm_symm_M θ hM) (perm_symm_colour χ θ hχ) _ f (fun v => ?_) h
      constructor
      · intro hv
        exact ⟨Dtheta θ v, Finset.mem_image_of_mem _ hv, Dtheta_symm_apply θ v⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        rw [Dtheta_symm_apply]
        exact hx

end Exports

end L0Api

end F20
