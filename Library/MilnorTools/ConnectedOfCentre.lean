/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ProjOnLine

@[expose] public section

/-!
# Root systems of types E₈, E₆ and D₆, and transport by isometries

HAND PROOF. (1) An isometry carries a root system, its simple roots, the invariant forms, the maps at the walls and the order of the Coxeter element to those of the image (`root_iso`, `order_iso`).
(2) Two realizations of one Gram matrix are isometric (`exists_iso`). The simple roots span the space because the system is irreducible (`span_top`), and each root is an image of a simple root.
(3) Let a_i be independent spanning vectors with an integral Gram matrix, with 2 on the diagonal, entries ≤ 0 off the diagonal and a connected graph. Then they are the simple roots of the root system of all lattice vectors of square length 2 (`realizes_lattice`). This set is finite, because the products with the a_i are integers in [−2, 2]. It is stable under its reflections by integrality. Each such vector v has one sign (`lattice_sign`): write v = x − y with disjoint supports and x, y ≥ 0. Then (x, y) ≤ 0, and the lattice is even, so |v|² = 2 forces x = 0 or y = 0. The system is irreducible because the graph is connected.
(4) For E₈ take the usual vectors in ℝ⁸. The Gram matrix is checked entry by entry (`exists_E8`). For E₆ and D₆ take parts of this family (`exists_E6`, `exists_D6`). Each graph is connected, because each node is joined to a centre by a path (`connected_of_centre`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedDecidableInType false

set_option linter.unusedFintypeInType false

open scoped InnerProductSpace Topology

open Finset FOLDU

namespace THMRED

section Defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- `f` is a form of degree `D` on `V_ℂ` with coefficients in `S`: a homogeneous polynomial of degree `D`, with coefficients in `S`,
in finitely many linear forms `z ↦ b(z)`, `b` in the real space `V`. -/
def IsForm (S : Subring ℂ) (D : ℕ) (f : E × E → ℂ) : Prop :=
  ∃ (n : ℕ) (b : Fin n → E) (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous D ∧ (∀ d, P.coeff d ∈ S) ∧
    ∀ z, f z = MvPolynomial.eval (fun i => cval (b i) z) P

/-- `Φ` is the root system of a finite irreducible reflection group on `E`, with simple roots `a` whose Gram matrix is `G`. -/
structure Realizes (G : ι → ι → ℝ) (Φ : Set E) (a : ι → E) : Prop where
  root : IsRootSystem Φ
  simple : IsSimpleSystem Φ a
  irred : Irred (reflGroup Φ)
  gram : ∀ i j, ⟪a i, a j⟫_ℝ = G i j

end Defs

section Restrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : Set E} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {a : ι → E} {U : Submodule ℝ E} {Ψ : Set U} {γ : κ → U} {π : ι → κ}

theorem isForm_restrict {S : Subring ℂ} {D : ℕ} {f : E × E → ℂ} (hf : IsForm S D f) :
    IsForm S D fun z : U × U => f (incl z) := by
  obtain ⟨n, b, P, h1, h2, h3⟩ := hf
  exact ⟨n, fun i => proj U (b i), P, h1, h2, fun z => by simp only [h3, cval_incl]⟩

end Restrict

section Iso

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Φ : Set E} {ι : Type*} [Fintype ι] {a : ι → E} (L : E ≃ₗᵢ[ℝ] F)

theorem cval_iso (b : E) (z : E × E) : cval (L b) (L z.1, L z.2) = cval b z := by
  simp [cval, L.inner_map_map]

theorem cdot_iso (z w : E × E) : cdot (L z.1, L z.2) (L w.1, L w.2) = cdot z w := by
  simp [cdot, L.inner_map_map]

theorem refl_iso (r v : E) : refl (L r) (L v) = L (refl r v) := by
  rw [refl_apply, refl_apply, L.inner_map_map, L.inner_map_map, map_sub, map_smul]

theorem root_iso (h : IsRootSystem Φ) : IsRootSystem (L '' Φ) where
  finite := h.finite.image _
  norm := by rintro _ ⟨b, hb, rfl⟩; rw [L.inner_map_map, h.norm b hb]
  stable := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩
    exact ⟨_, h.stable b hb c hc, (refl_iso L b c).symm⟩

theorem map_comb (n : ι → ℝ) : L (∑ i, n i • a i) = ∑ i, n i • L (a i) := by simp [map_sum]

theorem simple_iso (hs : IsSimpleSystem Φ a) : IsSimpleSystem (L '' Φ) fun i => L (a i) where
  mem := fun i => ⟨_, hs.mem i, rfl⟩
  indep := hs.indep.map' L.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  sign := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨n, h1, h2⟩ := hs.sign b hb
    exact ⟨n, by rw [← map_comb, ← h1], h2⟩

theorem pos_iso : posRoots (L '' Φ) (fun i => L (a i)) = L '' posRoots Φ a := by
  ext b
  constructor
  · rintro ⟨⟨b, hb, rfl⟩, n, h1, h2⟩
    exact ⟨b, ⟨hb, n, L.injective (by rw [h1, map_comb]), h2⟩, rfl⟩
  · rintro ⟨b, ⟨hb, n, h1, h2⟩, rfl⟩
    exact ⟨⟨b, hb, rfl⟩, n, by rw [← map_comb, ← h1], h2⟩

theorem omega_iso (h : IsRootSystem Φ) (m : ℕ) (x u w : E × E) :
    omega (L '' Φ) (fun i => L (a i)) m (L x.1, L x.2) (L u.1, L u.2) (L w.1, L w.2)
      = (L (omega Φ a m x u w).1, L (omega Φ a m x u w).2) := by
  let T : E × E →+ F × F := (L.toLinearEquiv.toLinearMap.prodMap L.toLinearEquiv.toLinearMap).toAddMonoidHom
  have hT : ∀ z, T z = (L z.1, L z.2) := fun z => rfl
  have h1 : ∀ (c : ℝ) z, T (c • z) = c • T z := fun c z => by simp [hT]
  rw [← hT (omega Φ a m x u w)]
  unfold omega
  rw [h1, pos_iso, finsum_mem_image L.injective.injOn, T.map_finsum_mem _ (h.finite.subset fun _ hb => hb.1 : (posRoots Φ a).Finite)]
  congr 1
  refine finsum_mem_congr rfl fun b _ => ?_
  rw [cval_iso, cval_iso, cval_iso, hT]
  simp [cvec]

theorem chamber_iso (x : F) : x ∈ chamber (fun i => L (a i)) ↔ L.symm x ∈ chamber a := by
  simp only [chamber, Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [← L.inner_map_map (a i), L.apply_symm_apply]

theorem wall_iso (h : IsRootSystem Φ) {m : ℕ} {j : ι} {w : E → E} (hw : IsWallFlat Φ a m j w) :
    IsWallFlat (L '' Φ) (fun i => L (a i)) m j fun x => L (w (L.symm x)) := by
  refine ⟨fun x hx => ?_, fun y hy h0 => ?_⟩
  · have hx' := (chamber_iso L x).1 hx
    obtain ⟨hd, hf⟩ := hw.1 _ hx'
    let A : E →L[ℝ] F := L.toContinuousLinearEquiv.toContinuousLinearMap
    let B : F →L[ℝ] E := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : HasFDerivAt (fun x => L (w (L.symm x))) (A.comp ((fderiv ℝ w (L.symm x)).comp B)) x :=
      A.hasFDerivAt.comp x (HasFDerivAt.comp x hd.hasFDerivAt B.hasFDerivAt)
    refine ⟨h1.differentiableAt, fun u => ?_⟩
    rw [h1.fderiv]
    have h2 := omega_iso (a := a) L h m (L.symm x, 0) (L.symm u, 0) (w (L.symm x), 0)
    simp only [L.apply_symm_apply, map_zero] at h2
    rw [h2, ← hf]
    simp [A, B]
  · have hy' : L.symm y ∈ closure (chamber a) :=
      map_mem_closure L.symm.continuous hy fun x hx => (chamber_iso L x).1 hx
    have h1 : ⟪a j, L.symm y⟫_ℝ = 0 := by rw [← L.inner_map_map, L.apply_symm_apply, h0]
    have h3 : Filter.Tendsto L.symm (𝓝[chamber fun i => L (a i)] y) (𝓝[chamber a] (L.symm y)) :=
      tendsto_nhdsWithin_iff.2 ⟨(L.symm.continuous.tendsto y).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx => (chamber_iso L x).1 hx⟩
    refine ((hw.2 _ hy' h1).comp h3).congr fun x => ?_
    simp only [Function.comp_apply]
    rw [← L.inner_map_map, L.apply_symm_apply]

theorem isForm_iso {S : Subring ℂ} {D : ℕ} {f : E × E → ℂ} (hf : IsForm S D f) :
    IsForm S D fun z : F × F => f (L.symm z.1, L.symm z.2) := by
  obtain ⟨n, b, P, h1, h2, h3⟩ := hf
  refine ⟨n, fun i => L (b i), P, h1, h2, fun z => ?_⟩
  change f _ = _
  rw [h3]
  congr 2
  funext i
  rw [← cval_iso L]
  simp

theorem order_iso (l : List ι) : orderOf (coxElt (fun i => L (a i)) l) = orderOf (coxElt a l) := by
  let T : (E ≃ₗᵢ[ℝ] E) →* (F ≃ₗᵢ[ℝ] F) :=
    { toFun := fun g => (L.symm.trans g).trans L
      map_one' := by ext x; simp
      map_mul' := fun g k => by ext x; simp }
  have hT : Function.Injective T := fun g k hgk => by
    ext x
    have := congrArg (fun g : F ≃ₗᵢ[ℝ] F => g (L x)) hgk
    simpa [T] using this
  rw [← orderOf_injective T hT (coxElt a l)]
  congr 1
  unfold coxElt
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  ext x
  simp only [Function.comp_apply, T, MonoidHom.coe_mk, OneHom.coe_mk, LinearIsometryEquiv.trans_apply]
  rw [← refl_iso, L.apply_symm_apply]

end Iso

end THMRED

namespace THMRED

section Same

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {Φ Φ' : Set E} {Ψ : Set F} {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → E} {b : ι → F} {G : ι → ι → ℝ}

/-- A root system is determined by its simple roots. -/
theorem root_sub (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (h' : IsRootSystem Φ') (hs' : IsSimpleSystem Φ' a) : Φ ⊆ Φ' := by
  intro b hb
  obtain ⟨g, hg, i, rfl⟩ := exists_simple h hs hb
  exact group_stable h' (simple_le hs' hg) _ (hs'.mem i)

/-- The simple roots of an irreducible group of rank at least 1 span the space. -/
theorem span_top [Nonempty ι] (h : IsRootSystem Φ) (hs : IsSimpleSystem Φ a) (hI : Irred (reflGroup Φ)) :
    Submodule.span ℝ (Set.range a) = ⊤ := by
  have hS : ∀ i, a i ∈ Submodule.span ℝ (Set.range a) := fun i => Submodule.subset_span ⟨i, rfl⟩
  rcases hI.2 (Submodule.span ℝ (Set.range a)) (fun g hg => by
    rw [reflGroup_eq h hs] at hg
    obtain ⟨l, rfl⟩ := exists_word hg
    clear hg
    induction l with
    | nil => exact fun x hx => hx
    | cons i l ih =>
      intro x hx
      rw [coxElt_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, refl_apply]
      exact sub_mem (ih x hx) (Submodule.smul_mem _ _ (hS i))) with h1 | h1
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have h2 := hS i
    rw [h1, Submodule.mem_bot] at h2
    have h3 := h.norm _ (hs.mem i)
    rw [h2] at h3; simp at h3
  · exact h1

/-- Two realizations of one Gram matrix are isometric. -/
theorem exists_iso [Nonempty ι] (ha : Realizes G Φ a) (hb : Realizes G Ψ b) :
    ∃ L : E ≃ₗᵢ[ℝ] F, Ψ = L '' Φ ∧ b = fun i => L (a i) := by
  let A := Module.Basis.mk ha.simple.indep (span_top ha.root ha.simple ha.irred).ge
  let B := Module.Basis.mk hb.simple.indep (span_top hb.root hb.simple hb.irred).ge
  let f : E ≃ₗ[ℝ] F := A.equiv B (Equiv.refl ι)
  have hf : ∀ i, f (a i) = b i := fun i => by
    have h1 : A i = a i := Module.Basis.mk_apply _ _ _
    have h2 : B i = b i := Module.Basis.mk_apply _ _ _
    rw [← h1, ← h2]; simp [f]
  have hx : ∀ x : E, x = ∑ i, A.repr x i • a i := fun x => by
    conv_lhs => rw [← A.sum_repr x]
    exact sum_congr rfl fun i _ => by rw [Module.Basis.mk_apply]
  have hin : ∀ x y, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    rw [hx x, hx y]
    simp only [map_sum, map_smul, hf, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, ha.gram, hb.gram]
  refine ⟨f.isometryOfInner hin, ?_, funext fun i => (hf i).symm⟩
  have h1 : b = fun i => f.isometryOfInner hin (a i) := funext fun i => (hf i).symm
  have h2 := root_iso (f.isometryOfInner hin) ha.root
  have h3 := simple_iso (f.isometryOfInner hin) ha.simple
  have h4 := hb.simple
  rw [h1] at h4
  exact subset_antisymm (root_sub hb.root h4 h2 h3) (root_sub h2 h3 hb.root h4)

end Same

end THMRED

namespace THMRED

section Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {a : ι → E} {Z : ι → ι → ℤ}

/-- The vectors `v` with `⟪v, v⟫ = 2` of the lattice of the integral combinations of the `a_i`. -/
def latticeRoots (a : ι → E) : Set E := {v | ⟪v, v⟫_ℝ = 2 ∧ ∃ n : ι → ℤ, v = ∑ i, (n i : ℝ) • a i}

theorem int_inner (hZ : ∀ i j, ⟪a i, a j⟫_ℝ = Z i j) (n k : ι → ℤ) :
    ⟪∑ i, (n i : ℝ) • a i, ∑ i, (k i : ℝ) • a i⟫_ℝ = ((∑ i, ∑ j, n i * k j * Z i j : ℤ) : ℝ) := by
  push_cast
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, hZ]
  ring

variable [DecidableEq ι]

/-- The lattice is even. -/
theorem even_norm (hZ : ∀ i j, ⟪a i, a j⟫_ℝ = Z i j) (h2 : ∀ i, Z i i = 2) (n : ι → ℤ) (s : Finset ι) :
    ∃ k : ℤ, ⟪∑ i ∈ s, (n i : ℝ) • a i, ∑ i ∈ s, (n i : ℝ) • a i⟫_ℝ = 2 * k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨n i ^ 2 + n i * ∑ j ∈ s, n j * Z i j + k, ?_⟩
    have h3 : ⟪a i, ∑ j ∈ s, (n j : ℝ) • a j⟫_ℝ = ∑ j ∈ s, (n j : ℝ) * Z i j := by
      simp only [inner_sum, real_inner_smul_right, hZ]
    rw [sum_insert hi, real_inner_add_add_self, hk, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, h3, hZ, h2]
    push_cast
    ring

theorem lattice_sign (hZ : ∀ i j, ⟪a i, a j⟫_ℝ = Z i j) (h2 : ∀ i, Z i i = 2) (h0 : ∀ i j, i ≠ j → Z i j ≤ 0) {n : ι → ℤ}
    (hn : ⟪∑ i, (n i : ℝ) • a i, ∑ i, (n i : ℝ) • a i⟫_ℝ = 2) (hi : LinearIndependent ℝ a) : (∀ i, 0 ≤ n i) ∨ ∀ i, n i ≤ 0 := by
  set x := ∑ i, ((max (n i) 0 : ℤ) : ℝ) • a i with hx
  set y := ∑ i, ((max (-n i) 0 : ℤ) : ℝ) • a i with hy
  have h1 : ∑ i, (n i : ℝ) • a i = x - y := by
    rw [hx, hy, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_smul, ← Int.cast_sub]
    congr 2; omega
  have h3 : ⟪x, y⟫_ℝ ≤ 0 := by
    rw [hx, hy, int_inner hZ]
    exact_mod_cast sum_nonpos fun i _ => sum_nonpos fun j _ => by
      by_cases hij : i = j
      · subst hij
        have : max (n i) 0 * max (-n i) 0 = 0 := by
          rcases le_total (n i) 0 with h | h
          · rw [max_eq_right h, zero_mul]
          · rw [max_eq_right (by omega : -n i ≤ 0), mul_zero]
        rw [this, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (h0 i j hij)
  have h4 : ∀ k : ι → ℤ, (∑ i, (k i : ℝ) • a i) = 0 → ∀ i, k i = 0 := fun k hk i => by
    exact_mod_cast Fintype.linearIndependent_iff.1 hi (fun i => (k i : ℝ)) hk i
  have h5 : ∀ v : E, v ≠ 0 → (∃ k : ℤ, ⟪v, v⟫_ℝ = 2 * k) → 2 ≤ ⟪v, v⟫_ℝ := by
    rintro v hv ⟨k, hk⟩
    have : 0 < ⟪v, v⟫_ℝ := real_inner_self_pos.2 hv
    rw [hk] at this ⊢
    have h6 : (0 : ℝ) < k := by linarith
    have h7 : (1 : ℝ) ≤ k := by exact_mod_cast (Int.cast_pos.1 h6)
    linarith
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right] at hn
  by_cases hx0 : x = 0
  · right; intro i
    have := h4 _ hx0 i
    omega
  by_cases hy0 : y = 0
  · left; intro i
    have := h4 _ hy0 i
    omega
  have h6 := h5 x hx0 (even_norm hZ h2 _ univ)
  have h7 := h5 y hy0 (even_norm hZ h2 _ univ)
  linarith [real_inner_comm x y]

/-- **Existence.** Independent vectors `a_i` that span `E`, with an integral Gram matrix `Z`, `Z_ii = 2`, `Z_ij ≤ 0`, and a
connected diagram, are the simple roots of a finite irreducible root system. -/
theorem realizes_lattice [Nonempty ι] (hZ : ∀ i j, ⟪a i, a j⟫_ℝ = Z i j) (h2 : ∀ i, Z i i = 2) (h0 : ∀ i j, i ≠ j → Z i j ≤ 0)
    (hi : LinearIndependent ℝ a) (hsp : Submodule.span ℝ (Set.range a) = ⊤)
    (hc : ∀ p : ι → Prop, (∀ i j, p i → Z i j ≠ 0 → p j) → ∀ i j, p i → p j) :
    Realizes (fun i j => (Z i j : ℝ)) (latticeRoots a) a := by
  have hmem : ∀ i, a i ∈ latticeRoots a := fun i =>
    ⟨by rw [hZ, h2]; norm_num, Pi.single i 1, by
      rw [Fintype.sum_eq_single i fun j hj => by simp [hj]]; simp⟩
  have hroot : IsRootSystem (latticeRoots a) := by
    refine ⟨?_, fun b hb => hb.1, ?_⟩
    · let f : E → ι → ℝ := fun v i => ⟪a i, v⟫_ℝ
      have hf : Function.Injective f := by
        intro v w hvw
        have h3 : ∀ u ∈ Submodule.span ℝ (Set.range a), ⟪u, v - w⟫_ℝ = 0 := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem x hx => obtain ⟨i, rfl⟩ := hx; rw [inner_sub_right]; exact sub_eq_zero.2 (congrFun hvw i)
          | zero => simp
          | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
          | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
        have h4 := h3 (v - w) (by rw [hsp]; trivial)
        exact sub_eq_zero.1 (inner_self_eq_zero.1 h4)
      have ht : (Set.univ.pi fun _ : ι => (fun k : ℤ => (k : ℝ)) '' Set.Icc (-2) 2).Finite :=
        Set.Finite.pi fun _ => (Set.finite_Icc _ _).image _
      refine Set.Finite.of_finite_image (f := f) (ht.subset ?_) hf.injOn
      rintro _ ⟨v, ⟨hv, n, hn⟩, rfl⟩ i _
      have h3 : ⟪a i, v⟫_ℝ = ((∑ j, n j * Z i j : ℤ) : ℝ) := by
        rw [hn]; push_cast
        simp only [inner_sum, real_inner_smul_right, hZ]
      have h4 := real_inner_mul_inner_self_le (a i) v
      rw [hv, hZ, h2] at h4
      have h5 : ⟪a i, v⟫_ℝ ^ 2 ≤ 2 ^ 2 := by push_cast at h4; nlinarith
      have h6 := abs_le.1 (abs_le_of_sq_le_sq h5 (by norm_num))
      refine ⟨_, ⟨?_, ?_⟩, h3.symm⟩
      · rw [h3] at h6; exact_mod_cast h6.1
      · rw [h3] at h6; exact_mod_cast h6.2
    · rintro b ⟨hb, n, hn⟩ c ⟨hc', k, hk⟩
      refine ⟨by rw [(refl b).inner_map_map, hc'], fun i => k i - (∑ i, ∑ j, n i * k j * Z i j) * n i, ?_⟩
      rw [refl_apply2 hb, show ⟪b, c⟫_ℝ = ((∑ i, ∑ j, n i * k j * Z i j : ℤ) : ℝ) by
        rw [hn, hk]; exact int_inner hZ n k]
      conv_lhs => rw [hk, hn]
      rw [smul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← sub_smul]
      push_cast
      rfl
  have hsimple : IsSimpleSystem (latticeRoots a) a := by
    refine ⟨hmem, hi, ?_⟩
    rintro b ⟨hb, n, rfl⟩
    refine ⟨fun i => n i, rfl, ?_⟩
    rcases lattice_sign hZ h2 h0 hb hi with h | h
    · exact Or.inl fun i => Int.cast_nonneg (h i)
    · exact Or.inr fun i => Int.cast_nonpos.2 (h i)
  refine ⟨hroot, hsimple, ⟨?_, fun S hS => ?_⟩, hZ⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨a i, 0, ne_zero_of_mem hroot (hmem i)⟩
  · have h3 : ∀ i, a i ∉ S → ∀ x ∈ S, ⟪a i, x⟫_ℝ = 0 := by
      intro i hi' x hx
      by_contra hne
      have h4 := hS _ (Subgroup.subset_closure ⟨a i, hmem i, rfl⟩) x hx
      rw [refl_apply2 (hmem i).1] at h4
      have h5 : ⟪a i, x⟫_ℝ • a i ∈ S := by simpa using sub_mem hx h4
      exact hi' ((Submodule.smul_mem_iff _ hne).1 h5)
    by_cases h4 : ∃ i, a i ∈ S
    · right
      obtain ⟨i, hi'⟩ := h4
      have h5 := hc (fun i => a i ∈ S) (fun i j hi1 hij => by
        by_contra hj
        have := h3 j hj _ hi1
        rw [real_inner_comm, hZ] at this
        exact hij (by exact_mod_cast this)) i
      rw [← top_le_iff, ← hsp, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h5 j hi'
    · left
      push Not at h4
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h5 : ∀ u ∈ Submodule.span ℝ (Set.range a), ⟪u, x⟫_ℝ = 0 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h3 i (h4 i) x hx
        | zero => simp
        | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
        | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
      exact inner_self_eq_zero.1 (h5 x (by rw [hsp]; trivial))

/-- Existence on the span of independent vectors of a larger space. -/
theorem exists_realization [Nonempty ι] (hZ : ∀ i j, ⟪a i, a j⟫_ℝ = Z i j) (h2 : ∀ i, Z i i = 2) (h0 : ∀ i j, i ≠ j → Z i j ≤ 0)
    (hi : LinearIndependent ℝ a)
    (hc : ∀ p : ι → Prop, (∀ i j, p i → Z i j ≠ 0 → p j) → ∀ i j, p i → p j) :
    ∃ (Φ : Set (Submodule.span ℝ (Set.range a))) (a' : ι → Submodule.span ℝ (Set.range a)),
      Realizes (fun i j => (Z i j : ℝ)) Φ a' := by
  let a' : ι → Submodule.span ℝ (Set.range a) := fun i => ⟨a i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨latticeRoots a', a', realizes_lattice (fun i j => hZ i j) h2 h0 ?_ ?_ hc⟩
  · exact LinearIndependent.of_comp (Submodule.span ℝ (Set.range a)).subtype hi
  · refine Submodule.map_injective_of_injective (Submodule.span ℝ (Set.range a)).injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    rfl

end Lattice

end THMRED

namespace THMRED

section Types

/-- The Gram matrix of the simple roots for a Coxeter matrix: `-2 cos (π / m_ij)`. -/
noncomputable def gramOf {ι : Type*} (M : CoxeterMatrix ι) : ι → ι → ℝ := fun i j => -2 * Real.cos (Real.pi / M i j)

/-- The Gram matrix of type `D₆`: the Cartan matrix. -/
def gramD6 : Fin 6 → Fin 6 → ℝ := fun i j => (CartanMatrix.D 6 i j : ℝ)

/-- The integral Gram matrix of a Coxeter matrix with the entries 1, 2, 3. -/
def intGram {ι : Type*} (M : CoxeterMatrix ι) : ι → ι → ℤ := fun i j => if M i j = 1 then 2 else if M i j = 3 then -1 else 0

theorem gramOf_int {ι : Type*} {M : CoxeterMatrix ι} (h : ∀ i j, M i j = 1 ∨ M i j = 2 ∨ M i j = 3) :
    gramOf M = fun i j => (intGram M i j : ℝ) := by
  funext i j
  unfold gramOf intGram
  rcases h i j with h | h | h <;> rw [h] <;> simp

/-- The simple roots of `E₈` in `ℝ⁸` (Bourbaki). -/
noncomputable def vecE8 : Fin 8 → EuclideanSpace ℝ (Fin 8) :=
  ![!₂[1/2, -1/2, -1/2, -1/2, -1/2, -1/2, -1/2, 1/2], !₂[1, 1, 0, 0, 0, 0, 0, 0], !₂[-1, 1, 0, 0, 0, 0, 0, 0],
    !₂[0, -1, 1, 0, 0, 0, 0, 0], !₂[0, 0, -1, 1, 0, 0, 0, 0], !₂[0, 0, 0, -1, 1, 0, 0, 0], !₂[0, 0, 0, 0, -1, 1, 0, 0],
    !₂[0, 0, 0, 0, 0, -1, 1, 0]]

set_option maxHeartbeats 1600000 in
theorem vecE8_gram (i j : Fin 8) : ⟪vecE8 i, vecE8 j⟫_ℝ = (intGram CoxeterMatrix.E₈ i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    (simp [vecE8, intGram, CoxeterMatrix.E₈, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_eight]; try norm_num)

theorem vecE8_indep : LinearIndependent ℝ vecE8 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h (j : Fin 8) := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v j) hc
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp [vecE8, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5 h6 h7
  intro i
  fin_cases i <;> simp <;> linarith

theorem connected_of_centre {ι : Type*} {Z : ι → ι → ℤ} (i₀ : ι)
    (h : ∀ p : ι → Prop, (∀ i j, Z i j ≠ 0 → (p i ↔ p j)) → ∀ i, p i ↔ p i₀) (hs : ∀ i j, Z i j = Z j i) :
    ∀ p : ι → Prop, (∀ i j, p i → Z i j ≠ 0 → p j) → ∀ i j, p i → p j := by
  intro p hp i j hi
  have h1 := h p fun i j hij => ⟨fun h => hp i j h hij, fun h => hp j i h (by rwa [hs])⟩
  exact (h1 j).2 ((h1 i).1 hi)

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
/-- There is a root system of type `E₈`. -/
theorem exists_E8 : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (Φ : Set V) (a : Fin 8 → V), Realizes (gramOf CoxeterMatrix.E₈) Φ a := by
  rw [gramOf_int (by decide)]
  obtain ⟨Φ, a, h⟩ := exists_realization vecE8_gram (by decide) (by decide) vecE8_indep
    (connected_of_centre 3 (fun p h => by
      have h1 := h 0 2 (by decide); have h2 := h 2 3 (by decide); have h3 := h 1 3 (by decide); have h4 := h 4 3 (by decide)
      have h5 := h 5 4 (by decide); have h6 := h 6 5 (by decide); have h7 := h 7 6 (by decide)
      intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> tauto) (by decide))
  exact ⟨_, _, _, inferInstance, Φ, a, h⟩

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
/-- There is a root system of type `E₆`. -/
theorem exists_E6 : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (Φ : Set V) (a : Fin 6 → V), Realizes (gramOf CoxeterMatrix.E₆) Φ a := by
  rw [gramOf_int (by decide)]
  have hZ : ∀ i j : Fin 6, intGram CoxeterMatrix.E₈ (Fin.castLE (show 6 ≤ 8 by decide) i) (Fin.castLE (show 6 ≤ 8 by decide) j)
    = intGram CoxeterMatrix.E₆ i j := by decide
  obtain ⟨Φ, a, h⟩ := exists_realization (a := fun i : Fin 6 => vecE8 (Fin.castLE (show 6 ≤ 8 by decide) i))
    (Z := intGram CoxeterMatrix.E₆) (fun i j => by rw [vecE8_gram, hZ]) (by decide) (by decide)
    (vecE8_indep.comp _ (Fin.castLE_injective (show 6 ≤ 8 by decide)))
    (connected_of_centre 3 (fun p h => by
      have h1 := h 0 2 (by decide); have h2 := h 2 3 (by decide); have h3 := h 1 3 (by decide); have h4 := h 4 3 (by decide)
      have h5 := h 5 4 (by decide)
      intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> tauto) (by decide))
  exact ⟨_, _, _, inferInstance, Φ, a, h⟩

-- This proof needs the older, weaker transparency check of isDefEq.
set_option backward.isDefEq.respectTransparency false in
/-- There is a root system of type `D₆`. -/
theorem exists_D6 : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (Φ : Set V) (a : Fin 6 → V), Realizes gramD6 Φ a := by
  have hZ : ∀ i j : Fin 6, intGram CoxeterMatrix.E₈ ((![6, 5, 4, 3, 1, 2] : Fin 6 → Fin 8) i)
    ((![6, 5, 4, 3, 1, 2] : Fin 6 → Fin 8) j) = CartanMatrix.D 6 i j := by decide
  obtain ⟨Φ, a, h⟩ := exists_realization (a := fun i : Fin 6 => vecE8 ((![6, 5, 4, 3, 1, 2] : Fin 6 → Fin 8) i))
    (Z := CartanMatrix.D 6) (fun i j => by rw [vecE8_gram, hZ]) (by decide) (by decide)
    (vecE8_indep.comp _ (by decide))
    (connected_of_centre 3 (fun p h => by
      have h1 := h 0 1 (by decide); have h2 := h 1 2 (by decide); have h3 := h 2 3 (by decide); have h4 := h 4 3 (by decide)
      have h5 := h 5 3 (by decide)
      intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> tauto) (by decide))
  exact ⟨_, _, _, inferInstance, Φ, a, h⟩

end Types

section Red

/-- `χ` is a two-colouring of the diagram of the Gram matrix `G`. -/
def IsCol {ι : Type*} (G : ι → ι → ℝ) (χ : ι → Bool) : Prop := ∀ i j, i ≠ j → G i j ≠ 0 → χ i ≠ χ j

end Red

end THMRED
