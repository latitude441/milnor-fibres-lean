/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The rotation on the cluster complex, and the link of a negative simple root

HAND PROOF. (1) Compatibility does not change under the rotation `R`: by `compat_c1` it may be tested with any power of `R` that sends the first root
to a negative simple root, and one uses the exponents `k` and `k + 1`. So powers of `R` send faces of the cluster complex to faces of the same size,
because they are injective (`image_iterate_mem_gammaC`). As `R` is a bijection of a finite set, some positive power is the identity (`exists_period`).
(2) The set of all negative simple roots is a face with `n` elements: the coordinate of `-α_j` at `i ≠ j` is `0`. (3) `exists_link` gives, for a node
`i`, the Coxeter system on the other nodes, with the inherited matrix and colours, realised on the parabolic subgroup, and its rank is `n - 1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace Rot

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Internal

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Internal: `R` maps `Φ_{≥-1}` into itself. -/
theorem rphi_mem_aPos_i [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : Rphi χ a ∈ aPos cs := by
  exact F49.C1Api.iterate_mem cs χ ha 1

/-- Internal: compatibility is `R`-invariant on `Φ_{≥-1}`. -/
theorem compat_rphi_iff_i [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ (Rphi χ a) (Rphi χ b) ↔ Compat χ a b := by
  intro a ha b hb
  obtain ⟨k, i, hk⟩ := (F49.rot_neg cs χ).1 (Rphi χ a) (rphi_mem_aPos_i cs χ ha)
  have h1 := (F49.compat_c1 cs χ).2 (Rphi χ a) (rphi_mem_aPos_i cs χ ha) (Rphi χ b) (rphi_mem_aPos_i cs χ hb) k i hk
  have hk' : (Rphi χ)^[k + 1] a = -simpleRoot i := by
    rw [Function.iterate_succ_apply]; exact hk
  have h2 := (F49.compat_c1 cs χ).2 a ha b hb (k + 1) i hk'
  rw [h1, h2, Function.iterate_succ_apply]

/-- Internal: compatibility is `R^k`-invariant on `Φ_{≥-1}`. -/
theorem compat_iterate_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, Compat χ ((Rphi χ)^[k] a) ((Rphi χ)^[k] b) ↔ Compat χ a b := by
  induction k with
  | zero => intro a _ b _; exact Iff.rfl
  | succ k ih =>
    intro a ha b hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      compat_rphi_iff_i cs χ _ (F49.C1Api.iterate_mem cs χ ha k) _ (F49.C1Api.iterate_mem cs χ hb k)]
    exact ih a ha b hb

end Internal

section Exports

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem exists_period [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ aPos cs, (Rphi χ)^[N] a = a := by
  classical
  have hb := (F49.BaseApi.tau_aPos16 cs χ).2
  let e : Equiv.Perm ↥(aPos cs : Set (B →₀ ℝ)) := Set.BijOn.equiv _ hb
  refine ⟨orderOf e, orderOf_pos e, fun a ha => ?_⟩
  have h2 : ∀ n : ℕ, (((e ^ n) ⟨a, ha⟩ : ↥(aPos cs : Set (B →₀ ℝ))) : B →₀ ℝ) = (Rphi χ)^[n] a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih]
      rfl
  rw [← h2, pow_orderOf_eq_one]
  rfl

open Classical in
theorem image_iterate_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : ℕ) (f : Finset (B →₀ ℝ)) (hf : f ⊆ aPos cs) :
    (f.image (Rphi χ)^[k] ∈ gammaC χ ↔ f ∈ gammaC χ) ∧ (f.image (Rphi χ)^[k]).card = f.card := by
  have hinj : Set.InjOn (Rphi χ)^[k] (f : Set (B →₀ ℝ)) :=
    (F49.C1Api.iterate_injOn cs χ k).mono (Finset.coe_subset.2 hf)
  refine ⟨?_, Finset.card_image_of_injOn hinj⟩
  rw [F16.CpfApi.mem_gammaC_iff, F16.CpfApi.mem_gammaC_iff]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hf, fun a ha b hb hab => ?_⟩
    have := h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      (fun he => hab (hinj ha hb he))
    exact (compat_iterate_iff cs χ k a (hf ha) b (hf hb)).1 this
  · rintro ⟨-, h⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact F49.C1Api.iterate_mem cs χ (hf ha) k
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      exact (compat_iterate_iff cs χ k a (hf ha) b (hf hb)).2 (h a ha b hb (fun he => hxy (he ▸ rfl)))

open Classical in
theorem negSimple_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) :
    (Finset.univ.image fun i : B => -simpleRoot i) ∈ gammaC χ ∧
      (Finset.univ.image fun i : B => -simpleRoot i).card = Fintype.card B := by
  have hinj : Function.Injective (fun i : B => -simpleRoot i) := by
    intro i j hij
    have h' : (Finsupp.single i (1 : ℝ)) = Finsupp.single j 1 := neg_injective hij
    exact Finsupp.single_left_injective one_ne_zero h'
  refine ⟨?_, ?_⟩
  · rw [F16.CpfApi.mem_gammaC_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact F44.Vert.neg_simpleRoot_mem_aPos cs i
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
      have hji : j ≠ i := fun h => hxy (h ▸ rfl)
      exact ⟨0, i, rfl, F49.C1Api.neg_simpleRoot_ne hji⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]

theorem exists_link [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : B) (P : Prop)
    (h : ∀ {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
      (cs' : CoxeterSystem M' W') (χ' : Bicolouring cs') (e : B' → B) (ι : W' →* W),
      Function.Injective e → (∀ k, k ≠ i ↔ ∃ k', e k' = k) → (∀ k l, M' k l = M (e k) (e l)) →
      (∀ k, χ'.colour k = χ.colour (e k)) → Function.Injective ι → (∀ k, ι (cs'.simple k) = cs.simple (e k)) →
      Fintype.card B' + 1 = Fintype.card B → P) : P := by
  classical
  let K : Set B := {k | k ≠ i}
  let cs' := F13.Para.paraSystem cs K
  have hcomm : ∀ k l : K, χ.colour k.1 = χ.colour l.1 → Commute (cs'.simple k) (cs'.simple l) := by
    intro k l hkl
    have hc := (χ.comm k.1 l.1 hkl).eq
    show cs'.simple k * cs'.simple l = cs'.simple l * cs'.simple k
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, F13.Para.paraSystem_simple, F13.Para.paraSystem_simple]
    exact hc
  let χ' : Bicolouring cs' := ⟨fun k => χ.colour k.1, hcomm⟩
  refine h cs' χ' Subtype.val (F13.parabolic cs K).subtype Subtype.val_injective ?_ ?_ ?_ ?_ ?_ ?_
  · intro k
    exact ⟨fun hk => ⟨⟨k, hk⟩, rfl⟩, fun ⟨k', hk'⟩ => hk' ▸ k'.2⟩
  · intro k l
    rfl
  · intro k
    rfl
  · exact Subgroup.subtype_injective _
  · intro k
    exact F13.Para.paraSystem_simple cs K k
  · rw [Fintype.card_subtype]
    have hfil : (Finset.univ.filter (fun k => k ∈ K)) = Finset.univ.erase i := by
      ext k
      simp [K]
    rw [hfil, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have := Fintype.card_pos_iff.2 ⟨i⟩
    omega

end Exports

end Rot

end F60
