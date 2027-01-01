/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.SumLinearCharNat

@[expose] public section

/-!
# Cancellation for lattices over `ℤ[N]`, relative to Jacobinski's theorem

HAND PROOF. `N` is a finite group, `a : F → L` and `b : G → L` are surjective, `F` and `G` are free
of the same rank, and `K = ker b`. The aim is an isomorphism `f : F ≅ G` with `b f = a`. (1) Arrows.
Treat a map to `L` as a module over one auxiliary ring, so that maps of arrows are linear maps.
Schanuel's lemma gives an isomorphism of the arrows `a` and `b` after a trivial arrow is added to
each (`schanuel`). (2) Stable isomorphism. A matrix with entries in the trace ideal of `K` factors
through a power of `b` (`fac_of_trace`). So, if the trace ideal is the whole ring, `a ⊕ b^k ≅ b ⊕
b^k`. The same is true if the trace ideal contains the kernel of `ℤ[N] → ℤ[N/B]` for a normal
subgroup `B` with split quotient such that `K` has no vector fixed by `B`: then one corrects by a
lift from the quotient (`exchange`, `stable_iso`, `stable_of_ideal`). (3) From stable to true
(`cancel_abs`). The maps from `b` to `a` are a module over `End(b)` that is stably free of rank one.
The kernel of `End(b) → End_(ℚN)(ℚ ⊗ K) × ℚ` has square zero (`ordMap_sq`), so it is sufficient to
have freeness over the image, an order (`free_of_reduction`). A generator is an isomorphism. (4) The
order. It spans the semisimple algebra (`ordMap_span`, `ct_semisimple`). If the algebra had a
totally definite quaternion factor, then `End_(ℝN)(ℝ ⊗ K)` would have a factor `ℍ`; this is excluded
by hypothesis (`eichler_of_real`). So Jacobinski's theorem applies, and stably free modules of rank
one are free (`order_SFC`). (5) An isomorphism of the arrows is an isomorphism over `L` up to a
sign, and the sign is corrected (`fix_sign`). This gives `cancel`, and `cancel_of_equiv` for a
kernel known up to isomorphism. (6) The last part shows that the trace ideal is two-sided and that
the `n` with `1 - n` in it are a normal subgroup (`oneSub`).

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. Jacobinski's cancellation theorem is not proved here: it is the named hypothesis
`JacobinskiSFC`.
-/

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace N3CANC

/-- **Cancelling a summand `T`.**  If `V ⊕ T ≅ U ⊕ T` with `T → T` block `D` and `D + ψ φ = 1` for
some `φ : T → Z`, `ψ : Z → T`, then `V ⊕ Z ≅ U ⊕ Z`. -/
def exchange {S : Type*} [Ring S] {U V T Z : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup T] [AddCommGroup Z] [Module S U] [Module S V] [Module S T] [Module S Z]
    (Φ : (V × T) ≃ₗ[S] (U × T)) (φ : T →ₗ[S] Z) (ψ : Z →ₗ[S] T)
    (h : ∀ t, (Φ (0, t)).2 + ψ (φ t) = t) : (V × Z) ≃ₗ[S] (U × Z) where
  toFun x := ((Φ (x.1, -((Φ (x.1, 0)).2 + ψ x.2))).1, x.2 + φ (-((Φ (x.1, 0)).2 + ψ x.2)))
  map_add' x y := by
    have h1 : (Φ (x.1 + y.1, 0)) = Φ (x.1, 0) + Φ (y.1, 0) := by rw [← map_add]; simp
    have h2 : ∀ t t', Φ (x.1 + y.1, t + t') = Φ (x.1, t) + Φ (y.1, t') := by
      intro t t'; rw [← map_add]; rfl
    have h3 : -((Φ (x.1 + y.1, 0)).2 + ψ (x.2 + y.2))
        = -((Φ (x.1, 0)).2 + ψ x.2) + -((Φ (y.1, 0)).2 + ψ y.2) := by
      rw [h1, map_add, Prod.snd_add]; abel
    refine Prod.ext ?_ ?_
    · change (Φ (x.1 + y.1, -((Φ (x.1 + y.1, 0)).2 + ψ (x.2 + y.2)))).1 = _
      rw [h3, h2]; rfl
    · change x.2 + y.2 + φ (-((Φ (x.1 + y.1, 0)).2 + ψ (x.2 + y.2))) = _
      rw [h3, map_add]
      change _ = (x.2 + φ _) + (y.2 + φ _)
      abel
  map_smul' c x := by
    have h1 : (Φ (c • x.1, 0)) = c • Φ (x.1, 0) := by rw [← map_smul]; simp
    have h2 : ∀ t, Φ (c • x.1, c • t) = c • Φ (x.1, t) := by
      intro t; rw [← map_smul]; rfl
    have h3 : -((Φ (c • x.1, 0)).2 + ψ (c • x.2)) = c • -((Φ (x.1, 0)).2 + ψ x.2) := by
      rw [h1, map_smul, Prod.smul_snd, smul_neg, smul_add]
    refine Prod.ext ?_ ?_
    · change (Φ (c • x.1, -((Φ (c • x.1, 0)).2 + ψ (c • x.2)))).1 = _
      rw [h3, h2]; rfl
    · change c • x.2 + φ (-((Φ (c • x.1, 0)).2 + ψ (c • x.2))) = _
      rw [h3, map_smul]
      change _ = c • (x.2 + φ _)
      rw [smul_add]
  invFun y := ((Φ.symm (y.1, -ψ y.2)).1, y.2 - φ (Φ.symm (y.1, -ψ y.2)).2)
  left_inv x := by
    set t := -((Φ (x.1, 0)).2 + ψ x.2) with ht
    have h1 : Φ (x.1, t) = ((Φ (x.1, t)).1, -ψ (x.2 + φ t)) := by
      refine Prod.ext rfl ?_
      have : Φ (x.1, t) = Φ (x.1, 0) + Φ (0, t) := by rw [← map_add]; simp
      have h2 := h t
      change (Φ (x.1, t)).2 = -ψ (x.2 + φ t)
      have h3 : (Φ (0, t)).2 = t - ψ (φ t) := eq_sub_of_add_eq h2
      have hA : (Φ (x.1, 0)).2 = -t - ψ x.2 := by rw [ht]; abel
      rw [this, Prod.snd_add, h3, map_add, hA]; abel
    change ((Φ.symm ((Φ (x.1, t)).1, -ψ (x.2 + φ t))).1,
      (x.2 + φ t) - φ (Φ.symm ((Φ (x.1, t)).1, -ψ (x.2 + φ t))).2) = x
    rw [← h1, LinearEquiv.symm_apply_apply]
    simp
  right_inv y := by
    set q := Φ.symm (y.1, -ψ y.2) with hq
    have h1 : Φ (q.1, q.2) = (y.1, -ψ y.2) := by
      change Φ q = _; rw [hq, LinearEquiv.apply_symm_apply]
    have h2 : Φ (q.1, q.2) = Φ (q.1, 0) + Φ (0, q.2) := by rw [← map_add]; simp
    have h3 : -((Φ (q.1, 0)).2 + ψ (y.2 - φ q.2)) = q.2 := by
      have h4 := congrArg Prod.snd (h2.symm.trans h1)
      rw [Prod.snd_add] at h4
      have h5 := h q.2
      have h4' : (Φ (q.1, 0)).2 = -ψ y.2 - (Φ (0, q.2)).2 := eq_sub_of_add_eq h4
      rw [h4', map_sub]
      nth_rewrite 3 [← h5]
      abel
    change ((Φ (q.1, -((Φ (q.1, 0)).2 + ψ (y.2 - φ q.2)))).1,
      (y.2 - φ q.2) + φ (-((Φ (q.1, 0)).2 + ψ (y.2 - φ q.2)))) = y
    rw [h3, h1]
    simp

section Abs

variable {Λ : Type*} [Ring Λ] (𝔟 : Ideal Λ) [𝔟.IsTwoSided]

/-- `𝔟 X` -/
def bX (X : Type*) [AddCommGroup X] [Module Λ X] : Submodule Λ X :=
  Submodule.span Λ {y | ∃ c ∈ 𝔟, ∃ x : X, y = c • x}

theorem smul_mem_bX {X : Type*} [AddCommGroup X] [Module Λ X] {c : Λ} (hc : c ∈ 𝔟) (x : X) :
    c • x ∈ bX 𝔟 X := Submodule.subset_span ⟨c, hc, x, rfl⟩

theorem bX_tors (X : Type*) [AddCommGroup X] [Module Λ X] :
    Module.IsTorsionBySet Λ (X ⧸ bX 𝔟 X) 𝔟 := by
  rintro x ⟨c, hc⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change c • Submodule.Quotient.mk x = 0
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact smul_mem_bX 𝔟 hc x

instance bXmod (X : Type*) [AddCommGroup X] [Module Λ X] : Module (Λ ⧸ 𝔟) (X ⧸ bX 𝔟 X) :=
  (bX_tors 𝔟 X).module

theorem bX_smul (X : Type*) [AddCommGroup X] [Module Λ X] (c : Λ) (x : X) :
    (Ideal.Quotient.mk 𝔟 c) • (Submodule.Quotient.mk x : X ⧸ bX 𝔟 X)
      = Submodule.Quotient.mk (c • x) := rfl

/-- reduction of a stably free relation modulo `𝔟` -/
theorem reduce_stable {X : Type*} [AddCommGroup X] [Module Λ X] (k : ℕ)
    (θ : (X × (Fin k → Λ)) ≃ₗ[Λ] (Λ × (Fin k → Λ))) :
    Nonempty (((X ⧸ bX 𝔟 X) × (Fin k → Λ ⧸ 𝔟)) ≃ₗ[Λ ⧸ 𝔟] ((Λ ⧸ 𝔟) × (Fin k → Λ ⧸ 𝔟))) := by
  classical
  let mk := Ideal.Quotient.mk 𝔟
  have mk0 : ∀ c, mk c = 0 ↔ c ∈ 𝔟 := fun c => Ideal.Quotient.eq_zero_iff_mem
  let p : X × (Fin k → Λ) → (X ⧸ bX 𝔟 X) × (Fin k → Λ ⧸ 𝔟) :=
    fun m => (Submodule.Quotient.mk m.1, fun i => mk (m.2 i))
  let p' : Λ × (Fin k → Λ) → (Λ ⧸ 𝔟) × (Fin k → Λ ⧸ 𝔟) := fun m => (mk m.1, fun i => mk (m.2 i))
  have padd : ∀ x y, p (x + y) = p x + p y := fun x y => rfl
  have p'add : ∀ x y, p' (x + y) = p' x + p' y := fun x y => rfl
  have psub : ∀ x y, p (x - y) = p x - p y := fun x y => rfl
  have p'sub : ∀ x y, p' (x - y) = p' x - p' y := fun x y => rfl
  have psmul : ∀ c x, p (c • x) = mk c • p x := fun c x => rfl
  have p'smul : ∀ c x, p' (c • x) = mk c • p' x := fun c x => rfl
  have psurj : Function.Surjective p := by
    rintro ⟨x, c⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    choose c' hc' using fun i => Ideal.Quotient.mk_surjective (c i)
    exact ⟨(x, c'), Prod.ext rfl (funext hc')⟩
  have p'surj : Function.Surjective p' := by
    rintro ⟨x, c⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    choose c' hc' using fun i => Ideal.Quotient.mk_surjective (c i)
    exact ⟨(x, c'), Prod.ext rfl (funext hc')⟩
  have k0 : ∀ x ∈ bX 𝔟 X, ((x, 0) : X × (Fin k → Λ)) ∈ bX 𝔟 (X × (Fin k → Λ)) := by
    intro x hx
    rw [bX] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, y, rfl⟩ := hy
      have : ((c • y, 0) : X × (Fin k → Λ)) = c • (y, 0) := by simp
      rw [this]; exact smul_mem_bX 𝔟 hc _
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      have : ((y + z, 0) : X × (Fin k → Λ)) = (y, 0) + (z, 0) := by simp
      rw [this]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      have : ((c • y, 0) : X × (Fin k → Λ)) = c • (y, 0) := by simp
      rw [this]; exact Submodule.smul_mem _ _ hy
  have k1 : ∀ m, p m = 0 → m ∈ bX 𝔟 (X × (Fin k → Λ)) := by
    rintro ⟨x, c⟩ hm
    have hx : x ∈ bX 𝔟 X := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst hm)
    have hc : ∀ i, c i ∈ 𝔟 := fun i => (mk0 _).1 (congrFun (congrArg Prod.snd hm) i)
    have e : ((x, c) : X × (Fin k → Λ)) = (x, 0) + ∑ i, c i • ((0 : X), (Pi.single i 1 : Fin k → Λ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · ext j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact Submodule.add_mem _ (k0 x hx) (Submodule.sum_mem _ fun i _ => smul_mem_bX 𝔟 (hc i) _)
  have k1' : ∀ m, p' m = 0 → m ∈ bX 𝔟 (Λ × (Fin k → Λ)) := by
    rintro ⟨x, c⟩ hm
    have hx : x ∈ 𝔟 := (mk0 _).1 (congrArg Prod.fst hm)
    have hc : ∀ i, c i ∈ 𝔟 := fun i => (mk0 _).1 (congrFun (congrArg Prod.snd hm) i)
    have e : ((x, c) : Λ × (Fin k → Λ)) = x • (1, 0) + ∑ i, c i • ((0 : Λ), (Pi.single i 1 : Fin k → Λ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · ext j
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact Submodule.add_mem _ (smul_mem_bX 𝔟 hx _) (Submodule.sum_mem _ fun i _ => smul_mem_bX 𝔟 (hc i) _)
  have k2 : ∀ m ∈ bX 𝔟 (X × (Fin k → Λ)), p' (θ m) = 0 := by
    intro m hm
    unfold bX at hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, y, rfl⟩ := hy
      rw [map_smul, p'smul, (mk0 c).2 hc, zero_smul]
    | zero => rw [map_zero]; rfl
    | add y z _ _ hy hz => rw [map_add, p'add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, p'smul, hy, smul_zero]
  have k2' : ∀ m ∈ bX 𝔟 (Λ × (Fin k → Λ)), p (θ.symm m) = 0 := by
    intro m hm
    unfold bX at hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, y, rfl⟩ := hy
      rw [map_smul, psmul, (mk0 c).2 hc, zero_smul]
    | zero => rw [map_zero]; rfl
    | add y z _ _ hy hz => rw [map_add, padd, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, psmul, hy, smul_zero]
  have w1 : ∀ x y, p x = p y → p' (θ x) = p' (θ y) := by
    intro x y hxy
    rw [← sub_eq_zero, ← p'sub, ← map_sub]
    exact k2 _ (k1 _ (by rw [psub, hxy, sub_self]))
  have w2 : ∀ x y, p' x = p' y → p (θ.symm x) = p (θ.symm y) := by
    intro x y hxy
    rw [← sub_eq_zero, ← psub, ← map_sub]
    exact k2' _ (k1' _ (by rw [p'sub, hxy, sub_self]))
  let s := Function.surjInv psurj
  let s' := Function.surjInv p'surj
  have hs : ∀ y, p (s y) = y := Function.surjInv_eq psurj
  have hs' : ∀ y, p' (s' y) = y := Function.surjInv_eq p'surj
  refine ⟨{ toFun := fun y => p' (θ (s y)), invFun := fun y => p (θ.symm (s' y)),
            map_add' := ?_, map_smul' := ?_, left_inv := ?_, right_inv := ?_ }⟩
  · intro x y
    rw [← p'add, ← map_add]
    exact w1 _ _ (by rw [padd, hs, hs, hs])
  · intro c x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    change _ = mk c • _
    rw [← p'smul, ← map_smul]
    exact w1 _ _ (by rw [psmul, hs, hs])
  · intro y
    have := w2 (s' (p' (θ (s y)))) (θ (s y)) (hs' _)
    change p (θ.symm (s' (p' (θ (s y))))) = y
    rw [this, θ.symm_apply_apply, hs]
  · intro y
    have := w1 (s (p (θ.symm (s' y)))) (θ.symm (s' y)) (hs _)
    change p' (θ (s (p (θ.symm (s' y))))) = y
    rw [this, θ.apply_symm_apply, hs']

theorem free_of_reduction {X : Type*} [AddCommGroup X] [Module Λ X]
    (h2 : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, x * y = 0) (hproj : Module.Projective Λ X)
    (η : (X ⧸ bX 𝔟 X) ≃ₗ[Λ ⧸ 𝔟] (Λ ⧸ 𝔟)) :
    ∃ u : X, Function.Bijective (fun c : Λ => c • u) := by
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (η.symm 1)
  let α : Λ →ₗ[Λ] X := LinearMap.toSpanSingleton Λ X u
  have hα : ∀ c, α c = c • u := fun c => rfl
  have h2X : ∀ c ∈ 𝔟, ∀ x ∈ bX 𝔟 X, c • x = 0 := by
    intro c hc x hx
    unfold bX at hx
    induction hx using Submodule.span_induction generalizing c with
    | mem y hy => obtain ⟨c', hc', y, rfl⟩ := hy; rw [smul_smul, h2 c hc c' hc', zero_smul]
    | zero => rw [smul_zero]
    | add y z _ _ hy hz => rw [smul_add, hy c hc, hz c hc, add_zero]
    | smul c' y _ hy => rw [smul_smul]; exact hy _ (𝔟.mul_mem_right _ hc)
  have near : ∀ x : X, ∃ c : Λ, x - c • u ∈ bX 𝔟 X := by
    intro x
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (η (Submodule.Quotient.mk x))
    refine ⟨c, ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, ← bX_smul, hu]
    apply η.injective
    rw [map_smul, η.apply_symm_apply, hc, smul_eq_mul, mul_one]
  have hsurj : Function.Surjective α := by
    have h3 : bX 𝔟 X ≤ LinearMap.range α := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨c, hc, x, rfl⟩
      obtain ⟨c', hc'⟩ := near x
      refine ⟨c * c', ?_⟩
      have := h2X c hc _ hc'
      rw [smul_sub, sub_eq_zero] at this
      rw [hα, mul_smul, this]
    intro x
    obtain ⟨c, hc⟩ := near x
    obtain ⟨c', hc'⟩ := h3 hc
    exact ⟨c' + c, by rw [map_add, hc', hα]; abel⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property α LinearMap.id hsurj
  have hs' : ∀ x, s x • u = x := fun x => LinearMap.congr_fun hs x
  refine ⟨u, ?_, hsurj⟩
  have hker : ∀ c : Λ, c • u = 0 → c = 0 := by
    intro c hc
    let ε := 1 - s u
    have e1 : ∀ c : Λ, c • u = 0 → c * ε = c := by
      intro c hc
      have : c * s u = 0 := by rw [← smul_eq_mul, ← map_smul, hc, map_zero]
      simp only [ε]; rw [mul_sub, mul_one, this, sub_zero]
    have e2 : ε • u = 0 := by simp only [ε]; rw [sub_smul, one_smul, hs', sub_self]
    have e3 : ∀ c : Λ, c • u = 0 → c ∈ 𝔟 := by
      intro c hc
      have h4 : (Ideal.Quotient.mk 𝔟 c) • (η.symm 1) = 0 := by
        rw [← hu, bX_smul, hc]; rfl
      have h5 := congrArg η h4
      rw [map_smul, η.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at h5
      exact Ideal.Quotient.eq_zero_iff_mem.1 h5
    have e4 : ε = 0 := by rw [← e1 ε e2]; exact h2 _ (e3 _ e2) _ (e3 _ e2)
    rw [← e1 c hc, e4, mul_zero]
  intro c c' h
  have : (c - c') • u = 0 := by rw [sub_smul]; exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (hker _ this)

end Abs

theorem cancel_abs {S : Type*} [Ring S] {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module S U]
    [Module S V] (k : ℕ) (e : (V × (Fin k → U)) ≃ₗ[S] (U × (Fin k → U)))
    (𝔟 : Ideal (Module.End S U)) [𝔟.IsTwoSided] (h2 : ∀ x ∈ 𝔟, ∀ y ∈ 𝔟, x * y = 0)
    (hO : Nonempty ((((V →ₗ[S] U) ⧸ bX 𝔟 (V →ₗ[S] U)) × (Fin k → Module.End S U ⧸ 𝔟))
          ≃ₗ[Module.End S U ⧸ 𝔟] ((Module.End S U ⧸ 𝔟) × (Fin k → Module.End S U ⧸ 𝔟))) →
        Nonempty (((V →ₗ[S] U) ⧸ bX 𝔟 (V →ₗ[S] U)) ≃ₗ[Module.End S U ⧸ 𝔟] (Module.End S U ⧸ 𝔟))) :
    Nonempty (V ≃ₗ[S] U) := by
  classical
  let dV : ((V →ₗ[S] U) × (Fin k → Module.End S U)) ≃ₗ[Module.End S U] ((V × (Fin k → U)) →ₗ[S] U) :=
    ((LinearEquiv.refl (Module.End S U) (V →ₗ[S] U)).prodCongr
      (LinearMap.lsum S (fun _ : Fin k => U) (Module.End S U))).trans (LinearMap.coprodEquiv (Module.End S U))
  let dU : ((U →ₗ[S] U) × (Fin k → Module.End S U)) ≃ₗ[Module.End S U] ((U × (Fin k → U)) →ₗ[S] U) :=
    ((LinearEquiv.refl (Module.End S U) (U →ₗ[S] U)).prodCongr
      (LinearMap.lsum S (fun _ : Fin k => U) (Module.End S U))).trans (LinearMap.coprodEquiv (Module.End S U))
  let θ : ((V →ₗ[S] U) × (Fin k → Module.End S U)) ≃ₗ[Module.End S U]
      (Module.End S U × (Fin k → Module.End S U)) :=
    (dV.trans (e.congrLeft U (Module.End S U))).trans dU.symm
  have hproj : Module.Projective (Module.End S U) (V →ₗ[S] U) := by
    have : Module.Projective (Module.End S U) ((V →ₗ[S] U) × (Fin k → Module.End S U)) :=
      Module.Projective.of_equiv θ.symm
    exact Module.Projective.of_split (LinearMap.inl _ (V →ₗ[S] U) (Fin k → Module.End S U))
      (LinearMap.fst _ _ _) (LinearMap.fst_comp_inl _ _ _)
  obtain ⟨η⟩ := hO (reduce_stable 𝔟 k θ)
  obtain ⟨u, hu⟩ := free_of_reduction 𝔟 h2 hproj η
  obtain ⟨c0, hc0⟩ := hu.2 (LinearMap.fst S U (Fin k → U) ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl S V _)
  choose c hc using fun i : Fin k => hu.2
    (LinearMap.proj i ∘ₗ LinearMap.snd S U (Fin k → U) ∘ₗ e.toLinearMap ∘ₗ LinearMap.inl S V _)
  let v : U →ₗ[S] V := LinearMap.fst S V (Fin k → U) ∘ₗ e.symm.toLinearMap ∘ₗ
    (LinearMap.prod c0 (LinearMap.pi c))
  have hvu : ∀ x, v (u x) = x := by
    intro x
    have e1 : (LinearMap.prod c0 (LinearMap.pi c)) (u x) = e (x, 0) := by
      refine Prod.ext ?_ ?_
      · exact LinearMap.congr_fun hc0 x
      · funext i; exact LinearMap.congr_fun (hc i) x
    change (e.symm ((LinearMap.prod c0 (LinearMap.pi c)) (u x))).1 = x
    rw [e1, e.symm_apply_apply]
  have huv : u ∘ₗ v = LinearMap.id := by
    apply hu.1
    refine LinearMap.ext fun x => ?_
    change u (v (u x)) = u x
    rw [hvu]
  exact ⟨LinearEquiv.ofLinearMap u v huv (LinearMap.ext hvu)⟩

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset

open scoped MonoidAlgebra

namespace N3CANC

universe u

section Arrow

variable {R L : Type*} [Ring R] [AddCommGroup L]

/-- operators for the arrow category -/
abbrev OpX (R L : Type*) [Ring R] [AddCommGroup L] := R ⊕ (L →+ ℤ) ⊕ Unit

/-- free ring on the operators -/
abbrev OpS (R L : Type*) [Ring R] [AddCommGroup L] := FreeAlgebra ℤ (OpX R L)

/-- An arrow `M → L ⊗ C`, given by its pairing with the functionals of `L`. -/
@[ext]
structure Ar {M C : Type*} [AddCommGroup M] [AddCommGroup C] (pr : (L →+ ℤ) → M →+ C) where
  /-- source -/
  fst : M
  /-- target coordinate -/
  snd : C

variable {M C M' C' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup C]
  [AddCommGroup M'] [Module R M'] [AddCommGroup C']

/-- the underlying pair -/
def Ar.eqv (pr : (L →+ ℤ) → M →+ C) : Ar pr ≃ M × C :=
  ⟨fun x => (x.1, x.2), fun q => ⟨q.1, q.2⟩, fun _ => rfl, fun _ => rfl⟩

instance (pr : (L →+ ℤ) → M →+ C) : AddCommGroup (Ar pr) := (Ar.eqv pr).addCommGroup

/-- the action of one operator -/
def opf (R : Type*) [Ring R] [Module R M] (pr : (L →+ ℤ) → M →+ C) : OpX R L → Module.End ℤ (Ar pr)
  | Sum.inl r => AddMonoidHom.toIntLinearMap
      { toFun := fun z => ⟨r • z.1, 0⟩
        map_zero' := Ar.ext (smul_zero r) rfl
        map_add' := fun x y => Ar.ext (smul_add r x.1 y.1) (add_zero 0).symm }
  | Sum.inr (Sum.inl l) => AddMonoidHom.toIntLinearMap
      { toFun := fun z => ⟨0, pr l z.1⟩
        map_zero' := Ar.ext rfl (map_zero (pr l))
        map_add' := fun x y => Ar.ext (add_zero 0).symm (map_add (pr l) x.1 y.1) }
  | Sum.inr (Sum.inr _) => AddMonoidHom.toIntLinearMap
      { toFun := fun z => ⟨0, z.2⟩
        map_zero' := rfl
        map_add' := fun x y => Ar.ext (add_zero 0).symm rfl }

instance arMod (pr : (L →+ ℤ) → M →+ C) : Module (OpS R L) (Ar pr) :=
  Module.compHom (Ar pr) (FreeAlgebra.lift ℤ (opf R pr)).toRingHom

variable (pr : (L →+ ℤ) → M →+ C) (pr' : (L →+ ℤ) → M' →+ C')

theorem op_smul (o : OpX R L) (z : Ar pr) :
    (FreeAlgebra.ι ℤ o : OpS R L) • z = opf R pr o z := by
  change (FreeAlgebra.lift ℤ (opf R pr) (FreeAlgebra.ι ℤ o)) z = _
  rw [FreeAlgebra.lift_ι_apply]

/-- additive maps that commute with the generators are linear -/
def linOfGen {X A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module (FreeAlgebra ℤ X) A]
    [Module (FreeAlgebra ℤ X) B] (f : A →+ B)
    (h : ∀ (x : X) (a : A), f ((FreeAlgebra.ι ℤ x : FreeAlgebra ℤ X) • a)
      = (FreeAlgebra.ι ℤ x : FreeAlgebra ℤ X) • f a) :
    A →ₗ[FreeAlgebra ℤ X] B :=
  { f with
    map_smul' := by
      intro s
      change ∀ a, f (s • a) = s • f a
      induction s with
      | grade0 n =>
        intro a
        have e : (algebraMap ℤ (FreeAlgebra ℤ X)) n = (n : FreeAlgebra ℤ X) := by simp
        rw [e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
      | grade1 x => exact h x
      | mul a b ha hb => intro z; rw [mul_smul, ha, hb, mul_smul]
      | add a b ha hb => intro z; rw [add_smul, map_add, ha, hb, add_smul] }

/-- morphisms of arrows -/
def mkAr (x : M →ₗ[R] M') (c : C →+ C') (h : ∀ l m, c (pr l m) = pr' l (x m)) :
    Ar pr →ₗ[OpS R L] Ar pr' :=
  linOfGen (X := OpX R L)
    { toFun := fun z => ⟨x z.1, c z.2⟩
      map_zero' := Ar.ext (map_zero x) (map_zero c)
      map_add' := fun z w => Ar.ext (map_add x z.1 w.1) (map_add c z.2 w.2) } (by
    rintro (r | l | _) z
    · rw [op_smul, op_smul]
      exact Ar.ext (map_smul x r z.1) (map_zero c)
    · rw [op_smul, op_smul]
      exact Ar.ext (map_zero x) (h l z.1)
    · rw [op_smul, op_smul]
      exact Ar.ext (map_zero x) rfl)

variable {pr pr'}

theorem ar_split (f : Ar pr →ₗ[OpS R L] Ar pr') (m : M) (n : C) :
    f ⟨m, n⟩ = ⟨(f ⟨m, 0⟩).1, (f ⟨0, n⟩).2⟩ := by
  have h1 : (f ⟨m, 0⟩).2 = 0 := by
    have e : (FreeAlgebra.ι ℤ (Sum.inr (Sum.inr ())) : OpS R L) • (⟨m, 0⟩ : Ar pr) = 0 := by
      rw [op_smul]; rfl
    have := congrArg f e
    rw [map_smul, map_zero, op_smul] at this
    exact congrArg Ar.snd this
  have h2 : (f ⟨0, n⟩).1 = 0 := by
    have e : (FreeAlgebra.ι ℤ (Sum.inr (Sum.inr ())) : OpS R L) • (⟨0, n⟩ : Ar pr) = ⟨0, n⟩ := by
      rw [op_smul]; rfl
    have := congrArg f e
    rw [map_smul, op_smul] at this
    exact (congrArg Ar.fst this).symm
  have h3 : (⟨m, n⟩ : Ar pr) = ⟨m, 0⟩ + ⟨0, n⟩ := Ar.ext (add_zero m).symm (zero_add n).symm
  rw [h3, map_add]
  refine Ar.ext ?_ ?_
  · change (f ⟨m, 0⟩).1 + (f ⟨0, n⟩).1 = _
    rw [h2, add_zero]
  · change (f ⟨m, 0⟩).2 + (f ⟨0, n⟩).2 = _
    rw [h1, zero_add]

/-- source component -/
def fstH (f : Ar pr →ₗ[OpS R L] Ar pr') : M →ₗ[R] M' where
  toFun m := (f ⟨m, 0⟩).1
  map_add' m m' := by
    have : (⟨m + m', 0⟩ : Ar pr) = ⟨m, 0⟩ + ⟨m', 0⟩ := Ar.ext rfl (add_zero 0).symm
    rw [this, map_add]; rfl
  map_smul' r m := by
    have e : (FreeAlgebra.ι ℤ (Sum.inl r) : OpS R L) • (⟨m, 0⟩ : Ar pr) = ⟨r • m, 0⟩ := by
      rw [op_smul]; rfl
    rw [← e, map_smul, op_smul]; rfl

/-- target component -/
def sndH (f : Ar pr →ₗ[OpS R L] Ar pr') : C →+ C' where
  toFun n := (f ⟨0, n⟩).2
  map_zero' := by
    have : (⟨0, 0⟩ : Ar pr) = 0 := rfl
    rw [this, map_zero]; rfl
  map_add' n n' := by
    have : (⟨0, n + n'⟩ : Ar pr) = ⟨0, n⟩ + ⟨0, n'⟩ := Ar.ext (add_zero 0).symm rfl
    rw [this, map_add]; rfl

theorem ar_apply (f : Ar pr →ₗ[OpS R L] Ar pr') (m : M) (n : C) :
    f ⟨m, n⟩ = ⟨fstH f m, sndH f n⟩ := ar_split f m n

theorem ar_compat (f : Ar pr →ₗ[OpS R L] Ar pr') (l : L →+ ℤ) (m : M) :
    sndH f (pr l m) = pr' l (fstH f m) := by
  have e : (FreeAlgebra.ι ℤ (Sum.inr (Sum.inl l)) : OpS R L) • (⟨m, 0⟩ : Ar pr) = ⟨0, pr l m⟩ := by
    rw [op_smul]; rfl
  have := congrArg f e
  rw [map_smul, op_smul] at this
  exact (congrArg Ar.snd this).symm

theorem fstH_comp {M'' C'' : Type*} [AddCommGroup M''] [Module R M''] [AddCommGroup C'']
    {pr'' : (L →+ ℤ) → M'' →+ C''} (g : Ar pr' →ₗ[OpS R L] Ar pr'') (f : Ar pr →ₗ[OpS R L] Ar pr') (m : M) :
    fstH (g ∘ₗ f) m = fstH g (fstH f m) := by
  change (g (f ⟨m, 0⟩)).1 = _
  rw [ar_apply f, ar_apply g]

theorem sndH_comp {M'' C'' : Type*} [AddCommGroup M''] [Module R M''] [AddCommGroup C'']
    {pr'' : (L →+ ℤ) → M'' →+ C''} (g : Ar pr' →ₗ[OpS R L] Ar pr'') (f : Ar pr →ₗ[OpS R L] Ar pr') (n : C) :
    sndH (g ∘ₗ f) n = sndH g (sndH f n) := by
  change (g (f ⟨0, n⟩)).2 = _
  rw [ar_apply f, ar_apply g]

theorem ar_ext {f g : Ar pr →ₗ[OpS R L] Ar pr'} (h1 : ∀ m, fstH f m = fstH g m)
    (h2 : ∀ n, sndH f n = sndH g n) : f = g := by
  refine LinearMap.ext ?_
  rintro ⟨m, n⟩
  rw [ar_apply f, ar_apply g, h1, h2]

end Arrow

section Step

variable {R : Type*} [Ring R] {F G L : Type*} [AddCommGroup F] [AddCommGroup G] [AddCommGroup L]
  [Module R F] [Module R G] [Module R L]

/-- the arrow `b : G → L` -/
def prU (b : G →ₗ[R] L) : (L →+ ℤ) → G →+ ℤ := fun l => l.comp b.toAddMonoidHom

/-- the arrow `R^s → 0` -/
def prT (R L : Type*) [Ring R] [AddCommGroup L] (s : ℕ) : (L →+ ℤ) → (Fin s → R) →+ PUnit.{1} := fun _ => 0

theorem prU_apply (b : G →ₗ[R] L) (l : L →+ ℤ) (g : G) : prU b l g = l (b g) := rfl

/-- **Schanuel**: `V ⊕ T^s ≅ U ⊕ T^s` over the identity of `L`. -/
theorem schanuel (s : ℕ) (a : F →ₗ[R] L) (b : G →ₗ[R] L) (u : G →ₗ[R] F) (v : F →ₗ[R] G)
    (hu : ∀ g, a (u g) = b g) (hv : ∀ f, b (v f) = a f)
    (eF : F ≃ₗ[R] (Fin s → R)) (eG : G ≃ₗ[R] (Fin s → R)) :
    ∃ Φ : (Ar (prU a) × Ar (prT R L s)) ≃ₗ[OpS R L] (Ar (prU b) × Ar (prT R L s)),
      ∀ (f : F) (n : ℤ) (t : Fin s → R) (z : PUnit.{1}),
        Φ ((⟨f, n⟩ : Ar (prU a)), (⟨t, z⟩ : Ar (prT R L s))) =
          ((⟨v f + (eG.symm t - v (u (eG.symm t))), n⟩ : Ar (prU b)),
            (⟨eF (f - u (eG.symm t)), PUnit.unit⟩ : Ar (prT R L s))) := by
  let α : Ar (prU a) →ₗ[OpS R L] Ar (prU b) :=
    mkAr _ _ v (AddMonoidHom.id ℤ) (fun l m => by simp [prU_apply, hv])
  let β : Ar (prT R L s) →ₗ[OpS R L] Ar (prU b) :=
    mkAr _ _ (eG.symm.toLinearMap - v ∘ₗ u ∘ₗ eG.symm.toLinearMap) 0
      (fun l m => by simp [prU_apply, hv, hu])
  let γ : Ar (prU a) →ₗ[OpS R L] Ar (prT R L s) := mkAr _ _ eF.toLinearMap 0 (fun l m => rfl)
  let δ : Ar (prT R L s) →ₗ[OpS R L] Ar (prT R L s) :=
    mkAr _ _ (-(eF.toLinearMap ∘ₗ u ∘ₗ eG.symm.toLinearMap)) 0 (fun l m => rfl)
  let α' : Ar (prU b) →ₗ[OpS R L] Ar (prU a) :=
    mkAr _ _ u (AddMonoidHom.id ℤ) (fun l m => by simp [prU_apply, hu])
  let β' : Ar (prT R L s) →ₗ[OpS R L] Ar (prU a) :=
    mkAr _ _ (eF.symm.toLinearMap - u ∘ₗ v ∘ₗ eF.symm.toLinearMap) 0
      (fun l m => by simp [prU_apply, hv, hu])
  let γ' : Ar (prU b) →ₗ[OpS R L] Ar (prT R L s) := mkAr _ _ eG.toLinearMap 0 (fun l m => rfl)
  let δ' : Ar (prT R L s) →ₗ[OpS R L] Ar (prT R L s) :=
    mkAr _ _ (-(eG.toLinearMap ∘ₗ v ∘ₗ eF.symm.toLinearMap)) 0 (fun l m => rfl)
  let P := LinearMap.prod (α.coprod β) (γ.coprod δ)
  let P' := LinearMap.prod (α'.coprod β') (γ'.coprod δ')
  have hP : ∀ (f : F) (n : ℤ) (t : Fin s → R) (z : PUnit.{1}),
        P ((⟨f, n⟩ : Ar (prU a)), (⟨t, z⟩ : Ar (prT R L s))) =
          ((⟨v f + (eG.symm t - v (u (eG.symm t))), n⟩ : Ar (prU b)),
            (⟨eF (f - u (eG.symm t)), PUnit.unit⟩ : Ar (prT R L s))) := by
    intro f n t z
    refine Prod.ext (Ar.ext ?_ ?_) (Ar.ext ?_ rfl)
    · rfl
    · change n + 0 = n; rw [add_zero]
    · change eF f + -(eF (u (eG.symm t))) = eF (f - u (eG.symm t))
      rw [map_sub, sub_eq_add_neg]
  have hP' : ∀ (g : G) (n : ℤ) (t : Fin s → R) (z : PUnit.{1}),
        P' ((⟨g, n⟩ : Ar (prU b)), (⟨t, z⟩ : Ar (prT R L s))) =
          ((⟨u g + (eF.symm t - u (v (eF.symm t))), n⟩ : Ar (prU a)),
            (⟨eG (g - v (eF.symm t)), PUnit.unit⟩ : Ar (prT R L s))) := by
    intro f n t z
    refine Prod.ext (Ar.ext ?_ ?_) (Ar.ext ?_ rfl)
    · rfl
    · change n + 0 = n; rw [add_zero]
    · change eG f + -(eG (v (eF.symm t))) = eG (f - v (eF.symm t))
      rw [map_sub, sub_eq_add_neg]
  refine ⟨LinearEquiv.ofLinearMap P P' ?_ ?_, hP⟩
  · refine LinearMap.ext ?_
    rintro ⟨⟨g, n⟩, ⟨t, z⟩⟩
    change P (P' ((⟨g, n⟩ : Ar (prU b)), (⟨t, z⟩ : Ar (prT R L s)))) = _
    rw [hP', hP]
    refine Prod.ext (Ar.ext ?_ rfl) (Ar.ext ?_ rfl)
    · change v (u g + (eF.symm t - u (v (eF.symm t)))) + (eG.symm (eG (g - v (eF.symm t)))
        - v (u (eG.symm (eG (g - v (eF.symm t)))))) = g
      rw [eG.symm_apply_apply]; simp only [map_add, map_sub]; abel
    · change eF (u g + (eF.symm t - u (v (eF.symm t))) - u (eG.symm (eG (g - v (eF.symm t))))) = t
      rw [eG.symm_apply_apply]
      have : u g + (eF.symm t - u (v (eF.symm t))) - u (g - v (eF.symm t)) = eF.symm t := by
        rw [map_sub]; abel
      rw [this, eF.apply_symm_apply]
  · refine LinearMap.ext ?_
    rintro ⟨⟨g, n⟩, ⟨t, z⟩⟩
    change P' (P ((⟨g, n⟩ : Ar (prU a)), (⟨t, z⟩ : Ar (prT R L s)))) = _
    rw [hP, hP']
    refine Prod.ext (Ar.ext ?_ rfl) (Ar.ext ?_ rfl)
    · change u (v g + (eG.symm t - v (u (eG.symm t)))) + (eF.symm (eF (g - u (eG.symm t)))
        - u (v (eF.symm (eF (g - u (eG.symm t)))))) = g
      rw [eF.symm_apply_apply]; simp only [map_add, map_sub]; abel
    · change eG (v g + (eG.symm t - v (u (eG.symm t))) - v (eF.symm (eF (g - u (eG.symm t))))) = t
      rw [eF.symm_apply_apply]
      have : v g + (eG.symm t - v (u (eG.symm t))) - v (g - u (eG.symm t)) = eG.symm t := by
        rw [map_sub]; abel
      rw [this, eG.apply_symm_apply]

/-- `E` factors through a power of the arrow `b` -/
def Fac (b : G →ₗ[R] L) {s : ℕ} (E : (Fin s → R) →ₗ[R] (Fin s → R)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (φ : Ar (prT R L s) →ₗ[OpS R L] (ι → Ar (prU b)))
    (ψ : (ι → Ar (prU b)) →ₗ[OpS R L] Ar (prT R L s)),
    ∀ t : Fin s → R, ψ (φ (⟨t, PUnit.unit⟩ : Ar (prT R L s))) =
      (⟨E t, PUnit.unit⟩ : Ar (prT R L s))

theorem Fac.add {b : G →ₗ[R] L} {s : ℕ} {E E' : (Fin s → R) →ₗ[R] (Fin s → R)} (h : Fac b E)
    (h' : Fac b E') : Fac b (E + E') := by
  obtain ⟨ι, _, φ, ψ, h⟩ := h
  obtain ⟨ι', _, φ', ψ', h'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance,
    LinearMap.pi (Sum.elim (fun i => LinearMap.proj i ∘ₗ φ) (fun i => LinearMap.proj i ∘ₗ φ')),
    ψ ∘ₗ LinearMap.funLeft _ _ Sum.inl + ψ' ∘ₗ LinearMap.funLeft _ _ Sum.inr, fun t => ?_⟩
  change ψ (φ _) + ψ' (φ' _) = _
  rw [h, h']; rfl

theorem Fac.zero (b : G →ₗ[R] L) (s : ℕ) : Fac b (0 : (Fin s → R) →ₗ[R] (Fin s → R)) :=
  ⟨Empty, inferInstance, 0, 0, fun t => rfl⟩

theorem Fac.precomp {b : G →ₗ[R] L} {s : ℕ} {E : (Fin s → R) →ₗ[R] (Fin s → R)} (h : Fac b E)
    (q : (Fin s → R) →ₗ[R] (Fin s → R)) : Fac b (E ∘ₗ q) := by
  obtain ⟨ι, _, φ, ψ, h⟩ := h
  exact ⟨ι, inferInstance, φ ∘ₗ mkAr _ _ q 0 (fun _ _ => rfl), ψ, fun t => h (q t)⟩

/-- the trace ideal `J(K)`: the left ideal generated by the values of all functionals `K → R` -/
def traceIdeal (R K : Type*) [Ring R] [AddCommGroup K] [Module R K] : Ideal R :=
  Submodule.span R {r | ∃ (h : K →ₗ[R] R) (x : K), h x = r}

/-- A matrix with entries in the trace ideal of `ker b` factors through a power of `b`. -/
theorem fac_of_trace (b : G →ₗ[R] L) (s : ℕ)
    (hext : ∀ h : LinearMap.ker b →ₗ[R] R, ∃ h' : G →ₗ[R] R, ∀ x : LinearMap.ker b, h' x = h x)
    (E : (Fin s → R) →ₗ[R] (Fin s → R))
    (hE : ∀ i j, E (Pi.single i 1) j ∈ traceIdeal R (LinearMap.ker b)) : Fac b E := by
  classical
  let el : Fin s → Fin s → R → ((Fin s → R) →ₗ[R] (Fin s → R)) := fun i j c =>
    LinearMap.single R (fun _ => R) j ∘ₗ LinearMap.toSpanSingleton R R c ∘ₗ LinearMap.proj i
  have el_apply : ∀ i j c t, el i j c t = Pi.single j (t i * c) := fun i j c t => rfl
  have key : ∀ i j, ∀ c ∈ traceIdeal R (LinearMap.ker b), Fac b (el i j c) := by
    intro i j c hc
    unfold traceIdeal at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨h, x, rfl⟩ := hc
      obtain ⟨h', hh'⟩ := hext h
      refine ⟨Unit, inferInstance,
        LinearMap.pi (fun _ => mkAr _ _ (LinearMap.toSpanSingleton R G x ∘ₗ LinearMap.proj i) 0 (fun l m => ?_)),
        mkAr _ _ (LinearMap.single R (fun _ => R) j ∘ₗ h') 0 (fun _ _ => rfl) ∘ₗ LinearMap.proj (), fun t => ?_⟩
      · change (0 : ℤ) = l (b (m i • (x : G)))
        rw [map_smul, x.2, smul_zero, map_zero]
      · refine Ar.ext ?_ rfl
        change (Pi.single j (h' (t i • (x : G))) : Fin s → R) = Pi.single j (t i * h x)
        rw [map_smul, hh']; rfl
    | zero =>
      have : el i j 0 = 0 := by refine LinearMap.ext fun t => ?_; rw [el_apply]; simp
      rw [this]; exact Fac.zero b s
    | add c c' _ _ hc hc' =>
      have : el i j (c + c') = el i j c + el i j c' := by
        refine LinearMap.ext fun t => ?_
        rw [LinearMap.add_apply, el_apply, el_apply, el_apply, mul_add, Pi.single_add]
      rw [this]; exact hc.add hc'
    | smul r c _ hc =>
      have : el i j (r • c) = el i j c ∘ₗ el i i r := by
        refine LinearMap.ext fun t => ?_
        change (Pi.single j (t i * (r * c)) : Fin s → R)
          = Pi.single j ((Pi.single i (t i * r) : Fin s → R) i * c)
        rw [Pi.single_eq_same, mul_assoc]
      rw [this]; exact hc.precomp _
  have sumF : ∀ (S : Finset (Fin s × Fin s)), Fac b (∑ q ∈ S, el q.1 q.2 (E (Pi.single q.1 1) q.2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using Fac.zero b s
    | insert q S hq ih => rw [Finset.sum_insert hq]; exact (key _ _ _ (hE _ _)).add ih
  have hsum : E = ∑ q ∈ (univ : Finset (Fin s × Fin s)), el q.1 q.2 (E (Pi.single q.1 1) q.2) := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    funext j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, Finset.sum_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · rw [el_apply]; simp
    · intro j' _ hj'; rw [el_apply]; simp [Ne.symm hj']
    · simp
    · intro i' _ hi'
      apply Finset.sum_eq_zero; intro j' _
      rw [el_apply]; simp [hi']
    · simp
  rw [hsum]; exact sumF _

/-- **From a good `T`-block to `V ⊕ U^k ≅ U ⊕ U^k`.** -/
theorem stable_iso (s : ℕ) (a : F →ₗ[R] L) (b : G →ₗ[R] L) (u : G →ₗ[R] F) (v : F →ₗ[R] G)
    (hu : ∀ g, a (u g) = b g) (hv : ∀ f, b (v f) = a f)
    (eF : F ≃ₗ[R] (Fin s → R)) (eG : G ≃ₗ[R] (Fin s → R))
    (hext : ∀ h : LinearMap.ker b →ₗ[R] R, ∃ h' : G →ₗ[R] R, ∀ x : LinearMap.ker b, h' x = h x)
    (q : (Fin s → R) ≃ₗ[R] (Fin s → R))
    (hq : ∀ i j, ((Pi.single i 1 : Fin s → R) + q (eF (u (eG.symm (Pi.single i 1))))) j
      ∈ traceIdeal R (LinearMap.ker b)) :
    ∃ k : ℕ, Nonempty ((Ar (prU a) × (Fin k → Ar (prU b))) ≃ₗ[OpS R L]
      (Ar (prU b) × (Fin k → Ar (prU b)))) := by
  obtain ⟨Φ, hΦ⟩ := schanuel s a b u v hu hv eF eG
  let D : (Fin s → R) →ₗ[R] (Fin s → R) := eF.toLinearMap ∘ₗ u ∘ₗ eG.symm.toLinearMap
  obtain ⟨ι, _, φ, ψ, h⟩ := fac_of_trace b s hext (LinearMap.id + q.toLinearMap ∘ₗ D) hq
  let q1 : Ar (prT R L s) ≃ₗ[OpS R L] Ar (prT R L s) :=
    LinearEquiv.ofLinearMap (mkAr _ _ q.toLinearMap 0 (fun _ _ => rfl))
      (mkAr _ _ q.symm.toLinearMap 0 (fun _ _ => rfl))
      (LinearMap.ext fun t => Ar.ext (q.apply_symm_apply _) rfl)
      (LinearMap.ext fun t => Ar.ext (q.symm_apply_apply _) rfl)
  let Φ' := Φ.trans ((LinearEquiv.refl (OpS R L) (Ar (prU b))).prodCongr q1)
  have h' : ∀ t, (Φ' (0, t)).2 + ψ (φ t) = t := by
    rintro ⟨t, z⟩
    have e1 : (Φ' (0, (⟨t, z⟩ : Ar (prT R L s)))).2 = ⟨q (eF (0 - u (eG.symm t))), PUnit.unit⟩ := by
      change q1 (Φ ((⟨0, 0⟩ : Ar (prU a)), (⟨t, z⟩ : Ar (prT R L s)))).2 = _
      rw [hΦ]; rfl
    rw [e1]
    have e2 := h t
    refine Ar.ext ?_ rfl
    change q (eF (0 - u (eG.symm t))) + (ψ (φ (⟨t, PUnit.unit⟩ : Ar (prT R L s)))).1 = t
    rw [e2]
    change q (eF (0 - u (eG.symm t))) + (t + q (eF (u (eG.symm t)))) = t
    rw [zero_sub, map_neg, map_neg]; abel
  let e := exchange Φ' φ ψ h'
  let r := LinearEquiv.funCongrLeft (OpS R L) (Ar (prU b)) (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, ⟨(((LinearEquiv.refl _ (Ar (prU a))).prodCongr r).symm.trans e).trans
    ((LinearEquiv.refl _ (Ar (prU b))).prodCongr r)⟩⟩

end Step

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset

open scoped MonoidAlgebra

namespace N3CANC

universe u

section ZN

variable {N : Type*} [Group N] [Fintype N]

variable {F G L : Type*} [AddCommGroup F] [AddCommGroup G] [AddCommGroup L]
  [Module ℤ[N] F] [Module ℤ[N] G] [Module ℤ[N] L]

/-- a `ℤ`-linear retraction onto the kernel -/
theorem exists_zret (b : G →ₗ[ℤ[N]] L) (hb : Function.Surjective b) [Module.Free ℤ L] :
    ∃ ret : G →ₗ[ℤ] LinearMap.ker b, ∀ x : LinearMap.ker b, ret x = x := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (b.toAddMonoidHom.toIntLinearMap)
    (LinearMap.id : L →ₗ[ℤ] L) hb
  have hs' : ∀ y, b (s y) = y := fun y => LinearMap.congr_fun hs y
  refine ⟨AddMonoidHom.toIntLinearMap
    { toFun := fun g => ⟨g - s (b g), by rw [LinearMap.mem_ker, map_sub, hs', sub_self]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        change x + y - s (b (x + y)) = (x - s (b x)) + (y - s (b y))
        rw [map_add, map_add]; abel) }, fun x => Subtype.ext ?_⟩
  change (x : G) - s (b x) = x
  rw [x.2, map_zero, sub_zero]

theorem hext_ZN (b : G →ₗ[ℤ[N]] L) (hb : Function.Surjective b) [Module.Free ℤ L]
    (h : LinearMap.ker b →ₗ[ℤ[N]] ℤ[N]) :
    ∃ h' : G →ₗ[ℤ[N]] ℤ[N], ∀ x : LinearMap.ker b, h' x = h x := by
  classical
  obtain ⟨ret, hret⟩ := exists_zret b hb
  let π : G →ₗ[ℤ] ℤ[N] := AddMonoidHom.toIntLinearMap
    { toFun := fun g => MonoidAlgebra.single 1 ((h (ret g)).coeff 1)
      map_zero' := by simp
      map_add' := fun x y => by simp [MonoidAlgebra.single_add] }
  have hπ : ∀ g, π g = MonoidAlgebra.single 1 ((h (ret g)).coeff 1) := fun g => rfl
  refine ⟨π.sumOfConjugatesEquivariant N, fun x => ?_⟩
  rw [LinearMap.sumOfConjugatesEquivariant_apply]
  have e1 : ∀ g : N, π.conjugate g (x : G) = MonoidAlgebra.single g⁻¹ ((h x).coeff g⁻¹) := by
    intro g
    rw [LinearMap.conjugate_apply, hπ]
    have e2 : ret (MonoidAlgebra.single g (1 : ℤ) • (x : G)) = MonoidAlgebra.single g (1 : ℤ) • x :=
      hret (MonoidAlgebra.single g (1 : ℤ) • x)
    rw [e2, map_smul, smul_eq_mul, smul_eq_mul, MonoidAlgebra.single_mul_single]
    congr 1
    · simp
    · rw [MonoidAlgebra.coeff_single_mul_apply]; simp
  rw [Finset.sum_congr rfl (fun g _ => e1 g)]
  rw [Fintype.sum_equiv (Equiv.inv N) (fun g => MonoidAlgebra.single g⁻¹ ((h x).coeff g⁻¹))
    (fun g => MonoidAlgebra.single g ((h x).coeff g)) (fun g => rfl)]
  refine MonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- the elements fixed by a subgroup -/
def invB (B : Subgroup N) (M : Type*) [AddCommGroup M] [Module ℤ[N] M] : Submodule ℤ M where
  carrier := {m | ∀ x ∈ B, MonoidAlgebra.single x (1 : ℤ) • m = m}
  zero_mem' := fun x _ => smul_zero _
  add_mem' := fun {m m'} hm hm' x hx => by rw [smul_add, hm x hx, hm' x hx]
  smul_mem' := fun c m hm x hx => by rw [smul_comm, hm x hx]

/-- `∑_{x ∈ B} x` -/
noncomputable def nu (B : Subgroup N) : ℤ[N] := by
  classical exact ∑ x ∈ univ.filter (· ∈ B), MonoidAlgebra.single x (1 : ℤ)

theorem nu_smul_mem (B : Subgroup N) (M : Type*) [AddCommGroup M] [Module ℤ[N] M] (m : M) :
    nu B • m ∈ invB B M := by
  classical
  intro x hx
  rw [smul_smul]
  congr 1
  rw [nu, Finset.mul_sum]
  refine Finset.sum_nbij' (fun y => x * y) (fun y => x⁻¹ * y) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact B.mul_mem hx hy
  · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact B.mul_mem (B.inv_mem hx) hy
  · intro y _; simp
  · intro y _; simp
  · intro y _; rw [MonoidAlgebra.single_mul_single, mul_one]

/-- the projection `ℤ[N] → ℤ[N/B]` -/
noncomputable def piB (B : Subgroup N) [B.Normal] : ℤ[N] →+* ℤ[N ⧸ B] :=
  MonoidAlgebra.mapDomainRingHom ℤ (QuotientGroup.mk' B)

theorem piB_single (B : Subgroup N) [B.Normal] (n : N) (c : ℤ) :
    piB B (MonoidAlgebra.single n c) = MonoidAlgebra.single (n : N ⧸ B) c := by
  simp [piB]

theorem piB_nu (B : Subgroup N) [B.Normal] : ∃ m : ℕ, m ≠ 0 ∧ piB B (nu B) = (m : ℤ[N ⧸ B]) := by
  classical
  refine ⟨(univ.filter (· ∈ B)).card, Finset.card_ne_zero.2 ⟨1, by simp⟩, ?_⟩
  rw [nu, map_sum, Finset.sum_congr rfl (g := fun _ => (1 : ℤ[N ⧸ B])), Finset.sum_const, nsmul_one]
  intro x hx
  rw [piB_single, (QuotientGroup.eq_one_iff x).2 (by simpa using hx)]; rfl

theorem piB_of_nu (B : Subgroup N) [B.Normal] (r : ℤ[N]) (h : nu B * r = 0) : piB B r = 0 := by
  obtain ⟨m, hm, e⟩ := piB_nu B
  have h1 : piB B (nu B * r) = 0 := by rw [h, map_zero]
  rw [map_mul, e] at h1
  refine MonoidAlgebra.ext (Finsupp.ext fun n => ?_)
  have h2 := congrArg (fun z : ℤ[N ⧸ B] => z.coeff n) h1
  rw [← nsmul_eq_mul] at h2
  have h3 : (m • (piB B r)).coeff n = m • ((piB B r).coeff n) := by
    rw [MonoidAlgebra.coeff_smul]; rfl
  simp only [h3] at h2
  have h4 : m • ((piB B r).coeff n) = 0 := h2
  rw [nsmul_eq_mul, mul_eq_zero] at h4
  exact h4.resolve_left (by exact_mod_cast hm)

theorem map_invB {B : Subgroup N} {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Module ℤ[N] P]
    [Module ℤ[N] Q] (f : P →ₗ[ℤ[N]] Q) {x : P} (hx : x ∈ invB B P) : f x ∈ invB B Q := by
  intro y hy
  rw [← map_smul, hx y hy]

/-- if `K` has no nonzero `B`-fixed vector then neither has `ker a` -/
theorem inv_ker (B : Subgroup N) (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) (u : G →ₗ[ℤ[N]] F)
    (hu : ∀ g, a (u g) = b g) (e : F ≃ₗ[ℤ[N]] G) [Module.Finite ℤ G]
    (hK : ∀ k, b k = 0 → k ∈ invB B G → k = 0) :
    ∀ k, a k = 0 → k ∈ invB B F → k = 0 := by
  let A : Submodule ℤ F := invB B F ⊓ (LinearMap.ker (a.toAddMonoidHom.toIntLinearMap))
  let f : (invB B G × A) →ₗ[ℤ] invB B G := AddMonoidHom.toIntLinearMap
    { toFun := fun q => ⟨e (q.2.1 - u q.1.1), by
        exact map_invB e.toLinearMap (Submodule.sub_mem _ q.2.2.1 (map_invB u q.1.2))⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by
        change e (((x.2 : F) + y.2) - u ((x.1 : G) + y.1)) = e _ + e _
        rw [← map_add, map_add u]; congr 1; abel) }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨g, x⟩ h
    have h1 : e ((x : F) - u g) = 0 := congrArg Subtype.val h
    have h2 : (x : F) = u g := by rw [← sub_eq_zero]; exact e.map_eq_zero_iff.1 h1
    have h3 : b g = 0 := by rw [← hu, ← h2]; exact x.2.2
    have h4 : (g : G) = 0 := hK _ h3 g.2
    refine Prod.ext (Subtype.ext h4) (Subtype.ext ?_)
    rw [h2, h4, map_zero]; rfl
  have : IsNoetherian ℤ G := isNoetherian_of_isNoetherianRing_of_finite ℤ G
  have hs := IsNoetherian.subsingleton_of_prod_injective f hf
  intro k hk hk'
  have := Subsingleton.elim (⟨k, hk', hk⟩ : A) 0
  exact congrArg Subtype.val this

/-- **Everything before the order**: `V ⊕ U^k ≅ U ⊕ U^k` in the arrow category. -/
theorem stable_of_ideal (s : ℕ) (eF : F ≃ₗ[ℤ[N]] (Fin s → ℤ[N])) (eG : G ≃ₗ[ℤ[N]] (Fin s → ℤ[N]))
    (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) (ha : Function.Surjective a) (hb : Function.Surjective b)
    [Module.Free ℤ L]
    (hJ : traceIdeal ℤ[N] (LinearMap.ker b) = ⊤ ∨
      ∃ (B : Subgroup N) (_ : B.Normal), (∃ σ : N ⧸ B →* N, ∀ q, (QuotientGroup.mk' B) (σ q) = q) ∧
        (∀ r : ℤ[N], piB B r = 0 → r ∈ traceIdeal ℤ[N] (LinearMap.ker b)) ∧
        (∀ k, b k = 0 → k ∈ invB B G → k = 0)) :
    ∃ k : ℕ, Nonempty ((Ar (prU a) × (Fin k → Ar (prU b))) ≃ₗ[OpS ℤ[N] L]
      (Ar (prU b) × (Fin k → Ar (prU b)))) := by
  classical
  have : Module.Projective ℤ[N] G := Module.Projective.of_equiv eG.symm
  have : Module.Projective ℤ[N] F := Module.Projective.of_equiv eF.symm
  obtain ⟨u, hu⟩ := Module.projective_lifting_property a b ha
  obtain ⟨v, hv⟩ := Module.projective_lifting_property b a hb
  have hu' : ∀ g, a (u g) = b g := fun g => LinearMap.congr_fun hu g
  have hv' : ∀ f, b (v f) = a f := fun f => LinearMap.congr_fun hv f
  rcases hJ with hJ | ⟨B, _, ⟨σ, hσ⟩, hI, hK⟩
  · refine stable_iso s a b u v hu' hv' eF eG (hext_ZN b hb) (LinearEquiv.refl _ _) ?_
    intro i j; rw [hJ]; trivial
  · let D : (Fin s → ℤ[N]) →ₗ[ℤ[N]] (Fin s → ℤ[N]) := eF.toLinearMap ∘ₗ u ∘ₗ eG.symm.toLinearMap
    let D' : (Fin s → ℤ[N]) →ₗ[ℤ[N]] (Fin s → ℤ[N]) := eG.toLinearMap ∘ₗ v ∘ₗ eF.symm.toLinearMap
    have : Module.Finite ℤ G := by
      have : Module.Finite ℤ ℤ[N] := inferInstance
      exact Module.Finite.equiv (eG.symm.toAddEquiv.toIntLinearEquiv)
    have hK' := inv_ker B a b u hu' (eF.trans eG.symm) hK
    have fixG : ∀ g ∈ invB B G, v (u g) = g := by
      intro g hg
      rw [← sub_eq_zero]
      exact hK _ (by rw [map_sub, hv', hu', sub_self])
        (Submodule.sub_mem _ (map_invB v (map_invB u hg)) hg)
    have fixF : ∀ f ∈ invB B F, u (v f) = f := by
      intro g hg
      rw [← sub_eq_zero]
      exact hK' _ (by rw [map_sub, hu', hv', sub_self])
        (Submodule.sub_mem _ (map_invB u (map_invB v hg)) hg)
    have ent : ∀ E : (Fin s → ℤ[N]) →ₗ[ℤ[N]] (Fin s → ℤ[N]), (∀ x ∈ invB B (Fin s → ℤ[N]), E x = x) →
        (LinearMap.toMatrixRight' E).map (piB B) = 1 := by
      intro E hE
      ext1 i j
      have h1 := hE _ (nu_smul_mem B _ (Pi.single i 1 : Fin s → ℤ[N]))
      rw [map_smul] at h1
      have h2 := congrFun h1 j
      have h3 : nu B * (E (Pi.single i 1) j - (Pi.single i 1 : Fin s → ℤ[N]) j) = 0 := by
        rw [mul_sub, sub_eq_zero]; exact h2
      have h4 := piB_of_nu B _ h3
      rw [map_sub, sub_eq_zero] at h4
      change piB B (E (Pi.single i 1) j) = _
      rw [h4, Matrix.one_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have h1 : ((LinearMap.toMatrixRight' D) * (LinearMap.toMatrixRight' D')).map (piB B) = 1 := by
      rw [← LinearMap.toMatrixRight'_comp]
      refine ent _ fun x hx => ?_
      change eG (v (eF.symm (eF (u (eG.symm x))))) = x
      rw [eF.symm_apply_apply, fixG (eG.symm x) (map_invB eG.symm.toLinearMap hx), eG.apply_symm_apply]
    have h2 : ((LinearMap.toMatrixRight' D') * (LinearMap.toMatrixRight' D)).map (piB B) = 1 := by
      rw [← LinearMap.toMatrixRight'_comp]
      refine ent _ fun x hx => ?_
      change eF (u (eG.symm (eG (v (eF.symm x))))) = x
      rw [eG.symm_apply_apply, fixF (eF.symm x) (map_invB eF.symm.toLinearMap hx), eF.apply_symm_apply]
    let sg : ℤ[N ⧸ B] →+* ℤ[N] := MonoidAlgebra.mapDomainRingHom ℤ σ
    have hsg : ∀ x, piB B (sg x) = x := by
      intro x
      have : ((piB B).comp sg) = RingHom.id _ := by
        refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun q => ?_)
        · simp [sg, piB]
        · have := hσ q
          simp only [QuotientGroup.mk'_apply] at this
          simp [sg, piB, this]
      exact RingHom.congr_fun this x
    let Q : Matrix (Fin s) (Fin s) ℤ[N] := -(((LinearMap.toMatrixRight' D').map (piB B)).map sg)
    let Q' : Matrix (Fin s) (Fin s) ℤ[N] := -(((LinearMap.toMatrixRight' D).map (piB B)).map sg)
    have q1 : Q * Q' = 1 := by
      simp only [Q, Q', neg_mul_neg]
      rw [← Matrix.map_mul, ← Matrix.map_mul, h2]; simp
    have q2 : Q' * Q = 1 := by
      simp only [Q, Q', neg_mul_neg]
      rw [← Matrix.map_mul, ← Matrix.map_mul, h1]; simp
    let q : (Fin s → ℤ[N]) ≃ₗ[ℤ[N]] (Fin s → ℤ[N]) :=
      LinearEquiv.ofLinearMap (Matrix.toLinearMapRight' Q) (Matrix.toLinearMapRight' Q')
        (by rw [← Matrix.toLinearMapRight'_mul, q2, Matrix.toLinearMapRight'_one])
        (by rw [← Matrix.toLinearMapRight'_mul, q1, Matrix.toLinearMapRight'_one])
    refine stable_iso s a b u v hu' hv' eF eG (hext_ZN b hb) q ?_
    intro i j
    apply hI
    have h3 : (1 + LinearMap.toMatrixRight' D * Q).map (piB B) = 0 := by
      rw [Matrix.map_add _ (map_add _), Matrix.map_mul]
      have : Q.map (piB B) = -((LinearMap.toMatrixRight' D').map (piB B)) := by
        ext1 i j
        simp [Q, hsg]
      rw [this, mul_neg, ← Matrix.map_mul, h1]; simp
    have h4 := congrFun (congrFun h3 i) j
    have h5 : (1 + LinearMap.toMatrixRight' D * Q) i j
        = ((Pi.single i 1 : Fin s → ℤ[N]) + q (eF (u (eG.symm (Pi.single i 1))))) j := by
      rw [Matrix.add_apply, Pi.add_apply]
      congr 1
      · rw [Matrix.one_apply, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
    rw [← h5]; exact h4

end ZN

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset TensorProduct

open scoped MonoidAlgebra Quaternion

namespace N3CANC

universe u

section Rep

variable {N : Type*} [Group N] (K : Type*) [AddCommGroup K] [Module ℤ[N] K]

noncomputable def latRep : N →* Module.End ℤ K where
  toFun n := (DistribSMul.toAddMonoidHom K (MonoidAlgebra.single n (1 : ℤ) : ℤ[N])).toIntLinearMap
  map_one' := LinearMap.ext fun x => one_smul ℤ[N] x
  map_mul' n m := LinearMap.ext fun x => by
    change (MonoidAlgebra.single (n * m) (1 : ℤ) : ℤ[N]) • x
      = (MonoidAlgebra.single n (1 : ℤ) : ℤ[N]) • (MonoidAlgebra.single m (1 : ℤ) : ℤ[N]) • x
    rw [smul_smul, MonoidAlgebra.single_mul_single, mul_one]

/-- the representation on `k ⊗ K` -/
noncomputable def extRep (k : Type*) [Field k] (N : Type*) [Group N] (K : Type*) [AddCommGroup K]
    [Module ℤ[N] K] : Representation k N (k ⊗[ℤ] K) :=
  (Module.End.baseChangeHom ℤ k K).toMonoidHom.comp (latRep K)

variable (k : Type*) [Field k]

variable {K} in
/-- a `ℤ[N]`-linear map as an additive map -/
noncomputable def toZ {K' : Type*} [AddCommGroup K'] [Module ℤ[N] K'] (x : K →ₗ[ℤ[N]] K') : K →ₗ[ℤ] K' :=
  x.toAddMonoidHom.toIntLinearMap

theorem toZ_comm (x : Module.End ℤ[N] K) (n : N) : latRep K n * toZ x = toZ x * latRep K n :=
  LinearMap.ext fun y => (map_smul x _ y).symm

theorem mem_ct {G M : Type*} [Monoid G] [AddCommMonoid M] [Module k M] (ρ : Representation k G M)
    (X : Module.End k M) : X ∈ commutant ρ ↔ ∀ n, ρ n * X = X * ρ n := by
  constructor
  · intro h n; exact (Subalgebra.mem_centralizer_iff k).1 h _ ⟨n, rfl⟩
  · intro h; refine (Subalgebra.mem_centralizer_iff k).2 ?_; rintro _ ⟨n, rfl⟩; exact h n

theorem jk_mem (x : Module.End ℤ[N] K) : (toZ x).baseChange k ∈ commutant (extRep k N K) := by
  refine (mem_ct k _ _).2 fun n => ?_
  have h1 : (latRep K n * toZ x).baseChange k = (toZ x * latRep K n).baseChange k :=
    congrArg _ (toZ_comm K x n)
  exact (LinearMap.baseChange_mul (A := k) (latRep K n) (toZ x)).symm.trans
    (h1.trans (LinearMap.baseChange_mul (A := k) (toZ x) (latRep K n)))

/-- `End_{ℤN}(K) → End_{kN}(k ⊗ K)` -/
noncomputable def jk (N : Type*) [Group N] (K : Type*) [AddCommGroup K] [Module ℤ[N] K] :
    Module.End ℤ[N] K →+* commutant (extRep k N K) where
  toFun x := ⟨(toZ x).baseChange k, jk_mem K k x⟩
  map_one' := Subtype.ext (map_one (Module.End.baseChangeHom ℤ k K))
  map_mul' x y := Subtype.ext (LinearMap.baseChange_mul (A := k) (toZ x) (toZ y))
  map_zero' := Subtype.ext (LinearMap.baseChange_zero)
  map_add' x y := Subtype.ext (LinearMap.baseChange_add (A := k) (toZ x) (toZ y))

variable [Fintype N] [CharZero k] [Module.Finite ℤ K] [Module.Free ℤ K]

theorem isBC : IsBaseChange k (LinearMap.baseChangeHom ℤ k K K) := by
  have : Module.Flat ℤ k := inferInstance
  have : Module.FinitePresentation ℤ K := Module.finitePresentation_of_finite ℤ K
  exact Module.FinitePresentation.isBaseChange_map ℤ K K k

/-- averaging -/
noncomputable def av : Module.End k (k ⊗[ℤ] K) →ₗ[k] Module.End k (k ⊗[ℤ] K) where
  toFun X := ∑ n : N, extRep k N K n * X * extRep k N K n⁻¹
  map_add' X Y := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.smul_sum]

/-- averaging over the lattice -/
noncomputable def avZ (y : Module.End ℤ K) : Module.End ℤ[N] K :=
  MonoidAlgebra.equivariantOfLinearOfComm (∑ n : N, latRep K n * y * latRep K n⁻¹) (by
    intro m x
    change (∑ n : N, latRep K n * y * latRep K n⁻¹) (latRep K m x)
      = latRep K m ((∑ n : N, latRep K n * y * latRep K n⁻¹) x)
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft m⁻¹) _ _ fun n => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, map_mul]
    have h2 : latRep K m * (latRep K m⁻¹ * latRep K n * y * (latRep K n⁻¹ * latRep K m))
        = (latRep K m * latRep K m⁻¹) * (latRep K n * y * latRep K n⁻¹ * latRep K m) := by
      simp only [mul_assoc]
    rw [h2, ← map_mul, mul_inv_cancel, map_one, one_mul])

theorem span_ct (X : commutant (extRep k N K)) : X ∈ Submodule.span k (Set.range (jk k N K)) := by
  have h1 : ∀ Y : Module.End k (k ⊗[ℤ] K), av (N := N) K k Y ∈
      (Submodule.span k (Set.range (jk k N K))).map (commutant (extRep k N K)).val.toLinearMap := by
    intro Y
    induction Y using (isBC K k).inductionOn with
    | tmul y =>
      refine ⟨jk k N K (avZ (N := N) K y), Submodule.subset_span ⟨_, rfl⟩, ?_⟩
      change (toZ (avZ (N := N) K y)).baseChange k = ∑ n : N, _
      have : toZ (avZ (N := N) K y) = ∑ n : N, latRep K n * y * latRep K n⁻¹ := rfl
      rw [this]
      have h := map_sum (Module.End.baseChangeHom ℤ k K) (fun n : N => latRep K n * y * latRep K n⁻¹) univ
      refine h.trans (Finset.sum_congr rfl fun n _ => ?_)
      rw [map_mul, map_mul]; rfl
    | smul c Y h => rw [map_smul]; exact Submodule.smul_mem _ _ h
    | add Y Z h h' => rw [map_add]; exact Submodule.add_mem _ h h'
  have h2 : av (N := N) K k X.1 = (Fintype.card N : k) • X.1 := by
    change ∑ n : N, _ = _
    rw [Finset.sum_congr rfl (g := fun _ => X.1), Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    intro n _
    have := (mem_ct k _ _).1 X.2 n
    rw [this, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  obtain ⟨Y, hY, hY'⟩ := h1 X.1
  rw [h2] at hY'
  have h3 : Y = (Fintype.card N : k) • X := Subtype.ext hY'
  have h4 : X = (Fintype.card N : k)⁻¹ • Y := by
    rw [h3, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  rw [h4]; exact Submodule.smul_mem _ _ hY

/-- a ring map as a map of `ℤ`-algebras, for any `ℤ`-algebra structures -/
def zAlg {A B : Type*} [Semiring A] [Semiring B] [Algebra ℤ A] [Algebra ℤ B] (h : A →+* B) : A →ₐ[ℤ] B :=
  { h with
    commutes' := fun n =>
      RingHom.congr_fun (RingHom.ext_int (h.comp (algebraMap ℤ A)) (algebraMap ℤ B)) n }

/-- the comparison `k ⊗ End_{ℤN}(K) → End_{kN}(k ⊗ K)` -/
noncomputable def cmp : k ⊗[ℤ] Module.End ℤ[N] K →ₐ[k] commutant (extRep k N K) :=
  Algebra.TensorProduct.lift (Algebra.ofId k _) (zAlg (jk k N K))
    (fun c x => Algebra.commutes c _)

theorem cmp_tmul (c : k) (x : Module.End ℤ[N] K) : cmp K k (c ⊗ₜ x) = c • jk k N K x := by
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [Algebra.smul_def]; rfl

theorem cmp_bij : Function.Bijective (cmp (N := N) K k) := by
  constructor
  · let ι : Module.End ℤ[N] K →ₗ[ℤ] Module.End ℤ K := AddMonoidHom.toIntLinearMap
      { toFun := toZ, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hι : Function.Injective ι := fun x y h => LinearMap.ext fun z => LinearMap.congr_fun h z
    have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := k) ι hι
    have h2 : ∀ z, (cmp (N := N) K k z).1 = (isBC K k).equiv (ι.lTensor k z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c x => rw [cmp_tmul, LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul]; rfl
      | add x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; rfl
    intro x y h
    apply h1
    apply (isBC K k).equiv.injective
    rw [← h2, ← h2, h]
  · intro X
    have := span_ct (N := N) K k X
    induction this using Submodule.span_induction with
    | mem X h => obtain ⟨x, rfl⟩ := h; exact ⟨1 ⊗ₜ x, by rw [cmp_tmul, one_smul]⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
    | smul c x _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨c • a, map_smul _ _ _⟩

/-- a ring map on the integral endomorphisms extends to the scalar extension -/
theorem lift_ct {H : Type*} [Ring H] [Algebra k H] (h : Module.End ℤ[N] K →+* H) :
    ∃ h' : commutant (extRep k N K) →ₐ[k] H, ∀ x, h' (jk k N K x) = h x := by
  let e := AlgEquiv.ofBijective (cmp (N := N) K k) (cmp_bij K k)
  let l : k ⊗[ℤ] Module.End ℤ[N] K →ₐ[k] H := Algebra.TensorProduct.lift (Algebra.ofId k _) (zAlg h)
    (fun c x => Algebra.commutes c _)
  refine ⟨l.comp e.symm.toAlgHom, fun x => ?_⟩
  have : e.symm (jk k N K x) = 1 ⊗ₜ x := by
    rw [AlgEquiv.symm_apply_eq]
    exact (by rw [cmp_tmul, one_smul] : cmp K k (1 ⊗ₜ x) = jk k N K x).symm
  change l (e.symm (jk k N K x)) = h x
  rw [this]
  refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
  rw [map_one, one_mul]; rfl

theorem ct_semisimple : IsSemisimpleRing (commutant (extRep k N K)) := by
  let ρ := extRep k N K
  have : IsScalarTower k (MonoidAlgebra k N) ρ.asModule := ⟨fun c r x => by
    change ρ.asAlgebraHom (c • r) x = c • ρ.asAlgebraHom r x
    rw [map_smul]; rfl⟩
  let Φ : Module.End (MonoidAlgebra k N) ρ.asModule →+* commutant ρ :=
    { toFun := fun f => ⟨f.restrictScalars k, by
        refine (mem_ct k ρ _).2 fun n => ?_
        refine LinearMap.ext fun (y : ρ.asModule) => ?_
        have := map_smul f (MonoidAlgebra.single n (1 : k)) y
        have e : ∀ z : ρ.asModule, (MonoidAlgebra.single n (1 : k)) • z = ρ n z := by
          intro z
          change ρ.asAlgebraHom (MonoidAlgebra.single n 1) z = _
          rw [Representation.asAlgebraHom_single_one]
        rw [e, e] at this
        exact this.symm⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro f g h
      exact LinearMap.ext fun x => LinearMap.congr_fun (congrArg Subtype.val h) x
    · intro X
      let X' : ρ.asModule →ₗ[k] ρ.asModule := X.1
      refine ⟨MonoidAlgebra.equivariantOfLinearOfComm X' ?_, ?_⟩
      · intro n y
        have e : ∀ z : ρ.asModule, (MonoidAlgebra.single n (1 : k)) • z = ρ n z := by
          intro z
          change ρ.asAlgebraHom (MonoidAlgebra.single n 1) z = _
          rw [Representation.asAlgebraHom_single_one]
        rw [e, e]
        exact (LinearMap.congr_fun ((mem_ct k _ _).1 X.2 n) y).symm
      · exact Subtype.ext (LinearMap.ext fun y => rfl)
  have : Module.Finite (MonoidAlgebra k N) ρ.asModule := Module.Finite.of_restrictScalars_finite k _ _
  have : IsSemisimpleRing (MonoidAlgebra k N) := inferInstance
  have : IsSemisimpleRing (Module.End (MonoidAlgebra k N) ρ.asModule) := IsSemisimpleRing.moduleEnd _ _
  exact (RingEquiv.ofBijective Φ hΦ).isSemisimpleRing

end Rep

/-- a surjection from a semisimple algebra onto a simple one splits off a direct factor -/
theorem direct_factor {k C H : Type*} [Field k] [Ring C] [Algebra k C] [IsSemisimpleRing C]
    [Ring H] [Algebra k H] (h : C →ₐ[k] H) (hs : Function.Surjective h) :
    ∃ (I : Ideal C) (_ : I.IsTwoSided), Nonempty (C ≃ₐ[k] H × (C ⧸ I)) := by
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker h)
  have hee : e * e = e := he
  have h0 : h e = 0 := by
    have : e ∈ RingHom.ker h := by rw [hI]; exact Ideal.subset_span rfl
    exact this
  have r1 : ∀ x, h x = 0 → x * e = x := by
    intro x hx
    have : x ∈ Ideal.span {e} := by rw [← hI]; exact hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 this
    rw [mul_assoc, hee]
  have r2 : ∀ x, h x = 0 → e * x = x := by
    intro x hx
    obtain ⟨g, hg, hJ⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {x - e * x})
    have h1 : ∀ c, (x - e * x) * c * (x - e * x) = 0 := by
      intro c
      have : x * c * e = x * c := r1 _ (by rw [map_mul, hx, zero_mul])
      have h2 : (x - e * x) * c * (x - e * x) = (x * c - x * c * e) * x - e * ((x * c - x * c * e) * x) := by
        noncomm_ring
      rw [h2, this, sub_self]; simp
    have h2 : g ∈ Ideal.span {x - e * x} := by rw [hJ]; exact Ideal.subset_span rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
    have h3 : g = 0 := by
      have : g * g = g := hg
      rw [← this, ← hc]
      rw [show c * (x - e * x) * (c * (x - e * x)) = c * ((x - e * x) * c * (x - e * x)) by noncomm_ring, h1,
        mul_zero]
    have h4 : x - e * x ∈ Ideal.span {g} := by rw [← hJ]; exact Ideal.subset_span rfl
    rw [h3, Ideal.span_singleton_zero] at h4
    exact (sub_eq_zero.1 h4).symm
  have cen : ∀ x, x * e = e * x := by
    intro x
    rw [← r2 (x * e) (by rw [map_mul, h0, mul_zero]), ← mul_assoc, r1 (e * x) (by rw [map_mul, h0, zero_mul])]
  let I : Ideal C :=
    { carrier := {x | x * e = 0}
      zero_mem' := zero_mul e
      add_mem' := fun {x y} hx hy => by
        change (x + y) * e = 0; rw [add_mul, show x * e = 0 from hx, show y * e = 0 from hy, add_zero]
      smul_mem' := fun c x hx => by
        change c * x * e = 0; rw [mul_assoc, show x * e = 0 from hx, mul_zero] }
  have hT : I.IsTwoSided := ⟨fun {x} c hx => by
    change x * c * e = 0; rw [mul_assoc, cen, ← mul_assoc, show x * e = 0 from hx, zero_mul]⟩
  refine ⟨I, hT, ⟨AlgEquiv.ofBijective (h.prod (Ideal.Quotient.mkₐ k I)) ⟨?_, ?_⟩⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : h x = 0 := congrArg Prod.fst hx
    have h2 : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Prod.snd hx)
    rw [← r1 x h1]; exact h2
  · rintro ⟨q, y⟩
    obtain ⟨x, rfl⟩ := hs q
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x * (1 - e) + y * e, Prod.ext ?_ ?_⟩
    · change h _ = h x
      simp [h0]
    · change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I y
      rw [Ideal.Quotient.eq]
      change (x * (1 - e) + y * e - y) * e = 0
      have : (x * (1 - e) + y * e - y) * e = x * (e - e * e) + y * (e * e - e) := by noncomm_ring
      rw [this, hee]; simp

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset TensorProduct

open scoped MonoidAlgebra Quaternion

namespace N3CANC

universe u

def SFC (O : Type u) [Ring O] : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module O X] [Module.Finite O X] (m n : ℕ),
    Nonempty ((X × (Fin m → O)) ≃ₗ[O] (Fin (m + n) → O)) → Nonempty (X ≃ₗ[O] (Fin n → O))

/-- **Totally definite quaternion algebra** over `ℚ`: `B` is simple, and each embedding `φ` in `ℂ` of
the centre is real with `ℝ ⊗ B ≅ ℍ` over it. -/
def IsTotallyDefiniteQuaternion (B : Type u) [Ring B] [Algebra ℚ B] : Prop :=
  IsSimpleRing B ∧ ∀ φ : Subring.center B →+* ℂ, ∃ ψ : Subring.center B →+* ℝ,
    (∀ c, φ c = (ψ c : ℂ)) ∧
      (letI := ψ.toAlgebra; Nonempty (ℝ ⊗[Subring.center B] B ≃ₐ[ℝ] ℍ[ℝ]))

/-- **The Eichler condition**: no direct factor of `A` is a totally definite quaternion algebra. -/
def Eichler (A : Type u) [Ring A] [Algebra ℚ A] : Prop :=
  ∀ (B A' : Type u) [Ring B] [Algebra ℚ B] [Ring A'] [Algebra ℚ A'],
    Nonempty (A ≃ₐ[ℚ] B × A') → ¬ IsTotallyDefiniteQuaternion B

/-- **Named hypothesis: Jacobinski's theorem** over `ℤ ⊂ ℚ`, in the form that the proof uses. -/
def JacobinskiSFC : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] [IsSemisimpleRing A], Eichler A →
    ∀ (O : Type u) [Ring O] [Module.Finite ℤ O] (i : O →+* A), Function.Injective i →
      Submodule.span ℚ (Set.range i) = ⊤ → SFC O

section Eich

variable {N : Type u} [Group N] [Fintype N] (K : Type u) [AddCommGroup K] [Module ℤ[N] K]
  [Module.Finite ℤ K] [Module.Free ℤ K]

theorem exists_toC (C : Type u) [CommRing C] [Nontrivial C] [Algebra ℚ C] [FiniteDimensional ℚ C] :
    Nonempty (C →+* ℂ) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal C
  let _ : Field (C ⧸ M) := Ideal.Quotient.field M
  have : FiniteDimensional ℚ (C ⧸ M) := inferInstance
  have : Algebra.IsAlgebraic ℚ (C ⧸ M) := inferInstance
  exact ⟨((IsAlgClosed.lift : (C ⧸ M) →ₐ[ℚ] ℂ).toRingHom).comp (Ideal.Quotient.mk M)⟩

/-- A totally definite quaternion factor gives a ring map to `ℍ` with real span `ℍ`. -/
theorem exists_quat {A : Type u} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] (h : ¬ Eichler A) :
    ∃ f : A →+* ℍ[ℝ], ∀ q, q ∈ Submodule.span ℝ (Set.range f) := by
  unfold Eichler at h
  push Not at h
  obtain ⟨B, A', _, _, _, _, ⟨Ψ⟩, hB, h⟩ := h
  have : FiniteDimensional ℚ (B × A') := Ψ.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ B := Module.Finite.of_surjective (LinearMap.fst ℚ B A') Prod.fst_surjective
  obtain ⟨φ0⟩ := exists_toC (Subalgebra.center ℚ B)
  let cc : Subring.center B →+* Subalgebra.center ℚ B :=
    { toFun := fun x => ⟨x.1, Subalgebra.mem_center_iff.2 fun y => Subring.mem_center_iff.1 x.2 y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ := φ0.comp cc
  obtain ⟨ψ, -, hθ⟩ := h φ
  let _ := ψ.toAlgebra
  obtain ⟨θ⟩ := hθ
  let ir : B →+* ℝ ⊗[Subring.center B] B :=
    (Algebra.TensorProduct.includeRight : B →ₐ[Subring.center B] ℝ ⊗[Subring.center B] B).toRingHom
  let f : A →+* ℍ[ℝ] := (θ.toRingEquiv.toRingHom.comp ir).comp ((RingHom.fst B A').comp Ψ.toRingEquiv.toRingHom)
  have hf : ∀ b : B, θ (1 ⊗ₜ b) = f (Ψ.symm (b, 0)) := by
    intro b
    change _ = θ (1 ⊗ₜ (Ψ (Ψ.symm (b, 0))).1)
    rw [Ψ.apply_symm_apply]
  refine ⟨f, fun q => ?_⟩
  obtain ⟨z, rfl⟩ := θ.surjective q
  induction z using TensorProduct.inductionOn with
  | tmul c b =>
    have : (c ⊗ₜ b : ℝ ⊗[Subring.center B] B) = c • (1 ⊗ₜ b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- A ring map `C × ℚ → ℍ` with real span `ℍ` kills the factor `ℚ`. -/
theorem quat_drop {C E : Type*} [Ring C] [Algebra ℚ C] [Ring E] (f : C × ℚ →+* ℍ[ℝ])
    (hf : ∀ q, q ∈ Submodule.span ℝ (Set.range f)) (j : E →+* C)
    (hj : ∀ y, y ∈ Submodule.span ℚ (Set.range j)) :
    ∃ g : E →+* ℍ[ℝ], ∀ W : Submodule ℝ ℍ[ℝ], (∀ x, g x ∈ W) → W = ⊤ := by
  have hsum : f (1, 0) + f (0, 1) = 1 := by rw [← map_add, ← map_one f]; congr 1; simp
  have hp : f (0, 1) = 0 := by
    have h1 : f (0, 1) * f (0, 1) = f (0, 1) := by rw [← map_mul]; congr 1; simp
    have h2 : f (0, 1) * (f (0, 1) - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exfalso
      have h4 : f (0, 1) = 1 := sub_eq_zero.1 h3
      have h5 : f (1, 0) = 0 := by rw [h4] at hsum; simpa using hsum
      have h6 : ∀ a, (f a).imI = 0 := by
        rintro ⟨x, c⟩
        have e : ((x, c) : C × ℚ) = (x, 0) * (1, 0) + c • (0, 1) := by simp
        rw [e, map_add, map_mul, h5, mul_zero, zero_add, map_rat_smul, h4]
        simp
      let l : ℍ[ℝ] →ₗ[ℝ] ℝ := { toFun := fun q => q.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have h7 : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker l := by
        rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact h6 a
      have h8 : l ⟨0, 1, 0, 0⟩ = 0 := h7 (hf _)
      exact one_ne_zero (h8 : (1 : ℝ) = 0)
  have hp1 : f (1, 0) = 1 := by rwa [hp, add_zero] at hsum
  let g : E →+* ℍ[ℝ] :=
    { toFun := fun x => f (j x, 0)
      map_one' := by rw [map_one]; exact hp1
      map_mul' := fun x y => by rw [← map_mul f, map_mul]; congr 1; simp
      map_zero' := by rw [map_zero]; exact map_zero f
      map_add' := fun x y => by rw [← map_add f, map_add]; congr 1; simp }
  refine ⟨g, fun W hW => ?_⟩
  have h1 : ∀ y : C, f (y, 0) ∈ W := by
    intro y
    have := hj y
    induction this using Submodule.span_induction with
    | mem X h => obtain ⟨x, rfl⟩ := h; exact hW x
    | zero => exact (map_zero f : f (0, 0) = 0) ▸ Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : ((x + y, 0) : C × ℚ) = (x, 0) + (y, 0) := by simp
      rw [this, map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have : ((c • x, 0) : C × ℚ) = c • (x, 0) := by simp
      rw [this, map_rat_smul]
      have h2 : c • f (x, 0) = (c : ℝ) • f (x, 0) := by rw [Rat.cast_smul_eq_qsmul]
      rw [h2]; exact Submodule.smul_mem _ _ hx
  have h2 : Submodule.span ℝ (Set.range f) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, c⟩, rfl⟩
    have e : ((x, c) : C × ℚ) = (x, 0) + c • (0, 1) := by simp
    rw [e, map_add, map_rat_smul, hp, smul_zero, add_zero]
    exact h1 x
  exact top_unique fun q _ => h2 (hf q)

/-- **The Eichler condition from the real hypothesis.** -/
theorem eichler_of_real
    (hR : ∀ (B : Type u) [Ring B] [Algebra ℝ B], IsEmpty (commutant (extRep ℝ N K) ≃ₐ[ℝ] ℍ[ℝ] × B)) :
    Eichler (commutant (extRep ℚ N K) × ℚ) := by
  by_contra hE
  obtain ⟨f, hf⟩ := exists_quat hE
  obtain ⟨g, hg⟩ := quat_drop f hf (jk ℚ N K) (span_ct (N := N) K ℚ)
  obtain ⟨g', hg'⟩ := lift_ct (N := N) K ℝ g
  have hs : Function.Surjective g' := by
    have h := hg (LinearMap.range g'.toLinearMap) (fun x => ⟨jk ℝ N K x, hg' x⟩)
    exact fun q => (h ▸ Submodule.mem_top : q ∈ LinearMap.range g'.toLinearMap)
  have := ct_semisimple (N := N) K ℝ
  obtain ⟨I, _, ⟨e⟩⟩ := @direct_factor ℝ (commutant (extRep ℝ N K)) ℍ[ℝ] _ _ _ this _ _ g' hs
  exact (hR _).false e

end Eich

section Cancel

variable {N : Type u} [Group N] [Fintype N] {F G L : Type u} [AddCommGroup F] [AddCommGroup G]
  [AddCommGroup L] [Module ℤ[N] F] [Module ℤ[N] G] [Module ℤ[N] L] [Module.Free ℤ L]

theorem sep {x y : L} (h : ∀ l : L →+ ℤ, l x = l y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℤ]
  intro l
  have := h l.toAddMonoidHom
  rw [map_sub, sub_eq_zero]; exact this

theorem target_int {F' : Type u} [AddCommGroup F'] [Module ℤ[N] F'] {a : F' →ₗ[ℤ[N]] L} {b : G →ₗ[ℤ[N]] L}
    (f : Ar (prU a) →ₗ[OpS ℤ[N] L] Ar (prU b)) (x : F') : b (fstH f x) = sndH f 1 • a x := by
  apply sep
  intro l
  have h := ar_compat f l x
  rw [prU_apply, prU_apply] at h
  rw [← h, map_zsmul]
  have : (l (a x)) = (l (a x)) • (1 : ℤ) := by simp
  rw [this, map_zsmul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

variable (b : G →ₗ[ℤ[N]] L)

/-- restriction to the kernel -/
noncomputable def resK (f : Module.End (OpS ℤ[N] L) (Ar (prU b))) : Module.End ℤ[N] (LinearMap.ker b) :=
  (fstH f).restrict (fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢; rw [target_int, hx, smul_zero])

theorem sndH_add (f g : Module.End (OpS ℤ[N] L) (Ar (prU b))) (x : ℤ) :
    sndH (f + g) x = sndH f x + sndH g x := rfl

/-- the map of `End(U)` to `End_{ℚN}(ℚ ⊗ K) × ℚ` -/
noncomputable def ordMap : Module.End (OpS ℤ[N] L) (Ar (prU b)) →+*
    commutant (extRep ℚ N (LinearMap.ker b)) × ℚ where
  toFun f := (jk ℚ N _ (resK b f), (sndH f 1 : ℚ))
  map_one' := by
    refine Prod.ext ?_ ?_
    · have : resK b 1 = 1 := LinearMap.ext fun x => rfl
      change jk ℚ N _ (resK b 1) = 1
      rw [this, map_one]
    · change (((1 : ℤ)) : ℚ) = 1; simp
  map_zero' := by
    refine Prod.ext ?_ ?_
    · have : resK b 0 = 0 := LinearMap.ext fun x => rfl
      change jk ℚ N _ (resK b 0) = 0
      rw [this, map_zero]
    · change (((0 : ℤ)) : ℚ) = 0; simp
  map_mul' f g := by
    refine Prod.ext ?_ ?_
    · have : resK b (f * g) = resK b f * resK b g :=
        LinearMap.ext fun x => Subtype.ext (fstH_comp f g _)
      change jk ℚ N _ (resK b (f * g)) = jk ℚ N _ (resK b f) * jk ℚ N _ (resK b g)
      rw [this, map_mul]
    · change ((sndH (f * g) 1 : ℤ) : ℚ) = (sndH f 1 : ℚ) * (sndH g 1 : ℚ)
      have h1 : sndH (f * g) 1 = sndH f (sndH g 1) := sndH_comp f g 1
      have h2 : ∀ n : ℤ, sndH f n = n * sndH f 1 := by
        intro n
        have := map_zsmul (sndH f) n 1
        rwa [smul_eq_mul, smul_eq_mul, mul_one] at this
      rw [h1, h2]; push_cast; ring
  map_add' f g := by
    refine Prod.ext ?_ ?_
    · have : resK b (f + g) = resK b f + resK b g := LinearMap.ext fun x => Subtype.ext rfl
      change jk ℚ N _ (resK b (f + g)) = jk ℚ N _ (resK b f) + jk ℚ N _ (resK b g)
      rw [this]; exact (jk ℚ N _).map_add' _ _
    · change ((sndH (f + g) 1 : ℤ) : ℚ) = (sndH f 1 : ℚ) + (sndH g 1 : ℚ)
      rw [sndH_add]; push_cast; ring

theorem jk_inj (K : Type u) [AddCommGroup K] [Module ℤ[N] K] [Module.Free ℤ K] {x : Module.End ℤ[N] K}
    (h : jk ℚ N K x = 0) : x = 0 := by
  have h1 : (toZ x).baseChange ℚ = 0 := congrArg Subtype.val h
  have h2 : toZ x = 0 := by
    apply LinearMap.baseChangeHom_injective ℤ K ℚ
    rw [map_zero]; exact h1
  exact LinearMap.ext fun y => LinearMap.congr_fun h2 y

theorem ordMap_ker [Module.Free ℤ (LinearMap.ker b)] {f : Module.End (OpS ℤ[N] L) (Ar (prU b))}
    (h : f ∈ RingHom.ker (ordMap b)) :
    sndH f 1 = 0 ∧ ∀ x, b x = 0 → fstH f x = 0 := by
  have h1 : jk ℚ N _ (resK b f) = 0 := congrArg Prod.fst h
  have h2 : ((sndH f 1 : ℤ) : ℚ) = 0 := congrArg Prod.snd h
  refine ⟨by exact_mod_cast h2, fun x hx => ?_⟩
  have h3 := LinearMap.congr_fun (jk_inj _ h1) ⟨x, hx⟩
  exact congrArg Subtype.val h3

theorem sndH_int (f : Module.End (OpS ℤ[N] L) (Ar (prU b))) (n : ℤ) : sndH f n = n * sndH f 1 := by
  have := map_zsmul (sndH f) n 1
  rwa [smul_eq_mul, smul_eq_mul, mul_one] at this

theorem ordMap_sq [Module.Free ℤ (LinearMap.ker b)] (f : Module.End (OpS ℤ[N] L) (Ar (prU b)))
    (hf : f ∈ RingHom.ker (ordMap b)) (g : Module.End (OpS ℤ[N] L) (Ar (prU b)))
    (hg : g ∈ RingHom.ker (ordMap b)) : f * g = 0 := by
  obtain ⟨f1, f2⟩ := ordMap_ker b hf
  obtain ⟨g1, g2⟩ := ordMap_ker b hg
  refine ar_ext (fun m => ?_) (fun n => ?_)
  · refine (fstH_comp f g m).trans ?_
    refine (f2 _ ?_).trans rfl
    rw [target_int, g1, zero_smul]
  · refine (sndH_comp f g n).trans ?_
    rw [sndH_int, f1, mul_zero]; rfl

/-- the image of `End(U)` spans the algebra -/
theorem ordMap_span (hb : Function.Surjective b) [Module.Finite ℤ (LinearMap.ker b)]
    [Module.Free ℤ (LinearMap.ker b)] : Submodule.span ℚ (Set.range (ordMap b)) = ⊤ := by
  classical
  obtain ⟨ret, hret⟩ := exists_zret b hb
  let W := Submodule.span ℚ (Set.range (ordMap b))
  have hc : (Fintype.card N : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : ∀ x : Module.End ℤ[N] (LinearMap.ker b),
      ((jk ℚ N _ x, 0) : commutant (extRep ℚ N (LinearMap.ker b)) × ℚ) ∈ W := by
    intro x
    let E : G →ₗ[ℤ[N]] LinearMap.ker b := ret.sumOfConjugatesEquivariant N
    have hE : ∀ y : LinearMap.ker b, E y = (Fintype.card N) • y := by
      intro y
      change ret.sumOfConjugatesEquivariant N (y : G) = _
      rw [LinearMap.sumOfConjugatesEquivariant_apply, Finset.sum_congr rfl (g := fun _ => y),
        Finset.sum_const, Finset.card_univ]
      intro g _
      exact LinearMap.conjugate_i ret (LinearMap.ker b).subtype hret g y
    let f : Module.End (OpS ℤ[N] L) (Ar (prU b)) :=
      mkAr _ _ ((LinearMap.ker b).subtype ∘ₗ x ∘ₗ E) 0 (fun l m => by
        change (0 : ℤ) = l (b (x (E m) : G))
        rw [(x (E m)).2, map_zero])
    have h2 : ordMap b f = (Fintype.card N : ℚ) • (jk ℚ N _ x, 0) := by
      refine Prod.ext ?_ ?_
      · have : resK b f = (Fintype.card N) • x := by
          refine LinearMap.ext fun y => Subtype.ext ?_
          change ((x (E y) : LinearMap.ker b) : G) = _
          rw [hE, map_nsmul]; rfl
        change jk ℚ N _ (resK b f) = (Fintype.card N : ℚ) • jk ℚ N _ x
        rw [this, Nat.cast_smul_eq_nsmul]
        exact map_nsmul (jk ℚ N (LinearMap.ker b)).toAddMonoidHom _ _
      · change (((0 : ℤ)) : ℚ) = (Fintype.card N : ℚ) * 0; simp
    have h3 : ((jk ℚ N _ x, 0) : commutant (extRep ℚ N (LinearMap.ker b)) × ℚ)
        = (Fintype.card N : ℚ)⁻¹ • ordMap b f := by
      rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h3]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)
  have h2 : ∀ y : commutant (extRep ℚ N (LinearMap.ker b)),
      ((y, 0) : commutant (extRep ℚ N (LinearMap.ker b)) × ℚ) ∈ W := by
    intro y
    have h := span_ct (N := N) (LinearMap.ker b) ℚ y
    have h3 : Submodule.span ℚ (Set.range (jk ℚ N (LinearMap.ker b))) ≤ W.comap (LinearMap.inl ℚ _ _) := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; exact h1 x
    exact h3 h
  refine top_unique fun z _ => ?_
  obtain ⟨y, c⟩ := z
  have h3 : ((1, 1) : commutant (extRep ℚ N (LinearMap.ker b)) × ℚ) ∈ W :=
    Submodule.subset_span ⟨1, map_one (ordMap b)⟩
  have h4 : ((y, c) : commutant (extRep ℚ N (LinearMap.ker b)) × ℚ) = (y - c • 1, 0) + c • (1, 1) := by
    refine Prod.ext ?_ ?_
    · exact Subtype.ext (sub_add_cancel y.1 (c • 1)).symm
    · change c = 0 + c * 1; ring
  rw [h4]; exact Submodule.add_mem _ (h2 _) (Submodule.smul_mem _ _ h3)

theorem end_finite [Module.Finite ℤ G] [Module.Free ℤ G] : Module.Finite ℤ (Module.End (OpS ℤ[N] L) (Ar (prU b))) := by
  let l : Module.End (OpS ℤ[N] L) (Ar (prU b)) →ₗ[ℤ] (G →ₗ[ℤ] G) × ℤ := AddMonoidHom.toIntLinearMap
    { toFun := fun f => (toZ (fstH f), sndH f 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hl : Function.Injective l := by
    intro f g h
    refine ar_ext (fun m => LinearMap.congr_fun (congrArg Prod.fst h) m) (fun n => ?_)
    rw [sndH_int b f, sndH_int b g]; congr 1; exact congrArg Prod.snd h
  exact Module.Finite.of_injective l hl

theorem SFC.rank_one {O : Type u} [Ring O] (h : SFC O) {X : Type u} [AddCommGroup X] [Module O X] (k : ℕ)
    (e : (X × (Fin k → O)) ≃ₗ[O] (O × (Fin k → O))) : Nonempty (X ≃ₗ[O] O) := by
  let e' : (X × (Fin k → O)) ≃ₗ[O] (Fin (k + 1) → O) := e.trans (Fin.consLinearEquiv O (fun _ : Fin (k + 1) => O))
  have : Module.Finite O (X × (Fin k → O)) := Module.Finite.equiv e'.symm
  have : Module.Finite O X := Module.Finite.of_surjective (LinearMap.fst O X (Fin k → O)) Prod.fst_surjective
  obtain ⟨g⟩ := h X k 1 ⟨e'⟩
  exact ⟨g.trans (LinearEquiv.funUnique (Fin 1) O O)⟩

/-- an isomorphism of the arrows gives an isomorphism over `L`; the sign is corrected -/
theorem fix_sign (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) (g : Ar (prU a) ≃ₗ[OpS ℤ[N] L] Ar (prU b)) :
    ∃ f : F ≃ₗ[ℤ[N]] G, ∀ x, b (f x) = a x := by
  have h1 : ∀ x, fstH g.symm.toLinearMap (fstH g.toLinearMap x) = x := by
    intro x
    rw [← fstH_comp]
    change (g.symm (g ⟨x, 0⟩)).1 = x
    rw [g.symm_apply_apply]
  have h2 : ∀ x, fstH g.toLinearMap (fstH g.symm.toLinearMap x) = x := by
    intro x
    rw [← fstH_comp]
    change (g (g.symm ⟨x, 0⟩)).1 = x
    rw [g.apply_symm_apply]
  have h3 : sndH g.symm.toLinearMap (sndH g.toLinearMap 1) = 1 := by
    rw [← sndH_comp]
    change (g.symm (g ⟨0, 1⟩)).2 = 1
    rw [g.symm_apply_apply]
  have h4 : sndH g.toLinearMap 1 * sndH g.symm.toLinearMap 1 = 1 := by
    have := map_zsmul (sndH g.symm.toLinearMap) (sndH g.toLinearMap 1) 1
    rw [smul_eq_mul, smul_eq_mul, mul_one, h3] at this
    exact this.symm
  have h5 : sndH g.toLinearMap 1 * sndH g.toLinearMap 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h | h <;> rw [h] <;> rfl
  let g0 : F ≃ₗ[ℤ[N]] G := LinearEquiv.ofLinearMap (fstH g.toLinearMap) (fstH g.symm.toLinearMap)
    (LinearMap.ext h2) (LinearMap.ext h1)
  have h6 : ∀ x, b (g0 x) = sndH g.toLinearMap 1 • a x := fun x => target_int g.toLinearMap x
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with h | h
  · exact ⟨g0, fun x => by rw [h6, h, one_smul]⟩
  · exact ⟨g0.trans (LinearEquiv.neg ℤ[N]), fun x => by
      change b (-(g0 x)) = a x
      rw [map_neg, h6, h, neg_smul, one_smul, neg_neg]⟩

/-- the quotient of `End(U)` has stably free cancellation -/
theorem order_SFC (hJac : JacobinskiSFC.{u}) (hb : Function.Surjective b)
    [Module.Finite ℤ G] [Module.Free ℤ G] [Module.Finite ℤ (LinearMap.ker b)] [Module.Free ℤ (LinearMap.ker b)]
    (hR : ∀ (B : Type u) [Ring B] [Algebra ℝ B],
      IsEmpty (commutant (extRep ℝ N (LinearMap.ker b)) ≃ₐ[ℝ] ℍ[ℝ] × B)) :
    SFC (Module.End (OpS ℤ[N] L) (Ar (prU b)) ⧸ RingHom.ker (ordMap b)) := by
  have hE := eichler_of_real (N := N) (LinearMap.ker b) hR
  have := ct_semisimple (N := N) (LinearMap.ker b) ℚ
  have := end_finite (N := N) b
  refine hJac (commutant (extRep ℚ N (LinearMap.ker b)) × ℚ) hE _ (RingHom.kerLift (ordMap b))
    (RingHom.kerLift_injective _) ?_
  rw [← top_le_iff, ← ordMap_span b hb]
  refine Submodule.span_mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨Ideal.Quotient.mk _ f, RingHom.kerLift_mk _ f⟩

/-- cancellation of `U^k` from the abstract lemma -/
theorem arr_iso (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) [Module.Free ℤ (LinearMap.ker b)]
    (hS : SFC (Module.End (OpS ℤ[N] L) (Ar (prU b)) ⧸ RingHom.ker (ordMap b))) (k : ℕ)
    (e : (Ar (prU a) × (Fin k → Ar (prU b))) ≃ₗ[OpS ℤ[N] L] (Ar (prU b) × (Fin k → Ar (prU b)))) :
    Nonempty (Ar (prU a) ≃ₗ[OpS ℤ[N] L] Ar (prU b)) := by
  refine cancel_abs k e (RingHom.ker (ordMap b)) ?_ ?_
  · exact fun x hx y hy => ordMap_sq b x hx y hy
  · intro h
    obtain ⟨e'⟩ := h
    exact hS.rank_one k e'

/-- **Cancellation over a lattice (Lemma 14.1), relative to Jacobinski's theorem.** -/
theorem cancel (hJac : JacobinskiSFC.{u}) (s : ℕ)
    (eF : F ≃ₗ[ℤ[N]] (Fin s → ℤ[N])) (eG : G ≃ₗ[ℤ[N]] (Fin s → ℤ[N]))
    (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hR : ∀ (B : Type u) [Ring B] [Algebra ℝ B],
      IsEmpty (commutant (extRep ℝ N (LinearMap.ker b)) ≃ₐ[ℝ] ℍ[ℝ] × B))
    (hJ : traceIdeal ℤ[N] (LinearMap.ker b) = ⊤ ∨
      ∃ (B : Subgroup N) (_ : B.Normal), (∃ σ : N ⧸ B →* N, ∀ q, (QuotientGroup.mk' B) (σ q) = q) ∧
        (∀ r : ℤ[N], piB B r = 0 → r ∈ traceIdeal ℤ[N] (LinearMap.ker b)) ∧
        (∀ k, b k = 0 → k ∈ invB B G → k = 0)) :
    ∃ f : F ≃ₗ[ℤ[N]] G, ∀ x, b (f x) = a x := by
  have : Module.Free ℤ ℤ[N] := inferInstance
  have : Module.Finite ℤ ℤ[N] := inferInstance
  have : Module.Free ℤ G := Module.Free.of_equiv eG.symm.toAddEquiv.toIntLinearEquiv
  have : Module.Finite ℤ G := Module.Finite.equiv eG.symm.toAddEquiv.toIntLinearEquiv
  let ιK : LinearMap.ker b →ₗ[ℤ] G := (LinearMap.ker b).subtype.toAddMonoidHom.toIntLinearMap
  have hιK : Function.Injective ιK := Subtype.val_injective
  have : Module.Finite ℤ (LinearMap.ker b) := Module.Finite.of_injective ιK hιK
  have : Module.Free ℤ (LinearMap.ker b) :=
    Module.Free.of_equiv (LinearEquiv.ofInjective ιK hιK).symm
  obtain ⟨k, ⟨e⟩⟩ := stable_of_ideal s eF eG a b ha hb hJ
  have hS := order_SFC b hJac hb hR
  obtain ⟨g⟩ := arr_iso a b hS k e
  exact fix_sign a b g

end Cancel

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset TensorProduct

open scoped MonoidAlgebra Quaternion

namespace N3CANC

universe u

section Transport

variable {N : Type u} [Group N] [Fintype N]

noncomputable def extEquiv (k : Type*) [Field k] {K K' : Type u} [AddCommGroup K] [Module ℤ[N] K]
    [AddCommGroup K'] [Module ℤ[N] K'] (κ : K ≃ₗ[ℤ[N]] K') : (k ⊗[ℤ] K) ≃ₗ[k] (k ⊗[ℤ] K') :=
  LinearEquiv.baseChange ℤ k K K' κ.toAddEquiv.toIntLinearEquiv

theorem extEquiv_comm (k : Type*) [Field k] {K K' : Type u} [AddCommGroup K] [Module ℤ[N] K]
    [AddCommGroup K'] [Module ℤ[N] K'] (κ : K ≃ₗ[ℤ[N]] K') (n : N) (z : k ⊗[ℤ] K) :
    extEquiv k κ (extRep k N K n z) = extRep k N K' n (extEquiv k κ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    change c ⊗ₜ κ ((MonoidAlgebra.single n (1 : ℤ) : ℤ[N]) • x)
      = c ⊗ₜ ((MonoidAlgebra.single n (1 : ℤ) : ℤ[N]) • κ x)
    rw [map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem ct_transport {K K' : Type u} [AddCommGroup K] [Module ℤ[N] K]
    [AddCommGroup K'] [Module ℤ[N] K'] (κ : K ≃ₗ[ℤ[N]] K') :
    Nonempty (commutant (extRep ℝ N K) ≃ₐ[ℝ] commutant (extRep ℝ N K')) := by
  let c := extEquiv ℝ κ
  let q := c.conjAlgEquiv ℝ
  have hq : ∀ X z, q X z = c (X (c.symm z)) := fun X z => rfl
  have h : (commutant (extRep ℝ N K)).map q.toAlgHom = commutant (extRep ℝ N K') := by
    ext Y
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine (mem_ct ℝ _ _).2 fun n => LinearMap.ext fun z => ?_
      have h1 := (mem_ct ℝ _ _).1 hX n
      obtain ⟨w, rfl⟩ := c.surjective z
      change extRep ℝ N K' n (c (X (c.symm (c w)))) = c (X (c.symm (extRep ℝ N K' n (c w))))
      rw [← extEquiv_comm, ← extEquiv_comm, c.symm_apply_apply, c.symm_apply_apply]
      exact congrArg c (LinearMap.congr_fun h1 w)
    · intro hY
      refine ⟨q.symm Y, (mem_ct ℝ _ _).2 fun n => LinearMap.ext fun z => c.injective ?_, q.apply_symm_apply Y⟩
      have h1 := (mem_ct ℝ _ _).1 hY n
      have hs : ∀ w, c (q.symm Y w) = Y (c w) := by
        intro w
        have := hq (q.symm Y) (c w)
        rw [q.apply_symm_apply, c.symm_apply_apply] at this
        exact this.symm
      change c (extRep ℝ N K n (q.symm Y z)) = c (q.symm Y (extRep ℝ N K n z))
      rw [hs, extEquiv_comm, hs, extEquiv_comm]
      exact LinearMap.congr_fun h1 (c z)
  exact ⟨(q.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ h)⟩

theorem traceIdeal_transport {K K' : Type u} [AddCommGroup K] [Module ℤ[N] K]
    [AddCommGroup K'] [Module ℤ[N] K'] (κ : K ≃ₗ[ℤ[N]] K') : traceIdeal ℤ[N] K ≤ traceIdeal ℤ[N] K' := by
  refine Submodule.span_mono ?_
  rintro r ⟨h, x, rfl⟩
  exact ⟨h ∘ₗ κ.symm.toLinearMap, κ x, by simp⟩

/-- the endomorphism hypothesis of Lemma 14.1 -/
def NoQuaternionFactor (N : Type u) [Group N] (K : Type u) [AddCommGroup K] [Module ℤ[N] K] : Prop :=
  ∀ (B : Type u) [Ring B] [Algebra ℝ B], IsEmpty (commutant (extRep ℝ N K) ≃ₐ[ℝ] ℍ[ℝ] × B)

/-- the ideal hypothesis of Lemma 14.1 -/
def TraceHyp (N : Type u) [Group N] [Fintype N] (K : Type u) [AddCommGroup K] [Module ℤ[N] K] : Prop :=
  traceIdeal ℤ[N] K = ⊤ ∨
    ∃ (B : Subgroup N) (_ : B.Normal), (∃ σ : N ⧸ B →* N, ∀ q, (QuotientGroup.mk' B) (σ q) = q) ∧
      (∀ r : ℤ[N], piB B r = 0 → r ∈ traceIdeal ℤ[N] K) ∧ (∀ k ∈ invB B K, k = 0)

/-- Lemma 14.1 with the kernel up to isomorphism. -/
theorem cancel_of_equiv (hJac : JacobinskiSFC.{u}) (s : ℕ) {F G L K : Type u} [AddCommGroup F]
    [AddCommGroup G] [AddCommGroup L] [AddCommGroup K] [Module ℤ[N] F] [Module ℤ[N] G] [Module ℤ[N] L]
    [Module ℤ[N] K] [Module.Free ℤ L]
    (eF : F ≃ₗ[ℤ[N]] (Fin s → ℤ[N])) (eG : G ≃ₗ[ℤ[N]] (Fin s → ℤ[N]))
    (a : F →ₗ[ℤ[N]] L) (b : G →ₗ[ℤ[N]] L) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (κ : K ≃ₗ[ℤ[N]] LinearMap.ker b) (hR : NoQuaternionFactor N K) (hJ : TraceHyp N K) :
    ∃ f : F ≃ₗ[ℤ[N]] G, ∀ x, b (f x) = a x := by
  refine cancel hJac s eF eG a b ha hb ?_ ?_
  · intro B _ _
    obtain ⟨t⟩ := ct_transport κ
    exact ⟨fun e => (hR B).false (t.trans e)⟩
  · rcases hJ with h | ⟨B, hB, hσ, hI, hK⟩
    · exact Or.inl (top_unique (h ▸ traceIdeal_transport κ))
    · refine Or.inr ⟨B, hB, hσ, fun r hr => traceIdeal_transport κ (hI r hr), fun k hk hk' => ?_⟩
      have h1 : κ.symm ⟨k, hk⟩ = 0 := by
        refine hK _ (map_invB κ.symm.toLinearMap ?_)
        intro y hy; exact Subtype.ext (hk' y hy)
      have h2 : (⟨k, hk⟩ : LinearMap.ker b) = 0 := κ.symm.map_eq_zero_iff.1 h1
      exact congrArg Subtype.val h2

end Transport

end N3CANC

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

open Finset TensorProduct

open scoped MonoidAlgebra Quaternion

namespace N3CANC

universe u

section Suff

variable {N : Type u} [Group N] [Fintype N] (K : Type u) [AddCommGroup K] [Module ℤ[N] K]

theorem traceIdeal_mul_right (r c : ℤ[N]) (hr : r ∈ traceIdeal ℤ[N] K) : r * c ∈ traceIdeal ℤ[N] K := by
  unfold traceIdeal at hr
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨h, x, rfl⟩ := h
    exact Submodule.subset_span ⟨LinearMap.toSpanSingleton ℤ[N] ℤ[N] c ∘ₗ h, x, rfl⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- The elements `n` with `1 - n` in the trace ideal form a subgroup. -/
def oneSub : Subgroup N where
  carrier := {n | 1 - (MonoidAlgebra.single n (1 : ℤ) : ℤ[N]) ∈ traceIdeal ℤ[N] K}
  one_mem' := by
    change 1 - (1 : ℤ[N]) ∈ traceIdeal ℤ[N] K
    rw [sub_self]; exact Submodule.zero_mem _
  mul_mem' := fun {m n} hm hn => by
    change 1 - (MonoidAlgebra.single (m * n) (1 : ℤ) : ℤ[N]) ∈ traceIdeal ℤ[N] K
    have : (1 : ℤ[N]) - MonoidAlgebra.single (m * n) (1 : ℤ)
        = (1 - MonoidAlgebra.single m 1) + MonoidAlgebra.single m 1 * (1 - MonoidAlgebra.single n 1) := by
      rw [mul_sub, MonoidAlgebra.single_mul_single, mul_one, mul_one, sub_add_sub_cancel]
    rw [this]; exact Submodule.add_mem _ hm (Ideal.mul_mem_left _ _ hn)
  inv_mem' := fun {n} hn => by
    change 1 - (MonoidAlgebra.single n⁻¹ (1 : ℤ) : ℤ[N]) ∈ traceIdeal ℤ[N] K
    have : (1 : ℤ[N]) - MonoidAlgebra.single n⁻¹ (1 : ℤ)
        = -(MonoidAlgebra.single n⁻¹ 1 * (1 - MonoidAlgebra.single n 1)) := by
      rw [mul_sub, MonoidAlgebra.single_mul_single, mul_one, mul_one, inv_mul_cancel, neg_sub]; rfl
    rw [this]; exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hn)

instance : (oneSub (N := N) K).Normal := ⟨fun n hn g => by
  change 1 - (MonoidAlgebra.single (g * n * g⁻¹) (1 : ℤ) : ℤ[N]) ∈ traceIdeal ℤ[N] K
  have : (1 : ℤ[N]) - MonoidAlgebra.single (g * n * g⁻¹) (1 : ℤ)
      = MonoidAlgebra.single g 1 * (1 - MonoidAlgebra.single n 1) * MonoidAlgebra.single g⁻¹ 1 := by
    rw [mul_sub, sub_mul, MonoidAlgebra.single_mul_single, mul_one, mul_one, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]; rfl
  rw [this]; exact traceIdeal_mul_right K _ _ (Ideal.mul_mem_left _ _ hn)⟩

end Suff

end N3CANC
