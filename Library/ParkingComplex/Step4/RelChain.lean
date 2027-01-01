/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step4.Defs

@[expose] public section

/-!
# Homology does not depend on the order of the vertices

HAND PROOF. Let `e` be a bijection of the vertex sets `V` and `V'`, both with a linear order, and
let `e(Δ)` be the image of the complex `Δ`. The bijection need not keep the order, so signs are
necessary. Let `ε(s) = (-1)^k`, where `k` is the number of the pairs of vertices of `s` whose order
`e` reverses.

(1) For `s = t ∪ {v}` the numbers of the vertices of `s` below `v` and of `e(s)` below `e(v)` are
compared with the numbers of reversed pairs in `s` and `t`; the parities give the identity
`relSign_sign` between the two incidence signs and `ε(s) ε(t)`. (2) So the map that sends `s` to
`ε(s) e(s)` is an isomorphism of the chain groups that commutes with the boundary (`bd_chainEquiv`),
and its inverse transpose commutes with the coboundary (`cobd_cochainEquiv`). (3) Isomorphisms that
commute with the maps of two complexes give an isomorphism of the kernels modulo the images
(`homologyLike_equiv`). So the homology and the cohomology of `Δ` and `e(Δ)` are isomorphic.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F4.RelChain

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V V' : Type*} [LinearOrder V] [LinearOrder V']

/-- Internal (suggested): the sign of the inversions of `e` on `s`. -/
def relSign (e : V ≃ V') (s : Finset V) : ℤ :=
  (-1) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ e p.2 < e p.1)).card

/-- Internal: `relSign e s` squares to `1`. -/
theorem relSign_mul_self (e : V ≃ V') (s : Finset V) : relSign e s * relSign e s = 1 := by
  unfold relSign
  rw [← mul_pow]
  norm_num

/-- Internal: the inversions of `e` on `insert v t` are those on `t`, the pairs `(u, v)` with `u < v`,
`e v < e u`, and the pairs `(v, u)` with `v < u`, `e u < e v`. -/
theorem inv_card_insert (e : V ≃ V') (t : Finset V) (v : V) (hvt : v ∉ t) :
    ((insert v t ×ˢ insert v t).filter (fun p => p.1 < p.2 ∧ e p.2 < e p.1)).card =
      ((t ×ˢ t).filter (fun p => p.1 < p.2 ∧ e p.2 < e p.1)).card +
        (t.filter (fun u => u < v ∧ e v < e u)).card +
        (t.filter (fun u => v < u ∧ e u < e v)).card := by
  simp only [Finset.card_filter, Finset.sum_product, Finset.sum_insert hvt, lt_self_iff_false,
    false_and, ite_false, zero_add, Finset.sum_add_distrib]
  omega

/-- Internal: the vertices of `e(insert v t)` below `e v`. -/
theorem card_below_map (e : V ≃ V') (t : Finset V) (v : V) (hvt : v ∉ t) :
    (((insert v t).map e.toEmbedding).filter (fun u => u < e v)).card =
      (t.filter (fun u => u < v ∧ e u < e v)).card + (t.filter (fun u => v < u ∧ e u < e v)).card := by
  simp only [Finset.card_filter, Finset.sum_map, Finset.sum_insert hvt, Equiv.coe_toEmbedding,
    lt_self_iff_false, ite_false, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huv : u ≠ v := fun h => hvt (h ▸ hu)
  rcases lt_or_gt_of_ne huv with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

/-- Internal: the vertices of `insert v t` below `v`. -/
theorem card_below (e : V ≃ V') (t : Finset V) (v : V) (hvt : v ∉ t) :
    ((insert v t).filter (fun u => u < v)).card =
      (t.filter (fun u => u < v ∧ e u < e v)).card + (t.filter (fun u => u < v ∧ e v < e u)).card := by
  simp only [Finset.card_filter, Finset.sum_insert hvt, lt_self_iff_false, ite_false, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huv : e u ≠ e v := fun h => hvt (e.injective h ▸ hu)
  rcases lt_or_gt_of_ne huv with h | h
  · simp [h, not_lt_of_gt h]
  · simp [h, not_lt_of_gt h]

/-- Internal: the parity bookkeeping of `relSign_sign`. -/
theorem neg_one_pow_aux (I A B C : ℕ) :
    ((-1 : ℤ) ^ (I + B + C)) * (-1) ^ (A + C) = (-1) ^ (A + B) * (-1) ^ I := by
  rw [← pow_add, ← pow_add, show I + B + C + (A + C) = A + B + I + 2 * C by ring, pow_add, pow_mul]
  norm_num

/-- Internal (suggested): the sign identity of the chain isomorphism. -/
theorem relSign_sign (e : V ≃ V') (s : Finset V) (v : V) (hv : v ∈ s) :
    relSign e s * sign (s.map e.toEmbedding) (e v) = sign s v * relSign e (s.erase v) := by
  obtain ⟨t, hvt, rfl⟩ : ∃ t, v ∉ t ∧ s = insert v t :=
    ⟨s.erase v, Finset.notMem_erase v s, (Finset.insert_erase hv).symm⟩
  rw [Finset.erase_insert hvt]
  unfold relSign sign
  rw [inv_card_insert e t v hvt, card_below_map e t v hvt, card_below e t v hvt]
  exact neg_one_pow_aux _ _ _ _

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal: `e⁻¹(e(s)) = s`. -/
theorem map_symm_map (e : V ≃ V') (s : Finset V) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext x
  simp

omit [LinearOrder V] [LinearOrder V'] in
/-- Internal: `e(e⁻¹(t)) = t`. -/
theorem map_map_symm (e : V ≃ V') (t : Finset V') :
    (t.map e.symm.toEmbedding).map e.toEmbedding = t := by
  ext x
  simp

omit [LinearOrder V] in
/-- Internal: the image of an `n`-face is an `n`-face of the relabelled complex. -/
theorem map_mem_faces (e : V ≃ V') {Δ : Finset (Finset V)} {n : ℤ} {s : Finset V}
    (hs : s ∈ faces Δ n) : s.map e.toEmbedding ∈ faces (relabel e Δ) n := by
  rw [faces, Finset.mem_filter] at hs ⊢
  refine ⟨?_, by rw [Finset.card_map]; exact hs.2⟩
  rw [relabel]
  exact Finset.mem_image_of_mem _ hs.1

omit [LinearOrder V] in
/-- Internal: the preimage of an `n`-face of the relabelled complex is an `n`-face. -/
theorem symm_mem_faces (e : V ≃ V') {Δ : Finset (Finset V)} {n : ℤ} {t : Finset V'}
    (ht : t ∈ faces (relabel e Δ) n) : t.map e.symm.toEmbedding ∈ faces Δ n := by
  rw [faces, Finset.mem_filter, relabel, Finset.mem_image] at ht
  obtain ⟨⟨s, hs, rfl⟩, hc⟩ := ht
  rw [faces, Finset.mem_filter, map_symm_map]
  exact ⟨hs, by rwa [Finset.card_map] at hc⟩

/-- Internal: the faces of dimension `n` of `Δ` and of `e(Δ)` correspond by `s ↦ e(s)`. -/
def faceEquiv (e : V ≃ V') (Δ : Finset (Finset V)) (n : ℤ) : faces Δ n ≃ faces (relabel e Δ) n where
  toFun s := ⟨(s : Finset V).map e.toEmbedding, map_mem_faces e s.2⟩
  invFun t := ⟨(t : Finset V').map e.symm.toEmbedding, symm_mem_faces e t.2⟩
  left_inv s := Subtype.ext (map_symm_map e s.1)
  right_inv t := Subtype.ext (map_map_symm e t.1)

omit [LinearOrder V] in
/-- Internal: the underlying Finset of `faceEquiv e Δ n s`. -/
theorem faceEquiv_coe (e : V ≃ V') (Δ : Finset (Finset V)) (n : ℤ) (s : faces Δ n) :
    ((faceEquiv e Δ n s : faces (relabel e Δ) n) : Finset V') = (s : Finset V).map e.toEmbedding :=
  rfl

/-- Internal: the sign-twisted chain isomorphism `φ_n(c)(e s) = ε(s) c(s)`. -/
def chainEquiv (e : V ≃ V') (Δ : Finset (Finset V)) (n : ℤ) :
    Chains Δ n ≃ₗ[ℤ] Chains (relabel e Δ) n where
  toFun c t := relSign e ((faceEquiv e Δ n).symm t : Finset V) * c ((faceEquiv e Δ n).symm t)
  invFun d s := relSign e (s : Finset V) * d (faceEquiv e Δ n s)
  map_add' c d := by
    funext t
    simp only [Pi.add_apply, mul_add]
  map_smul' r c := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv c := by
    funext s
    simp only [Equiv.symm_apply_apply, ← mul_assoc, relSign_mul_self, one_mul]
  right_inv d := by
    funext t
    simp only [Equiv.apply_symm_apply, ← mul_assoc, relSign_mul_self, one_mul]

/-- Internal: `φ_n(c)(e s) = ε(s) c(s)`. -/
theorem chainEquiv_apply_fe (e : V ≃ V') (Δ : Finset (Finset V)) (n : ℤ) (c : Chains Δ n)
    (s : faces Δ n) : chainEquiv e Δ n c (faceEquiv e Δ n s) = relSign e (s : Finset V) * c s := by
  show relSign e ((faceEquiv e Δ n).symm (faceEquiv e Δ n s) : Finset V) *
      c ((faceEquiv e Δ n).symm (faceEquiv e Δ n s)) = _
  rw [Equiv.symm_apply_apply]

theorem bd_apply_sum (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) (t : faces K n) :
    bd K m n c t = ∑ s : faces K m, bdMatrix K m n t s * c s := by
  simp [bd, Matrix.mulVec, dotProduct]

/-- Internal: the boundary matrix of `e(Δ)` at `(e t, e s)` is `ε(t) ε(s)` times that of `Δ` at `(t, s)`. -/
theorem bdMatrix_faceEquiv (e : V ≃ V') (Δ : Finset (Finset V)) (m n : ℤ) (t : faces Δ n)
    (s : faces Δ m) :
    bdMatrix (relabel e Δ) m n (faceEquiv e Δ n t) (faceEquiv e Δ m s) * relSign e (s : Finset V) =
      relSign e (t : Finset V) * bdMatrix Δ m n t s := by
  simp only [bdMatrix, faceEquiv_coe]
  rw [Finset.sum_map, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [← Finset.map_erase, Finset.map_inj]
  simp only [Equiv.coe_toEmbedding]
  split_ifs with h
  · rw [← h]
    exact (mul_comm _ _).trans ((relSign_sign e (s : Finset V) v hv).trans (mul_comm _ _))
  · rw [zero_mul, mul_zero]

/-- Internal: `φ` commutes with the boundary, in every pair of degrees `(m, n)`. -/
theorem bd_chainEquiv (e : V ≃ V') (Δ : Finset (Finset V)) (m n : ℤ) (c : Chains Δ m) :
    bd (relabel e Δ) m n (chainEquiv e Δ m c) = chainEquiv e Δ n (bd Δ m n c) := by
  funext t'
  obtain ⟨t, rfl⟩ := (faceEquiv e Δ n).surjective t'
  rw [chainEquiv_apply_fe, bd_apply_sum, bd_apply_sum, ← (faceEquiv e Δ m).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [chainEquiv_apply_fe, ← mul_assoc (bdMatrix _ _ _ _ _), bdMatrix_faceEquiv, mul_assoc]

/-- Internal: the inverse transpose `ψ_n = (φ_n⁻¹)*` commutes with the coboundary, in every pair of
degrees `(n, m)`. -/
theorem cobd_cochainEquiv (e : V ≃ V') (Δ : Finset (Finset V)) (n m : ℤ) (x : Cochains Δ n) :
    (chainEquiv e Δ m).symm.dualMap (cobd Δ n m x) =
      cobd (relabel e Δ) n m ((chainEquiv e Δ n).symm.dualMap x) := by
  refine LinearMap.ext fun y => ?_
  simp only [LinearEquiv.dualMap_apply, cobd, LinearMap.dualMap_apply]
  have h := bd_chainEquiv e Δ m n ((chainEquiv e Δ m).symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, LinearEquiv.symm_apply_apply]

theorem homologyLike_equiv {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C)
    (f' : A' →ₗ[ℤ] B') (g' : B' →ₗ[ℤ] C') (α : A ≃ₗ[ℤ] A') (β : B ≃ₗ[ℤ] B') (γ : C ≃ₗ[ℤ] C')
    (hf : ∀ x, β (f x) = f' (α x)) (hg : ∀ y, γ (g y) = g' (β y)) :
    Nonempty ((LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ≃ₗ[ℤ]
      (LinearMap.ker g' ⧸ (LinearMap.range f').comap (LinearMap.ker g').subtype)) := by
  have hker : (LinearMap.ker g).map (β : B →ₗ[ℤ] B') = LinearMap.ker g' := by
    ext y'
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hg, hy, map_zero]
    · intro hy'
      refine ⟨β.symm y', ?_, β.apply_symm_apply y'⟩
      apply γ.injective
      rw [hg, β.apply_symm_apply, hy', map_zero]
  refine ⟨Submodule.Quotient.equiv _ _ (β.ofSubmodules (LinearMap.ker g) (LinearMap.ker g') hker) ?_⟩
  ext ⟨y', hy'⟩
  rw [LinearMap.mem_ker] at hy'
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩, hyy⟩
    have hyy' := congrArg Subtype.val hyy
    rw [LinearEquiv.ofSubmodules_apply] at hyy'
    refine ⟨α x, ?_⟩
    rw [← hf, hx]
    exact hyy'
  · rintro ⟨x', hx'⟩
    have hmem : f (α.symm x') ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker]
      apply γ.injective
      rw [hg, hf, α.apply_symm_apply, hx', hy', map_zero]
    refine ⟨⟨f (α.symm x'), hmem⟩, ⟨α.symm x', rfl⟩, ?_⟩
    apply Subtype.ext
    rw [LinearEquiv.ofSubmodules_apply, hf, α.apply_symm_apply, hx']

theorem relabel_homology' (e : V ≃ V') (Δ : Finset (Finset V)) (i : ℤ) :
    Nonempty (homology Δ i ≃ₗ[ℤ] homology (relabel e Δ) i) := by
  exact homologyLike_equiv _ _ _ _ (chainEquiv e Δ (i + 1)) (chainEquiv e Δ i)
    (chainEquiv e Δ (i - 1)) (fun x => (bd_chainEquiv e Δ (i + 1) i x).symm)
    (fun y => (bd_chainEquiv e Δ i (i - 1) y).symm)

theorem relabel_cohomology' (e : V ≃ V') (Δ : Finset (Finset V)) (i : ℤ) :
    Nonempty (cohomology Δ i ≃ₗ[ℤ] cohomology (relabel e Δ) i) := by
  exact homologyLike_equiv _ _ _ _ (chainEquiv e Δ (i - 1)).symm.dualMap
    (chainEquiv e Δ i).symm.dualMap (chainEquiv e Δ (i + 1)).symm.dualMap
    (fun x => cobd_cochainEquiv e Δ (i - 1) i x) (fun y => cobd_cochainEquiv e Δ i (i + 1) y)

theorem relHomologyProp : RelHomologyProp V V' :=
  fun e Δ i => relabel_homology' e Δ i

end F4.RelChain
