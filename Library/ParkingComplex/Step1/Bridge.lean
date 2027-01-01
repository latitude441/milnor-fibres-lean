/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# Simplicial homology as the homology of chains on all finite sets

HAND PROOF. A chain on the `n`-faces of a complex `K` is extended by zero to a function on all
finite subsets of `V` (`extZ`). This map is injective, its image is the set of the functions
supported on the `n`-faces, and it carries the boundary of `K` to the global boundary `gbd`, because
`v ∈ s` and `s ∖ v = t` hold exactly when `v ∉ t` and `s = t ∪ v` (`gbd_eq_sum`), and because each
subset of a face is a face (`extZ_bd`).

A cochain is given by its values on the basis chains; in these coordinates the dual of the boundary
is `gcobd K` (`dualExt_cobd`).

A linear injection that carries cycles onto cycles and boundaries onto boundaries gives an
isomorphism of the quotients (`gh_equiv_of`). So `H~_n(K)` is the group `GH` of `gbd` in degree `n`,
and `H~^n(K)` is the group `GH` of `gcobd K` in degree `-n`.

Two consequences: `H~_n(K) = 0` exactly when each `n`-cycle of `K` is a boundary in `K`
(`vanish_iff`). If no face has more than `e + 1` vertices and `H~_e(K) ≅ ℤ`, there are no boundaries
in degree `e`, so the `e`-cycles are the multiples of one cycle `γ ≠ 0`, the one that corresponds to
`1` (`top_cyclic`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F1.Bridge

open F1

attribute [local instance high] Finset.decidableDforallFinset

section GenericQ

variable {M : Type*} [AddCommGroup M] {P : Type*} [AddCommGroup P] [Module ℤ P]

theorem gh_equiv_of (Q : Submodule ℤ P) (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M)
    (E : Submodule ℤ M) (n : ℤ) (f : P →ₗ[ℤ] M) (hinj : ∀ x, f x = 0 → x = 0)
    (hZ : ∀ y : M, y ∈ E ⊓ G n ⊓ LinearMap.ker D ↔ ∃ x, f x = y)
    (hB : ∀ x, x ∈ Q ↔ f x ∈ Submodule.map D (E ⊓ G (n + 1))) :
    Nonempty ((P ⧸ Q) ≃+ GH D G E n) := by
  let g := f.codRestrict (E ⊓ G n ⊓ LinearMap.ker D) (fun x => (hZ _).2 ⟨x, rfl⟩)
  have hg : ∀ x, (g x : M) = f x := fun _ => rfl
  have hgb : Function.Bijective g := by
    constructor
    · intro a b hab
      have h1 : f a = f b := by rw [← hg, ← hg, hab]
      exact sub_eq_zero.mp (hinj _ (by rw [map_sub, h1, sub_self]))
    · intro y
      obtain ⟨x, hxy⟩ := (hZ y).1 y.2
      exact ⟨x, Subtype.ext (by rw [hg]; exact hxy)⟩
  let _ : Module ℤ (P ⧸ Q) := Submodule.Quotient.module Q
  refine ⟨(Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective g hgb) ?_).toAddEquiv⟩
  ext y
  rw [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hB x).1 hx
  · intro hy
    obtain ⟨x, rfl⟩ := hgb.2 y
    exact ⟨x, (hB x).2 hy, rfl⟩

end GenericQ

section Chains

variable {V : Type*} [LinearOrder V] [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem mem_faces' (K : Finset (Finset V)) (n : ℤ) (s : Finset V) :
    s ∈ faces K n ↔ s ∈ K ∧ (s.card : ℤ) = n + 1 := by
  simp [faces]

omit [LinearOrder V] [Fintype V] in
theorem mem_supp_iff (K : Finset (Finset V)) (c : Finset V → ℤ) :
    c ∈ supp K ↔ ∀ s, s ∉ K → c s = 0 := Iff.rfl

omit [LinearOrder V] [Fintype V] in
theorem mem_gradeC_iff (n : ℤ) (c : Finset V → ℤ) :
    c ∈ gradeC V n ↔ ∀ s : Finset V, (s.card : ℤ) ≠ n + 1 → c s = 0 := Iff.rfl

omit [Fintype V] in
theorem mem_suppGrade (K : Finset (Finset V)) (n : ℤ) (c : Finset V → ℤ) :
    c ∈ supp K ⊓ gradeC V n ↔ ∀ s, s ∉ faces K n → c s = 0 := by
  rw [Submodule.mem_inf, mem_supp_iff, mem_gradeC_iff]
  constructor
  · rintro ⟨h1, h2⟩ s hs
    rw [mem_faces'] at hs
    by_cases hK : s ∈ K
    · exact h2 s (fun h => hs ⟨hK, h⟩)
    · exact h1 s hK
  · intro h
    exact ⟨fun s hs => h s (fun h' => hs ((mem_faces' K n s).1 h').1),
      fun s hs => h s (fun h' => hs ((mem_faces' K n s).1 h').2)⟩

theorem gbd_apply (c : Finset V → ℤ) (t : Finset V) :
    gbd c t = ∑ v ∈ tᶜ, sign (insert v t) v * c (insert v t) := rfl

omit [Fintype V] in
theorem gcobd_apply (K : Finset (Finset V)) (c : Finset V → ℤ) (s : Finset V) :
    gcobd K c s = if s ∈ K then ∑ v ∈ s, sign s v * c (s.erase v) else 0 := rfl

theorem sum_eq_sum_univ_ite (s : Finset V) (g : V → ℤ) :
    ∑ v ∈ s, g v = ∑ v, if v ∈ s then g v else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The global boundary as the transpose sum: `(gbd c) t = ∑_s ∑_{v ∈ s} [s \ {v} = t] sign s v * c s`
(EXACT: `v ∈ s ∧ s.erase v = t` iff `v ∉ t ∧ s = insert v t`). -/
theorem gbd_eq_sum (c : Finset V → ℤ) (t : Finset V) :
    gbd c t = ∑ s : Finset V, (∑ v ∈ s, if s.erase v = t then sign s v else 0) * c s := by
  rw [gbd_apply]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun s _ => sum_eq_sum_univ_ite s _), Finset.sum_comm,
    sum_eq_sum_univ_ite]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have key : ∀ s : Finset V,
      (if v ∈ s then (if s.erase v = t then sign s v * c s else 0) else 0) =
        if insert v t = s then
          (if v ∈ tᶜ then sign (insert v t) v * c (insert v t) else 0) else 0 := by
    intro s
    by_cases hvs : v ∈ s
    · by_cases hst : s.erase v = t
      · subst hst
        rw [ite_eq_left hvs, ite_eq_left rfl, Finset.insert_erase hvs, ite_eq_left rfl,
          ite_eq_left (Finset.mem_compl.2 (Finset.notMem_erase v s))]
      · rw [ite_eq_left hvs, ite_eq_right hst]
        by_cases h1 : insert v t = s
        · rw [ite_eq_left h1]
          by_cases h2 : v ∈ tᶜ
          · exfalso
            apply hst
            rw [← h1]
            exact Finset.erase_insert (Finset.mem_compl.1 h2)
          · rw [ite_eq_right h2]
        · rw [ite_eq_right h1]
    · rw [ite_eq_right hvs, ite_eq_right]
      intro h
      apply hvs
      rw [← h]
      exact Finset.mem_insert_self v t
  rw [Finset.sum_congr rfl (fun s _ => key s), Finset.sum_ite_eq]
  simp

/-- `∑_t (∑_{v ∈ s} [s \ {v} = t] sign s v) g t = ∑_{v ∈ s} sign s v g (s \ {v})`. -/
theorem sum_bdCol (s : Finset V) (g : Finset V → ℤ) :
    ∑ t : Finset V, (∑ v ∈ s, if s.erase v = t then sign s v else 0) * g t =
      ∑ v ∈ s, sign s v * g (s.erase v) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

omit [LinearOrder V] in
/-- A sum over the subtype of faces is the global sum when the summand vanishes off the faces. -/
theorem sum_faces_eq (K : Finset (Finset V)) (m : ℤ) (g : Finset V → ℤ)
    (hg : ∀ s, s ∉ faces K m → g s = 0) :
    ∑ s : faces K m, g s.1 = ∑ s : Finset V, g s := by
  rw [Finset.sum_coe_sort (faces K m) g]
  exact Finset.sum_subset (Finset.subset_univ _) (fun s _ hs => hg s hs)

omit [Fintype V] in
theorem bd_apply' (K : Finset (Finset V)) (m n : ℤ) (c : Chains K m) (t : faces K n) :
    bd K m n c t = ∑ s : faces K m, bdMatrix K m n t s * c s := by
  simp [bd, Matrix.mulVec, dotProduct]

/-- Extension by zero of an `n`-chain of `K` to a global chain. -/
def extZ (K : Finset (Finset V)) (n : ℤ) : Chains K n →ₗ[ℤ] (Finset V → ℤ) where
  toFun c s := if h : s ∈ faces K n then c ⟨s, h⟩ else 0
  map_add' a b := by
    funext s
    by_cases h : s ∈ faces K n <;> simp [h]
  map_smul' r a := by
    funext s
    by_cases h : s ∈ faces K n <;> simp [h]

omit [Fintype V] in
theorem extZ_of_mem {K : Finset (Finset V)} {n : ℤ} (c : Chains K n) {s : Finset V}
    (h : s ∈ faces K n) : extZ K n c s = c ⟨s, h⟩ := by
  simp [extZ, h]

omit [Fintype V] in
theorem extZ_of_notMem {K : Finset (Finset V)} {n : ℤ} (c : Chains K n) {s : Finset V}
    (h : s ∉ faces K n) : extZ K n c s = 0 := by
  simp [extZ, h]

omit [Fintype V] in
theorem extZ_mem (K : Finset (Finset V)) (n : ℤ) (c : Chains K n) :
    extZ K n c ∈ supp K ⊓ gradeC V n :=
  (mem_suppGrade K n _).2 (fun _ hs => extZ_of_notMem c hs)

omit [Fintype V] in
theorem extZ_inj {K : Finset (Finset V)} {n : ℤ} {c : Chains K n} (h : extZ K n c = 0) : c = 0 := by
  funext t
  have := congrFun h t.1
  rwa [extZ_of_mem c t.2] at this

omit [Fintype V] in
theorem extZ_injective (K : Finset (Finset V)) (n : ℤ) : Function.Injective (extZ K n) :=
  (injective_iff_map_eq_zero _).2 (fun _ hc => extZ_inj hc)

omit [Fintype V] in
theorem extZ_surj {K : Finset (Finset V)} {n : ℤ} {y : Finset V → ℤ}
    (hy : y ∈ supp K ⊓ gradeC V n) : extZ K n (fun t => y t.1) = y := by
  funext s
  by_cases h : s ∈ faces K n
  · rw [extZ_of_mem _ h]
  · rw [extZ_of_notMem _ h, (mem_suppGrade K n y).1 hy s h]

/-- `extZ` intertwines the statement's boundary with the global boundary (on a complex). -/
theorem extZ_bd (K : Finset (Finset V)) (hK : IsComplex K) (m n : ℤ) (hmn : m = n + 1)
    (c : Chains K m) : extZ K n (bd K m n c) = gbd (extZ K m c) := by
  funext t
  by_cases ht : t ∈ faces K n
  · rw [extZ_of_mem _ ht, bd_apply', gbd_eq_sum]
    rw [← sum_faces_eq K m
      (fun s => (∑ v ∈ s, if s.erase v = t then sign s v else 0) * extZ K m c s)
      (fun s hs => by simp only [extZ_of_notMem c hs, mul_zero])]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [extZ_of_mem c s.2]
    rfl
  · rw [extZ_of_notMem _ ht, gbd_apply]
    symm
    refine Finset.sum_eq_zero (fun v hv => ?_)
    rw [extZ_of_notMem c, mul_zero]
    intro hins
    apply ht
    rw [mem_faces'] at hins ⊢
    rw [Finset.mem_compl] at hv
    rw [Finset.card_insert_of_notMem hv] at hins
    refine ⟨hK.2 _ hins.1 t (Finset.subset_insert v t), ?_⟩
    push_cast at hins
    omega

/-- The coordinates of a cochain: `φ ↦ (t ↦ φ [t])`. -/
def dcoord (K : Finset (Finset V)) (n : ℤ) : Cochains K n →ₗ[ℤ] Chains K n where
  toFun φ t := φ (fun j => if t = j then 1 else 0)
  map_add' a b := by
    funext t
    simp
  map_smul' r a := by
    funext t
    simp

/-- The cochain with given coordinates: `x ↦ ∑_t x t * f t`. -/
def ofCoord (K : Finset (Finset V)) (n : ℤ) (f : Chains K n) : Cochains K n where
  toFun x := ∑ t, x t * f t
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.mul_sum, mul_assoc]

omit [Fintype V] in
theorem dual_eq_sum (K : Finset (Finset V)) (n : ℤ) (φ : Cochains K n) (x : Chains K n) :
    φ x = ∑ t, x t * dcoord K n φ t := by
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  rfl

omit [Fintype V] in
theorem dcoord_ofCoord (K : Finset (Finset V)) (n : ℤ) (f : Chains K n) :
    dcoord K n (ofCoord K n f) = f := by
  funext t
  simp [dcoord, ofCoord]

omit [Fintype V] in
theorem dcoord_inj {K : Finset (Finset V)} {n : ℤ} {φ : Cochains K n} (h : dcoord K n φ = 0) :
    φ = 0 := by
  refine LinearMap.ext (fun x => ?_)
  rw [dual_eq_sum, h]
  simp

/-- Cochains as global chains: `dualExt = extZ ∘ dcoord`. -/
def dualExt (K : Finset (Finset V)) (n : ℤ) : Cochains K n →ₗ[ℤ] (Finset V → ℤ) :=
  extZ K n ∘ₗ dcoord K n

omit [Fintype V] in
theorem dualExt_apply (K : Finset (Finset V)) (n : ℤ) (φ : Cochains K n) :
    dualExt K n φ = extZ K n (dcoord K n φ) := rfl

omit [Fintype V] in
theorem dualExt_mem (K : Finset (Finset V)) (n : ℤ) (φ : Cochains K n) :
    dualExt K n φ ∈ supp K ⊓ gradeC V n :=
  extZ_mem K n _

omit [Fintype V] in
theorem dualExt_inj {K : Finset (Finset V)} {n : ℤ} {φ : Cochains K n} (h : dualExt K n φ = 0) :
    φ = 0 :=
  dcoord_inj (extZ_inj h)

omit [Fintype V] in
theorem dualExt_injective (K : Finset (Finset V)) (n : ℤ) : Function.Injective (dualExt K n) :=
  (injective_iff_map_eq_zero _).2 (fun _ hc => dualExt_inj hc)

omit [Fintype V] in
theorem dualExt_surj {K : Finset (Finset V)} {n : ℤ} {y : Finset V → ℤ}
    (hy : y ∈ supp K ⊓ gradeC V n) : dualExt K n (ofCoord K n (fun t => y t.1)) = y := by
  rw [dualExt_apply, dcoord_ofCoord, extZ_surj hy]

omit [Fintype V] in
theorem dcoord_cobd (K : Finset (Finset V)) (m n : ℤ) (φ : Cochains K n) (s : faces K m) :
    dcoord K m (cobd K n m φ) s = ∑ t : faces K n, bdMatrix K m n t s * dcoord K n φ t := by
  show φ (bd K m n (fun j => if s = j then 1 else 0)) = _
  rw [dual_eq_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [bd_apply']
  simp

/-- `dualExt` turns the statement's coboundary into `gcobd K`. -/
theorem dualExt_cobd (K : Finset (Finset V)) (m n : ℤ) (hmn : m = n + 1) (φ : Cochains K n) :
    dualExt K m (cobd K n m φ) = gcobd K (dualExt K n φ) := by
  funext s
  rw [gcobd_apply]
  by_cases hs : s ∈ faces K m
  · have hsK : s ∈ K := ((mem_faces' K m s).1 hs).1
    rw [ite_eq_left hsK, dualExt_apply, extZ_of_mem _ hs, dcoord_cobd, ← sum_bdCol]
    rw [← sum_faces_eq K n
      (fun t => (∑ v ∈ s, if s.erase v = t then sign s v else 0) * dualExt K n φ t)
      (fun t ht => by simp only [dualExt_apply, extZ_of_notMem _ ht, mul_zero])]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [dualExt_apply, extZ_of_mem _ t.2]
    rfl
  · rw [dualExt_apply, extZ_of_notMem _ hs]
    split_ifs with hsK
    · symm
      refine Finset.sum_eq_zero (fun v hv => ?_)
      rw [dualExt_apply, extZ_of_notMem, mul_zero]
      intro h
      apply hs
      rw [mem_faces'] at h ⊢
      refine ⟨hsK, ?_⟩
      have h1 := Finset.card_erase_of_mem hv
      have h2 : 0 < s.card := Finset.card_pos.2 ⟨v, hv⟩
      have h3 := h.2
      rw [h1] at h3
      omega
    · rfl

end Chains

variable {V : Type*} [LinearOrder V] [Fintype V]

theorem homology_equiv (K : Finset (Finset V)) (n : ℤ) (hK : IsComplex K) :
    Nonempty (homology K n ≃ₗ[ℤ] GH gbd (gradeC V) (supp K) n) := by
  have h1 : n = n - 1 + 1 := by ring
  suffices h : Nonempty (homology K n ≃+ GH gbd (gradeC V) (supp K) n) from
    h.elim fun e => ⟨e.toIntLinearEquiv⟩
  refine gh_equiv_of ((LinearMap.range (bd K (n + 1) n)).comap (LinearMap.ker (bd K n (n - 1))).subtype)
    gbd (gradeC V) (supp K) n ((extZ K n).comp (LinearMap.ker (bd K n (n - 1))).subtype) ?_ ?_ ?_
  · intro x hx
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
    exact Subtype.ext (extZ_inj hx)
  · intro y
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨hy, hgy⟩
      have hx : (fun t => y t.1 : Chains K n) ∈ LinearMap.ker (bd K n (n - 1)) := by
        rw [LinearMap.mem_ker]
        apply extZ_injective K (n - 1)
        rw [extZ_bd K hK n (n - 1) h1, extZ_surj hy, hgy, map_zero]
      refine ⟨⟨fun t => y t.1, hx⟩, ?_⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply]
      exact extZ_surj hy
    · rintro ⟨x, rfl⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply]
      refine ⟨extZ_mem K n x, ?_⟩
      rw [← extZ_bd K hK n (n - 1) h1, LinearMap.mem_ker.1 x.2, map_zero]
  · intro x
    rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy⟩
      rw [← hy]
      exact ⟨extZ K (n + 1) y, extZ_mem K (n + 1) y, (extZ_bd K hK (n + 1) n rfl y).symm⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨fun t => y t.1, ?_⟩
      apply extZ_injective K n
      rw [extZ_bd K hK (n + 1) n rfl, extZ_surj hy, hyx]

theorem cohomology_equiv (K : Finset (Finset V)) (n : ℤ) (_hK : IsComplex K) :
    Nonempty (cohomology K n ≃ₗ[ℤ] GH (gcobd K) (gradeRev V) (supp K) (-n)) := by
  have g0 : gradeRev V (-n) = gradeC V n := by
    show gradeC V (-(-n)) = gradeC V n
    rw [neg_neg]
  have g1 : gradeRev V (-n + 1) = gradeC V (n - 1) := by
    show gradeC V (-(-n + 1)) = gradeC V (n - 1)
    congr 1
    ring
  suffices h : Nonempty (cohomology K n ≃+ GH (gcobd K) (gradeRev V) (supp K) (-n)) from
    h.elim fun e => ⟨e.toIntLinearEquiv⟩
  refine gh_equiv_of
    ((LinearMap.range (cobd K (n - 1) n)).comap (LinearMap.ker (cobd K n (n + 1))).subtype)
    (gcobd K) (gradeRev V) (supp K) (-n)
    ((dualExt K n).comp (LinearMap.ker (cobd K n (n + 1))).subtype) ?_ ?_ ?_
  · intro x hx
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at hx
    exact Subtype.ext (dualExt_inj hx)
  · intro y
    rw [g0, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨hy, hgy⟩
      have hx : ofCoord K n (fun t => y t.1) ∈ LinearMap.ker (cobd K n (n + 1)) := by
        rw [LinearMap.mem_ker]
        apply dualExt_injective K (n + 1)
        rw [dualExt_cobd K (n + 1) n rfl, dualExt_surj hy, hgy, map_zero]
      refine ⟨⟨ofCoord K n (fun t => y t.1), hx⟩, ?_⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply]
      exact dualExt_surj hy
    · rintro ⟨x, rfl⟩
      rw [LinearMap.comp_apply, Submodule.subtype_apply]
      refine ⟨dualExt_mem K n x, ?_⟩
      rw [← dualExt_cobd K (n + 1) n rfl, LinearMap.mem_ker.1 x.2, map_zero]
  · intro x
    rw [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      g1]
    constructor
    · rintro ⟨ψ, hψ⟩
      rw [← hψ]
      exact ⟨dualExt K (n - 1) ψ, dualExt_mem K (n - 1) ψ,
        (dualExt_cobd K n (n - 1) (by ring) ψ).symm⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨ofCoord K (n - 1) (fun t => y t.1), ?_⟩
      apply dualExt_injective K n
      rw [dualExt_cobd K n (n - 1) (by ring), dualExt_surj hy, hyx]

theorem vanish_iff (K : Finset (Finset V)) (n : ℤ) (hK : IsComplex K) :
    Subsingleton (homology K n) ↔
      ∀ z ∈ supp K ⊓ gradeC V n, gbd z = 0 → ∃ y ∈ supp K ⊓ gradeC V (n + 1), gbd y = z := by
  obtain ⟨g⟩ := homology_equiv K n hK
  rw [g.toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff']
  constructor
  · intro h z hz hgz
    have hmem := h ⟨z, Submodule.mem_inf.2 ⟨hz, LinearMap.mem_ker.2 hgz⟩⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map] at hmem
    exact hmem
  · rintro h ⟨z, hz⟩
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map]
    have hz' := Submodule.mem_inf.1 hz
    exact h z hz'.1 (LinearMap.mem_ker.1 hz'.2)

theorem top_cyclic (K : Finset (Finset V)) (e : ℤ) (hK : IsComplex K)
    (htop : ∀ s ∈ K, (s.card : ℤ) ≤ e + 1) (hZ : Nonempty (homology K e ≃ₗ[ℤ] ℤ)) :
    ∃ γ ∈ supp K ⊓ gradeC V e, gbd γ = 0 ∧ γ ≠ 0 ∧
      ∀ z ∈ supp K ⊓ gradeC V e, gbd z = 0 → ∃ c : ℤ, z = c • γ := by
  obtain ⟨g⟩ := homology_equiv K e hK
  obtain ⟨f⟩ := hZ
  let F : GH gbd (gradeC V) (supp K) e ≃ₗ[ℤ] ℤ := g.symm.trans f
  have hzero : ∀ y ∈ supp K ⊓ gradeC V (e + 1), y = 0 := by
    intro y hy
    funext s
    rw [mem_suppGrade] at hy
    refine hy s (fun hs => ?_)
    rw [mem_faces'] at hs
    have := htop s hs.1
    omega
  have hmk : ∀ a b : ↥(supp K ⊓ gradeC V e ⊓ LinearMap.ker gbd),
      (Submodule.Quotient.mk a : GH gbd (gradeC V) (supp K) e) = Submodule.Quotient.mk b → a = b := by
    intro a b hab
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_map] at hab
    obtain ⟨y, hy, hya⟩ := hab
    rw [hzero y hy, map_zero] at hya
    exact sub_eq_zero.mp (Subtype.ext hya.symm)
  obtain ⟨γ', hγ'⟩ := Submodule.Quotient.mk_surjective _ (F.symm 1)
  have hγ2 := Submodule.mem_inf.1 γ'.2
  refine ⟨γ'.1, hγ2.1, LinearMap.mem_ker.1 hγ2.2, ?_, ?_⟩
  · intro h0
    have h1 : γ' = 0 := Subtype.ext h0
    have h2 : F.symm 1 = 0 := by rw [← hγ', h1, Submodule.Quotient.mk_zero]
    have h3 : (1 : ℤ) = 0 := by rw [← F.apply_symm_apply 1, h2, map_zero]
    exact one_ne_zero h3
  · intro z hz hgz
    let z' : ↥(supp K ⊓ gradeC V e ⊓ LinearMap.ker gbd) :=
      ⟨z, Submodule.mem_inf.2 ⟨hz, LinearMap.mem_ker.2 hgz⟩⟩
    refine ⟨F (Submodule.Quotient.mk z'), ?_⟩
    have h1 : (Submodule.Quotient.mk z' : GH gbd (gradeC V) (supp K) e) =
        Submodule.Quotient.mk (F (Submodule.Quotient.mk z') • γ') := by
      rw [Submodule.Quotient.mk_smul, hγ']
      apply F.injective
      rw [map_smul, F.apply_symm_apply, smul_eq_mul, mul_one]
    have h2 := hmk _ _ h1
    exact congrArg Subtype.val h2

theorem bridgeFacts : BridgeFacts V :=
  ⟨homology_equiv, cohomology_equiv, vanish_iff, top_cyclic⟩

end F1.Bridge
