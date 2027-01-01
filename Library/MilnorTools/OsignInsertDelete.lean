/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ShellingOrder
public import Library.MilnorTools.BrOfLe
public import Library.ParkingComplex.Step52.Shared
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The trace formula of Hopf for a complex, and the Euler number of a shelling

HAND PROOF of `LCTRO.unitProof_TRO`. `X` is a finite complex on an ordered set, and `g` is a permutation of the vertices that keeps `X`. The chains are over `ℚ`.
1. `osign_delete`. Deletion of a vertex changes the orientation sign of `g` on a face by the ratio of the two position signs. This is a count of inversions. So the action of `g` on the chains commutes with the boundary (`chain_commute`). The boundary has the square zero, because two deletions in the two orders have opposite signs (`bd_squared`).
2. So `g` acts on the cycles, the boundaries and the homology. The trace is additive on exact sequences (`trace_exact`). The alternating sum of the traces on the homology is then the alternating sum of the traces on the chains (`hopf`); the boundary terms cancel.
3. `gC_trace`. The trace on the chains is the sum of the orientation signs of the faces `s` with `g(s) = s`.
4. `fixed_weight`. For such a face the sign of the permutation of its vertices, with `(-1)^(|s| + 1)`, is `-(-1)^r`, where `r` is the number of the orbits of `g` in `s`.
5. `pieces_in_K`, `union_in_fixed`. The fixed faces correspond to the sets of orbits whose union is a face. So the alternating sum is the reduced Euler number of the complex `K X g` of these sets (`chains_orbits`).

HAND PROOF of `LCTRE.unitProof_TRE`. Let `F_1, …, F_t` be a shelling of `X` with facets of dimension `d`.
6. `new_iff_interval`. The faces of `F_k` that are not in an earlier facet are the interval from the restriction `R_k` to `F_k`. Here `R_k` is the set of the vertices `v` with `F_k - v` in an earlier facet.
7. `sum_by_new`, `interval_sum`. Each face is new for exactly one `k`. The signed sum over an interval is zero, unless `R_k = F_k`, and then it is `(-1)^d`. So the reduced Euler number is `(-1)^d` times the number of the `k` with `R_k = F_k`.

The other lemmas put the parking complex on its vertex type (`Xc`), and show that its homology is zero above the number of the vertices.

FIDELITY STATEMENT. This is a support file. It states no printed result. Step 2 is the known trace formula of Hopf, and step 7 is a known property of shellings.
-/

namespace LCTRO

open Finset Classical

noncomputable section

def IsCx {V : Type} (X : Finset (Finset V)) : Prop := ∀ σ ∈ X, ∀ τ, τ ⊆ σ → τ ∈ X

def Fc (V : Type) (X : Finset (Finset V)) (k : ℕ) : Type := {s : Finset V // s ∈ X ∧ s.card = k}

instance (V : Type) [Fintype V] (X : Finset (Finset V)) (k : ℕ) : Fintype (Fc V X k) := by
  unfold Fc; infer_instance

def bcoef {V : Type} [LinearOrder V] (σ τ : Finset V) : ℚ :=
  if τ ⊆ σ ∧ τ.card + 1 = σ.card then ∑ x ∈ σ \ τ, (-1 : ℚ) ^ (σ.filter (fun y => y < x)).card else 0

def bd (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) :
    (Fc V X (k + 1) → ℚ) →ₗ[ℚ] (Fc V X k → ℚ) :=
  (Matrix.of (fun (τ : Fc V X k) (σ : Fc V X (k + 1)) => bcoef σ.1 τ.1)).mulVecLin

def osign {V : Type} [LinearOrder V] (g : Equiv.Perm V) (s : Finset V) : ℚ :=
  (-1 : ℚ) ^ ((s ×ˢ s).filter (fun p => p.1 < p.2 ∧ g p.2 < g p.1)).card

def gC {V : Type} [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (g : Equiv.Perm V) (k : ℕ) :
    (Fc V X k → ℚ) →ₗ[ℚ] (Fc V X k → ℚ) :=
  (Matrix.of (fun (τ : Fc V X k) (σ : Fc V X k) =>
    if τ.1 = σ.1.map g.toEmbedding then osign g σ.1 else 0)).mulVecLin

def Z (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) : (k : ℕ) → Submodule ℚ (Fc V X k → ℚ)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (bd V X k)

def B (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) : Submodule ℚ (Fc V X k → ℚ) :=
  LinearMap.range (bd V X k)

def H (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) : Type :=
  (Z V X k) ⧸ (Submodule.comap (Z V X k).subtype (B V X k))

instance (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) : AddCommGroup (H V X k) := by
  unfold H; infer_instance

instance (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) : Module ℚ (H V X k) := by
  unfold H; infer_instance

def hcls (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (k : ℕ) (z : Z V X k) : H V X k :=
  Submodule.Quotient.mk (p := Submodule.comap (Z V X k).subtype (B V X k)) z

def orbit {V : Type} [Fintype V] (g : Equiv.Perm V) (v : V) : Finset V := Finset.univ.filter (fun u => g.SameCycle v u)

def atoms {V : Type} [Fintype V] (X : Finset (Finset V)) (g : Equiv.Perm V) : Finset (Finset V) :=
  (Finset.univ.image (orbit g)).filter (fun O => O ∈ X)

def U {V : Type} (A : Finset (Finset V)) : Finset V := A.biUnion id

def K {V : Type} [Fintype V] (X : Finset (Finset V)) (g : Equiv.Perm V) : Finset (Finset (Finset V)) :=
  (atoms X g).powerset.filter (fun A => U A ∈ X)

def rchiK {V : Type} [Fintype V] (X : Finset (Finset V)) (g : Equiv.Perm V) : ℚ :=
  ∑ A ∈ K X g, -((-1 : ℚ) ^ A.card)

def UNIT_TRO : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (g : Equiv.Perm V),
    IsCx X → (∀ σ ∈ X, σ.map g.toEmbedding ∈ X) →
    (∃ φ : (k : ℕ) → (H V X k →ₗ[ℚ] H V X k),
      ∀ (k : ℕ) (z z' : Z V X k), (z' : Fc V X k → ℚ) = gC X g k z → φ k (hcls V X k z) = hcls V X k z') ∧
    ∀ φ : (k : ℕ) → (H V X k →ₗ[ℚ] H V X k),
      (∀ (k : ℕ) (z z' : Z V X k), (z' : Fc V X k → ℚ) = gC X g k z → φ k (hcls V X k z) = hcls V X k z') →
      ∑ k ∈ Finset.range (Fintype.card V + 1), (-1 : ℚ) ^ (k + 1) * LinearMap.trace ℚ (H V X k) (φ k) = rchiK X g

end

end LCTRO

namespace HXTROAux

open Finset LCTRO Classical

noncomputable section

variable {V : Type} [LinearOrder V]

private def posSign (s : Finset V) (x : V) : ℚ :=
  (-1 : ℚ) ^ (s.filter (· < x)).card

private def pairSign (g : Equiv.Perm V) (x y : V) : ℚ :=
  if x < y ∧ g y < g x then -1 else 1

private theorem pow_filter {T : Type*} (s : Finset T) (p : T → Prop) [DecidablePred p] :
    (-1 : ℚ) ^ (s.filter p).card = ∏ x ∈ s, if p x then -1 else 1 := by
  rw [← Finset.prod_filter]
  simp

private theorem osign_prod (g : Equiv.Perm V) (s : Finset V) :
    osign g s = ∏ x ∈ s, ∏ y ∈ s, pairSign g x y := by
  rw [osign, pow_filter, Finset.prod_product]
  rfl

private theorem posSign_erase_mul (s : Finset V) {x : V} (hx : x ∈ s) (y : V) :
    (if x < y then (-1 : ℚ) else 1) * posSign (s.erase x) y = posSign s y := by
  simp only [posSign, pow_filter]
  exact Finset.mul_prod_erase s (fun a => if a < y then (-1 : ℚ) else 1) hx

private theorem osign_insert_delete (g : Equiv.Perm V) (s : Finset V) (x : V) (hx : x ∉ s) :
    osign g (insert x s) * posSign ((insert x s).map g.toEmbedding) (g x) =
      posSign (insert x s) x * osign g s := by
  classical
  simp only [osign_prod, Finset.prod_insert hx, Finset.prod_mul_distrib, posSign,
    pow_filter, Finset.prod_map, Equiv.toEmbedding_apply]
  simp only [Finset.prod_insert hx, lt_self_iff_false, if_false, one_mul,
    show pairSign g x x = 1 by simp [pairSign]]
  have h : (∏ y ∈ s, pairSign g x y) * (∏ y ∈ s, pairSign g y x) *
      (∏ y ∈ s, if g y < g x then (-1 : ℚ) else 1) =
      ∏ y ∈ s, if y < x then (-1 : ℚ) else 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro y hy
    have hn : y ≠ x := fun h => hx (h ▸ hy)
    have hgn := g.injective.ne hn
    rcases lt_or_gt_of_ne hn with h₁ | h₁ <;> rcases lt_or_gt_of_ne hgn with h₂ | h₂ <;>
      simp [pairSign, h₁, h₂, not_lt_of_gt, *]
  linear_combination (∏ a ∈ s, ∏ b ∈ s, pairSign g a b) * h

private theorem osign_delete (g : Equiv.Perm V) (s : Finset V) {x : V} (hx : x ∈ s) :
    osign g s * posSign (s.map g.toEmbedding) (g x) =
      posSign s x * osign g (s.erase x) := by
  simpa only [Finset.insert_erase hx] using
    osign_insert_delete g (s.erase x) x (Finset.notMem_erase x s)

private theorem bcoef_sum (s t : Finset V) (hc : t.card + 1 = s.card) :
    bcoef s t = ∑ x ∈ s, if t = s.erase x then posSign s x else 0 := by
  classical
  by_cases ht : t ⊆ s
  · rw [bcoef, if_pos ⟨ht, hc⟩]
    have he : s \ t = s.filter (fun x => x ∉ t) := by ext; simp
    rw [he, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    have hh : x ∉ t ↔ t = s.erase x := by
      constructor
      · intro h
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          exact Finset.mem_erase.mpr ⟨fun hxy => h (hxy ▸ hy), ht hy⟩
        · rw [Finset.card_erase_of_mem hx]; omega
      · rintro rfl
        exact Finset.notMem_erase _ _
    simp only [hh, posSign]
  · rw [bcoef, if_neg (by tauto)]
    symm
    apply Finset.sum_eq_zero
    intro x _
    apply if_neg
    rintro rfl
    exact ht (Finset.erase_subset _ _)

variable [Fintype V] {X : Finset (Finset V)}

private def faceVec (X : Finset (Finset V)) (k : ℕ) (s : Finset V) (t : Fc V X k) : ℚ :=
  if t.val = s then 1 else 0

private theorem faceVec_single {k} (σ : Fc V X k) :
    faceVec X k σ.val = Pi.single σ 1 := by
  classical
  funext t
  by_cases ht : t = σ
  · subst t; simp [faceVec]
  · have hn : t.val ≠ σ.val := fun e => ht (Subtype.ext e)
    simp [faceVec, hn, Pi.single_eq_of_ne ht]

private theorem bd_face {k : ℕ} {s : Finset V} (hs : s ∈ X) (hc : s.card = k+1) :
    bd V X k (faceVec X (k+1) s) =
      ∑ x ∈ s, posSign s x • faceVec X k (s.erase x) := by
  classical
  let σ : Fc V X (k+1) := ⟨s, hs, hc⟩
  rw [show faceVec X (k+1) s = Pi.single σ 1 from faceVec_single σ]
  unfold bd
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  funext τ
  simp only [Matrix.col_apply, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceVec, σ]
  change bcoef s τ.val = _
  rw [bcoef_sum _ _ (by rw [τ.property.2, hc])]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

private theorem gC_face (g : Equiv.Perm V) {k : ℕ} {s : Finset V} (hs : s ∈ X) (hc : s.card = k) :
    gC X g k (faceVec X k s) = osign g s • faceVec X k (s.map g.toEmbedding) := by
  classical
  let σ : Fc V X k := ⟨s, hs, hc⟩
  rw [show faceVec X k s = Pi.single σ 1 from faceVec_single σ]
  unfold gC
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  funext τ
  simp only [Matrix.col_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, faceVec, σ]
  change (if τ.val = s.map g.toEmbedding then osign g s else 0) = _
  split_ifs <;> simp

private theorem face_ext {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {a b : (Fc V X k → ℚ) →ₗ[ℚ] M}
    (h : ∀ s : Fc V X k, a (faceVec X k s.val) = b (faceVec X k s.val)) : a = b := by
  classical
  apply (Pi.basisFun ℚ (Fc V X k)).ext
  intro s
  simpa only [faceVec_single, Pi.basisFun_apply] using h s

private theorem chain_commute (g : Equiv.Perm V) (hX : IsCx X)
    (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X) (k : ℕ) :
    bd V X k ∘ₗ gC X g (k+1) = gC X g k ∘ₗ bd V X k := by
  classical
  apply face_ext
  intro σ
  have hs := σ.property.1
  have hc := σ.property.2
  simp only [LinearMap.comp_apply, gC_face g hs hc, bd_face hs hc, map_smul, map_sum,
    bd_face (hg _ hs) (by simpa using hc), Finset.sum_map, Equiv.toEmbedding_apply,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hcard : (σ.val.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hc]; omega
  rw [gC_face g (hX _ hs _ (Finset.erase_subset _ _)) hcard, smul_smul, smul_smul,
    osign_delete g _ hx, Finset.map_erase] <;> rfl

private theorem delete_anticommute (s : Finset V) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (h : x ≠ y) : posSign s x * posSign (s.erase x) y =
      -(posSign s y * posSign (s.erase y) x) := by
  have h₁ := posSign_erase_mul s hx y
  have h₂ := posSign_erase_mul s hy x
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp [hlt, not_lt_of_gt hlt] at h₁ h₂
    rw [← h₁, ← h₂]; ring
  · simp [hlt, not_lt_of_gt hlt] at h₁ h₂
    rw [← h₁, ← h₂]; ring

private theorem bd_squared (hX : IsCx X) (k : ℕ) : bd V X k ∘ₗ bd V X (k+1) = 0 := by
  classical
  apply face_ext
  intro σ
  have hs := σ.property.1
  have hc := σ.property.2
  change bd V X k (bd V X (k+1) (faceVec X _ σ.val)) = 0
  rw [bd_face hs hc, map_sum]
  funext t
  let F (x y : V) : ℚ := if x = y then 0 else
    (posSign σ.val x * posSign (σ.val.erase x) y) * faceVec X k ((σ.val.erase x).erase y) t
  have hr : ∀ x ∈ σ.val, (bd V X k (posSign σ.val x • faceVec X (k+1) (σ.val.erase x))) t =
      ∑ y ∈ σ.val, F x y := by
    intro x hx
    have hcard : (σ.val.erase x).card = k+1 := by rw [Finset.card_erase_of_mem hx, hc]; omega
    rw [map_smul, bd_face (hX _ hs _ (Finset.erase_subset _ _)) hcard]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.add_sum_erase σ.val (F x) hx]
    simp only [F, if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun y hy => by
      rw [if_neg (Finset.mem_erase.mp hy).1.symm, mul_assoc]
  have ha (x) (hx : x ∈ σ.val) (y) (hy : y ∈ σ.val) : F x y = -F y x := by
    by_cases h : x = y
    · subst y; simp [F]
    · have he : (σ.val.erase x).erase y = (σ.val.erase y).erase x := by
        ext a; simp [and_left_comm]
      simp only [F, if_neg h, if_neg (Ne.symm h), delete_anticommute _ hx hy h, he, neg_mul]
  simp only [Finset.sum_apply, Pi.zero_apply]
  rw [Finset.sum_congr rfl hr]
  have htotal : (∑ x ∈ σ.val, ∑ y ∈ σ.val, F x y) =
      -(∑ x ∈ σ.val, ∑ y ∈ σ.val, F x y) := calc
    _ = ∑ x ∈ σ.val, ∑ y ∈ σ.val, -F y x :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ha x hx y hy
    _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith

private theorem gC_trace (g : Equiv.Perm V) (k : ℕ) :
    LinearMap.trace ℚ _ (gC X g k) =
      ∑ s : Fc V X k, if s.val = s.val.map g.toEmbedding then osign g s.val else 0 := by
  classical
  unfold gC
  rw [show ∀ A : Matrix (Fc V X k) (Fc V X k) ℚ, LinearMap.trace ℚ _ A.mulVecLin = A.trace
    from fun A => A.trace_toLin'_eq]
  rfl

private theorem trace_exact {A D E : Type*}
    [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (i : A →ₗ[ℚ] D) (p : D →ₗ[ℚ] E) (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (a : A →ₗ[ℚ] A) (d : D →ₗ[ℚ] D) (e : E →ₗ[ℚ] E)
    (ha : ∀ x, i (a x) = d (i x)) (he : ∀ x, p (d x) = e (p x)) :
    LinearMap.trace ℚ D d = LinearMap.trace ℚ A a + LinearMap.trace ℚ E e := by
  obtain ⟨j, hj⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hj' (x) : j (i x) = x := LinearMap.congr_fun hj x
  have hs' (x) : p (s x) = x := LinearMap.congr_fun hs x
  have hpi (x) : p (i x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [← hex]
    exact ⟨x, rfl⟩
  let r := j ∘ₗ (LinearMap.id - s ∘ₗ p)
  have hr (x) : r (i x) = x := by simp [r, hpi, hj']
  have hdecomp : d = i ∘ₗ (a ∘ₗ r) + (d ∘ₗ s) ∘ₗ p := by
    ext x
    have hm : x - s (p x) ∈ LinearMap.range i := by
      rw [hex, LinearMap.mem_ker, map_sub, hs', sub_self]
    obtain ⟨z, hz⟩ := hm
    change d x = i (a (j (x - s (p x)))) + d (s (p x))
    rw [← hz, hj', ha, hz, map_sub, sub_add_cancel]
  rw [hdecomp, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' p]
  congr 1
  · congr 1
    ext x
    change a (r (i x)) = a x
    rw [hr]
  · congr 1
    ext x
    change p (d (s x)) = e x
    rw [he, hs']

section Homology

variable (g : Equiv.Perm V) (hX : IsCx X) (hg : ∀ s ∈ X, s.map g.toEmbedding ∈ X)

include hX hg in
private theorem bd_gC (k) (u : Fc V X (k+1) → ℚ) :
    bd V X k (gC X g (k+1) u) = gC X g k (bd V X k u) :=
  LinearMap.congr_fun (chain_commute g hX hg k) u

include hX hg in
private theorem keepZ (k) {u : Fc V X k → ℚ} (hu : u ∈ Z V X k) : gC X g k u ∈ Z V X k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ k =>
    change bd V X k u = 0 at hu
    change bd V X k (gC X g (k+1) u) = 0
    rw [bd_gC g hX hg, hu, map_zero]

include hX hg in
private theorem keepB (k) {u : Fc V X k → ℚ} (hu : u ∈ B V X k) : gC X g k u ∈ B V X k := by
  obtain ⟨v, rfl⟩ := hu
  exact ⟨_, bd_gC g hX hg k v⟩

private def zMap (k) : Z V X k →ₗ[ℚ] Z V X k := (gC X g k).restrict (fun _ h => keepZ g hX hg k h)

private def bMap (k) : B V X k →ₗ[ℚ] B V X k := (gC X g k).restrict (fun _ h => keepB g hX hg k h)

private abbrev rel (k) := Submodule.comap (Z V X k).subtype (B V X k)

private def hMap (k) : H V X k →ₗ[ℚ] H V X k :=
  (rel (X := X) k).mapQ (rel (X := X) k) (zMap g hX hg k)
    (fun _ h => keepB g hX hg k h)

include hX in
private theorem boundary_cycle (k : ℕ) : B V X k ≤ Z V X k := by
  cases k with
  | zero => exact le_top
  | succ k =>
    rintro _ ⟨v, rfl⟩
    exact LinearMap.congr_fun (bd_squared hX k) v

private theorem trace_zMap (k : ℕ) (f : H V X k →ₗ[ℚ] H V X k)
    (hf : ∀ z : Z V X k, f (hcls V X k z) = hcls V X k (zMap g hX hg k z)) :
    LinearMap.trace ℚ _ (zMap g hX hg k) =
      LinearMap.trace ℚ _ (bMap g hX hg k) + LinearMap.trace ℚ _ f := by
  let i := Submodule.inclusion (boundary_cycle hX k)
  let p : Z V X k →ₗ[ℚ] H V X k := (rel (X := X) k).mkQ
  letI : FiniteDimensional ℚ (H V X k) := by unfold H; infer_instance
  apply trace_exact i p (Submodule.inclusion_injective _) (rel (X := X) k).mkQ_surjective
  · rw [show LinearMap.ker p = rel (X := X) k from Submodule.ker_mkQ _]
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact b.property
    · intro hz
      exact ⟨⟨z.val, hz⟩, Subtype.ext rfl⟩
  · intro x; rfl
  · intro x; exact (hf x).symm

private theorem trace_chain_succ (k : ℕ) :
    LinearMap.trace ℚ _ (gC X g (k+1)) =
      LinearMap.trace ℚ _ (zMap g hX hg (k+1)) + LinearMap.trace ℚ _ (bMap g hX hg k) := by
  apply trace_exact (Z V X (k+1)).subtype (bd V X k).rangeRestrict Subtype.val_injective
      (LinearMap.range_eq_top.mp (bd V X k).range_rangeRestrict)
  · rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]; rfl
  · intro x; rfl
  · intro x; exact Subtype.ext (bd_gC g hX hg k x)

private theorem trace_chain_zero :
    LinearMap.trace ℚ _ (gC X g 0) = LinearMap.trace ℚ _ (zMap g hX hg 0) := by
  let e : Z V X 0 ≃ₗ[ℚ] (Fc V X 0 → ℚ) := Submodule.topEquiv
  rw [← LinearMap.trace_conj' (zMap g hX hg 0) e]
  congr 1

include hX hg in
private theorem hopf (φ : (k : ℕ) → H V X k →ₗ[ℚ] H V X k)
    (hf : ∀ k (z z' : Z V X k), (z' : Fc V X k → ℚ) = gC X g k z →
      φ k (hcls V X k z) = hcls V X k z') :
    ∑ k ∈ range (Fintype.card V + 1), (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (φ k) =
      ∑ k ∈ range (Fintype.card V + 1), (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (gC X g k) := by
  have hz (k) := trace_zMap g hX hg k (φ k) (fun z => hf k z _ rfl)
  have ht (n : ℕ) :
      ∑ k ∈ range (n+1), (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (gC X g k) =
      (∑ k ∈ range (n+1), (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (φ k)) +
        (-1 : ℚ) ^ (n+1) * LinearMap.trace ℚ _ (bMap g hX hg n) := by
    induction n with
    | zero => simp [trace_chain_zero g hX hg, hz]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun k =>
        (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (φ k)), ih, trace_chain_succ g hX hg,
          hz (n+1), pow_succ (-1 : ℚ) (n+1)]
      ring
  let n := Fintype.card V
  haveI : IsEmpty (Fc V X (n+1)) := ⟨fun s => by
    have := s.val.card_le_univ
    have hc := s.property.2
    change s.val.card = Fintype.card V + 1 at hc
    omega⟩
  have hb : ∀ b : B V X n, b = 0 := by
    rintro ⟨u, v, rfl⟩
    have hv : v = 0 := Subsingleton.elim _ _
    apply Subtype.ext
    simp [hv]
  have hbm : bMap g hX hg n = 0 := LinearMap.ext (fun x => hb _)
  simpa only [hbm, map_zero, mul_zero, add_zero] using (ht n).symm

end Homology

private theorem mem_orbit (g : Equiv.Perm V) (x y : V) :
    y ∈ orbit g x ↔ g.SameCycle x y := by simp [orbit]

private theorem orbit_eq_iff (g : Equiv.Perm V) (x y : V) :
    orbit g x = orbit g y ↔ g.SameCycle x y := by
  constructor
  · intro h
    apply (mem_orbit g x y).mp
    rw [h, mem_orbit]
  · intro h
    ext a
    rw [mem_orbit, mem_orbit]
    exact ⟨fun z => h.symm.trans z, h.trans⟩

private theorem invariant_iff (g : Equiv.Perm V) (s : Finset V) :
    s = s.map g.toEmbedding ↔ ∀ x, g x ∈ s ↔ x ∈ s := by
  constructor
  · intro h x
    calc
      g x ∈ s ↔ g x ∈ s.map g.toEmbedding := by rw [← h]
      _ ↔ _ := Finset.mem_map' g.toEmbedding
  · intro h
    ext x
    simpa only [Finset.mem_map_equiv, Equiv.apply_symm_apply] using h (g.symm x)

private theorem orbit_subset (g : Equiv.Perm V) {s : Finset V} (hs : s = s.map g.toEmbedding)
    {x : V} (hx : x ∈ s) : orbit g x ⊆ s := by
  intro y hy
  obtain ⟨n, rfl⟩ := ((mem_orbit g x y).mp hy).exists_nat_pow_eq
  clear hy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ((invariant_iff g s).mp hs _).mpr ih

private theorem pieces_in_K (g : Equiv.Perm V) (hX : IsCx X) {s : Finset V} (hs : s ∈ X)
    (hf : s = s.map g.toEmbedding) :
    U (s.image (orbit g)) = s ∧ s.image (orbit g) ∈ K X g := by
  have he : U (s.image (orbit g)) = s := by
    ext y
    simp only [U, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
      exact orbit_subset g hf hx hy
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, (mem_orbit g y y).mpr Equiv.Perm.SameCycle.rfl⟩
  refine ⟨he, ?_⟩
  simp only [K, Finset.mem_filter, Finset.mem_powerset, he]
  refine ⟨?_, hs⟩
  intro O hO
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
  simp only [atoms, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨x, rfl⟩, hX _ hs _ (orbit_subset g hf hx)⟩

private theorem union_in_fixed (g : Equiv.Perm V) {A : Finset (Finset V)} (hA : A ∈ K X g) :
    U A ∈ X ∧ U A = (U A).map g.toEmbedding ∧ (U A).image (orbit g) = A := by
  have h : A ⊆ atoms X g ∧ U A ∈ X := by simpa only [K, Finset.mem_filter, Finset.mem_powerset] using hA
  have ha (O) (hO : O ∈ A) : ∃ x, orbit g x = O := by
    have h' := h.1 hO
    simp only [atoms, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at h'
    exact h'.1
  have hm (x) : x ∈ U A ↔ orbit g x ∈ A := by
    constructor
    · intro hx
      simp only [U, Finset.mem_biUnion, id_eq] at hx
      obtain ⟨O, hO, hxO⟩ := hx
      obtain ⟨a, rfl⟩ := ha O hO
      rwa [← (orbit_eq_iff g a x).mpr ((mem_orbit g a x).mp hxO)]
    · intro hx
      simp only [U, Finset.mem_biUnion, id_eq]
      exact ⟨_, hx, (mem_orbit g x x).mpr Equiv.Perm.SameCycle.rfl⟩
  refine ⟨h.2, (invariant_iff _ _).mpr (fun x => ?_), ?_⟩
  · rw [hm, hm, (orbit_eq_iff g (g x) x).mpr (Equiv.Perm.sameCycle_apply_left.mpr
      Equiv.Perm.SameCycle.rfl)]
  · ext O
    constructor
    · intro hO
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
      exact (hm x).mp hx
    · intro hO
      obtain ⟨x, rfl⟩ := ha O hO
      exact Finset.mem_image_of_mem _ ((hm x).mpr hO)

private theorem sum_by_size (f : Finset V → ℚ) :
    ∑ k ∈ range (Fintype.card V + 1), ∑ s : Fc V X k, f s.val = ∑ s ∈ X, f s := by
  have h (k : ℕ) : ∑ s : Fc V X k, f s.val = ∑ s ∈ X with s.card = k, f s :=
    (Finset.sum_subtype _ (fun s => Finset.mem_filter) f).symm
  simp_rw [h]
  exact Finset.sum_fiberwise_of_maps_to (fun s _ => Finset.mem_range.mpr
    (Nat.lt_succ_of_le s.card_le_univ)) f

private theorem card_image_kernel {I J L : Type*} [DecidableEq J] [DecidableEq L]
    (t : Finset I) (a : I → J) (b : I → L)
    (hab : ∀ x ∈ t, ∀ y ∈ t, a x = a y ↔ b x = b y) :
    (t.image a).card = (t.image b).card := by
  let r (u) (hu : u ∈ t.image a) := (Finset.mem_image.mp hu).choose
  have hr (u) (hu : u ∈ t.image a) : r u hu ∈ t ∧ a (r u hu) = u :=
    (Finset.mem_image.mp hu).choose_spec
  apply Finset.card_bij (fun u hu => b (r u hu))
  · intro u hu
    exact Finset.mem_image_of_mem _ (hr u hu).1
  · intro u hu v hv h
    have e := (hab _ (hr u hu).1 _ (hr v hv).1).mpr h
    simpa only [(hr u hu).2, (hr v hv).2] using e
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hm := Finset.mem_image_of_mem a hx
    exact ⟨_, hm, (hab _ (hr _ hm).1 x hx).mp (hr _ hm).2⟩

private theorem cycle_label_count {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : Equiv.Perm I) (label : I → J) (hl : ∀ x y, label x = label y ↔ p.SameCycle x y) :
    (univ.image label).card = p.cycleFactorsFinset.card + p.supportᶜ.card := by
  classical
  have hi : p.support.image p.cycleOf = p.cycleFactorsFinset := by
    ext c
    constructor
    · rintro hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    · intro hc
      obtain ⟨x, hx⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      exact Finset.mem_image.mpr ⟨x, Equiv.Perm.mem_cycleFactorsFinset_support_le hc hx,
        ((p.eq_cycleOf_of_mem_cycleFactorsFinset_iff c hc x).mpr hx).symm⟩
  have hm : (p.support.image label).card = p.cycleFactorsFinset.card := by
    rw [← hi]
    exact card_image_kernel _ _ _ fun x hx y hy =>
      (hl x y).trans (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support hx hy)
  have hf : (p.supportᶜ.image label).card = p.supportᶜ.card :=
    Finset.card_image_of_injOn fun x hx y _ hxy =>
      ((hl x y).mp hxy).eq_of_left (Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hx))
  have hd : Disjoint (p.support.image label) (p.supportᶜ.image label) := by
    apply Finset.disjoint_left.mpr
    intro z hz₁ hz₂
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz₂
    exact (Finset.mem_compl.mp hy) (((hl y x).mp he).mem_support_iff.mpr hx)
  calc
    (univ.image label).card = ((p.support ∪ p.supportᶜ).image label).card := by simp
    _ = _ := by rw [Finset.image_union, Finset.card_union_of_disjoint hd, hm, hf]

private def signRat : ℤˣ →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)

private theorem signRat_neg : signRat (-1) = -1 := by decide

private theorem weighted_sign {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (p : Equiv.Perm I) (label : I → J) (hl : ∀ x y, label x = label y ↔ p.SameCycle x y) :
    (-1 : ℚ) ^ (Fintype.card I + 1) * signRat p.sign = -((-1 : ℚ) ^ (univ.image label).card) := by
  classical
  have htype : p.cycleType.card = p.cycleFactorsFinset.card := by
    exact Multiset.card_map _ _
  have hcard := cycle_label_count p label hl
  have hc := Finset.card_compl p.support
  have hle := p.support.card_le_univ
  have he : Fintype.card I + 1 + (p.cycleType.sum + p.cycleType.card) =
      2 * p.support.card + ((univ.image label).card + 1) := by
    rw [Equiv.Perm.sum_cycleType, htype]
    omega
  rw [Equiv.Perm.sign_of_cycleType, map_pow, signRat_neg, ← pow_add, he, pow_add,
    pow_mul, pow_succ (-1 : ℚ) (univ.image label).card]
  norm_num

private theorem signRat_fin {n : ℕ} (p : Equiv.Perm (Fin n)) :
    signRat p.sign = ∏ i, ∏ j, pairSign p i j := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_prod, show Finset.Ioi i = univ.filter (i < ·) by ext j; simp, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · have hne := p.injective.ne hij.ne
    rcases lt_or_gt_of_ne hne with h | h <;> simp [pairSign, hij, h, not_lt_of_gt, signRat_neg, *]
  · simp [pairSign, hij]

private theorem fixed_weight (g : Equiv.Perm V) (s : Finset V) (hs : s = s.map g.toEmbedding) :
    (-1 : ℚ) ^ (s.card + 1) * osign g s = -((-1 : ℚ) ^ (s.image (orbit g)).card) := by
  let e := s.orderIsoOfFin (k := s.card) rfl
  let p : Equiv.Perm s := g.subtypePerm ((invariant_iff g s).mp hs)
  let q : Equiv.Perm (Fin s.card) := e.symm.toEquiv.permCongr p
  let a := s.orderEmbOfFin (k := s.card) rfl
  have hag (i) : a (q i) = g (a i) := by
    change ((e (e.symm (p (e i)))) : V) = _
    rw [e.apply_symm_apply]
    rfl
  have ho : osign g s = signRat p.sign := by
    rw [← Equiv.Perm.sign_permCongr e.symm.toEquiv p]
    change osign g s = signRat q.sign
    rw [signRat_fin, osign_prod]
    calc
      _ = ∏ i, ∏ j, pairSign g (a i) (a j) := by
        have hen (f : V → ℚ) : ∏ x ∈ s, f x = ∏ i, f (a i) := calc
          _ = ∏ x ∈ univ.map a.toEmbedding, f x :=
            congrArg (fun t : Finset V => ∏ x ∈ t, f x) (s.map_orderEmbOfFin_univ rfl).symm
          _ = _ := Finset.prod_map _ _ _
        simp_rw [hen]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        apply Finset.prod_congr rfl
        intro j _
        simp only [pairSign, ← hag, a.lt_iff_lt]
  let label (x : s) := orbit g x.val
  have hl (x y : s) : label x = label y ↔ p.SameCycle x y :=
    (orbit_eq_iff g x.val y.val).trans Equiv.Perm.sameCycle_subtypePerm.symm
  have him : univ.image label = s.image (orbit g) := by
    ext O
    simp [label]
  have hw := weighted_sign p label hl
  rw [ho]
  simpa only [Fintype.card_coe, him] using hw

private theorem chains_orbits (g : Equiv.Perm V) (hX : IsCx X) :
    ∑ k ∈ range (Fintype.card V + 1), (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (gC X g k) =
      rchiK X g := by
  let f (s : Finset V) : ℚ := if s = s.map g.toEmbedding then (-1 : ℚ) ^ (s.card+1) * osign g s else 0
  have hd (k) : (-1 : ℚ) ^ (k+1) * LinearMap.trace ℚ _ (gC X g k) =
      ∑ s : Fc V X k, f s.val := by
    rw [gC_trace, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : s.val = s.val.map g.toEmbedding
    · simp only [f, if_pos h, s.property.2]
    · simp only [f, if_neg h, mul_zero]
  simp_rw [hd]
  rw [sum_by_size]
  change (∑ s ∈ X, if s = s.map g.toEmbedding then _ else 0) = _
  rw [← Finset.sum_filter]
  unfold rchiK
  apply Finset.sum_nbij' (fun s => s.image (orbit g)) U
  · intro s hs
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hs
    exact (pieces_in_K g hX h he).2
  · intro A hA
    have h := union_in_fixed g hA
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  · intro s hs
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hs
    exact (pieces_in_K g hX h he).1
  · intro A hA
    exact (union_in_fixed g hA).2.2
  · intro s hs
    exact fixed_weight g s (Finset.mem_filter.mp hs).2

end

end HXTROAux

theorem LCTRO.unitProof_TRO : LCTRO.UNIT_TRO := by
  intro V _ _ X g hX hg
  constructor
  · refine ⟨HXTROAux.hMap g hX hg, ?_⟩
    intro k z z' hz
    have he : z' = HXTROAux.zMap g hX hg k z := Subtype.ext hz
    subst z'
    rfl
  · intro φ hf
    exact (HXTROAux.hopf g hX hg φ hf).trans (HXTROAux.chains_orbits g hX)

namespace LCTRE

open Finset

def rchi {V : Type} (X : Finset (Finset V)) : ℤ := ∑ A ∈ X, -((-1 : ℤ) ^ A.card)

def New {V : Type} {t : ℕ} (F : Fin t → Finset V) (k : Fin t) : Set (Finset V) :=
  {τ | τ ⊆ F k ∧ ∀ j : Fin t, j < k → ¬ τ ⊆ F j}

def IsShelling {V : Type} [DecidableEq V] {t : ℕ} (F : Fin t → Finset V) : Prop :=
  ∀ k : Fin t, 0 < k.val →
    (∃ v ∈ F k, ∃ j : Fin t, j < k ∧ (F k).erase v ⊆ F j) ∧
    ∀ τ, τ ⊆ F k → (∃ j : Fin t, j < k ∧ τ ⊆ F j) →
      ∃ v ∈ F k, τ ⊆ (F k).erase v ∧ ∃ j : Fin t, j < k ∧ (F k).erase v ⊆ F j

open Classical in
noncomputable def Nsph {V : Type} {t : ℕ} (F : Fin t → Finset V) : ℕ :=
  (univ.filter (fun k : Fin t => IsLeast (New F k) (F k))).card

def UNIT_TRE : Prop :=
  ∀ (V : Type) [DecidableEq V] (t : ℕ) (F : Fin t → Finset V) (X : Finset (Finset V)) (d : ℤ),
    0 < t → Function.Injective F → (∀ k, ((F k).card : ℤ) = d + 1) →
    (∀ τ, τ ∈ X ↔ ∃ k, τ ⊆ F k) → IsShelling F →
    rchi X = (((-1 : ℤˣ) ^ d : ℤˣ) : ℤ) * (Nsph F : ℤ)

end LCTRE

namespace HXTREAux

open Finset LCTRE

variable {V : Type} [DecidableEq V] {t : ℕ}

/-- The vertices opposite the ridges covered by earlier facets. -/
noncomputable def restriction (F : Fin t → Finset V) (k : Fin t) : Finset V := by
  classical
  exact (F k).filter (fun v => ∃ j < k, (F k).erase v ⊆ F j)

theorem restriction_subset (F : Fin t → Finset V) (k : Fin t) :
    restriction F k ⊆ F k := by
  classical
  exact filter_subset _ _

theorem new_iff_interval {F : Fin t → Finset V} (hs : IsShelling F)
    (k : Fin t) (τ : Finset V) :
    τ ∈ New F k ↔ τ ∈ Icc (restriction F k) (F k) := by
  classical
  constructor
  · rintro ⟨hτ, hfirst⟩
    refine mem_Icc.mpr ⟨?_, hτ⟩
    intro v hv
    obtain ⟨_, j, hj, he⟩ := mem_filter.mp (show v ∈ restriction F k from hv)
    by_contra hmiss
    exact hfirst j hj ((subset_erase.mpr ⟨hτ, hmiss⟩).trans he)
  · intro h
    obtain ⟨hr, hτ⟩ := mem_Icc.mp h
    refine ⟨hτ, fun j hj hprev => ?_⟩
    have hk : 0 < k.val := lt_of_le_of_lt (Nat.zero_le j.val) hj
    obtain ⟨v, hv, hτv, hcovered⟩ := (hs k hk).2 τ hτ ⟨j, hj, hprev⟩
    have hvr : v ∈ restriction F k := mem_filter.mpr ⟨hv, hcovered⟩
    exact (subset_erase.mp hτv).2 (hr hvr)

theorem restriction_isLeast {F : Fin t → Finset V} (hs : IsShelling F) (k : Fin t) :
    IsLeast (New F k) (restriction F k) := by
  refine ⟨(new_iff_interval hs k _).2 (mem_Icc.mpr ⟨le_rfl, restriction_subset F k⟩), ?_⟩
  intro τ hτ
  exact (mem_Icc.mp ((new_iff_interval hs k τ).1 hτ)).1

theorem exists_first_facet (F : Fin t → Finset V) (τ : Finset V)
    (h : ∃ k, τ ⊆ F k) : ∃ k, τ ∈ New F k := by
  classical
  let s := univ.filter (fun k => τ ⊆ F k)
  obtain ⟨i, hi⟩ := h
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro j hj hjτ
  exact (not_lt_of_ge (s.min'_le j (mem_filter.mpr ⟨mem_univ _, hjτ⟩))) hj

theorem sum_by_new {F : Fin t → Finset V} {X : Finset (Finset V)}
    (hX : ∀ τ, τ ∈ X ↔ ∃ k, τ ⊆ F k) (hs : IsShelling F) :
    rchi X = ∑ k, ∑ τ ∈ Icc (restriction F k) (F k), -((-1 : ℤ) ^ τ.card) := by
  classical
  let B := fun k => Icc (restriction F k) (F k)
  have hcover : X = univ.biUnion B := by
    ext τ
    rw [hX, mem_biUnion]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_first_facet F τ h
      exact ⟨k, mem_univ _, (new_iff_interval hs k τ).1 hk⟩
    · rintro ⟨k, _, hk⟩
      exact ⟨k, (mem_Icc.mp hk).2⟩
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin t))) B := by
    intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro τ hi hj
    have hni := (new_iff_interval hs i τ).2 hi
    have hnj := (new_iff_interval hs j τ).2 hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hnj.2 i h hni.1
    · exact hni.2 j h hnj.1
  unfold rchi
  rw [hcover, sum_biUnion hd]

theorem interval_sum {r f : Finset V} (hrf : r ⊆ f) :
    (∑ τ ∈ Icc r f, -((-1 : ℤ) ^ τ.card)) =
      if r = f then -((-1 : ℤ) ^ f.card) else 0 := by
  classical
  by_cases heq : r = f
  · subst f
    simp
  rw [ite_eq_right heq]
  have hne : (f \ r).Nonempty := nonempty_iff_ne_empty.mpr fun h =>
    heq (Subset.antisymm hrf (sdiff_eq_empty_iff_subset.mp h))
  have hd (a : Finset V) (ha : a ∈ (f \ r).powerset) : Disjoint r a :=
    (disjoint_sdiff_self_left.mono_left (mem_powerset.mp ha)).symm
  have hinj : Set.InjOn (fun a : Finset V => r ∪ a) (↑(f \ r).powerset) := by
    intro a ha b hb hab
    simpa only [union_sdiff_cancel_left (hd a ha), union_sdiff_cancel_left (hd b hb)]
      using congrArg (fun s : Finset V => s \ r) hab
  rw [Icc_eq_image_powerset hrf, sum_image hinj]
  calc
    _ = ∑ a ∈ (f \ r).powerset, -((-1 : ℤ) ^ r.card) * (-1) ^ a.card := by
      refine sum_congr rfl fun a ha => ?_
      rw [card_union_of_disjoint (hd a ha), pow_add, neg_mul]
    _ = 0 := by rw [← mul_sum, sum_powerset_neg_one_pow_card_of_nonempty hne, mul_zero]

theorem facet_sign {n : ℕ} {d : ℤ} (h : (n : ℤ) = d + 1) :
    -((-1 : ℤ) ^ n) = (((-1 : ℤˣ) ^ d : ℤˣ) : ℤ) := by
  have he : (-1 : ℤˣ) ^ n = (-1 : ℤˣ) ^ d * (-1) := by
    rw [← zpow_natCast, h, zpow_add_one]
  have hc : (-1 : ℤ) ^ n = (((-1 : ℤˣ) ^ d : ℤˣ) : ℤ) * (-1) :=
    congrArg (fun u : ℤˣ => (u : ℤ)) he
  rw [hc, mul_neg_one, neg_neg]

end HXTREAux

theorem LCTRE.unitProof_TRE : LCTRE.UNIT_TRE := by
  classical
  intro V _ t F X d _ _ hcard hX hs
  let c : ℤ := (((-1 : ℤˣ) ^ d : ℤˣ) : ℤ)
  calc
    rchi X = ∑ k, ∑ τ ∈ Finset.Icc (HXTREAux.restriction F k) (F k),
        -((-1 : ℤ) ^ τ.card) := HXTREAux.sum_by_new hX hs
    _ = ∑ k : Fin t, if IsLeast (New F k) (F k) then c else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [HXTREAux.interval_sum (HXTREAux.restriction_subset F k),
        (HXTREAux.restriction_isLeast hs k).isLeast_iff_eq, HXTREAux.facet_sign (hcard k)]
      by_cases h : HXTREAux.restriction F k = F k <;> simp [h, c]
    _ = c * (Nsph F : ℤ) := by
      rw [← Finset.sum_filter]
      simp [Nsph, mul_comm]

namespace LTJ

open Finset F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The vertex type of `CPF(W)`: its vertices (the `v` with `{v}` a face of `cpf`), as a subtype (finite, linearly ordered). -/
abbrev Vt (Q : CoxFactor) : Type := {v : CPFVtx Q.B // v ∈ verts (cpf Q.cs Q.chi)}

open Classical in
/-- `CPF(W)` on its vertex type: the sets of vertices whose image in `CPFVtx` is a face of `cpf`. -/
noncomputable def Xc (Q : CoxFactor) : Finset (Finset (Vt Q)) :=
  (Finset.univ : Finset (Finset (Vt Q))).filter (fun s => s.map (Function.Embedding.subtype _) ∈ cpf Q.cs Q.chi)

/-- `φ` is the family of maps induced on the reduced rational homology `H k = H~_(k-1)(CPF(W); ℚ)` by the permutation `g`
of the vertices (TRO's characterisation: `φ k [z] = [z']` whenever `z'` is the image chain of the cycle `z`). -/
def Induced (Q : CoxFactor) (g : Equiv.Perm (Vt Q))
    (φ : (k : ℕ) → (LCTRO.H (Vt Q) (Xc Q) k →ₗ[ℚ] LCTRO.H (Vt Q) (Xc Q) k)) : Prop :=
  ∀ (k : ℕ) (z z' : LCTRO.Z (Vt Q) (Xc Q) k), (z' : LCTRO.Fc (Vt Q) (Xc Q) k → ℚ) = LCTRO.gC (Xc Q) g k z →
    φ k (LCTRO.hcls (Vt Q) (Xc Q) k z) = LCTRO.hcls (Vt Q) (Xc Q) k z'

/-- [G1], the named input: for every finite irreducible Coxeter system with a colouring, of rank `n = |B|`, the reduced
rational homology of `CPF(W)` is `0` in every degree `k - 1` other than `n - 1` (`H k` with `k` vertices per chain). -/
def G1 : Prop :=
  ∀ (Q : CoxFactor) (k : ℕ), k ≠ Fintype.card Q.B → Subsingleton (LCTRO.H (Vt Q) (Xc Q) k)

end LTJ

namespace HXLTJAux

open Finset F1 F16 F18 LTJ Classical

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem mem_xc {Q : CoxFactor} {s : Finset (Vt Q)} :
    s ∈ Xc Q ↔ s.map (Function.Embedding.subtype _) ∈ cpf Q.cs Q.chi := by
  unfold Xc; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem xc_isCx (Q : CoxFactor) : LCTRO.IsCx (Xc Q) := by
  intro σ hσ τ hτ
  rw [mem_xc] at hσ ⊢
  exact (cpf_isComplex Q.cs Q.chi).2 _ hσ _ (Finset.map_subset_map.mpr hτ)

theorem sub_verts (Q : CoxFactor) (σ : Finset (Vt Q)) :
    σ.map (Function.Embedding.subtype _) ⊆ verts (cpf Q.cs Q.chi) := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
  exact y.2

/-- a face of `cpf` lies in the vertex set -/
theorem face_sub_verts (Q : CoxFactor) {s : Finset (CPFVtx Q.B)} (hs : s ∈ cpf Q.cs Q.chi) :
    s ⊆ verts (cpf Q.cs Q.chi) := by
  intro x hx
  unfold verts
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_biUnion.mpr ⟨s, hs, hx⟩, ?_⟩
  exact (cpf_isComplex Q.cs Q.chi).2 _ hs _ (Finset.singleton_subset_iff.mpr hx)

end HXLTJAux

namespace HXLTJAux

open Finset F1 F16 F18 LTJ Classical

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem trace_zero_of_sub {M : Type*} [AddCommGroup M] [Module ℚ M] [Subsingleton M] (f : M →ₗ[ℚ] M) :
    LinearMap.trace ℚ M f = 0 := by
  have : f = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
  rw [this, map_zero]

theorem H_sub_of_gt (Q : CoxFactor) (k : ℕ) (hk : Fintype.card (Vt Q) < k) :
    Subsingleton (LCTRO.H (Vt Q) (Xc Q) k) := by
  haveI hE : IsEmpty (LCTRO.Fc (Vt Q) (Xc Q) k) := by
    unfold LCTRO.Fc
    exact ⟨fun s => by
      have h1 := Finset.card_le_univ s.1
      have h2 := s.2.2
      omega⟩
  haveI hP : Subsingleton (LCTRO.Fc (Vt Q) (Xc Q) k → ℚ) := ⟨fun a b => funext fun x => isEmptyElim x⟩
  haveI hZ : Subsingleton (LCTRO.Z (Vt Q) (Xc Q) k) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  unfold LCTRO.H
  constructor
  intro a b
  induction a using Submodule.Quotient.induction_on
  induction b using Submodule.Quotient.induction_on
  congr 1
  exact Subsingleton.elim _ _

theorem tre_hyps {V : Type} [LinearOrder V] (K : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V)
    (h : SHL.IsShelling K N Fc) :
    Function.Injective (fun k : Fin N => Fc k) ∧ (∀ k : Fin N, ((Fc k).card : ℤ) = dim K + 1) ∧
      (∀ τ, τ ∈ K ↔ ∃ k : Fin N, τ ⊆ Fc k) ∧ LCTRE.IsShelling (fun k : Fin N => Fc k) := by
  obtain ⟨_, hgen, hcard, hpair⟩ := h
  refine ⟨?_, fun k => hcard k k.2, ?_, ?_⟩
  · intro a b hab
    simp only at hab
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (hpair a b hlt b.2).1 hab
    · exact (hpair b a hlt a.2).1 hab.symm
  · intro τ
    rw [hgen]
    constructor
    · rintro ⟨i, hi, h⟩; exact ⟨⟨i, hi⟩, h⟩
    · rintro ⟨k, h⟩; exact ⟨k, k.2, h⟩
  · intro k hk
    simp only
    constructor
    · obtain ⟨_, k', hk', _, x, hx, hkx⟩ := hpair 0 k hk k.2
      refine ⟨x, hx, ⟨k', by omega⟩, Fin.lt_iff_val_lt_val.mpr hk', ?_⟩
      rw [← hkx]
      exact Finset.inter_subset_left
    · rintro τ hτ ⟨j, hj, hτj⟩
      obtain ⟨_, k', hk', hsub, x, hx, hkx⟩ := hpair j k (Fin.lt_iff_val_lt_val.mp hj) k.2
      refine ⟨x, hx, ?_, ⟨k', by omega⟩, Fin.lt_iff_val_lt_val.mpr hk', ?_⟩
      · rw [← hkx]
        intro y hy
        exact Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mpr ⟨hτj hy, hτ hy⟩), hτ hy⟩
      · rw [← hkx]
        exact Finset.inter_subset_left

end HXLTJAux
