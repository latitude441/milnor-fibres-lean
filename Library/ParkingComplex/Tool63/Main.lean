/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.Bw39
public import Library.ParkingComplex.Step72.Lev

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The labels of a cluster are adjacent to the cluster, from the case without a chain

HAND PROOF. Notation: `c` is the product of the two colour classes, `x_a - c x_a = a`, `U_C(θ)` is
the product of the reflections in the roots of the cluster `C` of level at most `θ` by decreasing
level, `V_C(θ) = U_C(θ)⁻¹ c`, and the label of a root `b` of level `q` is `V_C(q + 1) x_b`. The
first hypothesis (`ClusterPairwise`) is that `x_a` is orthogonal to `b` for `a ≠ b` in `C` with the
level of `b` at most that of `a`. The second (`BaseAdjacent`) is the adjacency of `x_a` with `x_b`
when `p ≤ q + 1`, and with `c x_b` when `p ≥ q + 2`, where `p`, `q` are the levels of `a`, `b`.

(1) `chain_fix_low`: if `a ∈ C` has level at most `θ`, then `a` is in the list of `U_C(θ)`. By the
orthogonality along the list, `U_C(θ) x_a = c x_a`, so `V_C(θ) x_a = x_a`.

(2) `chain_fix_high`: if the level of `a` is more than `θ`, then `x_a` is orthogonal to each root of
the list, so `U_C(θ) x_a = x_a`.

(3) `labelsAdjacent_of_base`: the adjacency relation does not change when one group element acts on
both points. Let `a ∈ C` have level `p`. If `p ≤ q + 1`, apply `V_C(q + 1)` to the first base case;
it fixes `x_a` by (1) and sends `x_b` to the label. If `p ≥ q + 2`, apply `U_C(q + 1)⁻¹` to the
second base case; it fixes `x_a` by (2) and sends `c x_b` to the label.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT63

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def LabelsAdjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ b ∈ aPos cs, ∀ p : ℕ, p ≤ χ.order + 1 → b ∈ lev χ p →
    ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, labelY cs χ C p b⟩

end Inputs

section Inputs2

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterPairwise [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a b : B →₀ ℝ, a ∈ C → b ∈ C → a ≠ b → ∀ p q : ℕ,
    p ≤ χ.order + 1 → q ≤ p → a ∈ lev χ p → b ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ a) b = 0

def BaseAdjacent [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ χ.order + 1 → a ∈ lev χ p → b ∈ lev χ q →
    (p ≤ q + 1 → mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, xv χ b⟩) ∧
      (q + 2 ≤ p → mixedAdj cs χ ω k ⟨a, xv χ a⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)⟩)

end Inputs2

section Label

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

private lemma cluster_subset_aPos [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    {χ : Bicolouring cs} {C : Finset (B →₀ ℝ)} (hC : IsCluster χ C) :
    C ⊆ aPos cs := by
  have h1 := hC.1
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset] at h1
  exact h1.1

private lemma pairwise_filter {α : Type*} {R : α → α → Prop} (p : α → Bool) :
    ∀ {l : List α}, l.Pairwise R → (l.filter p).Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    cases hpa : p a <;> simp only [List.filter, hpa]
    · exact pairwise_filter p h.2
    · exact List.pairwise_cons.mpr ⟨fun b hb => h.1 b (List.mem_filter.mp hb).1,
        pairwise_filter p h.2⟩

private lemma pairwise_reverse_range : ∀ n : ℕ, ((List.range n).reverse).Pairwise (fun i j => j < i)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact List.pairwise_cons.mpr
      ⟨fun j hj => List.mem_range.mp (List.mem_reverse.mp hj), pairwise_reverse_range n⟩

private lemma pairwise_of_nodup {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b) → l.Pairwise R
  | [], _, _ => List.Pairwise.nil
  | a :: l, hn, h => by
    rw [List.nodup_cons] at hn
    refine List.pairwise_cons.mpr ⟨fun b hb => h a (by simp) b (List.mem_cons_of_mem _ hb) ?_,
      pairwise_of_nodup hn.2 (fun x hx y hy hxy =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)⟩
    rintro rfl
    exact hn.1 hb

open Classical in
private noncomputable def levBlock [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) : List (B →₀ ℝ) :=
  (C.filter (fun a => a ∈ lev χ i)).toList

private lemma mem_levBlock_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) (a : B →₀ ℝ) :
    a ∈ levBlock χ C i ↔ a ∈ C ∧ a ∈ lev χ i := by
  classical
  unfold levBlock
  simp only [Finset.mem_toList, Finset.mem_filter]

private lemma nodup_levBlock [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) :
    (levBlock χ C i).Nodup := by
  unfold levBlock
  exact Finset.nodup_toList _

private lemma levProd_eq_prod_levBlock [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (i : ℕ) :
    F48.levProd χ C i = ((levBlock χ C i).map (rootRefl cs)).prod := by
  classical
  unfold F48.levProd levBlock
  have hset : @Finset.filter (B →₀ ℝ) (fun a => a ∈ lev χ i) (fun a => Classical.propDecidable _) C =
      C.filter (fun a => a ∈ lev χ i) := by
    ext x
    simp only [Finset.mem_filter]
  exact congrArg (fun s : Finset (B →₀ ℝ) => (s.toList.map (rootRefl cs)).prod) hset

private noncomputable def chainListAux [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) : List ℕ → List (B →₀ ℝ)
  | [] => []
  | i :: is => levBlock χ C i ++ chainListAux χ C is

private lemma prod_chainListAux [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (is : List ℕ) :
    (is.map (F48.levProd χ C)).prod = ((chainListAux χ C is).map (rootRefl cs)).prod := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.prod_cons, chainListAux, List.map_append, List.prod_append,
      levProd_eq_prod_levBlock, ih]

private lemma mem_chainListAux_iff [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (is : List ℕ) (a : B →₀ ℝ) :
    a ∈ chainListAux χ C is ↔ ∃ i ∈ is, a ∈ C ∧ a ∈ lev χ i := by
  induction is with
  | nil => simp [chainListAux]
  | cons i is ih =>
    simp only [chainListAux, List.mem_append, mem_levBlock_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨j, hj, h'⟩)
      · exact ⟨i, Or.inl rfl, h⟩
      · exact ⟨j, Or.inr hj, h'⟩
    · rintro ⟨j, rfl | hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, h⟩

private lemma pairwise_chainListAux [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (hPW : ClusterPairwise cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) :
    ∀ {is : List ℕ}, (∀ i ∈ is, i ≤ χ.order + 1) → is.Pairwise (fun i j => j < i) →
      (chainListAux χ C is).Pairwise (fun a b => CoxeterMatrix.geometricForm M (xv χ a) b = 0)
  | [], _, _ => List.Pairwise.nil
  | i :: is, hbound, hdec => by
    rw [List.pairwise_cons] at hdec
    have hi : i ≤ χ.order + 1 := hbound i (by simp)
    have hbound' : ∀ j ∈ is, j ≤ χ.order + 1 := fun j hj => hbound j (List.mem_cons_of_mem _ hj)
    simp only [chainListAux]
    refine List.pairwise_append.mpr ⟨?_, pairwise_chainListAux cs hM χ hPW C hC hbound' hdec.2, ?_⟩
    · refine pairwise_of_nodup (nodup_levBlock χ C i) fun a ha b hb hab => ?_
      rw [mem_levBlock_iff] at ha hb
      exact hPW C hC a b ha.1 hb.1 hab i i hi le_rfl ha.2 hb.2
    · intro a ha b hb
      rw [mem_levBlock_iff] at ha
      rw [mem_chainListAux_iff] at hb
      obtain ⟨j, hj, hbC, hbj⟩ := hb
      have hji : j < i := hdec.1 j hj
      have hab : a ≠ b := by
        rintro rfl
        have hEq := F72.Lev.lev_unique cs hM χ ha.2 hbj hi (hbound' j hj)
        omega
      exact hPW C hC a b ha.1 hbC hab i j hi (le_of_lt hji) ha.2 hbj

private lemma mixedAdj_translate [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (a b : B →₀ ℝ) (y₁ y₂ : B →₀ ℝ) (h : W)
    (hadj : mixedAdj cs χ ω k ⟨a, y₁⟩ ⟨b, y₂⟩) :
    mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs h y₁⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs h y₂⟩ := by
  obtain ⟨g, i, j, t, s, ht, hs, hv, hw⟩ := hadj
  refine ⟨g * h⁻¹, i, j, t, s, ht, hs, ?_, ?_⟩
  · change CoxeterSystem.geometricRepresentation cs (g * h⁻¹)
        (CoxeterSystem.geometricRepresentation cs h y₁) = t • ω i
    rw [F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
    exact hv
  · change CoxeterSystem.geometricRepresentation cs (g * h⁻¹)
        (CoxeterSystem.geometricRepresentation cs h y₂) =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i))
          (absDk χ k ⟨a, y₁⟩ ⟨b, y₂⟩ - 2)) (ω j)
    rw [F16.Glue.geometricRepresentation_mul_apply,
      F16.Glue.geometricRepresentation_inv_apply_apply]
    exact hw

theorem chain_fix_low [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hPW : ClusterPairwise cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (p θ : ℕ) (hp : p ≤ χ.order + 1) (hpθ : p ≤ θ) (hap : a ∈ lev χ p) :
    CoxeterSystem.geometricRepresentation cs (chainV χ C θ) (xv χ a) = xv χ a := by
  set is := ((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))
  set L := chainListAux χ C is
  have his_mem : ∀ i, i ∈ is ↔ i ≤ χ.order + 1 ∧ i ≤ θ := by
    intro i
    simp only [is, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
    omega
  have hroot : ∀ x ∈ L, x ∈ roots cs := by
    intro x hx
    obtain ⟨_, _, hxC, -⟩ := (mem_chainListAux_iff χ C is x).mp hx
    exact F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hC hxC)
  have hpair : L.Pairwise (fun x y => CoxeterMatrix.geometricForm M (xv χ x) y = 0) :=
    pairwise_chainListAux cs hM χ hPW C hC (fun i hi => ((his_mem i).mp hi).1)
      (pairwise_filter _ (pairwise_reverse_range (χ.order + 2)))
  have haL : a ∈ L := (mem_chainListAux_iff χ C is a).mpr ⟨p, (his_mem p).mpr ⟨hp, hpθ⟩, ha, hap⟩
  have hU : CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) =
      CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ a) := by
    unfold chainU
    rw [prod_chainListAux]
    exact F48.Bw39.fix_xv cs χ L hroot hpair a haL
  unfold chainV
  rw [F16.Glue.geometricRepresentation_mul_apply, ← hU,
    F16.Glue.geometricRepresentation_inv_apply_apply]

theorem chain_fix_high [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hPW : ClusterPairwise cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (p θ : ℕ) (hp : p ≤ χ.order + 1) (hθp : θ < p) (hap : a ∈ lev χ p) :
    CoxeterSystem.geometricRepresentation cs (chainU χ C θ) (xv χ a) = xv χ a := by
  set is := ((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))
  set L := chainListAux χ C is
  have his_mem : ∀ i, i ∈ is ↔ i ≤ χ.order + 1 ∧ i ≤ θ := by
    intro i
    simp only [is, List.mem_filter, List.mem_reverse, List.mem_range, decide_eq_true_eq]
    omega
  have hroot : ∀ b ∈ L, b ∈ roots cs := by
    intro b hb
    obtain ⟨_, _, hbC, -⟩ := (mem_chainListAux_iff χ C is b).mp hb
    exact F48.RootApi.mem_roots_of_mem_aPos cs (cluster_subset_aPos hC hbC)
  have hperp : ∀ b ∈ L, CoxeterMatrix.geometricForm M b (xv χ a) = 0 := by
    intro b hb
    obtain ⟨i, hi, hbC, hbi⟩ := (mem_chainListAux_iff χ C is b).mp hb
    obtain ⟨hi_ord, hi_θ⟩ := (his_mem i).mp hi
    have hip : i < p := lt_of_le_of_lt hi_θ hθp
    have hab : a ≠ b := by
      rintro rfl
      have hEq := F72.Lev.lev_unique cs hM χ hap hbi hp hi_ord
      omega
    rw [F16.Glue.geometricForm_comm]
    exact hPW C hC a b ha hbC hab p i hp (le_of_lt hip) hap hbi
  unfold chainU
  rw [prod_chainListAux]
  exact F48.Bw39.prod_fix_of_perp cs L hroot (xv χ a) hperp

theorem labelsAdjacent_of_base [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hPW : ClusterPairwise cs χ) (hBase : BaseAdjacent cs χ ω k) : LabelsAdjacent cs χ ω k := by
  intro C hC b hb q hq hbq a ha
  have ha_apos : a ∈ aPos cs := cluster_subset_aPos hC ha
  obtain ⟨p, ⟨hp, hap⟩, -⟩ := (F72.Rot.levelsL1_of cs hM χ).2.1 a ha_apos
  rcases le_or_gt p (q + 1) with hpq | hqp
  · have hbase := (hBase a ha_apos b hb p q hp hq hap hbq).1 hpq
    have htr := mixedAdj_translate cs χ ω k a b (xv χ a) (xv χ b) (chainV χ C (q + 1)) hbase
    rwa [chain_fix_low cs hM χ hPW C hC a ha p (q + 1) hp hpq hap] at htr
  · have hbase := (hBase a ha_apos b hb p q hp hq hap hbq).2 (by omega)
    have htr := mixedAdj_translate cs χ ω k a b (xv χ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b))
      (chainU χ C (q + 1))⁻¹ hbase
    have hUfix := chain_fix_high cs hM χ hPW C hC a ha p (q + 1) hp hqp hap
    have hUinv : CoxeterSystem.geometricRepresentation cs (chainU χ C (q + 1))⁻¹ (xv χ a) = xv χ a := by
      have h1 := congrArg (CoxeterSystem.geometricRepresentation cs (chainU χ C (q + 1))⁻¹) hUfix.symm
      rwa [F16.Glue.geometricRepresentation_inv_apply_apply] at h1
    have hY : CoxeterSystem.geometricRepresentation cs (chainU χ C (q + 1))⁻¹
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) =
        labelY cs χ C q b := by
      rw [← F16.Glue.geometricRepresentation_mul_apply]
      rfl
    rwa [hUinv, hY] at htr

end Label

end HXT63
