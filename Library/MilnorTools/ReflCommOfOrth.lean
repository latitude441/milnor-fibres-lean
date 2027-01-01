/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ConnectedOfCentre

@[expose] public section

/-!
# Type `D_n`: the root system, and the order of the product of the simple reflections

HAND PROOF.
1. (`dv_gram`, `dv_indep`, `dv_span`, `realizes_D`) Let `α_i = e_i - e_(i+1)` for `i < n-1` and `α_(n-1) = e_(n-2) + e_(n-1)` in `ℤⁿ`. Their inner products are the entries of the Cartan matrix of `D_n`; this is a check of cases. They are linearly independent and span `ℝⁿ`. The vectors of square length 2 in the lattice of the integer vectors with even sum are the `±e_i ± e_j`, and this set is stable under the reflections of its elements. So it is a root system with the simple roots `α_i`.
2. (`refl_comm_of_orth`) The reflections in two orthogonal roots commute.
3. (`word_order_independent`) Let one element of a group be given for each node of a finite forest, such that elements of nodes that are not adjacent commute. Then the order of the product of all the elements does not depend on the order of the factors. Proof by induction on the number of nodes. Take a node `a` with at most one neighbour `b`. A cyclic rotation of the factors does not change the order of the product. The element of `a` commutes with all other elements but the one of `b`. So it can be moved next to the element of `b`, on a fixed side, and the two can be replaced by their product (`absorb_leaf`). The product of the two still commutes with all elements that commute with both.
4. (`cox_order_indep`) The diagram of `D_n` is a tree. So steps 2 and 3 show that all products of the `n` simple reflections have the same order.

FIDELITY. This is a support file. It states no printed result.
-/

open scoped InnerProductSpace

open FOLDU THMRED

namespace DNPOS

section Order

variable {ι : Type*} [DecidableEq ι]

theorem swap_product_order {G : Type*} [Group G] (x y : G) : orderOf (x * y) = orderOf (y * x) :=
  (show SemiconjBy y (x * y) (y * x) by simp [SemiconjBy, mul_assoc]).orderOf_eq y

theorem absorb_leaf {G : Type*} [Group G] (f : ι → G) (D : Finset ι) {a b : ι}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    (hcomm : ∀ j ∈ D, j ≠ a → j ≠ b → Commute (f a) (f j))
    (l : List ι) (hn : l.Nodup) (hl : ∀ i, i ∈ l ↔ i ∈ D) :
    ∃ t : List ι, t.Nodup ∧ (∀ i, i ∈ t ↔ i ∈ D.erase a) ∧
      orderOf ((l.map f).prod) = orderOf ((t.map (fun j => if j = b then f b * f a else f j)).prod) := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ((hl b).mpr hb)
  have hrot := List.perm_append_comm (l₁ := u) (l₂ := b :: v)
  have hn' : (b :: (v ++ u)).Nodup := hrot.nodup_iff.mp hn
  have hm' (i) : i ∈ b :: (v ++ u) ↔ i ∈ D := hrot.mem_iff.symm.trans (hl i)
  have hmem : a ∈ v ++ u := (List.mem_cons.mp ((hm' a).mpr ha)).resolve_left hab
  obtain ⟨p, t, hsplit⟩ := List.append_of_mem hmem
  rw [hsplit] at hn'
  simp only [hsplit] at hm'
  have hb' := (List.nodup_cons.mp hn').1
  obtain ⟨hp, hat, hdis⟩ := List.nodup_append'.mp (List.nodup_cons.mp hn').2
  have hap : a ∉ p := fun h => hdis h (List.mem_cons_self ..)
  have hat' := List.nodup_cons.mp hat
  have hbfree : b ∉ p ++ t := by grind
  refine ⟨b :: (p ++ t), List.nodup_cons.mpr ⟨hbfree, List.nodup_append'.mpr
    ⟨hp, hat'.2, fun _ h1 h2 => hdis h1 (List.mem_cons_of_mem a h2)⟩⟩, ?_, ?_⟩
  · intro j
    simp only [Finset.mem_erase, ← hm', List.mem_append, List.mem_cons]
    grind
  · have hmap : (p ++ t).map (fun j => if j = b then f b * f a else f j) = (p ++ t).map f := by
      apply List.map_congr_left
      intro j hj
      have hne : j ≠ b := fun h => hbfree (h ▸ hj)
      simp [hne]
    have hc : Commute (f a) (p.map f).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact hcomm j ((hm' j).mp (by simp [hj])) (fun h => hap (h ▸ hj))
        (fun h => hbfree (List.mem_append_left _ (h ▸ hj)))
    calc
      _ = orderOf (((b :: (v ++ u)).map f).prod) := by
        simpa [List.map_append, List.prod_append, mul_assoc] using
          swap_product_order (u.map f).prod ((b :: v).map f).prod
      _ = _ := by
        rw [hsplit, List.map_cons, List.map_cons, hmap]
        simp only [ite_true, List.map_append, List.prod_append, List.prod_cons, List.map_cons]
        rw [← mul_assoc (p.map f).prod, ← hc.eq, mul_assoc]
        simp only [mul_assoc]

/-- `r` is the relation of adjacent nodes. Each non-empty set of nodes has a node with at most one neighbour in the set. -/
theorem word_order_independent {G : Type*} [Group G] (r : ι → ι → Prop)
    (hleaf : ∀ D : Finset ι, D.Nonempty → ∃ a ∈ D, ∀ j ∈ D, ∀ k ∈ D, r a j → r a k → j = k) (hirr : ∀ a, ¬ r a a) (D : Finset ι) :
    ∀ (f : ι → G), (∀ i ∈ D, ∀ j ∈ D, i ≠ j → ¬ r i j → Commute (f i) (f j)) →
    ∀ l t : List ι, l.Nodup → t.Nodup → (∀ i, i ∈ l ↔ i ∈ D) → (∀ i, i ∈ t ↔ i ∈ D) →
    orderOf (l.map f).prod = orderOf (t.map f).prod := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro f hf l t hnl hnt hl ht
    by_cases hsmall : D.card ≤ 1
    · have hperm := (List.perm_ext_iff_of_nodup hnt hnl).mpr (fun i => (ht i).trans (hl i).symm)
      have heq : l.toFinset = D := Finset.ext (by simpa using hl)
      rw [← heq, List.toFinset_card_of_nodup hnl] at hsmall
      cases l with
      | nil => rw [List.perm_nil.mp hperm]
      | cons i l =>
        cases l with
        | nil => rw [List.perm_singleton.mp hperm]
        | cons j l => simp at hsmall
    obtain ⟨a, ha, hleaf'⟩ := hleaf D (Finset.card_pos.mp (by omega))
    obtain ⟨b, hb, hab, hnb⟩ : ∃ b ∈ D, a ≠ b ∧ ∀ j ∈ D, r a j → j = b := by
      by_cases h : ∃ b ∈ D, r a b
      · obtain ⟨b, hb, hne⟩ := h
        exact ⟨b, hb, fun h0 => hirr a (by nth_rewrite 2 [h0]; exact hne), fun j hj hadj => hleaf' j hj b hb hadj hne⟩
      · obtain ⟨b, hb, hab⟩ : ∃ b ∈ D, a ≠ b := by
          by_contra! hsingle
          have hsub : D ⊆ {a} := fun j hj => Finset.mem_singleton.mpr (hsingle j hj).symm
          exact hsmall (by simpa using Finset.card_le_card hsub)
        exact ⟨b, hb, hab, fun j hj hadj => (h ⟨j, hj, hadj⟩).elim⟩
    have hc (j) (hj : j ∈ D) (hja : j ≠ a) (hjb : j ≠ b) : Commute (f a) (f j) :=
      hf a ha j hj hja.symm (fun hadj => hjb (hnb j hj hadj))
    obtain ⟨l', hnl', hl', heql⟩ := absorb_leaf f D ha hb hab hc l hnl hl
    obtain ⟨t', hnt', ht', heqt⟩ := absorb_leaf f D ha hb hab hc t hnt ht
    refine heql.trans (Eq.trans ?_ heqt.symm)
    apply ih (D.erase a) (Finset.erase_ssubset ha) _ _ l' t' hnl' hnt' hl' ht'
    intro i hi j hj hij hne
    obtain ⟨hia, hi⟩ := Finset.mem_erase.mp hi
    obtain ⟨hja, hj⟩ := Finset.mem_erase.mp hj
    have hbase := hf i hi j hj hij hne
    by_cases hib : i = b
    · subst i
      simpa [hij.symm] using hbase.mul_left (hc j hj hja hij.symm)
    by_cases hjb : j = b
    · subst j
      simpa [hib] using hbase.mul_right (hc i hi hia hib).symm
    simpa [hib, hjb] using hbase

end Order

variable (n : ℕ) [hn : Fact (4 ≤ n)]

noncomputable def ev (k : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single k 1

/-- The index `n - j`, for `j = 1, 2, 3`. -/
def ix (j : ℕ) (hj : 1 ≤ j) : Fin n := ⟨n - j, by have := hn.out; omega⟩

/-- `e_i - e_(i+1)` for `i < n - 1` and `e_(n-2) + e_(n-1)` for the last index (indices from `0`). -/
noncomputable def dv (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  if h : i.val + 1 < n then ev n i - ev n ⟨i.val + 1, h⟩ else ev n (ix n 2 (by omega)) + ev n (ix n 1 le_rfl)

omit hn in
theorem ev_apply (k j : Fin n) : ev n k j = if j = k then 1 else 0 := by simp [ev, eq_comm]

omit hn in
theorem inner_ev (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ⟪ev n k, x⟫_ℝ = x k := by simp [ev, EuclideanSpace.inner_single_left]

theorem dv_lt {i : Fin n} (h : i.val + 1 < n) : dv n i = ev n i - ev n ⟨i.val + 1, h⟩ := by unfold dv; rw [dite_eq_left h]

theorem dv_last {i : Fin n} (h : ¬ i.val + 1 < n) : dv n i = ev n (ix n 2 (by omega)) + ev n (ix n 1 le_rfl) := by unfold dv; rw [dite_eq_right h]

set_option maxHeartbeats 6400000 in
theorem dv_gram (i j : Fin n) : ⟪dv n i, dv n j⟫_ℝ = (CartanMatrix.D n i j : ℝ) := by
  have hn := hn.out
  have hi := i.2
  have hj := j.2
  by_cases h1 : i.val + 1 < n <;> by_cases h2 : j.val + 1 < n
  · rw [dv_lt n h1, dv_lt n h2, inner_sub_left, inner_ev, inner_ev]
    simp only [PiLp.sub_apply, ev_apply, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | norm_num
  · rw [dv_lt n h1, dv_last n h2, inner_sub_left, inner_ev, inner_ev]
    simp only [PiLp.add_apply, ev_apply, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, ix]
    split_ifs <;> first | omega | norm_num
  · rw [dv_last n h1, dv_lt n h2, inner_add_left, inner_ev, inner_ev]
    simp only [PiLp.sub_apply, ev_apply, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, ix]
    split_ifs <;> first | omega | norm_num
  · rw [dv_last n h1, dv_last n h2, inner_add_left, inner_ev, inner_ev]
    simp only [PiLp.add_apply, ev_apply, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, ix]
    split_ifs <;> first | omega | norm_num

theorem dv_span : Submodule.span ℝ (Set.range (dv n)) = ⊤ := by
  have hn := hn.out
  set S := Submodule.span ℝ (Set.range (dv n))
  have hS : ∀ i, dv n i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h1 : ev n (ix n 1 le_rfl) ∈ S := by
    have h2 := hS (ix n 1 le_rfl)
    have h3 := hS (ix n 2 (by omega))
    rw [dv_last n (by simp only [ix]; omega)] at h2
    rw [dv_lt n (by simp only [ix]; omega)] at h3
    have h4 : (⟨(ix n 2 (by omega)).val + 1, by simp only [ix]; omega⟩ : Fin n) = ix n 1 le_rfl := by ext; simp only [ix]; omega
    rw [h4] at h3
    have h5 := S.smul_mem (1 / 2 : ℝ) (S.sub_mem h2 h3)
    convert h5 using 1
    module
  have h2 : ∀ j (hj : j < n), ev n ⟨n - 1 - j, by omega⟩ ∈ S := by
    intro j
    induction j with
    | zero => intro _; exact h1
    | succ j ih =>
      intro hj
      have h3 := ih (by omega)
      have h4 := hS ⟨n - 1 - (j + 1), by omega⟩
      rw [dv_lt n (by simp only; omega)] at h4
      have h5 := S.add_mem h4 h3
      have h6 : (⟨n - 1 - (j + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - j, by omega⟩ := by ext; simp only; omega
      rw [h6, sub_add_cancel] at h5
      exact h5
  rw [eq_top_iff]
  intro x _
  have h3 : x = ∑ k, x k • ev n k := by
    ext j
    simp [ev_apply]
  rw [h3]
  refine S.sum_mem fun k _ => S.smul_mem _ ?_
  have := h2 (n - 1 - k.val) (by omega)
  convert this using 2
  ext; simp only; omega

theorem dv_indep : LinearIndependent ℝ (dv n) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank (dv_span n).ge (by simp)

theorem D_nonpos (i j : Fin n) (h : i ≠ j) : CartanMatrix.D n i j ≤ 0 := by
  simp only [CartanMatrix.D, Matrix.of_apply, h, ite_false]; split_ifs <;> omega

/-- The root system. -/
noncomputable def Phi : Set (EuclideanSpace ℝ (Fin n)) := latticeRoots (dv n)

theorem realizes_D : Realizes (fun i j => (CartanMatrix.D n i j : ℝ)) (Phi n) (dv n) := by
  have hn := hn.out
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine realizes_lattice (dv_gram n) (fun i => CartanMatrix.D_diag n i) (D_nonpos n) (dv_indep n) (dv_span n) ?_
  intro p hp
  have step : ∀ i j : Fin n, i.val + 1 = j.val → j.val + 2 ≤ n → (p i ↔ p j) := by
    intro i j h1 h2
    constructor <;> intro h3 <;> refine hp _ _ h3 ?_ <;>
      (simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega)
  have last : ∀ i j : Fin n, i.val + 3 = n → j.val + 1 = n → (p i ↔ p j) := by
    intro i j h1 h2
    constructor <;> intro h3 <;> refine hp _ _ h3 ?_ <;>
      (simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff]; split_ifs <;> omega)
  have all : ∀ k (hk : k + 2 ≤ n), p ⟨0, by omega⟩ ↔ p ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (step _ _ rfl hk)
  have all' : ∀ i : Fin n, p ⟨0, by omega⟩ ↔ p i := by
    intro i
    by_cases h1 : i.val + 2 ≤ n
    · exact all i.val h1
    · exact (all (n - 3) (by omega)).trans (last _ _ (by simp only; omega) (by omega))
  exact fun i j h => (all' j).1 ((all' i).2 h)

theorem refl_dv (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : refl (dv n i) x = x - ⟪dv n i, x⟫_ℝ • dv n i :=
  refl_apply2 (by rw [dv_gram]; simp [CartanMatrix.D_diag]) x

theorem refl_comm_of_orth (i j : Fin n) (h : CartanMatrix.D n i j = 0) : Commute (refl (dv n i)) (refl (dv n j)) := by
  have h1 : ⟪dv n i, dv n j⟫_ℝ = 0 := by rw [dv_gram, h]; simp
  have h2 : ⟪dv n j, dv n i⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1
  ext1 x
  show refl (dv n i) (refl (dv n j) x) = refl (dv n j) (refl (dv n i) x)
  simp only [refl_dv, inner_sub_right, inner_smul_right, h1, h2]
  module

theorem cox_order_indep (l t : List (Fin n)) (hl : IsOrder l) (ht : IsOrder t) : orderOf (coxElt (dv n) l) = orderOf (coxElt (dv n) t) := by
  have hn := hn.out
  refine word_order_independent (fun i j : Fin n => i ≠ j ∧ CartanMatrix.D n i j ≠ 0) ?_ (fun a h => h.1 rfl) Finset.univ _
    (fun i _ j _ hij hr => ?_) l t hl.1 ht.1 (fun i => by simp [hl.2 i]) (fun i => by simp [ht.2 i])
  · intro D hD
    by_cases h1 : ix n 1 le_rfl ∈ D
    · refine ⟨_, h1, fun j _ k _ hj hk => ?_⟩
      have key : ∀ j : Fin n, (ix n 1 le_rfl ≠ j ∧ CartanMatrix.D n (ix n 1 le_rfl) j ≠ 0) → j.val + 3 = n := by
        rintro j ⟨h2, h3⟩
        simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, ix, ne_eq] at h2 h3
        split_ifs at h3 <;> omega
      ext; have := key j hj; have := key k hk; omega
    · refine ⟨D.max' hD, D.max'_mem hD, fun j hj k hk hj' hk' => ?_⟩
      have key : ∀ j ∈ D, (D.max' hD ≠ j ∧ CartanMatrix.D n (D.max' hD) j ≠ 0) → j.val + 1 = (D.max' hD).val := by
        rintro j hj ⟨h2, h3⟩
        have h4 : j.val ≤ (D.max' hD).val := D.le_max' j hj
        have h5 : (D.max' hD).val ≠ n - 1 := fun h0 => h1 (by
          have : ix n 1 le_rfl = D.max' hD := by ext; exact h0.symm
          rw [this]; exact D.max'_mem hD)
        have h6 := (D.max' hD).2
        simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, ne_eq] at h2 h3
        split_ifs at h3 <;> omega
      ext; have := key j hj hj'; have := key k hk hk'; omega
  · refine refl_comm_of_orth n i j ?_
    by_contra h0; exact hr ⟨hij, h0⟩

end DNPOS
