/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step73.RootApi
public import Library.ParkingComplex.Step73.Canon

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# At most one branch node among the canonical simple roots

HAND PROOF. (1) `no_two_branch`: a connected Coxeter graph of a finite group has at most one node with three or more neighbours. Suppose that `k ≠ k'`
are two such nodes. The graph has no cycle. Take the path between them. Each of `k`, `k'` has two neighbours outside the path; the four are different,
because a common neighbour of `k` and `k'` lies on the path. Let `v` be the sum of the four simple roots plus twice the sum over the path. The sum
over the path has norm at most `1`, because each edge contributes at most `-1` (`form_path_le`), and its product with each of the four roots is at
most `-1/2`. So `B(v, v) ≤ 4 + 4 - 8 = 0`, but `v ≠ 0`, against positive definiteness. (2) `para_one_branch`: by `canon_simple_conj` the canonical
simple roots of the stabiliser of a subspace are `x α_k`, `k ∈ K`. The form is invariant, so a canonical root that is not orthogonal to three others
gives a node `k` with three neighbours. So two such roots are equal by (1).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F73.Tripod

open F1 F16

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- An edge of `coxeterGraph M` carries `B(α_i, α_j) ≤ -1/2` for finite `W` (`M i j ≥ 3`, finite). -/
private theorem form_adj_le [Finite W] (cs : CoxeterSystem M W) {i j : B} (h : (coxeterGraph M).Adj i j) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) ≤ -1 / 2 := by
  simp only [coxeterGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hij, h2⟩ := h
  have h2' : M i j ≠ 2 := by
    rcases h2 with h2 | h2
    · exact h2
    · rwa [M.symmetric]
  have h0 : M i j ≠ 0 := F16.Glue.coxeterMatrix_ne_zero cs i j
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  have h3 : (3 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (by omega : 3 ≤ M i j)
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
  have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h3
  have hge : 0 ≤ Real.pi / (M i j : ℝ) := div_nonneg Real.pi_pos.le (by linarith)
  have hc : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi hge (by linarith [Real.pi_pos]) hle
  rw [Real.cos_pi_div_three] at hc
  linarith

private theorem list_sum_nonpos' : ∀ {l : List ℝ}, (∀ y ∈ l, y ≤ 0) → l.sum ≤ 0
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.sum_cons]
    have ha : a ≤ 0 := hl a (by simp)
    have ht : t.sum ≤ 0 := list_sum_nonpos' fun y hy => hl y (by simp [hy])
    linarith

/-- A list of nonpositive reals sums to at most each of its members. -/
private theorem list_sum_le_of_mem : ∀ {l : List ℝ}, (∀ y ∈ l, y ≤ 0) → ∀ {x : ℝ}, x ∈ l → l.sum ≤ x
  | [], _, _, hx => by simp at hx
  | a :: t, hl, x, hx => by
    rw [List.sum_cons]
    have ha : a ≤ 0 := hl a (by simp)
    have ht' : ∀ y ∈ t, y ≤ 0 := fun y hy => hl y (by simp [hy])
    have ht : t.sum ≤ 0 := list_sum_nonpos' ht'
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · have := list_sum_le_of_mem ht' hx
      linarith

private theorem list_sum_nonneg' : ∀ {l : List ℝ}, (∀ y ∈ l, 0 ≤ y) → 0 ≤ l.sum
  | [], _ => by simp
  | a :: t, hl => by
    rw [List.sum_cons]
    have ha : 0 ≤ a := hl a (by simp)
    have ht : 0 ≤ t.sum := list_sum_nonneg' fun y hy => hl y (by simp [hy])
    linarith

/-- A list of nonnegative reals sums to at least each of its members. -/
private theorem le_list_sum_of_mem : ∀ {l : List ℝ}, (∀ y ∈ l, 0 ≤ y) → ∀ {x : ℝ}, x ∈ l → x ≤ l.sum
  | [], _, _, hx => by simp at hx
  | a :: t, hl, x, hx => by
    rw [List.sum_cons]
    have ha : 0 ≤ a := hl a (by simp)
    have ht' : ∀ y ∈ t, 0 ≤ y := fun y hy => hl y (by simp [hy])
    have ht : 0 ≤ t.sum := list_sum_nonneg' ht'
    rcases List.mem_cons.1 hx with rfl | hx
    · linarith
    · have := le_list_sum_of_mem ht' hx
      linarith

private theorem form_list_sum (v : B →₀ ℝ) (l : List B) :
    F16.CoxeterMatrix.geometricForm M v (l.map simpleRoot).sum =
      (l.map fun i => F16.CoxeterMatrix.geometricForm M v (simpleRoot i)).sum := by
  rw [map_list_sum, List.map_map]
  rfl

private theorem list_sum_apply (l : List B) (k : B) :
    (l.map simpleRoot).sum k = (l.map fun i => (simpleRoot i : B →₀ ℝ) k).sum := by
  rw [← Finsupp.applyAddHom_apply, map_list_sum, List.map_map]
  rfl

private theorem simpleRoot_apply_nonneg (i k : B) : 0 ≤ (simpleRoot i : B →₀ ℝ) k := by
  classical
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The path vector `Σ_{i on a path} α_i` has `B(P, P) ≤ 1` (each edge contributes `≤ -1`). -/
private theorem form_path_le [Finite W] (cs : CoxeterSystem M W) :
    ∀ {u v : B} (q : (coxeterGraph M).Walk u v), q.IsPath →
      F16.CoxeterMatrix.geometricForm M (q.support.map simpleRoot).sum (q.support.map simpleRoot).sum ≤ 1
  | _, _, SimpleGraph.Walk.nil, _ => by
    simp [F16.Glue.geometricForm_simpleRoot_self]
  | a, _, SimpleGraph.Walk.cons (v := b) h q, hq => by
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    obtain ⟨hq', ha⟩ := hq
    have hP := form_path_le cs q hq'
    rw [SimpleGraph.Walk.support_cons, List.map_cons, List.sum_cons]
    have hcross : F16.CoxeterMatrix.geometricForm M (simpleRoot a) (q.support.map simpleRoot).sum ≤ -1 / 2 := by
      rw [form_list_sum]
      refine (list_sum_le_of_mem ?_ (List.mem_map.2 ⟨b, q.start_mem_support, rfl⟩)).trans (form_adj_le cs h)
      intro y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact RootApi.form_simpleRoot_nonpos a i (fun hai => ha (hai ▸ hi))
    have hsym := F16.Glue.geometricForm_comm (M := M) (q.support.map simpleRoot).sum (simpleRoot a)
    simp only [map_add, LinearMap.add_apply]
    rw [F16.Glue.geometricForm_simpleRoot_self]
    linarith

/-- A vertex `l` off a walk, adjacent to a vertex `x` on it: `B(α_l, P) ≤ -1/2`. -/
private theorem form_leaf_le [Finite W] (cs : CoxeterSystem M W) {a c : B} (q : (coxeterGraph M).Walk a c)
    {l x : B} (hl : l ∉ q.support) (hx : x ∈ q.support) (hadj : (coxeterGraph M).Adj l x) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot l) (q.support.map simpleRoot).sum ≤ -1 / 2 := by
  rw [form_list_sum]
  refine (list_sum_le_of_mem ?_ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans (form_adj_le cs hadj)
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
  exact RootApi.form_simpleRoot_nonpos l i (fun h => hl (h ▸ hi))

/-- In the (acyclic) Coxeter graph a neighbour of the start of a path lying on the path is its second vertex. -/
private theorem adj_mem_support_eq_snd [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {a c : B}
    (q : (coxeterGraph M).Walk a c) (hq : q.IsPath) {l : B} (hl : (coxeterGraph M).Adj a l)
    (hls : l ∈ q.support) : l = q.snd := by
  have hacyc := F16.Glue.coxeterGraph_isAcyclic cs
  have e : (⟨q.takeUntil l hls, hq.takeUntil hls⟩ : (coxeterGraph M).Path a l) = SimpleGraph.Path.singleton hl :=
    (hacyc.subsingleton_path a l).elim _ _
  have e' : q.takeUntil l hls = SimpleGraph.Walk.cons hl SimpleGraph.Walk.nil := congrArg Subtype.val e
  have hspec := q.take_spec hls
  rw [e'] at hspec
  rw [← hspec]
  simp

/-- In the (acyclic) Coxeter graph a common neighbour of the two ends of a path lies on the path. -/
private theorem common_nbr_mem_support [Finite W] (cs : CoxeterSystem M W) {a c : B}
    (q : (coxeterGraph M).Walk a c) (hq : q.IsPath) (hac : a ≠ c) {l : B}
    (h1 : (coxeterGraph M).Adj a l) (h2 : (coxeterGraph M).Adj l c) : l ∈ q.support := by
  have hacyc := F16.Glue.coxeterGraph_isAcyclic cs
  have hp : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)).IsPath := by
    simp [SimpleGraph.Walk.cons_isPath_iff, h1.ne, h2.ne, hac]
  have e : (⟨_, hp⟩ : (coxeterGraph M).Path a c) = ⟨q, hq⟩ := (hacyc.subsingleton_path a c).elim _ _
  have e' : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil) :
      (coxeterGraph M).Walk a c) = q := congrArg Subtype.val e
  rw [← e']
  simp

/-- A vertex of degree `≥ 3` has two distinct neighbours off a path starting at it. -/
private theorem exists_two_leaves [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) {a c : B}
    (q : (coxeterGraph M).Walk a c) (hq : q.IsPath) (h3 : 3 ≤ {j | (coxeterGraph M).Adj a j}.ncard) :
    ∃ l₁ l₂, l₁ ≠ l₂ ∧ (coxeterGraph M).Adj a l₁ ∧ (coxeterGraph M).Adj a l₂ ∧
      l₁ ∉ q.support ∧ l₂ ∉ q.support := by
  have hint : ({j | (coxeterGraph M).Adj a j} ∩ {j | j ∈ q.support}).ncard ≤ 1 := by
    rw [Set.ncard_le_one (Set.toFinite _)]
    intro x hx y hy
    rw [adj_mem_support_eq_snd cs q hq hx.1 hx.2, adj_mem_support_eq_snd cs q hq hy.1 hy.2]
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard {j | (coxeterGraph M).Adj a j} {j | j ∈ q.support}
    (Set.toFinite _)
  have h2 : 1 < ({j | (coxeterGraph M).Adj a j} \ {j | j ∈ q.support}).ncard := by omega
  obtain ⟨l₁, l₂, h1, h2, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).1 h2
  exact ⟨l₁, l₂, hne, h1.1, h2.1, h1.2, h2.2⟩

/-- **No two branch nodes** (finite `W`, connected Coxeter graph): two distinct nodes of degree `≥ 3` give the
test vector `v = Σ_leaves α + 2 Σ_path α` with `B(v, v) ≤ 0`, against positive definiteness. -/
private theorem no_two_branch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hconn : (coxeterGraph M).Connected) {k k' : B} (hkk : k ≠ k')
    (hk : 3 ≤ {j | (coxeterGraph M).Adj k j}.ncard) (hk' : 3 ≤ {j | (coxeterGraph M).Adj k' j}.ncard) :
    False := by
  obtain ⟨w⟩ := hconn.preconnected k k'
  obtain ⟨p, hp⟩ := w.toPath
  obtain ⟨l₁, l₂, h12, ha1, ha2, hn1, hn2⟩ := exists_two_leaves cs p hp hk
  obtain ⟨l₃, l₄, h34, ha3, ha4, hn3', hn4'⟩ := exists_two_leaves cs p.reverse hp.reverse hk'
  have hn3 : l₃ ∉ p.support := by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hn3'
  have hn4 : l₄ ∉ p.support := by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hn4'
  have hd : ∀ x y, (coxeterGraph M).Adj k x → (coxeterGraph M).Adj k' y → x ∉ p.support → x ≠ y := by
    intro x y hx hy hxs hxy
    subst hxy
    exact hxs (common_nbr_mem_support cs p hp hkk hx hy.symm)
  have h13 := hd _ _ ha1 ha3 hn1
  have h14 := hd _ _ ha1 ha4 hn1
  have h23 := hd _ _ ha2 ha3 hn2
  have h24 := hd _ _ ha2 ha4 hn2
  have hks : k ∈ p.support := p.start_mem_support
  have hk's : k' ∈ p.support := p.end_mem_support
  have c1 := form_leaf_le cs p hn1 hks ha1.symm
  have c2 := form_leaf_le cs p hn2 hks ha2.symm
  have c3 := form_leaf_le cs p hn3 hk's ha3.symm
  have c4 := form_leaf_le cs p hn4 hk's ha4.symm
  have hPP := form_path_le cs p hp
  have s1 := F16.Glue.geometricForm_comm (M := M) (p.support.map simpleRoot).sum (simpleRoot l₁)
  have s2 := F16.Glue.geometricForm_comm (M := M) (p.support.map simpleRoot).sum (simpleRoot l₂)
  have s3 := F16.Glue.geometricForm_comm (M := M) (p.support.map simpleRoot).sum (simpleRoot l₃)
  have s4 := F16.Glue.geometricForm_comm (M := M) (p.support.map simpleRoot).sum (simpleRoot l₄)
  have o12 := RootApi.form_simpleRoot_nonpos (M := M) l₁ l₂ h12
  have o21 := RootApi.form_simpleRoot_nonpos (M := M) l₂ l₁ h12.symm
  have o13 := RootApi.form_simpleRoot_nonpos (M := M) l₁ l₃ h13
  have o31 := RootApi.form_simpleRoot_nonpos (M := M) l₃ l₁ h13.symm
  have o14 := RootApi.form_simpleRoot_nonpos (M := M) l₁ l₄ h14
  have o41 := RootApi.form_simpleRoot_nonpos (M := M) l₄ l₁ h14.symm
  have o23 := RootApi.form_simpleRoot_nonpos (M := M) l₂ l₃ h23
  have o32 := RootApi.form_simpleRoot_nonpos (M := M) l₃ l₂ h23.symm
  have o24 := RootApi.form_simpleRoot_nonpos (M := M) l₂ l₄ h24
  have o42 := RootApi.form_simpleRoot_nonpos (M := M) l₄ l₂ h24.symm
  have o34 := RootApi.form_simpleRoot_nonpos (M := M) l₃ l₄ h34
  have o43 := RootApi.form_simpleRoot_nonpos (M := M) l₄ l₃ h34.symm
  have d1 := F16.Glue.geometricForm_simpleRoot_self (M := M) l₁
  have d2 := F16.Glue.geometricForm_simpleRoot_self (M := M) l₂
  have d3 := F16.Glue.geometricForm_simpleRoot_self (M := M) l₃
  have d4 := F16.Glue.geometricForm_simpleRoot_self (M := M) l₄
  have hv0 : simpleRoot l₁ + simpleRoot l₂ + simpleRoot l₃ + simpleRoot l₄ +
      (2 : ℝ) • (p.support.map simpleRoot).sum ≠ 0 := by
    intro h0
    have hk0 := congrArg (fun f : B →₀ ℝ => f k) h0
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hk0
    have hPk : 1 ≤ (p.support.map simpleRoot).sum k := by
      rw [list_sum_apply]
      have hmem : (simpleRoot k : B →₀ ℝ) k ∈ p.support.map fun i => (simpleRoot i : B →₀ ℝ) k :=
        List.mem_map.2 ⟨k, hks, rfl⟩
      refine le_trans ?_ (le_list_sum_of_mem ?_ hmem)
      · unfold simpleRoot
        simp
      · intro y hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact simpleRoot_apply_nonneg i k
    have := simpleRoot_apply_nonneg l₁ k
    have := simpleRoot_apply_nonneg l₂ k
    have := simpleRoot_apply_nonneg l₃ k
    have := simpleRoot_apply_nonneg l₄ k
    linarith
  have hpos := F16.Glue.geometricForm_pos cs _ hv0
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hpos
  linarith

/-- A canonical simple root `σ(x) α_k` non-orthogonal to `≥ 3` other canonical simple roots: `k` has `≥ 3`
neighbours in `coxeterGraph M` (`σ(x)` preserves `B`). -/
private theorem three_le_degree [Fintype B] (cs : CoxeterSystem M W) (x : W) (K : Set B) (k : B)
    (h3 : 3 ≤ {c | c ∈ (⇑(F16.CoxeterSystem.geometricRepresentation cs x)) '' (simpleRoot '' K) ∧
      c ≠ F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot k) ∧
      F16.CoxeterMatrix.geometricForm M (F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot k)) c ≠ 0}.ncard) :
    3 ≤ {j | (coxeterGraph M).Adj k j}.ncard := by
  refine h3.trans ((Set.ncard_le_ncard
    (t := (fun j => F16.CoxeterSystem.geometricRepresentation cs x (simpleRoot j)) '' {j | (coxeterGraph M).Adj k j})
    ?_ ((Set.toFinite _).image _)).trans (Set.ncard_image_le (Set.toFinite _)))
  rintro c ⟨⟨_, ⟨j, -, rfl⟩, rfl⟩, hne, hB⟩
  refine ⟨j, ?_, rfl⟩
  have hjk : k ≠ j := by
    rintro rfl
    exact hne rfl
  rw [F16.Glue.geometricForm_geometricRepresentation] at hB
  change (coxeterGraph M).Adj k j
  simp only [coxeterGraph, SimpleGraph.fromRel_adj]
  exact ⟨hjk, Or.inl (fun h2 => hB ((RootApi.form_simpleRoot_eq_zero_iff k j hjk).2 h2))⟩

theorem para_one_branch [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (U : Submodule ℝ (B →₀ ℝ)) (b b' : B →₀ ℝ)
    (hb : b ∈ canonSimple cs (fixer cs U)) (hb' : b' ∈ canonSimple cs (fixer cs U))
    (h3 : 3 ≤ {c | c ∈ canonSimple cs (fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard)
    (h3' : 3 ≤ {c | c ∈ canonSimple cs (fixer cs U) ∧ c ≠ b' ∧ F16.CoxeterMatrix.geometricForm M b' c ≠ 0}.ncard) :
    b = b' := by
  classical
  obtain ⟨x, K, -, hcs⟩ := Canon.canon_simple_conj cs U
  rw [hcs] at hb hb' h3 h3'
  obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hb
  obtain ⟨_, ⟨k', -, rfl⟩, rfl⟩ := hb'
  by_cases hkk : k = k'
  · rw [hkk]
  exact (no_two_branch cs hirr.2 hkk (three_le_degree cs x K k h3) (three_le_degree cs x K k' h3')).elim

end F73.Tripod
