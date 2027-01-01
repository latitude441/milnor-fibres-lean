/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step49.Basic
public import Library.ParkingComplex.Step49.BaseApi
public import Library.ParkingComplex.Step49.C1Api
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main

@[expose] public section

/-!
# Blocks of a Coxeter system: roots, group elements and compatibility

HAND PROOF. The structure `PD` says that the nodes of a Coxeter system are divided into blocks with label `2` between different blocks, and that
matrix, colours and simple reflections of each block are inherited. The file proves what the product theorem needs. The blocks are orthogonal. A
simple reflection of one block fixes the vectors of the others, so by induction on words each element of the group acts on the blocks as a tuple
`(g_j)` (`tuple_exists`), and each tuple comes from an element (`pelt_act`). The colour products, the Coxeter element, the rotation `R` and the
vectors `x_a` are computed block by block (`prod_block`, `cprod_block`, `rphi_block`, `xv_block`); for `R` one compares the cases of its definition.
So compatibility inside a block is that of the block (`compat_block`). Two roots of different blocks are compatible: a power of `R` sends the first to
a negative simple root of its block, and there the second has coordinate `0` (`compat_cross`). Each almost positive root is in exactly one block
(`aPos_cover`, `block_eq`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F49

namespace ProdApiAuxBlock

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section MapDomain

theorem mapDomain_neg' {B' B : Type} (e : B' → B) (v : B' →₀ ℝ) :
    Finsupp.mapDomain e (-v) = -Finsupp.mapDomain e v := by
  simpa using (Finsupp.lmapDomain ℝ ℝ e).map_neg v

theorem mapDomain_simpleRoot {B' B : Type} (e : B' → B) (i : B') :
    Finsupp.mapDomain e (simpleRoot i) = simpleRoot (e i) := by
  unfold simpleRoot
  exact Finsupp.mapDomain_single

theorem mapDomain_neg_simpleRoot {B' B : Type} (e : B' → B) (i : B') :
    Finsupp.mapDomain e (-simpleRoot i) = -simpleRoot (e i) := by
  rw [mapDomain_neg', mapDomain_simpleRoot]

theorem neg_simpleRoot_eq_single {B : Type} (i : B) : -simpleRoot i = Finsupp.single i (-1 : ℝ) := by
  unfold simpleRoot
  exact (Finsupp.single_neg i 1).symm

theorem mapDomain_eq_single_iff {B' B : Type} {e : B' → B} (he : Function.Injective e) (v : B' →₀ ℝ)
    (i : B) (c : ℝ) (hc : c ≠ 0) :
    Finsupp.mapDomain e v = Finsupp.single i c ↔ ∃ i', e i' = i ∧ v = Finsupp.single i' c := by
  constructor
  · intro hv
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i', rfl⟩ := hi
      refine ⟨i', rfl, ?_⟩
      apply Finsupp.mapDomain_injective he
      rw [hv, Finsupp.mapDomain_single]
    · exfalso
      have h0 := Finsupp.mapDomain_of_notMem_range v i hi
      rw [hv] at h0
      simp at h0
      exact hc h0
  · rintro ⟨i', rfl, rfl⟩
    exact Finsupp.mapDomain_single

theorem mapDomain_eq_simpleRoot_iff {B' B : Type} {e : B' → B} (he : Function.Injective e) (v : B' →₀ ℝ)
    (i : B) : Finsupp.mapDomain e v = simpleRoot i ↔ ∃ i', e i' = i ∧ v = simpleRoot i' := by
  unfold simpleRoot
  exact mapDomain_eq_single_iff he v i 1 one_ne_zero

theorem mapDomain_eq_neg_simpleRoot_iff {B' B : Type} {e : B' → B} (he : Function.Injective e)
    (v : B' →₀ ℝ) (i : B) :
    Finsupp.mapDomain e v = -simpleRoot i ↔ ∃ i', e i' = i ∧ v = -simpleRoot i' := by
  simp only [neg_simpleRoot_eq_single]
  exact mapDomain_eq_single_iff he v i (-1) (by norm_num)

end MapDomain

section Setup

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

structure PD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (pres : ParaPres B W) : Prop where
  gen : ∀ j i, pres.iota j ((pres.Q j).cs.simple i) = cs.simple (pres.e j i)
  mat : ∀ j i i', (pres.Q j).M i i' = M (pres.e j i) (pres.e j i')
  col : ∀ j i, (pres.Q j).chi.colour i = χ.colour (pres.e j i)
  inj : Function.Injective (fun p : Σ j, (pres.Q j).B => pres.e p.1 p.2)
  cross : ∀ j j' i i', j ≠ j' → M (pres.e j i) (pres.e j' i') = 2
  cov : ∀ b, ∃ j i, pres.e j i = b

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {pres : ParaPres B W}

theorem PD.e_inj (h : PD cs χ pres) (j : Fin pres.r) : Function.Injective (pres.e j) := by
  intro i i' hii
  have h2 := @h.inj ⟨j, i⟩ ⟨j, i'⟩ hii
  simpa using h2

theorem PD.e_ne (h : PD cs χ pres) {j k : Fin pres.r} (hjk : j ≠ k) (i : (pres.Q j).B)
    (i' : (pres.Q k).B) : pres.e j i ≠ pres.e k i' := by
  intro hh
  have h2 := @h.inj ⟨j, i⟩ ⟨k, i'⟩ hh
  exact hjk (Sigma.mk.inj_iff.1 h2).1

/-- Different blocks are `B`-orthogonal (`hcross`: `M = 2`, `-cos (π / 2) = 0`). -/
theorem form_cross (h : PD cs χ pres) {j k : Fin pres.r} (hjk : j ≠ k) (i : (pres.Q j).B)
    (v : (pres.Q k).B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M (simpleRoot (pres.e j i)) (Finsupp.mapDomain (pres.e k) v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, hf, hg, add_zero]
  | single a c =>
    rw [Finsupp.mapDomain_single]
    unfold simpleRoot
    rw [F16.Glue.geometricForm_single_single, h.cross j k i a hjk]
    simp

/-- The group action of factor `j` on its own block (`BaseApi.transport_apply`). -/
theorem act_block (h : PD cs χ pres) (j : Fin pres.r) (g : (pres.Q j).G) (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota j g) (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j) (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs g v) :=
  BaseApi.transport_apply cs (pres.Q j).cs (pres.e j) (h.mat j) (pres.iota j) (h.gen j) g v

/-- The group action of factor `k` fixes the block `j ≠ k` (`BaseApi.transport_fix`, `form_cross`). -/
theorem act_other (h : PD cs χ pres) {j k : Fin pres.r} (hjk : k ≠ j) (g : (pres.Q k).G)
    (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (pres.iota k g) (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j) v :=
  BaseApi.transport_fix cs (pres.Q k).cs (pres.e k) (pres.iota k) (h.gen k) _
    (fun i => form_cross h hjk i v) g

/-- A simple reflection `s_{e k i}` fixes the blocks `j ≠ k`. -/
theorem simple_other (h : PD cs χ pres) {j k : Fin pres.r} (hjk : k ≠ j) (i : (pres.Q k).B)
    (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (cs.simple (pres.e k i)) (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j) v := by
  rw [F16.Glue.geometricRepresentation_simple_apply, form_cross h hjk i v]
  simp

/-- The word decomposition: every `u : W` acts on every block `j` as one element `g j` of the factor `j`. -/
theorem tuple_exists (h : PD cs χ pres) (u : W) :
    ∃ g : ∀ j, (pres.Q j).G, ∀ (j : Fin pres.r) (v : (pres.Q j).B →₀ ℝ),
      F16.CoxeterSystem.geometricRepresentation cs u (Finsupp.mapDomain (pres.e j) v) =
        Finsupp.mapDomain (pres.e j)
          (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) v) := by
  refine cs.simple_induction_left (p := fun w => ∃ g : ∀ j, (pres.Q j).G,
    ∀ (j : Fin pres.r) (v : (pres.Q j).B →₀ ℝ),
      F16.CoxeterSystem.geometricRepresentation cs w (Finsupp.mapDomain (pres.e j) v) =
        Finsupp.mapDomain (pres.e j)
          (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) v)) u ?_ ?_
  · refine ⟨fun _ => 1, fun j v => ?_⟩
    rw [F16.Glue.geometricRepresentation_one_apply, F16.Glue.geometricRepresentation_one_apply]
  · rintro w b ⟨g, hg⟩
    obtain ⟨k, i, rfl⟩ := h.cov b
    refine ⟨Function.update g k ((pres.Q k).cs.simple i * g k), fun j v => ?_⟩
    rw [F16.Glue.geometricRepresentation_mul_apply, hg j v]
    by_cases hjk : j = k
    · subst hjk
      rw [Function.update_self,
        BaseApi.transport_simple cs (pres.Q j).cs (pres.e j) (h.mat j) i,
        F16.Glue.geometricRepresentation_mul_apply]
    · rw [Function.update_of_ne hjk, simple_other h (Ne.symm hjk) i]

/-- The element `pelt pres g` acts on block `j` as `g j` (the factors commute: `act_other`). -/
theorem pelt_list (h : PD cs χ pres) (g : ∀ j, (pres.Q j).G) (L : List (Fin pres.r)) (hL : L.Nodup)
    (j : Fin pres.r) (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs ((L.map fun k => pres.iota k (g k)).prod)
        (Finsupp.mapDomain (pres.e j) v) =
      if j ∈ L then Finsupp.mapDomain (pres.e j)
          (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) v)
        else Finsupp.mapDomain (pres.e j) v := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ite_false]
    exact F16.Glue.geometricRepresentation_one_apply cs _
  | cons k L ih =>
    have hk : k ∉ L := (List.nodup_cons.1 hL).1
    have hL' : L.Nodup := (List.nodup_cons.1 hL).2
    rw [List.map_cons, List.prod_cons, F16.Glue.geometricRepresentation_mul_apply, ih hL']
    by_cases hjL : j ∈ L
    · have hkj : k ≠ j := fun hh => hk (hh ▸ hjL)
      rw [ite_eq_left hjL, ite_eq_left (List.mem_cons_of_mem k hjL), act_other h hkj]
    · by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_right hjL, ite_eq_left (List.mem_cons_self), act_block h]
      · have hkj : k ≠ j := fun hh => hjk hh.symm
        have hn : j ∉ k :: L := by
          intro hm
          rcases List.mem_cons.1 hm with hm | hm
          · exact hjk hm
          · exact hjL hm
        rw [ite_eq_right hjL, ite_eq_right hn, act_other h hkj]

theorem pelt_act (h : PD cs χ pres) (g : ∀ j, (pres.Q j).G) (j : Fin pres.r)
    (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (pelt pres g) (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j)
        (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) v) := by
  have h1 : pelt pres g = (((List.finRange pres.r).map fun k => pres.iota k (g k))).prod := by
    unfold pelt
    rw [List.ofFn_eq_map]
  rw [h1, pelt_list h g (List.finRange pres.r) (List.nodup_finRange _) j v,
    ite_eq_left (List.mem_finRange j)]

section Colour

variable [Fintype B]

/-- `σ_W(c_b) E_j = E_j σ_j(c'_b)`: the extra terms of `BaseApi.prod_mapDomain` are the other blocks, orthogonal. -/
theorem prod_block (h : PD cs χ pres) (j : Fin pres.r) (b : Bool) (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j)
        (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs ((pres.Q j).chi.prod b) v) := by
  classical
  rw [BaseApi.prod_mapDomain cs χ (pres.Q j).cs (pres.Q j).chi (pres.e j) (h.e_inj j) (h.mat j)
    (h.col j) b v, sub_eq_self]
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨-, -, hl2⟩ := Finset.mem_filter.1 hl
  obtain ⟨m, i, rfl⟩ := h.cov l
  have hm : m ≠ j := by
    rintro rfl
    exact hl2 i rfl
  rw [form_cross h hm i v]
  simp

theorem cprod_block (h : PD cs χ pres) (j : Fin pres.r) (v : (pres.Q j).B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j)
        (F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs
          ((pres.Q j).chi.prod true * (pres.Q j).chi.prod false) v) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, prod_block h j false v, prod_block h j true,
    F16.Glue.geometricRepresentation_mul_apply]

/-- `R` of `W` on a block is `R` of the factor (the colours are inherited: `hcol`). -/
theorem rphi_block (h : PD cs χ pres) (j : Fin pres.r) (v : (pres.Q j).B →₀ ℝ) :
    Rphi χ (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j) (Rphi (pres.Q j).chi v) := by
  have hinj := h.e_inj j
  have c1 : (∃ i, χ.colour i = false ∧ Finsupp.mapDomain (pres.e j) v = simpleRoot i) ↔
      ∃ i', (pres.Q j).chi.colour i' = false ∧ v = simpleRoot i' := by
    constructor
    · rintro ⟨i, hc, hv⟩
      obtain ⟨i', hi', hv'⟩ := (mapDomain_eq_simpleRoot_iff hinj v i).1 hv
      subst hi'
      exact ⟨i', (h.col j i').trans hc, hv'⟩
    · rintro ⟨i', hc, hv'⟩
      exact ⟨pres.e j i', (h.col j i').symm.trans hc, by rw [hv', mapDomain_simpleRoot]⟩
  have c2 : (∃ i, χ.colour i = true ∧ Finsupp.mapDomain (pres.e j) v = -simpleRoot i) ↔
      ∃ i', (pres.Q j).chi.colour i' = true ∧ v = -simpleRoot i' := by
    constructor
    · rintro ⟨i, hc, hv⟩
      obtain ⟨i', hi', hv'⟩ := (mapDomain_eq_neg_simpleRoot_iff hinj v i).1 hv
      subst hi'
      exact ⟨i', (h.col j i').trans hc, hv'⟩
    · rintro ⟨i', hc, hv'⟩
      exact ⟨pres.e j i', (h.col j i').symm.trans hc, by rw [hv', mapDomain_neg_simpleRoot]⟩
  unfold Rphi
  by_cases h1 : ∃ i', (pres.Q j).chi.colour i' = false ∧ v = simpleRoot i'
  · rw [ite_eq_left (c1.2 h1), ite_eq_left h1, mapDomain_neg']
  · have h1' : ¬ ∃ i, χ.colour i = false ∧ Finsupp.mapDomain (pres.e j) v = simpleRoot i :=
      fun hh => h1 (c1.1 hh)
    by_cases h2 : ∃ i', (pres.Q j).chi.colour i' = true ∧ v = -simpleRoot i'
    · rw [ite_eq_right h1', ite_eq_left (c2.2 h2), ite_eq_right h1, ite_eq_left h2, mapDomain_neg']
    · have h2' : ¬ ∃ i, χ.colour i = true ∧ Finsupp.mapDomain (pres.e j) v = -simpleRoot i :=
        fun hh => h2 (c2.1 hh)
      rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1, ite_eq_right h2]
      exact cprod_block h j v

theorem rphi_iter_block (h : PD cs χ pres) (j : Fin pres.r) (n : ℕ) (v : (pres.Q j).B →₀ ℝ) :
    (Rphi χ)^[n] (Finsupp.mapDomain (pres.e j) v) =
      Finsupp.mapDomain (pres.e j) ((Rphi (pres.Q j).chi)^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, rphi_block h]

/-- Compatibility inside a block is the factor's compatibility. -/
theorem compat_block (h : PD cs χ pres) (j : Fin pres.r) (a b : (pres.Q j).B →₀ ℝ) :
    Compat χ (Finsupp.mapDomain (pres.e j) a) (Finsupp.mapDomain (pres.e j) b) ↔
      Compat (pres.Q j).chi a b := by
  have hinj := h.e_inj j
  constructor
  · rintro ⟨n, i, h1, h2⟩
    rw [rphi_iter_block h] at h1 h2
    obtain ⟨i', hi', h3⟩ := (mapDomain_eq_neg_simpleRoot_iff hinj _ i).1 h1
    subst hi'
    refine ⟨n, i', h3, ?_⟩
    rwa [Finsupp.mapDomain_apply_of_injective hinj] at h2
  · rintro ⟨n, i, h1, h2⟩
    refine ⟨n, pres.e j i, ?_, ?_⟩
    · rw [rphi_iter_block h, h1, mapDomain_neg_simpleRoot]
    · rw [rphi_iter_block h, Finsupp.mapDomain_apply_of_injective hinj]
      exact h2

end Colour

section Roots

variable [Fintype B] [Finite W]

/-- Every element of `Φ_{≥-1}` of a finite Coxeter system is nonzero. -/
theorem aPos_ne_zero' {B' W' : Type} [Group W'] {M' : CoxeterMatrix B'} [Fintype B'] [Finite W']
    (cs' : CoxeterSystem M' W') {a : B' →₀ ℝ} (ha : a ∈ aPos cs') : a ≠ 0 := by
  rcases (F16.mem_aPos cs' a).1 ha with ⟨hr, -⟩ | ⟨i, rfl⟩
  · exact F16.Glue.root_ne_zero cs' hr
  · exact neg_ne_zero.2 (F16.Glue.simpleRoot_ne_zero i)

omit [Finite W] in
/-- Across blocks every root of block `j` is compatible with every vector of block `k ≠ j`
(`C1Api.iterate_neg` in the factor `j`, then the `α_{e j i}`-coordinate of a block-`k` vector is `0`). -/
theorem compat_cross (h : PD cs χ pres) {j k : Fin pres.r} (hjk : j ≠ k) {a : (pres.Q j).B →₀ ℝ}
    (ha : a ∈ aPos (pres.Q j).cs) (b : (pres.Q k).B →₀ ℝ) :
    Compat χ (Finsupp.mapDomain (pres.e j) a) (Finsupp.mapDomain (pres.e k) b) := by
  obtain ⟨n, i, hn⟩ := C1Api.iterate_neg (pres.Q j).cs (pres.Q j).chi a ha
  refine ⟨n, pres.e j i, ?_, ?_⟩
  · rw [rphi_iter_block h, hn, mapDomain_neg_simpleRoot]
  · rw [rphi_iter_block h]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨i', hi'⟩
    exact h.e_ne hjk i i' hi'.symm

/-- `x_a` blockwise (`BaseApi.xv_eq_iff16` on `W` and on the factor, `cprod_block`). -/
theorem xv_block (h : PD cs χ pres) (j : Fin pres.r) (a : (pres.Q j).B →₀ ℝ) :
    xv χ (Finsupp.mapDomain (pres.e j) a) =
      Finsupp.mapDomain (pres.e j) (xv (pres.Q j).chi a) := by
  rw [BaseApi.xv_eq_iff16 cs χ]
  have h2 := (BaseApi.xv_eq_iff16 (pres.Q j).cs (pres.Q j).chi a (xv (pres.Q j).chi a)).1 rfl
  rw [cprod_block h j, ← Finsupp.mapDomain_sub, h2]

/-- `E_j` maps `Φ_{≥-1}` of the factor into `Φ_{≥-1}` of `W` (`BaseApi.mapDomain_mem_aPos`). -/
theorem aPos_mem_block (h : PD cs χ pres) (j : Fin pres.r) {a : (pres.Q j).B →₀ ℝ}
    (ha : a ∈ aPos (pres.Q j).cs) : Finsupp.mapDomain (pres.e j) a ∈ aPos cs :=
  BaseApi.mapDomain_mem_aPos cs (pres.Q j).cs (pres.e j) (h.mat j) a ha

/-- Every root of `Φ_{≥-1}` of `W` is `E_j a'` for a root `a'` of a factor (word decomposition). -/
theorem aPos_cover (h : PD cs χ pres) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    ∃ (j : Fin pres.r) (a' : (pres.Q j).B →₀ ℝ), a' ∈ aPos (pres.Q j).cs ∧
      Finsupp.mapDomain (pres.e j) a' = a := by
  rcases (F16.mem_aPos cs a).1 ha with ⟨hr, hn⟩ | ⟨b, rfl⟩
  · obtain ⟨w, b, rfl⟩ := hr
    obtain ⟨j, i, rfl⟩ := h.cov b
    obtain ⟨g, hg⟩ := tuple_exists h w
    refine ⟨j, F16.CoxeterSystem.geometricRepresentation (pres.Q j).cs (g j) (simpleRoot i), ?_, ?_⟩
    · rw [F16.mem_aPos]
      refine Or.inl ⟨⟨g j, i, rfl⟩, fun i' => ?_⟩
      have h3 := hn (pres.e j i')
      rwa [← mapDomain_simpleRoot (pres.e j) i, hg j,
        Finsupp.mapDomain_apply_of_injective (h.e_inj j)] at h3
    · rw [← hg j, mapDomain_simpleRoot]
  · obtain ⟨j, i, rfl⟩ := h.cov b
    exact ⟨j, -simpleRoot i, (F16.mem_aPos _ _).2 (Or.inr ⟨i, rfl⟩), mapDomain_neg_simpleRoot _ _⟩

omit [Fintype B] [Finite W] in
/-- Roots of different blocks are different: the block index is determined by `E_j a`. -/
theorem block_eq (h : PD cs χ pres) {j k : Fin pres.r} {a : (pres.Q j).B →₀ ℝ}
    {b : (pres.Q k).B →₀ ℝ} (ha : a ∈ aPos (pres.Q j).cs)
    (hab : Finsupp.mapDomain (pres.e j) a = Finsupp.mapDomain (pres.e k) b) : j = k := by
  by_contra hjk
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hcon
    refine aPos_ne_zero' _ ha (Finsupp.ext fun i => ?_)
    by_contra hne
    exact hcon ⟨i, hne⟩
  have h1 : Finsupp.mapDomain (pres.e j) a (pres.e j i) ≠ 0 := by
    rwa [Finsupp.mapDomain_apply_of_injective (h.e_inj j)]
  rw [hab] at h1
  refine h1 (Finsupp.mapDomain_of_notMem_range _ _ ?_)
  rintro ⟨i', hi'⟩
  exact h.e_ne hjk i i' hi'.symm

end Roots

end Setup

end ProdApiAuxBlock

end F49
