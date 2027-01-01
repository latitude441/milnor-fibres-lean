/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step73.Main
public import Library.ParkingComplex.Step73.MainOpt
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# The trace on a component with a branch vertex, for the colour opposite to the branch node

HAND PROOF. The Coxeter diagram has only bonds of order 3 and a branch node c0 with three neighbours. Let Y be the colour different from that of c0,
let t be the product of the reflections of colour Y outside I, let C be a component of the roots of the stabiliser of a subspace, and let t keep C.
Let J0 be the nodes of this product with simple root in C, and let d be the product of the reflections of J0 with t. The result `opp_tripod_trace`
says: if the diagram of C has a branch vertex b0, then the trace of t on the span of C is at most 0.
Two different canonical simple roots are orthogonal or have the product -1/2 (`canon_gram`). The main tool is a hypothesis on three roots: if three
pairwise orthogonal positive roots have the product -1/2 with a simple root alpha_j, are zero on a set D of nodes of one colour that contains j, and
are fixed by the product of the reflections of this colour outside D, then j has the colour of the branch node c0.
Case 1, d fixes C. If b0 = alpha_j with j in J0, then the three neighbours of b0 satisfy the conditions with D equal to J0 together with the nodes of
I of colour Y: they are orthogonal because the diagram is a tree. So Y is the colour of c0, a contradiction (`centre_not_J0`). Then the known bound
for this case gives trace at most 0.
Case 2, d moves a canonical simple root (`outer_trace_le_zero`). Suppose that the trace is positive. It is at most 1, so it is 1, and d fixes exactly
2|J0| + 1 canonical simple roots of C. The branch vertex b0 is unique, so d fixes it. If d fixed all three neighbours, it would fix everything, by
induction along the arms. So d exchanges two neighbours s and t', and fixes the third, u.
The fixed canonical simple roots then form a path that starts with b0, u. Neighbours on it are of different classes (in J0 or not in J0), because two
fixed roots of one class are orthogonal. The path has 2|J0| + 1 vertices, so b0 is not in J0 (else J0 would have |J0| + 1 members), and u = alpha_j
with j in J0. There is a third vertex v on the path. The root r = b0 + s + t' is fixed by d. The roots b0, r and v are pairwise orthogonal and each
has the product -1/2 with alpha_j. The hypothesis on three roots gives that Y is the colour of c0, a contradiction.

FIDELITY. This is a support file. It states no printed result of the paper. The statement on three roots, the tree property and the degree bounds of
the diagram, and the trace facts for the fixed and the moved case are explicit hypotheses.
-/

namespace HXT51

open F1 F16

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable abbrev sig (cs : CoxeterSystem M W) (w : W) : Module.End ℝ (B →₀ ℝ) :=
  F16.CoxeterSystem.geometricRepresentation cs w

/-- `prodOn cs χ J b`: the product of the simple reflections `s_j`, `j ∈ J`, of colour `b` (they commute). -/
noncomputable def prodOn (cs : CoxeterSystem M W) (χ : Bicolouring cs) (J : Finset B) (b : Bool) : W :=
  (J.filter (fun i => χ.colour i = b)).noncommProd cs.simple
    (fun i hi j hj _ => χ.comm i j
      ((Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.symm))

open Classical in
noncomputable def trOn (f : Module.End ℝ (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) : ℝ :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace ℝ U (f.restrict h) else 0

end Defs

section Defs2

variable {B : Type}

def formGraph (M : CoxeterMatrix B) : SimpleGraph (B →₀ ℝ) :=
  SimpleGraph.fromRel fun x y => F16.CoxeterMatrix.geometricForm M x y ≠ 0

end Defs2

section Core

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma exists_three_of_ncard {α : Type*} {s : Set α} (h : 3 ≤ s.ncard) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  cases s.finite_or_infinite with
  | inr hinf =>
      rw [Set.Infinite.ncard hinf] at h
      omega
  | inl hfin =>
      obtain ⟨a, ha⟩ := (Set.ncard_pos hfin).1 (by omega : 0 < s.ncard)
      have hfin1 : (s \ {a}).Finite := hfin.subset Set.sdiff_subset
      have hcard1 : (s \ {a}).ncard + 1 = s.ncard := by
        have hnot : a ∉ s \ {a} := by simp
        have heq : insert a (s \ {a}) = s := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | ⟨hx, _⟩)
            · exact ha
            · exact hx
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · exact Or.inr ⟨hx, hxa⟩
        simpa [heq] using (Set.ncard_insert_of_notMem hnot hfin1).symm
      obtain ⟨b, hb⟩ := (Set.ncard_pos hfin1).1 (by omega : 0 < (s \ {a}).ncard)
      have hbS : b ∈ s := hb.1
      have hba : b ≠ a := by simpa using hb.2
      have hfin2 : ((s \ {a}) \ {b}).Finite := hfin1.subset Set.sdiff_subset
      have hcard2 : ((s \ {a}) \ {b}).ncard + 1 = (s \ {a}).ncard := by
        have hnot : b ∉ (s \ {a}) \ {b} := by simp
        have heq : insert b ((s \ {a}) \ {b}) = s \ {a} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (rfl | ⟨hx, _⟩)
            · exact hb
            · exact hx
          · intro hx
            by_cases hxb : x = b
            · exact Or.inl hxb
            · exact Or.inr ⟨hx, hxb⟩
        simpa [heq] using (Set.ncard_insert_of_notMem hnot hfin2).symm
      obtain ⟨c, hc⟩ := (Set.ncard_pos hfin2).1 (by omega : 0 < ((s \ {a}) \ {b}).ncard)
      have hcS : c ∈ s := hc.1.1
      have hca : c ≠ a := by simpa using hc.1.2
      have hcb : c ≠ b := by simpa using hc.2
      exact ⟨a, b, c, ha, hbS, hcS, hba.symm, hca.symm, hcb.symm⟩

lemma prodOn_empty (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) :
    prodOn cs χ ∅ b = 1 := by
  simp [prodOn, Finset.noncommProd_empty]

lemma exists_max_le (P : ℕ → Prop) (N : ℕ) (hP : ∃ n, P n) (hN : ∀ n, P n → n ≤ N) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  induction N with
  | zero =>
      obtain ⟨n, hn⟩ := hP
      have hn0 : n = 0 := by
        have := hN n hn
        omega
      refine ⟨0, hn0 ▸ hn, ?_⟩
      intro k hk
      have := hN k hk
      omega
  | succ N ih =>
      by_cases htop : P (N + 1)
      · exact ⟨N + 1, htop, fun n hn => hN n hn⟩
      · have hN' : ∀ n, P n → n ≤ N := by
          intro n hn
          have hle := hN n hn
          have hne : n ≠ N + 1 := fun h => htop (h ▸ hn)
          omega
        obtain ⟨m, hm, hmax⟩ := ih hN'
        exact ⟨m, hm, fun n hn => hmax n hn⟩

/-- (1) CANONICAL GRAM VALUES in an all-3 diagram: two distinct canonical simple roots are orthogonal or pair
`-1/2`. -/
theorem canon_gram [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3) (U : Submodule ℝ (B →₀ ℝ)) (b c : B →₀ ℝ)
    (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)) (hc : c ∈ F73.canonSimple cs (F73.fixer cs U)) (hne : b ≠ c) :
    F16.CoxeterMatrix.geometricForm M b c = 0 ∨ 2 * F16.CoxeterMatrix.geometricForm M b c = -1 := by
  classical
  obtain ⟨x, K, -, hcan⟩ := F73.canon_simple_conj cs U
  have hbimg : b ∈ (F16.CoxeterSystem.geometricRepresentation cs x) '' (simpleRoot '' K) := by
    rw [← hcan]; exact hb
  have hcimg : c ∈ (F16.CoxeterSystem.geometricRepresentation cs x) '' (simpleRoot '' K) := by
    rw [← hcan]; exact hc
  obtain ⟨βb, hβb, hbβ⟩ := hbimg
  obtain ⟨k, -, hk⟩ := hβb
  obtain ⟨βc, hβc, hcβ⟩ := hcimg
  obtain ⟨l, -, hl⟩ := hβc
  have hkl : k ≠ l := by
    intro heq
    apply hne
    rw [← hbβ, ← hcβ, ← hk, ← hl, heq]
  have hB : F16.CoxeterMatrix.geometricForm M b c =
      F16.CoxeterMatrix.geometricForm M (simpleRoot k) (simpleRoot l) := by
    rw [← hbβ, ← hcβ, ← hk, ← hl]
    exact F16.Glue.geometricForm_geometricRepresentation cs x (simpleRoot k) (simpleRoot l)
  rw [hB, F16.Glue.geometricForm_simpleRoot_simpleRoot]
  by_cases hadj : (coxeterGraph M).Adj k l
  · right
    rw [hall3 k l hadj]
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, Real.cos_pi_div_three]
    norm_num
  · left
    have h2 : M k l = 2 := by
      by_contra hne2
      exact hadj ⟨hkl, Or.inl hne2⟩
    rw [h2]
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, Real.cos_pi_div_two]
    norm_num

/-- (2) N41, SECOND HALF: on the colour opposite the ambient branch, the centre of an inner tripod component is not
a `J0` root. -/
theorem centre_not_J0 [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ))
    (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
    (c0 : B) (N0 : Finset B) (hN0 : ∀ b, b ∈ N0 ↔ (coxeterGraph M).Adj c0 b) (h3 : N0.card = 3)
    (hYc : χ.colour c0 ≠ Y)
    (h21 : ∀ (c : B) (N : Finset B) (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj c b) (h3 : N.card = 3)
      (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
      (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
      (b : Fin 3 → B →₀ ℝ) (hpos : ∀ k, b k ∈ positiveRoots cs)
      (hsupp : ∀ k, ∀ i ∈ D, b k i = 0)
      (horth : ∀ k l, k ≠ l → F16.CoxeterMatrix.geometricForm M (b k) (b l) = 0)
      (hfix : ∀ k, sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) (b k) = b k)
      (hpair : ∀ k, 2 * F16.CoxeterMatrix.geometricForm M (b k) (simpleRoot j) = -1)
      (hirr : IsIrreducible M)
      (hint : ∀ β ∈ roots cs, ∀ i, ∃ z : ℤ, β i = z)
      (hconnsupp : ∀ b ∈ roots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected),
      χ.colour j = χ.colour c)
    (h25 : ∀ (J J0 : Finset B) (Y : Bool) (hJ0 : J0 ⊆ J),
      prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hall : ∀ b ∈ C, sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b)
    (b0 : B →₀ ℝ) (hb0 : b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C)
    (hb03 : 3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard) :
    ∀ j ∈ J0, b0 ≠ simpleRoot j := by
  intro j hj hb0j
  classical
  have hcolj : χ.colour j = Y := ((hJ0 j).mp hj).1
  let N : Set (B →₀ ℝ) := {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
    F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}
  have hNcard : 3 ≤ N.ncard := hb03
  obtain ⟨a, p, q, haN, hpN, hqN, hap, haq, hpq⟩ := exists_three_of_ncard hNcard
  let Sset := F73.canonSimple cs (F73.fixer cs U) ∩ C
  let G := (formGraph M).induce Sset
  have htree : G.IsTree := htree26 U C hC
  have hb0S : b0 ∈ Sset := hb0
  have orth_nbr {x y : B →₀ ℝ} (hx : x ∈ N) (hy : y ∈ N) (hxy : x ≠ y) :
      F16.CoxeterMatrix.geometricForm M x y = 0 := by
    by_contra hne0
    have hxS : x ∈ Sset := hx.1
    have hyS : y ∈ Sset := hy.1
    let vx : {v // v ∈ Sset} := ⟨x, hxS⟩
    let vy : {v // v ∈ Sset} := ⟨y, hyS⟩
    let v0 : {v // v ∈ Sset} := ⟨b0, hb0S⟩
    have hx0 : vx ≠ v0 := by
      intro h
      exact hx.2.1 (congrArg Subtype.val h)
    have hy0 : vy ≠ v0 := by
      intro h
      exact hy.2.1 (congrArg Subtype.val h)
    have hxyv : vx ≠ vy := by
      intro h
      exact hxy (congrArg Subtype.val h)
    have hadj_x0 : G.Adj vx v0 := by
      rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
      refine ⟨hx.2.1, Or.inl ?_⟩
      rw [F16.Glue.geometricForm_comm]
      exact hx.2.2
    have hadj_0y : G.Adj v0 vy := by
      rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
      exact ⟨hy.2.1.symm, Or.inl hy.2.2⟩
    have hadj_xy : G.Adj vx vy := by
      rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
      exact ⟨hxy, Or.inl hne0⟩
    let pShort : G.Walk vx vy := SimpleGraph.Walk.cons hadj_xy SimpleGraph.Walk.nil
    let pLong : G.Walk vx vy :=
      SimpleGraph.Walk.cons hadj_x0 (SimpleGraph.Walk.cons hadj_0y SimpleGraph.Walk.nil)
    have hShort : pShort.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      simp only [pShort, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
      refine List.Nodup.cons ?_ (List.nodup_singleton _)
      intro hmem
      simp only [List.mem_singleton] at hmem
      exact hxyv hmem
    have hLong : pLong.IsPath := by
      refine SimpleGraph.Walk.IsPath.mk' ?_
      simp only [pLong, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
      refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.nodup_singleton _))
      · intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h | h
        · exact hx0 h
        · exact hxyv h
        · cases h
      · intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · exact hy0.symm h
        · cases h
    have huniq := htree.existsUnique_path vx vy
    have heq := huniq.unique hShort hLong
    have hlen : pShort.length = pLong.length := congrArg SimpleGraph.Walk.length heq
    simp [pShort, pLong, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
  have pair_b0 {x : B →₀ ℝ} (hx : x ∈ N) :
      2 * F16.CoxeterMatrix.geometricForm M x (simpleRoot j) = -1 := by
    have hgram := canon_gram cs hall3 U x b0 hx.1.1 hb0.1 hx.2.1
    rcases hgram with h0 | hhalf
    · exact absurd (F16.Glue.geometricForm_comm (M := M) b0 x ▸ h0) hx.2.2
    · simpa [hb0j, F16.Glue.geometricForm_comm (M := M) x b0] using hhalf
  have not_J0 {x : B →₀ ℝ} (hx : x ∈ N) {j' : B} (hj' : j' ∈ J0) : x ≠ simpleRoot j' := by
    intro hxj
    have hcol' : χ.colour j' = Y := ((hJ0 j').mp hj').1
    have hne : j' ≠ j := by
      intro h
      apply hx.2.1
      rw [hxj, h, hb0j]
    have hzero := F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq χ hne
      (hcol'.trans hcolj.symm)
    have hpair := pair_b0 hx
    rw [hxj, hzero] at hpair
    norm_num at hpair
  have vanishJ {x : B →₀ ℝ} (hx : x ∈ N) : ∀ j' ∈ J0, x j' = 0 :=
    hmulti x hx.1.1 hx.1.2 (fun j' hj' => not_J0 hx hj')
  let D : Finset B := I.filter (fun i => χ.colour i = Y) ∪ J0
  have suppD {x : B →₀ ℝ} (hx : x ∈ N) : ∀ i ∈ D, x i = 0 := by
    intro i hi
    simp only [D, Finset.mem_union, Finset.mem_filter] at hi
    rcases hi with ⟨hiI, -⟩ | hiJ
    · exact hCI x hx.1.2 i hiI
    · exact vanishJ hx i hiJ
  have hJ0sub : J0 ⊆ Finset.univ \ I := by
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ((hJ0 t).mp ht).2.1⟩
  have hd_eq : prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y =
      prodOn cs χ ((Finset.univ \ I) \ J0) Y := h25 (Finset.univ \ I) J0 Y hJ0sub
  have hfilter : (Finset.univ \ D).filter (fun i => χ.colour i = Y) =
      ((Finset.univ \ I) \ J0).filter (fun i => χ.colour i = Y) := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hiD, hcol⟩
      rw [Finset.mem_sdiff] at hiD
      rcases hiD with ⟨-, hnotD⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hcol⟩
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro hiI
        apply hnotD
        rw [Finset.mem_union, Finset.mem_filter]
        exact Or.inl ⟨hiI, hcol⟩
      · intro hiJ
        apply hnotD
        rw [Finset.mem_union]
        exact Or.inr hiJ
    · intro hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hiJ, hcol⟩
      rw [Finset.mem_sdiff] at hiJ
      rcases hiJ with ⟨hiI, hnotJ⟩
      rw [Finset.mem_sdiff] at hiI
      rcases hiI with ⟨-, hnotI⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hcol⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hD
      rw [Finset.mem_union] at hD
      rcases hD with hIf | hJ
      · rw [Finset.mem_filter] at hIf
        exact hnotI hIf.1
      · exact hnotJ hJ
  have hprod : prodOn cs χ (Finset.univ \ D) Y =
      prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y := by
    rw [hd_eq]
    simp only [prodOn, hfilter]
  have fixD {x : B →₀ ℝ} (hx : x ∈ N) :
      sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) x = x := by
    rw [hcolj, hprod]
    exact hall x hx.1.2
  have xpos {x : B →₀ ℝ} (hx : x ∈ N) : x ∈ positiveRoots cs :=
    ((F73.RootApi.mem_canonSimple_iff cs (F73.fixer cs U) x).mp hx.1.1).2.1
  let bvec : Fin 3 → B →₀ ℝ := fun k => if k = 0 then a else if k = 1 then p else q
  have hb0a : bvec 0 = a := by simp [bvec]
  have hb1 : bvec 1 = p := by simp [bvec]
  have hb2 : bvec 2 = q := by simp [bvec]
  have hcolour := h21 c0 N0 hN0 h3 hall3 j D
    (Finset.mem_union.mpr (Or.inr hj))
    (by
      intro i hi
      simp only [D, Finset.mem_union, Finset.mem_filter] at hi
      rcases hi with ⟨-, hcol⟩ | hiJ
      · rw [hcol, hcolj]
      · rw [((hJ0 i).mp hiJ).1, hcolj])
    bvec
    (by
      intro k
      fin_cases k
      · simpa [hb0a] using xpos haN
      · simpa [hb1] using xpos hpN
      · simpa [hb2] using xpos hqN)
    (by
      intro k i hi
      fin_cases k
      · simpa [hb0a] using suppD haN i hi
      · simpa [hb1] using suppD hpN i hi
      · simpa [hb2] using suppD hqN i hi)
    (by
      intro k l hkl
      fin_cases k <;> fin_cases l <;> simp [bvec] at hkl ⊢
      · exact orth_nbr haN hpN hap
      · exact orth_nbr haN hqN haq
      · exact orth_nbr hpN haN hap.symm
      · exact orth_nbr hpN hqN hpq
      · exact orth_nbr hqN haN haq.symm
      · exact orth_nbr hqN hpN hpq.symm)
    (by
      intro k
      fin_cases k
      · simpa [hb0a] using fixD haN
      · simpa [hb1] using fixD hpN
      · simpa [hb2] using fixD hqN)
    (by
      intro k
      fin_cases k
      · simpa [hb0a] using pair_b0 haN
      · simpa [hb1] using pair_b0 hpN
      · simpa [hb2] using pair_b0 hqN)
    hirr
    (by
      intro β hβ i
      refine F73.all3_integral cs Set.univ ?_ β hβ (by simp) i
      intro u _ v _ huv
      by_cases hadj : (coxeterGraph M).Adj u v
      · exact Or.inr (hall3 u v hadj)
      · refine Or.inl ?_
        by_contra hne
        exact hadj ⟨huv, Or.inl hne⟩)
    (fun β hβ => F73.root_support_connected cs β hβ)
  exact hYc (hcolour.symm.trans hcolj)

theorem outer_trace_le_zero [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
    (c0 : B) (N0 : Finset B) (hN0 : ∀ b, b ∈ N0 ↔ (coxeterGraph M).Adj c0 b) (h3 : N0.card = 3)
    (hYc : χ.colour c0 ≠ Y)
    (h21 : ∀ (c : B) (N : Finset B) (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj c b) (h3 : N.card = 3)
      (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
      (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
      (b : Fin 3 → B →₀ ℝ) (hpos : ∀ k, b k ∈ positiveRoots cs)
      (hsupp : ∀ k, ∀ i ∈ D, b k i = 0)
      (horth : ∀ k l, k ≠ l → F16.CoxeterMatrix.geometricForm M (b k) (b l) = 0)
      (hfix : ∀ k, sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) (b k) = b k)
      (hpair : ∀ k, 2 * F16.CoxeterMatrix.geometricForm M (b k) (simpleRoot j) = -1)
      (hirr : IsIrreducible M)
      (hint : ∀ β ∈ roots cs, ∀ i, ∃ z : ℤ, β i = z)
      (hconnsupp : ∀ b ∈ roots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected),
      χ.colour j = χ.colour c)
    (h25 : ∀ (J J0 : Finset B) (Y : Bool) (hJ0 : J0 ⊆ J),
      prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hdeg26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3)
    (hno222 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (f : Fin 7 → B →₀ ℝ) (hf : Function.Injective f)
      (hfS : ∀ k, f k ∈ F73.canonSimple cs (F73.fixer cs U)),
      ¬ ((formGraph M).Adj (f 0) (f 1) ∧ (formGraph M).Adj (f 1) (f 2) ∧ (formGraph M).Adj (f 0) (f 3) ∧
        (formGraph M).Adj (f 3) (f 4) ∧ (formGraph M).Adj (f 0) (f 5) ∧ (formGraph M).Adj (f 5) (f 6)))
    (hpos20 : ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs)
    (hfix20 : ∀ (J : Finset B) (Y : Bool) (J0 : Finset B) (hJ0 : ∀ j ∈ J0, j ∈ J ∧ χ.colour j = Y) (j : B)
      (hj : j ∈ J0), sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) = simpleRoot j)
    (h39perm : ∀ (P : Subgroup W) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C) (d : W)
      (hdC : ∀ β ∈ C, sig cs d β ∈ C) (hdpos : ∀ β ∈ C, β ∈ positiveRoots cs → sig cs d β ∈ positiveRoots cs)
      (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs P ∩ C),
      sig cs d b ∈ F73.canonSimple cs P ∩ C)
    (h39bip : ∀ (b b' : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U))
      (hb' : b' ∈ F73.canonSimple cs (F73.fixer cs U)) (hbC : b ∈ C) (hbC' : b' ∈ C)
      (hdb : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b)
      (hdb' : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b' = b')
      (hne : b ≠ b') (hcls : (∃ j ∈ J0, b = simpleRoot j) ↔ (∃ j ∈ J0, b' = simpleRoot j)),
      F16.CoxeterMatrix.geometricForm M b b' = 0)
    (h39count : trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
      ((F73.canonSimple cs (F73.fixer cs U) ∩ C ∩
          {b | sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b}).ncard : ℝ) -
        2 * (J0.card : ℝ))
    (h39moved : (∃ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
        sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ≠ b) →
      |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1)
    (hmove : ∃ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
      sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ≠ b)
    (b0 : B →₀ ℝ) (hb0 : b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C)
    (hb03 : 3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard) :
    trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 0 := by
  classical
  let dW : W := prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y
  let δ : Module.End ℝ (B →₀ ℝ) := sig cs dW
  let SC : Set (B →₀ ℝ) := F73.canonSimple cs (F73.fixer cs U) ∩ C
  by_contra hbad
  have htrpos : 0 < trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) :=
    lt_of_not_ge hbad
  have habs : |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1 :=
    h39moved hmove
  have htrle : trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 1 := by
    rwa [abs_of_pos htrpos] at habs
  let FixS : Set (B →₀ ℝ) :=
    F73.canonSimple cs (F73.fixer cs U) ∩ C ∩ {b | sig cs dW b = b}
  have hcount : trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
      ((FixS.ncard : ℝ) - 2 * (J0.card : ℝ)) := by
    simpa [FixS, dW] using h39count
  have hz : ((FixS.ncard : ℤ) - 2 * (J0.card : ℤ)) = 1 := by
    have hcoe : trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
        (((FixS.ncard : ℤ) - 2 * (J0.card : ℤ) : ℤ) : ℝ) := by
      rw [hcount]
      push_cast
      ring
    have hzpos : 0 < (FixS.ncard : ℤ) - 2 * (J0.card : ℤ) := by
      exact_mod_cast hcoe ▸ htrpos
    have hzle : (FixS.ncard : ℤ) - 2 * (J0.card : ℤ) ≤ 1 := by
      exact_mod_cast hcoe ▸ htrle
    omega
  have hfixcard : FixS.ncard = 2 * J0.card + 1 := by
    omega
  have hJ0sub : J0 ⊆ Finset.univ \ I := by
    intro t ht
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ((hJ0 t).mp ht).2.1⟩
  have hdK : dW = prodOn cs χ ((Finset.univ \ I) \ J0) Y :=
    h25 (Finset.univ \ I) J0 Y hJ0sub
  have hdsq : dW * dW = 1 := by
    rw [hdK]
    rw [h25 ((Finset.univ \ I) \ J0) ((Finset.univ \ I) \ J0) Y subset_rfl]
    rw [Finset.sdiff_self]
    exact prodOn_empty cs χ Y
  have hδ2 : ∀ v, δ (δ v) = v := by
    intro v
    have hmul := F16.Glue.geometricRepresentation_mul_apply cs dW dW v
    rw [hdsq, F16.Glue.geometricRepresentation_one_apply] at hmul
    simpa [δ] using hmul.symm
  have hCsub : C ⊆ F73.rootsIn cs (F73.fixer cs U) := hC.2.1
  have hnegC : ∀ b ∈ C, -b ∈ C := by
    intro b hb
    have hbIn := hCsub hb
    rw [F73.RootApi.mem_rootsIn_iff] at hbIn
    have hnegroot : -b ∈ roots cs := (F16.Glue.neg_mem_roots_iff cs b).2 hbIn.1
    have hnegIn : -b ∈ F73.rootsIn cs (F73.fixer cs U) := by
      rw [F73.RootApi.mem_rootsIn_iff]
      exact ⟨hnegroot, F73.RootApi.rootRefl_neg cs hbIn.1 ▸ hbIn.2⟩
    have hB : F16.CoxeterMatrix.geometricForm M b (-b) ≠ 0 := by
      have hself := F73.RootApi.form_root_self cs hbIn.1
      have happ : F16.CoxeterMatrix.geometricForm M b (-b) =
          -(F16.CoxeterMatrix.geometricForm M b b) := by
        simpa using (LinearMap.map_neg (F16.CoxeterMatrix.geometricForm M b) b)
      rw [happ, hself]
      norm_num
    exact hC.2.2.1 b hb (-b) hnegIn hB
  have hrefC : ∀ b ∈ C, ∀ β ∈ C, sig cs (rootRefl cs b) β ∈ C := by
    intro b hb β hβ
    have hbIn := hCsub hb
    have hβIn := hCsub hβ
    rw [F73.RootApi.mem_rootsIn_iff] at hbIn hβIn
    by_cases horth : F16.CoxeterMatrix.geometricForm M b β = 0
    · rw [(F73.RootApi.rootRefl_fix_iff cs hbIn.1 β).2 horth]
      exact hβ
    · have himg : sig cs (rootRefl cs b) β ∈ roots cs :=
        F16.Glue.geometricRepresentation_mem_roots cs (rootRefl cs b) hβIn.1
      have hconj := F73.RootApi.rootRefl_conj cs hβIn.1 (rootRefl cs b)
      have himgIn : sig cs (rootRefl cs b) β ∈ F73.rootsIn cs (F73.fixer cs U) := by
        rw [F73.RootApi.mem_rootsIn_iff]
        refine ⟨himg, ?_⟩
        rw [← hconj]
        exact (F73.fixer cs U).mul_mem ((F73.fixer cs U).mul_mem hbIn.2 hβIn.2)
          ((F73.fixer cs U).inv_mem hbIn.2)
      have hBneg : F16.CoxeterMatrix.geometricForm M b (sig cs (rootRefl cs b) β) ≠ 0 := by
        rw [F73.RootApi.rootRefl_apply cs hbIn.1 β]
        have happ : F16.CoxeterMatrix.geometricForm M b
            (β - (2 * F16.CoxeterMatrix.geometricForm M b β) • b) =
            F16.CoxeterMatrix.geometricForm M b β -
              (2 * F16.CoxeterMatrix.geometricForm M b β) *
                F16.CoxeterMatrix.geometricForm M b b := by
          rw [LinearMap.map_sub, LinearMap.map_smul]
          rfl
        rw [happ, F73.RootApi.form_root_self cs hbIn.1]
        intro hzero
        apply horth
        linarith
      exact hC.2.2.1 b hb _ himgIn hBneg
  have hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C := by
    intro j hj β hβ
    have hα : simpleRoot j ∈ C := ((hJ0 j).mp hj).2.2
    rw [← F73.RootApi.rootRefl_simpleRoot cs j]
    exact hrefC _ hα β hβ
  have hJ0alt : ∀ j, j ∈ J0 ↔ j ∈ Finset.univ \ I ∧ χ.colour j = Y ∧ simpleRoot j ∈ C := by
    intro j
    constructor
    · intro hj
      have hj' := (hJ0 j).mp hj
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj'.2.1⟩, hj'.1, hj'.2.2⟩
    · intro hj
      exact (hJ0 j).mpr ⟨hj.2.1, (Finset.mem_sdiff.mp hj.1).2, hj.2.2⟩
  have hkeep : ∀ β ∈ C, β ∈ positiveRoots cs → δ β ∈ C ∧ δ β ∈ positiveRoots cs := by
    intro β hβC hβ
    simpa [δ, dW] using hpos20 (Finset.univ \ I) Y C J0 hJ0alt hCt hCs β hβC hβ
  have hdC : ∀ β ∈ C, δ β ∈ C := by
    intro β hβ
    have hroot : β ∈ roots cs := ((F73.RootApi.mem_rootsIn_iff cs _ β).mp (hCsub hβ)).1
    rcases F73.RootApi.pos_or_neg_mem_positiveRoots cs hroot with hp | hn
    · exact (hkeep β hβ hp).1
    · have hneg : -δ β ∈ C := by
        simpa [map_neg] using (hkeep (-β) (hnegC β hβ) hn).1
      simpa using hnegC _ hneg
  have hdpos : ∀ β ∈ C, β ∈ positiveRoots cs → δ β ∈ positiveRoots cs :=
    fun β hβC hβ => (hkeep β hβC hβ).2
  have hperm : ∀ b ∈ SC, δ b ∈ SC :=
    fun b hb => by simpa [δ, dW, SC] using h39perm (F73.fixer cs U) C hC dW hdC hdpos b hb
  have hformδ : ∀ x y, F16.CoxeterMatrix.geometricForm M (δ x) (δ y) =
      F16.CoxeterMatrix.geometricForm M x y :=
    fun x y => by simpa [δ] using F16.Glue.geometricForm_geometricRepresentation cs dW x y
  have hrootsfin : (roots cs).Finite := by
    have : Fintype W := Fintype.ofFinite W
    refine (Set.finite_range (fun p : W × B => sig cs p.1 (simpleRoot p.2))).subset ?_
    intro β hβ
    rcases hβ with ⟨w, i, rfl⟩
    exact ⟨(w, i), rfl⟩
  have hcanfin : (F73.canonSimple cs (F73.fixer cs U)).Finite :=
    hrootsfin.subset fun b hb => hb.1.1
  let Nbr : Set (B →₀ ℝ) :=
    {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}
  have hNbrfin : Nbr.Finite := hcanfin.subset fun c hc => hc.1.1
  have hgeNbr : 3 ≤ Nbr.ncard := hb03
  let Nfull : Set (B →₀ ℝ) := {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b0 ∧
    F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}
  have hfullfin : Nfull.Finite := hcanfin.subset fun c hc => hc.1
  have hNbrfull : Nbr = Nfull := by
    ext c
    constructor
    · intro hc
      exact ⟨hc.1.1, hc.2.1, hc.2.2⟩
    · intro hc
      refine ⟨⟨hc.1, ?_⟩, hc.2.1, hc.2.2⟩
      exact hC.2.2.1 b0 hb0.2 c hc.1.1 hc.2.2
  have hNbrcard : Nbr.ncard = 3 := by
    have hfullle : Nfull.ncard ≤ 3 := hdeg26 U b0 hb0.1
    have hge : 3 ≤ Nfull.ncard := by
      rw [← hNbrfull]
      exact hgeNbr
    have hn : Nbr.ncard = Nfull.ncard := congrArg Set.ncard hNbrfull
    omega
  have hb0fix : δ b0 = b0 := by
    let Nδ : Set (B →₀ ℝ) := {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ δ b0 ∧
      F16.CoxeterMatrix.geometricForm M (δ b0) c ≠ 0}
    have h3 : 3 ≤ Nδ.ncard := by
      have hinj : Set.InjOn δ Nbr := by
        intro x hx y hy hxy
        simpa [hδ2] using congrArg δ hxy
      have himg : δ '' Nbr ⊆ Nδ := by
        intro z hz
        rcases hz with ⟨c, hc, rfl⟩
        refine ⟨(hperm c hc.1).1, ?_, ?_⟩
        · intro h
          have hc0 : c = b0 := by simpa [hδ2] using congrArg δ h
          exact hc.2.1 hc0
        · rw [hformδ]
          exact hc.2.2
      have hδfin : Nδ.Finite := hcanfin.subset fun c hc => hc.1
      have hcard : (δ '' Nbr).ncard = Nbr.ncard := hinj.ncard_image
      have hle := Set.ncard_le_ncard himg hδfin
      rw [hcard, hNbrcard] at hle
      exact hle
    have h3b : 3 ≤ Nfull.ncard := by
      rw [← hNbrfull]
      exact hgeNbr
    exact (F73.para_one_branch cs hirr U b0 (δ b0) hb0.1 (hperm b0 hb0).1 h3b h3).symm
  have hδN : ∀ x ∈ Nbr, δ x ∈ Nbr := by
    intro x hx
    refine ⟨hperm x hx.1, ?_, ?_⟩
    · intro h
      exact hx.2.1 (by simpa [hδ2, hb0fix] using congrArg δ h)
    · rw [← hb0fix, hformδ]
      exact hx.2.2
  obtain ⟨a, p, q, ha, hp, hq, hap, haq, hpq⟩ :=
    exists_three_of_ncard hgeNbr
  have htrip : ({a, p, q} : Set (B →₀ ℝ)).ncard = 3 := by
    have hnotp : p ∉ ({q} : Set _) := by simpa [Set.mem_singleton_iff] using hpq
    have hnota : a ∉ insert p ({q} : Set _) := by
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, hap, haq]
    have hfin : (insert p ({q} : Set _)).Finite := (Set.finite_singleton _).insert p
    rw [show ({a, p, q} : Set _) = insert a (insert p {q}) by ext x; simp [Set.mem_insert_iff]]
    rw [Set.ncard_insert_of_notMem hnota hfin, Set.ncard_insert_of_notMem hnotp (Set.finite_singleton _)]
    simp
  have hNset : Nbr = {a, p, q} := by
    have hsub : ({a, p, q} : Set _) ⊆ Nbr := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hp
      · exact hq
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [htrip, hNbrcard]) hNbrfin).symm
  let G := (formGraph M).induce SC
  have htree : G.IsTree := htree26 U C hC
  let v0 : {v // v ∈ SC} := ⟨b0, hb0⟩
  have hdegle (z : B →₀ ℝ) (hz : z ∈ SC) (hzne : z ≠ b0) :
      {c | c ∈ SC ∧ c ≠ z ∧ F16.CoxeterMatrix.geometricForm M z c ≠ 0}.ncard ≤ 2 := by
    let Zfull : Set (B →₀ ℝ) := {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ z ∧
      F16.CoxeterMatrix.geometricForm M z c ≠ 0}
    have hle3 : Zfull.ncard ≤ 3 := hdeg26 U z hz.1
    have hZfin : Zfull.Finite := hcanfin.subset fun c hc => hc.1
    by_contra hgt
    have hge : 3 ≤ Zfull.ncard := by
      have hsub : {c | c ∈ SC ∧ c ≠ z ∧ F16.CoxeterMatrix.geometricForm M z c ≠ 0} ⊆ Zfull :=
        fun c hc => ⟨hc.1.1, hc.2.1, hc.2.2⟩
      have hle := Set.ncard_le_ncard hsub hZfin
      omega
    have h3b0 : 3 ≤ Nfull.ncard := by
      rw [← hNbrfull]
      exact hgeNbr
    exact hzne (F73.para_one_branch cs hirr U b0 z hb0.1 hz.1 h3b0 hge).symm
  have adj_data {x y : {v // v ∈ SC}} (hxy : G.Adj x y) :
      x ≠ y ∧ F16.CoxeterMatrix.geometricForm M x.1 y.1 ≠ 0 := by
    rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj] at hxy
    refine ⟨?_, ?_⟩
    · intro h
      exact hxy.1 (congrArg Subtype.val h)
    · rcases hxy.2 with h | h
      · exact h
      · rwa [F16.Glue.geometricForm_comm]
  by_cases hfixN : ∀ x ∈ Nbr, δ x = x
  · have hfixall : ∀ z ∈ SC, δ z = z := by
      intro z hz
      let w : {v // v ∈ SC} := ⟨z, hz⟩
      obtain ⟨p, hp, -⟩ := htree.existsUnique_path v0 w
      have hrec : ∀ n, ∀ (w : {v // v ∈ SC}) (p : G.Walk v0 w),
          p.IsPath → p.length ≤ n → δ w.1 = w.1 := by
        intro n
        induction n with
        | zero =>
          intro w p hp hlen
          have hlen0 : p.length = 0 := by omega
          have hw : w = v0 := by
            have hget := p.getVert_length
            rw [hlen0] at hget
            have hget' : v0 = w := by simpa [SimpleGraph.Walk.getVert_zero] using hget
            exact hget'.symm
          simpa [show w.1 = b0 by simpa [v0] using congrArg Subtype.val hw] using hb0fix
        | succ n ih =>
          intro w p hp hlen
          by_cases hshort : p.length ≤ n
          · exact ih w p hp hshort
          · have hlen1 : p.length = n + 1 := by omega
            have hpos : 0 < p.length := by omega
            let pred : {v // v ∈ SC} := p.getVert (p.length - 1)
            have hpredfix : δ pred.1 = pred.1 := by
              have ht : (p.take (p.length - 1)).IsPath := hp.take _
              have hle : (p.take (p.length - 1)).length ≤ n := by
                rw [SimpleGraph.Walk.take_length, hlen1]
                omega
              exact ih pred (p.take (p.length - 1)) ht hle
            have hadj : G.Adj pred w := by
              have hadj' := p.adj_getVert_succ (show p.length - 1 < p.length by omega)
              have hend : p.getVert ((p.length - 1) + 1) = w := by
                have hsum : p.length - 1 + 1 = p.length := by omega
                simpa [hsum] using p.getVert_length
              simpa [pred, hend] using hadj'
            by_cases hpred0 : pred = v0
            · have hzN : w.1 ∈ Nbr := by
                have hadj0 : G.Adj v0 w := by simpa [hpred0] using hadj
                have hf := adj_data hadj0
                refine ⟨w.2, ?_, hf.2⟩
                intro h
                exact hf.1 (Subtype.ext (by simpa [v0] using h)).symm
              exact hfixN _ hzN
            · have hpredne : pred.1 ≠ b0 := by
                intro h
                exact hpred0 (Subtype.ext (by simpa [v0] using h))
              have hlen2 : 2 ≤ p.length := by
                by_contra hlt
                have h1 : p.length = 1 := by omega
                exact hpred0 (by simp [pred, h1, SimpleGraph.Walk.getVert_zero])
              let prev : {v // v ∈ SC} := p.getVert (p.length - 2)
              have hprevfix : δ prev.1 = prev.1 := by
                have ht : (p.take (p.length - 2)).IsPath := hp.take _
                have hle : (p.take (p.length - 2)).length ≤ n := by
                  rw [SimpleGraph.Walk.take_length, hlen1]
                  omega
                exact ih prev (p.take (p.length - 2)) ht hle
              have hadjprev : G.Adj prev pred := by
                have hadj' := p.adj_getVert_succ (show p.length - 2 < p.length by omega)
                have hidx : p.length - 2 + 1 = p.length - 1 := by omega
                simpa [prev, pred, hidx] using hadj'
              have hprevne : prev ≠ w := by
                intro h
                have hverts : p.getVert (p.length - 2) = p.getVert p.length := by
                  simpa [prev] using h.trans p.getVert_length.symm
                have := hp.getVert_injOn
                  (by rw [Set.mem_ofPred]; omega) (by rw [Set.mem_ofPred]) hverts
                omega
              let Nz : Set (B →₀ ℝ) :=
                {c | c ∈ SC ∧ c ≠ pred.1 ∧ F16.CoxeterMatrix.geometricForm M pred.1 c ≠ 0}
              have hNzle : Nz.ncard ≤ 2 := hdegle pred.1 pred.2 hpredne
              have hprevN : prev.1 ∈ Nz := by
                have hf := adj_data hadjprev
                refine ⟨prev.2, ?_, ?_⟩
                · intro h
                  exact hf.1 (Subtype.ext h)
                · rw [F16.Glue.geometricForm_comm]
                  exact hf.2
              have hwN : w.1 ∈ Nz := by
                have hf := adj_data hadj
                refine ⟨w.2, ?_, hf.2⟩
                intro h
                exact hf.1 (Subtype.ext h).symm
              have hcard2 : ({prev.1, w.1} : Set _).ncard = 2 := by
                have hnot : prev.1 ∉ ({w.1} : Set _) := by
                  simpa [Set.mem_singleton_iff] using fun h => hprevne (Subtype.ext h)
                rw [show ({prev.1, w.1} : Set _) = insert prev.1 {w.1} by
                  ext t; simp [Set.mem_insert_iff]]
                rw [Set.ncard_insert_of_notMem hnot (Set.finite_singleton _)]
                simp
              have hsub : ({prev.1, w.1} : Set _) ⊆ Nz := by
                intro t ht
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
                rcases ht with rfl | rfl
                · exact hprevN
                · exact hwN
              have hNzfin : Nz.Finite := hcanfin.subset fun c hc => hc.1.1
              have hEq : Nz = {prev.1, w.1} :=
                (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard2]; exact hNzle) hNzfin).symm
              have hδwN : δ w.1 ∈ Nz := by
                refine ⟨hperm _ w.2, ?_, ?_⟩
                · intro h
                  have hwpred : w.1 = pred.1 := by
                    simpa [hδ2, hpredfix] using congrArg δ h
                  exact (adj_data hadj).1 (Subtype.ext hwpred).symm
                · rw [← hpredfix, hformδ]
                  exact (adj_data hadj).2
              have hδmem : δ w.1 ∈ ({prev.1, w.1} : Set _) := by
                rw [hEq] at hδwN
                exact hδwN
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδmem
              rcases hδmem with h | h
              · have hww : w.1 = prev.1 := by simpa [hδ2, hprevfix] using congrArg δ h
                exact False.elim (hprevne (Subtype.ext hww.symm))
              · exact h
      exact hrec p.length w p hp le_rfl
    rcases hmove with ⟨bm, hbm, hmoved⟩
    exact hmoved (by simpa [δ, dW] using hfixall bm hbm)
  · push_neg at hfixN
    obtain ⟨s0, hs0, hs0move⟩ := hfixN
    have hs0δ : δ s0 ∈ Nbr := hδN _ hs0
    have hrest {s t u : B →₀ ℝ} (hs : s ∈ Nbr) (ht : t ∈ Nbr) (hu : u ∈ Nbr)
        (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) (hδs : δ s = t) : δ u = u := by
      have hδt : δ t = s := by simpa [hδs] using hδ2 s
      have hthree : ({s, t, u} : Set (B →₀ ℝ)).ncard = 3 := by
        have hnot : t ∉ ({u} : Set _) := by simpa [Set.mem_singleton_iff] using htu
        have hnots : s ∉ insert t ({u} : Set _) := by
          simp [Set.mem_insert_iff, Set.mem_singleton_iff, hst, hsu]
        have hfin : (insert t ({u} : Set _)).Finite := (Set.finite_singleton _).insert t
        rw [show ({s, t, u} : Set _) = insert s (insert t {u}) by ext z; simp [Set.mem_insert_iff]]
        rw [Set.ncard_insert_of_notMem hnots hfin,
          Set.ncard_insert_of_notMem hnot (Set.finite_singleton _)]
        simp
      have hsub3 : ({s, t, u} : Set _) ⊆ Nbr := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hs
        · exact ht
        · exact hu
      have hEq3 : Nbr = {s, t, u} :=
        (Set.eq_of_subset_of_ncard_le hsub3 (by rw [hthree, hNbrcard]) hNbrfin).symm
      have hδu : δ u ∈ Nbr := hδN u hu
      rw [hEq3] at hδu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hδu
      rcases hδu with h | h | h
      · have hut : u = t := by simpa [hδ2, hδs] using congrArg δ h
        exact absurd hut htu.symm
      · have hus : u = s := by simpa [hδ2, hδt] using congrArg δ h
        exact absurd hus hsu.symm
      · exact h
    rw [hNset] at hs0 hs0δ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs0 hs0δ
    obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu, hδs, hδt, hδu⟩ :
        ∃ s t u, s ∈ Nbr ∧ t ∈ Nbr ∧ u ∈ Nbr ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u ∧
          δ s = t ∧ δ t = s ∧ δ u = u := by
      rcases hs0 with hsa | hsp | hsq
      · rw [hsa] at hs0move hs0δ
        rcases hs0δ with h | h | h
        · exact absurd h hs0move
        · exact ⟨a, p, q, ha, hp, hq, hap, haq, hpq, h,
            by simpa [h] using hδ2 a, hrest ha hp hq hap haq hpq h⟩
        · exact ⟨a, q, p, ha, hq, hp, haq, hap, hpq.symm, h,
            by simpa [h] using hδ2 a, hrest ha hq hp haq hap hpq.symm h⟩
      · rw [hsp] at hs0move hs0δ
        rcases hs0δ with h | h | h
        · exact ⟨p, a, q, hp, ha, hq, hap.symm, hpq, haq, h,
            by simpa [h] using hδ2 p, hrest hp ha hq hap.symm hpq haq h⟩
        · exact absurd h hs0move
        · exact ⟨p, q, a, hp, hq, ha, hpq, hap.symm, haq.symm, h,
            by simpa [h] using hδ2 p, hrest hp hq ha hpq hap.symm haq.symm h⟩
      · rw [hsq] at hs0move hs0δ
        rcases hs0δ with h | h | h
        · exact ⟨q, a, p, hq, ha, hp, haq.symm, hpq.symm, hap, h,
            by simpa [h] using hδ2 q, hrest hq ha hp haq.symm hpq.symm hap h⟩
        · exact ⟨q, p, a, hq, hp, ha, hpq.symm, haq.symm, hap.symm, h,
            by simpa [h] using hδ2 q, hrest hq hp ha hpq.symm haq.symm hap.symm h⟩
        · exact absurd h hs0move
    have huSC : u ∈ SC := hu.1
    let uV : {v // v ∈ SC} := ⟨u, huSC⟩
    have huVfix : δ u = u := hδu
    have hub0 : u ≠ b0 := hu.2.1
    have hStu : Nbr = {s, t, u} := by
      have hthree : ({s, t, u} : Set (B →₀ ℝ)).ncard = 3 := by
        have hnot : t ∉ ({u} : Set _) := by simpa [Set.mem_singleton_iff] using htu
        have hnots : s ∉ insert t ({u} : Set _) := by
          simp [Set.mem_insert_iff, Set.mem_singleton_iff, hst, hsu]
        have hfin : (insert t ({u} : Set _)).Finite := (Set.finite_singleton _).insert t
        rw [show ({s, t, u} : Set _) = insert s (insert t {u}) by ext z; simp [Set.mem_insert_iff]]
        rw [Set.ncard_insert_of_notMem hnots hfin,
          Set.ncard_insert_of_notMem hnot (Set.finite_singleton _)]
        simp
      have hsub3 : ({s, t, u} : Set _) ⊆ Nbr := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact hs
        · exact ht
        · exact hu
      exact (Set.eq_of_subset_of_ncard_le hsub3 (by rw [hthree, hNbrcard]) hNbrfin).symm
    have honlyu (x : B →₀ ℝ) (hx : x ∈ Nbr) (hxfix : δ x = x) : x = u := by
      rw [hStu] at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxs | hxt | hxu
      · rw [hxs] at hxfix
        exact absurd (hxfix.symm.trans hδs) hst
      · rw [hxt] at hxfix
        exact absurd (hδt.symm.trans hxfix) hst
      · exact hxu
    let δs : {v // v ∈ SC} → {v // v ∈ SC} := fun x => ⟨δ x.1, hperm x.1 x.2⟩
    have hinjδs : Function.Injective δs := by
      intro x y hxy
      apply Subtype.ext
      simpa [δs, hδ2] using congrArg δ (congrArg Subtype.val hxy)
    have hauto {x y : {v // v ∈ SC}} (hxy : G.Adj x y) : G.Adj (δs x) (δs y) := by
      rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj] at hxy ⊢
      refine ⟨?_, ?_⟩
      · intro h
        apply hxy.1
        simpa [δs, hδ2] using congrArg δ h
      · rcases hxy.2 with hf | hf
        · exact Or.inl (by simp only [δs]; rw [hformδ]; exact hf)
        · exact Or.inr (by simp only [δs]; rw [hformδ]; exact hf)
    let fδ : G →g G := ⟨δs, hauto⟩
    have hpoint {x y : {v // v ∈ SC}} (hx : δ x.1 = x.1) (hy : δ y.1 = y.1)
        (p : G.Walk x y) (hp : p.IsPath) (i : ℕ) :
        δ (p.getVert i).1 = (p.getVert i).1 := by
      have hx' : fδ x = x := Subtype.ext (by simpa [fδ, δs] using hx)
      have hy' : fδ y = y := Subtype.ext (by simpa [fδ, δs] using hy)
      have hpmap : (p.map fδ).IsPath := hp.map hinjδs
      have hp' : ((p.map fδ).copy hx' hy').IsPath := by
        simpa [SimpleGraph.Walk.isPath_copy] using hpmap
      have heq := (htree.existsUnique_path x y).unique hp' hp
      have hgetf : ((p.map fδ).copy hx' hy').getVert i = fδ (p.getVert i) := by
        simp [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
      have hget : ((p.map fδ).copy hx' hy').getVert i = p.getVert i := by
        rw [heq]
      simpa [fδ, δs] using congrArg Subtype.val (hgetf.symm.trans hget)
    have hFixfin : FixS.Finite := hcanfin.subset fun b hb => hb.1.1
    have hFixge : 3 ≤ FixS.ncard := by
      have hb0F : b0 ∈ FixS := ⟨hb0, by simpa [FixS, δ] using hb0fix⟩
      have huF : u ∈ FixS := ⟨huSC, by simpa [FixS, δ, dW] using huVfix⟩
      have hpair : ({b0, u} : Set (B →₀ ℝ)).ncard = 2 := by
        have hnot : b0 ∉ ({u} : Set _) := by simpa [Set.mem_singleton_iff] using hub0.symm
        rw [show ({b0, u} : Set _) = insert b0 {u} by ext z; simp [Set.mem_insert_iff]]
        rw [Set.ncard_insert_of_notMem hnot (Set.finite_singleton _)]
        simp
      have hsub : ({b0, u} : Set _) ⊆ FixS := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hb0F
        · exact huF
      have hge2 : 2 ≤ FixS.ncard := by
        have hle := Set.ncard_le_ncard hsub hFixfin
        omega
      omega
    have hexz : ∃ z, z ∈ FixS ∧ z ≠ b0 ∧ z ≠ u := by
      by_contra hno
      have hsub : FixS ⊆ {b0, u} := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        by_cases hzb : z = b0
        · exact Or.inl hzb
        · exact Or.inr (by
            by_contra hzu'
            exact hno ⟨z, hz, hzb, hzu'⟩)
      have hle := Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert b0)
      have h2 : ({b0, u} : Set _).ncard ≤ 2 := by
        have hnot : b0 ∉ ({u} : Set _) := by simpa [Set.mem_singleton_iff] using hub0.symm
        rw [show ({b0, u} : Set _) = insert b0 {u} by ext z; simp [Set.mem_insert_iff]]
        rw [Set.ncard_insert_of_notMem hnot (Set.finite_singleton _)]
        simp
      omega
    obtain ⟨z, hzF, hzb0, hzu⟩ := hexz
    have hzSC : z ∈ SC := hzF.1
    have hzfix : δ z = z := by simpa [FixS, δ, dW] using hzF.2
    let zV : {v // v ∈ SC} := ⟨z, hzSC⟩
    obtain ⟨pz, hpz, -⟩ := htree.existsUnique_path v0 zV
    have hlen2 : 2 ≤ pz.length := by
      by_contra hlt
      have hle1 : pz.length ≤ 1 := by omega
      by_cases h0 : pz.length = 0
      · have hzv : zV = v0 := by
          have hget := pz.getVert_length
          rw [h0] at hget
          have hv0 : v0 = zV := by simpa [SimpleGraph.Walk.getVert_zero] using hget
          exact hv0.symm
        exact hzb0 (by simpa [zV, v0] using congrArg Subtype.val hzv)
      · have h1 : pz.length = 1 := by omega
        have hend : pz.getVert 1 = zV := by simpa [h1] using pz.getVert_length
        have hadj1 := pz.adj_getVert_succ (show 0 < pz.length by omega)
        have hmem : (pz.getVert 1).1 ∈ Nbr := by
          have hf := adj_data hadj1
          rw [pz.getVert_zero] at hf
          refine ⟨(pz.getVert 1).2, ?_, ?_⟩
          · intro h
            exact hf.1.symm (Subtype.ext (by simpa [v0] using h))
          · simpa [v0] using hf.2
        have hfx : δ (pz.getVert 1).1 = (pz.getVert 1).1 :=
          hpoint (by simpa [v0] using hb0fix) hzfix pz hpz 1
        exact hzu (by simpa [hend, zV] using honlyu _ hmem hfx)
    have hadj01 := pz.adj_getVert_succ (show 0 < pz.length by omega)
    have hN1 : (pz.getVert 1).1 ∈ Nbr := by
      have hf := adj_data hadj01
      rw [pz.getVert_zero] at hf
      refine ⟨(pz.getVert 1).2, ?_, ?_⟩
      · intro h
        exact hf.1.symm (Subtype.ext (by simpa [v0] using h))
      · simpa [v0] using hf.2
    have hfix1 : δ (pz.getVert 1).1 = (pz.getVert 1).1 :=
      hpoint (by simpa [v0] using hb0fix) hzfix pz hpz 1
    have hget1 : pz.getVert 1 = uV :=
      Subtype.ext (honlyu _ hN1 hfix1)
    have hv2fix : δ (pz.getVert 2).1 = (pz.getVert 2).1 :=
      hpoint (by simpa [v0] using hb0fix) hzfix pz hpz 2
    let v2 : B →₀ ℝ := (pz.getVert 2).1
    have hv2SC : v2 ∈ SC := (pz.getVert 2).2
    have hv2ne : v2 ≠ u := by
      intro h
      have heq : pz.getVert 2 = pz.getVert 1 := by
        apply Subtype.ext
        simpa [v2, hget1, uV] using h
      have := hpz.getVert_injOn
        (by rw [Set.mem_ofPred]; omega) (by rw [Set.mem_ofPred]; omega) heq
      omega
    have hv2b0 : v2 ≠ b0 := by
      intro h
      have heq : pz.getVert 2 = pz.getVert 0 := by
        apply Subtype.ext
        simpa [v2, v0, SimpleGraph.Walk.getVert_zero] using h
      have := hpz.getVert_injOn
        (by rw [Set.mem_ofPred]; omega) (by rw [Set.mem_ofPred]; omega) heq
      omega
    have hb0F : b0 ∈ FixS := ⟨hb0, by simpa [FixS, δ] using hb0fix⟩
    let exPath (w : B →₀ ℝ) (hw : w ∈ FixS) : ∃ p : G.Walk v0 ⟨w, hw.1⟩, p.IsPath :=
      (htree.existsUnique_path v0 ⟨w, hw.1⟩).exists
    let pathOf (w : B →₀ ℝ) (hw : w ∈ FixS) : G.Walk v0 ⟨w, hw.1⟩ :=
      Classical.choose (exPath w hw)
    have pathOf_path (w : B →₀ ℝ) (hw : w ∈ FixS) : (pathOf w hw).IsPath :=
      Classical.choose_spec (exPath w hw)
    let dist (w : B →₀ ℝ) (hw : w ∈ FixS) : ℕ := (pathOf w hw).length
    have hdist_le (w : B →₀ ℝ) (hw : w ∈ FixS) : dist w hw < FixS.ncard := by
      let p := pathOf w hw
      have hp := pathOf_path w hw
      let f : Fin (p.length + 1) → B →₀ ℝ := fun i => (p.getVert i.1).1
      have hinj : Function.Injective f := by
        intro i j hij
        apply Fin.ext
        have hsub : p.getVert i.1 = p.getVert j.1 := Subtype.ext (by simpa [f] using hij)
        exact hp.getVert_injOn
          (by rw [Set.mem_ofPred]; exact Nat.le_of_lt_succ i.isLt)
          (by rw [Set.mem_ofPred]; exact Nat.le_of_lt_succ j.isLt) hsub
      have hsub : Set.range f ⊆ FixS := by
        intro r hr
        rcases hr with ⟨i, rfl⟩
        have hfi := hpoint (by simpa [v0] using hb0fix)
          (by simpa [FixS, δ, dW] using hw.2) p hp i.1
        exact ⟨(p.getVert i.1).2, by simpa [FixS, δ, dW] using hfi⟩
      have hcard : (Set.range f).ncard = p.length + 1 := by
        rw [Set.ncard_range_of_injective hinj]
        simp
      have hle := Set.ncard_le_ncard hsub hFixfin
      have hdist : dist w hw = p.length := rfl
      omega
    obtain ⟨L, ⟨wM, hwM, hLM⟩, hLmax⟩ := exists_max_le
      (fun n => ∃ w, ∃ hw : w ∈ FixS, dist w hw = n) FixS.ncard
      ⟨dist b0 hb0F, ⟨b0, hb0F, rfl⟩⟩
      (by
        intro n hn
        rcases hn with ⟨w, hw, rfl⟩
        exact Nat.le_of_lt (hdist_le w hw))
    let pM : G.Walk v0 ⟨wM, hwM.1⟩ := pathOf wM hwM
    have hpM : pM.IsPath := pathOf_path wM hwM
    have hplen : pM.length = L := hLM
    have hzd : dist z hzF = pz.length := by
      have heq := (htree.existsUnique_path v0 zV).unique (pathOf_path z hzF) hpz
      exact congrArg SimpleGraph.Walk.length heq
    have hLge : 2 ≤ L := by
      have hle : pz.length ≤ L := hLmax _ ⟨z, hzF, hzd⟩
      omega
    have hgetM1 : pM.getVert 1 = uV := by
      have hadjM := pM.adj_getVert_succ (show 0 < pM.length by omega)
      have hmem : (pM.getVert 1).1 ∈ Nbr := by
        have hf := adj_data hadjM
        rw [pM.getVert_zero] at hf
        refine ⟨(pM.getVert 1).2, ?_, ?_⟩
        · intro h
          exact hf.1.symm (Subtype.ext (by simpa [v0] using h))
        · simpa [v0] using hf.2
      have hfx : δ (pM.getVert 1).1 = (pM.getVert 1).1 :=
        hpoint (by simpa [v0] using hb0fix)
          (by simpa [FixS, δ, dW] using hwM.2) pM hpM 1
      exact Subtype.ext (honlyu _ hmem hfx)
    have hagree : ∀ i w (hw : w ∈ FixS), i ≤ dist w hw →
        (pathOf w hw).getVert i = pM.getVert i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
          intro w hw hi
          cases i with
          | zero =>
              simp [SimpleGraph.Walk.getVert_zero]
          | succ i =>
              have hp := pathOf_path w hw
              have hplenw : i + 1 ≤ (pathOf w hw).length := by simpa [dist] using hi
              by_cases hi0 : i = 0
              · subst hi0
                have hadj := (pathOf w hw).adj_getVert_succ
                  (show 0 < (pathOf w hw).length by omega)
                have hmem : ((pathOf w hw).getVert 1).1 ∈ Nbr := by
                  have hf := adj_data hadj
                  rw [(pathOf w hw).getVert_zero] at hf
                  refine ⟨((pathOf w hw).getVert 1).2, ?_, ?_⟩
                  · intro h
                    exact hf.1.symm (Subtype.ext (by simpa [v0] using h))
                  · simpa [v0] using hf.2
                have hfx : δ ((pathOf w hw).getVert 1).1 = ((pathOf w hw).getVert 1).1 :=
                  hpoint (by simpa [v0] using hb0fix)
                    (by simpa [FixS, δ, dW] using hw.2) (pathOf w hw) hp 1
                have hpu : (pathOf w hw).getVert 1 = uV :=
                  Subtype.ext (honlyu _ hmem hfx)
                rw [hpu, hgetM1]
              · have hi_le : i ≤ dist w hw := by omega
                have hprev := ih i (Nat.lt_succ_self i) w hw hi_le
                have hback := ih (i - 1) (by omega) w hw (by omega)
                have hdistL : dist w hw ≤ L := hLmax _ ⟨w, hw, rfl⟩
                have hiLm : i + 1 ≤ pM.length := by
                  rw [hplen]
                  omega
                let p := pathOf w hw
                have hpl : p.length = (pathOf w hw).length := rfl
                let x : {v // v ∈ SC} := p.getVert i
                have hxne : x ≠ v0 := by
                  intro h
                  have heq : p.getVert i = p.getVert 0 := by
                    simpa [x, SimpleGraph.Walk.getVert_zero] using h
                  have := hp.getVert_injOn
                    (by rw [Set.mem_ofPred]; omega) (by rw [Set.mem_ofPred]; omega) heq
                  omega
                have hx0 : x.1 ≠ b0 := by
                  intro h
                  exact hxne (Subtype.ext (by simpa [v0] using h))
                let prev : {v // v ∈ SC} := p.getVert (i - 1)
                let nxt : {v // v ∈ SC} := p.getVert (i + 1)
                have hadjprev : G.Adj prev x := by
                  have hlt : i - 1 < p.length := by
                    have : i - 1 < (pathOf w hw).length := by omega
                    simpa [hpl] using this
                  have hadj' := p.adj_getVert_succ hlt
                  have hidx : i - 1 + 1 = i := by omega
                  simpa [prev, x, hidx] using hadj'
                have hadjnext : G.Adj x nxt := by
                  have hlt : i < p.length := by
                    have : i < (pathOf w hw).length := by omega
                    simpa [hpl] using this
                  have hadj' := p.adj_getVert_succ hlt
                  simpa [x, nxt] using hadj'
                have hprevne : prev ≠ nxt := by
                  intro h
                  have heq : p.getVert (i - 1) = p.getVert (i + 1) := by simpa [prev, nxt] using h
                  have := hp.getVert_injOn
                    (by rw [Set.mem_ofPred]; omega) (by rw [Set.mem_ofPred]; omega) heq
                  omega
                let Nz : Set (B →₀ ℝ) :=
                  {c | c ∈ SC ∧ c ≠ x.1 ∧ F16.CoxeterMatrix.geometricForm M x.1 c ≠ 0}
                have hNzle : Nz.ncard ≤ 2 := hdegle x.1 x.2 hx0
                have hprevN : prev.1 ∈ Nz := by
                  have hf := adj_data hadjprev
                  refine ⟨prev.2, ?_, ?_⟩
                  · intro h
                    exact hf.1 (Subtype.ext h)
                  · rw [F16.Glue.geometricForm_comm]
                    exact hf.2
                have hnxtN : nxt.1 ∈ Nz := by
                  have hf := adj_data hadjnext
                  refine ⟨nxt.2, ?_, hf.2⟩
                  intro h
                  exact hf.1 (Subtype.ext h).symm
                have hcard2 : ({prev.1, nxt.1} : Set _).ncard = 2 := by
                  have hnot : prev.1 ∉ ({nxt.1} : Set _) := by
                    simpa [Set.mem_singleton_iff] using fun h => hprevne (Subtype.ext h)
                  rw [show ({prev.1, nxt.1} : Set _) = insert prev.1 {nxt.1} by
                    ext t; simp [Set.mem_insert_iff]]
                  rw [Set.ncard_insert_of_notMem hnot (Set.finite_singleton _)]
                  simp
                have hsubN : ({prev.1, nxt.1} : Set _) ⊆ Nz := by
                  intro t ht
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
                  rcases ht with rfl | rfl
                  · exact hprevN
                  · exact hnxtN
                have hNzfin : Nz.Finite := hcanfin.subset fun c hc => hc.1.1
                have hEqN : Nz = {prev.1, nxt.1} :=
                  (Set.eq_of_subset_of_ncard_le hsubN (by rw [hcard2]; exact hNzle) hNzfin).symm
                have hadjQ := pM.adj_getVert_succ (show i < pM.length by omega)
                have hxM : pM.getVert i = x := by simpa [x, p] using hprev.symm
                let qn : {v // v ∈ SC} := pM.getVert (i + 1)
                have hqnN : qn.1 ∈ Nz := by
                  have hadjQx : G.Adj x qn := by
                    rw [hxM] at hadjQ
                    simpa [qn] using hadjQ
                  have hf := adj_data hadjQx
                  refine ⟨qn.2, ?_, hf.2⟩
                  intro h
                  exact hf.1 (Subtype.ext h).symm
                have hqnmem : qn.1 ∈ ({prev.1, nxt.1} : Set _) := by
                  rw [hEqN] at hqnN
                  exact hqnN
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hqnmem
                rcases hqnmem with hqn | hqn
                · have hbackv : p.getVert (i - 1) = pM.getVert (i - 1) := by
                    simpa [p] using hback
                  have heq : pM.getVert (i + 1) = pM.getVert (i - 1) := by
                    apply Subtype.ext
                    have hprev1 : prev.1 = (pM.getVert (i - 1)).1 :=
                      congrArg Subtype.val hbackv
                    simpa [qn, prev] using hqn.trans hprev1
                  have := hpM.getVert_injOn
                    (by rw [Set.mem_ofPred]; omega) (by rw [Set.mem_ofPred]; omega) heq
                  omega
                · have hqe : pM.getVert (i + 1) = p.getVert (i + 1) := by
                    simpa [qn, nxt, p] using Subtype.ext hqn
                  exact hqe.symm
    have hcardpath : FixS.ncard = L + 1 := by
      let f : Fin (L + 1) → B →₀ ℝ := fun i => (pM.getVert i.1).1
      have hinj : Function.Injective f := by
        intro i j hij
        apply Fin.ext
        have hsub : pM.getVert i.1 = pM.getVert j.1 := Subtype.ext (by simpa [f] using hij)
        exact hpM.getVert_injOn
          (by rw [Set.mem_ofPred, hplen]; exact Nat.le_of_lt_succ i.isLt)
          (by rw [Set.mem_ofPred, hplen]; exact Nat.le_of_lt_succ j.isLt) hsub
      have hpathfix : ∀ i : Fin (L + 1), f i ∈ FixS := by
        intro i
        have hfi := hpoint (by simpa [v0] using hb0fix)
          (by simpa [FixS, δ, dW] using hwM.2) pM hpM i.1
        exact ⟨(pM.getVert i.1).2, by simpa [FixS, δ, dW, f] using hfi⟩
      have hon : ∀ w, ∀ hw : w ∈ FixS, ∃ i : Fin (L + 1), f i = w := by
        intro w hw
        refine ⟨⟨dist w hw, ?_⟩, ?_⟩
        · have hle : dist w hw ≤ L := hLmax _ ⟨w, hw, rfl⟩
          omega
        · have : (pM.getVert (dist w hw)).1 = w := by
            rw [← hagree (dist w hw) w hw le_rfl]
            simp [dist, SimpleGraph.Walk.getVert_length]
          simpa [f] using this
      have hEqcard : (Set.range f).ncard = L + 1 := by
        rw [Set.ncard_range_of_injective hinj]
        simp [Nat.card_eq_fintype_card, Fintype.card_fin]
      have hsubR : Set.range f ⊆ FixS := by
        intro r hr
        rcases hr with ⟨i, rfl⟩
        exact hpathfix i
      have hsupR : FixS ⊆ Set.range f := by
        intro w hw
        obtain ⟨i, hi⟩ := hon w hw
        exact ⟨i, hi⟩
      rw [Set.Subset.antisymm hsupR hsubR, hEqcard]
    have hLcard : L = 2 * J0.card := by
      omega
    have hvert (i : ℕ) (hi : i ≤ L) : (pM.getVert i).1 ∈ FixS := by
      have hfi := hpoint (by simpa [v0] using hb0fix)
        (by simpa [FixS, δ, dW] using hwM.2) pM hpM i
      exact ⟨(pM.getVert i).2, by simpa [FixS, δ, dW] using hfi⟩
    have hvert0 : (pM.getVert 0).1 = b0 := by
      simp [SimpleGraph.Walk.getVert_zero, v0]
    have halt (i : ℕ) (hi : i < L) :
        ((∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j) ↔
          ¬ ∃ j ∈ J0, (pM.getVert (i + 1)).1 = simpleRoot j) := by
      have ha := hvert i (Nat.le_of_lt hi)
      have hb := hvert (i + 1) hi
      have hne : (pM.getVert i).1 ≠ (pM.getVert (i + 1)).1 := by
        intro h
        have heq : pM.getVert i = pM.getVert (i + 1) := Subtype.ext h
        have := hpM.getVert_injOn
          (by rw [Set.mem_ofPred, hplen]; omega)
          (by rw [Set.mem_ofPred, hplen]; omega) heq
        omega
      have hB : F16.CoxeterMatrix.geometricForm M (pM.getVert i).1 (pM.getVert (i + 1)).1 ≠ 0 :=
        (adj_data (pM.adj_getVert_succ (by rw [hplen]; omega))).2
      have hnotsame :
          ¬ (((∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j) ↔
            (∃ j ∈ J0, (pM.getVert (i + 1)).1 = simpleRoot j))) := by
        intro hsame
        exact hB (h39bip _ _ ha.1.1 hb.1.1 ha.1.2 hb.1.2
          (by simpa [dW] using ha.2) (by simpa [dW] using hb.2) hne hsame)
      constructor
      · intro hPi hP
        exact hnotsame ⟨fun _ => hP, fun _ => hPi⟩
      · intro hnotPi
        by_contra hnotP
        exact hnotsame ⟨fun hPi => (hnotP hPi).elim, fun hP => (hnotPi hP).elim⟩
    have hparity : ∀ i, i ≤ L →
        (((∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j) ↔ (∃ j ∈ J0, b0 = simpleRoot j)) ↔
          Even i) := by
      intro i
      induction i with
      | zero =>
          intro _
          rw [hvert0]
          constructor
          · intro _; exact ⟨0, by omega⟩
          · intro _; exact Iff.rfl
      | succ i ih =>
          intro hi
          have hi' : i ≤ L := by omega
          have hlt : i < L := by omega
          have ih' := ih hi'
          have hstep := halt i hlt
          have hEv : Even (i + 1) ↔ ¬ Even i := by
            constructor
            · intro h he
              rcases h with ⟨k, hk⟩
              rcases he with ⟨m, hm⟩
              omega
            · intro hne
              rcases Nat.even_or_odd i with he | ho
              · exact absurd he hne
              · rcases ho with ⟨k, hk⟩
                refine ⟨k + 1, ?_⟩
                omega
          by_cases hei : Even i
          · have hPiP0 := ih'.mpr hei
            have hfalse :
                ¬ (((∃ j ∈ J0, (pM.getVert (i + 1)).1 = simpleRoot j) ↔
                  (∃ j ∈ J0, b0 = simpleRoot j))) := by
              intro hiff
              by_cases hP0 : ∃ j ∈ J0, b0 = simpleRoot j
              · have hP := hiff.mpr hP0
                have hPi := hPiP0.mpr hP0
                exact (hstep.mp hPi) hP
              · have hnotPi : ¬ ∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j := by
                  intro hPi
                  exact hP0 (hPiP0.mp hPi)
                have hP : ∃ j ∈ J0, (pM.getVert (i + 1)).1 = simpleRoot j := by
                  by_contra hnotP
                  exact hnotPi (hstep.mpr hnotP)
                exact hP0 (hiff.mp hP)
            have hnotEv : ¬ Even (i + 1) := fun h => (hEv.mp h) hei
            constructor
            · intro h
              exact absurd h hfalse
            · intro h
              exact absurd h hnotEv
          · have hnotiff :
                ¬ (((∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j) ↔
                  (∃ j ∈ J0, b0 = simpleRoot j))) := by
              intro h
              exact hei (ih'.mp h)
            have hPiff :
                ((∃ j ∈ J0, (pM.getVert (i + 1)).1 = simpleRoot j) ↔
                  (∃ j ∈ J0, b0 = simpleRoot j)) := by
              constructor
              · intro hP
                by_contra hnotP0
                have hnotPi : ¬ ∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j := by
                  intro hPi
                  exact (hstep.mp hPi) hP
                apply hnotiff
                constructor
                · intro hPi
                  exact (hnotPi hPi).elim
                · intro hP0
                  exact (hnotP0 hP0).elim
              · intro hP0
                by_contra hnotP
                have hPi : ∃ j ∈ J0, (pM.getVert i).1 = simpleRoot j := hstep.mpr hnotP
                apply hnotiff
                constructor
                · intro _
                  exact hP0
                · intro _
                  exact hPi
            have hEv1 : Even (i + 1) := hEv.mpr hei
            constructor
            · intro _
              exact hEv1
            · intro _
              exact hPiff
    have hb0not : ¬ ∃ j ∈ J0, b0 = simpleRoot j := by
      intro hb0J
      have hspec : ∀ k : Fin (J0.card + 1),
          ∃ j ∈ J0, (pM.getVert (2 * k.1)).1 = simpleRoot j := by
        intro k
        have hi : 2 * k.1 ≤ L := by
          have hk : k.1 ≤ J0.card := Nat.le_of_lt_succ k.isLt
          omega
        have hpar := (hparity (2 * k.1) hi).mpr ⟨k.1, by omega⟩
        exact hpar.mpr hb0J
      let idxMap : Fin (J0.card + 1) → {j // j ∈ J0} := fun k =>
        ⟨Classical.choose (hspec k), (Classical.choose_spec (hspec k)).1⟩
      have hidx : ∀ k : Fin (J0.card + 1), (pM.getVert (2 * k.1)).1 =
          simpleRoot (idxMap k).1 := fun k => (Classical.choose_spec (hspec k)).2
      have hinj : Function.Injective idxMap := by
        intro k1 k2 hk
        apply Fin.ext
        have hs : simpleRoot (idxMap k1).1 = simpleRoot (idxMap k2).1 := by
          simpa using congrArg (fun z : {j // j ∈ J0} => simpleRoot z.1) hk
        have hv : (pM.getVert (2 * k1.1)).1 = (pM.getVert (2 * k2.1)).1 := by
          rw [hidx k1, hidx k2, hs]
        have heq : pM.getVert (2 * k1.1) = pM.getVert (2 * k2.1) := Subtype.ext hv
        have := hpM.getVert_injOn
          (by rw [Set.mem_ofPred, hplen]; omega)
          (by rw [Set.mem_ofPred, hplen]; omega) heq
        omega
      have hle := Fintype.card_le_of_injective idxMap hinj
      simp [Fintype.card_fin, Fintype.card_coe] at hle
    have huJ : ∃ j ∈ J0, u = simpleRoot j := by
      have hi : 1 ≤ L := by omega
      have hnotEv : ¬ Even 1 := by
        intro h
        rcases h with ⟨k, hk⟩
        omega
      have hnotiff : ¬ (((∃ j ∈ J0, (pM.getVert 1).1 = simpleRoot j) ↔
          (∃ j ∈ J0, b0 = simpleRoot j))) := by
        intro h
        exact hnotEv ((hparity 1 hi).mp h)
      have hPu : ∃ j ∈ J0, (pM.getVert 1).1 = simpleRoot j := by
        by_contra hnot
        apply hnotiff
        constructor
        · intro hP
          exact (hnot hP).elim
        · intro hP0
          exact (hb0not hP0).elim
      rcases hPu with ⟨j, hj, hjv⟩
      have hu1 : (pM.getVert 1).1 = u := by
        simpa [uV] using congrArg Subtype.val hgetM1
      exact ⟨j, hj, hu1 ▸ hjv⟩
    obtain ⟨j, hj, huj⟩ := huJ
    have hcolj : χ.colour j = Y := ((hJ0 j).mp hj).1
    have hB2 {x y : B →₀ ℝ} (hx : x ∈ F73.canonSimple cs (F73.fixer cs U))
        (hy : y ∈ F73.canonSimple cs (F73.fixer cs U)) (hne : x ≠ y)
        (hB : F16.CoxeterMatrix.geometricForm M x y ≠ 0) :
        2 * F16.CoxeterMatrix.geometricForm M x y = -1 := by
      rcases canon_gram cs hall3 U x y hx hy hne with h0 | hhalf
      · exact absurd h0 hB
      · exact hhalf
    have hBs : 2 * F16.CoxeterMatrix.geometricForm M b0 s = -1 :=
      hB2 hb0.1 hs.1.1 hs.2.1.symm hs.2.2
    have hBt : 2 * F16.CoxeterMatrix.geometricForm M b0 t = -1 :=
      hB2 hb0.1 ht.1.1 ht.2.1.symm ht.2.2
    have hBu : 2 * F16.CoxeterMatrix.geometricForm M b0 u = -1 :=
      hB2 hb0.1 hu.1.1 hub0.symm hu.2.2
    have horthNbr {x y : B →₀ ℝ} (hx : x ∈ Nbr) (hy : y ∈ Nbr) (hxy : x ≠ y) :
        F16.CoxeterMatrix.geometricForm M x y = 0 := by
      by_contra hne0
      let vx : {v // v ∈ SC} := ⟨x, hx.1⟩
      let vy : {v // v ∈ SC} := ⟨y, hy.1⟩
      have hx0 : vx ≠ v0 := by
        intro h
        exact hx.2.1 (congrArg Subtype.val h)
      have hy0 : vy ≠ v0 := by
        intro h
        exact hy.2.1 (congrArg Subtype.val h)
      have hxyv : vx ≠ vy := by
        intro h
        exact hxy (congrArg Subtype.val h)
      have hadj_x0 : G.Adj vx v0 := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        refine ⟨hx.2.1, Or.inl ?_⟩
        rw [F16.Glue.geometricForm_comm]
        exact hx.2.2
      have hadj_0y : G.Adj v0 vy := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hy.2.1.symm, Or.inl hy.2.2⟩
      have hadj_xy : G.Adj vx vy := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hxy, Or.inl hne0⟩
      let pShort : G.Walk vx vy := SimpleGraph.Walk.cons hadj_xy SimpleGraph.Walk.nil
      let pLong : G.Walk vx vy :=
        SimpleGraph.Walk.cons hadj_x0 (SimpleGraph.Walk.cons hadj_0y SimpleGraph.Walk.nil)
      have hShort : pShort.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simp only [pShort, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        refine List.Nodup.cons ?_ (List.nodup_singleton _)
        intro hmem
        simp only [List.mem_singleton] at hmem
        exact hxyv hmem
      have hLong : pLong.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simp only [pLong, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.nodup_singleton _))
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact hx0 h
          · exact hxyv h
          · cases h
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact hy0.symm h
          · cases h
      have heq := (htree.existsUnique_path vx vy).unique hShort hLong
      have hlen : pShort.length = pLong.length := congrArg SimpleGraph.Walk.length heq
      simp [pShort, pLong, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    have hadj12 := pz.adj_getVert_succ (show 1 < pz.length by omega)
    have hBuv : F16.CoxeterMatrix.geometricForm M u v2 ≠ 0 := by
      have hf := adj_data hadj12
      rw [hget1] at hf
      simpa [uV, v2] using hf.2
    have hsv : F16.CoxeterMatrix.geometricForm M s v2 = 0 := by
      by_contra hne0
      have hsvne : s ≠ v2 := by
        intro h
        have hsu0 := horthNbr hs hu hsu
        rw [h, F16.Glue.geometricForm_comm] at hsu0
        exact hBuv hsu0
      let sV : {v // v ∈ SC} := ⟨s, hs.1⟩
      let v2V : {v // v ∈ SC} := ⟨v2, hv2SC⟩
      have hadj_0s : G.Adj v0 sV := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hs.2.1.symm, Or.inl hs.2.2⟩
      have hadj_0u : G.Adj v0 uV := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hub0.symm, Or.inl hu.2.2⟩
      have hadj_uv : G.Adj uV v2V := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hv2ne.symm, Or.inl hBuv⟩
      have hadj_sv : G.Adj sV v2V := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hsvne, Or.inl hne0⟩
      let pU : G.Walk v0 v2V :=
        SimpleGraph.Walk.cons hadj_0u (SimpleGraph.Walk.cons hadj_uv SimpleGraph.Walk.nil)
      let pS : G.Walk v0 v2V :=
        SimpleGraph.Walk.cons hadj_0s (SimpleGraph.Walk.cons hadj_sv SimpleGraph.Walk.nil)
      have hpU : pU.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simp only [pU, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.nodup_singleton _))
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact hub0.symm (congrArg Subtype.val h)
          · exact hv2b0.symm (congrArg Subtype.val h)
          · cases h
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact hv2ne.symm (congrArg Subtype.val h)
          · cases h
      have hpS : pS.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simp only [pS, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.nodup_singleton _))
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact hs.2.1.symm (congrArg Subtype.val h)
          · exact hv2b0.symm (congrArg Subtype.val h)
          · cases h
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact hsvne (congrArg Subtype.val h)
          · cases h
      have heq := (htree.existsUnique_path v0 v2V).unique hpU hpS
      have hmid : pU.getVert 1 = pS.getVert 1 := by rw [heq]
      have hmu : pU.getVert 1 = uV := by
        simp [pU, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hms : pS.getVert 1 = sV := by
        simp [pS, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hval : u = s := by simpa [hmu, hms, uV, sV] using congrArg Subtype.val hmid
      exact hsu hval.symm
    have htv : F16.CoxeterMatrix.geometricForm M t v2 = 0 := by
      by_contra hne0
      have htvne : t ≠ v2 := by
        intro h
        have htu0 := horthNbr ht hu htu
        rw [h, F16.Glue.geometricForm_comm] at htu0
        exact hBuv htu0
      let tV : {v // v ∈ SC} := ⟨t, ht.1⟩
      let v2V : {v // v ∈ SC} := ⟨v2, hv2SC⟩
      have hadj_0t : G.Adj v0 tV := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨ht.2.1.symm, Or.inl ht.2.2⟩
      have hadj_0u : G.Adj v0 uV := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hub0.symm, Or.inl hu.2.2⟩
      have hadj_uv : G.Adj uV v2V := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨hv2ne.symm, Or.inl hBuv⟩
      have hadj_tv : G.Adj tV v2V := by
        rw [SimpleGraph.induce_adj, formGraph, SimpleGraph.fromRel_adj]
        exact ⟨htvne, Or.inl hne0⟩
      let pU : G.Walk v0 v2V :=
        SimpleGraph.Walk.cons hadj_0u (SimpleGraph.Walk.cons hadj_uv SimpleGraph.Walk.nil)
      let pT : G.Walk v0 v2V :=
        SimpleGraph.Walk.cons hadj_0t (SimpleGraph.Walk.cons hadj_tv SimpleGraph.Walk.nil)
      have hpU : pU.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simp only [pU, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.nodup_singleton _))
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact hub0.symm (congrArg Subtype.val h)
          · exact hv2b0.symm (congrArg Subtype.val h)
          · cases h
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact hv2ne.symm (congrArg Subtype.val h)
          · cases h
      have hpT : pT.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        simp only [pT, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        refine List.Nodup.cons ?_ (List.Nodup.cons ?_ (List.nodup_singleton _))
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h | h
          · exact ht.2.1.symm (congrArg Subtype.val h)
          · exact hv2b0.symm (congrArg Subtype.val h)
          · cases h
        · intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact htvne (congrArg Subtype.val h)
          · cases h
      have heq := (htree.existsUnique_path v0 v2V).unique hpU hpT
      have hmid : pU.getVert 1 = pT.getVert 1 := by rw [heq]
      have hmu : pU.getVert 1 = uV := by
        simp [pU, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hmt : pT.getVert 1 = tV := by
        simp [pT, SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hval : u = t := by simpa [hmu, hmt, uV, tV] using congrArg Subtype.val hmid
      exact htu hval.symm
    have hb0v2 : F16.CoxeterMatrix.geometricForm M b0 v2 = 0 := by
      rcases canon_gram cs hall3 U b0 v2 hb0.1 hv2SC.1 hv2b0.symm with h0 | hhalf
      · exact h0
      · have hne0 : F16.CoxeterMatrix.geometricForm M b0 v2 ≠ 0 := by
          intro h
          rw [h] at hhalf
          norm_num at hhalf
        have hvN : v2 ∈ Nbr := ⟨hv2SC, hv2b0, hne0⟩
        exact False.elim (hv2ne (honlyu v2 hvN (by simpa [FixS, δ, dW] using hv2fix)))
    have hst0 : F16.CoxeterMatrix.geometricForm M s t = 0 := horthNbr hs ht hst
    have hsu0 : F16.CoxeterMatrix.geometricForm M s u = 0 := horthNbr hs hu hsu
    have htu0 : F16.CoxeterMatrix.geometricForm M t u = 0 := horthNbr ht hu htu
    have hsroot : s ∈ roots cs :=
      ((F73.RootApi.mem_rootsIn_iff cs _ s).mp
        ((F73.RootApi.mem_canonSimple_iff cs _ s).mp hs.1.1).1).1
    have htroot : t ∈ roots cs :=
      ((F73.RootApi.mem_rootsIn_iff cs _ t).mp
        ((F73.RootApi.mem_canonSimple_iff cs _ t).mp ht.1.1).1).1
    have hb0root : b0 ∈ roots cs :=
      ((F73.RootApi.mem_rootsIn_iff cs _ b0).mp
        ((F73.RootApi.mem_canonSimple_iff cs _ b0).mp hb0.1).1).1
    have hrefl_t : sig cs (rootRefl cs t) b0 = b0 + t := by
      rw [F73.RootApi.rootRefl_apply cs htroot]
      have hcoef : 2 * F16.CoxeterMatrix.geometricForm M t b0 = -1 := by
        rw [F16.Glue.geometricForm_comm]
        exact hBt
      rw [hcoef]
      simp [sub_eq_add_neg, neg_one_smul, neg_neg, add_comm]
    have hrefl_s : sig cs (rootRefl cs s) (b0 + t) = b0 + s + t := by
      rw [F73.RootApi.rootRefl_apply cs hsroot]
      have hcoef : 2 * F16.CoxeterMatrix.geometricForm M s (b0 + t) = -1 := by
        have hadd := (F16.CoxeterMatrix.geometricForm M s).map_add b0 t
        have hstf : F16.CoxeterMatrix.geometricForm M s t = 0 := hst0
        have hsb : 2 * F16.CoxeterMatrix.geometricForm M s b0 = -1 := by
          rw [F16.Glue.geometricForm_comm]
          exact hBs
        rw [hadd, hstf, add_zero]
        exact hsb
      rw [hcoef]
      simp [sub_eq_add_neg, neg_one_smul, neg_neg, add_comm, add_left_comm, add_assoc]
    let ρ : B →₀ ℝ := b0 + s + t
    have hρC : ρ ∈ C := by
      have h1 := hrefC t ht.1.2 b0 hb0.2
      rw [hrefl_t] at h1
      have h2 := hrefC s hs.1.2 (b0 + t) h1
      simpa [ρ, hrefl_s] using h2
    have hρroot : ρ ∈ roots cs := by
      have h1 := F16.Glue.geometricRepresentation_mem_roots cs (rootRefl cs t) hb0root
      rw [hrefl_t] at h1
      have h2 := F16.Glue.geometricRepresentation_mem_roots cs (rootRefl cs s) h1
      simpa [ρ, hrefl_s] using h2
    have hnn {x : B →₀ ℝ} (hx : x ∈ F73.canonSimple cs (F73.fixer cs U)) (i : B) : 0 ≤ x i :=
      ((F73.RootApi.mem_positiveRoots_iff cs x).mp
        ((F73.RootApi.mem_canonSimple_iff cs _ x).mp hx).2.1).2 i
    have hρpos : ρ ∈ positiveRoots cs := by
      refine ⟨hρroot, ?_⟩
      intro i
      have hs0 := hnn hs.1.1 i
      have hb00 := hnn hb0.1 i
      have ht0 := hnn ht.1.1 i
      simp only [ρ, Finsupp.add_apply]
      linarith
    have hδρ : δ ρ = ρ := by
      have hsum : δ ρ = δ b0 + δ s + δ t := by simp [ρ, map_add]
      rw [hsum, hb0fix, hδs, hδt]
      simp [ρ, add_comm, add_left_comm, add_assoc]
    have hρb0 : F16.CoxeterMatrix.geometricForm M b0 ρ = 0 := by
      have hadd := (F16.CoxeterMatrix.geometricForm M b0).map_add (b0 + s) t
      have hadd2 := (F16.CoxeterMatrix.geometricForm M b0).map_add b0 s
      have hself := F73.RootApi.form_root_self cs hb0root
      have hsum : F16.CoxeterMatrix.geometricForm M b0 ρ =
          F16.CoxeterMatrix.geometricForm M b0 b0 + F16.CoxeterMatrix.geometricForm M b0 s +
            F16.CoxeterMatrix.geometricForm M b0 t := by
        rw [show ρ = (b0 + s) + t by simp [ρ, add_assoc], hadd, hadd2, add_assoc]
      rw [hsum, hself]
      have hsb : F16.CoxeterMatrix.geometricForm M b0 s = -1 / 2 := by
        have h2 := hBs
        linarith
      have htb : F16.CoxeterMatrix.geometricForm M b0 t = -1 / 2 := by
        have h2 := hBt
        linarith
      linarith
    have hρv2 : F16.CoxeterMatrix.geometricForm M ρ v2 = 0 := by
      have h1 := (F16.CoxeterMatrix.geometricForm M v2).map_add (b0 + s) t
      have h2 := (F16.CoxeterMatrix.geometricForm M v2).map_add b0 s
      have hsum : F16.CoxeterMatrix.geometricForm M v2 ρ =
          F16.CoxeterMatrix.geometricForm M v2 b0 + F16.CoxeterMatrix.geometricForm M v2 s +
            F16.CoxeterMatrix.geometricForm M v2 t := by
        rw [show ρ = (b0 + s) + t by simp [ρ, add_assoc], h1, h2, add_assoc]
      rw [← F16.Glue.geometricForm_comm, hsum]
      have hb : F16.CoxeterMatrix.geometricForm M v2 b0 = 0 := by
        rw [F16.Glue.geometricForm_comm]; exact hb0v2
      have hs0 : F16.CoxeterMatrix.geometricForm M v2 s = 0 := by
        rw [F16.Glue.geometricForm_comm]; exact hsv
      have ht0 : F16.CoxeterMatrix.geometricForm M v2 t = 0 := by
        rw [F16.Glue.geometricForm_comm]; exact htv
      rw [hb, hs0, ht0]
      norm_num
    have hnotfix_simple {x : B →₀ ℝ} (hxne : δ x ≠ x) : ∀ k ∈ J0, x ≠ simpleRoot k := by
      intro k hk hxk
      have hJsub : ∀ i ∈ J0, i ∈ Finset.univ \ I ∧ χ.colour i = Y := by
        intro i hi
        exact ⟨hJ0sub hi, ((hJ0 i).mp hi).1⟩
      have hfix := hfix20 (Finset.univ \ I) Y J0 hJsub k hk
      exact hxne (by simpa [δ, dW, hxk] using hfix)
    have hsnefix : δ s ≠ s := fun h => hst (h.symm.trans hδs)
    have htnefix : δ t ≠ t := fun h => hst ((h.symm.trans hδt).symm)
    have hsnot : ∀ k ∈ J0, s ≠ simpleRoot k := hnotfix_simple hsnefix
    have htnot : ∀ k ∈ J0, t ≠ simpleRoot k := hnotfix_simple htnefix
    have hb0not' : ∀ k ∈ J0, b0 ≠ simpleRoot k := fun k hk h => hb0not ⟨k, hk, h⟩
    have hv2fix' : δ v2 = v2 := by simpa [v2] using hv2fix
    have hv2not : ∀ k ∈ J0, v2 ≠ simpleRoot k := by
      intro k hk hv
      have hsame : (∃ i ∈ J0, u = simpleRoot i) ↔ (∃ i ∈ J0, v2 = simpleRoot i) :=
        ⟨fun _ => ⟨k, hk, hv⟩, fun _ => ⟨j, hj, huj⟩⟩
      exact hBuv (h39bip u v2 hu.1.1 hv2SC.1 hu.1.2 hv2SC.2
        (by simpa [δ, dW] using huVfix) (by simpa [δ, dW] using hv2fix') hv2ne.symm hsame)
    let D : Finset B := I.filter (fun i => χ.colour i = Y) ∪ J0
    have supp_one {x : B →₀ ℝ} (hxC : x ∈ C) (hxcan : x ∈ F73.canonSimple cs (F73.fixer cs U))
        (hxnot : ∀ k ∈ J0, x ≠ simpleRoot k) : ∀ i ∈ D, x i = 0 := by
      intro i hi
      simp only [D, Finset.mem_union, Finset.mem_filter] at hi
      rcases hi with ⟨hiI, -⟩ | hiJ
      · exact hCI x hxC i hiI
      · exact hmulti x hxcan hxC hxnot i hiJ
    have hρsupp : ∀ i ∈ D, ρ i = 0 := by
      intro i hi
      have hb := supp_one hb0.2 hb0.1 hb0not' i hi
      have hsz := supp_one hs.1.2 hs.1.1 hsnot i hi
      have htz := supp_one ht.1.2 ht.1.1 htnot i hi
      simp only [ρ, Finsupp.add_apply]
      linarith
    have hfilter : (Finset.univ \ D).filter (fun i => χ.colour i = Y) =
        ((Finset.univ \ I) \ J0).filter (fun i => χ.colour i = Y) := by
      ext i
      constructor
      · intro hi
        rw [Finset.mem_filter] at hi
        rcases hi with ⟨hiD, hcol⟩
        rw [Finset.mem_sdiff] at hiD
        rcases hiD with ⟨-, hnotD⟩
        rw [Finset.mem_filter]
        refine ⟨?_, hcol⟩
        rw [Finset.mem_sdiff, Finset.mem_sdiff]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hiI
          apply hnotD
          rw [Finset.mem_union, Finset.mem_filter]
          exact Or.inl ⟨hiI, hcol⟩
        · intro hiJ
          apply hnotD
          rw [Finset.mem_union]
          exact Or.inr hiJ
      · intro hi
        rw [Finset.mem_filter] at hi
        rcases hi with ⟨hiJ, hcol⟩
        rw [Finset.mem_sdiff] at hiJ
        rcases hiJ with ⟨hiI, hnotJ⟩
        rw [Finset.mem_sdiff] at hiI
        rcases hiI with ⟨-, hnotI⟩
        rw [Finset.mem_filter]
        refine ⟨?_, hcol⟩
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hD
        rw [Finset.mem_union] at hD
        rcases hD with hIf | hJ
        · rw [Finset.mem_filter] at hIf
          exact hnotI hIf.1
        · exact hnotJ hJ
    have hprod : prodOn cs χ (Finset.univ \ D) Y = dW := by
      rw [hdK]
      simp only [prodOn, hfilter]
    have fixD {x : B →₀ ℝ} (hx : δ x = x) :
        sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) x = x := by
      rw [hcolj, hprod]
      simpa [δ] using hx
    have hpairρ : 2 * F16.CoxeterMatrix.geometricForm M ρ u = -1 := by
      have h1 := (F16.CoxeterMatrix.geometricForm M u).map_add (b0 + s) t
      have h2 := (F16.CoxeterMatrix.geometricForm M u).map_add b0 s
      have hsum : F16.CoxeterMatrix.geometricForm M u ρ =
          F16.CoxeterMatrix.geometricForm M u b0 + F16.CoxeterMatrix.geometricForm M u s +
            F16.CoxeterMatrix.geometricForm M u t := by
        rw [show ρ = (b0 + s) + t by simp [ρ, add_assoc], h1, h2, add_assoc]
      have hb : F16.CoxeterMatrix.geometricForm M u b0 =
          F16.CoxeterMatrix.geometricForm M b0 u := by
        rw [F16.Glue.geometricForm_comm]
      have hsuρ : F16.CoxeterMatrix.geometricForm M u s = 0 := by
        rw [F16.Glue.geometricForm_comm]; exact hsu0
      have htuρ : F16.CoxeterMatrix.geometricForm M u t = 0 := by
        rw [F16.Glue.geometricForm_comm]; exact htu0
      have hbv : F16.CoxeterMatrix.geometricForm M b0 u = -1 / 2 := by
        have h2u := hBu
        linarith
      rw [← F16.Glue.geometricForm_comm, hsum, hb, hsuρ, htuρ, hbv]
      norm_num
    have hpairb0 : 2 * F16.CoxeterMatrix.geometricForm M b0 (simpleRoot j) = -1 := by
      simpa [huj] using hBu
    have hpairv2 : 2 * F16.CoxeterMatrix.geometricForm M v2 (simpleRoot j) = -1 := by
      have hneB : F16.CoxeterMatrix.geometricForm M v2 u ≠ 0 := by
        rw [F16.Glue.geometricForm_comm]
        exact hBuv
      simpa [huj] using hB2 hv2SC.1 hu.1.1 hv2ne hneB
    have hpairρj : 2 * F16.CoxeterMatrix.geometricForm M ρ (simpleRoot j) = -1 := by
      simpa [huj] using hpairρ
    have xpos_b0 : b0 ∈ positiveRoots cs :=
      ((F73.RootApi.mem_canonSimple_iff cs (F73.fixer cs U) b0).mp hb0.1).2.1
    have xpos_v2 : v2 ∈ positiveRoots cs :=
      ((F73.RootApi.mem_canonSimple_iff cs (F73.fixer cs U) v2).mp hv2SC.1).2.1
    let bvec : Fin 3 → B →₀ ℝ := fun k => if k = 0 then b0 else if k = 1 then ρ else v2
    have hbv0 : bvec 0 = b0 := by simp [bvec]
    have hbv1 : bvec 1 = ρ := by simp [bvec]
    have hbv2 : bvec 2 = v2 := by simp [bvec]
    have hcolour := h21 c0 N0 hN0 h3 hall3 j D
      (Finset.mem_union.mpr (Or.inr hj))
      (by
        intro i hi
        simp only [D, Finset.mem_union, Finset.mem_filter] at hi
        rcases hi with ⟨-, hcol⟩ | hiJ
        · rw [hcol, hcolj]
        · rw [((hJ0 i).mp hiJ).1, hcolj])
      bvec
      (by
        intro k
        fin_cases k
        · simpa [hbv0] using xpos_b0
        · simpa [hbv1] using hρpos
        · simpa [hbv2] using xpos_v2)
      (by
        intro k i hi
        fin_cases k
        · simpa [hbv0] using supp_one hb0.2 hb0.1 hb0not' i hi
        · simpa [hbv1] using hρsupp i hi
        · simpa [hbv2] using supp_one hv2SC.2 hv2SC.1 hv2not i hi)
      (by
        intro k l hkl
        fin_cases k <;> fin_cases l <;> simp [bvec] at hkl ⊢
        · exact hρb0
        · exact hb0v2
        · rw [F16.Glue.geometricForm_comm]; exact hρb0
        · exact hρv2
        · rw [F16.Glue.geometricForm_comm]; exact hb0v2
        · rw [F16.Glue.geometricForm_comm]; exact hρv2)
      (by
        intro k
        fin_cases k
        · simpa [hbv0] using fixD hb0fix
        · simpa [hbv1] using fixD hδρ
        · simpa [hbv2] using fixD hv2fix')
      (by
        intro k
        fin_cases k
        · simpa [hbv0] using hpairb0
        · simpa [hbv1] using hpairρj
        · simpa [hbv2] using hpairv2)
      hirr
      (by
        intro β hβ i
        refine F73.all3_integral cs Set.univ ?_ β hβ (by simp) i
        intro u _ v _ huv
        by_cases hadj : (coxeterGraph M).Adj u v
        · exact Or.inr (hall3 u v hadj)
        · refine Or.inl ?_
          by_contra hne
          exact hadj ⟨huv, Or.inl hne⟩)
      (fun β hβ => F73.root_support_connected cs β hβ)
    exact hYc (hcolour.symm.trans hcolj)

/-- (4) N41 + N43: on the colour opposite the ambient branch every kept tripod component has `trOn ≤ 0`. -/
theorem opp_tripod_trace [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) (Y : Bool) (I : Finset B) (U : Submodule ℝ (B →₀ ℝ))
    (C : Set (B →₀ ℝ)) (J0 : Finset B)
    (hC : F73.IsRootComponent cs (F73.fixer cs U) C)
    (hJ0 : ∀ j, j ∈ J0 ↔ χ.colour j = Y ∧ j ∉ I ∧ simpleRoot j ∈ C)
    (hCt : ∀ β ∈ C, sig cs (prodOn cs χ (Finset.univ \ I) Y) β ∈ C)
    (hCI : ∀ b ∈ C, ∀ i ∈ I, b i = 0)
    (hmulti : ∀ b ∈ F73.canonSimple cs (F73.fixer cs U), b ∈ C → (∀ j ∈ J0, b ≠ simpleRoot j) →
      ∀ j ∈ J0, b j = 0)
    (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
    (c0 : B) (N0 : Finset B) (hN0 : ∀ b, b ∈ N0 ↔ (coxeterGraph M).Adj c0 b) (h3 : N0.card = 3)
    (hYc : χ.colour c0 ≠ Y)
    (h21 : ∀ (c : B) (N : Finset B) (hN : ∀ b, b ∈ N ↔ (coxeterGraph M).Adj c b) (h3 : N.card = 3)
      (hall3 : ∀ u v, (coxeterGraph M).Adj u v → M u v = 3)
      (j : B) (D : Finset B) (hjD : j ∈ D) (hDY : ∀ i ∈ D, χ.colour i = χ.colour j)
      (b : Fin 3 → B →₀ ℝ) (hpos : ∀ k, b k ∈ positiveRoots cs)
      (hsupp : ∀ k, ∀ i ∈ D, b k i = 0)
      (horth : ∀ k l, k ≠ l → F16.CoxeterMatrix.geometricForm M (b k) (b l) = 0)
      (hfix : ∀ k, sig cs (prodOn cs χ (Finset.univ \ D) (χ.colour j)) (b k) = b k)
      (hpair : ∀ k, 2 * F16.CoxeterMatrix.geometricForm M (b k) (simpleRoot j) = -1)
      (hirr : IsIrreducible M)
      (hint : ∀ β ∈ roots cs, ∀ i, ∃ z : ℤ, β i = z)
      (hconnsupp : ∀ b ∈ roots cs, ((coxeterGraph M).induce {i | b i ≠ 0}).Connected),
      χ.colour j = χ.colour c)
    (h25 : ∀ (J J0 : Finset B) (Y : Bool) (hJ0 : J0 ⊆ J),
      prodOn cs χ J0 Y * prodOn cs χ J Y = prodOn cs χ (J \ J0) Y)
    (htree26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs (F73.fixer cs U) C),
      ((formGraph M).induce (F73.canonSimple cs (F73.fixer cs U) ∩ C)).IsTree)
    (hdeg26 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U)),
      {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∧ c ≠ b ∧ F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 3)
    (hno222 : ∀ (U : Submodule ℝ (B →₀ ℝ)) (f : Fin 7 → B →₀ ℝ) (hf : Function.Injective f)
      (hfS : ∀ k, f k ∈ F73.canonSimple cs (F73.fixer cs U)),
      ¬ ((formGraph M).Adj (f 0) (f 1) ∧ (formGraph M).Adj (f 1) (f 2) ∧ (formGraph M).Adj (f 0) (f 3) ∧
        (formGraph M).Adj (f 3) (f 4) ∧ (formGraph M).Adj (f 0) (f 5) ∧ (formGraph M).Adj (f 5) (f 6)))
    (hpos20 : ∀ (J : Finset B) (Y : Bool) (C : Set (B →₀ ℝ)) (J0 : Finset B)
      (hJ0 : ∀ j, j ∈ J0 ↔ j ∈ J ∧ χ.colour j = Y ∧ simpleRoot j ∈ C)
      (hCt : ∀ β ∈ C, sig cs (prodOn cs χ J Y) β ∈ C)
      (hCs : ∀ j ∈ J0, ∀ β ∈ C, sig cs (cs.simple j) β ∈ C)
      (β : B →₀ ℝ) (hβC : β ∈ C) (hβ : β ∈ positiveRoots cs),
      sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ C ∧
        sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) β ∈ positiveRoots cs)
    (hfix20 : ∀ (J : Finset B) (Y : Bool) (J0 : Finset B) (hJ0 : ∀ j ∈ J0, j ∈ J ∧ χ.colour j = Y) (j : B)
      (hj : j ∈ J0), sig cs (prodOn cs χ J0 Y * prodOn cs χ J Y) (simpleRoot j) = simpleRoot j)
    (h39perm : ∀ (P : Subgroup W) (C : Set (B →₀ ℝ)) (hC : F73.IsRootComponent cs P C) (d : W)
      (hdC : ∀ β ∈ C, sig cs d β ∈ C) (hdpos : ∀ β ∈ C, β ∈ positiveRoots cs → sig cs d β ∈ positiveRoots cs)
      (b : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs P ∩ C),
      sig cs d b ∈ F73.canonSimple cs P ∩ C)
    (h39basis : Submodule.span ℝ (F73.canonSimple cs (F73.fixer cs U) ∩ C) = Submodule.span ℝ C)
    (h39bip : ∀ (b b' : B →₀ ℝ) (hb : b ∈ F73.canonSimple cs (F73.fixer cs U))
      (hb' : b' ∈ F73.canonSimple cs (F73.fixer cs U)) (hbC : b ∈ C) (hbC' : b' ∈ C)
      (hdb : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b)
      (hdb' : sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b' = b')
      (hne : b ≠ b') (hcls : (∃ j ∈ J0, b = simpleRoot j) ↔ (∃ j ∈ J0, b' = simpleRoot j)),
      F16.CoxeterMatrix.geometricForm M b b' = 0)
    (h39count : trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) =
      ((F73.canonSimple cs (F73.fixer cs U) ∩ C ∩
          {b | sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b}).ncard : ℝ) -
        2 * (J0.card : ℝ))
    (h39moved : (∃ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
        sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ≠ b) →
      |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1)
    (h39fixed : (∀ b ∈ C, sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b) →
      trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 2 ∧
      ((∀ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
          {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b ∧
            F16.CoxeterMatrix.geometricForm M b c ≠ 0}.ncard ≤ 2) →
        |trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C)| ≤ 1) ∧
      (∀ b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
        3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
            F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard →
        (∀ j ∈ J0, b0 ≠ simpleRoot j) →
        trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 0))
    (b0 : B →₀ ℝ) (hb0 : b0 ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C)
    (hb03 : 3 ≤ {c | c ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm M b0 c ≠ 0}.ncard) :
    trOn (sig cs (prodOn cs χ (Finset.univ \ I) Y)) (Submodule.span ℝ C) ≤ 0 := by
  classical
  let dW : W := prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y
  let δ : Module.End ℝ (B →₀ ℝ) := sig cs dW
  let SC : Set (B →₀ ℝ) := F73.canonSimple cs (F73.fixer cs U) ∩ C
  by_cases hfixSC : ∀ b ∈ SC, δ b = b
  · have hfixspan : ∀ x ∈ Submodule.span ℝ SC, δ x = x := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ => δ y = y)
        (fun y hy => hfixSC y hy)
        δ.map_zero
        (fun y z _ _ hy hz => by simp only [map_add, hy, hz])
        (fun a y _ hy => by simp only [map_smul, hy])
        hx
    have hall : ∀ b ∈ C,
        sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b = b := by
      intro b hb
      have hbSC : b ∈ Submodule.span ℝ SC :=
        h39basis.symm ▸ Submodule.subset_span hb
      simpa [δ, dW] using hfixspan b hbSC
    have hnot : ∀ j ∈ J0, b0 ≠ simpleRoot j :=
      centre_not_J0 cs hirr χ Y I U C J0 hC hJ0 hCI hmulti hall3 c0 N0 hN0 h3 hYc h21 h25
        htree26 hall b0 hb0 hb03
    exact (h39fixed hall).2.2 b0 hb0 hb03 hnot
  · have hex : ∃ b ∈ SC, δ b ≠ b := by
      by_contra hnot
      apply hfixSC
      intro b hb
      by_contra hne
      exact hnot ⟨b, hb, hne⟩
    obtain ⟨b, hb, hbne⟩ := hex
    have hmove : ∃ b ∈ F73.canonSimple cs (F73.fixer cs U) ∩ C,
        sig cs (prodOn cs χ J0 Y * prodOn cs χ (Finset.univ \ I) Y) b ≠ b :=
      ⟨b, hb, by simpa [δ, dW] using hbne⟩
    exact outer_trace_le_zero cs hirr χ Y I U C J0 hC hJ0 hCt hCI hmulti hall3 c0 N0 hN0 h3 hYc
      h21 h25 htree26 hdeg26 hno222 hpos20 hfix20 h39perm h39bip h39count h39moved hmove b0 hb0 hb03

end Core

end HXT51
