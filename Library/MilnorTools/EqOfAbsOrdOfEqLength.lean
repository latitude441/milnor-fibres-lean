/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SubMemMov
public import Library.MilnorTools.LayerCounts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Counts of noncrossing chains and faces by the type of a flat, and characteristic polynomials

HAND PROOF. Let `c` be a Coxeter element, `h` the Coxeter number, `X` a flat, `K(X; m)` the number of chains with `m` steps below `c` that start at an element
with fixed space of the type of `X`, and `χ(X, t)` the characteristic polynomial of the arrangement restricted to `X`. The claim is `K(X; m) [N(X) : W_X] = χ(X,
m h + 1)`, with two like formulas for the numbers of faces. (1) An element below `c` in the absolute order is conjugate to a Coxeter element of a parabolic
subgroup, so an interval is a product over irreducible components. The counts are taken over the elements that carry one flat to another (`transporter_count`),
and they are products of the counts for the components (`product_mark`). (2) Induction on the rank and on the dimension of `X`. The cases of dimension `0` and
`1` and of rank one are done directly; rank two is a count in the dihedral group, by cases. (3) `Kpos_Kneg_polynomial`: the number of chains is a polynomial in
`m`, and so is the other side. So it is enough to compare them at finitely many values. (4) `unitProof_P2CS`: let `D(a)` be the difference of the two sides at
`a`. By splitting off the first step of a chain, and by the induction hypothesis for smaller flats and groups, `D(a + 1) = D(a) + D(1)`. So `D` is linear in
`a`. (5) `lemma3_at_of_principal`: the faces are counted by their part at the two ends of the word; this gives an alternating sum over the subsets of the nodes
of the inverse counts of the parabolic subgroups. The input is that each noncrossing element is the product of exactly one shortest subword of the reversed word
of one period (`period_word`, `unique_in_period`, `falling_zeta`). (6) The sum over the proper parabolic subgroups is a hypothesis. With it, (4) and (5) give a
second relation for `D`, and the two relations give `D = 0`. The formulas for the faces follow from (3) and (5), by the values of the polynomials at negative
arguments.

FIDELITY. Support file. It states no printed result of the paper. The last theorem gives the three count formulas under one hypothesis, the identity for the sum
over the proper parabolic subgroups; so it is a conditional form. Each index is cleared: the Lean formulas have the factor `|N(X)|` on one side and `|W_X|` on
the other.
-/

namespace HXP2T1AAux

namespace P2CS

open Classical in
private def UNIT_P2CS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      ChainSplit

end P2CS

namespace HXP2CSAux

open Finset PRINTBR Classical

section Chains

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eq_one_of_length_zero {w : W} (h : reflLen cs w = 0) : w = 1 := by
  obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cs w
  have he : l = [] := List.length_eq_zero_iff.mp (hl.trans h)
  simpa [he] using hp.symm

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem absOrd_self (w : W) : absOrd cs w w := by
  have h : reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  simp [absOrd, h]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eq_of_absOrd_of_eq_length {u v : W} (huv : absOrd cs u v)
    (h : reflLen cs u = reflLen cs v) : u = v := by
  unfold absOrd at huv
  have hz : reflLen cs (u⁻¹ * v) = 0 := by omega
  simpa [← mul_assoc] using (congrArg (u * ·) (eq_one_of_length_zero cs hz)).symm

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem sameType_finrank {X Y : Submodule ℝ (B →₀ ℝ)} (h : P2L2.SameType cs X Y) :
    Module.finrank ℝ Y = Module.finrank ℝ X := by
  obtain ⟨w, rfl⟩ := h
  let e := LinearEquiv.ofBijective (HXPRINTBR.sg cs w)
    ⟨(show Function.LeftInverse (HXPRINTBR.sg cs w⁻¹) (HXPRINTBR.sg cs w) from
      HXPRINTBR.sg_inv_sg cs w).injective,
     fun y => ⟨HXPRINTBR.sg cs w⁻¹ y, HXPRINTBR.sg_sg_inv cs w y⟩⟩
  exact e.finrank_map_eq X

open Classical in
private theorem Kpos_column (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) (c : P2L2.NCt χ)
    (hc : c.val = coxC χ) :
    P2T1.Kpos cs χ X m = ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (fixSp cs u.val)
      then (P2L2.zeta1 χ ^ m) u c else 0 := by
  unfold P2T1.Kpos
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single c]
  · simp [hc]
  · intro v _ hv
    have hn : v.val ≠ coxC χ := fun h => hv (Subtype.ext (h.trans hc.symm))
    simp [hn]
  · simp

private noncomputable def ncTop : P2L2.NCt χ := ⟨coxC χ, absOrd_self cs _⟩

open Classical in
private noncomputable def lowerCount (X : Submodule ℝ (B →₀ ℝ)) (v : P2L2.NCt χ) : ℤ :=
  ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (fixSp cs u.val) ∧ absOrd cs u.val v.val then 1 else 0

private theorem top_pow (a : ℕ) (v : P2L2.NCt χ) :
    (P2L2.zeta1 χ ^ a) (ncTop cs χ) v = (1 : Matrix (P2L2.NCt χ) _ ℤ) (ncTop cs χ) v := by
  classical
  let c := ncTop cs χ
  have row (j : P2L2.NCt χ) : P2L2.zeta1 χ c j = (1 : Matrix (P2L2.NCt χ) _ ℤ) c j := by
    by_cases h : c = j
    · subst j
      simp [P2L2.zeta1, absOrd_self]
    · have hn : ¬ absOrd cs c.val j.val := by
        intro hj
        have hj' : absOrd cs j.val c.val := j.property
        apply h
        apply Subtype.ext
        apply eq_of_absOrd_of_eq_length cs hj
        unfold absOrd at hj hj'
        omega
      simp [P2L2.zeta1, hn, h]
  change (P2L2.zeta1 χ ^ a) c v = (1 : Matrix (P2L2.NCt χ) _ ℤ) c v
  induction a with
  | zero => rfl
  | succ a ih =>
    calc
      _ = ((1 : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ) * P2L2.zeta1 χ ^ a) c v := by
        simp only [pow_succ', Matrix.mul_apply, row]
      _ = _ := by simpa only [one_mul] using ih

open Classical in
theorem Kpos_split_first (X : Submodule ℝ (B →₀ ℝ)) (a : ℕ) :
    P2T1.Kpos cs χ X (a + 1) =
      ∑ v : P2L2.NCt χ, lowerCount cs χ X v * (P2L2.zeta1 χ ^ a) v (ncTop cs χ) := by
  classical
  rw [Kpos_column cs χ X _ (ncTop cs χ) rfl]
  simp_rw [lowerCount, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : P2L2.SameType cs X (fixSp cs u.val)
  · simp [hu, pow_succ', Matrix.mul_apply, P2L2.zeta1, ite_mul]
  · simp [hu]

private theorem lowerCount_top (X : Submodule ℝ (B →₀ ℝ)) :
    lowerCount cs χ X (ncTop cs χ) = P2T1.Kpos cs χ X 1 := by
  classical
  rw [Kpos_column cs χ X 1 (ncTop cs χ) rfl, pow_one]
  have h (u : P2L2.NCt χ) : absOrd cs u.val (ncTop cs χ).val := u.property
  simp [lowerCount, P2L2.zeta1, h]

private theorem lowerCount_of_finrank_le (X : Submodule ℝ (B →₀ ℝ)) (v : P2L2.NCt χ)
    (hd : Module.finrank ℝ X ≤ Module.finrank ℝ (fixSp cs v.val)) :
    lowerCount cs χ X v = (if P2L2.SameType cs X (fixSp cs v.val) then 1 else 0) := by
  classical
  unfold lowerCount
  rw [Finset.sum_eq_single v]
  · simp [absOrd_self]
  · intro u _ huv
    apply if_neg
    rintro ⟨ht, ho⟩
    have hu : reflLen cs u.val + Module.finrank ℝ (fixSp cs u.val) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs u.val
    have hv : reflLen cs v.val + Module.finrank ℝ (fixSp cs v.val) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs v.val
    rw [sameType_finrank cs ht] at hu
    apply huv
    apply Subtype.ext
    apply eq_of_absOrd_of_eq_length cs ho
    unfold absOrd at ho
    omega
  · simp

private theorem dim_fix_pos (v : P2L2.NCt χ) (hv : v ≠ ncTop cs χ) :
    0 < Module.finrank ℝ (fixSp cs v.val) := by
  have h₁ : reflLen cs v.val + Module.finrank ℝ (fixSp cs v.val) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs v.val
  have h₂ : reflLen cs (coxC χ) + Module.finrank ℝ (fixSp cs (coxC χ)) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs _
  rw [HXPRINTBR.fix_c_bot cs χ, finrank_bot, add_zero] at h₂
  by_contra! he
  apply hv
  apply Subtype.ext
  change v.val = coxC χ
  exact eq_of_absOrd_of_eq_length cs v.property (by omega)

/-- With the first chain cut after one step, both endpoints can be removed.  The
remaining coefficient at each intermediate element is a single-step count. -/
theorem Kpos_strict_middle (X : Submodule ℝ (B →₀ ℝ)) (hX : 0 < Module.finrank ℝ X) (a : ℕ) :
    P2T1.Kpos cs χ X (a + 1) - P2T1.Kpos cs χ X a - P2T1.Kpos cs χ X 1 =
      ∑ v : P2L2.NCt χ, if 0 < Module.finrank ℝ (fixSp cs v.val) ∧
          Module.finrank ℝ (fixSp cs v.val) < Module.finrank ℝ X
        then lowerCount cs χ X v * (P2L2.zeta1 χ ^ a) v (ncTop cs χ) else 0 := by
  classical
  let c := ncTop cs χ
  have hone : P2T1.Kpos cs χ X 1 =
      ∑ v : P2L2.NCt χ, if v = c then P2T1.Kpos cs χ X 1 else 0 := by simp
  rw [Kpos_split_first cs χ X a, Kpos_column cs χ X a c rfl, hone, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hc : v = c
  · subst v
    have hz : Module.finrank ℝ (fixSp cs c.val) = 0 := by
      change Module.finrank ℝ (fixSp cs (coxC χ)) = 0
      rw [HXPRINTBR.fix_c_bot cs χ, finrank_bot]
    have hn : ¬ P2L2.SameType cs X (fixSp cs c.val) := fun h =>
      (Nat.ne_of_gt hX) ((sameType_finrank cs h).symm.trans hz)
    simp [c, top_pow, lowerCount_top, hn, hz]
  · have hp := dim_fix_pos cs χ v hc
    by_cases hd : Module.finrank ℝ (fixSp cs v.val) < Module.finrank ℝ X
    · have hn : ¬ P2L2.SameType cs X (fixSp cs v.val) := fun h =>
        hd.ne (sameType_finrank cs h)
      simp [hc, hp, hd, hn]
    · rw [lowerCount_of_finrank_le cs χ X v (le_of_not_gt hd)]
      by_cases ht : P2L2.SameType cs X (fixSp cs v.val) <;> simp [hc, hd, ht, c]

end Chains

section ParabolicIntervals

variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

private theorem fix_mul_of_add (u v : W) (h : reflLen cs (u*v) = reflLen cs u + reflLen cs v) :
    fixSp cs (u*v) = fixSp cs u ⊓ fixSp cs v := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    exact HXPRINTBR.mem_fix.mpr (by rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hx.2, HXPRINTBR.mem_fix.mp hx.1])
  · have dim (w : W) : reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs w
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (fixSp cs u) (fixSp cs v)
    have hb : Module.finrank ℝ (fixSp cs u ⊔ fixSp cs v : Submodule ℝ (B →₀ ℝ)) ≤ Fintype.card B := by
      simpa only [Module.finrank_finsupp_self] using (fixSp cs u ⊔ fixSp cs v).finrank_le
    have hu := dim u
    have hv := dim v
    have hm := dim (u*v)
    omega

theorem fix_antitone {u v : W} (h : absOrd cs u v) : fixSp cs v ≤ fixSp cs u := by
  have hm : reflLen cs (u * (u⁻¹*v)) = reflLen cs u + reflLen cs (u⁻¹*v) := by
    rw [mul_inv_cancel_left]; exact h.symm
  simpa only [mul_inv_cancel_left] using (fix_mul_of_add cs u (u⁻¹*v) hm).le.trans inf_le_left

theorem isFlat_fixSp (w : W) : P2T1.IsFlat cs (fixSp cs w) := by
  classical
  obtain ⟨l, hl, hr, hp⟩ := F9.Carter.exists_list_reflLength cs w
  have H (l : List W) (href : ∀ t ∈ l, cs.IsReflection t) (hlen : reflLen cs l.prod = l.length) :
      fixSp cs l.prod = ⨅ t ∈ l.toFinset, fixSp cs t := by
    induction l with
    | nil =>
      have htop : fixSp cs 1 = ⊤ := top_unique fun x _ => HXPRINTBR.fix_one cs x
      simp [htop]
    | cons t l ih =>
      have hr := href t (by simp)
      have hs : ∀ s ∈ l, cs.IsReflection s := fun s hh => href s (by simp [hh])
      have htail : reflLen cs l.prod ≤ l.length := F9.Carter.reflLength_le_length cs l hs rfl
      have hm : reflLen cs (t * l.prod) ≤ reflLen cs l.prod + 1 :=
        F9.Carter.reflLength_mul_le cs hr _
      have ht : reflLen cs t = 1 := by
        have hb : reflLen cs t ≤ 1 := F9.Carter.reflLength_le_length cs [t] (by simpa) (by simp)
        have hn : reflLen cs t ≠ 0 := by
          intro h
          have ht' := eq_one_of_length_zero cs h
          simpa [ht'] using hr.length_mul_right_ne (1 : W)
        omega
      simp only [List.prod_cons, List.length_cons] at hlen
      have heq : reflLen cs l.prod = l.length := by omega
      rw [List.prod_cons, fix_mul_of_add cs t l.prod (by omega), ih hs heq]
      ext x
      simp [Submodule.mem_iInf, or_imp, forall_and]
  refine ⟨l.toFinset, fun t ht => hr _ (by simpa using ht), ?_⟩
  rw [← hp]
  exact H l hr (by rw [hp]; exact hl.symm)

private theorem length_under_embedding
    {B' W' : Type} [Fintype B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'}
    (cs' : CoxeterSystem M' W') (φ : W' →* W) (L : (B' →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hL : Function.Injective L)
    (hact : ∀ g x, HXPRINTBR.sg cs (φ g) (L x) = L (HXPRINTBR.sg cs' g x))
    (hs : ∀ i, cs.IsReflection (φ (cs'.simple i))) (g : W') :
    reflLen cs (φ g) = reflLen cs' g := by
  apply le_antisymm
  · obtain ⟨l, hl, hr, hp⟩ := F9.Carter.exists_list_reflLength cs' g
    have h := F9.Carter.reflLength_le_length cs (l.map φ) (w := φ g) (by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨a, i, rfl⟩ := hr x hx
      simpa using HXPRINTBR.isRefl_conj cs (φ a) (hs i)) (by rw [← map_list_prod, hp])
    change F9.reflLength cs (φ g) ≤ F9.reflLength cs' g
    simpa only [List.length_map, hl] using h
  · have hle : (movSp cs' g).map L ≤ movSp cs (φ g) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨L x, ?_⟩
      change HXPRINTBR.sg cs (φ g) (L x) - L x = L (HXPRINTBR.sg cs' g x - x)
      rw [hact, map_sub]
    let e := Submodule.equivMapOfInjective L hL (movSp cs' g)
    calc
      _ = Module.finrank ℝ (movSp cs' g) := F9.carter_reflLength cs' g
      _ = Module.finrank ℝ ((movSp cs' g).map L) := e.finrank_eq
      _ ≤ Module.finrank ℝ (movSp cs (φ g)) := Submodule.finrank_mono hle
      _ = _ := (F9.carter_reflLength cs _).symm

end ParabolicIntervals

section WordIntervals

open HXPRINTBR

variable {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

private theorem length_mul_le (a b : W) :
    PRINTBR.reflLen cs (a * b) ≤ PRINTBR.reflLen cs a + PRINTBR.reflLen cs b := by
  obtain ⟨s, hs, hrs, hps⟩ := F9.Carter.exists_list_reflLength cs a
  obtain ⟨t, ht, hrt, hpt⟩ := F9.Carter.exists_list_reflLength cs b
  have h := F9.Carter.reflLength_le_length cs (w := a * b) (s ++ t)
    (fun v hv => (List.mem_append.mp hv).elim (hrs v) (hrt v)) (by simp [hps, hpt])
  change F9.reflLength cs (a * b) ≤ F9.reflLength cs a + F9.reflLength cs b
  simpa [List.length_append, hs, ht] using h

private theorem absOrd_trans {a b c : W} (hab : PRINTBR.absOrd cs a b) (hbc : PRINTBR.absOrd cs b c) :
    PRINTBR.absOrd cs a c := by
  have h₁ := length_mul_le cs (a⁻¹ * b) (b⁻¹ * c)
  have h₂ := length_mul_le cs a (a⁻¹ * c)
  rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h₁
  rw [show a * (a⁻¹ * c) = c by group] at h₂
  unfold PRINTBR.absOrd at *
  omega

private theorem length_cyclic (a b : W) : reflLen cs (a*b) = reflLen cs (b*a) := by
  simpa [mul_assoc] using reflLen_conj cs a (b*a)

private theorem conjugate_order (g : W) {u v : W} (hu : absOrd cs u v) :
    absOrd cs (g*u*g⁻¹) (g*v*g⁻¹) := by
  unfold absOrd
  rw [show (g*u*g⁻¹)⁻¹ * (g*v*g⁻¹) = g*(u⁻¹*v)*g⁻¹ by group, reflLen_conj, reflLen_conj, reflLen_conj]
  exact hu

private theorem strip_reflection {v g : W} (hv : absOrd cs v g) (ne : v ≠ g) :
    ∃ t : W, cs.IsReflection t ∧ absOrd cs t g ∧ absOrd cs v (t*g) := by
  classical
  obtain ⟨l, hl, hr, he⟩ := F9.Carter.exists_list_reflLength cs (g*v⁻¹)
  cases l with
  | nil =>
    have e : 1 = g*v⁻¹ := he
    exact (ne (by simpa using congrArg (fun x => x*v) e)).elim
  | cons t l =>
    have ht := hr t List.mem_cons_self
    have ti : t⁻¹ = t := by
      obtain ⟨w, i, rfl⟩ := ht
      simp [mul_assoc, cs.inv_simple]
    have tt : t*t = 1 := by simpa only [ti] using inv_mul_cancel t
    have nle : reflLen cs l.prod ≤ l.length := F9.Carter.reflLength_le_length cs l
      (fun b hb => hr b (List.mem_cons_of_mem t hb)) rfl
    have tone : reflLen cs t = 1 := by
      have le : reflLen cs t ≤ 1 := F9.Carter.reflLength_le_length cs [t] (by simpa using ht) (by simp)
      have nz : reflLen cs t ≠ 0 := by
        intro h
        have ht' := ht.length_mul_right_ne (1:W)
        simpa [eq_one_of_length_zero cs h] using ht'
      omega
    have hg : t*l.prod*v = g := by simpa using congrArg (fun a => a*v) he
    have prod : t*g = l.prod*v := by
      calc t*g = t*(t*l.prod*v) := congrArg (t*·) hg.symm
           _ = _ := by simp only [← mul_assoc, tt, one_mul]
    have top : reflLen cs g ≤ reflLen cs (t*g) + 1 := by
      change F9.reflLength cs g ≤ F9.reflLength cs (t*g) + 1
      simpa only [← mul_assoc, tt, one_mul] using F9.Carter.reflLength_mul_le cs ht (t*g)
    have low := length_mul_le cs l.prod v
    rw [← prod] at low
    have len : l.length+1 = reflLen cs (v⁻¹*g) := by
      rw [length_cyclic]
      exact hl
    change reflLen cs v + reflLen cs (v⁻¹*g) = reflLen cs g at hv
    refine ⟨t, ht, ?_, ?_⟩
    · change reflLen cs t + reflLen cs (t⁻¹*g) = _
      rw [ti]; omega
    · change reflLen cs v + reflLen cs (v⁻¹*(t*g)) = _
      rw [length_cyclic, prod, mul_inv_cancel_right, ← prod]
      omega

private theorem crossing_letter (L : List B) {β : B →₀ ℝ} (hp : β ∈ F26.positiveRoots cs)
    (hn : sg cs (cs.wordProd L)⁻¹ β ∉ F26.positiveRoots cs) :
    ∃ (A : List B) (i : B) (J : List B), L = A ++ i :: J ∧
      F16.rootRefl cs β = cs.wordProd A * cs.simple i * (cs.wordProd A)⁻¹ := by
  induction L generalizing β with
  | nil => exact (hn (by simpa only [CoxeterSystem.wordProd_nil, inv_one, sg_one] using hp)).elim
  | cons i L ih =>
    by_cases he : β = F16.simpleRoot i
    · subst β
      exact ⟨[], i, L, rfl, by simp [F48.RootApi.rootRefl_simpleRoot]⟩
    have hp' := (F26.Glue.simple_apply_mem_positiveRoots cs i hp he).1
    have hn' : sg cs (cs.wordProd L)⁻¹ (sg cs (cs.simple i) β) ∉ F26.positiveRoots cs := by
      simpa only [CoxeterSystem.wordProd_cons, mul_inv_rev, cs.inv_simple, sg_mul] using hn
    obtain ⟨A,j,J,e,hr⟩ := ih hp' hn'
    refine ⟨i::A, j, J, congrArg (i :: ·) e, ?_⟩
    have hc := F48.RootApi.rootRefl_conj cs hp.1 (cs.simple i)
    change F16.rootRefl cs (sg cs (cs.simple i) β) = _ at hc hr
    rw [hr] at hc
    rw [CoxeterSystem.wordProd_cons]
    calc F16.rootRefl cs β =
           (cs.simple i)⁻¹ * (cs.simple i * F16.rootRefl cs β * (cs.simple i)⁻¹) * cs.simple i := by group
         _ = _ := by rw [← hc]; simp only [mul_inv_rev, cs.inv_simple, mul_assoc]

private theorem orbit_crossing {g t : W} (ht : absOrd cs t g) {β : B →₀ ℝ}
    (hp : β ∈ F26.positiveRoots cs) (he : F16.rootRefl cs β = t) :
    ∃ j : ℕ, sg cs (g⁻¹ ^ j) β ∈ F26.positiveRoots cs ∧
      sg cs g⁻¹ (sg cs (g⁻¹ ^ j) β) ∉ F26.positiveRoots cs := by
  classical
  let d := g⁻¹
  have hmov := F9.Carter.mem_range_of_perp cs d (β := β) (by
    intro x h
    change sg cs g⁻¹ x = x at h
    have hg : sg cs g x = x := by rw [← h, sg_sg_inv]; exact h.symm
    apply (F73.RootApi.rootRefl_fix_iff cs hp.1 x).mp
    rw [he]
    exact mem_fix.mp ((fix_antitone cs ht) (mem_fix.mpr hg)))
  obtain ⟨z, hz⟩ := hmov
  change sg cs d z - z = β at hz
  obtain ⟨i, hi⟩ : ∃ i, 0 < β i := by
    by_contra! h
    apply F16.Glue.root_ne_zero cs hp.1
    ext i
    exact le_antisymm (h i) (hp.2 i)
  let b (j : ℕ) := sg cs (d^j) β
  let f (j : ℕ) := sg cs (d^j) z i
  have delta (j : ℕ) : b j i = f (j+1) - f j := by
    simp only [b, f, ← hz, map_sub, Finsupp.sub_apply, pow_succ, sg_mul]
  have tel (n : ℕ) : ∑ j ∈ Finset.range n, b j i = f n - f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, delta]; ring
  have total : ∑ j ∈ Finset.range (orderOf d), b j i = 0 := by
    rw [tel]; simp only [f, pow_orderOf_eq_one, pow_zero, sub_self]
  by_contra! h
  have pos (j : ℕ) : b j ∈ F26.positiveRoots cs := by
    induction j with
    | zero => simpa [b, sg_one] using hp
    | succ j ih => simpa only [b, pow_succ', sg_mul, d] using h j ih
  have hzero : 0 ∈ Finset.range (orderOf d) := Finset.mem_range.mpr (orderOf_pos d)
  have le := Finset.single_le_sum (s := Finset.range (orderOf d)) (f := fun j => b j i)
    (fun j _ => (pos j).2 i) hzero
  rw [total] at le
  exact (not_lt_of_ge (by simpa [b, sg_one] using le : β i ≤ 0)) hi

private theorem delete_conjugate (L : List B) {t : W}
    (hr : cs.IsReflection t) (ht : absOrd cs t (cs.wordProd L)) :
    ∃ (A : List B) (i : B) (J : List B) (z : W), L = A ++ i :: J ∧
      z * (t * cs.wordProd L) * z⁻¹ = cs.wordProd (A ++ J) := by
  classical
  obtain ⟨β, hp, he'⟩ := F73.RootApi.exists_rootRefl_of_isReflection cs hr
  have he : F16.rootRefl cs β = t := he'.symm
  let g := cs.wordProd L
  obtain ⟨j, hj, hn⟩ := orbit_crossing cs ht hp he
  let z := g⁻¹ ^ j
  obtain ⟨A,i,J,eq,letter⟩ := crossing_letter cs L hj hn
  have hc : z*t*z⁻¹ = cs.wordProd A * cs.simple i * (cs.wordProd A)⁻¹ := by
    rw [← he, ← F48.RootApi.rootRefl_conj cs hp.1]
    exact letter
  have comm : Commute z g := (Commute.refl g).inv_left.pow_left j
  have hg : g = cs.wordProd A * (cs.simple i * cs.wordProd J) := by
    simp only [g, eq, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons]
  refine ⟨A, i, J, z, eq, ?_⟩
  change z*(t*g)*z⁻¹ = _
  calc z*(t*g)*z⁻¹ = (z*t*z⁻¹)*g := by
         have e := comm.inv_left.eq
         calc _ = z*t*(g*z⁻¹) := by group
              _ = _ := by rw [← e]; group
       _ = _ := by rw [hc, hg, CoxeterSystem.wordProd_append]
                   simp [mul_assoc]

/-- Every principal endpoint below a word is conjugate to a subword product.
Applied to the bipartite Coxeter word, the subword retains both colour blocks. -/
theorem conjugate_subword (L : List B) (v : W) (hv : absOrd cs v (cs.wordProd L)) :
    ∃ (A : List B) (w : W), A.Sublist L ∧ v = w * cs.wordProd A * w⁻¹ := by
  classical
  by_cases he : v = cs.wordProd L
  · exact ⟨L, 1, List.Sublist.refl _, by simpa using he⟩
  obtain ⟨t,hr,ht,hu⟩ := strip_reflection cs hv he
  obtain ⟨A,i,J,z,e,eq⟩ := delete_conjugate cs L hr ht
  have hd : (A++J).length < L.length := by simp [e]
  have ho := conjugate_order cs z hu
  rw [eq] at ho
  obtain ⟨S,w,hs,hw⟩ := conjugate_subword (A++J) (z*v*z⁻¹) ho
  have hs' : (A ++ J).Sublist L := e ▸ ((List.Sublist.refl J).cons i).append_left A
  refine ⟨S, z⁻¹*w, hs.trans hs', ?_⟩
  calc v = z⁻¹*(z*v*z⁻¹)*z := by group
       _ = _ := by rw [hw]; group
termination_by L.length

private theorem length_in_parabolic (K : Set B) [Fintype K] (u : F13.parabolic cs K) :
    reflLen cs (u : W) = reflLen (F13.Para.paraSystem cs K) u := by
  let small := F13.Para.paraSystem cs K
  exact length_under_embedding cs small (F13.parabolic cs K).subtype (F13.Para.embed K)
    (F13.Para.embed_injective K)
    (F49.BaseApi.transport_apply cs small Subtype.val (fun _ _ => rfl) _
      (F13.Para.paraSystem_simple cs K))
    (fun i => by change cs.IsReflection ((small.simple i : F13.parabolic cs K) : W)
                 rw [F13.Para.paraSystem_simple]; exact cs.isReflection_simple i.1) u

/-- The support of an endpoint in the bipartite interval gives an actual standard
parabolic Coxeter system. Its rank is the codimension of the endpoint's fixed space. -/
theorem parabolic_endpoint [DecidableEq B] (χ : F16.Bicolouring cs) (v : P2L2.NCt χ) :
    ∃ (K : Finset B) (χ' : F16.Bicolouring (F13.Para.paraSystem cs (K : Set B))) (w : W),
      v.1 = w * ((coxC χ' : F13.parabolic cs (K : Set B)) : W) * w⁻¹ ∧
      K.card + Module.finrank ℝ (fixSp cs v.1) = Fintype.card B := by
  classical
  let colour : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let cl := F26.classList colour
  have full : cs.wordProd (cl true ++ cl false) = coxC χ :=
    (cs.wordProd_append _ _).trans (congrArg₂ (· * ·)
      (F26.Glue.prod_eq_wordProd_classList colour true).symm
      (F26.Glue.prod_eq_wordProd_classList colour false).symm)
  obtain ⟨L,w,hl,hw⟩ := conjugate_subword cs (cl true ++ cl false) v.1 (by rw [full]; exact v.property)
  obtain ⟨A,J,rfl,hA,hJ⟩ := List.sublist_append_iff.mp hl
  let K := (A++J).toFinset
  let χ₀ : F13.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let small := F13.Para.paraSystem cs (K : Set B)
  let restricted := F13.CC.restrictBic cs χ₀ (K : Set B) small (F13.Para.paraSystem_simple cs _)
  let χ' : F16.Bicolouring small := ⟨restricted.colour, restricted.comm⟩
  have cp (b : Bool) : ((χ'.prod b : F13.parabolic cs (K : Set B)) : W) = χ₀.prodOn K b :=
    F13.CC.restrictBic_prod cs χ₀ K small (F13.Para.paraSystem_simple cs _) b
  have colA (i) (hi : i ∈ A) : χ.colour i = true := (F26.Glue.mem_classList colour true i).mp (hA.subset hi)
  have colJ (i) (hi : i ∈ J) : χ.colour i = false := (F26.Glue.mem_classList colour false i).mp (hJ.subset hi)
  have part (b : Bool) (R : List B) (nodup : R.Nodup) (col : ∀ i ∈ R, χ.colour i = b)
      (eq : K.filter (fun i => χ.colour i = b) = R.toFinset) : χ₀.prodOn K b = cs.wordProd R := by
    let comm : (↑R.toFinset : Set B).Pairwise (fun i j => Commute (cs.simple i) (cs.simple j)) :=
      fun i hi j hj _ => χ.comm i j ((col i (List.mem_toFinset.mp hi)).trans (col j (List.mem_toFinset.mp hj)).symm)
    rw [← show R.toFinset.noncommProd cs.simple comm = cs.wordProd R from
      Finset.noncommProd_toFinset R cs.simple comm nodup]
    exact Finset.noncommProd_congr eq (fun _ _ => rfl) _
  have cls (i : B) : i ∈ K ↔ i ∈ A ∨ i ∈ J := by simp [K]
  have pA := part true A ((F26.Glue.nodup_classList colour true).sublist hA) colA (by
    ext i; simp only [Finset.mem_filter, cls, List.mem_toFinset]
    exact ⟨fun ⟨h,c⟩ => h.elim id (fun hj => by simp [colJ i hj] at c), fun hi => ⟨Or.inl hi,colA i hi⟩⟩)
  have pJ := part false J ((F26.Glue.nodup_classList colour false).sublist hJ) colJ (by
    ext i; simp only [Finset.mem_filter, cls, List.mem_toFinset]
    exact ⟨fun ⟨h,c⟩ => h.elim (fun ha => by simp [colA i ha] at c) id, fun hj => ⟨Or.inr hj,colJ i hj⟩⟩)
  let c : F13.parabolic cs (K : Set B) := coxC χ'
  have prod : (c : W) = cs.wordProd (A++J) :=
    ((congrArg₂ (· * ·) ((cp true).trans pA) ((cp false).trans pJ))).trans (cs.wordProd_append A J).symm
  have ve : v.1 = w * (c:W) * w⁻¹ := prod ▸ hw
  refine ⟨K,χ',w,ve,?_⟩
  have dim : reflLen cs v.1 + Module.finrank ℝ (fixSp cs v.1) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs v.1
  have len : reflLen cs v.1 = K.card := by
    rw [ve, reflLen_conj, length_in_parabolic]
    exact (show reflLen small c = Fintype.card (K : Set B) from F48.Ncc.reflLength_cox small χ').trans
      (Fintype.card_coe K)
  rwa [len] at dim

end WordIntervals

namespace FlatKernel

open Finset F1 F16

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}

/-- The reflections of `W_Y`: the reflections `t` whose hyperplane `Fix(t)` contains `Y`. -/
private def reflsOf (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) : Set W :=
  {t | cs.IsReflection t ∧ Y ≤ PRINTBR.fixSp cs t}

/-- Two reflections of `W_Y` that do not commute. -/
private def linked (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (t t' : W) : Prop :=
  t ∈ reflsOf cs Y ∧ t' ∈ reflsOf cs Y ∧ t * t' ≠ t' * t

/-- `C` is (the set of reflections of) an irreducible component of `W_Y`: a class of the reflections of `W_Y` under the
equivalence generated by "do not commute". -/
private def IsComp (cs : CoxeterSystem M W) (Y : Submodule ℝ (B →₀ ℝ)) (C : Set W) : Prop :=
  ∃ t ∈ reflsOf cs Y, C = {t' | t' ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) t t'}

/-- The intersection of the hyperplanes `Fix(t)`, `t ∈ A` (`V` for the empty set). -/
private noncomputable def interH (cs : CoxeterSystem M W) (A : Set W) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ (t : W) (_ : t ∈ A), PRINTBR.fixSp cs t

/-- The rank of a component: `dim V_C = n - dim (⋂_{t ∈ C} Fix(t))`, `V_C` the span of its roots. -/
private noncomputable def rankC (cs : CoxeterSystem M W) (C : Set W) : ℕ :=
  Fintype.card B - Module.finrank ℝ (interH cs C)

/-- The Coxeter number of a component: `h_C = 2 |C| / rank_C` (a component of rank `r` with Coxeter number `h` has `r h / 2`
reflections). -/
private noncomputable def coxNumC (cs : CoxeterSystem M W) (C : Set W) : ℚ :=
  2 * (C.ncard : ℚ) / (rankC cs C : ℚ)

/-- `P_C(X)`: the intersection of the hyperplanes of `C` that contain `X`; then `X_C = X ∩ V_C = P_C(X) ∩ V_C`. -/
private noncomputable def PC (cs : CoxeterSystem M W) (C : Set W) (X : Submodule ℝ (B →₀ ℝ)) : Submodule ℝ (B →₀ ℝ) :=
  interH cs {t | t ∈ C ∧ X ≤ PRINTBR.fixSp cs t}

/-- `dim X_C = rank_C - codim P_C(X)`. -/
private noncomputable def dimXC (cs : CoxeterSystem M W) (C : Set W) (X : Submodule ℝ (B →₀ ℝ)) : ℕ :=
  rankC cs C - (Fintype.card B - Module.finrank ℝ (PC cs C X))

/-- `F` is a flat of the arrangement of the component `C`: an intersection of hyperplanes `Fix(t)`, `t ∈ C`. -/
private def IsCFlat (cs : CoxeterSystem M W) (C : Set W) (F : Submodule ℝ (B →₀ ℝ)) : Prop :=
  ∃ A : Finset W, (∀ t ∈ A, t ∈ C) ∧ F = ⨅ t ∈ A, PRINTBR.fixSp cs t

open Classical in
/-- `B_m(Y, X) = ∏_C (m h_C)^(dim X_C)` over the components `C` of `W_Y` (`0` unless `Y ⊆ X`). -/
private noncomputable def Bm (cs : CoxeterSystem M W) (Y X : Submodule ℝ (B →₀ ℝ)) (m : ℤ) : ℚ :=
  if Y ≤ X then ∏ᶠ (C : Set W) (_ : IsComp cs Y C), ((m : ℚ) * coxNumC cs C) ^ dimXC cs C X else 0

end Defs

open F1

variable {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private theorem finite_flats [Fintype W] : {X | P2T1.IsFlat cs X}.Finite := by
  refine (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset ?_
  rintro X ⟨A, _, hX⟩
  exact ⟨A, hX.symm⟩

private theorem interH_isCFlat [Fintype W] (C A : Set W) (hA : A ⊆ C) : IsCFlat cs C (interH cs A) := by
  classical
  refine ⟨(Set.toFinite A).toFinset, fun t ht => hA (by simpa using ht), ?_⟩
  simp [interH]

private theorem interH_le_cflat {C : Set W} {F : Submodule ℝ (B →₀ ℝ)}
    (hF : IsCFlat cs C F) : interH cs C ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hF
  exact le_iInf fun t => le_iInf fun ht => iInf₂_le t (hA t ht)

private theorem comp_subset {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : C ⊆ reflsOf cs Y := by
  obtain ⟨t, _, rfl⟩ := hC
  exact fun _ hr => hr.1

private theorem PC_at_base {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : PC cs C Y = interH cs C := by
  apply congrArg (interH cs)
  ext t
  exact ⟨And.left, fun ht => ⟨ht, (comp_subset cs hC ht).2⟩⟩

variable [Fintype B]

private theorem dimXC_at_base {Y : Submodule ℝ (B →₀ ℝ)} {C : Set W}
    (hC : IsComp cs Y C) : dimXC cs C Y = 0 := by
  have hdim := congrArg (fun P : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ P) (PC_at_base cs hC)
  rw [dimXC, hdim, rankC, Nat.sub_self]

omit [Fintype B] in
private theorem sum_flat_diagonal (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X)
    {R : Type*} [AddCommMonoid R] (f : Submodule ℝ (B →₀ ℝ) → R) :
    (∑ᶠ (Z) (_ : P2T1.IsFlat cs Z ∧ X ≤ Z ∧ Z ≤ X), f Z) = f X := by
  have hsingle (Z : Submodule ℝ (B →₀ ℝ)) :
      (P2T1.IsFlat cs Z ∧ X ≤ Z ∧ Z ≤ X) ↔ Z = X := by
    constructor
    · exact fun h => le_antisymm h.2.2 h.2.1
    · rintro rfl
      exact ⟨hX, le_rfl, le_rfl⟩
  simp only [hsingle, finsum_cond_eq_left]

omit [Fintype B] in
private theorem PC_reflsOf {Y X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    PC cs (reflsOf cs Y) X = X := by
  obtain ⟨A, hA, hcut⟩ := hX
  apply le_antisymm
  · conv_rhs => rw [hcut]
    refine le_iInf fun t => le_iInf fun ht => iInf₂_le t ?_
    have hXt : X ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
    exact ⟨⟨hA t ht, hYX.trans hXt⟩, hXt⟩
  · exact le_iInf fun t => le_iInf fun ht => ht.2

private theorem interH_all_reflections [Finite W] (χ : F16.Bicolouring cs) :
    interH cs (reflsOf cs ⊥) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hs (i : B) : HXPRINTBR.sg cs (cs.simple i) v = v := by
    apply HXPRINTBR.mem_fix.mp
    exact (iInf₂_le (cs.simple i) (show cs.simple i ∈ reflsOf cs ⊥ from
      ⟨cs.isReflection_simple i, bot_le⟩) : interH cs (reflsOf cs ⊥) ≤ _) hv
  have hw (w : W) : HXPRINTBR.sg cs w v = v := by
    induction w using cs.simple_induction_left with
    | one => exact HXPRINTBR.sg_one cs v
    | mul_simple_left w i ih => rw [HXPRINTBR.sg_mul, ih, hs]
  rw [← HXPRINTBR.fix_c_bot cs χ]
  exact HXPRINTBR.mem_fix.mpr (hw _)

private theorem bot_isFlat [Fintype W] (χ : F16.Bicolouring cs) : P2T1.IsFlat cs ⊥ := by
  obtain ⟨A, hA, h⟩ := interH_isCFlat cs (reflsOf cs ⊥) (reflsOf cs ⊥) (fun _ ht => ht)
  exact ⟨A, fun t ht => (hA t ht).1, (interH_all_reflections cs χ).symm.trans h⟩

omit [Fintype B] in
private theorem isComp_bot_iff (hirr : F26.IsIrreducible M) (C : Set W) :
    IsComp cs ⊥ C ↔ C = reflsOf cs ⊥ := by
  obtain ⟨o⟩ := hirr.1
  let R := Relation.EqvGen (linked cs ⊥)
  have step {i j : B} (hij : (F26.coxeterGraph M).Adj i j) : R (cs.simple i) (cs.simple j) := by
    refine .rel _ _ ⟨⟨cs.isReflection_simple i, bot_le⟩, ⟨cs.isReflection_simple j, bot_le⟩, ?_⟩
    intro h
    have hpow : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      rw [(show Commute (cs.simple i) (cs.simple j) from h).mul_pow, cs.simple_sq, cs.simple_sq, one_mul]
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [F16.Glue.orderOf_simple_mul_simple] at hd
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact M.off_diagonal i j hij.1 h1
    · rcases hij.2 with hn | hn
      · exact hn h2
      · exact hn ((M.symmetric j i).trans h2)
  have simples (i j : B) : R (cs.simple i) (cs.simple j) := by
    obtain ⟨p⟩ := hirr.2 i j
    induction p with
    | nil => exact .refl _
    | cons e _ ih => exact .trans _ _ _ (step e) ih
  have conjugate {s t : W} (hs : cs.IsReflection s) (ht : cs.IsReflection t) : R t (s * t * s⁻¹) := by
    by_cases he : s * t = t * s
    · rw [he, mul_inv_cancel_right]
      exact .refl _
    · apply Relation.EqvGen.trans _ s _ (.rel _ _ ⟨⟨ht, bot_le⟩, ⟨hs, bot_le⟩, Ne.symm he⟩)
      refine .rel _ _ ⟨⟨hs, bot_le⟩, ⟨ht.conj s, bot_le⟩, ?_⟩
      intro h
      apply he
      calc
        s * t = s⁻¹ * (s * (s * t * s⁻¹)) * s := by group
        _ = s⁻¹ * ((s * t * s⁻¹) * s) * s := by rw [h]
        _ = t * s := by group
  have all (t : W) (ht : cs.IsReflection t) : R (cs.simple o) t := by
    obtain ⟨w, j, rfl⟩ := ht
    induction w using cs.simple_induction_left with
    | one => simpa using simples o j
    | mul_simple_left w i ih =>
      simpa [mul_assoc] using Relation.EqvGen.trans _ _ _ ih
        (conjugate (cs.isReflection_simple i) ((cs.isReflection_simple j).conj w))
  have whole {t : W} (ht : t ∈ reflsOf cs ⊥) :
      {r | r ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) t r} = reflsOf cs ⊥ := by
    ext r
    exact ⟨And.left, fun hr => ⟨hr, .trans _ _ _ (.symm _ _ (all t ht.1)) (all r hr.1)⟩⟩
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact whole ht
  · rintro rfl
    have hs : cs.simple o ∈ reflsOf cs ⊥ := ⟨cs.isReflection_simple o, bot_le⟩
    exact ⟨cs.simple o, hs, (whole hs).symm⟩

private theorem reflection_count [Fintype W] (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs) :
    2 * (reflsOf cs ⊥).ncard = Fintype.card B * P2L2.hC χ := by
  classical
  let c : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  have hbij := F16.Glue.rootReflection_bijective cs
  have hcard : (F26.positiveRoots cs).ncard = (reflsOf cs ⊥).ncard := by
    change (F16.positiveRoots cs).ncard = _
    let f := fun β (hβ : β ∈ F16.positiveRoots cs) => (hbij.1 β hβ).exists.choose
    have hf (β) (hβ : β ∈ F16.positiveRoots cs) : F16.IsRootReflection cs β (f β hβ) :=
      (hbij.1 β hβ).exists.choose_spec
    have hr (β) (hβ : β ∈ F16.positiveRoots cs) : f β hβ ∈ reflsOf cs ⊥ := by
      obtain ⟨w, i, _, ht⟩ := hf β hβ
      exact ⟨⟨w, i, ht⟩, bot_le⟩
    apply Set.ncard_congr f hr
    · intro β γ hβ hγ he
      exact (hbij.2 _ (hr β hβ).1).unique ⟨hβ, hf β hβ⟩ ⟨hγ, he ▸ hf γ hγ⟩
    · intro t ht
      obtain ⟨β, ⟨hβ, hrβ⟩, _⟩ := hbij.2 t ht.1
      exact ⟨β, hβ, (hbij.1 β hβ).unique (hf β hβ) hrβ⟩
  let w₀ := F26.longest cs Set.univ
  have hw₀ : cs.length w₀ = (F26.positiveRoots cs).ncard := by
    rw [← (F26.Glue.inversionSet_finite_ncard cs w₀).2]
    congr 1
    ext β
    refine ⟨And.left, fun hβ => ⟨hβ, ?_⟩⟩
    have hn := Set.mem_image_of_mem
      (fun v => F26.CoxeterSystem.geometricRepresentation cs (F26.longest cs Set.univ) v) hβ
    rw [(F26.Glue.longest_roots_univ cs).1] at hn
    simpa only [w₀, F26.Glue.longest_inv] using hn.2
  have hword (e : Bool) : (F26.awList c e c.order).length = cs.length w₀ := by
    have hw : cs.wordProd (F26.awList c e c.order) = w₀ := by
      rw [F26.Glue.wordProd_awList]
      cases e
      · exact (F26.Glue.altProd_order_eq_longest cs hirr c).2
      · exact (F26.Glue.altProd_order_eq_longest cs hirr c).1
    rw [← hw]
    exact (F26.hred cs hirr c e).eq.symm
  have hcol : (F26.classList c true).length + (F26.classList c false).length = Fintype.card B := by
    rw [F26.Glue.length_classList, F26.Glue.length_classList, ← Finset.card_univ]
    convert Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => c.colour i = true) using 2
    congr 1
  have words (n : ℕ) : (F26.awList c true n).length + (F26.awList c false n).length = Fintype.card B * n := by
    induction n with
    | zero => simp [F26.Glue.awList_zero]
    | succ n ih =>
      simp only [F26.Glue.awList_succ, Bool.not_true, Bool.not_false, List.length_append, Nat.mul_succ]
      omega
  change 2 * (reflsOf cs ⊥).ncard = Fintype.card B * c.order
  rw [← words c.order, hword, hword, hw₀, hcard, two_mul]

private theorem rankC_all_reflections [Finite W] (χ : F16.Bicolouring cs) :
    rankC cs (reflsOf cs ⊥) = Fintype.card B := by
  rw [rankC, interH_all_reflections cs χ]
  simp

private theorem coxNumC_all_reflections [Fintype W] (hirr : F26.IsIrreducible M) (χ : F16.Bicolouring cs) :
    coxNumC cs (reflsOf cs ⊥) = (P2L2.hC χ : ℚ) := by
  have : Nonempty B := hirr.1
  have hcard : (Fintype.card B : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [coxNumC, rankC_all_reflections cs χ, div_eq_iff hcard, mul_comm (P2L2.hC χ : ℚ)]
  exact_mod_cast reflection_count cs hirr χ

private theorem dimXC_all_reflections [Finite W] (χ : F16.Bicolouring cs)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) :
    dimXC cs (reflsOf cs ⊥) X = Module.finrank ℝ X := by
  have hd := congrArg (fun P : Submodule ℝ (B →₀ ℝ) => Module.finrank ℝ P) (PC_reflsOf cs hX (bot_le : ⊥ ≤ X))
  rw [dimXC, hd, rankC_all_reflections cs χ]
  have hle : Module.finrank ℝ X ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using X.finrank_le
  omega

section Components

open F16

local notation "V" => B →₀ ℝ

local notation "S" => Submodule ℝ (B →₀ ℝ)

local notation "G" => F16.CoxeterMatrix.geometricForm M

private abbrev CompIndex (Y : S) := {C : Set W // IsComp cs Y C}

private noncomputable abbrev rootSpan (A : Set W) : S :=
  Submodule.span ℝ {r | r ∈ roots cs ∧ rootRefl cs r ∈ A}

omit [Fintype B] in
private theorem root_fixed_of_commute {s : W} {r : V} (hs : cs.IsReflection s)
    (hr : r ∈ roots cs) (hne : s ≠ rootRefl cs r) (hc : Commute s (rootRefl cs r)) :
    r ∈ PRINTBR.fixSp cs s := by
  apply HXPRINTBR.mem_fix.mpr
  have hconj := F48.RootApi.rootRefl_conj cs hr s
  rw [hc.eq, mul_inv_cancel_right] at hconj
  rcases F48.RootApi.rootRefl_inj cs (F16.Glue.geometricRepresentation_mem_roots cs s hr) hr hconj with hf | hn
  · exact hf
  obtain ⟨p, hp, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs hs
  rw [F48.RootApi.rootRefl_apply cs hp] at hn
  have he : (2 : ℝ) • r = (2 * G p r) • p := by
    rw [two_smul]
    calc
      r + r = r - (-r) := by abel
      _ = r - (r - (2 * G p r) • p) := by rw [hn]
      _ = _ := by abel
  rw [mul_smul] at he
  have hline := smul_right_injective (V) (two_ne_zero : (2 : ℝ) ≠ 0) he
  let d := G p r
  have hline' : r = d • p := hline
  have hunit : d * d = 1 := by
    have h := F73.RootApi.form_root_self cs hr
    conv_lhs at h => rw [hline']
    simpa [map_smul, LinearMap.smul_apply, F73.RootApi.form_root_self cs hp] using h
  exfalso
  apply hne
  rcases mul_self_eq_one_iff.mp hunit with h | h
  · rw [h, one_smul] at hline'
    rw [hline']
  · rw [h, neg_one_smul] at hline'
    rw [hline', F48.RootApi.rootRefl_neg cs hp]

omit [Fintype B] in
private theorem interH_eq_orthogonal {A : Set W} (href : ∀ t ∈ A, cs.IsReflection t) :
    interH cs A = (G).orthogonal (rootSpan cs A) := by
  ext v
  simp only [interH, Submodule.mem_iInf]
  constructor
  · intro h u hu
    rw [F16.Glue.geometricForm_comm (M := M) u v]
    have hle : rootSpan cs A ≤ LinearMap.ker (G v) := by
      apply Submodule.span_le.mpr
      rintro r ⟨hr, ht⟩
      change G v r = 0
      rw [F16.Glue.geometricForm_comm (M := M) v r]
      exact (F73.RootApi.rootRefl_fix_iff cs hr v).mp (HXPRINTBR.mem_fix.mp (h _ ht))
    exact hle hu
  · intro h t ht
    obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (href t ht)
    apply HXPRINTBR.mem_fix.mpr
    exact (F73.RootApi.rootRefl_fix_iff cs hr v).mpr (h r (Submodule.subset_span ⟨hr, ht⟩))

omit [Fintype B] in
private theorem comp_of_refl {Y : S} {t : W} (ht : t ∈ reflsOf cs Y) :
    ∃ C : CompIndex cs Y, t ∈ C.1 := by
  let A := {r | r ∈ reflsOf cs Y ∧ Relation.EqvGen (linked cs Y) t r}
  exact ⟨⟨A, t, ht, rfl⟩, ht, .refl _⟩

omit [Fintype B] in
private theorem comp_eq_of_common {Y : S} (C D : CompIndex cs Y) {t : W}
    (htC : t ∈ C.1) (htD : t ∈ D.1) : C = D := by
  obtain ⟨C, c, _, rfl⟩ := C
  obtain ⟨D, d, _, rfl⟩ := D
  apply Subtype.ext
  ext u
  change (_ ∧ Relation.EqvGen _ c u) ↔ (_ ∧ Relation.EqvGen _ d u)
  have hcd : Relation.EqvGen (linked cs Y) c d := .trans _ _ _ htC.2 (.symm _ _ htD.2)
  exact and_congr_right fun _ => ⟨fun h => .trans _ _ _ (.symm _ _ hcd) h, fun h => .trans _ _ _ hcd h⟩

omit [Fintype B] in
private theorem span_le_other {Y : S} (C : CompIndex cs Y) :
    rootSpan cs C.1 ≤ interH cs (reflsOf cs Y \ C.1) := by
  have hC := comp_subset cs C.2
  apply Submodule.span_le.mpr
  rintro r ⟨hr, ht⟩
  change r ∈ interH cs (reflsOf cs Y \ C.1)
  simp only [interH, Submodule.mem_iInf]
  intro s hs
  have hc : Commute s (rootRefl cs r) := by
    by_contra hn
    apply hs.2
    obtain ⟨c, _, he⟩ := C.2
    have hlinked : linked cs Y (rootRefl cs r) s := ⟨hC ht, hs.1, Ne.symm hn⟩
    rw [he] at ht ⊢
    exact ⟨hs.1, .trans _ _ _ ht.2 (.rel _ _ hlinked)⟩
  exact root_fixed_of_commute cs hs.1.1 hr (fun he => hs.2 (he ▸ ht)) hc

private theorem span_compl [Finite W] {Y : S} (C : CompIndex cs Y) :
    IsCompl (rootSpan cs C.1) (interH cs C.1) := by
  have hC := comp_subset cs C.2
  have hdis : Disjoint (rootSpan cs C.1) ((G).orthogonal (rootSpan cs C.1)) := by
    rw [Submodule.disjoint_def]
    intro v hv ho
    by_contra hn
    exact (F16.Glue.geometricForm_pos cs v hn).ne' (ho v hv)
  rw [interH_eq_orthogonal cs (fun s hs => (hC hs).1)]
  exact (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint
    (F73.RootApi.geometricForm_isRefl (M := M))).mpr hdis

private theorem component_sup_other [Finite W] {Y : S} (C : CompIndex cs Y) :
    interH cs C.1 ⊔ interH cs (reflsOf cs Y \ C.1) = ⊤ :=
  top_unique ((span_compl cs C).sup_eq_top.ge.trans
    (sup_le ((span_le_other cs C).trans le_sup_right) le_sup_left))

omit [Fintype B] in
private theorem le_PC (C : Set W) (X : S) : X ≤ PC cs C X :=
  le_iInf fun _ => le_iInf fun h => h.2

omit [Fintype B] in
private theorem PC_le_cflat {C : Set W} {X F : S} (hf : IsCFlat cs C F) (hx : X ≤ F) :
    PC cs C X ≤ F := by
  obtain ⟨A, hA, rfl⟩ := hf
  exact le_iInf fun t => le_iInf fun ht => iInf₂_le t ⟨hA t ht, hx.trans (iInf₂_le t ht)⟩

omit [Fintype B] in
private theorem PC_isCFlat [Fintype W] (C : Set W) (X : S) : IsCFlat cs C (PC cs C X) :=
  interH_isCFlat cs C _ (fun _ h => h.1)

omit [Fintype B] in
private theorem iInf_component_PC {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X) :
    (⨅ C : CompIndex cs Y, PC cs C.1 X) = X := by
  apply le_antisymm _ (le_iInf fun _ => le_PC cs _ _)
  obtain ⟨A, hA, hcut⟩ := hX
  conv_rhs => rw [hcut]
  refine le_iInf fun t => le_iInf fun ht => ?_
  have hXt : X ≤ PRINTBR.fixSp cs t := hcut ▸ iInf₂_le t ht
  obtain ⟨C, hc⟩ := comp_of_refl cs (show t ∈ reflsOf cs Y from ⟨hA t ht, hYX.trans hXt⟩)
  exact (iInf_le _ C).trans (iInf₂_le t ⟨hc, hXt⟩ : PC cs C.1 X ≤ _)

private theorem PC_iInf_components [Fintype W] {Y : S} (F : CompIndex cs Y → S)
    (hF : ∀ C, IsCFlat cs C.1 (F C)) (C : CompIndex cs Y) :
    PC cs C.1 (⨅ D, F D) = F C := by
  apply le_antisymm (PC_le_cflat cs (hF C) (iInf_le F C))
  intro x hx
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show x ∈ interH cs C.1 ⊔ interH cs (reflsOf cs Y \ C.1) by rw [component_sup_other cs C]; trivial)
  have huF := interH_le_cflat cs (hF C) hu
  have hvF : v ∈ F C := by
    have hh := (F C).sub_mem hx huF
    rwa [← huv, add_sub_cancel_left] at hh
  have hvAll : v ∈ ⨅ D, F D := by
    apply (Submodule.mem_iInf _).mpr
    intro D
    by_cases hd : D = C
    · simpa [hd] using hvF
    · apply interH_le_cflat cs (hF D)
      apply (Submodule.mem_iInf _).mpr
      intro t
      apply (Submodule.mem_iInf _).mpr
      intro ht
      exact (iInf₂_le t (show t ∈ reflsOf cs Y \ C.1 from
        ⟨comp_subset cs D.2 ht, fun hc => hd (comp_eq_of_common cs D C ht hc)⟩) :
        interH cs (reflsOf cs Y \ C.1) ≤ PRINTBR.fixSp cs t) hv
  rw [← huv]
  exact Submodule.add_mem _ (interH_le_cflat cs (PC_isCFlat cs _ _) hu) (le_PC cs _ _ hvAll)

private noncomputable abbrev laplacian [Fintype W] (C : Set W) : V →ₗ[ℝ] V :=
  ∑ t ∈ (Set.toFinite C).toFinset, (LinearMap.id - HXPRINTBR.sg cs t)

omit [Fintype B] in
private theorem conjugate_mem_component {Y : S} {C : Set W} (hC : IsComp cs Y C) {s t : W}
    (hs : s ∈ reflsOf cs Y) (ht : t ∈ C) : s * t * s⁻¹ ∈ C := by
  by_cases h : s * t = t * s
  · rwa [h, mul_inv_cancel_right]
  have htY := comp_subset cs hC ht
  have hconj : s * t * s⁻¹ ∈ reflsOf cs Y := by
    refine ⟨htY.1.conj s, fun v hv => HXPRINTBR.mem_fix.mpr ?_⟩
    simp only [HXPRINTBR.sg_mul, hs.1.inv, HXPRINTBR.mem_fix.mp (hs.2 hv), HXPRINTBR.mem_fix.mp (htY.2 hv)]
  obtain ⟨o, _, rfl⟩ := hC
  refine ⟨hconj, .trans _ s _ (.trans _ _ _ ht.2 (.rel _ _ ⟨htY, hs, Ne.symm h⟩)) ?_⟩
  refine .rel _ _ ⟨hs, hconj, fun hh => h ?_⟩
  calc
    s * t = s⁻¹ * (s * (s * t * s⁻¹)) * s := by group
    _ = s⁻¹ * ((s * t * s⁻¹) * s) * s := by rw [hh]
    _ = t * s := by group

omit [Fintype B] in
private theorem laplacian_comm [Fintype W] {Y : S} {C : Set W} (hC : IsComp cs Y C)
    {s : W} (hs : s ∈ reflsOf cs Y) (v : V) :
    HXPRINTBR.sg cs s (laplacian cs C v) = laplacian cs C (HXPRINTBR.sg cs s v) := by
  have hsi : s⁻¹ ∈ reflsOf cs Y := by rwa [hs.1.inv]
  have hc (t : W) : t ∈ C ↔ (MulAut.conj s) t ∈ C := by
    refine ⟨conjugate_mem_component cs hC hs, fun ht => ?_⟩
    have hh := conjugate_mem_component cs hC hsi ht
    simpa [MulAut.conj_apply, mul_assoc] using hh
  simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum, map_sub]
  apply Finset.sum_equiv (MulAut.conj s).toEquiv
  · intro t
    change t ∈ (Set.toFinite C).toFinset ↔ (MulAut.conj s) t ∈ (Set.toFinite C).toFinset
    simpa only [Set.Finite.mem_toFinset] using hc t
  · intro t _
    change _ = _ - HXPRINTBR.sg cs (s * t * s⁻¹) (HXPRINTBR.sg cs s v)
    simp only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg]

omit [Fintype B] in
private theorem laplacian_symmetric [Fintype W] {C : Set W} (hC : ∀ t ∈ C, cs.IsReflection t)
    (u v : V) : G (laplacian cs C u) v = G u (laplacian cs C v) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sum,
    map_sub]
  apply Finset.sum_congr rfl
  intro t ht
  have h := F16.Glue.geometricForm_geometricRepresentation cs t u (HXPRINTBR.sg cs t v)
  have hi := HXPRINTBR.sg_inv_sg cs t v
  rw [(hC t ((Set.toFinite C).mem_toFinset.mp ht)).inv] at hi
  change G (HXPRINTBR.sg cs t u) (HXPRINTBR.sg cs t (HXPRINTBR.sg cs t v)) = _ at h
  rw [hi] at h
  rw [h]

omit [Fintype B] in
private theorem laplacian_scalar_on_roots [Fintype W] {Y : S} {C : Set W}
    (hC : IsComp cs Y C) : ∃ a : ℝ, ∀ x ∈ rootSpan cs C, laplacian cs C x = a • x := by
  classical
  let r (t : W) : V := if h : cs.IsReflection t then
    (F48.RootApi.exists_root_of_isReflection cs h).choose else 0
  have hr {t : W} (ht : cs.IsReflection t) : r t ∈ roots cs ∧ rootRefl cs (r t) = t := by
    simpa only [r, dite_eq_left ht] using (F48.RootApi.exists_root_of_isReflection cs ht).choose_spec
  let a (t : W) := G (r t) (laplacian cs C (r t))
  have eig {t : W} (ht : t ∈ reflsOf cs Y) : laplacian cs C (r t) = a t • r t := by
    obtain ⟨hrt, he⟩ := hr ht.1
    have hs := F73.RootApi.rootRefl_self cs hrt
    rw [he] at hs
    have hn := laplacian_comm cs hC ht (r t)
    rw [show HXPRINTBR.sg cs t (r t) = -r t from hs, map_neg] at hn
    have hv := F48.RootApi.rootRefl_apply cs hrt (laplacian cs C (r t))
    rw [he] at hv
    change HXPRINTBR.sg cs t (laplacian cs C (r t)) = _ at hv
    rw [hn] at hv
    let v := laplacian cs C (r t)
    have hh : (2 : ℝ) • v = (2 * a t) • r t := by
      change -v = v - (2 * a t) • r t at hv
      rw [two_smul]
      calc
        v + v = v - (-v) := by abel
        _ = _ := by rw [hv]; abel
    rw [mul_smul] at hh
    exact smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) hh
  have along {s t : W} (h : linked cs Y s t) : a s = a t := by
    have hn : G (r s) (r t) ≠ 0 := by
      intro hz
      have hc := F48.RootApi.commute_rootRefl_of_orthogonal cs (hr h.1.1).1 (hr h.2.1.1).1 hz
      rw [(hr h.1.1).2, (hr h.2.1.1).2] at hc
      exact h.2.2 hc.eq
    have e := laplacian_symmetric cs (C := C) (fun s hs => (comp_subset cs hC hs).1) (r s) (r t)
    rw [eig h.1, eig h.2.1] at e
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
    exact mul_right_cancel₀ hn e
  have connected {s t : W} (h : Relation.EqvGen (linked cs Y) s t) : a s = a t := by
    induction h with
    | rel _ _ h => exact along h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨o, _, hset⟩ := hC
  refine ⟨a o, ?_⟩
  have hle : rootSpan cs C ≤ (laplacian cs C - a o • LinearMap.id).ker := by
    apply Submodule.span_le.mpr
    rintro v ⟨hv, ht⟩
    change laplacian cs C v - a o • v = 0
    apply sub_eq_zero.mpr
    rw [hset] at ht
    have er := eig ht.1
    rw [← connected ht.2] at er
    rcases F48.RootApi.rootRefl_inj cs hv (hr ht.1.1).1 (hr ht.1.1).2.symm with h | h
    · exact h ▸ er
    · calc
        laplacian cs C v = laplacian cs C (-r (rootRefl cs v)) := congrArg _ h
        _ = a o • (-r (rootRefl cs v)) := by rw [map_neg, er, smul_neg]
        _ = a o • v := congrArg _ h.symm
  exact fun x hx => sub_eq_zero.mp (hle hx)

private theorem component_laplacian [Fintype W] {Y : S} {C : Set W} (hC : IsComp cs Y C)
    (v : V) (hv : v ∈ (G).orthogonal (interH cs C)) :
    (∑ t ∈ (Set.toFinite C).toFinset, (v - HXPRINTBR.sg cs t v)) = (coxNumC cs C : ℝ) • v := by
  classical
  let U := rootSpan cs C
  have ht {t : W} (h : t ∈ C) := (comp_subset cs hC h).1
  have horth : interH cs C = (G).orthogonal U := interH_eq_orthogonal cs fun t h => ht h
  have hvU : v ∈ U := by
    rwa [horth, F73.RootApi.orthogonal_orthogonal cs] at hv
  have hdim : rankC cs C = Module.finrank ℝ U := by
    rw [rankC, horth, LinearMap.BilinForm.finrank_orthogonal (F73.RootApi.geometricForm_nondegenerate cs),
      Module.finrank_finsupp_self]
    have hle : Module.finrank ℝ U ≤ Fintype.card B := by simpa only [Module.finrank_finsupp_self] using U.finrank_le
    omega
  obtain ⟨a, ha⟩ := laplacian_scalar_on_roots cs hC
  have hrange (x : V) : laplacian cs C x ∈ U := by
    simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply Submodule.sum_mem
    intro t ht'
    have hmem := (Set.toFinite C).mem_toFinset.mp ht'
    obtain ⟨r, hr, he⟩ := F48.RootApi.exists_root_of_isReflection cs (ht hmem)
    have hs : r ∈ U := Submodule.subset_span ⟨hr, he ▸ hmem⟩
    rw [← he]
    change x - F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) x ∈ U
    rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
    exact U.smul_mem _ hs
  let L := (laplacian cs C).codRestrict U hrange
  have htr : LinearMap.trace ℝ V (laplacian cs C) = a * Module.finrank ℝ U := by
    have := Module.Free.of_divisionRing ℝ U
    change LinearMap.trace ℝ V (U.subtype ∘ₗ L) = _
    rw [LinearMap.trace_comp_comm' (R := ℝ) (M := V) (N := U) L U.subtype]
    have he : L ∘ₗ U.subtype = a • LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact Subtype.ext (ha x x.2)
    rw [he, map_smul, smul_eq_mul]
    exact congrArg (fun z : ℝ => a * z) (LinearMap.trace_id (R := ℝ) (M := U))
  have tr : LinearMap.trace ℝ V (laplacian cs C) = 2 * (C.ncard : ℝ) := by
    rw [laplacian, map_sum]
    calc
      _ = ∑ _t ∈ (Set.toFinite C).toFinset, (2 : ℝ) := by
        apply Finset.sum_congr rfl
        intro t hm
        obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs (ht ((Set.toFinite C).mem_toFinset.mp hm))
        have he : LinearMap.id - HXPRINTBR.sg cs (rootRefl cs r) = (2 : ℝ) • (G r).smulRight r := by
          apply LinearMap.ext
          intro x
          change x - F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs r) x = _
          rw [F48.RootApi.rootRefl_apply cs hr, sub_sub_cancel]
          simp only [LinearMap.smul_apply, LinearMap.smulRight_apply, mul_smul]
        rw [he, map_smul, LinearMap.trace_smulRight, F73.RootApi.form_root_self cs hr, smul_eq_mul, mul_one]
      _ = _ := by
        rw [Set.ncard_eq_toFinset_card C (Set.toFinite C), Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpos : C.Nonempty := by
    obtain ⟨t, hx, rfl⟩ := hC
    exact ⟨t, hx, .refl _⟩
  have hcpos : (0 : ℝ) < C.ncard := by exact_mod_cast ((Set.ncard_pos (Set.toFinite C)).mpr hpos)
  have hr0 : (Module.finrank ℝ U : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero, tr] at htr
    linarith
  have he : (coxNumC cs C : ℝ) = a := by
    have e := tr.symm.trans htr
    rw [coxNumC, hdim]
    push_cast
    exact (div_eq_iff hr0).mpr e
  rw [he]
  simpa only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply] using ha v hvU

private theorem PC_component_split [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) : PC cs C.1 X = (X ⊓ rootSpan cs C.1) ⊔ interH cs C.1 := by
  apply le_antisymm _ (sup_le (inf_le_left.trans (le_PC cs _ _)) (interH_le_cflat cs (PC_isCFlat cs _ _)))
  intro x hx
  obtain ⟨u, hu, b, hb, he⟩ := Submodule.mem_sup.mp
    (show x ∈ rootSpan cs C.1 ⊔ interH cs C.1 by rw [(span_compl cs C).sup_eq_top]; trivial)
  refine Submodule.mem_sup.mpr ⟨u, ⟨?_, hu⟩, b, hb, he⟩
  change u ∈ X
  rw [← iInf_component_PC cs hX hYX]
  apply (Submodule.mem_iInf _).mpr
  intro D
  by_cases hd : D = C
  · subst D
    have hh := (PC cs C.1 X).sub_mem hx (interH_le_cflat cs (PC_isCFlat cs _ _) hb)
    rwa [← he, add_sub_cancel_right] at hh
  · apply interH_le_cflat cs (PC_isCFlat cs _ _)
    simp only [interH, Submodule.mem_iInf]
    intro t ht
    exact (iInf₂_le t (show t ∈ reflsOf cs Y \ C.1 from
      ⟨comp_subset cs D.2 ht, fun hc => hd (comp_eq_of_common cs D C ht hc)⟩) :
      interH cs (reflsOf cs Y \ C.1) ≤ PRINTBR.fixSp cs t) (span_le_other cs C hu)

private theorem dimXC_eq_finrank [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) : dimXC cs C.1 X = Module.finrank ℝ (X ⊓ rootSpan cs C.1 : S) := by
  have hl := Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ rootSpan cs C.1) (interH cs C.1)
  have hd := (span_compl cs C).disjoint.mono_left (inf_le_right : X ⊓ rootSpan cs C.1 ≤ rootSpan cs C.1)
  rw [← PC_component_split cs hX hYX C, hd.eq_bot, finrank_bot, add_zero] at hl
  have he : Module.finrank ℝ (PC cs C.1 X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs C.1 X).finrank_le
  unfold dimXC rankC
  omega

private noncomputable abbrev retractTo (X : S) : V →ₗ[ℝ] X :=
  X.projectionOnto X.exists_isCompl.choose X.exists_isCompl.choose_spec

private noncomputable abbrev traceOn (X : S) (f : V →ₗ[ℝ] V) : ℝ :=
  LinearMap.trace ℝ X (retractTo X ∘ₗ f ∘ₗ X.subtype)

private noncomputable abbrev normalWeight (X : S) (t : W) : ℝ :=
  traceOn X (LinearMap.id - HXPRINTBR.sg cs t)

omit [Fintype B] in
private theorem normalWeight_zero (X : S) {t : W} (hx : X ≤ PRINTBR.fixSp cs t) :
    normalWeight cs X t = 0 := by
  have he : (LinearMap.id - HXPRINTBR.sg cs t) ∘ₗ X.subtype = 0 := by
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mpr (HXPRINTBR.mem_fix.mp (hx x.2)).symm
  simp only [normalWeight, traceOn, he, LinearMap.comp_zero, map_zero]

/-- The projected contributions from one component have total trace (h_C \,\dim X_C). -/
private theorem component_projected_trace [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    {A : Set W} (hA : IsComp cs Y A) :
    (∑ t ∈ (Set.toFinite A).toFinset, normalWeight cs X t) =
      (coxNumC cs A : ℝ) * dimXC cs A X := by
  classical
  let C : CompIndex cs Y := ⟨A, hA⟩
  let P := X ⊓ rootSpan cs A
  let a : ℝ := coxNumC cs A
  have hact {u : V} (hu : u ∈ rootSpan cs A) : laplacian cs A u = a • u := by
    have ho := interH_eq_orthogonal cs (A := A) (fun s hs => (comp_subset cs hA hs).1)
    have hx : u ∈ (G).orthogonal (interH cs A) := by rwa [ho, F73.RootApi.orthogonal_orthogonal cs]
    simpa only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply] using
      component_laplacian cs hA u hx
  have hfix {b : V} (hb : b ∈ interH cs A) : laplacian cs A b = 0 := by
    simp only [laplacian, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
    apply Finset.sum_eq_zero
    intro t ht
    have hb' := (iInf₂_le t ((Set.toFinite A).mem_toFinset.mp ht) : interH cs A ≤ PRINTBR.fixSp cs t) hb
    rw [HXPRINTBR.mem_fix.mp hb', sub_self]
  have hmem (x : X) : laplacian cs A x ∈ P := by
    have hx := le_PC cs A X x.2
    rw [PC_component_split cs hX hYX C] at hx
    obtain ⟨u, hu, b, hb, he⟩ := Submodule.mem_sup.mp hx
    rw [← he, map_add, hfix hb, add_zero, hact hu.2]
    exact P.smul_mem _ hu
  let f := ((laplacian cs A).comp X.subtype).codRestrict P hmem
  let j : P →ₗ[ℝ] X := Submodule.inclusion inf_le_left
  have h₁ : retractTo X ∘ₗ laplacian cs A ∘ₗ X.subtype = j ∘ₗ f := by
    apply LinearMap.ext
    intro x
    exact X.projectionOnto_apply_of_mem_left _ (hmem x).1
  have h₂ : f ∘ₗ j = a • LinearMap.id := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (hact u.2.2)
  have := Module.Free.of_divisionRing ℝ X
  have := Module.Free.of_divisionRing ℝ P
  calc
    _ = traceOn X (laplacian cs A) := by
      unfold normalWeight traceOn
      rw [← map_sum]
      apply congrArg (LinearMap.trace ℝ X)
      ext x
      simp [laplacian, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    _ = LinearMap.trace ℝ P (a • LinearMap.id) := by
      rw [traceOn, h₁, LinearMap.trace_comp_comm' (R := ℝ) (M := X) (N := P) f j, h₂]
    _ = a * Module.finrank ℝ P := by
      rw [map_smul, smul_eq_mul]
      exact congrArg (fun z : ℝ => a * z) (LinearMap.trace_id (R := ℝ) (M := P))
    _ = _ := by rw [dimXC_eq_finrank cs hX hYX C]

private theorem finrank_cut [Fintype W] {X : S} {t : W} (ht : cs.IsReflection t)
    (hn : ¬ X ≤ PRINTBR.fixSp cs t) :
    Module.finrank ℝ (X ⊓ PRINTBR.fixSp cs t : S) + 1 = Module.finrank ℝ X := by
  obtain ⟨r, hr, rfl⟩ := F48.RootApi.exists_root_of_isReflection cs ht
  let H := PRINTBR.fixSp cs (rootRefl cs r)
  have hmem (v : V) : v ∈ H ↔ G r v = 0 := HXPRINTBR.mem_fix.trans (F73.RootApi.rootRefl_fix_iff cs hr v)
  let f := (G r).comp X.subtype
  have hf : f ≠ 0 := by
    intro h
    apply hn
    intro v hv
    exact (hmem v).mpr (LinearMap.congr_fun h (⟨v,hv⟩ : X))
  have he : f.ker = (X ⊓ H).comap X.subtype := by
    ext u
    change G r u = 0 ↔ u.1 ∈ X ∧ u.1 ∈ H
    simp only [u.2, true_and, hmem]
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) (V₁ := X) (f := f) hf
  rw [he, (Submodule.comapSubtypeEquivOfLe (inf_le_left : X ⊓ H ≤ X)).finrank_eq] at h
  exact h

omit [Fintype B] in
private theorem cflat_cut {C : Set W} {F : S} {t : W} (hF : IsCFlat cs C F) (ht : t ∈ C) :
    IsCFlat cs C (F ⊓ PRINTBR.fixSp cs t) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hF
  refine ⟨insert t A, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_insert.mp hs).elim (fun he => he ▸ ht) (hA s)
  · rw [Finset.iInf_insert, inf_comm]

private theorem cut_coordinates [Fintype W] {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (C : CompIndex cs Y) {t : W} (ht : t ∈ C.1) (D : CompIndex cs Y) :
    PC cs D.1 (X ⊓ PRINTBR.fixSp cs t) =
      @ite S (D = C) (Classical.propDecidable _) (PC cs D.1 X ⊓ PRINTBR.fixSp cs t) (PC cs D.1 X) := by
  classical
  let F (D : CompIndex cs Y) := if D = C then PC cs D.1 X ⊓ PRINTBR.fixSp cs t else PC cs D.1 X
  have hF (D : CompIndex cs Y) : IsCFlat cs D.1 (F D) := by
    by_cases h : D = C
    · subst D
      simpa [F] using cflat_cut cs (PC_isCFlat cs C.1 X) ht
    · simpa [F, h] using PC_isCFlat cs D.1 X
  have hi : (⨅ D, F D) = X ⊓ PRINTBR.fixSp cs t := by
    apply le_antisymm
    · apply le_inf
      · rw [← iInf_component_PC cs hX hYX]
        exact iInf_mono fun D => by by_cases hd : D = C <;> simp [F, hd]
      · exact (iInf_le F C).trans (by simp [F])
    · refine le_iInf fun D => ?_
      by_cases hd : D = C <;> simp [F, hd, inf_le_left.trans (le_PC cs _ X), inf_le_right]
  rw [← hi]
  by_cases hd : D = C <;> simpa only [F, hd, ite_true, ite_false] using PC_iInf_components cs F hF D

end Components

section FiniteIncidence

variable {A : Type*} [PartialOrder A] (p : A → Prop)

local notation "Points" => {x : A // p x}

private noncomputable abbrev intervalSum {R : Type*} [AddCommMonoid R] (Y X : A)
    (f : A → R) : R :=
  ∑ᶠ (Z) (_ : p Z ∧ Y ≤ Z ∧ Z ≤ X), f Z

open Classical in
private noncomputable abbrev flatMatrix (f : A → A → ℚ) :
    Matrix Points Points ℚ :=
  Matrix.of fun Y X => if Y.1 ≤ X.1 then f Y.1 X.1 else 0

open Classical in
omit [PartialOrder A] in
private theorem sum_subtype_filter [Fintype Points] {R : Type*} [AddCommMonoid R]
    (q : A → Prop) [DecidablePred q] (f : A → R) :
    (∑ᶠ (Z) (_ : p Z ∧ q Z), f Z) = ∑ Z : Points, if q Z.1 then f Z.1 else 0 := by
  classical
  let g := fun Z : A => if q Z then f Z else 0
  change _ = ∑ Z : Points, g Z.1
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond (f := g)]
  apply finsum_congr
  intro Z
  by_cases hz : p Z <;> by_cases h : q Z <;> simp [g, hz, h]

open Classical in
private theorem intervalSum_eq [Fintype Points] {R : Type*} [AddCommMonoid R]
    (Y X : A) (f : A → R) :
    intervalSum p Y X f = ∑ Z : Points, if Y ≤ Z.1 ∧ Z.1 ≤ X then f Z.1 else 0 :=
  sum_subtype_filter p (fun Z => Y ≤ Z ∧ Z ≤ X) f

private theorem flatMatrix_mul [Fintype Points] (f g : A → A → ℚ) :
    flatMatrix p f * flatMatrix p g =
      flatMatrix p (fun Y X => intervalSum p Y X fun Z => f Y Z * g Z X) := by
  classical
  ext Y X
  rw [Matrix.mul_apply]
  simp only [flatMatrix, Matrix.of_apply]
  by_cases hYX : Y.1 ≤ X.1
  · rw [ite_eq_left hYX, intervalSum_eq]
    apply Finset.sum_congr rfl
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1 <;> by_cases h₂ : Z.1 ≤ X.1 <;> simp [h₁, h₂]
  · rw [ite_eq_right hYX]
    apply Finset.sum_eq_zero
    intro Z _
    by_cases h₁ : Y.1 ≤ Z.1
    · have h₂ : ¬ Z.1 ≤ X.1 := fun h => hYX (h₁.trans h)
      simp [h₂]
    · simp [h₁]

private theorem flatMatrix_eq_iff (f g : A → A → ℚ) :
    flatMatrix p f = flatMatrix p g ↔
      ∀ Y X, p Y → p X → Y ≤ X → f Y X = g Y X := by
  constructor
  · intro h Y X hY hX hYX
    have he := congrArg (fun A : Matrix Points Points ℚ => A ⟨Y, hY⟩ ⟨X, hX⟩) h
    simpa only [flatMatrix, Matrix.of_apply, ite_eq_left hYX] using he
  · intro h
    ext Y X
    by_cases hYX : Y.1 ≤ X.1
    · simp only [flatMatrix, Matrix.of_apply, ite_eq_left hYX, h _ _ Y.2 X.2 hYX]
    · simp only [flatMatrix, Matrix.of_apply, ite_eq_right hYX]

private theorem mobius_right_inverse [Fintype Points] [DecidableEq Points] {u : A → A → ℤ}
    (hμ : (∀ X, p X → u X X = 1) ∧
      ∀ X Y, p X → p Y → Y ≤ X → Y ≠ X → intervalSum p Y X (u X) = 0) :
    flatMatrix p (fun _ _ => 1) * flatMatrix p (fun Y X => (u X Y : ℚ)) = 1 := by
  classical
  rw [flatMatrix_mul]
  ext Y X
  simp only [flatMatrix, Matrix.of_apply, Matrix.one_apply, one_mul]
  by_cases he : Y = X
  · subst X
    have hsingle (Z : A) : (p Z ∧ Y.1 ≤ Z ∧ Z ≤ Y.1) ↔ Z = Y.1 :=
      ⟨fun h => le_antisymm h.2.2 h.2.1, fun h => by subst Z; exact ⟨Y.2, le_rfl, le_rfl⟩⟩
    simp only [le_refl, ite_true, intervalSum, hsingle, finsum_cond_eq_left, hμ.1 _ Y.2, Int.cast_one]
  · rw [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · rw [ite_eq_left hYX]
      have hn := hμ.2 X Y X.2 Y.2 hYX (fun h => he (Subtype.ext h))
      change intervalSum p Y X (u X) = 0 at hn
      rw [intervalSum_eq] at hn ⊢
      have hc := congrArg (fun k : ℤ => (k : ℚ)) hn
      push_cast at hc
      simpa only [apply_ite (fun k : ℤ => (k : ℚ)), Int.cast_zero] using hc
    · exact ite_eq_right hYX

private theorem vecMul_flatMatrix [Fintype Points] (v : A → ℚ) (k : A → A → ℚ) (X : Points) :
    Matrix.vecMul (fun Z : Points => v Z.1) (flatMatrix p k) X =
      ∑ᶠ (Z) (_ : p Z ∧ Z ≤ X.1), v Z * k Z X.1 := by
  classical
  rw [sum_subtype_filter, Matrix.vecMul, dotProduct]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z.1 ≤ X.1
  · simp only [flatMatrix, Matrix.of_apply, ite_eq_left h]
  · simp only [flatMatrix, Matrix.of_apply, ite_eq_right h, mul_zero]

end FiniteIncidence

local notation "FlatSpace" => Submodule ℝ (B →₀ ℝ)

private noncomputable abbrev componentWeight (Y X : FlatSpace) (q : Set W → ℚ) : ℚ :=
  ∏ᶠ (C) (_ : IsComp cs Y C), q C ^ dimXC cs C X

omit [Fintype B] in
private theorem isCFlat_all_reflections (X : FlatSpace) :
    IsCFlat cs (reflsOf cs ⊥) X ↔ P2T1.IsFlat cs X := by
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, fun t ht => (hA t ht).1, rfl⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, fun t ht => ⟨hA t ht, bot_le⟩, rfl⟩

section Translation

open Classical

open Polynomial

local notation "S" => Submodule ℝ (B →₀ ℝ)

local notation "Flats" => {X : S // P2T1.IsFlat cs X}

variable [Fintype W]

private noncomputable local instance componentIndexFintype (Y : S) : Fintype (CompIndex cs Y) :=
  Fintype.ofFinite _

private noncomputable local instance flatIndexFintype : Fintype Flats := (finite_flats cs).fintype

omit [Fintype W] in
private theorem component_rank_difference (A : Set W) (X : S) :
    dimXC cs A X = Module.finrank ℝ (PC cs A X) - Module.finrank ℝ (interH cs A) := by
  have hd : Module.finrank ℝ (PC cs A X) ≤ Fintype.card B := by
    simpa only [Module.finrank_finsupp_self] using (PC cs A X).finrank_le
  unfold dimXC rankC
  omega

private theorem exists_positive_coordinate {Y X : S} (hY : P2T1.IsFlat cs Y)
    (hX : P2T1.IsFlat cs X) (hYX : Y < X) :
    ∃ D : CompIndex cs Y, 0 < dimXC cs D.1 X := by
  by_contra! hn
  apply hYX.ne
  rw [← iInf_component_PC cs hY (le_refl Y), ← iInf_component_PC cs hX hYX.le]
  apply iInf_congr
  intro D
  rw [PC_at_base cs D.2]
  apply Submodule.eq_of_le_of_finrank_le (interH_le_cflat cs (PC_isCFlat cs D.1 X))
  have hd := hn D
  rw [component_rank_difference] at hd
  omega

private theorem dimensions_after_cut {Y X : S} (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (D : CompIndex cs Y) {t : W} (ht : t ∈ D.1) (hn : ¬ X ≤ PRINTBR.fixSp cs t) :
    dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) + 1 = dimXC cs D.1 X ∧
    ∀ A : CompIndex cs Y, A ≠ D → dimXC cs A.1 (X ⊓ PRINTBR.fixSp cs t) = dimXC cs A.1 X := by
  have he := cut_coordinates cs hX hYX D ht D
  rw [ite_eq_left rfl] at he
  have hb := Submodule.finrank_mono (interH_le_cflat cs (PC_isCFlat cs D.1 (X ⊓ PRINTBR.fixSp cs t)))
  have hf := finrank_cut cs (X := PC cs D.1 X) (comp_subset cs D.2 ht).1
    (fun h => hn ((le_PC cs _ _).trans h))
  have hh := congrArg (fun Z : S => Module.finrank ℝ Z) he
  constructor
  · rw [component_rank_difference, component_rank_difference]
    omega
  · intro A ha
    have h := cut_coordinates cs hX hYX D ht A
    rw [ite_eq_right ha] at h
    rw [component_rank_difference, component_rank_difference, h]

omit [Fintype B] in
private theorem sum_over_components {K : Type*} [AddCommMonoid K] (Y : S) (f : W → K) :
    (∑ D : CompIndex cs Y, ∑ t ∈ (Set.toFinite D.1).toFinset, f t) =
      ∑ t ∈ (Set.toFinite (reflsOf cs Y)).toFinset, f t := by
  let s := fun D : CompIndex cs Y => (Set.toFinite D.1).toFinset
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (CompIndex cs Y))) s := by
    intro D _ A _ hDA
    exact Finset.disjoint_left.mpr fun _ ht ha => hDA
      (comp_eq_of_common cs D A ((Set.toFinite D.1).mem_toFinset.mp ht) ((Set.toFinite A.1).mem_toFinset.mp ha))
  have he : Finset.univ.biUnion s = (Set.toFinite (reflsOf cs Y)).toFinset := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, s, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨D, ht⟩ => comp_subset cs D.2 ht, comp_of_refl cs⟩
  rw [← he, Finset.sum_biUnion hdis]

private noncomputable def linearFactor (q : Set W → ℝ) (A : Set W) : Polynomial ℝ :=
  Polynomial.C (q A) + Polynomial.X * Polynomial.C (coxNumC cs A : ℝ)

private noncomputable def polyEntry (q : Set W → ℝ) (Y X : S) : Polynomial ℝ :=
  if Y ≤ X then ∏ D : CompIndex cs Y, linearFactor cs q D.1 ^ dimXC cs D.1 X else 0

private theorem polyEntry_zero_eval (Y X : Flats) :
    (polyEntry cs (fun _ => 0) Y.1 X.1).eval 0 = if Y = X then 1 else 0 := by
  by_cases he : Y = X
  · subst X
    have hd (D : CompIndex cs Y.1) : dimXC cs D.1 Y.1 = 0 := dimXC_at_base cs D.2
    simp [polyEntry, hd]
  · rw [ite_eq_right he]
    by_cases hYX : Y.1 ≤ X.1
    · obtain ⟨D, hd⟩ := exists_positive_coordinate cs Y.2 X.2
        (lt_of_le_of_ne hYX (fun h => he (Subtype.ext h)))
      rw [polyEntry, ite_eq_left hYX, Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ D)
      simp [linearFactor, zero_pow hd.ne']
    · simp [polyEntry, hYX]

private noncomputable def cutTerm (f : S → Polynomial ℝ) (X : S) (t : W) : Polynomial ℝ :=
  if cs.IsReflection t ∧ ¬ X ≤ PRINTBR.fixSp cs t then
    Polynomial.C (normalWeight cs X t) * f (X ⊓ PRINTBR.fixSp cs t) else 0

private theorem polyEntry_derivative (q : Set W → ℝ) (Y X : S) (hX : P2T1.IsFlat cs X) :
    derivative (polyEntry cs q Y X) = ∑ t : W, cutTerm cs (polyEntry cs q Y) X t := by
  by_cases hYX : Y ≤ X
  · let p := fun D : CompIndex cs Y => linearFactor cs q D.1
    let d := fun D : CompIndex cs Y => dimXC cs D.1 X
    let low := fun D : CompIndex cs Y =>
      (∏ A ∈ Finset.univ.erase D, p A ^ d A) * p D ^ (d D - 1)
    have dh (D : CompIndex cs Y) : derivative (p D) = Polynomial.C (coxNumC cs D.1 : ℝ) := by
      simp [p, linearFactor, Polynomial.derivative_mul]
    have cut (D : CompIndex cs Y) {t : W} (ht : t ∈ D.1) :
        Polynomial.C (normalWeight cs X t) * low D = cutTerm cs (polyEntry cs q Y) X t := by
      obtain ⟨hr, hYt⟩ := comp_subset cs D.2 ht
      by_cases hXt : X ≤ PRINTBR.fixSp cs t
      · simp [cutTerm, hXt, normalWeight_zero cs X hXt]
      · rw [cutTerm, ite_eq_left ⟨hr, hXt⟩, polyEntry, ite_eq_left (le_inf hYX hYt)]
        apply congrArg (fun v : Polynomial ℝ => Polynomial.C (normalWeight cs X t) * v)
        obtain ⟨hc, ho⟩ := dimensions_after_cut cs hX hYX D ht hXt
        have hd : d D - 1 = dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) := by dsimp [d]; omega
        calc
          low D = (∏ A ∈ Finset.univ.erase D, p A ^ dimXC cs A.1 (X ⊓ PRINTBR.fixSp cs t)) *
              p D ^ dimXC cs D.1 (X ⊓ PRINTBR.fixSp cs t) := by
            dsimp only [low]
            rw [hd]
            congr 1
            apply Finset.prod_congr rfl
            intro A hA
            rw [ho A (Finset.mem_erase.mp hA).1]
          _ = _ := Finset.prod_erase_mul _ _ (Finset.mem_univ D)
    calc
      derivative (polyEntry cs q Y X) =
          ∑ D : CompIndex cs Y, Polynomial.C ((coxNumC cs D.1 : ℝ) * (d D : ℝ)) * low D := by
        rw [polyEntry, ite_eq_left hYX, Polynomial.derivative_prod_finset]
        apply Finset.sum_congr rfl
        intro D _
        change (∏ A ∈ Finset.univ.erase D, p A ^ d A) * derivative (p D ^ d D) = _
        rw [Polynomial.derivative_pow, dh, map_mul]
        dsimp only [low]
        ring
      _ = ∑ D : CompIndex cs Y, ∑ t ∈ (Set.toFinite D.1).toFinset,
            cutTerm cs (polyEntry cs q Y) X t := by
        apply Finset.sum_congr rfl
        intro D _
        dsimp only [d]
        rw [← component_projected_trace cs hX hYX D.2, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t ht => cut D ((Set.toFinite D.1).mem_toFinset.mp ht)
      _ = _ := by
        rw [sum_over_components]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        by_cases h : cs.IsReflection t ∧ ¬ X ≤ PRINTBR.fixSp cs t
        · have hn : ¬ Y ≤ X ⊓ PRINTBR.fixSp cs t := fun hy => ht
            ((Set.toFinite (reflsOf cs Y)).mem_toFinset.mpr ⟨h.1, hy.trans inf_le_right⟩)
          simp [cutTerm, h, polyEntry, hn]
        · simp [cutTerm, h]
  · rw [polyEntry, ite_eq_right hYX, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have hn : ¬ Y ≤ X ⊓ PRINTBR.fixSp cs t := fun h => hYX (h.trans inf_le_left)
    simp [cutTerm, polyEntry, hn]

private theorem polyEntry_convolution (q : Set W → ℝ) (Y X : Flats) :
    polyEntry cs q Y.1 X.1 =
      ∑ Z : Flats, Polynomial.C ((polyEntry cs q Y.1 Z.1).eval 0) *
        polyEntry cs (fun _ => 0) Z.1 X.1 := by
  let v (Z : Flats) := (polyEntry cs q Y.1 Z.1).eval 0
  let rhs (U : S) := ∑ Z : Flats, Polynomial.C (v Z) * polyEntry cs (fun _ => 0) Z.1 U
  have hrhs (U : S) (hU : P2T1.IsFlat cs U) :
      derivative (rhs U) = ∑ t : W, cutTerm cs rhs U t := by
    calc
      _ = ∑ Z : Flats, Polynomial.C (v Z) * ∑ t : W, cutTerm cs (polyEntry cs (fun _ => 0) Z.1) U t := by
        rw [show derivative (rhs U) = _ from Polynomial.derivative_sum]
        apply Finset.sum_congr rfl
        intro Z _
        rw [Polynomial.derivative_C_mul, polyEntry_derivative cs _ Z.1 U hU]
      _ = _ := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : cs.IsReflection t ∧ ¬ U ≤ PRINTBR.fixSp cs t
        · simp only [cutTerm, ite_eq_left ht, rhs, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro Z _
          ring
        · simp [cutTerm, ht]
  have hzero (U : Flats) : (rhs U.1).eval 0 = v U := by
    simp only [rhs, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, polyEntry_zero_eval]
    simp [mul_ite]
  suffices h : ∀ n (U : Flats), Module.finrank ℝ U.1 = n → polyEntry cs q Y.1 U.1 = rhs U.1 from
    h _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hdim
    have hd : derivative (polyEntry cs q Y.1 U.1) = derivative (rhs U.1) := by
      rw [polyEntry_derivative cs _ _ _ U.2, hrhs _ U.2]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : cs.IsReflection t ∧ ¬ U.1 ≤ PRINTBR.fixSp cs t
      · have hflat := (isCFlat_all_reflections cs (U.1 ⊓ PRINTBR.fixSp cs t)).mp
          (cflat_cut cs ((isCFlat_all_reflections cs U.1).mpr U.2) ⟨ht.1, bot_le⟩)
        let A : Flats := ⟨U.1 ⊓ PRINTBR.fixSp cs t, hflat⟩
        have hcut := finrank_cut cs ht.1 ht.2
        have hh : Module.finrank ℝ A.1 < n := by
          change Module.finrank ℝ (U.1 ⊓ PRINTBR.fixSp cs t : S) < n
          omega
        simp only [cutTerm, ite_eq_left ht]
        exact congrArg (fun w : Polynomial ℝ => Polynomial.C (normalWeight cs U.1 t) * w) (ih _ hh A rfl)
      · simp [cutTerm, ht]
    apply sub_eq_zero.mp
    have hc := Polynomial.eq_C_of_derivative_eq_zero (p := polyEntry cs q Y.1 U.1 - rhs U.1)
      (by rw [map_sub, hd, sub_self])
    rw [hc, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, hzero U]
    simp [v]

private theorem eval_polyEntry_rat (q : Set W → ℚ) (Y X : S) (m : ℤ) :
    (polyEntry cs (fun A => (q A : ℝ)) Y X).eval (m : ℝ) =
      if Y ≤ X then (componentWeight cs Y X (fun A => q A + (m : ℚ) * coxNumC cs A) : ℝ) else 0 := by
  by_cases hYX : Y ≤ X
  · rw [polyEntry, ite_eq_left hYX, ite_eq_left hYX, Polynomial.eval_prod, componentWeight,
      ← finprod_subtype_eq_finprod_cond, finprod_eq_prod_of_fintype]
    push_cast
    apply Finset.prod_congr rfl
    intro D _
    simp [linearFactor]
    rw [mul_comm (coxNumC cs D.1 : ℝ) (m : ℝ)]
  · simp [polyEntry, hYX]

/-- Translation of the factored dimension polynomial, with an arbitrary origin in each component. -/
private theorem projected_normals (Y X : S) (hY : P2T1.IsFlat cs Y) (hX : P2T1.IsFlat cs X) (hYX : Y ≤ X)
    (q : Set W → ℚ) (m : ℤ) :
    (∏ᶠ (A) (_ : IsComp cs Y A), (q A + (m : ℚ) * coxNumC cs A) ^ dimXC cs A X) =
      ∑ᶠ (Z) (_ : P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ X),
        (∏ᶠ (A) (_ : IsComp cs Y A), q A ^ dimXC cs A Z) * Bm cs Z X m := by
  have ev0 (Z : Flats) :
      (polyEntry cs (fun A => (q A : ℝ)) Y Z.1).eval 0 =
        if Y ≤ Z.1 then (componentWeight cs Y Z.1 q : ℝ) else 0 := by
    simpa only [Int.cast_zero, zero_mul, add_zero] using eval_polyEntry_rat cs q Y Z.1 0
  have evB (Z : Flats) : (polyEntry cs (fun _ => 0) Z.1 X).eval (m : ℝ) = (Bm cs Z.1 X m : ℝ) := by
    by_cases hZX : Z.1 ≤ X <;>
      simpa [Bm, componentWeight, hZX] using eval_polyEntry_rat cs (fun _ => 0) Z.1 X m
  have h := congrArg (Polynomial.eval (m : ℝ))
    (polyEntry_convolution cs (fun A => (q A : ℝ)) ⟨Y, hY⟩ ⟨X, hX⟩)
  change (polyEntry cs (fun A => (q A : ℝ)) Y X).eval (m : ℝ) =
    (∑ Z : Flats, Polynomial.C ((polyEntry cs (fun A => (q A : ℝ)) Y Z.1).eval 0) *
      polyEntry cs (fun _ => 0) Z.1 X).eval (m : ℝ) at h
  rw [eval_polyEntry_rat, ite_eq_left hYX, Polynomial.eval_finsetSum] at h
  change componentWeight cs Y X _ = intervalSum (P2T1.IsFlat cs) Y X (fun Z => componentWeight cs Y Z q * Bm cs Z X m)
  rw [intervalSum_eq]
  apply Rat.cast_injective (α := ℝ)
  rw [h]
  push_cast
  apply Finset.sum_congr rfl
  intro Z _
  rw [Polynomial.eval_mul, Polynomial.eval_C, ev0, evB]
  by_cases hYZ : Y ≤ Z.1 <;> by_cases hZX : Z.1 ≤ X <;> simp [hYZ, hZX, Bm]

end Translation

section OneStep

variable [Fintype W]

local notation "Flat" => {X : FlatSpace // P2T1.IsFlat cs X}

private noncomputable local instance flatFintypeForStep : Fintype Flat := (finite_flats cs).fintype

/-- The flat transition for one step, in its incidence form E B₁ M. -/
private noncomputable def flatStep (μ : FlatSpace → FlatSpace → ℤ) : Matrix Flat Flat ℚ :=
  flatMatrix (P2T1.IsFlat cs)
    (fun Y X => componentWeight cs Y X (fun A => 1 + coxNumC cs A)) *
  flatMatrix (P2T1.IsFlat cs) (fun Y X => (μ X Y : ℚ))

private theorem chi_as_row (μ : FlatSpace → FlatSpace → ℤ) (t : ℤ) :
    (fun X : Flat => (P2T1.chiX cs μ X.1 t : ℚ)) =
      Matrix.vecMul (fun Y : Flat => (t : ℚ) ^ Module.finrank ℝ Y.1)
        (flatMatrix (P2T1.IsFlat cs) fun Y X => (μ X Y : ℚ)) := by
  classical
  funext X
  rw [vecMul_flatMatrix (P2T1.IsFlat cs) (fun Y : FlatSpace => (t : ℚ) ^ Module.finrank ℝ Y)
    (fun Y X => (μ X Y : ℚ)) X, P2T1.chiX, sum_subtype_filter, sum_subtype_filter, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro Z _
  by_cases h : Z.1 ≤ X.1 <;> simp [h, mul_comm]

theorem chi_translate_one (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (t : ℤ) (X : Flat) :
    (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) : ℚ) =
      ∑ Y : Flat, (P2T1.chiX cs μ Y.1 t : ℚ) * flatStep cs μ Y X := by
  classical
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let U := flatMatrix (P2T1.IsFlat cs) (fun Y X => (μ X Y : ℚ))
  let B₁ := flatMatrix (P2T1.IsFlat cs) (fun Y X => Bm cs Y X 1)
  let P (s : ℤ) := fun Y : Flat => (s : ℚ) ^ Module.finrank ℝ Y.1
  have cancel : U * E = 1 := mul_eq_one_comm.mp (mobius_right_inverse (P2T1.IsFlat cs) hμ)
  have prod_step : E * B₁ = flatMatrix (P2T1.IsFlat cs)
      (fun Y X => componentWeight cs Y X (fun A => 1 + coxNumC cs A)) := by
    dsimp only [E, B₁]
    rw [flatMatrix_mul, flatMatrix_eq_iff]
    intro Y X hY hX hYX
    simpa [componentWeight, intervalSum] using
      (projected_normals cs Y X hY hX hYX (fun _ => 1) 1).symm
  have shift : P (t + P2L2.hC χ) = Matrix.vecMul (P t) B₁ := by
    funext Z
    dsimp only [P, B₁]
    rw [vecMul_flatMatrix (P2T1.IsFlat cs) (fun Y : FlatSpace => (t : ℚ) ^ Module.finrank ℝ Y)
      (fun Y X => Bm cs Y X 1) Z]
    have hp := projected_normals cs ⊥ Z.1 (bot_isFlat cs χ) Z.2 bot_le (fun _ => (t : ℚ)) 1
    simp only [isComp_bot_iff cs hirr, finprod_cond_eq_left, coxNumC_all_reflections cs hirr χ,
      Int.cast_one, one_mul, bot_le, true_and, dimXC_all_reflections cs χ Z.2] at hp
    rw [Int.cast_add, Int.cast_natCast]
    apply hp.trans
    apply finsum_mem_congr (s := {Y | P2T1.IsFlat cs Y ∧ Y ≤ Z.1}) rfl
    intro Y hY
    rw [dimXC_all_reflections cs χ hY.1]
  have row (s : ℤ) : (fun Y : Flat => (P2T1.chiX cs μ Y.1 s : ℚ)) =
      Matrix.vecMul (P s) U := chi_as_row cs μ s
  have matrixStep : flatStep cs μ = E * B₁ * U := by rw [prod_step]; rfl
  have rows : (fun Y : Flat => (P2T1.chiX cs μ Y.1 (t + P2L2.hC χ) : ℚ)) =
      Matrix.vecMul (fun Y : Flat => (P2T1.chiX cs μ Y.1 t : ℚ)) (flatStep cs μ) := by
    rw [row, row, shift, matrixStep, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cancel, Matrix.one_mul]
  exact congrFun rows X

private theorem step_diag {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat) :
    flatStep cs μ X X = 1 := by
  rw [flatStep, flatMatrix_mul]
  simp only [flatMatrix, Matrix.of_apply, le_refl, ite_true, intervalSum, sum_flat_diagonal cs _ X.2,
    hμ.1 _ X.2, Int.cast_one, mul_one, componentWeight]
  apply finprod_mem_eq_one_of_forall_eq_one (s := {C | IsComp cs X.1 C})
  intro C hC
  rw [dimXC_at_base cs hC, pow_zero]

private theorem step_zero (μ : FlatSpace → FlatSpace → ℤ) (Y X : Flat) (h : ¬ Y.1 ≤ X.1) :
    flatStep cs μ Y X = 0 := by
  rw [flatStep, flatMatrix_mul]
  exact ite_eq_right h

private theorem chi_point (χ : F16.Bicolouring cs) {μ : FlatSpace → FlatSpace → ℤ}
    (hμ : P2T1.IsMobius cs μ) (t : ℤ) : P2T1.chiX cs μ ⊥ t = 1 := by
  classical
  have hb := bot_isFlat cs χ
  unfold P2T1.chiX
  rw [finsum_eq_single _ ⊥]
  · simp [finsum_eq_if, hb, hμ.1 _ hb]
  · intro Y hY
    simp [finsum_eq_if, le_bot_iff, hY]

private theorem step_from_point (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat) :
    flatStep cs μ ⟨⊥, bot_isFlat cs χ⟩ X = (P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) : ℚ) := by
  rw [chi_translate_one cs χ hirr hμ]
  rw [Finset.sum_eq_single (⟨⊥, bot_isFlat cs χ⟩ : Flat)]
  · simp [chi_point cs χ hμ]
  · intro Y _ hn
    have hY : Y.1 ≠ ⊥ := fun he => hn (Subtype.ext he)
    have hzero : P2T1.chiX cs μ Y.1 1 = 0 := by
      simpa [P2T1.chiX] using hμ.2 Y.1 ⊥ Y.2 (bot_isFlat cs χ) bot_le hY.symm
    simp [hzero]
  · simp

theorem chi_strict_middle (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat)
    (hX : 0 < Module.finrank ℝ X.1) (t : ℤ) :
    (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) : ℚ) - P2T1.chiX cs μ X.1 t -
      P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) =
      ∑ Y : Flat, if 0 < Module.finrank ℝ Y.1 ∧ Module.finrank ℝ Y.1 < Module.finrank ℝ X.1
        then (P2T1.chiX cs μ Y.1 t : ℚ) * flatStep cs μ Y X else 0 := by
  classical
  let O : Flat := ⟨⊥, bot_isFlat cs χ⟩
  let C (Y : Flat) := (P2T1.chiX cs μ Y.1 t : ℚ)
  have hdO : Module.finrank ℝ O.1 = 0 := finrank_bot ..
  have hXO : X ≠ O := by rintro rfl; omega
  have hxsum : C X = ∑ Y : Flat, if Y = X then C X else 0 := by simp
  have hpsum : (P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) : ℚ) =
      ∑ Y : Flat, if Y = O then flatStep cs μ O X else 0 := by
    rw [← step_from_point cs χ hirr hμ]; simp [O]
  rw [chi_translate_one cs χ hirr hμ]
  change (∑ Y : Flat, C Y * _) - C X - _ = _
  rw [hxsum, hpsum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro Y _
  by_cases ho : Y = O
  · subst Y
    have hc : C O = 1 := by simp [C, O, chi_point cs χ hμ]
    simp [hdO, hc, hXO.symm]
  by_cases he : Y = X
  · subst Y
    simp [ho, step_diag cs hμ]
  have hp : 0 < Module.finrank ℝ Y.1 := by
    by_contra! hz
    exact ho (Subtype.ext (Submodule.finrank_eq_zero.mp (by omega)))
  by_cases hd : Module.finrank ℝ Y.1 < Module.finrank ℝ X.1
  · simp [hp, hd, he, ho, C]
  · have hn : ¬ Y.1 ≤ X.1 := fun hh =>
        he (Subtype.ext (Submodule.eq_of_le_of_finrank_le hh (le_of_not_gt hd)))
    simp [hd, he, ho, step_zero cs μ Y X hn]

private theorem cardWX_ne_zero (Y : FlatSpace) : (P2T1.cardWX cs Y : ℚ) ≠ 0 := by
  have pos : 0 < {u : W | ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs u x = x}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨1, fun x _ => HXPRINTBR.sg_one cs x⟩
  unfold P2T1.cardWX
  exact_mod_cast (show ({u : W | ∀ x ∈ Y, CoxeterSystem.geometricRepresentation cs u x = x}.ncard : ℕ) ≠ 0 from pos.ne')

private noncomputable def stabilizerIndex (Y : FlatSpace) : ℚ :=
  (P2T1.cardN cs Y : ℚ) / (P2T1.cardWX cs Y : ℚ)

private theorem normalize_count (Y : FlatSpace) {K C : ℤ}
    (h : K * P2T1.cardN cs Y = C * P2T1.cardWX cs Y) :
    (K : ℚ) * stabilizerIndex cs Y = C := by
  rw [stabilizerIndex, ← mul_div_assoc, div_eq_iff (cardWX_ne_zero cs Y)]
  exact_mod_cast h

section OrbitTransport

local notation "V" => B →₀ ℝ

local notation "σ" => HXPRINTBR.sg cs

private noncomputable abbrev translate (g : W) (F : FlatSpace) := F.map (σ g)

private theorem translate_mul (a b : W) (F : FlatSpace) :
    translate cs (a * b) F = translate cs a (translate cs b F) := by
  unfold translate
  rw [← Submodule.map_comp, HXPRINTBR.sg]
  rw [map_mul]
  rfl

private theorem translate_one (F : FlatSpace) : translate cs 1 F = F := by
  unfold translate HXPRINTBR.sg
  rw [map_one]
  exact Submodule.map_id _

private theorem mem_translate_iff (g : W) (z : V) (F : FlatSpace) :
    z ∈ translate cs g F ↔ σ g⁻¹ z ∈ F := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    change σ g⁻¹ (σ g v) ∈ F
    rw [HXPRINTBR.sg_inv_sg]
    exact hv
  · intro h
    exact ⟨_, h, HXPRINTBR.sg_sg_inv cs g z⟩

private theorem conj_fix_mem (g t : W) (z : V) :
    z ∈ fixSp cs (g*t*g⁻¹) ↔ σ g⁻¹ z ∈ fixSp cs t := by
  simp only [HXPRINTBR.mem_fix, HXPRINTBR.sg_mul]
  constructor
  · intro h
    simpa only [HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) h
  · intro h
    rw [h, HXPRINTBR.sg_sg_inv]

private theorem translate_flat (g : W) {F : FlatSpace} (hF : P2T1.IsFlat cs F) :
    P2T1.IsFlat cs (translate cs g F) := by
  obtain ⟨A, hA, hF⟩ := hF
  refine ⟨A.image (fun t => g*t*g⁻¹), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact HXPRINTBR.isRefl_conj cs g (hA t ht)
  · ext z
    rw [mem_translate_iff, hF]
    simp only [Submodule.mem_iInf]
    constructor
    · intro h u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact (conj_fix_mem cs g t z).2 (h t ht)
    · intro h t ht
      exact (conj_fix_mem cs g t z).1 (h _ (Finset.mem_image_of_mem _ ht))

private theorem cardN_sum (F : FlatSpace) :
    (P2T1.cardN cs F : ℚ) = ∑ g : W, if translate cs g F = F then (1 : ℚ) else 0 := by
  let H := Finset.univ.filter (fun g : W => translate cs g F = F)
  have he : {g : W | translate cs g F = F} = (H : Set W) := by ext g; simp [H]
  unfold P2T1.cardN
  change ((({g : W | translate cs g F = F}).ncard : ℤ) : ℚ) = _
  rw [he, Set.ncard_coe_finset]
  simp [H]

private theorem cardWX_sum (F : FlatSpace) :
    (P2T1.cardWX cs F : ℚ) = ∑ g : W, if ∀ x ∈ F, σ g x = x then (1 : ℚ) else 0 := by
  let H := Finset.univ.filter (fun g : W => ∀ x ∈ F, σ g x = x)
  have he : {g : W | ∀ x ∈ F, σ g x = x} = (H : Set W) := by ext g; simp [H]
  unfold P2T1.cardWX
  change ((({g : W | ∀ x ∈ F, σ g x = x}).ncard : ℤ) : ℚ) = _
  rw [he, Set.ncard_coe_finset]
  simp [H]

private theorem cardWX_translate (g : W) (F : FlatSpace) :
    (P2T1.cardWX cs (translate cs g F) : ℚ) = (P2T1.cardWX cs F : ℚ) := by
  have hconj (t : W) : (∀ x ∈ translate cs g F, σ (g*t*g⁻¹) x = x) ↔ ∀ z ∈ F, σ t z = z := by
    constructor
    · intro h z hz
      have eq := h (σ g z) (Submodule.mem_map_of_mem hz)
      simpa only [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg] using congrArg (σ g⁻¹) eq
    · rintro h _ ⟨z,hz,rfl⟩
      change σ (g*t*g⁻¹) (σ g z) = σ g z
      rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul, h z hz]
  rw [cardWX_sum, cardWX_sum]
  let f (t : W) : ℚ := if ∀ x ∈ translate cs g F, σ t x = x then 1 else 0
  calc
    _ = ∑ t : W, f ((MulAut.conj g) t) := ((MulAut.conj g).toEquiv.sum_comp f).symm
    _ = _ := by simp only [f, MulAut.conj_apply, hconj]

/-- Counting the group elements taking one subspace to another gives the setwise stabilizer
    whenever the two subspaces have the same type. -/
theorem transporter_count (A Z : FlatSpace) :
    (∑ g : W, if translate cs g A = Z then (1 : ℚ) else 0) =
      if P2L2.SameType cs Z A then (P2T1.cardN cs Z : ℚ) else 0 := by
  by_cases ht : P2L2.SameType cs Z A
  · rw [if_pos ht, cardN_sum]
    obtain ⟨b,rfl⟩ := ht
    let f (g : W) : ℚ := if translate cs g Z = Z then 1 else 0
    change (∑ g : W, if translate cs g (translate cs b Z) = Z then (1 : ℚ) else 0) = ∑ g, f g
    simp_rw [← translate_mul]
    exact Equiv.sum_comp (Equiv.mulRight b) f
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro g _
    apply if_neg
    intro e
    apply ht
    refine ⟨g⁻¹, ?_⟩
    change A = translate cs g⁻¹ Z
    rw [← e, ← translate_mul, inv_mul_cancel, translate_one]

end OrbitTransport

private theorem orbit_sum (A : Flat) (f : FlatSpace → ℚ) :
    (∑ Z : Flat, if P2L2.SameType cs Z.1 A.1 then stabilizerIndex cs Z.1 * f Z.1 else 0) =
      ∑ g : W, f (translate cs g A.1) / P2T1.cardWX cs A.1 := by
  classical
  have entry (Z : Flat) :
      (if P2L2.SameType cs Z.1 A.1 then stabilizerIndex cs Z.1 * f Z.1 else 0) =
        ∑ g : W, if translate cs g A.1 = Z.1 then f Z.1 / P2T1.cardWX cs A.1 else 0 := by
    calc _ = (∑ g : W, if translate cs g A.1 = Z.1 then (1:ℚ) else 0) *
            (f Z.1 / P2T1.cardWX cs A.1) := by
              rw [transporter_count]
              by_cases h : P2L2.SameType cs Z.1 A.1
              · obtain ⟨w, hw⟩ := h
                have eq : (P2T1.cardWX cs A.1 : ℚ) = P2T1.cardWX cs Z.1 := hw ▸ cardWX_translate cs w Z.1
                simp only [ite_eq_left (show P2L2.SameType cs Z.1 A.1 from ⟨w,hw⟩), stabilizerIndex, eq]
                ring
              · simp [h]
         _ = _ := by
           rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro g _
           by_cases h : translate cs g A.1 = Z.1 <;> simp [h]
  simp_rw [entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  let T : Flat := ⟨_, translate_flat cs g A.2⟩
  rw [Finset.sum_eq_single T]
  · simp [T]
  · intro Z _ hz
    exact if_neg (fun he => hz (Subtype.ext he.symm))
  · simp

private theorem weighted_lower (χ : F16.Bicolouring cs) (v : P2L2.NCt χ) (f : FlatSpace → ℚ) :
    (∑ Z : Flat, (lowerCount cs χ Z.1 v : ℚ) * stabilizerIndex cs Z.1 * f Z.1) =
      ∑ u : W, if absOrd cs u v.1 then
        ∑ g : W, f (translate cs g (fixSp cs u)) / P2T1.cardWX cs (fixSp cs u) else 0 := by
  classical
  let G (u : W) := ∑ g : W, f (translate cs g (fixSp cs u)) / P2T1.cardWX cs (fixSp cs u)
  let q (u : W) := if absOrd cs u v.1 then G u else 0
  calc _ = ∑ Z : Flat, ∑ u : P2L2.NCt χ, if absOrd cs u.1 v.1 then
             (if P2L2.SameType cs Z.1 (fixSp cs u.1) then stabilizerIndex cs Z.1 * f Z.1 else 0) else 0 := by
             apply Finset.sum_congr rfl; intro Z _
             rw [lowerCount, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
             apply Finset.sum_congr rfl; intro u _
             by_cases hu : absOrd cs u.1 v.1 <;> by_cases ht : P2L2.SameType cs Z.1 (fixSp cs u.1) <;> simp [hu, ht]
       _ = ∑ u : P2L2.NCt χ, q u.1 := by
         rw [Finset.sum_comm]
         apply Finset.sum_congr rfl; intro u _
         by_cases h : absOrd cs u.1 v.1
         · simp only [q, h, ite_true]
           exact orbit_sum cs ⟨_, isFlat_fixSp cs u.1⟩ f
         · simp [q, h]
       _ = _ := by
         rw [← Finset.sum_subtype (Finset.univ.filter (fun w : W => absOrd cs w (coxC χ))) (by simp) q,
           Finset.sum_filter]
         apply Finset.sum_congr rfl; intro u _
         by_cases h : absOrd cs u v.1
         · simp [q, h, absOrd_trans cs h v.2, G]
         · simp [q, h]

private noncomputable def intervalMark (v : W) (F : FlatSpace) : ℚ :=
  ∑ u : W, if absOrd cs u v then ∑ g : W, (if translate cs g (fixSp cs u) ≤ F then 1 else 0) /
    (P2T1.cardWX cs (fixSp cs u) : ℚ) else 0

private noncomputable def componentMoment (Y F : FlatSpace) : ℚ :=
  if Y ≤ F then componentWeight cs Y F (fun A => 1 + coxNumC cs A) else 0

/-- Applying the inverse incidence matrix recovers the one-step interval counts
from cumulative counts on the flats contained in the target. -/
theorem interval_counts_of_marks (χ : F16.Bicolouring cs) {μ : FlatSpace → FlatSpace → ℤ}
    (hμ : P2T1.IsMobius cs μ) (X : Flat) (v : P2L2.NCt χ)
    (marks : ∀ F : Flat, F.1 ≤ X.1 → intervalMark cs v.1 F.1 =
      ∑ g : W, componentMoment cs (translate cs g (fixSp cs v.1)) F.1 / P2T1.cardWX cs (fixSp cs v.1)) :
    (lowerCount cs χ X.1 v : ℚ) * stabilizerIndex cs X.1 =
      ∑ Y : Flat, if P2L2.SameType cs Y.1 (fixSp cs v.1)
        then stabilizerIndex cs Y.1 * flatStep cs μ Y X else 0 := by
  classical
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let U := flatMatrix (P2T1.IsFlat cs) (fun Y Z => (μ Z Y : ℚ))
  let H := flatMatrix (P2T1.IsFlat cs) (fun Y Z => componentWeight cs Y Z (fun A => 1 + coxNumC cs A))
  let L (Z : Flat) := (lowerCount cs χ Z.1 v : ℚ) * stabilizerIndex cs Z.1
  let A (Z : Flat) := if P2L2.SameType cs Z.1 (fixSp cs v.1) then stabilizerIndex cs Z.1 else 0
  have he : E * U = 1 := mobius_right_inverse (P2T1.IsFlat cs) hμ
  have lhs (F : Flat) : Matrix.vecMul L E F = intervalMark cs v.1 F.1 := by
    exact weighted_lower cs χ v (fun Y => if Y ≤ F.1 then 1 else 0)
  have rhs (F : Flat) : Matrix.vecMul A H F =
      ∑ g : W, componentMoment cs (translate cs g (fixSp cs v.1)) F.1 / P2T1.cardWX cs (fixSp cs v.1) := by
    rw [← orbit_sum cs ⟨_,isFlat_fixSp cs v.1⟩ (fun Y => componentMoment cs Y F.1)]
    unfold Matrix.vecMul dotProduct
    apply Finset.sum_congr rfl; intro Y _
    by_cases h : P2L2.SameType cs Y.1 (fixSp cs v.1) <;> simp [A, H, componentMoment, flatMatrix, h]
  have rows : Matrix.vecMul (Matrix.vecMul L E) U X = Matrix.vecMul (Matrix.vecMul A H) U X := by
    change (∑ F : Flat, Matrix.vecMul L E F * U F X) = ∑ F : Flat, Matrix.vecMul A H F * U F X
    apply Finset.sum_congr rfl
    intro F _
    by_cases hf : F.1 ≤ X.1
    · rw [lhs, rhs, marks F hf]
    · have hz : U F X = 0 := if_neg hf
      rw [hz, mul_zero, mul_zero]
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, he, Matrix.vecMul_one] at rows
  change L X = _
  rw [rows]
  change (∑ Y : Flat, A Y * flatStep cs μ Y X) = _
  apply Finset.sum_congr rfl; intro Y _
  by_cases h : P2L2.SameType cs Y.1 (fixSp cs v.1) <;> simp [A, h]

private theorem exists_flat_mobius : ∃ μ, P2T1.IsMobius cs μ := by
  classical
  let S : Set FlatSpace := {A | P2T1.IsFlat cs A}
  have finite : S.Finite := finite_flats cs
  let _ : Fintype S := finite.fintype
  let _ : LocallyFiniteOrder S := LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  let η (A B : Submodule ℝ (B →₀ ℝ)) := if hA : A ∈ S then if hB : B ∈ S then
    IncidenceAlgebra.mu ℤ (⟨B,hB⟩ : S) (⟨A,hA⟩ : S) else 0 else 0
  have value (a b : S) : η a.1 b.1 = IncidenceAlgebra.mu ℤ b a := by simp [η,a.property,b.property]
  refine ⟨η, fun A hA => (value ⟨A,hA⟩ ⟨A,hA⟩).trans (IncidenceAlgebra.mu_self _), ?_⟩
  intro P Q hP hQ _ hne
  let a : S := ⟨P,hP⟩
  let b : S := ⟨Q,hQ⟩
  let I := Finset.Icc b a
  have mem (Z : Submodule ℝ (B →₀ ℝ)) :
      P2T1.IsFlat cs Z ∧ Q ≤ Z ∧ Z ≤ P ↔ Z ∈ I.image Subtype.val := by
    constructor
    · rintro ⟨hZ,h1,h2⟩
      exact Finset.mem_image.mpr ⟨⟨Z,hZ⟩,Finset.mem_Icc.mpr ⟨h1,h2⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have hz' : b ≤ z ∧ z ≤ a := Finset.mem_Icc.mp (show z ∈ Finset.Icc b a from hz)
      exact ⟨z.property,hz'⟩
  rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => mem Z), Finset.sum_image Subtype.val_injective.injOn]
  change (∑ z ∈ Finset.Icc b a, η a.1 z.1) = 0
  simp only [value,IncidenceAlgebra.sum_Icc_mu_left, ite_eq_right (show b ≠ a from fun he => hne (congrArg Subtype.val he))]

/-- For a full bipartite endpoint the first count, summed over flats below F,
evaluates this group average at the order of the Coxeter element plus one. -/
theorem full_mark_of_first_count [DecidableEq B] [DecidableEq W] (χ : F16.Bicolouring cs)
    (firstCount : ∀ μ, P2T1.IsMobius cs μ → ∀ Z, P2T1.IsFlat cs Z →
      P2T1.Kpos cs χ Z 1 * P2T1.cardN cs Z =
        P2T1.chiX cs μ Z ((P2L2.hC χ : ℤ) + 1) * P2T1.cardWX cs Z)
    (F : FlatSpace) (hF : P2T1.IsFlat cs F) :
    intervalMark cs (coxC χ) F = (1 + (P2L2.hC χ : ℚ)) ^ Module.finrank ℝ F := by
  classical
  obtain ⟨μ,hμ⟩ := exists_flat_mobius cs
  let t : ℤ := (P2L2.hC χ : ℤ) + 1
  let E := flatMatrix (P2T1.IsFlat cs) (fun _ _ => 1)
  let U := flatMatrix (P2T1.IsFlat cs) (fun Y Z => (μ Z Y : ℚ))
  have hu : U * E = 1 := mul_eq_one_comm.mp (mobius_right_inverse (P2T1.IsFlat cs) hμ)
  have row := congrArg (fun q : Flat → ℚ => Matrix.vecMul q E (⟨F,hF⟩ : Flat)) (chi_as_row cs μ t)
  change Matrix.vecMul (fun Z : Flat => (P2T1.chiX cs μ Z.1 t : ℚ)) E ⟨F,hF⟩ =
    Matrix.vecMul (Matrix.vecMul (fun Z : Flat => (t : ℚ)^Module.finrank ℝ Z.1) U) E ⟨F,hF⟩ at row
  rw [Matrix.vecMul_vecMul, hu, Matrix.vecMul_one] at row
  have cast_t : (t : ℚ) = 1 + (P2L2.hC χ : ℚ) := by simp [t, add_comm]
  rw [← cast_t, ← row]
  change intervalMark cs (ncTop cs χ).1 F = _
  rw [← show (∑ Z : Flat, (lowerCount cs χ Z.1 (ncTop cs χ) : ℚ) * stabilizerIndex cs Z.1 *
      (if Z.1 ≤ F then 1 else 0)) = intervalMark cs (ncTop cs χ).1 F from
    weighted_lower cs χ (ncTop cs χ) (fun Y => if Y ≤ F then 1 else 0)]
  change _ = ∑ Z : Flat, (P2T1.chiX cs μ Z.1 t : ℚ) * (if Z.1 ≤ F then 1 else 0)
  apply Finset.sum_congr rfl
  intro Z _
  rw [lowerCount_top, normalize_count cs Z.1 (firstCount μ hμ Z.1 Z.2)]

private theorem double_mark (v : W) (F : FlatSpace) : intervalMark cs v F = ∑ u : W, ∑ p : W,
    if absOrd cs u v ∧ translate cs p (fixSp cs u) ≤ F then (1:ℚ) / P2T1.cardWX cs (fixSp cs u) else 0 := by
  classical
  unfold intervalMark
  apply Finset.sum_congr rfl; intro u _
  by_cases h : absOrd cs u v
  · simp only [h, true_and, ite_true]
    apply Finset.sum_congr rfl; intro p _
    split <;> simp
  · simp [h]

private theorem conjugate_fix (a u : W) :
    translate cs a (fixSp cs u) = fixSp cs (a*u*a⁻¹) := by
  ext z
  exact (mem_translate_iff cs a z _).trans (conj_fix_mem cs a u z).symm

private theorem transport_parameters
    {B' W' : Type} [Fintype B'] [Group W'] [Fintype W'] {M' : CoxeterMatrix B'}
    (small : CoxeterSystem M' W') (φ : W' → W) (hφ : Function.Injective φ)
    (lift : Submodule ℝ (B' →₀ ℝ) → FlatSpace) (d : ℕ)
    (size : Fintype.card B = Fintype.card B' + d)
    (rank : ∀ A, Module.finrank ℝ (lift A) = Module.finrank ℝ A + d)
    (inter : ∀ A, interH cs (φ '' A) = lift (interH small A))
    (F : FlatSpace) (Z : Submodule ℝ (B' →₀ ℝ))
    (pc : ∀ A, PC cs (φ '' A) F = lift (PC small A Z)) (C : Set W') :
    coxNumC cs (φ '' C) = coxNumC small C ∧ dimXC cs (φ '' C) F = dimXC small C Z := by
  have er : rankC cs (φ '' C) = rankC small C := by
    rw [rankC, rankC, inter, rank, size, Nat.add_sub_add_right]
  constructor
  · rw [coxNumC, coxNumC, er, Set.ncard_image_of_injective _ hφ]
  · rw [dimXC, dimXC, er, pc, rank, size, Nat.add_sub_add_right]

set_option maxHeartbeats 2000000 in
theorem product_mark [DecidableEq B] [DecidableEq W] (χ : F16.Bicolouring cs)
    (factorMark : ∀ {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
      {M' : CoxeterMatrix B'} (small : CoxeterSystem M' W') (χ' : F16.Bicolouring small),
      F26.IsIrreducible M' → Fintype.card B' ≤ Fintype.card B →
      ∀ Z, P2T1.IsFlat small Z → intervalMark small (coxC χ') Z =
        (1 + (P2L2.hC χ' : ℚ)) ^ Module.finrank ℝ Z)
    (X : FlatSpace) (hX : P2T1.IsFlat cs X) :
    intervalMark cs (coxC χ) X = componentMoment cs ⊥ X := by
  classical
  obtain ⟨P, blocks, bij, _, _⟩ := HXRF.U04Aux.component_presentation cs χ
  let _ (j : Fin P.r) : Fintype (P.Q j).B := (P.Q j).instFintype
  let _ (j : Fin P.r) : DecidableEq (P.Q j).B := (P.Q j).instDecEq
  let _ (j : Fin P.r) : Group (P.Q j).G := (P.Q j).instGroup
  let _ (j : Fin P.r) : Finite (P.Q j).G := (P.Q j).instFinite
  let _ (j : Fin P.r) : Fintype (P.Q j).G := Fintype.ofFinite _
  let E (j : Fin P.r) := Finsupp.lmapDomain ℝ ℝ (P.e j)
  let q (j : Fin P.r) := Finsupp.lcomapDomain (R := ℝ) (M := ℝ) (P.e j) (blocks.e_inj j)
  have qE (j) (y : (P.Q j).B →₀ ℝ) : q j (E j y) = y :=
    Finsupp.leftInverse_lcomapDomain_mapDomain (R := ℝ) _ (blocks.e_inj j) y
  have qOther (j k : Fin P.r) (hne : j ≠ k) (y : (P.Q k).B →₀ ℝ) : q j (E k y) = 0 := by
    ext b
    apply Finsupp.mapDomain_of_notMem_range
    exact fun ⟨a,ha⟩ => blocks.e_ne hne b a ha.symm
  have projExt (x y : B →₀ ℝ) (h : ∀ j, q j x = q j y) : x = y := by
    ext a
    obtain ⟨j,b,rfl⟩ := blocks.cov a
    exact congrArg (fun t : (P.Q j).B →₀ ℝ => t b) (h j)
  have qSum (ys : ∀ j, (P.Q j).B →₀ ℝ) (j) : q j (∑ k, E k (ys k)) = ys j := by
    rw [map_sum, Finset.sum_eq_single j (fun k _ hk => qOther j k (Ne.symm hk) _)
      (fun h => (h (Finset.mem_univ j)).elim), qE]
  have decomp (x : B →₀ ℝ) : ∑ j, E j (q j x) = x := projExt _ x (fun j => qSum (fun k => q k x) j)
  let σ := HXPRINTBR.sg cs
  let rep (j : Fin P.r) := HXPRINTBR.sg (P.Q j).cs
  have coefficients (w : W) (g : ∀ j, (P.Q j).G) (hw : ∀ j y, σ w (E j y) = E j (rep j (g j) y))
      (j) (x : B →₀ ℝ) : q j (σ w x) = rep j (g j) (q j x) := by
    have he : σ w x = ∑ k, E k (rep k (g k) (q k x)) := by
      calc
        _ = σ w (∑ k, E k (q k x)) := congrArg (σ w) (decomp x).symm
        _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun k _ => hw k _)
    rw [he, qSum]
  have pAction (g : ∀ j, (P.Q j).G) := coefficients (F18.pelt P g) g
    (fun j y => F49.ProdApiAuxBlock.pelt_act blocks g j y)
  have cAction := coefficients (PRINTBR.coxC χ) (fun j => PRINTBR.coxC (P.Q j).chi)
    (fun j y => F49.ProdApiAuxBlock.cprod_block blocks j y)
  have pmul (g h : ∀ j, (P.Q j).G) : F18.pelt P (g*h) = F18.pelt P g * F18.pelt P h := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply projExt
    intro j
    change q j (σ (F18.pelt P (g*h)) x) = _
    rw [pAction, HXPRINTBR.sg_mul]
    change rep j ((g*h) j) (q j x) = q j (σ (F18.pelt P g) (σ (F18.pelt P h) x))
    rw [pAction, pAction]
    exact HXPRINTBR.sg_mul (P.Q j).cs _ _ _
  let groupMap : (∀ j, (P.Q j).G) ≃* W := ⟨Equiv.ofBijective (F18.pelt P) bij, pmul⟩
  let atom (j : Fin P.r) (a : (P.Q j).G) : ∀ k, (P.Q k).G := Pi.mulSingle j a
  have atSelf (j) (a : (P.Q j).G) : atom j a j = a := by simp [atom, Pi.mulSingle]
  have atOther (j k) (ne : k ≠ j) (a : (P.Q j).G) : atom j a k = 1 := by simp [atom, Pi.mulSingle, ne]
  have atomEq (j) (a : (P.Q j).G) : groupMap (atom j a) = P.iota j a := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    apply projExt
    intro k
    change q k (σ (F18.pelt P (atom j a)) x) = _
    rw [pAction]
    apply Eq.symm
    apply coefficients
    intro l y
    by_cases hl : l = j
    · subst l
      rw [atSelf]
      exact F49.ProdApiAuxBlock.act_block blocks j a y
    · rw [atOther _ _ hl, show rep l 1 y = y from HXPRINTBR.sg_one _ _]
      exact F49.ProdApiAuxBlock.act_other blocks (Ne.symm hl) a y
  have iInj (j) : Function.Injective (P.iota j) := by
    intro a b he
    rw [← atomEq, ← atomEq] at he
    exact ((atSelf j a).symm.trans (congrFun (groupMap.injective he) j)).trans (atSelf j b)
  have reflectBlock (t : W) (ht : cs.IsReflection t) : ∃ j a, (P.Q j).cs.IsReflection a ∧ P.iota j a = t := by
    obtain ⟨w,b,rfl⟩ := ht
    obtain ⟨j,d,rfl⟩ := blocks.cov b
    let g := groupMap.symm w
    let s := (P.Q j).cs.simple d
    refine ⟨j, g j * s * (g j)⁻¹, ((P.Q j).cs.isReflection_simple d).conj _, ?_⟩
    have he : atom j (g j * s * (g j)⁻¹) = g * atom j s * g⁻¹ := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Pi.mul_apply, Pi.inv_apply, atSelf]
      · simp only [Pi.mul_apply, Pi.inv_apply, atOther _ _ hk, mul_one, mul_inv_cancel]
    rw [← atomEq, he, map_mul, map_mul, map_inv, atomEq, blocks.gen, show groupMap g = w from groupMap.apply_symm_apply _]
  have liftFix (j) (a : (P.Q j).G) (x : B →₀ ℝ) :
      x ∈ PRINTBR.fixSp cs (P.iota j a) ↔ q j x ∈ PRINTBR.fixSp (P.Q j).cs a := by
    rw [HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, ← atomEq]
    have each (k) : q k (σ (groupMap (atom j a)) x) = rep k (atom j a k) (q k x) := pAction (atom j a) k x
    constructor
    · intro h
      have hh := each j
      rw [show σ (groupMap (atom j a)) x = x from h, atSelf] at hh
      exact hh.symm
    · intro h
      apply projExt
      intro k
      rw [each]
      by_cases hk : k = j
      · subst k
        rw [atSelf]
        exact h
      · rw [atOther _ _ hk]
        exact HXPRINTBR.sg_one _ _
  let Z (j : Fin P.r) := X.comap (E j)
  have splitX (x : B →₀ ℝ) : x ∈ X ↔ ∀ j, q j x ∈ Z j := by
    constructor
    · obtain ⟨S,hS,hs⟩ := hX
      intro hx j
      change E j (q j x) ∈ X
      rw [hs] at hx ⊢
      simp only [Submodule.mem_iInf] at hx ⊢
      intro t ht
      obtain ⟨k,a,_,rfl⟩ := reflectBlock _ (hS t ht)
      rw [liftFix]
      by_cases he : k = j
      · subst k
        rw [qE]
        exact (liftFix j a x).mp (hx _ ht)
      · rw [qOther _ _ he]
        exact Submodule.zero_mem _
    · intro h
      exact decomp x ▸ X.sum_mem (fun j _ => h j)
  have flatZ (j : Fin P.r) : P2T1.IsFlat (P.Q j).cs (Z j) := by
    let D := Finset.univ.filter (fun a : (P.Q j).G => (P.Q j).cs.IsReflection a ∧ Z j ≤ PRINTBR.fixSp (P.Q j).cs a)
    refine ⟨D, fun a ha => (Finset.mem_filter.mp ha).2.1, le_antisymm ?_ ?_⟩
    · exact le_iInf fun a => le_iInf fun ha => (Finset.mem_filter.mp ha).2.2
    · intro y hy
      obtain ⟨S, hS, hs⟩ := hX
      change E j y ∈ X
      rw [hs]
      simp only [Submodule.mem_iInf] at hy ⊢
      intro t ht
      obtain ⟨k,a,ha,rfl⟩ := reflectBlock _ (hS _ ht)
      rw [liftFix]
      by_cases he : k = j
      · subst k
        rw [qE]
        apply hy a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, ?_⟩)
        intro z hz
        have hx : E j z ∈ X := hz
        rw [hs] at hx
        simp only [Submodule.mem_iInf] at hx
        simpa only [qE] using (liftFix j a (E j z)).mp (hx _ ht)
      · rw [qOther _ _ he]
        exact Submodule.zero_mem _
  have testBlock (A : ∀ j, Submodule ℝ ((P.Q j).B →₀ ℝ)) (j) (y : (P.Q j).B →₀ ℝ) :
      (∀ k, q k (E j y) ∈ A k) ↔ y ∈ A j := by
    refine ⟨fun h => qE j y ▸ h j, fun h k => ?_⟩
    by_cases hk : k = j
    · subst k
      rw [qE]
      exact h
    · rw [qOther _ _ hk]
      exact Submodule.zero_mem _
  have countPi {A : Type} {D : Fin P.r → Type} (S : Set A) (T : ∀ j, Set (D j)) (f : (∀ j, D j) → A)
      (into : ∀ g, (∀ j, g j ∈ T j) → f g ∈ S)
      (inj : ∀ g h, (∀ j, g j ∈ T j) → (∀ j, h j ∈ T j) → f g = f h → g = h)
      (onto : ∀ x ∈ S, ∃ g, (∀ j, g j ∈ T j) ∧ f g = x) :
      S.ncard = ∏ j, (T j).ncard := by as_aux_lemma =>
    let m (g : ∀ j, T j) : S := ⟨f (fun j => (g j).1), into _ (fun j => (g j).2)⟩
    have hi : Function.Injective m := by
      intro g h eq
      have he := inj _ _ (fun j => (g j).2) (fun j => (h j).2) (congrArg Subtype.val eq)
      exact funext (fun j => Subtype.ext (congrFun he j))
    have ho : Function.Surjective m := by
      rintro ⟨x,hx⟩
      obtain ⟨g,hg,he⟩ := onto x hx
      exact ⟨fun j => ⟨g j,hg j⟩, Subtype.ext he⟩
    exact (Nat.card_congr (Equiv.ofBijective m ⟨hi,ho⟩).symm).trans Nat.card_pi
  have groupCount (S : Set W) (T : ∀ j, Set (P.Q j).G)
      (eq : ∀ g : ∀ j, (P.Q j).G, groupMap g ∈ S ↔ ∀ j, g j ∈ T j) :
      S.ncard = ∏ j, (T j).ncard := by
    apply countPi S T groupMap (fun g => (eq g).mpr) (fun _ _ _ _ e => groupMap.injective e)
    intro w hw
    exact ⟨groupMap.symm w, (eq _).mp (by simpa only [groupMap.apply_symm_apply] using hw), groupMap.apply_symm_apply _⟩
  let c (j : Fin P.r) := coxC (P.Q j).chi
  have gc : groupMap c = coxC χ := by
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext; intro x
    exact projExt _ _ fun j => (pAction c j x).trans (cAction j x).symm
  have fs (u : ∀ j, (P.Q j).G) (x : B →₀ ℝ) : x ∈ fixSp cs (groupMap u) ↔
      ∀ j, q j x ∈ fixSp (P.Q j).cs (u j) := by
    simp only [HXPRINTBR.mem_fix]
    refine ⟨fun h j => (pAction u j x).symm.trans (congrArg (q j) h), ?_⟩
    exact fun h => projExt _ _ fun j => (pAction u j x).trans (h j)
  have rankFix (u : ∀ j, (P.Q j).G) : Module.finrank ℝ (fixSp cs (groupMap u)) =
      ∑ j, Module.finrank ℝ (fixSp (P.Q j).cs (u j)) := by as_aux_lemma =>
    let T : fixSp cs (groupMap u) →ₗ[ℝ] (∀ j, fixSp (P.Q j).cs (u j)) :=
      { toFun := fun x j => ⟨q j x.1, (fs u x.1).mp x.2 j⟩
        map_add' := fun x y => funext fun j => Subtype.ext (map_add (q j) x.1 y.1)
        map_smul' := fun r x => funext fun j => Subtype.ext (map_smul (q j) r x.1) }
    have hi : Function.Injective T := fun x y e => Subtype.ext (projExt _ _ fun j =>
      congrArg Subtype.val (congrFun e j))
    have ho : Function.Surjective T := by
      intro y
      let x := ∑ j, E j (y j).1
      have hq (j) : q j x = (y j).1 := qSum (fun j => (y j).1) j
      exact ⟨⟨x, (fs u x).mpr (fun j => hq j ▸ (y j).2)⟩, funext fun j => Subtype.ext (hq j)⟩
    letI (j : Fin P.r) : Module.Free ℝ (fixSp (P.Q j).cs (u j)) := by
      exact Module.Free.of_divisionRing ℝ ↥(fixSp (P.Q j).cs (u j))
    letI (j : Fin P.r) : Module.Finite ℝ (fixSp (P.Q j).cs (u j)) := inferInstance
    exact (LinearEquiv.ofBijective T ⟨hi,ho⟩).finrank_eq.trans (Module.finrank_pi_fintype ℝ)
  have dimB : Fintype.card B = ∑ j, Fintype.card (P.Q j).B := by
    let i (k : Σ j, (P.Q j).B) := P.e k.1 k.2
    have hi : Function.Injective i := by
      rintro ⟨j,a⟩ ⟨k,b⟩ e
      by_cases h : j=k
      · subst k; obtain rfl := blocks.e_inj j e; rfl
      · exact (blocks.e_ne h a b e).elim
    have ho : Function.Surjective i := fun x => by
      obtain ⟨j,b,he⟩ := blocks.cov x
      exact ⟨⟨j,b⟩,he⟩
    exact (Fintype.card_congr (Equiv.ofBijective i ⟨hi,ho⟩)).symm.trans Fintype.card_sigma
  have len (u : ∀ j, (P.Q j).G) : reflLen cs (groupMap u) =
      ∑ j, reflLen (P.Q j).cs (u j) := by
    have each (j) : reflLen (P.Q j).cs (u j) + Module.finrank ℝ (fixSp (P.Q j).cs (u j)) =
        Fintype.card (P.Q j).B := F9.carter_reflLength_add_finrank_ker _ _
    have e : reflLen cs (groupMap u) + Module.finrank ℝ (fixSp cs (groupMap u)) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker _ _
    rw [rankFix, dimB, ← funext each, Finset.sum_add_distrib] at e
    omega
  have ord (u : ∀ j, (P.Q j).G) : absOrd cs (groupMap u) (coxC χ) ↔
      ∀ j, absOrd (P.Q j).cs (u j) (c j) := by
    rw [← gc]
    simp only [absOrd, ← map_inv, ← map_mul, len, ← Finset.sum_add_distrib, Pi.mul_apply, Pi.inv_apply]
    constructor
    · intro h j
      have le (k) : reflLen (P.Q k).cs (c k) ≤ reflLen (P.Q k).cs (u k) + reflLen (P.Q k).cs ((u k)⁻¹ * c k) := by
        simpa only [mul_inv_cancel_left] using length_mul_le (P.Q k).cs (u k) ((u k)⁻¹ * c k)
      by_contra ne
      exact (ne_of_lt (Finset.sum_lt_sum (fun k _ => le k) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (le j) (Ne.symm ne)⟩)) h.symm
    · intro h; exact Finset.sum_congr rfl fun j _ => h j
  have wx (u : ∀ j, (P.Q j).G) : (P2T1.cardWX cs (fixSp cs (groupMap u)) : ℚ) =
      ∏ j, (P2T1.cardWX (P.Q j).cs (fixSp (P.Q j).cs (u j)) : ℚ) := by as_aux_lemma =>
    have e := groupCount {a | ∀ x ∈ fixSp cs (groupMap u), σ a x = x}
        (fun j => {a | ∀ y ∈ fixSp (P.Q j).cs (u j), rep j a y = y}) (fun g => by
      constructor
      · intro h j y hy
        have hx := (fs u (E j y)).mpr ((testBlock _ j y).mpr hy)
        have eq := (pAction g j (E j y)).symm.trans (congrArg (q j) (h _ hx))
        simpa only [qE] using eq
      · intro h x hx
        exact projExt _ _ fun j => (pAction g j x).trans (h j _ ((fs u x).mp hx j)))
    unfold P2T1.cardWX
    exact_mod_cast e
  have inc (u g : ∀ j, (P.Q j).G) : translate cs (groupMap g) (fixSp cs (groupMap u)) ≤ X ↔
      ∀ j, translate (P.Q j).cs (g j) (fixSp (P.Q j).cs (u j)) ≤ Z j := by
    simp only [conjugate_fix, ← map_mul, ← map_inv]
    constructor
    · intro h j y hy
      have he := (fs (g*u*g⁻¹) (E j y)).mpr ((testBlock _ j y).mpr hy)
      simpa only [qE] using (splitX _).mp (h he) j
    · intro h x hx
      exact (splitX x).mpr (fun j => h j ((fs _ x).mp hx j))
  let f (j : Fin P.r) (u g : (P.Q j).G) : ℚ :=
    if absOrd (P.Q j).cs u (c j) ∧ translate (P.Q j).cs g (fixSp (P.Q j).cs u) ≤ Z j
    then 1 / (P2T1.cardWX (P.Q j).cs (fixSp (P.Q j).cs u) : ℚ) else 0
  have term (u g : ∀ j, (P.Q j).G) :
      (if absOrd cs (groupMap u) (coxC χ) ∧ translate cs (groupMap g) (fixSp cs (groupMap u)) ≤ X
        then (1:ℚ) / P2T1.cardWX cs (fixSp cs (groupMap u)) else 0) = ∏ j, f j (u j) (g j) := by
    rw [ord, inc, wx]
    simp only [f, Finset.prod_ite_zero, Finset.mem_univ, true_implies, forall_and, Finset.prod_div_distrib,
      Finset.prod_const_one]
    split_ifs <;> rfl
  have kin : intervalMark cs (coxC χ) X = ∏ j, intervalMark (P.Q j).cs (c j) (Z j) := by
    rw [double_mark]
    calc _ = ∑ u : ∀ j, (P.Q j).G, ∑ g : ∀ j, (P.Q j).G, ∏ j, f j (u j) (g j) := by
               rw [← groupMap.toEquiv.sum_comp]
               apply Finset.sum_congr rfl; intro u _
               rw [← groupMap.toEquiv.sum_comp]
               exact Finset.sum_congr rfl fun g _ => term u g
         _ = ∑ u : ∀ j, (P.Q j).G, ∏ j, ∑ g, f j (u j) g := by
               exact Finset.sum_congr rfl fun u _ => (Fintype.prod_sum (fun j => f j (u j))).symm
         _ = ∏ j, ∑ u, ∑ g, f j u g := (Fintype.prod_sum (fun j u => ∑ g, f j u g)).symm
         _ = _ := Finset.prod_congr rfl (fun j _ => (double_mark (P.Q j).cs (c j) (Z j)).symm)
  let D (j : Fin P.r) := reflsOf (P.Q j).cs (⊥ : Submodule ℝ ((P.Q j).B →₀ ℝ))
  let C (j : Fin P.r) := P.iota j '' D j
  have mapsRefl (j) (a : (P.Q j).G) (ha : a ∈ D j) : P.iota j a ∈ reflsOf cs ⊥ := by
    obtain ⟨w,b,rfl⟩ := ha.1
    rw [map_mul, map_mul, map_inv, blocks.gen]
    exact ⟨(cs.isReflection_simple _).conj _, bot_le⟩
  have cross (j k : Fin P.r) (ne : j ≠ k) (a : (P.Q j).G) (b : (P.Q k).G) :
      P.iota j a * P.iota k b = P.iota k b * P.iota j a := by
    rw [← atomEq, ← atomEq, ← map_mul, ← map_mul]
    apply congrArg groupMap
    funext l
    by_cases e : l = j
    · subst l
      simp only [Pi.mul_apply, atOther _ _ ne, one_mul, mul_one]
    · simp only [Pi.mul_apply, atOther _ _ e, one_mul, mul_one]
  have chainMem (j) {x y : W} (e : Relation.EqvGen (linked cs ⊥) x y) : x ∈ C j ↔ y ∈ C j := by
    have step {s t} (h : linked cs ⊥ s t) (hs : s ∈ C j) : t ∈ C j := by
      obtain ⟨a,ha,rfl⟩ := hs
      obtain ⟨k,b,hb,rfl⟩ := reflectBlock t h.2.1.1
      by_cases ne : j = k
      · subst k
        exact ⟨b,⟨hb,bot_le⟩,rfl⟩
      · exact (h.2.2 (cross j k ne a b)).elim
    induction e with
    | rel x y h => exact ⟨step h, step ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have classEq (j) (a : (P.Q j).G) (ha : a ∈ D j) :
      C j = {t | t ∈ reflsOf cs ⊥ ∧ Relation.EqvGen (linked cs ⊥) (P.iota j a) t} := by
    let s := (P.Q j).cs
    obtain ⟨u,_,hu⟩ := (isComp_bot_iff s (P.Q j).irr _).mpr rfl
    have conn (b : (P.Q j).G) (hb : b ∈ D j) : Relation.EqvGen (linked s ⊥) u b :=
      (show b ∈ {c | c ∈ reflsOf s ⊥ ∧ Relation.EqvGen (linked s ⊥) u c} from hu ▸ hb).2
    have transConn {p q : (P.Q j).G} (e : Relation.EqvGen (linked s ⊥) p q) :
        Relation.EqvGen (linked cs ⊥) (P.iota j p) (P.iota j q) := by
      induction e with
      | rel x y h =>
        refine .rel _ _ ⟨mapsRefl _ _ h.1,mapsRefl _ _ h.2.1,?_⟩
        rw [← map_mul, ← map_mul]
        exact (iInj j).ne h.2.2
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik
    ext t
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨mapsRefl _ _ hb, transConn (.trans _ _ _ (.symm _ _ (conn a ha)) (conn b hb))⟩
    · intro h
      exact (chainMem _ h.2).mp ⟨a,ha,rfl⟩
  have representative (j : Fin P.r) : ∃ b : (P.Q j).B, (P.Q j).cs.simple b ∈ D j :=
    ⟨(P.Q j).irr.1.some, (P.Q j).cs.isReflection_simple _, bot_le⟩
  have component (j) : IsComp cs ⊥ (C j) := by
    obtain ⟨b,hb⟩ := representative j
    exact ⟨_, mapsRefl j _ hb, classEq j _ hb⟩
  have allComp (S : Set W) : IsComp cs ⊥ S ↔ S ∈ Finset.univ.image C := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨j,a,ha,rfl⟩ := reflectBlock t ht.1
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,classEq j a ⟨ha,bot_le⟩⟩
    · intro h
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact component j
  have injC : Function.Injective C := by
    intro j k eq
    by_contra ne
    obtain ⟨b,hb⟩ := representative j
    obtain ⟨a,_,ea⟩ := (show P.iota j ((P.Q j).cs.simple b) ∈ C k from eq ▸ ⟨_,hb,rfl⟩)
    rw [← atomEq, ← atomEq] at ea
    have ec := congrFun (groupMap.injective ea) j
    rw [atOther _ _ ne, atSelf] at ec
    have el := congrArg (P.Q j).cs.length ec
    simp only [CoxeterSystem.length_one,CoxeterSystem.length_simple] at el
    exact Nat.zero_ne_one el
  let lift (j : Fin P.r) (A : Submodule ℝ ((P.Q j).B →₀ ℝ)) := A.comap (q j)
  have factor (j : Fin P.r) : coxNumC cs (C j) = (P2L2.hC (P.Q j).chi : ℚ) ∧
      dimXC cs (C j) X = Module.finrank ℝ (Z j) := by as_aux_lemma =>
    have surj : Function.Surjective (q j) := fun y => ⟨E j y,qE j y⟩
    let d := Module.finrank ℝ (LinearMap.ker (q j))
    have size : Fintype.card B = Fintype.card (P.Q j).B + d := by
      have h := (q j).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_finsupp_self, Module.finrank_finsupp_self] at h
      exact h.symm
    have rank (A) : Module.finrank ℝ (lift j A) = Module.finrank ℝ A + d := by
      let p := lift j A
      let f := (q j).domRestrict p
      have hr : LinearMap.range f = A := (LinearMap.range_domRestrict p (q j)).trans (Submodule.map_comap_eq_of_surjective surj A)
      have hk : (LinearMap.ker f).map p.subtype = LinearMap.ker (q j) := by
        rw [show LinearMap.ker f = (LinearMap.ker (q j)).comap p.subtype from rfl,
          Submodule.map_comap_subtype, inf_of_le_right (LinearMap.ker_le_comap _)]
      have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥p) (V₂ := (P.Q j).B →₀ ℝ) f
      rw [hr, ← Submodule.finrank_map_subtype_eq p (LinearMap.ker f), hk] at h
      exact h.symm
    have inter (S : Set (P.Q j).G) : interH cs (P.iota j '' S) = lift j (interH (P.Q j).cs S) := by
      ext x
      change x ∈ interH cs (P.iota j '' S) ↔ q j x ∈ interH (P.Q j).cs S
      simp only [interH, Submodule.mem_iInf, Set.forall_mem_image, liftFix]
    have fixed (a : (P.Q j).G) : X ≤ PRINTBR.fixSp cs (P.iota j a) ↔ Z j ≤ PRINTBR.fixSp (P.Q j).cs a := by
      refine ⟨fun h y hy => ?_, fun h x hx => (liftFix _ _ _).mpr (h ((splitX x).mp hx j))⟩
      simpa only [qE] using (liftFix j a (E j y)).mp (h hy)
    have pc (S : Set (P.Q j).G) : PC cs (P.iota j '' S) X = lift j (PC (P.Q j).cs S (Z j)) := by
      have hs : {t | t ∈ P.iota j '' S ∧ X ≤ PRINTBR.fixSp cs t} =
          P.iota j '' {a | a ∈ S ∧ Z j ≤ PRINTBR.fixSp (P.Q j).cs a} := by
        ext t
        exact ⟨fun ⟨⟨a,ha,he⟩,ht⟩ => ⟨a,⟨ha,(fixed a).mp (he.symm ▸ ht)⟩,he⟩,
          fun ⟨a,⟨ha,hf⟩,he⟩ => ⟨⟨a,ha,he⟩,he ▸ (fixed a).mpr hf⟩⟩
      rw [PC, hs, inter, PC]
    obtain ⟨hn,hd⟩ := transport_parameters cs (P.Q j).cs (P.iota j) (iInj j) (lift j) d size rank inter X (Z j) pc (D j)
    exact ⟨hn.trans (coxNumC_all_reflections _ (P.Q j).irr (P.Q j).chi),
      hd.trans (dimXC_all_reflections _ (P.Q j).chi (flatZ j))⟩
  rw [kin]
  unfold componentMoment
  rw [if_pos bot_le]
  unfold componentWeight
  rw [finprod_cond_eq_prod_of_cond_iff _ (fun {S} _ => allComp S), Finset.prod_image injC.injOn]
  apply Finset.prod_congr rfl
  intro j _
  change intervalMark (P.Q j).cs (c j) (Z j) = (1 + coxNumC cs (C j)) ^ dimXC cs (C j) X
  rw [(factor j).1, (factor j).2]
  exact factorMark (P.Q j).cs (P.Q j).chi (P.Q j).irr
    (Fintype.card_le_of_injective _ (blocks.e_inj j)) _ (flatZ j)

private theorem sum_over_embedding {A D : Type} [Fintype A] [Fintype D] (φ : A → D)
    (hφ : Function.Injective φ) (f : D → ℚ) (outside : ∀ b ∉ Set.range φ, f b = 0) :
    ∑ b, f b = ∑ a, f (φ a) := by
  classical
  calc _ = ∑ b ∈ Finset.univ.image φ, f b := by
             symm; apply Finset.sum_subset (Finset.subset_univ _)
             intro b _ hb
             apply outside b
             rintro ⟨a,rfl⟩
             exact hb (Finset.mem_image_of_mem φ (Finset.mem_univ a))
       _ = _ := Finset.sum_image hφ.injOn

private theorem pointwise_sum (F : FlatSpace) :
    (P2T1.cardWX cs F : ℚ) = ∑ g : W, if F ≤ fixSp cs g then 1 else 0 := by
  rw [cardWX_sum]
  apply Finset.sum_congr rfl; intro g _
  have he : (∀ x ∈ F, HXPRINTBR.sg cs g x = x) ↔ F ≤ fixSp cs g :=
    ⟨fun h _ hx => HXPRINTBR.mem_fix.mpr (h _ hx), fun h _ hx => HXPRINTBR.mem_fix.mp (h hx)⟩
  simp only [he]

private theorem weight_under_embedding
    {K H : Type} [Fintype K] [Group H] [Fintype H] {D : CoxeterMatrix K}
    (small : CoxeterSystem D H) (φ : H →* W) (hφ : Function.Injective φ)
    (base X : FlatSpace) (Z : Submodule ℝ (K →₀ ℝ))
    (img : ∀ t, t ∈ reflsOf cs base ↔ ∃ a : H, small.IsReflection a ∧ φ a = t)
    (factor : ∀ C : Set H, coxNumC cs (φ '' C) = coxNumC small C ∧
      dimXC cs (φ '' C) X = dimXC small C Z) :
    componentWeight cs base X (fun C => 1 + coxNumC cs C) =
      componentWeight small ⊥ Z (fun C => 1 + coxNumC small C) := by
  classical
  let imageC (C : Set H) := φ '' C
  have imgInj : Function.Injective imageC := Set.image_injective.mpr hφ
  have reflMap (a : H) : a ∈ reflsOf small ⊥ ↔ φ a ∈ reflsOf cs base := by
    rw [img]
    exact ⟨fun h => ⟨a, h.1, rfl⟩, fun ⟨b,hb,he⟩ => ⟨hφ he ▸ hb, bot_le⟩⟩
  have linkedMap (a b : H) : linked small ⊥ a b ↔ linked cs base (φ a) (φ b) := by
    simp only [linked, ← reflMap, ← map_mul, hφ.ne_iff]
  have classMap (a b : H) : Relation.EqvGen (linked small ⊥) a b ↔
      Relation.EqvGen (linked cs base) (φ a) (φ b) := by as_aux_lemma =>
    constructor
    · intro h
      induction h with
      | rel _ _ hh => exact .rel _ _ ((linkedMap _ _).mp hh)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ij => exact .trans _ _ _ ih ij
    · have pull {x y : W} (h : Relation.EqvGen (linked cs base) x y) :
          (x ∈ Set.range φ ↔ y ∈ Set.range φ) ∧
          ∀ a b : H, φ a = x → φ b = y → Relation.EqvGen (linked small ⊥) a b := by
        induction h with
        | rel x y hh =>
          obtain ⟨p,_,hp⟩ := (img x).mp hh.1
          obtain ⟨q,_,hq⟩ := (img y).mp hh.2.1
          exact ⟨⟨fun _ => ⟨q,hq⟩, fun _ => ⟨p,hp⟩⟩,
            fun a b ha hb => .rel _ _ ((linkedMap _ _).mpr (ha.symm ▸ hb.symm ▸ hh))⟩
        | refl x => exact ⟨Iff.rfl, fun a b ha hb => hφ (ha.trans hb.symm) ▸ Relation.EqvGen.refl _⟩
        | symm _ _ _ ih => exact ⟨ih.1.symm, fun a b ha hb => .symm _ _ (ih.2 b a hb ha)⟩
        | trans _ y _ _ _ ih ij =>
          refine ⟨ih.1.trans ij.1, fun a b ha hb => ?_⟩
          obtain ⟨m,hm⟩ := ih.1.mp ⟨a,ha⟩
          exact .trans _ _ _ (ih.2 a m ha hm) (ij.2 m b hm hb)
      exact fun h => (pull h).2 a b rfl rfl
  have cluster (a : H) : imageC {b | b ∈ reflsOf small ⊥ ∧
        Relation.EqvGen (linked small ⊥) a b} =
      {t | t ∈ reflsOf cs base ∧ Relation.EqvGen (linked cs base) (φ a) t} := by
    ext t
    constructor
    · rintro ⟨b,⟨hb,he⟩,rfl⟩
      exact ⟨(reflMap b).mp hb, (classMap a b).mp he⟩
    · rintro ⟨ht,he⟩
      obtain ⟨b,hb,rfl⟩ := (img t).mp ht
      exact ⟨b, ⟨⟨hb,bot_le⟩, (classMap a b).mpr he⟩, rfl⟩
  have components (C : Set W) : IsComp cs base C ↔
      ∃ D : Set H, IsComp small ⊥ D ∧ imageC D = C := by
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (img t).mp ht
      exact ⟨_, ⟨a,⟨ha,bot_le⟩,rfl⟩, cluster a⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨φ a, (reflMap a).mp ha, cluster a⟩
  let S := Finset.univ.filter (IsComp small ⊥)
  have eq (C) : IsComp cs base C ↔ C ∈ S.image imageC := by simpa [S] using components C
  unfold componentWeight
  rw [finprod_cond_eq_prod_of_cond_iff _ (fun {C} _ => eq C),
      finprod_cond_eq_prod_of_cond_iff _ (fun {C} _ => (show IsComp small ⊥ C ↔ C ∈ S by simp [S])),
      Finset.prod_image imgInj.injOn]
  apply Finset.prod_congr rfl; intro C _
  change (1 + coxNumC cs (φ '' C)) ^ dimXC cs (φ '' C) X = _
  rw [(factor C).1, (factor C).2]

set_option maxHeartbeats 1500000 in
private theorem embedding_evaluation
    {K H : Type} [Fintype K] [Group H] [Fintype H] {D : CoxeterMatrix K}
    (small : CoxeterSystem D H) (χ' : F16.Bicolouring small) (φ : H →* W)
    (hφ : Function.Injective φ) (J : (K →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hJ : Function.Injective J)
    (base : FlatSpace) (fixes : ∀ a : H, base ≤ fixSp cs (φ a))
    (onto : ∀ w : W, base ≤ fixSp cs w → w ∈ Set.range φ)
    (repr : ∀ a y, HXPRINTBR.sg cs (φ a) (J y) = J (HXPRINTBR.sg small a y))
    (refl : ∀ a, cs.IsReflection (φ a) ↔ small.IsReflection a)
    (decomp : ∀ x, ∃ b ∈ base, ∃ y, x = b + J y)
    (axis : ∀ y, J y ∈ base → y = 0)
    (smaller : ∀ Z, P2T1.IsFlat small Z → intervalMark small (coxC χ') Z = componentMoment small ⊥ Z)
    (X : FlatSpace) (hX : P2T1.IsFlat cs X) :
    (∑ u : H, ∑ p : H, if absOrd small u (coxC χ') ∧ translate cs (φ p) (fixSp cs (φ u)) ≤ X
      then (1:ℚ) / P2T1.cardWX cs (fixSp cs (φ u)) else 0) = componentMoment cs base X := by
  classical
  have move (p u : H) : translate cs (φ p) (fixSp cs (φ u)) = fixSp cs (φ (p*u*p⁻¹)) := by
    rw [conjugate_fix, map_mul, map_mul, map_inv]
  by_cases hbase : base ≤ X
  swap
  · rw [componentMoment, if_neg hbase]
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro p _
    exact if_neg (fun h => hbase ((fixes (p*u*p⁻¹)).trans ((move p u) ▸ h.2)))
  let Z := X.comap J
  let lift (A : Submodule ℝ (K →₀ ℝ)) := base ⊔ A.map J
  have lm (A) (b) (hb : b ∈ base) (y) : b + J y ∈ lift A ↔ y ∈ A := by
    constructor
    · intro hx
      obtain ⟨w,hw,_,⟨z,hz,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
      have e : J (y-z) = w-b := by rw [map_sub]; linear_combination (norm := abel) -he
      have hzero := axis (y-z) (e ▸ base.sub_mem hw hb)
      exact sub_eq_zero.mp hzero ▸ hz
    · intro hy
      exact Submodule.mem_sup.mpr ⟨b,hb,J y,⟨y,hy,rfl⟩,rfl⟩
  have ord (A D) : lift A ≤ lift D ↔ A ≤ D := by
    constructor
    · intro h y hy
      exact (lm D 0 base.zero_mem y).mp (h ((lm A 0 base.zero_mem y).mpr hy))
    · intro h
      exact sup_le_sup_left (Submodule.map_mono h) _
  have liftInj : Function.Injective lift := fun A D e =>
    le_antisymm ((ord _ _).mp e.le) ((ord _ _).mp e.ge)
  have liftX : X = lift Z := by
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    rw [lm _ _ hb]
    change b + J y ∈ X ↔ J y ∈ X
    exact ⟨fun h => by simpa using X.sub_mem h (hbase hb), fun h => X.add_mem (hbase hb) h⟩
  have fixLift (a : H) : fixSp cs (φ a) = lift (fixSp small a) := by
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    rw [lm _ _ hb, HXPRINTBR.mem_fix, HXPRINTBR.mem_fix, map_add,
      HXPRINTBR.mem_fix.mp (fixes a hb), repr, add_right_inj, hJ.eq_iff]
  have img (t : W) : t ∈ reflsOf cs base ↔ ∃ a : H, small.IsReflection a ∧ φ a = t := by
    constructor
    · rintro ⟨hr,hb⟩
      obtain ⟨a,rfl⟩ := onto t hb
      exact ⟨a,(refl a).mp hr,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(refl a).mpr ha, fixes a⟩
  have flatZ : P2T1.IsFlat small Z := by as_aux_lemma =>
    obtain ⟨A,hA,hXA⟩ := hX
    have each (t) (ht : t ∈ A) : t ∈ reflsOf cs base :=
      ⟨hA t ht, hbase.trans (hXA ▸ iInf_le_of_le t (iInf_le _ ht))⟩
    let S := Finset.univ.filter (fun a : H => φ a ∈ A)
    refine ⟨S, fun a ha => (refl a).mp (hA _ (Finset.mem_filter.mp ha).2), ?_⟩
    apply liftInj
    rw [← liftX]
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    rw [hXA,lm _ _ hb]
    simp only [Submodule.mem_iInf]
    refine ⟨fun h a ha => (lm _ _ hb _).mp ((fixLift a) ▸ h (φ a) (Finset.mem_filter.mp ha).2), ?_⟩
    intro h t ht
    obtain ⟨a,_,rfl⟩ := (img t).mp (each t ht)
    rw [fixLift, lm _ _ hb]
    exact h a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have wx (a : H) : (P2T1.cardWX cs (fixSp cs (φ a)) : ℚ) = P2T1.cardWX small (fixSp small a) := by
    rw [pointwise_sum, pointwise_sum]
    rw [sum_over_embedding φ hφ _ (by
      intro w hw
      exact if_neg (fun h => hw (onto w ((fixes a).trans h))))]
    exact Finset.sum_congr rfl (fun w _ => by simp only [fixLift, ord])
  have count : (∑ u : H, ∑ p : H, if absOrd small u (coxC χ') ∧ translate cs (φ p) (fixSp cs (φ u)) ≤ X
      then (1:ℚ) / P2T1.cardWX cs (fixSp cs (φ u)) else 0) = intervalMark small (coxC χ') Z := by
    rw [double_mark]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro p _
    rw [move, conjugate_fix, wx, fixLift, liftX, ord]
  let d := Module.finrank ℝ base
  have rank (A) : Module.finrank ℝ (lift A) = Module.finrank ℝ A + d := by
    have disj : Disjoint base (A.map J) := by
      rw [Submodule.disjoint_def]
      rintro _ hb ⟨y,_,rfl⟩
      rw [axis y hb, map_zero]
    have e := Submodule.finrank_sup_add_finrank_inf_eq base (A.map J)
    rw [disj.eq_bot, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective J hJ A).finrank_eq] at e
    exact e.trans (Nat.add_comm ..)
  have size : Fintype.card B = Fintype.card K + d := by
    have top : lift ⊤ = ⊤ := top_unique (by
      intro x _
      obtain ⟨b,hb,y,rfl⟩ := decomp x
      exact (lm _ _ hb _).mpr Submodule.mem_top)
    have hh := rank (⊤ : Submodule ℝ (K →₀ ℝ))
    rw [top] at hh
    simpa only [finrank_top, Module.finrank_finsupp_self] using hh
  have inter (A : Set H) : interH cs (φ '' A) = lift (interH small A) := by
    ext x
    obtain ⟨b,hb,y,rfl⟩ := decomp x
    simp only [interH, lm _ _ hb, Submodule.mem_iInf, Set.forall_mem_image, fixLift, lm _ _ hb]
  have pc (A : Set H) : PC cs (φ '' A) X = lift (PC small A Z) := by
    have hs : {t | t ∈ φ '' A ∧ X ≤ fixSp cs t} = φ '' {a | a ∈ A ∧ Z ≤ fixSp small a} := by
      ext t
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,ht⟩
        exact ⟨a,⟨ha,(ord _ _).mp (by rwa [← liftX, ← fixLift])⟩,rfl⟩
      · rintro ⟨a,⟨ha,hf⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩, by rw [fixLift,liftX,ord]; exact hf⟩
    rw [PC, hs, inter, PC]
  rw [count, smaller Z flatZ, componentMoment, componentMoment, if_pos bot_le, if_pos hbase]
  exact (weight_under_embedding cs small φ hφ base X Z img
    (transport_parameters cs small φ hφ lift d size rank inter X Z pc)).symm

private theorem average_right {H : Type} [Fintype H] [Nonempty H] (r : H → W) (f : W → ℚ) :
    (∑ g : W, f g) = ∑ g : W, (∑ p : H, f (g*r p)) / (Fintype.card H : ℚ) := by
  classical
  rw [← Finset.sum_div, eq_div_iff (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H))), Finset.sum_comm]
  have eq (p : H) : ∑ g : W, f (g*r p) = ∑ g : W, f g := Equiv.sum_comp (Equiv.mulRight (r p)) f
  simp only [eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 1600000 in
theorem standard_interval_mark [DecidableEq B] (K : Finset B)
    (χ' : F16.Bicolouring (F13.Para.paraSystem cs (K : Set B))) (z : W)
    (smaller : ∀ Z, P2T1.IsFlat (F13.Para.paraSystem cs (K : Set B)) Z →
      intervalMark (F13.Para.paraSystem cs (K : Set B)) (coxC χ') Z =
        componentMoment (F13.Para.paraSystem cs (K : Set B)) ⊥ Z)
    (X : FlatSpace) (hX : P2T1.IsFlat cs X) :
    let v := z * ((coxC χ' : F13.parabolic cs (K : Set B)) : W) * z⁻¹
    intervalMark cs v X = ∑ g : W,
      componentMoment cs (translate cs g (fixSp cs v)) X / P2T1.cardWX cs (fixSp cs v) := by
  classical
  let H := F13.parabolic cs (K : Set B)
  let small := F13.Para.paraSystem cs (K : Set B)
  let c : H := coxC χ'
  let E := F13.Para.embed (K : Set B)
  let Y := fixSp cs (c:W)
  let σ := HXPRINTBR.sg cs
  have hE : Function.Injective E := F13.Para.embed_injective _
  have act (u : H) (y) : σ (u:W) (E y) = E (HXPRINTBR.sg small u y) :=
    F49.BaseApi.transport_apply cs small Subtype.val (fun _ _ => rfl) H.subtype
      (F13.Para.paraSystem_simple cs _) u y
  have ord0 (u b : H) : absOrd cs (u:W) (b:W) ↔ absOrd small u b := by
    change absOrd cs (H.subtype u) (H.subtype b) ↔ _
    have len0 (a : H) : reflLen cs (H.subtype a) = reflLen small a := length_in_parabolic cs _ a
    simp only [absOrd, ← map_inv, ← map_mul, len0]
  have gen (i : B) (hi : i ∈ K) : Y ≤ fixSp cs (cs.simple i) := by
    let j : (K : Set B) := ⟨i,hi⟩
    have he : ((small.simple j : H) : W) = cs.simple i := F13.Para.paraSystem_simple cs _ j
    rw [← he]
    exact fix_antitone cs ((ord0 _ _).mpr ((F48.Ncc.ncc small χ').2 _ (small.isReflection_simple j)))
  have word (L : List B) (hl : ∀ i ∈ L, i ∈ K) : Y ≤ fixSp cs (cs.wordProd L) := by
    induction L with
    | nil => intro x _; exact HXPRINTBR.fix_one cs x
    | cons i L ih =>
      have hs := gen i (hl i List.mem_cons_self)
      have ht := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
      intro x hx
      apply HXPRINTBR.mem_fix.mpr
      rw [CoxeterSystem.wordProd_cons, HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp (ht hx), HXPRINTBR.mem_fix.mp (hs hx)]
  obtain ⟨ω,hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  have crit (w : W) : (∀ i ∈ (K : Set B)ᶜ, F9.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i) ↔ w ∈ H := by
    change (∀ i ∈ (K : Set B)ᶜ, F9.CoxeterSystem.geometricRepresentation cs w (ω i) = ω i) ↔ w ∈ F9.parabolic cs (K : Set B)
    simpa only [compl_compl] using F9.Glue.fixer_fundamentalWeights cs hω (K : Set B)ᶜ w
  have par (w : W) : w ∈ H ↔ Y ≤ fixSp cs w := by
    constructor
    · intro hw
      obtain ⟨L,hL,rfl⟩ := (F9.Glue.mem_parabolic_iff_exists_wordProd_eq cs).mp hw
      exact word L hL
    · intro h
      apply (crit w).mp
      intro i hi
      exact HXPRINTBR.mem_fix.mp (h (HXPRINTBR.mem_fix.mpr ((crit c).mpr c.2 i hi)))
  have axis0 (y) (hy : E y ∈ Y) : y = 0 := by
    have e : y ∈ fixSp small c := HXPRINTBR.mem_fix.mpr (hE ((act c y).symm.trans (HXPRINTBR.mem_fix.mp hy)))
    rw [HXPRINTBR.fix_c_bot small χ'] at e
    exact e
  have allVec (x : B →₀ ℝ) : ∃ b ∈ Y, ∃ y, x = b + E y := by
    have disj : Disjoint Y (LinearMap.range E) := by
      rw [Submodule.disjoint_def]
      rintro _ hb ⟨y,rfl⟩
      rw [axis0 y hb, map_zero]
    have top : Y ⊔ LinearMap.range E = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have d := Submodule.finrank_sup_add_finrank_inf_eq Y (LinearMap.range E)
      have hd : reflLen cs (c:W) + Module.finrank ℝ Y = Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
      have hc : reflLen cs (c:W) = Fintype.card (K:Set B) := (length_in_parabolic cs _ c).trans
        (show reflLen small c = Fintype.card (K:Set B) from F48.Ncc.reflLength_cox small χ')
      rw [disj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hE, Module.finrank_finsupp_self] at d
      rw [Module.finrank_finsupp_self]
      omega
    obtain ⟨b,hb,_,⟨y,rfl⟩,e⟩ := Submodule.mem_sup.mp (show x ∈ Y ⊔ LinearMap.range E from top ▸ Submodule.mem_top)
    exact ⟨b,hb,y,e.symm⟩
  let φ (s : W) : H →* W := (MulAut.conj s).toMonoidHom.comp H.subtype
  let J (s : W) := (σ s).comp E
  let base (s : W) := translate cs s Y
  have φinj (s : W) : Function.Injective (φ s) := (MulAut.conj s).injective.comp Subtype.val_injective
  have Jinj (s : W) : Function.Injective (J s) := (Function.LeftInverse.injective (HXPRINTBR.sg_inv_sg cs s)).comp hE
  have tr (s : W) (a : H) : fixSp cs (φ s a) = translate cs s (fixSp cs (a:W)) :=
    (conjugate_fix cs s _).symm
  have fbase (s : W) (a : H) : base s ≤ fixSp cs (φ s a) := by
    rw [tr]; exact Submodule.map_mono ((par _).mp a.2)
  have onto (s w : W) (h : base s ≤ fixSp cs w) : w ∈ Set.range (φ s) := by
    let p := s⁻¹*w*s
    have eq : s*p*s⁻¹ = w := by dsimp [p]; group
    have hp : p ∈ H := (par p).mpr (by
      intro x hx
      have hh := h (show σ s x ∈ base s from Submodule.mem_map_of_mem hx)
      rw [← eq] at hh
      simpa only [σ, HXPRINTBR.sg_inv_sg] using (conj_fix_mem cs s p (σ s x)).mp hh)
    exact ⟨⟨p,hp⟩,eq⟩
  have repr (s : W) (a : H) (y) : σ (φ s a) (J s y) = J s (HXPRINTBR.sg small a y) := by
    change HXPRINTBR.sg cs (s*(a:W)*s⁻¹) (HXPRINTBR.sg cs s (E y)) = σ s (E (HXPRINTBR.sg small a y))
    rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.sg_mul]
    exact congrArg (σ s) (act a y)
  have length (s : W) (a : H) : reflLen cs (φ s a) = reflLen small a :=
    (HXPRINTBR.reflLen_conj cs s (a:W)).trans (length_in_parabolic cs _ a)
  have reflLen1 {I G : Type} [Group G] {N : CoxeterMatrix I} (S : CoxeterSystem N G) (w : G) :
      S.IsReflection w ↔ reflLen S w = 1 := by
    refine ⟨F48.RlApi.reflLength_of_isReflection S, fun hw => ?_⟩
    obtain ⟨l, hl, h, hep⟩ := F48.RlApi.exists_list_reflLength S w
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (hl.trans hw)
    simpa only [← hep, List.prod_singleton] using h a List.mem_cons_self
  have refl (s : W) (a : H) : cs.IsReflection (φ s a) ↔ small.IsReflection a := by
    rw [reflLen1, reflLen1, length]
  have ord (s : W) (a b : H) : absOrd cs (φ s a) (φ s b) ↔ absOrd small a b := by
    simp only [absOrd, ← map_inv, ← map_mul, length]
  have decomp (s : W) (x : B →₀ ℝ) : ∃ b ∈ base s, ∃ y, x = b + J s y := by
    obtain ⟨b,hb,y,e⟩ := allVec (σ s⁻¹ x)
    exact ⟨σ s b, Submodule.mem_map_of_mem hb, y, by
      simpa only [J, LinearMap.comp_apply, σ, HXPRINTBR.sg_sg_inv, map_add] using congrArg (σ s) e⟩
  have axis (s : W) (y) (h : J s y ∈ base s) : y = 0 := by
    apply axis0
    simpa only [J, LinearMap.comp_apply, σ, HXPRINTBR.sg_inv_sg] using (mem_translate_iff cs s _ Y).mp h
  have wx (s : W) (u : H) : (P2T1.cardWX cs (fixSp cs (φ s u)) : ℚ) = P2T1.cardWX cs (fixSp cs (u:W)) := by
    rw [tr, cardWX_translate]
  let f (u : H) (g : W) : ℚ := if absOrd small u c ∧ translate cs g (fixSp cs (u:W)) ≤ X
      then 1 / P2T1.cardWX cs (fixSp cs (u:W)) else 0
  have evaluate (s : W) : (∑ u : H, ∑ a : H, f u (s*(a:W))) = componentMoment cs (base s) X := by
    rw [← embedding_evaluation cs small χ' (φ s) (φinj s) (J s) (Jinj s) (base s) (fbase s) (onto s)
      (repr s) (refl s) (decomp s) (axis s) smaller X hX]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro a _
    have e : φ s a * s = s*(a:W) := by change (s*(a:W)*s⁻¹)*s = _; group
    rw [wx, tr, ← translate_mul, e]
  have cFix : fixSp cs (φ z c) = base z := tr z c
  have denom : (P2T1.cardWX cs (fixSp cs (φ z c)) : ℚ) = Fintype.card H := by
    rw [cFix, pointwise_sum]
    rw [sum_over_embedding (φ z) (φinj z) _ (by
      intro w hw
      exact if_neg (fun h => hw (onto z w h)))]
    simp only [ite_eq_left (fbase z _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have left : intervalMark cs (φ z c) X = ∑ u : H, ∑ g : W, f u (g*z) := by
    rw [double_mark, sum_over_embedding (φ z) (φinj z) _ (by
      intro w hw
      apply Finset.sum_eq_zero
      intro g _
      exact if_neg (fun ⟨ho,_⟩ => hw (onto z w (cFix ▸ fix_antitone cs ho)))) ]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro g _
    rw [ord, wx, tr, ← translate_mul]
  change intervalMark cs (φ z c) X = _
  have rs (g : W) : translate cs g (fixSp cs (φ z c)) = base (g*z) := by rw [tr, ← translate_mul]
  calc _ = ∑ u : H, ∑ s : W, f u s := by
             rw [left]; exact Finset.sum_congr rfl (fun u _ => Equiv.sum_comp (Equiv.mulRight z) (f u))
       _ = ∑ u : H, ∑ s : W, (∑ p : H, f u (s*(p:W))) / (Fintype.card H : ℚ) :=
             Finset.sum_congr rfl (fun u _ => average_right (fun p : H => (p:W)) (f u))
       _ = ∑ s : W, (∑ u : H, ∑ p : H, f u (s*(p:W))) / (Fintype.card H : ℚ) := by
             rw [Finset.sum_comm]; simp_rw [Finset.sum_div]
       _ = ∑ s : W, componentMoment cs (base s) X / (Fintype.card H : ℚ) := by simp_rw [evaluate]
       _ = ∑ g : W, componentMoment cs (translate cs g (fixSp cs (φ z c))) X / P2T1.cardWX cs (fixSp cs (φ z c)) := by
             simp_rw [denom,rs]
             exact (Equiv.sum_comp (Equiv.mulRight z) (fun s => componentMoment cs (base s) X / (Fintype.card H : ℚ))).symm

/-- The one-step comparison on proper principal intervals suffices for all
chain lengths. Only the original-system, smaller-dimension case of induction
is needed to propagate the comparison. -/
theorem chainSplit_of_interval_counts [DecidableEq B] [DecidableEq W]
    (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    {μ : FlatSpace → FlatSpace → ℤ} (hμ : P2T1.IsMobius cs μ) (X : Flat)
    (hX : 0 < Module.finrank ℝ X.1)
    (intervals : ∀ v : P2L2.NCt χ, 0 < Module.finrank ℝ (fixSp cs v.val) →
      Module.finrank ℝ (fixSp cs v.val) < Module.finrank ℝ X.1 →
      (lowerCount cs χ X.1 v : ℚ) * stabilizerIndex cs X.1 =
        ∑ Y : Flat, if P2L2.SameType cs Y.1 (fixSp cs v.val)
          then stabilizerIndex cs Y.1 * flatStep cs μ Y X else 0)
    (a : ℕ)
    (smaller : ∀ Y : Flat, Module.finrank ℝ Y.1 < Module.finrank ℝ X.1 →
      P2T1.Kpos cs χ Y.1 a * P2T1.cardN cs Y.1 =
        P2T1.chiX cs μ Y.1 ((a : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs Y.1) :
    let D (n : ℕ) := P2T1.Kpos cs χ X.1 n * P2T1.cardN cs X.1 -
      P2T1.chiX cs μ X.1 ((n : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X.1
    D (a + 1) = D a + D 1 := by
  classical
  let t : ℤ := (a : ℤ) * P2L2.hC χ + 1
  let mid (Y : FlatSpace) := 0 < Module.finrank ℝ Y ∧ Module.finrank ℝ Y < Module.finrank ℝ X.1
  let col (v : P2L2.NCt χ) : ℚ := ((P2L2.zeta1 χ ^ a) v (ncTop cs χ) : ℤ)
  let coeff (Y : Flat) := stabilizerIndex cs Y.1 * flatStep cs μ Y X
  have match_dim {Y Z : FlatSpace} (ht : P2L2.SameType cs Y Z) : mid Y ↔ mid Z := by
    simp only [mid, sameType_finrank cs ht]
  have middle : ((P2T1.Kpos cs χ X.1 (a+1) - P2T1.Kpos cs χ X.1 a -
          P2T1.Kpos cs χ X.1 1 : ℤ) : ℚ) * stabilizerIndex cs X.1 =
      (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) : ℚ) - P2T1.chiX cs μ X.1 t -
        P2T1.chiX cs μ X.1 (1 + P2L2.hC χ) := by
    rw [Kpos_strict_middle cs χ X.1 hX a, Int.cast_sum, Finset.sum_mul,
      chi_strict_middle cs χ hirr hμ X hX t]
    calc
      _ = ∑ v : P2L2.NCt χ, ∑ Y : Flat,
          if mid Y.1 ∧ P2L2.SameType cs Y.1 (fixSp cs v.val) then coeff Y * col v else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : mid (fixSp cs v.val)
        · rw [if_pos hv, Int.cast_mul, mul_right_comm, intervals v hv.1 hv.2, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro Y _
          by_cases h : P2L2.SameType cs Y.1 (fixSp cs v.val)
          · simp [h, (match_dim h).mpr hv, coeff, col]
          · simp [h]
        · rw [if_neg hv, Int.cast_zero, zero_mul]
          symm
          apply Finset.sum_eq_zero
          intro Y _
          exact if_neg (fun h => hv ((match_dim h.2).mp h.1))
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro Y _
        by_cases hy : mid Y.1
        · rw [if_pos hy, ← normalize_count cs Y.1 (smaller Y hy.2),
            Kpos_column cs χ Y.1 a (ncTop cs χ) rfl, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro v _
          by_cases ht : P2L2.SameType cs Y.1 (fixSp cs v.val)
          · simp [hy, ht, coeff, col]; ring
          · simp [ht]
        · rw [if_neg hy]
          apply Finset.sum_eq_zero
          intro v _
          exact if_neg (fun h => hy h.1)
  rw [stabilizerIndex, ← mul_div_assoc, div_eq_iff (cardWX_ne_zero cs X.1)] at middle
  have integral :
      (P2T1.Kpos cs χ X.1 (a+1) - P2T1.Kpos cs χ X.1 a - P2T1.Kpos cs χ X.1 1) *
        P2T1.cardN cs X.1 =
      (P2T1.chiX cs μ X.1 (t + P2L2.hC χ) - P2T1.chiX cs μ X.1 t -
        P2T1.chiX cs μ X.1 (1 + P2L2.hC χ)) * P2T1.cardWX cs X.1 := by exact_mod_cast middle
  dsimp only
  have hs : ((a+1 : ℕ) : ℤ) * P2L2.hC χ + 1 = t + P2L2.hC χ := by dsimp [t]; push_cast; ring
  rw [hs]
  simp only [Nat.cast_one, one_mul, add_comm (P2L2.hC χ : ℤ) 1]
  change _ = (P2T1.Kpos cs χ X.1 a * _ - P2T1.chiX cs μ X.1 t * _) + _
  linarith only [integral]

end OneStep

end FlatKernel

end HXP2CSAux

theorem P2CS.unitProof_P2CS : P2CS.UNIT_P2CS := by
  classical
  intro B W _ _ _ _ _ M cs χ hirr hr μ hμ X hflat hk ih
  dsimp only
  intro a ha
  refine HXP2CSAux.FlatKernel.chainSplit_of_interval_counts cs χ hirr hμ ⟨X, hflat⟩
    (by change 0 < Module.finrank ℝ X; omega) ?_ a
    (fun Y hY => ih B W M cs χ hirr μ hμ Y.1 Y.2 (Or.inr ⟨rfl, hY⟩) a ha)
  intro v hpos hlt
  apply HXP2CSAux.FlatKernel.interval_counts_of_marks cs χ hμ ⟨X,hflat⟩ v
  intro F _
  obtain ⟨K,χ',z,hv,hd⟩ := HXP2CSAux.parabolic_endpoint cs χ v
  rw [hv]
  refine HXP2CSAux.FlatKernel.standard_interval_mark cs K χ' z ?_ F.1 F.2
  intro Z hZ
  refine HXP2CSAux.FlatKernel.product_mark (F13.Para.paraSystem cs (K : Set B)) χ' ?_ Z hZ
  intro I G _ _ _ _ _ M' small colouring irreducible rank Z' flatZ'
  refine HXP2CSAux.FlatKernel.full_mark_of_first_count small colouring ?_ Z' flatZ'
  intro ν hν A hA
  have hc : Fintype.card (K : Set B) = K.card := Fintype.card_coe K
  have lower : Fintype.card I < Fintype.card B := by omega
  simpa only [Nat.cast_one, one_mul] using
    ih I G M' small colouring irreducible ν hν A hA (Or.inl lower) 1 (by decide)

namespace HXP2T1Aux

open Finset F16 PRINTBR

section Coxeter

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eq_one_of_length_zero {w : W} (h : reflLen cs w = 0) : w = 1 := by
  obtain ⟨l, hl, _, hp⟩ := F9.Carter.exists_list_reflLength cs w
  have he : l = [] := List.length_eq_zero_iff.mp (hl.trans h)
  simpa [he] using hp.symm

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem absOrd_self (w : W) : absOrd cs w w := by
  have h : reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  simp [absOrd, h]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem eq_of_absOrd_of_eq_length {u v : W} (huv : absOrd cs u v)
    (h : reflLen cs u = reflLen cs v) : u = v := by
  unfold absOrd at huv
  have hz : reflLen cs (u⁻¹ * v) = 0 := by omega
  simpa [← mul_assoc] using (congrArg (u * ·) (eq_one_of_length_zero cs hz)).symm

include χ in
omit [DecidableEq B] in
theorem isFlat_bot : P2T1.IsFlat cs ⊥ := by
  classical
  refine ⟨Finset.univ.image cs.simple, ?_, le_antisymm bot_le ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact cs.isReflection_simple i
  · intro v hv
    simp only [Submodule.mem_iInf] at hv
    have hall (w : W) : HXPRINTBR.sg cs w v = v := by
      apply cs.simple_induction w (p := fun w => HXPRINTBR.sg cs w v = v)
      · intro i
        exact HXPRINTBR.mem_fix.mp (hv _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      · exact HXPRINTBR.sg_one cs v
      · intro a b ha hb
        rw [HXPRINTBR.sg_mul, hb, ha]
    rw [← HXPRINTBR.fix_c_bot cs χ]
    exact HXPRINTBR.mem_fix.mpr (hall _)

include χ in
omit [DecidableEq B] in
theorem chiX_bot {μ} (hμ : P2T1.IsMobius cs μ) (t : ℤ) : P2T1.chiX cs μ ⊥ t = 1 := by
  classical
  have hX := isFlat_bot cs χ
  unfold P2T1.chiX
  rw [finsum_eq_single _ ⊥]
  · simp [finsum_eq_if, hX, hμ.1 _ hX]
  · intro Y hY
    simp [finsum_eq_if, le_bot_iff, hY]

include χ in
omit [DecidableEq B] in
theorem chiX_one {μ} (hμ : P2T1.IsMobius cs μ) {X} (hX : P2T1.IsFlat cs X)
    (hne : X ≠ ⊥) : P2T1.chiX cs μ X 1 = 0 := by
  simpa [P2T1.chiX] using hμ.2 X ⊥ hX (isFlat_bot cs χ) bot_le hne.symm

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem sameType_bot (Y : Submodule ℝ (B →₀ ℝ)) :
    P2L2.SameType cs ⊥ Y ↔ Y = ⊥ := by
  simp [P2L2.SameType]

omit [DecidableEq B] [DecidableEq W] in
private theorem length_of_fix_bot {w : W} (hw : fixSp cs w = ⊥) :
    reflLen cs w = Fintype.card B := by
  have hc : reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w
  rw [hw] at hc
  simpa only [finrank_bot, add_zero] using hc

omit [DecidableEq B] in
theorem Kpos_bot (m : ℕ) : P2T1.Kpos cs χ ⊥ m = 1 := by
  classical
  let c : P2L2.NCt χ := ⟨coxC χ, absOrd_self cs _⟩
  have hc : fixSp cs c.val = ⊥ := HXPRINTBR.fix_c_bot cs χ
  have hval (w : P2L2.NCt χ) : w.val = coxC χ ↔ w = c :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have htype (u : P2L2.NCt χ) : P2L2.SameType cs ⊥ (fixSp cs u.val) ↔ u = c := by
    rw [sameType_bot]
    refine ⟨fun hu => Subtype.ext (eq_of_absOrd_of_eq_length cs u.property
      ((length_of_fix_bot cs hu).trans (length_of_fix_bot cs hc).symm)), ?_⟩
    rintro rfl
    exact hc
  have row (v : P2L2.NCt χ) :
      P2L2.zeta1 χ c v = (1 : Matrix (P2L2.NCt χ) _ ℤ) c v := by
    by_cases h : c = v
    · subst v
      simp [P2L2.zeta1, absOrd_self]
    · have hn : ¬ absOrd cs c.val v.val := by
        intro hv
        have hv' : absOrd cs v.val c.val := v.property
        have he : reflLen cs c.val = reflLen cs v.val := by
          unfold absOrd at hv hv'
          omega
        exact h (Subtype.ext (eq_of_absOrd_of_eq_length cs hv he))
      simp [P2L2.zeta1, hn, h]
  have diag (k : ℕ) (v : P2L2.NCt χ) :
      (P2L2.zeta1 χ ^ k) c v = (1 : Matrix (P2L2.NCt χ) _ ℤ) c v := by
    induction k with
    | zero => rfl
    | succ k ih =>
      calc
        _ = ((1 : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ) * P2L2.zeta1 χ ^ k) c v := by
          simp only [pow_succ', Matrix.mul_apply, row]
        _ = _ := by simpa only [one_mul] using ih
  unfold P2T1.Kpos
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single c]
    · simp [htype, hval, diag]
    · intro w _ hw
      simp [hval, hw]
    · simp
  · intro u _ hu
    simp [htype, hu]
  · simp

omit [DecidableEq B] [DecidableEq W] in
private theorem face_bot_iff (m : ℕ) (f : Finset (Fin (P2L2.word χ m).length)) :
    P2L2.IsFace χ m f ∧ P2L2.SameType cs ⊥ (fixSp cs ((P2L2.prodL χ m f)⁻¹ * coxC χ)) ↔
      f = ∅ := by
  constructor
  · rintro ⟨⟨hlen, hord⟩, htype⟩
    have hw := length_of_fix_bot cs ((sameType_bot cs _).mp htype)
    have hg := length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)
    unfold absOrd at hord
    apply Finset.card_eq_zero.mp
    omega
  · rintro rfl
    have he : P2L2.prodL χ m ∅ = 1 := by simp [P2L2.prodL]
    have hl : reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
    simp [P2L2.IsFace, he, hl, absOrd, sameType_bot, HXPRINTBR.fix_c_bot]

theorem face_counts_bot (m : ℕ) : P2L3.Fall cs χ ⊥ m = 1 ∧ P2L2.Fpos cs χ ⊥ m = 1 := by
  classical
  constructor
  · simp [P2L3.Fall, face_bot_iff]
  · have he (f : Finset (Fin (P2L2.word χ m).length)) :
        P2L2.IsFace χ m f ∧ P2L2.IsPos χ m f ∧
          P2L2.SameType cs ⊥ (fixSp cs ((P2L2.prodL χ m f)⁻¹ * coxC χ)) ↔ f = ∅ := by
      refine ⟨fun ⟨hf, _, ht⟩ => (face_bot_iff cs χ m f).mp ⟨hf, ht⟩, ?_⟩
      rintro rfl
      have h := (face_bot_iff cs χ m ∅).mpr rfl
      exact ⟨h.1, by simp [P2L2.IsPos], h.2⟩
    simp [P2L2.Fpos, he]

theorem three_identities_bot {μ} (hμ : P2T1.IsMobius cs μ) (m : ℕ) :
    P2T1.Kpos cs χ ⊥ m * P2T1.cardN cs ⊥ =
      P2T1.chiX cs μ ⊥ ((m : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs ⊥ ∧
    (P2L3.Fall cs χ ⊥ m : ℤ) * P2T1.cardN cs ⊥ =
      (-1) ^ Module.finrank ℝ (⊥ : Submodule ℝ (B →₀ ℝ)) *
        P2T1.chiX cs μ ⊥ (-((m : ℤ) * P2L2.hC χ) - 1) * P2T1.cardWX cs ⊥ ∧
    (P2L2.Fpos cs χ ⊥ m : ℤ) * P2T1.cardN cs ⊥ =
      (-1) ^ Module.finrank ℝ (⊥ : Submodule ℝ (B →₀ ℝ)) *
        P2T1.chiX cs μ ⊥ (1 - (m : ℤ) * P2L2.hC χ) * P2T1.cardWX cs ⊥ := by
  simp [Kpos_bot, (face_counts_bot cs χ m).1, (face_counts_bot cs χ m).2,
    chiX_bot cs χ hμ, P2T1.cardN, P2T1.cardWX]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem map_top_geom (w : W) :
    (⊤ : Submodule ℝ (B →₀ ℝ)).map (CoxeterSystem.geometricRepresentation cs w) = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact fun v => ⟨HXPRINTBR.sg cs w⁻¹ v, HXPRINTBR.sg_sg_inv cs w v⟩

omit [DecidableEq B] [DecidableEq W] in
private theorem fix_top_iff (w : W) : fixSp cs w = ⊤ ↔ w = 1 := by
  constructor
  · intro hw
    have hc : reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs w
    rw [hw, finrank_top, Module.finrank_finsupp_self] at hc
    exact eq_one_of_length_zero cs (by omega)
  · rintro rfl
    exact top_unique (fun v _ => HXPRINTBR.fix_one cs v)

theorem stabilizers_top :
    P2T1.cardN cs ⊤ = (Fintype.card W : ℤ) ∧ P2T1.cardWX cs ⊤ = 1 := by
  classical
  have he (w : W) : (∀ x ∈ (⊤ : Submodule ℝ (B →₀ ℝ)),
      CoxeterSystem.geometricRepresentation cs w x = x) ↔ w = 1 := by
    rw [← fix_top_iff cs w, eq_top_iff]
    exact ⟨fun h x hx => HXPRINTBR.mem_fix.mpr (h x hx),
      fun h x hx => HXPRINTBR.mem_fix.mp (h hx)⟩
  constructor
  · unfold P2T1.cardN
    simp_rw [map_top_geom]
    simp
  · unfold P2T1.cardWX
    simp_rw [he]
    simp

open Classical in
theorem Kpos_top (m : ℕ) (e c : P2L2.NCt χ) (he : e.val = 1) (hc : c.val = coxC χ) :
    P2T1.Kpos cs χ ⊤ m = (P2L2.zeta1 χ ^ m) e c := by
  classical
  have et (u : P2L2.NCt χ) : P2L2.SameType cs ⊤ (fixSp cs u.val) ↔ u = e := by
    simp only [P2L2.SameType, map_top_geom, exists_const, fix_top_iff]
    exact ⟨fun h => Subtype.ext (h.trans he.symm), fun h => h ▸ he⟩
  have ct (v : P2L2.NCt χ) : v.val = coxC χ ↔ v = c :=
    ⟨fun h => Subtype.ext (h.trans hc.symm), fun h => h ▸ hc⟩
  unfold P2T1.Kpos
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single c]
    · simp [et, ct]
    · intro v _ hv
      simp [ct, hv]
    · simp
  · intro u _ hu
    simp [et, hu]
  · simp

theorem Kpos_top_one : P2T1.Kpos cs χ ⊤ 1 = 1 := by
  classical
  have hl : reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
  have he : absOrd cs 1 (coxC χ) := by simp [absOrd, hl]
  rw [Kpos_top cs χ 1 ⟨1, he⟩ ⟨_, absOrd_self cs _⟩ rfl rfl]
  simp [P2L2.zeta1, he]

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem blk_even_period (b i : ℕ) :
    P2L2.blk χ ((2 * b) * P2L2.hC χ + i) = P2L2.blk χ i := by
  have shift (a : ℕ) : P2L2.blk χ (i + 2 * a) =
      (P2L2.blk χ i).map (fun t => (coxC χ ^ a)⁻¹ * t * coxC χ ^ a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show i + 2 * (a + 1) = (i + 2 * a) + 2 by omega]
      simp [P2L2.blk, ih, List.map_map, pow_succ, mul_assoc, Function.comp_def]
  rw [show 2 * b * P2L2.hC χ + i = i + 2 * (P2L2.hC χ * b) by ring, shift, pow_mul]
  simp [P2L2.hC, pow_orderOf_eq_one]

omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem sameType_finrank {X Y : Submodule ℝ (B →₀ ℝ)} (h : P2L2.SameType cs X Y) :
    Module.finrank ℝ Y = Module.finrank ℝ X := by
  obtain ⟨w, rfl⟩ := h
  let e := LinearEquiv.ofBijective (HXPRINTBR.sg cs w)
    ⟨(show Function.LeftInverse (HXPRINTBR.sg cs w⁻¹) (HXPRINTBR.sg cs w) from
      HXPRINTBR.sg_inv_sg cs w).injective,
     fun y => ⟨HXPRINTBR.sg cs w⁻¹ y, HXPRINTBR.sg_sg_inv cs w y⟩⟩
  exact e.finrank_map_eq X

omit [DecidableEq B] [DecidableEq W] in
theorem face_card_of_type {X : Submodule ℝ (B →₀ ℝ)} {m : ℕ}
    {f : Finset (Fin (P2L2.word χ m).length)} (hf : P2L2.IsFace χ m f)
    (ht : P2L2.SameType cs X (fixSp cs ((P2L2.prodL χ m f)⁻¹ * coxC χ))) :
    f.card = Module.finrank ℝ X := by
  let w := (P2L2.prodL χ m f)⁻¹ * coxC χ
  have hc : reflLen cs w + Module.finrank ℝ (fixSp cs w) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs w
  rw [sameType_finrank cs ht] at hc
  obtain ⟨hl, ho⟩ := hf
  change reflLen cs (P2L2.prodL χ m f) + reflLen cs w = reflLen cs (coxC χ) at ho
  rw [hl, length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)] at ho
  omega

include χ in
theorem chiX_line {μ} (hμ : P2T1.IsMobius cs μ) {X} (hX : P2T1.IsFlat cs X)
    (hd : Module.finrank ℝ X = 1) (t : ℤ) : P2T1.chiX cs μ X t = t - 1 := by
  classical
  have hn : X ≠ ⊥ := by rintro rfl; simp at hd
  have mem (Y : Submodule ℝ (B →₀ ℝ)) :
      P2T1.IsFlat cs Y ∧ Y ≤ X ↔ Y ∈ ({⊥, X} : Finset _) := by
    simp only [mem_insert, mem_singleton]
    constructor
    · intro h
      by_contra! hh
      have h₀ := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hh.1)
      have h₁ := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h.2 hh.2)
      rw [hd] at h₁
      simp only [finrank_bot] at h₀
      omega
    · rintro (rfl | rfl)
      · exact ⟨isFlat_bot cs χ, bot_le⟩
      · exact ⟨hX, le_rfl⟩
  have eval (z : ℤ) : P2T1.chiX cs μ X z = μ X ⊥ + z := by
    unfold P2T1.chiX
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Y} _ => mem Y)]
    simp [hn.symm, hd, hμ.1 X hX]
  have h := chiX_one cs χ hμ hX hn
  rw [eval] at h ⊢
  omega

open Classical in
omit [DecidableEq B] in
private theorem Kpos_column (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) (c : P2L2.NCt χ)
    (hc : c.val = coxC χ) :
    P2T1.Kpos cs χ X m = ∑ u : P2L2.NCt χ, if P2L2.SameType cs X (fixSp cs u.val)
      then (P2L2.zeta1 χ ^ m) u c else 0 := by
  unfold P2T1.Kpos
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single c]
  · simp [hc]
  · intro v _ hv
    have hn : v.val ≠ coxC χ := fun h => hv (Subtype.ext (h.trans hc.symm))
    simp [hn]
  · simp

omit [DecidableEq B] in
theorem Kpos_line {X : Submodule ℝ (B →₀ ℝ)} (hd : Module.finrank ℝ X = 1) (m : ℕ) :
    P2T1.Kpos cs χ X m = (m : ℤ) * P2T1.Kpos cs χ X 1 := by
  classical
  let c : P2L2.NCt χ := ⟨coxC χ, absOrd_self cs _⟩
  let A := P2L2.zeta1 χ
  let E : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := 1
  have hc : reflLen cs c.val = Fintype.card B := length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)
  have bound (v : P2L2.NCt χ) : reflLen cs v.val ≤ reflLen cs c.val :=
    Nat.le.intro v.property
  have crow (v : P2L2.NCt χ) : A c v = E c v := by
    by_cases he : c = v
    · subst v
      simp [A, E, P2L2.zeta1, absOrd_self]
    · have hn : ¬absOrd cs c.val v.val := by
        intro ha
        have hb := bound v
        have h := ha
        unfold absOrd at h
        exact he (Subtype.ext (eq_of_absOrd_of_eq_length cs ha (by omega)))
      simp [A, E, P2L2.zeta1, hn, he]
  rw [Kpos_column cs χ X m c rfl, Kpos_column cs χ X 1 c rfl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases ht : P2L2.SameType cs X (fixSp cs u.val)
  · have hr : reflLen cs u.val + Module.finrank ℝ (fixSp cs u.val) = Fintype.card B :=
      F9.carter_reflLength_add_finrank_ker cs u.val
    rw [sameType_finrank cs ht, hd, ← hc] at hr
    have hne : u ≠ c := by rintro rfl; omega
    have row (v : P2L2.NCt χ) : A u v = E u v + E c v := by
      by_cases eu : u = v
      · subst v
        simp [A, E, P2L2.zeta1, absOrd_self, hne.symm]
      by_cases ec : c = v
      · subst v
        have huc : absOrd cs u.val c.val := u.property
        simp [A, E, P2L2.zeta1, huc, hne]
      have hn : ¬ absOrd cs u.val v.val := by
        intro ha
        have hb := bound v
        have hv := ha
        unfold absOrd at hv
        have huv : reflLen cs u.val ≠ reflLen cs v.val :=
          fun h => eu (Subtype.ext (eq_of_absOrd_of_eq_length cs ha h))
        exact ec (Subtype.ext (eq_of_absOrd_of_eq_length cs v.property (by omega))).symm
      simp [A, E, P2L2.zeta1, hn, eu, ec]
    have power (a : ℕ) (v : P2L2.NCt χ) : (A ^ a) u v = E u v + (a : ℤ) * E c v := by
      induction a generalizing v with
      | zero => simp [E]
      | succ a ih =>
        calc
          _ = (E * A) u v + (a : ℤ) * (E * A) c v := by
            simp only [pow_succ, Matrix.mul_apply, ih, add_mul, Finset.sum_add_distrib,
              Finset.mul_sum, mul_assoc]
          _ = _ := by
            rw [show E * A = A from one_mul _, row, crow, Nat.cast_succ]
            ring
    simp only [ht, ite_true, pow_one]
    change (A ^ m) u c = (m : ℤ) * A u c
    rw [power, row]
    simp [E, hne]
  · simp [ht]

omit [DecidableEq B] in
private theorem rank_one_data (hr : Fintype.card B = 1) :
    ∃ i : B, (∀ j, j = i) ∧ coxC χ = cs.simple i ∧ P2L2.hC χ = 2 ∧ Fintype.card W = 2 := by
  classical
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hr
  have choices (w : W) : w = 1 ∨ w = cs.simple i := by
    apply cs.simple_induction_right w (p := fun w => w = 1 ∨ w = cs.simple i)
    · exact Or.inl rfl
    · intro v j hv
      rw [hi j]
      rcases hv with rfl | rfl <;> simp [cs.simple_mul_simple_self]
  have hs : cs.simple i ≠ 1 := by
    intro h
    have hl := cs.length_simple i
    simp [h] at hl
  have hw : Fintype.card W = 2 := by
    have hu : (Finset.univ : Finset W) = {1, cs.simple i} := by
      ext w
      simp [choices w]
    simpa [hs.symm] using congrArg Finset.card hu
  have hcox : coxC χ = cs.simple i := by
    refine (choices _).resolve_left ?_
    intro he
    have hl := length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)
    rw [he, hr, show reflLen cs 1 = 0 from F9.Carter.reflLength_one cs] at hl
    omega
  have horder : P2L2.hC χ = 2 := by
    unfold P2L2.hC
    rw [hcox]
    exact orderOf_eq_prime (cs.simple_sq i) hs
  exact ⟨i, hi, hcox, horder, hw⟩

theorem chain_identity_rank_one_top {μ} (hμ : P2T1.IsMobius cs μ) (hr : Fintype.card B = 1)
    (m : ℕ) : P2T1.Kpos cs χ ⊤ m * P2T1.cardN cs ⊤ =
      P2T1.chiX cs μ ⊤ ((m : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs ⊤ := by
  obtain ⟨_, _, _, horder, hw⟩ := rank_one_data cs χ hr
  have ht : P2T1.IsFlat cs ⊤ := ⟨∅, by simp, by simp⟩
  have hd : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = 1 := by
    rw [finrank_top, Module.finrank_finsupp_self, hr]
  rw [Kpos_line cs χ hd, Kpos_top_one, (stabilizers_top cs).1, (stabilizers_top cs).2,
    chiX_line cs χ hμ ht hd, hw, horder]
  push_cast
  ring

private theorem word_rank_one (hr : Fintype.card B = 1) (m : ℕ) :
    ∃ d : ℕ, d ≤ 1 ∧ P2L2.word χ m =
      (List.range (m + 1)).map (fun a => (2 * a + d, coxC χ)) := by
  classical
  obtain ⟨i, hi, hc, ho, _⟩ := rank_one_data cs χ hr
  have hfilter (b : Bool) : Finset.univ.filter (fun j => χ.colour j = b) =
      (if χ.colour i = b then {i} else ∅) := by
    ext j
    rw [hi j]
    by_cases h : χ.colour i = b <;> simp [h]
  let d : ℕ := if χ.colour i then 0 else 1
  have blocks (a : ℕ) :
      P2L2.blk χ (2 * a) = (if χ.colour i then [coxC χ] else []) ∧
      P2L2.blk χ (2 * a + 1) = (if χ.colour i then [] else [coxC χ]) := by
    induction a with
    | zero => cases hb : χ.colour i <;> simp [P2L2.blk, hfilter, hb, hc]
    | succ a ih =>
      rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega,
        show 2 * (a + 1) = 2 * a + 2 by omega]
      simp only [P2L2.blk, ih.1, ih.2]
      cases χ.colour i <;> simp
  let letters (a : ℕ) := (P2L2.blk χ a).map (fun t => (a, t))
  have pair (a : ℕ) : letters (2 * a) ++ letters (2 * a + 1) = [(2 * a + d, coxC χ)] := by
    cases hb : χ.colour i <;> simp [letters, (blocks a).1, (blocks a).2, d, hb]
  have pref (r : ℕ) : (List.range (2 * r)).flatMap letters =
      (List.range r).map (fun a => (2 * a + d, coxC χ)) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
        List.range_succ (n := 2 * r + 1), List.range_succ (n := 2 * r), List.range_succ (n := r)]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_assoc, List.map_append, List.map_cons, List.map_nil, ih, pair]
  refine ⟨d, by cases hb : χ.colour i <;> simp [d, hb], ?_⟩
  unfold P2L2.word
  rw [ho, show m * 2 + 2 = 2 * (m + 1) by omega]
  exact pref _

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem prodL_singleton (m : ℕ) (v : Fin (P2L2.word χ m).length) :
    P2L2.prodL χ m {v} = ((P2L2.word χ m).get v).2 := by
  simp only [P2L2.prodL, Finset.mem_singleton]
  rw [List.filter_eq]
  simp

theorem face_counts_rank_one_top (hr : Fintype.card B = 1) (m : ℕ) :
    P2L3.Fall cs χ ⊤ m = m + 1 ∧ P2L2.Fpos cs χ ⊤ m = m := by
  classical
  obtain ⟨d, hd, he⟩ := word_rank_one cs χ hr m
  obtain ⟨_, _, _, ho, _⟩ := rank_one_data cs χ hr
  let L := P2L2.word χ m
  have hl : L.length = m + 1 := by simp [L, he]
  have letters (j : Fin L.length) : L.get j = (2 * j.val + d, coxC χ) := by
    have get {l : List (ℕ × W)} (h : l = (List.range (m + 1)).map (fun a => (2 * a + d, coxC χ)))
        (k : Fin l.length) : l.get k = (2 * k.val + d, coxC χ) := by
      subst l
      simp [List.get_eq_getElem]
    exact get he j
  have dimV : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = 1 := by
    rw [finrank_top, Module.finrank_finsupp_self, hr]
  have face (f : Finset (Fin L.length)) :
      P2L2.IsFace χ m f ∧ P2L2.SameType cs ⊤ (fixSp cs ((P2L2.prodL χ m f)⁻¹ * coxC χ)) ↔
        ∃ j, f = {j} := by
    constructor
    · intro ⟨hf, ht⟩
      exact Finset.card_eq_one.mp ((face_card_of_type cs χ hf ht).trans dimV)
    · rintro ⟨j, rfl⟩
      have hp : P2L2.prodL χ m {j} = coxC χ :=
        (prodL_singleton cs χ m j).trans (congrArg Prod.snd (letters j))
      have hc := (length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)).trans hr
      refine ⟨by simp [P2L2.IsFace, hp, hc, absOrd_self], ?_⟩
      rw [hp, inv_mul_cancel]
      exact ⟨1, ((fix_top_iff cs 1).mpr rfl).trans (map_top_geom cs 1).symm⟩
  let bad : Fin L.length := ⟨if d = 0 then 0 else m, by rw [hl]; split <;> omega⟩
  have positive (j : Fin L.length) : P2L2.IsPos χ m {j} ↔ j ≠ bad := by
    simp only [P2L2.IsPos, Finset.mem_singleton, forall_eq]
    change (L.get j).1 ≠ 0 ∧ (L.get j).1 ≠ m * P2L2.hC χ + 1 ↔ j ≠ bad
    rw [letters, ho]
    have hj : j.val < m + 1 := lt_of_lt_of_eq j.isLt hl
    simp only [Ne, Fin.ext_iff, bad]
    split <;> omega
  let sing : Fin L.length → Finset (Fin L.length) := fun i => {i}
  have inj : Function.Injective sing := Finset.singleton_injective
  constructor
  · unfold P2L3.Fall
    have eqset : {f | P2L2.IsFace χ m f ∧ P2L2.SameType cs ⊤
        (fixSp cs ((P2L2.prodL χ m f)⁻¹ * coxC χ))} = sing '' Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, face, Set.mem_image, Set.mem_univ, true_and, sing]
      exact exists_congr fun j => eq_comm
    rw [eqset, Set.ncard_image_of_injective _ inj]
    simpa using hl
  · unfold P2L2.Fpos
    have eqset : {f | P2L2.IsFace χ m f ∧ P2L2.IsPos χ m f ∧ P2L2.SameType cs ⊤
        (fixSp cs ((P2L2.prodL χ m f)⁻¹ * coxC χ))} = sing '' (Set.univ \ {bad}) := by
      ext f
      constructor
      · rintro ⟨hf, hp, ht⟩
        obtain ⟨j, rfl⟩ := (face f).mp ⟨hf, ht⟩
        exact ⟨j, ⟨Set.mem_univ _, (positive j).mp hp⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hf, ht⟩ := (face {j}).mpr ⟨j, rfl⟩
        exact ⟨hf, (positive j).mpr hj.2, ht⟩
    rw [eqset, Set.ncard_image_of_injective _ inj, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ bad)]
    simp [hl]

theorem three_identities_rank_one {μ} (hμ : P2T1.IsMobius cs μ) (hr : Fintype.card B = 1)
    (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X) (m : ℕ) :
    P2T1.Kpos cs χ X m * P2T1.cardN cs X =
      P2T1.chiX cs μ X ((m : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X ∧
    (P2L3.Fall cs χ X m : ℤ) * P2T1.cardN cs X =
      (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * P2L2.hC χ) - 1) * P2T1.cardWX cs X ∧
    (P2L2.Fpos cs χ X m : ℤ) * P2T1.cardN cs X =
      (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (1 - (m : ℤ) * P2L2.hC χ) * P2T1.cardWX cs X := by
  by_cases hx : X = ⊥
  · subst X
    exact three_identities_bot cs χ hμ m
  have ht : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ)) = 1 := by
    rw [finrank_top, Module.finrank_finsupp_self, hr]
  have he : X = ⊤ := by
    by_contra hn
    have h₀ := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hx)
    have h₁ := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)
    rw [ht] at h₁
    simp only [finrank_bot] at h₀
    omega
  subst X
  obtain ⟨_, _, _, ho, hw⟩ := rank_one_data cs χ hr
  refine ⟨chain_identity_rank_one_top cs χ hμ hr m, ?_⟩
  rw [(face_counts_rank_one_top cs χ hr m).1, (face_counts_rank_one_top cs χ hr m).2,
    (stabilizers_top cs).1, (stabilizers_top cs).2, ht, chiX_line cs χ hμ hX ht, chiX_line cs χ hμ hX ht,
    hw, ho]
  push_cast
  constructor <;> ring

end Coxeter

section Polynomial

open Polynomial

/-- A two-sided integer matrix power has a rational polynomial in each entry
when its difference from the identity is nilpotent.  The inverse is taken over ℤ. -/
private theorem power_polynomial {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (hnil : IsNilpotent (A - 1)) (i j : I) :
    ∃ p : Polynomial ℚ, ∀ m : ℕ,
      p.eval (m : ℚ) = ((A ^ m) i j : ℤ) ∧ p.eval (-(m : ℚ)) = ((A⁻¹ ^ m) i j : ℤ) := by
  let N := A - 1
  let F (x : ℤ) (k : ℕ) : Matrix I I ℤ :=
    ∑ l ∈ Finset.range (k + 1), Ring.choose x l • N ^ l
  have base (x : ℤ) : F x 0 = 1 := by simp [F]
  have next (x : ℤ) (k : ℕ) :
      F x (k + 1) = F x k + Ring.choose x (k + 1) • N ^ (k + 1) := by
    exact Finset.sum_range_succ _ _
  have atZero (k : ℕ) : F 0 k = 1 := by
    induction k with
    | zero => exact base 0
    | succ k ih => simp [next, ih]
  have pascal (x : ℤ) (k : ℕ) :
      F (x + 1) k + Ring.choose x k • N ^ (k + 1) = F x k * (N + 1) := by
    induction k with
    | zero => simp [base, add_comm]
    | succ k ih =>
      simp only [next, add_mul]
      rw [← ih]
      simp only [mul_add, mul_one, smul_mul_assoc, ← pow_succ, Ring.choose_succ_succ, add_smul]
      abel
  have hA : N + 1 = A := sub_add_cancel _ _
  have hu : IsUnit A := hA ▸ hnil.isUnit_add_one
  obtain ⟨k, hk⟩ := hnil
  have hn : N ^ (k + 1) = 0 := by rw [pow_succ, show N ^ k = 0 from hk, zero_mul]
  have step (x : ℤ) : F (x + 1) k = F x k * A := by
    simpa only [hn, smul_zero, add_zero, hA] using pascal x k
  have pos (m : ℕ) : F (m : ℤ) k = A ^ m := by
    induction m with
    | zero => simpa using atZero k
    | succ m ih => rw [Nat.cast_succ, step, ih, pow_succ]
  have neg (m : ℕ) : F (-(m : ℤ)) k = A⁻¹ ^ m := by
    induction m with
    | zero => simpa using atZero k
    | succ m ih =>
      have hs := step (-((m : ℤ) + 1))
      rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring, ih] at hs
      rw [Nat.cast_succ, pow_succ, hs, Matrix.mul_nonsing_inv_cancel_right]
      exact A.isUnit_iff_isUnit_det.mp hu
  have ev (x : ℤ) (l : ℕ) :
      (Ring.choose (X : Polynomial ℚ) l).eval (x : ℚ) = (Ring.choose x l : ℤ) := by
    calc
      _ = Ring.choose (x : ℚ) l := by
        simpa using Ring.map_choose (evalRingHom (x : ℚ)) (X : Polynomial ℚ) l
      _ = _ := (Ring.map_choose (Int.castRingHom ℚ) x l).symm
  have entry (n : ℕ) : ∃ p : Polynomial ℚ, ∀ x : ℤ, p.eval (x : ℚ) = (F x n i j : ℤ) := by
    induction n with
    | zero => exact ⟨C (((1 : Matrix I I ℤ) i j : ℤ) : ℚ), fun x => by simp [base]⟩
    | succ l ih =>
      obtain ⟨p, hp⟩ := ih
      refine ⟨p + Ring.choose X (l + 1) * C (((N ^ (l + 1)) i j : ℤ) : ℚ), fun x => ?_⟩
      rw [eval_add, eval_mul, eval_C, hp, ev, next, Matrix.add_apply, Matrix.smul_apply]
      simp
  obtain ⟨p, hp⟩ := entry k
  exact ⟨p, fun m => ⟨by simpa [pos] using hp (m : ℤ), by simpa [neg] using hp (-(m : ℤ))⟩⟩

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

open Classical in
omit [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W] in
private theorem strict_power_support {I : Type} [Fintype I] [DecidableEq I]
    (v : I → W) (hv : Function.Injective v) (A : Matrix I I ℤ)
    (hA : ∀ i j, A i j = if absOrd cs (v i) (v j) then 1 else 0) :
    ∀ (k : ℕ) (i j : I), reflLen cs (v j) < reflLen cs (v i) + k → ((A-1)^k) i j=0 := by
  let r (i : I) := reflLen cs (v i)
  have strict {i j : I} (hne : i ≠ j) (h : absOrd cs (v i) (v j)) : r i < r j := by
    have hn : r i ≠ r j := fun he => hne (hv (eq_of_absOrd_of_eq_length cs h he))
    change reflLen cs (v i) ≠ reflLen cs (v j) at hn
    unfold absOrd at h
    dsimp only [r]
    omega
  let N := A - 1
  have support (k : ℕ) (i j : I) (hlt : r j < r i + k) : (N ^ k) i j = 0 := by
    induction k generalizing i j with
    | zero =>
      have hne : i ≠ j := by rintro rfl; omega
      simp [hne]
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro t _
      by_cases ht : r t < r j
      · rw [ih i t (by omega), zero_mul]
      · suffices hz : N t j = 0 by rw [hz, mul_zero]
        by_cases he : t = j
        · subst t
          simp [N, hA, absOrd_self]
        · have ho : ¬ absOrd cs (v t) (v j) := fun h => ht (strict he h)
          simp [N, hA, he, ho]
  exact support

open Classical in
omit [DecidableEq B] [DecidableEq W] in
private theorem absOrd_nilpotent {I : Type} [Fintype I] [DecidableEq I]
    (v : I → W) (hv : Function.Injective v) (A : Matrix I I ℤ)
    (hA : ∀ i j, A i j = if absOrd cs (v i) (v j) then 1 else 0) :
    IsNilpotent (A - 1) := by
  refine ⟨Fintype.card B + 1, ?_⟩
  ext i j
  apply strict_power_support cs v hv A hA
  have hb : reflLen cs (v j) + Module.finrank ℝ (fixSp cs (v j)) = Fintype.card B :=
    F9.carter_reflLength_add_finrank_ker cs (v j)
  omega

open Classical in
private theorem weighted_zeta_polynomial {I : Type} [Fintype I] [DecidableEq I]
    (v : I → W) (hv : Function.Injective v) (A : Matrix I I ℤ)
    (hA : ∀ i j, A i j = if absOrd cs (v i) (v j) then 1 else 0) (keep : I → I → Prop) :
    ∃ p : Polynomial ℚ, ∀ m : ℕ,
      p.eval (m : ℚ) = (∑ i, ∑ j, if keep i j then (A ^ m) i j else 0 : ℤ) ∧
      p.eval (-(m : ℚ)) = (∑ i, ∑ j, if keep i j then (A⁻¹ ^ m) i j else 0 : ℤ) := by
  classical
  choose q hq using power_polynomial A (absOrd_nilpotent cs v hv A hA)
  refine ⟨∑ i, ∑ j, if keep i j then q i j else 0, fun m => ⟨?_, ?_⟩⟩
  all_goals
    simp only [eval_finsetSum, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : keep i j <;> simp [h, (hq i j m).1, (hq i j m).2]

theorem Kpos_Kneg_polynomial (X : Submodule ℝ (B →₀ ℝ)) :
    ∃ p : Polynomial ℚ, ∀ m : ℕ,
      p.eval (m : ℚ) = P2T1.Kpos cs χ X m ∧ p.eval (-(m : ℚ)) = P2L2.Kneg cs χ X m := by
  classical
  obtain ⟨p, hp⟩ := weighted_zeta_polynomial cs (fun u : P2L2.NCt χ => u.val) Subtype.val_injective
    (P2L2.zeta1 χ) (fun _ _ => rfl)
    (fun u w => P2L2.SameType cs X (fixSp cs u.val) ∧ w.val = coxC χ)
  refine ⟨p, fun m => ⟨?_, ?_⟩⟩
  · rw [(hp m).1]
    unfold P2T1.Kpos
    congr!
  · rw [(hp m).2]
    unfold P2L2.Kneg
    congr!

omit [Fintype B] [DecidableEq B] [DecidableEq W] in
theorem chiX_polynomial (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ)) :
    ∃ p : Polynomial ℚ, ∀ t : ℤ, p.eval (t : ℚ) = P2T1.chiX cs μ X t := by
  classical
  have hfin : {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite := by
    apply (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, fixSp cs t)).subset
    intro Y hY
    obtain ⟨A, _, ha⟩ := hY.1
    exact ⟨A, ha.symm⟩
  refine ⟨∑ Y ∈ hfin.toFinset, C ((μ X Y : ℤ) : ℚ) * Polynomial.X ^ Module.finrank ℝ Y, ?_⟩
  intro t
  have hχ : P2T1.chiX cs μ X t = ∑ Y ∈ hfin.toFinset, μ X Y * t ^ Module.finrank ℝ Y := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro Y _
    exact hfin.mem_toFinset.symm
  simp [hχ, eval_finsetSum]

private theorem poly_eq_of_positive {p q : Polynomial ℚ}
    (h : ∀ m : ℕ, 1 ≤ m → p.eval (m : ℚ) = q.eval (m : ℚ)) : p = q := by
  have hi : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℚ)) := by
    intro n m he
    have hnm := (Nat.cast_injective (R := ℚ)) he
    omega
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact h (n + 1) (by omega)

private theorem continue_identity (plus minus : ℕ → ℤ) (f : ℤ → ℤ) (l r d s : ℤ)
    (hp : ∃ p : Polynomial ℚ, ∀ m : ℕ,
      p.eval (m : ℚ) = plus m ∧ p.eval (-(m : ℚ)) = minus m)
    (hf : ∃ q : Polynomial ℚ, ∀ x : ℤ, q.eval (x : ℚ) = f x)
    (h : ∀ m : ℕ, 1 ≤ m → plus m * l = f ((m : ℤ) * d + s) * r) (m : ℕ) :
    minus m * l = f (s - (m : ℤ) * d) * r := by
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hf
  let Q := q.comp (Polynomial.X * C (d : ℚ) + C (s : ℚ)) * C (r : ℚ)
  have hQ (z : ℤ) : Q.eval (z : ℚ) = ((f (z * d + s) * r : ℤ) : ℚ) := by
    simp only [Q, eval_mul, eval_C, eval_comp, eval_add, eval_X, Int.cast_mul]
    rw [← Int.cast_mul, ← Int.cast_add, hq]
  have heq : p * C (l : ℚ) = Q := by
    apply poly_eq_of_positive
    intro a ha
    calc
      _ = ((plus a * l : ℤ) : ℚ) := by simp [(hp a).1]
      _ = _ := by rw [h a ha]; simpa using (hQ (a : ℤ)).symm
  have hv : ((minus m * l : ℤ) : ℚ) = ((f (s - (m : ℤ) * d) * r : ℤ) : ℚ) := calc
    _ = (p * C (l : ℚ)).eval (-(m : ℚ)) := by simp [(hp m).2]
    _ = Q.eval (-(m : ℚ)) := congrArg _ heq
    _ = _ := by simpa [sub_eq_add_neg, add_comm] using hQ (-(m : ℤ))
  exact_mod_cast hv

theorem Kneg_of_chain_identity {μ} {X : Submodule ℝ (B →₀ ℝ)}
    (h : ∀ m : ℕ, 1 ≤ m → P2T1.Kpos cs χ X m * P2T1.cardN cs X =
      P2T1.chiX cs μ X ((m : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X) (m : ℕ) :
    P2L2.Kneg cs χ X m * P2T1.cardN cs X =
      P2T1.chiX cs μ X (1 - (m : ℤ) * P2L2.hC χ) * P2T1.cardWX cs X :=
  continue_identity _ _ _ _ _ _ _ (Kpos_Kneg_polynomial cs χ X) (chiX_polynomial cs μ X) h m

theorem positive_faces_of_chain_identity (h₂ : P2L2.LEM2) (hirr : F26.IsIrreducible M)
    {μ} {X : Submodule ℝ (B →₀ ℝ)}
    (h : ∀ m : ℕ, 1 ≤ m → P2T1.Kpos cs χ X m * P2T1.cardN cs X =
      P2T1.chiX cs μ X ((m : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X) (m : ℕ) (hm : 1 ≤ m) :
    (P2L2.Fpos cs χ X m : ℤ) * P2T1.cardN cs X =
      (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (1 - (m : ℤ) * P2L2.hC χ) * P2T1.cardWX cs X := by
  rw [h₂ B W M cs χ hirr X m hm, mul_assoc, Kneg_of_chain_identity cs χ h m, mul_assoc]

omit [Fintype W] [DecidableEq W] in
theorem gU_empty : P2L3.gU χ ∅ = coxC χ := by
  have extract (D : Multiset W) (l : List W) (h : D = ↑l) (c) : D.noncommProd c = l.prod := by
    subst D
    exact Multiset.noncommProd_coe _ _
  have prod (S : Finset B) (c) :
      (S.toList.map cs.simple).prod = S.noncommProd cs.simple c := by
    unfold Finset.noncommProd
    exact (extract _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _).symm
  unfold P2L3.gU coxC F16.Bicolouring.prod
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  congr 1 <;> apply prod

section Parabolic

open Classical

variable (X : Submodule ℝ (B →₀ ℝ))

set_option quotPrecheck false in
local notation "Kpar" => (fun (U : Finset B) (m : ℕ) =>
  ∑ u : P2L3.NCU χ U, ∑ w : P2L3.NCU χ U,
    ite (P2L2.SameType cs X (fixSp cs (Subtype.val u)) ∧ Subtype.val w = P2L3.gU χ U)
      ((P2L3.zetaU χ U ^ m) u w) (0 : ℤ))

theorem parabolic_empty_count (m : ℕ) : Kpar ∅ m = P2T1.Kpos cs χ X m := by
  let count (g : W) : ℤ :=
    let I := {w : W // absOrd cs w g}
    let A : Matrix I I ℤ := fun u w => if absOrd cs u.val w.val then 1 else 0
    ∑ u : I, ∑ w : I, if P2L2.SameType cs X (fixSp cs u.val) ∧ w.val = g then (A ^ m) u w else 0
  change count (P2L3.gU χ ∅) = count (coxC χ)
  rw [gU_empty]

private theorem KnegU_empty (m : ℕ) : P2L3.KnegU cs χ ∅ X m = P2L2.Kneg cs χ X m := by
  let count (g : W) : ℤ :=
    let I := {w : W // absOrd cs w g}
    let A : Matrix I I ℤ := fun u w => if absOrd cs u.val w.val then 1 else 0
    ∑ u : I, ∑ w : I, if P2L2.SameType cs X (fixSp cs u.val) ∧ w.val = g then (A⁻¹ ^ m) u w else 0
  change count (P2L3.gU χ ∅) = count (coxC χ)
  rw [gU_empty]

omit [DecidableEq B] [Fintype W] [DecidableEq W] in
theorem FU_empty (m : ℕ) : P2L3.FU cs χ ∅ X m = P2L2.Fpos cs χ X m := by
  have pos (f : Finset (Fin (P2L2.word χ m).length)) : P2L3.endRefl χ m f = ∅ ↔ P2L2.IsPos χ m f := by
    constructor
    · intro he k hk
      have hn : ¬ (((P2L2.word χ m).get k).1 = 0 ∨
          ((P2L2.word χ m).get k).1 = m * P2L2.hC χ + 1) := by
        intro hend
        have hmem : ((P2L2.word χ m).get k).2 ∈ P2L3.endRefl χ m f := ⟨k, hk, hend, rfl⟩
        exact (show _ ∈ (∅ : Set W) from he ▸ hmem)
      exact not_or.mp hn
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro t ⟨k, hk, hend, _⟩
      exact hend.elim (h k hk).1 (h k hk).2
  unfold P2L3.FU P2L2.Fpos
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Finset.coe_empty, Set.image_empty, pos]
  tauto

theorem LEM2_of_LEM3I (h₃ : P2L3.LEM3I) : P2L2.LEM2 := by
  intro B W _ _ _ _ M cs χ hirr X m hm
  classical
  have he := (h₃ B W M cs χ hirr X m hm).1 (∅ : Finset B)
  simpa only [FU_empty, KnegU_empty, P2L3.sU, Finset.card_empty, add_zero] using he

theorem parabolic_chain_polynomial (b : Finset B → ℤ) :
    ∃ p : Polynomial ℚ, ∀ m : ℕ,
      p.eval (m : ℚ) = (∑ U, b U * Kpar U m : ℤ) ∧
      p.eval (-(m : ℚ)) = (∑ U, b U * P2L3.KnegU cs χ U X m : ℤ) := by
  classical
  have hU (U : Finset B) : ∃ p : Polynomial ℚ, ∀ m : ℕ,
      p.eval (m : ℚ) = Kpar U m ∧ p.eval (-(m : ℚ)) = P2L3.KnegU cs χ U X m := by
    obtain ⟨p, hp⟩ := weighted_zeta_polynomial cs (fun u : P2L3.NCU χ U => u.val)
      Subtype.val_injective (P2L3.zetaU χ U) (fun _ _ => rfl)
      (fun u w => P2L2.SameType cs X (fixSp cs u.val) ∧ w.val = P2L3.gU χ U)
    refine ⟨p, fun m => ⟨?_, ?_⟩⟩
    · rw [(hp m).1]
      congr!
    · rw [(hp m).2]
      unfold P2L3.KnegU
      congr!
  choose q hq using hU
  refine ⟨∑ U, C (b U : ℚ) * q U, fun m => ⟨?_, ?_⟩⟩
  all_goals
    simp only [eval_finsetSum, eval_mul, eval_C, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro U _
    simp [(hq U m).1, (hq U m).2]

theorem all_faces_of_parabolic_identity (h₃ : P2L3.LEM3I) (hirr : F26.IsIrreducible M) {μ}
    (h : ∀ m : ℕ, 1 ≤ m →
      (∑ U, P2L3.sU (Module.finrank ℝ X) U * Kpar U m) * P2T1.cardN cs X =
        (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X ((m : ℤ) * P2L2.hC χ - 1) * P2T1.cardWX cs X)
    (m : ℕ) (hm : 1 ≤ m) :
    (P2L3.Fall cs χ X m : ℤ) * P2T1.cardN cs X =
      (-1) ^ Module.finrank ℝ X * P2T1.chiX cs μ X (-((m : ℤ) * P2L2.hC χ) - 1) *
        P2T1.cardWX cs X := by
  have hh := continue_identity _ _ _ (P2T1.cardN cs X)
    ((-1) ^ Module.finrank ℝ X * P2T1.cardWX cs X) (P2L2.hC χ) (-1)
    (parabolic_chain_polynomial cs χ X (P2L3.sU (Module.finrank ℝ X))) (chiX_polynomial cs μ X)
    (fun a ha => by simpa only [sub_eq_add_neg, mul_left_comm, mul_assoc] using h a ha) m
  rw [(h₃ B W M cs χ hirr X m hm).2]
  simpa only [sub_eq_add_neg, add_comm, mul_left_comm, mul_assoc] using hh

private theorem poly_eq_of_negative_even {p q : Polynomial ℚ}
    (h : ∀ m : ℕ, 1 ≤ m → p.eval (-((2 * m : ℕ) : ℚ)) = q.eval (-((2 * m : ℕ) : ℚ))) : p = q := by
  have hi : Function.Injective (fun n : ℕ => -((2 * (n + 1) : ℕ) : ℚ)) := by
    intro n m he
    have hnm := (Nat.cast_injective (R := ℚ)) (neg_inj.mp he)
    omega
  apply p.eq_of_infinite_eval_eq q
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  exact h (n + 1) (by omega)

local notation "sX" => P2L3.sU (Module.finrank ℝ X)

local notation "hZ" => (P2L2.hC χ : ℤ)

local notation "εX" => ((-1 : ℤ) ^ Module.finrank ℝ X)

local notation "allPar" => (fun a : ℕ => ∑ U : Finset B, sX U * Kpar U a)

local notation "markedFaces" => (fun a : ℕ =>
  ∑ U : Finset B, (Finset.card U : ℤ) * (P2L3.FU cs χ U X a : ℤ))

/-- With the parameter of the chain polynomial, the rotation zero is at positive 2/h. -/
theorem rotation_zero (h₃ : P2L3.LEM3I) (hirr : F26.IsIrreducible M) (hne : X ≠ ⊥)
    {A : Polynomial ℚ}
    (hA : ∀ m : ℕ, A.eval (-(m : ℚ)) = (∑ U, sX U * P2L3.KnegU cs χ U X m : ℤ))
    (hrot : ∀ b : ℕ, 1 ≤ b →
      2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X (2 * b) : ℤ) =
        (((2 * b : ℕ) : ℤ) * hZ + 2) * markedFaces (2 * b)) :
    A.eval (2 / (P2L2.hC χ : ℚ)) = 0 := by
  obtain ⟨R, hR⟩ := parabolic_chain_polynomial cs χ X (fun U => (U.card : ℤ) * sX U)
  let d : ℚ := P2L2.hC χ
  let k : ℚ := Module.finrank ℝ X
  have hpol : C (2 * k) * A = (2 - Polynomial.X * C d) * R := by
    apply poly_eq_of_negative_even
    intro b hb
    let m := 2 * b
    have hm : 1 ≤ m := by dsimp [m]; omega
    have hh := hrot b hb
    change 2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X m : ℤ) = ((m : ℤ) * hZ + 2) *
      ∑ U : Finset B, (U.card : ℤ) * (P2L3.FU cs χ U X m : ℤ) at hh
    have h₃m := h₃ B W M cs χ hirr X m hm
    rw [h₃m.2] at hh
    simp_rw [h₃m.1, ← mul_assoc] at hh
    change (C (2 * k) * A).eval (-(m : ℚ)) = ((2 - Polynomial.X * C d) * R).eval (-(m : ℚ))
    simp only [eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, hA, (hR m).2, neg_mul, sub_neg_eq_add]
    change 2 * (Module.finrank ℝ X : ℚ) * _ = (2 + (m : ℚ) * (P2L2.hC χ : ℚ)) * _
    rw [add_comm (2 : ℚ)]
    exact_mod_cast hh
  have hd : d ≠ 0 := by
    have h : 0 < P2L2.hC χ := orderOf_pos _
    dsimp only [d]
    exact_mod_cast h.ne'
  have hk : k ≠ 0 := by
    have h := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
    have h' : 0 < Module.finrank ℝ X := by simpa using h
    dsimp only [k]
    exact_mod_cast h'.ne'
  have hz := congrArg (Polynomial.eval (2 / d)) hpol
  simp only [eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, div_mul_cancel₀ _ hd,
    sub_self, zero_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hk)

variable (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)

local notation "charX" => P2T1.chiX cs μ X

local notation "nX" => P2T1.cardN cs X

local notation "wX" => P2T1.cardWX cs X

local notation "defect" => (fun a : ℕ =>
  P2T1.Kpos cs χ X a * nX - charX ((a : ℤ) * hZ + 1) * wX)

/-- The induction step of Appendix P5 after chain splitting and comparison on proper
parabolics. Only a split with one additional chain member is needed. -/
theorem identities_of_rank_step (hirr : F26.IsIrreducible M) (hμ : P2T1.IsMobius cs μ)
    (hX : P2T1.IsFlat cs X) (hne : X ≠ ⊥) (h₃ : P2L3.LEM3I)
    (hsplit : 2 ≤ Module.finrank ℝ X → ∀ a : ℕ, 1 ≤ a → defect (a + 1) = defect a + defect 1)
    (hproper : ∀ a : ℕ, 1 ≤ a →
      (∑ U ∈ Finset.univ.erase (∅ : Finset B), sX U * Kpar U a) * nX =
        εX * (charX ((a : ℤ) * hZ - 1) - charX ((a : ℤ) * hZ + 1)) * wX)
    (hrot : ∀ b : ℕ, 1 ≤ b → 2 * (Module.finrank ℝ X : ℤ) * (P2L3.Fall cs χ X (2 * b) : ℤ) =
      (((2 * b : ℕ) : ℤ) * hZ + 2) * markedFaces (2 * b)) (m : ℕ) (hm : 1 ≤ m) :
    P2T1.Kpos cs χ X m * nX = charX ((m : ℤ) * hZ + 1) * wX ∧
    (P2L3.Fall cs χ X m : ℤ) * nX = εX * charX (-((m : ℤ) * hZ) - 1) * wX ∧
    (P2L2.Fpos cs χ X m : ℤ) * nX = εX * charX (1 - (m : ℤ) * hZ) * wX := by
  let t := defect 1
  have lin (a : ℕ) (ha : 1 ≤ a) : defect a = (a : ℤ) * t := by
    by_cases hk : 2 ≤ Module.finrank ℝ X
    · induction a, ha using Nat.le_induction with
      | base => simp [t]
      | succ a ha ih => rw [hsplit hk a ha, ih, Nat.cast_succ, add_mul, one_mul]
    · have hpos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hne)
      simp only [finrank_bot] at hpos
      have hone : Module.finrank ℝ X = 1 := by omega
      dsimp only [t]
      rw [Kpos_line cs χ hone a, chiX_line cs χ hμ hX hone, chiX_line cs χ hμ hX hone]
      ring
  have compare (a : ℕ) (ha : 1 ≤ a) :
      allPar a * nX = εX * charX ((a : ℤ) * hZ - 1) * wX + εX * (a : ℤ) * t := by
    have he := Finset.sum_erase_add (Finset.univ : Finset (Finset B))
      (fun U => sX U * Kpar U a) (Finset.mem_univ (∅ : Finset B))
    have hsign : sX (∅ : Finset B) = εX := by simp [P2L3.sU]
    rw [parabolic_empty_count cs χ X a, hsign] at he
    rw [show allPar a = _ from he.symm, add_mul, hproper a ha]
    have hd := lin a ha
    linear_combination (norm := ring_nf) εX * hd
  obtain ⟨A, hA⟩ := parabolic_chain_polynomial cs χ X sX
  obtain ⟨Q, hQ⟩ := chiX_polynomial cs μ X
  let d : ℚ := P2L2.hC χ
  let e : ℚ := εX
  have heq : A * C (nX : ℚ) =
      C e * Q.comp (Polynomial.X * C d - 1) * C (wX : ℚ) + C e * Polynomial.X * C (t : ℚ) := by
    apply poly_eq_of_positive
    intro a ha
    have hc := hQ ((a : ℤ) * hZ - 1)
    push_cast at hc
    simp only [eval_mul, eval_C, eval_add, eval_comp, eval_sub, eval_X, eval_one, (hA a).1]
    rw [show d = (P2L2.hC χ : ℚ) from rfl, hc]
    dsimp only [e]
    exact_mod_cast compare a ha
  have hd : d ≠ 0 := by
    have h : 0 < P2L2.hC χ := orderOf_pos _
    dsimp only [d]
    exact_mod_cast h.ne'
  have hz := rotation_zero cs χ X h₃ hirr hne (fun a => (hA a).2) hrot
  change A.eval (2 / d) = 0 at hz
  have hχ : Q.eval 1 = 0 := by
    simpa only [Int.cast_one, chiX_one cs χ hμ hX hne, Int.cast_zero] using hQ 1
  have hv := congrArg (Polynomial.eval (2 / d)) heq
  simp only [eval_mul, eval_C, eval_add, eval_comp, eval_sub, eval_X, eval_one,
    div_mul_cancel₀ _ hd, show (2 : ℚ) - 1 = 1 by norm_num, hχ, hz, zero_mul,
    mul_zero, zero_add] at hv
  have he : e ≠ 0 := by
    dsimp [e]
    positivity
  have hzero : t = 0 := by
    have ht := (mul_eq_zero.mp hv.symm).resolve_left
      (mul_ne_zero he (div_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hd))
    exact_mod_cast ht
  have chain (a : ℕ) (ha : 1 ≤ a) : P2T1.Kpos cs χ X a * nX = charX ((a : ℤ) * hZ + 1) * wX :=
    sub_eq_zero.mp (by simpa only [hzero, mul_zero] using lin a ha)
  have par (a : ℕ) (ha : 1 ≤ a) : allPar a * nX = εX * charX ((a : ℤ) * hZ - 1) * wX := by
    simpa only [hzero, mul_zero, add_zero] using compare a ha
  exact ⟨chain m hm, all_faces_of_parabolic_identity cs χ X h₃ hirr par m hm,
    positive_faces_of_chain_identity cs χ (LEM2_of_LEM3I h₃) hirr chain m hm⟩

end Parabolic

end Polynomial

open Classical in
/-- The remaining rank-induction and rotation statements for nonzero flats of
systems of rank at least two.  The empty endpoint class in Lemma 3(i) supplies Lemma 2. -/
theorem theorem1_of_split_parabolics_rotation (h₃ : P2L3.LEM3I)
    (geometry : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 2 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → X ≠ ⊥ →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := 2 ≤ k → ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      let EvenRotation : Prop := ∀ b : ℕ, 1 ≤ b → 2 * (k : ℤ) * (P2L3.Fall cs χ X (2 * b) : ℤ) =
        (((2 * b : ℕ) : ℤ) * h + 2) *
          ∑ U : Finset B, (U.card : ℤ) * (P2L3.FU cs χ U X (2 * b) : ℤ)
      ChainSplit ∧ ProperParabolicSum ∧ EvenRotation) :
    P2T1.THM1 := by
  let AtRank (n k : ℕ) : Prop :=
    ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → Fintype.card B = n →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → Module.finrank ℝ X = k →
      ∀ m : ℕ, 1 ≤ m →
        P2T1.Kpos cs χ X m * P2T1.cardN cs X =
          P2T1.chiX cs μ X ((m : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X ∧
        (P2L3.Fall cs χ X m : ℤ) * P2T1.cardN cs X =
          (-1) ^ k * P2T1.chiX cs μ X (-((m : ℤ) * P2L2.hC χ) - 1) * P2T1.cardWX cs X ∧
        (P2L2.Fpos cs χ X m : ℤ) * P2T1.cardN cs X =
          (-1) ^ k * P2T1.chiX cs μ X (1 - (m : ℤ) * P2L2.hC χ) * P2T1.cardWX cs X
  have allRanks (n : ℕ) : ∀ k, AtRank n k := by
    induction n using Nat.strong_induction_on with
    | h n lowerRank =>
      intro k
      induction k using Nat.strong_induction_on with
      | h k lowerDimension =>
        intro B W _ _ _ _ _ M cs χ hirr hn μ hμ X hX hk m hm
        rw [← hk]
        by_cases hzero : X = ⊥
        · subst X
          exact three_identities_bot cs χ hμ m
        by_cases hone : Fintype.card B = 1
        · exact three_identities_rank_one cs χ hμ hone X hX m
        have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr hirr.1
        obtain ⟨hs, hp, hr⟩ := geometry B W M cs χ hirr (by omega) μ hμ X hX hzero (by
          intro B' W' _ _ _ _ _ M' cs' χ' hi' μ' hμ' Y hY hlt a ha
          rcases hlt with hr | ⟨hr, hd⟩
          · exact (lowerRank _ (hr.trans_eq hn) _ B' W' M' cs' χ' hi' rfl μ' hμ' Y hY rfl a ha).1
          · exact (lowerDimension _ (hd.trans_eq hk) B' W' M' cs' χ' hi' (hr.trans hn)
              μ' hμ' Y hY rfl a ha).1)
        exact identities_of_rank_step cs χ X μ hirr hμ hX hzero h₃ hs hp hr m hm
  intro B W _ _ _ _ _ M cs χ hirr μ hμ X hX m hm
  exact allRanks _ _ B W M cs χ hirr rfl μ hμ X hX rfl m hm

theorem period_blocks {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
    p.Nodup ∧ ∀ t, t ∈ p ↔ cs.IsReflection t := by
  classical
  let η : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let g := PRINTBR.coxC χ
  let L := F9.longest cs Set.univ
  let h := P2L2.hC χ
  let K := χ.prod true
  let J := χ.prod false
  let cls := F26.classList η
  let blocks (n : ℕ) := (List.range n).flatMap (fun j => P2L2.blk χ (j+1))
  let conjug (x t : W) := x*t*x⁻¹
  have classProd (e : Bool) : cs.wordProd (cls e) = χ.prod e :=
    (F26.Glue.prod_eq_wordProd_classList η e).symm
  have hK : K*K=1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) true
  have hJ : J*J=1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
  have hg : g⁻¹ = J*K := by
    change (K*J)⁻¹=J*K
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hK, inv_eq_of_mul_eq_one_right hJ]
  have invApp (a b : List B) : cs.leftInvSeq (a++b) =
      cs.leftInvSeq a ++ (cs.leftInvSeq b).map (conjug (cs.wordProd a)) := by
    induction a with
    | nil => simp [conjug]
    | cons i a ih =>
      simp only [List.cons_append, CoxeterSystem.leftInvSeq, ih, List.map_append, List.map_map,
        CoxeterSystem.wordProd_cons]
      congr 2
      apply List.map_congr_left
      intro t _
      change cs.simple i*(cs.wordProd a*t*(cs.wordProd a)⁻¹)*(cs.simple i)⁻¹ =
        (cs.simple i*cs.wordProd a)*t*(cs.simple i*cs.wordProd a)⁻¹
      group
  have invColour (e : Bool) (a : List B) (ha : ∀ i ∈ a, χ.colour i=e) :
      cs.leftInvSeq a = a.map cs.simple := by
    induction a with
    | nil => rfl
    | cons i a ih =>
      have hi := ha i List.mem_cons_self
      simp only [CoxeterSystem.leftInvSeq, List.map_cons, ih (fun j hj => ha j (List.mem_cons_of_mem _ hj)),
        List.cons.injEq, true_and, List.map_map]
      apply List.map_congr_left
      intro j hj
      change cs.simple i*cs.simple j*(cs.simple i)⁻¹=cs.simple j
      rw [(χ.comm i j (hi.trans (ha j (List.mem_cons_of_mem _ hj)).symm)).eq, mul_inv_cancel_right]
  have invCls (e : Bool) : cs.leftInvSeq (cls e) = (cls e).map cs.simple :=
    invColour e _ fun i hi => (F26.Glue.mem_classList η e i).mp hi
  have kcomm (i : B) (hi : i ∈ cls true) : Commute (cs.simple i) K := by
    have point := (F26.Glue.mem_classList η true i).mp hi
    have aux (l : List B) (hl : ∀ j ∈ l, χ.colour j=true) : Commute (cs.simple i) (cs.wordProd l) := by
      induction l with
      | nil => simp
      | cons j l ih =>
        rw [cs.wordProd_cons]
        exact (χ.comm i j (point.trans (hl j List.mem_cons_self).symm)).mul_right
          (ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)))
    rw [show K=cs.wordProd (cls true) from (classProd true).symm]
    exact aux _ fun j hj => (F26.Glue.mem_classList η true j).mp hj
  have second : (cs.leftInvSeq (cls true)).map (conjug (cs.wordProd (cls false))) = P2L2.blk χ 2 := by
    rw [invCls, classProd]
    change ((cls true).map cs.simple).map (conjug J) =
      ((cls true).map cs.simple).map (fun t => g⁻¹*t*g)
    simp only [List.map_map]
    apply List.map_congr_left
    intro i hi
    change J*cs.simple i*J⁻¹=g⁻¹*cs.simple i*(K*J)
    rw [hg, inv_eq_of_mul_eq_one_right hJ]
    calc
      _ = J*(cs.simple i*(K*K))*J := by rw [hK, mul_one]
      _ = _ := by rw [← mul_assoc (cs.simple i) K K, (kcomm i hi).eq]; group
  have invPair : cs.leftInvSeq (cls false ++ cls true) = P2L2.blk χ 1 ++ P2L2.blk χ 2 := by
    rw [invApp, second, invCls]
    rfl
  have prodPair : cs.wordProd (cls false ++ cls true) = g⁻¹ := by
    rw [cs.wordProd_append, classProd, classProd, hg]
  have shift (n : ℕ) : blocks (n+2) =
      (P2L2.blk χ 1 ++ P2L2.blk χ 2) ++ (blocks n).map (conjug g⁻¹) := by
    dsimp only [blocks]
    rw [Nat.add_comm n 2, List.range_add]
    have first : (List.range 2).flatMap (fun j => P2L2.blk χ (j+1)) = P2L2.blk χ 1 ++ P2L2.blk χ 2 := by
      simp [show List.range 2 = [0,1] from rfl]
    rw [List.flatMap_append, first, List.map_flatMap, List.flatMap_map]
    apply congrArg ((P2L2.blk χ 1 ++ P2L2.blk χ 2) ++ ·)
    apply List.flatMap_congr
    intro i _
    change P2L2.blk χ (2+i+1) = (P2L2.blk χ (i+1)).map (conjug g⁻¹)
    rw [show 2+i+1=i+1+2 by omega, P2L2.blk]
    simp [conjug, g]
  have words (n : ℕ) : blocks n = cs.leftInvSeq (F26.awList η false n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | n
      · rfl
      rcases n with _ | n
      · change P2L2.blk χ 1 ++ [] = cs.leftInvSeq (cls false ++ [])
        rw [List.append_nil, List.append_nil, invCls]
        rfl
      · have wa : F26.awList η false (n+2) = (cls false ++ cls true) ++ F26.awList η false n := by
          simp only [F26.awList, Bool.not_false, Bool.not_true, List.append_assoc, cls]
        rw [wa, invApp, invPair, prodPair, shift, ih n (by omega)]
  have longest : cs.wordProd (F26.awList η false h)=L := by
    rw [F26.Glue.wordProd_awList]
    exact (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2
  change (blocks h).Nodup ∧ ∀ t, t ∈ blocks h ↔ cs.IsReflection t
  rw [words]
  refine ⟨(F26.hred cs hirr η false).nodup_leftInvSeq, ?_⟩
  intro t
  refine ⟨cs.isReflection_of_mem_leftInvSeq _, fun ht => ?_⟩
  apply F2.CoxParabolic.mem_leftInvSeq_of_isLeftInversion
  rw [longest]
  exact ⟨ht, lt_of_le_of_ne ((F9.Glue.longest_univ_spec cs).2.2.2.1 _) (ht.length_mul_right_ne L)⟩

private theorem reflection_iff_one {B W : Type} [Fintype B] [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (r : W) : cs.IsReflection r ↔ PRINTBR.reflLen cs r=1 := by
  constructor
  · intro hr
    have hi := F9.Carter.reflLength_le_length cs [r] (w := r)
      (fun s hs => (List.mem_singleton.mp hs) ▸ hr) (by simp)
    have ne : r ≠ 1 := by
      rintro rfl
      have hn := hr.length_mul_right_ne (1 : W)
      exact hn (by simp)
    have lo : PRINTBR.reflLen cs r ≠ 0 := fun h => ne (HXP2T1Aux.eq_one_of_length_zero cs h)
    change PRINTBR.reflLen cs r ≤ 1 at hi
    omega
  · intro hr
    obtain ⟨l, hlen, href, hprod⟩ := F9.Carter.exists_list_reflLength cs r
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hr)
    rw [List.prod_singleton] at hprod
    exact hprod ▸ href t List.mem_cons_self

private theorem two_colours {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (hn : Fintype.card B=2) : ∃ i j : B, χ.colour i=true ∧ χ.colour j=false ∧
      (∀ x : B, x=i ∨ x=j) := by
  classical
  obtain ⟨a,b,ne,pair⟩ := Finset.card_eq_two.mp (show (Finset.univ : Finset B).card=2 from hn)
  have both (x : B) : x=a ∨ x=b := by
    have hx : x ∈ ({a,b} : Finset B) := pair ▸ Finset.mem_univ x
    simpa using hx
  letI : Nontrivial B := ⟨⟨a,b,ne⟩⟩
  obtain ⟨c, adj⟩ := hirr.2.preconnected.exists_adj_of_nontrivial a
  have cb : c=b := (both c).resolve_left (fun he => adj.ne he.symm)
  have diff := F26.Glue.colour_ne_of_adj (cs := cs) (⟨χ.colour, χ.comm⟩ : F26.Bicolouring cs) (cb ▸ adj)
  change χ.colour a ≠ χ.colour b at diff
  cases ha : χ.colour a <;> cases hb : χ.colour b
  · exact (diff (ha.trans hb.symm)).elim
  · exact ⟨b,a,hb,ha,fun x => (both x).symm⟩
  · exact ⟨a,b,ha,hb,both⟩
  · exact (diff (ha.trans hb.symm)).elim

private theorem dihedral_blocks {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (hn : Fintype.card B=2) (j : ℕ) :
    P2L2.blk χ (j+1) = [(PRINTBR.coxC χ)⁻¹ ^ j * χ.prod false] := by
  obtain ⟨s,t,hs,ht,all⟩ := two_colours cs χ hirr hn
  have st : s ≠ t := fun he => by have bad := (congrArg χ.colour he); rw [hs,ht] at bad; contradiction
  have oneS : Finset.univ.filter (fun i => χ.colour i=true) = {s} := by
    ext x
    rcases all x with hx | hx
    · simp [hx,hs]
    · simp [hx,ht,st.symm]
  have oneT : Finset.univ.filter (fun i => χ.colour i=false) = {t} := by
    ext x
    rcases all x with hx | hx
    · simp [hx,hs,st]
    · simp [hx,ht]
  have hK : χ.prod true = cs.simple s := by simp [F16.Bicolouring.prod, oneS]
  have hJ : χ.prod false = cs.simple t := by simp [F16.Bicolouring.prod, oneT]
  let g := PRINTBR.coxC χ
  let J := χ.prod false
  let K := χ.prod true
  have k2 : K*K=1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) true
  have j2 : J*J=1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
  have gi : g⁻¹=J*K := by
    change (K*J)⁻¹=J*K
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right k2, inv_eq_of_mul_eq_one_right j2]
  have flip : J*g=g⁻¹*J := by rw [gi]; exact (mul_assoc ..).symm
  have next (i : ℕ) : g⁻¹*((g⁻¹)^i*J)*g = (g⁻¹)^(i+2)*J := by
    calc
      _ = g⁻¹*((g⁻¹)^i*(J*g)) := by group
      _ = g⁻¹*((g⁻¹)^i*(g⁻¹*J)) := by rw [flip]
      _ = _ := by rw [pow_succ', pow_succ]; group
  change P2L2.blk χ (j+1) = [(g⁻¹)^j*J]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | j
    · simp [P2L2.blk, J, hJ, oneT]
    rcases j with _ | j
    · have kg : K*g=J := by change K*(K*J)=J; rw [← mul_assoc, k2, one_mul]
      change P2L2.blk χ 2 = [(g⁻¹)^1*J]
      rw [P2L2.blk]
      have b0 : P2L2.blk χ 0=[K] := by simp [P2L2.blk,K,hK,oneS]
      simp only [b0,List.map_singleton, pow_one, show PRINTBR.coxC χ=g from rfl, mul_assoc, kg]
    · change P2L2.blk χ ((j+1)+2) = [(g⁻¹)^(j+2)*J]
      rw [P2L2.blk, ih j (by omega), List.map_singleton]
      exact congrArg (fun x => [x]) (next j)

open Classical in
theorem shortFalling {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (irr : F26.IsIrreducible M) :
    let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
    let H (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun u v =>
      if v.val=u.val*t ∧ PRINTBR.reflLen cs v.val=PRINTBR.reflLen cs u.val+1 then 1 else 0
    p.Nodup ∧ (∀ t, t ∈ p ↔ cs.IsReflection t) ∧
      (Fintype.card B=2 → ∀ j : ℕ, P2L2.blk χ (j+1) = [(PRINTBR.coxC χ)⁻¹ ^ j * χ.prod false]) ∧
      ∀ e v : P2L2.NCt χ, e.val=1 → v.val ≠ 1 → (PRINTBR.reflLen cs v.val=1 ∨ Fintype.card B=2) →
        ((p.reverse.map (fun t => 1+H t)).prod) e v=1 := by
  classical
  let FallingAt {D G : Type} [Fintype D] [Group G] [Fintype G] [DecidableEq G]
      {P : CoxeterMatrix D} (sys : CoxeterSystem P G) (col : F16.Bicolouring sys) : Prop :=
    let period := (List.range (P2L2.hC col)).flatMap (fun j => P2L2.blk col (j+1))
    let cover (t : G) : Matrix (P2L2.NCt col) (P2L2.NCt col) ℤ := fun a b =>
      if b.val=a.val*t ∧ PRINTBR.reflLen sys b.val=PRINTBR.reflLen sys a.val+1 then 1 else 0
    ∀ e v : P2L2.NCt col, e.val=1 → v.val ≠ 1 → ((period.reverse.map (fun t => 1+cover t)).prod) e v=1
  let fallMat {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (l : List W) :
      Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ :=
    let cover (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun a b =>
      if b.val = a.val*t ∧ PRINTBR.reflLen cs b.val = PRINTBR.reflLen cs a.val + 1 then 1 else 0
    (l.reverse.map (fun t => 1 + cover t)).prod
  have fall_cons {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
      (t : W) (l : List W) (a b : P2L2.NCt χ) : fallMat χ (t::l) a b = fallMat χ l a b +
        ∑ u : P2L2.NCt χ, if b.val = u.val*t ∧ PRINTBR.reflLen cs b.val = PRINTBR.reflLen cs u.val+1
          then fallMat χ l a u else 0 := by as_aux_lemma =>
    let H : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun u v =>
      if v.val=u.val*t ∧ PRINTBR.reflLen cs v.val=PRINTBR.reflLen cs u.val+1 then 1 else 0
    have mul : fallMat χ (t::l) = fallMat χ l * (1+H) := by
      simp [fallMat, List.reverse_cons, H]
    rw [mul, mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
    apply congrArg ((fallMat χ l a b) + ·)
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : b.val=u.val*t ∧ PRINTBR.reflLen cs b.val=PRINTBR.reflLen cs u.val+1 <;> simp [H, hu]
  have fall_low {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (e : P2L2.NCt χ)
      (he : e.val=1) (l : List W) : fallMat χ l e e = 1 ∧ ∀ v : P2L2.NCt χ,
      PRINTBR.reflLen cs v.val=1 → fallMat χ l e v = (l.count v.val : ℤ) := by as_aux_lemma =>
    have hz : PRINTBR.reflLen cs e.val=0 := he ▸ F9.Carter.reflLength_one cs
    induction l with
    | nil =>
      refine ⟨Matrix.one_apply_eq e, ?_⟩
      intro v hv
      have ne : e ≠ v := by rintro rfl; omega
      exact Matrix.one_apply_ne ne
    | cons t l ih =>
      constructor
      · rw [fall_cons, ih.1]
        have empty (u : P2L2.NCt χ) : ¬(e.val=u.val*t ∧ PRINTBR.reflLen cs e.val=PRINTBR.reflLen cs u.val+1) := by
          rintro ⟨_,hx⟩
          omega
        simp [empty]
      · intro v hv
        rw [fall_cons, ih.2 v hv, Finset.sum_eq_single e]
        · rw [ih.1]
          by_cases eq : t=v.val <;> simp [he, hv, show PRINTBR.reflLen cs 1=0 from F9.Carter.reflLength_one cs,
            List.count_cons, eq, Ne.symm, eq_comm]
        · intro u _ hu
          apply if_neg
          rintro ⟨_,hl⟩
          apply hu
          exact Subtype.ext ((HXP2T1Aux.eq_one_of_length_zero cs (by omega)).trans he.symm)
        · simp
  have fall_pair {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (e u v : P2L2.NCt χ)
      (he : e.val=1) (hu : PRINTBR.reflLen cs u.val=1) (hv : PRINTBR.reflLen cs v.val=2)
      (t : W) (hedge : v.val=u.val*t) (l : List W) :
      fallMat χ (t::l) e v = fallMat χ l e v + (l.count u.val : ℤ) := by as_aux_lemma =>
    rw [fall_cons, Finset.sum_eq_single u]
    · rw [if_pos ⟨hedge, by omega⟩, (fall_low χ e he l).2 u hu]
    · intro z _ hz
      apply if_neg
      rintro ⟨eq,_⟩
      exact hz (Subtype.ext (mul_right_cancel (eq.symm.trans hedge)))
    · simp
  have falling_reflections {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
      (e v : P2L2.NCt χ) (he : e.val=1) (hv : PRINTBR.reflLen cs v.val=1) :
      fallMat χ ((List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))) e v = 1 := by as_aux_lemma =>
    let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
    obtain ⟨nd, spec⟩ := period_blocks cs χ hirr
    change fallMat χ p e v=1
    rw [(fall_low χ e he p).2 v hv]
    exact_mod_cast List.count_eq_one_of_mem nd ((spec _).mpr ((reflection_iff_one cs _).mpr hv))
  have falling_rank_two {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B}
      (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
      (hn : Fintype.card B=2) : FallingAt cs χ := by
    intro e v he hv
    let g := PRINTBR.coxC χ
    let J := χ.prod false
    let h := P2L2.hC χ
    let ell := PRINTBR.reflLen cs
    let p := (List.range h).flatMap (fun i => P2L2.blk χ (i+1))
    let r (i : ℕ) := (g⁻¹)^i * J
    let seg (i n : ℕ) := (List.range n).map (fun j => r (i+j))
    change fallMat χ p e v = 1
    by_cases hv1 : ell v.val=1
    · exact falling_reflections cs χ hirr e v he hv1
    have lg : ell g=2 := (HXP2T1Aux.length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)).trans hn
    have hv2 : ell v.val=2 := by
      have low : ell v.val ≠ 0 := fun h0 => hv (HXP2T1Aux.eq_one_of_length_zero cs h0)
      have bound : ell v.val ≤ ell g := Nat.le.intro v.property
      omega
    have top : v.val=g := HXP2T1Aux.eq_of_absOrd_of_eq_length cs v.property (hv2.trans lg.symm)
    have he0 : ell e.val=0 := he ▸ F9.Carter.reflLength_one cs
    have ev : e ≠ v := by rintro rfl; omega
    have hpos : 1<h := by
      have pos : 0<h := orderOf_pos _
      have ne : h ≠ 1 := by
        intro one
        have id : g=1 := orderOf_eq_one_iff.mp one
        have le : ell g=0 := id ▸ F9.Carter.reflLength_one cs
        omega
      omega
    have plist : p=seg 0 h := by
      have fl (l : List ℕ) : l.flatMap (fun i => P2L2.blk χ (i+1)) = l.map r := by
        induction l with
        | nil => rfl
        | cons j l ih =>
          rw [List.flatMap_cons, ih, List.map_cons, dihedral_blocks cs χ hirr hn j]
          rfl
      simpa [p,seg] using fl (List.range h)
    have seq (i n : ℕ) : seg i (n+1)=r i :: seg (i+1) n := by
      simp [seg, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm]
    have inj {i j : ℕ} (hi : i<h) (hj : j<h) (eq : r i=r j) : i=j := by
      apply (pow_injOn_Iio_orderOf (x := g⁻¹))
      · change i < orderOf g⁻¹
        rw [orderOf_inv]
        exact hi
      · change j < orderOf g⁻¹
        rw [orderOf_inv]
        exact hj
      · exact mul_right_cancel eq
    obtain ⟨nd, spec⟩ := period_blocks cs χ hirr
    have refs (i : ℕ) (hi : i<h) : cs.IsReflection (r i) := by
      apply (spec _).mp
      change r i ∈ p
      rw [plist]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi, by simp⟩
    have rotate (i : ℕ) : r i=g*r (i+1) := by
      dsimp [r]
      rw [pow_succ']
      group
    have period : r h=r 0 := by
      have p0 : (g⁻¹)^h = 1 := by
        change (g⁻¹)^orderOf g = 1
        rw [← orderOf_inv g]
        exact pow_orderOf_eq_one _
      change (g⁻¹)^h*J = (g⁻¹)^0*J
      rw [p0,pow_zero]
    have mid (i j : ℕ) (hi : i<h) (hj : j<h) (next : r i=g*r j) :
        ∃ u : P2L2.NCt χ, u.val=r i ∧ v.val=u.val*r j := by
      have gi : g=r i*r j := by rw [next, mul_assoc, (refs j hj).mul_self, mul_one]
      have ord : PRINTBR.absOrd cs (r i) g := by
        change ell (r i)+ell ((r i)⁻¹*g) = ell g
        rw [show (r i)⁻¹*g=r j by rw [gi, inv_mul_cancel_left], lg,
          show ell (r i)=1 from (reflection_iff_one cs _).mp (refs i hi),
          show ell (r j)=1 from (reflection_iff_one cs _).mp (refs j hj)]
      exact ⟨⟨_,ord⟩,rfl,top.trans gi⟩
    have vanish (i n : ℕ) (hi : 1 ≤ i) (bound : i+n ≤ h) : fallMat χ (seg i n) e v=0 := by
      induction n generalizing i with
      | zero => exact Matrix.one_apply_ne ev
      | succ n ih =>
        have succI : i-1+1=i := by omega
        obtain ⟨u,hu,edge⟩ := mid (i-1) i (by omega) (by omega) (by simpa only [succI] using rotate (i-1))
        have hlen : ell u.val=1 := hu ▸ (reflection_iff_one cs _).mp (refs (i-1) (by omega))
        have no : r (i-1) ∉ seg (i+1) n := by
          intro mem
          obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
          have hj' := List.mem_range.mp hj
          have impossible := inj (i := i+1+j) (j := i-1) (by omega) (by omega) eq
          omega
        rw [seq,fall_pair χ e u v he hlen hv2 (r i) edge, ih (i+1) (by omega) (by omega), hu,
          List.count_eq_zero.mpr no]
        rfl
    have last : h-1+1=h := by omega
    have wrap : r (h-1)=g*r 0 := by simpa only [last,period] using rotate (h-1)
    obtain ⟨u,hu,edge⟩ := mid (h-1) 0 (by omega) (by omega) wrap
    have hlen : ell u.val=1 := hu ▸ (reflection_iff_one cs _).mp (refs (h-1) (by omega))
    have splitP : p = r 0 :: seg 1 (h-1) := plist.trans (last ▸ seq 0 (h-1))
    change p.Nodup at nd
    rw [splitP] at nd
    have nod : (seg 1 (h-1)).Nodup := (List.nodup_cons.mp nd).2
    have mem : r (h-1) ∈ seg 1 (h-1) := List.mem_map.mpr
      ⟨h-2, List.mem_range.mpr (by omega), by rw [show 1+(h-2)=h-1 by omega]⟩
    rw [splitP,fall_pair χ e u v he hlen hv2 (r 0) edge, vanish 1 (h-1) (by omega) (by omega),hu,
      List.count_eq_one_of_mem nod mem]
    rfl
  obtain ⟨nd,occurs⟩ := period_blocks cs χ irr
  refine ⟨nd,occurs,dihedral_blocks cs χ irr,?_⟩
  intro e v he hv caseV
  rcases caseV with h | h
  · exact falling_reflections cs χ irr e v he h
  · exact falling_rank_two cs χ irr h e v he hv

open Classical in
private theorem dihedral_structure {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) (hn : Fintype.card B = 2) :
    let T := Finset.univ.filter cs.IsReflection
    T.card = P2L2.hC χ ∧ Fintype.card W = 2 * P2L2.hC χ ∧
    (∀ t, cs.IsReflection t → PRINTBR.absOrd cs t (PRINTBR.coxC χ) ∧ Module.finrank ℝ (PRINTBR.fixSp cs t)=1) ∧
    Set.InjOn (PRINTBR.fixSp cs) {t | cs.IsReflection t} ∧
    (∀ X, P2T1.IsFlat cs X → Module.finrank ℝ X=1 → ∃ t, cs.IsReflection t ∧ PRINTBR.fixSp cs t=X) ∧
    (∀ t, cs.IsReflection t → P2T1.cardWX cs (PRINTBR.fixSp cs t)=2) := by
  classical
  let T := Finset.univ.filter cs.IsReflection
  let g := PRINTBR.coxC χ
  let h := P2L2.hC χ
  let ell := PRINTBR.reflLen cs
  have carter (v : W) : ell v + Module.finrank ℝ (PRINTBR.fixSp cs v)=2 :=
    (F9.carter_reflLength_add_finrank_ker cs v).trans hn
  have gl : ell g=2 := (length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)).trans hn
  have one : ell (1 : W)=0 := F9.Carter.reflLength_one cs
  have member (v : W) : v ∈ T ↔ cs.IsReflection v := by simp [T]
  have tcard : T.card=h := by
    let p := (List.range h).flatMap (fun j => P2L2.blk χ (j+1))
    obtain ⟨nod, spec⟩ := period_blocks cs χ hirr
    have same : p.toFinset=T := by
      ext x
      rw [List.mem_toFinset,member]
      exact spec x
    have fl (l : List ℕ) : (l.flatMap (fun j => P2L2.blk χ (j+1))).length=l.length := by
      induction l with
      | nil => rfl
      | cons j l ih => rw [List.flatMap_cons, dihedral_blocks cs χ hirr hn j, List.singleton_append,
          List.length_cons, List.length_cons, ih]
    rw [← same, List.toFinset_card_of_nodup nod]
    exact (fl _).trans (List.length_range)
  have evenProd {r s : W} (hr : cs.IsReflection r) (hs : cs.IsReflection s) : cs.length (r*s) % 2=0 := by
    have a := Nat.odd_iff.mp hr.odd_length
    have b := Nat.odd_iff.mp hs.odd_length
    rw [cs.length_mul_mod_two]
    omega
  have oddRef (w : W) : cs.IsReflection w ↔ cs.length w % 2=1 := by
    refine ⟨fun ht => Nat.odd_iff.mp ht.odd_length, ?_⟩
    intro odd
    obtain ⟨l,hl,hr,hp⟩ := F9.Carter.exists_list_reflLength cs w
    have bound : l.length ≤ 2 := by have c := carter w; change l.length=ell w at hl; omega
    rcases l with _ | ⟨a,l⟩
    · simp only [List.prod_nil] at hp; rw [← hp, cs.length_one] at odd; contradiction
    rcases l with _ | ⟨b,l⟩
    · simp only [List.prod_singleton] at hp
      exact hp ▸ hr a List.mem_cons_self
    rcases l with _ | ⟨c,l⟩
    · simp only [List.prod_cons,List.prod_nil,mul_one] at hp
      have even := evenProd (hr a (by simp)) (hr b (by simp))
      rw [hp] at even
      omega
    · simp at bound
  have groupCard : Fintype.card W=2*h := by
    let t := cs.simple (Classical.choice hirr.1)
    have rt : cs.IsReflection t := cs.isReflection_simple _
    let U := T.image (fun r => r*t)
    have dis : Disjoint T U := by
      rw [Finset.disjoint_left]
      intro w hw hu
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hu
      have a := (oddRef _).mp ((member _).mp hw)
      have b := evenProd ((member _).mp hr) rt
      omega
    have union : T ∪ U = Finset.univ := by
      ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hw : w ∈ T
      · exact Or.inl hw
      · right
        have zero : cs.length w % 2 = 0 := by
          have n : cs.length w % 2 ≠ 1 := fun he => hw ((member _).mpr ((oddRef w).mpr he))
          omega
        have one' := (oddRef t).mp rt
        have rwt : cs.IsReflection (w*t) := (oddRef _).mpr (by rw [cs.length_mul_mod_two]; omega)
        exact Finset.mem_image.mpr ⟨w*t,(member _).mpr rwt,by rw [mul_assoc, rt.mul_self, mul_one]⟩
    have csU : U.card=T.card := Finset.card_image_of_injective _ (fun x y eq => mul_right_cancel eq)
    have c := congrArg Finset.card union
    rw [Finset.card_union_of_disjoint dis,csU,Finset.card_univ,tcard] at c
    omega
  have gd : cs.length g % 2 = 0 := by
    have nr : ¬cs.IsReflection g := fun hr => by have h1 := (reflection_iff_one cs g).mp hr; change ell g=1 at h1; omega
    have neq : cs.length g % 2 ≠ 1 := fun eq => nr ((oddRef _).mpr eq)
    omega
  have rankOne (t : W) (hr : cs.IsReflection t) : Module.finrank ℝ (PRINTBR.fixSp cs t)=1 := by
    have c := carter t
    have l : ell t=1 := (reflection_iff_one cs t).mp hr
    omega
  have nc (t : W) (hr : cs.IsReflection t) : PRINTBR.absOrd cs t g := by
    have hrt := (oddRef t).mp hr
    have other : cs.IsReflection (t⁻¹*g) := (oddRef _).mpr (by rw [hr.inv,cs.length_mul_mod_two]; omega)
    change ell t+ell (t⁻¹*g) = ell g
    rw [gl, show ell t=1 from (reflection_iff_one cs t).mp hr,
      show ell (t⁻¹*g)=1 from (reflection_iff_one cs _).mp other]
  have fixedInj : Set.InjOn (PRINTBR.fixSp cs) {t | cs.IsReflection t} := by
    intro r hr s hs eq
    have sub : PRINTBR.fixSp cs r ≤ PRINTBR.fixSp cs (r*s) := by
      intro x hx
      apply HXPRINTBR.mem_fix.mpr
      have hy : x ∈ PRINTBR.fixSp cs s := eq ▸ hx
      rw [HXPRINTBR.sg_mul, HXPRINTBR.mem_fix.mp hy, HXPRINTBR.mem_fix.mp hx]
    have b := Submodule.finrank_mono sub
    rw [rankOne r hr] at b
    have c := carter (r*s)
    have e2 := evenProd hr hs
    have ne : ell (r*s) ≠ 1 := fun he => by
      have odd := (oddRef _).mp ((reflection_iff_one cs _).mpr he)
      omega
    have prod : r*s=1 := eq_one_of_length_zero cs (by change ell (r*s)=0; omega)
    calc
      r = r*(s*s) := by rw [(show cs.IsReflection s from hs).mul_self, mul_one]
      _ = s := by rw [← mul_assoc,prod,one_mul]
  have lineRep (X : Submodule ℝ (B →₀ ℝ)) (hx : P2T1.IsFlat cs X) (hd : Module.finrank ℝ X=1) :
      ∃ t, cs.IsReflection t ∧ PRINTBR.fixSp cs t=X := by
    obtain ⟨A,hA,hX⟩ := hx
    have ne : A ≠ ∅ := by
      rintro rfl
      simp only [Finset.notMem_empty, iInf_false, iInf_top] at hX
      rw [hX, finrank_top, Module.finrank_finsupp_self,hn] at hd
      contradiction
    obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr ne
    have sub : X ≤ PRINTBR.fixSp cs t := by rw [hX]; exact iInf_le_of_le t (iInf_le _ ht)
    exact ⟨t,hA _ ht,(Submodule.eq_of_le_of_finrank_eq sub (hd.trans (rankOne _ (hA _ ht)).symm)).symm⟩
  have wx (t : W) (hr : cs.IsReflection t) : P2T1.cardWX cs (PRINTBR.fixSp cs t)=2 := by
    have ft : ∀ w : W, (∀ x ∈ PRINTBR.fixSp cs t, CoxeterSystem.geometricRepresentation cs w x=x) ↔ w=1 ∨ w=t := by
      intro w
      constructor
      · intro hw
        by_cases e : w=1
        · exact Or.inl e
        have sub : PRINTBR.fixSp cs t ≤ PRINTBR.fixSp cs w := fun x hx => HXPRINTBR.mem_fix.mpr (hw x hx)
        have dim := Submodule.finrank_mono sub
        rw [rankOne t hr] at dim
        have c := carter w
        have ne : ell w ≠ 0 := fun eq => e (eq_one_of_length_zero cs eq)
        have refl := (reflection_iff_one cs w).mpr (by change ell w=1; omega)
        have eF := Submodule.eq_of_le_of_finrank_eq sub ((rankOne _ hr).trans (rankOne _ refl).symm)
        exact Or.inr (fixedInj hr refl eF).symm
      · rintro (rfl | rfl)
        · intro x _; exact HXPRINTBR.sg_one cs x
        · intro x hx; exact HXPRINTBR.mem_fix.mp hx
    have tne : t ≠ 1 := by intro e; have z : ell t=0 := e ▸ one; have j : ell t=1 := (reflection_iff_one cs t).mp hr; omega
    unfold P2T1.cardWX
    have eqs : {w : W | ∀ x ∈ PRINTBR.fixSp cs t, CoxeterSystem.geometricRepresentation cs w x=x} = {1,t} := by
      ext w
      simp [ft]
    rw [eqs]
    simp [tne.symm]
  exact ⟨tcard,groupCard,fun t ht => ⟨nc t ht,rankOne t ht⟩, fixedInj,lineRep,wx⟩

private theorem dihedral_chi {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) (hn : Fintype.card B=2) {μ} (hm : P2T1.IsMobius cs μ)
    (z : ℤ) : P2T1.chiX cs μ ⊤ z = (z-1)*(z-(P2L2.hC χ : ℤ)+1) := by
  classical
  let V := (⊤ : Submodule ℝ (B →₀ ℝ))
  let T := Finset.univ.filter cs.IsReflection
  let lines := T.image (PRINTBR.fixSp cs)
  let h := P2L2.hC χ
  obtain ⟨tcard,_,data,inj,onto,_⟩ := dihedral_structure cs χ hirr hn
  have dimV : Module.finrank ℝ V=2 := by rw [show V=⊤ from rfl,finrank_top,Module.finrank_finsupp_self,hn]
  have hV : P2T1.IsFlat cs V := ⟨∅,by simp,by simp [V]⟩
  have h0 : P2T1.IsFlat cs ⊥ := isFlat_bot cs χ
  have nz : V ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at dimV; contradiction
  have mem (t : W) : t ∈ T ↔ cs.IsReflection t := by simp [T]
  have lcard : lines.card=h := by
    rw [show lines.card=T.card from Finset.card_image_iff.mpr (fun a ha b hb => inj ((mem a).mp ha) ((mem b).mp hb))]
    exact tcard
  have specs {Y : Submodule ℝ (B →₀ ℝ)} (hy : Y ∈ lines) : P2T1.IsFlat cs Y ∧ Module.finrank ℝ Y=1 := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
    refine ⟨⟨{r}, by simpa using (mem r).mp hr, by simp⟩,(data _ ((mem r).mp hr)).2⟩
  have nbot : (⊥ : Submodule ℝ (B →₀ ℝ)) ∉ lines := fun hy => by have e := (specs hy).2; simp at e
  have ntop : V ∉ lines := fun hy => by have e := (specs hy).2; omega
  have flatList (Y : Submodule ℝ (B →₀ ℝ)) :
      P2T1.IsFlat cs Y ∧ Y ≤ V ↔ Y ∈ insert V (insert ⊥ lines) := by
    simp only [Finset.mem_insert]
    constructor
    · rintro ⟨hY,lt⟩
      by_cases h1 : Y=V
      · exact Or.inl h1
      by_cases h2 : Y=⊥
      · exact Or.inr (Or.inl h2)
      have s := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne lt h1)
      have t := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr h2)
      rw [finrank_bot] at t
      obtain ⟨r,hr,eq⟩ := onto Y hY (by omega)
      exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨r,(mem r).mpr hr,eq⟩))
    · rintro (rfl | rfl | hY)
      · exact ⟨hV,le_rfl⟩
      · exact ⟨h0,bot_le⟩
      · exact ⟨(specs hY).1,le_top⟩
  have muLine {Y} (hY : Y ∈ lines) : μ V Y = -1 := by
    obtain ⟨hy,dy⟩ := specs hY
    have neq : Y ≠ V := fun e => ntop (e ▸ hY)
    have range (Z : Submodule ℝ (B →₀ ℝ)) :
        P2T1.IsFlat cs Z ∧ Y ≤ Z ∧ Z ≤ V ↔ Z ∈ ({Y,V} : Finset _) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨_,a,b⟩
        by_contra! n
        have lo := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne a n.1.symm)
        have hi := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne b n.2)
        omega
      · rintro (rfl | rfl)
        · exact ⟨hy,le_rfl,le_top⟩
        · exact ⟨hV,le_top,le_rfl⟩
    have mo := hm.2 V Y hV hy le_top neq
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Z} _ => range Z)] at mo
    simp [neq,hm.1 V hV] at mo
    omega
  have eval (a : ℤ) : P2T1.chiX cs μ V a = a^2 + μ V ⊥ - (h : ℤ)*a := by
    unfold P2T1.chiX
    rw [finsum_cond_eq_sum_of_cond_iff _ (fun {Y} _ => flatList Y)]
    have ns : V ∉ insert ⊥ lines := by simp [nz,ntop]
    rw [Finset.sum_insert ns,Finset.sum_insert nbot,dimV,finrank_bot,hm.1 V hV]
    have lineSum : (∑ Y ∈ lines, μ V Y * a ^ Module.finrank ℝ Y) = (h : ℤ)*(-a) := by
      calc
        _ = ∑ _ ∈ lines, (-a) := Finset.sum_congr rfl fun Y hY => by rw [muLine hY,(specs hY).2]; ring
        _ = _ := by simp [lcard]
    rw [lineSum]
    ring
  have val := chiX_one cs χ hm hV nz
  rw [eval] at val
  change P2T1.chiX cs μ V z = (z-1)*(z-(h : ℤ)+1)
  rw [eval]
  linear_combination val

open Classical in
private theorem dihedral_chain_top {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) (hn : Fintype.card B=2) {μ} (hμ : P2T1.IsMobius cs μ) (m : ℕ) :
    P2T1.Kpos cs χ ⊤ m * P2T1.cardN cs ⊤ =
      P2T1.chiX cs μ ⊤ ((m : ℤ)*P2L2.hC χ+1) * P2T1.cardWX cs ⊤ := by
  classical
  let g := PRINTBR.coxC χ
  let h := P2L2.hC χ
  let I := P2L2.NCt χ
  let ell := PRINTBR.reflLen cs
  let e : I := ⟨1,by simp [I,PRINTBR.absOrd,PRINTBR.reflLen,F9.Carter.reflLength_one]⟩
  let c : I := ⟨g,absOrd_self cs _⟩
  let A := P2L2.zeta1 χ
  let E := (1 : Matrix I I ℤ)
  let mid := Finset.univ.filter (fun u : I => ell u.val=1)
  obtain ⟨tc,wc,types,_⟩ := dihedral_structure cs χ hirr hn
  have ec : ell c.val=2 := (length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)).trans hn
  have ee : ell e.val=0 := F9.Carter.reflLength_one cs
  have ne : e ≠ c := by intro eq; rw [eq] at ee; omega
  have md (w : I) : w ∈ mid ↔ ell w.val=1 := by simp [mid]
  have bound (w : I) : ell w.val ≤ ell c.val := Nat.le.intro w.property
  have mc : mid.card=h := by
    have im : mid.image Subtype.val = Finset.univ.filter cs.IsReflection := by
      ext w
      simp only [Finset.mem_image,Finset.mem_filter, Finset.mem_univ,true_and]
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact (reflection_iff_one cs _).mpr ((md u).mp hu)
      · intro hw
        let u : I := ⟨w,(types w hw).1⟩
        exact ⟨u,(md u).mpr ((reflection_iff_one cs w).mp hw),rfl⟩
    rw [← Finset.card_image_of_injective mid (f := Subtype.val) Subtype.val_injective, im]
    exact tc
  have allI : (Finset.univ : Finset I) = insert e (insert c mid) := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, true_iff, md]
    by_cases he : ell u.val=0
    · exact Or.inl (Subtype.ext (eq_one_of_length_zero cs he))
    by_cases h1 : ell u.val=1
    · exact Or.inr (Or.inr h1)
    · have b := bound u
      exact Or.inr (Or.inl (Subtype.ext (eq_of_absOrd_of_eq_length cs u.property (by change ell u.val=ell c.val; omega))))
  have eRow (u : I) : A e u=1 := by
    apply if_pos
    change ell (1 : W)+ell ((1 : W)⁻¹*u.val)=ell u.val
    simp [ell,PRINTBR.reflLen,F9.Carter.reflLength_one]
  have cRow (w : I) : A c w=E c w := by
    by_cases he : c=w
    · subst w; simp [P2L2.zeta1,A,E,absOrd_self]
    · have out : ¬PRINTBR.absOrd cs c.val w.val := fun ho =>
          he (Subtype.ext (eq_of_absOrd_of_eq_length cs ho (le_antisymm (Nat.le.intro ho) (bound w))))
      simp [P2L2.zeta1,A,E,out,he]
  have midRow (u : I) (hu : u ∈ mid) (w : I) : A u w=E u w+E c w := by
    have du := (md _).mp hu
    have uc : u ≠ c := by rintro rfl; omega
    by_cases he : u=w
    · subst w; simp [A,E,P2L2.zeta1,absOrd_self,uc.symm]
    by_cases hc : c=w
    · subst w
      simp [A,E,P2L2.zeta1,show PRINTBR.absOrd cs u.val c.val from u.property,uc]
    have out : ¬PRINTBR.absOrd cs u.val w.val := by
      intro hw
      have lt : ell u.val < ell w.val := lt_of_le_of_ne (Nat.le.intro hw)
        (fun q => he (Subtype.ext (eq_of_absOrd_of_eq_length cs hw q)))
      have b := bound w
      exact hc (Subtype.ext (eq_of_absOrd_of_eq_length cs w.property (by change ell w.val=ell c.val; omega))).symm
    simp [A,E,P2L2.zeta1,out,he,hc]
  have powC (a : ℕ) (v : I) : (A^a) c v=E c v := by
    induction a with
    | zero => rfl
    | succ a ih =>
      calc
        _ = (E * A^a) c v := by simp only [pow_succ', Matrix.mul_apply, cRow] <;> rfl
        _ = _ := (congrArg (fun Y : Matrix I I ℤ => Y c v) (one_mul _)).trans ih
  have powMid (a : ℕ) (u : I) (hu : u ∈ mid) (v : I) : (A^a) u v=E u v+(a : ℤ)*E c v := by
    induction a generalizing v with
    | zero => simp [E]
    | succ a ih =>
      calc
        _ = (E*A) u v + (a : ℤ)*(E*A) c v := by
          simp only [pow_succ,Matrix.mul_apply,ih,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc] <;> rfl
        _ = _ := by rw [show E*A=A from one_mul _,midRow u hu,cRow,Nat.cast_succ]; ring
  have step (a : ℕ) : (A^(a+1)) e c = (A^a) e c + 1 + (h : ℤ)*(a : ℤ) := by
    rw [pow_succ',Matrix.mul_apply]
    simp only [eRow,one_mul]
    rw [allI, Finset.sum_insert (by simp [ne,md,ee]), Finset.sum_insert (by simp [md,ec]), powC]
    have sm : (∑ u ∈ mid, (A^a) u c) = (h : ℤ)*(a : ℤ) := calc
      _ = ∑ _ ∈ mid,(a : ℤ) := Finset.sum_congr rfl (fun u hu => by
        have eu : u ≠ c := by rintro rfl; have z := (md _).mp hu; omega
        simp [powMid a u hu c,E,eu])
      _ = _ := by simp [mc]
    rw [sm]
    simp [E,add_assoc]
  have count (a : ℕ) : 2*(A^a) e c=(a : ℤ)*(2+((a : ℤ)-1)*(h : ℤ)) := by
    induction a with
    | zero => simp [ne]
    | succ a ih =>
      rw [step,Nat.cast_succ]
      linear_combination ih
  rw [Kpos_top cs χ m e c rfl rfl, (stabilizers_top cs).1,(stabilizers_top cs).2,wc,
    dihedral_chi cs χ hirr hn hμ]
  change (A^m) e c * ((2*h : ℕ) : ℤ) = ((m : ℤ)*h+1-1)*((m : ℤ)*h+1-h+1)*1
  push_cast
  linear_combination (h : ℤ) * count m

open Classical in
private theorem flat_orbit_card {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) :
    (((Finset.univ.image (fun u : W => X.map (CoxeterSystem.geometricRepresentation cs u))).card : ℕ) : ℤ) *
      P2T1.cardN cs X = (Fintype.card W : ℤ) := by
  classical
  let act (u : W) (Y : Submodule ℝ (B →₀ ℝ)) := Y.map (CoxeterSystem.geometricRepresentation cs u)
  let f (u : W) := act u X
  let O := Finset.univ.image f
  let H := Finset.univ.filter (fun u : W => f u=X)
  have mul (v u : W) (Y : Submodule ℝ (B →₀ ℝ)) : act (v*u) Y=act v (act u Y) := by
    dsimp only [act]
    rw [← Submodule.map_comp,map_mul]; rfl
  have one (Y : Submodule ℝ (B →₀ ℝ)) : act 1 Y=Y := by
    dsimp only [act]; rw [map_one]; exact Submodule.map_id Y
  have stabilizer : P2T1.cardN cs X=(H.card : ℤ) := by
    unfold P2T1.cardN
    have eq : {u : W | X.map (CoxeterSystem.geometricRepresentation cs u)=X} = (H : Set W) := by
      ext u; simp [H,f,act]
    rw [eq, Set.ncard_coe_finset]
  have fiber (Y) (hy : Y ∈ O) : (Finset.univ.filter (fun v : W => f v=Y)).card=H.card := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.card_bij' (fun v _ => u⁻¹*v) (fun v _ => u*v)
    · intro v hv
      have h : act v X=act u X := (Finset.mem_filter.mp hv).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change act (u⁻¹*v) X=X
      rw [mul,h,← mul,inv_mul_cancel,one]
    · intro v hv
      have h : act v X=X := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mul u v X).trans (congrArg (act u) h)⟩
    · intro v _; group
    · intro v _; group
  have covers (u : W) : f u ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have count := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset W) O f
  have le : ∑ Y ∈ O, (Finset.univ.filter (fun u : W => f u=Y)).card = O.card*H.card := by
    calc
      _ = ∑ _ ∈ O, H.card := Finset.sum_congr rfl fiber
      _ = _ := by simp
  rw [le] at count
  have nat : O.card*H.card=Fintype.card W := by simpa [covers] using count
  rw [stabilizer]
  exact_mod_cast nat

private theorem fixed_conjugate {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (s v : W) :
    PRINTBR.fixSp cs (s*v*s⁻¹) = (PRINTBR.fixSp cs v).map (HXPRINTBR.sg cs s) := by
  ext x
  constructor
  · intro hx
    have eq := HXPRINTBR.mem_fix.mp hx
    rw [HXPRINTBR.sg_mul,HXPRINTBR.sg_mul] at eq
    have he := congrArg (HXPRINTBR.sg cs s⁻¹) eq
    rw [HXPRINTBR.sg_inv_sg] at he
    exact ⟨_,HXPRINTBR.mem_fix.mpr he,HXPRINTBR.sg_sg_inv cs s x⟩
  · rintro ⟨y,hy,rfl⟩
    apply HXPRINTBR.mem_fix.mpr
    rw [HXPRINTBR.sg_mul,HXPRINTBR.sg_mul,HXPRINTBR.sg_inv_sg,HXPRINTBR.mem_fix.mp hy]

open Classical in
private theorem dihedral_line_card {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) (hn : Fintype.card B=2) (X : Submodule ℝ (B →₀ ℝ))
    (hX : P2T1.IsFlat cs X) (k : Module.finrank ℝ X=1) :
    let Q := Finset.univ.filter (fun r : W => cs.IsReflection r ∧ P2L2.SameType cs X (PRINTBR.fixSp cs r))
    P2T1.Kpos cs χ X 1=(Q.card : ℤ) ∧ (Q.card : ℤ)*P2T1.cardN cs X=2*(P2L2.hC χ : ℤ) ∧
      P2T1.cardWX cs X=2 := by
  classical
  let Q := Finset.univ.filter (fun r : W => cs.IsReflection r ∧ P2L2.SameType cs X (PRINTBR.fixSp cs r))
  let f (u : W) := X.map (CoxeterSystem.geometricRepresentation cs u)
  let O := Finset.univ.image f
  let c : P2L2.NCt χ := ⟨PRINTBR.coxC χ, absOrd_self cs _⟩
  obtain ⟨_,wcard,data,inj,onto,wx⟩ := dihedral_structure cs χ hirr hn
  obtain ⟨r,hr,rx⟩ := onto X hX k
  have member (t : W) : t ∈ Q ↔ cs.IsReflection t ∧ P2L2.SameType cs X (PRINTBR.fixSp cs t) := by simp [Q]
  have image : Q.image (PRINTBR.fixSp cs) = O := by
    ext Y
    constructor
    · intro hy
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨u,hu⟩ := ((member _).mp ht).2
      exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu.symm⟩
    · intro hy
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
      have eq : PRINTBR.fixSp cs (u*r*u⁻¹)=f u := by rw [fixed_conjugate,rx]
      have ht := HXPRINTBR.isRefl_conj cs u hr
      exact Finset.mem_image.mpr ⟨_,(member _).mpr ⟨ht,⟨u,eq⟩⟩,eq⟩
  have oc : O.card=Q.card := image ▸ Finset.card_image_of_injOn
    (fun a ha b hb => inj ((member a).mp ha).1 ((member b).mp hb).1)
  let U := Finset.univ.filter (fun u : P2L2.NCt χ => P2L2.SameType cs X (PRINTBR.fixSp cs u.val))
  have ui : U.image Subtype.val=Q := by
    ext w; rw [Finset.mem_image,member]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have ht := (Finset.mem_filter.mp hu).2
      have c : PRINTBR.reflLen cs u.val+Module.finrank ℝ (PRINTBR.fixSp cs u.val)=Fintype.card B :=
        F9.carter_reflLength_add_finrank_ker cs u.val
      rw [sameType_finrank cs ht,k,hn] at c
      exact ⟨(reflection_iff_one cs _).mpr (by omega),ht⟩
    · rintro ⟨ht,hy⟩
      exact ⟨⟨w,(data w ht).1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,rfl⟩
  have uc : U.card=Q.card := by rw [← ui, Finset.card_image_of_injective _ Subtype.val_injective]
  have count : P2T1.Kpos cs χ X 1=(Q.card : ℤ) := by
    rw [Kpos_column cs χ X 1 c rfl,pow_one]
    have entry (u : P2L2.NCt χ) : P2L2.zeta1 χ u c=1 := if_pos u.property
    simp only [entry]
    rw [← uc]
    calc
      _ = ∑ _ ∈ U,(1 : ℤ) := by rw [Finset.sum_filter]
      _ = _ := by simp
  have orb := flat_orbit_card cs X
  change (O.card : ℤ)*P2T1.cardN cs X = (Fintype.card W : ℤ) at orb
  rw [oc,wcard,Nat.cast_mul,Nat.cast_ofNat] at orb
  exact ⟨count,orb,rx ▸ wx r hr⟩

open Classical in
private theorem small_parabolic_count {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (X : Submodule ℝ (B →₀ ℝ)) (U : Finset B) (a : ℕ) (hl : PRINTBR.reflLen cs (P2L3.gU χ U) ≤ 1) :
    let wt (v : W) : ℤ := if P2L2.SameType cs X (PRINTBR.fixSp cs v) then 1 else 0
    (∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
      if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U then
        (P2L3.zetaU χ U ^ a) u v else 0) =
      if P2L3.gU χ U=1 then wt 1 else (a : ℤ)*wt 1 + wt (P2L3.gU χ U) := by
  classical
  let I := P2L3.NCU χ U
  let g := P2L3.gU χ U
  let ell := PRINTBR.reflLen cs
  let Z := P2L3.zetaU χ U
  let e : I := ⟨1,by simp [PRINTBR.absOrd,PRINTBR.reflLen,F9.Carter.reflLength_one]⟩
  let c : I := ⟨g,absOrd_self cs _⟩
  let wt (v : W) : ℤ := if P2L2.SameType cs X (PRINTBR.fixSp cs v) then 1 else 0
  have col (u : I) : (∑ v : I, if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=g then
      (Z^a) u v else 0) = wt u.val*(Z^a) u c := by
    rw [Finset.sum_eq_single c]
    · by_cases h : P2L2.SameType cs X (PRINTBR.fixSp cs u.val) <;> simp [wt,h,c]
    · intro v _ h
      have ne : v.val ≠ g := fun eq => h (Subtype.ext eq)
      simp [ne]
    · simp
  change (∑ u : I, ∑ v : I, if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=g then
    (Z^a) u v else 0) = if g=1 then wt 1 else (a : ℤ)*wt 1+wt g
  simp_rw [col]
  have ez : ell e.val=0 := F9.Carter.reflLength_one cs
  have diag (v : I) : Z v v=1 := if_pos (absOrd_self cs _)
  have bound (u : I) : ell u.val ≤ ell c.val := Nat.le.intro u.property
  change ell c.val ≤ 1 at hl
  by_cases hg : g=1
  · rw [if_pos hg]
    have zero : ell c.val=0 := by change ell g=0; rw [hg]; exact F9.Carter.reflLength_one cs
    have only (u : I) : u=c := Subtype.ext (eq_of_absOrd_of_eq_length cs u.property (by
      change ell u.val=ell c.val
      have b := bound u
      omega))
    have uni : (Finset.univ : Finset I) = {c} := by ext u; simp [only u]
    have zp (k : ℕ) : (Z^k) c c=1 := by
      induction k with
      | zero => exact Matrix.one_apply_eq _
      | succ k ih => rw [pow_succ',Matrix.mul_apply,uni,Finset.sum_singleton,diag,ih,one_mul]
    rw [uni,Finset.sum_singleton,zp,mul_one,show c.val=1 from hg]
  · rw [if_neg hg]
    have last : ell c.val=1 := by
      have ne : ell c.val ≠ 0 := fun h => hg (eq_one_of_length_zero cs h)
      omega
    have ne : e ≠ c := fun eq => hg ((congrArg Subtype.val eq).symm)
    have uni : (Finset.univ : Finset I)={e,c} := by
      ext u; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      by_cases hu : ell u.val=0
      · exact Or.inl (Subtype.ext (eq_one_of_length_zero cs hu))
      · have h := bound u
        exact Or.inr (Subtype.ext (eq_of_absOrd_of_eq_length cs u.property (by change ell u.val=ell c.val; omega)))
    have zec : Z e c=1 := if_pos e.property
    have zce : Z c e=0 := by
      apply if_neg
      intro ho
      have b : ell c.val ≤ ell e.val := Nat.le.intro ho
      omega
    have zp (k : ℕ) : (Z^k) c c=1 ∧ (Z^k) e c=(k : ℤ) := by
      induction k with
      | zero => exact ⟨Matrix.one_apply_eq _,Matrix.one_apply_ne ne⟩
      | succ k ih =>
        constructor
        · rw [pow_succ',Matrix.mul_apply,uni,Finset.sum_pair ne,zce,diag,ih.1]; ring
        · rw [pow_succ',Matrix.mul_apply,uni,Finset.sum_pair ne,diag,zec,ih.1,ih.2,Nat.cast_succ]; ring
    rw [uni,Finset.sum_pair ne,(zp a).1,(zp a).2,mul_one]
    exact congrArg (· + wt g) (mul_comm _ _)

open Classical in
private theorem dihedral_end_weights {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) (hn : Fintype.card B=2) (X : Submodule ℝ (B →₀ ℝ)) :
    let wt (v : W) : ℤ := if P2L2.SameType cs X (PRINTBR.fixSp cs v) then 1 else 0
    let Q := Finset.univ.filter (fun v : W => cs.IsReflection v ∧ P2L2.SameType cs X (PRINTBR.fixSp cs v))
    (P2L2.hC χ : ℤ)*(wt (χ.prod true)+wt (χ.prod false))=2*(Q.card : ℤ) := by
  classical
  let h := P2L2.hC χ
  let g := PRINTBR.coxC χ
  let J := χ.prod false
  let r (i : ℕ) := (g⁻¹)^i*J
  let ty (v : W) := P2L2.SameType cs X (PRINTBR.fixSp cs v)
  let wt (v : W) : ℤ := if ty v then 1 else 0
  let c (i : ℕ) := wt (r i)
  let Q := Finset.univ.filter (fun v : W => cs.IsReflection v ∧ ty v)
  let P := (Finset.range h).filter (fun i => ty (r i))
  have hp : 0<h := orderOf_pos _
  have congrType (s v : W) (hv : ty v) : ty (s*v*s⁻¹) := by
    obtain ⟨a,eq⟩ := hv
    refine ⟨s*a,?_⟩
    rw [fixed_conjugate,eq,← Submodule.map_comp,map_mul]
    rfl
  have step (i : ℕ) : r (i+2)=g⁻¹*r i*g := by
    have lhs : P2L2.blk χ ((i+1)+2)=[r (i+2)] := dihedral_blocks cs χ hirr hn (i+2)
    rw [P2L2.blk,dihedral_blocks cs χ hirr hn i,List.map_singleton] at lhs
    exact (List.singleton_inj.mp lhs).symm
  have two (i : ℕ) : c (i+2)=c i := by
    have he : ty (r (i+2)) ↔ ty (r i) := by
      rw [step]
      constructor
      · intro ok
        have h' := congrType g _ ok
        simpa only [show g*(g⁻¹*r i*g)*g⁻¹=r i by group] using h'
      · intro ok
        simpa only [inv_inv] using congrType g⁻¹ _ ok
    simp only [c,wt,he]
  have pair (i : ℕ) : c i+c (i+1)=c 0+c 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [show i+1+1=i+2 from rfl,two,add_comm]; exact ih
  have rh : r h=r 0 := by
    have gh : (g⁻¹)^h=1 := by
      change (g⁻¹)^orderOf g=1
      rw [← orderOf_inv g]
      exact pow_orderOf_eq_one _
    change (g⁻¹)^h*J=(g⁻¹)^0*J
    rw [gh,pow_zero]
  have rz : r 0=J := by simp [r]
  have rk : r (h-1)=χ.prod true := by
    have last : h-1+1=h := by omega
    have rotatePred : r (h-1)=g*r (h-1+1) := by dsimp [r]; rw [pow_succ']; group
    rw [rotatePred,last,rh,rz]
    change (χ.prod true*χ.prod false)*χ.prod false=χ.prod true
    have invol : χ.prod false*χ.prod false=1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
    rw [mul_assoc,invol,mul_one]
  have cyc : c h=c 0 := congrArg wt rh
  have dec : c (h-1)=c 1 := by
    have pr := pair (h-1)
    rw [show h-1+1=h by omega,cyc] at pr
    omega
  have sumShift : ∑ i ∈ Finset.range h,c (i+1) = ∑ i ∈ Finset.range h,c i := by
    have eq := Finset.sum_range_succ' c h
    rw [Finset.sum_range_succ,cyc] at eq
    omega
  have sweep : (h : ℤ)*(c 0+c 1)=2*(∑ i ∈ Finset.range h,c i) := by
    calc
      _ = ∑ _ ∈ Finset.range h,(c 0+c 1) := by simp
      _ = ∑ i ∈ Finset.range h,(c i+c (i+1)) := Finset.sum_congr rfl (fun i _ => (pair i).symm)
      _ = _ := by rw [Finset.sum_add_distrib,sumShift]; ring
  have cov (w : W) : (∃ i < h, r i=w) ↔ cs.IsReflection w := by
    obtain ⟨_,spec⟩ := period_blocks cs χ hirr
    have eq : (∃ i < h, w=r i) ↔ cs.IsReflection w := by
      simpa [dihedral_blocks cs χ hirr hn,r,g,J,h] using spec w
    constructor
    · rintro ⟨i,hi,he⟩; exact eq.mp ⟨i,hi,he.symm⟩
    · intro hw; obtain ⟨i,hi,he⟩ := eq.mpr hw; exact ⟨i,hi,he.symm⟩
  have inj (a b : ℕ) (ha : a<h) (hb : b<h) (eq : r a=r b) : a=b := by
    have p : (g⁻¹)^a=(g⁻¹)^b := mul_right_cancel eq
    apply (pow_injOn_Iio_orderOf (x := g⁻¹)) _ _ p
    · change a < orderOf g⁻¹; rw [orderOf_inv]; exact ha
    · change b < orderOf g⁻¹; rw [orderOf_inv]; exact hb
  have im : P.image r=Q := by
    ext w
    simp only [P,Q,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,⟨hi,active⟩,rfl⟩
      exact ⟨(cov _).mp ⟨i,hi,rfl⟩,active⟩
    · rintro ⟨hw,hx⟩
      obtain ⟨i,hi,eq⟩ := (cov w).mpr hw
      exact ⟨i,⟨hi,eq ▸ hx⟩,eq⟩
  have card : P.card=Q.card := by
    rw [← im,Finset.card_image_iff.mpr (fun a ha b hb => inj _ _
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) (Finset.mem_range.mp (Finset.mem_filter.mp hb).1))]
  have total : ∑ i ∈ Finset.range h,c i = (Q.card : ℤ) := by
    rw [← card]
    calc
      _ = ∑ _ ∈ P,(1 : ℤ) := by rw [Finset.sum_filter]
      _ = _ := by simp
  change (h : ℤ)*(wt (χ.prod true)+wt J) = 2*(Q.card : ℤ)
  rw [← rk,← rz,show wt (r (h-1))=c (h-1) from rfl,show wt (r 0)=c 0 from rfl,dec,add_comm,sweep,total]

open Classical in
private theorem dihedral_proper {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (hirr : F26.IsIrreducible M) (hn : Fintype.card B=2) {μ} (hm : P2T1.IsMobius cs μ)
    (X : Submodule ℝ (B →₀ ℝ)) (hX : P2T1.IsFlat cs X) (nonzero : X ≠ ⊥) (a : ℕ) :
    let k := Module.finrank ℝ X
    let h : ℤ := P2L2.hC χ
    let K (U : Finset B) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
      if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=P2L3.gU χ U then
        (P2L3.zetaU χ U^a) u v else 0
    (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U*K U) * P2T1.cardN cs X =
      (-1)^k*(P2T1.chiX cs μ X ((a : ℤ)*h-1)-P2T1.chiX cs μ X ((a : ℤ)*h+1))*P2T1.cardWX cs X := by
  classical
  let K (U : Finset B) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
    if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=P2L3.gU χ U then
      (P2L3.zetaU χ U^a) u v else 0
  let wt (w : W) : ℤ := if P2L2.SameType cs X (PRINTBR.fixSp cs w) then 1 else 0
  let k := Module.finrank ℝ X
  obtain ⟨s,t,hs,ht,all⟩ := two_colours cs χ hirr hn
  have ne : s ≠ t := fun e => by have bad := congrArg χ.colour e; rw [hs,ht] at bad; contradiction
  have ub : (Finset.univ : Finset B)={s,t} := by ext i; simpa using all i
  have ts : χ.prod true=cs.simple s := by simp [F16.Bicolouring.prod,ub,Finset.filter_insert,Finset.filter_singleton,hs,ht]
  have tt : χ.prod false=cs.simple t := by simp [F16.Bicolouring.prod,ub,Finset.filter_insert,Finset.filter_singleton,hs,ht]
  have gs : P2L3.gU χ {s}=cs.simple t := by simp [P2L3.gU,ub,Finset.filter_insert,Finset.filter_singleton,hs,ht,ne.symm]
  have gt : P2L3.gU χ {t}=cs.simple s := by simp [P2L3.gU,ub,Finset.filter_insert,Finset.filter_singleton,hs,ht,ne]
  have gb : P2L3.gU χ {s,t}=1 := by simp [P2L3.gU,ub,Finset.filter_insert,Finset.filter_singleton,hs,ht]
  have nz (i : B) : cs.simple i ≠ 1 := fun e => by have q := cs.length_simple i; rw [e,cs.length_one] at q; contradiction
  have kval {U i} (eq : P2L3.gU χ U=cs.simple i) : K U=(a : ℤ)*wt 1+wt (cs.simple i) := by
    have len : PRINTBR.reflLen cs (P2L3.gU χ U) ≤ 1 := by rw [eq,(reflection_iff_one cs _).mp (cs.isReflection_simple i)]
    have p := small_parabolic_count cs χ X U a len
    change K U = if P2L3.gU χ U=1 then wt 1 else (a : ℤ)*wt 1+wt (P2L3.gU χ U) at p
    simpa only [eq,if_neg (nz i)] using p
  have full : K {s,t}=wt 1 := by
    have len : PRINTBR.reflLen cs (P2L3.gU χ {s,t}) ≤ 1 := by rw [gb,show PRINTBR.reflLen cs 1=0 from F9.Carter.reflLength_one cs]; decide
    have p := small_parabolic_count cs χ X {s,t} a len
    change K {s,t} = if P2L3.gU χ {s,t}=1 then wt 1 else _ at p
    exact p.trans (if_pos gb)
  have classes : Finset.univ.erase (∅ : Finset B) = {{s},{t},{s,t}} := by
    ext U; simp only [Finset.mem_erase, Finset.mem_univ,and_true,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro nonempty
      by_cases aS : s ∈ U <;> by_cases aT : t ∈ U
      · right; right; ext i; rcases all i with h | h <;> simp [h,aS,aT]
      · left; ext i; rcases all i with h | h <;> simp [h,aS,aT,ne.symm]
      · right; left; ext i; rcases all i with h | h <;> simp [h,aS,aT,ne]
      · exfalso; apply nonempty; ext i; rcases all i with h | h <;> simp [h,aS,aT]
    · rintro (rfl | rfl | rfl) <;> simp
  have diffS : ({s} : Finset B) ≠ {s,t} := fun eq => by
    have mem : t ∈ ({s} : Finset B) := eq ▸ (by simp : t ∈ ({s,t} : Finset B))
    simpa [ne.symm] using mem
  have diffT : ({t} : Finset B) ≠ {s,t} := fun eq => by
    have mem : s ∈ ({t} : Finset B) := eq ▸ (by simp : s ∈ ({s,t} : Finset B))
    simpa [ne] using mem
  have raw : (∑ U ∈ Finset.univ.erase (∅ : Finset B),P2L3.sU k U*K U) =
      (-1 : ℤ)^(k+1)*((a : ℤ)*wt 1+wt (χ.prod false)) +
      ((-1 : ℤ)^(k+1)*((a : ℤ)*wt 1+wt (χ.prod true))+(-1 : ℤ)^(k+2)*wt 1) := by
    rw [classes,Finset.sum_insert (by simp [ne,diffS]),Finset.sum_pair diffT,kval gs,kval gt,full,ts,tt]
    simp [P2L3.sU,ne]
  change (∑ U ∈ Finset.univ.erase (∅ : Finset B),P2L3.sU k U*K U)*P2T1.cardN cs X = _
  rw [raw]
  have vd : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ))=2 := by rw [finrank_top,Module.finrank_finsupp_self,hn]
  obtain ⟨_,wc,types,_,_,_⟩ := dihedral_structure cs χ hirr hn
  have fix1 := (fix_top_iff cs (1 : W)).mpr rfl
  by_cases top : X=⊤
  · subst X
    have w1 : wt 1=1 := if_pos ⟨1,by rw [fix1,map_top_geom]⟩
    have wr (i : B) : wt (cs.simple i)=0 := by
      apply if_neg
      intro he
      have d := sameType_finrank cs he
      rw [(types _ (cs.isReflection_simple i)).2,vd] at d
      contradiction
    have k2 : k=2 := vd
    rw [tt,ts,w1,wr,wr,k2,(stabilizers_top cs).1,(stabilizers_top cs).2,wc,dihedral_chi cs χ hirr hn hm,
      dihedral_chi cs χ hirr hn hm]
    simp only [vd]
    push_cast
    ring
  · have hi := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_top top)
    have lo := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr nonzero)
    rw [finrank_bot] at lo
    have dk : Module.finrank ℝ X=1 := by omega
    have w1 : wt 1=0 := by
      apply if_neg
      intro he
      have d := sameType_finrank cs he
      rw [fix1,vd,dk] at d
      contradiction
    obtain ⟨_,orb,wx⟩ := dihedral_line_card cs χ hirr hn X hX dk
    have ends := dihedral_end_weights cs χ hirr hn X
    let Q := Finset.univ.filter (fun r : W => cs.IsReflection r ∧ P2L2.SameType cs X (PRINTBR.fixSp cs r))
    let h : ℤ := P2L2.hC χ
    change h*(wt (χ.prod true)+wt (χ.prod false))=2*(Q.card : ℤ) at ends
    change (Q.card : ℤ)*P2T1.cardN cs X=2*h at orb
    have hnz : h ≠ 0 := by
      have hpos : 0 < P2L2.hC χ := orderOf_pos _
      change (P2L2.hC χ : ℤ) ≠ 0
      exact_mod_cast hpos.ne'
    have eq : (wt (χ.prod true)+wt (χ.prod false))*P2T1.cardN cs X=4 := by
      apply mul_left_cancel₀ hnz
      linear_combination P2T1.cardN cs X * ends + 2 * orb
    rw [w1,show k=1 from dk,chiX_line cs χ hm hX dk,chiX_line cs χ hm hX dk,wx]
    simp only [dk]
    linear_combination eq

open Classical in
private theorem end_block_perm {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (m : ℕ) :
    (P2L2.blk χ (m*P2L2.hC χ+1)).Perm (P2L2.blk χ 1) := by
  classical
  let g := PRINTBR.coxC χ
  let K := χ.prod true
  let J := χ.prod false
  let L := F9.longest cs Set.univ
  let h := P2L2.hC χ
  have aw : F9.altProd K J h = L ∧ F9.altProd J K h = L :=
    F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)
  have hL : L⁻¹ = L := F9.Glue.longest_inv cs
  have hK : K * K = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) true
  have hJ : J * J = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
  have hgi : g⁻¹ = J * K := by
    change (K * J)⁻¹ = J * K
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hK, inv_eq_of_mul_eq_one_right hJ]
  have shift (i a : ℕ) : P2L2.blk χ (i + 2 * a) =
      (P2L2.blk χ i).map (fun t => (g ^ a)⁻¹ * t * g ^ a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show i + 2 * (a + 1) = (i + 2 * a) + 2 by omega]
      simp [P2L2.blk, ih, List.map_map, pow_succ, mul_assoc, Function.comp_def, g]
  let opp := F9.opp cs Set.univ
  have opInv : Function.Involutive opp := (F9.Glue.opp_univ_spec cs).1
  have reorder (b d : Bool) (col : ∀ i, χ.colour i = b ↔ χ.colour (opp i) = d) :
      (((Finset.univ.filter (fun i : B => χ.colour i = b)).toList).map (fun i => cs.simple (opp i))).Perm
        ((Finset.univ.filter (fun i : B => χ.colour i = d)).toList.map cs.simple) := by
    apply (List.perm_ext_iff_of_nodup
      ((Finset.nodup_toList _).map ((F9.Glue.simple_injective cs).comp opInv.injective))
      ((Finset.nodup_toList _).map (F9.Glue.simple_injective cs))).mpr
    intro t
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨opp i, (col i).mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨opp i, (col _).mpr (by rwa [opInv i]), by rw [opInv i]⟩
  have last₁ : (P2L2.blk χ (h + 1)).Perm (P2L2.blk χ 1) := by
    let a := h / 2
    have cc := F9.lemmaCC cs hirr (F16.Glue.toF9 χ)
    by_cases he : h = 2 * a
    · have hp : g ^ a = L := (F9.Word.altProd_two_mul K J a).symm.trans (he ▸ aw.1)
      have hn : Even h := ⟨a, by omega⟩
      have hc : ∀ i, χ.colour (opp i) = χ.colour i := cc.1.mp hn
      rw [show h + 1 = 1 + 2 * a by omega, shift]
      change (List.map _ (List.map cs.simple (Finset.univ.filter (fun i => χ.colour i = false)).toList)).Perm _
      rw [List.map_map]
      convert reorder false false (fun i => by rw [hc i]) using 1 <;> try rfl
      apply List.map_congr_left
      intro i _
      exact (show (g ^ a)⁻¹ * cs.simple i * g ^ a = cs.simple (opp i) by
        rw [hp, hL, (F9.Glue.opp_univ_spec cs).2.1 i])
    · have ho : h = 2 * a + 1 := by dsimp [a] at he ⊢; omega
      have hn : Even (2 * a) := ⟨a, by omega⟩
      have hdodd : Odd h := ⟨a, ho⟩
      have swap : ∀ i, χ.colour (opp i) ≠ χ.colour i := cc.2.1.mp hdodd
      have hp : (J * K) ^ a * J = L := by
        have hz := aw.2
        rw [ho, F9.Word.altProd_succ_right, F9.Word.altProd_two_mul, if_pos hn] at hz
        exact hz
      have hi : (g ^ (a + 1))⁻¹ = L * K := by
        rw [← inv_pow, pow_succ, hgi, ← mul_assoc, hp]
      have hd : g ^ (a + 1) = K * L := by
        simpa only [inv_inv, mul_inv_rev, hL, inv_eq_of_mul_eq_one_right hK] using congrArg Inv.inv hi
      rw [show h + 1 = 0 + 2 * (a + 1) by omega, shift]
      change (List.map _ (List.map cs.simple (Finset.univ.filter (fun i => χ.colour i = true)).toList)).Perm _
      rw [List.map_map]
      have boolSwap : ∀ x y : Bool, y ≠ x → (x = true ↔ y = false) := by decide
      convert reorder true false (fun i => boolSwap _ _ (swap i)) using 1 <;> try rfl
      apply List.map_congr_left
      intro i hmem
      have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
      have comm : Commute (cs.simple i) K :=
        Finset.noncommProd_commute _ _ _ _ fun j hj => χ.comm i j (hc.trans (Finset.mem_filter.mp hj).2.symm)
      have hk : K * cs.simple i * K = cs.simple i := by
        rw [← comm.eq, mul_assoc, hK, mul_one]
      change (g ^ (a + 1))⁻¹ * cs.simple i * g ^ (a + 1) = cs.simple (opp i)
      rw [hi, hd, show L * K * cs.simple i * (K * L) = L * (K * cs.simple i * K) * L by group,
        hk, (F9.Glue.opp_univ_spec cs).2.1 i]
  have lastPerm : (P2L2.blk χ (m * h + 1)).Perm (P2L2.blk χ 1) := by
    let b := m / 2
    by_cases he : m = 2 * b
    · rw [show m * h + 1 = 2 * b * h + 1 by rw [he], HXP2T1Aux.blk_even_period cs χ b 1]
    · have ho : m = 2 * b + 1 := by dsimp [b] at he ⊢; omega
      rw [show m * h + 1 = 2 * b * h + (h + 1) by rw [ho, add_mul, one_mul]; omega,
        HXP2T1Aux.blk_even_period cs χ b (h + 1)]
      exact last₁
  exact lastPerm

open Classical in
theorem lemma3_at_of_principal {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M)
    (periodFalling :
      let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
      let H (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun u v =>
        if v.val=u.val*t ∧ PRINTBR.reflLen cs v.val=PRINTBR.reflLen cs u.val+1 then 1 else 0
      ∀ e v : P2L2.NCt χ, e.val=1 → v.val ≠ 1 → ((p.reverse.map (fun t => 1+H t)).prod) e v=1)
    (X : Submodule ℝ (B →₀ ℝ)) (m : ℕ) (hm : 1 ≤ m) :
    (∀ U : Finset B, (P2L3.FU cs χ U X m : ℤ)=P2L3.sU (Module.finrank ℝ X) U*P2L3.KnegU cs χ U X m) ∧
    (P2L3.Fall cs χ X m : ℤ)=∑ U : Finset B, P2L3.sU (Module.finrank ℝ X) U*P2L3.KnegU cs χ U X m := by
  classical
  let g := PRINTBR.coxC χ
  let K := χ.prod true
  let J := χ.prod false
  let L := F9.longest cs Set.univ
  let h := P2L2.hC χ
  have aw : F9.altProd K J h = L ∧ F9.altProd J K h = L :=
    F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)
  have hL : L⁻¹ = L := F9.Glue.longest_inv cs
  have hK : K * K = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) true
  have hJ : J * J = 1 := F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) false
  have hgi : g⁻¹ = J * K := by
    change (K * J)⁻¹ = J * K
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hK, inv_eq_of_mul_eq_one_right hJ]
  have base₀ (t : W) : t ∈ P2L2.blk χ 0 ↔ ∃ i, χ.colour i = true ∧ cs.simple i = t := by
    simp [P2L2.blk]
  have base₁ (t : W) : t ∈ P2L2.blk χ 1 ↔ ∃ i, χ.colour i = false ∧ cs.simple i = t := by
    simp [P2L2.blk]
  have shift (i a : ℕ) : P2L2.blk χ (i + 2 * a) =
      (P2L2.blk χ i).map (fun t => (g ^ a)⁻¹ * t * g ^ a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [show i + 2 * (a + 1) = (i + 2 * a) + 2 by omega]
      simp [P2L2.blk, ih, List.map_map, pow_succ, mul_assoc, Function.comp_def, g]
  let opp := F9.opp cs Set.univ
  have opInv : Function.Involutive opp := (F9.Glue.opp_univ_spec cs).1
  have reorder (b d : Bool) (col : ∀ i, χ.colour i = b ↔ χ.colour (opp i) = d) :
      (((Finset.univ.filter (fun i : B => χ.colour i = b)).toList).map (fun i => cs.simple (opp i))).Perm
        ((Finset.univ.filter (fun i : B => χ.colour i = d)).toList.map cs.simple) := by
    apply (List.perm_ext_iff_of_nodup
      ((Finset.nodup_toList _).map ((F9.Glue.simple_injective cs).comp opInv.injective))
      ((Finset.nodup_toList _).map (F9.Glue.simple_injective cs))).mpr
    intro t
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨opp i, (col i).mp hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨opp i, (col _).mpr (by rwa [opInv i]), by rw [opInv i]⟩
  have lastPerm : (P2L2.blk χ (m * h + 1)).Perm (P2L2.blk χ 1) := end_block_perm cs χ hirr m
  have last₁ : (P2L2.blk χ (h+1)).Perm (P2L2.blk χ 1) := by
    simpa only [one_mul] using end_block_perm cs χ hirr 1
  have last (t : W) (ht : t ∈ P2L2.blk χ (m * h + 1)) : t ∈ Set.range cs.simple := by
    obtain ⟨i, _, hi⟩ := (base₁ t).mp (lastPerm.mem_iff.mp ht)
    exact ⟨i, hi⟩
  let Pos := Fin (P2L2.word χ m).length
  have inBlock (p : Pos) : ((P2L2.word χ m).get p).2 ∈ P2L2.blk χ ((P2L2.word χ m).get p).1 := by
    have hp := (P2L2.word χ m).get_mem p
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hi
    simpa only [← he] using ht
  let idx (f : Finset Pos) := Finset.univ.filter (fun i => cs.simple i ∈ P2L3.endRefl χ m f)
  have image_idx (f : Finset Pos) : P2L3.endRefl χ m f = cs.simple '' (idx f : Set B) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, _, hh, he⟩ := (show t ∈ P2L3.endRefl χ m f from ht)
      have hp := inBlock p
      have simple : t ∈ Set.range cs.simple := by
        rcases hh with hz | hl
        · rw [hz, he] at hp
          obtain ⟨i, _, hi⟩ := (base₀ t).mp hp
          exact ⟨i, hi⟩
        · rw [hl, he] at hp
          exact last t hp
      obtain ⟨i, rfl⟩ := simple
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
  have index_iff (f : Finset Pos) (U : Finset B) :
      P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔ idx f = U := by
    rw [image_idx]
    constructor
    · intro he
      exact Finset.coe_injective (Set.image_injective.mpr (F9.Glue.simple_injective cs) he)
    · rintro rfl
      rfl
  let S := Finset.univ.filter (fun f : Finset Pos => P2L2.IsFace χ m f ∧
    P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * g)))
  have cardS : P2L3.Fall cs χ X m = S.card := by
    rw [P2L3.Fall, ← Set.ncard_coe_finset]
    congr 1
    ext f
    change _ ↔ f ∈ S
    simp only [Set.mem_setOf_eq, S, Finset.mem_filter, Finset.mem_univ, true_and, g]
  have cardU (U : Finset B) : P2L3.FU cs χ U X m = (S.filter (fun f => idx f = U)).card := by
    rw [P2L3.FU, ← Set.ncard_coe_finset]
    congr 1
    ext f
    change _ ↔ f ∈ S.filter (fun f => idx f = U)
    simp only [Set.mem_setOf_eq, S, Finset.mem_filter, Finset.mem_univ, true_and, g, index_iff, and_assoc]
  have partition : P2L3.Fall cs χ X m = ∑ U : Finset B, P2L3.FU cs χ U X m := by
    simp_rw [cardS, cardU]
    exact Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  suffices terms : ∀ U : Finset B, (P2L3.FU cs χ U X m : ℤ) =
      P2L3.sU (Module.finrank ℝ X) U * P2L3.KnegU cs χ U X m by
    refine ⟨terms, ?_⟩
    rw [partition, Nat.cast_sum]
    exact Finset.sum_congr rfl fun U _ => terms U
  intro U
  let A (b : Bool) := Finset.univ.filter (fun i : B => χ.colour i = b ∧ i ∉ U)
  have sides : A true ∪ A false = Finset.univ \ U := by
    ext i
    cases hc : χ.colour i <;> simp [A, hc]
  have disj : Disjoint (A true) (A false) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Bool.noConfusion ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
  have splitCard : (A true).card + (A false).card + U.card = Fintype.card B := by
    rw [← Finset.card_union_of_disjoint disj, sides, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U),
      Finset.card_univ]
  have parRank : PRINTBR.reflLen cs (P2L3.gU χ U) + U.card ≤ Fintype.card B := by
    let q := (A true).toList ++ (A false).toList
    have le := F9.Carter.reflLength_le_length cs (q.map cs.simple) (w := P2L3.gU χ U)
      (fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact cs.isReflection_simple i)
      (by simp [q, List.prod_append, P2L3.gU, A])
    simp only [List.length_map, q, List.length_append, Finset.length_toList] at le
    change PRINTBR.reflLen cs (P2L3.gU χ U) ≤ _ at le
    omega
  have cardEnd (f : Finset Pos) (hf : P2L3.endRefl χ m f = cs.simple '' (U : Set B)) :
      U.card ≤ f.card := by
    let labels := f.image (fun p => ((P2L2.word χ m).get p).2)
    have sub : P2L3.endRefl χ m f ⊆ (labels : Set W) := by
      rintro t ⟨p, hp, _, he⟩
      exact Finset.mem_image.mpr ⟨p, hp, he⟩
    have le := Set.ncard_le_ncard sub
    rw [hf, Set.ncard_image_of_injective _ (F9.Glue.simple_injective cs),
      Set.ncard_coe_finset, Set.ncard_coe_finset] at le
    exact le.trans (Finset.card_image_le)
  by_cases excess : Module.finrank ℝ X < U.card
  · have zeroF : P2L3.FU cs χ U X m = 0 := by
      unfold P2L3.FU
      rw [show {f : Finset Pos | P2L2.IsFace χ m f ∧
          P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹ * g)) ∧
          P2L3.endRefl χ m f = cs.simple '' (U : Set B)} = ∅ from Set.eq_empty_iff_forall_notMem.mpr (by
        intro f hf
        have hcard := HXP2T1Aux.face_card_of_type cs χ hf.1 hf.2.1
        have le := cardEnd f hf.2.2
        omega), Set.ncard_empty]
    have zeroK : P2L3.KnegU cs χ U X m = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      have nh : ¬ P2L2.SameType cs X (PRINTBR.fixSp cs u.val) := by
        intro ht
        have rank : PRINTBR.reflLen cs u.val + Module.finrank ℝ (PRINTBR.fixSp cs u.val) =
            Fintype.card B := F9.carter_reflLength_add_finrank_ker cs u.val
        have size := HXP2T1Aux.sameType_finrank cs ht
        have le := u.property
        unfold PRINTBR.absOrd at le
        omega
      exact Finset.sum_eq_zero fun v _ => if_neg (fun he => nh he.1)
    rw [zeroF, zeroK, mul_zero, Nat.cast_zero]
  · have small : U.card ≤ Module.finrank ℝ X := Nat.le_of_not_gt excess
    by_cases hx : X = ⊥
    · subst X
      have hU : U = ∅ := Finset.card_eq_zero.mp (by simpa only [finrank_bot, Nat.le_zero] using small)
      subst U
      obtain ⟨p, hp⟩ := HXP2T1Aux.Kpos_Kneg_polynomial cs χ ⊥
      have ep : p = 1 := by
        apply HXP2T1Aux.poly_eq_of_positive
        intro j _
        simp [(hp j).1, HXP2T1Aux.Kpos_bot cs χ j]
      have hn := (hp m).2
      rw [ep, Polynomial.eval_one] at hn
      have one : P2L2.Kneg cs χ ⊥ m = 1 := by exact_mod_cast hn.symm
      rw [HXP2T1Aux.FU_empty, HXP2T1Aux.KnegU_empty, (HXP2T1Aux.face_counts_bot cs χ m).2, one]
      simp [P2L3.sU]
    · let D (b : Bool) := U.filter (fun i : B => χ.colour i = b)
      let factors (T : Finset B) := (T.toList.map cs.simple).prod
      let E (b : Bool) := factors (D b)
      let R (b : Bool) := factors (A b)
      have factorEq (T : Finset B) (comm) : factors T = T.noncommProd cs.simple comm := by
        have extract (Z : Multiset W) (l : List W) (he : Z = ↑l) (c) : Z.noncommProd c = l.prod := by
          subst Z
          exact Multiset.noncommProd_coe _ _
        unfold factors Finset.noncommProd
        exact (extract _ _ (by rw [← Multiset.map_coe, Finset.coe_toList]) _).symm
      have splitColour (b : Bool) (s t : Finset B) (hs : Disjoint s t)
          (hu : s ∪ t = Finset.univ.filter (fun i : B => χ.colour i = b)) :
          χ.prod b = factors s * factors t := by
        have comm : Set.Pairwise (↑(s ∪ t) : Set B) (fun i j => Commute (cs.simple i) (cs.simple j)) := by
          intro i hi j hj _
          rw [hu] at hi hj
          exact χ.comm i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
        calc
          _ = (s ∪ t).noncommProd cs.simple comm := by
            unfold F16.Bicolouring.prod
            congr 1
            exact hu.symm
          _ = _ := by
            rw [Finset.noncommProd_union_of_disjoint hs]
            congr 1 <;> symm <;> apply factorEq
      have unionCol (b : Bool) : D b ∪ A b = Finset.univ.filter (fun i : B => χ.colour i = b) := by
        ext i
        by_cases hi : i ∈ U <;> simp [D, A, hi]
      have disjCol (b : Bool) : Disjoint (D b) (A b) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mp hi).1
      have gSplit : g = E true * P2L3.gU χ U * E false := by
        change χ.prod true * χ.prod false = E true * (R true * R false) * E false
        rw [splitColour true _ _ (disjCol true) (unionCol true),
          splitColour false _ _ (disjCol false).symm ((Finset.union_comm _ _).trans (unionCol false))]
        simp [E, R, mul_assoc]
      have dCard : (D true).card + (D false).card = U.card := by
        have hu : D true ∪ D false = U := by ext i; cases hc : χ.colour i <;> simp [D, hc]
        have hd : Disjoint (D true) (D false) := by
          apply Finset.disjoint_left.mpr
          intro i hi hj
          exact Bool.noConfusion ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
        rw [← Finset.card_union_of_disjoint hd, hu]
      have wordBound (v : W) :
          PRINTBR.reflLen cs (E true * v * E false) ≤ U.card + PRINTBR.reflLen cs v := by
        obtain ⟨q, hq, hqref, hqprod⟩ := F9.Carter.exists_list_reflLength cs v
        let left := (D true).toList.map cs.simple
        let right := (D false).toList.map cs.simple
        have reflS (s : Finset B) : ∀ t ∈ s.toList.map cs.simple, cs.IsReflection t := by
          intro t ht
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
          exact cs.isReflection_simple i
        have le := F9.Carter.reflLength_le_length cs (left ++ q ++ right) (w := E true * v * E false)
          (fun t ht => by
            rcases List.mem_append.mp ht with hq' | ht'
            · rcases List.mem_append.mp hq' with hl | hq'
              · exact reflS _ t hl
              · exact hqref t hq'
            · exact reflS _ t ht')
          (by simp [List.prod_append, hqprod, left, right, E, factors, mul_assoc])
        simp only [left, right, List.length_append, List.length_map, Finset.length_toList, hq] at le
        change PRINTBR.reflLen cs (E true * v * E false) ≤ _ + PRINTBR.reflLen cs v + _ at le
        omega
      have ambientRank : PRINTBR.reflLen cs g = Fintype.card B :=
        HXP2T1Aux.length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)
      have rankU : PRINTBR.reflLen cs (P2L3.gU χ U) + U.card = Fintype.card B := by
        have low := wordBound (P2L3.gU χ U)
        rw [← gSplit, ambientRank] at low
        omega
      have triangle (u v : W) : PRINTBR.reflLen cs (u * v) ≤ PRINTBR.reflLen cs u + PRINTBR.reflLen cs v := by
        obtain ⟨s, hs, hrs, hps⟩ := F9.Carter.exists_list_reflLength cs u
        obtain ⟨t, ht, hrt, hpt⟩ := F9.Carter.exists_list_reflLength cs v
        have le := F9.Carter.reflLength_le_length cs (s ++ t)
          (fun x hx => (List.mem_append.mp hx).elim (hrs x) (hrt x)) (by rw [List.prod_append, hps, hpt])
        simp only [List.length_append, hs, ht] at le
        exact le
      have compLen (v : W) : PRINTBR.reflLen cs ((E true * v * E false)⁻¹ * g) =
          PRINTBR.reflLen cs (v⁻¹ * P2L3.gU χ U) := by
        rw [gSplit, show (E true * v * E false)⁻¹ * (E true * P2L3.gU χ U * E false) =
          (E false)⁻¹ * (v⁻¹ * P2L3.gU χ U) * ((E false)⁻¹)⁻¹ by group, HXPRINTBR.reflLen_conj]
      have removeEnds (v : W) (r : ℕ) (bound : PRINTBR.reflLen cs v ≤ r) :
          (PRINTBR.reflLen cs (E true * v * E false) = U.card + r ∧
            PRINTBR.absOrd cs (E true * v * E false) g) ↔
            PRINTBR.reflLen cs v = r ∧ PRINTBR.absOrd cs v (P2L3.gU χ U) := by
        have topLe := wordBound v
        have botLe := triangle (E true * v * E false) ((E true * v * E false)⁻¹ * g)
        rw [mul_inv_cancel_left, compLen, ambientRank] at botLe
        unfold PRINTBR.absOrd
        rw [compLen, ambientRank]
        omega
      let lab (p : Pos) := (P2L2.word χ m).get p
      let lastTag := m * h + 1
      let tag (i : B) := if χ.colour i = true then 0 else lastTag
      let tagged (j : ℕ) := (P2L2.blk χ j).map (fun t => (j, t))
      let mid := ((List.range (m*h)).map Nat.succ).flatMap tagged
      have wordSplit : P2L2.word χ m = tagged 0 ++ mid ++ tagged lastTag := by
        change (List.range ((m*h+1)+1)).flatMap tagged = _
        rw [List.range_succ, List.flatMap_append, List.range_succ_eq_map]
        simp [mid, lastTag, List.append_assoc]
      have blockND (j : ℕ) : (P2L2.blk χ j).Nodup := by
        induction j using Nat.strong_induction_on with
        | h j ih =>
          cases j with
          | zero => exact (Finset.nodup_toList _).map (F9.Glue.simple_injective cs)
          | succ j =>
            cases j with
            | zero => exact (Finset.nodup_toList _).map (F9.Glue.simple_injective cs)
            | succ j =>
              exact (ih j (by omega)).map (fun x y he => by
                change g⁻¹ * x * g = g⁻¹ * y * g at he
                exact mul_left_cancel (mul_right_cancel he))
      have wordND : (P2L2.word χ m).Nodup := by
        apply List.nodup_flatMap.mpr
        refine ⟨fun j _ => (blockND j).map (fun _ _ he => congrArg Prod.snd he), ?_⟩
        apply List.Pairwise.imp _ List.nodup_range
        intro i j hij x hxi hxj
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hxi
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hxj
        exact hij (congrArg Prod.fst (hu.trans hv.symm))
      have labInj : Function.Injective lab := List.nodup_iff_injective_get.mp wordND
      have boundTag (p : Pos) : (lab p).1 ≤ lastTag := by
        obtain ⟨j, hj, htag⟩ := List.mem_flatMap.mp ((P2L2.word χ m).get_mem p)
        obtain ⟨t, _, he⟩ := List.mem_map.mp htag
        have := List.mem_range.mp hj
        change ((P2L2.word χ m).get p).1 ≤ _
        rw [← he]
        dsimp [lastTag, h] at *
        omega
      have hasEnd (i : B) : ∃ p : Pos, lab p = (tag i, cs.simple i) := by
        apply List.mem_iff_get.mp
        apply List.mem_flatMap.mpr
        refine ⟨tag i, List.mem_range.mpr ?_, List.mem_map.mpr ⟨cs.simple i, ?_, rfl⟩⟩
        · dsimp [tag, lastTag, h]; split <;> omega
        · cases hc : χ.colour i with
          | true => simpa [tag, hc] using (base₀ _).mpr ⟨i, hc, rfl⟩
          | false =>
            have hb := lastPerm.mem_iff.mpr ((base₁ _).mpr ⟨i, hc, rfl⟩)
            simpa [tag, hc, lastTag] using hb
      choose endAt endAt_spec using hasEnd
      have endInj : Function.Injective endAt := by
        intro i j hij
        have eq := (endAt_spec i).symm.trans ((congrArg lab hij).trans (endAt_spec j))
        exact F9.Glue.simple_injective cs (congrArg Prod.snd eq)
      let ends (p : Pos) := (lab p).1 = 0 ∨ (lab p).1 = lastTag
      have atEnd (i : B) : ends (endAt i) := by simp only [ends, endAt_spec, tag]; split <;> simp
      have endOnto (p : Pos) (hp : ends p) : ∃ i, endAt i = p := by
        have hi := inBlock p
        change (lab p).2 ∈ P2L2.blk χ (lab p).1 at hi
        rcases hp with hz | hz
        · rw [hz] at hi
          obtain ⟨i, hc, hs⟩ := (base₀ _).mp hi
          refine ⟨i, labInj ?_⟩
          rw [endAt_spec]
          exact Prod.ext (by simp [tag, hc, hz]) hs
        · rw [hz] at hi
          obtain ⟨i, hc, hs⟩ := (base₁ _).mp (lastPerm.mem_iff.mp hi)
          refine ⟨i, labInj ?_⟩
          rw [endAt_spec]
          exact Prod.ext (by simp [tag, hc, hz]) hs
      let fixed := U.image endAt
      have cardFixed : fixed.card = U.card := Finset.card_image_of_injective _ endInj
      have endMem (f : Finset Pos) (i : B) :
          cs.simple i ∈ P2L3.endRefl χ m f ↔ endAt i ∈ f := by
        constructor
        · rintro ⟨p, hp, hEnd, hv⟩
          obtain ⟨j, rfl⟩ := endOnto p hEnd
          change (lab (endAt j)).2 = cs.simple i at hv
          rw [endAt_spec] at hv
          rwa [← F9.Glue.simple_injective cs hv]
        · intro hp
          exact ⟨endAt i, hp, atEnd i, congrArg Prod.snd (endAt_spec i)⟩
      have sameEnds (f : Finset Pos) :
          P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔
          ∀ i, endAt i ∈ f ↔ i ∈ U := by
        rw [index_iff]
        constructor
        · intro eq i
          rw [← eq, ← endMem]
          simp [idx]
        · intro he
          ext i
          simp [idx, endMem, he]
      have posDef (f : Finset Pos) : P2L2.IsPos χ m f ↔ ∀ p ∈ f, ¬ends p := by
        constructor
        · intro hp p hpf he
          exact he.elim (hp p hpf).1 (hp p hpf).2
        · intro hp p hpf
          exact ⟨fun he => hp p hpf (Or.inl he), fun he => hp p hpf (Or.inr he)⟩
      let inside (f : Finset Pos) := f.filter (fun p => ¬ends p)
      have inside_pos (f : Finset Pos) : P2L2.IsPos χ m (inside f) :=
        (posDef _).mpr fun _ hp => (Finset.mem_filter.mp hp).2
      have joinEnds {q : Finset Pos} (hq : P2L2.IsPos χ m q) :
          P2L3.endRefl χ m (fixed ∪ q) = cs.simple '' (U : Set B) := by
        apply (sameEnds _).mpr
        intro i
        have hn : endAt i ∉ q := fun hp => (posDef _).mp hq _ hp (atEnd i)
        simp [fixed, hn, Finset.mem_image, endInj.eq_iff]
      have disjEnds {q : Finset Pos} (hq : P2L2.IsPos χ m q) : Disjoint fixed q := by
        apply Finset.disjoint_left.mpr
        rintro p hp hq'
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
        exact (posDef _).mp hq _ hq' (atEnd i)
      have join_inside (f : Finset Pos) (hf : P2L3.endRefl χ m f = cs.simple '' (U : Set B)) :
          fixed ∪ inside f = f := by
        ext p
        by_cases he : ends p
        · obtain ⟨i, rfl⟩ := endOnto p he
          have hmemb := (sameEnds f).mp hf i
          simp [fixed, inside, he, Finset.mem_image, endInj.eq_iff, hmemb]
        · have hn : p ∉ fixed := by
            rintro hp
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            exact he (atEnd i)
          simp [inside, he, hn]
      have inside_join {q : Finset Pos} (hq : P2L2.IsPos χ m q) : inside (fixed ∪ q) = q := by
        ext p
        by_cases he : ends p
        · have hn : p ∉ q := fun hq' => (posDef _).mp hq p hq' he
          simp [inside, he, hn]
        · have hn : p ∉ fixed := by
            rintro hp
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            exact he (atEnd i)
          simp [inside, he, hn]
      let flag (f : Finset Pos) (z : ℕ × W) := decide (∃ p ∈ f, lab p = z)
      have flag_lab (f : Finset Pos) (p : Pos) : flag f (lab p) = decide (p ∈ f) := by
        simp [flag, labInj.eq_iff]
      let piece (q : List (ℕ × W)) (f : Finset Pos) := ((q.filter (flag f)).map Prod.snd).prod
      have trace (f : Finset Pos) :
          P2L2.prodL χ m f = piece (tagged 0) f * piece mid f * piece (tagged lastTag) f := by
        have e : P2L2.prodL χ m f = piece (P2L2.word χ m) f := by
          have enum : (List.finRange (P2L2.word χ m).length).map lab = P2L2.word χ m :=
            List.map_get_finRange _
          have pred : flag f ∘ lab = (fun p => decide (p ∈ f)) := funext (flag_lab f)
          unfold piece
          rw [← enum, List.filter_map, pred, List.map_map]
          rfl
        rw [e, wordSplit]
        simp [piece, List.prod_append, mul_assoc]
      have pieceBlock (j : ℕ) (f : Finset Pos) :
          piece (tagged j) f = ((P2L2.blk χ j).filter (fun t => flag f (j,t))).prod := by
        simp [piece, tagged, List.filter_map, List.map_map, Function.comp_def]
      have side (b : Bool) (j : ℕ)
          (hb : ∀ t, t ∈ P2L2.blk χ j ↔ ∃ i, χ.colour i = b ∧ cs.simple i = t)
          (hj : ∀ i, χ.colour i = b → tag i = j)
          (f : Finset Pos) (hf : P2L3.endRefl χ m f = cs.simple '' (U : Set B)) :
          piece (tagged j) f = E b := by
        let z := (P2L2.blk χ j).filter (fun t => flag f (j,t))
        have mem (t : W) : t ∈ z ↔ ∃ i ∈ D b, cs.simple i = t := by
          constructor
          · intro ht
            obtain ⟨ht, hflag⟩ := List.mem_filter.mp ht
            obtain ⟨i,hc,rfl⟩ := (hb t).mp ht
            have eq : lab (endAt i) = (j, cs.simple i) := by rw [endAt_spec, hj i hc]
            have hpos : endAt i ∈ f := by
              change flag f (j,cs.simple i) = true at hflag
              rwa [← eq, flag_lab, decide_eq_true_eq] at hflag
            exact ⟨i, Finset.mem_filter.mpr ⟨(sameEnds _).mp hf _ |>.mp hpos, hc⟩, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            obtain ⟨hu,hc⟩ := Finset.mem_filter.mp hi
            refine List.mem_filter.mpr ⟨(hb _).mpr ⟨i,hc,rfl⟩, ?_⟩
            have eq : lab (endAt i) = (j, cs.simple i) := by rw [endAt_spec, hj i hc]
            change flag f (j,cs.simple i) = true
            rw [← eq, flag_lab, decide_eq_true_eq]
            exact ((sameEnds _).mp hf _).mpr hu
        have perm : ((D b).toList.map cs.simple).Perm z := by
          apply (List.perm_ext_iff_of_nodup
            ((Finset.nodup_toList _).map (F9.Glue.simple_injective cs)) ((blockND j).filter _)).mpr
          intro t
          simp only [List.mem_map, Finset.mem_toList]
          exact (mem t).symm
        have commuting : ((D b).toList.map cs.simple).Pairwise Commute := by
          apply List.pairwise_map.mpr
          apply List.pairwise_of_forall_mem_list
          intro i hi l hl
          exact χ.comm i l ((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2.trans
            (Finset.mem_filter.mp (Finset.mem_toList.mp hl)).2.symm)
        rw [pieceBlock]
        exact (perm.prod_eq' commuting).symm
      have noEndPiece (q : Finset Pos) (hq : P2L2.IsPos χ m q) (j : ℕ) (hj : j = 0 ∨ j = lastTag) :
          piece (tagged j) q = 1 := by
        rw [pieceBlock]
        have empty : (P2L2.blk χ j).filter (fun t => flag q (j,t)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro t _ ht
          obtain ⟨p, hp, eq⟩ := of_decide_eq_true ht
          apply (posDef _).mp hq _ hp
          simp only [ends, eq]
          exact hj
        rw [empty, List.prod_nil]
      have midTag (z : ℕ × W) (hz : z ∈ mid) : z.1 ≠ 0 ∧ z.1 ≠ lastTag := by
        obtain ⟨j, hj, ht⟩ := List.mem_flatMap.mp hz
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
        have := List.mem_range.mp hi
        dsimp [lastTag]
        omega
      have joinProd {q : Finset Pos} (hq : P2L2.IsPos χ m q) :
          P2L2.prodL χ m (fixed ∪ q) = E true * P2L2.prodL χ m q * E false := by
        have middle : piece mid (fixed ∪ q) = piece mid q := by
          unfold piece
          congr 2
          apply List.filter_congr
          intro z hz
          have hn : ∀ p ∈ fixed, lab p ≠ z := by
            intro p hp eq
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
            have he := atEnd i
            change (lab (endAt i)).1 = 0 ∨ (lab (endAt i)).1 = lastTag at he
            rw [eq] at he
            exact he.elim (midTag z hz).1 (midTag z hz).2
          unfold flag
          congr 1
          apply propext
          constructor
          · rintro ⟨p,hp,e⟩
            exact ⟨p, (Finset.mem_union.mp hp).resolve_left (fun hfix => hn p hfix e), e⟩
          · rintro ⟨p,hp,e⟩
            exact ⟨p, Finset.mem_union_right _ hp, e⟩
        have front := side true 0 base₀ (fun i hi => by simp [tag, hi]) _ (joinEnds hq)
        have back := side false lastTag (fun t => lastPerm.mem_iff.trans (base₁ t))
          (fun i hi => by simp [tag, hi]) _ (joinEnds hq)
        rw [trace (fixed ∪ q), front, back, middle, trace q,
          noEndPiece q hq 0 (Or.inl rfl), noEndPiece q hq lastTag (Or.inr rfl), one_mul, mul_one]
      have fixConj (s v : W) : PRINTBR.fixSp cs (s * v * s⁻¹) =
          (PRINTBR.fixSp cs v).map (HXPRINTBR.sg cs s) := by
        ext x
        constructor
        · intro hx
          have eq := HXPRINTBR.mem_fix.mp hx
          rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul] at eq
          have he := congrArg (HXPRINTBR.sg cs s⁻¹) eq
          rw [HXPRINTBR.sg_inv_sg] at he
          exact ⟨_, HXPRINTBR.mem_fix.mpr he, HXPRINTBR.sg_sg_inv cs s x⟩
        · rintro ⟨y, hy, rfl⟩
          apply HXPRINTBR.mem_fix.mpr
          rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix.mp hy]
      have typeForward (s v : W) (ht : P2L2.SameType cs X (PRINTBR.fixSp cs v)) :
          P2L2.SameType cs X (PRINTBR.fixSp cs (s * v * s⁻¹)) := by
        obtain ⟨a, ha⟩ := ht
        refine ⟨s * a, ?_⟩
        rw [fixConj, ha, ← Submodule.map_comp, map_mul] <;> rfl
      have compType (v : W) :
          P2L2.SameType cs X (PRINTBR.fixSp cs ((E true * v * E false)⁻¹ * g)) ↔
          P2L2.SameType cs X (PRINTBR.fixSp cs (v⁻¹ * P2L3.gU χ U)) := by
        have eq : (E true * v * E false)⁻¹ * g = (E false)⁻¹ * (v⁻¹ * P2L3.gU χ U) * E false := by
          rw [gSplit]; group
        constructor
        · intro ht
          have ht' := typeForward (E false) _ ht
          rwa [eq, show E false * ((E false)⁻¹ * (v⁻¹ * P2L3.gU χ U) * E false) * (E false)⁻¹ =
            v⁻¹ * P2L3.gU χ U by group] at ht'
        · intro ht
          rw [eq]
          simpa only [inv_inv] using typeForward (E false)⁻¹ _ ht
      have blockRef (j : ℕ) (t : W) (ht : t ∈ P2L2.blk χ j) : cs.IsReflection t := by
        induction j using Nat.strong_induction_on generalizing t with
        | h j ih =>
          rcases j with _ | j
          · obtain ⟨i, _, rfl⟩ := (base₀ _).mp ht
            exact cs.isReflection_simple i
          · rcases j with _ | j
            · obtain ⟨i, _, rfl⟩ := (base₁ _).mp ht
              exact cs.isReflection_simple i
            · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
              simpa only [inv_inv] using HXPRINTBR.isRefl_conj cs g⁻¹ (ih j (by omega) v hv)
      have subLength (f : Finset Pos) : PRINTBR.reflLen cs (P2L2.prodL χ m f) ≤ f.card := by
        let selected := (List.finRange (P2L2.word χ m).length).filter (fun p => decide (p ∈ f))
        have toSet : selected.toFinset = f := by ext p; simp [selected, Pos]
        have slen := List.toFinset_card_of_nodup ((List.nodup_finRange _).filter (fun p : Pos => decide (p ∈ f)))
        have eq : selected.length = f.card := slen.symm.trans (congrArg Finset.card toSet)
        have le := F9.Carter.reflLength_le_length cs (selected.map (fun p => (lab p).2)) (w := P2L2.prodL χ m f)
          (fun t ht => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
            exact blockRef _ _ (inBlock p)) rfl
        rw [List.length_map, eq] at le
        exact le
      let adm (q : Finset Pos) := P2L2.IsPos χ m q ∧
        PRINTBR.reflLen cs (P2L2.prodL χ m q) = q.card ∧
        PRINTBR.absOrd cs (P2L2.prodL χ m q) (P2L3.gU χ U) ∧
        P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m q)⁻¹ * P2L3.gU χ U))
      have transfer {q : Finset Pos} (hq : P2L2.IsPos χ m q) :
          (P2L2.IsFace χ m (fixed ∪ q) ∧
            P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m (fixed ∪ q))⁻¹ * g))) ↔ adm q := by
        unfold P2L2.IsFace adm
        rw [joinProd hq, Finset.card_union_of_disjoint (disjEnds hq), cardFixed,
          removeEnds _ _ (subLength q), compType]
        tauto
      let Q := Finset.univ.filter adm
      have interior : P2L3.FU cs χ U X m = Q.card := by
        rw [P2L3.FU, ← Set.ncard_coe_finset]
        apply Set.ncard_congr (fun f _ => inside f)
        · intro f hf
          obtain ⟨face, type, edge⟩ := hf
          have ht := (transfer (inside_pos f)).mp (by rw [join_inside f edge]; exact ⟨face, type⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        · intro f f' hf hf' he
          rw [← join_inside f hf.2.2, ← join_inside f' hf'.2.2, he]
        · intro q hq
          have ha := (Finset.mem_filter.mp hq).2
          have ht := (transfer ha.1).mpr ha
          exact ⟨fixed ∪ q, ⟨ht.1, ht.2, joinEnds ha.1⟩, inside_join ha.1⟩
      let I := P2L3.NCU χ U
      let c : I := ⟨P2L3.gU χ U, HXP2T1Aux.absOrd_self cs _⟩
      let w (q : Finset Pos) := (P2L2.prodL χ m q)⁻¹ * P2L3.gU χ U
      let A₁ := P2L3.zetaU χ U
      let raw (u : I) := Finset.univ.filter (fun q : Finset Pos =>
        P2L2.IsPos χ m q ∧ PRINTBR.reflLen cs (P2L2.prodL χ m q) = q.card ∧ w q = u.val)
      have compOrd (v : W) : PRINTBR.absOrd cs v c.val ↔ PRINTBR.absOrd cs (v⁻¹ * c.val) c.val := by
        have e : (v⁻¹ * c.val)⁻¹ * c.val = c.val⁻¹ * v * (c.val⁻¹)⁻¹ := by group
        unfold PRINTBR.absOrd
        rw [e, HXPRINTBR.reflLen_conj, add_comm]
      let label (q : Finset Pos) : I := if hc : PRINTBR.absOrd cs (w q) c.val then ⟨w q, hc⟩ else c
      have valid {q} (ha : adm q) : (label q).val = w q := by
        have hc : PRINTBR.absOrd cs (w q) c.val := (compOrd _).mp ha.2.2.1
        simp only [label, dif_pos hc]
      let keep (u : I) := P2L2.SameType cs X (PRINTBR.fixSp cs u.val)
      have fiber (u : I) : (Q.filter (fun q => label q = u)).card =
          if keep u then (raw u).card else 0 := by
        by_cases ht : keep u
        · rw [if_pos ht]
          congr 1
          ext q
          simp only [Q, raw, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨ha, hl⟩
            exact ⟨ha.1, ha.2.1, (valid ha).symm.trans (congrArg Subtype.val hl)⟩
          · rintro ⟨hp, hlen, he⟩
            have ho : PRINTBR.absOrd cs (w q) c.val := he ▸ u.property
            have hty : P2L2.SameType cs X (PRINTBR.fixSp cs (w q)) := he ▸ ht
            have ha : adm q := ⟨hp, hlen, (compOrd _).mpr ho, hty⟩
            exact ⟨ha, Subtype.ext ((valid ha).trans he)⟩
        · rw [if_neg ht, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro q hq
          obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
          have ha : adm q := (Finset.mem_filter.mp hq).2
          apply ht
          have eq := (valid ha).symm.trans (congrArg Subtype.val he)
          change P2L2.SameType cs X (PRINTBR.fixSp cs u.val)
          rw [← eq]
          exact ha.2.2.2
      have first : P2L3.FU cs χ U X m = ∑ u : I, if keep u then (raw u).card else 0 := by
        rw [interior, Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := label)
          (s := Q) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun u _ => fiber u
      have column : P2L3.KnegU cs χ U X m = ∑ u : I, if keep u then (A₁⁻¹ ^ m) u c else 0 := by
        unfold P2L3.KnegU
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_eq_single c]
        · simp [A₁, keep, c]
        · intro v _ hvc
          exact if_neg (fun he => hvc (Subtype.ext he.2))
        · simp
      rw [first, column, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : keep u
      · simp only [if_pos hu]
        have rank_u : PRINTBR.reflLen cs u.val + Module.finrank ℝ X = Fintype.card B := by
          have hc : PRINTBR.reflLen cs u.val + Module.finrank ℝ (PRINTBR.fixSp cs u.val) =
              Fintype.card B := F9.carter_reflLength_add_finrank_ker cs u.val
          rwa [HXP2T1Aux.sameType_finrank cs hu] at hc
        have rc : PRINTBR.reflLen cs c.val + U.card = Fintype.card B := rankU
        by_cases top : u = c
        · subst u
          have equalDim : Module.finrank ℝ X = U.card := by omega
          have count : raw c = {∅} := by
            ext q
            simp only [raw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hlen, he⟩
              change (P2L2.prodL χ m q)⁻¹ * c.val = c.val at he
              have e : P2L2.prodL χ m q = 1 := by
                have hi : (P2L2.prodL χ m q)⁻¹ = 1 := mul_right_cancel (he.trans (one_mul c.val).symm)
                simpa using congrArg Inv.inv hi
              rw [e, show PRINTBR.reflLen cs 1 = 0 from F9.Carter.reflLength_one cs] at hlen
              exact Finset.card_eq_zero.mp hlen.symm
            · rintro rfl
              simp [P2L2.IsPos, P2L2.prodL, w, c,
                show PRINTBR.reflLen cs 1 = 0 from F9.Carter.reflLength_one cs]
          have row (v : I) : A₁ c v = (1 : Matrix I I ℤ) c v := by
            by_cases he : c = v
            · subst v
              simp [A₁, P2L3.zetaU, HXP2T1Aux.absOrd_self]
            · have hn : ¬PRINTBR.absOrd cs c.val v.val := by
                intro hv
                have hv' : PRINTBR.absOrd cs v.val c.val := v.property
                have same : PRINTBR.reflLen cs c.val = PRINTBR.reflLen cs v.val :=
                  le_antisymm (Nat.le.intro hv) (Nat.le.intro hv')
                exact he (Subtype.ext (HXP2T1Aux.eq_of_absOrd_of_eq_length cs hv same))
              simp [A₁, P2L3.zetaU, hn, he]
          have diag (a : ℕ) (v : I) : (A₁ ^ a) c v = (1 : Matrix I I ℤ) c v := by
            induction a with
            | zero => rfl
            | succ a ih =>
              calc
                _ = ((1 : Matrix I I ℤ) * A₁ ^ a) c v := by
                  simp only [pow_succ', Matrix.mul_apply, row] <;> rfl
                _ = _ := by simpa only [one_mul] using ih
          obtain ⟨p, hp⟩ := HXP2T1Aux.power_polynomial A₁
            (HXP2T1Aux.absOrd_nilpotent cs (fun v : I => v.val) Subtype.val_injective A₁ (fun _ _ => rfl)) c c
          have pone : p = 1 := by
            apply HXP2T1Aux.poly_eq_of_positive
            intro a _
            simp [(hp a).1, diag]
          have neg := (hp m).2
          rw [pone, Polynomial.eval_one] at neg
          have val : (A₁⁻¹ ^ m) c c = 1 := by exact_mod_cast neg.symm
          simp [count, val, P2L3.sU, equalDim, ← two_mul, pow_mul]
        · have proper : PRINTBR.reflLen cs u.val < PRINTBR.reflLen cs c.val := by
            refine lt_of_le_of_ne (Nat.le.intro u.property) ?_
            intro eq
            exact top (Subtype.ext (HXP2T1Aux.eq_of_absOrd_of_eq_length cs u.property eq))
          have rpos : 0 < PRINTBR.reflLen cs c.val - PRINTBR.reflLen cs u.val := Nat.sub_pos_of_lt proper
          have sign : P2L3.sU (Module.finrank ℝ X) U =
              (-1 : ℤ) ^ (PRINTBR.reflLen cs c.val - PRINTBR.reflLen cs u.val) := by
            have e : Module.finrank ℝ X + U.card =
                (PRINTBR.reflLen cs c.val - PRINTBR.reflLen cs u.val) + 2 * U.card := by omega
            rw [P2L3.sU, e, pow_add, pow_mul]
            norm_num
          rw [sign]
          let ell := PRINTBR.reflLen cs
          let H (t : W) : Matrix I I ℤ := fun a b =>
            if b.val = t * a.val ∧ ell b.val = ell a.val + 1 then 1 else 0
          have transOrd {x y z : W} (hxy : PRINTBR.absOrd cs x y) (hyz : PRINTBR.absOrd cs y z) :
              PRINTBR.absOrd cs x z := by
            have h1 := triangle x (x⁻¹ * z)
            have h2 := triangle (x⁻¹ * y) (y⁻¹ * z)
            rw [mul_inv_cancel_left] at h1
            rw [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at h2
            unfold PRINTBR.absOrd at *
            omega
          have refl_one {t : W} (ht : cs.IsReflection t) : ell t = 1 := by
            have hi := F9.Carter.reflLength_le_length cs [t] (w := t)
              (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ht) (by simp)
            have hne : t ≠ 1 := by
              obtain ⟨v,i,rfl⟩ := ht
              intro eq
              have si : cs.simple i = 1 := calc
                _ = v⁻¹ * (v * cs.simple i * v⁻¹) * v := by group
                _ = _ := by rw [eq]; group
              have bad := cs.length_simple i
              rw [si, cs.length_one] at bad
              omega
            have low : ell t ≠ 0 := fun hz => hne (HXP2T1Aux.eq_one_of_length_zero cs hz)
            change ell t ≤ 1 at hi
            omega
          have paths (l : List W) (hr : ∀ t ∈ l, cs.IsReflection t) (a b : I) :
              ((l.reverse.map H).prod) a b =
                if b.val = l.prod * a.val ∧ ell b.val = ell a.val + l.length then 1 else 0 := by
            induction l generalizing a b with
            | nil =>
              by_cases e : a = b
              · subst b; simp
              · have ne : b.val ≠ a.val := fun he => e (Subtype.ext he.symm)
                simp [e, ne]
            | cons t l ih =>
              have ht := hr t List.mem_cons_self
              have hrest : ∀ x ∈ l, cs.IsReflection x := fun x hx => hr x (List.mem_cons_of_mem _ hx)
              have len_t := refl_one ht
              have hlen : ell l.prod ≤ l.length := F9.Carter.reflLength_le_length cs l hrest rfl
              simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
                List.prod_append, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply, List.length_cons]
              by_cases hit : b.val = t * l.prod * a.val ∧ ell b.val = ell a.val + (l.length + 1)
              · refine Eq.trans ?_ (if_pos hit).symm
                let y := l.prod * a.val
                have eq : b.val = t * y := by simpa only [mul_assoc, y] using hit.1
                have hi : ell y ≤ ell l.prod + ell a.val := triangle _ _
                have lo : ell b.val ≤ ell t + ell y := eq ▸ triangle t y
                have rankY : ell y = ell a.val + l.length := by have := hit.2; omega
                have covered : PRINTBR.absOrd cs y b.val := by
                  have ed : ell (y⁻¹ * b.val) = 1 := by
                    rw [eq, show y⁻¹ * (t * y) = y⁻¹ * t * (y⁻¹)⁻¹ by group]
                    exact (HXPRINTBR.reflLen_conj cs y⁻¹ t).trans len_t
                  change ell y + ell (y⁻¹ * b.val) = ell b.val
                  rw [ed, rankY, hit.2]
                  omega
                let z : I := ⟨y, transOrd covered b.property⟩
                rw [Finset.sum_eq_single z]
                · rw [ih hrest a z]
                  have zy : z.val = l.prod * a.val := rfl
                  have zu : ell z.val = ell a.val + l.length := rankY
                  have bz : b.val = t * z.val := eq
                  have br : ell b.val = ell z.val + 1 := by rw [zu, hit.2]; omega
                  exact (congrArg₂ (· * ·) (if_pos (And.intro zy zu)) (if_pos (And.intro bz br))).trans (one_mul _)
                · intro v _ hv
                  rw [ih hrest a v]
                  have ne : v.val ≠ l.prod * a.val := fun he => hv (Subtype.ext he)
                  simp [ne]
                · simp
              · refine Eq.trans ?_ (if_neg hit).symm
                apply Finset.sum_eq_zero
                intro v _
                rw [ih hrest a v]
                by_cases ok : v.val = l.prod * a.val ∧ ell v.val = ell a.val + l.length
                · have bad : ¬(b.val = t * v.val ∧ ell b.val = ell v.val + 1) := by
                    rintro ⟨hb,hrb⟩
                    apply hit
                    exact ⟨by rw [hb,ok.1,mul_assoc], by omega⟩
                  exact mul_eq_zero_of_right _ (if_neg bad)
                · simp [ok]
          let letter (p : Pos) := (lab p).2
          let active := (List.finRange (P2L2.word χ m).length).filter (fun p : Pos => decide (¬ends p))
          let picks (l : List Pos) (f : Finset Pos) := (l.filter (fun p => decide (p ∈ f))).map letter
          let term (l : List Pos) (f : Finset Pos) := (((picks l f).reverse.map H).prod)
          let walk (l : List Pos) := (l.reverse.map (fun p => (1 : Matrix I I ℤ) + H (letter p))).prod
          have expand (l : List Pos) (hn : l.Nodup) :
              walk l = ∑ f ∈ l.toFinset.powerset, term l f := by
            induction l with
            | nil => simp [walk, term, picks]
            | cons x l ih =>
              have hx := (List.nodup_cons.mp hn).1
              have nd := (List.nodup_cons.mp hn).2
              have hx' : x ∉ l.toFinset := by simpa using hx
              have terms (f : Finset Pos) (hf : f ∈ l.toFinset.powerset) :
                  term (x :: l) f = term l f ∧
                  term (x :: l) (insert x f) = term l f * H (letter x) := by
                have non : x ∉ f := fun he => hx' (Finset.mem_powerset.mp hf he)
                have filt : l.filter (fun p => decide (p ∈ insert x f)) = l.filter (fun p => decide (p ∈ f)) := by
                  apply List.filter_congr
                  intro y hy
                  have ne : y ≠ x := fun he => hx (he ▸ hy)
                  simp [ne]
                have take₀ : (x :: l).filter (fun p => decide (p ∈ f)) =
                    l.filter (fun p => decide (p ∈ f)) := by rw [List.filter_cons_of_neg (by simpa using non)]
                have take₁ : (x :: l).filter (fun p => decide (p ∈ insert x f)) =
                    x :: l.filter (fun p => decide (p ∈ f)) := by rw [List.filter_cons_of_pos (by simp), filt]
                simp only [term, picks, take₀, take₁, List.map_cons, List.reverse_cons,
                  List.map_append, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, and_self]
              have walk_cons : walk (x :: l) = walk l + walk l * H (letter x) := by
                simp [walk, List.prod_append, mul_add]
              rw [walk_cons, ih nd, List.toFinset_cons, Finset.sum_powerset_insert hx', Finset.sum_mul]
              congr 1
              · exact Finset.sum_congr rfl fun f hf => (terms f hf).1.symm
              · exact Finset.sum_congr rfl fun f hf => (terms f hf).2.symm
          have activeMem (p : Pos) : p ∈ active ↔ ¬ends p := by simp [active, Pos]
          have positive (f : Finset Pos) : f ∈ active.toFinset.powerset ↔ P2L2.IsPos χ m f := by
            rw [Finset.mem_powerset, posDef]
            exact ⟨fun hf p hp => (activeMem p).mp (List.mem_toFinset.mp (hf hp)),
              fun hf p hp => List.mem_toFinset.mpr ((activeMem p).mpr (hf p hp))⟩
          have evalPicks {f : Finset Pos} (hf : f ∈ active.toFinset.powerset) :
              (picks active f).prod = P2L2.prodL χ m f ∧ (picks active f).length = f.card := by
            let base := List.finRange (P2L2.word χ m).length
            let sub := base.filter (fun p : Pos => decide (p ∈ f))
            have idf : active.filter (fun p => decide (p ∈ f)) = sub := by
              unfold active
              rw [List.filter_filter]
              apply List.filter_congr
              intro p _
              by_cases hp : p ∈ f
              · simp [hp, (posDef _).mp ((positive _).mp hf) _ hp]
              · simp [hp]
            have hset : sub.toFinset = f := by ext p; simp [sub, base, Pos]
            have hlen : sub.toFinset.card = sub.length := List.toFinset_card_of_nodup
              ((List.nodup_finRange _).filter (fun p : Pos => decide (p ∈ f)))
            rw [hset] at hlen
            simp only [picks, idf, List.length_map]
            exact ⟨rfl, hlen.symm⟩
          have rankV : ell (c.val * u.val⁻¹) + ell u.val = ell c.val := by
            have e : c.val * u.val⁻¹ = c.val * (u.val⁻¹ * c.val) * c.val⁻¹ := by group
            rw [e, show ell (c.val * (u.val⁻¹ * c.val) * c.val⁻¹) = ell (u.val⁻¹ * c.val) from
              HXPRINTBR.reflLen_conj cs _ _, add_comm]
            exact u.property
          have rawWalk : (walk active) u c = ((raw u).card : ℤ) := by
            rw [expand active ((List.nodup_finRange _).filter _), Matrix.sum_apply]
            have est (f : Finset Pos) (hf : f ∈ active.toFinset.powerset) :
                term active f u c = if f ∈ raw u then 1 else 0 := by
              have refls : ∀ t ∈ picks active f, cs.IsReflection t := by
                intro t ht
                obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
                exact blockRef _ _ (inBlock p)
              refine (paths _ refls u c).trans ?_
              rw [(evalPicks hf).1, (evalPicks hf).2]
              suffices test : (c.val = P2L2.prodL χ m f * u.val ∧ ell c.val = ell u.val + f.card) ↔
                  f ∈ raw u by
                by_cases he : f ∈ raw u
                · exact (if_pos (test.mpr he)).trans (if_pos he).symm
                · exact (if_neg (fun hx => he (test.mp hx))).trans (if_neg he).symm
              simp only [raw, Finset.mem_filter, Finset.mem_univ, true_and]
              have ep (hp : c.val = P2L2.prodL χ m f * u.val) :
                  P2L2.prodL χ m f = c.val * u.val⁻¹ := by rw [hp]; group
              constructor
              · rintro ⟨hp, hl⟩
                refine ⟨(positive _).mp hf, ?_, ?_⟩
                · change ell (P2L2.prodL χ m f) = f.card
                  rw [ep hp]; omega
                · change (P2L2.prodL χ m f)⁻¹ * c.val = u.val
                  rw [hp, inv_mul_cancel_left]
              · rintro ⟨_, hl, he⟩
                change (P2L2.prodL χ m f)⁻¹ * c.val = u.val at he
                have hp : c.val = P2L2.prodL χ m f * u.val := by rw [← he, mul_inv_cancel_left]
                refine ⟨hp, ?_⟩
                change ell (P2L2.prodL χ m f) = f.card at hl
                rw [ep hp] at hl
                omega
            rw [Finset.sum_congr rfl est, Finset.sum_boole]
            congr 2
            ext f
            simp only [Finset.mem_filter]
            exact and_iff_right_of_imp fun hf => (positive _).mpr (Finset.mem_filter.mp hf).2.1
          let letters (a n : ℕ) := (List.range n).flatMap (fun j => P2L2.blk χ (a + j + 1))
          let transferM (a n : ℕ) :=
            ((letters a n).reverse.map (fun t => (1 : Matrix I I ℤ) + H t)).prod
          have activeLetters : active.map letter = letters 0 (m*h) := by
            let pass (z : ℕ × W) := decide (z.1 ≠ 0 ∧ z.1 ≠ lastTag)
            have pred : (fun p : Pos => decide (¬ends p)) = pass ∘ lab := by
              funext p; simp [pass, ends, Function.comp_def]
            have select : active.map lab = mid := by
              unfold active
              rw [pred, ← List.filter_map, List.map_get_finRange, wordSplit]
              have zeroEdge (j : ℕ) (hj : j = 0 ∨ j = lastTag) : (tagged j).filter pass = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro z hz
                obtain ⟨t, _, rfl⟩ := List.mem_map.mp hz
                rcases hj with rfl | rfl <;> simp [pass]
              have middle : mid.filter pass = mid := List.filter_eq_self.mpr
                (fun z hz => decide_eq_true (midTag z hz))
              rw [List.filter_append, List.filter_append, zeroEdge 0 (Or.inl rfl),
                zeroEdge lastTag (Or.inr rfl), middle, List.nil_append, List.append_nil]
            change active.map (Prod.snd ∘ lab) = _
            rw [← List.map_map, select]
            simp [mid, letters, tagged, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
          have traceM : walk active = transferM 0 (m*h) := by
            unfold walk transferM
            rw [← activeLetters]
            simp [List.map_reverse, List.map_map, Function.comp_def]
          rw [← rawWalk, traceM]
          have firstH : (P2L2.blk χ h).Perm (P2L2.blk χ 0) := by
            let a := h / 2
            have cc := F9.lemmaCC cs hirr (F16.Glue.toF9 χ)
            by_cases he : h = 2 * a
            · have hp : g ^ a = L := (F9.Word.altProd_two_mul K J a).symm.trans (he ▸ aw.1)
              have hn : Even h := ⟨a, by omega⟩
              have col : ∀ i, χ.colour (opp i) = χ.colour i := cc.1.mp hn
              rw [show h = 0 + 2 * a by omega, shift]
              change (List.map _ (List.map cs.simple (Finset.univ.filter (fun i => χ.colour i = true)).toList)).Perm _
              rw [List.map_map]
              convert reorder true true (fun i => by rw [col i]) using 1 <;> try rfl
              apply List.map_congr_left
              intro i _
              change (g ^ a)⁻¹ * cs.simple i * g ^ a = cs.simple (opp i)
              rw [hp, hL, (F9.Glue.opp_univ_spec cs).2.1 i]
            · have ho : h = 2*a+1 := by dsimp [a] at he ⊢; omega
              have evenA : Even (2*a) := ⟨a, by omega⟩
              have swap : ∀ i, χ.colour (opp i) ≠ χ.colour i := cc.2.1.mp (show Odd h from ⟨a,ho⟩)
              have hp : (J * K) ^ a * J = L := by
                have hz := aw.2
                rwa [ho, F9.Word.altProd_succ_right, F9.Word.altProd_two_mul, if_pos evenA] at hz
              have hi : (g ^ a)⁻¹ = L * J := by rw [← inv_pow, hgi, ← hp, mul_assoc, hJ, mul_one]
              have hd : g^a = J * L := by
                simpa only [inv_inv, mul_inv_rev, hL, inv_eq_of_mul_eq_one_right hJ] using congrArg Inv.inv hi
              rw [show h = 1 + 2*a by omega, shift]
              change (List.map _ (List.map cs.simple (Finset.univ.filter (fun i => χ.colour i = false)).toList)).Perm _
              rw [List.map_map]
              have bs : ∀ x y : Bool, y ≠ x → (x = false ↔ y = true) := by decide
              convert reorder false true (fun i => bs _ _ (swap i)) using 1 <;> try rfl
              apply List.map_congr_left
              intro i hmem
              have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
              have comm : Commute (cs.simple i) J :=
                Finset.noncommProd_commute _ _ _ _ fun j hj => χ.comm i j (hc.trans (Finset.mem_filter.mp hj).2.symm)
              have hj' : J * cs.simple i * J = cs.simple i := by rw [← comm.eq, mul_assoc, hJ, mul_one]
              change (g ^ a)⁻¹ * cs.simple i * g ^ a = cs.simple (opp i)
              rw [hi, hd, show L * J * cs.simple i * (J * L) = L * (J * cs.simple i * J) * L by group,
                hj', (F9.Glue.opp_univ_spec cs).2.1 i]
          have period (j : ℕ) : (P2L2.blk χ (h+j)).Perm (P2L2.blk χ j) := by
            induction j using Nat.strong_induction_on with
            | h j ih =>
              rcases j with _|j
              · exact firstH
              · rcases j with _|j
                · exact last₁
                · rw [show h + (j+1+1) = (h+j)+2 by omega, P2L2.blk, P2L2.blk]
                  exact (ih j (by omega)).map _
          have periodN (a j : ℕ) : (P2L2.blk χ (a*h+j)).Perm (P2L2.blk χ j) := by
            induction a with
            | zero => simp
            | succ a ih =>
              rw [Nat.succ_mul, show a*h+h+j = h+(a*h+j) by omega]
              exact (period _).trans ih
          have commBlock (j : ℕ) (s t : W) (hs : s ∈ P2L2.blk χ j) (ht : t ∈ P2L2.blk χ j) :
              Commute s t := by
            induction j using Nat.strong_induction_on generalizing s t with
            | h j ih =>
              rcases j with _|j
              · obtain ⟨i,hi,rfl⟩ := (base₀ _).mp hs
                obtain ⟨k,hk,rfl⟩ := (base₀ _).mp ht
                exact χ.comm _ _ (hi.trans hk.symm)
              · rcases j with _|j
                · obtain ⟨i,hi,rfl⟩ := (base₁ _).mp hs
                  obtain ⟨k,hk,rfl⟩ := (base₁ _).mp ht
                  exact χ.comm _ _ (hi.trans hk.symm)
                · obtain ⟨s₀,hs₀,rfl⟩ := List.mem_map.mp hs
                  obtain ⟨t₀,ht₀,rfl⟩ := List.mem_map.mp ht
                  have eq := (ih j (by omega) s₀ t₀ hs₀ ht₀).eq
                  change (g⁻¹*s₀*g)*(g⁻¹*t₀*g) = (g⁻¹*t₀*g)*(g⁻¹*s₀*g)
                  calc
                    _ = g⁻¹*(s₀*t₀)*g := by group
                    _ = g⁻¹*(t₀*s₀)*g := by rw [eq]
                    _ = _ := by group
          let step (t : W) := (1 : Matrix I I ℤ) + H t
          have commuteStep (j : ℕ) (s t : W) (hs : s ∈ P2L2.blk χ j) (ht : t ∈ P2L2.blk χ j) :
              Commute (step s) (step t) := by
            have p (v w : W) (hv : cs.IsReflection v) (hw : cs.IsReflection w) (a b : I) :
                (H w * H v) a b = if b.val = (v*w)*a.val ∧ ell b.val = ell a.val + 2 then 1 else 0 := by
              have e := paths [v,w] (by intro z hz; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hz
                                        rcases hz with rfl|rfl <;> assumption) a b
              simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
                List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.length_cons, List.length_nil] using e
            have matrixEq : H s * H t = H t * H s := by
              ext a b
              rw [p t s (blockRef _ _ ht) (blockRef _ _ hs),
                p s t (blockRef _ _ hs) (blockRef _ _ ht), (commBlock j s t hs ht).eq]
            change (1 + H s) * (1 + H t) = (1 + H t) * (1 + H s)
            simp only [add_mul, mul_add, one_mul, mul_one, matrixEq]
            abel
          let forward (a n : ℕ) := ((letters a n).map step).prod
          have forwardPeriod (a : ℕ) : forward (a*h) h = forward 0 h := by
            have blocks (j : ℕ) :
                ((P2L2.blk χ (a*h+j+1)).map step).prod = ((P2L2.blk χ (0+j+1)).map step).prod := by
              rw [Nat.zero_add, Nat.add_assoc]
              apply List.Perm.prod_eq' ((periodN a (j+1)).map step)
              apply List.pairwise_map.mpr
              exact List.pairwise_of_forall_mem_list (fun s hs t ht => commuteStep _ s t hs ht)
            have prodFlat (l : List ℕ) (f : ℕ → List (Matrix I I ℤ)) :
                (l.flatMap f).prod = (l.map (fun j => (f j).prod)).prod := by
              induction l with
              | nil => rfl
              | cons x l ih => simp only [List.flatMap_cons, List.map_cons, List.prod_cons, List.prod_append, ih]
            unfold forward letters
            simp only [List.map_flatMap, prodFlat]
            congr 1
            apply List.map_congr_left
            exact fun j _ => blocks j
          let eps (v : I) := (-1 : ℤ) ^ ell v.val
          let Sg : Matrix I I ℤ := Matrix.diagonal eps
          let twist (C : Matrix I I ℤ) := Sg * C * Sg
          have epsSq (v : I) : eps v * eps v = 1 := by simp [eps, ← mul_pow]
          have sSq : Sg * Sg = 1 := by
            ext a b
            by_cases e : a = b
            · subst b; simp [Sg, Matrix.diagonal_mul, epsSq]
            · simp [Sg, Matrix.diagonal_mul, Matrix.diagonal_apply_ne _ e, e]
          have twistOne : twist 1 = 1 := by simp [twist, sSq]
          have twistMul (C D' : Matrix I I ℤ) : twist (C * D') = twist C * twist D' := by
            symm
            calc
              _ = Sg * (C * (Sg * Sg) * D') * Sg := by unfold twist; noncomm_ring
              _ = _ := by rw [sSq, mul_one]
          have twistEntry (C : Matrix I I ℤ) (a b : I) : twist C a b = eps a * eps b * C a b := by
            simp [twist, Sg, Matrix.diagonal_mul, Matrix.mul_diagonal]
            ring
          have twistMinus (t : W) : twist (1 - H t) = step t := by
            ext a b
            rw [twistEntry]
            change eps a * eps b * ((1 : Matrix I I ℤ) a b - H t a b) = (1 : Matrix I I ℤ) a b + H t a b
            by_cases e : a = b
            · subst b
              have hzero : H t a a = 0 := if_neg (fun hx => by have := hx.2; omega)
              rw [epsSq, hzero, sub_zero, add_zero, one_mul]
            · have hz : (1 : Matrix I I ℤ) a b = 0 := Matrix.one_apply_ne e
              rw [hz, zero_sub, zero_add]
              by_cases hit : b.val = t * a.val ∧ ell b.val = ell a.val + 1
              · have e₁ : H t a b = 1 := if_pos hit
                have eb : eps b = -(eps a) := by simp [eps, hit.2, pow_succ]
                simp only [e₁, eb, mul_neg, mul_one, neg_neg, epsSq]
              · have e₀ : H t a b = 0 := if_neg hit
                simp [e₀]
          have inversePair (t : W) (ht : cs.IsReflection t) : step t * (1 - H t) = 1 := by
            have sq : H t * H t = 0 := by
              ext a b
              rw [Matrix.mul_apply]
              apply Finset.sum_eq_zero
              intro v _
              by_cases h₀ : v.val = t*a.val ∧ ell v.val = ell a.val+1
              · have hn : ¬(b.val = t*v.val ∧ ell b.val = ell v.val+1) := by
                  rintro ⟨he,hr⟩
                  have eb : b.val = a.val := by rw [he, h₀.1, ← mul_assoc, ht.mul_self, one_mul]
                  have := h₀.2
                  rw [eb] at hr
                  omega
                exact mul_eq_zero_of_right _ (if_neg hn)
              · exact mul_eq_zero_of_left (if_neg h₀) _
            change (1 + H t) * (1 - H t) = 1
            rw [add_mul, one_mul, mul_sub, mul_one, sq, sub_zero, sub_add_cancel]
          have inverseList (l : List W) (hr : ∀ x ∈ l, cs.IsReflection x) :
              ((l.map step).prod) * ((l.reverse.map (fun t => 1 - H t)).prod) = 1 := by
            induction l with
            | nil => simp
            | cons t l ih =>
              have hl := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
              simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.map_nil,
                List.prod_append, List.prod_nil, mul_one]
              calc
                _ = step t * ((l.map step).prod * (l.reverse.map (fun t => 1-H t)).prod) * (1-H t) := by
                  noncomm_ring
                _ = 1 := by rw [hl, mul_one, inversePair t (hr t List.mem_cons_self)]
          have twistList (l : List W) :
              twist ((l.map (fun t => 1-H t)).prod) = (l.map step).prod := by
            induction l with
            | nil => exact twistOne
            | cons t l ih => simp only [List.map_cons, List.prod_cons, twistMul, twistMinus, ih]
          suffices falling : forward 0 h = A₁ by
            have block (a : ℕ) : transferM (a*h) h = twist A₁⁻¹ := by
              have id := inverseList (letters (a*h) h) (fun t ht => by
                obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
                exact blockRef _ _ hj)
              change forward (a*h) h * _ = 1 at id
              rw [forwardPeriod, falling] at id
              have ei := Matrix.inv_eq_right_inv id
              rw [ei, twistList]
            have append (i n d : ℕ) : letters i (n+d) = letters i n ++ letters (i+n) d := by
              simp [letters, List.range_add, List.flatMap_append, List.flatMap_map, Nat.add_assoc]
            have powers (n : ℕ) : transferM 0 (n*h) = twist (A₁⁻¹ ^ n) := by
              induction n with
              | zero => simp [transferM, letters, twistOne]
              | succ n ih =>
                have splitM : transferM 0 (n*h+h) = transferM (n*h) h * transferM 0 (n*h) := by
                  unfold transferM
                  rw [append, List.reverse_append, List.map_append, List.prod_append, Nat.zero_add]
                rw [Nat.succ_mul, splitM, block, ih, pow_succ', twistMul]
            have signRow : eps u * eps c = (-1 : ℤ) ^ (ell c.val - ell u.val) := by
              have exp : ell (c.val) = (ell c.val - ell u.val) + ell u.val := by omega
              have ec : eps c = (-1 : ℤ) ^ (ell c.val - ell u.val) * eps u :=
                (congrArg (fun j : ℕ => (-1 : ℤ)^j) exp).trans (pow_add ..)
              rw [ec, mul_left_comm, epsSq, mul_one]
            rw [powers, twistEntry, signRow]
          have eBound (b : Bool) : ell (E b) ≤ (D b).card := by
            have le := F9.Carter.reflLength_le_length cs ((D b).toList.map cs.simple) (w := E b)
              (fun t ht => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht; exact cs.isReflection_simple i) rfl
            simp only [List.length_map, Finset.length_toList] at le
            exact le
          have subTop : PRINTBR.absOrd cs c.val g := by
            have eq : c.val⁻¹ * g = (c.val⁻¹ * E true * (c.val⁻¹)⁻¹) * E false := by
              change (P2L3.gU χ U)⁻¹ * g = _
              rw [gSplit]
              change (P2L3.gU χ U)⁻¹ * (E true * P2L3.gU χ U * E false) =
                ((P2L3.gU χ U)⁻¹ * E true * ((P2L3.gU χ U)⁻¹)⁻¹) * E false
              group
            have le := triangle (c.val⁻¹ * E true * (c.val⁻¹)⁻¹) (E false)
            rw [← eq, HXPRINTBR.reflLen_conj] at le
            have lower := triangle c.val (c.val⁻¹*g)
            rw [mul_inv_cancel_left] at lower
            have ha := eBound true
            have hb := eBound false
            change ell (c.val⁻¹*g) ≤ ell (E true) + ell (E false) at le
            change ell c.val + ell (c.val⁻¹*g) = ell g
            change ell g ≤ ell c.val + ell (c.val⁻¹*g) at lower
            change ell c.val + U.card = Fintype.card B at rc
            change ell g = Fintype.card B at ambientRank
            omega
          let Big := P2L2.NCt χ
          let emb (v : I) : Big := ⟨v.val, transOrd v.property subTop⟩
          have embInj : Function.Injective emb := fun _ _ he => Subtype.ext (congrArg (fun v : Big => v.val) he)
          let bigH (t : W) : Matrix Big Big ℤ := fun a b =>
            if b.val = t * a.val ∧ ell b.val = ell a.val + 1 then 1 else 0
          let bigStep (t : W) := (1 : Matrix Big Big ℤ) + bigH t
          have stepEmb (t : W) (a b : I) : bigStep t (emb a) (emb b) = step t a b := by
            by_cases e : a = b
            · subst b
              simp only [bigStep, step, Matrix.add_apply, Matrix.one_apply_eq]
              rfl
            · have eb : emb a ≠ emb b := fun he => e (embInj he)
              simp only [bigStep, step, Matrix.add_apply, Matrix.one_apply_ne eb, Matrix.one_apply_ne e, zero_add]
              rfl
          let sub := Finset.univ.image emb
          have supported (t : W) (ht : cs.IsReflection t) (v : Big) (b : I) (hv : v ∉ sub) :
              bigStep t v (emb b) = 0 := by
            have ne : v ≠ emb b := by rintro rfl; exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ b))
            have bad : ¬((emb b).val = t * v.val ∧ ell (emb b).val = ell v.val + 1) := by
              rintro ⟨hb, hl⟩
              have hvb : PRINTBR.absOrd cs v.val b.val := by
                change b.val = t * v.val at hb
                have eq : v.val⁻¹ * b.val = v.val⁻¹ * t * (v.val⁻¹)⁻¹ := by rw [hb]; group
                change ell v.val + ell (v.val⁻¹ * b.val) = ell b.val
                rw [eq, show ell (v.val⁻¹ * t * (v.val⁻¹)⁻¹) = ell t from HXPRINTBR.reflLen_conj cs _ _,
                  refl_one ht]
                exact hl.symm
              let z : I := ⟨v.val, transOrd hvb b.property⟩
              exact hv (Finset.mem_image.mpr ⟨z, Finset.mem_univ _, Subtype.ext rfl⟩)
            exact ((congrArg₂ (·+·) (Matrix.one_apply_ne (α := ℤ) ne) (if_neg bad)).trans (add_zero _))
          have restrictList (l : List W) (hr : ∀ t ∈ l, cs.IsReflection t) (a b : I) :
              (l.reverse.map bigStep).prod (emb a) (emb b) = (l.reverse.map step).prod a b := by
            induction l generalizing a b with
            | nil =>
              by_cases e : a = b
              · subst b; simp
              · have eb : emb a ≠ emb b := fun he => e (embInj he)
                simp [e, eb]
            | cons t l ih =>
              simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
                List.prod_cons, List.prod_nil, mul_one, Matrix.mul_apply]
              rw [← Finset.sum_subset (Finset.subset_univ sub) (fun v _ hv =>
                mul_eq_zero_of_right _ (supported _ (hr t List.mem_cons_self) v b hv))]
              unfold sub
              rw [Finset.sum_image (fun _ _ _ _ eq => embInj eq)]
              apply Finset.sum_congr rfl
              intro v _
              rw [ih (fun s hs => hr _ (List.mem_cons_of_mem _ hs)) a v, stepEmb]
          suffices ambientEL : ((letters 0 h).map bigStep).prod = P2L2.zeta1 χ by
            ext a b
            have res := restrictList (letters 0 h).reverse (fun t ht => by
              obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp (List.mem_reverse.mp ht)
              exact blockRef _ _ hj) a b
            rw [List.reverse_reverse, ambientEL] at res
            exact res.symm
          have crank (a : Big) : ell (g*a.val⁻¹) + ell a.val = ell g := by
            have eq : g*a.val⁻¹ = g*(a.val⁻¹*g)*g⁻¹ := by group
            rw [eq, show ell (g*(a.val⁻¹*g)*g⁻¹) = ell (a.val⁻¹*g) from HXPRINTBR.reflLen_conj cs _ _, add_comm]
            exact a.property
          let dual : Big ≃ Big :=
            { toFun := fun a => ⟨g*a.val⁻¹, by
                change ell (g*a.val⁻¹) + ell ((g*a.val⁻¹)⁻¹*g) = ell g
                rw [show (g*a.val⁻¹)⁻¹*g = a.val by group, crank]⟩
              invFun := fun a => ⟨a.val⁻¹*g, by
                change ell (a.val⁻¹*g) + ell ((a.val⁻¹*g)⁻¹*g) = ell g
                rw [show (a.val⁻¹*g)⁻¹*g = g⁻¹*a.val*(g⁻¹)⁻¹ by group,
                  show ell (g⁻¹*a.val*(g⁻¹)⁻¹) = ell a.val from HXPRINTBR.reflLen_conj cs _ _, add_comm]
                exact a.property⟩
              left_inv := fun a => Subtype.ext (show (g*a.val⁻¹)⁻¹*g = a.val by group)
              right_inv := fun a => Subtype.ext (show g*(a.val⁻¹*g)⁻¹ = a.val by group) }
          have dualRank (a : Big) : ell (dual a).val + ell a.val = ell g := crank a
          let turn (C : Matrix Big Big ℤ) : Matrix Big Big ℤ := fun a b => C (dual b) (dual a)
          have turnOne : turn 1 = 1 := by
            ext a b
            by_cases e : a = b
            · subst b; simp [turn]
            · have ne : dual b ≠ dual a := fun he => e (dual.injective he).symm
              simp [turn, Matrix.one_apply_ne ne, Matrix.one_apply_ne e]
          have turnMul (C D' : Matrix Big Big ℤ) : turn (C*D') = turn D' * turn C := by
            ext a b
            simp only [turn, Matrix.mul_apply]
            symm
            exact Fintype.sum_equiv dual _ _ fun i => mul_comm _ _
          have turnZeta : turn (P2L2.zeta1 χ) = P2L2.zeta1 χ := by
            ext a b
            have diff : ell ((dual b).val⁻¹ * (dual a).val) = ell (a.val⁻¹*b.val) := by
              change ell ((g*b.val⁻¹)⁻¹*(g*a.val⁻¹)) = _
              rw [show (g*b.val⁻¹)⁻¹*(g*a.val⁻¹) = b.val*(a.val⁻¹*b.val)*b.val⁻¹ by group]
              exact HXPRINTBR.reflLen_conj cs _ _
            have eq : PRINTBR.absOrd cs (dual b).val (dual a).val ↔ PRINTBR.absOrd cs a.val b.val := by
              have ha := dualRank a
              have hb := dualRank b
              change ell (dual b).val + ell ((dual b).val⁻¹*(dual a).val) = ell (dual a).val ↔
                ell a.val + ell (a.val⁻¹*b.val) = ell b.val
              omega
            change (if PRINTBR.absOrd cs (dual b).val (dual a).val then 1 else 0 : ℤ) =
              if PRINTBR.absOrd cs a.val b.val then 1 else 0
            by_cases ha : PRINTBR.absOrd cs a.val b.val
            · exact (if_pos (eq.mpr ha)).trans (if_pos ha).symm
            · exact (if_neg (fun h => ha (eq.mp h))).trans (if_neg ha).symm
          let rightH (t : W) : Matrix Big Big ℤ := fun a b =>
            if b.val = a.val*t ∧ ell b.val = ell a.val+1 then 1 else 0
          let rightStep (t : W) := (1 : Matrix Big Big ℤ) + rightH t
          have turnStep (t : W) (ht : cs.IsReflection t) : turn (rightStep t) = bigStep t := by
            have hi : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht.mul_self
            ext a b
            have edge : (b.val = t*a.val ∧ ell b.val = ell a.val+1) ↔
                ((dual a).val = (dual b).val*t ∧ ell (dual a).val = ell (dual b).val+1) := by
              have ra := dualRank a
              have rb := dualRank b
              constructor
              · rintro ⟨he,hl⟩
                refine ⟨?_, by omega⟩
                change g*a.val⁻¹ = g*b.val⁻¹*t
                rw [he, mul_inv_rev, hi]
                calc
                  _ = (g*a.val⁻¹)*(t*t) := by rw [ht.mul_self, mul_one]
                  _ = _ := by group
              · rintro ⟨he,hl⟩
                change g*a.val⁻¹ = g*b.val⁻¹*t at he
                have e : a.val⁻¹ = b.val⁻¹*t := mul_left_cancel (he.trans (mul_assoc ..))
                have ei := congrArg Inv.inv e
                simp only [inv_inv, mul_inv_rev, hi] at ei
                exact ⟨by rw [ei, ← mul_assoc, ht.mul_self, one_mul], by omega⟩
            have cov : rightH t (dual b) (dual a) = bigH t a b := by
              by_cases he : b.val=t*a.val ∧ ell b.val=ell a.val+1
              · exact (if_pos (edge.mp he)).trans (if_pos he).symm
              · exact (if_neg (fun h => he (edge.mpr h))).trans (if_neg he).symm
            exact congrArg₂ (·+·) (congrFun (congrFun turnOne a) b) cov
          have periodRefs : ∀ t ∈ letters 0 h, cs.IsReflection t := by
            intro t ht
            obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp ht
            exact blockRef _ _ hj
          have mirror (l : List W) (hr : ∀ t ∈ l, cs.IsReflection t) :
              turn ((l.reverse.map rightStep).prod) = (l.map bigStep).prod := by
            induction l with
            | nil => exact turnOne
            | cons t l ih =>
              simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
                List.prod_append, List.prod_cons, List.prod_nil, mul_one]
              rw [turnMul, turnStep _ (hr t List.mem_cons_self), ih (fun x hx => hr _ (List.mem_cons_of_mem _ hx))]
          have from_EL : ((letters 0 h).reverse.map rightStep).prod = P2L2.zeta1 χ := by
            let reach (a b : Big) := PRINTBR.absOrd cs a.val b.val
            have extend (t : W) (ht : ell t = 1) (a b : Big) :
                (reach a b ∧ 1 + ell (t⁻¹ * (a.val⁻¹*b.val)) = ell (a.val⁻¹*b.val)) ↔
                  ell (a.val*t) = ell a.val+1 ∧ PRINTBR.absOrd cs (a.val*t) b.val := by
              let w := a.val⁻¹*b.val
              let q := t⁻¹*w
              have h₁ : ell b.val ≤ ell a.val+ell w := by
                simpa only [w, mul_inv_cancel_left] using triangle a.val w
              have h₂ : ell (a.val*t) ≤ ell a.val+1 := (triangle a.val t).trans_eq (congrArg _ ht)
              have h₃ : ell w ≤ 1+ell q := by
                simpa only [ell, q, mul_inv_cancel_left, show PRINTBR.reflLen cs t = 1 from ht] using triangle t q
              have ep : (a.val*t)*q = b.val := by dsimp [q,w]; group
              have h₄ : ell b.val ≤ ell (a.val*t)+ell q := ep ▸ triangle (a.val*t) q
              change (ell a.val+ell w = ell b.val ∧ 1+ell q=ell w) ↔
                ell (a.val*t)=ell a.val+1 ∧ ell (a.val*t)+ell ((a.val*t)⁻¹*b.val)=ell b.val
              rw [show (a.val*t)⁻¹*b.val=q by dsimp [q,w]; group]
              omega
            have weight (l : List W) (hr : ∀ t ∈ l, cs.IsReflection t) :
                ∃ f : W → ℤ, f 1 = 1 ∧ ∀ a b : Big, ((l.map rightStep).prod) a b =
                  if reach a b then f (a.val⁻¹*b.val) else 0 := by
              induction l with
              | nil =>
                refine ⟨fun w => if w = 1 then 1 else 0, if_pos rfl, ?_⟩
                intro a b
                by_cases e : a = b
                · subst b
                  simp [reach, HXP2T1Aux.absOrd_self]
                · have ne : a.val⁻¹*b.val ≠ 1 := by
                    intro h
                    apply e
                    exact Subtype.ext (by simpa only [mul_inv_cancel_left, mul_one] using
                      (congrArg (fun v : W => a.val*v) h).symm)
                  simp [e, ne]
              | cons t l ih =>
                obtain ⟨f, f₁, evalF⟩ := ih (fun v hv => hr v (List.mem_cons_of_mem _ hv))
                let grow (v : W) : Prop := 1+ell (t⁻¹*v) = ell v
                refine ⟨fun v => f v + if grow v then f (t⁻¹*v) else 0, ?_, ?_⟩
                · have h : ¬ grow 1 := by
                    change ¬1+ell (t⁻¹*1) = PRINTBR.reflLen cs 1
                    rw [show PRINTBR.reflLen cs 1 = 0 from F9.Carter.reflLength_one cs]
                    omega
                  simp [h, f₁]
                · intro a b
                  let w := a.val⁻¹*b.val
                  have step : (rightH t * (l.map rightStep).prod) a b =
                      if reach a b ∧ grow w then f (t⁻¹*w) else 0 := by
                    have eq := extend t (refl_one (hr t List.mem_cons_self)) a b
                    rw [Matrix.mul_apply]
                    by_cases ok : reach a b ∧ grow w
                    · have ⟨hz,hzb⟩ := eq.mp ok
                      let z : Big := ⟨a.val*t, transOrd hzb b.property⟩
                      rw [if_pos ok, Finset.sum_eq_single z]
                      · have edge : rightH t a z = 1 := if_pos ⟨rfl,hz⟩
                        have diff : z.val⁻¹*b.val=t⁻¹*w := by dsimp [z,w]; group
                        rw [edge, one_mul, evalF, if_pos (show reach z b from hzb), diff]
                      · intro v _ hv
                        have ne : v.val ≠ a.val*t := fun he => hv (Subtype.ext he)
                        simp [rightH, ne]
                      · simp
                    · rw [if_neg ok]
                      apply Finset.sum_eq_zero
                      intro v _
                      by_cases okv : v.val=a.val*t ∧ ell v.val=ell a.val+1
                      · have out : ¬reach v b := by
                          intro hv
                          apply ok
                          apply eq.mpr
                          exact ⟨okv.1 ▸ okv.2, okv.1 ▸ hv⟩
                        rw [evalF, if_neg out, mul_zero]
                      · exact mul_eq_zero_of_left (if_neg okv) _
                  simp only [List.map_cons, List.prod_cons]
                  rw [show rightStep t = 1 + rightH t from rfl, add_mul, one_mul,
                    Matrix.add_apply, step, evalF]
                  by_cases hab : reach a b <;> simp [hab, w]
            have sub (a b : Big) (ab : reach a b) : PRINTBR.absOrd cs (a.val⁻¹*b.val) b.val := by
              change ell (a.val⁻¹*b.val) + ell ((a.val⁻¹*b.val)⁻¹*b.val) = ell b.val
              rw [show (a.val⁻¹*b.val)⁻¹*b.val = b.val⁻¹*a.val*(b.val⁻¹)⁻¹ by group,
                show ell (b.val⁻¹*a.val*(b.val⁻¹)⁻¹) = ell a.val from HXPRINTBR.reflLen_conj cs _ _, add_comm]
              exact ab
            have fromOne (w : W) : PRINTBR.absOrd cs 1 w := by
              simp [PRINTBR.absOrd, F9.Carter.reflLength_one, PRINTBR.reflLen]
            let e : Big := ⟨1, fromOne g⟩
            obtain ⟨f, f₁, evalF⟩ := weight (letters 0 h).reverse (by simpa using periodRefs)
            ext a b
            change _ = if reach a b then 1 else 0
            rw [evalF]
            by_cases hab : reach a b
            · rw [if_pos hab, if_pos hab]
              let v : Big := ⟨a.val⁻¹*b.val, transOrd (sub a b hab) b.property⟩
              change f v.val = 1
              by_cases hv : v.val=1
              · simpa only [hv] using f₁
              · have edge : ((letters 0 h).reverse.map rightStep).prod e v = 1 := by
                  simpa only [letters, Nat.zero_add] using periodFalling e v rfl hv
                rw [evalF, if_pos (show reach e v from fromOne v.val)] at edge
                simpa only [show e.val=1 from rfl, inv_one, one_mul] using edge
            · rw [if_neg hab, if_neg hab]
          rw [← mirror _ periodRefs, from_EL, turnZeta]
      · simp [hu]

private theorem deleted_length {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (U : Finset B) :
    PRINTBR.reflLen cs (P2L3.gU χ U) + U.card = Fintype.card B := by
  classical
  let A (b : Bool) := Finset.univ.filter (fun i : B => χ.colour i=b ∧ i ∉ U)
  let l := (A true).toList ++ (A false).toList
  have disj : Disjoint (A true) (A false) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Bool.noConfusion ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
  have nodup : l.Nodup := List.nodup_append'.mpr ⟨Finset.nodup_toList _,Finset.nodup_toList _,
    fun i hi hj => Finset.disjoint_left.mp disj (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj)⟩
  have root (j : Fin l.length) : F9.IsPosRootOf cs (cs.simple (l.get j)) (F9.simpleRoot (l.get j)) := by
    refine ⟨⟨⟨1,l.get j,by simp⟩,fun i => ?_⟩,⟨1,l.get j,by simp,by simp⟩⟩
    rw [F9.simpleRoot, Finsupp.single_apply]
    split_ifs <;> norm_num
  have independent : LinearIndependent ℝ (fun j : Fin l.length => F9.simpleRoot (l.get j)) :=
    (Finsupp.linearIndependent_single_one ℝ B).comp _ (List.nodup_iff_injective_get.mp nodup)
  have len := (F9.carter_reduced_iff_linearIndependent cs _ _ root).mpr independent
  have word : (List.ofFn fun j : Fin l.length => cs.simple (l.get j)) = l.map cs.simple :=
    List.ofFn_getElem_eq_map l cs.simple
  rw [word] at len
  have prod : (l.map cs.simple).prod=P2L3.gU χ U := by simp [l,A,P2L3.gU,List.prod_append]
  have union : A true ∪ A false=Finset.univ \ U := by ext i; cases hc : χ.colour i <;> simp [A,hc]
  rw [prod] at len
  change PRINTBR.reflLen cs (P2L3.gU χ U)=l.length at len
  rw [len]
  change ((A true).toList++(A false).toList).length+U.card=Fintype.card B
  rw [List.length_append,Finset.length_toList,Finset.length_toList,← Finset.card_union_of_disjoint disj,
    union,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U),Finset.card_univ]

private theorem deleted_fix_line {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) (i : B) :
    PRINTBR.fixSp cs (P2L3.gU χ {i}) = Submodule.span ℝ {ω i} := by
  classical
  have nz : ω i ≠ 0 := by
    intro eq
    have one := hω i i
    simp [eq] at one
  have rk := deleted_length cs χ ({i} : Finset B)
  have car : PRINTBR.reflLen cs (P2L3.gU χ {i}) + Module.finrank ℝ (PRINTBR.fixSp cs (P2L3.gU χ {i})) =
      Fintype.card B := F9.carter_reflLength_add_finrank_ker cs _
  rw [Finset.card_singleton] at rk
  have dim : Module.finrank ℝ (PRINTBR.fixSp cs (P2L3.gU χ {i}))=1 := by omega
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = ω i)
    apply HXPRINTBR.mem_fix.mpr
    apply ((F8.fixer_fundamentalWeights cs hω {i} _).mpr _) i (Set.mem_singleton _)
    let H := F8.parabolic cs ({i} : Set B)ᶜ
    have piece (b : Bool) :
        ((Finset.univ.filter (fun j : B => χ.colour j=b ∧ j ∉ ({i} : Finset B))).toList.map cs.simple).prod ∈ H := by
      apply H.list_prod_mem
      intro w hw
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      apply Subgroup.subset_closure
      exact Set.mem_image_of_mem _ (by simpa using (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.2)
    exact H.mul_mem (piece true) (piece false)
  · rw [dim,finrank_span_singleton nz]

open Classical in
private theorem line_chamber_count {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hd : Module.finrank ℝ X=1) :
    (∑ i : B, if P2L2.SameType cs X (Submodule.span ℝ {ω i}) then (1 : ℤ) else 0) *
        P2T1.cardN cs X = 2 * P2T1.cardWX cs X := by
  classical
  let σ := HXPRINTBR.sg cs
  let Y (w : W) := X.map (σ w)
  let L (i : B) := Submodule.span ℝ {ω i}
  let C := F8.closedChamber M
  have wn (i : B) : ω i ≠ 0 := by intro eq; have hi := hω i i; simp [eq] at hi
  have distinct : Function.Injective L := by
    intro i j eq
    by_contra ne
    have mem : ω i ∈ L j := eq ▸ Submodule.mem_span_singleton_self _
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
    have h := congrArg (CoxeterMatrix.geometricForm M (F8.simpleRoot i)) hc
    have off : CoxeterMatrix.geometricForm M (F8.simpleRoot i) (ω j)=0 := (hω j i).trans (if_neg ne)
    have on : CoxeterMatrix.geometricForm M (F8.simpleRoot i) (ω i)=1 := (hω i i).trans (if_pos rfl)
    rw [map_smul,off,on,smul_zero] at h
    exact zero_ne_one h
  have actdim (w : W) : Module.finrank ℝ (Y w)=1 :=
    (sameType_finrank cs (X := X) (Y := Y w) ⟨w,rfl⟩).trans hd
  have positive (z : B →₀ ℝ) (hz : z ≠ 0) : ∃ i, i ∉ F8.wallIndices M z := by
    by_contra! h
    exact hz (F8.CH.eq_zero_of_form_simpleRoot_eq_zero (F8.geometricForm_pos cs) h)
  have chamberLine (x : B →₀ ℝ) (hx : x ∈ X) (nz : x ≠ 0) (w : W) (dom : σ w x ∈ C) :
      ∃ i, Y w=L i := by
    let z := σ w x
    have zn : z ≠ 0 := by
      intro eq
      have h := congrArg (σ w⁻¹) eq
      exact nz (by simpa [z,σ,HXPRINTBR.sg_inv_sg] using h)
    obtain ⟨i,hi⟩ := positive z zn
    have incl : F8.parabolic cs (F8.wallIndices M z) ≤ F8.parabolic cs ({i} : Set B)ᶜ :=
      Subgroup.closure_mono (Set.image_mono (by
        intro j hj hij
        exact hi ((Set.mem_singleton_iff.mp hij) ▸ hj)))
    obtain ⟨A,_,hA⟩ := hX
    have mem : σ w⁻¹ (ω i) ∈ X := by
      rw [hA, Submodule.mem_iInf]
      intro t
      rw [Submodule.mem_iInf]
      intro ht
      have ft : x ∈ PRINTBR.fixSp cs t := by
        rw [hA] at hx
        simp only [Submodule.mem_iInf] at hx
        exact hx t ht
      have hz : σ (w*t*w⁻¹) z=z := by
        change HXPRINTBR.sg cs (w*t*w⁻¹) (HXPRINTBR.sg cs w x)=HXPRINTBR.sg cs w x
        rw [HXPRINTBR.sg_mul,HXPRINTBR.sg_mul,HXPRINTBR.sg_inv_sg,HXPRINTBR.mem_fix.mp ft]
      have par := (F8.fix_iff_mem_parabolic cs dom _).mp hz
      have fi := ((F8.fixer_fundamentalWeights cs hω {i} _).mpr (incl par)) i (Set.mem_singleton _)
      have eq := congrArg (σ w⁻¹) fi
      change HXPRINTBR.sg cs w⁻¹ (HXPRINTBR.sg cs (w*t*w⁻¹) (ω i))=σ w⁻¹ (ω i) at eq
      rw [HXPRINTBR.sg_mul,HXPRINTBR.sg_mul,HXPRINTBR.sg_inv_sg] at eq
      exact HXPRINTBR.mem_fix.mpr eq
    have wi : ω i ∈ Y w := ⟨_,mem,HXPRINTBR.sg_sg_inv cs w _⟩
    exact ⟨i,(Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr wi)
      (by rw [actdim,finrank_span_singleton (wn i)])).symm⟩
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := X) (by rintro rfl; simp at hd)
  have gen : Submodule.span ℝ {x}=X := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (by rw [hd,finrank_span_singleton nz])
  have signChoice (w : W) : (∃ i, Y w=L i) ↔ (σ w x ∈ C ∨ σ w (-x) ∈ C) := by
    constructor
    · rintro ⟨i,hi⟩
      have mem : σ w x ∈ L i := hi ▸ (Submodule.mem_map_of_mem hx : σ w x ∈ Y w)
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
      have dom (d : ℝ) (dn : 0 ≤ d) : d • ω i ∈ C := by
        intro j
        rw [map_smul,hω]
        split_ifs <;> simp [dn]
      rcases le_total 0 c with h | h
      · exact Or.inl (hc ▸ dom c h)
      · right
        rw [map_neg,← hc,← neg_smul]
        exact dom (-c) (neg_nonneg.mpr h)
    · rintro (p | n)
      · exact chamberLine x hx nz w p
      · exact chamberLine (-x) (X.neg_mem hx) (neg_ne_zero.mpr nz) w n
  have exclusive (w : W) (p : σ w x ∈ C) (n : σ w (-x) ∈ C) : False := by
    have zero : σ w x=0 := F8.CH.eq_zero_of_form_simpleRoot_eq_zero (F8.geometricForm_pos cs) (by
      intro j
      have hp := p j
      have hn := n j
      change 0 ≤ CoxeterMatrix.geometricForm M (F8.simpleRoot j) (σ w (-x)) at hn
      rw [map_neg,map_neg] at hn
      exact le_antisymm (neg_nonneg.mp hn) hp)
    have h := congrArg (σ w⁻¹) zero
    exact nz (by simpa [σ,HXPRINTBR.sg_inv_sg] using h)
  let H := Finset.univ.filter (fun w : W => Y w=X)
  let P := Finset.univ.filter (fun w : W => ∀ v ∈ X, σ w v=v)
  have nc : P2T1.cardN cs X=(H.card : ℤ) := by
    unfold P2T1.cardN
    have eq : {u : W | X.map (CoxeterSystem.geometricRepresentation cs u)=X}=(H : Set W) := by
      ext u; simp [H,Y,σ]
    rw [eq,Set.ncard_coe_finset]
  have pc : P2T1.cardWX cs X=(P.card : ℤ) := by
    unfold P2T1.cardWX
    have eq : {u : W | ∀ v ∈ X, CoxeterSystem.geometricRepresentation cs u v=v}=(P : Set W) := by
      ext u; simp [P,σ]
    rw [eq,Set.ncard_coe_finset]
  have fiber (i : B) : (Finset.univ.filter (fun w : W => Y w=L i)).card =
      if P2L2.SameType cs X (L i) then H.card else 0 := by
    by_cases h : P2L2.SameType cs X (L i)
    · rw [if_pos h]
      obtain ⟨a,ha⟩ := h
      change L i=Y a at ha
      have mult (v u : W) : Y (v*u)=(Y u).map (σ v) := by
        change X.map (CoxeterSystem.geometricRepresentation cs (v*u))=_
        rw [map_mul,← Submodule.map_comp]; rfl
      have idMap : Y 1=X := by change X.map (CoxeterSystem.geometricRepresentation cs 1)=_; rw [map_one]; exact X.map_id
      apply Finset.card_bij' (fun w _ => a⁻¹*w) (fun w _ => a*w)
      · intro w hw
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [mult,(Finset.mem_filter.mp hw).2,ha,← mult,inv_mul_cancel,idMap]
      · intro w hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [mult,(Finset.mem_filter.mp hw).2,ha]⟩
      · intro w _; group
      · intro w _; group
    · rw [if_neg h,Finset.card_eq_zero]
      exact Finset.filter_false_of_mem fun w _ hw => h ⟨w,hw.symm⟩
  have cam (z : B →₀ ℝ) (hz : Submodule.span ℝ {z}=X) :
      (Finset.univ.filter (fun w : W => σ w z ∈ C)).card=P.card := by
    obtain ⟨a,ha⟩ := F8.exists_mem_closedChamber cs z
    have unique (w : W) (hw : σ w z ∈ C) : σ w z=σ a z := by
      have eq : σ (w*a⁻¹) (σ a z)=σ w z := by
        change HXPRINTBR.sg cs (w*a⁻¹) (HXPRINTBR.sg cs a z)=_
        rw [HXPRINTBR.sg_mul,HXPRINTBR.sg_inv_sg]
      exact eq.symm.trans (F8.eq_of_mem_closedChamber cs ha (eq.symm ▸ hw))
    have point (w : W) : w ∈ P ↔ σ w z=z := by
      rw [Finset.mem_filter]; simp only [Finset.mem_univ,true_and]
      constructor
      · intro h; exact h _ (hz ▸ Submodule.mem_span_singleton_self z)
      · intro h v hv
        rw [← hz] at hv
        obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hv
        rw [map_smul,h]
    apply Finset.card_bij' (fun w _ => a⁻¹*w) (fun w _ => a*w)
    · intro w hw
      apply (point _).mpr
      change HXPRINTBR.sg cs (a⁻¹*w) z=z
      rw [HXPRINTBR.sg_mul,show HXPRINTBR.sg cs w z=σ a z from unique w (Finset.mem_filter.mp hw).2]
      exact HXPRINTBR.sg_inv_sg cs a z
    · intro w hw
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change HXPRINTBR.sg cs (a*w) z ∈ C
      rw [HXPRINTBR.sg_mul,show HXPRINTBR.sg cs w z=z from (point _).mp hw]
      exact ha
    · intro w _; group
    · intro w _; group
  have negGen : Submodule.span ℝ {-x}=X := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (X.neg_mem hx)) (by rw [hd,finrank_span_singleton (neg_ne_zero.mpr nz)])
  have pair (w : W) : (∑ i : B, if Y w=L i then 1 else 0 : ℕ) =
      (if σ w x ∈ C then 1 else 0)+(if σ w (-x) ∈ C then 1 else 0) := by
    by_cases yes : ∃ i, Y w=L i
    · obtain ⟨i,hi⟩ := yes
      rw [Finset.sum_eq_single i (fun j _ ne => if_neg (fun eq => ne (distinct (eq.symm.trans hi))))
        (by simp),if_pos hi]
      rcases (signChoice w).mp ⟨i,hi⟩ with p | n
      · rw [if_pos p,if_neg (exclusive w p),add_zero]
      · rw [if_pos n,if_neg (fun h => exclusive w h n),zero_add]
    · have n := fun i h => yes (Exists.intro i h)
      rcases not_or.mp (mt (signChoice w).mpr yes) with ⟨p,q⟩
      simp only [if_neg p,if_neg q,if_neg (n _),Finset.sum_const_zero,zero_add]
  have total : (∑ i : B,(if P2L2.SameType cs X (L i) then 1 else 0 : ℕ))*H.card=2*P.card := by
    calc
      _ = ∑ i : B,(Finset.univ.filter (fun w : W => Y w=L i)).card := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [fiber]
        split_ifs <;> simp
      _ = ∑ w : W, ∑ i : B, if Y w=L i then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_boole,Nat.cast_id]
      _ = _ := by
        simp_rw [pair]
        simp only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,cam x gen,cam (-x) negGen,two_mul]
  rw [nc,pc]
  exact_mod_cast total

open Classical in
theorem line_proper_parabolic_sum {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {μ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hd : Module.finrank ℝ X=1) (a : ℕ) :
    let k := Module.finrank ℝ X
    let h : ℤ := P2L2.hC χ
    let K (U : Finset B) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
      if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=P2L3.gU χ U then
        (P2L3.zetaU χ U^a) u v else 0
    (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U*K U) * P2T1.cardN cs X =
      (-1)^k*(P2T1.chiX cs μ X ((a : ℤ)*h-1)-P2T1.chiX cs μ X ((a : ℤ)*h+1))*P2T1.cardWX cs X := by
  classical
  let K (U : Finset B) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
    if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=P2L3.gU χ U then
      (P2L3.zetaU χ U^a) u v else 0
  let wt (U : Finset B) : ℤ := if P2L2.SameType cs X (PRINTBR.fixSp cs (P2L3.gU χ U)) then 1 else 0
  have term (U : Finset B) (ne : U ≠ ∅) :
      P2L3.sU 1 U*K U = if U.card=1 then wt U else 0 := by
    let I := P2L3.NCU χ U
    let Z := P2L3.zetaU χ U
    let c : I := ⟨P2L3.gU χ U,absOrd_self cs _⟩
    have l := deleted_length cs χ U
    have nonempty : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    have maxOnly (u : I) (h : P2L2.SameType cs X (PRINTBR.fixSp cs u.val)) :
        U.card=1 ∧ u=c := by
      have cu : PRINTBR.reflLen cs u.val+Module.finrank ℝ (PRINTBR.fixSp cs u.val)=Fintype.card B :=
        F9.carter_reflLength_add_finrank_ker cs u.val
      rw [sameType_finrank cs h,hd] at cu
      have bound : PRINTBR.reflLen cs u.val ≤ PRINTBR.reflLen cs (P2L3.gU χ U) := Nat.le.intro u.property
      exact ⟨by omega,Subtype.ext (eq_of_absOrd_of_eq_length cs u.property (by
        change PRINTBR.reflLen cs u.val=PRINTBR.reflLen cs (P2L3.gU χ U)
        omega))⟩
    by_cases singleton : U.card=1
    · rw [if_pos singleton]
      have only (v : I) : Z c v=(1 : Matrix I I ℤ) c v := by
        by_cases eq : c=v
        · subst v; simp [Z,P2L3.zetaU,absOrd_self]
        · have no : ¬PRINTBR.absOrd cs c.val v.val := by
            intro hu
            have uv : PRINTBR.reflLen cs c.val ≤ PRINTBR.reflLen cs v.val := Nat.le.intro hu
            have vu : PRINTBR.reflLen cs v.val ≤ PRINTBR.reflLen cs c.val := Nat.le.intro v.property
            exact eq (Subtype.ext (eq_of_absOrd_of_eq_length cs hu (le_antisymm uv vu)))
          simp [Z,P2L3.zetaU,no,eq]
      have power (j : ℕ) (v : I) : (Z^j) c v=(1 : Matrix I I ℤ) c v := by
        induction j generalizing v with
        | zero => rfl
        | succ j ih =>
          rw [pow_succ',Matrix.mul_apply]
          simp_rw [only]
          simpa only [← Matrix.mul_apply,one_mul] using (show ((1 : Matrix I I ℤ)*Z^j) c v=_ from by rw [one_mul,ih])
      have sum : K U=wt U := by
        unfold K
        rw [Finset.sum_eq_single c]
        · rw [Finset.sum_eq_single c]
          · by_cases good : P2L2.SameType cs X (PRINTBR.fixSp cs c.val)
            · change (if _ then (Z^a) c c else 0)=_
              rw [if_pos ⟨good,rfl⟩,power,Matrix.one_apply_eq]
              exact (if_pos good).symm
            · exact (if_neg (fun x => good x.1)).trans (if_neg good).symm
          · intro v _ nv
            exact if_neg fun h => nv (Subtype.ext h.2)
          · simp
        · intro u _ nu
          exact Finset.sum_eq_zero fun v _ => if_neg fun h => nu (maxOnly u h.1).2
        · simp
      simp [P2L3.sU,singleton,sum]
    · have empty : K U=0 := by
        exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ =>
          if_neg fun h => singleton (maxOnly u h.1).1
      simp [empty,singleton]
  let D := (Finset.univ : Finset (Finset B)).erase ∅
  let single := (Finset.univ : Finset B).image (fun i => ({i} : Finset B))
  have classEq : D.filter (fun U => U.card=1)=single := by
    ext U
    simp only [D,single,Finset.mem_filter,Finset.mem_erase,Finset.mem_image,Finset.mem_univ,and_true,true_and]
    constructor
    · intro p
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp p.2
      exact ⟨i,hi.symm⟩
    · rintro ⟨i,rfl⟩; simp
  have weight : (∑ U ∈ D, P2L3.sU 1 U*K U)=∑ i : B,wt {i} := by
    calc
      _ = ∑ U ∈ D, if U.card=1 then wt U else 0 :=
        Finset.sum_congr rfl fun U h => term U (Finset.mem_erase.mp h).1
      _ = ∑ U ∈ single,wt U := by rw [← Finset.sum_filter,classEq]
      _ = _ := Finset.sum_image (fun i _ j _ he => Finset.singleton_injective he)
  obtain ⟨ω,hω⟩ := F8.exists_isFundamentalWeights cs
  have ends := line_chamber_count cs hω hX hd
  have val (i : B) : wt {i}=if P2L2.SameType cs X (Submodule.span ℝ {ω i}) then 1 else 0 := by
    simp [wt,deleted_fix_line cs χ hω]
  change (∑ U ∈ D, P2L3.sU (Module.finrank ℝ X) U*K U)*P2T1.cardN cs X=_
  rw [hd,weight,chiX_line cs χ hμ hX hd,chiX_line cs χ hμ hX hd]
  simp_rw [val]
  linear_combination ends

end HXP2T1Aux

open Classical in
theorem HXP2T1Aux.theorem1_of_higher_rank_identities
    (falling : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
      let H (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun a b =>
        if b.val=a.val*t ∧ PRINTBR.reflLen cs b.val=PRINTBR.reflLen cs a.val+1 then 1 else 0
      ∀ e v : P2L2.NCt χ, e.val=1 → 2 ≤ PRINTBR.reflLen cs v.val →
        ((p.reverse.map (fun t => 1+H t)).prod) e v=1)
    (rankStep : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      ChainSplit ∧ ProperParabolicSum) : P2T1.THM1 := by
  classical
  let FallingAt {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) : Prop :=
    let period := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
    let cover (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun a b =>
      if b.val = a.val * t ∧ PRINTBR.reflLen cs b.val = PRINTBR.reflLen cs a.val + 1 then 1 else 0
    ∀ e v : P2L2.NCt χ, e.val = 1 → v.val ≠ 1 →
      ((period.reverse.map (fun t => 1 + cover t)).prod) e v = 1
  let Falling : Prop :=
    ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 2 ≤ Fintype.card B → FallingAt cs χ
  have lemma3_of_falling : Falling → P2L3.LEM3I := by as_aux_lemma =>
    intro hFall B W _ _ _ _ _ M cs χ hirr X m hm
    classical
    let g := PRINTBR.coxC χ
    let K := χ.prod true
    let J := χ.prod false
    let L := F9.longest cs Set.univ
    let h := P2L2.hC χ
    have periodFalling : FallingAt cs χ := by
      by_cases hr : Fintype.card B = 1
      · obtain ⟨i, uniq, hg, hh, _⟩ := HXP2T1Aux.rank_one_data cs χ hr
        have classOne (b : Bool) : Finset.univ.filter (fun j => χ.colour j = b) =
            (if χ.colour i = b then {i} else ∅) := by
          ext j
          rw [uniq j]
          by_cases hc : χ.colour i = b <;> simp [hc]
        have per : (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1)) = [g] := by
          cases hc : χ.colour i <;>
            simp [hh, show List.range 2 = [0,1] by rfl, P2L2.blk, classOne, hc, g, hg,
              cs.simple_mul_simple_self]
        let edge (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun a b =>
          if b.val = a.val*t ∧ PRINTBR.reflLen cs b.val = PRINTBR.reflLen cs a.val+1 then 1 else 0
        intro e v he hv
        change (((List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))).reverse.map
          (fun t => 1+edge t)).prod e v = 1
        rw [per]
        simp only [List.reverse_singleton, List.map_singleton, List.prod_singleton]
        have choices (a : W) : a = 1 ∨ a = g := by
          apply cs.simple_induction_right a (p := fun w => w = 1 ∨ w = g)
          · exact Or.inl rfl
          · intro w j hw
            rw [uniq j]
            rcases hw with rfl | rfl <;> simp [g, hg, cs.simple_mul_simple_self]
        have lg : PRINTBR.reflLen cs g = 1 :=
          (HXP2T1Aux.length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)).trans hr
        have l1 : PRINTBR.reflLen cs 1 = 0 := F9.Carter.reflLength_one cs
        have eq : v.val = g := (choices v.val).resolve_left hv
        have ne : e ≠ v := fun eqv => hv ((congrArg Subtype.val eqv).symm.trans he)
        rw [Matrix.add_apply, Matrix.one_apply_ne ne, zero_add]
        exact if_pos ⟨by rw [he, eq, one_mul], by rw [he, eq, lg, l1]⟩
      · apply hFall B W M cs χ hirr
        have hp : 0 < Fintype.card B := Fintype.card_pos_iff.mpr hirr.1
        omega
    exact HXP2T1Aux.lemma3_at_of_principal cs χ hirr periodFalling X m hm
  let RankIdentities : Prop :=
    ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 2 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → X ≠ ⊥ →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let N := P2T1.cardN cs X
      let w := P2T1.cardWX cs X
      let C := P2T1.chiX cs μ X
      let D (a : ℕ) := P2T1.Kpos cs χ X a * N - C ((a : ℤ) * h + 1) * w
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      let ChainSplit : Prop := 2 ≤ k → ∀ a : ℕ, 1 ≤ a → D (a + 1) = D a + D 1
      let ProperParabolicSum : Prop := ∀ a : ℕ, 1 ≤ a →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * N =
          (-1) ^ k * (C ((a : ℤ) * h - 1) - C ((a : ℤ) * h + 1)) * w
      ChainSplit ∧ ProperParabolicSum
  have theorem1_of_lemma3_and_rank_identities (h₃ : P2L3.LEM3I) (rankStep : RankIdentities) :
      P2T1.THM1 := by as_aux_lemma =>
    apply HXP2T1Aux.theorem1_of_split_parabolics_rotation h₃
    intro B W _ _ _ _ _ M cs χ hirr hn μ hμ X hX hx ih
    obtain ⟨split, proper⟩ := rankStep B W M cs χ hirr hn μ hμ X hX hx ih
    refine ⟨split, proper, ?_⟩
    as_aux_lemma =>
      clear split proper ih hx hX hμ μ hn hirr h₃ rankStep lemma3_of_falling RankIdentities Falling FallingAt
      intro b hb
      let h := P2L2.hC χ
      let m := 2*b
      let N := b*h
      let g := PRINTBR.coxC χ
      let k := Module.finrank ℝ X
      let Pos := Fin (P2L2.word χ m).length
      let J := Fin (N+1)
      let classSet (d : Bool) := Finset.univ.filter (fun i : B => χ.colour i = d)
      let nodes := (classSet true).toList ++ (classSet false).toList
      let bit (i : B) : ℕ := if χ.colour i = true then 0 else 1
      let val (j : ℕ) (i : B) := (g^j)⁻¹ * cs.simple i * g^j
      let sym (j : ℕ) (i : B) := (2*j+bit i, val j i)
      let code (x : J × B) := sym x.1.val x.2
      let cells := (List.finRange (N+1)).product nodes
      let tagged (j : ℕ) := (P2L2.blk χ j).map (fun t => (j,t))
      have shift (j a : ℕ) : P2L2.blk χ (j+2*a) =
          (P2L2.blk χ j).map (fun t => (g^a)⁻¹ * t * g^a) := by
        induction a with
        | zero => simp
        | succ a ih =>
          rw [show j+2*(a+1) = (j+2*a)+2 by omega]
          simp [P2L2.blk, ih, List.map_map, pow_succ, mul_assoc, Function.comp_def, g]
      have rows (j : ℕ) : tagged (2*j) ++ tagged (2*j+1) = nodes.map (sym j) := by
        have eK := shift 0 j
        rw [Nat.zero_add] at eK
        have eJ := shift 1 j
        rw [Nat.add_comm 1 (2*j)] at eJ
        unfold tagged nodes
        rw [eK, eJ, List.map_append]
        simp only [P2L2.blk, List.map_map]
        congr 1
        · apply List.map_congr_left
          intro i hi
          have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
          simp [sym, bit, val, hc]
        · apply List.map_congr_left
          intro i hi
          have hc := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
          simp [sym, bit, val, hc]
      have paired (r : ℕ) : (List.range (2*r)).flatMap tagged =
          (List.range r).flatMap (fun j => nodes.map (sym j)) := by
        induction r with
        | zero => simp
        | succ r ih =>
          rw [show 2*(r+1) = (2*r+1)+1 by omega, List.range_succ, List.range_succ (n := 2*r),
            List.range_succ (n := r)]
          simp only [List.flatMap_append, List.flatMap_singleton, ih, List.append_assoc, rows]
      have enumVal (r : ℕ) : (List.finRange r).map Fin.val = List.range r := by
        induction r with
        | zero => rfl
        | succ r ih =>
          rw [List.finRange_succ_last, List.map_append, List.range_succ, ← ih]
          simp [List.map_map, Function.comp_def]
      have wordEq : P2L2.word χ m = cells.map code := by
        change (List.range (m*h+2)).flatMap tagged = _
        rw [show m*h+2 = 2*(N+1) by dsimp [m,N]; ring, paired, ← enumVal (N+1), List.flatMap_map]
        change _ = ((List.finRange (N+1)).flatMap (fun j => nodes.map (fun i => (j,i)))).map code
        simp [List.map_flatMap, List.map_map, Function.comp_def, code]
      have nodesND : nodes.Nodup := by
        apply List.nodup_append'.mpr
        refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
        intro i hi hj
        have a := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        have b := (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
        exact Bool.noConfusion (a.symm.trans b)
      have memNodes (i : B) : i ∈ nodes := by cases hi : χ.colour i <;> simp [nodes, classSet, hi]
      have cellND : cells.Nodup := (List.nodup_finRange _).product nodesND
      have cellMem (x : J × B) : x ∈ cells := by
        rcases x with ⟨j,i⟩
        exact List.mem_product.mpr ⟨List.mem_finRange _,memNodes _⟩
      have nlen : (P2L2.word χ m).length = cells.length := (congrArg List.length wordEq).trans (List.length_map code)
      let lookup (p : Pos) := cells.get (Fin.cast nlen p)
      have bij : Function.Bijective lookup := by
        constructor
        · intro p q he
          exact Fin.ext (congrArg (fun j : Fin cells.length => j.val) ((List.nodup_iff_injective_get.mp cellND) he))
        · intro x
          obtain ⟨j,hj⟩ := List.mem_iff_get.mp (cellMem x)
          exact ⟨Fin.cast nlen.symm j, by simpa [lookup] using hj⟩
      let e : Pos ≃ J × B := Equiv.ofBijective lookup bij
      have labEq (p : Pos) : (P2L2.word χ m).get p = code (e p) := by
        have getMap {l : List (ℕ × W)} (he : l = cells.map code) (p : Fin l.length) :
            l.get p = code (cells.get ⟨p.val, p.isLt.trans_eq ((congrArg List.length he).trans (List.length_map code))⟩) := by
          subst l
          simp [List.get_eq_getElem]
        exact getMap wordEq p
      have enumCells : (List.finRange (P2L2.word χ m).length).map e = cells := by
        have map_cast {r s : ℕ} (eq : r = s) :
            (List.finRange r).map (Fin.cast eq) = List.finRange s := by subst s; simp
        change (List.finRange _).map (cells.get ∘ Fin.cast nlen) = _
        rw [← List.map_map, map_cast, List.map_get_finRange]
      let picked (f : Finset Pos) (x : J × B) := e.symm x ∈ f
      let rowNodes (f : Finset Pos) (j : J) := nodes.filter (fun i => decide (picked f (j,i)))
      let row (f : Finset Pos) (j : J) := ((rowNodes f j).map (val j.val)).prod
      have byRow (f : Finset Pos) :
          P2L2.prodL χ m f = ((List.finRange (N+1)).map (row f)).prod := by
        let L := List.finRange (P2L2.word χ m).length
        have pred : (fun p : Pos => decide (p ∈ f)) = (fun x => decide (picked f x)) ∘ e := by
          funext p
          simp [picked]
        have sel : (L.filter (fun p => decide (p ∈ f))).map e = cells.filter (fun x => decide (picked f x)) := by
          rw [pred, ← List.filter_map, show L.map e = cells from enumCells]
        have hfun : (fun p : Pos => ((P2L2.word χ m).get p).2) = (Prod.snd ∘ code) ∘ e := by
          funext p; exact congrArg Prod.snd (labEq p)
        unfold P2L2.prodL
        rw [hfun, ← List.map_map, show (List.finRange _).filter (fun p : Pos => decide (p ∈ f)) =
          L.filter (fun p => decide (p ∈ f)) from rfl, sel]
        change (((((List.finRange (N+1)).flatMap (fun j => nodes.map (fun i => (j,i)))).filter _).map _).prod) = _
        simp only [List.filter_flatMap, List.filter_map, List.map_flatMap, List.map_map]
        have flatten (l : List J) (F : J → List W) :
            (l.flatMap F).prod = (l.map (fun j => (F j).prod)).prod := by
          induction l with
          | nil => rfl
          | cons j l ih => simp [List.prod_append, ih]
        rw [flatten]
        rfl
      let shiftPos : Pos ≃ Pos := e.trans (((finRotate (N+1)).symm.prodCongr (Equiv.refl B)).trans e.symm)
      let rot := shiftPos.finsetCongr
      have moved (f : Finset Pos) (j : J) (i : B) :
          picked (rot f) (j,i) ↔ picked f (finRotate (N+1) j,i) := by
        change e.symm (j,i) ∈ f.map shiftPos.toEmbedding ↔ _
        rw [Finset.mem_map_equiv]
        simp [shiftPos, picked]
      have stepJ (j : Fin N) : finRotate (N+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      have rowNodesRot (f : Finset Pos) (j : J) : rowNodes (rot f) j = rowNodes f (finRotate (N+1) j) := by
        unfold rowNodes
        apply List.filter_congr
        intro i _
        by_cases hp : picked (rot f) (j,i)
        · exact (decide_eq_true hp).trans (decide_eq_true ((moved f j i).mp hp)).symm
        · exact (decide_eq_false hp).trans (decide_eq_false ((moved f j i).not.mp hp)).symm
      have gN : g^N = 1 := by
        dsimp [N, h, P2L2.hC, g]
        rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have rowMid (f : Finset Pos) (j : Fin N) :
          row (rot f) j.castSucc = MulAut.conj g (row f j.succ) := by
        unfold row
        rw [rowNodesRot, stepJ, map_list_prod, List.map_map]
        congr 1
        apply List.map_congr_left
        intro i _
        change (g^j.val)⁻¹ * cs.simple i * g^j.val =
          g * ((g^(j.val+1))⁻¹ * cs.simple i * g^(j.val+1)) * g⁻¹
        rw [pow_succ]
        group
      have rowLast (f : Finset Pos) : row (rot f) (Fin.last N) = row f 0 := by
        unfold row
        rw [rowNodesRot, finRotate_last]
        congr 1
        apply List.map_congr_left
        intro i _
        change (g^N)⁻¹ * cs.simple i * g^N = (g^0)⁻¹ * cs.simple i * g^0
        simp [gN]
      let tailProd (f : Finset Pos) := ((List.finRange N).map (fun j => row f j.succ)).prod
      have oldProd (f : Finset Pos) : P2L2.prodL χ m f = row f 0 * tailProd f := by
        rw [byRow, List.finRange_succ]
        simp [tailProd, List.map_map, Function.comp_def]
      have newProd (f : Finset Pos) :
          P2L2.prodL χ m (rot f) = (g * tailProd f * g⁻¹) * row f 0 := by
        rw [byRow, List.finRange_succ_last, List.map_append, List.prod_append]
        change _ * (row (rot f) (Fin.last N) * 1) = _
        rw [rowLast, mul_one]
        congr 1
        change _ = MulAut.conj g (tailProd f)
        simp only [tailProd, map_list_prod, List.map_map]
        congr 1
        apply List.map_congr_left
        exact fun j _ => rowMid f j
      have complement (f : Finset Pos) : (P2L2.prodL χ m (rot f))⁻¹*g =
          tailProd f * ((P2L2.prodL χ m f)⁻¹*g) * (tailProd f)⁻¹ := by
        rw [newProd f, oldProd f]; group
      let same (f : Finset Pos) := P2L2.SameType cs X (PRINTBR.fixSp cs ((P2L2.prodL χ m f)⁻¹*g))
      let face (f : Finset Pos) := P2L2.IsFace χ m f ∧ same f
      have orbit (s v : W) (ht : P2L2.SameType cs X (PRINTBR.fixSp cs v)) :
          P2L2.SameType cs X (PRINTBR.fixSp cs (s*v*s⁻¹)) := by
        have eq : PRINTBR.fixSp cs (s*v*s⁻¹) = (PRINTBR.fixSp cs v).map (HXPRINTBR.sg cs s) := by
          ext x
          constructor
          · intro hx
            have he := HXPRINTBR.mem_fix.mp hx
            rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul] at he
            have hf := congrArg (HXPRINTBR.sg cs s⁻¹) he
            rw [HXPRINTBR.sg_inv_sg] at hf
            exact ⟨_, HXPRINTBR.mem_fix.mpr hf, HXPRINTBR.sg_sg_inv cs s x⟩
          · rintro ⟨y, hy, rfl⟩
            apply HXPRINTBR.mem_fix.mpr
            rw [HXPRINTBR.sg_mul, HXPRINTBR.sg_mul, HXPRINTBR.sg_inv_sg, HXPRINTBR.mem_fix.mp hy]
        obtain ⟨a,ha⟩ := ht
        exact ⟨s*a, by rw [eq, ha, ← Submodule.map_comp, map_mul]; rfl⟩
      have lengthProd (f : Finset Pos) : PRINTBR.reflLen cs (P2L2.prodL χ m f) ≤ f.card := by
        let s := (List.finRange (P2L2.word χ m).length).filter (fun p => decide (p ∈ f))
        have sf : s.toFinset = f := by ext p; simp [s, Pos]
        have sl := List.toFinset_card_of_nodup ((List.nodup_finRange _).filter (fun p : Pos => decide (p ∈ f)))
        have hlen : s.length = f.card := sl.symm.trans (congrArg Finset.card sf)
        have le := F9.Carter.reflLength_le_length cs (s.map (fun p => ((P2L2.word χ m).get p).2))
          (w := P2L2.prodL χ m f) (fun t ht => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
            rw [labEq]
            change cs.IsReflection ((g^(e p).1.val)⁻¹ * cs.simple (e p).2 * g^(e p).1.val)
            simpa only [inv_inv] using HXPRINTBR.isRefl_conj cs (g^(e p).1.val)⁻¹ (cs.isReflection_simple (e p).2)) rfl
        rw [List.length_map, hlen] at le
        exact le
      have rankFace (f : Finset Pos) : face f ↔ f.card = k ∧ same f := by
        constructor
        · exact fun hf => ⟨HXP2T1Aux.face_card_of_type cs χ hf.1 hf.2, hf.2⟩
        · rintro ⟨hk,hs⟩
          let p := P2L2.prodL χ m f
          let v := p⁻¹*g
          have rank : PRINTBR.reflLen cs v + k = Fintype.card B := by
            have hcar : PRINTBR.reflLen cs v + Module.finrank ℝ (PRINTBR.fixSp cs v) = Fintype.card B :=
              F9.carter_reflLength_add_finrank_ker cs v
            rwa [HXP2T1Aux.sameType_finrank cs hs] at hcar
          have subadd : PRINTBR.reflLen cs g ≤ PRINTBR.reflLen cs p + PRINTBR.reflLen cs v := by
            obtain ⟨l, hl, lr, lp⟩ := F9.Carter.exists_list_reflLength cs p
            obtain ⟨l', hl', lr', lp'⟩ := F9.Carter.exists_list_reflLength cs v
            have le := F9.Carter.reflLength_le_length cs (l++l') (w := g)
              (fun t ht => (List.mem_append.mp ht).elim (lr t) (lr' t))
              (by rw [List.prod_append, lp, lp']; exact mul_inv_cancel_left p g)
            simp only [List.length_append, hl, hl'] at le
            exact le
          have full : PRINTBR.reflLen cs g = Fintype.card B :=
            HXP2T1Aux.length_of_fix_bot cs (HXPRINTBR.fix_c_bot cs χ)
          have bound : PRINTBR.reflLen cs p ≤ f.card := lengthProd f
          exact ⟨⟨(by omega : PRINTBR.reflLen cs p = f.card),
            (by omega : PRINTBR.reflLen cs p + PRINTBR.reflLen cs v = PRINTBR.reflLen cs g)⟩, hs⟩
      have stable {f : Finset Pos} (hf : face f) : face (rot f) := by
        have base := (rankFace f).mp hf
        apply (rankFace _).mpr
        refine ⟨(Finset.card_map _).trans base.1, ?_⟩
        unfold same
        rw [complement]
        exact orbit _ _ base.2
      let S := Finset.univ.filter face
      have imageS : S.image rot = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro f hf
          obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, stable ((Finset.mem_filter.mp hq).2)⟩
        · rw [Finset.card_image_of_injective _ rot.injective]
      let cnt (j : J) (i : B) := (S.filter (fun f => picked f (j,i))).card
      have movedCount (j : J) (i : B) : cnt j i = cnt (finRotate (N+1) j) i := by
        let T := S.filter (fun f => picked f (finRotate (N+1) j,i))
        have sets : T.image rot = S.filter (fun f => picked f (j,i)) := by
          ext f
          constructor
          · intro hf
            obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
            obtain ⟨hq,hp⟩ := Finset.mem_filter.mp hq
            refine Finset.mem_filter.mpr ⟨?_, (moved q j i).mpr hp⟩
            rw [← imageS]; exact Finset.mem_image_of_mem _ hq
          · intro hf
            obtain ⟨hf,hp⟩ := Finset.mem_filter.mp hf
            rw [← imageS] at hf
            obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hf
            exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, (moved q j i).mp hp⟩, rfl⟩
        exact (congrArg Finset.card sets).symm.trans (Finset.card_image_of_injective _ rot.injective)
      have uniform (j : J) (i : B) : cnt j i = cnt 0 i := by
        induction j using Fin.induction with
        | zero => rfl
        | succ j hj => exact (stepJ j ▸ movedCount j.castSucc i).symm.trans hj
      have cntSum (x : J × B) : cnt x.1 x.2 = ∑ f ∈ S, if picked f x then 1 else 0 :=
        (Finset.sum_boole (fun f => picked f x) S).symm
      have allCells (f : Finset Pos) : (∑ x : J × B, if picked f x then 1 else 0 : ℕ) = f.card := by
        rw [Finset.sum_boole]
        have eq : Finset.univ.filter (fun x => picked f x) = f.map e.toEmbedding := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, picked]
        rw [eq, Finset.card_map] <;> rfl
      have total : (∑ j : J, ∑ i : B, cnt j i) = S.card * k := by
        calc
          _ = ∑ x : J × B, cnt x.1 x.2 := (Fintype.sum_prod_type _).symm
          _ = ∑ f ∈ S, f.card := by simp_rw [cntSum]; rw [Finset.sum_comm]; simp_rw [allCells]
          _ = ∑ _ ∈ S, k := Finset.sum_congr rfl fun f hf => ((rankFace f).mp (Finset.mem_filter.mp hf).2).1
          _ = _ := by simp
      let anchor (i : B) : J := if χ.colour i = true then 0 else Fin.last N
      let ids (f : Finset Pos) := Finset.univ.filter (fun i => picked f (anchor i,i))
      have pairLab (j : J) (i : B) : (P2L2.word χ m).get (e.symm (j,i)) = sym j.val i := by
        rw [labEq]; simp [code]
      have bound : m*h+1 = 2*N+1 := by dsimp [m,N]; ring
      have endpoint (j : J) (i : B) :
          ((sym j.val i).1 = 0 ∨ (sym j.val i).1 = m*h+1) ↔ j = anchor i := by
        cases hc : χ.colour i
        · change (2*j.val+bit i = 0 ∨ 2*j.val+bit i = m*h+1) ↔ j = anchor i
          rw [Fin.ext_iff, bound]
          simp only [bit, anchor, hc, Bool.false_eq_true, if_false, Fin.val_last]
          omega
        · change (2*j.val+bit i = 0 ∨ 2*j.val+bit i = m*h+1) ↔ j = anchor i
          rw [Fin.ext_iff, bound]
          simp only [bit, anchor, hc, if_true, Fin.val_zero]
          omega
      have simpleEnd (i : B) : (sym (anchor i).val i).2 = cs.simple i := by
        cases hc : χ.colour i <;> simp [sym, val, anchor, hc, gN]
      have endSet (f : Finset Pos) : P2L3.endRefl χ m f = cs.simple '' (ids f : Set B) := by
        ext t
        constructor
        · rintro ⟨p,hp,hend,ht⟩
          obtain ⟨⟨j,i⟩,rfl⟩ := e.symm.surjective p
          rw [pairLab] at hend ht
          obtain rfl := (endpoint j i).mp hend
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, (simpleEnd i).symm.trans ht⟩
        · rintro ⟨i,hi,rfl⟩
          refine ⟨e.symm (anchor i,i), (Finset.mem_filter.mp hi).2, ?_, ?_⟩
          · rw [pairLab]; exact (endpoint _ _).mpr rfl
          · rw [pairLab]; exact simpleEnd i
      have endIff (f : Finset Pos) (U : Finset B) :
          P2L3.endRefl χ m f = cs.simple '' (U : Set B) ↔ ids f = U := by
        rw [endSet]
        exact ⟨fun he => Finset.coe_injective (Set.image_injective.mpr (F9.Glue.simple_injective cs) he),
          fun he => he ▸ rfl⟩
      have cardTotal : P2L3.Fall cs χ X m = S.card := by
        rw [P2L3.Fall, ← Set.ncard_coe_finset]
        congr 1
        ext f
        change _ ↔ f ∈ S
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, face, same, g, Set.mem_setOf_eq]
      have cardU (U : Finset B) : P2L3.FU cs χ U X m = (S.filter (fun f => ids f = U)).card := by
        rw [P2L3.FU, ← Set.ncard_coe_finset]
        congr 1
        ext f
        change _ ↔ f ∈ S.filter (fun f => ids f = U)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, face, same, g, Set.mem_setOf_eq, endIff, and_assoc]
      have marked : (∑ U : Finset B, U.card * P2L3.FU cs χ U X m) = ∑ i : B, cnt 0 i := by
        calc
          _ = ∑ U : Finset B, ∑ _f ∈ S.filter (fun f => ids f = U), U.card := by
            apply Finset.sum_congr rfl
            intro U _
            exact (congrArg (U.card * ·) (cardU U)).trans (by
              simp only [Finset.sum_const, Nat.nsmul_eq_mul]; exact Nat.mul_comm _ _)
          _ = ∑ f ∈ S, (ids f).card :=
            Finset.sum_fiberwise_of_maps_to' (g := ids) (fun _ _ => Finset.mem_univ _) Finset.card
          _ = ∑ i : B, cnt (anchor i) i := by
            have unit (f : Finset Pos) : (ids f).card = ∑ i : B, if picked f (anchor i,i) then 1 else 0 :=
              (Finset.sum_boole _ _).symm
            simp_rw [unit]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => (cntSum (anchor i,i)).symm
          _ = _ := Finset.sum_congr rfl fun i _ => uniform (anchor i) i
      have natCount : k * P2L3.Fall cs χ X m = (N+1) * (∑ U : Finset B, U.card * P2L3.FU cs χ U X m) := by
        rw [cardTotal, Nat.mul_comm k, ← total, marked]
        calc
          _ = ∑ _ : J, ∑ i : B, cnt 0 i := Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => uniform j i
          _ = _ := by simp [J]
      have z : (k : ℤ) * (P2L3.Fall cs χ X m : ℤ) =
          ((N+1 : ℕ) : ℤ) * (∑ U : Finset B, (U.card : ℤ) * (P2L3.FU cs χ U X m : ℤ)) := by exact_mod_cast natCount
      have twice : (m : ℤ)*(h : ℤ)+2 = 2*((N+1 : ℕ) : ℤ) := by dsimp [m,N]; push_cast; ring
      change 2*(k : ℤ)*(P2L3.Fall cs χ X m : ℤ) = ((m : ℤ)*(h : ℤ)+2)*_
      rw [twice, mul_assoc, z, mul_assoc]
  have unit_of_falling_and_rank_identities (hf : Falling) (hr : RankIdentities) : P2T1.THM1 := by
    as_aux_lemma => exact theorem1_of_lemma3_and_rank_identities (lemma3_of_falling hf) hr
  apply unit_of_falling_and_rank_identities
  case hf =>
    intro B W _ _ _ _ _ M cs χ hirr hn e v he hv
    by_cases short : PRINTBR.reflLen cs v.val=1 ∨ Fintype.card B=2
    · exact (HXP2T1Aux.shortFalling cs χ hirr).2.2.2 e v he hv short
    · have rank : 3 ≤ Fintype.card B := by
        have ne : Fintype.card B ≠ 2 := fun h => short (Or.inr h)
        omega
      have grade : 2 ≤ PRINTBR.reflLen cs v.val := by
        have nz : PRINTBR.reflLen cs v.val ≠ 0 := fun h => hv (HXP2T1Aux.eq_one_of_length_zero cs h)
        have ne : PRINTBR.reflLen cs v.val ≠ 1 := fun h => short (Or.inl h)
        omega
      exact falling B W M cs χ hirr rank e v he grade
  case hr =>
    intro B W _ _ _ _ _ M cs χ hirr hn μ hμ X hX hx ih
    refine ⟨?chainSplit, ?parabolicSum⟩
    case chainSplit =>
      intro hk a ha
      by_cases two : Fintype.card B=2
      · have vd : Module.finrank ℝ (⊤ : Submodule ℝ (B →₀ ℝ))=2 := by
          rw [finrank_top, Module.finrank_finsupp_self, two]
        have top : X=⊤ := Submodule.eq_of_le_of_finrank_le le_top (vd ▸ hk)
        subst X
        simp only [HXP2T1Aux.dihedral_chain_top cs χ hirr two hμ, sub_self, add_zero]
      · have rank : 3 ≤ Fintype.card B := by omega
        exact (rankStep B W M cs χ hirr rank μ hμ X hX hk ih).1 a ha
    case parabolicSum =>
      intro a ha
      by_cases two : Fintype.card B=2
      · exact HXP2T1Aux.dihedral_proper cs χ hirr two hμ X hX hx a
      · by_cases one : Module.finrank ℝ X=1
        · exact HXP2T1Aux.line_proper_parabolic_sum cs χ hμ hX one a
        · have rank : 3 ≤ Fintype.card B := by omega
          have positive := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hx)
          rw [finrank_bot] at positive
          have dimension : 2 ≤ Module.finrank ℝ X := by omega
          exact (rankStep B W M cs χ hirr rank μ hμ X hX dimension ih).2 a ha

namespace HXP2T1Aux

open Classical P2L2

noncomputable section

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)

omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem length_swap (a b : W) : PRINTBR.reflLen cs (a * b) = PRINTBR.reflLen cs (b * a) := by
  simpa [mul_assoc] using HXPRINTBR.reflLen_conj cs a (b * a)

omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem length_mul_le (a b : W) :
    PRINTBR.reflLen cs (a * b) ≤ PRINTBR.reflLen cs a + PRINTBR.reflLen cs b := by
  obtain ⟨s, hs, hrs, hps⟩ := F9.Carter.exists_list_reflLength cs a
  obtain ⟨t, ht, hrt, hpt⟩ := F9.Carter.exists_list_reflLength cs b
  have h := F9.Carter.reflLength_le_length cs (w := a * b) (s ++ t)
    (fun v hv => (List.mem_append.mp hv).elim (hrs v) (hrt v)) (by simp [hps, hpt])
  change F9.reflLength cs (a * b) ≤ F9.reflLength cs a + F9.reflLength cs b
  simpa [List.length_append, hs, ht] using h

omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem absOrd_trans {a b c : W} (hab : PRINTBR.absOrd cs a b) (hbc : PRINTBR.absOrd cs b c) :
    PRINTBR.absOrd cs a c := by
  have h₁ := length_mul_le (cs := cs) (a⁻¹ * b) (b⁻¹ * c)
  have h₂ := length_mul_le (cs := cs) a (a⁻¹ * c)
  rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at h₁
  rw [show a * (a⁻¹ * c) = c by group] at h₂
  unfold PRINTBR.absOrd at *
  omega

private def step (t : W) : Matrix (NCt χ) (NCt χ) ℤ := fun x y =>
  if y.1 = x.1 * t ∧ PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs x.1 + 1 then 1 else 0

private theorem prod_steps (ts : List W) (ht : ∀ t ∈ ts, cs.IsReflection t) (x y : NCt χ) :
    ((ts.map (step χ)).prod) x y =
      if y.1 = x.1 * ts.prod ∧ PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs x.1 + ts.length
      then 1 else 0 := by
  classical
  induction ts generalizing x with
  | nil =>
    by_cases h : x = y
    · subst y; simp
    · have hn : y.1 ≠ x.1 := fun he => h (Subtype.ext he.symm)
      simp [h, hn]
  | cons t ts ih =>
    have hts : ∀ s ∈ ts, cs.IsReflection s := fun s hs => ht s (List.mem_cons_of_mem _ hs)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply]
    simp_rw [ih hts]
    by_cases good : y.1 = x.1 * (t * ts.prod) ∧
        PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs x.1 + (ts.length + 1)
    · refine Eq.trans ?_ (ite_eq_left good).symm
      let a := x.1 * t
      have hy : y.1 = a * ts.prod := by simpa [a, mul_assoc] using good.1
      have hr : PRINTBR.reflLen cs t ≤ 1 :=
        F9.Carter.reflLength_le_length cs [t] (by simpa using ht t (by simp)) (by simp)
      have htail : PRINTBR.reflLen cs ts.prod ≤ ts.length :=
        F9.Carter.reflLength_le_length cs ts hts rfl
      have ha : PRINTBR.reflLen cs a ≤ PRINTBR.reflLen cs x.1 + PRINTBR.reflLen cs t :=
        length_mul_le _ _
      have hya := length_mul_le (cs := cs) a ts.prod
      rw [← hy] at hya
      have hlen := good.2
      have ha' : PRINTBR.reflLen cs a = PRINTBR.reflLen cs x.1 + 1 := by omega
      have htail' : PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs a + ts.length := by omega
      have hay : PRINTBR.absOrd cs a y.1 := by
        unfold PRINTBR.absOrd
        rw [show a⁻¹ * y.1 = ts.prod by rw [hy]; group]
        omega
      let z : NCt χ := ⟨a, absOrd_trans hay y.2⟩
      rw [Finset.sum_eq_single z]
      · have hh : z.1 = x.1 * t ∧ PRINTBR.reflLen cs z.1 = PRINTBR.reflLen cs x.1 + 1 := ⟨rfl, ha'⟩
        have hh' : y.1 = z.1 * ts.prod ∧ PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs z.1 + ts.length :=
          ⟨hy, htail'⟩
        simp only [step, ite_eq_left hh, ite_eq_left hh', one_mul]
      · intro w _ hw
        have hn : w.1 ≠ x.1 * t := fun he => hw (Subtype.ext he)
        simp [step, hn]
      · simp
    · refine Eq.trans ?_ (ite_eq_right good).symm
      apply Finset.sum_eq_zero
      intro z _
      by_cases headOK : z.1 = x.1 * t ∧ PRINTBR.reflLen cs z.1 = PRINTBR.reflLen cs x.1 + 1
      · have tailBad : ¬ (y.1 = z.1 * ts.prod ∧
            PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs z.1 + ts.length) := by
          rintro ⟨hp, hl⟩
          exact good ⟨by rw [hp, headOK.1, mul_assoc], by have := headOK.2; omega⟩
        simp [tailBad]
      · simp [step, headOK]

/-- Expanding an ordered product retains the order of the selected indices. -/
private theorem expand_positions {I R : Type*} [DecidableEq I] [Semiring R]
    (A : I → R) (l : List I) (hl : l.Nodup) :
    (l.map (fun i => 1 + A i)).prod =
      ∑ f ∈ l.toFinset.powerset, ((l.filter (fun i => decide (i ∈ f))).map A).prod := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have hna : a ∉ l.toFinset := by simpa using ha
    rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.sum_powerset_insert hna,
      add_mul, one_mul, ih hl, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro f hf
      have hn : a ∉ f := fun h => hna (Finset.mem_powerset.mp hf h)
      simp [hn]
    · apply Finset.sum_congr rfl
      intro f _
      have he : l.filter (fun i => decide (i ∈ insert a f)) = l.filter (fun i => decide (i ∈ f)) := by
        apply List.filter_congr
        intro i hi
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp [hia]
      rw [List.filter_cons_of_pos (by simp), he, List.map_cons, List.prod_cons]

private theorem selected_length {n : ℕ} (f : Finset (Fin n)) :
    ((List.finRange n).filter (fun k => decide (k ∈ f))).length = f.card := by
  let ks := (List.finRange n).filter (fun k => decide (k ∈ f))
  have heq : ks.toFinset = f := by ext; simp [ks]
  change ks.length = f.card
  rw [← heq]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm

omit [Fintype W] [DecidableEq W] in
/-- The factor between two comparable noncrossing elements is itself noncrossing. -/
private theorem factor_below {x y : NCt χ} (h : PRINTBR.absOrd cs x.1 y.1) :
    PRINTBR.absOrd cs (x.1⁻¹ * y.1) (PRINTBR.coxC χ) := by
  apply absOrd_trans (b := y.1) _ y.2
  unfold PRINTBR.absOrd
  rw [show (x.1⁻¹ * y.1)⁻¹ * y.1 = y.1⁻¹ * x.1 * (y.1⁻¹)⁻¹ by group,
    HXPRINTBR.reflLen_conj, Nat.add_comm]
  exact h

private theorem matrix_of_unique_subwords (L : List W) (hr : ∀ t ∈ L, cs.IsReflection t)
    (hu : ∀ p : NCt χ, ∃! f : Finset (Fin L.length),
      (((List.finRange L.length).filter (fun k => decide (k ∈ f))).map L.get).prod = p.1 ∧
        f.card = PRINTBR.reflLen cs p.1) :
    zeta1 χ = (L.map (fun t => 1 + step χ t)).prod := by
  classical
  let pick (f : Finset (Fin L.length)) :=
    ((List.finRange L.length).filter (fun k => decide (k ∈ f))).map L.get
  have hlen (f) : (pick f).length = f.card := by simp only [pick, List.length_map, selected_length]
  have hrs (f) : ∀ t ∈ pick f, cs.IsReflection t := by
    intro t ht; obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht; exact hr _ (List.get_mem L k)
  have he : (L.map (fun t => 1 + step χ t)).prod =
      ∑ f : Finset (Fin L.length), ((pick f).map (step χ)).prod := by
    calc
      _ = ((List.finRange L.length).map (fun k => 1 + step χ (L.get k))).prod := by
        conv_lhs => rw [← List.map_get_finRange L]
        rw [List.map_map]; rfl
      _ = _ := by
        rw [expand_positions _ _ (List.nodup_finRange _), List.toFinset_finRange, Finset.powerset_univ]
        simp only [pick, List.map_map, Function.comp_def]
  rw [he]
  ext x y
  rw [Matrix.sum_apply]
  simp_rw [prod_steps χ _ (hrs _) x y, hlen]
  by_cases hxy : PRINTBR.absOrd cs x.1 y.1
  · let p : NCt χ := ⟨_, factor_below χ hxy⟩
    have hl : PRINTBR.reflLen cs x.1 + PRINTBR.reflLen cs p.1 = PRINTBR.reflLen cs y.1 := hxy
    have hit (f) : (y.1 = x.1 * (pick f).prod ∧ PRINTBR.reflLen cs y.1 = PRINTBR.reflLen cs x.1 + f.card) ↔
        (pick f).prod = p.1 ∧ f.card = PRINTBR.reflLen cs p.1 := by
      constructor
      · rintro ⟨hg, hn⟩
        refine ⟨?_, by omega⟩
        change _ = x.1⁻¹ * y.1
        rw [hg]; group
      · rintro ⟨hg, hn⟩
        refine ⟨?_, by omega⟩
        rw [hg]; change _ = x.1 * (x.1⁻¹ * y.1); group
    obtain ⟨f, hf, hun⟩ := hu p
    rw [Finset.sum_eq_single f]
    · exact (show zeta1 χ x y = 1 from ite_eq_left hxy).trans (ite_eq_left ((hit f).2 hf)).symm
    · intro f' _ hn
      exact ite_eq_right (fun hh => hn (hun f' ((hit f').1 hh)))
    · simp
  · have hzero : zeta1 χ x y = 0 := ite_eq_right hxy
    rw [hzero]
    symm
    apply Finset.sum_eq_zero
    intro f _
    apply ite_eq_right
    rintro ⟨hg, hn⟩
    have hle : PRINTBR.reflLen cs (pick f).prod ≤ f.card := by
      rw [← hlen f]; exact F9.Carter.reflLength_le_length cs _ (hrs f) rfl
    have hmul := length_mul_le (cs := cs) x.1 (pick f).prod
    rw [← hg] at hmul
    apply hxy
    unfold PRINTBR.absOrd
    rw [show x.1⁻¹ * y.1 = (pick f).prod by rw [hg]; group]
    omega

end

variable {B W : Type} [Fintype B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

set_option maxHeartbeats 4000000

omit [Fintype W] [DecidableEq W] in
open P2L2 in
private theorem block_after (χ : F16.Bicolouring cs) (n : ℕ) :
    blk χ (n + 1) = ((Finset.univ.filter (fun i => χ.colour i = decide (Odd n))).toList).map
      (fun i => F9.altProd (χ.prod false) (χ.prod true) n * cs.simple i *
        (F9.altProd (χ.prod false) (χ.prod true) n)⁻¹) := by
  classical
  have hs (b : Bool) : χ.prod b * χ.prod b = 1 :=
    F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b
  have hi (b : Bool) : (χ.prod b)⁻¹ = χ.prod b := inv_eq_of_mul_eq_one_right (hs b)
  have hg : (PRINTBR.coxC χ)⁻¹ = χ.prod false * χ.prod true := by
    simp [PRINTBR.coxC, hi]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [blk, F9.altProd]
  | one =>
    rw [show decide (Odd 1) = true by decide, F9.Word.altProd_one]
    simp only [blk, List.map_map]
    apply List.map_congr_left
    intro i hmem
    have hc : χ.colour i = true := (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hcomm : Commute (cs.simple i) (χ.prod true) := by
      unfold F16.Bicolouring.prod
      apply Finset.noncommProd_commute
      intro j hj
      exact χ.comm i j (hc.trans (Finset.mem_filter.mp hj).2.symm)
    have hsimp : χ.prod true * cs.simple i * χ.prod true = cs.simple i := by
      rw [← hcomm.eq, mul_assoc, hs, mul_one]
    change (PRINTBR.coxC χ)⁻¹ * cs.simple i * PRINTBR.coxC χ = _
    calc
      _ = χ.prod false * (χ.prod true * cs.simple i * χ.prod true) * χ.prod false := by
        rw [hg, PRINTBR.coxC]
        group
      _ = _ := by rw [hsimp, hi]
  | more n ih _ =>
    have ha : F9.altProd (χ.prod false) (χ.prod true) (n + 2) =
        (PRINTBR.coxC χ)⁻¹ * F9.altProd (χ.prod false) (χ.prod true) n := by
      rw [hg]
      simp [F9.altProd, mul_assoc]
    have hp : Odd (n + 2) ↔ Odd n := by simp [Nat.odd_iff]
    rw [show blk χ (n + 2 + 1) = (blk χ (n + 1)).map
      (fun t => (PRINTBR.coxC χ)⁻¹ * t * PRINTBR.coxC χ) by rfl, ih, List.map_map, ha]
    simp only [hp]
    apply List.map_congr_left
    intro i _
    dsimp
    group

omit [Fintype B] [Fintype W] [DecidableEq W] in
private theorem complement_below_iff (p g : W) :
    PRINTBR.absOrd cs (p⁻¹ * g) g ↔ PRINTBR.absOrd cs p g := by
  have hc : PRINTBR.reflLen cs ((p⁻¹ * g)⁻¹ * g) = PRINTBR.reflLen cs p := by
    convert HXPRINTBR.reflLen_conj cs g⁻¹ p using 2
    group
  unfold PRINTBR.absOrd
  rw [hc, Nat.add_comm]

private noncomputable def blockPeriod (χ : F16.Bicolouring cs) : List W :=
  (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j + 1))

private def pick {α : Type} [DecidableEq α] (v : α → W) (l : List α) (f : Finset α) : W :=
  ((l.filter (fun k => decide (k ∈ f))).map v).prod

private def positionProd (rev : List W) (l : List (Fin rev.length)) : W :=
  (l.map rev.get).prod

private def HasRootCoordinates (cs : CoxeterSystem M W) (rev : List W) (γ : W) : Prop :=
  ∃ (β : Fin rev.length → B →₀ ℝ) (F : Fin rev.length → (B →₀ ℝ) →ₗ[ℝ] ℝ),
    (∀ i, F9.IsPosRootOf cs (rev.get i) (β i)) ∧ (∀ i, F i (β i) = 1) ∧
    (∀ i j, i < j → F i (β j) ≤ 0) ∧
    (∀ i z, z ∈ PRINTBR.movSp cs ((rev.get i)⁻¹ * γ) → F i z = 0)

/-- The period labels a reduced word for the longest element. That word is a prefix
of repetitions of a Coxeter word for the inverse bipartite element. -/
private theorem period_word (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    ∃ S base extra : List B, cs.IsReduced S ∧ blockPeriod χ = cs.leftInvSeq S ∧
      cs.wordProd S = F9.longest cs Set.univ ∧ base.Nodup ∧
      cs.wordProd base = (PRINTBR.coxC χ)⁻¹ ∧
      S ++ extra = (List.replicate (P2L2.hC χ) base).flatten := by
  classical
  let h := P2L2.hC χ
  let A := F9.altProd (χ.prod false) (χ.prod true)
  let γ := (PRINTBR.coxC χ)⁻¹
  let χ26 : F26.Bicolouring cs := ⟨χ.colour, χ.comm⟩
  let simpleBlock (n : ℕ) := F26.classList χ26 (decide (Odd n))
  let simpleWord (n : ℕ) := (List.range n).flatMap simpleBlock
  have wordStep (n : ℕ) : simpleWord (n+1) = simpleWord n ++ simpleBlock n := by
    simp [simpleWord, List.range_succ]
  have wordPrefix (n : ℕ) : cs.wordProd (simpleWord n) = A n := by
    induction n with
    | zero => simp [simpleWord, A]
    | succ n ih =>
      rcases Nat.even_or_odd n with he | ho
      ·
        rw [wordStep, cs.wordProd_append, ih]
        change _ = F9.altProd _ _ (n+1)
        rw [F9.Word.altProd_succ_right, ite_eq_left he]
        congr 1
        simp only [simpleBlock, Nat.not_odd_iff_even.mpr he, decide_false]
        exact (F26.Glue.prod_eq_wordProd_classList χ26 false).symm
      ·
        rw [wordStep, cs.wordProd_append, ih]
        change _ = F9.altProd _ _ (n+1)
        rw [F9.Word.altProd_succ_right, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
        congr 1
        simp only [simpleBlock, ho, decide_true]
        exact (F26.Glue.prod_eq_wordProd_classList χ26 true).symm
  have invAppend (l r : List B) :
      cs.leftInvSeq (l++r) = cs.leftInvSeq l ++ (cs.leftInvSeq r).map (MulAut.conj (cs.wordProd l)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.cons_append, CoxeterSystem.leftInvSeq, ih, List.map_append, List.map_map,
        List.cons.injEq, true_and, List.append_cancel_left_eq, CoxeterSystem.wordProd_cons]
      apply List.map_congr_left
      intro t _
      simp [MulAut.conj_apply, mul_assoc]
  have invClass (l : List B) (b : Bool) (hc : ∀ i ∈ l, χ.colour i = b) :
      cs.leftInvSeq l = l.map cs.simple := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [CoxeterSystem.leftInvSeq, List.map_cons, List.cons.injEq, true_and,
        ih (fun j hj => hc _ (List.mem_cons_of_mem _ hj)), List.map_map]
      apply List.map_congr_left
      intro j hj
      have hij := χ.comm i j ((hc _ List.mem_cons_self).trans (hc _ (List.mem_cons_of_mem _ hj)).symm)
      change cs.simple i * cs.simple j * (cs.simple i)⁻¹ = cs.simple j
      rw [hij.eq, mul_inv_cancel_right]
  have wordLabels (n : ℕ) : cs.leftInvSeq (simpleWord n) =
      (List.range n).flatMap (fun j => P2L2.blk χ (j+1)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [wordStep, invAppend, ih, wordPrefix, List.range_succ]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.append_cancel_left_eq]
      rw [invClass (simpleBlock n) (decide (Odd n)) (fun j hj =>
        (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2), List.map_map, block_after]
      rfl
  let S := simpleWord h
  have seqEq (n : ℕ) (e : Bool) :
      (List.range n).flatMap (fun j => F26.classList χ26 (if Odd j then !e else e)) =
        F26.awList χ26 e n := by
    induction n generalizing e with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, F26.Glue.awList_succ, ← ih (!e)]
      simp only [Nat.not_odd_zero, ite_false, List.append_cancel_left_eq]
      apply List.flatMap_congr
      intro j _
      by_cases hj : Odd j
      · simp [hj, Nat.not_odd_iff_even.mpr hj.add_one]
      · simp [hj, (Nat.not_odd_iff_even.mp hj).add_one]
  have hsred : cs.IsReduced S := by
    have heq : S = F26.awList χ26 false h := by
      apply Eq.trans _ (seqEq h false)
      apply List.flatMap_congr
      intro j _
      by_cases hj : Odd j <;> simp [simpleBlock, hj]
    rw [heq]
    exact F26.hred cs hirr χ26 false
  let base := F26.classList χ26 false ++ F26.classList χ26 true
  have baseProd : cs.wordProd base = γ := by
    change cs.wordProd (_++_) = (χ.prod true * χ.prod false)⁻¹
    rw [cs.wordProd_append, ← F26.Glue.prod_eq_wordProd_classList,
      ← F26.Glue.prod_eq_wordProd_classList, mul_inv_rev, HXPRINTBR.prod_inv_self, HXPRINTBR.prod_inv_self]
    rfl
  have baseNd : base.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨F26.Glue.nodup_classList _ _, F26.Glue.nodup_classList _ _, ?_⟩
    intro i hi ht
    exact Bool.false_ne_true (((F26.Glue.mem_classList _ _ _).mp hi).symm.trans
      ((F26.Glue.mem_classList _ _ _).mp ht))
  have doubled (n : ℕ) : simpleWord (n*2) = (List.replicate n base).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.succ_mul, wordStep (n*2+1), wordStep (n*2), ih, List.replicate_succ', List.flatten_append]
      have he : Even (n*2) := even_two.mul_left n
      simp [simpleBlock, Nat.not_odd_iff_even.mpr he, he.add_one, base, List.append_assoc]
  have whole : ∃ extra, S ++ extra = (List.replicate h base).flatten := by
    rw [← doubled, Nat.mul_two]
    change ∃ extra, _ ++ extra = (List.range (h+h)).flatMap simpleBlock
    rw [List.range_add, List.flatMap_append]
    exact ⟨_,rfl⟩
  obtain ⟨extra, hExt⟩ := whole
  refine ⟨S, base, extra, hsred, (wordLabels h).symm, ?_, baseNd, baseProd, hExt⟩
  exact (wordPrefix h).trans (F9.lemmaAW_word cs hirr (F16.Glue.toF9 χ)).2

private theorem period_reflections (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) (t : W) :
    t ∈ (blockPeriod χ).reverse ↔ cs.IsReflection t := by
  rw [List.mem_reverse]
  exact (period_blocks cs χ hirr).2 t

omit [Fintype B] [Fintype W] [DecidableEq W] in
/-- Rotating the Coxeter word at an occurrence of `x` and cancelling its first
letter leaves a word in the other simple generators. -/
private theorem rotate_word (base : List B) (γ : W) (baseNd : base.Nodup)
    (baseProd : cs.wordProd base = γ) (n : ℕ) (P : List B) (x : B) (U : List B)
    (he : (List.replicate n base).flatten = P ++ x :: U) :
    ∃ Q : List B, x ∉ Q ∧ cs.simple x * (cs.wordProd P)⁻¹ * γ * cs.wordProd P = cs.wordProd Q := by
  classical
  induction n generalizing P U with
  | zero => simp at he
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons] at he
    have skip (d : List B) (hP : P = base ++ d) (hU : (List.replicate n base).flatten = d ++ x::U) :
        ∃ Q : List B, x ∉ Q ∧ cs.simple x * (cs.wordProd P)⁻¹ * γ * cs.wordProd P = cs.wordProd Q := by
      obtain ⟨Q,hx,hg⟩ := ih d U hU
      refine ⟨Q,hx,?_⟩
      rw [hP, cs.wordProd_append, baseProd, ← hg]
      group
    rcases List.append_eq_append_iff.mp he with ⟨d,hP,hU⟩ | ⟨d,hB,hU⟩
    · exact skip d hP hU
    · cases d with
      | nil => exact skip [] (by simpa using hB.symm) (by simpa using hU.symm)
      | cons y d =>
        have hxy : x=y := (List.cons.inj hU).1
        subst y
        have hn := hB ▸ baseNd
        obtain ⟨_,ht,hdj⟩ := List.nodup_append'.mp hn
        have hxp : x ∉ P := fun h => hdj h List.mem_cons_self
        have hxd := (List.nodup_cons.mp ht).1
        refine ⟨d ++ P, by simpa using And.intro hxd hxp, ?_⟩
        have hγ : γ = cs.wordProd P * (cs.simple x * cs.wordProd d) := by
          rw [← baseProd, hB, cs.wordProd_append, cs.wordProd_cons]
        calc
          _ = cs.simple x * cs.simple x * (cs.wordProd d * cs.wordProd P) := by rw [hγ]; group
          _ = cs.wordProd (d++P) := by rw [cs.simple_mul_simple_self, one_mul, cs.wordProd_append]

private theorem period_coordinates (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    HasRootCoordinates cs (blockPeriod χ).reverse (PRINTBR.coxC χ)⁻¹ := by
  classical
  let h := P2L2.hC χ
  let period := blockPeriod χ
  let rev := period.reverse
  let γ := (PRINTBR.coxC χ)⁻¹
  obtain ⟨S, base, extra, hsred, hseq, _, baseNd, baseProd, hExt⟩ := period_word χ hirr
  have lab : period = cs.leftInvSeq S := hseq
  have revRefl (k : Fin rev.length) : cs.IsReflection (rev.get k) :=
    (period_reflections χ hirr _).mp (rev.get_mem k)
  have hsize : period.length = S.length := lab ▸ cs.length_leftInvSeq S
  let pos (k : Fin rev.length) := period.length - 1 - k.val
  have poslt (k : Fin rev.length) : pos k < S.length := by
    have hk : k.val < period.length := by simpa [rev] using k.isLt
    unfold pos
    omega
  let node (k) := S[pos k]'(poslt k)
  let pre (k) := cs.wordProd (S.take (pos k))
  let sg := F9.CoxeterSystem.geometricRepresentation cs
  let β (k) : B →₀ ℝ := sg (pre k) (F9.simpleRoot (node k))
  let F (k) : (B →₀ ℝ) →ₗ[ℝ] ℝ := (Finsupp.lapply (node k)).comp (sg (pre k)⁻¹)
  have refLab (k) : rev.get k = pre k * cs.simple (node k) * (pre k)⁻¹ := by
    change period.reverse[k.val] = _
    rw [List.getElem_reverse]
    exact (List.getElem_of_eq lab (show pos k < period.length by rw [hsize]; exact poslt k)).trans
      (cs.getElem_leftInvSeq S (pos k) (poslt k))
  refine ⟨β, F, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(F26.reduced_iff cs S).mp hsred (pos k) (poslt k), pre k, node k, rfl, refLab k⟩
  · intro k
    change sg (pre k)⁻¹ (sg (pre k) (F9.simpleRoot (node k))) (node k) = 1
    rw [F9.Glue.geometricRepresentation_inv_apply_apply cs]
    exact F9.Glue.simpleRoot_apply_self _
  · intro i j hij
    have hlt : pos j < pos i := by
      have hi : i.val < period.length := by simpa [rev] using i.isLt
      have hj : j.val < period.length := by simpa [rev] using j.isLt
      change i.val < j.val at hij
      unfold pos
      omega
    let seg := (S.take (pos i)).drop (pos j)
    let tail := (S.take (pos i)).drop (pos j + 1)
    have hlenTake : (S.take (pos i)).length = pos i := by simp [Nat.min_eq_left (poslt i).le]
    have hj' : pos j < (S.take (pos i)).length := by rwa [hlenTake]
    have hs : seg = node j :: tail := by
      simpa only [seg, tail, node, List.getElem_take] using List.drop_eq_getElem_cons hj'
    have hseg : cs.IsReduced seg := (hsred.take _).drop _
    have hprod : pre i = pre j * cs.wordProd seg := by
      have hh := congrArg cs.wordProd (List.take_append_drop (pos j) (S.take (pos i)))
      simpa only [CoxeterSystem.wordProd_append, List.take_take, Nat.min_eq_left hlt.le] using hh.symm
    have hshift : (pre i)⁻¹ * pre j = (cs.wordProd seg)⁻¹ := by rw [hprod]; group
    have hd : cs.length ((cs.wordProd seg)⁻¹ * cs.simple (node j)) < cs.length (cs.wordProd seg)⁻¹ := by
      have htail := (hseg.drop 1).eq
      rw [hs] at htail
      rw [cs.length_inv, hseg.eq, hs, cs.wordProd_cons, mul_inv_rev, cs.inv_simple,
        mul_assoc, cs.simple_mul_simple_self, mul_one, cs.length_inv]
      have ht : cs.length (cs.wordProd tail) = tail.length := by simpa using htail
      simpa only [ht, List.length_cons] using Nat.lt_succ_self tail.length
    change sg (pre i)⁻¹ (sg (pre j) (F9.simpleRoot (node j))) (node i) ≤ 0
    rw [← F9.Glue.geometricRepresentation_mul_apply cs, hshift]
    exact F9.Glue.nonpos_of_length_gt cs _ _ hd (node i)
  · have coordWord (Q : List B) (x : B) (hx : x ∉ Q) (z : B →₀ ℝ) :
        sg (cs.wordProd Q) z x = z x := by
      induction Q with
      | nil => exact congrArg (fun v : B →₀ ℝ => v x) (F9.Glue.geometricRepresentation_one_apply cs _)
      | cons i Q ih =>
        have hn : x ≠ i ∧ x ∉ Q := by simpa only [List.mem_cons, not_or] using hx
        change F9.CoxeterSystem.geometricRepresentation cs (cs.wordProd (i::Q)) z x = _
        rw [cs.wordProd_cons, F9.Glue.geometricRepresentation_mul_apply]
        exact (F8.Inv.simple_apply_apply_of_ne cs i _ hn.1).trans (ih hn.2)
    intro k z hz
    let P := S.take (pos k)
    have hS : P ++ node k :: S.drop (pos k+1) = S := by
      have hh := List.take_append_drop (pos k) S
      rw [List.drop_eq_getElem_cons (poslt k)] at hh
      exact hh
    have hfull : (List.replicate h base).flatten = P ++ node k :: (S.drop (pos k+1) ++ extra) := by
      calc
        _ = S ++ extra := hExt.symm
        _ = (P ++ node k :: S.drop (pos k+1)) ++ extra := congrArg (· ++ extra) hS.symm
        _ = _ := by simp only [List.append_assoc, List.cons_append]
    obtain ⟨Q,hQ,hg⟩ := rotate_word base γ baseNd baseProd h P (node k) _ hfull
    have hmove : (pre k)⁻¹ * ((rev.get k)⁻¹*γ) = cs.wordProd Q * (pre k)⁻¹ := by
      change cs.simple (node k) * (pre k)⁻¹ * γ * pre k = cs.wordProd Q at hg
      rw [(revRefl k).inv, refLab, ← hg]
      group
    obtain ⟨y,rfl⟩ := hz
    change F9.CoxeterSystem.geometricRepresentation cs (pre k)⁻¹ (sg ((rev.get k)⁻¹*γ) y - y) (node k) = 0
    rw [map_sub, Finsupp.sub_apply, sub_eq_zero]
    change sg (pre k)⁻¹ (sg ((rev.get k)⁻¹*γ) y) (node k) = _
    dsimp only [sg]
    rw [← F9.Glue.geometricRepresentation_mul_apply, hmove, F9.Glue.geometricRepresentation_mul_apply]
    exact coordWord Q (node k) hQ _

local notation "ℓ" => PRINTBR.reflLen cs

private theorem reflection_length_one (t : W) (ht : cs.IsReflection t) : ℓ t = 1 :=
  (reflection_iff_one cs t).mp ht

/-- The first available reflection below the target can be taken greedily. -/
private theorem greedy_subword (rev : List W)
    (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (l : List (Fin rev.length)) (hn : l.Nodup) (q : W)
    (hc : ∀ t, cs.IsReflection t → PRINTBR.absOrd cs t q → ∃ j ∈ l, rev.get j = t) :
    ∃ f : Finset (Fin rev.length), f ⊆ l.toFinset ∧ pick rev.get l f = q ∧ f.card = ℓ q := by
  classical
  have hasAtom (q : W) (hq : q ≠ 1) : ∃ t, cs.IsReflection t ∧ PRINTBR.absOrd cs t q := by
    obtain ⟨l, hl, hr, he⟩ := F9.Carter.exists_list_reflLength cs q
    cases l with
    | nil => exact False.elim (hq he.symm)
    | cons t l =>
      have ht := hr t List.mem_cons_self
      have htail : ℓ l.prod ≤ l.length :=
        F9.Carter.reflLength_le_length cs l (fun j hj => hr j (List.mem_cons_of_mem t hj)) rfl
      change t*l.prod = q at he
      have htq : t⁻¹*q=l.prod := by rw [← he, inv_mul_cancel_left]
      have htri : ℓ q ≤ ℓ t + ℓ l.prod := he ▸ length_mul_le (cs := cs) t l.prod
      change l.length+1 = ℓ q at hl
      refine ⟨t,ht,?_⟩
      change ℓ t + ℓ (t⁻¹*q) = ℓ q
      rw [htq]
      have := reflection_length_one t ht
      omega
  induction l generalizing q with
  | nil =>
    have hq : q = 1 := by
      by_contra hne
      obtain ⟨t, ht, hb⟩ := hasAtom q hne
      simpa using hc t ht hb
    subst q
    exact ⟨∅,by simp,by simp [pick],(F9.Carter.reflLength_one cs).symm⟩
  | cons k l ih =>
    have hk := (List.nodup_cons.mp hn).1
    let t := rev.get k
    have ht := revRefl k
    by_cases hb : PRINTBR.absOrd cs t q
    · let r := t⁻¹*q
      have hrq : PRINTBR.absOrd cs r q := (complement_below_iff _ _).mpr hb
      have hl : ℓ t + ℓ r = ℓ q := hb
      have htr : t*r=q := mul_inv_cancel_left _ _
      have hnr : ¬PRINTBR.absOrd cs t r := by
        change ¬ ℓ t + ℓ (t⁻¹*r) = ℓ r
        rw [show t⁻¹ = t from ht.inv, htr]
        have hh := reflection_length_one t ht
        omega
      obtain ⟨f,hf,he,hd⟩ := ih (List.nodup_cons.mp hn).2 r (by
        intro s hs hsr
        obtain ⟨j,hj,hjt⟩ := hc s hs (absOrd_trans hsr hrq)
        exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => hnr (by simpa only [← hjt, h] using hsr)),hjt⟩)
      have hkf : k ∉ f := fun h => hk (List.mem_toFinset.mp (hf h))
      refine ⟨insert k f, by simpa only [List.toFinset_cons] using Finset.insert_subset_insert k hf, ?_, ?_⟩
      · have hfilter : l.filter (fun j => decide (j ∈ insert k f)) = l.filter (fun j => decide (j ∈ f)) := by
          apply List.filter_congr
          intro j hj
          simp [show j ≠ k from fun h => hk (h ▸ hj)]
        simpa only [pick, List.filter_cons, Finset.mem_insert_self, decide_true, ite_true, hfilter,
          List.map_cons, List.prod_cons] using (congrArg (t * ·) he).trans htr
      · rw [Finset.card_insert_of_notMem hkf, hd, ← hl, reflection_length_one t ht, Nat.add_comm]
    · obtain ⟨f,hf,he,hd⟩ := ih (List.nodup_cons.mp hn).2 q (by
        intro s hs hsq
        obtain ⟨j,hj,hjt⟩ := hc s hs hsq
        exact ⟨j,(List.mem_cons.mp hj).resolve_left (fun h => hb (by simpa only [← hjt, h] using hsq)),hjt⟩)
      have hkf : k ∉ f := fun h => hk (List.mem_toFinset.mp (hf h))
      exact ⟨f, by simpa only [List.toFinset_cons] using hf.trans (Finset.subset_insert k _),
        by simpa [pick, hkf] using he, hd⟩

private theorem peel (rev : List W) (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (i : Fin rev.length) (l : List (Fin rev.length)) (hd : ℓ (positionProd rev (i :: l)) = (i :: l).length) :
    ℓ (positionProd rev l) = l.length ∧ PRINTBR.absOrd cs (rev.get i) (positionProd rev (i :: l)) ∧
      PRINTBR.absOrd cs (positionProd rev l) (positionProd rev (i :: l)) := by
  have hlim : ℓ (positionProd rev l) ≤ (l.map rev.get).length :=
    F9.Carter.reflLength_le_length cs (l.map rev.get) (fun t ht => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
      exact revRefl k) rfl
  rw [List.length_map] at hlim
  have ht := reflection_length_one (rev.get i) (revRefl i)
  have hh := length_mul_le (cs := cs) (rev.get i) (positionProd rev l)
  change ℓ (rev.get i * positionProd rev l) ≤ ℓ (rev.get i) + ℓ (positionProd rev l) at hh
  change ℓ (rev.get i * positionProd rev l) = l.length + 1 at hd
  have hcan : (rev.get i)⁻¹ * positionProd rev (i::l) = positionProd rev l := inv_mul_cancel_left _ _
  have he : PRINTBR.absOrd cs (rev.get i) (positionProd rev (i::l)) := by
    change ℓ (rev.get i) + ℓ _ = ℓ (rev.get i * positionProd rev l)
    rw [hcan]; omega
  exact ⟨by omega, he, hcan ▸ (complement_below_iff _ _).mpr he⟩

/-- A larger position cannot supply a reflection below the product of a strictly
decreasing reduced list in the interval below `γ`. -/
private theorem exclude_larger (rev : List W) (γ : W)
    (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (coords : HasRootCoordinates cs rev γ) :
    ∀ (l : List (Fin rev.length)), l.Pairwise (· > ·) → ℓ (positionProd rev l) = l.length →
      PRINTBR.absOrd cs (positionProd rev l) γ →
      ∀ k, (∀ j ∈ l, j < k) → ¬ PRINTBR.absOrd cs (rev.get k) (positionProd rev l) := by
  classical
  let mov := PRINTBR.movSp cs
  have dimMov (t : W) : Module.finrank ℝ (mov t) = ℓ t := (F9.carter_reflLength cs t).symm
  have movMono {a b : W} (hb : PRINTBR.absOrd cs a b) : mov a ≤ mov b := by
    let q := a⁻¹*b
    have he : a*q=b := mul_inv_cancel_left _ _
    have hs : mov b ≤ mov a ⊔ mov q := he ▸ HXPRINTBR.mov_mul cs a q
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (mov a) (mov q)
    rw [dimMov, dimMov] at hd
    have hh : ℓ a + ℓ q = ℓ b := hb
    have hh' : mov b = mov a ⊔ mov q := Submodule.eq_of_le_of_finrank_le hs (by rw [dimMov]; omega)
    rw [hh']
    exact le_sup_left
  have leftShift {a b g : W} (ha : PRINTBR.absOrd cs a b) (hb : PRINTBR.absOrd cs b g) :
      PRINTBR.absOrd cs (a⁻¹*b) (a⁻¹*g) := by
    have hg := absOrd_trans ha hb
    unfold PRINTBR.absOrd at *
    rw [show (a⁻¹*b)⁻¹*(a⁻¹*g) = b⁻¹*g by group]
    omega
  have atomOfMem (l : List (Fin rev.length)) (hd : ℓ (positionProd rev l) = l.length) (i) (hi : i ∈ l) :
      PRINTBR.absOrd cs (rev.get i) (positionProd rev l) := by
    induction l with
    | nil => simp at hi
    | cons j l ih =>
      have hh := peel rev revRefl j l hd
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hh.2.1
      · exact absOrd_trans (ih hh.1 hi) hh.2.2
  have later (l : List (Fin rev.length)) (hd : ℓ (positionProd rev l) = l.length) (hb : PRINTBR.absOrd cs (positionProd rev l) γ) :
      l.Pairwise (fun i j => PRINTBR.absOrd cs (rev.get j) ((rev.get i)⁻¹*γ)) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hh := peel rev revRefl i l hd
      have htail : PRINTBR.absOrd cs (positionProd rev l) ((rev.get i)⁻¹*γ) := by
        simpa only [positionProd, List.map_cons, List.prod_cons, inv_mul_cancel_left] using leftShift hh.2.1 hb
      exact List.pairwise_cons.mpr ⟨fun j hj => absOrd_trans (atomOfMem l hh.1 j hj) htail,
        ih hh.1 (absOrd_trans hh.2.2 hb)⟩
  obtain ⟨β, F, hr, hdiag, htri, hfix⟩ := coords
  have rootMem (i) : β i ∈ mov (rev.get i) := by
    have hsub := HXPRINTBR.root_mov cs (hr i).2
    have hne : β i ≠ 0 := F9.Glue.root_ne_zero cs (hr i).1.1
    have he : mov (rev.get i) = Submodule.span ℝ {β i} := Submodule.eq_of_le_of_finrank_le hsub (by
      rw [dimMov, reflection_length_one _ (revRefl i), finrank_span_singleton hne])
    rw [he]
    exact Submodule.subset_span (Set.mem_singleton _)
  have spanOf (l : List (Fin rev.length)) :
      mov (positionProd rev l) ≤ Submodule.span ℝ (β '' {j | j ∈ l}) := by
    induction l with
    | nil => simp [positionProd, mov, HXPRINTBR.mov_one]
    | cons i l ih =>
      apply (HXPRINTBR.mov_mul cs (rev.get i) (positionProd rev l)).trans
      apply sup_le
      · apply (HXPRINTBR.root_mov cs (hr i).2).trans
        apply Submodule.span_mono
        rintro z rfl
        exact ⟨i,List.mem_cons_self,rfl⟩
      · exact ih.trans (Submodule.span_mono (Set.image_mono (fun _ hj => List.mem_cons_of_mem i hj)))
  intro l hl hd hb k hk ha
  have hspan := spanOf l (movMono ha (rootMem k))
  have he : β '' {j | j ∈ l} = Set.range (fun a : Fin l.length => β (l.get a)) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨_,l.get_mem j,rfl⟩
  rw [he] at hspan
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  have hpairs := later l hd hb
  have hn (j : Fin l.length) : c j ≤ 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      by_contra! hcpos
      have heval := congrArg (F (l.get j)) hc
      simp only [map_sum, map_smul, smul_eq_mul] at heval
      have hle := htri (l.get j) k (hk _ (l.get_mem j))
      rw [← heval] at hle
      have hterm : ∀ a ∈ Finset.univ, a ≠ j → 0 ≤ c a * F (l.get j) (β (l.get a)) := by
        intro a _ hne
        rcases lt_or_gt_of_ne hne with ha | ha
        · exact mul_nonneg_of_nonpos_of_nonpos (ih a ha) (htri _ _ (hl.rel_get_of_lt ha))
        · rw [hfix _ _ (movMono (hpairs.rel_get_of_lt ha) (rootMem _)), mul_zero]
      have hsingle := Finset.single_le_sum (s := Finset.univ) (a := j)
        (f := fun a => c a * F (l.get j) (β (l.get a))) (fun a ha => by
          by_cases hj : a = j
          · subst a
            simpa [hdiag] using hcpos.le
          · exact hterm a ha hj) (Finset.mem_univ j)
      rw [hdiag, mul_one] at hsingle
      exact hcpos.not_ge (hsingle.trans hle)
  have hzero : β k = 0 := by
    ext b
    have h := congrArg (Finsupp.lapply (R := ℝ) (M := ℝ) b) hc
    simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul] at h
    have hn' : ∑ j, c j * β (l.get j) b ≤ 0 := Finset.sum_nonpos
      (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn j) ((hr (l.get j)).1.2 b))
    exact le_antisymm (h ▸ hn') ((hr k).1.2 b)
  exact (F9.Glue.root_ne_zero cs (hr k).1.1) hzero

private theorem decreasing_unique (rev : List W) (γ : W)
    (revRefl : ∀ k : Fin rev.length, cs.IsReflection (rev.get k))
    (coords : HasRootCoordinates cs rev γ)
    (l r : List (Fin rev.length)) (hl : l.Pairwise (· > ·)) (hr : r.Pairwise (· > ·))
    (hd : ℓ (positionProd rev l) = l.length) (he : positionProd rev r = positionProd rev l)
    (hc : ℓ (positionProd rev r) = r.length)
    (hb : PRINTBR.absOrd cs (positionProd rev l) γ) : r = l := by
  have exclude := exclude_larger rev γ revRefl coords
  induction l generalizing r with
  | nil =>
    apply List.length_eq_zero_iff.mp
    rw [← hc, he, hd]; rfl
  | cons i l ih =>
    cases r with
    | nil => rw [he, hd] at hc; simp at hc
    | cons j r =>
      obtain ⟨hli, hl'⟩ := List.pairwise_cons.mp hl
      obtain ⟨hrj, hr'⟩ := List.pairwise_cons.mp hr
      have hleft := peel rev revRefl i l hd
      have hright := peel rev revRefl j r hc
      have hji : j=i := by
        rcases lt_trichotomy j i with hji | hji | hij
        · exact False.elim (exclude (j::r) hr hc (he.symm ▸ hb) i
            (fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hji) (fun hk => (hrj k hk).trans hji))
            (he.symm ▸ hleft.2.1))
        · exact hji
        · exact False.elim (exclude (i::l) hl hd hb j
            (fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hij) (fun hk => (hli k hk).trans hij))
            (he ▸ hright.2.1))
      subst j
      have ht : positionProd rev r = positionProd rev l :=
        mul_left_cancel (show rev.get i * positionProd rev r = rev.get i * positionProd rev l from he)
      exact congrArg (i :: ·) (ih r hl' hr' hleft.1 ht hright.1 (absOrd_trans hleft.2.2 hb))

private theorem unique_in_period (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    let L := (blockPeriod χ).reverse
    ∀ p : P2L2.NCt χ, ∃! f : Finset (Fin L.length),
      (((List.finRange L.length).filter (fun k => decide (k ∈ f))).map L.get).prod = p.1 ∧
        f.card = PRINTBR.reflLen cs p.1 := by
  classical
  let rev := (blockPeriod χ).reverse
  let keys := List.finRange rev.length
  let γ := (PRINTBR.coxC χ)⁻¹
  change ∀ p : P2L2.NCt χ, ∃! f : Finset (Fin rev.length),
    pick rev.get keys f = p.1 ∧ f.card = PRINTBR.reflLen cs p.1
  have revRefl (k : Fin rev.length) : cs.IsReflection (rev.get k) :=
    (period_reflections χ hirr _).mp (rev.get_mem k)
  have unique := decreasing_unique rev γ revRefl (period_coordinates χ hirr)
  intro p
  obtain ⟨f, _, hf, hd⟩ := greedy_subword rev revRefl keys (List.nodup_finRange _) p.1 (fun t ht _ => by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp ((period_reflections χ hirr t).mpr ht)
    exact ⟨k, List.mem_finRange _, hk⟩)
  refine ⟨f, ⟨hf, hd⟩, ?_⟩
  rintro z ⟨hz, hzc⟩
  let inds (s : Finset (Fin rev.length)) := (keys.filter (fun k => decide (k ∈ s))).reverse
  have indsSet (s) : (inds s).toFinset = s := by ext k; simp [inds, keys]
  have indsOrd (s) : (inds s).Pairwise (· > ·) := List.pairwise_reverse.mpr
    ((List.sortedLT_finRange rev.length).pairwise.filter _)
  have indsLen (s) : (inds s).length = s.card := by
    have hnd : (inds s).Nodup := List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
    rw [← List.toFinset_card_of_nodup hnd, indsSet]
  have indsPr (s) : positionProd rev (inds s) = (pick rev.get keys s)⁻¹ := by
    unfold positionProd inds pick
    rw [List.map_reverse, List.prod_reverse_noncomm, List.map_map]
    congr 2
    apply List.map_congr_left
    exact fun k _ => (revRefl k).inv
  have habs : PRINTBR.absOrd cs p.1⁻¹ γ := by
    have h := p.property
    unfold PRINTBR.absOrd at h ⊢
    rw [HXPRINTBR.reflLen_inv, inv_inv]
    change _ + PRINTBR.reflLen cs (p.1 * (PRINTBR.coxC χ)⁻¹) = _
    rw [length_swap (cs := cs) p.1 (PRINTBR.coxC χ)⁻¹, ← HXPRINTBR.reflLen_inv cs ((PRINTBR.coxC χ)⁻¹ * p.1),
      mul_inv_rev, inv_inv, HXPRINTBR.reflLen_inv cs (PRINTBR.coxC χ)]
    exact h
  have he : inds z = inds f := unique _ _ (indsOrd f) (indsOrd z)
    (by rw [indsPr, hf, indsLen, hd]; exact HXPRINTBR.reflLen_inv cs _)
    (by rw [indsPr, indsPr, hz, hf])
    (by rw [indsPr, hz, indsLen, hzc]; exact HXPRINTBR.reflLen_inv cs _)
    (by rwa [indsPr, hf])
  exact (indsSet z).symm.trans ((congrArg List.toFinset he).trans (indsSet f))

open Classical in
theorem falling_zeta (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
    let H (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun u v =>
      if v.val=u.val*t ∧ PRINTBR.reflLen cs v.val=PRINTBR.reflLen cs u.val+1 then 1 else 0
    P2L2.zeta1 χ = (p.reverse.map (fun t => 1+H t)).prod := by
  exact matrix_of_unique_subwords χ (blockPeriod χ).reverse
    (fun t ht => (period_reflections χ hirr t).mp ht) (unique_in_period χ hirr)

open Classical in
theorem falling_entry (χ : F16.Bicolouring cs) (hirr : F26.IsIrreducible M) :
    let p := (List.range (P2L2.hC χ)).flatMap (fun j => P2L2.blk χ (j+1))
    let H (t : W) : Matrix (P2L2.NCt χ) (P2L2.NCt χ) ℤ := fun u v =>
      if v.val=u.val*t ∧ PRINTBR.reflLen cs v.val=PRINTBR.reflLen cs u.val+1 then 1 else 0
    ∀ e v : P2L2.NCt χ, e.val=1 → ((p.reverse.map (fun t => 1+H t)).prod) e v=1 := by
  dsimp only
  intro e v he
  calc
    _ = P2L2.zeta1 χ e v := congrFun (congrFun (falling_zeta χ hirr).symm e) v
    _ = 1 := by
      apply if_pos
      simp [PRINTBR.absOrd,he,PRINTBR.reflLen,F9.Carter.reflLength_one]

end HXP2T1Aux

namespace HXP2T1Aux

section ParameterBounds

open Classical Polynomial

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)

private theorem bounded_zeta_count {I : Type} [Fintype I] [DecidableEq I]
    (v : I → W) (inj : Function.Injective v) (A : Matrix I I ℤ)
    (hA : ∀ i j, A i j=if PRINTBR.absOrd cs (v i) (v j) then 1 else 0) (keep : I → I → Prop) (d : ℕ)
    (bound : ∀ i j, keep i j → PRINTBR.reflLen cs (v j) ≤ PRINTBR.reflLen cs (v i)+d) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ d ∧ ∀ m : ℕ, p.eval (m : ℚ) =
      ((∑ i, ∑ j, if keep i j then (A^m) i j else 0 : ℤ) : ℚ) := by
  classical
  let N := A-1
  let T (i j : I) (s : ℕ) := descPochhammer ℚ s * C ((((N^s) i j : ℤ) : ℚ)/(s.factorial : ℚ))
  let P (i j : I) := ∑ s ∈ Finset.range (d+1),T i j s
  have deg (i j : I) : (P i j).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    intro s hs
    have le := Finset.mem_range.mp hs
    dsimp only [T]
    apply le_trans natDegree_mul_le
    rw [descPochhammer_natDegree,natDegree_C,add_zero]
    omega
  have expand (m : ℕ) : A^m=∑ s ∈ Finset.range (m+1),m.choose s • N^s := by
    have eq := (Commute.one_right N).add_pow m
    rw [show N+1=A from sub_add_cancel _ _] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j _
    simp only [one_pow,mul_one,nsmul_eq_mul]
    exact (Nat.cast_commute (m.choose j) (N^j)).eq.symm
  have eval (i j : I) (good : keep i j) (m : ℕ) : (P i j).eval (m : ℚ) = ((A^m) i j : ℤ) := by
    let term (s : ℕ) : ℚ := (m.choose s : ℚ) * (((N^s) i j : ℤ) : ℚ)
    have value (s : ℕ) : (T i j s).eval (m : ℚ)=term s := by
      dsimp only [term,T]
      rw [eval_mul,eval_C,Nat.cast_choose_eq_descPochhammer_div]
      ring
    have trunc : (∑ s ∈ Finset.range (d+1),term s)=∑ s ∈ Finset.range (m+1),term s := by
      rcases le_total d m with small | large
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro s _ hs
        have rg := bound i j good
        have hi : d<s := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hs
        have van : (N^s) i j=0 := strict_power_support cs v inj A hA s i j (by omega)
        simp [term,van]
      · symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro s _ hs
        have hi : m<s := by simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hs
        simp [term,Nat.choose_eq_zero_of_lt hi]
    dsimp only [P]
    rw [eval_finsetSum]
    simp_rw [value]
    rw [trunc,expand,Matrix.sum_apply,Int.cast_sum]
    exact Finset.sum_congr rfl (fun s _ => by simp [Matrix.smul_apply,term])
  refine ⟨∑ i, ∑ j, if keep i j then P i j else 0,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    apply natDegree_sum_le_of_forall_le
    intro j _
    split_ifs
    · exact deg i j
    · simp
  · intro m
    simp only [eval_finsetSum,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : keep i j <;> simp [h,eval i j]

set_option quotPrecheck false in
local notation "Kpar" => (fun (X : Submodule ℝ (B →₀ ℝ)) (U : Finset B) (a : ℕ) =>
  ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
    if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=P2L3.gU χ U then (P2L3.zetaU χ U^a) u v else 0)

theorem parabolic_zeta_degree (X : Submodule ℝ (B →₀ ℝ)) (U : Finset B) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ Module.finrank ℝ X-U.card ∧
      ∀ a : ℕ, p.eval (a : ℚ)=((Kpar X U a : ℤ) : ℚ) := by
  obtain ⟨p,hp,ep⟩ := bounded_zeta_count cs (fun u : P2L3.NCU χ U => u.val) Subtype.val_injective (P2L3.zetaU χ U)
    (fun _ _ => rfl) (fun u v => P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val=P2L3.gU χ U)
    (Module.finrank ℝ X-U.card) (by
      intro u v ⟨ht,he⟩
      have cu : PRINTBR.reflLen cs u.val+Module.finrank ℝ (PRINTBR.fixSp cs u.val)=Fintype.card B :=
        F9.carter_reflLength_add_finrank_ker cs u.val
      rw [sameType_finrank cs ht] at cu
      have cv := deleted_length cs χ U
      change PRINTBR.reflLen cs v.val ≤ _
      rw [he]; omega)
  refine ⟨p,hp,fun a => ?_⟩
  rw [ep]
  congr!

private theorem characteristic_degree (μ : Submodule ℝ (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) → ℤ)
    (X : Submodule ℝ (B →₀ ℝ)) :
    ∃ p : Polynomial ℚ, p.natDegree ≤ Module.finrank ℝ X ∧ ∀ t : ℤ, p.eval (t : ℚ)=P2T1.chiX cs μ X t := by
  classical
  have fin : {Y | P2T1.IsFlat cs Y ∧ Y ≤ X}.Finite := by
    apply (Set.finite_range (fun A : Finset W => ⨅ t ∈ A, PRINTBR.fixSp cs t)).subset
    intro Y hY
    obtain ⟨A,_,eq⟩ := hY.1
    exact ⟨A,eq.symm⟩
  refine ⟨∑ Y ∈ fin.toFinset, C ((μ X Y : ℤ) : ℚ) * Polynomial.X ^ Module.finrank ℝ Y,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro Y hY
    apply le_trans natDegree_mul_le
    rw [natDegree_C,natDegree_X_pow,zero_add]
    exact Submodule.finrank_mono (fin.mem_toFinset.mp hY).2
  · intro t
    have eq : P2T1.chiX cs μ X t = ∑ Y ∈ fin.toFinset, μ X Y*t^Module.finrank ℝ Y := by
      apply finsum_cond_eq_sum_of_cond_iff
      intro _ _
      exact fin.mem_toFinset.symm
    simp [eq,eval_finsetSum]

private theorem translation_degree {k : ℕ} (hk : 1 ≤ k) {p : Polynomial ℚ} (hp : p.natDegree ≤ k) (r s : ℚ) :
    ((p.comp (Polynomial.X+C r))-(p.comp (Polynomial.X+C s))).natDegree < k := by
  change (taylor r p - taylor s p).natDegree < k
  by_cases h : taylor r p - taylor s p=0
  · simpa only [h,natDegree_zero] using (show 0 < k by omega)
  have pn : p ≠ 0 := by rintro rfl; simp at h
  have eq : (taylor r p).degree=(taylor s p).degree := by simp
  have lt := degree_sub_lt_left eq (by simpa using pn) (by simp)
  rw [degree_eq_natDegree h,degree_taylor,degree_eq_natDegree pn] at lt
  exact lt_of_lt_of_le (WithBot.coe_lt_coe.mp lt) hp

private theorem zero_of_consecutive_evals {f : ℕ → ℤ} {p : Polynomial ℚ} {k : ℕ}
    (deg : p.natDegree < k) (eval : ∀ i : ℕ, p.eval (i : ℚ)=(f i : ℤ))
    (start : ℕ) (values : ∀ i < k, f (start+i)=0) : ∀ a, f a=0 := by
  let point (i : Fin k) : ℚ := ((start+i.val : ℕ) : ℚ)
  have inj : Function.Injective point := by
    intro i j eq
    change ((start+i.val : ℕ) : ℚ)=((start+j.val : ℕ) : ℚ) at eq
    have nat : start+i.val=start+j.val := by exact_mod_cast eq
    exact Fin.ext (Nat.add_left_cancel nat)
  have z : p=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero p inj
    (fun i => by dsimp only [point]; rw [eval,values i i.isLt,Int.cast_zero]) (by simpa using deg)
  intro a
  have ev := eval a
  rw [z,Polynomial.eval_zero] at ev
  exact_mod_cast ev.symm

private theorem affine_degree (p : Polynomial ℚ) (h z : ℚ) :
    (p.comp (Polynomial.X*C h+C z)).natDegree ≤ p.natDegree := by
  apply le_trans natDegree_comp_le
  have affine : (Polynomial.X*C h+C z : Polynomial ℚ).natDegree ≤ 1 := by
    rw [natDegree_add_C]
    simpa using (natDegree_mul_le (p := (Polynomial.X : Polynomial ℚ)) (q := C h))
  simpa using Nat.mul_le_mul_left p.natDegree affine

open Classical in
theorem geometry_at_finite_parameters {μ} (hμ : P2T1.IsMobius cs μ)
    {X : Submodule ℝ (B →₀ ℝ)} (hX : P2T1.IsFlat cs X) (hd : 2 ≤ Module.finrank ℝ X) :
    let k := Module.finrank ℝ X
    let h : ℤ := P2L2.hC χ
    let N := P2T1.cardN cs X
    let w := P2T1.cardWX cs X
    let C := P2T1.chiX cs μ X
    let D (a : ℕ) := P2T1.Kpos cs χ X a*N-C ((a : ℤ)*h+1)*w
    let L (a : ℕ) := (∑ U ∈ Finset.univ.erase (∅ : Finset B),P2L3.sU k U*Kpar X U a)*N
    let R (a : ℕ) := (-1)^k*(C ((a : ℤ)*h-1)-C ((a : ℤ)*h+1))*w
    ((∀ a : ℕ, 1 ≤ a → a < k → D (a+1)=D a+D 1) → ∀ a : ℕ, 1 ≤ a → D (a+1)=D a+D 1) ∧
      ((∀ a : ℕ, 1 ≤ a → a ≤ k → L a=R a) → ∀ a : ℕ, 1 ≤ a → L a=R a) := by
  classical
  let k := Module.finrank ℝ X
  let h : ℤ := P2L2.hC χ
  let N := P2T1.cardN cs X
  let w := P2T1.cardWX cs X
  let Cx := P2T1.chiX cs μ X
  let D (a : ℕ) := P2T1.Kpos cs χ X a*N-Cx ((a : ℤ)*h+1)*w
  let A := (Finset.univ : Finset (Finset B)).erase ∅
  let L (a : ℕ) := (∑ U ∈ A,P2L3.sU k U*Kpar X U a)*N
  let R (a : ℕ) := (-1)^k*(Cx ((a : ℤ)*h-1)-Cx ((a : ℤ)*h+1))*w
  change ((∀ a : ℕ, 1 ≤ a → a<k → D (a+1)=D a+D 1) → _) ∧
    ((∀ a : ℕ, 1 ≤ a → a≤k → L a=R a) → _)
  change 2 ≤ k at hd
  obtain ⟨Q,degQ,qval⟩ := characteristic_degree cs μ X
  choose P degP pval using parabolic_zeta_degree cs χ X
  have scale (p : Polynomial ℚ) (z : ℚ) : (p*C z).natDegree ≤ p.natDegree := by
    simpa using (natDegree_mul_le (p := p) (q := C z))
  have qplus (a : ℕ) : Q.eval ((a : ℚ)*(h : ℚ)+1)=(Cx ((a : ℤ)*h+1) : ℤ) := by
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] using qval ((a : ℤ)*h+1)
  have qminus (a : ℕ) : Q.eval ((a : ℚ)*(h : ℚ)-1)=(Cx ((a : ℤ)*h-1) : ℤ) := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one] using qval ((a : ℤ)*h-1)
  constructor
  · intro samples
    have v0 (a : ℕ) : (P ∅).eval (a : ℚ)=(P2T1.Kpos cs χ X a : ℤ) :=
      (pval ∅ a).trans (congrArg (fun z : ℤ => (z : ℚ)) (parabolic_empty_count cs χ X a))
    let dp := P ∅*C (N : ℚ)-(Q.comp (Polynomial.X*C (h : ℚ)+C 1))*C (w : ℚ)
    have deg : dp.natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le
      ((scale _ _).trans (by simpa [k] using degP ∅))
      ((scale _ _).trans ((affine_degree Q _ _).trans degQ)))
    have ed (a : ℕ) : dp.eval (a : ℚ)=(D a : ℤ) := by
      simp only [dp,D,eval_sub,eval_mul,eval_comp,eval_add,eval_X,eval_C,v0,qplus,
        Int.cast_sub,Int.cast_mul]
    have nzX : X ≠ ⊥ := by rintro rfl; simp [k] at hd
    have botK : P2T1.Kpos cs χ X 0=0 := by
      let c : P2L2.NCt χ := ⟨PRINTBR.coxC χ,absOrd_self cs _⟩
      rw [Kpos_column cs χ X 0 c rfl]
      apply Finset.sum_eq_zero
      intro u _
      by_cases eq : u=c
      · subst u
        apply if_neg
        intro ht
        have dim := sameType_finrank cs ht
        change Module.finrank ℝ (PRINTBR.fixSp cs (PRINTBR.coxC χ))=k at dim
        rw [HXPRINTBR.fix_c_bot cs χ,finrank_bot] at dim
        omega
      · split_ifs <;> simp [eq]
    have d0 : D 0=0 := by simp [D,botK,Cx,chiX_one cs χ hμ hX nzX]
    let E := (dp.comp (Polynomial.X+C 1) - dp) - C ((D 1 : ℤ) : ℚ)
    have drop : (dp.comp (Polynomial.X+C 1) - dp).natDegree < k := by
      simpa only [C_0,add_zero,comp_X] using translation_degree (by omega : 1 ≤ k) deg 1 0
    have degE : E.natDegree < k := lt_of_le_of_lt (natDegree_sub_le _ _) <| max_lt drop (by simp; omega)
    let f (a : ℕ) := D (a+1)-D a-D 1
    have ee (a : ℕ) : E.eval (a : ℚ)=(f a : ℤ) := by
      dsimp only [E,f]
      rw [eval_sub,eval_sub,eval_comp,eval_add,eval_X,eval_C,eval_C,
        ← Nat.cast_succ,ed,ed]
      simp only [Int.cast_sub]
    have van := zero_of_consecutive_evals degE ee 0 (by
      intro i hi
      rw [Nat.zero_add]
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · simp [f,d0]
      · dsimp only [f]; rw [samples i pos hi]; ring)
    intro a _
    have va := van a
    change D (a+1)-D a-D 1=0 at va
    change D (a+1)=D a+D 1
    omega
  · intro samples
    let S := (∑ U ∈ A,P U*C ((P2L3.sU k U : ℤ) : ℚ))*C (N : ℚ)
    have ds : S.natDegree < k := by
      apply lt_of_le_of_lt (scale _ _)
      apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k-1) ?_) (by omega)
      intro U hu
      have ne : U ≠ ∅ := (Finset.mem_erase.mp hu).1
      have un : 0<U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
      have d : (P U).natDegree ≤ k-U.card := degP U
      exact (scale _ _).trans (by omega)
    have es (a : ℕ) : S.eval (a : ℚ)=(L a : ℤ) := by
      dsimp only [S,L]
      rw [eval_mul,eval_C,eval_finsetSum,Int.cast_mul,Int.cast_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro U _
      rw [eval_mul,eval_C,pval,Int.cast_mul,mul_comm]
    let b := Q.comp (Polynomial.X+C (-1)) - Q.comp (Polynomial.X+C 1)
    let T := (b.comp (Polynomial.X*C (h : ℚ)))*C ((((-1 : ℤ)^k*w : ℤ) : ℚ))
    have db : b.natDegree < k := translation_degree (by omega : 1 ≤ k) degQ _ _
    have dt : T.natDegree < k := by
      apply lt_of_le_of_lt (scale _ _)
      have da := affine_degree b (h : ℚ) 0
      exact lt_of_le_of_lt (by simpa only [C_0,add_zero] using da) db
    have et (a : ℕ) : T.eval (a : ℚ)=(R a : ℤ) := by
      dsimp only [T,b,R]
      simp only [eval_mul,eval_comp,eval_sub,eval_add,eval_C,eval_X,← sub_eq_add_neg,qminus,qplus,
        Int.cast_mul,Int.cast_sub]
      ring
    have ge : (S-T).natDegree < k := lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ds dt)
    have eg (a : ℕ) : (S-T).eval (a : ℚ)=((L a-R a : ℤ) : ℚ) := by rw [eval_sub,es,et,Int.cast_sub]
    have van := zero_of_consecutive_evals ge eg 1 (by
      intro i hi
      exact sub_eq_zero.mpr (samples _ (by omega) (by omega)))
    intro a _
    exact sub_eq_zero.mp (van a)

end ParameterBounds

end HXP2T1Aux

open Classical in
theorem HXP2T1Aux.theorem1_of_chainSplit_and_properParabolicSum
    (ChainSplit : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let D (a : ℕ) := P2T1.Kpos cs χ X a * P2T1.cardN cs X -
        P2T1.chiX cs μ X ((a : ℤ) * P2L2.hC χ + 1) * P2T1.cardWX cs X
      ∀ a : ℕ, 1 ≤ a → a < Module.finrank ℝ X → D (a+1) = D a + D 1)
    (ProperParabolicSum : ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs),
      F26.IsIrreducible M → 3 ≤ Fintype.card B →
      ∀ μ, P2T1.IsMobius cs μ → ∀ X, P2T1.IsFlat cs X → 2 ≤ Module.finrank ℝ X →
      (∀ (B' W' : Type) [Fintype B'] [DecidableEq B'] [Group W'] [Fintype W'] [DecidableEq W']
        (M' : CoxeterMatrix B') (cs' : CoxeterSystem M' W') (χ' : F16.Bicolouring cs'),
        F26.IsIrreducible M' → ∀ μ', P2T1.IsMobius cs' μ' → ∀ Y, P2T1.IsFlat cs' Y →
        (Fintype.card B' < Fintype.card B ∨
          Fintype.card B' = Fintype.card B ∧ Module.finrank ℝ Y < Module.finrank ℝ X) →
        ∀ a : ℕ, 1 ≤ a → P2T1.Kpos cs' χ' Y a * P2T1.cardN cs' Y =
          P2T1.chiX cs' μ' Y ((a : ℤ) * P2L2.hC χ' + 1) * P2T1.cardWX cs' Y) →
      let k := Module.finrank ℝ X
      let h : ℤ := P2L2.hC χ
      let K (U : Finset B) (a : ℕ) := ∑ u : P2L3.NCU χ U, ∑ v : P2L3.NCU χ U,
        if P2L2.SameType cs X (PRINTBR.fixSp cs u.val) ∧ v.val = P2L3.gU χ U
          then (P2L3.zetaU χ U ^ a) u v else 0
      ∀ a : ℕ, 1 ≤ a → a ≤ k →
        (∑ U ∈ Finset.univ.erase (∅ : Finset B), P2L3.sU k U * K U a) * P2T1.cardN cs X =
          (-1)^k * (P2T1.chiX cs μ X ((a : ℤ)*h-1) - P2T1.chiX cs μ X ((a : ℤ)*h+1)) *
            P2T1.cardWX cs X) : P2T1.THM1 := by
  apply HXP2T1Aux.theorem1_of_higher_rank_identities
  · intro B W _ _ _ _ _ M cs χ hirr _
    dsimp only
    intro e v he _
    exact HXP2T1Aux.falling_entry χ hirr e v he
  · intro B W _ _ _ _ _ M cs χ hirr rank μ hμ X hX dim ih
    obtain ⟨split,proper⟩ := HXP2T1Aux.geometry_at_finite_parameters cs χ hμ hX dim
    exact ⟨split (ChainSplit B W M cs χ hirr rank μ hμ X hX dim ih),
      proper (ProperParabolicSum B W M cs χ hirr rank μ hμ X hX dim ih)⟩

end HXP2T1AAux

theorem P2T1A.unitProof_P2T1A : P2T1A.UNIT_P2T1A := by
  intro hPS
  apply HXP2T1AAux.HXP2T1Aux.theorem1_of_chainSplit_and_properParabolicSum
  · intro B W _ _ _ _ _ M cs χ hirr hr μ hμ X hX hk ih
    dsimp only
    intro a ha _
    exact HXP2T1AAux.P2CS.unitProof_P2CS B W M cs χ hirr hr μ hμ X hX hk ih a ha
  · intro B W _ _ _ _ _ M cs χ hirr hr μ hμ X hX hk ih
    dsimp only
    intro a ha _
    exact hPS B W M cs χ hirr hr μ hμ X hX hk ih a ha
