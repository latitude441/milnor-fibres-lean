/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.Folding
public import Library.MilnorTools.GoodFMono

@[expose] public section

/-!
# Remark 8.13: `F_4` in `E_6` and `H_4` in `E_8`

HAND PROOF

**Statement.** Proposition 8.12 also applies to `F_4` in `E_6` and to `H_4` in `E_8`.

**Proof.** Number the nodes of `E_n` from `1` such that `1, 3, 4, …, n` is a chain and `2` is joined to `4`.
For `E_6` take the blocks `{1, 6}, {3, 5}, {4}, {2}` and all `d_i = 1`. Then `M_{12} = M_{21} = 1`, `M_{23} = 2`, `M_{32} = 1`, `M_{34} = M_{43} = 1`, and the other `M_{JL}`, `J ≠ L`, are `0`. The products `M_{JL} M_{LJ}` are `1, 2, 1`, that is, `4cos²(π/3)`, `4cos²(π/4)`,
`4cos²(π/3)`.
For `E_8` let `θ = (1 + √5)/2`, so `θ² = θ + 1`. Take the blocks `{1, 8}, {3, 7}, {4, 6}, {2, 5}` and `d = θ` for `1, 3, 4, 5` and `d = 1` for `2, 6, 7, 8`. Then `M_{12} = M_{21} = M_{23} = M_{32} = 1` and `M_{34} = M_{43} = θ`, with the products `1, 1, θ² = 4cos²(π/5)`.
The nodes in one block are not joined. So the hypotheses of Proposition 8.12 hold. The order `n ≥ 2` of a product of two reflections is determined by `4cos²(π/n)`. So the group on `U` has the diagram `F_4` or `H_4`.
Nodes that are not joined below are images of nodes that are not joined. So a two-colouring of the small diagram induces one of the large diagram.

FIDELITY STATEMENT

**The Lean statement and the text.** `FoldsTo MI MJ π d` is the conclusion of Proposition 8.12 for the diagram `MI` with the blocks `π⁻¹(J)` and the numbers `d_i`, with the diagram `MJ` of the group on `U`:
for each root system in a Euclidean space with simple roots `a_i` of the type `MI` (all roots have the squared length `2`), the product of the commuting reflections of a block acts on `U` as a reflection, these reflections generate a finite irreducible reflection group
with the simple roots `g_J`, the products of two of them have the orders `MJ`, and the matrix of the inner products of the `g_J` is that of `MJ`. For all groups with these diagrams and each two-colouring `χ` of `MJ`, the induced colouring of `MI` exists, the two Coxeter numbers are
equal, the image of `Sig` of the small group is in `Sig` of the large group at each level `m ≥ 1`, and a `W`-invariant form of degree `mh + 2` that has a positive real part on the large set restricts to such a form for the small group.
* The nodes have the numbers `0, …, n - 1` in Lean. `F_4` is the matrix with the bonds `3, 4, 3`, and `H_4` the one with the bonds `3, 3, 5`.
* The other two sentences of the remark, "We do not know a form as in Theorem 8.1 for `E_6`, `E_7` or `E_8` at an odd level `m ≥ 3`" and "The proof of Theorem 7.1 does not need it", state no theorem.

READER VERDICTS

* `fold_exceptional` (Remark 8.13)
  AI reader verdict: SAME as the printed Remark 8.13: all conclusions of 8.12 for F_4 in E_6 and H_4 in E_8, for m >= 1 (printed m >= 2); the other two sentences of the remark make no claim. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MilnorFibres.FoldingExamples
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FOLDU SETCMP THMRED
open Z3Flat (Sig IsRl)
open scoped InnerProductSpace

/-- Proposition 8.12 applies to the diagram `MI` with the blocks `π` and the numbers `d`, and the group on `U` has the diagram `MJ`. -/
def FoldsTo {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (MI : CoxeterMatrix I) (MJ : CoxeterMatrix J) (π : I → J) (d : I → ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Φ : Set E) (a : I → E),
    IsRootSystem Φ → IsSimpleSystem Φ a → Irred (reflGroup Φ) → IsGram MI a →
    -- the products `r_J` act on `U` as the reflections in the `g_J`, and generate a finite irreducible reflection group with the diagram `MJ`
    (∀ (j : J) (x : foldSpace a π d),
      (coxElt a (blockList π j)) (x : E) = (FOLDU.refl (⟨blockVec a π d j, Submodule.subset_span ⟨j, rfl⟩⟩ : foldSpace a π d) x : E)) ∧
    IsRootSystem (foldRoots a π d) ∧ IsSimpleSystem (foldRoots a π d) (foldSimple a π d) ∧ Finite (reflGroup (foldRoots a π d)) ∧ Irred (reflGroup (foldRoots a π d)) ∧
    (∀ j l, j ≠ l → orderOf (FOLDU.refl (foldSimple a π d j) * FOLDU.refl (foldSimple a π d l)) = MJ j l) ∧ IsGram MJ (foldSimple a π d) ∧
    ∀ (W' : Type) [Group W'] [Finite W'] (cs' : CoxeterSystem MI W') (W : Type) [Group W] [Finite W] (cs : CoxeterSystem MJ W) (χ : Bicolouring cs),
      -- the induced colouring
      (∃ χ' : Bicolouring cs', ∀ i, χ'.colour i = χ.colour (π i)) ∧
      ∀ χ' : Bicolouring cs', (∀ i, χ'.colour i = χ.colour (π i)) →
        χ.order = χ'.order ∧
        ∀ m : ℕ, 1 ≤ m → ∀ R' R, IsRl cs' χ' m R' → IsRl cs χ m R →
          (∀ (x : J → ℂ) (y : I → ℂ), TC a y = incl (TC (foldSimple a π d) x) → x ∈ Sig cs χ m R → y ∈ Sig cs' χ' m R') ∧
          ∀ P : E × E → ℂ, IsForm ⊤ (m * χ'.order + 2) P → (∀ g ∈ reflGroup Φ, ∀ z : E × E, P (g z.1, g z.2) = P z) →
            (∀ y ∈ Sig cs' χ' m R', y ≠ 0 → 0 < (P (TC a y)).re) →
            IsForm ⊤ (m * χ.order + 2) (fun z : foldSpace a π d × foldSpace a π d => P (incl z)) ∧
            (∀ g ∈ reflGroup (foldRoots a π d), ∀ z : foldSpace a π d × foldSpace a π d, P (incl (g z.1, g z.2)) = P (incl z)) ∧
            ∀ x ∈ Sig cs χ m R, x ≠ 0 → 0 < (P (incl (TC (foldSimple a π d) x))).re

/-- the angle fixes the order -/
theorem order_unique {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (h : 4 * Real.cos (Real.pi / n) ^ 2 = 4 * Real.cos (Real.pi / k) ^ 2) : n = k := by
  have hp := Real.pi_pos
  have r : ∀ n : ℕ, 2 ≤ n → 0 < Real.pi / n ∧ Real.pi / n ≤ Real.pi / 2 := fun n hn => by
    have h0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, div_le_div_of_nonneg_left hp.le two_pos h0⟩
  obtain ⟨a1, a2⟩ := r n hn; obtain ⟨b1, b2⟩ := r k hk
  have c1 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, a2⟩
  have c2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith, b2⟩
  have h1 : Real.cos (Real.pi / n) = Real.cos (Real.pi / k) := (pow_left_inj₀ c1 c2 two_ne_zero).1 (by linarith)
  have h2 := Real.injOn_cos ⟨a1.le, by linarith⟩ ⟨b1.le, by linarith⟩ h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hn0 hk0] at h2
  exact_mod_cast (mul_left_cancel₀ hp.ne' h2).symm

/-- the inner products of the simple roots for the bonds 2 and 3 -/
def ent (n : ℕ) : ℝ := if n = 1 then 2 else if n = 3 then -1 else 0
theorem ent_eq {n : ℕ} (h : n = 1 ∨ n = 2 ∨ n = 3) : 2 * -Real.cos (Real.pi / n) = ent n := by
  rcases h with rfl | rfl | rfl <;> norm_num [ent, Real.cos_pi_div_three]

/-- a test of the hypotheses of Proposition 8.12 on the matrices -/
theorem folds {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] {MI : CoxeterMatrix I} {MJ : CoxeterMatrix J} {π : I → J} {d : I → ℝ} (N : J → J → ℝ)
    (hI : IsIrreducible MI) (hJ : IsIrreducible MJ) (h3 : ∀ i j, MI i j = 1 ∨ MI i j = 2 ∨ MI i j = 3) (hπ : Function.Surjective π) (hd : ∀ i, 0 < d i)
    (ho : ∀ i k, i ≠ k → π i = π k → MI i k = 2) (hb : ∀ L j, π j ≠ L → ∑ i, (if π i = L then -ent (MI i j) * d i else 0) = N L (π j) * d j)
    (hJ2 : ∀ j l, j ≠ l → 2 ≤ MJ j l) (hN : ∀ j l, j ≠ l → N j l * N l j = 4 * Real.cos (Real.pi / MJ j l) ^ 2) (hc : ∀ i j, MI i j ≤ 2 ∨ (3 ≤ MJ (π i) (π j))) : FoldsTo MI MJ π d := by
  intro E _ _ _ Φ a hΦ ha hIr hG
  have hin : ∀ i j, ⟪a i, a j⟫_ℝ = ent (MI i j) := fun i j => by
    rw [hG, F16.Glue.geometricForm_simpleRoot_simpleRoot, ent_eq (h3 i j)]
  obtain ⟨f1, -, ⟨f3, f4, f5⟩, -, f6, f7, f8⟩ := MilnorFibres.Folding.fold_new E I J Φ a π d N hΦ ha hIr hπ hd (fun i k hik h => by rw [hin, ho i k hik h]; norm_num [ent])
    (fun J' L hJL j hj => by
      subst hj
      rw [← hb L j hJL, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by rw [hin])
  have hord : ∀ j l, j ≠ l → orderOf (FOLDU.refl (foldSimple a π d j) * FOLDU.refl (foldSimple a π d l)) = MJ j l := fun j l hjl => by
    obtain ⟨g1, g2⟩ := f6 j l hjl
    exact order_unique g1 (hJ2 j l hjl) (g2.trans (hN j l hjl))
  haveI : Nonempty J := ⟨π (Classical.arbitrary I)⟩
  have hs := THMRED.span_top f3 f4 f7
  have hGJ : IsGram MJ (foldSimple a π d) := fun j l => by
    rw [F16.Glue.geometricForm_simpleRoot_simpleRoot]
    by_cases hjl : j = l
    · subst hjl
      rw [f3.norm _ (f4.mem j), MJ.diagonal]; norm_num
    · rw [(MilnorFibres.Folding.wall_angle f3 f4 hs.ge hjl).2, hord j l hjl]; ring
  refine ⟨f1, f3, f4, f5, f7, hord, hGJ, fun W' _ _ cs' W _ _ cs χ => ⟨⟨⟨fun i => χ.colour (π i), fun i j h => ?_⟩, fun i => rfl⟩, fun χ' hχ => f8 MI W' cs' hI hG MJ W cs hJ hGJ χ' χ hχ⟩⟩
  have h1 : MI i j ≤ 2 := (hc i j).resolve_right fun h4 => by
    have h5 := F16.Glue.orderOf_simple_mul_simple cs (π i) (π j)
    have h6 : (cs.simple (π i) * cs.simple (π j)) ^ 2 = 1 := by
      rw [(χ.comm _ _ h).mul_pow, pow_two, pow_two, cs.simple_mul_simple_self, cs.simple_mul_simple_self, one_mul]
    have h7 := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h6)
    rw [h5] at h7
    exact absurd h7 (by omega)
  by_cases hij : i = j
  · rw [hij]
  · have h2 : MI i j = 2 := by
      rcases h3 i j with h | h | h
      · exact absurd h (MI.off_diagonal i j hij)
      · exact h
      · omega
    have h5 : (cs'.simple i * cs'.simple j) ^ 2 = 1 := by have := cs'.simple_mul_simple_pow i j; rwa [h2] at this
    have e : (cs'.simple i * cs'.simple j)⁻¹ = cs'.simple i * cs'.simple j := by rw [inv_eq_iff_mul_eq_one, ← pow_two]; exact h5
    rw [mul_inv_rev, cs'.inv_simple, cs'.inv_simple] at e
    exact e.symm

/-! ## `F_4` in `E_6` -/

/-- the blocks `{1, 6}, {3, 5}, {4}, {2}` of `E_6` (numbers from 1; the chain is 1, 3, 4, 5, 6, and 2 is joined to 4) -/
def pi6 : Fin 6 → Fin 4 := ![0, 3, 1, 2, 1, 0]
/-- the numbers `M_{JL}` -/
def N6 : Fin 4 → Fin 4 → ℝ := ![![2, 1, 0, 0], ![1, 2, 2, 0], ![0, 1, 2, 1], ![0, 0, 1, 2]]

/-! ## `H_4` in `E_8` -/

/-- the golden ratio -/
def gold : ℝ := (1 + √5) / 2
theorem gold_sq : gold ^ 2 = gold + 1 := by
  have h : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold gold; linear_combination (1 / 4 : ℝ) * h
theorem gold_pos : 0 < gold := by unfold gold; positivity
/-- the blocks `{1, 8}, {3, 7}, {4, 6}, {2, 5}` of `E_8` (the chain is 1, 3, 4, 5, 6, 7, 8, and 2 is joined to 4) -/
def pi8 : Fin 8 → Fin 4 := ![0, 3, 1, 2, 3, 2, 1, 0]
def d8 : Fin 8 → ℝ := ![gold, 1, gold, gold, gold, 1, 1, 1]
def N8 : Fin 4 → Fin 4 → ℝ := ![![2, 1, 0, 0], ![1, 2, 1, 0], ![0, 1, 2, gold], ![0, 0, gold, 2]]

/-- a diagram with a path from each node to one node is connected -/
theorem irr_of {n : ℕ} {M : CoxeterMatrix (Fin n)} {col : Fin n → Bool} (o : Fin n) (par : Fin n → Fin n) (dep : Fin n → ℕ) (hpar : ∀ i, i ≠ o → dep (par i) < dep i ∧ M i (par i) ≠ 2 ∧ i ≠ par i ∧ col i = !col (par i)) : IsIrreducible M := by
  have reach : ∀ d, ∀ i, dep i = d → (coxeterGraph M).Reachable i o := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi
      by_cases hio : i = o
      · rw [hio]
      · obtain ⟨h1, h2, h3, _⟩ := hpar i hio
        exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h3, .inl h2⟩)).trans (ih _ (hi ▸ h1) (par i) rfl)
  exact ⟨⟨o⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨o, fun i => (reach _ i rfl).symm⟩⟩

theorem irr_E8 : IsIrreducible CoxeterMatrix.E₈ := irr_of (col := ![true, false, false, true, false, true, false, true]) 0 ![0, 3, 0, 2, 3, 4, 5, 6] ![0, 3, 1, 2, 3, 4, 5, 6] (by decide)
theorem irr_H4 : IsIrreducible CoxeterMatrix.H₄ := irr_of (col := ![true, false, true, false]) 0 ![0, 0, 1, 2] ![0, 1, 2, 3] (by decide)

/-- **Remark 8.13, first sentence.** -/
theorem fold_exceptional : FoldsTo CoxeterMatrix.E₆ CoxeterMatrix.F₄ pi6 (fun _ => 1) ∧ FoldsTo CoxeterMatrix.E₈ CoxeterMatrix.H₄ pi8 d8 := by
  constructor
  · refine folds N6 L85Row.TE6.irr L85Row.TF4.irr (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) (fun _ => one_pos) (by intro i; fin_cases i <;> decide) (fun L j => ?_) (by intro i; fin_cases i <;> decide) (fun j l => ?_) (by intro i; fin_cases i <;> decide)
    · fin_cases L <;> fin_cases j <;> simp [pi6, N6, ent, CoxeterMatrix.E₆, Fin.sum_univ_succ] <;> norm_num
    · fin_cases j <;> fin_cases l <;> simp [N6, CoxeterMatrix.F₄] <;> norm_num [div_pow]
  · have g2 := gold_sq
    refine folds N8 irr_E8 irr_H4 (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide) (fun i => ?_) (by intro i; fin_cases i <;> decide) (fun L j => ?_) (by intro i; fin_cases i <;> decide) (fun j l => ?_) (by intro i; fin_cases i <;> decide)
    · fin_cases i <;> simp [d8, gold_pos]
    · fin_cases L <;> fin_cases j <;> simp [pi8, N8, d8, ent, CoxeterMatrix.E₈, Fin.sum_univ_succ] <;> nlinarith
    · have h5 : 4 * Real.cos (Real.pi / 5) ^ 2 = gold * gold := by rw [Real.cos_pi_div_five]; unfold gold; ring
      fin_cases j <;> fin_cases l <;> simp [N8, CoxeterMatrix.H₄, -Real.cos_pi_div_five] <;> first | exact h5.symm | norm_num [div_pow]

end MilnorFibres.FoldingExamples
end
