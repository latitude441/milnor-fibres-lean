/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step72.Rot
public import Library.ParkingComplex.Step73.Main
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A folding inequality and the independence of the non-real points of a facet

HAND PROOF. `fold_eq` and `fold_ge`: for an adjacent pair, B(g x_a, g' x_b) = B(x_a, x_b) - e B(x_a, b), with e = 1 if the level of a is at least the
level of b plus 2, and e = 0 in the other case. This is the hypothesis B(g x_a, g' x_b) = B(x_a, c^e x_b) together with c x_b = x_b - b. By the sign
hypothesis B(x_a, b) <= 0 in the first case, so the left side is at least B(x_a, x_b).
`one_sheet`: let l_a, m_b be nonnegative numbers on two compatible sets f and f', with l zero on the negatives of the white simple roots and m zero on
the negatives of the black ones. Let the sum of l_a x_a and m_b x_b be zero. Then all numbers are zero, or there is a node i with alpha_i in f and
-alpha_i in f' (i white), or with -alpha_i in f and alpha_i in f' (i black), and both have positive weight. Apply 1 - c: the same relation holds for
the roots, coordinate by coordinate. For a positive root a of f with weight, the coordinate at a black node m is zero: if -alpha_m is in f this is
compatibility, and if not, no term of the sum at m is negative. So a has white support only, and it is a simple root, because the support of a root is
connected and two nodes of one colour are not joined. The same holds for f' with black. The coordinate at such a node then gives the partner with the
opposite sign.
`dep_zero`: let all pairs (a, u x_a), (b, u' x_b) be adjacent, and let the sum of l_a u x_a and m_b u' x_b be zero. Put x and z for the sums of l_a
x_a and m_b x_b without the group elements. Then u'z = -u x, so B(z, z) = B(x, x) and B(u x, u' z) = -B(x, x). The folding inequality gives -B(x, x)
>= B(x, z). So B(x + z, x + z) <= 0, thus x + z = 0, and each term with positive weights is an equality. By `one_sheet` all weights are zero, or there
is a pair alpha_i, -alpha_i with positive weights. This pair has a level gap of h, which is at least 2, and there B(x_a, b) is not zero, so the
inequality is strict: a contradiction.
`xi_pointed_dep`: for a facet of the complex, put the angles of the vertices into this statement. All angles are between 0 and pi, so the sines are
nonnegative, and the sine is zero on the two excluded sets. Thus, if the imaginary part of a nonnegative combination of the rays is zero, each
coefficient at a vertex with a nonzero sine is zero.

FIDELITY. This is a support file. It states no printed result of the paper. The facts on the level index, the sign lemma and the formula for the inner
product of an adjacent pair are explicit hypotheses.
-/

namespace HXT44

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def Twist {n : ℕ} (m : ℕ) (y' y : B →₀ ℝ) (k' k : ZMod n) : Prop :=
  (y' = y ∧ k' = k) ∨ (y' = -y ∧ k' = k + (m : ZMod n))

def IsDecoration [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  (∀ i, χ.colour i = false → k (-simpleRoot i) = 0) ∧
    (∀ j, χ.colour j = true → k (simpleRoot j) = 1) ∧
    (∀ a ∈ aPos cs, Twist (χ.order + 2) (Rx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Rphi χ a)) (k a + 2)) ∧
    ∀ a ∈ aPos cs, Twist (χ.order + 2) (Sx χ ⟨a, xv χ a⟩).pt (xv χ a) (k (Sphi χ a)) (-k a)

end Decoration

structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def xiAngle [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : ℝ :=
  Real.pi * (((k v.vtx.root).val : ℝ) + (if v.half then 1 else 0)) / ((χ.order : ℝ) + 2)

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

open Classical in
noncomputable def xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  ((F1.facets (cpf cs χ) ×ˢ F1.facets (cpf cs χ)).filter
      (fun p => ∀ v ∈ p.1, ∀ w ∈ p.2, mixedAdj cs χ ω k v w)).image
    fun p => p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

/-- THE DECORATION: the level index read in `ℤ/2(h+2)`, i.e. `ζ(a) = exp(iπ levIdx(a)/(h+2))`
(`k(R^m(-α_i)) = 2m`, `k(R^m(α_j)) = 2m+1`; `k(α_i) = h` for `i` white, `k(-α_j) = h+1` for `j` black). -/
noncomputable def kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ZMod (2 * (χ.order + 2)) :=
  (levIdx χ a : ZMod (2 * (χ.order + 2)))

end Witness

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- LEMMA F, THE IDENTITY: on an adjacent pair, `B(σ(g) x_a, σ(g') x_b) = B(x_a, x_b) - e B(x_a, b)`,
`e = 1` iff `level(b) + 2 ≤ level(a)`. -/
theorem fold_eq [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hFORM : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ →
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
          (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
        CoxeterMatrix.geometricForm M (xv χ a)
          (CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (g g' : W)
    (hadj : mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
        (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
      CoxeterMatrix.geometricForm M (xv χ a) (xv χ b) -
        (if levIdx χ b + 2 ≤ levIdx χ a then CoxeterMatrix.geometricForm M (xv χ a) b else 0) := by
  rw [hFORM ha hb g g' hadj]
  by_cases hle : levIdx χ b + 2 ≤ levIdx χ a
  · rw [ite_eq_left hle, ite_eq_left hle, pow_one]
    have hcxb : CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b) =
        xv χ b - b := by
      ext m
      have hm := congrArg (fun v : B →₀ ℝ => v m) (F48.XApi.xv_spec cs χ b)
      simp only [Finsupp.sub_apply] at hm ⊢
      linarith
    rw [hcxb, map_sub]
  · rw [ite_eq_right hle, ite_eq_right hle, pow_zero,
      F16.Glue.geometricRepresentation_one_apply, sub_zero]

/-- LEMMA F, THE FOLDING INEQUALITY: on an adjacent pair, `B(x_a, x_b) ≤ B(σ(g) x_a, σ(g') x_b)`. -/
theorem fold_ge [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hS : ∀ {p q : ℕ}, p ≤ χ.order + 1 → q + 2 ≤ p → ∀ {a b : B →₀ ℝ}, a ∈ lev χ p → b ∈ lev χ q →
      CoxeterMatrix.geometricForm M (xv χ a) b ≤ 0)
    (hFORM : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ →
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
          (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
        CoxeterMatrix.geometricForm M (xv χ a)
          (CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)))
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs) (g g' : W)
    (hadj : mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩) :
    CoxeterMatrix.geometricForm M (xv χ a) (xv χ b) ≤
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
        (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) := by
  rw [fold_eq cs χ ω k hFORM ha hb g g' hadj]
  by_cases hle : levIdx χ b + 2 ≤ levIdx χ a
  · rw [ite_eq_left hle]
    have hpa := hSPEC ha
    have hpb := hSPEC hb
    have hs := hS hpa.1 hle hpa.2 hpb.2
    linarith
  · rw [ite_eq_right hle, sub_zero]

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → (B →₀ ℝ)) (m : B) :
    (∑ x ∈ s, g x) m = ∑ x ∈ s, g x m := by
  refine Finset.cons_induction ?_ ?_ s
  · simp
  · intro x t _ ih
    rw [Finset.sum_cons, Finset.sum_cons, Finsupp.add_apply, ih]

private lemma simpleRoot_apply_eq (i : B) : (simpleRoot i : B →₀ ℝ) i = 1 := by
  simp [simpleRoot, Finsupp.single_eq_same]

private lemma simpleRoot_apply_ne {i m : B} (h : m ≠ i) : (simpleRoot i : B →₀ ℝ) m = 0 := by
  simp [simpleRoot, Finsupp.single_eq_of_ne h]

private lemma neg_simpleRoot_not_mem_positiveRoots (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∉ positiveRoots cs := by
  intro hpos
  have hi : 0 ≤ (-simpleRoot i) i := hpos.2 i
  rw [Finsupp.neg_apply, simpleRoot_apply_eq] at hi
  linarith

private lemma posRoot_eq_simpleRoot_of_monochromatic [Fintype B] [Finite W]
    (cs : CoxeterSystem M W) (χ : Bicolouring cs) {r : B →₀ ℝ} (hr : r ∈ positiveRoots cs)
    (col : Bool) (hmono : ∀ m : B, r m ≠ 0 → χ.colour m = col) :
    ∃ k : B, χ.colour k = col ∧ r = simpleRoot k := by
  have hconn := F73.root_support_connected cs r hr.1
  obtain ⟨⟨k, hk_ne⟩⟩ := hconn.nonempty
  have hk_col : χ.colour k = col := hmono k hk_ne
  have hsupp_eq : ∀ m : B, m ≠ k → r m = 0 := by
    intro m hmk
    by_contra hm_ne
    have hm_col : χ.colour m = col := hmono m hm_ne
    obtain ⟨p⟩ := hconn.preconnected ⟨m, hm_ne⟩ ⟨k, hk_ne⟩
    cases p with
    | nil => exact hmk rfl
    | @cons _ w _ hadj _ =>
        have hw_col : χ.colour w.1 = col := hmono w.1 w.2
        exact F16.Glue.colour_ne_of_adj χ hadj (hm_col.trans hw_col.symm)
  have hr_smul : r = (r k) • simpleRoot k := by
    ext m
    by_cases hmk : m = k
    · subst hmk
      simp [simpleRoot_apply_eq]
    · rw [hsupp_eq m hmk, Finsupp.smul_apply, simpleRoot_apply_ne hmk, smul_zero]
  have hnorm1 : CoxeterMatrix.geometricForm M r r = 1 := by
    obtain ⟨w, j, rfl⟩ := hr.1
    exact F16.Glue.geometricForm_root_self cs w j
  have hnorm2 : CoxeterMatrix.geometricForm M r r = r k * r k := by
    conv_lhs => rw [hr_smul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, F16.Glue.geometricForm_simpleRoot_self,
      mul_one]
  have hrk_nonneg : 0 ≤ r k := hr.2 k
  have hrk_eq_one : r k = 1 := by nlinarith
  refine ⟨k, hk_col, ?_⟩
  rw [hr_smul, hrk_eq_one, one_smul]

/-- LEMMA O (ONE SHEET): a nonnegative dependency `∑ λ_a x_a + ∑ μ_b x_b = 0` over two compatible sets, with `λ`
vanishing on `-Π_w` and `μ` on `-Π_b`, is zero, or it has weight on a pair `(α_i, -α_i)`, `i` white, or
`(-α_j, α_j)`, `j` black. -/
theorem one_sheet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {f f' : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (hf' : f' ∈ gammaC χ) (lam mu : (B →₀ ℝ) → ℝ)
    (hlam : ∀ a ∈ f, 0 ≤ lam a) (hmu : ∀ b ∈ f', 0 ≤ mu b)
    (hlam0 : ∀ i, χ.colour i = false → lam (-simpleRoot i) = 0)
    (hmu0 : ∀ j, χ.colour j = true → mu (-simpleRoot j) = 0)
    (hdep : ∑ a ∈ f, lam a • xv χ a + ∑ b ∈ f', mu b • xv χ b = 0) :
    ((∀ a ∈ f, lam a = 0) ∧ ∀ b ∈ f', mu b = 0) ∨
      (∃ i, χ.colour i = false ∧ simpleRoot i ∈ f ∧ -simpleRoot i ∈ f' ∧
        0 < lam (simpleRoot i) ∧ 0 < mu (-simpleRoot i)) ∨
      (∃ j, χ.colour j = true ∧ -simpleRoot j ∈ f ∧ simpleRoot j ∈ f' ∧
        0 < lam (-simpleRoot j) ∧ 0 < mu (simpleRoot j)) := by
  obtain ⟨hf_sub, hf_compat⟩ := (F44.Bridge.mem_gammaC_iff χ f).mp hf
  obtain ⟨hf'_sub, hf'_compat⟩ := (F44.Bridge.mem_gammaC_iff χ f').mp hf'
  let T : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
    LinearMap.id - CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
  have hT_xv : ∀ r : B →₀ ℝ, T (xv χ r) = r := fun r => F48.XApi.xv_spec cs χ r
  have hroot : ∑ a ∈ f, lam a • a + ∑ b ∈ f', mu b • b = 0 := by
    have hT0 := congrArg T hdep
    simp only [map_add, map_sum, map_smul, map_zero, hT_xv] at hT0
    exact hT0
  have hcoord : ∀ m : B, (∑ a ∈ f, lam a * a m) + (∑ b ∈ f', mu b * b m) = 0 := by
    intro m
    have hm := congrArg (fun v : B →₀ ℝ => v m) hroot
    rw [Finsupp.add_apply, finsupp_sum_apply, finsupp_sum_apply, Finsupp.zero_apply] at hm
    simp only [Finsupp.smul_apply, smul_eq_mul] at hm
    exact hm
  have h_f_cases : ∀ a ∈ f, lam a ≠ 0 →
      a ∈ positiveRoots cs ∨ ∃ j, χ.colour j = true ∧ a = -simpleRoot j := by
    intro a ha hne
    rcases (F44.Bridge.mem_aPos cs a).mp (hf_sub ha) with hpos | ⟨k, rfl⟩
    · exact Or.inl hpos
    · cases hk : χ.colour k
      · exact False.elim (hne (hlam0 k hk))
      · exact Or.inr ⟨k, hk, rfl⟩
  have h_f'_cases : ∀ b ∈ f', mu b ≠ 0 →
      b ∈ positiveRoots cs ∨ ∃ i, χ.colour i = false ∧ b = -simpleRoot i := by
    intro b hb hne
    rcases (F44.Bridge.mem_aPos cs b).mp (hf'_sub hb) with hpos | ⟨k, rfl⟩
    · exact Or.inl hpos
    · cases hk : χ.colour k
      · exact Or.inr ⟨k, hk, rfl⟩
      · exact False.elim (hne (hmu0 k hk))
  have hlam_white_nonneg : ∀ {m : B}, χ.colour m = false → ∀ a ∈ f, 0 ≤ lam a * a m := by
    intro m hm a ha
    by_cases h0 : lam a = 0
    · simp [h0]
    · rcases h_f_cases a ha h0 with hpos | ⟨j, hj, rfl⟩
      · exact mul_nonneg (hlam a ha) (hpos.2 m)
      · have hmj : m ≠ j := fun h => by rw [h, hj] at hm; cases hm
        simp [simpleRoot_apply_ne hmj]
  have hmu_black_nonneg : ∀ {m : B}, χ.colour m = true → ∀ b ∈ f', 0 ≤ mu b * b m := by
    intro m hm b hb
    by_cases h0 : mu b = 0
    · simp [h0]
    · rcases h_f'_cases b hb h0 with hpos | ⟨i, hi, rfl⟩
      · exact mul_nonneg (hmu b hb) (hpos.2 m)
      · have hmi : m ≠ i := fun h => by rw [h, hi] at hm; cases hm
        simp [simpleRoot_apply_ne hmi]
  have ha_pos_white : ∀ a ∈ f, lam a ≠ 0 → a ∈ positiveRoots cs →
      ∃ i, χ.colour i = false ∧ a = simpleRoot i := by
    intro a ha hne hpos
    apply posRoot_eq_simpleRoot_of_monochromatic cs χ hpos false
    intro m hm_ne
    cases hm_col : χ.colour m
    · rfl
    · exfalso
      by_cases hneg_mem : -simpleRoot m ∈ f
      · have hne_neg : -simpleRoot m ≠ a := fun heq =>
          neg_simpleRoot_not_mem_positiveRoots cs m (heq ▸ hpos)
        have hcomp := hf_compat (-simpleRoot m) hneg_mem a ha hne_neg
        have ham0 := (F72.Rot.compat_neg_simpleRoot cs χ m (hf_sub ha)).mp hcomp
        exact hm_ne ham0
      · have hall_f : ∀ a' ∈ f, 0 ≤ lam a' * a' m := by
          intro a' ha'
          by_cases h0 : lam a' = 0
          · simp [h0]
          · rcases h_f_cases a' ha' h0 with hpos' | ⟨j, _, rfl⟩
            · exact mul_nonneg (hlam a' ha') (hpos'.2 m)
            · have hmj : m ≠ j := fun h => hneg_mem (h ▸ ha')
              simp [simpleRoot_apply_ne hmj]
        have hsum_f_nonneg : 0 ≤ ∑ a' ∈ f, lam a' * a' m := Finset.sum_nonneg hall_f
        have hsum_f'_nonneg : 0 ≤ ∑ b ∈ f', mu b * b m :=
          Finset.sum_nonneg (hmu_black_nonneg hm_col)
        have hsum_f_zero : ∑ a' ∈ f, lam a' * a' m = 0 := by
          linarith [hcoord m]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hall_f).mp hsum_f_zero a ha
        rcases mul_eq_zero.mp hterm0 with h0 | ham0
        · exact hne h0
        · exact hm_ne ham0
  have hb_pos_black : ∀ b ∈ f', mu b ≠ 0 → b ∈ positiveRoots cs →
      ∃ j, χ.colour j = true ∧ b = simpleRoot j := by
    intro b hb hne hpos
    apply posRoot_eq_simpleRoot_of_monochromatic cs χ hpos true
    intro m hm_ne
    cases hm_col : χ.colour m
    · exfalso
      by_cases hneg_mem : -simpleRoot m ∈ f'
      · have hne_neg : -simpleRoot m ≠ b := fun heq =>
          neg_simpleRoot_not_mem_positiveRoots cs m (heq ▸ hpos)
        have hcomp := hf'_compat (-simpleRoot m) hneg_mem b hb hne_neg
        have hbm0 := (F72.Rot.compat_neg_simpleRoot cs χ m (hf'_sub hb)).mp hcomp
        exact hm_ne hbm0
      · have hall_f' : ∀ b' ∈ f', 0 ≤ mu b' * b' m := by
          intro b' hb'
          by_cases h0 : mu b' = 0
          · simp [h0]
          · rcases h_f'_cases b' hb' h0 with hpos' | ⟨i, _, rfl⟩
            · exact mul_nonneg (hmu b' hb') (hpos'.2 m)
            · have hmi : m ≠ i := fun h => hneg_mem (h ▸ hb')
              simp [simpleRoot_apply_ne hmi]
        have hsum_f_nonneg : 0 ≤ ∑ a ∈ f, lam a * a m :=
          Finset.sum_nonneg (hlam_white_nonneg hm_col)
        have hsum_f'_nonneg : 0 ≤ ∑ b' ∈ f', mu b' * b' m := Finset.sum_nonneg hall_f'
        have hsum_f'_zero : ∑ b' ∈ f', mu b' * b' m = 0 := by
          linarith [hcoord m]
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hall_f').mp hsum_f'_zero b hb
        rcases mul_eq_zero.mp hterm0 with h0 | hbm0
        · exact hne h0
        · exact hm_ne hbm0
    · rfl
  by_cases hall0 : (∀ a ∈ f, lam a = 0) ∧ ∀ b ∈ f', mu b = 0
  · exact Or.inl hall0
  · right
    by_cases hfa : ∀ a ∈ f, lam a = 0
    · have hfb : ¬ ∀ b ∈ f', mu b = 0 := fun hfb => hall0 ⟨hfa, hfb⟩
      obtain ⟨b0, hb0, hb0_ne⟩ : ∃ b0 ∈ f', mu b0 ≠ 0 := by
        by_contra hnone
        exact hfb (fun b hb => by by_contra hne; exact hnone ⟨b, hb, hne⟩)
      have hb0_pos : 0 < mu b0 := lt_of_le_of_ne (hmu b0 hb0) (Ne.symm hb0_ne)
      rcases h_f'_cases b0 hb0 hb0_ne with hb0_proot | ⟨i, hi_col, rfl⟩
      · obtain ⟨j, hj_col, rfl⟩ := hb_pos_black b0 hb0 hb0_ne hb0_proot
        have hsum_f'_pos : 0 < ∑ b ∈ f', mu b * b j := by
          have hle := Finset.single_le_sum (hmu_black_nonneg hj_col) hb0
          rw [simpleRoot_apply_eq, mul_one] at hle
          linarith
        have hsum_f_zero : ∑ a ∈ f, lam a * a j = 0 :=
          Finset.sum_eq_zero (fun a ha => by rw [hfa a ha, zero_mul])
        linarith [hcoord j]
      · have hsum_f'_eq : ∑ b ∈ f', mu b * b i = -mu (-simpleRoot i) := by
          rw [Finset.sum_eq_single (-simpleRoot i)]
          · simp [simpleRoot_apply_eq]
          · intro b hb hne
            have hbi0 := (F72.Rot.compat_neg_simpleRoot cs χ i (hf'_sub hb)).mp
              (hf'_compat (-simpleRoot i) hb0 b hb hne.symm)
            rw [hbi0, mul_zero]
          · intro hnot
            exact False.elim (hnot hb0)
        have hsum_f_zero : ∑ a ∈ f, lam a * a i = 0 :=
          Finset.sum_eq_zero (fun a ha => by rw [hfa a ha, zero_mul])
        linarith [hcoord i]
    · obtain ⟨a0, ha0, ha0_ne⟩ : ∃ a0 ∈ f, lam a0 ≠ 0 := by
        by_contra hnone
        exact hfa (fun a ha => by by_contra hne; exact hnone ⟨a, ha, hne⟩)
      have ha0_pos : 0 < lam a0 := lt_of_le_of_ne (hlam a0 ha0) (Ne.symm ha0_ne)
      rcases h_f_cases a0 ha0 ha0_ne with ha0_proot | ⟨j, hj_col, rfl⟩
      · obtain ⟨i, hi_col, rfl⟩ := ha_pos_white a0 ha0 ha0_ne ha0_proot
        left
        have hsum_f_pos : 0 < ∑ a ∈ f, lam a * a i := by
          have hle := Finset.single_le_sum (hlam_white_nonneg hi_col) ha0
          rw [simpleRoot_apply_eq, mul_one] at hle
          linarith
        have hsum_f'_neg : ∑ b ∈ f', mu b * b i < 0 := by linarith [hcoord i]
        obtain ⟨b, hb, hbi_neg⟩ : ∃ b ∈ f', mu b * b i < 0 := by
          by_contra hnonneg
          have hall : ∀ b ∈ f', 0 ≤ mu b * b i := fun b hb =>
            le_of_not_gt (fun hlt => hnonneg ⟨b, hb, hlt⟩)
          linarith [Finset.sum_nonneg hall]
        have hb_ne : mu b ≠ 0 := fun h0 => by rw [h0, zero_mul] at hbi_neg; exact lt_irrefl 0 hbi_neg
        have hb_mu_pos : 0 < mu b := lt_of_le_of_ne (hmu b hb) (Ne.symm hb_ne)
        rcases h_f'_cases b hb hb_ne with hb_proot | ⟨k, _, rfl⟩
        · have hnonneg := mul_nonneg (le_of_lt hb_mu_pos) (hb_proot.2 i)
          linarith
        · have hik : i = k := by
            by_contra hik
            rw [Finsupp.neg_apply, simpleRoot_apply_ne hik, neg_zero, mul_zero] at hbi_neg
            exact lt_irrefl 0 hbi_neg
          subst hik
          exact ⟨i, hi_col, ha0, hb, ha0_pos, hb_mu_pos⟩
      · right
        have hsum_f_eq : ∑ a ∈ f, lam a * a j = -lam (-simpleRoot j) := by
          rw [Finset.sum_eq_single (-simpleRoot j)]
          · simp [simpleRoot_apply_eq]
          · intro a ha hne
            have haj0 := (F72.Rot.compat_neg_simpleRoot cs χ j (hf_sub ha)).mp
              (hf_compat (-simpleRoot j) ha0 a ha hne.symm)
            rw [haj0, mul_zero]
          · intro hnot
            exact False.elim (hnot ha0)
        have hsum_f'_pos : 0 < ∑ b ∈ f', mu b * b j := by linarith [hcoord j]
        obtain ⟨b, hb, hbj_pos⟩ : ∃ b ∈ f', 0 < mu b * b j := by
          by_contra hnonpos
          have hall : ∀ b ∈ f', mu b * b j ≤ 0 := fun b hb =>
            le_of_not_gt (fun hgt => hnonpos ⟨b, hb, hgt⟩)
          have hle0 : ∑ b ∈ f', mu b * b j ≤ 0 := by
            have := Finset.sum_nonneg (s := f') (fun b hb => neg_nonneg.mpr (hall b hb))
            rw [Finset.sum_neg_distrib] at this
            linarith
          linarith
        have hb_ne : mu b ≠ 0 := fun h0 => by rw [h0, zero_mul] at hbj_pos; exact lt_irrefl 0 hbj_pos
        have hb_mu_pos : 0 < mu b := lt_of_le_of_ne (hmu b hb) (Ne.symm hb_ne)
        rcases h_f'_cases b hb hb_ne with hb_proot | ⟨k, hk_col, rfl⟩
        · obtain ⟨j', _, rfl⟩ := hb_pos_black b hb hb_ne hb_proot
          have hjj' : j = j' := by
            by_contra hjj'
            rw [simpleRoot_apply_ne hjj', mul_zero] at hbj_pos
            exact lt_irrefl 0 hbj_pos
          subst hjj'
          exact ⟨j, hj_col, ha0, hb, ha0_pos, hb_mu_pos⟩
        · have hkj : j ≠ k := fun h => by rw [h, hk_col] at hj_col; cases hj_col
          rw [Finsupp.neg_apply, simpleRoot_apply_ne hkj, neg_zero, mul_zero] at hbj_pos
          exact False.elim (lt_irrefl 0 hbj_pos)

private lemma bilin_sum_expand (M : CoxeterMatrix B) (s t : Finset (B →₀ ℝ))
    (ca cb : (B →₀ ℝ) → ℝ) (va vb : (B →₀ ℝ) → (B →₀ ℝ)) :
    CoxeterMatrix.geometricForm M (∑ a ∈ s, ca a • va a) (∑ b ∈ t, cb b • vb b) =
      ∑ a ∈ s, ∑ b ∈ t, (ca a * cb b) * CoxeterMatrix.geometricForm M (va a) (vb b) := by
  have h1 : CoxeterMatrix.geometricForm M (∑ a ∈ s, ca a • va a) =
      ∑ a ∈ s, ca a • CoxeterMatrix.geometricForm M (va a) := by
    simp only [map_sum, map_smul]
  rw [h1, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_assoc]

private lemma two_le_order_of_nonempty [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (hne : Nonempty B) (χ : Bicolouring cs) : 2 ≤ χ.order := by
  unfold Bicolouring.order
  have hpos : 0 < orderOf (χ.prod true * χ.prod false) :=
    (isOfFinOrder_of_finite (χ.prod true * χ.prod false)).orderOf_pos
  have hne1 : orderOf (χ.prod true * χ.prod false) ≠ 1 := by
    intro h1
    have hc1 : χ.prod true * χ.prod false = 1 := orderOf_eq_one_iff.mp h1
    obtain ⟨i⟩ := hne
    have hspec := F48.XApi.xv_spec cs χ (simpleRoot i)
    rw [hc1, F16.Glue.geometricRepresentation_one_apply, sub_self] at hspec
    exact F16.Glue.simpleRoot_ne_zero i hspec.symm
  omega

/-- THEOREM C3 (i), THE DEPENDENCY FORM: on completely adjacent `(f, u)+`, `(f', u')-` (any compatible sets, any
sheet), a nonnegative dependency of the non-real points (`λ = 0` on `-Π_w`, `μ = 0` on `-Π_b`) is zero. -/
theorem dep_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hS : ∀ {p q : ℕ}, p ≤ χ.order + 1 → q + 2 ≤ p → ∀ {a b : B →₀ ℝ}, a ∈ lev χ p → b ∈ lev χ q →
      CoxeterMatrix.geometricForm M (xv χ a) b ≤ 0)
    (hFORM : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ →
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
          (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
        CoxeterMatrix.geometricForm M (xv χ a)
          (CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)))
    {f f' : Finset (B →₀ ℝ)} (hf : f ∈ gammaC χ) (hf' : f' ∈ gammaC χ) (u u' : W)
    (hadj : ∀ a ∈ f, ∀ b ∈ f', mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs u' (xv χ b)⟩)
    (lam mu : (B →₀ ℝ) → ℝ) (hlam : ∀ a ∈ f, 0 ≤ lam a) (hmu : ∀ b ∈ f', 0 ≤ mu b)
    (hlam0 : ∀ i, χ.colour i = false → lam (-simpleRoot i) = 0)
    (hmu0 : ∀ j, χ.colour j = true → mu (-simpleRoot j) = 0)
    (hdep : ∑ a ∈ f, lam a • CoxeterSystem.geometricRepresentation cs u (xv χ a) +
      ∑ b ∈ f', mu b • CoxeterSystem.geometricRepresentation cs u' (xv χ b) = 0) :
    (∀ a ∈ f, lam a = 0) ∧ ∀ b ∈ f', mu b = 0 := by
  have hf_sub : f ⊆ aPos cs := ((F44.Bridge.mem_gammaC_iff χ f).mp hf).1
  have hf'_sub : f' ⊆ aPos cs := ((F44.Bridge.mem_gammaC_iff χ f').mp hf').1
  let x : B →₀ ℝ := ∑ a ∈ f, lam a • xv χ a
  let z : B →₀ ℝ := ∑ b ∈ f', mu b • xv χ b
  have hux : CoxeterSystem.geometricRepresentation cs u x =
      ∑ a ∈ f, lam a • CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
    simp only [x, map_sum, map_smul]
  have huz' : CoxeterSystem.geometricRepresentation cs u' z =
      ∑ b ∈ f', mu b • CoxeterSystem.geometricRepresentation cs u' (xv χ b) := by
    simp only [z, map_sum, map_smul]
  have huz_neg : CoxeterSystem.geometricRepresentation cs u' z =
      -CoxeterSystem.geometricRepresentation cs u x := by
    apply eq_neg_of_add_eq_zero_left
    rw [hux, huz', add_comm]
    exact hdep
  have hBzz : CoxeterMatrix.geometricForm M z z = CoxeterMatrix.geometricForm M x x := by
    calc
      CoxeterMatrix.geometricForm M z z
          = CoxeterMatrix.geometricForm M
              (CoxeterSystem.geometricRepresentation cs u' z)
              (CoxeterSystem.geometricRepresentation cs u' z) :=
            (F16.Glue.geometricForm_geometricRepresentation cs u' z z).symm
      _ = CoxeterMatrix.geometricForm M
            (-CoxeterSystem.geometricRepresentation cs u x)
            (-CoxeterSystem.geometricRepresentation cs u x) := by rw [huz_neg]
      _ = CoxeterMatrix.geometricForm M
            (CoxeterSystem.geometricRepresentation cs u x)
            (CoxeterSystem.geometricRepresentation cs u x) := by
          simp only [map_neg, LinearMap.neg_apply, neg_neg]
      _ = CoxeterMatrix.geometricForm M x x :=
          F16.Glue.geometricForm_geometricRepresentation cs u x x
  have hBuxz : CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs u x)
        (CoxeterSystem.geometricRepresentation cs u' z) =
      -CoxeterMatrix.geometricForm M x x := by
    rw [huz_neg]
    simp only [map_neg, F16.Glue.geometricForm_geometricRepresentation]
  let diffTerm : (B →₀ ℝ) → (B →₀ ℝ) → ℝ := fun a b =>
    (lam a * mu b) *
      (CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs u (xv χ a))
        (CoxeterSystem.geometricRepresentation cs u' (xv χ b)) -
       CoxeterMatrix.geometricForm M (xv χ a) (xv χ b))
  have hdiff_nonneg : ∀ a ∈ f, ∀ b ∈ f', 0 ≤ diffTerm a b := by
    intro a ha b hb
    apply mul_nonneg (mul_nonneg (hlam a ha) (hmu b hb))
    have hge := fold_ge cs χ ω k hSPEC hS hFORM (hf_sub ha) (hf'_sub hb) u u' (hadj a ha b hb)
    linarith
  have hsum_diff : ∑ a ∈ f, ∑ b ∈ f', diffTerm a b =
      -CoxeterMatrix.geometricForm M x x - CoxeterMatrix.geometricForm M x z := by
    have hexp_u : CoxeterMatrix.geometricForm M
          (CoxeterSystem.geometricRepresentation cs u x)
          (CoxeterSystem.geometricRepresentation cs u' z) =
        ∑ a ∈ f, ∑ b ∈ f', (lam a * mu b) *
          CoxeterMatrix.geometricForm M
            (CoxeterSystem.geometricRepresentation cs u (xv χ a))
            (CoxeterSystem.geometricRepresentation cs u' (xv χ b)) := by
      rw [hux, huz']
      exact bilin_sum_expand M f f' lam mu _ _
    have hexp_1 : CoxeterMatrix.geometricForm M x z =
        ∑ a ∈ f, ∑ b ∈ f', (lam a * mu b) * CoxeterMatrix.geometricForm M (xv χ a) (xv χ b) :=
      bilin_sum_expand M f f' lam mu _ _
    have hsub : ∑ a ∈ f, ∑ b ∈ f', diffTerm a b =
        (∑ a ∈ f, ∑ b ∈ f', (lam a * mu b) *
          CoxeterMatrix.geometricForm M
            (CoxeterSystem.geometricRepresentation cs u (xv χ a))
            (CoxeterSystem.geometricRepresentation cs u' (xv χ b))) -
        (∑ a ∈ f, ∑ b ∈ f', (lam a * mu b) * CoxeterMatrix.geometricForm M (xv χ a) (xv χ b)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [diffTerm]
      ring
    rw [hsub, ← hexp_u, ← hexp_1, hBuxz]
  have hsum_diff_nonneg : 0 ≤ ∑ a ∈ f, ∑ b ∈ f', diffTerm a b :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => hdiff_nonneg a ha b hb
  have hBxz_nonpos : CoxeterMatrix.geometricForm M (x + z) (x + z) ≤ 0 := by
    have hexpand : CoxeterMatrix.geometricForm M (x + z) (x + z) =
        2 * CoxeterMatrix.geometricForm M x x + 2 * CoxeterMatrix.geometricForm M x z := by
      simp only [map_add, LinearMap.add_apply]
      rw [F16.Glue.geometricForm_comm z x, hBzz]
      ring
    linarith
  have hxz_zero : x + z = 0 := by
    by_contra hne
    have hpos := F16.Glue.geometricForm_pos cs (x + z) hne
    linarith
  have hz_neg : z = -x := eq_neg_of_add_eq_zero_right hxz_zero
  have hsum_diff_zero : ∑ a ∈ f, ∑ b ∈ f', diffTerm a b = 0 := by
    rw [hsum_diff, hz_neg]
    simp only [map_neg]
    ring
  have hterm_zero : ∀ a ∈ f, ∀ b ∈ f', diffTerm a b = 0 := by
    intro a ha b hb
    have ha_sum_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a' ha' => Finset.sum_nonneg fun b' hb' => hdiff_nonneg a' ha' b' hb')).mp
      hsum_diff_zero a ha
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' hb' => hdiff_nonneg a ha b' hb')).mp
      ha_sum_zero b hb
  have h2_le_h : 2 ≤ χ.order := two_le_order_of_nonempty cs hirr.1 χ
  have htop := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  rcases one_sheet cs χ hf hf' lam mu hlam hmu hlam0 hmu0 hxz_zero with
      hzero | ⟨i, hi_col, hai, hbi, hlam_pos, hmu_pos⟩ | ⟨j, hj_col, haj, hbj, hlam_pos, hmu_pos⟩
  · exact hzero
  · exfalso
    have ha_lev : simpleRoot i ∈ lev χ χ.order := by
      rw [htop.1]
      exact ⟨i, hi_col, rfl⟩
    have hb_lev : -simpleRoot i ∈ lev χ 0 :=
      (F44.Bridge.mem_lev_zero χ (-simpleRoot i)).mpr ⟨i, hi_col, rfl⟩
    have ha_idx : levIdx χ (simpleRoot i) = χ.order := hLEV (Nat.le_succ _) ha_lev
    have hb_idx : levIdx χ (-simpleRoot i) = 0 := hLEV (Nat.zero_le _) hb_lev
    have hle : levIdx χ (-simpleRoot i) + 2 ≤ levIdx χ (simpleRoot i) := by omega
    have hfeq := fold_eq cs χ ω k hFORM (hf_sub hai) (hf'_sub hbi) u u'
      (hadj (simpleRoot i) hai (-simpleRoot i) hbi)
    rw [ite_eq_left hle] at hfeq
    have hform_half : CoxeterMatrix.geometricForm M (xv χ (simpleRoot i)) (-simpleRoot i) =
        -(1 / 2 : ℝ) := by
      rw [map_neg, F48.XApi.geometricForm_xv_self cs χ (F16.Glue.simpleRoot_mem_roots cs i)]
    have ht0 := hterm_zero (simpleRoot i) hai (-simpleRoot i) hbi
    dsimp only [diffTerm] at ht0
    rw [hfeq, hform_half] at ht0
    nlinarith
  · exfalso
    have ha_lev : -simpleRoot j ∈ lev χ (χ.order + 1) := by
      rw [htop.2]
      exact ⟨j, hj_col, rfl⟩
    have hb_lev : simpleRoot j ∈ lev χ 1 :=
      (F44.Bridge.mem_lev_one χ (simpleRoot j)).mpr ⟨j, hj_col, rfl⟩
    have ha_idx : levIdx χ (-simpleRoot j) = χ.order + 1 := hLEV (le_refl _) ha_lev
    have hb_idx : levIdx χ (simpleRoot j) = 1 := hLEV (by omega) hb_lev
    have hle : levIdx χ (simpleRoot j) + 2 ≤ levIdx χ (-simpleRoot j) := by omega
    have hfeq := fold_eq cs χ ω k hFORM (hf_sub haj) (hf'_sub hbj) u u'
      (hadj (-simpleRoot j) haj (simpleRoot j) hbj)
    rw [ite_eq_left hle] at hfeq
    have hform_half : CoxeterMatrix.geometricForm M (xv χ (-simpleRoot j)) (simpleRoot j) =
        -(1 / 2 : ℝ) := by
      rw [F48.XApi.xv_neg cs χ (simpleRoot j), map_neg, LinearMap.neg_apply,
        F48.XApi.geometricForm_xv_self cs χ (F16.Glue.simpleRoot_mem_roots cs j)]
    have ht0 := hterm_zero (-simpleRoot j) haj (simpleRoot j) hbj
    dsimp only [diffTerm] at ht0
    rw [hfeq, hform_half] at ht0
    nlinarith

open Classical in
private lemma mem_xiFacets_unpack [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) :
    ∃ P ∈ cpf cs χ, ∃ P' ∈ cpf cs χ,
      (∀ v ∈ P, ∀ w ∈ P', mixedAdj cs χ ω k v w) ∧
      (∀ v, v ∈ F ↔ (∃ x ∈ P, XiVtx.mk false x = v) ∨ (∃ y ∈ P', XiVtx.mk true y = v)) ∧
      ∀ g : XiVtx B → (B →₀ ℝ),
        ∑ v ∈ F, g v = (∑ x ∈ P, g (XiVtx.mk false x)) + (∑ y ∈ P', g (XiVtx.mk true y)) := by
  unfold xiFacets at hF
  obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨hp_prod, hp_adj⟩ := Finset.mem_filter.mp hp_filt
  obtain ⟨hp1_fac, hp2_fac⟩ := Finset.mem_product.mp hp_prod
  unfold F1.facets at hp1_fac hp2_fac
  rw [Finset.filter_congr_decidable] at hp1_fac hp2_fac
  have hp1_cpf : p.1 ∈ cpf cs χ := (Finset.mem_filter.mp hp1_fac).1
  have hp2_cpf : p.2 ∈ cpf cs χ := (Finset.mem_filter.mp hp2_fac).1
  refine ⟨p.1, hp1_cpf, p.2, hp2_cpf, hp_adj, ?_, ?_⟩
  · intro v
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  · intro g
    have hdisj : Disjoint (p.1.image (XiVtx.mk false)) (p.2.image (XiVtx.mk true)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨w1, -, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨w2, -, heq⟩ := Finset.mem_image.mp hx2
      have hhalf := congrArg XiVtx.half heq
      cases hhalf
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun x _ y _ h => by injection h),
      Finset.sum_image (fun x _ y _ h => by injection h)]

/-- THEOREM C3 (iii), WHAT P10 STEP (2) USES: for a facet `F` of `Ξ(W)`, if the imaginary part
`∑ l_v sin(θ_v) y_v` of a nonnegative combination of the rays vanishes, every non-real coefficient is zero. -/
theorem xi_pointed_dep [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hLEV : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (hS : ∀ {p q : ℕ}, p ≤ χ.order + 1 → q + 2 ≤ p → ∀ {a b : B →₀ ℝ}, a ∈ lev χ p → b ∈ lev χ q →
      CoxeterMatrix.geometricForm M (xv χ a) b ≤ 0)
    (hFORM : ∀ {a b : B →₀ ℝ}, a ∈ aPos cs → b ∈ aPos cs → ∀ (g g' : W),
      mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩
        ⟨b, CoxeterSystem.geometricRepresentation cs g' (xv χ b)⟩ →
      CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g (xv χ a))
          (CoxeterSystem.geometricRepresentation cs g' (xv χ b)) =
        CoxeterMatrix.geometricForm M (xv χ a)
          (CoxeterSystem.geometricRepresentation cs
            ((χ.prod true * χ.prod false) ^ (if levIdx χ b + 2 ≤ levIdx χ a then 1 else 0)) (xv χ b)))
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) (l : XiVtx B → ℝ) (hl : ∀ v ∈ F, 0 ≤ l v)
    (h0 : ∑ v ∈ F, (l v * Real.sin (xiAngle χ k v)) • v.vtx.pt = 0) :
    ∀ v ∈ F, Real.sin (xiAngle χ k v) ≠ 0 → l v = 0 := by
  obtain ⟨P, hp1_cpf, P', hp2_cpf, hp_adj, hmemF, hsumF⟩ := mem_xiFacets_unpack cs χ ω k hF
  obtain ⟨f, hf, u, hv1⟩ := (F44.Bridge.mem_cpf_iff cs χ P).mp hp1_cpf
  obtain ⟨f', hf', u', hv2⟩ := (F44.Bridge.mem_cpf_iff cs χ P').mp hp2_cpf
  have hf_sub : f ⊆ aPos cs := ((F44.Bridge.mem_gammaC_iff χ f).mp hf).1
  have hf'_sub : f' ⊆ aPos cs := ((F44.Bridge.mem_gammaC_iff χ f').mp hf').1
  let emb1 : (B →₀ ℝ) → CPFVtx B := fun a =>
    ⟨a, CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩
  let emb2 : (B →₀ ℝ) → CPFVtx B := fun b =>
    ⟨b, CoxeterSystem.geometricRepresentation cs u' (xv χ b)⟩
  let vplus : (B →₀ ℝ) → XiVtx B := fun a => XiVtx.mk false (emb1 a)
  let vminus : (B →₀ ℝ) → XiVtx B := fun b => XiVtx.mk true (emb2 b)
  let lam : (B →₀ ℝ) → ℝ := fun a => l (vplus a) * Real.sin (xiAngle χ k (vplus a))
  let mu : (B →₀ ℝ) → ℝ := fun b => l (vminus b) * Real.sin (xiAngle χ k (vminus b))
  have hk_val : ∀ r ∈ aPos cs, (k r).val = levIdx χ r := by
    intro r hr
    rw [hDEC r hr]
    unfold kDec
    have hlt : levIdx χ r < 2 * (χ.order + 2) := by
      have := (hSPEC hr).1
      omega
    exact ZMod.val_cast_of_lt hlt
  have hdenom_pos : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  have hsin_plus_nonneg : ∀ a ∈ aPos cs, 0 ≤ Real.sin (xiAngle χ k (vplus a)) := by
    intro a ha
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · unfold xiAngle
      simp only [vplus, emb1, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)) hdenom_pos.le
    · unfold xiAngle
      simp only [vplus, emb1, Bool.false_eq_true, ↓reduceIte, add_zero, hk_val a ha]
      rw [div_le_iff₀ hdenom_pos]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      have hle_nat : levIdx χ a ≤ χ.order + 1 := (hSPEC ha).1
      have hle_real : (levIdx χ a : ℝ) ≤ ((χ.order + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      push_cast at hle_real
      linarith
  have hsin_minus_nonneg : ∀ b ∈ aPos cs, 0 ≤ Real.sin (xiAngle χ k (vminus b)) := by
    intro b hb
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · unfold xiAngle
      simp only [vminus, emb2, ↓reduceIte]
      exact div_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) hdenom_pos.le
    · unfold xiAngle
      simp only [vminus, emb2, ↓reduceIte, hk_val b hb]
      rw [div_le_iff₀ hdenom_pos]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      have hle_nat : levIdx χ b ≤ χ.order + 1 := (hSPEC hb).1
      have hle_real : (levIdx χ b : ℝ) ≤ ((χ.order + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      push_cast at hle_real
      linarith
  have hvplus_mem_F : ∀ a ∈ f, vplus a ∈ F := fun a ha =>
    (hmemF (vplus a)).mpr (Or.inl ⟨emb1 a, (hv1 (emb1 a)).mpr ⟨a, ha, rfl⟩, rfl⟩)
  have hvminus_mem_F : ∀ b ∈ f', vminus b ∈ F := fun b hb =>
    (hmemF (vminus b)).mpr (Or.inr ⟨emb2 b, (hv2 (emb2 b)).mpr ⟨b, hb, rfl⟩, rfl⟩)
  have hlam : ∀ a ∈ f, 0 ≤ lam a := fun a ha =>
    mul_nonneg (hl (vplus a) (hvplus_mem_F a ha)) (hsin_plus_nonneg a (hf_sub ha))
  have hmu : ∀ b ∈ f', 0 ≤ mu b := fun b hb =>
    mul_nonneg (hl (vminus b) (hvminus_mem_F b hb)) (hsin_minus_nonneg b (hf'_sub hb))
  have hlam0 : ∀ i, χ.colour i = false → lam (-simpleRoot i) = 0 := by
    intro i hi_col
    have ha_pos : -simpleRoot i ∈ aPos cs :=
      (F44.Bridge.mem_aPos cs (-simpleRoot i)).mpr (Or.inr ⟨i, rfl⟩)
    have ha_lev : -simpleRoot i ∈ lev χ 0 :=
      (F44.Bridge.mem_lev_zero χ (-simpleRoot i)).mpr ⟨i, hi_col, rfl⟩
    have ha_idx : levIdx χ (-simpleRoot i) = 0 := hLEV (Nat.zero_le _) ha_lev
    have hang0 : xiAngle χ k (vplus (-simpleRoot i)) = 0 := by
      unfold xiAngle
      simp [vplus, emb1, hk_val (-simpleRoot i) ha_pos, ha_idx]
    dsimp only [lam]
    rw [hang0, Real.sin_zero, mul_zero]
  have hmu0 : ∀ j, χ.colour j = true → mu (-simpleRoot j) = 0 := by
    intro j hj_col
    have hb_pos : -simpleRoot j ∈ aPos cs :=
      (F44.Bridge.mem_aPos cs (-simpleRoot j)).mpr (Or.inr ⟨j, rfl⟩)
    have htop := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
    have hb_lev : -simpleRoot j ∈ lev χ (χ.order + 1) := by
      rw [htop.2]
      exact ⟨j, hj_col, rfl⟩
    have hb_idx : levIdx χ (-simpleRoot j) = χ.order + 1 := hLEV (le_refl _) hb_lev
    have hang_pi : xiAngle χ k (vminus (-simpleRoot j)) = Real.pi := by
      unfold xiAngle
      simp only [vminus, emb2, ↓reduceIte, hk_val (-simpleRoot j) hb_pos, hb_idx]
      have hnum : (((χ.order + 1 : ℕ) : ℝ) + 1) = (χ.order : ℝ) + 2 := by push_cast; ring
      rw [hnum, mul_div_cancel_right₀ Real.pi hdenom_pos.ne']
    dsimp only [mu]
    rw [hang_pi, Real.sin_pi, mul_zero]
  have hadj : ∀ a ∈ f, ∀ b ∈ f', mixedAdj cs χ ω k (emb1 a) (emb2 b) := fun a ha b hb =>
    hp_adj (emb1 a) ((hv1 (emb1 a)).mpr ⟨a, ha, rfl⟩)
      (emb2 b) ((hv2 (emb2 b)).mpr ⟨b, hb, rfl⟩)
  have hsum1 : ∑ x ∈ P, (l (XiVtx.mk false x) * Real.sin (xiAngle χ k (XiVtx.mk false x))) • x.pt =
      ∑ a ∈ f, lam a • CoxeterSystem.geometricRepresentation cs u (xv χ a) := by
    symm
    refine Finset.sum_bij (fun a _ => emb1 a)
      (fun a ha => (hv1 (emb1 a)).mpr ⟨a, ha, rfl⟩)
      (fun a1 _ a2 _ h => congrArg CPFVtx.root h)
      (fun w hw => ?_)
      (fun a _ => rfl)
    obtain ⟨a, ha, rfl⟩ := (hv1 w).mp hw
    exact ⟨a, ha, rfl⟩
  have hsum2 : ∑ y ∈ P', (l (XiVtx.mk true y) * Real.sin (xiAngle χ k (XiVtx.mk true y))) • y.pt =
      ∑ b ∈ f', mu b • CoxeterSystem.geometricRepresentation cs u' (xv χ b) := by
    symm
    refine Finset.sum_bij (fun b _ => emb2 b)
      (fun b hb => (hv2 (emb2 b)).mpr ⟨b, hb, rfl⟩)
      (fun b1 _ b2 _ h => congrArg CPFVtx.root h)
      (fun w hw => ?_)
      (fun b _ => rfl)
    obtain ⟨b, hb, rfl⟩ := (hv2 w).mp hw
    exact ⟨b, hb, rfl⟩
  have hdep : ∑ a ∈ f, lam a • CoxeterSystem.geometricRepresentation cs u (xv χ a) +
      ∑ b ∈ f', mu b • CoxeterSystem.geometricRepresentation cs u' (xv χ b) = 0 := by
    rw [← hsum1, ← hsum2, ← hsumF (fun v => (l v * Real.sin (xiAngle χ k v)) • v.vtx.pt)]
    exact h0
  obtain ⟨hlam_zero, hmu_zero⟩ :=
    dep_zero cs hirr χ ω k hSPEC hLEV hS hFORM hf hf' u u' hadj lam mu hlam hmu hlam0 hmu0 hdep
  intro v hvF hsin_ne
  rcases (hmemF v).mp hvF with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := (hv1 w).mp hw
    have hz := hlam_zero a ha
    exact (mul_eq_zero.mp hz).resolve_right hsin_ne
  · obtain ⟨b, hb, rfl⟩ := (hv2 w).mp hw
    have hz := hmu_zero b hb
    exact (mul_eq_zero.mp hz).resolve_right hsin_ne

end Theorems

end HXT44
