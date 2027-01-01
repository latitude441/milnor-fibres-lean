/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PosAgreeOf
public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.ClsOfEq
public import Library.MilnorTools.FacetSkeleton

@[expose] public section

/-!
# The cell and the local formula of the point of a stability condition

HAND PROOF. Let `σ` be a stability condition with a reachable collection `Y`, let `z_i` be the charges of the `Y_i`, and let `τ` be the face of the cone `σ^s` of the chart of `Y` on which the coordinates with `Im z_i = 0` vanish. The claim (`cells_gen`): `τ` is a cone of the fan, the point of `σ` is in the cell `F(σ^s, τ)`, and for `σ'` near `σ` the point of `σ'` is in `U(σ^s, τ)`, where the chart has the value `(Z_σ'(Y_i))_i`.
First part, on the exchange graph and on numbers (`cells_trop`).
(1) `τ` is the face on which a sum of coordinates is `0`, so it is a cone of the fan (`fc_Sig`). The point has `Im ≥ 0`, and `Re > 0` where `Im = 0`; this is the condition for the cell (`cell_of`).
(2) `labels`: consider a chain of forward tilts at labels whose classes are positive and whose charges for `z'` are below the real axis. If `z'` is near `z`, a positive class with a positive coefficient at a label with `Im z_j > 0` has its charge above the real axis (`nbhd`; there are only finitely many classes). So the chain tilts only at labels with `Im z_i = 0`, and the change of coordinates fixes the vectors that vanish at these labels.
(3) `value`: so the chart at the end of the chain has `τ` as a face, and the change of coordinates is linear modulo the span of `τ`. This gives that the point is in `U(σ^s, τ)` and the formula for the value.
Second part, on stability conditions.
(4) The charge of an object with phases in `[0, 1)` is in the half-plane (`half_of`), and with phases in `(-1, 0)` it is below the real axis (`low_of`). The charge of each object is a continuous function of `σ` (`Z_cont`): for a semistable object the metric bounds the change of the phase and of the mass (`Z_near`), and an object has a finite filtration.
(5) `gap`: the heart has finitely many simple objects, so no semistable object has a phase in `(-a, 0)`, for some `a > 0`. So for `σ'` near `σ` the class of `σ'` is in the interval of `Y` (`itv_near`). By the theorem on intervals, forward tilts from `Y` lead to it, and each tilted object has a charge below the real axis for `σ'` (`low_near`, `chain_neg`). This is a chain as in (2), so the first part applies.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace CELLS

open Topology Filter

section Part1

open CLCHART (TropAtlas mutM mutT Hhalf)

open BRCHART STABZ TROPICAL TROPCONF

/-- the charges `∑_j g_ij z_j` of a collection with the class matrix `g`, for the charges `z` of the first collection -/
noncomputable def zr {B : Type} [Fintype B] (g : Matrix B B ℝ) (z : B → ℂ) (i : B) : ℂ := ∑ j, (g i j : ℂ) * z j

/-- A CHAIN OF FORWARD TILTS BELOW THE CHARGES `z`: from the matrix `v₀`, with the matrix `v`, the coordinate change `φ` and the class matrix `g` at the end; each tilted class is positive in the basis of the first collection,
and its charge is below the real axis. (`TROPCONF.PosCh` with the condition on the charges added.) -/
inductive NegCh {B : Type} [Fintype B] [DecidableEq B] (v₀ : Matrix B B ℝ) (z : B → ℂ) : Matrix B B ℝ → ((B → ℝ) → (B → ℝ)) → Matrix B B ℝ → Prop
  | base : NegCh v₀ z v₀ id 1
  | step {v φ g} (k : B) : NegCh v₀ z v φ g → (∀ j, 0 ≤ g k j) → (zr g z k).im < 0 → NegCh v₀ z (mutM v k) (mutT v k ∘ φ) (tiltC v k g)

/-- the cone `{x ∈ σ^s | x_i = 0 for the labels i with N i}` -/
def fc (A : TropAtlas) {B : Type} (s : A.V) (o : B ≃ A.I s) (N : B → Prop) : Set A.X := {x | x ∈ sig A s ∧ ∀ i, N i → x.1 s (o i) = 0}

/-- Lemma 7.1 of the source, "one vertex is enough": two points of `X` have the same class in `X/⟨τ⟩` if they have it at one vertex `a` with `τ ⊆ σ^a` -/
def Glue1 (A : TropAtlas) : Prop := ∀ τ ∈ Sig A, ∀ a : A.V, τ ⊆ sig A a → ∀ x x' : A.X, x.1 a - x'.1 a ∈ spn A a τ → qt A τ x = qt A τ x'

/-- **G9, steps 2 to 5, the part on the exchange graph `A` and on numbers.** Let `(v₀, q)` be a seed of `A` with the vertex `s` and the numbering `o`, `z_i ∈ 𝓗` the charges of the collection, `τ` the face of `σ^s` on which the coordinates with `Im z_i = 0` vanish. Then:
`τ` is a cone of the fan and `τ ⊆ σ^s`; the point with the coordinates `Re z_i`, `Im z_i` at `s` is in `F(σ^s, τ)`;
and FOR EACH `w = ϖ(σ^s, τ)` there is ONE neighbourhood of `z` such that for all `z'` in it and ALL chains of forward tilts below `z'`: if the charges at the end are in `𝓗` and `p` is the point with these charges as coordinates at the end, then `p ∈ U(σ^s, τ)` and `w(p) = z'`. -/
def CellTrop (B : Type) [Fintype B] [DecidableEq B] (A : TropAtlas) : Prop :=
  ∀ (v₀ : Matrix B B ℝ) (q : A.X → B → ℝ) (s : A.V) (o : B ≃ A.I s), (∀ x i, q x i = x.1 s (o i)) → (∀ i j, v₀ i j = A.v s (o i) (o j)) → ∀ z : B → ℂ, (∀ i, z i ∈ Hhalf) →
    fc A s o (fun i => (z i).im = 0) ∈ Sig A ∧ fc A s o (fun i => (z i).im = 0) ⊆ sig A s ∧
    (∀ p : A.X × A.X, (∀ i, p.1.1 s (o i) = (z i).re ∧ p.2.1 s (o i) = (z i).im) → p ∈ Fcell A (sig A s) (fc A s o fun i => (z i).im = 0)) ∧
    ∀ w, IsVarpi A s (fc A s o fun i => (z i).im = 0) w → ∀ᶠ z' in 𝓝 z, ∀ v φ g, NegCh v₀ z' v φ g → (∀ i, zr g z' i ∈ Hhalf) →
      ∀ p : A.X × A.X, (∀ i, φ (q p.1) i = (zr g z' i).re ∧ φ (q p.2) i = (zr g z' i).im) → p ∈ U A (sig A s) (fc A s o fun i => (z i).im = 0) ∧ ∀ i, w p (o i) = z' i

section Trop

variable {B : Type} [Fintype B] [DecidableEq B] {A : TropAtlas}

theorem zr_re (g : Matrix B B ℝ) (z : B → ℂ) (i : B) : (zr g z i).re = ∑ j, g i j * (z j).re := by
  unfold zr; rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _

theorem zr_im (g : Matrix B B ℝ) (z : B → ℂ) (i : B) : (zr g z i).im = ∑ j, g i j * (z j).im := by
  unfold zr; rw [Complex.im_sum]; exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _

theorem half {z : ℂ} (h : z ∈ Hhalf) : 0 ≤ z.im ∧ (z.im = 0 → 0 < z.re) := by
  rw [← Complex.re_add_im z, CLCHART.mem_Hhalf] at h
  rcases h with h | h
  · exact ⟨h.le, fun h' => absurd h' h.ne'⟩
  · exact ⟨h.1.ge, fun _ => h.2⟩

/-- a point with given coordinates at a vertex -/
theorem pt (s : A.V) (o : B ≃ A.I s) (y : B → ℝ) : ∃ x : A.X, ∀ i, x.1 s (o i) = y i := by
  obtain ⟨x, hx⟩ := (CLCHART.unitProof_CLSPACE.2.1 A s).surjective fun j => y (o.symm j)
  exact ⟨x, fun i => (congrFun hx (o i)).trans (congrArg y (o.symm_apply_apply i))⟩

theorem mem_sg {s : A.V} (o : B ≃ A.I s) {x : A.X} : x ∈ sig A s ↔ ∀ i, 0 ≤ x.1 s (o i) := o.surjective.forall

theorem fc_sub (s : A.V) (o : B ≃ A.I s) (N : B → Prop) : fc A s o N ⊆ sig A s := fun _ h => h.1

theorem fc_congr (s : A.V) (o : B ≃ A.I s) {N N' : B → Prop} (h : ∀ i, N i ↔ N' i) : fc A s o N = fc A s o N' := by
  rw [show N = N' from funext fun i => propext (h i)]

/-- it is a cone of the fan: the face on which the sum of the coordinates in `N` is 0 -/
theorem fc_Sig (s : A.V) (o : B ≃ A.I s) (N : B → Prop) : fc A s o N ∈ Sig A := by
  classical
  let l : (A.I s → ℝ) →ₗ[ℝ] ℝ := ∑ i, if N i then LinearMap.proj (o i) else 0
  have hl : ∀ v : A.I s → ℝ, l v = ∑ i, if N i then v (o i) else 0 := fun v => by
    rw [LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have h0 : ∀ x ∈ sig A s, ∀ i ∈ Finset.univ, 0 ≤ if N i then x.1 s (o i) else 0 := fun x hx i _ => by split_ifs; exacts [hx _, le_rfl]
  have h1 : ∀ x ∈ sig A s, (l (x.1 s) = 0 ↔ ∀ i, N i → x.1 s (o i) = 0) := fun x hx => by
    rw [hl, Finset.sum_eq_zero_iff_of_nonneg (h0 x hx)]
    exact ⟨fun h i hi => by have := h i (Finset.mem_univ i); rwa [ite_eq_left hi] at this, fun h i _ => by split_ifs with hi; exacts [h i hi, rfl]⟩
  refine ⟨s, fc_sub s o N, s, l, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    show 0 ≤ l (x.1 s)
    rw [hl]; exact Finset.sum_nonneg (h0 x hx)
  · ext v
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, (h1 x hx.1).2 hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩; exact ⟨x, ⟨hx, (h1 x hx).1 h2⟩, rfl⟩

/-- **the cell in coordinates** (T4 (b)) -/
theorem cell_of (h4 : T4 A) (s : A.V) (o : B ≃ A.I s) (p : A.X × A.X) (h : ∀ i, 0 ≤ p.2.1 s (o i) ∧ (p.2.1 s (o i) = 0 → 0 < p.1.1 s (o i))) :
    p ∈ Fcell A (sig A s) (fc A s o fun i => p.2.1 s (o i) = 0) := by
  refine (h4.2.1 p s _ (fc_Sig s o _) (fc_sub s o _)).2 ⟨o.surjective.forall.2 h, ?_⟩
  ext x
  exact and_congr_right fun _ => ⟨fun h => o.surjective.forall.2 h, fun h i => h (o i)⟩

/-- a point of `σ^a` is in the open star of each cone on which its zero coordinates vanish -/
theorem star_of (h4 : T4 A) (a : A.V) (o : B ≃ A.I a) {y : A.X} (hy : y ∈ sig A a) {τ : Set A.X} (h : ∀ x ∈ τ, x ∈ sig A a ∧ ∀ i, y.1 a (o i) = 0 → x.1 a (o i) = 0) : y ∈ star0 A τ := by
  obtain ⟨x₁, hx⟩ := pt a o fun _ => (1 : ℝ)
  have := cell_of h4 a o (x₁, y) fun i => ⟨hy _, fun _ => by show 0 < x₁.1 a (o i); rw [hx]; exact one_pos⟩
  exact ⟨_, fc_Sig a o _, fun x hx => h x hx, this.2⟩

/-- a point with positive coordinates in `N` is in the interior modulo the span of the cone -/
theorem int_of (h4 : T4 A) (s : A.V) (o : B ≃ A.I s) (N : B → Prop) {x : A.X} (hx : ∀ i, N i → 0 < x.1 s (o i)) : qt A (fc A s o N) x ∈ interior (qt A (fc A s o N) '' sig A s) := by
  classical
  obtain ⟨y, hy⟩ := pt s o fun i => if N i then (0 : ℝ) else 1
  have hN : ∀ i, y.1 s (o i) = 0 ↔ N i := fun i => by rw [hy]; split_ifs with h <;> simp [h]
  have := cell_of h4 s o (x, y) fun i => ⟨by show 0 ≤ y.1 s (o i); rw [hy]; split_ifs; exacts [le_rfl, zero_le_one], fun h => hx i ((hN i).1 h)⟩
  rw [show fc A s o (fun i => (x, y).2.1 s (o i) = 0) = fc A s o N from fc_congr s o hN] at this
  exact this.1

theorem mutT_fix (v : Matrix B B ℝ) {k : B} {w : B → ℝ} (h : w k = 0) : mutT v k w = w := by
  funext j
  unfold CLCHART.mutT
  split_ifs with h1
  · rw [h1, h, neg_zero]
  · rw [h]; simp
  · rw [h]; simp

theorem neg_pos {v₀ v : Matrix B B ℝ} {z : B → ℂ} {φ : (B → ℝ) → (B → ℝ)} {g : Matrix B B ℝ} (h : NegCh v₀ z v φ g) : PosCh v₀ v φ g := by
  induction h with
  | base => exact .base
  | step k _ h1 _ ih => exact .step k ih h1

/-- **THE LABELS IN `N`** (step (f) of the hand proof): if each positive class with a positive coefficient outside `N` has its charge above the real axis, a chain below the charges tilts only at labels in `N`; the rows of the labels in `N` live on `N`, the other rows only grow, and
the coordinate change fixes the vectors that vanish on `N` -/
theorem labels {v₀ v : Matrix B B ℝ} {z : B → ℂ} {φ : (B → ℝ) → (B → ℝ)} {g : Matrix B B ℝ} {N : B → Prop}
    (hF : ∀ v φ g, PosCh v₀ v φ g → ∀ k, (∀ j, 0 ≤ g k j) → (∃ j, ¬ N j ∧ 0 < g k j) → 0 < (zr g z k).im) (h : NegCh v₀ z v φ g) :
    (∀ i, N i → ∀ j, ¬ N j → g i j = 0) ∧ (∀ i, ¬ N i → ∀ j, (if i = j then (1 : ℝ) else 0) ≤ g i j) ∧ ∀ x : B → ℝ, (∀ i, N i → x i = 0) → φ x = x := by
  induction h with
  | base => exact ⟨fun i hi j hj => Matrix.one_apply_ne fun h => hj (h ▸ hi), fun i _ j => (Matrix.one_apply (i := i) (j := j)).ge, fun _ _ => rfl⟩
  | @step v φ g k h0 h1 h2 ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have hz : ∀ j, ¬ N j → g k j = 0 := fun j hj => by
      by_contra h
      exact absurd h2 (hF v φ g (neg_pos h0) k h1 ⟨j, hj, lt_of_le_of_ne (h1 j) (Ne.symm h)⟩).not_gt
    have hk : N k := by
      by_contra h
      have := i2 k h k
      rw [ite_eq_left rfl, hz k h] at this
      exact absurd this (by norm_num)
    refine ⟨fun i hi j hj => ?_, fun i hi j => ?_, fun x hx => ?_⟩
    · unfold tiltC; split_ifs
      · rw [hz j hj, neg_zero]
      · rw [i1 i hi j hj, hz j hj, mul_zero, add_zero]
    · have hik : i ≠ k := fun h => hi (h ▸ hk)
      unfold tiltC; rw [ite_eq_right hik]
      exact (i2 i hi j).trans (le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (h1 j)))
    · show mutT v k (φ x) = x
      rw [i3 x hx]; exact mutT_fix v (hx k hk)

/-- **THE POINT AND THE VALUE** (steps (g), (h) of the hand proof) -/
theorem value (h4 : T4 A) (h7 : ∀ a s : A.V, ∃! μ, IsMu A (sig A s) a s μ) (hG : Glue1 A) {v₀ : Matrix B B ℝ} {q : A.X → B → ℝ} {s : A.V} {o : B ≃ A.I s} (hq : ∀ x i, q x i = x.1 s (o i)) (hv : ∀ i j, v₀ i j = A.v s (o i) (o j))
    {N : B → Prop} {w : A.X × A.X → A.I s → ℂ} (hw : IsVarpi A s (fc A s o N) w) {z : B → ℂ} (hN : ∀ i, N i → 0 < (z i).re)
    (hF : ∀ v φ g, PosCh v₀ v φ g → ∀ k, (∀ j, 0 ≤ g k j) → (∃ j, ¬ N j ∧ 0 < g k j) → 0 < (zr g z k).im) {v : Matrix B B ℝ} {φ : (B → ℝ) → (B → ℝ)} {g : Matrix B B ℝ} (h : NegCh v₀ z v φ g)
    (hH : ∀ i, zr g z i ∈ Hhalf) {p : A.X × A.X} (hp : ∀ i, φ (q p.1) i = (zr g z i).re ∧ φ (q p.2) i = (zr g z i).im) : p ∈ U A (sig A s) (fc A s o N) ∧ ∀ i, w p (o i) = z i := by
  classical
  obtain ⟨l1, l2, l3⟩ := labels hF h
  obtain ⟨-, hlin⟩ := posLin v₀ v φ g (neg_pos h)
  obtain ⟨a, o', ha, -⟩ := pos_seed (A := A) (q := q) ⟨s, o, hq, hv⟩ (neg_pos h)
  replace ha : ∀ x i, x.1 a (o' i) = φ (q x) i := fun x i => (ha x i).symm
  have hoff : ∀ i, ¬ N i → 0 < (zr g z i).im := fun i hi => hF v φ g (neg_pos h) i (fun j => le_trans (by split_ifs; exacts [zero_le_one, le_rfl]) (l2 i hi j))
    ⟨i, hi, lt_of_lt_of_le one_pos (by have := l2 i hi i; rwa [ite_eq_left rfl] at this)⟩
  have hτ : ∀ x ∈ fc A s o N, ∀ i, x.1 a (o' i) = x.1 s (o i) := fun x hx i => by
    rw [ha, l3 (q x) fun j hj => by rw [hq]; exact hx.2 j hj, hq]
  have hsub : fc A s o N ⊆ sig A a := fun x hx => (mem_sg o').2 fun i => by rw [hτ x hx]; exact hx.1 _
  have hy : p.2 ∈ sig A a := (mem_sg o').2 fun i => by rw [ha, (hp i).2]; exact (half (hH i)).1
  have hl : ∀ x ∈ sig A s, ∀ i, x.1 a (o' i) = ∑ j, g i j * x.1 s (o j) := fun x hx i => by
    rw [ha, hlin (q x) (fun j => by rw [hq]; exact hx _)]; exact Finset.sum_congr rfl fun j _ => by rw [hq]
  have h1 : p.2 ∈ star0 A (fc A s o N) := star_of h4 a o' hy fun x hx => ⟨hsub hx, fun i hi => by
    rw [hτ x hx]
    refine hx.2 i ?_
    by_contra h
    rw [ha, (hp i).2] at hi
    exact absurd hi (hoff i h).ne'⟩
  have hspn0 : ∀ u : A.I a → ℝ, (∀ i, 0 ≤ u (o' i)) → (∀ i, N i → u (o' i) = 0) → u ∈ spn A a (fc A s o N) := fun u hu hu' => by
    obtain ⟨x, hx⟩ := pt s o fun i => u (o' i)
    have hx' : x ∈ fc A s o N := ⟨(mem_sg o).2 fun i => by rw [hx]; exact hu i, fun i hi => by rw [hx]; exact hu' i hi⟩
    refine Submodule.subset_span ⟨x, hx', funext (o'.surjective.forall.2 fun i => (hτ x hx' i).trans (hx i))⟩
  have hspn : ∀ u : A.I a → ℝ, (∀ i, N i → u (o' i) = 0) → u ∈ spn A a (fc A s o N) := fun u hu => by
    have : u = (fun i => max (u i) 0) - fun i => max (-u i) 0 := funext fun i => (max_zero_sub_eq_self (u i)).symm
    rw [this]
    exact Submodule.sub_mem _ (hspn0 _ (fun i => le_max_right _ _) fun i hi => by rw [hu i hi, max_self]) (hspn0 _ (fun i => le_max_right _ _) fun i hi => by rw [hu i hi, neg_zero, max_self])
  obtain ⟨x₀, hx₀⟩ := pt s o fun i => if N i then (z i).re else 0
  have hx₀s : x₀ ∈ sig A s := (mem_sg o).2 fun i => by rw [hx₀]; split_ifs with hi; exacts [(hN i hi).le, le_rfl]
  have h2 : qt A (fc A s o N) p.1 ∈ interior (qt A (fc A s o N) '' sig A s) := by
    rw [hG _ (fc_Sig s o N) a hsub p.1 x₀ (hspn _ fun i hi => ?_)]
    · exact int_of h4 s o N fun i hi => by rw [hx₀, ite_eq_left hi]; exact hN i hi
    · show p.1.1 a (o' i) - x₀.1 a (o' i) = 0
      rw [ha, (hp i).1, hl x₀ hx₀s, zr_re, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx₀]; split_ifs with hj
      · rfl
      · rw [l1 i hi j hj, zero_mul, zero_mul]
  refine ⟨⟨h2, h1⟩, ?_⟩
  obtain ⟨μ, hμ, -⟩ := h7 a s
  have hμ0 : ∀ (u : B → ℝ) (t : A.I a → ℝ), (∀ i, 0 ≤ u i) → (∀ i, t (o' i) = ∑ j, g i j * u j) → ∀ i, μ t (o i) = u i := fun u t hu ht i => by
    obtain ⟨x, hx⟩ := pt s o u
    have hxs : x ∈ sig A s := (mem_sg o).2 fun i => by rw [hx]; exact hu i
    have : t = x.1 a := funext (o'.surjective.forall.2 fun i => by rw [ht, hl x hxs]; exact Finset.sum_congr rfl fun j _ => by rw [hx])
    rw [this, hμ _ ⟨x, hxs, rfl⟩, ← x.2 a s, hx]
  have hμ1 : ∀ (u : B → ℝ) (t : A.I a → ℝ), (∀ i, t (o' i) = ∑ j, g i j * u j) → ∀ i, μ t (o i) = u i := fun u t ht i => by
    let t₁ : (B → ℝ) → A.I a → ℝ := fun u j => ∑ l, g (o'.symm j) l * u l
    have h3 : ∀ u i, t₁ u (o' i) = ∑ j, g i j * u j := fun u i => by show ∑ l, g (o'.symm (o' i)) l * u l = _; rw [o'.symm_apply_apply]
    have h5 : t = t₁ (fun i => max (u i) 0) - t₁ fun i => max (-u i) 0 := funext (o'.surjective.forall.2 fun i => by
      rw [Pi.sub_apply, h3, h3, ht, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← mul_sub, max_zero_sub_eq_self])
    rw [h5, map_sub, Pi.sub_apply, hμ0 _ _ (fun i => le_max_right _ _) (h3 _), hμ0 _ _ (fun i => le_max_right _ _) (h3 _)]
    exact max_zero_sub_eq_self (u i)
  intro i
  rw [hw.2 a hsub μ hμ p ⟨h2, h1⟩ hy]
  have r1 : (fun j => (phS A a p j).re) = p.1.1 a := funext fun j => by simp [phS]
  have r2 : (fun j => (phS A a p j).im) = p.2.1 a := funext fun j => by simp [phS]
  show ((μ (fun j => (phS A a p j).re) (o i) : ℝ) : ℂ) + ((μ (fun j => (phS A a p j).im) (o i) : ℝ) : ℂ) * Complex.I = z i
  rw [r1, r2, hμ1 (fun j => (z j).re) _ (fun i => by rw [ha, (hp i).1, zr_re]), hμ1 (fun j => (z j).im) _ (fun i => by rw [ha, (hp i).2, zr_im])]
  exact Complex.re_add_im (z i)

/-- **THE NEIGHBOURHOOD** (choice 4 of the hand proof): finitely many open conditions -/
theorem nbhd {v₀ : Matrix B B ℝ} (hfin : {p : Matrix B B ℝ × Matrix B B ℝ | ∃ φ, PosCh v₀ p.1 φ p.2}.Finite) {z : B → ℂ} (hz : ∀ i, z i ∈ Hhalf) :
    ∀ᶠ z' in 𝓝 z, (∀ i, (z i).im = 0 → 0 < (z' i).re) ∧ ∀ v φ g, PosCh v₀ v φ g → ∀ k, (∀ j, 0 ≤ g k j) → (∃ j, ¬ (z j).im = 0 ∧ 0 < g k j) → 0 < (zr g z' k).im := by
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ i, (z i).im = 0 → 0 < (z' i).re := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : (z i).im = 0
    · filter_upwards [((Complex.continuous_re.comp (continuous_apply i)).tendsto z).eventually (lt_mem_nhds ((half (hz i)).2 hi))] with z' h _ using h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hi
  have h2 : ∀ᶠ z' in 𝓝 z, ∀ p ∈ {p : Matrix B B ℝ × Matrix B B ℝ | ∃ φ, PosCh v₀ p.1 φ p.2}, ∀ k, (∀ j, 0 ≤ p.2 k j) → (∃ j, ¬ (z j).im = 0 ∧ 0 < p.2 k j) → 0 < (zr p.2 z' k).im := by
    refine (Filter.eventually_all_finite hfin).2 fun p _ => Filter.eventually_all.2 fun k => ?_
    by_cases h : (∀ j, 0 ≤ p.2 k j) ∧ ∃ j, ¬ (z j).im = 0 ∧ 0 < p.2 k j
    · obtain ⟨h3, j, hj, h5⟩ := h
      have h6 : 0 < (zr p.2 z k).im := by
        rw [zr_im]
        exact Finset.sum_pos' (fun i _ => mul_nonneg (h3 i) (half (hz i)).1) ⟨j, Finset.mem_univ j, mul_pos h5 (lt_of_le_of_ne (half (hz j)).1 (Ne.symm hj))⟩
      have h7 : Continuous fun z' : B → ℂ => (zr p.2 z' k).im := by unfold zr; fun_prop
      filter_upwards [(h7.tendsto z).eventually (lt_mem_nhds h6)] with z' h _ _ using h
    · exact Filter.Eventually.of_forall fun _ a b => absurd ⟨a, b⟩ h
  filter_upwards [h1, h2] with z' a b
  exact ⟨a, fun v φ g h => b (v, g) ⟨φ, h⟩⟩

/-- **G9, THE TROPICAL PART.** -/
theorem cells_trop (h4 : T4 A) (h7 : ∀ a s : A.V, ∃! μ, IsMu A (sig A s) a s μ) (hG : Glue1 A) (hfin : PosFin B A) : CellTrop B A := by
  intro v₀ q s o hq hv z hz
  refine ⟨fc_Sig s o _, fc_sub s o _, fun p hp => ?_, fun w hw => ?_⟩
  · have := cell_of h4 s o p fun i => by rw [(hp i).1, (hp i).2]; exact half (hz i)
    rwa [show fc A s o (fun i => p.2.1 s (o i) = 0) = fc A s o fun i => (z i).im = 0 from fc_congr s o fun i => by rw [(hp i).2]] at this
  · filter_upwards [nbhd (hfin v₀ q ⟨s, o, hq, hv⟩) hz] with z' h v φ g hc hH p hp
    exact value h4 h7 hG hq hv hw h.1 h.2 hc hH hp

end Trop

end Part1

section Part2

open CLCHART (TropAtlas mutM mutT Hhalf)

open STABZ

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open scoped ZeroObject

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- the largest and the smallest phases for `σ` and `τ` of each nonzero object differ by less than `α` -/
def Near (α : ℝ) (σ τ : Cond C) : Prop := ∀ E : C, ¬ IsZero E → ∀ l l', HN σ.P E l → HN τ.P E l' → |top l - top l'| < α ∧ |bot l - bot l'| < α

variable {σ τ : Cond C}

theorem top_le {E : C} (hE : ¬ IsZero E) {l l' : List (ℝ × C)} (h : HN σ.P E l) (h' : HN σ.P E l') : top l ≤ top l' := by
  by_contra hlt
  obtain ⟨X, f, hX, hf⟩ := hom_top h (hn_ne h hE)
  exact hf (hom_zero h' hX (fun p hp => (hn_bd h' p hp).2.trans_lt (not_le.1 hlt)) f)

theorem bot_le {E : C} (hE : ¬ IsZero E) {l l' : List (ℝ × C)} (h : HN σ.P E l) (h' : HN σ.P E l') : bot l' ≤ bot l := by
  obtain ⟨p, hp, h1⟩ := bot_mem h (hn_ne h hE)
  rw [← h1]
  exact hn_ge h (bot l') (fun F hF => Ph.hz (I := Set.Ici (bot l')) (fun a ha b hb => lt_of_lt_of_le hb ha) (hn_ph h' fun p hp => (hn_bd h' p hp).1) hF) p hp

/-- a small ball of the generalized metric is near in this sense (also at its centre) -/
theorem near_of_ball {α : ℝ} (hα : 0 < α) (h : τ ∈ Bl σ (ENNReal.ofReal α)) : Near α σ τ := by
  intro E hE l l' hl hl'
  rcases h with rfl | h
  · rw [le_antisymm (top_le hE hl hl') (top_le hE hl' hl), le_antisymm (bot_le hE hl' hl) (bot_le hE hl hl'), sub_self, sub_self, abs_zero]
    exact ⟨hα, hα⟩
  · have h1 : ENNReal.ofReal (max (max |top l - top l'| |bot l - bot l'|) |Real.log (mass σ l / mass τ l')|) ≤ dst σ τ :=
      le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le l (le_iSup_of_le l' (le_iSup_of_le hl (le_iSup_of_le hl' le_rfl)))))
    have h2 := (ENNReal.ofReal_lt_ofReal_iff hα).1 (h1.trans_lt h)
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt h2, ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h2⟩

/-- an additive function on the extensions of a class, with values in a set that is closed under sums -/
theorem ext_mem {G : Type*} [AddCommGroup G] {ξ : C → G} (hξ : Addv ξ) {K : Set G} (hK : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) {Q : C → Prop} (h : ∀ E, Q E → IsZero E ∨ ξ E ∈ K) {E : C} (hE : ExtCl Q E) :
    IsZero E ∨ ξ E ∈ K := by
  refine ExtCl.ind (R := fun E => IsZero E ∨ ξ E ∈ K) (fun _ => .inl) h ?_ hE
  rintro A E D t (hA | hA) (hD | hD)
  · obtain ⟨e⟩ := t.iso₁₂ hD
    exact .inl (hA.of_iso e.symm)
  · exact .inr (by rw [hξ.tri t, hξ.zero hA, zero_add]; exact hD)
  · exact .inr (by rw [hξ.tri t, hξ.zero hD, add_zero]; exact hA)
  · exact .inr (by rw [hξ.tri t]; exact hK _ hA _ hD)

theorem ch_im {m φ : ℝ} : ((m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)).im = m * Real.sin (Real.pi * φ) := by
  rw [Complex.im_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem ch_re {m φ : ℝ} : ((m : ℂ) * Complex.exp (Real.pi * φ * Complex.I)).re = m * Real.cos (Real.pi * φ) := by
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- step (a) of the hand proof: the charge of a nonzero object with all phases in `[0,1)` is in the half plane -/
theorem half_of {E : C} (hE : ¬ IsZero E) (h : Hc σ E) : σ.Z E ∈ Hhalf := by
  obtain ⟨l, h1, h2⟩ := h
  refine (ext_mem (ξ := σ.Z) σ.add (K := Hhalf) (fun a ha b hb => ?_) ?_ (hn_ph (I := Set.Ico 0 1) h1 h2)).resolve_left hE
  · rw [← Complex.re_add_im a, CLCHART.mem_Hhalf] at ha
    rw [← Complex.re_add_im b, CLCHART.mem_Hhalf] at hb
    rw [← Complex.re_add_im (a + b), CLCHART.mem_Hhalf, Complex.add_im, Complex.add_re]
    rcases ha with ha | ⟨ha, ha'⟩ <;> rcases hb with hb | ⟨hb, hb'⟩
    · exact .inl (add_pos ha hb)
    · exact .inl (by rw [hb, add_zero]; exact ha)
    · exact .inl (by rw [ha, zero_add]; exact hb)
    · exact .inr ⟨by rw [ha, hb, add_zero], add_pos ha' hb'⟩
  · rintro F ⟨φ, ⟨h3, h4⟩, h5⟩
    by_cases hF : IsZero F
    · exact .inl hF
    obtain ⟨m, hm, h6⟩ := σ.charge h5 hF
    refine .inr ?_
    rw [← Complex.re_add_im (σ.Z F), CLCHART.mem_Hhalf, h6, ch_im, ch_re]
    rcases h3.eq_or_lt with h3 | h3
    · subst h3; exact .inr ⟨by simp, by simpa using hm⟩
    · exact .inl (mul_pos hm (sin_pos' h3 h4))

/-- step (e): the charge of a nonzero object with all phases in `(-1,0)` is below the real axis -/
theorem low_of {E : C} (hE : ¬ IsZero E) (h : Ph σ (Set.Ioo (-1) 0) E) : (σ.Z E).im < 0 := by
  refine (ext_mem (ξ := σ.Z) σ.add (K := {z | z.im < 0}) (fun a ha b hb => ?_) ?_ h).resolve_left hE
  · show (a + b).im < 0
    rw [Complex.add_im]; exact add_neg ha hb
  · rintro F ⟨φ, ⟨h3, h4⟩, h5⟩
    by_cases hF : IsZero F
    · exact .inl hF
    obtain ⟨m, hm, h6⟩ := σ.charge h5 hF
    refine .inr ?_
    show (σ.Z F).im < 0
    rw [h6, ch_im]; exact mul_neg_of_pos_of_neg hm (sin_neg' h3 h4)

/-- **THE GAP OF THE PHASES** (step (c), choice 3 of the hand proof): if the heart of `σ` is generated by finitely many simple objects, no semistable object has a phase in `(-α, 0)`, for some `α` in `(0,1)` -/
theorem gap {B : Type*} [Finite B] {Y : B → C} (hS : ∀ E, Hrt Y E ↔ Hc σ E) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ φ E, σ.P φ E → ¬ IsZero E → -1 < φ → φ < 0 → φ ≤ -α := by
  choose l h1 h2 using fun i => (hS (Y i)).1 (hrt_gen Y i)
  have h3 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ i, ∀ p ∈ {p | p ∈ l i}, p.1 < t := Filter.eventually_all.2 fun i => (Filter.eventually_all_finite (List.finite_toSet (l i))).2 fun p hp =>
    nhdsWithin_le_nhds (lt_mem_nhds (h2 i p hp).2)
  have h4 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 / 2 < t := nhdsWithin_le_nhds (lt_mem_nhds (by norm_num))
  obtain ⟨t, ht, ht', ht1⟩ := (h3.and (h4.and self_mem_nhdsWithin)).exists
  have ht1 : t < 1 := ht1
  refine ⟨1 - t, by linarith, by linarith, fun φ E hφ hE h5 h6 => ?_⟩
  have hadd : Addv fun E => imr t (σ.Z E) := fun T hT => by
    show imr t (σ.Z T.obj₂) = imr t (σ.Z T.obj₁) + imr t (σ.Z T.obj₃)
    rw [σ.add T hT]; unfold imr; rw [add_mul, Complex.add_im]
  have hE' : ¬ IsZero (E⟦(1:ℤ)⟧) := fun h => hE ((isZero_shift 1).1 h)
  have h7 : Hrt Y (E⟦(1:ℤ)⟧) := (hS _).2 ⟨_, hn_one (σ.shift.2 hφ) hE', fun p hp => by rw [List.mem_singleton.1 hp]; exact ⟨by linarith, by linarith⟩⟩
  have hK : ∀ a ∈ {x : ℝ | x ≤ 0}, ∀ b ∈ {x : ℝ | x ≤ 0}, a + b ∈ {x : ℝ | x ≤ 0} := fun a ha b hb => add_nonpos (show a ≤ 0 from ha) (show b ≤ 0 from hb)
  have h8 : imr t (σ.Z (E⟦(1:ℤ)⟧)) ≤ 0 := by
    refine (ext_mem hadd hK (fun F hF => ?_) h7).resolve_left hE'
    obtain ⟨i, ⟨e⟩⟩ := hF
    have h9 : Ph σ (Set.Ico 0 t) (Y i) := hn_ph (h1 i) fun p hp => ⟨(h2 i p hp).1, ht i p hp⟩
    refine (ext_mem hadd hK (fun G hG => ?_) h9).imp (fun h => h.of_iso e) fun h => by rw [hadd.iso e]; exact h
    obtain ⟨ψ, ⟨h10, h11⟩, h12⟩ := hG
    by_cases hG0 : IsZero G
    · exact .inl hG0
    obtain ⟨m, hm, h13⟩ := imr_P t h12 hG0
    refine .inr ?_
    show imr t (σ.Z G) ≤ 0
    rw [h13]; exact (mul_neg_of_pos_of_neg hm (sin_neg' (by linarith) (by linarith))).le
  by_contra h9
  obtain ⟨m, hm, h13⟩ := imr_P t (σ.shift.2 hφ) hE'
  rw [h13] at h8
  exact absurd h8 (not_le.2 (mul_pos hm (sin_pos' (by linarith) (by linarith))))

/-- **THE INTERVAL** (step (d) of the hand proof) -/
theorem itv_near {B : Type*} {Y : B → C} {α : ℝ} (hα : α < 1) (hg : ∀ φ E, σ.P φ E → ¬ IsZero E → -1 < φ → φ < 0 → φ ≤ -α) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (hτ : IsExtCl (Uc τ)) (hn : Near α σ τ) :
    (∀ E, Up Y 1 E → Uc τ E) ∧ ∀ E, Uc τ E → Up Y 0 E := by
  constructor
  · intro E hE
    refine hτ.up_le (fun i n hn1 => ?_) hE
    have h1 : Ph σ (Set.Ici 1) ((Y i)⟦n⟧) := Ph.shift (I := Set.Ici 0) n (fun a ha => by
      have := Set.mem_Ici.1 ha; have h : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      rw [Set.mem_Ici]; linarith) ((uc_iff _).1 ((hU _).2 (up_gen Y i)))
    by_cases h0 : IsZero ((Y i)⟦n⟧)
    · exact hτ.isZero h0
    obtain ⟨l, hl⟩ := σ.hn ((Y i)⟦n⟧)
    obtain ⟨l', hl'⟩ := τ.hn ((Y i)⟦n⟧)
    obtain ⟨p, hp, h2⟩ := bot_mem hl (hn_ne hl h0)
    have h3 : 1 ≤ bot l := h2 ▸ hn_ge hl 1 (fun F hF => Ph.hz (fun a ha b hb => lt_of_lt_of_le hb ha) h1 hF) p hp
    have h4 := (abs_lt.1 (hn _ h0 l l' hl hl').2).2
    exact ⟨l', hl', fun p hp => by have := (hn_bd hl' p hp).1; linarith⟩
  · rintro E ⟨l', hl', h1⟩
    by_cases h0 : IsZero E
    · exact (isExtCl_up Y 0).isZero h0
    obtain ⟨l, hl⟩ := σ.hn E
    refine (hU E).1 ⟨l, hl, fun p hp => ?_⟩
    obtain ⟨p', hp', h2⟩ := bot_mem hl' (hn_ne hl' h0)
    have h3 : 0 ≤ bot l' := h2 ▸ h1 p' hp'
    have h4 := (abs_lt.1 (hn _ h0 l l' hl hl').2).1
    have h5 := (hn_bd hl p hp).1
    by_contra h6
    obtain ⟨h7, h8⟩ := hn_mem hl p hp
    have := hg p.1 p.2 h7 h8 (by linarith) (not_le.1 h6)
    linarith

/-- step (e) of the hand proof: an object with `σ`-phases `≥ 0` that gets no map from the objects with `τ`-phases `≥ 0` has a charge below the real axis for `τ` -/
theorem low_near {α : ℝ} (hα : α < 1) (hn : Near α σ τ) {T : C} (hT0 : ¬ IsZero T) (hT : Uc σ T) (h : ∀ E, Uc τ E → ∀ f : E ⟶ T, f = 0) : (τ.Z T).im < 0 := by
  obtain ⟨l, hl, h1⟩ := hT
  obtain ⟨l', hl'⟩ := τ.hn T
  obtain ⟨p, hp, h2⟩ := bot_mem hl (hn_ne hl hT0)
  have h3 : 0 ≤ bot l := h2 ▸ h1 p hp
  have h4 := (abs_lt.1 (hn _ hT0 l l' hl hl').2).2
  refine low_of hT0 (hn_ph hl' fun p hp => ⟨?_, hn_lt hl' 0 (fun F hF => h F ((uc_iff F).2 hF)) p hp⟩)
  have := (hn_bd hl' p hp).1
  linarith

theorem exp_near {ψ φ ε : ℝ} (h : |ψ - φ| ≤ ε) : ‖Complex.exp (Real.pi * ψ * Complex.I) - Complex.exp (Real.pi * φ * Complex.I)‖ ≤ Real.pi * ε := by
  have h1 : Complex.exp (Real.pi * ψ * Complex.I) = Complex.exp (Real.pi * φ * Complex.I) * Complex.exp (Complex.I * ((Real.pi * (ψ - φ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ‖Complex.exp (Real.pi * φ * Complex.I)‖ = 1 := by rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, show ∀ a b : ℂ, a * b - a = a * (b - 1) from fun a b => by ring, norm_mul, h2, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left h Real.pi_pos.le

theorem sum_near (e : ℂ) (ε : ℝ) : ∀ l : List ℂ, (∀ z ∈ l, ‖z - ‖z‖ * e‖ ≤ ‖z‖ * ε) → ‖l.sum - ((l.map fun z => ‖z‖).sum : ℝ) * e‖ ≤ (l.map fun z => ‖z‖).sum * ε
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a List.mem_cons_self
    have h2 := sum_near e ε l fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    have h3 : a + l.sum - ((‖a‖ + (l.map fun z => ‖z‖).sum : ℝ) : ℂ) * e = (a - ‖a‖ * e) + (l.sum - ((l.map fun z => ‖z‖).sum : ℝ) * e) := by push_cast; ring
    rw [h3, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- the estimate for a semistable object -/
theorem Z_near {ε : ℝ} (hε : 0 < ε) (h : dst σ τ < ENNReal.ofReal ε) {φ : ℝ} {A : C} (hA : σ.P φ A) (hA0 : ¬ IsZero A) :
    ‖τ.Z A - σ.Z A‖ ≤ ‖σ.Z A‖ * (Real.exp ε * (Real.pi * ε) + (Real.exp ε - 1)) := by
  obtain ⟨l', hl'⟩ := τ.hn A
  have hl := hn_one hA hA0
  have h1 : ENNReal.ofReal (max (max |top [(φ, A)] - top l'| |bot [(φ, A)] - bot l'|) |Real.log (mass σ [(φ, A)] / mass τ l')|) ≤ dst σ τ :=
    le_iSup_of_le A (le_iSup_of_le hA0 (le_iSup_of_le _ (le_iSup_of_le l' (le_iSup_of_le hl (le_iSup_of_le hl' le_rfl)))))
  have h2 := (ENNReal.ofReal_lt_ofReal_iff hε).1 (h1.trans_lt h)
  have h3 : |φ - top l'| < ε := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt h2
  have h4 : |φ - bot l'| < ε := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt h2
  have h5 : |Real.log (mass σ [(φ, A)] / mass τ l')| < ε := (le_max_right _ _).trans_lt h2
  have hm : mass σ [(φ, A)] = ‖σ.Z A‖ := by unfold mass; simp
  have hM := mass_pos hA0 hl
  have hM' := mass_pos hA0 hl'
  rw [hm] at h5 hM
  rw [Real.log_div hM.ne' hM'.ne'] at h5
  obtain ⟨h6, h7⟩ := abs_lt.1 h5
  have h8 : mass τ l' ≤ ‖σ.Z A‖ * Real.exp ε := by
    rw [← Real.exp_log hM', ← Real.exp_log hM, ← Real.exp_add, Real.exp_le_exp]; linarith
  have h9 : ‖σ.Z A‖ * Real.exp (-ε) ≤ mass τ l' := by
    rw [← Real.exp_log hM', ← Real.exp_log hM, ← Real.exp_add, Real.exp_le_exp]; linarith
  set e : ℂ := Complex.exp (Real.pi * φ * Complex.I) with he
  have hne : ‖e‖ = 1 := by rw [he, ← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  have h10 : σ.Z A = ‖σ.Z A‖ * e := by
    obtain ⟨m, hm0, h⟩ := σ.charge hA hA0
    rw [h, norm_mul, ← he, hne, mul_one, Complex.norm_real, Real.norm_of_nonneg hm0.le]
  have h11 : ‖τ.Z A - (mass τ l' : ℝ) * e‖ ≤ mass τ l' * (Real.pi * ε) := by
    have := sum_near e (Real.pi * ε) (l'.map fun p => τ.Z p.2) fun z hz => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      obtain ⟨a1, a2⟩ := hn_mem hl' p hp
      obtain ⟨m, hm0, h⟩ := τ.charge a1 a2
      have h' : ‖τ.Z p.2‖ = m := by
        rw [h, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hm0.le]
      rw [h', h, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0.le]
      refine mul_le_mul_of_nonneg_left (exp_near ?_) hm0.le
      have a3 := hn_bd hl' p hp
      have a4 := abs_lt.1 h3
      have a5 := abs_lt.1 h4
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [List.map_map] at this
    rw [hn_Z hl']
    exact this
  have h12 : ‖((mass τ l' : ℝ) : ℂ) * e - σ.Z A‖ ≤ ‖σ.Z A‖ * (Real.exp ε - 1) := by
    conv_lhs => rw [h10]
    rw [← sub_mul, norm_mul, hne, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have b1 := Real.add_one_le_exp ε
    have b2 := Real.add_one_le_exp (-ε)
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  calc ‖τ.Z A - σ.Z A‖ = ‖(τ.Z A - (mass τ l' : ℝ) * e) + (((mass τ l' : ℝ) : ℂ) * e - σ.Z A)‖ := by congr 1; ring
    _ ≤ mass τ l' * (Real.pi * ε) + ‖σ.Z A‖ * (Real.exp ε - 1) := (norm_add_le _ _).trans (add_le_add h11 h12)
    _ ≤ ‖σ.Z A‖ * Real.exp ε * (Real.pi * ε) + ‖σ.Z A‖ * (Real.exp ε - 1) := by gcongr
    _ = _ := by ring

theorem Z_tends_semi {φ : ℝ} {A : C} (hA : σ.P φ A) (hA0 : ¬ IsZero A) : Tendsto (fun τ : Cond C => τ.Z A) (𝓝 σ) (𝓝 (σ.Z A)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hc : Continuous fun ε : ℝ => ‖σ.Z A‖ * (Real.exp ε * (Real.pi * ε) + (Real.exp ε - 1)) := by fun_prop
  have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖σ.Z A‖ * (Real.exp ε * (Real.pi * ε) + (Real.exp ε - 1)) < δ :=
    nhdsWithin_le_nhds ((hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hδ)))
  obtain ⟨ε, h1, h2⟩ := (h0.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := h2
  filter_upwards [(bl_open σ (ENNReal.ofReal_pos.2 hε)).mem_nhds (Set.mem_insert _ _)] with τ hτ
  rcases hτ with rfl | hτ
  · rw [dist_self]; exact hδ
  · rw [dist_eq_norm]; exact (Z_near hε hτ hA hA0).trans_lt h1

/-- **The central charge `σ ↦ Z_σ(E)` of each object is continuous** (choice 4 of the hand proof) -/
theorem Z_cont (E : C) : Continuous fun σ : Cond C => σ.Z E := by
  refine continuous_iff_continuousAt.2 fun σ => ?_
  obtain ⟨l, hl⟩ := σ.hn E
  show Tendsto (fun τ : Cond C => τ.Z E) (𝓝 σ) (𝓝 (σ.Z E))
  induction hl with
  | nil h => exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun τ => (add_zero' σ.add h).trans (add_zero' τ.add h).symm)
  | snoc f g k h1 h2 h3 h4 h5 ih =>
    have : ∀ τ : Cond C, τ.Z _ = τ.Z _ + τ.Z _ := fun τ => τ.add _ h2
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
    simp only [this]
    exact ih.add (Z_tends_semi h3 h4)

end Gen

end

end Part2

section Part3

open CLCHART (TropAtlas mutM mutT Hhalf)

open BRCHART STABZ TROPICAL TROPCONF

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD

open INTERVAL (FCh vR G2a G3a repr_nonneg)

universe v u

section Gen

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- an additive function of the objects is a homomorphism on `K_0(C)` -/
theorem lift_ex {G : Type*} [AddCommGroup G] {ξ : C → G} (hξ : Addv ξ) : ∃ F : K0 C →+ G, ∀ E, F (cls E) = ξ E := by
  refine ⟨QuotientAddGroup.lift (SMCD.Rel C) (FreeAbelianGroup.lift ξ) ?_, fun E => ?_⟩
  · unfold SMCD.Rel
    rw [AddSubgroup.closure_le]
    rintro _ ⟨t, ht, rfl⟩
    show FreeAbelianGroup.lift ξ _ = 0
    rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hξ t ht]; abel
  · show FreeAbelianGroup.lift ξ (FreeAbelianGroup.of E) = ξ E
    exact FreeAbelianGroup.lift_apply_of _ _

variable {B : Type} [Fintype B] [DecidableEq B] {S Y : B → C}

/-- the class matrix of a collection `Z` in the basis `b` of `K_0(C)` -/
noncomputable def gm (b : Module.Basis B ℤ (K0 C)) (Z : B → C) : Matrix B B ℝ := fun i j => (b.repr (cls (Z i)) j : ℝ)

/-- the charges of `Z` from those of the basis -/
theorem zr_gm (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (Y i)) (τ : Cond C) (Z : B → C) (i : B) : zr (gm b Z) (fun j => τ.Z (Y j)) i = τ.Z (Z i) := by
  obtain ⟨F, hF⟩ := lift_ex (ξ := τ.Z) τ.add
  rw [← hF (Z i), ← b.sum_repr (cls (Z i)), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, hb, hF, zsmul_eq_mul]
  show (((b.repr (cls (Z i)) j : ℤ) : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_intCast]

variable [IsTriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ]

/-- **THE CHAIN TO `U_τ`** (step (e) of the hand proof): a chain of forward tilts from `Y` in the interval of `Y`, above `U_τ`, is a chain below the charges of `τ`; the coordinates follow it -/
theorem chain_neg {X : Type} (h2 : G2a S) (h3 : G3a S) (hY : Rch S Y) (b : Module.Basis B ℤ (K0 C)) (hb : ∀ i, b i = cls (Y i)) {σ τ : Cond C} {α : ℝ} (hα : α < 1) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (hn : Near α σ τ)
    {q : (B → C) → X → B → ℝ} (hq : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → ∀ x, q Y' x = mutT (vR Y) k (q Y x)) {Z : B → C} (hZ : FCh (fun Z' => Itv Y Z' ∧ ∀ E, Uc τ E → Up Z' 0 E) Y Z) :
    ∃ φ, NegCh (vR Y) (fun j => τ.Z (Y j)) (vR Z) φ (gm b Z) ∧ ∀ x, q Z x = φ (q Y x) := by
  induction hZ with
  | base _ =>
    have h1 : gm b Y = 1 := by
      funext i j
      unfold gm; rw [← hb, b.repr_self, Finsupp.single_apply, Matrix.one_apply]
      split_ifs <;> norm_num
    exact ⟨id, by rw [h1]; exact .base, fun _ => rfl⟩
  | @step Z Z' k hZ hk hI ih =>
    obtain ⟨φ, h4, h5⟩ := ih
    have hRZ := hZ.rch hY
    have hp : Hrt Y (Z k) := m5c Y Z Z' (h2 Y hY).1 (h2 Z hRZ).1 hZ.last.1 k hk hI.1
    obtain ⟨e1, e2, e3⟩ := h3 Z Z' k hRZ hk
    have h6 : gm b Z' = tiltC (vR Z) k (gm b Z) := by
      funext i j
      unfold gm tiltC
      split_ifs with hi
      · subst hi; rw [e1, map_neg, Finsupp.neg_apply, Int.cast_neg]
      · rw [e2 i hi, map_add, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        unfold vR; push_cast; rfl
    have h7 : (τ.Z (Z k)).im < 0 := low_near hα hn ((h2 Z hRZ).1.nz k) ((hU _).2 (hrt_up hp)) fun E hE => (Fwd.up_sub (h2 Z hRZ).1 hk (hI.2 E hE)).2
    refine ⟨mutT (vR Z) k ∘ φ, ?_, fun x => ?_⟩
    · rw [e3, h6]
      exact .step k h4 (fun j => Int.cast_nonneg (repr_nonneg b hb hp j)) (by rw [zr_gm b hb]; exact h7)
    · rw [hq Z Z' k hRZ hk, h5]; rfl

/-- G4 (b) alone (the second half of `INTERVAL.G4`): each extension class in the interval of a reachable `Y` is reached by forward tilts above it -/
def G4b (S : B → C) : Prop := ∀ Y, Rch S Y → ∀ U : C → Prop, IsExtCl U → (∀ E, Up Y 1 E → U E) → (∀ E, U E → Up Y 0 E) →
  ∃ Z, FCh (fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E) Y Z ∧ ∀ E, U E ↔ Up Z 0 E

/-- **G9, steps 1 to 5, for a general category.** `C` is a `ℂ`-linear triangulated category with `K_0(C)` free of rank `|B|`, `S` a family with G2 (a), G3 (a), G4 (b); `A` an exchange graph with the tropical part `CellTrop`; `q_Y` coordinates on `X` with the tilt rule (b) of G6; `pt σ ∈ X × X` a point with the
coordinates `Re Z_σ(Y i)`, `Im Z_σ(Y i)` for each reachable `Y` with `U_σ = Up Y 0` (the clause of G8). Then for each `σ`, each such `Y` and each vertex `s` with names `o` at which `q_Y` is the chart and `vM Y` the matrix: with `τ = {x ∈ σ^s | x_i = 0 where Im Z_σ(Y i) = 0}`,
`τ` is a cone of the fan, `pt σ ∈ F(σ^s, τ)`, and for each `w = ϖ(σ^s, τ)` and all `σ'` near `σ`: `pt σ' ∈ U(σ^s, τ)` and `w(pt σ')_i = Z_σ'(Y i)`. -/
theorem cells_gen (hK : Nonempty (Module.Basis B ℤ (K0 C))) (h2 : G2a S) (h3 : G3a S) (h4 : G4b S) {A : TropAtlas} (hA : CellTrop B A) {q : (B → C) → A.X → B → ℝ}
    (hq : ∀ Y Y' k, Rch S Y → Fwd Y k Y' → ∀ x, q Y' x = mutT (vR Y) k (q Y x)) {pt : Cond C → A.X × A.X}
    (hpt : ∀ σ Y, Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → ∀ i, q Y (pt σ).1 i = (σ.Z (Y i)).re ∧ q Y (pt σ).2 i = (σ.Z (Y i)).im)
    (σ : Cond C) (Y : B → C) (hY : Rch S Y) (hU : ∀ E, Uc σ E ↔ Up Y 0 E) (s : A.V) (o : B ≃ A.I s) (h1 : ∀ x i, q Y x i = x.1 s (o i)) (hv : ∀ i j, vR Y i j = A.v s (o i) (o j)) :
    fc A s o (fun i => (σ.Z (Y i)).im = 0) ∈ Sig A ∧ fc A s o (fun i => (σ.Z (Y i)).im = 0) ⊆ sig A s ∧ pt σ ∈ Fcell A (sig A s) (fc A s o fun i => (σ.Z (Y i)).im = 0) ∧
      ∀ w, IsVarpi A s (fc A s o fun i => (σ.Z (Y i)).im = 0) w → ∀ᶠ σ' in 𝓝 σ, pt σ' ∈ U A (sig A s) (fc A s o fun i => (σ.Z (Y i)).im = 0) ∧ ∀ i, w (pt σ') (o i) = σ'.Z (Y i) := by
  have hSY : SMC Y := (h2 Y hY).1
  have hS : ∀ E, Hrt Y E ↔ Hc σ E := (s2 σ).2.2.2 Y hSY hU
  obtain ⟨c1, c2, c3, c4⟩ := hA (vR Y) (q Y) s o h1 hv (fun i => σ.Z (Y i)) fun i => half_of (hSY.nz i) ((hS _).1 (hrt_gen Y i))
  refine ⟨c1, c2, c3 (pt σ) fun i => by rw [← h1, ← h1]; exact hpt σ Y hY hU i, fun w hw => ?_⟩
  obtain ⟨α, a1, a2, a3⟩ := gap hS
  have hc : Tendsto (fun σ' : Cond C => fun i => σ'.Z (Y i)) (𝓝 σ) (𝓝 fun i => σ.Z (Y i)) := (continuous_pi fun i => Z_cont (Y i)).tendsto σ
  filter_upwards [hc.eventually (c4 w hw), (bl_open σ (ENNReal.ofReal_pos.2 a1)).mem_nhds (Set.mem_insert _ _)] with σ' d1 d2
  have hn := near_of_ball a1 d2
  obtain ⟨e1, e2⟩ := itv_near a2 a3 hU ((s2 (B := B) σ').1) hn
  obtain ⟨Z, f1, f2⟩ := h4 Y hY (Uc σ') (s2 (B := B) σ').1 e1 e2
  obtain ⟨b, hb⟩ := m1d hK.some Y hSY
  obtain ⟨φ, g1, g2⟩ := chain_neg h2 h3 hY b hb a2 hU hn hq f1
  have hZ : Rch S Z := f1.rch hY
  have hSZ : SMC Z := (h2 Z hZ).1
  exact d1 (vR Z) φ (gm b Z) g1 (fun i => by rw [zr_gm b hb]; exact half_of (hSZ.nz i) (((s2 σ').2.2.2 Z hSZ f2 _).1 (hrt_gen Z i))) (pt σ') fun i => by
    rw [← g2, ← g2, zr_gm b hb]; exact hpt σ' Z hZ f2 i

end Gen

end

end Part3

end CELLS
