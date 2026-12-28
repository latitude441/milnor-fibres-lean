/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.FermatFibBouquet

/-!
# Lemma 2.10, second sentence: the Milnor fibre of a good form is a finite `G`-CW complex up to `G`-homotopy

From the paper on parking complexes and Milnor fibres of reflection groups. Let `P` be a good form and `G = W × μ_D`. The space `{P = 1}` has the `G`-homotopy type of a finite `G`-CW complex. The first sentence of the lemma is `MilnorFibres.GoodForms.halfspace`.

HAND PROOF. By `level` the space `{P = 1}` is `G`-homotopy equivalent to the realization of a finite complex `L` on which `G` acts by permutations of the vertices: `{P = 1}` is `G`-homotopy equivalent to `U = {Re P > 0}`, and `cone` applies to `f = Re P` in an invariant inner product; `f` has no
critical point off `0`, because `Re dP_x = 0` gives `dP_x = 0`. The steps: `cone` compares `{f > 0}` with a region `{F > 0}`, `F(x) = f(x) - e(1 + |x|^(2D))`, whose closure is compact and whose boundary is regular; `region` pushes `{F > 0}` along the gradient into a finite union of balls that `G`
permutes; `nerve` compares a union of open convex sets with its nerve. The barycentric subdivision of `L` is a finite `G`-CW complex, and it is `G`-homotopy equivalent to `|L|`.

FIDELITY. `X` is a Hausdorff space with a finite CW structure and a cellular action (`N3LAT.NCW`: `G` permutes the cells, and the characteristic map of `g e` is `g` after that of `e`; so an element that keeps a cell fixes it pointwise). The proof of the paper cites Illman's theorem on smooth compact
`G`-manifolds; here no theorem is cited. The theorem holds for every good form of every degree `D ≠ 0`. No difference from the paper.

READER VERDICTS

* `level_cw`: STRONGER than the printed statement 2.10: Second statement: G-homotopy type of a finite G-CW complex; also for reducible W and any D that is not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
open Topology Module Set
open N3REC (Eqv GHo GEquiv GInv)
open HXP3T95HT (R)
namespace MilnorFibres.FiniteType

section Line
variable {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z]

/-- the homotopy along segments in an invariant set -/
theorem line_ho {A : Type} [TopologicalSpace A] [MulAction G A] {X : SubMulAction G Z} {f f' : C(A, X)} (h1 : Eqv G f) (h2 : Eqv G f')
    (h : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • (f a : Z) + u • (f' a : Z) ∈ X) : GHo G f f' := by
  refine ⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • (f p.2 : Z) + (p.1 : ℝ) • (f' p.2 : Z), h p.2 _ p.1.2⟩, ?_⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun g t x => Subtype.ext ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · simp
  · simp
  · change (1 - (t : ℝ)) • (f (g • x) : Z) + (t : ℝ) • (f' (g • x) : Z) = g • ((1 - (t : ℝ)) • (f x : Z) + (t : ℝ) • (f' x : Z))
    rw [h1, h2, smul_add, smul_comm g, smul_comm g]; rfl
end Line

section Nerve
variable {G : Type} [Group G] {I : Type} [Fintype I] [DecidableEq I] [MulAction G I]

theorem mem_R {L : Finset (Finset I)} {t : I → ℝ} (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i, t i = 1) {s : Finset I} (hs : s ∈ L) (h : ∀ i, i ∉ s → t i = 0) : t ∈ HXP3T95HW.Coord L :=
  N3REC.mem_co.2 ⟨h0, h1, s, hs, h⟩

/-- the homotopy along segments in the realization of a finite complex -/
theorem line_R {L : Finset (Finset I)} [GInv G L] {A : Type} [TopologicalSpace A] [MulAction G A] {f f' : C(A, R L)} (h1 : Eqv G f) (h2 : Eqv G f')
    (h : ∀ a, ∃ s ∈ L, ∀ i, i ∉ s → (f a).1 i = 0 ∧ (f' a).1 i = 0) : GHo G f f' := by
  have hm : ∀ p : unitInterval × A, (fun i => (1 - (p.1 : ℝ)) * (f p.2).1 i + (p.1 : ℝ) * (f' p.2).1 i) ∈ HXP3T95HW.Coord L := fun p => by
    obtain ⟨s, hs, h3⟩ := h p.2
    obtain ⟨a0, a1, -⟩ := N3REC.mem_co.1 (f p.2).2
    obtain ⟨b0, b1, -⟩ := N3REC.mem_co.1 (f' p.2).2
    refine mem_R (fun i => add_nonneg (mul_nonneg (by linarith [p.1.2.2]) (a0 i)) (mul_nonneg p.1.2.1 (b0 i))) ?_ hs fun i hi => by rw [(h3 i hi).1, (h3 i hi).2]; ring
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a1, b1]; ring
  refine ⟨⟨⟨fun p => ⟨_, hm p⟩, ?_⟩, fun x => Subtype.ext ?_, fun x => Subtype.ext ?_⟩, fun g t x => Subtype.ext ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have c1 : Continuous fun p : unitInterval × A => (f p.2).1 i := (continuous_apply i).comp (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
    have c2 : Continuous fun p : unitInterval × A => (f' p.2).1 i := (continuous_apply i).comp (continuous_subtype_val.comp (f'.continuous.comp continuous_snd))
    have c0 : Continuous fun p : unitInterval × A => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub c0).mul c1).add (c0.mul c2)
  · funext i; simp
  · funext i; simp
  · funext i
    change (1 - (t : ℝ)) * (f (g • x)).1 i + (t : ℝ) * (f' (g • x)).1 i = (1 - (t : ℝ)) * (f x).1 (g⁻¹ • i) + (t : ℝ) * (f' x).1 (g⁻¹ • i)
    rw [h1, h2]; rfl

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z]

/-- A step of the proof of `level`. Let a finite group G permute finitely many open convex sets {phi_i > 0} of a real representation. Their union X is G-homotopy equivalent to the realization of the finite complex L of the sets s of indices whose convex sets have a common point.
HAND PROOF. p : X -> |L| has the coordinates phi_i^+ / sum phi_j^+. For s in L choose a point c(s) in the intersection of its sets, with c(gs) = g c(s): take the mean over G. Let N be the number of the indices and e = 1/(N+1). Each point k of |L| has a coordinate larger than e. For a set s let l_s(k) be the product of the k_i, i in s, and of the (e - k_j)^+,
j not in s. If l_s(k) is not 0, then s is a subset of the support of k and contains all i with k_i > e. Let q(k) be the mean of the c(s) with the weights l_s(k); so q(k) is in the i-th set for each i with k_i > e. Then: (1) q p is homotopic to the identity on segments: x and q(p(x)) are both in the i-th set for an i with p(x)_i > e.
(2) p q is homotopic to the identity in two steps on segments of |L|. Let theta(k) have the coordinates (k_i - e)^+, normalized. The supports of k and theta(k) are in one simplex, and the support of theta(k) is in the support of p(q(k)). All maps commute with G.
FIDELITY. `R L` is the realization in barycentric coordinates with the action of G on the coordinates. -/
theorem nerve [Finite G] (φ : I → Z → ℝ) (hc : ∀ i, Continuous (φ i)) (hv : ∀ i, Convex ℝ {z | 0 < φ i z}) (he : ∀ (g : G) i z, φ (g • i) (g • z) = φ i z)
    (X : SubMulAction G Z) (hX : ∀ z, z ∈ X ↔ ∃ i, 0 < φ i z) :
    ∃ (L : Finset (Finset I)) (_ : GInv G L), F1.IsComplex L ∧ GEquiv G X (R L) := by
  classical
  let _ := Fintype.ofFinite G
  let L : Finset (Finset I) := Finset.univ.filter fun s => ∃ z : Z, ∀ i ∈ s, 0 < φ i z
  have mL : ∀ s, s ∈ L ↔ ∃ z : Z, ∀ i ∈ s, 0 < φ i z := fun s => by simp [L]
  have he' : ∀ (g : G) i z, φ i (g • z) = φ (g⁻¹ • i) z := fun g i z => by rw [← he g (g⁻¹ • i) z, smul_inv_smul]
  have hinv : GInv G L := ⟨fun g s hs => by
    obtain ⟨z, hz⟩ := (mL s).1 hs
    refine (mL _).2 ⟨g • z, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [he]; exact hz j hj⟩
  refine ⟨L, hinv, ⟨(mL _).2 ⟨0, fun i hi => absurd hi (Finset.notMem_empty i)⟩, fun s hs t ht => ?_⟩, ?_⟩
  · obtain ⟨z, hz⟩ := (mL s).1 hs
    exact (mL _).2 ⟨z, fun i hi => hz i (ht hi)⟩
  -- the centres
  have hc0 : ∀ s : Finset I, ∃ z : Z, s ∈ L → ∀ i ∈ s, 0 < φ i z := fun s => by
    by_cases hs : s ∈ L
    · obtain ⟨z, hz⟩ := (mL s).1 hs; exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose c0 hc0 using hc0
  let c : Finset I → Z := fun s => ∑ g : G, ((Fintype.card G : ℝ)⁻¹) • (g⁻¹ • c0 (s.image (g • ·)))
  have hcc : ∀ s ∈ L, ∀ i ∈ s, 0 < φ i (c s) := fun s hs i hi => by
    refine (hv i).sum_mem (fun _ _ => by positivity) (by simp [Finset.card_univ]) fun g _ => ?_
    show 0 < φ i (g⁻¹ • _)
    rw [he', inv_inv]
    exact hc0 _ (hinv.img g s hs) _ (Finset.mem_image_of_mem _ hi)
  have hce : ∀ (g : G) s, c (s.image (g • ·)) = g • c s := fun g s => by
    show ∑ k : G, _ = g • ∑ k : G, _
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulRight g⁻¹)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.coe_mulRight]
    rw [smul_comm g, smul_smul, mul_inv_rev, inv_inv, Finset.image_image]
    congr 4
    funext i; simp [smul_smul]
  -- the map to the realization
  have hXn : ∀ x : X, 0 < ∑ i, max (φ i x) 0 := fun x => by
    obtain ⟨i, hi⟩ := (hX x).1 x.2
    exact Finset.sum_pos' (fun j _ => le_max_right _ _) ⟨i, Finset.mem_univ i, lt_max_of_lt_left hi⟩
  have pm : ∀ x : X, (fun i => max (φ i x) 0 / ∑ j, max (φ j x) 0) ∈ HXP3T95HW.Coord L := fun x => by
    refine mem_R (s := Finset.univ.filter fun i => 0 < φ i x) (fun i => div_nonneg (le_max_right _ _) (hXn x).le) ?_ ((mL _).2 ⟨x, fun i hi => (Finset.mem_filter.1 hi).2⟩) fun i hi => ?_
    · rw [← Finset.sum_div, div_self (hXn x).ne']
    · have : φ i x ≤ 0 := by by_contra h; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 h⟩)
      rw [max_eq_right this, zero_div]
  let p : C(X, R L) := ⟨fun x => ⟨_, pm x⟩, Continuous.subtype_mk (continuous_pi fun i => Continuous.div (by have := hc i; fun_prop) (continuous_finsetSum _ fun j _ => by have := hc j; fun_prop) fun x => (hXn x).ne') _⟩
  have pp : ∀ x i, (p x).1 i ≠ 0 → 0 < φ i x := fun x i h => by
    by_contra h'
    exact h (by show max (φ i x) 0 / _ = 0; rw [max_eq_right (not_lt.1 h'), zero_div])
  have pe : Eqv G p := fun g x => Subtype.ext (funext fun i => by
    have e : ∀ j, φ j ((g • x : X) : Z) = φ (g⁻¹ • j) x := fun j => he' g j x
    change max (φ i ((g • x : X) : Z)) 0 / ∑ j, max (φ j ((g • x : X) : Z)) 0 = max (φ (g⁻¹ • i) x) 0 / ∑ j, max (φ j x) 0
    simp only [e]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G)) fun j => max (φ j x) 0)
  -- the map from the realization
  let ε : ℝ := 1 / (Fintype.card I + 1)
  have hε : 0 < ε := by positivity
  let l : Finset I → (I → ℝ) → ℝ := fun s κ => (∏ i ∈ s, κ i) * ∏ i ∈ sᶜ, max (ε - κ i) 0
  have l0 : ∀ s (κ : R L), 0 ≤ l s κ.1 := fun s κ => mul_nonneg (Finset.prod_nonneg fun i _ => (N3REC.mem_co.1 κ.2).1 i) (Finset.prod_nonneg fun i _ => le_max_right _ _)
  have l1 : ∀ s (κ : R L), l s κ.1 ≠ 0 → (∀ i ∈ s, κ.1 i ≠ 0) ∧ ∀ i, ε < κ.1 i → i ∈ s := fun s κ h => by
    refine ⟨fun i hi h0 => h ?_, fun i hi => ?_⟩
    · show (∏ i ∈ s, κ.1 i) * _ = 0
      rw [Finset.prod_eq_zero hi h0, zero_mul]
    · by_contra hn
      refine h ?_
      show _ * ∏ i ∈ sᶜ, max (ε - κ.1 i) 0 = 0
      rw [Finset.prod_eq_zero (Finset.mem_compl.2 hn) (max_eq_right (by linarith)), mul_zero]
  have hbig : ∀ κ : R L, ∃ i, ε < κ.1 i := fun κ => by
    by_contra h
    push Not at h
    have h2 := (N3REC.mem_co.1 κ.2).2.1
    have h3 : ∑ i, κ.1 i ≤ ∑ _i : I, ε := Finset.sum_le_sum fun i _ => h i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h2] at h3
    have h4 : (Fintype.card I : ℝ) * ε < 1 := by
      show (Fintype.card I : ℝ) * (1 / (Fintype.card I + 1)) < 1
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith
  have hS : ∀ κ : R L, 0 < ∑ s : Finset I, l s κ.1 := fun κ => by
    refine Finset.sum_pos' (fun s _ => l0 s κ) ⟨Finset.univ.filter fun i => ε ≤ κ.1 i, Finset.mem_univ _, ?_⟩
    refine mul_pos (Finset.prod_pos fun i hi => hε.trans_le (Finset.mem_filter.1 hi).2) (Finset.prod_pos fun i hi => lt_max_of_lt_left ?_)
    rw [Finset.mem_compl, Finset.mem_filter] at hi
    have : ¬ ε ≤ κ.1 i := fun h => hi ⟨Finset.mem_univ i, h⟩
    linarith [not_le.1 this]
  have lL : ∀ s (κ : R L), l s κ.1 ≠ 0 → s ∈ L := fun s κ h => by
    obtain ⟨-, -, t, ht, h3⟩ := N3REC.mem_co.1 κ.2
    obtain ⟨z, hz⟩ := (mL t).1 ht
    refine (mL s).2 ⟨z, fun i hi => hz i ?_⟩
    by_contra hn; exact (l1 s κ h).1 i hi (h3 i hn)
  let q0 : R L → Z := fun κ => ∑ s : Finset I, (l s κ.1 / ∑ s, l s κ.1) • c s
  have q1 : ∀ κ i, (∀ s, l s κ.1 ≠ 0 → i ∈ s) → 0 < φ i (q0 κ) := fun κ i h => by
    have : q0 κ ∈ {z | 0 < φ i z} := by
      show ∑ s : Finset I, _ ∈ _
      rw [← Finset.sum_filter_add_sum_filter_not _ fun s => l s κ.1 ≠ 0, Finset.sum_eq_zero (s := Finset.univ.filter fun s => ¬ l s κ.1 ≠ 0) fun s hs => by
        rw [not_not.1 (Finset.mem_filter.1 hs).2, zero_div, zero_smul], add_zero]
      refine (hv i).sum_mem (fun s _ => div_nonneg (l0 s κ) (hS κ).le) ?_ fun s hs => ?_
      · rw [← Finset.sum_div, Finset.sum_filter_ne_zero, div_self (hS κ).ne']
      · exact hcc s (lL s κ (Finset.mem_filter.1 hs).2) i (h s (Finset.mem_filter.1 hs).2)
    exact this
  have q2 : ∀ κ i, ε < κ.1 i → 0 < φ i (q0 κ) := fun κ i h => q1 κ i fun s hs => (l1 s κ hs).2 i h
  have qX : ∀ κ, q0 κ ∈ X := fun κ => by
    obtain ⟨i, hi⟩ := hbig κ
    exact (hX _).2 ⟨i, q2 κ i hi⟩
  have lc : ∀ s, Continuous fun κ : R L => l s κ.1 := fun s => by
    have : Continuous (l s) := by
      exact (continuous_finsetProd _ fun i _ => continuous_apply i).mul (continuous_finsetProd _ fun i _ => (continuous_const.sub (continuous_apply i)).max continuous_const)
    exact this.comp continuous_subtype_val
  let q : C(R L, X) := ⟨fun κ => ⟨q0 κ, qX κ⟩, Continuous.subtype_mk (continuous_finsetSum _ fun s _ => ((lc s).div (continuous_finsetSum _ fun s _ => lc s) fun κ => (hS κ).ne').smul continuous_const) _⟩
  have le : ∀ (g : G) s (κ : R L), l (s.image (g • ·)) (g • κ : R L).1 = l s κ.1 := fun g s κ => by
    have a1 : (s.image (g • ·))ᶜ = sᶜ.image (g • ·) := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_image, not_exists, not_and]
      constructor
      · exact fun h => ⟨g⁻¹ • i, fun h' => h _ h' (smul_inv_smul g i), smul_inv_smul g i⟩
      · rintro ⟨j, hj, rfl⟩ k hk e; exact hj (smul_left_cancel g e ▸ hk)
    show (∏ i ∈ s.image (g • ·), (g • κ : R L).1 i) * ∏ i ∈ (s.image (g • ·))ᶜ, max (ε - (g • κ : R L).1 i) 0 = _
    rw [a1, Finset.prod_image (fun a _ b _ e => smul_left_cancel g e), Finset.prod_image (fun a _ b _ e => smul_left_cancel g e)]
    simp only [N3REC.smulR_app]
    rfl
  have hE : ∀ (g : G) (f : Finset I → Z), ∑ s : Finset I, f (s.image (g • ·)) = ∑ s, f s := fun g f =>
    Function.Bijective.sum_comp (e := fun s : Finset I => s.image (g • ·)) ⟨Finset.image_injective (MulAction.injective g), fun s => ⟨s.image (g⁻¹ • ·), by
      show (s.image (g⁻¹ • ·)).image (g • ·) = s
      rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun i _ => smul_inv_smul g i⟩⟩ f
  have hE' : ∀ (g : G) (f : Finset I → ℝ), ∑ s : Finset I, f (s.image (g • ·)) = ∑ s, f s := fun g f =>
    Function.Bijective.sum_comp (e := fun s : Finset I => s.image (g • ·)) ⟨Finset.image_injective (MulAction.injective g), fun s => ⟨s.image (g⁻¹ • ·), by
      show (s.image (g⁻¹ • ·)).image (g • ·) = s
      rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun i _ => smul_inv_smul g i⟩⟩ f
  have qe : Eqv G q := fun g κ => Subtype.ext (by
    show ∑ s : Finset I, (l s (g • κ : R L).1 / ∑ s, l s (g • κ : R L).1) • c s = g • ∑ s : Finset I, (l s κ.1 / ∑ s, l s κ.1) • c s
    rw [← hE g, ← hE' g, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hce, le, Finset.sum_congr rfl fun s _ => le g s κ, smul_comm g])
  -- the middle map of the second homotopy
  have tS : ∀ κ : R L, 0 < ∑ i, max (κ.1 i - ε) 0 := fun κ => by
    obtain ⟨i, hi⟩ := hbig κ
    exact Finset.sum_pos' (fun j _ => le_max_right _ _) ⟨i, Finset.mem_univ i, lt_max_of_lt_left (by linarith)⟩
  have t0 : ∀ (κ : R L) i, max (κ.1 i - ε) 0 / (∑ j, max (κ.1 j - ε) 0) ≠ 0 → ε < κ.1 i := fun κ i h => by
    by_contra h'
    exact h (by rw [max_eq_right (by linarith [not_lt.1 h']), zero_div])
  have tm : ∀ κ : R L, (fun i => max (κ.1 i - ε) 0 / ∑ j, max (κ.1 j - ε) 0) ∈ HXP3T95HW.Coord L := fun κ => by
    obtain ⟨-, -, s, hs, h3⟩ := N3REC.mem_co.1 κ.2
    refine mem_R (fun i => div_nonneg (le_max_right _ _) (tS κ).le) (by rw [← Finset.sum_div, div_self (tS κ).ne']) hs fun i hi => ?_
    by_contra h
    have := t0 κ i h
    rw [h3 i hi] at this; linarith
  have ci : ∀ i, Continuous fun κ : R L => κ.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  let θ : C(R L, R L) := ⟨fun κ => ⟨_, tm κ⟩, Continuous.subtype_mk (continuous_pi fun i => Continuous.div (((ci i).sub continuous_const).max continuous_const)
    (continuous_finsetSum _ fun j _ => ((ci j).sub continuous_const).max continuous_const) fun κ => (tS κ).ne') _⟩
  have θe : Eqv G θ := fun g κ => Subtype.ext (funext fun i => by
    change max ((g • κ : R L).1 i - ε) 0 / ∑ j, max ((g • κ : R L).1 j - ε) 0 = max (κ.1 (g⁻¹ • i) - ε) 0 / ∑ j, max (κ.1 j - ε) 0
    simp only [N3REC.smulR_val]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm (g⁻¹ : G)) fun j => max (κ.1 j - ε) 0)
  have ie : Eqv G (ContinuousMap.id (R L)) := fun _ _ => rfl
  have pqe : Eqv G (p.comp q) := fun g x => by show p (q (g • x)) = _; rw [qe, pe]; rfl
  refine ⟨p, q, pe, qe, ?_, ?_⟩
  · refine line_ho (fun g x => by show q (p (g • x)) = _; rw [pe, qe]; rfl) (fun _ _ => rfl) fun x u hu => ?_
    obtain ⟨i, hi⟩ := hbig (p x)
    have h1 : 0 < φ i x := pp x i (hε.trans hi).ne'
    exact (hX _).2 ⟨i, (hv i) (q2 (p x) i hi) h1 (by linarith [hu.2]) hu.1 (by ring)⟩
  · refine GHo.trans (f' := θ) ?_ ?_
    · refine line_R pqe θe fun κ => ⟨Finset.univ.filter fun i => 0 < φ i (q0 κ), (mL _).2 ⟨q0 κ, fun i hi => (Finset.mem_filter.1 hi).2⟩, fun i hi => ?_⟩
      have hi' : ¬ 0 < φ i (q0 κ) := fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
      refine ⟨?_, ?_⟩
      · by_contra h; exact hi' (pp (q κ) i h)
      · by_contra h; exact hi' (q2 κ i (t0 κ i h))
    · refine line_R θe ie fun κ => ?_
      obtain ⟨-, -, s, hs, h3⟩ := N3REC.mem_co.1 κ.2
      refine ⟨s, hs, fun i hi => ⟨?_, h3 i hi⟩⟩
      by_contra h
      have := t0 κ i h
      rw [h3 i hi] at this; linarith
end Nerve

section Region
open scoped InnerProductSpace
variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z]

/-- the gradient -/
def gd (F : Z → ℝ) (x : Z) : Z := (InnerProductSpace.toDual ℝ Z).symm (fderiv ℝ F x)
theorem gd_in (F : Z → ℝ) (x y : Z) : ⟪gd F x, y⟫_ℝ = fderiv ℝ F x y := InnerProductSpace.toDual_symm_apply
theorem gd_cd {F : Z → ℝ} (hF : ContDiff ℝ 2 F) : ContDiff ℝ 1 (gd F) :=
  (InnerProductSpace.toDual ℝ Z).symm.toContinuousLinearEquiv.contDiff.comp (hF.fderiv_right (m := 1) (by norm_num))

theorem inn_g (hn : ∀ (g : G) (z : Z), ‖g • z‖ = ‖z‖) (g : G) (x y : Z) : ⟪g • x, g • y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← smul_add, hn, hn, hn]

theorem gd_eqv (hn : ∀ (g : G) (z : Z), ‖g • z‖ = ‖z‖) {F : Z → ℝ} (hF : Differentiable ℝ F) (hi : ∀ (g : G) z, F (g • z) = F z) (g : G) (x : Z) : gd F (g • x) = g • gd F x := by
  let T : Z →L[ℝ] Z := LinearMap.toContinuousLinearMap (DistribSMul.toLinearMap ℝ Z g)
  have hT : ∀ z, T z = g • z := fun z => rfl
  have h1 : ∀ y, fderiv ℝ F (g • x) (g • y) = fderiv ℝ F x y := fun y => by
    have h2 := (HasFDerivAt.comp (g := F) (f := T) x (hF (T x)).hasFDerivAt T.hasFDerivAt).fderiv
    have h3 : F ∘ T = F := funext fun z => hi g z
    rw [h3] at h2
    rw [h2]; rfl
  refine ext_inner_right ℝ fun y => ?_
  obtain ⟨y, rfl⟩ : ∃ y', y = g • y' := ⟨g⁻¹ • y, (smul_inv_smul g y).symm⟩
  rw [gd_in, h1, inn_g hn, gd_in]

set_option maxHeartbeats 1600000 in
/-- A step of the proof of `level`. Let G act by linear isometries, F be invariant of class C^2, {F >= 0} compact, and dF_x not 0 where F(x) = 0. Then {F > 0} has the G-homotopy type of the realization of a finite G-complex.
HAND PROOF. Let v be the gradient of F. On a large ball |F(y) - F(x) - <v(x), y-x>| <= k|y-x|^2. For small s and 0 <= u <= s this gives F(x + u v(x)) >= F(x) + u|v(x)|^2/2 on {F >= 0}, and F(x + s v(x)) >= b > 0 there, because F or |v| is bounded below at each point. Choose K much larger than k and a fine finite G-invariant net x_i, and put
phi_i(y) = F(x_i) + <v(x_i), y - x_i> - K|y - x_i|^2. Each set {phi_i > 0} is a ball, so convex. Then phi_i <= F where phi_i > 0, so the union X of the balls is in {F > 0}. Where F is larger than a small number t_0 some phi_i is positive. So x -> x + s v(x) maps {F > 0} into X. It is homotopic to the identity in {F > 0} on segments. In X also: if F is at most t_0 at a
point of the segment, then |v(x)| is bounded below and phi_i(x) > 0 gives that x_i is close to x; so phi_i does not decrease on the segment. Now use `nerve`.
FIDELITY. The finite complex and the action on its vertices are given explicitly. -/
theorem region (hn : ∀ (g : G) (z : Z), ‖g • z‖ = ‖z‖) {F : Z → ℝ} (hF : ContDiff ℝ 2 F) (hi : ∀ (g : G) z, F (g • z) = F z) (hK : IsCompact {z | 0 ≤ F z}) (h0 : ∀ z, F z = 0 → fderiv ℝ F z ≠ 0)
    (U : SubMulAction G Z) (hU : ∀ z, z ∈ U ↔ 0 < F z) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : MulAction G I) (L : Finset (Finset I)) (_ : GInv G L), F1.IsComplex L ∧ GEquiv G U (R L) := by
  classical
  have hFc := hF.continuous
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have gc := (gd_cd hF).continuous
  have ge := gd_eqv hn hFd hi
  -- the constants
  obtain ⟨R0, hR0, hKR⟩ : ∃ R0 : ℝ, 0 ≤ R0 ∧ ∀ z, 0 ≤ F z → ‖z‖ ≤ R0 := by
    obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
    exact ⟨max r 0, le_max_right _ _, fun z hz => (hr z hz).trans (le_max_left _ _)⟩
  let Ω : Set Z := Metric.closedBall 0 (R0 + 2)
  have hΩ : IsCompact Ω := isCompact_closedBall _ _
  have hΩc : Convex ℝ Ω := convex_closedBall _ _
  have mΩ : ∀ z, z ∈ Ω ↔ ‖z‖ ≤ R0 + 2 := fun z => by simp [Ω]
  obtain ⟨M', hM'⟩ := hΩ.exists_bound_of_continuousOn gc.continuousOn
  obtain ⟨B', hB'⟩ := hΩ.exists_bound_of_continuousOn hFc.continuousOn
  obtain ⟨L', hL'⟩ := hΩ.exists_bound_of_continuousOn ((gd_cd hF).continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖gd F z‖ ≤ M := ⟨max M' 0, le_max_right _ _, fun z hz => (hM' z hz).trans (le_max_left _ _)⟩
  obtain ⟨Bd, hB0, hB⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, F z ≤ M := ⟨max B' 0, le_max_right _ _, fun z hz => ((le_abs_self _).trans (hB' z hz)).trans (le_max_left _ _)⟩
  obtain ⟨k0, hk0, hk⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖fderiv ℝ (gd F) z‖ ≤ M := ⟨max L' 0, le_max_right _ _, fun z hz => (hL' z hz).trans (le_max_left _ _)⟩
  have hLip : ∀ x ∈ Ω, ∀ y ∈ Ω, ‖gd F y - gd F x‖ ≤ k0 * ‖y - x‖ := fun x hx y hy =>
    hΩc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (gd_cd hF).differentiable (by norm_num) z) hk hx hy
  have hRem : ∀ x ∈ Ω, ∀ y ∈ Ω, |F y - F x - ⟪gd F x, y - x⟫_ℝ| ≤ k0 * ‖y - x‖ ^ 2 := fun x hx y hy => by
    have h1 : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt (fun z => F z - fderiv ℝ F x z) (fderiv ℝ F z - fderiv ℝ F x) (segment ℝ x y) z := fun z _ =>
      ((hFd z).hasFDerivAt.sub (fderiv ℝ F x).hasFDerivAt).hasFDerivWithinAt
    have h2 : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ F z - fderiv ℝ F x‖ ≤ k0 * ‖y - x‖ := fun z hz => by
      have e : ‖fderiv ℝ F z - fderiv ℝ F x‖ = ‖gd F z - gd F x‖ := by unfold gd; rw [← map_sub, LinearIsometryEquiv.norm_map]
      rw [e]
      refine (hLip x hx z (hΩc.segment_subset hx hy hz)).trans (mul_le_mul_of_nonneg_left ?_ hk0)
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have : a • x + b • y - x = b • (y - x) := by rw [← eq_sub_iff_add_eq] at hab; rw [hab]; module
      rw [this, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have h3 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le h1 h2 (convex_segment x y) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    rw [gd_in, map_sub]
    calc _ = ‖F y - fderiv ℝ F x y - (F x - fderiv ℝ F x x)‖ := by rw [Real.norm_eq_abs]; congr 1; ring
      _ ≤ _ := h3
      _ = _ := by ring
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z, 0 ≤ F z → m ≤ max (F z) (‖gd F z‖ ^ 2) := by
    rcases ({z | 0 ≤ F z} : Set Z).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd (show z ∈ ({z | 0 ≤ F z} : Set Z) from hz) (by rw [h]; exact notMem_empty z)⟩
    · obtain ⟨z0, hz0, h1⟩ := hK.exists_isMinOn h (f := fun z => max (F z) (‖gd F z‖ ^ 2)) (by fun_prop)
      refine ⟨_, ?_, fun z hz => h1 hz⟩
      rcases (show 0 ≤ F z0 from hz0).lt_or_eq with h2 | h2
      · exact lt_max_of_lt_left h2
      · refine lt_max_of_lt_right (pow_pos (norm_pos_iff.2 fun h3 => h0 z0 h2.symm ?_) 2)
        unfold gd at h3; exact (map_eq_zero_iff _ (InnerProductSpace.toDual ℝ Z).symm.injective).1 h3
  let κ : ℝ := k0 + M + Bd + 1
  have hκ1 : 1 ≤ κ - k0 := by show 1 ≤ k0 + M + Bd + 1 - k0; linarith
  have hκ0 : 0 < κ := by linarith
  have hκ2 : Bd + M < κ := by show Bd + M < k0 + M + Bd + 1; linarith
  let s : ℝ := min 1 (min (1 / (M + 1)) (1 / (2 * κ)))
  have hs0 : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hs1 : s ≤ 1 := min_le_left _ _
  have hsM : s * M ≤ 1 := by
    have h1 : s ≤ 1 / (M + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc s * M ≤ 1 / (M + 1) * M := mul_le_mul_of_nonneg_right h1 hM0
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  have hsκ : s * κ ≤ 1 / 2 := by
    have h1 : s ≤ 1 / (2 * κ) := (min_le_right _ _).trans (min_le_right _ _)
    calc s * κ ≤ 1 / (2 * κ) * κ := mul_le_mul_of_nonneg_right h1 hκ0.le
      _ = 1 / 2 := by field_simp
  -- the push
  have hKΩ : ∀ x, 0 ≤ F x → x ∈ Ω := fun x hx => (mΩ x).2 ((hKR x hx).trans (by linarith))
  have hy1 : ∀ x, 0 ≤ F x → ∀ τ, 0 ≤ τ → τ ≤ s → ‖x + τ • gd F x‖ ≤ R0 + 1 := fun x hx τ h0 h1 => by
    refine (norm_add_le _ _).trans (add_le_add (hKR x hx) ?_)
    rw [norm_smul, Real.norm_of_nonneg h0]
    exact (mul_le_mul h1 (hM x (hKΩ x hx)) (norm_nonneg _) hs0.le).trans hsM
  have hpush : ∀ x, 0 ≤ F x → ∀ τ, 0 ≤ τ → τ ≤ s → F x + τ * ‖gd F x‖ ^ 2 / 2 ≤ F (x + τ • gd F x) := fun x hx τ h0 h1 => by
    have h2 := (abs_le.1 (hRem x (hKΩ x hx) (x + τ • gd F x) ((mΩ _).2 ((hy1 x hx τ h0 h1).trans (by linarith))))).1
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg h0] at h2
    have h3 : k0 * τ ≤ 1 / 2 := by nlinarith
    have h4 : k0 * (τ * ‖gd F x‖) ^ 2 ≤ τ * ‖gd F x‖ ^ 2 / 2 := by
      calc k0 * (τ * ‖gd F x‖) ^ 2 = (k0 * τ) * (τ * ‖gd F x‖ ^ 2) := by ring
        _ ≤ 1 / 2 * (τ * ‖gd F x‖ ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    linarith
  have hb : ∀ x, 0 ≤ F x → s * m / 2 ≤ F (x + s • gd F x) := fun x hx => by
    have h1 := hpush x hx s hs0.le le_rfl
    rcases le_max_iff.1 (hm x hx) with h2 | h2
    · have : s * m ≤ m := mul_le_of_le_one_left hm0.le hs1
      have : 0 ≤ s * ‖gd F x‖ ^ 2 / 2 := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_left h2 hs0.le
      linarith
  let t0 : ℝ := min (s * m / 4) (m / (4 * (k0 + 2 * κ) ^ 2))
  have ht0 : 0 < t0 := lt_min (by positivity) (by positivity)
  have ht1 : t0 < s * m / 2 := (min_le_left _ _).trans_lt (by have := mul_pos hs0 hm0; linarith)
  have ht2 : (k0 + 2 * κ) ^ 2 * t0 ≤ m / 4 := by
    have h1 : t0 ≤ m / (4 * (k0 + 2 * κ) ^ 2) := min_le_right _ _
    calc (k0 + 2 * κ) ^ 2 * t0 ≤ (k0 + 2 * κ) ^ 2 * (m / (4 * (k0 + 2 * κ) ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = m / 4 := by field_simp
  let δ : ℝ := Real.sqrt (t0 / (k0 + κ))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hδ2 : (k0 + κ) * δ ^ 2 = t0 := by
    show (k0 + κ) * Real.sqrt (t0 / (k0 + κ)) ^ 2 = t0
    rw [Real.sq_sqrt (by positivity)]; field_simp
  -- the invariant net
  obtain ⟨T, hT, hTf, hTc⟩ := (isCompact_closedBall (0 : Z) (R0 + 1)).finite_cover_balls hδ
  let S : SubMulAction G Z := ⟨⋃ g : G, (g • ·) '' T, fun g z hz => by
    obtain ⟨k, z', hz', rfl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨g * k, z', hz', mul_smul g k z'⟩⟩
  have hSf : (S : Set Z).Finite := finite_iUnion fun g => hTf.image _
  haveI : Finite S := hSf.to_subtype
  letI : Fintype S := Fintype.ofFinite S
  have hSn : ∀ i : S, ‖(i : Z)‖ ≤ R0 + 1 := fun i => by
    obtain ⟨k, z, hz, h⟩ := mem_iUnion.1 i.2
    rw [← h]; simp only; rw [hn]; simpa using hT hz
  have hSΩ : ∀ i : S, (i : Z) ∈ Ω := fun i => (mΩ _).2 ((hSn i).trans (by linarith))
  let φ : S → Z → ℝ := fun i y => F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2
  have hφ1 : ∀ i y, 0 < φ i y → y ∈ Ω := fun i y h => by
    by_contra hy
    have h1 : 1 ≤ ‖y - i‖ := by
      by_contra h2
      refine hy ((mΩ y).2 ?_)
      calc ‖y‖ = ‖(y - i) + i‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - i‖ + ‖(i : Z)‖ := norm_add_le _ _
        _ ≤ R0 + 2 := by linarith [hSn i]
    have h2 : ⟪gd F i, y - i⟫_ℝ ≤ M * ‖y - i‖ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM i (hSΩ i)) (norm_nonneg _))
    have h3 := hB i (hSΩ i)
    have h4 : 0 < F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2 := h
    nlinarith [mul_nonneg hM0 (sub_nonneg.2 h1), mul_nonneg hB0 (sub_nonneg.2 h1), sq_nonneg (‖y - i‖ - 1), mul_nonneg (mul_nonneg hM0 (sub_nonneg.2 h1)) (norm_nonneg (y - i)), mul_nonneg (mul_nonneg hB0 (sub_nonneg.2 h1)) (norm_nonneg (y - i)), mul_nonneg (sub_nonneg.2 hκ2.le) (sq_nonneg ‖y - i‖)]
  have hφ2 : ∀ i y, 0 < φ i y → φ i y + (κ - k0) * ‖y - i‖ ^ 2 ≤ F y := fun i y h => by
    have h1 := (abs_le.1 (hRem i (hSΩ i) y (hφ1 i y h))).1
    show F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2 + (κ - k0) * ‖y - i‖ ^ 2 ≤ F y
    linarith
  have hφ3 : ∀ y, ‖y‖ ≤ R0 + 1 → t0 < F y → ∃ i, 0 < φ i y := fun y hy h => by
    obtain ⟨z, hz, h1⟩ := mem_iUnion₂.1 (hTc (show y ∈ Metric.closedBall (0 : Z) (R0 + 1) by simpa using hy))
    let i : S := ⟨z, mem_iUnion.2 ⟨1, z, hz, one_smul G z⟩⟩
    refine ⟨i, ?_⟩
    have h2 : ‖y - i‖ ≤ δ := by rw [← dist_eq_norm]; exact (Metric.mem_ball.1 h1).le
    have h3 := (abs_le.1 (hRem i (hSΩ i) y ((mΩ y).2 (hy.trans (by linarith))))).2
    have h4 : (k0 + κ) * ‖y - i‖ ^ 2 ≤ t0 := by
      rw [← hδ2]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity)
    show 0 < F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2
    linarith
  have hφe : ∀ (g : G) i z, φ (g • i) (g • z) = φ i z := fun g i z => by
    show F (g • (i : Z)) + ⟪gd F (g • (i : Z)), g • z - g • (i : Z)⟫_ℝ - κ * ‖g • z - g • (i : Z)‖ ^ 2 = _
    rw [hi, ge, ← smul_sub, inn_g hn, hn]
  have hφv : ∀ i, Convex ℝ {z | 0 < φ i z} := fun i y hy z hz a b ha hb hab => by
    have e : a • y + b • z - (i : Z) = a • (y - i) + b • (z - i) := by
      have : (i : Z) = (a + b) • (i : Z) := by rw [hab, one_smul]
      conv_lhs => rw [this]
      module
    have h1 : ‖a • (y - (i : Z)) + b • (z - i)‖ ^ 2 ≤ a * ‖y - i‖ ^ 2 + b * ‖z - i‖ ^ 2 := by
      have h2 : ‖a • (y - (i : Z)) + b • (z - i)‖ ≤ a * ‖y - i‖ + b * ‖z - i‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y - i‖ - ‖z - i‖))]
    have hy' : 0 < F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2 := hy
    have hz' : 0 < F i + ⟪gd F i, z - i⟫_ℝ - κ * ‖z - i‖ ^ 2 := hz
    show 0 < F i + ⟪gd F i, a • y + b • z - i⟫_ℝ - κ * ‖a • y + b • z - i‖ ^ 2
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h3 := mul_le_mul_of_nonneg_left h1 hκ0.le
    have h4 : 0 < a * (F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2) + b * (F i + ⟪gd F i, z - i⟫_ℝ - κ * ‖z - i‖ ^ 2) := by
      rcases ha.eq_or_lt with h | h
      · rw [← h] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos h hy') (mul_nonneg hb hz'.le)
    have h5 : F i = a * F i + b * F i := by rw [← add_mul, hab, one_mul]
    nlinarith
  let X : SubMulAction G Z := ⟨{z | ∃ i, 0 < φ i z}, fun g z hz => by
    obtain ⟨i, hi⟩ := hz
    exact ⟨g • i, by rw [hφe]; exact hi⟩⟩
  obtain ⟨L, hL, hLc, hE⟩ := nerve φ (fun i => by show Continuous fun y => F i + ⟪gd F i, y - i⟫_ℝ - κ * ‖y - i‖ ^ 2; fun_prop) hφv hφe X fun z => Iff.rfl
  refine ⟨S, inferInstance, inferInstance, inferInstance, L, hL, hLc, GEquiv.trans (B := X) ?_ hE⟩
  -- the two maps
  have hXU : ∀ z, z ∈ X → 0 < F z := fun z ⟨i, h⟩ => by
    have := hφ2 i z h
    have : 0 ≤ (κ - k0) * ‖z - i‖ ^ 2 := mul_nonneg (by linarith) (by positivity)
    linarith
  have hUX : ∀ z, z ∈ U → z + s • gd F z ∈ X := fun z hz => by
    have h1 := ((hU z).1 hz).le
    exact hφ3 _ (hy1 z h1 s hs0.le le_rfl) (ht1.trans_le (hb z h1))
  let j : C(U, X) := ⟨fun z => ⟨_, hUX z z.2⟩, Continuous.subtype_mk (by fun_prop) _⟩
  let k : C(X, U) := ⟨fun z => ⟨z, (hU z).2 (hXU z z.2)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have je : ∀ (g : G) (z : Z), g • z + s • gd F (g • z) = g • (z + s • gd F z) := fun g z => by rw [ge, smul_add, smul_comm g s]
  have hseg : ∀ (z v : Z) (u : ℝ), (1 - u) • (z + s • v) + u • z = z + ((1 - u) * s) • v := fun z v u => by module
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - u) * s ∧ (1 - u) * s ≤ s := fun u hu => ⟨mul_nonneg (by linarith [hu.2]) hs0.le, mul_le_of_le_one_left hs0.le (by linarith [hu.1])⟩
  refine ⟨j, k, fun g z => Subtype.ext (je g z), fun g z => rfl, ?_, ?_⟩
  · refine line_ho (fun g z => Subtype.ext (je g z)) (fun _ _ => rfl) fun z u hu => ?_
    have h1 := (hU z).1 z.2
    show (1 - u) • ((z : Z) + s • gd F z) + u • (z : Z) ∈ U
    rw [hseg, hU]
    exact h1.trans_le (le_trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg (hτ u hu).1 (by positivity)) two_pos.le)) (hpush z h1.le _ (hτ u hu).1 (hτ u hu).2))
  · refine line_ho (fun g z => Subtype.ext (je g z)) (fun _ _ => rfl) fun z u hu => ?_
    have h1 := hXU z z.2
    show (1 - u) • ((z : Z) + s • gd F z) + u • (z : Z) ∈ X
    rw [hseg]
    obtain ⟨hτ0, hτ1⟩ := hτ u hu
    set τ := (1 - u) * s
    have h2 := hpush z h1.le τ hτ0 hτ1
    by_cases h3 : t0 < F (z + τ • gd F z)
    · exact hφ3 _ (hy1 z h1.le τ hτ0 hτ1) h3
    obtain ⟨i, hi⟩ := z.2
    refine ⟨i, ?_⟩
    have h4 : F z ≤ t0 := by have : 0 ≤ τ * ‖gd F z‖ ^ 2 / 2 := by positivity
                             linarith [not_lt.1 h3]
    have h5 : m ≤ ‖gd F z‖ ^ 2 := by
      rcases le_max_iff.1 (hm z h1.le) with h | h
      · exfalso; have : s * m ≤ m := mul_le_of_le_one_left hm0.le hs1
        linarith
      · exact h
    have h6 : ‖(z : Z) - i‖ ^ 2 ≤ t0 := by
      have a1 := hφ2 i z hi
      have a2 : ‖(z : Z) - i‖ ^ 2 ≤ (κ - k0) * ‖(z : Z) - i‖ ^ 2 := le_mul_of_one_le_left (by positivity) hκ1
      linarith
    have h7 : (k0 + 2 * κ) * ‖(z : Z) - i‖ ≤ ‖gd F z‖ / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc ((k0 + 2 * κ) * ‖(z : Z) - i‖) ^ 2 = (k0 + 2 * κ) ^ 2 * ‖(z : Z) - i‖ ^ 2 := by ring
        _ ≤ (k0 + 2 * κ) ^ 2 * t0 := mul_le_mul_of_nonneg_left h6 (by positivity)
        _ ≤ m / 4 := ht2
        _ ≤ (‖gd F z‖ / 2) ^ 2 := by nlinarith
    have h8 : ‖gd F z‖ ^ 2 - k0 * ‖(z : Z) - i‖ * ‖gd F z‖ ≤ ⟪gd F i, gd F z⟫_ℝ := by
      have a1 := hLip i (hSΩ i) z (hKΩ z h1.le)
      have a2 : ⟪gd F z - gd F i, gd F z⟫_ℝ ≤ k0 * ‖(z : Z) - i‖ * ‖gd F z‖ := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right a1 (norm_nonneg _))
      rw [inner_sub_left, real_inner_self_eq_norm_sq] at a2; linarith
    have h9 : ⟪(z : Z) - i, gd F z⟫_ℝ ≤ ‖(z : Z) - i‖ * ‖gd F z‖ := real_inner_le_norm _ _
    have e1 : φ i (z + τ • gd F z) = φ i z + τ * (⟪gd F i, gd F z⟫_ℝ - 2 * κ * ⟪(z : Z) - i, gd F z⟫_ℝ - κ * τ * ‖gd F z‖ ^ 2) := by
      show F i + ⟪gd F i, (z : Z) + τ • gd F z - i⟫_ℝ - κ * ‖(z : Z) + τ • gd F z - i‖ ^ 2 = F i + ⟪gd F i, (z : Z) - i⟫_ℝ - κ * ‖(z : Z) - i‖ ^ 2 + _
      rw [show (z : Z) + τ • gd F z - i = ((z : Z) - i) + τ • gd F z by abel, inner_add_right, real_inner_smul_right, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hτ0]
      ring
    rw [e1]
    refine add_pos_of_pos_of_nonneg hi (mul_nonneg hτ0 ?_)
    have b1 : κ * τ * ‖gd F z‖ ^ 2 ≤ 1 / 2 * ‖gd F z‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have b2 : (k0 + 2 * κ) * ‖(z : Z) - i‖ * ‖gd F z‖ ≤ ‖gd F z‖ / 2 * ‖gd F z‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
    have b3 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 * κ by linarith)
    nlinarith

/-- the gradient push on a compact set -/
theorem push {f : Z → ℝ} (hf : ContDiff ℝ 2 f) {K : Set Z} (hK : IsCompact K) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ x ∈ K, s * ‖gd f x‖ ≤ 1 ∧ ∀ τ, 0 ≤ τ → τ ≤ s → f x + τ * ‖gd f x‖ ^ 2 / 2 ≤ f (x + τ • gd f x) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  obtain ⟨R0, hR⟩ := hK.isBounded.exists_norm_le
  let Ω : Set Z := Metric.closedBall 0 (R0 + 1)
  have hΩ : IsCompact Ω := isCompact_closedBall _ _
  have hΩc : Convex ℝ Ω := convex_closedBall _ _
  have mΩ : ∀ z, z ∈ Ω ↔ ‖z‖ ≤ R0 + 1 := fun z => by simp [Ω]
  obtain ⟨M', hM'⟩ := hΩ.exists_bound_of_continuousOn (gd_cd hf).continuous.continuousOn
  obtain ⟨L', hL'⟩ := hΩ.exists_bound_of_continuousOn ((gd_cd hf).continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖gd f z‖ ≤ M := ⟨max M' 0, le_max_right _ _, fun z hz => (hM' z hz).trans (le_max_left _ _)⟩
  obtain ⟨k0, hk0, hk⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Ω, ‖fderiv ℝ (gd f) z‖ ≤ M := ⟨max L' 0, le_max_right _ _, fun z hz => (hL' z hz).trans (le_max_left _ _)⟩
  let s : ℝ := min 1 (min (1 / (M + 1)) (1 / (2 * (k0 + 1))))
  have hs0 : 0 < s := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hsM : s * M ≤ 1 := by
    have h1 : s ≤ 1 / (M + 1) := (min_le_right _ _).trans (min_le_left _ _)
    calc s * M ≤ 1 / (M + 1) * M := mul_le_mul_of_nonneg_right h1 hM0
      _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
  have hsκ : s * (k0 + 1) ≤ 1 / 2 := by
    have h1 : s ≤ 1 / (2 * (k0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc s * (k0 + 1) ≤ 1 / (2 * (k0 + 1)) * (k0 + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨s, hs0, min_le_left _ _, fun x hx => ?_⟩
  have hxΩ : x ∈ Ω := (mΩ x).2 ((hR x hx).trans (by linarith))
  have h1 : s * ‖gd f x‖ ≤ 1 := (mul_le_mul_of_nonneg_left (hM x hxΩ) hs0.le).trans hsM
  refine ⟨h1, fun τ h0 h2 => ?_⟩
  -- the derivative along the segment
  have hy : ∀ t, 0 ≤ t → t ≤ τ → x + t • gd f x ∈ Ω := fun t ht ht' => (mΩ _).2 ((norm_add_le _ _).trans (add_le_add (hR x hx) (by
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_right (ht'.trans h2) (norm_nonneg _)).trans h1)))
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • gd f x)) (fderiv ℝ f (x + t • gd f x) (gd f x)) t := fun t => by
    have a1 : HasDerivAt (fun t : ℝ => x + t • gd f x) (gd f x) t := by simpa using ((hasDerivAt_id t).smul_const (gd f x)).const_add x
    exact (hfd (x + t • gd f x)).hasFDerivAt.comp_hasDerivAt t a1
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (x + t • gd f x)) (fun t => fderiv ℝ f (x + t • gd f x) (gd f x)) h0 (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t _ => hd t
  have h3 : ‖gd f x‖ ^ 2 / 2 ≤ fderiv ℝ f (x + t • gd f x) (gd f x) := by
    have a1 := hΩc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => (gd_cd hf).differentiable (by norm_num) z) hk hxΩ (hy t ht.1.le ht.2.le)
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at a1
    have a2 := (abs_le.1 (abs_real_inner_le_norm (gd f (x + t • gd f x) - gd f x) (gd f x))).1
    rw [inner_sub_left, gd_in, real_inner_self_eq_norm_sq] at a2
    have a3 := mul_le_mul_of_nonneg_right a1 (norm_nonneg (gd f x))
    have a4 : k0 * t ≤ 1 / 2 := by nlinarith [ht.1, ht.2]
    have a5 : k0 * (t * ‖gd f x‖) * ‖gd f x‖ ≤ 1 / 2 * ‖gd f x‖ ^ 2 := by
      calc k0 * (t * ‖gd f x‖) * ‖gd f x‖ = (k0 * t) * ‖gd f x‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right a4 (by positivity)
    linarith
  rw [e, zero_smul, add_zero, sub_zero, le_div_iff₀ h0] at h3
  linarith

set_option maxHeartbeats 1600000 in
/-- A step of the proof of `level`. Let f be invariant of class C^2, homogeneous of degree D >= 1 for positive scalars, with no critical point off 0. Then {f > 0} has the G-homotopy type of the realization of a finite G-complex.
HAND PROOF. Let F(x) = f(x) - e(1 + |x|^(2D)) with a small e > 0. {F >= 0} is compact. If F(x) = 0 and dF_x = 0, then the radial derivative gives |x| = 1, and there |df_x| is bounded below and the second term is small, a contradiction. So `region` applies to F. The inclusion {F > 0} -> {f > 0} is a G-homotopy equivalence: the inverse sends x to u + s grad f(u), u = x/|x|.
The homotopies go first along the ray to u and then along the segment; both stay in {F > 0} and in {f > 0}, because on the ray through u the condition F > 0 is f(u) > e(r^D + r^(-D)), and F increases along the segment.
FIDELITY. The action is by linear isometries of a real Euclidean space. -/
theorem cone (hn : ∀ (g : G) (z : Z), ‖g • z‖ = ‖z‖) {f : Z → ℝ} (hf : ContDiff ℝ 2 f) (hi : ∀ (g : G) z, f (g • z) = f z) {D : ℕ} (hD : 1 ≤ D) (hom : ∀ (r : ℝ) z, 0 < r → f (r • z) = r ^ D * f z)
    (hc : ∀ z, z ≠ 0 → fderiv ℝ f z ≠ 0) (U : SubMulAction G Z) (hU : ∀ z, z ∈ U ↔ 0 < f z) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : MulAction G I) (L : Finset (Finset I)) (_ : GInv G L), F1.IsComplex L ∧ GEquiv G U (R L) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have gc := (gd_cd hf).continuous
  have ge := gd_eqv hn hfd hi
  have f0 : f 0 = 0 := by
    have h := hom 2 0 two_pos
    rw [smul_zero] at h
    have h' : (1 : ℝ) < 2 ^ D := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith
  let S1 : Set Z := Metric.sphere 0 1
  have hS1 : IsCompact S1 := isCompact_sphere _ _
  have mS : ∀ z, z ∈ S1 ↔ ‖z‖ = 1 := fun z => by simp [S1]
  have gne : ∀ z, z ≠ 0 → gd f z ≠ 0 := fun z hz h => hc z hz (by unfold gd at h; exact (map_eq_zero_iff _ (InnerProductSpace.toDual ℝ Z).symm.injective).1 h)
  let e : Z → ℝ := fun z => 1 + (‖z‖ ^ 2) ^ D
  have hec : ContDiff ℝ 2 e := contDiff_const.add ((contDiff_norm_sq ℝ).pow D)
  have hed : Differentiable ℝ e := hec.differentiable (by norm_num)
  obtain ⟨s, hs0, hs1, hs⟩ := push hf hS1
  obtain ⟨c1, hc1, hc1'⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ S1, c ≤ ‖gd f z‖ := by
    rcases S1.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => absurd hz (by rw [h]; exact notMem_empty z)⟩
    · obtain ⟨z0, hz0, h1⟩ := hS1.exists_isMinOn h (f := fun z => ‖gd f z‖) (by fun_prop)
      exact ⟨_, norm_pos_iff.2 (gne z0 fun h => by rw [mS, h, norm_zero] at hz0; exact zero_ne_one hz0), fun z hz => h1 hz⟩
  let Ω : Set Z := Metric.closedBall 0 2
  have hΩ : IsCompact Ω := isCompact_closedBall _ _
  have hΩc : Convex ℝ Ω := convex_closedBall _ _
  have mΩ : ∀ z, z ∈ Ω ↔ ‖z‖ ≤ 2 := fun z => by simp [Ω]
  obtain ⟨C', hC'⟩ := hΩ.exists_bound_of_continuousOn (hec.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨C, hC0, hC⟩ : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ Ω, ‖fderiv ℝ e z‖ ≤ M := ⟨max C' 1, lt_max_of_lt_right one_pos, fun z hz => (hC' z hz).trans (le_max_left _ _)⟩
  obtain ⟨B', hB'⟩ := hS1.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Bd, hB0, hB⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ S1, f z ≤ M := ⟨max B' 0, le_max_right _ _, fun z hz => ((le_abs_self _).trans (hB' z hz)).trans (le_max_left _ _)⟩
  -- the constant ε
  let ε : ℝ := min (c1 / (4 * C)) (s * c1 ^ 2 / (16 * 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε * C ≤ c1 / 4 := by
    calc ε * C ≤ c1 / (4 * C) * C := mul_le_mul_of_nonneg_right (min_le_left _ _) hC0.le
      _ = c1 / 4 := by field_simp
  have hε2 : ε * 2 < s * c1 ^ 2 / 4 := by
    have : ε ≤ s * c1 ^ 2 / (16 * 1) := min_le_right _ _
    have : 0 < s * c1 ^ 2 := by positivity
    linarith
  let F : Z → ℝ := fun z => f z - ε * e z
  have hF : ContDiff ℝ 2 F := hf.sub (contDiff_const.mul hec)
  have ei : ∀ (g : G) z, e (g • z) = e z := fun g z => by show 1 + (‖g • z‖ ^ 2) ^ D = _; rw [hn]
  have hFi : ∀ (g : G) z, F (g • z) = F z := fun g z => by show f (g • z) - ε * e (g • z) = _; rw [hi, ei]
  have e1 : ∀ z, 1 ≤ e z := fun z => le_add_of_nonneg_right (by positivity)
  have hFf : ∀ z, 0 < F z → 0 < f z := fun z h => by
    have h' : 0 < f z - ε * e z := h
    have := mul_pos hε (one_pos.trans_le (e1 z)); linarith
  have nz : ∀ z, 0 < f z → z ≠ 0 := fun z h h' => by rw [h', f0] at h; exact lt_irrefl _ h
  -- the ray through a point
  have ray : ∀ (ρ : ℝ) (u : Z), 0 < ρ → ‖u‖ = 1 → F (ρ • u) = ρ ^ D * f u - ε * (1 + (ρ ^ D) ^ 2) := fun ρ u hρ hu => by
    show f (ρ • u) - ε * (1 + (‖ρ • u‖ ^ 2) ^ D) = _
    rw [hom ρ u hρ, norm_smul, hu, mul_one, Real.norm_of_nonneg hρ.le]; ring
  have unit : ∀ z : Z, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 ∧ ‖z‖ • (‖z‖⁻¹ • z) = z := fun z hz => ⟨by simp [norm_smul, hz], smul_inv_smul₀ (norm_ne_zero_iff.2 hz) z⟩
  have hFK : IsCompact {z | 0 ≤ F z} := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const hF.continuous) ((Metric.isBounded_closedBall (x := (0 : Z)) (r := max 1 (Bd / ε))).subset fun z hz => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h1 : ‖z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have h1 := not_le.1 h1
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
    obtain ⟨u1, u2⟩ := unit z hz0
    have h2 : 0 ≤ F z := hz
    rw [← u2, ray _ _ (one_pos.trans h1) u1] at h2
    have h3 := hB _ ((mS _).2 u1)
    have h4 : ‖z‖ ≤ ‖z‖ ^ D := le_self_pow₀ h1.le (by omega)
    have h5 : 0 < ‖z‖ ^ D := by positivity
    rw [le_div_iff₀ hε]
    have h6 : ‖z‖ ^ D * (ε * ‖z‖ ^ D) ≤ ‖z‖ ^ D * Bd := by nlinarith [mul_le_mul_of_nonneg_left h3 h5.le]
    have h7 := le_of_mul_le_mul_left h6 h5
    nlinarith
  have hF0 : ∀ z, F z = 0 → fderiv ℝ F z ≠ 0 := fun z hz h => by
    have hz0 : z ≠ 0 := fun h' => by
      have a1 : f z - ε * e z = 0 := hz
      rw [h', f0] at a1
      have := mul_pos hε (one_pos.trans_le (e1 (0 : Z))); linarith
    obtain ⟨u1, u2⟩ := unit z hz0
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
    -- the radial derivative
    have d1 : HasDerivAt (fun ρ : ℝ => F (ρ • z)) (fderiv ℝ F ((1 : ℝ) • z) z) 1 := by
      have a1 : HasDerivAt (fun t : ℝ => t • z) z 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
      exact ((hF.differentiable (by norm_num)) ((1 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) a1
    have d2 : HasDerivAt (fun ρ : ℝ => ρ ^ D * f z - ε * (1 + ρ ^ (2 * D) * (‖z‖ ^ 2) ^ D)) (D * f z - ε * (2 * D * (‖z‖ ^ 2) ^ D)) 1 := by
      have b1 := (hasDerivAt_pow D (1 : ℝ)).mul_const (f z)
      have b2 := (((hasDerivAt_pow (2 * D) (1 : ℝ)).mul_const ((‖z‖ ^ 2) ^ D)).const_add 1).const_mul ε
      refine (b1.sub b2).congr_deriv ?_
      rw [one_pow, one_pow]; push_cast; ring
    have d3 : (fun ρ : ℝ => F (ρ • z)) =ᶠ[𝓝 1] fun ρ => ρ ^ D * f z - ε * (1 + ρ ^ (2 * D) * (‖z‖ ^ 2) ^ D) := by
      filter_upwards [lt_mem_nhds one_pos] with ρ hρ
      show f (ρ • z) - ε * (1 + (‖ρ • z‖ ^ 2) ^ D) = _
      rw [hom ρ z hρ, norm_smul, mul_pow, Real.norm_of_nonneg hρ.le, mul_pow, pow_mul]
    have d4 := d1.unique (d2.congr_of_eventuallyEq d3)
    rw [one_smul, h, ContinuousLinearMap.zero_apply] at d4
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have d5 : f z = ε * (2 * (‖z‖ ^ 2) ^ D) := by
      have : (D : ℝ) * (f z - ε * (2 * (‖z‖ ^ 2) ^ D)) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hD0.ne'; linarith
    have d6 : f z - ε * (1 + (‖z‖ ^ 2) ^ D) = 0 := hz
    have d7 : (‖z‖ ^ 2) ^ D = 1 := by
      have : ε * ((‖z‖ ^ 2) ^ D - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hε.ne'; linarith
    have d8 : ‖z‖ = 1 := by
      rw [← pow_mul] at d7
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 d7
    have d9 : fderiv ℝ F z = fderiv ℝ f z - ε • fderiv ℝ e z := ((hfd z).hasFDerivAt.sub ((hed z).hasFDerivAt.const_mul ε)).fderiv
    rw [d9, sub_eq_zero] at h
    have k1 := hc1' z ((mS z).2 d8)
    have k2 : ‖gd f z‖ = ‖fderiv ℝ f z‖ := LinearIsometryEquiv.norm_map _ _
    rw [k2, h, norm_smul, Real.norm_of_nonneg hε.le] at k1
    have k3 := mul_le_mul_of_nonneg_left (hC z ((mΩ z).2 (by rw [d8]; norm_num))) hε.le
    linarith
  let V : SubMulAction G Z := ⟨{z | 0 < F z}, fun g z hz => by show 0 < F (g • z); rw [hFi]; exact hz⟩
  obtain ⟨I, i1, i2, i3, L, hL, hLc, hE⟩ := region hn hF hFi hFK hF0 V fun z => Iff.rfl
  refine ⟨I, i1, i2, i3, L, hL, hLc, GEquiv.trans (B := V) ?_ hE⟩
  -- the push from the sphere
  have pf : ∀ u, ‖u‖ = 1 → ∀ τ, 0 ≤ τ → τ ≤ s → f u + τ * ‖gd f u‖ ^ 2 / 2 ≤ f (u + τ • gd f u) := fun u hu => (hs u ((mS u).2 hu)).2
  have pe : ∀ u, ‖u‖ = 1 → ∀ τ, 0 ≤ τ → τ ≤ s → e (u + τ • gd f u) ≤ 2 + C * (τ * ‖gd f u‖) := fun u hu τ h0 h1 => by
    have a1 : u ∈ Ω := (mΩ u).2 (by rw [hu]; norm_num)
    have a2 : u + τ • gd f u ∈ Ω := (mΩ _).2 (by
      refine (norm_add_le _ _).trans ?_
      rw [hu, norm_smul, Real.norm_of_nonneg h0]
      have := (mul_le_mul_of_nonneg_right h1 (norm_nonneg (gd f u))).trans (hs u ((mS u).2 hu)).1
      linarith)
    have a3 := hΩc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hed z) hC a1 a2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0] at a3
    have a4 : e u = 2 := by show 1 + (‖u‖ ^ 2) ^ D = 2; rw [hu]; norm_num
    have := (le_abs_self _).trans a3
    linarith
  have pF : ∀ u, ‖u‖ = 1 → ∀ τ, 0 ≤ τ → τ ≤ s → f u - ε * 2 + τ * c1 ^ 2 / 4 ≤ F (u + τ • gd f u) := fun u hu τ h0 h1 => by
    have a1 := pf u hu τ h0 h1
    have a2 := mul_le_mul_of_nonneg_left (pe u hu τ h0 h1) hε.le
    have a3 := hc1' u ((mS u).2 hu)
    have a4 : ε * (C * (τ * ‖gd f u‖)) ≤ c1 / 4 * (τ * ‖gd f u‖) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε1 (by positivity)
    have a5 : c1 / 4 * (τ * ‖gd f u‖) ≤ τ * ‖gd f u‖ ^ 2 / 4 := by nlinarith [mul_nonneg h0 (norm_nonneg (gd f u))]
    have a6 : τ * c1 ^ 2 ≤ τ * ‖gd f u‖ ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc1.le a3 2) h0
    show _ ≤ f (u + τ • gd f u) - ε * e (u + τ • gd f u)
    linarith
  -- the normalization
  let nu : Z → Z := fun z => ‖z‖⁻¹ • z
  have nue : ∀ (g : G) z, nu (g • z) = g • nu z := fun g z => by show ‖g • z‖⁻¹ • g • z = g • ‖z‖⁻¹ • z; rw [hn, smul_comm g]
  have nuf : ∀ z, 0 < f z → 0 < f (nu z) := fun z hz => by
    show 0 < f (‖z‖⁻¹ • z)
    have := norm_pos_iff.2 (nz z hz)
    rw [hom _ _ (inv_pos.2 this)]; positivity
  have nuc : ∀ (Y : SubMulAction G Z), (∀ z ∈ Y, 0 < f z) → Continuous fun z : Y => nu z := fun Y hY =>
    (Continuous.inv₀ (by fun_prop) fun z : Y => norm_ne_zero_iff.2 (nz (z : Z) (hY z z.2))).smul continuous_subtype_val
  -- the radial homotopy
  have rad : ∀ z, 0 < F z → ∀ ρ, 0 < ρ → (ρ ≤ 1 ∧ ‖z‖ ≤ ρ ∨ 1 ≤ ρ ∧ ρ ≤ ‖z‖) → 0 < F (ρ • nu z) := fun z hz ρ hρ h => by
    have hz0 := nz z (hFf z hz)
    obtain ⟨u1, u2⟩ := unit z hz0
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
    rw [← u2, ray _ _ hr u1] at hz
    show 0 < F (ρ • (‖z‖⁻¹ • z))
    rw [ray _ _ hρ u1]
    have ha : 0 < ‖z‖ ^ D := by positivity
    have hb : 0 < ρ ^ D := by positivity
    have key : 0 ≤ (ρ ^ D - ‖z‖ ^ D) * (1 - ‖z‖ ^ D * ρ ^ D) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have b1 : ‖z‖ ^ D ≤ ρ ^ D := pow_le_pow_left₀ hr.le h2 D
        have b2 : ρ ^ D ≤ 1 := pow_le_one₀ hρ.le h1
        exact mul_nonneg (by linarith) (by nlinarith)
      · have b1 : ρ ^ D ≤ ‖z‖ ^ D := pow_le_pow_left₀ hρ.le h2 D
        have b2 : 1 ≤ ρ ^ D := one_le_pow₀ h1
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
    have h3 : 0 < ‖z‖ ^ D * (ρ ^ D * f (‖z‖⁻¹ • z) - ε * (1 + (ρ ^ D) ^ 2)) := by
      have c2 := mul_pos hb hz
      have c3 := mul_nonneg hε.le key
      nlinarith
    exact (mul_pos_iff_of_pos_left ha).1 h3
  have rho : ∀ z : Z, z ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) • nu z + u • z = ((1 - u) + u * ‖z‖) • nu z ∧ 0 < (1 - u) + u * ‖z‖ ∧ ((1 - u) + u * ‖z‖ ≤ 1 ∧ ‖z‖ ≤ (1 - u) + u * ‖z‖ ∨ 1 ≤ (1 - u) + u * ‖z‖ ∧ (1 - u) + u * ‖z‖ ≤ ‖z‖) := fun z hz u hu => by
    have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => rw [show u • z = u • (‖z‖ • nu z) by rw [(unit z hz).2]]
      module
    · rcases hu.1.eq_or_lt with h | h
      · rw [← h]; norm_num
      · have := mul_pos h hr; linarith [hu.2]
    · rcases le_total ‖z‖ 1 with h | h
      · left; constructor <;> nlinarith [hu.1, hu.2]
      · right; constructor <;> nlinarith [hu.1, hu.2]
  have hz1 : ∀ z, 0 < f z → ‖nu z‖ = 1 := fun z hz => (unit z (nz z hz)).1
  have hVf : ∀ z ∈ V, 0 < f z := fun z hz => hFf z hz
  have hUf : ∀ z ∈ U, 0 < f z := fun z hz => (hU z).1 hz
  have jV : ∀ z ∈ U, 0 < F (nu z + s • gd f (nu z)) := fun z hz => by
    have h1 := hUf z hz
    refine lt_of_lt_of_le ?_ (pF (nu z) (hz1 z h1) s hs0.le le_rfl)
    have := nuf z h1; linarith
  let j : C(U, V) := ⟨fun z => ⟨nu z + s • gd f (nu z), jV z z.2⟩, Continuous.subtype_mk ((nuc U hUf).add ((gc.comp (nuc U hUf)).const_smul s)) fun z => jV z z.2⟩
  let k : C(V, U) := ⟨fun z => ⟨z, (hU z).2 (hVf z z.2)⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  have je0 : ∀ (g : G) (z : Z), nu (g • z) + s • gd f (nu (g • z)) = g • (nu z + s • gd f (nu z)) := fun g z => by rw [nue, ge, smul_add, smul_comm g s]
  let nU : C(U, U) := ⟨fun z => ⟨nu z, (hU _).2 (nuf z (hUf z z.2))⟩, Continuous.subtype_mk (nuc U hUf) fun z => (hU _).2 (nuf z (hUf z z.2))⟩
  have nV1 : ∀ z, 0 < F z → 0 < F (nu z) := fun z hz => by
    have h : 0 < F ((1 : ℝ) • nu z) := by
      rcases le_total ‖z‖ 1 with h | h
      · exact rad z hz 1 one_pos (Or.inl ⟨le_rfl, h⟩)
      · exact rad z hz 1 one_pos (Or.inr ⟨le_rfl, h⟩)
    rwa [one_smul] at h
  let nV : C(V, V) := ⟨fun z => ⟨nu z, nV1 z z.2⟩, Continuous.subtype_mk (nuc V hVf) fun z => nV1 z z.2⟩
  have hseg : ∀ (z v : Z) (u : ℝ), (1 - u) • (z + s • v) + u • z = z + ((1 - u) * s) • v := fun z v u => by module
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - u) * s ∧ (1 - u) * s ≤ s := fun u hu => ⟨mul_nonneg (by linarith [hu.2]) hs0.le, mul_le_of_le_one_left hs0.le (by linarith [hu.1])⟩
  refine ⟨j, k, fun g z => Subtype.ext (je0 g z), fun g z => rfl, GHo.trans (f' := nU) ?_ ?_, GHo.trans (f' := nV) ?_ ?_⟩
  · refine line_ho (fun g z => Subtype.ext (je0 g z)) (fun g z => Subtype.ext (nue g z)) fun z u hu => ?_
    have h1 := hUf z z.2
    show (1 - u) • (nu z + s • gd f (nu z)) + u • nu z ∈ U
    rw [hseg, hU]
    have h2 := pf (nu z) (hz1 z h1) _ (hτ u hu).1 (hτ u hu).2
    have h3 : 0 ≤ (1 - u) * s * ‖gd f (nu z)‖ ^ 2 / 2 := div_nonneg (mul_nonneg (hτ u hu).1 (by positivity)) two_pos.le
    linarith [nuf z h1]
  · refine line_ho (fun g z => Subtype.ext (nue g z)) (fun g z => rfl) fun z u hu => ?_
    have h1 := hUf z z.2
    obtain ⟨a1, a2, -⟩ := rho z (nz z h1) u hu
    show (1 - u) • nu z + u • (z : Z) ∈ U
    rw [a1, hU, hom _ _ a2]
    exact mul_pos (by positivity) (nuf z h1)
  · refine line_ho (fun g z => Subtype.ext (je0 g z)) (fun g z => Subtype.ext (nue g z)) fun z u hu => ?_
    have h1 := hVf z z.2
    show 0 < F ((1 - u) • (nu z + s • gd f (nu z)) + u • nu z)
    rw [hseg]
    refine lt_of_lt_of_le ?_ (pF (nu z) (hz1 z h1) _ (hτ u hu).1 (hτ u hu).2)
    have h2 : 0 < F (nu z) := (nV z).2
    have h3 : F (nu z) = f (nu z) - ε * 2 := by show f (nu z) - ε * (1 + (‖nu z‖ ^ 2) ^ D) = _; rw [hz1 z h1]; norm_num
    have h4 : 0 ≤ (1 - u) * s * c1 ^ 2 / 4 := div_nonneg (mul_nonneg (hτ u hu).1 (by positivity)) (by norm_num)
    linarith
  · refine line_ho (fun g z => Subtype.ext (nue g z)) (fun g z => rfl) fun z u hu => ?_
    have h1 := hVf z z.2
    obtain ⟨a1, a2, a3⟩ := rho z (nz z h1) u hu
    show 0 < F ((1 - u) • nu z + u • (z : Z))
    rw [a1]
    exact rad z z.2 _ a2 a3
end Region

section Level
open MvPolynomial (eval)
open MILROT (GG Eu evE euL euL' euL_c euL'_c)
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem ev_cd {A E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : A → E → ℂ) (hl : ∀ i, ContDiff ℂ 2 (l i)) (P : MvPolynomial A ℂ) : ContDiff ℂ 2 fun x : E => eval (fun i => l i x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hl i)

/-- the open set `Re F > 0` of a complex form on a unitary representation -/
theorem coneC {G E : Type} [Group G] [Finite G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction G E] [N3RATL.UA G E] {F : E → ℂ} (hc : ContDiff ℂ 2 F) {D : ℕ} (hD : 1 ≤ D)
    (hi : ∀ (g : G) z, F (g • z) = F z) (hom : ∀ (c : ℂ) z, F (c • z) = c ^ D * F z) (hcr : ∀ z, z ≠ 0 → fderiv ℂ F z ≠ 0) (U : SubMulAction G E) (hU : ∀ z, z ∈ U ↔ 0 < (F z).re) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : MulAction G I) (L : Finset (Finset I)) (_ : GInv G L), F1.IsComplex L ∧ GEquiv G U (R L) := by
  have hs : ∀ (r : ℝ) (z : E), r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  haveI i1 : SMulCommClass G ℝ E := ⟨fun g r z => by rw [hs, hs]; exact N3RATL.UA.comm g _ z⟩
  letI i2 : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  haveI : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hf : ContDiff ℝ 2 fun z => (F z).re := Complex.reCLM.contDiff.comp (hc.restrict_scalars ℝ)
  refine cone (G := G) (Z := E) N3RATL.UA.nrm hf (fun g z => congrArg Complex.re (hi g z)) hD (fun r z _ => ?_) (fun z hz h => hcr z hz (ContinuousLinearMap.ext fun y => ?_)) U hU
  · show (F (r • z)).re = _
    rw [hs, hom, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  · have h1 : ∀ y, (fderiv ℂ F z y).re = 0 := fun y => by
      have h2 : HasFDerivAt (fun z => (F z).re) (Complex.reCLM.comp ((fderiv ℂ F z).restrictScalars ℝ)) z :=
        Complex.reCLM.hasFDerivAt.comp z (((hc.differentiable (by norm_num)) z).hasFDerivAt.restrictScalars ℝ)
      rw [h2.fderiv] at h
      exact DFunLike.congr_fun h y
    refine Complex.ext (h1 y) ?_
    have h3 := h1 (Complex.I • y)
    rw [map_smul, smul_eq_mul, Complex.I_mul_re] at h3
    show _ = (0 : ℂ).im
    rw [Complex.zero_im]; linarith

theorem levelG {G : Type} [Group G] [Finite G] [DistribMulAction G (B → ℂ)] [SMulCommClass G ℝ (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] [ContinuousConstSMul G (B → ℂ)] {D : ℕ} (hD : 1 ≤ D) {P : MvPolynomial B ℂ}
    (hF : MILROT.GoodF G D fun z => eval z P) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : MulAction G I) (L : Finset (Finset I)) (_ : GInv G L), F1.IsComplex L ∧ GEquiv G hF.M (R L) := by
  have hc : ContDiff ℂ 2 (evE G P) := ev_cd (E := Eu G B) (fun (i : B) z => (z : B → ℂ) i) (fun i => by
    let l : Eu G B →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (euL (G := G) (B := B))
    exact (LinearMap.toContinuousLinearMap l).contDiff) P
  let U : SubMulAction G (Eu G B) := ⟨{z | 0 < (evE G P z).re}, fun g z hz => by
    show 0 < (evE G P (g • z)).re
    rw [show evE G P (g • z) = evE G P z from hF.inv g z]; exact hz⟩
  obtain ⟨I, a1, a2, a3, L, a4, a5, a6⟩ := @coneC G (Eu G B) _ _ _ _ _ _ MILROT.euU (evE G P) hc D hD (fun g z => hF.inv g z) (fun c z => hF.hom c z) (MILROT.fdE hF) U fun z => Iff.rfl
  refine ⟨I, a1, a2, a3, L, a4, a5, GEquiv.trans (B := U) ?_ a6⟩
  let k : C(hF.U, U) := ⟨fun x => ⟨euL' x.1, x.2⟩, (euL'_c.comp continuous_subtype_val).subtype_mk _⟩
  let k' : C(U, hF.U) := ⟨fun x => ⟨euL (G := G) x.1, x.2⟩, (euL_c.comp continuous_subtype_val).subtype_mk _⟩
  exact hF.U_M.symm.trans ⟨k, k', fun _ _ => rfl, fun _ _ => rfl, ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩, ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩⟩

/-- **The Milnor fibre of a good form has the `G`-homotopy type of a finite `G`-complex.** -/
theorem level {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : MulAction (GG cs D) I) (L : Finset (Finset I)) (_ : GInv (GG cs D) L), F1.IsComplex L ∧ GEquiv (GG cs D) hP.Lev (R L) := by
  haveI : NeZero D := ⟨hD⟩
  exact levelG (G := GG cs D) (by omega) (hP.goodF hD)

/-- **Lemma 2.10, second sentence.** Hand proof and fidelity: the head of the file. -/
theorem level_cw {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : MulAction (GG cs D) X) (_ : ContinuousConstSMul (GG cs D) X) (_ : Topology.CWComplex (univ : Set X)) (_ : Topology.RelCWComplex.Finite (univ : Set X))
      (_ : N3LAT.NCW (GG cs D) X), GEquiv (GG cs D) hP.Lev X := by
  obtain ⟨I, a1, a2, a3, L, a4, a5, a6⟩ := level hD hP
  exact ⟨AbstractSimplicialComplex.Realization (N3REC.ChC L), inferInstance, inferInstance, inferInstance, inferInstance, AbstractSimplicialComplex.realizationCWComplex (N3REC.ChC L), inferInstance, N3REC.ncwO (N3REC.ChC L), a6.trans (N3REC.subdiv a5).symm⟩
end Level
end MilnorFibres.FiniteType
end
#print axioms MilnorFibres.FiniteType.level_cw
