/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step76.XiBase
public import Library.ParkingComplex.Step76.Coord
public import Library.MilnorBase.RootSystem.FormBBridge
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A point near a real chamber

HAND PROOF. Let `y_i = g ω_i`, `y = ∑ y_i` and `θ = π/(h+2)`. The hypotheses give vertices `τ_i` on the rays `(y_i, 0)`, and `v_i⁺`, `v_i⁻` on the
rays `(cos θ y_i, ± sin θ y_i)`. The theorem `star_point` treats the point `(y, ε y)`, `ε > 0` small. For each `i`, `(y_i, ε y_i) = (1 - ε cos θ / sin
θ)(y_i, 0) + (ε / sin θ)(cos θ y_i, sin θ y_i)` (`node_plus`). So for small `ε` the point is a combination of the `τ_i` and `v_i⁺` with all
coefficients positive; as the rays of a facet are independent, it is in the cone of this facet and of no proper subset. If one side is `-`, the same
identity with `-sin θ` has the coefficient `-ε / sin θ < 0` at `v_i⁻` (`node_minus`), so the point is not in that cone. The facets have `2n` elements,
so the vertices are different, and this gives the coefficient at `v_i⁻` without other terms.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F76.StarPoint

open F1 F16 F74

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

section Helpers

/-- THE FIBRE COEFFICIENTS: summing `(∑ i, [f i = v] a i + [g i = v] b i) • ρ v` over a face that contains every `f i`
and every `g i` gives `∑ i, (a i • ρ (f i) + b i • ρ (g i))` (no injectivity needed). -/
private theorem sum_fibre {α β U : Type*} [Fintype β] [DecidableEq α] [AddCommGroup U] [Module ℝ U]
    (ρ : α → U) (F : Finset α) (f g : β → α) (a b : β → ℝ) (hf : ∀ i, f i ∈ F) (hg : ∀ i, g i ∈ F) :
    ∑ v ∈ F, (∑ i, ((if f i = v then a i else 0) + (if g i = v then b i else 0))) • ρ v =
      ∑ i, (a i • ρ (f i) + b i • ρ (g i)) := by
  simp_rw [Finset.sum_smul, add_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq, ite_eq_left (hf i), ite_eq_left (hg i)]

/-- A fibre coefficient with nonnegative data is nonnegative. -/
private theorem fib_nonneg {α β : Type*} [Fintype β] [DecidableEq α] (f g : β → α) {a b : β → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (v : α) :
    0 ≤ ∑ i, ((if f i = v then a i else 0) + (if g i = v then b i else 0)) :=
  Finset.sum_nonneg fun i _ => add_nonneg (ite_nonneg (ha i) le_rfl) (ite_nonneg (hb i) le_rfl)

/-- The fibre coefficient at `f j` is positive when `a j` is. -/
private theorem fib_pos_left {α β : Type*} [Fintype β] [DecidableEq α] (f g : β → α) {a b : β → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {j : β} (hj : 0 < a j) :
    0 < ∑ i, ((if f i = f j then a i else 0) + (if g i = f j then b i else 0)) := by
  refine Finset.sum_pos' (fun i _ => add_nonneg (ite_nonneg (ha i) le_rfl) (ite_nonneg (hb i) le_rfl))
    ⟨j, Finset.mem_univ j, ?_⟩
  rw [ite_eq_left (rfl : f j = f j)]
  exact add_pos_of_pos_of_nonneg hj (ite_nonneg (hb j) le_rfl)

/-- The fibre coefficient at `g j` is positive when `b j` is. -/
private theorem fib_pos_right {α β : Type*} [Fintype β] [DecidableEq α] (f g : β → α) {a b : β → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) {j : β} (hj : 0 < b j) :
    0 < ∑ i, ((if f i = g j then a i else 0) + (if g i = g j then b i else 0)) := by
  refine Finset.sum_pos' (fun i _ => add_nonneg (ite_nonneg (ha i) le_rfl) (ite_nonneg (hb i) le_rfl))
    ⟨j, Finset.mem_univ j, ?_⟩
  rw [ite_eq_left (rfl : g j = g j)]
  exact add_pos_of_nonneg_of_pos (ite_nonneg (ha j) le_rfl) hj

/-- With `g` injective and `g j` outside the image of `f`, the fibre coefficient at `g j` is `b j`. -/
private theorem fib_eq_right {α β : Type*} [Fintype β] [DecidableEq α] (f g : β → α) (a b : β → ℝ) {j : β}
    (hd : ∀ i, f i ≠ g j) (hi : ∀ i, g i = g j → i = j) :
    ∑ i, ((if f i = g j then a i else 0) + (if g i = g j then b i else 0)) = b j := by
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_right (hd j), ite_eq_left rfl, zero_add]
  · intro i _ hij
    rw [ite_eq_right (hd i), ite_eq_right (fun h => hij (hi i h)), add_zero]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- `2n` vertices in `f(B) ∪ g(B)` (`n = |B|`) force `g` injective and the two images disjoint. -/
private theorem inj_disj_of_card {α β : Type*} [Fintype β] [DecidableEq α] (f g : β → α)
    (h : (Finset.univ.image f ∪ Finset.univ.image g).card = 2 * Fintype.card β) :
    Function.Injective g ∧ ∀ i j, f i ≠ g j := by
  have h1 := Finset.card_union_add_card_inter (Finset.univ.image f) (Finset.univ.image g)
  have h2 : (Finset.univ.image f).card ≤ Fintype.card β :=
    Finset.card_image_le.trans Finset.card_univ.le
  have h3 : (Finset.univ.image g).card ≤ Fintype.card β :=
    Finset.card_image_le.trans Finset.card_univ.le
  have h4 : (Finset.univ.image f ∩ Finset.univ.image g).card = 0 := by omega
  have h5 : (Finset.univ.image g).card = (Finset.univ : Finset β).card := by
    rw [Finset.card_univ]
    omega
  have hinj := Finset.card_image_iff.mp h5
  refine ⟨fun i j hij => hinj (by simp) (by simp) hij, fun i j hij => ?_⟩
  have hmem : f i ∈ Finset.univ.image f ∩ Finset.univ.image g :=
    Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f (Finset.mem_univ i),
      hij ▸ Finset.mem_image_of_mem g (Finset.mem_univ j)⟩
  rw [Finset.card_eq_zero.mp h4] at hmem
  simp at hmem

/-- THE NODE IDENTITY, `+` side: `(y, ε y) = (1 - ε c/s) (y, 0) + (ε/s) (c y, s y)`, written over the rays
`t (y, 0)` and `u (c y, s y)`. -/
private theorem node_plus {V : Type*} [AddCommGroup V] [Module ℝ V] (y : V) {t u c s ε : ℝ}
    (ht : t ≠ 0) (hu : u ≠ 0) (hs : s ≠ 0) :
    ((1 - ε * c / s) / t) • (t • ((y, 0) : V × V)) + ((ε / s) / u) • (u • ((c • y, s • y) : V × V)) =
      (y, ε • y) := by
  have h1 : (1 - ε * c / s) / t * t = 1 - ε * c / s := div_mul_cancel₀ _ ht
  have h2 : ε / s / u * u = ε / s := div_mul_cancel₀ _ hu
  have h3 : (1 - ε * c / s) + ε / s * c = 1 := by ring
  have h4 : ε / s * s = ε := div_mul_cancel₀ _ hs
  rw [smul_smul, smul_smul, h1, h2]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_smul]
    rw [← add_smul, h3, one_smul]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, smul_smul]
    rw [h4]

/-- THE NODE IDENTITY, `-` side: `(y, ε y) = (1 + ε c/s) (y, 0) + (-ε/s) (c y, -s y)`, written over the rays
`t (y, 0)` and `w (c y, -(s y))`. -/
private theorem node_minus {V : Type*} [AddCommGroup V] [Module ℝ V] (y : V) {t w c s ε : ℝ}
    (ht : t ≠ 0) (hw : w ≠ 0) (hs : s ≠ 0) :
    ((1 + ε * c / s) / t) • (t • ((y, 0) : V × V)) + ((-ε / s) / w) • (w • ((c • y, -(s • y)) : V × V)) =
      (y, ε • y) := by
  have h1 : (1 + ε * c / s) / t * t = 1 + ε * c / s := div_mul_cancel₀ _ ht
  have h2 : -ε / s / w * w = -ε / s := div_mul_cancel₀ _ hw
  have h3 : (1 + ε * c / s) + -ε / s * c = 1 := by ring
  have h4 : -(-ε / s * s) = ε := by rw [div_mul_cancel₀ _ hs, neg_neg]
  rw [smul_smul, smul_smul, h1, h2]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_smul]
    rw [← add_smul, h3, one_smul]
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, smul_neg, smul_smul]
    rw [← neg_smul, h4]

end Helpers

section Statements

variable {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem star_point (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hC1 : XiUnfolded cs χ ω k)
    (g : W) (τ vp vm : B → XiVtx B)
    (hτ : ∀ i, OnRay (xiRay χ k (τ i)) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ)))
    (hvp : ∀ i, OnRay (xiRay χ k (vp i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i)))
    (hvm : ∀ i, OnRay (xiRay χ k (vm i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        -(Real.sin (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i))))
    (hfac : ∀ e : B → Bool,
      Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i) ∈ xiFacets cs χ ω k) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)),
          ε • (∑ i, CoxeterSystem.geometricRepresentation cs g (ω i))) ∈
        coneOf (xiRay χ k) (Finset.univ.image τ ∪ Finset.univ.image vp) ∧
      (∀ s, s ⊂ Finset.univ.image τ ∪ Finset.univ.image vp →
        ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)),
          ε • (∑ i, CoxeterSystem.geometricRepresentation cs g (ω i))) ∉ coneOf (xiRay χ k) s) ∧
      ∀ e : B → Bool, (∃ i, e i = false) →
        ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)),
          ε • (∑ i, CoxeterSystem.geometricRepresentation cs g (ω i))) ∉
          coneOf (xiRay χ k) (Finset.univ.image τ ∪ Finset.univ.image (fun i => if e i then vp i else vm i)) := by
  unfold OnRay at hτ hvp hvm
  choose t ht hteq using hτ
  choose u hu hueq using hvp
  choose w hw hweq using hvm
  set cθ := Real.cos (Real.pi / ((χ.order : ℝ) + 2)) with hcθ_def
  set sθ := Real.sin (Real.pi / ((χ.order : ℝ) + 2)) with hsθ_def
  have hh : (0 : ℝ) ≤ χ.order := Nat.cast_nonneg _
  have hθ0 : 0 < Real.pi / ((χ.order : ℝ) + 2) := div_pos Real.pi_pos (by linarith)
  have hθ1 : Real.pi / ((χ.order : ℝ) + 2) < Real.pi := div_lt_self Real.pi_pos (by linarith)
  have hθ2 : Real.pi / ((χ.order : ℝ) + 2) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
  have hsθ : 0 < sθ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hcθ : 0 ≤ cθ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ2⟩
  have hind : ∀ F ∈ xiFacets cs χ ω k, LinearIndependent ℝ (fun a : F => xiRay χ k (a : XiVtx B)) :=
    fun F hF => hC1.1 F (by rw [F76.XiBase.facets_xi]; exact hF)
  have hFp : Finset.univ.image τ ∪ Finset.univ.image vp ∈ xiFacets cs χ ω k := by
    have h := hfac (fun _ => true)
    have hv : (fun i => if (fun _ : B => true) i then vp i else vm i) = vp := funext fun i => ite_eq_left rfl
    rwa [hv] at h
  have hrep : ∀ (ε : ℝ) (f : B → XiVtx B) (a b : B → ℝ),
      (∀ i, a i • xiRay χ k (τ i) + b i • xiRay χ k (f i) =
        (CoxeterSystem.geometricRepresentation cs g (ω i),
          ε • CoxeterSystem.geometricRepresentation cs g (ω i))) →
      ((∑ i, CoxeterSystem.geometricRepresentation cs g (ω i)),
          ε • (∑ i, CoxeterSystem.geometricRepresentation cs g (ω i))) =
        ∑ v ∈ Finset.univ.image τ ∪ Finset.univ.image f,
          (∑ i, ((if τ i = v then a i else 0) + (if f i = v then b i else 0))) • xiRay χ k v := by
    intro ε f a b hnode
    rw [sum_fibre (xiRay χ k) (Finset.univ.image τ ∪ Finset.univ.image f) τ f a b
      (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem τ (Finset.mem_univ i)))
      (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ i)))]
    simp_rw [hnode]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.smul_sum]
  refine ⟨sθ / (cθ + 1), div_pos hsθ (by linarith), fun ε hε hεlt => ?_⟩
  have hεc : ε * cθ < sθ := by
    have h1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < cθ + 1)).mp hεlt
    nlinarith
  have hpos1 : 0 < 1 - ε * cθ / sθ := by
    have : ε * cθ / sθ < 1 := (div_lt_one hsθ).mpr hεc
    linarith
  have haP : ∀ i, 0 < (1 - ε * cθ / sθ) / t i := fun i => div_pos hpos1 (ht i)
  have hbP : ∀ i, 0 < (ε / sθ) / u i := fun i => div_pos (div_pos hε hsθ) (hu i)
  have hbM : ∀ i, (-ε / sθ) / w i < 0 := fun i =>
    div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hsθ) (hw i)
  have hrepP := hrep ε vp (fun i => (1 - ε * cθ / sθ) / t i) (fun i => (ε / sθ) / u i) (fun i => by
    rw [hteq i, hueq i]
    exact node_plus _ (ht i).ne' (hu i).ne' hsθ.ne')
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [hrepP]
    simp only [coneOf, Set.mem_ofPred_eq]
    exact ⟨_, fun v _ => fib_nonneg τ vp (fun i => (haP i).le) (fun i => (hbP i).le) v, rfl⟩
  ·
    intro s' hs'
    rw [hrepP]
    refine F76.Coord.sum_not_mem_coneOf_of_ssubset (hind _ hFp) (fun v hv => ?_) hs'
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      exact fib_pos_left τ vp (fun i => (haP i).le) (fun i => (hbP i).le) (haP j)
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
      exact fib_pos_right τ vp (fun i => (haP i).le) (fun i => (hbP i).le) (hbP j)
  ·
    rintro e ⟨i0, hi0⟩
    obtain ⟨hinj, hdisj⟩ := inj_disj_of_card τ (fun i => if e i then vp i else vm i)
      (F76.XiBase.card_of_mem_xiFacets cs χ ω k _ (hfac e))
    have hnodeE : ∀ i,
        (if e i then (1 - ε * cθ / sθ) / t i else (1 + ε * cθ / sθ) / t i) • xiRay χ k (τ i) +
          (if e i then (ε / sθ) / u i else (-ε / sθ) / w i) • xiRay χ k (if e i then vp i else vm i) =
        (CoxeterSystem.geometricRepresentation cs g (ω i),
          ε • CoxeterSystem.geometricRepresentation cs g (ω i)) := by
      intro i
      split_ifs with h
      · rw [hteq i, hueq i]
        exact node_plus _ (ht i).ne' (hu i).ne' hsθ.ne'
      · rw [hteq i, hweq i]
        exact node_minus _ (ht i).ne' (hw i).ne' hsθ.ne'
    rw [hrep ε (fun i => if e i then vp i else vm i)
      (fun i => if e i then (1 - ε * cθ / sθ) / t i else (1 + ε * cθ / sθ) / t i)
      (fun i => if e i then (ε / sθ) / u i else (-ε / sθ) / w i) hnodeE]
    refine F76.Coord.sum_not_mem_coneOf_of_neg (hind _ (hfac e))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i0))) ?_
    have hneg : (if e i0 then (ε / sθ) / u i0 else (-ε / sθ) / w i0) < 0 := by
      simpa [hi0] using hbM i0
    exact (fib_eq_right τ (fun i => if e i then vp i else vm i)
      (fun i => if e i then (1 - ε * cθ / sθ) / t i else (1 + ε * cθ / sθ) / t i)
      (fun i => if e i then (ε / sθ) / u i else (-ε / sθ) / w i)
      (fun i => hdisj i i0) (fun i h => hinj h)).trans_lt hneg

end Statements

end F76.StarPoint
