/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LeDirect.Bounds

@[expose] public section

/-! # The eigenvalues along the cycles, on the cone and on the projective space

HAND PROOF. `H` is a finite set of linear forms, `b ∘ Q` is divisible by `b^(m+1)` for `b ∈ H`, `m ≥ 1`, `Q` is homogeneous of degree `D ≥ 2` and zero only at 0, and `dQ_x` is injective on `Y_x`, the intersection of the
hyperplanes of `H` through `x` (`IsReflMap`).
1. For `Y = Y_x₀` restrict `Q` to `Y` and use the module Bounds with the forms of `H` that are not 0 on `Y`: at `y ∈ Y` on no other hyperplane `Y_y = Y`. There are finitely many `Y`, so one `s > 1` serves for all. So each
   eigenvalue of `A = d(Q^r)_p` on `Y_p` has modulus `≥ s^r` (`expand_meet`).
2. `b ∘ dQ_x = 0` for `b(x) = 0`, so the image of `dQ_x` is in `Y_x`; the points of a periodic orbit have the same `Y`. So `A(E) ⊂ Y_p` and `A` is bijective on `Y_p`; `E = Y_p ⊕ ker A` (`cone`).
3. `A p = D^r p` (Euler). On `E/ℂp` let `T` be the map that `A` induces: `ker T` is the image of `ker A`, so its dimension is `n - dim Y_p`; `ker T² = ker T`; an eigenvector of `T` for `μ ≠ D^r` lifts to an eigenvector of
   `A` (`projective`). So each eigenvalue of `T` is 0 or has modulus `≥ s^r`. -/

open Metric Set Filter Topology Module

namespace LeDirect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `Y_x`: the intersection of the hyperplanes `b = 0`, `b ∈ H`, that contain `x` (the whole space if there are none) -/
def meet (H : Finset (E →L[ℂ] ℂ)) (x : E) : Submodule ℂ E where
  carrier := {v | ∀ b ∈ H, b x = 0 → b v = 0}
  add_mem' hu hv b hb hx := by rw [map_add, hu b hb hx, hv b hb hx, add_zero]
  zero_mem' b _ _ := map_zero b
  smul_mem' t u hu b hb hx := by rw [map_smul, hu b hb hx, smul_zero]

theorem self_mem_meet (H : Finset (E →L[ℂ] ℂ)) (x : E) : x ∈ meet H x := fun _ _ h => h

theorem meet_congr {H : Finset (E →L[ℂ] ℂ)} {x y : E} (h : ∀ b ∈ H, b x = 0 ↔ b y = 0) : meet H x = meet H y :=
  le_antisymm (fun _ hv b hb hy => hv b hb ((h b hb).2 hy)) (fun _ hv b hb hx => hv b hb ((h b hb).1 hx))

/-- the three properties of the map: (1) each `b ∘ Q` is divisible by `b ^ (m + 1)`, (3) `Q` is zero only at `0`,
(4) `dQ_x` is injective on `Y_x`. `Q` is `C¹` and homogeneous of degree `D`. -/
structure IsReflMap (H : Finset (E →L[ℂ] ℂ)) (m D : ℕ) (Q : E → E) : Prop where
  smooth : ContDiff ℂ 1 Q
  homog : ∀ (t : ℂ) x, Q (t • x) = t ^ D • Q x
  dvd : ∀ b ∈ H, ∃ a : E → ℂ, Differentiable ℂ a ∧ ∀ x, b (Q x) = b x ^ (m + 1) * a x
  zero : ∀ x, Q x = 0 → x = 0
  inj : ∀ x, ∀ v ∈ meet H x, fderiv ℂ Q x v = 0 → v = 0

/-- the derivative of a restriction to a subspace -/
theorem fderiv_restrict {Y : Submodule ℂ E} {F : E → E} {G : Y → Y} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ y : Y, (G y : E) = F y) (y v : Y) : (fderiv ℂ G y v : E) = fderiv ℂ F y v := by
  have h1 : HasFDerivAt (fun y : Y => (G y : E)) (Y.subtypeL.comp (fderiv ℂ G y)) y :=
    Y.subtypeL.hasFDerivAt.comp y (hG y).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Y => F y) ((fderiv ℂ F (y : E)).comp Y.subtypeL) y :=
    HasFDerivAt.comp y (hF (y : E)).hasFDerivAt Y.subtypeL.hasFDerivAt
  have h3 : (fun y : Y => (G y : E)) = fun y : Y => F y := funext h
  rw [h3] at h1
  exact DFunLike.congr_fun (h1.unique h2) v

variable {H : Finset (E →L[ℂ] ℂ)} {m D : ℕ} {Q : E → E}

theorem IsReflMap.vanish (h : IsReflMap H m D Q) {b : E →L[ℂ] ℂ} (hb : b ∈ H) {x : E} (hx : b x = 0) : b (Q x) = 0 := by
  obtain ⟨a, -, ha⟩ := h.dvd b hb
  rw [ha, hx, zero_pow (Nat.succ_ne_zero m), zero_mul]

theorem IsReflMap.vanish_iter (h : IsReflMap H m D Q) {b : E →L[ℂ] ℂ} (hb : b ∈ H) {x : E} (hx : b x = 0) (j : ℕ) : b (Q^[j] x) = 0 := by
  induction j with
  | zero => exact hx
  | succ j ih => rw [Function.iterate_succ_apply']; exact h.vanish hb ih

/-- C1 on one intersection of hyperplanes -/
theorem IsReflMap.expand_flat [FiniteDimensional ℂ E] (h : IsReflMap H m D Q) (hm : 1 ≤ m) (hD : 2 ≤ D) (x₀ : E) :
    ∃ s : ℝ, 1 < s ∧ ∀ (r : ℕ) (p : E), r ≠ 0 → Q^[r] p = p → (∀ b ∈ H, b p = 0 ↔ b x₀ = 0) →
      ∀ (μ : ℂ) (v : E), v ∈ meet H x₀ → v ≠ 0 → fderiv ℂ (Q^[r]) p v = μ • v → s ^ r ≤ ‖μ‖ := by
  classical
  set Y := meet H x₀ with hY
  have hmap : ∀ y ∈ Y, Q y ∈ Y := fun y hy b hb hx => h.vanish hb (hy b hb hx)
  let G : Y → Y := fun y => ⟨Q y, hmap y y.2⟩
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective Y.subtype Y.ker_subtype
  have hG : ContDiff ℂ 1 G := by
    have h1 : G = fun y : Y => LinearMap.toContinuousLinearMap π (Q (Y.subtypeL y)) := by
      funext y; exact (LinearMap.congr_fun hπ (G y)).symm
    rw [h1]
    exact (LinearMap.toContinuousLinearMap π).contDiff.comp (h.smooth.comp Y.subtypeL.contDiff)
  have hGQ : ∀ y : Y, (G y : E) = Q y := fun _ => rfl
  have hGr : ∀ (r : ℕ) (y : Y), (G^[r] y : E) = Q^[r] y := fun r y => by
    have h1 : Function.Semiconj (Subtype.val : Y → E) G Q := hGQ
    exact h1.iterate_right r y
  let A : Finset (Y →L[ℂ] ℂ) := (H.filter fun b => b x₀ ≠ 0).image fun b => b.comp Y.subtypeL
  have hAm : ∀ u : Y →L[ℂ] ℂ, u ∈ A ↔ ∃ b ∈ H, b x₀ ≠ 0 ∧ b.comp Y.subtypeL = u := by
    intro u; simp only [A, Finset.mem_image, Finset.mem_filter, and_assoc]
  obtain ⟨s, hs, hsb⟩ := expand_of_dvd hG hD (fun t y => Subtype.ext (h.homog t y))
    (fun y hy => Subtype.ext (h.zero y (congrArg Subtype.val hy))) A
    (by
      intro u hu
      obtain ⟨b, hb, -, rfl⟩ := (hAm u).1 hu
      obtain ⟨a, ha, hab⟩ := h.dvd b hb
      refine ⟨fun y => b y ^ (m - 1) * a y, ((b.continuous.comp continuous_subtype_val).pow _).mul (ha.continuous.comp continuous_subtype_val), fun y => ?_⟩
      show b (Q y) = b y ^ 2 * (b y ^ (m - 1) * a y)
      rw [hab, ← mul_assoc, ← pow_add]; congr 2; omega)
    (by
      intro y hy v hv
      have h1 : ∀ b ∈ H, b (y : E) = 0 ↔ b x₀ = 0 := fun b hb =>
        ⟨fun h2 => by_contra fun h3 => hy _ ((hAm _).2 ⟨b, hb, h3, rfl⟩) h2, fun h2 => y.2 b hb h2⟩
      have h2 : (fderiv ℂ G y v : E) = fderiv ℂ Q y v :=
        fderiv_restrict (h.smooth.differentiable one_ne_zero) (hG.differentiable one_ne_zero) hGQ y v
      rw [hv] at h2
      exact Subtype.ext (h.inj y v (by rw [meet_congr h1]; exact v.2) h2.symm))
  refine ⟨s, hs, fun r p hr hper hp μ v hv hv0 hμ => ?_⟩
  have hpY : p ∈ Y := by rw [hY, ← meet_congr hp]; exact self_mem_meet H p
  refine hsb r ⟨p, hpY⟩ hr (Subtype.ext (by rw [hGr]; exact hper)) (fun u hu => ?_) μ ⟨v, hv⟩
    (fun h0 => hv0 (congrArg Subtype.val h0)) (Subtype.ext ?_)
  · obtain ⟨b, hb, hb0, rfl⟩ := (hAm u).1 hu
    exact fun h0 => hb0 ((hp b hb).1 h0)
  · rw [fderiv_restrict ((h.smooth.differentiable one_ne_zero).iterate r) ((hG.differentiable one_ne_zero).iterate r) (hGr r)]
    exact hμ

/-- **C1 (expansion on the smallest intersection).** One `s > 1` serves for all `r` and all periodic points `p`:
each eigenvalue of `d(Q^r)_p` with an eigenvector in `Y_p` has modulus at least `s ^ r`. -/
theorem IsReflMap.expand_meet [FiniteDimensional ℂ E] (h : IsReflMap H m D Q) (hm : 1 ≤ m) (hD : 2 ≤ D) :
    ∃ s : ℝ, 1 < s ∧ ∀ (r : ℕ) (p : E), r ≠ 0 → Q^[r] p = p →
      ∀ (μ : ℂ) (v : E), v ∈ meet H p → v ≠ 0 → fderiv ℂ (Q^[r]) p v = μ • v → s ^ r ≤ ‖μ‖ := by
  classical
  have key : ∀ S : Finset (E →L[ℂ] ℂ), ∃ s : ℝ, 1 < s ∧ ∀ (r : ℕ) (p : E), r ≠ 0 → Q^[r] p = p → H.filter (fun b => b p = 0) = S →
      ∀ (μ : ℂ) (v : E), v ∈ meet H p → v ≠ 0 → fderiv ℂ (Q^[r]) p v = μ • v → s ^ r ≤ ‖μ‖ := by
    intro S
    by_cases hS : ∃ x₀ : E, H.filter (fun b => b x₀ = 0) = S
    · obtain ⟨x₀, rfl⟩ := hS
      obtain ⟨s, hs, h1⟩ := h.expand_flat hm hD x₀
      refine ⟨s, hs, fun r p hr hper hp μ v hv => ?_⟩
      have h2 : ∀ b ∈ H, b p = 0 ↔ b x₀ = 0 := fun b hb => by
        have := Finset.ext_iff.1 hp b
        simpa [hb] using this
      exact h1 r p hr hper h2 μ v (by rw [← meet_congr h2]; exact hv)
    · exact ⟨2, by norm_num, fun r p _ _ hp => absurd ⟨p, hp⟩ hS⟩
  choose s hs h1 using key
  have hne : (H.powerset.image s).Nonempty := ⟨s ∅, Finset.mem_image_of_mem _ (Finset.empty_mem_powerset H)⟩
  refine ⟨(H.powerset.image s).min' hne, ?_, fun r p hr hper μ v hv hv0 hμ => ?_⟩
  · obtain ⟨S, -, hS⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
    rw [← hS]; exact hs S
  · have h2 : (H.powerset.image s).min' hne ≤ s (H.filter fun b => b p = 0) :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
    have h3 : 0 ≤ (H.powerset.image s).min' hne := by
      obtain ⟨S, -, hS⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
      rw [← hS]; linarith [hs S]
    exact (pow_le_pow_left₀ h3 h2 r).trans (h1 _ r p hr hper rfl μ v hv hv0 hμ)

/-- Lemma 5, step 2: the image of `dQ_x` lies in `Y_x` -/
theorem IsReflMap.range_le (h : IsReflMap H m D Q) (hm : 1 ≤ m) (x v : E) : fderiv ℂ Q x v ∈ meet H x := by
  intro b hb hx
  obtain ⟨a, ha, hab⟩ := h.dvd b hb
  have h1 : HasFDerivAt (fun x => b (Q x)) (b.comp (fderiv ℂ Q x)) x :=
    b.hasFDerivAt.comp x (h.smooth.differentiable one_ne_zero x).hasFDerivAt
  have h2 : HasFDerivAt (fun x => b x ^ (m + 1) * a x) (b x ^ (m + 1) • fderiv ℂ a x + a x • (((m + 1 : ℕ) * b x ^ m) • b)) x := by
    have h3 := (b.hasFDerivAt (x := x)).pow (m + 1)
    have h4 := h3.fun_mul (ha x).hasFDerivAt
    simpa using h4
  have h3 : (fun x => b (Q x)) = fun x => b x ^ (m + 1) * a x := funext hab
  rw [h3] at h1
  have h4 := DFunLike.congr_fun (h1.unique h2) v
  simpa [hx, zero_pow (by omega : m ≠ 0)] using h4

/-- the hyperplanes through the points of a periodic orbit are the same -/
theorem IsReflMap.orbit_meet (h : IsReflMap H m D Q) {r : ℕ} (hr : r ≠ 0) {p : E} (hper : Q^[r] p = p) (j : ℕ) :
    meet H (Q^[j] p) = meet H p := by
  refine meet_congr fun b hb => ⟨fun h0 => ?_, fun h0 => h.vanish_iter hb h0 j⟩
  have h1 := h.vanish_iter hb h0 (r * j - j)
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hr)),
    Function.iterate_mul, Function.iterate_fixed hper] at h1

theorem IsReflMap.range_iter (h : IsReflMap H m D Q) (hm : 1 ≤ m) {r : ℕ} (hr : r ≠ 0) {p : E} (hper : Q^[r] p = p) (v : E) :
    fderiv ℂ (Q^[r]) p v ∈ meet H p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hd := h.smooth.differentiable one_ne_zero
  rw [Nat.succ_eq_add_one, Function.iterate_succ', fderiv_comp p (hd _) (hd.iterate r p), ← h.orbit_meet hr hper r]
  exact h.range_le hm _ _

/-- Euler: the radial eigenvalue -/
theorem IsReflMap.radial (h : IsReflMap H m D Q) {r : ℕ} {p : E} (hper : Q^[r] p = p) : fderiv ℂ (Q^[r]) p p = (D : ℂ) ^ r • p := by
  have h1 : ∀ (r : ℕ) (t : ℂ), Q^[r] (t • p) = t ^ D ^ r • Q^[r] p := by
    intro r t
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h.homog, ← pow_mul, ← pow_succ]
  have hd : Differentiable ℂ (Q^[r]) := (h.smooth.differentiable one_ne_zero).iterate r
  have h2 : HasDerivAt (fun t : ℂ => Q^[r] (t • p)) (fderiv ℂ (Q^[r]) p p) 1 := by
    have h3 : HasFDerivAt (Q^[r]) (fderiv ℂ (Q^[r]) p) ((1 : ℂ) • p) := by rw [one_smul]; exact (hd p).hasFDerivAt
    have h4 : HasDerivAt (fun t : ℂ => t • p) ((1 : ℂ) • p) 1 := (hasDerivAt_id (1 : ℂ)).smul_const p
    rw [one_smul] at h4
    exact h3.comp_hasDerivAt 1 h4
  have h5 : HasDerivAt (fun t : ℂ => t ^ D ^ r • p) (((D ^ r : ℕ) : ℂ) • p) 1 := by
    simpa using (hasDerivAt_pow (D ^ r) (1 : ℂ)).smul_const p
  have h6 : (fun t : ℂ => Q^[r] (t • p)) = fun t : ℂ => t ^ D ^ r • p := by funext t; rw [h1, hper]
  rw [h6] at h2
  rw [h2.unique h5]; push_cast; rfl

/-- **C2 on the cone.** With one `s > 1` for all periodic points: `E = Y_p ⊕ ker A` for `A = d(Q^r)_p`, the image of `A` is in `Y_p`, and each
eigenvalue of `A` is `0` or has modulus at least `s ^ r`. -/
theorem IsReflMap.cone [FiniteDimensional ℂ E] (h : IsReflMap H m D Q) (hm : 1 ≤ m) (hD : 2 ≤ D) :
    ∃ s : ℝ, 1 < s ∧ ∀ (r : ℕ) (p : E), r ≠ 0 → Q^[r] p = p →
      (∀ v, fderiv ℂ (Q^[r]) p v ∈ meet H p) ∧ IsCompl (meet H p) (fderiv ℂ (Q^[r]) p).ker ∧
      ∀ (μ : ℂ) (v : E), v ≠ 0 → fderiv ℂ (Q^[r]) p v = μ • v → μ = 0 ∨ s ^ r ≤ ‖μ‖ := by
  obtain ⟨s, hs, h1⟩ := h.expand_meet hm hD
  refine ⟨s, hs, fun r p hr hper => ?_⟩
  set A := fderiv ℂ (Q^[r]) p with hA
  have hrange : ∀ v, A v ∈ meet H p := h.range_iter hm hr hper
  have hinj : ∀ v ∈ meet H p, A v = 0 → v = 0 := fun v hv h0 => by
    by_contra hv0
    have h2 := h1 r p hr hper 0 v hv hv0 (by rw [← hA, h0, zero_smul])
    rw [norm_zero] at h2
    exact absurd h2 (not_le.2 (pow_pos (by linarith) r))
  refine ⟨hrange, ⟨?_, ?_⟩, fun μ v hv0 hμ => ?_⟩
  · rw [Submodule.disjoint_def]; exact fun v hv h0 => hinj v hv h0
  · rw [codisjoint_iff_le_sup]
    intro v _
    let B : meet H p →ₗ[ℂ] meet H p := (A : E →ₗ[ℂ] E).restrict fun v _ => hrange v
    have hB : Function.Injective B := (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (hinj v v.2 (congrArg Subtype.val hv))
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hB) ⟨A v, hrange v⟩
    have hw' : A (w : E) = A v := congrArg Subtype.val hw
    refine Submodule.mem_sup.2 ⟨w, w.2, v - w, ?_, by abel⟩
    show A (v - w) = 0
    rw [map_sub, hw', sub_self]
  · by_cases h0 : μ = 0
    · exact Or.inl h0
    · refine Or.inr (h1 r p hr hper μ v ?_ hv0 hμ)
      have h2 : v = μ⁻¹ • A v := by rw [hμ, smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [h2]; exact (meet H p).smul_mem _ (hrange v)

/-- the operator that `d(Q^r)_p` induces on `E / ℂ p`, the tangent space of the projective space at `[p]` -/
noncomputable def projReturn (h : IsReflMap H m D Q) {r : ℕ} {p : E} (hper : Q^[r] p = p) : (E ⧸ (ℂ ∙ p)) →ₗ[ℂ] (E ⧸ (ℂ ∙ p)) :=
  (ℂ ∙ p).mapQ (ℂ ∙ p) (fderiv ℂ (Q^[r]) p : E →ₗ[ℂ] E) (by
    rw [Submodule.span_singleton_le_iff_mem]
    show fderiv ℂ (Q^[r]) p p ∈ (ℂ ∙ p)
    rw [h.radial hper]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p))

/-- **C2 (complete cycle spectrum).** With one `s > 1` for all `r` and all nonzero periodic points `p`, `n = dim E` and `k = dim Y_p`:
the return operator `T` on `E / ℂ p` has a kernel of dimension `n - k`, `ker T² = ker T` (the eigenvalue `0` is semisimple, so its algebraic
multiplicity is `n - k`), the image of `T` has dimension `k - 1`, and each eigenvalue of `T` that is not `0` has modulus at least `s ^ r`. -/
theorem IsReflMap.projective [FiniteDimensional ℂ E] (h : IsReflMap H m D Q) (hm : 1 ≤ m) (hD : 2 ≤ D) :
    ∃ s : ℝ, 1 < s ∧ ∀ (r : ℕ) (p : E) (_ : r ≠ 0) (_ : p ≠ 0) (hper : Q^[r] p = p),
      finrank ℂ (LinearMap.ker (projReturn h hper)) + finrank ℂ (meet H p) = finrank ℂ E ∧
      LinearMap.ker (projReturn h hper ∘ₗ projReturn h hper) = LinearMap.ker (projReturn h hper) ∧
      finrank ℂ (LinearMap.range (projReturn h hper)) + 1 = finrank ℂ (meet H p) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (projReturn h hper) μ → μ = 0 ∨ s ^ r ≤ ‖μ‖ := by
  obtain ⟨s, hs, h1⟩ := h.cone hm hD
  refine ⟨s, hs, fun r p hr hp0 hper => ?_⟩
  obtain ⟨hrange, hcompl, heig⟩ := h1 r p hr hper
  set T := projReturn h hper with hT
  set A := fderiv ℂ (Q^[r]) p with hA
  have hTA : ∀ v : E, T (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A v) := fun v => rfl
  have hAp : A p = (D : ℂ) ^ r • p := h.radial hper
  have hDr : (D : ℂ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : D ≠ 0))
  have hmk : ∀ v : E, (Submodule.Quotient.mk v : E ⧸ (ℂ ∙ p)) = 0 ↔ ∃ c : ℂ, c • p = v := fun v => by
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
  -- the kernel
  have hker : LinearMap.ker T = A.ker.map (ℂ ∙ p).mkQ := by
    ext x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, hTA, hmk, Submodule.mem_map]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨v - (c / (D : ℂ) ^ r) • p, ?_, ?_⟩
      · show A _ = 0
        rw [map_sub, map_smul, hAp, smul_smul, div_mul_cancel₀ _ hDr, hc, sub_self]
      · rw [map_sub, map_smul]
        have : (ℂ ∙ p).mkQ p = 0 := (hmk p).2 ⟨1, one_smul _ _⟩
        rw [this, smul_zero, sub_zero]; rfl
    · rintro ⟨w, hw, hwv⟩
      have h2 : T (Submodule.Quotient.mk w) = T (Submodule.Quotient.mk v) := congrArg T hwv
      rw [hTA, hTA, show A w = 0 from hw] at h2
      exact (hmk _).1 (h2.symm.trans (Submodule.Quotient.mk_zero _))
  have hdisj : Disjoint A.ker (LinearMap.ker (ℂ ∙ p).mkQ) := by
    rw [Submodule.ker_mkQ, Submodule.disjoint_def]
    intro v hv hv'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv'
    have h2 : A (c • p) = 0 := hv
    rw [map_smul, hAp, smul_smul] at h2
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [(mul_eq_zero.1 h3).resolve_right hDr, zero_smul]
    · exact absurd h3 hp0
  have hkd : finrank ℂ (LinearMap.ker T) = finrank ℂ A.ker := by
    rw [hker]
    have hj : Function.Injective ((ℂ ∙ p).mkQ.domRestrict A.ker) := by
      rw [LinearMap.injective_domRestrict_iff]; first | exact hdisj.eq_bot | exact hdisj
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hj]
  have hsum : finrank ℂ (meet H p) + finrank ℂ A.ker = finrank ℂ E := Submodule.finrank_add_eq_of_isCompl hcompl
  have hq : finrank ℂ (E ⧸ (ℂ ∙ p)) + 1 = finrank ℂ E := by
    have := (ℂ ∙ p).finrank_quotient_add_finrank
    rwa [finrank_span_singleton hp0] at this
  have hrn := T.finrank_range_add_finrank_ker
  refine ⟨by omega, ?_, by omega, fun μ hμ => ?_⟩
  · refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have h2 : T (T (Submodule.Quotient.mk v)) = 0 := hx
      rw [hTA, hTA, hmk] at h2
      obtain ⟨c, hc⟩ := h2
      rw [LinearMap.mem_ker, hTA, hmk]
      refine ⟨c / (D : ℂ) ^ r, ?_⟩
      have h3 : A v - (c / (D : ℂ) ^ r) • p ∈ meet H p := (meet H p).sub_mem (hrange v) ((meet H p).smul_mem _ (self_mem_meet H p))
      have h4 : A v - (c / (D : ℂ) ^ r) • p ∈ A.ker := by
        show A _ = 0
        rw [map_sub, map_smul, hAp, smul_smul, div_mul_cancel₀ _ hDr, hc, sub_self]
      exact (sub_eq_zero.1 ((Submodule.disjoint_def.1 hcompl.disjoint) _ h3 h4)).symm
    · show T (T x) = 0
      rw [show T x = 0 from hx, map_zero]
  · obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h2 : T (Submodule.Quotient.mk v) = μ • Submodule.Quotient.mk v := hx.apply_eq_smul
    rw [hTA, ← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, hmk] at h2
    obtain ⟨c, hc⟩ := h2
    have hv0 : ∀ e : ℂ, v + e • p ≠ 0 := fun e he => hx.2 ((hmk v).2 ⟨-e, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left he).symm⟩)
    by_cases hμD : μ = (D : ℂ) ^ r
    · exact heig μ p hp0 (by rw [hμD]; exact hAp)
    · have h3 : μ - (D : ℂ) ^ r ≠ 0 := sub_ne_zero.2 hμD
      refine heig μ (v + (c / (μ - (D : ℂ) ^ r)) • p) (hv0 _) ?_
      have h4 : A v = μ • v + c • p := by rw [hc]; abel
      rw [map_add, map_smul, hAp, h4, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      congr 2
      field_simp
      ring

end LeDirect
