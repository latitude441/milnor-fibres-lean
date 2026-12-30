/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.FaceCuts
import MilnorFibres.ShortProofs.DiscForms

/-!
# Section 7.2: the complement of an arc in the sphere

HAND PROOF. Let `E = e([0,1])` be an arc in the sphere `ℙ(V)`, `dim V = 2`.
1. (`arc_ne`) `E` is not the sphere: the sphere without the point `e(1/2)` is connected, and `E` without this point is not.
2. Take a basis `p, q` of `V` such that `[p]` is not in `E`, `e(0) = [p - q]` and `e(1) = [p + q]`. The map `ψ(w) = [(w² + 1) p + 2w q]` from `ℂ` to the sphere is onto, continuous and open, and `ψ(w) = ψ(w')` only for `w = w'` or `w w' = 1`. In the coordinate `z` of `[zp + q]` it is `z = (w + 1/w)/2`, with the branch points `±1`.
3. The inner part of `E` has a continuous lift `w(t)`: with `z = z(t)` take a continuous square root `r` of `(z+1)/(z-1)` and `w = (r+1)/(r-1)`. It extends to the ends with the values `-1` and `1`. The paths `w` and `1/w` meet only at the ends, so `K = ψ⁻¹(E)` is a Jordan curve. By the theorem of Schoenflies there is a homeomorphism `Φ` of the plane that takes the unit circle to `K`. Let `U_1, U_2` be the images of the open disc and of the outside.
4. `U_1` is connected, so either `1/w ∈ U_1` for all `w ∈ U_1`, or `1/w ∈ U_2` for all `w ≠ 0` in `U_1`. In the first case `ψ(U_1)` and `ψ(U_2)` are open and disjoint and cover the complement of `E`. This is impossible, because the complement of an arc is connected (`Schoenflies.arc_complement`). So the second case holds, and `ψ` is injective on `U_1`. The set `ψ(U_1)` is open, and its union with `E` is compact. So it is the complement of `E`, again because this is connected.
Thus `ψ ∘ Φ` presents the complement of `E` as an open disc.

FIDELITY STATEMENT. Lemmas for `MilnorFibres.PlaneGraph.schoenflies_faces`. No cited hypothesis.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FaceSteps
open Set Metric Topology Filter DiscCuts Projectivization
open scoped LinearAlgebra.Projectivization

theorem halves {G : ℝ → ℂ} (hG : Continuous G) {θ ε : ℝ} {P M : Set ℂ} (hP : IsClosed P) (hM : IsClosed M) (h : ∀ t, |t - θ| < ε → G t ∈ P ∨ G t ∈ M) (hn : ∀ t, |t - θ| < ε → t ≠ θ → G t ∈ P → G t ∈ M → False)
    (h0 : G θ ∈ P ∧ G θ ∈ M) {J : Set ℝ} (hJ : IsPreconnected J) (hs : ∀ t ∈ J, |t - θ| < ε ∧ t ≠ θ) : (∀ t ∈ insert θ J, G t ∈ P) ∨ ∀ t ∈ insert θ J, G t ∈ M := by
  have h3 := isPreconnected_iff_subset_of_disjoint.1 (hJ.image G hG.continuousOn) _ _ hP.isOpen_compl hM.isOpen_compl (by
    rintro _ ⟨t, ht, rfl⟩
    by_contra hh
    rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at hh
    exact hn t (hs t ht).1 (hs t ht).2 hh.1 hh.2) (by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨t, ht, rfl⟩, h4, h5⟩
    exact (h t (hs t ht).1).elim h4 h5)
  rcases h3 with h3 | h3
  · right; rintro t (rfl | ht)
    · exact h0.2
    · exact (h t (hs t ht).1).resolve_left (h3 ⟨t, ht, rfl⟩)
  · left; rintro t (rfl | ht)
    · exact h0.1
    · exact (h t (hs t ht).1).resolve_right (h3 ⟨t, ht, rfl⟩)

theorem two_sides {T : Type} {g : ℂ → T} {θ ε : ℝ} (ε0 : 0 < ε) (half : ∀ J : Set ℝ, IsPreconnected J → (∀ t ∈ J, |t - θ| < ε ∧ t ≠ θ) → InjOn g (ex '' insert θ J)) :
    ∃ ε > 0, InjOn g (ex '' Ico θ (θ + ε)) ∧ InjOn g (ex '' Ioc (θ - ε) θ) := by
  refine ⟨ε, ε0, ?_, ?_⟩
  · refine (half (Ioo θ (θ + ε)) isPreconnected_Ioo fun t ht => ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne'⟩).mono (image_mono fun t ht => ?_)
    rcases ht.1.eq_or_lt with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr ⟨h', ht.2⟩
  · refine (half (Ioo (θ - ε) θ) isPreconnected_Ioo fun t ht => ⟨abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.2.ne⟩).mono (image_mono fun t ht => ?_)
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨ht.1, h'⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- `p, q` is a basis -/
def Bas (p q : V) : Prop := (∀ a b : ℂ, a • p + b • q = 0 → a = 0 ∧ b = 0) ∧ ∀ v : V, ∃ a b : ℂ, a • p + b • q = v

theorem pair (h2 : Module.finrank ℂ V = 2) {p q : V} (hp : p ≠ 0) (hq : q ≠ 0) (h : mk ℂ p hp ≠ mk ℂ q hq) : Bas p q := by
  haveI : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (by rw [h2]; norm_num)
  have li : ∀ a b : ℂ, a • p + b • q = 0 → a = 0 ∧ b = 0 := fun a b hh => by
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add] at hh; exact ⟨ha, (smul_eq_zero.1 hh).resolve_right hq⟩
    · exfalso
      refine h ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨-(a⁻¹ * b), ?_⟩)
      have h1 : a⁻¹ • (a • p + b • q) = 0 := by rw [hh, smul_zero]
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
      rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left h1).symm
  refine ⟨li, fun v => ?_⟩
  have l2 : LinearIndependent ℂ ![p, q] := LinearIndependent.pair_iff.2 li
  have sp := l2.span_eq_top_of_card_eq_finrank (by rw [h2]; rfl)
  have : v ∈ Submodule.span ℂ (range ![p, q]) := by rw [sp]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty] at this
  exact Submodule.mem_span_pair.1 this

section Model
variable {p q : V} (hb : Bas p q)
include hb
theorem nz {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : a • p + b • q ≠ 0 := fun hh => h.elim (fun h => h (hb.1 a b hh).1) fun h => h (hb.1 a b hh).2
theorem co {a b a' b' : ℂ} (h : a • p + b • q = a' • p + b' • q) : a = a' ∧ b = b' := by
  have := hb.1 (a - a') (b - b') (by rw [sub_smul, sub_smul]; rw [← sub_eq_zero] at h; rw [← h]; abel)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩
omit hb in
theorem psi_or (w : ℂ) : w ^ 2 + 1 ≠ 0 ∨ 2 * w ≠ 0 := by
  by_cases h : w = 0
  · left; rw [h]; norm_num
  · right; exact mul_ne_zero two_ne_zero h
/-- the double cover of the sphere by the plane -/
def psi (w : ℂ) : ℙ ℂ V := mk ℂ ((w ^ 2 + 1) • p + (2 * w) • q) (nz hb (psi_or w))
def chi (z : ℂ) : ℙ ℂ V := mk ℂ (z • p + (1 : ℂ) • q) (nz hb (Or.inr one_ne_zero))

theorem psi_eq {w w' : ℂ} : psi hb w = psi hb w' ↔ w = w' ∨ w * w' = 1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h
    rw [smul_add, smul_smul, smul_smul] at ha
    obtain ⟨h1, h2⟩ := co hb ha
    have h3 : (w - w') * (w * w' - 1) = 0 := by linear_combination -w' * h1 + (w' ^ 2 + 1) / 2 * h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (sub_eq_zero.1 h4)
    · exact Or.inr (sub_eq_zero.1 h4)
  · rintro (rfl | h)
    · rfl
    · refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨w ^ 2, ?_⟩
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      · linear_combination (w * w' + 1) * h
      · linear_combination 2 * w * h
theorem psi_chi {w : ℂ} (hw : w ≠ 0) : psi hb w = chi hb ((w ^ 2 + 1) / (2 * w)) := by
  refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨2 * w, ?_⟩
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp
theorem chi_inj : Function.Injective (chi hb) := fun z z' h => by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h
  rw [smul_add, smul_smul, smul_smul] at ha
  obtain ⟨h1, h2⟩ := co hb ha
  rw [mul_one] at h2; rw [h2, one_mul] at h1; exact h1.symm
theorem chi_ne (z : ℂ) : chi hb z ≠ psi hb 0 := fun h => by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).1 h
  rw [smul_add, smul_smul, smul_smul] at ha
  have := (co hb ha).2; simp at this
theorem onto (x : ℙ ℂ V) : x = psi hb 0 ∨ ∃ z, x = chi hb z := by
  induction x using Projectivization.ind with
  | h v hv =>
    obtain ⟨a, b, rfl⟩ := hb.2 v
    by_cases h : b = 0
    · left
      refine (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, ?_⟩
      rw [smul_add, smul_smul, smul_smul, h]; congr 2 <;> ring
    · right
      refine ⟨a / b, (mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨b, ?_⟩⟩
      rw [smul_add, smul_smul, smul_smul]; congr 2 <;> field_simp
theorem chi_psi (z : ℂ) : ∃ w ≠ 0, psi hb w = chi hb z ∧ w ^ 2 + 1 = 2 * z * w := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) (n := 2) (by norm_num)
  have h1 : (z + u) ^ 2 + 1 = 2 * z * (z + u) := by linear_combination hu
  have h2 : z + u ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  refine ⟨z + u, h2, ?_, h1⟩
  rw [psi_chi hb h2, h1]; congr 1; field_simp
theorem psi_onto (x : ℙ ℂ V) : ∃ w, psi hb w = x := by
  rcases onto hb x with rfl | ⟨z, rfl⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨w, -, h, -⟩ := chi_psi hb z; exact ⟨w, h⟩
theorem psi_cont : Continuous (psi hb) := continuous_mk (by fun_prop) _
theorem chi_cont : Continuous (chi hb) := continuous_mk (by fun_prop) _
theorem psi_open [T2Space (ℙ ℂ V)] : IsOpenMap (psi hb) := fun U hU => by
  have o2 : IsOpen {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ U} := continuousOn_inv₀.isOpen_inter_preimage isOpen_ne hU
  have : (psi hb '' U)ᶜ = psi hb '' (closedBall 0 1 \ (U ∪ {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ U})) := by
    ext x; constructor
    · intro hx
      obtain ⟨w, rfl⟩ := psi_onto hb x
      have h1 : ∀ w', psi hb w' = psi hb w → w' ∉ U ∪ {w : ℂ | w ≠ 0 ∧ w⁻¹ ∈ U} := by
        rintro w' h (h' | ⟨h', h3⟩)
        · exact hx ⟨w', h', h⟩
        · exact hx ⟨w'⁻¹, h3, by rw [← h]; exact (psi_eq hb).2 (Or.inr (inv_mul_cancel₀ h'))⟩
      by_cases h : ‖w‖ ≤ 1
      · exact ⟨w, ⟨mem_closedBall_zero_iff.2 h, h1 w rfl⟩, rfl⟩
      · have h2 : w ≠ 0 := fun h' => h (by rw [h', norm_zero]; exact zero_le_one)
        have h3 : psi hb w⁻¹ = psi hb w := (psi_eq hb).2 (Or.inr (inv_mul_cancel₀ h2))
        exact ⟨w⁻¹, ⟨mem_closedBall_zero_iff.2 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 h).le), h1 _ h3⟩, h3⟩
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩ ⟨u, hu, h⟩
      rcases (psi_eq hb).1 h with rfl | h
      · exact hw (Or.inl hu)
      · have h0 : w ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact zero_ne_one h
        exact hw (Or.inr ⟨h0, by rw [← eq_inv_of_mul_eq_one_left h]; exact hu⟩)
  rw [← isClosed_compl_iff, this]
  exact (((isCompact_closedBall (0 : ℂ) 1).diff (hU.union o2)).image (psi_cont hb)).isClosed
theorem chi_open [T2Space (ℙ ℂ V)] : IsOpenEmbedding (chi hb) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (chi_cont hb) (chi_inj hb) fun U hU => ?_
  have o : IsOpen {w : ℂ | w ≠ 0 ∧ (w ^ 2 + 1) / (2 * w) ∈ U} := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun w : ℂ => (w ^ 2 + 1) / (2 * w)) (fun w hw => ContinuousAt.continuousWithinAt ?_) isOpen_ne hU
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero hw)
  convert psi_open hb _ o using 1
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, w0, h, h1⟩ := chi_psi hb z
    refine ⟨w, ⟨w0, ?_⟩, h⟩
    rw [h1]; convert hz using 1; field_simp
  · rintro ⟨w, ⟨w0, hw⟩, rfl⟩; exact ⟨_, hw, (psi_chi hb w0).symm⟩
end Model

/-- an arc is not the sphere -/
theorem arc_ne [T2Space (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) {e : ℝ → ℙ ℂ V} (he : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) : ∃ x, x ∉ e '' Icc 0 1 := by
  by_contra hn
  push Not at hn
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have zh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have b : Bas (e (1 / 2)).rep (e 0).rep := pair h2 (rep_nonzero _) (rep_nonzero _) (by rw [mk_rep, mk_rep]; exact fun h => by have := hi zh z0 h; norm_num at this)
  have hh : psi b 0 = e (1 / 2) := by
    exact ((mk_eq_mk_iff' ℂ _ _ _ (rep_nonzero _)).2 ⟨1, by simp⟩).trans (mk_rep _)
  have c1 : IsClosed (e '' Icc 0 (1 / 2)) := (isCompact_Icc.image_of_continuousOn (he.mono (Icc_subset_Icc le_rfl (by norm_num)))).isClosed
  have c2 : IsClosed (e '' Icc (1 / 2) 1) := (isCompact_Icc.image_of_continuousOn (he.mono (Icc_subset_Icc (by norm_num) le_rfl))).isClosed
  have hr : ∀ x, x ≠ e (1 / 2) → x ∈ range (chi b) := fun x hx => by
    rcases onto b x with h | ⟨z, h⟩
    · exact absurd (h.trans hh) hx
    · exact ⟨z, h.symm⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range (chi_cont b)) _ _ c1.isOpen_compl c2.isOpen_compl (by
      rintro _ ⟨z, rfl⟩
      by_contra h
      rw [mem_union, not_or, notMem_compl_iff, notMem_compl_iff] at h
      obtain ⟨⟨s, hs, h3⟩, t, ht, h4⟩ := h
      have := hi ⟨hs.1, by linarith [hs.2]⟩ ⟨by linarith [ht.1], ht.2⟩ (h3.trans h4.symm)
      exact chi_ne b z (by rw [hh, ← h3]; congr 1; linarith [hs.2, ht.1])) (by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨-, h3, h4⟩
      obtain ⟨t, ht, rfl⟩ := hn x
      rcases le_total t (1 / 2) with h | h
      · exact h3 ⟨t, ⟨ht.1, h⟩, rfl⟩
      · exact h4 ⟨t, ⟨h, ht.2⟩, rfl⟩) with h | h
  · exact h (hr (e 0) fun h' => by have := hi z0 zh h'; norm_num at this) ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  · exact h (hr (e 1) fun h' => by have := hi z1 zh h'; norm_num at this) ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩

/-- the coordinates for an arc -/
theorem arc_bas [T2Space (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) {e : ℝ → ℙ ℂ V} (he : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) :
    ∃ (p q : V) (hb : Bas p q), psi hb 0 ∉ e '' Icc 0 1 ∧ e 0 = psi hb (-1) ∧ e 1 = psi hb 1 := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨x, hx⟩ := arc_ne h2 he hi
  have b : Bas (e 0).rep (e 1).rep := pair h2 (rep_nonzero _) (rep_nonzero _) (by rw [mk_rep, mk_rep]; exact fun h => zero_ne_one (hi z0 z1 h))
  obtain ⟨a, c, h⟩ := b.2 x.rep
  have a0 : a ≠ 0 := fun h0 => hx ⟨1, z1, by
    rw [← mk_rep x, ← mk_rep (e 1)]; exact ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, by rw [← h, h0, zero_smul, zero_add]⟩).symm⟩
  have c0 : c ≠ 0 := fun h0 => hx ⟨0, z0, by
    rw [← mk_rep x, ← mk_rep (e 0)]; exact ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, by rw [← h, h0, zero_smul, add_zero]⟩).symm⟩
  set u := (e 0).rep with hu
  set v := (e 1).rep with hv
  have hb : Bas (a • u + c • v) (c • v - a • u) := by
    refine ⟨fun s t hh => ?_, fun y => ?_⟩
    · obtain ⟨h3, h4⟩ := b.1 ((s - t) * a) ((s + t) * c) (by rw [← hh]; module)
      have h3 := (mul_eq_zero.1 h3).resolve_right a0
      have h4 := (mul_eq_zero.1 h4).resolve_right c0
      exact ⟨by linear_combination (h3 + h4) / 2, by linear_combination (h4 - h3) / 2⟩
    · obtain ⟨s, t, rfl⟩ := b.2 y
      refine ⟨(t / c + s / a) / 2, (t / c - s / a) / 2, ?_⟩
      have e1 : s = ((t / c + s / a) / 2 - (t / c - s / a) / 2) * a := by field_simp; ring
      have e2 : t = ((t / c + s / a) / 2 + (t / c - s / a) / 2) * c := by field_simp; ring
      conv_rhs => rw [e1, e2]
      module
  refine ⟨_, _, hb, ?_, ?_, ?_⟩
  · have hh : psi hb 0 = x := ((mk_eq_mk_iff' ℂ _ _ _ (rep_nonzero x)).2 ⟨1, by rw [one_smul, ← h]; simp⟩).trans (mk_rep x)
    rw [hh]; exact hx
  · rw [← mk_rep (e 0)]
    refine ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨4 * a, ?_⟩).symm
    rw [← hu]; module
  · rw [← mk_rep (e 1)]
    refine ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨4 * c, ?_⟩).symm
    rw [← hv]; module

/-- a continuous square root on the open interval -/
theorem sqrt_ioo {c : ℝ → ℂ} (hc : ContinuousOn c (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, c t ≠ 0) : ∃ r : ℝ → ℂ, ContinuousOn r (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, r t ^ 2 = c t := by
  let v : ℝ → ℝ := fun s => 1 / (1 + Real.exp s)
  have p : ∀ s : ℝ, 0 < Real.exp s := Real.exp_pos
  have vm : ∀ s, v s ∈ Ioo (0 : ℝ) 1 := fun s => ⟨by have := p s; positivity, (div_lt_one (by linarith [p s])).2 (by linarith [p s])⟩
  have vc : Continuous v := continuous_const.div (continuous_const.add Real.continuous_exp) fun s => by linarith [p s]
  obtain ⟨L, Lc, hL⟩ := log_lift (hc.comp_continuous vc vm) fun s => h0 _ (vm s)
  have pt : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (1 - t) / t := fun t ht => div_pos (by linarith [ht.2]) ht.1
  have vu : ∀ t ∈ Ioo (0 : ℝ) 1, v (Real.log ((1 - t) / t)) = t := fun t ht => by
    have := ht.1.ne'
    show 1 / (1 + Real.exp _) = t
    rw [Real.exp_log (pt t ht)]; field_simp; ring
  refine ⟨fun t => Complex.exp (L (Real.log ((1 - t) / t)) / 2), ?_, fun t ht => ?_⟩
  · refine Complex.continuous_exp.comp_continuousOn ((Lc.comp_continuousOn ?_).div_const 2)
    exact ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ht.1.ne') fun t ht => (pt t ht).ne'
  · have : Complex.exp (L (Real.log ((1 - t) / t))) = c (v (Real.log ((1 - t) / t))) := hL _
    rw [vu t ht] at this
    show Complex.exp _ ^ 2 = _
    rw [← this, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- **the complement of an arc in the sphere is a disc** -/
theorem base [T2Space (ℙ ℂ V)] (h2 : Module.finrank ℂ V = 2) {e : ℝ → ℙ ℂ V} (he : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) {W : Set (ℙ ℂ V)} (h0 : e 0 ∈ W) (hW : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∉ W) :
    ∃ g, Dsc (e '' Icc 0 1) (W ∪ {e 1}) (e '' Icc 0 1)ᶜ g ∧ Tip g (e 1) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, q, hb, hinf, E0, E1⟩ := arc_bas h2 he hi
  set E := e '' Icc 0 1
  have kE : IsCompact E := isCompact_Icc.image_of_continuousOn he
  have pc := psi_cont hb
  have po := psi_open hb
  -- the coordinate `z` on the arc
  have hz : ∀ t, ∃ z, t ∈ Icc (0 : ℝ) 1 → chi hb z = e t := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rcases onto hb (e t) with h | ⟨z, h⟩
      · exact absurd ⟨t, ht, h⟩ hinf
      · exact ⟨z, fun _ => h.symm⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ζ hζ using hz
  have cζ : ContinuousOn ζ (Icc 0 1) := (chi_open hb).isInducing.continuousOn_iff.2 (he.congr fun t ht => hζ t ht)
  have ζi : InjOn ζ (Icc 0 1) := fun s hs t ht h => hi hs ht (by rw [← hζ s hs, ← hζ t ht, h])
  -- the complement is connected
  have cS : IsPreconnected Eᶜ := by
    have a1 := (Schoenflies.arc_complement ⟨fun t => κ (ζ t), κ.continuous.comp_continuousOn cζ, fun s hs t ht h => ζi hs ht (κ.injective h), rfl⟩).isPreconnected
    have a2 := (a1.image _ κ.symm.continuous.continuousOn).image _ (chi_cont hb).continuousOn
    refine a2.subset_closure ?_ ?_
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨t, ht, h⟩
      rw [← hζ t ht] at h
      exact hy ⟨t, ht, by show κ (ζ t) = y; rw [chi_inj hb h, κ.apply_symm_apply]⟩
    · intro x hx
      have a3 : ∀ z, chi hb z ∉ E → chi hb z ∈ chi hb '' (κ.symm '' ((fun t => κ (ζ t)) '' Icc 0 1)ᶜ) := fun z hz => by
        refine ⟨z, ⟨κ z, ?_, κ.symm_apply_apply z⟩, rfl⟩
        rintro ⟨t, ht, h⟩
        exact hz ⟨t, ht, by rw [← hζ t ht, κ.injective h]⟩
      rcases onto hb x with rfl | ⟨z, rfl⟩
      · have a4 : Tendsto (psi hb) (𝓝[≠] 0) (𝓝 (psi hb 0)) := pc.continuousAt.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto a4 ?_
        filter_upwards [a4.eventually (kE.isClosed.isOpen_compl.mem_nhds hx), self_mem_nhdsWithin] with w hw hw0
        rw [psi_chi hb hw0] at hw ⊢; exact a3 _ hw
      · exact subset_closure (a3 z hx)
  -- the lift
  have p1 : chi hb 1 = e 1 := by rw [E1, psi_chi hb one_ne_zero]; congr 1; norm_num
  have p2 : chi hb (-1) = e 0 := by rw [E0, psi_chi hb (neg_ne_zero.2 one_ne_zero)]; congr 1; norm_num
  have n1 : ∀ t ∈ Ioo (0 : ℝ) 1, ζ t - 1 ≠ 0 := fun t ht h => ht.2.ne (hi (Ioo_subset_Icc_self ht) z1 (by rw [← hζ t (Ioo_subset_Icc_self ht), sub_eq_zero.1 h, p1]))
  have n2 : ∀ t ∈ Ioo (0 : ℝ) 1, ζ t + 1 ≠ 0 := fun t ht h => ht.1.ne' (hi (Ioo_subset_Icc_self ht) z0 (by rw [← hζ t (Ioo_subset_Icc_self ht), eq_neg_of_add_eq_zero_left h, p2]))
  obtain ⟨r, cr, hr⟩ := sqrt_ioo (c := fun t => (ζ t + 1) / (ζ t - 1)) (((cζ.mono Ioo_subset_Icc_self).add continuousOn_const).div ((cζ.mono Ioo_subset_Icc_self).sub continuousOn_const) n1) fun t ht => div_ne_zero (n2 t ht) (n1 t ht)
  have r1 : ∀ t ∈ Ioo (0 : ℝ) 1, r t ^ 2 ≠ 1 := fun t ht h => by
    rw [hr t ht, div_eq_one_iff_eq (n1 t ht)] at h
    have : (2 : ℂ) = 0 := by linear_combination h
    exact two_ne_zero this
  have r2 : ∀ t ∈ Ioo (0 : ℝ) 1, r t - 1 ≠ 0 := fun t ht h => r1 t ht (by rw [sub_eq_zero.1 h, one_pow])
  have r3 : ∀ t ∈ Ioo (0 : ℝ) 1, r t + 1 ≠ 0 := fun t ht h => r1 t ht (by rw [eq_neg_of_add_eq_zero_left h, neg_one_sq])
  let w : ℝ → ℂ := fun t => (r t + 1) / (r t - 1)
  have cw : ContinuousOn w (Ioo 0 1) := (cr.add continuousOn_const).div (cr.sub continuousOn_const) r2
  have hw : ∀ t ∈ Ioo (0 : ℝ) 1, psi hb (w t) = e t := fun t ht => by
    have w0 : w t ≠ 0 := div_ne_zero (r3 t ht) (r2 t ht)
    rw [psi_chi hb w0, ← hζ t (Ioo_subset_Icc_self ht)]
    congr 1
    have h3 := hr t ht
    have a1 := r2 t ht; have a2 := r3 t ht; have a3 := n1 t ht
    rw [eq_div_iff a3] at h3
    show ((((r t + 1) / (r t - 1)) ^ 2 + 1) / (2 * ((r t + 1) / (r t - 1)))) = ζ t
    rw [div_eq_iff (mul_ne_zero two_ne_zero w0)]
    have h5 : ((r t + 1) / (r t - 1)) ^ 2 + 1 - ζ t * (2 * ((r t + 1) / (r t - 1))) = -2 * (r t ^ 2 * (ζ t - 1) - (ζ t + 1)) / (r t - 1) ^ 2 := by field_simp; ring
    rw [← sub_eq_zero, h5, h3, sub_self, mul_zero, zero_div]
  set K := psi hb ⁻¹' E with hK
  have K0 : (0 : ℂ) ∉ K := hinf
  have Kinv : ∀ w ∈ K, w⁻¹ ∈ K := fun w hw => by
    have h0 : w ≠ 0 := fun h => K0 (h ▸ hw)
    show psi hb w⁻¹ ∈ E
    rw [(psi_eq hb).2 (Or.inr (inv_mul_cancel₀ h0) : w⁻¹ = w ∨ w⁻¹ * w = 1)]; exact hw
  have cK : IsClosed K := kE.isClosed.preimage pc
  have kK : IsCompact K := by
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 cK.isOpen_compl 0 K0
    refine Metric.isCompact_of_isClosed_isBounded cK ((isBounded_closedBall (x := (0 : ℂ)) (r := δ⁻¹)).subset fun w hw => ?_)
    rw [mem_closedBall_zero_iff]
    by_contra h
    refine hδ (mem_ball_zero_iff.2 ?_) (Kinv w hw)
    rw [norm_inv]; exact inv_lt_of_inv_lt₀ δ0 (not_le.1 h)
  have fib : ∀ u : ℂ, {w | w ∈ K ∧ psi hb w = psi hb u}.Finite := fun u => by
    refine ((Set.finite_singleton u).insert u⁻¹).subset ?_
    rintro w ⟨-, h⟩
    rcases (psi_eq hb).1 h with h | h
    · exact Or.inr h
    · exact Or.inl (eq_inv_of_mul_eq_one_left h)
  obtain ⟨g, cg, hg, -⟩ := ext_arc kK pc.continuousOn he cw (fun t ht => ⟨show psi hb _ ∈ E by rw [hw t ht]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩, hw t ht⟩) (by rw [E0]; exact fib _) (by rw [E1]; exact fib _)
  have g0 : g 0 = -1 := by
    rcases (psi_eq hb).1 ((hg 0 z0).2.trans E0) with h | h
    · exact h
    · linear_combination -h
  have g1 : g 1 = 1 := by
    rcases (psi_eq hb).1 ((hg 1 z1).2.trans E1) with h | h
    · exact h
    · linear_combination h
  have gn : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht h => K0 (h ▸ (hg t ht).1)
  have gi : InjOn g (Icc 0 1) := fun s hs t ht h => hi hs ht (by rw [← (hg s hs).2, ← (hg t ht).2, h])
  have gg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g s = (g t)⁻¹ → g s = -1 ∨ g s = 1 := fun s hs t ht h => by
    have : s = t := hi hs ht (by rw [← (hg s hs).2, ← (hg t ht).2]; exact (psi_eq hb).2 (Or.inr (by rw [h]; exact inv_mul_cancel₀ (gn t ht))))
    rw [← this] at h
    have h3 : g s ^ 2 = 1 := by rw [sq]; nth_rw 1 [h]; exact inv_mul_cancel₀ (gn s hs)
    rcases sq_eq_one_iff.1 h3 with h | h
    · exact Or.inr h
    · exact Or.inl h
  have cg' : ContinuousOn (fun t => (g t)⁻¹) (Icc 0 1) := cg.inv₀ gn
  obtain ⟨c, Lc, Ic, -⟩ := lp_cat cg gi cg' (fun s hs t ht h => gi hs ht (inv_injective h)) (by rw [g1, inv_one]) (by rw [g0]; norm_num)
    (by
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
      rw [g0, g1]; exact gg s hs t ht h.symm)
  have IK : g '' Icc 0 1 ∪ (fun t => (g t)⁻¹) '' Icc 0 1 = K := by
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩; exact (hg t ht).1
    · rintro _ ⟨t, ht, rfl⟩; exact Kinv _ (hg t ht).1
    · rintro w ⟨t, ht, h⟩
      rcases (psi_eq hb).1 (h.symm.trans (hg t ht).2.symm) with h | h
      · exact Or.inl ⟨t, ht, h.symm⟩
      · exact Or.inr ⟨t, ht, (eq_inv_of_mul_eq_one_left h).symm⟩
  obtain ⟨Φ, hΦ⟩ := loop_disc Lc
  rw [Ic, IK] at hΦ
  set U₁ := Φ '' ball 0 1 with hU1
  set U₂ := (Φ '' closedBall 0 1)ᶜ with hU2
  have kC : IsCompact (Φ '' closedBall 0 1) := (isCompact_closedBall _ _).image Φ.continuous
  have o1 : IsOpen U₁ := Φ.isOpenMap _ isOpen_ball
  have o2 : IsOpen U₂ := kC.isClosed.isOpen_compl
  have dU : ∀ w, w ∈ U₁ → w ∈ U₂ → False := fun w h h' => h' (image_mono ball_subset_closedBall h)
  have UK : ∀ w, w ∈ U₁ → w ∉ K := by
    rintro _ ⟨z, hz, rfl⟩ h
    rw [← hΦ, Φ.injective.mem_set_image] at h; exact bs hz h
  have UK' : ∀ w, w ∈ U₂ → w ∉ K := fun w hw h => hw (by rw [← hΦ] at h; exact image_mono sphere_subset_closedBall h)
  have cov : ∀ w, w ∉ K → w ∈ U₁ ∨ w ∈ U₂ := fun w hw => by
    by_cases h : w ∈ Φ '' closedBall 0 1
    · exact Or.inl ((im_closed h).resolve_right fun h' => hw (hΦ ▸ h'))
    · exact Or.inr h
  have c1 : IsPreconnected U₁ := (convex_ball (0 : ℂ) 1).isPreconnected.image _ Φ.continuous.continuousOn
  have m1 : Φ 0 ∈ U₁ := ⟨0, mem_ball_self one_pos, rfl⟩
  have oA : IsOpen {w | w ∈ U₁ ∧ w ≠ 0 ∧ w⁻¹ ∈ U₁} := o1.inter (continuousOn_inv₀.isOpen_inter_preimage isOpen_ne o1)
  have oB : IsOpen {w | w ∈ U₁ ∧ (w = 0 ∨ w⁻¹ ∈ U₂)} := by
    show IsOpen (U₁ ∩ {w | w = 0 ∨ w⁻¹ ∈ U₂})
    refine o1.inter (isOpen_iff_mem_nhds.2 fun w hw => ?_)
    by_cases h : w = 0
    · obtain ⟨R, R0, hR⟩ := kC.isBounded.exists_pos_norm_le
      refine mem_of_superset (ball_mem_nhds w (inv_pos.2 R0)) fun x hx => ?_
      rw [h, mem_ball_zero_iff] at hx
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr fun h' => ?_
        have h3 := hR _ h'
        rw [norm_inv] at h3
        have h4 := (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hx0)).1 h3
        have h5 := (lt_div_iff₀ R0).1 (by rwa [one_div] : ‖x‖ < 1 / R)
        linarith
    · refine mem_of_superset ((continuousOn_inv₀.isOpen_inter_preimage isOpen_ne o2).mem_nhds ⟨h, hw.resolve_left h⟩) fun x hx => Or.inr hx.2
  have hcase : (∀ w ∈ U₁, w ≠ 0 → w⁻¹ ∈ U₂) := by
    rcases isPreconnected_iff_subset_of_disjoint.1 c1 _ _ oA oB (fun w hw => by
        by_cases h : w = 0
        · exact Or.inr ⟨hw, Or.inl h⟩
        · rcases cov w⁻¹ (fun h' => UK w hw (by have := Kinv _ h'; rwa [inv_inv] at this)) with h' | h'
          · exact Or.inl ⟨hw, h, h'⟩
          · exact Or.inr ⟨hw, Or.inr h'⟩) (Set.eq_empty_iff_forall_notMem.2 fun w hw => hw.2.2.2.elim hw.2.1.2.1 fun h => dU _ hw.2.1.2.2 h) with h | h
    · -- the first case is impossible
      exfalso
      obtain ⟨u, hu⟩ : ∃ u, u ∈ U₂ := by
        by_contra hn; push Not at hn
        exact noncompact_univ ℂ (kC.of_isClosed_subset isClosed_univ fun x _ => by_contra fun h => hn x h)
      have dj : Disjoint (psi hb '' U₁) (psi hb '' U₂) := by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h'⟩
        rcases (psi_eq hb).1 h' with h' | h'
        · exact dU x hx (h' ▸ hy)
        · exact dU _ (h hx).2.2 (by rw [← eq_inv_of_mul_eq_one_left h']; exact hy)
      rcases isPreconnected_iff_subset_of_disjoint.1 cS _ _ (po _ o1) (po _ o2) (fun x hx => by
          obtain ⟨y, rfl⟩ := psi_onto hb x
          exact (cov y hx).imp (mem_image_of_mem _) (mem_image_of_mem _)) (by rw [dj.inter_eq, inter_empty]) with h' | h'
      · exact Set.disjoint_left.1 dj (h' (UK' u hu)) ⟨u, hu, rfl⟩
      · exact Set.disjoint_left.1 dj ⟨_, m1, rfl⟩ (h' (UK _ m1))
    · exact fun w hw h0 => (h hw).2.resolve_left h0
  have inj : InjOn (psi hb) U₁ := fun x hx y hy h => by
    rcases (psi_eq hb).1 h with h | h
    · exact h
    · have y0 : y ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact zero_ne_one h
      exact (dU x hx (by rw [eq_inv_of_mul_eq_one_left h]; exact hcase y hy y0)).elim
  have img : psi hb '' U₁ = Eᶜ := by
    refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact UK x hx) ?_
    refine IsPreconnected.subset_left_of_subset_union (po _ o1) (kC.image pc).isClosed.isOpen_compl (Set.disjoint_left.2 fun x hx h => h (image_mono (image_mono ball_subset_closedBall) hx)) (fun x hx => ?_) ⟨_, UK _ m1, _, m1, rfl⟩ cS
    by_cases h : x ∈ psi hb '' (Φ '' closedBall 0 1)
    · obtain ⟨y, hy, rfl⟩ := h
      exact Or.inl ⟨y, (im_closed hy).resolve_right fun h' => hx (hΦ ▸ h' : y ∈ K), rfl⟩
    · exact Or.inr h
  have S : ∀ z ∈ sphere (0 : ℂ) 1, Φ z ∈ K := fun z hz => hΦ ▸ mem_image_of_mem Φ hz
  have val : ∀ w, psi hb w ∈ W ∪ {e 1} → w ∈ K → w = -1 ∨ w = 1 := fun w hw' hwK => by
    obtain ⟨t, ht, h⟩ := hwK
    have h3 : t = 0 ∨ t = 1 := by
      rw [← h] at hw'
      rcases hw' with h' | h'
      · by_contra hn; push Not at hn
        exact hW t ⟨lt_of_le_of_ne ht.1 hn.1.symm, lt_of_le_of_ne ht.2 hn.2⟩ h'
      · exact Or.inr (hi ht z1 h')
    rcases h3 with rfl | rfl
    · rw [E0] at h
      rcases (psi_eq hb).1 h with h | h
      · exact Or.inl h.symm
      · left; linear_combination -h
    · rw [E1] at h
      rcases (psi_eq hb).1 h with h | h
      · exact Or.inr h.symm
      · right; linear_combination h
  refine ⟨fun z => psi hb (Φ z), ⟨(pc.comp Φ.continuous).continuousOn, fun x hx y hy h => Φ.injective (inj ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h), by rw [← img, hU1, image_image], fun z hz => S z hz, ?_, fun z hz hn => ?_⟩, fun z hz z' hz' h h' => ?_, fun θ hθ => ?_⟩
  · refine (((Set.finite_singleton (1 : ℂ)).insert (-1)).preimage Φ.injective.injOn).subset fun z hz => ?_
    exact val _ hz.2 (S z hz.1)
  · have hn : psi hb (Φ z) ∉ W ∪ {e 1} := hn
    have w1 : Φ z * Φ z ≠ 1 := fun h => by
      rcases mul_self_eq_one_iff.1 h with h | h
      · exact hn (Or.inr (by rw [h, E1]; rfl))
      · exact hn (Or.inl (by rw [h, ← E0]; exact h0))
    have o : IsOpen {x : ℂ × ℂ | x.1 * x.2 ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (o.mem_nhds (show (Φ z, Φ z) ∈ _ from w1))
    refine ⟨Φ ⁻¹' (A ∩ B), Φ.continuous.continuousAt (inter_mem hA hB), fun x hx y hy h => Φ.injective ?_⟩
    exact ((psi_eq hb).1 h).resolve_right (hAB (mk_mem_prod hx.2.1 hy.2.2))
  · have u : ∀ z, psi hb (Φ z) = e 1 → Φ z = 1 := fun z h => by
      rw [E1] at h
      rcases (psi_eq hb).1 h with h | h
      · exact h
      · linear_combination h
    exact Φ.injective ((u z h).trans (u z' h').symm)
  · have u : Φ (ex θ) = 1 := by
      have h : psi hb (Φ (ex θ)) = e 1 := hθ
      rw [E1] at h
      rcases (psi_eq hb).1 h with h | h
      · exact h
      · linear_combination h
    have h3 : ∀ᶠ t in 𝓝 θ, Φ (ex t) ∈ ({-1}ᶜ : Set ℂ) := (Φ.continuous.comp ex_cont).continuousAt.eventually (isOpen_compl_singleton.mem_nhds (by
      show Φ (ex θ) ≠ -1; rw [u]; norm_num))
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 h3
    have pp := Real.pi_pos
    refine two_sides (ε := min δ Real.pi) (lt_min δ0 pp) fun J hJ hs => ?_
    have mem : ∀ t, Φ (ex t) ∈ g '' Icc 0 1 ∨ Φ (ex t) ∈ (fun t => (g t)⁻¹) '' Icc 0 1 := fun t => (IK ▸ S _ (ex_sphere t) : _ ∈ g '' Icc 0 1 ∪ (fun t => (g t)⁻¹) '' Icc 0 1)
    have H := halves (G := fun t => Φ (ex t)) (θ := θ) (ε := min δ Real.pi) (Φ.continuous.comp ex_cont) (isCompact_Icc.image_of_continuousOn cg).isClosed (isCompact_Icc.image_of_continuousOn cg').isClosed (fun t _ => mem t)
      (by
        rintro t ht hne ⟨a, ha, h4⟩ ⟨b, hb', h5⟩
        have h4 : g a = Φ (ex t) := h4
        have h5 : (g b)⁻¹ = Φ (ex t) := h5
        rcases gg a ha b hb' (h4.trans h5.symm) with h6 | h6
        · exact hδ (show dist t θ < δ from lt_of_lt_of_le ht (min_le_left _ _)) (h4.symm.trans h6)
        · exact hne (ex_eq (Φ.injective ((h4.symm.trans h6).trans u.symm)) (by linarith [lt_of_lt_of_le ht (min_le_right _ _)])))
      ⟨⟨1, z1, by show g 1 = Φ (ex θ); rw [u, g1]⟩, ⟨1, z1, by show (g 1)⁻¹ = Φ (ex θ); rw [u, g1, inv_one]⟩⟩ hJ hs
    have gv : ∀ t ∈ Icc (0 : ℝ) 1, psi hb (g t)⁻¹ = e t := fun t ht => by rw [← (hg t ht).2]; exact (psi_eq hb).2 (Or.inr (inv_mul_cancel₀ (gn t ht)))
    rintro _ ⟨s, hs', rfl⟩ _ ⟨t, ht', rfl⟩ h
    have h : psi hb (Φ (ex s)) = psi hb (Φ (ex t)) := h
    refine Φ.injective ?_
    rcases H with H | H
    · obtain ⟨a, ha, h4⟩ := H s hs'; obtain ⟨b, hb', h5⟩ := H t ht'
      have h4 : g a = Φ (ex s) := h4
      have h5 : g b = Φ (ex t) := h5
      rw [← h4, ← h5, (hg a ha).2, (hg b hb').2] at h
      rw [← h4, ← h5, hi ha hb' h]
    · obtain ⟨a, ha, h4⟩ := H s hs'; obtain ⟨b, hb', h5⟩ := H t ht'
      have h4 : (g a)⁻¹ = Φ (ex s) := h4
      have h5 : (g b)⁻¹ = Φ (ex t) := h5
      rw [← h4, ← h5, gv a ha, gv b hb'] at h
      rw [← h4, ← h5, hi ha hb' h]
end MilnorFibres.FaceSteps
end
#print axioms MilnorFibres.FaceSteps.base
