/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.WeightedLevel.Handle
public import Library.WeightedLevel.Nerve
public import Library.WeightedLevel.Recog

@[expose] public section

/-!
# From a modified function with nondegenerate critical points to the wedge

`Mod D ε d f C`: `f` is a function of class C^1 on `ℂ^n` that differs from `D.F` only where both are in `(-ε, ε)`, and its critical points with values in `[-ε, ε]`
are the points of the finite set `C`, with different values in `(-ε, ε)`, and with the normal form `f p + |x|^2 - |y|^2`, `x, y ∈ ℝ^(d+1)`.
`mod_wedge`: if `d ≥ 2`, then `{g = 1}` is homotopy equivalent to the wedge of `|C|` spheres of dimension `d`.

HAND PROOF. `{f < ε} = {F < ε}` is contractible, because `F` has no critical point except 0 and `{F ≤ ε/2}` is contractible. By `pass` the set `{f < -ε} = {F < -ε}`
is simply connected and has the homology of `|C|` spheres. So has `P = {F ≤ -ε}`, which is homotopy equivalent to `{g = 1}`. `P` is compact. By `dominate` and the
descent of `{F ≤ -ε/2}` into `P`, `P` is a homotopy retract of a finite complex. Use `dom_wedge`.
-/

noncomputable section
open Set Topology ContinuousMap

namespace WLevel

/-- a modified function with nondegenerate critical points -/
structure Mod {n : ℕ} (D : Dt n) (ε : ℝ) (d : ℕ) (f : (Fin n → ℂ) → ℝ) (C : Finset (Fin n → ℂ)) : Prop where
  cd : ContDiff ℝ 1 f
  out : ∀ z, f z ≠ D.F z → |D.F z| < ε ∧ |f z| < ε
  nf : ∀ p ∈ C, ∃ (L : (Fin n → ℂ) ≃L[ℝ] WW d × WW d) (ρ : ℝ), Nf f p (f p) L ρ
  inj : Set.InjOn f C
  val : ∀ p ∈ C, |f p| < ε
  crit : ∀ z, fderiv ℝ f z = 0 → |f z| ≤ ε → |f z| < ε ∧ z ∈ C

theorem dom_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 1 F) {a b : ℝ} (hab : a < b) (hK : IsCompact {z | F z ≤ b})
    (hr : ∀ z, a - (b - a) ≤ F z → F z ≤ b → fderiv ℝ F z ≠ 0) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : TauCeti.CWType K) (i : C({z | F z ≤ a}, K)) (p : C(K, {z | F z ≤ a})), (p.comp i).Homotopic (ContinuousMap.id _) := by
  have hKm : IsCompact {x | a - (b - a) ≤ F x ∧ F x ≤ b} :=
    hK.of_isClosed_subset ((isClosed_le continuous_const hF.continuous).inter (isClosed_le hF.continuous continuous_const)) fun z hz => hz.2
  obtain ⟨H, Hc, H0, Hm, H1, -⟩ := band hF (a' := a - (b - a)) (a := a) (b := (a + b) / 2) (b' := b) (by linarith) (by linarith) hKm hr
  have hP : IsCompact {z | F z ≤ a} := hK.of_isClosed_subset (isClosed_le hF.continuous continuous_const) fun z (hz : F z ≤ a) => show F z ≤ b by linarith
  obtain ⟨δ, hδ, hsub⟩ := hP.exists_thickening_subset_open (isOpen_lt hF.continuous (continuous_const (y := (a + b) / 2))) fun z (hz : F z ≤ a) => show F z < _ by linarith
  obtain ⟨K, _, _, i, q, h1, h2⟩ := dominate hP hδ
  have hq : ∀ y, F (q y) ≤ (a + b) / 2 := fun y => by
    obtain ⟨x, hx, h3⟩ := h2 y
    exact le_of_lt (hsub (Metric.mem_thickening_iff.2 ⟨x, hx, by rwa [dist_eq_norm]⟩))
  have hs : ∀ (x : {z | F z ≤ a}) (t : ℝ), 0 ≤ t → t ≤ 1 → F (x.1 + t • (q (i x) - x.1)) ≤ (a + b) / 2 := fun x t t0 t1 => by
    refine le_of_lt (hsub (Metric.mem_thickening_iff.2 ⟨x.1, x.2, ?_⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg t0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t1) (h1 x)
  let p : C(K, {z | F z ≤ a}) := ⟨fun y => ⟨H (1, q y), H1 _ (hq y)⟩, by fun_prop⟩
  let m : C({z | F z ≤ a}, {z | F z ≤ a}) := ⟨fun x => ⟨H (1, x.1), H1 _ (by have : F x.1 ≤ a := x.2; linarith)⟩, by fun_prop⟩
  have e1 : (ContinuousMap.id _).Homotopic m := ⟨{
    toFun := fun r => ⟨H (r.1, r.2.1), (Hm _ _ r.1.2.1 r.1.2.2).trans r.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (H0 _)
    map_one_left := fun x => rfl }⟩
  have e2 : m.Homotopic (p.comp i) := ⟨{
    toFun := fun r => ⟨H (1, r.2.1 + (r.1 : ℝ) • (q (i r.2) - r.2.1)), H1 _ (hs r.2 _ r.1.2.1 r.1.2.2)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (by show H (1, x.1 + (0 : ℝ) • _) = H (1, x.1); rw [zero_smul, add_zero])
    map_one_left := fun x => Subtype.ext (by show H (1, x.1 + (1 : ℝ) • (q (i x) - x.1)) = H (1, q (i x)); rw [one_smul, add_sub_cancel]) }⟩
  exact ⟨K, _, ‹_›, i, p, (e1.trans e2).symm⟩

theorem mod_wedge {n d : ℕ} (D : Dt n) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (F0 : D.F 0 = 0) (hr : ∀ z, -(2 * ε) ≤ D.F z → D.F z ≤ 2 * ε → fderiv ℝ D.F z = 0 → z = 0)
    {f : (Fin n → ℂ) → ℝ} {C : Finset (Fin n → ℂ)} (M : Mod D ε d f C) :
    Nonempty ({z : Fin n → ℂ // MvPolynomial.eval z D.g = 1} ≃ₕ TopCat.sphereWedge.{0} (fun _ : Fin C.card => d)) := by
  classical
  have cF := D.F_cd
  have hr0 : ∀ z, -(2 * ε) ≤ D.F z → D.F z ≤ 2 * ε → D.F z ≠ 0 → fderiv ℝ D.F z ≠ 0 := fun z h1 h2 h3 h4 => h3 (by rw [hr z h1 h2 h4, F0])
  have bd : ∀ u v : ℝ, IsCompact {x | u ≤ D.F x ∧ D.F x ≤ v} := fun u v =>
    (D.F_compact v).of_isClosed_subset ((isClosed_le continuous_const cF.continuous).inter (isClosed_le cF.continuous continuous_const)) fun z hz => hz.2
  have hup : {z | f z < ε} = {z | D.F z < ε} := by
    ext z
    by_cases h : f z = D.F z
    · show f z < ε ↔ _; rw [h]; rfl
    · exact iff_of_true (abs_lt.1 (M.out z h).2).2 (abs_lt.1 (M.out z h).1).2
  have hlo : {z | f z < -ε} = {z | D.F z < -ε} := by
    ext z
    by_cases h : f z = D.F z
    · show f z < -ε ↔ _; rw [h]; rfl
    · exact iff_of_false (fun h2 => by have h3 := (abs_lt.1 (M.out z h).2).1; have h2 : f z < -ε := h2; linarith)
        (fun h2 => by have h3 := (abs_lt.1 (M.out z h).1).1; have h2 : D.F z < -ε := h2; linarith)
  have hKf : IsCompact {z | f z ≤ 2 * ε} := (D.F_compact (2 * ε)).of_isClosed_subset (isClosed_le M.cd.continuous continuous_const) fun z (hz : f z ≤ 2 * ε) => by
    show D.F z ≤ 2 * ε
    by_cases h : f z = D.F z
    · rwa [← h]
    · linarith [(abs_lt.1 (M.out z h).1).2]
  have s0 : Sph d 0 {z | f z < ε} := by
    rw [hup]
    obtain ⟨E1⟩ := sub_eq cF (a' := ε / 4) (a := ε / 2) (b := ε) (b' := 2 * ε) (by linarith) (by linarith) (bd _ _) (fun z h1 h2 => hr0 z (by linarith) h2 (by linarith))
      (IsLowerSet.Iic (ε / 2)) (IsLowerSet.Iio ε) (fun r (hr : r ≤ ε / 2) => show r < ε by linarith) le_rfl Iio_subset_Iic_self
    have : ContractibleSpace (D.F ⁻¹' Iic (ε / 2)) := D.top_contr (by linarith)
    exact (Sph.contr (by omega) (D.F ⁻¹' Iic (ε / 2))).of_he E1.symm
  have hcard : (C.filter fun p => f p < ε ∧ -ε < f p) = C := Finset.filter_true_of_mem fun p hp => ⟨(abs_lt.1 (M.val p hp)).2, (abs_lt.1 (M.val p hp)).1⟩
  have s1 := pass hd M.cd hKf C M.nf M.inj C.card ε (show -ε < ε by linarith) (by linarith) (fun z h1 h2 h3 => by
    obtain ⟨h4, h5⟩ := M.crit z h1 (abs_le.2 ⟨h3, h2⟩)
    exact ⟨(abs_lt.1 h4).1, (abs_lt.1 h4).2, h5⟩) (by rw [hcard]) 0 s0
  rw [hlo, zero_add] at s1
  obtain ⟨E2⟩ := sub_eq cF (a' := -(7 / 4 * ε)) (a := -(3 / 2 * ε)) (b := -ε) (b' := -(ε / 2)) (by linarith) (by linarith) (bd _ _) (fun z h1 h2 => hr0 z (by linarith) (by linarith) (by linarith))
      (IsLowerSet.Iio (-ε)) (IsLowerSet.Iic (-ε)) Iio_subset_Iic_self (fun r (hr : r ≤ -(3 / 2 * ε)) => show r < -ε by linarith) le_rfl
  have s2 : Sph d C.card {z | D.F z ≤ -ε} := Sph.of_he s1 E2.symm
  obtain ⟨K, _, _, i, p, hip⟩ := dom_sub cF (a := -ε) (b := -(ε / 2)) (by linarith) (D.F_compact _) fun z h1 h2 => hr0 z (by linarith) (by linarith) (by linarith)
  obtain ⟨E3⟩ := D.level_eq hε fun z h1 h2 => hr0 z h1 (by linarith) h2.ne
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have a1 := s2.sc; have a2 := s2.free; have a3 := s2.fin
  obtain ⟨W⟩ := dom_wedge k (J := Fin C.card) (fun j h1 h2 => s2.zero j (by omega) h2) (Module.finBasisOfFinrankEq ℤ _ s2.rk).repr i p hip
  exact ⟨E3.symm.trans W⟩

end WLevel
end
end
