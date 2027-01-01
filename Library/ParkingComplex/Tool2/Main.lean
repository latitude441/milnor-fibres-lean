/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The eigenvalues `1` and `-1` of an element of a finite reflection group

HAND PROOF. For `u` in a Coxeter group in its reflection representation let `e₊` and `e₋` be the dimensions of the eigenspaces for `1` and `-1`.
`finrank_fix_sq`: the fixed space of `u²` has the dimension `e₊ + e₋`. For each endomorphism `g`, `ker(g² - 1)` is the direct sum of `ker(g - 1)` and
`ker(g + 1)`, by `v = (v + g v)/2 + (v - g v)/2` (`ker_sq_eq_sup`, `ker_plus_inf_ker_minus`).
`eplus_add_eminus_mod_two`: for finite `W`, `e₊ + e₋` has the parity of the rank. The invariant form is positive definite, so `u` is orthogonal and
the orthogonal complement of the sum of the two eigenspaces is invariant. A real eigenvalue of an orthogonal map is `1` or `-1` (`orth_eigen_pm`), so
`u` has no real eigenvalue on the complement. A real polynomial of odd degree has a root, so the characteristic polynomial there has even degree, and
the complement has even dimension (`pm_sum_mod_two`).

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HXT2

open F16

/-- The `+1` and `-1` kernels of an endomorphism meet only at `0`. -/
lemma ker_plus_inf_ker_minus {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Module.End ℝ V) :
    LinearMap.ker (g - 1) ⊓ LinearMap.ker (g + 1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_inf] at hx
  have e1 := LinearMap.mem_ker.mp hx.1
  have e2 := LinearMap.mem_ker.mp hx.2
  rw [LinearMap.sub_apply, Module.End.one_apply] at e1
  rw [LinearMap.add_apply, Module.End.one_apply] at e2
  have h3 : (2 : ℝ) • x = 0 := by
    have h4 : x + x = (g x + x) - (g x - x) := by abel
    rw [two_smul, h4, e1, e2, sub_zero]
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- `ker (g² - 1) = ker (g - 1) + ker (g + 1)`. -/
lemma ker_sq_eq_sup {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Module.End ℝ V) :
    LinearMap.ker (g * g - 1) = LinearMap.ker (g - 1) ⊔ LinearMap.ker (g + 1) := by
  ext x
  constructor
  · intro hx
    have hgg : g (g x) = x := by
      have h0 := LinearMap.mem_ker.mp hx
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply, sub_eq_zero] at h0
      exact h0
    set xp : V := (2 : ℝ)⁻¹ • (x + g x) with hxp
    set xm : V := (2 : ℝ)⁻¹ • (x - g x) with hxm
    have hxpf : g xp = xp := by
      rw [hxp]
      calc
        g ((2 : ℝ)⁻¹ • (x + g x)) = (2 : ℝ)⁻¹ • (g x + g (g x)) := by simp [map_smul, map_add]
        _ = (2 : ℝ)⁻¹ • (g x + x) := by rw [hgg]
        _ = (2 : ℝ)⁻¹ • (x + g x) := by
          congr 1
          abel
    have hxmf : g xm = -xm := by
      rw [hxm]
      calc
        g ((2 : ℝ)⁻¹ • (x - g x)) = (2 : ℝ)⁻¹ • (g x - g (g x)) := by simp [map_smul, map_sub]
        _ = (2 : ℝ)⁻¹ • (g x - x) := by rw [hgg]
        _ = -((2 : ℝ)⁻¹ • (x - g x)) := by
          rw [← smul_neg]
          congr 1
          abel
    have hxpmem : xp ∈ LinearMap.ker (g - 1) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, hxpf, sub_self]
    have hxmmem : xm ∈ LinearMap.ker (g + 1) := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, hxmf, neg_add_cancel]
    have hsum : xp + xm = x := by
      rw [hxp, hxm, ← smul_add]
      have hinner : (x + g x) + (x - g x) = (2 : ℝ) • x := by
        rw [two_smul]
        abel
      rw [hinner, ← mul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul]
    exact Submodule.mem_sup.mpr ⟨xp, hxpmem, xm, hxmmem, hsum⟩
  · intro hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
    have hyf : g y = y := by
      have h0 := LinearMap.mem_ker.mp hy
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
      exact h0
    have hzf : g z = -z := by
      have h0 := LinearMap.mem_ker.mp hz
      rw [LinearMap.add_apply, Module.End.one_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [← hyz, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      map_add, hyf, hzf, map_add, map_neg, hyf, hzf]
    abel

/-- Dimension adds across the splitting of `ker (g² - 1)`. -/
lemma finrank_ker_sq_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : Module.End ℝ V) :
    Module.finrank ℝ (LinearMap.ker (g * g - 1)) =
      Module.finrank ℝ (LinearMap.ker (g - 1)) +
        Module.finrank ℝ (LinearMap.ker (g + 1)) := by
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (g - 1)) (LinearMap.ker (g + 1))
  rw [← ker_sq_eq_sup g, ker_plus_inf_ker_minus g, finrank_bot, add_zero] at hdim
  exact hdim

/-- A real eigenvalue of a map preserving a positive-definite form is `±1`. -/
lemma orth_eigen_pm {E : Type*} [AddCommGroup E] [Module ℝ E] (Q : LinearMap.BilinForm ℝ E)
    (hQp : ∀ x, x ≠ 0 → 0 < Q x x) (f : E →ₗ[ℝ] E) (hf : ∀ x y, Q (f x) (f y) = Q x y)
    {μ : ℝ} {v : E} (hv : v ≠ 0) (hfv : f v = μ • v) : μ = 1 ∨ μ = -1 := by
  have h := hf v v
  rw [hfv] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hpos : 0 < Q v v := hQp v hv
  have hμ : (μ - 1) * (μ + 1) = 0 := by
    have h' : ((μ - 1) * (μ + 1)) * Q v v = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd h0 hpos.ne'
  rcases mul_eq_zero.mp hμ with h0 | h0
  · left
    linarith
  · right
    linarith

/-- For an orthogonal map of a positive-definite space, `e₊ + e₋` has the same parity as the
dimension. The inverse is supplied so the orthogonal of `ker (f - 1) + ker (f + 1)` is invariant. -/
lemma pm_sum_mod_two {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (Q : LinearMap.BilinForm ℝ E) (hQs : Q.IsSymm) (hQp : ∀ x, x ≠ 0 → 0 < Q x x)
    (f : Module.End ℝ E) (hf : ∀ x y, Q (f x) (f y) = Q x y)
    (finv : Module.End ℝ E) (hfinv : ∀ v, f (finv v) = v) (hinvf : ∀ v, finv (f v) = v) :
    (Module.finrank ℝ (LinearMap.ker (f - 1)) +
      Module.finrank ℝ (LinearMap.ker (f + 1))) % 2 = Module.finrank ℝ E % 2 := by
  let S := LinearMap.ker (f - 1) ⊔ LinearMap.ker (f + 1)
  have hpres : ∀ x ∈ S, finv x ∈ S := by
    intro x hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
    have hyf : f y = y := by
      have h0 := LinearMap.mem_ker.mp hy
      rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at h0
      exact h0
    have hzf : f z = -z := by
      have h0 := LinearMap.mem_ker.mp hz
      rw [LinearMap.add_apply, Module.End.one_apply] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hyi : finv y = y := by
      calc
        finv y = finv (f y) := by rw [hyf]
        _ = y := hinvf y
    have hzi : finv z = -z := by
      have h0 : finv (f z) = z := hinvf z
      rw [hzf, map_neg] at h0
      exact neg_eq_iff_eq_neg.mp h0
    have hmz : -z ∈ LinearMap.ker (f + 1) := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, map_neg, hzf, neg_neg]
      exact add_neg_cancel z
    have hxy : finv x = y + -z := by rw [← hyz, map_add, hyi, hzi]
    exact Submodule.mem_sup.mpr ⟨y, hy, -z, hmz, hxy.symm⟩
  have hnd : Q.Nondegenerate := ⟨
    fun x hx => by
      by_contra hne
      exact (hQp x hne).ne' (hx x),
    fun y hy => by
      by_contra hne
      exact (hQp y hne).ne' (hy y)⟩
  have hdimS : Module.finrank ℝ S =
      Module.finrank ℝ (LinearMap.ker (f - 1)) + Module.finrank ℝ (LinearMap.ker (f + 1)) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (f - 1)) (LinearMap.ker (f + 1))
    rw [ker_plus_inf_ker_minus f, finrank_bot, add_zero] at h
    simpa [S] using h
  have hUdim : Module.finrank ℝ (Q.orthogonal S) =
      Module.finrank ℝ E - Module.finrank ℝ S :=
    LinearMap.BilinForm.finrank_orthogonal hnd S
  have hle : Module.finrank ℝ S ≤ Module.finrank ℝ E := Submodule.finrank_le S
  have hsum : Module.finrank ℝ (LinearMap.ker (f - 1)) +
      Module.finrank ℝ (LinearMap.ker (f + 1)) + Module.finrank ℝ (Q.orthogonal S) =
      Module.finrank ℝ E := by
    rw [← hdimS, hUdim, Nat.add_sub_of_le hle]
  have hinv : ∀ x ∈ Q.orthogonal S, f x ∈ Q.orthogonal S := by
    intro x hx w hw
    have hw' : finv w ∈ S := hpres w hw
    have hQ : Q (f x) w = Q x (finv w) := by
      have hQ0 : Q (f x) (f (finv w)) = Q x (finv w) := hf x (finv w)
      rwa [hfinv w] at hQ0
    rw [← hQs.eq, hQ, hQs.eq]
    exact (LinearMap.BilinForm.mem_orthogonal_iff.mp hx) (finv w) hw'
  have hUeven : Module.finrank ℝ (Q.orthogonal S) % 2 = 0 := by
    rcases Nat.even_or_odd' (Module.finrank ℝ (Q.orthogonal S)) with ⟨k, hk | hk⟩
    · rw [hk]
      omega
    · exfalso
      have hodd : Odd (Module.finrank ℝ (Q.orthogonal S)) := ⟨k, hk⟩
      let gU : Module.End ℝ (Q.orthogonal S) := f.restrict hinv
      have hdeg : Odd gU.charpoly.natDegree := by
        rw [LinearMap.charpoly_natDegree]
        exact hodd
      obtain ⟨μ, hroot⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hdeg
      have hev : Module.End.HasEigenvalue gU μ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly gU μ).mpr hroot
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      have hvne : (v : E) ≠ 0 := by
        intro hzero
        exact (Module.End.hasEigenvector_iff.mp hv).2 (Subtype.ext hzero)
      have happ : f (v : E) = μ • (v : E) := by
        have hcoe : (gU v : E) = f (v : E) := LinearMap.coe_restrict_apply hinv v
        have hsmul : (gU v : E) = μ • (v : E) := by
          rw [hv.apply_eq_smul, Submodule.coe_smul]
        exact hcoe.symm.trans hsmul
      have hpm := orth_eigen_pm Q hQp f hf hvne happ
      have hvS : (v : E) ∈ S := by
        rcases hpm with rfl | rfl
        · refine Submodule.mem_sup_left ?_
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, happ, one_smul, sub_self]
        · refine Submodule.mem_sup_right ?_
          rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, happ, neg_smul, one_smul,
            neg_add_cancel]
      have hvbot : (v : E) ∈ (⊥ : Submodule ℝ E) := by
        have hmeet : S ⊓ Q.orthogonal S = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro t ht
          rw [Submodule.mem_inf] at ht
          have hQt : Q t t = 0 :=
            (LinearMap.BilinForm.mem_orthogonal_iff.mp ht.2) t ht.1
          by_contra htne
          exact (hQp t htne).ne' hQt
        rw [← hmeet]
        exact ⟨hvS, v.2⟩
      exact hvne ((Submodule.mem_bot ℝ).mp hvbot)
  omega

/-- (b) `dim Fix(u²) = e₊(u) + e₋(u)`. -/
theorem finrank_fix_sq {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
    (cs : CoxeterSystem M W) (u : W) :
    Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs (u * u) - 1)) =
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u - 1)) +
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u + 1)) := by
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  have hmul : σ (u * u) = σ u * σ u := map_mul σ u u
  have h := finrank_ker_sq_eq (σ u)
  rw [hmul]
  exact h

/-- (a) `e₊(u) + e₋(u) ≡ |B| (mod 2)` for finite `W`. -/
theorem eplus_add_eminus_mod_two {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
    [Finite W] (cs : CoxeterSystem M W) (u : W) :
    (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u - 1)) +
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs u + 1))) % 2 =
      Fintype.card B % 2 := by
  let σ := F16.CoxeterSystem.geometricRepresentation cs
  have h := pm_sum_mod_two (CoxeterMatrix.geometricForm M)
    ⟨fun x y => Glue.geometricForm_comm x y⟩
    (fun v hv => Glue.geometricForm_pos cs v hv)
    (σ u)
    (fun x y => Glue.geometricForm_geometricRepresentation cs u x y)
    (σ u⁻¹)
    (fun v => Glue.geometricRepresentation_apply_inv_apply cs u v)
    (fun v => Glue.geometricRepresentation_inv_apply_apply cs u v)
  simpa [Module.finrank_finsupp_self] using h

end HXT2
