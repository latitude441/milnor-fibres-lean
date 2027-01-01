/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import all Library.ThirdParty.Algebra.Cluster.ExchangeMatrix.Basic
import all Library.ThirdParty.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
import all Library.ThirdParty.Extra.Algebra.ClusterScattering.TropicalSeed
import all Library.ThirdParty.LinearAlgebra.Matrix.OneSubVecMulVec
import all Library.MilnorTools.CharacteristicEqSignedFixedSpaces
public import Library.MilnorTools.FixedIff
public import Library.MilnorTools.CharacteristicEqSignedFixedSpaces
public import Library.MilnorTools.ListOfFace
public import Library.MilnorTools.ForkAltProdZero

@[expose] public section

/-!
# The conjugacy theorem of Springer for the maximal eigenspaces

HAND PROOF. Let `V(w, μ)` be the eigenspace of `w` on `V ⊗ ℂ`, let `f` be basic invariants, and let `a(μ)` be the number of the degrees `d` with `μ^d = 1`.
1. (`cover`) Let `V(g, μ)` have the dimension `a(μ)`. Let `y ∈ V(w, μ)`. The invariants whose degree does not satisfy `μ^d = 1` are `0` at each `μ`-eigenvector. For the other `a(μ)` invariants consider the `a(μ)` equations `f_i(x) = f_i(s y)` in the `a(μ) + 1` variables `(x, s)`, `x ∈ V(g, μ)`, `s ∈ ℂ`. They are homogeneous, so by the dimension count for homogeneous equations there is a common zero `(x, s) ≠ 0`. Then all basic invariants agree at `x` and `s y`, and these points are in one orbit: `p x = s y`. Here `s ≠ 0`, because `s = 0` gives `x = 0`. So `y = p (x/s)`.
2. (`below`) So `V(w, μ)` is the union of its intersections with the finitely many translates `p V(g, μ)`. A vector space over an infinite field is not a finite union of proper subspaces. So one translate contains `V(w, μ)`.
3. (`max_iff`) Each `V(w, μ)` has dimension at most `a(μ)`, and one that is maximal under inclusion has the dimension `a(μ)` (`eig_upper`, `max_lower`). So maximal under inclusion and largest dimension are the same.
4. (`map_eq`, `conj`) `p V(g, μ) = V(p g p⁻¹, μ)`. If `V(g, μ)` and `V(g', μ)` are maximal, then `V(g', μ) ⊆ p V(g, μ)` by step 2, and the two are equal by maximality.
5. (`mem_ker`, `real_conj`) The map `(x, y) ↦ x + iy` carries the space of the `z` with `e^(iθ) g z = z` onto `V(g, e^(-iθ))` and commutes with `W`. So step 4 holds in the real form too.

FIDELITY. The file proves a published theorem of Springer (regular elements of finite reflection groups, 1974) for finite real reflection groups, reducible or not, and each complex number `μ`. For the paper it is a support file and states no numbered result. `CONJ` is the conjugacy, `MAXDIM` the largest dimension, `BELOW` the inclusion of step 2, `REALFORM` the form for `V × V`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace SPRINGCONJ

open scoped TensorProduct

open FUSSFACES (ES aD)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the eigenspace `V(w, μ)` of `w` on `V ⊗ ℂ` is maximal under inclusion among the `V(w', μ)`, `w'` in `W` -/
def MaxC (μ : ℂ) (w : W) : Prop := ∀ w' : W, ¬ ES cs μ w < ES cs μ w'

end Defs

/-- **SPRINGER'S CONJUGACY THEOREM for every finite Coxeter group** (reducible or not) and every complex number `μ`: the maximal ones among the eigenspaces `V(w, μ)`, `w` in `W`, are
conjugate under `W` -/
def CONJ : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (μ : ℂ) (g g' : W), MaxC cs μ g → MaxC cs μ g' →
  ∃ p : W, ES cs μ g' = (ES cs μ g).map (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p))

/-- the maximal ones are those of the largest dimension, the number of the degrees `d` with `μ^d = 1` -/
def MAXDIM : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Fintype W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (f : PaperII.BasicInvariants cs) (μ : ℂ) (g : W),
  MaxC cs μ g ↔ Module.finrank ℂ (ES cs μ g) = aD cs f μ

/-- one eigenspace lies in a conjugate of each maximal one -/
def BELOW : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (μ : ℂ) (g w : W), MaxC cs μ g →
  ∃ p : W, ES cs μ w ≤ (ES cs μ g).map (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p))

/-- the same conjugacy in the real form `V × V` (real part, imaginary part), with the eigenspace `V(g, exp(-iθ))` as the space of the `z` with `exp(iθ) g z = z` -/
def REALFORM : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W) (θ : ℝ) (g g' : W),
  (∀ x : W, ¬ LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g - 1) < LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs x - 1)) →
  (∀ x : W, ¬ LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g' - 1) < LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs x - 1)) →
  ∃ p : W, LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g' - 1) = (LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g - 1)).map (CLSTAB.act cs p)

def UNIT_SPRINGCONJ : Prop := CONJ ∧ MAXDIM ∧ BELOW ∧ REALFORM

end SPRINGCONJ

namespace SPRINGCONJ

open scoped TensorProduct

open MvPolynomial Matrix FUSSFACES

section Cover

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (f : PaperII.BasicInvariants cs)

/-- a real polynomial after a complex linear map is a polynomial -/
theorem lin_sub {τ : Type} [Fintype τ] [DecidableEq τ] (A : (τ → ℂ) →ₗ[ℂ] (B → ℂ)) (p : MvPolynomial B ℝ) : ∃ P : MvPolynomial τ ℂ, ∀ x, aeval x P = aeval (R := ℝ) (A x) p := by
  refine ⟨aeval (R := ℝ) (fun b => ∑ j, C (A (Pi.single j 1) b) * X j) p, fun x => ?_⟩
  have h1 : ((aeval x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ).restrictScalars ℝ).comp (aeval (R := ℝ) (fun b => ∑ j, C (A (Pi.single j 1) b) * X j)) = aeval (R := ℝ) (A x) := by
    refine MvPolynomial.algHom_ext fun s => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X, AlgHom.restrictScalars_apply, map_sum]
    have h1 : x = ∑ j, x j • (Pi.single j 1 : τ → ℂ) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1]
    rw [_root_.map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, aeval_X, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    simp
  exact DFunLike.congr_fun h1 p

/-- **THE COVER**: if `V(g, μ)` has the largest dimension, each point of each `V(w, μ)` lies in a translate of `V(g, μ)` -/
theorem cover {μ : ℂ} {g w : W} (hg : Module.finrank ℂ (Eg cs μ g) = aD cs f μ) {y : B → ℂ} (hy : y ∈ Eg cs μ w) : ∃ p : W, ∃ x ∈ Eg cs μ g, C86.mC cs p *ᵥ x = y := by
  classical
  set d := Module.finrank ℂ (Eg cs μ g) with hd
  let e : (Fin d → ℂ) ≃ₗ[ℂ] Eg cs μ g := (Module.finBasis ℂ (Eg cs μ g)).equivFun.symm
  let L : (Fin d → ℂ) →ₗ[ℂ] (B → ℂ) := (Eg cs μ g).subtype ∘ₗ e.toLinearMap
  have hL : ∀ v, L v ∈ Eg cs μ g := fun v => (e v).2
  have hL0 : ∀ v, L v = 0 → v = 0 := fun v h => e.map_eq_zero_iff.mp (Subtype.ext h)
  let A1 : (Fin d ⊕ Unit → ℂ) →ₗ[ℂ] (B → ℂ) := L ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inl
  let A2 : (Fin d ⊕ Unit → ℂ) →ₗ[ℂ] (B → ℂ) := (LinearMap.proj (Sum.inr ())).smulRight y
  have hA1 : ∀ z, A1 z = L (fun i => z (Sum.inl i)) := fun z => rfl
  have hA2 : ∀ z, A2 z = z (Sum.inr ()) • y := fun z => rfl
  choose P1 hP1 using fun i => lin_sub A1 (f.generators i)
  choose P2 hP2 using fun i => lin_sub A2 (f.generators i)
  have key : ∃ z : Fin d ⊕ Unit → ℂ, z ≠ 0 ∧ ∀ i, aeval (R := ℝ) (A1 z) (f.generators i) = aeval (R := ℝ) (A2 z) (f.generators i) := by
    by_contra hno
    push Not at hno
    have h := kr (κ := Unit) (⊥ : Submodule ℂ (Fin d ⊕ Unit → ℂ)) (fun i : {i // μ ^ f.degree i = 1} => P1 i.1 - P2 i.1) (fun _ => ⊥)
      (fun i z hz => by rw [(Submodule.mem_bot ℂ).mp hz, map_sub, hP1, hP2, map_zero, map_zero, sub_self])
      (fun z hz => ⟨(), (Submodule.mem_bot ℂ).mpr (by
        by_contra hz0
        obtain ⟨i, hi⟩ := hno z hz0
        apply hi
        by_cases h1 : μ ^ f.degree i = 1
        · have h2 := hz ⟨i, h1⟩
          rw [map_sub, hP1, hP2] at h2
          exact sub_eq_zero.mp h2
        · have a1 := zero_of cs f (show A1 z ∈ Eg cs μ g from hL _) i h1
          have a2 := zero_of cs f (show A2 z ∈ Eg cs μ w from Submodule.smul_mem _ _ hy) i h1
          rw [a1, a2])⟩) (fun _ h => h)
    rw [finrank_bot, zero_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_subtype] at h
    have h2 : aD cs f μ = (Finset.univ.filter fun i => μ ^ f.degree i = 1).card := by unfold aD; congr
    omega
  obtain ⟨z, hz, hi⟩ := key
  obtain ⟨p, hp⟩ := sep cs f hi
  rw [hA1, hA2] at hp
  have ht : z (Sum.inr ()) ≠ 0 := fun ht => hz (by
    rw [ht, zero_smul] at hp
    have h5 : C86.mC cs p⁻¹ *ᵥ (C86.mC cs p *ᵥ L (fun i => z (Sum.inl i))) = C86.mC cs p⁻¹ *ᵥ 0 := congrArg (fun v => C86.mC cs p⁻¹ *ᵥ v) hp
    rw [mC_vec, inv_mul_cancel, C86.mC_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h5
    have h6 := hL0 _ h5
    funext s
    rcases s with i | u
    · exact congrFun h6 i
    · exact ht)
  refine ⟨p, (z (Sum.inr ()))⁻¹ • L (fun i => z (Sum.inl i)), Submodule.smul_mem _ _ (hL _), ?_⟩
  rw [Matrix.mulVec_smul, hp, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- each eigenspace lies in ONE translate of an eigenspace of the largest dimension -/
theorem below {μ : ℂ} {g : W} (hg : Module.finrank ℂ (Eg cs μ g) = aD cs f μ) (w : W) : ∃ p : W, Eg cs μ w ≤ (Eg cs μ g).map (Matrix.toLin' (C86.mC cs p)) := by
  classical
  obtain ⟨p, hp⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (k := ℂ) (E := Eg cs μ w) (p := fun p : W => ((Eg cs μ g).map (Matrix.toLin' (C86.mC cs p))).comap (Eg cs μ w).subtype) (by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨p, x, hx, h⟩ := cover cs f hg y.2
    exact Set.mem_iUnion.2 ⟨p, ⟨x, hx, by rw [Matrix.toLin'_apply]; exact h⟩⟩)
  refine ⟨p, fun y hy => ?_⟩
  have h : (⟨y, hy⟩ : Eg cs μ w) ∈ ((Eg cs μ g).map (Matrix.toLin' (C86.mC cs p))).comap (Eg cs μ w).subtype := by rw [hp]; exact Submodule.mem_top
  exact h

theorem map_eq {μ : ℂ} {g : W} (p : W) : (Eg cs μ g).map (Matrix.toLin' (C86.mC cs p)) = Eg cs μ (p * g * p⁻¹) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_Eg, Matrix.toLin'_apply, mC_vec, inv_mul_cancel_right, ← mC_vec, (mem_Eg cs).mp hx, Matrix.mulVec_smul]
  · intro hy
    refine ⟨C86.mC cs p⁻¹ *ᵥ y, (mem_Eg cs).mpr ?_, by rw [Matrix.toLin'_apply, mC_vec, mul_inv_cancel, C86.mC_one, Matrix.one_mulVec]⟩
    have h := congrArg (fun v => C86.mC cs p⁻¹ *ᵥ v) ((mem_Eg cs).mp hy)
    rw [mC_vec, Matrix.mulVec_smul] at h
    rw [mC_vec, ← h]; congr 2; group

/-- maximal under inclusion = the largest dimension -/
theorem max_iff (μ : ℂ) (g : W) : (∀ w, ¬ Eg cs μ g < Eg cs μ w) ↔ Module.finrank ℂ (Eg cs μ g) = aD cs f μ := by
  constructor
  · intro h
    exact le_antisymm (eig_upper cs f μ g) (max_lower cs f fun w hw => by
      by_contra hn; exact h w (lt_of_le_not_ge hw hn))
  · intro h w hlt
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := eig_upper cs f μ w
    omega

theorem conj {μ : ℂ} {g g' : W} (h : ∀ w, ¬ Eg cs μ g < Eg cs μ w) (h' : ∀ w, ¬ Eg cs μ g' < Eg cs μ w) : ∃ p : W, Eg cs μ g' = (Eg cs μ g).map (Matrix.toLin' (C86.mC cs p)) := by
  obtain ⟨f⟩ := PaperII.theorem2c.basicInvariantsExist cs
  obtain ⟨p, hp⟩ := below cs f ((max_iff cs f μ g).1 h) g'
  refine ⟨p, ?_⟩
  rw [map_eq] at hp ⊢
  by_contra hn
  exact h' _ (lt_of_le_of_ne hp hn)

end Cover

section Tensor

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem es_eq (μ : ℂ) (w : W) : ES cs μ w = (Eg cs μ w).comap (eV B).toLinearMap := by
  ext x; exact mem_ES cs

theorem es_le (μ : ℂ) (w w' : W) : ES cs μ w ≤ ES cs μ w' ↔ Eg cs μ w ≤ Eg cs μ w' := by
  rw [es_eq, es_eq]
  constructor
  · intro h y hy
    have := h (show (eV B).symm y ∈ _ from by rw [Submodule.mem_comap]; simpa using hy)
    rw [Submodule.mem_comap] at this; simpa using this
  · intro h; exact Submodule.comap_mono h

theorem maxC_iff (μ : ℂ) (g : W) : MaxC cs μ g ↔ ∀ w, ¬ Eg cs μ g < Eg cs μ w := by
  unfold MaxC
  simp only [lt_iff_le_not_ge, es_le]

theorem es_map (μ : ℂ) (g p : W) : (ES cs μ g).map (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs p)) = ES cs μ (p * g * p⁻¹) := by
  have hr : ∀ (w : W) x, eV B (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) x) = C86.mC cs w *ᵥ eV B x := fun w x => eV_act cs w x
  ext y
  rw [es_eq cs μ (p * g * p⁻¹), Submodule.mem_comap, ← map_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨eV B x, (mem_ES cs).1 hx, by rw [Matrix.toLin'_apply]; exact (hr p x).symm⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨(eV B).symm x, (mem_ES cs).2 (by simpa using hx), (eV B).injective ?_⟩
    rw [hr, LinearEquiv.apply_symm_apply]; exact h

end Tensor

section Real

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- the point `a + i b` of `ℂ^B` -/
noncomputable def cx (z : (B →₀ ℝ) × (B →₀ ℝ)) : B → ℂ := fun i => (z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I

theorem cx_inj : Function.Injective (cx (B := B)) := fun z z' h => by
  have h1 : ∀ i, z.1 i = z'.1 i ∧ z.2 i = z'.2 i := fun i => by
    have h2 := congrFun h i
    unfold cx at h2
    exact ⟨by simpa using congrArg Complex.re h2, by simpa using congrArg Complex.im h2⟩
  exact Prod.ext (Finsupp.ext fun i => (h1 i).1) (Finsupp.ext fun i => (h1 i).2)

theorem cx_surj (y : B → ℂ) : ∃ z, cx (B := B) z = y :=
  ⟨(Finsupp.equivFunOnFinite.symm fun i => (y i).re, Finsupp.equivFunOnFinite.symm fun i => (y i).im), funext fun i => by simp [cx, Complex.re_add_im]⟩

theorem cx_act (g : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : cx (CLSTAB.act cs g z) = C86.mC cs g *ᵥ cx z := by
  have h : cx z = (fun i => (z.1 i : ℂ)) + Complex.I • fun i => (z.2 i : ℂ) := by
    funext i; simp [cx, mul_comm]
  rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, mC_real, mC_real]
  funext i
  simp [cx, CLSTAB.act, mul_comm]

theorem cx_rot (θ : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : cx (ROTCM.rotL B θ z) = Complex.exp (θ * Complex.I) • cx z := by
  funext i
  rw [ROTCM.rotL_apply, Complex.exp_mul_I]
  apply Complex.ext
  all_goals simp [cx, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  all_goals ring

theorem mem_ker (θ : ℝ) (g : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) : z ∈ LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g - 1) ↔ cx z ∈ Eg cs (Complex.exp (θ * Complex.I))⁻¹ g := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, LinearMap.comp_apply, ← cx_inj.eq_iff, cx_rot, cx_act, mem_Eg]
  exact (eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).symm

theorem ker_le (θ : ℝ) (g g' : W) : LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g - 1) ≤ LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g' - 1) ↔
    Eg cs (Complex.exp (θ * Complex.I))⁻¹ g ≤ Eg cs (Complex.exp (θ * Complex.I))⁻¹ g' := by
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := cx_surj y
    exact (mem_ker cs θ g' z).1 (h ((mem_ker cs θ g z).2 hy))
  · intro h z hz
    exact (mem_ker cs θ g' z).2 (h ((mem_ker cs θ g z).1 hz))

theorem real_conj (θ : ℝ) (g g' : W) (h : ∀ x : W, ¬ LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g - 1) < LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs x - 1))
    (h' : ∀ x : W, ¬ LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g' - 1) < LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs x - 1)) :
    ∃ p : W, LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g' - 1) = (LinearMap.ker (ROTCM.rotL B θ ∘ₗ CLSTAB.act cs g - 1)).map (CLSTAB.act cs p) := by
  simp only [lt_iff_le_not_ge, ker_le] at h h'
  simp only [← lt_iff_le_not_ge] at h h'
  obtain ⟨p, hp⟩ := conj cs h h'
  refine ⟨p, ?_⟩
  ext z
  rw [mem_ker, hp]
  constructor
  · rintro ⟨x, hx, hxz⟩
    obtain ⟨y, rfl⟩ := cx_surj x
    refine ⟨y, (mem_ker cs θ g y).2 hx, cx_inj ?_⟩
    rw [cx_act]; exact hxz
  · rintro ⟨y, hy, rfl⟩
    exact ⟨cx y, (mem_ker cs θ g y).1 hy, by rw [Matrix.toLin'_apply]; exact (cx_act cs p y).symm⟩

end Real

theorem unitProof_SPRINGCONJ : UNIT_SPRINGCONJ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B W _ _ _ _ M cs μ g g' h h'
    have := Fintype.ofFinite W
    obtain ⟨p, hp⟩ := conj cs ((maxC_iff cs μ g).1 h) ((maxC_iff cs μ g').1 h')
    refine ⟨p, ?_⟩
    rw [es_map, es_eq, es_eq, hp, map_eq]
  · intro B W _ _ _ _ M cs f μ g
    rw [maxC_iff, max_iff cs f]
    exact iff_of_eq (congrArg (· = _) (ES_fin cs μ g).symm)
  · intro B W _ _ _ _ M cs μ g w h
    have := Fintype.ofFinite W
    obtain ⟨f⟩ := PaperII.theorem2c.basicInvariantsExist cs
    obtain ⟨p, hp⟩ := below cs f ((max_iff cs f μ g).1 ((maxC_iff cs μ g).1 h)) w
    refine ⟨p, ?_⟩
    rw [map_eq] at hp
    rw [es_map]; exact (es_le cs μ _ _).2 hp
  · intro B W _ _ _ _ M cs θ g g' h h'
    have := Fintype.ofFinite W
    exact real_conj cs θ g g' h h'

end SPRINGCONJ
