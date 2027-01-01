/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemAtomsRefl
public import Library.MilnorTools.RangeTopEqBot

@[expose] public section

/-!
# The integral homology of a shellable complex

HAND PROOF. `X` is a finite complex with a shelling. The claim (`unitProof_SPHRZ`): the reduced integral homology is 0 off the top degree, and in the top degree it is free of finite rank, with the rank equal to the number of the facets of the shelling whose whole boundary is
in the earlier ones. (1) A shellable complex is Cohen-Macaulay over `ℤ`, so its homology is 0 off the top degree and is free of finite rank there (`homology_of_isCM`). Only the rank remains. (2) `finrank_int_rat`: let `K` be the integral and `K'` the rational solutions of the same
integral equations. A basis of `K` stays independent over `ℚ`: a rational relation, multiplied by a common denominator, is an integral relation. It spans `K'`: each `q ∈ K'` has a multiple `D q` in `K`. So the ranks are equal. (3) `ker_rank`: use (2) for the cycles of the
degree `k - 1`. The integral and the rational boundary matrices have the same entries (`entry_eq`). (4) `B_top_eq_bot`, `finrank_H_top`: if each face has at most `k` points, there is no chain in the next degree, so there are no boundaries, and the top homology is the group of the
cycles, over `ℤ` and over `ℚ`. (5) So the integral rank is the dimension of the rational top homology, and `unitProof_SPHRQ` gives that number.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace SPHRZ

open F1

/-- For every finite complex `X` on a finite linearly ordered vertex type with a shelling `Fc 0, ..., Fc (N-1)` (SHL's
definition): `H~_i(X; ℤ) = 0` for `i ≠ dim X`, and `H~_(dim X)(X; ℤ)` is free of finite rank `N(Fc)` (TRE's `Nsph`):
the homology of a wedge of `N(Fc)` spheres of dimension `dim X`. -/
def UNIT_SPHRZ : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (X : Finset (Finset V)) (N : ℕ) (Fc : ℕ → Finset V),
    SHL.IsShelling X N Fc →
      (∀ i : ℤ, i ≠ dim X → Subsingleton (homology X i)) ∧
      Module.Free ℤ (homology X (dim X)) ∧ Module.Finite ℤ (homology X (dim X)) ∧
      Module.finrank ℤ (homology X (dim X)) = LCTRE.Nsph (fun k : Fin N => Fc k)

end SPHRZ

namespace HXSPHRZAux

open F1

/-- Integer and rational kernels of the same integer relations have the same rank. -/
theorem finrank_int_rat {ι : Type} [Fintype ι] (KZ : Submodule ℤ (ι → ℤ)) (KQ : Submodule ℚ (ι → ℚ))
    (h1 : ∀ z ∈ KZ, (fun i => (z i : ℚ)) ∈ KQ)
    (h2 : ∀ q ∈ KQ, ∀ (d : ℕ) (zi : ι → ℤ), 0 < d → (∀ i, (zi i : ℚ) = d * q i) → zi ∈ KZ) :
    Module.finrank ℤ KZ = Module.finrank ℚ KQ := by
  classical
  have : Module.Finite ℤ KZ := inferInstance
  have : Module.Free ℤ KZ := inferInstance
  let b := Module.finBasis ℤ KZ
  let v : Fin (Module.finrank ℤ KZ) → (ι → ℚ) := fun j i => (((b j : KZ) : ι → ℤ) i : ℚ)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    obtain ⟨D, m, hD, hm⟩ := HXG1DAux.clear_den g
    have hsum : ∑ j, m j • b j = 0 := by
      apply Subtype.ext
      funext i
      have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hgi
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply]
      apply Int.cast_injective (α := ℚ)
      push_cast
      simp only [hm]
      calc ∑ x, (D : ℚ) * g x * (((b x : KZ) : ι → ℤ) i : ℚ) = D * ∑ x, g x * v x i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            ring
        _ = 0 := by rw [hgi, mul_zero]
    have hmj := Fintype.linearIndependent_iff.1 b.linearIndependent m hsum j
    have hmj' := hm j
    rw [hmj, Int.cast_zero] at hmj'
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    exact (mul_eq_zero.1 hmj'.symm).resolve_left hD0
  have hspan : Submodule.span ℚ (Set.range v) = KQ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h1 _ (b j).2
    · intro q hq
      obtain ⟨D, zi, hD, hzi⟩ := HXG1DAux.clear_den q
      have hzK : zi ∈ KZ := h2 q hq D zi hD hzi
      let castL : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
        { toFun := fun z i => (z i : ℚ)
          map_add' := by intro a c; funext i; simp
          map_smul' := by intro c a; funext i; simp }
      let P : Submodule ℤ KZ := ((Submodule.span ℚ (Set.range v)).restrictScalars ℤ).comap (castL.comp KZ.subtype)
      have hbP : Submodule.span ℤ (Set.range b) ≤ P := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j, rfl⟩
      rw [b.span_eq] at hbP
      have hz : castL zi ∈ Submodule.span ℚ (Set.range v) := hbP (Submodule.mem_top : (⟨zi, hzK⟩ : KZ) ∈ ⊤)
      have hq' : q = (D : ℚ)⁻¹ • castL zi := by
        funext i
        have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
        show q i = (D : ℚ)⁻¹ * (zi i : ℚ)
        rw [hzi i, ← mul_assoc, inv_mul_cancel₀ hD0, one_mul]
      rw [hq']
      exact Submodule.smul_mem _ _ hz
  have := finrank_span_eq_card hli
  rw [hspan, Fintype.card_fin] at this
  exact this.symm

section Ker

variable {V : Type} [Fintype V] [LinearOrder V]

theorem zmem (X : Finset (Finset V)) (k : ℕ) (y : LCTRO.Fc V X k → ℚ)
    (hy : ∀ τ ∈ X, τ.card + 1 = k → ∑ σ : LCTRO.Fc V X k, LCTRO.bcoef σ.1 τ * y σ = 0) :
    y ∈ LCTRO.Z V X k := by
  cases k with
  | zero => exact Submodule.mem_top
  | succ j =>
    show y ∈ LinearMap.ker (LCTRO.bd V X j)
    rw [LinearMap.mem_ker]
    funext τ
    unfold LCTRO.bd
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    exact hy τ.1 τ.2.1 (by rw [τ.2.2])

theorem ker_rank (X : Finset (Finset V)) (k : ℕ) :
    Module.finrank ℤ (LinearMap.ker (F1.bd X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1))) =
      Module.finrank ℚ (LCTRO.Z V X k) := by
  let e1 := HXG1DAux.eG X k ((k : ℤ) - 1) (by ring)
  let E : (LCTRO.Fc V X k → ℚ) ≃ₗ[ℚ] (faces X ((k : ℤ) - 1) → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e1.symm
  rw [(E.submoduleMap (LCTRO.Z V X k)).finrank_eq]
  apply finrank_int_rat
  · intro z hz
    rw [Submodule.mem_map]
    refine ⟨fun σ => (z (e1 σ) : ℚ), ?_, ?_⟩
    · apply zmem
      intro τ hτ hk
      have hz' := congrFun (LinearMap.mem_ker.1 hz)
        ⟨τ, by simp only [faces, Finset.mem_filter]; exact ⟨hτ, by omega⟩⟩
      change (∑ s : faces X ((k : ℤ) - 1), F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) _ s * z s) = 0 at hz'
      rw [← Equiv.sum_comp e1] at hz'
      have hz'' := congrArg (Int.cast : ℤ → ℚ) hz'
      push_cast at hz''
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) hz''
      rw [← HXG1DAux.entry_eq σ.1 τ (by rw [σ.2.2]; omega)]
      rfl
    · funext t
      simp [E, e1]
  · intro q hq D zi hD hzi
    rw [Submodule.mem_map] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    rw [LinearMap.mem_ker]
    funext t'
    have h2 := t'.2
    simp only [faces, Finset.mem_filter] at h2
    have hrow := HXG1DAux.cycle_rows X k y hy t'.1 h2.1 (by omega)
    show (∑ s : faces X ((k : ℤ) - 1), F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) t' s * zi s) = 0
    rw [← Equiv.sum_comp e1]
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hterm : ∀ σ : LCTRO.Fc V X k,
        ((F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) t' (e1 σ) : ℤ) : ℚ) * ((zi (e1 σ) : ℤ) : ℚ) =
          (D : ℚ) * (LCTRO.bcoef σ.1 t'.1 * y σ) := by
      intro σ
      have he := HXG1DAux.entry_eq σ.1 t'.1 (by rw [σ.2.2]; omega)
      have hm : F1.bdMatrix X ((k : ℤ) - 1) ((k : ℤ) - 1 - 1) t' (e1 σ) = HXG1DAux.icoef σ.1 t'.1 := rfl
      rw [hzi, hm, he]
      simp only [E, LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
        Equiv.symm_apply_apply]
      ring
    rw [Finset.sum_congr rfl (fun σ _ => hterm σ), ← Finset.mul_sum, hrow]
    simp

/-- No boundaries at the top: no face has `k + 1` vertices. -/
theorem B_top_eq_bot (X : Finset (Finset V)) (k : ℕ) (hk : ∀ s ∈ X, s.card ≤ k) : LCTRO.B V X k = ⊥ := by
  have hE : IsEmpty (LCTRO.Fc V X (k + 1)) := ⟨fun σ => by have := hk σ.1 σ.2.1; rw [σ.2.2] at this; omega⟩
  unfold LCTRO.B
  rw [LinearMap.range_eq_bot]
  refine LinearMap.ext fun x => ?_
  have hx : x = 0 := funext fun σ => isEmptyElim σ
  rw [hx, map_zero, LinearMap.zero_apply]

theorem finrank_H_top (X : Finset (Finset V)) (k : ℕ) (hk : ∀ s ∈ X, s.card ≤ k) :
    Module.finrank ℚ (LCTRO.H V X k) = Module.finrank ℚ (LCTRO.Z V X k) := by
  have hb : Submodule.comap (LCTRO.Z V X k).subtype (LCTRO.B V X k) = ⊥ := by
    rw [B_top_eq_bot X k hk, Submodule.comap_bot, Submodule.ker_subtype]
  exact (Submodule.quotEquivOfEqBot _ hb).finrank_eq

end Ker

end HXSPHRZAux

open F1 in
theorem SPHRZ.unitProof_SPHRZ : SPHRZ.UNIT_SPHRZ := by
  intro V _ _ X N Fc h
  have hcm : IsCM X := SHCM.unitProof_SHCM.{0, 0}.2.1 _ _ ⟨N, Fc, h⟩
  obtain ⟨hvan, hfree, hfin⟩ := HXSPHHAux.homology_of_isCM X hcm
  refine ⟨hvan, hfree, hfin, ?_⟩
  have h2 := h.2.2.1 0 h.1
  have hd0 : (0 : ℤ) ≤ dim X + 1 := by rw [← h2]; positivity
  have hk0 : (((dim X + 1).toNat : ℕ) : ℤ) = dim X + 1 := Int.toNat_of_nonneg hd0
  have hkX : ∀ s ∈ X, s.card ≤ (dim X + 1).toNat := by
    intro s hs
    obtain ⟨i, hi, hsi⟩ := (h.2.1 s).1 hs
    have hc := Finset.card_le_card hsi
    have hci := h.2.2.1 i hi
    omega
  rw [(HXSPHHAux.topEquiv X).finrank_eq]
  have hd : dim X = (((dim X + 1).toNat : ℕ) : ℤ) - 1 := by omega
  rw [hd, HXSPHRZAux.ker_rank, ← HXSPHRZAux.finrank_H_top X _ hkX]
  exact (SPHRQ.unitProof_SPHRQ V X N Fc h).2
