/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.FacetBasis
public import Library.MilnorTools.HopfGeTwo

@[expose] public section

/-!
# The space of the rays of a cone

HAND PROOF. Two points of an invariant set `C` are on one ray if one is a positive real multiple of the other. This is an equivalence relation. The group acts linearly, so it acts on the quotient `Ray C`. `Ps_scale`: the period map has `Ψ(r z) = r^κ Ψ(z)` for `r > 0` with `κ = (mh+2)/2`. So `Ψ^(-1)(s z) = s^(1/κ) Ψ^(-1)(z)`, and
`Ψ^(-1)` takes rays to rays.

FIDELITY. This is a support file; it states no printed result.
-/

set_option autoImplicit false


noncomputable section

namespace Z3Kper

section Abs

open Set Topology Function N3REC HXP3T95HT N3LAT MILROT

variable {G : Type} [Group G] [Finite G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z] [SMulCommClass G ℝ Z] [ContinuousConstSMul G Z]

/-- two points are on the same ray -/
def raySet (C : SubMulAction G Z) : Setoid C where
  r z z' := ∃ r : ℝ, 0 < r ∧ z'.1 = r • z.1
  iseqv := ⟨fun z => ⟨1, one_pos, (one_smul _ _).symm⟩, fun {z z'} ⟨r, hr, h⟩ => ⟨r⁻¹, inv_pos.2 hr, by rw [h, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩,
    fun {z z' z''} ⟨r, hr, h⟩ ⟨s, hs, h'⟩ => ⟨s * r, mul_pos hs hr, by rw [h', h, smul_smul]⟩⟩

/-- the space `C / ℝ_{>0}` of the rays of `C`, with the quotient topology -/
def Ray (C : SubMulAction G Z) : Type := Quotient (raySet C)

instance (C : SubMulAction G Z) : TopologicalSpace (Ray C) := inferInstanceAs (TopologicalSpace (Quotient (raySet C)))

/-- `G` acts on the rays -/
instance (C : SubMulAction G Z) : MulAction G (Ray C) where
  smul g := Quotient.map (sa := raySet C) (sb := raySet C) (fun z => g • z) (by
    rintro z z' ⟨r, hr, h⟩
    exact ⟨r, hr, by change g • z'.1 = r • g • z.1; rw [h, smul_comm]⟩)
  one_smul x := by
    induction x using Quotient.inductionOn with
    | _ z => exact congrArg (Quotient.mk (raySet C)) (one_smul G z)
  mul_smul g g' x := by
    induction x using Quotient.inductionOn with
    | _ z => exact congrArg (Quotient.mk (raySet C)) (mul_smul g g' z)

variable {V : Type} [Fintype V] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)} [GInv G L]

end Abs

section Main

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open N3REC HXP3T95HT MILROT Z3Flat Z3Per

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}

variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hm2 hst in
theorem Ps_scale {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {s : ℝ} (hs : 0 < s) (z : B → ℂ) : ∃ r : ℝ, 0 < r ∧ (Ps Φ').symm (s • z) = r • (Ps Φ').symm z := by
  have hk : (0 : ℝ) < ((m : ℝ) * χ.order + 2) / 2 := by positivity
  refine ⟨s ^ (((m : ℝ) * χ.order + 2) / 2)⁻¹, Real.rpow_pos_of_pos hs _, ?_⟩
  obtain ⟨e, rfl⟩ := (vcH cs).surjective z
  have h1 : ∀ e, (Ps Φ').symm (vc cs e) = vc cs (Φ'.symm e) := fun e => by rw [Homeomorph.symm_apply_eq, Ps_vc, Homeomorph.apply_symm_apply]
  have h2 : ∀ (r : ℝ) (e : VC cs), r • vc cs e = vc cs (r • e) := fun r e => by rw [vc_rsmul]; ext i; simp
  change (Ps Φ').symm (s • vc cs e) = _ • (Ps Φ').symm (vc cs e)
  rw [h2, h1, h1, h2, ← radial' χ hM hm2 hst hH (Real.rpow_pos_of_pos hs _), ← Real.rpow_mul hs.le, inv_mul_cancel₀ hk.ne', Real.rpow_one]

end Main

end Z3Kper

end
