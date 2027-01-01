/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.CKApply

@[expose] public section

/-!
# The homeomorphism `Ψ` in real coordinates and its properties

HAND PROOF. `fullW` starts with a homeomorphism `Φ'` of `V_ℂ` that has the properties `IsHolForm`: it commutes with `W`, with the conjugation and with the scalings, it keeps the chamber, and it carries the flat charts of the fan to the frames of flat functions. Put `Ψ = Φ'⁻¹`, read in the coordinates `V × V`. Each item of `FullSt` is one property of `Φ'` in these coordinates:
`Ψ(0) = 0`; `Ψ` maps the open chamber onto itself, because `z` is in the chamber exactly if `Ψ(z)` is; `Ψ` commutes with `W`, with the conjugation and with the rotation `ζ`; `Ψ(r^κ z) = r Ψ(z)` for `r > 0`, by the action of the real numbers `κ log r`; and the rotation by the angle `κt` becomes the multiplication by `e^(it)`. For the last item the given rotation `ro` is equal to the
rotation that `Φ'` defines, by the uniqueness of the rotation (`IsRot.uniq`). Near a point of a flat chart, `flat_fr` gives a frame of flat functions that is an affine function of the chart, and conversely.

FIDELITY. `FullSt` is a definition: it lists the statements (a) and (b') of Proposition A.13 for a given map `Ψ`. The file is a support file; the printed proposition is stated in the folder `MilnorFibres/`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

/-- the open chamber `C ⊂ V ⊂ V_ℂ` -/
def Cham {B' : Type} [Fintype B'] [DecidableEq B'] (M : CoxeterMatrix B') (z : (B' →₀ ℝ) × (B' →₀ ℝ)) : Prop := z.2 = 0 ∧ ∀ j, 0 < ip M (simpleRoot j) z.1

section Final

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the statements (a) and (b') of `prop:full` for the map `Ψ` -/
def FullSt {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (st : B → B) (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)))
    (Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) : Prop :=
      Ψ 0 = 0 ∧ Ψ '' {z | Cham M z} = {z | Cham M z} ∧
      (∀ w z, Ψ (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (Ψ z)) ∧ (∀ z, Ψ (cjL B z) = cjL B (Ψ z)) ∧ (∀ z, Ψ (ze χ m z) = ze χ m (Ψ z)) ∧
      (∀ r : ℝ, 0 < r → ∀ z, Ψ (r ^ (ka χ m) • z) = r • Ψ z) ∧
      (∀ (t : ℝ) z, vc cs (toVC cs (Ψ (ro (ka χ m * t) z))) = Complex.exp ((t : ℂ) * Complex.I) • vc cs (toVC cs (Ψ z))) ∧
      ∀ c, FlatCh cs χ st m c → ∀ z ∈ c.source, ∃ G, IsFramem cs χ m G (vc cs (toVC cs (Ψ z))) ∧ ∃ (L L' : Matrix B B ℂ) (b b' : B → ℂ),
        (∀ᶠ z' in 𝓝 z, c z' = L.mulVec (G (vc cs (toVC cs (Ψ z')))) + b) ∧ ∀ᶠ z' in 𝓝 z, G (vc cs (toVC cs (Ψ z'))) = L'.mulVec (c z') + b'

theorem fullW {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ))) (hR : IsRot cs χ st m ro)
    {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ') :
    ∃ Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), (∀ z, vc cs (toVC cs (Ψ z)) = uM Φ' z) ∧ FullSt cs χ m st ro Ψ := by
  let Ψ : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)) := (tv cs).trans (Φ'.symm.trans (tv cs).symm)
  have hu : ∀ z, vc cs (toVC cs (Ψ z)) = uM Φ' z := fun z => by
    show vc cs (tv cs ((tv cs).symm _)) = _
    rw [Homeomorph.apply_symm_apply]; rfl
  have hi : ∀ {z z'}, uM Φ' z = vc cs (toVC cs z') → Ψ z = z' := fun {z z'} h => (toVC cs).injective (vc_inj cs ((hu z).trans h))
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  have hro : ∀ t z, uM Φ' (ro t z) = Complex.exp ((t : ℂ) * Complex.I / ka χ m) • uM Φ' z := fun t z => by
    rw [hR.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH) t z, uM_Rt]
  have ch : ∀ e : VC cs, (e.2 = 0 ∧ ∀ j, 0 < (pr M (simpleRoot j) (vc cs e)).re) ↔ Cham M ((tv cs).symm e) := fun e => by
    obtain ⟨z, rfl⟩ := (tv cs).surjective e
    rw [Homeomorph.symm_apply_apply]
    refine and_congr ?_ (forall_congr' fun j => ?_)
    · constructor
      · intro h; exact Finsupp.ext fun i => congrFun h i
      · intro h; exact funext fun i => DFunLike.congr_fun h i
    · rw [show (tv cs) z = toVC cs z from rfl, pr_vc]
      have k : ip M (simpleRoot j) z.1 = 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) z.1 := rfl
      rw [k]; simp
  have chΨ : ∀ z, Cham M (Ψ z) ↔ Cham M z := fun z => by
    have h := hH.2.2.2.2.1 (Φ'.symm (tv cs z))
    rw [Homeomorph.apply_symm_apply, ch, ch, Homeomorph.symm_apply_apply] at h
    exact h
  refine ⟨Ψ, hu, hi ?_, ?_, fun w z => hi ?_, fun z => hi ?_, fun z => hi ?_, fun r hr z => hi ?_, fun t z => ?_, fun c hc z hz => ?_⟩
  · rw [uM_zero χ hH]
    funext i
    show (0 : ℂ) = (((0 : B →₀ ℝ) i : ℝ) : ℂ) + (((0 : B →₀ ℝ) i : ℝ) : ℂ) * Complex.I
    simp
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact (chΨ y).2 hy
    · intro hz; exact ⟨Ψ.symm z, (chΨ _).1 (by rw [Homeomorph.apply_symm_apply]; exact hz), Ψ.apply_symm_apply z⟩
  · rw [uM_W χ hH, ← hu, LINEZ.gC_vc]
    congr 1
  · rw [uM_cj χ hH, ← hu, ← cj_vc, cjH]; simp
  · rw [uM_ze hM χ hm2 hst hH, ← hu]
    have h1 : ze χ m (Ψ z) = ROTCM.rotL B (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z) := rfl
    rw [h1, rot_vc]
    congr 2
    unfold ka; push_cast; field_simp
  · have h1 : r ^ (ka χ m) = Real.exp (ka χ m * Real.log r) := by rw [Real.rpow_def_of_pos hr, mul_comm]
    rw [h1, ← rt_dil hM χ hm2 hst hH, uM_Rt, ← hu, vc_smul]
    have h2 : Complex.exp (((ka χ m * Real.log r : ℝ) : ℂ) / ka χ m) = (r : ℂ) := by
      rw [Complex.ofReal_mul, mul_div_cancel_left₀ _ hk, ← Complex.ofReal_exp, Real.exp_log hr]
    rw [h2]; funext i; simp
  · rw [hu, hu, hro]
    congr 2
    push_cast; field_simp
  · obtain ⟨h1, z₀, h2⟩ := hc
    obtain ⟨G, g1, L, L', b, b', g2, g3⟩ := flat_fr hM χ hm2 hst hH ⟨hz, h2.dn, h2.up⟩ (h1 z hz)
    refine ⟨G, by rw [hu]; exact g1, L, L', b, b', ?_, ?_⟩
    · filter_upwards [(uM Φ').continuous.continuousAt.eventually g2] with z' h; rw [hu, ← h, Homeomorph.symm_apply_apply]
    · filter_upwards [(uM Φ').continuous.continuousAt.eventually g3] with z' h; rw [hu, h, Homeomorph.symm_apply_apply]

end Final

end PLZ5
