/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.IteratesJoint
public import MilnorFibres.ShortProofs.EvenLevelsTheorem

@[expose] public section

/-!
# The text after Theorem 6.13: the case `r = 1`, `Z_1` is homeomorphic to the complex

PRINTED TEXT (after Theorem 6.13): "For $r=1$ we have $l=k$ and $2l=m$, and $Z_1$ is even homeomorphic to $|\CPF^{(m)}(W)|$ by Theorem 1.2."

HAND PROOF. Let `m = 2k`, `κ = kh + 1`. For `r = 1` the equation `l h = κ^r - 1 = kh` gives `l = k`, so `2l = m`. The set `Z_1` is the set of the `z` with `q(z) ∈ V` and `⟨q(z), q(z)⟩ = 1`. With `P(z) = ⟨q(z), q(z)⟩` this is the set of the points of the fibre `{P = 1}` at which `q` is real. By Theorem 1.2 (module EvenLevelsTheorem, `properties_of`) this set is homeomorphic to `|CPF^(m)(W)|`, by a map that commutes with `W × D_{2D}`.

NO CITED THEOREM.

FIDELITY. `M` is irreducible, `cs` has a finite group, `k ≥ 1` and `m = k + k`; `q` is any polynomial map with the properties `EVEN.IsQ` of Proposition 6.1. `Zr M q r` is the set `Z_r` of Theorem 6.13: the points whose image under the `r`-th iterate of `q` is real and has the length one (the roots have the length one in Lean, so the form is one half of the printed one; this rescales the sphere, and `q` is fixed up to the scale by `IsQ`). `preimage_one`: `l h = κ^1 - 1` implies `l = k` and `2l = m`; there is an action `AC` of `W × D_{2D}` on `V_ℂ`, given by `W`, the scalar `e^{2πi/D}` and the complex conjugation, that keeps `Z_1`; for both signs `s` of the rotation the complex has the corresponding dihedral action and there is a homeomorphism from its realization to `Z_1` that commutes with the group.

AI reader verdicts:
- `MilnorFibres.PreimageOfSphere.preimage_one`: STRONGER than the sentence after Theorem 6.13 on r = 1: the homeomorphism also commutes with W x Dih. The sentences on general r are not in it. They are in `MilnorFibres.IterateComplex.iterate_complex` and `MilnorFibres.IteratesJoint.iterates_joint`.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.PreimageOfSphere
open F1 F16 CLFOLDOPP
open N3REC HXP3T95HT MILROT PLDIH
open MvPolynomial (eval)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the inverse image `Z_r` of the unit sphere of `V` under the iterate `q^r` -/
def Zr (M : CoxeterMatrix B) (q : B → MvPolynomial B ℂ) (r : ℕ) : Set (B → ℂ) :=
  {z | (∀ i, ((fun z i => eval z (q i))^[r] z i).im = 0) ∧
    ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * (fun z i => eval z (q i))^[r] z i * (fun z i => eval z (q i))^[r] z j = 1}

theorem sq_eval (q : B → MvPolynomial B ℂ) (z : B → ℂ) : eval z (EVMIL.sqQ M q) = ∑ i, ∑ j, ((F16.CoxeterMatrix.geometricForm M (simpleRoot i) (simpleRoot j) : ℝ) : ℂ) * eval z (q i) * eval z (q j) := by
  simp only [EVMIL.sqQ, map_sum, map_mul, MvPolynomial.eval_C]

/-- **The text after Theorem 6.13, the case `r = 1`.** -/
theorem preimage_one (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {k : ℕ} (hk : 1 ≤ k) {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun z i => eval z (q i)) :
    -- the numbers for `r = 1`: `l = k` and `2l = m`
    (∀ l : ℕ, l * χ.order = (k * χ.order + 1) ^ 1 - 1 → l = k ∧ 2 * l = k + k) ∧
    -- `W × D_{2D}` acts on `V_ℂ`: `W`, the scalar `e^{2πi/D}` and the complex conjugation; `Z_1` is stable
    ∃ AC : MulAction (DG cs ((k + k) * χ.order + 2)) (B → ℂ), IsCj cs ((k + k) * χ.order + 2) AC ∧ (∀ g, ∀ z ∈ Zr M q 1, AC.smul g z ∈ Zr M q 1) ∧
      -- for both signs of the rotation the complex of the level `m = 2k` is homeomorphic to `Z_1`, by a map that commutes with the group
      ∀ s : Bool, ∃ (a : MulAction (DG cs ((k + k) * χ.order + 2)) (VT χ (k + k))) (h : IsDih χ (k + k) s a),
        letI := a; haveI : GInv (DG cs ((k + k) * χ.order + 2)) (Kx χ (k + k)) := ⟨h.inv⟩
        ∃ e : R (Kx χ (k + k)) ≃ₜ Zr M q 1, ∀ (g : DG cs ((k + k) * χ.order + 2)) t, (e (g • t)).1 = AC.smul g (e t).1 := by
  have hh : 0 < χ.order := orderOf_pos _
  obtain ⟨-, -, -, -, hP, AC, hAC, AY, hAY, st, -, ha, h⟩ := EvenLevels.properties_of hM χ ⟨k, rfl⟩ (by omega) hQ
  have hZ : ∀ z, z ∈ Zr M q 1 ↔ (∀ i, (eval z (q i)).im = 0) ∧ eval z (EVMIL.sqQ M q) = 1 := fun z => by rw [sq_eval]; rfl
  refine ⟨fun l hl => ?_, AC, hAC, fun g z hz => ?_, fun s => ?_⟩
  · rw [pow_one, Nat.add_sub_cancel] at hl
    have := Nat.eq_of_mul_eq_mul_right hh hl
    omega
  · obtain ⟨h1, h2⟩ := (hZ z).1 hz
    have h3 := st g ⟨z, h2⟩ h1
    rw [hAY] at h3
    exact (hZ _).2 ⟨h3, by rw [← hAY g ⟨z, h2⟩]; exact (AY.smul g ⟨z, h2⟩).2⟩
  · obtain ⟨a, h1⟩ := ha s
    obtain ⟨⟨e, he⟩, -⟩ := h s a h1
    let f : {x : hP.Lev // EvenLevels.RealAt q x.1} ≃ₜ Zr M q 1 :=
      { toFun := fun x => ⟨x.1.1, (hZ _).2 ⟨x.2, x.1.2⟩⟩
        invFun := fun z => ⟨⟨z.1, ((hZ _).1 z.2).2⟩, ((hZ _).1 z.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact ⟨a, h1, e.trans f, fun g t => (congrArg Subtype.val (he g t)).trans (hAY g _)⟩
end MilnorFibres.PreimageOfSphere
end
