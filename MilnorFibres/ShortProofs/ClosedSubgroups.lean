/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.PeriodCone
import Library.MilnorSteps.PeriodBounds

/-!
# Section 7.1: a subgroup and its closure have the same fixed spaces

PRINTED TEXT (Section 7.1): "A subgroup `H ≤ G` is closed if it contains every element of `G` that is the identity on `E_H`. For a subgroup `L` with closure `H` we have `E_L = E_H`, `|Δ|^L = |Δ|^H` and `Y^L = Y^H`."

HAND PROOF. Let `H` be the set of the elements of `G` that are the identity on `E_L`. It is a subgroup that contains `L`. So `E_H ⊆ E_L`, and by the definition of `H` each point of `E_L` is fixed by `H`. So `E_H = E_L`, and an element that is the identity on `E_H = E_L` is in `H`; so `H` is closed. As `Y ⊆ V_ℂ`, `Y^L = Y ∩ E_L = Y^H`. By Proposition 3.7 the complex is `G`-homeomorphic to the space of the rays of the period cone. Let the ray of `x` be fixed by `g`, `g x = r x` with `r > 0`. As `g` has finite order, `r = 1`. So if `L` fixes the point of the complex with the ray of `x`, then `x ∈ E_L = E_H`, and `H` fixes this ray and the point.

FIDELITY. `G = W × μ_D` is `GG cs (m h + 2)`, acting on `V_ℂ = B → ℂ`. `E_L` is `{x : ∀ h ∈ L, h x = x}`. `H` is given by its elements; the statement says that it is a closed subgroup, contains `L`, and has the same fixed points in `V_ℂ`, in the Milnor fibre `Y = {Q = 1}` of each good form and in the complex. The action on the complex is the one for which the embedding in the period cone is equivariant (`IsRot χ m false a`), as in Section 7.1. No cited theorem.

Reader verdicts:
- `closed_subgroups`: SAME, Section 7.1, closed subgroups: E_L = E_H and equal fixed sets in the fibre and in the complex, for the action of the paper.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.ClosedSubgroups
open F1 F16 F18 F74 CLCHART CLHALF CLFOLDOPP
open FUSSPL N3REC HXP3T95HT MILROT MilnorFibres.PeriodCone
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem smul_real {D : ℕ} (g : GG cs D) (r : ℝ) (x : B → ℂ) : g • (r • x) = r • g • x := by
  rw [gg_smul, gg_smul, show r • x = ((r : ℂ)) • x from (Complex.coe_smul r x).symm, map_smul, smul_comm, Complex.coe_smul]

/-- an element of finite order that keeps a ray fixes its points -/
theorem ray_fixed {D : ℕ} [NeZero D] (g : GG cs D) {x : B → ℂ} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (h : g • x = r • x) : g • x = x := by
  have h1 : ∀ n : ℕ, g ^ n • x = r ^ n • x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, smul_real, h, smul_smul, pow_succ]
  haveI : Finite (GG cs D) := inferInstanceAs (Finite (W × rootsOfUnity D ℂ))
  have h2 := h1 (orderOf g)
  rw [pow_orderOf_eq_one, one_smul] at h2
  have h3 : r ^ orderOf g = 1 := by
    have h4 : (r ^ orderOf g - 1) • x = 0 := by rw [sub_smul, one_smul, ← h2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right hx)
  have h4 : r = 1 := (pow_eq_one_iff_of_nonneg hr.le (orderOf_pos g).ne').1 h3
  rw [h, h4, one_smul]

/-- **Section 7.1, closed subgroups.** Hand proof and fidelity: the head of the file. -/
theorem closed_subgroups (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (L : Subgroup (GG cs (m * χ.order + 2))) :
    ∃ H : Subgroup (GG cs (m * χ.order + 2)),
      (∀ g, g ∈ H ↔ ∀ x : B → ℂ, (∀ h ∈ L, h • x = x) → g • x = x) ∧ L ≤ H ∧
      (∀ g : GG cs (m * χ.order + 2), (∀ x : B → ℂ, (∀ h ∈ H, h • x = x) → g • x = x) → g ∈ H) ∧
      (∀ x : B → ℂ, (∀ h ∈ L, h • x = x) ↔ ∀ h ∈ H, h • x = x) ∧
      (∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (m * χ.order + 2) Q) (y : hQ.Lev), (∀ h ∈ L, h • y = y) ↔ ∀ h ∈ H, h • y = y) ∧
      ∀ (a : MulAction (GG cs (m * χ.order + 2)) (VT χ m)) (h : IsRot χ m false a),
        letI := a; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
        ∀ t : HXP3T95HT.R (Kx χ m), (∀ h ∈ L, h • t = t) ↔ ∀ h ∈ H, h • t = t := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  let H : Subgroup (GG cs (m * χ.order + 2)) := fixingSubgroup (GG cs (m * χ.order + 2)) {x : B → ℂ | ∀ h ∈ L, h • x = x}
  have hH : ∀ g, g ∈ H ↔ ∀ x : B → ℂ, (∀ h ∈ L, h • x = x) → g • x = x := fun g => mem_fixingSubgroup_iff _
  have hLH : L ≤ H := fun g hg => (hH g).2 fun x hx => hx g hg
  have hE : ∀ x : B → ℂ, (∀ h ∈ L, h • x = x) ↔ ∀ h ∈ H, h • x = x := fun x => ⟨fun hx h hh => (hH h).1 hh x hx, fun hx h hh => hx h (hLH hh)⟩
  refine ⟨H, hH, hLH, fun g hg => (hH g).2 fun x hx => hg x ((hE x).1 hx), hE, fun Q hQ y => ?_, fun a ha => ?_⟩
  · refine ⟨fun hy h hh => Subtype.ext ((hE y.1).1 (fun h hh => congrArg Subtype.val (hy h hh)) h hh), fun hy h hh => hy h (hLH hh)⟩
  · obtain rfl : a = vtA hM χ hm2 := MulAction.ext (funext fun g => funext fun v => IsRot.unique hM χ hm2 ha (vtA_rot hM χ hm2) g v)
    letI := vtA hM χ hm2
    haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨ha.inv⟩
    obtain ⟨st, hst, R, Ψ, -, hPR, -⟩ := Z3Per.thm_period (m := m) hM χ hm2
    obtain ⟨-, -, ⟨-, -, e, he⟩, -⟩ := period_cone χ hM hm2 hst hPR
    refine fun t => ⟨fun ht h hh => ?_, fun ht h hh => ht h (hLH hh)⟩
    refine e.injective ((he h t).trans ?_)
    obtain ⟨z, hz⟩ : ∃ z, e t = Ray.mk z := ⟨_, (Quotient.out_eq (e t)).symm⟩
    have hz0 : z.1 ≠ 0 := z.2.1
    have h1 : ∀ g ∈ L, g • z.1 = z.1 := fun g hg => by
      have h2 := he g t
      rw [ht g hg, hz, Ray.smul_mk] at h2
      obtain ⟨r, hr, h3⟩ := Ray.eq.1 h2
      exact ray_fixed g hz0 hr h3
    rw [hz, Ray.smul_mk]
    exact congrArg Ray.mk (Subtype.ext ((hE z.1).1 h1 h hh))
end MilnorFibres.ClosedSubgroups
end
#print axioms MilnorFibres.ClosedSubgroups.closed_subgroups
