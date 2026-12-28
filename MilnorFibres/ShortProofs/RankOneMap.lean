/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.PeriodExistence
import Library.MilnorTools.RhoSimple

/-!
# After Proposition 6.6: for `n = 1` the map of (iii) is a bijection of finite sets

PRINTED TEXT (Section 6, after Proposition 6.6): "If $m$ is even and $P$ is the form of Theorem 6.2, then the map in (iii) is a homeomorphism onto $Z$ followed by the inclusion, so by Theorem 6.2 it is a $W\times\mathrm{Dih}$-homotopy equivalence. For $n=1$ it is a bijection of finite sets."

HAND PROOF. A face of the complex has at most `n` vertices, so for `n = 1` each face is a vertex or empty, and the realization is the finite set of the vertices. A form of degree `D ≥ 1` in one variable is `c z^D`, and `c z^D = 1` has finitely many solutions. Finite subsets of a Hausdorff space are discrete, so a homotopy between maps of these spaces is constant. The map is a homotopy equivalence (Proposition 6.6), so it has an inverse map.

FIDELITY. `n = 1` is `[Subsingleton B]` (`B` is the set of the simple reflections, not empty since `M` is irreducible). `R (Kx χ m)` is the realization of the complex `Δ` with its topology and `hP.Lev` is `{P = 1}` for a good form `P` of degree `mh + 2`, in the terms of the Lean form of Proposition 6.6 (`MilnorFibres.PeriodExistence.conj_exists`).
`rank_one`: both spaces are finite, and each continuous map `f` between them that has a homotopy inverse is bijective. `rank_one_map`: for a form `P` as in 6.6 (good, positive on the period cone, real), the equivariant map of 6.6 exists and is a bijection of finite sets. The clause on even `m` is not in this module (it is `even_exists`). `m ≥ 2`. No cited theorem.

Reader verdicts:
- `MilnorFibres.RankOneMap.rank_one_map`: SAME, Section 6, the text after Proposition 6.6, n = 1: For n = 1, m >= 2 and P real with Re P > 0 on the period cone there is a W x Dih-map |Delta| -> {P=1} that is a bijection of finite sets.
- `MilnorFibres.RankOneMap.rank_one`: STRONGER, Section 6, the text after Proposition 6.6, n = 1: Both spaces are finite and every homotopy equivalence between them is bijective, for m >= 1 and each good form.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.RankOneMap
open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL
open MILROT N3REC HXP3T95HT PLDIH
open MvPolynomial (eval pderiv)
open Topology Function
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a map of finite Hausdorff spaces with a homotopy inverse is bijective -/
theorem bij_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [Finite X] [Finite Y] (f : C(X, Y)) (f' : C(Y, X))
    (H : C(unitInterval × X, X)) (h0 : ∀ t, H (0, t) = f' (f t)) (h1 : ∀ t, H (1, t) = t)
    (H' : C(unitInterval × Y, Y)) (h0' : ∀ t, H' (0, t) = f (f' t)) (h1' : ∀ t, H' (1, t) = t) : Bijective f := by
  haveI : DiscreteTopology X := Finite.instDiscreteTopology
  haveI : DiscreteTopology Y := Finite.instDiscreteTopology
  have e1 : ∀ t, f' (f t) = t := fun t => by
    rw [← h0, ← h1 t, h1 t]
    exact PreconnectedSpace.constant inferInstance (f := fun u : unitInterval => H (u, t)) (H.continuous.comp (by fun_prop)) |>.trans (h1 t)
  have e2 : ∀ t, f (f' t) = t := fun t => by
    rw [← h0', ← h1' t, h1' t]
    exact PreconnectedSpace.constant inferInstance (f := fun u : unitInterval => H' (u, t)) (H'.continuous.comp (by fun_prop)) |>.trans (h1' t)
  exact ⟨LeftInverse.injective e1, RightInverse.surjective e2⟩

variable [Subsingleton B]

/-- the realization is finite -/
theorem real_finite (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) : Finite (HXP3T95HT.R (MILROT.Kx χ m)) := by
  classical
  refine Finite.of_injective (β := Set (MILROT.VT χ m)) (fun t => {a | t.1 a ≠ 0}) fun t t' h => ?_
  have key : ∀ t : HXP3T95HT.R (MILROT.Kx χ m), ∃ v, ∀ a, t.1 a = if a = v then 1 else 0 := fun t => by
    obtain ⟨h0, s, hs, hz, h1⟩ := t.2
    have h2 : s.card ≤ 1 := by
      have h3 := VIII11M.face_card hM χ hm (MILROT.mem_Kx.1 hs)
      rw [Finset.card_image_of_injective _ MILROT.vv_inj] at h3
      exact h3.trans (Fintype.card_le_one_iff_subsingleton.2 inferInstance)
    have h4 : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at h1
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h2 h4.card_pos)
    refine ⟨v, fun a => ?_⟩
    split_ifs with ha
    · rw [ha]; simpa using h1
    · exact hz a (by simpa using ha)
  obtain ⟨v, hv⟩ := key t
  obtain ⟨v', hv'⟩ := key t'
  have h1 : t'.1 v ≠ 0 := (Set.ext_iff.1 h v).1 (show t.1 v ≠ 0 by simp [hv])
  have h2 : v = v' := by by_contra h3; exact h1 (by rw [hv', if_neg h3])
  exact Subtype.ext (funext fun a => by rw [hv, hv', h2])

/-- the level set is finite -/
theorem level_finite [Nonempty B] {D : ℕ} (hD : 1 ≤ D) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) : Finite hP.Lev := by
  obtain ⟨i⟩ := ‹Nonempty B›
  have h1 : ∀ z : B → ℂ, eval z P = z i ^ D * eval (fun _ => 1) P := fun z => by
    have e : z = z i • fun _ => (1 : ℂ) := funext fun j => by rw [Subsingleton.elim j i]; simp
    conv_lhs => rw [e]
    exact MILROT.ev_smul hP.hom _ _
  set c := eval (fun _ => 1) P
  have h2 : {w : ℂ | w ^ D * c = 1}.Finite := by
    by_cases hc : c = 0
    · simp [hc]
    · refine ((Polynomial.nthRoots D c⁻¹).toFinset.finite_toSet).subset fun w hw => ?_
      have hw' : w ^ D * c = 1 := hw
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots (by omega)).2 (eq_inv_of_mul_eq_one_left hw')
  haveI := h2.to_subtype
  refine Finite.of_injective (β := {w : ℂ | w ^ D * c = 1}) (fun z => ⟨z.1 i, by rw [Set.mem_setOf_eq, ← h1]; exact z.2⟩) fun z z' h => ?_
  exact Subtype.ext (funext fun j => by rw [Subsingleton.elim j i]; exact congrArg Subtype.val h)

/-- **for `n = 1` the realization and the level set are finite, and each homotopy equivalence between them is a bijection** -/
theorem rank_one (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) [Nonempty B] {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs (m * χ.order + 2) P) :
    Finite (HXP3T95HT.R (MILROT.Kx χ m)) ∧ Finite hP.Lev ∧
    ∀ (f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev)) (f' : C(hP.Lev, HXP3T95HT.R (MILROT.Kx χ m))),
      (∃ H : C(unitInterval × HXP3T95HT.R (MILROT.Kx χ m), HXP3T95HT.R (MILROT.Kx χ m)), (∀ t, H (0, t) = f' (f t)) ∧ ∀ t, H (1, t) = t) →
      (∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = f (f' x)) ∧ ∀ x, H (1, x) = x) → Bijective f := by
  haveI := real_finite hM χ hm
  haveI := level_finite (by omega) hP
  refine ⟨inferInstance, inferInstance, fun f f' => ?_⟩
  rintro ⟨H, h0, h1⟩ ⟨H', h0', h1'⟩
  exact bij_of_homotopy f f' H h0 h1 H' h0' h1'

/-- **for `n = 1` the map of Proposition 6.6 is a bijection of finite sets** -/
theorem rank_one_map (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) [Nonempty B] {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) : ∃ Φ' : VC cs ≃ₜ VC cs, EXTENDM.IsHolForm cs χ st m Φ' ∧ ∀
    (AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ)), IsCj cs (m * χ.order + 2) AC →
    ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : IsDih χ m s a),
        letI := a; haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
        Finite (HXP3T95HT.R (MILROT.Kx χ m)) ∧ Finite hP.Lev ∧
        ∃ f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev), (∀ (g : DG cs (m * χ.order + 2)) t, (f (g • t)).1 = AC.smul g (f t).1) ∧ Bijective f := by
  obtain ⟨Φ', hH, h1⟩ := MilnorFibres.PeriodExistence.conj_exists hM χ hm2 hst
  refine ⟨Φ', hH, fun AC hAC P hP hr hp s a h => ?_⟩
  obtain ⟨f, hf, f', -, ⟨H, h2, h3, -⟩, H', h4, h5, -⟩ := (h1 AC hAC).2.2 P hP hr hp s a h
  obtain ⟨k1, k2, k3⟩ := rank_one hM χ (by omega) hP
  exact ⟨k1, k2, f, hf, k3 f f' ⟨H, h2, h3⟩ ⟨H', h4, h5⟩⟩
end MilnorFibres.RankOneMap
end
#print axioms MilnorFibres.RankOneMap.rank_one
#print axioms MilnorFibres.RankOneMap.rank_one_map
