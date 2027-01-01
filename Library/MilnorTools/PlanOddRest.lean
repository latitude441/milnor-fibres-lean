/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanOddOfOne
public import Library.MilnorTools.PerOfHol
public import Library.MilnorTools.CritChain
public import Library.MilnorTools.LmAddImNe

@[expose] public section

/-!
# The flat covering for `m ≥ 2`

HAND PROOF.
1. `list_bij`. The vertices of a facet in the list of its cluster are different, and there are `n` of them. So the list is a bijection onto the vertices.
2. `cov_flat`. The flat coordinates of a facet are its chart functions (`flat_qt`). So a frame for the chart is a frame for the flat coordinates.
3. `cov_tube`. If all flat coordinates at a facet have positive real part, then the point is in the star of the facet and all first coordinates are positive.
4. `cover_ge_two`. The theorem `unitProof_GLUEM` glues the tubes on the facets to one map `Γ`. By `unitProof_COVERM` this map is a covering and is onto. The clause on the flat coordinates is step 2. On the open star of a facet `Γ` is the tube of the facet, by step 3.
5. `base_odd` is the theorem `unitProof_BASEM`.

FIDELITY STATEMENT. This is a support file. It states no printed result.
-/

namespace HOLM
end HOLM

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.style.longLine false

set_option linter.unusedFintypeInType false

open Topology Filter

namespace ODDJOIN

open F1 F16 FUSSPL VIII11M FLATCHARTS FLATCHARTS.PM CLCHART CLHALF CLFOLDOPP COVERM COVERTUBEM

open HOLM (FlatCo)

open HREALM (IsRealFormm)

open ORTHM (IsFramem)

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the list of the vertices of a facet -/
theorem list_bij {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) (hF : (A : Set Cl) ∈ Fcs χ st m) {x : B → ℤ × B} (hx : Enu χ st m C x) :
    Function.Bijective fun i : B => (⟨cl χ st m (x i) (y (x i)), Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)⟩ : A) := by
  have h2 : Function.Injective fun i : B => (⟨cl χ st m (x i) (y (x i)), Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)⟩ : A) := fun i j h => vert_inj hM χ hst hA hx (congrArg Subtype.val h)
  exact (Fintype.bijective_iff_injective_and_card _).2 ⟨h2, by rw [Fintype.card_coe]; exact (A_card hM χ (le_trans (by norm_num) hm2) hst hA).symm⟩

include hM hst hm2 in
/-- a flat map of level `m` in the flat coordinates of a facet (`FlatCo`) -/
theorem cov_flat {R : Reg cs → Set ((B → ℂ) → ℂ)} {G : Reg cs → Orb cs} (hG : IsFlatm cs χ st m R G) {z e : Reg cs} (hz : G z = oc cs e) {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A0 : Set Cl} {x : B → ℤ × B} (hA : Fct χ st m C y f A0) (hx : Enu χ st m C x)
    (hw : ∃ w, FlatCo cs χ st m C y A0 x z.1 w) :
    ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun u => g u i) ∈ R e) ∧ ∀ᶠ q : Reg cs × Reg cs in 𝓝 (z, e), G q.1 = oc cs q.2 → ∀ w, FlatCo cs χ st m C y A0 x q.1.1 w → w = g (vc cs q.2.1) := by
  classical
  obtain ⟨w₀, hw₀⟩ := hw
  obtain ⟨A, rfl⟩ : ∃ A : Finset Cl, (A : Set Cl) = A0 := ⟨(A_fin hM χ hst hA).toFinset, by simp⟩
  obtain ⟨A', h1, -⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx hw₀
  have hv := list_bij hM χ hm2 hst hA h1.1.1 hx
  obtain ⟨g, g0, gR, g3⟩ := hG.flat z e hz A A' h1.1 ((tau_iff hM χ hm2 hst h1.1 _).2 h1) (Equiv.ofBijective _ hv)
  refine ⟨g, g0, gR, ?_⟩
  filter_upwards [g3] with p a1 a2 w hw
  obtain ⟨A₂, b1, b2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx hw
  funext i
  have hvi : cl χ st m (x i) (y (x i)) ∈ A := Finset.mem_coe.1 ((hA.vec _).2 ⟨x i, hx.1 i, rfl⟩)
  rw [b2 i, ← a1 a2 i, Qz_eq hM χ hm2 hst]
  have b3 : QU χ st m A ((toVC cs).symm p.1.1) (cl χ st m (x i) (y (x i))) = _ := QT_eq hM χ hm2 hst A ((toVC cs).symm p.1.1) ⟨cl χ st m (x i) (y (x i)), hvi⟩
  refine b3.trans ?_
  have b4 := psi_re' (P := MP hM χ hm2 hst) (z := (toVC cs).symm p.1.1) h1.1 b1.2.1 hvi
  show ((psiV χ st m ((toVC cs).symm p.1.1) (cl χ st m (x i) (y (x i))) : ℝ) : ℂ) + _ = _
  rw [show psiV χ st m ((toVC cs).symm p.1.1) (cl χ st m (x i) (y (x i))) = _ from b4]; rfl

include hM hst hm2 in
theorem cov_tube {C : Set (ℤ × B)} {y : ℤ × B → (B →₀ ℝ)} {f : ℤ → W} {A : Finset Cl} {x : B → ℤ × B} (hA : Fct χ st m C y f (A : Set Cl)) (hx : Enu χ st m C x) {z : VC cs} {w : B → ℂ} (h : FlatCo cs χ st m C y (A : Set Cl) x z w) (hw : ∀ i, 0 < (w i).re) :
    (A : Set Cl) ∈ Fcs χ st m ∧ (toVC cs).symm z ∈ Stc χ st m A ∧ (∀ a ∈ A, 0 < psiV χ st m ((toVC cs).symm z) a) ∧ ∀ i, w i = QU χ st m A ((toVC cs).symm z) (cl χ st m (x i) (y (x i))) := by
  classical
  obtain ⟨A', h1, h2⟩ := HOLREGM.flat_qt hM χ hm2 hst hA hx h
  refine ⟨h1.1.1, ⟨A', h1.1, (tau_iff hM χ hm2 hst h1.1 _).2 h1⟩, fun a ha => ?_, h2⟩
  obtain ⟨i, hi⟩ := (list_bij hM χ hm2 hst hA h1.1.1 hx).2 ⟨a, ha⟩
  have hi : cl χ st m (x i) (y (x i)) = a := congrArg Subtype.val hi
  have h3 := hw i
  rw [h2 i, hi] at h3
  have h4 : (QU χ st m A ((toVC cs).symm z) a).re = psiV χ st m ((toVC cs).symm z) a := QT_re hM χ hm2 hst A _ ⟨a, ha⟩
  rwa [h4] at h3

end Prf

end ODDJOIN

namespace ODDPLAN

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M (IsCl Fcs Fct Enu cl rv)

theorem base_odd : UNIT_BASE Odd := BASEM.unitProof_BASEM

/-- **COVER for `m ≥ 2`** -/
theorem cover_ge_two : UNIT_COVER fun m => 2 ≤ m := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm2 st hst R hR T hT hI
  have hT' : TUBE.FamF χ st m (TUBE.RotM cs χ m) (fun Φ => GLUEM.IsTubem cs χ m R Φ (GLUEM.RH B)) (Fcs χ st m) T := ⟨fun A hA v h1 h2 => by
    obtain ⟨Φ, a1, a2⟩ := hT.tube A hA v h1 h2
    exact ⟨Φ, a1.2, a2⟩, hT.fit⟩
  obtain ⟨Γ, hV, -, -, -, -, -, -, -, hF⟩ := GLUEM.unitProof_GLUEM cs hM hB χ m hm2 st hst R T hR hT' hI
  have hG : COVERM.IsFlatm cs χ st m R fun e : Reg cs => Γ ((toVC cs).symm e.1) := ⟨hF.cont, hF.winv, hF.flat⟩
  obtain ⟨⟨c1, c2⟩, -⟩ := COVERM.unitProof_COVERM B W M cs hM hB χ m hm2 st hst R hR _ hG
  refine ⟨fun e : Reg cs => Γ ((toVC cs).symm e.1), c1, c2, hF.winv, fun z e hz C y f A x hA hx hw => ODDJOIN.cov_flat hM χ hm2 hst hG hz hA hx hw, ?_⟩
  intro C y f A0 x hA hx z w hw hpos q hq
  obtain ⟨A, rfl⟩ : ∃ A : Finset (TUBE.Vx B), (A : Set (TUBE.Vx B)) = A0 := ⟨(FLATCHARTS.A_fin hM χ hst hA).toFinset, by simp⟩
  obtain ⟨h1, h2, h3, h4⟩ := ODDJOIN.cov_tube hM χ hm2 hst hA hx hw hpos
  have h5 := hV A _ h2 h3
  obtain ⟨Φ, -, h6⟩ := hT.tube (A : Set (TUBE.Vx B)) h1 (fun i => cl χ st m (x i) (y (x i))) (VIII11M.vert_inj hM χ hst hA hx) (VIII11M.vert_rng hM χ hst hA hx).symm
  have h7 : ∀ a ∈ (A : Set (TUBE.Vx B)), 0 < (q a).re := fun a ha => by
    obtain ⟨i, rfl⟩ : a ∈ Set.range fun i => cl χ st m (x i) (y (x i)) := by rw [← VIII11M.vert_rng hM χ hst hA hx]; exact ha
    show 0 < (q (cl χ st m (x i) (y (x i)))).re
    rw [hq i]; exact hpos i
  have h8 : ∀ a ∈ (A : Set (TUBE.Vx B)), 0 < (FLATCHARTS.QU χ st m A ((toVC cs).symm z.1) a).re := fun a ha => by
    obtain ⟨i, rfl⟩ : a ∈ Set.range fun i => cl χ st m (x i) (y (x i)) := by rw [← VIII11M.vert_rng hM χ hst hA hx]; exact ha
    show 0 < (FLATCHARTS.QU χ st m A ((toVC cs).symm z.1) (cl χ st m (x i) (y (x i)))).re
    rw [← h4 i]; exact hpos i
  show Γ ((toVC cs).symm z.1) = _
  rw [h5, h6 _ h8, h6 _ h7]
  congr 1
  funext i
  show FLATCHARTS.QU χ st m A ((toVC cs).symm z.1) (cl χ st m (x i) (y (x i))) = q (cl χ st m (x i) (y (x i)))
  rw [← h4 i, hq i]

end ODDPLAN
