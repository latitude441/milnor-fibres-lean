/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.StELe
public import Library.MilnorTools.RealConj
public import Library.MilnorTools.DlSmulSelf

@[expose] public section

/-!
# Two consequences of Springer's theorem and the fixed spaces of `E₈`

HAND PROOF. `springerMax`: let `V(w', z)` have the largest dimension of all eigenspaces for `z`. Then no `V(u, z)` contains it properly, so it is maximal for the inclusion. By `SPRINGCONJ.unitProof_SPRINGCONJ` each `V(w, z)` lies in a conjugate of a maximal one.
`springerEigen`: let `r`, a primitive `d`-th root of 1, be an eigenvalue of `w` on `V_ℂ`. In the coordinates of the simple roots this is an eigenvalue of the matrix of `w`, and `L101PL.eig_le` says that the order of such an eigenvalue is at most the Coxeter number.
`unitProof_E8CSPHFREE` puts these two statements into the results for `W(E₈)` that need them: the spheres of invariant faces and the ideal of the traces at the fixed spaces that are not real; the elements `w` with `w² = -1` are one conjugacy class (`conj4` gives the equality on `V`, and the geometric representation is faithful); the fixed spaces of dimension 4 that are not real are one orbit, and those of dimension 3 also (`orbit4`, `orbit3`, `faces3`); and the last clause for `E₈`, which keeps three named hypotheses (`odde8_sph`).

FIDELITY. This is a support file. It states no printed result of the paper. `SpringerMax` and `SpringerEigen` are proved here, not assumed. The clause `ODDE8` is an implication: its three hypotheses are in its statement.
-/

section

set_option autoImplicit false

namespace E8SphFree

open Fr1Eich Fr1Eich.Sp E8Sph

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL HXR3EVENAux Fr1G3

open N3Cor N3REC N3RATL N3CANC N3LAT

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

/-- the elements of `W(E₈)` with square `-1` are conjugate -/
def CONJ4 : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (_ : Bicolouring cs) (u w : W),
  (∀ y, F16.CoxeterSystem.geometricRepresentation cs u (F16.CoxeterSystem.geometricRepresentation cs u y) = -y) →
  (∀ y, F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w y) = -y) → ∃ g : W, u = g * w * g⁻¹

/-- the fixed spaces of dimension 4 that are not real are one orbit of `W` -/
def ORBIT4 : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ) (H : Subgroup (GD χ m)), ¬ L101EIG.IsRealSp (FS H) → ds H = 4 →
  ∀ w : W, (∀ y, F16.CoxeterSystem.geometricRepresentation cs w (F16.CoxeterSystem.geometricRepresentation cs w y) = -y) →
    ∃ g : W, FS H = (Vz cs w Complex.I).map (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs g))

def ORBIT3 : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m → ∀ H : Subgroup (GD χ m), Cl H →
  ¬ L101EIG.IsRealSp (FS H) → ds H = 3 → ∃ g : W, FS H = Fr1X.E8.E3.map (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs g))

def FACES3 : Prop := ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W) (χ : Bicolouring cs) (m : ℕ), 3 ≤ m → Odd m → ∀ H : Subgroup (GD χ m), Cl H →
  ¬ L101EIG.IsRealSp (FS H) → ds H = 3 → ∃ g : W, ∀ τ ∈ cpfL cs χ m, τ.image (rotT χ m (0, g⁻¹)) ∈ cpfL cs χ m ∧
    (Inv (rotT χ m '' Hp H) τ ↔ Inv (rotT χ m '' Fr1X.E8.HE cs m) (τ.image (rotT χ m (0, g⁻¹))))

/-- the equivalence for `E₈` and odd `m ≥ 3` from three named inputs -/
def ODDE8 : Prop := JacobinskiSFC.{0} → ODDPLANES → NORMTWO → ODDEQ CoxeterMatrix.E₈

def UNIT_E8CSPHFREE : Prop := SpringerMax ∧ SpringerEigen ∧ SPHERES ∧ E8COMPLEX ∧ CONJ4 ∧ ORBIT4 ∧ ORBIT3 ∧ FACES3 ∧ ODDE8

theorem springerMax : SpringerMax := by
  intro B W _ _ _ _ M cs _ z w w' h
  have := Fintype.ofFinite W
  have hmax : SPRINGCONJ.MaxC cs z w' := fun u hlt => absurd (Submodule.finrank_lt_finrank_of_lt hlt) (not_lt.2 (h u))
  obtain ⟨p, hp⟩ := SPRINGCONJ.unitProof_SPRINGCONJ.2.2.1 B W M cs z w' w hmax
  rw [SPRINGCONJ.es_map] at hp
  exact ⟨p, hp⟩

theorem springerEigen : SpringerEigen := by
  intro B W _ _ _ _ M cs hI χ w x r d _ hx hr h
  have := Fintype.ofFinite W
  have h1 : (L101MS.rhoC cs w).mulVec (FUSSFACES.eV B x) = r • FUSSFACES.eV B x := by
    have h0 := FUSSFACES.eV_act cs w x
    rw [h, map_smul] at h0
    rw [L101MS.rhoC_apply]; convert h0.symm
  have h2 := (L101PL.eig_le hI χ (fun h0 => hx ((FUSSFACES.eV B).map_eq_zero_iff.1 h0)) h1).2
  rwa [← hr.eq_orderOf] at h2

theorem unitProof_E8CSPHFREE : UNIT_E8CSPHFREE := by
  refine ⟨springerMax, springerEigen, unitProof_E8CSPH.2.1 springerMax, unitProof_E8CSPH.2.2 springerMax, ?_, ?_, ?_, ?_, ?_⟩
  · intro W _ _ cs χ u w hu hw
    obtain ⟨g, hg⟩ := conj4 springerMax χ hu hw
    exact ⟨g, F16.Glue.geometricRepresentation_injective cs (LinearMap.ext hg)⟩
  · intro W _ _ cs χ m H hr hk w hw
    exact orbit4 springerMax hr hk hw
  · intro W _ _ cs χ m hm ho H hc hr hk
    exact orbit3 springerMax ho hm hc hr hk
  · intro W _ _ cs χ m hm ho H hc hr hk
    exact faces3 springerMax ho hm hc hr hk
  · intro hJ hP hN
    exact odde8_sph hJ springerEigen hP hN springerMax

end E8SphFree

end
