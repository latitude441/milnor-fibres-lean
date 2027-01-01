/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step18.Main
public import Library.ParkingComplex.Step18.MainOpt
public import Library.ParkingComplex.Step20.Main
public import Library.ParkingComplex.Step9.Main
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step47.Main
public import Library.ParkingComplex.Step47.MainOpt

@[expose] public section

/-!
# Automorphisms of the parking complex

HAND PROOF. A vertex of the parking complex is a pair (root, point). Three kinds of maps act on it: the group elements, which move the point; the
diagram automorphisms that keep the colours, which permute the coordinates; and the rotation and the two reflections. The file collects their rules:
products of group elements and of diagram automorphisms act as products; all the maps send vertices to vertices; the reflections are involutions; a
diagram automorphism commutes with the rotation and with the reflections. These rules are from earlier files or follow from the definitions. An
automorphism of a complex is a bijection of the vertices that keeps faces and non-faces; compositions are automorphisms, and only the values on the
vertices matter (`isSimpAut_comp`, `isSimpAut_congr`). So each group element is an automorphism, with the inverse element as inverse; the rotation is
the product of the two reflections, so it and its powers are automorphisms.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F52

namespace Shared

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Exports

theorem act_root {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) :
    (act cs u v).root = v.root := rfl

theorem act_mul {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u u' : W) (v : CPFVtx B) :
    act cs (u * u') v = act cs u (act cs u' v) := by
  change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs (u * u') v.pt) =
    CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs u
      (F16.CoxeterSystem.geometricRepresentation cs u' v.pt))
  rw [map_mul, Module.End.mul_apply]

theorem act_one {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (v : CPFVtx B) :
    act cs 1 v = v := by
  change CPFVtx.mk v.root (F16.CoxeterSystem.geometricRepresentation cs 1 v.pt) = v
  rw [map_one, Module.End.one_apply]

theorem act_pt {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (u : W) (v : CPFVtx B) :
    (act cs u v).pt = F16.CoxeterSystem.geometricRepresentation cs u v.pt := rfl

theorem dact_root {B : Type} (δ : Equiv.Perm B) (v : CPFVtx B) :
    (dact δ v).root = Finsupp.mapDomain δ v.root := rfl

theorem dact_mul {B : Type} (δ δ' : Equiv.Perm B) (v : CPFVtx B) :
    dact (δ * δ') v = dact δ (dact δ' v) := by
  show CPFVtx.mk (Finsupp.mapDomain (⇑δ ∘ ⇑δ') v.root) (Finsupp.mapDomain (⇑δ ∘ ⇑δ') v.pt) =
    CPFVtx.mk (Finsupp.mapDomain δ (Finsupp.mapDomain δ' v.root)) (Finsupp.mapDomain δ (Finsupp.mapDomain δ' v.pt))
  rw [Finsupp.mapDomain_comp, Finsupp.mapDomain_comp]

theorem dact_one {B : Type} (v : CPFVtx B) : dact (1 : Equiv.Perm B) v = v := by
  show CPFVtx.mk (Finsupp.mapDomain id v.root) (Finsupp.mapDomain id v.pt) = v
  rw [Finsupp.mapDomain_id, Finsupp.mapDomain_id]

theorem l1_44 (Q : CoxFactor) : F44.LevelsL1 Q.chi := F44.levels_L1 Q

theorem l1_47 (Q : CoxFactor) : F47.LevelsL1 Q.chi := F44.levels_L1 Q

theorem rx_root (Q : CoxFactor) (v : CPFVtx Q.B) : (Rx Q.chi v).root = Rphi Q.chi v.root :=
  (F16.root_Rx_Sx Q.chi v).1

theorem sx_root (Q : CoxFactor) (v : CPFVtx Q.B) : (Sx Q.chi v).root = Sphi Q.chi v.root :=
  (F16.root_Rx_Sx Q.chi v).2.1

theorem act_mem_verts (Q : CoxFactor) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    act Q.cs u v ∈ verts (cpf Q.cs Q.chi) :=
  F44.Vert.act_mem_verts Q.cs Q.chi u hv

theorem rx_mem_verts (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi v ∈ verts (cpf Q.cs Q.chi) :=
  F47.OptApi.rx_mem_verts Q.cs Q.chi hv

theorem dact_mem_verts (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D v ∈ verts (cpf Q.cs Q.chi) :=
  (F47.diag_cpf Q.cs Q.chi D hD.1 hD.2).2.1.1.mapsTo hv

theorem fx_fx (Q : CoxFactor) (F : F16.Refl) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Fx Q.chi F (Fx Q.chi F v) = v :=
  (F44.jvtgt Q F).2.2 v hv

theorem sx_sx (Q : CoxFactor) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) : Sx Q.chi (Sx Q.chi v) = v :=
  fx_fx Q F16.Refl.S hv

theorem dact_rx (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (Rx Q.chi v) = Rx Q.chi (dact D v) :=
  (F47.diag_rx_sx Q.cs Q.chi D hD.1 hD.2).2 (l1_47 Q) v hv

theorem dact_sx (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (Sx Q.chi v) = Sx Q.chi (dact D v) :=
  (F47.diag_rx_sx Q.cs Q.chi D hD.1 hD.2).1 v hv

theorem dact_fxo (Q : CoxFactor) {D : Equiv.Perm Q.B} (hD : IsColDiag Q D) (F : Option F16.Refl) {v : CPFVtx Q.B}
    (hv : v ∈ verts (cpf Q.cs Q.chi)) : dact D (FxO Q F v) = FxO Q F (dact D v) := by
  cases F with
  | none => rfl
  | some F =>
    cases F with
    | S => exact dact_sx Q hD hv
    | SR =>
      show dact D (Sx Q.chi (Rx Q.chi v)) = Sx Q.chi (Rx Q.chi (dact D v))
      rw [dact_sx Q hD (rx_mem_verts Q hv), dact_rx Q hD hv]

theorem isSimpAut_comp {V : Type*} [LinearOrder V] (X : Finset (Finset V)) {T T' : V → V} (hT : IsSimpAut X T)
    (hT' : IsSimpAut X T') : IsSimpAut X (T ∘ T') := by
  refine ⟨hT.1.comp hT'.1, fun s hs => ?_⟩
  have hs' : s.image T' ⊆ verts X := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hT'.1.mapsTo (hs hy)
  rw [hT'.2 s hs, hT.2 _ hs', Finset.image_image]

theorem isSimpAut_congr {V : Type*} [LinearOrder V] (X : Finset (Finset V)) {T T' : V → V} (hT : IsSimpAut X T)
    (h : ∀ v ∈ verts X, T' v = T v) : IsSimpAut X T' := by
  refine ⟨hT.1.congr (fun v hv => (h v hv).symm), fun s hs => ?_⟩
  have himg : s.image T' = s.image T := Finset.image_congr (fun v hv => h v (hs hv))
  rw [himg]
  exact hT.2 s hs

theorem act_isSimpAut (Q : CoxFactor) (u : Q.G) : IsSimpAut (cpf Q.cs Q.chi) (act Q.cs u) := by
  have hinv : ∀ v, act Q.cs u⁻¹ (act Q.cs u v) = v := fun v => by
    rw [← act_mul, inv_mul_cancel, act_one]
  have hinv' : ∀ v, act Q.cs u (act Q.cs u⁻¹ v) = v := fun v => by
    rw [← act_mul, mul_inv_cancel, act_one]
  refine ⟨⟨fun v hv => act_mem_verts Q u hv, fun v _ w _ hvw => ?_,
    fun v hv => ⟨act Q.cs u⁻¹ v, act_mem_verts Q u⁻¹ hv, hinv' v⟩⟩,
    fun s _ => ⟨fun h => F16.act_mem_cpf Q.cs Q.chi s h u, fun h => ?_⟩⟩
  · rw [← hinv v, hvw, hinv w]
  · have h2 := F16.act_mem_cpf Q.cs Q.chi _ h u⁻¹
    have h3 : (s.image (act Q.cs u)).image (act Q.cs u⁻¹) = s := by
      rw [Finset.image_image]
      exact (Finset.image_congr (f := act Q.cs u⁻¹ ∘ act Q.cs u) (g := id) (fun v _ => hinv v)).trans
        Finset.image_id
    rwa [h3] at h2

theorem fx_isSimpAut (Q : CoxFactor) (F : F16.Refl) : IsSimpAut (cpf Q.cs Q.chi) (Fx Q.chi F) :=
  (F44.jvtgt Q F).1

theorem rx_isSimpAut (Q : CoxFactor) : IsSimpAut (cpf Q.cs Q.chi) (Rx Q.chi) :=
  isSimpAut_congr _ (isSimpAut_comp _ (fx_isSimpAut Q F16.Refl.S) (fx_isSimpAut Q F16.Refl.SR))
    (fun v hv => (sx_sx Q (rx_mem_verts Q hv)).symm)

theorem rx_iter_isSimpAut (Q : CoxFactor) (k : ℕ) : IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[k]) := by
  induction k with
  | zero =>
    show IsSimpAut (cpf Q.cs Q.chi) id
    exact ⟨Set.bijOn_id _, fun s _ => by rw [Finset.image_id]⟩
  | succ k ih =>
    rw [Function.iterate_succ']
    exact isSimpAut_comp _ (rx_isSimpAut Q) ih

end Exports

end Shared

end F52
