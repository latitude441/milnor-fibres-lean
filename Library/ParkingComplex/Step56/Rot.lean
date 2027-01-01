/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step56.Base

@[expose] public section

/-!
# The rotation of the parking complex is an automorphism and commutes with the group

HAND PROOF. An automorphism of a complex is a bijection of the vertices that keeps faces and non-faces. Compositions and powers of automorphisms are
automorphisms, and a map that agrees on the vertices with an automorphism is one. On the vertices the rotation `R` is `S ∘ (SR)`, because `S` is an
involution there; `S` and `SR` are automorphisms, so `R` and its powers are (`rx_isSimpAut`, `iterate_rx_isSimpAut`). `R` changes the root of a vertex
by a rule that depends only on the root, and its point by a sign that depends only on the root. A group element does not change the root and acts
linearly on the point. So `R` commutes with the group, and by induction its powers do.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F56

namespace Rot

open F1 F16 F18 F39

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem isSimpAut_congr {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T₁ T₂ : V → V)
    (h : ∀ v ∈ verts X, T₁ v = T₂ v) (hT : IsSimpAut X T₁) : IsSimpAut X T₂ := by
  refine ⟨hT.1.congr (fun v hv => h v (Finset.mem_coe.1 hv)), fun s hs => ?_⟩
  rw [hT.2 s hs, Finset.image_congr (fun v hv => h v (hs (Finset.mem_coe.1 hv)))]

theorem isSimpAut_comp {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T₁ T₂ : V → V)
    (h₁ : IsSimpAut X T₁) (h₂ : IsSimpAut X T₂) : IsSimpAut X (T₁ ∘ T₂) := by
  refine ⟨h₁.1.comp h₂.1, fun s hs => ?_⟩
  have hs' : s.image T₂ ⊆ verts X := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_coe.1 (h₂.1.mapsTo (Finset.mem_coe.2 (hs hv)))
  rw [h₂.2 s hs, h₁.2 _ hs', Finset.image_image]

theorem isSimpAut_iterate {V : Type*} [LinearOrder V] (X : Finset (Finset V)) (T : V → V)
    (hT : IsSimpAut X T) (n : ℕ) : IsSimpAut X (T^[n]) := by
  induction n with
  | zero =>
    refine ⟨Set.bijOn_id _, fun s _ => ?_⟩
    show s ∈ X ↔ s.image id ∈ X
    rw [Finset.image_id]
  | succ n ih =>
    rw [Function.iterate_succ]
    exact isSimpAut_comp X _ _ ih hT

/-- `R` is a simplicial automorphism of CPF (on vertices `R = S ∘ SR`, both in `JVTGT`). -/
theorem rx_isSimpAut (Q : CoxFactor) : IsSimpAut (cpf Q.cs Q.chi) (Rx Q.chi) := by
  refine isSimpAut_congr _ (Sx Q.chi ∘ SRx Q.chi) _ (fun v hv => ?_)
    (isSimpAut_comp _ _ _ (Base.fx_isSimpAut Q Refl.S) (Base.fx_isSimpAut Q Refl.SR))
  exact Base.fx_fx Q Refl.S (Base.rx_mem_verts Q hv)

theorem iterate_rx_isSimpAut (Q : CoxFactor) (n : ℕ) : IsSimpAut (cpf Q.cs Q.chi) ((Rx Q.chi)^[n]) :=
  isSimpAut_iterate _ _ (rx_isSimpAut Q) n

theorem rx_act (Q : CoxFactor) (u : Q.G) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    Rx Q.chi (act Q.cs u v) = act Q.cs u (Rx Q.chi v) := by
  classical
  rw [(F44.rx_eq Q.cs Q.chi (Base.levelsL1_44 Q) _ (Base.act_mem_verts Q u hv)).1,
    (F44.rx_eq Q.cs Q.chi (Base.levelsL1_44 Q) v hv).1]
  have hr : (act Q.cs u v).root = v.root := rfl
  have hp : (act Q.cs u v).pt = F16.CoxeterSystem.geometricRepresentation Q.cs u v.pt := rfl
  rw [hr, hp]
  split_ifs
  · show (⟨_, _⟩ : CPFVtx Q.B) = ⟨_, _⟩
    rw [map_neg]
  · rfl

theorem iterate_rx_act (Q : CoxFactor) (u : Q.G) (n : ℕ) {v : CPFVtx Q.B} (hv : v ∈ verts (cpf Q.cs Q.chi)) :
    (Rx Q.chi)^[n] (act Q.cs u v) = act Q.cs u ((Rx Q.chi)^[n] v) := by
  induction n generalizing v with
  | zero => simp only [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rx_act Q u hv]
    exact ih (Base.rx_mem_verts Q hv)

end Rot

end F56
