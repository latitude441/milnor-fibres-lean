/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TwoOfCos

@[expose] public section

/-!
# The flat coordinates at a vertex are those of the components

HAND PROOF. `v_i` is a vertex of the facet `A`, the `P a` are the components of the Coxeter graph without `i`, and `Φ` is the product of the maps of the components. (1) The facet `A' a` of the component `a` is the link of `A` in this component (`FANVM.lnk_star`), and the
labels of the joint list its vertices (`ODDEND.jp_enu`). So by `FANVM.co_iff` the hypothesis on the flat coordinates `w' a` says two things: the point of the component `a` is over the link of `A`, and `w' a l` is the coordinate of this point at the vertex `l`. The
first part for all `a` is the first conclusion, that the point is at the link of `A`. (2) Let `w` be the flat coordinates of `e` at `A`, with `Re w_j > 0` at the vertex `v_i`. By the same criterion `Re w_j` is the value of the piecewise linear function of `v_i` at `e`. As
this is positive, `FANVM.pz_at` applies: the coordinate of the projection of `e` to the component `a` at a vertex `x` of the link is the coordinate of `e` at the image of `x` in `A`. (3) The label `l` of the component goes to the label `l'` of `A`: on the times 0 and 1
the map of the labels is the given one (the two colours are separate cases), and the image vertex is the vertex of `A` with the label `xl l'`, up to a shift that does not change the vertex (`TUBE.vtx_sh`). So `w l' = w' a l`.

FIDELITY. A support file. It states no printed result. The data (the facets, the labels and the maps of the components) are hypotheses of the statement.
-/

namespace HOLM
end HOLM


set_option maxHeartbeats 1000000

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph pm FACETS va)

open FUSSLINK (em pcs pchi Comps)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open ODDPLAN VTX REGKSEAM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- (H2) the labels: `Φ(u)` is at the link of `A`, and the flat coordinates over `Φ(u)` at `A` are those of the components, at each point with `Re w_j > 0` at the vertex `v_i` -/
def UNIT_LAB2 : Prop := Under fun B W _ _ M _ _ cs hM χ m hm2 st hst R Hb i r P hP s' hs κ τ hF hW R' Φ z p q c q' c' x' => ∀ y' f' A' y f A xl j, HUB cs χ st m i P s' κ τ Φ x' y' f' A' y f A xl j →
  ∀ (u : US P) (w' : ∀ a, P a → ℂ), (∀ a, FlatCo (pcs cs (P a)) (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (y' a) (A' a) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) (Φ a ((vcH (pcs cs (P a))).symm (u a))) (w' a)) → (∀ a l, 0 < (w' a l).re) →
    AtL χ hm2 hP hs κ τ A (fp cs Φ u) ∧ ∀ (e : VC cs) (w : B → ℂ), (∀ c, FANVM.pz hM χ hm2 hst hP hs hF hW 1 c ((toVC cs).symm e) = fp cs Φ u c) → FlatCo cs χ st m (Joint χ st m (bs (χ.colour i)) ∅) y (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) xl e w → 0 < (w j).re →
      ∀ a (l : P a) l', xl l' = jp χ (bs (χ.colour i)) ∅ l.1 → w l' = w' a l

theorem unitProof_LAB2 : UNIT_LAB2 := by
  classical
  intro B W _ _ M _ _ cs hM hB χ m hm hm2 st hst R Hb H i r P hP s' hs κ τ hL hC hF hW R' Φ z t p hS hLo ω q c d x Hb' ω' q' c' d' x' C t₀ p₀ D y' f' A' y f A xl j U u w' hw' hpos
  have hm1 : 1 ≤ m := hm.pos
  have hFc : ∀ a, A' a ∈ Fcs (pchi χ (P a)) (s' a) m := fun a => fct_mem _ (hP.irr a) hm1 (hs a) (U.fct' a)
  have hl : ∀ a, (FANVM.lnk χ hm2 hP hs i κ τ 1 a A : Set (Vx (P a))) = A' a := fun a => FANVM.lnk_star χ hm2 hP hs hF hFc U.star.symm a
  have hE : ∀ a, Enu (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) := fun a => ODDEND.jp_enu (hP.irr a) (pchi χ (P a)) hm1 (hs a) _ _
  have hfct : ∀ a, Fct (pchi χ (P a)) (s' a) m (Joint (pchi χ (P a)) (s' a) m (bs (χ.colour i)) ∅) (y' a) (f' a) (FANVM.lnk χ hm2 hP hs i κ τ 1 a A : Set (Vx (P a))) := fun a => by rw [hl a]; exact U.fct' a
  have hco := fun a => (FANVM.co_iff (hP.irr a) (pchi χ (P a)) hm2 (hs a) (hfct a) (hE a) _ (w' a)).1 (by rw [hl a]; exact hw' a)
  refine ⟨fun a => (hco a).1, fun e w he hw hj a l l' hl' => ?_⟩
  obtain ⟨⟨A₁, h1⟩, h2⟩ := (FANVM.co_iff hM χ hm2 hst U.fct U.enu e w).1 hw
  have hv : STARM.vt χ st m xl y j = LINKM.vt χ st m i 1 := by
    show cl χ st m (xl j) (y (xl j)) = cl χ st m (va χ i) (F16.CoxeterSystem.geometricRepresentation cs 1 (TWM.fundW M i))
    rw [U.plc, U.vec, map_one]; rfl
  have hu : 0 < psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i 1) := by
    have h3 := h2 j
    rw [hv] at h3
    have h4 : (w j).re = psiV χ st m ((toVC cs).symm e) (LINKM.vt χ st m i 1) := by
      rw [h3]; unfold PM.QA; simp; rfl
    rwa [h4] at hj
  obtain ⟨-, -, h5⟩ := FANVM.pz_at hM χ hm2 hst hP hs hF hW 1 a hu h1
  set v' := STARM.vt (pchi χ (P a)) (s' a) m (jp (pchi χ (P a)) (bs (χ.colour i)) ∅) (y' a) l with hv'
  have hvm : v' ∈ A' a := ((U.fct' a).vec _).2 ⟨_, (hE a).1 l, rfl⟩
  have hvl : v' ∈ FANVM.lnk χ hm2 hP hs i κ τ 1 a A := by rw [← Finset.mem_coe, hl a]; exact hvm
  have h6 := h5 v' hvl
  rw [he a] at h6
  have hkp : κ a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l) = jp χ (bs (χ.colour i)) ∅ l.1 := by
    cases hc : χ.colour l.1
    · rw [jp_f (χ := pchi χ (P a)) _ (show (pchi χ (P a)).colour l = false from hc), jp_f (χ := χ) _ hc]
      exact hL.b0 a l hc 0 (Nat.zero_le _)
    · rw [jp_t (χ := pchi χ (P a)) _ (show (pchi χ (P a)).colour l = true from hc), jp_t (χ := χ) _ hc]
      obtain ⟨b1, b2⟩ := hL.b1 a l hc
      cases χ.colour i
      · exact b2 0 (Nat.zero_le _)
      · exact b1
  have h7 : ph cs i κ τ 1 a v' = STARM.vt χ st m xl y l' := by
    have h8 : ph cs i κ τ 1 a v' ∈ (A : Set (Vx B)) := by rw [U.star]; exact Or.inr ⟨a, v', hvm, rfl⟩
    obtain ⟨b, hb, h9⟩ := (U.fct.vec _).1 h8
    have h10 : pm cs i κ τ 1 a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l, y' a (jp (pchi χ (P a)) (bs (χ.colour i)) ∅ l)) ∈ cl χ st m b (y b) := by
      rw [← h9]; exact ⟨_, cl_self (hP.irr a) _ (hs a) _ _, rfl⟩
    obtain ⟨n, h11, -⟩ := cl_sl h10
    have h12 : xl l' = shk χ st m n b := by rw [hl', ← hkp]; exact h11
    rw [h9]
    show _ = cl χ st m (xl l') (y (xl l'))
    rw [h12]; exact (TUBE.vtx_sh hM χ hst U.fct hb n).symm
  rw [h2 l', ← h7, ← h6]
  exact ((hco a).2 l).symm

end RSTART
