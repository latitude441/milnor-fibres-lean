/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Bridge
public import Library.ParkingComplex.Step77.FaceGlue
public import Library.ParkingComplex.Step77.Ext
public import Library.ParkingComplex.Step77.Face
public import Library.ParkingComplex.Tool19.Main
public import Library.ParkingComplex.Tool38.Main
public import Library.ParkingComplex.Tool51.Main
public import Library.ParkingComplex.Step69.TV
public import Library.ParkingComplex.Step69.TwoBranch

@[expose] public section

/-!
# The trace on a component with a branch root of the other colour

HAND PROOF. Suppose that all branch nodes of the Coxeter graph have the second colour, and let the frame belong to the first colour. The theorem
`opp_frames` says that the trace of `t` on a component `C` with a branch root is at most `0`. (1) A canonical simple root with three neighbours gives
a node `c_0` of the graph with three neighbours, by the conjugation of the canonical simple roots to simple roots (`branch_node`); so all labels of
edges are `3`, and `c_0` has exactly three neighbours. (2) The colour of `c_0` is not the colour of `t`. (3) If the part of `t` outside `C` moves a
canonical simple root or fixes all of them, the trace is expressed by the numbers of canonical roots of the two kinds. The earlier theorem
`opp_tripod_trace` gives the bound; its inputs are the facts on trees, on products of one colour, and `three21`, which excludes three orthogonal roots
at a node of the colour that is not the colour of `c_0`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Op

theorem conj_simple_inj (Q : CoxFactor) (x : Q.G) :
    Function.Injective (fun l : Q.B => F16.CoxeterSystem.geometricRepresentation Q.cs x (simpleRoot l)) := by
  intro l l' h
  have h1 : (simpleRoot l : Q.B →₀ ℝ) = simpleRoot l' :=
    F16.Glue.geometricRepresentation_apply_injective Q.cs x h
  exact Finsupp.single_left_injective one_ne_zero h1

theorem branch_node (Q : CoxFactor) (U : Submodule ℝ (Q.B →₀ ℝ)) (C : Set (Q.B →₀ ℝ)) (b0 : Q.B →₀ ℝ)
    (hb0 : b0 ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U) ∩ C)
    (hb03 : 3 ≤ {c | c ∈ F73.canonSimple Q.cs (F73.fixer Q.cs U) ∩ C ∧ c ≠ b0 ∧
      F16.CoxeterMatrix.geometricForm Q.M b0 c ≠ 0}.ncard) :
    ∃ c0 : Q.B, 3 ≤ (Finset.univ.filter fun t => t ≠ c0 ∧ Q.M c0 t ≠ 2).card := by
  obtain ⟨x, K, -, hcan⟩ := F73.canon_simple_conj Q.cs U
  have hb0' := hb0.1
  rw [hcan] at hb0'
  obtain ⟨_, ⟨k, -, rfl⟩, rfl⟩ := hb0'
  refine ⟨k, ?_⟩
  calc 3 ≤ _ := hb03
    _ ≤ ((fun l : Q.B => F16.CoxeterSystem.geometricRepresentation Q.cs x (simpleRoot l)) ''
          ((Finset.univ.filter fun t => t ≠ k ∧ Q.M k t ≠ 2 : Finset Q.B) : Set Q.B)).ncard := by
        refine Set.ncard_le_ncard ?_ ((Finset.finite_toSet _).image _)
        rintro c ⟨⟨hcS, -⟩, hck, hform⟩
        rw [hcan] at hcS
        obtain ⟨_, ⟨l, -, rfl⟩, rfl⟩ := hcS
        refine ⟨l, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩), rfl⟩
        · rintro rfl
          exact hck rfl
        · intro h2
          apply hform
          rw [F16.Glue.geometricForm_geometricRepresentation, F16.Glue.geometricForm_simpleRoot_simpleRoot, h2,
            show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, Real.cos_pi_div_two]
          norm_num
    _ = ((Finset.univ.filter fun t => t ≠ k ∧ Q.M k t ≠ 2 : Finset Q.B) : Set Q.B).ncard :=
        Set.ncard_image_of_injective _ (conj_simple_inj Q x)
    _ = (Finset.univ.filter fun t => t ≠ k ∧ Q.M k t ≠ 2).card := Set.ncard_coe_finset _

theorem coxAdj_iff (Q : CoxFactor) (u v : Q.B) :
    (F16.coxeterGraph Q.M).Adj u v ↔ u ≠ v ∧ Q.M u v ≠ 2 := by
  simp only [F16.coxeterGraph, SimpleGraph.fromRel_adj]
  rw [Q.M.symmetric v u, or_self]

theorem opp_frames (hmulti : MultiAFace) (Q : CoxFactor) (w : Q.G)
    (hbr : BranchCol Q true) : OppTr Q w := by
  intro s hs fr C hC hCt hb
  obtain ⟨b0, hb0, hb03⟩ := hb
  obtain ⟨c0, hc0⟩ := branch_node Q fr.H C b0 hb0 hb03
  have hYc : Q.chi.colour c0 ≠ false := by
    rw [hbr c0 hc0]
    exact fun h => Bool.noConfusion h
  have hN0 : ∀ b, b ∈ (Finset.univ.filter fun t => t ≠ c0 ∧ Q.M c0 t ≠ 2) ↔ (F16.coxeterGraph Q.M).Adj c0 b := by
    intro b
    rw [Finset.mem_filter, coxAdj_iff Q c0 b]
    exact ⟨fun h => ⟨fun e => h.2.1 e.symm, h.2.2⟩, fun h => ⟨Finset.mem_univ _, fun e => h.1 e.symm, h.2⟩⟩
  have h3 : (Finset.univ.filter fun t => t ≠ c0 ∧ Q.M c0 t ≠ 2).card = 3 :=
    le_antisymm (F69.TV.deg_le_three Q c0) hc0
  have hall3 : ∀ u v, (F16.coxeterGraph Q.M).Adj u v → Q.M u v = 3 := by
    intro u v huv
    have huv' := (coxAdj_iff Q u v).mp huv
    rcases F69.TV.branch_all_three Q hc0 u v huv'.1 with h | h
    · exact absurd h huv'.2
    · exact h
  have hJ0 := Fc.face_hJ0 Q w s C
  have hCI := Fc.face_hCI Q w s fr C hC
  have hmulti' := hmulti Q w s hs fr C hC hCt (jZero Q.cs Q.chi false (aNodes Q w s) C) hJ0
  have hcancel : ∀ (w' : Q.G) (J0' : Finset Q.B) (Y' : Bool) (U' : Submodule ℝ (Q.B →₀ ℝ)),
      (∀ j ∈ J0', Q.chi.colour j = Y') → (∀ j ∈ J0', simpleRoot j ∈ U') →
      (∀ j ∈ J0', sig Q.cs w' (simpleRoot j) = -simpleRoot j) → (∀ x ∈ U', sig Q.cs w' x ∈ U') →
      trOn (sig Q.cs w') U' = trOn (sig Q.cs (prodOn Q.cs Q.chi J0' Y' * w')) U' - 2 * (J0'.card : ℝ) ∧
        indOn (sig Q.cs w') U' = J0'.card + indOn (sig Q.cs (prodOn Q.cs Q.chi J0' Y' * w')) U' :=
    fun w' J0' Y' U' hY hJ0U hneg hU => HXT19.cancel_trace Q.cs Q.chi w' J0' Y' U' hY hJ0U hneg hU
  have h39count := HXT39.trace_fixed_count Q.cs Q.chi false (aNodes Q w s) fr.H C
    (jZero Q.cs Q.chi false (aNodes Q w s) C) hC hJ0 hCt (Ext.span26 Q.cs) hcancel (Ext.pos20 Q.cs Q.chi)
    (fun U S hS hli hspan f hfS hU => HXT38.trace_perm_on U S hS hli hspan f hfS hU)
  exact HXT51.opp_tripod_trace Q.cs Q.irr Q.chi false (aNodes Q w s) fr.H C
    (jZero Q.cs Q.chi false (aNodes Q w s) C) hC hJ0 hCt hCI hmulti' hall3 c0 _ hN0 h3 hYc
    (Ext.three21 Q.cs Q.chi) (Ext.split25 Q.cs Q.chi) (Ext.tree26 Q.cs) (Ext.deg26 Q.cs) (Ext.no222 Q.cs)
    (Ext.pos20 Q.cs Q.chi) (Ext.fix20 Q.cs Q.chi) (HXT39.canon_perm Q.cs)
    (HXT39.canon_basis Q.cs fr.H C hC (Ext.span26 Q.cs)).2.2
    (fun b b' hb hb' hbC hbC' hdb hdb' hne hcls => HXT39.fixed_bipartition Q.cs Q.chi false (aNodes Q w s)
      (F73.fixer Q.cs fr.H) C (jZero Q.cs Q.chi false (aNodes Q w s) C) hC.2.1 hJ0 hCI hmulti'
      (Ext.n34 Q.cs Q.chi) b b' hb hb' hbC hbC' hdb hdb' hne hcls)
    h39count (Fc.face_moved hmulti Q w s hs fr C hC hCt) (Fc.face_fixed hmulti Q w s hs fr C hC hCt) b0 hb0 hb03

end Op

end F77
