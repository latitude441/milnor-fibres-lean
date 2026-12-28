/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.TwoOfCos

/-!
# The Coxeter number of a component is at most that of the whole diagram

HAND PROOF. (1) `em_nn`: the extension of a vector by `0` from a set of nodes to all nodes keeps nonnegative coordinates. (2) `unitProof_KAP`: for a unit vector
`v` and all positive roots `β` of an irreducible group, also of unit length, the sum of `(v, β)²` is `h/2` (a trace identity, `trace_sq`). Take `v = α_k` with
`k` in the component. The positive roots of the component are positive roots of the whole group, by an injective map that keeps the form. The other terms of the
large sum are squares, so they are at least `0`. Hence the sum for the component is at most the sum for the whole group, and the Coxeter numbers compare in the
same way.

FIDELITY. Support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM

section 

set_option linter.all false

set_option maxHeartbeats 1000000

open Topology Filter

namespace RSTART

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open PERC (Joint jp)

open TUBE (Lab Vx)

open HOLM (FlatCo)

open OBEDGE (tube)

open VEDGE (Dat Sec)

open VROT (lam turn S4At IsLocC)

open ODDPLAN VTX REGKSEAM

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- (H1) the Coxeter numbers: `κ_K ≤ κ` for a component `K` of the diagram without `i` -/
def UNIT_KAP : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (i : B) (r : ℕ) (P : Fin r → Set B), Comps M {i} P → ∀ a, (pchi χ (P a)).order ≤ χ.order

end RSTART

end 

section 

set_option linter.all false

set_option maxHeartbeats 1000000

namespace KAPU

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSLINK (em pcs pchi Comps)

open OBEDGE (PL trace_sq)

attribute [local instance] FUSSLINK.setFin

theorem em_nn {B : Type} {K : Set B} {x : K →₀ ℝ} (hx : IsNonneg x) : IsNonneg (em K x) := fun j => by
  by_cases hj : j ∈ K
  · have := FUSSLINK.em_at x ⟨j, hj⟩
    show 0 ≤ em K x j
    rw [show em K x j = x ⟨j, hj⟩ from this]; exact hx _
  · show 0 ≤ em K x j
    rw [FUSSLINK.em_off x hj]

/-- the Coxeter number of a component of the diagram without the node `i` is at most that of the whole -/
theorem unitProof_KAP : RSTART.UNIT_KAP := by
  intro B W _ _ M _ _ cs hM χ i r P hP a
  classical
  have hK := hP.irr a
  obtain ⟨⟨k⟩, -⟩ := id hK
  have t1 := trace_sq (pcs cs (P a)) hK (pchi χ (P a)) (simpleRoot k)
  have t2 := trace_sq cs hM χ (em (P a) (simpleRoot k))
  have e1 : F16.CoxeterMatrix.geometricForm (F13.restrictMatrix M (P a)) (simpleRoot k) (simpleRoot k) = 1 := F16.Glue.geometricForm_simpleRoot_self k
  rw [e1, mul_one] at t1
  rw [FUSSLINK.em_form, e1, mul_one] at t2
  have hr : ∀ u : PL (pcs cs (P a)), em (P a) u.1.1 ∈ roots cs := fun u => by
    have h1 : u.1.1 ∈ roots (pcs cs (P a)) := by
      rcases (F16.CpfApi.mem_aPos _ _).1 u.1.2 with h | ⟨j, h⟩
      · exact h.1
      · exfalso
        have h2 := u.2 j
        rw [show u.1.1 = -simpleRoot j from h] at h2
        have h3 : (-simpleRoot j : P a →₀ ℝ) j = -1 := by simp [simpleRoot]
        rw [h3] at h2; linarith
    exact (CLSOL.mem_RR cs).1 (CXV.em_RR cs ((CLSOL.mem_RR _).2 h1))
  let f : PL (pcs cs (P a)) → PL cs := fun u => ⟨⟨em (P a) u.1.1, (F16.CpfApi.mem_aPos cs _).2 (Or.inl ⟨hr u, em_nn u.2⟩)⟩, em_nn u.2⟩
  have hf : Function.Injective f := fun u v h => by
    have h1 : em (P a) u.1.1 = em (P a) v.1.1 := congrArg (fun w : PL cs => w.1.1) h
    exact Subtype.ext (Subtype.ext (FUSSLINK.em_inj _ h1))
  let G : PL cs → ℝ := fun v => F16.CoxeterMatrix.geometricForm M v.1.1 (em (P a) (simpleRoot k)) ^ 2
  have h : (((pchi χ (P a)).order : ℝ)) / 2 ≤ (χ.order : ℝ) / 2 := by
    rw [← t1, ← t2]
    calc _ = ∑ u, G (f u) := Finset.sum_congr rfl fun u _ => by
            show _ = F16.CoxeterMatrix.geometricForm M (em (P a) u.1.1) (em (P a) (simpleRoot k)) ^ 2
            rw [FUSSLINK.em_form]
      _ = ∑ v ∈ Finset.univ.image f, G v := (Finset.sum_image (f := G) (g := f) fun _ _ _ _ h => hf h).symm
      _ ≤ ∑ v, G v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : ((pchi χ (P a)).order : ℝ) ≤ (χ.order : ℝ) := by linarith
  exact_mod_cast h2

end KAPU

end 
