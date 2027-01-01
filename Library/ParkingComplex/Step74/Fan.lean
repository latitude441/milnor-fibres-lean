/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Equivar

@[expose] public section

/-!
# The trace of the doubled fan is a complete fan

HAND PROOF. Let the rays and faces of the doubled complex form a complete fan, let `T_w` be a symmetry of the complex, and let `π` be a permutation of
the vertices that agrees with `T_w` on them. The theorem `xi_trace_fan` says that the fixed space of `σ_w`, with the sums of rays over the orbits of
`π`, carries a complete fan, and its complex is the orbit complex. By `xiRay_xiT` the ray of `π v` is `σ_w` of the ray of `v`, and `π` sends faces to
faces by the symmetry hypothesis. So the general theorem on traces of fans, taken as a hypothesis, applies.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.Fan

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] XiVtx.linearOrder

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem xi_trace_fan (hTr : TraceFan) (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hk : IsDecoration cs χ k) (hXI : XIAt cs χ ω k) (w : W)
    (hSym : XiSymAt cs χ ω k w) (π : XiVtx B ≃ XiVtx B)
    (hπ : ∀ c ∈ Xi cs χ ω k, ∀ v ∈ c, π v = xiT χ w v) :
    IsCompleteFan (fixSigma cs w) (orbitSum (xiRay χ k)) (orbitC (Xi cs χ ω k) π) := by
  have hρ : ∀ c ∈ Xi cs χ ω k, ∀ a ∈ c, xiRay χ k (π a) = sigmaW cs w (xiRay χ k a) := by
    intro c hc a ha
    rw [hπ c hc a ha]
    exact F74.Equivar.xiRay_xiT cs χ ω k hk w c hc a ha
  have hΦ : ∀ c ∈ Xi cs χ ω k, c.image π ∈ Xi cs χ ω k := by
    intro c hc
    have himg : c.image π = c.image (xiT χ w) := Finset.image_congr (fun a ha => hπ c hc a ha)
    rw [himg]
    unfold XiSymAt at hSym
    rw [← hSym]
    exact Finset.mem_image_of_mem _ hc
  exact hTr ((B →₀ ℝ) × (B →₀ ℝ)) (XiVtx B) ⊤ (xiRay χ k) (Xi cs χ ω k) hXI (sigmaW cs w) π hρ hΦ

end Fan

end F74.Fan
