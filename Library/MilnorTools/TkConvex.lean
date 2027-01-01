/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BasisApply

@[expose] public section

/-!
# Tubes over open convex sets

HAND PROOF. For a set `K` in the real space let `TK(K)` be the set of the complex vectors with real part in `K`. It is the preimage of `K` under the map `Re`, which is continuous and real linear. So `TK(K)` is open if `K` is open, and convex if `K` is convex. A real vector is its own real part, so the points of `K` lie in `TK(K)`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/


open Topology Filter unitInterval

namespace TUBEK

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open ORTHM (IsEdgeBasism edge_real PP_faces PP_symm PP_open)

open OBEDGE (tube isOpen_tube convex_tube noMirror_tube re2c cCh oCh prR prR_apply prR_coe)

open HREALM POLYM TUBEM

open CLBOUND (re2c_cl cv_re2c)

open CLORTH (PP loc_inv)

open CLHREAL (wC PR)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

/-- the tube `K + iℝ^n` over a set `K` of real points -/
def TK {B : Type} (K : Set (B → ℝ)) : Set (B → ℂ) := {w | (fun j => (w j).re) ∈ K}

section Sect

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {χ : Bicolouring cs} {m : ℕ}

local notation "Tb" => OBEDGE.tube M

variable {p : B → (B → ℂ) → ℂ} {Q : B → MvPolynomial B ℂ} {a : B → B → ℝ}

theorem re_cont : Continuous fun (w : B → ℂ) j => (w j).re := continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)

theorem tk_open {K : Set (B → ℝ)} (hK : IsOpen K) : IsOpen (TK K) := hK.preimage re_cont

theorem tk_convex {K : Set (B → ℝ)} (hK : Convex ℝ K) : Convex ℝ (TK K) := by
  intro x hx y hy s t hs ht hst
  have h := hK hx hy hs ht hst
  show (fun j => ((s • x + t • y) j).re) ∈ K
  convert h using 1
  funext j; simp

theorem re_tk {K : Set (B → ℝ)} {v : B → ℝ} (hv : v ∈ K) : re2c v ∈ TK K := hv

end Sect

end TUBEK
