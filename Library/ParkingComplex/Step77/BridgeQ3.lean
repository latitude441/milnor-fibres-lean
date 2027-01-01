/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Frame
public import Library.ParkingComplex.Tool52.Main
public import Library.ParkingComplex.Tool55.Main
public import Library.ParkingComplex.Tool56.Main

@[expose] public section

/-!
# Facts on linear maps and frames, in one notation

HAND PROOF. Several earlier files use a copy of the structure "frame of a face" with the same four fields. This file gives the maps between the copies
and restates nine theorems for one copy. Three are linear algebra: the sums over the subspaces of a direct sum that an involution permutes. Two are on
the component that occurs in the case of equality of the index bound. Four are on conjugation: the fixed space and the components for `x y x⁻¹` are
the images under `x`; two frames of one element `w` have conjugate elements `g`; and in the exact case each component has the trace and the invariance
that the index bound needs. Each proof is the earlier theorem, read through the equality of the copies.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Q3

section Frames

variable (Q : CoxFactor) (w : Q.G) (s : Finset (AtomOf (CPFVtx Q.B)))

/-- A frame `HXT50.FaceFrame` as a frame `HXT55.FaceFrame` (the same four fields). -/
def to55 (fr : HXT50.FaceFrame Q w s) : HXT55.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

/-- A frame `HXT55.FaceFrame` as a frame `HXT50.FaceFrame`. -/
def of55 (fr : HXT55.FaceFrame Q w s) : HXT50.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

/-- A frame `HXT50.FaceFrame` as a frame `HXT56.FaceFrame` (the same four fields). -/
def to56 (fr : HXT50.FaceFrame Q w s) : HXT56.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

/-- A frame `HXT56.FaceFrame` as a frame `HXT50.FaceFrame`. -/
def of56 (fr : HXT56.FaceFrame Q w s) : HXT50.FaceFrame Q w s := ⟨fr.u, fr.f, fr.hf, fr.hsheet⟩

end Frames

theorem t52_nonreal_top_le : T52_nonreal_top_le := by
  intro B _ g H K hHK hfix
  exact HXT52.nonreal_top_le g H K hHK hfix

theorem t52_orbit_sum : T52_orbit_sum := by
  intro B _ t g ht 𝒞 hind htC h19pair h19sup
  exact HXT52.orbit_sum t g ht 𝒞 hind htC h19pair h19sup

theorem t52_orbit_bound : T52_orbit_bound := by
  intro B _ t g ht 𝒞 hind htC k m hk hm h19pair h19sup
  exact HXT52.orbit_bound t g ht 𝒞 hind htC k m hk hm h19pair h19sup

theorem t55_intrinsic_comp : T55_intrinsic_comp := by
  intro B W _ M _ _ _ cs g H hsq C0 hC0 hUg hfull
  exact HXT55.intrinsic_comp cs g H hsq C0 hC0 hUg hfull

theorem t55_sat_component : T55_sat_component := by
  intro Q w s hs fr hsat h40keep h40tg h40sq h40e h53compl h53comp h53kept h52top h52sum h19pair h19sup h19inv
    h38even h39nr hpath htrip
  exact HXT55.sat_component Q w s hs (to55 Q w s fr) hsat
    (fun s hs fr => h40keep s hs (of55 Q w s fr))
    (fun s hs fr => h40tg s hs (of55 Q w s fr))
    (fun s hs fr => h40sq s hs (of55 Q w s fr))
    (fun s fr => h40e s (of55 Q w s fr))
    (fun s fr => h53compl s (of55 Q w s fr))
    (fun s fr htH hz => h53comp s (of55 Q w s fr) htH hz)
    (fun s fr htH hz C hC hk => h53kept s (of55 Q w s fr) htH hz C hC hk)
    h52top h52sum h19pair h19sup h19inv h38even h39nr
    (fun s hs fr C hC hCt hdeg => hpath s hs (of55 Q w s fr) C hC hCt hdeg)
    (fun s hs fr C hC hCt => htrip s hs (of55 Q w s fr) C hC hCt)

theorem t56_fix_conj : T56_fix_conj := by
  intro B W _ M cs x y
  exact HXT56.fix_conj cs x y

theorem t56_conj_component : T56_conj_component := by
  intro B W _ M _ _ _ cs x U C hC
  exact HXT56.conj_component cs x U C hC

theorem t56_frame_conj : T56_frame_conj := by
  intro Q w s fr s' fr'
  exact HXT56.frame_conj Q w s (to56 Q w s fr) s' (to56 (F62.qSwap Q) w s' fr')

theorem t56_exact_zero : T56_exact_zero := by
  intro Q w s hs fr hexact h40keep h40tg h40sq h40e h53compl h53comp h53kept h52top h52sum h19pair h19sup h19inv
    h38even h39nr hpath hopp h55int
  exact HXT56.exact_zero Q w s hs (to56 Q w s fr) hexact
    (fun s hs fr => h40keep s hs (of56 Q w s fr))
    (fun s hs fr => h40tg s hs (of56 Q w s fr))
    (fun s hs fr => h40sq s hs (of56 Q w s fr))
    (fun s fr => h40e s (of56 Q w s fr))
    (fun s fr => h53compl s (of56 Q w s fr))
    (fun s fr htH hz => h53comp s (of56 Q w s fr) htH hz)
    (fun s fr htH hz C hC hk => h53kept s (of56 Q w s fr) htH hz C hC hk)
    h52top h52sum h19pair h19sup h19inv h38even h39nr
    (fun s hs fr C hC hCt hdeg => hpath s hs (of56 Q w s fr) C hC hCt hdeg)
    (fun s hs fr C hC hCt htri => hopp s hs (of56 Q w s fr) C hC hCt htri)
    h55int

end Q3

end F77
