/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Frame

@[expose] public section

/-!
# Facts on frames of faces, in one notation

HAND PROOF. A frame of a face of the orbit complex of `S w` is a sheet `u` and a cluster that contains the labels of the face; it gives a conjugate
`g` of `w`, a subspace `H` (the span of the moved labels) and a product `t` of reflections of one colour. Several earlier files use a copy of this
structure with the same four fields. This file restates six theorems of those files for one copy: `H` and its orthogonal space are complements; a root
of the stabiliser of `H` has the coordinate `0` at the nodes of the face that are fixed by it; the components of these roots give a direct sum with
`t` as a permutation; what holds for a component that `t` keeps; and the two bounds of the index of a frame. Each proof is the earlier theorem, read
through the equality of the copies.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Br

theorem t53_frameH_isCompl : T53_frameH_isCompl := by
  exact fun Q w s fr => HXT53.frameH_isCompl Q w s (Fr.to53 Q w s fr)

theorem t53_comp_vanish_A : T53_comp_vanish_A := by
  exact fun Q w s fr b hb => HXT53.comp_vanish_A Q w s (Fr.to53 Q w s fr) b hb

theorem t53_face_components : T53_face_components := by
  exact fun Q w s fr htH hz => HXT53.face_components Q w s (Fr.to53 Q w s fr) htH hz

theorem t53_kept_comp : T53_kept_comp := by
  exact fun Q w s fr htH hz C hC hk => HXT53.kept_comp Q w s (Fr.to53 Q w s fr) htH hz C hC hk

theorem t54_frame_gd2 : T54_frame_gd2 := by
  intro Q w h40keep h40tg h40sq h40e h53compl h53comp h53kept h52top h52bound h19pair h19sup h19inv h38even h39nr
    hpath htrip s hs fr
  exact HXT54.frame_gd2 Q w
    (fun s hs fr => h40keep s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40tg s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40sq s hs (Fr.of54 Q w s fr))
    (fun s fr => h40e s (Fr.of54 Q w s fr))
    (fun s fr => h53compl s (Fr.of54 Q w s fr))
    (fun s fr htH hz => h53comp s (Fr.of54 Q w s fr) htH hz)
    (fun s fr htH hz C hC hk => h53kept s (Fr.of54 Q w s fr) htH hz C hC hk)
    h52top h52bound h19pair h19sup h19inv h38even h39nr
    (fun s hs fr C hC hCt hdeg => hpath s hs (Fr.of54 Q w s fr) C hC hCt hdeg)
    (fun s hs fr C hC hCt => htrip s hs (Fr.of54 Q w s fr) C hC hCt)
    s hs (Fr.to54 Q w s fr)

theorem t54_frame_exact : T54_frame_exact := by
  intro Q w h40keep h40tg h40sq h40e h53compl h53comp h53kept h52top h52bound h19pair h19sup h19inv h38even h39nr
    hpath hopp s hs fr
  exact HXT54.frame_exact Q w
    (fun s hs fr => h40keep s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40tg s hs (Fr.of54 Q w s fr))
    (fun s hs fr => h40sq s hs (Fr.of54 Q w s fr))
    (fun s fr => h40e s (Fr.of54 Q w s fr))
    (fun s fr => h53compl s (Fr.of54 Q w s fr))
    (fun s fr htH hz => h53comp s (Fr.of54 Q w s fr) htH hz)
    (fun s fr htH hz C hC hk => h53kept s (Fr.of54 Q w s fr) htH hz C hC hk)
    h52top h52bound h19pair h19sup h19inv h38even h39nr
    (fun s hs fr C hC hCt hdeg => hpath s hs (Fr.of54 Q w s fr) C hC hCt hdeg)
    (fun s hs fr C hC hCt htri => hopp s hs (Fr.of54 Q w s fr) C hC hCt htri)
    s hs (Fr.to54 Q w s fr)

end Br

end F77
