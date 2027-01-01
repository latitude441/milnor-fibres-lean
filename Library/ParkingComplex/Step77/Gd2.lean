/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Trace
public import Library.ParkingComplex.Tool19.Main
public import Library.ParkingComplex.Tool38.Main

@[expose] public section

/-!
# The index bound for each frame

HAND PROOF. The theorem `gd2_all` says that `ρ(w) ≤ 2 · index + 2` for each frame of a face of the orbit complex of `S w`, where `ρ(w) = n - dim
ker(w² - 1)` and the index is the dimension of the `-1` space of `t` in the orthogonal space of `H`. The proof is the earlier theorem `t54_frame_gd2`.
This file supplies its inputs: the basic properties of frames, the decomposition of the orthogonal space of `H` into the spans of the components, the
facts on involutions and on invariant subspaces, and the estimates `trace_frames` for the trace of `t` on a component: at most `1` without a branch
root, and at most `2` always. Two facts of linear algebra and the fact on the coordinates of canonical simple roots are hypotheses.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace G2

theorem gd2_all (h52top : T52_nonreal_top_le) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (Q : CoxFactor) (w : Q.G) : FrameGD2 Q w := by
  obtain ⟨hpath, htrip⟩ := Tr.trace_frames hmulti Q w
  obtain ⟨h40keep, h40tg, h40sq, h40e⟩ := Glue.frames_t40 Q w
  exact Br.t54_frame_gd2 Q w h40keep h40tg h40sq h40e
    (Br.t53_frameH_isCompl Q w) (Br.t53_face_components Q w) (Br.t53_kept_comp Q w)
    (fun g H K hHK hfix => h52top g H K hHK hfix)
    (fun t g ht 𝒞 hind htC k m hk hm hp hs => h52bound t g ht 𝒞 hind htC k m hk hm hp hs)
    (fun t ht U1 U2 hd hmap => HXT19.exch_pair_on t ht U1 U2 hd hmap)
    (fun f U1 U2 hd h1 h2 => HXT19.indOn_sup f U1 U2 hd h1 h2)
    (fun t ht U hU => HXT19.inv_trace_on t ht U hU)
    (fun Bf hcomm hpos g hg U hU => HXT38.nonreal_even Bf hcomm hpos g hg U hU)
    (fun t g U k ht hUt hUg htr heven38 hinv19 => HXT39.nonreal_le Q.cs t g U k ht hUt hUg htr heven38 hinv19)
    hpath htrip

end G2

end F77
