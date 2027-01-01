/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step77.Trace
public import Library.ParkingComplex.Step77.Opp
public import Library.ParkingComplex.Step77.CompAux
public import Library.ParkingComplex.Tool2.Main
public import Library.ParkingComplex.Tool19.Main
public import Library.ParkingComplex.Tool38.Main
public import Library.ParkingComplex.Step69.TV
public import Library.ParkingComplex.Step69.TwoBranch

@[expose] public section

/-!
# The two index bounds cannot both be attained

HAND PROOF. Let `ρ` be `n - dim ker(w² - 1)` and let the index of a frame be the dimension of the `-1` space of `t` in the orthogonal space of `H`.
For each frame `ρ ≤ 2 · index + 2`. The theorem `frame_comp` says: if a frame for one colour has equality, then each frame for the other colour
(colours exchanged) has `ρ + 2 ≤ 2 · index`. All branch nodes have one colour (`branch_split`). (1) If it is the second colour, `opp_bound` gives `ρ ≤
2 · index` for the first frame, against the equality. (2) If it is the first colour, `opp_bound` gives `ρ ≤ 2 · index` for the second frame. As `ρ` is
even, either the claim holds or `ρ = 2 · index`. Assume the last case. The equality for the first frame gives a component `C_0` with trace `2` and a
branch root. The elements `g`, `g'` of the frames are conjugate by some `x`. By hypothesis `x C_0` lies in a component `C'` of the second frame with a
branch root; its trace is `≤ 0`, and the exact case then gives trace `0` and says that `C'` is a component for the fixed space of `g'²`. The same is
true for `x C_0`, so `x C_0 = C'`. The two last hypotheses say that the trace on this component is `-2`. This contradicts trace `0`. The three
hypotheses on components are proved in other files.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F77

open F1 F16 F18 HXT50 HXT39

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

namespace Cp

theorem frame_comp (h55sat : T55_sat_component) (h55int : T55_intrinsic_comp) (h56fix : T56_fix_conj)
    (h56comp : T56_conj_component) (h56conj : T56_frame_conj) (h56zero : T56_exact_zero)
    (h52top : T52_nonreal_top_le) (h52sum : T52_orbit_sum) (h52bound : T52_orbit_bound) (hmulti : MultiAFace)
    (hR1 : R1Tripod) (hR2 : R2Inner) (hR3 : R3Bipart) (Q : CoxFactor) (w : Q.G) : FrameComp Q w := by
  intro s hs fr hsat s' hs' fr'
  rcases CpA.branch_split Q with hbr | hbr
  ·
    exfalso
    have h1 : rho Q.cs w ≤ 2 * (frameInd Q w s fr : ℤ) :=
      CpA.opp_bound h52top h52bound hmulti Q w (Op.opp_frames hmulti Q w hbr) s hs fr
    omega
  ·
    have hbr' : BranchCol (F62.qSwap Q) true := (CpA.branchCol_qSwap Q true).mpr hbr
    have hopp' : OppTr (F62.qSwap Q) w := Op.opp_frames hmulti (F62.qSwap Q) w hbr'
    have hle : rho Q.cs w ≤ 2 * (frameInd (F62.qSwap Q) w s' fr' : ℤ) :=
      CpA.opp_bound h52top h52bound hmulti (F62.qSwap Q) w hopp' s' hs' fr'
    rcases CpA.even_split Q w _ hle with hlt | hexact
    · exact hlt
    ·
      exfalso
      obtain ⟨hpath, htrip⟩ := Tr.trace_frames hmulti Q w
      obtain ⟨h40keep, h40tg, h40sq, h40e⟩ := Glue.frames_t40 Q w
      obtain ⟨C0, hC0⟩ := h55sat Q w s hs fr hsat h40keep h40tg h40sq h40e
        (Br.t53_frameH_isCompl Q w) (Br.t53_face_components Q w) (Br.t53_kept_comp Q w)
        (fun g H K hHK hfix => h52top g H K hHK hfix)
        (fun t g ht 𝒞 hind htC hp hsu => h52sum t g ht 𝒞 hind htC hp hsu)
        (fun t ht U1 U2 hd hmap => HXT19.exch_pair_on t ht U1 U2 hd hmap)
        (fun f U1 U2 hd h1 h2 => HXT19.indOn_sup f U1 U2 hd h1 h2)
        (fun t ht U hU => HXT19.inv_trace_on t ht U hU)
        (fun Bf hcomm hpos g hg U hU => HXT38.nonreal_even Bf hcomm hpos g hg U hU)
        (fun t g U k ht hUt hUg htr heven38 hinv19 =>
          HXT39.nonreal_le Q.cs t g U k ht hUt hUg htr heven38 hinv19)
        hpath htrip
      have hSat : SatComp Q w s fr C0 := hC0
      obtain ⟨x, hx⟩ := h56conj Q w s fr s' fr'
      obtain ⟨C', hC', hsub, hC'kept, hC'trip⟩ := hR1 Q w s hs fr C0 hSat s' hs' fr' x hx
      obtain ⟨hpath', -⟩ := Tr.trace_frames hmulti (F62.qSwap Q) w
      obtain ⟨h40keep', h40tg', h40sq', h40e'⟩ := Glue.frames_t40 (F62.qSwap Q) w
      have hzero := h56zero (F62.qSwap Q) w s' hs' fr' hexact h40keep' h40tg' h40sq' h40e'
        (Br.t53_frameH_isCompl (F62.qSwap Q) w) (Br.t53_face_components (F62.qSwap Q) w)
        (Br.t53_kept_comp (F62.qSwap Q) w)
        (fun g H K hHK hfix => h52top g H K hHK hfix)
        (fun t g ht 𝒞 hind htC hp hsu => h52sum t g ht 𝒞 hind htC hp hsu)
        (fun t ht U1 U2 hd hmap => HXT19.exch_pair_on t ht U1 U2 hd hmap)
        (fun f U1 U2 hd h1 h2 => HXT19.indOn_sup f U1 U2 hd h1 h2)
        (fun t ht U hU => HXT19.inv_trace_on t ht U hU)
        (fun Bf hcomm hpos g hg U hU => HXT38.nonreal_even Bf hcomm hpos g hg U hU)
        (fun t g U k ht hUt hUg htr heven38 hinv19 =>
          HXT39.nonreal_le (F62.qSwap Q).cs t g U k ht hUt hUg htr heven38 hinv19)
        hpath' hopp'
        (fun g H hsq D hD hUg hfull => h55int (F62.qSwap Q).cs g H hsq D hD hUg hfull)
      have htr0 : trOn (sig (F62.qSwap Q).cs (frameT (F62.qSwap Q) w s')) (Submodule.span ℝ C') ≤ 0 :=
        hopp' s' hs' fr' C' hC' hC'kept hC'trip
      obtain ⟨htr, -, -, hC'fix⟩ := hzero C' hC' hC'kept htr0
      have hxC0 := CpA.conj_fixE h56fix h56comp Q fr.g fr'.g x hx C0 hC0.2.2.2.2.2.2
      have heq : ⇑(sig Q.cs x) '' C0 = C' := CpA.comp_eq_of_subset Q.cs _ _ _ hxC0 hC'fix hsub
      subst heq
      obtain ⟨hin1, hin2⟩ := hR2 Q w s hs fr C0 hSat s' hs' fr' x hx hC' hC'kept
      have hm2 := hR3 Q w s hs fr C0 hSat s' hs' fr' x hx hC' hC'kept hbr hin1 hin2
      have h2 : (-2 : ℝ) = 0 := hm2.symm.trans htr
      norm_num at h2

end Cp

end F77
