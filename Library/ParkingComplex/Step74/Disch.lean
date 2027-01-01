/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step74.Basic
public import Library.ParkingComplex.Tool6.Main
public import Library.ParkingComplex.Tool8.Main
public import Library.ParkingComplex.Tool11.Main
public import Library.ParkingComplex.Tool12.Main
public import Library.ParkingComplex.Tool13.Main
public import Library.ParkingComplex.Tool14.Main
public import Library.ParkingComplex.Tool15.Main
public import Library.ParkingComplex.Tool22.Main

@[expose] public section

/-!
# Two theorems on complete fans, from earlier files

HAND PROOF. The file gives proofs of two statements that later files take as hypotheses. `traceFan`: the fixed space of a linear symmetry of a
complete fan carries a complete fan, whose rays are the sums over the orbits; this is a theorem of an earlier file. `fanSphere`: the complex of a
complete simplicial fan has the homology statement of a sphere that is recorded in the definition `FanSphere`; it is assembled from earlier theorems
on a sweep by a generic functional, on stellar subdivisions and on cuts of a fan. The small lemmas only translate between copies of the same
definition (stellar sequences and binary partitions) in different files, by induction.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F74.Disch

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem sv_15_11 {V : Type} [LinearOrder V] (L : List (Finset V × V)) :
    ∀ Δ : Finset (Finset V), HXT15.StellarValid Δ L → HXT11.StellarValid Δ L := by
  induction L with
  | nil => intro Δ _; simp only [HXT11.StellarValid]
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    intro Δ h
    simp only [HXT15.StellarValid] at h
    simp only [HXT11.StellarValid]
    exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2⟩

theorem sv_14_15 {V : Type} [LinearOrder V] (L : List (Finset V × V)) :
    ∀ Δ : Finset (Finset V), HXT14.StellarValid Δ L → HXT15.StellarValid Δ L := by
  induction L with
  | nil => intro Δ _; simp only [HXT15.StellarValid]
  | cons p L ih =>
    obtain ⟨τ, n⟩ := p
    intro Δ h
    simp only [HXT14.StellarValid] at h
    simp only [HXT15.StellarValid]
    exact ⟨h.1, h.2.1, h.2.2.1, ih _ h.2.2.2⟩

theorem bsp_15_12 {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}
    {C : Finset (Finset ι)} (h : HXT15.IsBSP ρ C) : HXT12.IsBSP ρ C := by
  induction h with
  | small C h => exact HXT12.IsBSP.small C h
  | split C Cp Cm g hC hp hm _ _ ih1 ih2 => exact HXT12.IsBSP.split C Cp Cm g hC hp hm ih1 ih2

theorem bsp_14_15 {U : Type} [AddCommGroup U] [Module ℝ U] {ι : Type} [LinearOrder ι] {ρ : ι → U}
    {C : Finset (Finset ι)} (h : HXT14.IsBSP ρ C) : HXT15.IsBSP ρ C := by
  induction h with
  | small C h => exact HXT15.IsBSP.small C h
  | split C Cp Cm g hC hp hm _ _ ih1 ih2 => exact HXT15.IsBSP.split C Cp Cm g hC hp hm ih1 ih2

theorem traceFan : F74.TraceFan :=
  fun _ _ _ _ _ _ _ _ hF σ π hρ hΦ => HXT22.isCompleteFan_trace hF σ π hρ hΦ

theorem fanSphere : F74.FanSphere :=
  HXT15.fanSphere_of_sweepFanSphere
    (fun _ _ _ _ _ _ _ _ _ _ _ hF hp hrk => HXT8.sweepFanSphere hF hp hrk)
    (fun _ _ Δ d hD L hL h => HXT11.stellarSeq_reflect Δ d hD L (sv_15_11 L Δ hL) h)
    (fun _ _ _ _ _ _ _ _ _ hF hB _ hp => HXT12.sweepRank_of_bsp hF (bsp_15_12 hB) hp)
    (fun _ _ _ _ _ _ _ _ _ hF fresh hinj hfresh => by
      obtain ⟨L, ρ', h1, h2, h3, h4⟩ := HXT14.exists_cut (fun _ _ _ hF' a b n hab he hn al be hal hbe =>
        HXT13.isCompleteFan_stellar_edge hF' a b n hab he hn al be hal hbe) hF fresh hinj hfresh
      exact ⟨L, ρ', sv_14_15 L _ h1, h2, h3, bsp_14_15 h4⟩)
    (fun _ _ _ _ _ _ _ _ _ hF => HXT6.exists_generic hF)

end F74.Disch
