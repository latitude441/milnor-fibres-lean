/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step81.Basic
public import Library.ParkingComplex.Step44.Bridge
public import Library.ParkingComplex.Tool62.Main
public import Library.ParkingComplex.Tool90.Main

@[expose] public section

/-!
# Clusters as reduced words, and the middle range

HAND PROOF. The levels `0, ..., h + 1` give a word `Q` in the simple reflections; its positions are the almost positive roots. (1)
`clusterIsFacet_all`: if the positions of a cluster are removed from `Q`, the word that remains is a reduced word of the longest element `w_0`. The
theorem joins the parts that are hypotheses here: `h` consecutive blocks of `Q` are a reduced word of `w_0`; the subword property, the transitivity
and the symmetries of the Bruhat order; bounds of the remaining products in this order; a set of roots whose complement is a reduced word of `w_0` is
compatible; and such a set can be changed in one element in another way. (2) `windowEuler_all`: for a window of the word the product of the remaining
letters and the product of all letters have the same value `B(ω_p, · ω_q)`, if the value `B(α_p, · ω_q)` of the full product is `0`. The inputs are
the bounds for the remaining product from above and from below in the Bruhat order, the fact that the two bounds are in one double coset, and the
convexity of double cosets. (3) `g2MiddleAll_rel`: the products of labels and of the vectors `x` are such values, so (2) gives the equality of the
products for the middle range of differences of the levels. The fact `B(x_e, f) = 0` for compatible roots is supplied here.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F81.Core1

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

theorem clusterIsFacet_all (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    ClusterIsFacetAll := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨h84lev, _, _, h84eu⟩ := hT84
  obtain ⟨h85up, _⟩ := hT85
  obtain ⟨h87ei, _⟩ := hT87
  obtain ⟨h89inv, h89stab⟩ := hT89
  obtain ⟨h106c2s, h106sp, h106tr⟩ := hT106
  obtain ⟨h122b1, h122b4, h122b2⟩ := hT122
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have hN3 : SteinbergWord cs χ := hT103 cs hM χ
  have hLev : TypeLev cs χ := fun hM' _ hp b => h84lev cs hM' χ hp b
  have hInv : BruhatInv cs := h89inv cs
  have hW0 : BruhatW0 cs := hT107 cs (hT105 cs) (h106c2s cs)
  have hSP : SubwordProperty cs := h106sp cs (hT105 cs)
  have hMono : ProjMono cs := hT108 cs hSP (h106tr cs hSP)
  have hUniq : DCosetMinUnique cs := hT104 cs
  have hω' : IsFundamentalWeights M ω := hω
  exact hT124 cs hM χ hN3 hLev
    (hT123 cs hM χ ω hω' hN3 hInv hW0 hMono hUniq (h89stab cs ω hω') hLev
      (fun hω'' _ _ hqp _ tf hte => h84eu cs χ ω hω'' hqp tf hte)
      (fun hω'' _ _ h2 _ htp tq => h87ei cs χ ω hω'' h2 htp tq)
      (fun hN3' C _ _ hk => h85up cs χ hN3' C hk)
      (fun hInv' hMono' hUniq' I J _ _ _ _ ha hb hay hyb => hT86 cs hInv' hMono' hUniq' I J ha hb hay hyb)
      (h122b1 cs χ) (h122b4 cs χ) (h122b2 cs χ))
    (hT121 cs hM χ hLev (hT120 cs))

theorem windowEuler_all (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    WindowEulerAll := by
  intro B W _ _ M _ _ cs hM χ ω hω
  have hN1 : ClusterIsFacet cs χ := clusterIsFacet_all hT84 hT85 hT86 hT87 hT89 hT103 hT104 hT105 hT106 hT107
    hT108 hT120 hT121 hT122 hT123 hT124 B W M cs hM χ
  obtain ⟨h85up, h85lo⟩ := hT85
  obtain ⟨_, h87end⟩ := hT87
  obtain ⟨h88we, _⟩ := hT88
  obtain ⟨h89inv, h89stab⟩ := hT89
  obtain ⟨h106c2s, h106sp, h106tr⟩ := hT106
  have hSP : SubwordProperty cs := h106sp cs (hT105 cs)
  exact h88we cs χ ω hN1 (h89inv cs) (hT107 cs (hT105 cs) (h106c2s cs)) (hT108 cs hSP (h106tr cs hSP)) (hT104 cs)
    (hT103 cs hM χ) (h89stab cs ω hω)
    (fun hN3' C _ _ hk => h85up cs χ hN3' C hk)
    (fun hN1' hN3' hInv' hW0' C hC _ _ h2 hk htop => h85lo cs χ hN1' hN3' hInv' hW0' C hC h2 hk htop)
    (fun hInv' hMono' hUniq' I J _ _ _ _ ha hb hay hyb => hT86 cs hInv' hMono' hUniq' I J ha hb hay hyb)
    (fun hN4' _ _ h2 _ htp tq hE => h87end cs χ ω hN4' h2 htp tq hE)

theorem g2MiddleAll_rel (hT84 : HX84) (hT85 : HX85) (hT86 : HX86) (hT87 : HX87) (hT88 : HX88) (hT89 : HX89)
    (hT103 : HX103) (hT104 : HX104) (hT105 : HX105) (hT106 : HX106) (hT107 : HX107) (hT108 : HX108)
    (hT120 : HX120) (hT121 : HX121) (hT122 : HX122) (hT123 : HX123) (hT124 : HX124) :
    F78.G2MiddleAll := by
  intro B W _ _ M _ _ cs hM χ
  obtain ⟨ω, hω⟩ := F44.Bridge.exists_fundamentalWeights cs
  have hω' : IsFundamentalWeights M ω := hω
  have hWE : WindowEuler cs χ ω := windowEuler_all hT84 hT85 hT86 hT87 hT88 hT89 hT103 hT104 hT105 hT106 hT107
    hT108 hT120 hT121 hT122 hT123 hT124 B W M cs hM χ ω hω'
  obtain ⟨h84lev, h84lab, h84x, h84eu⟩ := hT84
  obtain ⟨_, h88g2⟩ := hT88
  have hCP : HXT90.ClusterPairwise cs χ := HXT62.cluster_pairwise cs hM χ
  have hFX : FormXvCompat cs χ := fun _ _ he hf hef _ _ hp hqp hep hfq =>
    HXT90.form_xv_eq_zero_of_compat cs χ hCP he hf hef hp hqp hep hfq
  exact h88g2 cs hM χ ω hω' (fun hM' _ hp b => h84lev cs hM' χ hp b)
    (fun hM' hω'' C _ _ hqp hp _ _ hte htf => h84lab cs hM' χ ω hω'' C hqp hp hte htf)
    (fun hω'' _ _ hqp _ _ hte htf => h84x cs χ ω hω'' hqp hte htf)
    (fun hω'' _ _ hqp _ tf hte => h84eu cs χ ω hω'' hqp tf hte)
    hFX hWE

end F81.Core1
