/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.AtOfLnk
public import Library.MilnorTools.MirrorNear

@[expose] public section

/-!
# Extension over the mirrors from the product of the smaller period maps

The space is the product of the complex reflection spaces of the components `P_c` of the diagram without the node `i`. `PhiM` is the product of the period maps of the components.

HAND PROOF of `unitProof_EXT_of_SC`.
1. The product point is regular exactly off the mirrors `aU` (`Rr_iff`). The mirrors that contain a point depend only on the cone of its image (`mirM`). Small coordinates of the image mean that the point is near `0` (`small`).
2. `PcM_closed`, `PcM_cov`, `chartM`. For each facet `A` at the vertex, the set of the points of the product fan over `A` is closed, and these sets cover the space. On each of them the chart numbers are affine along the rays, and the chart read after the period map is a holomorphic frame.
3. `winM`. Near `0`, at each point on exactly one mirror, the branches of the solutions along the section are bounded on sectors. For this the roots of `W` that vanish on the section are the roots of the components (`root_comp`, `mir_sec`, `mir_off`), and the derivative of each mirror along the section is not `0` (`dmir`).
4. `datX` collects steps 1 to 3 as the hypotheses of the general extension theorem of the library. That theorem gives a function `H`, holomorphic near `0`, with `H = k - a` off the mirrors.
5. The scaling estimate `UNIT_SC` is a hypothesis. It gives the value `a` of the limit along the scaling paths. The normalization of `k` gives `a = 1`. So `H + 1` is the holomorphic extension of `k`, with the value `1` at `0`.

FIDELITY STATEMENT. This is a support file. It states no printed result. The theorem is a reduction to the hypothesis `UNIT_SC`.
-/

namespace HOLM
end HOLM


set_option maxHeartbeats 1000000

open Topology Filter

namespace VTX

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open TUBE (WallF Vx Lab)

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open CLSOL (RR)

open HOLM (FlatCo)

open FANVM (lnk tA)

open ODDPLAN

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Sys

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) {r : ℕ} {P : Fin r → Set B}

/-- the space of the product of the smaller fans -/
abbrev MM (P : Fin r → Set B) : Type := ∀ c, (P c → ℝ) × (P c → ℝ)

/-- the product of the period maps -/
noncomputable def PhiM (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) : US P ≃ₜ MM P :=
  Homeomorph.piCongrRight fun c => (show (P c → ℂ) ≃ₜ (P c → ℝ) × (P c → ℝ) from (vcH (pcs cs (P c))).symm.trans (Φ c))

theorem eE_Phi (Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))) (u : US P) : eE P (PhiM cs Φ u) = fp cs Φ u := rfl

/-- the mirrors of `U` -/
abbrev JJ (P : Fin r → Set B) : Type := Σ c, Lbl (pcs cs (P c))

noncomputable def aU (j : JJ cs P) : US P →L[ℂ] ℂ := (EXTENDM.al (pcs cs (P j.1)) j.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) j.1)

theorem aU_ap (c : Fin r) (b : Lbl (pcs cs (P c))) (u : US P) : aU cs ⟨c, b⟩ u = pr (F13.restrictMatrix M (P c)) b.1 (u c) := rfl

theorem vcs (c : Fin r) (x : P c → ℂ) : vc (pcs cs (P c)) ((vcH (pcs cs (P c))).symm x) = x := (vcH (pcs cs (P c))).apply_symm_apply x

theorem reg_ex' {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {z : B → ℂ} (h : ∀ b ∈ RR cs, pr M b z ≠ 0) : ∃ e : Reg cs, vc cs e.1 = z := CLRFUNIQ.reg_of cs fun b hb => h b ((CLSOL.mem_RR cs).2 ((CLHREAL.mem_PR cs).1 hb).1)

theorem reg_ne' {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (e : Reg cs) : ∀ b ∈ RR cs, pr M b (vc cs e.1) ≠ 0 := fun b hb => CLFOLDOPP.pr_ne cs ((CLSOL.mem_RR cs).1 hb) e.2

theorem Rr_iff (u : US P) : u ∈ EXTENDM.Rr (aU cs (P := P)) ↔ URg cs u := by
  constructor
  · intro h c
    obtain ⟨e, he⟩ := (EXTENDM.reg_Rr (cs := pcs cs (P c)) (z := u c)).1 fun b => h ⟨c, b⟩
    rw [← he]; exact reg_ne' e
  · rintro h ⟨c, b⟩
    exact (EXTENDM.reg_Rr (cs := pcs cs (P c)) (z := u c)).2 (reg_ex' (h c)) b

theorem reg_u {u : US P} (h : URg cs u) (c : Fin r) : (vcH (pcs cs (P c))).symm (u c) ∈ Reg (pcs cs (P c)) := by
  obtain ⟨e, he⟩ := reg_ex' (h c)
  have : (vcH (pcs cs (P c))).symm (u c) = e.1 := by rw [← he]; exact (vcH (pcs cs (P c))).symm_apply_apply e.1
  rw [this]; exact e.2

theorem aU_ne (hI : ∀ c, IsIrreducible (F13.restrictMatrix M (P c))) (χ : Bicolouring cs) (j : JJ cs P) : aU cs j ≠ 0 := fun h => by
  obtain ⟨c, b⟩ := j
  obtain ⟨e, he⟩ := (EXTENDM.reg_dense (cs := pcs cs (P c)) (hI c) (pchi χ (P c))).nonempty
  have h1 := (EXTENDM.reg_Rr (cs := pcs cs (P c)) (z := vc (pcs cs (P c)) e)).2 ⟨⟨e, he⟩, rfl⟩ b
  have h2 := congrArg (fun L : US P →L[ℂ] ℂ => L (Function.update (0 : US P) c (vc (pcs cs (P c)) e))) h
  apply h1
  have h3 : aU cs ⟨c, b⟩ (Function.update (0 : US P) c (vc (pcs cs (P c)) e)) = EXTENDM.al (pcs cs (P c)) b (vc (pcs cs (P c)) e) := by
    show EXTENDM.al (pcs cs (P c)) b (Function.update (0 : US P) c (vc (pcs cs (P c)) e) c) = _
    rw [Function.update_self]
  rw [← h3]; exact h2

end Sys

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

/-- the fans of the components -/
noncomputable abbrev QM (c : Fin r) : PM (Set ((ℤ × P c) × (P c →₀ ℝ))) ((P c →₀ ℝ) × (P c →₀ ℝ)) := MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

abbrev IxM : Type := FANDAT.Ix (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (QM χ hm2 hP hs)

noncomputable abbrev rM : IxM χ hm2 hP hs → MM P := FANDAT.ray (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (QM χ hm2 hP hs) (eE P)

noncomputable abbrev cM : MM P → IxM χ hm2 hP hs → ℝ := FANDAT.co (X := fun c => Set ((ℤ × P c) × (P c →₀ ℝ))) (E := fun c => (P c →₀ ℝ) × (P c →₀ ℝ)) (QM χ hm2 hP hs) (eE P)

theorem hecM (c : Fin r) : Continuous fun q : MM P => eE P q c := LinearMap.continuous_of_finiteDimensional ((LinearMap.proj c).comp (eE P).toLinearMap)

/-- the staircase data, for a set `R` that sees only the cone -/
theorem datM {R : Set (MM P)} (hR : ∀ p p', (∀ i, cM χ hm2 hP hs p i = 0 ↔ cM χ hm2 hP hs p' i = 0) → p ∈ R → p' ∈ R) : STAIR.Dat (rM χ hm2 hP hs) (cM χ hm2 hP hs) Set.univ R ∧ (∀ p (l : ℝ), 0 ≤ l → cM χ hm2 hP hs (l • p) = fun i => l * cM χ hm2 hP hs p i) := by
  have hcone : FANDAT.Cone (QM χ hm2 hP hs) fun _ => Set.univ := fun c z z' _ _ _ => trivial
  obtain ⟨d1, d2, -, -⟩ := FANDAT.unitProof_FANDAT (QM χ hm2 hP hs) (eE P) (fun _ => Set.univ) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 a).comp (hecM c)) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 a).comp (hecM c)) hcone
  refine ⟨⟨d1.cont, d1.nn, d1.rep, d1.closed, d1.cone, fun p hp hpR t h0 h1 => hR p _ (fun i => ?_) hpR⟩, d2⟩
  have e : cM χ hm2 hP hs (STAIR.pt (rM χ hm2 hP hs) t) i = t i := congrFun (d1.cone p hp t h0 fun i => (h1 i).1).2 i
  rw [e]; exact h1 i

/-- the coordinates of a translated point -/
theorem coM {p : MM P} {l : IxM χ hm2 hP hs} {s : ℝ} (h0 : 0 < cM χ hm2 hP hs p l) (h1 : -cM χ hm2 hP hs p l < s) (k : IxM χ hm2 hP hs) :
    cM χ hm2 hP hs (p + s • rM χ hm2 hP hs l) k = cM χ hm2 hP hs p k + s * cM χ hm2 hP hs (rM χ hm2 hP hs l) k := by
  have hcone : FANDAT.Cone (QM χ hm2 hP hs) fun _ => Set.univ := fun c z z' _ _ _ => trivial
  obtain ⟨-, -, d3, -⟩ := FANDAT.unitProof_FANDAT (QM χ hm2 hP hs) (eE P) (fun _ => Set.univ) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 a).comp (hecM c)) (fun c a => ((crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 a).comp (hecM c)) hcone
  have e1 : cM χ hm2 hP hs (p + s • rM χ hm2 hP hs l) k = cM χ hm2 hP hs p k + if k = l then s else 0 := (d3 p l s h0 h1).1 k
  have e2 : cM χ hm2 hP hs (rM χ hm2 hP hs l) k = if k = l then 1 else 0 := (FANDAT.co_ray (P := QM χ hm2 hP hs) (e := eE P) l).1 k
  rw [e1, e2]; split_ifs <;> ring

/-- the chart numbers `Q_A` of a component are linear in the coordinates, so affine along the rays -/
theorem QA_aff {p : MM P} {l : IxM χ hm2 hP hs} {s : ℝ} (h0 : 0 < cM χ hm2 hP hs p l) (h1 : -cM χ hm2 hP hs p l < s) (c : Fin r) (A : Finset (Set ((ℤ × P c) × (P c →₀ ℝ)))) (v) (hv : v ∈ (QM χ hm2 hP hs c).V) :
    (QM χ hm2 hP hs c).QA A (eE P (p + s • rM χ hm2 hP hs l) c) v = (QM χ hm2 hP hs c).QA A (eE P p c) v + (s : ℂ) * (QM χ hm2 hP hs c).QA A (eE P (rM χ hm2 hP hs l) c) v := by
  have h := coM χ hm2 hP hs h0 h1
  have a1 : (QM χ hm2 hP hs c).psi (eE P (p + s • rM χ hm2 hP hs l) c) v = (QM χ hm2 hP hs c).psi (eE P p c) v + s * (QM χ hm2 hP hs c).psi (eE P (rM χ hm2 hP hs l) c) v := h ⟨c, false, v, hv⟩
  have a2 : (QM χ hm2 hP hs c).im A (eE P (p + s • rM χ hm2 hP hs l) c) v = (QM χ hm2 hP hs c).im A (eE P p c) v + s * (QM χ hm2 hP hs c).im A (eE P (rM χ hm2 hP hs l) c) v := by
    unfold PM.im
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have a3 : (QM χ hm2 hP hs c).phi (eE P (p + s • rM χ hm2 hP hs l) c) b = (QM χ hm2 hP hs c).phi (eE P p c) b + s * (QM χ hm2 hP hs c).phi (eE P (rM χ hm2 hP hs l) c) b := h ⟨c, true, b, hb⟩
    rw [a3]; ring
  unfold PM.QA
  rw [a1, a2]; push_cast; ring

/-- the mirrors through a point of `U` see only the cone of its image -/
theorem mirM {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (hΦ : ∀ c (g : F13.parabolic cs (P c)) e, Φ c (g • e) = g • Φ c e) {p p' : MM P} (h : ∀ i, cM χ hm2 hP hs p i = 0 ↔ cM χ hm2 hP hs p' i = 0) (j : JJ cs P) :
    aU cs j ((PhiM cs Φ).symm p) = 0 ↔ aU cs j ((PhiM cs Φ).symm p') = 0 := by
  obtain ⟨c, b⟩ := j
  obtain ⟨t, ht⟩ := EXTENDM.mirr (cs := pcs cs (P c)) b
  have key : ∀ q : MM P, aU cs ⟨c, b⟩ ((PhiM cs Φ).symm q) = 0 ↔ ∀ x, (psiV (pchi χ (P c)) (s' c) m (eE P q c) x ≠ 0 ∨ phiV (pchi χ (P c)) (s' c) m (eE P q c) x ≠ 0) → Wa (pcs cs (P c)) t x = x := fun q => by
    obtain ⟨X, hX⟩ : ∃ X : VC (pcs cs (P c)), X = (Φ c).symm (q c) := ⟨_, rfl⟩
    have hy : Φ c X = q c := by rw [hX]; exact (Φ c).apply_symm_apply _
    have e0 : eE P q c = (toVC (pcs cs (P c))).symm (Φ c X) := by rw [hy]; rfl
    have e1 : aU cs ⟨c, b⟩ ((PhiM cs Φ).symm q) = 0 ↔ t • X = X := by
      rw [ht, hX]; exact Iff.rfl
    have e2 : t • X = X ↔ t • Φ c X = Φ c X :=
      ⟨fun h1 => by rw [← hΦ, h1], fun h1 => (Φ c).injective (by rw [hΦ]; exact h1)⟩
    have e3 := sm_symm (cs := pcs cs (P c)) t (Φ c X)
    rw [e1, e2, e0]
    refine Iff.trans ?_ (fix_iff' (hP.irr c) (pchi χ (P c)) hm2 (hs c) t _)
    rw [← e3]
    exact ((toVC (pcs cs (P c))).symm.injective.eq_iff).symm
  rw [key, key]
  refine forall_congr' fun x => ?_
  by_cases hx : x ∈ (QM χ hm2 hP hs c).V
  · have h1 : psiV (pchi χ (P c)) (s' c) m (eE P p c) x = 0 ↔ psiV (pchi χ (P c)) (s' c) m (eE P p' c) x = 0 := h ⟨c, false, x, hx⟩
    have h2 : phiV (pchi χ (P c)) (s' c) m (eE P p c) x = 0 ↔ phiV (pchi χ (P c)) (s' c) m (eE P p' c) x = 0 := h ⟨c, true, x, hx⟩
    rw [ne_eq, ne_eq, ne_eq, ne_eq, h1, h2]
  · have h1 : ∀ z, psiV (pchi χ (P c)) (s' c) m z x = 0 ∧ phiV (pchi χ (P c)) (s' c) m z x = 0 := fun z => FANDAT.supp_V (P := QM χ hm2 hP hs c) z hx
    simp only [(h1 _).1, (h1 _).2, ne_eq, not_true_eq_false, or_self, false_implies]

/-- `u` near `0` if and only if its coordinates are small: the regions `c < δ` are small -/
theorem small {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (h0 : PhiM cs Φ 0 = 0) {N : Set (US P)} (hN : N ∈ 𝓝 (0 : US P)) : ∃ δ > 0, ∀ u, (∀ k, cM χ hm2 hP hs (PhiM cs Φ u) k < δ) → u ∈ N := by
  obtain ⟨d1, -⟩ := datM χ hm2 hP hs (R := Set.univ) fun _ _ _ _ => trivial
  have hc : Continuous fun t : IxM χ hm2 hP hs → ℝ => (PhiM cs Φ).symm (STAIR.pt (rM χ hm2 hP hs) t) := (PhiM cs Φ).symm.continuous.comp STAIR.pt_cont
  have h1 : (PhiM cs Φ).symm (STAIR.pt (rM χ hm2 hP hs) 0) = 0 := by
    have : STAIR.pt (rM χ hm2 hP hs) 0 = 0 := by unfold STAIR.pt; simp
    rw [this, ← h0, Homeomorph.symm_apply_apply]
  have h2 := hc.continuousAt (x := 0) (by rw [h1]; exact hN)
  obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have h4 : cM χ hm2 hP hs (PhiM cs Φ u) ∈ Metric.ball (0 : IxM χ hm2 hP hs → ℝ) δ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    intro k; rw [Real.norm_eq_abs, abs_of_nonneg (d1.nn _ k)]; exact hu k
  have h5 := h3 h4
  simp only [Set.mem_preimage] at h5
  rwa [d1.rep, Homeomorph.symm_apply_apply] at h5

end Main

end VTX

namespace VTX

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open TUBE (WallF Vx Lab)

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open CLSOL (RR)

open HOLM (FlatCo)

open FANVM (lnk tA)

open ODDPLAN

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section One

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

/-- the closed star of a facet is closed -/
theorem st_closed (L : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : IsClosed {q : (B → ℝ) × (B → ℝ) | ∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm q) L B'} := by
  have e : {q : (B → ℝ) × (B → ℝ) | ∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm q) L B'} = ⋃ D : {D // D ∈ (MP hM χ hm2 hst).F}, {q : (B → ℝ) × (B → ℝ) | (MP hM χ hm2 hst).At ((toVC cs).symm q) L D.1} := by
    ext q
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨D, h⟩ => ⟨⟨D, ((MP hM χ hm2 hst).lkF h.1).2⟩, h⟩, fun ⟨D, h⟩ => ⟨D.1, h⟩⟩
  rw [e]
  refine isClosed_iUnion_of_finite fun D => ?_
  have hsy : Continuous fun q : (B → ℝ) × (B → ℝ) => (toVC cs).symm q := (COVERM.TV cs).symm.continuous
  have c1 : ∀ a, Continuous fun q : (B → ℝ) × (B → ℝ) => (MP hM χ hm2 hst).psi ((toVC cs).symm q) a := fun a => ((crd_all hM χ hm2 hst).1 a).comp hsy
  have c2 : ∀ a, Continuous fun q : (B → ℝ) × (B → ℝ) => (MP hM χ hm2 hst).phi ((toVC cs).symm q) a := fun a => ((crd_all hM χ hm2 hst).2.1 a).comp hsy
  unfold PM.At
  refine IsClosed.and isClosed_const (IsClosed.and ?_ ?_)
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (c1 a) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_eq (c2 a) continuous_const

/-- **the chart of a facet `L`**: the numbers `Q_L ∘ Φ` at the vertices of `L` are, on the points that belong to `L`, a holomorphic chart at each regular point -/
theorem chart_one {Φ : VC cs ≃ₜ VC cs} {R' : Reg cs → Set ((B → ℂ) → ℂ)}
    (hp : ∀ (e : Reg cs) C y f A x, Fct χ st m C y f A → Enu χ st m C x → (∃ w, FlatCo cs χ st m C y A x (Φ e.1) w) →
      ∃ g, IsFramem cs χ m g e ∧ (∀ i, (fun z => g z i) ∈ R' e) ∧ ∀ᶠ e' : Reg cs in 𝓝 e, ∀ w, FlatCo cs χ st m C y A x (Φ e'.1) w → w = g (vc cs e'.1))
    {L : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (hL : L ∈ (MP hM χ hm2 hst).F) : ∃ v : B → Set ((ℤ × B) × (B →₀ ℝ)), (∀ j, v j ∈ (MP hM χ hm2 hst).V) ∧
      ∀ e : Reg cs, (∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm (Φ e.1)) L B') → ∃ G : (B → ℂ) → B → ℂ, AnalyticAt ℂ G (vc cs e.1) ∧ (fderiv ℂ G (vc cs e.1)).IsInvertible ∧
        ∀ᶠ x in 𝓝 (vc cs e.1), (∃ B', (MP hM χ hm2 hst).At ((toVC cs).symm (Φ ((vcH cs).symm x))) L B') → (fun j => (MP hM χ hm2 hst).QA L ((toVC cs).symm (Φ ((vcH cs).symm x))) (v j)) = G x := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst ((mem_Fs hM χ hm hst).1 hL)
  obtain ⟨xl, hxl⟩ := enu_ex hM χ hm hst hA.clu
  have hl := STARM.lst_vt χ hM hst hA hxl
  refine ⟨STARM.vt χ st m xl y, fun j => PM.sub_V hL (hl.mem j), fun e he => ?_⟩
  obtain ⟨g, g1, -, g3⟩ := hp e C y f _ xl hA hxl ⟨_, (FANVM.co_iff hM χ hm2 hst hA hxl _ _).2 ⟨he, fun _ => rfl⟩⟩
  refine ⟨g, analyticAt_pi_iff.2 fun j => (g1.1 j).1, g1.2, ?_⟩
  filter_upwards [CLRFUNIQ.vc_nhds cs e g3, CLHREAL.reg_nhds cs e] with x h1 h2 h3
  obtain ⟨e', rfl⟩ := CLRFUNIQ.reg_of cs h2
  have e1 : (vcH cs).symm (vc cs e'.1) = e'.1 := (vcH cs).symm_apply_apply e'.1
  rw [e1] at h3 ⊢
  exact h1 e' rfl _ ((FANVM.co_iff hM χ hm2 hst hA hxl _ _).2 ⟨h3, fun _ => rfl⟩)

end One

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

/-- the facets of the star of `v_i` -/
abbrev KM (i : B) : Type := {A : Finset Cl // A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A}

instance (i : B) : Finite (KM hM χ hm2 hst i) := Set.Finite.to_subtype (s := {A : Finset Cl | A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A}) ((Finset.finite_toSet (MP hM χ hm2 hst).F).subset fun A (h : A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A) => h.1)

/-- the points that belong to `A` -/
def PcM (A : Finset Cl) : Set (MM P) := {q | AtL χ hm2 hP hs κ τ A (eE P q)}

theorem PcM_closed (A : Finset Cl) : IsClosed (PcM χ hm2 κ τ hP hs A) := by
  have : PcM χ hm2 κ τ hP hs A = ⋂ c, {q : MM P | q c ∈ {z : (P c → ℝ) × (P c → ℝ) | ∃ B', (QM χ hm2 hP hs c).At ((toVC (pcs cs (P c))).symm z) (lnk χ hm2 hP hs i κ τ 1 c A) B'}} := by
    ext q; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun c => (st_closed (hP.irr c) (pchi χ (P c)) hm2 (hs c) _).preimage (continuous_apply c)

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

include hF hW in
theorem PcM_cov (q : MM P) : ∃ A : KM hM χ hm2 hst i, q ∈ PcM χ hm2 κ τ hP hs A.1 := by
  obtain ⟨y, s, -, -, -, -, h1, -⟩ := FANVM.fibre hM χ hm2 hst hP hs hF hW 1
  obtain ⟨a1, a2, -⟩ := h1 (eE P q, 1) (by simp)
  obtain ⟨A, A', hA⟩ := (MP hM χ hm2 hst).at_ex (s (eE P q, 1))
  obtain ⟨b1, -⟩ := (show _ ∧ _ from ⟨((MP hM χ hm2 hst).lkF hA.1).1, trivial⟩)
  have b2 : vt χ st m i 1 ∈ A := by by_contra hn; exact absurd (hA.2.1 _ hn) a1.ne'
  refine ⟨⟨A, b1, b2⟩, fun c => ?_⟩
  have b3 := (FANVM.pz_at hM χ hm2 hst hP hs hF hW 1 c a1 hA).2.1
  rwa [a2 c] at b3

include hF hW in
theorem lnk_F (A : KM hM χ hm2 hst i) (c : Fin r) : lnk χ hm2 hP hs i κ τ 1 c A.1 ∈ (QM χ hm2 hP hs c).F := (FANVM.lnk_ok hM χ hm2 hst hP hs hF hW 1 c).fac A.1 A.2.1 A.2.2

include hF hW in
/-- **the charts of the pieces** -/
theorem chartM {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (S : Small cs χ m st s' R' Φ) :
    ∃ F : KM hM χ hm2 hst i → MM P → US P,
      (∀ A, ∀ p ∈ PcM χ hm2 κ τ hP hs A.1, ∀ l (s : ℝ), 0 < cM χ hm2 hP hs p l → -cM χ hm2 hP hs p l < s → F A (p + s • rM χ hm2 hP hs l) = F A p + s • F A (rM χ hm2 hP hs l)) ∧
      ∀ u₀, URg cs u₀ → ∀ A : KM hM χ hm2 hst i, PhiM cs Φ u₀ ∈ PcM χ hm2 κ τ hP hs A.1 → ∃ w : US P → US P, AnalyticAt ℂ w u₀ ∧ (fderiv ℂ w u₀).IsInvertible ∧ ∀ᶠ u in 𝓝 u₀, PhiM cs Φ u ∈ PcM χ hm2 κ τ hP hs A.1 → F A (PhiM cs Φ u) = w u := by
  have h0 := fun (A : KM hM χ hm2 hst i) c => chart_one (hP.irr c) (pchi χ (P c)) hm2 (hs c) (Φ := Φ c) (R' := R' c) (S.perR c) (lnk_F hM χ hm2 hst κ τ hP hs hF hW A c)
  choose v v1 v2 using h0
  refine ⟨fun A q c j => (QM χ hm2 hP hs c).QA (lnk χ hm2 hP hs i κ τ 1 c A.1) (eE P q c) (v A c j), fun A p _ l s h1 h2 => ?_, fun u₀ hu A hA => ?_⟩
  · funext c j
    exact QA_aff χ hm2 hP hs h1 h2 c _ _ (v1 A c j)
  · have key := fun c => v2 A c ⟨_, reg_u cs hu c⟩ (hA c)
    choose G g1 g2 g3 using key
    simp only [vcs] at g1 g2 g3
    choose L hL using g2
    have d1 : ∀ c, HasFDerivAt (fun u : US P => G c (u c)) ((L c : (P c → ℂ) →L[ℂ] (P c → ℂ)).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c)) u₀ := fun c => by
      have h1 : HasFDerivAt (G c) (L c : (P c → ℂ) →L[ℂ] (P c → ℂ)) (u₀ c) := by rw [hL c]; exact (g1 c).differentiableAt.hasFDerivAt
      exact h1.comp u₀ (hasFDerivAt_apply c u₀)
    refine ⟨fun u c => G c (u c), ?_, ⟨ContinuousLinearEquiv.piCongrRight L, ?_⟩, ?_⟩
    · refine analyticAt_pi_iff.2 fun c => ?_
      exact AnalyticAt.comp (f := fun u : US P => u c) (g1 c) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c).analyticAt u₀)
    · rw [(hasFDerivAt_pi.2 d1).fderiv]; rfl
    · have h2 : ∀ᶠ u in 𝓝 u₀, ∀ c, (∃ B', (QM χ hm2 hP hs c).At ((toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))) (lnk χ hm2 hP hs i κ τ 1 c A.1) B') →
          (fun j => (QM χ hm2 hP hs c).QA (lnk χ hm2 hP hs i κ τ 1 c A.1) ((toVC (pcs cs (P c))).symm (Φ c ((vcH (pcs cs (P c))).symm (u c)))) (v A c j)) = G c (u c) :=
        eventually_all.2 fun c => (continuous_apply c).continuousAt.eventually (g3 c)
      filter_upwards [h2] with u hu hA'
      funext c
      exact hu c (hA' c)

end Main

end VTX

namespace VTX

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open TUBE (WallF Vx Lab)

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open CLSOL (RR)

open CLJUMP CLSOL

open HOLM (FlatCo)

open FANVM (lnk tA)

open ODDPLAN

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Roots

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "gf" => F16.CoxeterMatrix.geometricForm

theorem lbl_RR (u : Lbl cs) : u.1 ∈ RR cs := by
  rcases (F16.CpfApi.mem_aPos cs u.1).1 u.2 with h | ⟨i, hi⟩
  · exact (CLSOL.mem_RR cs).2 h.1
  · rw [hi]; exact CLSOL.neg_RR cs (CLSOL.simple_RR cs i)

theorem RR_lbl {b : B →₀ ℝ} (hb : b ∈ RR cs) : ∃ u : Lbl cs, u.1 = b ∨ u.1 = -b := by
  rcases CLBOUND.PR_or cs ((CLSOL.mem_RR cs).1 hb) with h | h
  · obtain ⟨u, hu, -⟩ := CLBOUND.PR_lbl cs h; exact ⟨u, Or.inl hu⟩
  · obtain ⟨u, hu, -⟩ := CLBOUND.PR_lbl cs h; exact ⟨u, Or.inr hu⟩

/-- proportional roots are equal or opposite -/
theorem prop_root {b b' : B →₀ ℝ} (hb : b ∈ RR cs) (hb' : b' ∈ RR cs) {a : ℂ} (h : ∀ z, pr M b' z = a * pr M b z) : b' = b ∨ b' = -b := by
  have h1 := h (cv b)
  have h2 := h (cv b')
  rw [CLSOL.pr_cv, CLSOL.pr_cv, CLSOL.one_RR cs hb, Complex.ofReal_one, mul_one] at h1
  rw [CLSOL.pr_cv, CLSOL.pr_cv, CLSOL.one_RR cs hb', ← h1, F16.Glue.geometricForm_comm b b'] at h2
  have h3 : gf M b' b * gf M b' b = 1 := by exact_mod_cast h2.symm
  have h4 : ∀ y, gf M b' y = gf M b' b * gf M b y := fun y => by
    have := h (cv y); rw [CLSOL.pr_cv, CLSOL.pr_cv, ← h1] at this; exact_mod_cast this
  have key : ∀ x : B →₀ ℝ, (∀ y, gf M x y = 0) → x = 0 := fun x hx => CXV.nondegR cs fun i => by rw [F16.Glue.geometricForm_comm]; exact hx _
  rcases mul_self_eq_one_iff.1 h3 with h5 | h5
  · left; refine sub_eq_zero.1 (key _ fun y => ?_)
    rw [map_sub, LinearMap.sub_apply, h4, h5, one_mul, sub_self]
  · right; refine eq_neg_of_add_eq_zero_left (key _ fun y => ?_)
    rw [map_add, LinearMap.add_apply, h4, h5]; ring

end Roots

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {i : B} {r : ℕ} {P : Fin r → Set B}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

/-- the class of the branches: the germs `f ∘ ξ - a`, `f ∈ R` -/
def SS (R : Reg cs → Set ((B → ℂ) → ℂ)) (ξ : US P → B → ℂ) (a : ℂ) (u : US P) (g : US P → ℂ) : Prop :=
  AnalyticAt ℂ ξ u ∧ ∃ x : Reg cs, vc cs x.1 = ξ u ∧ ∃ f ∈ R x, g = fun u' => f (ξ u') - a

theorem R_sol (hR : IsRealFormm cs χ m R) {x : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R x) : IsSolm cs χ m f (vc cs x.1) := by
  obtain ⟨q, h1, h2⟩ := hR.1 x
  obtain ⟨c, hc⟩ := (h2.self_of_nhds f).1 hf
  exact SOLM.isSol_congr cs χ m (EventuallyEq.symm hc) (HREALM.sol_sum cs χ m Finset.univ (fun k => h1.1 k) fun k => (c k : ℂ))

theorem SS_an (hR : IsRealFormm cs χ m R) {a : ℂ} {u : US P} {g : US P → ℂ} (h : SS R ξ a u g) : AnalyticAt ℂ g u := by
  obtain ⟨h1, x, hx, f, hf, rfl⟩ := h
  have h2 := (R_sol hR hf).1
  rw [hx] at h2
  exact (AnalyticAt.comp (f := ξ) h2 h1).sub analyticAt_const

/-- the derivative of the section at `0` -/
theorem dsec (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) (c : Fin r) (v : US P) : (t c : ℂ) • CXV.prL cs (P c) (fderiv ℂ ξ 0 v) = v c := by
  have h1 : HasFDerivAt ξ (fderiv ℂ ξ 0) 0 := hξ.an.differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (p c) ((t c : ℂ) • CXV.prL cs (P c)) (ξ 0) := by rw [hξ.zero]; exact (L.loc c).der
  have h3 : HasFDerivAt (fun u => p c (ξ u)) (ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c) 0 := by
    have h4 : HasFDerivAt (fun u : US P => u c) (ContinuousLinearMap.proj (R := ℂ) (φ := fun c => P c → ℂ) c) 0 := hasFDerivAt_apply c 0
    exact h4.congr_of_eventuallyEq (hξ.sec.mono fun u hu => hu c)
  exact congrArg (fun A : US P →L[ℂ] (P c → ℂ) => A v) ((h2.comp 0 h1).unique h3)

theorem dmir (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) (hI : ∀ c, IsIrreducible (F13.restrictMatrix M (P c))) (j : JJ cs P) : (pr M (em (P j.1) j.2.1)).comp (fderiv ℂ ξ 0) ≠ 0 := fun h => by
  obtain ⟨c, b⟩ := j
  refine aU_ne cs hI χ ⟨c, b⟩ (ContinuousLinearMap.ext fun v => ?_)
  have h1 : pr M (em (P c) b.1) (fderiv ℂ ξ 0 v) = 0 := congrArg (fun A : US P →L[ℂ] ℂ => A v) h
  rw [aU_ap, ← dsec L hξ c v, map_smul, CXV.proj_pr (CXV.prL_spec cs (P c)), h1, smul_zero]; rfl

/-- a root without the simple root `i` is a root of one component -/
theorem root_comp (hP : Comps M {i} P) {b : B →₀ ℝ} (hb : b ∈ RR cs) (h0 : b i = 0) : ∃ c, ∃ y ∈ RR (pcs cs (P c)), em (P c) y = b := by
  obtain ⟨j, hj⟩ := hP.one_comp ((CLSOL.mem_RR cs).1 hb) (by simpa using h0)
  obtain ⟨x, hx, rfl⟩ := FUSSLINK.root_descend (P j) ((CLSOL.mem_RR cs).1 hb) hj
  exact ⟨j, x, (CLSOL.mem_RR _).2 hx, rfl⟩

/-- the mirrors of `U` and the mirrors of `W` along the section -/
theorem mir_sec (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) : ∀ᶠ u in 𝓝 (0 : US P), ∀ c, ∀ b ∈ RR (pcs cs (P c)), pr (F13.restrictMatrix M (P c)) b (u c) = 0 ↔ pr M (em (P c) b) (ξ u) = 0 := by
  have hc : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  filter_upwards [hξ.sec, hc.eventually (eventually_all.2 fun c => (L.loc c).mir)] with u h1 h2 c b hb
  rw [← h2 c b hb, h1 c]

theorem mir_off (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) : ∀ᶠ u in 𝓝 (0 : US P), ∀ b ∈ RR cs, b i ≠ 0 → pr M b (ξ u) ≠ 0 := by
  have hc : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have : ∀ᶠ x in 𝓝 z, ∀ b : {b // b ∈ RR cs}, b.1 i ≠ 0 → pr M b.1 x ≠ 0 := eventually_all.2 fun b => by
    by_cases hb : b.1 i = 0
    · exact Eventually.of_forall fun x h => absurd hb h
    · exact ((pr M b.1).continuous.continuousAt.eventually_ne fun h => hb ((L.mir _ b.2).1 h)).mono fun x hx _ => hx
  exact (hc.eventually this).mono fun u hu b hb => hu ⟨b, hb⟩

/-- **THE WINDOWS**: near `0` the class has bounded branches on sectors at each point on exactly one mirror -/
theorem winM (hM : IsIrreducible M) (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hP : Comps M {i} P) (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) (a : ℂ) :
    ∀ᶠ u₁ in 𝓝 (0 : US P), ∀ j : JJ cs P, HART.One (aU cs) u₁ j → WINB.Wnd (SS R ξ a) (fun u => aU cs j u) u₁ := by
  have e2 : ∀ᶠ u in 𝓝 (0 : US P), ∀ j : JJ cs P, (pr M (em (P j.1) j.2.1)).comp (fderiv ℂ ξ u) ≠ 0 := eventually_all.2 fun j =>
    (continuousAt_const.clm_comp hξ.an.fderiv.continuousAt).eventually_ne (dmir L hξ hP.irr j)
  filter_upwards [hξ.an.eventually_analyticAt, e2, (mir_sec L hξ).eventually_nhds, mir_off L hξ] with u₁ a1 a2 a3 a4 j hj
  obtain ⟨c, b⟩ := j
  have hbR := lbl_RR b
  have hE : em (P c) b.1 ∈ RR cs := CXV.em_RR cs hbR
  obtain ⟨α, hα⟩ := RR_lbl hE
  obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℂ, ε ≠ 0 ∧ ∀ x, pr M α.1 x = ε * pr M (em (P c) b.1) x := by
    rcases hα with h | h
    · exact ⟨1, one_ne_zero, fun x => by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, fun x => by rw [h, CLSOL.pr_neg]; ring⟩
  have h0 : pr (F13.restrictMatrix M (P c)) b.1 (u₁ c) = 0 := hj.1
  have h1 : pr M α.1 (ξ u₁) = 0 := by rw [hεp, (a3.self_of_nhds c b.1 hbR).1 h0, mul_zero]
  have h2 : ∀ d : Lbl cs, pr M d.1 (ξ u₁) = 0 → d.1 = α.1 ∨ d.1 = -α.1 := fun d hd => by
    have hdR := lbl_RR d
    have hdi : d.1 i = 0 := by by_contra hne; exact a4 _ hdR hne hd
    obtain ⟨c', y, hy, hye⟩ := root_comp (cs := cs) hP hdR hdi
    have h3 : pr (F13.restrictMatrix M (P c')) y (u₁ c') = 0 := (a3.self_of_nhds c' y hy).2 (by rw [hye]; exact hd)
    obtain ⟨y', hy'⟩ := RR_lbl hy
    have h4 : aU cs ⟨c', y'⟩ u₁ = 0 := by
      rw [aU_ap]; rcases hy' with h | h
      · rw [h, h3]
      · rw [h, CLSOL.pr_neg, h3, neg_zero]
    obtain ⟨q, hq⟩ := hj.2 _ h4
    have hne := aU_ne cs hP.irr χ (⟨c', y'⟩ : JJ cs P)
    have hcc : c' = c := by
      by_contra hcc
      refine hne (ContinuousLinearMap.ext fun v => ?_)
      have h5 := congrArg (fun A : US P →L[ℂ] ℂ => A (Function.update (0 : US P) c' (v c'))) hq
      have h6 : aU cs ⟨c', y'⟩ (Function.update (0 : US P) c' (v c')) = aU cs ⟨c', y'⟩ v := by rw [aU_ap, aU_ap, Function.update_self]
      have h7 : aU cs ⟨c, b⟩ (Function.update (0 : US P) c' (v c')) = 0 := by
        rw [aU_ap, Function.update_of_ne (Ne.symm hcc)]; exact map_zero _
      have h8 : aU cs ⟨c', y'⟩ (Function.update (0 : US P) c' (v c')) = q * aU cs ⟨c, b⟩ (Function.update (0 : US P) c' (v c')) := h5
      rw [h6, h7, mul_zero] at h8
      exact h8
    subst hcc
    have h9 : y'.1 = b.1 ∨ y'.1 = -b.1 := prop_root (cs := pcs cs (P c')) hbR (lbl_RR y') (a := q) fun x => by
      have h5 := congrArg (fun A : US P →L[ℂ] ℂ => A (Function.update (0 : US P) c' x)) hq
      have h6 : aU cs ⟨c', y'⟩ (Function.update (0 : US P) c' x) = q * aU cs ⟨c', b⟩ (Function.update (0 : US P) c' x) := h5
      rwa [aU_ap, aU_ap, Function.update_self] at h6
    have h10 : y = b.1 ∨ y = -b.1 := by
      rcases hy' with h | h <;> rcases h9 with h' | h'
      · left; rw [← h, h']
      · right; rw [← h, h']
      · right; rw [← h', h, neg_neg]
      · left; rw [h'] at h; exact (neg_injective h).symm
    have h11 : d.1 = em (P c') b.1 ∨ d.1 = -em (P c') b.1 := by
      rw [← hye]; rcases h10 with h | h
      · left; rw [h]
      · right; rw [h, FUSSLINK.em_neg]
    rcases hα with h | h <;> rw [h] <;> rcases h11 with h' | h' <;> simp [h']
  have hW := WINB.unitProof_WIN B W M cs hM χ m hm α (ξ u₁) h1 h2
  have hG : HasStrictFDerivAt (fun u => pr M α.1 (ξ u)) ((pr M α.1).comp (fderiv ℂ ξ u₁)) u₁ := HasStrictFDerivAt.comp u₁ (pr M α.1).hasStrictFDerivAt a1.hasStrictFDerivAt
  have hne : (pr M α.1).comp (fderiv ℂ ξ u₁) ≠ 0 := fun h => a2 ⟨c, b⟩ (ContinuousLinearMap.ext fun v => by
    have h5 : pr M α.1 (fderiv ℂ ξ u₁ v) = 0 := congrArg (fun A : US P →L[ℂ] ℂ => A v) h
    rw [hεp] at h5
    exact (mul_eq_zero.1 h5).resolve_left hε)
  obtain ⟨κ, k1, k2, k3⟩ := TREXTP.kap (aU_ne cs hP.irr χ ⟨c, b⟩) hj.1 hG (by
    filter_upwards [a3] with u hu h5
    rw [hεp, (hu c b.1 hbR).1 h5, mul_zero]) hne
  refine WINB.unitProof_PULL (US P) (B → ℂ) (fun z f => IsSolm cs χ m f z) (SS R ξ a) (fun u => aU cs ⟨c, b⟩ u) (fun x => pr M α.1 x) ξ κ (fun _ => -a) u₁ a1 analyticAt_const k1 k2 k3 (Eventually.of_forall ?_) hW
  rintro u g ⟨-, x, hx, f, hf, rfl⟩
  exact ⟨f, by rw [← hx]; exact R_sol hR hf, Eventually.of_forall fun u' => sub_eq_add_neg _ _⟩

end Main

end VTX

namespace VTX

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open TUBE (WallF Vx Lab)

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open ORTHM (IsFramem)

open HREALM (IsRealFormm)

open SOLM (IsSolm)

open CLSOL (RR)

open HOLM (FlatCo)

open FANVM (lnk tA)

open ODDPLAN

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- **(Sc), THE SCALING ESTIMATE FOR `k`.** The hypotheses of `UNIT_EXT` without `NormK`. `u'` is the point whose base point in the fans is `l` times that of `u`, `0 < l ≤ 1`. `a` is the value at the vertex along the scaling paths; `NormK` gives `a = 1` (in the proof of `UNIT_EXT`). The numbers `t_A` do not occur: they are homogeneous of degree 1 (`UNIT_DATM`). -/
def UNIT_SC : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B) (hst : IsSt cs χ st) (R : Reg cs → Set ((B → ℂ) → ℂ)), IsRealFormm cs χ m R →
    ∀ (i : B) (r : ℕ) (P : Fin r → Set B) (hP : Comps M {i} P) (s' : ∀ c, P c → P c) (hs : ∀ c, IsSt (pcs cs (P c)) (pchi χ (P c)) (s' c)) κ τ (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) R' Φ z t p, Small cs χ m st s' R' Φ → Loc cs χ m R R' i z t p →
    ∀ ξ, IsSec cs z p ξ → ∀ k, RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k →
      ∃ a : ℂ, ∃ N ∈ 𝓝 (0 : US P), ∃ C al : ℝ, 0 < al ∧ ∀ u ∈ N, URg cs u → ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ u' : US P, fp cs Φ u' = l • fp cs Φ u → ‖(k u' - a) - l * (k u - a)‖ ≤ C * l ^ al

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ)

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

theorem PhiM_zero {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} (S : Small cs χ m st s' R' Φ) : PhiM cs Φ 0 = 0 := by
  funext c
  have h1 : (vcH (pcs cs (P c))).symm (0 : P c → ℂ) = toVC (pcs cs (P c)) 0 := by
    rw [Homeomorph.symm_apply_eq, map_zero]
    funext j; show (0 : ℂ) = cx (0 : P c → ℝ) (0 : P c → ℝ) j; simp [cx]
  have h2 : PhiM cs Φ 0 c = Φ c ((vcH (pcs cs (P c))).symm (0 : P c → ℂ)) := rfl
  rw [h2, h1, (S.hol c).1, map_zero]; rfl

include hF hW in
/-- **the data of `TREXTP`** from the data of the vertex -/
theorem datX {R : Reg cs → Set ((B → ℂ) → ℂ)} (hR : IsRealFormm cs χ m R) {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ}
    (S : Small cs χ m st s' R' Φ) (L : Loc cs χ m R R' i z t p) {ξ : US P → B → ℂ} (hξ : IsSec cs z p ξ) {k : US P → ℂ} (hk : RegK hM χ hm2 hst hP hs κ τ R z p Φ ξ k) (a : ℂ) {N : Set (US P)} (hN : N ∈ 𝓝 (0 : US P)) :
    ∃ F : KM hM χ hm2 hst i → MM P → US P, ∃ δ > 0, (∀ u, (∀ l, cM χ hm2 hP hs (PhiM cs Φ u) l < δ) → u ∈ N) ∧
      TREXTP.Dat (aU cs (P := P)) (PhiM cs Φ) (rM χ hm2 hP hs) (cM χ hm2 hP hs) (fun A : KM hM χ hm2 hst i => PcM χ hm2 κ τ hP hs A.1) F
        (fun A q => Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P q) : ℂ)) (SS R ξ a) (fun u => k u - a) δ := by
  have hm : 1 ≤ m := by omega
  have hΦ : ∀ c (g : F13.parabolic cs (P c)) e, Φ c (g • e) = g • Φ c e := fun c => (S.hol c).2.1
  obtain ⟨F, f1, f2⟩ := chartM hM χ hm2 hst κ τ hP hs hF hW S
  have hev := hk.ev.and (hξ.an.eventually_analyticAt.and (winM (χ := χ) hM hm hR hP L hξ a))
  obtain ⟨δ, hδ, hsm⟩ := small χ hm2 hP hs (PhiM_zero χ S) (Filter.inter_mem hev hN)
  refine ⟨F, δ, hδ, fun u hu => (hsm u hu).2, ?_⟩
  have hreg : ∀ p p', (∀ l, cM χ hm2 hP hs p l = 0 ↔ cM χ hm2 hP hs p' l = 0) → ∀ j, aU cs j ((PhiM cs Φ).symm p) = 0 ↔ aU cs j ((PhiM cs Φ).symm p') = 0 := fun p p' h j => mirM χ hm2 hP hs hΦ h j
  exact {
    dat := (datM χ hm2 hP hs (R := {p | (PhiM cs Φ).symm p ∈ EXTENDM.Rr (aU cs (P := P))}) fun p p' h hp j h0 => hp j ((hreg p p' h j).2 h0)).1
    mir := hreg
    an := fun u g h => SS_an hR h
    cl := fun A => PcM_closed χ hm2 κ τ hP hs A.1
    cov := PcM_cov hM χ hm2 hst κ τ hP hs hF hW
    aff := fun A q hq l s h0 h1 => by
      obtain ⟨a1, a2⟩ := tt_ray hM χ hm2 hst hP hs κ τ A.1 q l h0 s h1
      refine ⟨a1.2 hq, f1 A q hq l s h0 h1, ?_⟩
      have a3 : tt hM χ hm2 hst hP hs κ τ A.1 (eE P (q + s • rM χ hm2 hP hs l)) = tt hM χ hm2 hst hP hs κ τ A.1 (eE P q) + s * tt hM χ hm2 hst hP hs κ τ A.1 (eE P (rM χ hm2 hP hs l)) := a2
      show Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P (q + s • rM χ hm2 hP hs l)) : ℂ) = _
      rw [a3, Complex.real_smul]; push_cast; ring
    cont := fun u hu hs' => ((hsm u hs').1.1 ((Rr_iff cs u).1 hu)).1.sub continuousAt_const
    chart := fun u hu _ A hA => f2 u ((Rr_iff cs u).1 hu) A hA
    germ := fun u hu hs' A hA => by
      obtain ⟨-, x, hx, h1⟩ := (hsm u hs').1.1 ((Rr_iff cs u).1 hu)
      obtain ⟨f, hf, h2⟩ := h1 A.1 A.2.1 A.2.2 hA
      refine ⟨_, ⟨(hsm u hs').1.2.1, x, hx, f, hf, rfl⟩, ?_⟩
      filter_upwards [h2] with u' h3 h4
      have h5 := h3 h4
      show k u' - a = f (ξ u') - a - Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P (PhiM cs Φ u')) : ℂ)
      rw [← h5]; show _ = k u' + Complex.I * (tt hM χ hm2 hst hP hs κ τ A.1 (eE P (PhiM cs Φ u')) : ℂ) - a - _
      ring
    win := fun u j hj hs' => (hsm u hs').1.2.2 j hj }

end Main

theorem unitProof_EXT_of_SC : UNIT_SC → UNIT_EXT := by
  intro hSC B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p S L ξ hξ k hk hn
  obtain ⟨a, N, hN, C, al, hal, hsc⟩ := hSC B W M cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p S L ξ hξ k hk
  obtain ⟨F, δ, hδ, hsm, D⟩ := datX hM χ hm2 hst κ τ hP hs hF hW hR S L hξ hk a hN
  have hPz := PhiM_zero (st := st) χ S
  have hΦ : ∀ c (g : F13.parabolic cs (P c)) e, Φ c (g • e) = g • Φ c e := fun c => (S.hol c).2.1
  have scal := (datM χ hm2 hP hs (R := Set.univ) fun _ _ _ _ => trivial).2
  have fpl : ∀ (q : MM P) (l : ℝ), fp cs Φ ((PhiM cs Φ).symm (l • q)) = l • fp cs Φ ((PhiM cs Φ).symm q) := fun q l => by
    rw [← eE_Phi, ← eE_Phi, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, map_smul]
  haveI : Finite (KM hM χ hm2 hst i) := Set.Finite.to_subtype (s := {A : Finset (Set ((ℤ × B) × (B →₀ ℝ))) | A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A}) ((Finset.finite_toSet (MP hM χ hm2 hst).F).subset fun A (h : A ∈ (MP hM χ hm2 hst).F ∧ vt χ st m i 1 ∈ A) => h.1)
  obtain ⟨H, h1, h2⟩ := TREXTP.unitProof_HEXT (US P) (MM P) (US P) (JJ cs P) (IxM χ hm2 hP hs) (KM hM χ hm2 hst i) (aU cs) (PhiM cs Φ) (rM χ hm2 hP hs) (cM χ hm2 hP hs) _ F _ (SS R ξ a) _ δ
    (aU_ne cs hP.irr χ) hδ D scal C al hal fun q hq hqR l l0 l1 => by
      refine hsc ((PhiM cs Φ).symm q) (hsm _ fun l => by rw [Homeomorph.apply_symm_apply]; exact hq l) ((Rr_iff cs _).1 hqR) l l0 l1 _ (fpl q l)
  have hc0 : ∀ l, cM χ hm2 hP hs (PhiM cs Φ 0) l = 0 := fun l => by
    have := congrFun (scal 0 0 le_rfl) l
    rw [hPz]; rw [smul_zero] at this; rw [this, zero_mul]
  have hcc : ∀ l, Continuous fun u => cM χ hm2 hP hs (PhiM cs Φ u) l := fun l => (continuous_apply l).comp (D.dat.cont.comp (PhiM cs Φ).continuous)
  have hU : {u : US P | ∀ l, cM χ hm2 hP hs (PhiM cs Φ u) l < δ} ∈ 𝓝 (0 : US P) := by
    have : ∀ᶠ u in 𝓝 (0 : US P), ∀ l, cM χ hm2 hP hs (PhiM cs Φ u) l < δ := eventually_all.2 fun l => (hcc l).continuousAt.eventually (gt_mem_nhds (show cM χ hm2 hP hs (PhiM cs Φ 0) l < δ from (hc0 l).symm ▸ hδ))
    exact this
  have H0c : ContinuousAt H 0 := h1.continuousAt hU
  obtain ⟨u₀, n1, n2⟩ := hn
  have hseg : Tendsto (fun s : ℝ => (s : ℂ) • u₀) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => (s : ℂ) • u₀ := by fun_prop
    have h3 := this.tendsto 0
    simp only [Complex.ofReal_zero, zero_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hs01 : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs using hs
  have H0 : H 0 = 0 := by
    obtain ⟨s, ⟨s0, s1⟩, hs2⟩ := (hs01.and (hseg.eventually hU)).exists
    set v := (s : ℂ) • u₀ with hv
    have hvR : URg cs v := n1 s s0 s1
    have hpath : Tendsto (fun l : ℝ => (PhiM cs Φ).symm (l • PhiM cs Φ v)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun l : ℝ => (PhiM cs Φ).symm (l • PhiM cs Φ v) := (PhiM cs Φ).symm.continuous.comp (by fun_prop)
      have h4 := h3.tendsto 0
      simp only [zero_smul] at h4
      rw [← hPz, Homeomorph.symm_apply_apply] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have hbd : ∀ᶠ l : ℝ in 𝓝[>] 0, ‖H ((PhiM cs Φ).symm (l • PhiM cs Φ v))‖ ≤ C * l ^ al + l * ‖k v - a‖ := by
      filter_upwards [hs01] with l ⟨l0, l1⟩
      have g1 : ∀ x, cM χ hm2 hP hs (PhiM cs Φ ((PhiM cs Φ).symm (l • PhiM cs Φ v))) x < δ := fun x => by
        rw [Homeomorph.apply_symm_apply, scal _ l l0.le]
        have h5 := D.dat.nn (PhiM cs Φ v) x
        have h6 : cM χ hm2 hP hs (PhiM cs Φ v) x < δ := hs2 x
        show l * cM χ hm2 hP hs (PhiM cs Φ v) x < δ
        nlinarith
      have g2 : (PhiM cs Φ).symm (l • PhiM cs Φ v) ∈ EXTENDM.Rr (aU cs (P := P)) := fun j h0 => by
        have h5 := (D.mir (l • PhiM cs Φ v) (PhiM cs Φ v) (fun x => by rw [scal _ l l0.le]; simp [l0.ne']) j).1 h0
        rw [Homeomorph.symm_apply_apply] at h5
        exact (Rr_iff cs v).2 hvR j h5
      rw [h2 _ g2 g1]
      have g3 := hsc v (hsm v hs2) hvR l l0 l1 ((PhiM cs Φ).symm (l • PhiM cs Φ v)) (by have := fpl (PhiM cs Φ v) l; rwa [Homeomorph.symm_apply_apply] at this)
      calc ‖k ((PhiM cs Φ).symm (l • PhiM cs Φ v)) - a‖ = ‖((k ((PhiM cs Φ).symm (l • PhiM cs Φ v)) - a) - l * (k v - a)) + l * (k v - a)‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add g3 (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos l0]))
    have hz : Tendsto (fun l : ℝ => C * l ^ al + l * ‖k v - a‖) (𝓝[>] 0) (𝓝 0) := by
      have h3 : ContinuousAt (fun l : ℝ => C * l ^ al + l * ‖k v - a‖) 0 := ((Real.continuousAt_rpow_const 0 al (Or.inr hal.le)).const_mul C).add (continuousAt_id.mul_const _)
      have h4 := h3.tendsto
      simp only [Real.zero_rpow hal.ne', mul_zero, zero_mul, add_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (H0c.tendsto.comp hpath) (squeeze_zero_norm' hbd hz)
  have ha : a = 1 := by
    have h3 : Tendsto (fun s : ℝ => H ((s : ℂ) • u₀) + a) (𝓝[>] 0) (𝓝 (H 0 + a)) := (H0c.tendsto.comp hseg).add_const a
    rw [H0, zero_add] at h3
    refine tendsto_nhds_unique (h3.congr' ?_) n2
    filter_upwards [hs01, hseg.eventually hU] with s ⟨s0, s1⟩ hs2
    rw [h2 _ ((Rr_iff cs _).2 (n1 s s0 s1)) hs2, sub_add_cancel]
  refine ⟨_, hU, fun u => H u + a, h1.add continuousOn_const, fun u hu hR' => ?_, show H 0 + a = 1 by rw [H0, zero_add, ha]⟩
  show H u + a = k u
  rw [h2 u ((Rr_iff cs u).2 hR') hu, sub_add_cancel]

end VTX
