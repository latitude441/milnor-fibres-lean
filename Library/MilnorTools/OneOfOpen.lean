/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ClosedWord
public import Library.MilnorTools.TubeOfFlat

@[expose] public section

/-!
# The tube maps glue to a covering map, and one point with one preimage is enough

HAND PROOF. For each ordered cluster `c` there is a map `Γ_c` from the product of the open upper half-planes to the orbit space of the regular points, with the conditions of `IsTube0`: it is a local inverse of a frame of solutions, the limits at a common wall of two clusters agree, and a permutation of the list permutes the coordinates.
(1) Gluing. The circle acts on the space `S` and turns the coordinates of a tube. For `s ∈ S` and a time `θ` at which the turned point is in the tube of `c`, let the value be `Γ_c` at the turned point, turned back in the orbit space. It is locally constant in `θ`, by the homogeneity of the solutions (`tube_hom`, `Gt_loc`), and it depends only on the cluster and not on the order of the list (`Gt_perm`). For `s` in a dense set, the path crosses
the walls one at a time, and at a wall the values just before and just after agree by the condition on the limits (`Gt_wall`). So the value does not depend on `θ` (`Gt_all`). By continuity this is true for all `s` (`Gt_eq`), and there is a glued map `G` on `S` (`glue`, `glued`).
(2) `G` is flat, so by the covering theorem `CLCOVER.unitProof_CLCOVER` it is a covering map onto the orbit space. A covering map of this connected space that has one fibre with one point is injective (`cov_inj`).
(3) If one value is taken once in the sense of `OneFibre` (with the limits at the walls), then the fibre of `G` over it has one point, because `G(s)` is the limit of `Γ_d` at the coordinates of `s` (`glim`, `one_of`). If this is known only for the open tubes but for all points near one point (`OpenFibre`), the same holds: a second preimage would have near it a point in an open tube with the same value, because `G` is open and the tubes are dense (`one_of_open`).
(4) If `G` is injective, then two points of the tubes with the same value are the same point, so the lists agree up to a permutation (`inj_T3`); this is the missing clause of `IsTube`. Conversely this clause gives `OneFibre` and `OpenFibre`. So the three conditions are equivalent.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace COVERTUBE

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP ONECLUSTER REDUCE

open CLMAXI (IsFrame FrameAt IsFlat IsRealForm RealAt)

open FANCHAR (Lists)

open Topology Filter

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- The conditions (T0), (T1), (T2) and (T4) of `REDUCE.IsTube` on the maps `Γ_c : HP → V_ℂ^reg / W`. The clause (T3) (different points of the tubes have different values) is left out. -/
structure IsTube0 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) : Prop where
  /-- (T0) for one cluster and one point there is a real frame -/
  real : ∃ c w e g, Lists χ c ∧ w ∈ HP B ∧ TFrame cs χ (Γ c) w e g ∧ ∀ i, (fun z => g z i) ∈ R e
  /-- (T1) `Γ_c` is continuous, -/
  cont : ∀ c, Lists χ c → ContinuousOn (Γ c) (HP B)
  /-- and near each point `w`, for each lift of `Γ_c(w)`, it is a local inverse of a frame -/
  flat : ∀ c, Lists χ c → ∀ w ∈ HP B, ∀ e, Γ c w = oc cs e → ∃ g, TFrame cs χ (Γ c) w e g
  /-- (T2) at a wall (`w_k < 0` real, the other `w_i` in the open half-plane) the limits of `Γ_c` at `w` and of `Γ_c'` at `N w` exist and are equal; `c'` is the flip of `c` at `k` and `N = G(c, c')` -/
  wall : ∀ c c' k, IsFlipAt χ c c' k → ∀ w : B → ℂ, (w k).im = 0 → (w k).re < 0 → (∀ i, i ≠ k → 0 < (w i).im) →
    ∃ o, Tendsto (Γ c) (𝓝[HP B] w) (𝓝 o) ∧ Tendsto (Γ c') (𝓝[HP B] ((Gm cs χ c c').map ((↑) : ℝ → ℂ)).mulVec w) (𝓝 o)
  /-- (T4) the maps of two lists of one cluster are the same map up to the order -/
  perm : ∀ c, Lists χ c → ∀ e : Equiv.Perm B, ∀ w ∈ HP B, Γ (c ∘ e) (w ∘ e) = Γ c w

/-- (T3a) ONE POINT HAS EXACTLY ONE PREIMAGE: there is one value `u = Γ_c(w)`, `w ∈ HP`, that is taken only once, up to the order of the list. A preimage of `u` is a cluster list `d` with a point `w'`
that has all its coordinates in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`, such that `Γ_d` has the limit `u` at `w'`. (For `w' ∈ HP` this says `Γ_d(w') = u`; the other `w'` are the points of `S` on the walls.) -/
def OneFibre {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) : Prop :=
  ∃ c w, Lists χ c ∧ w ∈ HP B ∧ ∀ d, Lists χ d → ∀ w' : B → ℂ, (∀ i, w' i ∈ Hhalf) → Tendsto (Γ d) (𝓝[HP B] w') (𝓝 (Γ c w)) → ∃ e : Equiv.Perm B, d = c ∘ e ∧ w' = w ∘ e

/-- (T3b) THE SAME FOR ALL POINTS NEAR ONE POINT, without limits: there are `c` and `w ∈ HP` such that for all `w₁` near `w` the value `Γ_c(w₁)` is taken only once on the open tubes, up to the order of the list. -/
def OpenFibre {cs : CoxeterSystem M W} (χ : Bicolouring cs) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs) : Prop :=
  ∃ c w, Lists χ c ∧ w ∈ HP B ∧ ∀ᶠ w₁ in 𝓝 w, ∀ d, Lists χ d → ∀ w' ∈ HP B, Γ d w' = Γ c w₁ → ∃ e : Equiv.Perm B, d = c ∘ e ∧ w' = w₁ ∘ e

end Defs

def UNIT_COVERTUBE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → 2 ≤ Fintype.card B → ∀ χ : Bicolouring cs,
    (∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsRealForm cs χ R → IsTube0 cs χ R Γ →
      (∃ G : C(CS χ, Orb cs), IsCoveringMap G ∧ Function.Surjective G ∧ (∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1)) ∧
        ∀ (x : B →₀ ℝ) (s₀ : CS χ), CLSHEET.IsCh M x → (∀ e : Reg cs, e.1 = toVC cs (x, 0) → G s₀ = oc cs e) → CLSHEET.HalfClosed cs G x s₀ → IsTube cs χ R Γ) ∧
      (IsTube cs χ R Γ ↔ OneFibre χ Γ) ∧ (IsTube cs χ R Γ ↔ OpenFibre χ Γ) ∧
      (OneFibre χ Γ ∨ OpenFibre χ Γ → ∃ Φ : Orb cs ≃ₜ CS χ, IsPer cs χ Φ ∧ ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → Φ (Γ c (wq χ c s.1)) = s)) ∧
    (HolForm cs χ ↔ ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsRealForm cs χ R ∧ IsTube0 cs χ R Γ ∧ OneFibre χ Γ) ∧
    (HolForm cs χ ↔ ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsRealForm cs χ R ∧ IsTube0 cs χ R Γ ∧ OpenFibre χ Γ)

end COVERTUBE

namespace COVERTUBE

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP ONECLUSTER REDUCE

open CLMAXI (IsFrame FrameAt IsFlat IsRealForm RealAt rv rv_emb ev_iff frame_inv frame_an)

open FANCHAR (Lists mem_ap)

open Topology Filter

section Tube

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs} (hT : IsTube0 cs χ R Γ)

variable {act : ℂ → CS χ → CS χ} (hF : IsFlow (Ut χ) (wm χ) (CS χ) act)

include hT in
/-- homogeneity of a tube map: `Γ_c(e^(it) w) = e^(2it/(h+2)) Γ_c(w)` for small `t` -/
theorem tube_hom {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) :
    ∀ᶠ t : ℝ in 𝓝 0, Γ c (Complex.exp ((t : ℂ) * Complex.I) • w) = mo cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) (Γ c w) := by
  obtain ⟨e, he⟩ := oc_surj cs (Γ c w)
  obtain ⟨g, -, hfr, hev⟩ := hT.flat c hc w hw e he.symm
  obtain ⟨H, hH1, hH2⟩ := frame_inv hfr
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨p1, hp1, p2, hp2, hp⟩ := hev
  have e0 : g (rv cs e) = w := hp hp1.self_of_nhds hp2.self_of_nhds he.symm
  have hU : ∀ᶠ e' in 𝓝 e, p2 e' ∧ rv cs e' ∈ H.source := hp2.and (ev_iff.2 (H.open_source.mem_nhds hH1))
  have h1 : ∀ᶠ u in 𝓝 (oc cs e), ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = u := (oc_quot cs).isOpenMap.image_mem_nhds hU
  have hct : ContinuousAt (Γ c) w := (hT.cont c hc).continuousAt (HP_open.mem_nhds hw)
  have h2 : ∀ᶠ w' in 𝓝 w, p1 w' ∧ ∃ e', (p2 e' ∧ rv cs e' ∈ H.source) ∧ oc cs e' = Γ c w' := hp1.and (hct.eventually (by rw [← he]; exact h1))
  have h3 : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • w) (𝓝 0) (𝓝 w) := by
    have : Continuous fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) • w := by fun_prop
    simpa using this.tendsto 0
  have h4 : Tendsto (fun t : ℝ => (⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs)) (𝓝 0) (𝓝 e) := by
    have : Continuous fun t : ℝ => (⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs) :=
      ((mv_cont cs).comp ((by fun_prop : Continuous fun t : ℝ => REDUCE.lam χ * ((t : ℂ) * Complex.I)).prodMk continuous_const)).subtype_mk _
    have h5 := this.tendsto 0
    have h6 : (⟨mv cs (REDUCE.lam χ * (((0 : ℝ) : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ : Reg cs) = e := Subtype.ext (by simp [mv_zero])
    rwa [h6] at h5
  filter_upwards [h3.eventually h2, h4.eventually hU, euler hfr] with t ⟨h5, e', ⟨h6, h7⟩, h8⟩ ⟨_, h9⟩ h10
  have h11 : g (rv cs e') = Complex.exp ((t : ℂ) * Complex.I) • w := hp h5 h6 h8.symm
  have h12 : g (rv cs ⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩) = Complex.exp ((t : ℂ) * Complex.I) • w := by
    show g (vc cs (mv cs _ e.1)) = _
    rw [vc_mv, h10]; exact congrArg _ e0
  have h13 : e' = ⟨mv cs (REDUCE.lam χ * ((t : ℂ) * Complex.I)) e.1, reg_mv cs e.2⟩ := rv_emb.injective (H.injOn h7 h9 (by rw [hH2, hH2, h11, h12]))
  rw [← h8, h13, ← he, mo_oc]

include hM hT hF in
theorem Gt_loc (s : CS χ) (θ₀ : ℝ) {c : B → B →₀ ℝ} (hc : Lists χ c) (h : (rot act θ₀ s).1 ∈ Tube χ c) : ∀ᶠ θ in 𝓝 θ₀, Gt cs χ Γ act θ c s = Gt cs χ Γ act θ₀ c s := by
  have h1 := rot_loc cs χ hM hF s θ₀ (α := (⟨c, hc⟩, Finset.univ)) (by rw [← tube_Ut cs χ hM hc]; exact h)
  have h2 : Tendsto (fun θ : ℝ => θ - θ₀) (𝓝 θ₀) (𝓝 0) := by
    have h0 : Continuous fun θ : ℝ => θ - θ₀ := by fun_prop
    have h3 := h0.tendsto θ₀
    simp only [sub_self] at h3
    exact h3
  filter_upwards [h1, rot_tube cs χ hF s θ₀ h, h2.eventually (tube_hom cs χ hT hc (w := wq χ c (rot act θ₀ s).1) h)] with θ h3 h4 h5
  rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h4), wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h), mul_comm] at h3
  unfold Gt
  rw [h3, h5, ← mo_add]
  congr 1
  push_cast; ring

include hM hT in
theorem Gt_perm (s : CS χ) (θ : ℝ) {c d : B → B →₀ ℝ} (hc : Lists χ c) (hd : Lists χ d) (h : (rot act θ s).1 ∈ Tube χ c) (h' : (rot act θ s).1 ∈ Tube χ d) :
    Gt cs χ Γ act θ c s = Gt cs χ Γ act θ d s := by
  obtain ⟨e, rfl⟩ := tube_perm cs χ hM hc hd h h'
  unfold Gt
  rw [wq_perm cs χ hM hc, hT.perm c hc e _ h]

include hM hT hF in
/-- the value is constant on an interval of times in one tube -/
theorem Gt_side (s : CS χ) {a b : ℝ} {c : B → B →₀ ℝ} (hc : Lists χ c) (h : ∀ θ ∈ Set.Ioo a b, (rot act θ s).1 ∈ Tube χ c) {l : Filter ℝ} [l.NeBot] (hl : Set.Ioo a b ∈ l) {x : Orb cs}
    (hx : Tendsto (fun θ => Gt cs χ Γ act θ c s) l (𝓝 x)) : ∀ θ ∈ Set.Ioo a b, Gt cs χ Γ act θ c s = x := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have : PreconnectedSpace (Set.Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hlc : IsLocallyConstant fun θ : Set.Ioo a b => Gt cs χ Γ act θ.1 c s :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun θ => (continuous_subtype_val.tendsto θ).eventually (Gt_loc cs χ hM hT hF s θ.1 hc (h θ.1 θ.2))
  intro θ hθ
  have h1 : ∀ᶠ θ' in l, Gt cs χ Γ act θ' c s = Gt cs χ Γ act θ c s := by
    filter_upwards [hl] with θ' hθ'
    exact hlc.apply_eq_of_preconnectedSpace ⟨θ', hθ'⟩ ⟨θ, hθ⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)) hx

include hM hT hF in
/-- **the values just before and just after each time are equal, also at a wall** -/
theorem Gt_wall {s : CS χ} (hs : s ∈ GD cs χ act) (θ₀ : ℝ) : ∃ x, ∀ᶠ θ in 𝓝[≠] θ₀, Val cs χ Γ act s θ x := by
  have hco : Continuous fun θ : ℝ => (rot act θ s).1 := continuous_subtype_val.comp ((rot_cont cs χ hF).comp (continuous_id.prodMk continuous_const))
  rcases GD_cross cs χ hM hF hs θ₀ with ⟨c, hc, h⟩ | ⟨c, c', k, ⟨hf, ⟨w1, w2, w3⟩, -, hN⟩, hl, hr⟩
  · refine ⟨Gt cs χ Γ act θ₀ c s, ((h.and (Gt_loc cs χ hM hT hF s θ₀ hc h.self_of_nhds)).filter_mono nhdsWithin_le_nhds).mono fun θ ⟨h1, h2⟩ d hd h3 => ?_⟩
    rw [← h2]; exact Gt_perm cs χ hM hT s θ hd hc h3 h1
  · obtain ⟨o, ho, ho'⟩ := hT.wall c c' k hf _ w1 w2 w3
    rw [← hN] at ho'
    have hc := hf.1
    have hc' := hf.2.1
    have lim : ∀ (d : B → B →₀ ℝ) (hd : Lists χ d) (l : Filter ℝ), l ≤ 𝓝 θ₀ → (∀ᶠ θ in l, (rot act θ s).1 ∈ Tube χ d) → Tendsto (Γ d) (𝓝[HP B] (wq χ d (rot act θ₀ s).1)) (𝓝 o) →
        Tendsto (fun θ => Gt cs χ Γ act θ d s) l (𝓝 (mo cs (-(REDUCE.lam χ * ((θ₀ : ℂ) * Complex.I))) o)) := by
      intro d hd l hl h1 h2
      have h3 : Tendsto (fun θ => wq χ d (rot act θ s).1) l (𝓝[HP B] (wq χ d (rot act θ₀ s).1)) :=
        tendsto_nhdsWithin_iff.2 ⟨(((wqH cs χ hM hd).continuous.comp hco).tendsto θ₀).mono_left hl, h1⟩
      have h4 : Tendsto (fun θ : ℝ => -(REDUCE.lam χ * ((θ : ℂ) * Complex.I))) l (𝓝 (-(REDUCE.lam χ * ((θ₀ : ℂ) * Complex.I)))) :=
        ((by fun_prop : Continuous fun θ : ℝ => -(REDUCE.lam χ * ((θ : ℂ) * Complex.I))).tendsto θ₀).mono_left hl
      exact ((mo_cont cs).tendsto (_, o)).comp (h4.prodMk_nhds (h2.comp h3))
    refine ⟨mo cs (-(REDUCE.lam χ * ((θ₀ : ℂ) * Complex.I))) o, ?_⟩
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    constructor
    · obtain ⟨a, ha, hI⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hl
      have hm : Set.Ioo a θ₀ ∈ 𝓝[<] θ₀ := Ioo_mem_nhdsLT ha
      have h5 := Gt_side cs χ hM hT hF s hc (fun θ hθ => hI hθ) hm (lim c hc _ nhdsWithin_le_nhds hl ho)
      filter_upwards [hm] with θ hθ d hd h6
      rw [← h5 θ hθ]; exact Gt_perm cs χ hM hT s θ hd hc h6 (hI hθ)
    · obtain ⟨b, hb, hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hr
      have hm : Set.Ioo θ₀ b ∈ 𝓝[>] θ₀ := Ioo_mem_nhdsGT hb
      have h5 := Gt_side cs χ hM hT hF s hc' (fun θ hθ => hI hθ) hm (lim c' hc' _ nhdsWithin_le_nhds hr ho')
      filter_upwards [hm] with θ hθ d hd h6
      rw [← h5 θ hθ]; exact Gt_perm cs χ hM hT s θ hd hc' h6 (hI hθ)

include hM hT hF in
/-- on the good set the value does not depend on the time -/
theorem Gt_all {s : CS χ} (hs : s ∈ GD cs χ act) : ∃ x, ∀ θ, Val cs χ Γ act s θ x := by
  choose o ho using Gt_wall cs χ hM hT hF hs
  have hlc : IsLocallyConstant o := (IsLocallyConstant.iff_eventually_eq _).2 fun θ₀ => by
    have h1 := eventually_eventually_nhdsWithin.2 (ho θ₀)
    have h2 : ∀ᶠ θ₁ in 𝓝 θ₀, θ₁ ≠ θ₀ → ∀ᶠ θ in 𝓝[≠] θ₀, Val cs χ Γ act s θ (o θ₀) := Eventually.of_forall fun _ _ => ho θ₀
    have h3 : ∀ᶠ θ₁ in 𝓝 θ₀, θ₁ ∈ ({θ₀}ᶜ : Set ℝ) → ∀ᶠ θ in 𝓝 θ₁, θ ∈ ({θ₀}ᶜ : Set ℝ) → Val cs χ Γ act s θ (o θ₀) :=
      (eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 (ho θ₀))).mono fun θ₁ h _ => h
    filter_upwards [h3] with θ₁ h4
    by_cases he : θ₁ = θ₀
    · rw [he]
    · have h5 : ∀ᶠ θ in 𝓝 θ₁, Val cs χ Γ act s θ (o θ₀) := by
        filter_upwards [h4 he, isOpen_compl_singleton.mem_nhds (show θ₁ ∈ ({θ₀}ᶜ : Set ℝ) from he)] with θ h6 h7 using h6 h7
      obtain ⟨θ, h6, h7, c, hc, h8⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and ((ho θ₁).and (ev_tube cs χ hM hF hs θ₁))).exists
      rw [← h7 c hc h8, h6 c hc h8]
  refine ⟨o 0, fun θ c hc h => ?_⟩
  obtain ⟨θ', h1, h2, h3⟩ := ((ho θ).and (((rot_tube cs χ hF s θ h).filter_mono nhdsWithin_le_nhds).and ((Gt_loc cs χ hM hT hF s θ hc h).filter_mono nhdsWithin_le_nhds))).exists
  rw [← h3, h1 c hc h2, hlc.apply_eq_of_preconnectedSpace θ 0]

include hM hT hF in
theorem Gt_cont {s : CS χ} {θ : ℝ} {c : B → B →₀ ℝ} (hc : Lists χ c) (h : (rot act θ s).1 ∈ Tube χ c) : ContinuousAt (fun s' => Gt cs χ Γ act θ c s') s := by
  have h1 : ContinuousAt (Γ c) (wq χ c (rot act θ s).1) := (hT.cont c hc).continuousAt (HP_open.mem_nhds h)
  have h2 : Continuous fun s' : CS χ => wq χ c (rot act θ s').1 := (wqH cs χ hM hc).continuous.comp (continuous_subtype_val.comp (rotH cs χ hF θ).continuous)
  have h3 : Continuous fun x : Orb cs => mo cs (-(REDUCE.lam χ * ((θ : ℂ) * Complex.I))) x := (mo_cont cs).comp (continuous_const.prodMk continuous_id)
  exact h3.continuousAt.comp (ContinuousAt.comp (f := fun s' : CS χ => wq χ c (rot act θ s').1) h1 h2.continuousAt)

include hM hT hF in
/-- **the value at `s` does not depend on the time and the cluster, for every `s`** -/
theorem Gt_eq (s : CS χ) {θ θ' : ℝ} {c c' : B → B →₀ ℝ} (hc : Lists χ c) (hc' : Lists χ c') (h : (rot act θ s).1 ∈ Tube χ c) (h' : (rot act θ' s).1 ∈ Tube χ c') :
    Gt cs χ Γ act θ c s = Gt cs χ Γ act θ' c' s := by
  have : T2Space (Orb cs) := (CLMAXI.orb_top hM χ).2.2
  have hne : (𝓝[GD cs χ act] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (GD_dense cs χ hM hF s)
  refine tendsto_nhds_unique (((Gt_cont cs χ hM hT hF hc h).tendsto.mono_left (nhdsWithin_le_nhds (s := GD cs χ act))).congr' ?_) ((Gt_cont cs χ hM hT hF hc' h').tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [(near_tube cs χ hF h).filter_mono nhdsWithin_le_nhds, (near_tube cs χ hF h').filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s' h1 h2 h3
  obtain ⟨x, hx⟩ := Gt_all cs χ hM hT hF h3
  rw [hx θ c hc h1, hx θ' c' hc' h2]

include hM hT hF in
/-- **the glued map** -/
theorem glue : ∃ G : CS χ → Orb cs, ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s := by
  have h : ∀ s : CS χ, ∃ x, ∀ θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → x = Gt cs χ Γ act θ c s := fun s => by
    obtain ⟨c, hc, h⟩ := small cs χ hM hF s
    obtain ⟨θ, h1⟩ := h.exists
    exact ⟨_, fun θ' c' hc' h' => Gt_eq cs χ hM hT hF s hc hc' h1 h'⟩
  choose G hG using h
  exact ⟨G, hG⟩

include hM hT hF in
theorem glue_flat {G : CS χ → Orb cs} (hG : ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s) : IsFlat cs χ G := by
  constructor
  · rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨c, hc, h⟩ := small cs χ hM hF s
    obtain ⟨θ, h1⟩ := h.exists
    refine (Gt_cont cs χ hM hT hF hc h1).congr ?_
    filter_upwards [near_tube cs χ hF h1] with s' h2
    exact (hG s' θ c hc h2).symm
  · intro s α e hα he
    obtain ⟨c, hc, h⟩ := small cs χ hM hF s
    obtain ⟨θ, h1⟩ := h.exists
    set m : ℂ := REDUCE.lam χ * ((θ : ℂ) * Complex.I) with hm
    let v : Reg cs → Reg cs := fun e' => ⟨mv cs m e'.1, reg_mv cs e'.2⟩
    have hv : Continuous v := ((mv_cont cs).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
    have hval : ∀ (s' : CS χ) (e' : Reg cs), (rot act θ s').1 ∈ Tube χ c → G s' = oc cs e' → Γ c (wq χ c (rot act θ s').1) = oc cs (v e') := by
      intro s' e' h2 h3
      rw [hG s' θ c hc h2] at h3
      have h4 := congrArg (mo cs m) h3
      unfold Gt at h4
      rw [← mo_add, add_neg_cancel, mo_zero, mo_oc] at h4
      exact h4
    obtain ⟨g, -, hfr, hev⟩ := hT.flat c hc _ h1 (v e) (hval s e h1 he)
    obtain ⟨act₀, hF₀, hlin, -, -⟩ := flow_main cs χ hM (J_S cs χ hM)
    have hact : act = act₀ := flow_unique (w := wH cs χ hM) (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) hF hF₀
    subst hact
    obtain ⟨L, hL⟩ := hlin ((θ : ℂ) * Complex.I) α (⟨c, hc⟩, Finset.univ) s hα (by
      have : (rot act θ s).1 ∈ Ut χ (⟨c, hc⟩, Finset.univ) := by rw [← tube_Ut cs χ hM hc]; exact h1
      exact this)
    refine ⟨fun z => L.symm (g (Complex.exp m • z)), hα, he, frame_scale (vc_mv cs m e.1) hfr L.symm, ?_⟩
    have t1 : Tendsto (fun p : CS χ × Reg cs => (wq χ c (rot act θ p.1).1, v p.2)) (𝓝 (s, e)) (𝓝 (wq χ c (rot act θ s).1, v e)) := by
      have : Continuous fun p : CS χ × Reg cs => (wq χ c (rot act θ p.1).1, v p.2) :=
        (((wqH cs χ hM hc).continuous.comp (continuous_subtype_val.comp (rotH cs χ hF θ).continuous)).comp continuous_fst).prodMk (hv.comp continuous_snd)
      exact this.tendsto (s, e)
    filter_upwards [t1.eventually hev, (continuous_fst.tendsto (s, e)).eventually hL, (continuous_fst.tendsto (s, e)).eventually (near_tube cs χ hF h1)] with p h2 h3 h4 h5
    have h6 : g (vc cs (v p.2).1) = wq χ c (rot act θ p.1).1 := h2 (hval p.1 p.2 h4 h5)
    have h7 : vc cs (v p.2).1 = Complex.exp m • vc cs p.2.1 := vc_mv cs m _
    have h8 : wm χ (⟨c, hc⟩, Finset.univ) (rot act θ p.1).1 = L (wm χ α p.1.1) := h3
    rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h4)] at h8
    show _ = L.symm (g (Complex.exp m • vc cs p.2.1))
    rw [← h7, h6, h8, LinearEquiv.symm_apply_apply]

include hM hT hF in
theorem glue_real {G : CS χ → Orb cs} (hG : ∀ s θ c, Lists χ c → (rot act θ s).1 ∈ Tube χ c → G s = Gt cs χ Γ act θ c s) : RealAt cs χ R G := by
  obtain ⟨c, w, e, g, hc, hw, ⟨h1, h2, h3⟩, h4⟩ := hT.real
  have hz := (wqH cs χ hM hc).apply_symm_apply w
  have hz' : wq χ c ((wqH cs χ hM hc).symm w) = w := hz
  have hzT : (wqH cs χ hM hc).symm w ∈ Tube χ c := fun i => by rw [hz']; exact hw i
  let s : CS χ := ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc hzT⟩
  have hG0 : ∀ s' : CS χ, s'.1 ∈ Tube χ c → G s' = Γ c (wq χ c s'.1) := fun s' h => by
    rw [hG s' 0 c hc (by rw [rot_zero cs χ hF]; exact h), Gt_zero cs χ hF]
  refine ⟨s, (⟨c, hc⟩, Finset.univ), e, g, ⟨by rw [← tube_Ut cs χ hM hc]; exact hzT, ?_, h2, ?_⟩, h4⟩
  · rw [hG0 s hzT]; show Γ c (wq χ c ((wqH cs χ hM hc).symm w)) = _; rw [hz', h1]
  · have t1 : Tendsto (fun p : CS χ × Reg cs => (wq χ c p.1.1, p.2)) (𝓝 (s, e)) (𝓝 (w, e)) := by
      have : Continuous fun p : CS χ × Reg cs => (wq χ c p.1.1, p.2) := ((wqH cs χ hM hc).continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
      have h5 := this.tendsto (s, e)
      rwa [show (wq χ c s.1, e) = (w, e) from Prod.ext hz' rfl] at h5
    have t2 : ∀ᶠ p : CS χ × Reg cs in 𝓝 (s, e), p.1.1 ∈ Tube χ c := (continuous_subtype_val.comp continuous_fst).continuousAt.eventually ((tube_open cs χ c).mem_nhds hzT)
    filter_upwards [t1.eventually h3, t2] with p h5 h6 h7
    rw [hG0 p.1 h6] at h7
    rw [wm_cone cs χ hM hc _ (tube_cone cs χ hM hc h6), h5 h7]

end Tube

section Fibre

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} (hM : IsIrreducible M)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs}

include hM in
/-- the glued map -/
theorem glued (hT : IsTube0 cs χ R Γ) : ∃ G : CS χ → Orb cs, IsFlat cs χ G ∧ RealAt cs χ R G ∧ ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1) := by
  obtain ⟨act, hF, -, -, -⟩ := flow_main cs χ hM (J_S cs χ hM)
  obtain ⟨G, hG⟩ := glue cs χ hM hT hF
  refine ⟨G, glue_flat cs χ hM hT hF hG, glue_real cs χ hM hT hF hG, fun c hc s h => ?_⟩
  rw [hG s 0 c hc (by rw [rot_zero cs χ hF]; exact h), Gt_zero cs χ hF]

variable {G : CS χ → Orb cs} (hGc : Continuous G) (hG : ∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1))

/-- the point of the tube of `c` with the coordinates `w` -/
noncomputable def pt {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) : CS χ := ⟨(wqH cs χ hM hc).symm w, tube_CS cs χ hc (pt_tube cs χ hM hc hw)⟩

theorem pt_wq {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) : wq χ c (pt hM hc hw).1 = w := (wqH cs χ hM hc).apply_symm_apply w

theorem pt_mem {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) : (pt hM hc hw).1 ∈ Tube χ c := pt_tube cs χ hM hc hw

include hM in
theorem wq_inj {c : B → B →₀ ℝ} (hc : Lists χ c) {s s' : CS χ} (h : wq χ c s.1 = wq χ c s'.1) : s = s' := Subtype.ext ((wqH cs χ hM hc).injective h)

include hG in
theorem G_pt {c : B → B →₀ ℝ} (hc : Lists χ c) {w : B → ℂ} (hw : w ∈ HP B) : G (pt hM hc hw) = Γ c w := by
  rw [hG c hc _ (pt_mem hM hc hw), pt_wq]

include hM hGc hG in
/-- `G(s)` is the limit value of `Γ_d` at the coordinates of `s`, for each cluster `d` -/
theorem glim {d : B → B →₀ ℝ} (hd : Lists χ d) (s : CS χ) : Tendsto (Γ d) (𝓝[HP B] (wq χ d s.1)) (𝓝 (G s)) := by
  refine (GG_lim cs χ hM (G s) hGc hd s).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [GG_eq cs χ hM _ G hd hw]
  exact G_pt hM hG hd hw

/-- the points of the closed half-planes are limits of points of the open half-planes -/
theorem HP_ne {w : B → ℂ} (hw : ∀ i, w i ∈ Hhalf) : (𝓝[HP B] w).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h1 : Continuous fun t : ℝ => (fun i => w i + (t : ℂ) * Complex.I : B → ℂ) := by fun_prop
  have h2 := h1.tendsto 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
  refine mem_closure_of_tendsto (h2.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht i
  have ht' : (0 : ℝ) < t := ht
  have h3 : 0 ≤ (w i).im := Complex.arg_nonneg_iff.1 (hw i).2.1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  linarith

include hM hGc hG in
/-- (T3a) gives a fibre with one point -/
theorem one_of (h : OneFibre χ Γ) : ∃ u, ∀ s s' : CS χ, G s = u → G s' = u → s = s' := by
  obtain ⟨c, w, hc, hw, h⟩ := h
  have key : ∀ s, G s = Γ c w → s = pt hM hc hw := fun s hs => by
    obtain ⟨d, hd, h1⟩ := s.2
    have h2 := glim hM hGc hG hd s
    rw [hs] at h2
    obtain ⟨e, rfl, h3⟩ := h d hd (wq χ d s.1) h1 h2
    refine wq_inj hM hd (h3.trans ?_)
    rw [wq_perm cs χ hM hc, pt_wq]
  exact ⟨Γ c w, fun s s' h1 h2 => (key s h1).trans (key s' h2).symm⟩

include hM hGc hG in
/-- (T3b) gives a fibre with one point -/
theorem one_of_open (hGo : IsOpenMap G) (h : OpenFibre χ Γ) : ∃ u, ∀ s s' : CS χ, G s = u → G s' = u → s = s' := by
  obtain ⟨c, w, hc, hw, h⟩ := h
  have key : ∀ s, G s = Γ c w → s = pt hM hc hw := fun s hs => by
    by_contra hne
    obtain ⟨V, V0, hV, hV0, hsV, hsV0, hd⟩ := t2_separation hne
    have hcw : Tendsto (fun s : CS χ => wq χ c s.1) (𝓝 (pt hM hc hw)) (𝓝 w) := by
      have := ((wqH cs χ hM hc).continuous.comp continuous_subtype_val).tendsto (pt hM hc hw)
      rwa [show ((wqH cs χ hM hc) ∘ Subtype.val) (pt hM hc hw) = w from pt_wq hM hc hw] at this
    have h1 : ∀ᶠ s0 in 𝓝 (pt hM hc hw), s0 ∈ V0 ∧ s0.1 ∈ Tube χ c ∧ ∀ d, Lists χ d → ∀ w' ∈ HP B, Γ d w' = Γ c (wq χ c s0.1) → ∃ e : Equiv.Perm B, d = c ∘ e ∧ w' = wq χ c s0.1 ∘ e :=
      Filter.Eventually.and (hV0.mem_nhds hsV0) (Filter.Eventually.and (continuous_subtype_val.continuousAt.eventually ((tube_open cs χ c).mem_nhds (pt_mem hM hc hw))) (hcw.eventually h))
    have h2 := hGo.image_mem_nhds h1
    rw [G_pt hM hG hc hw, ← hs] at h2
    have h3 : ∀ᶠ s' in 𝓝 s, s' ∈ V ∧ G s' ∈ G '' _ := Filter.Eventually.and (hV.mem_nhds hsV) (hGc.continuousAt.eventually h2)
    rw [nhds_subtype_eq_comap] at h3
    obtain ⟨U, hU, hUp⟩ := mem_comap.1 h3
    have h4 : Tendsto (fun y => (s.1.1, y)) (𝓝 s.1.2) (𝓝 s.1) := (Continuous.prodMk_right s.1.1).tendsto s.1.2
    obtain ⟨d, hdl, y, hy, hyd⟩ := CLMAXI.opn_dense cs χ hM s.1.2 (h4 hU)
    have hyT : (s.1.1, y) ∈ Tube χ d := (mem_Tube cs χ).2 hyd
    let s' : CS χ := ⟨(s.1.1, y), tube_CS cs χ hdl hyT⟩
    obtain ⟨h5, s0, ⟨h6, h7, h8⟩, h9⟩ := hUp (show s' ∈ Subtype.val ⁻¹' U from hy)
    rw [hG c hc s0 h7, hG d hdl s' hyT] at h9
    obtain ⟨e, rfl, h10⟩ := h8 d hdl _ hyT h9.symm
    have h11 : s' = s0 := wq_inj hM hdl (h10.trans (wq_perm cs χ hM hc e _).symm)
    exact Set.disjoint_left.1 hd h5 (by rw [h11]; exact h6)
  exact ⟨Γ c w, fun s s' h1 h2 => (key s h1).trans (key s' h2).symm⟩

include hM hG in
/-- an injective glued map gives (T3) -/
theorem inj_T3 (hi : Function.Injective G) : ∀ c d, Lists χ c → Lists χ d → ∀ w ∈ HP B, ∀ w' ∈ HP B, Γ c w = Γ d w' → ∃ e : Equiv.Perm B, d = c ∘ e ∧ w' = w ∘ e := by
  intro c d hc hd w hw w' hw' h
  rw [← G_pt hM hG hc hw, ← G_pt hM hG hd hw'] at h
  have h1 := hi h
  obtain ⟨e, rfl⟩ := tube_perm cs χ hM hc hd (pt_mem hM hc hw) (by rw [h1]; exact pt_mem hM hd hw')
  refine ⟨e, rfl, ?_⟩
  rw [← pt_wq hM hd hw', ← h1, wq_perm cs χ hM hc, pt_wq]

include hM hGc hG in
/-- an injective glued map gives (T3a) -/
theorem inj_one [T2Space (Orb cs)] (hi : Function.Injective G) : OneFibre χ Γ := by
  have hw : (fun _ => Complex.I : B → ℂ) ∈ HP B := fun i => by simp
  have hc := lists_O cs χ
  refine ⟨O, _, hc, hw, fun d hd w' hw' h => ?_⟩
  have hwz : wq χ d ((wqH cs χ hM hd).symm w') = w' := (wqH cs χ hM hd).apply_symm_apply w'
  let s' : CS χ := ⟨(wqH cs χ hM hd).symm w', d, hd, fun i => by
    have h0 : wq χ d ((wqH cs χ hM hd).symm w') i ∈ Hhalf := by rw [hwz]; exact hw' i
    exact h0⟩
  have h1 := glim hM hGc hG hd s'
  rw [show wq χ d s'.1 = w' from hwz] at h1
  have := HP_ne hw'
  have h2 := tendsto_nhds_unique h1 h
  rw [← G_pt hM hG hc hw] at h2
  have h3 : s' = pt hM hc hw := hi h2
  have h4 : s'.1 ∈ Tube χ O := by rw [h3]; exact pt_mem hM hc hw
  have h5 : s'.1.2.1 ∈ TTD χ d := cone_of_nonneg cs χ hM hd fun i => by
    rw [← wq_im, show wq χ d s'.1 = w' from hwz]; exact Complex.arg_nonneg_iff.1 (hw' i).2.1
  obtain ⟨e, he⟩ := perm_of_sub cs χ hc (d := d) fun i => h5.2 (lab hc i) (((tube_lab cs χ hM hc).1 h4 i).ne')
  have he' : d = O ∘ e.symm := by rw [he]; funext i; simp
  refine ⟨e.symm, he', ?_⟩
  rw [← show wq χ d s'.1 = w' from hwz, h3, he', wq_perm cs χ hM hc, pt_wq]

end Fibre

theorem unitProof_COVERTUBE : UNIT_COVERTUBE := by
  intro B W _ _ M _ _ cs hM hB χ
  obtain ⟨t1, t2, t3⟩ := CLMAXI.orb_top hM χ
  obtain ⟨m1, m2⟩ := CLCOVER.unitProof_CLCOVER B W M cs hM hB χ
  obtain ⟨n1, n2⟩ := (unitProof_REDUCE B W M cs hM χ).2.2 hB
  have t30 : ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsTube cs χ R Γ → IsTube0 cs χ R Γ := fun R Γ h => ⟨h.real, h.cont, h.flat, h.wall, h.perm⟩
  have t3b : ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsTube cs χ R Γ → OpenFibre χ Γ := fun R Γ h => by
    have hw : (fun _ => Complex.I : B → ℂ) ∈ HP B := fun i => by simp
    refine ⟨O, _, lists_O cs χ, hw, ?_⟩
    filter_upwards [HP_open.mem_nhds hw] with w₁ h1 d hd w' hw' h2
    exact h.inj O d (lists_O cs χ) hd w₁ h1 w' hw' h2.symm
  have key : ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Γ : (B → B →₀ ℝ) → (B → ℂ) → Orb cs), IsRealForm cs χ R → IsTube0 cs χ R Γ →
      (∃ G : C(CS χ, Orb cs), IsCoveringMap G ∧ Function.Surjective G ∧ (∀ c, Lists χ c → ∀ s : CS χ, s.1 ∈ Tube χ c → G s = Γ c (wq χ c s.1)) ∧
        ∀ (x : B →₀ ℝ) (s₀ : CS χ), CLSHEET.IsCh M x → (∀ e : Reg cs, e.1 = toVC cs (x, 0) → G s₀ = oc cs e) → CLSHEET.HalfClosed cs G x s₀ → IsTube cs χ R Γ) ∧ (IsTube cs χ R Γ ↔ OneFibre χ Γ) ∧ (IsTube cs χ R Γ ↔ OpenFibre χ Γ) := by
    intro R Γ hR hT
    obtain ⟨G, h1, h2, h3⟩ := glued hM hT
    obtain ⟨⟨h4, h5⟩, -, -⟩ := m1 R G hR h1 h2
    have a1 : (∃ u, ∀ s s' : CS χ, G s = u → G s' = u → s = s') → Function.Injective G := CLCOVER.cov_inj h4
    have a2 : Function.Injective G → IsTube cs χ R Γ := fun hi => ⟨hT.real, hT.cont, hT.flat, hT.wall, inj_T3 hM h3 hi, hT.perm⟩
    have a3 : OpenFibre χ Γ → Function.Injective G := fun h => a1 (one_of_open hM h1.1 h3 h4.isOpenMap h)
    exact ⟨⟨⟨G, h1.1⟩, h4, h5, h3, fun x s₀ hx hs₀ hH => a2 (CLSHEET.half_inj h4 h1.1 hx hs₀ hH)⟩, ⟨fun h => inj_one hM h1.1 h3 (a3 (t3b R Γ h)), fun h => a2 (a1 (one_of hM h1.1 h3 h))⟩, ⟨t3b R Γ, fun h => a2 (a3 h)⟩⟩
  refine ⟨fun R Γ hR hT => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key R Γ hR hT
    exact ⟨h1, h2, h3, fun h => n1 R Γ hR (h.elim h2.2 h3.2)⟩
  · rw [n2]
    exact ⟨fun ⟨R, Γ, hR, hT⟩ => ⟨R, Γ, hR, t30 R Γ hT, (key R Γ hR (t30 R Γ hT)).2.1.1 hT⟩, fun ⟨R, Γ, hR, hT, h⟩ => ⟨R, Γ, hR, (key R Γ hR hT).2.1.2 h⟩⟩
  · rw [n2]
    exact ⟨fun ⟨R, Γ, hR, hT⟩ => ⟨R, Γ, hR, t30 R Γ hT, t3b R Γ hT⟩, fun ⟨R, Γ, hR, hT, h⟩ => ⟨R, Γ, hR, (key R Γ hR hT).2.2.2 h⟩⟩

end COVERTUBE
