/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.RegkOf
public import Library.MilnorTools.UniqOfConvex
public import Library.MilnorTools.InAApply
public import Library.MilnorTools.PlaceVa
public import Library.MilnorTools.DomProd
public import Library.MilnorTools.TendsIff

@[expose] public section

/-!
# A seam coordinate extends from the tube to all regular points near a vertex

HAND PROOF. Let `v_i` be a vertex and `U` the product of the spaces of the components of the nodes without `i`, near `0`. A section `h` at a regular point `u` of `U` is a function that, together with the known coordinates, makes the coordinates of each facet of the star of `v_i` near `u` elements of the real form `R`.
(1) `ls`: a section exists at each regular point near `0`. Lift the points of `U` to the star of `v_i` at height 1 (`lift_ex`), and take one flat coordinate at a facet. The coordinates of the facet at the other vertices are in `R` by the maps to the components (`crd`).
(2) Two sections at one point differ by an element of `R` (`sc_diff`), and adding an element of `R` gives a section (`sc_add`). A section at `u` is a section near `u` (`sc_opn`). Two sections that agree at points near `u` agree near `u`, by analytic continuation (`sc_uniq`). In a fixed neighbourhood of `u` each germ of a section extends (`sc_ball`).
(3) If `g` is in the stabilizer of `v_i` and `h` is a section at `g u`, then `h ∘ g` is a section at `u` (`sc_equi`). This uses that the map from `U` commutes with this stabilizer near `0` (`equi_near`).
(4) `sc_ext`: on an open star-shaped set of good points a germ of a section extends to exactly one section.
(5) `pJ`, `pU`: the space of the parabolic subgroup without `i` is the product of the spaces of the components; the mirrors, the tube and the action correspond (`regU`, `ctU`, `act_pU`).
(6) `unitProof_GENI`: by (2) and (3) the sections satisfy the hypotheses of the general extension theorem `GEN.unitProof_GEN`, on an open convex invariant neighbourhood of `0` (`inv_nbd`). The given section on the tube agrees with its reflection at each wall by hypothesis. So the theorem gives one invariant function on all regular points of the neighbourhood that is a section and agrees with the given one on the tube.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace HOLM
end HOLM


set_option maxHeartbeats 1000000

section Part1

namespace REGKSEAM

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open HOLM (FlatCo)

open TUBE (Vx)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section RF

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- a finite real sum of elements of the real form, any index set -/
theorem rsum (hR : IsRealFormm cs χ m R) {e : Reg cs} {X : Type*} (S : Finset X) {g : X → (B → ℂ) → ℂ} (hg : ∀ a ∈ S, g a ∈ R e) (T : X → ℝ) : (fun z => ∑ a ∈ S, (T a : ℂ) * g a z) ∈ R e := by
  classical
  obtain ⟨q, -, hq⟩ := hR.1 e
  have hq := hq.self_of_nhds
  have : ∀ a, ∃ c : B → ℝ, a ∈ S → ∀ᶠ z in 𝓝 (vc cs e.1), g a z = ∑ i, (c i : ℂ) * q z i := fun a => by
    by_cases h : a ∈ S
    · obtain ⟨c, hc⟩ := (hq _).1 (hg a h); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using this
  refine (hq _).2 ⟨fun k => ∑ a ∈ S, T a * c a k, ?_⟩
  filter_upwards [(Filter.eventually_all_finset S).2 fun a ha => hc a ha] with z hz
  rw [Finset.sum_congr rfl fun a ha => by rw [hz a ha]]
  simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring

theorem rcongr (hR : IsRealFormm cs χ m R) {e : Reg cs} {f g : (B → ℂ) → ℂ} (hf : f ∈ R e) (h : g =ᶠ[𝓝 (vc cs e.1)] f) : g ∈ R e := VROT.r_cong hR hf h

theorem radd (hR : IsRealFormm cs χ m R) {e : Reg cs} {f g : (B → ℂ) → ℂ} (hf : f ∈ R e) (hg : g ∈ R e) : (fun z => f z + g z) ∈ R e :=
  rcongr hR (rsum hR (e := e) Finset.univ (g := fun b : Bool => if b then f else g) (fun b _ => by cases b <;> simp [hf, hg]) fun _ => 1) (Eventually.of_forall fun z => by simp)

theorem rsub (hR : IsRealFormm cs χ m R) {e : Reg cs} {f g : (B → ℂ) → ℂ} (hf : f ∈ R e) (hg : g ∈ R e) : (fun z => f z - g z) ∈ R e :=
  rcongr hR (rsum hR (e := e) Finset.univ (g := fun b : Bool => if b then f else g) (fun b _ => by cases b <;> simp [hf, hg]) fun b => if b then 1 else -1) (Eventually.of_forall fun z => by simp; ring)

theorem ropn (hR : IsRealFormm cs χ m R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : ∀ᶠ z in 𝓝 (vc cs e.1), ∀ e' : Reg cs, vc cs e'.1 = z → f ∈ R e' := by
  obtain ⟨q, -, hq⟩ := hR.1 e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds _).1 hf
  filter_upwards [CLRFUNIQ.vc_nhds cs e hq, hc.eventually_nhds] with z h1 h2 e' he'
  exact (h1 e' he' f).2 ⟨c, by rw [he']; exact h2⟩

theorem ran (hR : IsRealFormm cs χ m R) {e : Reg cs} {f : (B → ℂ) → ℂ} (hf : f ∈ R e) : AnalyticAt ℂ f (vc cs e.1) := by
  obtain ⟨q, h1, hq⟩ := hR.1 e
  obtain ⟨c, hc⟩ := (hq.self_of_nhds _).1 hf
  exact (Finset.analyticAt_fun_sum Finset.univ fun k _ => analyticAt_const.mul (h1.1 k).1).congr (EventuallyEq.symm hc)

end RF

section Sec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

include hP in
theorem fp_cont : Continuous fun u : US P => fp cs Φ u := continuous_pi fun c =>
  (TV (pcs cs (P c))).symm.continuous.comp ((Φ c).continuous.comp ((vcH (pcs cs (P c))).symm.continuous.comp (continuous_apply c)))

theorem urg_open : IsOpen {u : US P | URg cs u} := by
  have e : {u : US P | URg cs u} = ⋂ c, ⋂ b ∈ RR (pcs cs (P c)), {u | pr (F13.restrictMatrix M (P c)) b (u c) ≠ 0} := by ext u; simp [URg]
  rw [e]
  refine isOpen_iInter_of_finite fun c => (Finset.finite_toSet _).isOpen_biInter fun b _ => ?_
  exact isOpen_ne_fun ((CLFOLDOPP.pr (F13.restrictMatrix M (P c)) b).continuous.comp (continuous_apply c)) continuous_const

/-- the facts at a regular point `u` near `0` -/
structure Gd (cs : CoxeterSystem M W) (R : Reg cs → Set ((B → ℂ) → ℂ)) (R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)) (p : ∀ c, (B → ℂ) → P c → ℂ) (ξ : US P → B → ℂ) (u : US P) : Prop where
  reg : URg cs u
  x : ∃ x : Reg cs, vc cs x.1 = ξ u
  sec : ∀ᶠ u' in 𝓝 u, ∀ c, p c (ξ u') = u' c
  pull : ∀ e : Reg cs, vc cs e.1 = ξ u → ∀ c, ∀ e' : Reg (pcs cs (P c)), vc (pcs cs (P c)) e'.1 = u c → ∀ f ∈ R' c e', (fun y => f (p c y)) ∈ R e
  an : AnalyticAt ℂ ξ u

theorem gd_near (hm : 1 ≤ m) (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) (hP : Comps M {i} P) : ∀ᶠ u in 𝓝 (0 : US P), URg cs u → Gd cs R R' p ξ u := by
  have hc : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  filter_upwards [hξ.sec.eventually_nhds, hξ.an.eventually_analyticAt, hc.eventually L.pull, hc.eventually (TAUG.reg_near hP L hm)] with u h1 h2 h3 h4 hu
  have e : (fun c => p c (ξ u)) = u := funext h1.self_of_nhds
  exact ⟨hu, TAUG.reg_ex (cs := cs) ((TAUG.rg_iff hm).1 (h4.2 (by rw [e]; exact hu))), h1, fun e he c e' he' => h3 e he c e' (by rw [he']; exact (h1.self_of_nhds c).symm), h2⟩

/-- the facets at the points near `u` are at `u` -/
theorem near_at (u : US P) : ∀ᶠ u' in 𝓝 u, ∀ A, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → AtL χ hm2 hP hs κ τ A (fp cs Φ u) := by
  have : ∀ c, ∀ᶠ u' in 𝓝 u, ∀ A B, (QQ c).At (fp cs Φ u' c) A B → (QQ c).At (fp cs Φ u c) A B := fun c =>
    (((continuous_apply c).comp (fp_cont hP (Φ := Φ))).tendsto u).eventually (PM.near (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).1 (crd_all (hP.irr c) (pchi χ (P c)) hm2 (hs c)).2.1 _)
  filter_upwards [eventually_all.2 this] with u' h A hA c
  obtain ⟨B', hB⟩ := hA c; exact ⟨B', h c _ _ hB⟩

include hF hW in
/-- the lift of the points of `U` to the star of `v_i`, at the height `1` of the fibre -/
theorem lift_ex : ∃ ζ : US P → (B →₀ ℝ) × (B →₀ ℝ), Continuous ζ ∧ ∀ u, 0 < psiV χ st m (ζ u) (vt χ st m i 1) ∧ (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c (ζ u) = fp cs Φ u c) ∧
    ∀ A A', (PP).At (ζ u) A A' → (PP).QA A (ζ u) (vt χ st m i 1) = 1 + Complex.I * tt hM χ hm2 hst hP hs κ τ A (fp cs Φ u) := by
  obtain ⟨y, s, hy, hy2, ht, hs1, hs2, hs3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  have h1 : ∀ u : US P, 0 < ((fp cs Φ u, (1 : ℂ)) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ).2.re := fun u => by simp
  refine ⟨fun u => s (fp cs Φ u, 1), hs1.comp_continuous ((fp_cont hP).prodMk continuous_const) h1, fun u => ⟨(hs2 _ (h1 u)).1, (hs2 _ (h1 u)).2.1, fun A A' h => ?_⟩⟩
  have := (hy2 _ (hs2 _ (h1 u)).1).2 A A' h
  rw [this, (hs2 _ (h1 u)).2.2, funext (hs2 _ (h1 u)).2.1]; rfl

include hF hW in
/-- each point is in the closed star of a facet -/
theorem cov (u : US P) : ∃ A ∈ (PP).F, vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u) := by
  obtain ⟨ζ, -, h⟩ := lift_ex hM χ hm2 hst hP hs hF hW (Φ := Φ)
  obtain ⟨A, A', hA⟩ := (PP).at_ex (ζ u)
  obtain ⟨h1, h2, -⟩ := h u
  have hv : vt χ st m i 1 ∈ A := by by_contra hn; exact h1.ne' (hA.2.1 _ hn)
  refine ⟨A, ((PP).lkF hA.1).1, hv, fun c => ?_⟩
  have := (pz_at hM χ hm2 hst hP hs hF hW 1 c h1 hA).2.1
  rwa [h2 c] at this

include hF hW in
/-- **ONE COORDINATE**: near a regular point `u` the flat coordinate at each vertex `a ≠ v_i` of a facet `A` of the star is, in the coordinates of the system, an element of `R` -/
theorem crd (hm : 1 ≤ m) (hS : Small cs χ m st s' R' Φ) {u : US P} (G : Gd cs R R' p ξ u) {x : Reg cs} (hx : vc cs x.1 = ξ u) {A : Finset Cl} (hA : A ∈ (PP).F) (hv : vt χ st m i 1 ∈ A) (hAu : AtL χ hm2 hP hs κ τ A (fp cs Φ u)) {a : Cl} (ha : a ∈ A) (hav : a ≠ vt χ st m i 1) :
    ∃ g ∈ R x, ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → ∀ w, 0 < psiV χ st m w (vt χ st m i 1) → (∀ c, pz hM χ hm2 hst hP hs hF hW 1 c w = fp cs Φ u' c) → (∃ A', (PP).At w A A') → (PP).QA A w a = g (ξ u') := by
  obtain ⟨c, x', hx', ek⟩ := lnk_sur hM χ hm2 hst hP hs hF hA hv ha hav
  have hA'F := (lnk_ok hM χ hm2 hst hP hs hF hW 1 c).fac A hA hv
  obtain ⟨C', y', f', hA'⟩ := fcs_ex (hP.irr c) (pchi χ (P c)) hm (hs c) ((mem_Fs (hP.irr c) (pchi χ (P c)) hm (hs c)).1 hA'F)
  obtain ⟨xl, hxl⟩ := enu_ex (hP.irr c) (pchi χ (P c)) hm (hs c) hA'.clu
  have hl' := STARM.lst_vt (pchi χ (P c)) (hP.irr c) (hs c) hA' hxl
  obtain ⟨j, hj⟩ := (hl'.2 x').1 hx'
  obtain ⟨e, he⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u c) (G.reg c)
  have hfl : ∀ u' : US P, ∀ e' : Reg (pcs cs (P c)), vc (pcs cs (P c)) e'.1 = u' c → AtL χ hm2 hP hs κ τ A (fp cs Φ u') →
      FlatCo (pcs cs (P c)) (pchi χ (P c)) (s' c) m C' y' (lnk χ hm2 hP hs i κ τ 1 c A : Set (Vx (P c))) xl (Φ c e'.1) fun l => (QQ c).QA (lnk χ hm2 hP hs i κ τ 1 c A) (fp cs Φ u' c) (STARM.vt (pchi χ (P c)) (s' c) m xl y' l) := fun u' e' he' h => by
    have e1 : (toVC (pcs cs (P c))).symm (Φ c e'.1) = fp cs Φ u' c := by
      unfold fp; rw [← he']; congr 2; exact ((vcH (pcs cs (P c))).symm_apply_apply e'.1).symm
    exact (co_iff (hP.irr c) (pchi χ (P c)) hm2 (hs c) hA' hxl _ _).2 ⟨by rw [e1]; exact h c, fun l => by rw [e1]⟩
  obtain ⟨g, -, g2, g3⟩ := hS.perR c e C' y' f' _ xl hA' hxl ⟨_, hfl u e he hAu⟩
  refine ⟨_, G.pull x hx c e he _ (g2 j), ?_⟩
  have h4 := CLRFUNIQ.vc_nhds (pcs cs (P c)) e g3
  rw [he] at h4
  filter_upwards [((continuous_apply c).tendsto u).eventually h4, urg_open.mem_nhds G.reg, G.sec] with u' k1 k2 k3 k4 w w1 w2 w3
  obtain ⟨A', w3⟩ := w3
  obtain ⟨e', he'⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u' c) (k2 c)
  have k5 := congrFun (k1 e' he' _ (hfl u' e' he' k4)) j
  have k6 := (pz_at hM χ hm2 hst hP hs hF hW 1 c w1 w3).2.2 x' hx'
  show _ = g (p c (ξ u')) j
  rw [k3 c, ← he', ← k5, hj, ← ek, ← k6, w2 c]

include hF hW in
/-- **(LS) A SECTION EXISTS AT EACH REGULAR POINT NEAR `0`** -/
theorem ls (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {u : US P} (G : Gd cs R R' p ξ u) : ∃ h, SC u h := by
  classical
  obtain ⟨ζ, hζ, hζ2⟩ := lift_ex hM χ hm2 hst hP hs hF hW (Φ := Φ)
  obtain ⟨x, hx⟩ := G.x
  have c1 := (crd_all hM χ hm2 hst).1
  have c2 := (crd_all hM χ hm2 hst).2.1
  have hreg : toVC cs (ζ u) ∈ Reg cs := by
    refine (reg_fan hM χ hm2 hst hP hs hF hW 1 (by rw [LinearEquiv.symm_apply_apply]; exact (hζ2 u).1)).2 fun c => ?_
    rw [LinearEquiv.symm_apply_apply, (hζ2 u).2.1 c]
    obtain ⟨e, he⟩ := TAUG.reg_ex (cs := pcs cs (P c)) (z := u c) (G.reg c)
    unfold fp
    rw [LinearEquiv.apply_symm_apply, ← he, show (vcH (pcs cs (P c))).symm (vc (pcs cs (P c)) e.1) = e.1 from (vcH (pcs cs (P c))).symm_apply_apply e.1]
    exact fun w hw h => e.2 w hw ((Φ c).injective (by rw [(hS.hol c).2.1]; exact h))
  have hO : (PP).Off (ζ u) := (COVERM.reg_off hM χ hm2 hst _).1 hreg
  obtain ⟨As, Bs, hsAt⟩ := (PP).at_ex (ζ u)
  have hvs : vt χ st m i 1 ∈ As := by by_contra hn; exact (hζ2 u).1.ne' (hsAt.2.1 _ hn)
  have hcont : Continuous fun u' => 1 - (PP).QF As Bs (ζ u') ⟨_, hvs⟩ := continuous_const.sub ((continuous_apply _).comp ((PM.QF_cont c1 c2 As Bs).comp hζ))
  refine ⟨fun u' => 1 - (PP).QF As Bs (ζ u') ⟨_, hvs⟩, Eventually.of_forall fun u' => hcont.continuousAt, x, hx, fun A hA hv hAu => ?_⟩
  have hat : ∀ u', AtL χ hm2 hP hs κ τ A (fp cs Φ u') → ∃ A', (PP).At (ζ u') A A' := fun u' h => at_of_lnk hM χ hm2 hst hP hs hF hW 1 (hζ2 u').1 hA hv fun c => by rw [(hζ2 u').2.1 c]; exact h c
  obtain ⟨A₁, hat1⟩ := hat u hAu
  obtain ⟨T, hT⟩ := qf_u hO hsAt hat1 hvs hv
  have : ∀ a : Cl, ∃ g : (B → ℂ) → ℂ, a ∈ A.erase (vt χ st m i 1) → g ∈ R x ∧ ∀ᶠ u' in 𝓝 u, AtL χ hm2 hP hs κ τ A (fp cs Φ u') → (PP).QA A (ζ u') a = g (ξ u') := fun a => by
    by_cases ha : a ∈ A.erase (vt χ st m i 1)
    · obtain ⟨g, g1, g2⟩ := crd hM χ hm2 hst hP hs hF hW hm hS G hx hA hv hAu (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
      exact ⟨g, fun _ => ⟨g1, g2.mono fun u' h h' => h h' _ (hζ2 u').1 (hζ2 u').2.1 (hat u' h')⟩⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose g hg using this
  refine ⟨_, rsum hR (A.erase (vt χ st m i 1)) (fun a ha => (hg a ha).1) fun a => -T a, ?_⟩
  filter_upwards [(Filter.eventually_all_finset _).2 fun a ha => (hg a ha).2, (hζ.tendsto u).eventually (PM.near (P := PP) c1 c2 (ζ u))] with u' k1 k2 k3
  obtain ⟨A₂, hat2⟩ := hat u' k3
  rw [hT _ A₂ (k2 _ _ hat2) hat2, (hζ2 u').2.2 A A₂ hat2, Finset.sum_congr rfl fun a ha => by rw [k1 a ha k3]]
  simp only [Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
  ring

end Sec

end REGKSEAM

end Part1

section Part2

namespace REGKSEAM

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open HOLM (FlatCo)

open TUBE (Vx)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Sec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

theorem acomp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] {f : F → G} {g : E → F} {x : E} (h1 : AnalyticAt ℂ f (g x)) (h2 : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun y => f (g y)) x := AnalyticAt.comp h1 h2

theorem sc_germ {u : US P} {h h' : US P → ℂ} (e : h =ᶠ[𝓝 u] h') (H : SC u h) : SC u h' := by
  obtain ⟨h1, x, hx, h2⟩ := H
  refine ⟨?_, x, hx, fun A hA hv hAu => ?_⟩
  · filter_upwards [h1, e.eventuallyEq_nhds] with u' k1 k2
    exact k1.congr k2
  · obtain ⟨g, hg, k⟩ := h2 A hA hv hAu
    exact ⟨g, hg, by filter_upwards [k, e] with u' k1 k2 k3; rw [← k2]; exact k1 k3⟩

theorem sc_add (hR : IsRealFormm cs χ m R) {u : US P} (G : Gd cs R R' p ξ u) {h : US P → ℂ} (H : SC u h) {x : Reg cs} (hx : vc cs x.1 = ξ u) {f : (B → ℂ) → ℂ} (hf : f ∈ R x) : SC u fun u' => h u' + f (ξ u') := by
  obtain ⟨h1, x', hx', h2⟩ := H
  obtain rfl : x' = x := TAUG.vc_inj (hx'.trans hx.symm)
  have hfa : AnalyticAt ℂ (fun u' => f (ξ u')) u := acomp (by rw [← hx]; exact ran hR hf) G.an
  refine ⟨?_, x', hx, fun A hA hv hAu => ?_⟩
  · filter_upwards [h1, hfa.eventually_analyticAt] with u' k1 k2
    exact k1.add k2.continuousAt
  · obtain ⟨g, hg, k⟩ := h2 A hA hv hAu
    refine ⟨_, radd hR hg hf, by filter_upwards [k] with u' k1 k2; rw [← k1 k2]; ring⟩

include hF hW in
/-- **(AFF)** two sections at `u` differ by an element of `R` -/
theorem sc_diff (hR : IsRealFormm cs χ m R) {u : US P} (G : Gd cs R R' p ξ u) {h h' : US P → ℂ} (H : SC u h) (H' : SC u h') {x : Reg cs} (hx : vc cs x.1 = ξ u) : ∃ f ∈ R x, ∀ᶠ u' in 𝓝 u, h u' = h' u' + f (ξ u') := by
  classical
  obtain ⟨h1, x', hx', h2⟩ := H
  obtain rfl : x' = x := TAUG.vc_inj (hx'.trans hx.symm)
  obtain ⟨h1', x'', hx'', h2'⟩ := H'
  obtain rfl : x'' = x' := TAUG.vc_inj (hx''.trans hx'.symm)
  let I := {A : Finset Cl // A ∈ (PP).F ∧ vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u)}
  haveI : Finite I := Finite.of_injective (fun A : I => (⟨A.1, A.2.1⟩ : (PP).F)) fun A A' h => Subtype.ext (Subtype.mk.inj h)
  choose g hg k using fun A : I => h2 A.1 A.2.1 A.2.2.1 A.2.2.2
  choose g' hg' k' using fun A : I => h2' A.1 A.2.1 A.2.2.1 A.2.2.2
  have key := ONEG.unitProof_ONEGERM (US P) I u (fun u' => h u' - h' u') (fun A u' => g A (ξ u') - g' A (ξ u')) (by filter_upwards [h1, h1'] with u' a b; exact a.sub b)
    (fun A => (acomp (by rw [← hx]; exact ran hR (hg A)) G.an).sub (acomp (by rw [← hx]; exact ran hR (hg' A)) G.an)) (by
      filter_upwards [near_at χ hm2 hP hs (κ := κ) (τ := τ) (Φ := Φ) u, eventually_all.2 k, eventually_all.2 k'] with u' a b c
      obtain ⟨A, hA, hv, hA'⟩ := cov hM χ hm2 hst hP hs hF hW (Φ := Φ) u'
      let A' : I := ⟨A, hA, hv, a A hA'⟩
      exact ⟨A', by rw [← b A' hA', ← c A' hA']; ring⟩)
  obtain ⟨A, hA⟩ := key
  exact ⟨_, rsub hR (hg A) (hg' A), by filter_upwards [hA] with u' a; have a : h u' - h' u' = _ := a; rw [← a]; ring⟩

variable {D : Set (US P)} (hDo : IsOpen D) (hD : ∀ u ∈ D, URg cs u → Gd cs R R' p ξ u)

include hDo hD in
theorem sc_opn (hR : IsRealFormm cs χ m R) {u : US P} (hu : u ∈ D) (hur : URg cs u) {h : US P → ℂ} (H : SC u h) : ∀ᶠ u' in 𝓝 u, SC u' h := by
  obtain ⟨h1, x, hx, h2⟩ := H
  have G := hD u hu hur
  let I := {A : Finset Cl // A ∈ (PP).F ∧ vt χ st m i 1 ∈ A ∧ AtL χ hm2 hP hs κ τ A (fp cs Φ u)}
  haveI : Finite I := Finite.of_injective (fun A : I => (⟨A.1, A.2.1⟩ : (PP).F)) fun A A' h => Subtype.ext (Subtype.mk.inj h)
  choose g hg k using fun A : I => h2 A.1 A.2.1 A.2.2.1 A.2.2.2
  have hro : ∀ A : I, ∀ᶠ u' in 𝓝 u, ∀ e' : Reg cs, vc cs e'.1 = ξ u' → g A ∈ R e' := fun A => by
    have := ropn hR (hg A); rw [hx] at this; exact G.an.continuousAt.eventually this
  filter_upwards [h1.eventually_nhds, near_at χ hm2 hP hs (κ := κ) (τ := τ) (Φ := Φ) u, eventually_all.2 fun A => (k A).eventually_nhds, eventually_all.2 hro, hDo.mem_nhds hu, urg_open.mem_nhds hur] with u' a b c d a1 a2
  obtain ⟨x', hx'⟩ := (hD u' a1 a2).x
  exact ⟨a, x', hx', fun A hA hv hAu => ⟨g ⟨A, hA, hv, b A hAu⟩, d _ x' hx', c ⟨A, hA, hv, b A hAu⟩⟩⟩

include hF hW hDo hD in
/-- (uniq) -/
theorem sc_uniq (hR : IsRealFormm cs χ m R) {u : US P} (hu : u ∈ D) (hur : URg cs u) {h h' : US P → ℂ} (H : SC u h) (H' : SC u h') (hf : ∃ᶠ y in 𝓝 u, h =ᶠ[𝓝 y] h') : h =ᶠ[𝓝 u] h' := by
  have G := hD u hu hur
  obtain ⟨x, hx⟩ := G.x
  obtain ⟨f, f1, f2⟩ := sc_diff hM χ hm2 hst hP hs hF hW hR G H H' hx
  have hfa : AnalyticAt ℂ (fun u' => f (ξ u')) u := acomp (by rw [← hx]; exact ran hR f1) G.an
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hfa.eventually_analyticAt
  obtain ⟨y, y1, y2, y3⟩ := (hf.and_eventually (f2.eventually_nhds.and (Metric.ball_mem_nhds u hε))).exists
  have hz : (fun u' => f (ξ u')) =ᶠ[𝓝 y] 0 := by
    filter_upwards [y1, y2] with u' a b
    rw [a] at b; simpa using b
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w hw => hb w hw) (convex_ball u ε).isPreconnected y3 hz
  filter_upwards [f2, Metric.ball_mem_nhds u hε] with u' a b
  have b : f (ξ u') = 0 := this b
  rw [a, b, add_zero]

include hF hW hDo hD in
/-- (ball) -/
theorem sc_ball (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {u : US P} (hu : u ∈ D) (hur : URg cs u) :
    ∃ V ∈ 𝓝 u, ∀ u₁ ∈ V, u₁ ∈ D → URg cs u₁ → ∀ h, SC u₁ h → ∃ h', (∀ u₂ ∈ V, u₂ ∈ D → URg cs u₂ → SC u₂ h') ∧ h' =ᶠ[𝓝 u₁] h := by
  have G := hD u hu hur
  obtain ⟨x, hx⟩ := G.x
  obtain ⟨s, hsS⟩ := ls hM χ hm2 hst hP hs hF hW hm hR hS G
  obtain ⟨q, -, hq⟩ := hR.1 x
  have h1 := CLRFUNIQ.vc_nhds cs x hq
  rw [hx] at h1
  refine ⟨_, (sc_opn hM χ hm2 hst hP hs hDo hD hR hu hur hsS).and (G.an.continuousAt.eventually h1), fun u₁ hu₁ h1D h1r h H => ?_⟩
  have G1 := hD u₁ h1D h1r
  obtain ⟨x₁, hx₁⟩ := G1.x
  obtain ⟨f, f1, f2⟩ := sc_diff hM χ hm2 hst hP hs hF hW hR G1 H hu₁.1 hx₁
  obtain ⟨c, hc⟩ := (hu₁.2 x₁ hx₁ f).1 f1
  refine ⟨fun u' => s u' + (fun w => ∑ k, (c k : ℂ) * q w k) (ξ u'), fun u₂ hu₂ h2D h2r => ?_, ?_⟩
  · have G2 := hD u₂ h2D h2r
    obtain ⟨x₂, hx₂⟩ := G2.x
    exact sc_add hM χ hm2 hst hP hs hR G2 hu₂.1 hx₂ ((hu₂.2 x₂ hx₂ _).2 ⟨c, Eventually.of_forall fun _ => rfl⟩)
  · rw [hx₁] at hc
    filter_upwards [f2, G1.an.continuousAt.eventually hc] with u' a b
    rw [a, b]

end Sec

end REGKSEAM

end Part2

section Part3

namespace REGKSEAM

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open HOLM (FlatCo)

open TUBE (Vx)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Sec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

/-- the action of a family of elements of the `W_c` on `U` -/
noncomputable def gU (u : ∀ c, F13.parabolic cs (P c)) (v : US P) : US P := fun c => ac (pcs cs (P c)) (u c) (v c)

theorem gU_cont (u : ∀ c, F13.parabolic cs (P c)) : Continuous (gU u) := continuous_pi fun c => by
  have : (fun v : US P => gU u v c) = fun v => CLHREAL.wC (pcs cs (P c)) (u c) (v c) := funext fun v => SEQU.ac_eq _ _ _
  rw [this]; exact (CLHREAL.wC _ _).continuous.comp (continuous_apply c)

theorem fp_gU (hS : Small cs χ m st s' R' Φ) (u : ∀ c, F13.parabolic cs (P c)) (v : US P) (c : Fin r) : fp cs Φ (gU u v) c = FUSSRAY.wL (pcs cs (P c)) (u c) (fp cs Φ v c) := by
  have e1 : (vcH (pcs cs (P c))).symm (gU u v c) = u c • (vcH (pcs cs (P c))).symm (v c) := (vcH (pcs cs (P c))).symm_apply_apply _
  unfold fp; rw [e1, (hS.hol c).2.1, VTX.sm_symm]

/-- the closed stars under the stabilizer of `v_i` -/
theorem atl_W (hS : Small cs χ m st s' R' Φ) {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (TWM.fundW M i) = TWM.fundW M i) (hu : LINKM.Pts cs w u) (v : US P) {A : Finset Cl} (h : AtL χ hm2 hP hs κ τ A (fp cs Φ v)) :
    AtL χ hm2 hP hs κ τ (FLATCHARTS.WF cs w A) (fp cs Φ (gU u v)) := fun c => by
  obtain ⟨B', hB⟩ := h c
  have e := FANVM.lnk_n χ hm2 hP hs hfix hu (κ := κ) (τ := τ) 1 c A
  rw [show (1 : W) * w * 1⁻¹ = w by group] at e
  exact ⟨_, by rw [e, fp_gU χ hS]; exact (STARM.tr_W (hP.irr c) (pchi χ (P c)) hm2 (hs c) (u c) hB).1⟩

/-- **INVARIANCE OF THE SHEAF**: if `h` is a section at `g v`, then `h ∘ g` is a section at `v` -/
theorem sc_equi (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {w : W} {u : ∀ c, F13.parabolic cs (P c)} (hfix : ρ cs w (TWM.fundW M i) = TWM.fundW M i) (hu : LINKM.Pts cs w u) {v : US P} (hx : ∃ x : Reg cs, vc cs x.1 = ξ v) (hc : ContinuousAt ξ v)
    (he : ∀ᶠ v' in 𝓝 v, ξ (gU u v') = ac cs w (ξ v')) {h : US P → ℂ} (H : SC (gU u v) h) : SC v fun v' => h (gU u v') := by
  classical
  obtain ⟨x, hx⟩ := hx
  obtain ⟨h1, x₁, hx₁, h2⟩ := H
  have e1 : x₁ = w • x := TAUG.vc_inj (by rw [hx₁, he.self_of_nhds, ← hx]; exact VTX.ac_vc w x.1)
  subst e1
  have hct := (gU_cont u).tendsto v
  have hw : (1 : W) * w * 1⁻¹ = w := by group
  refine ⟨?_, x, hx, fun A hA hv hAu => ?_⟩
  · filter_upwards [hct.eventually h1] with v' k
    exact ContinuousAt.comp (g := h) (f := gU u) k (gU_cont u).continuousAt
  · have hv' : vt χ st m i 1 ∈ FLATCHARTS.WF cs w A := by
      have := FANVM.vt_n χ (st := st) (m := m) hfix 1
      rw [hw] at this; rw [← this]; exact Finset.mem_image_of_mem _ hv
    obtain ⟨g, hg, k⟩ := h2 _ (FANVM.WF_F hm2 hM χ hst w hA) hv' (atl_W χ hm2 hP hs hS hfix hu v hAu)
    refine ⟨fun y => g (ac cs w y), hR.2 w x g _ hg (Eventually.of_forall fun e' => congrArg g (VTX.ac_vc w e')), ?_⟩
    filter_upwards [hct.eventually k, he] with v' k1 k2 k3
    have k4 := k1 (atl_W χ hm2 hP hs hS hfix hu v' k3)
    have k5 := FANVM.tA_n hM χ hm2 hst hP hs hfix hu (κ := κ) (τ := τ) 1 A (fp cs Φ v')
    rw [hw, ← funext (fp_gU χ hS u v')] at k5
    rw [← k2, ← k4]
    unfold tt
    rw [k5]

end Sec

end REGKSEAM

end Part3

section Part4

namespace REGKSEAM

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open HOLM (FlatCo)

open TUBE (Vx)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX

open CLSHEET (ro io CT Om)

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Geo

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {i : B} {r : ℕ} {P : Fin r → Set B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- the nodes without `i` -/
abbrev Jn (i : B) : Set B := {j | j ≠ i}

/-- the Coxeter system of `W_(I - i)` -/
noncomputable abbrev cJ (cs : CoxeterSystem M W) (i : B) := pcs cs (Jn i)

theorem mJ (hP : Comps M {i} P) (c : Fin r) (b : P c) : b.1 ∈ Jn i := fun h => (hP.cover b.1).2 ⟨c, b.2⟩ (Finset.mem_singleton.2 h)

theorem inc_i (v : Jn i → ℂ) : CXV.inc (Jn i) v i = 0 := CXV.inc_off _ fun h => h rfl

/-- the space of `W_(I - i)` is the product of the spaces of the components -/
noncomputable def pJ (hP : Comps M {i} P) : (Jn i → ℂ) ≃ₜ US P where
  toFun v := VSEC.reA P (CXV.incL (Jn i) v)
  invFun u := fun j => VSEC.inA P u j.1
  left_inv v := by funext j; show VSEC.inA P (VSEC.reA P (CXV.inc _ v)) j.1 = _; rw [VSEC.inA_reA hP (inc_i v), CXV.inc_at]
  right_inv u := by
    funext c b
    show CXV.inc (Jn i) (fun j => VSEC.inA P u j.1) b.1 = _
    rw [← VSEC.inA_at hP u c b]
    exact CXV.inc_at (K := Jn i) (fun j => VSEC.inA P u j.1) ⟨b.1, mJ hP c b⟩
  continuous_toFun := (VSEC.reA P).continuous.comp (CXV.incL (Jn i)).continuous
  continuous_invFun := continuous_pi fun j => (continuous_apply j.1).comp (VSEC.inA P).continuous

noncomputable def pU (cs : CoxeterSystem M W) (hP : Comps M {i} P) : VC (cJ cs i) ≃ₜ US P := (vcH (cJ cs i)).trans (pJ hP)

/-- the point of `V_ℂ` -/
noncomputable def XX (cs : CoxeterSystem M W) (i : B) (x : VC (cJ cs i)) : B → ℂ := CXV.inc (Jn i) (vc (cJ cs i) x)

theorem inA_pU (hP : Comps M {i} P) (x : VC (cJ cs i)) : VSEC.inA P (pU cs hP x) = XX cs i x := VSEC.inA_reA hP (inc_i _)

theorem prU (hP : Comps M {i} P) (x : VC (cJ cs i)) (c : Fin r) (y : P c →₀ ℝ) : CLFOLDOPP.pr (F13.restrictMatrix M (P c)) y (pU cs hP x c) = CLFOLDOPP.pr M (em (P c) y) (XX cs i x) := by
  rw [← inA_pU hP, ← CXV.proj_pr (CXV.prL_spec cs (P c)), VSEC.prL_inA cs hP]

theorem prJ (x : VC (cJ cs i)) (y : Jn i →₀ ℝ) : CLFOLDOPP.pr (F13.restrictMatrix M (Jn i)) y (vc (cJ cs i) x) = CLFOLDOPP.pr M (em (Jn i) y) (XX cs i x) := (CXV.pr_inc y _).symm

theorem roX (x : VC (cJ cs i)) (y : Jn i →₀ ℝ) : ro (cJ cs i) y x = (CLFOLDOPP.pr M (em (Jn i) y) (XX cs i x)).re ∧ io (cJ cs i) y x = (CLFOLDOPP.pr M (em (Jn i) y) (XX cs i x)).im := by
  have := CLCROSS.ro_pr (cs := cJ cs i) y (vc (cJ cs i) x)
  rw [VTX.symm_vc, prJ] at this; exact this

/-- each root without `i` is a root of a component -/
theorem root_c (hP : Comps M {i} P) {b : B →₀ ℝ} (hb : b ∈ roots cs) (h0 : b i = 0) : ∃ c, ∃ y ∈ roots (pcs cs (P c)), em (P c) y = b := by
  obtain ⟨c, hc⟩ := hP.one_comp hb fun k hk => by rw [Finset.mem_singleton.1 hk]; exact h0
  exact ⟨c, FUSSLINK.root_descend (P c) hb hc⟩

theorem em_c0 (hP : Comps M {i} P) (c : Fin r) (y : P c →₀ ℝ) : ∀ j, j ∉ Jn i → em (P c) y j = 0 := fun j hj => FUSSLINK.em_off y fun h => hj (mJ hP c ⟨j, h⟩)

theorem em_root {K : Set B} {y : K →₀ ℝ} (hy : y ∈ roots (pcs cs K)) : em K y ∈ roots cs := (CLSOL.mem_RR cs).1 (CXV.em_RR cs ((CLSOL.mem_RR _).2 hy))

theorem regU (hP : Comps M {i} P) (x : VC (cJ cs i)) : x ∈ Reg (cJ cs i) ↔ URg cs (pU cs hP x) := by
  rw [VTX.reg_pr]
  constructor
  · intro h c b hb
    obtain ⟨y, hy, e⟩ := FUSSLINK.root_descend (cs := cs) (Jn i) (em_root ((CLSOL.mem_RR _).1 hb)) (em_c0 hP c b)
    rw [prU, ← e, ← prJ]; exact h y ((CLSOL.mem_RR _).2 hy)
  · intro h b hb
    obtain ⟨c, y, hy, e⟩ := root_c hP (em_root ((CLSOL.mem_RR _).1 hb)) (FUSSLINK.em_off b fun h => h rfl)
    rw [prJ, ← e, ← prU hP]; exact h c y ((CLSOL.mem_RR _).2 hy)

theorem ctU (hP : Comps M {i} P) (x : VC (cJ cs i)) : x ∈ CT (cJ cs i) ↔ pU cs hP x ∈ TU M P := by
  constructor
  · intro h c b
    have := h ⟨b.1, mJ hP c b⟩
    rw [(roX x _).1, FUSSLINK.em_simple] at this
    rwa [prU, FUSSLINK.em_simple]
  · intro h j
    obtain ⟨c, hc⟩ := (hP.cover j.1).1 fun h => j.2 (Finset.mem_singleton.1 h)
    have := h c ⟨j.1, hc⟩
    rw [prU, FUSSLINK.em_simple] at this
    rwa [(roX x _).1, FUSSLINK.em_simple]

theorem omU (hP : Comps M {i} P) (c : Fin r) (b : P c) (x : VC (cJ cs i)) (h : pU cs hP x ∈ OmU cs c b) : x ∈ Om (cJ cs i) ⟨b.1, mJ hP c b⟩ := by
  obtain ⟨h1, h2⟩ := h
  rw [prU, FUSSLINK.em_simple] at h2
  refine ⟨fun u hu hne => ?_, by rwa [(roX x _).1, (roX x _).2, FUSSLINK.em_simple]⟩
  obtain ⟨c', y, hy, e⟩ := root_c hP (em_root hu.1) (FUSSLINK.em_off u fun h => h rfl)
  have hpos : y ∈ F16.positiveRoots (pcs cs (P c')) := ⟨hy, fun k => by
    rw [← FUSSLINK.em_at y k, e]
    exact (FUSSLINK.em_at u ⟨k.1, mJ hP c' k⟩).symm ▸ hu.2 _⟩
  have := h1 c' y hpos fun hcc => by
    subst hcc
    intro hy'
    refine hne (FUSSLINK.em_inj (Jn i) ?_)
    rw [← e, hy', FUSSLINK.em_simple, FUSSLINK.em_simple]
  rwa [prU, e, ← (roX x _).1] at this

theorem XX_smul (w : F13.parabolic cs (Jn i)) (x : VC (cJ cs i)) : XX cs i (w • x) = CLHREAL.wC cs w.1 (XX cs i x) := by
  unfold XX
  rw [← CLHREAL.wC_vc]
  obtain ⟨a, b, h⟩ := CLHREAL.ptt_surj (vc (cJ cs i) x)
  rw [h, CLHREAL.wC_ptt, CXV.inc_ptt, CXV.inc_ptt, CLHREAL.wC_ptt, FUSSLINK.rep_em, FUSSLINK.rep_em]

/-- the action of `W_(I - i)` in the components -/
theorem act_pU (hP : Comps M {i} P) (w : F13.parabolic cs (Jn i)) {u : ∀ c, F13.parabolic cs (P c)} (hu : LINKM.Pts cs w.1 u) (x : VC (cJ cs i)) : pU cs hP (w • x) = gU u (pU cs hP x) := by
  funext c
  refine sub_eq_zero.1 (CXV.nondeg (pcs cs (P c)) fun k => ?_)
  rw [map_sub, prU, XX_smul, CLHREAL.pr_wC, SEQU.pts_inv hu, ← prU hP]
  show _ - CLFOLDOPP.pr _ _ (ac (pcs cs (P c)) (u c) (pU cs hP x c)) = 0
  rw [SEQU.ac_eq, CLHREAL.pr_wC, sub_self]

/-- a simple reflection in the components -/
theorem pts_simple (hP : Comps M {i} P) (c : Fin r) (b : P c) : LINKM.Pts cs (cs.simple b.1) (Function.update 1 c ((pcs cs (P c)).simple b)) := fun d x => by
  by_cases h : d = c
  · subst h; rw [Function.update_self]; exact FUSSLINK.rep_simple b x
  · rw [Function.update_of_ne h, Pi.one_apply, map_one, F16.Glue.geometricRepresentation_simple_apply, ← FUSSLINK.em_simple b, hP.orth (Ne.symm h)]; simp

theorem gU_simple (c : Fin r) (b : P c) (u : US P) : gU (Function.update 1 c ((pcs cs (P c)).simple b)) u = sU cs c b u := by
  funext d
  unfold gU sU
  by_cases h : d = c
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne h, Pi.one_apply]
    unfold ac; rw [one_smul, VTX.vc_symm]

theorem pcs_simple {K : Set B} (j : K) : ((pcs cs K).simple j).1 = cs.simple j.1 := by first | rfl | exact F59.OppAux.compCs_simple cs K j

theorem smul_simple (hP : Comps M {i} P) (c : Fin r) (b : P c) (x : VC (cJ cs i)) : pU cs hP ((cJ cs i).simple ⟨b.1, mJ hP c b⟩ • x) = sU cs c b (pU cs hP x) := by
  rw [← gU_simple]
  exact act_pU hP ((cJ cs i).simple ⟨b.1, mJ hP c b⟩) (by rw [pcs_simple]; exact pts_simple hP c b) x

theorem pU_zero (hP : Comps M {i} P) : pU cs hP 0 = 0 := by
  have h : vc (cJ cs i) 0 = 0 := by have := VTX.vc0 (cs := cJ cs i); rwa [map_zero] at this
  show VSEC.reA P (CXV.incL (Jn i) (vc (cJ cs i) 0)) = 0
  rw [h, map_zero, map_zero]

/-- each neighbourhood of `0` contains an open convex neighbourhood that is stable under the group -/
theorem inv_nbd {B' W' : Type} [Fintype B'] [DecidableEq B'] [Group W'] [Finite W'] {M' : CoxeterMatrix B'} (cs' : CoxeterSystem M' W') {N : Set (VC cs')} (hN : N ∈ 𝓝 (0 : VC cs')) :
    ∃ O ⊆ N, IsOpen O ∧ Convex ℝ O ∧ 0 ∈ O ∧ ∀ (g : W'), ∀ x ∈ O, g • x ∈ O := by
  obtain ⟨U, a1, a2, a3, a4⟩ := CLSHEET.cnv (P := fun x => x ∈ N) hN
  have h0 : ∀ g : W', g • (0 : VC cs') = 0 := fun g => (rho cs' g).map_zero
  refine ⟨⋂ g : W', {x | g • x ∈ U}, fun x hx => ?_, isOpen_iInter_of_finite fun g => a1.preimage (cont_smul cs' g), convex_iInter fun g => a2.linear_preimage (rho cs' g), Set.mem_iInter.2 fun g => ?_, fun g x hx => Set.mem_iInter.2 fun g' => ?_⟩
  · have := Set.mem_iInter.1 hx 1
    rw [Set.mem_setOf_eq, one_smul] at this; exact a4 x this
  · show g • (0 : VC cs') ∈ U; rw [h0]; exact a3
  · show g' • g • x ∈ U; rw [← mul_smul]; exact Set.mem_iInter.1 hx (g' * g)

end Geo

end REGKSEAM

end Part4

section Part5

namespace REGKSEAM

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL (IsPl Fw lv shk)

open VIII11M FLATCHARTS

open LINKM (Star ph FACETS va vt)

open FUSSLINK (em pcs pchi Comps)

open HREALM (IsRealFormm)

open CLSOL (RR)

open HOLM (FlatCo)

open TUBE (Vx)

open COVERM (TV TV_ap)

open FANVM (pz lnk pz_at pz_cont fibre at_of_lnk lnk_sur lnk_ok qf_u co_iff reg_fan ptm)

open ODDPLAN VTX

open CLSHEET (ro io CT Om)

attribute [local instance] FUSSLINK.setFin

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

section Sec

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

local notation "PP" => MP hM χ hm2 hst

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

local notation "QQ" c => MP (hP.irr c) (pchi χ (P c)) hm2 (hs c)

variable {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)} {R' : ∀ c, Reg (pcs cs (P c)) → Set ((P c → ℂ) → ℂ)} {Φ : ∀ c, VC (pcs cs (P c)) ≃ₜ VC (pcs cs (P c))} {z : B → ℂ} {t : Fin r → ℂ} {p : ∀ c, (B → ℂ) → P c → ℂ} {ξ : US P → B → ℂ}

local notation "SC" => Sc hM χ hm2 hst hP hs κ τ R Φ ξ

include hF hW in
/-- **(EXT)** `D` open, all regular points of `D` are good (`gd_near`); `S` an open star-shaped set of regular points of `D`: the germ of a section at one point of `S` extends to a section on `S`, and to one only -/
theorem sc_ext (hm : 1 ≤ m) (hR : IsRealFormm cs χ m R) (hS : Small cs χ m st s' R' Φ) {D : Set (US P)} (hDo : IsOpen D) (hD : ∀ u ∈ D, URg cs u → Gd cs R R' p ξ u) {S : Set (US P)} (hSo : IsOpen S) (hSD : ∀ u ∈ S, u ∈ D ∧ URg cs u) {c : US P} (hc : StarConvex ℝ c S)
    {y : US P} (hy : y ∈ S) {h : US P → ℂ} (H : SC y h) : ∃ h', (∀ u ∈ S, SC u h') ∧ h' =ᶠ[𝓝 y] h ∧ ∀ h'', (∀ u ∈ S, SC u h'') → h'' =ᶠ[𝓝 y] h → Set.EqOn h'' h' S := by
  have un : ∀ u ∈ S, ∀ h h' : US P → ℂ, SC u h → SC u h' → (∃ᶠ y in 𝓝 u, h =ᶠ[𝓝 y] h') → h =ᶠ[𝓝 u] h' := fun u hu h h' a b f => sc_uniq hM χ hm2 hst hP hs hF hW hDo hD hR (hSD u hu).1 (hSD u hu).2 a b f
  obtain ⟨h', a1, a2⟩ := GEN.tors (G := fun u h => SC u h) hSo (fun u hu h h' e H => sc_germ hM χ hm2 hst hP hs e H) (fun u hu h H => sc_opn hM χ hm2 hst hP hs hDo hD hR (hSD u hu).1 (hSD u hu).2 H)
    (fun u hu => by
      obtain ⟨V, hV, k⟩ := sc_ball hM χ hm2 hst hP hs hF hW hDo hD hm hR hS (hSD u hu).1 (hSD u hu).2
      refine ⟨V, hV, fun u₁ h1 h1S h H => ?_⟩
      obtain ⟨h', b1, b2⟩ := k u₁ h1 (hSD _ h1S).1 (hSD _ h1S).2 h H
      exact ⟨h', fun u₂ h2 h2S => b1 u₂ h2 (hSD _ h2S).1 (hSD _ h2S).2, b2⟩) un hc hy H
  have hcS : c ∈ S := by simpa using hc hy zero_le_one le_rfl (by norm_num : (1 : ℝ) + 0 = 1)
  exact ⟨h', a1, a2, fun h'' b1 b2 u hu => (GEN.eqon (G := fun u h => SC u h) un (hc.isPathConnected hcS).isConnected.isPreconnected subset_rfl b1 a1 hy (b2.trans a2.symm) u hu).self_of_nhds⟩

include hM in
/-- the section `ξ` commutes with the stabilizer of `v_i`, in the coordinates of the components -/
theorem equi_near (hm : 1 ≤ m) (L : Loc cs χ m R R' i z t p) (hξ : IsSec cs z p ξ) {w : W} (hw : w ∈ F16.parabolic cs {j | j ≠ i}) {u : ∀ c, F13.parabolic cs (P c)} (hu : LINKM.Pts cs w u) :
    ∀ᶠ v in 𝓝 (0 : US P), (fun c => p c (ac cs w (ξ v))) = gU u v ∧ ξ (gU u v) = ac cs w (ξ v) := by
  have hc : Tendsto ξ (𝓝 0) (𝓝 z) := by have := hξ.an.continuousAt.tendsto; rwa [hξ.zero] at this
  have hz : CLHREAL.wC cs w z = z := (SEQU.stab hM χ L.mir w).2 hw
  filter_upwards [hξ.eqv w (by rw [SEQU.ac_eq]; exact hz), hξ.sec, hc.eventually (eventually_all.2 fun c => (L.loc c).eqv _ _ _ (SEQU.eqv m hz hu c))] with v h1 h2 h3
  have e : (fun c => p c (ac cs w (ξ v))) = gU u v := funext fun c => by
    have h4 := h3 c
    rw [h2 c] at h4
    rw [SEQU.ac_eq]; unfold gU; rw [SEQU.ac_eq]; exact h4
  exact ⟨e, by rw [← e]; exact h1⟩

end Sec

theorem unitProof_GENI : UNIT_GENI := by
  classical
  intro B W _ _ M _ _ cs hM χ m hm2 st hst R hR i r P hP s' hs κ τ hF hW R' Φ z t p hS L ξ hξ h₀ hh hwall
  have hm : 1 ≤ m := by omega
  have hDn : ∀ᶠ v in 𝓝 (0 : US P), (URg cs v → Gd cs R R' p ξ v) ∧ (v ∈ TU M P → Sc hM χ hm2 hst hP hs κ τ R Φ ξ v h₀) ∧
      ∀ (w : W) (u : ∀ c, F13.parabolic cs (P c)), w ∈ F16.parabolic cs {j | j ≠ i} → LINKM.Pts cs w u → (fun c => p c (ac cs w (ξ v))) = gU u v ∧ ξ (gU u v) = ac cs w (ξ v) :=
    (gd_near χ hm L hξ hP).and (hh.and (eventually_all.2 fun w => eventually_all.2 fun u => by
      by_cases h1 : w ∈ F16.parabolic cs {j | j ≠ i}
      · by_cases h2 : LINKM.Pts cs w u
        · exact (equi_near hM χ hm L hξ h1 h2).mono fun v h _ _ => h
        · exact Eventually.of_forall fun v _ h => absurd h h2
      · exact Eventually.of_forall fun v h => absurd h h1))
  obtain ⟨D, hD, hDo, hD0⟩ := eventually_nhds_iff.1 hDn
  have hD1 := fun u hu => (hD u hu).1
  let π := pU cs hP
  have π0 : π 0 = 0 := pU_zero hP
  obtain ⟨O, hOD, hOo, hOc, hO0, hOW⟩ := inv_nbd (cJ cs i) (N := π ⁻¹' D) (π.continuous.continuousAt.preimage_mem_nhds (by rw [π0]; exact hDo.mem_nhds hD0))
  let G : VC (cJ cs i) → (VC (cJ cs i) → ℂ) → Prop := fun x h => Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => h (π.symm v)
  have tr : ∀ {x : VC (cJ cs i)} {h h' : VC (cJ cs i) → ℂ}, h =ᶠ[𝓝 x] h' → (fun v => h (π.symm v)) =ᶠ[𝓝 (π x)] fun v => h' (π.symm v) := fun {x h h'} e => by
    have : Tendsto π.symm (𝓝 (π x)) (𝓝 x) := by have := π.symm.continuous.tendsto (π x); rwa [π.symm_apply_apply] at this
    exact this.eventually e
  have rt : ∀ {x : VC (cJ cs i)} {h h' : VC (cJ cs i) → ℂ}, (fun v => h (π.symm v)) =ᶠ[𝓝 (π x)] (fun v => h' (π.symm v)) → h =ᶠ[𝓝 x] h' := fun {x h h'} e => by
    filter_upwards [(π.continuous.tendsto x).eventually e] with y hy
    simpa only [π.symm_apply_apply] using hy
  have hx : ∀ x ∈ O ∩ Reg (cJ cs i), π x ∈ D ∧ URg cs (π x) := fun x h => ⟨hOD h.1, (regU hP x).1 h.2⟩
  have hwJ : ∀ w : F13.parabolic cs (Jn i), w.1 ∈ F16.parabolic cs {j | j ≠ i} := fun w => w.2
  have hloc : GEN.IsLoc (cJ cs i) O G :=
    { germ := fun x hx' h h' e H => sc_germ hM χ hm2 hst hP hs (tr e) H
      opn := fun x hx' h H => (π.continuous.tendsto x).eventually (sc_opn hM χ hm2 hst hP hs hDo hD1 hR (hx x hx').1 (hx x hx').2 H)
      ball := fun x hx' => by
        obtain ⟨V, hV, k⟩ := sc_ball hM χ hm2 hst hP hs hF hW hDo hD1 hm hR hS (hx x hx').1 (hx x hx').2
        refine ⟨π ⁻¹' V, π.continuous.continuousAt.preimage_mem_nhds hV, fun y hy hy' h H => ?_⟩
        obtain ⟨h', b1, b2⟩ := k (π y) hy (hx y hy').1 (hx y hy').2 _ H
        have e : (fun v => (fun q => h' (π q)) (π.symm v)) = h' := funext fun v => by show h' (π (π.symm v)) = h' v; rw [π.apply_symm_apply]
        refine ⟨fun q => h' (π q), fun q hq hq' => ?_, rt (by rw [e]; exact b2)⟩
        show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π q) fun v => (fun q => h' (π q)) (π.symm v)
        rw [e]; exact b1 (π q) hq (hx q hq').1 (hx q hq').2
      uniq := fun x hx' h h' H H' hf => rt (sc_uniq hM χ hm2 hst hP hs hF hW hDo hD1 hR (hx x hx').1 (hx x hx').2 H H' (by
        refine (π.continuous.tendsto x).frequently (hf.mono fun y hy => tr hy))) }
  have hinv : GEN.IsInv (cJ cs i) O G := fun w x hx' h H => by
    obtain ⟨u, hu⟩ := LINKM.split_ex' hP (hwJ w)
    obtain ⟨k1, k2⟩ := hx x hx'
    have H' : Sc hM χ hm2 hst hP hs κ τ R Φ ξ (gU u (π x)) fun v => h (π.symm v) := by rw [← act_pU hP w hu]; exact H
    have := sc_equi hM χ hm2 hst hP hs hR hS ((LINKM.fix_om hM χ i w.1).2 (hwJ w)) hu (hD1 _ k1 k2).x (hD1 _ k1 k2).an.continuousAt
      (by filter_upwards [hDo.mem_nhds k1] with v hv; exact ((hD v hv).2.2 w.1 u (hwJ w) hu).2) H'
    have e : (fun v => h (π.symm (gU u v))) = fun v => h (w • π.symm v) := funext fun v => by
      congr 1
      rw [π.symm_apply_eq]
      show _ = pU cs hP (w • π.symm v)
      rw [act_pU hP w hu]; show _ = gU u (π (π.symm v)); rw [π.apply_symm_apply]
    show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => h (w • π.symm v)
    rw [← e]; exact this
  have e₀ : (fun v => (fun x => h₀ (π x)) (π.symm v)) = h₀ := funext fun v => by show h₀ (π (π.symm v)) = h₀ v; rw [π.apply_symm_apply]
  have hW' : ∀ j, GEN.IsWall (cJ cs i) O G (fun x => h₀ (π x)) j := fun j => by
    obtain ⟨c, hc⟩ := (hP.cover j.1).1 fun h => j.2 (Finset.mem_singleton.1 h)
    obtain ⟨N, θ, n1, n2, n3, n4, ⟨y₁, m1, m2, m3⟩, y₂, m4, m5, m6⟩ := hwall c ⟨j.1, hc⟩ (π '' O) (by
      rw [← π0]; exact (π.isOpenMap O hOo).mem_nhds ⟨0, hO0, rfl⟩)
    have hπN : ∀ x, π x ∈ N → x ∈ Om (cJ cs i) j ∩ O := fun x hxN => by
      obtain ⟨⟨x', hx', e⟩, k⟩ := n3 hxN
      rw [π.injective e] at hx'
      exact ⟨omU hP c ⟨j.1, hc⟩ x k, hx'⟩
    have eθ : (fun v => (fun x => θ (π x)) (π.symm v)) = θ := funext fun v => by show θ (π (π.symm v)) = θ v; rw [π.apply_symm_apply]
    have hsm : ∀ x, π ((cJ cs i).simple j • x) = sU cs c ⟨j.1, hc⟩ (π x) := fun x => smul_simple hP c ⟨j.1, hc⟩ x
    refine ⟨π ⁻¹' N, fun x => θ (π x), n1.preimage π.continuous, ?_, hπN, fun x hx => ?_, ⟨π.symm y₁, ?_, ?_, rt ?_⟩, π.symm y₂, ?_, ?_, rt ?_⟩
    · rw [← π.image_symm]; exact n2.image _ π.symm.continuous.continuousOn
    · show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => (fun x => θ (π x)) (π.symm v)
      rw [eθ]; exact n4 _ hx
    · show π (π.symm y₁) ∈ N; rw [π.apply_symm_apply]; exact m1
    · refine (ctU hP _).2 ?_; show π (π.symm y₁) ∈ _; rw [π.apply_symm_apply]; exact m2
    · rw [π.apply_symm_apply, eθ, e₀]; exact m3
    · show π (π.symm y₂) ∈ N; rw [π.apply_symm_apply]; exact m4
    · refine (ctU hP _).2 ?_; show π _ ∈ _; rw [hsm, π.apply_symm_apply]; exact m5
    · rw [π.apply_symm_apply, eθ]
      refine m6.trans (Eventually.of_forall fun v => ?_)
      show h₀ _ = h₀ (π ((cJ cs i).simple j • π.symm v)); rw [hsm, π.apply_symm_apply]
  obtain ⟨H, H1, H2, H3, -⟩ := GEN.unitProof_GEN _ _ ℂ _ (cJ cs i) O G hloc hinv hOo hOc hOW (fun x => h₀ (π x)) (fun x hx' => by
    show Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π x) fun v => (fun x => h₀ (π x)) (π.symm v)
    rw [e₀]; exact (hD _ (hOD hx'.2)).2.1 ((ctU hP x).1 hx'.1)) hW'
  have hOU : ∀ᶠ v in 𝓝 (0 : US P), π.symm v ∈ O := by
    refine π.symm.continuous.continuousAt.eventually (hOo.mem_nhds ?_)
    rw [show π.symm 0 = 0 from (π.symm_apply_eq).2 π0.symm]; exact hO0
  refine ⟨fun v => H (π.symm v), ⟨?_, fun w hw => ?_⟩, ?_⟩
  · filter_upwards [hOU] with v hv hvr
    have hr : π.symm v ∈ Reg (cJ cs i) := (regU hP _).2 (by show URg cs (π (π.symm v)); rw [π.apply_symm_apply]; exact hvr)
    have k : Sc hM χ hm2 hst hP hs κ τ R Φ ξ (π (π.symm v)) fun v => H (π.symm v) := H1 _ ⟨hv, hr⟩
    rw [π.apply_symm_apply] at k
    exact ⟨k.1.self_of_nhds, k.2⟩
  · have hw' : w ∈ F16.parabolic cs {j | j ≠ i} := (SEQU.stab hM χ L.mir w).1 (by rw [← SEQU.ac_eq]; exact hw)
    obtain ⟨u, hu⟩ := LINKM.split_ex' hP hw'
    filter_upwards [hOU, hDo.mem_nhds hD0] with v hv hvD hvr
    have hr : π.symm v ∈ Reg (cJ cs i) := (regU hP _).2 (by show URg cs (π (π.symm v)); rw [π.apply_symm_apply]; exact hvr)
    rw [((hD v hvD).2.2 w u hw' hu).1, ← H3 ⟨w, hw'⟩ _ ⟨hv, hr⟩]
    congr 1
    rw [π.symm_apply_eq]
    show _ = pU cs hP ((⟨w, hw'⟩ : F13.parabolic cs (Jn i)) • π.symm v)
    rw [act_pU hP ⟨w, hw'⟩ hu]; show _ = gU u (π (π.symm v)); rw [π.apply_symm_apply]
  · filter_upwards [hOU] with v hv hvT
    have := H2 (π.symm v) ⟨(ctU hP _).2 (by show π (π.symm v) ∈ _; rw [π.apply_symm_apply]; exact hvT), hv⟩
    rw [this, π.apply_symm_apply]

end REGKSEAM

end Part5
