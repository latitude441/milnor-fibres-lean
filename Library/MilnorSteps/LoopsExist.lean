/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.InnConst
public import Library.MilnorTools.RemovableFinite

@[expose] public section

/-!
# Continuation of real flat functions along a path, and the projection from a vertex

HAND PROOF. (1) `fct_ex`: let `γ` be a path off the mirrors, and `g` flat at `γ(0)`. Let `p(a)` say that a continuation exists on `[0, a]`. At each `t` there is a flat chart. In its domain a real flat function is a real linear form in the chart, and this form is a continuation over the domain. So `p` is constant near `t`, and `p(0)` gives `p(1)`, because `[0, 1]` is connected. (2) `order_one`: in rank one the order of the Coxeter element is 2.
(3) `shift`: two points with a positive coordinate at `v_i` and the same projections to the components of the link of `v_i` are in the same stars, and the coordinates at the other vertices agree. (4) `coef`: the coefficient of the coordinate `Q_(v_i)` in a real flat function does not depend on the facet or on the representation: move along the fibre of the projection. By (3) only this one coordinate changes, by the same number for each facet, so the
change of the function gives the coefficient. (5) `fl1_lift`: so if the coefficient is 1 at points arbitrarily near `z₀`, it is 1 at `z₀`.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/


open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS FANVM EXTENDM HOMEON CONFN ENDN

open TUBE (WallF Vx)

open LINKM (Star ph FACETS LABELS WALLS Pts lv0 lv1 lv_it up_it sh_m1 cl_up)

open FUSSLINK (em pcs pchi Comps)

open Set (Icc)

attribute [local instance] FUSSLINK.setFin

section Flat

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- **continuation along a path**: each real flat function at the start has a continuation -/
theorem fct_ex {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)) {g : V × V → ℂ} (hg : Fl χ st m (γ 0) g) : ∃ G, FCt χ st m γ G ∧ G 0 = g := by
  let p : ℝ → Prop := fun a => ∃ G : ℝ → V × V → ℂ, G 0 = g ∧ ∀ t ∈ Icc (0 : ℝ) a, Fl χ st m (γ t) (G t) ∧ ∀ᶠ t' in 𝓝[Icc 0 a] t, G t' =ᶠ[𝓝 (γ t')] G t
  have mono : ∀ {a b}, b ≤ a → p a → p b := fun {a b} hab ⟨G, h0, h⟩ => ⟨G, h0, fun t ht => ⟨(h t ⟨ht.1, ht.2.trans hab⟩).1, (h t ⟨ht.1, ht.2.trans hab⟩).2.filter_mono (nhdsWithin_mono _ (Set.Icc_subset_Icc_right hab))⟩⟩
  have key : ∀ t ∈ Icc (0 : ℝ) 1, p t := by
    refine RAYM.const_on isPreconnected_Icc (p := p) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) ⟨fun _ => g, rfl, fun t ht => ?_⟩
    · obtain ⟨c, hc, -⟩ := ch_ex hM χ hm2 hst (hr t ht)
      obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ((hγ t ht).eventually (c.open_source.mem_nhds hc.src)))
      have ext : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist a t < δ → dist b t < δ → p a → p b := fun a ha b hb had hbd h => by
        rcases le_or_gt b a with hab | hab
        · exact mono hab h
        obtain ⟨G, h0, h⟩ := h
        have hsrc : ∀ u, a ≤ u → u ≤ b → γ u ∈ c.source := fun u h2 h3 => h1 (by
          rw [Real.dist_eq] at had hbd ⊢; rw [abs_lt] at *; constructor <;> linarith [had.1, hbd.2]) ⟨ha.1.trans h2, h3.trans hb.2⟩
        obtain ⟨L, hL⟩ := fl_lin hM χ hm2 hst (hr a ha) (c := c) ⟨hsrc a le_rfl hab.le, hc.dn, hc.up⟩ (h a ⟨ha.1, le_rfl⟩).1
        let l : V × V → ℂ := fun z => ∑ i, (L i : ℂ) * c z i
        refine ⟨fun u => if u ≤ a then G u else l, by dsimp only; rw [ite_eq_left ha.1]; exact h0, fun u hu => ?_⟩
        dsimp only
        rcases lt_trichotomy u a with hua | rfl | hua
        · refine ⟨by rw [ite_eq_left hua.le]; exact (h u ⟨hu.1, hua.le⟩).1, ?_⟩
          have h2 := eventually_nhdsWithin_iff.1 (h u ⟨hu.1, hua.le⟩).2
          filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hua), self_mem_nhdsWithin] with v e1 e2 e3
          rw [ite_eq_left (Set.mem_Iio.1 e2).le, ite_eq_left hua.le]; exact e1 ⟨e3.1, (Set.mem_Iio.1 e2).le⟩
        · refine ⟨by rw [ite_eq_left le_rfl]; exact (h u ⟨hu.1, le_rfl⟩).1, ?_⟩
          have h2 := eventually_nhdsWithin_iff.1 (h u ⟨hu.1, le_rfl⟩).2
          have h3 : ∀ᶠ v in 𝓝[Icc 0 b] u, l =ᶠ[𝓝 (γ v)] G u := (((hγ u ha).mono (Set.Icc_subset_Icc_right hb.2)).eventually hL.eventually_nhds).mono fun v hv => hv.mono fun z hz => hz.symm
          filter_upwards [mem_nhdsWithin_of_mem_nhds h2, h3, self_mem_nhdsWithin] with v e1 e2 e3
          rw [ite_eq_left (le_refl u)]
          split_ifs with e4
          · exact e1 ⟨e3.1, e4⟩
          · exact e2
        · refine ⟨by rw [ite_eq_right hua.not_ge]; exact ch_fl hc (hsrc u hua.le hu.2) L, ?_⟩
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hua)] with v e
          rw [ite_eq_right (Set.mem_Ioi.1 e).not_ge, ite_eq_right hua.not_ge]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hδ), self_mem_nhdsWithin] with t' h2 h3
      exact ⟨ext t' h3 t ht h2 (by rw [dist_self]; exact hδ), ext t ht t' h3 (by rw [dist_self]; exact hδ) h2⟩
    · have : t = 0 := le_antisymm ht.2 ht.1
      subst this; exact ⟨hg, Eventually.of_forall fun _ => EventuallyEq.rfl⟩
  obtain ⟨G, h0, h⟩ := key 1 (Set.right_mem_Icc.2 zero_le_one)
  exact ⟨G, h, h0⟩

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

theorem order_one [Subsingleton B] (l : B) : χ.order = 2 := by
  have hall : ∀ j, j = l := fun j => Subsingleton.elim j l
  have he : ∀ {b : Bool}, χ.colour l ≠ b → χ.prod b = 1 := fun {b} h => by
    have e : (Finset.univ.filter fun j => χ.colour j = b) = ∅ := by ext j; rw [hall j]; simp [h]
    unfold Bicolouring.prod
    exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_empty _ _)
  have hs : ∀ {b : Bool}, χ.colour l = b → χ.prod b = cs.simple l := fun {b} h => by
    have e : (Finset.univ.filter fun j => χ.colour j = b) = {l} := by ext j; rw [hall j]; simp [h]
    unfold Bicolouring.prod
    exact (Finset.noncommProd_congr e (fun _ _ => rfl) _).trans (Finset.noncommProd_singleton _ _)
  unfold Bicolouring.order
  cases hc : χ.colour l
  · rw [he (b := true) (by rw [hc]; decide), one_mul, hs (b := false) hc]; exact F16.Glue.orderOf_simple cs l
  · rw [he (b := false) (by rw [hc]; decide), mul_one, hs (b := true) hc]; exact F16.Glue.orderOf_simple cs l

end Flat

section Step

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (hL : LABELS cs χ st m i P s' κ τ) (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1

local notation "lkk" => lnk χ hm2 hP hs i κ τ 1

include hM hm2 hst hP hs hF hW in
theorem shift {z z' : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (vO cs χ st m i)) (hz' : 0 < psiV χ st m z' (vO cs χ st m i)) (he : ∀ c, pzz c z = pzz c z') {A : Finset Cl} (hA : z ∈ Stc χ st m A) :
    z' ∈ Stc χ st m A ∧ ∀ a ∈ A, a ≠ vO cs χ st m i → QU χ st m A z' a = QU χ st m A z a := by
  have hAF : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hA)
  have k := fun c => pzz_at hM χ hm2 hst hP hs hF hW hz c hA
  have h1 : ∀ c, vO cs χ st m i ∈ A := fun c => (k c).1
  have hv : vO cs χ st m i ∈ A := by
    have hA1 := hA
    rw [Stc_eq hM χ hm2 hst] at hA1
    obtain ⟨A1, hA1⟩ := hA1
    by_contra hn; exact hz.ne' (hA1.2.1 _ hn)
  have h2 : z' ∈ Stc χ st m A := by
    rw [Stc_eq hM χ hm2 hst]
    exact at_of_lnk hM χ hm2 hst hP hs hF hW 1 hz' hAF hv fun c => by
      have := (k c).2.1
      rw [Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c), he c] at this; exact this
  refine ⟨h2, fun a ha hne => ?_⟩
  obtain ⟨c, x, hx, rfl⟩ := (lnkF_ok hM χ hm2 hst hP hs hF hW 1).sur A hAF hv a ha hne
  rw [← (k c).2.2 x hx, he c]
  exact ((pzz_at hM χ hm2 hst hP hs hF hW hz' c h2).2.2 x hx).symm

/-- the form of a real flat function on the stars near `z₀` -/
def Rep (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (g : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) (T : Finset Cl → Cl → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 z₀, ∀ A, z ∈ Stc χ st m A → g z = ∑ a ∈ A, (T A a : ℂ) * QU χ st m A z a

include hM hm2 hst hP hs hF hW in
/-- the coefficient of `Q_v` does not depend on the facet -/
theorem coef {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (vO cs χ st m i)) {g : (B →₀ ℝ) × (B →₀ ℝ) → ℂ} {T T' : Finset Cl → Cl → ℝ} (h : Rep χ st m z g T) (h' : Rep χ st m z g T') {A A' : Finset Cl} (hA : z ∈ Stc χ st m A) (hA' : z ∈ Stc χ st m A') :
    T A (vO cs χ st m i) = T' A' (vO cs χ st m i) := by
  obtain ⟨y, s, y1, y2, -, s1, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  have hy : 0 < (y z).re := by rw [(y2 z hz).1]; exact hz
  let Z : ℂ → (B →₀ ℝ) × (B →₀ ℝ) := fun b => s (fun c => pzz c z, y z + b)
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hu : Continuous fun b : ℂ => ((fun c => pzz c z, y z + b) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ) := continuous_const.prodMk (continuous_const.add continuous_id)
  have hZ : Tendsto Z (𝓝 0) (𝓝 z) := by
    have h1 : ContinuousAt s (fun c => pzz c z, y z + 0) := s1.continuousAt (ho.mem_nhds (by show 0 < (y z + 0).re; rw [add_zero]; exact hy))
    have h2 : ContinuousAt Z 0 := ContinuousAt.comp (f := fun b : ℂ => ((fun c => pzz c z, y z + b) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ)) h1 hu.continuousAt
    have h3 : Z 0 = z := by show s (_, y z + 0) = z; rw [add_zero]; exact s3 z hz
    have := h2.tendsto; rwa [h3] at this
  have hre : ∀ᶠ b : ℂ in 𝓝 0, 0 < (y z + b).re := by
    have : Continuous fun b : ℂ => (y z + b).re := Complex.continuous_re.comp (continuous_const.add continuous_id)
    exact this.continuousAt.eventually (lt_mem_nhds (by simpa using hy))
  obtain ⟨b, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((((hZ.eventually h).and (hZ.eventually h')).and hre).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
  obtain ⟨b1, b2, b3⟩ := s2 (fun c => pzz c z, y z + b) h3
  have key : ∀ {T : Finset Cl → Cl → ℝ} {A : Finset Cl}, Rep χ st m z g T → (∀ A, Z b ∈ Stc χ st m A → g (Z b) = ∑ a ∈ A, (T A a : ℂ) * QU χ st m A (Z b) a) → z ∈ Stc χ st m A → g (Z b) - g z = T A (vO cs χ st m i) * b := fun {T A} c1 c2 hA => by
    obtain ⟨d1, d2⟩ := shift hM χ hm2 hst hP hs hF hW hz b1 (fun c => (b2 c).symm) hA
    have hv := hA
    have hv1 := d1
    rw [Stc_eq hM χ hm2 hst] at hv hv1
    obtain ⟨A1, hv⟩ := hv
    obtain ⟨A2, hv1⟩ := hv1
    have hvA : vO cs χ st m i ∈ A := by by_contra hn; exact hz.ne' (hv.2.1 _ hn)
    have e1 := (y2 z hz).2 A A1 hv
    have e2 := (y2 _ b1).2 A A2 hv1
    rw [← QU_eq hM χ hm2 hst] at e1 e2
    rw [show (fun c => pzz c (s (fun c => pzz c z, y z + b))) = fun c => pzz c z from funext b2, b3] at e2
    rw [c2 A d1, c1.self_of_nhds A hA, ← Finset.add_sum_erase A _ hvA, ← Finset.add_sum_erase A (fun a => (T A a : ℂ) * QU χ st m A z a) hvA,
      Finset.sum_congr rfl fun a ha => by rw [d2 a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)]]
    have e2' : QU χ st m A (Z b) (vO cs χ st m i) = _ := e2
    rw [e1, e2']; ring
  have e := (key h h1 hA).symm.trans (key h' h2 hA')
  exact_mod_cast mul_right_cancel₀ h4 e

include hM hm2 hst hP hs hF hW in
theorem fl1_lift {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z₀ (vO cs χ st m i)) (hr : ¬ OnMir cs z₀) {g : (B →₀ ℝ) × (B →₀ ℝ) → ℂ} (hg : Fl χ st m z₀ g) :
    ∀ᶠ z₁ in 𝓝 z₀, (∃ T, Rep χ st m z₁ g T ∧ ∀ᶠ z in 𝓝 z₁, ∀ A, z ∈ Stc χ st m A → T A (vO cs χ st m i) = 1) → ∃ T, Rep χ st m z₀ g T ∧ ∀ᶠ z in 𝓝 z₀, ∀ A, z ∈ Stc χ st m A → T A (vO cs χ st m i) = 1 := by
  obtain ⟨T, hT⟩ := hg
  obtain ⟨A₀, hA₀⟩ := stc_ex hM χ hm2 hst z₀
  obtain ⟨T4, hT4, e, e0, e1, -⟩ := (flat4 hM χ hm2 hst hr).2 A₀ hA₀
  have h1 : ∀ z ∈ e.source, ∀ A, z ∈ Stc χ st m A → T A (vO cs χ st m i) = T A₀ (vO cs χ st m i) := fun z hz' A hA => coef hM χ hm2 hst hP hs hF hW hz hT hT ((e1 z hz').2 A hA) hA₀
  filter_upwards [hT.eventually_nhds, e.open_source.mem_nhds e0, pos_near hM χ hm2 hst hz] with z₁ a1 a2 a3
  rintro ⟨T', b1, b2⟩
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z₁
  have h2 : T A₀ (vO cs χ st m i) = 1 := by
    rw [← h1 z₁ a2 A hA, coef hM χ hm2 hst hP hs hF hW a3 a1 b1 hA hA]; exact b2.self_of_nhds A hA
  exact ⟨T, hT, by filter_upwards [e.open_source.mem_nhds e0] with z hz' A hA; rw [h1 z hz' A hA, h2]⟩

end Step

end PLZ5
