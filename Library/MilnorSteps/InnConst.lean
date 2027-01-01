/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.QuoHty

@[expose] public section

/-!
# Real flat functions of the fan and their continuation along paths

HAND PROOF. A function `g` is flat near `z₀` (`Fl`) if on each star `St(A)` near `z₀` it is a real linear combination of the coordinates `Q^A_a`. (1) `lin_zero`: a real linear form in the coordinates of a chart that is 0 near a point is 0, because the chart is open and one can move in each coordinate direction. (2) `fl_lin`: at a point on no mirror each real flat function is a real linear form in each flat chart.
On one star the coordinates are linear forms in the chart; this gives the coefficients `L_i`. The difference of `g` and the form is 0 on that star, and the flat chart theorem (`flat4`), applied to the coordinates of the star plus this difference, shows that it is 0 on a neighbourhood. (3) `fct_uniq`: let two continuations along a path off the mirrors agree at the start. By (1) and (2) the set of the `t` at which they
agree is open and closed in `[0, 1]`. (4) `inn_fl`: at an interior point of `St(A)` there is only this star, so `Q^A_a` is flat. (5) `of_fac`, `inn_of`: the vertices `v_l` are different and form a facet `O`, and a point with all coordinates at the `v_l` positive is an interior point of `St(O)`, because a star that contains it has all `v_l` as vertices and all facets have the same number of vertices. (6) `pzz_at`, `fl_pull`:
near a point with a positive coordinate at `v_i` the projections to the components of the link of `v_i` map stars to stars and keep the coordinates of the other vertices. So a flat function on a component gives a flat function upstairs; its coefficients are the sums over the vertices with the same image.

FIDELITY. The file is a support file and states no printed result. The structure `IsLoop` fixes what the text of the appendix calls the path of the loop `T_l`: the start, the end, the facets on the way and the turn of the coordinate `Q_l` by the angle `(m+1)π`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false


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

/-- `g` is near `z₀` a real flat function of the fan: on each star `St(A)` a real linear combination of the `Q^A_a` -/
def Fl (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : V × V) (g : V × V → ℂ) : Prop :=
  ∃ T : Finset Cl → Cl → ℝ, ∀ᶠ z in 𝓝 z₀, ∀ A, z ∈ Stc χ st m A → g z = ∑ a ∈ A, (T A a : ℂ) * QU χ st m A z a

/-- `G t`, `0 ≤ t ≤ 1`, is a continuation of real flat functions along `γ` -/
def FCt (χ : Bicolouring cs) (st : B → B) (m : ℕ) (γ : ℝ → V × V) (G : ℝ → V × V → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, Fl χ st m (γ t) (G t) ∧ ∀ᶠ t' in 𝓝[Icc 0 1] t, G t' =ᶠ[𝓝 (γ t')] G t

/-- the vertex `v_l = [v_l; ω_l]` -/
noncomputable abbrev vO (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (l : B) : Cl := LINKM.vt χ st m l (1 : W)

/-- the facet `O = {v_l : l ∈ I}` -/
noncomputable def OF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Finset Cl := Finset.univ.image (vO cs χ st m)

/-- **the path of the loop `T_l`** of (eq:monoM): it starts in the interior of `St(O)`, it is on no mirror, all facets on the way contain `O ∖ v_l`; the continuation of the chart `Q^O` along it turns `Q_l` counterclockwise by the angle `(m+1)π` and keeps
the other coordinates; it ends in the interior of `St(s_l O)` -/
structure IsLoop (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (l : B) (γ : ℝ → V × V) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  reg : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)
  way : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, k ≠ l → 0 < psiV χ st m (γ t) (vO cs χ st m k)
  ini : Inn χ st m (OF cs χ st m) (γ 0)
  turn : ∀ k, ∃ G, FCt χ st m γ G ∧ (G 0 =ᶠ[𝓝 (γ 0)] fun z => QU χ st m (OF cs χ st m) z (vO cs χ st m k)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, G t (γ t) = (if k = l then Complex.exp ((Real.pi * (m + 1) * t : ℝ) * Complex.I) else 1) * QU χ st m (OF cs χ st m) (γ 0) (vO cs χ st m k)
  fin : Inn χ st m (OF cs χ st m) (FUSSRAY.wL cs (cs.simple l) (γ 1))

theorem fl_near {χ : Bicolouring cs} {st : B → B} {m : ℕ} {z₀ : V × V} {g : V × V → ℂ} (h : Fl χ st m z₀ g) : ∀ᶠ z in 𝓝 z₀, Fl χ st m z g := by
  obtain ⟨T, h⟩ := h; exact h.eventually_nhds.mono fun z hz => ⟨T, hz⟩

theorem fl_congr {χ : Bicolouring cs} {st : B → B} {m : ℕ} {z₀ : V × V} {g g' : V × V → ℂ} (h : Fl χ st m z₀ g) (e : g' =ᶠ[𝓝 z₀] g) : Fl χ st m z₀ g' := by
  obtain ⟨T, h⟩ := h; exact ⟨T, by filter_upwards [h, e] with z h1 h2; rwa [h2]⟩

theorem ch_fl {χ : Bicolouring cs} {st : B → B} {m : ℕ} {z₀ z₁ : V × V} {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₀ c) (h1 : z₁ ∈ c.source) (L : B → ℝ) : Fl χ st m z₁ fun z => ∑ i, (L i : ℂ) * c z i := by
  obtain ⟨T, hT⟩ := hc.dn
  refine ⟨fun A a => ∑ i, L i * T A i a, ?_⟩
  filter_upwards [c.open_source.mem_nhds h1] with z hz A hA
  simp only [hT z hz A hA, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- a linear form in the coordinates of a chart that is zero near one point is zero -/
theorem lin_zero {c : OpenPartialHomeomorph (V × V) (B → ℂ)} {z₁ : V × V} (h1 : z₁ ∈ c.source) {L : B → ℝ} (h : ∀ᶠ z in 𝓝 z₁, ∑ i, (L i : ℂ) * c z i = 0) : L = 0 := by
  have h2 := (c.continuousAt_symm (c.map_source h1)).eventually (by rwa [c.left_inv h1])
  have h3 : ∀ᶠ y in 𝓝 (c z₁), ∑ i, (L i : ℂ) * y i = 0 := by
    filter_upwards [h2, c.open_target.mem_nhds (c.map_source h1)] with y a b
    rwa [c.right_inv b] at a
  funext i
  have h4 : Continuous fun t : ℂ => c z₁ + t • (Pi.single i 1 : B → ℂ) := by fun_prop
  have h5 : ∀ᶠ t in 𝓝 (0 : ℂ), ∑ j, (L j : ℂ) * (c z₁ + t • (Pi.single i 1 : B → ℂ)) j = 0 := by
    have h9 : Tendsto (fun t : ℂ => c z₁ + t • (Pi.single i 1 : B → ℂ)) (𝓝 0) (𝓝 (c z₁)) := by simpa using h4.tendsto 0
    exact h9.eventually h3
  obtain ⟨t, h6, h7⟩ := ((h5.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
  have h8 := h3.self_of_nhds
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, h8, zero_add] at h6
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; ring) fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same, mul_one] at h6
  exact_mod_cast (mul_eq_zero.1 h6).resolve_right h7

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- **a real flat function is a real linear form in each chart** -/
theorem fl_lin {z₀ : V × V} (hz : ¬ OnMir cs z₀) {c : OpenPartialHomeomorph (V × V) (B → ℂ)} (hc : FCh χ st m z₀ c) {g : V × V → ℂ} (h : Fl χ st m z₀ g) : ∃ L : B → ℝ, ∀ᶠ z in 𝓝 z₀, g z = ∑ i, (L i : ℂ) * c z i := by
  obtain ⟨T, h⟩ := h
  obtain ⟨As, hAs⟩ := stc_ex hM χ hm2 hst z₀
  obtain ⟨S, hS⟩ := hc.up
  let L : B → ℝ := fun i => ∑ a ∈ As, T As a * S As a i
  obtain ⟨T2, h2⟩ := ch_fl hc hc.src L
  obtain ⟨T4, hT, e, e0, e1, e2, e3, -, -, e4⟩ := (flat4 hM χ hm2 hst hz).2 As hAs
  have k0 : ∀ᶠ z in 𝓝 z₀, z ∈ Stc χ st m As → g z = ∑ i, (L i : ℂ) * c z i := by
    filter_upwards [h, c.open_source.mem_nhds hc.src] with z a b hA
    rw [a As hA]
    simp only [L, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hS z b As hA x hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have k := e4 (fun z a' => e z a' + (g z - ∑ i, (L i : ℂ) * c z i)) (by
    filter_upwards [k0, e.open_source.mem_nhds e0] with z a b hA a'
    rw [a hA, sub_self, add_zero]; exact e2 z b hA a') (fun A hA => ⟨fun a' a => T4 A a' a + T A a - T2 A a, by
    filter_upwards [h, h2, e.open_source.mem_nhds e0] with z a b b' hz1 a'
    rw [e3 A hA z b' hz1 a', a A hz1, b A hz1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring⟩)
  have hne : As.Nonempty := by
    haveI : Nonempty B := hM.1
    have : As.card = Fintype.card B := (MP hM χ hm2 hst).cd ((mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hAs))
    exact Finset.card_pos.1 (this ▸ Fintype.card_pos)
  obtain ⟨a, ha⟩ := hne
  refine ⟨L, k.mono fun z hz => ?_⟩
  have := congrFun hz ⟨a, ha⟩
  linear_combination this

include hM hst hm2 in
/-- two continuations along one path with one start are equal -/
theorem fct_uniq {γ : ℝ → V × V} (hγ : ContinuousOn γ (Icc 0 1)) (hr : ∀ t ∈ Icc (0 : ℝ) 1, ¬ OnMir cs (γ t)) {G G' : ℝ → V × V → ℂ} (h : FCt χ st m γ G) (h' : FCt χ st m γ G') (h0 : G 0 =ᶠ[𝓝 (γ 0)] G' 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, G t =ᶠ[𝓝 (γ t)] G' t := by
  refine RAYM.const_on isPreconnected_Icc (p := fun t => G t =ᶠ[𝓝 (γ t)] G' t) (fun t ht => ?_) (Set.left_mem_Icc.2 zero_le_one) h0
  obtain ⟨c, hc, -⟩ := ch_ex hM χ hm2 hst (hr t ht)
  obtain ⟨L, hL⟩ := fl_lin hM χ hm2 hst (hr t ht) hc (h t ht).1
  obtain ⟨L', hL'⟩ := fl_lin hM χ hm2 hst (hr t ht) hc (h' t ht).1
  filter_upwards [(h t ht).2, (h' t ht).2, (hγ t ht).eventually hL.eventually_nhds, (hγ t ht).eventually hL'.eventually_nhds, (hγ t ht).eventually (c.open_source.mem_nhds hc.src)] with t' a a' b b' d
  have key : (∀ᶠ z in 𝓝 (γ t'), G t z = G' t z) ↔ L = L' := by
    constructor
    · intro e
      have : (fun i => L i - L' i) = 0 := lin_zero d (by
        filter_upwards [e, b, b'] with z e1 e2 e3
        rw [e2, e3] at e1
        simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 e1)
      funext i; exact sub_eq_zero.1 (congrFun this i)
    · rintro rfl; filter_upwards [b, b'] with z e2 e3; rw [e2, e3]
  constructor
  · intro e
    obtain rfl := key.1 (by filter_upwards [e, a, a'] with z e1 e2 e3; rw [← e2, ← e3, e1])
    filter_upwards [hL, hL'] with z e2 e3; rw [e2, e3]
  · intro e
    have : L = L' := by
      have h1 : (fun i => L i - L' i) = 0 := lin_zero hc.src (by
        filter_upwards [e, hL, hL'] with z e1 e2 e3
        rw [e2, e3] at e1
        simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 e1)
      funext i; exact sub_eq_zero.1 (congrFun h1 i)
    filter_upwards [key.2 this, a, a'] with z e1 e2 e3
    rw [e2, e3, e1]

include hM hst hm2 in
/-- near an interior point of `St(A)` the chart `Q^A` is flat -/
theorem inn_fl {A : Finset Cl} {z₀ : V × V} (h : Inn χ st m A z₀) {a : Cl} (ha : a ∈ A) : Fl χ st m z₀ fun z => QU χ st m A z a := by
  obtain ⟨T4, hT, e, e0, e1, -⟩ := (flat4 hM χ hm2 hst (inn_off hM χ hm2 hst h)).2 A h.1
  refine ⟨fun _ b => if b = a then 1 else 0, ?_⟩
  filter_upwards [e.open_source.mem_nhds e0] with z hz A' hA'
  obtain rfl := inn_uniq hM χ hm2 hst h ((e1 z hz).2 A' hA')
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right hb]; simp) fun h => absurd ha h, ite_eq_left rfl]; simp

include hM hst hm2 in
theorem of_fac : (OF cs χ st m : Set Cl) ∈ Fcs χ st m ∧ Function.Injective (vO cs χ st m) := by
  have e : ∀ l, vO cs χ st m l = Vp χ st m 0 m l := fun l => vt_vp hM χ hm2 hst (by split_ifs <;> rfl)
  constructor
  · convert vp_fac hM χ (by omega) hst (Nat.zero_le m) le_rfl using 1
    ext v; simp [OF, e, eq_comm]
  · intro a b h; rw [e, e] at h; exact vp_inj hM χ hm2 hst 0 m (Nat.zero_le m) le_rfl h

include hM hst hm2 in
theorem inn_of {z : V × V} (h : ∀ l, 0 < psiV χ st m z (vO cs χ st m l)) : Inn χ st m (OF cs χ st m) z := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  have h1 := hA
  rw [Stc_eq hM χ hm2 hst] at h1
  obtain ⟨A1, h1⟩ := h1
  have h2 : OF cs χ st m ⊆ A := fun a ha => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha
    by_contra hn; exact (h l).ne' (h1.2.1 _ hn)
  have h3 := Finset.eq_of_subset_of_card_le h2 (card_eq hM χ hm2 hst (stc_fac hM χ hm2 hst hA) (of_fac hM χ hm2 hst).1).le
  exact ⟨h3 ▸ hA, fun a ha => by obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ha; exact h l⟩

theorem mem_OF (l : B) : vO cs χ st m l ∈ OF cs χ st m := Finset.mem_image_of_mem _ (Finset.mem_univ l)

end Flat

section Desc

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

include hM hst hm2 in
theorem pos_near {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z₀ (vO cs χ st m i)) : ∀ᶠ z in 𝓝 z₀, 0 < psiV χ st m z (vO cs χ st m i) :=
  (((crd_all hM χ hm2 hst).1 _).continuousAt).eventually (lt_mem_nhds hz)

include hF hW in
theorem pzz_at {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z (vO cs χ st m i)) (c : Fin r) {A : Finset Cl} (hA : z ∈ Stc χ st m A) :
    vO cs χ st m i ∈ A ∧ pzz c z ∈ Stc (pchi χ (P c)) (s' c) m (lkk c A) ∧ ∀ x ∈ lkk c A, QU (pchi χ (P c)) (s' c) m (lkk c A) (pzz c z) x = QU χ st m A z (ph cs i κ τ 1 c x) := by
  rw [Stc_eq hM χ hm2 hst] at hA
  obtain ⟨A', h⟩ := hA
  obtain ⟨h1, h2, h3⟩ := pz_at hM χ hm2 hst hP hs hF hW 1 c hz h
  refine ⟨h1, by rw [Stc_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c)]; exact h2, fun x hx => ?_⟩
  rw [QU_eq (hP.irr c) (pchi χ (P c)) hm2 (hs c), QU_eq hM χ hm2 hst]; exact h3 x hx

include hF hW in
theorem fl_pull {z₀ : (B →₀ ℝ) × (B →₀ ℝ)} (hz : 0 < psiV χ st m z₀ (vO cs χ st m i)) (c : Fin r) {f : (P c →₀ ℝ) × (P c →₀ ℝ) → ℂ} (h : Fl (pchi χ (P c)) (s' c) m (pzz c z₀) f) : Fl χ st m z₀ fun z => f (pzz c z) := by
  obtain ⟨T, h⟩ := h
  have hc : ContinuousAt (pzz c) z₀ := (pz_cont hM χ hm2 hst hP hs hF hW 1 c).continuousAt (pos_near hM χ hm2 hst hz)
  refine ⟨fun A a => ∑ x ∈ (lkk c A).filter (fun x => ph cs i κ τ 1 c x = a), T (lkk c A) x, ?_⟩
  filter_upwards [hc.eventually h, pos_near hM χ hm2 hst hz] with z a b A hA
  obtain ⟨h1, h2, h3⟩ := pzz_at hM χ hm2 hst hP hs hF hW b c hA
  have hA2 : A ∈ (MP hM χ hm2 hst).F := (mem_Fs hM χ (by omega) hst).2 (stc_fac hM χ hm2 hst hA)
  rw [a _ h2, ← Finset.sum_fiberwise_of_maps_to (t := A) (g := ph cs i κ τ 1 c) fun x hx => (((lnkF_ok hM χ hm2 hst hP hs hF hW 1).one c).mem A hA2 h1 x hx).1]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
  rw [h3 y y1, y2]

end Desc

end PLZ5
