/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LoopsExist

@[expose] public section

/-!
# The star of a vertex as a product, and germs along the fibre

HAND PROOF. (1) `fib_ex`: the star of the vertex `v_i` is the product of the space of the projection `P_v` and a half plane with the coordinate `y`, `Re y > 0`. In the star of a face the coordinate at `v_i` is `y + i t_A(P_v)` with a real continuous function `t_A`, and the other coordinates are constant on the fibres of `P_v`. The properties are those of the fibre theorem
(imported). (2) `Fl1` says that `g` is a flat germ with the coefficient `1` at `v_i`: `g - y` is constant on the fibres near the point. For a flat germ with the real coefficients `T`, the difference of `g` at two points of a fibre is `T(v_i)(y(z) - y(z'))` (`FibD.dif`), and each fibre has other points near a given point (`FibD.oth`). So `Fl1` holds if and only if
the coefficient at `v_i` is `1` (`FibD.rep`, `FibD.of_rep`). (3) `FibD.desc`: so a germ `g` at `z₁` moves along the fibre to the germ `g(S(P_v, y(z₁))) + y - y(z₁)` at each other point of the fibre. (4) `fl1_back`: the coefficient of a flat germ at `v_i` is locally constant near a regular point, so the condition goes from a near point back to the point.

FIDELITY. This is a support file; it states no printed result.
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

section Fibre

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the star `St(v)` of the vertex `v = v_i` -/
def StV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) : Set ((B →₀ ℝ) × (B →₀ ℝ)) := {z | 0 < psiV χ st m z (vO cs χ st m i)}

/-- the star of `v` as a product: `pv = P_v`, `y` the coordinate on the fibre with `Q^A_v = y + i t_A(P_v)`, `S` the inverse of `(P_v, y)` -/
structure FibD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} {P : Fin r → Set B} (pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) (y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ)
    (S : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ → (B →₀ ℝ) × (B →₀ ℝ)) (ta : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) → ℝ) : Prop where
  op : IsOpen (StV cs χ st m i)
  pc : ContinuousOn pv (StV cs χ st m i)
  yc : ContinuousOn y (StV cs χ st m i)
  yre : ∀ z ∈ StV cs χ st m i, 0 < (y z).re
  yq : ∀ z ∈ StV cs χ st m i, ∀ A, z ∈ Stc χ st m A → vO cs χ st m i ∈ A ∧ QU χ st m A z (vO cs χ st m i) = y z + Complex.I * ta A (pv z)
  tc : ∀ A, Continuous (ta A)
  t0 : ∀ A, ta A 0 = 0
  Sc : ContinuousOn S {q | 0 < q.2.re}
  Ss : ∀ q, 0 < q.2.re → S q ∈ StV cs χ st m i ∧ pv (S q) = q.1 ∧ y (S q) = q.2
  Si : ∀ z ∈ StV cs χ st m i, S (pv z, y z) = z
  sh : ∀ z ∈ StV cs χ st m i, ∀ z' ∈ StV cs χ st m i, pv z = pv z' → ∀ A, z ∈ Stc χ st m A → z' ∈ Stc χ st m A ∧ ∀ a ∈ A, a ≠ vO cs χ st m i → QU χ st m A z' a = QU χ st m A z a
  yn : ∀ w ∈ F16.parabolic cs {j | j ≠ i}, ∀ z ∈ StV cs χ st m i, FUSSRAY.wL cs w z ∈ StV cs χ st m i ∧ y (FUSSRAY.wL cs w z) = y z

section Ex

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1

theorem fib_ex : ∃ y S ta, FibD cs χ st m i (fun z c => pzz c z) y S ta := by
  obtain ⟨y, s, y1, y2, y3, s1, s2, s3⟩ := fibre hM χ hm2 hst hP hs hF hW 1
  refine ⟨y, s, _, ⟨isOpen_lt continuous_const ((crd_all hM χ hm2 hst).1 _), continuousOn_pi.2 fun c => pz_cont hM χ hm2 hst hP hs hF hW 1 c, y1, fun z hz => ?_, fun z hz A hA => ?_, fun A => (y3 A).1, fun A => (y3 A).2, s1, fun q hq => ⟨(s2 q hq).1, funext (s2 q hq).2.1, (s2 q hq).2.2⟩, s3, fun z hz z' hz' he A hA => ?_, fun w hw z hz => ?_⟩⟩
  · rw [(y2 z hz).1]; exact hz
  · have hA1 := hA
    rw [Stc_eq hM χ hm2 hst] at hA1
    obtain ⟨A1, hA1⟩ := hA1
    refine ⟨by by_contra hn; exact (show 0 < psiV χ st m z (vO cs χ st m i) from hz).ne' (hA1.2.1 _ hn), ?_⟩
    rw [QU_eq hM χ hm2 hst]; exact (y2 z hz).2 A A1 hA1
  · exact shift hM χ hm2 hst hP hs hF hW hz hz' (fun c => congrFun he c) hA
  · have hfix := (LINKM.fix_om hM χ i w).2 hw
    obtain ⟨u, hu⟩ := LINKM.split_ex' (cs := cs) hP hw
    have e1 : (1 : W) * w * 1⁻¹ = w := by group
    have a := pz_n hM χ hm2 hst hP hs hF hW hfix hu 1 hz
    have b := y_n hM χ hm2 hst hP hs hF hW hfix hu 1 (y := y) (fun z hz => (y2 z hz).2) hz
    rw [e1] at a b
    exact ⟨hz.trans_eq a.1.symm, b⟩

end Ex

variable {χ : Bicolouring cs} {m : ℕ} {st : B → B} {i : B} {r : ℕ} {P : Fin r → Set B} {pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)} {y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ}
    {S : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ → (B →₀ ℝ) × (B →₀ ℝ)}

variable {ta : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) → ℝ}

/-- a real flat germ at `z₀` with the coefficient 1 at `Q_v`: `g - y` is constant on the fibres of `P_v` near `z₀` -/
def Fl1 (χ : Bicolouring cs) (st : B → B) (m : ℕ) (pv : (B →₀ ℝ) × (B →₀ ℝ) → ∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) (y : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (g : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) : Prop :=
  Fl χ st m z₀ g ∧ ∃ U ∈ 𝓝 z₀, ∀ z ∈ U, ∀ z' ∈ U, pv z = pv z' → g z - y z = g z' - y z'

theorem fl1_congr {z₀ g g'} (h : Fl1 χ st m pv y z₀ g) (e : g' =ᶠ[𝓝 z₀] g) : Fl1 χ st m pv y z₀ g' := by
  obtain ⟨h1, U, hU, h2⟩ := h
  exact ⟨fl_congr h1 e, U ∩ {z | g' z = g z}, inter_mem hU e, fun z hz z' hz' k => by rw [show g' z = g z from hz.2, show g' z' = g z' from hz'.2]; exact h2 z hz.1 z' hz'.1 k⟩

theorem fl1_near {z₀ g} (h : Fl1 χ st m pv y z₀ g) : ∀ᶠ z in 𝓝 z₀, Fl1 χ st m pv y z g := by
  obtain ⟨h1, U, hU, h2⟩ := h
  filter_upwards [fl_near h1, eventually_mem_nhds_iff.2 hU] with z a b
  exact ⟨a, U, b, h2⟩

variable (D : FibD cs χ st m i pv y S ta)

include D

theorem FibD.ne {z} (hz : z ∈ StV cs χ st m i) : StV cs χ st m i ∈ 𝓝 z := D.op.mem_nhds hz

/-- the difference on a fibre -/
theorem FibD.dif {z z' A} (hz : z ∈ StV cs χ st m i) (hz' : z' ∈ StV cs χ st m i) (e : pv z = pv z') (hA : z ∈ Stc χ st m A) (T : Cl → ℝ) :
    ∑ a ∈ A, (T a : ℂ) * QU χ st m A z a - ∑ a ∈ A, (T a : ℂ) * QU χ st m A z' a = T (vO cs χ st m i) * (y z - y z') := by
  obtain ⟨h1, h2⟩ := D.sh z hz z' hz' e A hA
  obtain ⟨h3, h4⟩ := D.yq z hz A hA
  obtain ⟨-, h5⟩ := D.yq z' hz' A h1
  rw [← Finset.add_sum_erase A _ h3, ← Finset.add_sum_erase A (fun a => (T a : ℂ) * QU χ st m A z' a) h3,
    Finset.sum_congr rfl fun a ha => by rw [← h2 a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)], h4, h5, e]
  ring

/-- on each fibre near `z₀` there are other points near `z₀` -/
theorem FibD.oth {z₀} (hz : z₀ ∈ StV cs χ st m i) {U : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hU : U ∈ 𝓝 z₀) : ∀ᶠ z in 𝓝 z₀, ∃ z' ∈ U, z' ∈ StV cs χ st m i ∧ pv z' = pv z ∧ y z' ≠ y z := by
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have h1 : ContinuousAt S (pv z₀, y z₀) := D.Sc.continuousAt (ho.mem_nhds (D.yre z₀ hz))
  have h2 : S (pv z₀, y z₀) = z₀ := D.Si z₀ hz
  have h3 : ∀ᶠ q in 𝓝 (pv z₀, y z₀), S q ∈ U := h1.eventually (by rw [h2]; exact hU)
  have h4 : Tendsto (fun p : ((B →₀ ℝ) × (B →₀ ℝ)) × ℂ => (pv p.1, y p.1 + p.2)) (𝓝 (z₀, 0)) (𝓝 (pv z₀, y z₀)) := by
    have a : ContinuousAt (fun p : ((B →₀ ℝ) × (B →₀ ℝ)) × ℂ => (pv p.1, y p.1 + p.2)) (z₀, 0) :=
      ContinuousAt.prodMk (ContinuousAt.comp (g := pv) (D.pc.continuousAt (D.ne hz)) continuousAt_fst) ((ContinuousAt.comp (g := y) (D.yc.continuousAt (D.ne hz)) continuousAt_fst).add continuousAt_snd)
    have := a.tendsto; simpa using this
  have h5 : ∀ᶠ p in 𝓝 ((z₀, 0) : ((B →₀ ℝ) × (B →₀ ℝ)) × ℂ), S (pv p.1, y p.1 + p.2) ∈ U ∧ 0 < (y p.1 + p.2).re := h4.eventually (h3.and (ho.mem_nhds (D.yre z₀ hz)))
  rw [nhds_prod_eq] at h5
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h5
  obtain ⟨b, hb1, hb2⟩ := ((hb.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
  filter_upwards [ha] with z hz'
  obtain ⟨c1, c2⟩ := hab hz' hb1
  obtain ⟨d1, d2, d3⟩ := D.Ss (pv z, y z + b) c2
  exact ⟨_, c1, d1, d2, by rw [d3]; simpa using hb2⟩

theorem FibD.rep {z₀ g} (hz : z₀ ∈ StV cs χ st m i) (h : Fl1 χ st m pv y z₀ g) : ∃ T, Rep χ st m z₀ g T ∧ ∀ᶠ z in 𝓝 z₀, ∀ A, z ∈ Stc χ st m A → T A (vO cs χ st m i) = 1 := by
  obtain ⟨⟨T, hT⟩, U, hU, h2⟩ := h
  refine ⟨T, hT, ?_⟩
  filter_upwards [D.oth hz (inter_mem hU hT), D.ne hz, hU, hT] with z ⟨z', a1, a2, a3, a4⟩ b1 b2 b3 A hA
  have k := D.dif b1 a2 a3.symm hA (T A)
  rw [← b3 A hA, ← a1.2 A (D.sh z b1 z' a2 a3.symm A hA).1] at k
  have k2 := h2 z b2 z' a1.1 a3.symm
  have k3 : ((T A (vO cs χ st m i) : ℂ) - 1) * (y z - y z') = 0 := by linear_combination -k + k2
  have := (mul_eq_zero.1 k3).resolve_right (sub_ne_zero.2 a4.symm)
  exact_mod_cast sub_eq_zero.1 this

theorem FibD.of_rep {z₀ g T} (hz : z₀ ∈ StV cs χ st m i) (hT : Rep χ st m z₀ g T) (h1 : ∀ᶠ z in 𝓝 z₀, ∀ A, z ∈ Stc χ st m A → T A (vO cs χ st m i) = 1) (hex : ∀ z, ∃ A, z ∈ Stc χ st m A) : Fl1 χ st m pv y z₀ g := by
  refine ⟨⟨T, hT⟩, _, inter_mem (inter_mem hT h1) (D.ne hz), fun z ⟨⟨a1, a2⟩, a3⟩ z' ⟨⟨b1, b2⟩, b3⟩ e => ?_⟩
  obtain ⟨A, hA⟩ := hex z
  have k := D.dif a3 b3 e hA (T A)
  rw [← a1 A hA, ← b1 A (D.sh z a3 z' b3 e A hA).1, a2 A hA] at k
  push_cast at k
  linear_combination k

/-- **the transport of a germ along the fibre** -/
theorem FibD.desc (hex : ∀ z, ∃ A, z ∈ Stc χ st m A) {z₁ z₂ g} (hz1 : z₁ ∈ StV cs χ st m i) (hz2 : z₂ ∈ StV cs χ st m i) (e : pv z₁ = pv z₂) (h : Fl1 χ st m pv y z₁ g) :
    Fl1 χ st m pv y z₂ (fun ζ => g (S (pv ζ, y z₁)) + y ζ - y z₁) ∧ ∀ᶠ z in 𝓝 z₁, g z = g (S (pv z, y z₁)) + y z - y z₁ := by
  obtain ⟨T, hT, h1⟩ := D.rep hz1 h
  obtain ⟨-, U, hU, h2⟩ := h
  have ho : IsOpen {q : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ | 0 < q.2.re} := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
  have hS : ContinuousAt S (pv z₁, y z₁) := D.Sc.continuousAt (ho.mem_nhds (D.yre z₁ hz1))
  have t : ∀ {z}, z ∈ StV cs χ st m i → pv z = pv z₁ → Tendsto (fun ζ => S (pv ζ, y z₁)) (𝓝 z) (𝓝 z₁) := fun {z} hz ez => by
    have a : ContinuousAt (fun ζ => ((pv ζ, y z₁) : (∀ c, (P c →₀ ℝ) × (P c →₀ ℝ)) × ℂ)) z := (D.pc.continuousAt (D.ne hz)).prodMk continuousAt_const
    have b : ContinuousAt (fun ζ => S (pv ζ, y z₁)) z := ContinuousAt.comp (g := S) (by rw [ez]; exact hS) a
    have := b.tendsto; rwa [ez, D.Si z₁ hz1] at this
  constructor
  · refine D.of_rep hz2 (T := T) ?_ ?_ hex
    · filter_upwards [(t hz2 e.symm).eventually (hT.and h1), D.ne hz2] with ζ ⟨a1, a2⟩ a3 A hA
      obtain ⟨d1, d2, d3⟩ := D.Ss (pv ζ, y z₁) (D.yre z₁ hz1)
      have hA' := (D.sh ζ a3 _ d1 d2.symm A hA).1
      have k := D.dif a3 d1 d2.symm hA (T A)
      rw [← a1 A hA', a2 A hA', d3] at k
      push_cast at k
      linear_combination -k
    · filter_upwards [(t hz2 e.symm).eventually h1, D.ne hz2] with ζ a2 a3 A hA
      obtain ⟨d1, d2, d3⟩ := D.Ss (pv ζ, y z₁) (D.yre z₁ hz1)
      exact a2 A (D.sh ζ a3 _ d1 d2.symm A hA).1
  · filter_upwards [hU, (t hz1 rfl).eventually hU] with z a b
    obtain ⟨d1, d2, d3⟩ := D.Ss (pv z, y z₁) (D.yre z₁ hz1)
    have := h2 z a _ b d2.symm
    rw [d3] at this
    linear_combination this

end Fibre

section Back

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

variable (hP : Comps M {i} P) (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j))

variable (hF : FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ)

local notation "pzz" => pz hM χ hm2 hst hP hs hF hW 1

include hP hs hF hW in
/-- the coefficient 1 goes from a near regular point to `z₀` -/
theorem fl1_back {y S ta} (D : FibD cs χ st m i (fun z c => pzz c z) y S ta) {z₀ g} (hz : z₀ ∈ StV cs χ st m i) (hr : ¬ OnMir cs z₀) (hg : Fl χ st m z₀ g) : ∀ᶠ z₁ in 𝓝 z₀, Fl1 χ st m (fun z c => pzz c z) y z₁ g ↔ Fl1 χ st m (fun z c => pzz c z) y z₀ g := by
  have h0 := fl1_lift hM χ hm2 hst hP hs hF hW hz hr hg
  by_cases h : Fl1 χ st m (fun z c => pzz c z) y z₀ g
  · filter_upwards [fl1_near h] with z hz'; exact ⟨fun _ => h, fun _ => hz'⟩
  · filter_upwards [h0, D.ne hz] with z a b
    refine ⟨fun h1 => ?_, fun h1 => absurd h1 h⟩
    obtain ⟨T, h2, h3⟩ := a (D.rep b h1)
    exact D.of_rep hz h2 h3 (stc_ex hM χ hm2 hst)

end Back

end PLZ5
