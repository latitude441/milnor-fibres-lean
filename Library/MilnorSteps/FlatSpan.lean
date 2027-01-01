/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.FrameSymm
public import Library.MilnorTools.PeriodOdd
public import Library.MilnorSteps.OrthZero

@[expose] public section

/-!
# The action of `ℂ` on the fan side, the rotation, and its uniqueness

HAND PROOF. For a homeomorphism `Φ'` with the properties `IsHolForm`, put `Rt τ = Φ' ∘ e^(τ/κ) ∘ Φ'⁻¹`. This is an action of the additive group `ℂ` (`Rt_add`, `Rt_zero`) and it is continuous. (1) A point in the interior of a star `St(A)` is in no other star, because the coordinates of all vertices of `A` are positive and all facets have the same number of vertices (`inn_uniq`); so it is on no mirror.
The flat coordinates `Q_a`, `a ∈ A`, are a homeomorphism of `St(A)` onto the set of the vectors with real parts `≥ 0` (`pt_ex`). (2) `act_inn`: let `z` be an interior point and let `Re(e^(sσ) Q_a(z)) > 0` for `0 ≤ s ≤ 1`. Let `γ(s)` be the point of the star with the coordinates `e^(sσ) Q_a(z)`. The set of the `s` with `Rt(sσ) z = γ(s)` contains 0, it is closed, and it is open by the local
form of the action in flat coordinates. So it is all of `[0, 1]`. (3) `act_cl`: for a point of the closed star add `δu` to all coordinates, with a `u` that keeps the real parts positive, apply (2), and let `δ → 0`. (4) `rt_dil`, `rt_W`: a real `τ` acts as the scaling by `e^τ`, and the action commutes with `W`. (5) `rt_rot`: `t ↦ Rt(it)` has all the properties `IsRot`: the group law and
the continuity from `Rt`, the property on the stars from (3) with `u = e^(-it/2)`, the mirrors from the reflections in `W`, and the conjugation and `ζ` from the properties of `Φ'`. (6) `good_ex`: each `z` is in a star `St(A)` such that `Im Q_a(z) ≥ 0` for each `a ∈ A` with `Re Q_a(z) = 0`. To see this, move `z` a little by `t > 0` in the dual coordinates of a dual star that contains it. One facet `A` occurs
for arbitrarily small `t`, its star contains `z`, and the real part of `Q_a` at the moved point is `t Im Q_a(z) ≥ 0` if `Re Q_a(z) = 0`. (7) `tilt_pt`: so for small `ε ≥ 0` the rotation by `-ε` keeps `z` in `St(A)` and multiplies each `Q_a` by `e^(-iε)`. (8) `IsRot.uniq`: let two rotations be given. The set of the `s ≥ 0` for which they agree at the angle `-s` is closed and contains 0, and by (6), (7) with each `s` it contains
an interval to the right of `s`. So it is `[0, ∞)`. For positive angles use the group law.

FIDELITY. The file is a support file for the lemma on tilts of the appendix (Lemma A.11) and for Proposition A.13. The first claim of the lemma is `good_ex`, and the formula for small angles is `tilt_pt`; the printed statements are in the folder `MilnorFibres/`. `IsRot` lists the property that the paper uses to define the rotation, together with the other properties that the proofs use.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

open Topology Filter

namespace PLZ5

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

/-- the action of `ℂ` on the fan side: `τ` acts by `Φ ∘ e^(τ/κ) ∘ Φ⁻¹` -/
noncomputable def Rt (χ : Bicolouring cs) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) (τ : ℂ) : (V × V) ≃ₜ (V × V) :=
  ((tv cs).trans (Φ'.symm.trans ((mvH cs (τ / ka χ m)).trans Φ'))).trans (tv cs).symm

theorem Rt_apply (χ : Bicolouring cs) (m : ℕ) (Φ' : VC cs ≃ₜ VC cs) (τ : ℂ) (z : V × V) : Rt χ m Φ' τ z = (tv cs).symm (Φ' (mv cs (τ / ka χ m) (Φ'.symm (tv cs z)))) := rfl

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

theorem Rt_add (Φ' : VC cs ≃ₜ VC cs) (s t : ℂ) (z : V × V) : Rt χ m Φ' (s + t) z = Rt χ m Φ' s (Rt χ m Φ' t z) := by
  rw [Rt_apply, Rt_apply, Rt_apply, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, ← mv_add, add_div]

theorem Rt_zero (Φ' : VC cs ≃ₜ VC cs) (z : V × V) : Rt χ m Φ' 0 z = z := by
  rw [Rt_apply, zero_div, mv_zero, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

theorem Rt_cont1 (Φ' : VC cs ≃ₜ VC cs) (z : V × V) : Continuous fun τ : ℂ => Rt χ m Φ' τ z := by
  have h1 : Continuous fun τ : ℂ => ((τ / ka χ m, Φ'.symm (tv cs z)) : ℂ × VC cs) := (continuous_id.div_const _).prodMk continuous_const
  exact (tv cs).symm.continuous.comp (Φ'.continuous.comp ((mv_cont cs).comp h1))

/-- `z` is an interior point of the star of `A` -/
def Inn (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset Cl) (z : V × V) : Prop := z ∈ Stc χ st m A ∧ ∀ a ∈ A, 0 < psiV χ st m z a

theorem QU_re' (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset Cl) (z : V × V) (a : Cl) : (QU χ st m A z a).re = psiV χ st m z a := by unfold QU; simp

include hM hst hm2 in
theorem card_eq {A A' : Finset Cl} (h : (A : Set Cl) ∈ Fcs χ st m) (h' : (A' : Set Cl) ∈ Fcs χ st m) : A.card = A'.card := by
  have hm : 1 ≤ m := by omega
  rw [(MP hM χ hm2 hst).cd ((mem_Fs hM χ hm hst).2 h), (MP hM χ hm2 hst).cd ((mem_Fs hM χ hm hst).2 h')]

include hM hst hm2 in
/-- an interior point of `St(A)` is in no other star -/
theorem inn_uniq {A A' : Finset Cl} {z : V × V} (h : Inn χ st m A z) (h' : z ∈ Stc χ st m A') : A' = A := by
  have h1 := h'
  rw [Stc_eq hM χ hm2 hst] at h1
  obtain ⟨A1, h1⟩ := h1
  have h2 : A ⊆ A' := fun a ha => by by_contra hn; exact (h.2 a ha).ne' (h1.2.1 a hn)
  exact (Finset.eq_of_subset_of_card_le h2 (card_eq hM χ hm2 hst (stc_fac hM χ hm2 hst h') (stc_fac hM χ hm2 hst h.1)).le).symm

include hM hst hm2 in
/-- an interior point is on no mirror -/
theorem inn_off {A : Finset Cl} {z : V × V} (h : Inn χ st m A z) : ¬ OnMir cs z := fun h1 => by
  obtain ⟨A', h2, a, ha, h3, -⟩ := ((flat3 hM χ hm2 hst).2.2.2.2.1 z).1 h1
  rw [inn_uniq hM χ hm2 hst h h2] at ha
  exact (h.2 a ha).ne' h3

include hM hst hm2 in
/-- the points of the star with given coordinates -/
theorem pt_ex {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) : ∃ p : {q : A → ℂ | ∀ a, 0 ≤ (q a).re} → V × V, Continuous p ∧ (∀ q, p q ∈ Stc χ st m A ∧ ∀ a : A, QU χ st m A (p q) a = q.1 a) ∧
    ∀ z ∈ Stc χ st m A, ∀ q, (∀ a : A, QU χ st m A z a = q.1 a) → z = p q := by
  obtain ⟨ε, hε⟩ := (flat2 hM χ hm2 hst).2.2.2.1 A hA
  refine ⟨fun q => (ε.symm q).1, continuous_subtype_val.comp ε.symm.continuous, fun q => ⟨(ε.symm q).2, fun a => by rw [← hε, ε.apply_symm_apply]⟩, fun z hz q h => ?_⟩
  have : ε ⟨z, hz⟩ = q := Subtype.ext (funext fun a => (hε ⟨z, hz⟩ a).trans (h a))
  rw [← this]; show z = (ε.symm (ε ⟨z, hz⟩)).1; rw [ε.symm_apply_apply]

variable {Φ' : VC cs ≃ₜ VC cs} (hH : IsHolForm cs χ st m Φ')

set_option maxHeartbeats 400000 in
include hM hst hm2 hH in
/-- **the action in the interior of a star**: as long as the real parts stay positive, `τ` multiplies the flat coordinates by `e^τ` -/
theorem act_inn {A : Finset Cl} {z : V × V} (hz : Inn χ st m A z) (σ : ℂ) (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ A, 0 < (Complex.exp (s * σ) * QU χ st m A z a).re) :
    Inn χ st m A (Rt χ m Φ' σ z) ∧ ∀ a ∈ A, QU χ st m A (Rt χ m Φ' σ z) a = Complex.exp σ * QU χ st m A z a := by
  obtain ⟨Φ, hΦ, hP, -, -⟩ := restr hH
  have hA := stc_fac hM χ hm2 hst hz.1
  obtain ⟨p, p1, p2, p3⟩ := pt_ex hM χ hm2 hst hA
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  obtain ⟨γ, γ0, γ1, γ2, γ4⟩ : ∃ γ : unitInterval → V × V, Continuous γ ∧ (∀ s, γ s ∈ Stc χ st m A) ∧ (∀ s : unitInterval, ∀ a ∈ A, QU χ st m A (γ s) a = Complex.exp ((s : ℝ) * σ) * QU χ st m A z a) ∧ z = γ 0 := by
    have hc : Continuous fun s : unitInterval => (⟨fun a => Complex.exp ((s : ℝ) * σ) * QU χ st m A z a, fun a => (h s.1 s.2 a a.2).le⟩ : {q : A → ℂ | ∀ a, 0 ≤ (q a).re}) :=
      Continuous.subtype_mk (continuous_pi fun a => by fun_prop) _
    exact ⟨_, p1.comp hc, fun s => (p2 _).1, fun s a ha => (p2 _).2 ⟨a, ha⟩, p3 z hz.1 _ fun a => by simp⟩
  have γ3 : ∀ s, Inn χ st m A (γ s) := fun s => ⟨γ1 s, fun a ha => by rw [← QU_re' χ st m A, γ2 s a ha]; exact h s.1 s.2 a ha⟩
  let S : Set unitInterval := {s | Rt χ m Φ' ((s : ℝ) * σ) z = γ s}
  have hc1 : Continuous fun s : unitInterval => (((s : ℝ) : ℂ) * σ) := by fun_prop
  have hc2 : Continuous fun s : unitInterval => Rt χ m Φ' ((s : ℝ) * σ) z := (Rt_cont1 χ Φ' z).comp hc1
  have hC : IsClosed S := isClosed_eq hc2 γ0
  have hO : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro s₀ hs₀
    have hreg : Φ'.symm (tv cs (γ s₀)) ∈ Reg cs := by
      have h1 : tv cs (γ s₀) ∈ Reg cs := (reg_mir _).1 (by
        have : (toVC cs).symm (tv cs (γ s₀)) = γ s₀ := (tv cs).symm_apply_apply _
        rw [this]; exact inn_off hM χ hm2 hst (γ3 s₀))
      intro t ht he
      refine h1 t ht ?_
      have := congrArg Φ' he
      rwa [hH.2.1, Homeomorph.apply_symm_apply] at this
    let e₀ : Reg cs := ⟨_, hreg⟩
    have hTT : ∀ τ : ℂ, TT Φ 1 (ex τ e₀) = Rt χ m Φ' (ka χ m * τ) (γ s₀) := fun τ => by
      rw [TT_eq, rm_val, ← hΦ, Rt_apply, mul_div_cancel_left₀ _ hk, ← tv_smul, one_smul]; rfl
    have hT0 : TT Φ 1 e₀ = γ s₀ := by rw [← ex_zero e₀, hTT, mul_zero, Rt_zero]
    obtain ⟨c, c1, c2⟩ := loc_hom χ hM hm2 hst hP e₀
    rw [hT0] at c1 c2
    have t1 : Tendsto (fun s : unitInterval => (((s : ℝ) : ℂ) - ((s₀ : ℝ) : ℂ)) * σ / ka χ m) (𝓝 s₀) (𝓝 0) := by
      have : Continuous fun s : unitInterval => (((s : ℝ) : ℂ) - ((s₀ : ℝ) : ℂ)) * σ / ka χ m := by fun_prop
      have := this.tendsto s₀; simpa using this
    filter_upwards [t1.eventually c2, γ0.continuousAt.eventually (c.open_source.mem_nhds c1.src)] with s ⟨k1, k2⟩ k3
    have k4 : TT Φ 1 (ex ((((s : ℝ) : ℂ) - ((s₀ : ℝ) : ℂ)) * σ / ka χ m) e₀) = Rt χ m Φ' ((s : ℝ) * σ) z := by
      rw [hTT, ← (hs₀ : Rt χ m Φ' ((s₀ : ℝ) * σ) z = γ s₀), ← Rt_add]
      congr 1; field_simp; ring_nf
    rw [k4] at k1 k2
    refine c.injOn k1 k3 (k2.trans ?_)
    obtain ⟨T, hT⟩ := c1.dn
    funext i
    rw [Pi.smul_apply, hT _ c1.src A (γ1 s₀) i, hT _ k3 A (γ1 s) i, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [γ2 s a ha, γ2 s₀ a ha, show ka χ m * ((((s : ℝ) : ℂ) - ((s₀ : ℝ) : ℂ)) * σ / ka χ m) = ((s : ℝ) : ℂ) * σ - ((s₀ : ℝ) : ℂ) * σ by field_simp]
    have : Complex.exp (((s : ℝ) : ℂ) * σ) = Complex.exp (((s : ℝ) : ℂ) * σ - ((s₀ : ℝ) : ℂ) * σ) * Complex.exp (((s₀ : ℝ) : ℂ) * σ) := by rw [← Complex.exp_add]; congr 1; ring
    rw [this]; ring
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hC, hO⟩ ⟨0, by
    show Rt χ m Φ' (((0 : unitInterval) : ℝ) * σ) z = γ 0
    rw [show (((0 : unitInterval) : ℝ) : ℂ) * σ = 0 by simp, Rt_zero]
    exact γ4⟩
  have h1 : Rt χ m Φ' (((1 : unitInterval) : ℝ) * σ) z = γ 1 := (hS ▸ Set.mem_univ (1 : unitInterval) : (1 : unitInterval) ∈ S)
  rw [show (((1 : unitInterval) : ℝ) : ℂ) * σ = σ by simp] at h1
  rw [h1]
  exact ⟨γ3 1, fun a ha => by rw [γ2 1 a ha]; simp⟩

include hM hst hm2 hH in
/-- the same on the closed star, if a small push into the interior is possible -/
theorem act_cl {A : Finset Cl} {z : V × V} (hz : z ∈ Stc χ st m A) (σ u : ℂ) (hu : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (Complex.exp (s * σ) * u).re)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ A, 0 ≤ (Complex.exp (s * σ) * QU χ st m A z a).re) :
    Rt χ m Φ' σ z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (Rt χ m Φ' σ z) a = Complex.exp σ * QU χ st m A z a := by
  have hA := stc_fac hM χ hm2 hst hz
  obtain ⟨p, p1, p2, p3⟩ := pt_ex hM χ hm2 hst hA
  have hs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ δ : ℝ, 0 ≤ δ → ∀ a ∈ A, δ * (Complex.exp (s * σ) * u).re ≤ (Complex.exp (s * σ) * (QU χ st m A z a + δ * u)).re := fun s hs δ hδ a ha => by
    have e : Complex.exp (s * σ) * (QU χ st m A z a + δ * u) = Complex.exp (s * σ) * QU χ st m A z a + δ * (Complex.exp (s * σ) * u) := by ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul]; linarith [h s hs a ha]
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let q : ℝ → {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := fun δ => ⟨fun a => QU χ st m A z a + (|δ| : ℝ) * u, fun a => by
    have := hs 0 h00 |δ| (abs_nonneg _) a a.2
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this
    refine le_trans (mul_nonneg (abs_nonneg _) ?_) this
    have := (hu 0 h00).le; simpa using this⟩
  let q' : ℝ → {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := fun δ => ⟨fun a => Complex.exp σ * (QU χ st m A z a + (|δ| : ℝ) * u), fun a => by
    have := hs 1 h11 |δ| (abs_nonneg _) a a.2
    simp only [Complex.ofReal_one, one_mul] at this
    refine le_trans (mul_nonneg (abs_nonneg _) ?_) this
    have := (hu 1 h11).le; simpa using this⟩
  have cq : Continuous q := Continuous.subtype_mk (continuous_pi fun a => by fun_prop) _
  have cq' : Continuous q' := Continuous.subtype_mk (continuous_pi fun a => by fun_prop) _
  have key : ∀ δ ∈ Set.Ioi (0 : ℝ), Rt χ m Φ' σ (p (q δ)) = p (q' δ) := fun δ hδ => by
    have hδ' : (0 : ℝ) < |δ| := abs_pos.2 (ne_of_gt hδ)
    have e1 : ∀ a ∈ A, QU χ st m A (p (q δ)) a = QU χ st m A z a + (|δ| : ℝ) * u := fun a ha => (p2 (q δ)).2 ⟨a, ha⟩
    have hp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ A, 0 < (Complex.exp (s * σ) * QU χ st m A (p (q δ)) a).re := fun s hs' a ha => by
      rw [e1 a ha]; exact lt_of_lt_of_le (mul_pos hδ' (hu s hs')) (hs s hs' |δ| (abs_nonneg _) a ha)
    have hi : Inn χ st m A (p (q δ)) := ⟨(p2 _).1, fun a ha => by
      have := hp 0 h00 a ha
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at this
      rwa [QU_re'] at this⟩
    obtain ⟨g1, g2⟩ := act_inn hM χ hm2 hst hH hi σ hp
    exact p3 _ g1.1 _ fun a => by rw [g2 a a.2, e1 a a.2]
  have lim : Rt χ m Φ' σ (p (q 0)) = p (q' 0) := by
    have c1 : Continuous fun δ => Rt χ m Φ' σ (p (q δ)) := (Rt χ m Φ' σ).continuous.comp (p1.comp cq)
    have c2 : Continuous fun δ => p (q' δ) := p1.comp cq'
    refine tendsto_nhds_unique ((c1.tendsto 0).mono_left nhdsWithin_le_nhds) (((c2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun δ hδ => (key δ hδ).symm
  have hz0 : z = p (q 0) := p3 z hz _ fun a => by simp [q]
  rw [← hz0] at lim
  rw [lim]
  exact ⟨(p2 _).1, fun a ha => by rw [(p2 (q' 0)).2 ⟨a, ha⟩]; simp [q']⟩

/-- **the rotation** of the fan: a one-parameter group of homeomorphisms with the property (eq:rotstar) of the paper, and its other properties -/
structure IsRot (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : ℝ → (V × V) ≃ₜ (V × V)) : Prop where
  zero : ∀ z, R 0 z = z
  add : ∀ s t z, R (s + t) z = R s (R t z)
  cont : Continuous fun p : ℝ × (V × V) => R p.1 p.2
  /-- (eq:rotstar) -/
  star : ∀ (t : ℝ) A z, |t| < Real.pi / 2 → z ∈ Stc χ st m A → (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a ∈ A, 0 ≤ (Complex.exp (((s * t : ℝ) : ℂ) * Complex.I) * QU χ st m A z a).re) →
    R t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (R t z) a = Complex.exp ((t : ℂ) * Complex.I) * QU χ st m A z a
  /-- it commutes with `W` -/
  grp : ∀ t (w : W) z, R t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (R t z)
  /-- it commutes with the scaling -/
  scl : ∀ t (r : ℝ), 0 < r → ∀ z, R t (r • z) = r • R t z
  /-- it keeps each mirror -/
  mir : ∀ t b, IsRoot cs b → ∀ z, OnM M b (R t z) ↔ OnM M b z
  /-- complex conjugation reverses it -/
  conj : ∀ t z, cjL B (R t (cjL B z)) = R (-t) z
  /-- the rotation by `π/2` is the multiplication by `ζ` -/
  zeta : ∀ z, R (Real.pi / 2) z = ze χ m z

theorem onM_fix {b : V} (hb : IsRoot cs b) : ∃ w, IsRf cs w ∧ (∀ v, ρ cs w v = v - ip M b v • b) ∧ ∀ z, OnM M b z ↔ FUSSRAY.wL cs w z = z := by
  obtain ⟨w, hw, h⟩ := root_rf hb
  have h0 : b ≠ 0 := by
    obtain ⟨β, h1, h2, h3⟩ := rf_root' hw
    rintro rfl
    have := h3 β
    rw [h, map_zero, LinearMap.zero_apply, zero_smul, sub_zero] at this
    have h4 : ip M β β • β = 0 := sub_eq_self.1 this.symm
    exact (smul_eq_zero.1 h4).elim (ip_pos (cs := cs) h2).ne' h2
  exact ⟨w, hw, h, fun z => by rw [mir_wL, ref_fix h0 h, ref_fix h0 h]; rfl⟩

include hM hst hm2 hH in
theorem rt_dil (r : ℝ) (z : V × V) : Rt χ m Φ' (r : ℂ) z = Real.exp r • z := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  have e : ∀ s : ℝ, Complex.exp ((s : ℂ) * r) = (Real.exp (s * r) : ℝ) := fun s => by push_cast; rfl
  obtain ⟨h1, h2⟩ := act_cl hM χ hm2 hst hH hA (r : ℂ) 1 (fun s hs => by rw [e, mul_one, Complex.ofReal_re]; exact Real.exp_pos _)
    (fun s hs a ha => by rw [e, Complex.re_ofReal_mul, QU_re']; exact mul_nonneg (Real.exp_pos _).le ((MP hM χ hm2 hst).psi0 z a))
  obtain ⟨p, p1, p2, p3⟩ := pt_ex hM χ hm2 hst (stc_fac hM χ hm2 hst hA)
  obtain ⟨g1, g2⟩ := (flat5 hM χ hm2 hst).2.1 (Real.exp r) (Real.exp_pos r).le z A hA
  have hq : ∀ a : A, 0 ≤ (Complex.exp r * QU χ st m A z a).re := fun a => by
    rw [← Complex.ofReal_exp, Complex.re_ofReal_mul, QU_re']; exact mul_nonneg (Real.exp_pos _).le ((MP hM χ hm2 hst).psi0 z a)
  rw [p3 _ h1 ⟨fun a => Complex.exp r * QU χ st m A z a, hq⟩ fun a => h2 a a.2, p3 _ g1 ⟨fun a => Complex.exp r * QU χ st m A z a, hq⟩ fun a => by rw [g2 a a.2]; push_cast; rfl]

include hH in
theorem rt_W (τ : ℂ) (w : W) (z : V × V) : Rt χ m Φ' τ (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (Rt χ m Φ' τ z) := by
  have h1 : tv cs (FUSSRAY.wL cs w z) = w • tv cs z := by
    apply (tv cs).symm.injective
    rw [Homeomorph.symm_apply_apply]
    have := tv_smul (cs := cs) w (tv cs z)
    rw [tv_symm, this, ← tv_symm, Homeomorph.symm_apply_apply]
  have h2 : Φ'.symm (w • tv cs z) = w • Φ'.symm (tv cs z) := by apply Φ'.injective; rw [hH.2.1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rw [Rt_apply, Rt_apply, h1, h2, ← mv_smul, hH.2.1]
  exact tv_smul w _

include hM hst hm2 hH in
theorem rt_rot : IsRot cs χ st m (fun t => Rt χ m Φ' ((t : ℂ) * Complex.I)) where
  zero z := by rw [Complex.ofReal_zero, zero_mul, Rt_zero]
  add s t z := by rw [← Rt_add]; congr 2; push_cast; ring
  cont := by
    have h1 : Continuous fun p : ℝ × (V × V) => ((((p.1 : ℂ) * Complex.I) / ka χ m, Φ'.symm (tv cs p.2)) : ℂ × VC cs) :=
      (((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).div_const _).prodMk (Φ'.symm.continuous.comp ((tv cs).continuous.comp continuous_snd))
    exact (tv cs).symm.continuous.comp (Φ'.continuous.comp ((mv_cont cs).comp h1))
  star t A z ht hz h := by
    refine act_cl hM χ hm2 hst hH hz _ (Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I)) (fun s hs => ?_) (fun s hs a ha => by have := h s hs a ha; rwa [show ((s * t : ℝ) : ℂ) * Complex.I = (s : ℂ) * ((t : ℂ) * Complex.I) by push_cast; ring] at this)
    rw [← Complex.exp_add, show (s : ℂ) * ((t : ℂ) * Complex.I) + ((-(t / 2) : ℝ) : ℂ) * Complex.I = (((s - 1 / 2) * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)
    rw [abs_mul]
    have h1 : |s - 1 / 2| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc |s - 1 / 2| * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < _ := by rw [one_mul]; exact ht
  grp t w z := rt_W χ hH _ w z
  scl t r hr z := by
    have h1 := rt_dil hM χ hm2 hst hH (Real.log r)
    rw [Real.exp_log hr] at h1
    rw [← h1, ← h1, ← Rt_add, ← Rt_add, add_comm]
  mir t b hb z := by
    obtain ⟨w, -, -, h⟩ := onM_fix hb
    rw [h, h, ← rt_W χ hH, (Rt χ m Φ' _).injective.eq_iff]
  conj t z := by
    have e : ∀ u : V × V, tv cs (cjL B u) = cj cs (tv cs u) := fun u => by rw [cjH]; show _ = toVC cs (cjL B ((tv cs).symm (tv cs u))); rw [Homeomorph.symm_apply_apply]; rfl
    have e' : ∀ u : VC cs, cjL B ((tv cs).symm u) = (tv cs).symm (cj cs u) := fun u => by apply (tv cs).injective; rw [e, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    have cc : ∀ u : VC cs, cj cs (cj cs u) = u := fun u => by apply (tv cs).symm.injective; rw [← e', ← e']; exact Prod.ext rfl (neg_neg _)
    have h2 : ∀ u, Φ'.symm (cj cs u) = cj cs (Φ'.symm u) := fun u => by apply Φ'.injective; rw [hH.2.2.1, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    rw [Rt_apply, Rt_apply, e, h2, e', ← hH.2.2.1]
    congr 2
    refine vc_inj cs ?_
    rw [cj_vc, vc_mv, vc_mv, cj_vc]
    funext i
    simp only [CLBOUND.CJ_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj, ← Complex.exp_conj, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast; ring
  zeta z := by
    have h1 := hH.2.2.2.1
    have h2 : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I / ka χ m = ((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I := by
      unfold ka; push_cast; field_simp
    rw [Rt_apply, h2, ← zc_mv, h1, Homeomorph.apply_symm_apply]
    show (tv cs).symm (tv cs (ROTCM.rotL B _ ((tv cs).symm (tv cs z)))) = _
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]; rfl

section Tilt

include hM hst hm2 in
/-- **the first claim of the lemma**: a facet at `z` whose coordinates with real part 0 have imaginary part `≥ 0` -/
theorem good_ex (z : V × V) : ∃ A, z ∈ Stc χ st m A ∧ ∀ a ∈ A, psiV χ st m z a = 0 → 0 ≤ (QU χ st m A z a).im := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨A1, D, h⟩ := (MP hM χ hm2 hst).at_ex z
  have hD := h.1.2.1
  have hzD : z ∈ Std χ st m D := by rw [Std_eq hM χ hm2 hst]; exact ⟨A1, (PM.At_dual _).2 h⟩
  obtain ⟨ε, hε⟩ := (flat2 hM χ hm2 hst).2.2.2.2 D hD
  have him : ∀ (u : V × V) (b : Cl), (QL χ st m D u b).im = phiV χ st m u b := fun u b => by rw [QL_eq hM χ hm2 hst]; simp; rfl
  let q : ℝ → {q : D → ℂ | ∀ b, 0 ≤ (q b).im} := fun t => ⟨fun b => QL χ st m D z b + ((t * phiV χ st m z b : ℝ) : ℂ), fun b => by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, him]; exact (MP hM χ hm2 hst).phi0 z b⟩
  have cq : Continuous q := Continuous.subtype_mk (continuous_pi fun a => by fun_prop) _
  let y : ℝ → V × V := fun t => (ε.symm (q t)).1
  have cy : Continuous y := continuous_subtype_val.comp (ε.symm.continuous.comp cq)
  have y1 : ∀ t, y t ∈ Std χ st m D := fun t => (ε.symm (q t)).2
  have y2 : ∀ t, ∀ b ∈ D, QL χ st m D (y t) b = QL χ st m D z b + ((t * phiV χ st m z b : ℝ) : ℂ) := fun t b hb => by rw [← hε (ε.symm (q t)) ⟨b, hb⟩, ε.apply_symm_apply]
  have y0 : y 0 = z := by
    have : ε ⟨z, hzD⟩ = q 0 := Subtype.ext (funext fun b => by rw [hε]; simp [q])
    show (ε.symm (q 0)).1 = z
    rw [← this, ε.symm_apply_apply]
  have hex : ∀ t, ∃ A ∈ (MP hM χ hm2 hst).F, (MP hM χ hm2 hst).At (y t) A D := fun t => by
    have := y1 t
    rw [Std_eq hM χ hm2 hst] at this
    obtain ⟨A, hA⟩ := this
    have hA := (PM.At_dual _).1 hA
    exact ⟨A, ((MP hM χ hm2 hst).lkF hA.1).1, hA⟩
  obtain ⟨A, hAF, hf⟩ := PM.freq (l := 𝓝[>] (0:ℝ)) (S := (MP hM χ hm2 hst).F) (p := fun A t => (MP hM χ hm2 hst).At (y t) A D) hex
  obtain ⟨t0, ht0⟩ := hf.exists
  have hl := ht0.1
  obtain ⟨-, k1, k2, -⟩ := flat2 hM χ hm2 hst
  have hz : (MP hM χ hm2 hst).At z A D := by
    refine ⟨hl, fun i hi => ?_, fun i hi => ?_⟩
    · have ht : Tendsto (fun t => psiV χ st m (y t) i) (𝓝[>] (0:ℝ)) (𝓝 (psiV χ st m (y 0) i)) := (((k1 i).1.comp cy).tendsto 0).mono_left nhdsWithin_le_nhds
      have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (hf.mono fun t h => h.2.1 i hi) ht
      rw [y0] at this; exact this
    · have ht : Tendsto (fun t => phiV χ st m (y t) i) (𝓝[>] (0:ℝ)) (𝓝 (phiV χ st m (y 0) i)) := (((k1 i).2.comp cy).tendsto 0).mono_left nhdsWithin_le_nhds
      have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (hf.mono fun t h => h.2.2 i hi) ht
      rw [y0] at this; exact this
  refine ⟨A, by rw [Stc_eq hM χ hm2 hst]; exact ⟨D, hz⟩, fun a ha h0 => ?_⟩
  obtain ⟨t, ht, ht'⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have ht' : (0 : ℝ) < t := ht'
  have e1 := (k2 A D hl (y t) ((tau_iff hM χ hm2 hst hl _).2 ht)).2.2.2.2.2 a ha
  have e2 := (k2 A D hl z ((tau_iff hM χ hm2 hst hl _).2 hz)).2.2.2.2.2 a ha
  have e3 := (k2 A D hl z ((tau_iff hM χ hm2 hst hl _).2 hz)).2.2.2.1 a ha
  rw [Finset.sum_congr rfl fun b hb => by rw [y2 t b hb, mul_add], Finset.sum_add_distrib, ← e2] at e1
  have e4 : (QU χ st m A z a).im = ∑ b ∈ D, gV χ st m (A : Set Cl) a b * phiV χ st m z b := by
    rw [e3]
    have : ∑ b ∈ D, (gV χ st m (A : Set Cl) a b : ℂ) * phiV χ st m z b = ((∑ b ∈ D, gV χ st m (A : Set Cl) a b * phiV χ st m z b : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; simp
  have e5 : ∑ b ∈ D, (gV χ st m (A : Set Cl) a b : ℂ) * ((t * phiV χ st m z b : ℝ) : ℂ) = ((t * (QU χ st m A z a).im : ℝ) : ℂ) := by
    rw [e4, Finset.mul_sum]; push_cast; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e5] at e1
  have e6 := congrArg Complex.re e1
  rw [Complex.add_re, Complex.ofReal_re, QU_re', QU_re', h0, zero_add] at e6
  have e7 : 0 ≤ psiV χ st m (y t) a := (MP hM χ hm2 hst).psi0 (y t) a
  rw [e6] at e7
  exact nonneg_of_mul_nonneg_right e7 ht'

include hM hst hm2 in
/-- for small `ε ≥ 0` the point `ϱ_(-ε) z` is given by (eq:rotstar) in the facet of `good_ex` -/
theorem tilt_pt (z : V × V) {A : Finset Cl} (hA : z ∈ Stc χ st m A) (hg : ∀ a ∈ A, psiV χ st m z a = 0 → 0 ≤ (QU χ st m A z a).im) :
    ∃ ε₀ > 0, ∀ ro : ℝ → (V × V) ≃ₜ (V × V), IsRot cs χ st m ro → ∀ ε, 0 ≤ ε → ε < ε₀ → (ro (-ε) z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (ro (-ε) z) a = Complex.exp (((-ε : ℝ) : ℂ) * Complex.I) * QU χ st m A z a) ∧
      ∀ a ∈ A, psiV χ st m (ro (-ε) z) a = psiV χ st m z a * Real.cos ε + (QU χ st m A z a).im * Real.sin ε ∧ (0 < psiV χ st m z a → 0 < psiV χ st m (ro (-ε) z) a) := by
  have hre : ∀ (s : ℝ) a, (Complex.exp (((-s : ℝ) : ℂ) * Complex.I) * QU χ st m A z a).re = psiV χ st m z a * Real.cos s + (QU χ st m A z a).im * Real.sin s := fun s a => by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, QU_re']; ring
  have h1 : ∀ᶠ s in 𝓝 (0:ℝ), ∀ a ∈ A, 0 < psiV χ st m z a → 0 < psiV χ st m z a * Real.cos s + (QU χ st m A z a).im * Real.sin s := by
    rw [Filter.eventually_all_finset]
    intro a _
    by_cases h : 0 < psiV χ st m z a
    · have hc : Continuous fun s : ℝ => psiV χ st m z a * Real.cos s + (QU χ st m A z a).im * Real.sin s := by fun_prop
      have := hc.continuousAt (x := 0) |>.eventually (lt_mem_nhds (a := 0) (by simpa using h))
      exact this.mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' h
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨min δ (Real.pi / 2), lt_min hδ (by positivity), fun ro hR ε h0 hε => ?_⟩
  have hpi := Real.pi_pos
  have key : ∀ s, 0 ≤ s → s ≤ ε → ∀ a ∈ A, 0 ≤ psiV χ st m z a * Real.cos s + (QU χ st m A z a).im * Real.sin s := fun s hs hs' a ha => by
    have hsp : s < Real.pi / 2 := lt_of_le_of_lt hs' (lt_of_lt_of_le hε (min_le_right _ _))
    rcases (show 0 ≤ psiV χ st m z a from (MP hM χ hm2 hst).psi0 z a).lt_or_eq with h | h
    · exact (h2 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]; exact lt_of_le_of_lt hs' (lt_of_lt_of_le hε (min_le_left _ _))) a ha h).le
    · rw [← h, zero_mul, zero_add]; exact mul_nonneg (hg a ha h.symm) (Real.sin_nonneg_of_nonneg_of_le_pi hs (by linarith))
  have h3 := hR.star (-ε) A z (by rw [abs_neg, abs_of_nonneg h0]; exact lt_of_lt_of_le hε (min_le_right _ _)) hA fun s hs a ha => by
    rw [show s * -ε = -(s * ε) by ring, hre]
    exact key _ (mul_nonneg hs.1 h0) (by nlinarith [hs.2]) a ha
  refine ⟨h3, fun a ha => ?_⟩
  have h4 := congrArg Complex.re (h3.2 a ha)
  rw [QU_re', hre] at h4
  exact ⟨h4, fun h => by rw [h4]; exact h2 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact lt_of_lt_of_le hε (min_le_left _ _)) a ha h⟩

include hM hst hm2 in
theorem rot_neg {ro ro' : ℝ → (V × V) ≃ₜ (V × V)} (h : IsRot cs χ st m ro) (h' : IsRot cs χ st m ro') (z : V × V) (T : ℝ) (hT : 0 ≤ T) : ro (-T) z = ro' (-T) z := by
  have cr : ∀ {r : ℝ → (V × V) ≃ₜ (V × V)}, IsRot cs χ st m r → Continuous fun s : ℝ => r (-s) z := fun {r} hr => by
    have h1 : Continuous fun s : ℝ => ((-s, z) : ℝ × (V × V)) := continuous_neg.prodMk continuous_const
    exact hr.cont.comp h1
  let S : Set ℝ := {s | ro (-s) z = ro' (-s) z}
  have hC : IsClosed S := isClosed_eq (cr h) (cr h')
  refine (hC.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (a := 0) (b := T) (s := S) (by show ro (-0) z = ro' (-0) z; rw [neg_zero, h.zero, h'.zero]) (fun s hs => ?_) ⟨hT, le_rfl⟩
  have hs1 : ro (-s) z = ro' (-s) z := hs.1
  obtain ⟨A, hA, hg⟩ := good_ex hM χ hm2 hst (ro (-s) z)
  obtain ⟨ε₀, h0, he⟩ := tilt_pt hM χ hm2 hst _ hA hg
  refine mem_nhdsWithin.2 ⟨Set.Iio (s + ε₀), isOpen_Iio, by simp [h0], fun u hu => ?_⟩
  have hu1 : u < s + ε₀ := hu.1
  have hu2 : s < u := hu.2
  obtain ⟨⟨k1, k2⟩, -⟩ := he ro h (u - s) (by linarith) (by linarith)
  obtain ⟨⟨k1', k2'⟩, -⟩ := he ro' h' (u - s) (by linarith) (by linarith)
  obtain ⟨p, p1, p2, p3⟩ := pt_ex hM χ hm2 hst (stc_fac hM χ hm2 hst hA)
  have hre : ∀ a, 0 ≤ (QU χ st m A (ro (-(u - s)) (ro (-s) z)) a).re := fun a => by rw [QU_re']; exact (MP hM χ hm2 hst).psi0 _ a
  show ro (-u) z = ro' (-u) z
  rw [show -u = -(u - s) + -s by ring, h.add, h'.add, ← hs1, p3 _ k1 ⟨fun a => _, fun a => hre a⟩ fun a => rfl]
  exact (p3 _ k1' _ fun a => by rw [k2' a a.2]; exact (k2 a a.2).symm).symm

include hM hst hm2 in
/-- (eq:rotstar) and the group law determine the rotation -/
theorem IsRot.uniq {ro ro' : ℝ → (V × V) ≃ₜ (V × V)} (h : IsRot cs χ st m ro) (h' : IsRot cs χ st m ro') (t : ℝ) (z : V × V) : ro t z = ro' t z := by
  rcases le_total t 0 with ht | ht
  · have := rot_neg hM χ hm2 hst h h' z (-t) (by linarith); rwa [neg_neg] at this
  · have k : ∀ {r : ℝ → (V × V) ≃ₜ (V × V)}, IsRot cs χ st m r → ∀ y, r (-t) (r t y) = y := fun hr y => by rw [← hr.add, neg_add_cancel, hr.zero]
    refine (ro' (-t)).injective ?_
    rw [← rot_neg hM χ hm2 hst h h' (ro t z) t ht, k h, k h']

end Tilt

end A

end PLZ5
