/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.NonnegIff
public import Library.MilnorTools.ExpNonneg

@[expose] public section

/-!
# Canonical decompositions in a window of the doubled fan

HAND PROOF. A canonical decomposition of `v` is `v = ∑ e_z d_z` with `e_z > 0` over a compatible family `Z` of places in the window of the frame `s`. (1) `canon_T`, existence: the clusters of the frame cover the space (`SGINST.cov`), so `v` is a combination with
coefficients `≥ 0` of the roots of one cluster. Keep the places with a positive coefficient. They are compatible, because the roots of one cluster at different times have pairing 0. (2) `late_nonpos`: let `a` be a place that is not in `Z` and not earlier than the members of
`Z`. Then the pairing of `v` with `l_a` is `≤ 0`, because each `d_z` with `z` at the same time and `z ≠ a` has pairing 0 with `l_a` and each earlier one has pairing `≤ 0`. (3) `uniq`, uniqueness, by induction on `|Z| + |Z'|`: let `a` be a latest place of
`Z ∪ Z'`. If `a` is in `Z`, the pairing of `v` with `l_a` is the coefficient `e_a > 0` (`tri1`); by (2) `a` is in `Z'` also, with the same coefficient. Subtract `e_a d_a` from both and use the induction. (4) `canon_fun`: for a function `u` with slacks `≥ 0`, the piecewise linear
function of the cluster of (1) is a linear form `q` that equals `u` at the members of the cluster and is `≤ u` at all places of the window. By (3) its value at `v` is `∑ e_z u(z)` for the given decomposition. (5) `slack_N` shows that the positive part of the pairing with a
later place has slacks `≥ 0`, by the sign law of one level (`level_sign`). `nn_root`, `nn_sum` and `nh` are the sign facts for the roots of the window: a root has the sign `≥ 0` against each place of the window, and a root `h` times later has a sign `≤ 0`.

FIDELITY. A support file. It states no printed result. `W` is any finite irreducible Coxeter group.
-/

namespace FANCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

def Lif (χ : Bicolouring cs) (a : B → B →₀ ℝ) (x : ℤ × B) : Prop :=
  Pl χ x ∧ ∃ (i : B) (m : ℤ), x.1 = time χ (a i) m ∧ dd χ x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (lft χ m (a i))

/-- `(Z, e)` is a canonical decomposition of `v` in the window `[s - 1, s + h]` of frame `s`. -/
def Can (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) : Prop :=
  Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • dd χ z

end Defs

/-- A canonical decomposition is unique. -/
def UNIQUE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (v : B →₀ ℝ) (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ),
      Can χ ω s v Z e → Can χ ω s v Z' e' → Z = Z' ∧ ∀ z ∈ Z, e z = e' z

end FANCONE

namespace FANCONE

open F1 F16 F74 FANCHAR FANPLACE FANWEIGHT SGINST

open HXT41 (levIdx)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω in
theorem canon_T (s : ℤ) (v : B →₀ ℝ) : ∃ (T : ℤ → Finset (B →₀ ℝ)) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), SGAL.Clu (gal cs χ hM) T ∧ (∀ z ∈ Z, rt cs χ z.1 z.2 ∈ T z.1) ∧
    Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • dd χ z := by
  classical
  obtain ⟨T, hT, k, hk, he⟩ := SGINST.cov cs χ hM (s - 1) (ρ (χ.prod false) v)
  let e : ℤ × B → ℝ := fun x => k (x.1 - (s - 1)).toNat (rt cs χ x.1 x.2)
  let Z : Finset (ℤ × B) := ((Finset.Icc (s - 1) (s + χ.order)) ×ˢ Finset.univ).filter fun x => Pl χ x ∧ rt cs χ x.1 x.2 ∈ T x.1 ∧ 0 < e x
  have mZ : ∀ x, x ∈ Z ↔ (s - 1 ≤ x.1 ∧ x.1 ≤ s + χ.order) ∧ Pl χ x ∧ rt cs χ x.1 x.2 ∈ T x.1 ∧ 0 < e x := fun x => by simp [Z]
  refine ⟨T, Z, e, hT, fun z hz => ((mZ z).1 hz).2.2.1, ⟨fun x hx => ?_, fun x hx y hy hne hyx => ?_⟩, fun z hz => ((mZ z).1 hz).2.2.2, ?_⟩
  · have := (mZ x).1 hx
    exact ⟨this.2.1, this.1.1, by omega⟩
  · have hx' := (mZ x).1 hx
    have hy' := (mZ y).1 hy
    rcases lt_or_eq_of_le hyx with h | h
    · rw [ipdl cs χ hM hω hx'.2.1]
      exact hT.van y.1 x.1 _ _ hy'.2.2.1 hx'.2.2.1 h (by rw [SGINST.gal_h]; omega)
    · rw [n1e cs χ hM hω hy'.2.1 hx'.2.1 h, ite_eq_right (Ne.symm hne)]
  · have h1 : v = ρ (χ.prod false) (ρ (χ.prod false) v) := (c0c0 cs χ v).symm
    rw [h1, he, map_sum]
    simp only [map_sum, map_smul]
    rw [Finset.sum_sigma']
    symm
    have hsub : ∑ x ∈ (Finset.range ((gal cs χ hM).h + 2)).sigma (fun n => T (s - 1 + n)), k x.1 x.2 • ρ (χ.prod false) x.2 =
        ∑ x ∈ ((Finset.range ((gal cs χ hM).h + 2)).sigma (fun n => T (s - 1 + n))).filter (fun x => 0 < k x.1 x.2), k x.1 x.2 • ρ (χ.prod false) x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
      have : k x.1 x.2 = 0 := le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)) (hk _ _)
      rw [this, zero_smul]
    rw [hsub]
    refine Finset.sum_bij (fun x _ => (⟨(x.1 - (s - 1)).toNat, rt cs χ x.1 x.2⟩ : (_ : ℕ) × (B →₀ ℝ))) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun y hy => ?_) (fun x hx => ?_)
    · have hx' := (mZ x).1 hx
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SGINST.gal_h]
      refine ⟨⟨by simp only; omega, ?_⟩, hx'.2.2.2⟩
      simp only
      rw [show s - 1 + ((x.1 - (s - 1)).toNat : ℤ) = x.1 by omega]; exact hx'.2.2.1
    · have hx' := (mZ x).1 hx
      have hy' := (mZ y).1 hy
      rw [Sigma.mk.injEq] at h
      exact place_eq cs χ (by omega) (eq_of_heq h.2)
    · obtain ⟨n, a⟩ := y
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SGINST.gal_h] at hy
      obtain ⟨⟨hn, ha⟩, hpos⟩ := hy
      simp only at hn ha hpos
      obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hT.sub _ ha)
      have e1 : (s - 1 + (n : ℤ) - (s - 1)).toNat = n := by omega
      refine ⟨(s - 1 + n, i), (mZ _).2 ⟨⟨by simp only; omega, by simp only; omega⟩, hi, ha, by simp only [e, e1]; exact hpos⟩, by simp only [e1]⟩
    · simp only [e]; rw [dd_rt]

include hω in
/-- The pairing of a vector with `l_y` in the moved frame. -/
theorem ipv {y : ℤ × B} (hy : Pl χ y) (v : B →₀ ℝ) : ip M v (ll χ ω y) = (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2)) (ρ (χ.prod false) v) := by
  rw [ll_xv cs χ hω hy]
  conv_lhs => rw [← c0c0 cs χ v]
  rw [ip_rep, ip_symm]; rfl

theorem fam_mono {s : ℤ} {Z Z' : Finset (ℤ × B)} (hZ : Fam χ ω s Z) (h : Z' ⊆ Z) : Fam χ ω s Z' :=
  ⟨fun x hx => hZ.1 x (h hx), fun x hx y hy => hZ.2 x (h hx) y (h hy)⟩

include hM hω in
/-- A place that is not in the family and not earlier than its members. -/
theorem late_nonpos {s : ℤ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Fam χ ω s Z) (he : ∀ z ∈ Z, 0 < e z) {a : ℤ × B} (ha : Pl χ a) (h1 : a.1 ≤ s + χ.order + 1)
    (hl : ∀ z ∈ Z, z.1 ≤ a.1) (hn : a ∉ Z) : ip M (∑ z ∈ Z, e z • dd χ z) (ll χ ω a) ≤ 0 := by
  rw [ip_sum]
  refine Finset.sum_nonpos fun z hz => ?_
  rw [ip_smul]
  refine mul_nonpos_of_nonneg_of_nonpos (he z hz).le ?_
  obtain ⟨p1, p2, p3⟩ := hZ.1 z hz
  rcases (hl z hz).eq_or_lt with h | h
  · rw [n1e cs χ hM hω p1 ha h, ite_eq_right (by rintro rfl; exact hn hz)]
  · exact n2 cs χ hM hω p1 ha (by omega) (by omega)

include hM hω in
theorem uniq {s : ℤ} : ∀ (n : ℕ) (v : B →₀ ℝ) (Z Z' : Finset (ℤ × B)) (e e' : ℤ × B → ℝ), Z.card + Z'.card ≤ n → Can χ ω s v Z e → Can χ ω s v Z' e' →
    Z = Z' ∧ ∀ z ∈ Z, e z = e' z := by
  classical
  intro n
  induction n with
  | zero =>
    intro v Z Z' e e' hn _ _
    have h1 : Z = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : Z' = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h1 h2; exact ⟨rfl, fun z hz => absurd hz (Finset.notMem_empty z)⟩
  | succ n ih =>
    intro v Z Z' e e' hn hc hc'
    rcases (Z ∪ Z').eq_empty_or_nonempty with h0 | h0
    · rw [Finset.union_eq_empty] at h0
      obtain ⟨rfl, rfl⟩ := h0; exact ⟨rfl, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Z ∪ Z') (fun z => z.1) h0
    have l1 : ∀ z ∈ Z, z.1 ≤ a.1 := fun z hz => hmax z (Finset.mem_union_left _ hz)
    have l2 : ∀ z ∈ Z', z.1 ≤ a.1 := fun z hz => hmax z (Finset.mem_union_right _ hz)
    have aux : ∀ (Y Y' : Finset (ℤ × B)) (f f' : ℤ × B → ℝ), Can χ ω s v Y f → Can χ ω s v Y' f' → (∀ z ∈ Y, z.1 ≤ a.1) → (∀ z ∈ Y', z.1 ≤ a.1) → a ∈ Y → a ∈ Y' := by
      intro Y Y' f f' h h' m1 m2 hY
      by_contra hY'
      have e1 := tri1 cs χ hM hω h.1 f h.2.2 hY (fun z hz hlt => absurd (m1 z hz) (not_le.2 hlt))
      have e2 := late_nonpos cs χ hM hω h'.1 h'.2.1 (h.1.1 a hY).1 (h.1.1 a hY).2.2 m2 hY'
      rw [← h'.2.2, ← e1] at e2
      exact absurd (h.2.1 a hY) (not_lt.2 e2)
    have a1 : a ∈ Z := by
      rcases Finset.mem_union.1 ha with h | h
      · exact h
      · exact aux Z' Z e' e hc' hc l2 l1 h
    have a2 : a ∈ Z' := aux Z Z' e e' hc hc' l1 l2 a1
    have e1 := tri1 cs χ hM hω hc.1 e hc.2.2 a1 (fun z hz hlt => absurd (l1 z hz) (not_le.2 hlt))
    have e2 := tri1 cs χ hM hω hc'.1 e' hc'.2.2 a2 (fun z hz hlt => absurd (l2 z hz) (not_le.2 hlt))
    have c1 := Finset.card_erase_add_one a1
    have c2 := Finset.card_erase_add_one a2
    have er : ∀ (Y : Finset (ℤ × B)) (f : ℤ × B → ℝ), Can χ ω s v Y f → a ∈ Y → Can χ ω s (v - f a • dd χ a) (Y.erase a) f := fun Y f h hY =>
      ⟨fam_mono cs χ h.1 (Finset.erase_subset _ _), fun z hz => h.2.1 z (Finset.mem_of_mem_erase hz), by
        rw [h.2.2, ← Finset.add_sum_erase Y (fun z => f z • dd χ z) hY]; simp⟩
    have h2 := er Z' e' hc' a2
    rw [e2.trans e1.symm] at h2
    obtain ⟨r1, r2⟩ := ih _ _ _ e e' (by omega) (er Z e hc a1) h2
    refine ⟨by rw [← Finset.insert_erase a1, r1, Finset.insert_erase a2], fun z hz => ?_⟩
    by_cases hza : z = a
    · rw [hza, e1, e2]
    · exact r2 z (Finset.mem_erase.2 ⟨hza, hz⟩)

theorem unique : UNIQUE := fun B W _ _ M _ _ cs hM χ ω hω s v Z Z' e e' h h' => uniq cs χ hM hω _ v Z Z' e e' le_rfl h h'

include hM hω in
/-- The linear form of a canonical decomposition for a function with nonnegative slacks. -/
theorem canon_fun {s : ℤ} {v : B →₀ ℝ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hc : Can χ ω s v Z e) {u : ℤ → (B →₀ ℝ) → ℝ} (hu : (gal cs χ hM).Slack s u) :
    ∃ q : (B →₀ ℝ) →ₗ[ℝ] ℝ, q v = ∑ z ∈ Z, e z * u z.1 (rt cs χ z.1 z.2) ∧ ∀ x, Pl χ x → s - 1 ≤ x.1 → x.1 ≤ s + χ.order → q (dd χ x) ≤ u x.1 (rt cs χ x.1 x.2) := by
  obtain ⟨T, Z', e', hT, hTZ, h1, h2, h3⟩ := canon_T cs χ hM hω s v
  obtain ⟨rfl, he⟩ := unique B W M cs hM χ ω hω s v Z Z' e e' hc ⟨h1, h2, h3⟩
  have hk : ∀ x, ρ (χ.prod false) (dd χ x) = rt cs χ x.1 x.2 := fun x => by rw [dd_rt, c0c0]
  refine ⟨((gal cs χ hM).pf T (s - 1) u).comp (ρ (χ.prod false)), ?_, fun x hx g1 g2 => ?_⟩
  · conv_lhs => rw [hc.2.2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [map_smul, smul_eq_mul, LinearMap.comp_apply, hk]
    obtain ⟨p1, p2, p3⟩ := h1.1 z hz
    have e0 : s - 1 + ((z.1 - (s - 1)).toNat : ℤ) = z.1 := by omega
    have := SGAL.Gal.pf_mem hT (s - 1) u (n0 := (z.1 - (s - 1)).toNat) (by rw [SGINST.gal_h]; omega) (j := rt cs χ z.1 z.2) (by rw [e0]; exact hTZ z hz)
    rw [this, e0]
  · rw [LinearMap.comp_apply, hk]
    exact SGAL.Gal.pf_le hT s hu g1 (by rw [SGINST.gal_h]; exact g2) (mem_fr cs χ hM hx)

include hM hω in
theorem slack_N {s : ℤ} {y : ℤ × B} (hy : Pl χ y) (h1 : s + 1 ≤ y.1) (h2 : y.1 ≤ s + χ.order + 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (gal cs χ hM).Slack s (fun _ a => max 0 ((ε • (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2))) a)) := by
  refine SGAL.Gal.clip_slack _ fun s' g1 g2 => ?_
  have := SGAL.Gal.level_sign (mem_fr cs χ hM hy) (t := s) (by omega) (by rw [SGINST.gal_h]; omega) s' g1 g2
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rcases hε with rfl | rfl
  · simpa using this
  · rcases this with h | h
    · right; intro b hb; linarith [h b hb]
    · left; intro b hb; linarith [h b hb]

include hω in
theorem u_eq {y : ℤ × B} (hy : Pl χ y) (ε : ℝ) (z : ℤ × B) :
    max 0 ((ε • (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2))) (rt cs χ z.1 z.2)) = max (ε * ip M (dd χ z) (ll χ ω y)) 0 := by
  rw [ipdl cs χ hM hω hy, max_comm]; rfl

theorem kd (x : ℤ × B) : ρ (χ.prod false) (dd χ x) = rt cs χ x.1 x.2 := by rw [dd_rt, c0c0]

include hM hω in
theorem nn_root {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) : Nonneg χ ω s (dd χ x) := by
  obtain ⟨h1, h2, h3⟩ := (mem_Win cs χ).1 hx
  rw [nonneg_iff cs χ hω]
  rintro y hy (h | h)
  · exact n1 cs χ hM hω h1 hy (by omega) (by omega)
  · by_cases e : x.1 = s
    · rw [n3 cs χ hM hω h1 hy (Or.inl (by omega))]
    · exact n1 cs χ hM hω h1 hy (by omega) (by omega)

theorem nn_sum {s : ℤ} (S : Finset (ℤ × B)) (c : ℤ × B → ℝ) (hc : ∀ x, 0 ≤ c x) (h : ∀ x ∈ S, Nonneg χ ω s (dd χ x)) : Nonneg χ ω s (∑ x ∈ S, c x • dd χ x) := by
  intro i
  rw [ip_sum]
  exact Finset.sum_nonneg fun x hx => by rw [ip_smul]; exact mul_nonneg (hc x) (h x hx i)

include hM hω in
theorem nh {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h : x.1 - y.1 = χ.order) : ip M (dd χ x) (ll χ ω y) ≤ 0 := by
  obtain ⟨st, hst⟩ := ex_st cs
  have h1 := pl_hb cs χ hM hst (t := x.1) (i := x.2) hx
  have h2 := dd_h cs χ hM hst (x.1 - χ.order, st x.2)
  simp only [sub_add_cancel] at h2
  rw [st_inv cs hst x.2] at h2
  have h3 : dd χ x = -dd χ (x.1 - χ.order, st x.2) := h2
  rw [h3, ip_neg, n1e cs χ hM hω h1 hy (by simp only; omega)]
  split_ifs <;> norm_num

end FANCONE
