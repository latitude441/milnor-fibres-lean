/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.GoodForms
import Library.MilnorSteps.DvdOfMem

/-!
# Section 7.1, after Lemma 7.2: the case `s = 1`

PRINTED TEXT (Section 7.1): "Let $s\ge1$. The group $\Gamma$ acts faithfully on $E$, and it contains $\mu_D$ as central scalars. [...] In particular $\Kper\cap E$ is not empty. It is stable under $\Gamma$, so by (4.2) the scalars in $\Gamma$ are the elements of $\mu_D$." and, after Lemma 7.2: "If $s=1$, then $X'_E=\emptyset$, and $\Gamma$ acts on $E$ by scalars. So $\Gamma=\mu_D$, and $X_E$ and $Y_E$ are free transitive $\Gamma$-sets. This is the case $s=1$ of the condition."

HAND PROOF. Let `v ≠ 0` be in `E`. The retraction `ϱ` of Lemma 4.2 commutes with `G`, so `ϱ(v)` is in `E`. If `ϱ(v) ≠ 0`, it is in `K_per ∩ E`. If `ϱ(v) = 0`, then `v = ζ y` with `y` in `K_per`, and `y` is in `E`. So `K_per ∩ E` is not empty.
Let `g` be in the normalizer of `H`. It maps `E` to `E`. If it is the scalar `u` on `E`, take `z` in `K_per ∩ E`. Then `u z = g z` is in `K_per`. As `g` has finite order, `|u| = 1`, so `u^D = 1` by (4.2). For `s = 1` each linear map of `E` is a scalar. Each `u` with `u^D = 1` is the action of the element `(1, u)` of `G`, which is central.
A scalar `u ≠ 1` fixes no vector `≠ 0`, so the actions on `X_E` and `Y_E` are free. Two points of `K_per ∩ E` differ by a scalar `c = r u`, `r > 0`, `|u| = 1`; then `u z` is in `K_per`, and `u^D = 1`. `X_E` has one point on each ray of `K_per ∩ E`, so `μ_D` is transitive on it.
A good form `P` is not `0` at `v`: otherwise the derivative `l` of `P` at `v` is `0` in the direction `v`; it is invariant under `H`, so `|H| l(ξ) = l(∑ h ξ) = 0` for each `ξ`, as `∑ h ξ` is in `E = ℂ v`; and `v` would be a critical point. So `P(c v) = c^D P(v) = 1` has a solution, and two solutions differ by a `D`-th root of `1`.

FIDELITY. `G = GG cs D = W × μ_D`, `D = mh + 2`, acts on `V_ℂ = B → ℂ`; `Fixd H` is the fixed space `E` of the subgroup `H`. `KC cs χ st m Φ'` is the period cone `K_per` for the period map `Φ'` (`IsHolForm`; it exists by `MilnorFibres.GoodForms.period_ex`). `IsGood` says good form.
`cone_meets`: `K_per ∩ E` is not empty if `E ≠ 0`. `scalars`: if an element of the normalizer of `H` acts on `E ≠ 0` as a scalar `u`, then `u^D = 1`; and each such `u` occurs, for an element of the normalizer that is central in `G`.
`line`: let `E` have dimension `1`. (1) Each element of the normalizer acts on `E` as a unique scalar `u`, with `u^D = 1`; with `scalars` this says `Γ = μ_D` (the elements that act as `1` on `E` are `H` if `H` is closed). (2) `K_per ∩ E` is not empty, and for `z`, `z'` in it there is exactly one `u` with `u^D = 1` such that `z'` is on the ray of `u z`: the set `X_E` of the rays is free and transitive under `μ_D`. (3) `Y_E = {z in E : P(z) = 1}` is not empty, and for `z`, `z'` in it there is exactly one `u` with `u^D = 1` and `z' = u z`. That `X_E = |Δ|^H` is the set of the rays of `K_per ∩ E` is the embedding of `|Δ|` from the start of Section 7.1; it is in the library and not in this statement. `m ≥ 2`, `W` finite irreducible. No cited theorem.

Reader verdicts:
- `MilnorFibres.FixedLine.line`: WEAKER, Section 7.1, the case s = 1: Missing: X_E = |Delta|^H itself; the orbit is stated for the rays of the period cone in E, and the passage to |Delta|^H (Prop. 3.7(2)) is not in the statement. Y_E and the scalars by which N_G(H) acts are complete.
- `MilnorFibres.FixedLine.cone_meets`: SAME, Section 7.1, the period cone meets E: The period cone meets each fixed space that is not 0.
- `MilnorFibres.FixedLine.scalars`: SAME, Section 7.1, the scalars: The scalars given by N_G(H) on a fixed space that is not 0 are exactly the D-th roots of unity.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FixedLine
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open MILROT (GG gg_smul)
open MvPolynomial (eval pderiv)
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the fixed space of `H` -/
def Fixd {D : ℕ} (H : Subgroup (GG cs D)) : Submodule ℂ (B → ℂ) where
  carrier := {z | ∀ g ∈ H, g • z = z}
  zero_mem' := fun g _ => smul_zero g
  add_mem' := fun {x y} hx hy g hg => by rw [smul_add, hx g hg, hy g hg]
  smul_mem' := fun c x hx g hg => by rw [smul_comm, hx g hg]

theorem mem_Fixd {D : ℕ} {H : Subgroup (GG cs D)} {z : B → ℂ} : z ∈ Fixd H ↔ ∀ g ∈ H, g • z = z := Iff.rfl

theorem norm_keeps {D : ℕ} {H : Subgroup (GG cs D)} {g : GG cs D} (hg : g ∈ Subgroup.normalizer (H : Set (GG cs D))) {z : B → ℂ} (hz : z ∈ Fixd H) : g • z ∈ Fixd H := fun k hk => by
  have h1 : g⁻¹ * k * g ∈ H := by
    have h2 := (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (H : Set (GG cs D))).inv_mem hg) k).1 hk
    simpa using h2
  have h3 := hz _ h1
  calc k • g • z = g • (g⁻¹ * k * g) • z := by rw [smul_smul, smul_smul]; congr 1; group
    _ = g • z := by rw [h3]

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
/-- **the period cone meets each fixed space `≠ 0`** -/
theorem cone_meets (H : Subgroup (GG cs (m * χ.order + 2))) (hE : Fixd H ≠ ⊥) : ∃ z ∈ SETCMP.KC cs χ st m Φ', z ∈ Fixd H := by
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
  obtain ⟨r, r1, r2, -, r4⟩ := MilnorFibres.GoodForms.retract hM χ hm2 hst hH
  by_cases h : r v = 0
  · obtain h1 | ⟨y, hy, h1⟩ := (r4 v).1 h
    · exact absurd h1 v0
    · refine ⟨y, hy, fun g hg => ?_⟩
      have h2 := hv g hg
      rw [h1, smul_comm] at h2
      exact smul_right_injective _ (Complex.exp_ne_zero _) h2
  · exact ⟨r v, (r2 v).resolve_left h, fun g hg => by rw [← r1, hv g hg]⟩

/-- a scalar action of an element of `G` has absolute value `1` -/
theorem norm_one {D : ℕ} (hD : D ≠ 0) (g : GG cs D) {z : B → ℂ} (h0 : z ≠ 0) {u : ℂ} (h : g • z = u • z) : ‖u‖ = 1 := by
  haveI : NeZero D := ⟨hD⟩
  have h1 : ∀ k : ℕ, g ^ k • z = u ^ k • z := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, h, smul_comm, ih, smul_smul, ← pow_succ']
  have h2 := h1 (orderOf g)
  rw [pow_orderOf_eq_one, one_smul] at h2
  have h3 : u ^ orderOf g = 1 := by
    have h4 : (u ^ orderOf g - 1) • z = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h0)
  exact Complex.norm_eq_one_of_pow_eq_one h3 (orderOf_pos g).ne'

include hM hm2 hst hH in
/-- **the scalars in `Γ` are the elements of `μ_D`** -/
theorem scalars (H : Subgroup (GG cs (m * χ.order + 2))) (hE : Fixd H ≠ ⊥) :
    (∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), ∀ u : ℂ, (∀ z ∈ Fixd H, g • z = u • z) → u ^ (m * χ.order + 2) = 1) ∧
    ∀ u : ℂ, u ^ (m * χ.order + 2) = 1 → ∃ g ∈ Subgroup.center (GG cs (m * χ.order + 2)), g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))) ∧ ∀ z : B → ℂ, g • z = u • z := by
  refine ⟨fun g _ u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨z, hz, hzE⟩ := cone_meets hM χ hm2 hst hH H hE
    refine MILROT.circ hM χ hm2 hst hH hz (norm_one (by omega) g hz.1 (hu z hzE)) ?_
    rw [← hu z hzE]; exact MILROT.KC_G hM χ hm2 hst hH g hz
  · haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
    have hc : ((1, rootsOfUnity.mkOfPowEq u hu) : GG cs (m * χ.order + 2)) ∈ Subgroup.center (GG cs (m * χ.order + 2)) :=
      Subgroup.mem_center_iff.2 fun g => Prod.ext ((mul_one g.1).trans (one_mul g.1).symm) (mul_comm _ _)
    refine ⟨_, hc, Subgroup.center_le_normalizer _ hc, fun z => ?_⟩
    change ((rootsOfUnity.mkOfPowEq u hu : ℂˣ) : ℂ) • LINEZ.gC cs 1 z = u • z
    rw [LINEZ.gC_one]; rfl

/-- a good form is not zero on a fixed line -/
theorem form_ne {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) (H : Subgroup (GG cs D)) {v : B → ℂ} (v0 : v ≠ 0) (hv : v ∈ Fixd H) (h1 : ∀ z ∈ Fixd H, ∃ c : ℂ, z = c • v) : eval v P ≠ 0 := by
  intro h0
  haveI : NeZero D := ⟨hD⟩
  haveI : Fintype H := Fintype.ofFinite H
  let L := fderiv ℂ (fun y : B → ℂ => eval y P) v
  have hd : ∀ x, DifferentiableAt ℂ (fun y : B → ℂ => eval y P) x := fun x => by
    have : AnalyticAt ℂ (fun y : B → ℂ => eval y P) x := AnalyticOnNhd.eval_mvPolynomial P x (Set.mem_univ x)
    exact this.differentiableAt
  have a1 : L v = 0 := by
    have e1 : HasDerivAt (fun t : ℂ => eval (t • v) P) (L v) 1 := by
      have e2 : HasDerivAt (fun t : ℂ => t • v) v 1 := by simpa using (hasDerivAt_id (1 : ℂ)).smul_const v
      have e3 : HasFDerivAt (fun y : B → ℂ => eval y P) L ((1 : ℂ) • v) := by rw [one_smul]; exact (hd v).hasFDerivAt
      exact e3.comp_hasDerivAt (1 : ℂ) e2
    have e4 : (fun t : ℂ => eval (t • v) P) = fun _ => 0 := funext fun t => by rw [MILROT.ev_smul hP.hom, h0, mul_zero]
    rw [e4] at e1
    exact e1.unique (hasDerivAt_const _ _)
  have a2 : ∀ g ∈ H, ∀ ξ : B → ℂ, L (g • ξ) = L ξ := fun g hg ξ => by
    let A : (B → ℂ) →L[ℂ] (B → ℂ) := ((g.2 : ℂˣ) : ℂ) • (LINEZ.gC cs g.1 : (B → ℂ) →L[ℂ] (B → ℂ))
    have e1 : ∀ z, A z = g • z := fun z => rfl
    have e2 : HasFDerivAt (fun y : B → ℂ => eval y P) L (A v) := by rw [e1, hv g hg]; exact (hd v).hasFDerivAt
    have e3 := e2.comp v A.hasFDerivAt
    have e4 : ((fun y : B → ℂ => eval y P) ∘ A) = fun y : B → ℂ => eval y P := funext fun z => hP.inv' g z
    rw [e4] at e3
    exact (congrArg (fun T : (B → ℂ) →L[ℂ] ℂ => T ξ) (e3.unique (hd v).hasFDerivAt))
  have a3 : ∀ ξ : B → ℂ, L ξ = 0 := fun ξ => by
    have e1 : (∑ g : H, g.1 • ξ) ∈ Fixd H := fun k hk => by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨k, hk⟩ : H)) _ _ fun g => smul_smul _ _ _
    obtain ⟨c, hc⟩ := h1 _ e1
    have e2 : ∑ g : H, L (g.1 • ξ) = 0 := by rw [← map_sum, hc, map_smul, a1, smul_zero]
    rw [Finset.sum_congr rfl fun g _ => a2 g.1 g.2 ξ, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul] at e2
    exact (mul_eq_zero.1 e2).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine v0 (hP.crit v fun i => ?_)
  have h2 := a3 (Pi.single i 1)
  change fderiv ℂ (fun y : B → ℂ => eval y P) v _ = 0 at h2
  rw [PLUF.evB, Finset.sum_eq_single i] at h2
  · simpa using h2
  · intro j _ hj; simp [hj]
  · simp

include hM hm2 hst hH in
/-- **the case `s = 1`** -/
theorem line (H : Subgroup (GG cs (m * χ.order + 2))) (hE : Module.finrank ℂ (Fixd H) = 1) :
    (∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), ∃! u : ℂ, u ^ (m * χ.order + 2) = 1 ∧ ∀ z ∈ Fixd H, g • z = u • z) ∧
    ((∃ z ∈ SETCMP.KC cs χ st m Φ', z ∈ Fixd H) ∧
      ∀ z ∈ SETCMP.KC cs χ st m Φ', z ∈ Fixd H → ∀ z' ∈ SETCMP.KC cs χ st m Φ', z' ∈ Fixd H → ∃! u : ℂ, u ^ (m * χ.order + 2) = 1 ∧ ∃ r : ℝ, 0 < r ∧ z' = (r : ℂ) • u • z) ∧
    ∀ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P →
      (∃ z ∈ Fixd H, eval z P = 1) ∧ ∀ z ∈ Fixd H, eval z P = 1 → ∀ z' ∈ Fixd H, eval z' P = 1 → ∃! u : ℂ, u ^ (m * χ.order + 2) = 1 ∧ z' = u • z := by
  have hE0 : Fixd H ≠ ⊥ := by rintro h; rw [h, finrank_bot] at hE; exact zero_ne_one hE
  have hsp : ∀ v ∈ Fixd H, v ≠ 0 → ∀ z ∈ Fixd H, ∃ c : ℂ, z = c • v := fun v hv v0 z hz => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : Fixd H) (fun h => v0 (congrArg Subtype.val h))).1 hE ⟨z, hz⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  have hD : m * χ.order + 2 ≠ 0 := by omega
  have cancel : ∀ {v : B → ℂ}, v ≠ 0 → ∀ {a b : ℂ}, a • v = b • v → a = b := fun v0 a b h => smul_left_injective ℂ v0 h
  obtain ⟨z₀, hz₀, hzE⟩ := cone_meets hM χ hm2 hst hH H hE0
  have z0 : z₀ ≠ 0 := hz₀.1
  refine ⟨fun g hg => ?_, ⟨⟨z₀, hz₀, hzE⟩, fun z hz hzF z' hz' hzF' => ?_⟩, fun P hP => ⟨?_, fun z hz h1 z' hz' h1' => ?_⟩⟩
  · obtain ⟨u, hu⟩ := hsp z₀ hzE z0 _ (norm_keeps hg hzE)
    have h1 : ∀ z ∈ Fixd H, g • z = u • z := fun z hz => by
      obtain ⟨c, rfl⟩ := hsp z₀ hzE z0 z hz
      rw [smul_comm, hu, smul_comm]
    exact ⟨u, ⟨(scalars hM χ hm2 hst hH H hE0).1 g hg u h1, h1⟩, fun u' h' => cancel z0 ((h'.2 z₀ hzE).symm.trans hu)⟩
  · obtain ⟨c, hc⟩ := hsp z hzF hz.1 z' hzF'
    have c0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hz'.1 hc
    have n0 : 0 < ‖c‖ := norm_pos_iff.2 c0
    have nc : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 n0.ne'
    have h1 : (c / ‖c‖) • z ∈ SETCMP.KC cs χ st m Φ' := by
      have h2 : (c / ‖c‖) • z = ((‖c‖⁻¹ : ℝ) : ℂ) • z' := by rw [hc, smul_smul]; congr 1; push_cast; ring
      rw [h2]; exact MILROT.KC_real hM χ hm2 hst hH (inv_pos.2 n0) hz'
    have h3 : ‖c / ‖c‖‖ = 1 := by rw [norm_div, Complex.norm_real, norm_norm, div_self n0.ne']
    refine ⟨c / ‖c‖, ⟨MILROT.circ hM χ hm2 hst hH hz h3 h1, ‖c‖, n0, by rw [smul_smul, mul_div_cancel₀ _ nc]; exact hc⟩, ?_⟩
    rintro u ⟨hu, r, hr, h4⟩
    rw [smul_smul, hc] at h4
    have h5 : c = r * u := cancel hz.1 h4
    have h6 : ‖u‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hu hD
    have h7 : ‖c‖ = r := by rw [h5, norm_mul, h6, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [h7, h5, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · have h1 := form_ne hD hP H z0 hzE (hsp z₀ hzE z0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (eval z₀ P)⁻¹ (Nat.pos_of_ne_zero hD)
    exact ⟨c • z₀, (Fixd H).smul_mem c hzE, by rw [MILROT.ev_smul hP.hom, hc, inv_mul_cancel₀ h1]⟩
  · have hz0 : z ≠ 0 := by
      rintro rfl
      have := MILROT.ev_smul hP.hom 0 (0 : B → ℂ)
      rw [smul_zero, h1, zero_pow hD, zero_mul] at this; exact one_ne_zero this
    obtain ⟨c, hc⟩ := hsp z hz hz0 z' hz'
    refine ⟨c, ⟨?_, hc⟩, fun u hu => cancel hz0 (hu.2.symm.trans hc)⟩
    rw [hc, MILROT.ev_smul hP.hom, h1, mul_one] at h1'; exact h1'
end MilnorFibres.FixedLine
end
#print axioms MilnorFibres.FixedLine.cone_meets
#print axioms MilnorFibres.FixedLine.scalars
#print axioms MilnorFibres.FixedLine.line
