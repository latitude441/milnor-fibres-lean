/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.LemSigclosed

@[expose] public section

/-!
# The points of the locus `Σ` satisfy the ray condition

HAND PROOF. (1) `reach'`: let `c` be a path that is regular before its end and that stays in a convex set `S` from the time 1/2 on, with the end `x`. Let `l(t)` be the continuation along `c` of the derivative of a real flat function. At the time 1/2 it is the derivative of a real flat function at that point (`trans`), and this function extends to a flat function `F` on `S` with a real limit at `x` (`rl_ex`). By uniqueness of the continuation `l(t)` is the derivative of `F` at `c(t)` for `t ≥ 1/2` (`flat_uniq`). By homogeneity `F(c(t))` is `l(t)(c(t))` divided by the degree. So this quotient has a real limit. (2) `sig_sub`: let
`x ∈ Σ`, with a sector `S` at `x`. Take a `C¹` path from a real point of the chamber to `x` that is regular before the end and whose last part is a segment in `S`. Read it in the coordinates of the Euclidean space. The conditions on the path hold by construction. The wall solutions, times the factors `1` or `i^m`, are derivatives of real flat functions at the start (`wall_start`), so by (1) they have real limits.

FIDELITY. This file is a support file. It states no printed result of the paper.
-/

namespace PLZ1S

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open HREALM (IsRealFormm)

open BOUNDM (Goodm)

open FOLDU

open SETCMP

open Z3Flat (Nice RLim RlOn Sig IsRl good_nice rl_ex sector_nice sig_iff)

open scoped InnerProductSpace

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- the limit along the path is real -/
theorem reach' (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {S : Set (B → ℂ)} (hS : Nice cs S) {x : B → ℂ} (hL : RLim cs χ m R x S)
    {c : ℝ → B → ℂ} {l : ℝ → ((B → ℂ) →L[ℂ] ℂ)} (hc : ContDiff ℝ 1 c) (hr : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (c t) ≠ 0)
    (hl : ∀ b < 1, FlatL cs m c l 0 b) (h0 : GR R (c 0) (l 0)) (hcS : ∀ t ∈ Ico (1 / 2 : ℝ) 1, c t ∈ S) (hc1 : c 1 = x) :
    ∃ y : ℝ, Tendsto (fun t => l t (c t) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2)) (𝓝[<] 1) (𝓝 (y : ℂ)) := by
  obtain ⟨e, he, f, hf, hfl⟩ := trans hR hc hr hl h0 (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 : c (1 / 2) ∈ S := hcS _ ⟨le_rfl, by norm_num⟩
  obtain ⟨F, hF, hFf⟩ := rl_ex hM hR hS (e := e) (by rw [he]; exact h2) hf
  rw [he] at hFf
  have hgr : ∀ t ∈ Ico (1 / 2 : ℝ) 1, fderiv ℂ F (c t) = l t := fun t ht => by
    have h3 := flat_uniq hc (a := 1 / 2) (b := (t + 1) / 2) (fun s hs => hr s ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
      (sol_flat hc fun s hs => hF.1 _ (hcS s ⟨hs.1, by linarith [hs.2, ht.2]⟩)) ((hl ((t + 1) / 2) (by linarith [ht.2])).mono (by norm_num) le_rfl) (t₀ := 1 / 2) ⟨le_rfl, by linarith [ht.1, ht.2]⟩
      (by show fderiv ℂ F (c (1 / 2)) = l (1 / 2); rw [hFf.fderiv_eq, hfl])
    exact h3 ⟨ht.1, by linarith [ht.2]⟩
  have hval : ∀ t ∈ Ico (1 / 2 : ℝ) 1, l t (c t) / (((m : ℂ) * (χ.order : ℂ) + 2) / 2) = F (c t) := fun t ht => by
    rw [← hgr t ht, (hF.1 _ (hcS t ht)).2.self_of_nhds.2, mul_div_cancel_left₀ _ (SOLM.deg_ne χ m)]
  obtain ⟨y, hy⟩ := hL F hF
  refine ⟨y, ?_⟩
  have h6 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ico (1 / 2 : ℝ) 1 := Ico_mem_nhdsLT (by norm_num)
  have h7 : Tendsto c (𝓝[<] 1) (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h6.mono fun t ht => hcS t ht⟩
    rw [← hc1]; exact hc.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hy.comp h7).congr' ?_
  filter_upwards [h6] with t ht
  rw [hval t ht]; rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ψ : Set E} {a : B → E}

theorem sig_sub (hM : IsIrreducible M) (hm : 1 ≤ m) (hR : IsRl cs χ m R) (hG : IsGram M a) (hΨ : IsRootSystem Ψ) (hs : IsSimpleSystem Ψ a) {x : B → ℂ} (hx : x ∈ Sig cs χ m R) :
    TC a x ∈ REDS.SIG1S Ψ a χ.colour m χ.order := by
  obtain ⟨S, hS0, hL⟩ := hx
  obtain ⟨hS, hSne, hxS, -⟩ := sector_nice hS0
  obtain ⟨ω, p, hω, hp, hsp⟩ := hR.span
  obtain ⟨hO, hC, hN⟩ := id hS
  obtain ⟨φ, hφ⟩ := OBEDGE.ex_model cs
  obtain ⟨x₀, hx₀⟩ : (OBEDGE.oCh M).Nonempty := by
    have h1 : (0 : B → ℝ) ∈ OBEDGE.cCh M := fun j => by rw [map_zero]
    rw [← OBEDGE.closure_oCh cs hφ hM hω χ] at h1
    exact closure_nonempty_iff.1 ⟨_, h1⟩
  let L : Set ((B → ℂ) →L[ℂ] ℂ) := (fun u : Lbl cs => pr M u.1) '' {u | IsNonneg u.1}
  have hLf : L.Finite := (Set.toFinite _).image _
  obtain ⟨c, c1, c2, c3, c4, c5, v, c6⟩ := path_ex hLf hO hC (by rintro _ ⟨u, hu, rfl⟩ z hz; exact hN z hz u hu)
    (u := OBEDGE.re2c x₀) (by rintro _ ⟨u, hu, rfl⟩; exact (BOUNDM.good_tube cs χ m hM).2.2.1 _ (tube_re hx₀) u hu) hxS hSne
  have hr : ∀ t ∈ Ico (0 : ℝ) 1, ∀ u : Lbl cs, IsNonneg u.1 → pr M u.1 (c t) ≠ 0 := fun t ht u hu => c4 t ht _ ⟨u, hu, rfl⟩
  have hdiff : ∀ t, HasDerivAt (fun t => TC a (c t)) (TC a (deriv c t)) t := fun t => (TC a).hasFDerivAt.comp_hasDerivAt t (c1.differentiable one_ne_zero t).hasDerivAt
  refine ⟨fun t => TC a (c t), ⟨((TC a).continuous.comp c1.continuous).continuousOn, fun t _ => (hdiff t).differentiableAt, ?_, ?_, by simp only [c3], fun t ht b hb => ?_⟩,
    ⟨TC a v, 1 / 2, by norm_num, fun t ht => ?_⟩, fun j w hw Wf hWf hW0 => ?_⟩
  · simp only [c2, TC_re]
  · simp only [c2, TC_re]; exact (mem_ch hG).2 hx₀
  · obtain ⟨u, hu, rfl⟩ := root_ex (cs := cs) hG hΨ hs hb
    obtain ⟨e₁, h1⟩ := reg_iff'.2 (hr t ht)
    rw [cval_TC hG, ← h1]
    exact mul_ne_zero two_ne_zero (pr_ne cs hu e₁.2)
  · show TC a (c t) = _
    rw [c6 t ⟨by linarith [ht.1], ht.2⟩, map_add, map_smul]
  · set ph : ℂ := if χ.colour j then Complex.I ^ m else 1 with hph
    have hfl : ∀ b < 1, FlatL cs m c (fun t => ph • Lw a (Wf t)) 0 b := fun b hb => by
      refine ⟨ContinuousOn.const_smul ?_ ph, fun t ht => ?_⟩
      · have h1 : ContinuousOn (fun t => LL a (Wf t)) (Icc 0 b) := (LL a).continuous.comp_continuousOn (hWf.1.mono fun t ht => ⟨ht.1, ht.2.trans_lt hb⟩)
        exact h1.congr fun t _ => (LL_apply _).symm
      · have h1 := (LL a).hasFDerivAt.comp_hasDerivAt t (hWf.2 t ⟨ht.1, ht.2.trans hb⟩)
        rw [(hdiff t).deriv, LL_apply, Lw_omega (cs := cs) hG hΨ hs] at h1
        have h2 : HasDerivAt (fun t => Lw a (Wf t)) (Lam cs m (c t) (deriv c t) (Lw a (Wf t))) t := h1.congr_of_eventuallyEq (Eventually.of_forall fun s => (LL_apply _).symm)
        rw [map_smul]; exact h2.const_smul ph
    have hst0 : GR R (c 0) (ph • Lw a (Wf 0)) := by
      have h1 := wall_start hG hΨ hs hM hm hω hp hsp hw hx₀
      have h2 : Wf 0 = (w (Tr a x₀), 0) := by rw [hW0]; simp only [c2, TC_re]
      rw [c2, h2]; exact h1
    obtain ⟨y, hy⟩ := reach' hM hR.form hS hL c1 hr hfl hst0 c5 c3
    refine ⟨y, hy.congr fun t => ?_⟩
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, cdot_TC, mul_div_assoc]
    congr 2
    ring

end PLZ1S
