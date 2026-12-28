/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.LemSigclosed

/-!
# Lemma 3.4: the set of the points with real flat functions is closed

From the paper on parking complexes and Milnor fibres of reflection groups. Lemma 3.4: the set `Σ^(m)(W)` of Definition 3.3 is closed in `V_ℂ`, stable under `W` and under scaling by positive numbers. `Σ^(m)(W)` is the set of the points `x` of `V_ℂ` such that, for one sector
at `x`, all real flat functions on this sector have a real limit at `x`. The real flat functions are the continuations of the real span of `q_i = p_i` (colour `0`) and `q_k = i^m p_k` (colour `1`) on the chamber.

HAND PROOF.
(1) `Z3Flat.good_nice`: let `S` be open, convex and without mirror points. Cover it, up to a set without interior, by the finitely many cones `T_P` (one sign of `Re b` for each root `b`). On a bounded part of `S ∩ T_P` the gradient of a flat function is bounded (along rays of
`T_P` the norm of the flat vector does not increase in the inward direction). So the function is Lipschitz on bounded parts of `S`, and it extends to the closure of `S`.
(2) For `y` and a regular point `u` near `y` there is a set `S` as in (1) with `u` in `S` and `y` in its closure. The value at `y` of a germ at `u` is the limit at `y` of its continuation to `S`. It does not depend on `S`, and it is locally constant along a path of regular points
near `y` with a continued germ. So it is constant.
(3) `Z3Flat.sig_iff`: if all real flat functions on `S` have a real limit at `x`, then the same holds for each other `S'` with `x` in its closure: join `S` and `S'` by a path of regular points near `x` and use (2); the real structure goes to itself by continuation. So the condition
of Definition 3.3 does not depend on the sector, nor on its shape.
(4) Closed (`sig_closed`). Let `x` be in the closure of `Σ`. For small `s > 0` the points `x' + s d` (`d` a real direction off the mirrors) are in the union of the finitely many `T_P`, so each `x'` is in the closure of a `T_P`, and `x` is in the closure of the set of those `x'` in
`Σ` that belong to one `P`. The set `T_P` is as in (1), a real flat function `f` on it extends continuously to its closure, and it is real at these `x'` by (3). So it is real at `x`.
(5) `W` (`sig_W`): transport of `S` and of the real structure by `w`. Scaling (`sig_scale`): `x` is in the closure of a cone `T_P`; `f(r z) = r^κ f(z)` on `T_P`, so the limit at `r x` is `r^κ` times the limit at `x`.
The printed proof of (4) takes one sector at the limit point for a suitable number `ε` and a subsequence; this proof takes the finitely many cones `T_P` in the place of the sector. The rest is the same.

FIDELITY. `W` is any finite irreducible Coxeter group (`IsIrreducible M`), `m ≥ 1`, any two-colouring `χ`. `V_ℂ` is `B → ℂ`, the coefficients at the simple roots; `pr M b z` is `⟨b, z⟩` for the root `b` with square `1` (the paper has square `2`; the mirrors and the signs are the
same); `wC cs g` is the action of `g`. `IsSolm cs χ m f z`: `f` is a flat function of level `m` near `z` (holomorphic, the second derivatives given by the system, `f` homogeneous of degree `κ = (mh + 2)/2`). `Z3Flat.IsSector cs z S`: `S` is a component of the set of the points `x`
of a ball round `z` with `Re(e b(x)) ≠ 0` for all roots `b` with `b(z) = 0`, `|e| = 1`, where the ball is so small that it meets no other mirror. `Z3Flat.IsRl cs χ m R`: `R e` is the set of the real flat germs at the regular point `e`: `R` is stable under continuation and under
`W`, and at the points of the chamber (of the tube over it) `R` is the real span of `u_j p_j`, `u_j = i^m` on the colour `true` and `1` on the colour `false`, `p_j` the edge basis (`p_j(ω_i) = δ_ij`, a positive multiple of the `p_j` of Lemma 3.2). The first part of
`sig_closed_stable` says that there is exactly one such `R`, so that `Z3Flat.Sig cs χ m R` is the set of Definition 3.3. A positive factor of `p_j` does not matter for a real span. No theorem of a paper is a hypothesis. The proof is uniform in `W`.

READER VERDICTS

* `sig_closed_stable`: STRONGER than the printed statement 3.4: Closed, W-stable, stable under positive scaling, for m >= 1 (print: m >= 2); the real form is also shown to exist and to be unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace MilnorFibres.RealLocus
open Z3Flat

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open SOLM (IsSolm)

open BOUNDM (Goodm)

open HREALM (IsRealFormm sol_ext sol_eqOn)

open ORTHM (IsEdgeBasism)

open CLSOL (NoMirror)

open CLBOUND (Zn)

open CLHREAL (wC)

open ODDPLAN (uS)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem weights_uniq {ω ω' : B → B →₀ ℝ} (h : F8.IsFundamentalWeights M ω) (h' : F8.IsFundamentalWeights M ω') (cs : CoxeterSystem M W) : ω = ω' := by
  funext i
  by_contra hne
  have h1 := F16.Glue.geometricForm_pos cs (ω i - ω' i) (sub_ne_zero.2 hne)
  have h2 : ∀ v : B →₀ ℝ, CoxeterMatrix.geometricForm M v (ω i - ω' i) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, add_zero]
    | single j c =>
      have h3 : (Finsupp.single j c : B →₀ ℝ) = c • Finsupp.single j 1 := by simp
      have h4 : CoxeterMatrix.geometricForm M (Finsupp.single j 1) (ω i) = if j = i then 1 else 0 := h i j
      have h5 : CoxeterMatrix.geometricForm M (Finsupp.single j 1) (ω' i) = if j = i then 1 else 0 := h' i j
      rw [h3, map_smul, LinearMap.smul_apply, map_sub, h4, h5, sub_self, smul_zero]
  rw [h2] at h1; exact lt_irrefl _ h1

theorem real_uniq (hM : IsIrreducible M) (hm : 1 ≤ m) {R R' : Reg cs → Set ((B → ℂ) → ℂ)} (h : IsRl cs χ m R) (h' : IsRl cs χ m R') : R = R' := by
  have key : ∀ {R R' : Reg cs → Set ((B → ℂ) → ℂ)}, IsRl cs χ m R → IsRl cs χ m R' → ∀ e, R e ⊆ R' e := fun {R R'} h h' => by
    obtain ⟨hR, ω, p, hω, hp, hs⟩ := h
    obtain ⟨hR', ω', p', hω', hp', hs'⟩ := h'
    obtain rfl := weights_uniq hω hω' cs
    have hpp : ∀ j, ∀ z ∈ OBEDGE.tube M, p j z = p' j z := fun j z hz => by
      have h2 := BOUNDM.expand cs χ m hm hM hω hp'.1 hp'.2 (hp.1 j) z (subset_closure hz)
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [hp.2, ite_eq_right hi, zero_mul]) (fun h => absurd (Finset.mem_univ j) h), hp.2, ite_eq_left rfl, one_mul] at h2
      exact h2
    refine form_le hM hR hR' fun e h6 F h4 => ?_
    rw [hs' _ h6]
    rw [hs _ h6] at h4
    obtain ⟨c, hc⟩ := h4
    refine ⟨c, ?_⟩
    filter_upwards [hc, OBEDGE.isOpen_tube.mem_nhds h6] with z hz hz'
    rw [hz]; exact Finset.sum_congr rfl fun i _ => by rw [hpp i z hz']
  exact funext fun e => Subset.antisymm (key h h' e) (key h' h e)

variable {R : Reg cs → Set ((B → ℂ) → ℂ)}

/-- `Sig(W)` is closed -/
theorem sig_closed (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) : IsClosed (Sig cs χ m R) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨r, hr, h1⟩ := small_ex cs x
  obtain ⟨d, hd⟩ := dir_ex hM χ
  let I : Set (Set (B →₀ ℝ)) := {P | P ⊆ roots cs ∧ ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P}
  let T : Set (B →₀ ℝ) → Set (B → ℂ) := fun P => Zn M 1 P ∅
  have hT : ∀ P ∈ I, Nice cs (T P) := fun P hP =>
    ⟨CLBOUND.isOpen_Zn ((CLBOUND.roots_fin cs).subset hP.1) finite_empty, CLBOUND.convex_Zn 1 P ∅, CLBOUND.noMirror_Zn cs fun b hb => (hP.2 b hb).elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hcov : Sig cs χ m R ⊆ ⋃ P ∈ I, Sig cs χ m R ∩ closure (T P) := fun z hz => by
    have h2 : ∃ᶠ s : ℝ in 𝓝[>] 0, ∃ P ∈ I, z + (s : ℂ) • d ∈ T P := ((gen_dir hd z).mono fun s hs => sig_of hs).frequently
    have h3 : ∃ P ∈ I, ∃ᶠ s : ℝ in 𝓝[>] 0, z + (s : ℂ) • d ∈ T P := by
      by_contra h
      push Not at h
      have h4 := (sig_fin cs).eventually_all.2 fun P hP => h P hP
      obtain ⟨s, ⟨P, h5, h6⟩, h7⟩ := (h2.and_eventually h4).exists
      exact h7 P h5 h6
    obtain ⟨P, hP, h4⟩ := h3
    exact mem_biUnion hP ⟨hz, mem_closure_iff_frequently.2 ((dir_tend z d).frequently h4)⟩
  have h2 := closure_mono hcov hx
  rw [(sig_fin cs).closure_biUnion] at h2
  obtain ⟨P, hP, h3⟩ := mem_iUnion₂.1 h2
  have hxT : x ∈ closure (T P) := by have := closure_mono inter_subset_right h3; rwa [closure_closure] at this
  refine (sig_iff hM hR (hT P hP) hxT).2 fun f hf => ?_
  obtain ⟨-, -, F, hF, hFf⟩ := (good_nice (χ := χ) (m := m) hM (hT P hP)).2.2.2 f hf.1
  have hlim : ∀ z ∈ closure (T P), Tendsto f (𝓝[T P] z) (𝓝 (F z)) := fun z hz => (((hF z hz).mono subset_closure).tendsto).congr' (by filter_upwards [self_mem_nhdsWithin] with y hy using hFf hy)
  have h4 : ∀ z ∈ Sig cs χ m R ∩ closure (T P), (F z).im = 0 := fun z hz => by
    obtain ⟨y, hy⟩ := (sig_iff hM hR (hT P hP) hz.2).1 hz.1 f hf
    haveI : (𝓝[T P] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz.2
    rw [tendsto_nhds_unique (hlim z hz.2) hy]; exact Complex.ofReal_im y
  have h5 : (F x).im = 0 := by
    haveI : (𝓝[Sig cs χ m R ∩ closure (T P)] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h3
    have h6 : Tendsto (fun z => (F z).im) (𝓝[Sig cs χ m R ∩ closure (T P)] x) (𝓝 (F x).im) := (Complex.continuous_im.tendsto _).comp ((hF x hxT).mono inter_subset_right)
    exact tendsto_nhds_unique h6 (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (h4 z hz).symm))
  exact ⟨(F x).re, by rw [show (((F x).re : ℝ) : ℂ) = F x from Complex.ext rfl (by simp [h5])]; exact hlim x hxT⟩

/-- `Sig(W)` is stable under `W` -/
theorem sig_W (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) (g : W) {x : B → ℂ} (hx : x ∈ Sig cs χ m R) : wC cs g x ∈ Sig cs χ m R := by
  obtain ⟨S, h1, h2⟩ := hx
  obtain ⟨hS, -, h3, -⟩ := sector_nice h1
  have ho : IsOpen (CLHREAL.pre cs g⁻¹ S) := CLHREAL.isOpen_pre cs g⁻¹ hS.1
  have hS' : Nice cs (CLHREAL.pre cs g⁻¹ S) := ⟨ho, CLHREAL.convex_pre cs g⁻¹ hS.2.1, CLHREAL.noM_pre cs g⁻¹ hS.2.2⟩
  have e1 : ∀ z, wC cs g⁻¹ (wC cs g z) = z := fun z => CLHREAL.wC_inv cs g z
  have e2 : ∀ z, wC cs g (wC cs g⁻¹ z) = z := fun z => CLHREAL.wC_inv' cs g z
  have hm1 : ∀ z ∈ S, wC cs g z ∈ CLHREAL.pre cs g⁻¹ S := fun z hz => by show wC cs g⁻¹ (wC cs g z) ∈ S; rw [e1]; exact hz
  have hcl : wC cs g x ∈ closure (CLHREAL.pre cs g⁻¹ S) := map_mem_closure (wC cs g).continuous h3 hm1
  refine (sig_iff hM hR hS' hcl).2 fun f hf => ?_
  obtain ⟨y, hy⟩ := h2 (fun z => f (wC cs g z)) ⟨fun z hz => HREALM.sol_act cs χ m g (hf.1 _ (hm1 z hz)), fun e he => (FLOWM.inv_iff cs hR g e f).1 (hf.2 _ (by have := hm1 _ he; rw [CLHREAL.wC_vc cs g e.1] at this; exact this))⟩
  refine ⟨y, ?_⟩
  have h5 : Tendsto (wC cs g⁻¹) (𝓝[CLHREAL.pre cs g⁻¹ S] (wC cs g x)) (𝓝[S] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hz⟩
    have := (wC cs g⁻¹).continuous.tendsto (wC cs g x)
    rw [e1] at this; exact this.mono_left nhdsWithin_le_nhds
  refine (hy.comp h5).congr fun z => ?_
  simp only [Function.comp_apply, e2]

/-- `Sig(W)` is stable under scaling by positive numbers -/
theorem sig_scale (hM : IsIrreducible M) (hR : IsRealFormm cs χ m R) {r : ℝ} (hr : 0 < r) {x : B → ℂ} (hx : x ∈ Sig cs χ m R) : (r : ℂ) • x ∈ Sig cs χ m R := by
  -- the global region of signs with `x` in its closure is a cone
  obtain ⟨d, hd⟩ := dir_ex hM χ
  obtain ⟨P, hP, h4⟩ : ∃ P ∈ {P : Set (B →₀ ℝ) | P ⊆ roots cs ∧ ∀ b ∈ roots cs, b ∈ P ∨ -b ∈ P}, x ∈ closure (Zn M 1 P ∅) := by
    by_contra h
    push Not at h
    have h4 := (sig_fin cs).eventually_all.2 fun P hP => isClosed_closure.isOpen_compl.eventually_mem (h P hP)
    obtain ⟨s, h5, h6⟩ := ((gen_dir hd x).and ((dir_tend x d).eventually h4)).exists
    obtain ⟨P, hP, h7⟩ := sig_of h5
    exact h6 P hP (subset_closure h7)
  set T := Zn M 1 P ∅ with hTd
  have hT : Nice cs T := ⟨CLBOUND.isOpen_Zn ((CLBOUND.roots_fin cs).subset hP.1) finite_empty, CLBOUND.convex_Zn 1 P ∅, CLBOUND.noMirror_Zn cs fun b hb => (hP.2 b hb).elim Or.inl fun h => Or.inr (Or.inl h)⟩
  have hsc : ∀ z ∈ T, ∀ t : ℝ, 0 < t → (t : ℂ) • z ∈ T := fun z hz t ht => ⟨fun b hb => by
    have := hz.1 b hb
    rw [one_mul] at this ⊢
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]; exact mul_pos ht this, fun b hb => absurd hb (notMem_empty b)⟩
  have hcl : (r : ℂ) • x ∈ closure T := map_mem_closure (continuous_const_smul (r : ℂ)) h4 fun z hz => hsc z hz r hr
  refine (sig_iff hM hR hT hcl).2 fun f hf => ?_
  obtain ⟨y, hy⟩ := (sig_iff hM hR hT h4).1 hx f hf
  refine ⟨r ^ (((m : ℝ) * χ.order + 2) / 2) * y, ?_⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h5 : Tendsto (fun z : B → ℂ => ((r⁻¹ : ℝ) : ℂ) • z) (𝓝[T] ((r : ℂ) • x)) (𝓝[T] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsc z hz _ (inv_pos.2 hr)⟩
    have := (continuous_const_smul ((r⁻¹ : ℝ) : ℂ)).tendsto ((r : ℂ) • x)
    rw [smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hr', one_smul] at this
    rw [Complex.ofReal_inv]; exact this.mono_left nhdsWithin_le_nhds
  have h6 := (hy.comp h5).const_mul (((r ^ (((m : ℝ) * χ.order + 2) / 2) : ℝ)) : ℂ)
  rw [Complex.ofReal_mul]
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply]
  rw [← hom_ray hsc hf.1 (hsc z hz _ (inv_pos.2 hr)) hr, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hr', one_smul]

/-- **Lemma 3.4.** Hand proof and fidelity: the head of the file. -/
theorem sig_closed_stable (hM : IsIrreducible M) (χ : Bicolouring cs) (hm : 1 ≤ m) :
    (∃! R : Reg cs → Set ((B → ℂ) → ℂ), IsRl cs χ m R) ∧
    ∀ R : Reg cs → Set ((B → ℂ) → ℂ), IsRl cs χ m R →
      IsClosed (Sig cs χ m R) ∧ (∀ (g : W), ∀ x ∈ Sig cs χ m R, wC cs g x ∈ Sig cs χ m R) ∧ ∀ r : ℝ, 0 < r → ∀ x ∈ Sig cs χ m R, (r : ℂ) • x ∈ Sig cs χ m R := by
  refine ⟨?_, fun R hR => ⟨sig_closed hM hR.form, fun g x hx => sig_W hM hR.form g hx, fun r hr x hx => sig_scale hM hR.form hr hx⟩⟩
  obtain ⟨R, hR⟩ := real_ex (m := m) hM χ hm
  exact ⟨R, hR, fun R' h => real_uniq hM hm h hR⟩

end MilnorFibres.RealLocus
end
#print axioms MilnorFibres.RealLocus.sig_closed_stable
