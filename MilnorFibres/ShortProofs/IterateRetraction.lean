/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.DetNeReg

@[expose] public section

/-!
# The retraction for the iterates of `q`

PRINTED TEXT (Lemma 6.12). "Let $T$ be a reversible family. There is a continuous map $S\colon[0,1]\times\VC\to\VC$ with $S_0=\id$ and $q\circ S_t=T_t\circ q$ for all $t$, and $S$ is a reversible family."
PRINTED TEXT (Theorem 6.13). "Let $r\ge1$, $m'=2(\kappa^r-1)/h$ and $D'=m'h+2=2\kappa^r$, and let $P_r(x)=\ip{q^r(x)}{q^r(x)}$. (1) $P_r$ is a good form of degree $D'$, and it has real coefficients. (2) The set $Z_r=\{x\in\VC:q^r(x)\in V,\ P_r(x)=1\}$ is a strong deformation retract of $\{P_r=1\}$ by a homotopy that commutes with $W\times\mu_{D'}$ and with complex conjugation."

STATEMENT. Let `W` be a finite irreducible real reflection group with Coxeter number `h`, let `k >= 0`, `kappa = k h + 1`, and let `q : V_C -> V_C` be a polynomial map with the properties of Proposition 6.1 for `m = 2k`: it is `W`-equivariant, homogeneous of degree `kappa`, real on `V`, `b^{2k+1}` divides `b o q` for each root `b`, and `det dq` is a nonzero constant times `prod_b b^{2k}`. Let `r >= 0` and `l = (kappa^r - 1)/h`. Then `P_r(x) = <q^r(x), q^r(x)>` is a `W`-invariant form of degree `2 l h + 2` with real coefficients whose only critical point is `0`, that is, a good form of the level `2l`. There is a strong deformation retraction of `{P_r = 1}` onto `{x : q^r(x) in V, P_r(x) = 1}` that commutes with `W`, with the scalars `w` such that `w^{2lh+2} = 1`, and with complex conjugation.

HAND PROOF

1. Lifts. A family is a continuous map `T : [0,1] x V_C -> V_C` such that `T_0 = id`, all `T_t` commute with `W`, and for each `t1 < 1` there is a continuous `R : [0,1] x V_C -> V_C` with `R_0 = id`, `R_u T_{t1} = T_{(1-u) t1}` and `T_{t1} R_1 = id`. For such a family and `t < 1` the map `T_t` is bijective and commutes with `W`, so it maps the set `V_reg` of the points on no mirror to itself, and the same holds for all `R_u`. The map `q` is a finite covering over `V_reg`, it is proper, and `q^{-1}(V_reg)` is dense with small connected parts near each point. So each continuous `T` with `T_0 = id` and `T_t(V_reg)` in `V_reg` for `t < 1` has a continuous lift `S` with `S_0 = id` and `q S_t = T_t q` (the proof of Theorem 6.2 with `T_t` in the place of `sigma_t`).
2. If `T` is a family, then its lift `S` is a family. `S_t` commutes with `W` by the uniqueness of lifts. For `t1 < 1` let `S'` be the lift of the reverse family `R`. For `x` in `q^{-1}(V_reg)` the paths `S'_u(S_{t1}(x))` and `S_{(1-u) t1}(x)` are both lifts of `T_{(1-u) t1}(q(x))` with the start `S_{t1}(x)`, so they are equal. For `z` in `q^{-1}(V_reg)` and `x = S'_1(z)` the paths `S'_u(z)` and `S_{(1-u) t1}(x)` are lifts of `R_u(q(z))` and are equal for `u = 1`, so they are equal for `u = 0`, that is, `S_{t1}(S'_1(z)) = z`. By density both relations hold everywhere.
3. The maps `sigma_t(a + ib) = a + i(1-t)b` are a family; the reverse maps change `b` by the factor `(1-(1-u)t1)/(1-t1)`. By induction on `r` there is a family `S` with `q^r S_t = sigma_t q^r`. If `q^r(x)` is real, then `S_t(x)` stays in a countable fibre, so `S_t(x) = x`. By the uniqueness of lifts `S_t` commutes with complex conjugation and with the scalars `w` for which `w^{kappa^r}` is real and not `0`.
4. As in Theorem 6.2 the retraction is `H_t(x) = nu^{-1/N} S_t(x)`, where `N = 2 kappa^r` and `nu = P_r(S_t(x)) = |a|^2 - (1-t)^2 |b|^2 >= 1` for `q^r(x) = a + ib` with `P_r(x) = 1`.
5. The critical points. For a point `z` let `Y_z` be the intersection of the mirrors through `z`. `dq_z` maps `Y_z` onto `Y_z`, and `Y_{q(z)}` is a subspace of `Y_z`. By induction the image of `d(q^{r+1})_x` contains `Y_{q^r(x)}`, and this space contains `u = q^{r+1}(x)` and its conjugate. If `x` is a critical point of `P_{r+1}`, then `<u, d(q^{r+1})_x y> = 0` for all `y`; with `d(q^{r+1})_x y = conj(u)` we get `|u|^2 = 0`, so `u = 0` and `x = 0`. For `r = 0` the form is `<x, x>`.
6. `kappa^r = l h + 1`, so the degree is `2 l h + 2`.

WHAT LEAN STATES

Lemma 6.12 (`gen_lift`, `Fam.lift`): `Fam W T` is the printed "reversible family". For a family `T` there is a continuous `S` with `S_0 = id` and `f(S_t(x)) = T_t(f(x))` (`gen_lift`), and each such `S` is a family (`Fam.lift`).
Theorem 6.13 (`iterates`):

`V = R^n`, `W` is a subgroup of the linear isometries of `V` with `IsFinIrrRefl W`, `c` a Coxeter element and `h = orderOf c`. `Flat W h k f`, `DetF W k f`, `RealOn f` are the properties of `q = f` in the statement, `val f` is the map of `V_C = C^n`, and `(val f)^[r]` is its iterate. There are `l` with `l h = (k h + 1)^r - 1` and a polynomial `P` such that:
* `P` is homogeneous of degree `2 l h + 2`, `P(x)` is the sum of the squares of the coordinates of `f^r(x)`, `P(conj x) = conj P(x)`, `P` is invariant under `W`, and `0` is the only point where all partial derivatives of `P` vanish;
* there is a continuous `H : [0,1] x V_C -> V_C` that maps `{P = 1}` to itself for each `t`, with `H_0 = id` on `{P = 1}`, `f^r(H_1(x))` real, `H_t(x) = x` if `f^r(x)` is real, and that commutes on `{P = 1}` with `x -> w g x` (`g` in `W`, `w^{2lh+2} = 1`) and with complex conjugation.

DIFFERENCES. None in content. The existence of `q` is not part of this statement; it is Proposition 6.1.

AI reader verdicts:
- `ITRETRACT.gen_lift`: WEAKER, Lemma 6.12: Missing: that S is a reversible family, which `ITRETRACT.Fam.lift` gives. The existence of S is given for more families T than in the text: T needs only to keep regular points regular for t < 1.
- `ITRETRACT.Fam.lift`: WEAKER, Lemma 6.12: Missing: the existence of S, which `ITRETRACT.gen_lift` gives. Given in full: a continuous lift S of a reversible family with S_0 = id is a reversible family, all three relations of the definition included.
- `ITRETRACT.gen_equ`: WEAKER, the uniqueness step in the proofs of Lemma 6.12 and Theorem 6.13: Support statement. Missing: existence, uniqueness, reversibility. It gives the sentences 'S_t commutes with W / with conjugation / with the scalars' of the two proofs; it speaks of one lift S and does not give uniqueness.
- `ITRETRACT.iterates`: WEAKER, Theorem 6.13 and the sentence after it: The parts (1) and (2) are given in full, also for r = 0 and k = 0; q enters by the properties of Proposition 6.1, as in the text. Missing: the sentence after the theorem that Z_r is W x mu_D'-homotopy equivalent to |CPF^(m')(W)|.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MvPolynomial Matrix Module NCCount FLATMAP FLATFORM Topology Filter Set unitInterval
open N3LAST (Lev)
open EVRETRACT
open scoped RealInnerProductSpace

attribute [local instance] FLATFORM.fin_refl

namespace ITRETRACT

variable {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}

/-! ## Families of maps of `V_C` -/

theorem mul_ne {u t : I} (ht : t ≠ 1) : u * t ≠ 1 := fun h0 => mul_ne_one' u ht (by have := congrArg Subtype.val h0; simpa using this)

/-- A continuous family `T_t`, `0 ≤ t ≤ 1`, of `W`-maps of `V_C` with `T_0 = id`, that can be run back from each time `t1 ≠ 1`. -/
structure Fam (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (T : I × (Fin n → ℂ) → (Fin n → ℂ)) : Prop where
  cont : Continuous T
  zero : ∀ y, T (0, y) = y
  equ : ∀ g ∈ W, ∀ t y, T (t, NCL.cmat g *ᵥ y) = NCL.cmat g *ᵥ T (t, y)
  rev : ∀ t1 : I, t1 ≠ 1 → ∃ R : I × (Fin n → ℂ) → (Fin n → ℂ), Continuous R ∧ (∀ y, R (0, y) = y) ∧ (∀ u y, R (u, T (t1, y)) = T (σ u * t1, y)) ∧ ∀ y, T (t1, R (1, y)) = y

theorem Fam.inj {T : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Fam W T) {t : I} (ht : t ≠ 1) {y z : Fin n → ℂ} (h0 : T (t, y) = T (t, z)) : y = z := by
  obtain ⟨R, -, -, h1, -⟩ := hT.rev t ht
  have h2 := h1 1 y
  have h3 := h1 1 z
  rw [symm_one, zero_mul, hT.zero] at h2 h3
  rw [← h2, h0, h3]

theorem Fam.reg {T : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Fam W T) {t : I} (ht : t ≠ 1) {y : Fin n → ℂ} (hy : y ∈ Reg W) : T (t, y) ∈ Reg W := fun s h0 =>
  hy s (hT.inj ht (by rw [hT.equ _ s.2.1, h0]))

theorem Fam.regR {T : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Fam W T) {t1 : I} (ht : t1 ≠ 1) {R : I × (Fin n → ℂ) → (Fin n → ℂ)}
    (h1 : ∀ u y, R (u, T (t1, y)) = T (σ u * t1, y)) (h2 : ∀ y, T (t1, R (1, y)) = y) (u : I) {y : Fin n → ℂ} (hy : y ∈ Reg W) : R (u, y) ∈ Reg W := by
  rw [← h2 y, h1]
  refine hT.reg (mul_ne ht) fun s h0 => hy s ?_
  rw [← h2 y, ← hT.equ _ s.2.1, h0]

/-! ## Lifts through `f` -/

theorem gen_lift [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {T : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Continuous T) (hT0 : ∀ y, T (0, y) = y)
    (hTr : ∀ t : I, t ≠ 1 → ∀ y ∈ Reg W, T (t, y) ∈ Reg W) :
    ∃ S : I × (Fin n → ℂ) → (Fin n → ℂ), Continuous S ∧ (∀ x, S (0, x) = x) ∧ ∀ (t : I) x, val f (S (t, x)) = T (t, val f x) := by
  classical
  obtain ⟨q, hq, hqA⟩ := reg_poly hf hd
  have cov := (val_cov hf hd).isCoveringMap_restrictPreimage
  let A : Set (Fin n → ℂ) := val f ⁻¹' Reg W
  let I1 : Set I := {t | t ≠ 1}
  have hφ : Continuous fun p : I × (Fin n → ℂ) => T (p.1, val f p.2) := hT.comp (continuous_fst.prodMk ((val_cont f).comp continuous_snd))
  let H : C(I × (I1 × A), Reg W (n := n)) :=
    ⟨fun p => ⟨T (p.1 * p.2.1.1, val f p.2.2.1), hTr _ (mul_ne p.2.1.2) _ p.2.2.2⟩,
      Continuous.subtype_mk (hT.comp (Continuous.prodMk (by fun_prop) ((val_cont f).comp (by fun_prop)))) _⟩
  let j : C(I1 × A, A) := ⟨Prod.snd, continuous_snd⟩
  have hH0 : ∀ a, H (0, a) = (Reg W).restrictPreimage (val f) (j a) := fun a => Subtype.ext (by
    change T (0 * a.1.1, val f a.2.1) = val f a.2.1
    rw [zero_mul, hT0])
  let Sl := cov.liftHomotopy H j hH0
  have hSl : ∀ p, val f (Sl p).1 = T (p.1 * p.2.1.1, val f p.2.2.1) := fun p =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H j hH0) p)
  have hSl0 : ∀ a, (Sl (0, a)).1 = a.2.1 := fun a => congrArg Subtype.val (cov.liftHomotopy_zero H j hH0 a)
  let S0 : I × (Fin n → ℂ) → (Fin n → ℂ) := fun p =>
    if h0 : p.1 ≠ 1 ∧ p.2 ∈ A then (Sl (1, (⟨p.1, h0.1⟩, ⟨p.2, h0.2⟩))).1 else 0
  let Ω : Set (I × (Fin n → ℂ)) := {p | p.1 ≠ 1 ∧ p.2 ∈ A}
  have hS0 : ∀ p (h0 : p ∈ Ω), S0 p = (Sl (1, (⟨p.1, h0.1⟩, ⟨p.2, h0.2⟩))).1 := fun p h0 => dif_pos h0
  have hS0c : ContinuousOn S0 Ω := by
    rw [continuousOn_iff_continuous_restrict]
    have e : Ω.domRestrict S0 = fun p : Ω => (Sl (1, (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩))).1 := funext fun p => hS0 p.1 p.2
    rw [e]
    refine continuous_subtype_val.comp (Sl.continuous.comp ?_)
    exact continuous_const.prodMk (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hS0v : ∀ p ∈ Ω, val f (S0 p) = T (p.1, val f p.2) := fun p h0 => by
    rw [hS0 p h0, hSl, one_mul]
  have hA : Dense A := dense_A hf hd
  have hI : Dense {t : I | t ≠ 1} := dense_compl_singleton (1 : I)
  have hΩ : Dense Ω := Dense.mono (s₁ := {t : I | t ≠ 1} ×ˢ A) (fun p hp => ⟨hp.1, hp.2⟩) (hI.prod hA)
  have hlim : ∀ p, ∃ z, Tendsto S0 (𝓝[Ω] p) (𝓝 z) := by
    intro p
    haveI : (𝓝[Ω] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hΩ p)
    obtain ⟨z, -, hz⟩ := lift_lim (val_proper hf hd).isClosedMap (fib_compact hf hd (T (p.1, val f p.2)))
      (fib_countable hf hd (T (p.1, val f p.2))) (l := 𝓝[Ω] p) (S := S0) (by
        refine (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with p' hp' using (hS0v p' hp').symm) (by
        intro N hN
        obtain ⟨r, hr, hrN⟩ := Metric.mem_nhdsWithin_iff.mp hN
        refine ⟨Metric.ball p r ∩ Ω, Metric.mem_nhdsWithin_iff.mpr ⟨r, hr, subset_rfl⟩, hrN, ?_⟩
        have e : Metric.ball p r ∩ Ω = (Metric.ball p.1 r ∩ {t | t ≠ 1}) ×ˢ (Metric.ball p.2 r ∩ {x | eval x q ≠ 0}) := by
          ext p'
          rw [show Metric.ball p r = Metric.ball p.1 r ×ˢ Metric.ball p.2 r from (ball_prod_same p.1 p.2 r).symm]
          exact ⟨fun ⟨⟨a1, a2⟩, a3, a4⟩ => ⟨⟨a1, a3⟩, a2, (hqA _).mp a4⟩, fun ⟨⟨a1, a3⟩, a2, a4⟩ => ⟨⟨a1, a2⟩, a3, (hqA _).mpr a4⟩⟩
        have h1 : IsPreconnected (Metric.ball p r ∩ Ω) := by
          rw [e]; exact (I_ball p.1 r).prod (ball_diff q p.2 r)
        exact h1.image S0 (hS0c.mono inter_subset_right))
    exact ⟨z, hz⟩
  have hS : Continuous (extendFrom Ω S0) := continuous_extendFrom hΩ hlim
  have hSe : ∀ p ∈ Ω, extendFrom Ω S0 p = S0 p := extendFrom_extends hS0c
  refine ⟨extendFrom Ω S0, hS, ?_, ?_⟩
  · have h1 : (fun x => extendFrom Ω S0 (0, x)) = fun x => x := by
      refine Continuous.ext_on hA (hS.comp (by fun_prop)) continuous_id fun x hx => ?_
      have h0 : ((0, x) : I × (Fin n → ℂ)) ∈ Ω := ⟨zero_ne_one, hx⟩
      change extendFrom Ω S0 (0, x) = x
      rw [hSe _ h0, hS0 _ h0]
      have h2 := cov.const_of_comp (g := fun u : I => Sl (u, (⟨0, zero_ne_one⟩, ⟨x, hx⟩)))
        (Sl.continuous.comp (by fun_prop)) (fun u u' => Subtype.ext (by
          change val f (Sl (u, _)).1 = val f (Sl (u', _)).1
          rw [hSl, hSl]
          simp)) 1 0
      exact (congrArg Subtype.val h2).trans (hSl0 _)
    exact fun x => congrFun h1 x
  · have h1 : (fun p => val f (extendFrom Ω S0 p)) = fun p : I × (Fin n → ℂ) => T (p.1, val f p.2) :=
      Continuous.ext_on hΩ ((val_cont f).comp hS) hφ fun p hp => by
        change val f (extendFrom Ω S0 p) = _
        rw [hSe p hp]; exact hS0v p hp
    exact fun t x => congrFun h1 (t, x)

/-- two lifts of one path that is regular at all times, equal at one time -/
theorem uniq_all [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {γ : I → (Fin n → ℂ)} (hγ : ∀ t, γ t ∈ Reg W) {c1 c2 : I → (Fin n → ℂ)} (h1 : Continuous c1)
    (h2 : Continuous c2) (e1 : ∀ t, val f (c1 t) = γ t) (e2 : ∀ t, val f (c2 t) = γ t) {t0 : I} (h0 : c1 t0 = c2 t0) : c1 = c2 := by
  have cov := (val_cov hf hd).isCoveringMap_restrictPreimage
  let d1 : I → (val f ⁻¹' Reg W) := fun u => ⟨c1 u, by rw [mem_preimage, e1]; exact hγ u⟩
  let d2 : I → (val f ⁻¹' Reg W) := fun u => ⟨c2 u, by rw [mem_preimage, e2]; exact hγ u⟩
  have h3 := cov.eq_of_comp_eq (g₁ := d1) (g₂ := d2) (h1.subtype_mk _) (h2.subtype_mk _) (by funext u; exact Subtype.ext ((e1 _).trans (e2 _).symm)) t0 (Subtype.ext h0)
  exact funext fun t => congrArg Subtype.val (congrFun h3 t)

/-- two lifts of one path that is regular at the times `t ≠ 1`, with the same start -/
theorem uniq_start [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {γ : I → (Fin n → ℂ)} (hγ : ∀ t, t ≠ 1 → γ t ∈ Reg W) {c1 c2 : I → (Fin n → ℂ)}
    (h1 : Continuous c1) (h2 : Continuous c2) (e1 : ∀ t, val f (c1 t) = γ t) (e2 : ∀ t, val f (c2 t) = γ t) (h0 : c1 0 = c2 0) : c1 = c2 := by
  refine Continuous.ext_on (dense_compl_singleton (1 : I)) h1 h2 fun t ht => ?_
  have hm : Continuous fun u : I => u * t := by fun_prop
  have h3 := uniq_all hf hd (γ := fun u => γ (u * t)) (fun u => hγ _ (mul_ne ht)) (h1.comp hm) (h2.comp hm) (fun u => e1 _) (fun u => e2 _) (t0 := 0)
    (by simp only [Function.comp, zero_mul, h0])
  have h4 := congrFun h3 1
  simpa only [Function.comp, one_mul] using h4

theorem gen_equ [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {T S : I × (Fin n → ℂ) → (Fin n → ℂ)} (hTr : ∀ t : I, t ≠ 1 → ∀ y ∈ Reg W, T (t, y) ∈ Reg W)
    (hS : Continuous S) (hS0 : ∀ x, S (0, x) = x) (hSv : ∀ (t : I) x, val f (S (t, x)) = T (t, val f x)) {φ ψ : (Fin n → ℂ) → (Fin n → ℂ)}
    (hφ : Continuous φ) (h1 : ∀ x, val f (φ x) = ψ (val f x)) (h2 : ∀ t y, T (t, ψ y) = ψ (T (t, y))) (h3 : ∀ y ∈ Reg W, ψ y ∈ Reg W)
    (t : I) (x : Fin n → ℂ) : S (t, φ x) = φ (S (t, x)) := by
  have h4 : (fun x => S (t, φ x)) = fun x => φ (S (t, x)) := by
    refine Continuous.ext_on (dense_A hf hd) (hS.comp (by fun_prop)) (hφ.comp (hS.comp (by fun_prop))) fun x hx => ?_
    have h5 : (fun t => S (t, φ x)) = fun t => φ (S (t, x)) :=
      uniq_start hf hd (γ := fun t => T (t, ψ (val f x))) (fun t ht => hTr t ht _ (h3 _ hx)) (hS.comp (by fun_prop)) (hφ.comp (hS.comp (by fun_prop)))
        (fun t => by rw [hSv, h1]) (fun t => by rw [h1, hSv, h2]) (by simp only [hS0])
    exact congrFun h5 t
  exact congrFun h4 x

/-- the lift of a family is a family -/
theorem Fam.lift [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {T S : I × (Fin n → ℂ) → (Fin n → ℂ)} (hT : Fam W T)
    (hS : Continuous S) (hS0 : ∀ x, S (0, x) = x) (hSv : ∀ (t : I) x, val f (S (t, x)) = T (t, val f x)) : Fam W S := by
  refine ⟨hS, hS0, fun g hg t y => ?_, fun t1 ht => ?_⟩
  · exact gen_equ hf hd (fun t ht y hy => hT.reg ht hy) hS hS0 hSv (φ := fun z => NCL.cmat g *ᵥ z) (ψ := fun z => NCL.cmat g *ᵥ z)
      (continuous_const.matrix_mulVec continuous_id) (val_equ hf hg) (hT.equ g hg) (fun y hy => reg_cmat hg hy) t y
  obtain ⟨R, r1, r2, r3, r4⟩ := hT.rev t1 ht
  have hRr : ∀ u, ∀ y ∈ Reg W, R (u, y) ∈ Reg W := fun u y hy => hT.regR ht r3 r4 u hy
  obtain ⟨S', s1, s2, s3⟩ := gen_lift hf hd r1 r2 fun u _ => hRr u
  have hσ : Continuous fun u : I => σ u * t1 := by fun_prop
  refine ⟨S', s1, s2, fun u x => ?_, fun z => ?_⟩
  · have h4 : (fun x => S' (u, S (t1, x))) = fun x => S (σ u * t1, x) := by
      refine Continuous.ext_on (dense_A hf hd) (s1.comp (continuous_const.prodMk (hS.comp (by fun_prop)))) (hS.comp (by fun_prop)) fun x hx => ?_
      have h5 : (fun u => S' (u, S (t1, x))) = fun u => S (σ u * t1, x) :=
        uniq_all hf hd (γ := fun u => T (σ u * t1, val f x)) (fun u => hT.reg (mul_ne ht) hx) (s1.comp (by fun_prop)) (hS.comp (hσ.prodMk continuous_const))
          (fun u => by rw [s3, hSv, r3]) (fun u => hSv _ _) (t0 := 0) (by simp only [s2, symm_zero, one_mul])
      exact congrFun h5 u
    exact congrFun h4 x
  · have h4 : (fun z => S (t1, S' (1, z))) = fun z => z := by
      refine Continuous.ext_on (dense_A hf hd) (hS.comp (continuous_const.prodMk (s1.comp (by fun_prop)))) continuous_id fun z hz => ?_
      have h5 : (fun u => S' (u, z)) = fun u => S (σ u * t1, S' (1, z)) :=
        uniq_all hf hd (γ := fun u => R (u, val f z)) (fun u => hRr u _ hz) (s1.comp (by fun_prop)) (hS.comp (hσ.prodMk continuous_const))
          (fun u => s3 _ _) (fun u => by rw [hSv, s3, ← r3, r4]) (t0 := 1) (by simp only [symm_one, zero_mul, hS0])
      have h6 := congrFun h5 0
      simp only [s2, symm_zero, one_mul] at h6
      exact h6.symm
    exact congrFun h4 z

theorem gen_real [Finite W] (hf : Flat W h k f) (hd : DetF W k f) {T S : I × (Fin n → ℂ) → (Fin n → ℂ)}
    (hS : Continuous S) (hS0 : ∀ x, S (0, x) = x) (hSv : ∀ (t : I) x, val f (S (t, x)) = T (t, val f x)) {x : Fin n → ℂ}
    (hx : ∀ t, T (t, val f x) = val f x) (t : I) : S (t, x) = x := by
  have hc : Continuous fun t => S (t, x) := hS.comp (by fun_prop)
  have h1 : range (fun t => S (t, x)) ⊆ val f ⁻¹' {val f x} := by
    rintro _ ⟨t, rfl⟩
    change val f (S (t, x)) = val f x
    rw [hSv, hx]
  have h2 := (fib_countable hf hd (val f x)).isTotallyDisconnected _ h1 (isPreconnected_range hc) ⟨t, rfl⟩ ⟨0, rfl⟩
  exact h2.trans (hS0 x)

/-! ## The family `a + i b ↦ a + i (1 - t) b` -/

theorem sh_sh (a b : ℝ) (y : Fin n → ℂ) : sh a (sh b y) = sh (1 - (1 - a) * (1 - b)) y := by
  funext i; apply Complex.ext
  · rw [sh_re, sh_re, sh_re]
  · rw [sh_im, sh_im, sh_im]; ring

theorem sh_fam : Fam W fun p : I × (Fin n → ℂ) => sh p.1 p.2 := by
  have hc0 : Continuous fun p : I × (Fin n → ℂ) => ((p.1 : ℝ), p.2) := by fun_prop
  refine ⟨sh_cont.comp hc0, sh_zero, fun g _ t y => sh_cmat g t y, fun t1 ht => ?_⟩
  have h1 : (1 - (t1 : ℝ)) ≠ 0 := fun h0 => ht (Subtype.ext (by change (t1 : ℝ) = 1; linarith))
  have hc : Continuous fun p : I × (Fin n → ℂ) => ((1 - (1 - (1 - (p.1 : ℝ)) * t1) / (1 - t1) : ℝ), p.2) := by fun_prop
  refine ⟨fun p => sh (1 - (1 - (1 - (p.1 : ℝ)) * t1) / (1 - t1)) p.2, sh_cont.comp hc, fun y => ?_, fun u y => ?_, fun y => ?_⟩
  · have : (1 - (1 - (1 - ((0 : I) : ℝ)) * t1) / (1 - t1)) = 0 := by
      rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul, div_self h1, sub_self]
    change sh _ y = y
    rw [this, sh_zero]
  · change sh _ (sh _ y) = sh _ y
    rw [sh_sh]; congr 1
    have e : ((σ u * t1 : I) : ℝ) = (1 - (u : ℝ)) * t1 := rfl
    rw [e]; field_simp; ring
  · change sh _ (sh _ y) = y
    rw [sh_sh]
    have : (1 - (1 - (t1 : ℝ)) * (1 - (1 - (1 - (1 - ((1 : I) : ℝ)) * t1) / (1 - t1)))) = 0 := by
      rw [show ((1 : I) : ℝ) = 1 from rfl]; field_simp; ring
    rw [this, sh_zero]

/-! ## The iterates -/

theorem it_smul (hf : Flat W h k f) (c : ℂ) (r : ℕ) : ∀ x : Fin n → ℂ, (val f)^[r] (c • x) = c ^ ((k * h + 1) ^ r) • (val f)^[r] x := by
  induction r with
  | zero => intro x; simp
  | succ r ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, val_smul hf, ← pow_mul, ← pow_succ]

theorem it_equ (hf : Flat W h k f) {g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n} (hg : g ∈ W) (r : ℕ) : ∀ x : Fin n → ℂ, (val f)^[r] (NCL.cmat g *ᵥ x) = NCL.cmat g *ᵥ (val f)^[r] x := by
  induction r with
  | zero => intro x; rfl
  | succ r ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, val_equ hf hg]

theorem it_conj (hr : RealOn f) (r : ℕ) : ∀ x : Fin n → ℂ, (val f)^[r] (star x) = star ((val f)^[r] x) := by
  induction r with
  | zero => intro x; rfl
  | succ r ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, val_conj hr]

theorem it_cont (r : ℕ) : Continuous (val f)^[r] := (val_cont f).iterate r

/-- the lift of `a + i b ↦ a + i (1 - t) b` through `f^r` -/
theorem lift_it [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (hr : RealOn f) (r : ℕ) :
    ∃ S : I × (Fin n → ℂ) → (Fin n → ℂ), Fam W S ∧ (∀ (t : I) x, (val f)^[r] (S (t, x)) = sh t ((val f)^[r] x)) ∧
      (∀ x, (∀ i, ((val f)^[r] x i).im = 0) → ∀ t, S (t, x) = x) ∧
      (∀ w : ℂ, (∃ e : ℝ, e ≠ 0 ∧ w ^ ((k * h + 1) ^ r) = (e : ℂ)) → ∀ t x, S (t, w • x) = w • S (t, x)) ∧ ∀ t x, S (t, star x) = star (S (t, x)) := by
  induction r with
  | zero =>
    refine ⟨fun p => sh p.1 p.2, sh_fam, fun t x => rfl, fun x hx t => sh_real hx t, fun w ⟨e, _, he⟩ t x => ?_, fun t x => sh_star t x⟩
    rw [pow_zero, pow_one] at he
    subst he
    exact sh_smul_real t e x
  | succ r ih =>
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := ih
    have hTr : ∀ t : I, t ≠ 1 → ∀ y ∈ Reg W, T (t, y) ∈ Reg W := fun t ht y hy => h1.reg ht hy
    obtain ⟨S, s1, s2, s3⟩ := gen_lift hf hd h1.cont h1.zero hTr
    refine ⟨S, h1.lift hf hd s1 s2 s3, fun t x => ?_, fun x hx t => ?_, fun w ⟨e, he, hw⟩ t x => ?_, fun t x => ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, s3, h2]
    · exact gen_real hf hd s1 s2 s3 (fun t => h3 _ (fun i => by rw [← Function.iterate_succ_apply]; exact hx i) t) t
    · have hw0 : w ≠ 0 := by
        rintro rfl
        rw [zero_pow (by positivity)] at hw
        exact he (by exact_mod_cast hw.symm)
      exact gen_equ hf hd hTr s1 s2 s3 (φ := fun z => w • z) (ψ := fun z => w ^ (k * h + 1) • z) (continuous_const_smul w) (val_smul hf w)
        (h4 _ ⟨e, he, by rw [← pow_mul, ← pow_succ']; exact hw⟩) (fun y hy => reg_smul (pow_ne_zero _ hw0) hy) t x
    · exact gen_equ hf hd hTr s1 s2 s3 (φ := star) (ψ := star) continuous_star (val_conj hr) h5 (fun y hy => reg_star hy) t x

/-! ## The form `P_r = ⟨f^r, f^r⟩` -/

/-- the coordinates of the iterate `f^r`, as polynomials -/
def itP (f : Fin n → MvPolynomial (Fin n) ℂ) : ℕ → Fin n → MvPolynomial (Fin n) ℂ
  | 0 => X
  | r + 1 => fun i => aeval (itP f r) (f i)

theorem val_itP (f : Fin n → MvPolynomial (Fin n) ℂ) (r : ℕ) (x : Fin n → ℂ) : val (itP f r) x = (val f)^[r] x := by
  induction r with
  | zero => funext i; simp [val, itP]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext i
    change eval x (aeval (itP f r) (f i)) = eval (val (itP f r) x) (f i)
    rw [← MvPolynomial.coe_aeval_eq_eval x, RingHom.coe_coe, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_eq_eval]
    rfl

theorem itP_hom (hf : Flat W h k f) (r : ℕ) (i : Fin n) : (itP f r i).IsHomogeneous ((k * h + 1) ^ r) := by
  induction r generalizing i with
  | zero => exact isHomogeneous_X _ _
  | succ r ih => rw [pow_succ]; exact (hf.hom i).aeval _ ih

theorem evJ_it (f : Fin n → MvPolynomial (Fin n) ℂ) (r : ℕ) (x : Fin n → ℂ) : evJ (itP f (r + 1)) x = evJ f ((val f)^[r] x) * evJ (itP f r) x := by
  have h1 := (val_deriv (itP f (r + 1)) x).hasFDerivAt
  have h2 := ((val_deriv f (val (itP f r) x)).hasFDerivAt).comp x (val_deriv (itP f r) x).hasFDerivAt
  have e : val (itP f (r + 1)) = val f ∘ val (itP f r) := funext fun x => by
    rw [Function.comp, val_itP, val_itP, Function.iterate_succ_apply']
  rw [e] at h1
  have h3 := h1.unique h2
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  have h4 := congrArg (fun L => L v) h3
  rw [val_itP] at h4
  simpa [← Matrix.mulVec_mulVec] using h4

/-- the image of `d(f^r)_x` contains the flat of `f^(r-1)(x)` -/
theorem img_it [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (r : ℕ) (x : Fin n → ℂ) :
    ∀ v ∈ flatOf W ((val f)^[r] x), ∃ y, evJ (itP f (r + 1)) x *ᵥ y = v := by
  have hstep : ∀ z v : Fin n → ℂ, v ∈ flatOf W z → ∃ y ∈ flatOf W z, evJ f z *ᵥ y = v := fun z v hv => exists_pre_mem hf hd z hv
  have hsub : ∀ z v : Fin n → ℂ, v ∈ flatOf W (val f z) → v ∈ flatOf W z := fun z v hv b g hg hb h0 =>
    hv b g hg hb ((fix_iff hb _).mp (by rw [← val_equ hf hg, (fix_iff hb z).mpr h0]))
  induction r with
  | zero =>
    intro v hv
    obtain ⟨y, -, hy⟩ := hstep _ v hv
    refine ⟨y, ?_⟩
    rw [evJ_it]
    have h1 : evJ (itP f 0) x = 1 := by
      ext i j
      simp [evJ, Jac, itP, pderiv_X, Matrix.one_apply, Pi.single_apply]
    rw [h1, mul_one]; exact hy
  | succ r ih =>
    intro v hv
    obtain ⟨y, h1, h2⟩ := hstep _ v hv
    rw [Function.iterate_succ_apply'] at h1
    obtain ⟨u, hu⟩ := ih y (hsub _ _ h1)
    exact ⟨u, by rw [evJ_it, ← mulVec_mulVec, hu]; exact h2⟩

theorem grad_sq (g : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n) : eval x (pderiv j (sqF g)) = 2 * (val g x ᵥ* evJ g x) j := by
  simp only [sqF, map_sum, pow_two, pderiv_mul, map_add, map_mul, vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = 2 * (eval x (g i) * eval x (pderiv j (g i)))
  ring

theorem crit_it [Finite W] (hf : Flat W h k f) (hd : DetF W k f) (r : ℕ) (x : Fin n → ℂ) (h0 : ∀ j, eval x (pderiv j (sqF (itP f r))) = 0) : x = 0 := by
  have hz : ∀ r : ℕ, ∀ x : Fin n → ℂ, (val f)^[r] x = 0 → x = 0 := fun r => by
    induction r with
    | zero => exact fun x h => h
    | succ r ih => exact fun x h => zero_of hf hd x fun i => congrFun (ih (val f x) (by rwa [Function.iterate_succ_apply] at h)) i
  have h1 : val (itP f r) x ᵥ* evJ (itP f r) x = 0 := funext fun j => by
    have h2 := h0 j
    rw [grad_sq] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hstar : ∀ z v : Fin n → ℂ, v ∈ flatOf W z → star v ∈ flatOf W z := fun z v hv b g hg hb h0 => by
    have h2 := (fix_iff hb v).mpr (hv b g hg hb h0)
    exact (fix_iff hb _).mp (by rw [star_cmat, h2])
  obtain ⟨y, hy⟩ : ∃ y, evJ (itP f r) x *ᵥ y = star (val (itP f r) x) := by
    cases r with
    | zero =>
      refine ⟨star (val (itP f 0) x), ?_⟩
      have h1 : evJ (itP f 0) x = 1 := by
        ext i j
        simp [evJ, Jac, itP, pderiv_X, Matrix.one_apply, Pi.single_apply]
      rw [h1, one_mulVec]
    | succ r =>
      refine img_it hf hd r x _ (hstar _ _ ?_)
      rw [val_itP, Function.iterate_succ_apply']
      intro b g hg hb h0
      exact (fix_iff hb _).mp (by rw [← val_equ hf hg, (fix_iff hb _).mpr h0])
  have h2 : val (itP f r) x ⬝ᵥ star (val (itP f r) x) = 0 := by rw [← hy, dotProduct_mulVec, h1, zero_dotProduct]
  exact hz r x (by rw [← val_itP]; exact star_self h2)

/-! ## The theorem -/

/-- `D_r = 2 κ^r`, `κ = k h + 1` -/
theorem deg_lvl (k h r : ℕ) (hh : h ≠ 0) : ∃ l : ℕ, l * h = (k * h + 1) ^ r - 1 ∧ 2 * (k * h + 1) ^ r = (2 * l) * h + 2 := by
  have h1 : h ∣ (k * h + 1) ^ r - 1 := (Dvd.intro_left k rfl : h ∣ k * h + 1 - 1).trans (by simpa using Nat.sub_dvd_pow_sub_pow (k * h + 1) 1 r)
  obtain ⟨l, hl⟩ := h1
  have h2 : 1 ≤ (k * h + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  refine ⟨l, by rw [hl, mul_comm], ?_⟩
  have : (k * h + 1) ^ r = h * l + 1 := by omega
  rw [this]; ring

/-- **The iterates.** -/
theorem iterates (n : ℕ) (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : W) (hW : IsFinIrrRefl W) (_ : IsCoxeterElt W c) (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hf : Flat W (orderOf c) k f) (hd : DetF W k f) (hr : RealOn f) (r : ℕ) :
    ∃ (l : ℕ) (P : MvPolynomial (Fin n) ℂ), l * orderOf c = (k * orderOf c + 1) ^ r - 1 ∧ P.IsHomogeneous (2 * l * orderOf c + 2) ∧
      (∀ x, eval x P = ∑ i, ((val f)^[r] x i) ^ 2) ∧ (∀ x, eval (star x) P = star (eval x P)) ∧ (∀ g ∈ W, ∀ x, eval (NCL.cmat g *ᵥ x) P = eval x P) ∧
      (∀ x, (∀ j, eval x (pderiv j P) = 0) → x = 0) ∧
      ∃ H : I → (Fin n → ℂ) → (Fin n → ℂ), Continuous (fun p : I × (Fin n → ℂ) => H p.1 p.2) ∧ (∀ t, ∀ x, eval x P = 1 → eval (H t x) P = 1) ∧
        (∀ x, eval x P = 1 → H 0 x = x) ∧ (∀ x, eval x P = 1 → ∀ i, ((val f)^[r] (H 1 x) i).im = 0) ∧
        (∀ x, eval x P = 1 → (∀ i, ((val f)^[r] x i).im = 0) → ∀ t, H t x = x) ∧
        (∀ g ∈ W, ∀ w : ℂ, w ^ (2 * l * orderOf c + 2) = 1 → ∀ t x, eval x P = 1 → H t (w • (NCL.cmat g *ᵥ x)) = w • (NCL.cmat g *ᵥ H t x)) ∧
        ∀ t x, eval x P = 1 → H t (star x) = star (H t x) := by
  haveI := hW.fin
  set h := orderOf c
  have hh : h ≠ 0 := (orderOf_pos c).ne'
  obtain ⟨l, hl, hD⟩ := deg_lvl k h r hh
  set N := 2 * (k * h + 1) ^ r with hN
  have hN0 : N ≠ 0 := by positivity
  have hP : ∀ x, eval x (sqF (itP f r)) = (val f)^[r] x ⬝ᵥ (val f)^[r] x := fun x => by rw [lvl_val, val_itP]
  have hsm : ∀ (e : ℝ), e * e = 1 → ∀ g ∈ W, ∀ y : Fin n → ℂ, ((e : ℂ) • (NCL.cmat g *ᵥ y)) ⬝ᵥ ((e : ℂ) • (NCL.cmat g *ᵥ y)) = y ⬝ᵥ y := fun e he g hg y => by
    rw [dotProduct_smul, smul_dotProduct, smul_smul, ← Complex.ofReal_mul, he, Complex.ofReal_one, one_smul, dotProduct_mulVec,
      vecMul_mulVec, cmat_orth, vecMul_one]
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := lift_it hf hd hr r
  refine ⟨l, sqF (itP f r), hl, ?_, fun x => ?_, fun x => ?_, fun g hg x => ?_, crit_it hf hd r,
    fun t x => (((fac N t ((val f)^[r] x))⁻¹ : ℝ) : ℂ) • S (t, x), ?_, fun t x hx => ?_, fun x hx => ?_, fun x hx i => ?_, fun x hx h0 t => ?_, fun g hg w hw t x hx => ?_, fun t x hx => ?_⟩
  · rw [← hD, sqF]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    rw [hN, mul_comm]; exact (itP_hom hf r i).pow 2
  · rw [hP, dotProduct]; exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  · rw [hP, hP, it_conj hr, dotProduct, dotProduct, star_sum]
    exact Finset.sum_congr rfl fun i _ => (star_mul' _ _).symm
  · rw [hP, hP, it_equ hf hg]
    have := hsm 1 (by norm_num) g hg ((val f)^[r] x)
    simpa using this
  · have h2 : Continuous fun p : I × (Fin n → ℂ) => fac N (p.1 : ℝ) ((val f)^[r] p.2) := fac_cont N (by fun_prop) ((it_cont r).comp continuous_snd)
    exact (Complex.continuous_ofReal.comp (h2.inv₀ fun p => (fac_pos _ _ _).ne')).smul s1.cont
  · rw [hP] at hx ⊢
    rw [it_smul hf, s2, ← Complex.ofReal_pow]
    exact alg_two (fac_pos _ _ _).ne' _ (fac_pow hN0 hx t.2.1 t.2.2) (sh_sq hx _) rfl
  · rw [hP] at hx
    have h1 : fac N ((0 : I) : ℝ) ((val f)^[r] x) = 1 := fac_one _ (nu_zero hx)
    simp only [h1, s1.zero, inv_one, Complex.ofReal_one, one_smul]
  · rw [it_smul hf, s2, ← Complex.ofReal_pow, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, sh_im]
    simp
  · rw [hP] at hx
    have h1 : fac N (t : ℝ) ((val f)^[r] x) = 1 := fac_one _ (nu_real hx h0 _)
    simp only [h1, s3 x h0, inv_one, Complex.ofReal_one, one_smul]
  · rw [hP] at hx
    rw [← hD] at hw
    obtain ⟨e, he, hwe⟩ : ∃ e : ℝ, e * e = 1 ∧ w ^ ((k * h + 1) ^ r) = (e : ℂ) := by
      have h1 : (w ^ ((k * h + 1) ^ r)) * (w ^ ((k * h + 1) ^ r)) = 1 := by rw [← pow_add, ← two_mul]; exact hw
      rcases mul_self_eq_one_iff.mp h1 with h2 | h2
      · exact ⟨1, by norm_num, by rw [h2, Complex.ofReal_one]⟩
      · exact ⟨-1, by norm_num, by rw [h2, Complex.ofReal_neg, Complex.ofReal_one]⟩
    have he0 : e ≠ 0 := by rintro rfl; norm_num at he
    have e1 : (val f)^[r] (w • (NCL.cmat g *ᵥ x)) = (e : ℂ) • (NCL.cmat g *ᵥ (val f)^[r] x) := by rw [it_smul hf, hwe, it_equ hf hg]
    have h4 : nu t ((val f)^[r] (w • (NCL.cmat g *ᵥ x))) = nu t ((val f)^[r] x) := by
      have h5 := sh_sq (y := (val f)^[r] (w • (NCL.cmat g *ᵥ x))) (by rw [e1, hsm e he g hg]; exact hx) t
      have h6 : sh t ((val f)^[r] (w • (NCL.cmat g *ᵥ x))) = (e : ℂ) • (NCL.cmat g *ᵥ sh t ((val f)^[r] x)) := by rw [e1, sh_smul_real, sh_cmat]
      rw [h6, hsm e he g hg, sh_sq hx] at h5
      exact_mod_cast h5.symm
    simp only [fac, h4]
    rw [s4 w ⟨e, he0, hwe⟩, s1.equ g hg, mulVec_smul, smul_comm w]
  · simp only [it_conj hr, fac, nu_star, s5, star_smul]
    congr 1
    exact (Complex.conj_ofReal _).symm

end ITRETRACT
end

